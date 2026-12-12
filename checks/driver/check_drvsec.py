#!/usr/bin/env python3
"""M17's secret places (`drvSec`, lib/Def_ChachaPolyCt_Driver.lean) on lowdiff pairs: at every loop
head (0x1001758) and at main's epilogue (0x100294c), the places where the two secret variants of a
battery run differ must lie in
  general registers x0-x18 (x1-x18 at the epilogue: w0 is public),
  SIMD/FP registers other than v8-v15 (lowdiff reports whole registers; v8-v15 never),
  the flags,
  memory: the context objects [q, q+576) of the table's live slots (from heapprobe's LOOP line at the
  same visit of variant a) and the stack below sp;
and never in permissions, VM metadata or the compared OS fields. The two runs must not diverge.
Usage: check_drvsec.py BATTERY_LOG RUNS_DIR N HWCAP   (JOBS env, default 6)"""
import os, re, subprocess, sys, collections, concurrent.futures as cf

HERE = os.path.dirname(os.path.abspath(__file__))
ELF = os.path.join(HERE, '..', '..', 'driver', 'script.elf')
LOWDIFF = os.path.join(os.environ.get('CT_PILOT', 'pilot'), '.lake/build/bin/lowdiff')
PROBE = os.path.join(os.environ.get('CT_PILOT', 'pilot'), '.lake/build/bin/heapprobe')
WATCH = os.path.join(HERE, 'watch_loop.txt')
STACK_LO = 0x7ff000000000
LINE = re.compile(r'^ENTER (@\w+) \d+ \d+ (0x[0-9a-f]+) .*?\| r:\[(.*?)\] v:\[(.*?)\]( f)? mem:\[(.*?)\] '
                  r'perm:\[(.*?)\] os:\[(.*?)\]')


def ctx_objects(probe_out):
    """per LOOP visit: list of (q, q+576) of live slots"""
    vis = []
    for l in probe_out.splitlines():
        if l.startswith('LOOP '):
            ents = l.split(' | ')[4].split()
            objs = []
            for e in ents:
                q, heap, lv = map(int, e.split('/')[:3])
                if lv in (1, 2):
                    objs.append((q, q + 576))
            vis.append(objs)
    return vis


def one(job):
    idx, toks, runs, hw = job
    a, b = os.path.join(runs, idx + 'a.in'), os.path.join(runs, idx + 'b.in')
    ld = subprocess.run([LOWDIFF, ELF, a, b, hw, '500000000', WATCH, 'script'] + toks,
                        capture_output=True, text=True).stdout
    pr = subprocess.run([PROBE, ELF, a, hw, '500000000', 'script'] + toks,
                        capture_output=True, text=True).stdout
    objs = ctx_objects(pr)
    bad = collections.Counter()
    ex = {}
    k = 0
    for l in ld.splitlines():
        if l.startswith('DIVERGE') or l.startswith('ERROR'):
            bad['diverge'] += 1
            ex.setdefault('diverge', l[:200])
        me = re.match(r'^END step \d+ (.*?) \| r:\[(.*?)\] v:\[(.*?)\]( f)? mem:\[(.*?)\] perm:\[(.*?)\] os:\[(.*?)\]', l)
        if me:   # the process ended: memory may hold secrets (drvSecOut); registers as drvSec
            regs = [int(x) for x in me.group(2).replace(' ', '').split(',') if x]
            vr = [int(x) for x in me.group(3).replace(' ', '').split(',') if x]
            if any(x > 18 for x in regs) or any(8 <= x <= 15 for x in vr) or me.group(6) or \
                    (me.group(7) and me.group(7) != '[]'):
                bad['end'] += 1; ex.setdefault('end', l[:300])
            bad['ends'] += 0
            continue
        m = LINE.match(l)
        if not m:
            continue
        nm, sp, r, v, f, mem, perm, os_ = m.groups()
        sp = int(sp, 16)
        epi = nm == '@epi'
        regs = [int(x) for x in r.replace(' ', '').split(',') if x]
        vr = [int(x) for x in v.replace(' ', '').split(',') if x]
        if any(x > 18 or (epi and x == 0) for x in regs):
            bad['reg'] += 1; ex.setdefault('reg', l[:300])
        if any(8 <= x <= 15 for x in vr):
            bad['v8-15'] += 1; ex.setdefault('v8-15', l[:300])
        if perm or (os_ and os_ != '[]'):
            bad['perm/os'] += 1; ex.setdefault('perm/os', l[:300])
        allow = (objs[k] if k < len(objs) else []) + [(STACK_LO, sp)]
        for rg in mem.split(','):
            if not rg:
                continue
            lo, hi = (int(x, 16) for x in rg.split('-'))
            x = lo
            while x < hi:
                nxt = None
                for l0, h0 in allow:
                    if l0 <= x < h0:
                        nxt = h0 if nxt is None else max(nxt, h0)
                if nxt is None:
                    break
                x = nxt
            if x < hi:
                bad['mem'] += 1; ex.setdefault('mem', f'{hex(x)} {l[:300]}')
                break
        if mem:
            bad['visits-with-secret-mem'] += 0
        k += 1
    if k != len(objs):
        bad['visit-count'] += 1; ex.setdefault('visit-count', f'lowdiff {k} probe {len(objs)}')
    return idx, k, bad, ex


def main():
    logp, runs, n, hw = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
    jobs = []
    for l in open(logp):
        if l.startswith('OK') and len(jobs) < n:
            jobs.append((l.split()[1][1:], l.split(' | ')[1].split(), runs, hw))
    tot = collections.Counter()
    visits = 0
    with cf.ThreadPoolExecutor(int(os.environ.get('JOBS', '6'))) as pool:
        for idx, k, bad, ex in pool.map(one, jobs):
            tot.update(bad)
            visits += k
            print(f'#{idx} visits {k} ' + (' '.join(f'{a}={b}' for a, b in bad.items() if b) or 'clean'))
            for a, e in ex.items():
                print('   ', a, e)
            sys.stdout.flush()
    print('TOTAL scripts', len(jobs), 'visits', visits, {a: b for a, b in tot.items() if b} or 'clean')


if __name__ == '__main__':
    main()
