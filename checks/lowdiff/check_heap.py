#!/usr/bin/env python3
"""Heap-family precondition check on lowdiff runs (see check_lowdiff.py for the runner).
Tracks the live chunks [p, p+n) handed out by the outermost malloc/calloc/realloc calls and checks, at
every outermost allocator ENTER and RET, that every byte differing between the two secret variants
is a live user byte or a stack byte (>= 0x7ff000000000); at free(p)/realloc(p,..) ENTER, that no byte
of the chunk being released differs (the caller wiped it).
Usage: check_heap.py BATTERY_LOG RUNS_DIR N HWCAP"""
import os, re, subprocess, sys, collections, concurrent.futures as cf
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
LOWDIFF = os.path.join(os.environ.get('CT_PILOT', 'pilot'), '.lake/build/bin/lowdiff')
ELF = os.path.join(HERE, '..', '..', 'driver', 'script.elf')
WATCH = os.path.join(HERE, 'watch_all.txt')
STACK_LO = 0x7ff000000000
ALLOC = {'malloc', 'calloc', 'realloc', 'free', 'aligned_alloc'}
RE = re.compile(r'^(ENTER|RET) (\S+) .*?(x0=(\S+))?(?: x1=(\S+))?(?: x2=(\S+))? \| .*mem:\[(.*?)\]')

def ranges(m):
    return [tuple(int(x, 16) for x in r.split('-')) for r in m.split(',') if r]

def check(out):
    live = {}; depth = 0; pend = []; bad = collections.Counter(); ex = {}
    def inside(lo, hi):
        a = lo
        while a < hi:
            if a >= STACK_LO: a += 1; continue
            hit = next(((p, n) for p, n in live.items() if p <= a < p + n), None)
            if not hit: return a
            a = min(hi, hit[0] + hit[1])
        return None
    for l in out.splitlines():
        m = RE.match(l)
        if not m: continue
        kind, name, _, x0, x1, x2, mem = m.groups()
        name = {'default_malloc': 'malloc'}.get(name, name)
        if name not in ALLOC: continue
        x0 = int(x0, 16) if x0 else 0; x1 = int(x1, 16) if x1 else 0
        if kind == 'ENTER':
            depth += 1
            if depth > 1: continue
            for lo, hi in ranges(mem):
                a = inside(lo, hi)
                if a is not None: bad['enter-outside:' + name] += 1; ex.setdefault('enter-outside:' + name, f'{hex(a)} | {l[:300]}'); break
            if name in ('free', 'realloc') and x0:
                n = live.get(x0)
                if n is None: bad['unknown-chunk:' + name] += 1
                else:
                    for lo, hi in ranges(mem):
                        if lo < x0 + n and x0 < hi: bad['secret-freed:' + name] += 1; ex.setdefault('secret-freed', l[:300]); break
                if name == 'free': live.pop(x0, None)
            pend.append((name, x0, x1))
        else:
            depth -= 1
            if depth > 0: continue
            name0, a0, a1 = pend.pop()
            if name0 == 'malloc' and x0: live[x0] = a0
            elif name0 == 'calloc' and x0: live[x0] = a0 * a1
            elif name0 == 'realloc':
                if x0: live.pop(a0, None); live[x0] = a1
            for lo, hi in ranges(mem):
                a = inside(lo, hi)
                if a is not None: bad['ret-outside:' + name0] += 1; ex.setdefault('ret-outside:' + name0, f'{hex(a)} | {l[:300]}'); break
    return bad, ex, len(live)

def one(job):
    idx, toks, runs, hw = job
    r = subprocess.run([LOWDIFF, ELF, os.path.join(runs, idx + 'a.in'), os.path.join(runs, idx + 'b.in'),
                        hw, '500000000', WATCH, 'script'] + toks, capture_output=True, text=True)
    return idx, check(r.stdout)

def main():
    logp, runs, n, hw = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
    jobs = []
    for l in open(logp):
        if l.startswith('OK') and len(jobs) < n:
            jobs.append((l.split()[1][1:], l.split(' | ')[1].split(), runs, hw))
    tot = collections.Counter()
    with cf.ThreadPoolExecutor(int(os.environ.get('JOBS', '6'))) as pool:
        for idx, (bad, ex, nl) in pool.map(one, jobs):
            tot.update(bad)
            print(f'#{idx} live-at-end={nl} ' + (' '.join(f'{a}={b}' for a, b in bad.items()) or 'clean'))
            for a, e in ex.items(): print('   ', a, e)
            sys.stdout.flush()
    print('TOTAL scripts', len(jobs), dict(tot) or 'clean')

main()
