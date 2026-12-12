#!/usr/bin/env python3
"""Run the pilot's `lowdiff` (two secret variants of one battery script, in lockstep) and check the
call-boundary invariants the B3 vocabulary (Def_ChachaPolyCt_Calls) relies on, at every ENTER/RET
of every function symbol:
  1. memory permissions and VM metadata never differ (perm:[]);
  2. the OS fields LowEq compares never differ (os:[]);
  3. no callee-saved register x19-x29 differs, and no flags differ, at any ENTER or RET;
  4. differing memory at any boundary lies in [heap/mmap buffers] or below the current sp
     (reported as `stackAbove` if a differing stack byte is at or above sp: a caller frame holding a secret).
Usage: check_lowdiff.py BATTERY_LOG RUNS_DIR N [HWCAP]   (first N OK scripts)"""
import os, re, subprocess, sys, collections
HERE = os.path.dirname(os.path.abspath(__file__))
DRV = os.path.join(HERE, '..', '..', 'driver')
LOWDIFF = os.path.join(os.environ.get('CT_PILOT', 'pilot'), '.lake/build/bin/lowdiff')
ELF = os.path.join(DRV, 'script.elf')
STACK_LO = 0x7ff000000000

def watch_file():
    p = os.path.join(HERE, 'watch_all.txt')
    if not os.path.exists(p):
        out = subprocess.run(['nm', ELF], capture_output=True, text=True).stdout
        syms = sorted({(l.split()[0], l.split()[2]) for l in out.splitlines()
                       if len(l.split()) == 3 and l.split()[1] in 'Tt'})
        open(p, 'w').write(''.join(f'0x{a} {n}\n' for a, n in syms))
    return p

LINE = re.compile(r'^(ENTER|RET|END|START)\s*(\S*).*?\| r:\[(.*?)\] v:\[(.*?)\]( f)? mem:\[(.*?)\] perm:\[(.*?)\] os:\[(.*?)\]')

def check(log, wf, hw):
    bad = collections.Counter(); ex = {}
    for l in log.splitlines():
        if l.startswith(('DIVERGE', 'ERROR', 'FUEL')):
            bad['run:' + l.split()[0]] += 1; ex.setdefault('run', l[:200]); continue
        m = LINE.match(l)
        if not m: continue
        kind, name, regs, vregs, fl, mem, perm, osd = m.groups()
        parts = l.split()
        sp = int(parts[4], 16) if kind in ('ENTER', 'RET') else None
        if perm: bad['perm'] += 1; ex.setdefault('perm', l[:300])
        if osd: bad['os'] += 1; ex.setdefault('os', l[:300])
        rs = [int(x) for x in regs.split(',') if x.strip()]
        if any(19 <= r <= 29 for r in rs): bad['calleeSaved:' + name] += 1; ex.setdefault('calleeSaved:' + name, l[:300])
        if fl: bad['flags:' + name] += 1
        vs = [int(x) for x in vregs.split(',') if x.strip()]
        if any(8 <= v <= 15 for v in vs): bad['v8_15:' + kind + ':' + name] += 1
        if sp is not None and mem:
            for rg in mem.split(','):
                lo, hi = (int(x, 16) for x in rg.split('-'))
                if lo >= STACK_LO and hi > sp:
                    bad['stackAbove:' + name] += 1; break
    return bad, ex

def one(args):
    idx, toks, runs, hw, wf = args
    r = subprocess.run([LOWDIFF, ELF, os.path.join(runs, idx + 'a.in'), os.path.join(runs, idx + 'b.in'),
                        hw, '500000000', wf, 'script'] + toks, capture_output=True, text=True)
    return idx, r.stdout.count(chr(10)), check(r.stdout, wf, hw)

def main():
    logp, runs, n = sys.argv[1], sys.argv[2], int(sys.argv[3]); hw = sys.argv[4] if len(sys.argv) > 4 else '3'
    wf = watch_file(); tot = collections.Counter(); jobs = []
    for l in open(logp):
        if l.startswith('OK') and len(jobs) < n:
            jobs.append((l.split()[1][1:], l.split(' | ')[1].split(), runs, hw, wf))
    import concurrent.futures as cf
    with cf.ThreadPoolExecutor(int(os.environ.get('JOBS', '6'))) as pool:
        for idx, nb, (bad, ex) in pool.map(one, jobs):
            tot.update(bad)
            print(f'#{idx} boundaries={nb} ' + (' '.join(f'{a}={b}' for a, b in bad.items() if not a.startswith(('flags', 'stackAbove'))) or 'clean'))
            for a, e in ex.items(): print('   ', a, e)
            sys.stdout.flush()
    print('TOTAL scripts', len(jobs))
    for a, b in sorted(tot.items()): print('  ', a, b)

main()
