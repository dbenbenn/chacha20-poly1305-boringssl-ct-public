#!/usr/bin/env python3
"""Execute the shared environment (session 13: `EnvOk` at entry, `EnvKept` at the return) and `StaysNested`
for every watched call of every spec (leaf, api, sys, alias), the pilot's `callprobe` tracks the
highest `sp` and whether any `pc` lies in `main` ([0x1001704, 0x100297c)) on the states from the
entry up to (not including) the matching return, and prints `BELOWFAIL` when either happens.
Usage: check_below.py BATTERY_LOG RUNS_DIR N [HWCAP] [JOBS]"""
import os, re, sys, subprocess, collections
from concurrent.futures import ProcessPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
PROBE = os.path.join(os.environ.get('CT_PILOT', 'pilot'), '.lake/build/bin/callprobe')
ELF = os.path.join(HERE, '..', '..', 'driver', 'script.elf')
SPECS = os.environ.get('SPECS', 'spec_leaf.txt spec_api.txt spec_sys.txt spec_below_extra.txt').split()

def run_one(a):
    idx, toks, runs, hw = a
    rets = collections.Counter(); fails = []; errs = []
    for sp in SPECS:
        r = subprocess.run([PROBE, ELF, os.path.join(runs, idx + 'a.in'), hw, '2000000000',
                            os.path.join(HERE, sp), 'script'] + toks, capture_output=True, text=True)
        for l in r.stdout.splitlines():
            if l.startswith('RET '): rets[l.split()[2]] += 1
            elif l.startswith(("BELOWFAIL", "ENVFAIL")): fails.append(f'{sp}: {l}')
            elif l.startswith(('ERROR', 'END stuck', 'END fuel')): errs.append(f'{sp}: {l[:200]}')
    return idx, rets, fails, errs

def main():
    logp, runs, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
    hw = sys.argv[4] if len(sys.argv) > 4 else '3'
    jobs = int(sys.argv[5]) if len(sys.argv) > 5 else 6
    work = []
    for l in open(logp):
        m = re.match(r'^OK\s+#(\d+) .*?\| (.*?)(?: \| verdicts.*)?\s*$', l)
        if m: work.append((m.group(1), m.group(2).split(), runs, hw))
    work = work[:n]
    tot = collections.Counter(); nf = 0; ne = 0
    with ProcessPoolExecutor(jobs) as pool:
        for idx, rets, fails, errs in pool.map(run_one, work):
            tot += rets
            for f in fails[:5]: print('BAD', idx, f)
            for e in errs[:3]: print('RUNERR', idx, e)
            nf += len(fails); ne += len(errs)
    print(f'scripts {len(work)} returns checked {sum(tot.values())} belowfail+envfail {nf} runerr {ne}')
    print('returns', dict(sorted(tot.items())))

if __name__ == '__main__':
    main()
