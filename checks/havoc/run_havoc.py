#!/usr/bin/env python3
"""Randomized-start battery: run the pilot's `havocprobe` on the recorded driver runs.

For every script of the battery log, `havocprobe` replays the run and, at the first K entries of
every function in spec_havoc.txt (and the entries numbered 2^j after them), runs the call to its
stop from the real entry state and from NPERT copies in which every place the call's own
precondition leaves unconstrained is randomized (README.md lists them per family).

Usage: run_havoc.py BATTERY_LOG RUNS_DIR OUT_LOG [N] [K] [NPERT] [JOBS] [SEED]
Writes the probe's output per script (`== #NNNN` headers) to OUT_LOG, then the summary
(summarize.py) to OUT_LOG with `.summary` appended."""
import os, re, sys, subprocess, time
from concurrent.futures import ProcessPoolExecutor, as_completed

HERE = os.path.dirname(os.path.abspath(__file__))
PROBE = os.path.join(os.environ.get('CT_PILOT', 'pilot'), '.lake/build/bin/havocprobe')
ELF = os.path.join(HERE, '..', '..', 'driver', 'script.elf')
SPEC = os.environ.get('HAVOC_SPEC', os.path.join(HERE, 'spec_havoc.txt'))
_MON = os.path.expanduser('~/.claude/skills/monitor/section.py')   # this machine's monitoring page, if any
SEC = ['python3', _MON, 'set', 'ct-chachapoly-havoc'] if os.path.exists(_MON) else ['true']


def run_one(a):
    idx, toks, runs, k, npert, seed = a
    t0 = time.time()
    r = subprocess.run([PROBE, ELF, os.path.join(runs, idx + 'a.in'), '3', '2000000000', SPEC,
                        str(k), str(npert), str(seed + int(idx)), '2', 'script'] + toks,
                       capture_output=True, text=True)
    return idx, r.stdout + (('STDERR ' + r.stderr) if r.stderr else ''), time.time() - t0


def main():
    logp, runs, out = sys.argv[1], sys.argv[2], sys.argv[3]
    n = int(sys.argv[4]) if len(sys.argv) > 4 else 400
    k = int(sys.argv[5]) if len(sys.argv) > 5 else 3
    npert = int(sys.argv[6]) if len(sys.argv) > 6 else 12
    jobs = int(sys.argv[7]) if len(sys.argv) > 7 else 12
    seed = int(sys.argv[8]) if len(sys.argv) > 8 else 20261212
    work = []
    for l in open(logp):
        m = re.match(r'^OK\s+#(\d+) .*?\| (.*?)(?: \| verdicts.*)?\s*$', l)
        if m: work.append((m.group(1), m.group(2).split(), runs, k, npert, seed))
    work = work[:n]
    done = 0; fails = 0; t0 = time.time()
    subprocess.run(SEC + ['--phase', f'scripts=0/{len(work)}:running'], capture_output=True)
    res = {}
    with ProcessPoolExecutor(jobs) as pool:
        futs = [pool.submit(run_one, w) for w in work]
        for f in as_completed(futs):
            idx, txt, dt = f.result()
            res[idx] = (txt, dt)
            done += 1
            fails += sum(1 for l in txt.splitlines() if l.startswith('FAIL'))
            if done % 10 == 0 or done == len(work):
                subprocess.run(SEC + ['--phase', f'scripts={done}/{len(work)}:running:{fails} failing copies, {int(time.time()-t0)} s'],
                               capture_output=True)
    with open(out, 'w') as fh:
        fh.write(f'# run_havoc.py N={len(work)} K={k} NPERT={npert} SEED={seed} jobs={jobs} wall={int(time.time()-t0)} s\n')
        for idx in sorted(res):
            txt, dt = res[idx]
            fh.write(f'== #{idx} {dt:.1f} s\n{txt}')
    subprocess.run(['python3', os.path.join(HERE, 'summarize.py'), out], stdout=open(out + '.summary', 'w'))


if __name__ == '__main__':
    main()
