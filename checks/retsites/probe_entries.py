#!/usr/bin/env python3
"""Collect callprobe ENTER lines (entry, x30) over battery scripts, for tools/return_sites.py.
Usage: probe_entries.py BATTERY_LOG RUNS N SPEC... > enters.log"""
import os, re, sys, subprocess
from concurrent.futures import ProcessPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
PROBE = os.path.join(os.environ.get('CT_PILOT', 'pilot'), '.lake/build/bin/callprobe')
ELF = os.path.join(HERE, '../../driver/script.elf')
logp, runs, n, specs = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4:]
work = []
for l in open(logp):
    m = re.match(r'^OK\s+#(\d+) .*?\| (.*?)(?: \| verdicts.*)?\s*$', l)
    if m: work.append((m.group(1), m.group(2).split()))
work = work[:n]
def one(arg):
    idx, toks = arg
    out = []
    for sp in specs:
        r = subprocess.run([PROBE, ELF, os.path.join(runs, idx + 'a.in'), '3', '2000000000', sp, 'script'] + toks,
                           capture_output=True, text=True)
        out += [l.split(' | ')[0] for l in r.stdout.splitlines() if l.startswith('ENTER ')]
    return out
with ProcessPoolExecutor(6) as pool:
    for out in pool.map(one, work):
        for l in out: print(l)
