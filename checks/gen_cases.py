#!/usr/bin/env python3
"""Cases for the B2 differential test: random v3 scripts (small lengths) and one-token mutations of
them. Checks ref_script against qemu (exit, stdout outside err values) on every case, and writes
cases.txt (tokens | stdin hex) and expected.txt (ref_script verdicts as T/F) for VerdictCheck.lean.
Usage: gen_cases.py N SEED0"""
import os, random, subprocess, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'driver'))
import battery, ref_script
ELF = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'driver', 'script.elf')
battery.BIG = [300]  # keep stdin small for the Lean interpreter
ALPH = ':,-0123456789cxpos' + 'nwitdealvzrgq' + '\x00'

def mutate(tok, rng):
    t = list(tok); k = rng.randrange(3); i = rng.randrange(len(t) + 1)
    if k == 0: t.insert(i, rng.choice(ALPH))
    elif k == 1 and t: del t[min(i, len(t) - 1)]
    elif t: t[min(i, len(t) - 1)] = rng.choice(ALPH)
    return ''.join(t)

n, seed0 = int(sys.argv[1]), int(sys.argv[2])
cases, exp, bad = [], [], 0
for k in range(n):
    rng = random.Random(seed0 + k); toks, want = battery.gen_script(rng)
    stdin = battery.gen_input(toks, want, random.Random(f'{seed0 + k}-a'))
    if rng.random() < 0.5 and toks:
        j = rng.randrange(len(toks)); toks = toks[:j] + [mutate(toks[j], rng)] + toks[j + 1:]
        if rng.random() < 0.3: stdin = stdin[:rng.randrange(len(stdin) + 1)]  # short stdin too
    if any('\x00' in t for t in toks):
        qtoks = [t.split('\x00')[0] for t in toks]  # what the C program sees
    else:
        qtoks = toks
    rx, rout, rv, spans = ref_script.run(qtoks, stdin)
    q = subprocess.run(['qemu-aarch64', ELF] + qtoks, input=stdin, capture_output=True)
    if q.returncode != rx or battery.masked(q.stdout, spans) != rout:
        bad += 1; print('REF/QEMU MISMATCH', seed0 + k, toks, q.returncode, rx)
    cases.append(' '.join('x' + t.encode('latin1').hex() for t in toks) + '|' + stdin.hex())
    exp.append(''.join('T' if v else 'F' for v in rv))
open('cases.txt', 'w').write('\n'.join(cases) + '\n')
open('expected.txt', 'w').write('\n'.join(exp) + '\n')
print(f'{n} cases, ref/qemu mismatches {bad}')
