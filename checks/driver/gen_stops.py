#!/usr/bin/env python3
"""Scripts that stop early, for M17's exit branches (checks/driver/stops/): from the first N battery
runs (HWCAP 3), three kinds per run, each with both secret variants:
  t: standard input truncated at a random length (the same in a and b): exit(2) mid-token;
  m: one random token made malformed (a trailing 'z'): main returns 2 at the epilogue;
  s: one random slot-taking token pointed at slot 99 (unusable): main returns 2.
Writes stops/NNNN{a,b}.in and stops/stops.log in the battery log's format (OK ... | script | verdicts [])."""
import os, random, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
DRV = os.path.join(HERE, '..', '..', 'driver')
N = int(sys.argv[1]) if len(sys.argv) > 1 else 30
out = os.path.join(HERE, 'stops'); os.makedirs(out, exist_ok=True)
rnd = random.Random(7)
log = []
k = 0
for line in open(os.path.join(DRV, 'battery-v3-h3.log')):
    m = re.match(r'OK\s+#(\d+) .*? \| (.*?) \| verdicts', line)
    if not m or k >= 3 * N:
        continue
    idx, script = m.group(1), m.group(2).split()
    a = open(os.path.join(DRV, 'runs-v3-h3', idx + 'a.in'), 'rb').read()
    b = open(os.path.join(DRV, 'runs-v3-h3', idx + 'b.in'), 'rb').read()
    if len(a) < 2:
        continue
    L = rnd.randrange(1, len(a))
    variants = [('t', script, a[:L], b[:L])]
    j = rnd.randrange(len(script))
    variants.append(('m', script[:j] + [script[j] + 'z'] + script[j + 1:], a, b))
    js = [i for i, t in enumerate(script) if re.match(r'(seal|open|scatter|gather|sealv|openv|openvd|zero|free|aead|getiv|taglen):\d+', t)]
    if js:
        j = rnd.choice(js)
        variants.append(('s', script[:j] + [re.sub(r'^(\w+):\d+', r'\1:99', script[j])] + script[j + 1:], a, b))
    for kind, sc, sa, sb in variants:
        nm = f'{k:04d}'
        open(os.path.join(out, nm + 'a.in'), 'wb').write(sa)
        open(os.path.join(out, nm + 'b.in'), 'wb').write(sb)
        log.append(f'OK  #{nm} kind={kind} from={idx} | {" ".join(sc)} | verdicts []')
        k += 1
open(os.path.join(out, 'stops.log'), 'w').write('\n'.join(log) + '\n')
print(k, 'cases')
