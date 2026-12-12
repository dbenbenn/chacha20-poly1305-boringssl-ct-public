#!/usr/bin/env python3
"""Targeted scripts for the heap family's large-block paths (individual mmap, mremap growth,
refunds), which the random battery never reaches. Writes big/NNNN.in (random stdin, longer than
any script reads) and big/scripts.json."""
import json, os, random
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, 'big')
zeros = lambda k: ','.join(['0'] * k)
S = [
  'new:c:32:0 seal:0:12:0:16:200000 free:0',
  'new:c:32:0 seal:0:12:0:16:131052 seal:0:12:0:16:131051 free:0',
  'new:c:32:0 seal:0:12:0:16:16777216 free:0',
  'new:c:32:0 seal:0:12:0:16:67108864 open:0:12:0:32:33554432 free:0',
  'new:x:32:0 ' + ' '.join(f'seal:0:24:0:16:{300000 + 4096 * i}' for i in range(8)) + ' free:0',
  'new:c:32:0 sealv:0:12:16:' + zeros(17000) + ':16 free:0',
  'new:c:32:0 openv:0:12:' + zeros(3) + ':' + ','.join(['1'] * 20000) + ' free:0',
  'init:c:32:0 ' + 'new:c:32:0 ' * 300 + 'free:0 free:5 seal:3:12:0:16:500000 err clear',
  # VA cap option (c): a peak of 401 contexts drained to one (meta areas stay at the peak), then every
  # size range churned so classes bounce and keep their last group
  'new:c:32:0 ' + 'new:c:32:0 ' * 400 + ' '.join(f'free:{k}' for k in range(1, 401)) + ' ' +
    ' '.join(f'seal:0:12:{a}:{n}:{n + 16}' for _ in range(12)
             for a, n in [(0, 1), (5, 40), (100, 300), (700, 1500), (3000, 6000), (9000, 20000), (0, 60000), (0, 125000)]),
  # past the old never-refunded cap (2,046 one-shot seals)
  'new:c:32:0 ' + ' '.join(f'seal:0:12:{i % 7}:{16 + i % 50}:{40 + i % 50}' for i in range(2500)) + ' free:0',
  # one token with 30,000 chunks live at once
  'new:c:32:0 sealv:0:12:16:-:' + ','.join(str(1 + i % 37) for i in range(30000)) + ' free:0',
]
os.makedirs(OUT, exist_ok=True)
rng = random.Random(7)
for i, s in enumerate(S):
    open(os.path.join(OUT, f'{i:04d}.in'), 'wb').write(bytes(rng.getrandbits(8) for _ in range(200000)))
json.dump([{'i': i, 'script': s} for i, s in enumerate(S)], open(os.path.join(OUT, 'scripts.json'), 'w'), indent=1)
print(len(S))
