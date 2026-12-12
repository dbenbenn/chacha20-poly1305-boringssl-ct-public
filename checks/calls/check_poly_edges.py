#!/usr/bin/env python3
"""Poly1305 chains (Def_ChachaPolyCt_Leaf, M12) by direct calls with `leafrun`: init, a run of
updates of edge lengths, finish, the state bytes carried from call to call; state at aligned and
misaligned addresses. Checks returns, callee-saved registers, writes (state, tag, stack), stack
need, and the tag = RFC 8439 poly1305 of the concatenated inputs. Also runs the seal/open kernels
with an AD length of 2^63 + 5 (the finding behind KPre's `adLen < 2^63`).
Usage: check_poly_edges.py"""
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_edges as E
rnd = random.Random(11)
seqs = []
for i, (qoff, lens) in enumerate([(0, [0]), (8, [1]), (16, [15, 1]), (63, [16, 16, 16]), (0, [17, 33, 64]),
                                  (5, [31, 32, 1000]), (0, [64, 65, 0, 3]), (24, [128, 129, 4096]),
                                  (0, [2, 2, 2, 2, 2, 2]), (40, [100, 0, 300])]):
    seqs.append(dict(q=E.B1 + qoff, key=E.rb(32), ins=[E.rb(n) for n in lens], st=bytes(512 + 64), msg=b''))
def step(kind, s, x):
    E.cases.clear()
    q = s['q']; base = E.B1
    regions = [f"r={base:#x}:{s['st'].hex()}"]
    if kind == 'pinit':
        E.add('p', 'pinit', [q, E.B2], regions + [E.R(E.B2, s['key'])], [(base, 512 + 64)], [(q, 512)], lambda r: None)
    elif kind == 'pupd':
        E.add('p', 'pupd', [q, E.B2, len(x)], regions + [E.R(E.B2, x)], [(base, 512 + 64)], [(q, 512)], lambda r: None)
    else:
        E.add('p', 'pfin', [q, E.B3], regions + [f'z={E.B3:#x}:16'], [(base, 512 + 64), (E.B3, 16)],
              [(q, 512), (E.B3, 16)], lambda r, s=s: None if r['d'][1] == E.ref.poly1305(s['key'], s['msg']) else 'poly')
    return list(E.cases)
bad = {}
total = 0
for s in seqs:
    calls = [('pinit', None)] + [('pupd', x) for x in s['ins']] + [('pfin', None)]
    for kind, x in calls:
        cs = step(kind, s, x)
        res = E.run_cases(cs)
        r = res[cs[0][0]]
        b, ex, _ = E.check_all(cs)
        total += 1
        for k, v in ex.items(): bad.setdefault(k, v)
        if r['st'] != 'RET': break
        s['st'] = r['d'][0]
        if kind == 'pupd': s['msg'] += x
print('poly calls', total, 'failures', bad)
# the AD-length finding: AD length 2^63 + 5, one mapped byte at ad + len - 1
E.cases.clear()
adl = 2**63 + 5; ad = E.B3
k, nn = E.rb(32), E.rb(12)
data = k + b'\0' * 4 + nn
for fn in ['kopen', 'kseal']:
    d = data + (b'\0' * 16)
    E.add(f'big-{fn}', fn, [E.B2, E.B1, 16, ad, adl, E.B4],
          [E.R(E.B1, E.rb(16)), f'z={E.B2:#x}:16', E.R(E.B4, d), E.R(ad, b'\x01'), f'z={(ad + adl - 1) % 2**64:#x}:1'],
          [(E.B4, 16)], [(E.B2, 16), (E.B4, 64)], lambda r: None)
res = E.run_cases(list(E.cases))
for n, r in res.items(): print('AD 2^63+5:', n, r['st'], 'steps-free tag', r['d'][0].hex())
