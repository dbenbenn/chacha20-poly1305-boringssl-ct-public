#!/usr/bin/env python3
"""Precondition edges of the leaf contracts (Def_ChachaPolyCt_Leaf) that no battery run reaches,
by direct calls from crafted states with the pilot's untrusted `leafrun`:
lengths around every block size and vector threshold, misaligned buffers, every memmove overlap,
counters at the 32-bit wrap, misaligned keys, keys and nonces inside the input, AD inside the output,
the NEON paths (192, 512), Poly1305 chains, strings at all difference positions.
Each case checks: returns to x30 with the entry sp; callee-saved x19-x29 and v8-v15 (low) restored;
writes only to the contract's outputs or the stack below the entry sp; the stack used is within the
contract's `need`; the functional clause (against driver/ref.py).
Usage: check_edges.py [SEED]"""
import os, sys, random, subprocess, struct, collections
HERE = os.path.dirname(os.path.abspath(__file__))
DRV = os.path.join(HERE, '..', '..', 'driver')
sys.path.insert(0, DRV)
import ref
RUN = os.path.join(os.environ.get('CT_PILOT', 'pilot'), '.lake/build/bin/leafrun')
ELF = os.path.join(DRV, 'script.elf')
SCR = os.environ.get('SCRATCH', '/tmp')
A = {'memcpy': 0x100d670, 'memmove': 0x100d904, 'memset': 0x100d800, 'strcmp': 0x100da2c,
     'strncmp': 0x100da54, 'memcmp': 0x10061ec, 'hchacha': 0x1004a18, 'chacha20': 0x1004c0c,
     'nohw': 0x1008fe0, 'neon': 0x1009360, 'pinit': 0x100621c, 'pupd': 0x100629c, 'pfin': 0x100658c,
     'kseal': 0x1006a40, 'kopen': 0x1007bc0}
NEED = {'memcpy': 256, 'memmove': 256, 'memset': 256, 'strcmp': 256, 'strncmp': 256, 'memcmp': 256,
        'hchacha': 256, 'chacha20': 2048, 'nohw': 1024, 'neon': 1024, 'pinit': 1024, 'pupd': 1024,
        'pfin': 1024, 'kseal': 1024, 'kopen': 1024}
SP = 0x40010000
STACK = f'z={SP - 0x10000:#x}:{0x10000}'
B1, B2, B3, B4 = 0x50000000, 0x58000000, 0x60000000, 0x68000000
rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
def rb(n): return bytes(rnd.getrandbits(8) for _ in range(n))

cases = []   # (line, kind, expect-function(res) -> error or None, allowed writes)
def add(name, fn, regs, regions, dumps, allowed, check):
    name = f'{len(cases)}:{name}'.replace(' ', '_')
    line = f'{name} {A[fn]:#x} sp={SP:#x} regs=' + ','.join(str(r) for r in regs) + ' ' + STACK + ' ' + \
        ' '.join(regions) + ' ' + ' '.join(f'd={a:#x}:{n}' for a, n in dumps)
    cases.append((name, fn, line, allowed, check))
def R(a, b): return f'r={a:#x}:{b.hex()}' if b else f'z={a:#x}:0'

# memcpy, memset over lengths and alignments
LENS = [0, 1, 2, 3, 7, 8, 9, 15, 16, 17, 31, 32, 33, 47, 48, 63, 64, 65, 95, 96, 97, 127, 128, 129, 255,
        256, 257, 511, 512, 513, 1000, 4095, 4096, 4097, 20000]
for n in LENS:
    for da, sa in [(0, 0), (1, 0), (0, 3), (7, 15), (15, 1)]:
        src = rb(n); d, s = B1 + da, B2 + sa
        add(f'memcpy-{n}-{da}-{sa}', 'memcpy', [d, s, n], [f'z={B1:#x}:{n + 64}', R(s, src)], [(d, n)],
            [(d, n)], lambda r, src=src, d=d: None if r['d'][0] == src and r['x0'] == d else 'copy')
    for da in [0, 1, 8, 63]:
        for c in [0, 0xab]:
            d = B1 + da
            add(f'memset-{n}-{da}-{c}', 'memset', [d, c | 0xffff00, n], [R(B1, rb(n + 128))], [(d, n)],
                [(d, n)], lambda r, n=n, c=c, d=d: None if r['d'][0] == bytes([c]) * n and r['x0'] == d else 'fill')
# memmove: every overlap
for n in [1, 15, 16, 17, 63, 64, 65, 128, 129, 1000, 5000]:
    for k in [-65, -33, -16, -1, 0, 1, 16, 33, 65, n, -n]:
        buf = rb(3 * n + 400); s = B1 + n + 200; d = s + k
        lo = min(s, d); hi = max(s, d) + n
        add(f'memmove-{n}-{k}', 'memmove', [d, s, n], [R(B1, buf)], [(d, n)], [(d, n)],
            lambda r, buf=buf, n=n, d=d: None if r['d'][0] == buf[n + 200:2 * n + 200] and r['x0'] == d else 'move')
# strings
for u, v in [(b'', b''), (b'a', b''), (b'', b'a'), (b'new:', b'new:'), (b'new:x', b'new:'), (b'abc', b'abd'),
             (b'x' * 40, b'x' * 40), (b'x' * 40, b'x' * 39 + b'y'), (b'err', b'err'), (b'erra', b'err'),
             (b'\xff', b'\x01'), (b':p', b':p')]:
    add(f'strcmp-{u[:6]}-{v[:6]}', 'strcmp', [B1, B2], [R(B1, u + b'\0'), R(B2, v + b'\0')], [], [],
        lambda r, u=u, v=v: None if ((r['x0'] & 0xffffffff) == 0) == (u == v) else 'strcmp')
    for n in [0, 1, 2, 3, 4, 5, 6, 40, 41, 100]:
        add(f'strncmp-{u[:6]}-{v[:6]}-{n}', 'strncmp', [B1, B2, n], [R(B1, u + b'\0'), R(B2, v + b'\0')], [], [],
            lambda r, u=u, v=v, n=n: None if ((r['x0'] & 0xffffffff) == 0) == ((u + b'\0')[:n] == (v + b'\0')[:n]) else 'strncmp')
# CRYPTO_memcmp
for n in [0, 1, 15, 16, 17, 33]:
    a = rb(n)
    for pos in [None] + list(range(n)):
        b = bytearray(a)
        if pos is not None: b[pos] ^= 1 << rnd.randrange(8)
        add(f'memcmp-{n}-{pos}', 'memcmp', [B1, B2, n], [R(B1, a), R(B2, bytes(b))], [], [],
            lambda r, eq=(pos is None): None if ((r['x0'] & 0xffffffff) == 0) == eq else 'memcmp')
# hchacha
for i in range(6):
    k, nn = rb(32), rb(16); ka = B2 + (i % 4)
    add(f'hchacha-{i}', 'hchacha', [B1, ka, B3], [f'z={B1:#x}:32', R(ka, k), R(B3, nn)], [(B1, 32)], [(B1, 32)],
        lambda r, k=k, nn=nn: None if r['d'][0] == ref.hchacha20(k, nn) else 'hchacha')
# CRYPTO_chacha_20: lengths, counters at the wrap, aligned and misaligned keys, in place, key/nonce in the input
for n in [1, 63, 64, 65, 127, 128, 191, 192, 193, 255, 256, 257, 511, 512, 513, 767, 768, 1023, 1024, 1025, 4103]:
    for ctr in [0, 1, 2**32 - 1, 2**32 - 2, 2**32 - 5]:
        for mode in ['sep', 'inplace', 'keyin', 'misal']:
            x, k, nn = rb(n), rb(32), rb(12)
            ka = B3 + (1 if mode == 'misal' else 0)
            regions = [R(ka, k), R(B4, nn)]
            if mode == 'inplace':
                regions.append(R(B1, x)); out, inp = B1, B1
            elif mode == 'keyin' and n >= 64:
                x = bytearray(x); x[8:40] = k; x[40:52] = nn; x = bytes(x)
                regions = [R(B1, x), f'z={B2:#x}:{n}']; out, inp = B2, B1; ka, kb = B1 + 8, B1 + 40
            else:
                regions += [R(B1, x), f'z={B2:#x}:{n}']; out, inp = B2, B1
            kaddr = ka if mode != 'keyin' or n < 64 else B1 + 8
            naddr = B4 if mode != 'keyin' or n < 64 else B1 + 40
            add(f'chacha20-{n}-{ctr}-{mode}', 'chacha20', [out, inp, n, kaddr, naddr, ctr | (0xdead << 32)],
                regions, [(out, n)], [(out, n)],
                lambda r, x=x, k=k, nn=nn, ctr=ctr: None if r['d'][0] == ref.chacha20(k, ctr, nn, x) else 'chacha20')
# ctr32 kernels directly (no wrap; nohw from 1, neon from 192)
for fn, lens in [('nohw', [1, 2, 63, 64, 65, 128, 191, 192, 255, 256, 257, 300, 1000]),
                 ('neon', [192, 193, 255, 256, 257, 319, 320, 383, 384, 447, 448, 511, 512, 513, 575, 576,
                           640, 767, 768, 1023, 1024, 1025, 1536, 2048, 4113])]:
    for n in lens:
        for ctr in [0, 7, 2**32 - (n + 63) // 64]:
            for inplace in [False, True]:
                x, k, nn = rb(n), rb(32), rb(12)
                blk = struct.pack('<I', ctr) + nn
                out = B1 if inplace else B2
                regions = [R(B1, x), R(B3, k), R(B4, blk)] + ([] if inplace else [f'z={B2:#x}:{n}'])
                add(f'{fn}-{n}-{ctr}-{inplace}', fn, [out, B1, n, B3, B4], regions, [(out, n)], [(out, n)],
                    lambda r, x=x, k=k, nn=nn, ctr=ctr: None if r['d'][0] == ref.chacha20(k, ctr, nn, x) else fn)
# kernels
for n in [0, 1, 15, 16, 17, 63, 64, 65, 127, 128, 129, 191, 192, 193, 255, 256, 257, 319, 320, 321, 447,
          448, 449, 511, 512, 513, 1000, 4101]:
    for adl in [0, 1, 15, 16, 17, 33, 100]:
        for layout in ['sep', 'inplace', 'adout']:
            if layout == 'adout' and n < adl: continue
            k, nn, x, ad = rb(32), rb(12), rb(n), rb(adl)
            data = k + b'\0' * 4 + nn
            out = B1 if layout == 'inplace' else B2
            regions = [R(B1, x), R(B4, data + b'\0' * 16)]
            if layout != 'inplace':
                regions.append(f'z={B2:#x}:{max(n, 1)}' if layout == 'sep' else R(B2, ad + b'\0' * (n - adl)))
            ada = B2 if layout == 'adout' else B3
            if layout != 'adout': regions.append(R(B3, ad))
            add(f'kopen-{n}-{adl}-{layout}', 'kopen', [out, B1, n, ada, adl, B4], regions, [(out, n), (B4, 16)],
                [(out, n), (B4, 48)],
                lambda r, x=x, k=k, nn=nn, ad=ad, n=n: None if r['d'][1] == ref._tag(k, nn, ad, x) and r['d'][0] == ref.chacha20(k, 1, nn, x) else 'kopen')
            for exl in ([0, 1, 17, 64] if layout == 'sep' and adl in (0, 17) else [0]):
                ex = rb(exl)
                d64 = data + struct.pack('<QQ', B4 + 0x1000, exl)
                regions2 = [g for g in regions if not g.startswith(f'r={B4:#x}')] + [R(B4, d64), R(B4 + 0x1000, ex)]
                add(f'kseal-{n}-{adl}-{layout}-{exl}', 'kseal', [out, B1, n, ada, adl, B4], regions2,
                    [(out, n), (B4, 16)], [(out, n), (B4, 64)],
                    lambda r, x=x, k=k, nn=nn, ad=ad, ex=ex: None if r['d'][0] == ref.chacha20(k, 1, nn, x) and r['d'][1] == ref._tag(k, nn, ad, ref.chacha20(k, 1, nn, x) + ex) else 'kseal')

import re, threading
RESLINE = re.compile(r'^RES (\S+) (.*) (\d+) (\d+) (\d+)$')
def run_cases(cs):
    path = os.path.join(SCR, f'edges-{os.getpid()}-{threading.get_ident()}.txt')
    open(path, 'w').write(''.join(c[2] + '\n' for c in cs))
    out = subprocess.run([RUN, ELF, path], capture_output=True, text=True).stdout
    res = {}
    for l in out.splitlines():
        if not l.startswith('RES '): continue
        head, cs_, d, wr = l.split(' | ')
        f = list(RESLINE.match(head).groups())
        f = ['RES'] + f
        ds = d[2:].split(' ')
        res[f[1]] = dict(st=f[2], x0=int(f[3]), need=int(f[4]), cs=cs_, d=[bytes.fromhex(x) for x in ds],
                         wr=[tuple(int(y) for y in w.split('-')) for w in wr[3:].split(',') if w])
    return res

def inside(lo, hi, regs):
    x = lo
    for a, b in sorted((a, a + n) for a, n in regs):
        if a <= x < b: x = b
    return x >= hi

def check_all(cs):
    bad = collections.Counter(); ex = {}; maxneed = collections.Counter()
    from concurrent.futures import ThreadPoolExecutor
    chunks = [cs[i::8] for i in range(8)]
    with ThreadPoolExecutor(8) as pool:
        results = list(pool.map(run_cases, chunks))
    res = {}
    for r in results: res.update(r)
    for name, fn, line, allowed, check in cs:
        r = res.get(name)
        def fail(k, m=''): bad[k] += 1; ex.setdefault(k, f'{name} {m}'[:300])
        if r is None: fail('noResult:' + fn); continue
        if r['st'] != 'RET': fail('noReturn:' + fn, r['st']); continue
        if r['cs'] != 'cs [] v[]': fail('calleeSaved:' + fn, r['cs'])
        maxneed[fn] = max(maxneed[fn], r['need'])
        if r['need'] > NEED[fn]: fail('need:' + fn, str(r['need']))
        for lo, hi in r['wr']:
            if not inside(lo, hi, allowed): fail('wr:' + fn, f'{lo:#x}-{hi:#x}')
        e = check(r)
        if e: fail('func:' + e)
    return bad, ex, maxneed

if __name__ == '__main__':
    bad, ex, need = check_all(cases)
    print(f'cases {len(cases)} by function', dict(collections.Counter(c[1] for c in cases)))
    print('max stack', dict(need))
    print('failures', dict(bad))
    for k, v in ex.items(): print('  ', k, v)
