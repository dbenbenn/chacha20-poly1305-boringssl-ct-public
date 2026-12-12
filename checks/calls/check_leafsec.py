#!/usr/bin/env python3
"""The secrecy half of the leaf contracts (Def_ChachaPolyCt_Leaf: PlainPre/plainSecOut, copySecOut,
memset) on pairs of secret variants: run the pilot's `lowdiff` with the leaf functions watched and
check, taking the secret places at each entry to be exactly where the two runs differ there:
  ENTER: the public argument registers (nregs) and x30 agree; strcmp/strncmp strings and the seal
         kernel's extra-ciphertext words agree;
  RET:   every differing register is a caller-saved x0-x18 (minus the public results) or differed
         at entry; no low half of v8-v15 differs unless it did at entry (lowdiff reports whole
         v registers, so v8-v15 are only flagged when they did not differ at entry);
         every differing byte differed at entry (outside the outputs), or lies in an output, or in
         the stack below the entry sp; memset leaves its bytes equal; memcpy/memmove output bytes
         differ only where the source byte differed at entry.
Usage: check_leafsec.py BATTERY_LOG RUNS_DIR N [HWCAP] [JOBS]"""
import os, re, sys, subprocess, collections
from concurrent.futures import ProcessPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
DRV = os.path.join(HERE, '..', '..', 'driver')
LOWDIFF = os.path.join(os.environ.get('CT_PILOT', 'pilot'), '.lake/build/bin/lowdiff')
ELF = os.path.join(DRV, 'script.elf')
WATCH = os.path.join(HERE, 'watch_leaf.txt')

# name: (nregs, pubRet, outputs(regs, stackwords) -> [(addr, len)], public inputs -> [(addr, len)])
def R(r, i): return r[i]
FUN = {
    'memcpy': (3, {0}, lambda r: [(r[0], r[2])], lambda r: []),
    'memmove': (3, {0}, lambda r: [(r[0], r[2])], lambda r: []),
    'memset': (3, {0}, lambda r: [(r[0], r[2])], lambda r: []),
    'strcmp': (2, {0}, lambda r: [], None),
    'strncmp': (3, {0}, lambda r: [], None),
    'CRYPTO_memcmp': (3, set(), lambda r: [], lambda r: []),
    'hchacha': (3, set(), lambda r: [(r[0], 32)], lambda r: []),
    'chacha20': (6, set(), lambda r: [(r[0], r[2])], lambda r: []),
    'ctr32_neon': (5, set(), lambda r: [(r[0], r[2])], lambda r: []),
    'ctr32_nohw': (5, set(), lambda r: [(r[0], r[2])], lambda r: []),
    'poly_init': (2, set(), lambda r: [(r[0], 512)], lambda r: []),
    'poly_update': (3, set(), lambda r: [(r[0], 512)], lambda r: []),
    'poly_finish': (2, set(), lambda r: [(r[0], 512), (r[1], 16)], lambda r: []),
    'kseal': (6, set(), lambda r: [(r[0], r[2]), (r[5], 64)], lambda r: [(r[5] + 48, 16)]),
    'kopen': (6, set(), lambda r: [(r[0], r[2]), (r[5], 48)], lambda r: []),
}
ADDR = {'memcpy': 0x100d670, 'memmove': 0x100d904, 'memset': 0x100d800, 'strcmp': 0x100da2c,
        'strncmp': 0x100da54, 'CRYPTO_memcmp': 0x10061ec, 'hchacha': 0x1004a18, 'chacha20': 0x1004c0c,
        'ctr32_neon': 0x1009360, 'ctr32_nohw': 0x1008fe0, 'poly_init': 0x100621c,
        'poly_update': 0x100629c, 'poly_finish': 0x100658c, 'kseal': 0x1006a40, 'kopen': 0x1007bc0}

LINE = re.compile(r'^(ENTER|RET) (\S+) (\d+) (\d+) (0x[0-9a-f]+)(.*?)\| r:\[(.*?)\] v:\[(.*?)\]( f)? mem:\[(.*?)\] perm:\[(.*?)\] os:\[(.*?)\](.*)$')

def ivs(s):
    out = []
    for rg in s.split(','):
        if rg:
            lo, hi = (int(x, 16) for x in rg.split('-')); out.append((lo, hi))
    return out

def in_any(a, regions): return any(lo <= a < lo + n for lo, n in regions)

def check(text):
    bad = collections.Counter(); ex = {}; n = collections.Counter()
    def fail(k, m): bad[k] += 1; ex.setdefault(k, m[:300])
    st = []
    for l in text.splitlines():
        if l.startswith(('DIVERGE', 'ERROR', 'FUEL')): fail('run', l); continue
        m = LINE.match(l)
        if not m: continue
        kind, name, depth, step, sp, rest, regs, vregs, fl, mem, perm, osd, tail = m.groups()
        rs = {int(x) for x in regs.split(',') if x.strip()}
        vs = {int(x) for x in vregs.split(',') if x.strip()}
        mems = ivs(mem); sp = int(sp, 16)
        if kind == 'ENTER':
            a = dict(re.findall(r'(x\d)=(0x[0-9a-f]+)', rest))
            xs = re.search(r'xs=([0-9a-fx,]+)', tail).group(1).split(',')
            r = [int(a['x0'], 16), int(a['x1'], 16), int(a['x2'], 16)] + [int(x, 16) for x in xs]
            nregs, pubret, outs, pubins = FUN[name]
            n[name] += 1
            if any(i in rs for i in range(nregs)) or 30 in rs: fail('argSecret:' + name, l)
            pub = pubins(r) if pubins else []
            for lo, hi in mems:
                for x in range(lo, hi):
                    if in_any(x, pub): fail('pubInput:' + name, l); break
            st.append(dict(name=name, r=r, sp=sp, rs=rs, vs=vs, mems=mems))
            continue
        e = st.pop() if st and st[-1]['name'] == name else None
        if e is None: fail('unmatched:' + name, l); continue
        nregs, pubret, outs, _ = FUN[name]
        for i in rs:
            if i in e['rs']: continue
            if i <= 18 and i not in pubret: continue
            fail('reg:' + name, f'x{i} ' + l)
        for i in vs:
            if 8 <= i <= 15 and i not in e['vs']: fail('v8_15:' + name, l)
        o = outs(e['r'])
        def was(x): return any(lo <= x < hi for lo, hi in e['mems'])
        for lo, hi in mems:
            for x in range(lo, min(hi, lo + 1 << 20)):
                if lo >= 0x7ff000000000 and x < e['sp']: continue  # stack below the entry sp
                if in_any(x, o):
                    if name == 'memset': fail('memsetDiffers', l); break
                    if name in ('memcpy', 'memmove'):
                        src = e['r'][1] + (x - e['r'][0])
                        if not was(src): fail('copyTaint:' + name, f'{x:#x} ' + l); break
                    continue
                if not was(x): fail('mem:' + name, f'{x:#x} ' + l); break
    return bad, ex, n

def run_one(args):
    idx, toks, runs, hw = args
    r = subprocess.run([LOWDIFF, ELF, os.path.join(runs, idx + 'a.in'), os.path.join(runs, idx + 'b.in'),
                        hw, '2000000000', WATCH, 'script'] + toks, capture_output=True, text=True)
    return (idx,) + check(r.stdout)

def main():
    if not os.path.exists(WATCH):
        open(WATCH, 'w').write(''.join(f'{a:#x} {nm}\n' for nm, a in ADDR.items()))
    logp, runs, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
    hw = sys.argv[4] if len(sys.argv) > 4 else '3'
    jobs = int(sys.argv[5]) if len(sys.argv) > 5 else 6
    work = []
    for l in open(logp):
        m = re.match(r'^OK\s+#(\d+) .*?\| (.*?)(?: \| verdicts.*)?\s*$', l)
        if m: work.append((m.group(1), m.group(2).split(), runs, hw))
    work = work[:n]
    bad = collections.Counter(); ex = {}; cnt = collections.Counter(); badruns = 0
    with ProcessPoolExecutor(jobs) as pool:
        for idx, b, e, c in pool.map(run_one, work):
            if b: badruns += 1; print('BAD', idx, dict(b))
            bad += b; cnt += c
            for k, v in e.items(): ex.setdefault(k, f'#{idx}: {v}')
    print(f'scripts {len(work)} clean {len(work) - badruns}')
    print('calls', dict(sorted(cnt.items())))
    print('failures', dict(bad))
    for k, v in ex.items(): print('  ', k, v)

if __name__ == '__main__':
    main()
