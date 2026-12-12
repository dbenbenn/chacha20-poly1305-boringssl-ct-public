#!/usr/bin/env python3
"""Execute ApiPre's aliasing clause (Def_ChachaPolyCt_Ctx, session 11, q769) at every public AEAD
call and glue method call of battery scripts, with the pilot's `callprobe` (spec_alias.txt):
every output is disjoint from every input, except its own input (Om/Im; iovec j's Ov{j}/Iv{j})
at the same start; outputs pairwise disjoint. Zero-length buffers are disjoint from everything.
Usage: check_alias.py BATTERY_LOG RUNS_DIR N [HWCAP] [JOBS]"""
import os, re, sys, subprocess, collections
from concurrent.futures import ProcessPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
DRV = os.path.join(HERE, '..', '..', 'driver')
PROBE = os.path.join(os.environ.get('CT_PILOT', 'pilot'), '.lake/build/bin/callprobe')
ELF = os.path.join(DRV, 'script.elf')
SPEC = os.path.join(HERE, 'spec_alias.txt')
ENTER = re.compile(r'^ENTER (\d+) (\S+) .*?\| b ?(.*?) \| os')

def bufs(s):
    out = {}
    for item in s.split():
        n, v = item.split('=', 1); a, l, _ = v.split(':', 2)
        out[n] = (int(a), int(l))
    return out

def disj(x, y):
    return x[1] == 0 or y[1] == 0 or x[0] + x[1] <= y[0] or y[0] + y[1] <= x[0]

def own(o, i):
    """The in-place pairs: Om/Im, Ov{j}/Iv{j}."""
    return (o == 'Om' and i == 'Im') or (o.startswith('Ov') and i == 'Iv' + o[2:])

def check(text):
    bad = collections.Counter(); ex = {}; n = collections.Counter(); inplace = collections.Counter()
    for l in text.splitlines():
        m = ENTER.match(l)
        if not m: continue
        name, b = m.group(2), bufs(m.group(3))
        n[name] += 1
        outs = {k: v for k, v in b.items() if k.startswith('O')}
        ins = {k: v for k, v in b.items() if k.startswith('I')}
        for o, ov in outs.items():
            for i, iv in ins.items():
                if disj(ov, iv): continue
                if own(o, i) and ov[0] == iv[0]: inplace[name] += 1; continue
                bad[f'{name}:{o}/{i}'] += 1; ex.setdefault(f'{name}:{o}/{i}', l[:300])
        ks = list(outs)
        for x in range(len(ks)):
            for y in range(x + 1, len(ks)):
                if not disj(outs[ks[x]], outs[ks[y]]):
                    bad[f'{name}:outs'] += 1; ex.setdefault(f'{name}:outs', l[:300])
    return bad, ex, n, inplace

def run_one(args):
    idx, toks, runs, hw = args
    r = subprocess.run([PROBE, ELF, os.path.join(runs, idx + 'a.in'), hw, '2000000000', SPEC, 'script'] + toks,
                       capture_output=True, text=True)
    return (idx,) + check(r.stdout)

def main():
    logp, runs, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
    hw = sys.argv[4] if len(sys.argv) > 4 else '3'
    jobs = int(sys.argv[5]) if len(sys.argv) > 5 else 6
    work = []
    for l in open(logp):
        m = re.match(r'^OK\s+#(\d+) .*?\| (.*?)(?: \| verdicts.*)?\s*$', l)
        if m: work.append((m.group(1), m.group(2).split(), runs, hw))
    work = work[:n]
    bad = collections.Counter(); ex = {}; cnt = collections.Counter(); ip = collections.Counter(); badruns = 0
    with ProcessPoolExecutor(jobs) as pool:
        for idx, b, e, c, i in pool.map(run_one, work):
            if b: badruns += 1; print('BAD', idx, dict(b))
            bad += b; cnt += c; ip += i
            for k, v in e.items(): ex.setdefault(k, f'#{idx}: {v}')
    print(f'scripts {len(work)} clean {len(work) - badruns}')
    print('calls', dict(sorted(cnt.items())))
    print('in place (own input, same start)', dict(sorted(ip.items())))
    print('failures', dict(bad))
    for k, v in ex.items(): print('  ', k, v)

if __name__ == '__main__':
    main()
