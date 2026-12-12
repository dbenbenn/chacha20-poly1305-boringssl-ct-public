#!/usr/bin/env python3
"""Execute the two frame clauses tightened in the gap review (2026-12-11, Ctx C13, C15)
on battery scripts with the pilot's `callprobe` (spec_api.txt):
  C15  EVP_AEAD_CTX_seal, _open, _seal_scatter, _open_gather, _sealv, _openv, _openv_detached leave the
       576 bytes of the context object unchanged (ObjKept);
  C13  EVP_AEAD_CTX_open that returns 1 writes no byte of `out` at or beyond `in_len` (x7).
Usage: check_ctxframe.py BATTERY_LOG RUNS_DIR N [HWCAP] [JOBS]"""
import os, re, sys, subprocess, collections
from concurrent.futures import ProcessPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from check_calls import ENTER, RET, parse_bufs, PROBE, ELF
SPEC = os.path.join(HERE, 'spec_api.txt')

def check(text):
    bad = collections.Counter(); ex = {}; n = collections.Counter(); open_ = {}
    def fail(k, v): bad[k] += 1; ex.setdefault(k, v)
    for l in text.splitlines():
        l = l.split(' | os ')[0]
        m = ENTER.match(l)
        if m:
            i, nm, dep, sp, x30, rs, st, bs = m.groups()
            open_[i] = dict(name=nm, r=[int(x) for x in rs.split()], b=parse_bufs(bs)); continue
        m = RET.match(l)
        if m:
            i, nm, x0, need, status, cs, v, bs, wr = m.groups()
            e = open_.pop(i, None)
            if e is None: fail('retNoEnter', l[:100]); continue
            if status != 'Arm64.ExecStatus.Running': n['ended:' + nm] += 1; continue
            n[nm] += 1
            b = parse_bufs(bs)
            if e['b']['ctx'][2] != b['ctx'][2]: fail('ctxChanged:' + nm, l[:120])
            if nm == 'api_open' and int(x0) & 0xffffffff == 1:
                n['api_open_ok'] += 1
                out, mx = e['b']['o'][0], e['b']['o'][1]; inlen = e['r'][7]
                for w in (w for w in wr.split(',') if w):
                    lo, hi = (int(x) for x in w.split('-'))
                    if max(lo, out + inlen) < min(hi, out + mx):
                        fail('openBeyondInLen', f'{lo:#x}-{hi:#x} out {out:#x}+{mx} in_len {inlen}')
            continue
        if l.startswith(('ERROR', 'END stuck', 'END fuel')): fail('run', l[:200])
    return bad, ex, n

def run_one(args):
    idx, toks, runs, hw = args
    r = subprocess.run([PROBE, ELF, os.path.join(runs, idx + 'a.in'), hw, '2000000000', SPEC, 'script'] + toks,
                       capture_output=True, text=True)
    return (idx,) + check(r.stdout)

def main():
    logp, runs, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
    hw = sys.argv[4] if len(sys.argv) > 4 else '3'
    jobs = int(sys.argv[5]) if len(sys.argv) > 5 else 6
    work = []
    for l in open(logp):
        m = re.match(r'^OK\s+#(\d+) .*?\| (.*?)(?: \| verdicts.*)?\s*$', l)
        if m: work.append((m.group(1), m.group(2).split(), runs, hw))
    work = work[:N]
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
