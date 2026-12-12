#!/usr/bin/env python3
"""Glue (M13/M14, lib/Def_ChachaPolyCt_Glue.lean) secret-place check, adapted from check_ctx.py:
the four AEAD methods are watched under the names lowdiff dumps iovec arrays for
(sealv methods as EVP_AEAD_CTX_sealv, openv_detached methods as EVP_AEAD_CTX_openv_detached; the
outputs are the iovecs' outs and, for sealv, (out_tag, max_out_tag_len) = (x3, x4)).
ORIGINAL DOCSTRING: Ctx-family secret-place check on lowdiff runs (lib/Def_ChachaPolyCt_Ctx.lean, `apiSecOut`).

At every outermost public-API call (EVP_AEAD_CTX_*), with D0 = the memory differing between the two
secret variants at entry, checks that the memory differing at the return lies in
  D0 ∪ outputs ∪ stack (>= 0x7ff000000000) ∪ the context object
minus what the contract removes (zero: the object; free: the whole block [q-8, q+576)). Outputs:
seal/open (out, max_out_len); seal_scatter (out, in_len), (out_tag, max_out_tag_len); open_gather
(out, in_len); sealv/openv/openv_detached: every iovec's out (len), and sealv's (out_tag, max).
`new`'s object is the returned block. Also: no differing byte at any API entry lies outside live
blocks and the stack (the contracts' `CallerMem`), and the call's argument registers never differ.
Usage: check_ctx.py BATTERY_LOG RUNS_DIR N HWCAP"""
import os, re, subprocess, sys, collections, concurrent.futures as cf
HERE = os.path.dirname(os.path.abspath(__file__))
LOWDIFF = os.path.join(os.environ.get('CT_PILOT', 'pilot'), '.lake/build/bin/lowdiff')
ELF = os.path.join(HERE, '..', '..', 'driver', 'script.elf')
WATCH = os.path.join(HERE, 'watch_glue.txt')
STACK_LO = 0x7ff000000000
CTX = 576
ALLOC = {'malloc', 'calloc', 'realloc', 'free'}
NARGS = {'new': 4, 'init': 6, 'init_with_direction': 6, 'cleanup': 1, 'free': 1, 'zero': 1, 'aead': 1,
         'get_iv': 3, 'tag_len': 4}                     # every other EVP_AEAD_CTX_* takes >= 8
LINE = re.compile(r'^(ENTER|RET) (\S+) .*?x0=(\S+)(?: x1=(\S+))?(?: x2=(\S+))? \| r:\[(.*?)\].*?mem:\[(.*?)\]'
                  r'(?:.*## xs=(\S*) st=(\S*) iov=(\S*))?')


def ranges(m):
    return [tuple(int(x, 16) for x in r.split('-')) for r in m.split(',') if r]


def covered(lo, hi, allow):
    """first address in [lo, hi) not covered by the intervals `allow`, or None"""
    a = lo
    while a < hi:
        if a >= STACK_LO: return None
        nxt = None
        for l, h in allow:
            if l <= a < h: nxt = h if nxt is None else max(nxt, h)
        if nxt is None: return a
        a = nxt
    return None


def minus(ivs, l0, h0):
    out = []
    for l, h in ivs:
        if h <= l0 or l >= h0: out.append((l, h))
        else:
            if l < l0: out.append((l, l0))
            if h > h0: out.append((h0, h))
    return out


def outs_of(name, x, st, iov):
    o = []
    if name in ('EVP_AEAD_CTX_seal', 'EVP_AEAD_CTX_open'): o.append((x[1], x[3]))
    elif name == 'EVP_AEAD_CTX_seal_scatter': o += [(x[1], st[0]), (x[2], x[4])]
    elif name == 'EVP_AEAD_CTX_open_gather': o.append((x[1], x[5]))
    elif name in ('EVP_AEAD_CTX_sealv', 'EVP_AEAD_CTX_openv', 'EVP_AEAD_CTX_openv_detached'):
        o += iov
        if name == 'EVP_AEAD_CTX_sealv': o.append((x[3], x[4]))
    return [(a, a + n) for a, n in o if n]


def check(out):
    live = {}; adepth = 0; apend = []; api = None; bad = collections.Counter(); ex = {}; ncalls = collections.Counter()
    for l in out.splitlines():
        m = LINE.match(l)
        if not m: continue
        kind, name, x0, x1, x2, regs, mem, xs, st, iov = m.groups()
        x0 = int(x0, 16); x1 = int(x1, 16) if x1 else 0; x2 = int(x2, 16) if x2 else 0
        name = {'default_malloc': 'malloc'}.get(name, name)
        if name in ALLOC:
            if kind == 'ENTER':
                adepth += 1
                if adepth == 1: apend.append((name, x0, x1))
            else:
                adepth -= 1
                if adepth == 0:
                    n0, a0, a1 = apend.pop()
                    if n0 == 'malloc' and x0: live[x0] = a0
                    elif n0 == 'calloc' and x0: live[x0] = a0 * a1
                    elif n0 == 'realloc':
                        live.pop(a0, None)
                        if x0: live[x0] = a1
                    elif n0 == 'free': live.pop(a0, None)
            continue
        if not name.startswith('EVP_AEAD_CTX_'): continue
        D = ranges(mem)
        if kind == 'ENTER':
            if api is not None: continue          # nested API call (seal -> sealv, ...)
            x = [x0, x1, x2] + [int(v, 16) for v in xs.split(',')]
            stv = [int(v, 16) for v in st.split(',')]
            iv = [(int(a, 16), int(n)) for a, n in (e.split(':') for e in iov.split(',') if e)] if iov else []
            na = 7 if name == 'EVP_AEAD_CTX_openv_detached' else 8   # the open methods ignore x7 (Glue: free := [7])
            if any(int(r) < na for r in regs.replace(' ', '').split(',') if r):
                bad['argreg-secret:' + name] += 1; ex.setdefault('argreg:' + name, l[:300])
            lv = [(p, p + n) for p, n in live.items()]
            for lo, hi in D:
                a = covered(lo, hi, lv)
                if a is not None: bad['enter-outside:' + name] += 1; ex.setdefault('enter-outside:' + name, f'{hex(a)} {l[:300]}'); break
            api = (name, x, stv, iv, D, l)
            ncalls[name] += 1
        else:
            if api is None or api[0] != name: continue
            name0, x, stv, iv, D0, l0 = api; api = None
            allow = list(D0) + outs_of(name0, x, stv, iv)
            q = x0 if name0 == 'EVP_AEAD_CTX_new' else x[0]
            if q and name0 not in ('EVP_AEAD_CTX_free',): allow.append((q, q + CTX))
            if name0 == 'EVP_AEAD_CTX_zero': allow = minus(allow, q, q + CTX)
            if name0 == 'EVP_AEAD_CTX_free': allow = minus(allow, q - 8, q + CTX)
            for lo, hi in D:
                a = covered(lo, hi, allow)
                if a is not None: bad['ret-outside:' + name0] += 1; ex.setdefault('ret-outside:' + name0, f'{hex(a)} {l[:300]} <= {l0[:200]}'); break
    return bad, ex, ncalls


def one(job):
    idx, toks, runs, hw = job
    r = subprocess.run([LOWDIFF, ELF, os.path.join(runs, idx + 'a.in'), os.path.join(runs, idx + 'b.in'),
                        hw, '500000000', WATCH, 'script'] + toks, capture_output=True, text=True)
    return idx, check(r.stdout)


def main():
    logp, runs, n, hw = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
    jobs = []
    for l in open(logp):
        if l.startswith('OK') and len(jobs) < n:
            jobs.append((l.split()[1][1:], l.split(' | ')[1].split(), runs, hw))
    tot = collections.Counter(); calls = collections.Counter()
    with cf.ThreadPoolExecutor(int(os.environ.get('JOBS', '6'))) as pool:
        for idx, (bad, ex, nc) in pool.map(one, jobs):
            tot.update(bad); calls.update(nc)
            print(f'#{idx} ' + (' '.join(f'{a}={b}' for a, b in bad.items()) or 'clean'))
            for a, e in ex.items(): print('   ', a, e)
            sys.stdout.flush()
    print('API calls', dict(calls))
    print('TOTAL scripts', len(jobs), dict(tot) or 'clean')


main()
