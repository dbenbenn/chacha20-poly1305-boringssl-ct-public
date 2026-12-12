#!/usr/bin/env python3
"""Execute the heap and error-queue families' clauses (lib/Def_ChachaPolyCt_{Heap,ErrQ}.lean) on the battery.

For each battery run (driver/runs-v3-h{3,0}: script + stdin), runs the pilot's untrusted
`heapprobe` and checks:
  INIT    every conjunct of `HeapInit` at main's entry;
  STACK   every outermost allocator call uses at most `heapStackNeed` bytes below its entry sp;
  BLOCK   returned blocks are nonzero, 16-aligned, below 2^48, disjoint from the live blocks;
          free/realloc arguments are live blocks or NULL;
  PHYS    (refunded account, decided 2026-12-11) physical memory used since main <= heapInitReserve +
          vaReserveBytes(P) + sum of mallocPhysCost over the live blocks, after every call; and that sum
          <= budgetPhys (checks/goal_pre.txt);
  VA      (refunded account, ITEMS.md "VA cap: option (c)") the allocator's mapped set (mmap, fixed mmap,
          mremap, munmap, brk growth, tracked as intervals) has, after every syscall and return, at most
          vaReserveCount + C intervals and vaReserveBytes(P) + B bytes, where C, B = the mapping and byte
          credits of the live blocks plus the pending request, and P = the most credits ever in use (a
          lower bound on any n the goal gives `init`); every single mapping is at most
          maxMapBytes(R, P + vaReserveCount); the credits in use never exceed budgetCount/budgetBytes
          (checks/goal_pre.txt);
  ERR     `ErrInit` at main's entry; ERR_put/get/clear: stack <= errStackNeed, no `errno` put, get =
          the 15-entry queue model, at most two allocations (<= 400 bytes) in the first call, none after;
  OSSL    OPENSSL_malloc/free (lib/Def_ChachaPolyCt_Ossl.lean): weak hooks zero at every call; malloc(n)
          returns u with (u-8, n+8) a live block whose 8-byte prefix is n; free(u) of such a block (or NULL)
          sees prefix n, hands free() the block [u-8, u+n) all zero, and releases it; stack <= osslStackNeed;
  CTX     public AEAD API (lib/Def_ChachaPolyCt_Ctx.lean): stack <= ctxStackNeed; new returns non-NULL iff
          key_len = 32 and tag_len <= 16, then an OPENSSL block (prefix 576, live block of 584); init/initd
          return 1 iff the same; get_iv returns 0; open/gather/openv/openvd return the battery's verdicts
          (B2 = ref = qemu) in order; on success *out_len <= max (seal, open, scatter, sealv); allocations
          outside the error queue: new one malloc(584) (freed on failure), openv with n > 16 iovecs one
          malloc(24n + 8) freed before the return, every other call none;
  PERM    (PermKept, session 9) every munmap/mprotect/madvise/mremap lies in the allocator's own mapped
          set and touches no live block other than the one being freed or reallocated (no other code
          makes a system call but read/write/exit, OUTSIDE);
  BUDGET  every allocator request outside the error queue is one of `scriptReqs` (lib/Def_ChachaPolyCt_Budget.lean,
          printed by checks/BudgetCheck.lean into checks/budget_reqs.txt) as a multiset (size and realloc-of-live);
          the queue's requests fit its first-use charge;
  OUTSIDE no mmap/mremap/munmap/brk/mprotect outside allocator calls after main.
Usage: check_heapfamily.py [JOBS] [LIMIT]   (HEAP_BIG=1: the targeted big/ scripts, gen_big.py)
"""
import json, os, subprocess, sys, concurrent.futures as cf

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
DRV = os.path.join(REPO, 'driver')
PROBE = os.path.join(os.environ.get('CT_PILOT', 'pilot'), '.lake/build/bin/heapprobe')
ELF = os.path.join(DRV, 'script.elf')

MMAP_THRESHOLD = 131052
HEAP_INIT_RESERVE = 2 ** 24
HEAP_STACK_NEED = 8192
OSSL_STACK_NEED = HEAP_STACK_NEED + 64
CTX_STACK_NEED = 32768
PAGE = 4096


def page_up(n): return (n + PAGE - 1) // PAGE * PAGE
def malloc_phys(req): return 1081344 if req < MMAP_THRESHOLD else page_up(req + 20) + 16384
def map_count(req): return 2
def map_bytes(req): return 2 ** 22 if req < MMAP_THRESHOLD else page_up(req + 20) + 2 ** 22
def max_map_bytes(R, n): return max(page_up(R + 20) + 2 ** 16, 2 ** 12 * (n + 2) + 2 ** 21)
VA_RESERVE_COUNT = 96
def va_reserve_bytes(n): return 2 ** 27 + 2 ** 13 * n


class Ivs:
    """A set of addresses as sorted disjoint half-open intervals."""
    def __init__(self): self.v = []
    def add(self, lo, hi):
        if hi <= lo: return
        out = []
        for a, b in self.v:
            if b < lo or a > hi: out.append((a, b))
            else: lo, hi = min(lo, a), max(hi, b)
        out.append((lo, hi)); out.sort(); self.v = out
    def remove(self, lo, hi):
        if hi <= lo: return
        out = []
        for a, b in self.v:
            if b <= lo or a >= hi: out.append((a, b)); continue
            if a < lo: out.append((a, lo))
            if b > hi: out.append((hi, b))
        self.v = out
    def covers(self, lo, hi): return hi <= lo or any(a <= lo and hi <= b for a, b in self.v)
    def count(self): return len(self.v)
    def bytes(self): return sum(b - a for a, b in self.v)


_G = None
def goal_budget(script):
    """budgetCount, budgetBytes, budgetPhys of the script (checks/goal_pre.txt, by GoalCheck.lean:
    ok load va stack valid fits budgetPhys budgetCount budgetBytes budgetR peakCtx)."""
    global _G
    if _G is None:
        sc = open(os.path.join(REPO, 'checks', 'budget_scripts.txt')).read().split('\n')
        gp = open(os.path.join(REPO, 'checks', 'goal_pre.txt')).read().split('\n')
        _G = {a: (int(g.split()[7]), int(g.split()[8]), int(g.split()[6])) for a, g in zip(sc, gp) if a and g}
    return _G.get(script)


import collections
_B = None
def budget_of(script):
    global _B
    if _B is None:
        sc = open(os.path.join(REPO, 'checks', 'budget_scripts.txt')).read().split('\n')
        rq = open(os.path.join(REPO, 'checks', 'budget_reqs.txt')).read().split('\n')
        _B = {a: collections.Counter(tuple(map(int, x.split(':'))) for x in b.split()) for a, b in zip(sc, rq) if a}
    return _B.get(script)


def check(job):
    name, script, stdin_path, hw, verdicts = job
    actual = collections.Counter()
    cached = stdin_path[:-3] + '.probe'
    if os.environ.get('HEAP_CACHED') and os.path.exists(cached) and os.path.getsize(cached):
        out = open(cached).read().splitlines()
    else:
        out = subprocess.run([PROBE, ELF, stdin_path, hw, '500000000', 'script'] + script.split(),
                             capture_output=True, text=True, timeout=7200).stdout.splitlines()
    errs = []
    live = {}                    # ptr -> req
    spent_phys = refund = 0
    ivs = Ivs()                  # the allocator's mapped set
    pend_cnt = pend_bytes = 0    # credits of the request being served
    peak_cnt = peak_bytes = 0    # most credits ever in use
    gb = goal_budget(script)
    max_map = 0
    R = 0
    phys_main = None
    brk_prev = None
    cur = None
    Q = []; ecall = None; e_allocs = 0; err_used = False
    olive = {}; ocall = None
    ccall = None; c_allocs = []; c_frees = []; vi = 0
    stats = {'errcalls': 0, 'maxerrneed': 0, 'calls': 0, 'maxneed': 0, 'maxphysuse_ratio': 0.0, 'maxcnt_ratio': 0.0, 'maxbytes_ratio': 0.0, 'ocalls': 0, 'maxoneed': 0, 'ccalls': 0, 'maxcneed': 0, 'verdicts': 0}
    def va_check():
        nonlocal peak_cnt, peak_bytes
        c = sum(map_count(n) for n in live.values()) + pend_cnt
        b = sum(map_bytes(n) for n in live.values()) + pend_bytes
        peak_cnt = max(peak_cnt, c); peak_bytes = max(peak_bytes, b)
        if ivs.count() > VA_RESERVE_COUNT + c: errs.append(f'VA count {ivs.count()} > {VA_RESERVE_COUNT} + {c}')
        if ivs.bytes() > va_reserve_bytes(peak_cnt) + b:
            errs.append(f'VA bytes {ivs.bytes()} > reserve({peak_cnt}) + {b}')
        stats['maxcnt_ratio'] = max(stats['maxcnt_ratio'], ivs.count() / (VA_RESERVE_COUNT + c))
        stats['maxbytes_ratio'] = max(stats['maxbytes_ratio'], ivs.bytes() / (va_reserve_bytes(peak_cnt) + b))
        stats['maxivs'] = max(stats.get('maxivs', 0), ivs.count())
        if gb is not None and (c > gb[0] or b > gb[1]):
            errs.append(f'VA credits in use {c}/{b} > budget {gb}')

    for line in out:
        w = line.split()
        if not w: continue
        if w[0] == 'ERRINIT':
            t = line.split(); kv = dict(zip(t[1::2], t[2::2]))
            if kv['errZero'] != 'true' or kv['errTlsRw'] != 'true' or int(kv['tsdUsed']) & 1 \
                    or int(kv['tsd']) not in (0, 0x10115e0):
                errs.append(f'ERRINIT {kv}')
        elif w[0] == 'ECALL':
            ecall = (w[1], int(w[2]), int(w[3])); e_allocs = 0; stats['errcalls'] += 1
            if w[1] == 'put' and int(w[2]) == 2 and int(w[3]) == 0: errs.append('ERR put SYS/0')
        elif w[0] == 'ERET':
            kind, r, need = w[1], int(w[2]), int(w[3])
            stats['maxerrneed'] = max(stats['maxerrneed'], need)
            if need > 16384: errs.append(f'ERR stack {need}')
            if e_allocs > (0 if err_used else 2): errs.append(f'ERR allocs {e_allocs} (used={err_used})')
            err_used = True
            if kind == 'put':
                c = ((ecall[1] & 0xff) << 24) | (ecall[2] & 0xfff)
                Q = Q + [c] if len(Q) < 15 else (Q + [c])[1:]
            elif kind == 'get':
                want = Q[0] if Q else 0
                if r != want: errs.append(f'ERR get {r:#x} != model {want:#x}')
                Q = Q[1:]
            else:
                Q = []
            ecall = None
        elif w[0] == 'CCALL':
            ccall = (w[1], [int(v) for v in w[2:10]], [int(v) for v in w[10:15]]); c_allocs = []; c_frees = []
            stats['ccalls'] += 1
        elif w[0] == 'CRET':
            kind, x0, need, cv, pre = w[1], int(w[2]), int(w[3]), int(w[4]), int(w[5])
            k, x, st = ccall; ccall = None; r32 = x0 & 0xffffffff
            stats['maxcneed'] = max(stats['maxcneed'], need)
            if need > CTX_STACK_NEED: errs.append(f'CTX stack {kind} {need}')
            exp_alloc = []
            if kind == 'new':
                ok = x[2] == 32 and x[3] <= 16
                if (x0 != 0) != ok: errs.append(f'CTX new k={x[2]} tl={x[3]} -> {x0:#x}')
                if x0 and (pre != 576 or live.get(x0 - 8) != 584): errs.append(f'CTX new block {x0:#x} prefix {pre}')
                exp_alloc = [584]
                if not x0 and c_frees != c_allocs[:1]: errs.append(f'CTX new failed: frees {c_frees} allocs {c_allocs}')
            elif kind in ('init', 'initd'):
                ok = x[3] == 32 and x[4] <= 16
                if r32 != int(ok): errs.append(f'CTX {kind} k={x[3]} tl={x[4]} -> {r32}')
            elif kind == 'getiv':
                if r32 != 0: errs.append(f'CTX getiv -> {r32}')
            elif kind in ('open', 'gather', 'openv', 'openvd'):
                if verdicts is not None:
                    if vi >= len(verdicts): errs.append(f'CTX {kind}: more verdicts than the battery')
                    elif r32 != int(verdicts[vi]): errs.append(f'CTX {kind} #{vi} -> {r32}, battery {verdicts[vi]}')
                    vi += 1; stats['verdicts'] += 1
                if kind == 'open' and r32 and cv > x[3]: errs.append(f'CTX open out_len {cv} > {x[3]}')
                if kind == 'openv' and x[2] > 16:
                    exp_alloc = [24 * x[2] + 8]
                    if c_frees != c_allocs: errs.append(f'CTX openv temp not freed {c_allocs} {c_frees}')
            elif kind == 'seal' and r32 and cv > x[3]: errs.append(f'CTX seal out_len {cv} > {x[3]}')
            elif kind == 'scatter' and r32 and cv > x[4]: errs.append(f'CTX scatter out_tag_len {cv} > {x[4]}')
            elif kind == 'sealv' and r32 and cv > x[5]: errs.append(f'CTX sealv out_tag_len {cv} > {x[5]}')
            if c_allocs != exp_alloc: errs.append(f'CTX {kind} allocs {c_allocs} expected {exp_alloc}')
        elif w[0] == 'OCALL':
            kind, x0, pre, hooks = w[1], int(w[2]), int(w[3]), int(w[4])
            ocall = (kind, x0, pre); stats['ocalls'] += 1
            if hooks: errs.append(f'OSSL hooks {hooks:#x}')
            if kind == 'malloc' and x0 + 8 >= 2 ** 64: errs.append(f'OSSL malloc {x0} overflow')
            if kind == 'free' and x0:
                if olive.get(x0) != pre: errs.append(f'OSSL free {x0:#x} prefix {pre} != {olive.get(x0)}')
                if live.get(x0 - 8) != pre + 8: errs.append(f'OSSL free {x0:#x}: not a live block of {pre + 8}')
        elif w[0] == 'OWIPE':
            if w[3] != 'true': errs.append(f'OSSL wipe {line}')
        elif w[0] == 'ORET':
            kind, x0, pre, need = w[1], int(w[2]), int(w[3]), int(w[4])
            stats['maxoneed'] = max(stats['maxoneed'], need)
            if need > OSSL_STACK_NEED: errs.append(f'OSSL stack {need}')
            k, a0, apre = ocall
            if k == 'malloc':
                if x0 == 0 or pre != a0 or live.get(x0 - 8) != a0 + 8:
                    errs.append(f'OSSL malloc({a0}) -> {x0:#x} prefix {pre}')
                olive[x0] = a0
            elif a0:
                if (a0 - 8) in live: errs.append(f'OSSL free {a0:#x} still live')
                olive.pop(a0, None)
            ocall = None
        elif w[0] == 'INIT':
            t = line.replace('(some ', '(some_').split()
            kv = dict(zip(t[1::2], t[2::2]))
            for k, want in [('static', 'true'), ('libcRw', 'true'), ('needLocks', '0'), ('pageSize', '4096'),
                            ('auxvReadable', 'true'), ('randomReadable', 'true'), ('errnoRw', 'true'), ('brkOk', 'true')]:
                if kv.get(k) != want: errs.append(f'INIT {k}={kv.get(k)}')
            phys_main = int(line.rsplit('phys ', 1)[1]); brk_prev = int(kv['brk'])
        elif w[0] == 'CALL':
            kind, x0, x1 = w[1], int(w[2]), int(w[3])
            cur = (kind, x0, x1)
            stats['calls'] += 1
            if kind == 'malloc': req = x0
            elif kind == 'calloc': req = x0 * x1
            elif kind == 'realloc': req = x1
            else: req = None
            if ccall is not None and ecall is None:
                if req is not None and not (kind == 'realloc' and x0 != 0): c_allocs.append(req)
                if kind == 'free' and x0: c_frees.append(live.get(x0))
            if req is not None and ecall is None:
                actual[(req, int(kind == 'realloc' and x0 != 0))] += 1
            if req is not None:
                if ecall is not None:
                    e_allocs += 1
                    if req > 400: errs.append(f'ERR alloc {req} > 400')
                R = max(R, req)
                if req < 1: errs.append(f'{kind} req {req} < 1')
                pend_cnt = map_count(req) + (4 if kind == 'realloc' and x0 != 0 else 0)
                pend_bytes = map_bytes(req)
            if kind in ('realloc', 'free') and x0 != 0 and x0 not in live:
                errs.append(f'{kind} of non-live {x0:#x}')
        elif w[0] in ('SVC', 'OSVC'):
            nr, a0, a1, a2, a3 = map(int, w[1:6]); r = int(w[7])
            if w[0] == 'OSVC' and phys_main is not None:
                errs.append(f'OUTSIDE syscall {nr}')
            if w[0] == 'SVC' and nr in (215, 226, 233, 216):         # munmap, mprotect, madvise, mremap
                lo, hi = a0, a0 + page_up(a1)
                if not ivs.covers(lo, hi): errs.append(f'PERM syscall {nr} on {lo:#x}+{hi-lo:#x} outside the allocator mapping')
                spare = cur[1] if cur is not None and cur[0] in ('free', 'realloc') else None
                for bp, bn in live.items():
                    if bp != spare and bp < hi and lo < bp + bn:
                        errs.append(f'PERM syscall {nr} on {lo:#x}+{hi-lo:#x} touches live block {bp:#x}')
            if nr == 222 and r < 2 ** 63:                          # mmap (fixed or not)
                ivs.add(r, r + page_up(a1)); max_map = max(max_map, page_up(a1))
            elif nr == 215 and r == 0:                             # munmap
                ivs.remove(a0, a0 + page_up(a1))
            elif nr == 216 and r < 2 ** 63:                        # mremap (moved or in place)
                ivs.remove(a0, a0 + page_up(a1)); ivs.add(r, r + page_up(a2))
                max_map = max(max_map, page_up(a2))
            elif nr == 214 and brk_prev is not None and r != brk_prev:
                if r > brk_prev: ivs.add(page_up(brk_prev), page_up(r))
                else: ivs.remove(page_up(r), page_up(brk_prev))
                brk_prev = r
            if w[0] == 'SVC': va_check()
        elif w[0] == 'RET':
            kind, x0, need, phys = w[1], int(w[2]), int(w[3]), int(w[4])
            stats['maxneed'] = max(stats['maxneed'], need)
            if need > HEAP_STACK_NEED: errs.append(f'STACK {kind} needs {need}')
            k, a0, a1 = cur
            if k in ('free', 'realloc') and a0 in live:
                live.pop(a0)
            if k in ('malloc', 'calloc', 'realloc'):
                req = a0 * a1 if k == 'calloc' else (a0 if k == 'malloc' else a1)
                if x0 == 0 or x0 % 16 or x0 + req > 2 ** 48: errs.append(f'BLOCK {k} -> {x0:#x}')
                for p, n in live.items():
                    if p < x0 + req and x0 < p + n: errs.append(f'BLOCK overlap {x0:#x}+{req} with {p:#x}+{n}')
                live[x0] = req
            used_phys = phys_main - phys
            live_phys = sum(malloc_phys(n) for n in live.values())
            if gb is not None and live_phys > gb[2]: errs.append(f'PHYS live credits {live_phys} > budget {gb[2]}')
            budget = HEAP_INIT_RESERVE + va_reserve_bytes(peak_cnt) + live_phys
            if used_phys > budget: errs.append(f'PHYS used {used_phys} > {budget}')
            stats['maxphysuse_ratio'] = max(stats['maxphysuse_ratio'], used_phys / budget)
            pend_cnt = pend_bytes = 0
            va_check()
            cur = None
        elif w[0] in ('ERROR',):
            errs.append(line)
    if max_map > max_map_bytes(R, peak_cnt + VA_RESERVE_COUNT):
        errs.append(f'VA single mapping {max_map} > {max_map_bytes(R, peak_cnt + VA_RESERVE_COUNT)}')
    if gb is None: errs.append('VA: script not in goal_pre.txt')
    stats.update(peak_cnt=peak_cnt, peak_bytes=peak_bytes)
    if phys_main is None: errs.append('no INIT')
    bud = budget_of(script)
    if bud is None: errs.append('BUDGET: script not in budget_scripts.txt')
    else:
        extra = actual - bud
        if extra: errs.append(f'BUDGET requests beyond scriptReqs: {dict(list(extra.items())[:5])}')
        stats['budget_use'] = sum(actual.values()) / max(1, sum(bud.values()))
    if verdicts is not None and vi != len(verdicts): errs.append(f'CTX {vi} authenticating calls, battery has {len(verdicts)} verdicts')
    end = [l for l in out if l.startswith('END')]
    stats.update(name=name, errs=errs[:5], nerr=len(errs), end=end[-1] if end else None, R=R, maxmap=max_map)
    return stats


def main():
    jobs_n = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    limit = int(sys.argv[2]) if len(sys.argv) > 2 else None
    jobs = []
    if os.environ.get('HEAP_BIG'):
        os.environ.setdefault('HP_PHYS', str(2 ** 34))
        for r in json.load(open(os.path.join(HERE, 'big', 'scripts.json')))[:limit]:
            nm = f"{r['i']:04d}"
            jobs.append((f'big/{nm}', r['script'], os.path.join(HERE, 'big', nm + '.in'), '3', None))
    for d, hw in (() if os.environ.get('HEAP_BIG') else (('runs-v3-h3', '3'), ('runs-v3-h0', '0'))):
        res = json.load(open(os.path.join(DRV, d, 'results.json')))
        for r in res[:limit]:
            nm = f"{r['i']:04d}"
            jobs.append((f'{d}/{nm}a', r['script'], os.path.join(DRV, d, nm + 'a.in'), hw,
                         [bool(v) for v in r['verdicts']]))
    results = []
    with cf.ThreadPoolExecutor(jobs_n) as ex:
        for st in ex.map(check, jobs):
            results.append(st)
            if st['nerr']: print('FAIL', st['name'], st['errs'], flush=True)
    bad = [r for r in results if r['nerr']]
    print(f"{len(results) - len(bad)}/{len(results)} OK; calls {sum(r['calls'] for r in results)}; "
          f"max stack need {max(r['maxneed'] for r in results)}; "
          f"max phys use/budget {max(r['maxphysuse_ratio'] for r in results):.3f}; "
          f"max VA count use/credit {max(r['maxcnt_ratio'] for r in results):.3f}; "
          f"max VA bytes use/credit {max(r['maxbytes_ratio'] for r in results):.3f}; "
          f"max R {max(r['R'] for r in results)}; max single mapping {max(r['maxmap'] for r in results)}; "
          f"OSSL calls {sum(r['ocalls'] for r in results)}, max OSSL stack need {max(r['maxoneed'] for r in results)}; "
          f"CTX calls {sum(r['ccalls'] for r in results)}, verdicts {sum(r['verdicts'] for r in results)}, max CTX stack need {max(r['maxcneed'] for r in results)}; "
          f"ERR calls {sum(r['errcalls'] for r in results)}, max ERR stack need {max(r['maxerrneed'] for r in results)}")
    json.dump(results, open(os.path.join(HERE, 'heapfamily.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
