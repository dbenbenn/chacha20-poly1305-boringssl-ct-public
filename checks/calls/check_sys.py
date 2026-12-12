#!/usr/bin/env python3
"""Execute M3 (read/write), M4 (pthread layer) and M5 (start: MainEntry; exit: ExitView and the
exit status) of lib/Def_ChachaPolyCt_{Sys,Pthread}.lean on battery scripts with the pilot's
`callprobe` (spec_sys.txt; MAIN and EXIT reports).
Per call: return to x30 with the entry sp, callee-saved registers restored, writes only to the
contract's outputs or the stack below the entry sp, stack need, and the functional clauses:
  read(0, buf, n): x0 = min(n, MAX_RW_COUNT, len - off), buf[0:x0] = stdin[off:off+x0], offset
      advanced, trace unchanged; write(1, buf, n): x0 = min(n, MAX_RW_COUNT), trace grown by x0 with
      the buffer's bytes (last 64 compared), offset unchanged;
  pthread_once: done (ctl 2) -> 0, nothing written; first -> ctl 2, key created into
      g_thread_local_key, key_created = 1; key_create: first free key from next_key, keys[j] = dtor,
      next_key = j, *k = j, key_lock zero, tsd set; tss_get: the tsd word; setspecific: stored, x0 0;
      mutex lock/unlock: lock word 16 / 0, x0 0;
  MAIN: every MainEntry clause, <= startIntervals (8) intervals, <= startBytes mapped bytes;
  EXIT: every ExitView clause; END status = Exited(sign-extended w0 of the last exit call).
Usage: check_sys.py BATTERY_LOG RUNS_DIR N [HWCAP] [JOBS]"""
import os, re, sys, subprocess, collections
from concurrent.futures import ProcessPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
DRV = os.path.join(HERE, '..', '..', 'driver')
PROBE = os.path.join(os.environ.get('CT_PILOT', 'pilot'), '.lake/build/bin/callprobe')
ELF = os.path.join(DRV, 'script.elf')
SPEC = os.path.join(HERE, 'spec_sys.txt')
MAXRW = 0x7ffff000
STACK_SIZE = 8 * 2**20      # the probe's default ProcessInit.stackSize
NEED = {'read': 256, 'write': 256, 'exit': 1024, 'pthread_once': 1024, 'key_create': 1024,
        'setspecific': 1024, 'tss_get': 1024, 'mutex_lock': 1024, 'mutex_unlock': 1024}
TLD, NODTOR = 0x1006834, 0x100dc58

ENTER = re.compile(r'^ENTER (\d+) (\S+) (\d+) (\d+) (\d+) \| r ([\d ]+) \| s ([\d ]+) \| b ?(.*?) \| os (.*)$')
RET = re.compile(r'^RET (\d+) (\S+) (\d+) (\d+) (.*?) \| cs (\[.*?\]) v(\[.*?\]) \| b ?(.*?) \| wr ?(.*?) \| os (.*)$')

def bufs(s):
    out = {}
    for item in s.split():
        n, v = item.split('=', 1); a, l, h = v.split(':', 2)
        out[n] = (int(a), int(l), None if h == '-' else bytes.fromhex(h))
    return out
def osinfo(s): return dict(kv.split('=', 1) for kv in s.split())
def le(b): return int.from_bytes(b, 'little')
def inside(lo, hi, regs):
    x = lo
    for a, b in sorted((a, a + n) for a, n in regs):
        if a <= x < b: x = b
    return x >= hi

def disjoint(A, B):
    return all(b1 <= a0 or a1 <= b0 for a0, a1 in A for b0, b1 in B)

GOT = [(0x100fe10, 0x100fe10 + 0x68)]
BSSL = [(0x1011020, 0x1011020 + 0x60)]
MTSD = [(0x10115e0, 0x10115e0 + 0x840)]
HOOKS = [(0x100fe30, 0x100fe30 + 16)]
GLOBALS = [(0x1011008, 0x1011008 + 24)]
EXITS = [(0x100fe68, 0x100fe68 + 16), (0x10115c8, 0x10115d0), (0x10115d0, 0x10115d4),
         (0x10115c0, 0x10115c8), (0x10115b8, 0x10115c0), (0x1010f60, 0x1010f68), (0x1010e78, 0x1010e78 + 0xe8)]
HEAPSTATIC = [(0x1011218, 0x1011218 + 0x3a0), (0x1011000, 0x1011004), (0x1011004, 0x1011008)]
LIBC = [(0x1010f78, 0x1010f78 + 0x68)]
DRIVER_STACK_NEED = 2 ** 20

def layout_check(kv):
    """MainLayout (with the witness others = the six regions + errno), TpApart, HeapInit's new
    clauses. Yields (clause, message) for each failure."""
    sp, x1, tp = int(kv['sp']), int(kv['x1']), int(kv['tp'])
    argp = [tuple(map(int, x.split(':'))) for x in kv['argp'].split(',')] if kv.get('argp') else []
    auxv, auxvN = int(kv['auxv']), int(kv['auxvN'])
    rnd = [int(x) for x in kv['rnd'].split(',')] if kv.get('rnd') else []
    stack = [(sp - DRIVER_STACK_NEED, sp)]
    argv = [(x1, x1 + 8 * (len(argp) + 1))] + [(a, a + n) for a, n in argp]
    errs = BSSL + MTSD + [(tp - 200 + 112, tp - 200 + 120), (tp - 200 + 50, tp - 200 + 51)]
    errno = [(tp - 0xa4, tp - 0xa4 + 4)]
    regions = {'globals': GLOBALS, 'stack': stack, 'argv': argv, 'errstatic': errs, 'hooks': HOOKS, 'exit': EXITS}
    names = list(regions)
    for i in range(len(names)):
        for j in range(i + 1, len(names)):
            if not disjoint(regions[names[i]], regions[names[j]]):
                yield 'pairwise', f'{names[i]}/{names[j]}'
    others = sum(regions.values(), []) + errno
    if not disjoint(others, HEAPSTATIC): yield 'env:heapstatic', ''
    if not disjoint(others, LIBC): yield 'env:libc', ''
    if not disjoint(others, [(auxv, auxv + 16 * (auxvN + 1))]): yield 'env:auxv', ''
    if not disjoint(others, [(r, r + 16) for r in rnd]): yield 'env:random', ''
    if not rnd: yield 'env:noRandom', ''
    td = [(tp - 200, tp)]
    if not disjoint(GLOBALS, GOT + td): yield 'globalsReserved', ''
    if not (200 <= tp <= 2 ** 48) or not disjoint(td, GOT + BSSL + MTSD): yield 'tpApart', hex(tp)
    if kv['img'] != 'true': yield 'imageMapped', ''
    if int(kv['brkStart']) < 0x1012000 or kv['brk'] != kv['brkStart']: yield 'brk', kv['brkStart']
    if sp % 16 or x1 + 8 * (len(argp) + 1) > 2 ** 48: yield 'bounds', ''

def check(text, stdin):
    bad = collections.Counter(); ex = {}; n = collections.Counter(); need = collections.Counter()
    def fail(k, m=''): bad[k] += 1; ex.setdefault(k, m[:300])
    open_ = {}; last_exit = None; main_seen = False
    for l in text.splitlines():
        if l.startswith('MAIN '):
            main_seen = True
            kv = dict(x.split('=', 1) for x in l[5:].replace('| exit ', '').split() if '=' in x)
            for k in ('argc', 'argv', 'hooks', 'globals', 'fd0', 'fd1', 'stdinSame', 'phys', 'sp16', 'stackBelow1M',
                      'readable', 'fini', 'stderr', 'lock', 'rposEnd', 'wposBase'):
                if kv.get(k) != 'true': fail('main:' + k, l)
            if int(kv['x30']) != 0x100adac: fail('main:x30', l)
            if kv['trace'] != '0' or kv['needLocks'] != '0' or kv['ofl'] != '0' or kv['stdin'] != '0' or kv['stdout'] != '0':
                fail('main:zero', l)
            if int(kv['intervals']) > 8: fail('main:intervals', l)
            if int(kv['mappedBytes']) > 2**20 + STACK_SIZE: fail('main:mappedBytes', l)
            for k, m in layout_check(kv): fail('main:layout:' + k, m)
            n['MAIN'] += 1; continue
        if l.startswith('POINT '):    # ExitView at main's loop head and epilogue (DrvMem)
            kv = dict(x.split('=', 1) for x in l.split()[2:])
            for k in ('readable', 'fini', 'stderr', 'lock', 'rposEnd', 'wposBase', 'oflLockRw'):
                if kv.get(k) != 'true': fail('point:' + k, l)
            if kv['oflLock'] != '0' or kv['ofl'] != '0' or kv['stdin'] != '0' or kv['stdout'] != '0': fail('point:zero', l)
            n['POINT'] += 1; continue
        if l.startswith('EXIT '):
            kv = dict(x.split('=', 1) for x in l[5:].split())
            if 'oflLock' in kv and (kv['oflLock'] != '0' or kv['oflLockRw'] != 'true'): fail('exit:oflLock', l)
            for k in ('readable', 'fini', 'stderr', 'lock', 'rposEnd', 'wposBase'):
                if kv.get(k) != 'true': fail('exit:' + k, l)
            if kv['ofl'] != '0' or kv['stdin'] != '0' or kv['stdout'] != '0': fail('exit:zero', l)
            last_exit = int(kv['x0']); n['EXIT'] += 1; continue
        if l.startswith('END '):
            m = re.match(r'END Arm64.ExecStatus.Exited 0x([0-9a-f]+)#64', l)
            if not m: fail('end', l)
            elif last_exit is None: fail('end:noExit', l)
            else:
                w = last_exit & 0xffffffff
                exp = w if w < 2**31 else w + 2**64 - 2**32
                if int(m.group(1), 16) != exp: fail('end:code', l)
            continue
        m = ENTER.match(l)
        if m:
            i, nm, dep, sp, x30, rs, st, bs, os_ = m.groups()
            open_[i] = dict(name=nm, r=[int(x) for x in rs.split()], b=bufs(bs), os=osinfo(os_))
            continue
        m = RET.match(l)
        if not m: continue
        i, nm, x0, nd, status, cs, v, bs, wr, os_ = m.groups()
        e = open_.pop(i, None)
        if e is None: fail('noEnter', l); continue
        if nm == 'exit': continue      # exit never returns (the RET line is the end of the process)
        n[nm] += 1; need[nm] = max(need[nm], int(nd))
        if status != 'Arm64.ExecStatus.Running': fail('status:' + nm, l); continue
        if cs != '[]' or v != '[]': fail('calleeSaved:' + nm, l)
        if int(nd) > NEED[nm]: fail('need:' + nm, nd)
        x0 = int(x0); w32 = x0 & 0xffffffff; r = e['r']; eb = e['b']; rb = bufs(bs); o0 = e['os']; o1 = osinfo(os_)
        wrs = [tuple(int(y) for y in w.split('-')) for w in wr.split(',') if w]
        allowed = []
        if nm == 'read':
            off = int(o0['off0']); cnt = min(r[2], MAXRW, max(len(stdin) - off, 0))
            allowed = [(r[1], cnt)]
            if r[0] != 0: fail('read:fd', l)
            if x0 != cnt: fail('read:count', f'{x0} {cnt}')
            if rb['b'][2] is not None and rb['b'][2][:cnt] != stdin[off:off + cnt]: fail('read:bytes', '')
            if int(o1['off0']) != off + cnt or o1['tr'] != o0['tr']: fail('read:os', l)
        elif nm == 'write':
            cnt = min(r[2], MAXRW)
            if r[0] != 1: fail('write:fd', l)
            if x0 != cnt: fail('write:count', '')
            if int(o1['tr']) != int(o0['tr']) + cnt or o1['off0'] != o0['off0']: fail('write:os', l)
            tail = bytes.fromhex(o1['tail']) if o1.get('tail') else b''
            if eb['b'][2] is not None and tail[-min(cnt, 64):] != eb['b'][2][:cnt][-min(cnt, 64):] if cnt else False:
                fail('write:bytes', '')
        elif nm == 'pthread_once':
            c0 = le(eb['c'][2])
            if c0 == 2:
                if w32 != 0: fail('once:ret', '')
            elif c0 == 0:
                allowed = [(0x1011020, 12), (0x1011a18, 1024), (0x1011e18, 4), (0x10119e0, 56)]
                keys0 = eb['keys'][2]; nk = le(eb['nk'][2])
                free = [j for j in [(nk + t) % 128 for t in range(128)] if le(keys0[8*j:8*j+8]) == 0]
                if w32 != 0 or le(rb['c'][2]) != 2: fail('once:init', l)
                if free:
                    j = free[0]
                    if le(rb['k'][2]) != j or le(rb['kc'][2]) != 1 or le(rb['keys'][2][8*j:8*j+8]) != TLD: fail('once:key', l)
                elif le(rb['kc'][2]) != 0: fail('once:keyfail', l)
                n['once-init'] += 1
            else: fail('once:state', str(c0))
            if c0 == 0:   # key_create inside sets the thread's tsd word (TPIDR - 88)
                allowed.append((eb['tsdp'][0], 8))
                if le(rb['tsdp'][2]) != 0x10115e0: fail('once:tsd', l)
        elif nm == 'key_create':
            keys0 = eb['keys'][2]; nk = le(eb['nk'][2]); d = r[1] or NODTOR
            free = [j for j in [(nk + t) % 128 for t in range(128)] if le(keys0[8*j:8*j+8]) == 0]
            allowed = [(r[0], 4), (0x1011a18, 1024), (0x1011e18, 4), (0x10119e0, 56), (eb['tsdp'][0], 8)]
            if any(rb['lk'][2]) or le(rb['tsdp'][2]) != 0x10115e0: fail('keycreate:lock/tsd', l)
            if free:
                j = free[0]; exp = bytearray(keys0); exp[8*j:8*j+8] = d.to_bytes(8, 'little')
                if w32 != 0 or le(rb['k'][2]) != j or le(rb['nk'][2]) != j or rb['keys'][2] != bytes(exp): fail('keycreate:take', l)
            elif w32 != 11: fail('keycreate:eagain', l)
        elif nm == 'tss_get':
            if x0 != le(eb['tsd'][2][8*r[0]:8*r[0]+8]): fail('get:value', l)
        elif nm == 'setspecific':
            k = r[0]; allowed = [(eb['tsd'][0] + 8 * k, 8), (eb['used'][0], 1)]
            if w32 != 0 or le(rb['tsd'][2][8*k:8*k+8]) != r[1]: fail('set:value', l)
            u0, u1 = eb['used'][2][0], rb['used'][2][0]
            changed = le(eb['tsd'][2][8*k:8*k+8]) != r[1]
            if u1 != (u0 | 1 if changed else u0): fail('set:used', l)
        elif nm in ('mutex_lock', 'mutex_unlock'):
            m0, m1 = eb['m'][2], rb['m'][2]; allowed = [(r[0] + 4, 4)]
            if le(m0[0:4]) % 16 != 0: fail(nm + ':type', l)
            exp0, exp1 = (0, 16) if nm == 'mutex_lock' else (16, 0)
            if le(m0[4:8]) != exp0 or (nm == 'mutex_unlock' and le(m0[8:12]) != 0): fail(nm + ':pre', l)
            if w32 != 0 or le(m1[4:8]) != exp1: fail(nm + ':post', l)
        for lo, hi in wrs:
            if not inside(lo, hi, allowed): fail('wr:' + nm, f'{lo:#x}-{hi:#x} {l[:150]}')
    if not main_seen: fail('noMain', '')
    return bad, ex, n, need

def run_one(args):
    idx, toks, runs, hw = args
    stdin = open(os.path.join(runs, idx + 'a.in'), 'rb').read()
    r = subprocess.run([PROBE, ELF, os.path.join(runs, idx + 'a.in'), hw, '2000000000', SPEC, 'script'] + toks,
                       capture_output=True, text=True)
    return (idx,) + check(r.stdout, stdin)

def main():
    logp, runs, n = sys.argv[1], sys.argv[2], int(sys.argv[3])
    hw = sys.argv[4] if len(sys.argv) > 4 else '3'
    jobs = int(sys.argv[5]) if len(sys.argv) > 5 else 6
    work = []
    for l in open(logp):
        m = re.match(r'^OK\s+#(\d+) .*?\| (.*?)(?: \| verdicts.*)?\s*$', l)
        if m: work.append((m.group(1), m.group(2).split(), runs, hw))
    work = work[:n]
    bad = collections.Counter(); ex = {}; cnt = collections.Counter(); need = collections.Counter(); badruns = 0
    with ProcessPoolExecutor(jobs) as pool:
        for idx, b, e, c, nd in pool.map(run_one, work):
            if b: badruns += 1; print('BAD', idx, dict(b))
            bad += b; cnt += c
            for k, v in e.items(): ex.setdefault(k, f'#{idx}: {v}')
            for k, v in nd.items(): need[k] = max(need[k], v)
    print(f'scripts {len(work)} clean {len(work) - badruns}')
    print('calls', dict(sorted(cnt.items())))
    print('stack need', dict(sorted(need.items())))
    print('failures', dict(bad))
    for k, v in ex.items(): print('  ', k, v)

if __name__ == '__main__':
    main()
