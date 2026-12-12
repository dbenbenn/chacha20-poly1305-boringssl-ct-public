#!/usr/bin/env python3
"""Execute the internal milestones' contracts (M2, M7-M14) on battery scripts with the pilot's
untrusted `callprobe` (one run per script, dumps at every watched entry and return; spec_leaf.txt).

Checked per call, for the clauses the bundles state:
  - writes: every byte written outside the stack the call used lies in the contract's outputs;
  - callee-saved x19-x29 and the low halves of v8-v15 restored; return to x30 with the entry sp
    (the probe matches returns that way, so an unmatched ENTER is reported);
  - stack need: the deepest stack below the entry sp (max per function reported);
  - functional clauses (against driver/ref.py, RFC 8439 / XChaCha): memcpy/memmove copy, memset
    fill, strcmp/strncmp zero iff equal, CRYPTO_memcmp zero iff equal, hchacha20, CRYPTO_chacha_20
    and ctr32 = chacha20 keystream xor, Poly1305 streaming (init/update/finish per state address),
    open kernel tag, seal kernel output and tag (not stated; sanity), glue verdicts = detachedOk,
    seal glue status and out_tag_len.
Usage: check_calls.py BATTERY_LOG RUNS_DIR N [HWCAP] [JOBS]"""
import os, re, sys, subprocess, collections, struct
from concurrent.futures import ProcessPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
DRV = os.path.join(HERE, '..', '..', 'driver')
sys.path.insert(0, DRV)
import ref
PROBE = os.path.join(os.environ.get('CT_PILOT', 'pilot'), '.lake/build/bin/callprobe')
ELF = os.path.join(DRV, 'script.elf')
SPEC = os.path.join(HERE, 'spec_leaf.txt')
CALL_LIMIT = 2**32 * 64 - 64

def parse_bufs(s):
    out = {}
    for item in s.split():
        n, v = item.split('=', 1)
        a, l, h = v.split(':', 2)
        out[n] = (int(a), int(l), None if h == '-' else bytes.fromhex(h))
    return out

def vec(bufs, pfx):
    ks = sorted((k for k in bufs if re.fullmatch(pfx + r'\d+', k)), key=lambda k: int(k[len(pfx):]))
    return [bufs[k] for k in ks]

def inside(lo, hi, regions):
    """[lo, hi) covered by the union of regions [(a, n)]."""
    rs = sorted((a, a + n) for a, n in regions if n > 0)
    x = lo
    for a, b in rs:
        if a <= x < b: x = b
        if x >= hi: return True
    return x >= hi

def cstr(b):
    i = b.find(b'\0')
    return b if i < 0 else b[:i]

def s32(x): return x & 0xffffffff

class Res:
    def __init__(self): self.bad = collections.Counter(); self.ex = {}; self.n = collections.Counter(); self.need = collections.Counter()
    def fail(self, k, msg):
        self.bad[k] += 1; self.ex.setdefault(k, msg[:400])

def check_call(R, name, e, r, poly):
    eb, rb = e['b'], r['b']; regs = e['r']; x0 = r['x0']
    R.n[name] += 1; R.need[name] = max(R.need[name], r['need'])
    if r['cs'] != '[]' or r['v'] != '[]': R.fail('calleeSaved:' + name, f"{r['cs']} {r['v']}")
    allowed = []
    if name in ('memcpy', 'memmove'):
        allowed = [eb['d'][:2]]
        if rb['d'][2] != eb['s'][2]: R.fail('func:' + name, f"id {e['id']}")
        if x0 != regs[0]: R.fail('ret:' + name, '')
    elif name == 'memset':
        allowed = [eb['d'][:2]]
        if rb['d'][2] != bytes([regs[1] & 0xff]) * eb['d'][1]: R.fail('func:memset', f"id {e['id']}")
        if x0 != regs[0]: R.fail('ret:memset', '')
    elif name == 'strcmp':
        a, b = cstr(eb['a'][2]), cstr(eb['b'][2])
        if (s32(x0) == 0) != (a == b): R.fail('func:strcmp', f"{a} {b} {x0}")
    elif name == 'strncmp':
        n = regs[2]
        a, b = (cstr(eb['a'][2]) + b'\0')[:n], (cstr(eb['b'][2]) + b'\0')[:n]
        if (s32(x0) == 0) != (a == b): R.fail('func:strncmp', f"{a} {b} {n} {x0}")
    elif name == 'CRYPTO_memcmp':
        if (s32(x0) == 0) != (eb['a'][2] == eb['b'][2]): R.fail('func:memcmp', f"id {e['id']}")
    elif name == 'hchacha':
        allowed = [eb['o'][:2]]
        if rb['o'][2] != ref.hchacha20(eb['k'][2], eb['n'][2]): R.fail('func:hchacha', '')
    elif name == 'chacha20':
        allowed = [eb['o'][:2]]
        exp = ref.chacha20(eb['k'][2], regs[5] & 0xffffffff, eb['n'][2], eb['i'][2])
        if rb['o'][2] != exp: R.fail('func:chacha20', f"len {eb['i'][1]} ctr {regs[5] & 0xffffffff}")
    elif name in ('ctr32_neon', 'ctr32_nohw'):
        allowed = [eb['o'][:2]]
        c = eb['c'][2]
        exp = ref.chacha20(eb['k'][2], int.from_bytes(c[:4], 'little'), c[4:16], eb['i'][2])
        if rb['o'][2] != exp: R.fail('func:' + name, f"len {eb['i'][1]}")
    elif name == 'poly_init':
        allowed = [eb['st'][:2]]; poly[eb['st'][0]] = (eb['k'][2], b'')
    elif name == 'poly_update':
        allowed = [eb['st'][:2]]
        k = poly.get(eb['st'][0])
        if k is None: R.fail('poly:noinit', '')
        else: poly[eb['st'][0]] = (k[0], k[1] + eb['i'][2])
    elif name == 'poly_finish':
        allowed = [eb['st'][:2], eb['m'][:2]]
        k = poly.pop(eb['st'][0], None)
        if k is None: R.fail('poly:noinit', '')
        elif rb['m'][2] != ref.poly1305(k[0], k[1]): R.fail('func:poly_finish', f"msg {len(k[1])}")
    elif name in ('kseal', 'kopen'):
        d = eb['d'][2]; key, ctr, nonce = d[:32], d[32:36], d[36:48]
        n = eb['i'][1]
        allowed = [(eb['o'][0], n), eb['d'][:2]]
        if ctr != b'\0' * 4: R.fail('kernel:ctr', '')
        out = ref.chacha20(key, 1, nonce, eb['i'][2])
        if rb['o'][2][:n] != out: R.fail('func:' + name + ':out', f"len {n}")
        if name == 'kseal':
            ex = eb['e0'][2] if 'e0' in eb else b''
            exp = ref._tag(key, nonce, eb['a'][2], out + ex)
        else:
            exp = ref._tag(key, nonce, eb['a'][2], eb['i'][2])
        if rb['d'][2][:16] != exp: R.fail('func:' + name + ':tag', f"len {n} ad {eb['a'][1]}")
    elif name.startswith(('gseal', 'gopen')):
        ctx = eb['ctx'][2]; key = ctx[8:40]; tl = ctx[568]
        xa = name.endswith('_x'); nonce = eb['n'][2]; ad = b''.join(b[2] for b in vec(eb, 'ad'))
        ivs = vec(eb, 'iv'); ovs = vec(eb, 'ov')
        ins = b''.join(b[2] for b in ivs); total = sum(b[1] for b in ivs)
        if xa and len(nonce) == 24:
            k2, n2 = ref.hchacha20(key, nonce[:16]), b'\0' * 4 + nonce[16:]
        else:
            k2, n2 = key, nonce
        nok = len(nonce) == (24 if xa else 12)
        if name.startswith('gopen'):
            tag = eb['t'][2]
            ok = nok and len(tag) == tl and total < CALL_LIMIT and ref._tag(k2, n2, ad, ins)[:tl] == tag
            if s32(x0) != int(ok): R.fail('verdict:' + name, f"x0 {x0} exp {ok}")
            R.n['verdict-' + str(ok)] += 1
        else:
            ok = eb['t'][1] >= tl and nok and total < CALL_LIMIT
            if s32(x0) != int(ok): R.fail('status:' + name, f"x0 {x0} exp {ok}")
            if ok:
                if int.from_bytes(rb['tl'][2], 'little') != tl: R.fail('outTagLen:' + name, '')
                ct = b''.join(b[2] for b in vec(rb, 'ov'))
                if rb['t'][2][:tl] != ref._tag(k2, n2, ad, ct)[:tl]: R.fail('sanityTag:' + name, '')
                if ct != ref.chacha20(k2, 1, n2, ins): R.fail('sanityCt:' + name, '')
        if rb['ctx'][2] != ctx: R.fail('ctxChanged:' + name, '')
        # writes: outputs, tag, out_tag_len, and anything outside the caller's buffers (heap/queue);
        # never an input that is not also an output, the nonce, the AD chunks, the arrays, the context
        outs = [b[:2] for b in ovs] + ([eb['t'][:2], eb['tl'][:2]] if name.startswith('gseal') else [])
        prot = [eb['ctx'][:2], eb['n'][:2]] + [b[:2] for b in vec(eb, 'ad')] + \
               [b[:2] for b in ivs if b[0] not in [o[0] for o in ovs]] + \
               ([eb['t'][:2]] if name.startswith('gopen') else [])
        for lo, hi in r['wr']:
            for a, n in prot:
                if n and lo < a + n and a < hi and not inside(max(lo, a), min(hi, a + n), outs):
                    R.fail('wrInput:' + name, f"{lo:#x}-{hi:#x} in {a:#x}+{n}")
        return
    for lo, hi in r['wr']:
        if not inside(lo, hi, allowed): R.fail('wr:' + name, f"{lo:#x}-{hi:#x} allowed {[(hex(a), n) for a, n in allowed]}")

ENTER = re.compile(r'^ENTER (\d+) (\S+) (\d+) (\d+) (\d+) \| r ([\d ]+) \| s ([\d ]+) \| b ?(.*)$')
RET = re.compile(r'^RET (\d+) (\S+) (\d+) (\d+) (\S+) \| cs (\[.*?\]) v(\[.*?\]) \| b ?(.*?) \| wr ?(.*)$')

def check_log(text):
    R = Res(); open_ = {}; poly = {}
    for l in text.splitlines():
        l = l.split(' | os ')[0]     # callprobe's OS info (checked by check_sys.py)
        m = ENTER.match(l)
        if m:
            i, nm, dep, sp, x30, rs, st, bs = m.groups()
            open_[i] = dict(id=i, name=nm, r=[int(x) for x in rs.split()], s=[int(x) for x in st.split()], b=parse_bufs(bs))
            continue
        m = RET.match(l)
        if m:
            i, nm, x0, need, status, cs, v, bs, wr = m.groups()
            e = open_.pop(i, None)
            if e is None: R.fail('retNoEnter', l[:100]); continue
            if status != 'Arm64.ExecStatus.Running': R.n['endedInside:' + nm] += 1; continue
            wrs = [tuple(int(x) for x in w.split('-')) for w in wr.split(',') if w]
            try:
                check_call(R, nm, e, dict(x0=int(x0), need=int(need), cs=cs, v=v, b=parse_bufs(bs), wr=wrs), poly)
            except Exception as ex:
                R.fail('exception:' + nm, repr(ex))
            continue
        if l.startswith(('ERROR', 'END stuck', 'END fuel')): R.fail('run', l[:200])
    for i, e in open_.items(): R.fail('noReturn:' + e['name'], i)
    return R

def run_one(args):
    idx, toks, runs, hw = args
    r = subprocess.run([PROBE, ELF, os.path.join(runs, idx + 'a.in'), hw, '2000000000', SPEC, 'script'] + toks,
                       capture_output=True, text=True)
    R = check_log(r.stdout)
    return idx, R.bad, R.ex, R.n, R.need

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
            if b: badruns += 1; print('BAD', idx, dict(b), {k: v for k, v in e.items()})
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
