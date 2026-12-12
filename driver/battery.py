#!/usr/bin/env python3
"""Random-script constant-time battery for script driver v3 (every public AEAD call).
For each random script: two independent secret variants sharing the public view (the script, and
the verdict of every authenticating call). Each runs in the semantics (the pilot's `ctrun`) and in
qemu-aarch64; checks semantics == qemu (stdout, exit), semantics == ref_script (stdout outside the
ERR_get_error values, exit, verdicts), then that the two variants' ct traces are identical.
Usage: battery.py N JOBS SEED0   (env: BATTERY_ELF, BATTERY_OUT, HWCAP, MAXSTEPS)"""
import os, random, subprocess, sys, json, concurrent.futures as cf
import ref, ref_script
HERE = os.path.dirname(os.path.abspath(__file__))
CTRUN = os.environ.get('CTRUN', os.path.join(os.environ.get('CT_PILOT', 'pilot'), '.lake/build/bin/ctrun'))
ELF = os.path.join(HERE, os.environ.get('BATTERY_ELF', 'script.elf'))
OUT = os.path.join(HERE, os.environ.get('BATTERY_OUT', 'runs')); os.makedirs(OUT, exist_ok=True)

SMALL = [0, 1, 15, 16, 17, 31, 32, 63, 64, 65, 130, 191, 192, 193, 300]
BIG = [4095, 4096, 4097, 8192, 20000, 70001]
AUTH = ('open', 'gather', 'openv', 'openvd')


def length(rng, small=SMALL, p_big=0.12):
    return rng.choice(BIG) if rng.random() < p_big else rng.choice(small)


def lens(rng, many):
    k = rng.choice([0, 1, 1, 2, 2, 3, 4, 5]) if not many else rng.choice([17, 18, 20, 24])
    return [length(rng, [0, 1, 7, 16, 63, 64, 65, 100], 0.03) for _ in range(k)]


def lst(xs):
    return ','.join(map(str, xs)) if xs else '-'


def gen_script(rng):
    """tokens, and for each authenticating call whether its variant inputs should verify.
    Slots follow the driver's rule: new/init/initd take the lowest free index, else append."""
    toks, want, slots = [], [], []  # slots: [aead, tag_len, state] or None
    many = rng.random() < 0.2
    for _ in range(rng.randint(1, 24 if many else 12)):
        live = [i for i, s in enumerate(slots) if s and s[2] == 'live']
        anys = [i for i, s in enumerate(slots) if s]
        ops = ['new', 'init', 'initd'] * (2 if many else 1) + ['err', 'clear', 'query']
        if live:
            ops += ['seal', 'open', 'scatter', 'gather', 'sealv', 'openv', 'openvd'] * 2 \
                + ['zero', 'getiv', 'taglen'] + ['free'] * (2 if many else 1)
        if anys:
            ops += ['aead', 'free']
        op = rng.choice(ops)
        if op in ('new', 'init', 'initd'):
            a = rng.choice('cx'); k = 32 if rng.random() < 0.9 else rng.choice([0, 16, 31, 33])
            tl = rng.choice([0, 0, 0, 16, 1, 8, 12, 15]) if rng.random() < 0.93 else rng.choice([17, 64])
            toks.append(f'{op}:{a}:{k}:{tl}' + (f':{rng.choice("os")}' if op == 'initd' else ''))
            if k == 32 and tl <= 16:
                free = [i for i, s in enumerate(slots) if s is None]
                st = [a, tl or 16, 'live']
                if free: slots[free[0]] = st
                else: slots.append(st)
            continue
        if op == 'query':
            toks.append(f'query:{rng.choice("cx")}'); continue
        if op in ('err', 'clear'):
            toks.append(op); continue
        if op in ('aead', 'free'):
            s = rng.choice(anys); toks.append(f'{op}:{s}')
            if op == 'free': slots[s] = None
            continue
        s = rng.choice(live); a, tl, _ = slots[s]
        if op == 'zero':
            toks.append(f'zero:{s}'); slots[s][2] = 'zeroed'; continue
        if op == 'getiv':
            toks.append(f'getiv:{s}'); continue
        if op == 'taglen':
            big = (1 << 64) - 1
            toks.append(f'taglen:{s}:{rng.choice([0, 5, big])}:{rng.choice([0, 3, big - 16, big - tl, big])}'); continue
        nl = (12 if a == 'c' else 24) if rng.random() < 0.93 else rng.choice([0, 12, 16, 24, 25])
        p = ':p' if rng.random() < 0.25 else ''
        ad = length(rng, [0, 1, 13, 64, 100], 0.05)
        if op in ('seal', 'open'):
            n = length(rng)
            if op == 'open' and n < tl: n = tl + n
            base = n + tl if op == 'seal' else n - tl
            mo = base if rng.random() < 0.7 else max(0, base + rng.choice([-1, 1, 16, -tl]))
            toks.append(f'{op}:{s}:{nl}:{ad}:{n}:{mo}{p}')
        elif op == 'scatter':
            n, ex = length(rng), rng.choice([0, 0, 1, 15, 64, 65, 200])
            mt = ex + tl if rng.random() < 0.75 else max(0, ex + tl + rng.choice([-1, 1, -tl]))
            toks.append(f'scatter:{s}:{nl}:{ad}:{n}:{ex}:{mt}{p}')
        elif op == 'gather':
            t = tl if rng.random() < 0.85 else rng.choice([0, 16, 321])
            toks.append(f'gather:{s}:{nl}:{ad}:{length(rng)}:{t}{p}')
        else:
            many_io = rng.random() < 0.15
            adl, iol = lens(rng, False), lens(rng, many_io)
            if op == 'sealv':
                mt = tl if rng.random() < 0.8 else rng.choice([0, tl - 1 if tl else 0, 64])
                toks.append(f'sealv:{s}:{nl}:{mt}:{lst(adl)}:{lst(iol)}{p}')
            elif op == 'openv':
                toks.append(f'openv:{s}:{nl}:{lst(adl)}:{lst(iol)}{p}')
            else:
                t = tl if rng.random() < 0.85 else rng.choice([0, 16, 321])
                toks.append(f'openvd:{s}:{nl}:{t}:{lst(adl)}:{lst(iol)}{p}')
        if op in AUTH:
            want.append(rng.random() < 0.6)
    return toks, want


def _split(data, sizes):
    out, i = [], 0
    for n in sizes:
        out.append(data[i:i + n]); i += n
    return out


def gen_input(toks, want, rng):
    """stdin for one secret variant; authenticating calls marked in `want` get genuine inputs
    whenever their public parameters allow success."""
    stdin, slots, w = bytearray(), [], iter(want)

    def seal_as(c, nonce, pt, ad):
        r = ref_script._keystream_seal(c, nonce, pt, ad)
        return None if r is None else r[0] + r[1][:c.tag_len]

    for t in toks:
        f = t.split(':'); op = f[0]
        if op in ('new', 'init', 'initd'):
            k, tl = int(f[2]), int(f[3]); key = rng.randbytes(k); stdin += key
            if k == 32 and tl <= 16:
                c = ref_script.Ctx(f[1], key, tl or 16, op == 'new')
                free = [i for i, x in enumerate(slots) if x is None]
                if free: slots[free[0]] = c
                else: slots.append(c)
        elif op == 'free':
            slots[int(f[1])] = None
        elif op in ('seal', 'scatter', 'sealv'):
            c = slots[int(f[1])]; nl = int(f[2])
            if op == 'seal':
                ad, n = int(f[3]), int(f[4]); stdin += rng.randbytes(nl + ad + n)
            elif op == 'scatter':
                ad, n, ex = int(f[3]), int(f[4]), int(f[5]); stdin += rng.randbytes(nl + ad + n + ex)
            else:
                stdin += rng.randbytes(nl + sum(ref_script._list(f[4])) + sum(ref_script._list(f[5])))
        elif op in AUTH:
            c = slots[int(f[1])]; nl = int(f[2]); valid = next(w)
            nonce = rng.randbytes(nl)
            if op in ('open', 'gather'):
                adl = [int(f[3])]; n = int(f[4])
                iol = [n]
            elif op == 'openv':
                adl, iol = ref_script._list(f[3]), ref_script._list(f[4])
            else:
                adl, iol = ref_script._list(f[4]), ref_script._list(f[5])
            ad = rng.randbytes(sum(adl)); total = sum(iol)
            if op == 'gather': tl_given = int(f[5])
            elif op == 'openvd': tl_given = int(f[3])
            else: tl_given = c.tag_len
            ctlen = total - c.tag_len if op in ('open', 'openv') else total
            data = tag = None
            if valid and ctlen >= 0 and tl_given == c.tag_len:
                full = seal_as(c, nonce, rng.randbytes(ctlen), ad)
                if full is not None:
                    data, tag = (full, b'') if op in ('open', 'openv') else (full[:ctlen], full[ctlen:])
            if data is None:
                data, tag = rng.randbytes(total), (rng.randbytes(tl_given) if op in ('gather', 'openvd') else b'')
                # a short tag can verify by chance (1 byte: 1/256); change it until it does not
                while ctlen >= 0 and tl_given == c.tag_len and c.tag_len > 0:
                    ct_, tg_ = (data[:ctlen], data[ctlen:]) if op in ('open', 'openv') else (data, tag)
                    if ref_script._open_detached(c, nonce, ct_, tg_, ad) is None:
                        break
                    if op in ('open', 'openv'): data = data[:-1] + bytes([data[-1] ^ 1])
                    else: tag = bytes([tag[0] ^ 1]) + tag[1:]
            stdin += nonce + ad + data + tag
    return bytes(stdin)


def run(name, toks, stdin):
    sp = os.path.join(OUT, name + '.in'); open(sp, 'wb').write(stdin)
    r = subprocess.run([CTRUN, ELF, sp, os.path.join(OUT, name + '.ct'), os.environ.get('HWCAP', '3'),
                        os.environ.get('MAXSTEPS', '500000000'), 'script'] + toks,
                       capture_output=True, text=True, timeout=7200, env=dict(os.environ, CTRUN_CHECK='1'))
    info = {l.split()[0]: l for l in r.stdout.splitlines() if l}
    ex = info.get('exit', ''); parts = ex.split()
    sem_exit = int(parts[1]) if parts else None
    sem_out = bytes.fromhex(parts[3]) if len(parts) > 3 and parts[2] == 'stdout' and parts[3] != 'stderr' else b''
    q = subprocess.run(['qemu-aarch64', ELF] + toks, input=stdin, capture_output=True)
    return dict(sem_exit=sem_exit, sem_out=sem_out, q_exit=q.returncode, q_out=q.stdout,
                steps=info['steps'].split()[1] if 'steps' in info else '?', var=info.get('varTime', ''),
                err=r.stderr[-300:] if sem_exit is None else '')


def masked(b, spans):
    b = bytearray(b)
    for o, n in spans:
        b[o:o + n] = b'\0' * n
    return bytes(b)


def case(i, seed):
    rng = random.Random(seed); toks, want = gen_script(rng)
    res, verdicts = [], []
    for v in 'ab':
        stdin = gen_input(toks, want, random.Random(f'{seed}-{v}'))
        rx, rout, rv, spans = ref_script.run(toks, stdin)
        r = run(f'{i:04d}{v}', toks, stdin)
        r['ref_ok'] = r['sem_exit'] == rx and masked(r['sem_out'], spans) == rout
        res.append(r); verdicts.append(rv)
    ok_q = all(r['sem_exit'] == r['q_exit'] and r['sem_out'] == r['q_out'] for r in res)
    ok_ref = all(r['ref_ok'] for r in res)
    same_pub = verdicts[0] == verdicts[1]
    ta, tb = (os.path.join(OUT, f'{i:04d}{v}.ct') for v in 'ab')
    same = os.path.exists(ta) and os.path.exists(tb) and open(ta, 'rb').read() == open(tb, 'rb').read()
    return dict(i=i, seed=seed, script=' '.join(toks), verdicts=verdicts[0], qemu=ok_q, ref=ok_ref,
                same_pub=same_pub, ct_equal=same, exit=res[0]['sem_exit'], steps=res[0]['steps'],
                var=res[0]['var'], err=res[0]['err'])


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 20; jobs = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    seed0 = int(sys.argv[3]) if len(sys.argv) > 3 else 1000
    with cf.ThreadPoolExecutor(jobs) as ex:
        results = list(ex.map(lambda i: case(i, seed0 + i), range(n)))
    bad = 0
    for r in results:
        good = r['qemu'] and r['ref'] and r['same_pub'] and r['ct_equal']
        bad += not good
        print(f"{'OK ' if good else 'BAD'} #{r['i']:04d} seed={r['seed']} exit={r['exit']} steps={r['steps']} "
              f"qemu={r['qemu']} ref={r['ref']} pub={r['same_pub']} ct_equal={r['ct_equal']} {r['var']} {r['err']}"
              f"| {r['script']} | verdicts {r['verdicts']}")
    json.dump(results, open(os.path.join(OUT, 'results.json'), 'w'), indent=1)
    print(f'{n - bad}/{n} OK')
