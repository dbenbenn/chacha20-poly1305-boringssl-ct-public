#!/usr/bin/env python3
"""M17 (lib/Def_ChachaPolyCt_Driver.lean) executed on the battery: heapprobe's LOOP lines (main's loop
head 0x1001758 and epilogue 0x100294c) against the script interpreter's state after each token
(checks/DriverCheck.lean, `tokStep` on the real stdin).

Per loop-head visit (token i, 1-based), the clauses of `DrvAt`/`DrvMem`/`TokPre`:
  registers x20=10, x21=2^40, x22=0x199999999999999a, x24=i, x25=argv, x26=0x100030c ("new:"),
  x29=sp+0xa0; argc at [sp+0x78]; sp the same at every head;
  globals: slots/nslots/cap, nslots <= cap, cap = 0 -> tab = 0;
  table entries = the interpreter's slots before token i (free: live byte 0; else live 1/2 by
  zeroed, heap byte = made by `new`), each context's OPENSSL prefix = 576;
  fd 0 offset = the interpreter's pos, stdio readable; fd 1 stdio writable;
  live allocator blocks = error queue's (allocated inside an ERR call, at most 2) + the table
  (tab, 16 cap) + one (q-8, 584) per context, nothing else (DrvBlocks);
  the token's allocator requests outside ERR calls, as a multiset, within drvReqs = tableGrowReqs ++
  tokReqs (Budget), and at most one ERR first use while the queue owns no blocks;
  stack: sp - (lowest sp during the token) <= drvStackNeed (65536);
  writes during the token outside main's frame, below main's locals: only to the driver's globals,
  the error queue's statics, errno, the allocator's statics or its brk area (DrvFp with the smallest
  `others`); none to main's saved registers or above (argv);
and the stop (`TokStop`/`TokPost`): the next visit is the loop head with i+1 only if the interpreter
stepped (`tokStep` some) and i+1 <= #args; the epilogue or the end of the process otherwise; at the
epilogue after the last token with tokStep some, w0 = 0.
Usage: check_drv.py [JOBS]   (writes checks/driver/drv-battery.log)"""
import os, re, subprocess, sys, collections, concurrent.futures as cf

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.join(HERE, '..', '..')
DRV = os.path.join(REPO, 'driver')
ELF = os.path.join(DRV, 'script.elf')
PROBE = os.path.join(os.environ.get('CT_PILOT', 'pilot'), '.lake/build/bin/heapprobe')
WS = os.environ.get('P2M_WORKSPACE', 'p2m-workspace')
LOOP, EPI = 0x1001758, 0x100294c
NEWSTR = 0x100030c
STACK_NEED = 65536


def in_rng(x, lo, n):
    return lo <= x < lo + n


def allowed_write(x, tp, sp):
    pself = tp - 200
    return (in_rng(x, 0x1011008, 24)                  # DrvGlobals
            or in_rng(x, 0x1011020, 0x60) or in_rng(x, 0x10115e0, 0x840)    # ErrStatic
            or in_rng(x, pself + 112, 8) or in_rng(x, pself + 50, 1)
            or in_rng(x, tp - 0xa4, 4)                # errno
            or in_rng(x, 0x1011218, 0x3a0) or in_rng(x, 0x1011000, 8)       # HeapStatic
            or x >= 0x1012000 and x < 0x1100000       # brk area (allocator memory)
            or in_rng(x, sp, 0xa0))                   # main's locals


def lean_states(cases):
    """run checks/DriverCheck.lean on the cases; returns {path: [lines]}"""
    with open(os.path.join(HERE, 'drv_cases.txt'), 'w') as f:
        for path, script in cases:
            f.write(f'{path}\t{script}\n')
    env = dict(os.environ, CASES_DIR=HERE)
    r = subprocess.run(['lake', 'env', 'lean', os.path.join(REPO, 'checks', 'DriverCheck.lean')],
                       cwd=WS, env=env, capture_output=True, text=True)
    if r.returncode:
        sys.exit('DriverCheck failed: ' + r.stderr[-2000:] + r.stdout[-2000:])
    out = collections.defaultdict(list)
    cur = None
    for line in open(os.path.join(HERE, 'drv_lean.txt')):
        line = line.rstrip('\n')
        if line.startswith('CASE '):
            cur = line[5:]
        else:
            out[cur].append(line)
    return out


def parse_lean(lines):
    """[(i, stepped, isMake, verdict, reqs, pos, slots)]"""
    toks = []
    for l in lines:
        parts = l.split(' | ')
        h = parts[0].split()
        reqs = [tuple(map(int, x.split(':'))) for x in parts[1].split()] if len(parts) > 1 else []
        if h[0] == 'STOP':
            toks.append((int(h[1]), False, h[2] == '1', None, reqs, None, None))
        else:
            tail = parts[2].split()
            toks.append((int(h[1]), True, h[2] == '1', h[3], reqs, int(tail[0]), tail[1:]))
    return toks


def lowest_free(slots):
    for j, x in enumerate(slots):
        if x is None:
            return j
    return len(slots)


def check(job):
    name, script, stdin_path, hw, lean = job
    args = script.split()
    errs = []
    out = subprocess.run([PROBE, ELF, stdin_path, hw, '500000000', 'script'] + args,
                         capture_output=True, text=True, timeout=7200).stdout.splitlines()
    toks = parse_lean(lean)
    # public state before the current token: slots as (aead/tagLen/zeroed, heap) or None
    slots, pos = [], 0
    live = {}            # ptr -> (req, isErr)
    in_err = 0
    reqs = collections.Counter()
    err_first = 0
    first_sp = argv = None
    i = 0                # index of the token about to run (0 = before the first LOOP)
    last = None          # last LOOP record
    stats = collections.Counter()
    maxstack = 0
    end = None
    for line in out:
        if line.startswith('ECALL'):
            in_err += 1
        elif line.startswith('ERET'):
            in_err -= 1
        elif line.startswith('CALL '):
            w = line.split()
            kind, x0, x1 = w[1], int(w[2]), int(w[3])
            pend = (kind, x0, x1)
            if not in_err and i >= 1:
                if kind == 'malloc':
                    reqs[(x0, 0)] += 1
                elif kind == 'realloc':
                    reqs[(x1, 1 if x0 else 0)] += 1
                elif kind == 'calloc':
                    reqs[(x0 * x1, 0)] += 1
            elif in_err and kind in ('malloc', 'calloc', 'realloc') and i >= 1:
                err_first += 1
        elif line.startswith('RET '):
            w = line.split()
            kind, r0 = w[1], int(w[2])
            k, x0, x1 = pend
            if k in ('malloc', 'calloc'):
                live[r0] = (x0 if k == 'malloc' else x0 * x1, bool(in_err))
            elif k == 'realloc':
                if x0:
                    live.pop(x0, None)
                live[r0] = (x1, bool(in_err))
            elif k == 'free':
                live.pop(x0, None)
        elif line.startswith('LOOP '):
            sec = line.split(' | ')
            h = sec[0].split()
            kv = dict(zip(h[2::2], h[3::2]))
            pc, sp, tp, minsp = int(h[1]), int(kv['sp']), int(kv['tp']), int(kv['minsp'])
            regs = list(map(int, sec[1].split()[1:]))
            frame = list(map(int, sec[2].split()[1:]))
            tab, ns, cp = map(int, sec[3].split()[1:])
            ents = [tuple(map(int, e.split('/'))) for e in sec[4].split()]
            wr = [tuple(map(int, r.split('-'))) for r in sec[5].split()[1:][0].split(',') if r] \
                if len(sec[5].split()) > 1 else []
            if first_sp is None:
                first_sp, argv = sp, regs[25]
            # --- the stop of the previous token
            if i >= 1:
                ti = toks[i - 1] if i - 1 < len(toks) else None
                stats['tokens'] += 1
                if ti is None or ti[0] != i:
                    errs.append(f'token {i}: no interpreter line')
                    break
                stepped = ti[1]
                if pc == LOOP:
                    if not stepped:
                        errs.append(f'token {i}: loop continues but tokStep is none')
                    if i + 1 > len(args):
                        errs.append(f'token {i}: loop head past the last token')
                else:
                    if stepped and i < len(args):
                        errs.append(f'token {i}: epilogue although tokStep stepped and tokens remain')
                    if stepped and i == len(args) and regs[0] % 2**32 != 0:
                        errs.append(f'token {i}: epilogue w0 {regs[0]} after the last token')
                    if not stepped and regs[0] % 2**32 != 2:
                        errs.append(f'token {i}: epilogue w0 {regs[0]} after a stop')
                # requests within drvReqs
                pre_slots, pre_cap = last['slots'], last['cap']
                grow = []
                if ti[2] and lowest_free(pre_slots) == len(pre_slots) and len(pre_slots) == pre_cap:
                    grow = [(16 * (4 if pre_cap == 0 else 2 * pre_cap), 1 if pre_cap else 0)]
                allow = collections.Counter(grow + ti[4])
                over = reqs - allow
                if over:
                    errs.append(f'token {i}: requests outside drvReqs: {dict(over)}')
                if err_first and last['O']:
                    errs.append(f'token {i}: ERR allocation while the queue owns blocks')
                stats['reqs'] += sum(reqs.values())
                # stack and writes
                maxstack = max(maxstack, sp - minsp)
                if sp - minsp > STACK_NEED:
                    errs.append(f'token {i}: stack {sp - minsp} > {STACK_NEED}')
                for lo, hi in wr:
                    for x in range(lo, hi):
                        if not allowed_write(x, tp, sp):
                            errs.append(f'token {i}: write outside DrvFp at {hex(x)}')
                            break
                # interpreter state after the token
                if stepped:
                    made = lowest_free(pre_slots) if ti[2] else None
                    newslots = []
                    for j, sl in enumerate(ti[6]):
                        if sl == '-':
                            newslots.append(None)
                        elif j == made:
                            newslots.append((sl, args[i - 1].startswith('new:')))
                        else:
                            newslots.append((sl, pre_slots[j][1]))
                    slots, pos = newslots, ti[5]
            if pc == EPI:
                stats['epilogues'] += 1
            # --- DrvMem at this visit (the state before token i+1, or at the epilogue)
            if sp != first_sp:
                errs.append(f'visit {i}: sp {sp} != {first_sp}')
            fd0 = kv['fd0'].split('/')
            if not (fd0[1] == 'Arm64.FdKind.stdio' and fd0[2] == 'true' and int(fd0[0]) == pos):
                errs.append(f'visit {i}: fd0 {kv["fd0"]} pos {pos}')
            if kv['fd1'] != 'Arm64.FdKind.stdio/true':
                errs.append(f'visit {i}: fd1 {kv["fd1"]}')
            if not (ns <= cp and (cp != 0 or tab == 0)):
                errs.append(f'visit {i}: table {tab} {ns} {cp}')
            if ns != len(slots):
                errs.append(f'visit {i}: nslots {ns} != {len(slots)}')
            want_blocks = set()
            if cp:
                want_blocks.add((tab, 16 * cp))
            for j, (e, sl) in enumerate(zip(ents, slots)):
                q, heap, lv, _, pre = e
                if sl is None:
                    if lv != 0:
                        errs.append(f'visit {i}: slot {j} free but live byte {lv}')
                else:
                    zeroed = sl[0].endswith('/1')
                    if lv != (2 if zeroed else 1) or heap != (1 if sl[1] else 0) or pre != 576:
                        errs.append(f'visit {i}: slot {j} entry {e} vs {sl}')
                    want_blocks.add((q - 8, 584))
            O = {p for p, (r, er) in live.items() if er}
            have = {(p, r) for p, (r, er) in live.items() if not er}
            if have != want_blocks:
                errs.append(f'visit {i}: live blocks {sorted(have ^ want_blocks)[:4]} differ')
            if len(O) > 2:
                errs.append(f'visit {i}: {len(O)} ERR blocks')
            if pc == LOOP:
                i += 1
                want = {20: 10, 21: 2**40, 22: 0x199999999999999a, 24: i, 25: argv, 26: NEWSTR,
                        29: sp + 0xa0}
                for r, v in want.items():
                    if regs[r] != v:
                        errs.append(f'visit {i}: x{r} = {regs[r]} != {v}')
                if frame[15] != len(args) + 1:
                    errs.append(f'visit {i}: argc slot {frame[15]}')
            last = {'slots': slots, 'cap': cp, 'O': bool(O)}
            reqs = collections.Counter()
            err_first = 0
            if pc == EPI:
                i = None
        elif line.startswith('END'):
            end = line
            if i is not None and i >= 1:      # the process ended during token i
                ti = toks[i - 1] if i - 1 < len(toks) else None
                stats['exits'] += 1
                if ti is None or ti[1] or 'Exited 0x0000000000000002' not in line:
                    errs.append(f'token {i}: process ended ({line}) but tokStep {ti and ti[1]}')
    if end is None:
        errs.append('no END')
    stats['maxstack'] = maxstack
    return name, errs, stats


def main():
    jobs_n = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    sets = (('runs-v3-h3', os.path.join(DRV, 'battery-v3-h3.log'), '3'),
            ('runs-v3-h0', os.path.join(DRV, 'battery-v3-h0.log'), '0'))
    outname = 'drv-battery.log'
    if len(sys.argv) > 2 and sys.argv[2] == 'stops':
        sets = ((os.path.join(HERE, 'stops'), os.path.join(HERE, 'stops', 'stops.log'), '3'),)
        outname = 'drv-stops.log'
    cases = []
    for d, log, hw in sets:
        for line in open(log):
            m = re.match(r'OK\s+#(\d+) .*? \| (.*?) \| verdicts', line)
            if m:
                runs = d if os.path.isabs(d) else os.path.join(DRV, d)
                cases.append((f'{os.path.basename(d)}/{m.group(1)}', m.group(2),
                              os.path.join(runs, m.group(1) + 'a.in'), hw))
    lean = lean_states([(c[2], c[1]) for c in cases])
    jobs = [(n, s, p, hw, lean[p]) for n, s, p, hw in cases]
    tot = collections.Counter()
    bad = 0
    with open(os.path.join(HERE, outname), 'w') as log, cf.ThreadPoolExecutor(jobs_n) as ex:
        for name, errs, stats in ex.map(check, jobs):
            tot.update({k: v for k, v in stats.items() if k != 'maxstack'})
            tot['maxstack'] = max(tot['maxstack'], stats['maxstack'])
            if errs:
                bad += 1
            log.write(f'{"OK " if not errs else "BAD"} {name} {dict(stats)} {"; ".join(errs[:5])}\n')
            log.flush()
        summary = f'{len(jobs) - bad}/{len(jobs)} OK; {dict(tot)}'
        log.write(summary + '\n')
    print(summary)


if __name__ == '__main__':
    main()
