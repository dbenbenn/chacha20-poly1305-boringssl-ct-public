#!/usr/bin/env python3
"""Summarize a havocprobe log (run_havoc.py's OUT_LOG): entries and perturbed copies per function,
every failing copy grouped by function and failure, and every bisected culprit with the symbol of
each memory address (source/script.nm.txt). Usage: summarize.py LOG"""
import os, re, sys, collections, bisect

HERE = os.path.dirname(os.path.abspath(__file__))
NM = os.path.join(HERE, '..', '..', 'source', 'script.nm.txt')


def load_syms():
    syms = []
    for l in open(NM):
        p = l.split()
        if len(p) == 4:
            syms.append((int(p[0], 16), int(p[1], 16), p[3]))
    syms.sort()
    return syms


SYMS = load_syms()
KEYS = [s[0] for s in SYMS]


def sym(a):
    i = bisect.bisect_right(KEYS, a) - 1
    best = None
    while i >= 0 and SYMS[i][0] > a - 0x2000:
        b, n, name = SYMS[i]
        if b <= a < b + max(n, 1):
            best = f'{name}+{a - b:#x}'
            break
        i -= 1
    if best is None:
        if 0x100fe10 <= a < 0x100fe78: best = f'.got+{a - 0x100fe10:#x}'
        elif 0x1011088 <= a < 0x1011150: best = f'builtin_tls(pthread)+{a - 0x1011088:#x}'
        else: best = '?'
    return best


def main():
    log = sys.argv[1]
    entries = collections.Counter(); copies = collections.Counter(); failc = collections.Counter()
    refbad = []; fails = collections.defaultdict(list); culprits = []; errs = []
    script = None; nscripts = 0
    for l in open(log):
        l = l.rstrip('\n')
        if l.startswith('== #'):
            script = l.split()[1]; nscripts += 1; continue
        if l.startswith('ENTRY'):
            p = l.split()
            name = p[2]; entries[name] += 1
            m = re.search(r'fails=(\d+)/(\d+)', l)
            if m:
                copies[name] += int(m.group(2)); failc[name] += int(m.group(1))
            if 'ref=FAIL' in l: refbad.append(f'{script} {l}')
        elif l.startswith('FAIL'):
            p = l.split(' | ')
            name = l.split()[2]
            kind = re.sub(r'pc=0x[0-9a-f]+', 'pc=*', p[1])
            kind = re.sub(r'\d+', 'N', kind) if kind.startswith('ENVKEPT frozen') else kind
            fails[(name, kind)].append(script)
        elif l.startswith('CULPRIT'):
            p = l.split(' | ')
            locs = p[2].split() if len(p) > 2 else []
            shown = []
            for x in locs:
                m = re.match(r'm(0x[0-9a-f]+)=(0x[0-9a-f]+)', x)
                shown.append(f'{x} ({sym(int(m.group(1), 16))})' if m else x)
            culprits.append(f'{script} {p[0]} | {p[1]} | ' + ' '.join(shown))
        elif l.startswith(('ERROR', 'STDERR', 'END stuck', 'END fuel')):
            errs.append(f'{script} {l[:200]}')
    print(f'scripts {nscripts} entries {sum(entries.values())} perturbed copies {sum(copies.values())} '
          f'failing copies {sum(failc.values())} reference failures {len(refbad)} run errors {len(errs)}')
    print('\n## per function: entries / perturbed copies / failing copies')
    for name in sorted(entries):
        print(f'{name:22s} {entries[name]:6d} {copies[name]:7d} {failc[name]:6d}')
    print('\n## failing copies by function and failure (scripts)')
    for (name, kind), ss in sorted(fails.items()):
        print(f'{name} | {kind} | {len(ss)} copies in {len(set(ss))} scripts, e.g. {sorted(set(ss))[:5]}')
    print('\n## culprits (minimal perturbations that still fail)')
    for c in culprits: print(c)
    if refbad:
        print('\n## reference runs that failed (unperturbed)')
        for r in refbad[:50]: print(r)
    if errs:
        print('\n## run errors')
        for e in errs[:50]: print(e)


if __name__ == '__main__':
    main()
