#!/usr/bin/env python3
"""Return sites of every contract entry (R2, session 10; q760/q762-q764: the per-call contracts left
the return address x30 free, so a "call" could stop inside its own code).

returnSites(E) = the addresses after the instructions that call E:
  - `bl E` at a            -> a + 4
  - `b E` (a tail call, from a function F other than E's own) -> returnSites(F's entry)
  - `blr xN` at a, where a run of the battery observed the call to E (callprobe ENTER lines), -> a + 4
Usage: return_sites.py DISASSEMBLY SYMTAB [CALLPROBE_LOGS...]
  DISASSEMBLY: objdump -d of driver/script-full.elf; SYMTAB: objdump -t of the same file.
Prints a table and writes tools/return_sites.json."""
import collections, json, pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
dis, symtab = sys.argv[1], sys.argv[2]
logs = sys.argv[3:]

# function symbols: start -> (name, size)
funcs = {}
for line in open(symtab):
    m = re.match(r'^([0-9a-f]{16}) (.{7}) (\S+)\s+([0-9a-f]{16}) (?:\.hidden )?(\S+)$', line.rstrip())
    if m and 'F' in m.group(2) and m.group(3) == '.text':
        a, sz = int(m.group(1), 16), int(m.group(4), 16)
        funcs.setdefault(a, (m.group(5), sz))
starts = sorted(funcs)


def func_of(a):
    import bisect
    i = bisect.bisect_right(starts, a) - 1
    if i >= 0:
        s = starts[i]
        if a < s + max(funcs[s][1], 4):
            return s
    return None


insns = []
for line in open(dis):
    m = re.match(r'^\s+([0-9a-f]+):\s+[0-9a-f]{8}\s+(\S+)\s*(.*)$', line)
    if m:
        insns.append((int(m.group(1), 16), m.group(2), m.group(3)))

direct = collections.defaultdict(set)   # E -> return sites from bl
tails = collections.defaultdict(set)    # E -> entries of functions that tail-call E
blr_sites = set()
for a, op, args in insns:
    t = re.match(r'([0-9a-f]+)', args)
    if op == 'bl' and t:
        direct[int(t.group(1), 16)].add(a + 4)
    elif op == 'b' and t:
        tgt = int(t.group(1), 16)
        f = func_of(a)
        if tgt in funcs and f is not None and f != tgt and func_of(tgt) != f:
            tails[tgt].add(f)
    elif op == 'blr':
        blr_sites.add(a + 4)

# dynamic: ENTER id name depth sp x30 ... ; the entry pc is the watched address, given per name by the spec files
observed = collections.defaultdict(set)
spec = {}
for sp in (ROOT / 'checks/calls').glob('spec_*.txt'):
    for line in open(sp):
        f = line.split()
        if len(f) >= 2 and f[0].startswith('0x'):
            spec[f[1]] = int(f[0], 16)
for lg in logs:
    for line in open(lg, errors='replace'):
        if line.startswith('ENTER '):
            f = line.split()
            name, x30 = f[2], int(f[5])
            if name in spec:
                observed[spec[name]].add(x30)


def sites(E, seen=()):
    out = set(direct[E])
    for F in tails[E]:
        if F not in seen:
            out |= sites(F, seen + (E,))
    out |= {r for r in observed[E] if r in blr_sites}
    return out


ENTRIES = {}
for p in (ROOT / 'lib').glob('Def_ChachaPolyCt_*.lean'):
    s = p.read_text()
    for m in re.finditer(r'def (\w+Addr) : BitVec 64 := (0x[0-9a-f]+)#64', s):
        ENTRIES[m.group(1)] = int(m.group(2), 16)
    for m in re.finditer(r'def (\w+Addr) : \w+(?: \d+)? → BitVec 64\n((?:  \| .*\n)+)', s):
        for mm in re.finditer(r'\| (\S+) => (0x[0-9a-f]+)#64', m.group(2)):
            ENTRIES['%s %s' % (m.group(1), mm.group(1))] = int(mm.group(2), 16)

res = {}
for name, E in sorted(ENTRIES.items(), key=lambda kv: kv[1]):
    if E not in funcs:
        continue   # data addresses
    r = sites(E)
    obs = observed[E]
    res[hex(E)] = dict(name=name, sym=funcs[E][0], sites=sorted(r), observed=sorted(obs),
                       unexplained=sorted(obs - r))
    print('%-28s %-40s %3d sites, observed %3d, unexplained %s' % (
        name, funcs[E][0], len(r), len(obs), [hex(x) for x in sorted(obs - r)]))
(ROOT / 'tools/return_sites.json').write_text(json.dumps(res, indent=1))

# --- the Lean table for lib/Def_ChachaPolyCt_Calls.lean (between the RETURN-SITES markers) ---
NOT_CALLS = {'startAddr', 'mainAddr', 'tlInitAddr', 'tlDestructorAddr', 'nodtorAddr'}
import subprocess
def demangle(s):
    try:
        return subprocess.run(['c++filt', s], capture_output=True, text=True).stdout.strip().split('(')[0]
    except Exception:
        return s
rows = []
for e, d in sorted(res.items(), key=lambda kv: int(kv[0], 16)):
    if d['name'] in NOT_CALLS:
        continue
    assert d['sites'], d
    sites = ', '.join('%#x' % x for x in d['sites'])
    rows.append('  -- %s (%s)\n  (%s, [%s])' % (demangle(d['sym']).replace('bssl::', ''), d['name'], e, sites))
table = ('/-- Each function entry the contracts are about, with the return addresses of its calls. -/\n'
         'def returnSiteTable : List (Nat × List Nat) := [\n' + ',\n'.join(rows) + ']\n')
p = ROOT / 'lib/Def_ChachaPolyCt_Calls.lean'
s = p.read_text()
a, b = '-- RETURN-SITES BEGIN (tools/return_sites.py)\n', '-- RETURN-SITES END\n'
if a in s:
    i, j = s.index(a) + len(a), s.index(b)
    s = s[:i] + table + s[j:]
    p.write_text(s)
    print('table written:', len(rows), 'entries')
else:
    print('markers missing; table not written')
