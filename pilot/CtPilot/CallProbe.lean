/-
callprobe (untrusted): run one input of an ELF and, at the entry and the return of every watched
function, dump what the mission's per-call contracts (internal milestones M2-M14) talk about, for the
checkers in the mission repo's `checks/calls/`.

Usage: callprobe ELF STDIN HWCAP FUEL SPEC ARGV...
SPEC: lines `HEXADDR NAME ITEM...`; an ITEM names a buffer to dump at entry and at return:
  `n=A:L`            a buffer at address A of length L;
  `n=vec:A:C:S:P:Q`  the C elements of an array at A with stride S, each naming a buffer whose address
                     is the 8-byte word at offset P and whose length is the 8-byte word at offset Q;
  A, L, C are `xN` (register at entry), `sN` (the N-th 8-byte stack word at entry), `*xN` (the 8-byte
  word at address xN), or a decimal constant, optionally followed by `+K` (decimal).
Output:
  `ENTER id name depth sp x30 | r x0..x8 | s st0..st7 | b n=addr:len:hex ...`
  `RET id name x0 need status | cs <changed callee-saved regs> | b n=...hex | wr lo-hi,...`
where `need` = entry sp minus the lowest sp inside the call, and `wr` lists the bytes the call wrote
outside the stack it used (`[lowest sp, entry sp)`). Buffers over 2^20 bytes are dumped as `-`.
-/
import CtPilot.Runner

open Arm64 Arm64.Process

namespace CtPilot.CallProbe

structure Run where
  s : State
  base : Mem LinuxVmMeta
  bp : Std.HashSet Nat
  pages : Pages

def Run.step (r : Run) : Except String (Option (Run × Array (Nat × Nat))) := do
  let s := r.s
  let svc := atSvc s
  match stepState s with
  | none => return none
  | some s' =>
    let s' := match (if svc then flattenRead s s' else none) with
      | none => s'
      | some f => f
    let effs := stepEffects Program.pureMem s s'
    match (if svc then svcPages s s' else some #[]) with
    | none => throw s!"unknown syscall x8={(s.regs.read 8).toNat} at {s.pc.toHex}"
    | some extra =>
      let mut wr : Array (Nat × Nat) := #[]
      for e in effs do
        match e with
        | .memWrite a b => wr := wr.push (a.toNat, b)
        | _ => pure ()
      -- a read syscall writes the buffer without memWrite effects
      if svc && (s.regs.read 8).toNat == 63 then
        let r0 := (s'.regs.read 0).toNat
        if r0 < 2 ^ 63 then wr := wr.push ((s.regs.read 1).toNat, r0)
      let pages := effs.foldl (fun pg e => match e with
        | .memWrite a b => refreshBytes s'.mem pg a.toNat b
        | _ => pg) r.pages
      let pages := extra.foldl (copyPage s'.mem) pages
      let m := overlay r.base (some r.bp) pages
      return some ({ r with s := flattenRegs { s' with mem := m }, pages }, wr)

def mkRun (img : ElfImage) (inputs : ProcessInputs) : Except String Run := do
  let s0 ← img.loadState inputs
  let m ← fastInitMem img inputs
  let (_, st) ← buildInitialStack img inputs
  let rs := (img.segments ++ [st]).map fun r => (r.start.toNat, r.bytes.length)
  let stackBase := inputs.init.stackTop.toNat - inputs.init.stackSize
  let bp := (rs ++ [(stackBase, inputs.init.stackSize)]).foldl
    (fun h (a, l) => (pagesOf a l #[]).foldl (·.insert ·) h) ({} : Std.HashSet Nat)
  return { s := { s0 with mem := m }, base := m, bp, pages := {} }

def rd (m : Memory) (a : Nat) : Nat := (m.read8 (BitVec.ofNat 64 a)).toNat
def rdLe (m : Memory) (a n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => rd m (a + i) + 256 * acc) 0

def hexByte (b : Nat) : String :=
  let d := "0123456789abcdef".toList
  String.mk [d[b / 16]!, d[b % 16]!]

def dumpHex (m : Memory) (a n : Nat) : String :=
  if n > 2 ^ 20 then "-" else
  String.join ((List.range n).map fun i => hexByte (rd m (a + i)))

/-- An address or length expression of the spec. -/
def evalExpr (s : State) (e : String) : Nat :=
  if e.startsWith "*tp-" then rdLe s.mem (s.tpidrEl0.toNat - (e.drop 4).toNat!) 8 else
  let (base, off, neg) := match e.splitOn "+" with
    | [b, o] => (b, o.toNat!, false)
    | _ => match e.splitOn "-" with
      | [b, o] => (b, o.toNat!, true)
      | _ => (e, 0, false)
  let v :=
    if base == "tp" then s.tpidrEl0.toNat else
    if base.startsWith "*x" then rdLe s.mem (s.regs.read (BitVec.ofNat 5 (base.drop 2).toNat!)).toNat 8
    else if base.startsWith "x" then (s.regs.read (BitVec.ofNat 5 (base.drop 1).toNat!)).toNat
    else if base.startsWith "s" then rdLe s.mem (s.sp.toNat + 8 * (base.drop 1).toNat!) 8
    else base.toNat!
  (if neg then v + 2 ^ 64 - off else v + off) % 2 ^ 64

/-- The buffers an item names, at the entry state `s`. -/
def bufsOf (s : State) (item : String) : List (String × Nat × Nat) :=
  match item.splitOn "=" with
  | [n, rest] =>
    match rest.splitOn ":" with
    | ["vec", a, c, st, p, q] =>
      let a := evalExpr s a; let c := evalExpr s c
      let st := st.toNat!; let p := p.toNat!; let q := q.toNat!
      (List.range (min c 4096)).map fun i =>
        (s!"{n}{i}", rdLe s.mem (a + st * i + p) 8, rdLe s.mem (a + st * i + q) 8)
    | [a, l] => [(n, evalExpr s a, evalExpr s l)]
    | _ => []
  | _ => []

/-- Session 13 shared environment (bundle Calls): `FrozenStatic` bytes (GOT, `libc`, the thread
descriptor except `errno`, `tsd`, `tsd_used`; session 14: `vmlock`). -/
def frozenAddrs : List Nat :=
  (List.range 0x68).map (0x100fe10 + ·) ++ (List.range 0x68).map (0x1010f78 + ·) ++
  (List.range 8).map (0x1011e20 + ·) ++ ((List.range 200).map (0x1011088 + ·)).filter fun a =>
    !(0x10110ac ≤ a && a < 0x10110b0) && !(0x10110f8 ≤ a && a < 0x1011100) && a != 0x10110ba
def writableAddrs : List Nat :=
  (List.range 0x1f0).map (0x100fe10 + ·) ++ (List.range 0xfb0).map (0x1010e78 + ·)
def imagePages : List Nat := (List.range 0x12).map fun i => 0x1000000 + 0x1000 * i
def envSnap (s : State) : Nat × List Nat × List String :=
  (s.tpidrEl0.toNat, frozenAddrs.map fun a => (s.mem.read8 (BitVec.ofNat 64 a)).toNat,
   imagePages.map fun a => s!"{repr (s.mem.perm (BitVec.ofNat 64 a))}/{s.mem.metaReadable (BitVec.ofNat 64 a)}")
/-- `EnvOk` at an entry: the thread pointer, the writable segments read-write; and the stack
pointer off the image (with room for the largest `need`, 65536). -/
def envOkMsg (s : State) : Option String :=
  if s.tpidrEl0.toNat != 0x1011150 then some s!"tp={s.tpidrEl0.toNat}"
  else if !(writableAddrs.all fun a => s.mem.perm (BitVec.ofNat 64 a) == some Perm.rw &&
      s.mem.metaReadable (BitVec.ofNat 64 a)) then some "writable segment not rw"
  else if !((List.range 8).all fun i => s.mem.read8 (BitVec.ofNat 64 (0x1011e20 + i)) == 0#8) then
    some "vmlock nonzero"
  else if s.sp.toNat < 0x1012000 + 65536 then some s!"sp={s.sp.toNat} near image"
  else none

structure Frame where
  env0 : Nat × List Nat × List String := (0, [], [])
  id : Nat
  name : String
  sp : Nat
  ret : Nat
  minSp : Nat
  maxSp : Nat := 0
  inMain : Bool := false
  bufs : List (String × Nat × Nat)
  wr0 : Nat
  regs : List (BitVec 64)
  vlo : List (BitVec 64)

def ranges (xs : Array (Nat × Nat)) : List (Nat × Nat) := Id.run do
  let ys := xs.qsort (fun a b => a.1 < b.1)
  let mut out : Array (Nat × Nat) := #[]
  for (a, n) in ys do
    if n == 0 then continue
    match out.back? with
    | some (lo, hi) => if a ≤ hi then out := out.pop.push (lo, max hi (a + n)) else out := out.push (a, a + n)
    | none => out := out.push (a, a + n)
  return out.toList

def vlo (s : State) (i : Nat) : BitVec 64 := (s.vregs.read (BitVec.ofNat 5 i)).extractLsb' 0 64

def isRw (m : Memory) (a : Nat) : Bool := m.perm (BitVec.ofNat 64 a) == some Perm.rw
def isR (m : Memory) (a : Nat) : Bool :=
  match m.perm (BitVec.ofNat 64 a) with
  | some p => p.r
  | none => false

/-- fd 0 offset, trace length, the last (up to 64) bytes written to stdout. -/
def osInfo (s : State) : String :=
  let off := match s.os.fs.fds 0#64 with
    | some e => toString e.offset
    | none => "none"
  let tr := s.os.trace
  let tail := (tr.drop (tr.length - min tr.length 64)).filterMap fun e => match e with
    | .writeByte .stdout b => some (hexByte b.toNat)
    | _ => none
  s!"off0={off} tr={tr.length} tail={String.join tail}"

def exitView (s : State) : String :=
  let m := s.mem
  let bytes := (List.range 16).map (0x100fe68 + ·) ++ [0x1010f78 + 3] ++ (List.range 8).map (0x10115c8 + ·) ++ (List.range 4).map (0x10115d0 + ·) ++
    (List.range 8).map (0x10115c0 + ·) ++ (List.range 8).map (0x10115b8 + ·) ++ (List.range 8).map (0x1010f60 + ·) ++
    (List.range 0xe8).map (0x1010e78 + ·)
  let readable := bytes.all (isR m)
  let f := 0x1010e78
  s!"readable={readable} fini={rdLe m 0x100fe68 8 == rdLe m 0x100fe70 8} needLocks={rd m (0x1010f78 + 3)} " ++
  s!"oflLock={rdLe m 0x10115d0 4} oflLockRw={(List.range 4).all fun i => isRw m (0x10115d0 + i)} " ++
  s!"ofl={rdLe m 0x10115c8 8} stdin={rdLe m 0x10115c0 8} stdout={rdLe m 0x10115b8 8} stderr={rdLe m 0x1010f60 8 == f} " ++
  s!"lock={decide (rdLe m (f + 0x8c) 4 ≥ 2 ^ 31)} rposEnd={rdLe m (f + 8) 8 == rdLe m (f + 0x10) 8} wposBase={rdLe m (f + 0x28) 8 == rdLe m (f + 0x38) 8}"

/-- The raw layout at `main`'s entry, for `MainLayout`, `TpApart`, `HeapInit` (checked in
`check_sys.py`): sp, x1, tp, each argument's pointer and C-string length, `libc.auxv` and its pair
count, the `AT_RANDOM` seeds, whether `[0x1000000, 0x1012000)` is mapped, brkStart, and whether
the errno and queue-static bytes are rw. -/
def layout (s : State) (args : List (List (BitVec 8))) : String := Id.run do
  let m := s.mem
  let x1 := (s.regs.read 1).toNat
  let argp := (List.range args.length).map fun j =>
    s!"{rdLe m (x1 + 8 * j) 8}:{(args[j]!.takeWhile (· != 0#8)).length + 1}"
  let auxv := rdLe m (0x1010f78 + 8) 8
  let mut k := 0
  let mut rnds : List Nat := []
  while k < 64 do
    let tag := rdLe m (auxv + 16 * k) 8
    if tag == 0 then break
    if tag == 25 then rnds := rnds ++ [rdLe m (auxv + 16 * k + 8) 8]
    k := k + 1
  let img := (List.range 0x12).all fun pg => (List.range 4096).all fun i =>
    (m.perm (BitVec.ofNat 64 (0x1000000 + pg * 4096 + i))).isSome
  return s!"sp={s.sp.toNat} x1={x1} tp={s.tpidrEl0.toNat} argp={",".intercalate argp} " ++
    s!"auxv={auxv} auxvN={k} rnd={",".intercalate (rnds.map toString)} img={img} " ++
    s!"brkStart={s.os.brkStart.toNat} brk={s.os.brk.toNat}"

/-- `MainEntry` (Def_ChachaPolyCt_Sys), clause by clause, at `main`'s entry. -/
def mainReport (s : State) (args : List (List (BitVec 8))) (mapped : Array Nat) (phys0 : Nat) (stdin0 : Nat) : String := Id.run do
  let m := s.mem
  let x1 := (s.regs.read 1).toNat
  let sp := s.sp.toNat
  let mut argvOk := rdLe m (x1 + 8 * args.length) 8 == 0 && sp ≤ x1 &&
    (List.range (8 * (args.length + 1))).all (fun j => isR m (x1 + j))
  for (a, j) in args.zipIdx do
    let p := rdLe m (x1 + 8 * j) 8
    let c := a.takeWhile (· != 0#8)
    argvOk := argvOk && sp ≤ p && p + c.length + 1 ≤ 2 ^ 48 &&
      (List.range (c.length + 1)).all (fun i => isR m (p + i)) &&
      ((List.range c.length).all fun i => rd m (p + i) == (c[i]!).toNat) && rd m (p + c.length) == 0
  let hooks := (List.range 16).all fun i => isR m (0x100fe30 + i) && rd m (0x100fe30 + i) == 0
  let globals := (List.range 24).all fun i => isRw m (0x1011008 + i) && rd m (0x1011008 + i) == 0
  let fd0 := match s.os.fs.fds 0#64 with
    | some e => (e.kind matches .stdio) && e.accMode.canRead && e.offset == 0
    | none => false
  let fd1 := match s.os.fs.fds 1#64 with
    | some e => (e.kind matches .stdio) && e.accMode.canWrite
    | none => false
  -- mapped page runs below 2^48
  let ps := (mapped.filter (fun p => p < 2 ^ 36 && (m.perm (BitVec.ofNat 64 (p * 4096))).isSome)).qsort (· < ·)
  let mut runs := 0
  let mut prev := 0
  for p in ps do
    if runs == 0 || p != prev + 1 then runs := runs + 1
    prev := p
  let stackOk := (List.range 256).all fun k => isRw m (sp - 1 - 4096 * k)
  return s!"MAIN x30={(s.regs.read 30).toNat} argc={(s.regs.read 0).toNat == args.length} argv={argvOk} hooks={hooks} " ++
    s!"globals={globals} fd0={fd0} fd1={fd1} stdinSame={s.os.fs.stdin.length == stdin0} trace={s.os.trace.length} " ++
    s!"phys={s.physMemAvail == phys0} intervals={runs} mappedBytes={ps.size * 4096} sp16={sp % 16 == 0} stackBelow1M={stackOk} " ++
    s!"| exit {exitView s}" ++ s!" | lay {layout s args}"

structure Ctx where
  args : List (List (BitVec 8))
  phys0 : Nat
  stdin0 : Nat

partial def go (c : Ctx) (r : Run) (fuel n : Nat) (spec : Std.HashMap Nat (String × List String))
    (stack : List Frame) (wlog : Array (Nat × Nat)) (nid : Nat) (sawMain : Bool := false) : IO Unit := do
  if fuel == 0 then IO.println s!"END fuel {n}"; return
  let s := r.s
  let pc := s.pc.toNat
  let mut stack := stack
  let mut nid := nid
  -- returns (the process may also have ended inside a call)
  repeat
    match stack with
    | f :: rest =>
      let ended := s.status != .Running
      if ended || (pc == f.ret && s.sp.toNat == f.sp) then
        let x0 := (s.regs.read 0).toNat
        let cs := (List.range 11).filter fun j => s.regs.read (BitVec.ofNat 5 (19 + j)) != f.regs[j]!
        let cv := (List.range 8).filter fun j => vlo s (8 + j) != f.vlo[j]!
        let bs := " ".intercalate (f.bufs.map fun (nm, a, l) => s!"{nm}={a}:{l}:{dumpHex s.mem a l}")
        let ws := (ranges (wlog.extract f.wr0 wlog.size)).filter fun (lo, hi) => !(f.minSp ≤ lo && hi ≤ f.sp)
        let wss := ",".intercalate (ws.map fun (lo, hi) => s!"{lo}-{hi}")
        IO.println s!"RET {f.id} {f.name} {x0} {f.sp - f.minSp} {repr s.status} | cs {cs} v{cv.map (· + 8)} | b {bs} | wr {wss} | os {osInfo s}"
        let (tp1, fz1, pg1) := envSnap s
        let (tp0, fz0, pg0) := f.env0
        if tp1 != tp0 || fz1 != fz0 || pg1 != pg0 then
          let bad := (frozenAddrs.zip (fz0.zip fz1)).filter (fun (_, x, y) => x != y) |>.map (·.1)
          IO.println s!"ENVFAIL {f.id} {f.name} keptTp={tp1 == tp0} frozen={bad.take 8} pages={pg1 == pg0}"
        if f.maxSp > f.sp || f.inMain then
          IO.println s!"BELOWFAIL {f.id} {f.name} above={f.maxSp - f.sp} inMain={f.inMain}"
        stack := rest
        if ended then continue
      else break
    | [] => break
  if s.status != .Running then IO.println s!"END {repr s.status} {n}"; return
  let mut sawMain := sawMain
  if !sawMain && pc == 0x1001704 then
    sawMain := true
    let mapped := (r.bp.toArray ++ r.pages.toArray.map (·.1))
    IO.println (mainReport s c.args mapped c.phys0 c.stdin0)
  stack := stack.map fun f => { f with minSp := min f.minSp s.sp.toNat, maxSp := max f.maxSp s.sp.toNat,
                                       inMain := f.inMain || (0x1001704 ≤ pc && pc < 0x100297c) }
  match spec.get? pc with
  | some (name, _) =>
    if name.startsWith "@" then IO.println s!"POINT {name} {exitView s}"
  | none => pure ()
  match (spec.get? pc).filter (fun (nm, _) => !nm.startsWith "@") with
  | some (name, items) =>
    let bufs := items.flatMap (bufsOf s)
    let regs := " ".intercalate ((List.range 9).map fun i => toString (s.regs.read (BitVec.ofNat 5 i)).toNat)
    let st := " ".intercalate ((List.range 8).map fun j => toString (rdLe s.mem (s.sp.toNat + 8 * j) 8))
    let bs := " ".intercalate (bufs.map fun (nm, a, l) => s!"{nm}={a}:{l}:{dumpHex s.mem a l}")
    IO.println s!"ENTER {nid} {name} {stack.length} {s.sp.toNat} {(s.regs.read 30).toNat} | r {regs} | s {st} | b {bs} | os {osInfo s}"
    if let some m := envOkMsg s then IO.println s!"ENVFAIL {nid} {name} entry {m}"
    if name == "exit" then IO.println s!"EXIT x0={(s.regs.read 0).toNat} sp={s.sp.toNat} {exitView s}"
    stack := { env0 := envSnap s, id := nid, name, sp := s.sp.toNat, ret := (s.regs.read 30).toNat, minSp := s.sp.toNat,
               maxSp := s.sp.toNat,
               bufs, wr0 := wlog.size,
               regs := (List.range 11).map fun j => s.regs.read (BitVec.ofNat 5 (19 + j)),
               vlo := (List.range 8).map fun j => vlo s (8 + j) } :: stack
    nid := nid + 1
  | none => pure ()
  match r.step with
  | .error e => IO.println s!"ERROR {e}"
  | .ok none => IO.println s!"END stuck {n}"
  | .ok (some (r', w)) =>
    let wlog := if stack.isEmpty then (if wlog.isEmpty then wlog else #[]) else wlog ++ w
    go c r' (fuel - 1) (n + 1) spec stack wlog nid sawMain

end CtPilot.CallProbe

open CtPilot CtPilot.CallProbe in
def main (args : List String) : IO UInt32 := do
  match args with
  | elf :: inF :: hw :: fuelS :: specF :: argv =>
    let elfBytes := bytesOf (← IO.FS.readBinFile elf)
    let hwcap : BitVec 64 := BitVec.ofNat 64 (String.toNat! hw)
    let mut spec : Std.HashMap Nat (String × List String) := {}
    for line in (← IO.FS.lines specF) do
      match (line.splitOn " ").filter (· ≠ "") with
      | a :: nm :: items =>
        let v := ((a.toList.drop 2)).foldl (fun acc c =>
            acc * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0
        spec := spec.insert v (nm, items)
      | _ => pure ()
    match ElfImage.parse elfBytes with
    | .error e => IO.eprintln s!"parse: {e}"; return 2
    | .ok img =>
      let stdin := bytesOf (← IO.FS.readBinFile inF)
      let phys := (← IO.getEnv "HP_PHYS").bind String.toNat? |>.getD (2 ^ 30)
      let inputs : ProcessInputs :=
        { argv := argv.map bytesOfString, stdin := stdin, init := { auxv := { hwcap := hwcap }, physMemAvail := phys } }
      match mkRun img inputs with
      | .error e => IO.eprintln e; return 2
      | .ok r =>
        go { args := inputs.argv, phys0 := r.s.physMemAvail, stdin0 := stdin.length } r fuelS.toNat! 0 spec [] #[] 0
        return 0
  | _ => IO.eprintln "usage: callprobe ELF STDIN HWCAP FUEL SPEC ARGV..."; return 2
