/-
heapprobe (untrusted): run one input of the driver ELF and report what the mission's heap family
(Def_ChachaPolyCt_Heap) states, for `checks/heap/check_heapfamily.py`:
- `INIT ...`: at the first entry to `main`, each conjunct of `HeapInit` evaluated, and the loader's
  mapped regions (for `MappedWithin`).
- `CALL kind x0 x1 sp phys` at the entry of every outermost `malloc`/`calloc`/`realloc`/`free`,
  `RET x0 need phys brk` at its return (`need` = entry sp minus the lowest sp inside the call).
- `SVC nr x0 x1 x2 x3 -> r` for every `mmap`/`mremap`/`munmap`/`brk`/`mprotect` inside such a call,
  and `OSVC ...` for one outside any allocator call.
- `END status steps`.

Usage: heapprobe ELF STDIN HWCAP FUEL ARGV...
-/
import CtPilot.Runner

open Arm64 Arm64.Process

namespace CtPilot.HeapProbe

structure Run where
  s : State
  base : Mem LinuxVmMeta
  bp : Std.HashSet Nat
  pages : Pages

/-- One step of the overlay runner (the body of `loop`, without the trace or the checks). -/
def Run.step (r : Run) : Except String (Option Run) := do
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
      let pages := effs.foldl (fun pg e => match e with
        | .memWrite a b => refreshBytes s'.mem pg a.toNat b
        | _ => pg) r.pages
      let pages := extra.foldl (copyPage s'.mem) pages
      let m := overlay r.base (some r.bp) pages
      return some { r with s := flattenRegs { s' with mem := m }, pages }

def mkRun (img : ElfImage) (inputs : ProcessInputs) : Except String Run := do
  let s0 ← img.loadState inputs
  let m ← fastInitMem img inputs
  let (_, st) ← buildInitialStack img inputs
  let rs := (img.segments ++ [st]).map fun r => (r.start.toNat, r.bytes.length)
  let stackBase := inputs.init.stackTop.toNat - inputs.init.stackSize
  let bp := (rs ++ [(stackBase, inputs.init.stackSize)]).foldl
    (fun h (a, l) => (pagesOf a l #[]).foldl (·.insert ·) h) ({} : Std.HashSet Nat)
  return { s := { s0 with mem := m }, base := m, bp, pages := {} }


def mainAddr : Nat := 0x1001704
def allocKinds : List (Nat × String) :=
  [(0x100b31c, "malloc"), (0x100b238, "calloc"), (0x100cd20, "realloc"), (0x100b318, "free")]
def errKinds : List (Nat × String) :=
  [(0x1004f38, "put"), (0x1004d34, "get"), (0x1004dd4, "clear")]
def osslKinds : List (Nat × String) :=
  [(0x1006120, "malloc"), (0x1006198, "free")]
def osslHooks : Nat := 0x100fe30
/-- public AEAD API entry points, with the argument register holding the result cell (99: none) -/
def ctxKinds : List (Nat × String × Nat) :=
  [(0x1005174, "new", 99), (0x1005248, "init", 99), (0x1005370, "initd", 99), (0x1005340, "cleanup", 99),
   (0x1005304, "free", 99), (0x1005168, "zero", 99), (0x1005408, "seal", 2), (0x100578c, "open", 2),
   (0x1005688, "scatter", 3), (0x1005d54, "gather", 99), (0x10054d8, "sealv", 4), (0x1005a84, "openv", 3),
   (0x10058dc, "openvd", 99), (0x1005f88, "aead", 99), (0x1005f90, "getiv", 99), (0x1005fd0, "taglen", 1),
   (0x1003a7c, "aeadc", 99), (0x1003a88, "aeadx", 99), (0x1005148, "qkey", 99), (0x1005150, "qnonce", 99),
   (0x1005158, "qover", 99), (0x1005160, "qtag", 99)]
def mallocCtx : Nat := 0x1011218
def mallocLock : Nat := 0x1011000
def mallocReplaced : Nat := 0x1011004
def libcA : Nat := 0x1010f78

def rd (m : Memory) (a : Nat) : Nat := (m.read8 (BitVec.ofNat 64 a)).toNat
def rdLe (m : Memory) (a n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => rd m (a + i) + 256 * acc) 0
def isRw (m : Memory) (a : Nat) : Bool := m.perm (BitVec.ofNat 64 a) == some Perm.rw
def isR (m : Memory) (a : Nat) : Bool :=
  match m.perm (BitVec.ofNat 64 a) with
  | some p => p.r
  | none => false

def initReport (s : State) : String := Id.run do
  let m := s.mem
  let statics := (List.range 0x3a0).map (mallocCtx + ·) ++ (List.range 4).map (mallocLock + ·) ++
    (List.range 4).map (mallocReplaced + ·)
  let staticOk := statics.all fun a => isRw m a && rd m a == 0
  let libcRw := (List.range 0x68).all fun i => isRw m (libcA + i)
  let needLocks := rd m (libcA + 3)
  let pageSize := rdLe m (libcA + 48) 8
  let auxv := rdLe m (libcA + 8) 8
  -- walk auxv
  let mut k := 0
  let mut rnd : Option Nat := none
  let mut ok := true
  while k < 64 do
    let tag := rdLe m (auxv + 16 * k) 8
    let v := rdLe m (auxv + 16 * k + 8) 8
    if !(List.range 16).all (fun j => isR m (auxv + 16 * k + j)) then ok := false
    if tag == 0 then break
    if tag == 25 then rnd := some v
    k := k + 1
  let rndOk := match rnd with
    | some r => (List.range 16).all fun j => isR m (r + j)
    | none => false
  let errno := s.tpidrEl0.toNat - 0xa4
  let errnoOk := (List.range 4).all fun j => isRw m (errno + j)
  let brkOk := s.os.brk == s.os.brkStart
  let tp := s.tpidrEl0.toNat
  let errStatics := (List.range 0x60).map (0x1011020 + ·) ++ (List.range 0x840).map (0x10115e0 + ·)
  let errZero := errStatics.all fun a => isRw m a && rd m a == 0
  let tsd := rdLe m (tp - 200 + 112) 8
  let tsdUsed := rd m (tp - 200 + 50)
  let errTlsRw := (List.range 8).all (fun j => isRw m (tp - 200 + 112 + j)) && isRw m (tp - 200 + 50)
  s!"ERRINIT errZero {errZero} tsd {tsd} tsdUsed {tsdUsed} errTlsRw {errTlsRw} tp {tp}\n" ++
  s!"INIT status {repr s.status} static {staticOk} libcRw {libcRw} needLocks {needLocks} " ++
    s!"pageSize {pageSize} auxv {auxv} auxvPairs {k} auxvReadable {ok} random {rnd} randomReadable {rndOk} " ++
    s!"errno {errno} errnoRw {errnoOk} brk {s.os.brk.toNat} brkStart {s.os.brkStart.toNat} brkOk {brkOk} " ++
    s!"phys {s.physMemAvail}"

structure Frame where
  kind : String
  sp : Nat
  ret : Nat
  minSp : Nat
  arg : Nat := 0

partial def go (r : Run) (fuel n : Nat) (cur : Option Frame) (sawMain : Bool) (ecur : Option Frame := none) (ocur : Option Frame := none) (ccur : Option Frame := none) (lmin : Nat := 0) (wr : Std.HashSet Nat := {}) (mainSp : Nat := 0) : IO Unit := do
  if fuel == 0 then IO.println s!"END fuel {n}"; return
  let s := r.s
  if s.status != .Running then IO.println s!"END {repr s.status} {n}"; return
  let pc := s.pc.toNat
  let mut sawMain := sawMain
  if !sawMain && pc == mainAddr then
    IO.println (initReport s)
    sawMain := true
  let mut cur := cur
  -- call boundaries
  match cur with
  | none =>
    match allocKinds.find? (·.1 == pc) with
    | some (_, kind) =>
      IO.println s!"CALL {kind} {(s.regs.read 0).toNat} {(s.regs.read 1).toNat} {s.sp.toNat} {s.physMemAvail}"
      cur := some { kind, sp := s.sp.toNat, ret := (s.regs.read 30).toNat, minSp := s.sp.toNat }
    | none => pure ()
  | some f =>
    if pc == f.ret && s.sp.toNat == f.sp then
      IO.println s!"RET {f.kind} {(s.regs.read 0).toNat} {f.sp - f.minSp} {s.physMemAvail} {s.os.brk.toNat}"
      cur := none
    else
      cur := some { f with minSp := min f.minSp s.sp.toNat }
  let mut ecur := ecur
  match ecur with
  | none =>
    match errKinds.find? (·.1 == pc) with
    | some (_, kind) =>
      IO.println s!"ECALL {kind} {(s.regs.read 0).toNat % 2^32} {(s.regs.read 2).toNat % 2^32} {s.sp.toNat}"
      ecur := some { kind, sp := s.sp.toNat, ret := (s.regs.read 30).toNat, minSp := s.sp.toNat }
    | none => pure ()
  | some f =>
    if pc == f.ret && s.sp.toNat == f.sp then
      IO.println s!"ERET {f.kind} {(s.regs.read 0).toNat % 2^32} {f.sp - f.minSp}"
      ecur := none
    else
      ecur := some { f with minSp := min f.minSp s.sp.toNat }
  let mut ccur := ccur
  match ccur with
  | none =>
    match ctxKinds.find? (·.1 == pc) with
    | some (_, kind, cr) =>
      let regs := " ".intercalate ((List.range 8).map fun i => toString (s.regs.read (BitVec.ofNat 5 i)).toNat)
      let st := " ".intercalate ((List.range 5).map fun j => toString (rdLe s.mem (s.sp.toNat + 8 * j) 8))
      IO.println s!"CCALL {kind} {regs} {st} {s.sp.toNat}"
      let cell := if cr == 99 then 0 else (s.regs.read (BitVec.ofNat 5 cr)).toNat
      ccur := some { kind, sp := s.sp.toNat, ret := (s.regs.read 30).toNat, minSp := s.sp.toNat, arg := cell }
    | none => pure ()
  | some f =>
    if pc == f.ret && s.sp.toNat == f.sp then
      let x0 := (s.regs.read 0).toNat
      let cv := if f.arg == 0 then 0 else rdLe s.mem f.arg 8
      let pre := if f.kind == "new" && x0 ≥ 8 then rdLe s.mem (x0 - 8) 8 else 0
      IO.println s!"CRET {f.kind} {x0} {f.sp - f.minSp} {cv} {pre}"
      ccur := none
    else
      ccur := some { f with minSp := min f.minSp s.sp.toNat }
  let mut ocur := ocur
  match ocur with
  | none =>
    match osslKinds.find? (·.1 == pc) with
    | some (_, kind) =>
      let x0 := (s.regs.read 0).toNat
      let hooks := rdLe s.mem osslHooks 16
      let pre := if kind == "free" && x0 ≥ 8 then rdLe s.mem (x0 - 8) 8 else 0
      IO.println s!"OCALL {kind} {x0} {pre} {hooks} {s.sp.toNat}"
      ocur := some { kind, sp := s.sp.toNat, ret := (s.regs.read 30).toNat, minSp := s.sp.toNat, arg := pre }
    | none => pure ()
  | some f =>
    if pc == f.ret && s.sp.toNat == f.sp then
      let x0 := (s.regs.read 0).toNat
      let pre := if f.kind == "malloc" && x0 ≥ 8 then rdLe s.mem (x0 - 8) 8 else 0
      IO.println s!"ORET {f.kind} {x0} {pre} {f.sp - f.minSp}"
      ocur := none
    else
      if f.kind == "free" && pc == 0x100b318 then
        let q := (s.regs.read 0).toNat
        let zero := (List.range (f.arg + 8)).all fun j => rd s.mem (q + j) == 0
        IO.println s!"OWIPE {q} {f.arg} {zero}"
      ocur := some { f with minSp := min f.minSp s.sp.toNat }
  -- main's loop head and epilogue (M17): registers, main's frame, the driver's globals and table
  let lmin := if lmin == 0 then s.sp.toNat else min lmin s.sp.toNat
  if pc == 0x1001758 || pc == 0x100294c then
    let m := s.mem
    let fd0 := match s.os.fs.fds 0#64 with
      | some e => s!"{e.offset}/{repr e.kind}/{e.accMode.canRead}"
      | none => "none"
    let fd1 := match s.os.fs.fds 1#64 with
      | some e => s!"{repr e.kind}/{e.accMode.canWrite}"
      | none => "none"
    let regs := " ".intercalate ((List.range 31).map fun i => toString (s.regs.read (BitVec.ofNat 5 i)).toNat)
    let fr := " ".intercalate ((List.range 32).map fun j => toString (rdLe m (s.sp.toNat + 8 * j) 8))
    let tab := rdLe m 0x1011008 8
    let ns := rdLe m 0x1011010 8
    let cp := rdLe m 0x1011018 8
    let ents := " ".intercalate ((List.range (min ns 64)).map fun j =>
      let q := rdLe m (tab + 16 * j) 8
      s!"{q}/{rd m (tab + 16 * j + 8)}/{rd m (tab + 16 * j + 9)}/{rdLe m (tab + 16 * j + 10) 6}/{if q ≥ 8 then rdLe m (q - 8) 8 else 0}")
    let wl := wr.toArray.qsort (· < ·)
    let wrs := Id.run do
      let mut out : Array (Nat × Nat) := #[]
      for x in wl do
        match out.back? with
        | some (lo, hi) => if x == hi then out := out.pop.push (lo, hi + 1) else out := out.push (x, x + 1)
        | none => out := out.push (x, x + 1)
      return ",".intercalate (out.toList.map fun (lo, hi) => s!"{lo}-{hi}")
    IO.println s!"LOOP {pc} sp {s.sp.toNat} tp {s.tpidrEl0.toNat} minsp {lmin} fd0 {fd0} fd1 {fd1} status {repr s.status} stdin {s.os.fs.stdin.length} trace {s.os.trace.length} flags {repr s.pstate} | regs {regs} | frame {fr} | tab {tab} {ns} {cp} | {ents} | wr {wrs}"
  let svcLine : Option String :=
    if atSvc s then
      let nr := (s.regs.read 8).toNat
      if nr == 222 || nr == 216 || nr == 215 || nr == 214 || nr == 226 then
        some s!"{nr} {(s.regs.read 0).toNat} {(s.regs.read 1).toNat} {(s.regs.read 2).toNat} {(s.regs.read 3).toNat}"
      else none
    else none
  match r.step with
  | .error e => IO.println s!"ERROR {e}"
  | .ok none => IO.println s!"END stuck {n}"
  | .ok (some r') =>
    match svcLine with
    | some l =>
      let tag := if cur.isSome then "SVC" else "OSVC"
      IO.println s!"{tag} {l} -> {(r'.s.regs.read 0).toNat} phys {r'.s.physMemAvail}"
    | none => pure ()
    let atLoop := pc == 0x1001758 || pc == 0x100294c
    let mainSp := if atLoop then s.sp.toNat else mainSp
    -- static-segment and above-locals stack writes of this step (from the loop head on)
    let wr := if atLoop then ({} : Std.HashSet Nat) else wr
    let wr := if mainSp == 0 then wr else
      (stepEffects Program.pureMem s r'.s).foldl (fun h e => match e with
        | .memWrite a nb =>
          (List.range nb).foldl (fun h j =>
            let x := a.toNat + j
            if (0x1000000 ≤ x && x < 0x1100000) || (mainSp + 0xa0 ≤ x && x < mainSp + 0x100000) then h.insert x else h) h
        | _ => h) wr
    go r' (fuel - 1) (n + 1) cur sawMain ecur ocur ccur
      (if atLoop then r'.s.sp.toNat else lmin) wr mainSp

end CtPilot.HeapProbe

open CtPilot CtPilot.HeapProbe in
def main (args : List String) : IO UInt32 := do
  match args with
  | elf :: inF :: hw :: fuelS :: argv =>
    let elfBytes := bytesOf (← IO.FS.readBinFile elf)
    let hwcap : BitVec 64 := BitVec.ofNat 64 (String.toNat! hw)
    match ElfImage.parse elfBytes with
    | .error e => IO.eprintln s!"parse: {e}"; return 2
    | .ok img =>
      let stdin := bytesOf (← IO.FS.readBinFile inF)
      let phys := (← IO.getEnv "HP_PHYS").bind String.toNat? |>.getD (2 ^ 30)
      let inputs : ProcessInputs :=
        { argv := argv.map bytesOfString, stdin := stdin, init := { auxv := { hwcap := hwcap }, physMemAvail := phys } }
      match buildInitialStack img inputs with
      | .error e => IO.eprintln e; return 2
      | .ok (_, st) =>
        let rs := (img.segments ++ [st]).map fun r => (r.start.toNat, r.bytes.length)
        let stackBase := inputs.init.stackTop.toNat - inputs.init.stackSize
        IO.println s!"REGIONS {rs ++ [(stackBase, inputs.init.stackSize)]}"
      match mkRun img inputs with
      | .error e => IO.eprintln e; return 2
      | .ok r =>
        IO.println s!"START phys {r.s.physMemAvail}"
        go r fuelS.toNat! 0 none false
        return 0
  | _ => IO.eprintln "usage: heapprobe ELF STDIN HWCAP FUEL ARGV..."; return 2
