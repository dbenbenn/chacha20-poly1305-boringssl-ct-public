/-
lowdiff (untrusted): run two inputs of one ELF in lockstep (they should share the public view) and,
at the entry and the return of every watched function, print where the two states differ, in the
sense of the mission's `LowEq` (Def_ChachaPolyCt_Calls): general registers, SIMD/FP registers, the
flags, memory bytes (as ranges), memory permissions or VM metadata (never expected), and the OS
fields `LowEq` compares. Stops with DIVERGE if the two runs' pcs or statuses part.

Usage: lowdiff ELF STDIN1 STDIN2 HWCAP FUEL WATCH ARGV...
WATCH: a file of lines `HEXADDR NAME` (function entries).
Output lines: `ENTER name depth step sp x30 | diffs` and `RET name depth step sp | diffs`, where diffs
are `r:[..] v:[..] f mem:[lo-hi,...] perm:[..] os:[..]`.
-/
import CtPilot.Runner

open Arm64 Arm64.Process

namespace CtPilot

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

def hex (n : Nat) : String := "0x" ++ (Nat.toDigits 16 n).asString

/-- Ranges `[lo, hi)` of a sorted address list. -/
def ranges (xs : Array Nat) : List (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  for x in xs do
    match out.back? with
    | some (lo, hi) => if x == hi then out := out.pop.push (lo, hi + 1) else out := out.push (x, x + 1)
    | none => out := out.push (x, x + 1)
  return out.toList

def diffs (a b : Run) : String := Id.run do
  let s₁ := a.s; let s₂ := b.s
  let rs := (List.range 31).filter fun i => s₁.regs.read (BitVec.ofNat 5 i) != s₂.regs.read (BitVec.ofNat 5 i)
  let vs := (List.range 32).filter fun i => s₁.vregs.read (BitVec.ofNat 5 i) != s₂.vregs.read (BitVec.ofNat 5 i)
  let fl := s₁.pstate != s₂.pstate
  let mut pgs : Std.HashSet Nat := {}
  for (p, _) in a.pages.toList do pgs := pgs.insert p
  for (p, _) in b.pages.toList do pgs := pgs.insert p
  let pl := pgs.toArray.qsort (· < ·)
  let mut bytes : Array Nat := #[]
  let mut perms : Array Nat := #[]
  for p in pl do
    for i in List.range 4096 do
      let x := BitVec.ofNat 64 (p * 4096 + i)
      if s₁.mem.read8 x != s₂.mem.read8 x then bytes := bytes.push x.toNat
      if s₁.mem.perm x != s₂.mem.perm x || s₁.mem.vmMeta x != s₂.mem.vmMeta x then perms := perms.push x.toNat
  let os := (if s₁.brk != s₂.brk then ["brk"] else []) ++
    (if s₁.physMemAvail != s₂.physMemAvail then ["physMemAvail"] else []) ++
    (if s₁.fs.stdin.length != s₂.fs.stdin.length then ["stdinLen"] else []) ++
    ((List.range 3).filterMap fun i =>
      if s₁.fs.fds (BitVec.ofNat 64 i) != s₂.fs.fds (BitVec.ofNat 64 i) then some s!"fd{i}" else none) ++
    (if s₁.trace.length != s₂.trace.length then ["traceLen"] else []) ++
    (if s₁.tpidrEl0 != s₂.tpidrEl0 then ["tpidr"] else []) ++
    (if s₁.dit != s₂.dit then ["dit"] else []) ++
    (if s₁.fpsr != s₂.fpsr then ["fpsr"] else [])
  let rg := fun (xs : Array Nat) => ",".intercalate ((ranges xs).map fun (lo, hi) => s!"{hex lo}-{hex hi}")
  return s!"r:{rs} v:{vs}{if fl then " f" else ""} mem:[{rg bytes}] perm:[{rg perms}] os:{os}"

partial def lock (a b : Run) (fuel n : Nat) (watch : Std.HashMap Nat String)
    (stack : List (String × Nat × Nat)) : IO Unit := do
  if fuel = 0 then IO.println s!"FUEL step {n}"; return
  if a.s.pc != b.s.pc || a.s.status != b.s.status then
    IO.println s!"DIVERGE step {n} pc {a.s.pc.toHex} {b.s.pc.toHex} {repr a.s.status} {repr b.s.status}"; return
  let pc := a.s.pc.toNat
  -- returns first (a function may return to another watched entry)
  let mut stack := stack
  repeat
    match stack with
    | (nm, ret, sp) :: rest =>
      if pc == ret && a.s.sp.toNat == sp then
        IO.println s!"RET {nm} {rest.length} {n} {hex sp} x0={hex (a.s.regs.read 0).toNat} | {diffs a b}"
        stack := rest
      else break
    | [] => break
  if a.s.status == .Running then
    match watch.get? pc with
    | some nm =>
      let m := a.s.mem
      let rd8 (x : Nat) : Nat :=
        (List.range 8).foldr (fun j acc => (m.read8 (BitVec.ofNat 64 (x + j))).toNat + 256 * acc) 0
      let r (i : Nat) : Nat := (a.s.regs.read (BitVec.ofNat 5 i)).toNat
      let xs := ",".intercalate ((List.range 5).map fun i => hex (r (3 + i)))
      let st := ",".intercalate ((List.range 5).map fun j => hex (rd8 (a.s.sp.toNat + 8 * j)))
      let iov := if nm == "EVP_AEAD_CTX_sealv" || nm == "EVP_AEAD_CTX_openv" || nm == "EVP_AEAD_CTX_openv_detached" then
          ",".intercalate ((List.range (min (r 2) 4096)).map fun i =>
            let e := r 1 + 24 * i
            s!"{hex (rd8 e)}:{rd8 (e + 16)}")
        else ""
      IO.println s!"ENTER {nm} {stack.length} {n} {hex a.s.sp.toNat} {hex (a.s.regs.read 30).toNat} x0={hex (a.s.regs.read 0).toNat} x1={hex (a.s.regs.read 1).toNat} x2={hex (a.s.regs.read 2).toNat} | {diffs a b} ## xs={xs} st={st} iov={iov}"
      -- names starting with `@` are program points (loop heads), not function entries
      if !nm.startsWith "@" then
        stack := (nm, (a.s.regs.read 30).toNat, a.s.sp.toNat) :: stack
    | none => pure ()
  match a.step, b.step with
  | .ok (some a'), .ok (some b') => lock a' b' (fuel - 1) (n + 1) watch stack
  | .ok none, .ok none =>
    IO.println s!"END step {n} {repr a.s.status} | {diffs a b}"
  | .error e, _ | _, .error e => IO.println s!"ERROR {e}"
  | _, _ => IO.println s!"DIVERGE-END step {n}"

def mkRun (img : ElfImage) (inputs : ProcessInputs) : Except String Run := do
  let s0 ← img.loadState inputs
  let m ← fastInitMem img inputs
  let (_, st) ← buildInitialStack img inputs
  let rs := (img.segments ++ [st]).map fun r => (r.start.toNat, r.bytes.length)
  let stackBase := inputs.init.stackTop.toNat - inputs.init.stackSize
  let bp := (rs ++ [(stackBase, inputs.init.stackSize)]).foldl
    (fun h (a, l) => (pagesOf a l #[]).foldl (·.insert ·) h) ({} : Std.HashSet Nat)
  return { s := { s0 with mem := m }, base := m, bp, pages := {} }

end CtPilot

open CtPilot in
def main (args : List String) : IO UInt32 := do
  match args with
  | elf :: in1 :: in2 :: hw :: fuelS :: watchF :: argv =>
    let elfBytes := bytesOf (← IO.FS.readBinFile elf)
    let hwcap : BitVec 64 := BitVec.ofNat 64 (String.toNat! hw)
    let mut watch : Std.HashMap Nat String := {}
    for line in (← IO.FS.lines watchF) do
      match line.splitOn " " with
      | a :: nm :: _ =>
        let v := ((a.toList.drop 2)).foldl (fun acc c =>
            acc * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0
        watch := watch.insert v nm
      | _ => pure ()
    match ElfImage.parse elfBytes with
    | .error e => IO.eprintln s!"parse: {e}"; return 2
    | .ok img =>
      let mk := fun (f : String) => do
        let stdin := bytesOf (← IO.FS.readBinFile f)
        let inputs : ProcessInputs :=
          { argv := argv.map bytesOfString, stdin := stdin, init := { auxv := { hwcap := hwcap } } }
        match mkRun img inputs with
        | .ok r => pure r
        | .error e => throw (IO.userError e)
      let a ← mk in1
      let b ← mk in2
      IO.println s!"START | {diffs a b}"
      lock a b fuelS.toNat! 0 watch []
      return 0
  | _ => IO.eprintln "usage: lowdiff ELF STDIN1 STDIN2 HWCAP FUEL WATCH ARGV..."; return 2
