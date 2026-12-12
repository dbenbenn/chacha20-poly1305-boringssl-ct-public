/-
Pilot runner library (untrusted), shared by ctrun and lowdiff: load a static AArch64 ELF with upstream's trusted loader
(`ElfImage.parse`, `ElfImage.loadState`), step it with upstream's executable test-harness step
(`stepState` + `execSyscallDefault`, copied in `CtPilot.SyscallExec` / below), record the trusted
`stepEffects Program.pureMem s s'` of every step, and print the run's outcome plus its constant-time
projection `ctTrace?` (one effect per line) to a file, so two runs can be compared with `cmp`.

Usage: ctrun ELF STDIN_FILE OUT_TRACE HWCAP_HEX FUEL ARGV...
-/
import Arm64
import Arm64.Trusted.Process
import CtPilot.SyscallExec
import Std.Data.HashMap

open Arm64 Arm64.Process

namespace CtPilot

/-- Upstream `Arm64/Testing/Harness/TestCase.lean` `stepState`, unchanged. -/
def stepState (s : State) (svcExec : State → State := execSyscallDefault) : Option State :=
  match s.status with
  | .Running =>
    match Program.linux.fetchMem s.mem s.pc with
    | some (.system false 0#16) => some (evalSvcExec svcExec s)
    | some inst => some (execInstPure inst s)
    | none      => some { s with status := .Halted }
  | _ => none

/-- Is the instruction at `s.pc` a supervisor call (`SVC #0`)? -/
def atSvc (s : State) : Bool :=
  match Program.linux.fetchMem s.mem s.pc with
  | some (.system false 0#16) => true
  | _ => false

abbrev Cell := Option (Option (Perm × LinuxVmMeta) × BitVec 8)
abbrev Pages := Std.HashMap Nat (Array Cell)

/-- Page overlay over `base`: a copied page if present, else `base` on the pages `basePages` (outside
    which `base` has no cells: the initial image's regions and stack range), else unmapped;
    `none`: no such set (after a fallback to exact layering). -/
def overlay (base : Mem LinuxVmMeta) (basePages : Option (Std.HashSet Nat)) (pages : Pages) : Mem LinuxVmMeta :=
  ⟨fun a => let n := a.toNat
    match pages.get? (n / 4096) with
    | some arr => arr[n % 4096]!
    | none => match basePages with
      | some bp => if bp.contains (n / 4096) then base.cells a else none
      | none => base.cells a⟩

/-- Re-copy the pages `ps` from the current memory `m`. Runner-only (performance): the result equals
    `m` extensionally PROVIDED every page where `m` differs from `overlay base pages` is in `ps`. -/
def recopy (m : Mem LinuxVmMeta) (pages : Pages) (ps : Array Nat) : Pages :=
  ps.foldl (fun pg p => if p ≥ 2 ^ 52 then pg else
    pg.insert p (Array.ofFn (n := 4096) fun i => m.cells (BitVec.ofNat 64 (p * 4096 + i.val)))) pages

/-- Pages of `[addr, addr + len)` (nothing if the range is implausibly large). -/
def pagesOf (addr len : Nat) (acc : Array Nat) : Array Nat :=
  if len = 0 || len > 2 ^ 30 then acc else
  (List.range ((addr + len - 1) / 4096 - addr / 4096 + 1)).foldl (fun a i => a.push (addr / 4096 + i)) acc

/-- Pages a syscall may remap (from its arguments in `s` and its result in `s'`), or `none` for a
    syscall outside the known list, after which the runner falls back to exact layering. -/
def svcPages (s s' : State) : Option (Array Nat) :=
  let r0 := (s.regs.read 0).toNat; let r1 := (s.regs.read 1).toNat; let r2 := (s.regs.read 2).toNat
  let ret := (s'.regs.read 0).toNat
  match (s.regs.read 8).toNat with
  | 214 => -- brk: between the old and new break
    let o := s.brk.toNat; let n := s'.brk.toNat
    some (pagesOf (min o n) (max o n - min o n + 4096) #[])
  | 222 => some (pagesOf ret r1 #[])                                  -- mmap
  | 215 | 226 | 233 => some (pagesOf r0 r1 #[])                     -- munmap, mprotect, madvise
  | 216 => some (pagesOf ret r2 (pagesOf r0 r1 #[]))             -- mremap
  | 63 | 64 | 66 | 93 | 94 | 96 | 98 | 113 | 134 | 135 | 172 | 178 | 29 | 25 | 56 | 57 | 62 | 67
  | 79 | 80 | 73 | 129 | 130 | 131 | 278 | 123 => some #[]                 -- data only (.memWrite)
  | _ => none

/-- Copy one page from `m` into the table. -/
def copyPage (m : Mem LinuxVmMeta) (pages : Pages) (p : Nat) : Pages :=
  if p ≥ 2 ^ 52 then pages else
  pages.insert p (Array.ofFn (n := 4096) fun i => m.cells (BitVec.ofNat 64 (p * 4096 + i.val)))

/-- Refresh the bytes `[a, a + len)` from `m` (copying a page first if the table lacks it). -/
def refreshBytes (m : Mem LinuxVmMeta) (pages : Pages) (a len : Nat) : Pages :=
  (List.range len).foldl (fun pg i =>
    let x := (a + i) % 2 ^ 64; let p := x / 4096
    if p ≥ 2 ^ 52 then pg else
    let pg := if pg.contains p then pg else copyPage m pg p
    match pg.get? p with
    | some arr => (pg.erase p).insert p (arr.set! (x % 4096) (m.cells (BitVec.ofNat 64 x)))
    | none => pg) pages

/-- Flat equivalent of `Mem.writeBytes m base bytes` for `bytes.size < 2^64`: one Array lookup per
    read instead of a chain of `bytes.size` `write8` closures. Runner-only (performance). -/
def writeBytesFlat (m : Mem LinuxVmMeta) (base : BitVec 64) (bytes : Array (BitVec 8)) : Mem LinuxVmMeta :=
  ⟨fun a =>
    let i := (a - base).toNat
    if h : i < bytes.size then
      let pv' := match m.cells a with
        | some (some (p, v), _) => some (p, VmMeta.onWrite v)
        | _ => none
      some (pv', bytes[i])
    else m.cells a⟩

/-- After a successful `read` (x8 = 63) from `s` to `s'`, `s'` with its memory rebuilt flat from the
    same chunk `execReadCommon` copies (`(fdBytes desc).drop pos |>.take count'`); `none` when the
    step is not such a read. -/
def flattenRead (s s' : State) : Option State :=
  if (s.regs.read 8).toNat != 63 || s'.status != .Running then none else
  let rawFd := s.readReg32 Reg.x0
  if rawFd.slt 0#32 then none else
  match s.fs.fds (rawFd.zeroExtend 64) with
  | none => none
  | some desc =>
    let n := (s'.regs.read 0).toNat
    if n = 0 || n ≥ 2 ^ 63 then none else
    let chunk := ((s.fs.fdBytes desc).drop desc.offset).take n
    if chunk.length != n then none else
    some { s' with mem := writeBytesFlat s.mem (s.readReg64 Reg.x1) chunk.toArray }

/-- `s` with both register files rebuilt as one Array lookup (extensionally equal). `RegFile.write`
    stacks a closure per write, so without this a register read costs O(steps so far). Runner-only. -/
def flattenRegs (s : State) : State :=
  let g := Array.ofFn (n := 32) fun i => s.regs.regs (BitVec.ofNat 5 i.val)
  let v := Array.ofFn (n := 32) fun i => s.vregs.regs (BitVec.ofNat 5 i.val)
  { s with regs := { regs := fun i => g[i.toNat]! }, vregs := { regs := fun i => v[i.toNat]! } }

/-- `execSyscallDefault` with non-fixed `mmap` placed from candidate `cand` (`execMmapWith cand`,
    a trusted `execMmapRel` transition for every `cand`: `execMmapWith_rel`). -/
def execSyscallCand (cand : BitVec 64) (s : State) : State :=
  dispatchSyscallDefault (standardDefaultTable.map fun (nr, f) =>
    if nr == SYS_MMAP then (nr, execMmapWith cand) else (nr, f)) s

partial def loop (s : State) (fuel : Nat) (acc : Array Effect) (n : Nat)
    (base : Mem LinuxVmMeta) (bp : Option (Std.HashSet Nat)) (pages : Pages) (check : Bool)
    (svcF : State → State := execSyscallDefault) :
    IO (State × Array Effect × Nat) := do
  if fuel = 0 then return (s, acc, n)
  let svc := atSvc s
  match stepState s svcF with
  | none => return (s, acc, n)
  | some s' =>
    let s' ← match (if svc then flattenRead s s' else none) with
      | none => pure s'
      | some f => do
        let n := (s'.regs.read 0).toNat; let b := (s.readReg64 Reg.x1).toNat
        if check && n ≤ 512 then
          for i in List.range (n + 2) do
            let av := BitVec.ofNat 64 (b + i - 1)
            if f.mem.cells av != s'.mem.cells av then
              throw (IO.userError s!"flat read mismatch at {av.toHex} step {n}")
        pure f
    let effs := stepEffects Program.pureMem s s'
    let acc := effs.foldl (·.push ·) acc
    match (if svc then svcPages s s' else some #[]) with
    | none => -- unknown syscall: restart the overlay on the exact memory
      loop (flattenRegs s') (fuel - 1) acc (n + 1) s'.mem none {} check svcF
    | some extra =>
      -- bytes this step wrote, then whole pages a syscall may have remapped
      let pages := effs.foldl (fun pg e => match e with
        | .memWrite a b => refreshBytes s'.mem pg a.toNat b
        | _ => pg) pages
      let pages := extra.foldl (copyPage s'.mem) pages
      let m := overlay base bp pages
      if check && (svc || n % 64 = 0) then
        let probes := extra.map (· * 4096) ++ (List.range 64).toArray.map (fun i => s'.sp.toNat - 32 + i)
          ++ (List.range 64).toArray.map (fun i => s'.pc.toNat + i)
          ++ effs.toArray.filterMap (fun e => match e with | .memWrite a _ => some a.toNat | _ => none)
        for a in probes do
          let av := BitVec.ofNat 64 a
          if m.cells av != s'.mem.cells av then
            throw (IO.userError s!"overlay mismatch at {av.toHex} step {n}")
      loop (flattenRegs { s' with mem := m }) (fuel - 1) acc (n + 1) base bp pages check svcF

/-- Array-backed copy of `Snapshot.loadCellAt` (same `findSome?` over the same regions, same
    cell for every address; `List` indexing replaced by `Array` indexing). -/
def fastLoadCellAt (regions : List (BitVec 64 × Perm × Array (BitVec 8) × Nat)) (a : BitVec 64) :
    Option (Option (Perm × LinuxVmMeta) × BitVec 8) :=
  regions.findSome? fun (start, perm, bytes, nonAnonLen) =>
    let i := (a - start).toNat
    if h : i < bytes.size then
      let vm : LinuxVmMeta := { lazyFree := false, anon := if i < nonAnonLen then false else true }
      some (some (perm, vm), bytes[i])
    else none

/-- `ElfImage.loadState`'s initial memory, rebuilt with `fastLoadCellAt`. -/
def fastInitMem (img : ElfImage) (inputs : ProcessInputs) : Except String Memory := do
  let (_, stackRegion) ← buildInitialStack img inputs
  let stackBase := BitVec.ofNat 64 (inputs.init.stackTop.toNat - inputs.init.stackSize)
  let regions := (img.segments ++ [stackRegion]).map fun r => (r.start, r.perm, r.bytes.toArray, r.nonAnonLen)
  let baseMem : Memory := ⟨fastLoadCellAt regions⟩
  pure (baseMem.mapZero stackBase inputs.init.stackSize)

/-- Slow-step probe: run `fuel` steps in IO and print each step that takes over 200 ms. -/
partial def probeIO (s : State) (fuel n : Nat) : IO Unit := do
  if fuel = 0 then return
  let t0 ← IO.monoMsNow
  let r ← pure (stepState s)
  match r with
  | none => return
  | some s' =>
    let effs ← pure (stepEffects Program.pureMem s s')
    let t1 ← IO.monoMsNow
    if t1 - t0 > 200 then
      IO.println s!"slow step {n} pc {s.pc.toHex} {t1 - t0} ms x8={(s.regs.read 8).toHex} x0={(s.regs.read 0).toHex} x1={(s.regs.read 1).toHex} x2={(s.regs.read 2).toHex} effs {effs.length} inst {repr (Program.linux.fetchMem s.mem s.pc)}"
    probeIO s' (fuel - 1) (n + 1)

def bytesOf (ba : ByteArray) : List (BitVec 8) := ba.toList.map fun b => BitVec.ofNat 8 b.toNat

def hexOf (bs : List (BitVec 8)) : String :=
  String.join (bs.map fun b =>
    let s := (Nat.toDigits 16 b.toNat).asString
    if s.length < 2 then "0" ++ s else s)

end CtPilot

