/-
leafrun (untrusted): call one function of an ELF directly from crafted states, for the precondition
edges of the mission's leaf contracts (lengths, overlaps, pointer edges) that no driver run reaches.

Usage: leafrun ELF CASES
CASES: one case per line, space-separated fields:
  NAME ENTRYHEX sp=HEX regs=V0,V1,...  (decimal or 0x hex, x0 up)  then any of
  r=ADDR:HEXBYTES   a read-write region holding these bytes
  z=ADDR:LEN        a read-write region of zero bytes
  o=ADDR:HEXBYTES   a read-only region holding these bytes
  d=ADDR:LEN        dump these bytes at the return
The ELF's segments are mapped as loaded (no stack, no argv): only what the case maps is there.
`x30` is set to 0xdead0000 (unmapped); the run ends when the pc reaches it with the entry sp.
Output per case: `RES NAME status x0 need steps | cs [..] v[..] | d HEX ... | wr lo-hi,...`.
-/
import CtPilot.Runner

open Arm64 Arm64.Process

namespace CtPilot.TpRun

def parseNum (s : String) : Nat :=
  if s.startsWith "0x" then (s.drop 2).foldl (fun acc c =>
      acc * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0
  else s.toNat!

def parseHex (s : String) : Array (BitVec 8) := Id.run do
  let cs := s.toList.toArray
  let mut out := #[]
  let hv := fun (c : Char) => if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87
  for i in List.range (cs.size / 2) do
    out := out.push (BitVec.ofNat 8 (hv cs[2*i]! * 16 + hv cs[2*i+1]!))
  return out

structure Region where
  start : Nat
  bytes : Array (BitVec 8)
  perm : Perm

def hexByte (b : Nat) : String :=
  let d := "0123456789abcdef".toList
  String.ofList [d[b / 16]!, d[b % 16]!]

def ranges (xs : Array (Nat × Nat)) : List (Nat × Nat) := Id.run do
  let ys := xs.qsort (fun a b => a.1 < b.1)
  let mut out : Array (Nat × Nat) := #[]
  for (a, n) in ys do
    if n == 0 then continue
    match out.back? with
    | some (lo, hi) => if a ≤ hi then out := out.pop.push (lo, max hi (a + n)) else out := out.push (a, a + n)
    | none => out := out.push (a, a + n)
  return out.toList

def magic : Nat := 0xdead0000

partial def run (s : State) (base : Mem LinuxVmMeta) (bp : Std.HashSet Nat) (pages : Pages)
    (fuel n sp0 minSp : Nat) (wr : Array (Nat × Nat)) : IO (State × Nat × Nat × Array (Nat × Nat)) := do
  if fuel == 0 then return (s, n, minSp, wr)
  if s.status != .Running then return (s, n, minSp, wr)
  if s.pc.toNat == magic && s.sp.toNat == sp0 then return (s, n, minSp, wr)
  match stepState s with
  | none => return (s, n, minSp, wr)
  | some s' =>
    let effs := stepEffects Program.pureMem s s'
    let mut wr := wr
    for e in effs do
      match e with
      | .memWrite a b => wr := wr.push (a.toNat, b)
      | _ => pure ()
    let pages := effs.foldl (fun pg e => match e with
      | .memWrite a b => refreshBytes s'.mem pg a.toNat b
      | _ => pg) pages
    let m := overlay base (some bp) pages
    run (flattenRegs { s' with mem := m }) base bp pages (fuel - 1) (n + 1) sp0 (min minSp s'.sp.toNat) wr

def oneCase (s0 : State) (segBase : Mem LinuxVmMeta) (segPages : Std.HashSet Nat) (line : String) : IO Unit := do
  let fs := (line.splitOn " ").filter (· ≠ "")
  match fs with
  | name :: entry :: rest =>
    let mut sp := 0
    let mut regs : List Nat := []
    let mut tp := 0
    let mut x19 := 0
    let mut rs : Array Region := #[]
    let mut dumps : Array (Nat × Nat) := #[]
    for f in rest do
      match f.splitOn "=" with
      | ["sp", v] => sp := parseNum v
      | ["tp", v] => tp := parseNum v
      | ["x19", v] => x19 := parseNum v
      | ["regs", v] => regs := (v.splitOn ",").map parseNum
      | ["r", v] => match v.splitOn ":" with
        | [a, h] => rs := rs.push ⟨parseNum a, parseHex h, Perm.rw⟩
        | _ => pure ()
      | ["o", v] => match v.splitOn ":" with
        | [a, h] => rs := rs.push ⟨parseNum a, parseHex h, ⟨true, false, false⟩⟩
        | _ => pure ()
      | ["z", v] => match v.splitOn ":" with
        | [a, l] => rs := rs.push ⟨parseNum a, Array.replicate (parseNum l) 0#8, Perm.rw⟩
        | _ => pure ()
      | ["d", v] => match v.splitOn ":" with
        | [a, l] => dumps := dumps.push (parseNum a, parseNum l)
        | _ => pure ()
      | _ => pure ()
    let regions := rs
    let base : Mem LinuxVmMeta := ⟨fun a =>
      let x := a.toNat
      match regions.find? (fun r => r.start ≤ x && x < r.start + r.bytes.size) with
      | some r => some (some (r.perm, { lazyFree := false, anon := true }), r.bytes[x - r.start]!)
      | none => segBase.cells a⟩
    let bp := regions.foldl (fun h r => (pagesOf r.start r.bytes.size #[]).foldl (·.insert ·) h) segPages
    let s1 : State := { s0 with mem := overlay base (some bp) {} }
    let mut s : State := { s1 with pc := BitVec.ofNat 64 (parseNum entry), sp := BitVec.ofNat 64 sp }
    let mut rf := s.regs
    for (v, i) in regs.zipIdx do
      rf := rf.write (BitVec.ofNat 5 i) (BitVec.ofNat 64 v)
    rf := rf.write 30#5 (BitVec.ofNat 64 magic)
    rf := rf.write 19#5 (BitVec.ofNat 64 x19)
    s := flattenRegs { s with regs := rf, tpidrEl0 := BitVec.ofNat 64 tp }
    let cs0 := (List.range 11).map fun j => s.regs.read (BitVec.ofNat 5 (19 + j))
    let v0 := (List.range 8).map fun j => (s.vregs.read (BitVec.ofNat 5 (8 + j))).extractLsb' 0 64
    let (sf, n, minSp, wr) ← run s base bp {} 50000000 0 sp sp #[]
    let ok := sf.pc.toNat == magic && sf.sp.toNat == sp && sf.status == .Running
    let st := if ok then "RET" else s!"{repr sf.status}@{sf.pc.toHex}"
    let cs := (List.range 11).filter fun j => sf.regs.read (BitVec.ofNat 5 (19 + j)) != cs0[j]!
    let cv := (List.range 8).filter fun j => (sf.vregs.read (BitVec.ofNat 5 (8 + j))).extractLsb' 0 64 != v0[j]!
    let ds := " ".intercalate (dumps.toList.map fun (a, l) =>
      String.join ((List.range l).map fun i => hexByte (sf.mem.read8 (BitVec.ofNat 64 (a + i))).toNat))
    let ws := (ranges wr).filter fun (lo, hi) => !(minSp ≤ lo && hi ≤ sp)
    let wss := ",".intercalate (ws.map fun (lo, hi) => s!"{lo}-{hi}")
    IO.println s!"RES {name} {st} {(sf.regs.read 0).toNat} {sp - minSp} {n} | cs {cs.map (· + 19)} v{cv.map (· + 8)} | d {ds} | wr {wss}"
  | _ => pure ()

end CtPilot.TpRun

open CtPilot CtPilot.TpRun in
def main (args : List String) : IO UInt32 := do
  match args with
  | [elf, casesF] =>
    let elfBytes := bytesOf (← IO.FS.readBinFile elf)
    match ElfImage.parse elfBytes with
    | .error e => IO.eprintln s!"parse: {e}"; return 2
    | .ok img =>
      let inputs : ProcessInputs := { argv := [bytesOfString "x"] }
      match img.loadState inputs with
      | .error e => IO.eprintln e; return 2
      | .ok s0 =>
        -- the ELF's segments only (no stack)
        let regions := img.segments.map fun r => (r.start, r.perm, r.bytes.toArray, r.nonAnonLen)
        let segBase : Memory := ⟨fastLoadCellAt regions⟩
        let segPages := img.segments.foldl (fun h r => (pagesOf r.start.toNat r.bytes.length #[]).foldl (·.insert ·) h)
          ({} : Std.HashSet Nat)
        for line in (← IO.FS.lines casesF) do
          if line != "" then oneCase s0 segBase segPages line
        return 0
  | _ => IO.eprintln "usage: leafrun ELF CASES"; return 2
