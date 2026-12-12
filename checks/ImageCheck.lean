import Definitions.Def_ChachaPolyCt_Goal
/-! Executes `ImageLoaded` (bundle `ChachaPolyCt_Calls`, finding 6) on the loaded start state of the driver for
one script (the non-vacuity input of `checks/GoalCheck.lean`): every byte of every frozen segment has the
segment's permission, is meta-readable and holds the segment's byte; every GOT byte is read-write,
meta-readable and holds its file byte. Prints the counts checked and `ok` or the first failure. Frozen bytes
cannot change during a run, and `checks/driver/check_drv.py` shows that no run writes the GOT. -/
open ChachaPolyCt Arm64 Arm64.Process

def main : IO Unit := do
  let img ← match ElfImage.parse scriptElf with
    | .ok img => pure img
    | .error e => throw (IO.userError e)
  let args := ["new:c:32:0", "seal:0:12:5:40:56"].map asciiBytes
  let argv := asciiBytes "script" :: args
  let i : ProcessInputs := { argv, init := { stackSize := STACK_SIZE_MAX, physMemAvail := budgetPhys args + heapInitReserve } }
  let s ← match img.loadState i with
    | .ok s => pure s
    | .error e => throw (IO.userError e)
  let mut nFrozen := 0
  let mut nSegs := 0
  for r in img.segments do
    if r.perm.frozen then
      nSegs := nSegs + 1
      for j in [0:r.bytes.length] do
        let a := r.start + BitVec.ofNat 64 j
        unless s.mem.perm a == some r.perm && s.mem.metaReadable a && s.mem.read8 a == r.bytes.getD j 0#8 do
          throw (IO.userError s!"frozen byte fails at {a.toHex}")
        nFrozen := nFrozen + 1
  for j in [0:gotLen] do
    let a := gotAddr + BitVec.ofNat 64 j
    unless s.mem.perm a == some Perm.rw && s.mem.metaReadable a && s.mem.read8 a == scriptElf.getD (gotOff + j) 0#8 do
      throw (IO.userError s!"GOT byte fails at {a.toHex}")
  IO.println s!"ok: {nSegs} frozen segments, {nFrozen} bytes; GOT {gotLen} bytes"

#eval main
