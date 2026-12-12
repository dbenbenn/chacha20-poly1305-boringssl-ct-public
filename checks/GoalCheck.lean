import Definitions.Def_ChachaPolyCt_Goal
/-! Executes the goal's precondition on the scripts of `$CASES_DIR/budget_scripts.txt` with the input the
non-vacuity clause would use (`argv = "script" :: args`, stack `STACK_SIZE_MAX`, physical memory = budget +
reserve): the loader accepts it (`ElfImage.loadState`), `HeapVaFits` holds (its definition unfolded), the stack bound holds, the input is valid (`ProcessInputs.Valid`) and the script meets `ScriptFits`'s
argument limits (with `scriptArgBytes` equal to upstream's `argBytes`). Prints one line
per script: `ok load va stack valid fits budgetPhys budgetCount budgetBytes budgetR peakCtx`. -/
open ChachaPolyCt Arm64 Arm64.Process

def main : IO Unit := do
  let dir := (← IO.getEnv "CASES_DIR").getD "."
  let lines ← IO.FS.lines (dir ++ "/budget_scripts.txt")
  let img ← match ElfImage.parse scriptElf with
    | .ok img => pure img
    | .error e => throw (IO.userError e)
  let mut out : Array String := #[]
  for l in lines do
    let args := (l.splitOn " ").filter (· ≠ "") |>.map asciiBytes
    let argv := asciiBytes "script" :: args
    let bp := budgetPhys args
    let i : ProcessInputs := { argv, init := { stackSize := STACK_SIZE_MAX, physMemAvail := bp + heapInitReserve + vaReserveBytes (budgetCount args) } }
    let load := match img.loadState i with | .ok _ => true | .error _ => false
    let n := budgetCount args + vaReserveCount
    let va := decide (2 ^ 16 + startBytes STACK_SIZE_MAX + (budgetBytes args + vaReserveBytes (budgetCount args)) +
      (startIntervals + n + 1) * maxMapBytes (budgetR args) n ≤ 2 ^ 48)
    let st := decide (stackImageBound argv [] [] + driverStackNeed ≤ STACK_SIZE_MAX)
    let valid := decide i.Valid
    let fits := decide ((∀ a ∈ args, a.length + 1 ≤ MAX_ARG_STRLEN) ∧ scriptArgBytes args ≤ argLimit STACK_SIZE_MAX ∧
      scriptArgBytes args = argBytes i)
    out := out.push s!"{load && va && st && valid && fits} {load} {va} {st} {valid} {fits} {bp} {budgetCount args} {budgetBytes args} {budgetR args} {peakCtx args}"
  IO.FS.writeFile (dir ++ "/goal_pre.txt") ("\n".intercalate out.toList ++ "\n")

#eval main
