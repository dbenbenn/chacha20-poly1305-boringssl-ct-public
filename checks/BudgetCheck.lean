import Definitions.Def_ChachaPolyCt_Budget
/-! Prints `scriptReqs` (size:grow) for each script of `$CASES_DIR/budget_scripts.txt` (one script per line,
tokens separated by spaces) into `budget_reqs.txt`; checked against heapprobe by checks/heap/check_heapfamily.py. -/
open ChachaPolyCt

def main : IO Unit := do
  let dir := (← IO.getEnv "CASES_DIR").getD "."
  let lines ← IO.FS.lines (dir ++ "/budget_scripts.txt")
  let mut out : Array String := #[]
  for l in lines do
    let toks := (l.splitOn " ").filter (· ≠ "") |>.map asciiBytes
    out := out.push (" ".intercalate ((scriptReqs toks).map fun r => s!"{r.size}:{if r.grow then 1 else 0}"))
  IO.FS.writeFile (dir ++ "/budget_reqs.txt") ("\n".intercalate out.toList ++ "\n")

#eval main
