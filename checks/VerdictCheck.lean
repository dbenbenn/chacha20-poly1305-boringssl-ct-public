import Definitions.Def_ChachaPolyCt_Script
/-! Differential check of `ChachaPolyCt.verdicts` against ref_script.py (checks/gen_cases.py). -/
open ChachaPolyCt

def hexByte (a b : Char) : BitVec 8 :=
  let v (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  BitVec.ofNat 8 (16 * v a + v b)

def unhex : List Char → List (BitVec 8)
  | a :: b :: r => hexByte a b :: unhex r
  | _ => []

#eval show IO Unit from do
  let dir := (← IO.getEnv "CASES_DIR").getD "."
  let cases ← IO.FS.lines (dir ++ "/cases.txt")
  let mut out : Array String := #[]
  for l in cases do
    match l.splitOn "|" with
    | [ts, si] =>
      let toks := (ts.splitOn " ").filter (· ≠ "") |>.map (fun t => unhex (t.toList.drop 1))
      let vs := verdicts toks (unhex si.toList)
      out := out.push (String.ofList (vs.map fun b => if b then 'T' else 'F'))
    | _ => out := out.push "?"
  IO.FS.writeFile (dir ++ "/got.txt") ("\n".intercalate out.toList ++ "\n")
