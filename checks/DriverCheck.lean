import Definitions.Def_ChachaPolyCt_Driver
/-! For each line `STDIN_PATH<TAB>SCRIPT` of `$CASES_DIR/drv_cases.txt`, runs the script language's
interpreter (`tokStep`, `Def_ChachaPolyCt_Script`) on the real standard input token by token and
prints, per token, what M17 (`Def_ChachaPolyCt_Driver`) relates to the machine state at the next
stop: `T i make? verdict reqs | pos slots` (slots: `-` free, `aead/tagLen/zeroed`), or `STOP i`
where `tokStep` is `none`. `reqs` are `tokReqs` (size:grow). Checked against heapprobe's LOOP lines
by `checks/driver/check_drv.py`. -/
open ChachaPolyCt

def slotStr : Option Ctx → String
  | none => "-"
  | some c => s!"{if c.aead = .chacha then "c" else "x"}/{c.tagLen}/{if c.zeroed then 1 else 0}"

def main : IO Unit := do
  let dir := (← IO.getEnv "CASES_DIR").getD "."
  let lines ← IO.FS.lines (dir ++ "/drv_cases.txt")
  let h ← IO.FS.Handle.mk (dir ++ "/drv_lean.txt") .write
  for l in lines do
    match l.splitOn "\t" with
    | [path, script] =>
      let stdin := (← IO.FS.readBinFile path).toList.map fun b => BitVec.ofNat 8 b.toNat
      let toks := (script.splitOn " ").filter (· ≠ "") |>.map asciiBytes
      h.putStrLn s!"CASE {path}"
      let mut st : St := ⟨[], 0⟩
      let mut i := 1
      for t in toks do
        let reqs := " ".intercalate ((tokReqs t).map fun r => s!"{r.size}:{if r.grow then 1 else 0}")
        match tokStep stdin st t with
        | none => h.putStrLn s!"STOP {i} {if isMake t then 1 else 0} | {reqs}"; break
        | some (st', v) =>
          let vs := match v with | none => "-" | some true => "1" | some false => "0"
          h.putStrLn s!"T {i} {if isMake t then 1 else 0} {vs} | {reqs} | {st'.pos} {" ".intercalate (st'.slots.map slotStr)}"
          st := st'
        i := i + 1
    | _ => pure ()
  h.flush

#eval main
