/-
ctrun: see CtPilot.Runner.
Usage: ctrun ELF STDIN_FILE OUT_TRACE HWCAP_HEX FUEL ARGV...
-/
import CtPilot.Runner

open Arm64 Arm64.Process

open CtPilot in
def main (args : List String) : IO UInt32 := do
  match args with
  | elf :: stdinF :: outF :: hw :: fuelS :: argv =>
    let elfBytes := bytesOf (← IO.FS.readBinFile elf)
    let stdin := bytesOf (← IO.FS.readBinFile stdinF)
    let hwcap : BitVec 64 := BitVec.ofNat 64 (String.toNat! hw)
    let fuel := fuelS.toNat!
    match ElfImage.parse elfBytes with
    | .error e => IO.eprintln s!"parse: {e}"; return 2
    | .ok img =>
      let inputs : ProcessInputs :=
        { argv := argv.map bytesOfString, stdin := stdin,
          init := { auxv := { hwcap := hwcap } } }
      IO.println s!"Valid: {decide inputs.Valid}"
      match img.loadState inputs with
      | .error e => IO.eprintln s!"load: {e}"; return 2
      | .ok s0 =>
        let s0 := match fastInitMem img inputs with
          | .ok m => { s0 with mem := m }
          | .error _ => s0
        if (← IO.getEnv "CTRUN_PROBE").isSome then probeIO s0 fuel 0; return 0
        let t0 ← IO.monoMsNow
        let bp0 ← match buildInitialStack img inputs with
          | .error e => throw (IO.userError e)
          | .ok (_, st) =>
            let rs := (img.segments ++ [st]).map fun r => (r.start.toNat, r.bytes.length)
            let stackBase := inputs.init.stackTop.toNat - inputs.init.stackSize
            pure ((rs ++ [(stackBase, inputs.init.stackSize)]).foldl
              (fun h (a, l) => (pagesOf a l #[]).foldl (·.insert ·) h) ({} : Std.HashSet Nat))
        let k := (← IO.getEnv "CTRUN_K").bind String.toNat? |>.getD 256
        let check := (← IO.getEnv "CTRUN_CHECK").isSome
        let svcF := match (← IO.getEnv "CTRUN_MMAP_CAND").bind String.toNat? with
          | some c => execSyscallCand (BitVec.ofNat 64 c)
          | none => execSyscallDefault
        let (sf, tr, n) ← loop s0 fuel #[] 0 s0.mem (some bp0) {} check svcF
        let t1 ← IO.monoMsNow
        IO.println s!"steps {n} effects {tr.size} time {t1 - t0} ms status {repr sf.status} pc {sf.pc.toHex} dit {sf.dit}"
        match sf.status with
        | .Exited code =>
          let out := ProcessOutcome.ofState code sf
          IO.println s!"exit {code.toNat} stdout {hexOf out.stdout} stderr {String.mk (out.stderr.map fun b => Char.ofNat b.toNat)}"
        | _ => pure ()
        let nVar := tr.foldl (fun k e => if e == .varTime then k + 1 else k) 0
        let nNonDit := tr.foldl (fun k e => match e with | .nonDit _ => k + 1 | _ => k) 0
        let nDiv := tr.foldl (fun k e => match e with | .divOp .. => k + 1 | _ => k) 0
        IO.println s!"varTime {nVar} nonDit {nNonDit} divOp {nDiv}"
        let h ← IO.FS.Handle.mk outF .write
        for e in tr do
          match ctEffect? e with
          | some e' => h.putStrLn (reprStr e')
          | none => h.putStrLn "VARTIME"
        return 0
  | _ => IO.eprintln "usage: ctrun ELF STDIN OUT HWCAP FUEL ARGV..."; return 2
