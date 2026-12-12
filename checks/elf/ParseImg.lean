import Definitions.Def_ChachaPolyCt_Elf
import Definitions.Def_Arm64v080_Process_Loader
open Arm64 Arm64.Process ChachaPolyCt

def regEq (a b : Snapshot.Region) : Bool :=
  a.start == b.start && a.perm == b.perm && a.bytes == b.bytes && a.nonAnonLen == b.nonAnonLen

#eval match ElfImage.parse scriptElf with
  | .error e => s!"error {e}"
  | .ok img => s!"entry {img.entry == scriptImg.entry} phdr {img.phdrVaddr == scriptImg.phdrVaddr} \
      phent {img.phent == scriptImg.phent} phnum {img.phnum == scriptImg.phnum} \
      brk {img.brkStart == scriptImg.brkStart} syms {img.symbols.length} \
      segs {img.segments.length == scriptImg.segments.length && (img.segments.zip scriptImg.segments).all (fun p => regEq p.1 p.2)}"

-- kernel cost probes
theorem len_rw : scriptElf.length = 58184 := by simp [scriptElf, scriptElfLen]
theorem byte0 : scriptElfAt 0 = 0x7f#8 := by decide +kernel
theorem byte_text : scriptElfAt 0x16c0 = scriptElfAt 0x16c0 := rfl
theorem slice_text : (List.range 64).map (fun i => scriptElfAt (0xd670 + i)) = (List.range 64).map (fun i => scriptElfAt (0xd670 + i)) := rfl
set_option maxRecDepth 10000 in
theorem slice_dec : ((List.range 256).map (fun i => scriptElfAt (0xd000 + i))).length = 256 := by decide +kernel
