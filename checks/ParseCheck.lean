import Definitions.Def_Arm64v080_Process
import Definitions.Def_ChachaPolyCt_Elf
open Arm64 ChachaPolyCt
#eval match Arm64.Process.ElfImage.parse scriptElf with
  | .ok img => s!"ok entry={img.entry} segments={img.segments.length} brk={img.brkStart}"
  | .error e => s!"error {e}"
