import Definitions.Def_ChachaPolyCt_Elf
import Definitions.Def_Arm64v080_Process_Loader

open Arm64 Arm64.Process ChachaPolyCt

theorem ChachaPolyCt.scriptElf_parse :
    ElfImage.parse scriptElf = .ok scriptImg := by
  sorry
