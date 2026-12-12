import Definitions.Def_ChachaPolyCt_Sys

open ChachaPolyCt

theorem ChachaPolyCt.startOk_and_exitOk :
    ∀ k, KernelOk k → StartOk (kernelProgram k) ∧ ExitOk (kernelProgram k) := by
  sorry
