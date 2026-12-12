import Definitions.Def_ChachaPolyCt_Pthread

open ChachaPolyCt

theorem ChachaPolyCt.pthreadOk :
    ∀ k, KernelOk k → PthreadOk (kernelProgram k) := by
  sorry
