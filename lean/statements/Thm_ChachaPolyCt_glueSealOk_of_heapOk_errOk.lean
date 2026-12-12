import Definitions.Def_ChachaPolyCt_Glue

open ChachaPolyCt

theorem ChachaPolyCt.glueSealOk_of_heapOk_errOk :
    ∀ k, KernelOk k → ∀ HInv EInv, HeapOk (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
      GlueSealOk (kernelProgram k) HInv EInv := by
  sorry
