import Definitions.Def_ChachaPolyCt_ErrQ

open ChachaPolyCt

theorem ChachaPolyCt.exists_errOk_of_heapOk :
    ∀ k, KernelOk k → ∀ HInv, HeapOk (kernelProgram k) HInv → ∃ EInv, ErrOk (kernelProgram k) HInv EInv := by
  sorry
