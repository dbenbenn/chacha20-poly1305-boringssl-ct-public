import Definitions.Def_ChachaPolyCt_Ctx

open ChachaPolyCt

theorem ChachaPolyCt.exists_ctxOk_of_heapOk_errOk :
    ∀ k, KernelOk k → ∀ HInv EInv, HeapOk (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
      ∃ CInv, CtxOk (kernelProgram k) HInv EInv CInv := by
  sorry
