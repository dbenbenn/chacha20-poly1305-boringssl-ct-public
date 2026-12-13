import Definitions.Def_ChachaPolyCt_Driver

open ChachaPolyCt

theorem ChachaPolyCt.drvOk_of_families :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        DrvOk (kernelProgram k) HInv EInv CInv := by
  sorry
