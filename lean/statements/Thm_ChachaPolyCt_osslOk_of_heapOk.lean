import Definitions.Def_ChachaPolyCt_Ossl

open ChachaPolyCt

theorem ChachaPolyCt.osslOk_of_heapOk :
    ∀ k, KernelOk k → ∀ HInv, HeapOk (kernelProgram k) HInv → OsslOk (kernelProgram k) HInv := by
  sorry
