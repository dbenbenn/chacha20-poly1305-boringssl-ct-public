import Definitions.Def_ChachaPolyCt_Heap

open ChachaPolyCt

theorem ChachaPolyCt.exists_heapOk :
    ∀ k, KernelOk k → ∃ HInv, HeapOk (kernelProgram k) HInv := by
  sorry
