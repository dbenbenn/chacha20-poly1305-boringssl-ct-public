import Definitions.Def_ChachaPolyCt_Leaf

open ChachaPolyCt

theorem ChachaPolyCt.memcmpOk :
    ∀ k, KernelOk k → MemcmpOk (kernelProgram k) := by
  sorry
