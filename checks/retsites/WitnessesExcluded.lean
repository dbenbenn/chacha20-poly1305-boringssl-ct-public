import Definitions.Def_ChachaPolyCt_Sys
import Definitions.Def_ChachaPolyCt_Pthread
import Definitions.Def_ChachaPolyCt_Glue
open ChachaPolyCt
/-! Session 10: the return addresses q760-q764 used to stop calls early are not return sites. -/
example : (0x100cd24#64 : BitVec 64) ∉ returnSites reallocAddr := by decide
example : (0x100d674#64 : BitVec 64) ∉ returnSites memcpyAddr := by decide
example : (0x10061f0#64 : BitVec 64) ∉ returnSites cryptoMemcmpAddr := by decide
example : (0x100dc4c#64 : BitVec 64) ∉ returnSites getSpecificAddr := by decide
example : freeAddr ∉ returnSites osslFreeAddr := by decide
-- the misaligned stack pointer of q760/q762-q764
example : (0x40008#64 : BitVec 64).toNat % 16 ≠ 0 := by decide
-- every listed site is the address after a call: spot checks against the disassembly
example : (0x1005660#64 : BitVec 64) ∈ returnSites (glueSealAddr .chacha) := by decide
example : (returnSites freeAddr).length = 72 := by decide
