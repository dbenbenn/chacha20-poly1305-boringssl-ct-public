import Definitions.Def_ChachaPolyCt_Elf
/-! The bundle's bytes are the file's: the length and a checksum computed here are compared with the
file's by checks/elf_check.sh. -/
open ChachaPolyCt
#eval scriptElf.length
#eval (scriptElf.foldl (fun (a : Nat) b => (a * 31 + b.toNat) % 1000000007) 0)
