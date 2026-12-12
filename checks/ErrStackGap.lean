import Definitions.Def_ChachaPolyCt_Driver
import Definitions.Def_ChachaPolyCt_Glue
import Mathlib.Tactic.NormNum

/-!
# The queue contracts do not keep the thread's `tsd` word out of the stack (q761)

`ErrCallPre` puts the stack in `env.others` and asks nothing about where `TPIDR_EL0` points.
For every `HInv` meeting `HeapOk` and every `EInv` meeting `ErrOk`, there is a state meeting the
precondition of `ERR_clear_error` whose `pthreadSelf + 112` (musl's `tsd` pointer, which
`pthread_getspecific` loads) is the stack slot `sp - 16`, where `ERR_clear_error`'s prologue
stores the caller's `x19`, here `1`. On the semantics that run faults in `pthread_getspecific`
(`checks/errstack/`), so `ErrOk.clear` cannot hold.
-/

open ChachaPolyCt Arm64

namespace ErrStackGap

set_option maxRecDepth 100000

def mapped (a : BitVec 64) : Prop := 0x1000000 ≤ a.toNat ∧ a.toNat < 0x80000000

instance : DecidablePred mapped := fun _ => by unfold mapped; infer_instance

/-- Byte `i` of the little-endian number `v`. -/
def le (v i : Nat) : BitVec 8 := BitVec.ofNat 8 (v / 256 ^ i)

/-- Zero except `libc.auxv`, `libc.page_size` and the two-entry `auxv` vector. -/
def byte (n : Nat) : BitVec 8 :=
  if 0x1010f80 ≤ n ∧ n < 0x1010f88 then le 0x72000000 (n - 0x1010f80)
  else if 0x1010fa8 ≤ n ∧ n < 0x1010fb0 then le 4096 (n - 0x1010fa8)
  else if 0x72000000 ≤ n ∧ n < 0x72000008 then le 25 (n - 0x72000000)
  else if 0x72000008 ≤ n ∧ n < 0x72000010 then le 0x72000100 (n - 0x72000008)
  else 0#8

def mem : Memory :=
  ⟨fun a => if mapped a then some (some (Perm.rw, {}), byte a.toNat) else none⟩

theorem perm_of {a : BitVec 64} (h : mapped a) : mem.perm a = some Perm.rw := by
  simp [mem, Mem.perm, h]

theorem rw_of {a : BitVec 64} (h : mapped a) : IsRw mem a := by
  refine ⟨perm_of h, ?_⟩
  simp [mem, Mem.metaReadable, h, VmMeta.readable]

theorem readable_of {a : BitVec 64} (h : mapped a) : IsReadable mem a :=
  ⟨⟨Perm.rw, perm_of h, rfl⟩, (rw_of h).2⟩

theorem read_of {a : BitVec 64} (h : mapped a) : mem.read8 a = byte a.toNat := by
  simp [mem, Mem.read8, h]

theorem read_zero {a : BitVec 64} (h : mapped a)
    (h1 : a.toNat < 0x1010f80 ∨ 0x1010fb0 ≤ a.toNat)
    (h2 : a.toNat < 0x1010f88 ∨ 0x1010fa8 ≤ a.toNat)
    (h3 : a.toNat < 0x72000000) : mem.read8 a = 0#8 := by
  rw [read_of h]
  unfold byte
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

def env : HeapEnv :=
  ⟨fun a => InRange 0x70000000#64 0x10000 a ∨ InRange bsslThreadLocalAddr 0x60 a ∨
    InRange muslTsdAddr 0x840 a⟩

def st (s₀ : State) : State :=
  { s₀ with
    regs := (s₀.regs.write 19#5 1#64).write 30#5 0xdead0000#64
    sp := 0x70008000#64
    pc := errClearAddr
    mem := mem
    tpidrEl0 := 0x70008048#64
    status := .Running
    os := { s₀.os with brkStart := 0x2000000#64, brk := 0x2000000#64, physMemAvail := 1099511627776 } }

theorem st_tp (s₀ : State) : (st s₀).tpidrEl0 = 0x70008048#64 := rfl
theorem st_sp (s₀ : State) : (st s₀).sp = 0x70008000#64 := rfl
theorem st_mem (s₀ : State) : (st s₀).mem = mem := rfl
theorem st_phys (s₀ : State) : (st s₀).physMemAvail = 1099511627776 := rfl

/-- The `tsd` pointer is the slot where `stp x29, x30, [sp, #-32]!; str x19, [sp, #16]` puts
`x19`. -/
theorem tsd_slot (s₀ : State) :
    pthreadSelf (st s₀) + 112#64 = (st s₀).sp - 32#64 + 16#64 := by
  unfold pthreadSelf
  rw [st_tp, st_sp]
  decide

theorem heapInit (s₀ : State) : HeapInit (st s₀) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro a ha
    have hn : mapped a ∧ 0x1011000 ≤ a.toNat ∧ a.toNat < 0x10115b8 := by
      unfold HeapStatic InRange mallocCtxAddr mallocLockAddr mallocReplacedAddr at ha
      unfold mapped
      simp only [BitVec.toNat_ofNat] at ha
      omega
    exact ⟨rw_of hn.1, read_zero hn.1 (by omega) (by omega) (by omega)⟩
  · intro a ha
    refine rw_of ?_
    unfold InRange libcAddr at ha
    unfold mapped
    simp only [BitVec.toNat_ofNat] at ha
    omega
  · show mem.read8 (libcAddr + 3#64) = 0#8
    decide
  · show readLe mem (libcAddr + 48#64) 8 = 4096
    decide
  · refine ⟨0x72000000#64, [(25, 0x72000100)], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show readLe mem (libcAddr + 8#64) 8 = (0x72000000#64).toNat
      decide
    · decide
    · intro i hi
      have : i = 0 := by simp at hi; omega
      subst this
      show readLe mem _ 8 = 25 ∧ readLe mem _ 8 = 0x72000100 ∧ (25 : Nat) ≠ 0
      decide
    · show readLe mem _ 8 = 0
      decide
    · intro j hj
      refine readable_of ?_
      simp at hj
      unfold mapped
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · exact ⟨0x72000100, by simp⟩
    · intro rnd hr
      have : rnd = 0x72000100 := by simpa using hr
      subst this
      refine ⟨by omega, fun j hj => readable_of ?_⟩
      unfold mapped
      simp only [BitVec.toNat_ofNat]
      omega
  · intro a ha
    refine rw_of ?_
    unfold ErrnoBytes InRange at ha
    rw [st_tp] at ha
    unfold mapped
    simp at ha
    omega

theorem others_bounds {a : BitVec 64} (h : env.others a) :
    mapped a ∧ (a.toNat < 0x70010000) ∧
      (0x70000000 ≤ a.toNat ∨ (0x1011020 ≤ a.toNat ∧ a.toNat < 0x1011080) ∨
        (0x10115e0 ≤ a.toNat ∧ a.toNat < 0x1011e20)) := by
  unfold env InRange bsslThreadLocalAddr muslTsdAddr at h
  unfold mapped
  simp only [BitVec.toNat_ofNat] at h
  omega

theorem heapEnvOk (s₀ : State) : HeapEnvOk env (st s₀) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    show (mem.perm a).isSome
    rw [perm_of (others_bounds ha).1]; rfl
  · intro a ha
    unfold ErrnoBytes InRange at ha
    rw [st_tp] at ha
    simp at ha
    left
    unfold InRange
    simp only [BitVec.toNat_ofNat]
    omega
  · intro a ha
    have := others_bounds ha
    unfold HeapStatic InRange mallocCtxAddr mallocLockAddr mallocReplacedAddr libcAddr
    simp only [BitVec.toNat_ofNat]
    omega
  · intro auxv k rnd hx hk
    have hx' : auxv = 0x72000000#64 := by
      have : readLe mem (libcAddr + 8#64) 8 = 0x72000000 := by decide
      exact BitVec.eq_of_toNat_eq (hx.symm.trans this)
    subst hx'
    refine ⟨fun a ha hc => ?_, fun h25 hrnd a ha hc => ?_⟩
    · unfold InRange at ha
      simp only [BitVec.toNat_ofNat] at ha
      have := (others_bounds hc).2.1
      omega
    · have hk0 : k = 0 := by
        rcases k with _ | _ | k
        · rfl
        · exact absurd h25 (by show readLe mem (0x72000000#64 + BitVec.ofNat 64 (16 * 1)) 8 ≠ 25; decide)
        · exact absurd (hk 1 (by omega))
            (by show ¬ readLe mem (0x72000000#64 + BitVec.ofNat 64 (16 * 1)) 8 ≠ 0; decide)
      subst hk0
      have : readLe mem (0x72000000#64 + BitVec.ofNat 64 (16 * 0 + 8)) 8 = 0x72000100 := by decide
      have hr : rnd = 0x72000100 := hrnd.symm.trans this
      subst hr
      unfold InRange at ha
      simp only [BitVec.toNat_ofNat] at ha
      have := (others_bounds hc).2.1
      omega

theorem errStatic_bounds (s₀ : State) {a : BitVec 64} (h : ErrStatic (st s₀) a) :
    env.others a := by
  unfold ErrStatic pthreadSelf at h
  rw [st_tp] at h
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  all_goals
    left
    unfold InRange at h ⊢
    simp at h ⊢
    omega

theorem errInit (s₀ : State) : ErrInit (st s₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    exact rw_of (others_bounds (errStatic_bounds s₀ ha)).1
  · intro a ha _
    have hm := others_bounds (errStatic_bounds s₀ ha)
    rw [st_mem]
    refine read_zero hm.1 ?_ ?_ ?_ <;>
    · unfold ErrStatic pthreadSelf InRange bsslThreadLocalAddr muslTsdAddr at ha
      rw [st_tp] at ha
      simp at ha
      omega
  · left
    unfold pthreadSelf
    rw [st_tp, st_mem]
    decide

theorem phys_fits :
    errFirstPhys + heapInitReserve + vaReserveBytes errFirstCount ≤ 1099511627776 := by
  simp only [errFirstPhys, errFirstCount, mallocPhysCost, mapCountCost, mmapThreshold,
    heapInitReserve, vaReserveBytes]
  norm_num

theorem va_fits : HeapVaFits 400 errFirstCount errFirstBytes 1 0x7f000000 := by
  unfold HeapVaFits VaFits maxMapBytes
  have : Arm64.pageAlignUp 420 ≤ 1048576 := by decide
  simp only [errFirstCount, errFirstBytes, mapByteCost, mapCountCost, mmapThreshold,
    vaReserveCount, vaReserveBytes]
  norm_num
  omega

/-- The precondition of `ERR_clear_error` holds with the `tsd` word inside the frame it is about
to push. -/
theorem clear_pre (prog : Program)
    (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (hH : HeapOk prog HInv) (hE : ErrOk prog HInv EInv) (s₀ : State) (sec : Secrets)
    (hm : ∀ a, ¬ sec.mem a) (h30 : ¬ sec.regs 30) :
    ErrCallPre HInv EInv env
      ⟨sec, [], 400, errFirstPhys, errFirstCount, errFirstBytes, [], [], 0, 0, 0x70004000#64⟩
      (st s₀) := by
  refine ⟨?_, hE.init env _ (errInit s₀) (fun a => errStatic_bounds s₀), by simp,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun a ha => absurd ha (hm a),
    h30, ?_, ?_⟩
  · refine hH.init env _ 400 _ _ _ 1 0x7f000000 (heapInit s₀) (heapEnvOk s₀) ?_ ?_ va_fits
    · rw [st_phys]; exact phys_fits
    · refine ⟨[(0x1000000, 0x7f000000)], by simp, by simp,
        fun a _ ha => ⟨(0x1000000, 0x7f000000), by simp, ?_⟩⟩
      by_cases h : mapped a
      · unfold mapped at h; omega
      · simp [st, mem, Mem.perm, h] at ha
  · show (0x70004000#64).toNat + errStackNeed ≤ (0x70008000#64).toNat
    decide
  · intro a ha
    have hb : 0x70004000 ≤ a.toNat ∧ a.toNat < 0x70008000 := by
      unfold stackBelow at ha
      rw [st_sp] at ha
      simp at ha
      omega
    refine ⟨rw_of (show mapped a by unfold mapped; omega), Or.inl ?_⟩
    unfold InRange
    simp only [BitVec.toNat_ofNat]
    omega

/-! ## q759's queue-credit gap also hits M13 and M14

Once the queue owns blocks, the glue methods' precondition asks no physical credit at all, and no
queue contract applies below `errFirstPhys`; a failing seal or open calls `ERR_put_error`. -/

theorem glue_no_credit (p : ApiArgs) (h : p.O ≠ []) :
    apiPhys p (glueSealShape p) = 0 ∧ apiPhys p (glueOpenShape p) = 0 := by
  simp [apiPhys, apiFirst, h, glueSealShape, glueOpenShape]

end ErrStackGap

#print axioms ErrStackGap.clear_pre
#print axioms ErrStackGap.glue_no_credit
