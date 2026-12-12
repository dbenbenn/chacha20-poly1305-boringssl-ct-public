import Definitions.Def_ChachaPolyCt_Goal
-- Session 10 copy of proofs/scriptElf_constantTime/RepairedKernel.lean (q758) against the repaired
-- Calls (PlacementView now has five conjuncts), ending in `ChachaPolyCt.exists_kernelOk`.

open Arm64 Arm64.Process ChachaPolyCt

namespace Q758

/-! The proposed repair: `PlacementView` also compares the status. -/

def PlacementView' (s₁ s₂ : State) : Prop :=
  PlacementView s₁ s₂ ∧ s₁.status = s₂.status

def KernelOk' (k : State → State) : Prop :=
  (∀ s, Syscall.standard s (k s)) ∧
  (∀ s₁ s₂, AtPlacementCall s₁ → PlacementView' s₁ s₂ →
    (k s₁).regs.read 0 = (k s₂).regs.read 0 ∧ (k s₁).status = (k s₂).status)

/-! ## Every modeled syscall has a successor -/

theorem total_sched (s : State) : ∃ s', execSchedGetaffinityRel s s' := by
  unfold execSchedGetaffinityRel
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · by_cases h : (s.readReg32 Reg.x1 * 8#32).toNat < 1
    · refine ⟨(s.writeReg64 Reg.x0 (-EINVAL)).advancePC, 1, Nat.le_refl 1, by omega, ?_⟩
      rw [if_pos h]
    · refine ⟨(s.writeReg64 Reg.x0 (-ENOMEM)).advancePC, 1, Nat.le_refl 1, by omega, ?_⟩
      rw [if_neg h]
      exact Or.inl rfl

theorem total_clock (s : State) : ∃ s', execClockGettimeRel s s' := by
  unfold execClockGettimeRel
  dsimp only
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, ⟨0, 0⟩, rfl⟩

theorem total_getrandom (s : State) : ∃ s', execGetrandomRel s s' := by
  unfold execGetrandomRel
  dsimp only
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  split
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  split
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, List.replicate (s.readReg64 Reg.x1).toNat 0#8, List.length_replicate, rfl⟩

theorem ite_rel {α : Type} {c : Prop} [Decidable c] {P Q : α → Prop} {x y : α}
    (h₁ : c → P x) (h₂ : ¬ c → Q y) :
    if c then P (if c then x else y) else Q (if c then x else y) := by
  by_cases h : c
  · rw [if_pos h, if_pos h]; exact h₁ h
  · rw [if_neg h, if_neg h]; exact h₂ h

theorem ite_two {α : Type} {c : Prop} [Decidable c] {R : α → α → Prop} {a b x y : α}
    (h₁ : c → R a b) (h₂ : ¬ c → R x y) : R (if c then a else x) (if c then b else y) := by
  by_cases h : c
  · rw [if_pos h, if_pos h]; exact h₁ h
  · rw [if_neg h, if_neg h]; exact h₂ h

/-! ## The two placing calls, made deterministic -/

open Classical in
noncomputable def kmmap (s : State) : State :=
  let len := (s.readReg64 Reg.x1).toNat
  let prot := s.readReg64 Reg.x2
  let flags := s.readReg64 Reg.x3
  if (prot != MMAP_PROT_RW && prot != MMAP_PROT_NONE) ||
      (flags != MMAP_FLAGS_PRIVATE_ANON && flags != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        flags != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
      s.readReg64 Reg.x5 != 0#64 then
    s.setStatus (.Exception "unmodeled mmap (only anonymous private mappings, PROT_NONE or PROT_READ|PROT_WRITE)")
  else if len == 0 then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if flags == MMAP_FLAGS_PRIVATE_ANON_FIXED then
    let addr := s.readReg64 Reg.x0
    let size := Arm64.pageAlignUp len
    if addr.toNat % PAGE_SIZE != 0 || addr.toNat < MMAP_MIN_ADDR ||
        !decide (addr.toNat + size ≤ 2 ^ 48) then
      s.setStatus (.Exception "unmodeled MAP_FIXED address")
    else if !s.mem.allPerm (fun p => !p.frozen) addr size then
      s.setStatus (.Exception "MAP_FIXED on frozen memory")
    else
      let reclaimed := s.mem.countRw addr size
      execMmapAt s addr size prot (s.mem.unmapNonFrozen addr size) reclaimed
  else
    let size := Arm64.pageAlignUp len
    if _h : ∃ base, ValidMmapAddr s.mem base size then
      execMmapAt s (@Classical.epsilon (BitVec 64) ⟨0⟩ fun base => ValidMmapAddr s.mem base size)
        size prot
    else s.setStatus .OutOfMemory

theorem kmmap_rel (s : State) : execMmapRel s (kmmap s) := by
  unfold execMmapRel kmmap
  dsimp only
  by_cases c1 : ((s.readReg64 Reg.x2 != MMAP_PROT_RW && s.readReg64 Reg.x2 != MMAP_PROT_NONE) ||
      (s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON &&
        s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_STACK &&
        s.readReg64 Reg.x3 != MMAP_FLAGS_PRIVATE_ANON_FIXED) ||
      s.readReg64 Reg.x5 != 0#64) = true
  · rw [if_pos c1, if_pos c1]
  rw [if_neg c1, if_neg c1]
  by_cases c2 : ((s.readReg64 Reg.x1).toNat == 0) = true
  · rw [if_pos c2, if_pos c2]
  rw [if_neg c2, if_neg c2]
  by_cases c3 : (s.readReg64 Reg.x3 == MMAP_FLAGS_PRIVATE_ANON_FIXED) = true
  · rw [if_pos c3, if_pos c3]
    by_cases c4 : ((s.readReg64 Reg.x0).toNat % PAGE_SIZE != 0 ||
        decide ((s.readReg64 Reg.x0).toNat < MMAP_MIN_ADDR) ||
        !decide ((s.readReg64 Reg.x0).toNat + Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat ≤ 2 ^ 48)) = true
    · rw [if_pos c4, if_pos c4]
    rw [if_neg c4, if_neg c4]
    by_cases c5 : (!s.mem.allPerm (fun p => !p.frozen) (s.readReg64 Reg.x0)
        (Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat)) = true
    · rw [if_pos c5, if_pos c5]
    rw [if_neg c5, if_neg c5]
  · rw [if_neg c3, if_neg c3]
    by_cases h : ∃ base, ValidMmapAddr s.mem base (Arm64.pageAlignUp (s.readReg64 Reg.x1).toNat)
    · rw [dif_pos h]
      exact Or.inl ⟨_, Classical.epsilon_spec h, rfl⟩
    · rw [dif_neg h]
      exact Or.inr ⟨h, rfl⟩

def kmremap (s : State) : State :=
  let oldAddr := untaggedAddr (s.readReg64 Reg.x0)
  let oldLen  := (s.readReg64 Reg.x1).toNat
  let newLen  := (s.readReg64 Reg.x2).toNat
  let flags   := s.readReg64 Reg.x3
  if flags != 0#64 && flags != MREMAP_MAYMOVE then
    s.setStatus (.Exception "unmodeled mremap flags")
  else if oldAddr.toNat % PAGE_SIZE != 0 || newLen == 0 || !decide (newLen ≤ USER_VA_LIMIT) then
    (s.writeReg64 Reg.x0 (-EINVAL)).advancePC
  else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - PAGE_SIZE) then
    s.setStatus (.Exception "unmodeled mremap (old_size == 0)")
  else
    (s.writeReg64 Reg.x0 (-ENOMEM)).advancePC

theorem kmremap_rel (s : State) : execMremapRel s (kmremap s) := by
  unfold execMremapRel kmremap
  dsimp only
  by_cases c1 : (s.readReg64 Reg.x3 != 0#64 && s.readReg64 Reg.x3 != MREMAP_MAYMOVE) = true
  · rw [if_pos c1, if_pos c1]
  rw [if_neg c1, if_neg c1]
  by_cases c2 : ((untaggedAddr (s.readReg64 Reg.x0)).toNat % PAGE_SIZE != 0 ||
      (s.readReg64 Reg.x2).toNat == 0 || !decide ((s.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT)) = true
  · rw [if_pos c2, if_pos c2]
  rw [if_neg c2, if_neg c2]
  by_cases c3 : ((s.readReg64 Reg.x1).toNat == 0 ||
      !decide ((s.readReg64 Reg.x1).toNat ≤ 2 ^ 64 - PAGE_SIZE)) = true
  · rw [if_pos c3, if_pos c3]
  rw [if_neg c3, if_neg c3]
  exact Or.inl rfl

theorem total_std (s : State) : ∃ s', Syscall.standard s s' := by
  have key : ∀ p ∈ Syscall.standardTable, ∀ t : State, ∃ t', p.2 t t' := by
    intro p hp
    unfold Syscall.standardTable Syscall.stdioTable Syscall.fileIoOnlyTable Syscall.pollTable
      Syscall.allocTable Syscall.signalsTable Syscall.timeTable Syscall.randomTable
      Syscall.miscTable at hp
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    repeat' rcases hp with rfl | hp
    all_goals try subst hp
    all_goals intro t
    all_goals first
      | exact ⟨_, rfl⟩
      | exact total_sched t
      | exact total_clock t
      | exact total_getrandom t
      | exact ⟨_, kmmap_rel t⟩
      | exact ⟨_, kmremap_rel t⟩
  unfold Syscall.standard Syscall.dispatch
  split
  · rename_i _ h heq
    exact key _ (List.mem_of_find?_eq_some heq) s
  · exact ⟨_, rfl⟩

theorem std_mmap (s : State) (h : s.readReg64 Reg.x8 = 222#64) :
    Syscall.standard s (kmmap s) := by
  unfold Syscall.standard Syscall.dispatch
  rw [h]
  have hfind : Syscall.standardTable.find? (·.1 == 222#64) = some (SYS_MMAP, execMmapRel) := by rfl
  rw [hfind]
  exact kmmap_rel s

theorem std_mremap (s : State) (h : s.readReg64 Reg.x8 = 216#64) :
    Syscall.standard s (kmremap s) := by
  unfold Syscall.standard Syscall.dispatch
  rw [h]
  have hfind : Syscall.standardTable.find? (·.1 == 216#64) = some (SYS_MREMAP, execMremapRel) := by
    rfl
  rw [hfind]
  exact kmremap_rel s

noncomputable def kern (s : State) : State :=
  if s.readReg64 Reg.x8 = 222#64 then kmmap s
  else if s.readReg64 Reg.x8 = 216#64 then kmremap s
  else Classical.choose (total_std s)

theorem allPerm_congr (m₁ m₂ : Memory) (h : ∀ a, m₁.perm a = m₂.perm a) (p : Option Perm → Bool)
    (n : Nat) : ∀ a, m₁.allPerm p a n = m₂.allPerm p a n := by
  induction n with
  | zero => intro a; rfl
  | succ n ih => intro a; simp only [Mem.allPerm, h, ih]

theorem countPerm_congr (m₁ m₂ : Memory) (h : ∀ a, m₁.perm a = m₂.perm a)
    (p : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    m₁.countPerm p a n = m₂.countPerm p a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Mem.countPerm, h, ih]

theorem mmapAt_congr (s₁ s₂ : State) (h0 : s₁.regs.read 0 = s₂.regs.read 0)
    (hst : s₁.status = s₂.status) (hp : s₁.physMemAvail = s₂.physMemAvail)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64) (b₁ b₂ : Memory) (r : Nat) :
    (execMmapAt s₁ base size prot b₁ r).regs.read 0 =
      (execMmapAt s₂ base size prot b₂ r).regs.read 0 ∧
    (execMmapAt s₁ base size prot b₁ r).status = (execMmapAt s₂ base size prot b₂ r).status := by
  unfold execMmapAt
  rw [hp]
  split
  · dsimp only
    split
    · exact ⟨rfl, hst⟩
    · exact ⟨rfl, hst⟩
  split
  · exact ⟨h0, rfl⟩
  · exact ⟨rfl, hst⟩

def R (u v : State) : Prop := u.regs.read 0 = v.regs.read 0 ∧ u.status = v.status

theorem kmmap_congr (s₁ s₂ : State) (h : PlacementView' s₁ s₂) :
    (kmmap s₁).regs.read 0 = (kmmap s₂).regs.read 0 ∧ (kmmap s₁).status = (kmmap s₂).status := by
  obtain ⟨⟨hr, hperm, _, hphys, _⟩, hst⟩ := h
  have h0 : s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 := hr 0 (Or.inl (by decide))
  have h1 : s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 := hr 1 (Or.inl (by decide))
  have h2 : s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2 := hr 2 (Or.inl (by decide))
  have h3 : s₁.readReg64 Reg.x3 = s₂.readReg64 Reg.x3 := hr 3 (Or.inl (by decide))
  have h5 : s₁.readReg64 Reg.x5 = s₂.readReg64 Reg.x5 := hr 5 (Or.inl (by decide))
  have h00 : s₁.regs.read 0 = s₂.regs.read 0 := hr 0 (Or.inl (by decide))
  have hvalid : ∀ size, (fun base => ValidMmapAddr s₁.mem base size) =
      (fun base => ValidMmapAddr s₂.mem base size) := by
    intro size
    funext base
    unfold ValidMmapAddr Mem.canMap
    rw [allPerm_congr _ _ hperm]
  have hex : ∀ size, (∃ base, ValidMmapAddr s₁.mem base size) =
      (∃ base, ValidMmapAddr s₂.mem base size) := fun size => congrArg Exists (hvalid size)
  unfold kmmap
  dsimp only
  simp only [h0, h1, h2, h3, h5, Mem.countRw, countPerm_congr _ _ hperm,
    allPerm_congr _ _ hperm, hvalid, hex]
  refine ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => ?_
  refine ite_two (R := R) (fun _ => ⟨rfl, hst⟩) fun _ => ?_
  refine ite_two (R := R) (fun _ => ?_) fun _ => ?_
  · refine ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => ?_
    exact ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => mmapAt_congr _ _ h00 hst hphys _ _ _ _ _ _
  · by_cases h : ∃ base, ValidMmapAddr s₂.mem base (Arm64.pageAlignUp (s₂.readReg64 Reg.x1).toNat)
    · have h' : ∃ base, ValidMmapAddr s₁.mem base (Arm64.pageAlignUp (s₁.readReg64 Reg.x1).toNat) := by
        rw [h1, hex]; exact h
      rw [dif_pos h', dif_pos h]
      exact mmapAt_congr _ _ h00 hst hphys _ _ _ _ _ _
    · have h' : ¬ ∃ base, ValidMmapAddr s₁.mem base (Arm64.pageAlignUp (s₁.readReg64 Reg.x1).toNat) := by
        rw [h1, hex]; exact h
      rw [dif_neg h', dif_neg h]
      exact ⟨h00, rfl⟩

theorem kmremap_congr (s₁ s₂ : State) (h : PlacementView' s₁ s₂) :
    (kmremap s₁).regs.read 0 = (kmremap s₂).regs.read 0 ∧
      (kmremap s₁).status = (kmremap s₂).status := by
  obtain ⟨⟨hr, _, _, _, _⟩, hst⟩ := h
  have h0 : s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 := hr 0 (Or.inl (by decide))
  have h1 : s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 := hr 1 (Or.inl (by decide))
  have h2 : s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2 := hr 2 (Or.inl (by decide))
  have h3 : s₁.readReg64 Reg.x3 = s₂.readReg64 Reg.x3 := hr 3 (Or.inl (by decide))
  have h00 : s₁.regs.read 0 = s₂.regs.read 0 := hr 0 (Or.inl (by decide))
  unfold kmremap
  dsimp only
  simp only [h0, h1, h2, h3]
  refine ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => ?_
  refine ite_two (R := R) (fun _ => ⟨rfl, hst⟩) fun _ => ?_
  exact ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => ⟨rfl, hst⟩

/-- Under the repaired view a deterministic kernel exists. -/
theorem exists_kernelOk' : ∃ k, KernelOk' k := by
  refine ⟨kern, fun s => ?_, fun s₁ s₂ hat h => ?_⟩
  · unfold kern
    split
    · exact std_mmap s ‹_›
    split
    · exact std_mremap s ‹_›
    · exact Classical.choose_spec (total_std s)
  · have h8 : s₁.readReg64 Reg.x8 = s₂.readReg64 Reg.x8 := h.1.1 8 (Or.inr (by decide))
    have hat' : s₁.readReg64 Reg.x8 = 222#64 ∨ s₁.readReg64 Reg.x8 = 216#64 := hat
    unfold kern
    rw [← h8]
    rcases hat' with e | e
    · simp only [e, if_true]
      exact kmmap_congr s₁ s₂ h
    · simp only [e, show (216#64 : BitVec 64) ≠ 222#64 by decide, if_false, if_true]
      exact kmremap_congr s₁ s₂ h

end Q758

#print axioms Q758.exists_kernelOk'

/-- Session 10: with `PlacementView` comparing the status, the witness kernel satisfies `KernelOk`. -/
theorem ChachaPolyCt.exists_kernelOk : ∃ k, KernelOk k := by
  obtain ⟨k, h1, h2⟩ := Q758.exists_kernelOk'
  exact ⟨k, h1, fun s₁ s₂ hat hv => h2 s₁ s₂ hat ⟨hv, hv.2.2.2.2⟩⟩

#print axioms ChachaPolyCt.exists_kernelOk
