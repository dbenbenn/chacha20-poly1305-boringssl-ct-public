import Definitions.Def_ChachaPolyCt_Calls

/-! Usability checks for the B3 vocabulary (not statements): the three facts a caller's proof
uses at a call to a `CtCall` contract. -/

namespace ChachaPolyCt
open Arm64

/-- A run that reaches `stop` on every branch continues through every first stop. -/
theorem reach_chain {prog : Program} {stop : State → Prop} {Q : State → List Effect → Prop}
    {s : State} {tr : List Effect}
    (h : StepReachesTrace prog (fun s _ => stop s) s tr)
    (k : ∀ s' tr', RunTo prog stop s s' tr' → StepReachesTrace prog Q s' (tr ++ tr')) :
    StepReachesTrace prog Q s tr := by
  induction h with
  | here hd =>
    have := k _ [] (RunTo.here hd)
    simpa using this
  | @step s tr hrun hprog hnext ih =>
    by_cases hs : stop s
    · simpa using k _ [] (RunTo.here hs)
    · refine StepReachesTrace.step hrun hprog fun s' hs' => ih s' hs' fun s'' tr'' r => ?_
      have := k s'' (stepEffects prog s s' ++ tr'') (RunTo.step hs hs' r)
      simpa [List.append_assoc] using this

/-- Constant-time equivalence composes along appended traces. -/
theorem ctTraceEquiv_append {a b c d : List Effect}
    (h₁ : ctTraceEquiv a b) (h₂ : ctTraceEquiv c d) : ctTraceEquiv (a ++ c) (b ++ d) := by
  obtain ⟨t, ha, hb⟩ := h₁
  obtain ⟨u, hc, hd⟩ := h₂
  refine ⟨t ++ u, ?_, ?_⟩
  · simp [ctTrace?, List.mapM_append] at *
    simp [ha, hc]
  · simp [ctTrace?, List.mapM_append] at *
    simp [hb, hd]

/-- Low equivalence is monotone in the secret places. -/
theorem lowEq_mono {S T : Secrets} {s₁ s₂ : State} (hST : S.Sub T) (h : LowEq S s₁ s₂) :
    LowEq T s₁ s₂ := by
  obtain ⟨hr, hvl, hvh, hf, rest⟩ := h
  obtain ⟨sr, svl, svh, sf, sm⟩ := hST
  obtain ⟨hp, hm, hb, rest⟩ := rest
  exact ⟨fun i hi => hr i (fun h => hi (sr i h)), fun i hi => hvl i (fun h => hi (svl i h)),
    fun i hi => hvh i (fun h => hi (svh i h)), fun hi => hf (fun h => hi (sf h)), hp, hm,
    fun a ha => hb a (fun h => ha (sm a h)), rest⟩

/-- Low equivalence is symmetric. -/
theorem lowEq_symm {S : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂) : LowEq S s₂ s₁ := by
  obtain ⟨hr, hvl, hvh, hf, hp, hm, hb, h1, h2, h3, h4, h5, h6, h7, o1, o2, o3, o4, o5, o6, o7, o8,
    o9, o10, o11⟩ := h
  exact ⟨fun i hi => (hr i hi).symm, fun i hi => (hvl i hi).symm, fun i hi => (hvh i hi).symm,
    fun hi => (hf hi).symm, fun a => (hp a).symm, fun a => (hm a).symm, fun a ha => (hb a ha).symm,
    h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, o1.symm, o2.symm, o3.symm,
    o4.symm, o5.symm, o6.symm, o7.symm, o8.symm, o9.symm, o10.symm, o11.symm⟩

/-- Every step under a `KernelOk` kernel is a step of upstream's `Program.pureMem`. -/
theorem kernelProgram_step {k : State → State} (hk : KernelOk k) {s s' : State}
    (h : Step (kernelProgram k) s s') : Step Program.pureMem s s' := by
  cases h with
  | exec hrun hfetch hns => exact Step.exec hrun hfetch hns
  | exec_svc hrun hfetch hsvc =>
    obtain ⟨sRaw, hraw, rfl⟩ := hsvc
    refine Step.exec_svc hrun hfetch ⟨sRaw, ?_, rfl⟩
    simp only [kernelProgram, Program.pureWithSvc, CpuProgram.ofSvc, SvcRel.ofFn] at hraw
    subst hraw
    exact hk.1 s
  | halt_unmapped hrun hfetch => exact Step.halt_unmapped hrun hfetch

/-- `CtCall` (no public output) is the per-call contract of sessions 1-4: the old conclusion, with
the postcondition for both runs. -/
theorem ctCall_iff {prog : Program} {entry : BitVec 64} {P : Type} {Pre : P → State → Prop}
    {secIn : P → Secrets} {secOut : P → State → State → Secrets}
    {Post : P → State → State → Prop} :
    CtCall prog entry Pre secIn secOut Post ↔
    (∀ p s₁ s₂, s₁.pc = entry → s₁.status = .Running → ImageLoaded s₁ → ImageLoaded s₂ →
      ¬ CallStop s₁ s₁ → ¬ CallStop s₂ s₂ → (EnvOk s₁ ∧ s₁.dit = true ∧ s₁.sp.toNat % 16 = 0 ∧ s₁.regs.read 30 ∈ returnSites entry ∧ Pre p s₁) →
      (EnvOk s₂ ∧ s₂.dit = true ∧ s₂.sp.toNat % 16 = 0 ∧ s₂.regs.read 30 ∈ returnSites entry ∧ Pre p s₂) → LowEq (secIn p) s₁ s₂ →
      StepReachesTrace prog (fun s _ => CallStop s₁ s) s₁ [] ∧
      ∀ s₁' s₂' tr₁ tr₂, RunTo prog (CallStop s₁) s₁ s₁' tr₁ → RunTo prog (CallStop s₂) s₂ s₂' tr₂ →
        ctTraceEquiv tr₁ tr₂ ∧ ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
          LowEq (secOut p s₁ s₁') s₁' s₂' ∧ (EnvKept s₁ s₁' ∧ s₁'.dit = s₁.dit ∧ Post p s₁ s₁') ∧
          (EnvKept s₂ s₂' ∧ s₂'.dit = s₂.dit ∧ Post p s₂ s₂')) ∧
    (∀ p s, s.pc = entry → s.status = .Running → ImageLoaded s → ¬ CallStop s s →
      (EnvOk s ∧ s.dit = true ∧ s.sp.toNat % 16 = 0 ∧ s.regs.read 30 ∈ returnSites entry ∧ Pre p s) →
      StaysNested prog s) := by
  unfold CtCall Arm64Ct.CtCall Arm64Ct.CtCallOut Arm64Ct.CtRun
  constructor
  · rintro ⟨h, hb⟩
    refine ⟨fun p s₁ s₂ h1 h2 hi1 hi2 hn1 hn2 h3 h4 h5 => ?_, hb⟩
    obtain ⟨hr, hrun⟩ := h p s₁ s₂ h1 h2 hi1 hi2 hn1 hn2 h3 h4 h5
    refine ⟨hr, fun s₁' s₂' tr₁ tr₂ r₁ r₂ => ?_⟩
    obtain ⟨he, hi1', hi2', _, hl, hp₁, hp₂⟩ := hrun s₁' s₂' tr₁ tr₂ r₁ r₂
    exact ⟨he, hi1', hi2', hl, hp₁, hp₂⟩
  · rintro ⟨h, hb⟩
    refine ⟨fun p s₁ s₂ h1 h2 hi1 hi2 hn1 hn2 h3 h4 h5 => ?_, hb⟩
    obtain ⟨hr, hrun⟩ := h p s₁ s₂ h1 h2 hi1 hi2 hn1 hn2 h3 h4 h5
    refine ⟨hr, fun s₁' s₂' tr₁ tr₂ r₁ r₂ => ?_⟩
    obtain ⟨he, hi1', hi2', hl, hp₁, hp₂⟩ := hrun s₁' s₂' tr₁ tr₂ r₁ r₂
    exact ⟨he, hi1', hi2', (), hl, hp₁, hp₂⟩

end ChachaPolyCt
