import Definitions.Def_ChachaPolyCt_Driver

/-!
# M17 and M16 cannot use the error-queue contracts after the queue's first use

`ErrCallPre` asks `errFirstPhys ≤ b` (and the count and byte credits) of every queue call, also
when the queue already owns its blocks (`O ≠ []`). `TokPre` (`drvNeedPhys`) and `ApiPre`
(`apiPhys`) ask for those credits only while `O = []`.
-/

open ChachaPolyCt Arm64

/-- An `err` token with a queue that owns blocks needs no credits at all. -/
theorem errTok_need (p : DrvArgs) (h : p.tok = [0x65#8, 0x72#8, 0x72#8]) (hO : p.O ≠ []) :
    drvNeedPhys p = 0 ∧ drvNeedCount p = 0 ∧ drvNeedBytes p = 0 := by
  have h1 : tableGrowReqs p = [] := by
    have : isMake p.tok = false := by rw [h]; decide
    simp [tableGrowReqs, this]
  have h2 : tokReqs p.tok = [] := by rw [h]; rfl
  simp [drvNeedPhys, drvNeedCount, drvNeedBytes, errIfFirst, hO, drvReqs, h1, h2, reqsCount,
    reqsBytes]

/-- With fewer physical credits than a first use, no queue contract applies. -/
theorem errCallPre_false (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (q : ErrArgs)
    (s : State) (h : q.b < errFirstPhys) : ¬ ErrCallPre HInv EInv env q s := by
  intro hp
  have := hp.2.2.2.1
  omega

/-- Along the goal's own budget: for the script `err err` the credits left after the first call are
below what the second call's contract asks. -/
theorem errErr_budget :
    budgetPhys [[0x65#8, 0x72#8, 0x72#8], [0x65#8, 0x72#8, 0x72#8]] - errFirstPhys
      < errFirstPhys := by decide

/-!
## A second gap: `EVP_AEAD_CTX_new` has `q = 0`, so `CtxObj p.q` is `[0, 576)`

`CtxOk.new` asks `p.q = 0`, and `ApiPre` asks every buffer to avoid `CtxObj p.q`. So its
precondition requires the key to lie at or above address 576, which no clause of `FreshBlock`
(or of `TokPre`) gives M17 for the key block that `OPENSSL_malloc` returned. The same range is in
`apiSecOut` (secret after the call) and in `ApiPost`'s footprint.
-/

/-- With a nonempty key at address `16`, `EVP_AEAD_CTX_new`'s precondition is false. -/
theorem newPre_low_key (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (q : ApiArgs)
    (s : State) (hq : q.q = 0#64) (hk : q.key.1 = 16#64) (hl : 0 < q.key.2) :
    ¬ ApiPre HInv EInv env q (newShape q) s := by
  intro hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hp
  have hm : q.key ∈ (newShape q).all := by simp [Shape.all, newShape]
  have ha : InBuf q.key 16#64 := by
    unfold InBuf InRange; rw [hk]; exact ⟨Nat.le_refl _, by omega⟩
  have := (h q.key hm 16#64 ha).2.2.2
  apply this
  unfold CtxObj InRange ctxSize
  rw [hq]; decide

/-- A block at address `16` meets every arithmetic clause of `FreshBlock`. -/
theorem low_block_ok : (16#64 : BitVec 64) ≠ 0#64 ∧ (16#64 : BitVec 64).toNat % 16 = 0 ∧
    (16#64 : BitVec 64).toNat + 32 ≤ 2 ^ 48 := by decide

/-!
## A third gap: `DrvMem` allows `main`'s frame at or above `2^48`

`DrvMem` bounds the stack pointer only by `sp + 0x100 ≤ 2^64`. `main` passes its locals (`&ol` and
the other result cells) to the AEAD calls, and `ApiPre` asks every buffer and cell to end at or
below `2^48`.
-/

/-- `EVP_AEAD_CTX_seal`/`open`'s precondition is false when the `out_len` cell is that high. -/
theorem sealOpenPre_high_cell (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (EInv : HeapEnv → Live → List (BitVec 32) → State → Prop) (env : HeapEnv) (q : ApiArgs)
    (s : State) (hc : 2 ^ 48 < q.cell.toNat + 8) :
    ¬ ApiPre HInv EInv env q (sealOpenShape q) s := by
  intro hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := hp
  have hm : cellBuf q.cell ∈ (sealOpenShape q).all := by
    simp [Shape.all, sealOpenShape]
  have := h _ hm
  simp only [cellBuf] at this
  omega
