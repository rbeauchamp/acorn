module

public import AcornContracts.Composition
public import AcornContracts.Poly
public import Mathlib.Data.Nat.Notation

@[expose] public section

namespace AcornVerif.CompositionLaws
open Acorn Acorn.Composition Acorn.Poly Acorn.Checkpoint

theorem AGContract.weaken_strengthen {S I O : Type}
    {first second : AGContract S I O} {step : S → I → O × S}
    (hAssume : ∀ s x, second.Assume s x → first.Assume s x)
    (hGuarantee : ∀ s x o s', first.Guarantee s x o s' → second.Guarantee s x o s')
    (hSat : first.Satisfied step) : second.Satisfied step :=
  fun s x hA => hGuarantee s x _ _ (hSat s x (hAssume s x hA))

theorem AGContract.seq_sound {S₁ S₂ I M O : Type}
    {c₁ : AGContract S₁ I M} {c₂ : AGContract S₂ M O}
    {step₁ : S₁ → I → M × S₁} {step₂ : S₂ → M → O × S₂}
    (h₁ : c₁.Satisfied step₁) (h₂ : c₂.Satisfied step₂) :
    (c₁.seq c₂).Satisfied (fun state input =>
      let r₁ := step₁ state.1 input
      let r₂ := step₂ state.2 r₁.1
      (r₂.1, (r₁.2, r₂.2))) := by
  intro state input ⟨hA₁, hBridge⟩
  have hG₁ := h₁ state.1 input hA₁
  have hA₂ := hBridge (step₁ state.1 input).1 (step₁ state.1 input).2 hG₁
  have hG₂ := h₂ state.2 (step₁ state.1 input).1 hA₂
  exact ⟨(step₁ state.1 input).1, hG₁, hG₂⟩

theorem AGContract.par_sound {S₁ S₂ I₁ I₂ O₁ O₂ : Type}
    {c₁ : AGContract S₁ I₁ O₁} {c₂ : AGContract S₂ I₂ O₂}
    {step₁ : S₁ → I₁ → O₁ × S₁} {step₂ : S₂ → I₂ → O₂ × S₂}
    (h₁ : c₁.Satisfied step₁) (h₂ : c₂.Satisfied step₂) :
    (c₁.par c₂).Satisfied (fun state input =>
      let r₁ := step₁ state.1 input.1
      let r₂ := step₂ state.2 input.2
      ((r₁.1, r₂.1), (r₁.2, r₂.2))) := by
  intro state input ⟨hA₁, hA₂⟩
  exact ⟨h₁ state.1 input.1 hA₁, h₂ state.2 input.2 hA₂⟩

def ruscRun {State Context Input Output : Type}
    (step : State → Input → Output × State)
    (ctxStep : Context → Input → Output → Context)
    (initState : State) (initCtx : Context) (inputs : ℕ → Input) : ℕ → State × Context
  | 0 => (initState, initCtx)
  | time + 1 =>
    let prev := ruscRun step ctxStep initState initCtx inputs time
    let res := step prev.1 (inputs time)
    (res.2, ctxStep prev.2 (inputs time) res.1)

theorem RuscContext.preserved_iter {State Context Input Output : Type}
    (ctx : RuscContext State Context)
    (step : State → Input → Output × State)
    (ctxStep : Context → Input → Output → Context)
    (hPres : ctx.Preserved step ctxStep)
    (initState : State) (initCtx : Context)
    (hSelf0 : ctx.Self initCtx) (hRel0 : ctx.Rel initState initCtx)
    (inputs : ℕ → Input) (time : ℕ) :
    ctx.Self (ruscRun step ctxStep initState initCtx inputs time).2 ∧
      ctx.Rel (ruscRun step ctxStep initState initCtx inputs time).1
        (ruscRun step ctxStep initState initCtx inputs time).2 := by
  induction time with
  | zero => exact ⟨hSelf0, hRel0⟩
  | succ time ih =>
    exact hPres _ _ (inputs time) ih.1 ih.2

def coupledRun {L R I M O : Type} (seam : CoupledSeam L R I M O)
    (init : L × R) (inputs : ℕ → I) : ℕ → L × R
  | 0 => init
  | time + 1 => (seam.step (coupledRun seam init inputs time) (inputs time)).2

theorem CoupledSeam.preserves_iter {L R I M O : Type} (seam : CoupledSeam L R I M O)
    (hLeft : ∀ sL sR x, seam.jointSelf sL sR →
      let rL := seam.leftStep sL x
      let rR := seam.rightStep sR rL.1
      seam.jointSelf rL.2 rR.2)
    (init : L × R) (hInit : seam.jointSelf init.1 init.2)
    (inputs : ℕ → I) (time : ℕ) :
    seam.jointSelf (coupledRun seam init inputs time).1
      (coupledRun seam init inputs time).2 := by
  induction time with
  | zero => exact hInit
  | succ time ih =>
    exact hLeft _ _ (inputs time) ih

def publishedSeatRun {P I PO C CO : Type}
    (seat : PublishedScalarSeat P I PO C CO)
    (init : P × C) (inputs : ℕ → I) : ℕ → P × C
  | 0 => init
  | time + 1 => (seat.runStep (publishedSeatRun seat init inputs time) (inputs time)).2

def producerOnlyRun {P I PO : Type}
    (producerStep : P → I → PO × P) (init : P) (inputs : ℕ → I) : ℕ → P
  | 0 => init
  | time + 1 => (producerStep (producerOnlyRun producerStep init inputs time) (inputs time)).2

theorem PublishedScalarSeat.producer_independent {P I PO C CO : Type}
    (seat : PublishedScalarSeat P I PO C CO)
    (initP : P) (initC : C) (inputs : ℕ → I) (time : ℕ) :
    (publishedSeatRun seat (initP, initC) inputs time).1 =
      producerOnlyRun seat.producerStep initP inputs time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    change (seat.producerStep (publishedSeatRun seat (initP, initC) inputs time).1
      (inputs time)).2 = _
    rw [ih]
    rfl

theorem PublishedScalarSeat.producer_output_independent {P I PO C₁ CO₁ C₂ CO₂ : Type}
    (producerStep : P → I → PO × P) (publish : PO → Binary32)
    (consumer₁ : C₁ → I → Binary32 → CO₁ × C₁)
    (consumer₂ : C₂ → I → Binary32 → CO₂ × C₂)
    (initP : P) (initC₁ : C₁) (initC₂ : C₂) (inputs : ℕ → I) (time : ℕ) :
    let seat₁ : PublishedScalarSeat P I PO C₁ CO₁ := ⟨producerStep, publish, consumer₁⟩
    let seat₂ : PublishedScalarSeat P I PO C₂ CO₂ := ⟨producerStep, publish, consumer₂⟩
    (seat₁.runStep (publishedSeatRun seat₁ (initP, initC₁) inputs time) (inputs time)).1.1 =
      (seat₂.runStep (publishedSeatRun seat₂ (initP, initC₂) inputs time) (inputs time)).1.1 := by
  dsimp only [PublishedScalarSeat.runStep]
  rw [PublishedScalarSeat.producer_independent, PublishedScalarSeat.producer_independent]

theorem SymmetricUpgradeLens.comp_putrl {S₁ S₂ S₃ C₁ C₂ : Type}
    (first : SymmetricUpgradeLens S₁ S₂ C₁) (second : SymmetricUpgradeLens S₂ S₃ C₂) (s₁ : S₁) :
    let moved := (first.comp second).migrate s₁
    (first.comp second).rollback moved.1 moved.2 = s₁ :=
  (first.comp second).putrl s₁

def VerifiedUpgrade.compGrade2 {S₁ S₂ S₃ C₁ C₂ L₁ L₂ L₃ : Type}
    (first : VerifiedUpgrade S₁ S₂ C₁ L₁ L₂)
    (second : VerifiedUpgrade S₂ S₃ C₂ L₂ L₃)
    (hInvMatch : ∀ s₂, first.newInvariant s₂ → second.oldInvariant s₂)
    (hLearnedMatch : second.oldLearned = first.newLearned)
    (hGrade₁ : first.grade = .grade2)
    (hGrade₂ : second.grade = .grade2) :
    VerifiedUpgrade S₁ S₃ (C₁ × C₂) L₁ L₃ where
  grade := .grade2
  oldInvariant := first.oldInvariant
  newInvariant := second.newInvariant
  lens := first.lens.comp second.lens
  preservesInvariant s₁ h₁ :=
    second.preservesInvariant (first.lens.migrate s₁).1
      (hInvMatch _ (first.preservesInvariant s₁ h₁))
  oldLearned := first.oldLearned
  newLearned := second.newLearned
  grade2Preserved _ := by
    obtain ⟨e₁, hInj₁, hMap₁⟩ := first.grade2Preserved hGrade₁
    obtain ⟨e₂, hInj₂, hMap₂⟩ := second.grade2Preserved hGrade₂
    refine ⟨e₂ ∘ e₁, fun a b hEq => hInj₁ (hInj₂ hEq), fun s₁ h₁ => ?_⟩
    have hMid := first.preservesInvariant s₁ h₁
    have h2 := hMap₂ (first.lens.migrate s₁).1 (hInvMatch _ hMid)
    rw [hLearnedMatch] at h2
    exact h2.trans (congrArg e₂ (hMap₁ s₁ h₁))
  ownerAuthorized := True
  grade3RequiresAuth h := by cases h
  migrationWorkBound := first.migrationWorkBound + second.migrationWorkBound
  rollbackWorkBound := first.rollbackWorkBound + second.rollbackWorkBound

def Grade1Bisimilar {S₁ S₂ I O : Type} (step₁ : S₁ → I → O × S₁) (step₂ : S₂ → I → O × S₂)
    (R : S₁ → S₂ → Prop) : Prop :=
  ∀ s₁ s₂ x, R s₁ s₂ →
    (step₁ s₁ x).1 = (step₂ s₂ x).1 ∧ R (step₁ s₁ x).2 (step₂ s₂ x).2

def stepRun {S I O : Type} (step : S → I → O × S) (init : S) (inputs : ℕ → I) : ℕ → S
  | 0 => init
  | time + 1 => (step (stepRun step init inputs time) (inputs time)).2

theorem Grade1Bisimilar.trace_eq {S₁ S₂ I O : Type}
    {step₁ : S₁ → I → O × S₁} {step₂ : S₂ → I → O × S₂} {R : S₁ → S₂ → Prop}
    (bisim : Grade1Bisimilar step₁ step₂ R) {s₁ : S₁} {s₂ : S₂} (hInit : R s₁ s₂)
    (inputs : ℕ → I) (time : ℕ) :
    (step₁ (stepRun step₁ s₁ inputs time) (inputs time)).1 =
      (step₂ (stepRun step₂ s₂ inputs time) (inputs time)).1 := by
  have hRel : ∀ t, R (stepRun step₁ s₁ inputs t) (stepRun step₂ s₂ inputs t) := by
    intro t
    induction t with
    | zero => exact hInit
    | succ t ih => exact (bisim _ _ (inputs t) ih).2
  exact (bisim _ _ (inputs time) (hRel time)).1

theorem ExactCodec.roundtrip_exact {α σ : Type} (codec : ExactCodec α σ)
    (value : α) (suffix : List UInt8) :
    (codec.decodeCosted ((codec.encodeCosted value).val ++ suffix)).val = some (value, suffix) := by
  rw [codec.encodeMatches, codec.decodeMatches]
  exact codec.exact.lawful value suffix

theorem ExactCodec.canonical_exact {α σ : Type} (codec : ExactCodec α σ)
    (bytes : List UInt8) (value : α) (rest : List UInt8)
    (decoded : (codec.decodeCosted bytes).val = some (value, rest)) :
    bytes = (codec.encodeCosted value).val ++ rest := by
  rw [codec.decodeMatches] at decoded
  rw [codec.encodeMatches]
  exact codec.exact.canonical bytes value rest decoded

theorem ExactCodec.decode_encoded_within {α σ : Type} (codec : ExactCodec α σ)
    (κ : CostsOf σ) (value : α) :
    (codec.decodeCosted (codec.encodeCosted value).val).Within κ (codec.decodeWork κ) :=
  codec.decodeWithin κ (codec.encodeCosted value).val

def ExactCodec.pair {α β σ : Type} (first : ExactCodec α σ) (second : ExactCodec β σ)
    (appendCost : CostsOf σ → Nat)
    (appendOp : List UInt8 → List UInt8 → CostedWith σ (List UInt8))
    (appendMatches : ∀ xs ys, (appendOp xs ys).val = xs ++ ys)
    (appendWithin : ∀ κ xs ys, xs.length ≤ first.budget.maxBytes →
      ys.length ≤ second.budget.maxBytes → (appendOp xs ys).Within κ (appendCost κ))
    (appendUnitBound : appendCost (fun _ => 1) ≤ first.budget.maxBytes + second.budget.maxBytes) :
    ExactCodec (α × β) σ where
  format := first.format.pair second.format
  exact := Format.pair_exact first.exact second.exact
  budget :=
    { maxBytes := first.budget.maxBytes + second.budget.maxBytes
      encodeWorkBound := first.budget.encodeWorkBound + second.budget.encodeWorkBound +
        (first.budget.maxBytes + second.budget.maxBytes)
      decodeWorkBound := first.budget.decodeWorkBound + second.budget.decodeWorkBound
      memoryBoundBytes := first.budget.memoryBoundBytes + second.budget.memoryBoundBytes }
  encodedBounded pair := by
    simp only [Format.pair, List.length_append]
    exact Nat.add_le_add (first.encodedBounded pair.1) (second.encodedBounded pair.2)
  encodeCosted pair :=
    first.encodeCosted pair.1 >>= fun leftBytes =>
      second.encodeCosted pair.2 >>= fun rightBytes =>
        appendOp leftBytes rightBytes
  decodeCosted bytes :=
    first.decodeCosted bytes >>= fun
      | none => CostedWith.pure none
      | some (a, rest) =>
        second.decodeCosted rest >>= fun
          | none => CostedWith.pure none
          | some (b, tail) => CostedWith.pure (some ((a, b), tail))
  encodeMatches pair := by
    simp only [CostedWith.bind_val, first.encodeMatches, second.encodeMatches, appendMatches]
    rfl
  decodeMatches bytes := by
    simp only [CostedWith.bind_val, first.decodeMatches, Format.pair]
    cases h₁ : first.format.decode bytes with
    | none => simp [CostedWith.pure_val]
    | some pair₁ =>
      simp only [CostedWith.bind_val, second.decodeMatches]
      cases h₂ : second.format.decode pair₁.2 with
      | none => simp [h₂, CostedWith.pure_val]
      | some pair₂ => simp [h₂, CostedWith.pure_val]
  encodeWork κ := first.encodeWork κ + (second.encodeWork κ + appendCost κ)
  decodeWork κ := first.decodeWork κ + (second.decodeWork κ + 0)
  encodeWithin κ pair := by
    refine CostedWith.bind_within (first.encodeWithin κ pair.1) ?_
    refine CostedWith.bind_within (second.encodeWithin κ pair.2) ?_
    rw [first.encodeMatches, second.encodeMatches]
    exact appendWithin κ _ _ (first.encodedBounded pair.1) (second.encodedBounded pair.2)
  decodeWithin κ bytes := by
    refine CostedWith.bind_within (first.decodeWithin κ bytes) ?_
    cases (first.decodeCosted bytes).val with
    | none =>
      exact (CostedWith.pure_within none κ).mono (Nat.zero_le _)
    | some pair₁ =>
      refine CostedWith.bind_within (second.decodeWithin κ pair₁.2) ?_
      cases (second.decodeCosted pair₁.2).val with
      | none => exact CostedWith.pure_within none κ
      | some pair₂ => exact CostedWith.pure_within (some ((pair₁.1, pair₂.1), pair₂.2)) κ
  encodeUnitBound := by
    have h1 := first.encodeUnitBound
    have h2 := second.encodeUnitBound
    dsimp only
    omega
  decodeUnitBound := by
    have h1 := first.decodeUnitBound
    have h2 := second.decodeUnitBound
    dsimp only
    omega

end AcornVerif.CompositionLaws
