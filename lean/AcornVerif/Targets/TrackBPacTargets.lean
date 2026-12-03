module

public import AcornVerif.Targets.RLComparators
public import AcornContractsVerif.Targets.TrackBRung
public import AcornContractsVerif.Targets.TrackBRungWitnesses

@[expose] public section

namespace AcornVerif.Targets.TrackBPacTargets
open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung AcornVerif.Targets.RLComparators

def pacTrapLen (δ : ℚ) : ℕ :=
  Nat.log 2 δ.den + 1

theorem pacTrapLen_pos (δ : ℚ) : 0 < pacTrapLen δ :=
  Nat.succ_pos _

private theorem inv_two_pow_pacTrapLen_le {δ : ℚ} (hPos : 0 < δ) :
    (1 : ℚ) / ((2 ^ pacTrapLen δ : ℕ) : ℚ) ≤ δ := by
  have hDenLt : δ.den < 2 ^ pacTrapLen δ :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) δ.den
  have hDenPosQ : (0 : ℚ) < (δ.den : ℚ) := Nat.cast_pos.mpr δ.den_pos
  have hDenLeQ : (δ.den : ℚ) ≤ ((2 ^ pacTrapLen δ : ℕ) : ℚ) :=
    Nat.cast_le.mpr (Nat.le_of_lt hDenLt)
  have hPowPosQ : (0 : ℚ) < ((2 ^ pacTrapLen δ : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hNumPos : (0 : ℤ) < δ.num := Rat.num_pos.mpr hPos
  have hOneLeNum : (1 : ℚ) ≤ (δ.num : ℚ) := by
    have h1 : (1 : ℤ) ≤ δ.num := by omega
    exact_mod_cast h1
  have hStep1 : (1 : ℚ) / ((2 ^ pacTrapLen δ : ℕ) : ℚ) ≤ (1 : ℚ) / (δ.den : ℚ) := by
    rw [div_le_div_iff₀ hPowPosQ hDenPosQ]
    simpa using hDenLeQ
  calc (1 : ℚ) / ((2 ^ pacTrapLen δ : ℕ) : ℚ)
      ≤ (1 : ℚ) / (δ.den : ℚ) := hStep1
    _ ≤ (δ.num : ℚ) / (δ.den : ℚ) := div_le_div_of_nonneg_right hOneLeNum (le_of_lt hDenPosQ)
    _ = δ := Rat.num_div_den δ

private theorem testBit_xor_iff_eq {k a b : ℕ} (ha : a < 2 ^ k) (flip : Bool) :
    (∀ j < k, (if flip then !(a.testBit j) else a.testBit j) = b.testBit j) ↔
      a = if flip then (b % 2 ^ k) ^^^ (2 ^ k - 1) else b % 2 ^ k := by
  have hModLt : b % 2 ^ k < 2 ^ k := Nat.mod_lt b (Nat.two_pow_pos k)
  have hMaskLt : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos k) Nat.zero_lt_one
  have hXorLt : (b % 2 ^ k) ^^^ (2 ^ k - 1) < 2 ^ k := Nat.xor_lt_two_pow hModLt hMaskLt
  cases flip
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hBits
      refine Nat.eq_of_testBit_eq fun j => ?_
      by_cases hj : j < k
      · rw [hBits j hj, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
      · have hGe : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hj)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hGe),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hModLt hGe)]
    · intro hEq j hj
      rw [hEq, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
  · simp only [↓reduceIte]
    constructor
    · intro hBits
      refine Nat.eq_of_testBit_eq fun j => ?_
      by_cases hj : j < k
      · rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
          decide_eq_true hj, Bool.true_and, Bool.xor_true]
        have hJ := hBits j hj
        rw [← hJ]
        cases a.testBit j <;> rfl
      · have hGe : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hj)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hGe),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hXorLt hGe)]
    · intro hEq j hj
      rw [hEq, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
        decide_eq_true hj, Bool.true_and, Bool.xor_true, Bool.not_not]

def pacBitsNat (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * pacBitsNat (fun j => f (j + 1)) n + if f 0 then 1 else 0

theorem pacBitsNat_testBit (f : ℕ → Bool) :
    ∀ (n j : ℕ), j < n → (pacBitsNat f n).testBit j = f j
  | 0, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | n + 1, 0, _ => by
    cases h0 : f 0 <;> simp [pacBitsNat, h0, Nat.testBit_zero]
  | n + 1, j + 1, hj => by
    cases h0 : f 0
    · simp only [pacBitsNat, h0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)]
      exact pacBitsNat_testBit (fun i => f (i + 1)) n j (Nat.lt_of_succ_lt_succ hj)
    · simp only [pacBitsNat, h0, ↓reduceIte, Nat.testBit_succ]
      have hDiv : (2 * pacBitsNat (fun i => f (i + 1)) n + 1) / 2 =
          pacBitsNat (fun i => f (i + 1)) n := by omega
      rw [hDiv]
      exact pacBitsNat_testBit (fun i => f (i + 1)) n j (Nat.lt_of_succ_lt_succ hj)

def pacQuietPercept : PolyPercept perceivingPolyInterface :=
  mkTokenPercept perceivingHasTok perceivingTok0 .zero

def pacHitPercept : PolyPercept perceivingPolyInterface :=
  mkTokenPercept perceivingHasTok perceivingTok1 .zero

def pacTrapWorld (idx : Option ℕ × ℕ) : PolyWorld perceivingPolyInterface where
  State := ℕ × Bool
  step s a := (s.1 + 1, s.2 && decide ((a.val == 1) = idx.2.testBit s.1))
  percept s := if idx.1 = some s.1 then pacHitPercept else pacQuietPercept

abbrev pacTrapClass : PolyWorldClass perceivingPolyInterface where
  Index := Option ℕ × ℕ
  world idx := pacTrapWorld idx
  start _ := (0, true)

theorem pacTrapWorld_inj {i₁ i₂ : Option ℕ × ℕ}
    (hw : pacTrapWorld i₁ = pacTrapWorld i₂) : i₁ = i₂ := by
  rcases i₁ with ⟨c1, tr1⟩
  rcases i₂ with ⟨c2, tr2⟩
  have hStep := eq_of_heq (PolyWorld.mk.inj hw).2.1
  have hPercept := eq_of_heq (PolyWorld.mk.inj hw).2.2
  have hTrEq : tr1 = tr2 := by
    refine Nat.eq_of_testBit_eq fun t => ?_
    have hEv := congrArg Prod.snd (congrFun (congrFun hStep (t, true)) ⟨1, by decide⟩)
    cases hb1 : tr1.testBit t <;> cases hb2 : tr2.testBit t
    · rfl
    · exfalso; simp [hb1, hb2] at hEv
    · exfalso; simp [hb1, hb2] at hEv
    · rfl
  have hCEq : c1 = c2 := by
    have hTokEq : ∀ t, (if c1 = some t then perceivingTok1 else perceivingTok0) =
        (if c2 = some t then perceivingTok1 else perceivingTok0) := by
      intro t
      have hP := congrArg (fun p : PolyPercept perceivingPolyInterface => p.obs.tokens)
        (congrFun hPercept (t, true))
      by_cases h1 : c1 = some t <;> by_cases h2 : c2 = some t
      · simp [h1, h2]
      · have hList : [perceivingTok1] = [perceivingTok0] := by
          simpa [pacTrapWorld, h1, h2, pacHitPercept, pacQuietPercept, mkTokenPercept] using hP
        simpa [h1, h2] using (List.cons.inj hList).1
      · have hList : [perceivingTok0] = [perceivingTok1] := by
          simpa [pacTrapWorld, h1, h2, pacHitPercept, pacQuietPercept, mkTokenPercept] using hP
        simpa [h1, h2] using (List.cons.inj hList).1
      · simp [h1, h2]
    cases c1 with
    | none =>
      cases c2 with
      | none => rfl
      | some b =>
        have hEv : perceivingTok0 = perceivingTok1 := by simpa using hTokEq b
        exact False.elim (perceivingToks_ne hEv)
    | some a =>
      cases c2 with
      | none =>
        have hEv : perceivingTok1 = perceivingTok0 := by simpa using hTokEq a
        exact False.elim (perceivingToks_ne hEv.symm)
      | some b =>
        by_cases hab : a = b
        · rw [hab]
        · have hba : b ≠ a := Ne.symm hab
          have hEv : perceivingTok1 = perceivingTok0 := by simpa [hba] using hTokEq a
          exact False.elim (perceivingToks_ne hEv.symm)
  exact Prod.ext hCEq hTrEq

def pacTrapGoal (δ : ℚ) (idx : Option ℕ × ℕ)
    (tr : ℕ → (pacTrapWorld idx).State × PolyAction perceivingPolyInterface) : Prop :=
  (tr (pacTrapLen δ)).1.2 = false ∧
  ((tr (pacTrapLen δ + 3)).2 = (tr (pacTrapLen δ)).2 ↔ idx.1 ≠ some (pacTrapLen δ + 1))

def pacTrapFormat (k : ℕ) : Format (Fin (k + 4) × Bool × Option SensorWord) :=
  (Format.fin (k + 4) (k + 4)).pair (Format.bool.pair sensorWordFormat.option)

def pacTrapFormat_boundedExact (k : ℕ) : (pacTrapFormat k).BoundedExact :=
  Format.pair_boundedExact
    (Format.fin_boundedExact (k + 4) (k + 4)
      (Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_left (by decide : 2 ≤ 256) (k + 4)))))
    (Format.pair_boundedExact Format.bool_boundedExact
      (Format.option_boundedExact sensorWordFormat_boundedExact))

def pacTrapBounds (k : ℕ) : CodecResourceBounds :=
  (pacTrapFormat_boundedExact k).bounds

theorem pacTrapBounds_maxBytes (k : ℕ) : (pacTrapBounds k).maxBytes = k + 22 := by
  simp only [pacTrapBounds, pacTrapFormat_boundedExact, Format.pair_boundedExact,
    Format.fin_boundedExact, Format.bool_boundedExact, Format.option_boundedExact,
    sensorWordFormat_boundedExact, Format.map_boundedExact, Format.ofCodecBounded,
    u64Codec_boundedCanonical, CodecResourceBounds.pair, CodecResourceBounds.wrap,
    CodecResourceBounds.fixedBytes, CodecResourceBounds.taggedOption]

theorem pacConstWithin (δ : ℚ) :
    PolyCodecWithin perceivingConstAgent0
      (pacTrapBounds (pacTrapLen δ)).maxBytes
      (pacTrapBounds (pacTrapLen δ)).maxEncodeSteps
      (pacTrapBounds (pacTrapLen δ)).maxDecodeSteps
      (pacTrapBounds (pacTrapLen δ)).maxHeapBytes := by
  have hBytes := pacTrapBounds_maxBytes (pacTrapLen δ)
  have hEnc := (pacTrapBounds (pacTrapLen δ)).encodeNonTrivial
  have hDec := (pacTrapBounds (pacTrapLen δ)).decodeNonTrivial
  have hU1 : unitExactCodec.budget.encodeWorkBound = 1 := rfl
  have hU2 : unitExactCodec.budget.decodeWorkBound = 1 := rfl
  exact ⟨Unit, unitExactCodec, Nat.zero_le _, by omega, by omega, Nat.zero_le _, le_rfl⟩

def trackBPacHighProbSpec : TrackBPacHighProbSpec perceivingPolyInterface where
  scope := .monolithicTrackB
  family := pacTrapClass
  horizon := fun δ => pacTrapLen δ + 3
  Goal := pacTrapGoal
  withinHorizon := fun δ _ tr₁ tr₂ hEq hG => by
    dsimp only [pacTrapGoal] at hG ⊢
    rw [← hEq (pacTrapLen δ) (by omega), ← hEq (pacTrapLen δ + 3) le_rfl]
    exact hG
  sameWorld := fun δ first second hw _ _ hG => by
    have hEq := pacTrapWorld_inj hw
    subst hEq
    exact hG
  maxFailBound := (1 : ℚ) / 4
  maxFailBoundPos := quarter_bounds.1
  maxFailBoundLtOne := quarter_bounds.2.2
  Seed := fun δ => Fin (2 ^ pacTrapLen δ)
  dist := fun δ _ _ => uniformFinDist (2 ^ pacTrapLen δ) (Nat.two_pow_pos (pacTrapLen δ))
  maxBytes := fun δ => (pacTrapBounds (pacTrapLen δ)).maxBytes
  maxEncodeWork := fun δ => (pacTrapBounds (pacTrapLen δ)).maxEncodeSteps
  maxDecodeWork := fun δ => (pacTrapBounds (pacTrapLen δ)).maxDecodeSteps
  maxMemoryBytes := fun δ => (pacTrapBounds (pacTrapLen δ)).maxHeapBytes
  maxWorkPerStep := fun δ => pacTrapLen δ + 16
  cutoff := pacTrapLen
  freezeWindow := fun _ => 0
  cutoffPos := fun δ _ _ => pacTrapLen_pos δ
  beforeHorizon := fun δ _ _ => by omega
  requirePerceiving := true
  publicSolvers := fun δ =>
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => perceivingConstAgent0
      within := fun _ _ => pacConstWithin δ }
  constituents :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  naiveWiring := fun δ =>
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => perceivingConstAgent0
      within := fun _ _ => pacConstWithin δ }

def trackB_pacHighProb_witness : Prop :=
  ∃ candidate : ∀ δ, TrackBCandidate (trackBPacHighProbSpec.Seed δ) perceivingPolyInterface,
    TrackBPacHighProbStatement trackBPacHighProbSpec candidate

def pacTrapLearner (k : ℕ) (seed : Fin (2 ^ k)) : PolyAgent perceivingPolyInterface where
  Memory := Fin (k + 4) × Bool × Option SensorWord
  initial := (⟨0, Nat.zero_lt_succ _⟩, false, none)
  act m percept :=
    let step := m.1
    let flag := m.2.1
    let prevTok := m.2.2
    let nextStep : Fin (k + 4) :=
      if h : step.val + 1 < k + 4 then ⟨step.val + 1, h⟩ else step
    let tok := percept.obs.tokens.head?
    let nextFlag : Bool :=
      if step.val = k + 1 then tok != prevTok
      else if step.val = k + 2 then flag && (tok != prevTok)
      else flag
    let nextTok : Option SensorWord :=
      if step.val = k ∨ step.val = k + 1 then tok else prevTok
    let chosen : PolyAction perceivingPolyInterface :=
      if step.val < k then
        ⟨if seed.val.testBit step.val then 1 else 0,
          by cases seed.val.testBit step.val <;> decide⟩
      else if step.val = k + 3 then
        ⟨if flag then 1 else 0, by cases flag <;> decide⟩
      else ⟨0, by decide⟩
    (chooseLegal percept.available chosen, (nextStep, nextFlag, nextTok))
  legal _ percept := chooseLegal_allowed percept.available _

def pacTrapCodec (k : ℕ) : ExactCodec (Fin (k + 4) × Bool × Option SensorWord) Unit :=
  exactCodecOfBounded (pacTrapFormat_boundedExact k)

private theorem pacTrapWorld_state_fst (idx : Option ℕ × ℕ)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface) (agent : PolyAgent perceivingPolyInterface) :
    ∀ t : ℕ,
      (PolyKernel.stateAt (permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx)))
        agent (0, true) t).1 = t
  | 0 => rfl
  | t + 1 => by
    change (PolyKernel.stateAt (permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx)))
      agent (0, true) t).1 + 1 = t + 1
    rw [pacTrapWorld_state_fst idx π σ agent t]

private theorem pacTrapWorld_percept_eq (idx : Option ℕ × ℕ)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface) (agent : PolyAgent perceivingPolyInterface)
    (t : ℕ) :
    PolyKernel.perceptAt (permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx)))
        agent (0, true) t =
      permutePolyPercept π (relabelPolyPercept σ
        (if idx.1 = some t then pacHitPercept else pacQuietPercept)) := by
  change permutePolyPercept π (relabelPolyPercept σ
    (if idx.1 = some (PolyKernel.stateAt
        (permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx)))
        agent (0, true) t).1
      then pacHitPercept else pacQuietPercept)) = _
  rw [pacTrapWorld_state_fst idx π σ agent t]

private theorem pacTrapLearner_step (k : ℕ) (seed : Fin (2 ^ k)) (idx : Option ℕ × ℕ)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface) : ∀ (t : ℕ) (_ht : t ≤ k + 3),
    (PolyKernel.memoryAt (permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx)))
      (pacTrapLearner k seed) (0, true) t).1 = ⟨t, by omega⟩
  | 0, _ => rfl
  | t + 1, ht => by
    let w := permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx))
    have ih : (PolyKernel.memoryAt w (pacTrapLearner k seed) (0, true) t).1 = ⟨t, by omega⟩ :=
      pacTrapLearner_step k seed idx π σ t (by omega)
    change (if h : (PolyKernel.memoryAt w (pacTrapLearner k seed) (0, true) t).1.val + 1 < k + 4
        then ⟨(PolyKernel.memoryAt w (pacTrapLearner k seed) (0, true) t).1.val + 1, h⟩
      else (PolyKernel.memoryAt w (pacTrapLearner k seed) (0, true) t).1) = ⟨t + 1, by omega⟩
    rw [ih]
    simp [show t + 1 < k + 4 by omega]

private theorem pacTrapLearner_flag_at_horizon (k : ℕ) (seed : Fin (2 ^ k)) (idx : Option ℕ × ℕ)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface) :
    (PolyKernel.memoryAt (permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx)))
      (pacTrapLearner k seed) (0, true) (k + 3)).2.1 = decide (idx.1 = some (k + 1)) := by
  let w := permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx))
  let a := pacTrapLearner k seed
  let tokOf : ℕ → Option SensorWord := fun t =>
    some (relabelSensorWord σ (if idx.1 = some t then perceivingTok1 else perceivingTok0))
  have hHeadAt : ∀ t, (PolyKernel.perceptAt w a (0, true) t).obs.tokens.head? = tokOf t := by
    intro t
    rw [pacTrapWorld_percept_eq]
    by_cases hC : idx.1 = some t
    · simp [hC, tokOf, pacHitPercept, permutePolyPercept, relabelPolyPercept,
        relabelStructuredObs, relabelTokens_singleton, mkTokenPercept]
    · simp [hC, tokOf, pacQuietPercept, permutePolyPercept, relabelPolyPercept,
        relabelStructuredObs, relabelTokens_singleton, mkTokenPercept]
  have hS0 := pacTrapLearner_step k seed idx π σ k (by omega)
  have hS1 := pacTrapLearner_step k seed idx π σ (k + 1) (by omega)
  have hS2 := pacTrapLearner_step k seed idx π σ (k + 2) (by omega)
  have hTokK1 : (PolyKernel.memoryAt w a (0, true) (k + 1)).2.2 = tokOf k := by
    change (if (PolyKernel.memoryAt w a (0, true) k).1.val = k ∨
          (PolyKernel.memoryAt w a (0, true) k).1.val = k + 1 then
        (PolyKernel.perceptAt w a (0, true) k).obs.tokens.head? else _) = _
    rw [hS0, hHeadAt k]
    simp
  have hFlagK2 : (PolyKernel.memoryAt w a (0, true) (k + 2)).2.1 =
      (tokOf (k + 1) != tokOf k) := by
    change (if (PolyKernel.memoryAt w a (0, true) (k + 1)).1.val = k + 1 then
        ((PolyKernel.perceptAt w a (0, true) (k + 1)).obs.tokens.head? !=
          (PolyKernel.memoryAt w a (0, true) (k + 1)).2.2) else _) = _
    rw [hS1, hTokK1, hHeadAt (k + 1)]
    simp
  have hTokK2 : (PolyKernel.memoryAt w a (0, true) (k + 2)).2.2 = tokOf (k + 1) := by
    change (if (PolyKernel.memoryAt w a (0, true) (k + 1)).1.val = k ∨
          (PolyKernel.memoryAt w a (0, true) (k + 1)).1.val = k + 1 then
        (PolyKernel.perceptAt w a (0, true) (k + 1)).obs.tokens.head? else _) = _
    rw [hS1, hHeadAt (k + 1)]
    simp
  have hFlagK3 : (PolyKernel.memoryAt w a (0, true) (k + 3)).2.1 =
      ((tokOf (k + 1) != tokOf k) && (tokOf (k + 2) != tokOf (k + 1))) := by
    change (if (PolyKernel.memoryAt w a (0, true) (k + 2)).1.val = k + 1 then _
      else if (PolyKernel.memoryAt w a (0, true) (k + 2)).1.val = k + 2 then
        ((PolyKernel.memoryAt w a (0, true) (k + 2)).2.1 &&
          ((PolyKernel.perceptAt w a (0, true) (k + 2)).obs.tokens.head? !=
            (PolyKernel.memoryAt w a (0, true) (k + 2)).2.2)) else _) = _
    rw [hS2, hFlagK2, hTokK2, hHeadAt (k + 2)]
    simp
  rw [hFlagK3]
  have hRelNe : relabelSensorWord σ perceivingTok1 ≠ relabelSensorWord σ perceivingTok0 :=
    fun hEq => perceivingToks_ne (relabelSensorWord_injective σ hEq).symm
  have hNe10 : (some (relabelSensorWord σ perceivingTok1) !=
      some (relabelSensorWord σ perceivingTok0)) = true := by simp [bne, hRelNe]
  have hNe01 : (some (relabelSensorWord σ perceivingTok0) !=
      some (relabelSensorWord σ perceivingTok1)) = true := by simp [bne, Ne.symm hRelNe]
  by_cases h1 : idx.1 = some (k + 1)
  · simp [tokOf, h1, hNe10, hNe01]
  · by_cases h0 : idx.1 = some k
    · have h2 : idx.1 ≠ some (k + 2) := fun hEq => by
        have := Option.some.inj (h0.symm.trans hEq); omega
      simp [tokOf, h1, h2]
    · simp [tokOf, h1, h0]

private theorem pacTrapLearner_act_fst (k : ℕ) (seed : Fin (2 ^ k))
    (m : (pacTrapLearner k seed).Memory)
    (percept : PolyPercept perceivingPolyInterface) :
    ((pacTrapLearner k seed).act m percept).1 =
      chooseLegal percept.available
        (if m.1.val < k then
          ⟨if seed.val.testBit m.1.val then 1 else 0,
            by cases seed.val.testBit m.1.val <;> decide⟩
        else if m.1.val = k + 3 then
          ⟨if m.2.1 then 1 else 0, by cases m.2.1 <;> decide⟩
        else ⟨0, by decide⟩) := rfl

private theorem pacTrapLearner_action_eq (k : ℕ) (seed : Fin (2 ^ k)) (idx : Option ℕ × ℕ)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface) :
    (∀ t < k,
      PolyKernel.actionAt (permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx)))
        (pacTrapLearner k seed) (0, true) t =
        ⟨if seed.val.testBit t then 1 else 0, by cases seed.val.testBit t <;> decide⟩) ∧
    PolyKernel.actionAt (permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx)))
      (pacTrapLearner k seed) (0, true) k = ⟨0, by decide⟩ ∧
    PolyKernel.actionAt (permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx)))
      (pacTrapLearner k seed) (0, true) (k + 3) =
      ⟨if decide (idx.1 = some (k + 1)) then 1 else 0,
        by cases decide (idx.1 = some (k + 1)) <;> decide⟩ := by
  let w := permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx))
  let s0 : w.State := (0, true)
  let a := pacTrapLearner k seed
  have hAvail : ∀ t, (PolyKernel.perceptAt w a s0 t).available =
      ActionMask.all perceivingPolyInterface.maxActions := by
    intro t
    change (PolyKernel.perceptAt w a (0, true) t).available = _
    rw [pacTrapWorld_percept_eq]
    by_cases hC : idx.1 = some t
    · simp [hC, pacHitPercept, permutePolyPercept, relabelPolyPercept, mkTokenPercept,
        permuteActionMask_all]
    · simp [hC, pacQuietPercept, permutePolyPercept, relabelPolyPercept, mkTokenPercept,
        permuteActionMask_all]
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have hSt := pacTrapLearner_step k seed idx π σ t (by omega)
    refine Eq.trans (pacTrapLearner_act_fst k seed
      (PolyKernel.memoryAt w a s0 t) (PolyKernel.perceptAt w a s0 t)) ?_
    rw [hSt, hAvail t, chooseLegal_all]
    simp [ht]
  · have hSt := pacTrapLearner_step k seed idx π σ k (by omega)
    refine Eq.trans (pacTrapLearner_act_fst k seed
      (PolyKernel.memoryAt w a s0 k) (PolyKernel.perceptAt w a s0 k)) ?_
    rw [hSt, hAvail k, chooseLegal_all]
    simp
  · have hSt := pacTrapLearner_step k seed idx π σ (k + 3) le_rfl
    have hFl := pacTrapLearner_flag_at_horizon k seed idx π σ
    refine Eq.trans (pacTrapLearner_act_fst k seed
      (PolyKernel.memoryAt w a s0 (k + 3)) (PolyKernel.perceptAt w a s0 (k + 3))) ?_
    rw [hSt, hFl, hAvail (k + 3), chooseLegal_all]
    simp [show ¬ k + 3 < k by omega]

private theorem pacTrapLearner_trapState (k : ℕ) (seed : Fin (2 ^ k)) (idx : Option ℕ × ℕ)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface) (flip : Bool)
    (hFlip0 : (π.invFun ⟨0, by decide⟩).val = if flip then 1 else 0)
    (hFlip1 : (π.invFun ⟨1, by decide⟩).val = if flip then 0 else 1) :
    ∀ (t : ℕ) (_ht : t ≤ k),
      (PolyKernel.stateAt (permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx)))
        (pacTrapLearner k seed) (0, true) t).2 = true ↔
      ∀ j < t, (if flip then !(seed.val.testBit j) else seed.val.testBit j) = idx.2.testBit j
  | 0, _ => ⟨fun _ _ hj => False.elim (Nat.not_lt_zero _ hj), fun _ => rfl⟩
  | t + 1, ht => by
    let w := permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx))
    let a := pacTrapLearner k seed
    have ih := pacTrapLearner_trapState k seed idx π σ flip hFlip0 hFlip1 t (by omega)
    have hFst := pacTrapWorld_state_fst idx π σ a t
    have hAct := (pacTrapLearner_action_eq k seed idx π σ).1 t (by omega)
    change ((PolyKernel.stateAt w a (0, true) t).2 &&
      decide (((π.invFun (PolyKernel.actionAt w a (0, true) t)).val == 1) =
        idx.2.testBit (PolyKernel.stateAt w a (0, true) t).1)) = true ↔ _
    rw [hAct, hFst, Bool.and_eq_true, ih, decide_eq_true_eq]
    have hBitVal :
        ((π.invFun ⟨if seed.val.testBit t then 1 else 0,
            by cases seed.val.testBit t <;> decide⟩).val == 1) =
          if flip then !(seed.val.testBit t) else seed.val.testBit t := by
      cases seed.val.testBit t <;> cases flip <;> simp [hFlip0, hFlip1]
    rw [hBitVal]
    constructor
    · rintro ⟨hPrev, hCurr⟩ j hj
      by_cases hEq : j = t
      · rw [hEq]; exact hCurr
      · exact hPrev j (by omega)
    · intro hAll
      exact ⟨fun j hj => hAll j (by omega), hAll t (Nat.lt_succ_self t)⟩

def trackBPacCandidate :
    ∀ δ, TrackBCandidate (trackBPacHighProbSpec.Seed δ) perceivingPolyInterface := fun δ =>
  { seeded := ⟨fun s => pacTrapLearner (pacTrapLen δ) s⟩
    costSite := Unit
    codec := fun _ => pacTrapCodec (pacTrapLen δ)
    actCosted := fun s mem percept =>
      chargeWork (pacTrapLen δ + 8) ((pacTrapLearner (pacTrapLen δ) s).act mem percept)
    actMatches := fun s mem percept =>
      chargeWork_val (pacTrapLen δ + 8) ((pacTrapLearner (pacTrapLen δ) s).act mem percept)
    stepWork := fun _ κ => (pacTrapLen δ + 8) * κ ()
    stepWithin := fun s κ mem percept =>
      chargeWork_within (pacTrapLen δ + 8)
        ((pacTrapLearner (pacTrapLen δ) s).act mem percept) κ }

theorem trackB_pacHighProb_witness_inhabited : trackB_pacHighProb_witness := by
  have hConstFree : PolyExperienceFree perceivingConstAgent0 := ⟨id, fun _ _ => rfl⟩
  have hJointFailIff : ∀ (δ : ℚ)
      (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
      (σ : PolyObsRelabel perceivingPolyInterface) (idx : Option ℕ × ℕ) (flip : Bool),
      (π.invFun ⟨0, by decide⟩).val = (if flip then 1 else 0) →
      (π.invFun ⟨1, by decide⟩).val = (if flip then 0 else 1) →
      ∀ (s : Fin (2 ^ pacTrapLen δ)),
        ¬ pacTrapGoal δ idx (fun t =>
          (PolyKernel.stateAt (permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx)))
              (pacTrapLearner (pacTrapLen δ) s) (0, true) t,
           π.invFun (PolyKernel.actionAt
              (permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx)))
              (pacTrapLearner (pacTrapLen δ) s) (0, true) t))) ↔
        s = ⟨if flip then (idx.2 % 2 ^ pacTrapLen δ) ^^^ (2 ^ pacTrapLen δ - 1)
              else idx.2 % 2 ^ pacTrapLen δ,
            by
              cases flip
              · exact Nat.mod_lt _ (Nat.two_pow_pos _)
              · exact Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _))
                  (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)⟩ := by
    intro δ π σ idx flip hF0 hF1 s
    let k := pacTrapLen δ
    have hActs := pacTrapLearner_action_eq k s idx π σ
    have hReadIff :
        (π.invFun (PolyKernel.actionAt
            (permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx)))
            (pacTrapLearner k s) (0, true) (k + 3)) =
          π.invFun (PolyKernel.actionAt
            (permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx)))
            (pacTrapLearner k s) (0, true) k)) ↔
        idx.1 ≠ some (k + 1) := by
      rw [hActs.2.1, hActs.2.2]
      have hInj : ∀ x y, π.invFun x = π.invFun y ↔ x = y := fun x y =>
        ⟨fun h => by have h2 := congrArg π.toFun h; rwa [π.right_inv x, π.right_inv y] at h2,
         fun h => congrArg π.invFun h⟩
      rw [hInj]
      by_cases hC : idx.1 = some (k + 1) <;> simp [hC]
    have hTrap := pacTrapLearner_trapState k s idx π σ flip hF0 hF1 k le_rfl
    have hXor := testBit_xor_iff_eq (k := k) (b := idx.2) s.isLt flip
    constructor
    · intro hFail
      have hNotF : (PolyKernel.stateAt
          (permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx)))
          (pacTrapLearner k s) (0, true) k).2 ≠ false := fun hF => hFail ⟨hF, hReadIff⟩
      have hTrue : (PolyKernel.stateAt
          (permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx)))
          (pacTrapLearner k s) (0, true) k).2 = true := by
        cases hB : (PolyKernel.stateAt
            (permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx)))
            (pacTrapLearner k s) (0, true) k).2
        · exact False.elim (hNotF hB)
        · rfl
      exact Fin.ext (hXor.mp (hTrap.mp hTrue))
    · intro hEq hMet
      have hTrue := hTrap.mpr (hXor.mpr (congrArg Fin.val hEq))
      have hFalse : (PolyKernel.stateAt
          (permutePolyWorld π (relabelPolyWorld σ (pacTrapWorld idx)))
          (pacTrapLearner k s) (0, true) k).2 = false := hMet.1
      rw [hTrue] at hFalse
      exact Bool.noConfusion hFalse
  have hRivalFailsPair : ∀ (δ : ℚ) (rival : PolyAgent perceivingPolyInterface),
      IsPolyActiveRival .monolithicTrackB pacTrapClass (trackBPacHighProbSpec.Within δ)
        (pacTrapLen δ) 0 true (trackBPacHighProbSpec.publicSolvers δ)
        trackBPacHighProbSpec.constituents (trackBPacHighProbSpec.naiveWiring δ) rival →
      ¬ pacTrapGoal δ (none, 0) (polyTraceOf (pacTrapWorld (none, 0)) rival (0, true)) ∨
      ¬ pacTrapGoal δ (some (pacTrapLen δ + 1), 0)
          (polyTraceOf (pacTrapWorld (some (pacTrapLen δ + 1), 0)) rival (0, true)) := by
    intro δ rival hRiv
    let k := pacTrapLen δ
    let w0 := pacTrapWorld (none, 0)
    let w1 := pacTrapWorld (some (k + 1), 0)
    have hStateFst : ∀ (idx : Option ℕ × ℕ) (a : PolyAgent perceivingPolyInterface) (t : ℕ),
        (PolyKernel.stateAt (pacTrapWorld idx) a (0, true) t).1 = t := by
      intro idx a t
      induction t with
      | zero => rfl
      | succ t ih =>
        change (PolyKernel.stateAt (pacTrapWorld idx) a (0, true) t).1 + 1 = t + 1
        rw [ih]
    have hPerAt : ∀ (idx : Option ℕ × ℕ) (a : PolyAgent perceivingPolyInterface) (t : ℕ),
        PolyKernel.perceptAt (pacTrapWorld idx) a (0, true) t =
          if idx.1 = some t then pacHitPercept else pacQuietPercept := by
      intro idx a t
      change (if idx.1 = some (PolyKernel.stateAt (pacTrapWorld idx) a (0, true) t).1
        then pacHitPercept else pacQuietPercept) = _
      rw [hStateFst idx a t]
    have hPer0 : ∀ t, PolyKernel.perceptAt w0 rival (0, true) t = pacQuietPercept := fun t => by
      rw [hPerAt]; simp
    have hPer1 : ∀ t, t ≠ k + 1 → PolyKernel.perceptAt w1 rival (0, true) t = pacQuietPercept :=
      fun t hne => by
        rw [hPerAt]
        have hNeOpt : some (k + 1) ≠ some t := fun h => hne (Option.some.inj h).symm
        simp [hNeOpt]
    have hBothActEqFails :
        PolyKernel.actionAt w0 rival (0, true) k = PolyKernel.actionAt w1 rival (0, true) k →
        PolyKernel.actionAt w0 rival (0, true) (k + 3) =
          PolyKernel.actionAt w1 rival (0, true) (k + 3) →
        ¬ pacTrapGoal δ (none, 0) (polyTraceOf w0 rival (0, true)) ∨
        ¬ pacTrapGoal δ (some (k + 1), 0) (polyTraceOf w1 rival (0, true)) := by
      intro hEqK hEqH
      by_cases h0 : pacTrapGoal δ (none, 0) (polyTraceOf w0 rival (0, true))
      · right
        intro h1
        have hA0 : PolyKernel.actionAt w0 rival (0, true) (k + 3) =
            PolyKernel.actionAt w0 rival (0, true) k := h0.2.mpr (fun h => by cases h)
        have hA1 : PolyKernel.actionAt w1 rival (0, true) (k + 3) ≠
            PolyKernel.actionAt w1 rival (0, true) k := fun hEq => h1.2.mp hEq rfl
        exact hA1 (hEqH.symm.trans (hA0.trans hEqK))
      · exact Or.inl h0
    have hFreeEq : ∀ (a : PolyAgent perceivingPolyInterface), PolyExperienceFree a →
        PolyKernel.actionAt w0 a (0, true) k = PolyKernel.actionAt w1 a (0, true) k ∧
        PolyKernel.actionAt w0 a (0, true) (k + 3) =
          PolyKernel.actionAt w1 a (0, true) (k + 3) := by
      rintro a ⟨adv, hLaw⟩
      have hMemEq : ∀ t,
          PolyKernel.memoryAt w0 a (0, true) t = PolyKernel.memoryAt w1 a (0, true) t := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          change (a.act (PolyKernel.memoryAt w0 a (0, true) t) _).2 =
            (a.act (PolyKernel.memoryAt w1 a (0, true) t) _).2
          rw [hLaw, hLaw, ih]
      have hNeK : some (k + 1) ≠ some k := fun h => by have := Option.some.inj h; omega
      have hNeH : some (k + 1) ≠ some (k + 3) := fun h => by have := Option.some.inj h; omega
      constructor
      · change (a.act (PolyKernel.memoryAt w0 a (0, true) k)
            (PolyKernel.perceptAt w0 a (0, true) k)).1 =
          (a.act (PolyKernel.memoryAt w1 a (0, true) k)
            (PolyKernel.perceptAt w1 a (0, true) k)).1
        rw [hMemEq k, hPerAt, hPerAt]; simp [hNeK]
      · change (a.act (PolyKernel.memoryAt w0 a (0, true) (k + 3))
            (PolyKernel.perceptAt w0 a (0, true) (k + 3))).1 =
          (a.act (PolyKernel.memoryAt w1 a (0, true) (k + 3))
            (PolyKernel.perceptAt w1 a (0, true) (k + 3))).1
        rw [hMemEq (k + 3), hPerAt, hPerAt]; simp [hNeH]
    have hMemEqUpToK : ∀ t, t ≤ k →
        PolyKernel.memoryAt w0 rival (0, true) t = PolyKernel.memoryAt w1 rival (0, true) t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        change (rival.act (PolyKernel.memoryAt w0 rival (0, true) t)
            (PolyKernel.perceptAt w0 rival (0, true) t)).2 =
          (rival.act (PolyKernel.memoryAt w1 rival (0, true) t)
            (PolyKernel.perceptAt w1 rival (0, true) t)).2
        rw [ih (by omega), hPer0 t, hPer1 t (by omega)]
    have hActKEq :
        PolyKernel.actionAt w0 rival (0, true) k = PolyKernel.actionAt w1 rival (0, true) k := by
      change (rival.act (PolyKernel.memoryAt w0 rival (0, true) k)
          (PolyKernel.perceptAt w0 rival (0, true) k)).1 =
        (rival.act (PolyKernel.memoryAt w1 rival (0, true) k)
          (PolyKernel.perceptAt w1 rival (0, true) k)).1
      rw [hMemEqUpToK k le_rfl, hPer0 k, hPer1 k (by omega)]
    rcases hRiv with hFree | ⟨rule, hReact⟩ | ⟨_, shadow, hDriven, hTr⟩ | hExt |
        ⟨_, _, rfl⟩ | ⟨hScope, _⟩ | ⟨hScope, _⟩ | ⟨hScope, _⟩
    · exact hBothActEqFails (hFreeEq rival hFree).1 (hFreeEq rival hFree).2
    · refine hBothActEqFails hActKEq ?_
      change (rival.act _ (PolyKernel.perceptAt w0 rival (0, true) (k + 3))).1 =
        (rival.act _ (PolyKernel.perceptAt w1 rival (0, true) (k + 3))).1
      rw [hReact, hReact, hPer0 (k + 3), hPer1 (k + 3) (by omega)]
    · refine hBothActEqFails hActKEq ?_
      have hEqShadow :
          PolyKernel.actionAt w0 shadow (0, true) (k + 3) =
            PolyKernel.actionAt w1 shadow (0, true) (k + 3) := by
        let s00 : w0.State := (0, true)
        let s01 : w1.State := (0, true)
        change PolyKernel.actionAt w0 shadow s00 (k + 3) =
          PolyKernel.actionAt w1 shadow s01 (k + 3)
        rw [PolyKernel.actionAt_response, PolyKernel.actionAt_response]
        refine hDriven _ _ (k + 3) fun t _ => ?_
        change (PolyKernel.perceptAt w0 shadow (0, true) t).reward =
            (PolyKernel.perceptAt w1 shadow (0, true) t).reward ∧
          (PolyKernel.perceptAt w0 shadow (0, true) t).available =
            (PolyKernel.perceptAt w1 shadow (0, true) t).available ∧
          (PolyKernel.perceptAt w0 shadow (0, true) t).signals =
            (PolyKernel.perceptAt w1 shadow (0, true) t).signals
        rw [hPerAt, hPerAt]
        by_cases hC : some (k + 1) = some t <;>
          simp [hC, pacHitPercept, pacQuietPercept, mkTokenPercept]
      exact (hTr (none, 0) (k + 3)).2.trans (hEqShadow.trans (hTr (some (k + 1), 0) (k + 3)).2.symm)
    · obtain ⟨w, hw, hFroz⟩ := hExt.freezesWithWindowOnClass pacTrapClass
      have hW0 : w = 0 := Nat.eq_zero_of_le_zero hw
      subst hW0
      refine hBothActEqFails hActKEq ?_
      refine (hFroz (none, 0)).actionAt_eq_of_recent_eq (later := 3) (hMemEqUpToK k le_rfl)
        fun j hle hwin => ?_
      have hj : j = 3 := by omega
      subst hj
      change PolyKernel.perceptAt w0 rival (0, true) (k + 3) =
        PolyKernel.perceptAt w1 rival (0, true) (k + 3)
      rw [hPer0 (k + 3), hPer1 (k + 3) (by omega)]
    · exact hBothActEqFails (hFreeEq perceivingConstAgent0 hConstFree).1
        (hFreeEq perceivingConstAgent0 hConstFree).2
    · exact Frame2Scope.noConfusion hScope
    · exact Frame2Scope.noConfusion hScope
    · exact Frame2Scope.noConfusion hScope
  refine ⟨trackBPacCandidate, TrackBPacHighProbStatement.ofAtDelta fun δ hPos hLe => ?_⟩
  have hLtHalf : δ < (1 : ℚ) / 2 := lt_of_le_of_lt hLe quarter_bounds.2.1
  have hJoint : PolyJointRelabelHighProbInvariant (trackBPacHighProbSpec.highProbSpec δ hPos hLe)
      (trackBPacCandidate δ).seeded := by
    intro π σ idx
    let a0 : PolyAction perceivingPolyInterface := ⟨0, by decide⟩
    let a1 : PolyAction perceivingPolyInterface := ⟨1, by decide⟩
    have hNe : π.invFun a0 ≠ π.invFun a1 := fun h => by
      have hEq := congrArg π.toFun h
      rw [π.right_inv a0, π.right_inv a1] at hEq
      have hV := congrArg Fin.val hEq
      simp [a0, a1] at hV
    have hLt0 : (π.invFun a0).val < 2 := (π.invFun a0).isLt
    have hLt1 : (π.invFun a1).val < 2 := (π.invFun a1).isLt
    have hValNe : (π.invFun a0).val ≠ (π.invFun a1).val := fun h => hNe (Fin.ext h)
    have hCases :
        ((π.invFun a0).val = 0 ∧ (π.invFun a1).val = 1) ∨
        ((π.invFun a0).val = 1 ∧ (π.invFun a1).val = 0) := by omega
    dsimp only [TrackBPacHighProbSpec.highProbSpec, trackBPacHighProbSpec,
      trackBPacCandidate, pacTrapClass]
    rcases hCases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [uniformFinDist_failProb_eq_singleton (Nat.two_pow_pos (pacTrapLen δ))
        ⟨idx.2 % 2 ^ pacTrapLen δ, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ _
        (hJointFailIff δ π σ idx false h0 h1)]
      exact inv_two_pow_pacTrapLen_le hPos
    · rw [uniformFinDist_failProb_eq_singleton (Nat.two_pow_pos (pacTrapLen δ))
        ⟨(idx.2 % 2 ^ pacTrapLen δ) ^^^ (2 ^ pacTrapLen δ - 1),
          Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _))
            (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)⟩ _
        (hJointFailIff δ π σ idx true h0 h1)]
      exact inv_two_pow_pacTrapLen_le hPos
  exact
    { frame2 :=
        { cutoffPos := trackBPacHighProbSpec.cutoffPos δ hPos hLe
          beforeHorizon := trackBPacHighProbSpec.beforeHorizon δ hPos hLe
          candidateMeets := hJoint.toMeets
          candidateWithin := fun _ =>
            ⟨Unit, pacTrapCodec (pacTrapLen δ), le_rfl, le_rfl, le_rfl, le_rfl,
              (pacTrapBounds (pacTrapLen δ)).bytesLeHeap⟩
          beatsUnionRivalMixture := fun _ rivalDist rival hMix hMet => by
            have h0 := hMet (none, 0)
            have h1 := hMet (some (pacTrapLen δ + 1), 0)
            have hOneLe : (1 : ℚ) ≤ δ + δ := by
              calc (1 : ℚ) = rivalDist.failProb (fun _ => True) := rivalDist.failProb_univ.symm
                _ ≤ rivalDist.failProb (fun s =>
                      ¬ pacTrapGoal δ (none, 0)
                          (polyTraceOf (pacTrapWorld (none, 0)) (rival.agent s) (0, true)) ∨
                      ¬ pacTrapGoal δ (some (pacTrapLen δ + 1), 0)
                          (polyTraceOf (pacTrapWorld (some (pacTrapLen δ + 1), 0))
                            (rival.agent s) (0, true))) :=
                    rivalDist.failProb_mono fun s hs _ =>
                      hRivalFailsPair δ (rival.agent s) (hMix s hs)
                _ ≤ rivalDist.failProb (fun s =>
                      ¬ pacTrapGoal δ (none, 0)
                          (polyTraceOf (pacTrapWorld (none, 0)) (rival.agent s) (0, true))) +
                    rivalDist.failProb (fun s =>
                      ¬ pacTrapGoal δ (some (pacTrapLen δ + 1), 0)
                          (polyTraceOf (pacTrapWorld (some (pacTrapLen δ + 1), 0))
                            (rival.agent s) (0, true))) :=
                    rivalDist.failProb_union_le _ _
                _ ≤ δ + δ := add_le_add h0 h1
            have hSumLt : δ + δ < 1 := by
              have hAdd := add_lt_add hLtHalf hLtHalf
              have hHalfSum : (1 : ℚ) / 2 + (1 : ℚ) / 2 = 1 := add_halves (1 : ℚ)
              rwa [hHalfSum] at hAdd
            exact not_lt_of_ge hOneLe hSumLt
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨le_rfl, le_rfl, le_rfl, le_rfl, (pacTrapBounds (pacTrapLen δ)).bytesLeHeap⟩
      stepWorkWithin := fun _ => by
        change (pacTrapLen δ + 8) * 1 ≤ pacTrapLen δ + 16
        omega }

theorem trackB_pacHighProb_nonCollapsing :
    (∀ N : ℕ, ∃ δ : ℚ, 0 < δ ∧ δ ≤ trackBPacHighProbSpec.maxFailBound ∧
      N ≤ trackBPacHighProbSpec.horizon δ) ∧
    (∀ (δ : ℚ), 0 < δ → δ ≤ trackBPacHighProbSpec.maxFailBound →
      ∀ det : PolyAgent perceivingPolyInterface,
        ∃ i : pacTrapClass.Index,
          ¬ pacTrapGoal δ i (polyTraceOf (pacTrapWorld i) det (0, true))) := by
  constructor
  · intro N
    let q : ℕ := 2 ^ (N + 2)
    have hQPosN : 0 < q := Nat.two_pow_pos (N + 2)
    let δ : ℚ := ⟨1, q, Nat.ne_of_gt hQPosN, Nat.coprime_one_left q⟩
    have hDeltaEq : δ = (1 : ℚ) / (q : ℚ) := by
      rw [← Rat.num_div_den δ]
      simp [δ]
    have hQPos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hQPosN
    have hDeltaPos : 0 < δ := by rw [hDeltaEq]; exact div_pos zero_lt_one hQPos
    have hFourLeQ : (4 : ℚ) ≤ (q : ℚ) := by
      have h4 : 4 ≤ q := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ N + 2)
      exact_mod_cast h4
    have hDeltaLe : δ ≤ (1 : ℚ) / 4 := by
      rw [hDeltaEq, div_le_iff₀ hQPos]
      have h4Pos : (0 : ℚ) < 4 := by exact_mod_cast (by decide : (0 : ℕ) < 4)
      calc (1 : ℚ) = ((1 : ℚ) / 4) * 4 := (div_mul_cancel₀ (1 : ℚ) (ne_of_gt h4Pos)).symm
        _ ≤ ((1 : ℚ) / 4) * (q : ℚ) :=
          mul_le_mul_of_nonneg_left hFourLeQ (le_of_lt quarter_bounds.1)
    refine ⟨δ, hDeltaPos, hDeltaLe, ?_⟩
    have hLog : Nat.log 2 q = N + 2 := Nat.log_pow (by decide : 1 < 2) (N + 2)
    change N ≤ Nat.log 2 q + 1 + 3
    rw [hLog]
    omega
  · intro δ _ _ det
    let k := pacTrapLen δ
    let bad : ℕ := pacBitsNat
      (fun j => (PolyKernel.actionAt (pacTrapWorld (none, 0)) det (0, true) j).val == 1) k
    refine ⟨(none, bad), ?_⟩
    have hFst : ∀ (idx : Option ℕ × ℕ) (t : ℕ),
        (PolyKernel.stateAt (pacTrapWorld idx) det (0, true) t).1 = t := by
      intro idx t
      induction t with
      | zero => rfl
      | succ t ih =>
        change (PolyKernel.stateAt (pacTrapWorld idx) det (0, true) t).1 + 1 = t + 1
        rw [ih]
    have hPerAt : ∀ (idx : Option ℕ × ℕ) (t : ℕ),
        PolyKernel.perceptAt (pacTrapWorld idx) det (0, true) t =
          if idx.1 = some t then pacHitPercept else pacQuietPercept := by
      intro idx t
      change (if idx.1 = some (PolyKernel.stateAt (pacTrapWorld idx) det (0, true) t).1
        then pacHitPercept else pacQuietPercept) = _
      rw [hFst idx t]
    have hMemEq : ∀ t,
        PolyKernel.memoryAt (pacTrapWorld (none, bad)) det (0, true) t =
          PolyKernel.memoryAt (pacTrapWorld (none, 0)) det (0, true) t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        change (det.act (PolyKernel.memoryAt (pacTrapWorld (none, bad)) det (0, true) t)
            (PolyKernel.perceptAt (pacTrapWorld (none, bad)) det (0, true) t)).2 =
          (det.act (PolyKernel.memoryAt (pacTrapWorld (none, 0)) det (0, true) t)
            (PolyKernel.perceptAt (pacTrapWorld (none, 0)) det (0, true) t)).2
        rw [ih, hPerAt, hPerAt]
    have hActEq : ∀ t,
        PolyKernel.actionAt (pacTrapWorld (none, bad)) det (0, true) t =
          PolyKernel.actionAt (pacTrapWorld (none, 0)) det (0, true) t := by
      intro t
      change (det.act (PolyKernel.memoryAt (pacTrapWorld (none, bad)) det (0, true) t)
          (PolyKernel.perceptAt (pacTrapWorld (none, bad)) det (0, true) t)).1 =
        (det.act (PolyKernel.memoryAt (pacTrapWorld (none, 0)) det (0, true) t)
          (PolyKernel.perceptAt (pacTrapWorld (none, 0)) det (0, true) t)).1
      rw [hMemEq t, hPerAt, hPerAt]
    have hTrapTrue : ∀ t, t ≤ k →
        (PolyKernel.stateAt (pacTrapWorld (none, bad)) det (0, true) t).2 = true := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        change ((PolyKernel.stateAt (pacTrapWorld (none, bad)) det (0, true) t).2 &&
          decide (((PolyKernel.actionAt (pacTrapWorld (none, bad)) det (0, true) t).val == 1)
            = bad.testBit (PolyKernel.stateAt (pacTrapWorld (none, bad)) det (0, true) t).1))
          = true
        rw [ih (by omega), hFst (none, bad) t, hActEq t, pacBitsNat_testBit _ k t (by omega)]
        simp
    intro hMet
    have hTrue := hTrapTrue k le_rfl
    have hFalse : (PolyKernel.stateAt (pacTrapWorld (none, bad)) det (0, true) k).2 = false :=
      hMet.1
    rw [hTrue] at hFalse
    exact Bool.noConfusion hFalse

def trackB_pacHighProb_certified : Prop :=
  trackB_pacHighProb_witness ∧
  (∀ N : ℕ, ∃ δ : ℚ, 0 < δ ∧ δ ≤ trackBPacHighProbSpec.maxFailBound ∧
    N ≤ trackBPacHighProbSpec.horizon δ) ∧
  (∀ (δ : ℚ), 0 < δ → δ ≤ trackBPacHighProbSpec.maxFailBound →
    ∀ det : PolyAgent perceivingPolyInterface,
      ∃ i : pacTrapClass.Index,
        ¬ pacTrapGoal δ i (polyTraceOf (pacTrapWorld i) det (0, true))) ∧
  (∀ δ : ℚ,
    trackBPacHighProbSpec.maxBytes δ = pacTrapLen δ + 22 ∧
    trackBPacHighProbSpec.maxBytes δ ≤ trackBPacHighProbSpec.maxEncodeWork δ ∧
    trackBPacHighProbSpec.maxBytes δ ≤ trackBPacHighProbSpec.maxDecodeWork δ ∧
    trackBPacHighProbSpec.maxBytes δ ≤ trackBPacHighProbSpec.maxMemoryBytes δ ∧
    pacTrapLen δ + 16 ≤ trackBPacHighProbSpec.maxWorkPerStep δ)

theorem trackB_pacHighProb_certified_holds : trackB_pacHighProb_certified :=
  ⟨trackB_pacHighProb_witness_inhabited,
    trackB_pacHighProb_nonCollapsing.1,
    trackB_pacHighProb_nonCollapsing.2,
    fun δ =>
      ⟨pacTrapBounds_maxBytes (pacTrapLen δ),
        (pacTrapBounds (pacTrapLen δ)).encodeNonTrivial,
        (pacTrapBounds (pacTrapLen δ)).decodeNonTrivial,
        (pacTrapBounds (pacTrapLen δ)).bytesLeHeap,
        le_rfl⟩⟩

end AcornVerif.Targets.TrackBPacTargets
