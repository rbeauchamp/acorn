module

public import Regula.Contract
import all Regula.Contract
public import AcornVerif.AgreementLifecycle
public import AcornVerif.AgreementTelemetryPrecision
public import AcornVerif.CurrentAgreement
public import AcornVerif.CurrentLifetime
public import AcornContractsVerif.CurrentRounding

@[expose] public section

namespace AcornVerif.Decisions
open Acorn Acorn.Lifetime

private theorem decides.{u, v} {α : Sort u} {ρ : Sort v} {accepts : ρ → Prop} {spec : α → Prop}
    {f : α → ρ} (iff : ∀ x, accepts (f x) ↔ spec x) (holds : ∃ x, spec x)
    (fails : ∃ x, ¬spec x) : Regula.Decides accepts spec f :=
  .of_iff iff (holds.elim fun x satisfied => ⟨x, (iff x).mpr satisfied⟩)
    (fails.elim fun x unsatisfied => ⟨x, fun accepted => unsatisfied ((iff x).mp accepted)⟩)

def oldestSample : PendingPrediction Discount.g99 :=
  ⟨⟨FeatureConstants.maxSettlement, by decide⟩, Prediction.project _ .zero, .zero, .one, 0⟩

structure SquaredAdmit where
  envelope : Nat
  forecast : Binary32
  outcome : Binary32

private theorem squared_iff (envelope : Nat) (forecast outcome : Binary32) :
    (Agreement.admitSquared envelope forecast outcome).isSome = true ↔
      forecast.Finite ∧ outcome.Finite ∧
        Agreement.squaredUnits forecast outcome ≤ envelope ^ 2 := by
  unfold Agreement.admitSquared
  split
  · next finite =>
    split
    · next within =>
      exact ⟨fun _ => ⟨finite.1, finite.2, Nat.lt_succ_iff.mp within⟩, fun _ => rfl⟩
    · next outside =>
      exact ⟨fun present => (nomatch present),
        fun accepted => absurd (Nat.lt_succ_iff.mpr accepted.2.2) outside⟩
  · next infinite =>
    exact ⟨fun present => (nomatch present),
      fun accepted => absurd ⟨accepted.1, accepted.2.1⟩ infinite⟩

private theorem squared_within (forecast outcome : Binary32) (envelope : Nat)
    (forecastFinite : forecast.Finite) (outcomeFinite : outcome.Finite) :
    Agreement.squaredUnits forecast outcome ≤ envelope ^ 2 ↔
      |CurrentArithmetic.numerical32 forecast - CurrentArithmetic.numerical32 outcome| ≤
        (envelope : ℚ) * (2 : ℚ) ^ (-149 : Int) := by
  have scale : (0 : ℚ) < (2 : ℚ) ^ (-149 : Int) := by positivity
  have exact := CurrentAgreement.squaredUnits_numerical forecast outcome forecastFinite
    outcomeFinite
  rw [← abs_of_nonneg (mul_nonneg (Nat.cast_nonneg envelope) scale.le), ← sq_le_sq, mul_pow,
    ← exact, mul_le_mul_iff_left₀ (pow_pos scale 2)]
  exact_mod_cast Iff.rfl

theorem squared_admit_exact : Regula.ExecutableContract Agreement.admitSquared (fun admit =>
    Regula.Decides (· = true)
      (fun input : SquaredAdmit => input.forecast.Finite ∧ input.outcome.Finite ∧
        |CurrentArithmetic.numerical32 input.forecast -
            CurrentArithmetic.numerical32 input.outcome| ≤
          (input.envelope : ℚ) * (2 : ℚ) ^ (-149 : Int))
      (Regula.Dependent.isSome fun input : SquaredAdmit =>
        admit input.envelope input.forecast input.outcome)) :=
  ⟨.of_iff
    (fun input => (squared_iff input.envelope input.forecast input.outcome).trans
      ⟨fun accepted => ⟨accepted.1, accepted.2.1,
          (squared_within _ _ _ accepted.1 accepted.2.1).mp accepted.2.2⟩,
        fun within => ⟨within.1, within.2.1,
          (squared_within _ _ _ within.1 within.2.1).mpr within.2.2⟩⟩)
    ⟨⟨0, .zero, .zero⟩, by decide⟩ ⟨⟨0, ⟨0x3f800000⟩, .zero⟩, by decide⟩⟩

theorem precision_admit : Regula.ExecutableContract Agreement.precision (fun precision =>
    Regula.DecidesCompletely (·.isSome = true)
      (fun input : (Discount × Nat) × Binary32 =>
        ∃ (sample : Lifetime.PendingPrediction input.1.1) (returned power : ℚ),
          input.1.2 ≤ FeatureConstants.maxSettlement ∧
            AgreementReturn.Tracks sample input.1.2 returned power ∧
            AgreementReturn.IdealBound (CurrentArithmetic.numerical32 input.1.1.gamma)
              returned power ∧
            input.2 = sample.discountPower)
      (Function.uncurry (Function.uncurry precision))) :=
  ⟨{ complete := fun input ⟨sample, returned, power, room, tracked, ideal, same⟩ => by
       change (Agreement.precision input.1.1 input.1.2 input.2).isSome = true
       rw [same]
       exact AgreementTelemetryPrecision.precision_available input.1.1 sample input.1.2
         returned power room tracked ideal
     refused := ⟨((.g99, 0), ⟨0x7fc00000⟩), by decide⟩ }⟩

theorem squared_units : Regula.ExecutableContract Agreement.squaredUnits (fun squared =>
    (∀ forecast outcome : Binary32, forecast.Finite → outcome.Finite →
      (squared forecast outcome : ℚ) * ((2 : ℚ) ^ (-149 : Int)) ^ 2 =
        (CurrentArithmetic.numerical32 forecast - CurrentArithmetic.numerical32 outcome) ^ 2) ∧
      squared .zero .zero = 0 ∧ squared ⟨1⟩ .zero = 1) :=
  ⟨⟨CurrentAgreement.squaredUnits_numerical, by decide, by decide⟩⟩

theorem maximum_sum : Regula.ExecutableContract maximumSum (fun cap =>
    (∀ (quantity : Quantity) (count : UInt64),
      (cap quantity count).Finite ∧
        ((CurrentArithmetic.numerical64 (cap quantity count) : ℚ) : ℝ) =
          AcornVerif.CurrentRounding.roundNearestEven
            Float.Model.Format.binary64
            ((CurrentArithmetic.numerical64 (Binary64.ofUInt64 count) : ℝ) *
              (CurrentArithmetic.numerical32 quantity.bound : ℝ))) ∧
      cap .reward 0 = ⟨0⟩ ∧ cap .reward 1 = ⟨0x3ff0000000000000⟩) :=
  ⟨⟨fun quantity count => by
      have bound := CurrentLifetime.quantity_bound quantity
      have finite := (CurrentLifetime.cap_bounds quantity count).1
      refine ⟨finite, ?_⟩
      rw [← CurrentOrder.numerical_widen_exact quantity.bound bound.1]
      exact AcornVerif.CurrentRounding.binary64_mul_roundNearestEven _ _
        (CurrentLifetimeArithmetic.count_model count).1 (Conversion.widen_finite _ bound.1) finite,
    by decide, by decide⟩⟩

def discountDecimal : Discount → ℚ
  | .g90 => 9 / 10
  | .g95 => 19 / 20
  | .g99 => 99 / 100

private theorem gamma_word (discount : Discount) : CurrentArithmetic.numerical32 discount.gamma =
    match discount with
    | .g90 => ModelConstants.gammaG90
    | .g95 => ModelConstants.gammaG95
    | .g99 => ModelConstants.gammaG99 := by
  have values := congrArg Prod.fst (CurrentConstants.discount_values discount)
  cases discount <;> exact values

private theorem horizon_word (discount : Discount) :
    CurrentArithmetic.numerical32 discount.horizon =
      match discount with
      | .g90 => ModelConstants.horizonG90
      | .g95 => ModelConstants.horizonG95
      | .g99 => ModelConstants.horizonG99 := by
  have values := congrArg Prod.snd (CurrentConstants.discount_values discount)
  cases discount <;> exact values

theorem discount_gamma : Regula.ExecutableContract Discount.gamma (fun gamma =>
    (∀ discount : Discount, (gamma discount).Finite ∧
      1 / 2 ≤ CurrentArithmetic.numerical32 (gamma discount) ∧
        CurrentArithmetic.numerical32 (gamma discount) < 1 ∧
          |CurrentArithmetic.numerical32 (gamma discount) - discountDecimal discount| ≤
            (2 : ℚ) ^ (-25 : Int)) ∧
      CurrentArithmetic.numerical32 (gamma .g99) = 16609444 / 16777216) :=
  ⟨⟨fun discount => by
      have value := gamma_word discount
      cases discount <;>
        refine ⟨by decide, ?_⟩ <;> rw [value] <;>
        norm_num [discountDecimal, ModelConstants.gammaG90, ModelConstants.gammaG95,
          ModelConstants.gammaG99, abs_le],
    by rw [gamma_word .g99]; rfl⟩⟩

theorem discount_horizon : Regula.ExecutableContract Discount.horizon (fun horizon =>
    (∀ discount : Discount, (horizon discount).Finite ∧
      1 / (1 - CurrentArithmetic.numerical32 discount.gamma) ≤
        CurrentArithmetic.numerical32 (horizon discount) ∧
      CurrentArithmetic.numerical32 (horizon discount) * (1 - (2 : ℚ) ^ (-23 : Int)) ≤
        1 / (1 - CurrentArithmetic.numerical32 discount.gamma)) ∧
      CurrentArithmetic.numerical32 (horizon .g99) = 13107213 / 131072) :=
  ⟨⟨fun discount => by
      have gamma := gamma_word discount
      have value := horizon_word discount
      cases discount <;>
        refine ⟨by decide, ?_⟩ <;> rw [gamma, value] <;>
        norm_num [ModelConstants.gammaG90, ModelConstants.gammaG95, ModelConstants.gammaG99,
          ModelConstants.horizonG90, ModelConstants.horizonG95, ModelConstants.horizonG99],
    by rw [horizon_word .g99]; rfl⟩⟩

private theorem contains_numerical (range : Interval32) (word : Binary32) :
    range.Contains word ↔ word.Finite ∧
      CurrentArithmetic.numerical32 range.lower ≤ CurrentArithmetic.numerical32 word ∧
        CurrentArithmetic.numerical32 word ≤ CurrentArithmetic.numerical32 range.upper := by
  constructor
  · rintro ⟨finite, low, high⟩
    exact ⟨finite, (CurrentOrder.numerical32_order _ _ range.lowerFinite finite).mpr low,
      (CurrentOrder.numerical32_order _ _ finite range.upperFinite).mpr high⟩
  · rintro ⟨finite, low, high⟩
    exact ⟨finite, (CurrentOrder.numerical32_order _ _ range.lowerFinite finite).mp low,
      (CurrentOrder.numerical32_order _ _ finite range.upperFinite).mp high⟩

private theorem signedFieldUnits_neg (precision : Nat) (key : Int) :
    CurrentOrder.signedFieldUnits precision (-key) =
      -CurrentOrder.signedFieldUnits precision key := by
  unfold CurrentOrder.signedFieldUnits
  rcases lt_trichotomy key 0 with negative | zero | positive
  · have notNegative : ¬ (-key < 0) := by omega
    have magnitude : (-key).toNat = key.natAbs := by omega
    simp only [notNegative, negative, ↓reduceIte, neg_neg, magnitude]
  · subst zero
    simp [CurrentOrder.fieldUnits_zero]
  · have negated : -key < 0 := by omega
    have notNegative : ¬ (key < 0) := by omega
    have magnitude : (-key).natAbs = key.toNat := by omega
    simp only [negated, notNegative, ↓reduceIte, magnitude]

private theorem horizon_negate (discount : Discount) :
    CurrentArithmetic.numerical32 discount.horizon.negate =
      -CurrentArithmetic.numerical32 discount.horizon := by
  have finite : discount.horizon.Finite := by cases discount <;> decide
  have negFinite : discount.horizon.negate.Finite := by cases discount <;> decide
  have keys : discount.horizon.negate.key = -discount.horizon.key := by cases discount <;> decide
  rw [CurrentOrder.numerical32_key_units _ negFinite, CurrentOrder.numerical32_key_units _ finite,
    keys, signedFieldUnits_neg]
  push_cast
  ring

private theorem discount_domain (discount : Discount) (word : Binary32) :
    discount.domain.range.Contains word ↔
      word.Finite ∧ |CurrentArithmetic.numerical32 word| ≤
        CurrentArithmetic.numerical32 discount.horizon := by
  rw [contains_numerical]
  change word.Finite ∧ CurrentArithmetic.numerical32 discount.horizon.negate ≤
    CurrentArithmetic.numerical32 word ∧
      CurrentArithmetic.numerical32 word ≤ CurrentArithmetic.numerical32 discount.horizon ↔ _
  rw [horizon_negate discount, abs_le]

theorem value_rule_domain : Regula.ExecutableContract ValueRule.domain (fun domain =>
    (∀ (discount : Discount) (word : Binary32),
      (domain (.discounted discount)).range.Contains word ↔
        word.Finite ∧ |CurrentArithmetic.numerical32 word| ≤
          CurrentArithmetic.numerical32 discount.horizon) ∧
      (∀ word : Binary32, (domain .differential).range.Contains word ↔
        word.Finite ∧ |CurrentArithmetic.numerical32 word| ≤
          CurrentArithmetic.numerical32 Discount.g99.horizon) ∧
      (domain (.discounted .g90)).range.Contains .one ∧
      ¬(domain (.discounted .g90)).range.Contains ⟨0x41800000⟩) :=
  ⟨⟨discount_domain, discount_domain .g99, by decide, by decide⟩⟩

theorem prediction_range : Regula.ExecutableContract Discount.predictionRange (fun range =>
    (∀ (discount : Discount) (word : Binary32), (range discount).Contains word ↔
      word.Finite ∧ 0 ≤ CurrentArithmetic.numerical32 word ∧
        CurrentArithmetic.numerical32 word ≤ CurrentArithmetic.numerical32 discount.horizon) ∧
      (range .g90).Contains .one ∧ ¬(range .g90).Contains ⟨0xbf800000⟩) :=
  ⟨⟨fun discount word => by
      rw [contains_numerical]
      change word.Finite ∧ CurrentArithmetic.numerical32 Binary32.zero ≤
        CurrentArithmetic.numerical32 word ∧
          CurrentArithmetic.numerical32 word ≤ CurrentArithmetic.numerical32 discount.horizon ↔ _
      have zero : CurrentArithmetic.numerical32 Binary32.zero = 0 := by decide
      rw [zero],
    by decide, by decide⟩⟩

theorem quantity_limit : Regula.ExecutableContract Quantity.bound (fun bound =>
    CurrentArithmetic.numerical32 (bound .reward) = 1 ∧
      ∀ discount : Discount, (bound (.squaredError discount)).Finite ∧
        ((CurrentArithmetic.numerical32 (bound (.squaredError discount)) : ℚ) : ℝ) =
          AcornVerif.CurrentRounding.roundNearestEven
            Float.Model.Format.binary32
            (((2 * CurrentArithmetic.numerical32 discount.horizon : ℚ) : ℝ) *
              ((2 * CurrentArithmetic.numerical32 discount.horizon : ℚ) : ℝ))) :=
  ⟨⟨by
      change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1
      norm_num, fun discount => by
      have twice := AgreementReturn.envelope_twice discount
      have finite : (Quantity.squaredError discount).bound.Finite := by
        cases discount <;> decide
      refine ⟨finite, ?_⟩
      have exact := CurrentRounding.binary32_mul_roundNearestEven _ _ twice.1 twice.1 finite
      rw [twice.2] at exact
      exact exact⟩⟩

theorem envelope_units : Regula.ExecutableContract Agreement.envelopeUnits (fun units =>
    (∀ discount : Discount, (units discount : ℚ) * (2 : ℚ) ^ (-149 : Int) =
      2 * CurrentArithmetic.numerical32 discount.horizon) ∧
      units .g99 = 13107213 * 2 ^ 133) :=
  ⟨⟨fun discount => by
      have value := AgreementTelemetryPrecision.envelope_value discount
      have twice := (AgreementReturn.envelope_twice discount).2
      rw [← twice, ← value, Agreement.unitExponent, div_eq_mul_inv]
      norm_num,
    by decide⟩⟩

private theorem advanceSlot_capped {discount : Discount} (state : DemonStats discount)
    (slot : Fin FeatureConstants.pendingSamples) (cumulant : Binary32) (clock : UInt64) :
    (state.advanceSlot slot cumulant clock).2.isSome = true ↔
      ∃ sample, state.pending.get slot = some sample ∧
        state.settleAfter.val.val ≤ min (sample.age.val + 1) FeatureConstants.maxSettlement := by
  unfold DemonStats.advanceSlot
  cases state.pending.get slot with
  | none => simp
  | some sample =>
    by_cases due :
        state.settleAfter.val.val ≤ min (sample.age.val + 1) FeatureConstants.maxSettlement
    · simp [PendingPrediction.advance, due]
      omega
    · simp [PendingPrediction.advance, due]
      omega

private theorem advanceSlot_settles {discount : Discount} (state : DemonStats discount)
    (slot : Fin FeatureConstants.pendingSamples) (cumulant : Binary32) (clock : UInt64) :
    (state.advanceSlot slot cumulant clock).2.isSome = true ↔
      ∃ sample, state.pending.get slot = some sample ∧
        state.settleAfter.val.val ≤ sample.age.val + 1 := by
  rw [advanceSlot_capped]
  have bounded := Nat.lt_succ_iff.mp state.settleAfter.val.isLt
  exact ⟨fun ⟨sample, held, due⟩ => ⟨sample, held, (Nat.le_min.mp due).1⟩,
    fun ⟨sample, held, due⟩ => ⟨sample, held, Nat.le_min.mpr ⟨due, bounded⟩⟩⟩

theorem slot_settles : Regula.ExecutableContract @DemonStats.advanceSlot (fun advanceSlot =>
    (∀ {discount} (state : DemonStats discount) (slot : Fin FeatureConstants.pendingSamples)
        (cumulant : Binary32) (clock : UInt64),
      ((advanceSlot state slot cumulant clock).2.isSome = true ↔
          ∃ sample, state.pending.get slot = some sample ∧
            state.settleAfter.val.val ≤ sample.age.val + 1) ∧
        (advanceSlot state slot cumulant clock).1.settleAfter = state.settleAfter ∧
        ∀ other, other ≠ slot →
          (advanceSlot state slot cumulant clock).1.pending.get other = state.pending.get other) ∧
      (advanceSlot { DemonStats.initial Discount.g99 with
          pending := Vector.replicate _ (some oldestSample) } ⟨0, by decide⟩ .zero 0).2.isSome =
        true ∧
      (advanceSlot (DemonStats.initial Discount.g99) ⟨0, by decide⟩ .zero 0).2.isSome = false) :=
  ⟨⟨fun state slot cumulant clock => ⟨advanceSlot_settles state slot cumulant clock,
      AgreementLifecycle.advanceSlot_horizon state slot cumulant clock,
      fun other distinct =>
        AgreementLifecycle.advanceSlot_other state slot other distinct cumulant clock⟩,
    (advanceSlot_settles _ _ _ _).mpr ⟨oldestSample, rfl,
      Nat.le_succ_of_le
        (Nat.lt_succ_iff.mp (DemonStats.initial Discount.g99).settleAfter.val.isLt)⟩,
    rfl⟩⟩

end AcornVerif.Decisions
