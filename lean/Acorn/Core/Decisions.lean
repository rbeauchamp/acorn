module

public import Regula.Contract
public import Regula.Decision
import all Regula.Contract
public import AcornPrimitives.Agreement
public import AcornPrimitives.FeatureRanking
public import Acorn.Handcrafted.Agent
public import Acorn.Handcrafted.DrawFirst
public import Acorn.Host.GridBridge
public import Acorn.Handcrafted.StepParts
public import AcornContracts.Json

@[expose] public section

namespace Acorn.Decisions
open Features Handcrafted
open Handcrafted.FeatureProfile (Resumable)
private theorem decides.{u, v} {α : Sort u} {ρ : Sort v} {accepts : ρ → Prop} {spec : α → Prop}
    {f : α → ρ} (iff : ∀ x, accepts (f x) ↔ spec x) (holds : ∃ x, spec x)
    (fails : ∃ x, ¬spec x) : Regula.Decides accepts spec f :=
  .of_iff iff (holds.elim fun x satisfied => ⟨x, (iff x).mpr satisfied⟩)
    (fails.elim fun x unsatisfied => ⟨x, fun accepted => unsatisfied ((iff x).mp accepted)⟩)

private theorem accepts_iff_not.{u} {α : Type u} {refusal : Prop} {result : Option α}
    (refuses : result = none ↔ refusal) : result.isSome = true ↔ ¬refusal := by
  rw [Option.isSome_iff_ne_none]
  exact not_congr refuses

private theorem dite_isSome.{u} {α : Type u} {condition : Prop} [Decidable condition]
    (accept : condition → α) :
    (if holds : condition then some (accept holds) else none).isSome = true ↔ condition := by
  split <;> simp_all

private theorem present.{u, v} {α : Sort u} {payload : α → Type v} {spec : α → Prop}
    {f : ∀ x, Option (payload x)} (iff : ∀ x, (f x).isSome = true ↔ spec x)
    (holds : ∃ x, spec x) (fails : ∃ x, ¬spec x) :
    Regula.Decides (· = true) spec (Regula.Dependent.isSome f) :=
  decides iff holds fails

private theorem accepts_iff.{u} {α : Type u} {condition : Prop} [Decidable condition]
    {result : Option α} (refuses : result = none ↔ ¬condition) :
    result.isSome = true ↔ condition :=
  (accepts_iff_not refuses).trans Decidable.not_not

private theorem written.{u, v} {σ : Sort u} {β : Type v} {write : β → σ} {parse : σ → Option β}
    (roundtrip : ∀ x, parse (write x) = some x)
    (canonical : ∀ s x, parse s = some x → s = write x) (s : σ) :
    (parse s).isSome = true ↔ ∃ x, s = write x :=
  ⟨fun accepted =>
      (Option.isSome_iff_exists.mp accepted).elim fun x admitted => ⟨x, canonical s x admitted⟩,
    fun ⟨x, same⟩ => by rw [same, roundtrip]; rfl⟩

private theorem product_positive (count envelope : Nat) :
    0 < count * envelope ^ 2 ↔ 0 < count ∧ 0 < envelope := by
  constructor
  · intro positive
    refine ⟨Nat.pos_of_ne_zero fun zero => ?_, Nat.pos_of_ne_zero fun zero => ?_⟩
    · rw [zero, Nat.zero_mul] at positive
      exact absurd positive (Nat.lt_irrefl 0)
    · rw [zero] at positive
      exact absurd positive (Nat.lt_irrefl 0)
  · intro ⟨count, envelope⟩
    exact Nat.mul_pos count (Nat.pow_pos envelope)

private theorem envelope_positive (discount : Discount) :
    0 < Agreement.envelopeUnits discount := by
  cases discount <;> decide

def point : Interval32 := ⟨.zero, .zero, by decide, by decide, by decide⟩

def narrow : Dimension := ⟨1, by decide, ⟨0, rfl⟩, by decide⟩

def bank : Features.Config :=
  ⟨0, 1, by decide, ⟨1, by decide, by decide⟩, ⟨1, by decide, by decide, 0, .zero, .zero⟩⟩

def spark : Bonus := ⟨⟨⟨0x3f800000⟩, by decide⟩, by decide⟩

def chosen : Assignment bank := .selected ⟨0, by decide⟩ spark

def double : Dimension := ⟨2, by decide, ⟨1, rfl⟩, by decide⟩

def pair : Features.Config :=
  ⟨1, 1, by decide, ⟨2, by decide, by decide⟩, ⟨1, by decide, by decide, 0, .zero, .zero⟩⟩

def split : WeightArray (.discounted .g99) double :=
  #v[⟨⟨.zero, by decide⟩⟩, ⟨⟨⟨0x3f800000⟩, by decide⟩⟩]

def aged : Progress pair :=
  ⟨1, 0, #v[⟨0, 0, .zero⟩, ⟨0, 0, ⟨⟨0x3f800000⟩, by decide⟩⟩], ⟨0, by decide⟩, 0, none,
    by decide, trivial⟩

def lifecycle {config : Features.Config} (progress : Progress config)
    (interests : Vector (Interest config) Acorn.FeatureConstants.skillCount) :
    Features.Lifecycle Host.patchShape ⟨1, by decide⟩ config .discounted narrow [] :=
  ⟨.restore _ progress, .initial _ _ _ _ interests⟩

def level : PolicySnapshot metaCount := ⟨Vector.replicate _ .zero, declaredRate⟩

def resumable : FeatureProfile := ⟨.final, .perStep, .declared, .learned⟩

def primitive : FeatureProfile := ⟨.primitiveOnly, .perStep, .declared, .learned⟩

def blank : Host.Observation :=
  ⟨.replicate _ (.replicate _ ⟨0, 0, 0⟩), 0, 0, .none, ⟨0, 0, 0, 0, false, false⟩⟩

theorem binary32_nan : Regula.ExecutableContract Binary32.isNaN
    (Regula.Decides (· = true) (fun word : Binary32 => word.magnitude > 0x7f800000)) :=
  ⟨decides
    (fun word => by
      show word.isNaN = true ↔ _
      rw [Binary32.isNaN_eq_magnitude]
      exact decide_eq_true_iff)
    ⟨⟨0x7fc00000⟩, by decide⟩ ⟨.zero, by decide⟩⟩

theorem Binary32_isNaN_registered : Regula.RegisteredDecision @Binary32.isNaN := ⟨⟩

private theorem ordered32 (word : Binary32) :
    word.isNaN = false ↔ word.magnitude ≤ 0x7f800000 := by
  rw [Binary32.isNaN_eq_magnitude, decide_eq_false_iff_not, Nat.not_lt]

theorem binary32_zero : Regula.ExecutableContract Binary32.isZero
    (Regula.Decides (· = true) (fun word : Binary32 => word.key = 0)) :=
  ⟨decides
    (fun word => by
      show word.isZero = true ↔ _
      rw [Binary32.isZero_eq_key]
      exact decide_eq_true_iff)
    ⟨.zero, by decide⟩ ⟨⟨0x3f800000⟩, by decide⟩⟩

theorem Binary32_isZero_registered : Regula.RegisteredDecision @Binary32.isZero := ⟨⟩

theorem binary32_less : Regula.ExecutableContract Binary32.less (fun compare =>
    Regula.Decides (· = true)
      (fun words : Binary32 × Binary32 =>
        words.1.magnitude ≤ 0x7f800000 ∧ words.2.magnitude ≤ 0x7f800000 ∧
          words.1.key < words.2.key)
      (Function.uncurry compare)) :=
  ⟨decides
    (fun words => by
      show words.1.less words.2 = true ↔ _
      rw [Binary32.less_eq_key, ← ordered32, ← ordered32]
      simp [and_assoc])
    ⟨(.zero, ⟨0x3f800000⟩), by decide⟩ ⟨(.zero, .zero), by decide⟩⟩

theorem Binary32_less_registered : Regula.RegisteredDecision @Binary32.less := ⟨⟩

theorem binary32_less_or_equal : Regula.ExecutableContract Binary32.lessOrEqual (fun compare =>
    Regula.Decides (· = true)
      (fun words : Binary32 × Binary32 =>
        words.1.magnitude ≤ 0x7f800000 ∧ words.2.magnitude ≤ 0x7f800000 ∧
          words.1.key ≤ words.2.key)
      (Function.uncurry compare)) :=
  ⟨decides
    (fun words => by
      show words.1.lessOrEqual words.2 = true ↔ _
      rw [Binary32.lessOrEqual_eq_key, ← ordered32, ← ordered32]
      simp [and_assoc])
    ⟨(.zero, .zero), by decide⟩ ⟨(⟨0x3f800000⟩, .zero), by decide⟩⟩

theorem Binary32_lessOrEqual_registered : Regula.RegisteredDecision @Binary32.lessOrEqual := ⟨⟩

theorem binary32_equal : Regula.ExecutableContract Binary32.numericallyEqual (fun compare =>
    Regula.Decides (· = true)
      (fun words : Binary32 × Binary32 =>
        words.1.magnitude ≤ 0x7f800000 ∧ words.2.magnitude ≤ 0x7f800000 ∧
          words.1.key = words.2.key)
      (Function.uncurry compare)) :=
  ⟨decides
    (fun words => by
      show words.1.numericallyEqual words.2 = true ↔ _
      rw [Binary32.numericallyEqual_eq_key, ← ordered32, ← ordered32]
      simp [and_assoc])
    ⟨(.zero, .zero), by decide⟩ ⟨(⟨0x3f800000⟩, .zero), by decide⟩⟩

theorem Binary32_numericallyEqual_registered :
    Regula.RegisteredDecision @Binary32.numericallyEqual := ⟨⟩

theorem binary32_magnitude : Regula.ExecutableContract Binary32.magnitudeEq (fun test =>
    Regula.Decides (· = true)
      (fun input : Binary32 × UInt32 => input.1.magnitude = input.2.toNat)
      (Function.uncurry test)) :=
  ⟨decides
    (fun input => by
      show input.1.magnitudeEq input.2 = true ↔ _
      rw [Binary32.magnitudeEq_exact]
      exact beq_iff_eq)
    ⟨(.zero, 0), by decide⟩ ⟨(.zero, 1), by decide⟩⟩

theorem Binary32_magnitudeEq_registered : Regula.RegisteredDecision @Binary32.magnitudeEq := ⟨⟩

theorem binary64_nan : Regula.ExecutableContract Binary64.isNaN
    (Regula.Decides (· = true) (fun word : Binary64 => word.magnitude > 0x7ff0000000000000)) :=
  ⟨decides (fun _ => decide_eq_true_iff)
    ⟨⟨0x7ff8000000000000⟩, by decide⟩ ⟨⟨0⟩, by decide⟩⟩

theorem Binary64_isNaN_registered : Regula.RegisteredDecision @Binary64.isNaN := ⟨⟩

private theorem ordered64 (word : Binary64) :
    word.isNaN = false ↔ word.magnitude ≤ 0x7ff0000000000000 := by
  have classified : word.isNaN = true ↔ word.magnitude > 0x7ff0000000000000 :=
    decide_eq_true_iff
  rw [← Bool.not_eq_true, classified, Nat.not_lt]

theorem binary64_less : Regula.ExecutableContract Binary64.less (fun compare =>
    Regula.Decides (· = true)
      (fun words : Binary64 × Binary64 =>
        words.1.magnitude ≤ 0x7ff0000000000000 ∧ words.2.magnitude ≤ 0x7ff0000000000000 ∧
          words.1.key < words.2.key)
      (Function.uncurry compare)) :=
  ⟨decides
    (fun words => by
      show words.1.less words.2 = true ↔ _
      rw [Binary64.less_eq_key, ← ordered64, ← ordered64]
      simp [and_assoc])
    ⟨(⟨0⟩, ⟨0x3ff0000000000000⟩), by decide⟩ ⟨(⟨0⟩, ⟨0⟩), by decide⟩⟩

theorem Binary64_less_registered : Regula.RegisteredDecision @Binary64.less := ⟨⟩

theorem binary32_negative : Regula.ExecutableContract Binary32.negative
    (Regula.Decides (· = true) (fun word : Binary32 => word.bits &&& 0x80000000 ≠ 0)) :=
  ⟨decides (fun word => by simp [Binary32.negative]) ⟨⟨0x80000000⟩, by decide⟩
    ⟨.zero, by decide⟩⟩

theorem Binary32_negative_registered : Regula.RegisteredDecision @Binary32.negative := ⟨⟩

theorem interval_admit : Regula.ExecutableContract Interval32.admit (fun admit =>
    Regula.Decides (·.isSome = true)
      (fun endpoints : Binary32 × Binary32 =>
        endpoints.1.Finite ∧ endpoints.2.Finite ∧ endpoints.1.key ≤ endpoints.2.key)
      (Function.uncurry admit)) :=
  ⟨decides
    (fun endpoints => (accepts_iff_not
      (Interval32.interval_admit_refuses endpoints.1 endpoints.2)).trans Classical.not_not)
    ⟨(.zero, .zero), by decide⟩ ⟨(⟨0x7fc00000⟩, .zero), by decide⟩⟩

theorem Interval32_admit_registered : Regula.RegisteredDecision @Interval32.admit := ⟨⟩

theorem reward_rate_admit : Regula.ExecutableContract RewardRate.admit
    (Regula.Decides (·.isSome = true) rewardRange.Contains) :=
  ⟨decides
    (fun raw => (accepts_iff_not (Bounded32.admit_refuses rewardRange raw)).trans
      Classical.not_not)
    ⟨.zero, by decide⟩ ⟨⟨0x7fc00000⟩, by decide⟩⟩

theorem RewardRate_admit_registered : Regula.RegisteredDecision @RewardRate.admit := ⟨⟩

theorem key_positive : Regula.ExecutableContract Binary32.keyPositive
    (Regula.Decides (· = true) (fun word : Binary32 => 0 < word.key)) :=
  ⟨decides Binary32.keyPositive_exact ⟨⟨0x3f800000⟩, by decide⟩ ⟨.zero, by decide⟩⟩

theorem Binary32_keyPositive_registered : Regula.RegisteredDecision @Binary32.keyPositive := ⟨⟩

theorem bonus_admit : Regula.ExecutableContract Bonus.admit
    (Regula.Decides (·.isSome = true)
      (fun raw : Binary32 => Discount.g99.predictionRange.Contains raw ∧ 0 < raw.key)) :=
  ⟨decides
    (fun raw => by
      show (Bonus.admit raw).isSome = true ↔ _
      unfold Bonus.admit
      rw [Prediction.admit_def]
      unfold Bounded32.admit
      by_cases legal : Discount.g99.predictionRange.Contains raw
      · by_cases positive : 0 < raw.key <;> simp [legal, positive, Bonus.ofWeight]
      · simp [legal])
    ⟨⟨0x3f800000⟩, by decide⟩ ⟨.zero, by decide⟩⟩

theorem Bonus_admit_registered : Regula.RegisteredDecision @Bonus.admit := ⟨⟩

theorem bonus_of_weight : Regula.ExecutableContract Bonus.ofWeight
    (Regula.Decides (·.isSome = true)
      (fun weight : Prediction .g99 => 0 < weight.value.key)) :=
  ⟨decides
    (fun weight => by
      show (Bonus.ofWeight weight).isSome = true ↔ _
      unfold Bonus.ofWeight
      split <;> simp_all)
    ⟨⟨⟨0x3f800000⟩, by decide⟩, by decide⟩ ⟨⟨.zero, by decide⟩, by decide⟩⟩

theorem Bonus_ofWeight_registered : Regula.RegisteredDecision @Bonus.ofWeight := ⟨⟩

theorem predictions_admit : Regula.ExecutableContract Predictions.admit
    (Regula.Decides (·.isSome = true)
      (fun values : List Binary32 => values.length ≤ Acorn.FeatureConstants.demonCount)) :=
  ⟨decides (fun _ => dite_isSome _) ⟨[], Nat.zero_le _⟩
    ⟨List.replicate (Acorn.FeatureConstants.demonCount + 1) .zero, by simp⟩⟩

theorem predictions_admit_value : Regula.ExecutableContract Predictions.admit
    (fun admit => ∀ values predictions, admit values = some predictions ↔
      predictions.values = values) :=
  ⟨fun values predictions => by
    constructor
    · intro accepted
      unfold Predictions.admit at accepted
      split at accepted
      · cases accepted
        rfl
      · cases accepted
    · rintro rfl
      unfold Predictions.admit
      exact dite_eq_left predictions.bounded⟩

theorem Predictions_admit_registered : Regula.RegisteredDecision @Predictions.admit := ⟨⟩

theorem unit_state_admit : Regula.ExecutableContract UnitState.admit
    (Regula.Decides (·.isSome = true)
      (fun raw : UnitWords => utilityRange.Contains raw.2.2)) :=
  ⟨decides
    (fun raw => by
      show (UnitState.admit raw).isSome = true ↔ _
      rw [UnitState.admit, Option.isSome_map]
      exact (accepts_iff_not (Bounded32.admit_refuses utilityRange raw.2.2)).trans
        Classical.not_not)
    ⟨(0, 0, .zero), by decide⟩ ⟨(0, 0, ⟨0x7fc00000⟩), by decide⟩⟩

theorem UnitState_admit_registered : Regula.RegisteredDecision @UnitState.admit := ⟨⟩

theorem clock_advance : Regula.ExecutableContract Word.advanceClock (fun advance =>
    Regula.Decides (·.isSome = true)
      (fun words : UInt64 × UInt64 => words.1.toNat + words.2.toNat < 2 ^ 64)
      (Function.uncurry advance)) :=
  ⟨decides
    (fun words => (accepts_iff_not (Word.clock_advance_refuses words.1 words.2)).trans
      Nat.not_le)
    ⟨(0, 0), by decide⟩ ⟨(0xffffffffffffffff, 1), by decide⟩⟩

theorem Word_advanceClock_registered : Regula.RegisteredDecision @Word.advanceClock := ⟨⟩

theorem ratio_admit : Regula.ExecutableContract Agreement.Ratio.admit (fun admit =>
    Regula.Decides (·.isSome = true)
      (fun parts : Nat × Nat => 0 < parts.2 ∧ parts.1 ≤ parts.2) (Function.uncurry admit)) :=
  ⟨decides
    (fun parts => by
      show (Agreement.Ratio.admit parts.1 parts.2).isSome = true ↔ _
      unfold Agreement.Ratio.admit
      by_cases positive : 0 < parts.2 <;> by_cases bounded : parts.1 ≤ parts.2 <;>
        simp [positive, bounded])
    ⟨(0, 1), by decide⟩ ⟨(0, 0), by decide⟩⟩

theorem Agreement_Ratio_admit_registered : Regula.RegisteredDecision @Agreement.Ratio.admit := ⟨⟩

private theorem resumable_iff (profile : FeatureProfile) :
    profile.checkpointSupported = true ↔ Resumable profile :=
  FeatureProfile.checkpoint_iff profile

theorem checkpoint_supported : Regula.ExecutableContract FeatureProfile.checkpointSupported
    (Regula.Decides (· = true) (fun profile : FeatureProfile =>
      profile.mode = .final ∧ profile.credit = .perStep ∧ profile.rate = .declared ∧
        profile.subtasks = .learned)) :=
  ⟨decides FeatureProfile.checkpoint_iff ⟨⟨.final, .perStep, .declared, .learned⟩, by decide⟩
    ⟨⟨.frozen, .perStep, .declared, .learned⟩, by decide⟩⟩

theorem FeatureProfile_checkpointSupported_registered :
    Regula.RegisteredDecision @FeatureProfile.checkpointSupported := ⟨⟩

theorem planning_parse : Regula.ExecutableContract PlanningSelection.parse
    (Regula.Decides (·.isSome = true)
      (fun text => ∃ selection, text = PlanningSelection.name selection)) :=
  ⟨.of_roundtrip (fun selection => (PlanningSelection.parse_accepted _ selection).mpr rfl)
    (fun text selection parsed =>
      ((PlanningSelection.parse_accepted text selection).mp parsed).symm)
    .expectation (unwritten := "") rfl⟩

theorem PlanningSelection_parse_registered :
    Regula.RegisteredDecision @PlanningSelection.parse := ⟨⟩

private theorem stepOrderParse_isSome (text : String) :
    (StepOrder.parse text).isSome = true ↔ ∃ order, StepOrder.Spelled text order := by
  constructor
  · intro accepted
    cases parsed : StepOrder.parse text with
    | none =>
      rw [parsed] at accepted
      exact absurd accepted Bool.false_ne_true
    | some order => exact ⟨order, (StepOrder.parse_spelled text order).mp parsed⟩
  · rintro ⟨order, spelled⟩
    rw [(StepOrder.parse_spelled text order).mpr spelled]
    rfl

theorem step_order_parse : Regula.ExecutableContract StepOrder.parse
    (Regula.Decides (·.isSome = true) (fun text => ∃ order, StepOrder.Spelled text order)) :=
  ⟨decides stepOrderParse_isSome ⟨"act-then-learn", .actThenLearn, .inr (.inr ⟨rfl, rfl⟩)⟩
    ⟨"", fun specified => absurd ((stepOrderParse_isSome "").mpr specified) (by decide)⟩⟩

theorem StepOrder_parse_registered : Regula.RegisteredDecision @StepOrder.parse := ⟨⟩

theorem pace_meets : Regula.ExecutableContract Pace.meets (fun meets =>
    Regula.Decides (· = true)
      (fun input : ((Pace × Instant) × Nat) × Instant =>
        input.1.1.1.index input.1.1.2 input.2 < input.1.2 + input.1.1.1.latency)
      (Function.uncurry (Function.uncurry (Function.uncurry meets)))) :=
  ⟨decides (fun input => Pace.meets_index input.1.1.1 input.1.1.2 input.1.2 input.2)
    ⟨(((⟨1, 1, by decide, by decide⟩, ⟨0⟩), 0), ⟨0⟩), by decide⟩
    ⟨(((⟨1, 1, by decide, by decide⟩, ⟨0⟩), 0), ⟨1⟩), by decide⟩⟩

theorem Pace_meets_registered : Regula.RegisteredDecision @Pace.meets := ⟨⟩

theorem json_scan :
    Regula.ExecutableContract Json.Numeral.scan (fun scan =>
      Regula.DecidesSoundly (fun found => found.isSome = true)
        (fun text : List Char => ∃ (parts : Json.Numeral) (rest : List Char),
          parts.Formed ∧ text = parts.chars ++ rest)
        scan) :=
  ⟨{ sound := fun text accepted => by
       obtain ⟨⟨parts, rest⟩, same⟩ := Option.isSome_iff_exists.mp accepted
       exact ⟨parts, rest, Json.Numeral.scan_formed same⟩
     accepted := ⟨['0'], by
       have hscan : Json.Numeral.scan ['0'] = some (⟨false, ['0'], none, none⟩, []) :=
         Json.Numeral.scan_chars ⟨false, ['0'], none, none⟩
           ⟨Or.inl rfl, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
       rw [hscan]
       rfl⟩ }⟩

theorem Json_Numeral_scan_registered : Regula.RegisteredDecision @Json.Numeral.scan := ⟨⟩

theorem json_numeral :
    Regula.ExecutableContract Json.Value.numeral
      (Regula.Decides (fun found => found.isSome = true) Json.Value.Numeric) :=
  ⟨decides
    (fun value => by
      constructor
      · intro found
        obtain ⟨parts, same⟩ := Option.isSome_iff_exists.mp found
        exact ⟨parts, (Json.Value.numeral_iff value parts).mp same⟩
      · rintro ⟨parts, formed⟩
        rw [(Json.Value.numeral_iff value parts).mpr formed]
        rfl)
    ⟨.number (String.ofList ['0']), ⟨false, ['0'], none, none⟩,
      ⟨Or.inl rfl, fun _ wrong => (nomatch wrong), fun _ wrong => (nomatch wrong)⟩, rfl⟩
    ⟨.null, fun ⟨_, _, wrong⟩ => nomatch wrong⟩⟩

theorem Json_Value_numeral_registered : Regula.RegisteredDecision @Json.Value.numeral := ⟨⟩

theorem json_member :
    Regula.ExecutableContract Json.Value.member (fun member =>
      Regula.Decides (fun found => found.isSome = true)
        (fun input : String × Json.Value =>
          ∃ inner : Json.Value, Json.Value.Member input.1 input.2 inner)
        (Function.uncurry member)) :=
  ⟨decides
    (fun input => by
      show (input.2.member input.1).isSome = true ↔ _
      constructor
      · intro found
        obtain ⟨inner, same⟩ := Option.isSome_iff_exists.mp found
        exact ⟨inner, (Json.Value.member_iff input.1 input.2 inner).mp same⟩
      · rintro ⟨inner, member⟩
        rw [(Json.Value.member_iff input.1 input.2 inner).mpr member]
        rfl)
    ⟨("a", .object [("a", .null)]), .null, [], [], rfl, fun _ wrong => (nomatch wrong)⟩
    ⟨("a", .null), fun ⟨_, _, _, wrong, _⟩ => nomatch wrong⟩⟩

theorem Json_Value_member_registered : Regula.RegisteredDecision @Json.Value.member := ⟨⟩

theorem json_parse :
    Regula.ExecutableContract Json.parse
      (Regula.DecidesCompletely (fun result => result.isOk = true)
        (fun text : String => ∃ request : Json.Request,
          request.Simple ∧ text = String.ofList request.chars)) :=
  ⟨{ complete := fun text ⟨request, simple, same⟩ => by
       rw [same, Json.parse_request request simple]
       rfl
     refused := ⟨"", by simp [Json.parse_empty]⟩ }⟩

theorem Json_parse_registered : Regula.RegisteredDecision @Json.parse := ⟨⟩

theorem json_parse_value :
    Regula.ExecutableContract Json.parse (fun parse =>
      ∀ request : Json.Request, request.Simple →
        parse (String.ofList request.chars) = .ok request.value) :=
  ⟨Json.parse_request⟩

theorem json_parse_text :
    Regula.ExecutableContract Json.parse
      (Regula.DecidesSoundly (fun result => result.isOk = true)
        (fun text : String => ∃ v, Json.Grammar.Text text.toList v)) :=
  ⟨{ sound := fun text accepted => by
       cases parsed : Json.parse text with
       | ok v => exact ⟨v, Json.parse_sound text v parsed⟩
       | error refusal => rw [parsed] at accepted; exact absurd accepted Bool.false_ne_true
     accepted := ⟨"{}", Json.parse_emptyObject⟩ }⟩

theorem json_parse_text_value :
    Regula.ExecutableContract Json.parse (fun parse =>
      ∀ text v, parse text = .ok v → Json.Grammar.Text text.toList v) :=
  ⟨Json.parse_sound⟩

private theorem positional_cons (c : Char) (digits : List Char) :
    ((c :: digits).reverse.zipIdx.map fun place => (place.1.toNat - 48) * 10 ^ place.2).sum =
      (c.toNat - 48) * 10 ^ digits.length +
        (digits.reverse.zipIdx.map fun place => (place.1.toNat - 48) * 10 ^ place.2).sum := by
  simp [List.zipIdx_append, Nat.add_comm]

private theorem digit_test (c : Char) :
    ('0' ≤ c && c ≤ '9') = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp [Char.le_def, UInt32.le_iff_toNat_le]

private theorem digits_fold (total : Nat) (digits : List Char) (n : Nat) :
    digits.foldlM (fun total c =>
        if '0' ≤ c && c ≤ '9' then some (10 * total + (c.toNat - 48)) else none) total =
        some n ↔
      (∀ c ∈ digits, 48 ≤ c.toNat ∧ c.toNat ≤ 57) ∧
        n = total * 10 ^ digits.length +
          (digits.reverse.zipIdx.map fun place => (place.1.toNat - 48) * 10 ^ place.2).sum := by
  induction digits generalizing total with
  | nil =>
    simp only [List.foldlM_nil, List.length_nil, Nat.pow_zero, Nat.mul_one, List.reverse_nil,
      List.zipIdx_nil, List.map_nil, List.sum_nil, Nat.add_zero, List.not_mem_nil,
      false_implies, implies_true, true_and, Option.pure_def, Option.some.injEq]
    exact ⟨Eq.symm, Eq.symm⟩
  | cons c more hold =>
    rw [List.foldlM_cons, positional_cons, List.forall_mem_cons]
    by_cases digit : ('0' ≤ c && c ≤ '9') = true
    · simp only [digit, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
      rw [hold, ← digit_test]
      have arith : (10 * total + (c.toNat - 48)) * 10 ^ more.length +
          (more.reverse.zipIdx.map fun place => (place.1.toNat - 48) * 10 ^ place.2).sum =
          total * 10 ^ (more.length + 1) + ((c.toNat - 48) * 10 ^ more.length +
            (more.reverse.zipIdx.map fun place => (place.1.toNat - 48) * 10 ^ place.2).sum) := by
        rw [Nat.add_mul, Nat.add_assoc, Nat.pow_succ, Nat.mul_comm 10 total, Nat.mul_assoc,
          Nat.mul_comm 10]
      simp [digit, arith, List.length_cons]
    · have refused : ('0' ≤ c && c ≤ '9') = false := by simpa using digit
      rw [← digit_test]
      simp [refused]

private theorem read_iff (text : String) (n : Nat) :
    Digits.read text = some n ↔ Digits.Spelled text n := by
  unfold Digits.read Digits.Spelled
  split
  · rename_i empty
    simp [empty]
  · rename_i head tail split
    rw [digits_fold, split]
    simp

private theorem natural_iff (text : String) (n : Nat) :
    Digits.natural text = some n ↔ Digits.Natural text n := by
  have notDigit : ¬ (48 ≤ ('+' : Char).toNat ∧ ('+' : Char).toNat ≤ 57) := by decide
  unfold Digits.natural
  split
  · rename_i digits plus
    rw [read_iff]
    unfold Digits.Spelled Digits.Natural
    rw [String.toList_ofList, plus]
    constructor
    · rintro ⟨nonempty, each, value⟩
      exact ⟨['+'], digits, .inr rfl, nonempty, each, rfl, value⟩
    · rintro ⟨sign, others, unsigned | signed, nonempty, each, spelled, value⟩
      · subst unsigned
        cases others with
        | nil => exact absurd rfl nonempty
        | cons c more =>
          simp only [List.nil_append, List.cons.injEq] at spelled
          exact absurd (spelled.1 ▸ each c (by simp)) notDigit
      · subst signed
        simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at spelled
        exact ⟨spelled ▸ nonempty, spelled ▸ each, spelled ▸ value⟩
  · rename_i unsigned
    rw [read_iff]
    unfold Digits.Spelled Digits.Natural
    constructor
    · rintro ⟨nonempty, each, value⟩
      exact ⟨[], text.toList, .inl rfl, nonempty, each, rfl, value⟩
    · rintro ⟨sign, digits, unsigned' | signed, nonempty, each, spelled, value⟩
      · subst unsigned'
        simp only [List.nil_append] at spelled
        exact ⟨spelled ▸ nonempty, spelled ▸ each, spelled ▸ value⟩
      · subst signed
        exact absurd spelled (unsigned digits)

theorem digits_read : Regula.ExecutableContract Digits.read
    (Regula.Decides (·.isSome = true) (fun text => ∃ n, Digits.Spelled text n)) :=
  ⟨decides
    (fun text => Option.isSome_iff_exists.trans (exists_congr fun n => read_iff text n))
    ⟨"0", 0, by simp, by simp, by simp⟩
    ⟨"", fun ⟨_, nonempty, _⟩ => nonempty (by simp)⟩⟩

theorem Digits_read_registered : Regula.RegisteredDecision @Digits.read := ⟨⟩

theorem digits_read_value : Regula.ExecutableContract Digits.read (fun read =>
    ∀ text n, read text = some n ↔ Digits.Spelled text n) :=
  ⟨read_iff⟩

theorem digits_natural : Regula.ExecutableContract Digits.natural
    (Regula.Decides (·.isSome = true) (fun text => ∃ n, Digits.Natural text n)) :=
  ⟨decides
    (fun text => Option.isSome_iff_exists.trans (exists_congr fun n => natural_iff text n))
    ⟨"0", 0, [], ['0'], .inl rfl, by simp, by simp, by simp, by simp⟩
    ⟨"", fun ⟨_, sign, digits, _, nonempty, _, spelled, _⟩ => nonempty (by simp_all)⟩⟩

theorem Digits_natural_registered : Regula.RegisteredDecision @Digits.natural := ⟨⟩

theorem digits_natural_value : Regula.ExecutableContract Digits.natural (fun natural =>
    ∀ text n, natural text = some n ↔ Digits.Natural text n) :=
  ⟨natural_iff⟩

private theorem integer_iff (text : String) (z : Int) :
    Digits.integer text = some z ↔ Digits.Integer text z := by
  have notDigit : ∀ c : Char, c = '+' ∨ c = '-' → ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
    rintro c (rfl | rfl) <;> decide
  unfold Digits.integer Digits.Integer
  split
  · rename_i digits minus
    simp only [Option.map_eq_some_iff, read_iff, Digits.Spelled, String.toList_ofList, minus]
    constructor
    · rintro ⟨n, ⟨nonempty, each, value⟩, rfl⟩
      exact ⟨['-'], digits, .inr (.inr rfl), nonempty, each, rfl, by subst value; simp⟩
    · rintro ⟨sign, others, unsigned | plus | signed, nonempty, each, spelled, value⟩
      · subst unsigned
        cases others with
        | nil => exact absurd rfl nonempty
        | cons c more =>
          simp only [List.nil_append, List.cons.injEq] at spelled
          exact absurd (spelled.1 ▸ each c (by simp)) (notDigit '-' (.inr rfl))
      · subst plus
        simp at spelled
      · subst signed
        simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at spelled
        subst spelled
        exact ⟨_, ⟨nonempty, each, rfl⟩, by subst value; simp⟩
  · rename_i digits plus
    simp only [Option.map_eq_some_iff, read_iff, Digits.Spelled, String.toList_ofList, plus]
    constructor
    · rintro ⟨n, ⟨nonempty, each, value⟩, rfl⟩
      exact ⟨['+'], digits, .inr (.inl rfl), nonempty, each, rfl, by subst value; simp⟩
    · rintro ⟨sign, others, unsigned | plus | signed, nonempty, each, spelled, value⟩
      · subst unsigned
        cases others with
        | nil => exact absurd rfl nonempty
        | cons c more =>
          simp only [List.nil_append, List.cons.injEq] at spelled
          exact absurd (spelled.1 ▸ each c (by simp)) (notDigit '+' (.inl rfl))
      · subst plus
        simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at spelled
        subst spelled
        exact ⟨_, ⟨nonempty, each, rfl⟩, by subst value; simp⟩
      · subst signed
        simp at spelled
  · rename_i minus plus
    simp only [Option.map_eq_some_iff, read_iff, Digits.Spelled]
    constructor
    · rintro ⟨n, ⟨nonempty, each, value⟩, rfl⟩
      exact ⟨[], text.toList, .inl rfl, nonempty, each, rfl, by subst value; simp⟩
    · rintro ⟨sign, digits, unsigned | signed | negated, nonempty, each, spelled, value⟩
      · subst unsigned
        simp only [List.nil_append] at spelled
        subst spelled
        exact ⟨_, ⟨nonempty, each, rfl⟩, by subst value; simp⟩
      · subst signed
        exact absurd spelled (plus digits)
      · subst negated
        exact absurd spelled (minus digits)

theorem digits_integer : Regula.ExecutableContract Digits.integer
    (Regula.Decides (·.isSome = true) (fun text => ∃ z, Digits.Integer text z)) :=
  ⟨decides
    (fun text => Option.isSome_iff_exists.trans (exists_congr fun z => integer_iff text z))
    ⟨"-0", 0, ['-'], ['0'], .inr (.inr rfl), by simp, by simp, by simp, by simp⟩
    ⟨"-", fun ⟨_, sign, digits, signs, nonempty, each, spelled, _⟩ => by
      rcases signs with rfl | rfl | rfl <;> cases digits <;> simp at nonempty spelled
      obtain ⟨rfl, rfl⟩ := spelled
      exact absurd (each '-' (by simp)) (by decide)⟩⟩

theorem Digits_integer_registered : Regula.RegisteredDecision @Digits.integer := ⟨⟩

theorem digits_integer_value : Regula.ExecutableContract Digits.integer (fun integer =>
    ∀ text z, integer text = some z ↔ Digits.Integer text z) :=
  ⟨integer_iff⟩

theorem aggregate_all : Regula.ExecutableContract Agreement.aggregateAll
    (Regula.Decides (·.isSome = true)
      (fun ratios : List (Option Agreement.Ratio) => ∀ ratio ∈ ratios, ratio.isSome = true)) :=
  ⟨decides
    (fun ratios => by
      induction ratios with
      | nil => simp [Agreement.aggregateAll]
      | cons head tail ih =>
        cases head with
        | none => simp [Agreement.aggregateAll]
        | some ratio => simpa [Agreement.aggregateAll] using ih)
    ⟨[], by simp⟩ ⟨[none], by simp⟩⟩

theorem Agreement_aggregateAll_registered : Regula.RegisteredDecision @Agreement.aggregateAll := ⟨⟩

theorem aggregate_ratio : Regula.ExecutableContract Agreement.Aggregate.ratio
    (Regula.Decides (·.isSome = true)
      (fun aggregate : Agreement.Aggregate =>
        0 < aggregate.questions * aggregate.denominator)) :=
  ⟨decides (fun _ => dite_isSome _)
    ⟨Agreement.Aggregate.empty.add ⟨0, 1, by decide, by decide⟩, by decide⟩
    ⟨.empty, by decide⟩⟩

theorem Agreement_Aggregate_ratio_registered :
    Regula.RegisteredDecision @Agreement.Aggregate.ratio := ⟨⟩

theorem Interval32_orderedDecidable_registered :
    Regula.RegisteredDecision @Interval32.orderedDecidable := ⟨⟩

theorem Binary32_positiveDecidable_registered :
    Regula.RegisteredDecision @Binary32.positiveDecidable := ⟨⟩

theorem Binary32_instDecidableFinite_registered :
    Regula.RegisteredDecision @Binary32.instDecidableFinite := ⟨⟩

theorem Binary64_instDecidableFinite_registered :
    Regula.RegisteredDecision @Binary64.instDecidableFinite := ⟨⟩

theorem Interval32_instDecidableContains_registered :
    Regula.RegisteredDecision @Interval32.instDecidableContains := ⟨⟩

theorem Features_instDecidableRecent_registered :
    Regula.RegisteredDecision @Features.instDecidableRecent := ⟨⟩

theorem Features_instDecidableDominates_registered :
    Regula.RegisteredDecision @Features.instDecidableDominates := ⟨⟩

theorem Lifetime_instDecidableLegalSum_registered :
    Regula.RegisteredDecision @Lifetime.instDecidableLegalSum := ⟨⟩

theorem Binary32_instDecidableNegative_registered :
    Regula.RegisteredDecision @Binary32.instDecidableNegative := ⟨⟩

theorem Binary32_instDecidableIsNaN_registered :
    Regula.RegisteredDecision @Binary32.instDecidableIsNaN := ⟨⟩

theorem Binary32_instDecidableLess_registered :
    Regula.RegisteredDecision @Binary32.instDecidableLess := ⟨⟩

theorem Binary64_instDecidableIsNaN_registered :
    Regula.RegisteredDecision @Binary64.instDecidableIsNaN := ⟨⟩

theorem Binary64_instDecidableLess_registered :
    Regula.RegisteredDecision @Binary64.instDecidableLess := ⟨⟩

theorem Handcrafted_instDecidableResumable_registered :
    Regula.RegisteredDecision @Handcrafted.instDecidableResumable := ⟨⟩

theorem bounded_admit : Regula.ExecutableContract Bounded32.admit (fun admit =>
    Regula.Decides (· = true)
      (fun input : Interval32 × Binary32 => input.1.Contains input.2)
      (Regula.Dependent.isSome fun input : Interval32 × Binary32 => admit input.1 input.2)) :=
  ⟨present (fun input => accepts_iff (Bounded32.admit_refuses input.1 input.2))
    ⟨(point, .zero), by decide⟩ ⟨(point, ⟨0x7fc00000⟩), by decide⟩⟩

theorem Bounded32_admit_registered : Regula.RegisteredDecision @Bounded32.admit := ⟨⟩

theorem weight_admit : Regula.ExecutableContract Weight.admit (fun admit =>
    Regula.Decides (· = true)
      (fun input : ValueRule × Binary32 => input.1.domain.range.Contains input.2)
      (Regula.Dependent.isSome fun input : ValueRule × Binary32 => admit input.1 input.2)) :=
  ⟨present (fun input => accepts_iff (weight_admit_refuses input.1 input.2))
    ⟨(.differential, .zero), ValueRule.differential.domain.zeroLegal⟩
    ⟨(.differential, ⟨0x7fc00000⟩), fun legal => absurd legal.1 (by decide)⟩⟩

theorem Weight_admit_registered : Regula.RegisteredDecision @Weight.admit := ⟨⟩

theorem feature_index_admit : Regula.ExecutableContract FeatIdx.admit (fun admit =>
    Regula.Decides (· = true)
      (fun input : Dimension × UInt32 => input.2.toNat < input.1.capacity)
      (Regula.Dependent.isSome fun input : Dimension × UInt32 => admit input.1 input.2)) :=
  ⟨present
    (fun input => (accepts_iff_not (feature_index_admit_refuses input.1 input.2)).trans
      Nat.not_le)
    ⟨(narrow, 0), by decide⟩ ⟨(narrow, 1), by decide⟩⟩

theorem FeatIdx_admit_registered : Regula.RegisteredDecision @FeatIdx.admit := ⟨⟩

theorem action_admit : Regula.ExecutableContract Action.admit (fun admit =>
    Regula.Decides (· = true) (fun input : Nat × Nat => input.2 < input.1)
      (Regula.Dependent.isSome fun input : Nat × Nat => admit input.1 input.2)) :=
  ⟨present (fun input => (accepts_iff_not (Action.admit_none input.1 input.2)).trans Nat.not_le)
    ⟨(1, 0), by decide⟩ ⟨(0, 0), by decide⟩⟩

theorem Action_admit_registered : Regula.RegisteredDecision @Action.admit := ⟨⟩

theorem rails_admit : Regula.ExecutableContract StepSizeRails.admit (fun admit =>
    ∀ config : Acorn.Config, (admit config).isSome = true) :=
  ⟨fun config => Option.isSome_iff_ne_none.mpr (rails_admission_total config)⟩

structure SquaredAdmit where
  envelope : Nat
  forecast : Binary32
  outcome : Binary32

theorem squared_admit : Regula.ExecutableContract Agreement.admitSquared (fun admit =>
    Regula.Decides (· = true)
      (fun input : SquaredAdmit => input.forecast.Finite ∧ input.outcome.Finite ∧
        Agreement.squaredUnits input.forecast input.outcome ≤ input.envelope ^ 2)
      (Regula.Dependent.isSome fun input : SquaredAdmit =>
        admit input.envelope input.forecast input.outcome)) :=
  ⟨present
    (fun input => by
      unfold Agreement.admitSquared
      by_cases finite : input.forecast.Finite ∧ input.outcome.Finite
      · rw [ite_eq_left finite, dite_isSome, Nat.lt_succ_iff]
        exact ⟨fun within => ⟨finite.1, finite.2, within⟩, fun accepted => accepted.2.2⟩
      · rw [ite_eq_right finite]
        exact ⟨fun accepted => by simp at accepted,
          fun accepted => absurd ⟨accepted.1, accepted.2.1⟩ finite⟩)
    ⟨⟨0, .zero, .zero⟩, by decide⟩ ⟨⟨0, ⟨0x7fc00000⟩, .zero⟩, by decide⟩⟩

theorem Agreement_admitSquared_registered : Regula.RegisteredDecision @Agreement.admitSquared := ⟨⟩

theorem squared_admit_value : Regula.ExecutableContract Agreement.admitSquared (fun admit =>
    ∀ (envelope : Nat) (forecast outcome : Binary32) (sample : Fin (envelope ^ 2 + 1)),
      admit envelope forecast outcome = some sample →
        sample.val = Agreement.squaredUnits forecast outcome) :=
  ⟨Agreement.admitSquared_exact⟩

theorem event_admit : Regula.ExecutableContract Event.admit (fun admit =>
    Regula.Decides (· = true)
      (fun input : Features.Config × (UInt64 × UInt16) =>
        ∃ event : Event input.1, input.2 = event.words)
      (Regula.Dependent.isSome fun input : Features.Config × (UInt64 × UInt16) =>
        admit input.1 input.2)) :=
  ⟨.of_iff (fun input => written (fun _ => Event.words_roundtrip _) Event.admit_words input.2)
    ⟨(bank, (0, 0)), by decide⟩ ⟨(bank, (0, 1)), by decide⟩⟩

theorem Event_admit_registered : Regula.RegisteredDecision @Event.admit := ⟨⟩

theorem event_admit_value : Regula.ExecutableContract Event.admit (fun admit =>
    ∀ (config : Features.Config) (event : Event config),
      admit config event.words = some event) :=
  ⟨fun _ => Event.words_roundtrip⟩

theorem last_admit : Regula.ExecutableContract admitLast (fun admit =>
    Regula.Decides (· = true)
      (fun input : Features.Config × LastWords =>
        ∃ last : Option (Event input.1), input.2 = lastWords last)
      (Regula.Dependent.isSome fun input : Features.Config × LastWords =>
        admit input.1 input.2)) :=
  ⟨.of_iff (fun input => written (fun _ => admitLast_roundtrip _) admitLast_words input.2)
    ⟨(bank, (0, 0, 0)), by decide⟩ ⟨(bank, (2, 0, 0)), by decide⟩⟩

theorem admitLast_registered : Regula.RegisteredDecision @admitLast := ⟨⟩

theorem last_admit_value : Regula.ExecutableContract admitLast (fun admit =>
    ∀ (config : Features.Config) (last : Option (Event config)),
      admit config (lastWords last) = some last) :=
  ⟨fun _ => admitLast_roundtrip⟩

structure ProgressAdmit where
  config : Features.Config
  clock : UInt64
  raw : ProgressWords

theorem progress_admit : Regula.ExecutableContract Progress.admit (fun admit =>
    Regula.Decides (· = true)
      (fun input : ProgressAdmit => ∃ progress : Progress input.config,
        input.clock = progress.clock ∧ input.raw = progress.words)
      (Regula.Dependent.isSome fun input : ProgressAdmit =>
        admit input.config input.clock input.raw)) :=
  ⟨.of_iff
    (fun input => by
      change (Progress.admit input.config input.clock input.raw).isSome = true ↔ _
      constructor
      · intro accepted
        obtain ⟨progress, admitted⟩ := Option.isSome_iff_exists.mp accepted
        exact ⟨progress, Progress.admit_words _ _ _ admitted⟩
      · rintro ⟨progress, clock, words⟩
        rw [clock, words, Progress.words_roundtrip]
        rfl)
    ⟨⟨bank, 0, (Progress.initial bank).words⟩,
      by
        change (Progress.admit bank 0 (Progress.initial bank).words).isSome = true
        rw [← Progress.initial_clock bank, Progress.words_roundtrip]
        rfl⟩
    ⟨⟨bank, 0, ⟨0, 0, 0, (0, 0, 0), []⟩⟩,
      by simp [Regula.Dependent.isSome, Progress.admit_empty_units]⟩⟩

theorem Progress_admit_registered : Regula.RegisteredDecision @Progress.admit := ⟨⟩

theorem progress_admit_value : Regula.ExecutableContract Progress.admit (fun admit =>
    ∀ (config : Features.Config) (progress : Progress config),
      admit config progress.clock progress.words = some progress) :=
  ⟨fun _ => Progress.words_roundtrip⟩

structure AssignmentAdmit where
  dimension : Dimension
  config : Features.Config
  raw : AssignmentWords

theorem assignment_admit : Regula.ExecutableContract Assignment.admit (fun admit =>
    Regula.Decides (· = true)
      (fun input : AssignmentAdmit => ∃ assignment : Assignment input.config,
        input.raw = assignment.words input.dimension)
      (Regula.Dependent.isSome fun input : AssignmentAdmit =>
        admit input.dimension input.config input.raw)) :=
  ⟨.of_iff
    (fun input => written (fun _ => Assignment.words_roundtrip input.dimension _)
      (Assignment.admit_words input.dimension) input.raw)
    ⟨⟨narrow, bank, Assignment.words narrow (.neutral : Assignment bank)⟩,
      by simp [Regula.Dependent.isSome, Assignment.words_roundtrip]⟩
    ⟨⟨narrow, bank, ⟨2, 0, 0, 0⟩⟩,
      by simp [Regula.Dependent.isSome, Assignment.admit_bad_tag]⟩⟩

theorem Assignment_admit_registered : Regula.RegisteredDecision @Assignment.admit := ⟨⟩

theorem assignment_admit_value : Regula.ExecutableContract Assignment.admit (fun admit =>
    ∀ (dimension : Dimension) (config : Features.Config) (assignment : Assignment config),
      admit dimension config (assignment.words dimension) = some assignment) :=
  ⟨fun dimension _ => Assignment.words_roundtrip dimension⟩

theorem assignment_distinct : Regula.ExecutableContract @Assignment.distinct (fun test =>
    Regula.Decides (· = true)
      (fun input : (config : Features.Config) ×
          Vector (Assignment config) Acorn.FeatureConstants.skillCount =>
        ∀ (left right : Fin Acorn.FeatureConstants.skillCount)
          (unit : Fin input.1.units.count) (first second : Bonus),
          input.2[left.val] = .selected unit first →
            input.2[right.val] = .selected unit second → left = right)
      (fun input : (config : Features.Config) ×
          Vector (Assignment config) Acorn.FeatureConstants.skillCount =>
        @test input.1 input.2)) :=
  ⟨decides
    (fun input => by
      show Assignment.distinct input.2 = true ↔ _
      rw [Assignment.distinct_iff]
      constructor
      · intro distinct left right unit first second held other
        exact distinct left right unit (by rw [held]; rfl) (by rw [other]; rfl)
      · intro distinct left right unit held other
        cases first : input.2[left.val] with
        | neutral =>
          rw [first] at held
          contradiction
        | selected leftUnit leftBonus =>
          cases second : input.2[right.val] with
          | neutral =>
            rw [second] at other
            contradiction
          | selected rightUnit rightBonus =>
            rw [first] at held
            rw [second] at other
            cases held
            cases other
            exact distinct left right _ leftBonus rightBonus first second)
    ⟨⟨bank, .replicate _ .neutral⟩, fun left right unit first second held => by
      simp at held⟩
    ⟨⟨bank, .replicate _ chosen⟩, fun distinct =>
      absurd (distinct ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ spark spark
        (by simp [chosen]) (by simp [chosen])) (by decide)⟩⟩

theorem Assignment_distinct_registered : Regula.RegisteredDecision @Assignment.distinct := ⟨⟩

private theorem holds_selected {config : Features.Config} (unit : Fin config.units.count)
    (assignment : Assignment config) :
    assignment.holds unit = true ↔ ∃ bonus, assignment = .selected unit bonus := by
  cases assignment with
  | neutral => simp [Assignment.holds]
  | selected other bonus =>
    simp only [Assignment.holds, beq_iff_eq, Assignment.selected.injEq]
    exact ⟨fun same => ⟨bonus, same, rfl⟩, fun ⟨_, same, _⟩ => same⟩

structure AssignmentHolds where
  config : Features.Config
  unit : Fin config.units.count
  assignment : Assignment config

theorem assignment_holds : Regula.ExecutableContract @Assignment.holds (fun test =>
    Regula.Decides (· = true)
      (fun input : AssignmentHolds => ∃ bonus, input.assignment = .selected input.unit bonus)
      (fun input : AssignmentHolds => @test input.config input.unit input.assignment)) :=
  ⟨decides (fun input => holds_selected input.unit input.assignment)
    ⟨⟨bank, ⟨0, by decide⟩, chosen⟩, spark, rfl⟩
    ⟨⟨bank, ⟨0, by decide⟩, .neutral⟩, fun ⟨_, same⟩ => nomatch same⟩⟩

theorem Assignment_holds_registered : Regula.RegisteredDecision @Assignment.holds := ⟨⟩

structure AssignmentSame where
  config : Features.Config
  left : Assignment config
  right : Assignment config

theorem assignment_same : Regula.ExecutableContract @Assignment.same (fun test =>
    Regula.Decides (· = true)
      (fun input : AssignmentSame => input.left.identity = input.right.identity)
      (fun input : AssignmentSame => @test input.config input.left input.right)) :=
  ⟨decides (fun input => Assignment.same_iff input.left input.right)
    ⟨⟨bank, .neutral, .neutral⟩, rfl⟩ ⟨⟨bank, .neutral, chosen⟩, fun same => nomatch same⟩⟩

theorem Assignment_same_registered : Regula.RegisteredDecision @Assignment.same := ⟨⟩

structure InterestSame where
  config : Features.Config
  interest : Features.Interest config
  target : Assignment config

theorem interest_same : Regula.ExecutableContract @Features.Interest.sameAssignment (fun test =>
    Regula.Decides (· = true)
      (fun input : InterestSame =>
        ∃ prior, input.interest = .learned prior ∧ prior.identity = input.target.identity)
      (fun input : InterestSame => @test input.config input.interest input.target)) :=
  ⟨decides (fun input => Features.Interest.sameAssignment_iff input.interest input.target)
    ⟨⟨bank, .learned .neutral, .neutral⟩, .neutral, rfl, rfl⟩
    ⟨⟨bank, .learned .neutral, chosen⟩, fun ⟨prior, learned, same⟩ => by
      cases learned
      exact nomatch same⟩⟩

theorem Features_Interest_sameAssignment_registered :
    Regula.RegisteredDecision @Features.Interest.sameAssignment := ⟨⟩

theorem less_useful : Regula.ExecutableContract @Features.Lifecycle.lessUseful (fun test =>
    ∀ {shape actions config criterion dimension discounts}
      (state : Features.Lifecycle shape actions config criterion dimension discounts)
      (unit other : Fin config.units.count),
      test state unit other = true ↔
        state.progress.units[unit.val].utility.value.key <
          state.progress.units[other.val].utility.value.key) :=
  ⟨Features.Lifecycle.lessUseful_iff⟩

structure Consistent where
  count : Word.Count
  snapshot : PolicySnapshot count
  behaviour : Vector Binary32 count.word.toNat

theorem snapshot_consistent : Regula.ExecutableContract @PolicySnapshot.consistent (fun test =>
    Regula.Decides (· = true)
      (fun input : Consistent => input.snapshot.probabilities = input.behaviour)
      (fun input : Consistent => @test input.count input.snapshot input.behaviour)) :=
  ⟨decides (fun input => PolicySnapshot.consistent_iff input.snapshot input.behaviour)
    ⟨⟨metaCount, level, level.probabilities⟩, rfl⟩
    ⟨⟨metaCount, level, Vector.replicate _ .zero⟩, by
      intro h
      have h0 := congrArg (·.get ⟨0, by decide⟩) h
      simp only [level, PolicySnapshot.probabilities_def, PolicySnapshot.candidates_def,
        PolicySnapshot.best_def] at h0
      exact absurd h0 (by decide +kernel)⟩⟩

theorem PolicySnapshot_consistent_registered :
    Regula.RegisteredDecision @PolicySnapshot.consistent := ⟨⟩

structure AssignmentUsing where
  dimension : Dimension
  config : Features.Config
  slot : Fin config.units.count → FeatIdx dimension
  raw : AssignmentWords

theorem assignment_admit_using : Regula.ExecutableContract Assignment.admitUsing (fun admit =>
    Regula.Decides (· = true)
      (fun input : AssignmentUsing => ∃ assignment : Assignment input.config,
        input.raw = Assignment.wordsUsing input.slot assignment)
      (Regula.Dependent.isSome fun input : AssignmentUsing =>
        admit input.dimension input.config input.slot input.raw)) :=
  ⟨.of_iff
    (fun input => written (fun _ => Assignment.wordsUsing_roundtrip input.dimension input.slot _)
      (Assignment.admitUsing_words input.dimension input.slot) input.raw)
    ⟨⟨narrow, bank, fun _ => ⟨0, by decide⟩,
      Assignment.wordsUsing (fun _ => ⟨0, by decide⟩ : Fin bank.units.count → FeatIdx narrow)
        (.neutral : Assignment bank)⟩,
      by
        change (Assignment.admitUsing narrow bank _ _).isSome = true
        rw [Assignment.wordsUsing_roundtrip]
        rfl⟩
    ⟨⟨narrow, bank, fun _ => ⟨0, by decide⟩, ⟨2, 0, 0, 0⟩⟩,
      by simp [Regula.Dependent.isSome, Assignment.admitUsing_bad_tag]⟩⟩

theorem Assignment_admitUsing_registered : Regula.RegisteredDecision @Assignment.admitUsing := ⟨⟩

theorem assignment_admit_using_value :
    Regula.ExecutableContract Assignment.admitUsing (fun admit =>
      ∀ (dimension : Dimension) (config : Features.Config)
        (slot : Fin config.units.count → FeatIdx dimension) (assignment : Assignment config),
        admit dimension config slot (Assignment.wordsUsing slot assignment) = some assignment) :=
  ⟨fun dimension _ => Assignment.wordsUsing_roundtrip dimension⟩

structure ControllerStep where
  config : Acorn.Config
  dimension : Dimension
  actions : Nat
  controller : Controller config dimension actions
  features : SwiftTd.ActiveSet dimension
  raw : Nat
  reward : Binary32

theorem controller_step_raw : Regula.ExecutableContract @Controller.stepRaw (fun step =>
    Regula.Decides (· = true) (fun input : ControllerStep => input.raw < input.actions)
      (Regula.Dependent.isSome fun input : ControllerStep =>
        @step input.config input.dimension input.actions input.controller input.features
          input.raw input.reward)) :=
  ⟨present
    (fun input => by
      rw [Controller.stepRaw_def]
      unfold Action.admit
      by_cases inside : input.raw < input.actions <;> simp [inside])
    ⟨⟨⟨.control, .differential⟩, narrow, 1, .initial _ _ _, .empty _, 0, .zero⟩, by decide⟩
    ⟨⟨⟨.control, .differential⟩, narrow, 1, .initial _ _ _, .empty _, 1, .zero⟩, by decide⟩⟩

theorem Controller_stepRaw_registered : Regula.RegisteredDecision @Controller.stepRaw := ⟨⟩

structure AgentRestore where
  interface : Interface
  profile : FeatureProfile
  config : Features.Config
  criterion : Criterion
  dimension : Dimension
  planning : PlanningSelection
  state : Agent interface profile config criterion dimension planning
  image : AgentImage interface profile config criterion dimension

theorem agent_restore : Regula.ExecutableContract @Agent.restore (fun restore =>
    Regula.Decides (· = true) (fun input : AgentRestore => Resumable input.profile)
      (Regula.Dependent.isSome fun input : AgentRestore =>
        @restore input.interface input.profile input.config input.criterion input.dimension
          input.planning input.state input.image)) :=
  ⟨present
    (fun input => by
      rw [← resumable_iff]
      cases supported : input.profile.checkpointSupported <;> simp [Agent.restore, supported])
    ⟨⟨Grid.interface, resumable, bank, .discounted, narrow, .none, .initial _ _ _ _ _ _,
      (Agent.initial _ _ _ _ _ PlanningSelection.none).image⟩, rfl, rfl, rfl, rfl⟩
    ⟨⟨Grid.interface, primitive, bank, .discounted, narrow, .none, .initial _ _ _ _ _ _,
      (Agent.initial _ _ _ _ _ PlanningSelection.none).image⟩,
      fun supported => nomatch supported.1⟩⟩

theorem Agent_restore_registered : Regula.RegisteredDecision @Agent.restore := ⟨⟩

structure PredictionAdvance where
  profile : FeatureProfile
  criterion : Criterion
  dimension : Dimension
  state : PredictionControl Grid.interface profile criterion dimension
  config : Features.Config
  bank : Bank Host.patchShape config
  obs : Host.Observation
  reward : Binary32
  raw : Nat
  own : Bool

theorem prediction_advance_raw :
    Regula.ExecutableContract @PredictionControl.advanceRaw (fun advance =>
      Regula.Decides (· = true)
        (fun input : PredictionAdvance => input.raw < Acorn.FeatureConstants.primitiveCount)
        (Regula.Dependent.isSome fun input : PredictionAdvance =>
          @advance input.profile input.criterion input.dimension input.state input.config
            input.bank input.obs input.reward input.raw input.own)) :=
  ⟨present
    (fun input => by
      change ((Action.admit Acorn.FeatureConstants.primitiveCount input.raw).map _).isSome =
        true ↔ _
      cases admitted : Action.admit Acorn.FeatureConstants.primitiveCount input.raw with
      | none =>
        have outside := (Action.admit_none _ _).mp admitted
        exact ⟨fun present => absurd present Bool.false_ne_true,
          fun inside => absurd inside (Nat.not_lt.mpr outside)⟩
      | some action =>
        have inside : ¬Acorn.FeatureConstants.primitiveCount ≤ input.raw := fun outside =>
          absurd ((Action.admit_none _ _).mpr outside) (by simp [admitted])
        exact ⟨fun _ => Nat.lt_of_not_le inside, fun _ => rfl⟩)
    ⟨⟨resumable, .discounted, narrow, .initial _ _ _ _, bank, .initial _ _, blank, .zero, 0,
      false⟩, by decide⟩
    ⟨⟨resumable, .discounted, narrow, .initial _ _ _ _, bank, .initial _ _, blank, .zero,
      Acorn.FeatureConstants.primitiveCount, false⟩, by decide⟩⟩

theorem PredictionControl_advanceRaw_registered :
    Regula.RegisteredDecision @PredictionControl.advanceRaw := ⟨⟩

structure CandidateWeight where
  dimension : Dimension
  config : Features.Config
  weights : WeightArray (.discounted .g99) dimension
  unit : Fin config.units.count

theorem candidate_of_weight : Regula.ExecutableContract @candidateOfWeight (fun admit =>
    Regula.Decides (· = true)
      (fun input : CandidateWeight =>
        0 < (input.weights.get (unitFeature input.dimension input.config input.unit)).value.key)
      (Regula.Dependent.isSome fun input : CandidateWeight =>
        @admit input.dimension input.config input.weights input.unit)) :=
  ⟨present (fun _ => @dite_isSome _ _ (Binary32.positiveDecidable _) _)
    ⟨⟨double, pair, split, ⟨0, by decide⟩⟩, by decide⟩
    ⟨⟨double, pair, split, ⟨1, by decide⟩⟩, by decide⟩⟩

theorem candidateOfWeight_registered : Regula.RegisteredDecision @candidateOfWeight := ⟨⟩

theorem candidate_of_weight_value : Regula.ExecutableContract @candidateOfWeight (fun admit =>
    ∀ (dimension : Dimension) (config : Features.Config)
      (weights : WeightArray (.discounted .g99) dimension) (unit : Fin config.units.count)
      (candidate : Candidate config), @admit dimension config weights unit = some candidate →
        candidate.key =
          (weights.get (unitFeature dimension config candidate.unit)).value.bits.toNat) :=
  ⟨candidateOfWeight_key⟩

private theorem held_selected {config : Features.Config} (interest : Interest config)
    (unit : Fin config.units.count) (bonus : Bonus) :
    interest.held = .selected unit bonus ↔ interest = .learned (.selected unit bonus) := by
  cases interest with
  | learned assignment =>
    rw [Interest.held_learned]
    exact ⟨fun same => congrArg Interest.learned same, fun same => Interest.learned.inj same⟩
  | declared origin tag =>
    rw [Interest.held_declared]
    exact ⟨(fun same => nomatch same), (fun same => nomatch same)⟩

def Replaceable {shape : PatchShape} {actions : Word.Count} {config : Features.Config}
    {criterion : Criterion} {dimension : Dimension} {discounts : List Discount}
    (state : Features.Lifecycle shape actions config criterion dimension discounts)
    (free : Bool) (unit : Fin config.units.count) : Prop :=
  state.progress.units[unit.val].birth.toNat + config.tester.maturity <
      state.progress.clock.toNat ∧
    (free = true ∨ ∀ skill ∈ state.consumers.skills.toList,
      ∀ bonus, skill.interest ≠ .learned (.selected unit bonus))

private theorem eligible_iff {shape : PatchShape} {actions : Word.Count}
    {config : Features.Config} {criterion : Criterion} {dimension : Dimension}
    {discounts : List Discount}
    (state : Features.Lifecycle shape actions config criterion dimension discounts)
    (free : Bool) (unit : Fin config.units.count) :
    state.eligible free unit = true ↔ Replaceable state free unit := by
  have held : ∀ assignment : Assignment config,
      ¬assignment.holds unit = true ↔ ∀ bonus, assignment ≠ .selected unit bonus := by
    intro assignment
    cases assignment with
    | neutral => simp [Assignment.holds]
    | selected other bonus =>
      simp only [Assignment.holds, beq_iff_eq, ne_eq, Assignment.selected.injEq, not_and]
      constructor
      · intro differs _ same
        exact absurd same differs
      · intro differs same
        exact differs bonus same rfl
  simp only [Features.Lifecycle.eligible_def, Features.Lifecycle.mature_def, Ensemble.holds_def,
    Replaceable, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_false, held, ne_eq, held_selected]

theorem lifecycle_candidate :
    Regula.ExecutableContract @Features.Lifecycle.candidate (fun candidate =>
    ∀ {shape actions config criterion dimension discounts}
        (state : Features.Lifecycle shape actions config criterion dimension discounts)
        (free : Bool),
        (candidate state free = none ↔ ∀ unit, ¬Replaceable state free unit) ∧
          ∀ unit, candidate state free = some unit → Replaceable state free unit ∧
            ∀ other, Replaceable state free other →
              state.progress.units[unit.val].utility.value.key ≤
                state.progress.units[other.val].utility.value.key) :=
  ⟨fun state free =>
    ⟨by
      rw [Features.Lifecycle.candidate_none_iff, Features.Lifecycle.eligibleCount_def,
        List.countP_eq_zero]
      constructor
      · intro none unit replaceable
        exact none unit (List.mem_finRange unit) ((eligible_iff state free unit).mpr replaceable)
      · intro none unit _ eligible
        exact none unit ((eligible_iff state free unit).mp eligible),
    fun unit selected =>
      ⟨(eligible_iff state free unit).mp (state.candidate_eligible free unit selected),
        fun other replaceable =>
          state.candidate_least free unit selected other
            ((eligible_iff state free other).mpr replaceable)⟩⟩⟩

theorem total_ratio : Regula.ExecutableContract @Agreement.Total.ratio (fun ratio =>
    Regula.Decides (·.isSome = true)
      (fun input : (envelope : Nat) × Agreement.Total envelope =>
        0 < input.2.count.val ∧ 0 < input.1)
      (fun input : (envelope : Nat) × Agreement.Total envelope => @ratio input.1 input.2)) :=
  ⟨decides (fun input => (dite_isSome _).trans (product_positive _ _))
    ⟨⟨1, ⟨⟨1, by decide⟩, 0, Nat.zero_le _⟩⟩, by decide⟩
    ⟨⟨1, .empty 1⟩, by decide⟩⟩

theorem Agreement_Total_ratio_registered : Regula.RegisteredDecision @Agreement.Total.ratio := ⟨⟩

theorem channel_ratio : Regula.ExecutableContract @Agreement.Channel.ratio (fun ratio =>
    Regula.Decides (·.isSome = true)
      (fun input : (discount : Discount) × Agreement.Channel discount =>
        input.2.fault = none ∧ 0 < input.2.total.count.val)
      (fun input : (discount : Discount) × Agreement.Channel discount =>
        @ratio input.1 input.2)) :=
  ⟨decides
    (fun input => by
      have present : (Agreement.Total.ratio input.2.total).isSome = true ↔
          0 < input.2.total.count.val :=
        (dite_isSome _).trans ((product_positive _ _).trans
          ⟨fun positive => positive.1, fun count => ⟨count, envelope_positive input.1⟩⟩)
      show (Agreement.Channel.ratio input.2).isSome = true ↔ _
      unfold Agreement.Channel.ratio
      cases fault : input.2.fault with
      | some failure => simp
      | none => simpa using present)
    ⟨⟨.g99, ⟨⟨⟨1, by decide⟩, 0, Nat.zero_le _⟩, none, none, none, ⟨0, by decide⟩, none⟩⟩,
      rfl, by decide⟩
    ⟨⟨.g99, .empty .g99⟩, fun accepted => absurd accepted.2 (by decide)⟩⟩

theorem Agreement_Channel_ratio_registered :
    Regula.RegisteredDecision @Agreement.Channel.ratio := ⟨⟩

structure MemberAt where
  bound : Nat
  item : Fin bound
  items : List (Fin bound)
  fits : bound < 2 ^ 32

theorem costed_mem : Regula.ExecutableContract @Costed.mem (fun mem =>
    Regula.Decides (fun result : Costed Bool => result.val = true)
      (fun input : MemberAt => input.item ∈ input.items)
      (fun input : MemberAt => @mem input.bound input.item input.items input.fits)) :=
  ⟨decides
    (fun input => by rw [Costed.mem_val]; exact decide_eq_true_iff)
    ⟨⟨2, 0, [0], by decide⟩, List.mem_singleton_self 0⟩
    ⟨⟨2, 0, [1], by decide⟩, by decide⟩⟩

theorem Costed_mem_registered : Regula.RegisteredDecision @Costed.mem := ⟨⟩

structure VectorsAt where
  count : Nat
  first : Vector Binary32 count
  second : Vector Binary32 count

theorem costed_vector_eq : Regula.ExecutableContract @Costed.vectorEq (fun vectorEq =>
    Regula.Decides (fun result : Costed Bool => result.val = true)
      (fun input : VectorsAt => input.first = input.second)
      (fun input : VectorsAt => @vectorEq input.count input.first input.second)) :=
  ⟨decides
    (fun input => by rw [Costed.vectorEq_val]; exact decide_eq_true_iff)
    ⟨⟨1, #v[⟨0⟩], #v[⟨0⟩]⟩, rfl⟩
    ⟨⟨1, #v[⟨0⟩], #v[⟨1⟩]⟩, by decide⟩⟩

theorem Costed_vectorEq_registered : Regula.RegisteredDecision @Costed.vectorEq := ⟨⟩

theorem find_index : Regula.ExecutableContract @Costed.findIdx? (fun find =>
    (∀ {α : Type} (items : Array α) (test : α → Costed Bool),
      ((find items test).val.val = none ↔ ∀ item ∈ items, (test item).val = false) ∧
        ∀ index, (find items test).val.val = some index ↔
          ∃ within : index < items.size, (test items[index]).val = true ∧
            ∀ earlier (before : earlier < index), (test items[earlier]).val = false) ∧
      (find #[false, true] (fun b => pure b)).val.val = some 1 ∧
      (find (#[] : Array Bool) (fun b => pure b)).val.val = none) :=
  ⟨⟨fun items test => by
    simp only [Costed.findIdx?_val, Array.findIdx?_eq_none_iff,
      Array.findIdx?_eq_some_iff_getElem, Bool.not_eq_true, implies_true, and_self],
    by simp [Costed.findIdx?_val, List.findIdx?_cons, Costed.pure_eq, Costed.pure_val],
    by simp only [Costed.findIdx?_val, Array.findIdx?_empty]⟩⟩

theorem assignment_identity : Regula.ExecutableContract @Assignment.identity (fun identity =>
    Regula.Decides (· = true)
      (fun input : (config : Features.Config) × Assignment config =>
        ∃ unit bonus, input.2 = .selected unit bonus)
      (Regula.Dependent.isSome fun input : (config : Features.Config) × Assignment config =>
        @identity input.1 input.2)) :=
  ⟨present
    (fun input => by
      cases input.2 with
      | neutral => simp [Assignment.identity]
      | selected unit bonus => simp [Assignment.identity])
    ⟨⟨bank, chosen⟩, ⟨0, by decide⟩, spark, rfl⟩
    ⟨⟨bank, .neutral⟩, fun ⟨_, _, same⟩ => nomatch same⟩⟩

theorem Assignment_identity_registered : Regula.RegisteredDecision @Assignment.identity := ⟨⟩

theorem assignment_identity_value :
    Regula.ExecutableContract @Assignment.identity (fun identity =>
      ∀ (config : Features.Config),
        @identity config .neutral = none ∧
          ∀ (unit : Fin config.units.count) (bonus : Bonus),
            @identity config (.selected unit bonus) = some unit) :=
  ⟨fun _ => ⟨rfl, fun _ _ => rfl⟩⟩

structure TotalObserve where
  envelope : Nat
  total : Agreement.Total envelope
  sample : Fin (envelope ^ 2 + 1)

theorem total_observe : Regula.ExecutableContract @Agreement.Total.observe (fun observe =>
    Regula.Decides (· = true)
      (fun input : TotalObserve => input.total.count.val < Agreement.countLimit)
      (Regula.Dependent.isSome fun input : TotalObserve =>
        @observe input.envelope input.total input.sample)) :=
  ⟨present
    (fun input => by
      unfold Agreement.Total.observe
      rw [dite_isSome]
      exact Nat.add_lt_add_iff_right)
    ⟨⟨0, .empty 0, 0⟩, by decide⟩
    ⟨⟨0, ⟨⟨Agreement.countLimit, by decide⟩, 0, Nat.zero_le _⟩, 0⟩, by decide⟩⟩

theorem Agreement_Total_observe_registered :
    Regula.RegisteredDecision @Agreement.Total.observe := ⟨⟩

theorem total_observe_value : Regula.ExecutableContract @Agreement.Total.observe (fun observe =>
    ∀ (envelope : Nat) (total next : Agreement.Total envelope)
      (sample : Fin (envelope ^ 2 + 1)), @observe envelope total sample = some next →
        next.count.val = total.count.val + 1 ∧ next.sum = total.sum + sample.val) :=
  ⟨fun _ total next sample written => Agreement.Total.observe_exact total next sample written⟩

structure LifecycleMature where
  actions : Word.Count
  shape : PatchShape
  config : Features.Config
  criterion : Criterion
  dimension : Dimension
  discounts : List Discount
  state : Features.Lifecycle shape actions config criterion dimension discounts
  unit : Fin config.units.count

theorem lifecycle_mature : Regula.ExecutableContract @Features.Lifecycle.mature (fun mature =>
    Regula.Decides (· = true)
      (fun input : LifecycleMature =>
        input.state.progress.units[input.unit.val].birth.toNat + input.config.tester.maturity <
          input.state.progress.clock.toNat)
      (fun input : LifecycleMature =>
        @mature input.actions input.shape input.config input.criterion input.dimension
          input.discounts input.state input.unit)) :=
  ⟨decides (fun input => by rw [Features.Lifecycle.mature_def]; exact decide_eq_true_iff)
    ⟨⟨_, _, _, _, _, _, lifecycle aged (.replicate _ (.learned .neutral)), ⟨0, by decide⟩⟩, by
        simp only [lifecycle, Features.Lifecycle.progress, Representation.restore_def]
        decide⟩
    ⟨⟨_, _, _, _, _, _, lifecycle (.initial bank) (.replicate _ (.learned .neutral)),
      ⟨0, by decide⟩⟩, by
        simp only [lifecycle, Features.Lifecycle.progress, Representation.restore_def,
          Progress.initial_clock]
        decide⟩⟩

theorem Features_Lifecycle_mature_registered :
    Regula.RegisteredDecision @Features.Lifecycle.mature := ⟨⟩

structure LifecycleEligible where
  actions : Word.Count
  shape : PatchShape
  config : Features.Config
  criterion : Criterion
  dimension : Dimension
  discounts : List Discount
  state : Features.Lifecycle shape actions config criterion dimension discounts
  free : Bool
  unit : Fin config.units.count

theorem lifecycle_eligible :
    Regula.ExecutableContract @Features.Lifecycle.eligible (fun eligible =>
      Regula.Decides (· = true)
        (fun input : LifecycleEligible => Replaceable input.state input.free input.unit)
        (fun input : LifecycleEligible =>
          @eligible input.actions input.shape input.config input.criterion input.dimension
            input.discounts input.state input.free input.unit)) :=
  ⟨decides (fun input => eligible_iff input.state input.free input.unit)
    ⟨⟨_, _, _, _, _, _, lifecycle aged (.replicate _ (.learned .neutral)), true,
      ⟨0, by decide⟩⟩, by
        simp only [lifecycle, Features.Lifecycle.progress, Representation.restore_def]
        decide, .inl rfl⟩
    ⟨⟨_, _, _, _, _, _, lifecycle (.initial bank) (.replicate _ (.learned .neutral)), true,
      ⟨0, by decide⟩⟩, fun replaceable => by
        have hlt := replaceable.1
        simp only [lifecycle, Features.Lifecycle.progress, Representation.restore_def,
          Progress.initial_clock] at hlt
        exact absurd hlt (by decide)⟩⟩

theorem Features_Lifecycle_eligible_registered :
    Regula.RegisteredDecision @Features.Lifecycle.eligible := ⟨⟩

structure EnsembleHolds where
  actions : Word.Count
  config : Features.Config
  criterion : Criterion
  dimension : Dimension
  discounts : List Discount
  ensemble : Ensemble actions config criterion dimension discounts
  unit : Fin config.units.count

theorem ensemble_holds : Regula.ExecutableContract @Ensemble.holds (fun holds =>
    Regula.Decides (· = true)
      (fun input : EnsembleHolds => ∃ skill ∈ input.ensemble.skills.toList, ∃ bonus,
        skill.interest = .learned (.selected input.unit bonus))
      (fun input : EnsembleHolds =>
        @holds input.actions input.config input.criterion input.dimension input.discounts
          input.ensemble input.unit)) :=
  ⟨decides
    (fun input => by
      show input.ensemble.holds input.unit = true ↔ _
      simp only [Ensemble.holds_def, List.any_eq_true, holds_selected, held_selected])
    ⟨⟨⟨1, by decide⟩, bank, .discounted, narrow, [],
      .initial _ _ _ _ (.replicate _ (.learned chosen)), ⟨0, by decide⟩⟩,
      Skill.initial _ _ _ (.learned chosen),
      by
        rw [Ensemble.initial_skills]
        simp [Acorn.FeatureConstants.skillCount], spark,
      Skill.initial_interest _ _ _ _⟩
    ⟨⟨⟨1, by decide⟩, bank, .discounted, narrow, [],
      .initial _ _ _ _ (.replicate _ (.declared .spatialPotentials ⟨0, by decide⟩)),
      ⟨0, by decide⟩⟩,
      fun ⟨skill, member, bonus, learned⟩ => by
        simp only [Ensemble.initial_skills, Vector.map_replicate, Vector.toList_replicate,
          List.mem_replicate] at member
        rw [member.2, Skill.initial_interest] at learned
        exact nomatch learned⟩⟩

theorem Ensemble_holds_registered : Regula.RegisteredDecision @Ensemble.holds := ⟨⟩

theorem lifecycle_prefer : Regula.ExecutableContract @Features.Lifecycle.prefer (fun prefer =>
    ∀ {shape actions config criterion dimension discounts}
      (state : Features.Lifecycle shape actions config criterion dimension discounts)
      (free : Bool) (best : Option (Fin config.units.count)) (unit : Fin config.units.count),
      (¬Replaceable state free unit → prefer state free best unit = best) ∧
        (Replaceable state free unit →
          prefer state free none unit = some unit ∧
            ∀ prior, prefer state free (some prior) unit =
              if state.progress.units[unit.val].utility.value.key <
                  state.progress.units[prior.val].utility.value.key then some unit
              else some prior)) :=
  ⟨fun state free best unit =>
    ⟨fun fixed => by
        have refused : state.eligible free unit = false :=
          Bool.eq_false_iff.mpr fun eligible =>
            fixed ((eligible_iff state free unit).mp eligible)
        simp [Features.Lifecycle.prefer_def, refused],
      fun replaceable => by
        have eligible := (eligible_iff state free unit).mpr replaceable
        refine ⟨by simp [Features.Lifecycle.prefer_def, eligible], fun prior => ?_⟩
        by_cases less : state.lessUseful unit prior = true
        · have strict := (state.lessUseful_iff unit prior).mp less
          simp [Features.Lifecycle.prefer_def, eligible, less, strict]
        · have refused := Bool.eq_false_iff.mpr less
          have loose : ¬(state.progress.units[unit.val].utility.value.key <
              state.progress.units[prior.val].utility.value.key) := fun strict =>
            less ((state.lessUseful_iff unit prior).mpr strict)
          simp [Features.Lifecycle.prefer_def, eligible, refused, loose]⟩⟩

structure AssignmentPotential where
  dimension : Dimension
  config : Features.Config
  assignment : Assignment config
  active : SwiftTd.ActiveSet dimension

theorem assignment_potential : Regula.ExecutableContract @Assignment.potential (fun potential =>
    Regula.Decides (· = true)
      (fun input : AssignmentPotential =>
        ∃ unit bonus, input.assignment = .selected unit bonus ∧
          unitFeature input.dimension input.config unit ∈ input.active.indices)
      (fun input : AssignmentPotential =>
        @potential input.dimension input.config input.assignment input.active)) :=
  ⟨decides
    (fun input => by
      show input.assignment.potential input.active = true ↔ _
      cases input.assignment with
      | neutral => simp [Assignment.potential_def, Assignment.feature]
      | selected unit bonus =>
        simp only [Assignment.potential_def, Assignment.feature, decide_eq_true_eq,
          Assignment.selected.injEq]
        exact ⟨fun member => ⟨unit, bonus, ⟨rfl, rfl⟩, member⟩,
          fun ⟨_, _, ⟨same, _⟩, member⟩ => same ▸ member⟩)
    ⟨⟨double, pair, .selected ⟨0, by decide⟩ spark, ⟨[⟨1, by decide⟩], by simp⟩⟩,
      ⟨0, by decide⟩, spark, rfl, by decide⟩
    ⟨⟨double, pair, .selected ⟨1, by decide⟩ spark, ⟨[⟨1, by decide⟩], by simp⟩⟩,
      fun ⟨_, _, same, member⟩ => by
        cases same
        exact absurd member (by decide)⟩⟩

theorem Assignment_potential_registered : Regula.RegisteredDecision @Assignment.potential := ⟨⟩

theorem episode_end : Regula.ExecutableContract @TemporalDecision.episodeEnd (fun episodeEnd =>
    Regula.Decides (·.isSome = true)
      (fun input : (actions : Word.Count) × TemporalDecision actions =>
        ∃ event, input.2.ended = some event)
      (fun input : (actions : Word.Count) × TemporalDecision actions =>
        @episodeEnd input.1 input.2)) :=
  ⟨decides
    (fun input => by
      show input.2.episodeEnd.isSome = true ↔ _
      simp [TemporalDecision.episodeEnd, Option.isSome_iff_exists])
    ⟨⟨⟨1, by decide⟩, ⟨.primitive, ⟨0, by decide⟩, .replicate _ .zero, .replicate _ .zero, false,
      .replicate _ .zero, none, none, some ⟨⟨0, by decide⟩, ⟨0, by decide⟩, .goal⟩⟩⟩, _, rfl⟩
    ⟨⟨⟨1, by decide⟩, ⟨.primitive, ⟨0, by decide⟩, .replicate _ .zero, .replicate _ .zero, false,
      .replicate _ .zero, none, none, none⟩⟩, fun ⟨_, same⟩ => nomatch same⟩⟩

theorem TemporalDecision_episodeEnd_registered :
    Regula.RegisteredDecision @TemporalDecision.episodeEnd := ⟨⟩

theorem episode_end_value :
    Regula.ExecutableContract @TemporalDecision.episodeEnd (fun episodeEnd =>
      ∀ {actions} (decision : TemporalDecision actions) (event : EndEvent),
        decision.ended = some event →
          ∃ ending, episodeEnd decision = some ending ∧ ending.slot = event.slot ∧
            ending.duration = event.age.val.toUInt32 ∧
            (ending.reason.val = 0 ↔ event.reason = .goal) ∧
            (ending.reason.val = 1 ↔ event.reason = .duration) ∧
            (ending.reason.val = 2 ↔ event.reason = .interrupted)) :=
  ⟨fun decision event ended => by
    simp only [TemporalDecision.episodeEnd, ended, Option.map_some]
    refine ⟨_, rfl, rfl, rfl, ?_⟩
    cases event.reason <;> simp⟩

structure AssignmentFeature where
  dimension : Dimension
  config : Features.Config
  assignment : Assignment config

theorem assignment_feature : Regula.ExecutableContract @Assignment.feature (fun feature =>
    Regula.Decides (· = true)
      (fun input : AssignmentFeature => ∃ unit bonus, input.assignment = .selected unit bonus)
      (Regula.Dependent.isSome fun input : AssignmentFeature =>
        @feature input.dimension input.config input.assignment)) :=
  ⟨present
    (fun input => by
      cases input.assignment with
      | neutral => simp [Assignment.feature]
      | selected unit bonus => simp [Assignment.feature])
    ⟨⟨narrow, bank, chosen⟩, ⟨0, by decide⟩, spark, rfl⟩
    ⟨⟨narrow, bank, .neutral⟩, fun ⟨_, _, same⟩ => nomatch same⟩⟩

theorem Assignment_feature_registered : Regula.RegisteredDecision @Assignment.feature := ⟨⟩

theorem assignment_feature_value :
    Regula.ExecutableContract @Assignment.feature (fun feature =>
      ∀ (dimension : Dimension) (config : Features.Config),
        @feature dimension config .neutral = none ∧
          ∀ (unit : Fin config.units.count) (bonus : Bonus),
            @feature dimension config (.selected unit bonus) =
              some (unitFeature dimension config unit)) :=
  ⟨fun _ _ => ⟨rfl, fun _ _ => rfl⟩⟩

structure NextReady where
  dimension : Dimension
  entry : SwiftTd.Entry dimension
  before : Bool

theorem next_ready : Regula.ExecutableContract @SwiftTd.nextReady (fun next =>
    Regula.Decides (· = true)
      (fun input : NextReady =>
        (∃ delta vDelta decay, input.entry = .first delta vDelta decay) ∨
          (∃ target, input.entry = .terminal target) ∨ input.entry = .clear ∨
          input.entry = .release ∨
          (input.before = true ∧
            ((∃ features target, input.entry = .plan features target) ∨
              ∃ idx, input.entry = .retire idx)))
      (fun input : NextReady => @next input.dimension input.entry input.before)) :=
  ⟨decides
    (fun input => by
      show SwiftTd.nextReady input.entry input.before = true ↔ _
      cases input.entry <;> simp [SwiftTd.nextReady])
    ⟨⟨narrow, .clear, false⟩, .inr (.inr (.inl rfl))⟩
    ⟨⟨narrow, .retire ⟨0, by decide⟩, false⟩, by simp⟩⟩

theorem SwiftTd_nextReady_registered : Regula.RegisteredDecision @SwiftTd.nextReady := ⟨⟩

theorem rotate_left : Regula.ExecutableContract Rng.rotateLeft (fun rotate =>
    (∀ word count : UInt64,
      (rotate word count).toBitVec = word.toBitVec.rotateLeft (count.toNat % 64)) ∧
      rotate 1 1 = 2 ∧ rotate 0x8000000000000000 1 = 1) :=
  ⟨⟨Rng.rotateLeft_toBitVec, by decide, by decide⟩⟩

def splitMix (word : BitVec 64) : BitVec 64 :=
  let mixed := word + 0x9e3779b97f4a7c15#64
  let mixed := (mixed ^^^ mixed >>> 30) * 0xbf58476d1ce4e5b9#64
  let mixed := (mixed ^^^ mixed >>> 27) * 0x94d049bb133111eb#64
  mixed ^^^ mixed >>> 31

private theorem mix_splitMix (word : UInt64) :
    (Rng.mix64 word).toBitVec = splitMix word.toBitVec := by
  simp only [Rng.mix64, Rng.mixFinal, Rng.increment, splitMix, UInt64.toBitVec_xor,
    UInt64.toBitVec_mul, UInt64.toBitVec_add, UInt64.toBitVec_shiftRight,
    BitVec.ushiftRight_eq']
  rfl

theorem unit_feature : Regula.ExecutableContract unitFeature (fun slot =>
    (∀ (dimension : Dimension) (config : Features.Config) (unit : Fin config.units.count),
      (slot dimension config unit).val =
        (splitMix (splitMix (splitMix (config.seed.toBitVec ^^^ 0x1D#64 ^^^
            0x9e3779b97f4a7c15#64) ^^^ 0x1D#64) ^^^
            (BitVec.ofNat 64 unit.val).rotateLeft 17)).toNat % dimension.capacity) ∧
      (slot double pair ⟨0, by decide⟩).val = 1 ∧ (slot double pair ⟨1, by decide⟩).val = 0) :=
  ⟨⟨fun dimension config unit => by
      obtain ⟨exponent, power⟩ := dimension.powerOfTwo
      have small : exponent ≤ 32 := by
        have := dimension.wordBound
        rw [power] at this
        exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide)).mp this)
      have hash : (Rng.hash3 (config.seed ^^^ 0x1D) 0x1D unit.val.toUInt64).toBitVec =
          splitMix (splitMix (splitMix (config.seed.toBitVec ^^^ 0x1D#64 ^^^
            0x9e3779b97f4a7c15#64) ^^^ 0x1D#64) ^^^ (BitVec.ofNat 64 unit.val).rotateLeft 17) := by
        simp only [Rng.hash3, mix_splitMix, UInt64.toBitVec_xor, Rng.rotateLeft_toBitVec]
        rfl
      rw [← hash]
      show ((Rng.hash3 (config.seed ^^^ 0x1D) 0x1D unit.val.toUInt64).toUInt32 &&&
        (dimension.capacity - 1).toUInt32).toNat = _
      have below : dimension.capacity - 1 < 2 ^ 32 := by have := dimension.wordBound; omega
      rw [UInt32.toNat_and, UInt64.toNat_toUInt32, Nat.toUInt32_eq, UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt below, UInt64.toNat_toBitVec, power,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 small)],
    by decide, by decide⟩⟩

theorem numeral_chars : Regula.ExecutableContract Json.Numeral.chars (fun spell =>
    (∀ numeral : Json.Numeral, spell numeral =
      (if numeral.negative then ['-'] else []) ++ numeral.whole ++
        (numeral.fraction.map ('.' :: ·)).getD [] ++
        (numeral.exponent.map fun exponent => (if exponent.upper then 'E' else 'e') ::
          ((exponent.sign.map fun negative => if negative then '-' else '+').toList ++
            exponent.digits)).getD []) ∧
      (∀ numeral : Json.Numeral, numeral.Formed →
        Json.Numeral.scan (spell numeral) = some (numeral, [])) ∧
      spell ⟨true, ['1'], some ['5'], some ⟨true, some false, ['2']⟩⟩ =
        ['-', '1', '.', '5', 'E', '+', '2']) :=
  ⟨⟨fun numeral => by
      rcases numeral with ⟨negative, whole, _ | fraction, _ | ⟨upper, _ | _ | _, digits⟩⟩ <;> rfl,
    Json.Numeral.scan_chars, rfl⟩⟩

private theorem fnv_fold (bytes : List UInt8) (state : UInt64) :
    (bytes.foldl Rng.fnvStep state).toNat =
      bytes.foldl (fun state byte => (state ^^^ byte.toNat) * 1099511628211 % 2 ^ 64)
        state.toNat := by
  induction bytes generalizing state with
  | nil => rfl
  | cons byte rest hold =>
    have step : (Rng.fnvStep state byte).toNat =
        (state.toNat ^^^ byte.toNat) * 1099511628211 % 2 ^ 64 := by
      rw [Rng.fnvStep, UInt64.toNat_mul, UInt64.toNat_xor, UInt8.toNat_toUInt64]
      rfl
    rw [List.foldl_cons, List.foldl_cons, hold, step]

theorem fnv_hash : Regula.ExecutableContract Rng.fnv (fun hash =>
    (∀ bytes : List UInt8, (hash bytes).toNat =
      bytes.foldl (fun state byte => (state ^^^ byte.toNat) * 1099511628211 % 2 ^ 64)
        14695981039346656037) ∧
      hash [] = 0xcbf29ce484222325 ∧ hash [0x61] = 0xaf63dc4c8601ec8c) :=
  ⟨⟨fun bytes => fnv_fold bytes Rng.fnvOffset, rfl, by decide⟩⟩

theorem snapshot_masses : Regula.ExecutableContract @PolicySnapshot.probabilities (fun masses =>
    (∀ {count : Word.Count} (snapshot : PolicySnapshot count) (action : Fin count.word.toNat),
      let top := (snapshot.values.toList.drop 1).foldl
        (fun best value => if Binary32.Less best value then value else best)
        (snapshot.values.get ⟨0, count.positive⟩)
      let threshold := top.sub ⟨0x358637bd⟩
      let tied := ((List.finRange count.word.toNat).filter fun other =>
        decide (Binary32.LessOrEqual threshold (snapshot.values.get other))).length
      (masses snapshot).get action =
        (snapshot.epsilon.value.div (Binary32.ofUInt64 count.word)).add
          (if Binary32.LessOrEqual threshold (snapshot.values.get action) then
            ((⟨0x3f800000⟩ : Binary32).sub snapshot.epsilon.value).div
              (Binary32.ofUInt64 tied.toUInt64)
          else ⟨0⟩)) ∧
      (masses (count := ⟨2, by decide⟩)
        ⟨#v[⟨0x3f800000⟩, ⟨0⟩], SwiftTd.ExploreRate.never⟩).toList = [⟨0x3f800000⟩, ⟨0⟩]) :=
  ⟨⟨fun snapshot action => by
      simp only [PolicySnapshot.probabilities_def, PolicySnapshot.candidates_def,
        PolicySnapshot.best_def]
      show (Vector.map _ _).get action = _
      simp only [Vector.get, Vector.toArray_map, Array.getElem_map]
      rfl,
    by
      simp only [PolicySnapshot.probabilities_def, PolicySnapshot.candidates_def,
        PolicySnapshot.best_def]
      decide +kernel⟩⟩

theorem interface_layout : Regula.ExecutableContract Interface.layout (fun layout =>
    ∀ interface : Interface, (layout interface).length = interface.signals.length + 1 ∧
      (layout interface)[0]? = some .g99 ∧
        ∀ position : Nat, (layout interface)[position + 1]? = interface.signals[position]?) :=
  ⟨fun interface => ⟨by simp [Interface.layout], by simp [Interface.layout],
    fun position => by simp [Interface.layout]⟩⟩

private theorem rankWidth_fits (dimension : Dimension) :
    ∃ exponent, rankWidth dimension = 2 ^ exponent ∧
      (exponent = 0 ∨ 3 * (2 ^ exponent) ^ 2 ≤ dimension.capacity) ∧
        dimension.capacity < 3 * (2 ^ (exponent + 1)) ^ 2 := by
  have count : FeatureConstants.skillCount = 3 := rfl
  refine ⟨rankExponent dimension, rankWidth_eq dimension, ?_, ?_⟩
  · by_cases room : FeatureConstants.skillCount ≤ dimension.capacity
    · have budget := rankWidth_budget dimension room
      rw [rankWidth_eq, count, ← Nat.pow_two] at budget
      exact .inr budget
    · refine .inl ?_
      have first : ¬FeatureConstants.skillCount * ((1 <<< (0 + 1)) * (1 <<< (0 + 1))) ≤
          dimension.capacity := fun fits => room (by rw [count] at fits ⊢; omega)
      show rankExponentFrom dimension.capacity (14 + 1) 0 = 0
      rw [rankExponentFrom]
      simp only [first, ↓reduceIte]
  · have maximal := rankWidth_maximal dimension
    rwa [count, ← Nat.pow_two] at maximal

theorem rank_width : Regula.ExecutableContract rankWidth (fun width =>
    ∀ dimension : Dimension, ∃ exponent, width dimension = 2 ^ exponent ∧
      (exponent = 0 ∨ 3 * (2 ^ exponent) ^ 2 ≤ dimension.capacity) ∧
        dimension.capacity < 3 * (2 ^ (exponent + 1)) ^ 2) :=
  ⟨rankWidth_fits⟩

theorem rank_dimension : Regula.ExecutableContract rankDimension (fun ranked =>
    ∀ dimension : Dimension, ∃ exponent, (ranked dimension).capacity = 2 ^ exponent ∧
      (exponent = 0 ∨ 3 * (2 ^ exponent) ^ 2 ≤ dimension.capacity) ∧
        dimension.capacity < 3 * (2 ^ (exponent + 1)) ^ 2) :=
  ⟨rankWidth_fits⟩

structure OccupancyFree where
  activation : Type
  exploration : Type
  occupancy : Occupancy activation exploration

theorem occupancy_free : Regula.ExecutableContract @Occupancy.free (fun free =>
    Regula.Decides (· = true) (fun input : OccupancyFree => input.occupancy = .idle)
      (fun input : OccupancyFree => @free input.activation input.exploration input.occupancy)) :=
  ⟨decides
    (fun input => by
      rcases input with ⟨activation, exploration, occupancy⟩
      cases occupancy <;> simp [Occupancy.free])
    ⟨⟨Unit, Unit, .idle⟩, rfl⟩ ⟨⟨Unit, Unit, .exploring ()⟩, nofun⟩⟩

theorem Occupancy_free_registered : Regula.RegisteredDecision @Occupancy.free := ⟨⟩

theorem ranks_subtasks : Regula.ExecutableContract FeatureProfile.ranksSubtasks (fun ranks =>
    Regula.Decides (· = true) (fun profile : FeatureProfile => profile.subtasks = .learned)
      ranks) :=
  ⟨decides
    (fun profile => by
      rcases profile with ⟨mode, credit, rate, subtasks⟩
      cases subtasks <;> simp [FeatureProfile.ranksSubtasks])
    ⟨⟨.final, .perStep, .declared, .learned⟩, rfl⟩
    ⟨⟨.final, .perStep, .declared, .spatial⟩, nofun⟩⟩

theorem FeatureProfile_ranksSubtasks_registered :
    Regula.RegisteredDecision @FeatureProfile.ranksSubtasks := ⟨⟩

theorem uses_hierarchy : Regula.ExecutableContract FeatureProfile.usesHierarchy (fun uses =>
    Regula.Decides (· = true) (fun profile : FeatureProfile => profile.mode ≠ .primitiveOnly)
      uses) :=
  ⟨decides
    (fun profile => by
      rcases profile with ⟨mode, credit, rate, subtasks⟩
      cases mode <;> simp [FeatureProfile.usesHierarchy])
    ⟨⟨.final, .perStep, .declared, .learned⟩, nofun⟩
    ⟨⟨.primitiveOnly, .perStep, .declared, .learned⟩, fun other => other rfl⟩⟩

theorem FeatureProfile_usesHierarchy_registered :
    Regula.RegisteredDecision @FeatureProfile.usesHierarchy := ⟨⟩

private theorem reserved_iff (interface : Interface) (channel : UInt64) :
    interface.reserved channel = true ↔ ∃ position : Nat,
      position < interface.layout.length ∧ channel = interface.feedback + position.toUInt64 := by
  unfold Interface.reserved
  rw [decide_eq_true_iff]
  constructor
  · intro inside
    refine ⟨(channel - interface.feedback).toNat, inside, ?_⟩
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_sub, Nat.toUInt64, UInt64.toNat_ofNat']
    have := channel.toNat_lt
    have := interface.feedback.toNat_lt
    omega
  · rintro ⟨position, inside, rfl⟩
    have word : (interface.feedback + position.toUInt64 - interface.feedback).toNat =
        position % 2 ^ 64 := by
      simp only [UInt64.toNat_add, UInt64.toNat_sub, Nat.toUInt64, UInt64.toNat_ofNat']
      have := interface.feedback.toNat_lt
      omega
    rw [word]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) inside

theorem interface_reserved : Regula.ExecutableContract Interface.reserved (fun reserved =>
    Regula.Decides (· = true)
      (fun input : Interface × UInt64 => ∃ position : Nat,
        position < input.1.layout.length ∧ input.2 = input.1.feedback + position.toUInt64)
      (Function.uncurry reserved)) :=
  ⟨.of_iff (fun input => reserved_iff input.1 input.2)
    ⟨(Grid.interface, Grid.interface.feedback), by decide⟩
    ⟨(Grid.interface, Grid.interface.feedback - 1), by decide⟩⟩

theorem Interface_reserved_registered : Regula.RegisteredDecision @Interface.reserved := ⟨⟩

structure ActivationLearning where
  mode : Bool
  activation : OptionActivation mode

theorem activation_learning : Regula.ExecutableContract @OptionActivation.learning
    (fun learning =>
      Regula.Decides (· = true) (fun input : ActivationLearning => input.mode = true)
        (fun input : ActivationLearning => @learning input.mode input.activation)) :=
  ⟨decides (fun _ => Iff.rfl) ⟨⟨true, .first true false⟩, rfl⟩
    ⟨⟨false, .first false false⟩, nofun⟩⟩

theorem OptionActivation_learning_registered :
    Regula.RegisteredDecision @OptionActivation.learning := ⟨⟩

def sourced (source : TemporalSource) : TemporalDecision metaCount :=
  ⟨source, firstAction metaCount, .replicate _ .zero, .replicate _ .zero, false,
    .replicate _ .zero, none, none, none⟩

structure DecisionOwn where
  actions : Word.Count
  decision : TemporalDecision actions

theorem decision_own : Regula.ExecutableContract @TemporalDecision.own (fun own =>
    Regula.Decides (· = true)
      (fun input : DecisionOwn => ∀ slot, input.decision.source ≠ .option slot)
      (fun input : DecisionOwn => @own input.actions input.decision)) :=
  ⟨decides
    (fun input => by
      rcases input with ⟨actions, decision⟩
      cases source : decision.source <;> simp [TemporalDecision.own, source])
    ⟨⟨metaCount, sourced .primitive⟩, fun _ => nofun⟩
    ⟨⟨metaCount, sourced (.option ⟨0, by decide⟩)⟩, fun other => other ⟨0, by decide⟩ rfl⟩⟩

theorem TemporalDecision_own_registered : Regula.RegisteredDecision @TemporalDecision.own := ⟨⟩

theorem skill_of_meta : Regula.ExecutableContract skillOfMeta (fun skill =>
    Regula.Decides (·.isSome = true)
      (fun action : Action metaCount.word.toNat => action.val ≠ 0) skill) :=
  ⟨.of_iff
    (fun action => by
      unfold skillOfMeta
      by_cases zero : action.val = 0 <;> simp [zero])
    ⟨⟨1, by decide⟩, by decide⟩ ⟨⟨0, by decide⟩, by decide⟩⟩

theorem skillOfMeta_registered : Regula.RegisteredDecision @skillOfMeta := ⟨⟩

theorem skill_of_meta_value : Regula.ExecutableContract skillOfMeta (fun skill =>
    ∀ (action : Action metaCount.word.toNat) (named : Fin Acorn.FeatureConstants.skillCount),
      skill action = some named ↔ action.val = named.val + 1) :=
  ⟨fun action named => by
    unfold skillOfMeta
    by_cases zero : action.val = 0
    · simp [zero]
    · simp only [zero, ↓reduceDIte, Option.some.injEq, Fin.ext_iff]
      constructor <;> intro same <;> omega⟩

structure RunServe where
  count : Word.Count
  run : ExploratoryRun count

theorem run_serve : Regula.ExecutableContract @ExploratoryRun.serve (fun serve =>
    Regula.Decides (· = true) (fun input : RunServe => 0 < input.run.remaining.val)
      (Regula.Dependent.isSome fun input : RunServe => @serve input.count input.run)) :=
  ⟨present (fun _ => dite_isSome _)
    ⟨⟨metaCount, ⟨firstAction metaCount, ⟨1, by decide⟩⟩⟩, by decide⟩
    ⟨⟨metaCount, ⟨firstAction metaCount, ⟨0, by decide⟩⟩⟩, by decide⟩⟩

theorem ExploratoryRun_serve_registered : Regula.RegisteredDecision @ExploratoryRun.serve := ⟨⟩

theorem run_serve_value : Regula.ExecutableContract @ExploratoryRun.serve (fun serve =>
    ∀ {count : Word.Count} (run next : ExploratoryRun count) (action : Action count.word.toNat),
      serve run = some (action, next) ↔ 0 < run.remaining.val ∧ action = run.action ∧
        next.action = run.action ∧ next.remaining.val + 1 = run.remaining.val) :=
  ⟨fun run next action => by
    constructor
    · intro served
      refine ⟨Nat.pos_of_ne_zero fun spent => ?_, ExploratoryRun.serve_exact run next action served⟩
      rw [(ExploratoryRun.spent run).mpr spent] at served
      contradiction
    · rintro ⟨remaining, rfl, same, fewer⟩
      obtain ⟨nextAction, nextRemaining⟩ := next
      dsimp only at same fewer
      subst same
      simp only [ExploratoryRun.serve, remaining, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq,
        ExploratoryRun.mk.injEq, true_and]
      apply Fin.ext
      dsimp only
      omega⟩

structure OccupancyExecuting where
  actions : Word.Count
  mode : Bool
  occupancy : Occupancy (OptionActivation mode) (CommittedRun actions mode)

theorem occupancy_executing : Regula.ExecutableContract @Occupancy.executing (fun executing =>
    Regula.Decides (·.isSome = true)
      (fun input : OccupancyExecuting =>
        (∃ slot activation, input.occupancy = .option slot activation) ∨
          ∃ run : CommittedRun input.actions input.mode,
            input.occupancy = .exploring run ∧ run.origin ≠ none)
      (fun input : OccupancyExecuting =>
        @executing input.actions input.mode input.occupancy)) :=
  ⟨decides
    (fun input => by
      rcases input with ⟨actions, mode, occupancy⟩
      rcases occupancy with _ | run | ⟨slot, activation⟩
      · simp [Occupancy.executing]
      · cases origin : run.origin <;> simp [Occupancy.executing, origin]
      · simp [Occupancy.executing])
    ⟨⟨metaCount, true, .option ⟨0, by decide⟩ (.first true false)⟩,
      .inl ⟨⟨0, by decide⟩, .first true false, rfl⟩⟩
    ⟨⟨metaCount, true, .idle⟩, fun specified => by
      rcases specified with ⟨_, _, same⟩ | ⟨_, same, _⟩ <;> exact nomatch same⟩⟩

theorem Occupancy_executing_registered : Regula.RegisteredDecision @Occupancy.executing := ⟨⟩

theorem occupancy_executing_value : Regula.ExecutableContract @Occupancy.executing
    (fun executing =>
      ∀ {actions : Word.Count} {mode : Bool}
        (occupancy : Occupancy (OptionActivation mode) (CommittedRun actions mode))
        (slot : Fin Acorn.FeatureConstants.skillCount),
        executing occupancy = some slot ↔ (∃ activation, occupancy = .option slot activation) ∨
          ∃ run activation, occupancy = .exploring run ∧ run.origin = some (slot, activation)) :=
  ⟨fun occupancy slot => by
    rcases occupancy with _ | run | ⟨held, activation⟩
    · simp [Occupancy.executing]
    · cases origin : run.origin with
      | none => simp [Occupancy.executing, origin]
      | some found =>
        obtain ⟨origin', activation⟩ := found
        simp [Occupancy.executing, origin]
    · simp [Occupancy.executing]⟩

def spot : Candidate bank := ⟨⟨0, by decide⟩, spark⟩

structure BestOf where
  config : Features.Config
  items : List (Candidate config)

theorem best_of : Regula.ExecutableContract @best (fun scan =>
    Regula.Decides (· = true) (fun input : BestOf => input.items ≠ [])
      (Regula.Dependent.isSome fun input : BestOf => @scan input.config input.items)) :=
  ⟨present
    (fun input => by
      rcases input with ⟨config, items⟩
      cases items <;> simp [best])
    ⟨⟨bank, [spot]⟩, by decide⟩ ⟨⟨bank, []⟩, by decide⟩⟩

theorem best_registered : Regula.RegisteredDecision @best := ⟨⟩

theorem best_of_value : Regula.ExecutableContract @best (fun scan =>
    ∀ {config : Features.Config} (items : List (Candidate config)) (winner : Candidate config),
      scan items = some winner → winner ∈ items ∧ ∀ candidate ∈ items, winner.Dominates candidate) :=
  ⟨best_spec⟩

structure AssignmentRetain where
  config : Features.Config
  chosen : List (Candidate config)
  assignment : Assignment config

theorem assignment_retain : Regula.ExecutableContract @Assignment.retain (fun retain =>
    Regula.Decides (· = true)
      (fun input : AssignmentRetain => ∃ unit bonus, input.assignment = .selected unit bonus ∧
        ∃ candidate ∈ input.chosen, candidate.unit = unit)
      (Regula.Dependent.isSome fun input : AssignmentRetain =>
        @retain input.config input.chosen input.assignment)) :=
  ⟨.of_iff
    (fun input => by
      rcases input with ⟨config, chosen, assignment⟩
      cases assignment <;> simp [Regula.Dependent.isSome, Assignment.retain, List.find?_isSome])
    ⟨⟨bank, [spot], chosen⟩, by decide⟩ ⟨⟨bank, [], chosen⟩, by decide⟩⟩

theorem Assignment_retain_registered : Regula.RegisteredDecision @Assignment.retain := ⟨⟩

theorem assignment_retain_value : Regula.ExecutableContract @Assignment.retain (fun retain =>
    ∀ {config : Features.Config} (before after : List (Candidate config))
      (candidate : Candidate config) (unit : Fin config.units.count) (bonus : Bonus),
      candidate.unit = unit → (∀ earlier ∈ before, earlier.unit ≠ unit) →
        ∃ raised, retain (before ++ candidate :: after) (.selected unit bonus) =
            some (.selected unit raised) ∧ (raised = bonus ∨ raised = candidate.score) ∧
          bonus.value.bits.toNat ≤ raised.value.bits.toNat ∧
          candidate.score.value.bits.toNat ≤ raised.value.bits.toNat) :=
  ⟨fun before after candidate unit bonus named earlier => by
    have first : (before ++ candidate :: after).find? (·.unit == unit) = some candidate :=
      List.find?_eq_some_iff_append.mpr ⟨by simp [named],
        before, after, rfl, fun other inside => by simp [earlier other inside]⟩
    refine ⟨bonus.max candidate.score, by simp [Assignment.retain, first], ?_,
      Bonus.le_max bonus candidate.score⟩
    unfold Bonus.max
    split
    · exact .inr rfl
    · exact .inl rfl⟩

structure KeptSlot where
  config : Features.Config
  held : Vector (Assignment config) Acorn.FeatureConstants.skillCount
  chosen : List (Candidate config)
  slot : Fin Acorn.FeatureConstants.skillCount

private theorem kept_iff {config : Features.Config}
    (held : Vector (Assignment config) Acorn.FeatureConstants.skillCount)
    (chosen : List (Candidate config)) (slot : Fin Acorn.FeatureConstants.skillCount) :
    (kept held chosen slot).isSome = true ↔ ∃ unit bonus, held[slot.val] = .selected unit bonus ∧
      (∃ candidate ∈ chosen, candidate.unit = unit) ∧
      ∀ other : Fin Acorn.FeatureConstants.skillCount, other.val < slot.val →
        ∀ earlier, held[other.val] ≠ .selected unit earlier := by
  unfold kept
  split
  · rename_i taken
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro unit bonus selected _ free
    obtain ⟨other, -, sameEarlier⟩ := List.any_eq_true.mp taken
    simp only [Bool.and_eq_true, decide_eq_true_eq] at sameEarlier
    obtain ⟨earlierSlot, same⟩ := sameEarlier
    rw [selected] at same
    cases earlier : held[other.val] with
    | neutral => simp [earlier, Assignment.same] at same
    | selected otherUnit otherBonus =>
      simp only [earlier, Assignment.same, beq_iff_eq] at same
      exact free other earlierSlot otherBonus (by rw [earlier, same])
  · rename_i untaken
    cases selected : held[slot.val] with
    | neutral => simp [Assignment.retain]
    | selected unit bonus =>
      simp only [Assignment.retain, Option.isSome_map, List.find?_isSome, beq_iff_eq,
        Assignment.selected.injEq]
      constructor
      · intro named
        refine ⟨unit, bonus, ⟨rfl, rfl⟩, named, fun other earlierSlot earlier same => ?_⟩
        apply untaken
        apply List.any_eq_true.mpr
        refine ⟨other, List.mem_finRange _, ?_⟩
        simp [earlierSlot, same, selected, Assignment.same]
      · rintro ⟨_, _, ⟨rfl, rfl⟩, named, _⟩
        exact named

theorem kept_slot : Regula.ExecutableContract @kept (fun keep =>
    Regula.Decides (· = true)
      (fun input : KeptSlot => ∃ unit bonus, input.held[input.slot.val] = .selected unit bonus ∧
        (∃ candidate ∈ input.chosen, candidate.unit = unit) ∧
        ∀ other : Fin Acorn.FeatureConstants.skillCount, other.val < input.slot.val →
          ∀ earlier, input.held[other.val] ≠ .selected unit earlier)
      (Regula.Dependent.isSome fun input : KeptSlot =>
        @keep input.config input.held input.chosen input.slot)) :=
  ⟨.of_iff (fun input => kept_iff input.held input.chosen input.slot)
    ⟨⟨bank, #v[chosen, .neutral, .neutral], [spot], ⟨0, by decide⟩⟩, by decide⟩
    ⟨⟨bank, #v[chosen, .neutral, .neutral], [spot], ⟨1, by decide⟩⟩, by decide⟩⟩

theorem kept_registered : Regula.RegisteredDecision @kept := ⟨⟩

theorem kept_slot_value : Regula.ExecutableContract @kept (fun keep =>
    ∀ {config : Features.Config}
      (held : Vector (Assignment config) Acorn.FeatureConstants.skillCount)
      (chosen : List (Candidate config)) (slot : Fin Acorn.FeatureConstants.skillCount),
      ((∃ other : Fin Acorn.FeatureConstants.skillCount, other.val < slot.val ∧
          ∃ unit bonus earlier, held[slot.val] = .selected unit bonus ∧
            held[other.val] = .selected unit earlier) →
        keep held chosen slot = none) ∧
      ((∀ other : Fin Acorn.FeatureConstants.skillCount, other.val < slot.val →
          ∀ unit bonus earlier, held[slot.val] = .selected unit bonus →
            held[other.val] ≠ .selected unit earlier) →
        keep held chosen slot = held[slot.val].retain chosen)) :=
  ⟨fun held chosen slot => by
    constructor
    · rintro ⟨other, earlierSlot, unit, bonus, earlier, selected, before⟩
      unfold kept
      have taken : ((List.finRange Acorn.FeatureConstants.skillCount).any fun other =>
          decide (other.val < slot.val) && held[other.val].same held[slot.val]) = true :=
        List.any_eq_true.mpr ⟨other, List.mem_finRange _, by
          simp [earlierSlot, selected, before, Assignment.same]⟩
      simp only [taken, ↓reduceIte]
    · intro fresh
      unfold kept
      split
      · rename_i taken
        obtain ⟨other, -, sameEarlier⟩ := List.any_eq_true.mp taken
        simp only [Bool.and_eq_true, decide_eq_true_eq] at sameEarlier
        obtain ⟨earlierSlot, same⟩ := sameEarlier
        cases selected : held[slot.val] with
        | neutral => simp [Assignment.retain]
        | selected unit bonus =>
          rw [selected] at same
          cases before : held[other.val] with
          | neutral => simp [before, Assignment.same] at same
          | selected otherUnit otherBonus =>
            simp only [before, Assignment.same, beq_iff_eq] at same
            exact absurd (by rw [before, same]) (fresh other earlierSlot unit bonus otherBonus selected)
      · rfl⟩

def sixteen : Dimension := ⟨16, by decide, ⟨4, rfl⟩, by decide⟩

def single : RankedFeatures sixteen :=
  .ofSlots (Vector.ofFn fun position => if position.val = 0 then some ⟨0, by decide⟩ else none)
    (by decide)
    (index_distinct _ fun first second _ left right => by
      apply Fin.ext
      simp only [Vector.getElem_ofFn] at left right
      by_cases zero : first.val = 0 <;> by_cases other : second.val = 0 <;> simp_all)

structure RankedPosition where
  dimension : Dimension
  ranked : RankedFeatures dimension
  feature : FeatIdx dimension

theorem ranked_position : Regula.ExecutableContract @RankedFeatures.position (fun position =>
    Regula.Decides (· = true)
      (fun input : RankedPosition => ∃ held : RankIdx input.dimension,
        input.ranked.slots[held.val] = some input.feature)
      (Regula.Dependent.isSome fun input : RankedPosition =>
        @position input.dimension input.ranked input.feature)) :=
  ⟨present
    (fun input => ⟨fun accepted => by
        obtain ⟨found, located⟩ := Option.isSome_iff_exists.mp accepted
        exact ⟨found, RankedFeatures.position_slot _ _ _ located⟩,
      fun ⟨held, holds⟩ => by
        obtain ⟨found, located⟩ := RankedFeatures.position_complete _ held _ holds
        rw [located]
        rfl⟩)
    ⟨⟨sixteen, single, ⟨0, by decide⟩⟩, ⟨0, by decide⟩, by
      simp [single, RankedFeatures.ofSlots_def]⟩
    ⟨⟨sixteen, .empty sixteen, ⟨0, by decide⟩⟩, fun ⟨_, holds⟩ => by
      simp [RankedFeatures.empty_slots] at holds⟩⟩

theorem RankedFeatures_position_registered :
    Regula.RegisteredDecision @RankedFeatures.position := ⟨⟩

theorem ranked_position_value : Regula.ExecutableContract @RankedFeatures.position
    (fun position =>
      ∀ {dimension : Dimension} (ranked : RankedFeatures dimension) (feature : FeatIdx dimension)
        (found : RankIdx dimension),
        position ranked feature = some found ↔ ranked.slots[found.val] = some feature) :=
  ⟨fun ranked feature found => by
    constructor
    · exact RankedFeatures.position_slot ranked feature found
    · intro holds
      obtain ⟨located, returned⟩ := RankedFeatures.position_complete ranked found feature holds
      rw [returned, RankedFeatures.slot_unique ranked located found feature
        (RankedFeatures.position_slot ranked feature located returned) holds]⟩

structure ActiveSlot where
  interface : Interface
  profile : FeatureProfile
  config : Features.Config
  criterion : Criterion
  dimension : Dimension
  state : TemporalControl interface profile config criterion dimension

def phased (phase : Occupancy (OptionActivation true) (CommittedRun Grid.interface.actions true)) :
    TemporalControl Grid.interface ⟨.final, .perStep, .declared, .learned⟩ bank .discounted
      narrow :=
  let initial := TemporalControl.initial Grid.interface ⟨.final, .perStep, .declared, .learned⟩ bank
    .discounted narrow
  { initial with runtime := { initial.runtime with
      references := { initial.runtime.references with phase := phase } } }

theorem active_slot : Regula.ExecutableContract @TemporalControl.activeSlot (fun active =>
    Regula.Decides (·.isSome = true)
      (fun input : ActiveSlot =>
        (∃ slot activation, input.state.runtime.references.phase = .option slot activation) ∨
          ∃ run, input.state.runtime.references.phase = .exploring run ∧ run.origin ≠ none)
      (fun input : ActiveSlot => @active input.interface input.profile input.config
        input.criterion input.dimension input.state)) :=
  ⟨decides
    (fun input => by
      rcases input with ⟨interface, profile, config, criterion, dimension, state⟩
      show (state.runtime.references.phase.executing).isSome = true ↔ _
      rcases state.runtime.references.phase with _ | run | ⟨slot, activation⟩
      · simp [Occupancy.executing]
      · cases origin : run.origin <;> simp [Occupancy.executing, origin]
      · simp [Occupancy.executing])
    ⟨⟨Grid.interface, _, bank, .discounted, narrow,
        phased (.option ⟨0, by decide⟩ (.first true false))⟩,
      .inl ⟨⟨0, by decide⟩, .first true false, rfl⟩⟩
    ⟨⟨Grid.interface, _, bank, .discounted, narrow, phased .idle⟩, fun specified => by
      rcases specified with ⟨_, _, same⟩ | ⟨_, same, _⟩ <;> exact nomatch same⟩⟩

theorem TemporalControl_activeSlot_registered :
    Regula.RegisteredDecision @TemporalControl.activeSlot := ⟨⟩

theorem active_slot_value : Regula.ExecutableContract @TemporalControl.activeSlot (fun active =>
    ∀ {interface profile config criterion dimension}
      (state : TemporalControl interface profile config criterion dimension)
      (slot : Fin Acorn.FeatureConstants.skillCount),
      active state = some slot ↔
        (∃ activation, state.runtime.references.phase = .option slot activation) ∨
          ∃ run activation, state.runtime.references.phase = .exploring run ∧
            run.origin = some (slot, activation)) :=
  ⟨fun state slot => occupancy_executing_value.1 state.runtime.references.phase slot⟩

structure ForceNamed where
  action : Type
  force : Force action
  rest : Option action
  now : Instant

theorem force_named : Regula.ExecutableContract @Force.named (fun named =>
    Regula.Decides (· = true)
      (fun input : ForceNamed =>
        ((input.force.lapse = none ∨ ∃ lapse, input.force.lapse = some lapse ∧
            input.now.nanoseconds < lapse.nanoseconds) ∧ input.force.action ≠ none) ∨
          ((∃ lapse, input.force.lapse = some lapse ∧
            lapse.nanoseconds ≤ input.now.nanoseconds) ∧ input.rest ≠ none))
      (Regula.Dependent.isSome fun input : ForceNamed =>
        @named input.action input.force input.rest input.now)) :=
  ⟨decides
    (fun input => by
      rcases input with ⟨α, ⟨action, lapse⟩, rest, now⟩
      show (Force.named ⟨action, lapse⟩ rest now).isSome = true ↔ _
      rcases lapse with _ | lapse
      · cases action <;> simp [Force.named]
      · by_cases early : now.nanoseconds < lapse.nanoseconds
        · have late : ¬lapse.nanoseconds ≤ now.nanoseconds := Nat.not_le.mpr early
          cases action <;> simp [Force.named, early, late]
        · have late : lapse.nanoseconds ≤ now.nanoseconds := Nat.le_of_not_lt early
          cases rest <;> simp [Force.named, early, late])
    ⟨⟨Unit, ⟨some (), none⟩, none, ⟨0⟩⟩, .inl ⟨.inl rfl, nofun⟩⟩
    ⟨⟨Unit, ⟨none, none⟩, none, ⟨0⟩⟩, by simp⟩⟩

theorem Force_named_registered : Regula.RegisteredDecision @Force.named := ⟨⟩

theorem force_named_value : Regula.ExecutableContract @Force.named (fun named =>
    ∀ {α : Type} (force : Force α) (rest : Option α) (now : Instant),
      (force.lapse = none → named force rest now = force.action) ∧
        ∀ lapse, force.lapse = some lapse →
          named force rest now = if now.nanoseconds < lapse.nanoseconds then force.action
            else rest) :=
  ⟨fun force rest now => ⟨Force.named_lasting force rest now,
    fun lapse lapses => Force.named_lapse force rest now lapse lapses⟩⟩

private theorem serve_isSome {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {criterion : Criterion} {dimension : Dimension}
    (state : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) :
    (state.serve features).isSome = true ↔ ∃ committed,
      state.runtime.references.phase = .exploring committed ∧
        0 < committed.run.remaining.val := by
  unfold TemporalControl.serve
  rcases state.runtime.references.phase with _ | committed | ⟨slot, activation⟩
  · simp
  · have remains := run_serve.1.iff ⟨_, committed.run⟩
    change (committed.run.serve).isSome = true ↔ _ at remains
    rw [show (∃ other, Occupancy.exploring committed = .exploring other ∧
        0 < other.run.remaining.val) ↔ 0 < committed.run.remaining.val from
      ⟨fun ⟨_, same, positive⟩ => by cases same; exact positive,
        fun positive => ⟨_, rfl, positive⟩⟩, ← remains]
    dsimp only
    cases committed.run.serve <;> rfl
  · simp

private theorem serveDraw_isSome {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {criterion : Criterion} {dimension : Dimension}
    (state : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) :
    (state.serveDraw features).isSome = true ↔ ∃ committed,
      state.runtime.references.phase = .exploring committed ∧
        0 < committed.run.remaining.val := by
  unfold TemporalControl.serveDraw
  rcases state.runtime.references.phase with _ | committed | ⟨slot, activation⟩
  · simp
  · have remains := run_serve.1.iff ⟨_, committed.run⟩
    change (committed.run.serve).isSome = true ↔ _ at remains
    rw [show (∃ other, Occupancy.exploring committed = .exploring other ∧
        0 < other.run.remaining.val) ↔ 0 < committed.run.remaining.val from
      ⟨fun ⟨_, same, positive⟩ => by cases same; exact positive,
        fun positive => ⟨_, rfl, positive⟩⟩, ← remains]
    dsimp only
    cases committed.run.serve <;> rfl
  · simp

theorem temporal_serve : Regula.ExecutableContract @TemporalControl.serve (fun serve =>
    ∀ {interface profile config criterion dimension}
      (state : TemporalControl interface profile config criterion dimension)
      (features : SwiftTd.ActiveSet dimension),
      (serve state features).isSome = true ↔ ∃ committed,
        state.runtime.references.phase = .exploring committed ∧
          0 < committed.run.remaining.val) :=
  ⟨fun state features => serve_isSome state features⟩

theorem temporal_serve_frame : Regula.ExecutableContract @TemporalControl.serve (fun serve =>
    ∀ {interface profile config criterion dimension}
      (state next : TemporalControl interface profile config criterion dimension)
      (features : SwiftTd.ActiveSet dimension) (decision : TemporalDecision interface.actions),
      serve state features = some (next, decision) →
        ∃ committed rest, state.runtime.references.phase = .exploring committed ∧
          committed.run.serve = some (decision.action, rest) ∧
          decision.source = .explorationContinuation ∧
          next.runtime.references.phase = .exploring (.bare rest) ∧
          next.runtime.references.rng = state.runtime.references.rng) :=
  ⟨fun state next features decision served => state.serve_frame next features decision served⟩

theorem serve_draw : Regula.ExecutableContract @TemporalControl.serveDraw (fun serve =>
    ∀ {interface profile config criterion dimension}
      (state : TemporalControl interface profile config criterion dimension)
      (features : SwiftTd.ActiveSet dimension),
      (serve state features).isSome = true ↔ ∃ committed,
        state.runtime.references.phase = .exploring committed ∧
          0 < committed.run.remaining.val) :=
  ⟨fun state features => serveDraw_isSome state features⟩

theorem serve_draw_frame : Regula.ExecutableContract @TemporalControl.serveDraw (fun serve =>
    ∀ {interface profile config criterion dimension}
      (state next : TemporalControl interface profile config criterion dimension)
      (features : SwiftTd.ActiveSet dimension) (skip : Bool)
      (decision : TemporalDecision interface.actions),
      serve state features = some (next, skip, decision) →
        ∃ committed rest, state.runtime.references.phase = .exploring committed ∧
          committed.run.serve = some (decision.action, rest) ∧
          (skip = true ↔ committed.origin = none) ∧
          decision.source = .explorationContinuation ∧
          next.runtime.references.phase = .exploring (.bare rest) ∧
          next.runtime.references.rng = state.runtime.references.rng) :=
  ⟨fun state next features skip decision served => by
    unfold TemporalControl.serveDraw at served
    cases phase : state.runtime.references.phase with
    | idle => simp [phase] at served
    | option slot activation => simp [phase] at served
    | exploring committed =>
      simp only [phase] at served
      cases hs : committed.run.serve with
      | none => simp [hs] at served
      | some pair =>
        simp only [hs, bind, Option.bind, pure, Option.some.injEq] at served
        cases served
        refine ⟨committed, pair.2, rfl, hs, ?_, rfl, ?_, ?_⟩
        · cases committed.origin <;> simp
        · split <;> rfl
        · split
          all_goals exact congrArg (·.rng) (state.interrupt_frame committed.origin).2.1⟩

def silent : (horizons : List Discount) → Cumulants horizons
  | [] => .nil
  | _ :: rest => .cons none .zero (silent rest)

def quiet : Frame Grid.interface :=
  ⟨[], Nat.zero_le _, nofun, Vector.replicate _ 0, silent _, Vector.replicate _ false, false⟩

def foreignHeld : TemporalControl Grid.interface ⟨.final, .perStep, .declared, .learned⟩ bank
    .discounted narrow :=
  let held := phased (.option ⟨0, by decide⟩ (.first true false))
  held.withSkill ⟨0, by decide⟩
    { held.runtime.lifecycle.consumers.skills.get ⟨0, by decide⟩ with
      interest := .declared .featureChannels ⟨0, by decide⟩ }

private theorem foreignHeld_unsourced (features : SwiftTd.ActiveSet narrow) :
    (foreignHeld.runtime.lifecycle.consumers.skills.get ⟨0, by decide⟩).interest.potential
      features quiet.declared = none := by
  have declared : (foreignHeld.runtime.lifecycle.consumers.skills.get ⟨0, by decide⟩).interest =
      .declared .featureChannels ⟨0, by decide⟩ := by
    simp [foreignHeld, TemporalControl.withSkill, Vector.get, Fin.cast]
  rw [declared, Interest.potential_def]
  rfl

def foreignFree : TemporalControl Grid.interface ⟨.final, .perStep, .declared, .spatial⟩ bank
    .discounted narrow :=
  let initial := TemporalControl.initial Grid.interface ⟨.final, .perStep, .declared, .spatial⟩
    bank .discounted narrow
  initial.withSkill ⟨2, by decide⟩
    { initial.runtime.lifecycle.consumers.skills.get ⟨2, by decide⟩ with
      interest := .declared .featureChannels ⟨2, by decide⟩ }

private theorem select_unsourced {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {criterion : Criterion} {dimension : Dimension}
    (state : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials) (reward : Binary32)
    (goal : Bool) (slot : Fin Acorn.FeatureConstants.skillCount)
    (activation : OptionActivation (profile.mode != .frozen))
    (hierarchy : profile.usesHierarchy = true)
    (held : state.runtime.references.phase = .option slot activation)
    (unsourced : (state.runtime.lifecycle.consumers.skills.get slot).interest.potential features
      declared = none) :
    state.selectWithOperations models plan features declared reward goal = none := by
  unfold TemporalControl.selectWithOperations
  have phase : (state.prepareSelection models features reward).runtime.references.phase =
      .option slot activation := by
    rw [← held]
    unfold TemporalControl.prepareSelection
    dsimp only
    split <;> split <;> rfl
  have lifecycle := state.prepare_lifecycle models features reward
  generalize state.prepareSelection models features reward = prepared at phase lifecycle
  have served : prepared.serve features = none := by
    unfold TemporalControl.serve
    rw [phase]
  simp only [served, hierarchy, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [phase]
  dsimp only
  rw [show ((prepared.withPhase .idle).runtime.lifecycle.consumers.skills.get
      slot).interest.potential features declared = none by rw [← unsourced, ← lifecycle]; rfl]
  rfl

private theorem drawFirst_unsourced {interface : Interface} {profile : FeatureProfile}
    {config : Features.Config} {criterion : Criterion} {dimension : Dimension}
    (state : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials) (goal : Bool)
    (slot : Fin Acorn.FeatureConstants.skillCount)
    (activation : OptionActivation (profile.mode != .frozen))
    (hierarchy : profile.usesHierarchy = true)
    (held : state.runtime.references.phase = .option slot activation)
    (unsourced : (state.runtime.lifecycle.consumers.skills.get slot).interest.potential features
      declared = none) :
    state.drawFirst models plan features declared goal = none := by
  unfold TemporalControl.drawFirst
  have phase : (state.prepareDraw models features).runtime.references.phase =
      .option slot activation := by
    rw [← held]
    unfold TemporalControl.prepareDraw
    dsimp only
    split <;> rfl
  have lifecycle : (state.prepareDraw models features).runtime.lifecycle =
      state.runtime.lifecycle := by
    unfold TemporalControl.prepareDraw
    dsimp only
    split <;> rfl
  generalize state.prepareDraw models features = prepared at phase lifecycle
  have served : prepared.serveDraw features = none := by
    unfold TemporalControl.serveDraw
    rw [phase]
  simp only [served, hierarchy, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [phase]
  dsimp only
  rw [show ((prepared.withPhase .idle).runtime.lifecycle.consumers.skills.get
      slot).interest.potential features declared = none by rw [← unsourced, ← lifecycle]; rfl]
  rfl

theorem select_operations : Regula.ExecutableContract @TemporalControl.selectWithOperations
    (fun select =>
      (∀ {interface profile config criterion dimension}
        (state : TemporalControl interface profile config criterion dimension), state.Aligned →
        ∀ (models : OptionModelOps criterion dimension)
          (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
          (features : SwiftTd.ActiveSet dimension) (observation : Frame interface)
          (reward : Binary32) (goal : Bool),
          ∃ next decision, select state models plan features observation.declared reward goal =
            some (next, decision) ∧ next.Aligned) ∧
        ∃ (interface : Interface) (profile : FeatureProfile) (config : Features.Config)
          (criterion : Criterion) (dimension : Dimension)
          (state : TemporalControl interface profile config criterion dimension)
          (models : OptionModelOps criterion dimension)
          (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
          (features : SwiftTd.ActiveSet dimension) (observation : Frame interface)
          (reward : Binary32) (goal : Bool),
          select state models plan features observation.declared reward goal = none) :=
  ⟨⟨fun state aligned models plan features observation reward goal =>
      state.select_total aligned models plan features observation reward goal,
    ⟨Grid.interface, _, bank, .discounted, narrow, foreignHeld,
      modelOperations .discounted narrow,
      planningBoundary .none, .empty narrow, quiet, .zero, false,
      select_unsourced _ _ _ _ _ _ _ ⟨0, by decide⟩ (.first true false) rfl rfl
        (foreignHeld_unsourced _)⟩⟩⟩

theorem temporal_select : Regula.ExecutableContract @TemporalControl.select (fun select =>
    (∀ {interface profile config criterion dimension}
      (state : TemporalControl interface profile config criterion dimension), state.Aligned →
      ∀ (planning : PlanningSelection) (features : SwiftTd.ActiveSet dimension)
        (observation : Frame interface) (reward : Binary32) (goal : Bool),
        ∃ next decision, select state planning features observation.declared reward goal =
          some (next, decision) ∧ next.Aligned) ∧
      ∃ (interface : Interface) (profile : FeatureProfile) (config : Features.Config)
        (criterion : Criterion) (dimension : Dimension)
        (state : TemporalControl interface profile config criterion dimension)
        (planning : PlanningSelection) (features : SwiftTd.ActiveSet dimension)
        (observation : Frame interface) (reward : Binary32) (goal : Bool),
        select state planning features observation.declared reward goal = none) :=
  ⟨⟨fun state aligned planning features observation reward goal =>
      state.select_total aligned _ _ features observation reward goal,
    ⟨Grid.interface, _, bank, .discounted, narrow, foreignHeld, .none, .empty narrow, quiet,
      .zero,
      false, select_unsourced _ _ _ _ _ _ _ ⟨0, by decide⟩ (.first true false) rfl rfl
        (foreignHeld_unsourced _)⟩⟩⟩

theorem temporal_step : Regula.ExecutableContract @TemporalControl.step (fun step =>
    (∀ {interface profile config criterion dimension}
      (state : TemporalControl interface profile config criterion dimension), state.Aligned →
      ∀ (planning : PlanningSelection) (features : SwiftTd.ActiveSet dimension)
        (observation : Frame interface) (reward : Binary32) (goal : Bool),
        ∃ next decision, step state planning features observation reward goal =
          some (next, decision) ∧ next.Aligned) ∧
      ∃ (interface : Interface) (profile : FeatureProfile) (config : Features.Config)
        (criterion : Criterion) (dimension : Dimension)
        (state : TemporalControl interface profile config criterion dimension)
        (planning : PlanningSelection) (features : SwiftTd.ActiveSet dimension)
        (observation : Frame interface) (reward : Binary32) (goal : Bool),
        step state planning features observation reward goal = none) :=
  ⟨⟨fun state aligned planning features observation reward goal =>
      state.step_total aligned planning features observation reward goal,
    ⟨Grid.interface, _, bank, .discounted, narrow, foreignHeld, .none, .empty narrow, quiet,
      .zero,
      false, by
        rw [TemporalControl.step_parts]
        change (foreignHeld.selectWithOperations _ _ _ quiet.declared _ _).map _ = none
        rw [select_unsourced foreignHeld _ _ _ _ _ _ ⟨0, by decide⟩ (.first true false) rfl rfl
          (foreignHeld_unsourced _)]
        rfl⟩⟩⟩

theorem draw_first : Regula.ExecutableContract @TemporalControl.drawFirst (fun draw =>
    (∀ {interface profile config criterion dimension}
      (state : TemporalControl interface profile config criterion dimension), state.Aligned →
      ∀ (models : OptionModelOps criterion dimension)
        (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
        (features : SwiftTd.ActiveSet dimension) (observation : Frame interface) (goal : Bool),
        ∃ next owed decision, draw state models plan features observation.declared goal =
          some (next, owed, decision) ∧ next.Aligned) ∧
      ∃ (interface : Interface) (profile : FeatureProfile) (config : Features.Config)
        (criterion : Criterion) (dimension : Dimension)
        (state : TemporalControl interface profile config criterion dimension)
        (models : OptionModelOps criterion dimension)
        (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
        (features : SwiftTd.ActiveSet dimension) (observation : Frame interface) (goal : Bool),
        draw state models plan features observation.declared goal = none) :=
  ⟨⟨fun state aligned models plan features observation goal =>
      state.drawFirst_total aligned models plan features observation goal,
    ⟨Grid.interface, _, bank, .discounted, narrow, foreignHeld,
      modelOperations .discounted narrow,
      planningBoundary .none, .empty narrow, quiet, false,
      drawFirst_unsourced _ _ _ _ _ _ ⟨0, by decide⟩ (.first true false) rfl rfl
        (foreignHeld_unsourced _)⟩⟩⟩

theorem dispatch_meta : Regula.ExecutableContract @TemporalControl.dispatchMeta (fun dispatch =>
    ∀ {interface profile config criterion dimension}
      (state : TemporalControl interface profile config criterion dimension)
      (models : OptionModelOps criterion dimension) (features : SwiftTd.ActiveSet dimension)
      (declared : DeclaredPotentials) (reward : Binary32) (goal : Bool)
      (decision : PolicyDecision metaCount) (ended : Option EndEvent),
      (dispatch state models features declared reward goal decision ended).isSome = true ↔
        ∀ slot : Fin Acorn.FeatureConstants.skillCount, decision.action.val = slot.val + 1 →
          (∃ assignment,
              state.runtime.lifecycle.consumers.skills[slot.val].interest = .learned assignment) ∨
            ∃ tag, state.runtime.lifecycle.consumers.skills[slot.val].interest =
              .declared declared.origin tag) :=
  ⟨fun state models features declared reward goal decision ended => by
    rw [TemporalControl.dispatchMeta_eq]
    have kept := state.learnMeta_interest features decision
    generalize state.learnMeta features decision = learned at kept
    dsimp only
    cases named : skillOfMeta decision.action with
    | none =>
      refine ⟨fun _ slot same =>
        absurd ((skill_of_meta_value.1 _ slot).mpr same) (by simp [named]), fun _ => rfl⟩
    | some slot =>
      dsimp only
      have value := (skill_of_meta_value.1 decision.action slot).mp named
      have only : ∀ other : Fin Acorn.FeatureConstants.skillCount,
          decision.action.val = other.val + 1 → other = slot := fun other same =>
        Fin.ext (by omega)
      have interest : (learned.runtime.lifecycle.consumers.skills.get slot).interest =
          state.runtime.lifecycle.consumers.skills[slot.val].interest := kept slot
      rw [interest]
      constructor
      · intro accepted other same
        rw [only other same]
        revert accepted
        cases state.runtime.lifecycle.consumers.skills[slot.val].interest with
        | learned assignment => exact fun _ => .inl ⟨assignment, rfl⟩
        | declared origin tag =>
          simp only [Interest.potential_def]
          split
          · rename_i same
            exact fun _ => .inr ⟨tag, by rw [same]⟩
          · simp [bind, Option.bind]
      · intro sourced
        rcases sourced slot value with
          ⟨assignment, learnedInterest⟩ | ⟨tag, declaredInterest⟩
        · rw [learnedInterest, Interest.potential_def]
          rfl
        · rw [declaredInterest]
          simp [Interest.potential_def, bind, Option.bind]⟩

private theorem foreignFree_start_meta_action :
    let start := (foreignFree.refreshFree none).1.planFree (planningBoundary .none) (.empty narrow)
    (start.drawMeta (.empty narrow)).2.action = ⟨3, by decide⟩ ∧
      (start.runtime.lifecycle.consumers.skills.get ⟨2, by decide⟩).interest =
        .declared .featureChannels ⟨2, by decide⟩ ∧
      (foreignFree.refreshFree none).2 = none := by
  have hrefresh : (foreignFree.refreshFree none).1.runtime.lifecycle.consumers.metaController =
      foreignFree.runtime.lifecycle.consumers.metaController ∧
      ((foreignFree.refreshFree none).1.runtime.lifecycle.consumers.skills.get ⟨2, by decide⟩).interest =
        .declared .featureChannels ⟨2, by decide⟩ ∧
      (foreignFree.refreshFree none).1.runtime.references.rng = foreignFree.runtime.references.rng ∧
      (foreignFree.refreshFree none).1.metaRate = foreignFree.metaRate ∧
      (foreignFree.refreshFree none).2 = none := by
    have hr : (Handcrafted.SubtaskPolicy.spatial == Handcrafted.SubtaskPolicy.learned) = false := rfl
    refine ⟨?_, ?_, rfl, rfl, ?_⟩
    · simp only [TemporalControl.refreshFree, FeatureProfile.ranksSubtasks, hr,
        FreeDispatch.refreshModels_keep]
      exact (FreeDispatch.rerankModels_preserves _).2.2.2.1
    · have hskill := FreeDispatch.rerankModels_skill
        (⟨foreignFree.runtime.lifecycle, foreignFree.runtime.references.modelPredictions,
          (none : Option (Closing Grid.interface.actions bank .discounted narrow
            Grid.interface.layout (EndingPayload true)))⟩)
        ⟨2, by decide⟩
      simp only [TemporalControl.refreshFree, FeatureProfile.ranksSubtasks, hr,
        FreeDispatch.refreshModels_keep]
      change ((⟨foreignFree.runtime.lifecycle, foreignFree.runtime.references.modelPredictions,
        (none : Option (Closing Grid.interface.actions bank .discounted narrow
          Grid.interface.layout (EndingPayload true)))⟩ :
        FreeDispatch _ _ _ _ _ _ _).rerankModels.lifecycle.consumers.skills[2]).interest = _
      rw [hskill]
      simp [foreignFree, TemporalControl.withSkill]
    · simp only [TemporalControl.refreshFree, FeatureProfile.ranksSubtasks, hr,
        FreeDispatch.refreshModels_keep]
      exact (FreeDispatch.rerankModels_preserves _).2.1
  have hplan := TemporalControl.planFree_none (foreignFree.refreshFree none).1 (.empty narrow)
  have hsnap :
      (((foreignFree.refreshFree none).1.planFree (planningBoundary .none)
          (.empty narrow)).runtime.lifecycle.consumers.metaController.snapshot (count := metaCount)
        (.empty narrow)
        ((foreignFree.refreshFree none).1.planFree (planningBoundary .none) (.empty narrow)).metaRate) =
      ⟨Vector.replicate metaCount.word.toNat .zero, declaredRate⟩ := by
    rw [hplan.1, hplan.2, hrefresh.1, hrefresh.2.2.2.1]
    have hsd := Controller.snapshot_def (count := metaCount)
      foreignFree.runtime.lifecycle.consumers.metaController (.empty narrow) foreignFree.metaRate
    have hpd := Controller.predictAll_def (actions := metaCount.word.toNat)
      foreignFree.runtime.lifecycle.consumers.metaController (.empty narrow)
    rw [hsd, hpd]
    have hpred : ∀ {cfg : Acorn.Config} (learner : Managed cfg narrow),
        learner.state.linearPrediction (.empty narrow) = .zero := by
      intro cfg learner
      simp [NumericState.linearPrediction_eq_sumFrom, SwiftTd.ActiveSet.empty, Binary32.sumFrom_def]
    simp only [hpred, TemporalControl.metaRate_def, TemporalControl.primitiveRate_def, foreignFree,
      TemporalControl.withSkill, TemporalControl.initial, Ensemble.initial_def,
      Controller.initial_def]
    have hv : Vector.map (fun _ : Managed (Criterion.discounted.config .control) narrow => Binary32.zero)
        (Vector.ofFn fun _ : Fin metaCount.word.toNat =>
          Managed.initial (Criterion.discounted.config .control) narrow) =
        Vector.replicate metaCount.word.toNat Binary32.zero :=
      Vector.ext fun i hi => by simp
    exact congrArg (PolicySnapshot.mk · declaredRate) hv
  refine ⟨?_, ?_, hrefresh.2.2.2.2⟩
  · unfold TemporalControl.drawMeta
    rw [hsnap, PolicySnapshot.draw_def]
    dsimp only
    rw [PolicyDecision.stored_action]
    change (if foreignFree.runtime.references.rng.nextF64.1.less
        (Conversion.widen declaredRate.value) = true then
      uniformAction metaCount foreignFree.runtime.references.rng.nextF64.2
    else
      PolicySnapshot.greedy ⟨Vector.replicate metaCount.word.toNat .zero, declaredRate⟩
        foreignFree.runtime.references.rng.nextF64.2).1 = ⟨3, by decide⟩
    rw [PolicySnapshot.greedy_def, PolicySnapshot.candidates_def, PolicySnapshot.best_def]
    have hres : ∀ (a b c d : Action metaCount.word.toNat) (s : UInt64)
        (p : Action metaCount.word.toNat) (r : Rng.Xoshiro256),
        reservoir [a, b, c, d] s p r =
          let s1 := s + 1; let d1 := r.nextBelow (Word.Count.ofWord s1)
          let p1 := if d1.1.val == 0 then a else p
          let s2 := s1 + 1; let d2 := d1.2.nextBelow (Word.Count.ofWord s2)
          let p2 := if d2.1.val == 0 then b else p1
          let s3 := s2 + 1; let d3 := d2.2.nextBelow (Word.Count.ofWord s3)
          let p3 := if d3.1.val == 0 then c else p2
          let s4 := s3 + 1; let d4 := d3.2.nextBelow (Word.Count.ofWord s4)
          (if d4.1.val == 0 then d else p3, d4.2) := by
      intro a b c d s p r
      simp only [reservoir_cons, reservoir_nil]
    have hcand : List.filter (fun action : Action metaCount.word.toNat =>
        decide (((((Vector.replicate metaCount.word.toNat Binary32.zero).toList.drop 1).foldl
          (fun best value => if best.Less value then value else best)
          ((Vector.replicate metaCount.word.toNat Binary32.zero).get (firstAction metaCount))).sub
            tieWindow).LessOrEqual ((Vector.replicate metaCount.word.toNat Binary32.zero).get action)))
        (List.finRange metaCount.word.toNat) =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] := by
      decide +kernel
    rw [hcand, hres]
    decide +kernel
  · simpa [TemporalControl.planFree] using hrefresh.2.1

theorem at_boundary : Regula.ExecutableContract @TemporalControl.atBoundary (fun boundary =>
    (∀ {interface profile config criterion dimension}
      (state : TemporalControl interface profile config criterion dimension), state.Aligned →
      ∀ (models : OptionModelOps criterion dimension)
        (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
        (features : SwiftTd.ActiveSet dimension) (observation : Frame interface)
        (reward : Binary32) (goal : Bool)
        (closing : Option (Closing interface.actions config criterion dimension interface.layout
          (EndingPayload (profile.mode != .frozen))))
        (ended : Option EndEvent),
        ∃ next decision, boundary state models plan features observation.declared reward goal
          closing ended = some (next, decision) ∧ next.Aligned) ∧
      ∃ (interface : Interface) (profile : FeatureProfile) (config : Features.Config)
        (criterion : Criterion) (dimension : Dimension)
        (state : TemporalControl interface profile config criterion dimension)
        (models : OptionModelOps criterion dimension)
        (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
        (features : SwiftTd.ActiveSet dimension) (observation : Frame interface)
        (reward : Binary32) (goal : Bool)
        (closing : Option (Closing interface.actions config criterion dimension interface.layout
          (EndingPayload (profile.mode != .frozen))))
        (ended : Option EndEvent),
        boundary state models plan features observation.declared reward goal closing ended =
          none) :=
  ⟨⟨fun state aligned models plan features observation reward goal closing ended =>
      state.boundary_total aligned models plan features observation reward goal closing ended,
    ⟨Grid.interface, _, bank, .discounted, narrow, foreignFree,
      modelOperations .discounted narrow,
      planningBoundary .none, .empty narrow, quiet, .zero, false, none, none, by
        obtain ⟨hact, hint, hclose⟩ := foreignFree_start_meta_action
        unfold TemporalControl.atBoundary
        dsimp only
        rw [hclose]
        dsimp only
        unfold TemporalControl.dispatchMeta
        dsimp only
        rw [hact]
        have hsk : skillOfMeta ⟨3, by decide⟩ = some ⟨2, by decide⟩ := rfl
        rw [hsk]
        dsimp only
        have hskill : ((((foreignFree.refreshFree none).1.planFree (planningBoundary .none)
            (.empty narrow)).drawMeta (.empty narrow)).1.learnMeta (.empty narrow)
            (((foreignFree.refreshFree none).1.planFree (planningBoundary .none)
              (.empty narrow)).drawMeta (.empty narrow)).2).runtime.lifecycle.consumers.skills.get
            ⟨2, by decide⟩ =
            ((foreignFree.refreshFree none).1.planFree (planningBoundary .none)
              (.empty narrow)).runtime.lifecycle.consumers.skills.get ⟨2, by decide⟩ := by
          simp [TemporalControl.learnMeta, TemporalControl.drawMeta]
        rw [hskill, hint, Interest.potential_def]
        rfl⟩⟩⟩

theorem draw_boundary : Regula.ExecutableContract @TemporalControl.drawBoundary (fun boundary =>
    (∀ {interface profile config criterion dimension}
      (state : TemporalControl interface profile config criterion dimension), state.Aligned →
      ∀ (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
        (features : SwiftTd.ActiveSet dimension) (observation : Frame interface)
        (closing : Option (Closing interface.actions config criterion dimension interface.layout
          (EndingPayload (profile.mode != .frozen))))
        (estimate : Binary32),
        ∃ next owed decision, boundary state plan features observation.declared closing estimate =
          some (next, owed, decision) ∧ next.Aligned) ∧
      ∃ (interface : Interface) (profile : FeatureProfile) (config : Features.Config)
        (criterion : Criterion) (dimension : Dimension)
        (state : TemporalControl interface profile config criterion dimension)
        (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
        (features : SwiftTd.ActiveSet dimension) (observation : Frame interface)
        (closing : Option (Closing interface.actions config criterion dimension interface.layout
          (EndingPayload (profile.mode != .frozen))))
        (estimate : Binary32),
        boundary state plan features observation.declared closing estimate = none) :=
  ⟨⟨fun state aligned plan features observation closing estimate =>
      state.drawBoundary_total aligned plan features observation closing estimate,
    ⟨Grid.interface, _, bank, .discounted, narrow, foreignFree, planningBoundary .none,
      .empty narrow, quiet, none, .zero, by
        obtain ⟨hact, hint, _⟩ := foreignFree_start_meta_action
        unfold TemporalControl.drawBoundary
        dsimp only
        rw [hact]
        have hsk : skillOfMeta ⟨3, by decide⟩ = some ⟨2, by decide⟩ := rfl
        rw [hsk]
        dsimp only [TemporalControl.drawMeta]
        rw [hint, Interest.potential_def]
        rfl⟩⟩⟩

private theorem ratio_admit_isSome (n d : Nat) :
    (Agreement.Ratio.admit n d).isSome = true ↔ 0 < d ∧ n ≤ d := by
  unfold Agreement.Ratio.admit
  split
  · split <;> simp_all
  · simp_all

theorem agreement_precision : Regula.ExecutableContract Agreement.precision (fun precision =>
    Regula.Decides (·.isSome = true)
      (fun input : (Discount × Nat) × Binary32 =>
        input.2.Finite ∧ input.1.2 ≤ FeatureConstants.maxSettlement ∧
          0 < (2 ^ Agreement.unitExponent - Agreement.magnitudeUnits input.1.1.gamma) *
            Agreement.envelopeUnits input.1.1 ∧
          (Agreement.magnitudeUnits input.2 + Agreement.powerRoundingUnits input.1.2) *
            2 ^ Agreement.unitExponent ≤
            (2 ^ Agreement.unitExponent - Agreement.magnitudeUnits input.1.1.gamma) *
              Agreement.envelopeUnits input.1.1 ∧
          0 < Agreement.envelopeUnits input.1.1 ∧
          Agreement.returnRoundingUnits input.1.2 ≤ Agreement.envelopeUnits input.1.1)
      (Function.uncurry (Function.uncurry precision))) :=
  ⟨decides
    (fun ⟨⟨discount, steps⟩, power⟩ => by
      change (Agreement.precision discount steps power).isSome = true ↔ _
      unfold Agreement.precision
      by_cases hf : power.Finite
      · by_cases hs : steps ≤ FeatureConstants.maxSettlement
        · have hcond : (!decide power.Finite || decide (steps > FeatureConstants.maxSettlement)) = false := by
            simp [hf, Nat.not_lt.mpr hs]
          simp only [hcond, Bool.false_eq_true, ↓reduceIte, bind, Option.bind, pure]
          cases htail : Agreement.Ratio.admit
              ((Agreement.magnitudeUnits power + Agreement.powerRoundingUnits steps) *
                2 ^ Agreement.unitExponent)
              ((2 ^ Agreement.unitExponent - Agreement.magnitudeUnits discount.gamma) *
                Agreement.envelopeUnits discount) with
          | none =>
            have hnot : ¬ (0 < (2 ^ Agreement.unitExponent - Agreement.magnitudeUnits discount.gamma) *
                Agreement.envelopeUnits discount ∧
              (Agreement.magnitudeUnits power + Agreement.powerRoundingUnits steps) *
                2 ^ Agreement.unitExponent ≤
                (2 ^ Agreement.unitExponent - Agreement.magnitudeUnits discount.gamma) *
                  Agreement.envelopeUnits discount) := by
              intro h; have := (ratio_admit_isSome _ _).mpr h; rw [htail] at this; cases this
            simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
            intro ⟨_, _, h1, h2, _, _⟩
            exact hnot ⟨h1, h2⟩
          | some tail =>
            have hok : 0 < (2 ^ Agreement.unitExponent - Agreement.magnitudeUnits discount.gamma) *
                Agreement.envelopeUnits discount ∧
              (Agreement.magnitudeUnits power + Agreement.powerRoundingUnits steps) *
                2 ^ Agreement.unitExponent ≤
                (2 ^ Agreement.unitExponent - Agreement.magnitudeUnits discount.gamma) *
                  Agreement.envelopeUnits discount :=
              (ratio_admit_isSome _ _).mp (by rw [htail]; rfl)
            cases hround : Agreement.Ratio.admit (Agreement.returnRoundingUnits steps)
                (Agreement.envelopeUnits discount) with
            | none =>
              have hnot : ¬ (0 < Agreement.envelopeUnits discount ∧
                  Agreement.returnRoundingUnits steps ≤ Agreement.envelopeUnits discount) := by
                intro h; have := (ratio_admit_isSome _ _).mpr h; rw [hround] at this; cases this
              simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
              intro ⟨_, _, _, _, h3, h4⟩
              exact hnot ⟨h3, h4⟩
            | some rounding =>
              have hrok : 0 < Agreement.envelopeUnits discount ∧
                  Agreement.returnRoundingUnits steps ≤ Agreement.envelopeUnits discount :=
                (ratio_admit_isSome _ _).mp (by rw [hround]; rfl)
              exact ⟨fun _ => ⟨hf, hs, hok.1, hok.2, hrok.1, hrok.2⟩, fun _ => rfl⟩
        · have hcond : (!decide power.Finite || decide (steps > FeatureConstants.maxSettlement)) = true := by
            simp [Nat.lt_of_not_ge hs]
          simp only [hcond, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
          intro ⟨_, hle, _⟩
          exact hs hle
      · have hcond : (!decide power.Finite || decide (steps > FeatureConstants.maxSettlement)) = true := by
          simp [hf]
        simp only [hcond, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
        intro ⟨hfin, _⟩
        exact hf hfin)
    ⟨((.g99, 0), .zero), by decide⟩
    ⟨((.g99, 0), ⟨0x7fc00000⟩), by decide⟩⟩

theorem Agreement_precision_registered : Regula.RegisteredDecision @Agreement.precision := ⟨⟩

private theorem expSaturation_ends (value : Binary32) :
    match Portable.expSaturation value with
    | some result =>
      if value.isNaN then result = value
      else if !value.less ⟨Acorn.Constants.expOverflowBits⟩ then result = ⟨0x7f800000⟩
      else !(Binary32.mk Acorn.Constants.expUnderflowBits).less value ∧ result = .zero
    | none => value.Finite ∧
        (Binary32.mk Acorn.Constants.expUnderflowBits).less value = true ∧
        value.less ⟨Acorn.Constants.expOverflowBits⟩ = true := by
  by_cases nan : value.isNaN = true
  · simp [Portable.expSaturation, nan]
  · by_cases high : (!value.less ⟨Acorn.Constants.expOverflowBits⟩) = true
    · simp [Portable.expSaturation, nan, high]
    · by_cases low : (!(Binary32.mk Acorn.Constants.expUnderflowBits).less value) = true
      · simp [Portable.expSaturation, nan, high, low]
      · simp only [Portable.expSaturation, nan, high, low]
        have hn : value.isNaN = false := by simpa using nan
        have hh : value.less ⟨Acorn.Constants.expOverflowBits⟩ = true := by simpa using high
        have hl : (Binary32.mk Acorn.Constants.expUnderflowBits).less value = true := by simpa using low
        refine ⟨?_, hl, hh⟩
        have hhn : (Binary32.mk Acorn.Constants.expOverflowBits).isNaN = false := rfl
        have hln : (Binary32.mk Acorn.Constants.expUnderflowBits).isNaN = false := rfl
        have hhk : (Binary32.mk Acorn.Constants.expOverflowBits).key = 0x42b20000 := rfl
        have hlk : (Binary32.mk Acorn.Constants.expUnderflowBits).key = -0x42d00000 := rfl
        simp only [Binary32.less_eq_key, hn, hhn, Bool.not_false, Bool.true_and, decide_eq_true_eq] at hh
        simp only [Binary32.less_eq_key, hn, hln, Bool.not_false, Bool.true_and, decide_eq_true_eq] at hl
        rw [hhk] at hh
        rw [hlk] at hl
        change value.magnitude < 0x7f800000
        by_cases hs : value.negative = true
        · simp only [Binary32.key_eq_negative, hs, ↓reduceIte] at hh hl
          omega
        · simp only [Binary32.key_eq_negative, hs] at hh hl
          omega

theorem exp_saturation : Regula.ExecutableContract Portable.expSaturation
    (Regula.Decides (· = none)
      (fun value : Binary32 => value.Finite ∧
        (Binary32.mk Acorn.Constants.expUnderflowBits).Less value ∧
          value.Less ⟨Acorn.Constants.expOverflowBits⟩)) :=
  ⟨{ sound := fun value admitted => by
       have ends := expSaturation_ends value
       rw [admitted] at ends
       exact ⟨ends.1, (Binary32.less_iff _ _).mp ends.2.1, (Binary32.less_iff _ _).mp ends.2.2⟩
     accepted := ⟨.zero, by decide⟩
     complete := fun value ⟨finite, above, below⟩ => by
       have above := (Binary32.less_iff _ _).mpr above
       have below := (Binary32.less_iff _ _).mpr below
       have ends := expSaturation_ends value
       cases saturated : Portable.expSaturation value with
       | none => rfl
       | some result =>
         rw [saturated] at ends
         have number : value.isNaN = false := by
           cases nan : value.isNaN with
           | false => rfl
           | true =>
             rw [Binary32.isNaN_eq_magnitude] at nan
             have high := of_decide_eq_true nan
             unfold Binary32.Finite at finite
             omega
         simp [number, above, below] at ends
     refused := ⟨⟨0x7fc00000⟩, by decide⟩ }⟩

theorem Portable_expSaturation_registered : Regula.RegisteredDecision @Portable.expSaturation := ⟨⟩

structure InterestPotential where
  config : Features.Config
  dimension : Dimension
  interest : Interest config
  features : SwiftTd.ActiveSet dimension
  declared : DeclaredPotentials

theorem interest_potential : Regula.ExecutableContract @Interest.potential (fun potential =>
    Regula.Decides (·.isSome = true)
      (fun input : InterestPotential => (∃ assignment, input.interest = .learned assignment) ∨
        ∃ origin tag, input.interest = .declared origin tag ∧ origin = input.declared.origin)
      (fun input : InterestPotential =>
        @potential input.config input.dimension input.interest input.features
          input.declared)) :=
  ⟨decides
    (fun ⟨config, _, interest, features, declared⟩ => by
      change (interest.potential features declared).isSome = true ↔
        (∃ assignment, interest = .learned assignment) ∨
          ∃ origin tag, interest = .declared origin tag ∧ origin = declared.origin
      cases interest with
      | learned assignment =>
        exact ⟨fun _ => .inl ⟨assignment, rfl⟩, fun _ => by rw [Interest.potential_def]; rfl⟩
      | declared origin tag =>
        by_cases same : origin = declared.origin
        · rw [show (Interest.declared (config := config) origin tag).potential features
            declared = some (declared.values.get tag) from by
              rw [Interest.potential_def]; exact ite_eq_left same]
          exact ⟨fun _ => .inr ⟨origin, tag, rfl, same⟩, fun _ => rfl⟩
        · have hnone : (Interest.declared (config := config) origin tag).potential features
              declared = none := by
            simp only [Interest.potential_def, same, ↓reduceIte]
          rw [hnone]
          refine ⟨fun accepted => absurd accepted (by decide), ?_⟩
          rintro (⟨_, ⟨⟩⟩ | ⟨_, _, ⟨⟩, matched⟩)
          exact absurd matched same)
    ⟨⟨bank, narrow, .declared .cumulants ⟨0, by decide⟩, .empty narrow,
      ⟨.cumulants, .replicate _ false⟩⟩, .inr ⟨.cumulants, ⟨0, by decide⟩, rfl, rfl⟩⟩
    ⟨⟨bank, narrow, .declared .spatialPotentials ⟨0, by decide⟩, .empty narrow,
      ⟨.cumulants, .replicate _ false⟩⟩, by rintro (⟨_, ⟨⟩⟩ | ⟨_, _, ⟨⟩, ⟨⟩⟩)⟩⟩

theorem Features_Interest_potential_registered :
    Regula.RegisteredDecision @Features.Interest.potential := ⟨⟩

structure ClearAt where
  config : Acorn.Config
  dimension : Dimension
  state : NumericState config dimension
  index : FeatIdx dimension

private def clearAtControl : Acorn.Config := ⟨.control, .differential⟩

private def clearAtFirst : FeatIdx narrow := ⟨0, by decide⟩

private def clearAtTraced : NumericState clearAtControl narrow :=
  let fresh := NumericState.initial clearAtControl narrow
  { fresh with transient := { fresh.transient with z := #v[⟨⟨0x3f800000⟩⟩] } }

theorem learner_clear : Regula.ExecutableContract @NumericState.clearAt (fun clearAt =>
    Regula.Decides (· = true)
      (fun input : ClearAt =>
        (input.state.transient.z.get input.index).value = .zero ∧
          (input.state.transient.zDelta.get input.index).value = .zero ∧
          (input.state.transient.zBar.get input.index).value = .zero ∧
          (input.state.transient.lastAlpha.get input.index).value = .zero ∧
          (input.state.transient.deltaWeight.get input.index).value = .zero ∧
          (input.state.transient.h.get input.index).value = .zero ∧
          (input.state.transient.hOld.get input.index).value = .zero ∧
          (input.state.transient.hTemp.get input.index).value = .zero ∧
          (input.state.transient.p.get input.index).value = .zero)
      (fun input : ClearAt => @clearAt input.config input.dimension input.state input.index)) :=
  ⟨decides
    (fun input => by
      simp only [NumericState.clearAt, Bool.and_eq_true, beq_iff_eq, and_assoc])
    ⟨⟨clearAtControl, narrow, NumericState.initial _ _, clearAtFirst⟩,
      by simp only [NumericState.initial, TransientState.zero_def]; decide⟩
    ⟨⟨clearAtControl, narrow, clearAtTraced, clearAtFirst⟩,
      by simp only [clearAtTraced, NumericState.initial, TransientState.zero_def]; decide⟩⟩

theorem NumericState_clearAt_registered : Regula.RegisteredDecision @NumericState.clearAt := ⟨⟩

end Acorn.Decisions
