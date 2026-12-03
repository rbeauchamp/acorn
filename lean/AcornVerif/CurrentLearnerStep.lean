module

public import AcornPrimitives.SwiftTd
public import AcornContractsVerif.CurrentArithmetic
public import AcornVerif.CurrentBackupBounds
public import AcornVerif.CurrentCreditHorizon
public import AcornContractsVerif.CurrentDivision
public import AcornVerif.CurrentLearner
public import AcornVerif.CurrentLearnerArithmetic
public import AcornVerif.CurrentPrediction
public import AcornVerif.CurrentPreReward
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace AcornVerif.CurrentLearnerStep
open Acorn
open Float.Model (Format totalExponent UnpackedFloat)
open AcornVerif.CurrentArithmetic AcornVerif.CurrentBackupBounds AcornVerif.CurrentCreditHorizon
open AcornVerif.CurrentDivision AcornVerif.CurrentLearner AcornVerif.CurrentLearnerArithmetic
open AcornVerif.CurrentPrediction AcornVerif.CurrentPreReward

private theorem zero_add_inert_project (rule : ValueRule) {dw : Binary32} (hdw : Inert32 dw) :
    (Weight.project rule (Binary32.zero.add dw)).value = .zero := by
  rcases hdw with hz | hn
  · rcases isZero_bits dw hz with bits | bits
    · have hEq : dw = ⟨0⟩ := by obtain ⟨r⟩ := dw; simp only at bits; subst bits; rfl
      have hAdd : Binary32.zero.add ⟨0⟩ = .zero := by decide
      rw [hEq, hAdd, Weight.project_zero]
    · have hEq : dw = ⟨0x80000000⟩ := by
        obtain ⟨r⟩ := dw; simp only at bits; subst bits; rfl
      have hAdd : Binary32.zero.add ⟨0x80000000⟩ = .zero := by decide
      rw [hEq, hAdd, Weight.project_zero]
  · have hm : (Float32.ofBits dw.bits).toModel.unpack = .notANumber := by
      change UnpackedFloat.unpack Format.binary32
        (UnpackedFloat.pack Format.binary32
          (UnpackedFloat.unpack Format.binary32 dw.bits.toBitVec)) = _
      rw [CurrentPreReward.nan_unpack dw hn]
      rfl
    have hNaN : (Binary32.zero.add dw).isNaN = true := by
      change (⟨(Float32.Model.pack (UnpackedFloat.add Format.binary32
        (Float32.ofBits Binary32.zero.bits).toModel.unpack
        (Float32.ofBits dw.bits).toModel.unpack)).toBits⟩ : Binary32).isNaN = true
      rw [hm]
      decide
    rw [Weight.project_eq]
    change (Binary32.zero.add dw).project rule.domain.range.upper = .zero
    unfold Binary32.project
    simp only [hNaN, ↓reduceIte]

structure ExactZeroCalm {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) : Prop where
  calm : Calm st
  exactWeights : ∀ idx, (st.weights.get idx).value = .zero

theorem exactZeroCalm_initial {cfg : Acorn.Config} {dim : Dimension} :
    ExactZeroCalm (NumericState.initial cfg dim) where
  calm := Calm.initial
  exactWeights idx := by
    change ((Vector.replicate _ (Weight.project cfg.rule .zero)).get idx).value = .zero
    rw [get_replicate_vec, Weight.project_zero]

private theorem exactZeroCalm_firstLoop {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (hEz : ExactZeroCalm st) (delta vDelta decay : Binary32)
    (hd : Inert32 delta) (hv : Inert32 vDelta) :
    ExactZeroCalm (st.learnFirstLoop cfg delta vDelta decay) := by
  refine ⟨hEz.calm.learnFirstLoop hd hv decay, ?_⟩
  have stepZero : ∀ (n : Nat) (cur : NumericState cfg dim) (work : Array (FeatIdx dim))
      (pos : Nat), work.size - pos = n → ExactZeroCalm cur →
      ∀ idx, ((NumericState.learnFirstLoopGo cfg delta vDelta decay cur work pos).weights.get
        idx).value = .zero := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro cur work pos hn hCur idx
      rw [NumericState.learnFirstLoopGo_def]
      split
      · rename_i hIn
        dsimp only
        let elem := cur.firstLoopElement work[pos] delta vDelta decay
        have hElemW : ∀ j, (elem.1.weights.get j).value = .zero := by
          intro j
          by_cases hj : work[pos] = j
          · subst j
            have hWUpd : (elem.1.weights.get work[pos]).value =
                (Weight.project cfg.rule ((cur.weights.get work[pos]).value.add
                  ((delta.mul (cur.transient.z.get work[pos]).value).sub
                    ((cur.transient.zDelta.get work[pos]).value.mul vDelta)))).value := by
              dsimp only [elem, NumericState.firstLoopElement]
              rw [get_set_vec]
              simp
            rw [hWUpd, hCur.exactWeights work[pos]]
            exact zero_add_inert_project cfg.rule
              ((Inert32.mulLeft hd _).sub (Inert32.mulRight _ hv))
          · exact (first_element_frame cur work[pos] j hj delta vDelta decay).1 ▸
              hCur.exactWeights j
        have hElemC : Calm elem.1 := hCur.calm.firstLoopElement work[pos] hd hv decay
        have hEz1 : ExactZeroCalm elem.1 := ⟨hElemC, hElemW⟩
        split
        · have hSz : (SwiftTd.swapRemove work pos hIn).size - pos < n := by
            simp only [SwiftTd.swapRemove, Array.size_pop, Array.size_set]
            omega
          exact ih _ hSz (elem.1.clearFeatureRegisters work[pos])
            (SwiftTd.swapRemove work pos hIn) pos rfl
            ⟨hElemC.clearFeatureRegisters work[pos], fun j => hElemW j⟩ idx
        · exact ih _ (by omega : work.size - (pos + 1) < n)
            elem.1 work (pos + 1) rfl hEz1 idx
      · exact hCur.exactWeights idx
  intro idx
  rw [NumericState.learnFirstLoop_def]
  exact stepZero st.transient.eligible.size
    { st with transient := { st.transient with eligible := #[] } }
    st.transient.eligible 0 (Nat.sub_zero _)
    ⟨⟨hEz.calm.weights, hEz.calm.deltaWeight, hEz.calm.vOld, hEz.calm.vDelta⟩,
      hEz.exactWeights⟩ idx

theorem exactZeroCalm_step {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (hEz : ExactZeroCalm st)
    (features : SwiftTd.ActiveSet dim) {reward : Binary32} (hr : Inert32 reward) :
    ExactZeroCalm (st.step cfg features reward).1 := by
  refine ⟨hEz.calm.step features hr, ?_⟩
  intro idx
  rw [NumericState.step_def]
  dsimp only
  have hv := hEz.calm.predict features
  have hd : Inert32 ((reward.add (cfg.rule.gamma.mul (st.linearPrediction features))).sub
      st.transient.vOld) := (hr.add (Inert32.mulRight _ hv)).sub hEz.calm.vOld
  rw [second_loop_weights]
  exact (exactZeroCalm_firstLoop st hEz _ _ _ hd hEz.calm.vDelta).exactWeights idx

private theorem strict32_fits (value : UnpackedFloat) (exactValue : ℚ) (limit : Int)
    (normal : ModelNormalized Format.binary32 value) (range : limit ≤ 33)
    (bound : |exactValue| < (2 : ℚ) ^ limit)
    (error : |unpackedValue value - exactValue| ≤ (2 : ℚ) ^ (max (limit - 24) (-149)) / 2) :
    ModelFits Format.binary32 value := by
  have radiusBound : (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 ≤ 256 := by
    have power := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2)
      (show max (limit - 24) (-149) ≤ 9 by omega)
    norm_num at power
    linarith only [power]
  have exactBound : |exactValue| ≤ 8589934592 := by
    have power := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) range
    norm_num at power
    exact le_trans (le_of_lt bound) power
  apply model_fits_of_value_bound Format.binary32 value
    (model_normalized_finite _ _ normal) 34 (by decide)
  have triangle := abs_add_le (unpackedValue value - exactValue) exactValue
  rw [sub_add_cancel] at triangle
  norm_num
  linarith only [triangle, error, radiusBound, exactBound]

private theorem model_mul_dyadic_local_strict (spec : Format) (left right : UnpackedFloat)
    (leftNormal : ModelNormalized spec left) (rightNormal : ModelNormalized spec right)
    (limit : Int) (bound : |unpackedValue left * unpackedValue right| < (2 : ℚ) ^ limit) :
    ModelNormalized spec (UnpackedFloat.mul spec left right) ∧
      |unpackedValue (UnpackedFloat.mul spec left right) -
        unpackedValue left * unpackedValue right| ≤
        (2 : ℚ) ^ (max (limit - spec.mantissaBits) spec.minExponent) / 2 := by
  have epsilon :
      (0 : ℚ) ≤ (2 : ℚ) ^ (max (limit - spec.mantissaBits) spec.minExponent) / 2 :=
    div_nonneg (le_of_lt (zpow_pos (by norm_num : (0 : ℚ) < 2) _)) (by norm_num)
  cases left with
  | notANumber => contradiction
  | infinity sign => contradiction
  | zero sign =>
    cases right <;> first | contradiction |
      simpa only [UnpackedFloat.mul, ModelNormalized, unpackedValue, zero_mul,
        sub_self, abs_zero, true_and] using epsilon
  | finite leftSign lm le lp =>
    cases right with
    | notANumber => contradiction
    | infinity sign => contradiction
    | zero rightSign =>
      simpa only [UnpackedFloat.mul, ModelNormalized, unpackedValue, mul_zero,
        sub_self, abs_zero, true_and] using epsilon
    | finite rightSign rm re rp =>
      have ready := model_product_exponent_ready spec lm rm le re leftSign rightSign lp rp
        leftNormal rightNormal
      simp only [UnpackedFloat.mul]
      rw [← model_round_without_padding spec _ _ _ ready]
      have heq : signCoefficient (leftSign * rightSign) * (lm * rm : Nat) * (2 : ℚ) ^ (le + re) =
          unpackedValue (.finite leftSign lm le lp) *
            unpackedValue (.finite rightSign rm re rp) := by
        rw [model_sign_product_value, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        simp only [unpackedValue, Nat.cast_mul]
        ring
      exact ⟨model_round_normalized _ _ _ _, by
        simpa only [heq] using model_round_uniform_error_strict spec (leftSign * rightSign)
          (lm * rm) (le + re) limit (by simpa only [heq] using bound)⟩

theorem binary32_mul_strict_error (left right : Binary32) (hl : left.Finite) (hr : right.Finite)
    (limit : Int) (range : limit ≤ 33)
    (bound : |numerical32 left * numerical32 right| < (2 : ℚ) ^ limit) :
    (left.mul right).Finite ∧
      |numerical32 (left.mul right) - numerical32 left * numerical32 right| ≤
        (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 := by
  have ln := (model_unpack_format Format.binary32 (by decide) left.bits.toBitVec
    ((model_decoded32_finite left).mpr hl)).1
  have rn := (model_unpack_format Format.binary32 (by decide) right.bits.toBitVec
    ((model_decoded32_finite right).mpr hr)).1
  have operation := model_mul_dyadic_local_strict Format.binary32 (decoded32 left)
    (decoded32 right) ln rn limit (by simpa only [numerical32] using bound)
  have hFmt : max (limit - (Format.binary32.mantissaBits : Int)) Format.binary32.minExponent =
      max (limit - 24) (-149) := by
    simp only [Format.mantissaBits, Format.minExponent]
    norm_num
  have hErr : |unpackedValue (UnpackedFloat.mul Format.binary32
      (decoded32 left) (decoded32 right)) - numerical32 left * numerical32 right| ≤
      (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 := by
    simpa only [numerical32, hFmt] using operation.2
  have decoded := mul32_decoded left right hl hr operation.1
    (strict32_fits _ _ limit operation.1 range bound hErr)
  refine ⟨?_, ?_⟩
  · apply (model_decoded32_finite _).mp
    rw [decoded]
    exact model_normalized_finite _ _ operation.1
  · simpa only [numerical32, decoded] using hErr

theorem binary32_sub_strict_error (left right : Binary32) (hl : left.Finite) (hr : right.Finite)
    (limit : Int) (range : limit ≤ 33)
    (bound : |numerical32 left - numerical32 right| < (2 : ℚ) ^ limit) :
    (left.sub right).Finite ∧
      |numerical32 (left.sub right) - (numerical32 left - numerical32 right)| ≤
        (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 :=
  binary32_sub_finite_strict_error left right hl hr limit range bound

private def AccMatches (em : UnpackedFloat.ExtendedMantissa) (num den : Nat) : Prop :=
  em.mantissa = num / den ∧
  em.roundBit = decide (den ≤ 2 * (num % den)) ∧
  em.stickyBit = decide (0 < num % den ∧ 2 * (num % den) ≠ den)

private theorem accMatches_init (num den : Nat) (hDen : 0 < den) :
    AccMatches (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy (num / den)
      (UnpackedFloat.accuracyOfFraction (num % den) den)) num den := by
  unfold AccMatches UnpackedFloat.accuracyOfFraction
  by_cases hr : num % den = 0
  · simp only [hr, ite_true, UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy,
      Nat.mul_zero, Nat.lt_irrefl, false_and, decide_false, and_true, true_and]
    exact (decide_eq_false (by omega)).symm
  · simp only [hr, ite_false]
    by_cases hlt : 2 * (num % den) < den
    · have hc : compare (2 * (num % den)) den = .lt := Nat.compare_eq_lt.mpr hlt
      rw [hc]
      simp only [UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy, true_and]
      exact ⟨(decide_eq_false (by omega)).symm, (decide_eq_true (by omega)).symm⟩
    · by_cases heq : 2 * (num % den) = den
      · have hc : compare (2 * (num % den)) den = .eq := Nat.compare_eq_eq.mpr heq
        rw [hc]
        simp only [UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy, true_and]
        exact ⟨(decide_eq_true (by omega)).symm, (decide_eq_false (by omega)).symm⟩
      · have hgt : den < 2 * (num % den) := by omega
        have hc : compare (2 * (num % den)) den = .gt := Nat.compare_eq_gt.mpr hgt
        rw [hc]
        simp only [UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy, true_and]
        exact ⟨(decide_eq_true (by omega)).symm, (decide_eq_true (by omega)).symm⟩

private theorem accMatches_shiftRightOne {em : UnpackedFloat.ExtendedMantissa} {num den : Nat}
    (hDen : 0 < den) (h : AccMatches em num den) :
    AccMatches em.shiftRightOne num (den * 2) := by
  have hMod : num % (den * 2) = num % den + den * (num / den % 2) := Nat.mod_mul
  have hrLt : num % den < den := Nat.mod_lt num hDen
  refine ⟨?_, ?_, ?_⟩
  · change em.mantissa / 2 = num / (den * 2)
    rw [h.1, Nat.div_div_eq_div_mul]
  · change (em.mantissa % 2 != 0) = decide (den * 2 ≤ 2 * (num % (den * 2)))
    rw [h.1, hMod]
    rcases Nat.mod_two_eq_zero_or_one (num / den) with hb | hb
    · rw [hb, Nat.mul_zero, Nat.add_zero]
      exact (decide_eq_false (by omega)).symm
    · rw [hb, Nat.mul_one]
      exact (decide_eq_true (by omega)).symm
  · change (em.roundBit || em.stickyBit) =
      decide (0 < num % (den * 2) ∧ 2 * (num % (den * 2)) ≠ den * 2)
    rw [h.2.1, h.2.2, hMod]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases Nat.mod_two_eq_zero_or_one (num / den) with hb | hb <;>
      simp only [hb, Nat.mul_zero, Nat.mul_one, Nat.add_zero] <;> omega

private theorem accMatches_shift (em : UnpackedFloat.ExtendedMantissa) (num den shift : Nat)
    (hDen : 0 < den) (h : AccMatches em num den) :
    AccMatches (em >>> shift) num (den * 2 ^ shift) := by
  induction shift with
  | zero =>
    rw [Nat.pow_zero, Nat.mul_one]
    exact h
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact accMatches_shiftRightOne (Nat.mul_pos hDen (Nat.two_pow_pos k)) ih

private theorem accMatches_rounded_dist {em : UnpackedFloat.ExtendedMantissa} {num den : Nat}
    (hDen : 0 < den) (h : AccMatches em num den) :
    |(em.roundedMantissa : ℚ) - (num : ℚ) / den| ≤ 1 / 2 := by
  have hDenQ : (0 : ℚ) < den := by exact_mod_cast hDen
  have hDecomp : (num : ℚ) / den = (num / den : Nat) + (num % den : Nat) / (den : ℚ) := by
    have hEq := Nat.div_add_mod' num den
    have hCast : (num : ℚ) = (num / den : Nat) * (den : ℚ) + (num % den : Nat) := by
      exact_mod_cast hEq.symm
    rw [hCast, add_div, mul_div_cancel_right₀ _ (ne_of_gt hDenQ)]
  have hrLt : num % den < den := Nat.mod_lt num hDen
  rw [hDecomp]
  rcases em with ⟨m, r, s⟩
  rcases h with ⟨hm, hr, hs⟩
  dsimp only at hm hr hs
  subst hm
  cases r <;> cases s
  · have hZero : num % den = 0 := by
      have h1 := of_decide_eq_false hr.symm
      have h2 := of_decide_eq_false hs.symm
      omega
    simp only [UnpackedFloat.ExtendedMantissa.roundedMantissa,
      UnpackedFloat.ExtendedMantissa.accuracy, UnpackedFloat.Accuracy.roundToNearestEven,
      hZero, Nat.cast_zero, zero_div, add_zero, sub_self, abs_zero]
    norm_num
  · have hLt : 2 * (num % den) < den := by
      have h1 := of_decide_eq_false hr.symm
      omega
    have hFrac : ((num % den : Nat) : ℚ) / den ≤ 1 / 2 := by
      rw [div_le_iff₀ hDenQ]
      have hCast : 2 * ((num % den : Nat) : ℚ) ≤ den := by
        exact_mod_cast (by omega : 2 * (num % den) ≤ den)
      linarith
    have hNonneg : (0 : ℚ) ≤ ((num % den : Nat) : ℚ) / den := by positivity
    simp only [UnpackedFloat.ExtendedMantissa.roundedMantissa,
      UnpackedFloat.ExtendedMantissa.accuracy, UnpackedFloat.Accuracy.roundToNearestEven]
    rw [abs_le]
    constructor <;> linarith
  · have hEq : 2 * (num % den) = den := by
      have h1 := of_decide_eq_true hr.symm
      have h2 := of_decide_eq_false hs.symm
      omega
    have hHalf : ((num % den : Nat) : ℚ) / den = 1 / 2 := by
      rw [div_eq_iff (ne_of_gt hDenQ)]
      have hCast : 2 * ((num % den : Nat) : ℚ) = den := by exact_mod_cast hEq
      linarith
    simp only [UnpackedFloat.ExtendedMantissa.roundedMantissa,
      UnpackedFloat.ExtendedMantissa.accuracy, UnpackedFloat.Accuracy.roundToNearestEven, hHalf]
    have hPar := Nat.mod_two_eq_zero_or_one (num / den)
    rcases hPar with hp | hp <;> simp only [hp, Nat.add_zero, Nat.cast_add, Nat.cast_one] <;>
      rw [abs_le] <;> constructor <;> linarith
  · have hGt : den < 2 * (num % den) := by
      have h1 := of_decide_eq_true hr.symm
      have h2 := of_decide_eq_true hs.symm
      omega
    have hFrac : (1 : ℚ) / 2 ≤ ((num % den : Nat) : ℚ) / den := by
      rw [le_div_iff₀ hDenQ]
      have hCast : (den : ℚ) ≤ 2 * (num % den : Nat) := by
        exact_mod_cast (by omega : den ≤ 2 * (num % den))
      linarith
    have hLe1 : ((num % den : Nat) : ℚ) / den ≤ 1 := by
      rw [div_le_one hDenQ]
      exact_mod_cast le_of_lt hrLt
    simp only [UnpackedFloat.ExtendedMantissa.roundedMantissa,
      UnpackedFloat.ExtendedMantissa.accuracy, UnpackedFloat.Accuracy.roundToNearestEven,
      Nat.cast_add, Nat.cast_one]
    rw [abs_le]
    constructor <;> linarith

private theorem model_divCore_strict_error (spec : Format) (sign : UnpackedFloat.Sign)
    (left right : Nat) (leftExponent rightExponent limit : Int)
    (leftPositive : 0 < left) (rightPositive : 0 < right)
    (bound :
      ((left : ℚ) / right) * (2 : ℚ) ^ (leftExponent - rightExponent) < (2 : ℚ) ^ limit) :
    let core := UnpackedFloat.divCore spec left leftExponent right rightExponent
    let result := UnpackedFloat.roundWithAccuracy spec sign core.1 core.2.1 core.2.2
    ModelNormalized spec result ∧
      |unpackedValue result - signCoefficient sign * ((left : ℚ) / right) *
        (2 : ℚ) ^ (leftExponent - rightExponent)| ≤
        (2 : ℚ) ^ (max (limit - spec.mantissaBits) spec.minExponent) / 2 := by
  dsimp only
  let core := UnpackedFloat.divCore spec left leftExponent right rightExponent
  let ratio := ((left : ℚ) / right) * (2 : ℚ) ^ (leftExponent - rightExponent)
  let shift := (spec.targetExponent (totalExponent core.1 core.2.1) - core.2.1).toNat
  let radiusExponent := max (limit - spec.mantissaBits) spec.minExponent
  have bracket := model_divCore_bracket spec left right leftExponent rightExponent rightPositive
  have ready := model_divCore_ready spec left right leftExponent rightExponent
    leftPositive rightPositive
  change (if core.1 = 0 then core.2.1 ≤ spec.minExponent
    else core.2.1 ≤ spec.targetExponent (totalExponent core.1 core.2.1)) at ready
  have normal : ModelNormalized spec
      (UnpackedFloat.roundWithAccuracy spec sign core.1 core.2.1 core.2.2) := by
    by_cases zero : core.1 = 0
    · simp only [zero, ↓reduceIte] at ready
      rw [zero]
      exact model_round_accuracy_zero_normalized spec sign core.2.1 core.2.2 ready
    · simp only [zero, ↓reduceIte] at ready
      exact model_round_accuracy_normalized spec sign core.1 core.2.1 core.2.2 (by omega) ready
  have hExpLe : core.2.1 ≤ spec.targetExponent (totalExponent core.1 core.2.1) := by
    by_cases zero : core.1 = 0
    · simp only [zero, ↓reduceIte] at ready
      dsimp only [Format.targetExponent]
      omega
    · simp only [zero, ↓reduceIte] at ready
      exact ready
  have targetBound : spec.targetExponent (totalExponent core.1 core.2.1) ≤ radiusExponent := by
    by_cases zero : core.1 = 0
    · simp only [zero, ↓reduceIte] at ready
      have precision : 0 < spec.mantissaBits := by simp [Format.mantissaBits]
      simp only [zero, totalExponent, Nat.log2_zero, Nat.cast_zero, zero_add,
        Format.targetExponent]
      dsimp only [radiusExponent]
      omega
    · have lo := (model_positive_dyadic_window core.1 core.2.1 (by omega)).1
      have h := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp
        (lt_of_le_of_lt (le_trans lo bracket.2.2.1) bound)
      dsimp only [Format.targetExponent, radiusExponent]
      omega
  have outputBound : core.2.1 + shift ≤ radiusExponent := by
    dsimp only [shift]
    omega
  refine ⟨normal, ?_⟩
  let shiftAmt := (leftExponent - rightExponent - core.2.1).toNat
  let m := left * 2 ^ shiftAmt
  have hCore1 : core.1 = m / right := by
    dsimp only [core, m, shiftAmt, UnpackedFloat.divCore]
    rw [Nat.shiftLeft_eq]
  have hCoreAcc : core.2.2 = UnpackedFloat.accuracyOfFraction (m % right) right := by
    dsimp only [core, m, shiftAmt, UnpackedFloat.divCore]
    rw [Nat.shiftLeft_eq]
  let first := UnpackedFloat.shiftToTargetExponent spec core.1 core.2.1 core.2.2
  have hMatch : AccMatches first.1 m (right * 2 ^ shift) := by
    change AccMatches (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy core.1 core.2.2 >>>
      shift) m (right * 2 ^ shift)
    rw [hCore1, hCoreAcc]
    exact accMatches_shift _ m right shift rightPositive (accMatches_init m right rightPositive)
  have hDist := accMatches_rounded_dist
    (Nat.mul_pos rightPositive (Nat.two_pow_pos shift)) hMatch
  have hRatio :
      ((m : ℚ) / (right * 2 ^ shift : Nat)) * (2 : ℚ) ^ (core.2.1 + shift) = ratio := by
    have hShifted : (shiftAmt : Int) + core.2.1 = leftExponent - rightExponent := by
      have hb1 := bracket.1
      dsimp only [shiftAmt, core] at *
      omega
    have hPow1 : (2 : ℚ) ^ shiftAmt * (2 : ℚ) ^ core.2.1 =
        (2 : ℚ) ^ (leftExponent - rightExponent) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), hShifted]
    have hPow2 : (2 : ℚ) ^ (core.2.1 + shift) = (2 : ℚ) ^ core.2.1 * (2 : ℚ) ^ shift := by
      rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
    have hTwoNe : (2 : ℚ) ^ shift ≠ 0 := ne_of_gt (pow_pos (by norm_num) _)
    calc
      ((m : ℚ) / (right * 2 ^ shift : Nat)) * (2 : ℚ) ^ (core.2.1 + shift)
        = (((left : ℚ) * (2 : ℚ) ^ shiftAmt / (right : ℚ)) / (2 : ℚ) ^ shift) *
            (2 : ℚ) ^ shift * (2 : ℚ) ^ core.2.1 := by
          dsimp only [m]
          push_cast
          rw [hPow2, div_mul_eq_div_div]
          ring
      _ = ((left : ℚ) * (2 : ℚ) ^ shiftAmt / (right : ℚ)) * (2 : ℚ) ^ core.2.1 := by
          rw [div_mul_cancel₀ _ hTwoNe]
      _ = ((left : ℚ) / (right : ℚ)) * ((2 : ℚ) ^ shiftAmt * (2 : ℚ) ^ core.2.1) := by ring
      _ = ratio := by rw [hPow1]
  rw [model_round_accuracy_value]
  change |signCoefficient sign * (first.1.roundedMantissa : ℚ) * (2 : ℚ) ^ (core.2.1 + shift) -
      signCoefficient sign * ((left : ℚ) / right) *
      (2 : ℚ) ^ (leftExponent - rightExponent)| ≤
      (2 : ℚ) ^ radiusExponent / 2
  have hId : signCoefficient sign * ((left : ℚ) / right) *
      (2 : ℚ) ^ (leftExponent - rightExponent) =
      signCoefficient sign * ((m : ℚ) / (right * 2 ^ shift : Nat)) *
      (2 : ℚ) ^ (core.2.1 + shift) := by
    dsimp only [ratio] at hRatio
    rw [mul_assoc, ← hRatio]
    ring
  rw [hId]
  have hFactor :
      signCoefficient sign * (first.1.roundedMantissa : ℚ) * (2 : ℚ) ^ (core.2.1 + shift) -
      signCoefficient sign * ((m : ℚ) / (right * 2 ^ shift : Nat)) *
        (2 : ℚ) ^ (core.2.1 + shift) =
      signCoefficient sign *
        ((first.1.roundedMantissa : ℚ) - (m : ℚ) / (right * 2 ^ shift : Nat)) *
        (2 : ℚ) ^ (core.2.1 + shift) := by ring
  rw [hFactor, abs_mul, abs_mul]
  have hSign : |signCoefficient sign| = 1 := by
    cases sign <;> norm_num [signCoefficient]
  have hPos : (0 : ℚ) < (2 : ℚ) ^ (core.2.1 + shift) := zpow_pos (by norm_num) _
  rw [hSign, one_mul, abs_of_pos hPos]
  calc
    _ ≤ (1 / 2) * (2 : ℚ) ^ (core.2.1 + shift) :=
      mul_le_mul_of_nonneg_right hDist hPos.le
    _ = (2 : ℚ) ^ (core.2.1 + shift) / 2 := by ring
    _ ≤ (2 : ℚ) ^ radiusExponent / 2 :=
      div_le_div_of_nonneg_right
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) outputBound) (by norm_num)

private theorem model_div_dyadic_local_strict (spec : Format) (left right : UnpackedFloat)
    (leftNormal : ModelNormalized spec left) (rightNormal : ModelNormalized spec right)
    (nonzero : unpackedValue right ≠ 0) (limit : Int)
    (bound : |unpackedValue left / unpackedValue right| < (2 : ℚ) ^ limit) :
    ModelNormalized spec (UnpackedFloat.div spec left right) ∧
      |unpackedValue (UnpackedFloat.div spec left right) -
        unpackedValue left / unpackedValue right| ≤
        (2 : ℚ) ^ (max (limit - spec.mantissaBits) spec.minExponent) / 2 := by
  have epsilon :
      (0 : ℚ) ≤ (2 : ℚ) ^ (max (limit - spec.mantissaBits) spec.minExponent) / 2 :=
    div_nonneg (le_of_lt (zpow_pos (by norm_num : (0 : ℚ) < 2) _)) (by norm_num)
  cases right with
  | notANumber => contradiction
  | infinity sign => contradiction
  | zero sign => exact False.elim (nonzero rfl)
  | finite rightSign rm re rp =>
    cases left with
    | notANumber => contradiction
    | infinity sign => contradiction
    | zero sign =>
      change True ∧ |(0 : ℚ) - 0 / (signCoefficient rightSign * rm * (2 : ℚ) ^ re)| ≤ _
      exact ⟨True.intro, by simpa only [zero_div, sub_self, abs_zero] using epsilon⟩
    | finite leftSign lm le lp =>
      have equality : unpackedValue (.finite leftSign lm le lp) /
          unpackedValue (.finite rightSign rm re rp) =
          signCoefficient (leftSign / rightSign) * ((lm : ℚ) / rm) * (2 : ℚ) ^ (le - re) :=
        model_signed_ratio leftSign rightSign lm rm le re
      have magnitude : |signCoefficient (leftSign / rightSign) * ((lm : ℚ) / rm) *
          (2 : ℚ) ^ (le - re)| = ((lm : ℚ) / rm) * (2 : ℚ) ^ (le - re) := by
        have positive := model_ratio_positive lm rm le re lp rp
        cases (leftSign / rightSign) <;>
          simp only [signCoefficient, one_mul, neg_mul, abs_neg]
        all_goals exact abs_of_pos positive
      have ratioBound : ((lm : ℚ) / rm) * (2 : ℚ) ^ (le - re) < (2 : ℚ) ^ limit := by
        simpa only [equality, magnitude] using bound
      have proof := model_divCore_strict_error spec (leftSign / rightSign) lm rm le re limit
        lp rp ratioBound
      simpa only [UnpackedFloat.div, equality] using proof

theorem binary32_div_strict_error (left right : Binary32) (hl : left.Finite) (hr : right.Finite)
    (nz : numerical32 right ≠ 0) (limit : Int) (range : limit ≤ 33)
    (bound : |numerical32 left / numerical32 right| < (2 : ℚ) ^ limit) :
    (left.div right).Finite ∧
      |numerical32 (left.div right) - numerical32 left / numerical32 right| ≤
        (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 := by
  have ln := (model_unpack_format Format.binary32 (by decide) left.bits.toBitVec
    ((model_decoded32_finite left).mpr hl)).1
  have rn := (model_unpack_format Format.binary32 (by decide) right.bits.toBitVec
    ((model_decoded32_finite right).mpr hr)).1
  have operation := model_div_dyadic_local_strict Format.binary32 (decoded32 left)
    (decoded32 right) ln rn nz limit (by simpa only [numerical32] using bound)
  have hFmt : max (limit - (Format.binary32.mantissaBits : Int)) Format.binary32.minExponent =
      max (limit - 24) (-149) := by
    simp only [Format.mantissaBits, Format.minExponent]
    norm_num
  have hErr : |unpackedValue (UnpackedFloat.div Format.binary32
      (decoded32 left) (decoded32 right)) - numerical32 left / numerical32 right| ≤
      (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 := by
    simpa only [numerical32, hFmt] using operation.2
  have decoded := div32_decoded left right hl hr operation.1
    (strict32_fits _ _ limit operation.1 range bound hErr)
  refine ⟨?_, ?_⟩
  · apply (model_decoded32_finite _).mp
    rw [decoded]
    exact model_normalized_finite _ _ operation.1
  · simpa only [numerical32, decoded] using hErr

private theorem sumFrom_error_aux (acc : Binary32) (hAcc : acc.Finite)
    (exactAcc M : ℚ) (used : Nat) (limit : Int) (hLim : limit ≤ 33) (xs : List Binary32)
    (hXs : ∀ x ∈ xs, x.Finite)
    (hErr : |numerical32 acc - exactAcc| ≤
      (used : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2))
    (hPref : ∀ p q, xs = p ++ q → p ≠ [] → |exactAcc + (p.map numerical32).sum| ≤ M)
    (hCap : M + ((used + xs.length : Nat) : ℚ) *
      ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) < (2 : ℚ) ^ limit) :
    (Binary32.sumFrom acc xs).Finite ∧
      |numerical32 (Binary32.sumFrom acc xs) - (exactAcc + (xs.map numerical32).sum)| ≤
        ((used + xs.length : Nat) : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) := by
  let eps := (2 : ℚ) ^ (max (limit - 24) (-149)) / 2
  have hEpsNonneg : 0 ≤ eps := by positivity
  induction xs generalizing acc exactAcc used with
  | nil =>
    simpa [Binary32.sumFrom_def] using And.intro hAcc hErr
  | cons x rest ih =>
    have hX : x.Finite := hXs x List.mem_cons_self
    have hRest : ∀ y ∈ rest, y.Finite := fun y hy => hXs y (List.mem_cons_of_mem x hy)
    have hP1 := hPref [x] rest rfl (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hP1
    have hTriSum : |numerical32 acc + numerical32 x| < (2 : ℚ) ^ limit := by
      have h1 : numerical32 acc + numerical32 x =
          (numerical32 acc - exactAcc) + (exactAcc + numerical32 x) := by ring
      have h2 : |numerical32 acc + numerical32 x| ≤
          |numerical32 acc - exactAcc| + |exactAcc + numerical32 x| := by
        rw [h1]; exact abs_add_le _ _
      have hUsedLe : (used : ℚ) ≤ (used + (rest.length + 1) : Nat) := by
        exact_mod_cast (by omega : used ≤ used + (rest.length + 1))
      have hMul : (used : ℚ) * eps ≤ ((used + (rest.length + 1) : Nat) : ℚ) * eps :=
        mul_le_mul_of_nonneg_right hUsedLe hEpsNonneg
      dsimp only [eps] at hMul
      simp only [List.length_cons] at hCap
      linarith
    have hStep := binary32_add_finite_strict_error acc x hAcc hX limit hLim hTriSum
    have hErr' : |numerical32 (acc.add x) - (exactAcc + numerical32 x)| ≤
        ((used + 1 : Nat) : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) := by
      have h1 : numerical32 (acc.add x) - (exactAcc + numerical32 x) =
          (numerical32 (acc.add x) - (numerical32 acc + numerical32 x)) +
          (numerical32 acc - exactAcc) := by ring
      have h2 : |numerical32 (acc.add x) - (exactAcc + numerical32 x)| ≤
          |numerical32 (acc.add x) - (numerical32 acc + numerical32 x)| +
          |numerical32 acc - exactAcc| := by
        rw [h1]; exact abs_add_le _ _
      have hEq : ((used + 1 : Nat) : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) =
          (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 +
          (used : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) := by
        push_cast; ring
      linarith
    have hPref' : ∀ p q, rest = p ++ q → p ≠ [] →
        |(exactAcc + numerical32 x) + (p.map numerical32).sum| ≤ M := by
      intro p q hpq hpne
      have hp' := hPref (x :: p) q (by rw [hpq]; rfl) (by simp)
      simpa only [List.map_cons, List.sum_cons, add_assoc] using hp'
    have hCap' : M + ((used + 1 + rest.length : Nat) : ℚ) * eps < (2 : ℚ) ^ limit := by
      have hEqU : used + 1 + rest.length = used + (x :: rest).length := by
        simp [List.length_cons]; omega
      rw [hEqU]
      exact hCap
    have hIh := ih (acc.add x) hStep.1 (exactAcc + numerical32 x)
      (used + 1) hRest hErr' hPref' hCap'
    have hSumEq : Binary32.sumFrom acc (x :: rest) = Binary32.sumFrom (acc.add x) rest := by
      simp [Binary32.sumFrom_def]
    have hAddEq : exactAcc + ((x :: rest).map numerical32).sum =
        (exactAcc + numerical32 x) + (rest.map numerical32).sum := by
      simp [List.map_cons, List.sum_cons, add_assoc]
    have hLenEq : used + 1 + rest.length = used + (x :: rest).length := by
      simp [List.length_cons]; omega
    rw [hSumEq, hAddEq]
    rwa [hLenEq] at hIh

theorem sumFrom_error_bound (xs : List Binary32) (hXs : ∀ x ∈ xs, x.Finite)
    (M : ℚ) (limit : Int) (hLim : limit ≤ 33)
    (hPref : ∀ p q, xs = p ++ q → p ≠ [] → |(p.map numerical32).sum| ≤ M)
    (hCap : M + (xs.length : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) <
      (2 : ℚ) ^ limit) :
    (Binary32.sumFrom .zero xs).Finite ∧
      |numerical32 (Binary32.sumFrom .zero xs) - (xs.map numerical32).sum| ≤
        (xs.length : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) := by
  have hZeroF : (Binary32.zero).Finite := by decide
  have hZeroE : numerical32 Binary32.zero = 0 := zero_value
  have hErr0 : |numerical32 Binary32.zero - 0| ≤
      ((0 : Nat) : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) := by
    simp [hZeroE]
  have hPref0 : ∀ p q, xs = p ++ q → p ≠ [] → |0 + (p.map numerical32).sum| ≤ M := by
    intro p q hpq hne; rw [zero_add]; exact hPref p q hpq hne
  have hRes := sumFrom_error_aux Binary32.zero hZeroF 0 M 0 limit hLim xs hXs hErr0 hPref0
    (by simpa only [Nat.zero_add] using hCap)
  simpa only [zero_add, Nat.zero_add] using hRes

private theorem nonneg_prefix_bound (xs : List Binary32)
    (hXs : ∀ x ∈ xs, 0 ≤ numerical32 x) (M : ℚ) (hSum : (xs.map numerical32).sum ≤ M) :
    ∀ p q, xs = p ++ q → p ≠ [] → |(p.map numerical32).sum| ≤ M := by
  intro p q hpq _
  have hpN : 0 ≤ (p.map numerical32).sum := List.sum_nonneg (fun r hr => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    exact hXs y (hpq ▸ List.mem_append_left _ hy))
  have hqN : 0 ≤ (q.map numerical32).sum := List.sum_nonneg (fun r hr => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    exact hXs y (hpq ▸ List.mem_append_right _ hy))
  have hSplit : (xs.map numerical32).sum =
      (p.map numerical32).sum + (q.map numerical32).sum := by
    rw [hpq, List.map_append, List.sum_append]
  rw [abs_of_nonneg hpN]
  linarith

private theorem sumFrom_nonneg_sign (xs : List Binary32)
    (hXs : ∀ x ∈ xs, x.Finite ∧ 0 ≤ numerical32 x)
    (M : ℚ) (limit : Int) (hLim : limit ≤ 33) (hSum : (xs.map numerical32).sum ≤ M)
    (hCap : M + (xs.length : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) <
      (2 : ℚ) ^ limit) :
    0 ≤ numerical32 (Binary32.sumFrom .zero xs) := by
  induction xs using List.reverseRecOn with
  | nil =>
    rw [Binary32.sumFrom_def, List.foldl_nil, zero_value]
  | append_singleton init x ih =>
    have hX := hXs x (List.mem_append_right _ List.mem_cons_self)
    have hInitXs : ∀ y ∈ init, y.Finite ∧ 0 ≤ numerical32 y :=
      fun y hy => hXs y (List.mem_append_left _ hy)
    have hSumEq : ((init ++ [x]).map numerical32).sum =
        (init.map numerical32).sum + numerical32 x := by
      simp [List.map_append, List.sum_append]
    have hInitSum : (init.map numerical32).sum ≤ M := by linarith [hX.2]
    have hEpsN : (0 : ℚ) ≤ (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 := by positivity
    have hLenLt : (init.length : ℚ) ≤ ((init ++ [x]).length : ℚ) := by
      simp only [List.length_append, List.length_singleton]
      exact_mod_cast (by omega : init.length ≤ init.length + 1)
    have hInitCap : M + (init.length : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) <
        (2 : ℚ) ^ limit := by
      have hMul := mul_le_mul_of_nonneg_right hLenLt hEpsN
      linarith
    have hInitNonneg := ih hInitXs hInitSum hInitCap
    have hInitErr := sumFrom_error_bound init (fun y hy => (hInitXs y hy).1)
      M limit hLim (nonneg_prefix_bound init (fun y hy => (hInitXs y hy).2) M hInitSum) hInitCap
    have hPowCap : (2 : ℚ) ^ limit ≤ 8589934592 := by
      have hP := zpow_le_zpow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hLim
      norm_num at hP
      exact hP
    have hBd : |numerical32 (Binary32.sumFrom .zero init) + numerical32 x| ≤ 8589934592 := by
      rw [abs_of_nonneg (add_nonneg hInitNonneg hX.2)]
      have hUp := (abs_le.mp hInitErr.2).2
      have hMul := mul_le_mul_of_nonneg_right hLenLt hEpsN
      linarith
    have hFold : Binary32.sumFrom .zero (init ++ [x]) =
        (Binary32.sumFrom .zero init).add x := by
      simp [Binary32.sumFrom_def, List.foldl_append]
    rw [hFold]
    exact rounded_nonneg (binary32_rounded_add _ x hInitErr.1 hX.1 hBd).2
      (add_nonneg hInitNonneg hX.2)

theorem sumFrom_nonneg_bound (xs : List Binary32)
    (hXs : ∀ x ∈ xs, x.Finite ∧ 0 ≤ numerical32 x)
    (M : ℚ) (limit : Int) (hLim : limit ≤ 33) (hSum : (xs.map numerical32).sum ≤ M)
    (hCap : M + (xs.length : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) <
      (2 : ℚ) ^ limit) :
    (Binary32.sumFrom .zero xs).Finite ∧ 0 ≤ numerical32 (Binary32.sumFrom .zero xs) ∧
      |numerical32 (Binary32.sumFrom .zero xs) - (xs.map numerical32).sum| ≤
        (xs.length : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) := by
  have hErr := sumFrom_error_bound xs (fun x hx => (hXs x hx).1) M limit hLim
    (nonneg_prefix_bound xs (fun x hx => (hXs x hx).2) M hSum) hCap
  exact ⟨hErr.1, sumFrom_nonneg_sign xs hXs M limit hLim hSum hCap, hErr.2⟩

private theorem registers_fields_eq {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} {idx : FeatIdx dim}
    (hEq : registers s1 idx = registers s2 idx) :
    (s1.transient.z.get idx).value = (s2.transient.z.get idx).value ∧
    (s1.transient.zDelta.get idx).value = (s2.transient.zDelta.get idx).value ∧
    (s1.transient.zBar.get idx).value = (s2.transient.zBar.get idx).value ∧
    (s1.transient.lastAlpha.get idx).value = (s2.transient.lastAlpha.get idx).value ∧
    (s1.transient.deltaWeight.get idx).value = (s2.transient.deltaWeight.get idx).value ∧
    (s1.transient.h.get idx).value = (s2.transient.h.get idx).value ∧
    (s1.transient.hOld.get idx).value = (s2.transient.hOld.get idx).value ∧
    (s1.transient.hTemp.get idx).value = (s2.transient.hTemp.get idx).value ∧
    (s1.transient.p.get idx).value = (s2.transient.p.get idx).value := by
  refine ⟨congrArg (·[0]) hEq, congrArg (·[1]) hEq, congrArg (·[2]) hEq,
    congrArg (·[3]) hEq, congrArg (·[4]) hEq, congrArg (·[5]) hEq,
    congrArg (·[6]) hEq, congrArg (·[7]) hEq, congrArg (·[8]) hEq⟩

private theorem ite_bounded_val {r : Interval32} (c : Bool) (a b : Bounded32 r) :
    (if c then a else b).value = if c then a.value else b.value := by
  cases c <;> rfl

private theorem weight_eq_of_val {rule : ValueRule} {a b : Weight rule}
    (h : a.value = b.value) : a = b := by
  cases a with
  | mk ab =>
    cases b with
    | mk bb =>
      cases ab
      cases bb
      cases h
      rfl

private theorem slotOf_eq_iff {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} {idx : FeatIdx dim} :
    slotOf s1 idx = slotOf s2 idx ↔
      s1.weights.get idx = s2.weights.get idx ∧
      (s1.beta.get idx).value = (s2.beta.get idx).value ∧
      registers s1 idx = registers s2 idx := by
  constructor
  · intro h
    exact ⟨weight_eq_of_val (congrArg Slot.weight h),
      congrArg Slot.beta h, congrArg Slot.regs h⟩
  · rintro ⟨hw, hb, hr⟩
    simp only [slotOf, hw, hb, hr]

private theorem firstLoopElement_congr {cfg : Acorn.Config} {dim : Dimension}
    (s1 s2 : NumericState cfg dim) (idx : FeatIdx dim) (delta vDelta decay : Binary32)
    (hRails : s1.rails = s2.rails) (hSlot : slotOf s1 idx = slotOf s2 idx) :
    let r1 := s1.firstLoopElement idx delta vDelta decay
    let r2 := s2.firstLoopElement idx delta vDelta decay
    r1.2 = r2.2 ∧ slotOf r1.1 idx = slotOf r2.1 idx := by
  obtain ⟨hW, hB, hR⟩ := slotOf_eq_iff.mp hSlot
  have hF := registers_fields_eq hR
  have hSt : s1.stepSize idx = s2.stepSize idx := by
    rw [s1.stepSize_eq, s2.stepSize_eq]
    unfold LogStepSize.alpha
    rw [hB]
  have hSet : ∀ {α : Type} (v : Vector α dim.capacity) (x : α),
      (v.set idx.val x idx.isLt).get idx = x := by
    intro α v x
    rw [vector_get, Vector.getElem_set_self]
  refine ⟨?_, slotOf_eq_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · simp only [NumericState.firstLoopElement]
    rw [hF.1, hF.2.2.2.1]
  · simp only [NumericState.firstLoopElement, hSet]
    rw [hW, hF.1, hF.2.1]
  · simp only [NumericState.firstLoopElement, hSet, ite_bounded_val]
    rw [hW, hF.1, hF.2.1, hF.2.2.2.2.2.2.2.2, hB, hSt, hRails]
  · simp only [NumericState.firstLoopElement, registers, hSet, hW, hF.1, hF.2.1, hF.2.2.1,
      hF.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2]

private theorem firstLoop_go_lags {cfg : Acorn.Config} {dim : Dimension}
    (delta vDelta decay : Binary32) (state : NumericState cfg dim)
    (work : Array (FeatIdx dim)) (pos : Nat) :
    let res := NumericState.learnFirstLoopGo cfg delta vDelta decay state work pos
    res.transient.vOld = state.transient.vOld ∧
    res.transient.vDelta = state.transient.vDelta := by
  induction state, work, pos using
      NumericState.learnFirstLoopGoCosted.induct cfg delta vDelta decay with
  | case1 state work pos valid idx0 next equation ih =>
    dsimp only [idx0] at equation ih
    have hN : next = (state.firstLoopElement work[pos] delta vDelta decay).1 :=
      (congrArg Prod.fst equation).symm
    have hVO : (next.clearFeatureRegisters work[pos]).transient.vOld = state.transient.vOld := by
      rw [hN]; rfl
    have hVD : (next.clearFeatureRegisters work[pos]).transient.vDelta =
        state.transient.vDelta := by
      rw [hN]; rfl
    dsimp only
    rw [NumericState.learnFirstLoopGo_def, dite_eq_left valid]
    simp only [equation, ite_true]
    exact ⟨ih.1.trans hVO, ih.2.trans hVD⟩
  | case2 state work pos valid idx0 next prune equation noPrune ih =>
    dsimp only [idx0] at equation ih
    have hN : next = (state.firstLoopElement work[pos] delta vDelta decay).1 :=
      (congrArg Prod.fst equation).symm
    have hVO : next.transient.vOld = state.transient.vOld := by rw [hN]; rfl
    have hVD : next.transient.vDelta = state.transient.vDelta := by rw [hN]; rfl
    dsimp only
    rw [NumericState.learnFirstLoopGo_def, dite_eq_left valid]
    simp only [equation, ite_eq_right noPrune]
    exact ⟨ih.1.trans hVO, ih.2.trans hVD⟩
  | case3 state work pos finished =>
    rw [NumericState.learnFirstLoopGo_def, dite_eq_right finished]
    exact ⟨rfl, rfl⟩

theorem firstLoop_pointwise {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (hUnique : st.transient.eligible.toList.Nodup)
    (delta vDelta decay : Binary32) :
    let next := st.learnFirstLoop cfg delta vDelta decay
    next.rails = st.rails ∧
    next.transient.vOld = st.transient.vOld ∧
    next.transient.vDelta = st.transient.vDelta ∧
    next.transient.eligible.toList.Nodup ∧
    (∀ idx, idx ∈ next.transient.eligible ↔
      idx ∈ st.transient.eligible ∧ (st.firstLoopElement idx delta vDelta decay).2 = false) ∧
    (∀ idx, idx ∉ st.transient.eligible →
      next.weights.get idx = st.weights.get idx ∧
      (next.beta.get idx).value = (st.beta.get idx).value ∧
      registers next idx = registers st idx) ∧
    (∀ idx, idx ∈ st.transient.eligible →
      let elem := st.firstLoopElement idx delta vDelta decay
      next.weights.get idx = elem.1.weights.get idx ∧
      (next.beta.get idx).value = (elem.1.beta.get idx).value ∧
      registers next idx =
        (if elem.2 then Vector.replicate 9 Binary32.zero else registers elem.1 idx)) := by
  let Pre : FeatIdx dim → Slot → Prop :=
    fun idx s => idx ∈ st.transient.eligible ∧ s = slotOf st idx
  let Post : FeatIdx dim → Slot → Prop :=
    fun idx s => idx ∈ st.transient.eligible ∧
      (st.firstLoopElement idx delta vDelta decay).2 = false ∧
      s = slotOf (st.firstLoopElement idx delta vDelta decay).1 idx
  let Out : FeatIdx dim → Slot → Prop :=
    fun idx s => (idx ∉ st.transient.eligible ∧ s = slotOf st idx) ∨
      (idx ∈ st.transient.eligible ∧ (st.firstLoopElement idx delta vDelta decay).2 = true ∧
        s = slotOf ((st.firstLoopElement idx delta vDelta decay).1.clearFeatureRegisters idx) idx)
  have hVisit : ∀ (current : NumericState cfg dim) (idx : FeatIdx dim),
      current.rails = st.rails → Pre idx (slotOf current idx) →
      ((current.firstLoopElement idx delta vDelta decay).2 = true →
        Out idx (slotOf ((current.firstLoopElement idx delta vDelta decay).1.clearFeatureRegisters
          idx) idx)) ∧
      ((current.firstLoopElement idx delta vDelta decay).2 = false →
        Post idx (slotOf (current.firstLoopElement idx delta vDelta decay).1 idx)) := by
    intro current idx hRails ⟨hMem, hSlot⟩
    have hCg := firstLoopElement_congr current st idx delta vDelta decay hRails hSlot
    refine ⟨fun hPr => Or.inr ⟨hMem, hCg.1.symm.trans hPr, ?_⟩,
      fun hKeep => ⟨hMem, hCg.1.symm.trans hKeep, hCg.2⟩⟩
    obtain ⟨hW, hB, _⟩ := slotOf_eq_iff.mp hCg.2
    apply slotOf_eq_iff.mpr
    refine ⟨?_, ?_, ?_⟩
    · rw [(clear_feature_knowledge _ idx idx).1, (clear_feature_knowledge _ idx idx).1]
      exact hW
    · rw [(clear_feature_knowledge _ idx idx).2, (clear_feature_knowledge _ idx idx).2]
      exact hB
    · rw [clear_feature_self, clear_feature_self]
  have hSlots := first_loop_slots Pre Post Out delta vDelta decay st.rails hVisit st rfl hUnique
    (fun idx hMem => ⟨hMem, rfl⟩) (fun idx hNot => Or.inl ⟨hNot, rfl⟩)
  have hLags : (st.learnFirstLoop cfg delta vDelta decay).transient.vOld = st.transient.vOld ∧
      (st.learnFirstLoop cfg delta vDelta decay).transient.vDelta = st.transient.vDelta := by
    rw [NumericState.learnFirstLoop_def]
    exact firstLoop_go_lags delta vDelta decay
      { st with transient := { st.transient with eligible := #[] } } st.transient.eligible 0
  have hMemIff : ∀ idx, idx ∈ (st.learnFirstLoop cfg delta vDelta decay).transient.eligible ↔
      idx ∈ st.transient.eligible ∧
        (st.firstLoopElement idx delta vDelta decay).2 = false := by
    intro idx
    constructor
    · intro hIn
      have hP := hSlots.2.2.1 idx hIn
      exact ⟨hP.1, hP.2.1⟩
    · rintro ⟨hIn, hKeep⟩
      by_contra hOut
      rcases hSlots.2.2.2 idx hOut with ⟨hNot, _⟩ | ⟨_, hPr, _⟩
      · exact hNot hIn
      · rw [hKeep] at hPr
        contradiction
  refine ⟨hSlots.1, hLags.1, hLags.2, hSlots.2.1, hMemIff, ?_, ?_⟩
  · intro idx hNot
    have hOut : idx ∉ (st.learnFirstLoop cfg delta vDelta decay).transient.eligible :=
      fun hIn => hNot ((hMemIff idx).mp hIn).1
    rcases hSlots.2.2.2 idx hOut with ⟨_, hEq⟩ | ⟨hIn, _⟩
    · exact slotOf_eq_iff.mp hEq
    · exact absurd hIn hNot
  · intro idx hMem
    dsimp only
    cases hPr : (st.firstLoopElement idx delta vDelta decay).2
    · have hIn := (hMemIff idx).mpr ⟨hMem, hPr⟩
      simpa only [Bool.false_eq_true, ite_false] using slotOf_eq_iff.mp (hSlots.2.2.1 idx hIn).2.2
    · have hOut : idx ∉ (st.learnFirstLoop cfg delta vDelta decay).transient.eligible := by
        intro hIn
        have hF := ((hMemIff idx).mp hIn).2
        rw [hPr] at hF
        contradiction
      rcases hSlots.2.2.2 idx hOut with ⟨hNot, _⟩ | ⟨_, _, hEq⟩
      · exact absurd hMem hNot
      · obtain ⟨hW, hB, hR⟩ := slotOf_eq_iff.mp hEq
        rw [(clear_feature_knowledge _ idx idx).1] at hW
        rw [(clear_feature_knowledge _ idx idx).2] at hB
        rw [clear_feature_self] at hR
        simpa only [ite_true] using And.intro hW (And.intro hB hR)

private theorem logStep_project_rails_eq {cfg : Acorn.Config} {r1 r2 : StepSizeRails cfg}
    (hr : r1 = r2) (x : Binary32) :
    (LogStepSize.project r1 x).value = (LogStepSize.project r2 x).value := by
  subst hr; rfl

private theorem secondLoopElement_congr {cfg : Acorn.Config} {dim : Dimension}
    (overshoot : Bool) (e t : Binary32) (s1 s2 : NumericState cfg dim)
    (v1 v2 : Binary32) (idx : FeatIdx dim)
    (hRails : s1.rails = s2.rails) (hSlot : slotOf s1 idx = slotOf s2 idx) :
    slotOf (NumericState.secondLoopElement cfg overshoot e t s1 v1 idx).1 idx =
      slotOf (NumericState.secondLoopElement cfg overshoot e t s2 v2 idx).1 idx := by
  obtain ⟨hW, hB, hR⟩ := slotOf_eq_iff.mp hSlot
  have hF := registers_fields_eq hR
  have hSet : ∀ {α : Type} (v : Vector α dim.capacity) (x : α),
      (v.set idx.val x idx.isLt).get idx = x := by
    intro α v x
    rw [vector_get, Vector.getElem_set_self]
  have hA : (s1.beta.get idx).alpha = (s2.beta.get idx).alpha := by
    unfold LogStepSize.alpha
    rw [hB]
  apply slotOf_eq_iff.mpr
  cases overshoot
  · simp only [NumericState.secondLoopElement, NumericState.secondLoopElementAt, registers, hSet,
      hW, hB, hA, hF.1, hF.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1,
      hF.2.2.2.2.2.2.2.2, Bool.false_eq_true, ite_false, and_self]
  · simp only [NumericState.secondLoopElement, NumericState.secondLoopElementAt,
      NumericState.writeBetaValue, registers, hSet, hW, hB, hA, hRails, hF.1, hF.2.2.1,
      hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1,
      hF.2.2.2.2.2.2.2.2, ite_true]
    exact ⟨trivial, logStep_project_rails_eq hRails _, trivial⟩

private theorem second_fold_lags {cfg : Acorn.Config} {dim : Dimension}
    (overshoot : Bool) (e t : Binary32) (indices : List (FeatIdx dim))
    (s : NumericState cfg dim) (vd : Binary32) :
    let res := (indices.foldl (fun p i =>
      NumericState.secondLoopElement cfg overshoot e t p.1 p.2 i) (s, vd)).1
    res.transient.vOld = s.transient.vOld ∧ res.transient.vDelta = s.transient.vDelta := by
  induction indices generalizing s vd with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    rw [List.foldl_cons]
    have hIh := ih (NumericState.secondLoopElement cfg overshoot e t s vd a).1
      (NumericState.secondLoopElement cfg overshoot e t s vd a).2
    cases overshoot <;> exact hIh

private theorem second_fold_vDelta {cfg : Acorn.Config} {dim : Dimension}
    (overshoot : Bool) (e t : Binary32) (indices : List (FeatIdx dim))
    (s : NumericState cfg dim) (vd : Binary32) :
    (indices.foldl (fun p i =>
      NumericState.secondLoopElement cfg overshoot e t p.1 p.2 i) (s, vd)).2 =
      Binary32.sumFrom vd (indices.map fun idx => (s.transient.deltaWeight.get idx).value) := by
  induction indices generalizing s vd with
  | nil =>
    rw [Binary32.sumFrom_def]
    rfl
  | cons a rest ih =>
    rw [List.foldl_cons, List.map_cons]
    have hDW : ∀ idx : FeatIdx dim,
        ((NumericState.secondLoopElement cfg overshoot e t s vd a).1.transient.deltaWeight.get
          idx).value = (s.transient.deltaWeight.get idx).value := by
      intro idx
      cases overshoot <;> rfl
    have hMap : rest.map (fun idx =>
        ((NumericState.secondLoopElement cfg overshoot e t s vd a).1.transient.deltaWeight.get
          idx).value) = rest.map (fun idx => (s.transient.deltaWeight.get idx).value) :=
      List.map_congr_left (fun idx _ => hDW idx)
    rw [ih, hMap]
    have hV2 : (NumericState.secondLoopElement cfg overshoot e t s vd a).2 =
        vd.add (s.transient.deltaWeight.get a).value := by
      cases overshoot <;> rfl
    rw [hV2]
    simp only [Binary32.sumFrom_def]
    rfl

theorem secondLoop_pointwise {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (features : SwiftTd.ActiveSet dim) (vDelta : Binary32) :
    let rate := Binary32.sumFrom .zero (features.indices.map fun idx => (st.beta.get idx).alpha)
    let overshoot := cfg.eta.less rate
    let e := if overshoot then rate else cfg.eta
    let t := Binary32.sumFrom .zero
      (features.indices.map fun idx => (st.transient.z.get idx).value)
    let out := st.learnSecondLoop cfg features vDelta
    out.2 = Binary32.sumFrom vDelta
      (features.indices.map fun idx => (st.transient.deltaWeight.get idx).value) ∧
    out.1.rails = st.rails ∧
    out.1.transient.vOld = st.transient.vOld ∧
    out.1.transient.vDelta = st.transient.vDelta ∧
    out.1.transient.eligible.toList = st.transient.eligible.toList ++
      features.indices.filter (fun idx => (st.transient.z.get idx).value.isZero) ∧
    (∀ idx, idx ∉ features.indices →
      out.1.weights.get idx = st.weights.get idx ∧
      (out.1.beta.get idx).value = (st.beta.get idx).value ∧
      registers out.1 idx = registers st idx) ∧
    (∀ idx, idx ∈ features.indices →
      let step1 := (NumericState.secondLoopElement cfg overshoot e t st .zero idx).1
      out.1.weights.get idx = step1.weights.get idx ∧
      (out.1.beta.get idx).value = (step1.beta.get idx).value ∧
      registers out.1 idx = registers step1 idx) := by
  dsimp only
  let rate := Binary32.sumFrom .zero (features.indices.map fun idx => (st.beta.get idx).alpha)
  let overshoot := cfg.eta.less rate
  let e := if overshoot then rate else cfg.eta
  let t := Binary32.sumFrom .zero
    (features.indices.map fun idx => (st.transient.z.get idx).value)
  let Pre : FeatIdx dim → Slot → Prop := fun idx s => s = slotOf st idx
  let Post : FeatIdx dim → Slot → Prop :=
    fun idx s => s = slotOf (NumericState.secondLoopElement cfg overshoot e t st .zero idx).1 idx
  have hSlots := second_loop_slots Pre Post (fun _ => True) st.rails st features vDelta
    (fun current vd' idx hRails _ hSlot =>
      ⟨secondLoopElement_congr overshoot e t current st vd' .zero idx hRails hSlot, trivial⟩)
    rfl trivial (fun _ _ => rfl)
  have hLags : (st.learnSecondLoop cfg features vDelta).1.transient.vOld = st.transient.vOld ∧
      (st.learnSecondLoop cfg features vDelta).1.transient.vDelta = st.transient.vDelta := by
    rw [NumericState.learnSecondLoop_eq_sumFrom]
    exact second_fold_lags overshoot e t features.indices st vDelta
  have hVd : (st.learnSecondLoop cfg features vDelta).2 = Binary32.sumFrom vDelta
      (features.indices.map fun idx => (st.transient.deltaWeight.get idx).value) := by
    rw [NumericState.learnSecondLoop_eq_sumFrom]
    exact second_fold_vDelta overshoot e t features.indices st vDelta
  refine ⟨hVd, hSlots.1, hLags.1, hLags.2, second_loop_eligible st features vDelta, ?_, ?_⟩
  · intro idx hAbs
    exact slotOf_eq_iff.mp (hSlots.2.2.2 idx hAbs)
  · intro idx hMem
    exact slotOf_eq_iff.mp (hSlots.2.2.1 idx hMem)

theorem swapRemove_toList_perm {α : Type} (items : Array α) (pos : Nat)
    (h : pos < items.size) :
    (SwiftTd.swapRemove items pos h).toList.Perm (items.toList.eraseIdx pos) := by
  by_cases hLast : pos = items.size - 1
  · have hEq : (SwiftTd.swapRemove items pos h).toList = items.toList.eraseIdx pos := by
      apply List.ext_getElem
      · simp only [Array.length_toList, swap_remove_size, List.length_eraseIdx, h, ↓reduceIte]
      · intro i hi1 hi2
        have hiSz : i < (SwiftTd.swapRemove items pos h).size := by simpa using hi1
        have hiLt : i < items.size - 1 := by rwa [swap_remove_size] at hiSz
        have hNe : pos ≠ i := by omega
        rw [Array.getElem_toList, swap_remove_get, ite_eq_right hNe,
          List.getElem_eraseIdx, dite_eq_left (by omega)]
        rfl
    rw [hEq]
  · have hLt : pos < items.size - 1 := by omega
    let pref := items.toList.take pos
    let mid := (items.toList.drop (pos + 1)).dropLast
    let last := items[items.size - 1]
    have hLhs : (SwiftTd.swapRemove items pos h).toList = pref ++ [last] ++ mid := by
      apply List.ext_getElem
      · simp only [pref, mid, Array.length_toList, swap_remove_size, List.length_append,
          List.length_singleton, List.length_take, List.length_dropLast, List.length_drop]
        omega
      · intro i hi1 hi2
        have hiSz : i < (SwiftTd.swapRemove items pos h).size := by simpa using hi1
        have hiLt : i < items.size - 1 := by rwa [swap_remove_size] at hiSz
        rw [Array.getElem_toList, swap_remove_get]
        by_cases h1 : i < pos
        · rw [ite_eq_right (by omega : pos ≠ i)]
          have hPrefLen : i < (pref ++ [last]).length := by
            simp only [pref, List.length_append, List.length_take, List.length_singleton,
              Array.length_toList]
            omega
          have hPrefOnly : i < pref.length := by
            simp only [pref, List.length_take, Array.length_toList]
            omega
          rw [List.getElem_append_left hPrefLen, List.getElem_append_left hPrefOnly]
          simp [pref]
        · by_cases h2 : i = pos
          · subst h2
            rw [ite_eq_left rfl]
            have hPrefLen : i < (pref ++ [last]).length := by
              simp only [pref, List.length_append, List.length_take, List.length_singleton,
                Array.length_toList]
              omega
            have hPrefEq : pref.length = i := by
              simp only [pref, List.length_take, Array.length_toList]
              omega
            rw [List.getElem_append_left hPrefLen, List.getElem_append_right (by omega)]
            simp [hPrefEq, last]
          · rw [ite_eq_right (by omega : pos ≠ i)]
            have hPrefLen : (pref ++ [last]).length ≤ i := by
              simp only [pref, List.length_append, List.length_take, List.length_singleton,
                Array.length_toList]
              omega
            have hPrefEq : (pref ++ [last]).length = pos + 1 := by
              simp only [pref, List.length_append, List.length_take, List.length_singleton,
                Array.length_toList]
              omega
            rw [List.getElem_append_right hPrefLen]
            simp only [mid, List.getElem_dropLast, List.getElem_drop, hPrefEq,
              Array.getElem_toList]
            congr 1
            omega
    have hRhs : items.toList.eraseIdx pos = pref ++ mid ++ [last] := by
      apply List.ext_getElem
      · simp only [pref, mid, List.length_eraseIdx, Array.length_toList,
          show pos < items.size from h, ↓reduceIte, List.length_append, List.length_take,
          List.length_dropLast, List.length_drop, List.length_singleton]
        omega
      · intro i hi1 hi2
        have hiLt : i < items.size - 1 := by
          simp only [List.length_eraseIdx, Array.length_toList,
            show pos < items.size from h, ↓reduceIte] at hi1
          exact hi1
        by_cases h1 : i < pos
        · rw [List.getElem_eraseIdx, dite_eq_left h1]
          have hPMLen : i < (pref ++ mid).length := by
            simp only [pref, mid, List.length_append, List.length_take, List.length_dropLast,
              List.length_drop, Array.length_toList]
            omega
          have hPrefOnly : i < pref.length := by
            simp only [pref, List.length_take, Array.length_toList]
            omega
          rw [List.getElem_append_left hPMLen, List.getElem_append_left hPrefOnly]
          simp [pref]
        · rw [List.getElem_eraseIdx, dite_eq_right h1]
          by_cases h2 : i < items.size - 2
          · have hPMLen : i < (pref ++ mid).length := by
              simp only [pref, mid, List.length_append, List.length_take, List.length_dropLast,
                List.length_drop, Array.length_toList]
              omega
            have hPrefEq : pref.length = pos := by
              simp only [pref, List.length_take, Array.length_toList]
              omega
            rw [List.getElem_append_left hPMLen, List.getElem_append_right (by omega)]
            simp only [mid, List.getElem_dropLast, List.getElem_drop, hPrefEq]
            congr 1
            omega
          · have hPMLen : (pref ++ mid).length ≤ i := by
              simp only [pref, mid, List.length_append, List.length_take, List.length_dropLast,
                List.length_drop, Array.length_toList]
              omega
            have hPMEq : (pref ++ mid).length = items.size - 2 := by
              simp only [pref, mid, List.length_append, List.length_take, List.length_dropLast,
                List.length_drop, Array.length_toList]
              omega
            rw [List.getElem_append_right hPMLen]
            have hiEq : i - (pref ++ mid).length = 0 := by omega
            simp only [hiEq, List.getElem_cons_zero, last, Array.getElem_toList]
            congr 1
            omega
    rw [hLhs, hRhs, List.append_assoc, List.append_assoc]
    exact List.Perm.append_left pref (List.perm_append_comm)

theorem swapRemove_mem_iff {α : Type} (items : Array α) (pos : Nat)
    (h : pos < items.size) (hNd : items.toList.Nodup) (x : α) :
    x ∈ SwiftTd.swapRemove items pos h ↔ x ∈ items ∧ x ≠ items[pos] := by
  constructor
  · intro hMem
    refine ⟨swap_remove_subset items pos h x hMem, ?_⟩
    intro hEq
    subst hEq
    exact swap_remove_absent items pos h hNd hMem
  · rintro ⟨hMem, hNe⟩
    exact swap_remove_preserves_other items pos h x hNe hMem

theorem swapRemove_toList_perm_erase {α : Type} [BEq α] [LawfulBEq α]
    (items : Array α) (pos : Nat) (h : pos < items.size) (hNd : items.toList.Nodup) :
    (SwiftTd.swapRemove items pos h).toList.Perm (items.toList.erase items[pos]) := by
  rw [List.perm_ext_iff_of_nodup (swap_remove_nodup items pos h hNd) (hNd.erase _)]
  intro x
  rw [Array.mem_toList_iff, swapRemove_mem_iff items pos h hNd, hNd.mem_erase_iff,
    Array.mem_toList_iff, and_comm]

theorem firstLoop_eligible_perm {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (hUnique : st.transient.eligible.toList.Nodup)
    (delta vDelta decay : Binary32) :
    (st.learnFirstLoop cfg delta vDelta decay).transient.eligible.toList.Perm
      (st.transient.eligible.toList.filter fun idx =>
        !(st.firstLoopElement idx delta vDelta decay).2) := by
  have hPw := firstLoop_pointwise st hUnique delta vDelta decay
  rw [List.perm_ext_iff_of_nodup hPw.2.2.2.1 (hUnique.filter _)]
  intro idx
  rw [Array.mem_toList_iff, hPw.2.2.2.2.1, List.mem_filter, Array.mem_toList_iff]
  simp

private theorem firstLoopGo_no_prune_eq {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (delta vDelta decay : Binary32)
    (cur : NumericState cfg dim) (work : Array (FeatIdx dim)) (pos : Nat)
    (hRails : cur.rails = st.rails) (hUnique : work.toList.Nodup)
    (hTodo : ∀ i (hi : i < work.size), pos ≤ i →
      slotOf cur work[i] = slotOf st work[i] ∧
      (st.firstLoopElement work[i] delta vDelta decay).2 = false) :
    (NumericState.learnFirstLoopGo cfg delta vDelta decay cur work pos).transient.eligible =
      work := by
  induction cur, work, pos using
      NumericState.learnFirstLoopGoCosted.induct cfg delta vDelta decay with
  | case1 cur work pos valid idx0 next equation ih =>
    dsimp only [idx0] at equation
    have hAt := hTodo pos valid le_rfl
    have hCg := firstLoopElement_congr cur st work[pos] delta vDelta decay hRails hAt.1
    have hPr : (cur.firstLoopElement work[pos] delta vDelta decay).2 = true :=
      congrArg Prod.snd equation
    dsimp only at hCg
    rw [hPr] at hCg
    have hFalse := hCg.1.trans hAt.2
    contradiction
  | case2 cur work pos valid idx0 next prune equation noPrune ih =>
    dsimp only [idx0] at equation ih
    have hN : next = (cur.firstLoopElement work[pos] delta vDelta decay).1 :=
      (congrArg Prod.fst equation).symm
    have hNextRails : next.rails = st.rails := by
      rw [hN]
      exact (first_element_rails cur work[pos] delta vDelta decay).trans hRails
    rw [NumericState.learnFirstLoopGo_def, dite_eq_left valid]
    simp only [equation, ite_eq_right noPrune]
    refine ih hNextRails hUnique fun i hi hGe => ?_
    have hNe : work[pos] ≠ work[i] := by
      intro hEq
      have := (array_nodup_iff work).mp hUnique pos i valid hi hEq
      omega
    have hAt := hTodo i hi (by omega)
    refine ⟨?_, hAt.2⟩
    rw [hN, slotOf_first_other cur work[pos] work[i] hNe delta vDelta decay]
    exact hAt.1
  | case3 cur work pos finished =>
    rw [NumericState.learnFirstLoopGo_def, dite_eq_right finished]

theorem firstLoop_eligible_eq_of_none_pruned {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (hUnique : st.transient.eligible.toList.Nodup)
    (delta vDelta decay : Binary32)
    (hKeep : ∀ idx ∈ st.transient.eligible,
      (st.firstLoopElement idx delta vDelta decay).2 = false) :
    (st.learnFirstLoop cfg delta vDelta decay).transient.eligible = st.transient.eligible := by
  rw [NumericState.learnFirstLoop_def]
  exact firstLoopGo_no_prune_eq st delta vDelta decay
    { st with transient := { st.transient with eligible := #[] } }
    st.transient.eligible 0 rfl hUnique fun i hi _ => ⟨rfl, hKeep _ (Array.getElem_mem hi)⟩

theorem retireIndex_eligible_perm {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (hUnique : st.transient.eligible.toList.Nodup)
    (feature : FeatIdx dim) :
    (st.retireIndex feature).transient.eligible.toList.Perm
      (st.transient.eligible.toList.erase feature) := by
  rw [NumericState.retireIndex_def]
  split
  · rename_i pos found
    obtain ⟨valid, same, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    have hEq : st.transient.eligible[pos] = feature := by simpa using same
    have hPerm := swapRemove_toList_perm_erase st.transient.eligible pos valid hUnique
    rw [hEq] at hPerm
    exact hPerm
  · rename_i found
    have hAbs : feature ∉ st.transient.eligible.toList := by
      intro hMem
      have hNo := Array.findIdx?_eq_none_iff.mp found feature (Array.mem_toList_iff.mp hMem)
      simp at hNo
    rw [List.erase_of_not_mem hAbs]
    exact List.Perm.refl _

structure EligibleOrderEquiv {cfg : Acorn.Config} {dim : Dimension}
    (s1 s2 : NumericState cfg dim) : Prop where
  rails : s1.rails = s2.rails
  weights : s1.weights = s2.weights
  beta : ∀ idx, (s1.beta.get idx).value = (s2.beta.get idx).value
  regs : ∀ idx, registers s1 idx = registers s2 idx
  vOld : s1.transient.vOld = s2.transient.vOld
  vDelta : s1.transient.vDelta = s2.transient.vDelta
  eligiblePerm : s1.transient.eligible.toList.Perm s2.transient.eligible.toList

theorem EligibleOrderEquiv.refl {cfg : Acorn.Config} {dim : Dimension}
    (s : NumericState cfg dim) : EligibleOrderEquiv s s where
  rails := rfl
  weights := rfl
  beta _ := rfl
  regs _ := rfl
  vOld := rfl
  vDelta := rfl
  eligiblePerm := List.Perm.refl _

theorem EligibleOrderEquiv.symm {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2) :
    EligibleOrderEquiv s2 s1 where
  rails := h.rails.symm
  weights := h.weights.symm
  beta idx := (h.beta idx).symm
  regs idx := (h.regs idx).symm
  vOld := h.vOld.symm
  vDelta := h.vDelta.symm
  eligiblePerm := h.eligiblePerm.symm

theorem EligibleOrderEquiv.trans {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 s3 : NumericState cfg dim}
    (h12 : EligibleOrderEquiv s1 s2) (h23 : EligibleOrderEquiv s2 s3) :
    EligibleOrderEquiv s1 s3 where
  rails := h12.rails.trans h23.rails
  weights := h12.weights.trans h23.weights
  beta idx := (h12.beta idx).trans (h23.beta idx)
  regs idx := (h12.regs idx).trans (h23.regs idx)
  vOld := h12.vOld.trans h23.vOld
  vDelta := h12.vDelta.trans h23.vDelta
  eligiblePerm := h12.eligiblePerm.trans h23.eligiblePerm

theorem EligibleOrderEquiv.slotOf_eq {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2) (idx : FeatIdx dim) :
    slotOf s1 idx = slotOf s2 idx :=
  slotOf_eq_iff.mpr ⟨by rw [h.weights], h.beta idx, h.regs idx⟩

theorem EligibleOrderEquiv.linearPrediction_eq {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2)
    (features : SwiftTd.ActiveSet dim) :
    s1.linearPrediction features = s2.linearPrediction features := by
  rw [NumericState.linearPrediction_eq_sumFrom, NumericState.linearPrediction_eq_sumFrom,
    h.weights]

theorem EligibleOrderEquiv.predict_eq {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2)
    (features : SwiftTd.ActiveSet dim) :
    s1.predict features = s2.predict features :=
  h.linearPrediction_eq features

theorem EligibleOrderEquiv.coreInv {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2) (hCore : CoreInv s1) :
    CoreInv s2 := by
  refine ⟨fun idx hAbs => ?_, fun idx => ?_⟩
  · rw [← h.regs idx]
    exact hCore.1 idx fun hIn => hAbs
      (Array.mem_toList_iff.mp (h.eligiblePerm.subset (Array.mem_toList_iff.mpr hIn)))
  · rw [← (registers_fields_eq (h.regs idx)).2.2.2.1]
    exact hCore.2 idx

theorem EligibleOrderEquiv.firstLoop {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2)
    (hUnique : s1.transient.eligible.toList.Nodup) (delta vDelta decay : Binary32) :
    EligibleOrderEquiv
      (s1.learnFirstLoop cfg delta vDelta decay)
      (s2.learnFirstLoop cfg delta vDelta decay) := by
  have hUnique2 : s2.transient.eligible.toList.Nodup := h.eligiblePerm.nodup_iff.mp hUnique
  have hPw1 := firstLoop_pointwise s1 hUnique delta vDelta decay
  have hPw2 := firstLoop_pointwise s2 hUnique2 delta vDelta decay
  have hMemIff : ∀ idx, idx ∈ s1.transient.eligible ↔ idx ∈ s2.transient.eligible := fun idx => by
    rw [← Array.mem_toList_iff, ← Array.mem_toList_iff]
    exact h.eligiblePerm.mem_iff
  have hElem : ∀ idx,
      (s1.firstLoopElement idx delta vDelta decay).2 =
        (s2.firstLoopElement idx delta vDelta decay).2 ∧
      slotOf (s1.firstLoopElement idx delta vDelta decay).1 idx =
        slotOf (s2.firstLoopElement idx delta vDelta decay).1 idx :=
    fun idx => firstLoopElement_congr s1 s2 idx delta vDelta decay h.rails (h.slotOf_eq idx)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hPw1.1.trans (h.rails.trans hPw2.1.symm)
  · apply Vector.ext
    intro i hi
    let idx : FeatIdx dim := ⟨i, hi⟩
    change (s1.learnFirstLoop cfg delta vDelta decay).weights.get idx =
      (s2.learnFirstLoop cfg delta vDelta decay).weights.get idx
    by_cases hMem : idx ∈ s1.transient.eligible
    · have hMem2 := (hMemIff idx).mp hMem
      rw [(hPw1.2.2.2.2.2.2 idx hMem).1, (hPw2.2.2.2.2.2.2 idx hMem2).1]
      exact (slotOf_eq_iff.mp (hElem idx).2).1
    · have hMem2 : idx ∉ s2.transient.eligible := fun hm => hMem ((hMemIff idx).mpr hm)
      rw [(hPw1.2.2.2.2.2.1 idx hMem).1, (hPw2.2.2.2.2.2.1 idx hMem2).1, h.weights]
  · intro idx
    by_cases hMem : idx ∈ s1.transient.eligible
    · have hMem2 := (hMemIff idx).mp hMem
      rw [(hPw1.2.2.2.2.2.2 idx hMem).2.1, (hPw2.2.2.2.2.2.2 idx hMem2).2.1]
      exact (slotOf_eq_iff.mp (hElem idx).2).2.1
    · have hMem2 : idx ∉ s2.transient.eligible := fun hm => hMem ((hMemIff idx).mpr hm)
      rw [(hPw1.2.2.2.2.2.1 idx hMem).2.1, (hPw2.2.2.2.2.2.1 idx hMem2).2.1, h.beta idx]
  · intro idx
    by_cases hMem : idx ∈ s1.transient.eligible
    · have hMem2 := (hMemIff idx).mp hMem
      rw [(hPw1.2.2.2.2.2.2 idx hMem).2.2, (hPw2.2.2.2.2.2.2 idx hMem2).2.2,
        (hElem idx).1, (slotOf_eq_iff.mp (hElem idx).2).2.2]
    · have hMem2 : idx ∉ s2.transient.eligible := fun hm => hMem ((hMemIff idx).mpr hm)
      rw [(hPw1.2.2.2.2.2.1 idx hMem).2.2, (hPw2.2.2.2.2.2.1 idx hMem2).2.2, h.regs idx]
  · exact hPw1.2.1.trans (h.vOld.trans hPw2.2.1.symm)
  · exact hPw1.2.2.1.trans (h.vDelta.trans hPw2.2.2.1.symm)
  · have hP1 := firstLoop_eligible_perm s1 hUnique delta vDelta decay
    have hP2 := firstLoop_eligible_perm s2 hUnique2 delta vDelta decay
    have hF : (fun idx => !(s1.firstLoopElement idx delta vDelta decay).2) =
        (fun idx => !(s2.firstLoopElement idx delta vDelta decay).2) := by
      funext idx
      rw [(hElem idx).1]
    rw [hF] at hP1
    exact hP1.trans ((h.eligiblePerm.filter _).trans hP2.symm)

theorem EligibleOrderEquiv.secondLoop {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2)
    (features : SwiftTd.ActiveSet dim) (vDelta : Binary32) :
    EligibleOrderEquiv
        (s1.learnSecondLoop cfg features vDelta).1
        (s2.learnSecondLoop cfg features vDelta).1 ∧
      (s1.learnSecondLoop cfg features vDelta).2 =
        (s2.learnSecondLoop cfg features vDelta).2 := by
  have hPw1 := secondLoop_pointwise s1 features vDelta
  have hPw2 := secondLoop_pointwise s2 features vDelta
  have hRate : Binary32.sumFrom .zero (features.indices.map fun idx => (s1.beta.get idx).alpha) =
      Binary32.sumFrom .zero (features.indices.map fun idx => (s2.beta.get idx).alpha) := by
    congr 1
    apply List.map_congr_left
    intro idx _
    unfold LogStepSize.alpha
    rw [h.beta idx]
  have hT : Binary32.sumFrom .zero
        (features.indices.map fun idx => (s1.transient.z.get idx).value) =
      Binary32.sumFrom .zero
        (features.indices.map fun idx => (s2.transient.z.get idx).value) := by
    congr 1
    apply List.map_congr_left
    intro idx _
    exact (registers_fields_eq (h.regs idx)).1
  have hDW : features.indices.map (fun idx => (s1.transient.deltaWeight.get idx).value) =
      features.indices.map (fun idx => (s2.transient.deltaWeight.get idx).value) :=
    List.map_congr_left fun idx _ => (registers_fields_eq (h.regs idx)).2.2.2.2.1
  have hVd : (s1.learnSecondLoop cfg features vDelta).2 =
      (s2.learnSecondLoop cfg features vDelta).2 := by
    rw [hPw1.1, hPw2.1, hDW]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hVd⟩
  · exact hPw1.2.1.trans (h.rails.trans hPw2.2.1.symm)
  · rw [second_loop_weights, second_loop_weights, h.weights]
  · intro idx
    by_cases hMem : idx ∈ features.indices
    · rw [(hPw1.2.2.2.2.2.2 idx hMem).2.1, (hPw2.2.2.2.2.2.2 idx hMem).2.1, hRate, hT]
      exact (slotOf_eq_iff.mp (secondLoopElement_congr _ _ _ s1 s2 .zero .zero idx
        h.rails (h.slotOf_eq idx))).2.1
    · rw [(hPw1.2.2.2.2.2.1 idx hMem).2.1, (hPw2.2.2.2.2.2.1 idx hMem).2.1, h.beta idx]
  · intro idx
    by_cases hMem : idx ∈ features.indices
    · rw [(hPw1.2.2.2.2.2.2 idx hMem).2.2, (hPw2.2.2.2.2.2.2 idx hMem).2.2, hRate, hT]
      exact (slotOf_eq_iff.mp (secondLoopElement_congr _ _ _ s1 s2 .zero .zero idx
        h.rails (h.slotOf_eq idx))).2.2
    · rw [(hPw1.2.2.2.2.2.1 idx hMem).2.2, (hPw2.2.2.2.2.2.1 idx hMem).2.2, h.regs idx]
  · exact hPw1.2.2.1.trans (h.vOld.trans hPw2.2.2.1.symm)
  · exact hPw1.2.2.2.1.trans (h.vDelta.trans hPw2.2.2.2.1.symm)
  · rw [hPw1.2.2.2.2.1, hPw2.2.2.2.2.1]
    have hFilt : features.indices.filter (fun idx => (s1.transient.z.get idx).value.isZero) =
        features.indices.filter (fun idx => (s2.transient.z.get idx).value.isZero) :=
      List.filter_congr fun idx _ => by rw [(registers_fields_eq (h.regs idx)).1]
    rw [hFilt]
    exact h.eligiblePerm.append_right _

theorem EligibleOrderEquiv.step {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2)
    (hUnique : s1.transient.eligible.toList.Nodup)
    (features : SwiftTd.ActiveSet dim) (reward : Binary32) :
    EligibleOrderEquiv (s1.step cfg features reward).1 (s2.step cfg features reward).1 ∧
      (s1.step cfg features reward).2 = (s2.step cfg features reward).2 := by
  have hv := h.linearPrediction_eq features
  rw [NumericState.step_def, NumericState.step_def]
  dsimp only
  rw [hv, h.vOld, h.vDelta]
  have hFirst := h.firstLoop hUnique
    ((reward.add (cfg.rule.gamma.mul (s2.linearPrediction features))).sub s2.transient.vOld)
    s2.transient.vDelta (cfg.rule.gamma.mul cfg.lambda)
  have hSecond := hFirst.secondLoop features .zero
  refine ⟨⟨hSecond.1.rails, hSecond.1.weights, hSecond.1.beta, hSecond.1.regs, rfl, hSecond.2,
    hSecond.1.eligiblePerm⟩, rfl⟩

theorem EligibleOrderEquiv.retireIndex {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2)
    (hUnique : s1.transient.eligible.toList.Nodup) (feature : FeatIdx dim) :
    EligibleOrderEquiv (s1.retireIndex feature) (s2.retireIndex feature) := by
  have hUnique2 : s2.transient.eligible.toList.Nodup := h.eligiblePerm.nodup_iff.mp hUnique
  have hSelf1 := retire_registers s1 feature
  have hSelf2 := retire_registers s2 feature
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [retire_rails, retire_rails, h.rails]
  · apply Vector.ext
    intro i hi
    let idx : FeatIdx dim := ⟨i, hi⟩
    change (s1.retireIndex feature).weights.get idx = (s2.retireIndex feature).weights.get idx
    by_cases hEq : feature = idx
    · subst hEq
      exact weight_eq_of_val (hSelf1.2.1.trans hSelf2.2.1.symm)
    · exact weight_eq_of_val (by
        rw [retire_weight_other s1 feature idx hEq, retire_weight_other s2 feature idx hEq,
          h.weights])
  · intro idx
    by_cases hEq : feature = idx
    · subst hEq
      rw [hSelf1.2.2.1, hSelf2.2.2.1, h.rails]
    · have hO1 := retire_other s1 feature idx hEq
      have hO2 := retire_other s2 feature idx hEq
      exact (slotOf_eq_iff.mp (hO1.trans ((h.slotOf_eq idx).trans hO2.symm))).2.1
  · intro idx
    by_cases hEq : feature = idx
    · subst hEq
      exact hSelf1.1.trans hSelf2.1.symm
    · have hO1 := retire_other s1 feature idx hEq
      have hO2 := retire_other s2 feature idx hEq
      exact (slotOf_eq_iff.mp (hO1.trans ((h.slotOf_eq idx).trans hO2.symm))).2.2
  · exact hSelf1.2.2.2.1.trans (h.vOld.trans hSelf2.2.2.2.1.symm)
  · exact hSelf1.2.2.2.2.trans (h.vDelta.trans hSelf2.2.2.2.2.symm)
  · exact (retireIndex_eligible_perm s1 hUnique feature).trans
      ((h.eligiblePerm.erase feature).trans (retireIndex_eligible_perm s2 hUnique2 feature).symm)

theorem EligibleOrderEquiv.clearTransient {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2) :
    EligibleOrderEquiv s1.clearTransient s2.clearTransient := by
  rw [NumericState.clearTransient_def, NumericState.clearTransient_def]
  refine ⟨h.rails, h.weights, h.beta, fun idx => ?_, rfl, rfl, List.Perm.refl _⟩
  rfl

theorem EligibleOrderEquiv.releaseEligible {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2) :
    EligibleOrderEquiv s1.releaseEligible s2.releaseEligible := by
  have hRegs : ∀ idx, registers s1.releaseEligible idx = registers s2.releaseEligible idx := by
    intro idx
    have h1 := clear_fold_registers s1.transient.eligible.toList s1 idx
    have h2 := clear_fold_registers s2.transient.eligible.toList s2 idx
    rw [Array.foldl_toList] at h1 h2
    have hRel1 : registers s1.releaseEligible idx =
        registers (s1.transient.eligible.foldl (fun n i => n.clearFeatureRegisters i) s1) idx := by
      rw [NumericState.releaseEligible_def]; rfl
    have hRel2 : registers s2.releaseEligible idx =
        registers (s2.transient.eligible.foldl (fun n i => n.clearFeatureRegisters i) s2) idx := by
      rw [NumericState.releaseEligible_def]; rfl
    rw [hRel1, hRel2, h1, h2, h.regs idx]
    simp only [h.eligiblePerm.mem_iff]
  have hFoldRails : ∀ (xs : List (FeatIdx dim)) (s : NumericState cfg dim),
      (xs.foldl (fun n i => n.clearFeatureRegisters i) s).rails = s.rails := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro s
      rw [List.foldl_cons, ih, clear_rails]
  have hFoldLags : ∀ (xs : List (FeatIdx dim)) (s : NumericState cfg dim),
      (xs.foldl (fun n i => n.clearFeatureRegisters i) s).transient.vOld = s.transient.vOld ∧
      (xs.foldl (fun n i => n.clearFeatureRegisters i) s).transient.vDelta =
        s.transient.vDelta := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons a rest ih =>
      intro s
      rw [List.foldl_cons]
      exact ih (s.clearFeatureRegisters a)
  refine ⟨?_, ?_, ?_, hRegs, ?_, ?_, ?_⟩
  · have h1 := hFoldRails s1.transient.eligible.toList s1
    have h2 := hFoldRails s2.transient.eligible.toList s2
    rw [Array.foldl_toList] at h1 h2
    rw [NumericState.releaseEligible_def, NumericState.releaseEligible_def]
    exact h1.trans (h.rails.trans h2.symm)
  · apply Vector.ext
    intro i hi
    let idx : FeatIdx dim := ⟨i, hi⟩
    change s1.releaseEligible.weights.get idx = s2.releaseEligible.weights.get idx
    rw [(release_knowledge s1 idx).1, (release_knowledge s2 idx).1, h.weights]
  · intro idx
    rw [(release_knowledge s1 idx).2, (release_knowledge s2 idx).2, h.beta idx]
  · have h1 := (hFoldLags s1.transient.eligible.toList s1).1
    have h2 := (hFoldLags s2.transient.eligible.toList s2).1
    rw [Array.foldl_toList] at h1 h2
    rw [NumericState.releaseEligible_def, NumericState.releaseEligible_def]
    exact h1.trans (h.vOld.trans h2.symm)
  · have h1 := (hFoldLags s1.transient.eligible.toList s1).2
    have h2 := (hFoldLags s2.transient.eligible.toList s2).2
    rw [Array.foldl_toList] at h1 h2
    rw [NumericState.releaseEligible_def, NumericState.releaseEligible_def]
    exact h1.trans (h.vDelta.trans h2.symm)
  · rw [NumericState.releaseEligible_def, NumericState.releaseEligible_def]

theorem EligibleOrderEquiv.foldl_step {cfg : Acorn.Config} {dim : Dimension}
    (steps : List (SwiftTd.ActiveSet dim × Binary32)) :
    ∀ {s1 s2 : NumericState cfg dim},
      EligibleOrderEquiv s1 s2 → CoreInv s1 → s1.transient.eligible.toList.Nodup →
      EligibleOrderEquiv
        (steps.foldl (fun s p => (s.step cfg p.1 p.2).1) s1)
        (steps.foldl (fun s p => (s.step cfg p.1 p.2).1) s2) := by
  induction steps with
  | nil => intro _ _ h _ _; exact h
  | cons p rest ih =>
    intro s1 s2 h hCore hUnique
    rw [List.foldl_cons, List.foldl_cons]
    have hStep := h.step hUnique p.1 p.2
    have hCore' : CoreInv (s1.step cfg p.1 p.2).1 := step_core s1 p.1 p.2 hCore
    have hUnique' : (s1.step cfg p.1 p.2).1.transient.eligible.toList.Nodup := by
      rw [NumericState.step_def]
      exact second_loop_unique _ p.1 .zero (first_loop_ready s1 _ _ _ hUnique hCore.2)
    exact ih hStep.1 hCore' hUnique'

structure ControllerOrderEquiv {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    (c1 c2 : Features.Controller cfg dim actions) : Prop where
  vOld : c1.vOld = c2.vOld
  vDelta : c1.vDelta = c2.vDelta
  restart : c1.restartPending = c2.restartPending
  rows : ∀ row, EligibleOrderEquiv (c1.learners.get row).state (c2.learners.get row).state

theorem ControllerOrderEquiv.refl {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    (c : Features.Controller cfg dim actions) : ControllerOrderEquiv c c where
  vOld := rfl
  vDelta := rfl
  restart := rfl
  rows _ := EligibleOrderEquiv.refl _

theorem ControllerOrderEquiv.symm {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    {c1 c2 : Features.Controller cfg dim actions} (h : ControllerOrderEquiv c1 c2) :
    ControllerOrderEquiv c2 c1 where
  vOld := h.vOld.symm
  vDelta := h.vDelta.symm
  restart := h.restart.symm
  rows row := (h.rows row).symm

theorem ControllerOrderEquiv.trans {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    {c1 c2 c3 : Features.Controller cfg dim actions}
    (h12 : ControllerOrderEquiv c1 c2) (h23 : ControllerOrderEquiv c2 c3) :
    ControllerOrderEquiv c1 c3 where
  vOld := h12.vOld.trans h23.vOld
  vDelta := h12.vDelta.trans h23.vDelta
  restart := h12.restart.trans h23.restart
  rows row := (h12.rows row).trans (h23.rows row)

theorem ControllerOrderEquiv.predictAll_eq {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    {c1 c2 : Features.Controller cfg dim actions} (h : ControllerOrderEquiv c1 c2)
    (features : SwiftTd.ActiveSet dim) :
    c1.predictAll features = c2.predictAll features := by
  apply Vector.ext
  intro i hi
  let row : Fin actions := ⟨i, hi⟩
  change (c1.predictAll features).get row = (c2.predictAll features).get row
  rw [Features.Controller.predictAll_def, Features.Controller.predictAll_def,
    get_map_vec, get_map_vec]
  exact (h.rows row).linearPrediction_eq features

theorem ControllerOrderEquiv.snapshot_eq {cfg : Acorn.Config} {dim : Dimension}
    {count : Word.Count}
    {c1 c2 : Features.Controller cfg dim count.word.toNat} (h : ControllerOrderEquiv c1 c2)
    (features : SwiftTd.ActiveSet dim) (epsilon : SwiftTd.ExploreRate) :
    c1.snapshot features epsilon = c2.snapshot features epsilon := by
  rw [Features.Controller.snapshot_def, Features.Controller.snapshot_def,
    h.predictAll_eq features]

theorem ControllerOrderEquiv.creditStep {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    {c1 c2 : Features.Controller cfg dim actions} (h : ControllerOrderEquiv c1 c2)
    (features : SwiftTd.ActiveSet dim) (action : Features.Action actions)
    (lag delta decay : Binary32) :
    ControllerOrderEquiv
      (c1.creditStep features action lag delta decay)
      (c2.creditStep features action lag delta decay) := by
  have hCredit : ∀ row, EligibleOrderEquiv
      ((c1.learners.get row).credit delta c1.vDelta decay c1.restartPending).val.state
      ((c2.learners.get row).credit delta c2.vDelta decay c2.restartPending).val.state := by
    intro row
    rw [credit_state, credit_state, h.vDelta, h.restart]
    have hFirst := (h.rows row).firstLoop (row_unique c1 row) delta c2.vDelta decay
    cases c2.restartPending
    · simpa using hFirst
    · simpa using hFirst.clearTransient
  have hSec := (hCredit action).secondLoop features .zero
  have hLags1 := creditStep_lags c1 features action lag delta decay
  have hLags2 := creditStep_lags c2 features action lag delta decay
  refine ⟨hLags1.1.trans hLags2.1.symm, hLags1.2.1.trans (hSec.2.trans hLags2.2.1.symm),
    hLags1.2.2.trans hLags2.2.2.symm, fun row => ?_⟩
  rw [creditStep_row, creditStep_row]
  split
  · rename_i hAct
    subst hAct
    exact hSec.1
  · exact hCredit row

theorem ControllerOrderEquiv.valuesStep {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    {c1 c2 : Features.Controller cfg dim actions} (h : ControllerOrderEquiv c1 c2)
    (features : SwiftTd.ActiveSet dim) (values : Vector Binary32 actions)
    (action : Features.Action actions) (reward bootstrap decay : Binary32) :
    ControllerOrderEquiv
      (c1.valuesStep features values action reward bootstrap decay)
      (c2.valuesStep features values action reward bootstrap decay) := by
  rw [Features.Controller.valuesStep_def, Features.Controller.valuesStep_def, h.vOld]
  exact h.creditStep features action (values.get action) _ decay

theorem ControllerOrderEquiv.step {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    {c1 c2 : Features.Controller cfg dim actions} (h : ControllerOrderEquiv c1 c2)
    (features : SwiftTd.ActiveSet dim) (action : Features.Action actions) (reward : Binary32) :
    ControllerOrderEquiv
        (c1.step features action reward).1 (c2.step features action reward).1 ∧
      (c1.step features action reward).2 = (c2.step features action reward).2 := by
  have hPred := h.predictAll_eq features
  simp only [Features.Controller.step_def, Features.Controller.traceDecay_def]
  rw [hPred]
  exact ⟨h.valuesStep features (c2.predictAll features) action reward cfg.rule.gamma
    (cfg.rule.gamma.mul cfg.lambda), rfl⟩

theorem ControllerOrderEquiv.retire {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    {c1 c2 : Features.Controller cfg dim actions} (h : ControllerOrderEquiv c1 c2)
    (feature : FeatIdx dim) :
    ControllerOrderEquiv (c1.retire feature) (c2.retire feature) := by
  have h1 := retire_row c1 feature
  have h2 := retire_row c2 feature
  refine ⟨?_, ?_, ?_, fun row => ?_⟩
  · rw [Features.Controller.retire_def, Features.Controller.retire_def]; exact h.vOld
  · rw [Features.Controller.retire_def, Features.Controller.retire_def]; exact h.vDelta
  · rw [Features.Controller.retire_def, Features.Controller.retire_def]; exact h.restart
  · rw [(h1 row).1, (h2 row).1]
    exact (h.rows row).retireIndex (row_unique c1 row) feature

theorem ControllerOrderEquiv.foldl_step {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    (steps : List (SwiftTd.ActiveSet dim × Features.Action actions × Binary32)) :
    ∀ {c1 c2 : Features.Controller cfg dim actions},
      ControllerOrderEquiv c1 c2 →
      ControllerOrderEquiv
        (steps.foldl (fun c p => (c.step p.1 p.2.1 p.2.2).1) c1)
        (steps.foldl (fun c p => (c.step p.1 p.2.1 p.2.2).1) c2) := by
  induction steps with
  | nil => intro _ _ h; exact h
  | cons p rest ih =>
    intro c1 c2 h
    rw [List.foldl_cons, List.foldl_cons]
    exact ih (h.step p.1 p.2.1 p.2.2).1

theorem numericStep_pointwise {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (hCore : CoreInv st)
    (hUnique : st.transient.eligible.toList.Nodup)
    (features : SwiftTd.ActiveSet dim) (reward : Binary32) :
    let v := st.linearPrediction features
    let delta := (reward.add (cfg.rule.gamma.mul v)).sub st.transient.vOld
    let decay := cfg.rule.gamma.mul cfg.lambda
    let mid := st.learnFirstLoop cfg delta st.transient.vDelta decay
    let rate := Binary32.sumFrom .zero (features.indices.map fun idx => (mid.beta.get idx).alpha)
    let overshoot := cfg.eta.less rate
    let e := if overshoot then rate else cfg.eta
    let t := Binary32.sumFrom .zero
      (features.indices.map fun idx => (mid.transient.z.get idx).value)
    let out := (st.step cfg features reward).1
    out.rails = st.rails ∧
    out.transient.vOld = v ∧
    out.transient.vDelta = Binary32.sumFrom .zero
      (features.indices.map fun idx => (mid.transient.deltaWeight.get idx).value) ∧
    out.transient.eligible.toList.Nodup ∧
    (∀ idx, idx ∈ out.transient.eligible ↔
      (idx ∈ st.transient.eligible ∧
        (st.firstLoopElement idx delta st.transient.vDelta decay).2 = false) ∨
      idx ∈ features.indices) ∧
    (∀ idx, idx ∉ st.transient.eligible → out.weights.get idx = st.weights.get idx) ∧
    (∀ idx, idx ∈ st.transient.eligible →
      out.weights.get idx =
        (st.firstLoopElement idx delta st.transient.vDelta decay).1.weights.get idx) ∧
    (∀ idx, idx ∉ features.indices →
      (out.beta.get idx).value = (mid.beta.get idx).value ∧
      registers out idx = registers mid idx) ∧
    (∀ idx, idx ∈ features.indices →
      let step1 := (NumericState.secondLoopElement cfg overshoot e t mid .zero idx).1
      (out.beta.get idx).value = (step1.beta.get idx).value ∧
      registers out idx = registers step1 idx) := by
  dsimp only
  set v := st.linearPrediction features
  set delta := (reward.add (cfg.rule.gamma.mul v)).sub st.transient.vOld
  set decay := cfg.rule.gamma.mul cfg.lambda
  set mid := st.learnFirstLoop cfg delta st.transient.vDelta decay
  have hFirst := firstLoop_pointwise st hUnique delta st.transient.vDelta decay
  have hSecond := secondLoop_pointwise mid features .zero
  have hMidCore : CoreInv mid := first_loop_core st delta st.transient.vDelta decay hCore
  have hMidReady : Ready mid := first_loop_ready st delta st.transient.vDelta decay hUnique hCore.2
  have hStepDef := NumericState.step_def cfg st features reward
  rw [hStepDef]
  dsimp only
  refine ⟨hSecond.2.1.trans hFirst.1, rfl, hSecond.1,
    second_loop_unique mid features .zero hMidReady, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx
    change idx ∈ (mid.learnSecondLoop cfg features .zero).1.transient.eligible ↔ _
    rw [← Array.mem_toList_iff, hSecond.2.2.2.2.1, List.mem_append, Array.mem_toList_iff,
      List.mem_filter]
    constructor
    · rintro (hIn | ⟨hAct, _⟩)
      · exact Or.inl ((hFirst.2.2.2.2.1 idx).mp hIn)
      · exact Or.inr hAct
    · rintro (hKeep | hAct)
      · exact Or.inl ((hFirst.2.2.2.2.1 idx).mpr hKeep)
      · by_cases hZ : (mid.transient.z.get idx).value.isZero = true
        · exact Or.inr ⟨hAct, hZ⟩
        · left
          by_contra hOut
          have hZero := registers_zero_trace mid idx (hMidCore.1 idx hOut)
          rw [hZero] at hZ
          exact hZ rfl
  · intro idx hOut
    change ((mid.learnSecondLoop cfg features .zero).1.weights.get idx) = st.weights.get idx
    rw [second_loop_weights]
    exact (hFirst.2.2.2.2.2.1 idx hOut).1
  · intro idx hIn
    change ((mid.learnSecondLoop cfg features .zero).1.weights.get idx) = _
    rw [second_loop_weights]
    exact (hFirst.2.2.2.2.2.2 idx hIn).1
  · intro idx hOut
    exact ⟨(hSecond.2.2.2.2.2.1 idx hOut).2.1, (hSecond.2.2.2.2.2.1 idx hOut).2.2⟩
  · intro idx hIn
    exact ⟨(hSecond.2.2.2.2.2.2 idx hIn).2.1, (hSecond.2.2.2.2.2.2 idx hIn).2.2⟩

theorem controllerStep_pointwise {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    (controller : Features.Controller cfg dim actions)
    (hRestart : controller.restartPending = false)
    (features : SwiftTd.ActiveSet dim) (action : Features.Action actions) (reward : Binary32) :
    let v := (controller.predictAll features).get action
    let delta := (reward.add (cfg.rule.gamma.mul v)).sub controller.vOld
    let decay := cfg.rule.gamma.mul cfg.lambda
    let mid : Fin actions → NumericState cfg dim := fun row =>
      (controller.learners.get row).state.learnFirstLoop cfg delta controller.vDelta decay
    let next := (controller.step features action reward).1
    next.vOld = v ∧
    next.restartPending = false ∧
    next.vDelta = Binary32.sumFrom .zero
      (features.indices.map fun idx => ((mid action).transient.deltaWeight.get idx).value) ∧
    (∀ row : Fin actions,
      let st := (controller.learners.get row).state
      let out := (next.learners.get row).state
      out.rails = st.rails ∧
      (∀ idx, idx ∈ out.transient.eligible ↔
        (idx ∈ st.transient.eligible ∧
          (st.firstLoopElement idx delta controller.vDelta decay).2 = false) ∨
        (action = row ∧ idx ∈ features.indices)) ∧
      (∀ idx, idx ∉ st.transient.eligible → out.weights.get idx = st.weights.get idx) ∧
      (∀ idx, idx ∈ st.transient.eligible →
        out.weights.get idx =
          (st.firstLoopElement idx delta controller.vDelta decay).1.weights.get idx)) := by
  dsimp only
  set v := (controller.predictAll features).get action
  set delta := (reward.add (cfg.rule.gamma.mul v)).sub controller.vOld
  set decay := cfg.rule.gamma.mul cfg.lambda
  have hStepEq := step_eq controller features action reward
  have hCredit : ∀ row : Fin actions,
      ((controller.learners.get row).credit delta controller.vDelta decay
        controller.restartPending).val.state =
      (controller.learners.get row).state.learnFirstLoop cfg delta controller.vDelta decay := by
    intro row
    rw [credit_state, hRestart]
    rfl
  have hLags := creditStep_lags controller features action v delta decay
  have hSecAct := secondLoop_pointwise
    ((controller.learners.get action).state.learnFirstLoop cfg delta controller.vDelta decay)
    features .zero
  rw [hStepEq]
  refine ⟨hLags.1, hLags.2.2, ?_, fun row => ?_⟩
  · rw [hLags.2.1, hCredit action]
    exact hSecAct.1
  · rw [creditStep_row, hCredit row]
    set st := (controller.learners.get row).state
    set mid := st.learnFirstLoop cfg delta controller.vDelta decay
    have hUnique : st.transient.eligible.toList.Nodup := row_unique controller row
    have hCore : CoreInv st := (CurrentControl.controller_schedule controller row).1
    have hFirst := firstLoop_pointwise st hUnique delta controller.vDelta decay
    have hMidCore : CoreInv mid := first_loop_core st delta controller.vDelta decay hCore
    split
    · rename_i hAct
      subst hAct
      have hSecond := secondLoop_pointwise mid features .zero
      refine ⟨hSecond.2.1.trans hFirst.1, ?_, ?_, ?_⟩
      · intro idx
        rw [← Array.mem_toList_iff, hSecond.2.2.2.2.1, List.mem_append, Array.mem_toList_iff,
          List.mem_filter]
        constructor
        · rintro (hIn | ⟨hMem, _⟩)
          · exact Or.inl ((hFirst.2.2.2.2.1 idx).mp hIn)
          · exact Or.inr ⟨rfl, hMem⟩
        · rintro (hKeep | ⟨_, hMem⟩)
          · exact Or.inl ((hFirst.2.2.2.2.1 idx).mpr hKeep)
          · by_cases hZ : (mid.transient.z.get idx).value.isZero = true
            · exact Or.inr ⟨hMem, hZ⟩
            · left
              by_contra hOut
              have hZero := registers_zero_trace mid idx (hMidCore.1 idx hOut)
              rw [hZero] at hZ
              exact hZ rfl
      · intro idx hOut
        rw [second_loop_weights]
        exact (hFirst.2.2.2.2.2.1 idx hOut).1
      · intro idx hIn
        rw [second_loop_weights]
        exact (hFirst.2.2.2.2.2.2 idx hIn).1
    · rename_i hNe
      refine ⟨hFirst.1, ?_, ?_, ?_⟩
      · intro idx
        rw [hFirst.2.2.2.2.1 idx]
        simp [hNe]
      · intro idx hOut
        exact (hFirst.2.2.2.2.2.1 idx hOut).1
      · intro idx hIn
        exact (hFirst.2.2.2.2.2.2 idx hIn).1

theorem controllerStep_row_action {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    (controller : Features.Controller cfg dim actions)
    (hRestart : controller.restartPending = false)
    (features : SwiftTd.ActiveSet dim) (action : Features.Action actions) (reward : Binary32) :
    let v := (controller.predictAll features).get action
    let delta := (reward.add (cfg.rule.gamma.mul v)).sub controller.vOld
    let decay := cfg.rule.gamma.mul cfg.lambda
    let mid := (controller.learners.get action).state.learnFirstLoop
      cfg delta controller.vDelta decay
    (((controller.step features action reward).1.learners.get action).state) =
      (mid.learnSecondLoop cfg features .zero).1 := by
  dsimp only
  rw [step_eq, creditStep_row, ite_eq_left rfl, credit_state, hRestart]
  rfl

theorem controllerStep_row_other {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    (controller : Features.Controller cfg dim actions)
    (hRestart : controller.restartPending = false)
    (features : SwiftTd.ActiveSet dim) (action row : Features.Action actions) (hNe : action ≠ row)
    (reward : Binary32) :
    let v := (controller.predictAll features).get action
    let delta := (reward.add (cfg.rule.gamma.mul v)).sub controller.vOld
    let decay := cfg.rule.gamma.mul cfg.lambda
    (((controller.step features action reward).1.learners.get row).state) =
      (controller.learners.get row).state.learnFirstLoop cfg delta controller.vDelta decay := by
  dsimp only
  rw [step_eq, creditStep_row, ite_eq_right hNe, credit_state, hRestart]
  rfl

end AcornVerif.CurrentLearnerStep
