module

public import AcornPrimitives.Lifetime
public import AcornVerif.CurrentLearnerArithmetic
public import AcornVerif.CurrentConstants
public import AcornVerif.CurrentAgreement

@[expose] public section

namespace AcornVerif.AgreementReturn
open Acorn
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat
open AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
open AcornVerif.CurrentLearnerArithmetic

private theorem q_pow10 : (2 : ℚ) ^ (10 : Int) = 1024 := by decide +kernel
private theorem q_pow11 : (2 : ℚ) ^ (11 : Int) = 2048 := by decide +kernel
private theorem q_add_err :
    (2 : ℚ) ^ max ((10 : Int) + 1 - Format.binary32.mantissaBits) Format.binary32.minExponent / 2 =
      1 / 16384 := by decide +kernel
private theorem q_mul_err :
    (2 : ℚ) ^ max ((1 : Int) + 1 - Format.binary32.mantissaBits) Format.binary32.minExponent / 2 =
      1 / 8388608 := by decide +kernel

theorem return_fits (value : UnpackedFloat) (exactValue : ℚ)
    (normal : ModelNormalized Format.binary32 value) (bound : |exactValue| ≤ 1024)
    (error : |unpackedValue value - exactValue| ≤ 1) : ModelFits Format.binary32 value := by
  apply model_fits_of_value_bound Format.binary32 value
    (model_normalized_finite _ _ normal) 11 (by decide)
  have triangle := abs_add_le (unpackedValue value - exactValue) exactValue
  rw [sub_add_cancel] at triangle
  rw [q_pow11]
  exact triangle.trans ((add_le_add error bound).trans (by decide +kernel))

theorem return_add (left right : Binary32) (hl : left.Finite) (hr : right.Finite)
    (bound : |numerical32 left + numerical32 right| ≤ 1024) :
    (left.add right).Finite ∧
      |numerical32 (left.add right) - (numerical32 left + numerical32 right)| ≤ 1/16384 := by
  have ln := (model_unpack_format Format.binary32 (by decide) left.bits.toBitVec
    ((model_decoded32_finite left).mpr hl)).1
  have rn := (model_unpack_format Format.binary32 (by decide) right.bits.toBitVec
    ((model_decoded32_finite right).mpr hr)).1
  have operation := model_add_dyadic_local Format.binary32 (decoded32 left) (decoded32 right)
    ln rn 10 (q_pow10.symm ▸ bound)
  have error : |unpackedValue (UnpackedFloat.add Format.binary32
      (decoded32 left) (decoded32 right)) - (numerical32 left + numerical32 right)| ≤
      1/16384 :=
    q_add_err ▸ operation.2
  have decoded := model_add32_decoded left right hl hr operation.1
    (return_fits _ _ operation.1 bound (error.trans (by decide +kernel)))
  refine ⟨(model_decoded32_finite _).mp (decoded ▸ model_normalized_finite _ _ operation.1), ?_⟩
  change |unpackedValue (decoded32 (left.add right)) - _| ≤ _
  rw [decoded]
  exact error

theorem return_mul (left right : Binary32) (hl : left.Finite) (hr : right.Finite)
    (bound : |numerical32 left * numerical32 right| ≤ 2) :
    (left.mul right).Finite ∧
      |numerical32 (left.mul right) - numerical32 left * numerical32 right| ≤ 1/8388608 := by
  have ln := (model_unpack_format Format.binary32 (by decide) left.bits.toBitVec
    ((model_decoded32_finite left).mpr hl)).1
  have rn := (model_unpack_format Format.binary32 (by decide) right.bits.toBitVec
    ((model_decoded32_finite right).mpr hr)).1
  have operation := model_mul_dyadic_local Format.binary32 (decoded32 left) (decoded32 right)
    ln rn 1 (by rw [zpow_one]; exact bound)
  have error : |unpackedValue (UnpackedFloat.mul Format.binary32
      (decoded32 left) (decoded32 right)) - numerical32 left * numerical32 right| ≤
      1/8388608 :=
    q_mul_err ▸ operation.2
  have decoded := mul32_decoded left right hl hr operation.1
    (return_fits _ _ operation.1 (bound.trans (by decide +kernel))
      (error.trans (by decide +kernel)))
  refine ⟨(model_decoded32_finite _).mp (decoded ▸ model_normalized_finite _ _ operation.1), ?_⟩
  change |unpackedValue (decoded32 (left.mul right)) - _| ≤ _
  rw [decoded]
  exact error

def returnRadius (steps : Nat) : ℚ :=
  steps / 16384 + (steps : ℚ) * (steps + 1) / (2 * 8388608)

theorem returnRadius_succ (steps : Nat) :
    returnRadius (steps + 1) = returnRadius steps + 1/16384 + ((steps : ℚ) + 1)/8388608 := by
  unfold returnRadius
  have hNum : ((steps : ℚ) + 1) * ((steps : ℚ) + 1 + 1) / (2 * 8388608) =
      (steps : ℚ) * ((steps : ℚ) + 1) / (2 * 8388608) + ((steps : ℚ) + 1) / 8388608 := by
    have h : ((steps : ℚ) + 1) * ((steps : ℚ) + 1 + 1) =
        (steps : ℚ) * ((steps : ℚ) + 1) + 2 * ((steps : ℚ) + 1) := by
      rw [mul_add, add_mul, one_mul, mul_one, two_mul, add_assoc]
    rw [h, add_div, mul_div_mul_left _ _ two_ne_zero]
  rw [Nat.cast_add, Nat.cast_one, add_div, hNum]
  simp only [add_assoc]
  rw [add_left_comm (1 / 16384 : ℚ)]

theorem returnRadius_small (steps : Nat) (bounded : steps ≤ Acorn.FeatureConstants.maxSettlement) :
    0 ≤ returnRadius steps ∧ returnRadius steps < 1 ∧ (steps : ℚ)/8388608 < 1 := by
  have bound : (steps : ℚ) ≤ 600 := Nat.cast_le.mpr bounded
  have nonnegative : (0 : ℚ) ≤ steps := Nat.cast_nonneg _
  unfold returnRadius
  refine ⟨add_nonneg (div_nonneg nonnegative (by decide +kernel))
      (div_nonneg (mul_nonneg nonnegative (add_nonneg nonnegative zero_le_one))
        (by decide +kernel)), ?_, ?_⟩
  · have h1 : (steps : ℚ) / 16384 ≤ 600 / 16384 :=
      div_le_div_of_nonneg_right bound (by decide +kernel)
    have h2 : (steps : ℚ) * ((steps : ℚ) + 1) / (2 * 8388608) ≤ 600 * 601 / (2 * 8388608) :=
      div_le_div_of_nonneg_right
        (mul_le_mul bound
          ((add_le_add bound le_rfl).trans (by decide +kernel : (600 : ℚ) + 1 ≤ 601))
          (add_nonneg nonnegative zero_le_one) (by decide +kernel))
        (by decide +kernel)
    exact lt_of_le_of_lt (add_le_add h1 h2) (by decide +kernel)
  · exact lt_of_le_of_lt (div_le_div_of_nonneg_right bound (by decide +kernel)) (by decide +kernel)

theorem geometric_domain (discount : Discount) :
    discount.gamma.Finite ∧ 0 ≤ numerical32 discount.gamma ∧ numerical32 discount.gamma < 1 ∧
    1 / (1 - numerical32 discount.gamma) ≤ 101 ∧ 9 < numerical32 discount.horizon ∧
    1 / (1 - numerical32 discount.gamma) ≤ numerical32 discount.horizon + 1/131072 := by
  have values := AcornVerif.CurrentConstants.discount_values discount
  have finite : discount.gamma.Finite := by cases discount <;> decide
  refine ⟨finite, ?_⟩
  cases discount <;>
    obtain ⟨gamma, horizon⟩ := Prod.mk.inj values <;>
    rw [gamma, horizon] <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩

def IdealBound (gamma returned power : ℚ) : Prop :=
  0 ≤ returned ∧ 0 ≤ power ∧ power ≤ 1 ∧
    returned + power / (1 - gamma) ≤ 1 / (1 - gamma)

theorem ideal_step (gamma returned power cumulant : ℚ)
    (gammaLower : 0 ≤ gamma) (gammaUpper : gamma < 1)
    (prior : IdealBound gamma returned power) (signal : 0 ≤ cumulant ∧ cumulant ≤ 1) :
    IdealBound gamma (returned + power * cumulant) (power * gamma) := by
  have denominator : 0 < 1 - gamma := sub_pos.mpr gammaUpper
  refine ⟨add_nonneg prior.1 (mul_nonneg prior.2.1 signal.1),
    mul_nonneg prior.2.1 gammaLower,
    (mul_le_mul prior.2.2.1 gammaUpper.le gammaLower zero_le_one).trans (by rw [mul_one]), ?_⟩
  have hStep : power * cumulant + power * gamma / (1 - gamma) ≤ power / (1 - gamma) := by
    have h1 : power * cumulant ≤ power * (1 - gamma) / (1 - gamma) := by
      rw [mul_div_cancel_right₀ _ denominator.ne']
      exact (mul_le_mul_of_nonneg_left signal.2 prior.2.1).trans (mul_one power).le
    have h2 : power * (1 - gamma) / (1 - gamma) + power * gamma / (1 - gamma) =
        power / (1 - gamma) := by
      rw [← add_div, mul_sub, mul_one, sub_add_cancel]
    exact (add_le_add h1 le_rfl).trans h2.le
  rw [add_assoc]
  exact (add_le_add le_rfl hStep).trans prior.2.2.2

theorem ideal_return_bound (gamma returned power : ℚ) (gammaUpper : gamma < 1)
    (prior : IdealBound gamma returned power) : returned ≤ 1 / (1 - gamma) :=
  (le_add_of_nonneg_right (div_nonneg prior.2.1 (sub_pos.mpr gammaUpper).le)).trans prior.2.2.2

theorem tracked_mul (word signal : Binary32) (expected budget : ℚ)
    (wordFinite : word.Finite) (signalFinite : signal.Finite)
    (expectedBounds : 0 ≤ expected ∧ expected ≤ 1)
    (signalBounds : 0 ≤ numerical32 signal ∧ numerical32 signal ≤ 1)
    (budgetSmall : budget < 1) (tracked : |numerical32 word - expected| ≤ budget) :
    (word.mul signal).Finite ∧
      |numerical32 (word.mul signal) - expected * numerical32 signal| ≤ budget + 1/8388608 := by
  have wordAbs : |numerical32 word| ≤ 2 := by
    have ht := abs_add_le (numerical32 word - expected) expected
    rw [sub_add_cancel, abs_of_nonneg expectedBounds.1] at ht
    exact ht.trans ((add_le_add tracked expectedBounds.2).trans
      ((add_le_add budgetSmall.le le_rfl).trans (by decide +kernel)))
  have signalAbs : |numerical32 signal| ≤ 1 := by
    rw [abs_of_nonneg signalBounds.1]
    exact signalBounds.2
  have product : |numerical32 word * numerical32 signal| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left signalAbs (abs_nonneg _)).trans
      (by rw [mul_one]; exact wordAbs)
  have operation := return_mul word signal wordFinite signalFinite product
  refine ⟨operation.1, ?_⟩
  have hId : numerical32 (word.mul signal) - expected * numerical32 signal =
      (numerical32 (word.mul signal) - numerical32 word * numerical32 signal) +
        (numerical32 word - expected) * numerical32 signal := by
    rw [sub_mul, sub_add_sub_cancel]
  rw [hId, add_comm budget]
  refine (abs_add_le _ _).trans (add_le_add operation.2 ?_)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left signalAbs (abs_nonneg _)).trans (by rw [mul_one]; exact tracked)

def Tracks {discount : Discount} (sample : Lifetime.PendingPrediction discount)
    (steps : Nat) (returned power : ℚ) : Prop :=
  sample.returnSum.Finite ∧ sample.discountPower.Finite ∧ sample.age.val = steps ∧
    |numerical32 sample.returnSum - returned| ≤ returnRadius steps ∧
    |numerical32 sample.discountPower - power| ≤ (steps : ℚ)/8388608

theorem initial_tracks (discount : Discount) (clock : UInt64) (prediction : Prediction discount) :
    Tracks (Lifetime.PendingPrediction.initial clock prediction) 0 0 1 := by
  simp only [Tracks, Lifetime.PendingPrediction.initial]
  refine ⟨by decide, by decide, trivial, ?_, ?_⟩
  · change |(0 : ℚ) - 0| ≤ returnRadius 0
    decide +kernel
  · change |((1 : ℚ) * 8388608 * 2^(-23 : Int)) - 1| ≤ 0/8388608
    decide +kernel

theorem advance_tracks {discount : Discount} (sample : Lifetime.PendingPrediction discount)
    (steps : Nat) (returned power : ℚ) (cumulant : Binary32)
    (stepsBound : steps < Acorn.FeatureConstants.maxSettlement)
    (prior : Tracks sample steps returned power)
    (ideal : IdealBound (numerical32 discount.gamma) returned power)
    (cumulantFinite : cumulant.Finite)
    (signal : 0 ≤ numerical32 cumulant ∧ numerical32 cumulant ≤ 1) :
    Tracks (sample.advance cumulant) (steps + 1)
      (returned + power * numerical32 cumulant) (power * numerical32 discount.gamma) := by
  have domain := geometric_domain discount
  have radii := returnRadius_small steps stepsBound.le
  have product := tracked_mul sample.discountPower cumulant power ((steps : ℚ)/8388608)
    prior.2.1 cumulantFinite ⟨ideal.2.1, ideal.2.2.1⟩ signal radii.2.2 prior.2.2.2.2
  have nextPower := tracked_mul sample.discountPower discount.gamma power ((steps : ℚ)/8388608)
    prior.2.1 domain.1 ⟨ideal.2.1, ideal.2.2.1⟩ ⟨domain.2.1, domain.2.2.1.le⟩
    radii.2.2 prior.2.2.2.2
  have returnedBound := le_trans (ideal_return_bound _ _ _ domain.2.2.1 ideal) domain.2.2.2.1
  have idealProduct : 0 ≤ power * numerical32 cumulant ∧ power * numerical32 cumulant ≤ 1 :=
    ⟨mul_nonneg ideal.2.1 signal.1,
      (mul_le_mul ideal.2.2.1 signal.2 signal.1 zero_le_one).trans (by rw [mul_one])⟩
  have retAbs : |numerical32 sample.returnSum| ≤ 102 := by
    have ht := abs_add_le (numerical32 sample.returnSum - returned) returned
    rw [sub_add_cancel, abs_of_nonneg ideal.1] at ht
    exact ht.trans ((add_le_add (prior.2.2.2.1.trans radii.2.1.le) returnedBound).trans
      (by decide +kernel))
  have prodAbs : |numerical32 (sample.discountPower.mul cumulant)| ≤ 3 := by
    have ht := abs_add_le
      (numerical32 (sample.discountPower.mul cumulant) - power * numerical32 cumulant)
      (power * numerical32 cumulant)
    rw [sub_add_cancel, abs_of_nonneg idealProduct.1] at ht
    exact ht.trans
      ((add_le_add
          (product.2.trans (add_le_add radii.2.2.le (by decide +kernel : (1 / 8388608 : ℚ) ≤ 1)))
          idealProduct.2).trans (by decide +kernel))
  have magnitude :
      |numerical32 sample.returnSum + numerical32 (sample.discountPower.mul cumulant)| ≤ 1024 :=
    (abs_add_le _ _).trans ((add_le_add retAbs prodAbs).trans (by decide +kernel))
  have addition := return_add sample.returnSum (sample.discountPower.mul cumulant)
    prior.1 product.1 magnitude
  refine ⟨addition.1, nextPower.1, ?_, ?_, ?_⟩
  · simp only [Lifetime.PendingPrediction.advance]
    rw [prior.2.2.1, Nat.min_eq_left (Nat.succ_le_of_lt stepsBound)]
  · change |numerical32 (sample.returnSum.add (sample.discountPower.mul cumulant)) - _| ≤ _
    rw [returnRadius_succ]
    have hId : numerical32 (sample.returnSum.add (sample.discountPower.mul cumulant)) -
        (returned + power * numerical32 cumulant) =
        (numerical32 (sample.returnSum.add (sample.discountPower.mul cumulant)) -
          (numerical32 sample.returnSum + numerical32 (sample.discountPower.mul cumulant))) +
        ((numerical32 sample.returnSum - returned) +
          (numerical32 (sample.discountPower.mul cumulant) - power * numerical32 cumulant)) := by
      rw [← add_sub_add_comm, sub_add_sub_cancel]
    rw [hId]
    have hBound :
        1 / 16384 + (returnRadius steps + ((steps : ℚ) / 8388608 + 1 / 8388608)) =
        returnRadius steps + 1 / 16384 + ((steps : ℚ) + 1) / 8388608 := by
      rw [← add_div, ← add_assoc, add_comm (1 / 16384 : ℚ)]
    exact ((abs_add_le _ _).trans (add_le_add addition.2
      ((abs_add_le _ _).trans (add_le_add prior.2.2.2.1 product.2)))).trans hBound.le
  · change |numerical32 (sample.discountPower.mul discount.gamma) - _| ≤ _
    rw [Nat.cast_add, Nat.cast_one, add_div]
    exact nextPower.2

theorem envelope_twice (discount : Discount) :
    (Agreement.errorEnvelope discount).Finite ∧
    numerical32 (Agreement.errorEnvelope discount) = 2 * numerical32 discount.horizon := by
  constructor
  · cases discount <;> decide
  · cases discount with
    | g90 =>
      change (1 : ℚ) * 10485758 * 2^(-19 : Int) = 2 * ((1 : ℚ) * 10485758 * 2^(-20 : Int))
      decide +kernel
    | g95 =>
      change (1 : ℚ) * 10485758 * 2^(-18 : Int) = 2 * ((1 : ℚ) * 10485758 * 2^(-19 : Int))
      decide +kernel
    | g99 =>
      change (1 : ℚ) * 13107213 * 2^(-16 : Int) = 2 * ((1 : ℚ) * 13107213 * 2^(-17 : Int))
      decide +kernel

theorem admitted_error_bound {discount : Discount} (sample : Lifetime.PendingPrediction discount)
    (steps : Nat) (returned power : ℚ)
    (stepsBound : steps ≤ Acorn.FeatureConstants.maxSettlement)
    (tracked : Tracks sample steps returned power)
    (ideal : IdealBound (numerical32 discount.gamma) returned power) :
    |numerical32 sample.prediction.value - numerical32 sample.returnSum| ≤
      numerical32 (Agreement.errorEnvelope discount) := by
  have domain := geometric_domain discount
  have radius := returnRadius_small steps stepsBound
  have exactBound := ideal_return_bound _ _ _ domain.2.2.1 ideal
  have forecast := sample.prediction.legal
  have lower := (AcornVerif.CurrentOrder.numerical32_order Binary32.zero sample.prediction.value
    (by decide) forecast.1).mpr forecast.2.1
  have upper := (AcornVerif.CurrentOrder.numerical32_order sample.prediction.value discount.horizon
    forecast.1 discount.predictionRange.upperFinite).mpr forecast.2.2
  have zero : numerical32 Binary32.zero = 0 := by decide
  rw [zero] at lower
  have error := abs_le.mp tracked.2.2.2.1
  have retLo : -1 < numerical32 sample.returnSum := by
    have h1 : returned - returnRadius steps ≤ numerical32 sample.returnSum := by
      rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp error.1
    have h2 : -1 < -returnRadius steps := neg_lt_neg radius.2.1
    have h3 : -returnRadius steps ≤ returned - returnRadius steps := by
      rw [← zero_sub]; exact sub_le_sub_right ideal.1 _
    exact lt_of_lt_of_le h2 (h3.trans h1)
  have retHi : numerical32 sample.returnSum < numerical32 discount.horizon + 2 := by
    have h1 : numerical32 sample.returnSum ≤ returned + returnRadius steps := by
      rw [add_comm]; exact sub_le_iff_le_add.mp error.2
    have h2 : returned + returnRadius steps <
        (numerical32 discount.horizon + 1 / 131072) + 1 :=
      add_lt_add_of_le_of_lt (exactBound.trans domain.2.2.2.2.2) radius.2.1
    have h3 : (numerical32 discount.horizon + 1 / 131072) + 1 ≤
        numerical32 discount.horizon + 2 := by
      rw [add_assoc]
      exact add_le_add le_rfl (by decide +kernel)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  rw [(envelope_twice discount).2, abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : -(2 * numerical32 discount.horizon) ≤ -(numerical32 discount.horizon + 2) := by
      rw [neg_le_neg_iff, two_mul]
      exact add_le_add le_rfl ((by decide +kernel : (2 : ℚ) ≤ 9).trans domain.2.2.2.2.1.le)
    have h2 : -(numerical32 discount.horizon + 2) ≤
        numerical32 sample.prediction.value - numerical32 sample.returnSum := by
      rw [← zero_sub]
      exact sub_le_sub lower retHi.le
    exact h1.trans h2
  · have h1 : numerical32 sample.prediction.value - numerical32 sample.returnSum ≤
        numerical32 discount.horizon + 1 := by
      rw [sub_eq_add_neg]
      exact add_le_add upper (neg_le.mpr retLo.le)
    have h2 : numerical32 discount.horizon + 1 ≤ 2 * numerical32 discount.horizon := by
      rw [two_mul]
      exact add_le_add le_rfl ((by decide +kernel : (1 : ℚ) ≤ 9).trans domain.2.2.2.2.1.le)
    exact h1.trans h2

def referenceAdvance (discount : Discount) (state : ℚ × ℚ) (cumulant : Binary32) : ℚ × ℚ :=
  (state.1 + state.2 * numerical32 cumulant, state.2 * numerical32 discount.gamma)

theorem fold_tracks {discount : Discount} (inputs : List Binary32)
    (sample : Lifetime.PendingPrediction discount) (steps : Nat) (returned power : ℚ)
    (room : steps + inputs.length ≤ Acorn.FeatureConstants.maxSettlement)
    (signals : ∀ word ∈ inputs, word.Finite ∧ 0 ≤ numerical32 word ∧ numerical32 word ≤ 1)
    (tracked : Tracks sample steps returned power)
    (ideal : IdealBound (numerical32 discount.gamma) returned power) :
    let actual := inputs.foldl Lifetime.PendingPrediction.advance sample
    let reference := inputs.foldl (referenceAdvance discount) (returned, power)
    Tracks actual (steps + inputs.length) reference.1 reference.2 ∧
      IdealBound (numerical32 discount.gamma) reference.1 reference.2 := by
  induction inputs generalizing sample steps returned power with
  | nil => exact ⟨tracked, ideal⟩
  | cons word tail ih =>
    have signal := signals word List.mem_cons_self
    have stepRoom : steps < Acorn.FeatureConstants.maxSettlement := by
      rw [List.length_cons] at room
      omega
    have next := advance_tracks sample steps returned power word stepRoom tracked ideal
      signal.1 signal.2
    have domain := geometric_domain discount
    have nextIdeal := ideal_step (numerical32 discount.gamma) returned power (numerical32 word)
      domain.2.1 domain.2.2.1 ideal signal.2
    have rest := ih (sample.advance word) (steps + 1) (returned + power * numerical32 word)
      (power * numerical32 discount.gamma) (by rw [List.length_cons] at room; omega)
      (fun value member => signals value (List.mem_cons_of_mem _ member)) next nextIdeal
    simpa only [List.foldl_cons, referenceAdvance, List.length_cons,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using rest

theorem captured_return_bound (discount : Discount) (clock : UInt64)
    (prediction : Prediction discount) (inputs : List Binary32)
    (room : inputs.length ≤ Acorn.FeatureConstants.maxSettlement)
    (signals : ∀ word ∈ inputs, word.Finite ∧ 0 ≤ numerical32 word ∧ numerical32 word ≤ 1) :
    let sample := inputs.foldl Lifetime.PendingPrediction.advance
      (Lifetime.PendingPrediction.initial clock prediction)
    sample.returnSum.Finite ∧
      |numerical32 sample.prediction.value - numerical32 sample.returnSum| ≤
        numerical32 (Agreement.errorEnvelope discount) := by
  have hRoom0 : 0 + inputs.length ≤ Acorn.FeatureConstants.maxSettlement := by
    rw [Nat.zero_add]; exact room
  have hIdeal0 : IdealBound (numerical32 discount.gamma) 0 1 :=
    ⟨le_rfl, zero_le_one, le_rfl, by rw [zero_add]⟩
  have tracked := fold_tracks inputs (Lifetime.PendingPrediction.initial clock prediction) 0 0 1
    hRoom0 signals (initial_tracks discount clock prediction) hIdeal0
  rw [Nat.zero_add] at tracked
  exact ⟨tracked.1.1, admitted_error_bound _ _ _ _ room tracked.1 tracked.2⟩

theorem reference_formula (discount : Discount) (stream : Nat → Binary32) (count : Nat) :
    ((List.range count).map stream).foldl (referenceAdvance discount) (0, 1) =
      (∑ i ∈ Finset.range count, numerical32 discount.gamma ^ i * numerical32 (stream i),
        numerical32 discount.gamma ^ count) := by
  induction count with
  | zero => simp only [List.range_zero, List.map_nil, List.foldl_nil, Finset.range_zero,
      Finset.sum_empty, pow_zero]
  | succ count ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, ih, referenceAdvance,
      Finset.sum_range_succ, pow_succ]

theorem captured_admission (discount : Discount) (clock : UInt64)
    (prediction : Prediction discount) (inputs : List Binary32)
    (room : inputs.length ≤ Acorn.FeatureConstants.maxSettlement)
    (signals : ∀ word ∈ inputs, word.Finite ∧ 0 ≤ numerical32 word ∧ numerical32 word ≤ 1) :
    let sample := inputs.foldl Lifetime.PendingPrediction.advance
      (Lifetime.PendingPrediction.initial clock prediction)
    (Agreement.admitSquared (Agreement.envelopeUnits discount)
      sample.prediction.value sample.returnSum).isSome = true := by
  have bound := captured_return_bound discount clock prediction inputs room signals
  exact AcornVerif.CurrentAgreement.admitSquared_available _ _ _
    (inputs.foldl Lifetime.PendingPrediction.advance
      (Lifetime.PendingPrediction.initial clock prediction)).prediction.legal.1
    bound.1 (envelope_twice discount).1 (bound.2.trans (le_abs_self _))

end AcornVerif.AgreementReturn
