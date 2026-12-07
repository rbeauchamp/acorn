module

public import AcornVerif.CurrentModelArithmetic
public import AcornVerif.CurrentModels
public import AcornVerif.CurrentRetirementRounding

@[expose] public section

open Acorn
open Float.Model (Format UnpackedFloat totalExponent)
open Float.Model.UnpackedFloat
open AcornVerif.CurrentArithmetic AcornVerif.CurrentPower
namespace AcornVerif.CurrentBackupBounds

private theorem fmt32_exp : 1 < Format.binary32.exponentBits :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

private theorem b32_zero_fin : Binary32.zero.Finite :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

private theorem b32_one_fin : Binary32.one.Finite :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

private theorem b32_128_fin : (Binary32.mk 0x43000000).Finite :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

private theorem b32_256_fin : (Binary32.mk 0x43800000).Finite :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

private theorem b32_zero_num : numerical32 Binary32.zero = 0 := rfl

private theorem q_b32_pow_eq (m n v : Nat) (h : m = v * 2 ^ n) :
    (1 : ℚ) * (m : ℚ) * (2 : ℚ) ^ (-(n : Int)) = (v : ℚ) := by
  rw [one_mul, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    div_eq_iff (pow_ne_zero n two_ne_zero), ← Nat.cast_ofNat, ← Nat.cast_pow,
    ← Nat.cast_mul, h]

private theorem b32_one_num : numerical32 Binary32.one = 1 :=
  q_b32_pow_eq 8388608 23 1 rfl

private theorem b32_128_num : numerical32 (Binary32.mk 0x43000000) = 128 :=
  q_b32_pow_eq 8388608 16 128 rfl

private theorem b32_256_num : numerical32 (Binary32.mk 0x43800000) = 256 :=
  q_b32_pow_eq 8388608 15 256 rfl

private theorem q_nat_le (a b : Nat) (h : Nat.ble a b = true) : (a : ℚ) ≤ (b : ℚ) :=
  Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_nat_add_le (a b c : Nat) (h : Nat.ble (a + b) c = true) :
    (a : ℚ) + (b : ℚ) ≤ (c : ℚ) := by
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_pow2_23 : (2 : ℚ) ^ (23 : Int) = ((8388608 : Nat) : ℚ) := by
  change (2 : ℚ) ^ ((23 : Nat) : Int) = _
  rw [zpow_natCast, ← Nat.cast_ofNat, ← Nat.cast_pow]; rfl

private theorem q_pow2_33 : (2 : ℚ) ^ (33 : Int) = 8589934592 := by
  change (2 : ℚ) ^ ((33 : Nat) : Int) = ((8589934592 : Nat) : ℚ)
  rw [zpow_natCast, ← Nat.cast_ofNat, ← Nat.cast_pow]; rfl

private theorem q_pow2_34 : (2 : ℚ) ^ (34 : Int) = 17179869184 := by
  change (2 : ℚ) ^ ((34 : Nat) : Int) = ((17179869184 : Nat) : ℚ)
  rw [zpow_natCast, ← Nat.cast_ofNat, ← Nat.cast_pow]; rfl

private theorem q_zpow_div2_le (n v : Nat) (h : Nat.ble (2 ^ n) (2 * v) = true) :
    (2 : ℚ) ^ (n : Int) / 2 ≤ (v : ℚ) := by
  rw [div_le_iff₀ zero_lt_two, zpow_natCast, mul_comm (v : ℚ) 2,
    ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_zpow_neg_div2_le_one (k : Nat) : (2 : ℚ) ^ (-(k : Int)) / 2 ≤ 1 := by
  refine (div_le_iff₀ zero_lt_two).mpr ?_
  rw [one_mul]
  have h1 := zpow_le_one_of_nonpos₀ (one_le_two : (1 : ℚ) ≤ 2)
    (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg k))
  exact le_trans h1 one_le_two

private theorem fits34_bound :
    ((34 : Int) + Format.binary32.exponentBias +
      Format.binary32.mantissaBitsWithoutImplicit).toNat + 1 <
      2 ^ Format.binary32.exponentBits :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

private theorem power_split_q {a b : Int} (h : a ≤ b) :
    (2 : ℚ) ^ b = (2 : ℚ) ^ (b - a).toNat * (2 : ℚ) ^ a := by
  rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
  congr 1
  omega

theorem nearest_upper (mantissa denominator upper : Nat) (positive : 0 < denominator)
    (bound : mantissa ≤ upper * denominator) :
    Rounding.nearestEven mantissa denominator ≤ upper := by
  have distance := (Rounding.nearestEven_distance mantissa denominator positive).2
  by_contra failure
  have greater : upper + 1 ≤ Rounding.nearestEven mantissa denominator := by omega
  have scaled := Nat.mul_le_mul_right denominator greater
  rw [Nat.add_mul, Nat.one_mul] at scaled
  omega

theorem dyadic_upper (mantissa upper : Nat) (exponent upperExponent : Int)
    (order : exponent ≤ upperExponent)
    (bound : (mantissa : ℚ) * 2 ^ exponent ≤ (upper : ℚ) * 2 ^ upperExponent) :
    mantissa ≤ upper * 2 ^ (upperExponent - exponent).toNat := by
  rw [power_split_q order, ← mul_assoc] at bound
  have reduced := (mul_le_mul_iff_left₀ (zpow_pos zero_lt_two exponent)).mp bound
  rw [← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul] at reduced
  exact Nat.cast_le.mp reduced

theorem round_grid_upper (mantissa upper : Nat) (exponent upperExponent : Int)
    (positive : 0 < mantissa) (upperPositive : 0 < upper)
    (normal : ModelNormalized Format.binary32 (.finite .positive upper upperExponent upperPositive))
    (targetOrder : exponent ≤ Format.binary32.targetExponent (totalExponent mantissa exponent))
    (bound : (mantissa : ℚ) * 2 ^ exponent ≤ (upper : ℚ) * 2 ^ upperExponent) :
    unpackedValue (roundWithAccuracy Format.binary32 .positive mantissa exponent .exact) ≤
      (upper : ℚ) * 2 ^ upperExponent := by
  let target := Format.binary32.targetExponent (totalExponent mantissa exponent)
  let shift := (target - exponent).toNat
  have shifted : exponent + shift = target := by dsimp [shift]; omega
  have totals := model_totalExponent_mono mantissa upper exponent upperExponent
    positive upperPositive bound
  have upperTarget := model_normalized_target Format.binary32 .positive upper upperExponent
    upperPositive normal
  have targetBound : target ≤ upperExponent := by
    rw [← upperTarget]
    dsimp [target, Format.targetExponent]
    omega
  have inputOrder := le_trans targetOrder targetBound
  have grid := dyadic_upper mantissa upper exponent upperExponent inputOrder bound
  have gap : (upperExponent - exponent).toNat =
      (upperExponent - target).toNat + shift := by dsimp [shift]; omega
  rw [gap, Nat.pow_add, ← Nat.mul_assoc] at grid
  have rounded := nearest_upper mantissa (2 ^ shift)
    (upper * 2 ^ (upperExponent - target).toNat) (Nat.two_pow_pos _) grid
  rw [model_round_exact_value]
  simp only [signCoefficient, one_mul]
  change (Rounding.nearestEven mantissa (2 ^ shift) : ℚ) * 2 ^ (exponent + shift) ≤ _
  rw [shifted, power_split_q targetBound, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (zpow_pos zero_lt_two _))
  exact (Nat.cast_le.mpr rounded).trans_eq (by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat])

theorem round_upper (mantissa upper : Nat) (exponent upperExponent : Int)
    (upperPositive : 0 < upper)
    (normal : ModelNormalized Format.binary32 (.finite .positive upper upperExponent upperPositive))
    (bound : (mantissa : ℚ) * 2 ^ exponent ≤ (upper : ℚ) * 2 ^ upperExponent) :
    unpackedValue (round Format.binary32 .positive mantissa exponent) ≤
      (upper : ℚ) * 2 ^ upperExponent := by
  by_cases zero : mantissa = 0
  · rw [zero, model_round_zero]
    exact mul_nonneg (Nat.cast_nonneg upper) (zpow_nonneg zero_le_two upperExponent)
  have positive : 0 < mantissa := Nat.pos_of_ne_zero zero
  let target := Format.binary32.targetExponent (totalExponent mantissa exponent)
  let shift := (exponent - target).toNat
  have total : totalExponent (mantissa * 2 ^ shift) (exponent - shift) =
      totalExponent mantissa exponent := by
    simp only [totalExponent, model_log2_scaled_positive mantissa shift positive]
    omega
  have order : exponent - shift ≤ target := by dsimp [shift]; omega
  have padded : ((mantissa * 2 ^ shift : Nat) : ℚ) * 2 ^ (exponent - shift) ≤
      (upper : ℚ) * 2 ^ upperExponent := by
    have exactValue := dyadic_padding_exact .positive mantissa shift exponent
    simp only [signCoefficient, one_mul] at exactValue
    rwa [exactValue]
  have result := round_grid_upper (mantissa * 2 ^ shift) upper (exponent - shift)
    upperExponent (Nat.mul_pos positive (Nat.two_pow_pos _)) upperPositive normal
    (by rwa [total]) padded
  simpa only [UnpackedFloat.round, decreaseExponent, Nat.shiftLeft_eq] using result

theorem round_nonnegative (mantissa : Nat) (exponent : Int) :
    0 ≤ unpackedValue (UnpackedFloat.round Format.binary32 .positive mantissa exponent) := by
  simp only [UnpackedFloat.round, model_round_exact_value, signCoefficient, one_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg zero_le_two _)

open AcornVerif.CurrentFloat AcornVerif.CurrentLearnerArithmetic
open AcornVerif.CurrentModelArithmetic AcornVerif.CurrentOperations

theorem nearest_fraction_mono (left ld right rd : Nat) (ldPositive : 0 < ld)
    (rdPositive : 0 < rd) (ordered : (left : ℚ) / ld ≤ (right : ℚ) / rd) :
    Rounding.nearestEven left ld ≤ Rounding.nearestEven right rd := by
  have ldQ : (0 : ℚ) < ld := Nat.cast_pos.mpr ldPositive
  have rdQ : (0 : ℚ) < rd := Nat.cast_pos.mpr rdPositive
  have hMulQ := (div_le_div_iff₀ ldQ rdQ).mp ordered
  rw [← Nat.cast_mul, ← Nat.cast_mul] at hMulQ
  have hMul : left * rd ≤ right * ld := Nat.cast_le.mp hMulQ
  have hL := Nat.div_add_mod' left ld
  have hR := Nat.div_add_mod' right rd
  have hLMod := Nat.mod_lt left ldPositive
  have hRMod := Nat.mod_lt right rdPositive
  have floorOrder : left / ld ≤ right / rd := by
    by_contra failure
    have sep : right / rd + 1 ≤ left / ld := by omega
    have hRlt : right < (right / rd + 1) * rd := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h1 : right * ld < (right / rd + 1) * rd * ld :=
      Nat.mul_lt_mul_of_pos_right hRlt ldPositive
    have h2 : (right / rd + 1) * rd * ld ≤ (left / ld) * rd * ld :=
      Nat.mul_le_mul_right ld (Nat.mul_le_mul_right rd sep)
    have h3 : (left / ld) * ld * rd ≤ left * rd :=
      Nat.mul_le_mul_right rd (by omega)
    rw [Nat.mul_right_comm (left / ld) rd ld] at h2
    exact Nat.not_lt.mpr hMul (Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3))
  by_cases different : left / ld < right / rd
  · exact le_trans (Rounding.nearestEven_bracket _ _).2
      (le_trans (by omega) (Rounding.nearestEven_bracket _ _).1)
  have equalFloor : left / ld = right / rd := by omega
  have remMul : left % ld * rd ≤ right % rd * ld := by
    have h1 : (left / ld * ld + left % ld) * rd ≤ (right / rd * rd + right % rd) * ld := by
      rwa [hL, hR]
    rw [Nat.add_mul, Nat.add_mul, equalFloor, Nat.mul_right_comm (right / rd) ld rd] at h1
    exact Nat.le_of_add_le_add_left h1
  dsimp only [Rounding.nearestEven]
  split
  · rename_i leftUp
    split
    · omega
    · rename_i rightDown
      have hLeftHalf : ld ≤ 2 * (left % ld) := by omega
      have hRightHalf : 2 * (right % rd) ≤ rd := by omega
      have hChain1 : ld * rd ≤ 2 * (left % ld) * rd := Nat.mul_le_mul_right rd hLeftHalf
      have hChain2 : 2 * (left % ld) * rd ≤ 2 * (right % rd) * ld := by
        rw [Nat.mul_assoc, Nat.mul_assoc]
        exact Nat.mul_le_mul_left 2 remMul
      have hChain3 : 2 * (right % rd) * ld ≤ rd * ld := Nat.mul_le_mul_right ld hRightHalf
      have hEq1 : ld * rd = 2 * (left % ld) * rd :=
        Nat.le_antisymm hChain1
          (Nat.le_trans hChain2 (by rw [Nat.mul_comm rd ld] at hChain3; exact hChain3))
      have hEq2 : 2 * (right % rd) * ld = rd * ld :=
        Nat.le_antisymm hChain3 (by rw [Nat.mul_comm rd ld]; exact Nat.le_trans hChain1 hChain2)
      have leftTie : ld = 2 * (left % ld) := Nat.eq_of_mul_eq_mul_right rdPositive hEq1
      have rightTie : 2 * (right % rd) = rd := Nat.eq_of_mul_eq_mul_right ldPositive hEq2
      omega
  · split <;> omega

theorem round_grid_representation (mantissa : Nat) (exponent : Int) (positive : 0 < mantissa) :
    let target := Format.binary32.targetExponent (totalExponent mantissa exponent)
    ∃ numerator denominator : Nat, 0 < denominator ∧
      unpackedValue (UnpackedFloat.round Format.binary32 .positive mantissa exponent) =
        (Rounding.nearestEven numerator denominator : ℚ) * 2 ^ target ∧
      (mantissa : ℚ) * 2 ^ exponent = (numerator : ℚ) / denominator * 2 ^ target := by
  dsimp only
  let target := Format.binary32.targetExponent (totalExponent mantissa exponent)
  let pad := (exponent - target).toNat
  let initial := exponent - pad
  let numerator := mantissa * 2 ^ pad
  let shift := (target - initial).toNat
  have initialOrder : initial ≤ target := by dsimp [initial, pad]; omega
  have shifted : initial + shift = target := by dsimp [shift]; omega
  have total : totalExponent numerator initial = totalExponent mantissa exponent := by
    dsimp only [numerator, initial]
    simp only [totalExponent, model_log2_scaled_positive mantissa pad positive]
    omega
  refine ⟨numerator, 2 ^ shift, Nat.two_pow_pos _, ?_, ?_⟩
  · change unpackedValue (roundWithAccuracy Format.binary32 .positive
      (mantissa <<< pad) initial .exact) = _
    rw [Nat.shiftLeft_eq]
    change unpackedValue (roundWithAccuracy Format.binary32 .positive numerator initial .exact) = _
    rw [model_round_exact_value]
    simp only [signCoefficient, one_mul, total]
    change (Rounding.nearestEven numerator (2 ^ shift) : ℚ) * 2 ^ (initial + shift) = _
    rw [shifted]
  · have padded := dyadic_padding_exact .positive mantissa pad exponent
    simp only [signCoefficient, one_mul] at padded
    change (numerator : ℚ) * 2 ^ initial = (mantissa : ℚ) * 2 ^ exponent at padded
    rw [← padded, power_split_q initialOrder, Nat.cast_pow, Nat.cast_ofNat]
    change (numerator : ℚ) * (2 : ℚ) ^ initial =
      (numerator : ℚ) / (2 : ℚ) ^ shift * ((2 : ℚ) ^ shift * (2 : ℚ) ^ initial)
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero shift two_ne_zero)]

theorem round_positive_mono (left right : Nat) (le re : Int)
    (lp : 0 < left) (rp : 0 < right)
    (ordered : (left : ℚ) * 2 ^ le ≤ (right : ℚ) * 2 ^ re) :
    unpackedValue (UnpackedFloat.round Format.binary32 .positive left le) ≤
      unpackedValue (UnpackedFloat.round Format.binary32 .positive right re) := by
  let lt := Format.binary32.targetExponent (totalExponent left le)
  let rt := Format.binary32.targetExponent (totalExponent right re)
  have totalOrder := model_totalExponent_mono left right le re lp rp ordered
  have targetOrder : lt ≤ rt := by dsimp [lt, rt, Format.targetExponent]; omega
  by_cases same : lt = rt
  · obtain ⟨ln, ld, ldPositive, leftRound, leftExact⟩ := round_grid_representation left le lp
    obtain ⟨rn, rd, rdPositive, rightRound, rightExact⟩ := round_grid_representation right re rp
    change unpackedValue (UnpackedFloat.round Format.binary32 .positive left le) =
      (Rounding.nearestEven ln ld : ℚ) * 2 ^ lt at leftRound
    change unpackedValue (UnpackedFloat.round Format.binary32 .positive right re) =
      (Rounding.nearestEven rn rd : ℚ) * 2 ^ rt at rightRound
    change (left : ℚ) * 2 ^ le = (ln : ℚ) / ld * 2 ^ lt at leftExact
    change (right : ℚ) * 2 ^ re = (rn : ℚ) / rd * 2 ^ rt at rightExact
    rw [leftExact, rightExact, same] at ordered
    have fractions := (mul_le_mul_iff_left₀ (zpow_pos zero_lt_two rt)).mp ordered
    have rounded := nearest_fraction_mono ln ld rn rd ldPositive rdPositive fractions
    rw [leftRound, rightRound, same]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rounded) (zpow_nonneg zero_le_two rt)
  · have strict : lt < rt := by omega
    have floor : -149 < rt := by
      have : -149 ≤ lt := by
        dsimp [lt, Format.targetExponent, Format.minExponent, Format.mantissaBits]
        omega
      omega
    have rightTotal : totalExponent right re = rt + 24 := by
      dsimp [rt, Format.targetExponent, Format.minExponent, Format.mantissaBits] at *
      omega
    have leftTotal : totalExponent left le ≤ rt + 23 := by
      dsimp [lt, Format.targetExponent, Format.minExponent, Format.mantissaBits] at strict
      omega
    have endpoint : ((8388608 : Nat) : ℚ) * 2 ^ rt = (2 : ℚ) ^ (rt + 23) := by
      rw [zpow_add₀ two_ne_zero, mul_comm, q_pow2_23]
    have rightBound : ((8388608 : Nat) : ℚ) * 2 ^ rt ≤ (right : ℚ) * 2 ^ re := by
      have window := (model_positive_dyadic_window right re rp).1
      rw [rightTotal] at window
      simpa only [endpoint, show rt + 24 - 1 = rt + 23 by omega] using window
    have leftBound : (left : ℚ) * 2 ^ le ≤ ((8388608 : Nat) : ℚ) * 2 ^ rt := by
      rw [endpoint]
      exact le_trans (model_positive_dyadic_window left le lp).2.le
        (zpow_le_zpow_right₀ one_le_two leftTotal)
    have hPos8 : (0 : Nat) < 8388608 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)
    have hLt24 : (8388608 : Nat) < 2 ^ 24 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)
    have normal : ModelNormalized Format.binary32 (.finite .positive 8388608 rt hPos8) :=
      ⟨hLt24, by change -149 ≤ rt; omega, Or.inr (Nat.le_of_ble_eq_true rfl)⟩
    exact le_trans (round_upper left 8388608 le rt hPos8 normal leftBound)
      (AcornVerif.CurrentRetirementRounding.round_lower right 8388608 re rt rp
        hLt24 floor rightBound)

theorem normalize_zero (exponent : Int) (sign : Sign) :
    unpackedValue (normalize Format.binary32 0 exponent sign) = 0 := rfl

theorem normalize_positive (mantissa exponent : Int) (sign : Sign) (positive : 0 < mantissa) :
    unpackedValue (normalize Format.binary32 mantissa exponent sign) =
      unpackedValue (UnpackedFloat.round Format.binary32 .positive mantissa.toNat exponent) := by
  rw [UnpackedFloat.normalize, Int.compare_eq_gt.mpr positive]

theorem normalize_negative (mantissa exponent : Int) (sign : Sign)
    (negative : mantissa < 0) :
    unpackedValue (normalize Format.binary32 mantissa exponent sign) =
      -unpackedValue (UnpackedFloat.round Format.binary32 .positive
        (-mantissa).toNat exponent) := by
  rw [UnpackedFloat.normalize, Int.compare_eq_lt.mpr negative]
  exact AcornVerif.CurrentRetirementRounding.round_negative_value _ _

theorem normalize_nonnegative (mantissa exponent : Int) (sign : Sign) (h : 0 ≤ mantissa) :
    0 ≤ unpackedValue (normalize Format.binary32 mantissa exponent sign) := by
  rcases eq_or_lt_of_le h with zero | positive
  · rw [← zero, normalize_zero]
  · rw [normalize_positive _ _ _ positive]
    exact round_nonnegative _ _

theorem normalize_nonpositive (mantissa exponent : Int) (sign : Sign) (h : mantissa ≤ 0) :
    unpackedValue (normalize Format.binary32 mantissa exponent sign) ≤ 0 := by
  rcases lt_or_eq_of_le h with negative | zero
  · rw [normalize_negative _ _ _ negative]
    exact neg_nonpos.mpr (round_nonnegative _ _)
  · rw [zero, normalize_zero]

theorem normalize_mono (left right le re : Int) (ls rs : Sign)
    (ordered : (left : ℚ) * 2 ^ le ≤ (right : ℚ) * 2 ^ re) :
    unpackedValue (normalize Format.binary32 left le ls) ≤
      unpackedValue (normalize Format.binary32 right re rs) := by
  have lp : (0 : ℚ) < 2 ^ le := zpow_pos zero_lt_two le
  have rp : (0 : ℚ) < 2 ^ re := zpow_pos zero_lt_two re
  by_cases leftNonpositive : left ≤ 0
  · by_cases rightNonnegative : 0 ≤ right
    · exact le_trans (normalize_nonpositive _ _ _ leftNonpositive)
        (normalize_nonnegative _ _ _ rightNonnegative)
    have rightNegative : right < 0 := by omega
    have leftNegative : left < 0 := by
      have rightQ : (right : ℚ) < 0 := Int.cast_lt_zero.mpr rightNegative
      have exactNegative : (right : ℚ) * 2 ^ re < 0 := mul_neg_of_neg_of_pos rightQ rp
      have hLeftQ : (left : ℚ) < 0 := by
        by_contra failure
        exact not_lt.mpr (mul_nonneg (not_lt.mp failure) lp.le)
          (lt_of_le_of_lt ordered exactNegative)
      exact Int.cast_lt_zero.mp hLeftQ
    rw [normalize_negative _ _ _ leftNegative, normalize_negative _ _ _ rightNegative]
    apply neg_le_neg
    have leftCast : ((-left).toNat : ℚ) = -(left : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -left), Int.cast_neg]
    have rightCast : ((-right).toNat : ℚ) = -(right : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -right), Int.cast_neg]
    apply round_positive_mono _ _ _ _ (by omega) (by omega)
    rw [leftCast, rightCast, neg_mul, neg_mul]
    exact neg_le_neg ordered
  · have leftPositive : 0 < left := by omega
    have rightPositive : 0 < right := by
      have leftQ : (0 : ℚ) < left := Int.cast_pos.mpr leftPositive
      have exactPositive : (0 : ℚ) < (left : ℚ) * 2 ^ le := mul_pos leftQ lp
      have hRightQ : (0 : ℚ) < right :=
        (mul_pos_iff_of_pos_right rp).mp (lt_of_lt_of_le exactPositive ordered)
      exact Int.cast_pos.mp hRightQ
    rw [normalize_positive _ _ _ leftPositive, normalize_positive _ _ _ rightPositive]
    have leftCast : (left.toNat : ℚ) = left := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg leftPositive.le]
    have rightCast : (right.toNat : ℚ) = right := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg rightPositive.le]
    apply round_positive_mono _ _ _ _ (by omega) (by omega)
    rwa [leftCast, rightCast]

theorem normalize_sign_value (sign : Sign) (mantissa : Nat) (exponent : Int)
    (positive : 0 < mantissa) :
    unpackedValue (normalize Format.binary32 (sign.apply mantissa) exponent .positive) =
      unpackedValue (UnpackedFloat.round Format.binary32 sign mantissa exponent) := by
  cases sign
  · rw [normalize_negative _ _ _ (by change -(mantissa : Int) < 0; omega)]
    change -unpackedValue (UnpackedFloat.round Format.binary32 .positive
      (-(-(mantissa : Int))).toNat exponent) = _
    rw [neg_neg, Int.toNat_natCast]
    exact (AcornVerif.CurrentRetirementRounding.round_negative_value _ _).symm
  · rw [normalize_positive _ _ _ (by change (0 : Int) < mantissa; omega)]
    rfl

theorem round_normalized_value (sign : Sign) (mantissa : Nat) (exponent : Int)
    (positive : 0 < mantissa)
    (normal : ModelNormalized Format.binary32 (.finite sign mantissa exponent positive)) :
    unpackedValue (UnpackedFloat.round Format.binary32 sign mantissa exponent) =
      signCoefficient sign * mantissa * (2 : ℚ) ^ exponent := by
  have target := model_normalized_target Format.binary32 sign mantissa exponent positive normal
  simp only [UnpackedFloat.round, decreaseExponent, target, sub_self, Int.toNat_zero,
    Nat.shiftLeft_zero]
  rw [model_round_exact_value]
  simp only [Nat.cast_zero, sub_zero, target, sub_self, Int.toNat_zero, Nat.pow_zero, add_zero,
    Rounding.nearestEven, Nat.mod_one, Nat.mul_zero, Nat.div_one]
  have hFalse : ¬ (1 < 0 ∨ 1 = 0 ∧ mantissa % 2 = 1) := by omega
  rw [ite_eq_right hFalse]

def Rounded (source result : ℚ) : Prop :=
  ∃ mantissa exponent : Int, source = (mantissa : ℚ) * 2 ^ exponent ∧
    result = unpackedValue (normalize Format.binary32 mantissa exponent .positive)

theorem Rounded.mono {left right lresult rresult : ℚ}
    (l : Rounded left lresult) (r : Rounded right rresult) (ordered : left ≤ right) :
    lresult ≤ rresult := by
  obtain ⟨lm, le, lx, ly⟩ := l
  obtain ⟨rm, re, rx, ry⟩ := r
  rw [ly, ry]
  apply normalize_mono
  rwa [← lx, ← rx]

theorem rounded_normalized (value : UnpackedFloat)
    (normal : ModelNormalized Format.binary32 value) :
    Rounded (unpackedValue value) (unpackedValue value) := by
  cases value with
  | notANumber => contradiction
  | infinity sign => contradiction
  | zero sign => exact ⟨0, 0, by simp only [unpackedValue, Int.cast_zero, zero_mul], rfl⟩
  | finite sign mantissa exponent positive =>
    refine ⟨sign.apply mantissa, exponent, ?_, ?_⟩
    · simp only [unpackedValue, model_sign_apply_value]
    · rw [normalize_sign_value _ _ _ positive, round_normalized_value _ _ _ positive normal]
      rfl

theorem rounded_add (left right : UnpackedFloat)
    (leftNormal : ModelNormalized Format.binary32 left)
    (rightNormal : ModelNormalized Format.binary32 right) :
    Rounded (unpackedValue left + unpackedValue right)
      (unpackedValue (UnpackedFloat.add Format.binary32 left right)) := by
  cases left with
  | notANumber => contradiction
  | infinity sign => contradiction
  | zero sign =>
    cases right with
    | notANumber => contradiction
    | infinity s => contradiction
    | zero s =>
      cases sign <;> cases s <;>
        exact ⟨0, 0, by simp only [unpackedValue, add_zero, Int.cast_zero, zero_mul], rfl⟩
    | finite s m e hp =>
      simpa only [UnpackedFloat.add, unpackedValue, zero_add] using
        (rounded_normalized (.finite s m e hp) rightNormal)
  | finite leftSign lm le lp =>
    cases right with
    | notANumber => contradiction
    | infinity sign => contradiction
    | zero rightSign =>
      simpa only [UnpackedFloat.add, unpackedValue, add_zero] using
        (rounded_normalized (.finite leftSign lm le lp) leftNormal)
    | finite rightSign rm re rp =>
      let target := min le re
      let lmantissa := (decreaseExponent lm le target).1
      let rmantissa := (decreaseExponent rm re target).1
      let sum := leftSign.apply lmantissa + rightSign.apply rmantissa
      have hl := model_decrease_dyadic_value leftSign lm le target (Int.min_le_left _ _)
      have hr := model_decrease_dyadic_value rightSign rm re target (Int.min_le_right _ _)
      refine ⟨sum, target, ?_, rfl⟩
      change _ = ((leftSign.apply lmantissa + rightSign.apply rmantissa : Int) : ℚ) *
        (2 : ℚ) ^ target
      rw [Int.cast_add, add_mul, hl, hr]
      rfl

theorem rounded_mul (left right : UnpackedFloat)
    (leftNormal : ModelNormalized Format.binary32 left)
    (rightNormal : ModelNormalized Format.binary32 right) :
    Rounded (unpackedValue left * unpackedValue right)
      (unpackedValue (UnpackedFloat.mul Format.binary32 left right)) := by
  cases left with
  | notANumber => contradiction
  | infinity sign => contradiction
  | zero sign =>
    cases right <;> first | contradiction |
      exact ⟨0, 0, by simp only [unpackedValue, zero_mul, Int.cast_zero], rfl⟩
  | finite leftSign lm le lp =>
    cases right with
    | notANumber => contradiction
    | infinity sign => contradiction
    | zero rightSign =>
      exact ⟨0, 0, by simp only [unpackedValue, mul_zero, Int.cast_zero, zero_mul], rfl⟩
    | finite rightSign rm re rp =>
      have ready := model_product_exponent_ready Format.binary32 lm rm le re leftSign
        rightSign lp rp leftNormal rightNormal
      refine ⟨(leftSign * rightSign).apply ((lm * rm : Nat) : Int), le + re, ?_, ?_⟩
      · rw [model_sign_apply_value, model_sign_product_value, zpow_add₀ two_ne_zero]
        simp only [unpackedValue, Nat.cast_mul]
        ac_rfl
      · rw [normalize_sign_value _ _ _ (Nat.mul_pos lp rp)]
        simp only [UnpackedFloat.mul]
        rw [← model_round_without_padding Format.binary32 _ _ _ ready]

theorem normalize_neg_value (mantissa exponent : Int) :
    unpackedValue (normalize Format.binary32 (-mantissa) exponent .positive) =
      -unpackedValue (normalize Format.binary32 mantissa exponent .positive) := by
  rcases lt_trichotomy mantissa 0 with negative | zero | positive
  · rw [normalize_positive _ _ _ (by omega), normalize_negative _ _ _ negative, neg_neg]
  · subst mantissa
    rw [neg_zero, normalize_zero, neg_zero]
  · rw [normalize_negative _ _ _ (by omega), normalize_positive _ _ _ positive, neg_neg]

theorem Rounded.neg {source result : ℚ} (rounded : Rounded source result) :
    Rounded (-source) (-result) := by
  obtain ⟨mantissa, exponent, exactValue, roundedValue⟩ := rounded
  refine ⟨-mantissa, exponent, ?_, ?_⟩
  · rw [exactValue, Int.cast_neg, neg_mul]
  · rw [normalize_neg_value, roundedValue]

theorem binary32_rounded_exact (value : Binary32) (finite : value.Finite) :
    Rounded (numerical32 value) (numerical32 value) :=
  rounded_normalized _ (model_unpack_format Format.binary32 fmt32_exp value.bits.toBitVec
    ((model_decoded32_finite value).mpr finite)).1

theorem binary32_rounded_add (left right : Binary32) (hl : left.Finite) (hr : right.Finite)
    (bound : |numerical32 left + numerical32 right| ≤ 8589934592) :
    (left.add right).Finite ∧
      Rounded (numerical32 left + numerical32 right) (numerical32 (left.add right)) := by
  have ln := (model_unpack_format Format.binary32 fmt32_exp left.bits.toBitVec
    ((model_decoded32_finite left).mpr hl)).1
  have rn := (model_unpack_format Format.binary32 fmt32_exp right.bits.toBitVec
    ((model_decoded32_finite right).mpr hr)).1
  have operation := model_add_dyadic_local Format.binary32 (decoded32 left) (decoded32 right)
    ln rn 33 bound
  have error : |unpackedValue (UnpackedFloat.add Format.binary32
      (decoded32 left) (decoded32 right)) -
      (numerical32 left + numerical32 right)| ≤ 512 :=
    le_trans operation.2 (q_zpow_div2_le 10 512 rfl)
  have fits : ModelFits Format.binary32
      (UnpackedFloat.add Format.binary32 (decoded32 left) (decoded32 right)) := by
    apply model_fits_of_value_bound Format.binary32 _
      (model_normalized_finite _ _ operation.1) 34 fits34_bound
    have triangle := abs_add_le
      (unpackedValue (UnpackedFloat.add Format.binary32 (decoded32 left) (decoded32 right)) -
        (numerical32 left + numerical32 right)) (numerical32 left + numerical32 right)
    rw [sub_add_cancel] at triangle
    rw [q_pow2_34]
    exact le_trans (le_trans triangle (add_le_add error bound))
      (q_nat_add_le 512 8589934592 17179869184 rfl)
  have decoded := model_add32_decoded left right hl hr operation.1 fits
  constructor
  · apply (model_decoded32_finite _).mp
    rw [decoded]
    exact model_normalized_finite _ _ operation.1
  · simpa only [numerical32, decoded] using rounded_add (decoded32 left) (decoded32 right) ln rn

theorem binary32_rounded_mul (left right : Binary32) (hl : left.Finite) (hr : right.Finite)
    (bound : |numerical32 left * numerical32 right| ≤ 512) :
    (left.mul right).Finite ∧
      Rounded (numerical32 left * numerical32 right) (numerical32 (left.mul right)) := by
  have ln := (model_unpack_format Format.binary32 fmt32_exp left.bits.toBitVec
    ((model_decoded32_finite left).mpr hl)).1
  have rn := (model_unpack_format Format.binary32 fmt32_exp right.bits.toBitVec
    ((model_decoded32_finite right).mpr hr)).1
  have operation := model_mul_dyadic_local Format.binary32 (decoded32 left) (decoded32 right)
    ln rn 9 bound
  have error : |unpackedValue (UnpackedFloat.mul Format.binary32
      (decoded32 left) (decoded32 right)) - numerical32 left * numerical32 right| ≤ 1 :=
    le_trans operation.2 (q_zpow_neg_div2_le_one 14)
  have decoded := mul32_decoded left right hl hr operation.1
    (small_fits _ _ operation.1 bound error)
  refine ⟨(small_mul left right hl hr bound).1, ?_⟩
  simpa only [numerical32, decoded] using rounded_mul (decoded32 left) (decoded32 right) ln rn

theorem binary32_rounded_sub (left right : Binary32) (hl : left.Finite) (hr : right.Finite)
    (bound : |numerical32 left - numerical32 right| ≤ 512) :
    (left.sub right).Finite ∧
      Rounded (numerical32 left - numerical32 right) (numerical32 (left.sub right)) := by
  have ln := (model_unpack_format Format.binary32 fmt32_exp left.bits.toBitVec
    ((model_decoded32_finite left).mpr hl)).1
  have rn := (model_unpack_format Format.binary32 fmt32_exp right.bits.toBitVec
    ((model_decoded32_finite right).mpr hr)).1
  have operation := model_sub_dyadic_local Format.binary32 (decoded32 left) (decoded32 right)
    ln rn 9 bound
  have error : |unpackedValue (UnpackedFloat.sub Format.binary32
      (decoded32 left) (decoded32 right)) - (numerical32 left - numerical32 right)| ≤ 1 :=
    le_trans operation.2 (q_zpow_neg_div2_le_one 14)
  have decoded : decoded32 (left.sub right) =
      UnpackedFloat.sub Format.binary32 (decoded32 left) (decoded32 right) := by
    change unpack Format.binary32 (pack Format.binary32
      (UnpackedFloat.sub Format.binary32 (Float32.Model.ofBits left.bits).unpack
        (Float32.Model.ofBits right.bits).unpack)) = _
    rw [model_ofBits32_decoded left hl, model_ofBits32_decoded right hr]
    exact model_unpack_pack_normalized _ _ operation.1 (small_fits _ _ operation.1 bound error)
  refine ⟨(small_sub left right hl hr bound).1, ?_⟩
  simpa only [numerical32, decoded, model_sub_add_neg, model_neg_value, ← sub_eq_add_neg] using
    rounded_add (decoded32 left) (UnpackedFloat.neg (decoded32 right)) ln
      (model_neg_normalized _ _ rn)

theorem binary32_sub_finite_strict_error (left right : Binary32)
    (leftFinite : left.Finite) (rightFinite : right.Finite) (limit : Int) (range : limit ≤ 33)
    (bound : |numerical32 left - numerical32 right| < (2 : ℚ) ^ limit) :
    (left.sub right).Finite ∧
      |numerical32 (left.sub right) - (numerical32 left - numerical32 right)| ≤
        (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 := by
  have ln := (model_unpack_format Format.binary32 fmt32_exp left.bits.toBitVec
    ((model_decoded32_finite left).mpr leftFinite)).1
  have rn := (model_unpack_format Format.binary32 fmt32_exp right.bits.toBitVec
    ((model_decoded32_finite right).mpr rightFinite)).1
  have proof := AcornVerif.CurrentPrediction.model_add_dyadic_local_strict Format.binary32
    (decoded32 left) (UnpackedFloat.neg (decoded32 right)) ln
    (model_neg_normalized Format.binary32 _ rn) limit
    (by simpa only [numerical32, model_neg_value, sub_eq_add_neg] using bound)
  rw [← model_sub_add_neg, model_neg_value, ← sub_eq_add_neg] at proof
  have operation : ModelNormalized Format.binary32
      (UnpackedFloat.sub Format.binary32 (decoded32 left) (decoded32 right)) ∧
      |unpackedValue (UnpackedFloat.sub Format.binary32 (decoded32 left) (decoded32 right)) -
        (numerical32 left - numerical32 right)| ≤ (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 :=
    proof
  have radiusBound : (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 ≤ 256 := by
    have power := zpow_le_zpow_right₀ (one_le_two : (1 : ℚ) ≤ 2)
      (show max (limit - 24) (-149) ≤ 9 by omega)
    exact le_trans (div_le_div_of_nonneg_right power zero_le_two) (q_zpow_div2_le 9 256 rfl)
  have differenceBound : |numerical32 left - numerical32 right| ≤ 8589934592 := by
    have power := zpow_le_zpow_right₀ (one_le_two : (1 : ℚ) ≤ 2) range
    rw [q_pow2_33] at power
    exact le_trans (le_of_lt bound) power
  have fits : ModelFits Format.binary32
      (UnpackedFloat.sub Format.binary32 (decoded32 left) (decoded32 right)) := by
    apply model_fits_of_value_bound Format.binary32 _
      (model_normalized_finite _ _ operation.1) 34 fits34_bound
    have triangle := abs_add_le
      (unpackedValue (UnpackedFloat.sub Format.binary32 (decoded32 left) (decoded32 right)) -
        (numerical32 left - numerical32 right)) (numerical32 left - numerical32 right)
    rw [sub_add_cancel] at triangle
    rw [q_pow2_34]
    exact le_trans
      (le_trans triangle (add_le_add (le_trans operation.2 radiusBound) differenceBound))
      (q_nat_add_le 256 8589934592 17179869184 rfl)
  have decoded : decoded32 (left.sub right) =
      UnpackedFloat.sub Format.binary32 (decoded32 left) (decoded32 right) := by
    change unpack Format.binary32 (pack Format.binary32
      (UnpackedFloat.sub Format.binary32 (Float32.Model.ofBits left.bits).unpack
        (Float32.Model.ofBits right.bits).unpack)) = _
    rw [model_ofBits32_decoded left leftFinite, model_ofBits32_decoded right rightFinite]
    exact model_unpack_pack_normalized _ _ operation.1 fits
  constructor
  · apply (model_decoded32_finite _).mp
    rw [decoded]
    exact model_normalized_finite _ _ operation.1
  · simpa only [numerical32, decoded] using operation.2

theorem rounded_zero : Rounded 0 0 := ⟨0, 0, (zero_mul _).symm, rfl⟩

theorem centered_reward_bound (reward gain duration : Binary32)
    (rf : reward.Finite) (gf : gain.Finite) (df : duration.Finite)
    (rb : 0 ≤ numerical32 reward ∧ numerical32 reward ≤ 128)
    (gb : 0 ≤ numerical32 gain ∧ numerical32 gain ≤ 1)
    (db : 1 ≤ numerical32 duration ∧ numerical32 duration ≤ 128) :
    (reward.sub (gain.mul duration)).Finite ∧
      |numerical32 (reward.sub (gain.mul duration))| ≤ 128 := by
  have hDur0 : 0 ≤ numerical32 duration := le_trans zero_le_one db.1
  have hProd0 : 0 ≤ numerical32 gain * numerical32 duration := mul_nonneg gb.1 hDur0
  have bound : |numerical32 gain * numerical32 duration| ≤ 128 := by
    rw [abs_of_nonneg hProd0]
    exact le_trans (mul_le_of_le_one_left hDur0 gb.2) db.2
  have cap := binary32_rounded_exact (Binary32.mk 0x43000000) b32_128_fin
  rw [b32_128_num] at cap
  have product := binary32_rounded_mul gain duration gf df
    (le_trans bound (q_nat_le 128 512 rfl))
  have low := Rounded.mono rounded_zero product.2 hProd0
  have high := Rounded.mono product.2 cap (le_trans (le_abs_self _) bound)
  have hDiffLo : -(128 : ℚ) ≤ numerical32 reward - numerical32 (gain.mul duration) :=
    le_trans (neg_le_neg high) (by rw [← zero_sub]; exact sub_le_sub_right rb.1 _)
  have hDiffHi : numerical32 reward - numerical32 (gain.mul duration) ≤ 128 :=
    le_trans (sub_le_self _ low) rb.2
  have difference := binary32_rounded_sub reward (gain.mul duration) rf product.1
    (abs_le.mpr ⟨le_trans (neg_le_neg (q_nat_le 128 512 rfl)) hDiffLo,
      le_trans hDiffHi (q_nat_le 128 512 rfl)⟩)
  exact ⟨difference.1, abs_le.mpr
    ⟨Rounded.mono cap.neg difference.2 hDiffLo, Rounded.mono difference.2 cap hDiffHi⟩⟩

theorem differential_backup_bound (reward gain duration continuation bound : Binary32)
    (rf : reward.Finite) (gf : gain.Finite) (df : duration.Finite)
    (cf : continuation.Finite) (bf : bound.Finite)
    (rb : 0 ≤ numerical32 reward ∧ numerical32 reward ≤ 128)
    (gb : 0 ≤ numerical32 gain ∧ numerical32 gain ≤ 1)
    (db : 1 ≤ numerical32 duration ∧ numerical32 duration ≤ 128)
    (bb : 0 ≤ numerical32 bound ∧ numerical32 bound ≤ 4294967296)
    (cb : |numerical32 continuation| ≤ numerical32 bound) :
    let target := (reward.sub (gain.mul duration)).add continuation
    let targetBound := bound.add (Binary32.mk 0x43000000)
    target.Finite ∧ targetBound.Finite ∧ |numerical32 target| ≤ numerical32 targetBound := by
  have centered := centered_reward_bound reward gain duration rf gf df rb gb db
  have exactBound : |numerical32 (reward.sub (gain.mul duration)) +
      numerical32 continuation| ≤ numerical32 bound + 128 := by
    rw [add_comm (numerical32 bound) 128]
    exact le_trans (abs_add_le _ _) (add_le_add centered.2 cb)
  have hSumCap : numerical32 bound + 128 ≤ 8589934592 :=
    le_trans (add_le_add bb.2 le_rfl) (q_nat_add_le 4294967296 128 8589934592 rfl)
  have target := binary32_rounded_add (reward.sub (gain.mul duration)) continuation
    centered.1 cf (le_trans exactBound hSumCap)
  have endpoint := binary32_rounded_add bound (Binary32.mk 0x43000000) bf b32_128_fin
    (by
      have hNN : (0 : ℚ) ≤ numerical32 bound + 128 :=
        add_nonneg bb.1 (show (0 : ℚ) ≤ 128 from Nat.cast_nonneg 128)
      rw [b32_128_num, abs_of_nonneg hNN]
      exact hSumCap)
  have lower := Rounded.mono endpoint.2.neg target.2
    (by rw [b32_128_num]; exact (abs_le.mp exactBound).1)
  have upper := Rounded.mono target.2 endpoint.2
    (by rw [b32_128_num]; exact (abs_le.mp exactBound).2)
  exact ⟨target.1, endpoint.1, abs_le.mpr ⟨lower, upper⟩⟩

private theorem optionMaxDur_bits :
    Binary32.ofUInt64 Acorn.FeatureConstants.optionMaxDuration.toUInt64 =
      Binary32.mk 0x43000000 := by decide

theorem model_prediction_differential_bound
    (prediction : Acorn.Features.ModelPrediction .differential) (gain : RewardRate)
    (bound : Binary32) (bf : bound.Finite)
    (bb : 0 ≤ numerical32 bound ∧ numerical32 bound ≤ 4294967296)
    (cf : prediction.continuation.Finite)
    (cb : |numerical32 prediction.continuation| ≤ numerical32 bound) :
    (prediction.target gain).Finite ∧ (bound.add (Binary32.mk 0x43000000)).Finite ∧
      |numerical32 (prediction.target gain)| ≤
        numerical32 (bound.add (Binary32.mk 0x43000000)) := by
  have rb := AcornVerif.CurrentModels.interval_numeric _ prediction.reward
  have db := AcornVerif.CurrentModels.interval_numeric _ prediction.duration
  have gb := AcornVerif.CurrentModels.interval_numeric _ gain
  have cap : numerical32
      (Binary32.ofUInt64 Acorn.FeatureConstants.optionMaxDuration.toUInt64) = 128 := by
    rw [optionMaxDur_bits]
    exact b32_128_num
  simp only [Acorn.Features.Criterion.modelRewardRange, b32_zero_num, cap] at rb
  simp only [Acorn.Features.modelDurationRange, b32_one_num, cap] at db
  have one : numerical32 (Binary32.mk 0x3f800000) = 1 := b32_one_num
  simp only [rewardRange, b32_zero_num, one] at gb
  exact differential_backup_bound prediction.reward.value gain.value prediction.duration.value
    prediction.continuation bound prediction.reward.legal.1 gain.legal.1 prediction.duration.legal.1
    cf bf rb gb db bb cb

theorem discounted_product_interval (gamma prediction horizon : Binary32)
    (gf : gamma.Finite) (pf : prediction.Finite) (hf : horizon.Finite)
    (gb : 0 ≤ numerical32 gamma ∧ numerical32 gamma ≤ 1)
    (pb : 0 ≤ numerical32 prediction ∧ numerical32 prediction ≤ numerical32 horizon)
    (hb : 0 ≤ numerical32 horizon ∧ numerical32 horizon ≤ 128) :
    (gamma.mul prediction).Finite ∧ (gamma.mul horizon).Finite ∧
      0 ≤ numerical32 (gamma.mul prediction) ∧
      numerical32 (gamma.mul prediction) ≤ numerical32 (gamma.mul horizon) ∧
      0 ≤ numerical32 (gamma.mul horizon) ∧
      numerical32 (gamma.mul horizon) ≤ numerical32 horizon := by
  have predictionBound : |numerical32 gamma * numerical32 prediction| ≤ 512 := by
    rw [abs_of_nonneg (mul_nonneg gb.1 pb.1)]
    exact le_trans (le_trans (mul_le_of_le_one_left pb.1 gb.2) (le_trans pb.2 hb.2))
      (q_nat_le 128 512 rfl)
  have horizonBound : |numerical32 gamma * numerical32 horizon| ≤ 512 := by
    rw [abs_of_nonneg (mul_nonneg gb.1 hb.1)]
    exact le_trans (le_trans (mul_le_of_le_one_left hb.1 gb.2) hb.2)
      (q_nat_le 128 512 rfl)
  have predictionRound := binary32_rounded_mul gamma prediction gf pf predictionBound
  have horizonRound := binary32_rounded_mul gamma horizon gf hf horizonBound
  refine ⟨predictionRound.1, horizonRound.1,
    Rounded.mono rounded_zero predictionRound.2 (mul_nonneg gb.1 pb.1),
    Rounded.mono predictionRound.2 horizonRound.2 (mul_le_mul_of_nonneg_left pb.2 gb.1),
    Rounded.mono rounded_zero horizonRound.2 (mul_nonneg gb.1 hb.1),
    Rounded.mono horizonRound.2 (binary32_rounded_exact horizon hf)
      (mul_le_of_le_one_left hb.1 gb.2)⟩

theorem prediction_difference_interval (target old horizon upper : Binary32)
    (tf : target.Finite) (of : old.Finite) (hf : horizon.Finite) (uf : upper.Finite)
    (tb : 0 ≤ numerical32 target ∧ numerical32 target ≤ numerical32 upper)
    (ob : 0 ≤ numerical32 old ∧ numerical32 old ≤ numerical32 horizon)
    (hb : numerical32 horizon ≤ 256) (ub : numerical32 upper ≤ 256) :
    (target.sub old).Finite ∧
      -numerical32 horizon ≤ numerical32 (target.sub old) ∧
      numerical32 (target.sub old) ≤ numerical32 upper := by
  have hLo : -numerical32 horizon ≤ numerical32 target - numerical32 old :=
    le_trans (neg_le_neg ob.2) (by rw [← zero_sub]; exact sub_le_sub_right tb.1 _)
  have hHi : numerical32 target - numerical32 old ≤ numerical32 upper :=
    le_trans (sub_le_self _ ob.1) tb.2
  have bound : |numerical32 target - numerical32 old| ≤ 512 :=
    abs_le.mpr ⟨le_trans (neg_le_neg (le_trans hb (q_nat_le 256 512 rfl))) hLo,
      le_trans hHi (le_trans ub (q_nat_le 256 512 rfl))⟩
  have operation := binary32_rounded_sub target old tf of bound
  exact ⟨operation.1,
    Rounded.mono (binary32_rounded_exact horizon hf).neg operation.2 hLo,
    Rounded.mono operation.2 (binary32_rounded_exact upper uf) hHi⟩

theorem discount_arithmetic_domain (discount : Discount) :
    discount.gamma.Finite ∧ discount.horizon.Finite ∧
      (0 ≤ numerical32 discount.gamma ∧ numerical32 discount.gamma ≤ 1) ∧
      (1 ≤ numerical32 discount.horizon ∧ numerical32 discount.horizon ≤ 128) := by
  have gf : discount.gamma.Finite := by cases discount <;> decide
  have hf : discount.horizon.Finite := discount.predictionRange.upperFinite
  have gk : Binary32.zero.key ≤ discount.gamma.key ∧
      discount.gamma.key ≤ Binary32.one.key := by cases discount <;> decide
  have hk : Binary32.one.key ≤ discount.horizon.key ∧
      discount.horizon.key ≤ (Binary32.mk 0x43000000).key := by cases discount <;> decide
  have gl := (AcornVerif.CurrentOrder.numerical32_order _ _ b32_zero_fin gf).mpr gk.1
  have gu := (AcornVerif.CurrentOrder.numerical32_order _ _ gf b32_one_fin).mpr gk.2
  have hl := (AcornVerif.CurrentOrder.numerical32_order _ _ b32_one_fin hf).mpr hk.1
  have hu := (AcornVerif.CurrentOrder.numerical32_order _ _ hf b32_128_fin).mpr hk.2
  rw [b32_zero_num] at gl
  rw [b32_one_num] at gu hl
  rw [b32_128_num] at hu
  exact ⟨gf, hf, ⟨gl, gu⟩, ⟨hl, hu⟩⟩

theorem reward_sum_interval (reward prediction upper : Binary32)
    (rf : reward.Finite) (pf : prediction.Finite) (uf : upper.Finite)
    (rb : 0 ≤ numerical32 reward ∧ numerical32 reward ≤ 1)
    (pb : 0 ≤ numerical32 prediction ∧ numerical32 prediction ≤ numerical32 upper)
    (ub : 0 ≤ numerical32 upper ∧ numerical32 upper ≤ 128) :
    (reward.add prediction).Finite ∧ (Binary32.one.add upper).Finite ∧
      0 ≤ numerical32 (reward.add prediction) ∧
      numerical32 (reward.add prediction) ≤ numerical32 (Binary32.one.add upper) ∧
      1 ≤ numerical32 (Binary32.one.add upper) ∧
      numerical32 (Binary32.one.add upper) ≤ 256 := by
  have h1u : 1 + numerical32 upper ≤ 256 :=
    le_trans (add_le_add le_rfl ub.2) (q_nat_add_le 1 128 256 rfl)
  have hSumLe : numerical32 reward + numerical32 prediction ≤ 1 + numerical32 upper :=
    add_le_add rb.2 pb.2
  have sum := binary32_rounded_add reward prediction rf pf
    (by
      rw [abs_of_nonneg (add_nonneg rb.1 pb.1)]
      exact le_trans (le_trans hSumLe h1u) (q_nat_le 256 8589934592 rfl))
  have endpoint := binary32_rounded_add Binary32.one upper b32_one_fin uf
    (by
      rw [b32_one_num, abs_of_nonneg (add_nonneg zero_le_one ub.1)]
      exact le_trans h1u (q_nat_le 256 8589934592 rfl))
  have upperBound := Rounded.mono endpoint.2
    (binary32_rounded_exact (Binary32.mk 0x43800000) b32_256_fin)
    (by rw [b32_one_num, b32_256_num]; exact h1u)
  have lowerBound := Rounded.mono (binary32_rounded_exact Binary32.one b32_one_fin) endpoint.2
    (le_add_of_nonneg_right ub.1)
  rw [b32_one_num] at lowerBound
  rw [b32_256_num] at upperBound
  exact ⟨sum.1, endpoint.1, Rounded.mono rounded_zero sum.2 (add_nonneg rb.1 pb.1),
    Rounded.mono sum.2 endpoint.2 (by rw [b32_one_num]; exact hSumLe),
    lowerBound, upperBound⟩

theorem prediction_numeric_bounds (discount : Discount) (prediction : Prediction discount) :
    0 ≤ numerical32 prediction.value ∧
      numerical32 prediction.value ≤ numerical32 discount.horizon := by
  have result := AcornVerif.CurrentModels.interval_numeric _ prediction
  simpa only [Discount.predictionRange, b32_zero_num] using result

theorem option_td_error_termination_conditional (discount : Discount) (terminal : Bool)
    (reward : RewardRate) (oldR oldC nextR nextC : Prediction discount) (estimate : Binary32) :
    let deltaR := if terminal then reward.value.sub oldR.value
      else (reward.value.add (discount.gamma.mul nextR.value)).sub oldR.value
    let deltaC := (discount.gamma.mul
      (if terminal then (Prediction.project discount estimate).value else nextC.value)).sub
        oldC.value
    deltaR.Finite ∧ deltaC.Finite ∧
      -numerical32 discount.horizon ≤ numerical32 deltaR ∧
      numerical32 deltaR ≤ numerical32 (Binary32.one.add (discount.gamma.mul discount.horizon)) ∧
      -numerical32 discount.horizon ≤ numerical32 deltaC ∧
      numerical32 deltaC ≤ numerical32 (discount.gamma.mul discount.horizon) := by
  have domain := discount_arithmetic_domain discount
  have horizon : 0 ≤ numerical32 discount.horizon ∧ numerical32 discount.horizon ≤ 128 :=
    ⟨le_trans zero_le_one domain.2.2.2.1, domain.2.2.2.2⟩
  have hHor256 : numerical32 discount.horizon ≤ 256 :=
    le_trans horizon.2 (q_nat_le 128 256 rfl)
  have rewardBounds := AcornVerif.CurrentModels.interval_numeric _ reward
  have one : numerical32 (Binary32.mk 0x3f800000) = 1 := b32_one_num
  simp only [rewardRange, b32_zero_num, one] at rewardBounds
  have productR := discounted_product_interval discount.gamma nextR.value discount.horizon
    domain.1 nextR.legal.1 domain.2.1 domain.2.2.1
    (prediction_numeric_bounds discount nextR) horizon
  have sum := reward_sum_interval reward.value (discount.gamma.mul nextR.value)
    (discount.gamma.mul discount.horizon) reward.legal.1 productR.1 productR.2.1 rewardBounds
    ⟨productR.2.2.1, productR.2.2.2.1⟩
    ⟨productR.2.2.2.2.1, le_trans productR.2.2.2.2.2 horizon.2⟩
  have continuingR := prediction_difference_interval
    (reward.value.add (discount.gamma.mul nextR.value)) oldR.value discount.horizon
    (Binary32.one.add (discount.gamma.mul discount.horizon)) sum.1 oldR.legal.1
    domain.2.1 sum.2.1 ⟨sum.2.2.1, sum.2.2.2.1⟩
    (prediction_numeric_bounds discount oldR) hHor256 sum.2.2.2.2.2
  have terminalR := prediction_difference_interval reward.value oldR.value discount.horizon
    (Binary32.one.add (discount.gamma.mul discount.horizon)) reward.legal.1 oldR.legal.1
    domain.2.1 sum.2.1 ⟨rewardBounds.1, le_trans rewardBounds.2 sum.2.2.2.2.1⟩
    (prediction_numeric_bounds discount oldR) hHor256 sum.2.2.2.2.2
  let chosen : Prediction discount :=
    if terminal then Prediction.project discount estimate else nextC
  have productC := discounted_product_interval discount.gamma chosen.value discount.horizon
    domain.1 chosen.legal.1 domain.2.1 domain.2.2.1
    (prediction_numeric_bounds discount chosen) horizon
  have continuation := prediction_difference_interval (discount.gamma.mul chosen.value) oldC.value
    discount.horizon (discount.gamma.mul discount.horizon) productC.1 oldC.legal.1
    domain.2.1 productC.2.1 ⟨productC.2.2.1, productC.2.2.2.1⟩
    (prediction_numeric_bounds discount oldC) hHor256
    (le_trans productC.2.2.2.2.2 hHor256)
  cases terminal
  · exact ⟨continuingR.1, continuation.1, continuingR.2.1, continuingR.2.2,
      continuation.2.1, continuation.2.2⟩
  · exact ⟨terminalR.1, continuation.1, terminalR.2.1, terminalR.2.2,
      continuation.2.1, continuation.2.2⟩

end AcornVerif.CurrentBackupBounds
