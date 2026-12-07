module

public import AcornVerif.CurrentBackupBounds

@[expose] public section

open Acorn Acorn.Features
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision
open AcornVerif.CurrentBackupBounds AcornVerif.CurrentModelArithmetic
open AcornVerif.CurrentLearner

namespace AcornVerif.CurrentPolicyMean

private theorem q_le_of_abs_sub {x y e : ℚ} (h : |y - x| ≤ e) : x - e ≤ y := by
  rw [← neg_add_eq_sub]
  exact le_sub_iff_add_le.mp (abs_le.mp h).1

private theorem q_ge_of_abs_sub {x y e : ℚ} (h : |y - x| ≤ e) : y ≤ x + e := by
  rw [add_comm]
  exact sub_le_iff_le_add.mp (abs_le.mp h).2

private theorem q_abs_le_of_sub {x y e : ℚ} (h : |y - x| ≤ e) : |y| ≤ e + |x| := by
  have h1 : |y| = |(y - x) + x| := by rw [sub_add_cancel]
  rw [h1]
  exact (abs_add_le _ _).trans (add_le_add_left h _)

private structure PMConsts : Prop where
  sub_wide_rad :
    (2 : ℚ) ^ (max ((33 : Int) + 1 - Format.binary32.mantissaBits)
      Format.binary32.minExponent) / 2 ≤ 512
  sub_wide_lim : (512 : ℚ) + 8589934592 < (2 : ℚ) ^ (34 : Int)
  pow16 : (2 : ℚ) ^ (16 : Int) = 65536
  pow17 : (2 : ℚ) ^ (17 : Int) = 131072
  pow13 : (2 : ℚ) ^ (13 : Int) = 8192
  pow14 : (2 : ℚ) ^ (14 : Int) = 16384
  pow20 : (2 : ℚ) ^ (20 : Nat) = 1048576
  pow_n36_div2 : (2 : ℚ) ^ (-36 : Int) / 2 = 1 / 137438953472
  mul4_rad : (4 : ℚ) * (1 / 137438953472) = 1 / 34359738368
  pow_n10_div2 : (2 : ℚ) ^ (-10 : Int) / 2 = 1 / 2048
  pow_n11_div2 : (2 : ℚ) ^ (-11 : Int) / 2 = 1 / 4096
  pow_n10 : (2 : ℚ) ^ (-10 : Int) = 1 / 1024
  div2_1024 : (1 / 1024 : ℚ) / 2 = 1 / 2048
  wide_fits_c : (1 / 34359738368 : ℚ) + 65536 < 131072
  rad_le_div : (1 / 137438953472 : ℚ) ≤ 1 / 34359738368
  sub_scaled_top : (8192 : ℚ) * 1048576 = 8589934592
  sub_scaled_fits : ((1 / 2048 : ℚ) + 8192) * 1048576 < (2 : ℚ) ^ (34 : Int)
  exp_lt : (8192 : ℚ) < 16384
  rad_nn : (0 : ℚ) ≤ 1 / 137438953472
  seven_rad : (7 : ℚ) * (1 / 137438953472) ≤ 1
  tot_size : (1 : ℚ) + 8000 * 7 + 8000 ≤ 65536
  quot_size : (8 : ℚ) * (1 / 137438953472) + 8000 ≤ 65536
  quot_bound : (8 : ℚ) * (1 / 137438953472) + 1 / 34359738368 + 8000 ≤ 8001
  scaled_prod_c : (2 : ℚ) * 8001 ≤ 65536
  comp_sub_bd : (1 : ℚ) ≤ 65536
  comp_size_c : (1 / 137438953472 : ℚ) + 1 ≤ 2
  p1_err_c :
    (1 / 137438953472 : ℚ) * 8001 + (8 * (1 / 137438953472) + 1 / 34359738368) +
      1 / 137438953472 + 8000 ≤ 8001
  p2_err_c :
    (8 : ℚ) * (1 / 137438953472) + 1 / 34359738368 + 1 / 137438953472 + 8000 ≤ 8001
  p12_sum_c : (8001 : ℚ) + 8001 ≤ 65536
  comb_err_c :
    (1 / 137438953472 : ℚ) +
      ((1 / 137438953472 * 8001 + (8 * (1 / 137438953472) + 1 / 34359738368) + 1 / 137438953472) +
        (8 * (1 / 137438953472) + 1 / 34359738368 + 1 / 137438953472)) ≤ 1 / 16777216
  mean_wide_c : (1 / 16777216 : ℚ) + 8000 ≤ 8192
  tie_nn : (0 : ℚ) ≤ 8796093 * (2 : ℚ) ^ (-43 : Int)
  tie_le : 8796093 * (2 : ℚ) ^ (-43 : Int) ≤ 1 / 524288
  diff_bd : (8000 : ℚ) + 1 / 524288 ≤ 8192
  rate_one : (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1
  slack_nn : (0 : ℚ) ≤ 1 / 524288
  inv2048_nn : (0 : ℚ) ≤ 1 / 2048
  scale_8000_nn : (0 : ℚ) ≤ 8000
  sub_scaled_nn : (0 : ℚ) ≤ (1 / 2048 : ℚ) + 8192

private theorem pmC : PMConsts := by
  have h1 :
      ((2 : ℚ) ^ (max ((33 : Int) + 1 - Format.binary32.mantissaBits)
        Format.binary32.minExponent) / 2 ≤ 512) ∧
      ((512 : ℚ) + 8589934592 < (2 : ℚ) ^ (34 : Int)) ∧
      ((2 : ℚ) ^ (16 : Int) = 65536) ∧ ((2 : ℚ) ^ (17 : Int) = 131072) ∧
      ((2 : ℚ) ^ (13 : Int) = 8192) ∧ ((2 : ℚ) ^ (14 : Int) = 16384) ∧
      ((2 : ℚ) ^ (20 : Nat) = 1048576) ∧ ((2 : ℚ) ^ (-36 : Int) / 2 = 1 / 137438953472) ∧
      ((4 : ℚ) * (1 / 137438953472) = 1 / 34359738368) ∧
      ((2 : ℚ) ^ (-10 : Int) / 2 = 1 / 2048) ∧ ((2 : ℚ) ^ (-11 : Int) / 2 = 1 / 4096) ∧
      ((2 : ℚ) ^ (-10 : Int) = 1 / 1024) ∧ ((1 / 1024 : ℚ) / 2 = 1 / 2048) ∧
      ((1 / 34359738368 : ℚ) + 65536 < 131072) ∧
      ((1 / 137438953472 : ℚ) ≤ 1 / 34359738368) ∧
      ((8192 : ℚ) * 1048576 = 8589934592) ∧
      (((1 / 2048 : ℚ) + 8192) * 1048576 < (2 : ℚ) ^ (34 : Int)) ∧
      ((8192 : ℚ) < 16384) ∧ ((0 : ℚ) ≤ 1 / 137438953472) ∧
      ((7 : ℚ) * (1 / 137438953472) ≤ 1) ∧ ((1 : ℚ) + 8000 * 7 + 8000 ≤ 65536) ∧
      ((8 : ℚ) * (1 / 137438953472) + 8000 ≤ 65536) ∧
      ((8 : ℚ) * (1 / 137438953472) + 1 / 34359738368 + 8000 ≤ 8001) ∧
      ((2 : ℚ) * 8001 ≤ 65536) ∧ ((1 : ℚ) ≤ 65536) ∧
      ((1 / 137438953472 : ℚ) + 1 ≤ 2) := by
    norm_num [Format.mantissaBits, Format.minExponent]
  have h2 :
      ((1 / 137438953472 : ℚ) * 8001 + (8 * (1 / 137438953472) + 1 / 34359738368) +
        1 / 137438953472 + 8000 ≤ 8001) ∧
      ((8 : ℚ) * (1 / 137438953472) + 1 / 34359738368 + 1 / 137438953472 + 8000 ≤ 8001) ∧
      ((8001 : ℚ) + 8001 ≤ 65536) ∧
      ((1 / 137438953472 : ℚ) +
        ((1 / 137438953472 * 8001 + (8 * (1 / 137438953472) + 1 / 34359738368) +
            1 / 137438953472) +
          (8 * (1 / 137438953472) + 1 / 34359738368 + 1 / 137438953472)) ≤ 1 / 16777216) ∧
      ((1 / 16777216 : ℚ) + 8000 ≤ 8192) ∧
      ((0 : ℚ) ≤ 8796093 * (2 : ℚ) ^ (-43 : Int)) ∧
      (8796093 * (2 : ℚ) ^ (-43 : Int) ≤ 1 / 524288) ∧
      ((8000 : ℚ) + 1 / 524288 ≤ 8192) ∧
      ((1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1) ∧
      ((0 : ℚ) ≤ 1 / 524288) ∧ ((0 : ℚ) ≤ 1 / 2048) ∧
      ((0 : ℚ) ≤ 8000) ∧ ((0 : ℚ) ≤ (1 / 2048 : ℚ) + 8192) := by
    norm_num
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem binary32_rounded_sub_wide (left right : Binary32) (hl : left.Finite) (hr : right.Finite)
    (bound : |numerical32 left - numerical32 right| ≤ 8589934592) :
    (left.sub right).Finite ∧
      Rounded (numerical32 left - numerical32 right) (numerical32 (left.sub right)) := by
  have ln := (model_unpack_format Format.binary32 (by decide) left.bits.toBitVec
    ((model_decoded32_finite left).mpr hl)).1
  have rn := (model_unpack_format Format.binary32 (by decide) right.bits.toBitVec
    ((model_decoded32_finite right).mpr hr)).1
  have operation := model_sub_dyadic_local Format.binary32 (decoded32 left) (decoded32 right)
    ln rn 33 bound
  have error : |unpackedValue (UnpackedFloat.sub Format.binary32
      (decoded32 left) (decoded32 right)) - (numerical32 left - numerical32 right)| ≤ 512 :=
    operation.2.trans pmC.sub_wide_rad
  have fits : ModelFits Format.binary32
      (UnpackedFloat.sub Format.binary32 (decoded32 left) (decoded32 right)) := by
    apply model_fits_of_value_bound Format.binary32 _
      (model_normalized_finite _ _ operation.1) 34 (by decide)
    exact (le_trans (q_abs_le_of_sub error) (add_le_add_right bound 512)).trans pmC.sub_wide_lim.le
  have decoded : decoded32 (left.sub right) =
      UnpackedFloat.sub Format.binary32 (decoded32 left) (decoded32 right) := by
    change unpack Format.binary32 (pack Format.binary32
      (UnpackedFloat.sub Format.binary32 (Float32.Model.ofBits left.bits).unpack
        (Float32.Model.ofBits right.bits).unpack)) = _
    rw [model_ofBits32_decoded left hl, model_ofBits32_decoded right hr]
    exact model_unpack_pack_normalized _ _ operation.1 fits
  constructor
  · apply (model_decoded32_finite _).mp
    rw [decoded]
    exact model_normalized_finite _ _ operation.1
  · have h := rounded_add (decoded32 left) (UnpackedFloat.neg (decoded32 right)) ln
      (model_neg_normalized _ _ rn)
    rw [← model_sub_add_neg, model_neg_value, ← sub_eq_add_neg] at h
    change Rounded _ (unpackedValue (decoded32 (left.sub right)))
    rw [decoded]
    exact h

theorem wide_limit (k : Nat) : (2 : ℚ) ^ ((16 : Int) + (k : Int)) = 65536 * (2 : ℚ) ^ k := by
  rw [zpow_add₀ two_ne_zero, zpow_natCast, pmC.pow16]

theorem wide_radius (k : Nat) :
    (2 : ℚ) ^ (max ((16 : Int) + (k : Int) + 1 - Format.binary64.mantissaBits)
      Format.binary64.minExponent) / 2 = 1 / 137438953472 * (2 : ℚ) ^ k := by
  have exponent : max ((16 : Int) + (k : Int) + 1 - Format.binary64.mantissaBits)
      Format.binary64.minExponent = (-36 : Int) + (k : Int) := by
    have mantissa : (Format.binary64.mantissaBits : Int) = 53 := by decide
    have least : Format.binary64.minExponent = -1074 := by decide
    rw [mantissa, least]
    omega
  rw [exponent, zpow_add₀ two_ne_zero, zpow_natCast, mul_div_right_comm, pmC.pow_n36_div2]

theorem wide_fits (value : UnpackedFloat) (exactValue : ℚ) (k : Nat) (small : k ≤ 20)
    (normal : ModelNormalized Format.binary64 value)
    (bound : |exactValue| ≤ 65536 * (2 : ℚ) ^ k)
    (error : |unpackedValue value - exactValue| ≤ 1 / 34359738368 * (2 : ℚ) ^ k) :
    ModelFits Format.binary64 value := by
  have positive : (0 : ℚ) < (2 : ℚ) ^ k := pow_pos zero_lt_two k
  apply model_fits_of_value_bound Format.binary64 value
    (model_normalized_finite _ _ normal) ((17 : Int) + (k : Int))
  · have bias : (Format.binary64.exponentBias : Int) = 1023 := by decide
    have fraction : (Format.binary64.mantissaBitsWithoutImplicit : Int) = 52 := by decide
    have width : Format.binary64.exponentBits = 11 := by decide
    rw [bias, fraction, width]
    omega
  · rw [zpow_add₀ two_ne_zero, zpow_natCast, pmC.pow17]
    have h1 := (q_abs_le_of_sub error).trans (add_le_add_right bound _)
    rw [← add_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right pmC.wide_fits_c.le positive.le)

theorem binary64_add_scaled (left right : Binary64) (k : Nat) (small : k ≤ 20)
    (leftFinite : left.Finite) (rightFinite : right.Finite)
    (bound : |numerical64 left + numerical64 right| ≤ 65536 * (2 : ℚ) ^ k) :
    (left.add right).Finite ∧
      |numerical64 (left.add right) - (numerical64 left + numerical64 right)| ≤
        1 / 137438953472 * (2 : ℚ) ^ k := by
  have positive : (0 : ℚ) < (2 : ℚ) ^ k := pow_pos zero_lt_two k
  have leftNormal := (model_unpack_format Format.binary64 (by decide) left.bits.toBitVec
    ((model_decoded64_finite left).mpr leftFinite)).1
  have rightNormal := (model_unpack_format Format.binary64 (by decide) right.bits.toBitVec
    ((model_decoded64_finite right).mpr rightFinite)).1
  have localProof := model_add_dyadic_local Format.binary64 (decoded64 left) (decoded64 right)
    leftNormal rightNormal ((16 : Int) + (k : Int)) (by rw [wide_limit]; exact bound)
  have error : |unpackedValue (UnpackedFloat.add Format.binary64 (decoded64 left)
      (decoded64 right)) - (numerical64 left + numerical64 right)| ≤
      1 / 137438953472 * (2 : ℚ) ^ k := by
    have result := localProof.2
    rw [wide_radius] at result
    exact result
  have fits := wide_fits _ _ k small localProof.1 bound
    (error.trans (mul_le_mul_of_nonneg_right pmC.rad_le_div positive.le))
  have exactDecoded := model_add64_decoded left right leftFinite rightFinite localProof.1 fits
  refine ⟨?_, ?_⟩
  · apply (model_decoded64_finite _).mp
    rw [exactDecoded]
    exact model_normalized_finite _ _ localProof.1
  · change |unpackedValue (decoded64 (left.add right)) - _| ≤ _
    rw [exactDecoded]
    exact error

theorem binary64_mul_scaled (left right : Binary64) (k : Nat) (small : k ≤ 20)
    (leftFinite : left.Finite) (rightFinite : right.Finite)
    (bound : |numerical64 left * numerical64 right| ≤ 65536 * (2 : ℚ) ^ k) :
    (left.mul right).Finite ∧
      |numerical64 (left.mul right) - numerical64 left * numerical64 right| ≤
        1 / 137438953472 * (2 : ℚ) ^ k := by
  have positive : (0 : ℚ) < (2 : ℚ) ^ k := pow_pos zero_lt_two k
  have leftNormal := (model_unpack_format Format.binary64 (by decide) left.bits.toBitVec
    ((model_decoded64_finite left).mpr leftFinite)).1
  have rightNormal := (model_unpack_format Format.binary64 (by decide) right.bits.toBitVec
    ((model_decoded64_finite right).mpr rightFinite)).1
  have localProof := model_mul_dyadic_local Format.binary64 (decoded64 left) (decoded64 right)
    leftNormal rightNormal ((16 : Int) + (k : Int)) (by rw [wide_limit]; exact bound)
  have error : |unpackedValue (UnpackedFloat.mul Format.binary64 (decoded64 left)
      (decoded64 right)) - numerical64 left * numerical64 right| ≤
      1 / 137438953472 * (2 : ℚ) ^ k := by
    have result := localProof.2
    rw [wide_radius] at result
    exact result
  have fits := wide_fits _ _ k small localProof.1 bound
    (error.trans (mul_le_mul_of_nonneg_right pmC.rad_le_div positive.le))
  have exactDecoded := model_mul64_decoded left right leftFinite rightFinite localProof.1 fits
  refine ⟨?_, ?_⟩
  · apply (model_decoded64_finite _).mp
    rw [exactDecoded]
    exact model_normalized_finite _ _ localProof.1
  · change |unpackedValue (decoded64 (left.mul right)) - _| ≤ _
    rw [exactDecoded]
    exact error

theorem binary64_div_scaled (left right : Binary64) (k : Nat) (small : k ≤ 20)
    (leftFinite : left.Finite) (rightFinite : right.Finite) (nonzero : numerical64 right ≠ 0)
    (bound : |numerical64 left / numerical64 right| ≤ 65536 * (2 : ℚ) ^ k) :
    (left.div right).Finite ∧
      |numerical64 (left.div right) - numerical64 left / numerical64 right| ≤
        1 / 34359738368 * (2 : ℚ) ^ k := by
  have leftNormal := (model_unpack_format Format.binary64 (by decide) left.bits.toBitVec
    ((model_decoded64_finite left).mpr leftFinite)).1
  have rightNormal := (model_unpack_format Format.binary64 (by decide) right.bits.toBitVec
    ((model_decoded64_finite right).mpr rightFinite)).1
  have localProof := model_div_dyadic_local Format.binary64 (decoded64 left) (decoded64 right)
    leftNormal rightNormal nonzero ((16 : Int) + (k : Int)) (by rw [wide_limit]; exact bound)
  have error : |unpackedValue (UnpackedFloat.div Format.binary64 (decoded64 left)
      (decoded64 right)) - numerical64 left / numerical64 right| ≤
      1 / 34359738368 * (2 : ℚ) ^ k := by
    have result := localProof.2
    have scaled : 2 * (2 : ℚ) ^ (max ((16 : Int) + (k : Int) + 1 -
        Format.binary64.mantissaBits) Format.binary64.minExponent) =
        1 / 34359738368 * (2 : ℚ) ^ k := by
      have h4 := congrArg (4 * ·) (wide_radius k)
      rw [← mul_assoc, pmC.mul4_rad, show (4 : ℚ) * ((2 : ℚ) ^ (max ((16 : Int) + (k : Int) + 1 -
          Format.binary64.mantissaBits) Format.binary64.minExponent) / 2) =
          2 * (2 : ℚ) ^ (max ((16 : Int) + (k : Int) + 1 -
            Format.binary64.mantissaBits) Format.binary64.minExponent) by
        rw [← mul_div_assoc, mul_div_right_comm, show (4 : ℚ) / 2 = 2 by norm_num]] at h4
      exact h4
    rw [scaled] at result
    exact result
  have fits := wide_fits _ _ k small localProof.1 bound error
  have exactDecoded := model_div64_decoded left right leftFinite rightFinite localProof.1 fits
  refine ⟨?_, ?_⟩
  · apply (model_decoded64_finite _).mp
    rw [exactDecoded]
    exact model_normalized_finite _ _ localProof.1
  · change |unpackedValue (decoded64 (left.div right)) - _| ≤ _
    rw [exactDecoded]
    exact error

theorem binary32_sub_scaled (left right : Binary32) (k : Nat) (small : k ≤ 20)
    (leftFinite : left.Finite) (rightFinite : right.Finite)
    (bound : |numerical32 left - numerical32 right| ≤ 8192 * (2 : ℚ) ^ k) :
    (left.sub right).Finite ∧
      Rounded (numerical32 left - numerical32 right) (numerical32 (left.sub right)) ∧
      |numerical32 (left.sub right) - (numerical32 left - numerical32 right)| ≤
        1 / 2048 * (2 : ℚ) ^ k := by
  have top : (2 : ℚ) ^ k ≤ 1048576 := by
    have h : (2 : ℚ) ^ k ≤ (2 : ℚ) ^ 20 := pow_le_pow_right₀ one_le_two small
    rwa [pmC.pow20] at h
  have rounded := binary32_rounded_sub_wide left right leftFinite rightFinite
    (bound.trans (by rw [← pmC.sub_scaled_top]; exact mul_le_mul_of_nonneg_left top (by norm_num)))
  have ln := (model_unpack_format Format.binary32 (by decide) left.bits.toBitVec
    ((model_decoded32_finite left).mpr leftFinite)).1
  have rn := (model_unpack_format Format.binary32 (by decide) right.bits.toBitVec
    ((model_decoded32_finite right).mpr rightFinite)).1
  have limit : (2 : ℚ) ^ ((13 : Int) + (k : Int)) = 8192 * (2 : ℚ) ^ k := by
    rw [zpow_add₀ two_ne_zero, zpow_natCast, pmC.pow13]
  have operation := model_sub_dyadic_local Format.binary32 (decoded32 left) (decoded32 right)
    ln rn ((13 : Int) + (k : Int)) (by rw [limit]; exact bound)
  have radius : (2 : ℚ) ^ (max ((13 : Int) + (k : Int) + 1 - Format.binary32.mantissaBits)
      Format.binary32.minExponent) / 2 = 1 / 2048 * (2 : ℚ) ^ k := by
    have exponent : max ((13 : Int) + (k : Int) + 1 - Format.binary32.mantissaBits)
        Format.binary32.minExponent = (-10 : Int) + (k : Int) := by
      have mantissa : (Format.binary32.mantissaBits : Int) = 24 := by decide
      have least : Format.binary32.minExponent = -149 := by decide
      rw [mantissa, least]
      omega
    rw [exponent, zpow_add₀ two_ne_zero, zpow_natCast, mul_div_right_comm, pmC.pow_n10_div2]
  have error := operation.2
  rw [radius] at error
  have fits : ModelFits Format.binary32
      (UnpackedFloat.sub Format.binary32 (decoded32 left) (decoded32 right)) := by
    apply model_fits_of_value_bound Format.binary32 _
      (model_normalized_finite _ _ operation.1) 34 (by decide)
    have h1 := (q_abs_le_of_sub error).trans (add_le_add_right bound _)
    rw [← add_mul] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_left top pmC.sub_scaled_nn)).trans
      pmC.sub_scaled_fits.le
  have decoded : decoded32 (left.sub right) =
      UnpackedFloat.sub Format.binary32 (decoded32 left) (decoded32 right) := by
    change unpack Format.binary32 (pack Format.binary32
      (UnpackedFloat.sub Format.binary32 (Float32.Model.ofBits left.bits).unpack
        (Float32.Model.ofBits right.bits).unpack)) = _
    rw [model_ofBits32_decoded left leftFinite, model_ofBits32_decoded right rightFinite]
    exact model_unpack_pack_normalized _ _ operation.1 fits
  refine ⟨rounded.1, rounded.2, ?_⟩
  change |unpackedValue (decoded32 (left.sub right)) - _| ≤ _
  rw [decoded]
  exact error

theorem binary32_add_scaled (left right : Binary32) (k : Nat) (small : k ≤ 20)
    (leftFinite : left.Finite) (rightFinite : right.Finite)
    (bound : |numerical32 left + numerical32 right| < 8192 * (2 : ℚ) ^ k) :
    (left.add right).Finite ∧
      |numerical32 (left.add right) - (numerical32 left + numerical32 right)| ≤
        1 / 4096 * (2 : ℚ) ^ k := by
  have limit : (2 : ℚ) ^ ((13 : Int) + (k : Int)) = 8192 * (2 : ℚ) ^ k := by
    rw [zpow_add₀ two_ne_zero, zpow_natCast, pmC.pow13]
  have sum := AcornVerif.CurrentPrediction.binary32_add_finite_strict_error left right
    leftFinite rightFinite ((13 : Int) + (k : Int)) (by omega) (by rw [limit]; exact bound)
  have radius : (2 : ℚ) ^ (max ((13 : Int) + (k : Int) - 24) (-149)) / 2 =
      1 / 4096 * (2 : ℚ) ^ k := by
    have exponent : max ((13 : Int) + (k : Int) - 24) (-149) = (-11 : Int) + (k : Int) := by omega
    rw [exponent, zpow_add₀ two_ne_zero, zpow_natCast, mul_div_right_comm, pmC.pow_n11_div2]
  have error := sum.2
  rw [radius] at error
  exact ⟨sum.1, error⟩

set_option exponentiation.threshold 1200 in
theorem exponent_field (value : Binary64) (k : Nat) (finite : value.Finite)
    (bound : |numerical64 value| ≤ 8192 * (2 : ℚ) ^ k) :
    (((value.bits >>> 52) &&& 0x7ff) : UInt64).toNat ≤ 1036 + k := by
  by_contra large
  have fields := Conversion.fields64_decomposition value
  have least : (1037 + k) * 2 ^ 52 ≤ value.magnitude := by
    rw [fields]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_add_right _ _)
  have units := (fieldUnits_order 52 ((1037 + k) * 2 ^ 52) value.magnitude).mpr least
  have exact : fieldUnits 52 ((1037 + k) * 2 ^ 52) = 2 ^ (1088 + k) := by
    unfold fieldUnits
    have quotient : (1037 + k) * 2 ^ 52 / 2 ^ 52 = 1037 + k :=
      Nat.mul_div_cancel _ (by decide)
    have remainder : (1037 + k) * 2 ^ 52 % 2 ^ 52 = 0 := Nat.mul_mod_left _ _
    simp only [quotient, remainder, Nat.add_zero]
    have nonzero : ¬ (1037 + k = 0) := by omega
    simp only [nonzero, ↓reduceIte]
    rw [show 1037 + k - 1 = 1036 + k by omega, ← Nat.pow_add]
    congr 1
    omega
  rw [exact] at units
  have size := numerical64_abs_units value finite
  have cast : ((2 ^ (1088 + k) : Nat) : ℚ) ≤ (fieldUnits 52 value.magnitude : ℚ) :=
    Nat.cast_le.mpr units
  have positive : (0 : ℚ) < (2 : ℚ) ^ (-1074 : Int) := zpow_pos zero_lt_two _
  have scaled := mul_le_mul_of_nonneg_right cast positive.le
  rw [← size] at scaled
  have power : ((2 ^ (1088 + k) : Nat) : ℚ) * (2 : ℚ) ^ (-1074 : Int) = 16384 * (2 : ℚ) ^ k := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, mul_comm ((2 : ℚ) ^ 1088), mul_assoc,
      ← zpow_natCast (2 : ℚ) 1088, ← zpow_add₀ two_ne_zero,
      show ((1088 : Nat) : Int) + -1074 = 14 by rfl, pmC.pow14, mul_comm]
  rw [power] at scaled
  exact not_lt_of_ge (scaled.trans bound)
    (mul_lt_mul_of_pos_right pmC.exp_lt (pow_pos zero_lt_two k))

set_option exponentiation.threshold 1200 in
theorem narrow_scaled (value : Binary64) (k : Nat) (small : k ≤ 20) (finite : value.Finite)
    (bound : |numerical64 value| ≤ 8192 * (2 : ℚ) ^ k) :
    (Conversion.narrow value).Finite ∧
      |numerical32 (Conversion.narrow value) - numerical64 value| ≤
        1 / 2048 * (2 : ℚ) ^ k := by
  have exponent := exponent_field value k finite bound
  have resultFinite : (Conversion.narrow value).Finite := by
    apply (Conversion.narrow_finite_iff value finite).mpr
    rw [Conversion.normalExponent_exact _ _ (by omega)]
    split <;> omega
  refine ⟨resultFinite, ?_⟩
  have distance := Conversion.narrow_finite_distance value finite resultFinite
  have unit : Conversion.narrowUnit value ≤ 2 ^ (1064 + k) := by
    unfold Conversion.narrowUnit
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have signs : unpackSign (spec := Format.binary32) (Conversion.narrow value).bits.toBitVec =
      unpackSign (spec := Format.binary64) value.bits.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    change ((Conversion.narrow value).bits.toNat >>> 31) % 2 = (value.bits.toNat >>> 63) % 2
    simp only [Nat.shiftRight_eq_div_pow]
    rw [Conversion.narrow_sign value finite]
  rw [numerical64_units value finite, numerical32_units _ resultFinite, signs]
  have lower : (2 * (Conversion.magnitudeUnits64 value : ℚ)) ≤
      2 * (Conversion.magnitudeUnits32 (Conversion.narrow value) : ℚ) +
        (2 : ℚ) ^ (1064 + k) := by
    have cast := Nat.cast_le (α := ℚ).mpr (le_trans distance.1 (Nat.add_le_add_left unit _))
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at cast
    exact cast
  have upper : (2 * (Conversion.magnitudeUnits32 (Conversion.narrow value) : ℚ)) ≤
      2 * (Conversion.magnitudeUnits64 value : ℚ) + (2 : ℚ) ^ (1064 + k) := by
    have cast := Nat.cast_le (α := ℚ).mpr (le_trans distance.2 (Nat.add_le_add_left unit _))
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at cast
    exact cast
  have scale : (2 : ℚ) ^ (1064 + k) * (2 : ℚ) ^ (-1074 : Int) = 1 / 1024 * (2 : ℚ) ^ k := by
    rw [pow_add, mul_comm ((2 : ℚ) ^ 1064), mul_assoc, ← zpow_natCast (2 : ℚ) 1064,
      ← zpow_add₀ two_ne_zero, show ((1064 : Nat) : Int) + -1074 = -10 by rfl,
      pmC.pow_n10, mul_comm]
  have positive : (0 : ℚ) < (2 : ℚ) ^ (-1074 : Int) := zpow_pos zero_lt_two _
  have gap : |(Conversion.magnitudeUnits32 (Conversion.narrow value) : ℚ) -
      (Conversion.magnitudeUnits64 value : ℚ)| * (2 : ℚ) ^ (-1074 : Int) ≤
      1 / 2048 * (2 : ℚ) ^ k := by
    have close : |(Conversion.magnitudeUnits32 (Conversion.narrow value) : ℚ) -
        (Conversion.magnitudeUnits64 value : ℚ)| ≤ (2 : ℚ) ^ (1064 + k) / 2 := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · rw [← neg_div, div_le_iff₀ zero_lt_two, mul_comm _ (2 : ℚ), mul_sub, neg_le_sub_iff_le_add]
        exact lower
      · rw [le_div_iff₀ zero_lt_two, mul_comm _ (2 : ℚ), mul_sub, sub_le_iff_le_add']
        exact upper
    have h1 := mul_le_mul_of_nonneg_right close positive.le
    rwa [div_mul_eq_mul_div, scale, mul_div_right_comm, pmC.div2_1024] at h1
  have factor : signCoefficient (Sign.ofBitVec (unpackSign (spec := Format.binary64)
        value.bits.toBitVec)) *
        (Conversion.magnitudeUnits32 (Conversion.narrow value) : ℚ) * (2 : ℚ) ^ (-1074 : Int) -
      signCoefficient (Sign.ofBitVec (unpackSign (spec := Format.binary64)
        value.bits.toBitVec)) * (Conversion.magnitudeUnits64 value : ℚ) *
        (2 : ℚ) ^ (-1074 : Int) =
      signCoefficient (Sign.ofBitVec (unpackSign (spec := Format.binary64)
        value.bits.toBitVec)) *
        (((Conversion.magnitudeUnits32 (Conversion.narrow value) : ℚ) -
          (Conversion.magnitudeUnits64 value : ℚ)) * (2 : ℚ) ^ (-1074 : Int)) := by
    rw [mul_assoc, mul_assoc, ← mul_sub, ← sub_mul]
  rw [factor, abs_mul, abs_mul, abs_of_pos positive]
  have unitSign : |signCoefficient (Sign.ofBitVec (unpackSign (spec := Format.binary64)
      value.bits.toBitVec))| = 1 := by
    cases Sign.ofBitVec (unpackSign (spec := Format.binary64) value.bits.toBitVec)
    · rw [signCoefficient, abs_neg, abs_one]
    · exact abs_one
  rw [unitSign, one_mul]
  exact gap

theorem fold_choice_member {α : Type} (choose : α → α → α)
    (either : ∀ kept item, choose kept item = kept ∨ choose kept item = item)
    (items : List α) (first : α) : items.foldl choose first ∈ first :: items := by
  induction items generalizing first with
  | nil => exact List.mem_cons_self
  | cons head tail ih =>
    have inner := ih (choose first head)
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp inner with same | later
    · rcases either first head with kept | taken
      · rw [same, kept]
        exact List.mem_cons_self
      · rw [same, taken]
        exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later)

theorem fold_best_dominates (words : List Binary32) (first : Binary32)
    (finite : ∀ word ∈ first :: words, word.Finite) :
    ∀ word ∈ first :: words, numerical32 word ≤ numerical32
      (words.foldl (fun best value => if best.less value then value else best) first) := by
  induction words generalizing first with
  | nil =>
    intro word member
    rw [List.mem_singleton.mp member]
    exact le_rfl
  | cons head tail ih =>
    intro word member
    have firstFinite := finite first List.mem_cons_self
    have headFinite := finite head (List.mem_cons_of_mem _ List.mem_cons_self)
    have compare := numerical32_less first head firstFinite headFinite
    have chosenFinite : (if first.less head then head else first).Finite := by
      split <;> assumption
    have rest : ∀ other ∈ (if first.less head then head else first) :: tail,
        other.Finite := by
      intro other inside
      rcases List.mem_cons.mp inside with same | later
      · rw [same]
        exact chosenFinite
      · exact finite other (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later))
    have tailBound := ih (if first.less head then head else first) rest
    have chosenBound := tailBound (if first.less head then head else first) List.mem_cons_self
    have firstLe : numerical32 first ≤
        numerical32 (if first.less head then head else first) := by
      split
      · rename_i less
        rw [compare] at less
        exact le_of_lt (of_decide_eq_true less)
      · exact le_rfl
    have headLe : numerical32 head ≤
        numerical32 (if first.less head then head else first) := by
      split
      · exact le_rfl
      · rename_i notLess
        rw [compare] at notLess
        exact not_lt.mp (of_decide_eq_false (Bool.eq_false_iff.mpr notLess))
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp member with same | later
    · rw [same]
      exact le_trans firstLe chosenBound
    · rcases List.mem_cons.mp later with same | inTail
      · rw [same]
        exact le_trans headLe chosenBound
      · exact tailBound word (List.mem_cons_of_mem _ inTail)

variable {count : Word.Count}

theorem snapshot_words (snapshot : PolicySnapshot count) :
    snapshot.values.toList =
      snapshot.values.get (firstAction count) :: snapshot.values.toList.drop 1 := by
  have positive : 0 < snapshot.values.toList.length := by
    rw [Vector.length_toList]
    exact count.positive
  have head := List.drop_eq_getElem_cons positive
  rw [List.drop_zero] at head
  rw [head]
  exact congrArg (· :: _) (by rw [vector_get]; rfl)

theorem snapshot_member (snapshot : PolicySnapshot count) (word : Binary32) :
    word ∈ snapshot.values.toList ↔ ∃ action, word = snapshot.values.get action := by
  constructor
  · intro inside
    obtain ⟨index, bound, same⟩ := List.mem_iff_getElem.mp inside
    rw [Vector.length_toList] at bound
    exact ⟨⟨index, bound⟩, by rw [vector_get, ← same, Vector.getElem_toList]⟩
  · rintro ⟨action, rfl⟩
    exact List.mem_iff_getElem.mpr ⟨action.val, by rw [Vector.length_toList]; exact action.isLt,
      by rw [vector_get, Vector.getElem_toList]⟩

theorem best_spec (snapshot : PolicySnapshot count)
    (finite : ∀ action, (snapshot.values.get action).Finite) :
    (∃ action, snapshot.best = snapshot.values.get action) ∧
      ∀ action, numerical32 (snapshot.values.get action) ≤ numerical32 snapshot.best := by
  rw [PolicySnapshot.best_less]
  have words := snapshot_words snapshot
  have allFinite : ∀ word ∈ snapshot.values.get (firstAction count) ::
      snapshot.values.toList.drop 1, word.Finite := by
    intro word inside
    rw [← words] at inside
    obtain ⟨action, rfl⟩ := (snapshot_member snapshot word).mp inside
    exact finite action
  have member := fold_choice_member
    (fun best value : Binary32 => if best.less value then value else best)
    (fun kept item => by by_cases less : kept.less item <;> simp [less])
    (snapshot.values.toList.drop 1) (snapshot.values.get (firstAction count))
  rw [← words] at member
  refine ⟨(snapshot_member snapshot _).mp member, fun action => ?_⟩
  exact fold_best_dominates (snapshot.values.toList.drop 1)
    (snapshot.values.get (firstAction count)) allFinite (snapshot.values.get action)
    (by rw [← words]; exact (snapshot_member snapshot _).mpr ⟨action, rfl⟩)

theorem saturate_hull (value lower upper : Binary32) (lowerFinite : lower.Finite)
    (upperFinite : upper.Finite) :
    (value.saturate lower upper).Finite ∧
      |numerical32 (value.saturate lower upper)| ≤
        max |numerical32 lower| |numerical32 upper| := by
  rw [Binary32.saturate_eq_less]
  split
  · exact ⟨lowerFinite, le_max_left _ _⟩
  · split
    · exact ⟨upperFinite, le_max_right _ _⟩
    · rename_i notLow notHigh
      have notNaN : value.isNaN = false := by
        cases nan : value.isNaN
        · rfl
        · simp [nan] at notLow
      have keys : lower.key ≤ value.key ∧ value.key ≤ upper.key := by
        simp only [Binary32.less_eq_key, notNaN, Binary32.finite_not_nan lower lowerFinite,
          Binary32.finite_not_nan upper upperFinite, Bool.not_false, Bool.true_and,
          Bool.false_or, decide_eq_true_eq] at notLow notHigh
        omega
      have finite : value.Finite := by
        have low : lower.magnitude < 0x7f800000 := lowerFinite
        have high : upper.magnitude < 0x7f800000 := upperFinite
        have lowKey : -(lower.magnitude : Int) ≤ lower.key := by
          simp only [Binary32.key_eq_negative]
          split <;> omega
        have highKey : upper.key ≤ (upper.magnitude : Int) := by
          simp only [Binary32.key_eq_negative]
          split <;> omega
        have valueKey : value.key = (value.magnitude : Int) ∨
            value.key = -(value.magnitude : Int) := by
          simp only [Binary32.key_eq_negative]
          split
          · exact Or.inr rfl
          · exact Or.inl rfl
        change value.magnitude < 0x7f800000
        omega
      have low := (numerical32_order lower value lowerFinite finite).mpr keys.1
      have high := (numerical32_order value upper finite upperFinite).mpr keys.2
      exact ⟨finite, abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans low),
        (high.trans (le_abs_self _)).trans (le_max_right _ _)⟩⟩

theorem expected_bound (snapshot : PolicySnapshot count) (radius : ℚ)
    (bounded : ∀ action, (snapshot.values.get action).Finite ∧
      |numerical32 (snapshot.values.get action)| ≤ radius) :
    snapshot.expected.Finite ∧ |numerical32 snapshot.expected| ≤ radius := by
  have lowerMember := fold_choice_member
    (fun lo v : Binary32 => if v.less lo then v else lo)
    (fun kept item => by by_cases less : item.less kept <;> simp [less])
    snapshot.values.toList (snapshot.values.get (firstAction count))
  have lowerWord : ∃ action,
      snapshot.values.toList.foldl (fun lo v : Binary32 => if v.less lo then v else lo)
        (snapshot.values.get (firstAction count)) = snapshot.values.get action := by
    rcases List.mem_cons.mp lowerMember with same | inside
    · exact ⟨firstAction count, same⟩
    · exact (snapshot_member snapshot _).mp inside
  obtain ⟨low, lowerSame⟩ := lowerWord
  obtain ⟨high, upperSame⟩ := (best_spec snapshot fun action => (bounded action).1).1
  have hull : ∀ word : Binary32,
      (word.saturate (snapshot.values.get low) (snapshot.values.get high)).Finite ∧
        |numerical32 (word.saturate (snapshot.values.get low) (snapshot.values.get high))| ≤
          radius := by
    intro word
    have inside := saturate_hull word _ _ (bounded low).1 (bounded high).1
    exact ⟨inside.1, le_trans inside.2 (max_le (bounded low).2 (bounded high).2)⟩
  rw [PolicySnapshot.expected_def]
  simp only [lowerSame, upperSame]
  exact hull _

theorem fold_least_dominated (words : List Binary32) (first : Binary32)
    (finite : ∀ word ∈ first :: words, word.Finite) :
    ∀ word ∈ first :: words, numerical32
      (words.foldl (fun lo value => if value.less lo then value else lo) first) ≤
        numerical32 word := by
  induction words generalizing first with
  | nil =>
    intro word member
    rw [List.mem_singleton.mp member]
    exact le_rfl
  | cons head tail ih =>
    intro word member
    have firstFinite := finite first List.mem_cons_self
    have headFinite := finite head (List.mem_cons_of_mem _ List.mem_cons_self)
    have compare := numerical32_less head first headFinite firstFinite
    have chosenFinite : (if head.less first then head else first).Finite := by
      split <;> assumption
    have rest : ∀ other ∈ (if head.less first then head else first) :: tail,
        other.Finite := by
      intro other inside
      rcases List.mem_cons.mp inside with same | later
      · rw [same]
        exact chosenFinite
      · exact finite other (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later))
    have tailBound := ih (if head.less first then head else first) rest
    have chosenBound := tailBound (if head.less first then head else first) List.mem_cons_self
    have firstLe : numerical32 (if head.less first then head else first) ≤
        numerical32 first := by
      split
      · rename_i less
        rw [compare] at less
        exact le_of_lt (of_decide_eq_true less)
      · exact le_rfl
    have headLe : numerical32 (if head.less first then head else first) ≤
        numerical32 head := by
      split
      · exact le_rfl
      · rename_i notLess
        rw [compare] at notLess
        exact not_lt.mp (of_decide_eq_false (Bool.eq_false_iff.mpr notLess))
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp member with same | later
    · rw [same]
      exact le_trans chosenBound firstLe
    · rcases List.mem_cons.mp later with same | inTail
      · rw [same]
        exact le_trans chosenBound headLe
      · exact tailBound word (List.mem_cons_of_mem _ inTail)

theorem least_spec (snapshot : PolicySnapshot count)
    (finite : ∀ action, (snapshot.values.get action).Finite) :
    (∃ action, snapshot.values.toList.foldl (fun lo value : Binary32 =>
        if value.less lo then value else lo) (snapshot.values.get (firstAction count)) =
          snapshot.values.get action) ∧
      ∀ action, numerical32 (snapshot.values.toList.foldl (fun lo value : Binary32 =>
        if value.less lo then value else lo) (snapshot.values.get (firstAction count))) ≤
          numerical32 (snapshot.values.get action) := by
  have allFinite : ∀ word ∈ snapshot.values.get (firstAction count) ::
      snapshot.values.toList, word.Finite := by
    intro word inside
    rcases List.mem_cons.mp inside with same | later
    · rw [same]
      exact finite _
    · obtain ⟨action, rfl⟩ := (snapshot_member snapshot word).mp later
      exact finite action
  have member := fold_choice_member
    (fun lo value : Binary32 => if value.less lo then value else lo)
    (fun kept item => by by_cases less : item.less kept <;> simp [less])
    snapshot.values.toList (snapshot.values.get (firstAction count))
  constructor
  · rcases List.mem_cons.mp member with same | inside
    · exact ⟨firstAction count, same⟩
    · exact (snapshot_member snapshot _).mp inside
  · intro action
    exact fold_least_dominated snapshot.values.toList (snapshot.values.get (firstAction count))
      allFinite (snapshot.values.get action)
      (List.mem_cons_of_mem _ ((snapshot_member snapshot _).mpr ⟨action, rfl⟩))

theorem saturate_numeric (value lower upper : Binary32) (finite : value.Finite)
    (lowerFinite : lower.Finite) (upperFinite : upper.Finite)
    (ordered : numerical32 lower ≤ numerical32 upper) :
    numerical32 (value.saturate lower upper) =
      max (min (numerical32 value) (numerical32 upper)) (numerical32 lower) := by
  have low := numerical32_less value lower finite lowerFinite
  have high := numerical32_less upper value upperFinite finite
  rw [Binary32.saturate_eq_less]
  rw [Binary32.finite_not_nan value finite, low, high]
  simp only [Bool.false_or, decide_eq_true_eq]
  split
  · rename_i below
    exact (max_eq_right (le_trans (min_le_left _ _) (le_of_lt below))).symm
  · split
    · rename_i above
      rw [min_eq_right (le_of_lt above)]
      exact (max_eq_left ordered).symm
    · rename_i notBelow notAbove
      rw [min_eq_left (not_lt.mp notAbove)]
      exact (max_eq_left (not_lt.mp notBelow)).symm

theorem clamp_closer (value lower upper point : ℚ) (above : lower ≤ point)
    (below : point ≤ upper) :
    |max (min value upper) lower - point| ≤ |value - point| := by
  apply abs_le.mpr
  refine ⟨?_, ?_⟩
  · rcases le_total value upper with inside | outside
    · rw [min_eq_left inside]
      exact (neg_abs_le _).trans (sub_le_sub_right (le_max_left value lower) point)
    · rw [min_eq_right outside]
      exact (neg_nonpos.mpr (abs_nonneg _)).trans
        ((sub_nonneg.mpr below).trans (sub_le_sub_right (le_max_left upper lower) point))
  · rcases le_total (min value upper) lower with small | large
    · rw [max_eq_right small]
      exact (sub_nonpos.mpr above).trans (abs_nonneg _)
    · rw [max_eq_left large]
      exact (sub_le_sub_right (min_le_left value upper) point).trans (le_abs_self _)

def wideRadius : ℚ := 1 / 137438953472

theorem product_error (first second firstExact secondExact firstError secondError
    secondSize firstSize : ℚ) (firstClose : |first - firstExact| ≤ firstError)
    (secondClose : |second - secondExact| ≤ secondError) (secondBound : |second| ≤ secondSize)
    (firstBound : |firstExact| ≤ firstSize) :
    |first * second - firstExact * secondExact| ≤
      firstError * secondSize + firstSize * secondError := by
  have split : first * second - firstExact * secondExact =
      (first - firstExact) * second + firstExact * (second - secondExact) := by
    rw [sub_mul, mul_sub, sub_add_sub_cancel]
  rw [split]
  have triangle := abs_add_le ((first - firstExact) * second)
    (firstExact * (second - secondExact))
  rw [abs_mul, abs_mul] at triangle
  have left : |first - firstExact| * |second| ≤ firstError * secondSize :=
    mul_le_mul firstClose secondBound (abs_nonneg _) (le_trans (abs_nonneg _) firstClose)
  have right : |firstExact| * |second - secondExact| ≤ firstSize * secondError :=
    mul_le_mul firstBound secondClose (abs_nonneg _) (le_trans (abs_nonneg _) firstBound)
  exact triangle.trans (add_le_add left right)

theorem sum_between (words : List Binary32) (lower upper : ℚ)
    (each : ∀ word ∈ words, lower ≤ numerical32 word ∧ numerical32 word ≤ upper) :
    (words.length : ℚ) * lower ≤ (words.map numerical32).sum ∧
      (words.map numerical32).sum ≤ (words.length : ℚ) * upper := by
  induction words with
  | nil =>
    rw [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, zero_mul, zero_mul]
    exact ⟨le_rfl, le_rfl⟩
  | cons head rest ih =>
    have first := each head List.mem_cons_self
    have tail := ih fun word member => each word (List.mem_cons_of_mem _ member)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]
    rw [add_comm ((rest.length : ℚ) * lower), add_comm ((rest.length : ℚ) * upper)]
    exact ⟨add_le_add first.1 tail.1, add_le_add first.2 tail.2⟩

theorem totals_spec (threshold : Binary32) (words : List Binary32) (k : Nat) (small : k ≤ 20)
    (bounded : ∀ word ∈ words, word.Finite ∧ |numerical32 word| ≤ 8000 * (2 : ℚ) ^ k) :
    ∀ (all tied : Binary64) (tiedCount terms : Nat) (allExact tiedExact : ℚ),
      terms + words.length ≤ 8 → all.Finite → tied.Finite →
      |numerical64 all - allExact| ≤ (terms : ℚ) * (wideRadius * (2 : ℚ) ^ k) →
      |numerical64 tied - tiedExact| ≤ (terms : ℚ) * (wideRadius * (2 : ℚ) ^ k) →
      |allExact| ≤ 8000 * ((2 : ℚ) ^ k * (terms : ℚ)) →
      |tiedExact| ≤ 8000 * ((2 : ℚ) ^ k * (terms : ℚ)) →
      (words.foldl (fun (x : Binary64 × Binary64 × Nat) (v : Binary32) =>
          match x with
          | (all, tied, n) => (all.add (Conversion.widen v),
            if threshold.lessOrEqual v then tied.add (Conversion.widen v) else tied,
            if threshold.lessOrEqual v then n + 1 else n)) (all, tied, tiedCount)).1.Finite ∧
        (words.foldl (fun (x : Binary64 × Binary64 × Nat) (v : Binary32) =>
          match x with
          | (all, tied, n) => (all.add (Conversion.widen v),
            if threshold.lessOrEqual v then tied.add (Conversion.widen v) else tied,
            if threshold.lessOrEqual v then n + 1 else n)) (all, tied, tiedCount)).2.1.Finite ∧
        |numerical64 (words.foldl (fun (x : Binary64 × Binary64 × Nat) (v : Binary32) =>
          match x with
          | (all, tied, n) => (all.add (Conversion.widen v),
            if threshold.lessOrEqual v then tied.add (Conversion.widen v) else tied,
            if threshold.lessOrEqual v then n + 1 else n)) (all, tied, tiedCount)).1 -
          (allExact + (words.map numerical32).sum)| ≤
            ((terms + words.length : Nat) : ℚ) * (wideRadius * (2 : ℚ) ^ k) ∧
        |numerical64 (words.foldl (fun (x : Binary64 × Binary64 × Nat) (v : Binary32) =>
          match x with
          | (all, tied, n) => (all.add (Conversion.widen v),
            if threshold.lessOrEqual v then tied.add (Conversion.widen v) else tied,
            if threshold.lessOrEqual v then n + 1 else n)) (all, tied, tiedCount)).2.1 -
          (tiedExact + ((words.filter fun word => threshold.lessOrEqual word).map
            numerical32).sum)| ≤
              ((terms + words.length : Nat) : ℚ) * (wideRadius * (2 : ℚ) ^ k) ∧
        (words.foldl (fun (x : Binary64 × Binary64 × Nat) (v : Binary32) =>
          match x with
          | (all, tied, n) => (all.add (Conversion.widen v),
            if threshold.lessOrEqual v then tied.add (Conversion.widen v) else tied,
            if threshold.lessOrEqual v then n + 1 else n)) (all, tied, tiedCount)).2.2 =
          tiedCount + (words.filter fun word => threshold.lessOrEqual word).length := by
  have scale : (0 : ℚ) < (2 : ℚ) ^ k := pow_pos (zero_lt_two (α := ℚ)) k
  have radius : wideRadius = 1 / 137438953472 := rfl
  induction words with
  | nil =>
    intro all tied tiedCount terms allExact tiedExact _ allFinite tiedFinite allClose tiedClose _ _
    simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero, List.filter_nil,
      List.length_nil]
    exact ⟨allFinite, tiedFinite, allClose, tiedClose, trivial⟩
  | cons head rest ih =>
    intro all tied tiedCount terms allExact tiedExact few allFinite tiedFinite allClose tiedClose
      allSize tiedSize
    have headBound := bounded head List.mem_cons_self
    have wideFinite := Conversion.widen_finite head headBound.1
    have wideValue := numerical_widen_exact head headBound.1
    have count : (terms : ℚ) ≤ 7 :=
      Nat.cast_le.mpr (by simp only [List.length_cons] at few; omega : terms ≤ 7)
    have scaledCount : (2 : ℚ) ^ k * (terms : ℚ) ≤ (2 : ℚ) ^ k * 7 :=
      mul_le_mul_of_nonneg_left count scale.le
    have tiny : (terms : ℚ) * (wideRadius * (2 : ℚ) ^ k) ≤ (2 : ℚ) ^ k := by
      have product : (terms : ℚ) * (wideRadius * (2 : ℚ) ^ k) ≤
          7 * (wideRadius * (2 : ℚ) ^ k) :=
        mul_le_mul_of_nonneg_right count (mul_nonneg pmC.rad_nn scale.le)
      rw [radius, ← mul_assoc (7 : ℚ)] at product
      have h1 := mul_le_mul_of_nonneg_right pmC.seven_rad scale.le
      rw [one_mul] at h1
      exact product.trans h1
    have size (word : Binary64) (exact : ℚ) (close : |numerical64 word - exact| ≤
        (terms : ℚ) * (wideRadius * (2 : ℚ) ^ k))
        (bound : |exact| ≤ 8000 * ((2 : ℚ) ^ k * (terms : ℚ))) :
        |numerical64 word + numerical64 (Conversion.widen head)| ≤ 65536 * (2 : ℚ) ^ k := by
      have hWord : |numerical64 word| ≤ (2 : ℚ) ^ k + 8000 * ((2 : ℚ) ^ k * 7) :=
        (q_abs_le_of_sub close).trans (add_le_add tiny
          (bound.trans (mul_le_mul_of_nonneg_left scaledCount pmC.scale_8000_nn)))
      have outer := abs_add_le (numerical64 word) (numerical64 (Conversion.widen head))
      rw [wideValue] at outer ⊢
      have h1 := outer.trans (add_le_add hWord headBound.2)
      have hEq : (2 : ℚ) ^ k + 8000 * ((2 : ℚ) ^ k * 7) + 8000 * (2 : ℚ) ^ k =
          (1 + 8000 * 7 + 8000) * (2 : ℚ) ^ k := by
        rw [mul_comm ((2 : ℚ) ^ k) 7, ← mul_assoc, add_mul, add_mul, one_mul]
      rw [hEq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right pmC.tot_size scale.le)
    have step (word : Binary64) (exact : ℚ) (finite : word.Finite)
        (close : |numerical64 word - exact| ≤ (terms : ℚ) * (wideRadius * (2 : ℚ) ^ k))
        (bound : |exact| ≤ 8000 * ((2 : ℚ) ^ k * (terms : ℚ))) :
        (word.add (Conversion.widen head)).Finite ∧
          |numerical64 (word.add (Conversion.widen head)) - (exact + numerical32 head)| ≤
            ((terms + 1 : Nat) : ℚ) * (wideRadius * (2 : ℚ) ^ k) ∧
          |exact + numerical32 head| ≤ 8000 * ((2 : ℚ) ^ k * ((terms + 1 : Nat) : ℚ)) := by
      have sum := binary64_add_scaled word (Conversion.widen head) k small finite wideFinite
        (size word exact close bound)
      have error := sum.2
      rw [wideValue] at error
      have split : numerical64 (word.add (Conversion.widen head)) - (exact + numerical32 head) =
          (numerical64 (word.add (Conversion.widen head)) -
            (numerical64 word + numerical32 head)) + (numerical64 word - exact) := by
        rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub, sub_add_eq_add_sub, sub_add_sub_cancel]
      refine ⟨sum.1, ?_, ?_⟩
      · rw [split, Nat.cast_add, Nat.cast_one, add_mul, one_mul, radius,
          add_comm ((terms : ℚ) * _)]
        rw [radius] at close
        exact (abs_add_le _ _).trans (add_le_add error close)
      · rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, mul_add,
          mul_comm (8000 : ℚ) ((2 : ℚ) ^ k)]
        rw [mul_comm ((2 : ℚ) ^ k) (8000 : ℚ)]
        exact (abs_add_le _ _).trans (add_le_add bound headBound.2)
    have stay (word : Binary64) (exact : ℚ)
        (close : |numerical64 word - exact| ≤ (terms : ℚ) * (wideRadius * (2 : ℚ) ^ k))
        (bound : |exact| ≤ 8000 * ((2 : ℚ) ^ k * (terms : ℚ))) :
        |numerical64 word - exact| ≤ ((terms + 1 : Nat) : ℚ) * (wideRadius * (2 : ℚ) ^ k) ∧
          |exact| ≤ 8000 * ((2 : ℚ) ^ k * ((terms + 1 : Nat) : ℚ)) := by
      rw [Nat.cast_add, Nat.cast_one]
      have hInc : (terms : ℚ) ≤ (terms : ℚ) + 1 := le_add_of_nonneg_right zero_le_one
      exact ⟨close.trans (mul_le_mul_of_nonneg_right hInc (mul_nonneg pmC.rad_nn scale.le)),
        bound.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hInc scale.le) pmC.scale_8000_nn)⟩
    have allStep := step all allExact allFinite allClose allSize
    have room : terms + 1 + rest.length ≤ 8 := by
      simp only [List.length_cons] at few
      omega
    have restBounded : ∀ word ∈ rest, word.Finite ∧ |numerical32 word| ≤ 8000 * (2 : ℚ) ^ k :=
      fun word member => bounded word (List.mem_cons_of_mem _ member)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons]
    by_cases tie : threshold.lessOrEqual head = true
    · have tiedStep := step tied tiedExact tiedFinite tiedClose tiedSize
      have result := ih restBounded (all.add (Conversion.widen head))
        (tied.add (Conversion.widen head)) (tiedCount + 1) (terms + 1)
        (allExact + numerical32 head) (tiedExact + numerical32 head) room allStep.1 tiedStep.1
        allStep.2.1 tiedStep.2.1 allStep.2.2 tiedStep.2.2
      simp only [tie, ↓reduceIte, List.filter_cons_of_pos, List.map_cons, List.sum_cons,
        List.length_cons]
      refine ⟨result.1, result.2.1, ?_, ?_, ?_⟩
      · have same : terms + (rest.length + 1) = terms + 1 + rest.length := by omega
        rw [same, ← add_assoc]
        exact result.2.2.1
      · have same : terms + (rest.length + 1) = terms + 1 + rest.length := by omega
        rw [same, ← add_assoc]
        exact result.2.2.2.1
      · rw [result.2.2.2.2]
        omega
    · have tiedStay := stay tied tiedExact tiedClose tiedSize
      have result := ih restBounded (all.add (Conversion.widen head)) tied tiedCount (terms + 1)
        (allExact + numerical32 head) tiedExact room allStep.1 tiedFinite allStep.2.1 tiedStay.1
        allStep.2.2 tiedStay.2
      simp only [tie, Bool.false_eq_true, ↓reduceIte, List.filter_cons_of_neg,
        not_false_eq_true]
      refine ⟨result.1, result.2.1, ?_, ?_, result.2.2.2.2⟩
      · have same : terms + (rest.length + 1) = terms + 1 + rest.length := by omega
        rw [same, ← add_assoc]
        exact result.2.2.1
      · have same : terms + (rest.length + 1) = terms + 1 + rest.length := by omega
        rw [same]
        exact result.2.2.2.1

def meanWord (lower upper : Binary32) (eps all tied : Binary64) (tiedCount : Nat)
    (actions : UInt64) : Binary32 :=
  (Conversion.narrow ((((Binary64.ofUInt64 1).sub eps).mul
    (tied.div (Binary64.ofUInt64 tiedCount.toUInt64))).add
      (eps.mul (all.div (Binary64.ofUInt64 actions))))).saturate lower upper

def meanRadius : ℚ := 1 / 2048 + 1 / 16777216

theorem quotient_spec (total denominator : Binary64) (count k : Nat) (sum mean : ℚ)
    (small : k ≤ 20) (totalFinite : total.Finite) (denominatorFinite : denominator.Finite)
    (denominatorValue : numerical64 denominator = (count : ℚ)) (positive : 1 ≤ count)
    (close : |numerical64 total - sum| ≤ 8 * (wideRadius * (2 : ℚ) ^ k))
    (exact : mean = sum / (count : ℚ)) (bound : |mean| ≤ 8000 * (2 : ℚ) ^ k) :
    (total.div denominator).Finite ∧
      |numerical64 (total.div denominator) - mean| ≤
        8 * (wideRadius * (2 : ℚ) ^ k) + 1 / 34359738368 * (2 : ℚ) ^ k ∧
      |numerical64 (total.div denominator)| ≤ 8001 * (2 : ℚ) ^ k := by
  have scale : (0 : ℚ) < (2 : ℚ) ^ k := pow_pos zero_lt_two k
  have radius : wideRadius = 1 / 137438953472 := rfl
  have one : (1 : ℚ) ≤ (count : ℚ) := Nat.one_le_cast.mpr positive
  have countPositive : (0 : ℚ) < (count : ℚ) := lt_of_lt_of_le zero_lt_one one
  have near : |numerical64 total / (count : ℚ) - mean| ≤ 8 * (wideRadius * (2 : ℚ) ^ k) := by
    rw [exact, ← sub_div, abs_div, abs_of_pos countPositive]
    exact le_trans (div_le_self (abs_nonneg _) one) close
  rw [radius] at near close ⊢
  have size : |numerical64 total / (count : ℚ)| ≤ 65536 * (2 : ℚ) ^ k := by
    have h1 := (q_abs_le_of_sub near).trans (add_le_add_right bound _)
    rw [← mul_assoc, ← add_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right pmC.quot_size scale.le)
  have quotient := binary64_div_scaled total denominator k small totalFinite denominatorFinite
    (by rw [denominatorValue]; exact ne_of_gt countPositive)
    (by rw [denominatorValue]; exact size)
  have error := quotient.2
  rw [denominatorValue] at error
  have hDiff : |numerical64 (total.div denominator) - mean| ≤
      8 * (1 / 137438953472 * (2 : ℚ) ^ k) + 1 / 34359738368 * (2 : ℚ) ^ k := by
    rw [add_comm]
    exact (abs_sub_le _ (numerical64 total / (count : ℚ)) _).trans (add_le_add error near)
  refine ⟨quotient.1, hDiff, ?_⟩
  have h1 := (q_abs_le_of_sub hDiff).trans (add_le_add_right bound _)
  rw [← mul_assoc (8 : ℚ), ← add_mul, ← add_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right pmC.quot_bound scale.le)

theorem small_word_finite (word : UInt64) (small : word.toNat < 2 ^ 53) :
    (Binary64.ofUInt64 word).Finite := by
  have bound := ofUInt64_word_bound word small
  change (Binary64.ofUInt64 word).bits.toNat &&& (2 ^ 63 - 1) < 0x7ff0000000000000
  exact Nat.lt_of_le_of_lt Nat.and_le_left bound

theorem word_value (count : Nat) (small : count ≤ 8) : count.toUInt64.toNat = count := by
  change count % 2 ^ 64 = count
  exact Nat.mod_eq_of_lt (by omega)

theorem scaled_product (factor mean : Binary64) (k : Nat) (small : k ≤ 20)
    (factorExact meanExact factorError meanError : ℚ) (factorFinite : factor.Finite)
    (meanFinite : mean.Finite) (factorClose : |numerical64 factor - factorExact| ≤ factorError)
    (factorSize : |numerical64 factor| ≤ 2) (exactSize : |factorExact| ≤ 1)
    (meanClose : |numerical64 mean - meanExact| ≤ meanError)
    (meanSize : |numerical64 mean| ≤ 8001 * (2 : ℚ) ^ k) :
    (factor.mul mean).Finite ∧
      |numerical64 (factor.mul mean) - factorExact * meanExact| ≤
        factorError * (8001 * (2 : ℚ) ^ k) + meanError + 1 / 137438953472 * (2 : ℚ) ^ k := by
  have scale : (0 : ℚ) < (2 : ℚ) ^ k := pow_pos zero_lt_two k
  have size : |numerical64 factor * numerical64 mean| ≤ 65536 * (2 : ℚ) ^ k := by
    rw [abs_mul]
    have bound := mul_le_mul factorSize meanSize (abs_nonneg _) zero_le_two
    rw [← mul_assoc] at bound
    exact bound.trans (mul_le_mul_of_nonneg_right pmC.scaled_prod_c scale.le)
  have product := binary64_mul_scaled factor mean k small factorFinite meanFinite size
  have exact := product_error (numerical64 factor) (numerical64 mean) factorExact meanExact
    factorError meanError (8001 * (2 : ℚ) ^ k) 1 factorClose meanClose meanSize exactSize
  rw [one_mul] at exact
  refine ⟨product.1, ?_⟩
  rw [add_comm _ (1 / 137438953472 * (2 : ℚ) ^ k)]
  exact (abs_sub_le _ (numerical64 factor * numerical64 mean) _).trans
    (add_le_add product.2 exact)

theorem combination_spec (eps all tied : Binary64) (tiedCount k : Nat)
    (actions : UInt64) (allSum tiedSum : ℚ) (small : k ≤ 20) (epsFinite : eps.Finite)
    (rate : 0 ≤ numerical64 eps ∧ numerical64 eps ≤ 1) (allFinite : all.Finite)
    (tiedFinite : tied.Finite)
    (allClose : |numerical64 all - allSum| ≤ 8 * (wideRadius * (2 : ℚ) ^ k))
    (tiedClose : |numerical64 tied - tiedSum| ≤ 8 * (wideRadius * (2 : ℚ) ^ k))
    (tiedPositive : 1 ≤ tiedCount) (tiedSmall : tiedCount ≤ 8)
    (actionsPositive : 1 ≤ actions.toNat) (actionsSmall : actions.toNat ≤ 8)
    (tiedMeanSize : |tiedSum / (tiedCount : ℚ)| ≤ 8000 * (2 : ℚ) ^ k)
    (allMeanSize : |allSum / (actions.toNat : ℚ)| ≤ 8000 * (2 : ℚ) ^ k) :
    ((((Binary64.ofUInt64 1).sub eps).mul
        (tied.div (Binary64.ofUInt64 tiedCount.toUInt64))).add
          (eps.mul (all.div (Binary64.ofUInt64 actions)))).Finite ∧
      |numerical64 ((((Binary64.ofUInt64 1).sub eps).mul
        (tied.div (Binary64.ofUInt64 tiedCount.toUInt64))).add
          (eps.mul (all.div (Binary64.ofUInt64 actions)))) -
        ((1 - numerical64 eps) * (tiedSum / (tiedCount : ℚ)) +
          numerical64 eps * (allSum / (actions.toNat : ℚ)))| ≤
        1 / 16777216 * (2 : ℚ) ^ k := by
  have scale : (0 : ℚ) < (2 : ℚ) ^ k := pow_pos zero_lt_two k
  have radius : wideRadius = 1 / 137438953472 := rfl
  let cWord := (Binary64.ofUInt64 1).sub eps
  let tWord := tied.div (Binary64.ofUInt64 tiedCount.toUInt64)
  let aWord := all.div (Binary64.ofUInt64 actions)
  let p1 := cWord.mul tWord
  let p2 := eps.mul aWord
  have tiedWord : numerical64 (Binary64.ofUInt64 tiedCount.toUInt64) = (tiedCount : ℚ) := by
    have value := numerical64_ofUInt64 tiedCount.toUInt64
      (by rw [word_value tiedCount tiedSmall]; omega)
    rw [word_value tiedCount tiedSmall] at value
    exact value
  have actionsWord : numerical64 (Binary64.ofUInt64 actions) = (actions.toNat : ℚ) :=
    numerical64_ofUInt64 actions (by omega)
  have tiedDenominator : (Binary64.ofUInt64 tiedCount.toUInt64).Finite :=
    small_word_finite _ (by rw [word_value tiedCount tiedSmall]; omega)
  have tiedMean := quotient_spec tied (Binary64.ofUInt64 tiedCount.toUInt64) tiedCount k
    tiedSum (tiedSum / (tiedCount : ℚ)) small tiedFinite tiedDenominator tiedWord tiedPositive
    tiedClose rfl tiedMeanSize
  have allMean := quotient_spec all (Binary64.ofUInt64 actions) actions.toNat k allSum
    (allSum / (actions.toNat : ℚ)) small allFinite (small_word_finite _ (by omega)) actionsWord
    actionsPositive allClose rfl allMeanSize
  have oneFinite : (Binary64.ofUInt64 1).Finite := by decide
  have oneValue : numerical64 (Binary64.ofUInt64 1) = 1 := numerical64_ofUInt64 1 (by decide)
  have complementExact : |1 - numerical64 eps| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr rate.2)]
    exact sub_le_self 1 rate.1
  have complement := binary64_sub_finite_error (Binary64.ofUInt64 1) eps oneFinite epsFinite
    (by rw [oneValue]; exact complementExact.trans pmC.comp_sub_bd)
  have complementError : |numerical64 cWord - (1 - numerical64 eps)| ≤ 1 / 137438953472 := by
    have h := complement.2
    rw [oneValue] at h
    exact h
  have complementSize : |numerical64 cWord| ≤ 2 :=
    ((q_abs_le_of_sub complementError).trans (add_le_add_right complementExact _)).trans
      pmC.comp_size_c
  have rateExact : |numerical64 eps| ≤ 1 := by
    rw [abs_of_nonneg rate.1]
    exact rate.2
  have rateSize : |numerical64 eps| ≤ 2 := rateExact.trans one_le_two
  have first := scaled_product cWord tWord k small (1 - numerical64 eps)
    (tiedSum / (tiedCount : ℚ)) (1 / 137438953472)
    (8 * (wideRadius * (2 : ℚ) ^ k) + 1 / 34359738368 * (2 : ℚ) ^ k) complement.1 tiedMean.1
    complementError complementSize complementExact tiedMean.2.1 tiedMean.2.2
  have second := scaled_product eps aWord k small
    (numerical64 eps) (allSum / (actions.toNat : ℚ)) 0
    (8 * (wideRadius * (2 : ℚ) ^ k) + 1 / 34359738368 * (2 : ℚ) ^ k) epsFinite allMean.1
    (by rw [sub_self, abs_zero]) rateSize rateExact allMean.2.1 allMean.2.2
  have firstClose : |numerical64 p1 - (1 - numerical64 eps) * (tiedSum / (tiedCount : ℚ))| ≤
      (1 / 137438953472 * 8001 + (8 * (1 / 137438953472) + 1 / 34359738368) + 1 / 137438953472) *
        (2 : ℚ) ^ k := by
    have h := first.2
    rw [radius, ← mul_assoc (1 / 137438953472 : ℚ) 8001, ← mul_assoc (8 : ℚ),
      ← add_mul (8 * (1 / 137438953472 : ℚ)), ← add_mul, ← add_mul] at h
    exact h
  have secondClose : |numerical64 p2 - numerical64 eps * (allSum / (actions.toNat : ℚ))| ≤
      (8 * (1 / 137438953472) + 1 / 34359738368 + 1 / 137438953472) * (2 : ℚ) ^ k := by
    have h := second.2
    rw [radius, zero_mul, zero_add, ← mul_assoc (8 : ℚ),
      ← add_mul (8 * (1 / 137438953472 : ℚ)), ← add_mul] at h
    exact h
  have firstExactSize : |(1 - numerical64 eps) * (tiedSum / (tiedCount : ℚ))| ≤
      8000 * (2 : ℚ) ^ k := by
    rw [abs_mul]
    have h := mul_le_mul complementExact tiedMeanSize (abs_nonneg _) zero_le_one
    rwa [one_mul] at h
  have secondExactSize : |numerical64 eps * (allSum / (actions.toNat : ℚ))| ≤
      8000 * (2 : ℚ) ^ k := by
    rw [abs_mul]
    have h := mul_le_mul rateExact allMeanSize (abs_nonneg _) zero_le_one
    rwa [one_mul] at h
  have firstWord : |numerical64 p1| ≤ 8001 * (2 : ℚ) ^ k := by
    have h1 := (q_abs_le_of_sub firstClose).trans (add_le_add_right firstExactSize _)
    rw [← add_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right pmC.p1_err_c scale.le)
  have secondWord : |numerical64 p2| ≤ 8001 * (2 : ℚ) ^ k := by
    have h1 := (q_abs_le_of_sub secondClose).trans (add_le_add_right secondExactSize _)
    rw [← add_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right pmC.p2_err_c scale.le)
  have total := binary64_add_scaled p1 p2 k small first.1 second.1
    ((abs_add_le _ _).trans ((add_le_add firstWord secondWord).trans (by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right pmC.p12_sum_c scale.le)))
  refine ⟨total.1, ?_⟩
  have hInner : |(numerical64 p1 + numerical64 p2) -
      ((1 - numerical64 eps) * (tiedSum / (tiedCount : ℚ)) +
        numerical64 eps * (allSum / (actions.toNat : ℚ)))| ≤
      (1 / 137438953472 * 8001 + (8 * (1 / 137438953472) + 1 / 34359738368) + 1 / 137438953472) *
        (2 : ℚ) ^ k +
      (8 * (1 / 137438953472) + 1 / 34359738368 + 1 / 137438953472) * (2 : ℚ) ^ k := by
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add firstClose secondClose)
  have hDiff := (abs_sub_le (numerical64 (p1.add p2)) (numerical64 p1 + numerical64 p2)
    ((1 - numerical64 eps) * (tiedSum / (tiedCount : ℚ)) +
      numerical64 eps * (allSum / (actions.toNat : ℚ)))).trans
    (add_le_add total.2 hInner)
  rw [← add_mul, ← add_mul] at hDiff
  exact hDiff.trans (mul_le_mul_of_nonneg_right pmC.comb_err_c scale.le)

theorem meanWord_spec (lower upper : Binary32) (eps all tied : Binary64) (tiedCount k : Nat)
    (actions : UInt64) (allSum tiedSum : ℚ) (small : k ≤ 20) (lowerFinite : lower.Finite)
    (upperFinite : upper.Finite) (lowerSize : |numerical32 lower| ≤ 8000 * (2 : ℚ) ^ k)
    (upperSize : |numerical32 upper| ≤ 8000 * (2 : ℚ) ^ k) (epsFinite : eps.Finite)
    (rate : 0 ≤ numerical64 eps ∧ numerical64 eps ≤ 1) (allFinite : all.Finite)
    (tiedFinite : tied.Finite)
    (allClose : |numerical64 all - allSum| ≤ 8 * (wideRadius * (2 : ℚ) ^ k))
    (tiedClose : |numerical64 tied - tiedSum| ≤ 8 * (wideRadius * (2 : ℚ) ^ k))
    (tiedPositive : 1 ≤ tiedCount) (tiedSmall : tiedCount ≤ 8)
    (actionsPositive : 1 ≤ actions.toNat) (actionsSmall : actions.toNat ≤ 8)
    (tiedBetween : numerical32 lower ≤ tiedSum / (tiedCount : ℚ) ∧
      tiedSum / (tiedCount : ℚ) ≤ numerical32 upper)
    (allBetween : numerical32 lower ≤ allSum / (actions.toNat : ℚ) ∧
      allSum / (actions.toNat : ℚ) ≤ numerical32 upper) :
    (meanWord lower upper eps all tied tiedCount actions).Finite ∧
      |numerical32 (meanWord lower upper eps all tied tiedCount actions) -
        ((1 - numerical64 eps) * (tiedSum / (tiedCount : ℚ)) +
          numerical64 eps * (allSum / (actions.toNat : ℚ)))| ≤ meanRadius * (2 : ℚ) ^ k := by
  have scale : (0 : ℚ) < (2 : ℚ) ^ k := pow_pos zero_lt_two k
  let comb := (((Binary64.ofUInt64 1).sub eps).mul
    (tied.div (Binary64.ofUInt64 tiedCount.toUInt64))).add
      (eps.mul (all.div (Binary64.ofUInt64 actions)))
  let exact := (1 - numerical64 eps) * (tiedSum / (tiedCount : ℚ)) +
    numerical64 eps * (allSum / (actions.toNat : ℚ))
  have lowerBounds := abs_le.mp lowerSize
  have upperBounds := abs_le.mp upperSize
  have tiedMeanSize : |tiedSum / (tiedCount : ℚ)| ≤ 8000 * (2 : ℚ) ^ k :=
    abs_le.mpr ⟨lowerBounds.1.trans tiedBetween.1, tiedBetween.2.trans upperBounds.2⟩
  have allMeanSize : |allSum / (actions.toNat : ℚ)| ≤ 8000 * (2 : ℚ) ^ k :=
    abs_le.mpr ⟨lowerBounds.1.trans allBetween.1, allBetween.2.trans upperBounds.2⟩
  have combination := combination_spec eps all tied tiedCount k actions allSum tiedSum small
    epsFinite rate allFinite tiedFinite allClose tiedClose tiedPositive tiedSmall
    actionsPositive actionsSmall tiedMeanSize allMeanSize
  have between : numerical32 lower ≤ exact ∧ exact ≤ numerical32 upper := by
    have complementNonnegative : 0 ≤ 1 - numerical64 eps := sub_nonneg.mpr rate.2
    have hLo := add_le_add (mul_le_mul_of_nonneg_left tiedBetween.1 complementNonnegative)
      (mul_le_mul_of_nonneg_left allBetween.1 rate.1)
    have hHi := add_le_add (mul_le_mul_of_nonneg_left tiedBetween.2 complementNonnegative)
      (mul_le_mul_of_nonneg_left allBetween.2 rate.1)
    rw [← add_mul, sub_add_cancel, one_mul] at hLo hHi
    exact ⟨hLo, hHi⟩
  have wideSize : |numerical64 comb| ≤ 8192 * (2 : ℚ) ^ k := by
    have exactSize : |exact| ≤ 8000 * (2 : ℚ) ^ k :=
      abs_le.mpr ⟨lowerBounds.1.trans between.1, between.2.trans upperBounds.2⟩
    have h1 := (q_abs_le_of_sub combination.2).trans (add_le_add_right exactSize _)
    rw [← add_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right pmC.mean_wide_c scale.le)
  have narrowed := narrow_scaled comb k small combination.1 wideSize
  have ordered : numerical32 lower ≤ numerical32 upper := le_trans between.1 between.2
  have value := saturate_numeric (Conversion.narrow comb) lower upper narrowed.1 lowerFinite
    upperFinite ordered
  have closer := clamp_closer (numerical32 (Conversion.narrow comb)) (numerical32 lower)
    (numerical32 upper) exact between.1 between.2
  refine ⟨(saturate_hull (Conversion.narrow comb) lower upper lowerFinite upperFinite).1, ?_⟩
  unfold meanWord
  rw [value]
  refine le_trans closer ?_
  unfold meanRadius
  rw [add_mul]
  exact (abs_sub_le (numerical32 (Conversion.narrow comb)) (numerical64 comb) exact).trans
    (add_le_add narrowed.2 combination.2)

def greedyMean (snapshot : PolicySnapshot count) : ℚ :=
  (1 - numerical32 snapshot.epsilon.value) * numerical32 snapshot.best +
    numerical32 snapshot.epsilon.value *
      ((snapshot.values.toList.map numerical32).sum / (count.word.toNat : ℚ))

def meanSlack : ℚ := 1 / 524288 + 1 / 2048 + meanRadius

theorem expected_eq (snapshot : PolicySnapshot count) :
    snapshot.expected = meanWord
      (snapshot.values.toList.foldl (fun lo value : Binary32 =>
        if value.less lo then value else lo) (snapshot.values.get (firstAction count)))
      snapshot.best (Conversion.widen snapshot.epsilon.value)
      (snapshot.values.toList.foldl (fun (x : Binary64 × Binary64 × Nat) (v : Binary32) =>
        match x with
        | (all, tied, n) => (all.add (Conversion.widen v),
          if (snapshot.best.sub tieWindow).lessOrEqual v then tied.add (Conversion.widen v)
          else tied,
          if (snapshot.best.sub tieWindow).lessOrEqual v then n + 1 else n))
        (Binary64.ofUInt64 0, Binary64.ofUInt64 0, 0)).1
      (snapshot.values.toList.foldl (fun (x : Binary64 × Binary64 × Nat) (v : Binary32) =>
        match x with
        | (all, tied, n) => (all.add (Conversion.widen v),
          if (snapshot.best.sub tieWindow).lessOrEqual v then tied.add (Conversion.widen v)
          else tied,
          if (snapshot.best.sub tieWindow).lessOrEqual v then n + 1 else n))
        (Binary64.ofUInt64 0, Binary64.ofUInt64 0, 0)).2.1
      (snapshot.values.toList.foldl (fun (x : Binary64 × Binary64 × Nat) (v : Binary32) =>
        match x with
        | (all, tied, n) => (all.add (Conversion.widen v),
          if (snapshot.best.sub tieWindow).lessOrEqual v then tied.add (Conversion.widen v)
          else tied,
          if (snapshot.best.sub tieWindow).lessOrEqual v then n + 1 else n))
        (Binary64.ofUInt64 0, Binary64.ofUInt64 0, 0)).2.2
      count.word := by
  rw [PolicySnapshot.expected_def]
  rfl

theorem expected_sandwich (snapshot : PolicySnapshot count) (k : Nat) (small : k ≤ 20)
    (few : count.word.toNat ≤ 8)
    (bounded : ∀ action, (snapshot.values.get action).Finite ∧
      |numerical32 (snapshot.values.get action)| ≤ 8000 * (2 : ℚ) ^ k) :
    snapshot.expected.Finite ∧
      greedyMean snapshot - meanSlack * (2 : ℚ) ^ k ≤ numerical32 snapshot.expected ∧
      numerical32 snapshot.expected ≤ greedyMean snapshot + meanRadius * (2 : ℚ) ^ k := by
  have scale : (0 : ℚ) < (2 : ℚ) ^ k := pow_pos (zero_lt_two (α := ℚ)) k
  have large : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (one_le_two (α := ℚ))
  let loWord := snapshot.values.toList.foldl
    (fun lo value : Binary32 => if value.less lo then value else lo)
    (snapshot.values.get (firstAction count))
  let tiedList := snapshot.values.toList.filter fun word =>
    (snapshot.best.sub tieWindow).lessOrEqual word
  have wordsBounded : ∀ word ∈ snapshot.values.toList,
      word.Finite ∧ |numerical32 word| ≤ 8000 * (2 : ℚ) ^ k := by
    intro word inside
    obtain ⟨action, rfl⟩ := (snapshot_member snapshot word).mp inside
    exact bounded action
  have length : snapshot.values.toList.length = count.word.toNat := Vector.length_toList
  have greatest := best_spec snapshot fun action => (bounded action).1
  obtain ⟨top, topSame⟩ := greatest.1
  have bestFinite : snapshot.best.Finite := topSame ▸ (bounded top).1
  have bestSize : |numerical32 snapshot.best| ≤ 8000 * (2 : ℚ) ^ k := topSame ▸ (bounded top).2
  have least := least_spec snapshot fun action => (bounded action).1
  obtain ⟨bottom, bottomSame⟩ := least.1
  have tieFinite : tieWindow.Finite := by decide
  have tieValue : numerical32 tieWindow = 8796093 * (2 : ℚ) ^ (-43 : Int) := by
    change (1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int) = _
    rw [one_mul]
  have tieLower : 0 ≤ numerical32 tieWindow := tieValue ▸ pmC.tie_nn
  have tieUpper : numerical32 tieWindow ≤ 1 / 524288 := tieValue ▸ pmC.tie_le
  have difference : |numerical32 snapshot.best - numerical32 tieWindow| ≤
      8192 * (2 : ℚ) ^ k := by
    have hTieAbs : |numerical32 tieWindow| ≤ 1 / 524288 * (2 : ℚ) ^ k := by
      rw [abs_of_nonneg tieLower]
      have h1 := mul_le_mul_of_nonneg_left large pmC.slack_nn
      rw [mul_one] at h1
      exact tieUpper.trans h1
    have h1 := (abs_sub _ _).trans (add_le_add bestSize hTieAbs)
    rw [← add_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right pmC.diff_bd scale.le)
  have threshold := binary32_sub_scaled snapshot.best tieWindow k small bestFinite tieFinite
    difference
  have thresholdUpper : numerical32 (snapshot.best.sub tieWindow) ≤ numerical32 snapshot.best :=
    Rounded.mono threshold.2.1 (binary32_rounded_exact _ bestFinite) (sub_le_self _ tieLower)
  have thresholdLower : numerical32 snapshot.best - 1 / 524288 - 1 / 2048 * (2 : ℚ) ^ k ≤
      numerical32 (snapshot.best.sub tieWindow) :=
    (sub_le_sub_right (sub_le_sub_left tieUpper _) _).trans (q_le_of_abs_sub threshold.2.2)
  have zeroFinite : (Binary64.ofUInt64 0).Finite := by decide
  have zeroValue : numerical64 (Binary64.ofUInt64 0) = 0 := by
    have value := numerical64_ofUInt64 0 (by decide)
    rw [show UInt64.toNat 0 = 0 from rfl, Nat.cast_zero] at value
    exact value
  have hZeroClose : |numerical64 (Binary64.ofUInt64 0) - 0| ≤
      ((0 : Nat) : ℚ) * (wideRadius * (2 : ℚ) ^ k) := by
    rw [zeroValue, sub_zero, abs_zero, Nat.cast_zero, zero_mul]
  have hZeroSize : |(0 : ℚ)| ≤ 8000 * ((2 : ℚ) ^ k * ((0 : Nat) : ℚ)) := by
    rw [abs_zero, Nat.cast_zero, mul_zero, mul_zero]
  have spec := totals_spec (snapshot.best.sub tieWindow) snapshot.values.toList k small
    wordsBounded (Binary64.ofUInt64 0) (Binary64.ofUInt64 0) 0 0 0 0 (by omega) zeroFinite
    zeroFinite hZeroClose hZeroClose hZeroSize hZeroSize
  obtain ⟨allFinite, tiedFinite, allClose, tiedClose, tiedCount⟩ := spec
  rw [Nat.zero_add] at allClose tiedClose tiedCount
  rw [zero_add] at allClose tiedClose
  have fewWords : ((snapshot.values.toList.length : Nat) : ℚ) ≤ 8 := by
    rw [length]
    exact Nat.cast_le.mpr few
  have radius : (0 : ℚ) ≤ wideRadius * (2 : ℚ) ^ k := mul_nonneg pmC.rad_nn scale.le
  have allNear := le_trans allClose (mul_le_mul_of_nonneg_right fewWords radius)
  have tiedNear := le_trans tiedClose (mul_le_mul_of_nonneg_right fewWords radius)
  have bestMember : snapshot.best ∈ snapshot.values.toList :=
    (snapshot_member snapshot _).mpr ⟨top, topSame⟩
  have bestTied : snapshot.best ∈ tiedList := by
    refine List.mem_filter.mpr ⟨bestMember, ?_⟩
    rw [finite_lessOrEqual _ _ threshold.1 bestFinite]
    exact decide_eq_true thresholdUpper
  have tiedPositive : 1 ≤ tiedList.length := List.length_pos_of_mem bestTied
  have tiedSmall : tiedList.length ≤ 8 :=
    le_trans (List.length_filter_le _ _) (by rw [length]; exact few)
  have wordRange : ∀ word ∈ snapshot.values.toList,
      numerical32 (snapshot.values.get bottom) ≤ numerical32 word ∧
        numerical32 word ≤ numerical32 snapshot.best := by
    intro word inside
    obtain ⟨action, rfl⟩ := (snapshot_member snapshot word).mp inside
    have low := least.2 action
    rw [bottomSame] at low
    exact ⟨low, greatest.2 action⟩
  have tiedRange : ∀ word ∈ tiedList,
      max (numerical32 (snapshot.values.get bottom))
          (numerical32 (snapshot.best.sub tieWindow)) ≤ numerical32 word ∧
        numerical32 word ≤ numerical32 snapshot.best := by
    intro word inside
    have parts := List.mem_filter.mp inside
    have range := wordRange word parts.1
    have above := parts.2
    rw [finite_lessOrEqual _ _ threshold.1 (wordsBounded word parts.1).1] at above
    exact ⟨max_le range.1 (of_decide_eq_true above), range.2⟩
  have allSums := sum_between snapshot.values.toList _ _ wordRange
  have tiedSums := sum_between tiedList _ _ tiedRange
  have actionsPositive : (0 : ℚ) < (count.word.toNat : ℚ) := Nat.cast_pos.mpr count.positive
  have tiedCast : (0 : ℚ) < (tiedList.length : ℚ) := Nat.cast_pos.mpr tiedPositive
  rw [length] at allSums
  have allBetween : numerical32 (snapshot.values.get bottom) ≤
        (snapshot.values.toList.map numerical32).sum / (count.word.toNat : ℚ) ∧
      (snapshot.values.toList.map numerical32).sum / (count.word.toNat : ℚ) ≤
        numerical32 snapshot.best :=
    ⟨(le_div_iff₀ actionsPositive).mpr (by rw [mul_comm]; exact allSums.1),
      (div_le_iff₀ actionsPositive).mpr (by rw [mul_comm]; exact allSums.2)⟩
  have tiedBetween : max (numerical32 (snapshot.values.get bottom))
        (numerical32 (snapshot.best.sub tieWindow)) ≤
        (tiedList.map numerical32).sum / (tiedList.length : ℚ) ∧
      (tiedList.map numerical32).sum / (tiedList.length : ℚ) ≤
        numerical32 snapshot.best :=
    ⟨(le_div_iff₀ tiedCast).mpr (by rw [mul_comm]; exact tiedSums.1),
      (div_le_iff₀ tiedCast).mpr (by rw [mul_comm]; exact tiedSums.2)⟩
  have rateBounds := CurrentModels.interval_numeric SwiftTd.exploreRange snapshot.epsilon
  have rateLower : numerical32 SwiftTd.exploreRange.lower = 0 := by decide
  have rateUpper : numerical32 SwiftTd.exploreRange.upper = 1 := pmC.rate_one
  rw [rateLower, rateUpper] at rateBounds
  have rateFinite : snapshot.epsilon.value.Finite := snapshot.epsilon.legal.1
  have rateWide := numerical_widen_exact snapshot.epsilon.value rateFinite
  have key : ∀ (all tied : Binary64) (tiedWords : Nat), all.Finite → tied.Finite →
      |numerical64 all - (snapshot.values.toList.map numerical32).sum| ≤
        8 * (wideRadius * (2 : ℚ) ^ k) →
      |numerical64 tied - (tiedList.map numerical32).sum| ≤ 8 * (wideRadius * (2 : ℚ) ^ k) →
      tiedWords = tiedList.length →
      (meanWord loWord snapshot.best (Conversion.widen snapshot.epsilon.value) all tied tiedWords
        count.word).Finite ∧
      |numerical32 (meanWord loWord snapshot.best (Conversion.widen snapshot.epsilon.value) all tied
          tiedWords count.word) -
        ((1 - numerical32 snapshot.epsilon.value) *
          ((tiedList.map numerical32).sum / (tiedList.length : ℚ)) +
          numerical32 snapshot.epsilon.value *
            ((snapshot.values.toList.map numerical32).sum / (count.word.toNat : ℚ)))| ≤
        meanRadius * (2 : ℚ) ^ k := by
    intro all tied tiedWords allFinite tiedFinite allNear tiedNear same
    subst same
    have hLo : loWord = snapshot.values.get bottom := bottomSame
    have result := meanWord_spec loWord snapshot.best (Conversion.widen snapshot.epsilon.value)
      all tied tiedList.length k count.word
      (snapshot.values.toList.map numerical32).sum (tiedList.map numerical32).sum small
      (hLo ▸ (bounded bottom).1) bestFinite (hLo ▸ (bounded bottom).2) bestSize
      (Conversion.widen_finite _ rateFinite) (by rw [rateWide]; exact rateBounds) allFinite
      tiedFinite allNear tiedNear tiedPositive tiedSmall count.positive few
      (by rw [hLo]; exact ⟨le_trans (le_max_left _ _) tiedBetween.1, tiedBetween.2⟩)
      (by rw [hLo]; exact allBetween)
    rw [rateWide] at result
    exact result
  have mean := key _ _ _ allFinite tiedFinite allNear tiedNear tiedCount
  rw [expected_eq]
  have complement : 0 ≤ 1 - numerical32 snapshot.epsilon.value := sub_nonneg.mpr rateBounds.2
  refine ⟨mean.1, ?_, ?_⟩
  · have near := q_le_of_abs_sub mean.2
    have tiedLow := thresholdLower.trans ((le_max_right _ _).trans tiedBetween.1)
    rw [sub_sub] at tiedLow
    have scaled := mul_le_mul_of_nonneg_left tiedLow complement
    rw [mul_sub] at scaled
    have window : (0 : ℚ) ≤ 1 / 524288 + 1 / 2048 * (2 : ℚ) ^ k :=
      add_nonneg pmC.slack_nn (mul_nonneg pmC.inv2048_nn scale.le)
    have shrink : (1 - numerical32 snapshot.epsilon.value) *
        (1 / 524288 + 1 / 2048 * (2 : ℚ) ^ k) ≤ (1 / 524288 + 1 / 2048) * (2 : ℚ) ^ k := by
      have h1 := mul_le_of_le_one_left window (sub_le_self 1 rateBounds.1)
      have h2 := mul_le_mul_of_nonneg_left large pmC.slack_nn
      rw [mul_one] at h2
      rw [add_mul]
      exact h1.trans (add_le_add_left h2 _)
    have h1 := (sub_le_sub_left shrink _).trans scaled
    have h2 := sub_le_sub_right
      (add_le_add_left h1 (numerical32 snapshot.epsilon.value *
        ((snapshot.values.toList.map numerical32).sum / (count.word.toNat : ℚ))))
      (meanRadius * (2 : ℚ) ^ k)
    have h3 := h2.trans near
    unfold greedyMean meanSlack
    rw [add_mul, ← sub_sub]
    rwa [sub_add_eq_add_sub] at h3
  · have near := q_ge_of_abs_sub mean.2
    have scaled := mul_le_mul_of_nonneg_left tiedBetween.2 complement
    unfold greedyMean
    exact near.trans (add_le_add_left (add_le_add_left scaled _) _)

end AcornVerif.CurrentPolicyMean
