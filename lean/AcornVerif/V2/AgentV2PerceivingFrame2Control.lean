module

public import AcornVerif.PortableExpError
import AcornVerif.PortableLnError
public import AcornVerif.V2.AgentV2Frame2
public import AcornVerif.V2.AgentV2SensitivityFloat

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Control

open Acorn Acorn.Poly Acorn.Wire
open Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentDivision AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2Frame2
open AcornVerif.V2.AgentV2SensitivityFloat
open Float.Model (Format UnpackedFloat)

theorem q_abs_le_of_sub {x y c e : ℚ} (hSub : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e :=
  le_trans (sub_le_iff_le_add'.mp (le_trans (abs_sub_abs_le_abs_sub x y) hSub))
    (add_le_add hy le_rfl)

theorem b32_sub_finite_of_abs_le (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x - numerical32 y| ≤ 64) : (x.sub y).Finite := by
  have hOp := model_sub_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) 6
    (le_trans hB (by decide +kernel))
  have hErr : |unpackedValue (UnpackedFloat.sub Format.binary32 (decoded32 x) (decoded32 y)) -
      (numerical32 x - numerical32 y)| ≤ 1 / 65536 := by
    have h2 := hOp.2
    change |unpackedValue (UnpackedFloat.sub Format.binary32 (decoded32 x) (decoded32 y)) -
      (numerical32 x - numerical32 y)| ≤ _ at h2
    exact le_trans h2 (by decide +kernel)
  exact (op32_finite_and_val_of_dyadic (UnpackedFloat.sub Format.binary32) x y (x.sub y) hx hy _ hB
    ⟨hOp.1, le_trans hErr (by decide +kernel)⟩ rfl).1

theorem b32_mul_finite_of_abs_le_4096 (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x * numerical32 y| ≤ 4096) : (x.mul y).Finite := by
  have hOp := model_mul_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) 12
    (le_trans hB (by decide +kernel))
  have hErr : |unpackedValue (UnpackedFloat.mul Format.binary32 (decoded32 x) (decoded32 y)) -
      numerical32 x * numerical32 y| ≤ 1 := by
    have h2 := hOp.2
    change |unpackedValue (UnpackedFloat.mul Format.binary32 (decoded32 x) (decoded32 y)) -
      numerical32 x * numerical32 y| ≤ _ at h2
    exact le_trans h2 (by decide +kernel)
  have hFits : ModelFits Format.binary32
      (UnpackedFloat.mul Format.binary32 (decoded32 x) (decoded32 y)) :=
    model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hOp.1) 13
      (by decide +kernel) (le_trans (q_abs_le_of_sub hErr hB) (by decide +kernel))
  have hDec : UnpackedFloat.unpack Format.binary32 (UnpackedFloat.pack Format.binary32
      (UnpackedFloat.mul Format.binary32 (Float32.Model.ofBits x.bits).unpack
        (Float32.Model.ofBits y.bits).unpack)) =
      UnpackedFloat.mul Format.binary32 (decoded32 x) (decoded32 y) := by
    rw [model_ofBits32_decoded x hx, model_ofBits32_decoded y hy]
    exact model_unpack_pack_normalized _ _ hOp.1 hFits
  exact (model_decoded32_finite (x.mul y)).mp (by
    change (UnpackedFloat.unpack Format.binary32 (UnpackedFloat.pack Format.binary32
      (UnpackedFloat.mul Format.binary32 (Float32.Model.ofBits x.bits).unpack
        (Float32.Model.ofBits y.bits).unpack))).isFinite = true
    rw [hDec]; exact model_normalized_finite _ _ hOp.1)

theorem b32_div_finite_error_64 (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hyNe : numerical32 y ≠ 0) (hB : |numerical32 x / numerical32 y| ≤ 64) :
    (x.div y).Finite ∧ |numerical32 (x.div y) - numerical32 x / numerical32 y| ≤ 1 / 10000 := by
  have hOp := model_div_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) hyNe 6
    (le_trans hB (by decide +kernel))
  have hErr : |unpackedValue (UnpackedFloat.div Format.binary32 (decoded32 x) (decoded32 y)) -
      numerical32 x / numerical32 y| ≤ 1 / 65536 := by
    have h2 := hOp.2
    change |unpackedValue (UnpackedFloat.div Format.binary32 (decoded32 x) (decoded32 y)) -
      numerical32 x / numerical32 y| ≤ _ at h2
    exact le_trans h2 (by decide +kernel)
  have hRes := op32_finite_and_val_of_dyadic (UnpackedFloat.div Format.binary32) x y (x.div y)
    hx hy (numerical32 x / numerical32 y) hB ⟨hOp.1, le_trans hErr (by decide +kernel)⟩ rfl
  exact ⟨hRes.1, by rw [hRes.2]; exact le_trans hErr (by decide +kernel)⟩

theorem b32_div_finite_error_128 (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hyNe : numerical32 y ≠ 0) (hB : |numerical32 x / numerical32 y| ≤ 128) :
    (x.div y).Finite ∧ |numerical32 (x.div y) - numerical32 x / numerical32 y| ≤ 1 / 1000 := by
  have hOp := model_div_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) hyNe 7
    (le_trans hB (by decide +kernel))
  have hErr : |unpackedValue (UnpackedFloat.div Format.binary32 (decoded32 x) (decoded32 y)) -
      numerical32 x / numerical32 y| ≤ 1 / 32768 := by
    have h2 := hOp.2
    change |unpackedValue (UnpackedFloat.div Format.binary32 (decoded32 x) (decoded32 y)) -
      numerical32 x / numerical32 y| ≤ _ at h2
    exact le_trans h2 (by decide +kernel)
  have hFits : ModelFits Format.binary32
      (UnpackedFloat.div Format.binary32 (decoded32 x) (decoded32 y)) :=
    model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hOp.1) 8
      (by decide +kernel) (le_trans (q_abs_le_of_sub hErr hB) (by decide +kernel))
  have hDec : UnpackedFloat.unpack Format.binary32 (UnpackedFloat.pack Format.binary32
      (UnpackedFloat.div Format.binary32 (Float32.Model.ofBits x.bits).unpack
        (Float32.Model.ofBits y.bits).unpack)) =
      UnpackedFloat.div Format.binary32 (decoded32 x) (decoded32 y) := by
    rw [model_ofBits32_decoded x hx, model_ofBits32_decoded y hy]
    exact model_unpack_pack_normalized _ _ hOp.1 hFits
  have hFin : (x.div y).Finite := (model_decoded32_finite (x.div y)).mp (by
    change (UnpackedFloat.unpack Format.binary32 (UnpackedFloat.pack Format.binary32
      (UnpackedFloat.div Format.binary32 (Float32.Model.ofBits x.bits).unpack
        (Float32.Model.ofBits y.bits).unpack))).isFinite = true
    rw [hDec]; exact model_normalized_finite _ _ hOp.1)
  have hVal : numerical32 (x.div y) =
      unpackedValue (UnpackedFloat.div Format.binary32 (decoded32 x) (decoded32 y)) := by
    unfold numerical32
    change unpackedValue (UnpackedFloat.unpack Format.binary32 (UnpackedFloat.pack Format.binary32
      (UnpackedFloat.div Format.binary32 (Float32.Model.ofBits x.bits).unpack
        (Float32.Model.ofBits y.bits).unpack))) = _
    rw [hDec]
  exact ⟨hFin, by rw [hVal]; exact le_trans hErr (by decide +kernel)⟩

private theorem q_le_to_r {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) :=
  (Rat.cast_le (K := ℝ)).mpr h

private theorem q_nn_to_r {a : ℚ} (h : 0 ≤ a) : (0 : ℝ) ≤ (a : ℝ) :=
  Rat.cast_nonneg.mpr h

private theorem r_zpow_cast (n : Int) : (((2 : ℚ) ^ n : ℚ) : ℝ) = (2 : ℝ) ^ n :=
  (Rat.cast_zpow (2 : ℚ) n).trans (congrArg (· ^ n) (Rat.cast_ofNat (α := ℝ) 2))

private theorem r_0_le_2 : (0 : ℝ) ≤ 2 := by
  have h := q_le_to_r (a := 0) (b := 2) (by decide +kernel)
  rw [Rat.cast_zero, Rat.cast_ofNat] at h; exact h

private theorem r_0_lt_2 : (0 : ℝ) < 2 := by
  have h := (Rat.cast_lt (K := ℝ)).mpr (by decide +kernel : (0 : ℚ) < 2)
  rw [Rat.cast_zero, Rat.cast_ofNat] at h; exact h

private theorem r_exp_err_coeff : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) ≤ 1 := by
  have h := q_le_to_r (a := 1 / 2 + (2 : ℚ) ^ (-15 : Int)) (b := 1) (by decide +kernel)
  rw [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, r_zpow_cast] at h
  exact h

private theorem r_exp_err_coeff_nn : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-15 : Int) := by
  have h := q_le_to_r (a := 0) (b := 1 / 2 + (2 : ℚ) ^ (-15 : Int)) (by decide +kernel)
  rw [Rat.cast_zero, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, r_zpow_cast] at h
  exact h

private theorem beta_alpha_bounds_core (b : Binary32) (hbF : b.Finite)
    (nLo nHi : Int) (tExp : Int) (lo hi : ℚ)
    (hbLe : numerical32 b ≤ 0)
    (hLoR : (nLo : ℝ) * Real.log 2 ≤ (numerical32 b : ℝ))
    (hHiR : (numerical32 b : ℝ) ≤ (nHi : ℝ) * Real.log 2)
    (hTExp : Format.binary32.targetExponent (nHi + 1) = tExp)
    (hLoChk : lo + (2 : ℚ) ^ tExp ≤ (2 : ℚ) ^ nLo)
    (hHiChk : (2 : ℚ) ^ nHi + (2 : ℚ) ^ tExp ≤ hi) :
    (Portable.exp b).Finite ∧
      lo ≤ numerical32 (Portable.exp b) ∧
      numerical32 (Portable.exp b) ≤ hi := by
  have hExp := exp_admitted_error b hbF hbLe
  have hERLo : (2 : ℝ) ^ nLo ≤ Real.exp (numerical32 b : ℝ) := by
    rw [← exp_zpow_log2 nLo]; exact Real.exp_le_exp.mpr hLoR
  have hERHi : Real.exp (numerical32 b : ℝ) ≤ (2 : ℝ) ^ nHi := by
    rw [← exp_zpow_log2 nHi]; exact Real.exp_le_exp.mpr hHiR
  have hUlp : ulp Format.binary32 (Real.exp (numerical32 b : ℝ)) ≤ (2 : ℝ) ^ tExp := by
    have hZ := ulp_zpow Format.binary32 nHi
    have hZ2 : ulp Format.binary32 ((2 : ℝ) ^ nHi) = (2 : ℝ) ^ tExp := by rw [hZ, hTExp]
    exact le_trans (ulp_mono Format.binary32 (le_of_lt (Real.exp_pos _)) hERHi) (le_of_eq hZ2)
  have hErr : |(numerical32 (Portable.exp b) : ℝ) - Real.exp (numerical32 b : ℝ)| ≤
      (2 : ℝ) ^ tExp := by
    have hZ0 : (0 : ℝ) ≤ (2 : ℝ) ^ tExp := zpow_nonneg r_0_le_2 tExp
    have hM := mul_le_mul_of_nonneg_right r_exp_err_coeff hZ0
    rw [one_mul] at hM
    exact le_trans hExp.2.1 (le_trans (mul_le_mul_of_nonneg_left hUlp r_exp_err_coeff_nn) hM)
  have hLoChkR : (lo : ℝ) + (2 : ℝ) ^ tExp ≤ (2 : ℝ) ^ nLo := by
    have h := q_le_to_r hLoChk
    rw [Rat.cast_add, r_zpow_cast, r_zpow_cast] at h; exact h
  have hHiChkR : (2 : ℝ) ^ nHi + (2 : ℝ) ^ tExp ≤ (hi : ℝ) := by
    have h := q_le_to_r hHiChk
    rw [Rat.cast_add, r_zpow_cast, r_zpow_cast] at h; exact h
  refine ⟨hExp.1, (Rat.cast_le (K := ℝ)).mp ?_, (Rat.cast_le (K := ℝ)).mp ?_⟩
  · have h1 : Real.exp (numerical32 b : ℝ) - (2 : ℝ) ^ tExp ≤
        (numerical32 (Portable.exp b) : ℝ) := by
      rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hErr).1
    exact le_trans (le_sub_iff_add_le.mpr (le_trans hLoChkR hERLo)) h1
  · exact le_trans (sub_le_iff_le_add'.mp (abs_le.mp hErr).2)
      (le_trans (add_le_add hERHi le_rfl) hHiChkR)

private theorem r_mul_log2_le {n : Int} {q : ℚ} (hn : n ≤ 0)
    (h : (n : ℚ) * (6931471805 / 10000000000) ≤ q) :
    (n : ℝ) * Real.log 2 ≤ (q : ℝ) := by
  have hLogLo : ((6931471805 / 10000000000 : ℚ) : ℝ) ≤ Real.log 2 := by
    rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
    exact le_of_lt log2_bounds.1
  have hC := q_le_to_r h
  rw [Rat.cast_mul, Rat.cast_intCast] at hC
  exact le_trans (mul_le_mul_of_nonpos_left hLogLo (Int.cast_nonpos.mpr hn)) hC

private theorem r_le_mul_log2 {n : Int} {q : ℚ} (hn : n ≤ 0)
    (h : q ≤ (n : ℚ) * (6931471806 / 10000000000)) :
    (q : ℝ) ≤ (n : ℝ) * Real.log 2 := by
  have hLogHi : Real.log 2 ≤ ((6931471806 / 10000000000 : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
    exact le_of_lt log2_bounds.2
  have hC := q_le_to_r h
  rw [Rat.cast_mul, Rat.cast_intCast] at hC
  exact le_trans hC (mul_le_mul_of_nonpos_left hLogHi (Int.cast_nonpos.mpr hn))

theorem beta_interval_alpha_bounds (b : Binary32) (hbF : b.Finite)
    (hbLo : -(83 / 8 : ℚ) ≤ numerical32 b) (hbHi : numerical32 b ≤ -(39 / 4 : ℚ)) :
    (Portable.exp b).Finite ∧
      (1 / 35000 : ℚ) ≤ numerical32 (Portable.exp b) ∧
      numerical32 (Portable.exp b) ≤ 1 / 15000 :=
  beta_alpha_bounds_core b hbF (-15) (-14) (-37) (1 / 35000) (1 / 15000)
    (le_trans hbHi (by decide +kernel))
    (le_trans (r_mul_log2_le (by decide) (by decide +kernel)) (q_le_to_r hbLo))
    (le_trans (q_le_to_r hbHi) (r_le_mul_log2 (by decide) (by decide +kernel)))
    rfl (by decide +kernel) (by decide +kernel)

theorem beta_wide_alpha_bounds (b : Binary32) (hbF : b.Finite)
    (hbLo : -(87 / 8 : ℚ) ≤ numerical32 b) (hbHi : numerical32 b ≤ -(73 / 8 : ℚ)) :
    (Portable.exp b).Finite ∧
      (1 / 66000 : ℚ) ≤ numerical32 (Portable.exp b) ∧
      numerical32 (Portable.exp b) ≤ 1 / 8000 :=
  beta_alpha_bounds_core b hbF (-16) (-13) (-36) (1 / 66000) (1 / 8000)
    (le_trans hbHi (by decide +kernel))
    (le_trans (r_mul_log2_le (by decide) (by decide +kernel)) (q_le_to_r hbLo))
    (le_trans (q_le_to_r hbHi) (r_le_mul_log2 (by decide) (by decide +kernel)))
    rfl (by decide +kernel) (by decide +kernel)

private theorem ln_bounds_of_log_interval (x : Binary32) (hx : x.Finite) (hxPos : 0 < numerical32 x)
    (lo hi : ℚ) (hLogLo : (lo : ℝ) ≤ Real.log (numerical32 x : ℝ))
    (hLogHi : Real.log (numerical32 x : ℝ) ≤ (hi : ℝ))
    (hLoB : (-32 : ℚ) ≤ lo) (hHi0 : hi ≤ 0) :
    (Portable.ln x).Finite ∧
      lo - 1 / 1000 ≤ numerical32 (Portable.ln x) ∧
      numerical32 (Portable.ln x) ≤ hi + 1 / 1000 := by
  have hLn := AcornVerif.PortableLnError.ln_error x hx hxPos
  have hAbs : |Real.log (numerical32 x : ℝ)| ≤ (2 : ℝ) ^ (5 : Int) := by
    have h1 := q_le_to_r hLoB
    have h2 := q_le_to_r hHi0
    have h32 : ((32 : ℚ) : ℝ) = (2 : ℝ) ^ (5 : Int) := by
      rw [← r_zpow_cast 5]; exact congrArg Rat.cast (by decide +kernel : (32 : ℚ) = 2 ^ (5 : Int))
    rw [Rat.cast_neg] at h1
    rw [Rat.cast_zero] at h2
    refine abs_le.mpr ⟨?_, ?_⟩
    · rw [← h32]; exact le_trans h1 hLogLo
    · rw [← h32]; exact le_trans (le_trans hLogHi h2) (q_nn_to_r (by decide +kernel))
  have hUlp : ulp Format.binary32 (Real.log (numerical32 x : ℝ)) ≤ (2 : ℝ) ^ (-18 : Int) := by
    rw [← ulp_abs]
    have hZ := ulp_zpow Format.binary32 5
    have hE : Format.binary32.targetExponent (5 + 1) = -18 := rfl
    exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) hAbs) (le_of_eq (by rw [hZ, hE]))
  have hErr : |(numerical32 (Portable.ln x) : ℝ) - Real.log (numerical32 x : ℝ)| ≤
      ((1 / 1000 : ℚ) : ℝ) := by
    have hC : ((1 / 2 + (2 : ℚ) ^ (-15 : Int)) * (2 : ℚ) ^ (-18 : Int)) ≤ 1 / 1000 := by
      decide +kernel
    have hCR := q_le_to_r hC
    rw [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      r_zpow_cast, r_zpow_cast] at hCR
    exact le_trans hLn.2.1 (le_trans (mul_le_mul_of_nonneg_left hUlp r_exp_err_coeff_nn) hCR)
  have hEB := abs_le.mp hErr
  refine ⟨hLn.1, (Rat.cast_le (K := ℝ)).mp ?_, (Rat.cast_le (K := ℝ)).mp ?_⟩
  · rw [Rat.cast_sub]
    have h1 : Real.log (numerical32 x : ℝ) - ((1 / 1000 : ℚ) : ℝ) ≤
        (numerical32 (Portable.ln x) : ℝ) := by
      rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp hEB.1
    exact le_trans (sub_le_sub_right hLogLo _) h1
  · rw [Rat.cast_add]
    exact le_trans (sub_le_iff_le_add'.mp hEB.2) (add_le_add hLogHi le_rfl)

private theorem betaRange_analytic_bounds :
    numerical32 defaultControlConfig.betaRange.lower ≤ -(22 : ℚ) ∧
    -(3 : ℚ) ≤ numerical32 defaultControlConfig.betaRange.upper := by
  have hMin := normal_pos_word32_numerical Acorn.Constants.etaMin1e10Bits (by decide) (by decide)
  have hMinPos : 0 < numerical32 ⟨Acorn.Constants.etaMin1e10Bits⟩ := by
    rw [hMin.2]; decide +kernel
  have hMinLo : (2 : ℚ) ^ (-34 : Int) ≤ numerical32 ⟨Acorn.Constants.etaMin1e10Bits⟩ := by
    rw [hMin.2]; decide +kernel
  have hMinHi : numerical32 ⟨Acorn.Constants.etaMin1e10Bits⟩ ≤ (2 : ℚ) ^ (-33 : Int) := by
    rw [hMin.2]; decide +kernel
  have hMinLogLo : ((-34 * (7 / 10) : ℚ) : ℝ) ≤
      Real.log (numerical32 ⟨Acorn.Constants.etaMin1e10Bits⟩ : ℝ) := by
    have h1 : (2 : ℝ) ^ (-34 : Int) ≤ (numerical32 ⟨Acorn.Constants.etaMin1e10Bits⟩ : ℝ) := by
      rw [← r_zpow_cast (-34)]; exact q_le_to_r hMinLo
    have h2 := Real.log_le_log (zpow_pos r_0_lt_2 (-34)) h1
    rw [Real.log_zpow] at h2
    exact le_trans (r_le_mul_log2 (by decide) (by decide +kernel)) h2
  have hMinLogHi : Real.log (numerical32 ⟨Acorn.Constants.etaMin1e10Bits⟩ : ℝ) ≤
      ((-33 * (69 / 100) : ℚ) : ℝ) := by
    have h1 : (numerical32 ⟨Acorn.Constants.etaMin1e10Bits⟩ : ℝ) ≤ (2 : ℝ) ^ (-33 : Int) := by
      rw [← r_zpow_cast (-33)]; exact q_le_to_r hMinHi
    have h2 := Real.log_le_log ((Rat.cast_pos (K := ℝ)).mpr hMinPos) h1
    rw [Real.log_zpow] at h2
    exact le_trans h2 (r_mul_log2_le (by decide) (by decide +kernel))
  have hLnMin := ln_bounds_of_log_interval _ hMin.1 hMinPos (-34 * (7 / 10)) (-33 * (69 / 100))
    hMinLogLo hMinLogHi (by decide +kernel) (by decide +kernel)
  have hEta := normal_pos_word32_numerical Acorn.Constants.eta01Bits (by decide) (by decide)
  have hEtaPos : 0 < numerical32 ⟨Acorn.Constants.eta01Bits⟩ := by
    rw [hEta.2]; decide +kernel
  have hEtaLo : (2 : ℚ) ^ (-4 : Int) ≤ numerical32 ⟨Acorn.Constants.eta01Bits⟩ := by
    rw [hEta.2]; decide +kernel
  have hEtaHi : numerical32 ⟨Acorn.Constants.eta01Bits⟩ ≤ (2 : ℚ) ^ (-3 : Int) := by
    rw [hEta.2]; decide +kernel
  have hEtaLogLo : ((-4 * (7 / 10) : ℚ) : ℝ) ≤
      Real.log (numerical32 ⟨Acorn.Constants.eta01Bits⟩ : ℝ) := by
    have h1 : (2 : ℝ) ^ (-4 : Int) ≤ (numerical32 ⟨Acorn.Constants.eta01Bits⟩ : ℝ) := by
      rw [← r_zpow_cast (-4)]; exact q_le_to_r hEtaLo
    have h2 := Real.log_le_log (zpow_pos r_0_lt_2 (-4)) h1
    rw [Real.log_zpow] at h2
    exact le_trans (r_le_mul_log2 (by decide) (by decide +kernel)) h2
  have hEtaLogHi : Real.log (numerical32 ⟨Acorn.Constants.eta01Bits⟩ : ℝ) ≤
      ((-3 * (69 / 100) : ℚ) : ℝ) := by
    have h1 : (numerical32 ⟨Acorn.Constants.eta01Bits⟩ : ℝ) ≤ (2 : ℝ) ^ (-3 : Int) := by
      rw [← r_zpow_cast (-3)]; exact q_le_to_r hEtaHi
    have h2 := Real.log_le_log ((Rat.cast_pos (K := ℝ)).mpr hEtaPos) h1
    rw [Real.log_zpow] at h2
    exact le_trans h2 (r_mul_log2_le (by decide) (by decide +kernel))
  have hLnEta := ln_bounds_of_log_interval _ hEta.1 hEtaPos (-4 * (7 / 10)) (-3 * (69 / 100))
    hEtaLogLo hEtaLogHi (by decide +kernel) (by decide +kernel)
  have hLoEq : defaultControlConfig.betaRange.lower =
      Portable.ln ⟨Acorn.Constants.etaMin1e10Bits⟩ := by dsimp only [defaultControlConfig]
  have hHiEq : defaultControlConfig.betaRange.upper =
      Portable.ln ⟨Acorn.Constants.eta01Bits⟩ := by dsimp only [defaultControlConfig]
  rw [hLoEq, hHiEq]
  exact ⟨le_trans hLnMin.2.2 (by decide +kernel), le_trans (by decide +kernel) hLnEta.2.1⟩

theorem defaultBetaInit_interval :
    -(100 / 10 : ℚ) ≤ numerical32 defaultControlConfig.betaInitial.value ∧
      numerical32 defaultControlConfig.betaInitial.value ≤ -(99 / 10 : ℚ) := by
  have hAl := normal_pos_word32_numerical Acorn.Constants.alphaInit5e5Bits (by decide) (by decide)
  have hAlPos : 0 < numerical32 ⟨Acorn.Constants.alphaInit5e5Bits⟩ := by
    rw [hAl.2]; decide +kernel
  have hAlLo : (49999 / 1000000000 : ℚ) ≤ numerical32 ⟨Acorn.Constants.alphaInit5e5Bits⟩ := by
    rw [hAl.2]; decide +kernel
  have hAlHi : numerical32 ⟨Acorn.Constants.alphaInit5e5Bits⟩ ≤ 50001 / 1000000000 := by
    rw [hAl.2]; decide +kernel
  let xR : ℝ := (numerical32 ⟨Acorn.Constants.alphaInit5e5Bits⟩ : ℝ)
  have hxPosR : 0 < xR := (Rat.cast_pos (K := ℝ)).mpr hAlPos
  have hScaleLog : Real.log ((2 : ℝ) ^ (14 : Int) * xR) =
      (14 : Int) * Real.log 2 + Real.log xR := by
    rw [Real.log_mul (ne_of_gt (zpow_pos r_0_lt_2 14)) (ne_of_gt hxPosR), Real.log_zpow]
  have hyLo : ((819 / 1000 : ℚ) : ℝ) ≤ (2 : ℝ) ^ (14 : Int) * xR := by
    have h1 : (819 / 1000 : ℚ) ≤
        (2 : ℚ) ^ (14 : Int) * numerical32 ⟨Acorn.Constants.alphaInit5e5Bits⟩ :=
      le_trans (by decide +kernel) (mul_le_mul_of_nonneg_left hAlLo (by decide +kernel))
    have hR := q_le_to_r h1
    rw [Rat.cast_mul, r_zpow_cast] at hR; exact hR
  have hyHi : (2 : ℝ) ^ (14 : Int) * xR ≤ ((81922 / 100000 : ℚ) : ℝ) := by
    have h1 : (2 : ℚ) ^ (14 : Int) * numerical32 ⟨Acorn.Constants.alphaInit5e5Bits⟩ ≤
        81922 / 100000 :=
      le_trans (mul_le_mul_of_nonneg_left hAlHi (by decide +kernel)) (by decide +kernel)
    have hR := q_le_to_r h1
    rw [Rat.cast_mul, r_zpow_cast] at hR; exact hR
  have hyPos : 0 < (2 : ℝ) ^ (14 : Int) * xR := mul_pos (zpow_pos r_0_lt_2 14) hxPosR
  have hLogYLo : ((-23 / 100 : ℚ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (14 : Int) * xR) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hyPos
    have hInv := inv_anti₀ ((Rat.cast_pos (K := ℝ)).mpr (by decide +kernel)) hyLo
    have hSub : ((1 - (819 / 1000 : ℚ)⁻¹ : ℚ) : ℝ) ≤ 1 - ((2 : ℝ) ^ (14 : Int) * xR)⁻¹ := by
      rw [Rat.cast_sub, Rat.cast_one, Rat.cast_inv]
      exact sub_le_sub_left hInv 1
    exact le_trans (q_le_to_r (by decide +kernel)) (le_trans hSub h1)
  have hLogYHi : Real.log ((2 : ℝ) ^ (14 : Int) * xR) ≤ ((-198 / 1000 : ℚ) : ℝ) := by
    rw [Real.log_le_iff_le_exp hyPos]
    have hStep : ((15802 / 16000 : ℚ) : ℝ) ≤ Real.exp ((-198 / 16000 : ℚ) : ℝ) := by
      have hA := Real.add_one_le_exp ((-198 / 16000 : ℚ) : ℝ)
      rw [← Rat.cast_one, ← Rat.cast_add] at hA
      exact le_trans (q_le_to_r (by decide +kernel)) hA
    have hPow := pow_le_pow_left₀ (q_nn_to_r (by decide +kernel)) hStep 16
    rw [← Real.exp_nat_mul, ← Rat.cast_natCast, ← Rat.cast_mul, ← Rat.cast_pow] at hPow
    have hArg : (((16 : Nat) : ℚ) * (-198 / 16000 : ℚ) : ℚ) = -198 / 1000 := by decide +kernel
    rw [hArg] at hPow
    exact le_trans hyHi (le_trans (q_le_to_r (by decide +kernel)) hPow)
  have hLogLo : ((-995 / 100 : ℚ) : ℝ) ≤ Real.log xR := by
    have h14 : ((-971 / 100 : ℚ) : ℝ) ≤ (-14 : Int) * Real.log 2 :=
      r_le_mul_log2 (by decide) (by decide +kernel)
    have hEq : Real.log xR = (-14 : Int) * Real.log 2 + Real.log ((2 : ℝ) ^ (14 : Int) * xR) := by
      rw [hScaleLog, Int.cast_neg, neg_mul, neg_add_cancel_left]
    rw [hEq]
    have hAdd := add_le_add h14 hLogYLo
    rw [← Rat.cast_add] at hAdd
    exact le_trans (q_le_to_r (by decide +kernel)) hAdd
  have hLogHi : Real.log xR ≤ ((-9902 / 1000 : ℚ) : ℝ) := by
    have h14 : (-14 : Int) * Real.log 2 ≤ ((-9704 / 1000 : ℚ) : ℝ) :=
      r_mul_log2_le (by decide) (by decide +kernel)
    have hEq : Real.log xR = (-14 : Int) * Real.log 2 + Real.log ((2 : ℝ) ^ (14 : Int) * xR) := by
      rw [hScaleLog, Int.cast_neg, neg_mul, neg_add_cancel_left]
    rw [hEq]
    have hAdd := add_le_add h14 hLogYHi
    rw [← Rat.cast_add] at hAdd
    exact le_trans hAdd (q_le_to_r (by decide +kernel))
  have hLn := ln_bounds_of_log_interval _ hAl.1 hAlPos (-995 / 100) (-9902 / 1000)
    hLogLo hLogHi (by decide +kernel) (by decide +kernel)
  have hBR := betaRange_analytic_bounds
  have hCont : defaultControlConfig.betaRange.Contains
      (Portable.ln ⟨Acorn.Constants.alphaInit5e5Bits⟩) :=
    ⟨hLn.1,
      (numerical32_order _ _ defaultControlConfig.betaRange.lowerFinite hLn.1).mp
        (le_trans hBR.1 (le_trans (by decide +kernel) hLn.2.1)),
      (numerical32_order _ _ hLn.1 defaultControlConfig.betaRange.upperFinite).mp
        (le_trans hLn.2.2 (le_trans (by decide +kernel) hBR.2))⟩
  have hInitEq : defaultControlConfig.betaInitial.value =
      defaultControlConfig.betaRange.saturate
        (Portable.ln ⟨Acorn.Constants.alphaInit5e5Bits⟩) := by
    dsimp only [defaultControlConfig, Bounded32.project]
  have hBetaEq : defaultControlConfig.betaInitial.value =
      Portable.ln ⟨Acorn.Constants.alphaInit5e5Bits⟩ :=
    hInitEq.trans (defaultControlConfig.betaRange.saturate_identity _ hCont)
  rw [hBetaEq]
  exact ⟨le_trans (by decide +kernel) hLn.2.1, le_trans hLn.2.2 (by decide +kernel)⟩

theorem defaultAlpha_interval :
    defaultControlConfig.betaInitialAlpha.Finite ∧
      (1 / 35000 : ℚ) ≤ numerical32 defaultControlConfig.betaInitialAlpha ∧
      numerical32 defaultControlConfig.betaInitialAlpha ≤ 1 / 15000 := by
  rw [defaultControlConfig.betaInitialAlpha_eq]
  have hB := defaultBetaInit_interval
  exact beta_interval_alpha_bounds defaultControlConfig.betaInitial.value
    defaultControlConfig.betaInitial.legal.1
    (le_trans (by decide +kernel) hB.1) (le_trans hB.2 (by decide +kernel))

theorem defaultBetaRange_contains_wide (b : Binary32) (hbF : b.Finite)
    (hbLo : -(87 / 8 : ℚ) ≤ numerical32 b) (hbHi : numerical32 b ≤ -(73 / 8 : ℚ)) :
    defaultControlConfig.betaRange.Contains b := by
  have hBR := betaRange_analytic_bounds
  exact ⟨hbF,
    (numerical32_order _ b defaultControlConfig.betaRange.lowerFinite hbF).mp
      (le_trans hBR.1 (le_trans (by decide +kernel) hbLo)),
    (numerical32_order b _ hbF defaultControlConfig.betaRange.upperFinite).mp
      (le_trans hbHi (le_trans (by decide +kernel) hBR.2))⟩

theorem defaultMetaStep_bounds :
    defaultControlConfig.metaStep.value.Finite ∧
      0 < numerical32 defaultControlConfig.metaStep.value ∧
      numerical32 defaultControlConfig.metaStep.value ≤ 11 / 10000 := by
  have hEq : defaultControlConfig.metaStep.value = ⟨0x3a83126f⟩ := of_decide_eq_true rfl
  have h := normal_pos_word32_numerical 0x3a83126f (by decide) (by decide)
  rw [hEq]; exact ⟨h.1, by rw [h.2]; decide +kernel, by rw [h.2]; decide +kernel⟩

theorem defaultEta_bounds :
    defaultControlConfig.eta.Finite ∧
      (9 / 100 : ℚ) ≤ numerical32 defaultControlConfig.eta ∧
      numerical32 defaultControlConfig.eta ≤ 11 / 100 := by
  have h := normal_pos_word32_numerical Acorn.Constants.eta01Bits (by decide) (by decide)
  refine ⟨h.1, ?_, ?_⟩
  · change (9 / 100 : ℚ) ≤ numerical32 ⟨Acorn.Constants.eta01Bits⟩
    rw [h.2]; decide +kernel
  · change numerical32 ⟨Acorn.Constants.eta01Bits⟩ ≤ 11 / 100
    rw [h.2]; decide +kernel

private theorem symmetric32_contains_of_abs_le (domain : Symmetric32) (x : Binary32)
    (hx : x.Finite) (hLe : |numerical32 x| ≤ numerical32 domain.range.upper) :
    domain.range.Contains x := by
  have hUpperNN := le_trans (abs_nonneg _) hLe
  have hMagEq : domain.range.lower.magnitude = domain.range.upper.magnitude := by
    rw [domain.symmetric]; unfold Binary32.magnitude Binary32.negate
    have hMask : (domain.range.upper.bits ^^^ 0x80000000) &&& 0x7fffffff =
        domain.range.upper.bits &&& 0x7fffffff := by
      apply UInt32.toNat.inj
      change ((domain.range.upper.bits.toNat ^^^ 2 ^ 31) &&& (2 ^ 31 - 1)) =
        (domain.range.upper.bits.toNat &&& (2 ^ 31 - 1))
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
    rw [hMask]
  have hMagLe := (numerical32_magnitude_order x domain.range.upper hx domain.range.upperFinite).mp
    (by rwa [abs_of_nonneg hUpperNN])
  have hZKey : Binary32.zero.key = 0 := rfl
  have hZeroLo := domain.zeroLegal.2.1; have hZeroHi := domain.zeroLegal.2.2
  rw [hZKey] at hZeroLo hZeroHi
  refine ⟨hx, ?_, ?_⟩
  · rw [Binary32.key_eq_negative domain.range.lower] at hZeroLo ⊢
    rw [Binary32.key_eq_negative x, hMagEq]
    cases hL : domain.range.lower.negative <;> cases hX : x.negative <;>
      simp only [hL, Bool.false_eq_true, ↓reduceIte] at hZeroLo ⊢ <;> omega
  · rw [Binary32.key_eq_negative domain.range.upper] at hZeroHi ⊢
    rw [Binary32.key_eq_negative x]
    cases hU : domain.range.upper.negative <;> cases hX : x.negative <;>
      simp only [hU, Bool.false_eq_true, ↓reduceIte] at hZeroHi ⊢ <;> omega

theorem projSym_id (domain : Symmetric32) (x : Binary32) (hx : x.Finite)
    (hLe : |numerical32 x| ≤ numerical32 domain.range.upper) :
    (Bounded32.projectSymmetric domain x).value = x :=
  domain.symmetric_project_identity x (symmetric32_contains_of_abs_le domain x hx hLe)

theorem weight100_upper :
    numerical32 defaultControlConfig.weightBound.range.upper = 100 := by
  have hEq : defaultControlConfig.weightBound.range.upper = ⟨0x42c80000⟩ := by
    dsimp only [defaultControlConfig, horizon100Bound, symmetricOfBound]
  rw [hEq]
  exact (normal_pos_word32_numerical 0x42c80000 (by decide) (by decide)).2.trans (by decide +kernel)

theorem trace1024_upper :
    numerical32 defaultControlConfig.traceBound.range.upper = 1024 := by
  have hEq : defaultControlConfig.traceBound.range.upper = ⟨0x44800000⟩ := by
    dsimp only [defaultControlConfig, trace1024Bound, symmetricOfBound]
  rw [hEq]
  exact (normal_pos_word32_numerical 0x44800000 (by decide) (by decide)).2.trans (by decide +kernel)

theorem value1024_upper :
    numerical32 defaultControlConfig.valueBound.range.upper = 1024 := by
  have hEq : defaultControlConfig.valueBound.range.upper = ⟨0x44800000⟩ := by
    dsimp only [defaultControlConfig, value1024Bound, symmetricOfBound]
  rw [hEq]
  exact (normal_pos_word32_numerical 0x44800000 (by decide) (by decide)).2.trans (by decide +kernel)

private theorem b32_mul_zero_r (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical32 y = 0) : (x.mul y).Finite ∧ numerical32 (x.mul y) = 0 := by
  have hF := b32_mul_finite_of_abs_le x y hx hy (by rw [hy0, mul_zero, abs_zero]; decide +kernel)
  have hR := binary32_mul_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩

private theorem b32_mul_zero_l (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical32 x = 0) : (x.mul y).Finite ∧ numerical32 (x.mul y) = 0 := by
  have hF := b32_mul_finite_of_abs_le x y hx hy (by rw [hx0, zero_mul, abs_zero]; decide +kernel)
  have hR := binary32_mul_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩

private theorem b32_add_zero_l (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical32 x = 0) (hyB : |numerical32 y| ≤ 64) :
    (x.add y).Finite ∧ numerical32 (x.add y) = numerical32 y := by
  have hF := b32_add_finite_of_abs_le x y hx hy (by rw [hx0, zero_add]; exact hyB)
  have hR := binary32_add_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_add, roundNearestEven_exact32 y hy] at hR
  exact ⟨hF, Rat.cast_inj.mp hR⟩

private theorem b32_sub_zero_r (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical32 y = 0) (hxB : |numerical32 x| ≤ 64) :
    (x.sub y).Finite ∧ numerical32 (x.sub y) = numerical32 x := by
  have hF := b32_sub_finite_of_abs_le x y hx hy (by rw [hy0, sub_zero]; exact hxB)
  have hR := binary32_sub_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, sub_zero, roundNearestEven_exact32 x hx] at hR
  exact ⟨hF, Rat.cast_inj.mp hR⟩

theorem b32_mul_bound (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x * numerical32 y| ≤ 64) :
    (x.mul y).Finite ∧
      |numerical32 (x.mul y) - numerical32 x * numerical32 y| ≤
        |numerical32 x * numerical32 y| / 16777216 + 1 / 2 ^ 150 := by
  have hF := b32_mul_finite_of_abs_le x y hx hy hB
  exact ⟨hF, binary32_mul_relative x y hx hy hF⟩

theorem b32_add_bound (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x + numerical32 y| ≤ 64) :
    (x.add y).Finite ∧
      |numerical32 (x.add y) - (numerical32 x + numerical32 y)| ≤
        |numerical32 x + numerical32 y| / 16777216 + 1 / 2 ^ 150 := by
  have hF := b32_add_finite_of_abs_le x y hx hy hB
  exact ⟨hF, binary32_add_relative x y hx hy hF⟩

theorem b32_sub_bound (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x - numerical32 y| ≤ 64) :
    (x.sub y).Finite ∧
      |numerical32 (x.sub y) - (numerical32 x - numerical32 y)| ≤
        |numerical32 x - numerical32 y| / 16777216 + 1 / 2 ^ 150 := by
  have hF := b32_sub_finite_of_abs_le x y hx hy hB
  exact ⟨hF, binary32_sub_relative x y hx hy hF⟩

private theorem b32_eq_of_num_nonzero (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hEq : numerical32 x = numerical32 y) (hNe : numerical32 x ≠ 0) : x = y := by
  have hKey : x.key = y.key := le_antisymm
    ((numerical32_order x y hx hy).mp (le_of_eq hEq))
    ((numerical32_order y x hy hx).mp (le_of_eq hEq.symm))
  have hxMagNe : x.magnitude ≠ 0 := fun hMag0 => by
    have hK0 : x.key = 0 := by rw [Binary32.key_eq_negative, hMag0]; split <;> rfl
    have hGe := (numerical32_order .zero x binary32_zero_finite hx).mpr
      (by rw [hK0]; exact le_refl 0)
    have hLe := (numerical32_order x .zero hx binary32_zero_finite).mpr
      (by rw [hK0]; exact le_refl 0)
    rw [binary32_zero_numerical] at hGe hLe; exact hNe (le_antisymm hLe hGe)
  have hSM : x.negative = y.negative ∧ x.magnitude = y.magnitude := by
    rw [Binary32.key_eq_negative, Binary32.key_eq_negative] at hKey
    cases hNx : x.negative <;> cases hNy : y.negative <;>
      simp only [hNx, hNy, Bool.false_eq_true, ↓reduceIte] at hKey <;> [exact ⟨rfl, by omega⟩;
      omega; omega; exact ⟨rfl, by omega⟩]
  have hMod : ∀ u : Binary32, u.bits.toNat % 2 ^ 31 = u.magnitude := fun u => by
    change u.bits.toNat % 2 ^ 31 = u.bits.toNat &&& (2 ^ 31 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have hDiv : ∀ u : Binary32, u.bits.toNat / 2 ^ 31 = if u.negative then 1 else 0 := fun u => by
    have hS := word32_sign_exact u.bits; have hb := u.bits.toNat_lt
    by_cases hZ : u.bits &&& 0x80000000 = 0
    · have hN := congrArg UInt32.toNat hZ; rw [hS] at hN
      change (u.bits.toNat / 2 ^ 31) * 2 ^ 31 = 0 at hN
      simp only [Binary32.negative, hZ, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; omega
    · have hN : ((u.bits &&& 0x80000000 : UInt32).toNat) ≠ 0 :=
        fun h0 => hZ (UInt32.toNat.inj h0)
      rw [hS] at hN
      simp only [Binary32.negative, bne_iff_ne, ne_eq, hZ, not_false_eq_true, ↓reduceIte]; omega
  cases x with | mk xb => cases y with | mk yb =>
  congr 1; apply UInt32.toNat.inj
  have hEqD : xb.toNat / 2 ^ 31 = yb.toNat / 2 ^ 31 := by rw [hDiv ⟨xb⟩, hDiv ⟨yb⟩, hSM.1]
  have hEqM : xb.toNat % 2 ^ 31 = yb.toNat % 2 ^ 31 := by rw [hMod ⟨xb⟩, hMod ⟨yb⟩, hSM.2]
  rw [← Nat.div_add_mod xb.toNat (2 ^ 31), ← Nat.div_add_mod yb.toNat (2 ^ 31), hEqD, hEqM]

theorem narrow_error_of_abs_le_64 (x : Binary64) (hx : x.Finite)
    (hB : |numerical64 x| ≤ 64) :
    (Conversion.narrow x).Finite ∧ |numerical32 (Conversion.narrow x) - numerical64 x| ≤
      1 / 50000 := by
  have hR : |(numerical64 x : ℝ)| ≤ (2 : ℝ) ^ (6 : Int) := by
    have h := q_le_to_r (le_trans hB (by decide +kernel : (64 : ℚ) ≤ 2 ^ (6 : Int)))
    rw [Rat.cast_abs, r_zpow_cast] at h; exact h
  have hF : (Conversion.narrow x).Finite := narrow_finite_of_abs_lt x hx (by
    have hLt : (2 : ℝ) ^ (6 : Int) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
      have hQ := (Rat.cast_lt (K := ℝ)).mpr
        (by decide +kernel :
          (2 : ℚ) ^ (6 : Int) < (2 - (2 : ℚ) ^ (-24 : Int)) * (2 : ℚ) ^ (127 : Int))
      rw [Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat, r_zpow_cast, r_zpow_cast, r_zpow_cast] at hQ
      exact hQ
    exact lt_of_le_of_lt hR hLt)
  have hNR := narrow_roundNearestEven x hx hF
  have hU : ulp Format.binary32 (numerical64 x : ℝ) ≤ (2 : ℝ) ^ (-17 : Int) := by
    rw [← ulp_abs]
    have hZ := ulp_zpow Format.binary32 6
    have hE : Format.binary32.targetExponent (6 + 1) = -17 := rfl
    exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) hR) (le_of_eq (by rw [hZ, hE]))
  have hErrR : |(numerical32 (Conversion.narrow x) : ℝ) - (numerical64 x : ℝ)| ≤
      ((1 / 50000 : ℚ) : ℝ) := by
    rw [hNR]
    have hQ := q_le_to_r (by decide +kernel : (2 : ℚ) ^ (-17 : Int) / 2 ≤ 1 / 50000)
    rw [Rat.cast_div, r_zpow_cast, Rat.cast_ofNat] at hQ
    exact le_trans (roundNearestEven_half_ulp Format.binary32 _)
      (le_trans (div_le_div_of_nonneg_right hU r_0_le_2) hQ)
  rw [← Rat.cast_sub, ← Rat.cast_abs] at hErrR
  exact ⟨hF, (Rat.cast_le (K := ℝ)).mp hErrR⟩

theorem tdError_bounded (r gamma boot vOld : Binary32) (R B V : ℚ)
    (hr : r.Finite) (hR : |numerical32 r| ≤ R) (hRLe : R ≤ 40)
    (hBoot : boot.Finite) (hB : |numerical32 boot| ≤ B) (hBLe : B ≤ 1)
    (hvOld : vOld.Finite) (hV : |numerical32 vOld| ≤ V) (hVLe : V ≤ 1) :
    (tdError r gamma boot vOld).Finite ∧
      |numerical32 (tdError r gamma boot vOld)| ≤ R + B + V + 1 / 10000 := by
  unfold tdError
  have hGC := Acorn.Poly.unitInterval.saturate_contains gamma
  have hG0 : 0 ≤ numerical32 (Acorn.Poly.unitInterval.saturate gamma) := by
    have h := (numerical32_order .zero _ binary32_zero_finite hGC.1).mpr hGC.2.1
    rwa [binary32_zero_numerical] at h
  have hG1 : numerical32 (Acorn.Poly.unitInterval.saturate gamma) ≤ 1 := by
    have h := (numerical32_order _ .one hGC.1 binary32_one_finite).mpr hGC.2.2
    rwa [binary32_one_numerical] at h
  have hEps9 : (1 / 137438953472 : ℚ) ≤ 1 / 1000000000 := by decide +kernel
  have hProd : |numerical64 (Conversion.widen (Acorn.Poly.unitInterval.saturate gamma)) *
      numerical64 (Conversion.widen boot)| ≤ B := by
    rw [numerical_widen_exact _ hGC.1, numerical_widen_exact _ hBoot, abs_mul, abs_of_nonneg hG0]
    exact le_trans (mul_le_mul hG1 hB (abs_nonneg _) zero_le_one) (le_of_eq (one_mul B))
  let gn := (Conversion.widen (Acorn.Poly.unitInterval.saturate gamma)).mul (Conversion.widen boot)
  have hM := binary64_mul_finite_error _ _ (Conversion.widen_finite _ hGC.1)
    (Conversion.widen_finite _ hBoot) (le_trans hProd (le_trans hBLe (by decide +kernel)))
  have hMB : |numerical64 gn| ≤ B + 1 / 1000000 :=
    le_trans (q_abs_le_of_sub (le_trans hM.2 hEps9) hProd) (add_le_add le_rfl (by decide +kernel))
  have hAddAbs : |numerical64 (Conversion.widen r) + numerical64 gn| ≤ R + B + 1 / 1000000 := by
    rw [numerical_widen_exact r hr, add_assoc]
    exact le_trans (abs_add_le _ _) (add_le_add hR hMB)
  let rgn := (Conversion.widen r).add gn
  have hA := binary64_add_finite_error (Conversion.widen r) gn (Conversion.widen_finite r hr) hM.1
    (le_trans hAddAbs (le_trans (add_le_add (add_le_add hRLe hBLe) le_rfl) (by decide +kernel)))
  have hAB : |numerical64 rgn| ≤ R + B + 1 / 100000 :=
    le_trans (q_abs_le_of_sub (le_trans hA.2 hEps9) hAddAbs)
      (by rw [add_assoc]; exact add_le_add le_rfl (by decide +kernel))
  have hSubAbs : |numerical64 rgn - numerical64 (Conversion.widen vOld)| ≤
      R + B + V + 1 / 100000 := by
    rw [numerical_widen_exact vOld hvOld]
    have h := le_trans (abs_sub (numerical64 rgn) (numerical32 vOld)) (add_le_add hAB hV)
    rwa [add_right_comm] at h
  let diff64 := rgn.sub (Conversion.widen vOld)
  have hS := binary64_sub_finite_error rgn (Conversion.widen vOld) hA.1
    (Conversion.widen_finite vOld hvOld)
    (le_trans hSubAbs (le_trans (add_le_add (add_le_add (add_le_add hRLe hBLe) hVLe) le_rfl)
      (by decide +kernel)))
  have hSB : |numerical64 diff64| ≤ R + B + V + 1 / 50000 :=
    le_trans (q_abs_le_of_sub (le_trans hS.2 hEps9) hSubAbs)
      (by rw [add_assoc]; exact add_le_add le_rfl (by decide +kernel))
  have hN := narrow_error_of_abs_le_64 diff64 hS.1
    (le_trans hSB (le_trans (add_le_add (add_le_add (add_le_add hRLe hBLe) hVLe) le_rfl)
      (by decide +kernel)))
  exact ⟨hN.1, le_trans (q_abs_le_of_sub hN.2 hSB)
    (by rw [add_assoc]; exact add_le_add le_rfl (by decide +kernel))⟩

def ZeroSlot (sl : Slot defaultControlConfig) : Prop :=
  numerical32 sl.weight.value = 0 ∧
  sl.beta = defaultControlConfig.betaInitial ∧
  sl.alpha = defaultControlConfig.betaInitialAlpha ∧
  numerical32 sl.z.value = 0 ∧
  numerical32 sl.zDelta.value = 0 ∧
  numerical32 sl.zBar.value = 0 ∧
  numerical32 sl.p.value = 0 ∧
  numerical32 sl.h.value = 0 ∧
  numerical32 sl.hOld.value = 0 ∧
  numerical32 sl.hTemp.value = 0 ∧
  numerical32 sl.deltaWeight.value = 0

private theorem slot_initial_zeroSlot_gen (cfg : RealSwiftTdConfig) :
    numerical32 (Slot.initial cfg).weight.value = 0 ∧
    (Slot.initial cfg).beta = cfg.betaInitial ∧
    (Slot.initial cfg).alpha = cfg.betaInitialAlpha ∧
    numerical32 (Slot.initial cfg).z.value = 0 ∧
    numerical32 (Slot.initial cfg).zDelta.value = 0 ∧
    numerical32 (Slot.initial cfg).zBar.value = 0 ∧
    numerical32 (Slot.initial cfg).p.value = 0 ∧
    numerical32 (Slot.initial cfg).h.value = 0 ∧
    numerical32 (Slot.initial cfg).hOld.value = 0 ∧
    numerical32 (Slot.initial cfg).hTemp.value = 0 ∧
    numerical32 (Slot.initial cfg).deltaWeight.value = 0 :=
  ⟨binary32_zero_numerical, rfl, rfl, binary32_zero_numerical, binary32_zero_numerical,
    binary32_zero_numerical, binary32_zero_numerical, binary32_zero_numerical,
    binary32_zero_numerical, binary32_zero_numerical, binary32_zero_numerical⟩

theorem slot_initial_zeroSlot : ZeroSlot (Slot.initial defaultControlConfig) :=
  slot_initial_zeroSlot_gen defaultControlConfig

private theorem project_self_eq {r : Interval32} (b : Bounded32 r) :
    Bounded32.project r b.value = b := by
  have hV : (Bounded32.project r b.value).value = b.value := r.saturate_identity b.value b.legal
  cases h1 : Bounded32.project r b.value with
  | mk v1 l1 => cases b with | mk v2 l2 => rw [h1] at hV; dsimp only at hV; subst hV; rfl

private theorem alphaAfter_self {r : Interval32} (b : Bounded32 r) (a : Binary32) :
    alphaAfter b a b = a := by
  unfold alphaAfter; rw [ite_eq_left rfl]

private theorem projSym_zero_trace (x : Binary32) (hx : x.Finite) (h0 : numerical32 x = 0) :
    numerical32 (Bounded32.projectSymmetric defaultControlConfig.traceBound x).value = 0 := by
  rw [projSym_id _ _ hx (by rw [h0, abs_zero, trace1024_upper]; decide +kernel)]
  exact h0

theorem firstLoopSlot_preserves_zeroSlot (delta vDelta decay : Binary32)
    (hDF : delta.Finite) (hDB : |numerical32 delta| ≤ 40)
    (hVF : vDelta.Finite) (hVB : |numerical32 vDelta| ≤ 4)
    (hDecF : decay.Finite)
    (sl : Slot defaultControlConfig) (hZ : ZeroSlot sl) :
    ZeroSlot (firstLoopSlot defaultControlConfig delta vDelta decay .one sl) := by
  rcases hZ with ⟨hW, hB, hA, hZ0, hZD, hZB, hP, hH, hHO, hHT, hDW⟩
  unfold firstLoopSlot
  have hMag : (Binary32.one).magnitudeEq 0 = false := rfl
  have hUnit : b32NumericallyEqual .one .one = true := rfl
  simp only [hMag, hUnit, Bool.false_eq_true, ↓reduceIte]
  have hDZ := b32_mul_zero_r delta sl.z.value hDF sl.z.legal.1 hZ0
  have hZV := b32_mul_zero_l sl.zDelta.value vDelta sl.zDelta.legal.1 hVF hZD
  have hRawDw := b32_sub_zero_r _ _ hDZ.1 hZV.1 hZV.2 (by rw [hDZ.2, abs_zero]; decide +kernel)
  have hDw0 : numerical32 ((delta.mul sl.z.value).sub (sl.zDelta.value.mul vDelta)) = 0 :=
    hRawDw.2.trans hDZ.2
  have hRawW := b32_add_zero_l sl.weight.value _ sl.weight.legal.1 hRawDw.1 hW
    (by rw [hDw0, abs_zero]; decide +kernel)
  have hRawW0 : numerical32 (sl.weight.value.add _) = 0 := hRawW.2.trans hDw0
  have hNW := projSym_id defaultControlConfig.weightBound _ hRawW.1
    (by rw [hRawW0, abs_zero, weight100_upper]; decide +kernel)
  have hNotClip : (!(b32NumericallyEqual
      (Bounded32.projectSymmetric defaultControlConfig.weightBound
        (sl.weight.value.add ((delta.mul sl.z.value).sub (sl.zDelta.value.mul vDelta)))).value
      (sl.weight.value.add ((delta.mul sl.z.value).sub (sl.zDelta.value.mul vDelta))))) =
      false := by
    rw [hNW]; unfold b32NumericallyEqual
    rw [Binary32.finite_not_nan _ hRawW.1]
    simp only [beq_self_eq_true]; rfl
  simp only [hNotClip, Bool.false_eq_true, ↓reduceIte]
  have hAl := defaultAlpha_interval
  have hAlPos : 0 < numerical32 defaultControlConfig.betaInitialAlpha :=
    lt_of_lt_of_le (by decide +kernel) hAl.2.1
  have hPosAl : Binary32.zero.less sl.alpha = true := by
    rw [hA, numerical32_less .zero _ binary32_zero_finite hAl.1, binary32_zero_numerical,
      decide_eq_true_eq]
    exact hAlPos
  have hSrD : (defaultControlConfig.metaStep.value.div sl.alpha).Finite ∧
      |numerical32 (defaultControlConfig.metaStep.value.div sl.alpha)| ≤ 45 := by
    rw [hA]
    have hM := defaultMetaStep_bounds
    have hQ : |numerical32 defaultControlConfig.metaStep.value /
        numerical32 defaultControlConfig.betaInitialAlpha| ≤ 40 := by
      rw [abs_div, abs_of_pos hM.2.1, abs_of_pos hAlPos, div_le_iff₀ hAlPos]
      exact le_trans hM.2.2
        (le_trans (by decide +kernel : (11 / 10000 : ℚ) ≤ 40 * (1 / 35000))
          (mul_le_mul_of_nonneg_left hAl.2.1 (by decide +kernel)))
    have hD := b32_div_finite_error_64 _ _ hM.1 hAl.1 (ne_of_gt hAlPos)
      (le_trans hQ (by decide +kernel))
    exact ⟨hD.1, le_trans (q_abs_le_of_sub hD.2 hQ) (by decide +kernel)⟩
  have hDV44 : |numerical32 delta - numerical32 vDelta| ≤ 44 :=
    le_trans (abs_sub _ _) (le_trans (add_le_add hDB hVB) (by decide +kernel))
  have hMetaF := b32_sub_finite_of_abs_le delta vDelta hDF hVF
    (le_trans hDV44 (by decide +kernel))
  have hMetaB : |numerical32 (delta.sub vDelta)| ≤ 45 := by
    have hE := binary32_sub_relative delta vDelta hDF hVF hMetaF
    have hE1 : |numerical32 (delta.sub vDelta) - (numerical32 delta - numerical32 vDelta)| ≤
        44 / 16777216 + 1 / 1000000 :=
      le_trans hE
        (add_le_add (div_le_div_of_nonneg_right hDV44 (by decide +kernel)) (by decide +kernel))
    exact le_trans (q_abs_le_of_sub hE1 hDV44) (by decide +kernel)
  have hSrMulF : ((if Binary32.zero.less sl.alpha then
      defaultControlConfig.metaStep.value.div sl.alpha else .zero).mul
      (delta.sub vDelta)).Finite := by
    rw [hPosAl, ite_eq_left rfl]
    exact b32_mul_finite_of_abs_le_4096 _ _ hSrD.1 hMetaF (by
      rw [abs_mul]
      exact le_trans (mul_le_mul hSrD.2 hMetaB (abs_nonneg _) (by decide +kernel))
        (by decide +kernel))
  let betaStepTerm := ((if Binary32.zero.less sl.alpha then
      defaultControlConfig.metaStep.value.div sl.alpha else .zero).mul
    (delta.sub vDelta)).mul sl.p.value
  have hRM := b32_mul_zero_r _ sl.p.value hSrMulF sl.p.legal.1 hP
  have hStepB : sl.beta.value.add betaStepTerm = sl.beta.value := by
    have hBI := defaultBetaInit_interval
    have hAB := binary32_add_zero_right sl.beta.value betaStepTerm sl.beta.legal.1 hRM.1 hRM.2
      (by rw [hB]
          exact abs_le.mpr
            ⟨le_trans (by decide +kernel) hBI.1, le_trans hBI.2 (by decide +kernel)⟩)
    have hNe : numerical32 sl.beta.value ≠ 0 := by
      rw [hB]; exact ne_of_lt (lt_of_le_of_lt hBI.2 (by decide +kernel))
    exact b32_eq_of_num_nonzero _ _ hAB.1 sl.beta.legal.1 hAB.2 (by rw [hAB.2]; exact hNe)
  have hNextB : Bounded32.project defaultControlConfig.betaRange (sl.beta.value.add betaStepTerm) =
      defaultControlConfig.betaInitial := by
    rw [hStepB, hB]; exact project_self_eq defaultControlConfig.betaInitial
  have hNextA : alphaAfter sl.beta sl.alpha
      (Bounded32.project defaultControlConfig.betaRange (sl.beta.value.add betaStepTerm)) =
      defaultControlConfig.betaInitialAlpha := by
    rw [hNextB, hB, hA]; exact alphaAfter_self _ _
  have hDZB := b32_mul_zero_r delta sl.zBar.value hDF sl.zBar.legal.1 hZB
  have hHTAdd := b32_add_zero_l sl.hTemp.value _ sl.hTemp.legal.1 hDZB.1 hHT
    (by rw [hDZB.2, abs_zero]; decide +kernel)
  have hNextH := b32_sub_zero_r _ _ hHTAdd.1 hZV.1 hZV.2
    (by rw [hHTAdd.2, hDZB.2, abs_zero]; decide +kernel)
  have hNextH0 : numerical32 ((sl.hTemp.value.add (delta.mul sl.zBar.value)).sub
      (sl.zDelta.value.mul vDelta)) = 0 := hNextH.2.trans (hHTAdd.2.trans hDZB.2)
  have hNZ := b32_mul_zero_l sl.z.value decay sl.z.legal.1 hDecF hZ0
  have hNZB := b32_mul_zero_l sl.zBar.value decay sl.zBar.legal.1 hDecF hZB
  have hNP := b32_mul_zero_l sl.p.value decay sl.p.legal.1 hDecF hP
  exact ⟨by rw [hNW]; exact hRawW0, hNextB, hNextA,
    projSym_zero_trace _ hNZ.1 hNZ.2,
    binary32_zero_numerical,
    projSym_zero_trace _ hNZB.1 hNZB.2,
    projSym_zero_trace _ hNP.1 hNP.2,
    projSym_zero_trace _ hNextH.1 hNextH0,
    projSym_zero_trace _ sl.h.legal.1 hH,
    projSym_zero_trace _ hNextH.1 hNextH0,
    projSym_zero_trace _ hRawDw.1 hDw0⟩

theorem secondLoopSlot_preserves_weight (ov : Bool) (scale oneSubT : Binary32)
    (sl : Slot defaultControlConfig) (phi : Binary32) :
    (secondLoopSlot defaultControlConfig ov scale oneSubT sl phi).weight = sl.weight := by
  unfold secondLoopSlot; split <;> rfl

def BoundedSlot (W Z H P βLo βHi ALo AHi : ℚ) (sl : Slot defaultControlConfig) : Prop :=
  |numerical32 sl.weight.value| ≤ W ∧
  |numerical32 sl.z.value| ≤ Z ∧
  |numerical32 sl.zDelta.value| ≤ Z ∧
  |numerical32 sl.zBar.value| ≤ Z ∧
  |numerical32 sl.h.value| ≤ H ∧
  |numerical32 sl.hOld.value| ≤ H ∧
  |numerical32 sl.hTemp.value| ≤ H ∧
  |numerical32 sl.p.value| ≤ P ∧
  |numerical32 sl.deltaWeight.value| ≤ W ∧
  βLo ≤ numerical32 sl.beta.value ∧
  numerical32 sl.beta.value ≤ βHi ∧
  ALo ≤ numerical32 sl.alpha ∧
  numerical32 sl.alpha ≤ AHi

theorem zeroSlot_boundedSlot {W Z H P βLo βHi ALo AHi : ℚ}
    (hW : 0 ≤ W) (hZ : 0 ≤ Z) (hH : 0 ≤ H) (hP : 0 ≤ P)
    (hBLo : βLo ≤ -(100 / 10 : ℚ)) (hBHi : -(99 / 10 : ℚ) ≤ βHi)
    (hALo : ALo ≤ 1 / 35000) (hAHi : 1 / 15000 ≤ AHi)
    {sl : Slot defaultControlConfig} (hZero : ZeroSlot sl) :
    BoundedSlot W Z H P βLo βHi ALo AHi sl := by
  rcases hZero with ⟨hw, hb, ha, hz, hzd, hzb, hp, hh, hho, hht, hdw⟩
  have hBI := defaultBetaInit_interval
  have hAI := defaultAlpha_interval
  refine ⟨by rw [hw, abs_zero]; exact hW, by rw [hz, abs_zero]; exact hZ,
    by rw [hzd, abs_zero]; exact hZ, by rw [hzb, abs_zero]; exact hZ,
    by rw [hh, abs_zero]; exact hH, by rw [hho, abs_zero]; exact hH,
    by rw [hht, abs_zero]; exact hH, by rw [hp, abs_zero]; exact hP,
    by rw [hdw, abs_zero]; exact hW, by rw [hb]; exact le_trans hBLo hBI.1,
    by rw [hb]; exact le_trans hBI.2 hBHi, by rw [ha]; exact le_trans hALo hAI.2.1,
    by rw [ha]; exact le_trans hAI.2.2 hAHi⟩

end AcornVerif.V2.AgentV2PerceivingFrame2Control
