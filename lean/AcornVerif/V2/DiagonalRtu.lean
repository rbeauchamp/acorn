module

public import AcornPrimitives.DiagonalRtu
public import AcornVerif.PortableActivationError
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds

namespace AcornVerif.V2.DiagonalRtu

private theorem rtr {a b c : ℝ} : a ≤ b → b ≤ c → a ≤ c := le_trans
private theorem rtr_lt {a b c : ℝ} : a < b → b ≤ c → a < c := lt_of_lt_of_le
private theorem rle_lt {a b c : ℝ} : a ≤ b → b < c → a < c := lt_of_le_of_lt
private theorem rlt_le {a b : ℝ} : a < b → a ≤ b := le_of_lt
private theorem rle_rfl (a : ℝ) : a ≤ a := le_refl a
private theorem r_ne_gt {a b : ℝ} (h : a < b) : b ≠ a := ne_of_gt h
private theorem r0le1 : (0 : ℝ) ≤ 1 := zero_le_one
private theorem r0le2 : (0 : ℝ) ≤ 2 := zero_le_two
private theorem r0lt1 : (0 : ℝ) < 1 := zero_lt_one
private theorem r0lt2 : (0 : ℝ) < 2 := two_pos
private theorem r1le2 : (1 : ℝ) ≤ 2 := one_le_two
private theorem r2ne0 : (2 : ℝ) ≠ 0 := two_ne_zero
private theorem radd {a b c d : ℝ} : a ≤ b → c ≤ d → a + c ≤ b + d := add_le_add
private theorem radd_nn {a b : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ a + b := add_nonneg
private theorem radd_pos {a b : ℝ} : 0 < a → 0 < b → 0 < a + b := add_pos
private theorem rsub_le {a b c d : ℝ} : a ≤ b → c ≤ d → a - d ≤ b - c := sub_le_sub
private theorem rsub_r {a b : ℝ} (h : a ≤ b) (c : ℝ) : a - c ≤ b - c := sub_le_sub_right h c
private theorem rsub_l {a b : ℝ} (h : a ≤ b) (c : ℝ) : c - b ≤ c - a := sub_le_sub_left h c
private theorem rsub_self_le {a b : ℝ} (hb : 0 ≤ b) : a - b ≤ a := sub_le_self a hb
private theorem rneg_le {a b : ℝ} (h : a ≤ b) : -b ≤ -a := neg_le_neg h
private theorem rneg_np {a : ℝ} (h : 0 ≤ a) : -a ≤ 0 := neg_nonpos.mpr h
private theorem rneg_nn {a : ℝ} (h : a ≤ 0) : 0 ≤ -a := neg_nonneg.mpr h
private theorem rmul_l {a b c : ℝ} : a ≤ b → 0 ≤ c → c * a ≤ c * b := mul_le_mul_of_nonneg_left
private theorem rmul_r {a b c : ℝ} : a ≤ b → 0 ≤ c → a * c ≤ b * c := mul_le_mul_of_nonneg_right
private theorem rmul {a b c d : ℝ} : a ≤ b → c ≤ d → 0 ≤ c → 0 ≤ b → a * c ≤ b * d := mul_le_mul
private theorem rmul_nn {a b : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ a * b := mul_nonneg
private theorem rmul_pos {a b : ℝ} : 0 < a → 0 < b → 0 < a * b := mul_pos
private theorem rmul_lt_l {a b c : ℝ} : a < b → 0 < c → c * a < c * b := mul_lt_mul_of_pos_left
private theorem rdiv_nn {a b : ℝ} : 0 ≤ a → 0 ≤ b → 0 ≤ a / b := div_nonneg
private theorem rdiv_pos {a b : ℝ} : 0 < a → 0 < b → 0 < a / b := div_pos
private theorem rdiv_le_r {a b c : ℝ} : a ≤ b → 0 ≤ c → a / c ≤ b / c := div_le_div_of_nonneg_right
private theorem rdiv_le_iff {a b c : ℝ} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := div_le_iff₀ hc
private theorem rle_div_iff {a b c : ℝ} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := le_div_iff₀ hc
private theorem rdiv_le_self {a b : ℝ} : 0 ≤ a → 1 ≤ b → a / b ≤ a := div_le_self
private theorem rsq_nn (a : ℝ) : 0 ≤ a ^ 2 := sq_nonneg a
private theorem rsq_pos {a : ℝ} (h : 0 < a) : 0 < a ^ 2 := sq_pos_of_pos h
private theorem rpow_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n :=
  pow_le_pow_left₀ ha hab n
private theorem r2zpow_pos (k : Int) : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
private theorem r2zpow_nn (k : Int) : (0 : ℝ) ≤ (2 : ℝ) ^ k := zpow_nonneg zero_le_two k
private theorem r2zpow_mono {a b : Int} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  zpow_le_zpow_right₀ one_le_two h
private theorem r2zpow_add (a b : Int) : (2 : ℝ) ^ (a + b) = (2 : ℝ) ^ a * (2 : ℝ) ^ b :=
  zpow_add₀ two_ne_zero a b
private theorem rabs_nn (a : ℝ) : 0 ≤ |a| := abs_nonneg a
private theorem rabs_of_nn {a : ℝ} (h : 0 ≤ a) : |a| = a := abs_of_nonneg h
private theorem rabs_of_pos {a : ℝ} (h : 0 < a) : |a| = a := abs_of_pos h
private theorem rabs_of_np {a : ℝ} (h : a ≤ 0) : |a| = -a := abs_of_nonpos h
private theorem rabs_zero : |(0 : ℝ)| = 0 := abs_zero
private theorem rabs_one : |(1 : ℝ)| = 1 := abs_one
private theorem rabs_neg (a : ℝ) : |-a| = |a| := abs_neg a
private theorem rabs_mul (a b : ℝ) : |a * b| = |a| * |b| := abs_mul a b
private theorem rabs_div (a b : ℝ) : |a / b| = |a| / |b| := abs_div a b
private theorem rabs_add (a b : ℝ) : |a + b| ≤ |a| + |b| := abs_add_le a b
private theorem rabs_sub (a b : ℝ) : |a - b| ≤ |a| + |b| := abs_sub a b
private theorem rabs_sub_comm (a b : ℝ) : |a - b| = |b - a| := abs_sub_comm a b
private theorem rabs_le_iff {a b : ℝ} : |a| ≤ b ↔ -b ≤ a ∧ a ≤ b := abs_le
private theorem rabs_of_nn_le {x b : ℝ} (h0 : 0 ≤ x) (hb : x ≤ b) : |x| ≤ b := by
  rw [rabs_of_nn h0]; exact hb
private theorem rsub_self_abs (x : ℝ) : |x - x| ≤ 0 := by rw [sub_self, rabs_zero]
private theorem r_mul_zero (a : ℝ) : a * 0 = 0 := mul_zero a
private theorem r_zero_mul (a : ℝ) : 0 * a = 0 := zero_mul a
private theorem r_add_zero (a : ℝ) : a + 0 = a := add_zero a
private theorem r_zero_add (a : ℝ) : 0 + a = a := zero_add a
private theorem r_mul_one (a : ℝ) : a * 1 = a := mul_one a
private theorem r_one_mul (a : ℝ) : 1 * a = a := one_mul a
private theorem r_sub_self (a : ℝ) : a - a = 0 := sub_self a
private theorem r_neg_zero : -(0 : ℝ) = 0 := neg_zero
private theorem r_neg_neg (a : ℝ) : - -a = a := neg_neg a
private theorem r_neg_sub (a b : ℝ) : -(a - b) = b - a := neg_sub a b
private theorem r_neg_sub_neg (a b : ℝ) : -a - -b = b - a := neg_sub_neg a b
private theorem r_sub_add_cancel (a b : ℝ) : a - b + b = a := sub_add_cancel a b
private theorem r_add_sub_cancel_l (a b : ℝ) : a + b - a = b := add_sub_cancel_left a b
private theorem r_sub_sub_cancel (a b : ℝ) : a - (a - b) = b := sub_sub_cancel a b
private theorem r_add_comm (a b : ℝ) : a + b = b + a := add_comm a b
private theorem r_add_assoc (a b c : ℝ) : a + b + c = a + (b + c) := add_assoc a b c
private theorem r_mul_comm (a b : ℝ) : a * b = b * a := mul_comm a b
private theorem r_mul_assoc (a b c : ℝ) : a * b * c = a * (b * c) := mul_assoc a b c
private theorem r_mul_add (a b c : ℝ) : a * (b + c) = a * b + a * c := mul_add a b c
private theorem r_add_mul (a b c : ℝ) : (a + b) * c = a * c + b * c := add_mul a b c
private theorem r_mul_sub (a b c : ℝ) : a * (b - c) = a * b - a * c := mul_sub a b c
private theorem r_sub_mul (a b c : ℝ) : (a - b) * c = a * c - b * c := sub_mul a b c
private theorem r_sq (a : ℝ) : a ^ 2 = a * a := sq a
private theorem r_mul_pow (a b : ℝ) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := mul_pow a b n
private theorem r_div_pow (a b : ℝ) (n : Nat) : (a / b) ^ n = a ^ n / b ^ n := div_pow a b n
private theorem r_add_sq (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := add_sq a b
private theorem r_sub_sq (a b : ℝ) : (a - b) ^ 2 = a ^ 2 - 2 * a * b + b ^ 2 := sub_sq a b
private theorem r_add_add_add_comm (a b c d : ℝ) : (a + b) + (c + d) = (a + c) + (b + d) :=
  add_add_add_comm a b c d
private theorem r_one_div (a : ℝ) : 1 / a = a⁻¹ := one_div a
private theorem rc_0 : ((0 : ℚ) : ℝ) = 0 := Rat.cast_zero
private theorem rc_1 : ((1 : ℚ) : ℝ) = 1 := Rat.cast_one
private theorem rc_neg (a : ℚ) : ((-a : ℚ) : ℝ) = -(a : ℝ) := Rat.cast_neg a
private theorem rc_add (a b : ℚ) : ((a + b : ℚ) : ℝ) = (a : ℝ) + (b : ℝ) := Rat.cast_add a b
private theorem rc_sub (a b : ℚ) : ((a - b : ℚ) : ℝ) = (a : ℝ) - (b : ℝ) := Rat.cast_sub a b
private theorem rc_mul (a b : ℚ) : ((a * b : ℚ) : ℝ) = (a : ℝ) * (b : ℝ) := Rat.cast_mul a b
private theorem rc_div (a b : ℚ) : ((a / b : ℚ) : ℝ) = (a : ℝ) / (b : ℝ) := Rat.cast_div a b
private theorem rc_zpow (a : ℚ) (n : Int) : ((a ^ n : ℚ) : ℝ) = (a : ℝ) ^ n := Rat.cast_zpow a n
private theorem rc_nat (n : Nat) : ((n : ℚ) : ℝ) = (n : ℝ) := Rat.cast_natCast n
private theorem rc_int (z : Int) : ((z : ℚ) : ℝ) = (z : ℝ) := Rat.cast_intCast z
private theorem rc_pos {a : ℚ} : (0 : ℝ) < (a : ℝ) ↔ 0 < a := Rat.cast_pos
private theorem rc_nn {a : ℚ} : (0 : ℝ) ≤ (a : ℝ) ↔ 0 ≤ a := Rat.cast_nonneg
private theorem rc_lt_zero {a : ℚ} : (a : ℝ) < 0 ↔ a < 0 := Rat.cast_lt_zero
private theorem int_le {a b : Int} (h : decide (a ≤ b) = true := by rfl) : a ≤ b :=
  of_decide_eq_true h
private theorem nat_lt {a b : Nat} (h : Nat.ble (a + 1) b = true := by rfl) : a < b :=
  Nat.le_of_ble_eq_true h
private theorem qtr {a b c : ℚ} : a ≤ b → b ≤ c → a ≤ c := le_trans
private theorem q0le1 : (0 : ℚ) ≤ 1 := zero_le_one
private theorem q0lt1 : (0 : ℚ) < 1 := zero_lt_one
private theorem q2ne0 : (2 : ℚ) ≠ 0 := two_ne_zero
private theorem qle_rfl (a : ℚ) : a ≤ a := le_refl a
private theorem qabs_nn (a : ℚ) : 0 ≤ |a| := abs_nonneg a
private theorem qabs_of_nn {a : ℚ} (h : 0 ≤ a) : |a| = a := abs_of_nonneg h
private theorem qabs_of_pos {a : ℚ} (h : 0 < a) : |a| = a := abs_of_pos h
private theorem qabs_neg (a : ℚ) : |-a| = |a| := abs_neg a
private theorem qabs_add (a b : ℚ) : |a + b| ≤ |a| + |b| := abs_add_le a b
private theorem qadd {a b c d : ℚ} : a ≤ b → c ≤ d → a + c ≤ b + d := add_le_add
private theorem qneg_np {a : ℚ} (h : 0 ≤ a) : -a ≤ 0 := neg_nonpos.mpr h
private theorem qneg_le {a b : ℚ} (h : a ≤ b) : -b ≤ -a := neg_le_neg h
private theorem q2zpow_pos (k : Int) : (0 : ℚ) < (2 : ℚ) ^ k := zpow_pos two_pos k

@[expose] public section

open Acorn Acorn.DiagonalRtu Acorn.PortableTrig Float.Model.UnpackedFloat
open Float.Model (Format UnpackedFloat)
open AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
open AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision
open AcornVerif.CurrentIntervals AcornVerif.CurrentExponential AcornVerif.CurrentLogarithm
open AcornVerif.CurrentReduction AcornVerif.CurrentSeries AcornVerif.CurrentRounding
open AcornVerif.CurrentPortable AcornVerif.PortableErrorBase
open AcornVerif.PortableExpError AcornVerif.PortableActivationError

noncomputable def realNu (nuLog : ℝ) : ℝ := Real.exp nuLog
noncomputable def realTheta (thetaLog : ℝ) : ℝ := Real.exp thetaLog
noncomputable def realR (nuLog : ℝ) : ℝ := Real.exp (-realNu nuLog)
noncomputable def realG (nuLog thetaLog : ℝ) : ℝ := realR nuLog * Real.cos (realTheta thetaLog)
noncomputable def realPhi (nuLog thetaLog : ℝ) : ℝ := realR nuLog * Real.sin (realTheta thetaLog)
noncomputable def realGamma (nuLog : ℝ) : ℝ := Real.sqrt (1 - Real.exp (-(2 * realNu nuLog)))
noncomputable def realDGammaDNuLog (nuLog : ℝ) : ℝ :=
  (realR nuLog) ^ 2 * realNu nuLog / realGamma nuLog
private theorem hasDerivAt_eq {f : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x) (he : b = a) :
    HasDerivAt f b x := he ▸ h
theorem realNu_pos (nuLog : ℝ) : 0 < realNu nuLog := Real.exp_pos nuLog
theorem realTheta_pos (thetaLog : ℝ) : 0 < realTheta thetaLog := Real.exp_pos thetaLog
theorem realR_pos (nuLog : ℝ) : 0 < realR nuLog := Real.exp_pos (-realNu nuLog)
theorem realR_lt_one (nuLog : ℝ) : realR nuLog < 1 :=
  Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (realNu_pos nuLog))
theorem realR_sq_eq (nuLog : ℝ) : (realR nuLog) ^ 2 = Real.exp (-(2 * realNu nuLog)) := by
  unfold realR; rw [sq, ← Real.exp_add, ← neg_add, two_mul]
theorem one_sub_realR_sq_pos (nuLog : ℝ) : 0 < 1 - Real.exp (-(2 * realNu nuLog)) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos two_pos (realNu_pos nuLog))))
theorem realGamma_pos (nuLog : ℝ) : 0 < realGamma nuLog :=
  Real.sqrt_pos.mpr (one_sub_realR_sq_pos nuLog)
theorem realGamma_sq (nuLog : ℝ) : (realGamma nuLog) ^ 2 = 1 - (realR nuLog) ^ 2 := by
  rw [realGamma, Real.sq_sqrt (le_of_lt (one_sub_realR_sq_pos nuLog)), realR_sq_eq]
theorem realG_sq_add_realPhi_sq (nuLog thetaLog : ℝ) :
    (realG nuLog thetaLog) ^ 2 + (realPhi nuLog thetaLog) ^ 2 = (realR nuLog) ^ 2 := by
  unfold realG realPhi
  rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
theorem hasDerivAt_realR (nuLog : ℝ) : HasDerivAt realR (-(realR nuLog * realNu nuLog)) nuLog :=
  hasDerivAt_eq (Real.hasDerivAt_exp nuLog).neg.exp (mul_neg (realR nuLog) (realNu nuLog)).symm
theorem hasDerivAt_realG_nuLog (nuLog thetaLog : ℝ) :
    HasDerivAt (fun x => realG x thetaLog) (-(realG nuLog thetaLog * realNu nuLog)) nuLog :=
  hasDerivAt_eq ((hasDerivAt_realR nuLog).mul_const _)
    (by unfold realG; rw [neg_mul, mul_right_comm])
theorem hasDerivAt_realPhi_nuLog (nuLog thetaLog : ℝ) :
    HasDerivAt (fun x => realPhi x thetaLog) (-(realPhi nuLog thetaLog * realNu nuLog)) nuLog :=
  hasDerivAt_eq ((hasDerivAt_realR nuLog).mul_const _)
    (by unfold realPhi; rw [neg_mul, mul_right_comm])
theorem hasDerivAt_realG_thetaLog (nuLog thetaLog : ℝ) :
    HasDerivAt (fun t => realG nuLog t) (-(realPhi nuLog thetaLog * realTheta thetaLog)) thetaLog :=
  hasDerivAt_eq (((Real.hasDerivAt_cos (realTheta thetaLog)).comp thetaLog
    (Real.hasDerivAt_exp thetaLog)).const_mul (realR nuLog))
    (by unfold realPhi realTheta; rw [neg_mul, mul_neg, mul_assoc])
theorem hasDerivAt_realPhi_thetaLog (nuLog thetaLog : ℝ) :
    HasDerivAt (fun t => realPhi nuLog t) (realG nuLog thetaLog * realTheta thetaLog) thetaLog :=
  hasDerivAt_eq (((Real.hasDerivAt_sin (realTheta thetaLog)).comp thetaLog
    (Real.hasDerivAt_exp thetaLog)).const_mul (realR nuLog))
    (by unfold realG realTheta; rw [mul_assoc])
theorem hasDerivAt_realGamma (nuLog : ℝ) : HasDerivAt realGamma (realDGammaDNuLog nuLog) nuLog := by
  have hIn := hasDerivAt_eq ((hasDerivAt_const nuLog (1 : ℝ)).sub
    (((Real.hasDerivAt_exp nuLog).const_mul 2).neg).exp)
    (show 2 * Real.exp (-(2 * Real.exp nuLog)) * Real.exp nuLog =
      0 - Real.exp (-(2 * Real.exp nuLog)) * -(2 * Real.exp nuLog) by
      rw [zero_sub, mul_neg, neg_neg, ← mul_assoc, mul_comm _ 2, mul_assoc])
  refine hasDerivAt_eq (hIn.sqrt (ne_of_gt (one_sub_realR_sq_pos nuLog))) ?_
  unfold realDGammaDNuLog realGamma realNu; rw [realR_sq_eq]; unfold realNu
  exact (mul_assoc (2 : ℝ) _ _).symm ▸ (mul_div_mul_left _ _ two_ne_zero).symm
theorem realDGammaDNuLog_pos_and_smooth_bound (nuLog : ℝ) :
    0 < realDGammaDNuLog nuLog ∧ realDGammaDNuLog nuLog ≤ Real.sqrt (realNu nuLog / 2) ∧
      realDGammaDNuLog nuLog ≤ 1 / 2 := by
  have hNu := realNu_pos nuLog; have hGam := realGamma_pos nuLog
  have hR := realR_pos nuLog; have hRlt := realR_lt_one nuLog
  have hPos : 0 < realDGammaDNuLog nuLog := rdiv_pos (rmul_pos (rsq_pos hR) hNu) hGam
  have hExpGe : 1 + 2 * realNu nuLog ≤ Real.exp (2 * realNu nuLog) := by
    rw [r_add_comm]; exact Real.add_one_le_exp (2 * realNu nuLog)
  have hInv : Real.exp (-(2 * realNu nuLog)) * Real.exp (2 * realNu nuLog) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hR2Le : (realR nuLog) ^ 2 * (2 * realNu nuLog) ≤ (realGamma nuLog) ^ 2 := by
    rw [realGamma_sq, realR_sq_eq]
    have hm := rmul_l hExpGe (rlt_le (Real.exp_pos (-(2 * realNu nuLog))))
    rw [r_mul_add, r_mul_one, hInv] at hm
    exact le_sub_iff_add_le'.mpr hm
  have hSq1 : (realDGammaDNuLog nuLog) ^ 2 ≤ realNu nuLog / 2 := by
    unfold realDGammaDNuLog
    rw [r_div_pow, rdiv_le_iff (rsq_pos hGam), r_mul_pow]
    have hR2le1 : (realR nuLog) ^ 2 ≤ 1 := by
      have h := rmul (rlt_le hRlt) (rlt_le hRlt) (rlt_le hR) r0le1
      rw [← r_sq, r_mul_one] at h; exact h
    have hR4le : ((realR nuLog) ^ 2) ^ 2 ≤ (realR nuLog) ^ 2 := by
      rw [r_sq]; exact mul_le_of_le_one_right (rsq_nn _) hR2le1
    have h1 := rmul_r hR4le (rsq_nn (realNu nuLog))
    have h2 := rmul_r hR2Le (rlt_le hNu)
    have h3 : (realR nuLog) ^ 2 * (realNu nuLog) ^ 2 ≤
        (realGamma nuLog) ^ 2 * realNu nuLog / 2 := by
      rw [rle_div_iff r0lt2]
      have hEq : (realR nuLog) ^ 2 * (realNu nuLog) ^ 2 * 2 =
          (realR nuLog) ^ 2 * (2 * realNu nuLog) * realNu nuLog := by
        rw [r_mul_assoc ((realR nuLog) ^ 2), r_mul_comm ((realNu nuLog) ^ 2) 2,
          r_sq (realNu nuLog), ← r_mul_assoc (2 : ℝ), ← r_mul_assoc]
      rw [hEq]; exact h2
    rw [div_mul_eq_mul_div, r_mul_comm (realNu nuLog)]
    exact rtr h1 h3
  have hSq2 : (realDGammaDNuLog nuLog) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    unfold realDGammaDNuLog
    rw [r_div_pow, rdiv_le_iff (rsq_pos hGam), r_div_pow, one_pow, div_mul_eq_mul_div, r_one_mul,
      rle_div_iff (rsq_pos r0lt2), r_mul_comm]
    have hGamSqLe1 : (realGamma nuLog) ^ 2 ≤ 1 := by
      rw [realGamma_sq]; exact rsub_self_le (rsq_nn _)
    have hSqR2 : ((realR nuLog) ^ 2 * (2 * realNu nuLog)) ^ 2 ≤ ((realGamma nuLog) ^ 2) ^ 2 :=
      rpow_le (rmul_nn (rsq_nn _) (rmul_nn r0le2 (rlt_le hNu))) hR2Le 2
    have hG4leG2 : ((realGamma nuLog) ^ 2) ^ 2 ≤ (realGamma nuLog) ^ 2 := by
      rw [r_sq]; exact mul_le_of_le_one_right (rsq_nn _) hGamSqLe1
    have hEq : (2 : ℝ) ^ 2 * ((realR nuLog) ^ 2 * realNu nuLog) ^ 2 =
        ((realR nuLog) ^ 2 * (2 * realNu nuLog)) ^ 2 := by
      rw [r_mul_pow, r_mul_pow, r_mul_pow, mul_left_comm ((2 : ℝ) ^ 2)]
    rw [hEq]; exact rtr hSqR2 hG4leG2
  refine ⟨hPos, ?_, ?_⟩
  · rw [← Real.sqrt_sq (rlt_le hPos)]; exact Real.sqrt_le_sqrt hSq1
  · rw [← Real.sqrt_sq (rlt_le hPos), ← Real.sqrt_sq (rdiv_nn r0le1 r0le2)]
    exact Real.sqrt_le_sqrt hSq2
def linearFullWxTrace (g phi gamma : ℝ) (xs : ℕ → ℝ) : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => (0, 0, 0, 0)
  | t + 1 => let p := linearFullWxTrace g phi gamma xs t
    (g * p.1 - phi * p.2.1 + gamma * xs t, phi * p.1 + g * p.2.1,
     g * p.2.2.1 - phi * p.2.2.2, phi * p.2.2.1 + g * p.2.2.2 + gamma * xs t)
def linearHalfWxTrace (g phi gamma : ℝ) (xs : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | t + 1 => let p := linearHalfWxTrace g phi gamma xs t
    (g * p.1 - phi * p.2 + gamma * xs t, phi * p.1 + g * p.2)
theorem linear_cauchy_riemann_trace_equivalence (g phi gamma : ℝ) (xs : ℕ → ℝ) (t : ℕ) :
    let full := linearFullWxTrace g phi gamma xs t; let half := linearHalfWxTrace g phi gamma xs t
    full.1 = half.1 ∧ full.2.1 = half.2 ∧ full.2.2.1 = -half.2 ∧ full.2.2.2 = half.1 := by
  induction t with
  | zero => exact ⟨rfl, rfl, neg_zero.symm, rfl⟩
  | succ t ih =>
    obtain ⟨h11, h21, h12, h22⟩ := ih
    dsimp only [linearFullWxTrace, linearHalfWxTrace]
    rw [h11, h21, h12, h22]
    exact ⟨rfl, rfl, by rw [mul_neg, neg_add, sub_eq_add_neg, add_comm],
      by rw [mul_neg, neg_add_eq_sub, add_comm]⟩
theorem linear_cauchy_riemann_grad_equivalence (g phi gamma : ℝ) (xs : ℕ → ℝ) (t : ℕ)
    (dy1 dy2 : ℝ) :
    let full := linearFullWxTrace g phi gamma xs t; let half := linearHalfWxTrace g phi gamma xs t
    dy1 * full.1 + dy2 * full.2.1 = dy1 * half.1 + dy2 * half.2 ∧
      dy1 * full.2.2.1 + dy2 * full.2.2.2 = dy2 * half.1 - dy1 * half.2 := by
  obtain ⟨h11, h21, h12, h22⟩ := linear_cauchy_riemann_trace_equivalence g phi gamma xs t
  dsimp only; rw [h11, h21, h12, h22]
  exact ⟨rfl, by rw [mul_neg, neg_add_eq_sub]⟩
def linearTrajScalar (g phi gamma : ℝ) (u1 u2 : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | t + 1 => let p := linearTrajScalar g phi gamma u1 u2 t
    (g * p.1 - phi * p.2 + gamma * u1 t, phi * p.1 + g * p.2 + gamma * u2 t)
theorem linear_wx_rtrl_exact_hasDerivAt (g phi gamma : ℝ) (xs : ℕ → ℝ) (w1 w2 : ℝ) (t : ℕ) :
    let half := linearHalfWxTrace g phi gamma xs t
    HasDerivAt (fun w => (linearTrajScalar g phi gamma (fun s => w * xs s)
      (fun s => w2 * xs s) t).1) half.1 w1 ∧
    HasDerivAt (fun w => (linearTrajScalar g phi gamma (fun s => w * xs s)
      (fun s => w2 * xs s) t).2) half.2 w1 ∧
    HasDerivAt (fun w => (linearTrajScalar g phi gamma (fun s => w1 * xs s)
      (fun s => w * xs s) t).1) (-half.2) w2 ∧
    HasDerivAt (fun w => (linearTrajScalar g phi gamma (fun s => w1 * xs s)
      (fun s => w * xs s) t).2) half.1 w2 := by
  induction t with
  | zero =>
    dsimp only [linearTrajScalar, linearHalfWxTrace]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _,
      (neg_zero (G := ℝ)).symm ▸ hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  | succ t ih =>
    obtain ⟨ih11, ih21, ih12, ih22⟩ := ih; dsimp only [linearTrajScalar, linearHalfWxTrace]
    exact ⟨hasDerivAt_eq (((ih11.const_mul g).sub (ih21.const_mul phi)).add
        (((hasDerivAt_id w1).mul_const (xs t)).const_mul gamma)) (by rw [one_mul]),
      hasDerivAt_eq (((ih11.const_mul phi).add (ih21.const_mul g)).add
        (hasDerivAt_const w1 _)) (add_zero _).symm,
      hasDerivAt_eq (((ih12.const_mul g).sub (ih22.const_mul phi)).add
        (hasDerivAt_const w2 _)) (by rw [add_zero, mul_neg, neg_add, sub_eq_add_neg, add_comm]),
      hasDerivAt_eq (((ih12.const_mul phi).add (ih22.const_mul g)).add
        (((hasDerivAt_id w2).mul_const (xs t)).const_mul gamma))
        (by rw [one_mul, mul_neg, neg_add_eq_sub])⟩
noncomputable def nonLinearTraj (f : ℝ → ℝ) (thetaLog : ℝ) (u1 u2 : ℕ → ℝ) (nuLog : ℝ) :
    ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | t + 1 => let p := nonLinearTraj f thetaLog u1 u2 nuLog t
    let g := realG nuLog thetaLog; let phi := realPhi nuLog thetaLog; let gam := realGamma nuLog
    (f (g * p.1 - phi * p.2 + gam * u1 t), f (phi * p.1 + g * p.2 + gam * u2 t))
noncomputable def nonLinearEq33PrintedStep (f' : ℝ → ℝ) (thetaLog nuLog s1 s2 e1 e2 u1 u2 : ℝ) :
    ℝ × ℝ :=
  let g := realG nuLog thetaLog; let phi := realPhi nuLog thetaLog; let gam := realGamma nuLog
  let dg := -(g * realNu nuLog); let dphi := -(phi * realNu nuLog)
  (f' (g * s1 - phi * s2 + gam * u1) * (dg * s1 - dphi * s2 + g * e1 - phi * e2),
   f' (phi * s1 + g * s2 + gam * u2) * (dphi * s1 + dg * s2 + phi * e1 + g * e2))
noncomputable def nonLinearEq33CorrectedStep (f' : ℝ → ℝ) (thetaLog nuLog s1 s2 e1 e2 u1 u2 : ℝ) :
    ℝ × ℝ :=
  let g := realG nuLog thetaLog; let phi := realPhi nuLog thetaLog; let gam := realGamma nuLog
  let dg := -(g * realNu nuLog); let dphi := -(phi * realNu nuLog)
  let dgam := realDGammaDNuLog nuLog
  (f' (g * s1 - phi * s2 + gam * u1) * (dg * s1 - dphi * s2 + g * e1 - phi * e2 + dgam * u1),
   f' (phi * s1 + g * s2 + gam * u2) * (dphi * s1 + dg * s2 + phi * e1 + g * e2 + dgam * u2))
noncomputable def nonLinearNuTraceCorrected (f f' : ℝ → ℝ) (thetaLog : ℝ) (u1 u2 : ℕ → ℝ)
    (nuLog : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | t + 1 => let h := nonLinearTraj f thetaLog u1 u2 nuLog t
    let e := nonLinearNuTraceCorrected f f' thetaLog u1 u2 nuLog t
    nonLinearEq33CorrectedStep f' thetaLog nuLog h.1 h.2 e.1 e.2 (u1 t) (u2 t)
theorem nonLinear_eq33_corrected_hasDerivAt (f f' : ℝ → ℝ)
    (hf : ∀ z, HasDerivAt f (f' z) z) (thetaLog nuLog : ℝ) (u1 u2 : ℕ → ℝ) (t : ℕ) :
    let e := nonLinearNuTraceCorrected f f' thetaLog u1 u2 nuLog t
    HasDerivAt (fun x => (nonLinearTraj f thetaLog u1 u2 x t).1) e.1 nuLog ∧
      HasDerivAt (fun x => (nonLinearTraj f thetaLog u1 u2 x t).2) e.2 nuLog := by
  induction t with
  | zero =>
    dsimp only [nonLinearTraj, nonLinearNuTraceCorrected]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  | succ t ih =>
    obtain ⟨ih1, ih2⟩ := ih
    dsimp only [nonLinearTraj, nonLinearNuTraceCorrected, nonLinearEq33CorrectedStep]
    have hg := hasDerivAt_realG_nuLog nuLog thetaLog
    have hphi := hasDerivAt_realPhi_nuLog nuLog thetaLog; have hgam := hasDerivAt_realGamma nuLog
    have hP1 := ((hg.mul ih1).sub (hphi.mul ih2)).add (hgam.mul_const (u1 t))
    have hP2 := ((hphi.mul ih1).add (hg.mul ih2)).add (hgam.mul_const (u2 t))
    exact ⟨hasDerivAt_eq ((hf _).comp nuLog hP1) (congrArg _ (congrArg (· + _)
        (by rw [sub_add_eq_sub_sub, ← add_sub_right_comm]))),
      hasDerivAt_eq ((hf _).comp nuLog hP2) (congrArg _ (congrArg (· + _)
        (by rw [← add_assoc, add_right_comm _ _ (-(realG nuLog thetaLog * realNu nuLog) * _),
          add_assoc])))⟩
theorem nonLinear_eq33_printed_erratum_gap (f' : ℝ → ℝ)
    (thetaLog nuLog s1 s2 e1 e2 u1 u2 : ℝ) :
    let c := nonLinearEq33CorrectedStep f' thetaLog nuLog s1 s2 e1 e2 u1 u2
    let p := nonLinearEq33PrintedStep f' thetaLog nuLog s1 s2 e1 e2 u1 u2
    let z1 := realG nuLog thetaLog * s1 - realPhi nuLog thetaLog * s2 + realGamma nuLog * u1
    let z2 := realPhi nuLog thetaLog * s1 + realG nuLog thetaLog * s2 + realGamma nuLog * u2
    c.1 - p.1 = f' z1 * (realDGammaDNuLog nuLog * u1) ∧
      c.2 - p.2 = f' z2 * (realDGammaDNuLog nuLog * u2) ∧
      (f' z1 ≠ 0 → u1 ≠ 0 → c.1 ≠ p.1) ∧ (f' z2 ≠ 0 → u2 ≠ 0 → c.2 ≠ p.2) :=
  let hdNe := ne_of_gt (realDGammaDNuLog_pos_and_smooth_bound nuLog).1
  let hSub {a b d : ℝ} : a * (b + d) - a * b = a * d :=
    (congrArg (· - a * b) (mul_add a b d)).trans (add_sub_cancel_left (a * b) (a * d))
  ⟨hSub, hSub,
    fun hf' hu1 heq => mul_ne_zero hf' (mul_ne_zero hdNe hu1)
      (hSub.symm.trans ((congrArg (· - _) heq).trans (sub_self _))),
    fun hf' hu2 heq => mul_ne_zero hf' (mul_ne_zero hdNe hu2)
      (hSub.symm.trans ((congrArg (· - _) heq).trans (sub_self _)))⟩
theorem linear_nu_rtrl_exact_hasDerivAt (thetaLog nuLog : ℝ) (u1 u2 : ℕ → ℝ) (t : ℕ) :
    let e := nonLinearNuTraceCorrected id (fun _ => 1) thetaLog u1 u2 nuLog t
    HasDerivAt (fun x => (nonLinearTraj id thetaLog u1 u2 x t).1) e.1 nuLog ∧
      HasDerivAt (fun x => (nonLinearTraj id thetaLog u1 u2 x t).2) e.2 nuLog :=
  nonLinear_eq33_corrected_hasDerivAt id (fun _ => 1) hasDerivAt_id thetaLog nuLog u1 u2 t
theorem rotation_l2_identity (g phi h1 h2 r : ℝ) (hnorm : g ^ 2 + phi ^ 2 = r ^ 2) :
    (g * h1 - phi * h2) ^ 2 + (phi * h1 + g * h2) ^ 2 = r ^ 2 * (h1 ^ 2 + h2 ^ 2) := by
  rw [← hnorm]; ring
theorem realRelu_one_lipschitz_zero (z : ℝ) : |max 0 z| ≤ |z| := by
  rcases le_total 0 z with h | h
  · rw [max_eq_right h, abs_of_nonneg h]
  · rw [max_eq_left h, abs_zero]; exact abs_nonneg z
theorem hasDerivAt_realTanh (z : ℝ) : HasDerivAt realTanh (1 - (realTanh z) ^ 2) z := by
  unfold realTanh
  have hE := Real.hasDerivAt_exp z
  have hNE := (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_id z).neg
  have hNum := hasDerivAt_eq (hE.sub hNE) (by rw [mul_neg, mul_one, sub_neg_eq_add])
  have hDen := hasDerivAt_eq (hE.add hNE) (by rw [mul_neg, mul_one, ← sub_eq_add_neg])
  have hPos := add_pos (Real.exp_pos z) (Real.exp_pos (-z))
  refine hasDerivAt_eq (hNum.div hDen (ne_of_gt hPos)) ?_
  dsimp only [Pi.sub_apply, Function.comp_apply]
  rw [div_pow, one_sub_div (ne_of_gt (sq_pos_of_pos hPos)), sq, sq]
theorem realTanh_one_lipschitz_zero (z : ℝ) : |realTanh z| ≤ |z| := by
  have hNonneg : ∀ x : ℝ, 0 ≤ x → realTanh x ≤ x := fun x hx => by
    have hmono : Monotone (fun t => t - realTanh t) := monotone_of_deriv_nonneg
      (fun t => ((hasDerivAt_id t).sub (hasDerivAt_realTanh t)).differentiableAt)
      (fun t => by
        have hd : HasDerivAt (fun s => s - realTanh s) _ t :=
          (hasDerivAt_id t).sub (hasDerivAt_realTanh t)
        rw [hd.deriv, sub_sub_cancel]; exact sq_nonneg _)
    have h0 := hmono hx
    have ht0 : realTanh 0 = 0 := by unfold realTanh; simp only [neg_zero, sub_self, zero_div]
    dsimp only at h0
    rw [ht0, sub_zero] at h0
    exact sub_nonneg.mp h0
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg (realTanh_nonneg_of_nonneg hz), abs_of_nonneg hz]; exact hNonneg z hz
  · have hpos : 0 ≤ -z := neg_nonneg.mpr hz
    have h2 : realTanh z ≤ 0 := by
      rw [← neg_neg (realTanh z), ← realTanh_odd z]
      exact neg_nonpos.mpr (realTanh_nonneg_of_nonneg hpos)
    rw [abs_of_nonpos h2, abs_of_nonpos hz, ← realTanh_odd z]; exact hNonneg (-z) hpos
private theorem l2_tri_2d (a1 a2 b1 b2 : ℝ) :
    Real.sqrt ((a1 + b1) ^ 2 + (a2 + b2) ^ 2) ≤
      Real.sqrt (a1 ^ 2 + a2 ^ 2) + Real.sqrt (b1 ^ 2 + b2 ^ 2) := by
  have hA0 : 0 ≤ a1 ^ 2 + a2 ^ 2 := radd_nn (rsq_nn _) (rsq_nn _)
  have hB0 : 0 ≤ b1 ^ 2 + b2 ^ 2 := radd_nn (rsq_nn _) (rsq_nn _)
  have hAB : a1 * b1 + a2 * b2 ≤ Real.sqrt (a1 ^ 2 + a2 ^ 2) * Real.sqrt (b1 ^ 2 + b2 ^ 2) := by
    rw [← Real.sqrt_mul hA0]
    refine rtr (le_abs_self _) ?_
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt (sub_nonneg.mp ?_)
    have hId : (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) - (a1 * b1 + a2 * b2) ^ 2 =
        (a1 * b2 - a2 * b1) ^ 2 := by ring
    rw [hId]; exact rsq_nn _
  rw [← Real.sqrt_sq (radd_nn (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  rw [r_add_sq (Real.sqrt _), Real.sq_sqrt hA0, Real.sq_sqrt hB0, r_add_sq a1 b1, r_add_sq a2 b2,
    r_mul_assoc 2, r_mul_assoc 2, r_mul_assoc 2]
  have hS : a1 ^ 2 + 2 * (a1 * b1) + b1 ^ 2 + (a2 ^ 2 + 2 * (a2 * b2) + b2 ^ 2) =
      a1 ^ 2 + a2 ^ 2 + 2 * (a1 * b1 + a2 * b2) + (b1 ^ 2 + b2 ^ 2) := by
    rw [r_add_add_add_comm, r_add_add_add_comm (a1 ^ 2), ← r_mul_add]
  rw [hS]
  exact radd (radd (rle_rfl _) (rmul_l hAB r0le2)) (rle_rfl _)
theorem nonlinear_step_l2_contraction (f : ℝ → ℝ) (hfLip : ∀ z, |f z| ≤ |z|)
    (nuLog thetaLog h1 h2 u1 u2 : ℝ) :
    let g := realG nuLog thetaLog; let phi := realPhi nuLog thetaLog; let gam := realGamma nuLog
    Real.sqrt ((f (g * h1 - phi * h2 + gam * u1)) ^ 2 +
      (f (phi * h1 + g * h2 + gam * u2)) ^ 2) ≤
      realR nuLog * Real.sqrt (h1 ^ 2 + h2 ^ 2) + gam * Real.sqrt (u1 ^ 2 + u2 ^ 2) := by
  dsimp only
  let g := realG nuLog thetaLog; let phi := realPhi nuLog thetaLog; let gam := realGamma nuLog
  let a1 := g * h1 - phi * h2; let a2 := phi * h1 + g * h2
  have hStep1 := Real.sqrt_le_sqrt (radd (sq_le_sq.mpr (hfLip (a1 + gam * u1)))
    (sq_le_sq.mpr (hfLip (a2 + gam * u2))))
  have hSqrtA : Real.sqrt (a1 ^ 2 + a2 ^ 2) = realR nuLog * Real.sqrt (h1 ^ 2 + h2 ^ 2) := by
    rw [rotation_l2_identity g phi h1 h2 (realR nuLog) (realG_sq_add_realPhi_sq nuLog thetaLog),
      Real.sqrt_mul (rsq_nn _), Real.sqrt_sq (rlt_le (realR_pos nuLog))]
  have hSqrtB : Real.sqrt ((gam * u1) ^ 2 + (gam * u2) ^ 2) =
      gam * Real.sqrt (u1 ^ 2 + u2 ^ 2) := by
    rw [r_mul_pow, r_mul_pow, ← r_mul_add, Real.sqrt_mul (rsq_nn _),
      Real.sqrt_sq (rlt_le (realGamma_pos nuLog))]
  have hTri := l2_tri_2d a1 a2 (gam * u1) (gam * u2)
  rw [hSqrtA, hSqrtB] at hTri
  exact rtr hStep1 hTri
theorem rtu_trajectory_l2_bounded (f : ℝ → ℝ) (hfLip : ∀ z, |f z| ≤ |z|)
    (nuLog thetaLog M : ℝ) (hM : 0 ≤ M) (u1 u2 : ℕ → ℝ)
    (hu : ∀ t, Real.sqrt ((u1 t) ^ 2 + (u2 t) ^ 2) ≤ M) (t : ℕ) :
    let h := nonLinearTraj f thetaLog u1 u2 nuLog t
    Real.sqrt (h.1 ^ 2 + h.2 ^ 2) ≤ realGamma nuLog * M / (1 - realR nuLog) := by
  have hRpos := realR_pos nuLog; have h1mR : 0 < 1 - realR nuLog := sub_pos.mpr (realR_lt_one nuLog)
  have hGam := realGamma_pos nuLog
  induction t with
  | zero =>
    dsimp only [nonLinearTraj]
    rw [zero_pow (Nat.succ_ne_zero 1), r_add_zero, Real.sqrt_zero]
    exact rdiv_nn (rmul_nn (rlt_le hGam) hM) (rlt_le h1mR)
  | succ t ih =>
    dsimp only [nonLinearTraj]
    let p := nonLinearTraj f thetaLog u1 u2 nuLog t
    have hsum : realR nuLog * (realGamma nuLog * M / (1 - realR nuLog)) + realGamma nuLog * M =
        realGamma nuLog * M / (1 - realR nuLog) := by
      rw [mul_div_assoc', div_add' _ _ _ (r_ne_gt h1mR), r_mul_comm (realR nuLog), ← r_mul_add,
        add_sub_cancel, r_mul_one]
    exact rtr (nonlinear_step_l2_contraction f hfLip nuLog thetaLog p.1 p.2 (u1 t) (u2 t))
      (rtr (radd (rmul_l ih (rlt_le hRpos)) (rmul_l (hu t) (rlt_le hGam))) (le_of_eq hsum))
private theorem real_exp_neg_le (a : ℝ) (ha : 0 ≤ a) : Real.exp (-a) ≤ 1 / (1 + a) := by
  rw [Real.exp_neg, r_one_div]
  refine (inv_le_inv₀ (Real.exp_pos a) (add_pos_of_pos_of_nonneg r0lt1 ha)).mpr ?_
  rw [r_add_comm]; exact Real.add_one_le_exp a
private theorem rat_le_real {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Rat.cast_le.mpr h
private theorem real_le_rat {a b : ℚ} (h : (a : ℝ) ≤ (b : ℝ)) : a ≤ b := Rat.cast_le.mp h
private theorem rat_abs_le {a b : ℚ} (h : |a| ≤ b) : |(a : ℝ)| ≤ (b : ℝ) := by
  rw [← Rat.cast_abs]; exact Rat.cast_le.mpr h
private theorem real_abs_le_rat {a b : ℚ} (h : |(a : ℝ)| ≤ (b : ℝ)) : |a| ≤ b := by
  rw [← Rat.cast_abs] at h; exact Rat.cast_le.mp h
private theorem rdiv_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : ℝ) / (b : ℝ) ≤ (c : ℝ) / (d : ℝ) :=
  (div_le_div_iff₀ (Nat.cast_pos (α := ℝ).mpr hb) (Nat.cast_pos (α := ℝ).mpr hd)).mpr
    (by
      have h' : ((a * d : Nat) : ℝ) ≤ ((c * b : Nat) : ℝ) := Nat.cast_le.mpr h
      rwa [Nat.cast_mul, Nat.cast_mul] at h')
private theorem two_zpow_neg_eq (n : Nat) :
    (2 : ℝ) ^ (-(n : Int)) = (1 : ℝ) / ((2 ^ n : Nat) : ℝ) := by
  rw [zpow_neg, zpow_natCast, r_one_div, Nat.cast_pow, Nat.cast_ofNat]
private theorem real_mul_two_zpow_neg (m k : Nat) :
    (m : ℝ) * (2 : ℝ) ^ (-(k : Int)) = (m : ℝ) / ((2 ^ k : Nat) : ℝ) := by
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
private theorem abs_le_of_sub_le {x y M e : ℝ} (h1 : |x - y| ≤ e) (h2 : |y| ≤ M) :
    |x| ≤ M + e := by
  have h := rabs_add y (x - y); rw [add_sub_cancel] at h; exact rtr h (radd h2 h1)
private theorem abs_add_sub_add_le {a b va vb ea eb : ℝ}
    (ha : |a - va| ≤ ea) (hb : |b - vb| ≤ eb) :
    |(a + b) - (va + vb)| ≤ ea + eb := by
  rw [add_sub_add_comm]; exact rtr (rabs_add (a - va) (b - vb)) (radd ha hb)
private theorem abs_sub_sub_sub_le {a b va vb ea eb : ℝ}
    (ha : |a - va| ≤ ea) (hb : |b - vb| ≤ eb) :
    |(a - b) - (va - vb)| ≤ ea + eb := by
  rw [sub_sub_sub_comm]; exact rtr (rabs_sub (a - va) (b - vb)) (radd ha hb)
private theorem abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [rabs_mul]; exact rmul ha hb (rabs_nn b) (rtr (rabs_nn a) ha)
private theorem le_add_of_abs_sub_le {x y e : ℝ} (h : |x - y| ≤ e) : x ≤ y + e :=
  sub_le_iff_le_add'.mp (rabs_le_iff.mp h).2
private theorem sub_le_of_abs_sub_le {x y e : ℝ} (h : |x - y| ≤ e) : y - e ≤ x :=
  sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (rabs_le_iff.mp h).1)
private theorem q_abs_tri {x y z a b : ℚ} (h1 : |x - y| ≤ a) (h2 : |y - z| ≤ b) :
    |x - z| ≤ a + b := qtr (abs_sub_le x y z) (qadd h1 h2)
private theorem q_abs_le_of_sub_le {x y M e : ℚ} (h1 : |x - y| ≤ e) (h2 : |y| ≤ M) :
    |x| ≤ M + e := by
  have h := qabs_add y (x - y); rw [add_sub_cancel] at h; exact qtr h (qadd h2 h1)
private theorem q_abs_mul_le {a b A B : ℚ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (qabs_nn b) (qtr (qabs_nn a) ha)
private theorem signOfBitVec0 : Sign.ofBitVec 0#1 = .positive := rfl
private theorem signOfBitVec1 : Sign.ofBitVec 1#1 = .negative := rfl
private theorem negate64_magnitude (x : Binary64) : x.negate.magnitude = x.magnitude := by
  unfold Binary64.negate Binary64.magnitude; simp only [UInt64.toNat_and, UInt64.toNat_xor]
  change ((x.bits.toNat ^^^ 2 ^ 63) &&& (2 ^ 63 - 1)) = (x.bits.toNat &&& (2 ^ 63 - 1))
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.xor_mod_two_pow,
    Nat.mod_self, Nat.xor_zero]
private theorem negate64_finite (x : Binary64) (hx : x.Finite) : x.negate.Finite := by
  change x.negate.magnitude < 0x7ff0000000000000; rw [negate64_magnitude]; exact hx
private theorem numerical64_negate (x : Binary64) (hx : x.Finite) :
    numerical64 x.negate = -numerical64 x := by
  have hsb : unpackSign (spec := Format.binary64) x.negate.bits.toBitVec =
      unpackSign (spec := Format.binary64) x.bits.toBitVec ^^^ 1#1 := by
    have hlt := x.bits.toNat_lt; apply BitVec.eq_of_toNat_eq
    change ((x.bits.toNat ^^^ 2 ^ 63) >>> 63) % 2 = ((x.bits.toNat >>> 63) % 2) ^^^ 1
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.xor_div_two_pow,
      Nat.div_self (Nat.two_pow_pos 63)]
    have hq : x.bits.toNat / 2 ^ 63 < 2 := Nat.div_lt_of_lt_mul hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h0 | h1
    · rw [Nat.lt_one_iff.mp h0]; rfl
    · rw [h1]; rfl
  rw [numerical64_units x.negate (negate64_finite x hx), numerical64_units x hx,
    show Conversion.magnitudeUnits64 x.negate = Conversion.magnitudeUnits64 x by
      unfold Conversion.magnitudeUnits64; rw [negate64_magnitude], hsb]
  cases unpackSign (spec := Format.binary64) x.bits.toBitVec using BitVec.casesOn with
  | ofFin s =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp s.isLt with h0 | h1
    · rw [show BitVec.ofFin s = 0#1 from BitVec.eq_of_toNat_eq (Nat.lt_one_iff.mp h0),
        show (0#1 ^^^ 1#1 : BitVec 1) = 1#1 from rfl, signOfBitVec0, signOfBitVec1]
      dsimp only [signCoefficient]; rw [one_mul, neg_one_mul, neg_mul]
    · rw [show BitVec.ofFin s = 1#1 from BitVec.eq_of_toNat_eq h1,
        show (1#1 ^^^ 1#1 : BitVec 1) = 0#1 from rfl, signOfBitVec0, signOfBitVec1]
      dsimp only [signCoefficient]; rw [one_mul, neg_one_mul, neg_mul, neg_neg]
private theorem abs64_magnitude (x : Binary64) : (abs64 x).magnitude = x.magnitude := by
  unfold abs64 Binary64.magnitude; rw [UInt64.and_assoc]; rfl
private theorem abs64_finite (x : Binary64) (hx : x.Finite) : (abs64 x).Finite := by
  change (abs64 x).magnitude < 0x7ff0000000000000; rw [abs64_magnitude]; exact hx
private theorem numerical64_abs64 (x : Binary64) (hx : x.Finite) :
    numerical64 (abs64 x) = |numerical64 x| := by
  have hs0 : unpackSign (spec := Format.binary64) (abs64 x).bits.toBitVec = 0#1 := by
    apply BitVec.eq_of_toNat_eq; change ((x.bits &&& 0x7fffffffffffffff).toNat >>> 63) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by
      change x.bits.toNat &&& (2 ^ 63 - 1) < 2 ^ 63
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos 63))]
  rw [numerical64_units _ (abs64_finite x hx), numerical64_units x hx,
    show Conversion.magnitudeUnits64 (abs64 x) = Conversion.magnitudeUnits64 x by
      unfold Conversion.magnitudeUnits64; rw [abs64_magnitude], hs0, signOfBitVec0]
  have hnn : (0 : ℚ) ≤ (Conversion.magnitudeUnits64 x : ℚ) * (2 : ℚ) ^ (-1074 : Int) :=
    mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg zero_le_two _)
  cases Sign.ofBitVec (unpackSign (spec := Format.binary64) x.bits.toBitVec)
  · dsimp only [signCoefficient]; rw [one_mul, neg_one_mul, neg_mul, qabs_neg, qabs_of_nn hnn]
  · dsimp only [signCoefficient]; rw [one_mul, qabs_of_nn hnn]
private theorem binary64_finite_not_nan (x : Binary64) (hx : x.Finite) : x.isNaN = false :=
  decide_eq_false (Nat.not_lt.mpr (Nat.le_of_lt hx))
private theorem isZero64_eq_zero (x : Binary64) (hx : x.Finite) (hz : isZero64 x = true) :
    numerical64 x = 0 := by
  have hm0 : x.magnitude = 0 := congrArg UInt64.toNat (beq_iff_eq.mp hz)
  have hq := numerical64_units x hx
  have hmu : Conversion.magnitudeUnits64 x = 0 := by
    unfold Conversion.magnitudeUnits64; rw [hm0]; rfl
  rw [hmu, Nat.cast_zero, mul_zero, zero_mul] at hq; exact hq
private theorem pos_not_zero64 (x : Binary64) (hx : x.Finite) (hpos : 0 < numerical64 x) :
    isZero64 x = false :=
  Bool.eq_false_iff.mpr fun hz => ne_of_gt hpos (isZero64_eq_zero x hx hz)
private theorem abs_tri {x y z a b : ℝ} (h1 : |x - y| ≤ a) (h2 : |y - z| ≤ b) :
    |x - z| ≤ a + b := rtr (abs_sub_le x y z) (radd h1 h2)
private theorem sqrt_le_two {m : ℝ} (h : m ≤ 4) : Real.sqrt m ≤ 2 := by
  rw [← Real.sqrt_sq r0le2]
  exact Real.sqrt_le_sqrt (rtr h (by norm_num))
private theorem b64_fin_of_ble (x : Binary64)
    (h : Nat.ble (x.magnitude + 1) 0x7ff0000000000000 = true := by rfl) : x.Finite :=
  Nat.le_of_ble_eq_true h
private theorem b64_less_true {x y : Binary64} {q : ℚ} (hx : x.Finite) (hy : y.Finite)
    (hq : numerical64 y = q) (h : numerical64 x < q) : x.less y = true := by
  rw [numerical64_less x y hx hy, hq]; exact decide_eq_true h
private theorem b64_less_false {x y : Binary64} {q : ℚ} (hx : x.Finite) (hy : y.Finite)
    (hq : numerical64 y = q) (h : ¬ numerical64 x < q) : x.less y = false := by
  rw [numerical64_less x y hx hy, hq]; exact decide_eq_false h
private theorem c_eps64_cast : ((1 / 137438953472 : ℚ) : ℝ) = 1 / 137438953472 ∧
    ((65536 : ℚ) : ℝ) = 65536 ∧ ((1 / 34359738368 : ℚ) : ℝ) = 1 / 34359738368 := by norm_num
private theorem b64_add_err (a b : Binary64) (ha : a.Finite) (hb : b.Finite) (va vb ea eb : ℝ)
    (hea : |((numerical64 a : ℝ)) - va| ≤ ea) (heb : |((numerical64 b : ℝ)) - vb| ≤ eb)
    (hdom : |((numerical64 a : ℝ)) + ((numerical64 b : ℝ))| ≤ 65536) :
    (a.add b).Finite ∧
      |((numerical64 (a.add b) : ℝ)) - (va + vb)| ≤ ea + eb + 1 / 137438953472 := by
  have hp := binary64_add_finite_error a b ha hb
    (real_abs_le_rat (by rw [rc_add, c_eps64_cast.2.1]; exact hdom))
  have hr : |((numerical64 (a.add b) : ℝ)) - (((numerical64 a : ℝ)) + ((numerical64 b : ℝ)))| ≤
      1 / 137438953472 := by
    have h := rat_abs_le hp.2; rw [rc_sub, rc_add, c_eps64_cast.1] at h; exact h
  exact ⟨hp.1, by rw [r_add_comm (ea + eb)]; exact abs_tri hr (abs_add_sub_add_le hea heb)⟩
private theorem b64_sub_err (a b : Binary64) (ha : a.Finite) (hb : b.Finite) (va vb ea eb : ℝ)
    (hea : |((numerical64 a : ℝ)) - va| ≤ ea) (heb : |((numerical64 b : ℝ)) - vb| ≤ eb)
    (hdom : |((numerical64 a : ℝ)) - ((numerical64 b : ℝ))| ≤ 65536) :
    (a.sub b).Finite ∧
      |((numerical64 (a.sub b) : ℝ)) - (va - vb)| ≤ ea + eb + 1 / 137438953472 := by
  have hp := binary64_sub_finite_error a b ha hb
    (real_abs_le_rat (by rw [rc_sub, c_eps64_cast.2.1]; exact hdom))
  have hr : |((numerical64 (a.sub b) : ℝ)) - (((numerical64 a : ℝ)) - ((numerical64 b : ℝ)))| ≤
      1 / 137438953472 := by
    have h := rat_abs_le hp.2; rw [rc_sub, rc_sub, c_eps64_cast.1] at h; exact h
  exact ⟨hp.1, by rw [r_add_comm (ea + eb)]; exact abs_tri hr (abs_sub_sub_sub_le hea heb)⟩
private theorem b64_mul_err (a b : Binary64) (ha : a.Finite) (hb : b.Finite) (va vb ea eb : ℝ)
    (hea : |((numerical64 a : ℝ)) - va| ≤ ea) (heb : |((numerical64 b : ℝ)) - vb| ≤ eb)
    (hdom : |((numerical64 a : ℝ)) * ((numerical64 b : ℝ))| ≤ 65536) :
    (a.mul b).Finite ∧ |((numerical64 (a.mul b) : ℝ)) - va * vb| ≤
      |va| * eb + |vb| * ea + ea * eb + 1 / 137438953472 := by
  have hp := binary64_mul_finite_error a b ha hb
    (real_abs_le_rat (by rw [rc_mul, c_eps64_cast.2.1]; exact hdom))
  have hr : |((numerical64 (a.mul b) : ℝ)) - ((numerical64 a : ℝ)) * ((numerical64 b : ℝ))| ≤
      1 / 137438953472 := by
    have h := rat_abs_le hp.2; rw [rc_sub, rc_mul, c_eps64_cast.1] at h; exact h
  have h1 : |((numerical64 a : ℝ)) * ((numerical64 b : ℝ)) - va * vb| ≤
      |va| * eb + |vb| * ea + ea * eb := by
    let da := ((numerical64 a : ℝ)) - va; let db := ((numerical64 b : ℝ)) - vb
    have hId : ((numerical64 a : ℝ)) * ((numerical64 b : ℝ)) - va * vb =
        va * db + vb * da + da * db := by
      have ha' : ((numerical64 a : ℝ)) = va + da := (add_sub_cancel va _).symm
      have hb' : ((numerical64 b : ℝ)) = vb + db := (add_sub_cancel vb _).symm
      rw [ha', hb', r_add_mul, r_mul_add, r_mul_add, r_add_assoc, r_add_sub_cancel_l,
        r_mul_comm da vb, ← r_add_assoc]
    have t1 := rabs_add (va * db + vb * da) (da * db); have t2 := rabs_add (va * db) (vb * da)
    rw [rabs_mul] at t1; rw [rabs_mul, rabs_mul] at t2
    rw [hId]
    exact rtr t1 (radd (rtr t2 (radd (rmul_l heb (rabs_nn va)) (rmul_l hea (rabs_nn vb))))
      (rmul hea heb (rabs_nn db) (rtr (rabs_nn da) hea)))
  exact ⟨hp.1, by rw [r_add_comm]; exact abs_tri hr h1⟩
private theorem b64_mul_self (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (hdom : |((numerical64 a : ℝ)) * ((numerical64 b : ℝ))| ≤ 65536) :
    (a.mul b).Finite ∧
      |((numerical64 (a.mul b) : ℝ)) - ((numerical64 a : ℝ)) * ((numerical64 b : ℝ))| ≤
      1 / 137438953472 := by
  have hp := binary64_mul_finite_error a b ha hb
    (real_abs_le_rat (by rw [rc_mul, c_eps64_cast.2.1]; exact hdom))
  have h := rat_abs_le hp.2; rw [rc_sub, rc_mul, c_eps64_cast.1] at h
  exact ⟨hp.1, h⟩
private theorem c_cw :
    ((65530 : ℝ) + 1 / 137438953472 ≤ 65536) ∧
    ((0 : ℝ) + 1 / 137438953472 + 1 / 137438953472 ≤ 2 / 137438953472) ∧
    ((1 : ℝ) ≤ 65536) ∧
    ((65530 : ℝ) + 1 + (2 / 137438953472 + 1 / 137438953472) ≤ 65536) ∧
    ((2 / 137438953472 : ℝ) + 1 / 137438953472 + 1 / 137438953472 ≤ 4 / 137438953472) := by
  norm_num
private theorem cody_waite_sub_err (x cHi cLo : Binary64) (k : Int)
    (hxF : x.Finite) (hHiF : cHi.Finite) (hLoF : cLo.Finite) (hkAbs : k.natAbs < 2 ^ 53)
    (hB1 : |(k : ℝ) * ((numerical64 cHi : ℝ))| ≤
      65536) (hB2 : |((numerical64 x : ℝ)) - (k : ℝ) * ((numerical64 cHi : ℝ))| ≤ 65530)
    (hB3 : |(k : ℝ) * ((numerical64 cLo : ℝ))| ≤ 1) :
    let sc := Conversion.ofInt k
    ((x.sub (sc.mul cHi)).sub (sc.mul cLo)).Finite ∧
      |((numerical64 ((x.sub (sc.mul cHi)).sub (sc.mul cLo)) : ℝ)) -
        (((numerical64 x : ℝ)) - (k : ℝ) * (((numerical64 cHi : ℝ)) + ((numerical64 cLo : ℝ))))| ≤
          4 / 137438953472 := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := c_cw
  let sc := Conversion.ofInt k; have hscF := ofInt_finite k hkAbs
  have hscV : ((numerical64 sc : ℝ)) = (k : ℝ) :=
    (congrArg Rat.cast (numerical64_ofInt k hkAbs)).trans (rc_int k)
  have hHiM := b64_mul_self sc cHi hscF hHiF (by rw [hscV]; exact hB1); rw [hscV] at hHiM
  have hMidDom : |((numerical64 x : ℝ)) - ((numerical64 (sc.mul cHi) : ℝ))| ≤ 65536 := by
    have h1 := abs_sub_sub_sub_le (rsub_self_abs (numerical64 x : ℝ)) hHiM.2
    rw [r_zero_add] at h1; exact rtr (abs_le_of_sub_le h1 hB2) hc1
  have hMid := b64_sub_err x (sc.mul cHi) hxF hHiM.1 ((numerical64 x : ℝ))
    ((k : ℝ) * ((numerical64 cHi : ℝ))) 0 (1 / 137438953472)
    (rsub_self_abs (numerical64 x : ℝ)) hHiM.2 hMidDom
  have hMidErr : |((numerical64 (x.sub (sc.mul cHi)) : ℝ)) -
      (((numerical64 x : ℝ)) - (k : ℝ) * ((numerical64 cHi : ℝ)))| ≤ 2 / 137438953472 :=
    rtr hMid.2 hc2
  have hLoM := b64_mul_self sc cLo hscF hLoF (by rw [hscV]; exact rtr hB3 hc3)
  rw [hscV] at hLoM
  have hRemDom : |((numerical64 (x.sub (sc.mul cHi)) : ℝ)) -
      ((numerical64 (sc.mul cLo) : ℝ))| ≤ 65536 :=
    rtr (abs_le_of_sub_le (abs_sub_sub_sub_le hMidErr hLoM.2)
      (rtr (rabs_sub _ _) (radd hB2 hB3))) hc4
  have hRem := b64_sub_err (x.sub (sc.mul cHi)) (sc.mul cLo) hMid.1 hLoM.1
    (((numerical64 x : ℝ)) - (k : ℝ) * ((numerical64 cHi : ℝ)))
    ((k : ℝ) * ((numerical64 cLo : ℝ))) (2 / 137438953472) (1 / 137438953472)
    hMidErr hLoM.2 hRemDom
  refine ⟨hRem.1, ?_⟩
  rw [r_mul_add, ← sub_sub]; exact rtr hRem.2 hc5
private theorem b64q (x : Binary64) {q : ℚ} (s m : ℚ) (e : Int)
    (h1 : numerical64 x = s * m * (2 : ℚ) ^ e) (h2 : s * m * (2 : ℚ) ^ e = q) :
    numerical64 x = q := h1.trans h2
private theorem c_float_vals :
    ((1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1) ∧
    ((1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-53 : Int) = 1 / 2) ∧
    ((1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-54 : Int) = 1 / 4) ∧
    ((1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-51 : Int) = 2) ∧
    ((1 : ℚ) * 5629499534213120 * (2 : ℚ) ^ (-48 : Int) = 20) ∧
    ((1 : ℚ) * 5629499534213120 * (2 : ℚ) ^ (-47 : Int) = 40) ∧
    ((1 : ℚ) * 6157265115545600 * (2 : ℚ) ^ (-43 : Int) = 700) ∧
    ((-1 : ℚ) * 6157265115545600 * (2 : ℚ) ^ (-43 : Int) = -700) ∧
    ((4503599627370496 : ℚ) = (2 : ℚ) ^ (52 : Int)) ∧
    ((1 : ℚ) * 6755399441055744 * (2 : ℚ) ^ (-52 : Int) = 3 / 2) ∧
    ((1 : ℚ) * 6755399441055744 * (2 : ℚ) ^ (-51 : Int) = 3) ∧
    ((-1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-53 : Int) = -(1 / 2)) ∧
    ((1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-37 : Int) = 32768) ∧
    ((-1 : ℚ) * 9437184 * (2 : ℚ) ^ (-20 : Int) = -9) ∧
    ((1 : ℚ) * 8388608 * (2 : ℚ) ^ (-21 : Int) = 4) ∧
    ((-1 : ℚ) * 12582912 * (2 : ℚ) ^ (-20 : Int) = -12) ∧
    ((1 : ℚ) * 11665408 * (2 : ℚ) ^ (-17 : Int) = 89) ∧
    ((-1 : ℚ) * 13631488 * (2 : ℚ) ^ (-17 : Int) = -104) := by norm_num
private theorem zero64_val : numerical64 zero64 = 0 := rfl
private theorem one64_val : numerical64 one64 = 1 :=
  b64q _ 1 4503599627370496 (-52) rfl c_float_vals.1
private theorem half64_val : numerical64 half64 = 1 / 2 :=
  b64q _ 1 4503599627370496 (-53) rfl c_float_vals.2.1
private theorem quarter64_val : numerical64 quarter64 = 1 / 4 :=
  b64q _ 1 4503599627370496 (-54) rfl c_float_vals.2.2.1
private theorem two64_val : numerical64 two64 = 2 :=
  b64q _ 1 4503599627370496 (-51) rfl c_float_vals.2.2.2.1
private theorem twenty64_val : numerical64 twenty64 = 20 :=
  b64q _ 1 5629499534213120 (-48) rfl c_float_vals.2.2.2.2.1
private theorem forty64_val : numerical64 forty64 = 40 :=
  b64q _ 1 5629499534213120 (-47) rfl c_float_vals.2.2.2.2.2.1
private theorem one64_r : ((numerical64 one64 : ℝ)) = 1 := by rw [one64_val, rc_1]
private theorem two64_r : ((numerical64 two64 : ℝ)) = 2 := by
  rw [two64_val]; exact Rat.cast_ofNat 2
private theorem half64_r : ((numerical64 half64 : ℝ)) = 1 / 2 := by
  rw [half64_val, rc_div, rc_1]; exact congrArg (1 / ·) (Rat.cast_ofNat 2)
private theorem twoOverPi_val :
    numerical64 twoOverPi = 5734161139222659 * (2 : ℚ) ^ (-53 : Int) :=
  b64q _ 1 5734161139222659 (-53) rfl (one_mul _ |> congrArg (· * _))
private theorem piHalfHi_val :
    numerical64 piHalfHi = 7074237751754752 * (2 : ℚ) ^ (-52 : Int) :=
  b64q _ 1 7074237751754752 (-52) rfl (one_mul _ |> congrArg (· * _))
private theorem piHalfLo_val :
    numerical64 piHalfLo = 4701928774853425 * (2 : ℚ) ^ (-86 : Int) :=
  b64q _ 1 4701928774853425 (-86) rfl (one_mul _ |> congrArg (· * _))
private theorem c_pi :
    ((3.14159265358979323847 : ℝ) / 2 ≤
      ((7074237751754752 * (2 : ℚ) ^ (-52 : Int) : ℚ) : ℝ) +
        ((4701928774853425 * (2 : ℚ) ^ (-86 : Int) : ℚ) : ℝ) + (2 : ℝ) ^ (-66 : Int)) ∧
    (((7074237751754752 * (2 : ℚ) ^ (-52 : Int) : ℚ) : ℝ) +
        ((4701928774853425 * (2 : ℚ) ^ (-86 : Int) : ℚ) : ℝ) ≤
      (3.14159265358979323846 : ℝ) / 2 + (2 : ℝ) ^ (-66 : Int)) ∧
    ((0 : ℝ) < 3.14159265358979323846) ∧
    ((0 : ℝ) < 3.14159265358979323847) ∧
    ((2 : ℝ) ≤ (((5734161139222659 * (2 : ℚ) ^ (-53 : Int) : ℚ) : ℝ) + (2 : ℝ) ^ (-53 : Int)) *
      (3.14159265358979323846 : ℝ)) ∧
    ((((5734161139222659 * (2 : ℚ) ^ (-53 : Int) : ℚ) : ℝ) - (2 : ℝ) ^ (-53 : Int)) *
      (3.14159265358979323847 : ℝ) ≤ 2) := by norm_num
private theorem piHalf_constants_error :
    |((numerical64 piHalfHi : ℝ)) + ((numerical64 piHalfLo : ℝ)) - Real.pi / 2| ≤
      (2 : ℝ) ^ (-66 : Int) ∧
    |((numerical64 twoOverPi : ℝ)) - 2 / Real.pi| ≤ (2 : ℝ) ^ (-53 : Int) := by
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩ := c_pi
  have hHalfLo : (3.14159265358979323846 : ℝ) / 2 < Real.pi / 2 :=
    div_lt_div_of_pos_right Real.pi_gt_d20 r0lt2
  have hHalfHi : Real.pi / 2 < (3.14159265358979323847 : ℝ) / 2 :=
    div_lt_div_of_pos_right Real.pi_lt_d20 r0lt2
  refine ⟨?_, ?_⟩
  · rw [piHalfHi_val, piHalfLo_val, rabs_le_iff]
    exact ⟨neg_le_sub_iff_le_add.mpr (rtr (rlt_le hHalfHi) hp1),
      sub_le_iff_le_add'.mpr (rtr hp2 (radd (rlt_le hHalfLo) (rle_rfl _)))⟩
  · rw [twoOverPi_val, rabs_le_iff]
    have hInvLo : 2 / (3.14159265358979323847 : ℝ) < 2 / Real.pi :=
      div_lt_div_of_pos_left r0lt2 Real.pi_pos Real.pi_lt_d20
    have hInvHi : 2 / Real.pi < 2 / (3.14159265358979323846 : ℝ) :=
      div_lt_div_of_pos_left r0lt2 hp3 Real.pi_gt_d20
    exact ⟨neg_le_sub_iff_le_add.mpr (rtr (rlt_le hInvHi) ((rdiv_le_iff hp3).mpr hp5)),
      sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp (rtr ((rle_div_iff hp4).mpr hp6)
        (rlt_le hInvLo)))⟩
private theorem bits_in_range (y lo hi : Binary64) (hyF : y.Finite) (hloF : lo.Finite)
    (hhiF : hi.Finite) (hloPos : 0 < lo.key) (hlo : numerical64 lo ≤ numerical64 y)
    (hhi : numerical64 y ≤ numerical64 hi) :
    lo.key ≤ (y.bits.toNat : Int) ∧ (y.bits.toNat : Int) ≤ hi.key := by
  have hL := (numerical64_order lo y hloF hyF).mp hlo
  have hH := (numerical64_order y hi hyF hhiF).mp hhi
  have hw := binary64_positive_key_word y (Int.lt_of_lt_of_le hloPos hL)
  rw [← hw.2]; exact ⟨hL, hH⟩
private theorem b64_pow2_eq (w : Binary64) (e : Int)
    (hv : numerical64 w = 1 * (4503599627370496 : ℚ) * (2 : ℚ) ^ (e - 52)) :
    numerical64 w = (2 : ℚ) ^ e := by
  rw [hv, one_mul, c_float_vals.2.2.2.2.2.2.2.2.1, ← zpow_add₀ q2ne0, add_sub_cancel]
private theorem scale_unit_nat_bounds {bits ev frac : Nat} {exp : Int}
    (hlo : 0x3fe0000000000000 ≤ bits) (hhi : bits ≤ 0x4008000000000000)
    (hd : bits = ev * 2 ^ 52 + frac) (hf : frac < 2 ^ 52)
    (hk1 : -500 ≤ exp) (hk2 : exp ≤ 500) :
    let m : Nat := 2 ^ 52 + frac
    let e : Int := (ev : Int) - 1075
    bits < 2 ^ 63 ∧ 0 < ev ∧ ev < 2047 ∧
      2 ^ 52 ≤ m ∧ m < 2 ^ 53 ∧ 0 < m ∧
      -1074 ≤ e ∧ e ≤ 971 ∧
      -1074 ≤ e + exp ∧ e + exp ≤ 971 ∧
      -1022 ≤ exp ∧ exp ≤ 1023 := by
  dsimp only; omega
private theorem scale_unit_exact (y : Binary64) (exponent : Int)
    (lo : 0x3fe0000000000000 ≤ y.bits.toNat) (hi : y.bits.toNat ≤ 0x4008000000000000)
    (hk : -500 ≤ exponent) (hk' : exponent ≤ 500) :
    (y.mul (Portable.powerOfTwo exponent)).Finite ∧
      numerical64 (y.mul (Portable.powerOfTwo exponent)) = numerical64 y * (2 : ℚ) ^ exponent := by
  let ev : UInt64 := (y.bits >>> 52) &&& 0x7ff; let fv : UInt64 := y.bits &&& 0xfffffffffffff
  have hlt63 : y.bits.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hi nat_lt
  have hmag : y.magnitude = y.bits.toNat := by
    change y.bits.toNat &&& (2 ^ 63 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt63]
  have hd : y.bits.toNat = ev.toNat * 2 ^ 52 + fv.toNat := by
    rw [← hmag]; exact Conversion.fields64_decomposition y
  have hb := scale_unit_nat_bounds lo hi hd (Conversion.fraction64_bound y.bits) hk hk'
  dsimp only at hb
  have hyEq := model_positive_normal_word y hb.1 hb.2.1 hb.2.2.1
  let m : Nat := 2 ^ 52 + fv.toNat; let e : Int := (ev.toNat : Int) - 1075
  have hmulEq : y.mul (Portable.powerOfTwo exponent) =
      ⟨(Float.Model.pack (.finite .positive m (e + exponent) hb.2.2.2.2.2.1)).toBits⟩ := by
    conv_lhs => rw [hyEq]
    exact binary64_scale_normal_model m e exponent hb.2.2.2.1 hb.2.2.2.2.1
      hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2
      hb.2.2.2.2.2.2.2.2.1
  have hdecY : decoded64 y = .finite .positive m e hb.2.2.2.2.2.1 := by
    conv_lhs => rw [hyEq]
    exact model_unpack_pack_normal .positive m e hb.2.2.2.1 hb.2.2.2.2.1
      hb.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1
  have hdecM : decoded64 (y.mul (Portable.powerOfTwo exponent)) =
      .finite .positive m (e + exponent) hb.2.2.2.2.2.1 := by
    rw [hmulEq]
    exact model_unpack_pack_normal .positive m (e + exponent) hb.2.2.2.1 hb.2.2.2.2.1
      hb.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.1
  refine ⟨(model_decoded64_finite _).mp (by rw [hdecM]; rfl), ?_⟩
  unfold numerical64; rw [hdecM, hdecY]
  simp only [unpackedValue, signCoefficient, one_mul, zpow_add₀ q2ne0, mul_assoc]
private theorem exp_sub_one_le_two_abs {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    |Real.exp δ - 1| ≤ 2 * |δ| := by
  have hlo : -(2 * |δ|) ≤ Real.exp δ - 1 := by
    have h2 : |δ| ≤ 2 * |δ| := by
      have h1 := rmul_r r1le2 (rabs_nn δ); rwa [r_one_mul] at h1
    have hneg : -(2 * |δ|) ≤ δ := rtr (rneg_le h2) (neg_le_of_abs_le (rle_rfl |δ|))
    exact rtr hneg (le_sub_iff_add_le.mpr (Real.add_one_le_exp δ))
  have h1m : (1 / 2 : ℝ) ≤ 1 - δ :=
    le_sub_iff_add_le.mpr (rtr (radd (rle_rfl _) (rabs_le_iff.mp hδ).2) (by rw [add_halves]))
  have h1mPos : 0 < 1 - δ := rtr_lt (rdiv_pos r0lt1 r0lt2) h1m
  have hExpLe : Real.exp δ ≤ 1 / (1 - δ) := by
    have h1 := (inv_le_inv₀ (Real.exp_pos (-δ)) h1mPos).mpr
      (by rw [sub_eq_add_neg, r_add_comm]; exact Real.add_one_le_exp (-δ))
    rwa [← Real.exp_neg, r_neg_neg, ← r_one_div] at h1
  have hhi : Real.exp δ - 1 ≤ 2 * |δ| := by
    refine rtr (rsub_r hExpLe 1) ?_
    rw [div_sub_one (r_ne_gt h1mPos), r_sub_sub_cancel, rdiv_le_iff h1mPos]
    have hAbs : δ ≤ 2 * |δ| * (1 / 2) := by
      rw [r_mul_comm 2, r_mul_assoc, mul_one_div_cancel r2ne0, r_mul_one]; exact le_abs_self δ
    exact rtr hAbs (rmul_l h1m (rmul_nn r0le2 (rabs_nn δ)))
  exact rabs_le_iff.mpr ⟨hlo, hhi⟩
private theorem c_exp :
    ((89 : ℚ) < 700) ∧ ((-700 : ℚ) < -104) ∧
    (((349 / 1000 : ℚ) : ℝ) ≤ 349 / 1000) ∧
    ((-151 : ℝ) ≤ ((-151 : Int) : ℝ)) ∧ (((151 : Int) : ℝ) ≤ 151) ∧
    ((-104 : ℝ) ≤ ((-104 : ℚ) : ℝ)) ∧ (((89 : ℚ) : ℝ) ≤ 104) ∧
    ((0 : ℝ) ≤ ((2977044471 / 4294967296 : ℚ) : ℝ)) ∧
    (((2977044471 / 4294967296 : ℚ) : ℝ) ≤ 1) ∧
    ((0 : ℝ) ≤ ((7382048951581815 / 38685626227668133590597632 : ℚ) : ℝ)) ∧
    (((7382048951581815 / 38685626227668133590597632 : ℚ) : ℝ) ≤ 1 / 151) ∧
    ((151 : ℝ) ≤ 65536) ∧ ((104 : ℝ) + 151 ≤ 65530) ∧ ((151 : ℝ) * (1 / 151) ≤ 1) ∧
    ((0 : ℝ) ≤ (151 : ℝ)) ∧ ((151 : ℝ) * (2 : ℝ) ^ (-85 : Int) ≤ 1 / 1000000000000) ∧
    ((4 / 137438953472 : ℝ) + 1 / 1000000000000 ≤ 1 / 10000000000) ∧
    ((349 / 1000 : ℚ) ≤ 7 / 20) ∧ ((0 : ℚ) < 7 / 10) ∧
    ((1 / 10000000000 : ℝ) ≤ 1 / 2) ∧ ((2 : ℝ) * (1 / 10000000000) ≤ 2 / 10000000000) ∧
    ((1 / 2 : ℝ) ≤ -(35 / 100 : ℝ) + 1) ∧
    (-(35 / 100 : ℝ) ≤ -(349 / 1000 : ℝ) - 1 / 10000000000) ∧
    ((26 / 100000000000000 : ℝ) ≤ (1 / 10000000000 : ℝ) * (1 / 2)) ∧
    ((0 : ℝ) ≤ (1 / 10000000000 : ℝ)) ∧
    ((1 / 10000000000 : ℝ) + 2 / 10000000000 ≤ 1 / 1000000000) := by norm_num
theorem expWide64_rel_error (wide : Binary64) (hfin : wide.Finite)
    (hlo : -104 ≤ numerical64 wide) (hhi : numerical64 wide ≤ 89) :
    (expWide64 wide).Finite ∧ 0 < numerical64 (expWide64 wide) ∧
      |((numerical64 (expWide64 wide) : ℝ)) - Real.exp ((numerical64 wide : ℝ))| ≤
        (1 / 1000000000 : ℝ) * Real.exp ((numerical64 wide : ℝ)) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16,
    hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26⟩ := c_exp
  have hMaxV : numerical64 expWideMax64 = 700 :=
    b64q expWideMax64 1 6157265115545600 (-43) rfl c_float_vals.2.2.2.2.2.2.1
  have hMinV : numerical64 expWideMin64 = -700 :=
    b64q expWideMin64 (-1) 6157265115545600 (-43) rfl c_float_vals.2.2.2.2.2.2.2.1
  rw [expWide64_in_range wide (binary64_finite_not_nan wide hfin)
    (b64_less_true hfin (b64_fin_of_ble expWideMax64) hMaxV (lt_of_le_of_lt hhi hc1))
    (b64_less_true (b64_fin_of_ble expWideMin64) hfin rfl
      (by rw [hMinV]; exact lt_of_lt_of_le hc2 hlo))]
  have hred := expReduce_contract wide hfin hlo hhi
  let k : Int := (Portable.expReduce wide).1; let r : Binary64 := (Portable.expReduce wide).2
  have hrBdR : |((numerical64 r : ℝ))| ≤ 349 / 1000 := rtr (rat_abs_le hred.2.2.2.1) hc3
  have hrDef : r = (wide.sub ((Conversion.ofInt k).mul Portable.ln2Hi)).sub
      ((Conversion.ofInt k).mul Portable.ln2Lo) := by
    dsimp only [r, k, Portable.expReduce, Portable.expReduceWord, Portable.expRemainder]
    rw [Conversion.ofI32Word_eq]
  have hkR : |(k : ℝ)| ≤ 151 := by
    have h1 : (-151 : Int) ≤ k := hred.1; have h2 : k ≤ 151 := Int.le_trans hred.2.1 int_le
    exact rabs_le_iff.mpr ⟨rtr hc4 (Int.cast_le.mpr h1), rtr (Int.cast_le.mpr h2) hc5⟩
  have hWideR : |((numerical64 wide : ℝ))| ≤ 104 :=
    rabs_le_iff.mpr ⟨rtr hc6 (rat_le_real hlo), rtr (rat_le_real hhi) hc7⟩
  have hHiAbs : |((numerical64 Portable.ln2Hi : ℝ))| ≤ 1 := by
    rw [ln2Hi_value]; exact rabs_of_nn_le hc8 hc9
  have hLoAbs : |((numerical64 Portable.ln2Lo : ℝ))| ≤ 1 / 151 := by
    rw [ln2Lo_value]; exact rabs_of_nn_le hc10 hc11
  have hKHi : |(k : ℝ) * ((numerical64 Portable.ln2Hi : ℝ))| ≤ 151 := by
    have h := abs_mul_le hkR hHiAbs; rw [r_mul_one] at h; exact h
  have hCW := cody_waite_sub_err wide Portable.ln2Hi Portable.ln2Lo k hfin
    (b64_fin_of_ble Portable.ln2Hi) (b64_fin_of_ble Portable.ln2Lo)
    (by have := hred.1; have := hred.2.1; omega) (rtr hKHi hc12)
    (rtr (rabs_sub _ _) (rtr (radd hWideR hKHi) hc13))
    (rtr (abs_mul_le hkR hLoAbs) hc14)
  let r0 : ℝ := ((numerical64 wide : ℝ)) - (k : ℝ) * Real.log 2
  have hrErr : |((numerical64 r : ℝ)) - r0| ≤ 1 / 10000000000 := by
    rw [hrDef]; dsimp only at hCW
    have hLn : |(k : ℝ) * (((numerical64 Portable.ln2Hi : ℝ)) +
        ((numerical64 Portable.ln2Lo : ℝ))) - (k : ℝ) * Real.log 2| ≤ 1 / 1000000000000 := by
      rw [← r_mul_sub, rabs_mul]
      exact rtr (rmul hkR ln2_constants_error (rabs_nn _) hc15) hc16
    have hMid : |(((numerical64 wide : ℝ)) - (k : ℝ) * (((numerical64 Portable.ln2Hi : ℝ)) +
        ((numerical64 Portable.ln2Lo : ℝ)))) - r0| ≤ 1 / 1000000000000 := by
      dsimp only [r0]; rw [sub_sub_sub_cancel_left, rabs_sub_comm]; exact hLn
    exact rtr (abs_tri hCW.2 hMid) hc17
  have hSer := expSeries_error r hred.2.2.1 hrBdR
  have hSerC := expSeries_contract r hred.2.2.1 (qtr hred.2.2.2.1 hc18)
  have hWords := exp_polynomial_words (Portable.expSeries r) hSer.1 hSerC.2.1 hSerC.2.2.1
  have hScale := expScale_wide_exact (Portable.expSeries r) k hWords.1 hWords.2.1 hred.1 hred.2.1
  refine ⟨hScale.1, by rw [hScale.2]; exact mul_pos (lt_of_lt_of_le hc19 hSerC.2.1) (q2zpow_pos _),
    ?_⟩
  let δ : ℝ := ((numerical64 r : ℝ)) - r0
  have hDelta : |Real.exp δ - 1| ≤ 2 / 10000000000 :=
    rtr (exp_sub_one_le_two_abs (rtr hrErr hc20)) (rtr (rmul_l hrErr r0le2) hc21)
  have hR0Lo : (1 / 2 : ℝ) ≤ Real.exp r0 :=
    rtr (rtr hc22 (Real.add_one_le_exp (-(35 / 100 : ℝ)))) (Real.exp_le_exp.mpr
      (rtr hc23 (rtr (rsub_r (rabs_le_iff.mp hrBdR).1 _)
        (sub_le_iff_le_add.mpr (le_add_of_abs_sub_le hrErr)))))
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := r2zpow_pos k
  rw [show ((numerical64 ((Portable.expSeries r).mul (Portable.powerOfTwo k)) : ℝ)) =
        ((numerical64 (Portable.expSeries r) : ℝ)) * (2 : ℝ) ^ k by
          rw [hScale.2, rc_mul, rc_zpow, Rat.cast_ofNat],
    show Real.exp ((numerical64 wide : ℝ)) = Real.exp r0 * (2 : ℝ) ^ k by
        rw [← exp_zpow_log2 k, ← Real.exp_add]; congr 1; exact (r_sub_add_cancel _ _).symm,
    ← r_sub_mul, rabs_mul, rabs_of_pos h2k]
  have hE2 : |Real.exp ((numerical64 r : ℝ)) - Real.exp r0| ≤
      (2 / 10000000000 : ℝ) * Real.exp r0 := by
    have hId : Real.exp ((numerical64 r : ℝ)) - Real.exp r0 = Real.exp r0 * (Real.exp δ - 1) := by
      rw [r_mul_sub, r_mul_one, ← Real.exp_add]; congr 2; exact (add_sub_cancel r0 _).symm
    rw [hId, rabs_mul, rabs_of_pos (Real.exp_pos _), r_mul_comm (Real.exp r0)]
    exact rmul_r hDelta (rlt_le (Real.exp_pos r0))
  have hSerRel : (26 / 100000000000000 : ℝ) ≤ (1 / 10000000000 : ℝ) * Real.exp r0 :=
    rtr hc24 (rmul_l hR0Lo hc25)
  have hComb : |((numerical64 (Portable.expSeries r) : ℝ)) - Real.exp r0| ≤
      (1 / 1000000000 : ℝ) * Real.exp r0 := by
    refine rtr (abs_tri hSer.2 hE2) (rtr (radd hSerRel (rle_rfl _)) ?_)
    rw [← r_add_mul]; exact rmul_r hc26 (rlt_le (Real.exp_pos r0))
  rw [← r_mul_assoc]
  exact rmul_r hComb (rlt_le h2k)
private theorem hex_coeff_core (m k d : Nat) (hd : 0 < d)
    (h2 : ((m * d : Int) - (2 ^ k : Int)).natAbs * 2 ^ 53 ≤ d * 2 ^ k) :
    |(m : ℝ) / ((2 ^ k : Nat) : ℝ) - 1 / (d : ℝ)| ≤ (2 : ℝ) ^ (-53 : Int) := by
  have h2k : (0 : ℝ) < ((2 ^ k : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos k)
  have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h253 : (0 : ℝ) < ((2 ^ 53 : Nat) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos 53)
  rw [show (2 : ℝ) ^ (-53 : Int) = 1 / ((2 ^ 53 : Nat) : ℝ) from two_zpow_neg_eq 53,
    div_sub_div _ _ (r_ne_gt h2k) (r_ne_gt hd'), r_mul_one,
    r_mul_comm ((2 ^ k : Nat) : ℝ), rabs_div, rabs_of_pos (rmul_pos hd' h2k),
    div_le_div_iff₀ (rmul_pos hd' h2k) h253, r_one_mul]
  have hAbs : |(m : ℝ) * (d : ℝ) - ((2 ^ k : Nat) : ℝ)| =
      ((((((m * d : Int) - (2 ^ k : Int)).natAbs : Nat) : Int) : ℝ)) := by
    rw [Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  rw [Int.cast_natCast] at hAbs
  rw [hAbs, ← Nat.cast_mul _ (2 ^ 53), ← Nat.cast_mul d (2 ^ k)]
  exact Nat.cast_le.mpr h2
private theorem hex_coeff_pos_ok {c : Binary64} {C : ℝ} (m k d cn cd : Nat)
    (hC : (cn : ℝ) / (cd : ℝ) = C)
    (hv : numerical64 c = 1 * (m : ℚ) * (2 : ℚ) ^ (-(k : Int)))
    (hd : Nat.ble 1 d = true := by rfl) (hcd : Nat.ble 1 cd = true := by rfl)
    (hfin : Nat.ble (c.magnitude + 1) 0x7ff0000000000000 = true := by rfl)
    (h1 : Nat.ble (m * cd) (cn * 2 ^ k) = true := by rfl)
    (h2 : Nat.ble (((m * d : Int) - (2 ^ k : Int)).natAbs * 2 ^ 53) (d * 2 ^ k) = true := by rfl) :
    c.Finite ∧ |((numerical64 c : ℝ))| ≤ C ∧
      |((numerical64 c : ℝ)) - 1 / (d : ℝ)| ≤ (2 : ℝ) ^ (-53 : Int) := by
  have hvr : ((numerical64 c : ℝ)) = (m : ℝ) / ((2 ^ k : Nat) : ℝ) := by
    rw [hv, one_mul, rc_mul, rc_nat, rc_zpow, Rat.cast_ofNat]
    exact real_mul_two_zpow_neg m k
  rw [hvr]
  refine ⟨Nat.le_of_ble_eq_true hfin,
    rabs_of_nn_le (rdiv_nn (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by
        rw [← hC]
        exact rdiv_le (Nat.two_pow_pos k) (Nat.le_of_ble_eq_true hcd) (Nat.le_of_ble_eq_true h1)),
    hex_coeff_core m k d (Nat.le_of_ble_eq_true hd) (Nat.le_of_ble_eq_true h2)⟩
private theorem hex_coeff_neg_ok {c : Binary64} {C : ℝ} (m k d cn cd : Nat)
    (hC : (cn : ℝ) / (cd : ℝ) = C)
    (hv : numerical64 c = (-1) * (m : ℚ) * (2 : ℚ) ^ (-(k : Int)))
    (hd : Nat.ble 1 d = true := by rfl) (hcd : Nat.ble 1 cd = true := by rfl)
    (hfin : Nat.ble (c.magnitude + 1) 0x7ff0000000000000 = true := by rfl)
    (h1 : Nat.ble (m * cd) (cn * 2 ^ k) = true := by rfl)
    (h2 : Nat.ble (((m * d : Int) - (2 ^ k : Int)).natAbs * 2 ^ 53) (d * 2 ^ k) = true := by rfl) :
    c.Finite ∧ |((numerical64 c : ℝ))| ≤ C ∧
      |((numerical64 c : ℝ)) - -(1 / (d : ℝ))| ≤ (2 : ℝ) ^ (-53 : Int) := by
  have hvr : ((numerical64 c : ℝ)) = -((m : ℝ) / ((2 ^ k : Nat) : ℝ)) := by
    rw [hv, neg_one_mul, neg_mul, rc_neg, rc_mul, rc_nat, rc_zpow, Rat.cast_ofNat]
    exact congrArg Neg.neg (real_mul_two_zpow_neg m k)
  rw [hvr]
  refine ⟨Nat.le_of_ble_eq_true hfin,
    by
      rw [rabs_neg]
      exact rabs_of_nn_le (rdiv_nn (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (by
          rw [← hC]
          exact rdiv_le (Nat.two_pow_pos k) (Nat.le_of_ble_eq_true hcd) (Nat.le_of_ble_eq_true h1)),
    by
      rw [r_neg_sub_neg, rabs_sub_comm]
      exact hex_coeff_core m k d (Nat.le_of_ble_eq_true hd) (Nat.le_of_ble_eq_true h2)⟩
private def expm1HexList : List Binary64 :=
  [⟨0x3e927e4fb7789f5c⟩, ⟨0x3ec71de3a556c734⟩, ⟨0x3efa01a01a01a01a⟩, ⟨0x3f2a01a01a01a01a⟩,
   ⟨0x3f56c16c16c16c17⟩, ⟨0x3f81111111111111⟩, ⟨0x3fa5555555555555⟩, ⟨0x3fc5555555555555⟩,
   ⟨0x3fe0000000000000⟩, ⟨0x3ff0000000000000⟩]
private noncomputable def expm1ExactR : List ℝ :=
  [1 / 3628800, 1 / 362880, 1 / 40320, 1 / 5040, 1 / 720, 1 / 120, 1 / 24, 1 / 6, 1 / 2, 1]
private theorem expm1_forall₂ :
    List.Forall₂ (fun (c : Binary64) (r : ℝ) =>
      c.Finite ∧ |((numerical64 c : ℝ))| ≤ 1 ∧ |((numerical64 c : ℝ)) - r| ≤ (2 : ℝ) ^ (-53 : Int))
      expm1HexList expm1ExactR := by
  have hC : ((1 : Nat) : ℝ) / ((1 : Nat) : ℝ) = (1 : ℝ) := by rw [Nat.cast_one, div_one]
  exact
    List.Forall₂.cons (hex_coeff_pos_ok 5205430426443612 74 3628800 1 1 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons (hex_coeff_pos_ok 6506788033054516 71 362880 1 1 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons (hex_coeff_pos_ok 7320136537186330 68 40320 1 1 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons (hex_coeff_pos_ok 7320136537186330 65 5040 1 1 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons (hex_coeff_pos_ok 6405119470038039 62 720 1 1 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons (hex_coeff_pos_ok 4803839602528529 59 120 1 1 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons (hex_coeff_pos_ok 6004799503160661 57 24 1 1 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons (hex_coeff_pos_ok 6004799503160661 55 6 1 1 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons (hex_coeff_pos_ok 4503599627370496 53 2 1 1 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons (by
      have h1 := hex_coeff_pos_ok (c := ⟨0x3ff0000000000000⟩) 4503599627370496 52 1 1 1
        hC rfl rfl rfl rfl rfl rfl
      rwa [Nat.cast_one, div_one] at h1)
    List.Forall₂.nil)))))))))
private theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hnn : ∀ t, 0 ≤ t → 0 ≤ f' t) :
    ∀ t, 0 ≤ t → 0 ≤ f t := fun t ht =>
  rtr h0 (monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hd x).deriv]; exact hnn x (rlt_le (by rw [interior_Ici] at hx; exact hx)))
    (rle_rfl 0) ht ht)
private theorem hasDerivAt_pow_div_fac (n : Nat) (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ (n + 1) / ((n + 1).factorial : ℝ))
      (x ^ n / (n.factorial : ℝ)) x :=
  hasDerivAt_eq ((hasDerivAt_pow (n + 1) x).div_const _)
    (by
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))])
private theorem r_fac_ofNat (n k : Nat) [Nat.AtLeastTwo k] (h : n.factorial = k := by rfl) :
    ((n.factorial : Nat) : ℝ) = OfNat.ofNat k :=
  (congrArg Nat.cast h).trans (Nat.cast_ofNat (R := ℝ) (n := k))
private noncomputable def expNegRem : Nat → ℝ → ℝ
  | 0, x => 1 - Real.exp (-x)
  | k + 1, x => x ^ (k + 1) / ((k + 1).factorial : ℝ) - expNegRem k x
private theorem expNegRem_props : ∀ k : Nat,
    expNegRem k 0 = 0 ∧
    (∀ x, HasDerivAt (expNegRem (k + 1)) (expNegRem k x) x) ∧
    (∀ x, 0 ≤ x → 0 ≤ expNegRem k x)
  | 0 =>
    have h0 : expNegRem 0 0 = 0 := by unfold expNegRem; rw [r_neg_zero, Real.exp_zero, r_sub_self]
    have hd0 : ∀ x, HasDerivAt (expNegRem 0) (Real.exp (-x)) x := fun x =>
      hasDerivAt_eq ((hasDerivAt_const x (1 : ℝ)).sub
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg))
        (by rw [zero_sub, mul_neg, r_mul_one, r_neg_neg])
    have hd1 : ∀ x, HasDerivAt (expNegRem 1) (expNegRem 0 x) x := fun x =>
      hasDerivAt_eq ((hasDerivAt_pow_div_fac 0 x).sub (hd0 x))
        (by unfold expNegRem; rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one])
    ⟨h0, hd1, fun x hx => sub_nonneg.mpr (Real.exp_le_one_iff.mpr (rneg_np hx))⟩
  | k + 1 =>
    let ⟨hz, hdk, hnnk⟩ := expNegRem_props k
    have hz1 : expNegRem (k + 1) 0 = 0 := by
      unfold expNegRem; rw [zero_pow (Nat.succ_ne_zero k), zero_div, hz, sub_zero]
    ⟨hz1, fun x => (hasDerivAt_pow_div_fac (k + 1) x).sub (hdk x),
      nonneg_of_deriv_nonneg (by rw [hz1]) hdk hnnk⟩
private theorem c_expm1_aux :
    ((0 : ℝ) ≤ 39916800) ∧ ((1 / 4 : ℝ) ^ 11 / 39916800 ≤ 1 / 100000000000000) ∧
    ((1 : ℝ) * (1 / 4) + 3 / 4 ≤ 1) ∧
    (|(1 / 3628800 : ℝ)| ≤ 3 / 4) ∧ (|(1 / 362880 : ℝ)| ≤ 3 / 4) ∧
    (|(1 / 40320 : ℝ)| ≤ 3 / 4) ∧ (|(1 / 5040 : ℝ)| ≤ 3 / 4) ∧ (|(1 / 720 : ℝ)| ≤ 3 / 4) ∧
    (|(1 / 120 : ℝ)| ≤ 3 / 4) ∧ (|(1 / 24 : ℝ)| ≤ 3 / 4) ∧ (|(1 / 6 : ℝ)| ≤ 3 / 4) ∧
    (|(1 / 2 : ℝ)| ≤ 3 / 4) ∧
    ((0 : ℝ) < 1000000000000) ∧ ((1000000000000 : ℝ) ≤ (2 : ℝ) ^ (40 : Nat)) := by norm_num
private theorem expm1_taylor_bound {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) :
    |x * evalHorner (-x) 0 expm1ExactR - (1 - Real.exp (-x))| ≤ 1 / 100000000000000 := by
  have h10 := (expNegRem_props 10).2.2 x hx0
  have h11 := (expNegRem_props 11).2.2 x hx0
  have hLe : expNegRem 10 x ≤ x ^ 11 / ((11).factorial : ℝ) := sub_nonneg.mp h11
  have hId : (1 - Real.exp (-x)) - x * evalHorner (-x) 0 expm1ExactR = expNegRem 10 x := by
    dsimp only [expNegRem, evalHorner, expm1ExactR, List.foldl_cons, List.foldl_nil]
    rw [r_fac_ofNat 10 3628800, r_fac_ofNat 9 362880, r_fac_ofNat 8 40320, r_fac_ofNat 7 5040,
      r_fac_ofNat 6 720, r_fac_ofNat 5 120, r_fac_ofNat 4 24, r_fac_ofNat 3 6, r_fac_ofNat 2 2,
      Nat.factorial_one, Nat.cast_one]
    ring
  rw [rabs_sub_comm, hId, rabs_of_nn h10]
  rw [r_fac_ofNat 11 39916800] at hLe
  exact rtr hLe (rtr (rdiv_le_r (rpow_le hx0 hx 11) c_expm1_aux.1) c_expm1_aux.2.1)
private theorem horner_step_abs_le {u a c : ℝ} (hu : |u| ≤ 1 / 4) (ha : |a| ≤ 1)
    (hc : |c| ≤ 3 / 4) : |a * u + c| ≤ 1 :=
  rtr (rabs_add _ _) (rtr (radd (abs_mul_le ha hu) hc) c_expm1_aux.2.2.1)
private theorem expm1_horner_tail_abs_le {u : ℝ} (hu : |u| ≤ 1 / 4) :
    |evalHorner u 0 [1 / 3628800, 1 / 362880, 1 / 40320, 1 / 5040, 1 / 720, 1 / 120,
      1 / 24, 1 / 6, 1 / 2]| ≤ 1 := by
  obtain ⟨_, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _⟩ := c_expm1_aux
  exact horner_step_abs_le hu (horner_step_abs_le hu (horner_step_abs_le hu
    (horner_step_abs_le hu (horner_step_abs_le hu (horner_step_abs_le hu
      (horner_step_abs_le hu (horner_step_abs_le hu
        (horner_step_abs_le hu (by rw [rabs_zero]; exact r0le1) h1)
        h2) h3) h4) h5) h6) h7) h8) h9
private theorem exp_neg_forty_le : Real.exp (-40 : ℝ) ≤ 1 / 1000000000000 := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    rw [← one_add_one_eq_two]; exact Real.add_one_le_exp (1 : ℝ)
  have hp := rpow_le r0le2 h2e 40
  rw [← Real.exp_nat_mul, r_mul_one, Nat.cast_ofNat] at hp
  rw [Real.exp_neg, r_one_div]
  exact (inv_le_inv₀ (Real.exp_pos _) c_expm1_aux.2.2.2.2.2.2.2.2.2.2.2.2.1).mpr
    (rtr c_expm1_aux.2.2.2.2.2.2.2.2.2.2.2.2.2 hp)
private theorem round64_self (x : Binary64) (hx : x.Finite) :
    roundNearestEven Format.binary64 ((numerical64 x : ℝ)) = ((numerical64 x : ℝ)) :=
  roundNearestEven_exact Format.binary64 (decoded64 x) (canonical64 x hx).2.1
private theorem round64_one : roundNearestEven Format.binary64 (1 : ℝ) = 1 := by
  have h := round64_self one64 (b64_fin_of_ble one64); rwa [one64_r] at h
private theorem c_expm1_core :
    ((0 : ℝ) ≤ 1 / 100000000) ∧
    (((1 / 4 : ℚ) : ℝ) ≤ 1 / 4) ∧
    ((1 / 4 : ℝ) < 1) ∧ ((0 : ℝ) ≤ 3 / 2) ∧ ((0 : ℝ) ≤ (2 : ℝ) ^ (-53 : Int)) ∧
    ((3 / 2 : ℝ) * (1 / 4) ≤ (2 : ℝ) ^ (0 : Int)) ∧
    ((3 / 2 : ℝ) * (1 / 4) + (2 : ℝ) ^ ((0 : Int) - 52) / 2 + 1 ≤ (2 : ℝ) ^ (1 : Int)) ∧
    ((3 / 2 : ℝ) * (1 / 4) + 1 + (2 : ℝ) ^ ((0 : Int) - 52) / 2 +
      (2 : ℝ) ^ ((1 : Int) - 52) / 2 ≤ 3 / 2) ∧
    ((0 : ℝ) < 1 - 1 / 4) ∧
    ((3 / 2 : ℝ) * 0 + (2 : ℝ) ^ (-53 : Int) + (2 : ℝ) ^ ((0 : Int) - 52) / 2 +
      (2 : ℝ) ^ ((1 : Int) - 52) / 2 ≤ (1 / 1000000000000000 : ℝ) * (1 - 1 / 4)) ∧
    ((1 / 4 : ℝ) * (3 / 2) ≤ 65536) ∧
    ((0 : ℝ) ≤ (1 / 1000000000000000 : ℝ)) ∧
    ((1 / 4 : ℝ) * (1 / 1000000000000000) ≤ 1 / 1000000000000000) ∧
    ((1 / 137438953472 : ℝ) ≤ 9 / 1000000000000) ∧
    ((1 / 1000000000000000 : ℝ) + 9 / 1000000000000 ≤ 1 / 100000000000) ∧
    ((1 / 100000000000 : ℝ) + 1 / 100000000000000 ≤ 1 / 10000000000) ∧
    ((3 / 4 : ℝ) ≤ -(1 / 4) + 1) ∧
    ((0 : ℝ) ≤ 3 / 4 - 1 / 1000000000000000) ∧
    ((3 / 4 : ℝ) ≤ 1 - 1 / 4) ∧
    ((1 - 3 / 4 : ℝ) + 1 / 10000000000 ≤ 1) ∧
    ((1 / 10000000000 : ℝ) ≤ 1 / 100000000) := by norm_num
private theorem c_expm1_mid :
    ((-104 : ℚ) ≤ -40) ∧ ((0 : ℚ) ≤ 89) ∧
    ((1 / 4 : ℝ) ≤ ((1 / 4 : ℚ) : ℝ)) ∧ ((0 : ℝ) ≤ 1 / 4) ∧ ((1 : ℝ) + 1 / 4 = 5 / 4) ∧
    ((0 : ℝ) ≤ (1 / 1000000000 : ℝ)) ∧ ((1 / 1000000000 : ℝ) * (4 / 5) ≤ 1 / 1000000000) ∧
    ((4 / 5 : ℝ) + 1 / 1000000000 ≤ 1) ∧ ((1 : ℝ) + 1 ≤ 65536) ∧
    ((0 : ℝ) + 1 / 1000000000 + 1 / 137438953472 ≤ 1 / 100000000) ∧
    ((1 / 5 : ℝ) ≤ 1 - 4 / 5) ∧ ((0 : ℝ) ≤ 1 / 5 - 1 / 100000000) ∧
    ((40 : ℝ) ≤ ((40 : ℚ) : ℝ)) ∧ ((1 / 1000000000000 : ℝ) ≤ 1 / 100000000) ∧
    ((1 : ℚ) ≤ 1 + 1 / 100000000) := by norm_num
private theorem expm1NegWide_core (x : Binary64) (hfin : x.Finite) (hnn : 0 ≤ numerical64 x) :
    (expm1NegWide x).Finite ∧ 0 ≤ numerical64 (expm1NegWide x) ∧
      numerical64 (expm1NegWide x) ≤ 1 ∧
      |((numerical64 (expm1NegWide x) : ℝ)) - (1 - Real.exp (-((numerical64 x : ℝ))))| ≤
        1 / 100000000 := by
  have hNotNeg : x.less zero64 = false :=
    b64_less_false hfin (b64_fin_of_ble zero64) zero64_val (not_lt.mpr hnn)
  unfold expm1NegWide
  simp only [binary64_finite_not_nan x hfin, hNotNeg, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hZero : isZero64 x = true
  · simp only [hZero, ↓reduceIte]
    rw [zero64_val, isZero64_eq_zero x hfin hZero]
    refine ⟨b64_fin_of_ble zero64, qle_rfl 0, q0le1, ?_⟩
    rw [rc_0, r_neg_zero, Real.exp_zero, r_sub_self, r_sub_self, rabs_zero]
    exact c_expm1_core.1
  · simp only [Bool.eq_false_iff.mpr hZero, Bool.false_eq_true, ↓reduceIte]
    by_cases hSmall : numerical64 x < 1 / 4
    · obtain ⟨_, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16,
        hc17, hc18, hc19, hc20, hc21⟩ := c_expm1_core
      simp only [b64_less_true hfin (b64_fin_of_ble quarter64) quarter64_val hSmall, ↓reduceIte]
      have hNegF := negate64_finite x hfin; have hNegV := numerical64_negate x hfin
      have hxR0 : (0 : ℝ) ≤ ((numerical64 x : ℝ)) := rc_nn.mpr hnn
      have hxR1 : ((numerical64 x : ℝ)) ≤ 1 / 4 := rtr (rat_le_real (le_of_lt hSmall)) hc2
      let u : ℝ := -((numerical64 x : ℝ))
      have huEq : ((numerical64 x.negate : ℝ)) = u := (congrArg Rat.cast hNegV).trans (rc_neg _)
      have huBd : |u| ≤ 1 / 4 := by rw [rabs_neg]; exact rabs_of_nn_le hxR0 hxR1
      have hH := hornerFrom_error x.negate u expm1HexList expm1ExactR (1 / 4) (3 / 2) 1 0
        ((2 : ℝ) ^ (-53 : Int)) 0 1 hNegF hc3 hc4 hc5 (by rw [huEq]; exact huBd) huBd
        (by rw [huEq, r_sub_self, rabs_zero]) int_le int_le int_le int_le
        hc6 hc7 hc8 expm1_forall₂
      have hHErr : |((numerical64 (Portable.expm1Series x.negate) : ℝ)) -
          evalHorner u 0 expm1ExactR| ≤ 1 / 1000000000000000 :=
        rtr hH.2.2 ((rdiv_le_iff hc9).mpr hc10)
      have hMul := b64_mul_err x (Portable.expm1Series x.negate) hfin hH.1 ((numerical64 x : ℝ))
        (evalHorner u 0 expm1ExactR) 0 (1 / 1000000000000000)
        (rsub_self_abs _) hHErr (rtr (abs_mul_le (rabs_of_nn_le hxR0 hxR1) hH.2.1) hc11)
      have hMain : |((numerical64 (x.mul (Portable.expm1Series x.negate)) : ℝ)) - (1 -
          Real.exp u)| ≤ 1 / 10000000000 := by
        have h1 := hMul.2
        rw [rabs_of_nn hxR0, r_mul_zero, r_zero_mul, r_add_zero, r_add_zero] at h1
        have h1a : ((numerical64 x : ℝ)) * (1 / 1000000000000000) ≤ (1 / 1000000000000000 : ℝ) :=
          rtr (rmul_r hxR1 hc12) hc13
        have h1' : |((numerical64 (x.mul (Portable.expm1Series x.negate)) : ℝ)) -
            ((numerical64 x : ℝ)) * evalHorner u 0 expm1ExactR| ≤ 1 / 100000000000 :=
          rtr h1 (rtr (radd h1a hc14) hc15)
        exact rtr (abs_tri h1' (expm1_taylor_bound hxR0 hxR1)) hc16
      have hSerPos : (0 : ℝ) ≤ ((numerical64 (Portable.expm1Series x.negate) : ℝ)) := by
        have hm : |evalHorner u 0 [1 / 3628800, 1 / 362880, 1 / 40320, 1 / 5040, 1 / 720,
            1 / 120, 1 / 24, 1 / 6, 1 / 2] * u| ≤ 1 / 4 := by
          have h := abs_mul_le (expm1_horner_tail_abs_le huBd) huBd
          rw [r_one_mul] at h; exact h
        have hE : (3 / 4 : ℝ) ≤ evalHorner u 0 expm1ExactR :=
          rtr hc17 (radd (rabs_le_iff.mp hm).1 (rle_rfl _))
        exact rtr hc18 (rtr (rsub_r hE _) (sub_le_of_abs_sub_le hHErr))
      have hNn : 0 ≤ numerical64 (x.mul (Portable.expm1Series x.negate)) := by
        have hR := binary64_mul_roundNearestEven x (Portable.expm1Series x.negate) hfin hH.1 hMul.1
        have h0 := roundNearestEven_mono Format.binary64 (rmul_nn hxR0 hSerPos)
        rw [roundNearestEven_zero] at h0
        exact real_le_rat (by rw [rc_0, hR]; exact h0)
      have hExpGe : (3 / 4 : ℝ) ≤ Real.exp u :=
        rtr hc19 (rtr (rsub_l hxR1 1) (by
          have h1 := Real.add_one_le_exp u; rwa [r_add_comm, ← sub_eq_add_neg] at h1))
      have hLe1 : numerical64 (x.mul (Portable.expm1Series x.negate)) ≤ 1 := by
        refine real_le_rat (by
          rw [rc_1]
          exact rtr (le_add_of_abs_sub_le hMain) (rtr (radd (rsub_l hExpGe 1) (rle_rfl _)) hc20))
      exact ⟨hMul.1, hNn, hLe1, rtr hMain hc21⟩
    · simp only [b64_less_false hfin (b64_fin_of_ble quarter64) quarter64_val hSmall,
        Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12, hm13, hm14, _⟩ :=
        c_expm1_mid
      by_cases hMid40 : numerical64 x < 40
      · simp only [b64_less_true hfin (b64_fin_of_ble forty64) forty64_val hMid40, ↓reduceIte]
        have hNegV := numerical64_negate x hfin
        have hExp := expWide64_rel_error x.negate (negate64_finite x hfin)
          (by rw [hNegV]; exact qtr hm1 (qneg_le (le_of_lt hMid40)))
          (by rw [hNegV]; exact qtr (qneg_np hnn) hm2)
        have hExpLe : Real.exp (-((numerical64 x : ℝ))) ≤ 4 / 5 := by
          have hxGe : (1 / 4 : ℝ) ≤ ((numerical64 x : ℝ)) :=
            rtr hm3 (rat_le_real (not_lt.mp hSmall))
          have h1 := rtr (Real.exp_le_exp.mpr (rneg_le hxGe)) (real_exp_neg_le (1 / 4) hm4)
          rw [hm5, one_div_div] at h1; exact h1
        have hExpE : |((numerical64 (expWide64 x.negate) : ℝ)) -
            Real.exp (-((numerical64 x : ℝ)))| ≤ 1 / 1000000000 := by
          have hE := hExp.2.2; rw [hNegV, rc_neg] at hE
          exact rtr hE (rtr (rmul_l hExpLe hm6) hm7)
        have hExpAbs : |((numerical64 (expWide64 x.negate) : ℝ))| ≤ 1 :=
          rtr (abs_le_of_sub_le hExpE (rabs_of_nn_le (rlt_le (Real.exp_pos _)) hExpLe)) hm8
        have hSub := b64_sub_err one64 (expWide64 x.negate) (b64_fin_of_ble one64) hExp.1 1
          (Real.exp (-((numerical64 x : ℝ)))) 0 (1 / 1000000000)
          (by rw [one64_r, r_sub_self, rabs_zero]) hExpE
          (by rw [one64_r]; exact rtr (rabs_sub _ _) (rtr (radd rabs_one.le hExpAbs) hm9))
        have hSubErr : |((numerical64 (one64.sub (expWide64 x.negate)) : ℝ)) -
            (1 - Real.exp (-((numerical64 x : ℝ))))| ≤ 1 / 100000000 :=
          rtr hSub.2 hm10
        have hR := binary64_sub_roundNearestEven one64 (expWide64 x.negate)
          (b64_fin_of_ble one64) hExp.1 hSub.1
        rw [one64_r] at hR
        have hLe1 : numerical64 (one64.sub (expWide64 x.negate)) ≤ 1 := by
          have hm := roundNearestEven_mono Format.binary64
            (rsub_self_le (a := 1) (rlt_le (rc_pos.mpr hExp.2.1)))
          rw [round64_one] at hm
          exact real_le_rat (by rw [rc_1, hR]; exact hm)
        have hNn : 0 ≤ numerical64 (one64.sub (expWide64 x.negate)) := by
          have h1mE : (1 / 5 : ℝ) ≤ 1 - Real.exp (-((numerical64 x : ℝ))) :=
            rtr hm11 (rsub_l hExpLe 1)
          exact real_le_rat (by
            rw [rc_0]; exact rtr hm12 (rtr (rsub_r h1mE _) (sub_le_of_abs_sub_le hSubErr)))
        exact ⟨hSub.1, hNn, hLe1, hSubErr⟩
      · simp only [b64_less_false hfin (b64_fin_of_ble forty64) forty64_val hMid40,
          Bool.false_eq_true, ↓reduceIte]
        rw [one64_val]
        refine ⟨b64_fin_of_ble one64, q0le1, qle_rfl 1, ?_⟩
        rw [rc_1, r_sub_sub_cancel, rabs_of_pos (Real.exp_pos _)]
        exact rtr (Real.exp_le_exp.mpr (rneg_le (rtr hm13 (rat_le_real (not_lt.mp hMid40)))))
          (rtr exp_neg_forty_le hm14)
theorem expm1NegWide_error (x : Binary64) (hfin : x.Finite) (hnn : 0 ≤ numerical64 x) :
    (expm1NegWide x).Finite ∧ 0 ≤ numerical64 (expm1NegWide x) ∧
      numerical64 (expm1NegWide x) ≤ 1 + 1 / 100000000 ∧
      |((numerical64 (expm1NegWide x) : ℝ)) - (1 - Real.exp (-((numerical64 x : ℝ))))| ≤
        1 / 100000000 :=
  let h := expm1NegWide_core x hfin hnn
  ⟨h.1, h.2.1, qtr h.2.2.1 c_expm1_mid.2.2.2.2.2.2.2.2.2.2.2.2.2.2, h.2.2.2⟩
private theorem c_sqrt_step :
    ((1 / 2 : ℝ) ≤ 1 - 1 / 2) ∧ ((2 : ℝ) + 1 / 2 ≤ 5 / 2) ∧
    ((4 : ℝ) ≤ 8 * (1 / 2)) ∧ ((0 : ℝ) ≤ 8) ∧ ((8 : ℝ) ≤ 65536) ∧
    ((5 / 2 : ℝ) + 8 ≤ 21 / 2) ∧
    ((21 / 2 : ℝ) + (0 + 1 / 34359738368) ≤ 65536) ∧
    ((21 / 2 : ℝ) + (1 / 34359738368 + 1 / 137438953472) ≤ 11) ∧
    ((11 : ℝ) * (1 / 2) ≤ 65536) ∧
    ((1 / 2 : ℝ) * (1 / 34359738368 + 1 / 137438953472) + 1 / 137438953472 ≤
      (2 : ℝ) ^ (-35 : Int)) := by norm_num
private theorem sqrtStep_contract' (mantissa guess : Binary64) (m s ε : ℝ)
    (hmFin : mantissa.Finite) (hgFin : guess.Finite) (hmEq : ((numerical64 mantissa : ℝ)) = m)
    (hsEq : s = Real.sqrt m) (hmLo : 1 ≤ m) (hmHi : m ≤ 4) (hεHi : ε ≤ 1 / 2)
    (hgErr : |((numerical64 guess : ℝ)) - s| ≤ ε) :
    (Portable.sqrtStep mantissa guess).Finite ∧
      |((numerical64 (Portable.sqrtStep mantissa guess) : ℝ)) - s| ≤
        ε ^ 2 + (2 : ℝ) ^ (-35 : Int) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10⟩ := c_sqrt_step
  let g : ℝ := (numerical64 guess : ℝ)
  have hsLo : 1 ≤ s := by rw [hsEq, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hmLo
  have hsHi : s ≤ 2 := by rw [hsEq]; exact sqrt_le_two hmHi
  have hgLo : (1 / 2 : ℝ) ≤ g := rtr hc1 (rtr (rsub_le hsLo hεHi) (sub_le_of_abs_sub_le hgErr))
  have hgHi : g ≤ 5 / 2 := rtr (le_add_of_abs_sub_le hgErr) (rtr (radd hsHi hεHi) hc2)
  have hgPos : (0 : ℝ) < g := rtr_lt (rdiv_pos r0lt1 r0lt2) hgLo
  have hmPos : (0 : ℝ) < m := rtr_lt r0lt1 hmLo
  have hgNeQ : numerical64 guess ≠ 0 := fun hz =>
    r_ne_gt hgPos ((congrArg Rat.cast hz).trans rc_0)
  have hmq0 : 0 ≤ m / g := rdiv_nn (rlt_le hmPos) (rlt_le hgPos)
  have hmq8 : m / g ≤ 8 := (rdiv_le_iff hgPos).mpr (rtr hmHi (rtr hc3 (rmul_l hgLo hc4)))
  have hDiv := binary64_div_finite_error mantissa guess hmFin hgFin hgNeQ (real_abs_le_rat (by
    rw [rc_div, hmEq, c_eps64_cast.2.1, rabs_of_nn hmq0]; exact rtr hmq8 hc5))
  have hDivR : |((numerical64 (mantissa.div guess) : ℝ)) - m / g| ≤ 1 / 34359738368 := by
    have h := rat_abs_le hDiv.2; rw [rc_sub, rc_div, c_eps64_cast.2.2, hmEq] at h; exact h
  have hSumRef : |g + m / g| ≤ 21 / 2 :=
    rabs_of_nn_le (radd_nn (rlt_le hgPos) hmq0) (rtr (radd hgHi hmq8) hc6)
  have hSelf : |g - g| ≤ 0 := rsub_self_abs g
  have hAdd := b64_add_err guess (mantissa.div guess) hgFin hDiv.1 g (m / g) 0 (1 / 34359738368)
    hSelf hDivR (rtr (abs_le_of_sub_le (abs_add_sub_add_le hSelf hDivR) hSumRef) hc7)
  have hAddErr : |((numerical64 (guess.add (mantissa.div guess)) : ℝ)) - (g + m / g)| ≤
      1 / 34359738368 + 1 / 137438953472 := by
    have h := hAdd.2; rw [r_add_assoc, r_zero_add] at h; exact h
  have hHalf0 : (0 : ℝ) ≤ 1 / 2 := rdiv_nn r0le1 r0le2
  have hA11 : |((numerical64 (guess.add (mantissa.div guess)) : ℝ))| ≤ 11 :=
    rtr (abs_le_of_sub_le hAddErr hSumRef) hc8
  have hMul := b64_mul_err (guess.add (mantissa.div guess)) half64 hAdd.1 (b64_fin_of_ble half64)
    (g + m / g) (1 / 2) (1 / 34359738368 + 1 / 137438953472) 0 hAddErr
    (by rw [half64_r]; exact rsub_self_abs _)
    (by rw [half64_r]; exact rtr (abs_mul_le hA11 (le_of_eq (rabs_of_nn hHalf0))) hc9)
  have hQuad : |(g + m / g) * (1 / 2) - s| ≤ ε ^ 2 := by
    have hId : (g + m / g) * (1 / 2) - s = (g - s) ^ 2 / (2 * g) := by
      have hmSq : m = s ^ 2 := by rw [hsEq, Real.sq_sqrt (rlt_le hmPos)]
      rw [hmSq, mul_one_div, eq_div_iff (r_ne_gt (rmul_pos r0lt2 hgPos)), r_sub_mul,
        div_mul_eq_mul_div, r_mul_comm 2 g, ← r_mul_assoc,
        mul_div_cancel_right₀ _ r2ne0, r_add_mul, div_mul_cancel₀ _ (r_ne_gt hgPos),
        r_sub_sq, r_sq g, add_sub_right_comm, r_mul_comm s (g * 2), r_mul_comm g 2]
    rw [hId, rabs_div, rabs_of_nn (rsq_nn _), rabs_of_pos (rmul_pos r0lt2 hgPos)]
    have h1le : (1 : ℝ) ≤ 2 * g :=
      rtr (mul_one_div_cancel r2ne0).symm.le (rmul_l hgLo r0le2)
    refine rtr (rdiv_le_self (rsq_nn _) h1le) ?_
    rw [← sq_abs]; exact rpow_le (rabs_nn _) hgErr 2
  have h1 : |((numerical64 (Portable.sqrtStep mantissa guess) : ℝ)) - (g + m / g) * (1 / 2)| ≤
      (2 : ℝ) ^ (-35 : Int) := by
    have h := hMul.2
    rw [r_mul_zero, r_mul_zero, r_add_zero, r_zero_add, rabs_of_nn hHalf0] at h
    exact rtr h hc10
  refine ⟨hMul.1, ?_⟩
  rw [r_add_comm]; exact abs_tri h1 hQuad
private theorem c_heron :
    (-(1 / 2 : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) - 2) ∧ (((3 / 2 : ℚ) : ℝ) - 1 ≤ 1 / 2) ∧
    ((1 / 3 : ℝ) ≤ 1 / 2) ∧ ((1 / 2 : ℝ) ^ 2 + (2 : ℝ) ^ (-35 : Int) ≤ 1 / 3) ∧
    ((2 : ℝ) ^ (-3 : Int) ≤ 1 / 2) ∧
    ((1 / 3 : ℝ) ^ 2 + (2 : ℝ) ^ (-35 : Int) ≤ (2 : ℝ) ^ (-3 : Int)) ∧
    ((2 : ℝ) ^ (2 : Int) = 4) ∧ ((2 : ℝ) ^ (-33 : Int) ≤ 1 / 1000) ∧
    ((1 / 2 : ℝ) ≤ 1 - 1 / 1000) ∧ ((2 : ℝ) + 1 / 1000 ≤ 3) := by norm_num
private theorem heron_pow2_step (k m : Int) (hk : decide (-17 ≤ k) = true := by rfl)
    (hm : 2 * k + 1 = m := by rfl) :
    ((2 : ℝ) ^ k) ^ 2 + (2 : ℝ) ^ (-35 : Int) ≤ (2 : ℝ) ^ m := by
  have hk' : -17 ≤ k := of_decide_eq_true hk
  have h1 : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by
    rw [r_sq, ← r2zpow_add, ← two_mul]
  have h2 : (2 : ℝ) ^ (-35 : Int) ≤ (2 : ℝ) ^ (2 * k) := r2zpow_mono (by omega)
  have h3 : (2 : ℝ) ^ (2 * k) + (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ m := by
    rw [← hm, ← two_mul, Int.add_comm (2 * k) 1, r2zpow_add, zpow_one]
  rw [h1, ← h3]; exact radd (rle_rfl _) h2
private theorem heron6_error (mantissa : Binary64) (m : ℝ) (hmFin : mantissa.Finite)
    (hmEq : ((numerical64 mantissa : ℝ)) = m) (hmLo : 1 ≤ m) (hmHi : m ≤ 4) :
    let y0 : Binary64 := ⟨0x3ff8000000000000⟩
    let y6 := Portable.sqrtStep mantissa (Portable.sqrtStep mantissa (Portable.sqrtStep mantissa
      (Portable.sqrtStep mantissa (Portable.sqrtStep mantissa (Portable.sqrtStep mantissa y0)))))
    y6.Finite ∧ |((numerical64 y6 : ℝ)) - Real.sqrt m| ≤ (2 : ℝ) ^ (-33 : Int) := by
  obtain ⟨h0a, h0b, h1a, h1b, h2a, h2b, _, _, _, _⟩ := c_heron
  have hy0V : numerical64 ⟨0x3ff8000000000000⟩ = 3 / 2 :=
    b64q _ 1 6755399441055744 (-52) rfl c_float_vals.2.2.2.2.2.2.2.2.2.1
  have hsLo : 1 ≤ Real.sqrt m := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hmLo
  have hsHi : Real.sqrt m ≤ 2 := sqrt_le_two hmHi
  have step : ∀ {g : Binary64} {ε : ℝ}, g.Finite → ε ≤ 1 / 2 →
      |((numerical64 g : ℝ)) - Real.sqrt m| ≤ ε →
      (Portable.sqrtStep mantissa g).Finite ∧
        |((numerical64 (Portable.sqrtStep mantissa g) : ℝ)) - Real.sqrt m| ≤
          ε ^ 2 + (2 : ℝ) ^ (-35 : Int) := fun {g ε} hg hε h =>
    sqrtStep_contract' mantissa g m (Real.sqrt m) ε hmFin hg hmEq rfl hmLo hmHi hε h
  have h1 := step (b64_fin_of_ble ⟨0x3ff8000000000000⟩) (rle_rfl _) (by
    rw [hy0V, rabs_le_iff]; exact ⟨rtr h0a (rsub_l hsHi _), rtr (rsub_l hsLo _) h0b⟩)
  have h2 := step h1.1 h1a (rtr h1.2 h1b)
  have h3 := step h2.1 h2a (rtr h2.2 h2b)
  have h4 := step h3.1 (rtr (r2zpow_mono (b := -3) int_le) h2a)
    (rtr h3.2 (heron_pow2_step (-3) (-5)))
  have h5 := step h4.1 (rtr (r2zpow_mono (b := -3) int_le) h2a)
    (rtr h4.2 (heron_pow2_step (-5) (-9)))
  have h6 := step h5.1 (rtr (r2zpow_mono (b := -3) int_le) h2a)
    (rtr h5.2 (heron_pow2_step (-9) (-17)))
  exact ⟨h6.1, rtr h6.2 (heron_pow2_step (-17) (-33))⟩
private theorem normal_word_lt_pow63 {ev frac : Nat} (he : ev < 2047) (hf : frac < 2 ^ 52) :
    ev * 2 ^ 52 + frac < 2 ^ 63 ∧ ev * 2 ^ 52 + frac < 0x7ff0000000000000 ∧
      (ev * 2 ^ 52 + frac) / 2 ^ 63 % 2 = 0 := by omega
private theorem b64_pos_normal_real (z : Binary64) (ev frac : Nat) (hzF : z.Finite)
    (hfracLt : frac < 2 ^ 52) (he1 : 1 ≤ ev) (he2 : ev < 2047)
    (hzb : z.bits.toNat = ev * 2 ^ 52 + frac) :
    ((numerical64 z : ℝ)) = ((2 ^ 52 + frac : Nat) : ℝ) * (2 : ℝ) ^ ((ev : Int) - 1075) := by
  have hb := normal_word_lt_pow63 he2 hfracLt
  have hzs : unpackSign (spec := Format.binary64) z.bits.toBitVec = 0#1 := by
    apply BitVec.eq_of_toNat_eq; change (z.bits.toNat >>> 63) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow, hzb]; exact hb.2.2
  have hzm : z.magnitude = ev * 2 ^ 52 + frac := by
    change z.bits.toNat &&& (2 ^ 63 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, hzb, Nat.mod_eq_of_lt hb.1]
  have hq := numerical64_fieldUnits z hzF
  rw [hzs, signOfBitVec0, hzm, fieldUnits_fields 52 ev frac hfracLt,
    ite_eq_right (Nat.ne_of_gt he1)] at hq
  simp only [signCoefficient, one_mul] at hq
  rw [hq, rc_mul, rc_nat, rc_zpow, Rat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    r_mul_assoc, ← zpow_natCast (2 : ℝ) (ev - 1), ← r2zpow_add]
  congr 2; omega
private theorem sqrt_range_nat_bounds {bits ev frac : Nat}
    (hlo : 0x3370000000000000 ≤ bits) (hhi : bits ≤ 0x4c70000000000000)
    (hd : bits = ev * 2 ^ 52 + frac) (hf : frac < 2 ^ 52) :
    823 ≤ ev ∧ ev ≤ 1223 ∧ bits < 2 ^ 63 ∧ bits < 0x7ff0000000000000 := by omega
private theorem sqrt_qexp_arith {ev : Nat} (h1 : 823 ≤ ev) (h2 : ev ≤ 1223) :
    let q : Int := ((ev + 1023) / 2 : Nat) - 1023;
    -500 ≤ q ∧ q ≤ 500 ∧ -1022 ≤ q ∧ q ≤ 1023 ∧
      (q + 1023).toNat = (ev + 1023) / 2 ∧ (ev + 1023) / 2 * 2 ^ 52 < 2 ^ 64 ∧
      ev + 1023 < 2 ^ 64 ∧
      (ev % 2 = 0 → ((ev : Int) - 1075) = ((1024 : Int) - 1075) + (q + q)) ∧
      (ev % 2 ≠ 0 → ((ev : Int) - 1075) = ((1023 : Int) - 1075) + (q + q)) := by
  dsimp only; omega
private theorem sqrtWide_scale_word (expBiased : UInt64)
    (h1 : 823 ≤ expBiased.toNat) (h2 : expBiased.toNat ≤ 1223) :
    (⟨((expBiased + 1023) >>> 1) <<< 52⟩ : Binary64) =
      Portable.powerOfTwo (((expBiased.toNat + 1023) / 2 : Nat) - 1023) := by
  have ha := sqrt_qexp_arith h1 h2; dsimp only at ha
  set qExp : Int := ((expBiased.toNat + 1023) / 2 : Nat) - 1023
  apply congrArg Binary64.mk; apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change (((expBiased + 1023) >>> 1) <<< 52).toNat = (Portable.powerOfTwo qExp).bits.toNat
  rw [powerOfTwo_word qExp ha.2.2.1 ha.2.2.2.1, UInt64.toNat_shiftLeft,
    show (52 : UInt64).toNat % 64 = 52 from rfl, Nat.shiftLeft_eq]
  have hAdd : ((expBiased + 1023) >>> 1).toNat = (expBiased.toNat + 1023) / 2 := by
    change ((expBiased.toNat + 1023) % 2 ^ 64) >>> 1 = _
    rw [Nat.mod_eq_of_lt ha.2.2.2.2.2.2.1, Nat.shiftRight_eq_div_pow]
  rw [hAdd, ha.2.2.2.2.1, Nat.mod_eq_of_lt ha.2.2.2.2.2.1]
theorem sqrtWide_normal_error (x : Binary64) (hfin : x.Finite)
    (hlo : (2 : ℝ) ^ (-200 : Int) ≤ ((numerical64 x : ℝ))) (hhi : ((numerical64 x : ℝ)) ≤
      (2 : ℝ) ^ (200 : Int)) :
    (sqrtWide x).Finite ∧ 0 < numerical64 (sqrtWide x) ∧
      |((numerical64 (sqrtWide x) : ℝ)) - Real.sqrt ((numerical64 x : ℝ))| ≤
        (2 : ℝ) ^ (-33 : Int) * Real.sqrt ((numerical64 x : ℝ)) := by
  obtain ⟨_, _, _, _, _, _, h2sq, h33_1000, hHalfLo, h3Hi⟩ := c_heron
  have hxPosQ : 0 < numerical64 x := rc_pos.mp (rtr_lt (r2zpow_pos _) hlo)
  have hloV : numerical64 ⟨0x3370000000000000⟩ = (2 : ℚ) ^ (-200 : Int) :=
    b64_pow2_eq ⟨0x3370000000000000⟩ (-200) rfl
  have hhiV : numerical64 ⟨0x4c70000000000000⟩ = (2 : ℚ) ^ (200 : Int) :=
    b64_pow2_eq ⟨0x4c70000000000000⟩ 200 rfl
  have hxBits := bits_in_range x ⟨0x3370000000000000⟩ ⟨0x4c70000000000000⟩ hfin
    (b64_fin_of_ble _) (b64_fin_of_ble _) (int_le (a := 1))
    (real_le_rat (by rw [hloV, rc_zpow, Rat.cast_ofNat]; exact hlo))
    (real_le_rat (by rw [hhiV, rc_zpow, Rat.cast_ofNat]; exact hhi))
  have hxBnd : 0x3370000000000000 ≤ x.bits.toNat ∧ x.bits.toNat ≤ 0x4c70000000000000 :=
    ⟨Int.ofNat_le.mp hxBits.1, Int.ofNat_le.mp hxBits.2⟩
  let expBiased : UInt64 := (x.bits >>> 52) &&& 0x7ff
  let frac64 : Nat := (x.bits &&& (0xfffffffffffff : UInt64)).toNat
  have hfracLt : frac64 < 2 ^ 52 := Conversion.fraction64_bound x.bits
  have hlt63 : x.bits.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt hxBnd.2 nat_lt
  have hmag : x.magnitude = x.bits.toNat := by
    change x.bits.toNat &&& (2 ^ 63 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt63]
  have hdecomp : x.bits.toNat = expBiased.toNat * 2 ^ 52 + frac64 := by
    rw [← hmag]; exact Conversion.fields64_decomposition x
  have hRange := sqrt_range_nat_bounds hxBnd.1 hxBnd.2 hdecomp hfracLt
  have hQA := sqrt_qexp_arith hRange.1 hRange.2.1; dsimp only at hQA
  have hSqrtEq : sqrtWide x = sqrtWideNormal x.bits := by
    unfold sqrtWide
    have hNotNeg : x.less zero64 = false :=
      b64_less_false hfin (b64_fin_of_ble zero64) zero64_val (not_lt.mpr (le_of_lt hxPosQ))
    have hNotInf : ((x.bits &&& 0x7fffffffffffffff) == 0x7ff0000000000000) = false :=
      beq_eq_false_iff_ne.mpr fun hInf =>
        Nat.ne_of_lt hRange.2.2.2 (by rw [← hmag]; exact congrArg UInt64.toNat hInf)
    have hNotSub : (expBiased == 0) = false :=
      beq_eq_false_iff_ne.mpr fun h0 =>
        Nat.not_lt.mpr hRange.1 (by rw [congrArg UInt64.toNat h0]; exact nat_lt)
    simp only [binary64_finite_not_nan x hfin, hNotNeg, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, pos_not_zero64 x hfin hxPosQ, hNotInf]
    change (if expBiased == 0 then _ else sqrtWideNormal x.bits) = _; rw [hNotSub]; rfl
  rw [hSqrtEq]; unfold sqrtWideNormal
  let oddExp : Bool := (expBiased &&& 1) == 0
  let mantissaExp : UInt64 := if oddExp then 1024 else 1023
  let mantissa : Binary64 := ⟨(x.bits &&& (0xfffffffffffff : UInt64)) ||| (mantissaExp <<< 52)⟩
  let qExp : Int := ((expBiased.toNat + 1023) / 2 : Nat) - 1023
  have hoddIff : oddExp = true ↔ expBiased.toNat % 2 = 0 := by
    dsimp only [oddExp]; rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and]
    change expBiased.toNat &&& 1 = 0 ↔ _; rw [Nat.and_one_is_mod]
  have hmExpVal : mantissaExp.toNat = if oddExp then 1024 else 1023 := by
    dsimp only [mantissaExp]; cases oddExp <;> rfl
  have hmExpB : 1023 ≤ mantissaExp.toNat ∧ mantissaExp.toNat ≤ 1024 := by
    rw [hmExpVal]; cases oddExp
    · exact ⟨Nat.le_refl _, Nat.le_succ _⟩
    · exact ⟨Nat.le_succ _, Nat.le_refl _⟩
  have hmExpLt2047 : mantissaExp.toNat < 2047 := Nat.lt_of_le_of_lt hmExpB.2 nat_lt
  have hmBits : mantissa.bits.toNat = mantissaExp.toNat * 2 ^ 52 + frac64 := by
    have hw := Conversion.wideFields_exact mantissaExp
      (x.bits &&& 0xfffffffffffff) (Nat.lt_of_le_of_lt hmExpB.2 nat_lt) hfracLt
    rw [UInt64.or_comm] at hw; exact hw
  have hmFin : mantissa.Finite := by
    change mantissa.bits.toNat &&& (2 ^ 63 - 1) < 0x7ff0000000000000
    refine Nat.lt_of_le_of_lt Nat.and_le_left ?_
    rw [hmBits]; exact (normal_word_lt_pow63 hmExpLt2047 hfracLt).2.1
  have hmNumR := b64_pos_normal_real mantissa mantissaExp.toNat frac64 hmFin hfracLt
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hmExpB.1) hmExpLt2047 hmBits
  have hxNumR := b64_pos_normal_real x expBiased.toNat frac64 hfin hfracLt
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hRange.1)
    (Nat.lt_of_le_of_lt hRange.2.1 nat_lt) hdecomp
  have hmLo : (1 : ℝ) ≤ ((numerical64 mantissa : ℝ)) := by
    have h1Eq : (1 : ℝ) = ((2 ^ 52 : Nat) : ℝ) * (2 : ℝ) ^ (-52 : Int) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← r2zpow_add]; rfl
    have hExpGe : (-52 : Int) ≤ (mantissaExp.toNat : Int) - 1075 := by
      rw [hmExpVal]; cases oddExp <;> exact int_le
    rw [hmNumR, h1Eq]
    exact rmul (Nat.cast_le.mpr (Nat.le_add_right (2 ^ 52) frac64))
      (r2zpow_mono hExpGe) (r2zpow_nn _) (Nat.cast_nonneg _)
  have hmHi : ((numerical64 mantissa : ℝ)) ≤ 4 := by
    have h4Eq : (4 : ℝ) = ((2 ^ 53 : Nat) : ℝ) * (2 : ℝ) ^ (-51 : Int) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← r2zpow_add]; exact h2sq.symm
    have hExpLe : (mantissaExp.toNat : Int) - 1075 ≤ -51 := by
      rw [hmExpVal]; cases oddExp <;> exact int_le
    rw [hmNumR, h4Eq]
    exact rmul (Nat.cast_le.mpr (Nat.le_of_lt (Nat.add_lt_add_left hfracLt (2 ^ 52))))
      (r2zpow_mono hExpLe) (r2zpow_nn _) (Nat.cast_nonneg _)
  have hxFactor : ((numerical64 x : ℝ)) = ((numerical64 mantissa : ℝ)) * ((2 : ℝ) ^ qExp) ^ 2 := by
    rw [hxNumR, hmNumR, r_mul_assoc, r_sq, ← r2zpow_add, ← r2zpow_add]
    congr 2; rw [hmExpVal]; cases ho : oddExp
    · exact hQA.2.2.2.2.2.2.2.2 fun he => Bool.noConfusion (ho.symm.trans (hoddIff.mpr he))
    · exact hQA.2.2.2.2.2.2.2.1 (hoddIff.mp ho)
  have hHeron := heron6_error mantissa ((numerical64 mantissa : ℝ)) hmFin rfl hmLo hmHi
  let y6 : Binary64 := Portable.sqrtStep mantissa (Portable.sqrtStep mantissa
    (Portable.sqrtStep mantissa (Portable.sqrtStep mantissa (Portable.sqrtStep mantissa
      (Portable.sqrtStep mantissa ⟨0x3ff8000000000000⟩)))))
  have hsLo : 1 ≤ Real.sqrt ((numerical64 mantissa : ℝ)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hmLo
  have hsHi : Real.sqrt ((numerical64 mantissa : ℝ)) ≤ 2 := sqrt_le_two hmHi; dsimp only at hHeron
  have hHeronN : |((numerical64 y6 : ℝ)) - Real.sqrt ((numerical64 mantissa : ℝ))| ≤ 1 / 1000 :=
    rtr hHeron.2 h33_1000
  have hy6Lo : (1 / 2 : ℝ) ≤ ((numerical64 y6 : ℝ)) :=
    rtr hHalfLo (rtr (rsub_r hsLo _) (sub_le_of_abs_sub_le hHeronN))
  have hy6Hi : ((numerical64 y6 : ℝ)) ≤ 3 :=
    rtr (le_add_of_abs_sub_le hHeronN) (rtr (radd hsHi (rle_rfl _)) h3Hi)
  have h3V : numerical64 ⟨0x4008000000000000⟩ = 3 :=
    b64q ⟨0x4008000000000000⟩ 1 6755399441055744 (-51) rfl c_float_vals.2.2.2.2.2.2.2.2.2.2.1
  have hyB := bits_in_range y6 half64 ⟨0x4008000000000000⟩ hHeron.1
    (b64_fin_of_ble half64) (b64_fin_of_ble _) (int_le (a := 1))
    (real_le_rat (by rw [half64_r]; exact hy6Lo))
    (real_le_rat (by rw [h3V, Rat.cast_ofNat]; exact hy6Hi))
  have hyBn : 0x3fe0000000000000 ≤ y6.bits.toNat ∧ y6.bits.toNat ≤ 0x4008000000000000 :=
    ⟨Int.ofNat_le.mp hyB.1, Int.ofNat_le.mp hyB.2⟩
  dsimp only; rw [sqrtWide_scale_word expBiased hRange.1 hRange.2.1]
  have hSc := scale_unit_exact y6 qExp hyBn.1 hyBn.2 hQA.1 hQA.2.1
  refine ⟨hSc.1, by
    rw [hSc.2]; exact mul_pos (rc_pos.mp (rtr_lt (rdiv_pos r0lt1 r0lt2) hy6Lo)) (q2zpow_pos _), ?_⟩
  have h2p : (0 : ℝ) < (2 : ℝ) ^ qExp := r2zpow_pos qExp
  rw [show ((numerical64 (y6.mul (Portable.powerOfTwo qExp)) : ℝ)) =
      ((numerical64 y6 : ℝ)) * (2 : ℝ) ^ qExp by rw [hSc.2, rc_mul, rc_zpow, Rat.cast_ofNat],
    show Real.sqrt ((numerical64 x : ℝ)) =
      Real.sqrt ((numerical64 mantissa : ℝ)) * (2 : ℝ) ^ qExp by
      rw [hxFactor, Real.sqrt_mul (rtr r0le1 hmLo), Real.sqrt_sq (rlt_le h2p)],
    ← r_sub_mul, rabs_mul, rabs_of_pos h2p, ← r_mul_assoc]
  have hSc33 : (2 : ℝ) ^ (-33 : Int) ≤
      (2 : ℝ) ^ (-33 : Int) * Real.sqrt ((numerical64 mantissa : ℝ)) := by
    have h := rmul_l hsLo (r2zpow_nn (-33 : Int)); rwa [r_mul_one] at h
  exact rmul_r (rtr hHeron.2 hSc33) (rlt_le h2p)
private noncomputable def cosExactR : List ℝ :=
  [1 / 20922789888000, -(1 / 87178291200), 1 / 479001600, -(1 / 3628800),
   1 / 40320, -(1 / 720), 1 / 24, -(1 / 2)]
private noncomputable def sinExactR : List ℝ :=
  [-(1 / 1307674368000), 1 / 6227020800, -(1 / 39916800), 1 / 362880,
   -(1 / 5040), 1 / 120, -(1 / 6)]
private theorem cos_forall₂ :
    List.Forall₂ (fun (c : Binary64) (r : ℝ) =>
      c.Finite ∧ |((numerical64 c : ℝ))| ≤ (1 / 2 : ℝ) ∧
        |((numerical64 c : ℝ)) - r| ≤ (2 : ℝ) ^ (-53 : Int))
      cosPolyCoeffs cosExactR := by
  have hC : ((1 : Nat) : ℝ) / ((2 : Nat) : ℝ) = (1 / 2 : ℝ) := by
    rw [Nat.cast_one, Nat.cast_ofNat]
  exact
    List.Forall₂.cons
      (hex_coeff_pos_ok 7573384136472607 97 20922789888000 1 2 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons
      (hex_coeff_neg_ok 7100047627943069 89 87178291200 1 2 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons
      (hex_coeff_pos_ok 5047690110490776 81 479001600 1 2 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons
      (hex_coeff_neg_ok 5205430426443612 74 3628800 1 2 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons
      (hex_coeff_pos_ok 7320136537186330 68 40320 1 2 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons
      (hex_coeff_neg_ok 6405119470038039 62 720 1 2 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons
      (hex_coeff_pos_ok 6004799503160661 57 24 1 2 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons
      (hex_coeff_neg_ok 4503599627370496 53 2 1 2 hC rfl rfl rfl rfl rfl rfl)
    List.Forall₂.nil)))))))
private theorem sin_forall₂ :
    List.Forall₂ (fun (c : Binary64) (r : ℝ) =>
      c.Finite ∧ |((numerical64 c : ℝ))| ≤ (1 / 2 : ℝ) ∧
        |((numerical64 c : ℝ)) - r| ≤ (2 : ℝ) ^ (-53 : Int))
      sinPolyCoeffs sinExactR := by
  have hC : ((1 : Nat) : ℝ) / ((2 : Nat) : ℝ) = (1 / 2 : ℝ) := by
    rw [Nat.cast_one, Nat.cast_ofNat]
  exact
    List.Forall₂.cons
      (hex_coeff_neg_ok 7573384136472607 93 1307674368000 1 2 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons
      (hex_coeff_pos_ok 6212541674450185 85 6227020800 1 2 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons
      (hex_coeff_neg_ok 7571535165736164 78 39916800 1 2 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons
      (hex_coeff_pos_ok 6506788033054516 71 362880 1 2 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons
      (hex_coeff_neg_ok 7320136537186330 65 5040 1 2 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons
      (hex_coeff_pos_ok 4803839602528529 59 120 1 2 hC rfl rfl rfl rfl rfl rfl)
    (List.Forall₂.cons
      (hex_coeff_neg_ok 6004799503160661 55 6 1 2 hC rfl rfl rfl rfl rfl rfl)
    List.Forall₂.nil))))))
private noncomputable def trigRem : Nat → ℝ → ℝ
  | 0, x => 1 - Real.cos x
  | 1, x => x - Real.sin x
  | n + 2, x => x ^ (n + 2) / ((n + 2).factorial : ℝ) - trigRem n x
private theorem trigRem_props : ∀ n : Nat,
    trigRem n 0 = 0 ∧
    (∀ x, HasDerivAt (trigRem (n + 1)) (trigRem n x) x) ∧
    (∀ x, 0 ≤ x → 0 ≤ trigRem n x)
  | 0 =>
    have h0 : trigRem 0 0 = 0 := by unfold trigRem; rw [Real.cos_zero, r_sub_self]
    have hd1 : ∀ x, HasDerivAt (trigRem 1) (trigRem 0 x) x := fun x =>
      (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)
    ⟨h0, hd1, fun x _ => sub_nonneg.mpr (Real.cos_le_one x)⟩
  | 1 =>
    have h0 : trigRem 1 0 = 0 := by unfold trigRem; rw [Real.sin_zero, sub_zero]
    have hd0 : ∀ x, HasDerivAt (trigRem 0) (Real.sin x) x := fun x =>
      hasDerivAt_eq ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x))
        (by rw [zero_sub, r_neg_neg])
    have hd2 : ∀ x, HasDerivAt (trigRem 2) (trigRem 1 x) x := fun x =>
      hasDerivAt_eq ((hasDerivAt_pow_div_fac 1 x).sub (hd0 x))
        (by unfold trigRem; rw [pow_one, Nat.factorial_one, Nat.cast_one, div_one])
    ⟨h0, hd2, nonneg_of_deriv_nonneg (by rw [h0])
      (trigRem_props 0).2.1 (trigRem_props 0).2.2⟩
  | n + 2 =>
    let ⟨hzN, hdN1, _⟩ := trigRem_props n
    let ⟨_, hdN2, hnnN1⟩ := trigRem_props (n + 1)
    have hz : trigRem (n + 2) 0 = 0 := by
      unfold trigRem; rw [zero_pow (Nat.succ_ne_zero _), zero_div, hzN, sub_zero]
    ⟨hz, fun x => (hasDerivAt_pow_div_fac (n + 2) x).sub (hdN1 x),
      nonneg_of_deriv_nonneg (by rw [hz]) hdN2 hnnN1⟩
private theorem c_trig_tay :
    ((79 / 100 : ℝ) ≤ 1) ∧
    ((0 : ℝ) ≤ 6402373705728000) ∧ ((1 : ℝ) / 6402373705728000 ≤ 1 / 100000000000000) ∧
    ((0 : ℝ) ≤ 355687428096000) ∧ ((1 : ℝ) / 355687428096000 ≤ 1 / 100000000000000) := by
  norm_num
private theorem trig_taylor_bounds (r : ℝ) (hr : |r| ≤ 79 / 100) :
    |(1 + r ^ 2 * evalHorner (r ^ 2) 0 cosExactR) - Real.cos r| ≤ 1 / 100000000000000 ∧
    |(r + r * (r ^ 2 * evalHorner (r ^ 2) 0 sinExactR)) - Real.sin r| ≤ 1 / 100000000000000 := by
  obtain ⟨ht1, ht2, ht3, ht4, ht5⟩ := c_trig_tay
  have hNN : ∀ x : ℝ, 0 ≤ x → x ≤ 79 / 100 →
      |(1 + x ^ 2 * evalHorner (x ^ 2) 0 cosExactR) - Real.cos x| ≤ 1 / 100000000000000 ∧
      |(x + x * (x ^ 2 * evalHorner (x ^ 2) 0 sinExactR)) - Real.sin x| ≤ 1 / 100000000000000 := by
    intro x hx0 hx
    have hc16 := (trigRem_props 16).2.2 x hx0
    have hc18 := sub_nonneg.mp ((trigRem_props 18).2.2 x hx0)
    have hs15 := (trigRem_props 15).2.2 x hx0
    have hs17 := sub_nonneg.mp ((trigRem_props 17).2.2 x hx0)
    have hCosId : (1 + x ^ 2 * evalHorner (x ^ 2) 0 cosExactR) - Real.cos x = trigRem 16 x := by
      dsimp only [trigRem, evalHorner, cosExactR, List.foldl_cons, List.foldl_nil]
      rw [r_fac_ofNat 16 20922789888000, r_fac_ofNat 14 87178291200, r_fac_ofNat 12 479001600,
        r_fac_ofNat 10 3628800, r_fac_ofNat 8 40320, r_fac_ofNat 6 720, r_fac_ofNat 4 24,
        r_fac_ofNat 2 2]
      ring
    have hSinId : Real.sin x - (x + x * (x ^ 2 * evalHorner (x ^ 2) 0 sinExactR)) =
        trigRem 15 x := by
      dsimp only [trigRem, evalHorner, sinExactR, List.foldl_cons, List.foldl_nil]
      rw [r_fac_ofNat 15 1307674368000, r_fac_ofNat 13 6227020800, r_fac_ofNat 11 39916800,
        r_fac_ofNat 9 362880, r_fac_ofNat 7 5040, r_fac_ofNat 5 120, r_fac_ofNat 3 6]
      ring
    have hx1 : x ≤ 1 := rtr hx ht1
    rw [r_fac_ofNat 18 6402373705728000] at hc18
    rw [r_fac_ofNat 17 355687428096000] at hs17
    refine ⟨?_, ?_⟩
    · rw [hCosId, rabs_of_nn hc16]
      exact rtr hc18 (rtr (rdiv_le_r (pow_le_one₀ hx0 hx1) ht2) ht3)
    · rw [rabs_sub_comm, hSinId, rabs_of_nn hs15]
      exact rtr hs17 (rtr (rdiv_le_r (pow_le_one₀ hx0 hx1) ht4) ht5)
  rcases le_total 0 r with hr0 | hr0
  · exact hNN r hr0 (by rw [← rabs_of_nn hr0]; exact hr)
  · have h := hNN (-r) (rneg_nn hr0) (by rw [← rabs_of_np hr0]; exact hr)
    rw [neg_sq, Real.cos_neg, Real.sin_neg, neg_mul, ← neg_add, r_neg_sub_neg] at h
    exact ⟨h.1, by rw [rabs_sub_comm]; exact h.2⟩
private theorem c_trig_red :
    ((79 / 100 : ℝ) * (79 / 100) ≤ 625 / 1000) ∧ ((625 / 1000 : ℝ) ≤ 63 / 100) ∧
    ((625 / 1000 : ℝ) ≤ 65536) ∧ ((625 / 1000 : ℝ) + 1 / 137438953472 ≤ 63 / 100) ∧
    ((2 : ℝ) ^ (-37 : Int) ≤ 1 / 137438953472) ∧
    ((2 : ℝ) * (1 / 137438953472) + 1 / 137438953472 + 1 / 137438953472 + 1 / 137438953472 ≤
      5 / 137438953472) ∧
    ((0 : ℝ) ≤ 1 - 63 / 100) ∧ ((0 : ℝ) < 1 - 63 / 100) ∧
    ((5 / 137438953472 : ℝ) ≤ (1 / 10000000000 : ℝ) * (1 - 63 / 100)) ∧
    ((63 / 100 : ℝ) < 1) ∧ ((0 : ℝ) ≤ (2 : ℝ) ^ (-53 : Int)) ∧
    ((2 : ℝ) * (63 / 100) ≤ (2 : ℝ) ^ (1 : Int)) ∧
    ((2 : ℝ) * (63 / 100) + (2 : ℝ) ^ ((1 : Int) - 52) / 2 + 1 / 2 ≤ (2 : ℝ) ^ (1 : Int)) ∧
    ((2 : ℝ) * (63 / 100) + 1 / 2 + (2 : ℝ) ^ ((1 : Int) - 52) / 2 +
      (2 : ℝ) ^ ((1 : Int) - 52) / 2 ≤ 2) := by norm_num
private theorem c_trig_red2 :
    ((63 / 100 : ℝ) * 2 ≤ 65536) ∧ ((2 : ℝ) + 1 / 10000000000 ≤ 21 / 10) ∧
    ((0 : ℝ) ≤ (1 / 10000000000 : ℝ)) ∧ ((0 : ℝ) ≤ (1 / 137438953472 : ℝ)) ∧
    ((63 / 100 : ℝ) * (1 / 10000000000) + (21 / 10 : ℝ) * (1 / 137438953472) +
      (1 / 137438953472 : ℝ) * (1 / 10000000000) + 1 / 137438953472 ≤ 9 / 100000000000) ∧
    ((63 / 100 : ℝ) * (21 / 10) ≤ 2) ∧ ((2 : ℝ) + 9 / 100000000000 ≤ 3) ∧
    ((1 : ℝ) + 3 ≤ 65536) ∧ ((79 / 100 : ℝ) * 3 ≤ 65536) ∧
    ((0 : ℝ) ≤ (9 / 100000000000 : ℝ)) ∧
    ((79 / 100 : ℝ) * (9 / 100000000000) + 1 / 137438953472 ≤ 9 / 100000000000) ∧
    ((79 / 100 : ℝ) * 2 ≤ 2) ∧ ((79 / 100 : ℝ) + 3 ≤ 65536) ∧
    (((0 : ℝ) + 9 / 100000000000 + 1 / 137438953472) + 1 / 100000000000000 ≤
      1 / 10000000000) := by norm_num
private theorem trigReduced_error (r : Binary64) (hrFin : r.Finite) (hrBd : |((numerical64 r : ℝ))|
  ≤ 79 / 100) :
    (cosReduced r).Finite ∧ (sinReduced r).Finite ∧
      |((numerical64 (cosReduced r) : ℝ)) - Real.cos ((numerical64 r : ℝ))| ≤ 1 / 10000000000 ∧
      |((numerical64 (sinReduced r) : ℝ)) - Real.sin ((numerical64 r : ℝ))| ≤ 1 / 10000000000 := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14⟩ := c_trig_red
  obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12, hd13, hd14⟩ := c_trig_red2
  let rr : ℝ := ((numerical64 r : ℝ))
  have hr2Le625 : |rr * rr| ≤ 625 / 1000 := rtr (abs_mul_le hrBd hrBd) hc1
  have hr2Bd : |rr ^ 2| ≤ 63 / 100 := by rw [r_sq]; exact rtr hr2Le625 hc2
  have huMul := b64_mul_self r r hrFin hrFin (rtr hr2Le625 hc3)
  let u : Binary64 := r.mul r
  have huBd : |((numerical64 u : ℝ))| ≤ 63 / 100 := rtr (abs_le_of_sub_le huMul.2 hr2Le625) hc4
  have hHornerErrBd : ((2 : ℝ) * (1 / 137438953472) + (2 : ℝ) ^ (-53 : Int) +
      (2 : ℝ) ^ ((1 : Int) - 52) / 2 + (2 : ℝ) ^ ((1 : Int) - 52) / 2) / (1 - 63 / 100) ≤
      1 / 10000000000 := by
    have hZ53 : (2 : ℝ) ^ (-53 : Int) ≤ 1 / 137438953472 :=
      rtr (r2zpow_mono (int_le (b := -37))) hc5
    have hZ52 : (2 : ℝ) ^ ((1 : Int) - 52) / 2 ≤ 1 / 137438953472 := by
      rw [div_eq_mul_inv, ← zpow_neg_one, ← r2zpow_add]
      exact rtr (r2zpow_mono (int_le (b := -37))) hc5
    have hNum : (2 : ℝ) * (1 / 137438953472) + (2 : ℝ) ^ (-53 : Int) +
        (2 : ℝ) ^ ((1 : Int) - 52) / 2 + (2 : ℝ) ^ ((1 : Int) - 52) / 2 ≤ 5 / 137438953472 :=
      rtr (radd (radd (radd (rle_rfl _) hZ53) hZ52) hZ52) hc6
    exact rtr (rdiv_le_r hNum hc7) ((rdiv_le_iff hc8).mpr hc9)
  have huMulSq : |((numerical64 u : ℝ)) - rr ^ 2| ≤ 1 / 137438953472 := by
    rw [r_sq]; exact huMul.2
  have hTail : ∀ (cs : List Binary64) (es : List ℝ),
      List.Forall₂ (fun (c : Binary64) (v : ℝ) =>
        c.Finite ∧ |((numerical64 c : ℝ))| ≤ (1 / 2 : ℝ) ∧
          |((numerical64 c : ℝ)) - v| ≤ (2 : ℝ) ^ (-53 : Int)) cs es →
      (u.mul (Binary64.hornerFrom u ⟨0⟩ cs)).Finite ∧
        |rr ^ 2 * evalHorner (rr ^ 2) 0 es| ≤ 2 ∧
        |((numerical64 (u.mul (Binary64.hornerFrom u ⟨0⟩ cs)) : ℝ)) -
          rr ^ 2 * evalHorner (rr ^ 2) 0 es| ≤ 9 / 100000000000 := by
    intro cs es hF
    have hH := hornerFrom_error u (rr ^ 2) cs es (63 / 100) 2 (1 / 2) (1 / 137438953472)
      ((2 : ℝ) ^ (-53 : Int)) 1 1 huMul.1 hc10 r0le2 hc11 huBd hr2Bd
      huMulSq int_le int_le int_le int_le hc12 hc13 hc14 hF
    have hHErr : |((numerical64 (Binary64.hornerFrom u ⟨0⟩ cs) : ℝ)) -
        evalHorner (rr ^ 2) 0 es| ≤ 1 / 10000000000 := rtr hH.2.2 hHornerErrBd
    have hP := b64_mul_err u (Binary64.hornerFrom u ⟨0⟩ cs) huMul.1 hH.1 (rr ^ 2)
      (evalHorner (rr ^ 2) 0 es) (1 / 137438953472) (1 / 10000000000)
      huMulSq hHErr (rtr (abs_mul_le huBd hH.2.1) hd1)
    have hEV : |evalHorner (rr ^ 2) 0 es| ≤ 21 / 10 := by
      have hHErr' : |evalHorner (rr ^ 2) 0 es -
          ((numerical64 (Binary64.hornerFrom u ⟨0⟩ cs) : ℝ))| ≤ 1 / 10000000000 := by
        rw [rabs_sub_comm]; exact hHErr
      exact rtr (abs_le_of_sub_le hHErr' hH.2.1) hd2
    have hPErr : |((numerical64 (u.mul (Binary64.hornerFrom u ⟨0⟩ cs)) : ℝ)) -
        rr ^ 2 * evalHorner (rr ^ 2) 0 es| ≤ 9 / 100000000000 :=
      rtr hP.2 (rtr (radd (radd (radd (rmul_r hr2Bd hd3) (rmul_r hEV hd4))
        (rle_rfl _)) (rle_rfl _)) hd5)
    exact ⟨hP.1, rtr (abs_mul_le hr2Bd hEV) hd6, hPErr⟩
  have hCosP := hTail cosPolyCoeffs cosExactR cos_forall₂
  have hSinP1 := hTail sinPolyCoeffs sinExactR sin_forall₂
  have hCosPDom : |((numerical64 (u.mul (Binary64.hornerFrom u ⟨0⟩ cosPolyCoeffs)) : ℝ))| ≤ 3 :=
    rtr (abs_le_of_sub_le hCosP.2.2 hCosP.2.1) hd7
  have hCosA := b64_add_err one64 (u.mul (Binary64.hornerFrom u ⟨0⟩ cosPolyCoeffs))
    (b64_fin_of_ble one64) hCosP.1 1 (rr ^ 2 * evalHorner (rr ^ 2) 0 cosExactR) 0 (9 / 100000000000)
    (by rw [one64_r]; exact rsub_self_abs 1) hCosP.2.2
    (by rw [one64_r]; exact rtr (rabs_add _ _) (rtr (radd rabs_one.le hCosPDom) hd8))
  have hSinP1Abs : |((numerical64 (u.mul (Binary64.hornerFrom u ⟨0⟩ sinPolyCoeffs)) : ℝ))| ≤ 3 :=
    rtr (abs_le_of_sub_le hSinP1.2.2 hSinP1.2.1) hd7
  have hSinP2 := b64_mul_err r (u.mul (Binary64.hornerFrom u ⟨0⟩ sinPolyCoeffs)) hrFin hSinP1.1 rr
    (rr ^ 2 * evalHorner (rr ^ 2) 0 sinExactR) 0 (9 / 100000000000)
    (rsub_self_abs rr) hSinP1.2.2 (rtr (abs_mul_le hrBd hSinP1Abs) hd9)
  have hSinP2E : |((numerical64 (r.mul (u.mul (Binary64.hornerFrom u ⟨0⟩ sinPolyCoeffs))) : ℝ)) -
      rr * (rr ^ 2 * evalHorner (rr ^ 2) 0 sinExactR)| ≤ 9 / 100000000000 := by
    have h2 := hSinP2.2; rw [r_mul_zero, r_zero_mul, r_add_zero, r_add_zero] at h2
    exact rtr h2 (rtr (radd (rmul_r hrBd hd10) (rle_rfl _)) hd11)
  have hSinP2Abs :
      |((numerical64 (r.mul (u.mul (Binary64.hornerFrom u ⟨0⟩ sinPolyCoeffs))) : ℝ))| ≤ 3 :=
    rtr (abs_le_of_sub_le hSinP2E (rtr (abs_mul_le hrBd hSinP1.2.1) hd12)) hd7
  have hSinA := b64_add_err r (r.mul (u.mul (Binary64.hornerFrom u ⟨0⟩ sinPolyCoeffs))) hrFin
    hSinP2.1 rr (rr * (rr ^ 2 * evalHorner (rr ^ 2) 0 sinExactR)) 0 (9 / 100000000000)
    (rsub_self_abs rr) hSinP2E (rtr (rabs_add _ _) (rtr (radd hrBd hSinP2Abs) hd13))
  have hTay := trig_taylor_bounds rr hrBd
  exact ⟨hCosA.1, hSinA.1, rtr (abs_tri hCosA.2 hTay.1) hd14, rtr (abs_tri hSinA.2 hTay.2) hd14⟩
private theorem c_trig_red_q :
    ((0 : ℚ) < 5734161139222659 * (2 : ℚ) ^ (-53 : Int)) ∧
    ((5734161139222659 * (2 : ℚ) ^ (-53 : Int)) ≤ 637 / 1000) ∧
    ((32768 : ℚ) * (637 / 1000) ≤ 20880) ∧ ((20880 : ℚ) ≤ 65536) ∧
    ((20880 : ℚ) + 1 / 137438953472 ≤ 20881) ∧
    ((0 : ℚ) ≤ 1 / 2) ∧ ((1 / 2 : ℚ) ≤ 1) ∧
    ((20881 : ℚ) + 1 ≤ 20882) ∧ ((20882 : ℚ) ≤ 65536) ∧
    ((20882 : ℚ) + 1 / 137438953472 ≤ 20900) ∧ ((20900 : ℚ) ≤ 65536) ∧
    (((-20900 : Int) : ℚ) ≤ -20900) ∧ ((20900 : ℚ) ≤ ((20900 : Int) : ℚ)) ∧
    ((1 / 137438953472 : ℚ) + 1 / 137438953472 ≤ 1 / 1000000000) ∧
    ((1 / 1000000000 : ℚ) < 1 / 2) := by norm_num
private theorem c_trig_red_r :
    ((32768 : ℝ) = (2 : ℝ) ^ (15 : Int)) ∧ ((2 : ℝ) ^ (-30 : Int) ≤ 1 / 1000000000) ∧
    ((1 / 2 + 1 / 1000000000 : ℝ) + 1 / 1000000000 ≤ 500001 / 1000000) ∧
    ((0 : ℝ) ≤ 500001 / 1000000) ∧ ((500001 / 1000000 : ℝ) * (3.1416 / 2) ≤ 786 / 1000) ∧
    ((0 : ℝ) ≤ ((4701928774853425 * (2 : ℚ) ^ (-86 : Int) : ℚ) : ℝ)) ∧
    (((4701928774853425 * (2 : ℚ) ^ (-86 : Int) : ℚ) : ℝ) ≤ 1 / 20900000) ∧
    ((20900 : ℝ) * (1 / 20900000) ≤ 1 / 1000) ∧
    ((20900 : ℝ) * (2 : ℝ) ^ (-66 : Int) ≤ 1 / 1000000000000) ∧
    ((0 : ℝ) ≤ ((7074237751754752 * (2 : ℚ) ^ (-52 : Int) : ℚ) : ℝ)) ∧
    (((7074237751754752 * (2 : ℚ) ^ (-52 : Int) : ℚ) : ℝ) ≤ 2) ∧
    ((786 / 1000 : ℝ) + (1 / 1000 + 1 / 1000000000000) ≤ 65530) ∧
    ((20900 : ℝ) * 2 ≤ 65536) ∧ ((1 / 1000 : ℝ) ≤ 1) ∧
    ((4 / 137438953472 : ℝ) + 1 / 1000000000000 ≤ 1 / 10000000000) ∧
    ((786 / 1000 : ℝ) + 1 / 10000000000 ≤ 79 / 100) := by norm_num
private theorem trigReduce_error (x : Binary64) (hxFin : x.Finite) (hxBd : |((numerical64 x : ℝ))|
  ≤ 32768) :
    let q := trigQuadrant x; let r := trigRemainder x q
    r.Finite ∧ |((numerical64 r : ℝ))| ≤ 79 / 100 ∧
      |((numerical64 r : ℝ)) - (((numerical64 x : ℝ)) - (q.toInt : ℝ) * (Real.pi / 2))| ≤
        1 / 10000000000 := by
  obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8, hq9, hq10, hq11, hq12, hq13, hq14, hq15⟩ :=
    c_trig_red_q
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, hr14, hr15,
    hr16⟩ := c_trig_red_r
  have hxQ : |numerical64 x| ≤ 32768 :=
    real_abs_le_rat (by rw [Rat.cast_ofNat]; exact hxBd)
  have h2PiQPos : (0 : ℚ) < numerical64 twoOverPi := by rw [twoOverPi_val]; exact hq1
  have h2PiQBd : |numerical64 twoOverPi| ≤ 637 / 1000 := by
    rw [qabs_of_pos h2PiQPos, twoOverPi_val]; exact hq2
  have hProdRef : |numerical64 x * numerical64 twoOverPi| ≤ 20880 :=
    qtr (q_abs_mul_le hxQ h2PiQBd) hq3
  have hProd := binary64_mul_finite_error x twoOverPi hxFin (b64_fin_of_ble twoOverPi)
    (qtr hProdRef hq4)
  have hProdAbs : |numerical64 (x.mul twoOverPi)| ≤ 20881 :=
    qtr (q_abs_le_of_sub_le hProd.2 hProdRef) hq5
  let half : Binary64 := if x.less zero64 then negHalf64 else half64
  have hHalfF : half.Finite := by
    dsimp only [half]; split_ifs
    · exact b64_fin_of_ble negHalf64
    · exact b64_fin_of_ble half64
  have hHalfV : numerical64 half = if numerical64 x < 0 then -(1 / 2 : ℚ) else 1 / 2 := by
    have hlt := numerical64_less x zero64 hxFin (b64_fin_of_ble zero64); rw [zero64_val] at hlt
    have hNH : numerical64 negHalf64 = -(1 / 2 : ℚ) :=
      b64q negHalf64 (-1) 4503599627370496 (-53) rfl c_float_vals.2.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [half]; rw [hlt]
    by_cases hx : numerical64 x < 0
    · simp only [hx, decide_true, ↓reduceIte, hNH]
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, half64_val]
  have hHalfAbs : |numerical64 half| ≤ 1 := by
    rw [hHalfV]; split_ifs
    · rw [qabs_neg, qabs_of_nn hq6]; exact hq7
    · rw [qabs_of_nn hq6]; exact hq7
  have hSelSumAbs : |numerical64 (x.mul twoOverPi) + numerical64 half| ≤ 20882 :=
    qtr (qabs_add _ _) (qtr (qadd hProdAbs hHalfAbs) hq8)
  have hSel := binary64_add_finite_error (x.mul twoOverPi) half hProd.1 hHalfF (qtr hSelSumAbs hq9)
  have hSelBd : |numerical64 ((x.mul twoOverPi).add half)| ≤ 20900 :=
    qtr (q_abs_le_of_sub_le hSel.2 hSelSumAbs) hq10
  let q : Int32 := trigQuadrant x
  have hqEq : q.toInt = Conversion.trunc64 ((x.mul twoOverPi).add half) :=
    numerical64_toI32_trunc _ hSel.1 (qtr hSelBd hq11)
  have hqAbs : |(q.toInt : ℚ)| ≤ 20900 := by
    rw [hqEq]; exact qtr (numerical64_trunc_abs _ hSel.1) hSelBd
  have hqNat : q.toInt.natAbs < 2 ^ 53 := by
    have h1 := abs_le.mp hqAbs
    have hL : (-20900 : Int) ≤ q.toInt := Int.cast_le.mp (qtr hq12 h1.1)
    have hU : q.toInt ≤ (20900 : Int) := Int.cast_le.mp (qtr h1.2 hq13)
    omega
  have hBand : |(q.toInt : ℚ) - numerical64 x * numerical64 twoOverPi| ≤
      1 / 2 + 1 / 1000000000 := by
    have hNear : |numerical64 ((x.mul twoOverPi).add half) -
        (numerical64 x * numerical64 twoOverPi +
          if numerical64 x < 0 then -(1 / 2 : ℚ) else 1 / 2)| ≤ 1 / 1000000000 := by
      rw [← hHalfV]
      have hStep2 : |(numerical64 (x.mul twoOverPi) + numerical64 half) -
          (numerical64 x * numerical64 twoOverPi + numerical64 half)| ≤ 1 / 137438953472 := by
        rw [add_sub_add_right_eq_sub]; exact hProd.2
      exact qtr (q_abs_tri hSel.2 hStep2) hq14
    have hiff : numerical64 x * numerical64 twoOverPi < 0 ↔ numerical64 x < 0 :=
      mul_neg_iff.trans ⟨fun h => h.elim (fun h => False.elim (not_lt.mpr (le_of_lt h2PiQPos) h.2))
          (fun h => h.1),
        fun h => Or.inr ⟨h, h2PiQPos⟩⟩
    have htb := numerical64_trunc_toward_zero _ hSel.1; rw [← hqEq] at htb; rw [abs_sub_comm]
    exact trunc_selection_band (numerical64 x * numerical64 twoOverPi)
      (numerical64 ((x.mul twoOverPi).add half)) q.toInt (1 / 1000000000) hq15
      (by simp only [hiff]; exact hNear) htb
  have hqR : |(q.toInt : ℝ)| ≤ 20900 := by
    have h := rat_abs_le hqAbs; rw [rc_int, Rat.cast_ofNat] at h; exact h
  have hPiC := piHalf_constants_error
  have hExactBd : |((numerical64 x : ℝ)) - (q.toInt : ℝ) * (Real.pi / 2)| ≤ 786 / 1000 := by
    have hBandR : |(q.toInt : ℝ) - ((numerical64 x : ℝ)) * ((numerical64 twoOverPi : ℝ))| ≤
        1 / 2 + 1 / 1000000000 := by
      have h := rat_abs_le hBand
      rw [rc_sub, rc_mul, rc_int, rc_add, rc_div, rc_div, rc_1, Rat.cast_ofNat,
        Rat.cast_ofNat] at h
      exact h
    have h2pi : |((numerical64 x : ℝ)) * ((numerical64 twoOverPi : ℝ)) -
        ((numerical64 x : ℝ)) * (2 / Real.pi)| ≤ 1 / 1000000000 := by
      rw [← r_mul_sub]
      have h38 : (32768 : ℝ) * (2 : ℝ) ^ (-53 : Int) ≤ 1 / 1000000000 := by
        rw [hr1, ← r2zpow_add]
        exact rtr (r2zpow_mono (int_le (b := -30))) hr2
      exact rtr (abs_mul_le hxBd hPiC.2) h38
    have hQd : |(q.toInt : ℝ) - ((numerical64 x : ℝ)) * (2 / Real.pi)| ≤ 500001 / 1000000 :=
      rtr (abs_tri hBandR h2pi) hr3
    have hId : ((numerical64 x : ℝ)) - (q.toInt : ℝ) * (Real.pi / 2) =
        -((q.toInt : ℝ) - ((numerical64 x : ℝ)) * (2 / Real.pi)) * (Real.pi / 2) := by
      rw [neg_mul, r_sub_mul, r_mul_assoc, div_mul_div_comm, r_mul_comm 2,
        mul_div_mul_left _ _ (r_ne_gt Real.pi_pos), div_self r2ne0, r_mul_one, r_neg_sub]
    rw [hId, rabs_mul, rabs_neg, rabs_of_pos (half_pos Real.pi_pos)]
    have hPi4 : Real.pi / 2 ≤ 3.1416 / 2 := rdiv_le_r (rlt_le Real.pi_lt_d4) r0le2
    exact rtr (rmul hQd hPi4 (rlt_le (half_pos Real.pi_pos)) hr4) hr5
  have hLoAbs : |((numerical64 piHalfLo : ℝ))| ≤ 1 / 20900000 := by
    rw [piHalfLo_val]; exact rabs_of_nn_le hr6 hr7
  have hLoP : |(q.toInt : ℝ) * ((numerical64 piHalfLo : ℝ))| ≤ 1 / 1000 :=
    rtr (abs_mul_le hqR hLoAbs) hr8
  have hPi1 : |(q.toInt : ℝ) * (((numerical64 piHalfHi : ℝ)) +
      ((numerical64 piHalfLo : ℝ)) - Real.pi / 2)| ≤ 1 / 1000000000000 :=
    rtr (abs_mul_le hqR hPiC.1) hr9
  have hHiAbs : |((numerical64 piHalfHi : ℝ))| ≤ 2 := by
    rw [piHalfHi_val]; exact rabs_of_nn_le hr10 hr11
  have hMidDiff : |((numerical64 x : ℝ)) - (q.toInt : ℝ) * ((numerical64 piHalfHi : ℝ))| ≤
      65530 := by
    have hId : ((numerical64 x : ℝ)) - (q.toInt : ℝ) * ((numerical64 piHalfHi : ℝ)) =
        (((numerical64 x : ℝ)) - (q.toInt : ℝ) * (Real.pi / 2)) +
        ((q.toInt : ℝ) * ((numerical64 piHalfLo : ℝ)) -
          (q.toInt : ℝ) * (((numerical64 piHalfHi : ℝ)) + ((numerical64 piHalfLo : ℝ)) -
            Real.pi / 2)) := by
      rw [← r_mul_sub, sub_sub_eq_add_sub, r_add_comm ((numerical64 piHalfLo : ℝ)),
        add_sub_add_right_eq_sub, r_mul_sub, ← add_sub_assoc, r_sub_add_cancel]
    rw [hId]
    exact rtr (rabs_add _ _) (rtr (radd hExactBd (rtr (rabs_sub _ _) (radd hLoP hPi1))) hr12)
  have hCW := cody_waite_sub_err x piHalfHi piHalfLo q.toInt hxFin (b64_fin_of_ble piHalfHi)
    (b64_fin_of_ble piHalfLo) hqNat (rtr (abs_mul_le hqR hHiAbs) hr13) hMidDiff (rtr hLoP hr14)
  dsimp only
  let rem := (x.sub ((Conversion.ofInt q.toInt).mul piHalfHi)).sub
    ((Conversion.ofInt q.toInt).mul piHalfLo)
  rw [show trigRemainder x q = rem by unfold trigRemainder; rw [Conversion.ofI32Word_eq]]
  have hErr : |((numerical64 rem : ℝ)) - (((numerical64 x : ℝ)) - (q.toInt : ℝ) * (Real.pi / 2))| ≤
      1 / 10000000000 := by
    have hStep2 : |(((numerical64 x : ℝ)) - (q.toInt : ℝ) *
        (((numerical64 piHalfHi : ℝ)) + ((numerical64 piHalfLo : ℝ)))) -
        (((numerical64 x : ℝ)) - (q.toInt : ℝ) * (Real.pi / 2))| ≤ 1 / 1000000000000 := by
      rw [sub_sub_sub_cancel_left, rabs_sub_comm, ← r_mul_sub]; exact hPi1
    exact rtr (abs_tri hCW.2 hStep2) hr15
  exact ⟨hCW.1, rtr (abs_le_of_sub_le hErr hExactBd) hr16, hErr⟩
private theorem c_trig_q :
    ((4 : ℝ) = 2 * 2) ∧ ((3 : ℝ) = 2 + 1) ∧
    ((2 : ℝ) * 1 * (1 / 1000000000) + (1 / 1000000000 : ℝ) * (1 / 1000000000) ≤
      5 / 2000000000) ∧
    ((5 / 2000000000 : ℝ) + 5 / 2000000000 ≤ 5 / 1000000000) ∧
    ((1 / 10000000000 : ℝ) + 1 / 10000000000 ≤ 1 / 1000000000) ∧
    ((1 : ℝ) + 1 / 1000000000 ≤ 2) ∧
    ((1 : ℝ) < 2 - (2 : ℝ) ^ (-24 : Int)) ∧
    ((2 : ℝ) ^ (-22 : Int) / 2 + 1 / 1000000000 ≤ 1 / 1000000) := by norm_num
private theorem trig_quadrant_identity (k : Int) (r : ℝ) :
    let x := r + (k : ℝ) * (Real.pi / 2)
    ((k % 4 = 0 → Real.cos x = Real.cos r ∧ Real.sin x = Real.sin r) ∧
     (k % 4 = 1 → Real.cos x = -Real.sin r ∧ Real.sin x = Real.cos r) ∧
     (k % 4 = 2 → Real.cos x = -Real.cos r ∧ Real.sin x = -Real.sin r) ∧
     (k % 4 = 3 → Real.cos x = Real.sin r ∧ Real.sin x = -Real.cos r)) := by
  dsimp only
  have hdiv : k = 4 * (k / 4) + k % 4 := (Int.mul_ediv_add_emod k 4).symm
  have hsh : ∀ (m : Int), k % 4 = m →
      Real.cos (r + (k : ℝ) * (Real.pi / 2)) = Real.cos (r + (m : ℝ) * (Real.pi / 2)) ∧
      Real.sin (r + (k : ℝ) * (Real.pi / 2)) = Real.sin (r + (m : ℝ) * (Real.pi / 2)) := by
    intro m hm
    have hx : r + (k : ℝ) * (Real.pi / 2) =
        (r + (m : ℝ) * (Real.pi / 2)) + ((k / 4 : Int) : ℝ) * (2 * Real.pi) := by
      have hk : (k : ℝ) = (m : ℝ) + ((k / 4 : Int) : ℝ) * 4 := by
        conv_lhs => rw [hdiv, hm]
        rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, r_add_comm, r_mul_comm 4]
      rw [hk, r_add_mul, ← r_add_assoc, r_mul_assoc ((k / 4 : Int) : ℝ),
        show (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi by
          rw [mul_div_assoc', c_trig_q.1, r_mul_assoc, mul_div_cancel_left₀ _ r2ne0]]
    rw [hx, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]; exact ⟨rfl, rfl⟩
  refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
  · have h := hsh 0 hm; rw [Int.cast_zero, r_zero_mul, r_add_zero] at h; exact h
  · have h := hsh 1 hm
    rw [Int.cast_one, r_one_mul, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at h; exact h
  · have h := hsh 2 hm
    rw [show r + ((2 : Int) : ℝ) * (Real.pi / 2) = r + Real.pi by
        rw [Int.cast_ofNat, mul_div_cancel₀ _ r2ne0],
      Real.cos_add_pi, Real.sin_add_pi] at h; exact h
  · have h := hsh 3 hm
    rw [show r + ((3 : Int) : ℝ) * (Real.pi / 2) = (r + Real.pi) + Real.pi / 2 by
        rw [Int.cast_ofNat, c_trig_q.2.1, r_add_mul, r_one_mul,
          mul_div_cancel₀ _ r2ne0, r_add_assoc],
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_add_pi, Real.cos_add_pi,
      r_neg_neg] at h
    exact h
private theorem unit_circle_from_err (x : ℝ) (a b : Binary64)
    (ha : |((numerical64 a : ℝ)) - Real.cos x| ≤ 1 / 1000000000)
    (hb : |((numerical64 b : ℝ)) - Real.sin x| ≤ 1 / 1000000000) :
    |((numerical64 a : ℝ)) ^ 2 + ((numerical64 b : ℝ)) ^ 2 - 1| ≤ 5 / 1000000000 := by
  let da := ((numerical64 a : ℝ)) - Real.cos x; let db := ((numerical64 b : ℝ)) - Real.sin x
  have hId : ((numerical64 a : ℝ)) ^ 2 + ((numerical64 b : ℝ)) ^ 2 - 1 =
      (2 * Real.cos x * da + da ^ 2) + (2 * Real.sin x * db + db ^ 2) := by
    have ha' : ((numerical64 a : ℝ)) = Real.cos x + da := (add_sub_cancel _ _).symm
    have hb' : ((numerical64 b : ℝ)) = Real.sin x + db := (add_sub_cancel _ _).symm
    rw [ha', hb', r_add_sq, r_add_sq, ← Real.cos_sq_add_sin_sq x, r_add_assoc (Real.cos x ^ 2),
      r_add_assoc (Real.sin x ^ 2), r_add_add_add_comm (Real.cos x ^ 2), r_add_sub_cancel_l]
  have hTerm : ∀ (c d : ℝ), |c| ≤ 1 → |d| ≤ 1 / 1000000000 →
      |2 * c * d + d ^ 2| ≤ 5 / 2000000000 := fun c d hc hd =>
    rtr (rabs_add _ _) (rtr (radd
      (abs_mul_le (abs_mul_le (rabs_of_pos r0lt2).le hc) hd)
      (by rw [r_sq]; exact abs_mul_le hd hd)) c_trig_q.2.2.1)
  rw [hId]
  exact rtr (rabs_add _ _) (rtr (radd
    (hTerm (Real.cos x) da (Real.abs_cos_le_one x) ha)
    (hTerm (Real.sin x) db (Real.abs_sin_le_one x) hb)) c_trig_q.2.2.2.1)
theorem sincosWide_error_and_unit_circle (x : Binary64) (hxFin : x.Finite)
    (hxBd : |((numerical64 x : ℝ))| ≤ 32768) :
    let sc := sincosWide x
    sc.1.Finite ∧ sc.2.Finite ∧
      |((numerical64 sc.1 : ℝ)) - Real.cos ((numerical64 x : ℝ))| ≤ 1 / 1000000000 ∧
      |((numerical64 sc.2 : ℝ)) - Real.sin ((numerical64 x : ℝ))| ≤ 1 / 1000000000 ∧
      |((numerical64 sc.1 : ℝ)) ^ 2 + ((numerical64 sc.2 : ℝ)) ^ 2 - 1| ≤ 5 / 1000000000 := by
  have hDomF : trigDomainBound64.less (abs64 x) = false :=
    b64_less_false (b64_fin_of_ble trigDomainBound64) (abs64_finite x hxFin)
      (numerical64_abs64 x hxFin) (not_lt.mpr (by
        rw [b64q trigDomainBound64 1 4503599627370496 (-37) rfl
          c_float_vals.2.2.2.2.2.2.2.2.2.2.2.2.1]
        exact real_abs_le_rat (by rw [Rat.cast_ofNat]; exact hxBd)))
  have hRed := trigReduce_error x hxFin hxBd
  let q := trigQuadrant x; let r := trigRemainder x q
  have hTrig := trigReduced_error r hRed.1 hRed.2.1
  let c := cosReduced r; let s := sinReduced r
  let rE : ℝ := ((numerical64 x : ℝ)) - (q.toInt : ℝ) * (Real.pi / 2)
  have hcE : |((numerical64 c : ℝ)) - Real.cos rE| ≤ 1 / 1000000000 :=
    rtr (abs_tri hTrig.2.2.1 (rtr (Real.abs_cos_sub_cos_le _ _) hRed.2.2)) c_trig_q.2.2.2.2.1
  have hsE : |((numerical64 s : ℝ)) - Real.sin rE| ≤ 1 / 1000000000 :=
    rtr (abs_tri hTrig.2.2.2 (rtr (Real.abs_sin_sub_sin_le _ _) hRed.2.2)) c_trig_q.2.2.2.2.1
  have hNegE : ∀ (y : Binary64) (v : ℝ), y.Finite → |((numerical64 y : ℝ)) - v| ≤ 1 / 1000000000 →
      |((numerical64 y.negate : ℝ)) - (-v)| ≤ 1 / 1000000000 := fun y v hy he => by
    rw [numerical64_negate y hy, rc_neg, r_neg_sub_neg, rabs_sub_comm]; exact he
  have hId := trig_quadrant_identity q.toInt rE
  rw [r_sub_add_cancel ((numerical64 x : ℝ)) _] at hId
  have hUnfold : sincosWide x =
      if quadrantMod4 q == 0 then (c, s)
      else if quadrantMod4 q == 1 then (s.negate, c)
      else if quadrantMod4 q == 2 then (c.negate, s.negate) else (s, c.negate) := by
    unfold sincosWide
    simp only [decide_eq_true hxFin, Bool.not_true, hDomF, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte]; rfl
  rw [hUnfold]
  have hBeq : ∀ n : UInt32, (quadrantMod4 q == n) = decide ((q.toInt % 4).toNat = n.toNat) :=
    fun n => by
      rw [← quadrantMod4_exact q]; apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, decide_eq_true_eq]
      exact ⟨congrArg UInt32.toNat, UInt32.toNat.inj⟩
  have hDone : ∀ {a b : Binary64}, a.Finite → b.Finite →
      |((numerical64 a : ℝ)) - Real.cos ((numerical64 x : ℝ))| ≤ 1 / 1000000000 →
      |((numerical64 b : ℝ)) - Real.sin ((numerical64 x : ℝ))| ≤ 1 / 1000000000 →
      a.Finite ∧ b.Finite ∧
        |((numerical64 a : ℝ)) - Real.cos ((numerical64 x : ℝ))| ≤ 1 / 1000000000 ∧
        |((numerical64 b : ℝ)) - Real.sin ((numerical64 x : ℝ))| ≤ 1 / 1000000000 ∧
        |((numerical64 a : ℝ)) ^ 2 + ((numerical64 b : ℝ)) ^ 2 - 1| ≤ 5 / 1000000000 :=
    fun {a b} ha hb heA heB => ⟨ha, hb, heA, heB, unit_circle_from_err _ a b heA heB⟩
  have hMR : 0 ≤ q.toInt % 4 ∧ q.toInt % 4 < 4 :=
    ⟨Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero 3)),
     Int.emod_lt_of_pos _ (int_le (a := 1))⟩
  rcases (by omega : q.toInt % 4 = 0 ∨ q.toInt % 4 = 1 ∨ q.toInt % 4 = 2 ∨ q.toInt % 4 = 3) with
    h0 | h1 | h2 | h3
  · simp only [hBeq, h0]; obtain ⟨hC, hS⟩ := hId.1 h0
    exact hDone hTrig.1 hTrig.2.1 (by rw [hC]; exact hcE) (by rw [hS]; exact hsE)
  · simp only [hBeq, h1]; obtain ⟨hC, hS⟩ := hId.2.1 h1
    exact hDone (negate64_finite s hTrig.2.1) hTrig.1
      (by rw [hC]; exact hNegE s _ hTrig.2.1 hsE) (by rw [hS]; exact hcE)
  · simp only [hBeq, h2]; obtain ⟨hC, hS⟩ := hId.2.2.1 h2
    exact hDone (negate64_finite c hTrig.1) (negate64_finite s hTrig.2.1)
      (by rw [hC]; exact hNegE c _ hTrig.1 hcE) (by rw [hS]; exact hNegE s _ hTrig.2.1 hsE)
  · simp only [hBeq, h3]; obtain ⟨hC, hS⟩ := hId.2.2.2 h3
    exact hDone hTrig.2.1 (negate64_finite c hTrig.1)
      (by rw [hC]; exact hsE) (by rw [hS]; exact hNegE c _ hTrig.1 hcE)
private theorem narrow_trig_error (y : Binary64) (exactVal : ℝ) (hyFin : y.Finite)
    (hexBd : |exactVal| ≤ 1) (herr : |((numerical64 y : ℝ)) - exactVal| ≤ 1 / 1000000000) :
    (Conversion.narrow y).Finite ∧
      |(numerical32 (Conversion.narrow y) : ℝ) - exactVal| ≤ 1 / 1000000 := by
  have hyBd : |((numerical64 y : ℝ))| ≤ 2 := rtr (abs_le_of_sub_le herr hexBd) c_trig_q.2.2.2.2.2.1
  have h2lt : (2 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
    have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (127 : Int) := by
      have h := r2zpow_mono (a := 1) (b := 127) int_le; rwa [zpow_one] at h
    have h2 : (2 : ℝ) ^ (127 : Int) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
      have h := mul_lt_mul_of_pos_right c_trig_q.2.2.2.2.2.2.1 (r2zpow_pos 127)
      rwa [r_one_mul] at h
    exact rle_lt h1 h2
  have hnFin := narrow_finite_of_abs_lt y hyFin (rle_lt hyBd h2lt)
  have hUlpBd : ulp Format.binary32 ((numerical64 y : ℝ)) ≤ (2 : ℝ) ^ (-22 : Int) := by
    rw [← ulp_abs Format.binary32 _]
    have h := ulp_mono Format.binary32 (rabs_nn _) hyBd
    have hu := ulp_zpow Format.binary32 1; rw [zpow_one] at hu
    exact rtr h hu.le
  refine ⟨hnFin, ?_⟩
  rw [narrow_roundNearestEven y hyFin hnFin]
  exact rtr (abs_tri (rtr (roundNearestEven_half_ulp Format.binary32 ((numerical64 y : ℝ)))
    (rdiv_le_r hUlpBd r0le2)) herr) c_trig_q.2.2.2.2.2.2.2
theorem cos_sin_32_error (x : Binary32) (hxFin : x.Finite)
    (hxBd : |(numerical32 x : ℝ)| ≤ 32768) :
    (cos x).Finite ∧
      |(numerical32 (cos x) : ℝ) - Real.cos (numerical32 x : ℝ)| ≤ 1 / 1000000 ∧
      (sin x).Finite ∧
      |(numerical32 (sin x) : ℝ) - Real.sin (numerical32 x : ℝ)| ≤ 1 / 1000000 := by
  have hwVal : ((numerical64 (Conversion.widen x) : ℝ)) = (numerical32 x : ℝ) :=
    congrArg Rat.cast (numerical_widen_exact x hxFin)
  have hsc := sincosWide_error_and_unit_circle (Conversion.widen x)
    (Conversion.widen_finite x hxFin) (by rw [hwVal]; exact hxBd)
  rw [hwVal] at hsc
  have hcN := narrow_trig_error _ (Real.cos _) hsc.1 (Real.abs_cos_le_one _) hsc.2.2.1
  have hsN := narrow_trig_error _ (Real.sin _) hsc.2.1 (Real.abs_sin_le_one _) hsc.2.2.2.1
  have hB := decide_eq_true hxFin
  rw [show cos x = Conversion.narrow (sincosWide (Conversion.widen x)).1 by
        unfold cos cosWide; simp only [hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          binary64_finite_not_nan _ hsc.1],
      show sin x = Conversion.narrow (sincosWide (Conversion.widen x)).2 by
        unfold sin sinWide; simp only [hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          binary64_finite_not_nan _ hsc.2.1]]
  exact ⟨hcN.1, hcN.2, hsN.1, hsN.2⟩
private theorem b32q (x : Binary32) {q : ℚ} (s m : ℚ) (e : Int)
    (h1 : numerical32 x = s * m * (2 : ℚ) ^ e) (h2 : s * m * (2 : ℚ) ^ e = q) :
    numerical32 x = q := h1.trans h2
private theorem bounded32_bounds (r : Interval32) (v : Binary32) (hL : r.Contains v) :
    v.Finite ∧ numerical32 r.lower ≤ numerical32 v ∧ numerical32 v ≤ numerical32 r.upper := by
  obtain ⟨hf, hlo, hhi⟩ := (Interval32.contains_word_iff r v).mpr hL
  have h1 := numerical32_less v r.lower hf r.lowerFinite; rw [hlo] at h1
  have h2 := numerical32_less r.upper v r.upperFinite hf; rw [hhi] at h2
  exact ⟨hf, not_lt.mp (of_decide_eq_false h1.symm), not_lt.mp (of_decide_eq_false h2.symm)⟩
theorem nuLogParam_bounds (p : NuLogParam) :
    p.value.Finite ∧ -9 ≤ numerical32 p.value ∧ numerical32 p.value ≤ 4 := by
  have h := bounded32_bounds nuLogRange p.value p.legal
  rw [b32q nuLogRange.lower (-1) 9437184 (-20) rfl
      c_float_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    b32q nuLogRange.upper 1 8388608 (-21) rfl
      c_float_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  exact h
theorem thetaLogParam_bounds (p : ThetaLogParam) :
    p.value.Finite ∧ -12 ≤ numerical32 p.value ∧ numerical32 p.value ≤ 4 := by
  have h := bounded32_bounds thetaLogRange p.value p.legal
  rw [b32q thetaLogRange.lower (-1) 12582912 (-20) rfl
      c_float_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    b32q thetaLogRange.upper 1 8388608 (-21) rfl
      c_float_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h
  exact h
private theorem c_exp_clamp :
    ((2.7182818286 : ℝ) ≤ 27183 / 10000) ∧
    ((0 : ℝ) < 8104) ∧ ((27183 / 10000 : ℝ) ^ (9 : Nat) ≤ 8104) ∧
    ((27183 / 10000 : ℝ) ^ (4 : Nat) ≤ 55) ∧
    ((0 : ℝ) < 163000) ∧ ((27183 / 10000 : ℝ) ^ (12 : Nat) ≤ 163000) := by norm_num
private theorem exp_clamp_numbers :
    (1 / 8104 : ℝ) < Real.exp (-9) ∧ Real.exp 4 < 55 ∧ (1 / 163000 : ℝ) < Real.exp (-12) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := c_exp_clamp
  have heHi : Real.exp 1 < 27183 / 10000 := rtr_lt Real.exp_one_lt_d9 hc1
  have hP : ∀ (n : Nat) (b : ℝ), (27183 / 10000 : ℝ) ^ n ≤ b → n ≠ 0 → Real.exp (n : ℝ) < b := by
    intro n b hb hn
    rw [show Real.exp (n : ℝ) = (Real.exp 1) ^ n by rw [← Real.exp_nat_mul, r_mul_one]]
    exact rtr_lt (pow_lt_pow_left₀ heHi (rlt_le (Real.exp_pos 1)) hn) hb
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.exp_neg, r_one_div]
    refine (inv_lt_inv₀ hc2 (Real.exp_pos 9)).mpr ?_
    have h := hP 9 8104 hc3 (Nat.succ_ne_zero 8); rwa [Nat.cast_ofNat] at h
  · have h := hP 4 55 hc4 (Nat.succ_ne_zero 3); rwa [Nat.cast_ofNat] at h
  · rw [Real.exp_neg, r_one_div]
    refine (inv_lt_inv₀ hc5 (Real.exp_pos 12)).mpr ?_
    have h := hP 12 163000 hc6 (Nat.succ_ne_zero 11); rwa [Nat.cast_ofNat] at h
private theorem expWide_of_clamped32 (v : Binary32) (hFin : v.Finite)
    (hLo : -104 < numerical32 v) (hHi : numerical32 v < 89) :
    (Portable.expWide v).Finite ∧
      |((numerical64 (Portable.expWide v) : ℝ)) - Real.exp (numerical32 v : ℝ)| ≤
        (2 : ℝ) ^ (-41 : Int) * Real.exp (numerical32 v : ℝ) := by
  have hsat : Portable.expSaturation v = none := by
    unfold Portable.expSaturation
    have hovf : v.less ⟨Acorn.Constants.expOverflowBits⟩ = true := by
      rw [numerical32_less _ _ hFin (Nat.le_of_ble_eq_true rfl),
        b32q ⟨Acorn.Constants.expOverflowBits⟩ 1 11665408 (-17) rfl
          c_float_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        decide_eq_true_eq]
      exact hHi
    have hund : (Binary32.mk Acorn.Constants.expUnderflowBits).less v = true := by
      rw [numerical32_less _ _ (Nat.le_of_ble_eq_true rfl) hFin,
        b32q ⟨Acorn.Constants.expUnderflowBits⟩ (-1) 13631488 (-17) rfl
          c_float_vals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        decide_eq_true_eq]
      exact hLo
    simp only [Binary32.finite_not_nan v hFin, hovf, hund, Bool.false_eq_true, Bool.not_true,
      ↓reduceIte]
  have h := exp_admitted_wide_rel_error v hsat; rw [Portable.expWide_eq_spec]; exact ⟨h.1, h.2.2⟩
private theorem b64_mul_nonneg (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (ha0 : 0 ≤ ((numerical64 a : ℝ))) (hb0 : 0 ≤
      ((numerical64 b : ℝ))) (hdom : ((numerical64 a : ℝ)) * ((numerical64 b : ℝ)) ≤ 65536) :
    (a.mul b).Finite ∧ 0 ≤ ((numerical64 (a.mul b) : ℝ)) ∧
      |((numerical64 (a.mul b) : ℝ)) - ((numerical64 a : ℝ)) * ((numerical64 b : ℝ))| ≤
        1 / 137438953472 := by
  have hm := b64_mul_self a b ha hb (by rw [rabs_of_nn (rmul_nn ha0 hb0)]; exact hdom)
  refine ⟨hm.1, ?_, hm.2⟩
  rw [binary64_mul_roundNearestEven a b ha hb hm.1]
  have h0 := roundNearestEven_mono Format.binary64 (rmul_nn ha0 hb0)
  rw [roundNearestEven_zero] at h0; exact h0
private theorem c_dgam :
    ((0 : ℝ) < 1 / 8105) ∧ ((2 : ℝ) ^ (-13 : Int) ≤ 1 / 8105) ∧
    ((0 : ℝ) ≤ 8299 / 8300) ∧ ((8299 / 8300 : ℝ) * (8299 / 8300) ≤ 1) ∧
    ((1 : ℝ) ≤ 65536) ∧ ((1 : ℝ) + 1 / 137438953472 ≤ 2) ∧
    ((2 : ℝ) * 56 ≤ 112) ∧ ((112 : ℝ) ≤ 65536) ∧
    ((112 : ℝ) + 1 / 137438953472 ≤ 120) ∧
    ((0 : ℝ) < 1 / 100) ∧ ((120 : ℝ) ≤ 65536 * (1 / 100)) ∧ ((0 : ℝ) ≤ 65536) := by norm_num
private theorem dgammaDNuLogWide_finite_nonneg (nu r gamma : Binary64)
    (hNuF : nu.Finite) (hrF : r.Finite) (hGamF : gamma.Finite)
    (hNuLo : (1 / 8105 : ℝ) < ((numerical64 nu : ℝ))) (hNuHi : ((numerical64 nu : ℝ)) < 56)
    (hrPosQ : 0 < numerical64 r) (hrLe : ((numerical64 r : ℝ)) ≤ 8299 / 8300)
    (hGamPosQ : 0 < numerical64 gamma) (hGamLo : (1 / 100 : ℝ) ≤ ((numerical64 gamma : ℝ))) :
    (dgammaDNuLogWide nu r gamma).Finite ∧ 0 ≤ numerical64 (dgammaDNuLogWide nu r gamma) := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12⟩ := c_dgam
  unfold dgammaDNuLogWide
  have hNuPos : (0 : ℝ) < ((numerical64 nu : ℝ)) := rtr_lt hc1 (rlt_le hNuLo)
  have hNuPosQ : 0 < numerical64 nu := rc_pos.mp hNuPos
  have hrPosR : (0 : ℝ) < ((numerical64 r : ℝ)) := rc_pos.mpr hrPosQ
  have hNuNotNeg : nu.less zero64 = false :=
    b64_less_false hNuF (b64_fin_of_ble zero64) zero64_val (not_lt.mpr (le_of_lt hNuPosQ))
  have hNuNotSm : nu.less dgammaSmallThreshold = false := by
    refine b64_less_false hNuF (b64_fin_of_ble dgammaSmallThreshold)
      (b64_pow2_eq dgammaSmallThreshold (-40) rfl) (not_lt.mpr (real_le_rat ?_))
    rw [rc_zpow, Rat.cast_ofNat]
    exact rtr (rtr (r2zpow_mono (int_le (b := -13))) hc2) (rlt_le hNuLo)
  simp only [binary64_finite_not_nan nu hNuF, binary64_finite_not_nan r hrF,
    binary64_finite_not_nan gamma hGamF, hNuNotNeg, pos_not_zero64 nu hNuF hNuPosQ,
    hNuNotSm, pos_not_zero64 gamma hGamF hGamPosQ, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hrSqLe1 : ((numerical64 r : ℝ)) * ((numerical64 r : ℝ)) ≤ 1 :=
    rtr (rmul hrLe hrLe (rlt_le hrPosR) hc3) hc4
  have hr2 := b64_mul_nonneg r r hrF hrF (rlt_le hrPosR) (rlt_le hrPosR) (rtr hrSqLe1 hc5)
  have hr2Le : ((numerical64 (r.mul r) : ℝ)) ≤ 2 :=
    rtr (le_add_of_abs_sub_le hr2.2.2) (rtr (radd hrSqLe1 (rle_rfl _)) hc6)
  have hProd112 : ((numerical64 (r.mul r) : ℝ)) * ((numerical64 nu : ℝ)) ≤ 112 :=
    rtr (rmul hr2Le (rlt_le hNuHi) (rlt_le hNuPos) r0le2) hc7
  have hNum := b64_mul_nonneg (r.mul r) nu hr2.1 hNuF hr2.2.1 (rlt_le hNuPos) (rtr hProd112 hc8)
  have hNumLe : ((numerical64 ((r.mul r).mul nu) : ℝ)) ≤ 120 :=
    rtr (le_add_of_abs_sub_le hNum.2.2) (rtr (radd hProd112 (rle_rfl _)) hc9)
  have hGamPosR : (0 : ℝ) < ((numerical64 gamma : ℝ)) := rtr_lt hc10 hGamLo
  have hDiv := binary64_div_finite_error ((r.mul r).mul nu) gamma hNum.1 hGamF
    (ne_of_gt hGamPosQ) (real_abs_le_rat (by
      rw [rc_div, c_eps64_cast.2.1, rabs_div, rabs_of_nn hNum.2.1, rabs_of_pos hGamPosR,
        rdiv_le_iff hGamPosR]
      exact rtr hNumLe (rtr hc11 (rmul_l hGamLo hc12))))
  have hR := binary64_div_roundNearestEven ((r.mul r).mul nu) gamma hNum.1 hGamF
    (ne_of_gt hGamPosQ) hDiv.1
  have h0 := roundNearestEven_mono Format.binary64 (rdiv_nn hNum.2.1 (rlt_le hGamPosR))
  rw [roundNearestEven_zero] at h0
  exact ⟨hDiv.1, real_le_rat (by rw [rc_0, hR]; exact h0)⟩
private theorem c_udyn_spec :
    (((1 : ℝ) + 1) * (1 / 137438953472) ≤ 2 / 137438953472) ∧
    ((8299 / 8300 : ℝ) ^ (2 : Nat) ≤ 99976 / 100000) ∧
    ((0 : ℝ) ≤ 99976 / 100000) ∧
    ((99976 / 100000 : ℝ) * (1 + 5 / 1000000000) ≤ 99977 / 100000) ∧
    ((2 / 137438953472 : ℝ) + 2 / 137438953472 ≤ 1 / 10000000000) ∧
    ((99977 / 100000 : ℝ) + 1 / 10000000000 ≤ (1 - 1 / 10000 : ℝ) ^ (2 : Nat)) := by norm_num
private theorem unitDynamics_spec_bound (r sc1 sc2 g phi : Binary64)
    (hrPosR : (0 : ℝ) < ((numerical64 r : ℝ))) (hrLe8300 : ((numerical64 r : ℝ)) ≤ 8299 / 8300)
    (hCirc : |((numerical64 sc1 : ℝ)) ^ 2 + ((numerical64 sc2 : ℝ)) ^ 2 - 1| ≤ 5 / 1000000000)
    (hgE : |((numerical64 g : ℝ)) - ((numerical64 r : ℝ)) * ((numerical64 sc1 : ℝ))| ≤
      1 / 137438953472)
    (hgA : |((numerical64 g : ℝ))| ≤ 1)
    (hgR : |((numerical64 r : ℝ)) * ((numerical64 sc1 : ℝ))| ≤ 1)
    (hpE : |((numerical64 phi : ℝ)) - ((numerical64 r : ℝ)) * ((numerical64 sc2 : ℝ))| ≤
      1 / 137438953472)
    (hpA : |((numerical64 phi : ℝ))| ≤ 1)
    (hpR : |((numerical64 r : ℝ)) * ((numerical64 sc2 : ℝ))| ≤ 1) :
    ((numerical64 g : ℝ)) ^ 2 + ((numerical64 phi : ℝ)) ^ 2 ≤ (1 - 1 / 10000 : ℝ) ^ 2 := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := c_udyn_spec
  have hSqStep : ∀ (x y : ℝ), |x| ≤ 1 → |y| ≤ 1 → |x - y| ≤ 1 / 137438953472 →
      x ^ 2 ≤ y ^ 2 + 2 / 137438953472 := by
    intro x y hx hy hd
    refine sub_le_iff_le_add'.mp ?_
    rw [sq_sub_sq]
    exact rtr (le_abs_self _) (rtr (abs_mul_le (rtr (rabs_add x y) (radd hx hy)) hd) hc1)
  have hsum : (((numerical64 r : ℝ)) * ((numerical64 sc1 : ℝ))) ^ 2 +
      (((numerical64 r : ℝ)) * ((numerical64 sc2 : ℝ))) ^ 2 ≤ 99977 / 100000 := by
    have hSqLe : ((numerical64 r : ℝ)) ^ 2 ≤ 99976 / 100000 :=
      rtr (rpow_le (rlt_le hrPosR) hrLe8300 2) hc2
    rw [r_mul_pow, r_mul_pow, ← r_mul_add]
    exact rtr (rmul hSqLe (sub_le_iff_le_add'.mp (rabs_le_iff.mp hCirc).2)
      (radd_nn (rsq_nn _) (rsq_nn _)) hc3) hc4
  have hAdd : ((numerical64 g : ℝ)) ^ 2 + ((numerical64 phi : ℝ)) ^ 2 ≤
      ((((numerical64 r : ℝ)) * ((numerical64 sc1 : ℝ))) ^ 2 +
        (((numerical64 r : ℝ)) * ((numerical64 sc2 : ℝ))) ^ 2) +
      ((2 / 137438953472 : ℝ) + 2 / 137438953472) := by
    have h := radd (hSqStep _ _ hgA hgR hgE) (hSqStep _ _ hpA hpR hpE)
    rwa [r_add_add_add_comm] at h
  exact rtr hAdd (rtr (radd hsum hc5) hc6)
private theorem c_udyn1 :
    ((-104 : ℚ) < -9) ∧ ((4 : ℚ) < 89) ∧ ((-104 : ℚ) < -12) ∧
    ((2 : ℝ) ^ (-30 : Int) ≤ 1 / 1000000000) ∧
    ((1 / 8105 : ℝ) ≤ (1 - 1 / 1000000000 : ℝ) * (1 / 8104)) ∧
    ((-9 : ℝ) ≤ ((-9 : ℚ) : ℝ)) ∧ ((0 : ℝ) < 1 - 1 / 1000000000) ∧
    ((0 : ℝ) < 1 / 8105) ∧ (((4 : ℚ) : ℝ) ≤ 4) ∧
    ((0 : ℝ) < 1 + 1 / 1000000000) ∧ ((1 + 1 / 1000000000 : ℝ) * 55 ≤ 56) ∧
    ((0 : ℝ) < 1 / 163000) ∧ ((-12 : ℝ) ≤ ((-12 : ℚ) : ℝ)) ∧
    (-((104 : ℚ) : ℝ) ≤ -56) ∧ ((0 : ℝ) ≤ ((89 : ℚ) : ℝ)) := by norm_num
private theorem c_udyn2 :
    ((0 : ℝ) ≤ 1 / 8105) ∧ ((1 : ℝ) + 1 / 8105 = 8106 / 8105) ∧
    ((8105 / 8106 : ℝ) ≤ 8199 / 8200) ∧
    ((0 : ℝ) ≤ (1 + 1 / 1000000000 : ℝ)) ∧
    ((1 + 1 / 1000000000 : ℝ) * (8199 / 8200) ≤ 8299 / 8300) ∧
    ((56 : ℝ) ≤ 32768) ∧
    ((8299 / 8300 : ℝ) * (1 + 1 / 1000000000) ≤ 9999 / 10000) ∧
    ((9999 / 10000 : ℝ) ≤ 65536) ∧
    ((9999 / 10000 : ℝ) + 1 / 137438953472 ≤ 1) ∧ ((9999 / 10000 : ℝ) ≤ 1) ∧
    ((2 : ℝ) * 56 ≤ 65536) ∧
    ((2 / 8110 : ℝ) ≤ 2 * (1 / 8105) - 1 / 137438953472) ∧
    ((0 : ℝ) ≤ 2 / 8110) ∧ ((1 : ℝ) + 2 / 8110 = 8112 / 8110) ∧
    ((1 / 5000 : ℝ) ≤ (1 - 8110 / 8112) - 1 / 100000000) := by norm_num
private theorem c_udyn3 :
    ((2 : ℝ) ^ (-13 : Int) ≤ 1 / 5000) ∧ ((1 : ℝ) ≤ (2 : ℝ) ^ (1 : Int)) ∧
    ((0 : ℝ) ≤ 1 / 80) ∧ ((1 / 80 : ℝ) ^ (2 : Nat) ≤ 1 / 5000) ∧
    ((2 : ℝ) ^ (-4 : Int) ≤ 1 / 10) ∧ ((9 / 10 : ℝ) + 1 / 10 ≤ 1) ∧
    ((1 / 100 : ℝ) ≤ (9 / 10 : ℝ) * (1 / 80)) ∧ ((0 : ℝ) ≤ 9 / 10) ∧
    ((1 : ℝ) * 56 ≤ 65536) ∧ ((8299 / 8300 : ℝ) ≤ ((1 - 1 / 10000 : ℚ) : ℝ)) := by norm_num
theorem unitDynamics_finite_and_contractive (nuLog : NuLogParam) (thetaLog : ThetaLogParam) :
    let dyn := UnitDynamics.compute nuLog thetaLog
    dyn.nu.Finite ∧ dyn.theta.Finite ∧ dyn.r.Finite ∧ dyn.cosTheta.Finite ∧
      dyn.sinTheta.Finite ∧ dyn.g.Finite ∧ dyn.phi.Finite ∧ dyn.s.Finite ∧
      dyn.gamma.Finite ∧ dyn.dgDNuLog.Finite ∧ dyn.dphiDNuLog.Finite ∧
      dyn.dgDThetaLog.Finite ∧ dyn.dphiDThetaLog.Finite ∧ dyn.dgammaDNuLog.Finite ∧
      0 < numerical64 dyn.r ∧ numerical64 dyn.r ≤ 1 - 1 / 10000 ∧
      ((numerical64 dyn.g : ℝ)) ^ 2 + ((numerical64 dyn.phi : ℝ)) ^ 2 ≤ (1 - 1 / 10000 : ℝ) ^ 2 ∧
      0 < numerical64 dyn.gamma ∧ 0 ≤ numerical64 dyn.dgammaDNuLog := by
  dsimp only [UnitDynamics.compute]
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15⟩ :=
    c_udyn1
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13, hb14, hb15⟩ :=
    c_udyn2
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10⟩ := c_udyn3
  have hNuB := nuLogParam_bounds nuLog
  have hThB := thetaLogParam_bounds thetaLog
  have hExpC := exp_clamp_numbers
  have hNuExp := expWide_of_clamped32 nuLog.value hNuB.1
    (lt_of_lt_of_le ha1 hNuB.2.1) (lt_of_le_of_lt hNuB.2.2 ha2)
  have hThExp := expWide_of_clamped32 thetaLog.value hThB.1
    (lt_of_lt_of_le ha3 hThB.2.1) (lt_of_le_of_lt hThB.2.2 ha2)
  let nu := Portable.expWide nuLog.value; let theta := Portable.expWide thetaLog.value
  have hRelLo : ∀ {v E : ℝ}, |v - E| ≤ (1 / 1000000000) * E →
      (1 - 1 / 1000000000 : ℝ) * E ≤ v := by
    intro v E h; rw [r_sub_mul, r_one_mul]; exact sub_le_of_abs_sub_le h
  have hRelHi : ∀ {v E : ℝ}, |v - E| ≤ (1 / 1000000000) * E →
      v ≤ (1 + 1 / 1000000000 : ℝ) * E := by
    intro v E h; rw [r_add_mul, r_one_mul]; exact le_add_of_abs_sub_le h
  have h2_41 : (2 : ℝ) ^ (-41 : Int) ≤ 1 / 1000000000 :=
    rtr (r2zpow_mono (int_le (b := -30))) ha4
  have hNuRel := rtr hNuExp.2 (rmul_r h2_41 (rlt_le (Real.exp_pos _)))
  have hThRel := rtr hThExp.2 (rmul_r h2_41 (rlt_le (Real.exp_pos _)))
  have hNuLo : (1 / 8105 : ℝ) < ((numerical64 nu : ℝ)) :=
    rle_lt ha5 (rtr_lt (rmul_lt_l
      (rtr_lt hExpC.1 (Real.exp_le_exp.mpr (rtr ha6 (rat_le_real hNuB.2.1)))) ha7)
      (hRelLo hNuRel))
  have hNuPos : (0 : ℝ) < ((numerical64 nu : ℝ)) := lt_trans ha8 hNuLo
  have hNuHi : ((numerical64 nu : ℝ)) < 56 :=
    rle_lt (hRelHi hNuRel) (rtr_lt (rmul_lt_l
      (rle_lt (Real.exp_le_exp.mpr (rtr (rat_le_real hNuB.2.2) ha9)) hExpC.2.1) ha10) ha11)
  have hThPos : (0 : ℝ) < ((numerical64 theta : ℝ)) :=
    rtr_lt (rmul_pos ha7 (lt_trans ha12
      (rtr_lt hExpC.2.2 (Real.exp_le_exp.mpr (rtr ha13 (rat_le_real hThB.2.1))))))
      (hRelLo hThRel)
  have hThHi : ((numerical64 theta : ℝ)) < 56 :=
    rle_lt (hRelHi hThRel) (rtr_lt (rmul_lt_l
      (rle_lt (Real.exp_le_exp.mpr (rtr (rat_le_real hThB.2.2) ha9)) hExpC.2.1) ha10) ha11)
  have hNegNuV := numerical64_negate nu hNuExp.1
  have hrP := expWide64_rel_error nu.negate (negate64_finite nu hNuExp.1)
    (real_le_rat (by
      rw [hNegNuV, rc_neg, rc_neg]; exact rtr (b := (-56 : ℝ)) ha14 (rneg_le (rlt_le hNuHi))))
    (real_le_rat (by rw [hNegNuV, rc_neg]; exact rtr (rneg_np (rlt_le hNuPos)) ha15))
  let r := expWide64 nu.negate
  have hExpNNu : Real.exp (-((numerical64 nu : ℝ))) ≤ 8199 / 8200 := by
    have h1 := rtr (Real.exp_le_exp.mpr (rneg_le (rlt_le hNuLo))) (real_exp_neg_le (1 / 8105) hb1)
    rw [hb2, one_div_div] at h1; exact rtr h1 hb3
  have hrLe8300 : ((numerical64 r : ℝ)) ≤ 8299 / 8300 :=
    rtr (hRelHi (by have h := hrP.2.2; rw [hNegNuV, rc_neg] at h; exact h))
      (rtr (rmul_l hExpNNu hb4) hb5)
  have hrPosR : (0 : ℝ) < ((numerical64 r : ℝ)) := rc_pos.mpr hrP.2.1
  have hsc := sincosWide_error_and_unit_circle theta hThExp.1
    (rabs_of_nn_le (rlt_le hThPos) (rtr (rlt_le hThHi) hb6))
  let sc := sincosWide theta
  have hScMul : ∀ (v : Binary64) (t : ℝ), v.Finite → |t| ≤ 1 →
      |((numerical64 v : ℝ)) - t| ≤ 1 / 1000000000 →
      (r.mul v).Finite ∧
        |((numerical64 (r.mul v) : ℝ)) - ((numerical64 r : ℝ)) * ((numerical64 v : ℝ))| ≤
          1 / 137438953472 ∧
        |((numerical64 (r.mul v) : ℝ))| ≤ 1 ∧
        |((numerical64 r : ℝ)) * ((numerical64 v : ℝ))| ≤ 1 := by
    intro v t hv ht he
    have hrv : |((numerical64 r : ℝ)) * ((numerical64 v : ℝ))| ≤ 9999 / 10000 :=
      rtr (abs_mul_le (rabs_of_nn_le (rlt_le hrPosR) hrLe8300) (abs_le_of_sub_le he ht)) hb7
    have hm := b64_mul_self r v hrP.1 hv (rtr hrv hb8)
    exact ⟨hm.1, hm.2, rtr (abs_le_of_sub_le hm.2 hrv) hb9, rtr hrv hb10⟩
  have hgP :=
    hScMul sc.1 (Real.cos ((numerical64 theta : ℝ))) hsc.1 (Real.abs_cos_le_one _) hsc.2.2.1
  have hphiP :=
    hScMul sc.2 (Real.sin ((numerical64 theta : ℝ))) hsc.2.1 (Real.abs_sin_le_one _) hsc.2.2.2.1
  let g := r.mul sc.1; let phi := r.mul sc.2
  have hSpec := unitDynamics_spec_bound r sc.1 sc.2 g phi hrPosR hrLe8300 hsc.2.2.2.2
    hgP.2.1 hgP.2.2.1 hgP.2.2.2 hphiP.2.1 hphiP.2.2.1 hphiP.2.2.2
  have hTwoNu := b64_mul_nonneg two64 nu (b64_fin_of_ble two64) hNuExp.1
    (by rw [two64_r]; exact r0le2) (rlt_le hNuPos)
    (by rw [two64_r]; exact rtr (rmul_l (rlt_le hNuHi) r0le2) hb11)
  have hTwoNuLo : (2 / 8110 : ℝ) ≤ ((numerical64 (two64.mul nu) : ℝ)) := by
    have hE := hTwoNu.2.2; rw [two64_r] at hE
    exact rtr hb12 (rtr (rsub_r (rmul_l (rlt_le hNuLo) r0le2) _) (sub_le_of_abs_sub_le hE))
  have hsP := expm1NegWide_core (two64.mul nu) hTwoNu.1
    (real_le_rat (by rw [rc_0]; exact hTwoNu.2.1))
  let s := expm1NegWide (two64.mul nu)
  have hsLo : (1 / 5000 : ℝ) ≤ ((numerical64 s : ℝ)) := by
    have hExp2 := rtr (Real.exp_le_exp.mpr (rneg_le hTwoNuLo)) (real_exp_neg_le (2 / 8110) hb13)
    rw [hb14, one_div_div] at hExp2
    exact rtr hb15 (rtr (rsub_r (rsub_l hExp2 1) _) (sub_le_of_abs_sub_le hsP.2.2.2))
  have hGamP := sqrtWide_normal_error s hsP.1
    (rtr (rtr (r2zpow_mono (int_le (b := -13))) hc1) hsLo)
    (rtr (by have h := rat_le_real hsP.2.2.1; rwa [rc_1] at h)
      (rtr hc2 (r2zpow_mono (int_le (a := 1) (b := 200)))))
  let gamma := sqrtWide s
  have hGamLo : (1 / 100 : ℝ) ≤ ((numerical64 gamma : ℝ)) := by
    have hSub : (1 - (2 : ℝ) ^ (-33 : Int)) * Real.sqrt ((numerical64 s : ℝ)) ≤
        ((numerical64 gamma : ℝ)) := by
      rw [r_sub_mul, r_one_mul]; exact sub_le_of_abs_sub_le hGamP.2.2
    have hSq : (1 / 80 : ℝ) ≤ Real.sqrt ((numerical64 s : ℝ)) := by
      rw [← Real.sqrt_sq hc3]; exact Real.sqrt_le_sqrt (rtr hc4 hsLo)
    have h33 : (2 : ℝ) ^ (-33 : Int) ≤ 1 / 10 := rtr (r2zpow_mono (int_le (b := -4))) hc5
    have hCoeff : (9 / 10 : ℝ) ≤ 1 - (2 : ℝ) ^ (-33 : Int) :=
      le_sub_iff_add_le.mpr (rtr (radd (rle_rfl _) h33) hc6)
    exact rtr hc7 (rtr (rmul hCoeff hSq hc3 (rtr hc8 hCoeff)) hSub)
  have hMulF : ∀ (a b : Binary64), a.Finite → b.Finite → |((numerical64 a : ℝ))| ≤ 1 →
      |((numerical64 b : ℝ))| ≤ 56 → (a.mul b).Finite :=
    fun a b ha hb haB hbB => (b64_mul_self a b ha hb (rtr (abs_mul_le haB hbB) hc9)).1
  have hNegF : ∀ (a b : Binary64), a.Finite → b.Finite → |((numerical64 a : ℝ))| ≤ 1 →
      0 < ((numerical64 b : ℝ)) → ((numerical64 b : ℝ)) < 56 → (a.negate.mul b).Finite :=
    fun a b ha hb haB hb0 hb1 =>
      hMulF a.negate b (negate64_finite a ha) hb
        (by rw [numerical64_negate a ha, rc_neg, rabs_neg]; exact haB)
        (rabs_of_nn_le (rlt_le hb0) (rlt_le hb1))
  have hdgamP := dgammaDNuLogWide_finite_nonneg nu r gamma hNuExp.1 hrP.1 hGamP.1
    hNuLo hNuHi hrP.2.1 hrLe8300 hGamP.2.1 hGamLo
  exact ⟨hNuExp.1, hThExp.1, hrP.1, hsc.1, hsc.2.1, hgP.1, hphiP.1, hsP.1, hGamP.1,
    hNegF g nu hgP.1 hNuExp.1 hgP.2.2.1 hNuPos hNuHi,
    hNegF phi nu hphiP.1 hNuExp.1 hphiP.2.2.1 hNuPos hNuHi,
    hNegF phi theta hphiP.1 hThExp.1 hphiP.2.2.1 hThPos hThHi,
    hMulF g theta hgP.1 hThExp.1 hgP.2.2.1 (rabs_of_nn_le (rlt_le hThPos) (rlt_le hThHi)),
    hdgamP.1, hrP.2.1, real_le_rat (rtr hrLe8300 hc10), hSpec, hGamP.2.1, hdgamP.2⟩
theorem linearCheckpoint_roundtrip_and_canonical (units inputDim : Nat) :
    (linearCheckpointFormat units inputDim).Exact ∧
      ∀ cp, ((linearCheckpointFormat units inputDim).encode cp).length ≤
        (linearCheckpointFormat_boundedExact units inputDim).bounds.maxBytes :=
  ⟨(linearCheckpointFormat_boundedExact units inputDim).exact,
    (linearCheckpointFormat_boundedExact units inputDim).encodedBounded⟩
theorem nonLinearCheckpoint_roundtrip_and_canonical (units inputDim : Nat) :
    (nonLinearCheckpointFormat units inputDim).Exact ∧
      ∀ cp, ((nonLinearCheckpointFormat units inputDim).encode cp).length ≤
        (nonLinearCheckpointFormat_boundedExact units inputDim).bounds.maxBytes :=
  ⟨(nonLinearCheckpointFormat_boundedExact units inputDim).exact,
    (nonLinearCheckpointFormat_boundedExact units inputDim).encodedBounded⟩
theorem nuLogParam_decode_refuses_illegal (raw : Binary32) (suffix : List UInt8)
    (hIllegal : ¬ nuLogRange.Contains raw) :
    nuLogParamFormat.decode (binary32Format.encode raw ++ suffix) = none := by
  unfold nuLogParamFormat Checkpoint.Format.filterMap NuLogParam.admit
  dsimp only; rw [binary32Format_boundedExact.exact.lawful raw suffix]
  simp only [Bind.bind, Option.bind_some, Bounded32.admit, dite_eq_right hIllegal, Option.bind_none]
theorem thetaLogParam_decode_refuses_illegal (raw : Binary32) (suffix : List UInt8)
    (hIllegal : ¬ thetaLogRange.Contains raw) :
    thetaLogParamFormat.decode (binary32Format.encode raw ++ suffix) = none := by
  unfold thetaLogParamFormat Checkpoint.Format.filterMap ThetaLogParam.admit
  dsimp only; rw [binary32Format_boundedExact.exact.lawful raw suffix]
  simp only [Bind.bind, Option.bind_some, Bounded32.admit, dite_eq_right hIllegal, Option.bind_none]
theorem linearStep_work_linear (act : PostActivation) {units inputDim : Nat}
    (params : Params units inputDim) (state : LinearState units inputDim)
    (x : Vector Binary32 inputDim) :
    (linearStepCosted act params state x).Within (fun _ => 1)
      (11 + 30 * units + 10 * (units * inputDim)) :=
  CostedWith.Within.mono (linearStepCosted_within act params state x (fun _ => 1))
    (linearStepWork_unit_bound units inputDim)
theorem nonLinearStep_work_linear (act : RecurrentActivation) {units inputDim : Nat}
    (params : Params units inputDim) (state : NonLinearState units inputDim)
    (x : Vector Binary32 inputDim) :
    (nonLinearStepCosted act params state x).Within (fun _ => 1)
      (13 + 36 * units + 14 * (units * inputDim)) :=
  CostedWith.Within.mono (nonLinearStepCosted_within act params state x (fun _ => 1))
    (nonLinearStepWork_unit_bound units inputDim)
theorem linearBackward_dx_trace_independent {units inputDim : Nat}
    (act : PostActivation) (params : Params units inputDim)
    (s1 s2 : LinearState units inputDim) (dy1 dy2 : Vector Binary32 units)
    (hh1 : s1.h1 = s2.h1) (hh2 : s1.h2 = s2.h2) :
    (linearBackward act params s1 dy1 dy2).2.dxInstantaneous =
      (linearBackward act params s2 dy1 dy2).2.dxInstantaneous := by
  unfold linearBackward linearBackwardCosted
  simp only [CostedWith.bind_val, CostedWith.pure_val]
  rw [hh1, hh2]
theorem nonLinearBackward_dx_trace_independent {units inputDim : Nat}
    (params : Params units inputDim) (s1 s2 : NonLinearState units inputDim)
    (stepOut : NonLinearStepOutput units) (dy1 dy2 : Vector Binary32 units) :
    (nonLinearBackward params s1 stepOut dy1 dy2).2.dxInstantaneous =
      (nonLinearBackward params s2 stepOut dy1 dy2).2.dxInstantaneous := by
  unfold nonLinearBackward nonLinearBackwardCosted
  simp only [CostedWith.bind_val, CostedWith.pure_val]
theorem spatialTemporalBoundary_enforced {units inputDim : Nat}
    (act : PostActivation) (params : Params units inputDim)
    (s1 s2 : LinearState units inputDim) (nl1 nl2 : NonLinearState units inputDim)
    (stepOut : NonLinearStepOutput units) (dy1 dy2 : Vector Binary32 units) :
    let lb := (linearBackward act params s1 dy1 dy2).2
    let nlb := (nonLinearBackward params nl1 stepOut dy1 dy2).2
    lb.stopGradientOnPrevState = true ∧ lb.temporalCreditToInput = false ∧
      nlb.stopGradientOnPrevState = true ∧ nlb.temporalCreditToInput = false ∧
      (s1.h1 = s2.h1 → s1.h2 = s2.h2 →
        (linearBackward act params s1 dy1 dy2).2.dxInstantaneous =
          (linearBackward act params s2 dy1 dy2).2.dxInstantaneous) ∧
      (nonLinearBackward params nl1 stepOut dy1 dy2).2.dxInstantaneous =
        (nonLinearBackward params nl2 stepOut dy1 dy2).2.dxInstantaneous :=
  ⟨(linearBackward act params s1 dy1 dy2).2.stopGradientEnforced,
   (linearBackward act params s1 dy1 dy2).2.instantaneousOnly,
   (nonLinearBackward params nl1 stepOut dy1 dy2).2.stopGradientEnforced,
   (nonLinearBackward params nl1 stepOut dy1 dy2).2.instantaneousOnly,
   fun hh1 hh2 => linearBackward_dx_trace_independent act params s1 s2 dy1 dy2 hh1 hh2,
   nonLinearBackward_dx_trace_independent params nl1 nl2 stepOut dy1 dy2⟩
private theorem c_act :
    ((1 : ℚ) ≤ 65536) ∧ ((1 : ℝ) + 2 ≤ 65536) ∧
    ((-104 : ℚ) < -40) ∧ ((40 : ℚ) ≤ 89) ∧ ((0 : ℚ) ≤ 89) ∧
    ((0 : ℝ) ≤ (1 / 1000000000 : ℝ)) ∧ ((1 : ℝ) + 1 / 1000000000 ≤ 2) ∧
    ((1 / 34359738368 : ℝ) + (1 / 1000000000 + (1 / 1000000000 + 1 / 137438953472)) ≤
      1 / 100000000) ∧
    ((1 / 34359738368 : ℝ) + (0 + (1 / 1000000000 + 1 / 137438953472)) ≤ 1 / 100000000) ∧
    (((-40 : ℚ) : ℝ) ≤ -40) ∧ ((40 : ℝ) ≤ ((40 : ℚ) : ℝ)) ∧
    ((1 / 1000000000000 : ℝ) ≤ 1 / 100000000) ∧
    (((20 : ℚ) : ℝ) ≤ 20) ∧ ((2 : ℝ) * 20 ≤ 65536) ∧ ((2 : ℝ) ≤ 65536) ∧
    (((0 : ℝ) + 0 + 1 / 137438953472) + (1 / 100000000 + 1 / 137438953472) ≤
      1 / 100000000 + 2 / 137438953472) ∧
    ((1 / 34359738368 : ℝ) +
      ((1 / 100000000 + 1 / 137438953472) + (1 / 100000000 + 2 / 137438953472)) ≤
      3 / 100000000) ∧
    ((20 : ℝ) ≤ ((20 : ℚ) : ℝ)) ∧ ((40 : ℝ) ≤ 2 * 20) ∧
    ((2 : ℝ) * (1 / 1000000000000) ≤ 3 / 100000000) ∧ ((0 : ℝ) ≤ 3 / 100000000) := by norm_num
private theorem b64_div_unit_bounds (num den : Binary64) (hNumF : num.Finite) (hDenF : den.Finite)
    (hNum0 : 0 ≤ numerical64 num) (hDen1 : 1 ≤ numerical64 den)
    (hLe : numerical64 num ≤ numerical64 den) :
    (num.div den).Finite ∧ 0 ≤ numerical64 (num.div den) ∧ numerical64 (num.div den) ≤ 1 ∧
      |((numerical64 (num.div den) : ℝ)) - ((numerical64 num : ℝ)) / ((numerical64 den : ℝ))| ≤
        1 / 34359738368 := by
  have hDenPos : (0 : ℚ) < numerical64 den := lt_of_lt_of_le q0lt1 hDen1
  have hDivQ : |numerical64 num / numerical64 den| ≤ 65536 := by
    rw [qabs_of_nn (div_nonneg hNum0 (le_of_lt hDenPos))]
    exact qtr ((div_le_one hDenPos).mpr hLe) c_act.1
  have hDiv := binary64_div_finite_error num den hNumF hDenF (ne_of_gt hDenPos) hDivQ
  have hR := binary64_div_roundNearestEven num den hNumF hDenF (ne_of_gt hDenPos) hDiv.1
  have hDenRPos : (0 : ℝ) < ((numerical64 den : ℝ)) := rc_pos.mpr hDenPos
  have hLo := roundNearestEven_mono Format.binary64
    (rdiv_nn (rc_nn.mpr hNum0) (rlt_le hDenRPos))
  have hHi := roundNearestEven_mono Format.binary64 ((div_le_one hDenRPos).mpr (rat_le_real hLe))
  rw [roundNearestEven_zero] at hLo; rw [round64_one] at hHi
  have hErr : |((numerical64 (num.div den) : ℝ)) - ((numerical64 num : ℝ)) /
      ((numerical64 den : ℝ))| ≤ 1 / 34359738368 := by
    have h := rat_abs_le hDiv.2; rw [rc_sub, rc_div, c_eps64_cast.2.2] at h; exact h
  exact ⟨hDiv.1, real_le_rat (by rw [rc_0, hR]; exact hLo),
    real_le_rat (by rw [rc_1, hR]; exact hHi), hErr⟩
private theorem frac_div_err (a b A B ea eb : ℝ) (hb : 1 ≤ b) (hB : 1 ≤ B)
    (hA0 : 0 ≤ A) (hAle : A ≤ B) (hea : |a - A| ≤ ea) (heb : |b - B| ≤ eb) :
    |a / b - A / B| ≤ ea + eb := by
  have hbPos : 0 < b := rtr_lt r0lt1 hb
  have hBPos : 0 < B := rtr_lt r0lt1 hB
  have hEq : a / b - A / B = ((a - A) * B - A * (b - B)) / (b * B) := by
    rw [div_sub_div _ _ (r_ne_gt hbPos) (r_ne_gt hBPos), r_sub_mul, r_mul_sub,
      sub_sub_sub_cancel_right, r_mul_comm A b]
  rw [hEq, rabs_div, rabs_of_pos (rmul_pos hbPos hBPos), rdiv_le_iff (rmul_pos hbPos hBPos)]
  have h1 : |(a - A) * B - A * (b - B)| ≤ |a - A| * B + A * |b - B| := by
    have ht := rabs_sub ((a - A) * B) (A * (b - B))
    rw [rabs_mul, rabs_mul, rabs_of_pos hBPos, rabs_of_nn hA0] at ht; exact ht
  have h2 : |a - A| * B + A * |b - B| ≤ (ea + eb) * B := by
    rw [r_add_mul]
    exact radd (rmul_r hea (rlt_le hBPos)) (by
      rw [r_mul_comm eb B]; exact rmul hAle heb (rabs_nn _) (rlt_le hBPos))
  have hEaEb : 0 ≤ ea + eb := radd_nn (rtr (rabs_nn _) hea) (rtr (rabs_nn _) heb)
  exact rtr h1 (rtr h2 (rmul_l (le_mul_of_one_le_left (rlt_le hBPos) hb) hEaEb))
private theorem b64_one_add_pos (e : Binary64) (heF : e.Finite) (hePos : 0 < numerical64 e)
    (heHi : ((numerical64 e : ℝ)) ≤ 2) :
    (one64.add e).Finite ∧ 1 ≤ numerical64 (one64.add e) ∧
      numerical64 e ≤ numerical64 (one64.add e) ∧
      |((numerical64 (one64.add e) : ℝ)) - (1 + ((numerical64 e : ℝ)))| ≤ 1 / 137438953472 := by
  have heRPos : (0 : ℝ) < ((numerical64 e : ℝ)) := rc_pos.mpr hePos
  have hAdd := b64_add_err one64 e (b64_fin_of_ble one64) heF 1 ((numerical64 e : ℝ)) 0 0
    (by rw [one64_r]; exact rsub_self_abs 1) (rsub_self_abs _)
    (by
      rw [one64_r]
      exact rabs_of_nn_le (rlt_le (radd_pos r0lt1 heRPos)) (rtr (radd (rle_rfl _) heHi) c_act.2.1))
  have hR := binary64_add_roundNearestEven one64 e (b64_fin_of_ble one64) heF hAdd.1
  rw [one64_r] at hR
  have hGe1 := roundNearestEven_mono Format.binary64
    (le_add_of_nonneg_right (a := (1 : ℝ)) (rlt_le heRPos))
  rw [round64_one] at hGe1
  have hGeE := roundNearestEven_mono Format.binary64
    (le_add_of_nonneg_left (a := ((numerical64 e : ℝ))) r0le1)
  rw [round64_self e heF] at hGeE
  have h := hAdd.2; rw [r_zero_add, r_zero_add] at h
  exact ⟨hAdd.1, real_le_rat (by rw [rc_1, hR]; exact hGe1),
    real_le_rat (by rw [hR]; exact hGeE), h⟩
theorem sigmoidWide64_finite_bounds_and_error (x : Binary64) (hfin : x.Finite) :
    (sigmoidWide64 x).Finite ∧ 0 ≤ numerical64 (sigmoidWide64 x) ∧
      numerical64 (sigmoidWide64 x) ≤ 1 ∧
      |((numerical64 (sigmoidWide64 x) : ℝ)) - realSigmoid ((numerical64 x : ℝ))| ≤
        1 / 100000000 := by
  obtain ⟨_, _, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, _, _, _, _, _, _, _, _, _⟩ :=
    c_act
  unfold sigmoidWide64
  simp only [binary64_finite_not_nan x hfin, Bool.false_eq_true, ↓reduceIte]
  by_cases hHi : numerical64 x < 40
  · simp only [b64_less_true hfin (b64_fin_of_ble forty64) forty64_val hHi, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    have hNeg40F : forty64.negate.Finite := negate64_finite forty64 (b64_fin_of_ble forty64)
    have hNeg40V : numerical64 forty64.negate = -40 :=
      (numerical64_negate forty64 (b64_fin_of_ble forty64)).trans (congrArg Neg.neg forty64_val)
    by_cases hLo : -40 < numerical64 x
    · simp only [b64_less_true hNeg40F hfin rfl (by rw [hNeg40V]; exact hLo), Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hNeg : numerical64 x < 0
      · simp only [b64_less_true hfin (b64_fin_of_ble zero64) zero64_val hNeg, ↓reduceIte]
        have hExp := expWide64_rel_error x hfin
          (le_of_lt (lt_trans hc3 hLo)) (qtr (le_of_lt hHi) hc4)
        let e := expWide64 x
        have hExLt1 : Real.exp ((numerical64 x : ℝ)) < 1 :=
          Real.exp_lt_one_iff.mpr (rc_lt_zero.mpr hNeg)
        have heErr : |((numerical64 e : ℝ)) - Real.exp ((numerical64 x : ℝ))| ≤ 1 / 1000000000 :=
          rtr hExp.2.2 (mul_le_of_le_one_right hc6 (rlt_le hExLt1))
        have heHi : ((numerical64 e : ℝ)) ≤ 2 :=
          rtr (le_add_of_abs_sub_le heErr) (rtr (radd (rlt_le hExLt1) (rle_rfl _)) hc7)
        have hDen := b64_one_add_pos e hExp.1 hExp.2.1 heHi
        let d := one64.add e
        have hDiv := b64_div_unit_bounds e d hExp.1 hDen.1 (le_of_lt hExp.2.1) hDen.2.1 hDen.2.2.1
        have hdErr : |((numerical64 d : ℝ)) - (1 + Real.exp ((numerical64 x : ℝ)))| ≤
            1 / 1000000000 + 1 / 137438953472 := by
          rw [r_add_comm (1 / 1000000000 : ℝ)]
          exact abs_tri hDen.2.2.2 (by rw [add_sub_add_left_eq_sub]; exact heErr)
        have hFrac := frac_div_err ((numerical64 e : ℝ)) ((numerical64 d : ℝ))
          (Real.exp ((numerical64 x : ℝ))) (1 + Real.exp ((numerical64 x : ℝ)))
          (1 / 1000000000) (1 / 1000000000 + 1 / 137438953472)
          (by have h := rat_le_real hDen.2.1; rwa [rc_1] at h)
          (le_add_of_nonneg_right (rlt_le (Real.exp_pos _)))
          (rlt_le (Real.exp_pos _)) (le_add_of_nonneg_left r0le1) heErr hdErr
        exact ⟨hDiv.1, hDiv.2.1, hDiv.2.2.1, by
          rw [realSigmoid_eq_exp_div]; exact rtr (abs_tri hDiv.2.2.2 hFrac) hc8⟩
      · simp only [b64_less_false hfin (b64_fin_of_ble zero64) zero64_val hNeg,
          Bool.false_eq_true, ↓reduceIte]
        have hNegV := numerical64_negate x hfin
        have hExp := expWide64_rel_error x.negate (negate64_finite x hfin)
          (by rw [hNegV]; exact le_of_lt (lt_trans hc3 (neg_lt_neg hHi)))
          (by rw [hNegV]; exact qtr (qneg_np (not_lt.mp hNeg)) hc5)
        let e := expWide64 x.negate
        have hExLe1 : Real.exp (-((numerical64 x : ℝ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (rneg_np (rc_nn.mpr (not_lt.mp hNeg)))
        have heErr : |((numerical64 e : ℝ)) - Real.exp (-((numerical64 x : ℝ)))| ≤
            1 / 1000000000 := by
          have hE := hExp.2.2; rw [hNegV, rc_neg] at hE
          exact rtr hE (mul_le_of_le_one_right hc6 hExLe1)
        have heHi : ((numerical64 e : ℝ)) ≤ 2 :=
          rtr (le_add_of_abs_sub_le heErr) (rtr (radd hExLe1 (rle_rfl _)) hc7)
        have hDen := b64_one_add_pos e hExp.1 hExp.2.1 heHi
        let d := one64.add e
        have hDiv := b64_div_unit_bounds one64 d (b64_fin_of_ble one64) hDen.1
          (by rw [one64_val]; exact q0le1) hDen.2.1 (by rw [one64_val]; exact hDen.2.1)
        have hdErr : |((numerical64 d : ℝ)) - (1 + Real.exp (-((numerical64 x : ℝ))))| ≤
            1 / 1000000000 + 1 / 137438953472 := by
          rw [r_add_comm (1 / 1000000000 : ℝ)]
          exact abs_tri hDen.2.2.2 (by rw [add_sub_add_left_eq_sub]; exact heErr)
        have hFrac := frac_div_err ((numerical64 one64 : ℝ)) ((numerical64 d : ℝ))
          1 (1 + Real.exp (-((numerical64 x : ℝ)))) 0 (1 / 1000000000 + 1 / 137438953472)
          (by have h := rat_le_real hDen.2.1; rwa [rc_1] at h)
          (le_add_of_nonneg_right (rlt_le (Real.exp_pos _)))
          r0le1 (le_add_of_nonneg_right (rlt_le (Real.exp_pos _)))
          (by rw [one64_r]; exact rsub_self_abs 1) hdErr
        exact ⟨hDiv.1, hDiv.2.1, hDiv.2.2.1, by
          rw [realSigmoid_eq_div]; exact rtr (abs_tri hDiv.2.2.2 hFrac) hc9⟩
    · simp only [b64_less_false hNeg40F hfin rfl (by rw [hNeg40V]; exact hLo), Bool.not_false,
        ↓reduceIte]
      rw [zero64_val]; refine ⟨b64_fin_of_ble zero64, qle_rfl 0, q0le1, ?_⟩
      rw [rc_0, zero_sub, rabs_neg, rabs_of_pos (realSigmoid_pos _), realSigmoid_eq_exp_div]
      exact rtr (rdiv_le_self (rlt_le (Real.exp_pos _))
        (le_add_of_nonneg_right (rlt_le (Real.exp_pos _))))
        (rtr (Real.exp_le_exp.mpr (rtr (rat_le_real (not_lt.mp hLo)) hc10))
          (rtr exp_neg_forty_le hc12))
  · simp only [b64_less_false hfin (b64_fin_of_ble forty64) forty64_val hHi, Bool.not_false,
      ↓reduceIte]
    rw [one64_val]; refine ⟨b64_fin_of_ble one64, q0le1, qle_rfl 1, ?_⟩
    rw [rc_1, rabs_of_pos (sub_pos.mpr (realSigmoid_lt_one _)), realSigmoid_eq_div]
    have hExpPos := Real.exp_pos (-((numerical64 x : ℝ)))
    have hDiff : 1 - 1 / (1 + Real.exp (-((numerical64 x : ℝ)))) ≤
        Real.exp (-((numerical64 x : ℝ))) := by
      rw [one_sub_div (r_ne_gt (radd_pos r0lt1 hExpPos)), r_add_sub_cancel_l]
      exact rdiv_le_self (rlt_le hExpPos) (le_add_of_nonneg_right (rlt_le hExpPos))
    exact rtr hDiff (rtr (Real.exp_le_exp.mpr (rneg_le (rtr hc11 (rat_le_real (not_lt.mp hHi)))))
      (rtr exp_neg_forty_le hc12))
private theorem exp_neg_lipschitz {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have hOne : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.exp (-u) - Real.exp (-v) ≤ v - u := by
    intro u v hu huv
    have hDiff : Real.exp (-u) - Real.exp (-v) =
        Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
      rw [r_mul_sub, r_mul_one, ← Real.exp_add, r_neg_sub, sub_eq_add_neg u v, neg_add_cancel_left]
    have h1 : 1 - Real.exp (-(v - u)) ≤ v - u := by
      have h := Real.add_one_le_exp (-(v - u))
      rw [r_add_comm, ← sub_eq_add_neg] at h; exact sub_le_comm.mp h
    rw [hDiff]
    exact rtr (mul_le_of_le_one_left
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (rneg_np (sub_nonneg.mpr huv))))
      (Real.exp_le_one_iff.mpr (rneg_np hu))) h1
  rcases le_total a b with hab | hba
  · rw [rabs_of_nn (sub_nonneg.mpr (Real.exp_le_exp.mpr (rneg_le hab))),
      rabs_of_np (sub_nonpos.mpr hab), r_neg_sub]
    exact hOne a b ha hab
  · rw [rabs_of_np (sub_nonpos.mpr (Real.exp_le_exp.mpr (rneg_le hba))), r_neg_sub,
      rabs_of_nn (sub_nonneg.mpr hba)]
    exact hOne b a hb hba
private theorem tanhMagnitudeWide64_bounds_and_error (a : Binary64) (hfin : a.Finite)
    (hnn : 0 ≤ numerical64 a) :
    (tanhMagnitudeWide64 a).Finite ∧ 0 ≤ numerical64 (tanhMagnitudeWide64 a) ∧
      numerical64 (tanhMagnitudeWide64 a) ≤ 1 ∧
      |((numerical64 (tanhMagnitudeWide64 a) : ℝ)) - realTanh ((numerical64 a : ℝ))| ≤
        3 / 100000000 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, _⟩ := c_act
  unfold tanhMagnitudeWide64
  by_cases hLt : numerical64 a < 20
  · simp only [b64_less_true hfin (b64_fin_of_ble twenty64) twenty64_val hLt, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    have haR0 : (0 : ℝ) ≤ ((numerical64 a : ℝ)) := rc_nn.mpr hnn
    have haR20 : ((numerical64 a : ℝ)) < 20 := rtr_lt ((Rat.cast_lt (K := ℝ)).mpr hLt) ht1
    have hu := b64_mul_nonneg two64 a (b64_fin_of_ble two64) hfin
      (by rw [two64_r]; exact r0le2) haR0
      (by rw [two64_r]; exact rtr (rmul_l (rlt_le haR20) r0le2) ht2)
    let u := two64.mul a
    have hu0Q : 0 ≤ numerical64 u := real_le_rat (by rw [rc_0]; exact hu.2.1)
    have huErr : |((numerical64 u : ℝ)) - 2 * ((numerical64 a : ℝ))| ≤ 1 / 137438953472 := by
      have h := hu.2.2; rw [two64_r] at h; exact h
    have he := expm1NegWide_core u hu.1 hu0Q
    let e := expm1NegWide u
    have heExact : |((numerical64 e : ℝ)) - (1 - Real.exp (-(2 * ((numerical64 a : ℝ)))))| ≤
        1 / 100000000 + 1 / 137438953472 :=
      abs_tri he.2.2.2 (by
        rw [sub_sub_sub_cancel_left, rabs_sub_comm]
        exact rtr (exp_neg_lipschitz hu.2.1 (rmul_nn r0le2 haR0)) huErr)
    have heLe1R : ((numerical64 e : ℝ)) ≤ 1 := by
      have h := rat_le_real he.2.2.1; rwa [rc_1] at h
    have he0R : (0 : ℝ) ≤ ((numerical64 e : ℝ)) := rc_nn.mpr he.2.1
    have h2subE1 : (1 : ℝ) ≤ 2 - ((numerical64 e : ℝ)) :=
      le_sub_iff_add_le.mpr (rtr (radd (rle_rfl _) heLe1R) one_add_one_eq_two.le)
    have hSub := b64_sub_err two64 e (b64_fin_of_ble two64) he.1 2 ((numerical64 e : ℝ)) 0 0
      (by rw [two64_r]; exact rsub_self_abs 2) (rsub_self_abs _)
      (by rw [two64_r]; exact rabs_of_nn_le (rtr r0le1 h2subE1) (rtr (rsub_self_le he0R) ht3))
    let d := two64.sub e
    have hdR := binary64_sub_roundNearestEven two64 e (b64_fin_of_ble two64) he.1 hSub.1
    rw [two64_r] at hdR
    have hdGe1Q : 1 ≤ numerical64 d := by
      have hm := roundNearestEven_mono Format.binary64 h2subE1
      rw [round64_one] at hm
      exact real_le_rat (by rw [rc_1, hdR]; exact hm)
    have hDiv := b64_div_unit_bounds e d he.1 hSub.1 he.2.1 hdGe1Q (qtr he.2.2.1 hdGe1Q)
    have hdExact : |((numerical64 d : ℝ)) - (1 + Real.exp (-(2 * ((numerical64 a : ℝ)))))| ≤
        1 / 100000000 + 2 / 137438953472 := by
      have hStep2 : |(2 - ((numerical64 e : ℝ))) - (1 + Real.exp (-(2 * ((numerical64 a : ℝ)))))| ≤
          1 / 100000000 + 1 / 137438953472 := by
        have hId : (2 - ((numerical64 e : ℝ))) - (1 + Real.exp (-(2 * ((numerical64 a : ℝ))))) =
            -(((numerical64 e : ℝ)) - (1 - Real.exp (-(2 * ((numerical64 a : ℝ)))))) := by
          rw [r_neg_sub, ← one_add_one_eq_two, add_sub_assoc, sub_add_eq_sub_sub,
            r_add_sub_cancel_l, sub_right_comm]
        rw [hId, rabs_neg]; exact heExact
      exact rtr (abs_tri hSub.2 hStep2) ht4
    have hExpPos := Real.exp_pos (-(2 * ((numerical64 a : ℝ))))
    have hExpLe1 : Real.exp (-(2 * ((numerical64 a : ℝ)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (rneg_np (rmul_nn r0le2 haR0))
    have hFrac := frac_div_err ((numerical64 e : ℝ)) ((numerical64 d : ℝ))
      (1 - Real.exp (-(2 * ((numerical64 a : ℝ))))) (1 + Real.exp (-(2 * ((numerical64 a : ℝ)))))
      (1 / 100000000 + 1 / 137438953472) (1 / 100000000 + 2 / 137438953472)
      (by have h := rat_le_real hdGe1Q; rwa [rc_1] at h)
      (le_add_of_nonneg_right (rlt_le hExpPos)) (sub_nonneg.mpr hExpLe1)
      (rtr (rsub_self_le (rlt_le hExpPos)) (le_add_of_nonneg_right (rlt_le hExpPos)))
      heExact hdExact
    exact ⟨hDiv.1, hDiv.2.1, hDiv.2.2.1, by
      rw [realTanh_eq_neg_exp]; exact rtr (abs_tri hDiv.2.2.2 hFrac) ht5⟩
  · simp only [b64_less_false hfin (b64_fin_of_ble twenty64) twenty64_val hLt, Bool.not_false,
      ↓reduceIte, one64_val]
    refine ⟨b64_fin_of_ble one64, q0le1, qle_rfl 1, ?_⟩
    rw [rc_1, rabs_of_pos (sub_pos.mpr (realTanh_bounds _).2), realTanh_eq_neg_exp]
    have hExpPos := Real.exp_pos (-(2 * ((numerical64 a : ℝ))))
    have hDiff : 1 - (1 - Real.exp (-(2 * ((numerical64 a : ℝ))))) /
        (1 + Real.exp (-(2 * ((numerical64 a : ℝ))))) ≤
        2 * Real.exp (-(2 * ((numerical64 a : ℝ)))) := by
      rw [one_sub_div (r_ne_gt (radd_pos r0lt1 hExpPos)),
        sub_sub_eq_add_sub, r_add_assoc 1, r_add_sub_cancel_l, ← two_mul]
      exact rdiv_le_self (rmul_nn r0le2 (rlt_le hExpPos))
        (le_add_of_nonneg_right (rlt_le hExpPos))
    have haGe : (20 : ℝ) ≤ ((numerical64 a : ℝ)) := rtr ht6 (rat_le_real (not_lt.mp hLt))
    have h40 : (40 : ℝ) ≤ 2 * ((numerical64 a : ℝ)) := rtr ht7 (rmul_l haGe r0le2)
    exact rtr hDiff
      (rtr (rmul_l (rtr (Real.exp_le_exp.mpr (rneg_le h40)) exp_neg_forty_le) r0le2) ht8)
theorem tanhWide64_finite_bounds_and_error (x : Binary64) (hfin : x.Finite) :
    (tanhWide64 x).Finite ∧ -1 ≤ numerical64 (tanhWide64 x) ∧
      numerical64 (tanhWide64 x) ≤ 1 ∧
      |((numerical64 (tanhWide64 x) : ℝ)) - realTanh ((numerical64 x : ℝ))| ≤
        3 / 100000000 := by
  unfold tanhWide64
  simp only [binary64_finite_not_nan x hfin, Bool.false_eq_true, ↓reduceIte]
  by_cases hZero : isZero64 x = true
  · simp only [hZero, ↓reduceIte, zero64_val]
    rw [isZero64_eq_zero x hfin hZero]
    refine ⟨b64_fin_of_ble zero64, qneg_np q0le1, q0le1, ?_⟩
    unfold realTanh
    rw [rc_0, r_neg_zero, r_sub_self, zero_div, r_sub_self, rabs_zero]
    exact c_act.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · simp only [Bool.eq_false_iff.mpr hZero, Bool.false_eq_true, ↓reduceIte]
    have hAbsF := abs64_finite x hfin
    have hAbsV := numerical64_abs64 x hfin
    have hMag := tanhMagnitudeWide64_bounds_and_error (abs64 x) hAbsF
      (by rw [hAbsV]; exact qabs_nn _)
    let mag := tanhMagnitudeWide64 (abs64 x)
    by_cases hNeg : numerical64 x < 0
    · simp only [b64_less_true hfin (b64_fin_of_ble zero64) zero64_val hNeg, ↓reduceIte]
      have hNegF := negate64_finite mag hMag.1
      have hNegV := numerical64_negate mag hMag.1
      have hAbsNeg : ((numerical64 (abs64 x) : ℝ)) = -((numerical64 x : ℝ)) := by
        rw [hAbsV, abs_of_neg hNeg, rc_neg]
      have hErr := hMag.2.2.2
      rw [hAbsNeg, realTanh_odd] at hErr
      refine ⟨hNegF, by rw [hNegV]; exact qneg_le hMag.2.2.1,
        by rw [hNegV]; exact qtr (qneg_np hMag.2.1) q0le1, ?_⟩
      rw [hNegV, rc_neg, sub_eq_add_neg, ← neg_add, rabs_neg, ← sub_neg_eq_add]
      exact hErr
    · simp only [b64_less_false hfin (b64_fin_of_ble zero64) zero64_val hNeg,
        Bool.false_eq_true, ↓reduceIte]
      have hAbsPos : ((numerical64 (abs64 x) : ℝ)) = ((numerical64 x : ℝ)) :=
        congrArg Rat.cast (hAbsV.trans (qabs_of_nn (not_lt.mp hNeg)))
      refine ⟨hMag.1, qtr (qneg_np q0le1) hMag.2.1, hMag.2.2.1, ?_⟩
      rw [← hAbsPos]; exact hMag.2.2.2
theorem finite32Format_decode_refuses_nonfinite (raw : Binary32) (suffix : List UInt8)
    (hNonFin : ¬ raw.Finite) :
    finite32Format.decode (binary32Format.encode raw ++ suffix) = none := by
  unfold finite32Format Checkpoint.Format.filterMap Finite32.admit
  dsimp only; rw [binary32Format_boundedExact.exact.lawful raw suffix]
  simp only [Bind.bind, Option.bind_some, dite_eq_right hNonFin, Option.bind_none]
private theorem flatMap_binary32_length :
    ∀ ws : List Binary32, (ws.flatMap binary32Format.encode).length = 4 * ws.length
  | [] => rfl
  | w :: ws => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, flatMap_binary32_length ws]
    have hw : (binary32Format.encode w).length = 4 := Checkpoint.Codec.binary32Codec_length w
    omega
private def matrixToWords {units inputDim : Nat} (m : Vector (Vector Finite32 inputDim) units) :
    List Binary32 :=
  m.toList.flatMap fun row => row.toList.map Finite32.value
private theorem matrixToWords_spec {units inputDim : Nat}
    (m : Vector (Vector Finite32 inputDim) units) :
    (finiteMatrixFormat units inputDim).encode m =
      (matrixToWords m).flatMap binary32Format.encode ∧
    (matrixToWords m).length = units * inputDim ∧
    ∀ w ∈ matrixToWords m, w.Finite := by
  refine ⟨?_, ?_, ?_⟩
  · change m.toList.flatMap (fun row => row.toList.flatMap (fun f => binary32Format.encode f.value))
      = (m.toList.flatMap (fun row => row.toList.map Finite32.value)).flatMap binary32Format.encode
    rw [List.flatMap_assoc]
    exact List.flatMap_congr fun row _ => (List.flatMap_map _ _ _).symm
  · have hRow : ∀ rows : List (Vector Finite32 inputDim),
        (rows.flatMap fun row => row.toList.map Finite32.value).length =
          rows.length * inputDim := fun rows => by
      induction rows with
      | nil => exact (Nat.zero_mul inputDim).symm
      | cons r rs ih =>
        rw [List.flatMap_cons, List.length_append, List.length_map, Vector.length_toList,
          List.length_cons, ih, Nat.succ_mul, Nat.add_comm]
    exact (hRow m.toList).trans (congrArg (· * inputDim) m.length_toList)
  · intro w hw
    rcases List.mem_flatMap.mp hw with ⟨_, _, hmem⟩
    rcases List.mem_map.mp hmem with ⟨f, _, rfl⟩
    exact f.finite
private def paramsToWords {units inputDim : Nat} (p : Params units inputDim) : List Binary32 :=
  p.nuLog.toList.map Bounded32.value ++ p.thetaLog.toList.map Bounded32.value ++
    matrixToWords p.wx1 ++ matrixToWords p.wx2
private theorem paramsToWords_spec {units inputDim : Nat} (p : Params units inputDim) :
    (paramsFormat units inputDim).encode p = (paramsToWords p).flatMap binary32Format.encode ∧
    (paramsToWords p).length = 2 * units + 2 * (units * inputDim) ∧
    ∀ w ∈ paramsToWords p, w.Finite := by
  have h1 := matrixToWords_spec p.wx1; have h2 := matrixToWords_spec p.wx2
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [paramsFormat, Checkpoint.Format.map, Checkpoint.Format.filterMap,
      Checkpoint.Format.pair, Checkpoint.Format.vector, nuLogParamFormat, thetaLogParamFormat,
      paramsToWords]
    rw [h1.1, h2.1]
    simp only [List.flatMap_append, List.flatMap_map, List.append_assoc]
  · simp only [paramsToWords, List.length_append, List.length_map, Vector.length_toList,
      h1.2.1, h2.2.1]; omega
  · intro w hw
    rcases List.mem_append.mp hw with h123 | h4
    · rcases List.mem_append.mp h123 with h12 | h3
      · rcases List.mem_append.mp h12 with h1' | h2'
        · rcases List.mem_map.mp h1' with ⟨x, _, rfl⟩; exact x.legal.1
        · rcases List.mem_map.mp h2' with ⟨x, _, rfl⟩; exact x.legal.1
      · exact h1.2.2 w h3
    · exact h2.2.2 w h4
private def linearStateToWords {units inputDim : Nat} (s : LinearState units inputDim) :
    List Binary32 :=
  s.h1.toList.map Finite32.value ++ s.h2.toList.map Finite32.value ++
    s.dNu1.toList.map Finite32.value ++ s.dNu2.toList.map Finite32.value ++
    s.dTheta1.toList.map Finite32.value ++ s.dTheta2.toList.map Finite32.value ++
    matrixToWords s.dWxDiag ++ matrixToWords s.dWxCross
private theorem vec_fin_len {n : Nat} (v : Vector Finite32 n) :
    (v.toList.map Finite32.value).length = n := by
  rw [List.length_map, Vector.length_toList]
private theorem mem_vec_fin {n : Nat} (v : Vector Finite32 n) {w : Binary32}
    (hw : w ∈ v.toList.map Finite32.value) : w.Finite := by
  rcases List.mem_map.mp hw with ⟨x, _, rfl⟩; exact x.finite
private theorem linearStateToWords_spec {units inputDim : Nat} (s : LinearState units inputDim) :
    (linearStateFormat units inputDim).encode s =
      (linearStateToWords s).flatMap binary32Format.encode ∧
    (linearStateToWords s).length = 6 * units + 2 * (units * inputDim) ∧
    ∀ w ∈ linearStateToWords s, w.Finite := by
  have h1 := matrixToWords_spec s.dWxDiag; have h2 := matrixToWords_spec s.dWxCross
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [linearStateFormat, Checkpoint.Format.map, Checkpoint.Format.filterMap,
      Checkpoint.Format.pair, Checkpoint.Format.vector, finite32Format, linearStateToWords]
    rw [h1.1, h2.1]
    simp only [List.flatMap_append, List.flatMap_map, List.append_assoc]
  · unfold linearStateToWords
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      List.length_append, List.length_append, List.length_append,
      vec_fin_len, vec_fin_len, vec_fin_len, vec_fin_len, vec_fin_len, vec_fin_len, h1.2.1, h2.2.1]
    omega
  · intro w hw; unfold linearStateToWords at hw
    rcases List.mem_append.mp hw with hw | hx
    · rcases List.mem_append.mp hw with hw | hx
      · rcases List.mem_append.mp hw with hw | hx
        · rcases List.mem_append.mp hw with hw | hx
          · rcases List.mem_append.mp hw with hw | hx
            · rcases List.mem_append.mp hw with hw | hx
              · rcases List.mem_append.mp hw with hx | hx
                · exact mem_vec_fin _ hx
                · exact mem_vec_fin _ hx
              · exact mem_vec_fin _ hx
            · exact mem_vec_fin _ hx
          · exact mem_vec_fin _ hx
        · exact mem_vec_fin _ hx
      · exact h1.2.2 w hx
    · exact h2.2.2 w hx
private def nonLinearStateToWords {units inputDim : Nat} (s : NonLinearState units inputDim) :
    List Binary32 :=
  s.h1.toList.map Finite32.value ++ s.h2.toList.map Finite32.value ++
    s.dNu1.toList.map Finite32.value ++ s.dNu2.toList.map Finite32.value ++
    s.dTheta1.toList.map Finite32.value ++ s.dTheta2.toList.map Finite32.value ++
    matrixToWords s.dWx11 ++ matrixToWords s.dWx21 ++
    matrixToWords s.dWx12 ++ matrixToWords s.dWx22
private theorem nonLinearStateToWords_spec {units inputDim : Nat}
    (s : NonLinearState units inputDim) :
    (nonLinearStateFormat units inputDim).encode s =
      (nonLinearStateToWords s).flatMap binary32Format.encode ∧
    (nonLinearStateToWords s).length = 6 * units + 4 * (units * inputDim) ∧
    ∀ w ∈ nonLinearStateToWords s, w.Finite := by
  have h1 := matrixToWords_spec s.dWx11; have h2 := matrixToWords_spec s.dWx21
  have h3 := matrixToWords_spec s.dWx12; have h4 := matrixToWords_spec s.dWx22
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [nonLinearStateFormat, Checkpoint.Format.map, Checkpoint.Format.filterMap,
      Checkpoint.Format.pair, Checkpoint.Format.vector, finite32Format, nonLinearStateToWords]
    rw [h1.1, h2.1, h3.1, h4.1]
    simp only [List.flatMap_append, List.flatMap_map, List.append_assoc]
  · unfold nonLinearStateToWords
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      List.length_append, List.length_append, List.length_append, List.length_append,
      List.length_append, vec_fin_len, vec_fin_len, vec_fin_len, vec_fin_len, vec_fin_len,
      vec_fin_len, h1.2.1, h2.2.1, h3.2.1, h4.2.1]
    omega
  · intro w hw; unfold nonLinearStateToWords at hw
    rcases List.mem_append.mp hw with hw | hx
    · rcases List.mem_append.mp hw with hw | hx
      · rcases List.mem_append.mp hw with hw | hx
        · rcases List.mem_append.mp hw with hw | hx
          · rcases List.mem_append.mp hw with hw | hx
            · rcases List.mem_append.mp hw with hw | hx
              · rcases List.mem_append.mp hw with hw | hx
                · rcases List.mem_append.mp hw with hw | hx
                  · rcases List.mem_append.mp hw with hx | hx
                    · exact mem_vec_fin _ hx
                    · exact mem_vec_fin _ hx
                  · exact mem_vec_fin _ hx
                · exact mem_vec_fin _ hx
              · exact mem_vec_fin _ hx
            · exact mem_vec_fin _ hx
          · exact h1.2.2 w hx
        · exact h2.2.2 w hx
      · exact h3.2.2 w hx
    · exact h4.2.2 w hx
private theorem format_refuses_nonfinite_words {α : Type} (fmt : Checkpoint.Format α)
    (hCan : fmt.Canonical) (toWords : α → List Binary32) (n : Nat)
    (hEnc : ∀ x, fmt.encode x = (toWords x).flatMap binary32Format.encode)
    (hLen : ∀ x, (toWords x).length = n) (hFin : ∀ x w, w ∈ toWords x → w.Finite)
    (words : List Binary32) (hwLen : words.length = n) (hBad : ∃ w ∈ words, ¬ w.Finite) :
    (∀ suffix : List UInt8,
      fmt.decode (words.flatMap binary32Format.encode ++ suffix) = none) ∧
    (∀ (spec : Checkpoint.EnvelopeSpec), spec.maxPayloadBytes = 4 * n →
      let payload := words.flatMap binary32Format.encode
      let header := Checkpoint.envelopeHeaderFormat.encode
        ⟨spec.version, spec.schemaTag, payload.length.toUInt32⟩
      Checkpoint.decodeEnvelopeExact spec fmt (header ++ payload) = .error .invalidPayload) := by
  have hRaw : ∀ suffix : List UInt8,
      fmt.decode (words.flatMap binary32Format.encode ++ suffix) = none := by
    intro suffix
    cases hDec : fmt.decode (words.flatMap binary32Format.encode ++ suffix) with
    | none => rfl
    | some found =>
      obtain ⟨x, rest⟩ := found
      have hBytes := hCan _ x rest hDec
      rw [hEnc x] at hBytes
      have hL := Checkpoint.Format.decodeInto_lawful binary32Format_boundedExact.exact.lawful
        words suffix []
      have hR := Checkpoint.Format.decodeInto_lawful binary32Format_boundedExact.exact.lawful
        (toWords x) rest []
      rw [hwLen, hBytes] at hL
      rw [hLen x] at hR
      rw [hL] at hR
      simp only [List.reverse_nil, List.nil_append, Option.some.injEq, Prod.mk.injEq] at hR
      obtain ⟨w, hwMem, hwNonFin⟩ := hBad
      exact False.elim (hwNonFin (hFin x w (hR.1 ▸ hwMem)))
  refine ⟨hRaw, fun spec hMax => ?_⟩
  dsimp only
  set payload := words.flatMap binary32Format.encode
  have hPayLen : payload.length = spec.maxPayloadBytes := by
    rw [flatMap_binary32_length, hwLen, hMax]
  let env : Checkpoint.Envelope spec := ⟨payload, Nat.le_of_eq hPayLen⟩
  have hEnvFmt := (Checkpoint.envelopeFormat_exact spec).lawful env []
  have hEnvBytes := (Checkpoint.decodeEnvelopeBytes_ok_iff spec
    ((Checkpoint.envelopeFormat spec).encode env ++ []) env []).mpr hEnvFmt
  have hEncEq : (Checkpoint.envelopeFormat spec).encode env ++ [] =
      Checkpoint.envelopeHeaderFormat.encode
        ⟨spec.version, spec.schemaTag, payload.length.toUInt32⟩ ++ payload := by
    simp only [Checkpoint.envelopeFormat, Checkpoint.admittedEnvelopeHeaderFormat,
      Checkpoint.Format.filterMap, List.append_nil, env]
  rw [hEncEq] at hEnvBytes
  have hNone : fmt.decode payload = none := by
    have h0 := hRaw []; rw [List.append_nil] at h0; exact h0
  simp only [Checkpoint.decodeEnvelopeExact, hEnvBytes, Checkpoint.decodeEnvelopePayloadExact,
    env, hNone, bind, Except.bind, List.isEmpty_nil, ↓reduceIte]
theorem linearCheckpoint_refuses_nonfinite (units inputDim : Nat)
    (words : List Binary32) (hLen : words.length = linearCheckpointWords units inputDim)
    (hBad : ∃ w ∈ words, ¬ w.Finite) :
    (∀ suffix : List UInt8,
      (linearCheckpointFormat units inputDim).decode
        (words.flatMap binary32Format.encode ++ suffix) = none) ∧
    (∀ (fits : linearCheckpointMaxBytes units inputDim < 2 ^ 32),
      let payload := words.flatMap binary32Format.encode
      let header := Checkpoint.envelopeHeaderFormat.encode
        ⟨1, linearCheckpointSchemaTag, payload.length.toUInt32⟩
      Checkpoint.decodeEnvelopeExact (linearEnvelopeSpec units inputDim fits)
        (linearCheckpointFormat units inputDim) (header ++ payload) =
        .error .invalidPayload) := by
  have h := format_refuses_nonfinite_words (linearCheckpointFormat units inputDim)
    (linearCheckpointFormat_boundedExact units inputDim).exact.canonical
    (fun cp => paramsToWords cp.1 ++ linearStateToWords cp.2)
    (linearCheckpointWords units inputDim)
    (fun cp => by
      simp only [linearCheckpointFormat, Checkpoint.Format.pair, List.flatMap_append,
        (paramsToWords_spec cp.1).1, (linearStateToWords_spec cp.2).1])
    (fun cp => by
      simp only [List.length_append, (paramsToWords_spec cp.1).2.1,
        (linearStateToWords_spec cp.2).2.1, linearCheckpointWords]; omega)
    (fun cp w hw => by
      rcases List.mem_append.mp hw with h1 | h2
      · exact (paramsToWords_spec cp.1).2.2 w h1
      · exact (linearStateToWords_spec cp.2).2.2 w h2)
    words hLen hBad
  exact ⟨h.1, fun fits => h.2 (linearEnvelopeSpec units inputDim fits) rfl⟩
theorem nonLinearCheckpoint_refuses_nonfinite (units inputDim : Nat)
    (words : List Binary32) (hLen : words.length = nonLinearCheckpointWords units inputDim)
    (hBad : ∃ w ∈ words, ¬ w.Finite) :
    (∀ suffix : List UInt8,
      (nonLinearCheckpointFormat units inputDim).decode
        (words.flatMap binary32Format.encode ++ suffix) = none) ∧
    (∀ (fits : nonLinearCheckpointMaxBytes units inputDim < 2 ^ 32),
      let payload := words.flatMap binary32Format.encode
      let header := Checkpoint.envelopeHeaderFormat.encode
        ⟨1, nonLinearCheckpointSchemaTag, payload.length.toUInt32⟩
      Checkpoint.decodeEnvelopeExact (nonLinearEnvelopeSpec units inputDim fits)
        (nonLinearCheckpointFormat units inputDim) (header ++ payload) =
        .error .invalidPayload) := by
  have h := format_refuses_nonfinite_words (nonLinearCheckpointFormat units inputDim)
    (nonLinearCheckpointFormat_boundedExact units inputDim).exact.canonical
    (fun cp => paramsToWords cp.1 ++ nonLinearStateToWords cp.2)
    (nonLinearCheckpointWords units inputDim)
    (fun cp => by
      simp only [nonLinearCheckpointFormat, Checkpoint.Format.pair, List.flatMap_append,
        (paramsToWords_spec cp.1).1, (nonLinearStateToWords_spec cp.2).1])
    (fun cp => by
      simp only [List.length_append, (paramsToWords_spec cp.1).2.1,
        (nonLinearStateToWords_spec cp.2).2.1, nonLinearCheckpointWords]; omega)
    (fun cp w hw => by
      rcases List.mem_append.mp hw with h1 | h2
      · exact (paramsToWords_spec cp.1).2.2 w h1
      · exact (nonLinearStateToWords_spec cp.2).2.2 w h2)
    words hLen hBad
  exact ⟨h.1, fun fits => h.2 (nonLinearEnvelopeSpec units inputDim fits) rfl⟩
def EnvelopeExactBundle {α : Type} (spec : Checkpoint.EnvelopeSpec)
    (payload : Checkpoint.Format α) (envFmt : Checkpoint.Format α) : Prop :=
  payload.Exact ∧ envFmt.Exact ∧
    (∀ x : α, Checkpoint.decodeEnvelopeExact spec payload
      (Checkpoint.encodeEnvelope spec payload x) = .ok x) ∧
    (∀ bytes x, Checkpoint.decodeEnvelopeExact spec payload bytes = .ok x →
      bytes = Checkpoint.encodeEnvelope spec payload x)
theorem linearEnvelope_exact (units inputDim : Nat)
    (fits : linearCheckpointMaxBytes units inputDim < 2 ^ 32) :
    EnvelopeExactBundle (linearEnvelopeSpec units inputDim fits)
      (linearCheckpointFormat units inputDim)
      (linearEnvelopeFormat units inputDim fits) :=
  let hBe := linearCheckpointFormat_boundedExact units inputDim
  let hFits : hBe.bounds.maxBytes ≤ (linearEnvelopeSpec units inputDim fits).maxPayloadBytes :=
    Nat.le_of_eq (linearCheckpointFormat_maxBytes units inputDim)
  ⟨hBe.exact, (linearEnvelopeFormat_boundedExact units inputDim fits).exact,
    fun cp => Checkpoint.decodeEnvelopeExact_roundtrip _ hBe hFits cp,
    fun bytes cp h => Checkpoint.decodeEnvelopeExact_canonical _ hBe hFits bytes cp h⟩
theorem nonLinearEnvelope_exact (units inputDim : Nat)
    (fits : nonLinearCheckpointMaxBytes units inputDim < 2 ^ 32) :
    EnvelopeExactBundle (nonLinearEnvelopeSpec units inputDim fits)
      (nonLinearCheckpointFormat units inputDim)
      (nonLinearEnvelopeFormat units inputDim fits) :=
  let hBe := nonLinearCheckpointFormat_boundedExact units inputDim
  let hFits : hBe.bounds.maxBytes ≤ (nonLinearEnvelopeSpec units inputDim fits).maxPayloadBytes :=
    Nat.le_of_eq (nonLinearCheckpointFormat_maxBytes units inputDim)
  ⟨hBe.exact, (nonLinearEnvelopeFormat_boundedExact units inputDim fits).exact,
    fun cp => Checkpoint.decodeEnvelopeExact_roundtrip _ hBe hFits cp,
    fun bytes cp h => Checkpoint.decodeEnvelopeExact_canonical _ hBe hFits bytes cp h⟩
private theorem safeBoundedSubStep32_retains_nonfinite {range : Interval32}
    (current : Bounded32 range) (grad stepSize : Binary32)
    (hNonFin : ¬ grad.Finite ∨ ¬ stepSize.Finite ∨
      ¬ (Conversion.narrow
          ((Conversion.widen current.value).sub
            ((Conversion.widen stepSize).mul (Conversion.widen grad)))).Finite) :
    safeBoundedSubStep32 current grad stepSize = current := by
  unfold safeBoundedSubStep32
  rcases hNonFin with hG | hS | hNext
  · simp only [decide_eq_false hG, Bool.not_false, Bool.true_or, ↓reduceIte]
  · simp only [decide_eq_false hS, Bool.not_false, Bool.or_true, ↓reduceIte]
  · by_cases hGuard : (!decide grad.Finite || !decide stepSize.Finite) = true
    · simp only [hGuard, ↓reduceIte]
    · simp only [hGuard, decide_eq_false hNext, Bool.false_eq_true, ↓reduceIte]
private theorem safeSubStep32_retains_nonfinite (current grad stepSize : Binary32)
    (hNonFin : ¬ grad.Finite ∨ ¬ stepSize.Finite ∨
      ¬ (Conversion.narrow
          ((Conversion.widen current).sub
            ((Conversion.widen stepSize).mul (Conversion.widen grad)))).Finite) :
    safeSubStep32 current grad stepSize = current := by
  unfold safeSubStep32
  rcases hNonFin with hG | hS | hNext
  · simp only [decide_eq_false hG, Bool.not_false, Bool.true_or, ↓reduceIte]
  · simp only [decide_eq_false hS, Bool.not_false, Bool.or_true, ↓reduceIte]
  · by_cases hGuard : (!decide grad.Finite || !decide stepSize.Finite) = true
    · simp only [hGuard, ↓reduceIte]
    · simp only [hGuard, decide_eq_false hNext, Bool.false_eq_true, ↓reduceIte]
private theorem vector_get_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val]'i.isLt = f i
  simp only [Vector.getElem_ofFn]
theorem applyParamUpdate_nonfinite_retains_nuLog_thetaLog {units inputDim : Nat}
    (params : Params units inputDim) (grad : ParamGrad units inputDim)
    (stepSize : Binary32) (i : Fin units) :
    ((¬ (grad.dNuLog.get i).Finite ∨ ¬ stepSize.Finite ∨
        ¬ (Conversion.narrow
            ((Conversion.widen (params.nuLog.get i).value).sub
              ((Conversion.widen stepSize).mul
                (Conversion.widen (grad.dNuLog.get i))))).Finite) →
      (applyParamUpdate params grad stepSize).nuLog.get i = params.nuLog.get i) ∧
    ((¬ (grad.dThetaLog.get i).Finite ∨ ¬ stepSize.Finite ∨
        ¬ (Conversion.narrow
            ((Conversion.widen (params.thetaLog.get i).value).sub
              ((Conversion.widen stepSize).mul
                (Conversion.widen (grad.dThetaLog.get i))))).Finite) →
      (applyParamUpdate params grad stepSize).thetaLog.get i = params.thetaLog.get i) := by
  constructor
  · intro h
    simp only [applyParamUpdate, vector_get_ofFn]
    exact safeBoundedSubStep32_retains_nonfinite (params.nuLog.get i) (grad.dNuLog.get i) stepSize h
  · intro h
    simp only [applyParamUpdate, vector_get_ofFn]
    exact safeBoundedSubStep32_retains_nonfinite
      (params.thetaLog.get i) (grad.dThetaLog.get i) stepSize h
theorem applyParamUpdate_nonfinite_retains_wx {units inputDim : Nat}
    (params : Params units inputDim) (grad : ParamGrad units inputDim)
    (stepSize : Binary32) (i : Fin units) (j : Fin inputDim) :
    ((¬ ((grad.dWx1.get i).get j).Finite ∨ ¬ stepSize.Finite ∨
        ¬ (Conversion.narrow
            ((Conversion.widen ((params.wx1.get i).get j).value).sub
              ((Conversion.widen stepSize).mul
                (Conversion.widen ((grad.dWx1.get i).get j))))).Finite) →
      ((applyParamUpdate params grad stepSize).wx1.get i).get j = (params.wx1.get i).get j) ∧
    ((¬ ((grad.dWx2.get i).get j).Finite ∨ ¬ stepSize.Finite ∨
        ¬ (Conversion.narrow
            ((Conversion.widen ((params.wx2.get i).get j).value).sub
              ((Conversion.widen stepSize).mul
                (Conversion.widen ((grad.dWx2.get i).get j))))).Finite) →
      ((applyParamUpdate params grad stepSize).wx2.get i).get j = (params.wx2.get i).get j) := by
  constructor
  · intro h
    simp only [applyParamUpdate, vector_get_ofFn, safeSubStepFinite32]
    cases hp : (params.wx1.get i).get j with
    | mk v hf =>
      rw [hp] at h
      simp only [Finite32.mk.injEq]
      exact safeSubStep32_retains_nonfinite v ((grad.dWx1.get i).get j) stepSize h
  · intro h
    simp only [applyParamUpdate, vector_get_ofFn, safeSubStepFinite32]
    cases hp : (params.wx2.get i).get j with
    | mk v hf =>
      rw [hp] at h
      simp only [Finite32.mk.injEq]
      exact safeSubStep32_retains_nonfinite v ((grad.dWx2.get i).get j) stepSize h
end
end AcornVerif.V2.DiagonalRtu
