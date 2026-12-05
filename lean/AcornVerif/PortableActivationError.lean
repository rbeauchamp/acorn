module

public import AcornVerif.PortableErrorBase
public import AcornVerif.PortableExpError
public import AcornVerif.PortableLnError
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

open Acorn
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat
open AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
open AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision
open AcornVerif.CurrentIntervals AcornVerif.CurrentExponential AcornVerif.CurrentLogarithm
open AcornVerif.CurrentReduction AcornVerif.CurrentSeries AcornVerif.CurrentRounding
open AcornVerif.CurrentPortable AcornVerif.PortableErrorBase
open AcornVerif.PortableExpError

namespace AcornVerif.PortableActivationError

noncomputable def realSigmoid (x : ℝ) : ℝ :=
  (1 + Real.exp (-x))⁻¹

theorem realSigmoid_eq_div (x : ℝ) : realSigmoid x = 1 / (1 + Real.exp (-x)) := by
  unfold realSigmoid
  rw [one_div]

theorem realSigmoid_eq_exp_div (x : ℝ) : realSigmoid x = Real.exp x / (1 + Real.exp x) := by
  rw [realSigmoid_eq_div, Real.exp_neg]
  have hpos := Real.exp_pos x
  have hne := ne_of_gt hpos
  have hd1 : 1 + (Real.exp x)⁻¹ ≠ 0 := ne_of_gt (add_pos zero_lt_one (inv_pos.mpr hpos))
  have hd2 : 1 + Real.exp x ≠ 0 := ne_of_gt (add_pos zero_lt_one hpos)
  rw [div_eq_div_iff hd1 hd2, one_mul, mul_add, mul_one, mul_inv_cancel₀ hne, add_comm]

theorem realSigmoid_pos (x : ℝ) : 0 < realSigmoid x :=
  realSigmoid_eq_div x ▸ div_pos zero_lt_one (add_pos zero_lt_one (Real.exp_pos (-x)))

theorem realSigmoid_lt_one (x : ℝ) : realSigmoid x < 1 :=
  realSigmoid_eq_div x ▸
    (div_lt_one (add_pos zero_lt_one (Real.exp_pos (-x)))).mpr
      (lt_add_of_pos_right 1 (Real.exp_pos (-x)))

theorem realSigmoid_bounds (x : ℝ) : 0 < realSigmoid x ∧ realSigmoid x < 1 :=
  ⟨realSigmoid_pos x, realSigmoid_lt_one x⟩

theorem realSigmoid_strictMono : StrictMono realSigmoid := fun _ _ hab => by
  rw [realSigmoid_eq_div, realSigmoid_eq_div]
  exact one_div_lt_one_div_of_lt (add_pos zero_lt_one (Real.exp_pos _))
    (add_lt_add_right (Real.exp_lt_exp.mpr (neg_lt_neg hab)) 1)

noncomputable def realTanh (x : ℝ) : ℝ :=
  (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x))

theorem realTanh_eq_neg_exp (x : ℝ) :
    realTanh x = (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := by
  unfold realTanh
  have hne : Real.exp x ≠ 0 := ne_of_gt (Real.exp_pos x)
  have h2 : Real.exp (-x) * (Real.exp x)⁻¹ = Real.exp (-(2 * x)) := by
    rw [← Real.exp_neg, ← Real.exp_add, show -x + -x = -(2 * x) by rw [two_mul, neg_add]]
  rw [← mul_div_mul_right _ _ (inv_ne_zero hne), sub_mul, add_mul,
    mul_inv_cancel₀ hne, h2]

theorem realTanh_eq_expm1 (x : ℝ) :
    realTanh x = (Real.exp (2 * x) - 1) / (2 + (Real.exp (2 * x) - 1)) := by
  unfold realTanh
  have hne : Real.exp x ≠ 0 := ne_of_gt (Real.exp_pos x)
  have h2 : Real.exp x * Real.exp x = Real.exp (2 * x) := by
    rw [← Real.exp_add, two_mul]
  have h1 : Real.exp (-x) * Real.exp x = 1 := by
    rw [Real.exp_neg, inv_mul_cancel₀ hne]
  rw [← mul_div_mul_right _ _ hne, sub_mul, add_mul, h2, h1,
    show (2 : ℝ) + (Real.exp (2 * x) - 1) = Real.exp (2 * x) + 1 by
      rw [← add_sub_assoc, add_comm (2 : ℝ), add_sub_assoc, show (2 : ℝ) - 1 = 1 by norm_num]]

theorem realTanh_odd (x : ℝ) : realTanh (-x) = -realTanh x := by
  unfold realTanh
  rw [neg_neg, ← neg_div, neg_sub, add_comm]

theorem realTanh_bounds (x : ℝ) : -1 < realTanh x ∧ realTanh x < 1 := by
  unfold realTanh
  have hp1 := Real.exp_pos x
  have hp2 := Real.exp_pos (-x)
  have hden := add_pos hp1 hp2
  refine ⟨(lt_div_iff₀ hden).mpr ?_, (div_lt_one hden).mpr ?_⟩
  · rw [neg_one_mul, neg_add, sub_eq_add_neg]
    exact add_lt_add_left (neg_lt_self hp1) _
  · exact sub_lt_iff_lt_add.mpr (by
      rw [add_assoc]
      exact lt_add_of_pos_right _ (add_pos hp2 hp2))

theorem realTanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ realTanh x :=
  div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_self hx)))
    (add_pos (Real.exp_pos x) (Real.exp_pos (-x))).le

theorem realTanh_strictMono : StrictMono realTanh := fun a b hab => by
  rw [realTanh_eq_neg_exp a, realTanh_eq_neg_exp b]
  have heq : ∀ t : ℝ, 0 < 1 + t → (1 - t) / (1 + t) = 2 / (1 + t) - 1 := fun t ht => by
    have hne := ne_of_gt ht
    rw [div_sub_one hne, show (2 : ℝ) - (1 + t) = 1 - t by
      rw [sub_add_eq_sub_sub, show (2 : ℝ) - 1 = 1 by norm_num]]
  have hpa := add_pos zero_lt_one (Real.exp_pos (-(2 * a)))
  have hpb := add_pos zero_lt_one (Real.exp_pos (-(2 * b)))
  rw [heq _ hpa, heq _ hpb]
  have he : Real.exp (-(2 * b)) < Real.exp (-(2 * a)) :=
    Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hab zero_lt_two))
  exact sub_lt_sub_right (div_lt_div_of_pos_left zero_lt_two hpb (add_lt_add_right he 1)) 1

private theorem two_zpow_pos (k : Int) : (0 : ℝ) < (2 : ℝ) ^ k :=
  zpow_pos zero_lt_two k

private theorem two_zpow_nonneg (k : Int) : (0 : ℝ) ≤ (2 : ℝ) ^ k :=
  (two_zpow_pos k).le

private theorem two_zpow_le {a b : Int} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  zpow_le_zpow_right₀ one_le_two h

private theorem two_zpow_lt {a b : Int} (h : a < b) : (2 : ℝ) ^ a < (2 : ℝ) ^ b :=
  (zpow_lt_zpow_iff_right₀ one_lt_two).mpr h

private theorem two_zpow_le_one {k : Int} (h : k ≤ 0) : (2 : ℝ) ^ k ≤ 1 :=
  zpow_zero (2 : ℝ) ▸ two_zpow_le h

private theorem two_zpow_lt_one {k : Int} (h : k < 0) : (2 : ℝ) ^ k < 1 :=
  zpow_zero (2 : ℝ) ▸ two_zpow_lt h

private theorem two_zpow_mul_eq {a b c : Int} (h : a + b = c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by
  rw [← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), h]

private theorem two_npow_mul_zpow {n : Nat} {b c : Int} (h : (n : Int) + b = c) :
    (2 : ℝ) ^ n * (2 : ℝ) ^ b = (2 : ℝ) ^ c := by
  rw [← zpow_natCast (2 : ℝ) n, two_zpow_mul_eq h]

private theorem two_zpow_mul_npow {a : Int} {n : Nat} {c : Int} (h : a + (n : Int) = c) :
    (2 : ℝ) ^ a * (2 : ℝ) ^ n = (2 : ℝ) ^ c := by
  rw [← zpow_natCast (2 : ℝ) n, two_zpow_mul_eq h]

private theorem two_zpow_neg_one : (2 : ℝ) ^ (-1 : Int) = 1 / 2 := by
  rw [zpow_neg_one, one_div]

private theorem two_mul_zpow {a b : Int} (h : 1 + a = b) :
    2 * (2 : ℝ) ^ a = (2 : ℝ) ^ b := by
  conv_lhs => arg 1; rw [← zpow_one (2 : ℝ)]
  exact two_zpow_mul_eq h

private theorem half_mul_zpow {a b : Int} (h : -1 + a = b) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ a = (2 : ℝ) ^ b := by
  rw [← two_zpow_neg_one]
  exact two_zpow_mul_eq h

private theorem zpow_mul_half {a b : Int} (h : a + -1 = b) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) = (2 : ℝ) ^ b := by
  rw [← two_zpow_neg_one]
  exact two_zpow_mul_eq h

private theorem two_zpow_div_two {a b : Int} (h : a - 1 = b) :
    (2 : ℝ) ^ a / 2 = (2 : ℝ) ^ b := by
  rw [div_eq_mul_inv, ← zpow_neg_one (2 : ℝ), two_zpow_mul_eq (b := -1) (c := b) (by omega)]

private theorem two_zpow_add_self {a b : Int} (h : a + 1 = b) :
    (2 : ℝ) ^ a + (2 : ℝ) ^ a = (2 : ℝ) ^ b := by
  rw [← two_mul, two_mul_zpow (b := b) (by omega)]

private theorem two_zpow_q_pos (k : Int) : (0 : ℚ) < (2 : ℚ) ^ k :=
  zpow_pos zero_lt_two k

private theorem two_zpow_q_le {a b : Int} (h : a ≤ b) : (2 : ℚ) ^ a ≤ (2 : ℚ) ^ b :=
  zpow_le_zpow_right₀ one_le_two h

private theorem two_zpow_q_mul_eq {a b c : Int} (h : a + b = c) :
    (2 : ℚ) ^ a * (2 : ℚ) ^ b = (2 : ℚ) ^ c := by
  rw [← zpow_add₀ (two_ne_zero : (2 : ℚ) ≠ 0), h]

private theorem two_mul_zpow_q {a b : Int} (h : 1 + a = b) :
    2 * (2 : ℚ) ^ a = (2 : ℚ) ^ b := by
  conv_lhs => arg 1; rw [← zpow_one (2 : ℚ)]
  exact two_zpow_q_mul_eq h

private theorem eq_false_of_not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

private theorem half_pos_r : (0 : ℝ) < 1 / 2 :=
  one_div_pos.mpr zero_lt_two

private theorem half_nonneg_r : (0 : ℝ) ≤ 1 / 2 :=
  half_pos_r.le

private theorem two_sq_eq_four : (2 : ℝ) ^ (2 : Nat) = 4 := by norm_num

private theorem two_zpow_two_eq_four : (2 : ℝ) ^ (2 : Int) = 4 := by norm_num

private theorem half_lt_one_r : (1 / 2 : ℝ) < 1 := by norm_num

private theorem two_lt_four_r : (2 : ℝ) < 4 := by norm_num

private theorem two_zpow_le_100th {k : Int} (hk : k ≤ -7) : (2 : ℝ) ^ k ≤ 1 / 100 :=
  le_trans (two_zpow_le hk) (by norm_num)

private theorem two_zpow_le_128th {k : Int} (hk : k ≤ -7) : (2 : ℝ) ^ k ≤ 1 / 128 :=
  le_trans (two_zpow_le hk) (by norm_num)

private theorem rat_abs_le_65536 {q : ℚ} {r : ℝ} (hq : (q : ℝ) = r) (h : |r| ≤ 8) :
    |q| ≤ 65536 := by
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_abs, hq, Rat.cast_ofNat]
  exact le_trans h (by norm_num)

private theorem cexp32_of_pos {x : ℝ} (hx : 0 < x) :
    cexp Format.binary32 x = max (binade x - 23) (-149) := by
  simp only [cexp, ne_of_gt hx, ↓reduceIte, Format.targetExponent, Format.mantissaBits,
    Format.minExponent]
  change max (binade x + 1 - (23 + 1)) (-149) = max (binade x - 23) (-149)
  omega

private theorem sqrt_upper_gap {m : ℝ} (hmHi : m ≤ 4 - (2 : ℝ) ^ (-22 : Int)) :
    Real.sqrt m ≤ 2 - (2 : ℝ) ^ (-25 : Int) := by
  have hnum : (4 : ℝ) - (2 : ℝ) ^ (-22 : Int) ≤ (2 - (2 : ℝ) ^ (-25 : Int)) ^ 2 := by
    have hexp : (2 - (2 : ℝ) ^ (-25 : Int)) ^ 2 =
        4 - (2 : ℝ) ^ (-23 : Int) + (2 : ℝ) ^ (-50 : Int) := by
      rw [sub_sq, two_sq_eq_four]
      have h22 : 2 * (2 : ℝ) * (2 : ℝ) ^ (-25 : Int) = (2 : ℝ) ^ (-23 : Int) := by
        rw [mul_assoc, two_mul_zpow (show (1 : Int) + -25 = -24 by rfl),
          two_mul_zpow (show (1 : Int) + -24 = -23 by rfl)]
      have h50 : ((2 : ℝ) ^ (-25 : Int)) ^ 2 = (2 : ℝ) ^ (-50 : Int) := by
        rw [sq, two_zpow_mul_eq (show (-25 : Int) + -25 = -50 by rfl)]
      rw [h22, h50]
    rw [hexp]
    exact le_trans (sub_le_sub_left (two_zpow_le (by decide)) 4)
      (le_add_of_nonneg_right (two_zpow_nonneg _))
  have h := Real.sqrt_le_sqrt (le_trans hmHi hnum)
  have hnn : (0 : ℝ) ≤ 2 - (2 : ℝ) ^ (-25 : Int) :=
    sub_nonneg.mpr (le_trans (two_zpow_le_one (by decide)) one_le_two)
  rwa [Real.sqrt_sq hnn] at h

private theorem abs_sub_le_two {a b c e1 e2 : ℝ}
    (h1 : |a - b| ≤ e1) (h2 : |b - c| ≤ e2) : |a - c| ≤ e1 + e2 := by
  have h := abs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact le_trans h (add_le_add h1 h2)

private theorem abs_sub_le_three {a b c d e1 e2 e3 : ℝ}
    (h1 : |a - b| ≤ e1) (h2 : |b - c| ≤ e2) (h3 : |c - d| ≤ e3) :
    |a - d| ≤ e1 + e2 + e3 :=
  abs_sub_le_two (abs_sub_le_two h1 h2) h3

private theorem le_add_of_abs_sub {a b e : ℝ} (h : |a - b| ≤ e) : a ≤ b + e :=
  sub_le_iff_le_add'.mp (abs_le.mp h).2

private theorem sub_le_of_abs_sub {a b e : ℝ} (h : |a - b| ≤ e) : b - e ≤ a :=
  sub_le_comm.mp (neg_sub a b ▸ neg_le.mp (abs_le.mp h).1)

private theorem lt_add_of_abs_sub_lt {a b e : ℝ} (h : |a - b| < e) : a < b + e :=
  sub_lt_iff_lt_add'.mp (abs_lt.mp h).2

private theorem sub_lt_of_abs_sub_lt {a b e : ℝ} (h : |a - b| < e) : b - e < a :=
  sub_lt_comm.mp (neg_sub a b ▸ neg_lt.mp (abs_lt.mp h).1)

private theorem le_mul_of_rel_err {a b ε : ℝ} (h : |a - b| ≤ ε * b) :
    a ≤ (1 + ε) * b := by
  rw [add_mul, one_mul]
  exact le_add_of_abs_sub h

private theorem mul_le_of_rel_err {a b ε : ℝ} (h : |a - b| ≤ ε * b) :
    (1 - ε) * b ≤ a := by
  rw [sub_mul, one_mul]
  exact sub_le_of_abs_sub h

private theorem roundNearestEven64_one : roundNearestEven Format.binary64 (1 : ℝ) = 1 := by
  have h := roundNearestEven_zpow Format.binary64 0 (by decide)
  rwa [zpow_zero] at h

private theorem roundNearestEven64_two : roundNearestEven Format.binary64 (2 : ℝ) = 2 := by
  have h := roundNearestEven_zpow Format.binary64 1 (by decide)
  rwa [zpow_one] at h

private theorem roundNearestEven32_one : roundNearestEven Format.binary32 (1 : ℝ) = 1 := by
  have h := roundNearestEven_zpow Format.binary32 0 (by decide)
  rwa [zpow_zero] at h

private theorem two_zpow_sub_ge_half {k : Int} (hk : k ≤ -1) :
    (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ k := by
  have h : (2 : ℝ) ^ k ≤ 1 / 2 := two_zpow_neg_one ▸ two_zpow_le hk
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  exact h1 ▸ sub_le_sub_left h 1

private theorem rat_dyadic_nat_eq (m n p : Nat) (h : m = p * 2 ^ n) :
    (1 : ℚ) * (m : ℚ) * (2 : ℚ) ^ (-(n : Int)) = (p : ℚ) := by
  have h2n : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hc : (m : ℚ) = (p : ℚ) * (2 : ℚ) ^ n := by exact_mod_cast h
  rw [one_mul, hc, zpow_neg, zpow_natCast, mul_inv_cancel_right₀ h2n]

private theorem rat_dyadic_eq (m n : Nat) (p q : Int) (hq : q ≠ 0)
    (h : (m : Int) * q = p * (2 ^ n : Nat)) :
    (1 : ℚ) * (m : ℚ) * (2 : ℚ) ^ (-(n : Int)) = (p : ℚ) / (q : ℚ) := by
  have h2n : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  rw [one_mul, zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_eq_div_iff h2n hq']
  exact_mod_cast h

private theorem signOfBitVec0 : Sign.ofBitVec 0#1 = .positive := rfl

private theorem signOfBitVec1 : Sign.ofBitVec 1#1 = .negative := rfl

private theorem negate32_magnitude (x : Binary32) : x.negate.magnitude = x.magnitude := by
  unfold Binary32.negate Binary32.magnitude
  simp only [UInt32.toNat_and, UInt32.toNat_xor]
  change ((x.bits.toNat ^^^ 2 ^ 31) &&& (2 ^ 31 - 1)) = (x.bits.toNat &&& (2 ^ 31 - 1))
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.xor_mod_two_pow,
    Nat.mod_self, Nat.xor_zero]

private theorem negate32_finite (x : Binary32) (hx : x.Finite) : x.negate.Finite := by
  change x.negate.magnitude < 0x7f800000
  rw [negate32_magnitude]
  exact hx

private theorem negate32_sign_bit (x : Binary32) :
    unpackSign (spec := Format.binary32) x.negate.bits.toBitVec =
      unpackSign (spec := Format.binary32) x.bits.toBitVec ^^^ 1#1 := by
  have hlt := x.bits.toNat_lt
  apply BitVec.eq_of_toNat_eq
  change ((x.bits.toNat ^^^ 2 ^ 31) >>> 31) % 2 = ((x.bits.toNat >>> 31) % 2) ^^^ 1
  simp only [Nat.shiftRight_eq_div_pow, Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos 31)]
  have hcases : x.bits.toNat / 2 ^ 31 = 0 ∨ x.bits.toNat / 2 ^ 31 = 1 := by omega
  rcases hcases with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; rfl

private theorem numerical32_negate (x : Binary32) (hx : x.Finite) :
    numerical32 x.negate = -numerical32 x := by
  have hnf : x.negate.Finite := negate32_finite x hx
  rw [numerical32_units x.negate hnf, numerical32_units x hx]
  have hmag : Conversion.magnitudeUnits32 x.negate = Conversion.magnitudeUnits32 x := by
    simp only [Conversion.magnitudeUnits32, negate32_magnitude]
  rw [hmag, negate32_sign_bit]
  cases h : unpackSign (spec := Format.binary32) x.bits.toBitVec using BitVec.casesOn with
  | ofFin s =>
    have hlt := s.isLt
    have hs : s.val = 0 ∨ s.val = 1 := by omega
    rcases hs with h0 | h1
    · have hs0 : BitVec.ofFin s = 0#1 := by apply BitVec.eq_of_toNat_eq; exact h0
      rw [hs0, show (0#1 ^^^ 1#1 : BitVec 1) = 1#1 by decide, signOfBitVec0, signOfBitVec1]
      simp only [signCoefficient, neg_mul, one_mul]
    · have hs1 : BitVec.ofFin s = 1#1 := by apply BitVec.eq_of_toNat_eq; exact h1
      rw [hs1, show (1#1 ^^^ 1#1 : BitVec 1) = 0#1 by decide, signOfBitVec0, signOfBitVec1]
      simp only [signCoefficient, neg_mul, one_mul, neg_neg]

private theorem absWord32_finite (x : Binary32) (hx : x.Finite) :
    (⟨x.bits &&& 0x7fffffff⟩ : Binary32).Finite := by
  change ((x.bits &&& 0x7fffffff) &&& 0x7fffffff).toNat < 0x7f800000
  rw [UInt32.and_assoc, show ((0x7fffffff : UInt32) &&& 0x7fffffff) = 0x7fffffff by decide]
  exact hx

private theorem absWord32_nonneg_sign (x : Binary32) :
    unpackSign (spec := Format.binary32) ((x.bits &&& 0x7fffffff) : UInt32).toBitVec = 0#1 := by
  apply BitVec.eq_of_toNat_eq
  change ((x.bits &&& 0x7fffffff).toNat >>> 31) % 2 = 0
  rw [Nat.shiftRight_eq_div_pow]
  have hm : (x.bits &&& 0x7fffffff).toNat < 2 ^ 31 := Binary32.magnitude_lt x
  rw [Nat.div_eq_of_lt hm]

private theorem numerical32_absWord (x : Binary32) (hx : x.Finite) :
    numerical32 ⟨x.bits &&& 0x7fffffff⟩ = |numerical32 x| := by
  have haf : (⟨x.bits &&& 0x7fffffff⟩ : Binary32).Finite := absWord32_finite x hx
  rw [numerical32_units ⟨x.bits &&& 0x7fffffff⟩ haf, numerical32_units x hx,
    absWord32_nonneg_sign, signOfBitVec0]
  have hmag : Conversion.magnitudeUnits32 ⟨x.bits &&& 0x7fffffff⟩ =
      Conversion.magnitudeUnits32 x := by
    unfold Conversion.magnitudeUnits32 Binary32.magnitude
    rw [UInt32.and_assoc, show ((0x7fffffff : UInt32) &&& 0x7fffffff) = 0x7fffffff by decide]
  rw [hmag]
  have hnn : (0 : ℚ) ≤ (Conversion.magnitudeUnits32 x : ℚ) * (2 : ℚ) ^ (-1074 : Int) :=
    mul_nonneg (Nat.cast_nonneg _) (two_zpow_q_pos _).le
  cases Sign.ofBitVec (unpackSign (spec := Format.binary32) x.bits.toBitVec) with
  | positive =>
    simp only [signCoefficient, one_mul, abs_of_nonneg hnn]
  | negative =>
    simp only [signCoefficient, one_mul, neg_mul, abs_neg, abs_of_nonneg hnn]

private theorem negative_iff_neg_of_nonzero (x : Binary32) (hx : x.Finite)
    (hnz : x.magnitude ≠ 0) :
    (x.negative = true → numerical32 x < 0) ∧ (x.negative = false → 0 < numerical32 x) := by
  have hunits_pos : 0 < Conversion.magnitudeUnits32 x := by
    unfold Conversion.magnitudeUnits32
    dsimp only
    split_ifs with he0
    · have hfpos : 0 < x.magnitude % 2 ^ 23 := by omega
      exact Nat.mul_pos hfpos (Nat.two_pow_pos 925)
    · exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have hpos_q : (0 : ℚ) < (Conversion.magnitudeUnits32 x : ℚ) * (2 : ℚ) ^ (-1074 : Int) :=
    mul_pos (Nat.cast_pos.mpr hunits_pos) (two_zpow_q_pos _)
  have hlt := x.bits.toNat_lt
  constructor
  · intro hneg
    have hge : 2 ^ 31 ≤ x.bits.toNat := (Binary32.negative_iff x).mp hneg
    have hsign : unpackSign (spec := Format.binary32) x.bits.toBitVec = 1#1 := by
      apply BitVec.eq_of_toNat_eq
      change (x.bits.toNat >>> 31) % 2 = 1
      rw [Nat.shiftRight_eq_div_pow]
      omega
    rw [numerical32_units x hx, hsign, signOfBitVec1]
    simp only [signCoefficient, neg_mul, one_mul]
    exact neg_lt_zero.mpr hpos_q
  · intro hpos
    have hnot : ¬ 2 ^ 31 ≤ x.bits.toNat := by
      intro hge
      have ht := (Binary32.negative_iff x).mpr hge
      rw [hpos] at ht
      contradiction
    have hsign : unpackSign (spec := Format.binary32) x.bits.toBitVec = 0#1 := by
      apply BitVec.eq_of_toNat_eq
      change (x.bits.toNat >>> 31) % 2 = 0
      rw [Nat.shiftRight_eq_div_pow]
      omega
    rw [numerical32_units x hx, hsign, signOfBitVec0]
    simp only [signCoefficient, one_mul]
    exact hpos_q

private theorem zero32_val : numerical32 Binary32.zero = 0 := by decide

private theorem one32_val : numerical32 Binary32.one = 1 := by
  change (1 : ℚ) * (8388608 : Nat) * (2 : ℚ) ^ (-(23 : Nat) : Int) = ((1 : Nat) : ℚ)
  exact rat_dyadic_nat_eq 8388608 23 1 rfl

private theorem one64_fin : (⟨0x3ff0000000000000⟩ : Binary64).Finite := by decide

private theorem one64_val : numerical64 (⟨0x3ff0000000000000⟩ : Binary64) = 1 := by
  change (1 : ℚ) * (4503599627370496 : Nat) * (2 : ℚ) ^ (-(52 : Nat) : Int) = ((1 : Nat) : ℚ)
  exact rat_dyadic_nat_eq 4503599627370496 52 1 rfl

private theorem half64_fin : (⟨0x3fe0000000000000⟩ : Binary64).Finite := by decide

private theorem half64_val : numerical64 (⟨0x3fe0000000000000⟩ : Binary64) = 1 / 2 := by
  change (1 : ℚ) * (4503599627370496 : Nat) * (2 : ℚ) ^ (-(53 : Nat) : Int) =
    ((1 : Int) : ℚ) / ((2 : Int) : ℚ)
  exact rat_dyadic_eq 4503599627370496 53 1 2 (by decide) rfl

private theorem two64_fin : (⟨0x4000000000000000⟩ : Binary64).Finite := by decide

private theorem two64_val : numerical64 (⟨0x4000000000000000⟩ : Binary64) = 2 := by
  change (1 : ℚ) * (4503599627370496 : Nat) * (2 : ℚ) ^ (-(51 : Nat) : Int) = ((2 : Nat) : ℚ)
  exact rat_dyadic_nat_eq 4503599627370496 51 2 rfl

private theorem threeHalves64_fin : (⟨0x3ff8000000000000⟩ : Binary64).Finite := by decide

private theorem threeHalves64_val : numerical64 (⟨0x3ff8000000000000⟩ : Binary64) = 3 / 2 := by
  change (1 : ℚ) * (6755399441055744 : Nat) * (2 : ℚ) ^ (-(52 : Nat) : Int) =
    ((3 : Int) : ℚ) / ((2 : Int) : ℚ)
  exact rat_dyadic_eq 6755399441055744 52 3 2 (by decide) rfl

private theorem eighteen32_val :
    (⟨0x41900000⟩ : Binary32).Finite ∧ numerical32 ⟨0x41900000⟩ = 18 := by
  refine ⟨by decide, ?_⟩
  change (1 : ℚ) * (9437184 : Nat) * (2 : ℚ) ^ (-(19 : Nat) : Int) = ((18 : Nat) : ℚ)
  exact rat_dyadic_nat_eq 9437184 19 18 rfl

private theorem ten32_val :
    (⟨0x41200000⟩ : Binary32).Finite ∧ numerical32 ⟨0x41200000⟩ = 10 := by
  refine ⟨by decide, ?_⟩
  change (1 : ℚ) * (10485760 : Nat) * (2 : ℚ) ^ (-(20 : Nat) : Int) = ((10 : Nat) : ℚ)
  exact rat_dyadic_nat_eq 10485760 20 10 rfl

private theorem eighth32_val :
    (⟨0x3e000000⟩ : Binary32).Finite ∧ numerical32 ⟨0x3e000000⟩ = 1 / 8 := by
  refine ⟨by decide, ?_⟩
  change (1 : ℚ) * (8388608 : Nat) * (2 : ℚ) ^ (-(26 : Nat) : Int) =
    ((1 : Int) : ℚ) / ((8 : Int) : ℚ)
  exact rat_dyadic_eq 8388608 26 1 8 (by decide) rfl

private theorem two32_val :
    (⟨0x40000000⟩ : Binary32).Finite ∧ numerical32 ⟨0x40000000⟩ = 2 := by
  refine ⟨by decide, ?_⟩
  change (1 : ℚ) * (8388608 : Nat) * (2 : ℚ) ^ (-(22 : Nat) : Int) = ((2 : Nat) : ℚ)
  exact rat_dyadic_nat_eq 8388608 22 2 rfl

private theorem expUnderflow_val :
    (⟨Acorn.Constants.expUnderflowBits⟩ : Binary32).Finite ∧
      numerical32 ⟨Acorn.Constants.expUnderflowBits⟩ = -104 := by
  refine ⟨by decide, ?_⟩
  change (-1 : ℚ) * (13631488 : Nat) * (2 : ℚ) ^ (-(17 : Nat) : Int) = -((104 : Nat) : ℚ)
  rw [neg_mul, neg_mul, neg_inj]
  exact rat_dyadic_nat_eq 13631488 17 104 rfl

private theorem expOverflow_val :
    (⟨Acorn.Constants.expOverflowBits⟩ : Binary32).Finite ∧
      numerical32 ⟨Acorn.Constants.expOverflowBits⟩ = 89 := by
  refine ⟨by decide, ?_⟩
  change (1 : ℚ) * (11665408 : Nat) * (2 : ℚ) ^ (-(17 : Nat) : Int) = ((89 : Nat) : ℚ)
  exact rat_dyadic_nat_eq 11665408 17 89 rfl

private theorem expSaturation_none_of_bounds (value : Binary32) (finite : value.Finite)
    (lo : -104 < numerical32 value) (hi : numerical32 value < 89) :
    Portable.expSaturation value = none := by
  unfold Portable.expSaturation
  have hnan : value.isNaN = false := Binary32.finite_not_nan value finite
  have hovf : value.less ⟨Acorn.Constants.expOverflowBits⟩ = true := by
    rw [numerical32_less _ _ finite expOverflow_val.1, expOverflow_val.2, decide_eq_true_eq]
    exact hi
  have hund : (Binary32.mk Acorn.Constants.expUnderflowBits).less value = true := by
    rw [numerical32_less _ _ expUnderflow_val.1 finite, expUnderflow_val.2, decide_eq_true_eq]
    exact lo
  simp only [hnan, hovf, hund, Bool.false_eq_true, ↓reduceIte, Bool.not_true]

private theorem expWide_rel_error (value : Binary32) (finite : value.Finite)
    (lo : -104 < numerical32 value) (hi : numerical32 value < 89) :
    (Portable.expWide value).Finite ∧
      |(numerical64 (Portable.expWide value) : ℝ) - Real.exp (numerical32 value : ℝ)| ≤
        (2 : ℝ) ^ (-41 : Int) * Real.exp (numerical32 value : ℝ) := by
  have hsat := expSaturation_none_of_bounds value finite lo hi
  have h := exp_admitted_wide_rel_error value hsat
  rw [Portable.expWide_eq_spec]
  exact ⟨h.1, h.2.2⟩

private theorem scale_normal64_band_exact (y : Binary64) (q : Int)
    (hyFin : y.Finite) (hyLo : (1 / 2 : ℝ) ≤ (numerical64 y : ℝ))
    (hyHi : (numerical64 y : ℝ) < 4) (hqLo : -75 ≤ q) (hqHi : q ≤ 63) :
    (y.mul (Portable.powerOfTwo q)).Finite ∧
      numerical64 (y.mul (Portable.powerOfTwo q)) = numerical64 y * (2 : ℚ) ^ q := by
  have hyPos_r : (0 : ℝ) < (numerical64 y : ℝ) := lt_of_lt_of_le half_pos_r hyLo
  have hsign0 : y.bits.toNat / 2 ^ 63 = 0 := by
    have hlt := y.bits.toNat_lt
    by_contra hne
    have hdiv1 : y.bits.toNat / 2 ^ 63 = 1 := by omega
    have hu : unpackSign (spec := Format.binary64) y.bits.toBitVec = 1#1 := by
      apply BitVec.eq_of_toNat_eq
      change (y.bits.toNat >>> 63) % 2 = 1
      rw [Nat.shiftRight_eq_div_pow, hdiv1]
    have hq := numerical64_units y hyFin
    rw [hu, signOfBitVec1] at hq
    simp only [signCoefficient, neg_mul, one_mul] at hq
    have hnn : (0 : ℚ) ≤ (Conversion.magnitudeUnits64 y : ℚ) * (2 : ℚ) ^ (-1074 : Int) :=
      mul_nonneg (Nat.cast_nonneg _) (two_zpow_q_pos _).le
    have hle0_q : numerical64 y ≤ 0 := hq ▸ neg_nonpos.mpr hnn
    exact not_lt.mpr (Rat.cast_nonpos.mpr hle0_q) hyPos_r
  let ev : UInt64 := (y.bits >>> 52) &&& 0x7ff
  let fv : UInt64 := y.bits &&& 0xfffffffffffff
  have hmag : y.magnitude = y.bits.toNat := by
    change y.bits.toNat &&& (2 ^ 63 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have hd : y.bits.toNat = ev.toNat * 2 ^ 52 + fv.toNat := by
    have h := Conversion.fields64_decomposition y
    rw [hmag] at h
    exact h
  have hf : fv.toNat < 2 ^ 52 := Conversion.fraction64_bound y.bits
  have hev_lt2047 : ev.toNat < 2047 := by
    change y.magnitude < 0x7ff0000000000000 at hyFin
    omega
  have hu0 : unpackSign (spec := Format.binary64) y.bits.toBitVec = 0#1 := by
    apply BitVec.eq_of_toNat_eq
    change (y.bits.toNat >>> 63) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow, hsign0]
  have hyUnits : numerical64 y = (fieldUnits 52 (ev.toNat * 2 ^ 52 + fv.toNat) : ℚ) *
      (2 : ℚ) ^ (-1074 : Int) := by
    rw [numerical64_fieldUnits y hyFin, hu0, signOfBitVec0, hmag, hd]
    simp only [signCoefficient, one_mul]
  have hev_ge : 1022 ≤ ev.toNat := by
    by_contra hlt
    have hlt' : ev.toNat ≤ 1021 := by omega
    rw [fieldUnits_fields 52 ev.toNat fv.toNat hf] at hyUnits
    split_ifs at hyUnits with he0
    · have hfv_r : (fv.toNat : ℝ) < (2 : ℝ) ^ (52 : Nat) := by exact_mod_cast hf
      have hyr := congrArg (fun q : ℚ => (q : ℝ)) hyUnits
      simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat] at hyr
      have hlt2 : (numerical64 y : ℝ) < (2 : ℝ) ^ (-1022 : Int) := by
        rw [hyr, ← two_npow_mul_zpow (n := 52) (b := -1074) (c := -1022) rfl]
        exact mul_lt_mul_of_pos_right hfv_r (two_zpow_pos _)
      have hnum : (2 : ℝ) ^ (-1022 : Int) < 1 / 2 :=
        two_zpow_neg_one ▸ two_zpow_lt (by decide : (-1022 : Int) < -1)
      exact not_le.mpr (lt_trans hlt2 hnum) hyLo
    · have hfv_r : ((2 ^ 52 + fv.toNat : Nat) : ℝ) < (2 : ℝ) ^ (53 : Nat) := by
        exact_mod_cast (by omega : 2 ^ 52 + fv.toNat < 2 ^ 53)
      have hyr := congrArg (fun q : ℚ => (q : ℝ)) hyUnits
      simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat] at hyr
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hyr
      have hpow : (2 : ℝ) ^ (ev.toNat - 1) * (2 : ℝ) ^ (-1074 : Int) ≤ (2 : ℝ) ^ (-54 : Int) := by
        rw [two_npow_mul_zpow rfl]
        exact two_zpow_le (by omega)
      have hlt2 : (numerical64 y : ℝ) < 1 / 2 := by
        rw [hyr, mul_assoc]
        have h1 := mul_lt_mul_of_pos_right hfv_r
          (mul_pos (pow_pos (zero_lt_two : (0 : ℝ) < 2) (ev.toNat - 1)) (two_zpow_pos (-1074)))
        have h2 := mul_le_mul_of_nonneg_left hpow (pow_nonneg zero_le_two 53)
        rw [two_npow_mul_zpow (n := 53) (b := -54) (c := -1) rfl, two_zpow_neg_one] at h2
        exact lt_of_lt_of_le h1 h2
      exact not_le.mpr hlt2 hyLo
  have hev_le : ev.toNat ≤ 1024 := by
    by_contra hgt
    have hge : 1025 ≤ ev.toNat := by omega
    rw [fieldUnits_fields 52 ev.toNat fv.toNat hf,
      ite_eq_right (by omega : ¬ ev.toNat = 0)] at hyUnits
    have hyr := congrArg (fun q : ℚ => (q : ℝ)) hyUnits
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat] at hyr
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hyr
    have hlo1 : (2 : ℝ) ^ (52 : Nat) ≤ ((2 ^ 52 + fv.toNat : Nat) : ℝ) := by
      exact_mod_cast Nat.le_add_right (2 ^ 52) fv.toNat
    have hlo2 : (2 : ℝ) ^ (-50 : Int) ≤ (2 : ℝ) ^ (ev.toNat - 1) * (2 : ℝ) ^ (-1074 : Int) := by
      rw [two_npow_mul_zpow rfl]
      exact two_zpow_le (by omega)
    have hge4 : (4 : ℝ) ≤ (numerical64 y : ℝ) := by
      rw [hyr, mul_assoc]
      have h4eq : (4 : ℝ) = (2 : ℝ) ^ (52 : Nat) * (2 : ℝ) ^ (-50 : Int) := by
        rw [two_npow_mul_zpow (n := 52) (b := -50) (c := 2) rfl]
        norm_num
      rw [h4eq]
      exact mul_le_mul hlo1 hlo2 (two_zpow_nonneg _) (Nat.cast_nonneg _)
    exact not_lt.mpr hge4 hyHi
  have hpoly := model_positive_normal_word y (by omega)
    (by change 0 < ev.toNat; omega) (by change ev.toNat < 2047; omega)
  let m : Nat := 2 ^ 52 + fv.toNat
  let e : Int := (ev.toNat : Int) - 1075
  have hmul_eq : y.mul (Portable.powerOfTwo q) =
      ⟨(Float.Model.pack (.finite .positive m (e + q) (by omega))).toBits⟩ := by
    conv_lhs => rw [hpoly]
    exact binary64_scale_normal_model m e q (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have hdec_y : decoded64 y = .finite .positive m e (by omega) := by
    conv_lhs => rw [hpoly]
    exact model_unpack_pack_normal .positive m e (by omega) (by omega) (by omega) (by omega)
  have hdec_mul : decoded64 (y.mul (Portable.powerOfTwo q)) =
      .finite .positive m (e + q) (by omega) := by
    rw [hmul_eq]
    exact model_unpack_pack_normal .positive m (e + q) (by omega) (by omega)
      (by omega) (by omega)
  have hmulFin : (y.mul (Portable.powerOfTwo q)).Finite := by
    apply (model_decoded64_finite _).mp
    rw [hdec_mul]
    rfl
  refine ⟨hmulFin, ?_⟩
  unfold numerical64
  rw [hdec_mul, hdec_y]
  simp only [unpackedValue, signCoefficient, one_mul, zpow_add₀ (two_ne_zero : (2 : ℚ) ≠ 0)]
  rw [mul_assoc]

private theorem half64_eq_powerOfTwo :
    (⟨0x3fe0000000000000⟩ : Binary64) = Portable.powerOfTwo (-1) := by decide

private theorem heron_alg_id {y s : ℝ} (hy : y ≠ 0) :
    (y + s ^ 2 / y) * (1 / 2) - s = (y - s) ^ 2 / (2 * y) := by
  have h2y : 2 * y ≠ 0 := mul_ne_zero two_ne_zero hy
  have h12 : (1 / 2 : ℝ) * (2 * y) = y := by ring
  rw [eq_div_iff h2y, sub_mul, mul_assoc (y + s ^ 2 / y), h12, add_mul, div_mul_cancel₀ _ hy]
  ring

private theorem sqrtStep_contract (mantissa guess : Binary64) (m s ε : ℝ)
    (hmFin : mantissa.Finite) (hgFin : guess.Finite)
    (hmEq : (numerical64 mantissa : ℝ) = m)
    (hmLo : 1 ≤ m) (hmHi : m ≤ 4)
    (hs : s = Real.sqrt m)
    (hgLo : 9 / 10 ≤ (numerical64 guess : ℝ)) (hgHi : (numerical64 guess : ℝ) ≤ 5 / 2)
    (hε : |(numerical64 guess : ℝ) - s| ≤ ε) :
    (Portable.sqrtStep mantissa guess).Finite ∧
      |(numerical64 (Portable.sqrtStep mantissa guess) : ℝ) - s| ≤
        ε ^ 2 / (2 * (numerical64 guess : ℝ)) + (2 : ℝ) ^ (-49 : Int) := by
  set y : ℝ := (numerical64 guess : ℝ)
  have hyPos : 0 < y := lt_of_lt_of_le (by norm_num) hgLo
  have hmPos : 0 < m := lt_of_lt_of_le zero_lt_one hmLo
  have hyNe_q : numerical64 guess ≠ 0 := fun h0 =>
    ne_of_gt hyPos (by simp only [y, h0, Rat.cast_zero])
  have hmy : |m / y| ≤ 40 / 9 := by
    rw [abs_of_pos (div_pos hmPos hyPos), div_le_iff₀ hyPos]
    exact le_trans hmHi (le_trans (by norm_num : (4 : ℝ) ≤ (40 / 9) * (9 / 10))
      (mul_le_mul_of_nonneg_left hgLo (by norm_num)))
  have hdivBound_r : |m / y| ≤ 5 := le_trans hmy (by norm_num)
  have hdivBound_q : |numerical64 mantissa / numerical64 guess| ≤ 65536 :=
    rat_abs_le_65536 (by rw [Rat.cast_div, hmEq]) (le_trans hdivBound_r (by norm_num))
  have hdivFin : (mantissa.div guess).Finite :=
    (binary64_div_finite_error mantissa guess hmFin hgFin hyNe_q hdivBound_q).1
  have hdivRound := binary64_div_roundNearestEven mantissa guess hmFin hgFin hyNe_q hdivFin
  rw [hmEq] at hdivRound
  have hdivLe8 : |m / y| ≤ (2 : ℝ) ^ (3 : Int) := le_trans hdivBound_r (by norm_num)
  have hdivErr : |(numerical64 (mantissa.div guess) : ℝ) - m / y| ≤ (2 : ℝ) ^ (-50 : Int) := by
    rw [hdivRound]
    have h := roundAt64_local (m / y) 3 hdivLe8 (by decide)
    rwa [two_zpow_div_two (show (3 : Int) - 52 - 1 = -50 by rfl)] at h
  have h1y : |y| ≤ 5 / 2 := (abs_of_pos hyPos).symm ▸ hgHi
  have hdivAbs : |(numerical64 (mantissa.div guess) : ℝ)| ≤ (2 : ℝ) ^ (-50 : Int) + 40 / 9 := by
    have ht := abs_add_le ((numerical64 (mantissa.div guess) : ℝ) - m / y) (m / y)
    rw [sub_add_cancel] at ht
    exact le_trans ht (add_le_add hdivErr hmy)
  have hsumPre : |y + (numerical64 (mantissa.div guess) : ℝ)| ≤
      5 / 2 + ((2 : ℝ) ^ (-50 : Int) + 40 / 9) :=
    le_trans (abs_add_le y _) (add_le_add h1y hdivAbs)
  have h2m50_le : (2 : ℝ) ^ (-50 : Int) ≤ 1 / 100 := two_zpow_le_100th (by decide)
  have hsumBound_r : |y + (numerical64 (mantissa.div guess) : ℝ)| ≤ (2 : ℝ) ^ (3 : Int) := by
    have h1 : (5 / 2 : ℝ) + ((2 : ℝ) ^ (-50 : Int) + 40 / 9) ≤ (2 : ℝ) ^ (3 : Int) :=
      le_trans (add_le_add_right (add_le_add_left h2m50_le _) _) (by norm_num)
    exact le_trans hsumPre h1
  have hsumBound_q : |numerical64 guess + numerical64 (mantissa.div guess)| ≤ 65536 :=
    rat_abs_le_65536 (by rw [Rat.cast_add]) (le_trans hsumBound_r (by norm_num))
  have hsumFin : (guess.add (mantissa.div guess)).Finite :=
    (binary64_add_finite_error guess (mantissa.div guess) hgFin hdivFin hsumBound_q).1
  have hsumRound := binary64_add_roundNearestEven guess (mantissa.div guess) hgFin hdivFin hsumFin
  have hsumErr : |(numerical64 (guess.add (mantissa.div guess)) : ℝ) -
      (y + (numerical64 (mantissa.div guess) : ℝ))| ≤ (2 : ℝ) ^ (-50 : Int) := by
    rw [hsumRound]
    have h := roundAt64_local _ 3 hsumBound_r (by decide)
    rwa [two_zpow_div_two (show (3 : Int) - 52 - 1 = -50 by rfl)] at h
  have hsumAbs : |(numerical64 (guess.add (mantissa.div guess)) : ℝ)| ≤ 8 := by
    have ht := abs_add_le
      ((numerical64 (guess.add (mantissa.div guess)) : ℝ) -
        (y + (numerical64 (mantissa.div guess) : ℝ)))
      (y + (numerical64 (mantissa.div guess) : ℝ))
    rw [sub_add_cancel] at ht
    have h1 := le_trans ht (add_le_add hsumErr hsumPre)
    have h2 : (2 : ℝ) ^ (-50 : Int) + (5 / 2 + ((2 : ℝ) ^ (-50 : Int) + 40 / 9)) ≤ 8 :=
      le_trans (add_le_add h2m50_le (add_le_add_right (add_le_add_left h2m50_le _) _)) (by norm_num)
    exact le_trans h1 h2
  have hprodBound_r : |(numerical64 (guess.add (mantissa.div guess)) : ℝ) * (1 / 2)| ≤
      (2 : ℝ) ^ (2 : Int) := by
    rw [abs_mul, abs_of_pos half_pos_r]
    exact le_trans (mul_le_mul_of_nonneg_right hsumAbs half_nonneg_r) (by norm_num)
  have hprodBound_q :
      |numerical64 (guess.add (mantissa.div guess)) *
        numerical64 (⟨0x3fe0000000000000⟩ : Binary64)| ≤ 65536 :=
    rat_abs_le_65536 (by rw [Rat.cast_mul, half64_val, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat])
      (le_trans hprodBound_r (by norm_num))
  have hstepFin : (Portable.sqrtStep mantissa guess).Finite :=
    (binary64_mul_finite_error (guess.add (mantissa.div guess)) ⟨0x3fe0000000000000⟩
      hsumFin half64_fin hprodBound_q).1
  have hstepRound := binary64_mul_roundNearestEven (guess.add (mantissa.div guess))
    ⟨0x3fe0000000000000⟩ hsumFin half64_fin hstepFin
  rw [half64_val] at hstepRound
  push_cast at hstepRound
  have hmulErr : |(numerical64 (Portable.sqrtStep mantissa guess) : ℝ) -
      (numerical64 (guess.add (mantissa.div guess)) : ℝ) * (1 / 2)| ≤ (2 : ℝ) ^ (-51 : Int) := by
    change |(numerical64 ((guess.add (mantissa.div guess)).mul ⟨0x3fe0000000000000⟩) : ℝ) - _| ≤ _
    rw [hstepRound]
    have h := roundAt64_local _ 2 hprodBound_r (by decide)
    rwa [two_zpow_div_two (show (2 : Int) - 52 - 1 = -51 by rfl)] at h
  have hsSq : s ^ 2 = m := hs ▸ Real.sq_sqrt hmPos.le
  have halg : (y + m / y) * (1 / 2) - s = (y - s) ^ 2 / (2 * y) := by
    rw [← hsSq]; exact heron_alg_id (ne_of_gt hyPos)
  have h2yPos : 0 < 2 * y := mul_pos zero_lt_two hyPos
  have halgBound : |(y + m / y) * (1 / 2) - s| ≤ ε ^ 2 / (2 * y) := by
    rw [halg, abs_of_nonneg (div_nonneg (sq_nonneg _) h2yPos.le)]
    have hsq : (y - s) ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hε 2
    exact div_le_div_of_nonneg_right hsq h2yPos.le
  refine ⟨hstepFin, ?_⟩
  have hstep_sum : |(numerical64 (guess.add (mantissa.div guess)) : ℝ) * (1 / 2) -
      (y + (numerical64 (mantissa.div guess) : ℝ)) * (1 / 2)| ≤ (2 : ℝ) ^ (-51 : Int) := by
    rw [← sub_mul, abs_mul, abs_of_pos half_pos_r,
      ← zpow_mul_half (show (-50 : Int) + -1 = -51 by rfl)]
    exact mul_le_mul_of_nonneg_right hsumErr half_nonneg_r
  have hstep_div : |(y + (numerical64 (mantissa.div guess) : ℝ)) * (1 / 2) -
      (y + m / y) * (1 / 2)| ≤ (2 : ℝ) ^ (-51 : Int) := by
    rw [← sub_mul, add_sub_add_left_eq_sub, abs_mul, abs_of_pos half_pos_r,
      ← zpow_mul_half (show (-50 : Int) + -1 = -51 by rfl)]
    exact mul_le_mul_of_nonneg_right hdivErr half_nonneg_r
  have h123 := abs_sub_le_three hmulErr hstep_sum hstep_div
  have h123_bound : (2 : ℝ) ^ (-51 : Int) + (2 : ℝ) ^ (-51 : Int) + (2 : ℝ) ^ (-51 : Int) ≤
      (2 : ℝ) ^ (-49 : Int) := by
    rw [two_zpow_add_self (show (-51 : Int) + 1 = -50 by rfl),
      ← two_zpow_add_self (show (-50 : Int) + 1 = -49 by rfl)]
    exact add_le_add_right (two_zpow_le (by decide)) _
  have htot := abs_sub_le_two (le_trans h123 h123_bound) halgBound
  rwa [add_comm] at htot

private theorem sqrtStep_tight (mantissa guess : Binary64) (m s ε : ℝ)
    (hmFin : mantissa.Finite) (hgFin : guess.Finite)
    (hmEq : (numerical64 mantissa : ℝ) = m)
    (hmLo : 1 ≤ m) (hmHi : m ≤ 4 - (2 : ℝ) ^ (-22 : Int))
    (hs : s = Real.sqrt m)
    (hε_small : ε ≤ (2 : ℝ) ^ (-30 : Int))
    (hε : |(numerical64 guess : ℝ) - s| ≤ ε) :
    (Portable.sqrtStep mantissa guess).Finite ∧
      |(numerical64 (Portable.sqrtStep mantissa guess) : ℝ) - s| < (2 : ℝ) ^ (-51 : Int) := by
  set y : ℝ := (numerical64 guess : ℝ)
  have hmPos : 0 < m := lt_of_lt_of_le zero_lt_one hmLo
  have hsLo : 1 ≤ s := by
    rw [hs, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hmLo
  have hsHi : s ≤ 2 - (2 : ℝ) ^ (-25 : Int) := hs ▸ sqrt_upper_gap hmHi
  have hyLo_s : s - ε ≤ y := sub_le_of_abs_sub hε
  have hyHi_s : y ≤ s + ε := le_add_of_abs_sub hε
  have hε100 : ε ≤ 1 / 100 := le_trans hε_small (two_zpow_le_100th (by decide))
  have hyLo : 99 / 100 ≤ y :=
    le_trans (by norm_num : (99 / 100 : ℝ) ≤ 1 - 1 / 100) (le_trans (sub_le_sub hsLo hε100) hyLo_s)
  have hε_gap : ε ≤ (2 : ℝ) ^ (-26 : Int) :=
    le_trans hε_small (two_zpow_le (by decide))
  have hyHi : y ≤ 2 - (2 : ℝ) ^ (-26 : Int) := by
    have hsub :
        (2 - (2 : ℝ) ^ (-25 : Int)) + (2 : ℝ) ^ (-26 : Int) = 2 - (2 : ℝ) ^ (-26 : Int) := by
      rw [← two_zpow_add_self (show (-26 : Int) + 1 = -25 by rfl)]
      ring
    exact le_trans hyHi_s (hsub ▸ add_le_add hsHi hε_gap)
  have hyPos : 0 < y := lt_of_lt_of_le (by norm_num) hyLo
  have hyNe_q : numerical64 guess ≠ 0 := fun h0 =>
    ne_of_gt hyPos (by simp only [y, h0, Rat.cast_zero])
  have hmy_le2 : m / y ≤ 2 := by
    rw [div_le_iff₀ hyPos]
    have h1 : m = s ^ 2 := hs ▸ (Real.sq_sqrt hmPos.le).symm
    have hε_half : 2 * ε ≤ (2 : ℝ) ^ (-25 : Int) := by
      have hm := mul_le_mul_of_nonneg_left hε_small zero_le_two
      rw [two_mul_zpow (show (1 : Int) + -30 = -29 by rfl)] at hm
      exact le_trans hm (two_zpow_le (by decide))
    have h2 : s ^ 2 ≤ 2 * y := by
      have ha : s ^ 2 ≤ s * (2 - (2 : ℝ) ^ (-25 : Int)) :=
        sq s ▸ mul_le_mul_of_nonneg_left hsHi (le_trans zero_le_one hsLo)
      have hb : s * (2 - (2 : ℝ) ^ (-25 : Int)) ≤ 2 * s - (2 : ℝ) ^ (-25 : Int) := by
        rw [mul_sub, mul_comm s 2]
        exact sub_le_sub_left (le_mul_of_one_le_left (two_zpow_nonneg _) hsLo) _
      have hc : 2 * s - (2 : ℝ) ^ (-25 : Int) ≤ 2 * y := by
        have hmul := mul_le_mul_of_nonneg_left hyLo_s zero_le_two
        rw [mul_sub] at hmul
        exact le_trans (sub_le_sub_left hε_half _) hmul
      exact le_trans ha (le_trans hb hc)
    exact h1 ▸ h2
  have hdivBound_r : |m / y| ≤ (2 : ℝ) ^ (1 : Int) := by
    rw [abs_of_pos (div_pos hmPos hyPos), zpow_one]
    exact hmy_le2
  have hdivBound_q : |numerical64 mantissa / numerical64 guess| ≤ 65536 :=
    rat_abs_le_65536 (by rw [Rat.cast_div, hmEq]) (le_trans hdivBound_r (by norm_num))
  have hdivFin : (mantissa.div guess).Finite :=
    (binary64_div_finite_error mantissa guess hmFin hgFin hyNe_q hdivBound_q).1
  have hdivRound := binary64_div_roundNearestEven mantissa guess hmFin hgFin hyNe_q hdivFin
  rw [hmEq] at hdivRound
  have hdivErr : |(numerical64 (mantissa.div guess) : ℝ) - m / y| ≤ (2 : ℝ) ^ (-52 : Int) := by
    rw [hdivRound]
    have h := roundAt64_local (m / y) 1 hdivBound_r (by decide)
    rwa [two_zpow_div_two (show (1 : Int) - 52 - 1 = -52 by rfl)] at h
  have hy2 : y ≤ 2 := le_trans hyHi (sub_le_self 2 (two_zpow_nonneg _))
  have hmy_lo : 1 / 2 ≤ m / y :=
    (le_div_iff₀ hyPos).mpr (le_trans (mul_le_mul_of_nonneg_left hy2 half_nonneg_r)
      (by rw [one_div_mul_cancel two_ne_zero]; exact hmLo))
  have hdivPos : 1 / 2 - (2 : ℝ) ^ (-52 : Int) ≤ (numerical64 (mantissa.div guess) : ℝ) :=
    le_trans (sub_le_sub_right hmy_lo _) (sub_le_of_abs_sub hdivErr)
  have hsumExact_hi : y + (numerical64 (mantissa.div guess) : ℝ) ≤ 4 - (2 : ℝ) ^ (-27 : Int) := by
    have hdiv_ub : (numerical64 (mantissa.div guess) : ℝ) ≤ 2 + (2 : ℝ) ^ (-52 : Int) :=
      le_trans (le_add_of_abs_sub hdivErr) (add_le_add_left hmy_le2 _)
    have hadd := add_le_add hyHi hdiv_ub
    have hgap : (2 - (2 : ℝ) ^ (-26 : Int)) + (2 + (2 : ℝ) ^ (-52 : Int)) ≤
        4 - (2 : ℝ) ^ (-27 : Int) := by
      have h1 : (2 - (2 : ℝ) ^ (-26 : Int)) + (2 + (2 : ℝ) ^ (-52 : Int)) =
          4 - (2 : ℝ) ^ (-27 : Int) - ((2 : ℝ) ^ (-27 : Int) - (2 : ℝ) ^ (-52 : Int)) := by
        rw [← two_zpow_add_self (show (-27 : Int) + 1 = -26 by rfl)]
        ring
      rw [h1]
      exact sub_le_self _ (sub_nonneg.mpr (two_zpow_le (by decide)))
    exact le_trans hadd hgap
  have hsumExact_lo : 1 ≤ y + (numerical64 (mantissa.div guess) : ℝ) := by
    have h2m52 : (2 : ℝ) ^ (-52 : Int) ≤ 1 / 100 := two_zpow_le_100th (by decide)
    exact le_trans (by norm_num : (1 : ℝ) ≤ 99 / 100 + (1 / 2 - 1 / 100))
      (add_le_add hyLo (le_trans (sub_le_sub_left h2m52 _) hdivPos))
  have hsumBound_r : |y + (numerical64 (mantissa.div guess) : ℝ)| ≤ (2 : ℝ) ^ (2 : Int) := by
    rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hsumExact_lo), two_zpow_two_eq_four]
    exact le_trans hsumExact_hi (sub_le_self 4 (two_zpow_nonneg _))
  have hsumBound_q : |numerical64 guess + numerical64 (mantissa.div guess)| ≤ 65536 :=
    rat_abs_le_65536 (by rw [Rat.cast_add]) (le_trans hsumBound_r (by norm_num))
  have hsumFin : (guess.add (mantissa.div guess)).Finite :=
    (binary64_add_finite_error guess (mantissa.div guess) hgFin hdivFin hsumBound_q).1
  have hsumRound := binary64_add_roundNearestEven guess (mantissa.div guess) hgFin hdivFin hsumFin
  have hsumErr : |(numerical64 (guess.add (mantissa.div guess)) : ℝ) -
      (y + (numerical64 (mantissa.div guess) : ℝ))| ≤ (2 : ℝ) ^ (-51 : Int) := by
    rw [hsumRound]
    have h := roundAt64_local _ 2 hsumBound_r (by decide)
    rwa [two_zpow_div_two (show (2 : Int) - 52 - 1 = -51 by rfl)] at h
  have hsumLo : (1 / 2 : ℝ) ≤ (numerical64 (guess.add (mantissa.div guess)) : ℝ) :=
    le_trans (two_zpow_sub_ge_half (by decide : (-51 : Int) ≤ -1))
      (le_trans (sub_le_sub_right hsumExact_lo _) (sub_le_of_abs_sub hsumErr))
  have hsumHi : (numerical64 (guess.add (mantissa.div guess)) : ℝ) < 4 := by
    have hhi := le_trans (le_add_of_abs_sub hsumErr) (add_le_add_left hsumExact_hi _)
    have hlt : (2 : ℝ) ^ (-51 : Int) < (2 : ℝ) ^ (-27 : Int) := two_zpow_lt (by decide)
    have h4 : (4 - (2 : ℝ) ^ (-27 : Int)) + (2 : ℝ) ^ (-51 : Int) < 4 := by
      rw [sub_add_eq_add_sub, sub_lt_iff_lt_add]
      exact add_lt_add_right hlt 4
    exact lt_of_le_of_lt hhi h4
  have hhalfExact := scale_normal64_band_exact (guess.add (mantissa.div guess)) (-1)
    hsumFin hsumLo hsumHi (by decide) (by decide)
  rw [← half64_eq_powerOfTwo] at hhalfExact
  have hstepFin : (Portable.sqrtStep mantissa guess).Finite := hhalfExact.1
  have hstepVal : (numerical64 (Portable.sqrtStep mantissa guess) : ℝ) =
      (numerical64 (guess.add (mantissa.div guess)) : ℝ) * (1 / 2) := by
    change (numerical64 ((guess.add (mantissa.div guess)).mul ⟨0x3fe0000000000000⟩) : ℝ) = _
    have hr := congrArg (fun q : ℚ => (q : ℝ)) hhalfExact.2
    simp only [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat] at hr
    rwa [two_zpow_neg_one] at hr
  have hsSq : s ^ 2 = m := hs ▸ Real.sq_sqrt hmPos.le
  have halg : (y + m / y) * (1 / 2) - s = (y - s) ^ 2 / (2 * y) := by
    rw [← hsSq]; exact heron_alg_id (ne_of_gt hyPos)
  have h2yPos : 0 < 2 * y := mul_pos zero_lt_two hyPos
  have halgBound : |(y + m / y) * (1 / 2) - s| ≤ (2 : ℝ) ^ (-60 : Int) := by
    rw [halg, abs_of_nonneg (div_nonneg (sq_nonneg _) h2yPos.le)]
    have hsq : (y - s) ^ 2 ≤ (2 : ℝ) ^ (-60 : Int) := by
      rw [← sq_abs, ← two_zpow_mul_eq (show (-30 : Int) + -30 = -60 by rfl), ← sq]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_trans hε hε_small) 2
    have hden : (1 : ℝ) ≤ 2 * y :=
      le_trans (by norm_num : (1 : ℝ) ≤ 2 * (99 / 100)) (mul_le_mul_of_nonneg_left hyLo zero_le_two)
    have hd := div_le_div_of_nonneg_left (two_zpow_nonneg (-60)) zero_lt_one hden
    rw [div_one] at hd
    exact le_trans (div_le_div_of_nonneg_right hsq h2yPos.le) hd
  refine ⟨hstepFin, ?_⟩
  have hstep_sum : |(numerical64 (Portable.sqrtStep mantissa guess) : ℝ) -
      (y + (numerical64 (mantissa.div guess) : ℝ)) * (1 / 2)| ≤ (2 : ℝ) ^ (-52 : Int) := by
    rw [hstepVal, ← sub_mul, abs_mul, abs_of_pos half_pos_r,
      ← zpow_mul_half (show (-51 : Int) + -1 = -52 by rfl)]
    exact mul_le_mul_of_nonneg_right hsumErr half_nonneg_r
  have hstep_div : |(y + (numerical64 (mantissa.div guess) : ℝ)) * (1 / 2) -
      (y + m / y) * (1 / 2)| ≤ (2 : ℝ) ^ (-53 : Int) := by
    rw [← sub_mul, add_sub_add_left_eq_sub, abs_mul, abs_of_pos half_pos_r,
      ← zpow_mul_half (show (-52 : Int) + -1 = -53 by rfl)]
    exact mul_le_mul_of_nonneg_right hdivErr half_nonneg_r
  have h123 := abs_sub_le_three hstep_sum hstep_div halgBound
  have hlt : (2 : ℝ) ^ (-52 : Int) + (2 : ℝ) ^ (-53 : Int) + (2 : ℝ) ^ (-60 : Int) <
      (2 : ℝ) ^ (-51 : Int) := by
    rw [← two_zpow_add_self (show (-52 : Int) + 1 = -51 by rfl), add_assoc,
      ← two_zpow_add_self (show (-53 : Int) + 1 = -52 by rfl)]
    exact add_lt_add_right (add_lt_add_right (two_zpow_lt (by decide)) _) _
  exact lt_of_le_of_lt h123 hlt

private theorem sqrtHeron5_error (mantissa : Binary64) (m : ℝ)
    (hmFin : mantissa.Finite) (hmEq : (numerical64 mantissa : ℝ) = m)
    (hmLo : 1 ≤ m) (hmHi : m ≤ 4 - (2 : ℝ) ^ (-22 : Int)) :
    let y0 : Binary64 := ⟨0x3ff8000000000000⟩
    let y1 := Portable.sqrtStep mantissa y0
    let y2 := Portable.sqrtStep mantissa y1
    let y3 := Portable.sqrtStep mantissa y2
    let y4 := Portable.sqrtStep mantissa y3
    let y5 := Portable.sqrtStep mantissa y4
    y5.Finite ∧ |(numerical64 y5 : ℝ) - Real.sqrt m| < (2 : ℝ) ^ (-51 : Int) := by
  dsimp only
  set s : ℝ := Real.sqrt m
  have hm4 : m ≤ 4 := le_trans hmHi (sub_le_self 4 (two_zpow_nonneg _))
  have hsLo : 1 ≤ s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hmLo
  have hsHi : s ≤ 2 := by
    have h := Real.sqrt_le_sqrt hm4
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    exact h4 ▸ h
  set y0 : Binary64 := ⟨0x3ff8000000000000⟩
  set y1 := Portable.sqrtStep mantissa y0
  set y2 := Portable.sqrtStep mantissa y1
  set y3 := Portable.sqrtStep mantissa y2
  set y4 := Portable.sqrtStep mantissa y3
  set y5 := Portable.sqrtStep mantissa y4
  have hy0Val : (numerical64 y0 : ℝ) = 3 / 2 := by
    dsimp [y0]; rw [threeHalves64_val]; push_cast; rfl
  have he0 : |(numerical64 y0 : ℝ) - s| ≤ 1 / 2 := by
    rw [hy0Val, abs_le]
    exact ⟨le_trans (by norm_num : -(1 / 2 : ℝ) ≤ 3 / 2 - 2) (sub_le_sub_left hsHi _),
      le_trans (sub_le_sub_left hsLo _) (by norm_num)⟩
  have h1 := sqrtStep_contract mantissa y0 m s (1 / 2) hmFin threeHalves64_fin hmEq
    hmLo hm4 rfl (by rw [hy0Val]; norm_num) (by rw [hy0Val]; norm_num) he0
  have h2m49_20 : (2 : ℝ) ^ (-49 : Int) ≤ (2 : ℝ) ^ (-20 : Int) := two_zpow_le (by decide)
  have he1 : |(numerical64 y1 : ℝ) - s| ≤ 1 / 11 := by
    have h := h1.2
    rw [hy0Val] at h
    exact le_trans h (le_trans (add_le_add_right h2m49_20 _) (by norm_num))
  have hy1Lo : 9 / 10 ≤ (numerical64 y1 : ℝ) :=
    le_trans (by norm_num : (9 / 10 : ℝ) ≤ 1 - 1 / 11)
      (le_trans (sub_le_sub_right hsLo _) (sub_le_of_abs_sub he1))
  have hy1Hi : (numerical64 y1 : ℝ) ≤ 5 / 2 :=
    le_trans (le_add_of_abs_sub he1) (le_trans (add_le_add_left hsHi _) (by norm_num))
  have h2 := sqrtStep_contract mantissa y1 m s (1 / 11) hmFin h1.1 hmEq
    hmLo hm4 rfl hy1Lo hy1Hi he1
  have he2 : |(numerical64 y2 : ℝ) - s| ≤ 1 / 200 := by
    have hden : (9 / 5 : ℝ) ≤ 2 * (numerical64 y1 : ℝ) :=
      le_trans (by norm_num : (9 / 5 : ℝ) ≤ 2 * (9 / 10))
        (mul_le_mul_of_nonneg_left hy1Lo zero_le_two)
    have hdiv : (1 / 11 : ℝ) ^ 2 / (2 * (numerical64 y1 : ℝ)) ≤ (1 / 11 : ℝ) ^ 2 / (9 / 5) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden
    exact le_trans h2.2 (le_trans (add_le_add hdiv h2m49_20) (by norm_num))
  have hy2Lo : 199 / 200 ≤ (numerical64 y2 : ℝ) :=
    le_trans (by norm_num : (199 / 200 : ℝ) ≤ 1 - 1 / 200)
      (le_trans (sub_le_sub_right hsLo _) (sub_le_of_abs_sub he2))
  have hy2Hi : (numerical64 y2 : ℝ) ≤ 5 / 2 :=
    le_trans (le_add_of_abs_sub he2) (le_trans (add_le_add_left hsHi _) (by norm_num))
  have h3 := sqrtStep_contract mantissa y2 m s (1 / 200) hmFin h2.1 hmEq
    hmLo hm4 rfl (le_trans (by norm_num) hy2Lo) hy2Hi he2
  have he3 : |(numerical64 y3 : ℝ) - s| ≤ (2 : ℝ) ^ (-16 : Int) := by
    have hden : (199 / 100 : ℝ) ≤ 2 * (numerical64 y2 : ℝ) :=
      le_trans (by norm_num : (199 / 100 : ℝ) ≤ 2 * (199 / 200))
        (mul_le_mul_of_nonneg_left hy2Lo zero_le_two)
    have hdiv : (1 / 200 : ℝ) ^ 2 / (2 * (numerical64 y2 : ℝ)) ≤
        (1 / 200 : ℝ) ^ 2 / (199 / 100) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden
    exact le_trans h3.2 (le_trans (add_le_add hdiv h2m49_20) (by norm_num))
  have hy3Lo : 9 / 10 ≤ (numerical64 y3 : ℝ) :=
    le_trans (by norm_num : (9 / 10 : ℝ) ≤ 1 - (2 : ℝ) ^ (-16 : Int))
      (le_trans (sub_le_sub_right hsLo _) (sub_le_of_abs_sub he3))
  have hy3Hi : (numerical64 y3 : ℝ) ≤ 5 / 2 :=
    le_trans (le_add_of_abs_sub he3)
      (le_trans (add_le_add_left hsHi _) (by norm_num))
  have h4 := sqrtStep_contract mantissa y3 m s ((2 : ℝ) ^ (-16 : Int)) hmFin h3.1 hmEq
    hmLo hm4 rfl hy3Lo hy3Hi he3
  have he4 : |(numerical64 y4 : ℝ) - s| ≤ (2 : ℝ) ^ (-30 : Int) := by
    have hden : (1 : ℝ) ≤ 2 * (numerical64 y3 : ℝ) :=
      le_trans (by norm_num : (1 : ℝ) ≤ 2 * (9 / 10))
        (mul_le_mul_of_nonneg_left hy3Lo zero_le_two)
    have hsq : ((2 : ℝ) ^ (-16 : Int)) ^ 2 = (2 : ℝ) ^ (-32 : Int) := by
      rw [sq, two_zpow_mul_eq (show (-16 : Int) + -16 = -32 by rfl)]
    have hdiv :
        ((2 : ℝ) ^ (-16 : Int)) ^ 2 / (2 * (numerical64 y3 : ℝ)) ≤ (2 : ℝ) ^ (-32 : Int) := by
      rw [hsq]
      have hd := div_le_div_of_nonneg_left (two_zpow_nonneg (-32)) zero_lt_one hden
      rwa [div_one] at hd
    have hsum : (2 : ℝ) ^ (-32 : Int) + (2 : ℝ) ^ (-49 : Int) ≤ (2 : ℝ) ^ (-30 : Int) := by
      rw [← two_zpow_add_self (show (-31 : Int) + 1 = -30 by rfl)]
      exact add_le_add (two_zpow_le (by decide)) (two_zpow_le (by decide))
    exact le_trans h4.2 (le_trans (add_le_add_left hdiv _) hsum)
  exact sqrtStep_tight mantissa y4 m s ((2 : ℝ) ^ (-30 : Int)) hmFin h4.1 hmEq
    hmLo hmHi rfl le_rfl he4

private theorem nearestEvenInt_eq_of_open_interval (x : ℝ) (n : Int)
    (hlo : (n : ℝ) - 1 / 2 < x) (hhi : x < (n : ℝ) + 1 / 2) :
    nearestEvenInt x = n := by
  by_cases hge : (n : ℝ) ≤ x
  · have hlt1 : x < (n : ℝ) + 1 :=
      lt_trans hhi (add_lt_add_right (by norm_num : (1 / 2 : ℝ) < 1) _)
    have hfl : ⌊x⌋ = n := Int.floor_eq_iff.mpr ⟨hge, hlt1⟩
    rw [← hfl]
    exact nearestEvenInt_eq_floor_of_frac_lt_half x (hfl ▸ sub_lt_iff_lt_add'.mpr hhi)
  · have hlt : x < (n : ℝ) := lt_of_not_ge hge
    have hfl : ⌊x⌋ = n - 1 := by
      rw [Int.floor_eq_iff, Int.cast_sub, Int.cast_one, sub_add_cancel]
      exact ⟨le_of_lt (lt_trans (sub_lt_sub_left (by norm_num : (1 / 2 : ℝ) < 1) _) hlo), hlt⟩
    have hgt : (1 / 2 : ℝ) < x - ((n - 1 : Int) : ℝ) := by
      rw [Int.cast_sub, Int.cast_one, lt_sub_iff_add_lt]
      have h1 : (1 / 2 : ℝ) + ((n : ℝ) - 1) = (n : ℝ) - 1 / 2 := by ring
      rw [h1]
      exact hlo
    have hc := nearestEvenInt_eq_ceil_of_frac_gt_half x (hfl ▸ hgt)
    rw [hfl] at hc
    omega

private theorem sqrt_mantissa_midpoint_gap (q₀ : Nat) (oddExp : Bool) (n : Int)
    (hqLo : 2 ^ 23 ≤ q₀) (hqHi : q₀ < 2 ^ 24)
    (hgt1 : oddExp = false → 2 ^ 23 < q₀) :
    let m : ℝ := if oddExp then (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int)
      else (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int)
    (2 : ℝ) ^ (-28 : Int) ≤ |Real.sqrt m * (2 : ℝ) ^ (23 : Nat) - ((n : ℝ) + 1 / 2)| := by
  dsimp only
  set m : ℝ := if oddExp then (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int)
    else (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int)
  have hmLo : 1 < m := by
    cases oddExp
    · simp only [Bool.false_eq_true, ↓reduceIte, m]
      have h1 : (2 : ℝ) ^ (23 : Nat) < (q₀ : ℝ) := by exact_mod_cast hgt1 rfl
      rw [← zpow_zero (2 : ℝ), ← two_npow_mul_zpow (n := 23) (b := -23) (c := 0) rfl]
      exact mul_lt_mul_of_pos_right h1 (two_zpow_pos _)
    · simp only [↓reduceIte, m]
      have h1 : (2 : ℝ) ^ (23 : Nat) ≤ (q₀ : ℝ) := by exact_mod_cast hqLo
      have hlt : (1 : ℝ) < (2 : ℝ) ^ (23 : Nat) * (2 : ℝ) ^ (-22 : Int) := by
        rw [two_npow_mul_zpow (n := 23) (b := -22) (c := 1) rfl, zpow_one]; exact one_lt_two
      exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right h1 (two_zpow_nonneg _))
  have hmHi : m < 4 := by
    have h2 : (q₀ : ℝ) < (2 : ℝ) ^ (24 : Nat) := by exact_mod_cast hqHi
    cases oddExp
    · simp only [Bool.false_eq_true, ↓reduceIte, m]
      have hlt := mul_lt_mul_of_pos_right h2 (two_zpow_pos (-23))
      rw [two_npow_mul_zpow (n := 24) (b := -23) (c := 1) rfl, zpow_one] at hlt
      exact lt_trans hlt (by norm_num)
    · simp only [↓reduceIte, m]
      have hlt := mul_lt_mul_of_pos_right h2 (two_zpow_pos (-22))
      rw [two_npow_mul_zpow (n := 24) (b := -22) (c := 2) rfl] at hlt
      exact lt_of_lt_of_eq hlt (by norm_num)
  set B : ℝ := Real.sqrt m * (2 : ℝ) ^ (23 : Nat)
  have h23pos : (0 : ℝ) < (2 : ℝ) ^ (23 : Nat) := pow_pos zero_lt_two 23
  have hB_lo : (2 : ℝ) ^ (23 : Nat) < B := by
    have h1 : 1 < Real.sqrt m := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hmLo
    have hm := mul_lt_mul_of_pos_right h1 h23pos
    rwa [one_mul] at hm
  have hB_hi : B < (2 : ℝ) ^ (24 : Nat) := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have h2 : Real.sqrt m < 2 := h4 ▸ Real.sqrt_lt_sqrt (lt_trans zero_lt_one hmLo).le hmHi
    have h24 : (2 : ℝ) ^ (24 : Nat) = 2 * (2 : ℝ) ^ (23 : Nat) := by
      rw [pow_succ']
    exact h24 ▸ mul_lt_mul_of_pos_right h2 h23pos
  by_cases hfar : |B - ((n : ℝ) + 1 / 2)| ≥ 1
  · exact le_trans (two_zpow_le_one (by decide)) hfar
  · have hnear : |B - ((n : ℝ) + 1 / 2)| < 1 := lt_of_not_ge hfar
    have hmid_lo : B - 1 < (n : ℝ) + 1 / 2 := sub_lt_comm.mp (abs_lt.mp hnear).2
    have hmid_hi : (n : ℝ) + 1 / 2 < B + 1 := sub_lt_iff_lt_add'.mp (by
      rw [abs_sub_comm] at hnear; exact (abs_lt.mp hnear).2)
    have hmid_pos : 0 < (n : ℝ) + 1 / 2 :=
      lt_trans (sub_pos.mpr (lt_trans (one_lt_pow₀ one_lt_two (by decide : 23 ≠ 0)) hB_lo)) hmid_lo
    have hsum_pos : 0 < 2 * B + (2 * (n : ℝ) + 1) :=
      add_pos (mul_pos zero_lt_two (lt_trans h23pos hB_lo))
        (by rw [show 2 * (n : ℝ) + 1 = 2 * ((n : ℝ) + 1 / 2) by ring]
            exact mul_pos zero_lt_two hmid_pos)
    have hsum_lt : 2 * B + (2 * (n : ℝ) + 1) < (2 : ℝ) ^ (27 : Nat) := by
      have h2n1 : 2 * (n : ℝ) + 1 < 2 * B + 2 := by
        have hmul := mul_lt_mul_of_pos_left hmid_hi zero_lt_two
        rwa [mul_add, mul_add, mul_one, mul_one_div_cancel two_ne_zero] at hmul
      have h4B : 2 * B + (2 * (n : ℝ) + 1) < 4 * B + 2 := by
        have h := add_lt_add_right h2n1 (2 * B)
        exact lt_of_lt_of_eq h (by ring)
      have h4hi : 4 * B + 2 < 4 * (2 : ℝ) ^ (24 : Nat) + 2 :=
        add_lt_add_left (mul_lt_mul_of_pos_left hB_hi (by norm_num)) 2
      have h27 : 4 * (2 : ℝ) ^ (24 : Nat) + 2 < (2 : ℝ) ^ (27 : Nat) := by
        have h1 : (4 : ℝ) * (2 : ℝ) ^ (24 : Nat) = (2 : ℝ) ^ (26 : Nat) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
        have h2 : (2 : ℝ) ^ (27 : Nat) = (2 : ℝ) ^ (26 : Nat) + (2 : ℝ) ^ (26 : Nat) := by
          rw [pow_succ', two_mul]
        rw [h1, h2]
        have h2lt : (2 : ℝ) < (2 : ℝ) ^ (26 : Nat) := by
          have h := pow_lt_pow_right₀ (one_lt_two : (1 : ℝ) < 2) (by decide : 1 < 26)
          rwa [pow_one] at h
        exact add_lt_add_right h2lt _
      exact lt_trans h4B (lt_trans h4hi h27)
    have hdiff_sq : (2 * B) ^ 2 - (2 * (n : ℝ) + 1) ^ 2 =
        (2 * B - (2 * (n : ℝ) + 1)) * (2 * B + (2 * (n : ℝ) + 1)) := by ring
    have hB_sq : (2 * B) ^ 2 = m * (2 : ℝ) ^ (48 : Nat) := by
      dsimp [B]
      rw [mul_pow, mul_pow, Real.sq_sqrt (lt_trans zero_lt_one hmLo).le, ← pow_mul,
        mul_left_comm, ← pow_add]
    have heven_int : ∃ E : Int, (2 * B) ^ 2 = (2 * E : Int) := by
      rw [hB_sq]
      cases oddExp
      · simp only [Bool.false_eq_true, ↓reduceIte, m]
        refine ⟨(q₀ : Int) * 2 ^ 24, ?_⟩
        rw [mul_assoc, two_zpow_mul_npow (a := -23) (n := 48) (c := 25) rfl, zpow_ofNat,
          Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
          mul_left_comm, ← pow_succ']
      · simp only [↓reduceIte, m]
        refine ⟨(q₀ : Int) * 2 ^ 25, ?_⟩
        rw [mul_assoc, two_zpow_mul_npow (a := -22) (n := 48) (c := 26) rfl, zpow_ofNat,
          Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
          mul_left_comm, ← pow_succ']
    obtain ⟨E, hE⟩ := heven_int
    have hodd_ne : (2 * E - (2 * n + 1) ^ 2 : Int) ≠ 0 := by
      intro h0
      have h1 : (2 * n + 1) ^ 2 % 2 = 1 := by
        have : (2 * n + 1) ^ 2 = 2 * (2 * n ^ 2 + 2 * n) + 1 := by ring
        omega
      omega
    have hint_ge1 : (1 : ℝ) ≤ |(2 * B) ^ 2 - (2 * (n : ℝ) + 1) ^ 2| := by
      rw [hE]
      have hcast : (((2 * E : Int) : ℝ) - (2 * (n : ℝ) + 1) ^ 2) =
          (((2 * E - (2 * n + 1) ^ 2 : Int) : ℝ)) := by push_cast; rfl
      rw [hcast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hodd_ne)
    rw [hdiff_sq, abs_mul, abs_of_pos hsum_pos] at hint_ge1
    have hfactor : |2 * B - (2 * (n : ℝ) + 1)| = 2 * |B - ((n : ℝ) + 1 / 2)| := by
      have h : 2 * B - (2 * (n : ℝ) + 1) = 2 * (B - ((n : ℝ) + 1 / 2)) := by ring
      rw [h, abs_mul, abs_of_pos zero_lt_two]
    rw [hfactor] at hint_ge1
    have h1 : (1 : ℝ) ≤ 2 * |B - ((n : ℝ) + 1 / 2)| * (2 : ℝ) ^ (27 : Nat) :=
      le_trans hint_ge1 (mul_le_mul_of_nonneg_left hsum_lt.le
        (mul_nonneg zero_le_two (abs_nonneg _)))
    have hmul := mul_le_mul_of_nonneg_right h1 (two_zpow_nonneg (-28))
    have hpow : (2 : ℝ) * (2 : ℝ) ^ (27 : Nat) * (2 : ℝ) ^ (-28 : Int) = 1 := by
      rw [← pow_succ', two_npow_mul_zpow (n := 28) (b := -28) (c := 0) rfl, zpow_zero]
    rw [one_mul, mul_assoc (2 : ℝ) |B - ((n : ℝ) + 1 / 2)|, mul_left_comm (2 : ℝ),
      mul_assoc |B - ((n : ℝ) + 1 / 2)|, hpow, mul_one] at hmul
    exact hmul

theorem sqrt_zero : Portable.sqrt .zero = .zero := by decide

theorem sqrt_neg_nan (value : Binary32) (h : value.less .zero = true) :
    Portable.sqrt value = ⟨0x7fc00000⟩ := by
  unfold Portable.sqrt
  simp only [h, Bool.or_true, ↓reduceIte]

private theorem cexp32_scaled_unit (r : ℝ) (q : Int) (hr1 : 1 ≤ r) (hr2 : r < 2)
    (hq : -75 ≤ q) : cexp Format.binary32 (r * (2 : ℝ) ^ q) = q - 23 := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have ha_pos : 0 < r * (2 : ℝ) ^ q := mul_pos hr_pos (two_zpow_pos q)
  have hbin : binade (r * (2 : ℝ) ^ q) = q := by
    apply binade_eq_of_bounds _ q
    · rw [abs_of_pos ha_pos]
      have hm := mul_le_mul_of_nonneg_right hr1 (two_zpow_nonneg q)
      rwa [one_mul] at hm
    · rw [abs_of_pos ha_pos, two_zpow_mul_eq (show q + 1 = q + 1 by rfl) |>.symm, zpow_one,
        mul_comm ((2 : ℝ) ^ q) 2]
      exact mul_lt_mul_of_pos_right hr2 (two_zpow_pos q)
  rw [cexp32_of_pos ha_pos, hbin]
  omega

private theorem sqrt_exact_rounded_case_one (y5r : ℝ) (q : Int) (hq : -75 ≤ q)
    (hy5Err : |y5r - 1| < (2 : ℝ) ^ (-51 : Int)) :
    roundNearestEven Format.binary32 (y5r * (2 : ℝ) ^ q) =
      roundNearestEven Format.binary32 ((2 : ℝ) ^ q) := by
  rw [roundNearestEven_zpow Format.binary32 q (by change -149 ≤ q; omega)]
  by_cases hge : (2 : ℝ) ^ q ≤ y5r * (2 : ℝ) ^ q
  · apply roundNearestEven_just_above_zpow Format.binary32 q _
      (by change -149 + 24 ≤ q; omega) hge
    have hy5_lt : y5r < 1 + (2 : ℝ) ^ (-24 : Int) :=
      lt_of_lt_of_le (lt_add_of_abs_sub_lt hy5Err) (add_le_add_right (two_zpow_le (by decide)) 1)
    have hmul := mul_lt_mul_of_pos_right hy5_lt (two_zpow_pos q)
    rwa [add_mul, one_mul, two_zpow_mul_eq (show (-24 : Int) + q = q - 24 by omega)] at hmul
  · apply roundNearestEven_just_below_zpow Format.binary32 q _
      (by change -149 + 24 ≤ q; omega) _ (lt_of_not_ge hge)
    have hy5_gt : 1 - (2 : ℝ) ^ (-25 : Int) < y5r :=
      lt_of_le_of_lt (sub_le_sub_left (two_zpow_le (by decide)) 1) (sub_lt_of_abs_sub_lt hy5Err)
    have hmul := mul_lt_mul_of_pos_right hy5_gt (two_zpow_pos q)
    have heq : (1 - (2 : ℝ) ^ (-25 : Int)) * (2 : ℝ) ^ q =
        (2 : ℝ) ^ q - (2 : ℝ) ^ (q - (Format.binary32.mantissaBits : Int)) / 2 := by
      rw [sub_mul, one_mul, two_zpow_mul_eq (show (-25 : Int) + q = (q - 24) - 1 by omega),
        ← two_zpow_div_two rfl]
      rfl
    rwa [heq] at hmul

private theorem binary64_mant_val (exp frac : UInt64)
    (hexp : 1023 ≤ exp.toNat ∧ exp.toNat ≤ 1024) (hfrac : frac.toNat < 2 ^ 52) :
    (⟨frac ||| (exp <<< 52)⟩ : Binary64).Finite ∧
      numerical64 ⟨frac ||| (exp <<< 52)⟩ =
        ((2 ^ 52 + frac.toNat : Nat) : ℚ) * (2 : ℚ) ^ ((exp.toNat : Int) - 1075) := by
  let w : Binary64 := ⟨frac ||| (exp <<< 52)⟩
  have hbits : w.bits.toNat = exp.toNat * 2 ^ 52 + frac.toNat := by
    have hw := Conversion.wideFields_exact exp frac (by omega) hfrac
    rw [UInt64.or_comm] at hw
    exact hw
  have hfin : w.Finite := by
    change w.bits.toNat &&& (2 ^ 63 - 1) < 0x7ff0000000000000
    exact Nat.lt_of_le_of_lt Nat.and_le_left (by rw [hbits]; omega)
  have hsign : unpackSign (spec := Format.binary64) w.bits.toBitVec = 0#1 := by
    apply BitVec.eq_of_toNat_eq
    change (w.bits.toNat >>> 63) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow, hbits]; omega
  have hmag : w.magnitude = exp.toNat * 2 ^ 52 + frac.toNat := by
    change w.bits.toNat &&& (2 ^ 63 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, hbits, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hfin, ?_⟩
  rw [numerical64_fieldUnits w hfin, hsign, signOfBitVec0, hmag,
    fieldUnits_fields 52 exp.toNat frac.toNat hfrac,
    ite_eq_right (by omega : ¬ exp.toNat = 0)]
  simp only [signCoefficient, one_mul]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
    ← zpow_natCast (2 : ℚ) (exp.toNat - 1),
    two_zpow_q_mul_eq (a := ((exp.toNat - 1 : Nat) : Int)) (b := -1074)
      (c := (exp.toNat : Int) - 1075) (by omega)]

private theorem sqrt_pos_unpack (value : Binary32) (finite : value.Finite)
    (hpos_q : 0 < numerical32 value) :
    let bits := (Conversion.widen value).bits
    let expBiased : UInt64 := (bits >>> 52) &&& 0x7ff
    let oddExp : Bool := (expBiased &&& 1) == 0
    let mantissaExp : UInt64 := if oddExp then 1024 else 1023
    let mantissa : Binary64 :=
      ⟨(bits &&& (0xfffffffffffff : UInt64)) ||| (mantissaExp <<< 52)⟩
    let scale : Binary64 := ⟨((expBiased + 1023) >>> 1) <<< 52⟩
    let q : Int := (((expBiased.toNat + 1023) / 2 : Nat) : Int) - 1023
    ∃ q₀ : Nat, 2 ^ 23 ≤ q₀ ∧ q₀ < 2 ^ 24 ∧ mantissa.Finite ∧
      -75 ≤ q ∧ q ≤ 63 ∧ scale = Portable.powerOfTwo q ∧
      (numerical32 value : ℝ) = (numerical64 mantissa : ℝ) * (2 : ℝ) ^ (2 * q) ∧
      (numerical64 mantissa : ℝ) =
        (if oddExp then (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int)
         else (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int)) ∧
      1 ≤ (numerical64 mantissa : ℝ) ∧
      (numerical64 mantissa : ℝ) ≤ 4 - (2 : ℝ) ^ (-22 : Int) := by
  dsimp only
  have hdecomp := PortableLnError.widen_pos_decomp value finite hpos_q
  dsimp only at hdecomp
  obtain ⟨he_lo, he_hi, q₀, hq_lo, hq_hi, hmant0_val, hval_eq⟩ := hdecomp
  set bits := (Conversion.widen value).bits
  set expBiased : UInt64 := (bits >>> 52) &&& 0x7ff
  set e64 : Nat := expBiased.toNat
  set fracW : UInt64 := bits &&& (0xfffffffffffff : UInt64)
  set oddExp : Bool := (expBiased &&& 1) == 0
  set mantissaExp : UInt64 := if oddExp then 1024 else 1023
  set mantissa : Binary64 := ⟨fracW ||| (mantissaExp <<< 52)⟩
  set scale : Binary64 := ⟨((expBiased + 1023) >>> 1) <<< 52⟩
  have hfrac64_lt : fracW.toNat < 2 ^ 52 := Conversion.fraction64_bound bits
  have hodd_iff : oddExp = true ↔ e64 % 2 = 0 := by
    dsimp [oddExp, e64]
    simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and]
    change (expBiased.toNat &&& 1) = 0 ↔ expBiased.toNat % 2 = 0
    rw [Nat.and_one_is_mod]
  have hmantExp_toNat : mantissaExp.toNat = if oddExp then 1024 else 1023 := by
    dsimp [mantissaExp]; cases oddExp <;> rfl
  have hmantExp_bounds : 1023 ≤ mantissaExp.toNat ∧ mantissaExp.toNat ≤ 1024 := by
    rw [hmantExp_toNat]; cases oddExp <;> decide
  have hm0 := binary64_mant_val 1023 fracW (by decide) hfrac64_lt
  have hmant := binary64_mant_val mantissaExp fracW hmantExp_bounds hfrac64_lt
  have hmant_val_q : numerical64 mantissa =
      if oddExp then (q₀ : ℚ) * (2 : ℚ) ^ (-22 : Int)
      else (q₀ : ℚ) * (2 : ℚ) ^ (-23 : Int) := by
    cases ho : oddExp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hmant.2, hmantExp_toNat, ho]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hm0.2.symm.trans hmant0_val
    · simp only [↓reduceIte]
      rw [hmant.2, hmantExp_toNat, ho]
      simp only [↓reduceIte]
      have hexp1 : ((1024 : Nat) : Int) - 1075 = (-51 : Int) := by decide
      have hexp0 : ((UInt64.toNat 1023 : Nat) : Int) - 1075 = (-52 : Int) := by decide
      have hstep : ((2 ^ 52 + fracW.toNat : Nat) : ℚ) * (2 : ℚ) ^ (-51 : Int) =
          2 * (((2 ^ 52 + fracW.toNat : Nat) : ℚ) * (2 : ℚ) ^ (-52 : Int)) := by
        rw [mul_left_comm, two_mul_zpow_q (show (1 : Int) + -52 = -51 by rfl)]
      have hm0' := hm0.2
      rw [hexp0] at hm0'
      rw [hexp1, hstep, ← hm0', hmant0_val, mul_left_comm,
        two_mul_zpow_q (show (1 : Int) + -23 = -22 by rfl)]
  set q : Int := (((e64 + 1023) / 2 : Nat) : Int) - 1023
  have hq_bounds : -75 ≤ q ∧ q ≤ 63 := by dsimp [q]; omega
  have hscale_eq : scale = Portable.powerOfTwo q := by
    have harg : ((expBiased + 1023) >>> 1).toNat = (e64 + 1023) / 2 := by
      rw [UInt64.toNat_shiftRight, UInt64.toNat_add]
      change ((e64 + 1023) % 2 ^ 64) / 2 ^ (1 % 64) = (e64 + 1023) / 2
      rw [Nat.mod_eq_of_lt (by omega)]; rfl
    have hpow_arg : (((q + 1023) % (2 ^ 64)).toNat.toUInt64).toNat = (e64 + 1023) / 2 := by
      have hq1 : q + 1023 = (((e64 + 1023) / 2 : Nat) : Int) := by dsimp [q]; omega
      rw [hq1, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      change ((e64 + 1023) / 2) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    have hword : ((expBiased + 1023) >>> 1) = ((q + 1023) % (2 ^ 64)).toNat.toUInt64 :=
      UInt64.toNat.inj (harg.trans hpow_arg.symm)
    dsimp only [scale, Portable.powerOfTwo]
    rw [hword]
  have hval_decomp_r :
      (numerical32 value : ℝ) = (numerical64 mantissa : ℝ) * (2 : ℝ) ^ (2 * q) := by
    have hq_eq : numerical32 value = numerical64 mantissa * (2 : ℚ) ^ (2 * q) := by
      rw [hval_eq, hmant_val_q, hmant0_val]
      cases ho : oddExp
      · have heven : e64 % 2 = 1 := by
          have hne : ¬ e64 % 2 = 0 := fun h => absurd (hodd_iff.mpr h) (by simp [ho])
          omega
        have hexp : (e64 : Int) - 1023 = 2 * q := by dsimp [q]; omega
        simp only [Bool.false_eq_true, ↓reduceIte, hexp]
      · have hodd : e64 % 2 = 0 := hodd_iff.mp ho
        have hexp : (e64 : Int) - 1023 = 2 * q + 1 := by dsimp [q]; omega
        simp only [↓reduceIte, hexp, mul_assoc,
          two_zpow_q_mul_eq (by omega : (-23 : Int) + (2 * q + 1) = -22 + 2 * q),
          ← two_zpow_q_mul_eq (rfl : (-22 : Int) + 2 * q = -22 + 2 * q)]
    have hr := congrArg (fun x : ℚ => (x : ℝ)) hq_eq
    simpa only [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat] using hr
  have hm_eq_if : (numerical64 mantissa : ℝ) =
      if oddExp then (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int)
      else (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int) := by
    rw [hmant_val_q]
    cases oddExp <;> simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_zpow, Rat.cast_ofNat]
  have hmLo : 1 ≤ (numerical64 mantissa : ℝ) := by
    rw [hm_eq_if]
    have h1 : (2 : ℝ) ^ (23 : Nat) ≤ (q₀ : ℝ) := by exact_mod_cast hq_lo
    cases oddExp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← zpow_zero (2 : ℝ), ← two_npow_mul_zpow (n := 23) (b := -23) (c := 0) rfl]
      exact mul_le_mul_of_nonneg_right h1 (two_zpow_nonneg _)
    · simp only [↓reduceIte]
      have hle : (1 : ℝ) ≤ (2 : ℝ) ^ (23 : Nat) * (2 : ℝ) ^ (-22 : Int) := by
        rw [two_npow_mul_zpow (n := 23) (b := -22) (c := 1) rfl, zpow_one]; exact one_le_two
      exact le_trans hle (mul_le_mul_of_nonneg_right h1 (two_zpow_nonneg _))
  have hmHi : (numerical64 mantissa : ℝ) ≤ 4 - (2 : ℝ) ^ (-22 : Int) := by
    rw [hm_eq_if]
    have h2 : (q₀ : ℝ) ≤ (2 : ℝ) ^ (24 : Nat) - 1 := by
      have hcast : (q₀ : ℝ) ≤ ((2 ^ 24 - 1 : Nat) : ℝ) := by
        exact_mod_cast (by omega : q₀ ≤ 2 ^ 24 - 1)
      rwa [Nat.cast_sub (by decide : 1 ≤ 2 ^ 24), Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one] at hcast
    cases oddExp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hm1 := mul_le_mul_of_nonneg_right h2 (two_zpow_nonneg (-23))
      rw [sub_mul, one_mul, two_npow_mul_zpow (n := 24) (b := -23) (c := 1) rfl, zpow_one] at hm1
      have hle : (2 : ℝ) - (2 : ℝ) ^ (-23 : Int) ≤ 4 - (2 : ℝ) ^ (-22 : Int) := by
        have h1 : (2 : ℝ) ^ (-22 : Int) ≤ 2 := le_trans (two_zpow_le_one (by decide)) one_le_two
        exact le_trans (sub_le_self 2 (two_zpow_nonneg _))
          (by rw [show (4 : ℝ) = 2 + 2 by norm_num, add_sub_assoc]
              exact le_add_of_nonneg_right (sub_nonneg.mpr h1))
      exact le_trans hm1 hle
    · simp only [↓reduceIte]
      have hm1 := mul_le_mul_of_nonneg_right h2 (two_zpow_nonneg (-22))
      rwa [sub_mul, one_mul, two_npow_mul_zpow (n := 24) (b := -22) (c := 2) rfl,
        two_zpow_two_eq_four] at hm1
  exact ⟨q₀, hq_lo, hq_hi, hmant.1, hq_bounds.1, hq_bounds.2, hscale_eq,
    hval_decomp_r, hm_eq_if, hmLo, hmHi⟩

theorem sqrt_exact_rounded (value : Binary32) (finite : value.Finite)
    (nonneg : 0 ≤ numerical32 value) :
    (Portable.sqrt value).Finite ∧
      ((numerical32 (Portable.sqrt value) : ℚ) : ℝ) =
        roundNearestEven Format.binary32 (Real.sqrt (numerical32 value : ℝ)) := by
  by_cases hzero : numerical32 value = 0
  · have hmag0 : value.magnitude = 0 := by
      by_contra hnz
      have hsign := negative_iff_neg_of_nonzero value finite hnz
      cases hn : value.negative
      · exact ne_of_gt (hsign.2 hn) hzero
      · exact ne_of_lt (hsign.1 hn) hzero
    have hnan : value.isNaN = false := Binary32.finite_not_nan value finite
    have hless : value.less .zero = false := by
      rw [numerical32_less value .zero finite (by decide), zero32_val, hzero]
      decide
    have hmeq : value.magnitudeEq 0 = true := by
      rw [Binary32.magnitudeEq_exact, hmag0]; rfl
    have hsq : Portable.sqrt value = .zero := by
      unfold Portable.sqrt
      simp only [hnan, hless, hmeq, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [hsq, hzero]
    refine ⟨by decide, ?_⟩
    rw [zero32_val, Rat.cast_zero, Real.sqrt_zero, roundNearestEven_zero]
  · have hpos_q : 0 < numerical32 value := lt_of_le_of_ne nonneg (Ne.symm hzero)
    have hnan : value.isNaN = false := Binary32.finite_not_nan value finite
    have hless : value.less .zero = false := by
      rw [numerical32_less value .zero finite (by decide), zero32_val, decide_eq_false_iff_not,
        not_lt]
      exact nonneg
    have hpnz := PortableLnError.positive_sign_and_nonzero value finite hpos_q
    have hmeq0 : value.magnitudeEq 0 = false := by
      rw [Binary32.magnitudeEq_exact]
      simp only [beq_eq_false_iff_ne, UInt32.toNat_ofNat]
      omega
    have hmeqInf : value.magnitudeEq 0x7f800000 = false := by
      rw [Binary32.magnitudeEq_exact]
      change value.magnitude < 0x7f800000 at finite
      simp only [beq_eq_false_iff_ne, UInt32.toNat_ofNat]
      omega
    set bits := (Conversion.widen value).bits
    set expBiased : UInt64 := (bits >>> 52) &&& 0x7ff
    set oddExp : Bool := (expBiased &&& 1) == 0
    set mantissaExp : UInt64 := if oddExp then 1024 else 1023
    set mantissa : Binary64 :=
      ⟨(bits &&& (0xfffffffffffff : UInt64)) ||| (mantissaExp <<< 52)⟩
    set scale : Binary64 := ⟨((expBiased + 1023) >>> 1) <<< 52⟩
    set q : Int := (((expBiased.toNat + 1023) / 2 : Nat) : Int) - 1023
    obtain ⟨q₀, hq_lo, hq_hi, hmantFin, hq_lo_b, hq_hi_b, hscale_eq, hval_decomp_r,
      hm_eq_if, hmLo, hmHi⟩ := sqrt_pos_unpack value finite hpos_q
    set m : ℝ := (numerical64 mantissa : ℝ)
    change m = if oddExp then (q₀ : ℝ) * (2 : ℝ) ^ (-22 : Int)
      else (q₀ : ℝ) * (2 : ℝ) ^ (-23 : Int) at hm_eq_if
    let y0 : Binary64 := ⟨0x3ff8000000000000⟩
    let y1 := Portable.sqrtStep mantissa y0
    let y2 := Portable.sqrtStep mantissa y1
    let y3 := Portable.sqrtStep mantissa y2
    let y4 := Portable.sqrtStep mantissa y3
    let y5 := Portable.sqrtStep mantissa y4
    have hsqrt_eq : Portable.sqrt value = Conversion.narrow (y5.mul scale) := by
      unfold Portable.sqrt
      simp only [hnan, hless, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hmeq0, hmeqInf]
      rfl
    have hheron := sqrtHeron5_error mantissa m hmantFin rfl hmLo hmHi
    have hy5Fin : y5.Finite := hheron.1
    have hy5Err : |(numerical64 y5 : ℝ) - Real.sqrt m| < (2 : ℝ) ^ (-51 : Int) := hheron.2
    have hsLo : 1 ≤ Real.sqrt m := Real.sqrt_one ▸ Real.sqrt_le_sqrt hmLo
    have hsHi : Real.sqrt m ≤ 2 - (2 : ℝ) ^ (-25 : Int) := sqrt_upper_gap hmHi
    have hy5Lo : (1 / 2 : ℝ) ≤ (numerical64 y5 : ℝ) :=
      le_of_lt (lt_of_le_of_lt (two_zpow_sub_ge_half (by decide : (-51 : Int) ≤ -1))
        (lt_of_le_of_lt (sub_le_sub_right hsLo _) (sub_lt_of_abs_sub_lt hy5Err)))
    have hy5Hi : (numerical64 y5 : ℝ) < 2 := by
      have hub := lt_of_lt_of_le (lt_add_of_abs_sub_lt hy5Err) (add_le_add_left hsHi _)
      have hlt : (2 - (2 : ℝ) ^ (-25 : Int)) + (2 : ℝ) ^ (-51 : Int) < 2 := by
        rw [sub_add_eq_add_sub, sub_lt_iff_lt_add]
        exact add_lt_add_right (two_zpow_lt (by decide : (-51 : Int) < -25)) 2
      exact lt_trans hub hlt
    have hscaled := scale_normal64_band_exact y5 q hy5Fin hy5Lo
      (lt_trans hy5Hi two_lt_four_r) hq_lo_b hq_hi_b
    rw [← hscale_eq] at hscaled
    have hwideFin : (y5.mul scale).Finite := hscaled.1
    have hwideVal_r : (numerical64 (y5.mul scale) : ℝ) = (numerical64 y5 : ℝ) * (2 : ℝ) ^ q := by
      have hr := congrArg (fun x : ℚ => (x : ℝ)) hscaled.2
      simpa only [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat] using hr
    have hwideAbs_lt : |(numerical64 (y5.mul scale) : ℝ)| <
        (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
      rw [hwideVal_r, abs_of_pos (mul_pos (lt_of_lt_of_le half_pos_r hy5Lo) (two_zpow_pos _))]
      have h1 : (numerical64 y5 : ℝ) * (2 : ℝ) ^ q < (2 : ℝ) ^ (64 : Int) := by
        have ha := mul_lt_mul_of_pos_right hy5Hi (two_zpow_pos q)
        have hb := mul_le_mul_of_nonneg_left (two_zpow_le hq_hi_b) zero_le_two
        rw [two_mul_zpow (show (1 : Int) + 63 = 64 by rfl)] at hb
        exact lt_of_lt_of_le ha hb
      have h2 : (2 : ℝ) ^ (64 : Int) < (2 : ℝ) ^ (127 : Int) := two_zpow_lt (by decide)
      have h3 : (2 : ℝ) ^ (127 : Int) ≤ (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
        have hge1 : (1 : ℝ) ≤ 2 - (2 : ℝ) ^ (-24 : Int) := by
          rw [show (2 : ℝ) - (2 : ℝ) ^ (-24 : Int) = 1 + (1 - (2 : ℝ) ^ (-24 : Int)) by ring]
          exact le_add_of_nonneg_right (sub_nonneg.mpr (two_zpow_le_one (by decide)))
        have hm := mul_le_mul_of_nonneg_right hge1 (two_zpow_nonneg (127 : Int))
        rwa [one_mul] at hm
      exact lt_of_lt_of_le (lt_trans h1 h2) h3
    have hnFin : (Conversion.narrow (y5.mul scale)).Finite :=
      narrow_finite_of_abs_lt (y5.mul scale) hwideFin hwideAbs_lt
    have hround := narrow_roundNearestEven (y5.mul scale) hwideFin hnFin
    have hsqrt_decomp : Real.sqrt (numerical32 value : ℝ) = Real.sqrt m * (2 : ℝ) ^ q := by
      rw [hval_decomp_r, Real.sqrt_mul (le_trans zero_le_one hmLo)]
      congr 1
      have h2q : (2 : ℝ) ^ (2 * q) = ((2 : ℝ) ^ q) ^ 2 := by
        rw [sq, two_zpow_mul_eq (two_mul q).symm]
      rw [h2q, Real.sqrt_sq (two_zpow_nonneg q)]
    rw [hsqrt_eq]
    refine ⟨hnFin, ?_⟩
    rw [hround, hwideVal_r, hsqrt_decomp]
    by_cases hm1 : oddExp = false ∧ q₀ = 2 ^ 23
    · have hm_eq1 : m = 1 := by
        rw [hm_eq_if, hm1.1, hm1.2]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
        rw [two_npow_mul_zpow (n := 23) (b := -23) (c := 0) rfl, zpow_zero]
      rw [hm_eq1, Real.sqrt_one] at hy5Err
      rw [hm_eq1, Real.sqrt_one, one_mul]
      exact sqrt_exact_rounded_case_one (numerical64 y5 : ℝ) q hq_lo_b hy5Err
    · have hgt1 : oddExp = false → 2 ^ 23 < q₀ := fun ho => by
        have hne : q₀ ≠ 2 ^ 23 := fun hq => hm1 ⟨ho, hq⟩
        omega
      have hm_gt1 : 1 + (2 : ℝ) ^ (-23 : Int) ≤ m := by
        rw [hm_eq_if]
        cases ho : oddExp
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 : (2 : ℝ) ^ (23 : Nat) + 1 ≤ (q₀ : ℝ) := by exact_mod_cast hgt1 ho
          have hmul := mul_le_mul_of_nonneg_right h1 (two_zpow_nonneg (-23))
          rwa [add_mul, one_mul, two_npow_mul_zpow (n := 23) (b := -23) (c := 0) rfl,
            zpow_zero] at hmul
        · simp only [↓reduceIte]
          have h1 : (2 : ℝ) ^ (23 : Nat) ≤ (q₀ : ℝ) := by exact_mod_cast hq_lo
          have hmul := mul_le_mul_of_nonneg_right h1 (two_zpow_nonneg (-22))
          rw [two_npow_mul_zpow (n := 23) (b := -22) (c := 1) rfl, zpow_one] at hmul
          exact le_trans (by
            have h := add_le_add_right (two_zpow_le_one (by decide : (-23 : Int) ≤ 0)) 1
            rwa [one_add_one_eq_two] at h) hmul
      have hs_gt1 : 1 + (2 : ℝ) ^ (-25 : Int) ≤ Real.sqrt m := by
        have hsq : (1 + (2 : ℝ) ^ (-25 : Int)) ^ 2 ≤ 1 + (2 : ℝ) ^ (-23 : Int) := by
          rw [add_sq, one_pow, mul_one, two_mul_zpow (show (1 : Int) + -25 = -24 by rfl),
            sq, two_zpow_mul_eq (show (-25 : Int) + -25 = -50 by rfl), add_assoc,
            ← two_zpow_add_self (show (-24 : Int) + 1 = -23 by rfl)]
          exact add_le_add_right (add_le_add_right (two_zpow_le (by decide)) _) 1
        have h := Real.sqrt_le_sqrt (le_trans hsq hm_gt1)
        rwa [Real.sqrt_sq (add_nonneg zero_le_one (two_zpow_nonneg _))] at h
      have hy5_ge1 : 1 ≤ (numerical64 y5 : ℝ) := by
        have hlb := lt_of_le_of_lt (sub_le_sub_right hs_gt1 _) (sub_lt_of_abs_sub_lt hy5Err)
        have h1 : (1 : ℝ) ≤ (1 + (2 : ℝ) ^ (-25 : Int)) - (2 : ℝ) ^ (-51 : Int) := by
          rw [add_sub_assoc]
          exact le_add_of_nonneg_right (sub_nonneg.mpr (two_zpow_le (by decide)))
        exact le_of_lt (lt_of_le_of_lt h1 hlb)
      have hs_lt2 : Real.sqrt m < 2 :=
        lt_of_le_of_lt hsHi (sub_lt_self 2 (two_zpow_pos _))
      have hce_a := cexp32_scaled_unit (numerical64 y5 : ℝ) q hy5_ge1 hy5Hi hq_lo_b
      have hce_b := cexp32_scaled_unit (Real.sqrt m) q hsLo hs_lt2 hq_lo_b
      unfold roundNearestEven
      rw [hce_a, hce_b]
      congr 2
      have hpow_cancel : (2 : ℝ) ^ q * (2 : ℝ) ^ (-(q - 23)) = (2 : ℝ) ^ (23 : Nat) := by
        rw [two_zpow_mul_eq (show q + -(q - 23) = (23 : Int) by omega), zpow_ofNat]
      rw [mul_assoc, mul_assoc, hpow_cancel]
      set A : ℝ := (numerical64 y5 : ℝ) * (2 : ℝ) ^ (23 : Nat)
      set B : ℝ := Real.sqrt m * (2 : ℝ) ^ (23 : Nat)
      set n : Int := ⌊B + 1 / 2⌋
      have hn_lo : (n : ℝ) ≤ B + 1 / 2 := Int.floor_le (B + 1 / 2)
      have hn_hi : B + 1 / 2 < (n : ℝ) + 1 := Int.lt_floor_add_one (B + 1 / 2)
      have hgap_lo := sqrt_mantissa_midpoint_gap q₀ oddExp (n - 1) hq_lo hq_hi hgt1
      have hgap_hi := sqrt_mantissa_midpoint_gap q₀ oddExp n hq_lo hq_hi hgt1
      dsimp only at hgap_lo hgap_hi
      rw [← hm_eq_if] at hgap_lo hgap_hi
      have hB_minus_lo : (2 : ℝ) ^ (-28 : Int) ≤ B - ((n : ℝ) - 1 / 2) := by
        have hsub : ((n - 1 : Int) : ℝ) + 1 / 2 = (n : ℝ) - 1 / 2 := by
          rw [Int.cast_sub, Int.cast_one]; ring
        rw [hsub] at hgap_lo
        rwa [abs_of_nonneg (sub_nonneg.mpr (sub_le_iff_le_add.mpr hn_lo))] at hgap_lo
      have hB_minus_hi : (2 : ℝ) ^ (-28 : Int) ≤ ((n : ℝ) + 1 / 2) - B := by
        have hnn : 0 ≤ (n : ℝ) + 1 / 2 - B := by
          have h1 : B < (n : ℝ) + 1 / 2 := by
            have := lt_sub_iff_add_lt.mpr hn_hi
            rwa [show (n : ℝ) + 1 - 1 / 2 = (n : ℝ) + 1 / 2 by ring] at this
          exact sub_nonneg.mpr h1.le
        rwa [abs_sub_comm, abs_of_nonneg hnn] at hgap_hi
      have hAB : |A - B| < (2 : ℝ) ^ (-28 : Int) := by
        dsimp [A, B]
        rw [← sub_mul, abs_mul, abs_of_pos (pow_pos (zero_lt_two : (0 : ℝ) < 2) 23)]
        have hmul := mul_lt_mul_of_pos_right hy5Err (pow_pos (zero_lt_two : (0 : ℝ) < 2) 23)
        rwa [two_zpow_mul_npow (a := -51) (n := 23) (c := -28) rfl] at hmul
      have hAB1 := sub_lt_of_abs_sub_lt hAB
      have hAB2 := lt_add_of_abs_sub_lt hAB
      have hA_lo : (n : ℝ) - 1 / 2 < A :=
        lt_of_le_of_lt (le_sub_comm.mp hB_minus_lo) hAB1
      have hA_hi : A < (n : ℝ) + 1 / 2 :=
        lt_of_lt_of_le hAB2 (by rwa [add_comm, ← le_sub_iff_add_le])
      have hB_lo : (n : ℝ) - 1 / 2 < B :=
        sub_pos.mp (lt_of_lt_of_le (two_zpow_pos (-28)) hB_minus_lo)
      have hB_hi : B < (n : ℝ) + 1 / 2 :=
        sub_pos.mp (lt_of_lt_of_le (two_zpow_pos (-28)) hB_minus_hi)
      rw [nearestEvenInt_eq_of_open_interval A n hA_lo hA_hi,
        nearestEvenInt_eq_of_open_interval B n hB_lo hB_hi]

theorem sqrt_finite (value : Binary32) (finite : value.Finite)
    (nonneg : 0 ≤ numerical32 value) :
    (Portable.sqrt value).Finite :=
  (sqrt_exact_rounded value finite nonneg).1

theorem sqrt_nonneg (value : Binary32) (finite : value.Finite)
    (nonneg : 0 ≤ numerical32 value) :
    0 ≤ numerical32 (Portable.sqrt value) := by
  have h := (sqrt_exact_rounded value finite nonneg).2
  have hnn : (0 : ℝ) ≤ (numerical32 (Portable.sqrt value) : ℝ) := by
    rw [h]
    exact roundNearestEven_nonneg Format.binary32 (Real.sqrt_nonneg _)
  exact (Rat.cast_nonneg (K := ℝ)).mp hnn

theorem sqrt_mono (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hx0 : 0 ≤ numerical32 x) (hxy : numerical32 x ≤ numerical32 y) :
    numerical32 (Portable.sqrt x) ≤ numerical32 (Portable.sqrt y) := by
  have hy0 : 0 ≤ numerical32 y := le_trans hx0 hxy
  have h1 := (sqrt_exact_rounded x hx hx0).2
  have h2 := (sqrt_exact_rounded y hy hy0).2
  have hxy_r : (numerical32 x : ℝ) ≤ (numerical32 y : ℝ) := Rat.cast_le.mpr hxy
  have hle_r : (numerical32 (Portable.sqrt x) : ℝ) ≤ (numerical32 (Portable.sqrt y) : ℝ) := by
    rw [h1, h2]
    exact roundNearestEven_mono Format.binary32 (Real.sqrt_le_sqrt hxy_r)
  exact (Rat.cast_le (K := ℝ)).mp hle_r

theorem sqrt_error (value : Binary32) (finite : value.Finite)
    (nonneg : 0 ≤ numerical32 value) :
    (Portable.sqrt value).Finite ∧
      0 ≤ numerical32 (Portable.sqrt value) ∧
      |(numerical32 (Portable.sqrt value) : ℝ) - Real.sqrt (numerical32 value : ℝ)| ≤
        ulp Format.binary32 (Real.sqrt (numerical32 value : ℝ)) / 2 := by
  have h := sqrt_exact_rounded value finite nonneg
  refine ⟨h.1, sqrt_nonneg value finite nonneg, ?_⟩
  rw [h.2]
  exact roundNearestEven_half_ulp Format.binary32 (Real.sqrt (numerical32 value : ℝ))

private theorem unit_ratio_bounds (num den : Binary64) (a b : ℝ)
    (hnumFin : num.Finite) (hdenFin : den.Finite)
    (ha : (numerical64 num : ℝ) = a) (hb : (numerical64 den : ℝ) = b)
    (hlo : 0 ≤ a) (hle : a ≤ b) (hbLo : (1 / 2 : ℝ) ≤ b) (hbHi : b ≤ 4)
    (haNorm : a = 0 ∨ (2 : ℝ) ^ (-200 : Int) ≤ a) :
    (num.div den).Finite ∧
      0 ≤ (numerical64 (num.div den) : ℝ) ∧
      (numerical64 (num.div den) : ℝ) ≤ 1 ∧
      |(numerical64 (num.div den) : ℝ) - a / b| ≤ (2 : ℝ) ^ (-53 : Int) * (a / b) := by
  have hbPos : 0 < b := lt_of_lt_of_le half_pos_r hbLo
  have hbNe_q : numerical64 den ≠ 0 := fun h0 =>
    ne_of_gt hbPos (by rw [← hb, h0, Rat.cast_zero])
  have hqBound_r : |a / b| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hlo hbPos.le), div_le_one hbPos]
    exact hle
  have hqBound_q : |numerical64 num / numerical64 den| ≤ 65536 :=
    rat_abs_le_65536 (by rw [Rat.cast_div, ha, hb]) (le_trans hqBound_r (by norm_num))
  have hqFin : (num.div den).Finite :=
    (binary64_div_finite_error num den hnumFin hdenFin hbNe_q hqBound_q).1
  have hqRound := binary64_div_roundNearestEven num den hnumFin hdenFin hbNe_q hqFin
  rw [ha, hb] at hqRound
  have hqNonneg : 0 ≤ (numerical64 (num.div den) : ℝ) :=
    hqRound ▸ roundNearestEven_nonneg Format.binary64 (div_nonneg hlo hbPos.le)
  have hqLe1 : (numerical64 (num.div den) : ℝ) ≤ 1 := by
    rw [hqRound, ← roundNearestEven64_one]
    exact roundNearestEven_mono Format.binary64 ((div_le_one hbPos).mpr hle)
  refine ⟨hqFin, hqNonneg, hqLe1, ?_⟩
  rw [hqRound]
  rcases haNorm with ha0 | haGe
  · simp only [ha0, zero_div, roundNearestEven_zero, sub_self, abs_zero, mul_zero, le_refl]
  · have hge_min : (2 : ℝ) ^ (-1022 : Int) ≤ |a / b| := by
      rw [abs_of_nonneg (div_nonneg hlo hbPos.le)]
      have h1 : (2 : ℝ) ^ (-200 : Int) / 4 ≤ a / b :=
        le_trans (div_le_div_of_nonneg_right haGe (by norm_num))
          (div_le_div_of_nonneg_left hlo hbPos hbHi)
      have hpow : (2 : ℝ) ^ (-200 : Int) / 4 = (2 : ℝ) ^ (-202 : Int) := by
        rw [← two_zpow_two_eq_four, ← zpow_sub₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
        rfl
      have h2 : (2 : ℝ) ^ (-1022 : Int) ≤ (2 : ℝ) ^ (-200 : Int) / 4 := by
        rw [hpow]
        exact two_zpow_le (by decide : (-1022 : Int) ≤ -202)
      exact le_trans h2 h1
    have hrel := roundAt64_rel (a / b) hge_min
    rwa [abs_of_nonneg (div_nonneg hlo hbPos.le)] at hrel

private theorem narrow_unit_bounds (y : Binary64) (hyFin : y.Finite)
    (hlo : 0 ≤ (numerical64 y : ℝ)) (hhi : (numerical64 y : ℝ) ≤ 1) :
    (Conversion.narrow y).Finite ∧
      0 ≤ numerical32 (Conversion.narrow y) ∧
      numerical32 (Conversion.narrow y) ≤ 1 := by
  have habs_lt : |(numerical64 y : ℝ)| < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
    rw [abs_of_nonneg hlo]
    have hge1 : (1 : ℝ) ≤ 2 - (2 : ℝ) ^ (-24 : Int) := by
      rw [show (2 : ℝ) - (2 : ℝ) ^ (-24 : Int) = 1 + (1 - (2 : ℝ) ^ (-24 : Int)) by ring]
      exact le_add_of_nonneg_right (sub_nonneg.mpr (two_zpow_le_one (by decide)))
    have h1lt : (1 : ℝ) < (2 : ℝ) ^ (127 : Int) := zpow_zero (2 : ℝ) ▸ two_zpow_lt (by decide)
    have hm := mul_le_mul_of_nonneg_right hge1 (two_zpow_nonneg (127 : Int))
    rw [one_mul] at hm
    exact lt_of_le_of_lt hhi (lt_of_lt_of_le h1lt hm)
  have hnFin := narrow_finite_of_abs_lt y hyFin habs_lt
  have hround := narrow_roundNearestEven y hyFin hnFin
  have h0 : (0 : ℝ) ≤ (numerical32 (Conversion.narrow y) : ℝ) :=
    hround ▸ roundNearestEven_nonneg Format.binary32 hlo
  have h1 : (numerical32 (Conversion.narrow y) : ℝ) ≤ 1 := by
    rw [hround, ← roundNearestEven32_one]
    exact roundNearestEven_mono Format.binary32 hhi
  exact ⟨hnFin, (Rat.cast_nonneg (K := ℝ)).mp h0,
    (Rat.cast_le (K := ℝ)).mp (by rwa [Rat.cast_one])⟩

private theorem ulp32_one : ulp Format.binary32 (1 : ℝ) = (2 : ℝ) ^ (-23 : Int) := by
  have h := ulp_zpow Format.binary32 0
  rwa [zpow_zero] at h

private theorem ulp32_zero : ulp Format.binary32 (0 : ℝ) = (2 : ℝ) ^ (-149 : Int) := by
  unfold ulp
  rw [cexp_zero]
  rfl

private theorem log2_gt_6931 : (6931 / 10000 : ℝ) < Real.log 2 :=
  lt_trans (by norm_num) log2_bounds.1

private theorem log2_lt_6932 : Real.log 2 < (6932 / 10000 : ℝ) :=
  lt_trans log2_bounds.2 (by norm_num)

private theorem exp_lt_two_zpow_of_le {x : ℝ} {k : Int} (hk : (k : ℝ) < 0)
    (hx : x ≤ (k : ℝ) * (6932 / 10000)) : Real.exp x < (2 : ℝ) ^ k := by
  rw [← exp_zpow_log2 k]
  exact Real.exp_lt_exp.mpr (lt_of_le_of_lt hx (mul_lt_mul_of_neg_left log2_lt_6932 hk))

private theorem two_zpow_lt_exp_of_le {x : ℝ} {k : Int} (hk : (k : ℝ) < 0)
    (hx : (k : ℝ) * (6931 / 10000) ≤ x) : (2 : ℝ) ^ k < Real.exp x := by
  rw [← exp_zpow_log2 k]
  exact Real.exp_lt_exp.mpr (lt_of_lt_of_le (mul_lt_mul_of_neg_left log2_gt_6931 hk) hx)

private theorem sat_one_error (T : ℝ) (m : Int) (hTPos : 0 < T) (hTLt1 : T < 1)
    (hdiff : 1 - T < (2 : ℝ) ^ (-25 : Int)) :
    Binary32.one.Finite ∧
      0 ≤ numerical32 Binary32.one ∧
      numerical32 Binary32.one ≤ 1 ∧
      |(numerical32 Binary32.one : ℝ) - T| ≤
        (1 / 2 + (2 : ℝ) ^ m) * ulp Format.binary32 T ∧
      ulp Format.binary32 T ≤ ulp Format.binary32 (numerical32 Binary32.one : ℝ) ∧
      |(numerical32 Binary32.one : ℝ) - T| ≤
        (1 / 2 + (2 : ℝ) ^ m) * ulp Format.binary32 (numerical32 Binary32.one : ℝ) := by
  have hT_half : (2 : ℝ) ^ (-1 : Int) ≤ T := by
    rw [two_zpow_neg_one]
    exact le_trans (two_zpow_sub_ge_half (by decide : (-25 : Int) ≤ -1))
      (sub_le_comm.mp hdiff.le)
  have hbin : binade T = -1 := by
    apply binade_eq_of_bounds _ (-1)
    · rwa [abs_of_pos hTPos]
    · rw [abs_of_pos hTPos, show (-1 : Int) + 1 = 0 by omega, zpow_zero]; exact hTLt1
  have hulp_T : ulp Format.binary32 T = (2 : ℝ) ^ (-24 : Int) := by
    rw [ulp, cexp32_of_pos hTPos, hbin]
    rfl
  have hulp_le : ulp Format.binary32 T ≤ ulp Format.binary32 (1 : ℝ) := by
    rw [hulp_T, ulp32_one]
    exact two_zpow_le (by decide)
  have herr_T : |1 - T| ≤ (1 / 2 + (2 : ℝ) ^ m) * ulp Format.binary32 T := by
    rw [abs_of_pos (sub_pos.mpr hTLt1), hulp_T,
      ← half_mul_zpow (show (-1 : Int) + -24 = -25 by rfl)] at *
    have hcoeff : (1 / 2 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ m := le_add_of_nonneg_right (two_zpow_nonneg m)
    exact le_trans hdiff.le (mul_le_mul_of_nonneg_right hcoeff (two_zpow_nonneg (-24)))
  have h1m_nn : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ m := add_nonneg half_nonneg_r (two_zpow_nonneg m)
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
  · rw [one32_val]; exact zero_le_one
  · rw [one32_val]
  · rw [one32_val, Rat.cast_one]; exact herr_T
  · rw [one32_val, Rat.cast_one]; exact hulp_le
  · rw [one32_val, Rat.cast_one]
    exact le_trans herr_T (mul_le_mul_of_nonneg_left hulp_le h1m_nn)

private theorem narrow_unit_rel_to_ulp (qWord : Binary64) (T : ℝ) (k m : Int)
    (hqFin : qWord.Finite) (hqLo : 0 ≤ (numerical64 qWord : ℝ))
    (hqHi : (numerical64 qWord : ℝ) ≤ 1)
    (hTPos : 0 < T) (hrel : |(numerical64 qWord : ℝ) - T| ≤ (2 : ℝ) ^ k * T)
    (hkm : k + 24 ≤ m) (hm : m ≤ -3) :
    (Conversion.narrow qWord).Finite ∧
      0 ≤ numerical32 (Conversion.narrow qWord) ∧
      numerical32 (Conversion.narrow qWord) ≤ 1 ∧
      |(numerical32 (Conversion.narrow qWord) : ℝ) - T| ≤
        (1 / 2 + (2 : ℝ) ^ m) * ulp Format.binary32 T ∧
      ulp Format.binary32 T ≤ ulp Format.binary32 (numerical32 (Conversion.narrow qWord) : ℝ) ∧
      |(numerical32 (Conversion.narrow qWord) : ℝ) - T| ≤
        (1 / 2 + (2 : ℝ) ^ m) *
          ulp Format.binary32 (numerical32 (Conversion.narrow qWord) : ℝ) := by
  have hnarrow := narrow_unit_bounds qWord hqFin hqLo hqHi
  have hround := narrow_roundNearestEven qWord hqFin hnarrow.1
  have habs := abs_le_two_pow_24_mul_ulp32 T
  rw [abs_of_pos hTPos] at habs
  have hmul := mul_le_mul_of_nonneg_left habs (two_zpow_nonneg k)
  rw [← mul_assoc, two_zpow_mul_npow rfl] at hmul
  have hulp_pert : |(numerical64 qWord : ℝ) - T| ≤ (2 : ℝ) ^ m * ulp Format.binary32 T :=
    le_trans hrel (le_trans hmul (mul_le_mul_of_nonneg_right (two_zpow_le hkm) (ulp_pos _ _).le))
  have hm_lt : (2 : ℝ) ^ m < 1 / 4 := by
    have h4 : (2 : ℝ) ^ (-2 : Int) = 1 / 4 := by norm_num
    exact h4 ▸ two_zpow_lt (by omega)
  have hpert := roundNearestEven_perturbed_ulp Format.binary32 (numerical64 qWord : ℝ) T
    ((2 : ℝ) ^ m) (two_zpow_nonneg m) hm_lt hulp_pert
  exact ⟨hnarrow.1, hnarrow.2.1, hnarrow.2.2, hround ▸ hpert.1, hround ▸ hpert.2.1,
    hround ▸ hpert.2.2⟩

private theorem add_const64_rel_err (cWord eWord : Binary64) (c : ℝ)
    (hcFin : cWord.Finite) (heFin : eWord.Finite)
    (hcVal : (numerical64 cWord : ℝ) = c)
    (hcRound : roundNearestEven Format.binary64 c = c)
    (hcLo : 1 ≤ c) (hePos : 0 < (numerical64 eWord : ℝ))
    (hceHi : c + (numerical64 eWord : ℝ) ≤ 7 / 2) :
    (cWord.add eWord).Finite ∧
      c ≤ (numerical64 (cWord.add eWord) : ℝ) ∧
      (numerical64 (cWord.add eWord) : ℝ) ≤ 4 ∧
      |(numerical64 (cWord.add eWord) : ℝ) - (c + (numerical64 eWord : ℝ))| ≤
        (2 : ℝ) ^ (-53 : Int) * (c + (numerical64 eWord : ℝ)) := by
  set e : ℝ := (numerical64 eWord : ℝ)
  have hcePos : 0 < c + e := add_pos (lt_of_lt_of_le zero_lt_one hcLo) hePos
  have haddBound_r : |c + e| ≤ 4 := by
    rw [abs_of_pos hcePos]; exact le_trans hceHi (by norm_num)
  have haddBound_q : |numerical64 cWord + numerical64 eWord| ≤ 65536 :=
    rat_abs_le_65536 (by rw [Rat.cast_add, hcVal]) (le_trans haddBound_r (by norm_num))
  have hdenFin : (cWord.add eWord).Finite :=
    (binary64_add_finite_error cWord eWord hcFin heFin haddBound_q).1
  have hdenRound := binary64_add_roundNearestEven cWord eWord hcFin heFin hdenFin
  rw [hcVal] at hdenRound
  have hdenErr : |(numerical64 (cWord.add eWord) : ℝ) - (c + e)| ≤
      (2 : ℝ) ^ (-53 : Int) * (c + e) := by
    rw [hdenRound]
    have hge_min : (2 : ℝ) ^ (-1022 : Int) ≤ |c + e| := by
      rw [abs_of_pos hcePos]
      exact le_trans (two_zpow_le_one (by decide)) (le_trans hcLo (le_add_of_nonneg_right hePos.le))
    have hrel := roundAt64_rel (c + e) hge_min
    rwa [abs_of_pos hcePos] at hrel
  have hdenLo : c ≤ (numerical64 (cWord.add eWord) : ℝ) := by
    rw [hdenRound]
    have h := roundNearestEven_mono Format.binary64 (le_add_of_nonneg_right hePos.le : c ≤ c + e)
    rwa [hcRound] at h
  have hdenHi : (numerical64 (cWord.add eWord) : ℝ) ≤ 4 := by
    have h1 := le_mul_of_rel_err hdenErr
    have h2 : (1 : ℝ) + (2 : ℝ) ^ (-53 : Int) ≤ 8 / 7 :=
      le_trans (add_le_add_right (le_trans (two_zpow_le (by decide : (-53 : Int) ≤ -3))
        (by norm_num : (2 : ℝ) ^ (-3 : Int) ≤ 1 / 8)) 1) (by norm_num)
    exact le_trans h1 (le_trans (mul_le_mul h2 hceHi hcePos.le (by norm_num)) (by norm_num))
  exact ⟨hdenFin, hdenLo, hdenHi, hdenErr⟩

private theorem div_denom_rel_err {a D d : ℝ} (ha : 0 < a) (hD : 0 < D) (hd : 0 < d)
    (hdenErr : |d - D| ≤ (2 : ℝ) ^ (-53 : Int) * D) :
    |a / d - a / D| ≤ (2 : ℝ) ^ (-52 : Int) * (a / D) := by
  have hdiff : a / d - a / D = a * (D - d) / (d * D) := by
    rw [div_sub_div a a (ne_of_gt hd) (ne_of_gt hD), mul_sub, mul_comm d a]
  have hd_ge : (1 / 2 : ℝ) * D ≤ d :=
    le_trans
      (mul_le_mul_of_nonneg_right (two_zpow_sub_ge_half (by decide : (-53 : Int) ≤ -1)) hD.le)
      (mul_le_of_rel_err hdenErr)
  rw [hdiff, abs_div, abs_mul, abs_of_pos ha, abs_of_pos (mul_pos hd hD), abs_sub_comm]
  have h1 : a * |d - D| / (d * D) ≤ a * ((2 : ℝ) ^ (-53 : Int) * D) / (d * D) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdenErr ha.le) (mul_pos hd hD).le
  have h2 : a * ((2 : ℝ) ^ (-53 : Int) * D) / (d * D) = (2 : ℝ) ^ (-53 : Int) * (a / d) := by
    rw [mul_left_comm a, ← mul_assoc ((2 : ℝ) ^ (-53 : Int)), mul_div_mul_right _ _ (ne_of_gt hD),
      mul_div_assoc]
  have h3 : a / d ≤ 2 * (a / D) := by
    have hle := div_le_div_of_nonneg_left ha.le (mul_pos half_pos_r hD) hd_ge
    have heq : a / ((1 / 2 : ℝ) * D) = 2 * (a / D) := by
      rw [← mul_div_assoc, div_eq_div_iff (ne_of_gt (mul_pos half_pos_r hD)) (ne_of_gt hD)]
      ring
    exact heq ▸ hle
  have h4 := mul_le_mul_of_nonneg_left h3 (two_zpow_nonneg (-53))
  rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-53 : Int)) 2,
    two_mul_zpow (show (1 : Int) + -53 = -52 by rfl)] at h4
  exact le_trans (h2 ▸ h1) h4

private theorem compose_three_rel_err {q x₂ x₁ T δ₃ δ₂ δ₁ δ : ℝ}
    (hT : 0 < T) (hδ₃ : 0 ≤ δ₃) (hδ₂ : 0 ≤ δ₂)
    (hq : |q - x₂| ≤ δ₃ * x₂) (h₂ : |x₂ - x₁| ≤ δ₂ * x₁) (h₁ : |x₁ - T| ≤ δ₁ * T)
    (hcoeff : δ₃ * ((1 + δ₂) * (1 + δ₁)) + δ₂ * (1 + δ₁) + δ₁ ≤ δ) :
    |q - T| ≤ δ * T := by
  have hx₁_ub : x₁ ≤ (1 + δ₁) * T := le_mul_of_rel_err h₁
  have hx₂_ub : x₂ ≤ (1 + δ₂) * ((1 + δ₁) * T) :=
    le_trans (le_mul_of_rel_err h₂)
      (mul_le_mul_of_nonneg_left hx₁_ub (add_nonneg zero_le_one hδ₂))
  have hq_T : |q - x₂| ≤ (δ₃ * ((1 + δ₂) * (1 + δ₁))) * T := by
    rw [mul_assoc, mul_assoc]
    exact le_trans hq (mul_le_mul_of_nonneg_left hx₂_ub hδ₃)
  have h2_T : |x₂ - x₁| ≤ (δ₂ * (1 + δ₁)) * T := by
    rw [mul_assoc]
    exact le_trans h₂ (mul_le_mul_of_nonneg_left hx₁_ub hδ₂)
  have hsum := abs_sub_le_three hq_T h2_T h₁
  rw [← add_mul, ← add_mul] at hsum
  exact le_trans hsum (mul_le_mul_of_nonneg_right hcoeff hT.le)

private theorem compose_rel_pow2 {q x₂ x₁ T : ℝ} {k : Int} (hk0 : 0 ≤ k) (hk : k ≤ 50)
    (hT : 0 < T)
    (hq : |q - x₂| ≤ (2 : ℝ) ^ (-53 : Int) * x₂)
    (h₂ : |x₂ - x₁| ≤ (2 : ℝ) ^ (-52 : Int) * x₁)
    (h₁ : |x₁ - T| ≤ (2 : ℝ) ^ (-k) * T) :
    |q - T| ≤ (2 : ℝ) ^ (-k + 1) * T := by
  apply compose_three_rel_err hT (two_zpow_nonneg _) (two_zpow_nonneg _) hq h₂ h₁
  have h1a : (1 : ℝ) + (2 : ℝ) ^ (-52 : Int) ≤ 2 := by
    have h := add_le_add_right (two_zpow_le_one (by decide : (-52 : Int) ≤ 0)) 1
    rwa [one_add_one_eq_two] at h
  have h1b : (1 : ℝ) + (2 : ℝ) ^ (-k) ≤ 2 := by
    have h := add_le_add_right (two_zpow_le_one (by omega : -k ≤ 0)) 1
    rwa [one_add_one_eq_two] at h
  have hprod : (1 + (2 : ℝ) ^ (-52 : Int)) * (1 + (2 : ℝ) ^ (-k)) ≤ 4 :=
    le_trans (mul_le_mul h1a h1b (add_nonneg zero_le_one (two_zpow_nonneg _)) zero_le_two)
      (by norm_num)
  have ht1 : (2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-52 : Int)) * (1 + (2 : ℝ) ^ (-k))) ≤
      (2 : ℝ) ^ (-51 : Int) := by
    have hm := mul_le_mul_of_nonneg_left hprod (two_zpow_nonneg (-53))
    have h4 : (2 : ℝ) ^ (-53 : Int) * 4 = (2 : ℝ) ^ (-51 : Int) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : Int) by norm_num,
        two_zpow_mul_eq (show (-53 : Int) + 2 = -51 by rfl)]
    exact h4 ▸ hm
  have ht2 : (2 : ℝ) ^ (-52 : Int) * (1 + (2 : ℝ) ^ (-k)) ≤ (2 : ℝ) ^ (-51 : Int) := by
    have hm := mul_le_mul_of_nonneg_left h1b (two_zpow_nonneg (-52))
    rw [mul_comm _ (2 : ℝ), two_mul_zpow (show (1 : Int) + -52 = -51 by rfl)] at hm
    exact hm
  have h12 : (2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-52 : Int)) * (1 + (2 : ℝ) ^ (-k))) +
      (2 : ℝ) ^ (-52 : Int) * (1 + (2 : ℝ) ^ (-k)) ≤ (2 : ℝ) ^ (-k) := by
    have hsum := add_le_add ht1 ht2
    rw [two_zpow_add_self (show (-51 : Int) + 1 = -50 by rfl)] at hsum
    exact le_trans hsum (two_zpow_le (by omega))
  rw [← two_zpow_add_self (show -k + 1 = -k + 1 by rfl)]
  exact add_le_add_left h12 _

private theorem sigmoid_error_neg_branch (value : Binary32) (finite : value.Finite)
    (hx_gt104_q : -104 < numerical32 value) (hx_neg_q : numerical32 value < 0) :
    let eWord := Portable.expWide value
    let denWord := (Binary64.mk 0x3ff0000000000000).add eWord
    let res := Conversion.narrow (eWord.div denWord)
    res.Finite ∧
      0 ≤ numerical32 res ∧
      numerical32 res ≤ 1 ∧
      |(numerical32 res : ℝ) - realSigmoid (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (realSigmoid (numerical32 value : ℝ)) ∧
      ulp Format.binary32 (realSigmoid (numerical32 value : ℝ)) ≤
        ulp Format.binary32 (numerical32 res : ℝ) ∧
      |(numerical32 res : ℝ) - realSigmoid (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (numerical32 res : ℝ) := by
  dsimp only
  set x : ℝ := (numerical32 value : ℝ)
  have hsig_pos : 0 < realSigmoid x := realSigmoid_pos x
  have hx_neg : x < 0 := by simpa [x] using (Rat.cast_lt (K := ℝ)).mpr hx_neg_q
  have hexp_lt1 : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx_neg
  have hexp_lo : (2 : ℝ) ^ (-151 : Int) < Real.exp x := by
    have hx_gt : (-104 : ℝ) < x := by simpa [x] using (Rat.cast_lt (K := ℝ)).mpr hx_gt104_q
    exact two_zpow_lt_exp_of_le (by norm_num) (le_trans (by norm_num) hx_gt.le)
  have he := expWide_rel_error value finite hx_gt104_q
    (lt_trans hx_neg_q (by norm_num : (0 : ℚ) < 89))
  set eWord := Portable.expWide value
  set e : ℝ := (numerical64 eWord : ℝ)
  have hePos : (2 : ℝ) ^ (-152 : Int) ≤ e := by
    have h1 := mul_le_of_rel_err he.2
    have h2 : (2 : ℝ) ^ (-152 : Int) ≤ (1 - (2 : ℝ) ^ (-41 : Int)) * Real.exp x := by
      rw [← half_mul_zpow (show (-1 : Int) + -151 = -152 by rfl)]
      exact mul_le_mul (two_zpow_sub_ge_half (by decide : (-41 : Int) ≤ -1)) hexp_lo.le
        (two_zpow_nonneg _) (sub_nonneg.mpr (two_zpow_le_one (by decide)))
    exact le_trans h2 h1
  have he_gt0 : 0 < e := lt_of_lt_of_le (two_zpow_pos (-152)) hePos
  have heUb : e ≤ 1 + (2 : ℝ) ^ (-41 : Int) := by
    have hm := mul_le_mul_of_nonneg_left hexp_lt1.le
      (add_nonneg zero_le_one (two_zpow_nonneg (-41)))
    rw [mul_one] at hm
    exact le_trans (le_mul_of_rel_err he.2) hm
  have h1e_hi : 1 + e ≤ 7 / 2 :=
    le_trans (add_le_add_right (le_trans heUb (add_le_add_right (two_zpow_le_one (by decide)) 1)) 1)
      (by norm_num)
  have hden := add_const64_rel_err ⟨0x3ff0000000000000⟩ eWord 1 one64_fin he.1
    (by rw [one64_val, Rat.cast_one]) roundNearestEven64_one le_rfl he_gt0 h1e_hi
  set denWord := (Binary64.mk 0x3ff0000000000000).add eWord
  set d : ℝ := (numerical64 denWord : ℝ)
  have heLeDen : e ≤ d := by
    have h1 := sub_le_of_abs_sub hden.2.2.2
    have h2 : (2 : ℝ) ^ (-53 : Int) * (1 + e) ≤ 1 := by
      have ha : (2 : ℝ) ^ (-53 : Int) ≤ 1 / 8 :=
        le_trans (two_zpow_le (by decide : (-53 : Int) ≤ -3)) (by norm_num)
      exact le_trans (mul_le_mul ha h1e_hi (add_pos zero_lt_one he_gt0).le (by norm_num))
        (by norm_num)
    exact le_trans (by rw [show e = 1 + e - 1 by ring]; exact sub_le_sub_left h2 _) h1
  have heNorm : (2 : ℝ) ^ (-200 : Int) ≤ e := le_trans (two_zpow_le (by decide)) hePos
  have hratio := unit_ratio_bounds eWord denWord e d he.1 hden.1 rfl rfl he_gt0.le heLeDen
    (le_trans (by norm_num) hden.2.1) hden.2.2.1 (Or.inr heNorm)
  set qWord := eWord.div denWord
  have h1e_pos : 0 < 1 + e := add_pos zero_lt_one he_gt0
  have h1E_pos : 0 < 1 + Real.exp x := add_pos zero_lt_one (Real.exp_pos x)
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hden.2.1
  have h1 : |e / (1 + e) - realSigmoid x| ≤ (2 : ℝ) ^ (-41 : Int) * realSigmoid x := by
    rw [realSigmoid_eq_exp_div x]
    have hdiff : e / (1 + e) - Real.exp x / (1 + Real.exp x) =
        (e - Real.exp x) / ((1 + e) * (1 + Real.exp x)) := by
      rw [div_sub_div _ _ (ne_of_gt h1e_pos) (ne_of_gt h1E_pos)]
      congr 1; ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos h1e_pos h1E_pos)]
    have hden_ge : 1 + Real.exp x ≤ (1 + e) * (1 + Real.exp x) := by
      have hm := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he_gt0.le : (1 : ℝ) ≤ 1 + e)
        h1E_pos.le
      rwa [one_mul] at hm
    have ha := div_le_div_of_nonneg_right he.2 (mul_pos h1e_pos h1E_pos).le
    have hb := div_le_div_of_nonneg_left
      (mul_nonneg (two_zpow_nonneg (-41)) (Real.exp_pos x).le) h1E_pos hden_ge
    rw [← mul_div_assoc]
    exact le_trans ha hb
  have h2 := div_denom_rel_err he_gt0 h1e_pos hd_pos hden.2.2.2
  have hrel_q : |(numerical64 qWord : ℝ) - realSigmoid x| ≤
      (2 : ℝ) ^ (-40 : Int) * realSigmoid x :=
    compose_rel_pow2 (k := 41) (by decide) (by decide) hsig_pos hratio.2.2.2 h2 h1
  exact narrow_unit_rel_to_ulp qWord (realSigmoid x) (-40) (-15)
    hratio.1 hratio.2.1 hratio.2.2.1 hsig_pos hrel_q (by decide) (by decide)

private theorem sigmoid_error_nonneg_branch (value : Binary32) (finite : value.Finite)
    (hx_nn_q : 0 ≤ numerical32 value) (hx_lt18_q : numerical32 value < 18) :
    let eWord := Portable.expWide value.negate
    let denWord := (Binary64.mk 0x3ff0000000000000).add eWord
    let res := Conversion.narrow ((Binary64.mk 0x3ff0000000000000).div denWord)
    res.Finite ∧
      0 ≤ numerical32 res ∧
      numerical32 res ≤ 1 ∧
      |(numerical32 res : ℝ) - realSigmoid (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (realSigmoid (numerical32 value : ℝ)) ∧
      ulp Format.binary32 (realSigmoid (numerical32 value : ℝ)) ≤
        ulp Format.binary32 (numerical32 res : ℝ) ∧
      |(numerical32 res : ℝ) - realSigmoid (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (numerical32 res : ℝ) := by
  dsimp only
  set x : ℝ := (numerical32 value : ℝ)
  have hsig_pos : 0 < realSigmoid x := realSigmoid_pos x
  have hx_nn : 0 ≤ x := Rat.cast_nonneg.mpr hx_nn_q
  have hnegFin : value.negate.Finite := negate32_finite value finite
  have hnegVal : numerical32 value.negate = -numerical32 value := numerical32_negate value finite
  have hnegVal_r : (numerical32 value.negate : ℝ) = -x := by rw [hnegVal, Rat.cast_neg]
  have he := expWide_rel_error value.negate hnegFin
    (by rw [hnegVal]; exact lt_trans (by norm_num : (-104 : ℚ) < -18) (neg_lt_neg hx_lt18_q))
    (by rw [hnegVal]; exact lt_of_le_of_lt (neg_nonpos.mpr hx_nn_q) (by norm_num))
  rw [hnegVal_r] at he
  set eWord := Portable.expWide value.negate
  set e : ℝ := (numerical64 eWord : ℝ)
  have hexp_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx_nn)
  have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hePos : 0 < e :=
    lt_of_lt_of_le (mul_pos (lt_of_lt_of_le half_pos_r (two_zpow_sub_ge_half (by decide))) hexp_pos)
      (mul_le_of_rel_err he.2)
  have heUb : e ≤ 1 + (2 : ℝ) ^ (-41 : Int) := by
    have hm := mul_le_mul_of_nonneg_left hexp_le1
      (add_nonneg zero_le_one (two_zpow_nonneg (-41)))
    rw [mul_one] at hm
    exact le_trans (le_mul_of_rel_err he.2) hm
  have h1e_hi : 1 + e ≤ 7 / 2 :=
    le_trans (add_le_add_right (le_trans heUb (add_le_add_right (two_zpow_le_one (by decide)) 1)) 1)
      (by norm_num)
  have hden := add_const64_rel_err ⟨0x3ff0000000000000⟩ eWord 1 one64_fin he.1
    (by rw [one64_val, Rat.cast_one]) roundNearestEven64_one le_rfl hePos h1e_hi
  set denWord := (Binary64.mk 0x3ff0000000000000).add eWord
  set d : ℝ := (numerical64 denWord : ℝ)
  have hratio := unit_ratio_bounds ⟨0x3ff0000000000000⟩ denWord 1 d one64_fin hden.1
    (by rw [one64_val, Rat.cast_one]) rfl zero_le_one hden.2.1
    (le_trans (by norm_num) hden.2.1) hden.2.2.1 (Or.inr (two_zpow_le_one (by decide)))
  set qWord := (Binary64.mk 0x3ff0000000000000).div denWord
  have h1e_pos : 0 < 1 + e := add_pos zero_lt_one hePos
  have h1E_pos : 0 < 1 + Real.exp (-x) := add_pos zero_lt_one hexp_pos
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hden.2.1
  have h1 : |1 / (1 + e) - realSigmoid x| ≤ (2 : ℝ) ^ (-41 : Int) * realSigmoid x := by
    rw [realSigmoid_eq_div x]
    have hdiff : 1 / (1 + e) - 1 / (1 + Real.exp (-x)) =
        (Real.exp (-x) - e) / ((1 + e) * (1 + Real.exp (-x))) := by
      rw [div_sub_div _ _ (ne_of_gt h1e_pos) (ne_of_gt h1E_pos), one_mul, mul_one,
        add_sub_add_left_eq_sub]
    rw [hdiff, abs_div, abs_sub_comm, abs_of_pos (mul_pos h1e_pos h1E_pos)]
    have hE_le : Real.exp (-x) ≤ 1 + e := le_trans hexp_le1 (le_add_of_nonneg_right hePos.le)
    have ha := div_le_div_of_nonneg_right he.2 (mul_pos h1e_pos h1E_pos).le
    have hb := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE_le (two_zpow_nonneg (-41))) (mul_pos h1e_pos h1E_pos).le
    have hcancel : (2 : ℝ) ^ (-41 : Int) * (1 + e) / ((1 + e) * (1 + Real.exp (-x))) =
        (2 : ℝ) ^ (-41 : Int) * (1 / (1 + Real.exp (-x))) := by
      rw [mul_comm (1 + e) (1 + Real.exp (-x)), mul_div_mul_right _ _ (ne_of_gt h1e_pos),
        mul_one_div]
    exact le_trans ha (hcancel ▸ hb)
  have h2 := div_denom_rel_err zero_lt_one h1e_pos hd_pos hden.2.2.2
  have hrel_q : |(numerical64 qWord : ℝ) - realSigmoid x| ≤
      (2 : ℝ) ^ (-40 : Int) * realSigmoid x :=
    compose_rel_pow2 (k := 41) (by decide) (by decide) hsig_pos hratio.2.2.2 h2 h1
  exact narrow_unit_rel_to_ulp qWord (realSigmoid x) (-40) (-15)
    hratio.1 hratio.2.1 hratio.2.2.1 hsig_pos hrel_q (by decide) (by decide)

theorem sigmoid_error (value : Binary32) (finite : value.Finite) :
    (Portable.sigmoid value).Finite ∧
      0 ≤ numerical32 (Portable.sigmoid value) ∧
      numerical32 (Portable.sigmoid value) ≤ 1 ∧
      |(numerical32 (Portable.sigmoid value) : ℝ) - realSigmoid (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (realSigmoid (numerical32 value : ℝ)) ∧
      ulp Format.binary32 (realSigmoid (numerical32 value : ℝ)) ≤
        ulp Format.binary32 (numerical32 (Portable.sigmoid value) : ℝ) ∧
      |(numerical32 (Portable.sigmoid value) : ℝ) - realSigmoid (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
          ulp Format.binary32 (numerical32 (Portable.sigmoid value) : ℝ) := by
  set x : ℝ := (numerical32 value : ℝ)
  have hnan : value.isNaN = false := Binary32.finite_not_nan value finite
  have hsig_pos : 0 < realSigmoid x := realSigmoid_pos x
  have hsig_lt1 : realSigmoid x < 1 := realSigmoid_lt_one x
  unfold Portable.sigmoid
  simp only [hnan, Bool.false_eq_true, ↓reduceIte]
  by_cases hhi18 : (!value.less ⟨0x41900000⟩) = true
  · rw [ite_eq_left hhi18]
    have hx_ge18_q : 18 ≤ numerical32 value := by
      have hf : value.less ⟨0x41900000⟩ = false := eq_false_of_not_true hhi18
      rw [numerical32_less value ⟨0x41900000⟩ finite eighteen32_val.1,
        eighteen32_val.2, decide_eq_false_iff_not, not_lt] at hf
      exact hf
    have hx_ge18 : (18 : ℝ) ≤ x := by simpa [x] using (Rat.cast_le (K := ℝ)).mpr hx_ge18_q
    have hexp_lt : Real.exp (-x) < (2 : ℝ) ^ (-25 : Int) :=
      exp_lt_two_zpow_of_le (by norm_num) (le_trans (neg_le_neg hx_ge18) (by norm_num))
    have hdiff_lt : 1 - realSigmoid x < (2 : ℝ) ^ (-25 : Int) := by
      rw [realSigmoid_eq_div]
      have hden : (1 : ℝ) < 1 + Real.exp (-x) := lt_add_of_pos_right 1 (Real.exp_pos (-x))
      have hsub : 1 - 1 / (1 + Real.exp (-x)) = Real.exp (-x) / (1 + Real.exp (-x)) := by
        rw [one_sub_div (ne_of_gt (lt_trans zero_lt_one hden)), add_sub_cancel_left]
      rw [hsub]
      have hd := div_lt_div_of_pos_left (Real.exp_pos (-x)) zero_lt_one hden
      rw [div_one] at hd
      exact lt_trans hd hexp_lt
    exact sat_one_error (realSigmoid x) (-15) hsig_pos hsig_lt1 hdiff_lt
  · rw [ite_eq_right hhi18]
    have hx_lt18_q : numerical32 value < 18 := by
      have ht : value.less ⟨0x41900000⟩ = true := by
        cases h : value.less ⟨0x41900000⟩
        · exact absurd (by simp [h]) hhi18
        · rfl
      rw [numerical32_less value ⟨0x41900000⟩ finite eighteen32_val.1, eighteen32_val.2,
        decide_eq_true_eq] at ht
      exact ht
    by_cases hlo104 : (!(Binary32.mk Acorn.Constants.expUnderflowBits).less value) = true
    · rw [ite_eq_left hlo104]
      have hx_le104_q : numerical32 value ≤ -104 := by
        have hf : (Binary32.mk Acorn.Constants.expUnderflowBits).less value = false :=
          eq_false_of_not_true hlo104
        rw [numerical32_less _ value expUnderflow_val.1 finite,
          expUnderflow_val.2, decide_eq_false_iff_not, not_lt] at hf
        exact hf
      have hx_le104 : x ≤ -104 := by simpa [x] using (Rat.cast_le (K := ℝ)).mpr hx_le104_q
      have hexp_lt : Real.exp x < (2 : ℝ) ^ (-150 : Int) :=
        exp_lt_two_zpow_of_le (by norm_num) (le_trans hx_le104 (by norm_num))
      have hsig_lt : realSigmoid x < (2 : ℝ) ^ (-150 : Int) := by
        rw [realSigmoid_eq_exp_div]
        have hd := div_lt_div_of_pos_left (Real.exp_pos x) zero_lt_one
          (lt_add_of_pos_right 1 (Real.exp_pos x))
        rw [div_one] at hd
        exact lt_trans hd hexp_lt
      have hce_sig : cexp Format.binary32 (realSigmoid x) = -149 := by
        have hlo := (binade_spec (realSigmoid x) (ne_of_gt hsig_pos)).1
        rw [abs_of_pos hsig_pos] at hlo
        have hbin_lt : binade (realSigmoid x) < -150 :=
          (zpow_lt_zpow_iff_right₀ one_lt_two).mp (lt_of_le_of_lt hlo hsig_lt)
        rw [cexp32_of_pos hsig_pos]
        omega
      have hulp_sig : ulp Format.binary32 (realSigmoid x) = (2 : ℝ) ^ (-149 : Int) := by
        simp only [ulp, hce_sig]
      have herr_zero : |(0 : ℝ) - realSigmoid x| ≤
          (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-149 : Int) := by
        rw [zero_sub, abs_neg, abs_of_pos hsig_pos, add_mul,
          half_mul_zpow (show (-1 : Int) + -149 = -150 by rfl)]
        exact (lt_add_of_lt_of_pos hsig_lt (mul_pos (two_zpow_pos (-15)) (two_zpow_pos (-149)))).le
      refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
      · rw [zero32_val]
      · rw [zero32_val]; exact zero_le_one
      · rw [zero32_val, Rat.cast_zero, hulp_sig]; exact herr_zero
      · rw [zero32_val, Rat.cast_zero, hulp_sig, ulp32_zero]
      · rw [zero32_val, Rat.cast_zero, ulp32_zero]; exact herr_zero
    · rw [ite_eq_right hlo104]
      have hx_gt104_q : -104 < numerical32 value := by
        have ht : (Binary32.mk Acorn.Constants.expUnderflowBits).less value = true := by
          cases h : (Binary32.mk Acorn.Constants.expUnderflowBits).less value
          · exact absurd (by simp [h]) hlo104
          · rfl
        rw [numerical32_less _ value expUnderflow_val.1 finite, expUnderflow_val.2,
          decide_eq_true_eq] at ht
        exact ht
      by_cases hneg : value.less .zero = true
      · rw [ite_eq_left hneg]
        have hx_neg_q : numerical32 value < 0 := by
          rw [numerical32_less value .zero finite (by decide), zero32_val,
            decide_eq_true_eq] at hneg
          exact hneg
        exact sigmoid_error_neg_branch value finite hx_gt104_q hx_neg_q
      · rw [ite_eq_right hneg]
        have hx_nn_q : 0 ≤ numerical32 value := by
          have hf : value.less .zero = false := Bool.eq_false_iff.mpr hneg
          rw [numerical32_less value .zero finite (by decide), zero32_val,
            decide_eq_false_iff_not, not_lt] at hf
          exact hf
        exact sigmoid_error_nonneg_branch value finite hx_nn_q hx_lt18_q

theorem sigmoid_finite (value : Binary32) (finite : value.Finite) :
    (Portable.sigmoid value).Finite :=
  (sigmoid_error value finite).1

theorem sigmoid_bounds (value : Binary32) (finite : value.Finite) :
    0 ≤ numerical32 (Portable.sigmoid value) ∧ numerical32 (Portable.sigmoid value) ≤ 1 :=
  ⟨(sigmoid_error value finite).2.1, (sigmoid_error value finite).2.2.1⟩

private theorem realSigmoid_strict_range {x : ℝ} (hxLo : -100 ≤ x) (hxHi : x ≤ 16) :
    (2 : ℝ) ^ (-146 : Int) < realSigmoid x ∧ realSigmoid x < 1 - (2 : ℝ) ^ (-24 : Int) := by
  constructor
  · have h1 : (2 : ℝ) ^ (-145 : Int) < Real.exp x :=
      two_zpow_lt_exp_of_le (by norm_num) (le_trans (by norm_num) hxLo)
    rw [realSigmoid_eq_exp_div]
    by_cases hxp : x ≤ 0
    · have hden : 1 + Real.exp x ≤ 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num]
        exact add_le_add_right (Real.exp_le_one_iff.mpr hxp) 1
      have h2 := div_lt_div_of_pos_right h1 zero_lt_two
      rw [two_zpow_div_two (show (-145 : Int) - 1 = -146 by rfl)] at h2
      exact lt_of_lt_of_le h2
        (div_le_div_of_nonneg_left (Real.exp_pos x).le (add_pos zero_lt_one (Real.exp_pos x)) hden)
    · have hexp_ge1 : 1 ≤ Real.exp x := Real.one_le_exp (le_of_not_ge hxp)
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp x / (1 + Real.exp x) := by
        rw [le_div_iff₀ (add_pos zero_lt_one (Real.exp_pos x)), one_div_mul_eq_div,
          div_le_iff₀ zero_lt_two, mul_two]
        exact add_le_add_left hexp_ge1 _
      have hnum : (2 : ℝ) ^ (-146 : Int) < 1 / 2 :=
        two_zpow_neg_one ▸ two_zpow_lt (by decide : (-146 : Int) < -1)
      exact lt_of_lt_of_le hnum hhalf
  · rw [realSigmoid_eq_div, div_lt_iff₀ (add_pos zero_lt_one (Real.exp_pos (-x)))]
    have hinv : (3 / 4 : ℝ) < Real.exp (-1 / 10) := by
      have hpos1 : (0 : ℝ) < Real.exp (1 / 10) := Real.exp_pos _
      have hbound := Real.exp_bound (show |(1 / 10 : ℝ)| ≤ 1 by norm_num) (by decide : 0 < 3)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
        at hbound
      have hup : Real.exp (1 / 10) < 4 / 3 :=
        lt_of_le_of_lt (le_add_of_abs_sub hbound) (by norm_num)
      rw [show (-1 / 10 : ℝ) = -(1 / 10) by ring, Real.exp_neg]
      have hlt := inv_strictAnti₀ hpos1 hup
      rwa [show ((4 / 3 : ℝ))⁻¹ = 3 / 4 by norm_num] at hlt
    have hlo_e : (2 : ℝ) ^ (-23 : Int) * (3 / 4) < Real.exp (-x) := by
      have harg : ((-23 : Int) : ℝ) * Real.log 2 - 1 / 10 < -x := by
        have h1 : ((-23 : Int) : ℝ) * Real.log 2 < ((-23 : Int) : ℝ) * (6931 / 10000) :=
          mul_lt_mul_of_neg_left log2_gt_6931 (by norm_num)
        have h2 : ((-23 : Int) : ℝ) * (6931 / 10000) - 1 / 10 < -16 := by norm_num
        exact lt_of_lt_of_le (lt_trans (sub_lt_sub_right h1 _) h2) (neg_le_neg hxHi)
      have hprod : (2 : ℝ) ^ (-23 : Int) * (3 / 4) <
          Real.exp (((-23 : Int) : ℝ) * Real.log 2 - 1 / 10) := by
        rw [sub_eq_add_neg, Real.exp_add, exp_zpow_log2 (-23),
          show -(1 / 10 : ℝ) = -1 / 10 by ring]
        exact mul_lt_mul_of_pos_left hinv (two_zpow_pos _)
      exact lt_trans hprod (Real.exp_lt_exp.mpr harg)
    have hpos_m : (0 : ℝ) < 1 - (2 : ℝ) ^ (-24 : Int) :=
      sub_pos.mpr (two_zpow_lt_one (by decide))
    have hge_half : (3 / 4 : ℝ) ≤ 1 - (2 : ℝ) ^ (-24 : Int) :=
      le_trans (by norm_num : (3 / 4 : ℝ) ≤ 1 - 1 / 4)
        (sub_le_sub_left (le_trans (two_zpow_le (by decide : (-24 : Int) ≤ -2)) (by norm_num)) 1)
    have hstep1 : (2 : ℝ) ^ (-24 : Int) <
        (1 - (2 : ℝ) ^ (-24 : Int)) * ((2 : ℝ) ^ (-23 : Int) * (3 / 4)) := by
      have h916 : (1 / 2 : ℝ) < (3 / 4) * (3 / 4) := by norm_num
      have hm1 := mul_lt_mul_of_pos_right h916 (two_zpow_pos (-23))
      rw [half_mul_zpow (show (-1 : Int) + -23 = -24 by rfl)] at hm1
      have hm2 : (3 / 4 : ℝ) * (3 / 4) * (2 : ℝ) ^ (-23 : Int) ≤
          (1 - (2 : ℝ) ^ (-24 : Int)) * ((2 : ℝ) ^ (-23 : Int) * (3 / 4)) := by
        rw [mul_right_comm (3 / 4 : ℝ) (3 / 4), mul_assoc (3 / 4 : ℝ)]
        exact mul_le_mul_of_nonneg_right hge_half (mul_nonneg (two_zpow_nonneg _) (by norm_num))
      exact lt_of_lt_of_le hm1 hm2
    have hstep2 : (1 : ℝ) < 1 - (2 : ℝ) ^ (-24 : Int) +
        (1 - (2 : ℝ) ^ (-24 : Int)) * ((2 : ℝ) ^ (-23 : Int) * (3 / 4)) := by
      rw [sub_add_eq_add_sub, lt_sub_iff_add_lt]
      exact add_lt_add_right hstep1 1
    rw [mul_add, mul_one]
    exact lt_trans hstep2 (add_lt_add_right (mul_lt_mul_of_pos_left hlo_e hpos_m) _)

theorem sigmoid_strict_bounds (value : Binary32) (finite : value.Finite)
    (lo : -100 ≤ numerical32 value) (hi : numerical32 value ≤ 16) :
    0 < numerical32 (Portable.sigmoid value) ∧ numerical32 (Portable.sigmoid value) < 1 := by
  have herr := sigmoid_error value finite
  set x : ℝ := (numerical32 value : ℝ)
  have hxLo : (-100 : ℝ) ≤ x := by simpa [x] using (Rat.cast_le (K := ℝ)).mpr lo
  have hxHi : x ≤ 16 := by simpa [x] using (Rat.cast_le (K := ℝ)).mpr hi
  have ⟨hsig_gt, hsig_lt⟩ := realSigmoid_strict_range hxLo hxHi
  have hsig_pos : 0 < realSigmoid x := realSigmoid_pos x
  have hulp_le : ulp Format.binary32 (realSigmoid x) ≤ (2 : ℝ) ^ (-24 : Int) := by
    have hlo := (binade_spec (realSigmoid x) (ne_of_gt hsig_pos)).1
    rw [abs_of_pos hsig_pos] at hlo
    have hlt : binade (realSigmoid x) < 0 :=
      (zpow_lt_zpow_iff_right₀ one_lt_two).mp
        (zpow_zero (2 : ℝ) ▸ lt_of_le_of_lt hlo (realSigmoid_lt_one x))
    have hce : cexp Format.binary32 (realSigmoid x) ≤ -24 := by
      rw [cexp32_of_pos hsig_pos]; omega
    exact two_zpow_le hce
  have hhalf_pos : (0 : ℝ) < 1 / 2 + (2 : ℝ) ^ (-15 : Int) :=
    add_pos half_pos_r (two_zpow_pos _)
  have hhalf_lt1 : (1 / 2 : ℝ) + (2 : ℝ) ^ (-15 : Int) < 1 := by
    have h : (2 : ℝ) ^ (-15 : Int) < 1 / 2 := two_zpow_neg_one ▸ two_zpow_lt (by decide)
    have h1 := add_lt_add_right h (1 / 2 : ℝ)
    rwa [add_halves] at h1
  constructor
  · have hulp_small : ulp Format.binary32 (realSigmoid x) ≤ realSigmoid x / 2 := by
      by_cases hsub : realSigmoid x < (2 : ℝ) ^ (-126 : Int)
      · have hce : cexp Format.binary32 (realSigmoid x) = -149 := by
          have hlo := (binade_spec (realSigmoid x) (ne_of_gt hsig_pos)).1
          rw [abs_of_pos hsig_pos] at hlo
          have hlt : binade (realSigmoid x) < -126 :=
            (zpow_lt_zpow_iff_right₀ one_lt_two).mp (lt_of_le_of_lt hlo hsub)
          rw [cexp32_of_pos hsig_pos]; omega
        rw [ulp, hce]
        have hpow : (2 : ℝ) ^ (-149 : Int) ≤ (2 : ℝ) ^ (-146 : Int) / 2 := by
          rw [two_zpow_div_two (show (-146 : Int) - 1 = -147 by rfl)]
          exact two_zpow_le (by decide)
        exact le_trans hpow (div_le_div_of_nonneg_right hsig_gt.le zero_le_two)
      · have hge : (2 : ℝ) ^ (-126 : Int) ≤ realSigmoid x := le_of_not_gt hsub
        have hbin_ge : -126 ≤ binade (realSigmoid x) := by
          have := binade_mono (two_zpow_pos (-126)) hge
          rwa [binade_zpow] at this
        have hce : cexp Format.binary32 (realSigmoid x) = binade (realSigmoid x) - 23 := by
          rw [cexp32_of_pos hsig_pos]; omega
        have hbin_le := (binade_spec (realSigmoid x) (ne_of_gt hsig_pos)).1
        rw [abs_of_pos hsig_pos] at hbin_le
        rw [ulp, hce, ← two_zpow_mul_eq (show (-23 : Int) + binade (realSigmoid x) =
          binade (realSigmoid x) - 23 by omega)]
        have hle := mul_le_mul (two_zpow_neg_one ▸ two_zpow_le (by decide : (-23 : Int) ≤ -1))
          hbin_le (two_zpow_nonneg _) half_nonneg_r
        rwa [one_div_mul_eq_div] at hle
    have hmul : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * ulp Format.binary32 (realSigmoid x) <
        realSigmoid x := by
      have ha := mul_le_mul_of_nonneg_left hulp_small hhalf_pos.le
      have hb : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (realSigmoid x / 2) < realSigmoid x := by
        rw [show (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (realSigmoid x / 2) =
            ((1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (1 / 2)) * realSigmoid x by ring]
        have hlt : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (1 / 2) < 1 :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_right hhalf_lt1 half_pos_r) (by norm_num)
        have hm := mul_lt_mul_of_pos_right hlt hsig_pos
        rwa [one_mul] at hm
      exact lt_of_le_of_lt ha hb
    have hpos_r : (0 : ℝ) < (numerical32 (Portable.sigmoid value) : ℝ) :=
      lt_of_lt_of_le (sub_pos.mpr hmul) (sub_le_of_abs_sub herr.2.2.2.1)
    exact (Rat.cast_pos (K := ℝ)).mp hpos_r
  · have h1 : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * ulp Format.binary32 (realSigmoid x) <
        (2 : ℝ) ^ (-24 : Int) := by
      have hm := mul_lt_mul_of_pos_right hhalf_lt1 (two_zpow_pos (-24))
      rw [one_mul] at hm
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hulp_le hhalf_pos.le) hm
    have hlt_r : (numerical32 (Portable.sigmoid value) : ℝ) < 1 := by
      have h2 := le_add_of_abs_sub herr.2.2.2.1
      have h3 := add_lt_add hsig_lt h1
      rw [sub_add_cancel] at h3
      exact lt_of_le_of_lt h2 h3
    exact (Rat.cast_lt (K := ℝ)).mp (by rwa [Rat.cast_one])

theorem sigmoid_error_one_ulp (value : Binary32) (finite : value.Finite) :
    (Portable.sigmoid value).Finite ∧
      |(numerical32 (Portable.sigmoid value) : ℝ) - realSigmoid (numerical32 value : ℝ)| ≤
        ulp Format.binary32 (numerical32 (Portable.sigmoid value) : ℝ) := by
  have h := sigmoid_error value finite
  refine ⟨h.1, le_trans h.2.2.2.2.2 ?_⟩
  have hle : (1 / 2 : ℝ) + (2 : ℝ) ^ (-15 : Int) ≤ 1 := by
    have h1 := add_le_add_right
      (two_zpow_neg_one ▸ two_zpow_le (by decide : (-15 : Int) ≤ -1)) (1 / 2 : ℝ)
    rwa [add_halves] at h1
  have hm := mul_le_mul_of_nonneg_right hle
    (ulp_pos Format.binary32 (numerical32 (Portable.sigmoid value) : ℝ)).le
  rwa [one_mul] at hm

private def expm1HexCoeffs : List Binary64 :=
  [⟨0x3e927e4fb7789f5c⟩, ⟨0x3ec71de3a556c734⟩, ⟨0x3efa01a01a01a01a⟩,
   ⟨0x3f2a01a01a01a01a⟩, ⟨0x3f56c16c16c16c17⟩, ⟨0x3f81111111111111⟩,
   ⟨0x3fa5555555555555⟩, ⟨0x3fc5555555555555⟩, ⟨0x3fe0000000000000⟩,
   ⟨0x3ff0000000000000⟩]

private theorem expm1Series_eq (arg : Binary64) :
    Portable.expm1Series arg = Binary64.hornerFrom arg ⟨0⟩ expm1HexCoeffs := rfl

private noncomputable def expm1ExactCoeffs : List ℝ :=
  [1 / 3628800, 1 / 362880, 1 / 40320, 1 / 5040, 1 / 720, 1 / 120, 1 / 24, 1 / 6, 1 / 2, 1]

private theorem evalHorner_expm1_mul (r : ℝ) :
    r * evalHorner r 0 expm1ExactCoeffs =
      (∑ m ∈ Finset.range 11, r ^ m / (m.factorial : ℝ)) - 1 := by
  simp only [evalHorner, expm1ExactCoeffs, List.foldl_cons, List.foldl_nil,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  have h0 : Nat.factorial 0 = 1 := rfl
  have h1 : Nat.factorial 1 = 1 := rfl
  have h2 : Nat.factorial 2 = 2 := rfl
  have h3 : Nat.factorial 3 = 6 := rfl
  have h4 : Nat.factorial 4 = 24 := rfl
  have h5 : Nat.factorial 5 = 120 := rfl
  have h6 : Nat.factorial 6 = 720 := rfl
  have h7 : Nat.factorial 7 = 5040 := rfl
  have h8 : Nat.factorial 8 = 40320 := rfl
  have h9 : Nat.factorial 9 = 362880 := rfl
  have h10 : Nat.factorial 10 = 3628800 := rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  push_cast
  ring

private theorem hex64_recip_ok (w : Binary64) (m k d : Nat)
    (hfin : w.Finite)
    (hval : numerical64 w = (1 : ℚ) * (m : ℚ) * (2 : ℚ) ^ (-(k : Int)))
    (hk : 53 ≤ k) (hd : 0 < d)
    (hle : m ≤ 2 ^ k)
    (hlo : 2 ^ k ≤ m * d + d * 2 ^ (k - 53))
    (hhi : m * d ≤ 2 ^ k + d * 2 ^ (k - 53)) :
    w.Finite ∧ |(numerical64 w : ℝ)| ≤ 1 ∧
      |(numerical64 w : ℝ) - 1 / (d : ℝ)| ≤ (2 : ℝ) ^ (-53 : Int) := by
  have hval_r : (numerical64 w : ℝ) = (m : ℝ) / (2 : ℝ) ^ k := by
    have hr := congrArg (fun q : ℚ => (q : ℝ)) hval
    rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_one, Rat.cast_natCast, Rat.cast_zpow,
      Rat.cast_ofNat, one_mul, zpow_neg, zpow_natCast, ← div_eq_mul_inv] at hr
    exact hr
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden_pos : (0 : ℝ) < (d : ℝ) * (2 : ℝ) ^ k := mul_pos hd_pos h2k_pos
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := ne_of_gt h2k_pos
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  refine ⟨hfin, ?_, ?_⟩
  · rw [hval_r, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) h2k_pos.le), div_le_one h2k_pos]
    exact_mod_cast hle
  · rw [hval_r]
    have hdiff : (m : ℝ) / (2 : ℝ) ^ k - 1 / (d : ℝ) =
        ((m : ℝ) * (d : ℝ) - (2 : ℝ) ^ k) / ((d : ℝ) * (2 : ℝ) ^ k) := by
      rw [div_sub_div _ _ h2k_ne hd_ne, mul_one, mul_comm ((2 : ℝ) ^ k) (d : ℝ)]
    have hrhs : (2 : ℝ) ^ (-53 : Int) =
        ((d : ℝ) * (2 : ℝ) ^ (k - 53)) / ((d : ℝ) * (2 : ℝ) ^ k) := by
      rw [mul_div_mul_left _ _ hd_ne, eq_div_iff h2k_ne,
        two_zpow_mul_npow (a := -53) (n := k) (c := ((k - 53 : Nat) : Int)) (by omega),
        zpow_natCast]
    rw [hdiff, abs_div, abs_of_pos hden_pos, hrhs]
    apply div_le_div_of_nonneg_right _ hden_pos.le
    rw [abs_le]
    have hlo_r : (2 : ℝ) ^ k ≤ (m : ℝ) * (d : ℝ) + (d : ℝ) * (2 : ℝ) ^ (k - 53) := by
      exact_mod_cast hlo
    have hhi_r : (m : ℝ) * (d : ℝ) ≤ (2 : ℝ) ^ k + (d : ℝ) * (2 : ℝ) ^ (k - 53) := by
      exact_mod_cast hhi
    exact ⟨neg_le.mp (by rw [neg_sub]; exact sub_le_iff_le_add'.mpr hlo_r),
      sub_le_iff_le_add'.mpr hhi_r⟩

private theorem expm1_hex_forall₂ :
    List.Forall₂
      (fun (c : Binary64) (r : ℝ) =>
        c.Finite ∧ |(numerical64 c : ℝ)| ≤ 1 ∧ |(numerical64 c : ℝ) - r| ≤ (2 : ℝ) ^ (-53 : Int))
      expm1HexCoeffs expm1ExactCoeffs := by
  unfold expm1HexCoeffs expm1ExactCoeffs
  refine List.Forall₂.cons
    (hex64_recip_ok ⟨0x3e927e4fb7789f5c⟩ 5205430426443612 74 3628800 (by decide) rfl
      (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl))
    (List.Forall₂.cons
    (hex64_recip_ok ⟨0x3ec71de3a556c734⟩ 6506788033054516 71 362880 (by decide) rfl
      (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl))
    (List.Forall₂.cons
    (hex64_recip_ok ⟨0x3efa01a01a01a01a⟩ 7320136537186330 68 40320 (by decide) rfl
      (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl))
    (List.Forall₂.cons
    (hex64_recip_ok ⟨0x3f2a01a01a01a01a⟩ 7320136537186330 65 5040 (by decide) rfl
      (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl))
    (List.Forall₂.cons
    (hex64_recip_ok ⟨0x3f56c16c16c16c17⟩ 6405119470038039 62 720 (by decide) rfl
      (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl))
    (List.Forall₂.cons
    (hex64_recip_ok ⟨0x3f81111111111111⟩ 4803839602528529 59 120 (by decide) rfl
      (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl))
    (List.Forall₂.cons
    (hex64_recip_ok ⟨0x3fa5555555555555⟩ 6004799503160661 57 24 (by decide) rfl
      (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl))
    (List.Forall₂.cons
    (hex64_recip_ok ⟨0x3fc5555555555555⟩ 6004799503160661 55 6 (by decide) rfl
      (by decide) (by decide) (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      (Nat.le_of_ble_eq_true rfl))
    (List.Forall₂.cons ⟨half64_fin, ?_, ?_⟩
    (List.Forall₂.cons ⟨one64_fin, ?_, ?_⟩ List.Forall₂.nil)))))))))
  · rw [half64_val]; push_cast; rw [abs_of_pos half_pos_r]; norm_num
  · rw [half64_val]; push_cast; rw [sub_self, abs_zero]; exact two_zpow_nonneg _
  · rw [one64_val, Rat.cast_one, abs_one]
  · rw [one64_val, Rat.cast_one, sub_self, abs_zero]; exact two_zpow_nonneg _

private theorem expm1Series_error (rWord : Binary64) (hrFin : rWord.Finite)
    (hrPos : 0 < (numerical64 rWord : ℝ)) (hrLe : (numerical64 rWord : ℝ) ≤ 1 / 4) :
    (Portable.expm1Series rWord).Finite ∧
      |(numerical64 rWord : ℝ) * (numerical64 (Portable.expm1Series rWord) : ℝ) -
        (Real.exp (numerical64 rWord : ℝ) - 1)| ≤
        (2 : ℝ) ^ (-44 : Int) * (Real.exp (numerical64 rWord : ℝ) - 1) := by
  set r : ℝ := (numerical64 rWord : ℝ)
  have hrAbs : |r| ≤ 1 / 4 := (abs_of_pos hrPos).symm ▸ hrLe
  have h54 : (2 : ℝ) ^ ((-1 : Int) - 52) / 2 = (2 : ℝ) ^ (-54 : Int) :=
    two_zpow_div_two rfl
  have h52 : (2 : ℝ) ^ ((1 : Int) - 52) / 2 = (2 : ℝ) ^ (-52 : Int) :=
    two_zpow_div_two rfl
  have hAddCap :
      (3 / 2 : ℝ) * (1 / 4) + (2 : ℝ) ^ ((-1 : Int) - 52) / 2 + 1 ≤ (2 : ℝ) ^ (1 : Int) := by
    rw [h54, zpow_one]
    have h1 : (2 : ℝ) ^ (-54 : Int) ≤ 1 / 4 :=
      le_trans (two_zpow_le (by decide : (-54 : Int) ≤ -2)) (by norm_num)
    exact le_trans (add_le_add_left (add_le_add_right h1 _) 1) (by norm_num)
  have hBStable : (3 / 2 : ℝ) * (1 / 4) + 1 + (2 : ℝ) ^ ((-1 : Int) - 52) / 2 +
      (2 : ℝ) ^ ((1 : Int) - 52) / 2 ≤ 3 / 2 := by
    rw [h54, h52]
    have h1 : (2 : ℝ) ^ (-54 : Int) ≤ 1 / 16 :=
      le_trans (two_zpow_le (by decide : (-54 : Int) ≤ -4)) (by norm_num)
    have h2 : (2 : ℝ) ^ (-52 : Int) ≤ 1 / 16 :=
      le_trans (two_zpow_le (by decide : (-52 : Int) ≤ -4)) (by norm_num)
    exact le_trans (add_le_add (add_le_add_right h1 _) h2) (by norm_num)
  have hhorner := hornerFrom_error rWord r expm1HexCoeffs expm1ExactCoeffs
    (1 / 4) (3 / 2) 1 0 ((2 : ℝ) ^ (-53 : Int)) (-1) 1
    hrFin (by norm_num) (by norm_num) (two_zpow_nonneg _) hrAbs hrAbs
    (by simp only [r, sub_self, abs_zero, le_refl]) (by omega) (by omega) (by omega) (by omega)
    (by norm_num) hAddCap hBStable expm1_hex_forall₂
  rw [← expm1Series_eq] at hhorner
  have hhorner_num : |(numerical64 (Portable.expm1Series rWord) : ℝ) -
      evalHorner r 0 expm1ExactCoeffs| ≤ (2 : ℝ) ^ (-50 : Int) := by
    have hnum_le : (3 / 2 : ℝ) * 0 + (2 : ℝ) ^ (-53 : Int) + (2 : ℝ) ^ ((-1 : Int) - 52) / 2 +
        (2 : ℝ) ^ ((1 : Int) - 52) / 2 ≤ (2 : ℝ) ^ (-51 : Int) := by
      rw [mul_zero, zero_add, h54, h52, ← two_zpow_add_self (show (-52 : Int) + 1 = -51 by rfl)]
      have h1 : (2 : ℝ) ^ (-53 : Int) + (2 : ℝ) ^ (-54 : Int) ≤ (2 : ℝ) ^ (-52 : Int) := by
        rw [← two_zpow_add_self (show (-53 : Int) + 1 = -52 by rfl)]
        exact add_le_add_right (two_zpow_le (by decide)) _
      exact add_le_add_left h1 _
    have hdiv_le : ((3 / 2 : ℝ) * 0 + (2 : ℝ) ^ (-53 : Int) + (2 : ℝ) ^ ((-1 : Int) - 52) / 2 +
        (2 : ℝ) ^ ((1 : Int) - 52) / 2) / (1 - 1 / 4) ≤ (2 : ℝ) ^ (-50 : Int) := by
      have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
      rw [h34]
      have ha := div_le_div_of_nonneg_right hnum_le (by norm_num : (0 : ℝ) ≤ 3 / 4)
      have hb : (2 : ℝ) ^ (-51 : Int) / (3 / 4) ≤ 2 * (2 : ℝ) ^ (-51 : Int) := by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_nonneg _)
      rw [two_mul_zpow (show (1 : Int) + -51 = -50 by rfl)] at hb
      exact le_trans ha hb
    exact le_trans hhorner.2.2 hdiv_le
  have htrunc := Real.exp_bound (le_trans hrAbs (by norm_num : (1 / 4 : ℝ) ≤ 1))
    (by decide : 0 < 11)
  have hr11 : |r| ^ 11 = r * r ^ 10 := by
    rw [abs_of_pos hrPos, pow_succ']
  have hr10 : r ^ 10 ≤ (2 : ℝ) ^ (-20 : Int) := by
    have h1 := pow_le_pow_left₀ hrPos.le hrLe 10
    have h2 : (1 / 4 : ℝ) ^ 10 = (2 : ℝ) ^ (-20 : Int) := by
      rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : Int) by norm_num, ← zpow_natCast _ 10, ← zpow_mul]
      rfl
    exact h2 ▸ h1
  have htrunc_r : |r * evalHorner r 0 expm1ExactCoeffs - (Real.exp r - 1)| ≤
      (2 : ℝ) ^ (-45 : Int) * r := by
    rw [abs_sub_comm, evalHorner_expm1_mul r,
      show Real.exp r - 1 - ((∑ m ∈ Finset.range 11, r ^ m / (m.factorial : ℝ)) - 1) =
        Real.exp r - ∑ m ∈ Finset.range 11, r ^ m / (m.factorial : ℝ) by ring]
    refine le_trans htrunc ?_
    rw [hr11, mul_assoc]
    have hfac : ((Nat.succ 11 : ℕ) : ℝ) / (((Nat.factorial 11 : ℕ) : ℝ) * ((11 : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (-25 : Int) := by
      have h11 : Nat.factorial 11 = 39916800 := rfl
      rw [h11]
      have hden_pos : (0 : ℝ) < ((39916800 : ℕ) : ℝ) * ((11 : ℕ) : ℝ) := by norm_num
      have h25_pos : (0 : ℝ) < (2 : ℝ) ^ (25 : Nat) := pow_pos zero_lt_two 25
      rw [show (2 : ℝ) ^ (-25 : Int) = 1 / (2 : ℝ) ^ (25 : Nat) by
            rw [zpow_neg, zpow_ofNat, one_div],
          div_le_div_iff₀ hden_pos h25_pos, one_mul]
      have hnat : 12 * 2 ^ 25 ≤ 39916800 * 11 := Nat.le_of_ble_eq_true rfl
      exact_mod_cast hnat
    have hprod :
        r ^ 10 * (((Nat.succ 11 : ℕ) : ℝ) / (((Nat.factorial 11 : ℕ) : ℝ) * ((11 : ℕ) : ℝ))) ≤
          (2 : ℝ) ^ (-45 : Int) := by
      rw [← two_zpow_mul_eq (show (-20 : Int) + -25 = -45 by rfl)]
      exact mul_le_mul hr10 hfac (div_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) (two_zpow_nonneg _)
    rw [mul_comm ((2 : ℝ) ^ (-45 : Int)) r]
    exact mul_le_mul_of_nonneg_left hprod hrPos.le
  have hge_r : r ≤ Real.exp r - 1 :=
    le_sub_iff_add_le.mpr (add_comm 1 r ▸ Real.add_one_le_exp r)
  refine ⟨hhorner.1, ?_⟩
  have h1 : |r * (numerical64 (Portable.expm1Series rWord) : ℝ) -
      r * evalHorner r 0 expm1ExactCoeffs| ≤ (2 : ℝ) ^ (-50 : Int) * r := by
    rw [← mul_sub, abs_mul, abs_of_pos hrPos, mul_comm ((2 : ℝ) ^ (-50 : Int)) r]
    exact mul_le_mul_of_nonneg_left hhorner_num hrPos.le
  have htri := abs_sub_le_two h1 htrunc_r
  rw [← add_mul] at htri
  have hsum : (2 : ℝ) ^ (-50 : Int) + (2 : ℝ) ^ (-45 : Int) ≤ (2 : ℝ) ^ (-44 : Int) := by
    rw [← two_zpow_add_self (show (-45 : Int) + 1 = -44 by rfl)]
    exact add_le_add_left (two_zpow_le (by decide)) _
  exact le_trans htri
    (le_trans (mul_le_mul_of_nonneg_right hsum hrPos.le)
      (mul_le_mul_of_nonneg_left hge_r (two_zpow_nonneg _)))

private theorem binary32_mul_two_exact_normal (a : Binary32) (haFin : a.Finite)
    (haLo : 1 / 8 ≤ numerical32 a) (haHi : numerical32 a < 10) :
    ((Binary32.mk 0x40000000).mul a).Finite ∧
      numerical32 ((Binary32.mk 0x40000000).mul a) = 2 * numerical32 a := by
  have haPos : 0 < numerical32 a := lt_of_lt_of_le (by norm_num) haLo
  have hdecomp := PortableLnError.widen_pos_decomp a haFin haPos
  dsimp only at hdecomp
  obtain ⟨he_lo, he_hi, q₀, hq_lo, hq_hi, hmant0_val, hval_eq⟩ := hdecomp
  set k₀ : Int := ((((Conversion.widen a).bits >>> 52 &&& 0x7ff : UInt64).toNat : Int) - 1023)
  have ha_dyad : numerical32 a = (q₀ : ℚ) * (2 : ℚ) ^ (k₀ - 23) := by
    rw [hval_eq, hmant0_val, mul_assoc,
      two_zpow_q_mul_eq (a := -23) (b := k₀) (c := k₀ - 23) (by omega)]
  have hk_ge : -3 ≤ k₀ := by
    by_contra hlt
    have hq_lt : (q₀ : ℚ) < (2 : ℚ) ^ (24 : Nat) := by exact_mod_cast hq_hi
    have h1 : numerical32 a < 1 / 8 := by
      rw [ha_dyad]
      have ha := mul_lt_mul_of_pos_right hq_lt (two_zpow_q_pos (k₀ - 23))
      have hb := mul_le_mul_of_nonneg_left (two_zpow_q_le (by omega : k₀ - 23 ≤ -27))
        (pow_nonneg zero_le_two 24)
      rw [← zpow_ofNat (2 : ℚ) 24, two_zpow_q_mul_eq (show (24 : Int) + -27 = -3 by rfl)] at hb
      exact lt_of_lt_of_le ha (le_trans hb (by norm_num))
    exact not_le.mpr h1 haLo
  have hln := (canonical32 ⟨0x40000000⟩ two32_val.1).2.1
  have hrn := (canonical32 a haFin).2.1
  have hbound : |numerical32 ⟨0x40000000⟩ * numerical32 a| ≤ (2 : ℚ) ^ (5 : Int) := by
    rw [two32_val.2, abs_of_pos (mul_pos zero_lt_two haPos)]
    exact le_trans (mul_le_mul_of_nonneg_left haHi.le zero_le_two) (by norm_num)
  have hloc := model_mul_dyadic_local Format.binary32
    (decoded32 ⟨0x40000000⟩) (decoded32 a) hln hrn 5
    (by simpa only [numerical32] using hbound)
  have hfits : ModelFits Format.binary32
      (UnpackedFloat.mul Format.binary32 (decoded32 ⟨0x40000000⟩) (decoded32 a)) := by
    apply model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hloc.1)
      6 (by decide)
    have htri := abs_add_le
      (unpackedValue (UnpackedFloat.mul Format.binary32 (decoded32 ⟨0x40000000⟩) (decoded32 a)) -
        numerical32 ⟨0x40000000⟩ * numerical32 a)
      (numerical32 ⟨0x40000000⟩ * numerical32 a)
    rw [sub_add_cancel] at htri
    have herr : |unpackedValue (UnpackedFloat.mul Format.binary32
        (decoded32 ⟨0x40000000⟩) (decoded32 a)) -
        numerical32 ⟨0x40000000⟩ * numerical32 a| ≤ 1 := by
      have h1 : (2 : ℚ) ^ (max (5 + 1 - (Format.binary32.mantissaBits : Int))
          Format.binary32.minExponent) / 2 ≤ 1 := by
        change (2 : ℚ) ^ (max (5 + 1 - (23 + 1 : Int)) (-149)) / 2 ≤ 1
        have hmax : max (5 + 1 - (23 + 1 : Int)) (-149) = -18 := by decide
        rw [hmax]
        exact le_trans (div_le_self (two_zpow_q_pos _).le one_le_two)
          (zpow_zero (2 : ℚ) ▸ two_zpow_q_le (by decide))
      exact le_trans hloc.2 h1
    have hsum := le_trans htri (add_le_add herr hbound)
    have h33 : (1 : ℚ) + (2 : ℚ) ^ (5 : Int) ≤ (2 : ℚ) ^ (6 : Int) := by norm_num
    exact le_trans hsum h33
  have hdec : decoded32 ((Binary32.mk 0x40000000).mul a) =
      UnpackedFloat.mul Format.binary32 (decoded32 ⟨0x40000000⟩) (decoded32 a) := by
    change unpack Format.binary32 (pack Format.binary32
      (UnpackedFloat.mul Format.binary32 (Float32.Model.ofBits (0x40000000 : UInt32)).unpack
        (Float32.Model.ofBits a.bits).unpack)) = _
    rw [model_ofBits32_decoded ⟨0x40000000⟩ two32_val.1, model_ofBits32_decoded a haFin]
    exact model_unpack_pack_normalized _ _ hloc.1 hfits
  have hmulFin : ((Binary32.mk 0x40000000).mul a).Finite :=
    (model_decoded32_finite _).mp (hdec ▸ model_normalized_finite _ _ hloc.1)
  refine ⟨hmulFin, ?_⟩
  have hround := binary32_mul_roundNearestEven ⟨0x40000000⟩ a two32_val.1 haFin hmulFin
  rw [two32_val.2, ha_dyad] at hround
  have hdyad : ((2 : ℚ) : ℝ) * (((q₀ : ℚ) * (2 : ℚ) ^ (k₀ - 23) : ℚ) : ℝ) =
      (((q₀ : Int) : ℝ)) * (2 : ℝ) ^ (k₀ - 22) := by
    push_cast
    rw [mul_left_comm, two_mul_zpow (by omega : 1 + (k₀ - 23) = k₀ - 22)]
  rw [hdyad, roundNearestEven_dyadic_exact Format.binary32 (q₀ : Int) (k₀ - 22)
    (by change q₀ < 2 ^ 24; omega) (by change -149 ≤ k₀ - 22; omega), ← hdyad, ← ha_dyad] at hround
  exact (Rat.cast_inj (α := ℝ)).mp (by push_cast; exact hround)

private theorem exp_two_x_sub_one_le {x : ℝ} (hxPos : 0 < x) (hx_lt8 : x < 1 / 8) :
    Real.exp (2 * x) - 1 ≤ 3 / 10 := by
  set t : ℝ := 2 * x
  have htPos : 0 < t := mul_pos zero_lt_two hxPos
  have htLe : t ≤ 1 / 4 :=
    le_trans (mul_le_mul_of_nonneg_left hx_lt8.le zero_le_two) (by norm_num)
  have h1 := Real.exp_bound
    (show |t| ≤ 1 by rw [abs_of_pos htPos]; exact le_trans htLe (by norm_num))
    (by decide : 0 < 3)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h1
  have hfac0 : Nat.factorial 0 = 1 := rfl
  have hfac1 : Nat.factorial 1 = 1 := rfl
  have hfac2 : Nat.factorial 2 = 2 := rfl
  have hfac3 : Nat.factorial 3 = 6 := rfl
  have hs3 : ((Nat.succ 3 : ℕ) : ℝ) = 4 := by norm_num
  rw [hfac0, hfac1, hfac2, hfac3] at h1
  have h2 := le_add_of_abs_sub h1
  rw [abs_of_pos htPos, zero_add, pow_zero, pow_one, Nat.cast_one, div_one, div_one, hs3] at h2
  push_cast at h2
  have ht2 : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ htPos.le htLe 2
  have ht3 : t ^ 3 ≤ (1 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ htPos.le htLe 3
  have hsum : 1 + t + t ^ 2 / (2 : ℝ) + t ^ 3 * (4 / (6 * 3 : ℝ)) ≤ 1 + 3 / 10 := by
    have ha : t ^ 2 / (2 : ℝ) ≤ (1 / 4 : ℝ) ^ 2 / 2 :=
      div_le_div_of_nonneg_right ht2 zero_le_two
    have hb : t ^ 3 * (4 / (6 * 3 : ℝ)) ≤ (1 / 4 : ℝ) ^ 3 * (4 / (6 * 3)) :=
      mul_le_mul_of_nonneg_right ht3 (by norm_num)
    exact le_trans (add_le_add (add_le_add (add_le_add_right htLe 1) ha) hb) (by norm_num)
  exact sub_le_iff_le_add'.mpr (le_trans h2 hsum)

private theorem tanhMagnitude_small_branch (a : Binary32) (haFin : a.Finite)
    (haPos : 0 < numerical32 a) (hx_lt8_q : numerical32 a < 1 / 8) :
    let rWord := (Conversion.widen a).mul ⟨0x4000000000000000⟩
    let uWord := rWord.mul (Portable.expm1Series rWord)
    let res := Conversion.narrow (uWord.div ((Binary64.mk 0x4000000000000000).add uWord))
    res.Finite ∧
      0 ≤ numerical32 res ∧
      numerical32 res ≤ 1 ∧
      |(numerical32 res : ℝ) - realTanh (numerical32 a : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (realTanh (numerical32 a : ℝ)) ∧
      ulp Format.binary32 (realTanh (numerical32 a : ℝ)) ≤
        ulp Format.binary32 (numerical32 res : ℝ) ∧
      |(numerical32 res : ℝ) - realTanh (numerical32 a : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (numerical32 res : ℝ) := by
  dsimp only
  set x : ℝ := (numerical32 a : ℝ)
  have hxPos : 0 < x := Rat.cast_pos.mpr haPos
  have hx_lt8 : x < 1 / 8 := by simpa [x] using (Rat.cast_lt (K := ℝ)).mpr hx_lt8_q
  have htPos : 0 < realTanh x := by
    have h0 : realTanh 0 = 0 := by unfold realTanh; simp only [neg_zero, sub_self, zero_div]
    exact h0 ▸ realTanh_strictMono hxPos
  have hdecomp := PortableLnError.widen_pos_decomp a haFin haPos
  dsimp only at hdecomp
  obtain ⟨he_lo, he_hi, q₀, hq_lo, hq_hi, hmant0_val, hval_eq⟩ := hdecomp
  set k₀ : Int := ((((Conversion.widen a).bits >>> 52 &&& 0x7ff : UInt64).toNat : Int) - 1023)
  have ha_dyad : numerical32 a = (q₀ : ℚ) * (2 : ℚ) ^ (k₀ - 23) := by
    rw [hval_eq, hmant0_val, mul_assoc,
      two_zpow_q_mul_eq (a := -23) (b := k₀) (c := k₀ - 23) (by omega)]
  have hwideFin : (Conversion.widen a).Finite := Conversion.widen_finite a haFin
  have hwideVal : numerical64 (Conversion.widen a) = numerical32 a := numerical_widen_exact a haFin
  set rWord := (Conversion.widen a).mul ⟨0x4000000000000000⟩
  have hrBound_q : |numerical64 (Conversion.widen a) *
      numerical64 (⟨0x4000000000000000⟩ : Binary64)| ≤ 65536 := by
    rw [hwideVal, two64_val, abs_of_pos (mul_pos haPos zero_lt_two)]
    exact le_trans (mul_le_mul_of_nonneg_right hx_lt8_q.le zero_le_two) (by norm_num)
  have hrFin : rWord.Finite :=
    (binary64_mul_finite_error (Conversion.widen a) ⟨0x4000000000000000⟩
      hwideFin two64_fin hrBound_q).1
  have hrVal : (numerical64 rWord : ℝ) = 2 * x := by
    have hround := binary64_mul_roundNearestEven (Conversion.widen a) ⟨0x4000000000000000⟩
      hwideFin two64_fin hrFin
    rw [hwideVal, two64_val, ha_dyad] at hround
    have hdyad : (((q₀ : ℚ) * (2 : ℚ) ^ (k₀ - 23) : ℚ) : ℝ) * ((2 : ℚ) : ℝ) =
        (((q₀ : Int) : ℝ)) * (2 : ℝ) ^ (k₀ - 22) := by
      push_cast
      rw [mul_assoc, mul_comm _ (2 : ℝ), two_mul_zpow (by omega : 1 + (k₀ - 23) = k₀ - 22)]
    rw [hdyad, roundNearestEven_dyadic_exact Format.binary64 (q₀ : Int) (k₀ - 22)
      (by change q₀ < 2 ^ 53; omega) (by change -1074 ≤ k₀ - 22; omega), ← hdyad, ← ha_dyad]
      at hround
    rw [hround]; push_cast; exact mul_comm x 2
  have hx_ge_min : (2 : ℝ) ^ (-149 : Int) ≤ x := by
    have h1 : (2 : ℚ) ^ (-149 : Int) ≤ numerical32 a := by
      rw [ha_dyad]
      have hq1 : (2 : ℚ) ^ (23 : Nat) ≤ (q₀ : ℚ) := by exact_mod_cast hq_lo
      have hpow : (2 : ℚ) ^ (-172 : Int) ≤ (2 : ℚ) ^ (k₀ - 23) := two_zpow_q_le (by omega)
      rw [← two_zpow_q_mul_eq (show (23 : Int) + -172 = -149 by rfl), zpow_ofNat]
      exact mul_le_mul hq1 hpow (two_zpow_q_pos _).le (Nat.cast_nonneg _)
    simpa [x] using (Rat.cast_le (K := ℝ)).mpr h1
  have h2x_pos : 0 < 2 * x := mul_pos zero_lt_two hxPos
  have h2x_le : 2 * x ≤ 1 / 4 :=
    le_trans (mul_le_mul_of_nonneg_left hx_lt8.le zero_le_two) (by norm_num)
  have hser := expm1Series_error rWord hrFin (hrVal ▸ h2x_pos) (hrVal ▸ h2x_le)
  rw [hrVal] at hser
  set sWord := Portable.expm1Series rWord
  set U : ℝ := Real.exp (2 * x) - 1
  have hU_ge : 2 * x ≤ U := le_sub_iff_add_le.mpr (add_comm 1 (2 * x) ▸ Real.add_one_le_exp (2 * x))
  have hU_pos : 0 < U := lt_of_lt_of_le h2x_pos hU_ge
  have hU_ub : U ≤ 3 / 10 := exp_two_x_sub_one_le hxPos hx_lt8
  have hprod_ge : (2 : ℝ) ^ (-150 : Int) ≤ 2 * x * (numerical64 sWord : ℝ) := by
    have h1 := mul_le_of_rel_err hser.2
    have h2x_ge : 2 * (2 : ℝ) ^ (-149 : Int) ≤ U :=
      le_trans (mul_le_mul_of_nonneg_left hx_ge_min zero_le_two) hU_ge
    have hhalf : (2 : ℝ) ^ (-150 : Int) ≤ (1 / 2) * (2 * (2 : ℝ) ^ (-149 : Int)) := by
      rw [← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
      exact two_zpow_le (by decide)
    exact le_trans hhalf (le_trans (mul_le_mul (two_zpow_sub_ge_half (by decide : (-44 : Int) ≤ -1))
      h2x_ge (mul_nonneg zero_le_two (two_zpow_nonneg _))
      (sub_nonneg.mpr (two_zpow_le_one (by decide)))) h1)
  have hprod_pos : 0 < 2 * x * (numerical64 sWord : ℝ) :=
    lt_of_lt_of_le (two_zpow_pos (-150)) hprod_ge
  have hprod_ub : 2 * x * (numerical64 sWord : ℝ) ≤ 1 / 2 := by
    have h1 := le_mul_of_rel_err hser.2
    have h2 : (1 + (2 : ℝ) ^ (-44 : Int)) * U ≤ 1 / 2 := by
      have ha : (1 : ℝ) + (2 : ℝ) ^ (-44 : Int) ≤ 1 + 1 / 4 :=
        add_le_add_right (le_trans (two_zpow_le (by decide : (-44 : Int) ≤ -2))
          (by norm_num : (2 : ℝ) ^ (-2 : Int) ≤ 1 / 4)) 1
      exact le_trans (mul_le_mul ha hU_ub hU_pos.le (by norm_num)) (by norm_num)
    exact le_trans h1 h2
  set uWord := rWord.mul sWord
  have huBound_q : |numerical64 rWord * numerical64 sWord| ≤ 65536 :=
    rat_abs_le_65536 (by rw [Rat.cast_mul, hrVal])
      (by rw [abs_of_pos hprod_pos]; exact le_trans hprod_ub (by norm_num))
  have huFin : uWord.Finite :=
    (binary64_mul_finite_error rWord sWord hrFin hser.1 huBound_q).1
  have huRound := binary64_mul_roundNearestEven rWord sWord hrFin hser.1 huFin
  rw [hrVal] at huRound
  have huMulErr : |(numerical64 uWord : ℝ) - 2 * x * (numerical64 sWord : ℝ)| ≤
      (2 : ℝ) ^ (-53 : Int) * (2 * x * (numerical64 sWord : ℝ)) := by
    rw [huRound]
    have hge_min : (2 : ℝ) ^ (-1022 : Int) ≤ |2 * x * (numerical64 sWord : ℝ)| := by
      rw [abs_of_pos hprod_pos]
      exact le_trans (two_zpow_le (by decide)) hprod_ge
    have hrel := roundAt64_rel _ hge_min
    rwa [abs_of_pos hprod_pos] at hrel
  set u : ℝ := (numerical64 uWord : ℝ)
  have huErr : |u - U| ≤ (2 : ℝ) ^ (-43 : Int) * U := by
    have hprod_le_U := le_mul_of_rel_err hser.2
    have hu1 : |u - 2 * x * (numerical64 sWord : ℝ)| ≤
        ((2 : ℝ) ^ (-53 : Int) * (1 + (2 : ℝ) ^ (-44 : Int))) * U := by
      rw [mul_assoc ((2 : ℝ) ^ (-53 : Int))]
      exact le_trans huMulErr (mul_le_mul_of_nonneg_left hprod_le_U (two_zpow_nonneg (-53)))
    have hsum := abs_sub_le_two hu1 hser.2
    rw [← add_mul] at hsum
    have hcoeff : (2 : ℝ) ^ (-53 : Int) * (1 + (2 : ℝ) ^ (-44 : Int)) + (2 : ℝ) ^ (-44 : Int) ≤
        (2 : ℝ) ^ (-43 : Int) := by
      have h1 : (1 : ℝ) + (2 : ℝ) ^ (-44 : Int) ≤ 2 := by
        have h := add_le_add_right (two_zpow_le_one (by decide : (-44 : Int) ≤ 0)) 1
        rwa [one_add_one_eq_two] at h
      have h2 : (2 : ℝ) ^ (-53 : Int) * (1 + (2 : ℝ) ^ (-44 : Int)) ≤ (2 : ℝ) ^ (-44 : Int) := by
        have hm := mul_le_mul_of_nonneg_left h1 (two_zpow_nonneg (-53))
        rw [mul_comm _ (2 : ℝ), two_mul_zpow (show (1 : Int) + -53 = -52 by rfl)] at hm
        exact le_trans hm (two_zpow_le (by decide))
      rw [← two_zpow_add_self (show (-44 : Int) + 1 = -43 by rfl)]
      exact add_le_add_left h2 _
    exact le_trans hsum (mul_le_mul_of_nonneg_right hcoeff hU_pos.le)
  have huGe : (2 : ℝ) ^ (-151 : Int) ≤ u := by
    have h1 := mul_le_of_rel_err huMulErr
    rw [← half_mul_zpow (show (-1 : Int) + -150 = -151 by rfl)]
    exact le_trans (mul_le_mul (two_zpow_sub_ge_half (by decide : (-53 : Int) ≤ -1)) hprod_ge
      (two_zpow_nonneg _) (sub_nonneg.mpr (two_zpow_le_one (by decide)))) h1
  have hu_gt0 : 0 < u := lt_of_lt_of_le (two_zpow_pos (-151)) huGe
  have huUb : u ≤ 1 := by
    have h1 := le_mul_of_rel_err huErr
    have h2 : (1 + (2 : ℝ) ^ (-43 : Int)) * U ≤ 1 :=
      le_trans (mul_le_mul
        (add_le_add_right (two_zpow_le_one (by decide)) 1) hU_ub hU_pos.le (by norm_num))
        (by norm_num)
    exact le_trans h1 h2
  have hden := add_const64_rel_err ⟨0x4000000000000000⟩ uWord 2 two64_fin huFin
    (by rw [two64_val]; push_cast; rfl) roundNearestEven64_two one_le_two hu_gt0
    (le_trans (add_le_add_right huUb 2) (by norm_num))
  set denWord := (Binary64.mk 0x4000000000000000).add uWord
  set d : ℝ := (numerical64 denWord : ℝ)
  have huNorm : (2 : ℝ) ^ (-200 : Int) ≤ u := le_trans (two_zpow_le (by decide)) huGe
  have hratio := unit_ratio_bounds uWord denWord u d huFin hden.1 rfl rfl hu_gt0.le
    (le_trans huUb (le_trans one_le_two hden.2.1))
    (le_trans (by norm_num) hden.2.1) hden.2.2.1 (Or.inr huNorm)
  set qWord := uWord.div denWord
  have h2u_pos : 0 < 2 + u := add_pos zero_lt_two hu_gt0
  have h2U_pos : 0 < 2 + U := add_pos zero_lt_two hU_pos
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_two hden.2.1
  have h1 : |u / (2 + u) - realTanh x| ≤ (2 : ℝ) ^ (-43 : Int) * realTanh x := by
    rw [realTanh_eq_expm1 x]
    have hdiff : u / (2 + u) - U / (2 + U) = 2 * (u - U) / ((2 + u) * (2 + U)) := by
      rw [div_sub_div _ _ (ne_of_gt h2u_pos) (ne_of_gt h2U_pos)]
      congr 1; ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (mul_pos h2u_pos h2U_pos)]
    have hden_ge : 2 * (2 + U) ≤ (2 + u) * (2 + U) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hu_gt0.le) h2U_pos.le
    have ha := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left huErr zero_le_two) (mul_pos h2u_pos h2U_pos).le
    have hb := div_le_div_of_nonneg_left
      (mul_nonneg zero_le_two (mul_nonneg (two_zpow_nonneg (-43)) hU_pos.le))
      (mul_pos zero_lt_two h2U_pos) hden_ge
    rw [mul_div_mul_left _ _ two_ne_zero] at hb
    rw [← mul_div_assoc]
    exact le_trans ha hb
  have h2 := div_denom_rel_err hu_gt0 h2u_pos hd_pos hden.2.2.2
  have hrel_q : |(numerical64 qWord : ℝ) - realTanh x| ≤ (2 : ℝ) ^ (-42 : Int) * realTanh x :=
    compose_rel_pow2 (k := 43) (by decide) (by decide) htPos hratio.2.2.2 h2 h1
  exact narrow_unit_rel_to_ulp qWord (realTanh x) (-42) (-14)
    hratio.1 hratio.2.1 hratio.2.2.1 htPos hrel_q (by decide) (by decide)

private theorem tanhMagnitude_medium_branch (a : Binary32) (haFin : a.Finite)
    (hx_ge8_q : 1 / 8 ≤ numerical32 a) (hx_lt10_q : numerical32 a < 10) :
    let eWord := Portable.expWide ((Binary32.mk 0x40000000).mul a).negate
    let res := Conversion.narrow
      (((Binary64.mk 0x3ff0000000000000).sub eWord).div
        ((Binary64.mk 0x3ff0000000000000).add eWord))
    res.Finite ∧
      0 ≤ numerical32 res ∧
      numerical32 res ≤ 1 ∧
      |(numerical32 res : ℝ) - realTanh (numerical32 a : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (realTanh (numerical32 a : ℝ)) ∧
      ulp Format.binary32 (realTanh (numerical32 a : ℝ)) ≤
        ulp Format.binary32 (numerical32 res : ℝ) ∧
      |(numerical32 res : ℝ) - realTanh (numerical32 a : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (numerical32 res : ℝ) := by
  dsimp only
  set x : ℝ := (numerical32 a : ℝ)
  have hx_ge8 : (1 / 8 : ℝ) ≤ x := by simpa [x] using (Rat.cast_le (K := ℝ)).mpr hx_ge8_q
  have hxPos : 0 < x := lt_of_lt_of_le (by norm_num) hx_ge8
  have htPos : 0 < realTanh x := by
    have h0 : realTanh 0 = 0 := by unfold realTanh; simp only [neg_zero, sub_self, zero_div]
    exact h0 ▸ realTanh_strictMono hxPos
  have h2x := binary32_mul_two_exact_normal a haFin hx_ge8_q hx_lt10_q
  set twoX := (Binary32.mk 0x40000000).mul a
  have hnegFin : twoX.negate.Finite := negate32_finite twoX h2x.1
  have hnegVal : numerical32 twoX.negate = -(2 * numerical32 a) := by
    rw [numerical32_negate twoX h2x.1, h2x.2]
  have hnegVal_r : (numerical32 twoX.negate : ℝ) = -(2 * x) := by
    rw [hnegVal, Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat]
  have he := expWide_rel_error twoX.negate hnegFin
    (by rw [hnegVal]
        exact lt_trans (by norm_num : (-104 : ℚ) < -(2 * 10))
          (neg_lt_neg (mul_lt_mul_of_pos_left hx_lt10_q zero_lt_two)))
    (by rw [hnegVal]
        have haPos_q : (0 : ℚ) < numerical32 a := lt_of_lt_of_le (by norm_num) hx_ge8_q
        exact lt_trans (neg_lt_zero.mpr (mul_pos zero_lt_two haPos_q)) (by norm_num))
  rw [hnegVal_r] at he
  set eWord := Portable.expWide twoX.negate
  set e : ℝ := (numerical64 eWord : ℝ)
  set E : ℝ := Real.exp (-(2 * x))
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_le : E ≤ 78 / 100 := by
    have h2x_ge : (1 / 4 : ℝ) ≤ 2 * x :=
      le_trans (by norm_num : (1 / 4 : ℝ) ≤ 2 * (1 / 8))
        (mul_le_mul_of_nonneg_left hx_ge8 zero_le_two)
    have h1 : E ≤ Real.exp (-(1 / 4 : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg h2x_ge)
    have h2 : (493 / 384 : ℝ) ≤ Real.exp (1 / 4) := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
      norm_num at hs
      exact hs
    exact le_trans h1 (Real.exp_neg (1 / 4) ▸
      le_trans (inv_anti₀ (by norm_num) h2) (by norm_num))
  have hePos : 0 < e :=
    lt_of_lt_of_le (mul_pos (lt_of_lt_of_le half_pos_r (two_zpow_sub_ge_half (by decide))) hE_pos)
      (mul_le_of_rel_err he.2)
  have heLe : e ≤ 79 / 100 := by
    have h1 := le_mul_of_rel_err he.2
    have h2 : (1 : ℝ) + (2 : ℝ) ^ (-41 : Int) ≤ 79 / 78 :=
      le_trans (add_le_add_right (two_zpow_le_128th (by decide)) 1) (by norm_num)
    exact le_trans h1 (le_trans (mul_le_mul h2 hE_le hE_pos.le (by norm_num)) (by norm_num))
  have h1me_lo : (21 / 100 : ℝ) ≤ 1 - e :=
    le_trans (by norm_num : (21 / 100 : ℝ) ≤ 1 - 79 / 100) (sub_le_sub_left heLe 1)
  have h1me_pos : 0 < 1 - e := lt_of_lt_of_le (by norm_num) h1me_lo
  set numWord := (Binary64.mk 0x3ff0000000000000).sub eWord
  set denWord := (Binary64.mk 0x3ff0000000000000).add eWord
  have hsubBound_r : |(1 : ℝ) - e| ≤ 1 := by
    rw [abs_of_pos h1me_pos]; exact sub_le_self 1 hePos.le
  have hsubBound_q : |numerical64 (⟨0x3ff0000000000000⟩ : Binary64) - numerical64 eWord| ≤
      65536 :=
    rat_abs_le_65536 (by rw [Rat.cast_sub, one64_val, Rat.cast_one])
      (le_trans hsubBound_r (by norm_num))
  have hnumFin : numWord.Finite :=
    (binary64_sub_finite_error ⟨0x3ff0000000000000⟩ eWord one64_fin he.1 hsubBound_q).1
  have hnumRound := binary64_sub_roundNearestEven ⟨0x3ff0000000000000⟩ eWord
    one64_fin he.1 hnumFin
  rw [one64_val, Rat.cast_one] at hnumRound
  change (numerical64 numWord : ℝ) = roundNearestEven Format.binary64 (1 - e) at hnumRound
  have hnumErr : |(numerical64 numWord : ℝ) - (1 - e)| ≤ (2 : ℝ) ^ (-53 : Int) * (1 - e) := by
    rw [hnumRound]
    have hge_min : (2 : ℝ) ^ (-1022 : Int) ≤ |1 - e| := by
      rw [abs_of_pos h1me_pos]
      exact le_trans (le_trans (two_zpow_le (by decide : (-1022 : Int) ≤ -3)) (by norm_num)) h1me_lo
    have hrel := roundAt64_rel (1 - e) hge_min
    rwa [abs_of_pos h1me_pos] at hrel
  have hden := add_const64_rel_err ⟨0x3ff0000000000000⟩ eWord 1 one64_fin he.1
    (by rw [one64_val, Rat.cast_one]) roundNearestEven64_one le_rfl hePos
    (le_trans (add_le_add_right heLe 1) (by norm_num))
  set n : ℝ := (numerical64 numWord : ℝ)
  set d : ℝ := (numerical64 denWord : ℝ)
  have hnLo : (1 / 5 : ℝ) ≤ n := by
    have h1 := mul_le_of_rel_err hnumErr
    have h2 : (1 / 5 : ℝ) ≤ (1 - (2 : ℝ) ^ (-53 : Int)) * (1 - e) :=
      le_trans (by norm_num : (1 / 5 : ℝ) ≤ (1 - 1 / 128) * (21 / 100))
        (mul_le_mul (sub_le_sub_left (le_trans (two_zpow_le (by decide : (-53 : Int) ≤ -7))
          (by norm_num)) 1) h1me_lo (by norm_num)
          (sub_nonneg.mpr (two_zpow_le_one (by decide))))
    exact le_trans h2 h1
  have hnLe1 : n ≤ 1 := by
    rw [show n = roundNearestEven Format.binary64 (1 - e) from hnumRound]
    have h := roundNearestEven_mono Format.binary64 (sub_le_self 1 hePos.le)
    rwa [roundNearestEven64_one] at h
  have hnNorm : (2 : ℝ) ^ (-200 : Int) ≤ n :=
    le_trans (le_trans (two_zpow_le (by decide : (-200 : Int) ≤ -3)) (by norm_num)) hnLo
  have hratio := unit_ratio_bounds numWord denWord n d hnumFin hden.1 rfl rfl
    (le_trans (by norm_num) hnLo) (le_trans hnLe1 hden.2.1)
    (le_trans (by norm_num) hden.2.1) hden.2.2.1 (Or.inr hnNorm)
  set qWord := numWord.div denWord
  have h1e_pos : 0 < 1 + e := add_pos zero_lt_one hePos
  have h1E_pos : 0 < 1 + E := add_pos zero_lt_one hE_pos
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hden.2.1
  have h1 : |(1 - e) / (1 + e) - realTanh x| ≤
      (71 / 10) * (2 : ℝ) ^ (-41 : Int) * realTanh x := by
    rw [realTanh_eq_neg_exp x]
    have hdiff : (1 - e) / (1 + e) - (1 - E) / (1 + E) =
        2 * (E - e) / ((1 + e) * (1 + E)) := by
      rw [div_sub_div _ _ (ne_of_gt h1e_pos) (ne_of_gt h1E_pos)]
      congr 1; ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos zero_lt_two, abs_sub_comm,
      abs_of_pos (mul_pos h1e_pos h1E_pos)]
    have hfactor : 2 * E / (1 + e) ≤ (71 / 10) * (1 - E) := by
      have ha : 2 * E / (1 + e) ≤ 2 * E := by
        have hd := div_le_div_of_nonneg_left (mul_nonneg zero_le_two hE_pos.le)
          zero_lt_one (le_add_of_nonneg_right hePos.le)
        rwa [div_one] at hd
      have hb : 2 * E ≤ (71 / 10) * (1 - E) := by
        have h91 : (91 / 10 : ℝ) * E ≤ 71 / 10 :=
          le_trans (mul_le_mul_of_nonneg_left hE_le (by norm_num)) (by norm_num)
        rw [mul_sub, mul_one, le_sub_iff_add_le, ← add_mul]
        exact le_trans (by rw [show (2 : ℝ) + 71 / 10 = 91 / 10 by norm_num]; exact h91) le_rfl
      exact le_trans ha hb
    have hstep1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left he.2 zero_le_two) (mul_pos h1e_pos h1E_pos).le
    have hrew : 2 * ((2 : ℝ) ^ (-41 : Int) * E) / ((1 + e) * (1 + E)) =
        (2 : ℝ) ^ (-41 : Int) * (2 * E / (1 + e)) / (1 + E) := by
      rw [mul_left_comm (2 : ℝ), ← div_div, mul_div_assoc]
    have hstep2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hfactor (two_zpow_nonneg (-41))) h1E_pos.le
    have hrew2 : (2 : ℝ) ^ (-41 : Int) * ((71 / 10 : ℝ) * (1 - E)) / (1 + E) =
        (71 / 10 : ℝ) * (2 : ℝ) ^ (-41 : Int) * ((1 - E) / (1 + E)) := by ring
    rw [hrew2] at hstep2
    exact le_trans (hrew ▸ hstep1) hstep2
  have h2 : |n / d - (1 - e) / (1 + e)| ≤ (2 : ℝ) ^ (-51 : Int) * ((1 - e) / (1 + e)) := by
    have hd_ge : (1 / 2 : ℝ) * (1 + e) ≤ d :=
      le_trans (mul_le_mul_of_nonneg_right (two_zpow_sub_ge_half (by decide : (-53 : Int) ≤ -1))
        h1e_pos.le) (mul_le_of_rel_err hden.2.2.2)
    have ha_part : |n / d - (1 - e) / d| ≤ (2 : ℝ) ^ (-52 : Int) * ((1 - e) / (1 + e)) := by
      rw [← sub_div, abs_div, abs_of_pos hd_pos]
      have hs1 := div_le_div_of_nonneg_right hnumErr hd_pos.le
      have hs2 := div_le_div_of_nonneg_left
        (mul_nonneg (two_zpow_nonneg (-53)) h1me_pos.le) (mul_pos half_pos_r h1e_pos) hd_ge
      have heq : (2 : ℝ) ^ (-53 : Int) * (1 - e) / ((1 / 2 : ℝ) * (1 + e)) =
          (2 : ℝ) ^ (-52 : Int) * ((1 - e) / (1 + e)) := by
        rw [← mul_div_assoc ((2 : ℝ) ^ (-52 : Int)),
          div_eq_div_iff (ne_of_gt (mul_pos half_pos_r h1e_pos)) (ne_of_gt h1e_pos)]
        have h2eq : (2 : ℝ) ^ (-52 : Int) * (1 / 2 : ℝ) = (2 : ℝ) ^ (-53 : Int) :=
          zpow_mul_half (show (-52 : Int) + -1 = -53 by rfl)
        rw [← h2eq]
        ring
      exact le_trans hs1 (heq ▸ hs2)
    have hb_part := div_denom_rel_err h1me_pos h1e_pos hd_pos hden.2.2.2
    have hsum := abs_sub_le_two ha_part hb_part
    rwa [← add_mul, two_zpow_add_self (show (-52 : Int) + 1 = -51 by rfl)] at hsum
  have hrel_q : |(numerical64 qWord : ℝ) - realTanh x| ≤ (2 : ℝ) ^ (-38 : Int) * realTanh x := by
    apply compose_three_rel_err htPos (two_zpow_nonneg _) (two_zpow_nonneg _) hratio.2.2.2 h2 h1
    set δ₁ : ℝ := (71 / 10 : ℝ) * (2 : ℝ) ^ (-41 : Int)
    have hδ₁_le1 : δ₁ ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right (by norm_num : (71 / 10 : ℝ) ≤ 8) (two_zpow_nonneg _))
        (by rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : Int) by norm_num, two_zpow_mul_eq rfl]
            exact two_zpow_le_one (by decide))
    have h1a : (1 : ℝ) + (2 : ℝ) ^ (-51 : Int) ≤ 2 := by
      have h := add_le_add_right (two_zpow_le_one (by decide : (-51 : Int) ≤ 0)) 1
      rwa [one_add_one_eq_two] at h
    have h1b : (1 : ℝ) + δ₁ ≤ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num]; exact add_le_add_right hδ₁_le1 1
    have hprod : (1 + (2 : ℝ) ^ (-51 : Int)) * (1 + δ₁) ≤ 4 :=
      le_trans (mul_le_mul h1a h1b (add_nonneg zero_le_one
        (mul_nonneg (by norm_num) (two_zpow_nonneg _))) zero_le_two) (by norm_num)
    have ht1 : (2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-51 : Int)) * (1 + δ₁)) ≤
        (2 : ℝ) ^ (-51 : Int) := by
      have hm := mul_le_mul_of_nonneg_left hprod (two_zpow_nonneg (-53))
      have h4 : (2 : ℝ) ^ (-53 : Int) * 4 = (2 : ℝ) ^ (-51 : Int) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : Int) by norm_num,
          two_zpow_mul_eq (show (-53 : Int) + 2 = -51 by rfl)]
      exact h4 ▸ hm
    have ht2 : (2 : ℝ) ^ (-51 : Int) * (1 + δ₁) ≤ (2 : ℝ) ^ (-50 : Int) := by
      have hm := mul_le_mul_of_nonneg_left h1b (two_zpow_nonneg (-51))
      rwa [mul_comm _ (2 : ℝ), two_mul_zpow (show (1 : Int) + -51 = -50 by rfl)] at hm
    have h12 : (2 : ℝ) ^ (-53 : Int) * ((1 + (2 : ℝ) ^ (-51 : Int)) * (1 + δ₁)) +
        (2 : ℝ) ^ (-51 : Int) * (1 + δ₁) ≤ (9 / 10 : ℝ) * (2 : ℝ) ^ (-41 : Int) := by
      have ha : (2 : ℝ) ^ (-51 : Int) + (2 : ℝ) ^ (-50 : Int) ≤ (2 : ℝ) ^ (-49 : Int) := by
        rw [← two_zpow_add_self (show (-50 : Int) + 1 = -49 by rfl)]
        exact add_le_add_left (two_zpow_le (by decide)) _
      have hb : (2 : ℝ) ^ (-49 : Int) ≤ (9 / 10 : ℝ) * (2 : ℝ) ^ (-41 : Int) := by
        have hhalf : (2 : ℝ) ^ (-42 : Int) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-41 : Int) :=
          (half_mul_zpow (show (-1 : Int) + -41 = -42 by rfl)).symm
        exact le_trans (two_zpow_le (by decide : (-49 : Int) ≤ -42))
          (hhalf ▸ mul_le_mul_of_nonneg_right (by norm_num) (two_zpow_nonneg _))
      exact le_trans (add_le_add ht1 ht2) (le_trans ha hb)
    have htot := add_le_add_left h12 δ₁
    have heq : (9 / 10 : ℝ) * (2 : ℝ) ^ (-41 : Int) + (71 / 10 : ℝ) * (2 : ℝ) ^ (-41 : Int) =
        (2 : ℝ) ^ (-38 : Int) := by
      rw [← add_mul, show (9 / 10 : ℝ) + 71 / 10 = (2 : ℝ) ^ (3 : Int) by norm_num,
        two_zpow_mul_eq (show (3 : Int) + -41 = -38 by rfl)]
    exact heq ▸ htot
  exact narrow_unit_rel_to_ulp qWord (realTanh x) (-38) (-14)
    hratio.1 hratio.2.1 hratio.2.2.1 htPos hrel_q (by decide) (by decide)

private theorem tanhMagnitude_error (a : Binary32) (haFin : a.Finite)
    (haPos : 0 < numerical32 a) :
    (Portable.tanhMagnitude a).Finite ∧
      0 ≤ numerical32 (Portable.tanhMagnitude a) ∧
      numerical32 (Portable.tanhMagnitude a) ≤ 1 ∧
      |(numerical32 (Portable.tanhMagnitude a) : ℝ) - realTanh (numerical32 a : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (realTanh (numerical32 a : ℝ)) ∧
      ulp Format.binary32 (realTanh (numerical32 a : ℝ)) ≤
        ulp Format.binary32 (numerical32 (Portable.tanhMagnitude a) : ℝ) ∧
      |(numerical32 (Portable.tanhMagnitude a) : ℝ) - realTanh (numerical32 a : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (numerical32 (Portable.tanhMagnitude a) : ℝ) := by
  set x : ℝ := (numerical32 a : ℝ)
  have hxPos : 0 < x := Rat.cast_pos.mpr haPos
  have htPos : 0 < realTanh x := by
    have h0 : realTanh 0 = 0 := by unfold realTanh; simp only [neg_zero, sub_self, zero_div]
    exact h0 ▸ realTanh_strictMono hxPos
  have htLt1 : realTanh x < 1 := (realTanh_bounds x).2
  unfold Portable.tanhMagnitude
  by_cases hge10 : (!a.less ⟨0x41200000⟩) = true
  · rw [ite_eq_left hge10]
    have hx_ge10_q : 10 ≤ numerical32 a := by
      have hf : a.less ⟨0x41200000⟩ = false := eq_false_of_not_true hge10
      rw [numerical32_less a ⟨0x41200000⟩ haFin ten32_val.1,
        ten32_val.2, decide_eq_false_iff_not, not_lt] at hf
      exact hf
    have hx_ge10 : (10 : ℝ) ≤ x := by simpa [x] using (Rat.cast_le (K := ℝ)).mpr hx_ge10_q
    have hexp_lt : Real.exp (-(2 * x)) < (2 : ℝ) ^ (-28 : Int) :=
      exp_lt_two_zpow_of_le (by norm_num)
        (le_trans (neg_le_neg (le_trans (by norm_num : (20 : ℝ) ≤ 2 * 10)
          (mul_le_mul_of_nonneg_left hx_ge10 zero_le_two))) (by norm_num))
    have hdiff_lt : 1 - realTanh x < (2 : ℝ) ^ (-25 : Int) := by
      rw [realTanh_eq_neg_exp]
      have hden : (1 : ℝ) < 1 + Real.exp (-(2 * x)) := lt_add_of_pos_right 1 (Real.exp_pos _)
      have hsub : 1 - (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) =
          2 * Real.exp (-(2 * x)) / (1 + Real.exp (-(2 * x))) := by
        rw [one_sub_div (ne_of_gt (lt_trans zero_lt_one hden)),
          show 1 + Real.exp (-(2 * x)) - (1 - Real.exp (-(2 * x))) =
            2 * Real.exp (-(2 * x)) by ring]
      rw [hsub]
      have ha := div_one (2 * Real.exp (-(2 * x))) ▸
        div_lt_div_of_pos_left (mul_pos zero_lt_two (Real.exp_pos _)) zero_lt_one hden
      have hb := mul_lt_mul_of_pos_left hexp_lt zero_lt_two
      rw [two_mul_zpow (show (1 : Int) + -28 = -27 by rfl)] at hb
      exact lt_of_lt_of_le (lt_trans ha hb) (two_zpow_le (by decide))
    exact sat_one_error (realTanh x) (-14) htPos htLt1 hdiff_lt
  · rw [ite_eq_right hge10]
    have hx_lt10_q : numerical32 a < 10 := by
      have ht : a.less ⟨0x41200000⟩ = true := by
        cases h : a.less ⟨0x41200000⟩
        · exact absurd (by simp [h]) hge10
        · rfl
      rw [numerical32_less a ⟨0x41200000⟩ haFin ten32_val.1, ten32_val.2, decide_eq_true_eq] at ht
      exact ht
    by_cases hlt8 : a.less ⟨0x3e000000⟩ = true
    · rw [ite_eq_left hlt8]
      have hx_lt8_q : numerical32 a < 1 / 8 := by
        rw [numerical32_less a ⟨0x3e000000⟩ haFin eighth32_val.1, eighth32_val.2,
          decide_eq_true_eq] at hlt8
        exact hlt8
      exact tanhMagnitude_small_branch a haFin haPos hx_lt8_q
    · rw [ite_eq_right hlt8]
      have hx_ge8_q : 1 / 8 ≤ numerical32 a := by
        have hf : a.less ⟨0x3e000000⟩ = false := Bool.eq_false_iff.mpr hlt8
        rw [numerical32_less a ⟨0x3e000000⟩ haFin eighth32_val.1, eighth32_val.2,
          decide_eq_false_iff_not, not_lt] at hf
        exact hf
      exact tanhMagnitude_medium_branch a haFin hx_ge8_q hx_lt10_q

theorem tanh_zero : Portable.tanh .zero = .zero := by decide

theorem tanh_error (value : Binary32) (finite : value.Finite) :
    (Portable.tanh value).Finite ∧
      -1 ≤ numerical32 (Portable.tanh value) ∧
      numerical32 (Portable.tanh value) ≤ 1 ∧
      |(numerical32 (Portable.tanh value) : ℝ) - realTanh (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (realTanh (numerical32 value : ℝ)) ∧
      ulp Format.binary32 (realTanh (numerical32 value : ℝ)) ≤
        ulp Format.binary32 (numerical32 (Portable.tanh value) : ℝ) ∧
      |(numerical32 (Portable.tanh value) : ℝ) - realTanh (numerical32 value : ℝ)| ≤
        (1 / 2 + (2 : ℝ) ^ (-14 : Int)) *
          ulp Format.binary32 (numerical32 (Portable.tanh value) : ℝ) := by
  have hnan : value.isNaN = false := Binary32.finite_not_nan value finite
  unfold Portable.tanh
  simp only [hnan, Bool.false_eq_true, ↓reduceIte]
  by_cases hmag0 : value.magnitudeEq 0 = true
  · rw [ite_eq_left hmag0]
    have hmag_eq : value.magnitude = 0 := by
      rw [Binary32.magnitudeEq_exact] at hmag0
      exact beq_iff_eq.mp hmag0
    have hval0 : numerical32 value = 0 := by
      rw [numerical32_fieldUnits value finite, hmag_eq, fieldUnits_zero]
      simp only [Nat.cast_zero, mul_zero, zero_mul]
    have hreal0 : realTanh 0 = 0 := by unfold realTanh; simp only [neg_zero, sub_self, zero_div]
    have hnn : (0 : ℝ) ≤ (1 / 2 + (2 : ℝ) ^ (-14 : Int)) * ulp Format.binary32 (0 : ℝ) :=
      mul_nonneg (add_nonneg half_nonneg_r (two_zpow_nonneg _)) (ulp_pos _ _).le
    refine ⟨by decide, ?_, ?_, ?_, ?_, ?_⟩
    · rw [zero32_val]; exact neg_nonpos.mpr zero_le_one
    · rw [zero32_val]; exact zero_le_one
    · rw [zero32_val, hval0, Rat.cast_zero, hreal0, sub_self, abs_zero]; exact hnn
    · rw [zero32_val, hval0, Rat.cast_zero, hreal0]
    · rw [zero32_val, hval0, Rat.cast_zero, hreal0, sub_self, abs_zero]; exact hnn
  · rw [ite_eq_right hmag0]
    have hmag_ne : value.magnitude ≠ 0 := fun h =>
      hmag0 (by rw [Binary32.magnitudeEq_exact, h]; rfl)
    set a : Binary32 := ⟨value.bits &&& 0x7fffffff⟩
    have haFin : a.Finite := absWord32_finite value finite
    have haVal : numerical32 a = |numerical32 value| := numerical32_absWord value finite
    have hsign := negative_iff_neg_of_nonzero value finite hmag_ne
    have haPos : 0 < numerical32 a := by
      rw [haVal]
      cases hn : value.negative
      · exact (abs_of_pos (hsign.2 hn)).symm ▸ hsign.2 hn
      · exact (abs_of_neg (hsign.1 hn)).symm ▸ neg_pos.mpr (hsign.1 hn)
    have hmag_err := tanhMagnitude_error a haFin haPos
    set res := Portable.tanhMagnitude a
    cases hn : value.negative
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have ha_eq : numerical32 a = numerical32 value := by
        rw [haVal, abs_of_pos (hsign.2 hn)]
      rw [ha_eq] at hmag_err
      exact ⟨hmag_err.1, le_trans (neg_nonpos.mpr zero_le_one) hmag_err.2.1, hmag_err.2.2.1,
        hmag_err.2.2.2.1, hmag_err.2.2.2.2.1, hmag_err.2.2.2.2.2⟩
    · simp only [↓reduceIte]
      have ha_eq : numerical32 a = -numerical32 value := by
        rw [haVal, abs_of_neg (hsign.1 hn)]
      have ha_eq_r : (numerical32 a : ℝ) = -(numerical32 value : ℝ) := by
        rw [ha_eq, Rat.cast_neg]
      have hresNegFin : res.negate.Finite := negate32_finite res hmag_err.1
      have hresNegVal : numerical32 res.negate = -numerical32 res :=
        numerical32_negate res hmag_err.1
      have hresNegVal_r : (numerical32 res.negate : ℝ) = -(numerical32 res : ℝ) := by
        rw [hresNegVal, Rat.cast_neg]
      rw [ha_eq_r, realTanh_odd] at hmag_err
      have hsub : |-(numerical32 res : ℝ) - realTanh (numerical32 value : ℝ)| =
          |(numerical32 res : ℝ) - -realTanh (numerical32 value : ℝ)| := by
        rw [show -(numerical32 res : ℝ) - realTanh (numerical32 value : ℝ) =
          -((numerical32 res : ℝ) - -realTanh (numerical32 value : ℝ)) by ring, abs_neg]
      refine ⟨hresNegFin, hresNegVal ▸ neg_le_neg hmag_err.2.2.1,
        hresNegVal ▸ neg_nonpos.mpr hmag_err.2.1 |>.trans zero_le_one, ?_, ?_, ?_⟩
      · rw [hresNegVal_r, hsub]
        have h1 := hmag_err.2.2.2.1
        rwa [ulp_neg] at h1
      · rw [hresNegVal_r, ulp_neg]
        have h1 := hmag_err.2.2.2.2.1
        rwa [ulp_neg] at h1
      · rw [hresNegVal_r, ulp_neg, hsub]
        exact hmag_err.2.2.2.2.2

theorem tanh_finite (value : Binary32) (finite : value.Finite) :
    (Portable.tanh value).Finite :=
  (tanh_error value finite).1

theorem tanh_bounds (value : Binary32) (finite : value.Finite) :
    -1 ≤ numerical32 (Portable.tanh value) ∧ numerical32 (Portable.tanh value) ≤ 1 :=
  ⟨(tanh_error value finite).2.1, (tanh_error value finite).2.2.1⟩

theorem tanh_odd (value : Binary32) (finite : value.Finite) :
    numerical32 (Portable.tanh value.negate) = -numerical32 (Portable.tanh value) := by
  have hnegFin : value.negate.Finite := negate32_finite value finite
  have hnan : value.isNaN = false := Binary32.finite_not_nan value finite
  have hnan_neg : value.negate.isNaN = false := Binary32.finite_not_nan value.negate hnegFin
  unfold Portable.tanh
  simp only [hnan, hnan_neg, Bool.false_eq_true, ↓reduceIte]
  have hmeq_same : value.negate.magnitudeEq 0 = value.magnitudeEq 0 := by
    rw [Binary32.magnitudeEq_exact, Binary32.magnitudeEq_exact, negate32_magnitude]
  rw [hmeq_same]
  by_cases hmag0 : value.magnitudeEq 0 = true
  · rw [ite_eq_left hmag0, ite_eq_left hmag0, zero32_val, neg_zero]
  · rw [ite_eq_right hmag0, ite_eq_right hmag0]
    have hmag_word : (value.negate.bits &&& 0x7fffffff) = (value.bits &&& 0x7fffffff) :=
      UInt32.toNat.inj (negate32_magnitude value)
    rw [hmag_word]
    have hneg_flip : value.negate.negative = !value.negative := by
      have hlt := value.bits.toNat_lt
      apply Bool.eq_iff_iff.mpr
      rw [Binary32.negative_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        Binary32.negative_iff]
      unfold Binary32.Negative Binary32.negate
      simp only [UInt32.toNat_xor]
      change 2 ^ 31 ≤ value.bits.toNat ^^^ 2 ^ 31 ↔ ¬ 2 ^ 31 ≤ value.bits.toNat
      have hdiv : (value.bits.toNat ^^^ 2 ^ 31) / 2 ^ 31 = (value.bits.toNat / 2 ^ 31) ^^^ 1 := by
        rw [Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos 31)]
      have hlt2 : value.bits.toNat ^^^ 2 ^ 31 < 2 ^ 32 :=
        (value.bits ^^^ 0x80000000).toNat_lt
      have hcases : value.bits.toNat / 2 ^ 31 = 0 ∨ value.bits.toNat / 2 ^ 31 = 1 := by omega
      rcases hcases with h0 | h1
      · rw [h0] at hdiv
        simp only [Nat.zero_xor] at hdiv
        constructor <;> intro _ <;> omega
      · rw [h1] at hdiv
        simp only [Nat.xor_self] at hdiv
        constructor <;> intro _ <;> omega
    have hmag_ne : value.magnitude ≠ 0 := fun h =>
      hmag0 (by rw [Binary32.magnitudeEq_exact, h]; rfl)
    set a : Binary32 := ⟨value.bits &&& 0x7fffffff⟩
    have haFin : a.Finite := absWord32_finite value finite
    have haVal : numerical32 a = |numerical32 value| := numerical32_absWord value finite
    have hsign := negative_iff_neg_of_nonzero value finite hmag_ne
    have haPos : 0 < numerical32 a := by
      rw [haVal]
      cases hn : value.negative
      · exact (abs_of_pos (hsign.2 hn)).symm ▸ hsign.2 hn
      · exact (abs_of_neg (hsign.1 hn)).symm ▸ neg_pos.mpr (hsign.1 hn)
    have hresFin : (Portable.tanhMagnitude a).Finite := (tanhMagnitude_error a haFin haPos).1
    rw [hneg_flip]
    cases value.negative
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      exact numerical32_negate (Portable.tanhMagnitude a) hresFin
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [numerical32_negate (Portable.tanhMagnitude a) hresFin, neg_neg]

theorem tanh_error_one_ulp (value : Binary32) (finite : value.Finite) :
    (Portable.tanh value).Finite ∧
      |(numerical32 (Portable.tanh value) : ℝ) - realTanh (numerical32 value : ℝ)| ≤
        ulp Format.binary32 (numerical32 (Portable.tanh value) : ℝ) := by
  have h := tanh_error value finite
  refine ⟨h.1, le_trans h.2.2.2.2.2 ?_⟩
  have hle : (1 / 2 : ℝ) + (2 : ℝ) ^ (-14 : Int) ≤ 1 := by
    have h1 := add_le_add_right
      (two_zpow_neg_one ▸ two_zpow_le (by decide : (-14 : Int) ≤ -1)) (1 / 2 : ℝ)
    rwa [add_halves] at h1
  have hm := mul_le_mul_of_nonneg_right hle
    (ulp_pos Format.binary32 (numerical32 (Portable.tanh value) : ℝ)).le
  rwa [one_mul] at hm

end AcornVerif.PortableActivationError
