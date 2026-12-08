module

public import AcornVerif.V2.AgentV2SensitivityFloat
public import AcornVerif.V2.DiagonalRtu
public import AcornVerif.PortableExpError

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Dyn

open Acorn Acorn.Poly Acorn.Wire
open Acorn.CompactTrunk Acorn.DiagonalRtu Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentDivision AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError AcornVerif.PortableExpError
open AcornVerif.V2.DiagonalRtu
open AcornVerif.V2.AgentV2SensitivityFloat
open Float.Model (Format)
open Float.Model.UnpackedFloat

private theorem q_le_to_r {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) :=
  (Rat.cast_le (K := ℝ)).mpr h

private theorem q_nn_to_r {a : ℚ} (h : 0 ≤ a) : (0 : ℝ) ≤ (a : ℝ) :=
  Rat.cast_nonneg.mpr h

private theorem q_pos_to_r {a : ℚ} (h : 0 < a) : (0 : ℝ) < (a : ℝ) :=
  Rat.cast_pos.mpr h

private theorem r_0_le_2 : (0 : ℝ) ≤ 2 := by
  have h := q_nn_to_r (a := 2) (by decide +kernel); rw [Rat.cast_ofNat] at h; exact h

private theorem r_0_le_6 : (0 : ℝ) ≤ 6 := by
  have h := q_nn_to_r (a := 6) (by decide +kernel); rw [Rat.cast_ofNat] at h; exact h

private theorem r_0_le_24 : (0 : ℝ) ≤ 24 := by
  have h := q_nn_to_r (a := 24) (by decide +kernel); rw [Rat.cast_ofNat] at h; exact h

private theorem r_0_lt_1000 : (0 : ℝ) < 1000 := by
  have h := q_pos_to_r (a := 1000) (by decide +kernel); rw [Rat.cast_ofNat] at h; exact h

private theorem r_zpow_cast (n : Int) : (((2 : ℚ) ^ n : ℚ) : ℝ) = (2 : ℝ) ^ n :=
  (Rat.cast_zpow (2 : ℚ) n).trans (congrArg (· ^ n) (Rat.cast_ofNat (α := ℝ) 2))

private theorem r_cast_le_add_one {a b : ℚ} (h : b ≤ a + 1) : (b : ℝ) ≤ (a : ℝ) + 1 := by
  have hR := q_le_to_r h; rwa [Rat.cast_add, Rat.cast_one] at hR

private theorem r_cast_one_div_le {a b : ℚ} (h : 1 / a ≤ b) : (1 : ℝ) / (a : ℝ) ≤ (b : ℝ) := by
  have hR := q_le_to_r h; rwa [Rat.cast_div, Rat.cast_one] at hR

private theorem r_cast_mul_zpow_le {k : Int} {a b : ℚ} (h : (2 : ℚ) ^ k * a ≤ b) :
    (2 : ℝ) ^ k * (a : ℝ) ≤ (b : ℝ) := by
  have hR := q_le_to_r h; rwa [Rat.cast_mul, r_zpow_cast] at hR

private theorem r_nat_div_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : ℝ) / (b : ℝ) ≤ (c : ℝ) / (d : ℝ) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hd),
    ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr h

private theorem signOfBitVec0 : Sign.ofBitVec 0#1 = .positive := rfl

private theorem signOfBitVec1 : Sign.ofBitVec 1#1 = .negative := rfl

private theorem negate64_magnitude (x : Binary64) : x.negate.magnitude = x.magnitude := by
  unfold Binary64.negate Binary64.magnitude
  rw [UInt64.toNat_and, UInt64.toNat_xor]
  change ((x.bits.toNat ^^^ 2 ^ 63) &&& (2 ^ 63 - 1)) = (x.bits.toNat &&& (2 ^ 63 - 1))
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.xor_mod_two_pow,
    Nat.mod_self, Nat.xor_zero]

theorem binary64_negate_finite (x : Binary64) (hx : x.Finite) : x.negate.Finite := by
  change x.negate.magnitude < 0x7ff0000000000000; rw [negate64_magnitude]; exact hx

private theorem nat_lt_2_cases {n : Nat} (h : n < 2) : n = 0 ∨ n = 1 := by
  cases n with
  | zero => exact Or.inl rfl
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ j =>
      exact absurd h (Nat.not_lt.mpr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j))))

theorem binary64_negate_numerical (x : Binary64) (hx : x.Finite) :
    numerical64 x.negate = -numerical64 x := by
  have hsb : unpackSign (spec := Format.binary64) x.negate.bits.toBitVec =
      unpackSign (spec := Format.binary64) x.bits.toBitVec ^^^ 1#1 := by
    have hDivLt : x.bits.toNat / 2 ^ 63 < 2 := Nat.div_lt_of_lt_mul (x.bits.toNat_lt)
    apply BitVec.eq_of_toNat_eq
    change ((x.bits.toNat ^^^ 2 ^ 63) >>> 63) % 2 = ((x.bits.toNat >>> 63) % 2) ^^^ 1
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.xor_div_two_pow,
      Nat.div_self (Nat.two_pow_pos 63)]
    rcases nat_lt_2_cases hDivLt with h | h <;> (rw [h]; rfl)
  have hMagU : Conversion.magnitudeUnits64 x.negate = Conversion.magnitudeUnits64 x := by
    unfold Conversion.magnitudeUnits64; rw [negate64_magnitude]
  rw [numerical64_units x.negate (binary64_negate_finite x hx), numerical64_units x hx, hMagU, hsb]
  cases unpackSign (spec := Format.binary64) x.bits.toBitVec using BitVec.casesOn with
  | ofFin s =>
    rcases nat_lt_2_cases s.isLt with h0 | h1
    · have hX : (0#1 ^^^ 1#1 : BitVec 1) = 1#1 := rfl
      rw [show BitVec.ofFin s = 0#1 from BitVec.eq_of_toNat_eq h0, hX, signOfBitVec0, signOfBitVec1]
      change (-1 : ℚ) * _ * _ = -((1 : ℚ) * _ * _)
      rw [neg_one_mul, one_mul, neg_mul]
    · have hX : (1#1 ^^^ 1#1 : BitVec 1) = 0#1 := rfl
      rw [show BitVec.ofFin s = 1#1 from BitVec.eq_of_toNat_eq h1, hX, signOfBitVec0, signOfBitVec1]
      change (1 : ℚ) * _ * _ = -((-1 : ℚ) * _ * _)
      rw [neg_one_mul, one_mul, neg_mul, neg_neg]

theorem q_abs_ge_of_sub {x y c e : ℚ} (hSub : |x - y| ≤ e) (hy : c ≤ |y|) :
    c - e ≤ |x| := by
  have h1 := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm] at h1
  exact le_trans (sub_le_sub_right hy e) (sub_le_comm.mp (le_trans h1 hSub))

theorem q_abs_le_of_sub {x y c e : ℚ} (hSub : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e :=
  le_trans (sub_le_iff_le_add'.mp (le_trans (abs_sub_abs_le_abs_sub x y) hSub))
    (add_le_add hy le_rfl)

theorem r_abs_ge_of_sub {x y c e : ℝ} (hSub : |x - y| ≤ e) (hy : c ≤ |y|) :
    c - e ≤ |x| := by
  have h1 := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm] at h1
  exact le_trans (sub_le_sub_right hy e) (sub_le_comm.mp (le_trans h1 hSub))

theorem r_abs_le_of_sub {x y c e : ℝ} (hSub : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e :=
  le_trans (sub_le_iff_le_add'.mp (le_trans (abs_sub_abs_le_abs_sub x y) hSub))
    (add_le_add hy le_rfl)

private theorem exp_one_tight :
    ((2707 / 1000 : ℚ) : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ ((2730 / 1000 : ℚ) : ℝ) :=
  ⟨le_trans (by norm_num) (le_of_lt Real.exp_one_gt_d9),
    le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)⟩

private theorem exp_neg_nat_tight (k : Nat) (lo hi pLo pHi : ℚ)
    (hPLo : pLo ≤ (2707 / 1000 : ℚ) ^ k) (hPHi : (2730 / 1000 : ℚ) ^ k ≤ pHi)
    (hLoPos : 0 < lo) (hHiPos : 0 < hi)
    (hLoChk : lo * pHi ≤ 1) (hHiChk : 1 ≤ hi * pLo) :
    (lo : ℝ) ≤ Real.exp (-(k : ℝ)) ∧ Real.exp (-(k : ℝ)) ≤ (hi : ℝ) := by
  have h1 := exp_one_tight
  have hPowLo : (pLo : ℝ) ≤ Real.exp (k : ℝ) := by
    have hP := pow_le_pow_left₀ (q_nn_to_r (by decide +kernel)) h1.1 k
    rw [← Real.exp_nat_mul, mul_one, ← Rat.cast_pow] at hP
    exact le_trans (q_le_to_r hPLo) hP
  have hPowHi : Real.exp (k : ℝ) ≤ (pHi : ℝ) := by
    have hP := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) h1.2 k
    rw [← Real.exp_nat_mul, mul_one, ← Rat.cast_pow] at hP
    exact le_trans hP (q_le_to_r hPHi)
  constructor
  · rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
    have hM := mul_le_mul_of_nonneg_left hPowHi (le_of_lt (q_pos_to_r hLoPos))
    have hC := q_le_to_r hLoChk; rw [Rat.cast_mul, Rat.cast_one] at hC
    exact le_trans hM hC
  · rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have hM := mul_le_mul_of_nonneg_left hPowLo (le_of_lt (q_pos_to_r hHiPos))
    have hC := q_le_to_r hHiChk; rw [Rat.cast_mul, Rat.cast_one] at hC
    exact le_trans hC hM

private theorem exp_quarter_tight :
    ((12840 / 10000 : ℚ) : ℝ) ≤ Real.exp (1 / 4 : ℝ) ∧
    Real.exp (1 / 4 : ℝ) ≤ ((12841 / 10000 : ℚ) : ℝ) := by
  have hPowEq : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    congr 1; norm_num
  have h1Lo : ((12840 / 10000 : ℚ) : ℝ) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 := by
    rw [hPowEq, ← Rat.cast_pow]
    exact le_trans (le_trans (q_le_to_r (by decide +kernel :
      ((12840 / 10000 : ℚ) ^ 4) ≤ 27182818283 / 10000000000)) (by norm_num))
      (le_of_lt Real.exp_one_gt_d9)
  have h1Hi : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ ((12841 / 10000 : ℚ) : ℝ) ^ 4 := by
    rw [hPowEq, ← Rat.cast_pow]
    exact le_trans (le_of_lt Real.exp_one_lt_d9)
      (le_trans (by norm_num) (q_le_to_r (by decide +kernel :
        (27182818286 / 10000000000 : ℚ) ≤ (12841 / 10000 : ℚ) ^ 4)))
  exact ⟨le_of_pow_le_pow_left₀ (by decide) (le_of_lt (Real.exp_pos _)) h1Lo,
    le_of_pow_le_pow_left₀ (by decide) (q_nn_to_r (by decide +kernel)) h1Hi⟩

private theorem exp_quarter_pos_tight (k : Nat) (eLo eHi : ℚ)
    (hLo : eLo ≤ (12840 / 10000 : ℚ) ^ k) (hHi : (12841 / 10000 : ℚ) ^ k ≤ eHi) :
    (eLo : ℝ) ≤ Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ∧
    Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) ≤ (eHi : ℝ) := by
  have hq := exp_quarter_tight
  have hEq : Real.exp (((k : ℚ) / 4 : ℚ) : ℝ) = (Real.exp (1 / 4 : ℝ)) ^ k := by
    rw [← Real.exp_nat_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, mul_one_div]
  rw [hEq]
  constructor
  · have hP := pow_le_pow_left₀ (q_nn_to_r (by decide +kernel)) hq.1 k
    rw [← Rat.cast_pow] at hP
    exact le_trans (q_le_to_r hLo) hP
  · have hP := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hq.2 k
    rw [← Rat.cast_pow] at hP
    exact le_trans hP (q_le_to_r hHi)

private theorem exp_quarter_neg_tight (k : Nat) (eLo eHi : ℚ)
    (hLoPos : 0 < eLo) (hHiPos : 0 < eHi)
    (hLo : eLo * (12841 / 10000 : ℚ) ^ k ≤ 1)
    (hHi : 1 ≤ eHi * (12840 / 10000 : ℚ) ^ k) :
    (eLo : ℝ) ≤ Real.exp ((-((k : ℚ) / 4) : ℚ) : ℝ) ∧
    Real.exp ((-((k : ℚ) / 4) : ℚ) : ℝ) ≤ (eHi : ℝ) := by
  have hPos := exp_quarter_pos_tight k ((12840 / 10000 : ℚ) ^ k) ((12841 / 10000 : ℚ) ^ k)
    le_rfl le_rfl
  rw [Rat.cast_neg, Real.exp_neg, inv_eq_one_div]
  constructor
  · rw [le_div_iff₀ (Real.exp_pos _)]
    have hM := mul_le_mul_of_nonneg_left hPos.2 (le_of_lt (q_pos_to_r hLoPos))
    have hC := q_le_to_r hLo; rw [Rat.cast_mul, Rat.cast_one] at hC
    exact le_trans hM hC
  · rw [div_le_iff₀ (Real.exp_pos _)]
    have hM := mul_le_mul_of_nonneg_left hPos.1 (le_of_lt (q_pos_to_r hHiPos))
    have hC := q_le_to_r hHi; rw [Rat.cast_mul, Rat.cast_one] at hC
    exact le_trans hC hM

private theorem exp_neg_taylor2_ge {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have hMono : MonotoneOn (fun x => (1 - x + x ^ 2 / 2) - Real.exp (-x)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_const.sub continuous_id).add
        ((continuous_pow 2).div_const 2)).sub
          (Real.continuous_exp.comp continuous_neg)).continuousOn
    · exact (((differentiable_const _ |>.sub differentiable_id).add
        ((differentiable_pow 2).div_const 2)).sub
          (Real.differentiable_exp.comp differentiable_neg)).differentiableOn
    · intro x _
      have h2' : ((2 : Nat) : ℝ) * x ^ (2 - 1) / 2 = x := by
        rw [Nat.cast_ofNat, pow_one, mul_div_cancel_left₀ x two_ne_zero]
      have hSq : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
        have h := (hasDerivAt_pow 2 x).div_const 2; rwa [h2'] at h
      have hE : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * -1) x :=
        (hasDerivAt_id' x).neg.exp
      have hD : HasDerivAt (fun t : ℝ => (1 - t + t ^ 2 / 2) - Real.exp (-t))
          ((-1 + x) - Real.exp (-x) * -1) x :=
        (((hasDerivAt_id' x).const_sub 1).add hSq).sub hE
      rw [hD.deriv]
      have hEq : (-1 + x) - Real.exp (-x) * -1 = Real.exp (-x) - (-x + 1) := by ring
      rw [hEq]
      exact sub_nonneg.mpr (Real.add_one_le_exp (-x))
  have h0 := hMono (le_refl (0 : ℝ)) hy hy
  dsimp only at h0
  rw [neg_zero, Real.exp_zero, zero_pow two_ne_zero, zero_div, sub_zero, add_zero, sub_self] at h0
  exact sub_nonneg.mp h0

theorem exp_neg_taylor3_le {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ Real.exp (-y) := by
  have hMono : MonotoneOn
      (fun x => Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((Real.continuous_exp.comp continuous_neg).sub
        (((continuous_const.sub continuous_id).add ((continuous_pow 2).div_const 2)).sub
          ((continuous_pow 3).div_const 6))).continuousOn
    · exact ((Real.differentiable_exp.comp differentiable_neg).sub
        (((differentiable_const _ |>.sub differentiable_id).add
          ((differentiable_pow 2).div_const 2)).sub
            ((differentiable_pow 3).div_const 6))).differentiableOn
    · intro x hx
      have h2' : ((2 : Nat) : ℝ) * x ^ (2 - 1) / 2 = x := by
        rw [Nat.cast_ofNat, pow_one, mul_div_cancel_left₀ x two_ne_zero]
      have h3' : ((3 : Nat) : ℝ) * x ^ (3 - 1) / 6 = x ^ 2 / 2 := by
        have h6 : (6 : ℝ) = 3 * 2 := by norm_num
        rw [Nat.cast_ofNat, h6, mul_div_mul_left _ _ three_ne_zero]
      have hSq : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
        have h := (hasDerivAt_pow 2 x).div_const 2; rwa [h2'] at h
      have hCu : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (x ^ 2 / 2) x := by
        have h := (hasDerivAt_pow 3 x).div_const 6; rwa [h3'] at h
      have hE : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * -1) x :=
        (hasDerivAt_id' x).neg.exp
      have hD : HasDerivAt (fun t : ℝ => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
          (Real.exp (-x) * -1 - ((-1 + x) - x ^ 2 / 2)) x :=
        hE.sub ((((hasDerivAt_id' x).const_sub 1).add hSq).sub hCu)
      rw [hD.deriv]
      have hEq : Real.exp (-x) * -1 - ((-1 + x) - x ^ 2 / 2) =
          (1 - x + x ^ 2 / 2) - Real.exp (-x) := by ring
      rw [hEq]
      rw [interior_Ici] at hx
      exact sub_nonneg.mpr (exp_neg_taylor2_ge (le_of_lt hx))
  have h0 := hMono (le_refl (0 : ℝ)) hy hy
  dsimp only at h0
  rw [neg_zero, Real.exp_zero, zero_pow two_ne_zero, zero_pow three_ne_zero, zero_div, zero_div,
    sub_zero, add_zero, sub_zero, sub_self] at h0
  exact sub_nonneg.mp h0

private theorem exp_neg2_tight :
    ((134 / 1000 : ℚ) : ℝ) ≤ Real.exp (-2 : ℝ) ∧ Real.exp (-2 : ℝ) ≤ ((137 / 1000 : ℚ) : ℝ) := by
  have h := exp_neg_nat_tight 2 (134 / 1000) (137 / 1000) (732 / 100) (746 / 100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  rw [Nat.cast_ofNat] at h; exact h

private theorem sin_cos_small_bounds {t : ℝ} (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) :
    1 - t ^ 2 / 2 ≤ Real.cos t ∧ Real.cos t ≤ 1 ∧
      t - t ^ 3 / 6 ≤ Real.sin t ∧ Real.sin t ≤ t := by
  have hSinLe : ∀ u : ℝ, 0 ≤ u → Real.sin u ≤ u := fun u hu => Real.sin_le hu
  have hCosGe : ∀ u : ℝ, 0 ≤ u → 1 - u ^ 2 / 2 ≤ Real.cos u := fun u hu => by
    have hMono : MonotoneOn (fun x => Real.cos x - (1 - x ^ 2 / 2)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_cos.sub
          (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
      · exact (Real.differentiable_cos.sub (differentiable_const _ |>.sub
          ((differentiable_pow 2).div_const 2))).differentiableOn
      · intro x hx
        have h2' : ((2 : Nat) : ℝ) * x ^ (2 - 1) / 2 = x := by
          rw [Nat.cast_ofNat, pow_one, mul_div_cancel_left₀ x two_ne_zero]
        have h2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-x) x := by
          have h := ((hasDerivAt_pow 2 x).div_const 2).const_sub 1
          rw [h2'] at h; exact h
        have hD : HasDerivAt (fun y => Real.cos y - (1 - y ^ 2 / 2)) (-Real.sin x - -x) x :=
          (Real.hasDerivAt_cos x).sub h2
        rw [hD.deriv, sub_neg_eq_add, neg_add_eq_sub]
        rw [interior_Ici] at hx
        exact sub_nonneg.mpr (hSinLe x (le_of_lt hx))
    have h0 := hMono (le_refl (0 : ℝ)) hu hu
    dsimp only at h0
    rw [Real.cos_zero, zero_pow two_ne_zero, zero_div, sub_zero, sub_self] at h0
    exact sub_nonneg.mp h0
  have hSinGe : t - t ^ 3 / 6 ≤ Real.sin t := by
    have hMono : MonotoneOn (fun x => Real.sin x - (x - x ^ 3 / 6)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_sin.sub
          (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
      · exact (Real.differentiable_sin.sub (differentiable_id.sub
          ((differentiable_pow 3).div_const 6))).differentiableOn
      · intro x hx
        have h3' : ((3 : Nat) : ℝ) * x ^ (3 - 1) / 6 = x ^ 2 / 2 := by
          have h6 : (6 : ℝ) = 3 * 2 := by
            change ((6 : Nat) : ℝ) = ((3 : Nat) : ℝ) * ((2 : Nat) : ℝ); rw [← Nat.cast_mul]
          rw [Nat.cast_ofNat, h6, mul_div_mul_left _ _ three_ne_zero]
        have h2 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x := by
          have h := (hasDerivAt_pow 3 x).div_const 6
          rw [h3'] at h; exact h
        have hD : HasDerivAt (fun y => Real.sin y - (y - y ^ 3 / 6))
            (Real.cos x - (1 - x ^ 2 / 2)) x :=
          (Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).sub h2)
        rw [hD.deriv]
        rw [interior_Ici] at hx
        exact sub_nonneg.mpr (hCosGe x (le_of_lt hx))
    have h0 := hMono (le_refl (0 : ℝ)) ht0 ht0
    dsimp only at h0
    rw [Real.sin_zero, zero_pow three_ne_zero, zero_div, sub_self, sub_self] at h0
    exact sub_nonneg.mp h0
  exact ⟨hCosGe t ht0, Real.cos_le_one t, hSinGe, hSinLe t ht0⟩

private theorem q_le_of_r_abs {x lo e : ℚ} {y : ℝ}
    (hErr : |(x : ℝ) - y| ≤ (e : ℝ)) (hLo : ((lo + e : ℚ) : ℝ) ≤ y) : lo ≤ x := by
  rw [Rat.cast_add] at hLo
  have h1 : y - (e : ℝ) ≤ (x : ℝ) := by
    rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hErr).1
  exact (Rat.cast_le (K := ℝ)).mp (le_trans (le_sub_iff_add_le.mpr hLo) h1)

private theorem q_ge_of_r_abs {x hi e : ℚ} {y : ℝ}
    (hErr : |(x : ℝ) - y| ≤ (e : ℝ)) (hHi : y ≤ ((hi - e : ℚ) : ℝ)) : x ≤ hi := by
  rw [Rat.cast_sub] at hHi
  exact (Rat.cast_le (K := ℝ)).mp
    (le_trans (sub_le_iff_le_add'.mp (abs_le.mp hErr).2) (le_sub_iff_add_le.mp hHi))

private theorem exp_neg_le_inv_of_le {x c : ℝ} (hc : 0 < c) (h : c ≤ Real.exp x) :
    Real.exp (-x) ≤ 1 / c := by
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le hc h

private theorem b64_mul_pos_interval (a b : Binary64) (ha : a.Finite) (hb : b.Finite)
    (lo hi : ℚ) {aLo aHi bLo bHi : ℚ}
    (ha0 : 0 ≤ aLo) (hb0 : 0 ≤ bLo)
    (haLo : aLo ≤ numerical64 a) (haHi : numerical64 a ≤ aHi)
    (hbLo : bLo ≤ numerical64 b) (hbHi : numerical64 b ≤ bHi)
    (hProd : aHi * bHi ≤ 65536)
    (hLo : lo + 1 / 1000000000 ≤ aLo * bLo)
    (hHi : aHi * bHi + 1 / 1000000000 ≤ hi) :
    (a.mul b).Finite ∧ lo ≤ numerical64 (a.mul b) ∧ numerical64 (a.mul b) ≤ hi := by
  have haNN : 0 ≤ numerical64 a := le_trans ha0 haLo
  have hbNN : 0 ≤ numerical64 b := le_trans hb0 hbLo
  have hMHi : numerical64 a * numerical64 b ≤ aHi * bHi :=
    mul_le_mul haHi hbHi hbNN (le_trans haNN haHi)
  have hMLo : aLo * bLo ≤ numerical64 a * numerical64 b :=
    mul_le_mul haLo hbLo hb0 haNN
  have hM := binary64_mul_finite_error a b ha hb
    (by rw [abs_of_nonneg (mul_nonneg haNN hbNN)]; exact le_trans hMHi hProd)
  have hE : |numerical64 (a.mul b) - numerical64 a * numerical64 b| ≤ 1 / 1000000000 :=
    le_trans hM.2 (by decide +kernel)
  have hB := abs_le.mp hE
  have h1 : numerical64 a * numerical64 b - 1 / 1000000000 ≤ numerical64 (a.mul b) := by
    rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp hB.1
  exact ⟨hM.1, le_trans (le_sub_iff_add_le.mpr (le_trans hLo hMLo)) h1,
    le_trans (sub_le_iff_le_add'.mp hB.2) (le_trans (add_le_add hMHi le_rfl) hHi)⟩

private theorem exp_taylor4_ge (x : ℝ) (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  change (((x ^ 0 / ((Nat.factorial 0 : Nat) : ℝ) + x ^ 1 / ((Nat.factorial 1 : Nat) : ℝ)) +
    x ^ 2 / ((Nat.factorial 2 : Nat) : ℝ)) + x ^ 3 / ((Nat.factorial 3 : Nat) : ℝ)) +
    x ^ 4 / ((Nat.factorial 4 : Nat) : ℝ) ≤ Real.exp x at h
  have hf0 : ((Nat.factorial 0 : Nat) : ℝ) = 1 := Nat.cast_one
  have hf1 : ((Nat.factorial 1 : Nat) : ℝ) = 1 := Nat.cast_one
  have hf2 : ((Nat.factorial 2 : Nat) : ℝ) = 2 := by
    change ((2 : Nat) : ℝ) = 2; exact Nat.cast_ofNat
  have hf3 : ((Nat.factorial 3 : Nat) : ℝ) = 6 := by
    change ((6 : Nat) : ℝ) = 6; exact Nat.cast_ofNat
  have hf4 : ((Nat.factorial 4 : Nat) : ℝ) = 24 := by
    change ((24 : Nat) : ℝ) = 24; exact Nat.cast_ofNat
  rw [hf0, hf1, hf2, hf3, hf4, pow_zero, pow_one, div_one, div_one] at h
  exact h

private theorem exp_neg_lower_pow16 {x : ℝ} {xHi q1 q4 : ℚ}
    (hxLe : x ≤ (xHi : ℝ)) (hxHiNN : 0 ≤ xHi) (hq1NN : 0 ≤ q1) (hq4NN : 0 ≤ q4)
    (hq1 : q1 ≤ 1 - (xHi / 16) + (xHi / 16) ^ 2 / 2 - (xHi / 16) ^ 3 / 6)
    (hq4 : q4 ≤ q1 ^ 4) :
    ((q4 ^ 4 : ℚ) : ℝ) ≤ Real.exp (-x) := by
  have hyNN : (0 : ℝ) ≤ (xHi : ℝ) / 16 := div_nonneg (q_nn_to_r hxHiNN) (by norm_num)
  have hStep : (q1 : ℝ) ≤ Real.exp (-((xHi : ℝ) / 16)) := by
    have hQ := q_le_to_r hq1
    rw [Rat.cast_sub, Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_div,
      Rat.cast_div, Rat.cast_pow, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat,
      Rat.cast_ofNat] at hQ
    exact le_trans hQ (exp_neg_taylor3_le hyNN)
  have hP4 : (q4 : ℝ) ≤ Real.exp (-((xHi : ℝ) / 4)) := by
    have h1 := pow_le_pow_left₀ (q_nn_to_r hq1NN) hStep 4
    rw [← Real.exp_nat_mul, ← Rat.cast_pow] at h1
    have hArg : (4 : ℕ) * -((xHi : ℝ) / 16) = -((xHi : ℝ) / 4) := by push_cast; ring
    rw [hArg] at h1
    exact le_trans (q_le_to_r hq4) h1
  have hP16 : ((q4 ^ 4 : ℚ) : ℝ) ≤ Real.exp (-(xHi : ℝ)) := by
    have h1 := pow_le_pow_left₀ (q_nn_to_r hq4NN) hP4 4
    rw [← Real.exp_nat_mul, ← Rat.cast_pow] at h1
    have hArg : (4 : ℕ) * -((xHi : ℝ) / 4) = -(xHi : ℝ) := by push_cast; ring
    rwa [hArg] at h1
  exact le_trans hP16 (Real.exp_le_exp.mpr (neg_le_neg hxLe))

private theorem exp_neg_upper_pow16 {x : ℝ} {xLo p1 p4 : ℚ}
    (hxGe : (xLo : ℝ) ≤ x) (hxLoNN : 0 ≤ xLo) (hp1Pos : 0 < p1) (hp4Pos : 0 < p4)
    (hp1 : p1 ≤ 1 + (xLo / 16) + (xLo / 16) ^ 2 / 2 + (xLo / 16) ^ 3 / 6 + (xLo / 16) ^ 4 / 24)
    (hp4 : p4 ≤ p1 ^ 4) :
    Real.exp (-x) ≤ 1 / ((p4 ^ 4 : ℚ) : ℝ) := by
  have hyNN : (0 : ℝ) ≤ (xLo : ℝ) / 16 := div_nonneg (q_nn_to_r hxLoNN) (by norm_num)
  have hStep : (p1 : ℝ) ≤ Real.exp ((xLo : ℝ) / 16) := by
    have hQ := q_le_to_r hp1
    push_cast at hQ
    exact le_trans hQ (exp_taylor4_ge _ hyNN)
  have hP4 : (p4 : ℝ) ≤ Real.exp ((xLo : ℝ) / 4) := by
    have h1 := pow_le_pow_left₀ (le_of_lt (q_pos_to_r hp1Pos)) hStep 4
    rw [← Real.exp_nat_mul, ← Rat.cast_pow] at h1
    have hArg : (4 : ℕ) * ((xLo : ℝ) / 16) = (xLo : ℝ) / 4 := by push_cast; ring
    rw [hArg] at h1
    exact le_trans (q_le_to_r hp4) h1
  have hP16 : ((p4 ^ 4 : ℚ) : ℝ) ≤ Real.exp x := by
    have h1 := pow_le_pow_left₀ (le_of_lt (q_pos_to_r hp4Pos)) hP4 4
    rw [← Real.exp_nat_mul, ← Rat.cast_pow] at h1
    have hArg : (4 : ℕ) * ((xLo : ℝ) / 4) = (xLo : ℝ) := by push_cast; ring
    rw [hArg] at h1
    exact le_trans h1 (Real.exp_le_exp.mpr hxGe)
  exact exp_neg_le_inv_of_le (q_pos_to_r (pow_pos hp4Pos 4)) hP16

private theorem exp_neg_lower_pow32 {x : ℝ} {xHi q1 q4 q16 : ℚ}
    (hxLe : x ≤ (xHi : ℝ)) (hxHiNN : 0 ≤ xHi)
    (hq1NN : 0 ≤ q1) (hq4NN : 0 ≤ q4) (hq16NN : 0 ≤ q16)
    (hq1 : q1 ≤ 1 - (xHi / 32) + (xHi / 32) ^ 2 / 2 - (xHi / 32) ^ 3 / 6)
    (hq4 : q4 ≤ q1 ^ 4) (hq16 : q16 ≤ q4 ^ 4) :
    ((q16 ^ 2 : ℚ) : ℝ) ≤ Real.exp (-x) := by
  have hHalf : ((q4 ^ 4 : ℚ) : ℝ) ≤ Real.exp (-(x / 2)) := by
    refine exp_neg_lower_pow16 (xHi := xHi / 2)
      (by rw [Rat.cast_div, Rat.cast_ofNat]; exact div_le_div_of_nonneg_right hxLe r_0_le_2)
      (div_nonneg hxHiNN (by decide +kernel)) hq1NN hq4NN ?_ hq4
    have hEq : xHi / 2 / 16 = xHi / 32 := by ring
    rwa [hEq]
  have h16 : (q16 : ℝ) ≤ Real.exp (-(x / 2)) := le_trans (q_le_to_r hq16) hHalf
  have hSq := pow_le_pow_left₀ (q_nn_to_r hq16NN) h16 2
  rw [← Real.exp_nat_mul, ← Rat.cast_pow] at hSq
  have hArg : (2 : ℕ) * -(x / 2) = -x := by push_cast; ring
  rwa [hArg] at hSq

private theorem exp_neg_upper_pow32 {x : ℝ} {xLo p1 p4 p16 : ℚ}
    (hxGe : (xLo : ℝ) ≤ x) (hxLoNN : 0 ≤ xLo)
    (hp1Pos : 0 < p1) (hp4Pos : 0 < p4) (hp16Pos : 0 < p16)
    (hp1 : p1 ≤ 1 + (xLo / 32) + (xLo / 32) ^ 2 / 2 + (xLo / 32) ^ 3 / 6 + (xLo / 32) ^ 4 / 24)
    (hp4 : p4 ≤ p1 ^ 4) (hp16 : p16 ≤ p4 ^ 4) :
    Real.exp (-x) ≤ 1 / ((p16 ^ 2 : ℚ) : ℝ) := by
  have hyNN : (0 : ℝ) ≤ (xLo : ℝ) / 32 := div_nonneg (q_nn_to_r hxLoNN) (by norm_num)
  have hStep : (p1 : ℝ) ≤ Real.exp ((xLo : ℝ) / 32) := by
    have hQ := q_le_to_r hp1
    push_cast at hQ
    exact le_trans hQ (exp_taylor4_ge _ hyNN)
  have hP4 : (p4 : ℝ) ≤ Real.exp ((xLo : ℝ) / 8) := by
    have h1 := pow_le_pow_left₀ (le_of_lt (q_pos_to_r hp1Pos)) hStep 4
    rw [← Real.exp_nat_mul, ← Rat.cast_pow] at h1
    have hArg : (4 : ℕ) * ((xLo : ℝ) / 32) = (xLo : ℝ) / 8 := by push_cast; ring
    rw [hArg] at h1
    exact le_trans (q_le_to_r hp4) h1
  have hP16 : (p16 : ℝ) ≤ Real.exp ((xLo : ℝ) / 2) := by
    have h1 := pow_le_pow_left₀ (le_of_lt (q_pos_to_r hp4Pos)) hP4 4
    rw [← Real.exp_nat_mul, ← Rat.cast_pow] at h1
    have hArg : (4 : ℕ) * ((xLo : ℝ) / 8) = (xLo : ℝ) / 2 := by push_cast; ring
    rw [hArg] at h1
    exact le_trans (q_le_to_r hp16) h1
  have hP32 : ((p16 ^ 2 : ℚ) : ℝ) ≤ Real.exp x := by
    have h1 := pow_le_pow_left₀ (le_of_lt (q_pos_to_r hp16Pos)) hP16 2
    rw [← Real.exp_nat_mul, ← Rat.cast_pow] at h1
    have hArg : (2 : ℕ) * ((xLo : ℝ) / 2) = (xLo : ℝ) := by push_cast; ring
    rw [hArg] at h1
    exact le_trans h1 (Real.exp_le_exp.mpr hxGe)
  exact exp_neg_le_inv_of_le (q_pos_to_r (pow_pos hp16Pos 2)) hP32

structure UnitDynCert where
  expLo : ℚ
  expHi : ℚ
  nuLo : ℚ
  nuHi : ℚ
  rq1 : ℚ
  rq4 : ℚ
  rLo : ℚ
  rp1 : ℚ
  rp4 : ℚ
  rHi : ℚ
  gLo : ℚ
  gHi : ℚ
  phiLo : ℚ
  phiHi : ℚ
  eq1 : ℚ
  eq4 : ℚ
  eq16 : ℚ
  sHi : ℚ
  ep1 : ℚ
  ep4 : ℚ
  ep16 : ℚ
  sLo : ℚ
  sqLoMid : ℚ
  sqHiMid : ℚ
  gamLo : ℚ
  gamHi : ℚ

def v2UnitDynCert : Fin 8 → UnitDynCert
  | ⟨0, _⟩ => ⟨89623 / 20000, 224163 / 50000, 44811 / 10000, 44833 / 10000,
      37769 / 50000, 16279 / 50000, 7 / 625, 827 / 625, 6131 / 2000, 57 / 5000,
      11 / 1000, 57 / 5000, 7 / 5000, 1 / 625,
      37769 / 50000, 16279 / 50000, 1123 / 100000, 9999 / 10000,
      827 / 625, 6131 / 2000, 4415453 / 50000, 4999 / 5000,
      99989 / 100000, 19999 / 20000, 4999 / 5000, 1⟩
  | ⟨1, _⟩ => ⟨135903 / 50000, 67973 / 25000, 1359 / 500, 2719 / 1000,
      5273 / 6250, 10133 / 20000, 329 / 5000, 23703 / 20000, 49321 / 25000, 661 / 10000,
      651 / 10000, 657 / 10000, 87 / 10000, 23 / 2500,
      5273 / 6250, 10133 / 20000, 6589 / 100000, 9957 / 10000,
      23703 / 20000, 49321 / 25000, 757421 / 50000, 2489 / 2500,
      99779 / 100000, 19957 / 20000, 9977 / 10000, 9979 / 10000⟩
  | ⟨2, _⟩ => ⟨32973 / 20000, 41223 / 25000, 8243 / 5000, 1649 / 1000,
      45103 / 50000, 16553 / 25000, 1921 / 10000, 110853 / 100000, 37751 / 25000, 481 / 2500,
      1901 / 10000, 1911 / 10000, 51 / 2000, 133 / 5000,
      45103 / 50000, 16553 / 25000, 19219 / 100000, 9631 / 10000,
      110853 / 100000, 37751 / 25000, 25997 / 5000, 963 / 1000,
      24533 / 25000, 49069 / 50000, 9813 / 10000, 4907 / 5000⟩
  | ⟨3, _⟩ => ⟨321 / 250, 12841 / 10000, 12839 / 10000, 6421 / 5000,
      92287 / 100000, 72537 / 100000, 173 / 625, 21671 / 20000, 68923 / 50000, 277 / 1000,
      137 / 500, 2751 / 10000, 23 / 625, 383 / 10000,
      92287 / 100000, 72537 / 100000, 6921 / 25000, 4617 / 5000,
      21671 / 20000, 68923 / 50000, 361057 / 100000, 577 / 625,
      96083 / 100000, 48047 / 50000, 1201 / 1250, 961 / 1000⟩
  | ⟨4, _⟩ => ⟨30323 / 50000, 3791 / 6250, 379 / 625, 3033 / 5000,
      96279 / 100000, 42963 / 50000, 5451 / 10000, 51931 / 50000, 58183 / 50000, 2727 / 5000,
      1349 / 2500, 677 / 1250, 181 / 2500, 753 / 10000,
      96279 / 100000, 42963 / 50000, 3407 / 6250, 7029 / 10000,
      51931 / 50000, 58183 / 50000, 183359 / 100000, 281 / 400,
      16763 / 20000, 524 / 625, 8381 / 10000, 1677 / 2000⟩
  | ⟨5, _⟩ => ⟨36779 / 100000, 36791 / 100000, 3677 / 10000, 46 / 125,
      48863 / 50000, 91209 / 100000, 173 / 250, 25581 / 25000, 877 / 800, 277 / 400,
      137 / 200, 6877 / 10000, 23 / 250, 239 / 2500,
      48863 / 50000, 91209 / 100000, 69207 / 100000, 5211 / 10000,
      25581 / 25000, 877 / 800, 144423 / 100000, 1041 / 2000,
      14429 / 20000, 18047 / 25000, 3607 / 5000, 7219 / 10000⟩
  | ⟨6, _⟩ => ⟨4461 / 20000, 5579 / 25000, 223 / 1000, 279 / 1250,
      49307 / 50000, 9457 / 10000, 3999 / 5000, 101403 / 100000, 105731 / 100000, 4001 / 5000,
      3959 / 5000, 3973 / 5000, 1063 / 10000, 221 / 2000,
      49307 / 50000, 9457 / 10000, 15997 / 20000, 3603 / 10000,
      101403 / 100000, 105731 / 100000, 124971 / 100000, 3597 / 10000,
      29987 / 50000, 2401 / 4000, 5997 / 10000, 6003 / 10000⟩
  | ⟨7, _⟩ => ⟨8203 / 100000, 8211 / 100000, 41 / 500, 411 / 5000,
      99487 / 100000, 97963 / 100000, 9209 / 10000, 100513 / 100000, 102067 / 100000, 1843 / 2000,
      2279 / 2500, 9151 / 10000, 153 / 1250, 159 / 1250,
      99487 / 100000, 97963 / 100000, 92097 / 100000, 1519 / 10000,
      100513 / 100000, 102067 / 100000, 108527 / 100000, 1509 / 10000,
      7769 / 20000, 1559 / 4000, 971 / 2500, 1949 / 5000⟩

private def unitDynCertValid (c : UnitDynCert) : Bool :=
  let twoNuLo := 2 * c.nuLo - 1 / 1000000
  let twoNuHi := 2 * c.nuHi + 1 / 1000000
  decide (
    0 ≤ c.nuLo ∧ c.nuHi ≤ 5 ∧
    c.nuLo + 1 / 1000000 ≤ c.expLo ∧ c.expHi ≤ c.nuHi - 1 / 1000000 ∧
    (2 : ℚ) ^ (-41 : Int) * c.expHi ≤ 1 / 1000000 ∧
    0 ≤ c.rq1 ∧ 0 ≤ c.rq4 ∧ 0 ≤ c.rLo ∧ c.rHi ≤ 1 ∧
    c.rq1 ≤ 1 - c.nuHi / 16 + (c.nuHi / 16) ^ 2 / 2 - (c.nuHi / 16) ^ 3 / 6 ∧
    c.rq4 ≤ c.rq1 ^ 4 ∧
    c.rLo + 1 / 100000000 ≤ c.rq4 ^ 4 ∧
    0 < c.rp1 ∧ 0 < c.rp4 ∧
    c.rp1 ≤ 1 + c.nuLo / 16 + (c.nuLo / 16) ^ 2 / 2 +
      (c.nuLo / 16) ^ 3 / 6 + (c.nuLo / 16) ^ 4 / 24 ∧
    c.rp4 ≤ c.rp1 ^ 4 ∧
    1 ≤ (c.rHi - 1 / 100000000) * c.rp4 ^ 4 ∧
    c.gLo + 1 / 1000000000 ≤ c.rLo * (990 / 1000) ∧
    c.rHi * (993 / 1000) + 1 / 1000000000 ≤ c.gHi ∧
    c.phiLo + 1 / 1000000000 ≤ c.rLo * (133 / 1000) ∧
    c.rHi * (138 / 1000) + 1 / 1000000000 ≤ c.phiHi ∧
    0 ≤ twoNuLo ∧
    0 ≤ c.eq1 ∧ 0 ≤ c.eq4 ∧ 0 ≤ c.eq16 ∧
    c.eq1 ≤ 1 - twoNuHi / 32 + (twoNuHi / 32) ^ 2 / 2 - (twoNuHi / 32) ^ 3 / 6 ∧
    c.eq4 ≤ c.eq1 ^ 4 ∧ c.eq16 ≤ c.eq4 ^ 4 ∧
    1 - c.eq16 ^ 2 + 1 / 100000000 ≤ c.sHi ∧
    0 < c.ep1 ∧ 0 < c.ep4 ∧ 0 < c.ep16 ∧
    c.ep1 ≤ 1 + twoNuLo / 32 + (twoNuLo / 32) ^ 2 / 2 +
      (twoNuLo / 32) ^ 3 / 6 + (twoNuLo / 32) ^ 4 / 24 ∧
    c.ep4 ≤ c.ep1 ^ 4 ∧ c.ep16 ≤ c.ep4 ^ 4 ∧
    1 ≤ (1 - c.sLo - 1 / 100000000) * c.ep16 ^ 2 ∧
    (2 : ℚ) ^ (-10 : Int) ≤ c.sLo ∧ c.sHi ≤ 1 ∧
    0 ≤ c.sqLoMid ∧ c.sqLoMid ^ 2 ≤ c.sLo ∧
    0 ≤ c.sqHiMid ∧ c.sHi ≤ c.sqHiMid ^ 2 ∧
    (2 : ℚ) ^ (-33 : Int) * c.sqHiMid ≤ 1 / 1000000000 ∧
    c.gamLo + 1 / 1000000000 ≤ c.sqLoMid ∧
    c.sqHiMid + 1 / 1000000000 ≤ c.gamHi)

private theorem rtu_dyn_tail_cert (c : UnitDynCert) (hOk : unitDynCertValid c = true)
    (nu theta : Binary64) (hNuF : nu.Finite) (hThF : theta.Finite)
    (hNuLo : c.nuLo ≤ numerical64 nu) (hNuHi : numerical64 nu ≤ c.nuHi)
    (hThLo : (1339 / 10000 : ℚ) ≤ numerical64 theta) (hThHi : numerical64 theta ≤ 1371 / 10000) :
    let r := PortableTrig.expWide64 nu.negate
    let sc := PortableTrig.sincosWide theta
    let s := PortableTrig.expm1NegWide (PortableTrig.two64.mul nu)
    (r.mul sc.1).Finite ∧ c.gLo ≤ numerical64 (r.mul sc.1) ∧ numerical64 (r.mul sc.1) ≤ c.gHi ∧
    (r.mul sc.2).Finite ∧ c.phiLo ≤ numerical64 (r.mul sc.2) ∧ numerical64 (r.mul sc.2) ≤ c.phiHi ∧
    (PortableTrig.sqrtWide s).Finite ∧
    c.gamLo ≤ numerical64 (PortableTrig.sqrtWide s) ∧
    numerical64 (PortableTrig.sqrtWide s) ≤ c.gamHi := by
  have hD := of_decide_eq_true hOk
  obtain ⟨hNuLo0, hNuHi5, _, _, _, hRq1NN, hRq4NN, hRLoNN, hRHi1, hRq1, hRq4, hRLoChk,
    hRp1Pos, hRp4Pos, hRp1, hRp4, hRHiChk, hGLoChk, hGHiChk, hPhiLoChk, hPhiHiChk,
    h2NuLo0, hEq1NN, hEq4NN, hEq16NN, hEq1, hEq4, hEq16, hSHiChk,
    hEp1Pos, hEp4Pos, hEp16Pos, hEp1, hEp4, hEp16, hSLoChk,
    hSLoPow, hSHi1, hSqLoNN, hSqLoSq, hSqHiNN, hSqHiSq, hSqEps, hGamLoChk, hGamHiChk⟩ := hD
  have hNegNuF : nu.negate.Finite := binary64_negate_finite nu hNuF
  have hNegNuV : numerical64 nu.negate = -numerical64 nu := binary64_negate_numerical nu hNuF
  have hNuNN : 0 ≤ numerical64 nu := le_trans hNuLo0 hNuLo
  have hR := expWide64_rel_error nu.negate hNegNuF
    (by rw [hNegNuV]; exact le_trans (by decide +kernel) (neg_le_neg (le_trans hNuHi hNuHi5)))
    (by rw [hNegNuV]; exact le_trans (neg_le_neg hNuNN) (by decide +kernel))
  let r := PortableTrig.expWide64 nu.negate
  have hExpNegNuLo : ((c.rq4 ^ 4 : ℚ) : ℝ) ≤ Real.exp (-(numerical64 nu : ℝ)) :=
    exp_neg_lower_pow16 (q_le_to_r hNuHi) (le_trans hNuLo0 (le_trans hNuLo hNuHi))
      hRq1NN hRq4NN hRq1 hRq4
  have hExpNegNuHiInv : Real.exp (-(numerical64 nu : ℝ)) ≤ 1 / ((c.rp4 ^ 4 : ℚ) : ℝ) :=
    exp_neg_upper_pow16 (q_le_to_r hNuLo) hNuLo0 hRp1Pos hRp4Pos hRp1 hRp4
  have hExpNegNuHi : Real.exp (-(numerical64 nu : ℝ)) ≤ ((c.rHi - 1 / 100000000 : ℚ) : ℝ) := by
    have hPos : (0 : ℝ) < ((c.rp4 ^ 4 : ℚ) : ℝ) := q_pos_to_r (pow_pos hRp4Pos 4)
    have hInv : 1 / ((c.rp4 ^ 4 : ℚ) : ℝ) ≤ ((c.rHi - 1 / 100000000 : ℚ) : ℝ) := by
      rw [div_le_iff₀ hPos]
      have hC := q_le_to_r hRHiChk; rwa [Rat.cast_mul, Rat.cast_one] at hC
    exact le_trans hExpNegNuHiInv hInv
  have hExpNegLe1 : Real.exp (-(numerical64 nu : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (q_nn_to_r hNuNN))
  have h1e9Eq : (1 / 1000000000 : ℝ) = ((1 / 1000000000 : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
  have hRErr : |(numerical64 r : ℝ) - Real.exp (-(numerical64 nu : ℝ))| ≤
      ((1 / 100000000 : ℚ) : ℝ) := by
    have h := hR.2.2; rw [hNegNuV, Rat.cast_neg, h1e9Eq] at h
    exact le_trans h (le_trans (mul_le_mul_of_nonneg_left hExpNegLe1
      (q_nn_to_r (by decide +kernel))) (by rw [mul_one]; exact q_le_to_r (by decide +kernel)))
  have hRLo : c.rLo ≤ numerical64 r :=
    q_le_of_r_abs hRErr (le_trans (q_le_to_r hRLoChk) hExpNegNuLo)
  have hRHi : numerical64 r ≤ c.rHi :=
    q_ge_of_r_abs hRErr hExpNegNuHi
  have hThLoR : ((1339 / 10000 : ℚ) : ℝ) ≤ (numerical64 theta : ℝ) := q_le_to_r hThLo
  have hThHiR : (numerical64 theta : ℝ) ≤ ((1371 / 10000 : ℚ) : ℝ) := q_le_to_r hThHi
  have hThNN : (0 : ℝ) ≤ (numerical64 theta : ℝ) :=
    le_trans (q_nn_to_r (by decide +kernel)) hThLoR
  have hThLe14 : (numerical64 theta : ℝ) ≤ ((14 / 100 : ℚ) : ℝ) :=
    le_trans hThHiR (q_le_to_r (by decide +kernel))
  have hSC := sincosWide_error_and_unit_circle theta hThF (by
    rw [abs_of_nonneg hThNN]
    have hQ := q_le_to_r (by decide +kernel : (1371 / 10000 : ℚ) ≤ 32768)
    rw [Rat.cast_ofNat] at hQ; exact le_trans hThHiR hQ)
  have hTrig := sin_cos_small_bounds hThNN (by
    have hQ := q_le_to_r (by decide +kernel : (1371 / 10000 : ℚ) ≤ 1)
    rw [Rat.cast_one] at hQ; exact le_trans hThHiR hQ)
  let sc := PortableTrig.sincosWide theta
  have hThSq : (numerical64 theta : ℝ) ^ 2 ≤ ((14 / 100 : ℚ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ hThNN hThLe14 2
  have hThCu : (numerical64 theta : ℝ) ^ 3 ≤ ((14 / 100 : ℚ) : ℝ) ^ 3 :=
    pow_le_pow_left₀ hThNN hThLe14 3
  have hSinLoR : ((1334 / 10000 : ℚ) : ℝ) ≤ Real.sin (numerical64 theta : ℝ) := by
    have h1 := sub_le_sub hThLoR (div_le_div_of_nonneg_right hThCu r_0_le_6)
    have hQ : ((1334 / 10000 : ℚ) : ℝ) ≤
        ((1339 / 10000 : ℚ) : ℝ) - ((14 / 100 : ℚ) : ℝ) ^ 3 / 6 := by
      rw [← Rat.cast_pow, ← Rat.cast_ofNat (n := 6), ← Rat.cast_div, ← Rat.cast_sub]
      exact q_le_to_r (by decide +kernel)
    exact le_trans hQ (le_trans h1 hTrig.2.2.1)
  have hCosLoR : ((9902 / 10000 : ℚ) : ℝ) ≤ Real.cos (numerical64 theta : ℝ) := by
    have h1 := sub_le_sub_left (div_le_div_of_nonneg_right hThSq r_0_le_2) (1 : ℝ)
    have hQ : ((9902 / 10000 : ℚ) : ℝ) ≤ 1 - ((14 / 100 : ℚ) : ℝ) ^ 2 / 2 := by
      rw [← Rat.cast_one, ← Rat.cast_pow, ← Rat.cast_ofNat (n := 2), ← Rat.cast_div, ← Rat.cast_sub]
      exact q_le_to_r (by decide +kernel)
    exact le_trans hQ (le_trans h1 hTrig.1)
  have hCosHiR : Real.cos (numerical64 theta : ℝ) ≤ ((992 / 1000 : ℚ) : ℝ) := by
    have hSinSq : ((1334 / 10000 : ℚ) : ℝ) ^ 2 ≤ Real.sin (numerical64 theta : ℝ) ^ 2 :=
      pow_le_pow_left₀ (q_nn_to_r (by decide +kernel)) hSinLoR 2
    have hCosSq : Real.cos (numerical64 theta : ℝ) ^ 2 ≤ ((992 / 1000 : ℚ) : ℝ) ^ 2 := by
      rw [eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq (numerical64 theta : ℝ))]
      have hQ : 1 - ((1334 / 10000 : ℚ) : ℝ) ^ 2 ≤ ((992 / 1000 : ℚ) : ℝ) ^ 2 := by
        have h := q_le_to_r (by decide +kernel :
          (1 : ℚ) - (1334 / 10000) ^ 2 ≤ (992 / 1000) ^ 2)
        rwa [Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_pow] at h
      exact le_trans (sub_le_sub_left hSinSq 1) hQ
    exact le_of_sq_le_sq hCosSq (q_nn_to_r (by decide +kernel))
  have hSCEps : (1 / 1000000000 : ℝ) ≤ ((1 / 100000000 : ℚ) : ℝ) :=
    h1e9Eq.symm ▸ q_le_to_r (by decide +kernel)
  have hCosLo : (990 / 1000 : ℚ) ≤ numerical64 sc.1 :=
    q_le_of_r_abs (le_trans hSC.2.2.1 hSCEps) (le_trans (q_le_to_r (by decide +kernel)) hCosLoR)
  have hCosHi : numerical64 sc.1 ≤ 993 / 1000 :=
    q_ge_of_r_abs (le_trans hSC.2.2.1 hSCEps) (le_trans hCosHiR (q_le_to_r (by decide +kernel)))
  have hSinLo : (133 / 1000 : ℚ) ≤ numerical64 sc.2 :=
    q_le_of_r_abs (le_trans hSC.2.2.2.1 hSCEps) (le_trans (q_le_to_r (by decide +kernel)) hSinLoR)
  have hSinHi : numerical64 sc.2 ≤ 138 / 1000 :=
    q_ge_of_r_abs (le_trans hSC.2.2.2.1 hSCEps)
      (le_trans hTrig.2.2.2 (le_trans hThHiR (q_le_to_r (by decide +kernel))))
  have hGM := b64_mul_pos_interval r sc.1 hR.1 hSC.1 c.gLo c.gHi
    hRLoNN (by decide +kernel) hRLo hRHi hCosLo hCosHi
    (le_trans (mul_le_mul_of_nonneg_right hRHi1 (by decide +kernel)) (by decide +kernel))
    hGLoChk hGHiChk
  have hPM := b64_mul_pos_interval r sc.2 hR.1 hSC.2.1 c.phiLo c.phiHi
    hRLoNN (by decide +kernel) hRLo hRHi hSinLo hSinHi
    (le_trans (mul_le_mul_of_nonneg_right hRHi1 (by decide +kernel)) (by decide +kernel))
    hPhiLoChk hPhiHiChk
  have h2Nu := b64_mul_pos_interval PortableTrig.two64 nu b64_two_fin hNuF
    (2 * c.nuLo - 1 / 1000000) (2 * c.nuHi + 1 / 1000000)
    (by decide +kernel) hNuLo0 (le_of_eq b64_two_num.symm) (le_of_eq b64_two_num)
    hNuLo hNuHi
    (le_trans (mul_le_mul_of_nonneg_left hNuHi5 (by decide +kernel)) (by decide +kernel))
    (by linarith) (by linarith)
  let twoNu := PortableTrig.two64.mul nu
  have hS := expm1NegWide_error twoNu h2Nu.1 (le_trans h2NuLo0 h2Nu.2.1)
  let s := PortableTrig.expm1NegWide twoNu
  have hSErr : |(numerical64 s : ℝ) - (1 - Real.exp (-(numerical64 twoNu : ℝ)))| ≤
      ((1 / 100000000 : ℚ) : ℝ) := by
    have hQ : (1 / 100000000 : ℝ) = ((1 / 100000000 : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact hQ ▸ hS.2.2.2
  have h2NuHiNN : 0 ≤ 2 * c.nuHi + 1 / 1000000 :=
    le_trans h2NuLo0 (le_trans h2Nu.2.1 h2Nu.2.2)
  have hExp2Lo : ((c.eq16 ^ 2 : ℚ) : ℝ) ≤ Real.exp (-(numerical64 twoNu : ℝ)) :=
    exp_neg_lower_pow32 (q_le_to_r h2Nu.2.2) h2NuHiNN hEq1NN hEq4NN hEq16NN hEq1 hEq4 hEq16
  have hExp2HiInv : Real.exp (-(numerical64 twoNu : ℝ)) ≤ 1 / ((c.ep16 ^ 2 : ℚ) : ℝ) :=
    exp_neg_upper_pow32 (q_le_to_r h2Nu.2.1) h2NuLo0 hEp1Pos hEp4Pos hEp16Pos hEp1 hEp4 hEp16
  have hSLoR : (c.sLo : ℝ) ≤ (numerical64 s : ℝ) := by
    have hPos : (0 : ℝ) < ((c.ep16 ^ 2 : ℚ) : ℝ) := q_pos_to_r (pow_pos hEp16Pos 2)
    have hExpHi : Real.exp (-(numerical64 twoNu : ℝ)) ≤
        ((1 - c.sLo - 1 / 100000000 : ℚ) : ℝ) := by
      have hInv : 1 / ((c.ep16 ^ 2 : ℚ) : ℝ) ≤ ((1 - c.sLo - 1 / 100000000 : ℚ) : ℝ) := by
        rw [div_le_iff₀ hPos]
        have hC := q_le_to_r hSLoChk; rwa [Rat.cast_mul, Rat.cast_one] at hC
      exact le_trans hExp2HiInv hInv
    have h1 : 1 - Real.exp (-(numerical64 twoNu : ℝ)) - ((1 / 100000000 : ℚ) : ℝ) ≤
        (numerical64 s : ℝ) := by
      rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hSErr).1
    have hSub := sub_le_sub_right (sub_le_sub_left hExpHi (1 : ℝ)) ((1 / 100000000 : ℚ) : ℝ)
    have hEq : (c.sLo : ℝ) =
        1 - ((1 - c.sLo - 1 / 100000000 : ℚ) : ℝ) - ((1 / 100000000 : ℚ) : ℝ) := by
      rw [Rat.cast_sub, Rat.cast_sub, Rat.cast_one]; ring
    exact hEq ▸ le_trans hSub h1
  have hSHiR : (numerical64 s : ℝ) ≤ (c.sHi : ℝ) := by
    have hAdd := add_le_add (sub_le_sub_left hExp2Lo (1 : ℝ)) (le_refl ((1 / 100000000 : ℚ) : ℝ))
    have hQ := q_le_to_r hSHiChk
    rw [Rat.cast_add, Rat.cast_sub, Rat.cast_one] at hQ
    exact le_trans (sub_le_iff_le_add'.mp (abs_le.mp hSErr).2) (le_trans hAdd hQ)
  have hG := sqrtWide_normal_error s hS.1
    (by
      have hQ := q_le_to_r hSLoPow; rw [r_zpow_cast] at hQ
      exact le_trans (zpow_le_zpow_right₀ one_le_two (by decide)) (le_trans hQ hSLoR))
    (by
      have hQ := q_le_to_r hSHi1; rw [Rat.cast_one] at hQ
      exact le_trans hSHiR (le_trans hQ (by
        have h0 : (1 : ℝ) = (2 : ℝ) ^ (0 : Int) := by rw [zpow_zero]
        rw [h0]; exact zpow_le_zpow_right₀ one_le_two (by decide))))
  have hSqrtLo : (c.sqLoMid : ℝ) ≤ Real.sqrt (numerical64 s : ℝ) := by
    have hSq : (c.sqLoMid : ℝ) ^ 2 ≤ (numerical64 s : ℝ) := by
      rw [← Rat.cast_pow]; exact le_trans (q_le_to_r hSqLoSq) hSLoR
    have h := Real.sqrt_le_sqrt hSq
    rwa [Real.sqrt_sq (q_nn_to_r hSqLoNN)] at h
  have hSqrtHi : Real.sqrt (numerical64 s : ℝ) ≤ (c.sqHiMid : ℝ) := by
    have hSq : (numerical64 s : ℝ) ≤ (c.sqHiMid : ℝ) ^ 2 := by
      rw [← Rat.cast_pow]; exact le_trans hSHiR (q_le_to_r hSqHiSq)
    have h := Real.sqrt_le_sqrt hSq
    rwa [Real.sqrt_sq (q_nn_to_r hSqHiNN)] at h
  have hGEps : |(numerical64 (PortableTrig.sqrtWide s) : ℝ) -
      Real.sqrt (numerical64 s : ℝ)| ≤ ((1 / 1000000000 : ℚ) : ℝ) :=
    le_trans hG.2.2
      (le_trans (mul_le_mul_of_nonneg_left hSqrtHi (zpow_nonneg r_0_le_2 _))
        (r_cast_mul_zpow_le hSqEps))
  have hGamLo : c.gamLo ≤ numerical64 (PortableTrig.sqrtWide s) :=
    q_le_of_r_abs hGEps (le_trans (q_le_to_r hGamLoChk) hSqrtLo)
  have hGamHi : numerical64 (PortableTrig.sqrtWide s) ≤ c.gamHi :=
    q_ge_of_r_abs hGEps (le_trans hSqrtHi (q_le_to_r (le_sub_iff_add_le.mpr hGamHiChk)))
  exact ⟨hGM.1, hGM.2.1, hGM.2.2, hPM.1, hPM.2.1, hPM.2.2, hG.1, hGamLo, hGamHi⟩

private theorem v2InitialRtuDyn_cert_aux (u : Fin 8)
    (hSat : Portable.expSaturation (v2InitialNuLog u.val).value = none)
    (hExpB : ((v2UnitDynCert u).expLo : ℝ) ≤
        Real.exp (numerical32 (v2InitialNuLog u.val).value : ℝ) ∧
      Real.exp (numerical32 (v2InitialNuLog u.val).value : ℝ) ≤ ((v2UnitDynCert u).expHi : ℝ))
    (hCert : unitDynCertValid (v2UnitDynCert u) = true) :
    let dyn := UnitDynamics.compute (v2InitialNuLog u.val) ThetaLogParam.default
    let c := v2UnitDynCert u
    dyn.g.Finite ∧ c.gLo ≤ numerical64 dyn.g ∧ numerical64 dyn.g ≤ c.gHi ∧
    dyn.phi.Finite ∧ c.phiLo ≤ numerical64 dyn.phi ∧ numerical64 dyn.phi ≤ c.phiHi ∧
    dyn.gamma.Finite ∧ c.gamLo ≤ numerical64 dyn.gamma ∧ numerical64 dyn.gamma ≤ c.gamHi := by
  have hD := of_decide_eq_true hCert
  have hSatTh : Portable.expSaturation ThetaLogParam.default.value = none := rfl
  have hExpNu := exp_admitted_wide_rel_error (v2InitialNuLog u.val).value hSat
  have hExpTh := exp_admitted_wide_rel_error ThetaLogParam.default.value hSatTh
  have hNuEq := Portable.expWide_eq_spec (v2InitialNuLog u.val).value
  have hThEq := Portable.expWide_eq_spec ThetaLogParam.default.value
  dsimp only at hExpNu hExpTh
  rw [← hNuEq] at hExpNu; rw [← hThEq] at hExpTh
  let nu := Portable.expWide (v2InitialNuLog u.val).value
  let theta := Portable.expWide ThetaLogParam.default.value
  have hThVal : numerical32 ThetaLogParam.default.value = -2 := by decide +kernel
  have hE2 := exp_neg2_tight
  have hNuErr : |(numerical64 nu : ℝ) - Real.exp (numerical32 (v2InitialNuLog u.val).value : ℝ)| ≤
      ((1 / 1000000 : ℚ) : ℝ) :=
    le_trans hExpNu.2.2
      (le_trans (mul_le_mul_of_nonneg_left hExpB.2 (zpow_nonneg r_0_le_2 _))
        (r_cast_mul_zpow_le hD.2.2.2.2.1))
  have hThErr : |(numerical64 theta : ℝ) - Real.exp (-2 : ℝ)| ≤ ((1 / 1000000000 : ℚ) : ℝ) := by
    have h := hExpTh.2.2; rw [hThVal, Rat.cast_neg, Rat.cast_ofNat] at h
    exact le_trans h (le_trans (mul_le_mul_of_nonneg_left hE2.2 (zpow_nonneg r_0_le_2 _))
      (r_cast_mul_zpow_le (by decide +kernel)))
  have hNuLo : (v2UnitDynCert u).nuLo ≤ numerical64 nu :=
    q_le_of_r_abs hNuErr (le_trans (q_le_to_r hD.2.2.1) hExpB.1)
  have hNuHi : numerical64 nu ≤ (v2UnitDynCert u).nuHi :=
    q_ge_of_r_abs hNuErr (le_trans hExpB.2 (q_le_to_r hD.2.2.2.1))
  have hThLo : (1339 / 10000 : ℚ) ≤ numerical64 theta :=
    q_le_of_r_abs hThErr (le_trans (q_le_to_r (by decide +kernel)) hE2.1)
  have hThHi : numerical64 theta ≤ 1371 / 10000 :=
    q_ge_of_r_abs hThErr (le_trans hE2.2 (q_le_to_r (by decide +kernel)))
  dsimp only
  unfold UnitDynamics.compute
  dsimp only
  exact rtu_dyn_tail_cert (v2UnitDynCert u) hCert nu theta hExpNu.1 hExpTh.1 hNuLo hNuHi hThLo hThHi

theorem v2InitialRtuDyn_tight_bounds (u : Fin 8) :
    let dyn := UnitDynamics.compute (v2InitialNuLog u.val) ThetaLogParam.default
    let c := v2UnitDynCert u
    dyn.g.Finite ∧ c.gLo ≤ numerical64 dyn.g ∧ numerical64 dyn.g ≤ c.gHi ∧
    dyn.phi.Finite ∧ c.phiLo ≤ numerical64 dyn.phi ∧ numerical64 dyn.phi ≤ c.phiHi ∧
    dyn.gamma.Finite ∧ c.gamLo ≤ numerical64 dyn.gamma ∧ numerical64 dyn.gamma ≤ c.gamHi := by
  fin_cases u
  · refine v2InitialRtuDyn_cert_aux ⟨0, by decide⟩ rfl ?_ (by decide +kernel)
    have hV : numerical32 (v2InitialNuLog 0).value = (6 : ℚ) / 4 := by decide +kernel
    rw [hV]
    exact exp_quarter_pos_tight 6 _ _ (by decide +kernel) (by decide +kernel)
  · refine v2InitialRtuDyn_cert_aux ⟨1, by decide⟩ rfl ?_ (by decide +kernel)
    have hV : numerical32 (v2InitialNuLog 1).value = (4 : ℚ) / 4 := by decide +kernel
    rw [hV]
    exact exp_quarter_pos_tight 4 _ _ (by decide +kernel) (by decide +kernel)
  · refine v2InitialRtuDyn_cert_aux ⟨2, by decide⟩ rfl ?_ (by decide +kernel)
    have hV : numerical32 (v2InitialNuLog 2).value = (2 : ℚ) / 4 := by decide +kernel
    rw [hV]
    exact exp_quarter_pos_tight 2 _ _ (by decide +kernel) (by decide +kernel)
  · refine v2InitialRtuDyn_cert_aux ⟨3, by decide⟩ rfl ?_ (by decide +kernel)
    have hV : numerical32 (v2InitialNuLog 3).value = (1 : ℚ) / 4 := by decide +kernel
    rw [hV]
    exact exp_quarter_pos_tight 1 _ _ (by decide +kernel) (by decide +kernel)
  · refine v2InitialRtuDyn_cert_aux ⟨4, by decide⟩ rfl ?_ (by decide +kernel)
    have hV : numerical32 (v2InitialNuLog 4).value = -((2 : ℚ) / 4) := by decide +kernel
    rw [hV]
    exact exp_quarter_neg_tight 2 _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · refine v2InitialRtuDyn_cert_aux ⟨5, by decide⟩ rfl ?_ (by decide +kernel)
    have hV : numerical32 (v2InitialNuLog 5).value = -((4 : ℚ) / 4) := by decide +kernel
    rw [hV]
    exact exp_quarter_neg_tight 4 _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · refine v2InitialRtuDyn_cert_aux ⟨6, by decide⟩ rfl ?_ (by decide +kernel)
    have hV : numerical32 (v2InitialNuLog 6).value = -((6 : ℚ) / 4) := by decide +kernel
    rw [hV]
    exact exp_quarter_neg_tight 6 _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
  · refine v2InitialRtuDyn_cert_aux ⟨7, by decide⟩ rfl ?_ (by decide +kernel)
    have hV : numerical32 (v2InitialNuLog 7).value = -((10 : ℚ) / 4) := by decide +kernel
    rw [hV]
    exact exp_quarter_neg_tight 10 _ _ (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

theorem hasDerivAt_realTanh (x : ℝ) : HasDerivAt realTanh (1 - (realTanh x) ^ 2) x := by
  have hFn : realTanh = fun y => (1 - Real.exp (-(2 * y))) / (1 + Real.exp (-(2 * y))) :=
    funext realTanh_eq_neg_exp
  rw [hFn]
  have hArg : HasDerivAt (fun y : ℝ => -(2 * y)) (-2) x := by
    have h1 := ((hasDerivAt_id' x).const_mul (2 : ℝ)).neg
    rw [mul_one] at h1; exact h1
  have hE : HasDerivAt (fun y : ℝ => Real.exp (-(2 * y))) (Real.exp (-(2 * x)) * -2) x :=
    hArg.exp
  have hNum : HasDerivAt (fun y : ℝ => 1 - Real.exp (-(2 * y)))
      (-(Real.exp (-(2 * x)) * -2)) x := hE.const_sub 1
  have hDen : HasDerivAt (fun y : ℝ => 1 + Real.exp (-(2 * y)))
      (Real.exp (-(2 * x)) * -2) x := hE.const_add 1
  have hPos : 1 + Real.exp (-(2 * x)) ≠ 0 := ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))
  have hDiv := hNum.div hDen hPos
  have hEq : (-(Real.exp (-(2 * x)) * -2) * (1 + Real.exp (-(2 * x))) -
      (1 - Real.exp (-(2 * x))) * (Real.exp (-(2 * x)) * -2)) /
      (1 + Real.exp (-(2 * x))) ^ 2 =
      1 - ((1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x)))) ^ 2 := by
    rw [div_pow, one_sub_div (pow_ne_zero 2 hPos)]
    congr 1
    let e := Real.exp (-(2 * x))
    change -(e * -2) * (1 + e) - (1 - e) * (e * -2) = (1 + e) ^ 2 - (1 - e) ^ 2
    rw [sq_sub_sq, mul_neg, neg_neg, mul_neg, sub_neg_eq_add, mul_comm (1 - e), ← mul_add,
      show (1 + e) + (1 - e) = 2 from by
        rw [← add_sub_assoc, add_right_comm 1 e 1, one_add_one_eq_two, add_sub_cancel_right],
      show (1 + e) - (1 - e) = e * 2 from by rw [mul_two]; abel, mul_comm]
  exact hEq ▸ hDiv

theorem realTanh_mono {a b : ℝ} (hab : a ≤ b) : realTanh a ≤ realTanh b :=
  realTanh_strictMono.monotone hab

theorem realTanh_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ realTanh u :=
  realTanh_nonneg_of_nonneg hu

private theorem realTanh_zero : realTanh 0 = 0 := by
  rw [realTanh_eq_neg_exp, mul_zero, neg_zero, Real.exp_zero, sub_self, zero_div]

theorem realTanh_le_self {u : ℝ} (hu : 0 ≤ u) : realTanh u ≤ u := by
  have hMono : MonotoneOn (fun x => x - realTanh x) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.sub (continuous_iff_continuousAt.mpr fun x =>
        (hasDerivAt_realTanh x).continuousAt)).continuousOn
    · exact fun x _ => ((hasDerivAt_id' x).sub (hasDerivAt_realTanh x)).differentiableAt
        |>.differentiableWithinAt
    · intro x _
      have hD : HasDerivAt (fun y => y - realTanh y) (1 - (1 - (realTanh x) ^ 2)) x :=
        (hasDerivAt_id' x).sub (hasDerivAt_realTanh x)
      rw [hD.deriv, sub_sub_cancel]; exact sq_nonneg _
  have h0 := hMono (le_refl (0 : ℝ)) hu hu
  dsimp only at h0
  rw [realTanh_zero, sub_zero] at h0
  exact sub_nonneg.mp h0

theorem realTanh_one_lipschitz_zero (x : ℝ) : |realTanh x| ≤ |x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg (realTanh_nonneg hx), abs_of_nonneg hx]
    exact realTanh_le_self hx
  · have hxLt : x < 0 := lt_of_not_ge hx
    have hNeg : 0 ≤ -x := le_of_lt (neg_pos.mpr hxLt)
    have h1 := realTanh_le_self hNeg
    rw [realTanh_odd] at h1
    have hTNeg : realTanh x ≤ 0 := by
      have h := realTanh_nonneg hNeg; rw [realTanh_odd] at h; exact neg_nonneg.mp h
    rw [abs_of_nonpos hTNeg, abs_of_neg hxLt]
    exact h1

theorem realTanh_ge_sub_cube {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 3 ≤ realTanh u := by
  have hMono : MonotoneOn (fun x => realTanh x - (x - x ^ 3 / 3)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_iff_continuousAt.mpr fun x =>
        (hasDerivAt_realTanh x).continuousAt).sub
        (continuous_id.sub ((continuous_pow 3).div_const 3))).continuousOn
    · exact fun x _ => ((hasDerivAt_realTanh x).sub ((hasDerivAt_id' x).sub
        ((hasDerivAt_pow 3 x).div_const 3))).differentiableAt.differentiableWithinAt
    · intro x _
      have h3' : ((3 : Nat) : ℝ) * x ^ (3 - 1) / 3 = x ^ 2 := by
        rw [Nat.cast_ofNat, mul_div_cancel_left₀ _ three_ne_zero]
      have hD : HasDerivAt (fun y => realTanh y - (y - y ^ 3 / 3))
          (1 - (realTanh x) ^ 2 - (1 - x ^ 2)) x :=
        (hasDerivAt_realTanh x).sub
          ((hasDerivAt_id' x).sub (h3' ▸ ((hasDerivAt_pow 3 x).div_const 3)))
      rw [hD.deriv, sub_sub_sub_cancel_left]
      exact sub_nonneg.mpr (sq_le_sq.mpr (realTanh_one_lipschitz_zero x))
  have h0 := hMono (le_refl (0 : ℝ)) hu hu
  dsimp only at h0
  rw [realTanh_zero, zero_pow three_ne_zero, zero_div, sub_self, sub_self] at h0
  exact sub_nonneg.mp h0

theorem realTanh_ge_of_exp_ge {u e : ℝ} (hE : e ≤ Real.exp (2 * u)) (he : 1 ≤ e) :
    (e - 1) / (e + 1) ≤ realTanh u := by
  rw [realTanh_eq_neg_exp]
  have hePos : (0 : ℝ) < e := lt_of_lt_of_le zero_lt_one he
  have hInv : Real.exp (-(2 * u)) ≤ 1 / e := by
    rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le hePos hE
  have hDen1 : (0 : ℝ) < e + 1 := add_pos hePos zero_lt_one
  have hDen2 : (0 : ℝ) < 1 + Real.exp (-(2 * u)) := add_pos zero_lt_one (Real.exp_pos _)
  rw [div_le_div_iff₀ hDen1 hDen2]
  have hMul : Real.exp (-(2 * u)) * e ≤ 1 := (le_div_iff₀ hePos).mp hInv
  have hDiff : (1 - Real.exp (-(2 * u))) * (e + 1) - (e - 1) * (1 + Real.exp (-(2 * u))) =
      2 * (1 - Real.exp (-(2 * u)) * e) := by
    rw [sub_mul, one_mul, mul_add, mul_one, sub_mul, one_mul, mul_add, mul_one,
      mul_comm e (Real.exp (-(2 * u))), two_mul (1 - Real.exp (-(2 * u)) * e)]
    abel
  exact sub_nonneg.mp (hDiff ▸ mul_nonneg r_0_le_2 (sub_nonneg.mpr hMul))

theorem realTanh_le_of_exp_neg_ge {u e : ℝ} (hE : e ≤ Real.exp (-(2 * u))) (he : 0 ≤ e) :
    realTanh u ≤ (1 - e) / (1 + e) := by
  rw [realTanh_eq_neg_exp]
  have hDen1 : (0 : ℝ) < 1 + Real.exp (-(2 * u)) := add_pos zero_lt_one (Real.exp_pos _)
  have hDen2 : (0 : ℝ) < 1 + e := add_pos_of_pos_of_nonneg zero_lt_one he
  rw [div_le_div_iff₀ hDen1 hDen2]
  have hDiff : (1 - e) * (1 + Real.exp (-(2 * u))) - (1 - Real.exp (-(2 * u))) * (1 + e) =
      2 * (Real.exp (-(2 * u)) - e) := by ring
  exact sub_nonneg.mp (hDiff ▸ mul_nonneg r_0_le_2 (sub_nonneg.mpr hE))

theorem realTanh_val_ge_cert {u p1 lo : ℚ} (hu : 0 ≤ u) (hp1Ge1 : 1 ≤ p1)
    (hp1 : p1 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24)
    (hCheck : 1 + lo ≤ p1 ^ 2 * (1 - lo)) :
    (lo : ℝ) ≤ realTanh (u : ℝ) := by
  have hExp1 : (p1 : ℝ) ≤ Real.exp (u : ℝ) := by
    have hQ := q_le_to_r hp1
    rw [Rat.cast_add, Rat.cast_add, Rat.cast_add, Rat.cast_add, Rat.cast_one,
      Rat.cast_div, Rat.cast_div, Rat.cast_div, Rat.cast_pow, Rat.cast_pow, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_ofNat] at hQ
    exact le_trans hQ (exp_taylor4_ge (u : ℝ) (q_nn_to_r hu))
  have hp1R : (1 : ℝ) ≤ (p1 : ℝ) := by simpa only [Rat.cast_one] using q_le_to_r hp1Ge1
  have hExp : ((p1 ^ 2 : ℚ) : ℝ) ≤ Real.exp (2 * (u : ℝ)) := by
    have h := pow_le_pow_left₀ (le_trans zero_le_one hp1R) hExp1 2
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, ← Rat.cast_pow] at h; exact h
  have hGe1 : (1 : ℝ) ≤ ((p1 ^ 2 : ℚ) : ℝ) := by
    rw [Rat.cast_pow]
    have h := pow_le_pow_left₀ zero_le_one hp1R 2; rwa [one_pow] at h
  have hT := realTanh_ge_of_exp_ge hExp hGe1
  have hDen : (0 : ℝ) < ((p1 ^ 2 : ℚ) : ℝ) + 1 :=
    add_pos (lt_of_lt_of_le zero_lt_one hGe1) zero_lt_one
  have hCmp : (lo : ℝ) ≤ (((p1 ^ 2 : ℚ) : ℝ) - 1) / (((p1 ^ 2 : ℚ) : ℝ) + 1) := by
    rw [le_div_iff₀ hDen]
    have hC := q_le_to_r hCheck
    rw [Rat.cast_add, Rat.cast_one, Rat.cast_mul, Rat.cast_sub, Rat.cast_one] at hC
    linarith
  exact le_trans hCmp hT

theorem realTanh_val_le_cert {u q1 q4 q8 hi : ℚ} (hu : 0 ≤ u)
    (hq1NN : 0 ≤ q1) (hq4NN : 0 ≤ q4) (hq8NN : 0 ≤ q8)
    (hq1 : q1 ≤ 1 - u / 8 + (u / 8) ^ 2 / 2 - (u / 8) ^ 3 / 6)
    (hq4 : q4 ≤ q1 ^ 4) (hq8 : q8 ≤ q4 ^ 2)
    (hCheck : 1 - q8 ^ 2 ≤ hi * (1 + q8 ^ 2)) :
    realTanh (u : ℝ) ≤ (hi : ℝ) := by
  have hyNN : (0 : ℝ) ≤ (u : ℝ) / 8 := div_nonneg (q_nn_to_r hu) (by norm_num)
  have hStep : (q1 : ℝ) ≤ Real.exp (-((u : ℝ) / 8)) := by
    have hQ := q_le_to_r hq1
    rw [Rat.cast_sub, Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_div,
      Rat.cast_div, Rat.cast_pow, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat,
      Rat.cast_ofNat] at hQ
    exact le_trans hQ (exp_neg_taylor3_le hyNN)
  have hP4 : (q4 : ℝ) ≤ Real.exp (-((u : ℝ) / 2)) := by
    have h := pow_le_pow_left₀ (q_nn_to_r hq1NN) hStep 4
    rw [← Real.exp_nat_mul, ← Rat.cast_pow] at h
    have hArg : (4 : ℕ) * -((u : ℝ) / 8) = -((u : ℝ) / 2) := by push_cast; ring
    rw [hArg] at h; exact le_trans (q_le_to_r hq4) h
  have hP8 : (q8 : ℝ) ≤ Real.exp (-(u : ℝ)) := by
    have h := pow_le_pow_left₀ (q_nn_to_r hq4NN) hP4 2
    rw [← Real.exp_nat_mul, ← Rat.cast_pow] at h
    have hArg : (2 : ℕ) * -((u : ℝ) / 2) = -(u : ℝ) := by push_cast; ring
    rw [hArg] at h; exact le_trans (q_le_to_r hq8) h
  have hP16 : ((q8 ^ 2 : ℚ) : ℝ) ≤ Real.exp (-(2 * (u : ℝ))) := by
    have h := pow_le_pow_left₀ (q_nn_to_r hq8NN) hP8 2
    rw [← Real.exp_nat_mul, ← Rat.cast_pow] at h
    have hArg : (2 : ℕ) * -(u : ℝ) = -(2 * (u : ℝ)) := by push_cast; ring
    rwa [hArg] at h
  have hT := realTanh_le_of_exp_neg_ge hP16 (q_nn_to_r (sq_nonneg q8))
  have hDen : (0 : ℝ) < 1 + ((q8 ^ 2 : ℚ) : ℝ) :=
    add_pos_of_pos_of_nonneg zero_lt_one (q_nn_to_r (sq_nonneg q8))
  have hCmp : (1 - ((q8 ^ 2 : ℚ) : ℝ)) / (1 + ((q8 ^ 2 : ℚ) : ℝ)) ≤ (hi : ℝ) := by
    rw [div_le_iff₀ hDen]
    have hC := q_le_to_r hCheck
    rw [Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_add, Rat.cast_one] at hC
    exact hC
  exact le_trans hT hCmp

theorem realTanh_mul_le {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) :
    realTanh (c * x) ≤ c * realTanh x := by
  have hContT : Continuous realTanh :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_realTanh t).continuousAt
  have hMono : MonotoneOn (fun t => c * realTanh t - realTanh (c * t)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_const.mul hContT).sub
        (hContT.comp (continuous_const.mul continuous_id))).continuousOn
    · intro t _
      have h1 : HasDerivAt (fun s => c * realTanh s) (c * (1 - (realTanh t) ^ 2)) t :=
        (hasDerivAt_realTanh t).const_mul c
      have h2 : HasDerivAt (fun s => realTanh (c * s)) ((1 - (realTanh (c * t)) ^ 2) * c) t := by
        have hLin : HasDerivAt (fun s => c * s) c t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
        exact (hasDerivAt_realTanh (c * t)).comp t hLin
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      have h1 : HasDerivAt (fun s => c * realTanh s) (c * (1 - (realTanh t) ^ 2)) t :=
        (hasDerivAt_realTanh t).const_mul c
      have h2 : HasDerivAt (fun s => realTanh (c * s)) ((1 - (realTanh (c * t)) ^ 2) * c) t := by
        have hLin : HasDerivAt (fun s => c * s) c t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
        exact (hasDerivAt_realTanh (c * t)).comp t hLin
      have hD : HasDerivAt (fun s => c * realTanh s - realTanh (c * s))
          (c * (1 - (realTanh t) ^ 2) - (1 - (realTanh (c * t)) ^ 2) * c) t := h1.sub h2
      rw [hD.deriv]
      have hEq : c * (1 - (realTanh t) ^ 2) - (1 - (realTanh (c * t)) ^ 2) * c =
          c * ((realTanh (c * t)) ^ 2 - (realTanh t) ^ 2) := by ring
      rw [hEq]
      have hLe : t ≤ c * t := by nlinarith
      have hTLe : realTanh t ≤ realTanh (c * t) := realTanh_mono hLe
      have hSq : (realTanh t) ^ 2 ≤ (realTanh (c * t)) ^ 2 :=
        pow_le_pow_left₀ (realTanh_nonneg (le_of_lt ht0)) hTLe 2
      exact mul_nonneg (le_trans zero_le_one hc) (sub_nonneg.mpr hSq)
  have h0 := hMono (le_refl (0 : ℝ)) hx hx
  dsimp only at h0
  rw [mul_zero, realTanh_zero, mul_zero, sub_zero] at h0
  exact sub_nonneg.mp h0

private theorem exp_sinh_mul_ge {c u : ℝ} (hc : 1 ≤ c) (hu : 0 ≤ u) :
    c * (Real.exp u - Real.exp (-u)) ≤ Real.exp (c * u) - Real.exp (-(c * u)) := by
  have hMono : MonotoneOn
      (fun t => (Real.exp (c * t) - Real.exp (-(c * t))) - c * (Real.exp t - Real.exp (-t)))
      (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).sub
        (continuous_const.mul
          (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)))).continuousOn
    · intro t _
      have hLin : HasDerivAt (fun s => c * s) c t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
      have hA := hLin.exp
      have hB := hLin.neg.exp
      have hC := Real.hasDerivAt_exp t
      have hD := (hasDerivAt_id' t).neg.exp
      exact ((hA.sub hB).sub ((hC.sub hD).const_mul c)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      have hLin : HasDerivAt (fun s => c * s) c t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
      have hD : HasDerivAt
          (fun s => Real.exp (c * s) - Real.exp (-(c * s)) - c * (Real.exp s - Real.exp (-s)))
          ((Real.exp (c * t) * c - Real.exp (-(c * t)) * -c) -
            c * (Real.exp t - Real.exp (-t) * -1)) t :=
        (hLin.exp.sub hLin.neg.exp).sub
          ((Real.hasDerivAt_exp t |>.sub (hasDerivAt_id' t).neg.exp).const_mul c)
      rw [hD.deriv]
      have hProd1 : Real.exp (c * t) * Real.exp (-((c + 1) * t)) = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hProd2 : Real.exp t * Real.exp (-((c + 1) * t)) = Real.exp (-(c * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hFact : (Real.exp (c * t) * c - Real.exp (-(c * t)) * -c) -
          c * (Real.exp t - Real.exp (-t) * -1) =
          c * ((Real.exp (c * t) - Real.exp t) * (1 - Real.exp (-((c + 1) * t)))) := by
        have h1 : (Real.exp (c * t) - Real.exp t) * (1 - Real.exp (-((c + 1) * t))) =
            Real.exp (c * t) - Real.exp (c * t) * Real.exp (-((c + 1) * t)) -
              Real.exp t + Real.exp t * Real.exp (-((c + 1) * t)) := by ring
        rw [h1, hProd1, hProd2]; ring
      rw [hFact]
      have hF1 : 0 ≤ Real.exp (c * t) - Real.exp t :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
      have hF2 : 0 ≤ 1 - Real.exp (-((c + 1) * t)) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
      exact mul_nonneg (le_trans zero_le_one hc) (mul_nonneg hF1 hF2)
  have h0 := hMono (le_refl (0 : ℝ)) hu hu
  dsimp only at h0
  rw [mul_zero, neg_zero, Real.exp_zero, sub_self, mul_zero, sub_self] at h0
  exact sub_nonneg.mp h0

private theorem realTanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < realTanh x := by
  rw [← realTanh_zero]; exact realTanh_strictMono hx

private theorem realTanh_deriv_ratio_nonneg {c t : ℝ} (hc : 1 ≤ c) (ht : 0 < t) :
    0 ≤ (1 - (realTanh t) ^ 2) * realTanh (c * t) -
      realTanh t * ((1 - (realTanh (c * t)) ^ 2) * c) := by
  have hS := exp_sinh_mul_ge hc (le_of_lt (mul_pos zero_lt_two ht))
  have hArg : c * (2 * t) = 2 * (c * t) := by ring
  rw [hArg] at hS
  have hIdent : ∀ y : ℝ,
      realTanh y * (Real.exp (2 * y) + 2 + Real.exp (-(2 * y))) =
        Real.exp (2 * y) - Real.exp (-(2 * y)) ∧
      (1 - (realTanh y) ^ 2) * (Real.exp (2 * y) + 2 + Real.exp (-(2 * y))) = 4 := fun y => by
    have hE : Real.exp (-(2 * y)) * Real.exp (2 * y) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hPos : 1 + Real.exp (-(2 * y)) ≠ 0 := ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))
    rw [realTanh_eq_neg_exp]
    constructor
    · field_simp [hPos]
      linear_combination -2 * hE
    · field_simp [hPos]
      linear_combination 4 * hE
  obtain ⟨hT1, hS1⟩ := hIdent t
  obtain ⟨hTc, hSc⟩ := hIdent (c * t)
  have hP1 : (0 : ℝ) < Real.exp (2 * t) + 2 + Real.exp (-(2 * t)) := by
    have := Real.exp_pos (2 * t); have := Real.exp_pos (-(2 * t)); linarith
  have hPc : (0 : ℝ) < Real.exp (2 * (c * t)) + 2 + Real.exp (-(2 * (c * t))) := by
    have := Real.exp_pos (2 * (c * t)); have := Real.exp_pos (-(2 * (c * t))); linarith
  have hScaled : 0 ≤ ((1 - (realTanh t) ^ 2) * realTanh (c * t) -
        realTanh t * ((1 - (realTanh (c * t)) ^ 2) * c)) *
      ((Real.exp (2 * t) + 2 + Real.exp (-(2 * t))) *
        (Real.exp (2 * (c * t)) + 2 + Real.exp (-(2 * (c * t))))) := by
    have hEq : ((1 - (realTanh t) ^ 2) * realTanh (c * t) -
          realTanh t * ((1 - (realTanh (c * t)) ^ 2) * c)) *
        ((Real.exp (2 * t) + 2 + Real.exp (-(2 * t))) *
          (Real.exp (2 * (c * t)) + 2 + Real.exp (-(2 * (c * t))))) =
        ((1 - (realTanh t) ^ 2) * (Real.exp (2 * t) + 2 + Real.exp (-(2 * t)))) *
          (realTanh (c * t) * (Real.exp (2 * (c * t)) + 2 + Real.exp (-(2 * (c * t))))) -
        c * ((1 - (realTanh (c * t)) ^ 2) *
          (Real.exp (2 * (c * t)) + 2 + Real.exp (-(2 * (c * t))))) *
          (realTanh t * (Real.exp (2 * t) + 2 + Real.exp (-(2 * t)))) := by ring
    rw [hEq, hS1, hTc, hSc, hT1]
    linarith
  exact nonneg_of_mul_nonneg_left hScaled (mul_pos hP1 hPc)

theorem realTanh_ratio_antitone {c x b : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) (hxb : x ≤ b) :
    realTanh (c * b) * realTanh x ≤ realTanh (c * x) * realTanh b := by
  rcases eq_or_lt_of_le hx with rfl | hxPos
  · rw [mul_zero, realTanh_zero, mul_zero, zero_mul]
  · have hbPos : 0 < b := lt_of_lt_of_le hxPos hxb
    have hcxPos : 0 < c * x := mul_pos (lt_of_lt_of_le zero_lt_one hc) hxPos
    have hcbPos : 0 < c * b := mul_pos (lt_of_lt_of_le zero_lt_one hc) hbPos
    have hMono : MonotoneOn (fun t => realTanh t / realTanh (c * t)) (Set.Ioi 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      · intro t ht
        have hctPos : 0 < c * t := mul_pos (lt_of_lt_of_le zero_lt_one hc) ht
        have hLin : HasDerivAt (fun s => c * s) c t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
        have hD := (hasDerivAt_realTanh t).div
          ((hasDerivAt_realTanh (c * t)).comp t hLin)
          (ne_of_gt (realTanh_pos_of_pos hctPos))
        exact hD.continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ioi] at ht
        have hctPos : 0 < c * t := mul_pos (lt_of_lt_of_le zero_lt_one hc) ht
        have hLin : HasDerivAt (fun s => c * s) c t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
        have hD := (hasDerivAt_realTanh t).div
          ((hasDerivAt_realTanh (c * t)).comp t hLin)
          (ne_of_gt (realTanh_pos_of_pos hctPos))
        exact hD.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ioi] at ht
        have hctPos : 0 < c * t := mul_pos (lt_of_lt_of_le zero_lt_one hc) ht
        have hLin : HasDerivAt (fun s => c * s) c t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
        have hD : HasDerivAt (fun s => realTanh s / realTanh (c * s))
            (((1 - (realTanh t) ^ 2) * realTanh (c * t) -
              realTanh t * ((1 - (realTanh (c * t)) ^ 2) * c)) /
              (realTanh (c * t)) ^ 2) t :=
          (hasDerivAt_realTanh t).div
            ((hasDerivAt_realTanh (c * t)).comp t hLin)
            (ne_of_gt (realTanh_pos_of_pos hctPos))
        rw [hD.deriv]
        exact div_nonneg (realTanh_deriv_ratio_nonneg hc ht) (sq_nonneg _)
    have hLe := hMono hxPos hbPos hxb
    dsimp only at hLe
    rw [div_le_div_iff₀ (realTanh_pos_of_pos hcxPos) (realTanh_pos_of_pos hcbPos)] at hLe
    linarith

theorem realTanh_val_ge {u lo : ℝ} (hu : 0 ≤ u)
    (hCheck : (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24) ^ 2 * (1 - lo) ≥ 1 + lo)
    (_hLoLt : lo < 1) : lo ≤ realTanh u := by
  let p : ℝ := 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24
  have hpGe1 : (1 : ℝ) ≤ p :=
    le_trans (le_add_of_nonneg_right hu)
      (le_trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg u) r_0_le_2))
        (le_trans (le_add_of_nonneg_right (div_nonneg (pow_nonneg hu 3) r_0_le_6))
          (le_add_of_nonneg_right (div_nonneg (pow_nonneg hu 4) r_0_le_24))))
  have hExp1 : p ≤ Real.exp u := exp_taylor4_ge u hu
  have hExp : p ^ 2 ≤ Real.exp (2 * u) := by
    have h1 := pow_le_pow_left₀ (le_trans zero_le_one hpGe1) hExp1 2
    rw [← Real.exp_nat_mul, Nat.cast_ofNat] at h1; exact h1
  have hGe1 : (1 : ℝ) ≤ p ^ 2 := by
    have h1 := pow_le_pow_left₀ zero_le_one hpGe1 2
    rwa [one_pow] at h1
  have h := realTanh_ge_of_exp_ge hExp hGe1
  have hDen : (0 : ℝ) < p ^ 2 + 1 := add_pos (lt_of_lt_of_le zero_lt_one hGe1) zero_lt_one
  have hCmp : lo ≤ (p ^ 2 - 1) / (p ^ 2 + 1) := by
    rw [le_div_iff₀ hDen]
    have hDiff : (p ^ 2 - 1) - lo * (p ^ 2 + 1) = p ^ 2 * (1 - lo) - (1 + lo) := by
      rw [mul_add, mul_sub, mul_one, mul_one, mul_comm lo (p ^ 2)]; abel
    exact sub_nonneg.mp (hDiff ▸ sub_nonneg.mpr hCheck)
  exact le_trans hCmp h

private def tanhMilliOk (nu nlo : Nat) : Bool :=
  let P : Nat := 24 * 1000 ^ 4 + 24 * nu * 1000 ^ 3 + 12 * nu ^ 2 * 1000 ^ 2 +
    4 * nu ^ 3 * 1000 + nu ^ 4
  decide (nlo < 1000 ∧ (1000 + nlo) * (24 * 1000 ^ 4) ^ 2 ≤ P ^ 2 * (1000 - nlo))

private theorem r_nat_div_sub (a b : Nat) (h : b ≤ a) :
    ((a - b : Nat) : ℝ) / 1000 = (a : ℝ) / 1000 - (b : ℝ) / 1000 := by
  rw [Nat.cast_sub h, sub_div]

private theorem r_milli_term_eq (nu k c m d : Nat) (hd : 0 < d)
    (hEq : 24 * 1000 ^ 4 = c * m * (1000 ^ k * d)) :
    ((nu : ℝ) / 1000) ^ k / (d : ℝ) =
      ((c * nu ^ k * m : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) := by
  rw [div_pow, div_div, div_eq_div_iff
    (mul_ne_zero (pow_ne_zero k (ne_of_gt r_0_lt_1000)) (ne_of_gt (Nat.cast_pos.mpr hd)))
    (ne_of_gt (Nat.cast_pos.mpr (by decide)))]
  change (nu : ℝ) ^ k * ((24 * 1000 ^ 4 : Nat) : ℝ) =
    ((c * nu ^ k * m : Nat) : ℝ) * (((1000 : Nat) : ℝ) ^ k * (d : ℝ))
  rw [← Nat.cast_pow nu, ← Nat.cast_pow 1000, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul]
  exact congrArg Nat.cast (by
    rw [Nat.mul_right_comm c (nu ^ k) m, Nat.mul_comm (c * m) (nu ^ k),
      Nat.mul_assoc (nu ^ k) (c * m), hEq])

private theorem r_milli_poly_eq (nu : Nat) :
    1 + (nu : ℝ) / 1000 + ((nu : ℝ) / 1000) ^ 2 / 2 + ((nu : ℝ) / 1000) ^ 3 / 6 +
      ((nu : ℝ) / 1000) ^ 4 / 24 =
      ((24 * 1000 ^ 4 + 24 * nu * 1000 ^ 3 + 12 * nu ^ 2 * 1000 ^ 2 +
        4 * nu ^ 3 * 1000 + nu ^ 4 : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) := by
  have hD : ((24 * 1000 ^ 4 : Nat) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (by decide))
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, add_div, add_div, add_div, add_div]
  have h0 : (1 : ℝ) = ((24 * 1000 ^ 4 : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) :=
    (div_self hD).symm
  have h1 : (nu : ℝ) / 1000 = ((24 * nu * 1000 ^ 3 : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) := by
    have h := r_milli_term_eq nu 1 24 ((1000 : Nat) ^ (3 : Nat)) 1 (by decide) rfl
    rw [pow_one ((nu : ℝ) / 1000), Nat.cast_one, div_one, Nat.pow_one] at h; exact h
  have h2 : ((nu : ℝ) / 1000) ^ 2 / 2 =
      ((12 * nu ^ 2 * 1000 ^ 2 : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) := by
    change ((nu : ℝ) / 1000) ^ 2 / ((2 : Nat) : ℝ) = _
    exact r_milli_term_eq nu 2 12 ((1000 : Nat) ^ (2 : Nat)) 2 (by decide) rfl
  have h3 : ((nu : ℝ) / 1000) ^ 3 / 6 =
      ((4 * nu ^ 3 * 1000 : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) := by
    change ((nu : ℝ) / 1000) ^ 3 / ((6 : Nat) : ℝ) = _
    exact r_milli_term_eq nu 3 4 1000 6 (by decide) rfl
  have h4 : ((nu : ℝ) / 1000) ^ 4 / 24 =
      ((nu ^ 4 : Nat) : ℝ) / ((24 * 1000 ^ 4 : Nat) : ℝ) := by
    have h := r_milli_term_eq nu 4 1 1 24 (by decide) rfl
    rw [Nat.one_mul, Nat.mul_one] at h
    exact h
  rw [h4, h3, h2, h1, h0]

private theorem realTanh_milli_ge (nu nlo : Nat) (hOk : tanhMilliOk nu nlo = true) :
    (nlo : ℝ) / 1000 ≤ realTanh ((nu : ℝ) / 1000) := by
  have hDec : nlo < 1000 ∧
      (1000 + nlo) * (24 * 1000 ^ 4) ^ 2 ≤
        (24 * 1000 ^ 4 + 24 * nu * 1000 ^ 3 + 12 * nu ^ 2 * 1000 ^ 2 +
          4 * nu ^ 3 * 1000 + nu ^ 4) ^ 2 * (1000 - nlo) :=
    of_decide_eq_true hOk
  have hU : (0 : ℝ) ≤ (nu : ℝ) / 1000 := div_nonneg (Nat.cast_nonneg nu) (le_of_lt r_0_lt_1000)
  have hLoLt : (nlo : ℝ) / 1000 < 1 :=
    (div_lt_one r_0_lt_1000).mpr ((Nat.cast_lt (α := ℝ)).mpr hDec.1)
  have hIneqR : ((1000 + nlo : Nat) : ℝ) * ((24 * 1000 ^ 4 : Nat) : ℝ) ^ 2 ≤
      ((24 * 1000 ^ 4 + 24 * nu * 1000 ^ 3 + 12 * nu ^ 2 * 1000 ^ 2 +
        4 * nu ^ 3 * 1000 + nu ^ 4 : Nat) : ℝ) ^ 2 * ((1000 - nlo : Nat) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hDec.2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at h
    exact h
  rw [Nat.cast_add, Nat.cast_sub (le_of_lt hDec.1), Nat.cast_ofNat] at hIneqR
  refine realTanh_val_ge hU ?_ hLoLt
  rw [r_milli_poly_eq]
  have hDPos : (0 : ℝ) < ((24 * 1000 ^ 4 : Nat) : ℝ) ^ 2 :=
    pow_pos ((Nat.cast_pos (α := ℝ)).mpr (by decide)) 2
  have hD : (0 : ℝ) < ((24 * 1000 ^ 4 : Nat) : ℝ) ^ 2 * 1000 := mul_pos hDPos r_0_lt_1000
  have hSub : 1 - (nlo : ℝ) / 1000 = ((1000 : ℝ) - (nlo : ℝ)) / 1000 := by
    rw [sub_div, div_self (ne_of_gt r_0_lt_1000)]
  have hAdd : 1 + (nlo : ℝ) / 1000 = ((1000 : ℝ) + (nlo : ℝ)) / 1000 := by
    rw [add_div, div_self (ne_of_gt r_0_lt_1000)]
  rw [hSub, hAdd, div_pow, div_mul_div_comm]
  have hScale : ((1000 : ℝ) + (nlo : ℝ)) / 1000 =
      (((1000 : ℝ) + (nlo : ℝ)) * ((24 * 1000 ^ 4 : Nat) : ℝ) ^ 2) /
      (((24 * 1000 ^ 4 : Nat) : ℝ) ^ 2 * 1000) := by
    rw [mul_comm (((24 * 1000 ^ 4 : Nat) : ℝ) ^ 2) (1000 : ℝ),
      mul_div_mul_right _ _ (ne_of_gt hDPos)]
  rw [hScale]
  exact div_le_div_of_nonneg_right hIneqR (le_of_lt hD)

private def tanhPieceOkGen (aM bM rM e2M e4M na nb m1 v1 m2 v2 : Nat) : Bool :=
  decide (e2M ≤ na ∧ e4M ≤ (rM * na) / 1000 ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
    aM * 10 ^ 7 + bM * 10 * nb ^ 2 ≤ (100 * v1 - 1) * (100 * v2 - 1)) &&
  tanhMilliOk (na - e2M) m1 &&
  tanhMilliOk (m1 - 3) v1 &&
  tanhMilliOk ((rM * na) / 1000 - e4M) m2 &&
  tanhMilliOk (m2 - 3) v2

private def tanhChainOk (aM bM rM e2M e4M : Nat) :
    Nat → Nat → List (Nat × Nat × Nat × Nat × Nat) → Bool
  | _, _, [] => false
  | na, nbEnd, [(nb, m1, v1, m2, v2)] =>
      decide (nbEnd ≤ nb) && tanhPieceOkGen aM bM rM e2M e4M na nb m1 v1 m2 v2
  | na, nbEnd, (nb, m1, v1, m2, v2) :: rest =>
      tanhPieceOkGen aM bM rM e2M e4M na nb m1 v1 m2 v2 &&
      tanhChainOk aM bM rM e2M e4M nb nbEnd rest

private theorem r_10_pow10_ne : ((10 : ℝ) ^ 10) ≠ 0 :=
  pow_ne_zero 10 (ne_of_gt (Nat.cast_pos.mpr (by decide : 0 < 10)))

private theorem r_sub_1e5_eq (v : Nat) :
    (v : ℝ) / 1000 - 1 / 100000 = (100 * (v : ℝ) - 1) / (10 : ℝ) ^ 5 := by
  have h105 : (10 : ℝ) ^ 5 = 100000 := by
    change ((10 : Nat) : ℝ) ^ 5 = ((100000 : Nat) : ℝ); rw [← Nat.cast_pow]; rfl
  have h100 : (100000 : ℝ) = 100 * 1000 := by
    change ((100000 : Nat) : ℝ) = ((100 : Nat) : ℝ) * ((1000 : Nat) : ℝ); rw [← Nat.cast_mul]
  rw [h105, sub_div, h100,
    mul_div_mul_left _ _ (ne_of_gt (Nat.cast_pos.mpr (by decide : 0 < 100)))]

private theorem r_quad_1e10_eq_gen (aM bM nb : Nat) :
    (aM : ℝ) / 1000 + ((bM : ℝ) / 1000) * ((nb : ℝ) / 1000) ^ 2 =
      ((aM : ℝ) * (10 : ℝ) ^ 7 + (bM : ℝ) * 10 * (nb : ℝ) ^ 2) / (10 : ℝ) ^ 10 := by
  have h10_10 : (10 : ℝ) ^ 10 ≠ 0 := r_10_pow10_ne
  field_simp [h10_10]
  ring

private theorem r_nat_mul_div_le (rM na : Nat) :
    (((rM * na) / 1000 : Nat) : ℝ) / 1000 ≤ ((rM : ℝ) / 1000) * ((na : ℝ) / 1000) := by
  have hLe : ((rM * na) / 1000) * 1000 ≤ rM * na := Nat.div_mul_le_self (rM * na) 1000
  have hR : ((((rM * na) / 1000 : Nat) : ℝ) * 1000) ≤ (rM : ℝ) * (na : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hLe
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [div_mul_div_comm]
  have hDiv := div_le_div_of_nonneg_right hR (by norm_num : (0 : ℝ) ≤ 1000 * 1000)
  have hL : ((((rM * na) / 1000 : Nat) : ℝ) * 1000) / (1000 * 1000) =
      (((rM * na) / 1000 : Nat) : ℝ) / 1000 := by
    rw [mul_div_mul_right _ _ (ne_of_gt r_0_lt_1000)]
  rwa [hL] at hDiv

private theorem tanh_piece_step_gen {t : ℝ} (aM bM rM e2M e4M na nb m1 v1 m2 v2 : Nat)
    (hOk : tanhPieceOkGen aM bM rM e2M e4M na nb m1 v1 m2 v2 = true)
    (hat : (na : ℝ) / 1000 ≤ t) (htb : t ≤ (nb : ℝ) / 1000) :
    (aM : ℝ) / 1000 + ((bM : ℝ) / 1000) * t ^ 2 ≤
      (realTanh (realTanh (t - (e2M : ℝ) / 1000) - 3 / 1000) - 1 / 100000) *
      (realTanh (realTanh (((rM : ℝ) / 1000) * t - (e4M : ℝ) / 1000) - 3 / 1000) - 1 / 100000) := by
  unfold tanhPieceOkGen at hOk
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hOk
  obtain ⟨⟨⟨⟨hBas, hT1⟩, hT2⟩, hT3⟩, hT4⟩ := hOk
  have hD : e2M ≤ na ∧ e4M ≤ (rM * na) / 1000 ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      aM * 10 ^ 7 + bM * 10 * nb ^ 2 ≤ (100 * v1 - 1) * (100 * v2 - 1) :=
    of_decide_eq_true hBas
  have ha1 : (m1 : ℝ) / 1000 ≤ realTanh (t - (e2M : ℝ) / 1000) := by
    have hGe := realTanh_milli_ge (na - e2M) m1 hT1
    rw [r_nat_div_sub _ _ hD.1] at hGe
    exact le_trans hGe (realTanh_mono (sub_le_sub_right hat _))
  have hv1 : (v1 : ℝ) / 1000 ≤ realTanh (realTanh (t - (e2M : ℝ) / 1000) - 3 / 1000) := by
    have hGe := realTanh_milli_ge (m1 - 3) v1 hT2
    rw [r_nat_div_sub _ _ hD.2.2.1, Nat.cast_ofNat] at hGe
    exact le_trans hGe (realTanh_mono (sub_le_sub_right ha1 _))
  have ha2 : (m2 : ℝ) / 1000 ≤ realTanh (((rM : ℝ) / 1000) * t - (e4M : ℝ) / 1000) := by
    have hGe := realTanh_milli_ge ((rM * na) / 1000 - e4M) m2 hT3
    rw [r_nat_div_sub _ _ hD.2.1] at hGe
    have hRnn : (0 : ℝ) ≤ (rM : ℝ) / 1000 :=
      div_nonneg (Nat.cast_nonneg rM) (le_of_lt r_0_lt_1000)
    have hArg : (((rM * na) / 1000 : Nat) : ℝ) / 1000 ≤ ((rM : ℝ) / 1000) * t :=
      le_trans (r_nat_mul_div_le rM na) (mul_le_mul_of_nonneg_left hat hRnn)
    exact le_trans hGe (realTanh_mono (sub_le_sub_right hArg _))
  have hv2 : (v2 : ℝ) / 1000 ≤
      realTanh (realTanh (((rM : ℝ) / 1000) * t - (e4M : ℝ) / 1000) - 3 / 1000) := by
    have hGe := realTanh_milli_ge (m2 - 3) v2 hT4
    rw [r_nat_div_sub _ _ hD.2.2.2.1, Nat.cast_ofNat] at hGe
    exact le_trans hGe (realTanh_mono (sub_le_sub_right ha2 _))
  have h1e5Le : (1 / 100000 : ℝ) ≤ 1 / 1000 := by
    rw [← Nat.cast_one, ← Nat.cast_ofNat (n := 100000), ← Nat.cast_ofNat (n := 1000)]
    exact r_nat_div_le (by decide) (by decide) (by decide)
  have hp1 : 0 ≤ (v1 : ℝ) / 1000 - 1 / 100000 := by
    have h1 : (1 : ℝ) ≤ (v1 : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hD.2.2.2.2.1; rwa [Nat.cast_one] at this
    exact sub_nonneg.mpr (le_trans h1e5Le (div_le_div_of_nonneg_right h1 (le_of_lt r_0_lt_1000)))
  have hp2 : 0 ≤ (v2 : ℝ) / 1000 - 1 / 100000 := by
    have h1 : (1 : ℝ) ≤ (v2 : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hD.2.2.2.2.2.1; rwa [Nat.cast_one] at this
    exact sub_nonneg.mpr (le_trans h1e5Le (div_le_div_of_nonneg_right h1 (le_of_lt r_0_lt_1000)))
  have hProd := mul_le_mul (sub_le_sub_right hv1 (1 / 100000))
    (sub_le_sub_right hv2 (1 / 100000)) hp2 (le_trans hp1 (sub_le_sub_right hv1 _))
  have htNN : 0 ≤ t :=
    le_trans (div_nonneg (Nat.cast_nonneg na) (le_of_lt r_0_lt_1000)) hat
  have hSq : t ^ 2 ≤ ((nb : ℝ) / 1000) ^ 2 := pow_le_pow_left₀ htNN htb 2
  have hChkR : ((aM * 10 ^ 7 + bM * 10 * nb ^ 2 : Nat) : ℝ) ≤
      (((100 * v1 - 1) * (100 * v2 - 1) : Nat) : ℝ) :=
    (Nat.cast_le (α := ℝ)).mpr hD.2.2.2.2.2.2
  have h100v1 : 1 ≤ 100 * v1 := Nat.le_trans (by decide) (Nat.mul_le_mul_left 100 hD.2.2.2.2.1)
  have h100v2 : 1 ≤ 100 * v2 := Nat.le_trans (by decide) (Nat.mul_le_mul_left 100 hD.2.2.2.2.2.1)
  rw [Nat.cast_mul, Nat.cast_sub h100v1, Nat.cast_sub h100v2, Nat.cast_add, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_one, Nat.cast_ofNat, Nat.cast_ofNat] at hChkR
  have hNum : (aM : ℝ) / 1000 + ((bM : ℝ) / 1000) * ((nb : ℝ) / 1000) ^ 2 ≤
      ((v1 : ℝ) / 1000 - 1 / 100000) * ((v2 : ℝ) / 1000 - 1 / 100000) := by
    rw [r_quad_1e10_eq_gen, r_sub_1e5_eq, r_sub_1e5_eq, div_mul_div_comm, ← pow_add]
    exact div_le_div_of_nonneg_right hChkR (pow_nonneg (Nat.cast_nonneg 10) 10)
  have hbNN : (0 : ℝ) ≤ (bM : ℝ) / 1000 := div_nonneg (Nat.cast_nonneg bM) (le_of_lt r_0_lt_1000)
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSq hbNN))
    (le_trans hNum hProd)

private theorem tanh_chain_step {t : ℝ} (aM bM rM e2M e4M : Nat)
    (segs : List (Nat × Nat × Nat × Nat × Nat)) :
    ∀ (na nbEnd : Nat),
      tanhChainOk aM bM rM e2M e4M na nbEnd segs = true →
      (na : ℝ) / 1000 ≤ t → t ≤ (nbEnd : ℝ) / 1000 →
      (aM : ℝ) / 1000 + ((bM : ℝ) / 1000) * t ^ 2 ≤
        (realTanh (realTanh (t - (e2M : ℝ) / 1000) - 3 / 1000) - 1 / 100000) *
        (realTanh (realTanh (((rM : ℝ) / 1000) * t - (e4M : ℝ) / 1000) - 3 / 1000) -
          1 / 100000) := by
  induction segs with
  | nil =>
    intro na nbEnd hOk _ _
    cases hOk
  | cons seg rest ih =>
    rcases seg with ⟨nb, m1, v1, m2, v2⟩
    intro na nbEnd hOk hat htb
    cases rest with
    | nil =>
      unfold tanhChainOk at hOk
      rw [Bool.and_eq_true] at hOk
      have hEnd : (nbEnd : ℝ) / 1000 ≤ (nb : ℝ) / 1000 :=
        div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (of_decide_eq_true hOk.1)) (le_of_lt r_0_lt_1000)
      exact tanh_piece_step_gen aM bM rM e2M e4M na nb m1 v1 m2 v2
        hOk.2 hat (le_trans htb hEnd)
    | cons seg2 rest2 =>
      unfold tanhChainOk at hOk
      rw [Bool.and_eq_true] at hOk
      by_cases hLe : t ≤ (nb : ℝ) / 1000
      · exact tanh_piece_step_gen aM bM rM e2M e4M na nb m1 v1 m2 v2 hOk.1 hat hLe
      · exact ih nb nbEnd hOk.2 (le_of_not_ge hLe) htb

structure TanhUnitChain where
  na0 : Nat
  nbEnd : Nat
  rM : Nat
  aM : Nat
  m1First : Nat
  v1First : Nat
  m2First : Nat
  v2First : Nat
  segs : List (Nat × Nat × Nat × Nat × Nat)

def v2TanhUnitChain : Fin 8 → TanhUnitChain
  | ⟨0, _⟩ => ⟨588, 2385, 476, 60, 500, 459, 227, 220,
      [(739, 500, 459, 227, 220), (1107, 604, 537, 294, 283),
       (1678, 787, 654, 445, 415), (2143, 923, 724, 635, 559),
       (2336, 966, 744, 748, 631), (2385, 976, 748, 785, 653)]⟩
  | ⟨1, _⟩ => ⟨587, 2380, 491, 67, 499, 458, 236, 228,
      [(706, 499, 458, 236, 228), (1023, 583, 522, 290, 279),
       (1571, 753, 634, 425, 398), (2082, 907, 717, 618, 547),
       (2314, 962, 742, 749, 632), (2380, 975, 748, 794, 658)]⟩
  | ⟨2, _⟩ => ⟨578, 2344, 527, 80, 492, 453, 251, 243,
      [(633, 492, 453, 251, 243), (816, 533, 485, 278, 268),
       (1248, 650, 569, 365, 346), (1842, 834, 680, 543, 492),
       (2230, 943, 733, 726, 618), (2344, 971, 746, 808, 666)]⟩
  | ⟨3, _⟩ => ⟨567, 2300, 553, 85, 484, 446, 259, 250,
      [(594, 484, 446, 259, 250), (697, 504, 462, 273, 263),
       (1007, 577, 518, 325, 311), (1584, 746, 630, 469, 434),
       (2118, 909, 718, 678, 587), (2300, 965, 743, 806, 664)]⟩
  | ⟨4, _⟩ => ⟨500, 2026, 649, 85, 431, 403, 270, 260,
      [(513, 431, 403, 270, 260), (577, 442, 412, 277, 267),
       (831, 492, 453, 315, 302), (1452, 659, 575, 455, 423),
       (2026, 885, 706, 712, 609)]⟩
  | ⟨5, _⟩ => ⟨434, 1759, 724, 75, 376, 356, 260, 251,
      [(437, 376, 356, 260, 251), (459, 379, 359, 262, 253),
       (575, 397, 374, 277, 267), (1010, 490, 451, 353, 336),
       (1759, 748, 631, 593, 529)]⟩
  | ⟨6, _⟩ => ⟨364, 1474, 800, 59, 314, 301, 239, 231,
      [(374, 314, 301, 239, 231), (440, 323, 309, 246, 238),
       (756, 381, 360, 295, 283), (1474, 615, 545, 505, 463)]⟩
  | ⟨7, _⟩ => ⟨238, 967, 907, 26, 197, 191, 166, 161,
      [(251, 197, 191, 166, 161), (348, 209, 203, 178, 173),
       (787, 300, 288, 261, 252), (967, 633, 557, 581, 520)]⟩

theorem piecewise_tanh_prod_lower_v2 (u : Fin 8) {t : ℝ}
    (htLo : ((v2TanhUnitChain u).na0 : ℝ) / 1000 ≤ t)
    (htHi : t ≤ ((v2TanhUnitChain u).nbEnd : ℝ) / 1000) :
    ((v2TanhUnitChain u).aM : ℝ) / 1000 + (75 / 1000 : ℝ) * t ^ 2 ≤
      (realTanh (realTanh (t - 38 / 1000) - 3 / 1000) - 1 / 100000) *
      (realTanh (realTanh ((((v2TanhUnitChain u).rM : ℝ) / 1000) * t - 47 / 1000) - 3 / 1000) -
        1 / 100000) := by
  have hChain : tanhChainOk (v2TanhUnitChain u).aM 75 (v2TanhUnitChain u).rM 38 47
      (v2TanhUnitChain u).na0 (v2TanhUnitChain u).nbEnd (v2TanhUnitChain u).segs = true := by
    fin_cases u <;> decide +kernel
  have h := tanh_chain_step (v2TanhUnitChain u).aM 75 (v2TanhUnitChain u).rM 38 47
    (v2TanhUnitChain u).segs (v2TanhUnitChain u).na0 (v2TanhUnitChain u).nbEnd hChain htLo htHi
  simpa only [Nat.cast_ofNat] using h

theorem v2TanhUnit_first_bounds (u : Fin 8) :
    let ch := v2TanhUnitChain u
    (ch.m1First : ℝ) / 1000 ≤ realTanh ((ch.na0 : ℝ) / 1000 - 38 / 1000) ∧
    (ch.v1First : ℝ) / 1000 ≤ realTanh ((ch.m1First : ℝ) / 1000 - 3 / 1000) ∧
    (ch.m2First : ℝ) / 1000 ≤ realTanh (((ch.rM : ℝ) / 1000) * ((ch.na0 : ℝ) / 1000) - 47 / 1000) ∧
    (ch.v2First : ℝ) / 1000 ≤ realTanh ((ch.m2First : ℝ) / 1000 - 3 / 1000) := by
  have hOk :
      let ch := v2TanhUnitChain u
      decide (38 ≤ ch.na0 ∧ 47 ≤ (ch.rM * ch.na0) / 1000 ∧ 3 ≤ ch.m1First ∧ 3 ≤ ch.m2First) &&
      tanhMilliOk (ch.na0 - 38) ch.m1First &&
      tanhMilliOk (ch.m1First - 3) ch.v1First &&
      tanhMilliOk ((ch.rM * ch.na0) / 1000 - 47) ch.m2First &&
      tanhMilliOk (ch.m2First - 3) ch.v2First = true := by
    fin_cases u <;> rfl
  dsimp only at hOk ⊢
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hOk
  obtain ⟨⟨⟨⟨hBas, hT1⟩, hT2⟩, hT3⟩, hT4⟩ := hOk
  have hD := of_decide_eq_true hBas
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := realTanh_milli_ge _ _ hT1
    rwa [r_nat_div_sub _ _ hD.1, Nat.cast_ofNat] at h
  · have h := realTanh_milli_ge _ _ hT2
    rwa [r_nat_div_sub _ _ hD.2.2.1, Nat.cast_ofNat] at h
  · have h := realTanh_milli_ge _ _ hT3
    rw [r_nat_div_sub _ _ hD.2.1, Nat.cast_ofNat] at h
    exact le_trans h (realTanh_mono (sub_le_sub_right (r_nat_mul_div_le _ _) _))
  · have h := realTanh_milli_ge _ _ hT4
    rwa [r_nat_div_sub _ _ hD.2.2.2, Nat.cast_ofNat] at h

theorem portableTanh_err_1e6 {x : Binary32} (hx : x.Finite) :
    (Portable.tanh x).Finite ∧
      |(numerical32 (Portable.tanh x) : ℝ) - realTanh (numerical32 x : ℝ)| ≤ 1 / 1000000 := by
  have hT := tanh_error x hx
  have hUlp : ulp Format.binary32 (realTanh (numerical32 x : ℝ)) ≤ (2 : ℝ) ^ (-23 : Int) := by
    rw [← ulp_abs]
    have hB : |realTanh (numerical32 x : ℝ)| ≤ 1 := by
      have h := realTanh_bounds (numerical32 x : ℝ)
      exact abs_le.mpr ⟨le_of_lt h.1, le_of_lt h.2⟩
    have hz := ulp_zpow Format.binary32 0; rw [zpow_zero] at hz
    exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) hB) (le_of_eq hz)
  have hCoeffNN : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-14 : Int) :=
    add_nonneg (div_nonneg zero_le_one r_0_le_2) (zpow_nonneg r_0_le_2 _)
  have hFin : (1 / 2 + (2 : ℝ) ^ (-14 : Int)) * (2 : ℝ) ^ (-23 : Int) ≤ 1 / 1000000 := by
    have h := q_le_to_r (a := (1 / 2 + (2 : ℚ) ^ (-14 : Int)) * (2 : ℚ) ^ (-23 : Int))
      (b := 1 / 1000000) (by decide +kernel)
    rw [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      Rat.cast_ofNat, r_zpow_cast, r_zpow_cast] at h; exact h
  exact ⟨hT.1, le_trans hT.2.2.2.1 (le_trans (mul_le_mul_of_nonneg_left hUlp hCoeffNN) hFin)⟩

end AcornVerif.V2.AgentV2PerceivingFrame2Dyn
