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

private theorem signOfBitVec0 : Sign.ofBitVec 0#1 = .positive := rfl

private theorem signOfBitVec1 : Sign.ofBitVec 1#1 = .negative := rfl

private theorem negate64_magnitude (x : Binary64) : x.negate.magnitude = x.magnitude := by
  unfold Binary64.negate Binary64.magnitude; simp only [UInt64.toNat_and, UInt64.toNat_xor]
  change ((x.bits.toNat ^^^ 2 ^ 63) &&& (2 ^ 63 - 1)) = (x.bits.toNat &&& (2 ^ 63 - 1))
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.xor_mod_two_pow,
    Nat.mod_self, Nat.xor_zero]

theorem binary64_negate_finite (x : Binary64) (hx : x.Finite) : x.negate.Finite := by
  change x.negate.magnitude < 0x7ff0000000000000; rw [negate64_magnitude]; exact hx

theorem binary64_negate_numerical (x : Binary64) (hx : x.Finite) :
    numerical64 x.negate = -numerical64 x := by
  have hsb : unpackSign (spec := Format.binary64) x.negate.bits.toBitVec =
      unpackSign (spec := Format.binary64) x.bits.toBitVec ^^^ 1#1 := by
    have hlt := x.bits.toNat_lt; apply BitVec.eq_of_toNat_eq
    change ((x.bits.toNat ^^^ 2 ^ 63) >>> 63) % 2 = ((x.bits.toNat >>> 63) % 2) ^^^ 1
    simp only [Nat.shiftRight_eq_div_pow, Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos 63)]
    rcases (by omega : x.bits.toNat / 2 ^ 63 = 0 ∨ x.bits.toNat / 2 ^ 63 = 1) with h | h <;>
      (rw [h]; rfl)
  rw [numerical64_units x.negate (binary64_negate_finite x hx), numerical64_units x hx,
    show Conversion.magnitudeUnits64 x.negate = Conversion.magnitudeUnits64 x by
      simp [Conversion.magnitudeUnits64, negate64_magnitude], hsb]
  cases unpackSign (spec := Format.binary64) x.bits.toBitVec using BitVec.casesOn with
  | ofFin s =>
    have hlt := s.isLt
    rcases (by omega : s.val = 0 ∨ s.val = 1) with h0 | h1
    · rw [show BitVec.ofFin s = 0#1 from BitVec.eq_of_toNat_eq h0,
        show (0#1 ^^^ 1#1 : BitVec 1) = 1#1 by decide, signOfBitVec0, signOfBitVec1]
      simp [signCoefficient]
    · rw [show BitVec.ofFin s = 1#1 from BitVec.eq_of_toNat_eq h1,
        show (1#1 ^^^ 1#1 : BitVec 1) = 0#1 by decide, signOfBitVec0, signOfBitVec1]
      simp [signCoefficient]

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
    (2707 / 1000 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 2730 / 1000 :=
  ⟨le_trans (by norm_num) (le_of_lt Real.exp_one_gt_d9),
    le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)⟩

private theorem exp_neg2_tight :
    (134 / 1000 : ℝ) ≤ Real.exp (-2 : ℝ) ∧ Real.exp (-2 : ℝ) ≤ 137 / 1000 := by
  have h1 := exp_one_tight
  have h2Lo : (732 / 100 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = (2 : Nat) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1.1 2)
  have h2Hi : Real.exp 2 ≤ 746 / 100 := by
    rw [show (2 : ℝ) = (2 : Nat) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact le_trans (pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) h1.2 2) (by norm_num)
  constructor
  · rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos 2)]
    exact le_trans (mul_le_mul_of_nonneg_left h2Hi (by norm_num)) (by norm_num)
  · rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 2)]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left h2Lo (by norm_num))

private theorem exp_neg3_tight :
    (49 / 1000 : ℝ) ≤ Real.exp (-3 : ℝ) ∧ Real.exp (-3 : ℝ) ≤ 51 / 1000 := by
  have h1 := exp_one_tight
  have h3Lo : (198 / 10 : ℝ) ≤ Real.exp 3 := by
    rw [show (3 : ℝ) = (3 : Nat) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1.1 3)
  have h3Hi : Real.exp 3 ≤ 204 / 10 := by
    rw [show (3 : ℝ) = (3 : Nat) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact le_trans (pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) h1.2 3) (by norm_num)
  constructor
  · rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos 3)]
    exact le_trans (mul_le_mul_of_nonneg_left h3Hi (by norm_num)) (by norm_num)
  · rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 3)]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left h3Lo (by norm_num))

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
        have hD : HasDerivAt (fun y => Real.cos y - (1 - y ^ 2 / 2)) (-Real.sin x + x) x := by
          have h1 := Real.hasDerivAt_cos x
          have h2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-x) x := by
            have := ((hasDerivAt_pow 2 x).div_const 2).const_sub 1
            convert this using 1; ring
          convert h1.sub h2 using 1; ring
        rw [hD.deriv, neg_add_eq_sub]
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        exact sub_nonneg.mpr (hSinLe x hx0)
    have h0 := hMono (le_refl (0 : ℝ)) hu hu
    simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero, sub_self] at h0
    exact sub_nonneg.mp h0
  have hSinGe : t - t ^ 3 / 6 ≤ Real.sin t := by
    have hMono : MonotoneOn (fun x => Real.sin x - (x - x ^ 3 / 6)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Real.continuous_sin.sub
          (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
      · exact (Real.differentiable_sin.sub (differentiable_id.sub
          ((differentiable_pow 3).div_const 6))).differentiableOn
      · intro x hx
        have hD : HasDerivAt (fun y => Real.sin y - (y - y ^ 3 / 6))
            (Real.cos x - (1 - x ^ 2 / 2)) x := by
          have h1 := Real.hasDerivAt_sin x
          have h2 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6) (1 - x ^ 2 / 2) x := by
            have := (hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)
            convert this using 1; ring
          exact h1.sub h2
        rw [hD.deriv]
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        exact sub_nonneg.mpr (hCosGe x hx0)
    have h0 := hMono (le_refl (0 : ℝ)) ht0 ht0
    simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_self] at h0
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
    le_trans hM.2 (by norm_num)
  have hB := abs_le.mp hE
  have h1 : numerical64 a * numerical64 b - 1 / 1000000000 ≤ numerical64 (a.mul b) := by
    rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp hB.1
  exact ⟨hM.1, le_trans (le_sub_iff_add_le.mpr (le_trans hLo hMLo)) h1,
    le_trans (sub_le_iff_le_add'.mp hB.2) (le_trans (add_le_add hMHi le_rfl) hHi)⟩

private theorem rtu_dyn_tail_bounds (nu theta : Binary64)
    (hNuF : nu.Finite) (hThF : theta.Finite)
    (hNuLo : (489 / 10000 : ℚ) ≤ numerical64 nu) (hNuHi : numerical64 nu ≤ 511 / 10000)
    (hThLo : (1339 / 10000 : ℚ) ≤ numerical64 theta) (hThHi : numerical64 theta ≤ 1371 / 10000) :
    let r := PortableTrig.expWide64 nu.negate
    let sc := PortableTrig.sincosWide theta
    let s := PortableTrig.expm1NegWide (PortableTrig.two64.mul nu)
    (r.mul sc.1).Finite ∧ (938 / 1000 : ℚ) ≤ numerical64 (r.mul sc.1) ∧
    numerical64 (r.mul sc.1) ≤ 950 / 1000 ∧
    (r.mul sc.2).Finite ∧ (124 / 1000 : ℚ) ≤ numerical64 (r.mul sc.2) ∧
    numerical64 (r.mul sc.2) ≤ 134 / 1000 ∧
    (PortableTrig.sqrtWide s).Finite ∧
    (300 / 1000 : ℚ) ≤ numerical64 (PortableTrig.sqrtWide s) ∧
    numerical64 (PortableTrig.sqrtWide s) ≤ 320 / 1000 := by
  have hNegNuF : nu.negate.Finite := binary64_negate_finite nu hNuF
  have hNegNuV : numerical64 nu.negate = -numerical64 nu := binary64_negate_numerical nu hNuF
  have hR := expWide64_rel_error nu.negate hNegNuF
    (by rw [hNegNuV]; exact le_trans (by norm_num) (neg_le_neg hNuHi))
    (by rw [hNegNuV]; exact le_trans (neg_le_neg hNuLo) (by norm_num))
  set r := PortableTrig.expWide64 nu.negate
  have hNuLoR : (489 / 10000 : ℝ) ≤ (numerical64 nu : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hNuLo
  have hNuHiR : (numerical64 nu : ℝ) ≤ 511 / 10000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hNuHi
  have hExpNegNuLo : (9489 / 10000 : ℝ) ≤ Real.exp (-(numerical64 nu : ℝ)) :=
    le_trans (by norm_num)
      (le_trans (add_le_add (neg_le_neg hNuHiR) le_rfl) (Real.add_one_le_exp _))
  have hExpNegNuHi : Real.exp (-(numerical64 nu : ℝ)) ≤ 9535 / 10000 := by
    have hInv := exp_neg_le_inv_of_le (x := (numerical64 nu : ℝ))
      (by norm_num : (0 : ℝ) < 10489 / 10000)
      (le_trans (by norm_num) (le_trans (add_le_add hNuLoR le_rfl) (Real.add_one_le_exp _)))
    exact le_trans hInv (by norm_num)
  have hRErr : |(numerical64 r : ℝ) - Real.exp (-(numerical64 nu : ℝ))| ≤
      ((1 / 100000000 : ℚ) : ℝ) := by
    have h := hR.2.2; rw [hNegNuV, Rat.cast_neg] at h
    exact le_trans h (le_trans (mul_le_mul_of_nonneg_left hExpNegNuHi (by norm_num)) (by norm_num))
  have hRLo : (948 / 1000 : ℚ) ≤ numerical64 r :=
    q_le_of_r_abs hRErr (le_trans (by norm_num) hExpNegNuLo)
  have hRHi : numerical64 r ≤ 954 / 1000 :=
    q_ge_of_r_abs hRErr (le_trans hExpNegNuHi (by norm_num))
  have hThLoR : (1339 / 10000 : ℝ) ≤ (numerical64 theta : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hThLo
  have hThHiR : (numerical64 theta : ℝ) ≤ 1371 / 10000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hThHi
  have hThNN : (0 : ℝ) ≤ (numerical64 theta : ℝ) := le_trans (by norm_num) hThLoR
  have hThLe14 : (numerical64 theta : ℝ) ≤ 14 / 100 := le_trans hThHiR (by norm_num)
  have hSC := sincosWide_error_and_unit_circle theta hThF
    (by rw [abs_of_nonneg hThNN]; exact le_trans hThHiR (by norm_num))
  have hTrig := sin_cos_small_bounds hThNN (le_trans hThHiR (by norm_num))
  set sc := PortableTrig.sincosWide theta
  have hThSq : (numerical64 theta : ℝ) ^ 2 ≤ (14 / 100 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hThNN hThLe14 2
  have hThCu : (numerical64 theta : ℝ) ^ 3 ≤ (14 / 100 : ℝ) ^ 3 :=
    pow_le_pow_left₀ hThNN hThLe14 3
  have hSinLoR : (1334 / 10000 : ℝ) ≤ Real.sin (numerical64 theta : ℝ) :=
    le_trans (by norm_num) (le_trans
      (sub_le_sub hThLoR (div_le_div_of_nonneg_right hThCu (by norm_num))) hTrig.2.2.1)
  have hCosLoR : (9902 / 10000 : ℝ) ≤ Real.cos (numerical64 theta : ℝ) :=
    le_trans (by norm_num) (le_trans
      (sub_le_sub_left (div_le_div_of_nonneg_right hThSq (by norm_num)) 1) hTrig.1)
  have hCosHiR : Real.cos (numerical64 theta : ℝ) ≤ 992 / 1000 := by
    have hSinSq : (1334 / 10000 : ℝ) ^ 2 ≤ Real.sin (numerical64 theta : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hSinLoR 2
    have hCosSq : Real.cos (numerical64 theta : ℝ) ^ 2 ≤ (992 / 1000 : ℝ) ^ 2 := by
      rw [eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq (numerical64 theta : ℝ))]
      exact le_trans (sub_le_sub_left hSinSq 1) (by norm_num)
    exact le_of_sq_le_sq hCosSq (by norm_num)
  have hSCEps : (1 / 1000000000 : ℝ) ≤ ((1 / 100000000 : ℚ) : ℝ) := by norm_num
  have hCosLo : (990 / 1000 : ℚ) ≤ numerical64 sc.1 :=
    q_le_of_r_abs (le_trans hSC.2.2.1 hSCEps) (le_trans (by norm_num) hCosLoR)
  have hCosHi : numerical64 sc.1 ≤ 993 / 1000 :=
    q_ge_of_r_abs (le_trans hSC.2.2.1 hSCEps) (le_trans hCosHiR (by norm_num))
  have hSinLo : (133 / 1000 : ℚ) ≤ numerical64 sc.2 :=
    q_le_of_r_abs (le_trans hSC.2.2.2.1 hSCEps) (le_trans (by norm_num) hSinLoR)
  have hSinHi : numerical64 sc.2 ≤ 138 / 1000 :=
    q_ge_of_r_abs (le_trans hSC.2.2.2.1 hSCEps)
      (le_trans hTrig.2.2.2 (le_trans hThHiR (by norm_num)))
  have hGM := b64_mul_pos_interval r sc.1 hR.1 hSC.1 (938 / 1000) (950 / 1000)
    (by norm_num) (by norm_num) hRLo hRHi hCosLo hCosHi (by norm_num) (by norm_num) (by norm_num)
  have hPM := b64_mul_pos_interval r sc.2 hR.1 hSC.2.1 (124 / 1000) (134 / 1000)
    (by norm_num) (by norm_num) hRLo hRHi hSinLo hSinHi (by norm_num) (by norm_num) (by norm_num)
  have h2Nu := b64_mul_pos_interval PortableTrig.two64 nu b64_two_fin hNuF (97 / 1000) (103 / 1000)
    (by norm_num) (by norm_num) (le_of_eq b64_two_num.symm) (le_of_eq b64_two_num) hNuLo hNuHi
    (by norm_num) (by norm_num) (by norm_num)
  set twoNu := PortableTrig.two64.mul nu
  have hS := expm1NegWide_error twoNu h2Nu.1 (le_trans (by norm_num) h2Nu.2.1)
  set s := PortableTrig.expm1NegWide twoNu
  have h2NuLoR : (97 / 1000 : ℝ) ≤ (numerical64 twoNu : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h2Nu.2.1
  have h2NuHiR : (numerical64 twoNu : ℝ) ≤ 103 / 1000 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h2Nu.2.2
  have hSErr : |(numerical64 s : ℝ) - (1 - Real.exp (-(numerical64 twoNu : ℝ)))| ≤
      (1 / 100000000 : ℝ) := le_trans hS.2.2.2 (by norm_num)
  have hSLoR : (903 / 10000 : ℝ) ≤ (numerical64 s : ℝ) := by
    have hHalfP : (2097 / 2000 : ℝ) ≤ Real.exp ((numerical64 twoNu : ℝ) / 2) :=
      le_trans (by norm_num) (le_trans
        (add_le_add (div_le_div_of_nonneg_right h2NuLoR (by norm_num)) le_rfl)
        (Real.add_one_le_exp _))
    have hP : (10993 / 10000 : ℝ) ≤ Real.exp (numerical64 twoNu : ℝ) := by
      have hSq := pow_le_pow_left₀ (by norm_num) hHalfP 2
      rw [← Real.exp_nat_mul] at hSq
      have hArg : ((2 : Nat) : ℝ) * ((numerical64 twoNu : ℝ) / 2) = (numerical64 twoNu : ℝ) := by
        rw [Nat.cast_ofNat]; exact mul_div_cancel₀ _ (by norm_num)
      rw [hArg] at hSq
      exact le_trans (by norm_num) hSq
    have hExpHi : Real.exp (-(numerical64 twoNu : ℝ)) ≤ 10000 / 10993 :=
      (exp_neg_le_inv_of_le (by norm_num) hP).trans (by norm_num)
    have h1 : 1 - Real.exp (-(numerical64 twoNu : ℝ)) - 1 / 100000000 ≤ (numerical64 s : ℝ) := by
      rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hSErr).1
    exact le_trans (by norm_num) (le_trans (sub_le_sub_right (sub_le_sub_left hExpHi 1) _) h1)
  have hSHiR : (numerical64 s : ℝ) ≤ 102 / 1000 := by
    have hHalf : (9485 / 10000 : ℝ) ≤ Real.exp (-(numerical64 twoNu : ℝ) / 2) :=
      le_trans (by norm_num) (le_trans
        (add_le_add (div_le_div_of_nonneg_right (neg_le_neg h2NuHiR) (by norm_num)) le_rfl)
        (Real.add_one_le_exp _))
    have hTight : (899 / 1000 : ℝ) ≤ Real.exp (-(numerical64 twoNu : ℝ)) := by
      have hSq := pow_le_pow_left₀ (by norm_num) hHalf 2
      rw [← Real.exp_nat_mul] at hSq
      have hArg : ((2 : Nat) : ℝ) * (-(numerical64 twoNu : ℝ) / 2) =
          -(numerical64 twoNu : ℝ) := by
        rw [Nat.cast_ofNat]; exact mul_div_cancel₀ _ (by norm_num)
      rw [hArg] at hSq
      exact le_trans (by norm_num) hSq
    exact le_trans (sub_le_iff_le_add'.mp (abs_le.mp hSErr).2)
      (le_trans (add_le_add (sub_le_sub_left hTight 1) le_rfl) (by norm_num))
  have hG := sqrtWide_normal_error s hS.1
    (le_trans (by norm_num) hSLoR) (le_trans hSHiR (by norm_num))
  have hSqrtLo : (3004 / 10000 : ℝ) ≤ Real.sqrt (numerical64 s : ℝ) := by
    have h := Real.sqrt_le_sqrt (le_trans (by norm_num) hSLoR : (3004 / 10000 : ℝ) ^ 2 ≤ _)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hSqrtHi : Real.sqrt (numerical64 s : ℝ) ≤ 3195 / 10000 := by
    have h := Real.sqrt_le_sqrt (le_trans hSHiR (by norm_num) : _ ≤ (3195 / 10000 : ℝ) ^ 2)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hGEps : |(numerical64 (PortableTrig.sqrtWide s) : ℝ) -
      Real.sqrt (numerical64 s : ℝ)| ≤ ((1 / 1000000000 : ℚ) : ℝ) :=
    le_trans hG.2.2 (le_trans (mul_le_mul_of_nonneg_left hSqrtHi (by norm_num)) (by norm_num))
  have hGamLo : (300 / 1000 : ℚ) ≤ numerical64 (PortableTrig.sqrtWide s) :=
    q_le_of_r_abs hGEps (le_trans (by norm_num) hSqrtLo)
  have hGamHi : numerical64 (PortableTrig.sqrtWide s) ≤ 320 / 1000 :=
    q_ge_of_r_abs hGEps (le_trans hSqrtHi (by norm_num))
  exact ⟨hGM.1, hGM.2.1, hGM.2.2, hPM.1, hPM.2.1, hPM.2.2, hG.1, hGamLo, hGamHi⟩

theorem defaultRtuDyn_tight_bounds :
    let dyn := UnitDynamics.compute NuLogParam.default ThetaLogParam.default
    dyn.g.Finite ∧ (938 / 1000 : ℚ) ≤ numerical64 dyn.g ∧
    numerical64 dyn.g ≤ 950 / 1000 ∧
    dyn.phi.Finite ∧ (124 / 1000 : ℚ) ≤ numerical64 dyn.phi ∧
    numerical64 dyn.phi ≤ 134 / 1000 ∧
    dyn.gamma.Finite ∧ (300 / 1000 : ℚ) ≤ numerical64 dyn.gamma ∧
    numerical64 dyn.gamma ≤ 320 / 1000 := by
  have hSatNu : Portable.expSaturation NuLogParam.default.value = none := by decide
  have hSatTh : Portable.expSaturation ThetaLogParam.default.value = none := by decide
  have hExpNu := exp_admitted_wide_rel_error NuLogParam.default.value hSatNu
  have hExpTh := exp_admitted_wide_rel_error ThetaLogParam.default.value hSatTh
  have hNuEq := Portable.expWide_eq_spec NuLogParam.default.value
  have hThEq := Portable.expWide_eq_spec ThetaLogParam.default.value
  dsimp only at hExpNu hExpTh
  rw [← hNuEq] at hExpNu; rw [← hThEq] at hExpTh
  set nu := Portable.expWide NuLogParam.default.value
  set theta := Portable.expWide ThetaLogParam.default.value
  have hNuVal : numerical32 NuLogParam.default.value = -3 := by
    change (-1 : ℚ) * 12582912 * (2 : ℚ) ^ (-22 : Int) = -3; norm_num
  have hThVal : numerical32 ThetaLogParam.default.value = -2 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-22 : Int) = -2; norm_num
  have hE3 := exp_neg3_tight
  have hE2 := exp_neg2_tight
  have hNuErr : |(numerical64 nu : ℝ) - Real.exp (-3 : ℝ)| ≤ ((1 / 1000000000 : ℚ) : ℝ) := by
    have h := hExpNu.2.2; rw [hNuVal] at h
    have h' : |(numerical64 nu : ℝ) - Real.exp (-3 : ℝ)| ≤
        (2 : ℝ) ^ (-41 : Int) * Real.exp (-3 : ℝ) := by
      simpa only [Rat.cast_neg, Rat.cast_ofNat] using h
    exact le_trans h' (le_trans (mul_le_mul_of_nonneg_left hE3.2 (by norm_num)) (by norm_num))
  have hThErr : |(numerical64 theta : ℝ) - Real.exp (-2 : ℝ)| ≤ ((1 / 1000000000 : ℚ) : ℝ) := by
    have h := hExpTh.2.2; rw [hThVal] at h
    have h' : |(numerical64 theta : ℝ) - Real.exp (-2 : ℝ)| ≤
        (2 : ℝ) ^ (-41 : Int) * Real.exp (-2 : ℝ) := by
      simpa only [Rat.cast_neg, Rat.cast_ofNat] using h
    exact le_trans h' (le_trans (mul_le_mul_of_nonneg_left hE2.2 (by norm_num)) (by norm_num))
  have hNuLo : (489 / 10000 : ℚ) ≤ numerical64 nu :=
    q_le_of_r_abs hNuErr (le_trans (by norm_num) hE3.1)
  have hNuHi : numerical64 nu ≤ 511 / 10000 :=
    q_ge_of_r_abs hNuErr (le_trans hE3.2 (by norm_num))
  have hThLo : (1339 / 10000 : ℚ) ≤ numerical64 theta :=
    q_le_of_r_abs hThErr (le_trans (by norm_num) hE2.1)
  have hThHi : numerical64 theta ≤ 1371 / 10000 :=
    q_ge_of_r_abs hThErr (le_trans hE2.2 (by norm_num))
  dsimp only
  unfold UnitDynamics.compute
  dsimp only
  exact rtu_dyn_tail_bounds nu theta hExpNu.1 hExpTh.1 hNuLo hNuHi hThLo hThHi

theorem hasDerivAt_realTanh (x : ℝ) : HasDerivAt realTanh (1 - (realTanh x) ^ 2) x := by
  have hFn : realTanh = fun y => (1 - Real.exp (-(2 * y))) / (1 + Real.exp (-(2 * y))) := by
    funext y; exact realTanh_eq_neg_exp y
  rw [hFn]
  have hE : HasDerivAt (fun y : ℝ => Real.exp (-(2 * y))) (-2 * Real.exp (-(2 * x))) x := by
    have hArg : HasDerivAt (fun y : ℝ => -(2 * y)) (-2) x := by
      convert ((hasDerivAt_id' x).const_mul 2).neg using 1; ring
    convert hArg.exp using 1; ring
  have hNum : HasDerivAt (fun y : ℝ => 1 - Real.exp (-(2 * y)))
      (2 * Real.exp (-(2 * x))) x := by
    convert hE.const_sub 1 using 1; ring
  have hDen : HasDerivAt (fun y : ℝ => 1 + Real.exp (-(2 * y)))
      (-2 * Real.exp (-(2 * x))) x := by
    convert hE.const_add 1 using 1
  have hPos : 1 + Real.exp (-(2 * x)) ≠ 0 := ne_of_gt (add_pos zero_lt_one (Real.exp_pos _))
  convert hNum.div hDen hPos using 1
  field_simp [hPos]; ring

theorem realTanh_mono {a b : ℝ} (hab : a ≤ b) : realTanh a ≤ realTanh b :=
  realTanh_strictMono.monotone hab

theorem realTanh_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ realTanh u :=
  realTanh_nonneg_of_nonneg hu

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
  have hT0 : realTanh 0 = 0 := by unfold realTanh; simp
  simp only [hT0, sub_zero] at h0
  exact sub_nonneg.mp h0

theorem realTanh_one_lipschitz_zero (x : ℝ) : |realTanh x| ≤ |x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg (realTanh_nonneg hx), abs_of_nonneg hx]
    exact realTanh_le_self hx
  · push Not at hx
    have hNeg : 0 ≤ -x := le_of_lt (neg_pos.mpr hx)
    have h1 := realTanh_le_self hNeg
    rw [realTanh_odd] at h1
    have hTNeg : realTanh x ≤ 0 := by
      have h := realTanh_nonneg hNeg; rw [realTanh_odd] at h; exact neg_nonneg.mp h
    rw [abs_of_nonpos hTNeg, abs_of_neg hx]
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
      have hD : HasDerivAt (fun y => realTanh y - (y - y ^ 3 / 3))
          (1 - (realTanh x) ^ 2 - (1 - x ^ 2)) x := by
        have h1 := hasDerivAt_realTanh x
        have h2 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 3) (1 - x ^ 2) x := by
          have := (hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 3)
          convert this using 1; ring
        exact h1.sub h2
      rw [hD.deriv, sub_sub_sub_cancel_left]
      exact sub_nonneg.mpr (sq_le_sq.mpr (realTanh_one_lipschitz_zero x))
  have h0 := hMono (le_refl (0 : ℝ)) hu hu
  have hT0 : realTanh 0 = 0 := by unfold realTanh; simp
  simp only [hT0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_self] at h0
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
      2 * (1 - Real.exp (-(2 * u)) * e) := by ring
  exact sub_nonneg.mp (hDiff ▸ mul_nonneg (by norm_num) (sub_nonneg.mpr hMul))

private theorem exp_taylor4_ge (x : ℝ) (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  exact le_trans (le_of_eq (by ring)) h

theorem realTanh_val_ge {u lo : ℝ} (hu : 0 ≤ u)
    (hCheck : (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24) ^ 2 * (1 - lo) ≥ 1 + lo)
    (_hLoLt : lo < 1) : lo ≤ realTanh u := by
  set p : ℝ := 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24
  have hpGe1 : (1 : ℝ) ≤ p :=
    le_trans (le_add_of_nonneg_right hu)
      (le_trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg u) (by norm_num)))
        (le_trans (le_add_of_nonneg_right (div_nonneg (pow_nonneg hu 3) (by norm_num)))
          (le_add_of_nonneg_right (div_nonneg (pow_nonneg hu 4) (by norm_num)))))
  have hExp1 : p ≤ Real.exp u := exp_taylor4_ge u hu
  have hExp : p ^ 2 ≤ Real.exp (2 * u) := by
    calc p ^ 2 ≤ Real.exp u ^ 2 := pow_le_pow_left₀ (le_trans zero_le_one hpGe1) hExp1 2
      _ = Real.exp (((2 : Nat) : ℝ) * u) := (Real.exp_nat_mul u 2).symm
      _ = Real.exp (2 * u) := by norm_num
  have hGe1 : (1 : ℝ) ≤ p ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hpGe1 2
  have h := realTanh_ge_of_exp_ge hExp hGe1
  have hDen : (0 : ℝ) < p ^ 2 + 1 := add_pos (lt_of_lt_of_le zero_lt_one hGe1) zero_lt_one
  have hCmp : lo ≤ (p ^ 2 - 1) / (p ^ 2 + 1) := by
    rw [le_div_iff₀ hDen]
    have hDiff : (p ^ 2 - 1) - lo * (p ^ 2 + 1) = p ^ 2 * (1 - lo) - (1 + lo) := by ring
    exact sub_nonneg.mp (hDiff ▸ sub_nonneg.mpr hCheck)
  exact le_trans hCmp h

private def tanhMilliOk (nu nlo : Nat) : Bool :=
  let P : Nat := 24 * 1000 ^ 4 + 24 * nu * 1000 ^ 3 + 12 * nu ^ 2 * 1000 ^ 2 +
    4 * nu ^ 3 * 1000 + nu ^ 4
  decide (nlo < 1000 ∧ (1000 + nlo) * (24 * 1000 ^ 4) ^ 2 ≤ P ^ 2 * (1000 - nlo))

private theorem realTanh_milli_ge (nu nlo : Nat) (hOk : tanhMilliOk nu nlo = true) :
    (nlo : ℝ) / 1000 ≤ realTanh ((nu : ℝ) / 1000) := by
  have hDec : nlo < 1000 ∧
      (1000 + nlo) * (24 * 1000 ^ 4) ^ 2 ≤
        (24 * 1000 ^ 4 + 24 * nu * 1000 ^ 3 + 12 * nu ^ 2 * 1000 ^ 2 +
          4 * nu ^ 3 * 1000 + nu ^ 4) ^ 2 * (1000 - nlo) :=
    of_decide_eq_true hOk
  have hU : (0 : ℝ) ≤ (nu : ℝ) / 1000 := by positivity
  have hLoLt : (nlo : ℝ) / 1000 < 1 := by
    have h1 : (nlo : ℝ) < (1000 : ℝ) := by exact_mod_cast hDec.1
    exact (div_lt_one (by norm_num)).mpr h1
  have hP : 1 + (nu : ℝ) / 1000 + ((nu : ℝ) / 1000) ^ 2 / 2 + ((nu : ℝ) / 1000) ^ 3 / 6 +
      ((nu : ℝ) / 1000) ^ 4 / 24 =
      ((24 * 1000 ^ 4 + 24 * nu * 1000 ^ 3 + 12 * nu ^ 2 * 1000 ^ 2 +
        4 * nu ^ 3 * 1000 + nu ^ 4 : Nat) : ℝ) / (24 * 1000 ^ 4) := by
    push_cast; ring
  have hIneqR : ((1000 + nlo : Nat) : ℝ) * ((24 * 1000 ^ 4 : Nat) : ℝ) ^ 2 ≤
      ((24 * 1000 ^ 4 + 24 * nu * 1000 ^ 3 + 12 * nu ^ 2 * 1000 ^ 2 +
        4 * nu ^ 3 * 1000 + nu ^ 4 : Nat) : ℝ) ^ 2 * ((1000 - nlo : Nat) : ℝ) := by
    exact_mod_cast hDec.2
  rw [Nat.cast_add, Nat.cast_sub (le_of_lt hDec.1)] at hIneqR
  refine realTanh_val_ge hU ?_ hLoLt
  rw [hP]
  have hD : (0 : ℝ) < ((24 * 1000 ^ 4 : Nat) : ℝ) ^ 2 * 1000 := by norm_num
  have hSub : 1 - (nlo : ℝ) / 1000 = ((1000 : ℝ) - (nlo : ℝ)) / 1000 := by ring
  have hAdd : 1 + (nlo : ℝ) / 1000 = ((1000 : ℝ) + (nlo : ℝ)) / 1000 := by ring
  rw [hSub, hAdd, div_pow, div_mul_div_comm]
  have hScale : ((1000 : ℝ) + (nlo : ℝ)) / 1000 =
      (((1000 : ℝ) + (nlo : ℝ)) * ((24 * 1000 ^ 4 : Nat) : ℝ) ^ 2) /
      (((24 * 1000 ^ 4 : Nat) : ℝ) ^ 2 * 1000) := by
    have hNe : ((24 * 1000 ^ 4 : Nat) : ℝ) ^ 2 ≠ 0 := by norm_num
    field_simp [hNe]
  rw [hScale]
  have hCastD : ((24 * 1000 ^ 4 : Nat) : ℝ) = (24 : ℝ) * 1000 ^ 4 := by norm_num
  rw [← hCastD]
  exact div_le_div_of_nonneg_right hIneqR (le_of_lt hD)

private def tanhPieceOk (ka nb m1 v1 m2 v2 : Nat) : Bool :=
  decide (46 ≤ ka ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
    45 * 10 ^ 7 + 950 * nb ^ 2 ≤ (100 * v1 - 1) * (100 * v2 - 1)) &&
  tanhMilliOk (10 * ka - 34) m1 &&
  tanhMilliOk (m1 - 3) v1 &&
  tanhMilliOk (6 * ka - 62) m2 &&
  tanhMilliOk (m2 - 3) v2

private theorem tanh_piece_step {t : ℝ} (ka nb m1 v1 m2 v2 : Nat)
    (hOk : tanhPieceOk ka nb m1 v1 m2 v2 = true)
    (hat : (10 * ka : ℝ) / 1000 ≤ t) (htb : t ≤ (nb : ℝ) / 1000) :
    (45 / 1000 : ℝ) + (95 / 1000 : ℝ) * t ^ 2 ≤
      (realTanh (realTanh (t - 34 / 1000) - 3 / 1000) - 1 / 100000) *
      (realTanh (realTanh (60 / 100 * t - 62 / 1000) - 3 / 1000) - 1 / 100000) := by
  simp only [tanhPieceOk, Bool.and_eq_true] at hOk
  obtain ⟨⟨⟨⟨hBas, hT1⟩, hT2⟩, hT3⟩, hT4⟩ := hOk
  have hD : 46 ≤ ka ∧ 3 ≤ m1 ∧ 3 ≤ m2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      45 * 10 ^ 7 + 950 * nb ^ 2 ≤ (100 * v1 - 1) * (100 * v2 - 1) :=
    of_decide_eq_true hBas
  have ha1 : (m1 : ℝ) / 1000 ≤ realTanh (t - 34 / 1000) := by
    have hGe := realTanh_milli_ge (10 * ka - 34) m1 hT1
    have hSub : ((10 * ka - 34 : Nat) : ℝ) / 1000 = (10 * ka : ℝ) / 1000 - 34 / 1000 := by
      have h34 : 34 ≤ 10 * ka := by omega
      rw [Nat.cast_sub h34]; push_cast; ring
    rw [hSub] at hGe
    exact le_trans hGe (realTanh_mono (sub_le_sub_right hat _))
  have hv1 : (v1 : ℝ) / 1000 ≤ realTanh (realTanh (t - 34 / 1000) - 3 / 1000) := by
    have hGe := realTanh_milli_ge (m1 - 3) v1 hT2
    have hSub : ((m1 - 3 : Nat) : ℝ) / 1000 = (m1 : ℝ) / 1000 - 3 / 1000 := by
      rw [Nat.cast_sub hD.2.1]; push_cast; ring
    rw [hSub] at hGe
    exact le_trans hGe (realTanh_mono (sub_le_sub_right ha1 _))
  have ha2 : (m2 : ℝ) / 1000 ≤ realTanh (60 / 100 * t - 62 / 1000) := by
    have hGe := realTanh_milli_ge (6 * ka - 62) m2 hT3
    have hSub : ((6 * ka - 62 : Nat) : ℝ) / 1000 =
        60 / 100 * ((10 * ka : ℝ) / 1000) - 62 / 1000 := by
      have h62 : 62 ≤ 6 * ka := by omega
      rw [Nat.cast_sub h62]; push_cast; ring
    rw [hSub] at hGe
    exact le_trans hGe
      (realTanh_mono (sub_le_sub_right (mul_le_mul_of_nonneg_left hat (by norm_num)) _))
  have hv2 : (v2 : ℝ) / 1000 ≤ realTanh (realTanh (60 / 100 * t - 62 / 1000) - 3 / 1000) := by
    have hGe := realTanh_milli_ge (m2 - 3) v2 hT4
    have hSub : ((m2 - 3 : Nat) : ℝ) / 1000 = (m2 : ℝ) / 1000 - 3 / 1000 := by
      rw [Nat.cast_sub hD.2.2.1]; push_cast; ring
    rw [hSub] at hGe
    exact le_trans hGe (realTanh_mono (sub_le_sub_right ha2 _))
  have hp1 : 0 ≤ (v1 : ℝ) / 1000 - 1 / 100000 := by
    have h1 : (1 : ℝ) ≤ (v1 : ℝ) := by exact_mod_cast hD.2.2.2.1
    exact sub_nonneg.mpr (le_trans (by norm_num) (div_le_div_of_nonneg_right h1 (by norm_num)))
  have hp2 : 0 ≤ (v2 : ℝ) / 1000 - 1 / 100000 := by
    have h1 : (1 : ℝ) ≤ (v2 : ℝ) := by exact_mod_cast hD.2.2.2.2.1
    exact sub_nonneg.mpr (le_trans (by norm_num) (div_le_div_of_nonneg_right h1 (by norm_num)))
  have hProd := mul_le_mul (sub_le_sub_right hv1 (1 / 100000))
    (sub_le_sub_right hv2 (1 / 100000)) hp2 (le_trans hp1 (sub_le_sub_right hv1 _))
  have htNN : 0 ≤ t := le_trans (by positivity) hat
  have hSq : t ^ 2 ≤ ((nb : ℝ) / 1000) ^ 2 := pow_le_pow_left₀ htNN htb 2
  have hChkR : ((45 * 10 ^ 7 + 950 * nb ^ 2 : Nat) : ℝ) ≤
      (((100 * v1 - 1) * (100 * v2 - 1) : Nat) : ℝ) := by exact_mod_cast hD.2.2.2.2.2
  have h100v1 : 1 ≤ 100 * v1 := by omega
  have h100v2 : 1 ≤ 100 * v2 := by omega
  rw [Nat.cast_mul, Nat.cast_sub h100v1, Nat.cast_sub h100v2] at hChkR
  push_cast at hChkR
  have hNum : (45 / 1000 : ℝ) + (95 / 1000 : ℝ) * ((nb : ℝ) / 1000) ^ 2 ≤
      ((v1 : ℝ) / 1000 - 1 / 100000) * ((v2 : ℝ) / 1000 - 1 / 100000) := by
    have hL : (45 / 1000 : ℝ) + (95 / 1000 : ℝ) * ((nb : ℝ) / 1000) ^ 2 =
        (450000000 + 950 * (nb : ℝ) ^ 2) / 10 ^ 10 := by ring
    have hR : ((v1 : ℝ) / 1000 - 1 / 100000) * ((v2 : ℝ) / 1000 - 1 / 100000) =
        ((100 * (v1 : ℝ) - 1) * (100 * (v2 : ℝ) - 1)) / 10 ^ 10 := by ring
    rw [hL, hR]
    exact div_le_div_of_nonneg_right hChkR (by norm_num)
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hSq (by norm_num)))
    (le_trans hNum hProd)

theorem piecewise_tanh_prod_lower {t : ℝ} (htLo : 46 / 100 ≤ t) (htHi : t ≤ 215 / 100) :
    (45 / 1000 : ℝ) + (95 / 1000 : ℝ) * t ^ 2 ≤
      (realTanh (realTanh (t - 34 / 1000) - 3 / 1000) - 1 / 100000) *
      (realTanh (realTanh (60 / 100 * t - 62 / 1000) - 3 / 1000) - 1 / 100000) := by
  by_cases h1 : t ≤ (560 : Nat) / 1000
  · exact tanh_piece_step 46 560 401 378 210 204 (by decide) (le_trans (by norm_num) htLo) h1
  · by_cases h2 : t ≤ (780 : Nat) / 1000
    · exact tanh_piece_step 56 780 482 445 267 258 (by decide)
        (le_trans (by norm_num) (le_of_not_ge h1)) h2
    · by_cases h3 : t ≤ (1120 : Nat) / 1000
      · exact tanh_piece_step 78 1120 632 557 385 364 (by decide)
          (le_trans (by norm_num) (le_of_not_ge h2)) h3
      · by_cases h4 : t ≤ (1560 : Nat) / 1000
        · exact tanh_piece_step 112 1560 793 657 543 492 (by decide)
            (le_trans (by norm_num) (le_of_not_ge h3)) h4
        · by_cases h5 : t ≤ (1980 : Nat) / 1000
          · exact tanh_piece_step 156 1980 906 716 702 603 (by decide)
              (le_trans (by norm_num) (le_of_not_ge h4)) h5
          · exact tanh_piece_step 198 2150 955 739 807 665 (by decide)
              (le_trans (by norm_num) (le_of_not_ge h5)) (le_trans htHi (by norm_num))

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
  exact ⟨hT.1, le_trans hT.2.2.2.1
    (le_trans (mul_le_mul_of_nonneg_left hUlp (by norm_num)) (by norm_num))⟩

end AcornVerif.V2.AgentV2PerceivingFrame2Dyn
