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
  linarith only [h1, hSub, hy]

theorem q_abs_le_of_sub {x y c e : ℚ} (hSub : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e := by
  have h1 := abs_sub_abs_le_abs_sub x y
  linarith only [h1, hSub, hy]

theorem r_abs_ge_of_sub {x y c e : ℝ} (hSub : |x - y| ≤ e) (hy : c ≤ |y|) :
    c - e ≤ |x| := by
  have h1 := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm] at h1
  linarith only [h1, hSub, hy]

theorem r_abs_le_of_sub {x y c e : ℝ} (hSub : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e := by
  have h1 := abs_sub_abs_le_abs_sub x y
  linarith only [h1, hSub, hy]

private theorem exp_one_tight :
    (2707 / 1000 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ 2730 / 1000 :=
  ⟨by linarith only [Real.exp_one_gt_d9], by linarith only [Real.exp_one_lt_d9]⟩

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
  · rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos 2)]; linarith only [h2Hi]
  · rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 2)]; linarith only [h2Lo]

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
  · rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos 3)]; linarith only [h3Hi]
  · rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos 3)]; linarith only [h3Lo]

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
        rw [hD.deriv]
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        linarith only [hSinLe x hx0]
    have h0 := hMono (le_refl (0 : ℝ)) hu hu
    simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero, sub_self] at h0
    linarith only [h0]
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
        linarith only [hCosGe x hx0]
    have h0 := hMono (le_refl (0 : ℝ)) ht0 ht0
    simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_self] at h0
    linarith only [h0]
  exact ⟨hCosGe t ht0, Real.cos_le_one t, hSinGe, hSinLe t ht0⟩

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
  have hNuEq : Portable.expWide NuLogParam.default.value =
      (Portable.expSeries (Portable.expReduce (Conversion.widen NuLogParam.default.value)).2).mul
        (Portable.powerOfTwo (Portable.expReduce (Conversion.widen NuLogParam.default.value)).1) :=
    Portable.expWide_eq_spec NuLogParam.default.value
  have hThEq : Portable.expWide ThetaLogParam.default.value =
      (Portable.expSeries (Portable.expReduce (Conversion.widen ThetaLogParam.default.value)).2).mul
        (Portable.powerOfTwo
          (Portable.expReduce (Conversion.widen ThetaLogParam.default.value)).1) :=
    Portable.expWide_eq_spec ThetaLogParam.default.value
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
  have hNuErr : |(numerical64 nu : ℝ) - Real.exp (-3 : ℝ)| ≤ 1 / 1000000000 := by
    have h := hExpNu.2.2; rw [hNuVal] at h
    have h' : |(numerical64 nu : ℝ) - Real.exp (-3 : ℝ)| ≤
        (2 : ℝ) ^ (-41 : Int) * Real.exp (-3 : ℝ) := by
      simpa only [Rat.cast_neg, Rat.cast_ofNat] using h
    exact le_trans h' (le_trans (mul_le_mul_of_nonneg_left hE3.2 (by norm_num)) (by norm_num))
  have hThErr : |(numerical64 theta : ℝ) - Real.exp (-2 : ℝ)| ≤ 1 / 1000000000 := by
    have h := hExpTh.2.2; rw [hThVal] at h
    have h' : |(numerical64 theta : ℝ) - Real.exp (-2 : ℝ)| ≤
        (2 : ℝ) ^ (-41 : Int) * Real.exp (-2 : ℝ) := by
      simpa only [Rat.cast_neg, Rat.cast_ofNat] using h
    exact le_trans h' (le_trans (mul_le_mul_of_nonneg_left hE2.2 (by norm_num)) (by norm_num))
  have hNuLo : (489 / 10000 : ℚ) ≤ numerical64 nu := Rat.cast_le (K := ℝ).mp (by
    push_cast; linarith only [(abs_le.mp hNuErr).1, hE3.1])
  have hNuHi : numerical64 nu ≤ 511 / 10000 := Rat.cast_le (K := ℝ).mp (by
    push_cast; linarith only [(abs_le.mp hNuErr).2, hE3.2])
  have hThLo : (1339 / 10000 : ℚ) ≤ numerical64 theta := Rat.cast_le (K := ℝ).mp (by
    push_cast; linarith only [(abs_le.mp hThErr).1, hE2.1])
  have hThHi : numerical64 theta ≤ 1371 / 10000 := Rat.cast_le (K := ℝ).mp (by
    push_cast; linarith only [(abs_le.mp hThErr).2, hE2.2])
  have hNegNuF : nu.negate.Finite := binary64_negate_finite nu hExpNu.1
  have hNegNuV : numerical64 nu.negate = -numerical64 nu := binary64_negate_numerical nu hExpNu.1
  have hR := expWide64_rel_error nu.negate hNegNuF
    (by rw [hNegNuV]; linarith only [hNuHi]) (by rw [hNegNuV]; linarith only [hNuLo])
  set r := PortableTrig.expWide64 nu.negate
  have hNuLoR : (489 / 10000 : ℝ) ≤ (numerical64 nu : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hNuLo; push_cast at h; exact h
  have hNuHiR : (numerical64 nu : ℝ) ≤ 511 / 10000 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hNuHi; push_cast at h; exact h
  have hExpNegNuLo : (9489 / 10000 : ℝ) ≤ Real.exp (-(numerical64 nu : ℝ)) := by
    have h := Real.add_one_le_exp (-(numerical64 nu : ℝ)); linarith only [h, hNuHiR]
  have hExpNegNuHi : Real.exp (-(numerical64 nu : ℝ)) ≤ 9535 / 10000 := by
    have hP := Real.add_one_le_exp (numerical64 nu : ℝ)
    have hE : Real.exp (-(numerical64 nu : ℝ)) * Real.exp (numerical64 nu : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hM := mul_le_mul_of_nonneg_left
      (show (10489 / 10000 : ℝ) ≤ Real.exp (numerical64 nu : ℝ) by linarith only [hP, hNuLoR])
      (le_of_lt (Real.exp_pos (-(numerical64 nu : ℝ))))
    linarith only [hM, hE]
  have hRErr : |(numerical64 r : ℝ) - Real.exp (-(numerical64 nu : ℝ))| ≤ 1 / 100000000 := by
    have h := hR.2.2; rw [hNegNuV, Rat.cast_neg] at h
    exact le_trans h (le_trans (mul_le_mul_of_nonneg_left hExpNegNuHi (by norm_num)) (by norm_num))
  have hRLo : (948 / 1000 : ℚ) ≤ numerical64 r := Rat.cast_le (K := ℝ).mp (by
    push_cast; linarith only [(abs_le.mp hRErr).1, hExpNegNuLo])
  have hRHi : numerical64 r ≤ 954 / 1000 := Rat.cast_le (K := ℝ).mp (by
    push_cast; linarith only [(abs_le.mp hRErr).2, hExpNegNuHi])
  have hThLoR : (1339 / 10000 : ℝ) ≤ (numerical64 theta : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hThLo; push_cast at h; exact h
  have hThHiR : (numerical64 theta : ℝ) ≤ 1371 / 10000 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hThHi; push_cast at h; exact h
  have hSC := sincosWide_error_and_unit_circle theta hExpTh.1 (by
    rw [abs_of_nonneg (by linarith only [hThLoR])]; linarith only [hThHiR])
  have hTrig := sin_cos_small_bounds (by linarith only [hThLoR]) (by linarith only [hThHiR])
  set sc := PortableTrig.sincosWide theta
  have hSinLoR : (1334 / 10000 : ℝ) ≤ Real.sin (numerical64 theta : ℝ) := by
    have hSq : (numerical64 theta : ℝ) ^ 2 ≤ (14 / 100 : ℝ) ^ 2 := by
      nlinarith only [hThLoR, hThHiR]
    have hCu : (numerical64 theta : ℝ) ^ 3 ≤ (14 / 100 : ℝ) ^ 3 := by
      nlinarith only [hSq, hThLoR, hThHiR]
    linarith only [hTrig.2.2.1, hThLoR, hCu]
  have hCosHiR : Real.cos (numerical64 theta : ℝ) ≤ 992 / 1000 := by
    have hPyth := Real.sin_sq_add_cos_sq (numerical64 theta : ℝ)
    nlinarith only [hPyth, hSinLoR, hTrig.1, hThHiR]
  have hCosLo : (990 / 1000 : ℚ) ≤ numerical64 sc.1 := Rat.cast_le (K := ℝ).mp (by
    push_cast; nlinarith only [(abs_le.mp hSC.2.2.1).1, hTrig.1, hThLoR, hThHiR])
  have hCosHi : numerical64 sc.1 ≤ 993 / 1000 := Rat.cast_le (K := ℝ).mp (by
    push_cast; linarith only [(abs_le.mp hSC.2.2.1).2, hCosHiR])
  have hSinLo : (133 / 1000 : ℚ) ≤ numerical64 sc.2 := Rat.cast_le (K := ℝ).mp (by
    push_cast; linarith only [(abs_le.mp hSC.2.2.2.1).1, hSinLoR])
  have hSinHi : numerical64 sc.2 ≤ 138 / 1000 := Rat.cast_le (K := ℝ).mp (by
    push_cast; linarith only [(abs_le.mp hSC.2.2.2.1).2, hTrig.2.2.2, hThHiR])
  have hGMul := binary64_mul_finite_error r sc.1 hR.1 hSC.1 (by
    rw [abs_of_nonneg (mul_nonneg (by linarith only [hRLo]) (by linarith only [hCosLo]))]
    nlinarith only [hRLo, hRHi, hCosLo, hCosHi])
  have hPhiMul := binary64_mul_finite_error r sc.2 hR.1 hSC.2.1 (by
    rw [abs_of_nonneg (mul_nonneg (by linarith only [hRLo]) (by linarith only [hSinLo]))]
    nlinarith only [hRLo, hRHi, hSinLo, hSinHi])
  have hGLo : (938 / 1000 : ℚ) ≤ numerical64 (r.mul sc.1) := by
    have h := (abs_le.mp hGMul.2).1; nlinarith only [h, hRLo, hCosLo]
  have hGHi : numerical64 (r.mul sc.1) ≤ 950 / 1000 := by
    have h := (abs_le.mp hGMul.2).2; nlinarith only [h, hRHi, hCosHi, hRLo, hCosLo]
  have hPhiLo : (124 / 1000 : ℚ) ≤ numerical64 (r.mul sc.2) := by
    have h := (abs_le.mp hPhiMul.2).1; nlinarith only [h, hRLo, hSinLo]
  have hPhiHi : numerical64 (r.mul sc.2) ≤ 134 / 1000 := by
    have h := (abs_le.mp hPhiMul.2).2; nlinarith only [h, hRHi, hSinHi, hRLo, hSinLo]
  have h2Nu := binary64_mul_finite_error PortableTrig.two64 nu b64_two_fin hExpNu.1 (by
    rw [b64_two_num, abs_of_nonneg (by linarith only [hNuLo])]; linarith only [hNuHi])
  set twoNu := PortableTrig.two64.mul nu
  have h2NuB := abs_le.mp h2Nu.2; rw [b64_two_num] at h2NuB
  have h2NuLo : (97 / 1000 : ℚ) ≤ numerical64 twoNu := by linarith only [h2NuB.1, hNuLo]
  have h2NuHi : numerical64 twoNu ≤ 103 / 1000 := by linarith only [h2NuB.2, hNuHi]
  have hS := expm1NegWide_error twoNu h2Nu.1 (by linarith only [h2NuLo])
  set s := PortableTrig.expm1NegWide twoNu
  have h2NuLoR : (97 / 1000 : ℝ) ≤ (numerical64 twoNu : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr h2NuLo; push_cast at h; exact h
  have h2NuHiR : (numerical64 twoNu : ℝ) ≤ 103 / 1000 := by
    have h := (Rat.cast_le (K := ℝ)).mpr h2NuHi; push_cast at h; exact h
  have hSLoR : (903 / 10000 : ℝ) ≤ (numerical64 s : ℝ) := by
    have hHalfP : (1 + 97 / 2000 : ℝ) ≤ Real.exp ((numerical64 twoNu : ℝ) / 2) := by
      have h := Real.add_one_le_exp ((numerical64 twoNu : ℝ) / 2); linarith only [h, h2NuLoR]
    have hP : (10993 / 10000 : ℝ) ≤ Real.exp (numerical64 twoNu : ℝ) := by
      calc (10993 / 10000 : ℝ) ≤ (1 + 97 / 2000 : ℝ) ^ 2 := by norm_num
        _ ≤ Real.exp ((numerical64 twoNu : ℝ) / 2) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) hHalfP 2
        _ = Real.exp (((2 : Nat) : ℝ) * ((numerical64 twoNu : ℝ) / 2)) :=
            (Real.exp_nat_mul _ 2).symm
        _ = Real.exp (numerical64 twoNu : ℝ) := by congr 1; ring
    have hE : Real.exp (-(numerical64 twoNu : ℝ)) * Real.exp (numerical64 twoNu : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hM := mul_le_mul_of_nonneg_left hP (le_of_lt (Real.exp_pos (-(numerical64 twoNu : ℝ))))
    have hExpHi : Real.exp (-(numerical64 twoNu : ℝ)) ≤ 10000 / 10993 := by
      linarith only [hM, hE]
    linarith only [(abs_le.mp hS.2.2.2).1, hExpHi]
  have hSHiR : (numerical64 s : ℝ) ≤ 102 / 1000 := by
    have hS2 := (abs_le.mp hS.2.2.2).2
    have hTight : (899 / 1000 : ℝ) ≤ Real.exp (-(numerical64 twoNu : ℝ)) := by
      have hHalf : (9485 / 10000 : ℝ) ≤ Real.exp (-(numerical64 twoNu : ℝ) / 2) := by
        have h := Real.add_one_le_exp (-(numerical64 twoNu : ℝ) / 2); linarith only [h, h2NuHiR]
      calc (899 / 1000 : ℝ) ≤ (9485 / 10000 : ℝ) ^ 2 := by norm_num
        _ ≤ Real.exp (-(numerical64 twoNu : ℝ) / 2) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) hHalf 2
        _ = Real.exp (((2 : Nat) : ℝ) * (-(numerical64 twoNu : ℝ) / 2)) :=
            (Real.exp_nat_mul _ 2).symm
        _ = Real.exp (-(numerical64 twoNu : ℝ)) := by congr 1; ring
    linarith only [hS2, hTight]
  have hG := sqrtWide_normal_error s hS.1
    (le_trans (by norm_num) hSLoR) (le_trans hSHiR (by norm_num))
  have hSqrtLo : (3004 / 10000 : ℝ) ≤ Real.sqrt (numerical64 s : ℝ) := by
    have h := Real.sqrt_le_sqrt
      (show (3004 / 10000 : ℝ) ^ 2 ≤ (numerical64 s : ℝ) by linarith only [hSLoR])
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hSqrtHi : Real.sqrt (numerical64 s : ℝ) ≤ 3195 / 10000 := by
    have h := Real.sqrt_le_sqrt
      (show (numerical64 s : ℝ) ≤ (3195 / 10000 : ℝ) ^ 2 by linarith only [hSHiR])
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hGEps : (2 : ℝ) ^ (-33 : Int) * Real.sqrt (numerical64 s : ℝ) ≤ 1 / 1000000000 :=
    le_trans (mul_le_mul_of_nonneg_left hSqrtHi (by norm_num)) (by norm_num)
  have hGErrB := abs_le.mp (le_trans hG.2.2 hGEps)
  have hGamLo : (300 / 1000 : ℚ) ≤ numerical64 (PortableTrig.sqrtWide s) :=
    Rat.cast_le (K := ℝ).mp (by push_cast; linarith only [hGErrB.1, hSqrtLo])
  have hGamHi : numerical64 (PortableTrig.sqrtWide s) ≤ 320 / 1000 :=
    Rat.cast_le (K := ℝ).mp (by push_cast; linarith only [hGErrB.2, hSqrtHi])
  dsimp only
  unfold UnitDynamics.compute
  dsimp only
  exact ⟨hGMul.1, hGLo, hGHi, hPhiMul.1, hPhiLo, hPhiHi, hG.1, hGamLo, hGamHi⟩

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
      rw [hD.deriv]; nlinarith
  have h0 := hMono (le_refl (0 : ℝ)) hu hu
  have hT0 : realTanh 0 = 0 := by unfold realTanh; simp
  simp only [hT0, sub_zero] at h0
  linarith only [h0]

theorem realTanh_one_lipschitz_zero (x : ℝ) : |realTanh x| ≤ |x| := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg (realTanh_nonneg hx), abs_of_nonneg hx]
    exact realTanh_le_self hx
  · push Not at hx
    have hNeg : 0 ≤ -x := by linarith
    have h1 := realTanh_le_self hNeg
    rw [realTanh_odd] at h1
    rw [abs_of_nonpos (by linarith [realTanh_nonneg hNeg, realTanh_odd x]), abs_of_neg hx]
    linarith only [h1]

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
      rw [hD.deriv]
      have hSq : (realTanh x) ^ 2 ≤ x ^ 2 := sq_le_sq.mpr (realTanh_one_lipschitz_zero x)
      linarith only [hSq]
  have h0 := hMono (le_refl (0 : ℝ)) hu hu
  have hT0 : realTanh 0 = 0 := by unfold realTanh; simp
  simp only [hT0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_self] at h0
  linarith only [h0]

theorem realTanh_ge_of_exp_ge {u e : ℝ} (hE : e ≤ Real.exp (2 * u)) (he : 1 ≤ e) :
    (e - 1) / (e + 1) ≤ realTanh u := by
  rw [realTanh_eq_neg_exp]
  have hPos : (0 : ℝ) < Real.exp (2 * u) := Real.exp_pos _
  have hInv : Real.exp (-(2 * u)) ≤ 1 / e := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hPos (by linarith only [he])]
    linarith only [hE]
  have hDen1 : (0 : ℝ) < e + 1 := by linarith only [he]
  have hDen2 : (0 : ℝ) < 1 + Real.exp (-(2 * u)) := add_pos zero_lt_one (Real.exp_pos _)
  rw [div_le_div_iff₀ hDen1 hDen2]
  have hMul : Real.exp (-(2 * u)) * e ≤ 1 := (le_div_iff₀ (by linarith only [he])).mp hInv
  nlinarith only [hMul, he]

private theorem exp_taylor4_ge (x : ℝ) (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith only [h]

theorem realTanh_val_ge {u lo : ℝ} (hu : 0 ≤ u)
    (hCheck : (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24) ^ 2 * (1 - lo) ≥ 1 + lo)
    (_hLoLt : lo < 1) : lo ≤ realTanh u := by
  set p : ℝ := 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24
  have hpGe1 : (1 : ℝ) ≤ p := by
    have h2 : (0 : ℝ) ≤ u ^ 2 := sq_nonneg u
    have h3 : (0 : ℝ) ≤ u ^ 3 := pow_nonneg hu 3
    have h4 : (0 : ℝ) ≤ u ^ 4 := pow_nonneg hu 4
    dsimp only [p]; linarith only [hu, h2, h3, h4]
  have hExp1 : p ≤ Real.exp u := exp_taylor4_ge u hu
  have hExp : p ^ 2 ≤ Real.exp (2 * u) := by
    calc p ^ 2 ≤ Real.exp u ^ 2 := pow_le_pow_left₀ (by linarith only [hpGe1]) hExp1 2
      _ = Real.exp (((2 : Nat) : ℝ) * u) := (Real.exp_nat_mul u 2).symm
      _ = Real.exp (2 * u) := by norm_num
  have hGe1 : (1 : ℝ) ≤ p ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hpGe1 2
  have h := realTanh_ge_of_exp_ge hExp hGe1
  have hDen : (0 : ℝ) < p ^ 2 + 1 := by linarith only [hGe1]
  have hCmp : lo ≤ (p ^ 2 - 1) / (p ^ 2 + 1) := by
    rw [le_div_iff₀ hDen]; linarith only [hCheck]
  exact le_trans hCmp h

theorem piecewise_tanh_prod_lower {t : ℝ} (htLo : 46 / 100 ≤ t) (htHi : t ≤ 215 / 100) :
    (45 / 1000 : ℝ) + (95 / 1000 : ℝ) * t ^ 2 ≤
      (realTanh (realTanh (t - 34 / 1000) - 3 / 1000) - 1 / 100000) *
      (realTanh (realTanh (60 / 100 * t - 62 / 1000) - 3 / 1000) - 1 / 100000) := by
  have hMonoProd : ∀ (a : ℝ), 46 / 100 ≤ a → a ≤ t →
      (realTanh (realTanh (a - 34 / 1000) - 3 / 1000) - 1 / 100000) *
      (realTanh (realTanh (60 / 100 * a - 62 / 1000) - 3 / 1000) - 1 / 100000) ≤
      (realTanh (realTanh (t - 34 / 1000) - 3 / 1000) - 1 / 100000) *
      (realTanh (realTanh (60 / 100 * t - 62 / 1000) - 3 / 1000) - 1 / 100000) :=
    fun a ha hat => by
    have h1 : realTanh (realTanh (a - 34 / 1000) - 3 / 1000) ≤
        realTanh (realTanh (t - 34 / 1000) - 3 / 1000) :=
      realTanh_mono (sub_le_sub_right (realTanh_mono (by linarith only [hat])) _)
    have h2 : realTanh (realTanh (60 / 100 * a - 62 / 1000) - 3 / 1000) ≤
        realTanh (realTanh (60 / 100 * t - 62 / 1000) - 3 / 1000) :=
      realTanh_mono (sub_le_sub_right (realTanh_mono (by linarith only [hat])) _)
    have hp1 : 0 ≤ realTanh (realTanh (a - 34 / 1000) - 3 / 1000) - 1 / 100000 := by
      have ha1 : (1 / 5 : ℝ) ≤ realTanh (a - 34 / 1000) :=
        le_trans (by norm_num)
          (le_trans (realTanh_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 42 / 100))
            (realTanh_mono (by linarith only [ha])))
      have ha2 : (1 / 10 : ℝ) ≤ realTanh (realTanh (a - 34 / 1000) - 3 / 1000) :=
        le_trans (by norm_num)
          (le_trans (realTanh_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 19 / 100))
            (realTanh_mono (by linarith only [ha1])))
      linarith only [ha2]
    have hp2 : 0 ≤ realTanh (realTanh (60 / 100 * a - 62 / 1000) - 3 / 1000) - 1 / 100000 := by
      have ha1 : (1 / 5 : ℝ) ≤ realTanh (60 / 100 * a - 62 / 1000) :=
        le_trans (by norm_num)
          (le_trans (realTanh_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 21 / 100))
            (realTanh_mono (by linarith only [ha])))
      have ha2 : (1 / 10 : ℝ) ≤ realTanh (realTanh (60 / 100 * a - 62 / 1000) - 3 / 1000) :=
        le_trans (by norm_num)
          (le_trans (realTanh_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 19 / 100))
            (realTanh_mono (by linarith only [ha1])))
      linarith only [ha2]
    exact mul_le_mul (by linarith only [h1]) (by linarith only [h2]) hp2
      (by linarith only [hp1, h1])
  have hStep : ∀ (a b v1 v2 : ℝ), 46 / 100 ≤ a → a ≤ t → t ≤ b →
      v1 ≤ realTanh (realTanh (a - 34 / 1000) - 3 / 1000) →
      v2 ≤ realTanh (realTanh (60 / 100 * a - 62 / 1000) - 3 / 1000) →
      0 ≤ v1 - 1 / 100000 → 0 ≤ v2 - 1 / 100000 →
      (45 / 1000 : ℝ) + (95 / 1000 : ℝ) * b ^ 2 ≤ (v1 - 1 / 100000) * (v2 - 1 / 100000) →
      (45 / 1000 : ℝ) + (95 / 1000 : ℝ) * t ^ 2 ≤
        (realTanh (realTanh (t - 34 / 1000) - 3 / 1000) - 1 / 100000) *
        (realTanh (realTanh (60 / 100 * t - 62 / 1000) - 3 / 1000) - 1 / 100000) :=
    fun a b v1 v2 ha hat htb hv1 hv2 hp1 hp2 hChk => by
      have hSq : t ^ 2 ≤ b ^ 2 := by nlinarith only [ha, hat, htb]
      have hv1' : v1 - 1 / 100000 ≤ realTanh (realTanh (a - 34 / 1000) - 3 / 1000) - 1 / 100000 :=
        sub_le_sub_right hv1 (1 / 100000)
      have hv2' : v2 - 1 / 100000 ≤
          realTanh (realTanh (60 / 100 * a - 62 / 1000) - 3 / 1000) - 1 / 100000 :=
        sub_le_sub_right hv2 (1 / 100000)
      have hP := mul_le_mul hv1' hv2' hp2 (le_trans hp1 hv1')
      exact le_trans (by linarith only [hSq, hChk]) (le_trans hP (hMonoProd a ha hat))
  by_cases h1 : t ≤ 56 / 100
  · refine hStep (46 / 100) (56 / 100) (378 / 1000) (204 / 1000)
      (by norm_num) htLo h1 ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
    · have ha : (401 / 1000 : ℝ) ≤ realTanh (46 / 100 - 34 / 1000) :=
        realTanh_val_ge (by norm_num) (by norm_num) (by norm_num)
      exact le_trans (realTanh_val_ge (by norm_num) (by norm_num) (by norm_num) :
        (378 / 1000 : ℝ) ≤ realTanh (398 / 1000)) (realTanh_mono (by linarith only [ha]))
    · have ha : (210 / 1000 : ℝ) ≤ realTanh (60 / 100 * (46 / 100) - 62 / 1000) :=
        realTanh_val_ge (by norm_num) (by norm_num) (by norm_num)
      exact le_trans (realTanh_val_ge (by norm_num) (by norm_num) (by norm_num) :
        (204 / 1000 : ℝ) ≤ realTanh (207 / 1000)) (realTanh_mono (by linarith only [ha]))
  · by_cases h2 : t ≤ 78 / 100
    · refine hStep (56 / 100) (78 / 100) (445 / 1000) (258 / 1000)
        (by norm_num) (le_of_not_ge h1) h2 ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
      · have ha : (482 / 1000 : ℝ) ≤ realTanh (56 / 100 - 34 / 1000) :=
          realTanh_val_ge (by norm_num) (by norm_num) (by norm_num)
        exact le_trans (realTanh_val_ge (by norm_num) (by norm_num) (by norm_num) :
          (445 / 1000 : ℝ) ≤ realTanh (479 / 1000)) (realTanh_mono (by linarith only [ha]))
      · have ha : (267 / 1000 : ℝ) ≤ realTanh (60 / 100 * (56 / 100) - 62 / 1000) :=
          realTanh_val_ge (by norm_num) (by norm_num) (by norm_num)
        exact le_trans (realTanh_val_ge (by norm_num) (by norm_num) (by norm_num) :
          (258 / 1000 : ℝ) ≤ realTanh (264 / 1000)) (realTanh_mono (by linarith only [ha]))
    · by_cases h3 : t ≤ 112 / 100
      · refine hStep (78 / 100) (112 / 100) (557 / 1000) (364 / 1000)
          (by norm_num) (le_of_not_ge h2) h3 ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
        · have ha : (632 / 1000 : ℝ) ≤ realTanh (78 / 100 - 34 / 1000) :=
            realTanh_val_ge (by norm_num) (by norm_num) (by norm_num)
          exact le_trans (realTanh_val_ge (by norm_num) (by norm_num) (by norm_num) :
            (557 / 1000 : ℝ) ≤ realTanh (629 / 1000)) (realTanh_mono (by linarith only [ha]))
        · have ha : (385 / 1000 : ℝ) ≤ realTanh (60 / 100 * (78 / 100) - 62 / 1000) :=
            realTanh_val_ge (by norm_num) (by norm_num) (by norm_num)
          exact le_trans (realTanh_val_ge (by norm_num) (by norm_num) (by norm_num) :
            (364 / 1000 : ℝ) ≤ realTanh (382 / 1000)) (realTanh_mono (by linarith only [ha]))
      · by_cases h4 : t ≤ 156 / 100
        · refine hStep (112 / 100) (156 / 100) (657 / 1000) (492 / 1000)
            (by norm_num) (le_of_not_ge h3) h4 ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
          · have ha : (793 / 1000 : ℝ) ≤ realTanh (112 / 100 - 34 / 1000) :=
              realTanh_val_ge (by norm_num) (by norm_num) (by norm_num)
            exact le_trans (realTanh_val_ge (by norm_num) (by norm_num) (by norm_num) :
              (657 / 1000 : ℝ) ≤ realTanh (790 / 1000)) (realTanh_mono (by linarith only [ha]))
          · have ha : (543 / 1000 : ℝ) ≤ realTanh (60 / 100 * (112 / 100) - 62 / 1000) :=
              realTanh_val_ge (by norm_num) (by norm_num) (by norm_num)
            exact le_trans (realTanh_val_ge (by norm_num) (by norm_num) (by norm_num) :
              (492 / 1000 : ℝ) ≤ realTanh (540 / 1000)) (realTanh_mono (by linarith only [ha]))
        · by_cases h5 : t ≤ 198 / 100
          · refine hStep (156 / 100) (198 / 100) (716 / 1000) (603 / 1000)
              (by norm_num) (le_of_not_ge h4) h5 ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
            · have ha : (906 / 1000 : ℝ) ≤ realTanh (156 / 100 - 34 / 1000) :=
                realTanh_val_ge (by norm_num) (by norm_num) (by norm_num)
              exact le_trans (realTanh_val_ge (by norm_num) (by norm_num) (by norm_num) :
                (716 / 1000 : ℝ) ≤ realTanh (903 / 1000))
                (realTanh_mono (by linarith only [ha]))
            · have ha : (702 / 1000 : ℝ) ≤ realTanh (60 / 100 * (156 / 100) - 62 / 1000) :=
                realTanh_val_ge (by norm_num) (by norm_num) (by norm_num)
              exact le_trans (realTanh_val_ge (by norm_num) (by norm_num) (by norm_num) :
                (603 / 1000 : ℝ) ≤ realTanh (699 / 1000))
                (realTanh_mono (by linarith only [ha]))
          · refine hStep (198 / 100) (215 / 100) (739 / 1000) (665 / 1000)
              (by norm_num) (le_of_not_ge h5) htHi ?_ ?_ (by norm_num) (by norm_num) (by norm_num)
            · have ha : (955 / 1000 : ℝ) ≤ realTanh (198 / 100 - 34 / 1000) :=
                realTanh_val_ge (by norm_num) (by norm_num) (by norm_num)
              exact le_trans (realTanh_val_ge (by norm_num) (by norm_num) (by norm_num) :
                (739 / 1000 : ℝ) ≤ realTanh (952 / 1000))
                (realTanh_mono (by linarith only [ha]))
            · have ha : (807 / 1000 : ℝ) ≤ realTanh (60 / 100 * (198 / 100) - 62 / 1000) :=
                realTanh_val_ge (by norm_num) (by norm_num) (by norm_num)
              exact le_trans (realTanh_val_ge (by norm_num) (by norm_num) (by norm_num) :
                (665 / 1000 : ℝ) ≤ realTanh (804 / 1000))
                (realTanh_mono (by linarith only [ha]))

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
