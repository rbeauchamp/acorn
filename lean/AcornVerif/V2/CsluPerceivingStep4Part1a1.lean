module

public import AcornVerif.V2.CsluPerceivingInv

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingStep4

open Acorn Acorn.Features Acorn.Poly Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving

theorem cPos32_bounds_p :
    761 / 1000 ≤ numerical32 cPos32 ∧ numerical32 cPos32 ≤ 762 / 1000 := by
  rw [cPos32_num]; constructor <;> norm_num



private theorem realSigmoid_shift_bound (x y d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hxy : |y - x| ≤ d) :
    |realSigmoid y - realSigmoid x| ≤ realSigmoid x * (d / (1 - d)) := by
  have hDiff : realSigmoid y - realSigmoid x =
      realSigmoid x * (1 - realSigmoid y) * (Real.exp (y - x) - 1) := by
    rw [realSigmoid_eq_div, realSigmoid_eq_div]
    have hPx : 0 < 1 + Real.exp (-x) := by positivity
    have hPy : 0 < 1 + Real.exp (-y) := by positivity
    have hEx : Real.exp (-x) = Real.exp (y - x) * Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    field_simp [hPx.ne', hPy.ne']
    rw [hEx]; ring
  have hSx := realSigmoid_bounds x
  have hSy := realSigmoid_bounds y
  have hOneMd : 0 < 1 - d := by linarith only [hd1]
  have hExpHi : Real.exp (y - x) - 1 ≤ d / (1 - d) := by
    have h1 : Real.exp (y - x) ≤ Real.exp d := Real.exp_le_exp.mpr (abs_le.mp hxy).2
    have h2 : 1 - d ≤ Real.exp (-d) := by linarith only [Real.add_one_le_exp (-d)]
    have h3 : (1 - d) * Real.exp d ≤ 1 := by
      have hMul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos d).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hMul; exact hMul
    have h4 : Real.exp d ≤ 1 / (1 - d) := by
      rw [le_div_iff₀ hOneMd, mul_comm]; exact h3
    have hEq : 1 / (1 - d) - 1 = d / (1 - d) := by field_simp [hOneMd.ne']; ring
    linarith only [h1, h4, hEq]
  have hExpLo : -(d / (1 - d)) ≤ Real.exp (y - x) - 1 := by
    have h1 : y - x ≤ Real.exp (y - x) - 1 := by linarith only [Real.add_one_le_exp (y - x)]
    have h2 : -d ≤ y - x := (abs_le.mp hxy).1
    have h3 : d ≤ d / (1 - d) := by
      rw [le_div_iff₀ hOneMd]; nlinarith only [hd0, hd1]
    linarith only [h1, h2, h3]
  have hExpAbs : |Real.exp (y - x) - 1| ≤ d / (1 - d) := abs_le.mpr ⟨hExpLo, hExpHi⟩
  rw [hDiff, abs_mul, abs_mul, abs_of_pos hSx.1, abs_of_pos (by linarith only [hSy.2])]
  have hP1 : realSigmoid x * (1 - realSigmoid y) ≤ realSigmoid x := by
    nlinarith only [hSx.1, hSy.1]
  exact (mul_le_mul hP1 hExpAbs (abs_nonneg _) hSx.1.le)

theorem ulp32_le_one_p {y : ℝ} (hy : |y| ≤ 1) :
    ulp Float.Model.Format.binary32 y ≤ (2 : ℝ) ^ (-23 : Int) := by
  rw [← ulp_abs]
  have h1 := ulp_mono Float.Model.Format.binary32 (abs_nonneg y)
    (hy.trans (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ (0 : Int)))
  rw [ulp_zpow] at h1
  have hTgt : Float.Model.Format.binary32.targetExponent (0 + 1) = -23 := by decide
  rw [hTgt] at h1; exact h1

private theorem unitAct32_gate_err_p (x : Binary32) (hx : x.Finite) :
    (Acorn.Cslu.unitAct32 .gate x).Finite ∧
    |(numerical32 (Acorn.Cslu.unitAct32 .gate x) : ℝ) -
      realSigmoid (numerical32 x : ℝ)| ≤ 1 / 4000000 := by
  have hE := sigmoid_error_one_ulp x hx
  have hB := sigmoid_bounds x hx
  have hEq : Acorn.Cslu.unitAct32 .gate x = Portable.sigmoid x := by
    unfold Acorn.Cslu.unitAct32; dsimp only
    rw [admit32_of_finite x hx, admit32_of_finite _ hE.1]
  rw [hEq]
  have hAbs1 : |(numerical32 (Portable.sigmoid x) : ℝ)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith only [(Rat.cast_nonneg (K := ℝ)).mpr hB.1], by exact_mod_cast hB.2⟩
  exact ⟨hE.1, (hE.2.trans (ulp32_le_one_p hAbs1)).trans (by norm_num)⟩

theorem unitAct32_gate_shift_bounds (i : Nat) (hi : i < 16) (x : Binary32) (hx : x.Finite)
    (d : ℚ) (hdCase : d = 3 / 100 ∨ d = 6 / 100)
    (hDiff : |numerical32 x - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤ d) :
    let g := Acorn.Cslu.unitAct32 .gate x
    let loC : ℚ := if d = 3 / 100 then 968 / 1000 else 935 / 1000
    let hiC : ℚ := if d = 3 / 100 then 1032 / 1000 else 1065 / 1000
    g.Finite ∧
    loC * g0Val i ≤ numerical32 g ∧
    numerical32 g ≤ hiC * g0Val i ∧
    1 - numerical32 g ≤ hiC * (1 - g0Val i) := by
  dsimp only
  have hGx := unitAct32_gate_err_p x hx
  have hG0 := unitAct32_gate_err_p (Acorn.Cslu.initBgForUnit i)
    (initBgForUnit_finite_bounds i hi).1
  have hGB := g0Val_all_bounds i hi
  have hG0Eq :
      numerical32 (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)) = g0Val i := rfl
  have hG0R : (7 / 1000 : ℝ) ≤ (g0Val i : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hGB.1; push_cast at h; exact h
  have hGUR : (g0Val i : ℝ) ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hGB.2.2; push_cast at h; exact h
  have hDiffR :
      |(numerical32 x : ℝ) - (numerical32 (Acorn.Cslu.initBgForUnit i) : ℝ)| ≤ (d : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hDiff; push_cast at h; exact h
  have hShift := realSigmoid_shift_bound (numerical32 (Acorn.Cslu.initBgForUnit i) : ℝ)
    (numerical32 x : ℝ) (d : ℝ) (by rcases hdCase with rfl | rfl <;> norm_num)
    (by rcases hdCase with rfl | rfl <;> norm_num) hDiffR
  have h1 := abs_le.mp hGx.2
  have h2 := abs_le.mp hG0.2; rw [hG0Eq] at h2
  have h3 := abs_le.mp hShift
  have hEpsQ : |numerical32 (Acorn.Cslu.unitAct32 .gate x) - g0Val i| ≤
      (if d = 3 / 100 then (32 / 1000 : ℚ) else 65 / 1000) * g0Val i := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    rcases hdCase with rfl | rfl
    · simp only [↓reduceIte, Rat.cast_div, Rat.cast_ofNat] at hShift h3 ⊢
      have hFrac : (3 / 100 : ℝ) / (1 - 3 / 100) = 3 / 97 := by norm_num
      rw [hFrac] at h3
      rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hG0R]
    · have hNe : (6 / 100 : ℚ) ≠ 3 / 100 := by norm_num
      rw [ite_eq_right hNe]; push_cast at hShift h3 ⊢
      have hFrac : (6 / 100 : ℝ) / (1 - 6 / 100) = 3 / 47 := by norm_num
      rw [hFrac] at h3
      rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hG0R]
  have hEQ := abs_le.mp hEpsQ
  rcases hdCase with rfl | rfl
  · simp only [↓reduceIte] at hEQ ⊢
    exact ⟨hGx.1, by linarith only [hEQ.1], by linarith only [hEQ.2],
      by nlinarith only [hEQ.1, hGB.1, hGB.2.2]⟩
  · have hNe : (6 / 100 : ℚ) ≠ 3 / 100 := by norm_num
    simp only [hNe, ↓reduceIte] at hEQ ⊢
    exact ⟨hGx.1, by linarith only [hEQ.1], by linarith only [hEQ.2],
      by nlinarith only [hEQ.1, hGB.1, hGB.2.2]⟩

private theorem realTanh_le_self_of_nonneg_p {x : ℝ} (hx : 0 ≤ x) : realTanh x ≤ x := by
  have hDiff : ∀ t : ℝ, HasDerivAt (fun y => y - realTanh y)
      (1 - 4 / (Real.exp t + Real.exp (-t)) ^ 2) t := fun t => by
    have hE1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have hE2 : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-t)) t := by
      have hC := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      rw [mul_neg_one] at hC; exact hC
    have hDenPos : 0 < Real.exp t + Real.exp (-t) := add_pos (Real.exp_pos t) (Real.exp_pos (-t))
    have hDiv := (hE1.sub hE2).div (hE1.add hE2) (ne_of_gt hDenPos)
    dsimp only [Pi.sub_apply, Pi.add_apply] at hDiv
    have hEqFn : realTanh = fun y => (Real.exp y - Real.exp (-y)) / (Real.exp y + Real.exp (-y)) :=
      funext fun y => rfl
    have hSimp : ((Real.exp t - -Real.exp (-t)) * (Real.exp t + Real.exp (-t)) -
        (Real.exp t - Real.exp (-t)) * (Real.exp t + -Real.exp (-t))) /
        (Real.exp t + Real.exp (-t)) ^ 2 = 4 / (Real.exp t + Real.exp (-t)) ^ 2 := by
      have hMul : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      congr 1; linear_combination 4 * hMul
    rw [hSimp] at hDiv
    exact (hasDerivAt_id t).sub (hEqFn ▸ hDiv)
  have hMono : Monotone (fun y : ℝ => y - realTanh y) := by
    refine monotone_of_deriv_nonneg (fun t => (hDiff t).differentiableAt) (fun t => ?_)
    rw [(hDiff t).deriv]
    have hMul : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hSq : 4 ≤ (Real.exp t + Real.exp (-t)) ^ 2 := by
      nlinarith [sq_nonneg (Real.exp t - Real.exp (-t)), hMul]
    have hPos : 0 < (Real.exp t + Real.exp (-t)) ^ 2 := by linarith
    have hLe : 4 / (Real.exp t + Real.exp (-t)) ^ 2 ≤ 1 := (div_le_one hPos).mpr hSq
    linarith
  have h0 := hMono hx; dsimp only at h0
  have hRT0 : realTanh 0 = 0 := by unfold realTanh; simp
  rw [hRT0, sub_zero] at h0; linarith

theorem realTanh_abs_le (x : ℝ) : |realTanh x| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (realTanh_nonneg_of_nonneg hx), abs_of_nonneg hx]
    exact realTanh_le_self_of_nonneg_p hx
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    have h1 := realTanh_le_self_of_nonneg_p hnx
    rw [realTanh_odd] at h1
    have hNeg : realTanh x ≤ 0 := by
      have := realTanh_nonneg_of_nonneg hnx; rw [realTanh_odd] at this; linarith
    rw [abs_of_nonpos hNeg, abs_of_nonpos hx]; linarith

theorem realTanh_lipschitz (x y : ℝ) : |realTanh y - realTanh x| ≤ |y - x| := by
  by_cases hSame : 0 ≤ x * y
  · have hId : realTanh y - realTanh x =
        realTanh (y - x) * (1 - realTanh x * realTanh y) := by
      unfold realTanh
      have hEx : 0 < Real.exp x + Real.exp (-x) := by positivity
      have hEy : 0 < Real.exp y + Real.exp (-y) := by positivity
      have hEd : 0 < Real.exp (y - x) + Real.exp (-(y - x)) := by positivity
      have h1 : Real.exp (y - x) = Real.exp y * Real.exp (-x) := by
        rw [← Real.exp_add, sub_eq_add_neg]
      have h2 : Real.exp (-(y - x)) = Real.exp x * Real.exp (-y) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h4 : Real.exp y * Real.exp (-y) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      field_simp [hEx.ne', hEy.ne', hEd.ne']
      rw [h1, h2]
      nlinarith only [h3, h4]
    have hProdNN : 0 ≤ realTanh x * realTanh y := by
      by_cases hx0 : 0 ≤ x
      · by_cases hy0 : 0 ≤ y
        · exact mul_nonneg (realTanh_nonneg_of_nonneg hx0) (realTanh_nonneg_of_nonneg hy0)
        · have hxZ : x = 0 := by nlinarith only [hx0, hy0, hSame]
          rw [hxZ, show realTanh 0 = 0 by rw [realTanh_eq_expm1]; norm_num, zero_mul]
      · have hy0 : y ≤ 0 := by nlinarith only [hx0, hSame]
        have hTx : realTanh x ≤ 0 := by
          have h := realTanh_nonneg_of_nonneg (show 0 ≤ -x by linarith); rw [realTanh_odd] at h
          linarith
        have hTy : realTanh y ≤ 0 := by
          have h := realTanh_nonneg_of_nonneg (show 0 ≤ -y by linarith); rw [realTanh_odd] at h
          linarith
        exact mul_nonneg_of_nonpos_of_nonpos hTx hTy
    have hProdLe : realTanh x * realTanh y ≤ 1 := by
      have hBx := realTanh_bounds x; have hBy := realTanh_bounds y
      nlinarith only [hBx.1, hBx.2, hBy.1, hBy.2]
    rw [hId, abs_mul, abs_of_nonneg (show 0 ≤ 1 - realTanh x * realTanh y by
      linarith only [hProdLe])]
    have hA := realTanh_abs_le (y - x)
    nlinarith only [hA, hProdNN, abs_nonneg (realTanh (y - x))]
  · push Not at hSame
    have hTri : |realTanh y - realTanh x| ≤ |realTanh y| + |realTanh x| := by
      have h := abs_sub_le (realTanh y) 0 (realTanh x)
      rw [sub_zero, zero_sub, abs_neg] at h; exact h
    have hSum : |y| + |x| = |y - x| := by
      by_cases hx0 : 0 ≤ x
      · have hy0 : y < 0 := by nlinarith only [hx0, hSame]
        rw [abs_of_nonneg hx0, abs_of_neg hy0, abs_of_neg (by linarith only [hx0, hy0])]; ring
      · have hy0 : 0 < y := by nlinarith only [hx0, hSame]
        rw [abs_of_neg (lt_of_not_ge hx0), abs_of_pos hy0,
          abs_of_pos (by linarith only [hx0, hy0])]; ring
    linarith only [hTri, realTanh_abs_le x, realTanh_abs_le y, hSum]

theorem unitAct32_value_sign_props (x : Binary32) (hx : x.Finite) :
    (Acorn.Cslu.unitAct32 .value x).Finite ∧
    |numerical32 (Acorn.Cslu.unitAct32 .value x)| ≤ |numerical32 x| + 1 / 4000000 ∧
    (∀ c L : ℚ, 0 ≤ L → -L ≤ c * numerical32 x →
      -L - |c| / 4000000 ≤ c * numerical32 (Acorn.Cslu.unitAct32 .value x)) := by
  have hU := AcornVerif.Intent.CsluImplementation.unitAct32_props x
  have hErr : |(numerical32 (Acorn.Cslu.unitAct32 .value x) : ℝ) -
      realTanh (numerical32 x : ℝ)| ≤ 1 / 4000000 :=
    (hU.2.2.2.2.2.2.2.2 hx).trans (by norm_num)
  have hMain := realTanh_abs_le (numerical32 x : ℝ)
  refine ⟨hU.2.2.2.1, ?_, fun c L hL hCX => ?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_sub_abs_le_abs_sub (numerical32 (Acorn.Cslu.unitAct32 .value x) : ℝ)
      (realTanh (numerical32 x : ℝ))
    linarith only [h1, hErr, hMain]
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have hLR : (0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hCXR : -(L : ℝ) ≤ (c : ℝ) * (numerical32 x : ℝ) := by exact_mod_cast hCX
    have hRT : -(L : ℝ) ≤ (c : ℝ) * realTanh (numerical32 x : ℝ) := by
      by_cases hSign : 0 ≤ (c : ℝ) * (numerical32 x : ℝ)
      · have hTS : 0 ≤ (c : ℝ) * realTanh (numerical32 x : ℝ) := by
          by_cases hx0 : (0 : ℝ) ≤ (numerical32 x : ℝ)
          · have hT0 := realTanh_nonneg_of_nonneg hx0
            by_cases hc0 : (0 : ℝ) ≤ (c : ℝ)
            · exact mul_nonneg hc0 hT0
            · have hxZ : (numerical32 x : ℝ) = 0 := by nlinarith only [hx0, hc0, hSign]
              rw [hxZ, show realTanh 0 = 0 by rw [realTanh_eq_expm1]; norm_num, mul_zero]
          · push Not at hx0
            have hT0 : realTanh (numerical32 x : ℝ) ≤ 0 := by
              have h := realTanh_nonneg_of_nonneg (show 0 ≤ -(numerical32 x : ℝ) by linarith)
              rw [realTanh_odd] at h; linarith
            exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith only [hx0, hSign]) hT0
        linarith only [hLR, hTS]
      · have hAbs : |(c : ℝ) * realTanh (numerical32 x : ℝ)| ≤
            |(c : ℝ) * (numerical32 x : ℝ)| := by
          rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left hMain (abs_nonneg _)
        have hNeg : |(c : ℝ) * (numerical32 x : ℝ)| = -((c : ℝ) * (numerical32 x : ℝ)) :=
          abs_of_neg (lt_of_not_ge hSign)
        have hB := (abs_le.mp (hAbs.trans (le_of_eq hNeg))).1
        linarith only [hB, hCXR]
    have hDiff : |(c : ℝ) * ((numerical32 (Acorn.Cslu.unitAct32 .value x) : ℝ) -
        realTanh (numerical32 x : ℝ))| ≤ |(c : ℝ)| / 4000000 := by
      rw [abs_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hErr) (abs_nonneg _)
    have hD1 := (abs_le.mp hDiff).1
    linarith only [hRT, hD1]

end AcornVerif.V2.CsluPerceivingStep4
