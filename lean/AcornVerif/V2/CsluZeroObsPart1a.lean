module

public import AcornVerif.V2.CsluZeroObsPart1a1

@[expose] public section

namespace AcornVerif.V2.CsluZeroObs

open Acorn Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap Acorn.Cslu
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite stepSize32_exp_error
  updateBeta32_and_stepSize32_bounds computeDb_default_ito_bounded forWire_betaMax_eq_ln_eta
  abs32_finite_and_val maxEmaNorm_props maxEmaUpdate_props)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact ulp32_le_m24 ulp32_le_m23
  defaultBetaMin_val defaultEtaBias_val etaBias_ln_spec etaLin_ln_spec
  forWire_betaMin forWire_betaMaxLin forWire_betaMaxBias forWire_betaMaxOf_bias
  forWire_betaMaxOf_linear forWire_etaOf_bias)
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge


theorem unitAct32_value_sign_upper (s : ℚ) (hs : s = 1 ∨ s = -1)
    (x : Binary32) (hx : x.Finite) {B : ℚ} (hB0 : 0 ≤ B) (hSB : s * numerical32 x ≤ B) :
    s * numerical32 (Acorn.Cslu.unitAct32 .value x) ≤ B + 1 / 1000000 := by
  have hE := abs_le.mp ((unitAct32_props x).2.2.2.2.2.2.2.2 hx)
  norm_num at hE
  have hTanhLe : ∀ u : ℝ, 0 ≤ u → realTanh u ≤ u := fun u hu => by
    have hDiff : ∀ t : ℝ, HasDerivAt (fun y => y - realTanh y)
        (1 - 4 / (Real.exp t + Real.exp (-t)) ^ 2) t := fun t => by
      have hE1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
      have hE2 : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-t)) t := by
        have hC := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        rw [mul_neg_one] at hC; exact hC
      have hDenPos : 0 < Real.exp t + Real.exp (-t) := by positivity
      have hDiv := (hE1.sub hE2).div (hE1.add hE2) (ne_of_gt hDenPos)
      dsimp only [Pi.sub_apply, Pi.add_apply] at hDiv
      have hEqFn : realTanh = fun y => (Real.exp y - Real.exp (-y)) /
          (Real.exp y + Real.exp (-y)) := funext fun _ => rfl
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
    have h0 := hMono hu
    dsimp only at h0
    have hRT0 : realTanh 0 = 0 := by unfold realTanh; simp
    rw [hRT0, sub_zero] at h0
    linarith
  have hTanhOdd : ∀ u : ℝ, realTanh (-u) = -realTanh u := fun u => by
    unfold realTanh; rw [neg_neg]; ring
  have hSR : (s : ℝ) * realTanh (numerical32 x : ℝ) ≤ (B : ℝ) := by
    rcases hs with rfl | rfl
    · simp only [Rat.cast_one, one_mul] at hSB ⊢
      by_cases hx0 : (0 : ℝ) ≤ (numerical32 x : ℝ)
      · exact (hTanhLe _ hx0).trans (by exact_mod_cast hSB)
      · have hNeg : realTanh (numerical32 x : ℝ) ≤ 0 := by
          have := realTanh_mono (le_of_lt (lt_of_not_ge hx0))
          have hT0 : realTanh 0 = 0 := by unfold realTanh; simp
          linarith
        exact hNeg.trans (by exact_mod_cast hB0)
    · simp only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul] at hSB ⊢
      rw [← hTanhOdd]
      by_cases hx0 : (0 : ℝ) ≤ -(numerical32 x : ℝ)
      · exact (hTanhLe _ hx0).trans (by
          have := (Rat.cast_le (K := ℝ)).mpr hSB; push_cast at this; linarith)
      · have hNeg : realTanh (-(numerical32 x : ℝ)) ≤ 0 := by
          have := realTanh_mono (le_of_lt (lt_of_not_ge hx0))
          have hT0 : realTanh 0 = 0 := by unfold realTanh; simp
          linarith
        exact hNeg.trans (by exact_mod_cast hB0)
  apply (Rat.cast_le (K := ℝ)).mp; push_cast
  rcases hs with rfl | rfl <;> (push_cast at hSR ⊢; linarith [hE.1, hE.2, hSR])

theorem rtrlTrace32_small_props (ePrev g dLoc : Binary32)
    (he : ePrev.Finite) (hg : g.Finite) (hd : dLoc.Finite)
    (heB : |numerical32 ePrev| ≤ 4) (hg0 : 0 ≤ numerical32 g) (hg1 : numerical32 g ≤ 1)
    (hdB : |numerical32 dLoc| ≤ 4) :
    (Acorn.Cslu.rtrlTrace32 ePrev g dLoc).Finite ∧
    |(numerical32 (Acorn.Cslu.rtrlTrace32 ePrev g dLoc) : ℝ) -
      ((1 - (numerical32 g : ℝ)) * (numerical32 ePrev : ℝ) + (numerical32 dLoc : ℝ))| ≤
      1 / 100000 ∧
    (0 ≤ numerical32 ePrev → 0 ≤ numerical32 dLoc →
      0 ≤ numerical32 (Acorn.Cslu.rtrlTrace32 ePrev g dLoc)) := by
  have hF := (rtrlTrace32_props ePrev g dLoc).1
  unfold Acorn.Cslu.rtrlTrace32 at hF ⊢; dsimp only at hF ⊢
  rw [admit32_of_finite ePrev he, admit32_of_finite g hg, admit32_of_finite dLoc hd] at hF ⊢
  set e64 := Conversion.widen ePrev
  set g64 := Conversion.widen g
  set d64 := Conversion.widen dLoc
  have he64F := Conversion.widen_finite ePrev he
  have hg64F := Conversion.widen_finite g hg
  have hd64F := Conversion.widen_finite dLoc hd
  have he64V := numerical_widen_exact ePrev he
  have hg64V := numerical_widen_exact g hg
  have hd64V := numerical_widen_exact dLoc hd
  have hOm := binary64_sub_finite_error PortableTrig.one64 g64 one64_finite hg64F
    (by rw [one64_val, hg64V, abs_le]; constructor <;> linarith)
  set om := PortableTrig.one64.sub g64
  have hOmB := abs_le.mp hOm.2; rw [one64_val, hg64V] at hOmB
  have hOmNonneg : 0 ≤ numerical64 om := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero,
      binary64_sub_roundNearestEven PortableTrig.one64 g64 one64_finite hg64F hOm.1]
    exact roundNearestEven_nonneg Format.binary64 (by
      rw [one64_val, hg64V]; push_cast
      have hG1R := (Rat.cast_le (K := ℝ)).mpr hg1; norm_num at hG1R; linarith)
  have hOmAbs : |numerical64 om| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hM := binary64_mul_finite_error om e64 hOm.1 he64F
    (by rw [abs_mul, he64V]
        nlinarith [abs_nonneg (numerical64 om), abs_nonneg (numerical32 ePrev)])
  set prod := om.mul e64
  have hMB := abs_le.mp hM.2; rw [he64V] at hMB
  have hProdAbs : |numerical64 prod| ≤ 10 := by
    have h1 := abs_le.mp heB
    have h2 : |numerical64 om * numerical32 ePrev| ≤ 8 := by
      rw [abs_mul]; nlinarith [abs_nonneg (numerical64 om), abs_nonneg (numerical32 ePrev)]
    have h2' := abs_le.mp h2
    rw [abs_le]; constructor <;> linarith
  have hA := binary64_add_finite_error prod d64 hM.1 hd64F
    (by rw [hd64V]; have := abs_le.mp hProdAbs; have := abs_le.mp hdB
        rw [abs_le]; constructor <;> linarith)
  set sum64 := prod.add d64
  have hAB := abs_le.mp hA.2; rw [hd64V] at hAB
  have hSumAbs : |numerical64 sum64| ≤ 16 := by
    have := abs_le.mp hProdAbs; have := abs_le.mp hdB
    rw [abs_le]; constructor <;> linarith
  have hN := narrow_finite_and_error sum64 hA.1 (B := 16) (by norm_num) (cast_abs_le_real hSumAbs)
  rw [admit32_of_finite _ hN.1]
  have hUlp : ulp Format.binary32 (numerical64 sum64 : ℝ) ≤ (2 : ℝ) ^ (-19 : Int) := by
    have hB16 : |(numerical64 sum64 : ℝ)| ≤ (2 : ℝ) ^ (4 : Int) := by
      have h1 := cast_abs_le_real hSumAbs; norm_num at h1 ⊢; exact h1
    exact ulp32_le_of_abs_le_zpow (k := 4) (by norm_num) hB16
  refine ⟨hN.1, ?_, ?_⟩
  · have hErrN : |(numerical32 (Conversion.narrow sum64) : ℝ) - (numerical64 sum64 : ℝ)| ≤
        1 / 1000000 := by
      have h1 := hN.2
      norm_num at hUlp
      linarith
    have hOmR : |(numerical64 om : ℝ) - (1 - (numerical32 g : ℝ))| ≤ 1 / 100000000000 := by
      have h1 : |numerical64 om - (1 - numerical32 g)| ≤ 1 / 100000000000 := by
        rw [one64_val, hg64V] at hOm; exact hOm.2.trans (by norm_num)
      simpa using cast_abs_le_real h1
    have hMR : |(numerical64 prod : ℝ) - (numerical64 om : ℝ) * (numerical32 ePrev : ℝ)| ≤
        1 / 100000000000 := by
      have h1 : |numerical64 prod - numerical64 om * numerical32 ePrev| ≤ 1 / 100000000000 := by
        rw [he64V] at hM; exact hM.2.trans (by norm_num)
      simpa using cast_abs_le_real h1
    have hAR : |(numerical64 sum64 : ℝ) -
        ((numerical64 prod : ℝ) + (numerical32 dLoc : ℝ))| ≤
        1 / 100000000000 := by
      have h1 : |numerical64 sum64 - (numerical64 prod + numerical32 dLoc)| ≤
          1 / 100000000000 := by
        rw [hd64V] at hA; exact hA.2.trans (by norm_num)
      simpa using cast_abs_le_real h1
    have hDiffE : |((numerical64 om : ℝ) - (1 - (numerical32 g : ℝ))) *
        (numerical32 ePrev : ℝ)| ≤ 4 / 100000000000 := by
      rw [abs_mul]; have h2 := cast_abs_le_real heB; push_cast at h2
      nlinarith [abs_nonneg ((numerical64 om : ℝ) - (1 - (numerical32 g : ℝ)))]
    have hId : (numerical64 om : ℝ) * (numerical32 ePrev : ℝ) -
        (1 - (numerical32 g : ℝ)) * (numerical32 ePrev : ℝ) =
        ((numerical64 om : ℝ) - (1 - (numerical32 g : ℝ))) *
          (numerical32 ePrev : ℝ) := by ring
    have h1 := abs_le.mp hErrN; have h2 := abs_le.mp hMR; have h3 := abs_le.mp hAR
    have h4 := abs_le.mp hDiffE
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, hId]
  · intro he0 hd0
    have hProd0 : 0 ≤ numerical64 prod := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, binary64_mul_roundNearestEven om e64 hOm.1 he64F hM.1]
      exact roundNearestEven_nonneg Format.binary64 (mul_nonneg (by exact_mod_cast hOmNonneg)
        (by rw [he64V]; exact_mod_cast he0))
    have hSum0 : 0 ≤ numerical64 sum64 := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, binary64_add_roundNearestEven prod d64 hM.1 hd64F hA.1]
      exact roundNearestEven_nonneg Format.binary64 (add_nonneg (by exact_mod_cast hProd0)
        (by rw [hd64V]; exact_mod_cast hd0))
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero, narrow_roundNearestEven sum64 hA.1 hN.1]
    exact roundNearestEven_nonneg Format.binary32 (by exact_mod_cast hSum0)

end AcornVerif.V2.CsluZeroObs
