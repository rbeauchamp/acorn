module

public import AcornVerif.V2.CsluZeroObsPart2a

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

theorem r2a2BiasScalarStep_cap_pair (w : WireInterface) (bOld hOld b0 : Binary32)
    (dLo dHi : ℚ) (hdLo : -7 / 10 ≤ dLo) (hdHi : dHi ≤ 7 / 10)
    (hBLo : numerical32 r2a2BetaBiasInitConst + dLo ≤ numerical32 bOld)
    (hBHi : numerical32 bOld ≤ numerical32 r2a2BetaBiasInitConst + dHi)
    (hB0F : b0.Finite) (hB0LoMin : -16 ≤ numerical32 b0)
    (hB0HiMax : numerical32 b0 ≤ numerical32 r2a2BetaBiasMaxConst)
    (hA0F : (stepSize32 b0).Finite) (hA0Pos : 0 < numerical32 (stepSize32 b0))
    (hA0Le : numerical32 (stepSize32 b0) ≤ numerical32 defaultEtaBias + 1 / 1000000)
    (hB0Range : numerical32 bOld - 91 / 1000 ≤ numerical32 b0 ∧
      numerical32 b0 ≤ numerical32 bOld + 802 / 10000)
    (hH0Db : hOld = .zero → numerical32 b0 = numerical32 bOld) :
    let a0 := stepSize32 b0
    let pair :=
      if defaultEtaBias.less a0 then
        let sc := admit32 (defaultEtaBias.div a0)
        (((admit32 b0).add (admit32 (admit32 (Portable.ln sc)))).saturate
          defaultBetaMin r2a2BetaBiasMaxConst,
         admit32 (a0.mul sc))
      else (b0, a0)
    pair.1.Finite ∧ -16 ≤ numerical32 pair.1 ∧
      numerical32 pair.1 ≤ numerical32 r2a2BetaBiasMaxConst ∧
      pair.2.Finite ∧ 0 ≤ numerical32 pair.2 ∧
      min ((1 / 16 : ℚ) * (1 + (dLo - 91 / 1000) / 4) ^ 4 - 1 / 100000)
          (799 / 10000) ≤ numerical32 pair.2 ∧
      numerical32 pair.2 ≤ min (801 / 10000)
        ((1 / 16 : ℚ) * ((1 - (dHi + 91 / 1000) / 4)⁻¹) ^ 4 + 1 / 100000) ∧
      (hOld = .zero → numerical32 bOld ≤ -253 / 100 →
        numerical32 pair.1 = numerical32 bOld ∧
        (1 / 16 : ℚ) * (1 + dLo / 4) ^ 4 - 1 / 100000 ≤ numerical32 pair.2 ∧
        numerical32 pair.2 ≤ (1 / 16 : ℚ) * ((1 - dHi / 4)⁻¹) ^ 4 + 1 / 100000) ∧
      (numerical32 bOld + 802 / 10000 ≤ -253 / 100 → pair.1 = b0) := by
  dsimp only
  set a0 := stepSize32 b0
  have hLeNeg253 : numerical32 b0 ≤ -253 / 100 → defaultEtaBias.less a0 = false :=
    stepSize32_le_etaBias_of_le_neg253 w b0 hB0F hB0LoMin
  have hA0Bnd : (1 / 16 : ℚ) * (1 + (dLo - 91 / 1000) / 4) ^ 4 - 1 / 100000 ≤
        numerical32 a0 ∧
      numerical32 a0 ≤
        (1 / 16 : ℚ) * ((1 - (dHi + 91 / 1000) / 4)⁻¹) ^ 4 + 1 / 100000 :=
    (stepSize32_bias_bounds w b0 hB0F hB0LoMin hB0HiMax
      (by linarith only [hdLo]) (by linarith only [hdHi])
      (by linarith only [hB0Range.1, hBLo]) (by linarith only [hB0Range.2, hBHi])).2
  have hEBV : numerical32 defaultEtaBias = 5368709 / 67108864 := defaultEtaBias_val
  by_cases hGt : defaultEtaBias.less a0 = true
  · rw [ite_eq_left hGt]
    rw [numerical32_less _ _ (by decide) hA0F, hEBV, decide_eq_true_eq] at hGt
    have hScF : (defaultEtaBias.div a0).Finite :=
      b32_div_finite defaultEtaBias a0 (by decide) hA0F (ne_of_gt hA0Pos) (by
        rw [abs_div, hEBV, abs_of_pos hA0Pos, abs_of_nonneg (by norm_num),
          div_le_iff₀ hA0Pos]; linarith only [hGt])
    have hScR : |numerical32 (defaultEtaBias.div a0) -
        numerical32 defaultEtaBias / numerical32 a0| ≤ 1 / 1000000 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have hR := binary32_div_roundNearestEven defaultEtaBias a0 (by decide) hA0F
        (ne_of_gt hA0Pos) hScF
      have hA0PosR : (0 : ℝ) < (numerical32 a0 : ℝ) := by
        simpa using (Rat.cast_lt (K := ℝ)).mpr hA0Pos
      have hGtR : (numerical32 defaultEtaBias : ℝ) ≤ (numerical32 a0 : ℝ) := by
        apply (Rat.cast_le (K := ℝ)).mpr; rw [hEBV]; exact hGt.le
      have hQ : (numerical32 defaultEtaBias : ℝ) / (numerical32 a0 : ℝ) ≤ 1 := by
        rw [div_le_one hA0PosR]; exact hGtR
      have hQ0 : 0 ≤ (numerical32 defaultEtaBias : ℝ) / (numerical32 a0 : ℝ) :=
        div_nonneg (by rw [hEBV]; norm_num) hA0PosR.le
      have hErr := roundNearestEven_half_ulp Format.binary32
        ((numerical32 defaultEtaBias : ℝ) / (numerical32 a0 : ℝ))
      have hU := ulp32_le_m23 (by rw [abs_of_nonneg hQ0]; simpa using hQ)
      norm_num at hU
      rw [hR]
      exact hErr.trans (by linarith only [hU])
    have hScB : 999 / 1000 ≤ numerical32 (defaultEtaBias.div a0) ∧
        numerical32 (defaultEtaBias.div a0) ≤ 1001 / 1000 := by
      have hE := abs_le.mp hScR
      have hA0LeV : numerical32 a0 ≤ 5368709 / 67108864 + 1 / 1000000 := by
        rwa [hEBV] at hA0Le
      have hQ1 : 9999 / 10000 ≤ numerical32 defaultEtaBias / numerical32 a0 := by
        rw [div_le_div_iff₀ (by norm_num) hA0Pos, hEBV]; linarith only [hA0LeV]
      have hQ2 : numerical32 defaultEtaBias / numerical32 a0 ≤ 1 := by
        rw [div_le_one hA0Pos, hEBV]; linarith only [hGt]
      constructor <;> linarith only [hE.1, hE.2, hQ1, hQ2]
    set sc := admit32 (defaultEtaBias.div a0)
    have hScEq : sc = defaultEtaBias.div a0 := admit32_of_finite _ hScF
    have hA0LeV : numerical32 a0 ≤ 5368709 / 67108864 + 1 / 1000000 := by
      rwa [hEBV] at hA0Le
    have hEffM := binary32_rounded_mul a0 sc hA0F (by rw [hScEq]; exact hScF) (by
      rw [hScEq, abs_mul, abs_of_pos hA0Pos, abs_of_nonneg (by linarith only [hScB.1])]
      nlinarith only [hA0LeV, hScB.2, hA0Pos])
    have hEffR := binary32_mul_relative a0 sc hA0F (by rw [hScEq]; exact hScF) hEffM.1
    have hEffClose : 799 / 10000 ≤ numerical32 (admit32 (a0.mul sc)) ∧
        numerical32 (admit32 (a0.mul sc)) ≤ 801 / 10000 := by
      rw [admit32_of_finite _ hEffM.1]
      have hE := abs_le.mp hEffR; rw [hScEq] at hE ⊢
      have hP : |numerical32 a0 * numerical32 (defaultEtaBias.div a0) -
          numerical32 defaultEtaBias| ≤ 1 / 100000 := by
        have h1 := abs_le.mp hScR
        have hMul : numerical32 a0 * (numerical32 defaultEtaBias / numerical32 a0) =
            numerical32 defaultEtaBias := mul_div_cancel₀ _ (ne_of_gt hA0Pos)
        rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, hMul, hA0Pos, hA0LeV]
      have hP' := abs_le.mp hP
      rw [hEBV] at hP'
      have hB : |numerical32 a0 * numerical32 (defaultEtaBias.div a0)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith only [hP'.1, hP'.2]
      have hC : (1 : ℚ) / 2 ^ 24 * 1 + 1 / 2 ^ 150 ≤ 1 / 100000 := by norm_num
      constructor <;> linarith only [hE.1, hE.2, hP'.1, hP'.2, hB, hC]
    have hEffLeA0 : numerical32 (admit32 (a0.mul sc)) ≤ numerical32 a0 := by
      rw [admit32_of_finite _ hEffM.1]
      have hScLe1 : numerical32 sc ≤ 1 := by
        rw [hScEq]
        apply (Rat.cast_le (K := ℝ)).mp; push_cast
        have hOneR : roundNearestEven Format.binary32 (1 : ℝ) = 1 := by
          have h := roundNearestEven_exact32 Binary32.one one32_finite
          rw [one32_val, Rat.cast_one] at h; exact h
        rw [binary32_div_roundNearestEven defaultEtaBias a0 (by decide) hA0F (ne_of_gt hA0Pos) hScF,
          ← hOneR]
        apply roundNearestEven_mono
        have hA0PosR : (0 : ℝ) < (numerical32 a0 : ℝ) := by
          simpa using (Rat.cast_lt (K := ℝ)).mpr hA0Pos
        rw [div_le_one hA0PosR]
        apply (Rat.cast_le (K := ℝ)).mpr; rw [hEBV]; exact hGt.le
      apply (Rat.cast_le (K := ℝ)).mp
      have hA0PosR : (0 : ℝ) ≤ (numerical32 a0 : ℝ) := by
        simpa using (Rat.cast_le (K := ℝ)).mpr hA0Pos.le
      have hScLe1R : (numerical32 sc : ℝ) ≤ 1 := by
        simpa using (Rat.cast_le (K := ℝ)).mpr hScLe1
      calc (numerical32 (a0.mul sc) : ℝ)
          = roundNearestEven Format.binary32 ((numerical32 a0 : ℝ) * (numerical32 sc : ℝ)) :=
            binary32_mul_roundNearestEven a0 sc hA0F (by rw [hScEq]; exact hScF) hEffM.1
        _ ≤ roundNearestEven Format.binary32 (numerical32 a0 : ℝ) :=
            roundNearestEven_mono _ (by nlinarith only [hA0PosR, hScLe1R])
        _ = (numerical32 a0 : ℝ) := roundNearestEven_exact32 a0 hA0F
    have hSatBNew := saturate32_exact defaultBetaMin r2a2BetaBiasMaxConst
      ((admit32 b0).add (admit32 (admit32 (Portable.ln sc)))) (by decide) (by decide) (by
        rw [defaultBetaMin_val, ← r2a2_ln_biasMax]
        linarith only [etaBias_ln_spec.2.2.1])
    refine ⟨hSatBNew.1, by rw [← defaultBetaMin_val]; exact hSatBNew.2.1, hSatBNew.2.2.1,
      admit32_finite _, by linarith only [hEffClose.1], min_le_of_right_le hEffClose.1,
      le_min hEffClose.2 (hEffLeA0.trans hA0Bnd.2), ?_, ?_⟩
    · intro hZ h253
      exfalso
      have hB0Old := hH0Db hZ
      have hOldMax := hLeNeg253 (by rw [hB0Old]; exact h253)
      rw [numerical32_less _ _ (by decide) hA0F, hEBV, decide_eq_false_iff_not] at hOldMax
      exact hOldMax hGt
    · intro h253
      exfalso
      have hF := hLeNeg253 (by linarith only [hB0Range.2, h253])
      rw [numerical32_less _ _ (by decide) hA0F, hEBV, decide_eq_false_iff_not] at hF
      exact hF hGt
  · rw [ite_eq_right hGt]
    have hA0LeEB : numerical32 a0 ≤ numerical32 defaultEtaBias := by
      have hF := Bool.eq_false_iff.mpr hGt
      rw [numerical32_less _ _ (by decide) hA0F, decide_eq_false_iff_not] at hF
      linarith only [hF]
    refine ⟨hB0F, hB0LoMin, hB0HiMax, hA0F, hA0Pos.le,
      min_le_of_left_le hA0Bnd.1,
      le_min (by rw [hEBV] at hA0LeEB; linarith only [hA0LeEB]) hA0Bnd.2, ?_,
      fun _ => rfl⟩
    intro hZ _
    have hB0Old := hH0Db hZ
    have hSt0 := stepSize32_bias_bounds w b0 hB0F hB0LoMin hB0HiMax (dLo := dLo) (dHi := dHi)
      (by linarith only [hdLo]) (by linarith only [hdHi])
      (by rw [hB0Old]; exact hBLo) (by rw [hB0Old]; exact hBHi)
    exact ⟨hB0Old, hSt0.2.1, hSt0.2.2⟩

theorem csluStep32_signed_upper (s : ℚ) (hs : s = 1 ∨ s = -1)
    (hPrev g v : Binary32) (hh : hPrev.Finite) (hg : g.Finite) (hv : v.Finite)
    (hhB : |numerical32 hPrev| ≤ 1) (hg0 : 0 ≤ numerical32 g) (hg1 : numerical32 g ≤ 1)
    (hvB : |numerical32 v| ≤ 1) {H V : ℚ} (hSH : s * numerical32 hPrev ≤ H)
    (hSV : s * numerical32 v ≤ V) :
    s * numerical32 (Acorn.Cslu.csluStep32 hPrev g v) ≤
      (1 - numerical32 g) * H + numerical32 g * V + 1 / 1000000 := by
  have hP := (csluStep32_props hPrev g v).2.1 hh hg hv (abs_le.mp hhB).1 (abs_le.mp hhB).2
    hg0 hg1 (abs_le.mp hvB).1 (abs_le.mp hvB).2
  have hE := abs_le.mp hP.2.2
  have h1 : (1 - (numerical32 g : ℝ)) * ((s : ℝ) * (numerical32 hPrev : ℝ)) ≤
      (1 - (numerical32 g : ℝ)) * (H : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hSH) (by
      have hG1R : (numerical32 g : ℝ) ≤ 1 := by
        have := (Rat.cast_le (K := ℝ)).mpr hg1; norm_num at this; exact this
      linarith)
  have h2 : (numerical32 g : ℝ) * ((s : ℝ) * (numerical32 v : ℝ)) ≤
      (numerical32 g : ℝ) * (V : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hSV) (by exact_mod_cast hg0)
  apply (Rat.cast_le (K := ℝ)).mp; push_cast
  rcases hs with rfl | rfl <;> (push_cast at h1 h2 ⊢; linarith [hE.1, hE.2, h1, h2])

theorem csluStep32_diff_monotone (s : ℚ) (hs : s = 1 ∨ s = -1)
    (hPrev g v : Binary32) (hh : hPrev.Finite) (hg : g.Finite) (hv : v.Finite)
    (hhB : |numerical32 hPrev| ≤ 1) (hg0 : 0 ≤ numerical32 g) (hg1 : numerical32 g ≤ 1)
    (hvB : |numerical32 v| ≤ 1) {eps δ : ℚ}
    (hLo : min (-eps) (s * numerical32 v - 5 / 100000) ≤ s * numerical32 hPrev)
    (hVHi : s * numerical32 v ≤ δ) (hEps0 : 0 ≤ eps + δ) :
    s * (numerical32 (Acorn.Cslu.csluStep32 hPrev g v) - numerical32 hPrev) ≤
      numerical32 g * (eps + δ + 5 / 100000) + 1 / 1000000 := by
  have hP := (csluStep32_props hPrev g v).2.1 hh hg hv (abs_le.mp hhB).1 (abs_le.mp hhB).2
    hg0 hg1 (abs_le.mp hvB).1 (abs_le.mp hvB).2
  have hE := abs_le.mp hP.2.2
  have hGap : s * numerical32 v - s * numerical32 hPrev ≤ eps + δ + 5 / 100000 := by
    rcases le_total (-eps) (s * numerical32 v - 5 / 100000) with hM | hM
    · rw [min_eq_left hM] at hLo; linarith
    · rw [min_eq_right hM] at hLo; linarith
  have hMul : (numerical32 g : ℝ) * ((s : ℝ) * (numerical32 v : ℝ) -
      (s : ℝ) * (numerical32 hPrev : ℝ)) ≤
      (numerical32 g : ℝ) * ((eps : ℝ) + (δ : ℝ) + 5 / 100000) := by
    have hGapR : (s : ℝ) * (numerical32 v : ℝ) - (s : ℝ) * (numerical32 hPrev : ℝ) ≤
        (eps : ℝ) + (δ : ℝ) + 5 / 100000 := by
      have := (Rat.cast_le (K := ℝ)).mpr hGap; push_cast at this; linarith
    exact mul_le_mul_of_nonneg_left hGapR (by exact_mod_cast hg0)
  apply (Rat.cast_le (K := ℝ)).mp; push_cast
  rcases hs with rfl | rfl <;> (push_cast at hMul ⊢; linarith [hE.1, hE.2, hMul])

end AcornVerif.V2.CsluZeroObs
