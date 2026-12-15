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

private theorem r2a2BiasScalarStep_cap_pair (w : WireInterface) (bOld hOld b0 : Binary32)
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

theorem r2a2BiasScalarStep_from_one_bounds (w : WireInterface)
    (wOld bOld hOld vOld rew qAct qPrev : Binary32)
    (hwF : wOld.Finite) (hwB : |numerical32 wOld| ≤ 10)
    (hbF : bOld.Finite) (hbLo : -16 ≤ numerical32 bOld)
    (hbHi : numerical32 bOld ≤ numerical32 r2a2BetaBiasMaxConst)
    (hRew : rew = .zero ∨ rew = Binary32.one ∨ rew = Binary32.one.negate)
    (hqF : qAct.Finite) (hqB : |numerical32 qAct| ≤ 10)
    (hpF : qPrev.Finite) (hpB : |numerical32 qPrev| ≤ 10)
    {dLo dHi : ℚ} (hdLo : -7 / 10 ≤ dLo) (hdHi : dHi ≤ 7 / 10)
    (hBLo : numerical32 r2a2BetaBiasInitConst + dLo ≤ numerical32 bOld)
    (hBHi : numerical32 bOld ≤ numerical32 r2a2BetaBiasInitConst + dHi) :
    let upd := r2a2BiasScalarStep Binary32.one wOld bOld hOld vOld rew qAct qPrev
    let tdExact : ℚ := numerical32 rew + (15938355 / 16777216) * numerical32 qAct -
      numerical32 qPrev
    let tdRaw := admit32 (rew.add ((defaultGamma.mul qAct).sub qPrev))
    let td := tdRaw.project ⟨0x43800000⟩
    upd.1 = Binary32.one ∧
    td.Finite ∧ |numerical32 td - tdExact| ≤ 1 / 100000 ∧
    upd.2.1.Finite ∧ upd.2.2.1.Finite ∧ upd.2.2.2.1.Finite ∧
    -16 ≤ numerical32 upd.2.2.1 ∧
    numerical32 upd.2.2.1 ≤ numerical32 r2a2BetaBiasMaxConst ∧
    (hOld = .zero → numerical32 bOld ≤ -253 / 100 →
      numerical32 upd.2.2.1 = numerical32 bOld) ∧
    (numerical32 bOld + 802 / 10000 ≤ -253 / 100 →
      numerical32 bOld - 91 / 1000 ≤ numerical32 upd.2.2.1 ∧
      numerical32 upd.2.2.1 ≤ numerical32 bOld + 802 / 10000) ∧
    ∃ effA : ℚ,
      min ((1 / 16 : ℚ) * (1 + (dLo - 91 / 1000) / 4) ^ 4 - 1 / 100000)
          (799 / 10000) ≤ effA ∧
      (hOld = .zero → numerical32 bOld ≤ -253 / 100 →
        (1 / 16 : ℚ) * (1 + dLo / 4) ^ 4 - 1 / 100000 ≤ effA ∧
        effA ≤ (1 / 16 : ℚ) * ((1 - dHi / 4)⁻¹) ^ 4 + 1 / 100000) ∧
      effA ≤ min (801 / 10000)
        ((1 / 16 : ℚ) * ((1 - (dHi + 91 / 1000) / 4)⁻¹) ^ 4 + 1 / 100000) ∧
      |numerical32 upd.2.1 - (numerical32 wOld + effA * numerical32 td)| ≤ 1 / 100000 := by
  dsimp only
  have hRn := r2a2BiasScalarStep_rewNorm_from_one rew hRew
  have hRewF : rew.Finite := by rcases hRew with rfl | rfl | rfl <;> decide
  have hRewB : |numerical32 rew| ≤ 1 := by
    rcases hRew with rfl | rfl | rfl
    · rw [zero32_val, abs_zero]; norm_num
    · rw [one32_val, abs_one]
    · rw [negOne32_val, abs_neg, abs_one]
  have hGamF : defaultGamma.Finite := by decide
  have hGamV : numerical32 defaultGamma = 15938355 / 16777216 := by
    change (1 : ℚ) * 15938355 * (2 : ℚ) ^ (-24 : Int) = 15938355 / 16777216; norm_num
  have hGq := binary32_rounded_mul defaultGamma qAct hGamF hqF (by
    rw [abs_mul, hGamV, abs_of_nonneg (by norm_num)]; nlinarith)
  have hGqR := binary32_mul_relative defaultGamma qAct hGamF hqF hGq.1
  rw [hGamV] at hGqR
  have hGqB : |numerical32 (defaultGamma.mul qAct)| ≤ 11 := by
    have hE := abs_le.mp hGqR
    have h1 : |(15938355 / 16777216 : ℚ) * numerical32 qAct| ≤ 10 := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]; nlinarith
    have h1' := abs_le.mp h1
    rw [abs_le]; constructor <;> linarith
  have hSubF : ((defaultGamma.mul qAct).sub qPrev).Finite :=
    b32_sub_finite (defaultGamma.mul qAct) qPrev hGq.1 hpF (by
      have := abs_le.mp hGqB; have := abs_le.mp hpB; rw [abs_le]; constructor <;> linarith)
  have hSubR : |numerical32 ((defaultGamma.mul qAct).sub qPrev) -
      (numerical32 (defaultGamma.mul qAct) - numerical32 qPrev)| ≤ 1 / 400000 := by
    have h1 := binary32_sub_relative (defaultGamma.mul qAct) qPrev hGq.1 hpF hSubF
    have h2 : |numerical32 (defaultGamma.mul qAct) - numerical32 qPrev| ≤ 21 := by
      have := abs_le.mp hGqB; have := abs_le.mp hpB; rw [abs_le]; constructor <;> linarith
    have h3 : (1 : ℚ) / 2 ^ 24 * 21 + 1 / 2 ^ 150 ≤ 1 / 400000 := by norm_num
    nlinarith [h1, h2, h3]
  have hSubB : |numerical32 ((defaultGamma.mul qAct).sub qPrev)| ≤ 22 := by
    have h1 := abs_le.mp hSubR; have h2 := abs_le.mp hGqB; have h3 := abs_le.mp hpB
    rw [abs_le]; constructor <;> linarith
  have hAdd := binary32_rounded_add rew ((defaultGamma.mul qAct).sub qPrev) hRewF hSubF (by
    have := abs_le.mp hRewB; have := abs_le.mp hSubB
    rw [abs_le]; constructor <;> linarith)
  have hAddR := binary32_add_relative rew ((defaultGamma.mul qAct).sub qPrev) hRewF hSubF hAdd.1
  set tdRaw := admit32 (rew.add ((defaultGamma.mul qAct).sub qPrev))
  have hTdRawEq : tdRaw = rew.add ((defaultGamma.mul qAct).sub qPrev) :=
    admit32_of_finite _ hAdd.1
  have hTdRawErr : |numerical32 tdRaw -
      (numerical32 rew + (15938355 / 16777216) * numerical32 qAct - numerical32 qPrev)| ≤
      1 / 100000 := by
    rw [hTdRawEq]
    have h1 := abs_le.mp hAddR; have h2 := abs_le.mp hSubR; have h3 := abs_le.mp hGqR
    have hB1 : |numerical32 rew + numerical32 ((defaultGamma.mul qAct).sub qPrev)| ≤ 23 := by
      have := abs_le.mp hRewB; have := abs_le.mp hSubB; rw [abs_le]; constructor <;> linarith
    have hB2 : |(15938355 / 16777216 : ℚ) * numerical32 qAct| ≤ 10 := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]; nlinarith
    have hC1 : (1 : ℚ) / 2 ^ 24 * 23 + 1 / 2 ^ 150 ≤ 1 / 500000 := by norm_num
    have hC2 : (1 : ℚ) / 2 ^ 24 * 10 + 1 / 2 ^ 150 ≤ 1 / 1000000 := by norm_num
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, hB1, hB2, hC1, hC2]
  have hTdRawB : |numerical32 tdRaw| ≤ 25 := by
    have h1 := abs_le.mp hTdRawErr; have h2 := abs_le.mp hRewB; have h3 := abs_le.mp hqB
    have h4 := abs_le.mp hpB; rw [abs_le]; constructor <;> linarith
  have hTdRawF : tdRaw.Finite := by rw [hTdRawEq]; exact hAdd.1
  set td := tdRaw.project ⟨0x43800000⟩
  have hClipF : (⟨0x43800000⟩ : Binary32).Finite := by decide
  have hClipNegF : (⟨0x43800000⟩ : Binary32).negate.Finite := by decide
  have hClipV : numerical32 (⟨0x43800000⟩ : Binary32) = 256 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-15 : Int) = 256; norm_num
  have hClipNegV : numerical32 (⟨0x43800000⟩ : Binary32).negate = -256 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-15 : Int) = -256; norm_num
  have hTdEq : numerical32 td = numerical32 tdRaw := by
    have hProjId : td = tdRaw := by
      unfold td Binary32.project
      have hNotNaN : tdRaw.isNaN = false := Binary32.finite_not_nan tdRaw hTdRawF
      have hB := abs_le.mp hTdRawB
      have hNLtHi : (⟨0x43800000⟩ : Binary32).less tdRaw = false := by
        rw [numerical32_less _ _ hClipF hTdRawF, hClipV]
        exact decide_eq_false (not_lt.mpr (by linarith))
      have hNLtLo : tdRaw.less (⟨0x43800000⟩ : Binary32).negate = false := by
        rw [numerical32_less _ _ hTdRawF hClipNegF, hClipNegV]
        exact decide_eq_false (not_lt.mpr (by linarith))
      rw [ite_eq_right (by rw [hNotNaN]; exact Bool.false_ne_true),
        ite_eq_right (by rw [hNLtHi]; exact Bool.false_ne_true),
        ite_eq_right (by rw [hNLtLo]; exact Bool.false_ne_true)]
    rw [hProjId]
  have hTdF : td.Finite := (b32_project_256_finite_bound tdRaw).1
  unfold r2a2BiasScalarStep; dsimp only
  rw [hRn]; dsimp only
  set g := admit32 ((td.mul Binary32.one).mul hOld)
  set vNew := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV vOld (abs32 g)
  set u := maxEmaNorm defaultR2A2CapOps defaultNormMin g vNew
  set lin := admit32 (defaultMetaStep.mul u)
  set dB := admit32 (lin.sub (admit32 (defaultItoKappa.mul (lin.mul lin))))
  set b0 := ((admit32 bOld).add (admit32 dB)).saturate defaultBetaMin r2a2BetaBiasMaxConst
  set a0 := stepSize32 b0
  have hDbEq : (vNew, dB) = computeDb defaultR2A2CapOps (Acorn.R2A2Cap.Config.forWire w) td
      Binary32.one hOld vOld := by
    unfold computeDb
    have hAbs1 : (abs32 Binary32.one == Binary32.zero) = false := by decide
    rw [ite_eq_right (by rw [hAbs1]; decide)]; rfl
  have hIto := computeDb_default_ito_bounded w td Binary32.one hOld vOld
  dsimp only at hIto
  rw [← hDbEq] at hIto
  have hDbF : dB.Finite := hIto.1
  have hDbAbs : |numerical32 dB| ≤ 1 / 10 := hIto.2.1
  have hB0Eq : b0 = updateBeta32 (Acorn.R2A2Cap.Config.forWire w) .bias bOld dB := by
    unfold updateBeta32
    rw [forWire_betaMin, Acorn.R2A2Cap.Config.betaMaxOf, forWire_betaMaxBias, r2a2_ln_biasMax]
  have hB0St := updateBeta32_and_stepSize32_bounds w .bias bOld dB
  dsimp only at hB0St
  rw [← hB0Eq] at hB0St
  have hB0F : b0.Finite := hB0St.1
  have hB0LoMin : -16 ≤ numerical32 b0 := by
    have := hB0St.2.1
    rwa [forWire_betaMin, defaultBetaMin_val] at this
  have hB0HiMax : numerical32 b0 ≤ numerical32 r2a2BetaBiasMaxConst := by
    have := hB0St.2.2.1
    rwa [forWire_betaMaxOf_bias, r2a2_ln_biasMax] at this
  have hA0F : a0.Finite := hB0St.2.2.2.1
  have hA0Pos : 0 < numerical32 a0 := hB0St.2.2.2.2.1
  have hA0Le : numerical32 a0 ≤ numerical32 defaultEtaBias + 1 / 1000000 := by
    have := hB0St.2.2.2.2.2
    rwa [forWire_etaOf_bias] at this
  have hB0Add := binary32_rounded_add bOld dB hbF hDbF (by
    have hM : numerical32 r2a2BetaBiasMaxConst ≤ -1 := by
      rw [← r2a2_ln_biasMax]; exact etaBias_ln_spec.2.2.2.1
    have h1 := abs_le.mp hDbAbs; rw [abs_le]; constructor <;> linarith)
  have hB0AddR := binary32_add_relative bOld dB hbF hDbF hB0Add.1
  have hB0AddErr : |numerical32 (bOld.add dB) - (numerical32 bOld + numerical32 dB)| ≤
      1 / 500000 := by
    have hM : numerical32 r2a2BetaBiasMaxConst ≤ -1 := by
      rw [← r2a2_ln_biasMax]; exact etaBias_ln_spec.2.2.2.1
    have h1 := abs_le.mp hDbAbs
    have hS : |numerical32 bOld + numerical32 dB| ≤ 17 := by rw [abs_le]; constructor <;> linarith
    have hC : (1 : ℚ) / 2 ^ 24 * 17 + 1 / 2 ^ 150 ≤ 1 / 500000 := by norm_num
    nlinarith [hB0AddR, hS, hC]
  have hB0ValEq : numerical32 b0 =
      max (-16) (min (numerical32 r2a2BetaBiasMaxConst) (numerical32 (bOld.add dB))) := by
    dsimp only [b0]; rw [admit32_of_finite bOld hbF, admit32_of_finite dB hDbF,
      saturate32_val defaultBetaMin r2a2BetaBiasMaxConst (bOld.add dB) (by decide) (by decide)
        (by rw [defaultBetaMin_val, ← r2a2_ln_biasMax]
            linarith [etaBias_ln_spec.2.2.1]) hB0Add.1,
      defaultBetaMin_val]
  have hB0Range : numerical32 bOld - 91 / 1000 ≤ numerical32 b0 ∧
      numerical32 b0 ≤ numerical32 bOld + 802 / 10000 := by
    have hI := hIto.2.2 (by decide : abs32 Binary32.one ≠ .zero)
    have hU := maxEmaNorm_props (Acorn.R2A2Cap.Config.forWire w).normMin g vNew
    have hUAbs : |numerical32 u| ≤ 1 := abs_le.mpr ⟨hU.2.1, hU.2.2.1⟩
    have hDbTight : |numerical32 dB| ≤ 9 / 100 ∧ numerical32 dB ≤ 801 / 10000 := by
      have hDbIto : dB = (defaultMetaStep.mul u).sub
          (defaultItoKappa.mul ((defaultMetaStep.mul u).mul (defaultMetaStep.mul u))) :=
        hI.2.2.2.2.1
      rw [hDbIto]
      exact r2a2BiasScalarStep_dB_tight u hU.1 hUAbs hI.1 hI.2.1 hI.2.2.1 hI.2.2.2.1
    have hE := abs_le.mp hB0AddErr; have hD := abs_le.mp hDbTight.1
    rw [hB0ValEq]
    constructor
    · refine le_max_of_le_right (le_min (by linarith only [hbHi, hE.1, hD.1])
        (by linarith only [hE.1, hD.1]))
    · refine max_le (by linarith only [hbLo, hE.2, hDbTight.2])
        (min_le_of_right_le (by linarith only [hE.2, hDbTight.2]))
  clear hIto hB0St
  have hH0Db : hOld = .zero → numerical32 b0 = numerical32 bOld := by
    intro hZ
    subst hZ
    have hDb0 : numerical32 dB = 0 :=
      r2a2BiasScalarStep_h0_dB_zero td vOld hTdF (by rw [hTdEq]; exact hTdRawB)
    have hAddEq : numerical32 (bOld.add dB) = numerical32 bOld := by
      have h1 := binary32_add_roundNearestEven bOld dB hbF hDbF hB0Add.1
      rw [hDb0, Rat.cast_zero, add_zero, roundNearestEven_exact32 bOld hbF] at h1
      exact Rat.cast_injective h1
    rw [hB0ValEq, hAddEq, min_eq_right hbHi, max_eq_right hbLo]
  set pair :=
    if defaultEtaBias.less a0 then
      let sc := admit32 (defaultEtaBias.div a0)
      (((admit32 b0).add (admit32 (admit32 (Portable.ln sc)))).saturate
        defaultBetaMin r2a2BetaBiasMaxConst,
       admit32 (a0.mul sc))
    else (b0, a0)
  have hPairProps := r2a2BiasScalarStep_cap_pair w bOld hOld b0 dLo dHi hdLo hdHi hBLo hBHi
    hB0F hB0LoMin hB0HiMax hA0F hA0Pos hA0Le hB0Range hH0Db
  dsimp only at hPairProps
  set effA := pair.2
  have hTdB : |numerical32 td| ≤ 25 := by rw [hTdEq]; exact hTdRawB
  have hEffAB : 0 ≤ numerical32 effA ∧ numerical32 effA ≤ 801 / 10000 :=
    ⟨hPairProps.2.2.2.2.1, hPairProps.2.2.2.2.2.2.1.trans (min_le_left _ _)⟩
  have hStepM := binary32_rounded_mul effA td hPairProps.2.2.2.1 hTdF (by
    rw [abs_mul, abs_of_nonneg hEffAB.1]
    nlinarith only [hTdB, abs_nonneg (numerical32 td), hEffAB.1, hEffAB.2])
  have hStepR := binary32_mul_relative effA td hPairProps.2.2.2.1 hTdF hStepM.1
  have hStepB : |numerical32 (effA.mul td)| ≤ 3 := by
    have hE := abs_le.mp hStepR
    have hP : |numerical32 effA * numerical32 td| ≤ 25 * (801 / 10000) := by
      rw [abs_mul, abs_of_nonneg hEffAB.1]
      nlinarith only [hTdB, abs_nonneg (numerical32 td), hEffAB.1, hEffAB.2]
    have hP' := abs_le.mp hP
    have hC : (1 : ℚ) / 2 ^ 24 * (25 * (801 / 10000)) + 1 / 2 ^ 150 ≤ 1 / 100000 := by norm_num
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hP, hP'.1, hP'.2, hC]
  have hWAdd := binary32_rounded_add wOld (effA.mul td) hwF hStepM.1 (by
    have h1 := abs_le.mp hwB; have h2 := abs_le.mp hStepB
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2])
  have hWAddR := binary32_add_relative wOld (effA.mul td) hwF hStepM.1 hWAdd.1
  have hWAddErr : |numerical32 (wOld.add (effA.mul td)) -
      (numerical32 wOld + numerical32 effA * numerical32 td)| ≤ 1 / 100000 := by
    have h1 := abs_le.mp hWAddR; have h2 := abs_le.mp hStepR
    have hB1 : |numerical32 wOld + numerical32 (effA.mul td)| ≤ 14 := by
      have hA := abs_le.mp hwB; have hB := abs_le.mp hStepB
      rw [abs_le]; constructor <;> linarith only [hA.1, hA.2, hB.1, hB.2]
    have hB2 : |numerical32 effA * numerical32 td| ≤ 3 := by
      rw [abs_mul, abs_of_nonneg hEffAB.1]
      nlinarith only [hTdB, abs_nonneg (numerical32 td), hEffAB.1, hEffAB.2]
    have hC1 : (1 : ℚ) / 2 ^ 24 * 14 + 1 / 2 ^ 150 ≤ 1 / 500000 := by norm_num
    have hC2 : (1 : ℚ) / 2 ^ 24 * 3 + 1 / 2 ^ 150 ≤ 1 / 500000 := by norm_num
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hB1, hB2, hC1, hC2]
  have hWAddAbs : |numerical32 (wOld.add (effA.mul td))| ≤ 20 := by
    have h1 := abs_le.mp hWAddErr; have h2 := abs_le.mp hwB
    have h3 : |numerical32 effA * numerical32 td| ≤ 3 := by
      rw [abs_mul, abs_of_nonneg hEffAB.1]
      nlinarith only [hTdB, abs_nonneg (numerical32 td), hEffAB.1, hEffAB.2]
    have h3' := abs_le.mp h3
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3'.1, h3'.2]
  have hWbF : defaultWeightBound.Finite := by decide
  have hWbNegF : defaultWeightBound.negate.Finite := by decide
  have hWbV : numerical32 defaultWeightBound = 512 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = 512; norm_num
  have hWbNegV : numerical32 defaultWeightBound.negate = -512 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-14 : Int) = -512; norm_num
  have hSatW := saturate32_exact defaultWeightBound.negate defaultWeightBound
    (wOld.add (effA.mul td)) hWbNegF hWbF (by rw [hWbNegV, hWbV]; norm_num)
  have hWSatEq : numerical32 ((wOld.add (effA.mul td)).saturate defaultWeightBound.negate
      defaultWeightBound) = numerical32 (wOld.add (effA.mul td)) := by
    rw [saturate32_val _ _ _ hWbNegF hWbF (by rw [hWbNegV, hWbV]; norm_num) hWAdd.1, hWbNegV, hWbV]
    have hB := abs_le.mp hWAddAbs
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hSatH := saturate32_exact defaultWeightBound.negate defaultWeightBound
    ((hOld.mul (clampNonneg32 (Binary32.one.sub effA))).add (effA.mul td))
    hWbNegF hWbF (by rw [hWbNegV, hWbV]; norm_num)
  refine ⟨rfl, hTdF, by rw [hTdEq]; exact hTdRawErr, hSatW.1, hPairProps.1, hSatH.1,
    hPairProps.2.1, hPairProps.2.2.1,
    fun hZ h253 => (hPairProps.2.2.2.2.2.2.2.1 hZ h253).1,
    fun h253 => by
      rw [hPairProps.2.2.2.2.2.2.2.2 h253]
      exact ⟨hB0Range.1, hB0Range.2⟩,
    numerical32 effA, hPairProps.2.2.2.2.2.1,
    fun hZ h253 => (hPairProps.2.2.2.2.2.2.2.1 hZ h253).2,
    hPairProps.2.2.2.2.2.2.1, by rw [hWSatEq]; exact hWAddErr⟩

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
