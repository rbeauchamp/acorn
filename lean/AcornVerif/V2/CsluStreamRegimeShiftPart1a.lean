module

public import AcornVerif.V2.CsluStreamCore
public import AcornVerif.V2.CsluZeroObsPart2

@[expose] public section

namespace AcornVerif.V2.CsluStreamRegimeShift

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open Float.Model (Format)
open AcornVerif.Intent.R2A2CapImplementation
  (admit32_of_finite admit32_finite updateBeta32_and_stepSize32_bounds)
open AcornVerif.Intent.R2A2CapImplementation.Internal
  (saturate32_exact ulp32_le_m23 forWire_betaMin forWire_betaMaxBias
    forWire_betaMaxOf_bias forWire_etaOf_bias defaultBetaMin_val etaBias_ln_spec)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.CsluStream

abbrev rsW : WireInterface := binaryProbeWireInterface

def rsPercept (mask : ActionMask binaryProbeInterface.maxActions) (rew : Binary32) :
    PolyPercept rsW.iface :=
  csluRegimeShiftPercept mask rew

theorem rs_singleton_allowed (a x : Fin 2) :
    ((singletonMask2 a : ActionMask binaryProbeInterface.maxActions).allowed[x] = true) ↔
      x = a :=
  (congrArg (· = true) (singletonMask2_allowed a x)).to_iff.trans decide_eq_true_iff


theorem rs_bias_step_basic (wOld bOld hOld vOld rew qAct qPrev : Binary32)
    (hwF : wOld.Finite) (hwB : |numerical32 wOld| ≤ 10)
    (hRew : rew = .zero ∨ rew = Binary32.one ∨ rew = Binary32.one.negate)
    (hqF : qAct.Finite) (hqB : |numerical32 qAct| ≤ 10)
    (hpF : qPrev.Finite) (hpB : |numerical32 qPrev| ≤ 10) :
    let upd := r2a2BiasScalarStep Binary32.one wOld bOld hOld vOld rew qAct qPrev
    let tdExact : ℚ := numerical32 rew + (15938355 / 16777216) * numerical32 qAct -
      numerical32 qPrev
    let tdRaw := admit32 (rew.add ((defaultGamma.mul qAct).sub qPrev))
    let td := tdRaw.project ⟨0x43800000⟩
    upd.1 = Binary32.one ∧
    td.Finite ∧ |numerical32 td - tdExact| ≤ 1 / 100000 ∧
    upd.2.1.Finite ∧ upd.2.2.1.Finite ∧
    -16 ≤ numerical32 upd.2.2.1 ∧
    numerical32 upd.2.2.1 ≤ numerical32 r2a2BetaBiasMaxConst ∧
    ∃ effA : ℚ, 0 ≤ effA ∧ effA ≤ 801 / 10000 ∧
      |numerical32 upd.2.1 - (numerical32 wOld + effA * numerical32 td)| ≤ 1 / 100000 := by
  have hTdRef := r2a2BiasScalarStep_from_one_bounds rsW wOld r2a2BetaBiasInitConst hOld vOld rew
    qAct qPrev hwF hwB (by decide) (by linarith [cslu_bBias_init_bounds.1]) cslu_bBias_max_bounds.1
    hRew hqF hqB hpF hpB (dLo := 0) (dHi := 0) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  dsimp only at hTdRef ⊢
  have hTdF :
      ((admit32 (rew.add ((defaultGamma.mul qAct).sub qPrev))).project ⟨0x43800000⟩).Finite :=
    hTdRef.2.1
  have hTdErr := hTdRef.2.2.1
  have hRewB : |numerical32 rew| ≤ 1 := by
    rcases hRew with rfl | rfl | rfl
    · rw [zero32_val, abs_zero]; norm_num
    · rw [one32_val]; norm_num
    · change |(-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int)| ≤ 1; norm_num
  have hTdB : |numerical32 ((admit32 (rew.add ((defaultGamma.mul qAct).sub qPrev))).project
      ⟨0x43800000⟩)| ≤ 25 := by
    have h1 := abs_le.mp hTdErr; have h2 := abs_le.mp hRewB
    have h3 := abs_le.mp hqB; have h4 := abs_le.mp hpB
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have hRn := r2a2BiasScalarStep_rewNorm_from_one rew hRew
  unfold r2a2BiasScalarStep; dsimp only; rw [hRn]; dsimp only
  set td := (admit32 (rew.add ((defaultGamma.mul qAct).sub qPrev))).project ⟨0x43800000⟩
  set g := admit32 ((td.mul Binary32.one).mul hOld)
  set vNew := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV vOld (abs32 g)
  set u := maxEmaNorm defaultR2A2CapOps defaultNormMin g vNew
  set lin := admit32 (defaultMetaStep.mul u)
  set dB := admit32 (lin.sub (admit32 (defaultItoKappa.mul (lin.mul lin))))
  set b0 := ((admit32 bOld).add (admit32 dB)).saturate defaultBetaMin r2a2BetaBiasMaxConst
  set a0 := stepSize32 b0
  have hB0Eq : b0 = updateBeta32 (Acorn.R2A2Cap.Config.forWire rsW) .bias bOld dB := by
    unfold updateBeta32
    rw [forWire_betaMin, Acorn.R2A2Cap.Config.betaMaxOf, forWire_betaMaxBias, r2a2_ln_biasMax]
  have hB0St := updateBeta32_and_stepSize32_bounds rsW .bias bOld dB
  dsimp only at hB0St; rw [← hB0Eq] at hB0St
  have hB0F : b0.Finite := hB0St.1
  have hB0LoMin : -16 ≤ numerical32 b0 := by
    have := hB0St.2.1; rwa [forWire_betaMin, defaultBetaMin_val] at this
  have hB0HiMax : numerical32 b0 ≤ numerical32 r2a2BetaBiasMaxConst := by
    have := hB0St.2.2.1; rwa [forWire_betaMaxOf_bias, r2a2_ln_biasMax] at this
  have hA0F : a0.Finite := hB0St.2.2.2.1
  have hA0Pos : 0 < numerical32 a0 := hB0St.2.2.2.2.1
  have hA0Le : numerical32 a0 ≤ numerical32 defaultEtaBias + 1 / 1000000 := by
    have := hB0St.2.2.2.2.2; rwa [forWire_etaOf_bias] at this
  have hEBV : numerical32 defaultEtaBias = 5368709 / 67108864 := by
    change (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-27 : Int) = 5368709 / 67108864; norm_num
  set pair :=
    if defaultEtaBias.less a0 then
      let sc := admit32 (defaultEtaBias.div a0)
      (((admit32 b0).add (admit32 (admit32 (Portable.ln sc)))).saturate
        defaultBetaMin r2a2BetaBiasMaxConst,
       admit32 (a0.mul sc))
    else (b0, a0)
  have hPair : pair.1.Finite ∧ -16 ≤ numerical32 pair.1 ∧
      numerical32 pair.1 ≤ numerical32 r2a2BetaBiasMaxConst ∧
      pair.2.Finite ∧ 0 ≤ numerical32 pair.2 ∧ numerical32 pair.2 ≤ 801 / 10000 := by
    dsimp only [pair]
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
        norm_num at hU; rw [hR]; exact hErr.trans (by linarith only [hU])
      have hA0LeV : numerical32 a0 ≤ 5368709 / 67108864 + 1 / 1000000 := by rwa [hEBV] at hA0Le
      have hScB : 999 / 1000 ≤ numerical32 (defaultEtaBias.div a0) ∧
          numerical32 (defaultEtaBias.div a0) ≤ 1001 / 1000 := by
        have hE := abs_le.mp hScR
        have hQ1 : 9999 / 10000 ≤ numerical32 defaultEtaBias / numerical32 a0 := by
          rw [div_le_div_iff₀ (by norm_num) hA0Pos, hEBV]; linarith only [hA0LeV]
        have hQ2 : numerical32 defaultEtaBias / numerical32 a0 ≤ 1 := by
          rw [div_le_one hA0Pos, hEBV]; linarith only [hGt]
        constructor <;> linarith only [hE.1, hE.2, hQ1, hQ2]
      set sc := admit32 (defaultEtaBias.div a0)
      have hScEq : sc = defaultEtaBias.div a0 := admit32_of_finite _ hScF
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
        have hP' := abs_le.mp hP; rw [hEBV] at hP'
        have hB : |numerical32 a0 * numerical32 (defaultEtaBias.div a0)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith only [hP'.1, hP'.2]
        have hC : (1 : ℚ) / 2 ^ 24 * 1 + 1 / 2 ^ 150 ≤ 1 / 100000 := by norm_num
        constructor <;> linarith only [hE.1, hE.2, hP'.1, hP'.2, hB, hC]
      have hSatBNew := saturate32_exact defaultBetaMin r2a2BetaBiasMaxConst
        ((admit32 b0).add (admit32 (admit32 (Portable.ln sc)))) (by decide) (by decide) (by
          rw [defaultBetaMin_val, ← r2a2_ln_biasMax]
          linarith only [etaBias_ln_spec.2.2.1])
      exact ⟨hSatBNew.1, by rw [← defaultBetaMin_val]; exact hSatBNew.2.1, hSatBNew.2.2.1,
        admit32_finite _, by linarith only [hEffClose.1], hEffClose.2⟩
    · rw [ite_eq_right hGt]
      have hA0LeEB : numerical32 a0 ≤ numerical32 defaultEtaBias := by
        have hF := Bool.eq_false_iff.mpr hGt
        rw [numerical32_less _ _ (by decide) hA0F, decide_eq_false_iff_not] at hF
        linarith only [hF]
      exact ⟨hB0F, hB0LoMin, hB0HiMax, hA0F, hA0Pos.le,
        by rw [hEBV] at hA0LeEB; linarith only [hA0LeEB]⟩
  set effA := pair.2
  have hEffAB : 0 ≤ numerical32 effA ∧ numerical32 effA ≤ 801 / 10000 :=
    ⟨hPair.2.2.2.2.1, hPair.2.2.2.2.2⟩
  have hStepM := binary32_rounded_mul effA td hPair.2.2.2.1 hTdF (by
    rw [abs_mul, abs_of_nonneg hEffAB.1]
    nlinarith only [hTdB, abs_nonneg (numerical32 td), hEffAB.1, hEffAB.2])
  have hStepR := binary32_mul_relative effA td hPair.2.2.2.1 hTdF hStepM.1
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
    rw [min_eq_right (by linarith only [hB.2]), max_eq_right (by linarith only [hB.1])]
  refine ⟨rfl, hTdF, hTdErr, hSatW.1, hPair.1, hPair.2.1, hPair.2.2.1,
    numerical32 effA, hEffAB.1, hEffAB.2, by rw [hWSatEq]; exact hWAddErr⟩

end AcornVerif.V2.CsluStreamRegimeShift
