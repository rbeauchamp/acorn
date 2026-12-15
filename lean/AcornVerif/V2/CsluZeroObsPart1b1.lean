module

public import AcornVerif.V2.CsluBridgePart1a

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

private theorem ulp32_le_of_ge_sub_local {x : ℝ} (hsub : (2 : ℝ) ^ (-126 : Int) ≤ x) :
    ulp Format.binary32 x ≤ x * (2 : ℝ) ^ (-23 : Int) := by
  have hxpos : 0 < x := lt_of_lt_of_le (zpow_pos zero_lt_two (-126)) hsub
  have hxne : x ≠ 0 := ne_of_gt hxpos
  have hbm : (-126 : Int) ≤ binade x := by
    have h1 := binade_mono (zpow_pos zero_lt_two (-126)) hsub
    rwa [binade_zpow] at h1
  have hcexp : cexp Format.binary32 x = binade x - 23 := by
    unfold cexp Format.targetExponent Format.binary32
    rw [ite_eq_right hxne]
    change max (binade x + 1 - 24) (-149) = binade x - 23
    omega
  have hbs := (binade_spec x hxne).1
  rw [abs_of_pos hxpos] at hbs
  unfold ulp
  rw [hcexp, sub_eq_add_neg, zpow_add₀ two_ne_zero]
  exact mul_le_mul_of_nonneg_right hbs (zpow_pos zero_lt_two (-23)).le

private theorem slotScaleUpdate32_ge_decay_narrow (vOld : Binary32) (vNew : Binary64)
    (hvLo : 1 / 1000000 ≤ numerical32 vOld)
    (hF : vNew.Finite) (hGe : 976 / 1000 * numerical32 vOld ≤ numerical64 vNew)
    (hLe : numerical64 vNew ≤ 1060) :
    (97 : ℚ) / 100 * numerical32 vOld ≤
      numerical32 (admitNonneg32 (Conversion.narrow vNew)) := by
  have hVNew0 : (0 : ℚ) ≤ numerical64 vNew := by linarith only [hGe, hvLo]
  have hVNew0R : (0 : ℝ) ≤ (numerical64 vNew : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hVNew0
  have hNar := narrow_finite_and_error vNew hF (B := 1060) (by norm_num) (by
    have hA : |numerical64 vNew| ≤ 1060 := by
      rw [abs_of_nonneg hVNew0]; exact hLe
    simpa using cast_abs_le_real hA)
  have hAdEq := (admitNonneg32_props (Conversion.narrow vNew)).2.2.2 hNar.1 (by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero, narrow_roundNearestEven vNew hF hNar.1]
    exact roundNearestEven_nonneg Format.binary32 hVNew0R)
  rw [hAdEq]
  apply (Rat.cast_le (K := ℝ)).mp; push_cast
  have hRel := abs_le.mp hNar.2
  have hUlp : ulp Format.binary32 (numerical64 vNew : ℝ) ≤
      (numerical64 vNew : ℝ) * (2 : ℝ) ^ (-23 : Int) := by
    have hSub : (2 : ℝ) ^ (-126 : Int) ≤ (numerical64 vNew : ℝ) := by
      have h1 : (976 : ℝ) / 1000 * (1 / 1000000) ≤ (numerical64 vNew : ℝ) := by
        have h2 : (976 : ℚ) / 1000 * (1 / 1000000) ≤ numerical64 vNew := by
          linarith only [hGe, hvLo]
        have h2R := (Rat.cast_le (K := ℝ)).mpr h2; push_cast at h2R; exact h2R
      have hC : (2 : ℝ) ^ (-126 : Int) ≤ (976 : ℝ) / 1000 * (1 / 1000000) := by norm_num
      exact hC.trans h1
    exact ulp32_le_of_ge_sub_local hSub
  have hGeR : (976 : ℝ) / 1000 * (numerical32 vOld : ℝ) ≤ (numerical64 vNew : ℝ) := by
    have hR := (Rat.cast_le (K := ℝ)).mpr hGe; push_cast at hR; exact hR
  have hPow23' : (2 : ℝ) ^ (-23 : Int) ≤ 2 / 1000 := by norm_num
  have hVOld0R : (0 : ℝ) ≤ (numerical32 vOld : ℝ) := by
    have h0 : (0 : ℚ) ≤ numerical32 vOld := by linarith only [hvLo]
    simpa using (Rat.cast_le (K := ℝ)).mpr h0
  have hUlp2 : ulp Format.binary32 (numerical64 vNew : ℝ) ≤
      (numerical64 vNew : ℝ) * (2 / 1000) :=
    hUlp.trans (mul_le_mul_of_nonneg_left hPow23' hVNew0R)
  linarith only [hRel.1, hUlp2, hGeR, hVOld0R]

theorem slotScaleUpdate32_ge_decay (w : WireInterface) (vOld ag : Binary32)
    (hv : vOld.Finite) (hvLo : 1 / 1000000 ≤ numerical32 vOld) (hvHi : numerical32 vOld ≤ 1024)
    (ha : ag.Finite) (ha0 : 0 ≤ numerical32 ag) (haHi : numerical32 ag ≤ 1024) :
    (97 : ℚ) / 100 * numerical32 vOld ≤
      numerical32 (Acorn.Cslu.slotScaleUpdate32 (Acorn.Cslu.Config.forWire w) vOld ag) := by
  unfold Acorn.Cslu.slotScaleUpdate32; dsimp only
  have hvAd := admitNonneg32_props vOld
  have haAd := admitNonneg32_props ag
  have hvEq := hvAd.2.2.2 hv (le_trans (by norm_num) hvLo)
  have haEq := haAd.2.2.2 ha ha0
  have hLvCfg : (Acorn.Cslu.Config.forWire w).lv = defaultLambdaV := rfl
  have hEpsCfg : (Acorn.Cslu.Config.forWire w).epsSlot = defaultEpsSlot := rfl
  rw [hLvCfg, hEpsCfg]
  have hLvAd : Acorn.Cslu.admitNonneg32 defaultLambdaV = defaultLambdaV := by decide
  have hEpsAd : Acorn.Cslu.admitNonneg32 defaultEpsSlot = defaultEpsSlot := by decide
  rw [hLvAd, hEpsAd]
  split
  · rw [hvEq]; linarith only [hvLo]
  · set v := Acorn.Cslu.admitNonneg32 vOld
    set a := Acorn.Cslu.admitNonneg32 ag
    set v64 := Conversion.widen v
    set a64 := Conversion.widen a
    set lv64 := Conversion.widen defaultLambdaV
    set eps64 := Conversion.widen defaultEpsSlot
    have hv64F := Conversion.widen_finite v hvAd.1
    have ha64F := Conversion.widen_finite a haAd.1
    have hlv64F := Conversion.widen_finite defaultLambdaV (by decide)
    have heps64F := Conversion.widen_finite defaultEpsSlot (by decide)
    have hv64V : numerical64 v64 = numerical32 vOld := (numerical_widen_exact v hvAd.1).trans hvEq
    have ha64V : numerical64 a64 = numerical32 ag := (numerical_widen_exact a haAd.1).trans haEq
    have hlv64V : numerical64 lv64 = 5368709 / 536870912 :=
      (numerical_widen_exact defaultLambdaV (by decide)).trans defaultLambdaV_val
    have heps64V : numerical64 eps64 = 13743895 / 137438953472 :=
      (numerical_widen_exact defaultEpsSlot (by decide)).trans defaultEpsSlot_val
    have hAV := binary64_add_finite_error a64 v64 ha64F hv64F (by
      rw [ha64V, hv64V, abs_le]; constructor <;> linarith only [ha0, haHi, hvLo, hvHi])
    set av := a64.add v64
    have hAVGe : numerical32 ag + numerical32 vOld - 1 / 2 ^ 35 ≤ numerical64 av := by
      have hE := (abs_le.mp hAV.2).1; rw [ha64V, hv64V] at hE; linarith only [hE]
    have hAVLe : numerical64 av ≤ 2049 := by
      have hE := (abs_le.mp hAV.2).2; rw [ha64V, hv64V] at hE; linarith only [hE, haHi, hvHi]
    have hDen := binary64_add_finite_error av eps64 hAV.1 heps64F (by
      rw [heps64V, abs_le]; constructor <;> linarith only [hAVGe, hAVLe, ha0, hvLo])
    set denom := av.add eps64
    have hDenGe : numerical32 ag + 1 / 100000 ≤ numerical64 denom := by
      have hE := (abs_le.mp hDen.2).1; rw [heps64V] at hE; linarith only [hE, hAVGe, hvLo]
    have hTwoLv := binary64_mul_finite_error PortableTrig.two64 lv64 two64_finite hlv64F (by
      rw [two64_val, hlv64V]; norm_num)
    set twoLv := PortableTrig.two64.mul lv64
    have hTwoLvB : 0 ≤ numerical64 twoLv ∧ numerical64 twoLv ≤ 201 / 10000 := by
      have hE := abs_le.mp hTwoLv.2; rw [two64_val, hlv64V] at hE
      constructor <;> linarith only [hE.1, hE.2]
    have hNum := binary64_mul_finite_error twoLv a64 hTwoLv.1 ha64F (by
      rw [ha64V, abs_mul, abs_of_nonneg hTwoLvB.1, abs_of_nonneg ha0]
      nlinarith only [hTwoLvB.1, hTwoLvB.2, ha0, haHi])
    set num := twoLv.mul a64
    have hNumGe0 : 0 ≤ numerical64 num := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, binary64_mul_roundNearestEven twoLv a64 hTwoLv.1 ha64F hNum.1]
      exact roundNearestEven_nonneg Format.binary64 (mul_nonneg (by exact_mod_cast hTwoLvB.1)
        (by rw [ha64V]; exact_mod_cast ha0))
    have hNumLe : numerical64 num ≤ 202 / 10000 * numerical64 denom := by
      have hE := (abs_le.mp hNum.2).2; rw [ha64V] at hE
      nlinarith only [hE, hTwoLvB.2, ha0, hDenGe]
    have hDenPos : 0 < numerical64 denom := by linarith only [hDenGe, ha0]
    have hDiv := binary64_div_finite_error num denom hNum.1 hDen.1 (ne_of_gt hDenPos) (by
      rw [abs_div, abs_of_nonneg hNumGe0, abs_of_pos hDenPos, div_le_iff₀ hDenPos]
      linarith only [hNumLe, hDenPos])
    set lvEff := num.div denom
    have hLvEffB : 0 ≤ numerical64 lvEff ∧ numerical64 lvEff ≤ 21 / 1000 := by
      have hQ : 0 ≤ numerical64 num / numerical64 denom ∧
          numerical64 num / numerical64 denom ≤ 202 / 10000 :=
        ⟨div_nonneg hNumGe0 hDenPos.le, (div_le_iff₀ hDenPos).mpr hNumLe⟩
      have hE := abs_le.mp hDiv.2
      constructor
      · apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_zero, binary64_div_roundNearestEven num denom hNum.1 hDen.1 (ne_of_gt hDenPos)
          hDiv.1]
        exact roundNearestEven_nonneg Format.binary64 (by exact_mod_cast hQ.1)
      · linarith only [hE.2, hQ.2]
    have hOm := binary64_sub_finite_error PortableTrig.one64 lvEff one64_finite hDiv.1 (by
      rw [one64_val, abs_le]; constructor <;> linarith only [hLvEffB.1, hLvEffB.2])
    set om := PortableTrig.one64.sub lvEff
    have hOmB : 978 / 1000 ≤ numerical64 om ∧ numerical64 om ≤ 1 := by
      have hE := abs_le.mp hOm.2; rw [one64_val] at hE
      constructor
      · linarith only [hE.1, hLvEffB.2]
      · apply (Rat.cast_le (K := ℝ)).mp
        rw [Rat.cast_one, binary64_sub_roundNearestEven PortableTrig.one64 lvEff one64_finite
          hDiv.1 hOm.1]
        have h1 : (numerical64 PortableTrig.one64 : ℝ) - (numerical64 lvEff : ℝ) ≤
            (numerical64 PortableTrig.one64 : ℝ) := by
          have h0 : (0 : ℝ) ≤ (numerical64 lvEff : ℝ) := by exact_mod_cast hLvEffB.1
          linarith only [h0]
        exact (roundNearestEven_mono Format.binary64 h1).trans_eq
          (by rw [roundNearestEven_exact64 PortableTrig.one64 one64_finite, one64_val]; norm_num)
    have hMV := binary64_mul_finite_error om v64 hOm.1 hv64F (by
      rw [hv64V, abs_mul, abs_of_nonneg (by linarith only [hOmB.1]),
        abs_of_nonneg (by linarith only [hvLo])]
      nlinarith only [hOmB.1, hOmB.2, hvLo, hvHi])
    set mv := om.mul v64
    have hMVGe : 977 / 1000 * numerical32 vOld ≤ numerical64 mv := by
      have hE := (abs_le.mp hMV.2).1; rw [hv64V] at hE
      nlinarith only [hE, hOmB.1, hvLo]
    have hMA := binary64_mul_finite_error lvEff a64 hDiv.1 ha64F (by
      rw [ha64V, abs_mul, abs_of_nonneg hLvEffB.1, abs_of_nonneg ha0]
      nlinarith only [hLvEffB.1, hLvEffB.2, ha0, haHi])
    set ma := lvEff.mul a64
    have hMAGe0 : 0 ≤ numerical64 ma := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, binary64_mul_roundNearestEven lvEff a64 hDiv.1 ha64F hMA.1]
      exact roundNearestEven_nonneg Format.binary64 (mul_nonneg (by exact_mod_cast hLvEffB.1)
        (by rw [ha64V]; exact_mod_cast ha0))
    have hMALe : numerical64 ma ≤ 30 := by
      have hE := (abs_le.mp hMA.2).2; rw [ha64V] at hE
      nlinarith only [hE, hLvEffB.2, ha0, haHi]
    have hMVLe : numerical64 mv ≤ 1025 := by
      have hE := (abs_le.mp hMV.2).2; rw [hv64V] at hE
      nlinarith only [hE, hOmB.2, hvLo, hvHi]
    have hDec := binary64_add_finite_error mv ma hMV.1 hMA.1 (by
      rw [abs_le]; constructor <;> linarith only [hMVGe, hMVLe, hMAGe0, hMALe, hvLo])
    set vDec := mv.add ma
    have hDecGe : 976 / 1000 * numerical32 vOld ≤ numerical64 vDec := by
      have hE := (abs_le.mp hDec.2).1
      linarith only [hE, hMVGe, hMAGe0, hvLo]
    have hDecLe : numerical64 vDec ≤ 1060 := by
      have hE := (abs_le.mp hDec.2).2
      linarith only [hE, hMVLe, hMALe]
    have hMax64 : ∀ (x y : Binary64), x.Finite → y.Finite →
        (if x.less y then y else x).Finite ∧
        numerical64 x ≤ numerical64 (if x.less y then y else x) ∧
        numerical64 (if x.less y then y else x) ≤ max (numerical64 x) (numerical64 y) := by
      intro x y hx hy
      by_cases hLt : x.less y = true
      · rw [ite_eq_left hLt]
        rw [numerical64_less x y hx hy, decide_eq_true_eq] at hLt
        exact ⟨hy, le_of_lt hLt, le_max_right _ _⟩
      · rw [ite_eq_right hLt]
        exact ⟨hx, le_rfl, le_max_left _ _⟩
    have hM := hMax64 vDec a64 hDec.1 ha64F
    exact slotScaleUpdate32_ge_decay_narrow vOld (if vDec.less a64 then a64 else vDec) hvLo
      hM.1 (le_trans hDecGe hM.2.1)
      (hM.2.2.trans (max_le hDecLe (by rw [ha64V]; linarith only [haHi])))

end AcornVerif.V2.CsluZeroObs
