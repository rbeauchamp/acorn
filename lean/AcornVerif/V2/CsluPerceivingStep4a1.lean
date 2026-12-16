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

theorem slotStepUpdate_perc_small_td (td ji eVal vOld : Binary32)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 1 / 100)
    (hJF : ji.Finite) (hJB : |numerical32 ji| ≤ 1 / 10)
    (hEF : eVal.Finite) (hEB : |numerical32 eVal| ≤ 1)
    (hVF : vOld.Finite) (hV0 : 0 ≤ numerical32 vOld) (hVHi : numerical32 vOld ≤ 1024) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td ji eVal vOld
    |numerical32 r.2.1 - (1 / 20) * (numerical32 td * numerical32 ji * numerical32 eVal) /
      (numerical32 r.1 + 1 / 10000)| ≤ 2 / 100000 := by
  dsimp only
  generalize hCfgDef : Acorn.Cslu.Config.forWire perceivingProbeWireInterface = cfg
  have hWJ := Conversion.widen_finite ji hJF
  have hWE := Conversion.widen_finite eVal hEF
  have hWT := Conversion.widen_finite td hTdF
  have hWJV := numerical_widen_exact ji hJF
  have hWEV := numerical_widen_exact eVal hEF
  have hWTV := numerical_widen_exact td hTdF
  have hPhMul := binary64_mul_finite_error _ _ hWJ hWE (by
    rw [hWJV, hWEV, abs_mul]
    nlinarith [abs_nonneg (numerical32 ji), abs_nonneg (numerical32 eVal)])
  have hPhB64 : |numerical64 ((Conversion.widen ji).mul (Conversion.widen eVal))| ≤ 1 / 8 := by
    have h1 := abs_le.mp hPhMul.2; rw [hWJV, hWEV] at h1
    have hP : |numerical32 ji * numerical32 eVal| ≤ 1 / 10 := by
      rw [abs_mul]; nlinarith [abs_nonneg (numerical32 ji), abs_nonneg (numerical32 eVal)]
    have hP' := abs_le.mp hP; rw [abs_le]; constructor <;> linarith
  have hPhB64R :
      |(numerical64 ((Conversion.widen ji).mul (Conversion.widen eVal)) : ℝ)| ≤ 1 / 8 := by
    simpa using cast_abs_le_real hPhB64
  have hPhNar := narrow_finite_and_error _ hPhMul.1 (B := 1 / 8) (by norm_num) hPhB64R
  have hPhNarE :
      |numerical32 (Conversion.narrow ((Conversion.widen ji).mul (Conversion.widen eVal))) -
      numerical64 ((Conversion.widen ji).mul (Conversion.widen eVal))| ≤ 1 / 100000000 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have hU := ulp_mono Float.Model.Format.binary32 (abs_nonneg _)
      (show |(numerical64 ((Conversion.widen ji).mul (Conversion.widen eVal)) : ℝ)| ≤
        (2 : ℝ) ^ (-3 : Int) by
        exact hPhB64R.trans (by norm_num))
    rw [ulp_zpow, show Float.Model.Format.binary32.targetExponent (-3 + 1) = -26 by decide,
      ulp_abs] at hU
    exact hPhNar.2.trans (by norm_num at hU; linarith)
  set ph := Conversion.narrow ((Conversion.widen ji).mul (Conversion.widen eVal))
  have hPhErr : |numerical32 ph - numerical32 ji * numerical32 eVal| ≤ 2 / 100000000 := by
    have h1 := abs_le.mp hPhNarE; have h2 := abs_le.mp hPhMul.2; rw [hWJV, hWEV] at h2
    rw [abs_le]; constructor <;> linarith
  have hPhB : |numerical32 ph| ≤ 11 / 100 := by
    have h1 := abs_le.mp hPhErr
    have hP : |numerical32 ji * numerical32 eVal| ≤ 1 / 10 := by
      rw [abs_mul]; nlinarith [abs_nonneg (numerical32 ji), abs_nonneg (numerical32 eVal)]
    have hP' := abs_le.mp hP; rw [abs_le]; constructor <;> linarith
  have hWPh := Conversion.widen_finite ph hPhNar.1
  have hWPhV := numerical_widen_exact ph hPhNar.1
  have hGpMul := binary64_mul_finite_error _ _ hWT hWPh (by
    rw [hWTV, hWPhV, abs_mul]; nlinarith [abs_nonneg (numerical32 td), abs_nonneg (numerical32 ph)])
  have hGpB64 : |numerical64 ((Conversion.widen td).mul (Conversion.widen ph))| ≤ 1 / 512 := by
    have h1 := abs_le.mp hGpMul.2; rw [hWTV, hWPhV] at h1
    have hP : |numerical32 td * numerical32 ph| ≤ 11 / 10000 := by
      rw [abs_mul]; nlinarith [abs_nonneg (numerical32 td), abs_nonneg (numerical32 ph)]
    have hP' := abs_le.mp hP; rw [abs_le]; constructor <;> linarith
  have hGpB64R :
      |(numerical64 ((Conversion.widen td).mul (Conversion.widen ph)) : ℝ)| ≤ 1 / 512 := by
    simpa using cast_abs_le_real hGpB64
  have hGpNar := narrow_finite_and_error _ hGpMul.1 (B := 1 / 512) (by norm_num) hGpB64R
  have hGpNarE :
      |numerical32 (Conversion.narrow ((Conversion.widen td).mul (Conversion.widen ph))) -
      numerical64 ((Conversion.widen td).mul (Conversion.widen ph))| ≤ 1 / 1000000000 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have hU := ulp_mono Float.Model.Format.binary32 (abs_nonneg _)
      (show |(numerical64 ((Conversion.widen td).mul (Conversion.widen ph)) : ℝ)| ≤
        (2 : ℝ) ^ (-9 : Int) by
        exact hGpB64R.trans (by norm_num))
    rw [ulp_zpow, show Float.Model.Format.binary32.targetExponent (-9 + 1) = -32 by decide,
      ulp_abs] at hU
    exact hGpNar.2.trans (by norm_num at hU; linarith)
  set gp := Conversion.narrow ((Conversion.widen td).mul (Conversion.widen ph))
  have hGpErr : |numerical32 gp - numerical32 td * numerical32 ji * numerical32 eVal| ≤
      3 / 1000000000 := by
    have h1 := abs_le.mp hGpNarE; have h2 := abs_le.mp hGpMul.2; rw [hWTV, hWPhV] at h2
    have h3 : |numerical32 td * numerical32 ph -
        numerical32 td * numerical32 ji * numerical32 eVal| ≤ 2 / 10000000000 := by
      rw [show numerical32 td * numerical32 ph -
          numerical32 td * numerical32 ji * numerical32 eVal =
          numerical32 td * (numerical32 ph - numerical32 ji * numerical32 eVal) by ring, abs_mul]
      exact (mul_le_mul hTdB hPhErr (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h3' := abs_le.mp h3; rw [abs_le]; constructor <;> linarith
  have hGpB : |numerical32 gp| ≤ 1 := by
    have h1 := abs_le.mp hGpErr
    have hJE : |numerical32 ji| * |numerical32 eVal| ≤ 1 / 10 := by
      nlinarith [abs_nonneg (numerical32 ji), abs_nonneg (numerical32 eVal)]
    have hP : |numerical32 td * numerical32 ji * numerical32 eVal| ≤ 1 / 1000 := by
      rw [abs_mul, abs_mul, mul_assoc]
      nlinarith [hJE, abs_nonneg (numerical32 td), abs_nonneg (numerical32 ji),
        abs_nonneg (numerical32 eVal)]
    have hP' := abs_le.mp hP; rw [abs_le]; constructor <;> linarith
  have hAdJ : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps ji = ji := admit32_of_finite _ hJF
  have hAdE : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps eVal = eVal :=
    admit32_of_finite _ hEF
  have hAdT : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td = td := admit32_of_finite _ hTdF
  have hAdPh : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps ph = ph :=
    admit32_of_finite _ hPhNar.1
  have hAdGp : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps gp = gp :=
    admit32_of_finite _ hGpNar.1
  unfold Acorn.Cslu.slotStepUpdate; dsimp only
  rw [hAdJ, hAdE, hAdPh]
  by_cases hPh0 : (ph == .zero) = true
  · rw [ite_eq_left hPh0]; dsimp only
    have hPhZ : ph = .zero := beq_iff_eq.mp hPh0
    have hJE0 : |numerical32 ji * numerical32 eVal| ≤ 2 / 100000000 := by
      rw [hPhZ, b32_zero_num, zero_sub, abs_neg] at hPhErr; exact hPhErr
    have hGpZ : |numerical32 td * numerical32 ji * numerical32 eVal| ≤ 2 / 10000000000 := by
      rw [mul_assoc, abs_mul]
      exact (mul_le_mul hTdB hJE0 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    rw [b32_zero_num, zero_sub, abs_neg, abs_div, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20),
      abs_of_pos (by linarith : (0 : ℚ) < numerical32 vOld + 1 / 10000),
      div_le_iff₀ (by linarith)]
    linarith
  · rw [ite_eq_right hPh0, hAdT, hAdGp]; dsimp only
    have hAg := abs32_finite_and_val gp hGpNar.1
    set ag := abs32 gp
    have hAg0 : 0 ≤ numerical32 ag := by rw [hAg.2]; exact abs_nonneg _
    have hAgHi : numerical32 ag ≤ 1024 := by rw [hAg.2]; linarith
    have hScP := slotScaleUpdate32_props cfg vOld ag
    have hScU := slotScaleUpdate32_universal cfg vOld ag
      (by rw [← hCfgDef]; change defaultLambdaV.Finite; decide)
      (by rw [← hCfgDef]; change 0 ≤ numerical32 defaultLambdaV
          rw [defaultLambdaV_val]; norm_num)
      (by rw [← hCfgDef]; change numerical32 defaultLambdaV ≤ 1 / 4
          rw [defaultLambdaV_val]; norm_num)
      (by rw [← hCfgDef]; change Acorn.Cslu.defaultEpsSlot.Finite; decide)
      (by rw [← hCfgDef]; change 1 / 100000 ≤ numerical32 Acorn.Cslu.defaultEpsSlot
          rw [defaultEpsSlot_val]; norm_num)
      (by rw [← hCfgDef]; change numerical32 Acorn.Cslu.defaultEpsSlot ≤ 1
          rw [defaultEpsSlot_val]; norm_num)
      hVF hV0 hVHi hAg.1 hAg0 hAgHi
    have hVNewAd := (admitNonneg32_props (Acorn.Cslu.slotScaleUpdate32 cfg vOld ag)).2.2.2
      hScP.1 hScP.2.1
    set vNew := Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32 cfg vOld ag)
    have hVNewF : vNew.Finite :=
      (admitNonneg32_props (Acorn.Cslu.slotScaleUpdate32 cfg vOld ag)).1
    have hVNew0 : 0 ≤ numerical32 vNew :=
      (admitNonneg32_props (Acorn.Cslu.slotScaleUpdate32 cfg vOld ag)).2.1
    have hVNewLo : |numerical32 gp| ≤ numerical32 vNew := by
      rw [hVNewAd, ← hAg.2]; exact hScU.1
    have hVNewHi : numerical32 vNew ≤ max (numerical32 vOld) |numerical32 gp| := by
      rw [hVNewAd, ← hAg.2]; exact hScU.2.1
    have hVNew1024 : numerical32 vNew ≤ 1024 :=
      hVNewHi.trans (max_le hVHi (by linarith))
    have hStU := slotNormStep32_universal perceivingProbeWireInterface gp vNew
      hGpNar.1 (hGpB.trans (by norm_num)) hVNewF hVNew0 hVNew1024
    rw [hCfgDef] at hStU
    set stp := Acorn.Cslu.slotNormStep32 cfg gp vNew
    have hDenP : (0 : ℝ) < (numerical32 vNew : ℝ) +
        (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ) := by
      have hVR : (0 : ℝ) ≤ (numerical32 vNew : ℝ) := by exact_mod_cast hVNew0
      have hER : (9 / 100000 : ℝ) ≤ (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ) := by
        rw [defaultEpsSlot_val]; norm_num
      linarith
    have hFracLe1 : |(numerical32 gp : ℝ) /
        ((numerical32 vNew : ℝ) + (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ))| ≤ 1 := by
      rw [abs_div, abs_of_pos hDenP, div_le_one hDenP]
      have hGR : |(numerical32 gp : ℝ)| ≤ (numerical32 vNew : ℝ) := by
        simpa using cast_abs_le_real hVNewLo
      have hER : (0 : ℝ) ≤ (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ) := by
        rw [defaultEpsSlot_val]; norm_num
      linarith
    have hClampEq : max (-1 : ℝ) (min 1 ((numerical32 gp : ℝ) /
        ((numerical32 vNew : ℝ) + (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ)))) =
        (numerical32 gp : ℝ) /
          ((numerical32 vNew : ℝ) + (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ)) := by
      have h1 := abs_le.mp hFracLe1; rw [min_eq_right h1.2, max_eq_right h1.1]
    have hU3 := hStU.2.2; rw [hClampEq] at hU3
    have hArDiff : |(numerical32 Acorn.Cslu.defaultAlphaRec : ℝ) - 1 / 20| ≤ 1 / 10000000 := by
      rw [defaultAlphaRec_val]; norm_num
    have hEpsDiff : |(numerical32 Acorn.Cslu.defaultEpsSlot : ℝ) - 1 / 10000| ≤ 1 / 100000000 := by
      rw [defaultEpsSlot_val]; norm_num
    have hDen2P : (0 : ℝ) < (numerical32 vNew : ℝ) + 1 / 10000 := by
      have hVR : (0 : ℝ) ≤ (numerical32 vNew : ℝ) := by exact_mod_cast hVNew0
      linarith
    set gx : ℚ := numerical32 td * numerical32 ji * numerical32 eVal
    set q1 : ℝ := (numerical32 gp : ℝ) /
      ((numerical32 vNew : ℝ) + (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ))
    set q2 : ℝ := (gx : ℝ) / ((numerical32 vNew : ℝ) + 1 / 10000)
    have hQDiff : |q1 - q2| ≤ 15 / 100000 := by
      have hSplit : q1 - q2 =
          ((numerical32 gp : ℝ) - (gx : ℝ)) / ((numerical32 vNew : ℝ) + 1 / 10000) +
          q1 * ((1 / 10000 : ℝ) - (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ)) /
            ((numerical32 vNew : ℝ) + 1 / 10000) := by
        dsimp only [q1, q2]; field_simp [hDenP.ne', hDen2P.ne']; ring
      rw [hSplit]
      have hTri := abs_add_le
        (((numerical32 gp : ℝ) - (gx : ℝ)) / ((numerical32 vNew : ℝ) + 1 / 10000))
        (q1 * ((1 / 10000 : ℝ) - (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ)) /
          ((numerical32 vNew : ℝ) + 1 / 10000))
      have hVR : (0 : ℝ) ≤ (numerical32 vNew : ℝ) := by exact_mod_cast hVNew0
      have hP1 : |((numerical32 gp : ℝ) - (gx : ℝ)) / ((numerical32 vNew : ℝ) + 1 / 10000)| ≤
          4 / 100000 := by
        rw [abs_div, abs_of_pos hDen2P, div_le_iff₀ hDen2P]
        have hGE : |(numerical32 gp : ℝ) - (gx : ℝ)| ≤ 3 / 1000000000 := by
          simpa using cast_abs_le_real hGpErr
        linarith
      have hP2 : |q1 * ((1 / 10000 : ℝ) - (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ)) /
          ((numerical32 vNew : ℝ) + 1 / 10000)| ≤ 11 / 100000 := by
        rw [abs_div, abs_mul, abs_of_pos hDen2P, div_le_iff₀ hDen2P]
        have hE' : |(1 / 10000 : ℝ) - (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ)| ≤
            1 / 100000000 := by rw [abs_sub_comm]; exact hEpsDiff
        nlinarith only [hFracLe1, hE', hVR, abs_nonneg q1,
          abs_nonneg ((1 / 10000 : ℝ) - (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ))]
      linarith
    have hTot : |(numerical32 stp : ℝ) - (1 / 20 : ℝ) * q2| ≤ 2 / 100000 := by
      have hSplit : (numerical32 stp : ℝ) - (1 / 20 : ℝ) * q2 =
          ((numerical32 stp : ℝ) - (numerical32 Acorn.Cslu.defaultAlphaRec : ℝ) * q1) +
          ((numerical32 Acorn.Cslu.defaultAlphaRec : ℝ) - 1 / 20) * q1 +
          (1 / 20 : ℝ) * (q1 - q2) := by ring
      rw [hSplit]
      have hT1 := abs_add_le
        (((numerical32 stp : ℝ) - (numerical32 Acorn.Cslu.defaultAlphaRec : ℝ) * q1) +
          ((numerical32 Acorn.Cslu.defaultAlphaRec : ℝ) - 1 / 20) * q1)
        ((1 / 20 : ℝ) * (q1 - q2))
      have hT2 := abs_add_le
        ((numerical32 stp : ℝ) - (numerical32 Acorn.Cslu.defaultAlphaRec : ℝ) * q1)
        (((numerical32 Acorn.Cslu.defaultAlphaRec : ℝ) - 1 / 20) * q1)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)] at hT1
      rw [abs_mul] at hT2
      nlinarith only [hU3, hArDiff, hFracLe1, hQDiff, hT1, hT2, abs_nonneg q1,
        abs_nonneg ((numerical32 Acorn.Cslu.defaultAlphaRec : ℝ) - 1 / 20)]
    have hCast : ((1 / 20 * gx / (numerical32 vNew + 1 / 10000) : ℚ) : ℝ) = (1 / 20 : ℝ) * q2 := by
      dsimp only [q2]; push_cast; ring
    have hR : ((2 / 100000 : ℚ) : ℝ) = (2 / 100000 : ℝ) := by norm_num
    rw [← hCast, ← hR] at hTot
    exact (Rat.cast_le (K := ℝ)).mp (by rw [Rat.cast_abs, Rat.cast_sub]; exact hTot)


end AcornVerif.V2.CsluPerceivingStep4
