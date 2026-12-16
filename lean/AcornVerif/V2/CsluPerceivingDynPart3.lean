module

public import AcornVerif.V2.CsluZeroObsPart1b
public import AcornVerif.V2.CsluZeroObsPart1b1
public import AcornVerif.Intent.CsluImplScale
public import AcornVerif.V2.CsluPerceivingDynPart1

@[expose] public section

namespace AcornVerif.V2.CsluPerceiving

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite stepSize32_exp_error
  updateBeta32_and_stepSize32_bounds computeDb_default_ito_bounded abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds

private theorem slotStepUpdate_perc_ratio_aux (gp vNew : Binary32) (gx : ℚ)
    (hGpF : gp.Finite) (hGpB : |numerical32 gp| ≤ 2)
    (hGpErr : |numerical32 gp - gx| ≤ 7 / 10000000)
    (hVNewF : vNew.Finite) (hVNew0 : 0 ≤ numerical32 vNew)
    (hVNew1024 : numerical32 vNew ≤ 1024) (hVNewLo : |numerical32 gp| ≤ numerical32 vNew) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let stp := Acorn.Cslu.slotNormStep32 cfg gp vNew
    |numerical32 stp - (1 / 20) * gx / (numerical32 vNew + 1 / 10000)| ≤ 39 / 100000 := by
  dsimp only
  have hStU := slotNormStep32_universal perceivingProbeWireInterface gp vNew
    hGpF (hGpB.trans (by norm_num)) hVNewF hVNew0 hVNew1024
  set stp := Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
    gp vNew
  have hDenP : (0 : ℝ) < (numerical32 vNew : ℝ) +
      (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ) := by
    have hE := defaultEpsSlot_val
    have hVR : (0 : ℝ) ≤ (numerical32 vNew : ℝ) := by exact_mod_cast hVNew0
    have hER : (9 / 100000 : ℝ) ≤ (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ) := by
      rw [hE]; norm_num
    linarith only [hVR, hER]
  have hFracLe1 : |(numerical32 gp : ℝ) /
      ((numerical32 vNew : ℝ) + (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ))| ≤ 1 := by
    rw [abs_div, abs_of_pos hDenP, div_le_one hDenP]
    have hGR : |(numerical32 gp : ℝ)| ≤ (numerical32 vNew : ℝ) := by
      simpa using cast_abs_le_real hVNewLo
    have hER : (0 : ℝ) ≤ (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ) := by
      rw [defaultEpsSlot_val]; norm_num
    linarith only [hGR, hER]
  have hClampEq : max (-1 : ℝ) (min 1 ((numerical32 gp : ℝ) /
      ((numerical32 vNew : ℝ) + (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ)))) =
      (numerical32 gp : ℝ) /
        ((numerical32 vNew : ℝ) + (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ)) := by
    have h1 := abs_le.mp hFracLe1
    rw [min_eq_right h1.2, max_eq_right h1.1]
  have hU3 := hStU.2.2
  rw [hClampEq] at hU3
  have hArDiff : |(numerical32 Acorn.Cslu.defaultAlphaRec : ℝ) - 1 / 20| ≤ 1 / 10000000 := by
    rw [defaultAlphaRec_val]; norm_num
  have hEpsDiff : |(numerical32 Acorn.Cslu.defaultEpsSlot : ℝ) - 1 / 10000| ≤ 1 / 100000000 := by
    rw [defaultEpsSlot_val]; norm_num
  have hDen2P : (0 : ℝ) < (numerical32 vNew : ℝ) + 1 / 10000 := by
    have hVR : (0 : ℝ) ≤ (numerical32 vNew : ℝ) := by exact_mod_cast hVNew0
    linarith only [hVR]
  set q1 : ℝ := (numerical32 gp : ℝ) /
    ((numerical32 vNew : ℝ) + (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ))
  set q2 : ℝ := (gx : ℝ) / ((numerical32 vNew : ℝ) + 1 / 10000)
  have hQDiff : |q1 - q2| ≤ 75 / 10000 := by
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
    have hP1 : |((numerical32 gp : ℝ) - (gx : ℝ)) / ((numerical32 vNew : ℝ) + 1 / 10000)| ≤
        71 / 10000 := by
      rw [abs_div, abs_of_pos hDen2P, div_le_iff₀ hDen2P]
      have hGE : |(numerical32 gp : ℝ) - (gx : ℝ)| ≤ 7 / 10000000 := by
        simpa using cast_abs_le_real hGpErr
      have hVR : (0 : ℝ) ≤ (numerical32 vNew : ℝ) := by exact_mod_cast hVNew0
      linarith only [hGE, hVR]
    have hP2 : |q1 * ((1 / 10000 : ℝ) - (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ)) /
        ((numerical32 vNew : ℝ) + 1 / 10000)| ≤ 1 / 10000 := by
      rw [abs_div, abs_mul, abs_of_pos hDen2P, div_le_iff₀ hDen2P]
      have hE' : |(1 / 10000 : ℝ) - (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ)| ≤
          1 / 100000000 := by
        rw [abs_sub_comm]; exact hEpsDiff
      have hVR : (0 : ℝ) ≤ (numerical32 vNew : ℝ) := by exact_mod_cast hVNew0
      nlinarith only [hFracLe1, hE', hVR, abs_nonneg q1,
        abs_nonneg ((1 / 10000 : ℝ) - (numerical32 Acorn.Cslu.defaultEpsSlot : ℝ))]
    linarith only [hTri, hP1, hP2]
  have hTot : |(numerical32 stp : ℝ) - (1 / 20 : ℝ) * q2| ≤ 39 / 100000 := by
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
  have hR : ((39 / 100000 : ℚ) : ℝ) = (39 / 100000 : ℝ) := by norm_num
  rw [← hCast, ← hR] at hTot
  exact (Rat.cast_le (K := ℝ)).mp (by rw [Rat.cast_abs, Rat.cast_sub]; exact hTot)

theorem slotStepUpdate_perc_props (td ji eVal vOld : Binary32)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 2)
    (hJF : ji.Finite) (hJB : |numerical32 ji| ≤ 1 / 5)
    (hEF : eVal.Finite) (hEB : |numerical32 eVal| ≤ 4)
    (hVF : vOld.Finite) (hV0 : 0 ≤ numerical32 vOld) (hVHi : numerical32 vOld ≤ 1024) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td ji eVal vOld
    let gpExact : ℚ := numerical32 td * numerical32 ji * numerical32 eVal
    r.1.Finite ∧ r.2.1.Finite ∧ r.2.2.Finite ∧
    0 ≤ numerical32 r.1 ∧ numerical32 r.1 ≤ 1024 ∧
    |numerical32 r.2.1| ≤ 501 / 10000 ∧
    |numerical64 r.2.2| ≤ |numerical32 ji| * |numerical32 eVal| * (502 / 10000) + 1 / 100000 ∧
    (IsZero32 ji ∨ IsZero32 eVal →
      numerical32 r.1 = numerical32 vOld ∧ IsZero32 r.2.1 ∧ IsZero64 r.2.2) ∧
    (numerical32 vOld = 0 →
      |numerical32 r.1 - abs gpExact| ≤ 1 / 1000000 ∧
      |numerical32 r.2.1 - (1 / 20) * gpExact / (abs gpExact + 1 / 10000)| ≤ 9 / 10000) ∧
    (0 ≤ gpExact → -4 / 10000 ≤ numerical32 r.2.1) ∧
    (gpExact ≤ 0 → numerical32 r.2.1 ≤ 4 / 10000) ∧
    |gpExact| - 1 / 1000000 ≤ numerical32 r.1 ∧
    (1 / 1000000 ≤ numerical32 vOld → (97 : ℚ) / 100 * numerical32 vOld ≤ numerical32 r.1) ∧
    numerical32 r.1 ≤ max (numerical32 vOld) (|gpExact| + 1 / 1000000) ∧
    |numerical32 r.2.1 - (1 / 20) * gpExact / (numerical32 r.1 + 1 / 10000)| ≤ 4 / 10000 := by
  dsimp only
  generalize hCfgDef : Acorn.Cslu.Config.forWire perceivingProbeWireInterface = cfg
  have hWJ := widen_fin_val ji hJF
  have hWE := widen_fin_val eVal hEF
  have hWT := widen_fin_val td hTdF
  have hPhMul := binary64_mul_finite_error _ _ hWJ.1 hWE.1 (by
    rw [hWJ.2, hWE.2, abs_mul]
    nlinarith only [hJB, hEB, abs_nonneg (numerical32 ji), abs_nonneg (numerical32 eVal)])
  have hPhB64 : |numerical64 ((Conversion.widen ji).mul (Conversion.widen eVal))| ≤ 1 := by
    have h1 := abs_le.mp hPhMul.2; rw [hWJ.2, hWE.2] at h1
    have hP : |numerical32 ji * numerical32 eVal| ≤ 4 / 5 := by
      rw [abs_mul]
      nlinarith only [hJB, hEB, abs_nonneg (numerical32 ji), abs_nonneg (numerical32 eVal)]
    have hP' := abs_le.mp hP; rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
  have hPhNar := narrow_err_le _ hPhMul.1 0 (1 / 10000000) (by decide) (by decide) (by norm_num)
    (by simpa using hPhB64)
  set ph := Conversion.narrow ((Conversion.widen ji).mul (Conversion.widen eVal))
  have hPhErr : |numerical32 ph - numerical32 ji * numerical32 eVal| ≤ 2 / 10000000 := by
    have h1 := abs_le.mp hPhNar.2; have h2 := abs_le.mp hPhMul.2; rw [hWJ.2, hWE.2] at h2
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have hPhB : |numerical32 ph| ≤ 9 / 10 := by
    have h1 := abs_le.mp hPhErr
    have hP : |numerical32 ji * numerical32 eVal| ≤ 4 / 5 := by
      rw [abs_mul]
      nlinarith only [hJB, hEB, abs_nonneg (numerical32 ji), abs_nonneg (numerical32 eVal)]
    have hP' := abs_le.mp hP; rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
  have hWPh := widen_fin_val ph hPhNar.1
  have hGpMul := binary64_mul_finite_error _ _ hWT.1 hWPh.1 (by
    rw [hWT.2, hWPh.2, abs_mul]
    nlinarith only [hTdB, hPhB, abs_nonneg (numerical32 td), abs_nonneg (numerical32 ph)])
  have hGpB64 : |numerical64 ((Conversion.widen td).mul (Conversion.widen ph))| ≤ 2 := by
    have h1 := abs_le.mp hGpMul.2; rw [hWT.2, hWPh.2] at h1
    have hP : |numerical32 td * numerical32 ph| ≤ 18 / 10 := by
      rw [abs_mul]
      nlinarith only [hTdB, hPhB, abs_nonneg (numerical32 td), abs_nonneg (numerical32 ph)]
    have hP' := abs_le.mp hP; rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
  have hGpNar := narrow_err_le _ hGpMul.1 1 (2 / 10000000) (by decide) (by decide) (by norm_num)
    (by
      have h2 : (2 : ℚ) ^ (1 : Int) = 2 := by norm_num
      rw [h2]; exact hGpB64)
  set gp := Conversion.narrow ((Conversion.widen td).mul (Conversion.widen ph))
  have hGpErr : |numerical32 gp - numerical32 td * numerical32 ji * numerical32 eVal| ≤
      7 / 10000000 := by
    have h1 := abs_le.mp hGpNar.2; have h2 := abs_le.mp hGpMul.2; rw [hWT.2, hWPh.2] at h2
    have h3 : |numerical32 td * numerical32 ph -
        numerical32 td * numerical32 ji * numerical32 eVal| ≤ 4 / 10000000 := by
      have hEq : numerical32 td * numerical32 ph -
          numerical32 td * numerical32 ji * numerical32 eVal =
          numerical32 td * (numerical32 ph - numerical32 ji * numerical32 eVal) := by ring
      rw [hEq, abs_mul]
      nlinarith only [hTdB, hPhErr, abs_nonneg (numerical32 td),
        abs_nonneg (numerical32 ph - numerical32 ji * numerical32 eVal)]
    have h3' := abs_le.mp h3
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3'.1, h3'.2]
  have hGpB : |numerical32 gp| ≤ 2 := by
    have h1 := abs_le.mp hGpErr
    have hJE : |numerical32 ji| * |numerical32 eVal| ≤ 4 / 5 := by
      nlinarith only [hJB, hEB, abs_nonneg (numerical32 ji), abs_nonneg (numerical32 eVal)]
    have hP : |numerical32 td * numerical32 ji * numerical32 eVal| ≤ 16 / 10 := by
      rw [abs_mul, abs_mul, mul_assoc]
      nlinarith only [hTdB, hJE, abs_nonneg (numerical32 td), abs_nonneg (numerical32 ji),
        abs_nonneg (numerical32 eVal)]
    have hP' := abs_le.mp hP; rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hP'.1, hP'.2]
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
    have hJE0 : |numerical32 ji * numerical32 eVal| ≤ 2 / 10000000 := by
      rw [hPhZ, b32_zero_num, zero_sub, abs_neg] at hPhErr; exact hPhErr
    have hGpZ : |numerical32 td * numerical32 ji * numerical32 eVal| ≤ 4 / 10000000 := by
      rw [mul_assoc, abs_mul]
      nlinarith only [hTdB, hJE0, abs_nonneg (numerical32 td),
        abs_nonneg (numerical32 ji * numerical32 eVal)]
    have hFracZ : |(1 / 20 : ℚ) * (numerical32 td * numerical32 ji * numerical32 eVal) /
        (numerical32 vOld + 1 / 10000)| ≤ 4 / 10000 := by
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20),
        abs_of_pos (by linarith only [hV0] : (0 : ℚ) < numerical32 vOld + 1 / 10000)]
      rw [div_le_iff₀ (by linarith only [hV0])]; linarith only [hGpZ, hV0]
    have hFracZ0 : |(1 / 20 : ℚ) * (numerical32 td * numerical32 ji * numerical32 eVal) /
        (abs (numerical32 td * numerical32 ji * numerical32 eVal) + 1 / 10000)| ≤ 9 / 10000 := by
      have hPos : (0 : ℚ) <
          abs (numerical32 td * numerical32 ji * numerical32 eVal) + 1 / 10000 := by
        linarith only [abs_nonneg (numerical32 td * numerical32 ji * numerical32 eVal)]
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20),
        abs_of_pos hPos, div_le_iff₀ hPos]
      linarith only [hGpZ, abs_nonneg (numerical32 td * numerical32 ji * numerical32 eVal)]
    refine ⟨hVF, b32_zero_fin, zero64_finite, hV0, hVHi,
      by rw [b32_zero_num, abs_zero]; norm_num,
      by rw [zero64_val, abs_zero]
         nlinarith only [abs_nonneg (numerical32 ji), abs_nonneg (numerical32 eVal)],
      fun _ => ⟨rfl, isZero32_zero, isZero64_zero⟩,
      fun hv0 => ⟨by rw [hv0, zero_sub, abs_neg, abs_abs]; linarith only [hGpZ],
        by rw [b32_zero_num, zero_sub, abs_neg]; exact hFracZ0⟩,
      fun _ => by rw [b32_zero_num]; norm_num,
      fun _ => by rw [b32_zero_num]; norm_num,
      by linarith only [hGpZ, hV0],
      fun _ => by linarith only [hV0],
      le_max_left _ _,
      by rw [b32_zero_num, zero_sub, abs_neg]; exact hFracZ⟩
  · rw [ite_eq_right hPh0, hAdT, hAdGp]; dsimp only
    have hAg := abs32_finite_and_val gp hGpNar.1
    set ag := abs32 gp
    have hAg0 : 0 ≤ numerical32 ag := by rw [hAg.2]; exact abs_nonneg _
    have hAgHi : numerical32 ag ≤ 1024 := by rw [hAg.2]; linarith only [hGpB]
    have hScP := slotScaleUpdate32_props cfg vOld ag
    have hVNewAd := (admitNonneg32_props (Acorn.Cslu.slotScaleUpdate32 cfg vOld ag)).2.2.2
      hScP.1 hScP.2.1
    set vNew := Acorn.Cslu.admitNonneg32 (Acorn.Cslu.slotScaleUpdate32 cfg vOld ag)
    have hVNewF : vNew.Finite := (admitNonneg32_props _).1
    have hVNew0 : 0 ≤ numerical32 vNew := (admitNonneg32_props _).2.1
    have hScU := slotScaleUpdate32_universal cfg vOld ag
      (by rw [← hCfgDef]; change defaultLambdaV.Finite; decide)
      (by rw [← hCfgDef]; change 0 ≤ numerical32 defaultLambdaV; rw [defaultLambdaV_val]; norm_num)
      (by rw [← hCfgDef]; change numerical32 defaultLambdaV ≤ 1 / 4
          rw [defaultLambdaV_val]; norm_num)
      (by rw [← hCfgDef]; change Acorn.Cslu.defaultEpsSlot.Finite; decide)
      (by rw [← hCfgDef]; change 1 / 100000 ≤ numerical32 Acorn.Cslu.defaultEpsSlot
          rw [defaultEpsSlot_val]; norm_num)
      (by rw [← hCfgDef]; change numerical32 Acorn.Cslu.defaultEpsSlot ≤ 1
          rw [defaultEpsSlot_val]; norm_num)
      hVF hV0 hVHi hAg.1 hAg0 hAgHi
    have hVNewLo : |numerical32 gp| ≤ numerical32 vNew := by rw [hVNewAd, ← hAg.2]; exact hScU.1
    have hVNewHi : numerical32 vNew ≤ max (numerical32 vOld) |numerical32 gp| := by
      rw [hVNewAd, ← hAg.2]; exact hScU.2.1
    have hVNew1024 : numerical32 vNew ≤ 1024 :=
      hVNewHi.trans (max_le hVHi (by linarith only [hGpB]))
    have hStP := slotNormStep32_props perceivingProbeWireInterface gp vNew
    rw [hCfgDef] at hStP
    set stp := Acorn.Cslu.slotNormStep32 cfg gp vNew
    have hStpF : stp.Finite := hStP.1
    have hStpB : |numerical32 stp| ≤ 501 / 10000 := by
      have hArV := defaultAlphaRec_val
      rw [abs_le]; constructor <;> linarith only [hArV, hStP.2.1, hStP.2.2.1]
    have hWStp := widen_fin_val stp hStpF
    have hVNewDef : Acorn.Cslu.admitNonneg32
        (Acorn.Cslu.defaultCsluOps.slotScaleUpdate cfg vOld ag) = vNew := rfl
    have hStpDef : Acorn.Cslu.defaultCsluOps.slotNormStep cfg gp vNew = stp := rfl
    rw [hVNewDef, hStpDef, admitCsluOp_default, admit32_of_finite _ hStpF]
    have hDq := binary64_mul_finite_error _ _ hWPh.1 hWStp.1 (by
      rw [hWPh.2, hWStp.2, abs_mul]
      nlinarith only [hPhB, hStpB, abs_nonneg (numerical32 ph), abs_nonneg (numerical32 stp)])
    have hDqB : |numerical64 ((Conversion.widen ph).mul (Conversion.widen stp))| ≤
        |numerical32 ji| * |numerical32 eVal| * (502 / 10000) + 1 / 100000 := by
      have h1 := abs_le.mp hDq.2; rw [hWPh.2, hWStp.2] at h1
      have hPhA : |numerical32 ph| ≤ |numerical32 ji| * |numerical32 eVal| + 2 / 10000000 := by
        have hT := abs_sub_abs_le_abs_sub (numerical32 ph) (numerical32 ji * numerical32 eVal)
        rw [abs_mul] at hT; linarith only [hT, hPhErr]
      have hPM : |numerical32 ph * numerical32 stp| ≤
          (|numerical32 ji| * |numerical32 eVal| + 2 / 10000000) * (501 / 10000) := by
        rw [abs_mul]
        nlinarith only [hPhA, hStpB, abs_nonneg (numerical32 ph), abs_nonneg (numerical32 stp)]
      have hPM' := abs_le.mp hPM
      have hNN : 0 ≤ |numerical32 ji| * |numerical32 eVal| := by positivity
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hPM'.1, hPM'.2, hNN]
    have hRatioApprox : |numerical32 stp -
        (1 / 20) * (numerical32 td * numerical32 ji * numerical32 eVal) /
          (numerical32 vNew + 1 / 10000)| ≤ 39 / 100000 := by
      dsimp only [stp]; rw [← hCfgDef]
      exact slotStepUpdate_perc_ratio_aux gp vNew
        (numerical32 td * numerical32 ji * numerical32 eVal)
        hGpNar.1 hGpB hGpErr hVNewF hVNew0 hVNew1024 hVNewLo
    have hVNewGeAbs : |numerical32 td * numerical32 ji * numerical32 eVal| - 1 / 1000000 ≤
        numerical32 vNew := by
      have h1 := abs_sub_abs_le_abs_sub (numerical32 td * numerical32 ji * numerical32 eVal)
        (numerical32 gp)
      rw [abs_sub_comm] at h1
      linarith only [h1, hGpErr, hVNewLo]
    have hVNewLeMax : numerical32 vNew ≤
        max (numerical32 vOld)
          (|numerical32 td * numerical32 ji * numerical32 eVal| + 1 / 1000000) := by
      have h1 := abs_sub_abs_le_abs_sub (numerical32 gp)
        (numerical32 td * numerical32 ji * numerical32 eVal)
      exact hVNewHi.trans (max_le_max_left _ (by linarith only [h1, hGpErr]))
    refine ⟨hVNewF, hStpF, hDq.1, hVNew0, hVNew1024, hStpB, hDqB, ?_, ?_, ?_, ?_,
      hVNewGeAbs, ?_, hVNewLeMax, hRatioApprox.trans (by norm_num)⟩
    · intro hZ
      have hMZ : IsZero64 ((Conversion.widen ji).mul (Conversion.widen eVal)) := by
        rcases hZ with hJ0 | hE0
        · exact mul64_zero_left (widen_of_isZero32 hJ0) hWE.1
        · exact mul64_zero_right hWJ.1 (widen_of_isZero32 hE0)
      have hPhZ : IsZero32 ph := by
        have h := narrow_of_isZero64 hMZ
        rw [admit32_of_finite _ hPhNar.1] at h; exact h
      have hGpZ : IsZero32 gp := by
        have h := narrow_of_isZero64 (mul64_zero_right hWT.1 (widen_of_isZero32 hPhZ))
        rw [admit32_of_finite _ hGpNar.1] at h; exact h
      have hAgZ : ag = .zero := abs32_of_isZero32 hGpZ
      have hVEq : numerical32 vNew = numerical32 vOld := by
        rw [hVNewAd, hAgZ]; exact hScP.2.2.2.2 hVF hV0
      have hStpZ : IsZero32 stp := by
        have hSgn := slotNormStep32_sign perceivingProbeWireInterface gp vNew hGpNar.1
          (by rw [hGpZ.2, abs_zero]; norm_num) hVNewF hVNew0 hVNew1024
        rw [hCfgDef] at hSgn
        exact ⟨hStpF, le_antisymm (hSgn.2 (le_of_eq hGpZ.2)) (hSgn.1 (le_of_eq hGpZ.2.symm))⟩
      exact ⟨hVEq, hStpZ, mul64_zero_left (widen_of_isZero32 hPhZ) hWStp.1⟩
    · intro hv0
      have hVEqAbs : numerical32 vNew = |numerical32 gp| := by
        have hMax : max (numerical32 vOld) |numerical32 gp| = |numerical32 gp| := by
          rw [hv0]; exact max_eq_right (abs_nonneg _)
        rw [hMax] at hVNewHi; exact le_antisymm hVNewHi hVNewLo
      have hVDiff : |numerical32 vNew - abs (numerical32 td * numerical32 ji * numerical32 eVal)| ≤
          1 / 1000000 := by
        rw [hVEqAbs]
        have h1 := abs_abs_sub_abs_le_abs_sub (numerical32 gp)
          (numerical32 td * numerical32 ji * numerical32 eVal)
        linarith only [h1, hGpErr]
      refine ⟨hVDiff, ?_⟩
      set gx := numerical32 td * numerical32 ji * numerical32 eVal
      have hD1 : 0 < numerical32 vNew + 1 / 10000 := by linarith only [hVNew0]
      have hD2 : 0 < abs gx + 1 / 10000 := by linarith only [abs_nonneg gx]
      have hFracDiff : |(1 / 20 : ℚ) * gx / (numerical32 vNew + 1 / 10000) -
          (1 / 20 : ℚ) * gx / (abs gx + 1 / 10000)| ≤ 5 / 10000 := by
        have hEq : (1 / 20 : ℚ) * gx / (numerical32 vNew + 1 / 10000) -
            (1 / 20 : ℚ) * gx / (abs gx + 1 / 10000) =
            (1 / 20 : ℚ) * (gx / (abs gx + 1 / 10000)) *
              (abs gx - numerical32 vNew) / (numerical32 vNew + 1 / 10000) := by
          field_simp [hD1.ne', hD2.ne']; ring
        rw [hEq, abs_div, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 20),
          abs_of_pos hD1, div_le_iff₀ hD1]
        have hR1 : |gx / (abs gx + 1 / 10000)| ≤ 1 := by
          rw [abs_div, abs_of_pos hD2, div_le_one hD2]; linarith only [abs_nonneg gx]
        have hVD' : |abs gx - numerical32 vNew| ≤ 1 / 1000000 := by rw [abs_sub_comm]; exact hVDiff
        have hProd : |gx / (abs gx + 1 / 10000)| * |abs gx - numerical32 vNew| ≤ 1 / 1000000 := by
          nlinarith only [hR1, hVD', abs_nonneg (gx / (abs gx + 1 / 10000)),
            abs_nonneg (abs gx - numerical32 vNew)]
        rw [mul_assoc]; linarith only [hProd, hVNew0]
      have h1 := abs_le.mp hRatioApprox; have h2 := abs_le.mp hFracDiff
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
    · intro hGe
      have hFracGe : 0 ≤ (1 / 20 : ℚ) * (numerical32 td * numerical32 ji * numerical32 eVal) /
          (numerical32 vNew + 1 / 10000) :=
        div_nonneg (by linarith only [hGe]) (by linarith only [hVNew0])
      have h1 := abs_le.mp hRatioApprox; linarith only [h1.1, hFracGe]
    · intro hLe
      have hFracLe : (1 / 20 : ℚ) * (numerical32 td * numerical32 ji * numerical32 eVal) /
          (numerical32 vNew + 1 / 10000) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith only [hLe]) (by linarith only [hVNew0])
      have h1 := abs_le.mp hRatioApprox; linarith only [h1.2, hFracLe]
    · intro hvLo
      rw [hVNewAd, ← hCfgDef]
      exact slotScaleUpdate32_ge_decay perceivingProbeWireInterface vOld ag hVF hvLo hVHi
        hAg.1 hAg0 hAgHi

theorem recLearnBiasVec_perc_detail (td : Binary32) (jPrev es vs : Array Binary32)
    (dq0 : Binary64) (B : Nat → ℚ)
    (hVsSz : vs.size = 16)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 2)
    (hDq0F : dq0.Finite) (hDq0B : |numerical64 dq0| ≤ 1)
    (hSumB : ∑ i ∈ Finset.range 16, B i ≤ 4)
    (hB0 : ∀ i, i < 16 → 0 ≤ B i)
    (hAll : ∀ i, i < 16 →
      (getB32 jPrev i).Finite ∧ |numerical32 (getB32 jPrev i)| ≤ 1 / 5 ∧
      (getB32 es i).Finite ∧ |numerical32 (getB32 es i)| ≤ 4 ∧
      (getB32 vs i).Finite ∧ 0 ≤ numerical32 (getB32 vs i) ∧
      numerical32 (getB32 vs i) ≤ 1024 ∧
      |numerical32 (getB32 jPrev i)| * |numerical32 (getB32 es i)| ≤ B i) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let out := (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg td
      jPrev es vs dq0).val
    out.1.size = 16 ∧ out.2.1.size = 16 ∧ out.2.2.Finite ∧
    |numerical64 out.2.2 - numerical64 dq0| ≤
      (∑ i ∈ Finset.range 16, B i) * (502 / 10000) + 16 * (2 / 100000) ∧
    ∀ i, i < 16 →
      let r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
        (getB32 jPrev i) (getB32 es i) (getB32 vs i)
      getB32 out.1 i = r.1 ∧ getB32 out.2.1 i = r.2.1 := by
  dsimp only
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  have hMU : cfg.memUnits = 16 := rfl
  unfold Acorn.Cslu.recLearnBiasVecCosted
  rw [foldNatCosted_val]; unfold foldNat; rw [hMU]; simp only [CostedWith.op_val]
  have hPrefB : ∀ n, n ≤ 16 → ∑ i ∈ Finset.range n, B i ≤ 4 := fun n hn => by
    refine le_trans ?_ hSumB
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun i hi _ =>
      hB0 i (Finset.mem_range.mp hi))
  have hRec : ∀ rem start (vArr rsArr : Array Binary32) (dq : Binary64),
      start + rem = 16 → vArr.size = 16 → rsArr.size = start →
      (∀ i, start ≤ i → i < 16 → getB32 vArr i = getB32 vs i) →
      (∀ i, i < start →
        let r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
          (getB32 jPrev i) (getB32 es i) (getB32 vs i)
        getB32 vArr i = r.1 ∧ getB32 rsArr i = r.2.1) →
      dq.Finite →
      |numerical64 dq - numerical64 dq0| ≤
        (∑ i ∈ Finset.range start, B i) * (502 / 10000) + (start : ℚ) * (2 / 100000) →
      let out := foldNatRec rem start (vArr, rsArr, dq) fun p i =>
        let r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
          (getB32 jPrev i) (getB32 es i) (getB32 p.1 i)
        (setB32 p.1 i r.1, p.2.1.push r.2.1, p.2.2.add r.2.2)
      out.1.size = 16 ∧ out.2.1.size = 16 ∧ out.2.2.Finite ∧
      |numerical64 out.2.2 - numerical64 dq0| ≤
        (∑ i ∈ Finset.range 16, B i) * (502 / 10000) + 16 * (2 / 100000) ∧
      ∀ i, i < 16 →
        let r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
          (getB32 jPrev i) (getB32 es i) (getB32 vs i)
        getB32 out.1 i = r.1 ∧ getB32 out.2.1 i = r.2.1 := by
    intro rem; induction rem with
    | zero =>
      intro start vArr rsArr dq hS hVSz hRSz _ hDone hDqF hDqE
      unfold foldNatRec; dsimp only
      have : start = 16 := by omega
      subst this; exact ⟨hVSz, hRSz, hDqF, by simpa using hDqE, hDone⟩
    | succ rem ih =>
      intro start vArr rsArr dq hS hVSz hRSz hRem hDone hDqF hDqE
      unfold foldNatRec; dsimp only
      have hOldEq : getB32 vArr start = getB32 vs start := hRem start le_rfl (by omega)
      have hA := hAll start (by omega)
      have hSt := slotStepUpdate_perc_props td (getB32 jPrev start) (getB32 es start)
        (getB32 vs start) hTdF hTdB hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2.1
        hA.2.2.2.2.2.1 hA.2.2.2.2.2.2.1
      rw [hOldEq]
      set r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps cfg td
        (getB32 jPrev start) (getB32 es start) (getB32 vs start)
      have hDqiB : |numerical64 r.2.2| ≤ B start * (502 / 10000) + 1 / 100000 := by
        have h1 : |numerical64 r.2.2| ≤
            |numerical32 (getB32 jPrev start)| * |numerical32 (getB32 es start)| * (502 / 10000) +
              1 / 100000 := hSt.2.2.2.2.2.2.1
        linarith only [h1, hA.2.2.2.2.2.2.2]
      have hPrefLe : ∑ i ∈ Finset.range start, B i ≤ 4 := hPrefB start (by omega)
      have hStLe : (start : ℚ) ≤ 16 := by exact_mod_cast (by omega : start ≤ 16)
      have hDqB : |numerical64 dq| ≤ 2 := by
        have h1 := abs_le.mp hDqE; have h2 := abs_le.mp hDq0B
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, hPrefLe, hStLe]
      have hBStLe : B start ≤ 4 := by
        have hS1 := hPrefB (start + 1) (by omega)
        rw [Finset.sum_range_succ] at hS1
        have hNN : 0 ≤ ∑ i ∈ Finset.range start, B i :=
          Finset.sum_nonneg fun i hi => hB0 i (by have := Finset.mem_range.mp hi; omega)
        linarith only [hS1, hNN]
      have hAdd := binary64_add_finite_error dq r.2.2 hDqF hSt.2.2.1 (by
        have hTri := abs_add_le (numerical64 dq) (numerical64 r.2.2)
        linarith only [hTri, hDqB, hDqiB, hBStLe])
      refine ih (start + 1) (setB32 vArr start r.1) (rsArr.push r.2.1) (dq.add r.2.2) (by omega)
        (by rw [setB32_size_eq, hVSz]) (by rw [Array.size_push, hRSz])
        (fun i hi1 hi2 => by rw [getB32_setB32_ne _ _ _ _ (by omega)]; exact hRem i (by omega) hi2)
        (fun i hi => ?_) hAdd.1 ?_
      · by_cases hE : i = start
        · subst hE
          refine ⟨by rw [getB32_setB32_eq _ _ _ (by omega)], ?_⟩
          unfold getB32; rw [dite_eq_left (by rw [Array.size_push]; omega)]
          rw [Array.getElem_push, dite_eq_right (by omega)]
          rfl
        · have hLtR : i < rsArr.size := by omega
          have hDi := hDone i (by omega)
          refine ⟨by rw [getB32_setB32_ne _ _ _ _ hE]; exact hDi.1, ?_⟩
          unfold getB32; rw [dite_eq_left (by rw [Array.size_push]; omega)]
          simp only [Array.getElem_push, hLtR, ↓reduceDIte]
          have h2 := hDi.2; unfold getB32 at h2; rw [dite_eq_left hLtR] at h2; exact h2
      · rw [Finset.sum_range_succ]
        have hCast : ((start + 1 : Nat) : ℚ) = (start : ℚ) + 1 := by push_cast; ring
        rw [hCast]
        have h1 := abs_le.mp hAdd.2; have h2 := abs_le.mp hDqE; have h3 := abs_le.mp hDqiB
        rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  exact hRec 16 0 vs (Array.mkEmpty 16) dq0 rfl hVsSz rfl (fun _ _ _ => rfl)
    (fun _ h => absurd h (Nat.not_lt_zero _)) hDq0F (by simp)

theorem sum_active_slots_256 (f : Nat → ℚ) :
    ∑ idx ∈ Finset.range 256,
      (if percSlotKind (idx / 16) (idx % 16) = 0 then (0 : ℚ) else f (idx / 16)) =
    2 * ∑ u ∈ Finset.range 16, f u := by
  have hRec : ∀ n, n ≤ 16 →
      ∑ idx ∈ Finset.range (16 * n),
        (if percSlotKind (idx / 16) (idx % 16) = 0 then (0 : ℚ) else f (idx / 16)) =
      2 * ∑ u ∈ Finset.range n, f u := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hMul : 16 * (n + 1) = 16 * n + 16 := by omega
      rw [hMul, Finset.sum_range_add, ih (by omega)]
      have hRow : ∑ k ∈ Finset.range 16,
          (if percSlotKind ((16 * n + k) / 16) ((16 * n + k) % 16) = 0 then (0 : ℚ)
            else f ((16 * n + k) / 16)) = 2 * f n := by
        have hEq : ∑ k ∈ Finset.range 16,
            (if percSlotKind ((16 * n + k) / 16) ((16 * n + k) % 16) = 0 then (0 : ℚ)
              else f ((16 * n + k) / 16)) =
            ∑ k ∈ Finset.range 16, (if percSlotKind n k ≠ 0 then f n else 0) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkl : k < 16 := Finset.mem_range.mp hk
          have hD : (16 * n + k) / 16 = n := by omega
          have hM : (16 * n + k) % 16 = k := by omega
          rw [hD, hM]
          by_cases h0 : percSlotKind n k = 0
          · simp [h0]
          · simp [h0]
        rw [hEq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          percSlotKind_active_count n (by omega)]
        norm_num
      rw [hRow, Finset.sum_range_succ]; ring
  exact hRec 16 le_rfl

end AcornVerif.V2.CsluPerceiving
