module

public import AcornVerif.V2.CsluZeroObsPart1a
public import AcornVerif.V2.CsluZeroObsPart3b
public import AcornVerif.Intent.CsluImplScale

@[expose] public section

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

private theorem recAdvance_zeroObs_dg_bound (gB vB hB : Binary32)
    (hgF : gB.Finite) (hg0 : 0 ≤ numerical32 gB) (hg1 : numerical32 gB ≤ 1)
    (hvF : vB.Finite) (hvB : |numerical32 vB| ≤ 1)
    (hhF : hB.Finite) (hhB : |numerical32 hB| ≤ 1) :
    let g64 := Conversion.widen gB
    let dg64 := (((Conversion.widen vB).sub (Conversion.widen hB)).mul g64).mul
      (PortableTrig.one64.sub g64)
    let dg := admit32 (Conversion.narrow dg64)
    dg.Finite ∧ |numerical32 dg| ≤
      numerical32 gB * (|numerical32 vB| + |numerical32 hB|) + 1 / 1000000 := by
  dsimp only
  set g64 := Conversion.widen gB; set v64 := Conversion.widen vB; set h64 := Conversion.widen hB
  have hg64F := Conversion.widen_finite gB hgF
  have hv64F := Conversion.widen_finite vB hvF
  have hh64F := Conversion.widen_finite hB hhF
  have hg64V := numerical_widen_exact gB hgF
  have hv64V := numerical_widen_exact vB hvF
  have hh64V := numerical_widen_exact hB hhF
  have hA64 := binary64_sub_finite_error PortableTrig.one64 g64 one64_finite hg64F
    (by rw [one64_val, hg64V, abs_le]; constructor <;> linarith only [hg0, hg1])
  have hA64B : 0 ≤ numerical64 (PortableTrig.one64.sub g64) ∧
      numerical64 (PortableTrig.one64.sub g64) ≤ 1 := by
    constructor
    · apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, binary64_sub_roundNearestEven PortableTrig.one64 g64 one64_finite hg64F
        hA64.1]
      exact roundNearestEven_nonneg Format.binary64 (by
        rw [one64_val, hg64V]; push_cast
        have hG1R := (Rat.cast_le (K := ℝ)).mpr hg1; norm_num at hG1R; linarith only [hG1R])
    · apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_one, binary64_sub_roundNearestEven PortableTrig.one64 g64 one64_finite hg64F
        hA64.1]
      have h1 : (numerical64 PortableTrig.one64 : ℝ) - (numerical64 g64 : ℝ) ≤
          (numerical64 PortableTrig.one64 : ℝ) := by
        rw [hg64V]
        have hG0R : (0 : ℝ) ≤ (numerical32 gB : ℝ) := by
          simpa using (Rat.cast_le (K := ℝ)).mpr hg0
        linarith only [hG0R]
      exact (roundNearestEven_mono Format.binary64 h1).trans_eq
        (by rw [roundNearestEven_exact64 PortableTrig.one64 one64_finite, one64_val]; norm_num)
  have hVH := binary64_sub_finite_error v64 h64 hv64F hh64F (by
    rw [hv64V, hh64V]; have hv := abs_le.mp hvB; have hh := abs_le.mp hhB
    rw [abs_le]; constructor <;> linarith only [hv.1, hv.2, hh.1, hh.2])
  have hVHB : |numerical64 (v64.sub h64)| ≤
      |numerical32 vB| + |numerical32 hB| + 1 / 10000000 := by
    have hE := abs_le.mp hVH.2; rw [hv64V, hh64V] at hE
    have hT' := abs_le.mp (abs_sub (numerical32 vB) (numerical32 hB))
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hT'.1, hT'.2]
  have hVHG := binary64_mul_finite_error (v64.sub h64) g64 hVH.1 hg64F (by
    rw [hg64V, abs_mul, abs_of_nonneg hg0]
    have h1 : |numerical64 (v64.sub h64)| ≤ 3 := by linarith only [hVHB, hvB, hhB]
    nlinarith only [h1, hg0, hg1])
  have hVHGB : |numerical64 ((v64.sub h64).mul g64)| ≤
      numerical32 gB * (|numerical32 vB| + |numerical32 hB|) + 2 / 10000000 := by
    have hE := abs_le.mp hVHG.2; rw [hg64V] at hE
    have hP : |numerical64 (v64.sub h64) * numerical32 gB| ≤
        (|numerical32 vB| + |numerical32 hB| + 1 / 10000000) * numerical32 gB := by
      rw [abs_mul, abs_of_nonneg hg0]; exact mul_le_mul_of_nonneg_right hVHB hg0
    have hP' := abs_le.mp hP
    rw [abs_le]; constructor <;> nlinarith only [hE.1, hE.2, hP'.1, hP'.2, hg0, hg1]
  have hDg64 := binary64_mul_finite_error ((v64.sub h64).mul g64) (PortableTrig.one64.sub g64)
    hVHG.1 hA64.1 (by
      rw [abs_mul, abs_of_nonneg hA64B.1]
      have h1 : |numerical64 ((v64.sub h64).mul g64)| ≤ 3 := by
        nlinarith only [hVHGB, hvB, hhB, hg0, hg1]
      nlinarith only [h1, hA64B.1, hA64B.2])
  set dg64 := ((v64.sub h64).mul g64).mul (PortableTrig.one64.sub g64)
  have hDg64B : |numerical64 dg64| ≤
      numerical32 gB * (|numerical32 vB| + |numerical32 hB|) + 3 / 10000000 := by
    have hE := abs_le.mp hDg64.2
    have hP : |numerical64 ((v64.sub h64).mul g64) * numerical64 (PortableTrig.one64.sub g64)| ≤
        |numerical64 ((v64.sub h64).mul g64)| := by
      rw [abs_mul, abs_of_nonneg hA64B.1]
      nlinarith only [hA64B.2, abs_nonneg (numerical64 ((v64.sub h64).mul g64))]
    have hP' := abs_le.mp hP
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hP'.1, hP'.2, hVHGB]
  have hDg4 : |numerical64 dg64| ≤ 4 := by nlinarith only [hDg64B, hvB, hhB, hg0, hg1]
  have hDg4R : |(numerical64 dg64 : ℝ)| ≤ 4 := by simpa using cast_abs_le_real hDg4
  have hDgNar := narrow_finite_and_error dg64 hDg64.1 (B := 4) (by norm_num) hDg4R
  have hDgUlp : ulp Format.binary32 (numerical64 dg64 : ℝ) ≤ (2 : ℝ) ^ (-21 : Int) :=
    ulp32_le_of_abs_le_zpow (k := 2) (by norm_num) (by norm_num; exact hDg4R)
  norm_num at hDgUlp
  rw [admit32_of_finite _ hDgNar.1]
  refine ⟨hDgNar.1, ?_⟩
  apply (Rat.cast_le (K := ℝ)).mp; push_cast
  have h1 := abs_le.mp hDgNar.2
  have h2 := abs_le.mp (cast_abs_le_real hDg64B); push_cast at h2
  rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hDgUlp, h2.1, h2.2]

private theorem recAdvance_zeroObs_dv_bound (gB vB : Binary32)
    (hgF : gB.Finite) (hg0 : 0 ≤ numerical32 gB) (hg1 : numerical32 gB ≤ 1)
    (hvF : vB.Finite) (hvB : |numerical32 vB| ≤ 1) :
    let v64 := Conversion.widen vB
    let dv64 := (Conversion.widen gB).mul (PortableTrig.one64.sub (v64.mul v64))
    let dv := admit32 (Conversion.narrow dv64)
    dv.Finite ∧ 0 ≤ numerical32 dv ∧
    |numerical32 dv - numerical32 gB * (1 - numerical32 vB * numerical32 vB)| ≤ 1 / 1000000 := by
  dsimp only
  set g64 := Conversion.widen gB; set v64 := Conversion.widen vB
  have hg64F := Conversion.widen_finite gB hgF
  have hv64F := Conversion.widen_finite vB hvF
  have hg64V := numerical_widen_exact gB hgF
  have hv64V := numerical_widen_exact vB hvF
  have hV2 := binary64_mul_finite_error v64 v64 hv64F hv64F (by
    rw [hv64V, abs_mul]; nlinarith only [hvB, abs_nonneg (numerical32 vB)])
  have hV2B : 0 ≤ numerical64 (v64.mul v64) ∧ numerical64 (v64.mul v64) ≤ 1 := by
    constructor
    · apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, binary64_mul_roundNearestEven v64 v64 hv64F hv64F hV2.1]
      exact roundNearestEven_nonneg Format.binary64 (mul_self_nonneg _)
    · apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_one, binary64_mul_roundNearestEven v64 v64 hv64F hv64F hV2.1]
      have h1 : (numerical64 v64 : ℝ) * (numerical64 v64 : ℝ) ≤ 1 := by
        rw [hv64V]; have hB := abs_le.mp (cast_abs_le_real hvB); push_cast at hB
        nlinarith only [hB.1, hB.2]
      exact (roundNearestEven_mono Format.binary64 h1).trans_eq (by
        have hEx := roundNearestEven_exact64 PortableTrig.one64 one64_finite
        rw [one64_val] at hEx; norm_num at hEx; exact hEx)
  have hOmV2 := binary64_sub_finite_error PortableTrig.one64 (v64.mul v64) one64_finite hV2.1
    (by rw [one64_val, abs_le]; constructor <;> linarith only [hV2B.1, hV2B.2])
  have hOmV2Nn : 0 ≤ numerical64 (PortableTrig.one64.sub (v64.mul v64)) := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero, binary64_sub_roundNearestEven PortableTrig.one64 _ one64_finite hV2.1
      hOmV2.1]
    exact roundNearestEven_nonneg Format.binary64 (by
      rw [one64_val]; push_cast
      have hV2R := (Rat.cast_le (K := ℝ)).mpr hV2B.2; norm_num at hV2R; linarith only [hV2R])
  have hOmV2E : |numerical64 (PortableTrig.one64.sub (v64.mul v64)) -
      (1 - numerical32 vB * numerical32 vB)| ≤ 1 / 10000000000 := by
    have h1 := abs_le.mp hOmV2.2; rw [one64_val] at h1
    have h2 := abs_le.mp hV2.2; rw [hv64V] at h2
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have hDv64 := binary64_mul_finite_error g64 (PortableTrig.one64.sub (v64.mul v64)) hg64F hOmV2.1
    (by
      rw [hg64V, abs_mul, abs_of_nonneg hg0, abs_of_nonneg hOmV2Nn]
      have h1 := abs_le.mp hOmV2E; have h2 := abs_le.mp hvB
      have hvSq : 0 ≤ numerical32 vB * numerical32 vB := mul_self_nonneg _
      nlinarith only [h1.1, h1.2, h2.1, h2.2, hvSq, hg0, hg1])
  set dv64 := g64.mul (PortableTrig.one64.sub (v64.mul v64))
  have hDv64Nn : 0 ≤ numerical64 dv64 := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero, binary64_mul_roundNearestEven g64 _ hg64F hOmV2.1 hDv64.1]
    exact roundNearestEven_nonneg Format.binary64 (mul_nonneg
      (by rw [hg64V]; simpa using (Rat.cast_le (K := ℝ)).mpr hg0)
      (by simpa using (Rat.cast_le (K := ℝ)).mpr hOmV2Nn))
  have hDv64E : |numerical64 dv64 - numerical32 gB * (1 - numerical32 vB * numerical32 vB)| ≤
      2 / 10000000000 := by
    have h1 := abs_le.mp hDv64.2; rw [hg64V] at h1
    have h2 := abs_le.mp hOmV2E
    rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, h2.1, h2.2, hg0, hg1]
  have hDv64B : |numerical64 dv64| ≤ 2 := by
    have h1 := abs_le.mp hDv64E; have h2 := abs_le.mp hvB
    have hvSq : 0 ≤ numerical32 vB * numerical32 vB ∧ numerical32 vB * numerical32 vB ≤ 1 :=
      ⟨mul_self_nonneg _, by nlinarith only [h2.1, h2.2]⟩
    rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, hvSq.1, hvSq.2, hg0, hg1]
  have hDvNar := narrow_finite_and_error dv64 hDv64.1 (B := 2) (by norm_num)
    (cast_abs_le_real hDv64B)
  have hDvUlp : ulp Format.binary32 (numerical64 dv64 : ℝ) ≤ (2 : ℝ) ^ (-22 : Int) := by
    have h1R := cast_abs_le_real hDv64B; norm_num at h1R
    exact ulp32_le_of_abs_le_zpow (k := 1) (by norm_num) (by norm_num; exact h1R)
  norm_num at hDvUlp
  rw [admit32_of_finite _ hDvNar.1]
  refine ⟨hDvNar.1, ?_, ?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero, narrow_roundNearestEven dv64 hDv64.1 hDvNar.1]
    exact roundNearestEven_nonneg Format.binary32
      (by simpa using (Rat.cast_le (K := ℝ)).mpr hDv64Nn)
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp hDvNar.2
    have h2 := abs_le.mp (cast_abs_le_real hDv64E); push_cast at h2
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hDvUlp, h2.1, h2.2]

theorem recAdvance_zeroObs_trace_step_le4 (w : WireInterface) (rec : Acorn.Cslu.RecState)
    (obs fwdG fwdV fwdHNext : Array Binary32)
    (hObs : ∀ j, getB32 obs j = .zero)
    (hEBgSz : rec.traces.eBg.size = 16) (hEBvSz : rec.traces.eBv.size = 16)
    (i : Nat) (hi : i < 16)
    (hgF : (getB32 fwdG i).Finite) (hg0 : 0 ≤ numerical32 (getB32 fwdG i))
    (hg1 : numerical32 (getB32 fwdG i) ≤ 1)
    (hvF : (getB32 fwdV i).Finite) (hvB : |numerical32 (getB32 fwdV i)| ≤ 1)
    (hhF : (getB32 rec.dyn.hCur i).Finite) (hhB : |numerical32 (getB32 rec.dyn.hCur i)| ≤ 1)
    (heBgF : (getB32 rec.traces.eBg i).Finite)
    (heBgB : |numerical32 (getB32 rec.traces.eBg i)| ≤ 2)
    (heBvF : (getB32 rec.traces.eBv i).Finite) (heBv0 : 0 ≤ numerical32 (getB32 rec.traces.eBv i))
    (heBvHi : numerical32 (getB32 rec.traces.eBv i) ≤ 4) :
    let out := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) rec obs fwdG fwdV fwdHNext).val
    let g := numerical32 (getB32 fwdG i)
    let v := numerical32 (getB32 fwdV i)
    let h := numerical32 (getB32 rec.dyn.hCur i)
    out.traces.eBg.size = 16 ∧ out.traces.eBv.size = 16 ∧
    (getB32 out.traces.eBg i).Finite ∧
    |numerical32 (getB32 out.traces.eBg i)| ≤
      (1 - g) * |numerical32 (getB32 rec.traces.eBg i)| + g * (|v| + |h|) + 2 / 100000 ∧
    (getB32 out.traces.eBv i).Finite ∧
    0 ≤ numerical32 (getB32 out.traces.eBv i) ∧
    |numerical32 (getB32 out.traces.eBv i) -
      ((1 - g) * numerical32 (getB32 rec.traces.eBv i) + g * (1 - v * v))| ≤ 2 / 100000 := by
  have hDet := recAdvanceTraces_zeroObs_detail w rec obs fwdG fwdV fwdHNext hObs hEBgSz hEBvSz i hi
  dsimp only at hDet ⊢
  set gB := getB32 fwdG i; set vB := getB32 fwdV i; set hB := getB32 rec.dyn.hCur i
  have hgAd : admit32 gB = gB := admit32_of_finite gB hgF
  have hvAd : admit32 vB = vB := admit32_of_finite vB hvF
  have hhAd : admit32 hB = hB := admit32_of_finite hB hhF
  have hDgP := recAdvance_zeroObs_dg_bound gB vB hB hgF hg0 hg1 hvF hvB hhF hhB
  have hDvP := recAdvance_zeroObs_dv_bound gB vB hgF hg0 hg1 hvF hvB
  dsimp only at hDgP hDvP
  have hDgLe4 : |numerical32 (admit32 (Conversion.narrow
      ((((Conversion.widen vB).sub (Conversion.widen hB)).mul (Conversion.widen gB)).mul
        (PortableTrig.one64.sub (Conversion.widen gB)))))| ≤ 4 := by
    nlinarith only [hDgP.2, hvB, hhB, hg0, hg1]
  have hDvLe4 : |numerical32 (admit32 (Conversion.narrow
      ((Conversion.widen gB).mul (PortableTrig.one64.sub
        ((Conversion.widen vB).mul (Conversion.widen vB))))))| ≤ 4 := by
    have h1 := abs_le.mp hDvP.2.2; have h2 := abs_le.mp hvB
    have hvSq : 0 ≤ numerical32 vB * numerical32 vB ∧ numerical32 vB * numerical32 vB ≤ 1 :=
      ⟨mul_self_nonneg _, by nlinarith only [h2.1, h2.2]⟩
    rw [abs_le]; constructor <;> nlinarith only [h1.1, h1.2, hvSq.1, hvSq.2, hg0, hg1]
  have hTrBg := rtrlTrace32_small_props (getB32 rec.traces.eBg i) gB _ heBgF hgF hDgP.1
    (heBgB.trans (by norm_num)) hg0 hg1 hDgLe4
  have hTrBv := rtrlTrace32_small_props (getB32 rec.traces.eBv i) gB _ heBvF hgF hDvP.1
    (by rw [abs_of_nonneg heBv0]; linarith only [heBvHi]) hg0 hg1 hDvLe4
  rw [hDet.2.2.1, hDet.2.2.2, hgAd, hvAd, hhAd]
  refine ⟨hDet.1, hDet.2.1, hTrBg.1, ?_, hTrBv.1, hTrBv.2.2 heBv0 hDvP.2.1, ?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp hTrBg.2.1
    have h2 : |(1 - (numerical32 gB : ℝ)) * (numerical32 (getB32 rec.traces.eBg i) : ℝ)| =
        (1 - (numerical32 gB : ℝ)) * |(numerical32 (getB32 rec.traces.eBg i) : ℝ)| := by
      have hg1R : (numerical32 gB : ℝ) ≤ 1 := by simpa using (Rat.cast_le (K := ℝ)).mpr hg1
      rw [abs_mul, abs_of_nonneg (by linarith only [hg1R])]
    have h3 := abs_le.mp (cast_abs_le_real hDgP.2); push_cast at h3
    have hT' := abs_le.mp (le_of_eq h2)
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h3.1, h3.2, hT'.1, hT'.2]
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp hTrBv.2.1
    have h2 := abs_le.mp (cast_abs_le_real hDvP.2.2); push_cast at h2
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

theorem recAdvance_zeroObs_trace_step (w : WireInterface) (rec : Acorn.Cslu.RecState)
    (obs fwdG fwdV fwdHNext : Array Binary32)
    (hObs : ∀ j, getB32 obs j = .zero)
    (hEBgSz : rec.traces.eBg.size = 16) (hEBvSz : rec.traces.eBv.size = 16)
    (i : Nat) (hi : i < 16)
    (hgF : (getB32 fwdG i).Finite) (hg0 : 0 ≤ numerical32 (getB32 fwdG i))
    (hg1 : numerical32 (getB32 fwdG i) ≤ 1)
    (hvF : (getB32 fwdV i).Finite) (hvB : |numerical32 (getB32 fwdV i)| ≤ 1)
    (hhF : (getB32 rec.dyn.hCur i).Finite) (hhB : |numerical32 (getB32 rec.dyn.hCur i)| ≤ 1)
    (heBgF : (getB32 rec.traces.eBg i).Finite)
    (heBgB : |numerical32 (getB32 rec.traces.eBg i)| ≤ 2)
    (heBvF : (getB32 rec.traces.eBv i).Finite) (heBv0 : 0 ≤ numerical32 (getB32 rec.traces.eBv i))
    (heBvHi : numerical32 (getB32 rec.traces.eBv i) ≤ 3) :
    let out := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) rec obs fwdG fwdV fwdHNext).val
    let g := numerical32 (getB32 fwdG i)
    let v := numerical32 (getB32 fwdV i)
    let h := numerical32 (getB32 rec.dyn.hCur i)
    out.traces.eBg.size = 16 ∧ out.traces.eBv.size = 16 ∧
    (getB32 out.traces.eBg i).Finite ∧
    |numerical32 (getB32 out.traces.eBg i)| ≤
      (1 - g) * |numerical32 (getB32 rec.traces.eBg i)| + g * (|v| + |h|) + 2 / 100000 ∧
    (getB32 out.traces.eBv i).Finite ∧
    0 ≤ numerical32 (getB32 out.traces.eBv i) ∧
    |numerical32 (getB32 out.traces.eBv i) -
      ((1 - g) * numerical32 (getB32 rec.traces.eBv i) + g * (1 - v * v))| ≤ 2 / 100000 :=
  recAdvance_zeroObs_trace_step_le4 w rec obs fwdG fwdV fwdHNext hObs hEBgSz hEBvSz i hi
    hgF hg0 hg1 hvF hvB hhF hhB heBgF heBgB heBvF heBv0 (heBvHi.trans (by norm_num))

theorem slotNormStep32_cancel_and_small (w : WireInterface) :
    (∀ (s0 : ℚ), (s0 = 1 ∨ s0 = -1) →
      ∀ (gp1 gp3 v2 v4 : Binary32),
        gp1.Finite → |numerical32 gp1| ≤ 1 → gp3.Finite → |numerical32 gp3| ≤ 1 →
        v2.Finite → numerical32 v2 = |numerical32 gp1| →
        v4.Finite → numerical32 v4 = |numerical32 gp3| →
        |numerical32 gp1| ≤ |numerical32 gp3| →
        0 ≤ s0 * numerical32 gp1 → s0 * numerical32 gp3 ≤ 0 →
        s0 * (numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire w) gp1 v2) +
              numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire w) gp3 v4)) ≤
          3 / 100000) ∧
    (∀ (gp v : Binary32) (c : ℚ),
      gp.Finite → |numerical32 gp| ≤ 1 → v.Finite →
      0 ≤ numerical32 v → numerical32 v ≤ 1024 →
      0 ≤ c → c ≤ 1 → |numerical32 gp| ≤ c * (numerical32 v + 9 / 100000) →
      |numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire w) gp v)| ≤
        (501 / 10000) * c + 2 / 100000) := by
  constructor
  · intro s0 hs0 gp1 gp3 v2 v4 h1F h1B h3F h3B hv2F hv2E hv4F hv4E hLe hPos1 hNeg3
    have hU1 := (slotNormStep32_universal w gp1 v2 h1F (h1B.trans (by norm_num)) hv2F
      (by rw [hv2E]; exact abs_nonneg _) (by rw [hv2E]; exact h1B.trans (by norm_num))).2.2
    have hU3 := (slotNormStep32_universal w gp3 v4 h3F (h3B.trans (by norm_num)) hv4F
      (by rw [hv4E]; exact abs_nonneg _) (by rw [hv4E]; exact h3B.trans (by norm_num))).2.2
    set eR : ℝ := (numerical32 defaultEpsSlot : ℝ)
    set arR : ℝ := (numerical32 defaultAlphaRec : ℝ)
    have hePos : 0 < eR := by dsimp only [eR]; rw [defaultEpsSlot_val]; norm_num
    have harPos : 0 ≤ arR := by dsimp only [arR]; rw [defaultAlphaRec_val]; norm_num
    set a1 : ℝ := |(numerical32 gp1 : ℝ)|
    set a3 : ℝ := |(numerical32 gp3 : ℝ)|
    have hv2R : (numerical32 v2 : ℝ) = a1 := by
      have := congrArg (Rat.cast (K := ℝ)) hv2E; simpa [a1] using this
    have hv4R : (numerical32 v4 : ℝ) = a3 := by
      have := congrArg (Rat.cast (K := ℝ)) hv4E; simpa [a3] using this
    have hDen1 : 0 < a1 + eR := by linarith [abs_nonneg (numerical32 gp1 : ℝ)]
    have hDen3 : 0 < a3 + eR := by linarith [abs_nonneg (numerical32 gp3 : ℝ)]
    have h1Le : a1 / (a1 + eR) ≤ 1 := (div_le_one hDen1).mpr (by linarith)
    have h3Le : a3 / (a3 + eR) ≤ 1 := (div_le_one hDen3).mpr (by linarith)
    have h1Ge0 : 0 ≤ a1 / (a1 + eR) := div_nonneg (abs_nonneg _) hDen1.le
    have h3Ge0 : 0 ≤ a3 / (a3 + eR) := div_nonneg (abs_nonneg _) hDen3.le
    have hMono : a1 / (a1 + eR) ≤ a3 / (a3 + eR) := by
      rw [div_le_div_iff₀ hDen1 hDen3]
      have hA13 : a1 ≤ a3 := by simpa [a1, a3] using (Rat.cast_le (K := ℝ)).mpr hLe
      nlinarith
    have hS1 : (s0 : ℝ) * (numerical32 gp1 : ℝ) = a1 := by
      have h0 : 0 ≤ (s0 : ℝ) * (numerical32 gp1 : ℝ) := by exact_mod_cast hPos1
      rcases hs0 with rfl | rfl
      · simp only [Rat.cast_one, one_mul] at h0 ⊢; exact (abs_of_nonneg h0).symm
      · simp only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul] at h0 ⊢
        exact (abs_of_nonpos (by linarith)).symm
    have hS3 : (s0 : ℝ) * (numerical32 gp3 : ℝ) = -a3 := by
      have h0 : (s0 : ℝ) * (numerical32 gp3 : ℝ) ≤ 0 := by exact_mod_cast hNeg3
      rcases hs0 with rfl | rfl
      · simp only [Rat.cast_one, one_mul] at h0 ⊢
        dsimp only [a3]; rw [abs_of_nonpos h0, neg_neg]
      · simp only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul] at h0 ⊢
        dsimp only [a3]; rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (numerical32 gp3 : ℝ))]
    have hR1 : (s0 : ℝ) *
        max (-1) (min 1 ((numerical32 gp1 : ℝ) / ((numerical32 v2 : ℝ) + eR))) =
        a1 / (a1 + eR) := by
      rw [hv2R]
      rcases hs0 with rfl | rfl
      · simp only [Rat.cast_one, one_mul] at hS1 ⊢
        rw [hS1, min_eq_right h1Le, max_eq_right (by linarith)]
      · simp only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul] at hS1 ⊢
        have hg1 : (numerical32 gp1 : ℝ) = -a1 := by linarith
        rw [hg1, neg_div, min_eq_right (by linarith), max_eq_right (by linarith), neg_neg]
    have hR3 : (s0 : ℝ) *
        max (-1) (min 1 ((numerical32 gp3 : ℝ) / ((numerical32 v4 : ℝ) + eR))) =
        -(a3 / (a3 + eR)) := by
      rw [hv4R]
      rcases hs0 with rfl | rfl
      · simp only [Rat.cast_one, one_mul] at hS3 ⊢
        rw [hS3, neg_div, min_eq_right (by linarith), max_eq_right (by linarith)]
      · simp only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul] at hS3 ⊢
        have hg3 : (numerical32 gp3 : ℝ) = a3 := by linarith
        rw [hg3, min_eq_right h3Le, max_eq_right (by linarith)]
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have hE1 := abs_le.mp hU1; have hE3 := abs_le.mp hU3
    have hDiff : arR * (a1 / (a1 + eR)) + arR * (-(a3 / (a3 + eR))) ≤ 0 := by nlinarith
    rcases hs0 with rfl | rfl
    · simp only [Rat.cast_one, one_mul] at hR1 hR3 ⊢
      rw [hR1] at hE1; rw [hR3] at hE3; linarith
    · simp only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul] at hR1 hR3 ⊢
      have hM1 : max (-1) (min 1 ((numerical32 gp1 : ℝ) / ((numerical32 v2 : ℝ) + eR))) =
          -(a1 / (a1 + eR)) := by linarith
      have hM3 : max (-1) (min 1 ((numerical32 gp3 : ℝ) / ((numerical32 v4 : ℝ) + eR))) =
          a3 / (a3 + eR) := by linarith
      rw [hM1] at hE1; rw [hM3] at hE3; linarith
  · intro gp v c hgpF hgpB hvF hv0 hvHi hc0 hc1 hLe
    have hU := (slotNormStep32_universal w gp v hgpF (hgpB.trans (by norm_num)) hvF
      hv0 hvHi).2.2
    set eR : ℝ := (numerical32 defaultEpsSlot : ℝ)
    set arR : ℝ := (numerical32 defaultAlphaRec : ℝ)
    have heGe : (9 / 100000 : ℝ) ≤ eR := by dsimp only [eR]; rw [defaultEpsSlot_val]; norm_num
    have harB : 0 ≤ arR ∧ arR ≤ 501 / 10000 := by
      dsimp only [arR]; rw [defaultAlphaRec_val]; norm_num
    have hvR : (0 : ℝ) ≤ (numerical32 v : ℝ) := by exact_mod_cast hv0
    have hDen : 0 < (numerical32 v : ℝ) + eR := by linarith
    have hQ : |(numerical32 gp : ℝ) / ((numerical32 v : ℝ) + eR)| ≤ (c : ℝ) := by
      rw [abs_div, abs_of_pos hDen, div_le_iff₀ hDen]
      have h1 : |(numerical32 gp : ℝ)| ≤ (c : ℝ) * ((numerical32 v : ℝ) + 9 / 100000) := by
        simpa using cast_abs_le_real hLe
      have h2 : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc0
      nlinarith
    have hClip : |max (-1 : ℝ)
        (min 1 ((numerical32 gp : ℝ) / ((numerical32 v : ℝ) + eR)))| ≤
        (c : ℝ) := by
      have hC1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc1
      have hQ' := abs_le.mp hQ
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]; exact hQ
    have hProd : |arR * max (-1 : ℝ)
        (min 1 ((numerical32 gp : ℝ) / ((numerical32 v : ℝ) + eR)))| ≤
        (501 / 10000 : ℝ) * (c : ℝ) := by
      rw [abs_mul, abs_of_nonneg harB.1]
      exact mul_le_mul harB.2 hClip (abs_nonneg _) (by norm_num)
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have hE := abs_le.mp hU; have hP := abs_le.mp hProd
    rw [abs_le]; constructor <;> linarith

end AcornVerif.V2.CsluZeroObs
