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

set_option maxRecDepth 16384 in
theorem r2a2BetaBiasInit_exp_close :
    r2a2BetaBiasInitConst.Finite ∧
    |Real.exp (numerical32 r2a2BetaBiasInitConst : ℝ) - (1 : ℝ) / 16| ≤ 1 / 1000000 := by
  have hF : r2a2BetaBiasInitConst.Finite := by decide
  have hKey : r2a2BetaBiasInitConst.key ≤ 0x42b17217 := by decide
  have hE := PortableExpError.exp_error r2a2BetaBiasInitConst hF hKey
  have hExpEq : Portable.exp r2a2BetaBiasInitConst = ⟨0x3d800000⟩ := by decide
  have hVal : numerical32 (⟨0x3d800000⟩ : Binary32) = 1 / 16 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num
  have hErr := hE.2.1
  rw [hExpEq, hVal] at hErr
  have hUlp : ulp Format.binary32 (Real.exp (numerical32 r2a2BetaBiasInitConst : ℝ)) ≤
      (2 : ℝ) ^ (-24 : Int) := by
    refine ulp32_le_m24 ?_
    rw [abs_of_pos (Real.exp_pos _)]
    have hV : numerical32 r2a2BetaBiasInitConst = -(11629080 / 4194304) := by
      change (-1 : ℚ) * 11629080 * (2 : ℚ) ^ (-22 : Int) = -(11629080 / 4194304); norm_num
    rw [hV]
    have hB : ((-(11629080 / 4194304) : ℚ) : ℝ) ≤ -1 := by norm_num
    have hE1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hInv : Real.exp (-1 : ℝ) ≤ (2 : ℝ) ^ (-1 : Int) := by
      rw [Real.exp_neg]
      have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hE1
      norm_num at h1 ⊢; linarith
    exact (Real.exp_le_exp.mpr hB).trans hInv
  refine ⟨hF, ?_⟩
  have h1 : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-24 : Int) ≤ 1 / 1000000 := by
    norm_num
  have h2 := hErr.trans (mul_le_mul_of_nonneg_left hUlp (by norm_num))
  rw [abs_sub_comm]; push_cast at h2; linarith

theorem stepSize32_bias_bounds (w : WireInterface) (b : Binary32) (hb : b.Finite)
    (hLoMin : -16 ≤ numerical32 b) (hHiMax : numerical32 b ≤ numerical32 r2a2BetaBiasMaxConst)
    {dLo dHi : ℚ} (hdLo : -4 / 5 ≤ dLo) (hdHi : dHi ≤ 4 / 5)
    (hBLo : numerical32 r2a2BetaBiasInitConst + dLo ≤ numerical32 b)
    (hBHi : numerical32 b ≤ numerical32 r2a2BetaBiasInitConst + dHi) :
    (stepSize32 b).Finite ∧
    (1 / 16 : ℚ) * (1 + dLo / 4) ^ 4 - 1 / 100000 ≤ numerical32 (stepSize32 b) ∧
    numerical32 (stepSize32 b) ≤ (1 / 16 : ℚ) * ((1 - dHi / 4)⁻¹) ^ 4 + 1 / 100000 := by
  have hSt := stepSize32_exp_error w .bias b hb
    (by rw [forWire_betaMin, defaultBetaMin_val]; exact hLoMin)
    (by rw [forWire_betaMaxOf_bias, r2a2_ln_biasMax]; exact hHiMax)
  have hUlp : ulp Format.binary32 (Real.exp (numerical32 b : ℝ)) ≤ (2 : ℝ) ^ (-24 : Int) := by
    refine ulp32_le_m24 ?_
    rw [abs_of_pos (Real.exp_pos _)]
    have hM : numerical32 r2a2BetaBiasMaxConst ≤ -1 := by
      rw [← r2a2_ln_biasMax]; exact etaBias_ln_spec.2.2.2.1
    have hLe : (numerical32 b : ℝ) ≤ -1 := by
      have h1 := (Rat.cast_le (K := ℝ)).mpr (hHiMax.trans hM); norm_num at h1; exact h1
    have hE1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hInv : Real.exp (-1 : ℝ) ≤ (2 : ℝ) ^ (-1 : Int) := by
      rw [Real.exp_neg]
      have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hE1
      norm_num at h1 ⊢; linarith
    exact (Real.exp_le_exp.mpr hLe).trans hInv
  have hErrSt : |(numerical32 (stepSize32 b) : ℝ) - Real.exp (numerical32 b : ℝ)| ≤
      1 / 1000000 := by
    have h1 := hSt.2.2.trans (mul_le_mul_of_nonneg_left hUlp (by norm_num))
    have hC : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-24 : Int) ≤ 1 / 1000000 := by
      norm_num
    linarith [h1, hC]
  have hInit := abs_le.mp r2a2BetaBiasInit_exp_close.2
  have hdLoR : (-4 / 5 : ℝ) ≤ (dLo : ℝ) := by
    have h1 := (Rat.cast_le (K := ℝ)).mpr hdLo; norm_num at h1; linarith
  have hdHiR : (dHi : ℝ) ≤ 4 / 5 := by
    have h1 := (Rat.cast_le (K := ℝ)).mpr hdHi; norm_num at h1; exact h1
  have hLoLeHi : (dLo : ℝ) ≤ (dHi : ℝ) := by
    have : dLo ≤ dHi := by linarith
    exact_mod_cast this
  have hS1 := (exp_shift_bounds hdLoR (by linarith)).1
  have hS2 := (exp_shift_bounds (by linarith) hdHiR).2
  have hExpLo : Real.exp (numerical32 r2a2BetaBiasInitConst : ℝ) * Real.exp (dLo : ℝ) ≤
      Real.exp (numerical32 b : ℝ) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by exact_mod_cast hBLo)
  have hExpHi : Real.exp (numerical32 b : ℝ) ≤
      Real.exp (numerical32 r2a2BetaBiasInitConst : ℝ) * Real.exp (dHi : ℝ) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by exact_mod_cast hBHi)
  have hErrA := abs_le.mp hErrSt
  have hP1 : (0 : ℝ) ≤ (1 + (dLo : ℝ) / 4) ^ 4 := pow_nonneg (by linarith) 4
  have hP2 : ((1 - (dHi : ℝ) / 4)⁻¹) ^ 4 ≤ 4 := by
    have hD : (4 / 5 : ℝ) ≤ 1 - (dHi : ℝ) / 4 := by linarith
    have hI : (1 - (dHi : ℝ) / 4)⁻¹ ≤ 5 / 4 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    calc ((1 - (dHi : ℝ) / 4)⁻¹) ^ 4 ≤ (5 / 4 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hI 4
      _ ≤ 4 := by norm_num
  have hP1Le : (1 + (dLo : ℝ) / 4) ^ 4 ≤ 4 := by
    have h1 : 1 + (dLo : ℝ) / 4 ≤ 6 / 5 := by linarith
    have h0 : 0 ≤ 1 + (dLo : ℝ) / 4 := by linarith
    calc (1 + (dLo : ℝ) / 4) ^ 4 ≤ (6 / 5 : ℝ) ^ 4 := pow_le_pow_left₀ h0 h1 4
      _ ≤ 4 := by norm_num
  refine ⟨hSt.1, ?_, ?_⟩
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 : ((1 : ℝ) / 16 - 1 / 1000000) * (1 + (dLo : ℝ) / 4) ^ 4 ≤
        Real.exp (numerical32 r2a2BetaBiasInitConst : ℝ) * Real.exp (dLo : ℝ) :=
      mul_le_mul (by linarith [hInit.1]) hS1 hP1 (Real.exp_pos _).le
    nlinarith [hErrA.1, hExpLo, h1, hP1Le]
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 : Real.exp (numerical32 r2a2BetaBiasInitConst : ℝ) * Real.exp (dHi : ℝ) ≤
        ((1 : ℝ) / 16 + 1 / 1000000) * ((1 - (dHi : ℝ) / 4)⁻¹) ^ 4 :=
      mul_le_mul (by linarith [hInit.2]) hS2 (Real.exp_pos _).le (by norm_num)
    nlinarith [hErrA.2, hExpHi, h1, hP2]

def memBetaUpper32 : Binary32 := ⟨0xc0800000⟩

set_option maxRecDepth 16384 in
theorem stepSize32_mem_le_two_hundredths_ext (w : WireInterface) (b : Binary32) (hb : b.Finite)
    (hLo : -16 ≤ numerical32 b) (hHi : numerical32 b ≤ -392 / 100) :
    (stepSize32 b).Finite ∧ 0 < numerical32 (stepSize32 b) ∧
    numerical32 (stepSize32 b) ≤ 2 / 100 := by
  have hM4F : memBetaUpper32.Finite := by decide
  have hM4Val : numerical32 memBetaUpper32 = -4 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-21 : Int) = -4; norm_num
  have hExpM4 := PortableExpError.exp_error memBetaUpper32 hM4F (by decide)
  have hExpVal : (Portable.exp memBetaUpper32).less ⟨0x3c968000⟩ = true := by decide
  have hB32F : (⟨0x3c968000⟩ : Binary32).Finite := by decide
  have hB32V : numerical32 (⟨0x3c968000⟩ : Binary32) = 301 / 16384 := by
    change (1 : ℚ) * 9863168 * (2 : ℚ) ^ (-29 : Int) = 301 / 16384; norm_num
  rw [numerical32_less _ _ hExpM4.1 hB32F, hB32V, decide_eq_true_eq] at hExpVal
  have hExpM4Le : Real.exp (-4 : ℝ) ≤ 184 / 10000 := by
    have hE := abs_le.mp hExpM4.2.1; rw [hM4Val] at hE
    have hU : ulp Format.binary32 (Real.exp (-4 : ℝ)) ≤ (2 : ℝ) ^ (-24 : Int) := by
      refine ulp32_le_m24 ?_; rw [abs_of_pos (Real.exp_pos _)]
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : (16 : ℝ) ≤ Real.exp 4 := by
        have : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [← this]; calc (16 : ℝ) = 2 ^ 4 := by norm_num
          _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
      rw [Real.exp_neg]; have := inv_anti₀ (by norm_num : (0 : ℝ) < 16) h4
      norm_num at this ⊢; linarith
    have hV : (numerical32 (Portable.exp memBetaUpper32) : ℝ) < 301 / 16384 := by
      have h1 := (Rat.cast_lt (K := ℝ)).mpr hExpVal; norm_num at h1; exact h1
    have hU2 : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) * ulp Format.binary32 (Real.exp (-4 : ℝ)) ≤
        1 / 1000000 := by
      have h1 := mul_le_mul_of_nonneg_left hU
        (by norm_num : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-15 : Int))
      norm_num at h1; linarith
    push_cast at hE; linarith [hE.1, hV, hU2]
  have hExp8 : Real.exp (8 / 100 : ℝ) ≤ 1085 / 1000 := by
    have h1 := (exp_shift_bounds (y := (8 / 100 : ℝ)) (by norm_num) (by norm_num)).2
    linarith [h1.trans (by norm_num : ((1 - (8 / 100 : ℝ) / 4)⁻¹) ^ 4 ≤ 1085 / 1000)]
  have hExp392 : Real.exp (-392 / 100 : ℝ) ≤ 1997 / 100000 := by
    have hSp : Real.exp (-392 / 100 : ℝ) = Real.exp (-4 : ℝ) * Real.exp (8 / 100 : ℝ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hSp]; nlinarith [Real.exp_pos (-4 : ℝ), Real.exp_pos (8 / 100 : ℝ)]
  have hMax : (-392 / 100 : ℚ) ≤
      numerical32 ((Acorn.R2A2Cap.Config.forWire w).betaMaxOf .linear) := by
    rw [forWire_betaMaxOf_linear]
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    refine le_of_lt (Real.exp_lt_exp.mp ?_)
    have hE := (abs_le.mp etaLin_ln_spec.2.2.2.2.2.2).1
    have hEta : (1 / 10 : ℝ) ≤ (numerical32 defaultEtaLin : ℝ) := by
      have hQ : (1 / 10 : ℚ) ≤ numerical32 defaultEtaLin := by
        rw [AcornVerif.Intent.R2A2CapImplementation.Internal.defaultEtaLin_val]; norm_num
      have h1 := (Rat.cast_le (K := ℝ)).mpr hQ; norm_num at h1; exact h1
    linarith [hExp392, hE, hEta]
  have hSt := stepSize32_exp_error w .linear b hb
    (by rw [forWire_betaMin, defaultBetaMin_val]; exact hLo) (hHi.trans hMax)
  refine ⟨hSt.1, hSt.2.1, ?_⟩
  apply (Rat.cast_le (K := ℝ)).mp; push_cast
  have hMono : Real.exp (numerical32 b : ℝ) ≤ Real.exp (-392 / 100 : ℝ) :=
    Real.exp_le_exp.mpr (by exact_mod_cast hHi)
  have hU : ulp Format.binary32 (Real.exp (numerical32 b : ℝ)) ≤ (2 : ℝ) ^ (-24 : Int) :=
    ulp32_le_m24 (by rw [abs_of_pos (Real.exp_pos _)]; norm_num; linarith)
  have hE := (abs_le.mp hSt.2.2).2
  have hU2 : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
      ulp Format.binary32 (Real.exp (numerical32 b : ℝ)) ≤ 1 / 1000000 := by
    have h1 := mul_le_mul_of_nonneg_left hU
      (by norm_num : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-15 : Int))
    norm_num at h1; linarith
  linarith [hE, hMono, hExp392, hU2]

end AcornVerif.V2.CsluZeroObs
