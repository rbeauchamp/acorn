module

public import AcornVerif.V2.CsluZeroObsPart1a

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
        have : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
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

theorem r2a2BiasScalarStep_rewNorm_from_one (rew : Binary32)
    (hRew : rew = .zero ∨ rew = Binary32.one ∨ rew = Binary32.one.negate) :
    let rewAdm := admit32 rew
    let ar := abs32 rewAdm
    (if ar == .zero then (Binary32.one, Binary32.zero)
     else
       let sigmaR' := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV
         Binary32.one ar
       (sigmaR', maxEmaNorm defaultR2A2CapOps defaultNormMin rewAdm sigmaR')) =
      (Binary32.one, rew) := by
  rcases hRew with rfl | rfl | rfl <;> decide

theorem r2a2BiasScalarStep_zero_eq_one (wOld bOld hOld vOld rew qAct qPrev : Binary32)
    (hRew : rew = Binary32.one ∨ rew = Binary32.one.negate) :
    r2a2BiasScalarStep .zero wOld bOld hOld vOld rew qAct qPrev =
      r2a2BiasScalarStep Binary32.one wOld bOld hOld vOld rew qAct qPrev := by
  have hRn :
      (let rewAdm := admit32 rew; let ar := abs32 rewAdm
       if ar == .zero then (Binary32.zero, Binary32.zero)
       else
         let sigmaR' := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV
           .zero ar
         (sigmaR', maxEmaNorm defaultR2A2CapOps defaultNormMin rewAdm sigmaR')) =
      (Binary32.one, rew) := by rcases hRew with rfl | rfl <;> decide
  unfold r2a2BiasScalarStep; dsimp only
  rw [hRn, r2a2BiasScalarStep_rewNorm_from_one rew (Or.inr hRew)]

theorem maxEmaUpdate_r2a2OpsFor_eq (cfg : Acorn.Cslu.Config) (lv omlv vOld mag : Binary32) :
    maxEmaUpdate (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) lv omlv vOld mag =
      maxEmaUpdate defaultR2A2CapOps lv omlv vOld mag := by
  unfold maxEmaUpdate admitOp Acorn.Cslu.r2a2OpsFor defaultR2A2CapOps Acorn.Cslu.defaultCsluOps
  rfl

theorem maxEmaNorm_r2a2OpsFor_eq (cfg : Acorn.Cslu.Config) (nm g vNew : Binary32) :
    maxEmaNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) nm g vNew =
      maxEmaNorm defaultR2A2CapOps nm g vNew := by
  unfold maxEmaNorm admitOp Acorn.Cslu.r2a2OpsFor defaultR2A2CapOps Acorn.Cslu.defaultCsluOps
  rfl

theorem admitOp_r2a2OpsFor (cfg : Acorn.Cslu.Config) (x : Binary32) :
    admitOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) x = admit32 x := rfl

theorem stepSizeOp_r2a2OpsFor (cfg : Acorn.Cslu.Config) (b : Binary32) :
    stepSizeOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) b = stepSize32 b := rfl

theorem updateBetaOp_r2a2OpsFor (cfg : Acorn.Cslu.Config) (bcfg : Acorn.R2A2Cap.Config)
    (blk : Block) (b db : Binary32) :
    updateBetaOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) bcfg blk b db =
      updateBeta32 bcfg blk b db := rfl

theorem computeDb_r2a2OpsFor (cfg : Acorn.Cslu.Config) (bcfg : Acorn.R2A2Cap.Config)
    (td xi hi vOld : Binary32) :
    computeDb (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) bcfg td xi hi vOld =
      computeDb defaultR2A2CapOps bcfg td xi hi vOld := by
  unfold computeDb maxEmaUpdate maxEmaNorm admitOp Acorn.Cslu.r2a2OpsFor defaultR2A2CapOps
    Acorn.Cslu.defaultCsluOps
  rfl

theorem csluForWire_baseCfg (w : WireInterface) :
    (Acorn.Cslu.Config.forWire w).baseCfg = Acorn.R2A2Cap.Config.forWire w := rfl

theorem csluForWire_lambdaV (w : WireInterface) :
    (Acorn.Cslu.Config.forWire w).baseCfg.lambdaV = defaultLambdaV := rfl

theorem csluForWire_oneMinusLambdaV (w : WireInterface) :
    (Acorn.Cslu.Config.forWire w).baseCfg.oneMinusLambdaV = defaultOneMinusLambdaV := rfl

theorem csluForWire_normMin (w : WireInterface) :
    (Acorn.Cslu.Config.forWire w).baseCfg.normMin = defaultNormMin := rfl

theorem r2a2BiasScalarStep_rewNorm_from_zero (rew : Binary32)
    (hRew : rew = Binary32.one ∨ rew = Binary32.one.negate) :
    let rewAdm := admit32 rew
    let ar := abs32 rewAdm
    (if ar == .zero then (Binary32.zero, Binary32.zero)
     else
       let sigmaR' := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV
         .zero ar
       (sigmaR', maxEmaNorm defaultR2A2CapOps defaultNormMin rewAdm sigmaR')) =
      (Binary32.one, rew) := by
  rcases hRew with rfl | rfl <;> decide

theorem applyRewNorm_from_one (w : WireInterface) (rew : Binary32)
    (hRew : rew = .zero ∨ rew = Binary32.one ∨ rew = Binary32.one.negate) :
    applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
      (Acorn.Cslu.Config.forWire w).baseCfg Binary32.one
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps rew) = (Binary32.one, rew) := by
  unfold applyRewNorm; dsimp only
  rw [admitCsluOp_default, csluForWire_lambdaV, csluForWire_oneMinusLambdaV, csluForWire_normMin,
    maxEmaUpdate_r2a2OpsFor_eq, maxEmaNorm_r2a2OpsFor_eq]
  exact r2a2BiasScalarStep_rewNorm_from_one rew hRew

theorem applyRewNorm_from_zero (w : WireInterface) (rew : Binary32)
    (hRew : rew = Binary32.one ∨ rew = Binary32.one.negate) :
    applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
      (Acorn.Cslu.Config.forWire w).baseCfg .zero
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps rew) = (Binary32.one, rew) := by
  unfold applyRewNorm; dsimp only
  rw [admitCsluOp_default, csluForWire_lambdaV, csluForWire_oneMinusLambdaV, csluForWire_normMin,
    maxEmaUpdate_r2a2OpsFor_eq, maxEmaNorm_r2a2OpsFor_eq]
  exact r2a2BiasScalarStep_rewNorm_from_zero rew hRew

theorem r2a2BiasScalarStep_h0_dB_zero (td vOld : Binary32)
    (hTdF : td.Finite) (hTdB : |numerical32 td| ≤ 25) :
    let g := admit32 ((td.mul Binary32.one).mul .zero)
    let vNew := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV vOld (abs32 g)
    let u := maxEmaNorm defaultR2A2CapOps defaultNormMin g vNew
    let lin := admit32 (defaultMetaStep.mul u)
    let dB := admit32 (lin.sub (admit32 (defaultItoKappa.mul (lin.mul lin))))
    numerical32 dB = 0 := by
  dsimp only
  set g := admit32 ((td.mul Binary32.one).mul .zero)
  set vNew := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV vOld (abs32 g)
  set u := maxEmaNorm defaultR2A2CapOps defaultNormMin g vNew
  set lin := admit32 (defaultMetaStep.mul u)
  set dB := admit32 (lin.sub (admit32 (defaultItoKappa.mul (lin.mul lin))))
  have hMul1 : (td.mul Binary32.one).Finite := (binary32_rounded_mul td Binary32.one hTdF
    one32_finite (by rw [one32_val, mul_one]; exact hTdB.trans (by norm_num))).1
  have hGIs0 : IsZero32 g := isZero32_admit32 (mul32_zero_right_isZero hMul1 isZero32_zero)
  have hU0 : numerical32 u = 0 := by
    rcases isZero32_cases hGIs0 with h | h <;>
      (unfold u maxEmaNorm; rw [h]; split
       · exact zero32_val
       · rename_i hNLt
         have hDenF : vNew.Finite := (maxEmaUpdate_props _ _ _ _).1
         have hDenPos : 0 < numerical32 vNew := by
           have hF : vNew.less defaultNormMin = false := Bool.eq_false_iff.mpr hNLt
           rw [numerical32_less _ _ hDenF (by decide), decide_eq_false_iff_not] at hF
           have hNmPos : 0 < numerical32 defaultNormMin := by
             have hLt : Binary32.zero.less defaultNormMin = true := by decide
             rw [numerical32_less .zero defaultNormMin zero32_finite (by decide),
               decide_eq_true_eq, zero32_val] at hLt
             exact hLt
           linarith only [hF, hNmPos]
         have hDivF : (Binary32.zero.div vNew).Finite ∧
             (Binary32.mk 0x80000000 |>.div vNew).Finite :=
           ⟨b32_div_finite .zero vNew zero32_finite hDenF (ne_of_gt hDenPos)
              (by rw [zero32_val, zero_div, abs_zero]; norm_num),
            b32_div_finite ⟨0x80000000⟩ vNew (by decide) hDenF (ne_of_gt hDenPos)
              (by rw [show numerical32 ⟨0x80000000⟩ = 0 by decide, zero_div, abs_zero]
                  norm_num)⟩
         change numerical32 ((admit32 _).saturate Binary32.one.negate Binary32.one) = 0
         rw [saturate32_val Binary32.one.negate Binary32.one (admit32 _)
           negOne32_finite one32_finite (by rw [negOne32_val, one32_val]; norm_num)
           (admit32_finite _), negOne32_val, one32_val]
         first
         | (rw [admit32_of_finite _ hDivF.1]
            have hR := binary32_div_roundNearestEven .zero vNew zero32_finite hDenF
              (ne_of_gt hDenPos) hDivF.1
            rw [zero32_val, Rat.cast_zero, zero_div, roundNearestEven_zero] at hR
            have hEq0 : numerical32 (Binary32.zero.div vNew) = 0 := by exact_mod_cast hR
            rw [hEq0]; norm_num)
         | (rw [admit32_of_finite _ hDivF.2]
            have hR := binary32_div_roundNearestEven ⟨0x80000000⟩ vNew (by decide) hDenF
              (ne_of_gt hDenPos) hDivF.2
            rw [show numerical32 ⟨0x80000000⟩ = 0 by decide, Rat.cast_zero, zero_div,
              roundNearestEven_zero] at hR
            have hEq0 : numerical32 ((⟨0x80000000⟩ : Binary32).div vNew) = 0 := by
              exact_mod_cast hR
            rw [hEq0]; norm_num))
  have hUIs0 : IsZero32 u := ⟨(maxEmaNorm_props _ g vNew).1, hU0⟩
  have hLinIs0 : IsZero32 lin := isZero32_admit32 (mul32_zero_right_isZero (by decide) hUIs0)
  have hSqIs0 : IsZero32 (lin.mul lin) := mul32_zero_right_isZero hLinIs0.1 hLinIs0
  have hItoIs0 : IsZero32 (admit32 (defaultItoKappa.mul (lin.mul lin))) :=
    isZero32_admit32 (mul32_zero_right_isZero (by decide) hSqIs0)
  set ito := admit32 (defaultItoKappa.mul (lin.mul lin))
  have hSubF2 := b32_sub_finite lin ito hLinIs0.1 hItoIs0.1
    (by rw [hLinIs0.2, hItoIs0.2]; norm_num)
  have hR := binary32_sub_roundNearestEven lin ito hLinIs0.1 hItoIs0.1 hSubF2
  rw [hLinIs0.2, hItoIs0.2, Rat.cast_zero, sub_self, roundNearestEven_zero] at hR
  dsimp only [dB]; rw [admit32_of_finite _ hSubF2]; exact_mod_cast hR

theorem r2a2BiasScalarStep_dB_tight (u : Binary32) (hUF : u.Finite)
    (hUAbs : |numerical32 u| ≤ 1)
    (hLinF : (defaultMetaStep.mul u).Finite)
    (hSqF : ((defaultMetaStep.mul u).mul (defaultMetaStep.mul u)).Finite)
    (hItoF : (defaultItoKappa.mul ((defaultMetaStep.mul u).mul (defaultMetaStep.mul u))).Finite)
    (hSubF : ((defaultMetaStep.mul u).sub
      (defaultItoKappa.mul ((defaultMetaStep.mul u).mul (defaultMetaStep.mul u)))).Finite) :
    |numerical32 ((defaultMetaStep.mul u).sub
      (defaultItoKappa.mul ((defaultMetaStep.mul u).mul
        (defaultMetaStep.mul u))))| ≤ 9 / 100 ∧
    numerical32 ((defaultMetaStep.mul u).sub
      (defaultItoKappa.mul ((defaultMetaStep.mul u).mul
        (defaultMetaStep.mul u)))) ≤ 801 / 10000 := by
  have hLinR := binary32_mul_relative defaultMetaStep u (by decide) hUF hLinF
  have hMsV : numerical32 defaultMetaStep = 5368709 / 67108864 := by
    change (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-27 : Int) = 5368709 / 67108864; norm_num
  have hLinAbs : |numerical32 (defaultMetaStep.mul u)| ≤ 8001 / 100000 := by
    have hE := abs_le.mp hLinR; rw [hMsV] at hE
    have hP : |(5368709 / 67108864 : ℚ) * numerical32 u| ≤ 5368709 / 67108864 := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]; nlinarith only [hUAbs]
    have hP' := abs_le.mp hP
    have hC : (1 : ℚ) / 2 ^ 24 * (5368709 / 67108864) + 1 / 2 ^ 150 ≤ 1 / 1000000 := by norm_num
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hP, hP'.1, hP'.2, hC]
  have hSq := binary32_mul_relative (defaultMetaStep.mul u) (defaultMetaStep.mul u) hLinF hLinF hSqF
  have hSqNn : 0 ≤ numerical32 ((defaultMetaStep.mul u).mul (defaultMetaStep.mul u)) := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero, binary32_mul_roundNearestEven _ _ hLinF hLinF hSqF]
    exact roundNearestEven_nonneg Format.binary32 (mul_self_nonneg _)
  have hSqAbs :
      |numerical32 ((defaultMetaStep.mul u).mul (defaultMetaStep.mul u))| ≤ 7 / 1000 := by
    have hE := abs_le.mp hSq
    have hP : |numerical32 (defaultMetaStep.mul u) * numerical32 (defaultMetaStep.mul u)| ≤
        (8001 / 100000) ^ 2 := by
      rw [abs_mul]; nlinarith only [hLinAbs, abs_nonneg (numerical32 (defaultMetaStep.mul u))]
    have hP' := abs_le.mp hP
    have hC : (1 : ℚ) / 2 ^ 24 * (8001 / 100000) ^ 2 + 1 / 2 ^ 150 ≤ 1 / 1000000 := by norm_num
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hP, hP'.1, hP'.2, hC]
  have hKapV : numerical32 defaultItoKappa = 1 / 2 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) = 1 / 2; norm_num
  have hItoR := binary32_mul_relative defaultItoKappa
    ((defaultMetaStep.mul u).mul (defaultMetaStep.mul u)) (by decide) hSqF hItoF
  have hItoNn : 0 ≤ numerical32 (defaultItoKappa.mul
      ((defaultMetaStep.mul u).mul (defaultMetaStep.mul u))) := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero, binary32_mul_roundNearestEven _ _ (by decide) hSqF hItoF, hKapV]
    exact roundNearestEven_nonneg Format.binary32
      (mul_nonneg (by norm_num) (by exact_mod_cast hSqNn))
  have hItoAbs : |numerical32 (defaultItoKappa.mul
      ((defaultMetaStep.mul u).mul (defaultMetaStep.mul u)))| ≤ 4 / 1000 := by
    have hE := abs_le.mp hItoR; rw [hKapV] at hE
    have hP : |(1 / 2 : ℚ) *
        numerical32 ((defaultMetaStep.mul u).mul (defaultMetaStep.mul u))| ≤ 7 / 2000 := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith only [hSqAbs]
    have hP' := abs_le.mp hP
    have hC : (1 : ℚ) / 2 ^ 24 * (7 / 2000) + 1 / 2 ^ 150 ≤ 1 / 1000000 := by norm_num
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hP, hP'.1, hP'.2, hC]
  have hSub := binary32_sub_relative (defaultMetaStep.mul u)
    (defaultItoKappa.mul ((defaultMetaStep.mul u).mul (defaultMetaStep.mul u)))
    hLinF hItoF hSubF
  have hE := abs_le.mp hSub; have h1 := abs_le.mp hLinAbs; have h2 := abs_le.mp hItoAbs
  have hB : |numerical32 (defaultMetaStep.mul u) -
      numerical32 (defaultItoKappa.mul ((defaultMetaStep.mul u).mul (defaultMetaStep.mul u)))| ≤
      85 / 1000 := by rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have hB' := abs_le.mp hB
  have hC : (1 : ℚ) / 2 ^ 24 * (85 / 1000) + 1 / 2 ^ 150 ≤ 1 / 1000000 := by norm_num
  exact ⟨by rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hB, hB'.1, hB'.2, hC],
    by linarith only [hE.2, h1.2, hItoNn, hB, hC]⟩

def biasNeg253Upper32 : Binary32 := ⟨0xc021c000⟩

set_option maxRecDepth 16384 in
theorem stepSize32_le_etaBias_of_le_neg253 (w : WireInterface) (b : Binary32)
    (hb : b.Finite) (hLo : -16 ≤ numerical32 b) (hHi : numerical32 b ≤ -253 / 100) :
    defaultEtaBias.less (stepSize32 b) = false := by
  have hMax : (-253 / 100 : ℚ) ≤
      numerical32 ((Acorn.R2A2Cap.Config.forWire w).betaMaxOf .bias) := by
    rw [forWire_betaMaxOf_bias, r2a2_ln_biasMax]
    change (-253 / 100 : ℚ) ≤ (-1 : ℚ) * 10593674 * (2 : ℚ) ^ (-22 : Int); norm_num
  have hSt := stepSize32_exp_error w .bias b hb
    (by rw [forWire_betaMin, defaultBetaMin_val]; exact hLo)
    (hHi.trans hMax)
  have hCF : biasNeg253Upper32.Finite := by decide
  have hCVal : numerical32 biasNeg253Upper32 = -647 / 256 := by
    change (-1 : ℚ) * 10600448 * (2 : ℚ) ^ (-22 : Int) = -647 / 256; norm_num
  have hExpC := PortableExpError.exp_error biasNeg253Upper32 hCF (by decide)
  have hExpVal : (Portable.exp biasNeg253Upper32).less ⟨0x3da3a000⟩ = true := by decide
  have hB32F : (⟨0x3da3a000⟩ : Binary32).Finite := by decide
  have hB32V : numerical32 (⟨0x3da3a000⟩ : Binary32) = 1309 / 16384 := by
    change (1 : ℚ) * 10723328 * (2 : ℚ) ^ (-27 : Int) = 1309 / 16384; norm_num
  rw [numerical32_less _ _ hExpC.1 hB32F, hB32V, decide_eq_true_eq] at hExpVal
  have hExpCLe : Real.exp (-647 / 256 : ℝ) ≤ 799 / 10000 := by
    have hE := abs_le.mp hExpC.2.1
    rw [hCVal] at hE
    have hU : ulp Format.binary32 (Real.exp (-647 / 256 : ℝ)) ≤ (2 : ℝ) ^ (-24 : Int) := by
      refine ulp32_le_m24 ?_
      rw [abs_of_pos (Real.exp_pos _)]
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : Real.exp (1 : ℝ) ≤ Real.exp (647 / 256 : ℝ) :=
        Real.exp_le_exp.mpr (by norm_num)
      have h3 : (2 : ℝ) ≤ Real.exp (647 / 256 : ℝ) := h1.trans h2
      have hNeg : Real.exp (-647 / 256 : ℝ) = (Real.exp (647 / 256 : ℝ))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hNeg]
      have h4 := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h3
      norm_num at h4 ⊢; linarith only [h4]
    have hV : (numerical32 (Portable.exp biasNeg253Upper32) : ℝ) < 1309 / 16384 := by
      have h1 := (Rat.cast_lt (K := ℝ)).mpr hExpVal; norm_num at h1; exact h1
    have hU2 : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
        ulp Format.binary32 (Real.exp (-647 / 256 : ℝ)) ≤ 1 / 1000000 := by
      have h1 := mul_le_mul_of_nonneg_left hU
        (by norm_num : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-15 : Int))
      norm_num at h1; linarith only [h1]
    push_cast at hE
    linarith only [hE.1, hV, hU2]
  have hLe7995 : numerical32 (stepSize32 b) ≤ 7995 / 100000 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have hBLeC : (numerical32 b : ℝ) ≤ -647 / 256 := by
      have h1 : numerical32 b ≤ -647 / 256 := by linarith only [hHi]
      have h2 := (Rat.cast_le (K := ℝ)).mpr h1; push_cast at h2; exact h2
    have hMono : Real.exp (numerical32 b : ℝ) ≤ Real.exp (-647 / 256 : ℝ) :=
      Real.exp_le_exp.mpr hBLeC
    have hU : ulp Format.binary32 (Real.exp (numerical32 b : ℝ)) ≤ (2 : ℝ) ^ (-24 : Int) :=
      ulp32_le_m24 (by rw [abs_of_pos (Real.exp_pos _)]; norm_num; linarith only [hMono, hExpCLe])
    have hE := (abs_le.mp hSt.2.2).2
    have hU2 : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) *
        ulp Format.binary32 (Real.exp (numerical32 b : ℝ)) ≤ 1 / 1000000 := by
      have h1 := mul_le_mul_of_nonneg_left hU
        (by norm_num : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-15 : Int))
      norm_num at h1; linarith only [h1]
    linarith only [hE, hMono, hExpCLe, hU2]
  rw [numerical32_less _ _ (by decide) hSt.1, defaultEtaBias_val, decide_eq_false_iff_not]
  linarith only [hLe7995]

end AcornVerif.V2.CsluZeroObs
