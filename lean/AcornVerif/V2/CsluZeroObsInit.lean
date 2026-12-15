module

public import AcornVerif.V2.CsluBridgePart1a2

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

def csluBetaMemInitConst : Binary32 :=
  updateBeta32 (Config.forWire binaryProbeWireInterface) .linear
    (Portable.ln Acorn.Cslu.defaultAlphaInitMem) .zero


theorem csluBetaMemInitConst_spec :
    csluBetaMemInitConst.Finite ∧
    -5 ≤ numerical32 csluBetaMemInitConst ∧
    numerical32 csluBetaMemInitConst ≤ -48 / 10 := by
  have hAlphaF : Acorn.Cslu.defaultAlphaInitMem.Finite := by decide
  have hAlphaV : numerical32 Acorn.Cslu.defaultAlphaInitMem = 1 / 128 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-30 : Int) = 1 / 128; norm_num
  have hAlphaPos : (0 : ℚ) < numerical32 Acorn.Cslu.defaultAlphaInitMem := by
    rw [hAlphaV]; norm_num
  have hLn := PortableLnError.ln_error Acorn.Cslu.defaultAlphaInitMem hAlphaF hAlphaPos
  have hLogEq : Real.log (numerical32 Acorn.Cslu.defaultAlphaInitMem : ℝ) = -(7 * Real.log 2) := by
    rw [hAlphaV]
    push_cast
    rw [show (1 / 128 : ℝ) = ((2 : ℝ) ^ (7 : Nat))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num
  have hLog2 := PortableExpError.log2_bounds
  have hLogLo : (-486 / 100 : ℝ) < Real.log (numerical32 Acorn.Cslu.defaultAlphaInitMem : ℝ) := by
    rw [hLogEq]; linarith only [hLog2.2]
  have hLogHi : Real.log (numerical32 Acorn.Cslu.defaultAlphaInitMem : ℝ) < -484 / 100 := by
    rw [hLogEq]; linarith only [hLog2.1]
  have hUlp : ulp Format.binary32
      (Real.log (numerical32 Acorn.Cslu.defaultAlphaInitMem : ℝ)) ≤ (2 : ℝ) ^ (-20 : Int) := by
    refine ulp32_le_of_abs_le_zpow (k := 3) (by omega) ?_
    rw [show (2 : ℝ) ^ (3 : Int) = 8 by norm_num, abs_le]
    exact ⟨by linarith only [hLogLo], by linarith only [hLogHi]⟩
  have hLnErr : |(numerical32 (Portable.ln Acorn.Cslu.defaultAlphaInitMem) : ℝ) -
      Real.log (numerical32 Acorn.Cslu.defaultAlphaInitMem : ℝ)| ≤ 1 / 1000000 := by
    have hC : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) ≤ 1 := by norm_num
    have hU := ulp_pos Format.binary32
      (Real.log (numerical32 Acorn.Cslu.defaultAlphaInitMem : ℝ))
    have h20 : (2 : ℝ) ^ (-20 : Int) ≤ 1 / 1000000 := by norm_num
    exact hLn.2.1.trans ((mul_le_mul_of_nonneg_right hC hU.le).trans (by
      simpa using hUlp.trans h20))
  have hLnB : -5 ≤ numerical32 (Portable.ln Acorn.Cslu.defaultAlphaInitMem) ∧
      numerical32 (Portable.ln Acorn.Cslu.defaultAlphaInitMem) ≤ -48 / 10 := by
    have hE := abs_le.mp hLnErr
    constructor <;> apply (Rat.cast_le (K := ℝ)).mp <;> push_cast <;>
      linarith only [hLogLo, hLogHi, hE.1, hE.2]
  have hAdd0 := binary32_rounded_add (Portable.ln Acorn.Cslu.defaultAlphaInitMem) .zero
    hLn.1 (by decide) (by
      rw [zero32_val, add_zero, abs_le]; constructor <;> linarith only [hLnB.1, hLnB.2])
  have hAdd0Val : numerical32 ((Portable.ln Acorn.Cslu.defaultAlphaInitMem).add .zero) =
      numerical32 (Portable.ln Acorn.Cslu.defaultAlphaInitMem) := by
    have h1 := binary32_add_roundNearestEven (Portable.ln Acorn.Cslu.defaultAlphaInitMem) .zero
      hLn.1 (by decide) hAdd0.1
    rw [zero32_val, Rat.cast_zero, add_zero, roundNearestEven_exact32 _ hLn.1] at h1
    exact Rat.cast_injective h1
  have hEq : csluBetaMemInitConst =
      ((Portable.ln Acorn.Cslu.defaultAlphaInitMem).add .zero).saturate
        defaultBetaMin (Portable.ln defaultEtaLin) := by
    unfold csluBetaMemInitConst updateBeta32
    rw [forWire_betaMin, forWire_betaMaxOf_linear,
      admit32_of_finite _ hLn.1, admit32_of_finite _ (by decide : (Binary32.zero).Finite)]
  have hSat := saturate32_exact defaultBetaMin (Portable.ln defaultEtaLin)
    ((Portable.ln Acorn.Cslu.defaultAlphaInitMem).add .zero)
    (by decide) etaLin_ln_spec.1 (by rw [defaultBetaMin_val]; linarith only [etaLin_ln_spec.2.2.1])
  rw [hEq]
  have hSatEq : ((Portable.ln Acorn.Cslu.defaultAlphaInitMem).add .zero).saturate
      defaultBetaMin (Portable.ln defaultEtaLin) =
      (Portable.ln Acorn.Cslu.defaultAlphaInitMem).add .zero :=
    hSat.2.2.2.2.2.2.2 hAdd0.1
      (by rw [defaultBetaMin_val, hAdd0Val]; linarith only [hLnB.1])
      (by rw [hAdd0Val]; linarith only [hLnB.2, etaLin_ln_spec.2.2.1])
  rw [hSatEq]
  exact ⟨hAdd0.1, by rw [hAdd0Val]; exact hLnB.1, by rw [hAdd0Val]; exact hLnB.2⟩


def InitWMem2 (w : WireInterface) (_hAct2 : w.iface.maxActions.word.toNat = 2)
    (wMem : Array Binary32) : Prop :=
  ∀ i, i < 16 → i % 2 = 0 →
    (getB32 wMem i).Finite ∧
    (getB32 wMem (16 + i)).Finite ∧
    |numerical32 (getB32 wMem i)| ≤ 885 / 10000 ∧
    |numerical32 (getB32 wMem (16 + i))| ≤ 885 / 10000 ∧
    |numerical32 (getB32 wMem i) + numerical32 (getB32 wMem (16 + i))| ≤ 1 / 100000

theorem initBalancedCol_act2_props (mat : Array Binary32) (col : Nat)
    (hSz : mat.size = 32) (hCol : col < 16) (rng : Rng.Xoshiro256) :
    let out := (Acorn.Cslu.initBalancedCol Acorn.Cslu.defaultCsluOps mat 16 col 2
      Acorn.Cslu.defaultWmScale rng).1
    out.size = 32 ∧
    (∀ idx, idx ≠ col → idx ≠ 16 + col → getB32 out idx = getB32 mat idx) ∧
    (getB32 out col).Finite ∧ (getB32 out (16 + col)).Finite ∧
    |numerical32 (getB32 out col)| ≤ 885 / 10000 ∧
    |numerical32 (getB32 out (16 + col))| ≤ 885 / 10000 ∧
    |numerical32 (getB32 out col) + numerical32 (getB32 out (16 + col))| ≤ 1 / 100000 := by
  have hSc := defaultWmScale_bound
  have hScV : numerical32 Acorn.Cslu.defaultWmScale = 11863283 / 134217728 := by
    change (1 : ℚ) * 11863283 * (2 : ℚ) ^ (-27 : Int) = 11863283 / 134217728; norm_num
  have hSzEq := Acorn.Cslu.initBalancedCol_size Acorn.Cslu.defaultCsluOps mat 16 col 2
    Acorn.Cslu.defaultWmScale rng
  unfold Acorn.Cslu.initBalancedCol foldNat; simp only [foldNatRec]
  set u0 := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultWmScale rng
  set u1 := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultWmScale u0.2
  have hU0 := unifWeight_default_bound Acorn.Cslu.defaultWmScale hSc.1 hSc.2.1
    (by rw [hScV]; norm_num) rng
  have hU1 := unifWeight_default_bound Acorn.Cslu.defaultWmScale hSc.1 hSc.2.1
    (by rw [hScV]; norm_num) u0.2
  have hV0B : |numerical32 u0.1| ≤ 884 / 10000 := hU0.2.trans (by rw [hScV]; norm_num)
  have hV1B : |numerical32 u1.1| ≤ 884 / 10000 := hU1.2.trans (by rw [hScV]; norm_num)
  have hW0F := Conversion.widen_finite u0.1 hU0.1
  have hW1F := Conversion.widen_finite u1.1 hU1.1
  have hW0V := numerical_widen_exact u0.1 hU0.1
  have hW1V := numerical_widen_exact u1.1 hU1.1
  have hS1 := binary64_add_finite_error PortableTrig.zero64 (Conversion.widen u0.1)
    zero64_finite hW0F (by rw [zero64_val, zero_add, hW0V]; linarith only [hV0B])
  have hS1V : numerical64 (PortableTrig.zero64.add (Conversion.widen u0.1)) = numerical32 u0.1 := by
    have h1 := binary64_add_roundNearestEven PortableTrig.zero64 (Conversion.widen u0.1)
      zero64_finite hW0F hS1.1
    rw [zero64_val, Rat.cast_zero, zero_add, roundNearestEven_exact64 _ hW0F, hW0V] at h1
    exact Rat.cast_injective h1
  set s1 := PortableTrig.zero64.add (Conversion.widen u0.1)
  have hS2 := binary64_add_finite_error s1 (Conversion.widen u1.1) hS1.1 hW1F (by
    rw [hS1V, hW1V]; have h0 := abs_le.mp hV0B; have h1 := abs_le.mp hV1B
    rw [abs_le]; constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2])
  set sum64 := s1.add (Conversion.widen u1.1)
  have hS2E : |numerical64 sum64 - (numerical32 u0.1 + numerical32 u1.1)| ≤ 1 / 10 ^ 10 := by
    have hE := hS2.2; rw [hS1V, hW1V] at hE; linarith only [hE]
  have hTwoEq : Binary64.ofUInt64 (max 1 2).toUInt64 = PortableTrig.two64 := by decide
  rw [hTwoEq]
  have hMean := binary64_div_finite_error sum64 PortableTrig.two64 hS2.1 two64_finite
    (by rw [two64_val]; norm_num) (by
    rw [two64_val, abs_div, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)]
    have h1 := abs_le.mp hS2E; have h2 := abs_le.mp hV0B; have h3 := abs_le.mp hV1B
    have hSA : |numerical64 sum64| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    linarith only [hSA])
  set mean64 := sum64.div PortableTrig.two64
  have hMeanE : |numerical64 mean64 - (numerical32 u0.1 + numerical32 u1.1) / 2| ≤
      1 / 10 ^ 9 := by
    have hE := abs_le.mp hMean.2; rw [two64_val] at hE
    have hS := abs_le.mp hS2E
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hS.1, hS.2]
  have hArr1Sz : (setB32 (setB32 mat (0 * 16 + col) u0.1) (1 * 16 + col) u1.1).size = 32 := by
    rw [setB32_size_eq, setB32_size_eq, hSz]
  have hG0 : getB32 (setB32 (setB32 mat (0 * 16 + col) u0.1) (1 * 16 + col) u1.1) col = u0.1 := by
    rw [getB32_setB32_ne _ _ _ _ (by omega), show 0 * 16 + col = col by omega,
      getB32_setB32_eq _ _ _ (by rw [hSz]; omega)]
  have hG1 : getB32 (setB32 (setB32 mat (0 * 16 + col) u0.1) (1 * 16 + col) u1.1) (16 + col) =
      u1.1 := by
    rw [show 1 * 16 + col = 16 + col by omega, getB32_setB32_eq _ _ _ (by
      rw [setB32_size_eq, hSz]; omega)]
  have hSub0 := binary64_sub_finite_error (Conversion.widen u0.1) mean64 hW0F hMean.1 (by
    rw [hW0V]; have h1 := abs_le.mp hMeanE; have h2 := abs_le.mp hV0B; have h3 := abs_le.mp hV1B
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2])
  have hSub1 := binary64_sub_finite_error (Conversion.widen u1.1) mean64 hW1F hMean.1 (by
    rw [hW1V]; have h1 := abs_le.mp hMeanE; have h2 := abs_le.mp hV0B; have h3 := abs_le.mp hV1B
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2])
  have hD0E : |numerical64 ((Conversion.widen u0.1).sub mean64) -
      (numerical32 u0.1 - numerical32 u1.1) / 2| ≤ 1 / 10 ^ 8 := by
    have hE := abs_le.mp hSub0.2; rw [hW0V] at hE
    have hM := abs_le.mp hMeanE
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hM.1, hM.2]
  have hD1E : |numerical64 ((Conversion.widen u1.1).sub mean64) -
      (numerical32 u1.1 - numerical32 u0.1) / 2| ≤ 1 / 10 ^ 8 := by
    have hE := abs_le.mp hSub1.2; rw [hW1V] at hE
    have hM := abs_le.mp hMeanE
    rw [abs_le]; constructor <;> linarith only [hE.1, hE.2, hM.1, hM.2]
  have hQ0 : |numerical64 ((Conversion.widen u0.1).sub mean64)| ≤ 1 := by
    have h1 := abs_le.mp hD0E; have h2 := abs_le.mp hV0B; have h3 := abs_le.mp hV1B
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hQ1 : |numerical64 ((Conversion.widen u1.1).sub mean64)| ≤ 1 := by
    have h1 := abs_le.mp hD1E; have h2 := abs_le.mp hV0B; have h3 := abs_le.mp hV1B
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hN0 := narrow_finite_and_error _ hSub0.1 (B := 1) (by norm_num) (by exact_mod_cast hQ0)
  have hN1 := narrow_finite_and_error _ hSub1.1 (B := 1) (by norm_num) (by exact_mod_cast hQ1)
  have hU0U : ulp Format.binary32 (numerical64 ((Conversion.widen u0.1).sub mean64) : ℝ) ≤
      (2 : ℝ) ^ (-23 : Int) := ulp32_le_m23 (by simpa using cast_abs_le_real hQ0)
  have hU1U : ulp Format.binary32 (numerical64 ((Conversion.widen u1.1).sub mean64) : ℝ) ≤
      (2 : ℝ) ^ (-23 : Int) := ulp32_le_m23 (by simpa using cast_abs_le_real hQ1)
  have hW0Err : |numerical32 (Conversion.narrow ((Conversion.widen u0.1).sub mean64)) -
      (numerical32 u0.1 - numerical32 u1.1) / 2| ≤ 1 / 1000000 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp hN0.2; have h2 := abs_le.mp (cast_abs_le_real hD0E); push_cast at h2
    norm_num at hU0U
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hU0U, h2.1, h2.2]
  have hW1Err : |numerical32 (Conversion.narrow ((Conversion.widen u1.1).sub mean64)) -
      (numerical32 u1.1 - numerical32 u0.1) / 2| ≤ 1 / 1000000 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_le.mp hN1.2; have h2 := abs_le.mp (cast_abs_le_real hD1E); push_cast at h2
    norm_num at hU1U
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hU1U, h2.1, h2.2]
  have hMid0 : getB32 (setB32 (setB32 mat (0 * 16 + col) u0.1) (1 * 16 + col) u1.1)
      (0 * 16 + col) = u0.1 := by simpa using hG0
  have hMid1 : getB32 (setB32 (setB32 (setB32 mat (0 * 16 + col) u0.1) (1 * 16 + col) u1.1)
      (0 * 16 + col) (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow ((Conversion.widen (getB32 (setB32 (setB32 mat (0 * 16 + col) u0.1)
          (1 * 16 + col) u1.1) (0 * 16 + col))).sub mean64))))
      (1 * 16 + col) = u1.1 := by
    rw [getB32_setB32_ne _ _ _ _ (by omega)]; simpa using hG1
  set arr1 := setB32 (setB32 mat (0 * 16 + col) u0.1) (1 * 16 + col) u1.1
  set v0' := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
    (Conversion.narrow ((Conversion.widen (getB32 arr1 (0 * 16 + col))).sub mean64))
  set arr2 := setB32 arr1 (0 * 16 + col) v0'
  set v1' := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
    (Conversion.narrow ((Conversion.widen (getB32 arr2 (1 * 16 + col))).sub mean64))
  set out := setB32 arr2 (1 * 16 + col) v1'
  have hV0'Eq : v0' = Conversion.narrow ((Conversion.widen u0.1).sub mean64) := by
    dsimp only [v0']; rw [hMid0]; exact admit32_of_finite _ hN0.1
  have hV1'Eq : v1' = Conversion.narrow ((Conversion.widen u1.1).sub mean64) := by
    dsimp only [v1']; rw [hMid1]; exact admit32_of_finite _ hN1.1
  have hOut0 : getB32 out col = v0' := by
    dsimp only [out, arr2]
    rw [getB32_setB32_ne _ _ _ _ (by omega), show 0 * 16 + col = col by omega,
      getB32_setB32_eq _ _ _ (by rw [hArr1Sz]; omega)]
  have hOut1 : getB32 out (16 + col) = v1' := by
    dsimp only [out]
    rw [show 1 * 16 + col = 16 + col by omega,
      getB32_setB32_eq _ _ _ (by rw [setB32_size_eq, hArr1Sz]; omega)]
  refine ⟨by dsimp only [out, arr2]; rw [setB32_size_eq, setB32_size_eq, hArr1Sz],
    fun idx hNe0 hNe1 => by
      dsimp only [out, arr2, arr1]
      rw [getB32_setB32_ne _ _ _ _ (by omega), getB32_setB32_ne _ _ _ _ (by omega),
        getB32_setB32_ne _ _ _ _ (by omega), getB32_setB32_ne _ _ _ _ (by omega)],
    by rw [hOut0, hV0'Eq]; exact hN0.1, by rw [hOut1, hV1'Eq]; exact hN1.1, ?_, ?_, ?_⟩
  · rw [hOut0, hV0'Eq]
    have h1 := abs_le.mp hW0Err; have h2 := abs_le.mp hV0B; have h3 := abs_le.mp hV1B
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · rw [hOut1, hV1'Eq]
    have h1 := abs_le.mp hW1Err; have h2 := abs_le.mp hV0B; have h3 := abs_le.mp hV1B
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  · rw [hOut0, hV0'Eq, hOut1, hV1'Eq]
    have h1 := abs_le.mp hW0Err; have h2 := abs_le.mp hW1Err
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

theorem csluInit_wMem_act2 (w : WireInterface) (hAct2 : w.iface.maxActions.word.toNat = 2)
    (seed : UInt64) :
    InitWMem2 w hAct2 (Acorn.Cslu.csluWireFactory.init w seed).memHead.wMem := by
  rw [Acorn.Cslu.csluWireFactory_init_eq]
  unfold Acorn.Cslu.CsluState.initial Acorn.Cslu.CsluState.initialWith Acorn.Cslu.initMemReadout
  dsimp only
  have hCfgM : (Acorn.Cslu.Config.forWire w).memUnits = 16 := rfl
  rw [hAct2, hCfgM]
  unfold foldNat
  have hLoop : ∀ rem start (arr : Array Binary32) (rng : Rng.Xoshiro256),
      start + rem = 16 → arr.size = 32 →
      (∀ i, i < start → i % 2 = 0 →
        (getB32 arr i).Finite ∧ (getB32 arr (16 + i)).Finite ∧
        |numerical32 (getB32 arr i)| ≤ 885 / 10000 ∧
        |numerical32 (getB32 arr (16 + i))| ≤ 885 / 10000 ∧
        |numerical32 (getB32 arr i) + numerical32 (getB32 arr (16 + i))| ≤ 1 / 100000) →
      let out := (foldNatRec rem start (arr, rng) fun (arr, r) i =>
        if i % 2 == 0 then
          Acorn.Cslu.initBalancedCol Acorn.Cslu.defaultCsluOps arr 16 i 2
            Acorn.Cslu.defaultWmScale r
        else (arr, r)).1
      ∀ i, i < 16 → i % 2 = 0 →
        (getB32 out i).Finite ∧ (getB32 out (16 + i)).Finite ∧
        |numerical32 (getB32 out i)| ≤ 885 / 10000 ∧
        |numerical32 (getB32 out (16 + i))| ≤ 885 / 10000 ∧
        |numerical32 (getB32 out i) + numerical32 (getB32 out (16 + i))| ≤ 1 / 100000 := by
    intro rem; induction rem with
    | zero =>
      intro start _ _ hSum _ hPre; dsimp only; intro i hi hEv
      unfold foldNatRec; exact hPre i (by omega) hEv
    | succ rem ih =>
      intro start arr rng hSum hSz hPre; dsimp only; intro i hi hEv
      unfold foldNatRec; dsimp only
      by_cases hS : (start % 2 == 0) = true
      · rw [ite_eq_left hS]
        have hCol := initBalancedCol_act2_props arr start hSz (by omega) rng
        refine ih (start + 1) _ _ (by omega) hCol.1 (fun j hj hJEv => ?_) i hi hEv
        by_cases hEq : j = start
        · subst hEq; exact hCol.2.2
        · rw [hCol.2.1 j hEq (by omega), hCol.2.1 (16 + j) (by omega) (by omega)]
          exact hPre j (by omega) hJEv
      · rw [ite_eq_right hS]
        have hOdd : start % 2 ≠ 0 := by simpa using hS
        exact ih (start + 1) arr rng (by omega) hSz
          (fun j hj hJEv => hPre j (by omega) hJEv) i hi hEv
  exact hLoop 16 0 _ _ rfl (by simp) (fun _ h => absurd h (Nat.not_lt_zero _))


theorem csluInit_mem_extra (w : WireInterface) (seed : UInt64) :
    let s0 := Acorn.Cslu.csluWireFactory.init w seed
    (∀ i, getB32 s0.mem.traces.eBv i = .zero) ∧
    (∀ i, getB32 s0.mem.traces.vBv i = .zero) ∧
    (∀ idx, idx < w.iface.maxActions.word.toNat * 16 →
      getB32 s0.memHead.betaMem idx = csluBetaMemInitConst) := by
  rw [Acorn.Cslu.csluWireFactory_init_eq]
  unfold Acorn.Cslu.CsluState.initial Acorn.Cslu.CsluState.initialWith
    Acorn.Cslu.initRecState Acorn.Cslu.initMemReadout
  dsimp only
  have hCfgM : (Acorn.Cslu.Config.forWire w).memUnits = 16 := rfl
  have hBMem : updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg .linear
      (Portable.ln (Acorn.Cslu.Config.forWire w).alphaInitMem) .zero = csluBetaMemInitConst := rfl
  refine ⟨fun i => by unfold getB32; split <;> simp,
    fun i => by unfold getB32; split <;> simp,
    fun idx hIdx => by
      rw [hCfgM, hBMem]
      unfold getB32
      have hLt : idx < (Array.replicate (w.iface.maxActions.word.toNat * 16)
          csluBetaMemInitConst).size := by simp [hIdx]
      rw [dite_eq_left hLt]; simp⟩

end AcornVerif.V2.CsluZeroObs
