module

public import AcornVerif.V2.AgentV2SensitivityFloat
public import AcornVerif.V2.AgentV2SensitivityTrunk
public import AcornVerif.V2.DiagonalRtu
public import AcornVerif.PortableExpError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace AcornVerif.V2.AgentV2Sensitivity

open Acorn Acorn.Poly Acorn.Wire
open Acorn.CompactTrunk Acorn.DiagonalRtu Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentDivision AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase
open AcornVerif.V2.CompactTrunk AcornVerif.V2.DiagonalRtu AcornVerif.V2.RealSwiftTd
open AcornVerif.PortableActivationError AcornVerif.PortableExpError
open AcornVerif.V2.AgentV2SensitivityFloat AcornVerif.V2.AgentV2SensitivityTrunk
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat

abbrev emptyObs (maxTokens maxScalars : Nat) : StructuredObs maxTokens maxScalars :=
  AgentV2SensitivityFloat.emptyObs maxTokens maxScalars

abbrev singleTokenObs {maxTokens maxScalars : Nat} (hTok : 0 < maxTokens)
    (word : Features.SensorWord) : StructuredObs maxTokens maxScalars :=
  AgentV2SensitivityFloat.singleTokenObs (maxScalars := maxScalars) hTok word

abbrev singleScalarObs {maxTokens maxScalars : Nat} (idx : Fin maxScalars) (val : UnitScalar) :
    StructuredObs maxTokens maxScalars :=
  AgentV2SensitivityFloat.singleScalarObs (maxTokens := maxTokens) idx val

theorem encodeObs_empty_zero {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (i : Fin cfg.obsDim) :
    (encodeObs cfg (emptyObs maxTokens maxScalars)).get i = zeroLatent :=
  AgentV2SensitivityFloat.encodeObs_empty_zero cfg i

theorem encodeAndForward_zeroLatent_of_emptyObs {maxTokens maxScalars : Nat}
    (cfg : AgentConfig) (hAct : cfg.trunkCfg.activation = .tanh)
    (state : State cfg) (hRtu : RtuZeroHidden state.rtuState)
    (hZero : TrunkZeroBias state.trunk)
    (obs : StructuredObs maxTokens maxScalars) (hObs : obs = emptyObs maxTokens maxScalars) :
    let fwd := (encodeAndForwardCosted cfg state obs).val
    fwd.zLatent = Vector.replicate cfg.latentDim zeroLatent ∧
      fwd.controlFeats = zeroBiasFeatures cfg ∧
      RtuZeroHidden fwd.nextRtuState :=
  AgentV2SensitivityTrunk.encodeAndForward_zeroLatent_of_emptyObs cfg hAct state
    (fun u =>
      let h := unitDynamics_finite_and_contractive
        (state.rtuParams.nuLog.get u) (state.rtuParams.thetaLog.get u)
      ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩)
    hRtu hZero obs hObs




private theorem defaultRtuDyn_gamma_bounds :
    let dyn := UnitDynamics.compute NuLogParam.default ThetaLogParam.default
    dyn.gamma.Finite ∧ (1 / 4 : ℚ) ≤ numerical64 dyn.gamma ∧
      numerical64 dyn.gamma ≤ 3 / 8 := by
  have hSat : Portable.expSaturation NuLogParam.default.value = none := by decide
  have hExpW := exp_admitted_wide_rel_error NuLogParam.default.value hSat
  have hNuEq : Portable.expWide NuLogParam.default.value =
      (Portable.expSeries (Portable.expReduce (Conversion.widen NuLogParam.default.value)).2).mul
        (Portable.powerOfTwo (Portable.expReduce (Conversion.widen NuLogParam.default.value)).1) :=
    Portable.expWide_eq_spec NuLogParam.default.value
  dsimp only at hExpW
  rw [← hNuEq] at hExpW
  set nu := Portable.expWide NuLogParam.default.value
  have hNuVal : numerical32 NuLogParam.default.value = -3 := by
    change (-1 : ℚ) * 12582912 * (2 : ℚ) ^ (-22 : Int) = -3; norm_num
  have hExp3Lo : (1 / 25 : ℝ) ≤ Real.exp (-3 : ℝ) := by
    have h18 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
      have h1 : 1 - (1 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
      have hE : Real.exp (1 / 8 : ℝ) * Real.exp (-(1 / 8 : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (1 / 8 : ℝ)]
    have h3Tight : Real.exp (3 : ℝ) ≤ 25 := by
      have hEq6 : Real.exp (3 / 4 : ℝ) = (Real.exp (1 / 8 : ℝ)) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h6 : Real.exp (3 / 4 : ℝ) ≤ 223 / 100 := by
        rw [hEq6]
        have hP := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h18 6
        linarith [show (8 / 7 : ℝ) ^ 6 ≤ 223 / 100 by norm_num]
      have hEq3 : Real.exp (3 : ℝ) = (Real.exp (3 / 4 : ℝ)) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hEq3]
      have hP := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h6 4
      linarith [show (223 / 100 : ℝ) ^ 4 ≤ 25 by norm_num]
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]; linarith
  have hExp3Hi : Real.exp (-3 : ℝ) ≤ 1 / 16 := by
    have h18 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
    have h3Lo : (16 : ℝ) ≤ Real.exp (3 : ℝ) := by
      have hEq6 : Real.exp (3 / 4 : ℝ) = (Real.exp (1 / 8 : ℝ)) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h6 : (202 / 100 : ℝ) ≤ Real.exp (3 / 4 : ℝ) := by
        rw [hEq6]
        have hP := pow_le_pow_left₀ (by norm_num) h18 6
        linarith [show (202 / 100 : ℝ) ≤ (9 / 8 : ℝ) ^ 6 by norm_num]
      have hEq3 : Real.exp (3 : ℝ) = (Real.exp (3 / 4 : ℝ)) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hEq3]
      have hP := pow_le_pow_left₀ (by norm_num) h6 4
      linarith [show (16 : ℝ) ≤ (202 / 100 : ℝ) ^ 4 by norm_num]
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hNuErr := hExpW.2.2
  rw [hNuVal] at hNuErr; push_cast at hNuErr; norm_num at hNuErr
  have hNuLo : (39 / 1000 : ℚ) ≤ numerical64 nu := by
    have hR : ((39 / 1000 : ℚ) : ℝ) ≤ (numerical64 nu : ℝ) := by
      push_cast; linarith [(abs_le.mp hNuErr).1, hExp3Lo, hExp3Hi]
    exact_mod_cast hR
  have hNuHi : numerical64 nu ≤ 63 / 1000 := by
    have hR : (numerical64 nu : ℝ) ≤ ((63 / 1000 : ℚ) : ℝ) := by
      push_cast; linarith [(abs_le.mp hNuErr).2, hExp3Hi, Real.exp_pos (-3 : ℝ)]
    exact_mod_cast hR
  have h2Nu := binary64_mul_finite_error PortableTrig.two64 nu b64_two_fin hExpW.1 (by
    rw [b64_two_num, abs_of_nonneg (by linarith)]; linarith)
  set twoNu := PortableTrig.two64.mul nu
  have h2NuLo : (77 / 1000 : ℚ) ≤ numerical64 twoNu := by
    have h1 := (abs_le.mp h2Nu.2).1; rw [b64_two_num] at h1; linarith
  have h2NuHi : numerical64 twoNu ≤ 127 / 1000 := by
    have h1 := (abs_le.mp h2Nu.2).2; rw [b64_two_num] at h1; linarith
  have hS := expm1NegWide_error twoNu h2Nu.1 (by linarith)
  set s := PortableTrig.expm1NegWide twoNu
  have hSLoR : (7 / 100 : ℝ) ≤ (numerical64 s : ℝ) := by
    have h1 := (abs_le.mp hS.2.2.2).1
    have hLoT : (77 / 1000 : ℝ) ≤ (numerical64 twoNu : ℝ) := by
      have h : ((77 / 1000 : ℚ) : ℝ) ≤ (numerical64 twoNu : ℝ) := by exact_mod_cast h2NuLo
      push_cast at h; exact h
    have hE : Real.exp (-(numerical64 twoNu : ℝ)) ≤ 1 / (1 + (numerical64 twoNu : ℝ)) := by
      have hP : 1 + (numerical64 twoNu : ℝ) ≤ Real.exp (numerical64 twoNu : ℝ) := by
        linarith [Real.add_one_le_exp (numerical64 twoNu : ℝ)]
      have hPos : (0 : ℝ) < Real.exp (numerical64 twoNu : ℝ) := Real.exp_pos _
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hPos (by linarith)]
      linarith
    have hFrac : 1 / (1 + (numerical64 twoNu : ℝ)) ≤ 1000 / 1077 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hSHiR : (numerical64 s : ℝ) ≤ 13 / 100 := by
    have h1 := (abs_le.mp hS.2.2.2).2
    have hE : 1 - (numerical64 twoNu : ℝ) ≤ Real.exp (-(numerical64 twoNu : ℝ)) := by
      linarith [Real.add_one_le_exp (-(numerical64 twoNu : ℝ))]
    have hHiT : (numerical64 twoNu : ℝ) ≤ 127 / 1000 := by
      have h : (numerical64 twoNu : ℝ) ≤ ((127 / 1000 : ℚ) : ℝ) := by exact_mod_cast h2NuHi
      push_cast at h; exact h
    linarith
  have hG := sqrtWide_normal_error s hS.1
    (le_trans (by norm_num) hSLoR) (le_trans hSHiR (by norm_num))
  have hSqrtLo : (26 / 100 : ℝ) ≤ Real.sqrt (numerical64 s : ℝ) := by
    have h1 : (26 / 100 : ℝ) ^ 2 ≤ (numerical64 s : ℝ) := by nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have hSqrtHi : Real.sqrt (numerical64 s : ℝ) ≤ 37 / 100 := by
    have h1 : (numerical64 s : ℝ) ≤ (37 / 100 : ℝ) ^ 2 := by nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have hGErr := hG.2.2
  norm_num at hGErr
  have hGLo : ((1 / 4 : ℚ) : ℝ) ≤ (numerical64 (PortableTrig.sqrtWide s) : ℝ) := by
    push_cast; linarith [(abs_le.mp hGErr).1, hSqrtLo, hSqrtHi]
  have hGHi : (numerical64 (PortableTrig.sqrtWide s) : ℝ) ≤ ((3 / 8 : ℚ) : ℝ) := by
    push_cast; linarith [(abs_le.mp hGErr).2, hSqrtHi, Real.sqrt_nonneg (numerical64 s : ℝ)]
  dsimp only
  unfold UnitDynamics.compute
  dsimp only
  exact ⟨hG.1, by exact_mod_cast hGLo, by exact_mod_cast hGHi⟩


private theorem encodeObs_singleToken_entries {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (hTok : 0 < maxTokens) (word : Features.SensorWord) :
    let b : Fin cfg.obsDim :=
      ⟨(tokenBucket cfg.tokenBuckets cfg.tokenBucketsPos word).val,
        by unfold AgentConfig.obsDim; omega⟩
    let v := encodeObs cfg (singleTokenObs (maxScalars := maxScalars) hTok word)
    ((3 / 8 : ℚ) - 1 / 10000 ≤ |numerical32 (v.get b).value| ∧
      |numerical32 (v.get b).value| ≤ 1) ∧
    (∀ j : Fin cfg.obsDim, j ≠ b → v.get j = zeroLatent) := by
  let bt := tokenBucket cfg.tokenBuckets cfg.tokenBucketsPos word
  let b : Fin cfg.obsDim := ⟨bt.val, by unfold AgentConfig.obsDim; omega⟩
  have hSc : accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos
      (singleTokenObs (maxScalars := maxScalars) hTok word).scalars
      (singleTokenObs (maxScalars := maxScalars) hTok word).scalarMask =
      (Vector.replicate cfg.scalarBuckets PortableTrig.zero64,
        Vector.replicate cfg.scalarBuckets PortableTrig.zero64) := by
    unfold accumScalarsVal singleTokenObs
    exact foldl_scalar_allFalse cfg.scalarBuckets cfg.scalarBucketsPos _ _ _
  have hTokAcc : accumTokensVal cfg.tokenBuckets cfg.tokenBucketsPos
      (singleTokenObs (maxScalars := maxScalars) hTok word).tokens =
      (Vector.replicate cfg.tokenBuckets PortableTrig.zero64).set bt.val
        (PortableTrig.zero64.add (tokenContribution64 word)) bt.isLt := by
    unfold accumTokensVal singleTokenObs
    simp only [List.foldl_cons, List.foldl_nil]
    have hRep : (Vector.replicate cfg.tokenBuckets PortableTrig.zero64).get bt =
        PortableTrig.zero64 := Vector.getElem_replicate bt.isLt
    change (Vector.replicate cfg.tokenBuckets PortableTrig.zero64).set bt.val
      (((Vector.replicate cfg.tokenBuckets PortableTrig.zero64).get bt).add
        (tokenContribution64 word)) bt.isLt = _
    rw [hRep]
  constructor
  · have hGet : (encodeObs cfg (singleTokenObs (maxScalars := maxScalars) hTok word)).get b =
        narrowTanh64 (PortableTrig.zero64.add (tokenContribution64 word)) := by
      have h1 := encodeObs_get_token cfg (singleTokenObs (maxScalars := maxScalars) hTok word) bt
      rw [h1, hTokAcc]
      exact congrArg narrowTanh64 (Vector.getElem_set_self bt.isLt)
    rw [hGet]
    obtain ⟨hcF, hcLo, hcHi⟩ := tokenContribution64_bounds word
    have hAdd := b64_add_zero_l _ _ b64_zero_fin hcF b64_zero_num (by linarith)
    set x := PortableTrig.zero64.add (tokenContribution64 word)
    obtain ⟨hyF, hyLo, hyHi, hyErr⟩ := tanhWide64_finite_bounds_and_error x hAdd.1
    set y := PortableTrig.tanhWide64 x
    have hTanhLo : (3 / 8 : ℝ) ≤ |realTanh (numerical64 x : ℝ)| := by
      apply realTanh_abs_ge_three_eighths
      rw [hAdd.2]
      have hCast : ((1 / 2 : ℚ) : ℝ) ≤ (|numerical64 (tokenContribution64 word)| : ℝ) := by
        exact_mod_cast hcLo
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_abs] using hCast
    have hyAbsR : (3 / 8 : ℝ) - 3 / 100000000 ≤ |(numerical64 y : ℝ)| := by
      have hTri := abs_sub_abs_le_abs_sub (realTanh (numerical64 x : ℝ)) (numerical64 y : ℝ)
      rw [abs_sub_comm] at hTri; linarith
    have hyBd : |numerical64 y| ≤ 1 := abs_le.mpr ⟨hyLo, hyHi⟩
    have hN := narrow_error_of_abs_le y hyF (by linarith)
    have hNR := narrow_roundNearestEven y hyF hN.1
    have hNLo : (-1 : ℚ) ≤ numerical32 (Conversion.narrow y) := by
      have : (-1 : ℝ) ≤ (numerical32 (Conversion.narrow y) : ℝ) := by
        rw [hNR, ← roundNearestEven_binary32_negOne]
        exact roundNearestEven_mono Format.binary32 (by exact_mod_cast hyLo)
      exact_mod_cast this
    have hNHi : numerical32 (Conversion.narrow y) ≤ 1 := by
      have : (numerical32 (Conversion.narrow y) : ℝ) ≤ 1 := by
        rw [hNR, ← roundNearestEven_binary32_one]
        exact roundNearestEven_mono Format.binary32 (by exact_mod_cast hyHi)
      exact_mod_cast this
    have hCont : unitSigned.Contains (Conversion.narrow y) :=
      unitSigned_contains_of_bounds (Conversion.narrow y) hN.1 hNLo hNHi
    have hProj : (narrowTanh64 x).value = Conversion.narrow y := by
      unfold narrowTanh64; exact unitSigned.saturate_identity _ hCont
    rw [hProj]
    have hErrQ : |numerical32 (Conversion.narrow y) - numerical64 y| ≤ 1 / 1048576 := hN.2
    have hAbsQ : (3 / 8 : ℚ) - 3 / 100000000 ≤ |numerical64 y| := by
      have : ((3 / 8 - 3 / 100000000 : ℚ) : ℝ) ≤ (|numerical64 y| : ℝ) := by
        push_cast; exact hyAbsR
      exact_mod_cast this
    have hTri := abs_sub_abs_le_abs_sub (numerical64 y) (numerical32 (Conversion.narrow y))
    rw [abs_sub_comm] at hTri
    exact ⟨by linarith, abs_le.mpr ⟨hNLo, hNHi⟩⟩
  · intro j hNe
    by_cases hT : j.val < cfg.tokenBuckets
    · have h1 := encodeObs_get_token cfg
        (singleTokenObs (maxScalars := maxScalars) hTok word) ⟨j.val, hT⟩
      have hIdx : (⟨j.val, by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = j := rfl
      rw [hIdx, hTokAcc] at h1
      have hNeVal : j.val ≠ bt.val := fun h => hNe (Fin.ext h)
      have hGet : ((Vector.replicate cfg.tokenBuckets PortableTrig.zero64).set bt.val
          (PortableTrig.zero64.add (tokenContribution64 word)) bt.isLt).get ⟨j.val, hT⟩ =
          PortableTrig.zero64 := by
        change ((Vector.replicate cfg.tokenBuckets PortableTrig.zero64).set bt.val
          _ bt.isLt)[j.val]'hT = _
        rw [Vector.getElem_set_ne bt.isLt hT (Ne.symm hNeVal), Vector.getElem_replicate hT]
      rw [hGet, narrowTanh64_zero_eq] at h1
      exact h1
    · by_cases hV : j.val < cfg.tokenBuckets + cfg.scalarBuckets
      · have hj : j.val - cfg.tokenBuckets < cfg.scalarBuckets := by omega
        have h1 := encodeObs_get_scalarVal cfg (singleTokenObs (maxScalars := maxScalars) hTok word)
          ⟨j.val - cfg.tokenBuckets, hj⟩
        have hIdx : (⟨cfg.tokenBuckets + (j.val - cfg.tokenBuckets),
            by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = j := by
          ext; dsimp only; omega
        rw [hIdx, hSc] at h1
        have hRep : (Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get
            ⟨j.val - cfg.tokenBuckets, hj⟩ = PortableTrig.zero64 := Vector.getElem_replicate hj
        rw [hRep, narrowTanh64_zero_eq] at h1
        exact h1
      · have hLt := j.isLt; unfold AgentConfig.obsDim at hLt
        have hj : j.val - (cfg.tokenBuckets + cfg.scalarBuckets) < cfg.scalarBuckets := by omega
        have h1 := encodeObs_get_scalarMask cfg
          (singleTokenObs (maxScalars := maxScalars) hTok word)
          ⟨j.val - (cfg.tokenBuckets + cfg.scalarBuckets), hj⟩
        have hIdx : (⟨cfg.tokenBuckets + cfg.scalarBuckets +
            (j.val - (cfg.tokenBuckets + cfg.scalarBuckets)),
            by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = j := by
          ext; dsimp only; omega
        rw [hIdx, hSc] at h1
        have hRep : (Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get
            ⟨j.val - (cfg.tokenBuckets + cfg.scalarBuckets), hj⟩ = PortableTrig.zero64 :=
          Vector.getElem_replicate hj
        rw [hRep, narrowTanh64_zero_eq] at h1
        exact h1


private theorem rtuUnit_singleToken_bounds {d : Nat} (obs32 : Vector Binary32 d) (b : Fin d)
    (hObsB : (obs32.get b).Finite ∧
      (3 / 8 : ℚ) - 1 / 10000 ≤ |numerical32 (obs32.get b)| ∧
      |numerical32 (obs32.get b)| ≤ 1)
    (hObsZ : ∀ j : Fin d, j ≠ b → obs32.get j = Binary32.zero)
    (isSecond : Bool) (h1 h2 : Acorn.DiagonalRtu.Finite32)
    (hh1 : h1.value = Binary32.zero ∨ h1.value = Binary32.zero.negate)
    (hh2 : h2.value = Binary32.zero ∨ h2.value = Binary32.zero.negate)
    (row : Vector Acorn.DiagonalRtu.Finite32 d)
    (hRow : ∃ w : UInt64, row.get b = v2NonZeroRtuWeight w) :
    let dyn := UnitDynamics.compute NuLogParam.default ThetaLogParam.default
    let cAbs : ℚ := numerical64 dyn.gamma * |numerical32 (obs32.get b)|
    let u := Acorn.DiagonalRtu.dotProduct64 row obs32
    let pre := if isSecond then
        linearPre2 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u
      else
        linearPre1 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u
    let hNext := Acorn.DiagonalRtu.Finite32.orFallback (if isSecond then h2 else h1)
      (Conversion.narrow pre)
    let out := Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen hNext.value))
    out.Finite ∧
      (72 / 100 : ℚ) * ((1 / 2 : ℚ) * cAbs) - 1 / 50000 ≤ |numerical32 out| ∧
      |numerical32 out| ≤ (13 / 10 : ℚ) * cAbs + 1 / 50000 ∧
      (1 / 30 : ℚ) ≤ |numerical32 out| ∧ |numerical32 out| ≤ 3 / 8 := by
  have hDynB := defaultRtuDyn_gamma_bounds
  set dyn := UnitDynamics.compute NuLogParam.default ThetaLogParam.default
  have hDynAll := unitDynamics_finite_and_contractive NuLogParam.default ThetaLogParam.default
  set cAbs : ℚ := numerical64 dyn.gamma * |numerical32 (obs32.get b)|
  have hcAbsLo : (3 / 32 : ℚ) - 1 / 10000 ≤ cAbs := by
    have h1 := mul_le_mul hDynB.2.1 hObsB.2.1 (by norm_num) (by linarith [hDynB.2.1])
    linarith
  have hcAbsHi : cAbs ≤ 3 / 8 := by
    have h1 := mul_le_mul hDynB.2.2 hObsB.2.2 (abs_nonneg _) (by norm_num)
    linarith
  rcases hRow with ⟨w, hw⟩
  have hwB := v2NonZeroRtuWeight_bounds w
  rw [← hw] at hwB
  have hDot := dotProduct64_single_nonzero row obs32 b ⟨hObsB.1, hObsB.2.2⟩ hwB.2 hObsZ
  set u := Acorn.DiagonalRtu.dotProduct64 row obs32
  have hProd := binary64_mul_finite_error _ _ (Conversion.widen_finite _ (row.get b).finite)
    (Conversion.widen_finite _ hObsB.1) (by
      rw [numerical_widen_exact _ (row.get b).finite, numerical_widen_exact _ hObsB.1, abs_mul]
      have hM := mul_le_mul hwB.2 hObsB.2.2 (abs_nonneg _) (by norm_num)
      linarith)
  have huErr : |numerical64 u - numerical32 (row.get b).value * numerical32 (obs32.get b)| ≤
      1 / 137438953472 := by
    rw [hDot.2.2]
    simpa only [numerical_widen_exact _ (row.get b).finite, numerical_widen_exact _ hObsB.1]
      using hProd.2
  have huAbsLo : (1 / 2 : ℚ) * |numerical32 (obs32.get b)| - 1 / 137438953472 ≤
      |numerical64 u| := by
    have hTri := abs_sub_abs_le_abs_sub
      (numerical32 (row.get b).value * numerical32 (obs32.get b)) (numerical64 u)
    rw [abs_sub_comm, abs_mul] at hTri
    have hM := mul_le_mul_of_nonneg_right hwB.1 (abs_nonneg (numerical32 (obs32.get b)))
    linarith
  have huAbsHi : |numerical64 u| ≤ |numerical32 (obs32.get b)| + 1 / 137438953472 := by
    have hTri := abs_sub_abs_le_abs_sub (numerical64 u)
      (numerical32 (row.get b).value * numerical32 (obs32.get b))
    rw [abs_mul] at hTri
    have hM := mul_le_mul_of_nonneg_right hwB.2 (abs_nonneg (numerical32 (obs32.get b)))
    linarith
  have hGamPos : 0 < numerical64 dyn.gamma := by linarith [hDynB.2.1]
  have hGMul := binary64_mul_finite_error dyn.gamma u hDynB.1 hDot.1 (by
    rw [abs_mul, abs_of_pos hGamPos]
    have hM := mul_le_mul hDynB.2.2 (by linarith [huAbsHi, hObsB.2.2] : |numerical64 u| ≤ 2)
      (abs_nonneg _) (by norm_num)
    linarith)
  have hPreEq :
      let pre := if isSecond then
          linearPre2 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u
        else
          linearPre1 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u
      pre.Finite ∧ numerical64 pre = numerical64 (dyn.gamma.mul u) := by
    have h1F : (Conversion.widen h1.value).Finite := Conversion.widen_finite _ h1.finite
    have h2F : (Conversion.widen h2.value).Finite := Conversion.widen_finite _ h2.finite
    have h1Z : numerical64 (Conversion.widen h1.value) = 0 := by
      rw [numerical_widen_exact _ h1.finite]; rcases hh1 with h | h <;> rw [h] <;> decide
    have h2Z : numerical64 (Conversion.widen h2.value) = 0 := by
      rw [numerical_widen_exact _ h2.finite]; rcases hh2 with h | h <;> rw [h] <;> decide
    have m1 := b64_mul_zero_r dyn.g (Conversion.widen h1.value) hDynAll.2.2.2.2.2.1 h1F h1Z
    have m2 := b64_mul_zero_r dyn.phi (Conversion.widen h2.value) hDynAll.2.2.2.2.2.2.1 h2F h2Z
    have m3B : |numerical64 (dyn.gamma.mul u)| ≤ 10 := by
      have hT := abs_sub_abs_le_abs_sub (numerical64 (dyn.gamma.mul u))
        (numerical64 dyn.gamma * numerical64 u)
      rw [abs_mul, abs_of_pos hGamPos] at hT
      have hM := mul_le_mul hDynB.2.2 (by linarith [huAbsHi, hObsB.2.2] : |numerical64 u| ≤ 2)
        (abs_nonneg _) (by norm_num)
      linarith [hGMul.2]
    cases isSecond
    · simp only [Bool.false_eq_true, ↓reduceIte, linearPre1]
      have s1 := b64_sub_zero_zero _ _ m1.1 m2.1 m1.2 m2.2
      exact b64_add_zero_l _ _ s1.1 hGMul.1 s1.2 (by linarith)
    · simp only [↓reduceIte, linearPre2]
      have m1' := b64_mul_zero_r dyn.g (Conversion.widen h2.value) hDynAll.2.2.2.2.2.1 h2F h2Z
      have m2' := b64_mul_zero_r dyn.phi (Conversion.widen h1.value) hDynAll.2.2.2.2.2.2.1 h1F h1Z
      have s2 := b64_add_zero_l _ _ m1'.1 m2'.1 m1'.2 (by rw [m2'.2, abs_zero]; norm_num)
      exact b64_add_zero_l _ _ s2.1 hGMul.1 (s2.2.trans m2'.2) (by linarith)
  set pre := if isSecond then
      linearPre2 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u
    else
      linearPre1 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u
  have hPreLo : (1 / 2 : ℚ) * cAbs - 1 / 1000000000 ≤ |numerical64 pre| := by
    have hT := abs_sub_abs_le_abs_sub (numerical64 dyn.gamma * numerical64 u)
      (numerical64 (dyn.gamma.mul u))
    rw [abs_sub_comm, abs_mul, abs_of_pos hGamPos] at hT
    have h1 : (1 / 2 : ℚ) * cAbs - 1 / 10000000000 ≤
        numerical64 dyn.gamma * |numerical64 u| := by
      have hM := mul_le_mul_of_nonneg_left huAbsLo (le_of_lt hGamPos)
      have hG : numerical64 dyn.gamma * (1 / 137438953472 : ℚ) ≤ 1 / 10000000000 := by
        linarith [hDynB.2.2]
      have hc : cAbs = numerical64 dyn.gamma * |numerical32 (obs32.get b)| := rfl
      linarith
    rw [hPreEq.2]; linarith [hGMul.2]
  have hPreHi : |numerical64 pre| ≤ cAbs + 1 / 1000000000 := by
    have hT := abs_sub_abs_le_abs_sub (numerical64 (dyn.gamma.mul u))
      (numerical64 dyn.gamma * numerical64 u)
    rw [abs_mul, abs_of_pos hGamPos] at hT
    have h1 : numerical64 dyn.gamma * |numerical64 u| ≤ cAbs + 1 / 10000000000 := by
      have hM := mul_le_mul_of_nonneg_left huAbsHi (le_of_lt hGamPos)
      have hG : numerical64 dyn.gamma * (1 / 137438953472 : ℚ) ≤ 1 / 10000000000 := by
        linarith [hDynB.2.2]
      have hc : cAbs = numerical64 dyn.gamma * |numerical32 (obs32.get b)| := rfl
      linarith
    rw [hPreEq.2]; linarith [hGMul.2]
  have hNH := narrow_error_of_abs_le pre hPreEq.1 (by linarith)
  have hFb : (Acorn.DiagonalRtu.Finite32.orFallback (if isSecond then h2 else h1)
      (Conversion.narrow pre)).value = Conversion.narrow pre := by
    unfold Acorn.DiagonalRtu.Finite32.orFallback; simp only [hNH.1, ↓reduceDIte]
  set h32 := Conversion.narrow pre
  have hhLo : (1 / 2 : ℚ) * cAbs - 1 / 500000 ≤ |numerical32 h32| := by
    have hT := abs_sub_abs_le_abs_sub (numerical64 pre) (numerical32 h32)
    rw [abs_sub_comm] at hT; linarith [hNH.2]
  have hhHi : |numerical32 h32| ≤ cAbs + 1 / 500000 := by
    have hT := abs_sub_abs_le_abs_sub (numerical32 h32) (numerical64 pre)
    linarith [hNH.2]
  have hhHi38 : |numerical32 h32| ≤ 3 / 8 + 1 / 500000 := by linarith
  have hWFin := Conversion.widen_finite h32 hNH.1
  have hWVal := numerical_widen_exact h32 hNH.1
  obtain ⟨hyF, hyLo, hyHi, hyErr⟩ :=
    tanhWide64_finite_bounds_and_error (Conversion.widen h32) hWFin
  set y := PortableTrig.tanhWide64 (Conversion.widen h32)
  have hyE : |(numerical64 y : ℝ) - realTanh (numerical32 h32 : ℝ)| ≤ 3 / 100000000 := by
    simpa only [hWVal] using hyErr
  have hRealLo : (72 / 100 : ℝ) * |(numerical32 h32 : ℝ)| ≤
      |realTanh (numerical32 h32 : ℝ)| := by
    rw [realTanh_abs_eq]
    have hR := realTanh_lower_ratio |(numerical32 h32 : ℝ)| (abs_nonneg _)
    have hAbsLe : |(numerical32 h32 : ℝ)| ≤ 3 / 8 + 1 / 500000 := by
      have h : ((|numerical32 h32| : ℚ) : ℝ) ≤ ((3 / 8 + 1 / 500000 : ℚ) : ℝ) := by
        exact_mod_cast hhHi38
      push_cast at h; exact h
    have hDiv : (72 / 100 : ℝ) * |(numerical32 h32 : ℝ)| ≤
        |(numerical32 h32 : ℝ)| / (1 + |(numerical32 h32 : ℝ)|) := by
      rw [le_div_iff₀ (by linarith [abs_nonneg (numerical32 h32 : ℝ)])]
      have hM : (72 / 100 : ℝ) * (1 + |(numerical32 h32 : ℝ)|) ≤ 1 := by linarith
      have hM2 := mul_le_mul_of_nonneg_right hM (abs_nonneg (numerical32 h32 : ℝ))
      linarith
    linarith
  have hRealHi :
      |realTanh (numerical32 h32 : ℝ)| ≤ (13 / 10 : ℝ) * |(numerical32 h32 : ℝ)| := by
    rw [realTanh_abs_eq]
    have hAbsLe : |(numerical32 h32 : ℝ)| ≤ 4 / 10 := by
      have h : ((|numerical32 h32| : ℚ) : ℝ) ≤ ((4 / 10 : ℚ) : ℝ) := by
        exact_mod_cast (by linarith : |numerical32 h32| ≤ 4 / 10)
      push_cast at h; exact h
    exact realTanh_upper_ratio _ (abs_nonneg _) hAbsLe
  have hyAbsLo : (72 / 100 : ℚ) * ((1 / 2 : ℚ) * cAbs) - 1 / 100000 ≤ |numerical64 y| := by
    have hT := abs_sub_abs_le_abs_sub (realTanh (numerical32 h32 : ℝ)) (numerical64 y : ℝ)
    rw [abs_sub_comm] at hT
    have hR :
        ((72 / 100 * (1 / 2 * cAbs) - 1 / 100000 : ℚ) : ℝ) ≤ (|numerical64 y| : ℝ) := by
      push_cast
      have hLoR :
          ((1 / 2 * cAbs - 1 / 500000 : ℚ) : ℝ) ≤ ((|numerical32 h32| : ℚ) : ℝ) := by
        exact_mod_cast hhLo
      push_cast at hLoR
      linarith
    exact_mod_cast hR
  have hyAbsHi : |numerical64 y| ≤ (13 / 10 : ℚ) * cAbs + 1 / 100000 := by
    have hT := abs_sub_abs_le_abs_sub (numerical64 y : ℝ) (realTanh (numerical32 h32 : ℝ))
    have hR : (|numerical64 y| : ℝ) ≤ ((13 / 10 * cAbs + 1 / 100000 : ℚ) : ℝ) := by
      push_cast
      have hHiR : ((|numerical32 h32| : ℚ) : ℝ) ≤ ((cAbs + 1 / 500000 : ℚ) : ℝ) := by
        exact_mod_cast hhHi
      push_cast at hHiR
      linarith
    exact_mod_cast hR
  have hOutN := narrow_error_of_abs_le y hyF (by linarith [abs_le.mpr ⟨hyLo, hyHi⟩])
  have hOutLo : (72 / 100 : ℚ) * ((1 / 2 : ℚ) * cAbs) - 1 / 50000 ≤
      |numerical32 (Conversion.narrow y)| := by
    have hT := abs_sub_abs_le_abs_sub (numerical64 y) (numerical32 (Conversion.narrow y))
    rw [abs_sub_comm] at hT; linarith [hOutN.2]
  have hOutHi : |numerical32 (Conversion.narrow y)| ≤ (13 / 10 : ℚ) * cAbs + 1 / 50000 := by
    have hT := abs_sub_abs_le_abs_sub (numerical32 (Conversion.narrow y)) (numerical64 y)
    linarith [hOutN.2]
  have hOut38 : |numerical32 (Conversion.narrow y)| ≤ 3 / 8 := by
    have hRealLe : |realTanh (numerical32 h32 : ℝ)| ≤ 3 / 8 - 1 / 400 := by
      rw [realTanh_abs_eq, realTanh_eq_neg_exp]
      have hAbsLe : |(numerical32 h32 : ℝ)| ≤ 3 / 8 + 1 / 500000 := by
        have h : ((|numerical32 h32| : ℚ) : ℝ) ≤ ((3 / 8 + 1 / 500000 : ℚ) : ℝ) := by
          exact_mod_cast hhHi38
        push_cast at h; exact h
      have hHalf : (20 / 21 : ℝ) ≤ Real.exp (-|(numerical32 h32 : ℝ)| / 8) := by
        linarith [Real.add_one_le_exp (-|(numerical32 h32 : ℝ)| / 8)]
      have hPow4 : (8227 / 10000 : ℝ) ≤ Real.exp (-|(numerical32 h32 : ℝ)| / 2) := by
        have hEq4 : Real.exp (-|(numerical32 h32 : ℝ)| / 2) =
            (Real.exp (-|(numerical32 h32 : ℝ)| / 8)) ^ 4 := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [hEq4]
        have hP := pow_le_pow_left₀ (by norm_num) hHalf 4
        linarith [show (8227 / 10000 : ℝ) ≤ (20 / 21 : ℝ) ^ 4 by norm_num]
      have hPow8 : (6768 / 10000 : ℝ) ≤ Real.exp (-|(numerical32 h32 : ℝ)|) := by
        have hEq2 : Real.exp (-|(numerical32 h32 : ℝ)|) =
            (Real.exp (-|(numerical32 h32 : ℝ)| / 2)) ^ 2 := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [hEq2]
        have hP := pow_le_pow_left₀ (by norm_num) hPow4 2
        linarith [show (6768 / 10000 : ℝ) ≤ (8227 / 10000 : ℝ) ^ 2 by norm_num]
      have hPow16 : (458 / 1000 : ℝ) ≤ Real.exp (-(2 * |(numerical32 h32 : ℝ)|)) := by
        have hEq2 : Real.exp (-(2 * |(numerical32 h32 : ℝ)|)) =
            (Real.exp (-|(numerical32 h32 : ℝ)|)) ^ 2 := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [hEq2]
        have hP := pow_le_pow_left₀ (by norm_num) hPow8 2
        linarith [show (458 / 1000 : ℝ) ≤ (6768 / 10000 : ℝ) ^ 2 by norm_num]
      have hDen : (0 : ℝ) < 1 + Real.exp (-(2 * |(numerical32 h32 : ℝ)|)) := by
        linarith [Real.exp_pos (-(2 * |(numerical32 h32 : ℝ)|))]
      rw [div_le_iff₀ hDen]
      linarith
    have hyAbs38 : |numerical64 y| ≤ 3 / 8 - 1 / 600 := by
      have hT := abs_sub_abs_le_abs_sub (numerical64 y : ℝ) (realTanh (numerical32 h32 : ℝ))
      have hR : (|numerical64 y| : ℝ) ≤ ((3 / 8 - 1 / 600 : ℚ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hR
    have hT := abs_sub_abs_le_abs_sub (numerical32 (Conversion.narrow y)) (numerical64 y)
    linarith [hOutN.2]
  dsimp only; rw [hFb]
  exact ⟨hOutN.1, hOutLo, hOutHi, by linarith, hOut38⟩

private theorem rtuFeats_singleToken_bounds {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (seed : UInt64) (hTok : 0 < maxTokens) (word : Features.SensorWord) :
    let feats := (encodeAndRtuCosted cfg (State.initial cfg seed)
      (singleTokenObs (maxScalars := maxScalars) hTok word)).val.1
    (∀ j : Fin cfg.rtuFeatureDim,
      (feats[j]).Finite ∧ (1 / 30 : ℚ) ≤ |numerical32 feats[j]| ∧
        |numerical32 feats[j]| ≤ 3 / 8) ∧
    (∀ j : Fin cfg.rtuFeatureDim,
      |numerical32 feats[j]| ≤
        (37 / 10 : ℚ) * |numerical32 (feats.get ⟨0, cfg.rtuFeatureDimPos⟩)|) := by
  let s0 := State.initial cfg seed
  let obs := singleTokenObs (maxScalars := maxScalars) hTok word
  let bt := tokenBucket cfg.tokenBuckets cfg.tokenBucketsPos word
  let b : Fin cfg.obsDim := ⟨bt.val, by unfold AgentConfig.obsDim; omega⟩
  have hObsE := encodeObs_singleToken_entries (maxScalars := maxScalars) cfg hTok word
  dsimp only at hObsE
  let obs32 := unitScalarVecToBinary32 (encodeObs cfg obs)
  have hObsB : (obs32.get b).Finite ∧
      (3 / 8 : ℚ) - 1 / 10000 ≤ |numerical32 (obs32.get b)| ∧
      |numerical32 (obs32.get b)| ≤ 1 := by
    have hG : obs32.get b = ((encodeObs cfg obs).get b).value := by
      unfold obs32 unitScalarVecToBinary32
      change (Vector.ofFn _)[b.val]'b.isLt = _; rw [Vector.getElem_ofFn]
    rw [hG]
    exact ⟨((encodeObs cfg obs).get b).legal.1, hObsE.1.1, hObsE.1.2⟩
  have hObsZ : ∀ j : Fin cfg.obsDim, j ≠ b → obs32.get j = Binary32.zero := fun j hNe => by
    have hG : obs32.get j = ((encodeObs cfg obs).get j).value := by
      unfold obs32 unitScalarVecToBinary32
      change (Vector.ofFn _)[j.val]'j.isLt = _; rw [Vector.getElem_ofFn]
    rw [hG, hObsE.2 j hNe]; rfl
  have hDynB := defaultRtuDyn_gamma_bounds
  set dyn := UnitDynamics.compute NuLogParam.default ThetaLogParam.default
  set cAbs : ℚ := numerical64 dyn.gamma * |numerical32 (obs32.get b)|
  have hcAbsLo : (3 / 32 : ℚ) - 1 / 10000 ≤ cAbs := by
    have h1 := mul_le_mul hDynB.2.1 hObsB.2.1 (by norm_num) (by linarith [hDynB.2.1])
    linarith
  have hOneOut := fun isSecond h1 h2 hh1 hh2 row hRow =>
    rtuUnit_singleToken_bounds obs32 b hObsB hObsZ isSecond h1 h2 hh1 hh2 row hRow
  have hEach : ∀ j : Fin cfg.rtuFeatureDim,
      let v := ((encodeAndRtuCosted cfg s0 obs).val.1).get j
      v.Finite ∧
        (72 / 100 : ℚ) * ((1 / 2 : ℚ) * cAbs) - 1 / 50000 ≤ |numerical32 v| ∧
        |numerical32 v| ≤ (13 / 10 : ℚ) * cAbs + 1 / 50000 ∧
        (1 / 30 : ℚ) ≤ |numerical32 v| ∧ |numerical32 v| ≤ 3 / 8 := fun j => by
    have hG := encodeAndRtu_feats_get cfg s0 obs j
    dsimp only
    rw [hG]; dsimp only
    split
    · rename_i hj
      let u : Fin cfg.rtuUnits := ⟨j.val, hj⟩
      have hOut1 :
          ((Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams s0.rtuState
            obs32).val.1.out1[j.val]'hj) =
          (Acorn.DiagonalRtu.linearUnitStepCosted .tanh s0.rtuParams s0.rtuState
            obs32 u).val.out1 := by
        change ((Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams s0.rtuState
          obs32).val.1.out1.get u) = _
        simp only [Acorn.DiagonalRtu.linearStepCosted, CostedWith.bind_val,
          CostedWith.ofFn_val, CostedWith.mapVector_val, CostedWith.op_val, CostedWith.pure_val]
        rw [vec_get_map, vec_get_ofFn]
      rw [hOut1]
      simp only [Acorn.DiagonalRtu.linearUnitStepCosted, PostActivation.eval64,
        CostedWith.bind_val, CostedWith.op_val, CostedWith.pure_val]
      have hNu : s0.rtuParams.nuLog.get u = NuLogParam.default :=
        State.initial_rtuParams_nuLog cfg seed u
      have hTh : s0.rtuParams.thetaLog.get u = ThetaLogParam.default :=
        State.initial_rtuParams_thetaLog cfg seed u
      have hDot1 : (Acorn.DiagonalRtu.dotProduct64Costed (s0.rtuParams.wx1.get u) obs32).val =
          Acorn.DiagonalRtu.dotProduct64 (s0.rtuParams.wx1.get u) obs32 := rfl
      rw [hNu, hTh, hDot1]
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        hOneOut false (s0.rtuState.h1.get u) (s0.rtuState.h2.get u)
          ((State.initial_rtuZeroHidden cfg seed).1 u) ((State.initial_rtuZeroHidden cfg seed).2 u)
          (s0.rtuParams.wx1.get u) (State.initial_rtuParams_wx1_entry cfg seed u b)
    · rename_i hj
      have hLt : j.val - cfg.rtuUnits < cfg.rtuUnits := by
        have h := j.isLt; unfold AgentConfig.rtuFeatureDim at h; omega
      let u : Fin cfg.rtuUnits := ⟨j.val - cfg.rtuUnits, hLt⟩
      have hOut2 :
          ((Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams s0.rtuState
            obs32).val.1.out2[j.val - cfg.rtuUnits]'hLt) =
          (Acorn.DiagonalRtu.linearUnitStepCosted .tanh s0.rtuParams s0.rtuState
            obs32 u).val.out2 := by
        change ((Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams s0.rtuState
          obs32).val.1.out2.get u) = _
        simp only [Acorn.DiagonalRtu.linearStepCosted, CostedWith.bind_val,
          CostedWith.ofFn_val, CostedWith.mapVector_val, CostedWith.op_val, CostedWith.pure_val]
        rw [vec_get_map, vec_get_ofFn]
      rw [hOut2]
      simp only [Acorn.DiagonalRtu.linearUnitStepCosted, PostActivation.eval64,
        CostedWith.bind_val, CostedWith.op_val, CostedWith.pure_val]
      have hNu : s0.rtuParams.nuLog.get u = NuLogParam.default :=
        State.initial_rtuParams_nuLog cfg seed u
      have hTh : s0.rtuParams.thetaLog.get u = ThetaLogParam.default :=
        State.initial_rtuParams_thetaLog cfg seed u
      have hDot2 : (Acorn.DiagonalRtu.dotProduct64Costed (s0.rtuParams.wx2.get u) obs32).val =
          Acorn.DiagonalRtu.dotProduct64 (s0.rtuParams.wx2.get u) obs32 := rfl
      rw [hNu, hTh, hDot2]
      simpa only [↓reduceIte] using
        hOneOut true (s0.rtuState.h1.get u) (s0.rtuState.h2.get u)
          ((State.initial_rtuZeroHidden cfg seed).1 u) ((State.initial_rtuZeroHidden cfg seed).2 u)
          (s0.rtuParams.wx2.get u) (State.initial_rtuParams_wx2_entry cfg seed u b)
  refine ⟨fun j => ⟨(hEach j).1, (hEach j).2.2.2.1, (hEach j).2.2.2.2⟩, fun j => ?_⟩
  have h0 := hEach ⟨0, cfg.rtuFeatureDimPos⟩
  have hj := hEach j
  change |numerical32 (((encodeAndRtuCosted cfg s0 obs).val.1).get j)| ≤ _
  linarith [h0.2.1, hj.2.2.1, hcAbsLo]





theorem encodeAndForward_token_sensitive {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (hAct : cfg.trunkCfg.activation = .tanh) (seed : UInt64)
    (hTok : 0 < maxTokens) (word : Features.SensorWord) :
    let fwdTok := (encodeAndForwardCosted cfg (State.initial cfg seed)
      (singleTokenObs (maxScalars := maxScalars) hTok word)).val
    let fwdEmpty := (encodeAndForwardCosted cfg (State.initial cfg seed)
      (emptyObs maxTokens maxScalars)).val
    (1 / 256 : ℚ) ≤ |numerical32 (fwdTok.zLatent.get ⟨0, cfg.latentDimPos⟩).value| ∧
      fwdTok.zLatent ≠ fwdEmpty.zLatent := by
  let s0 := State.initial cfg seed
  let obsTok := singleTokenObs (maxScalars := maxScalars) hTok word
  have hRtu := rtuFeats_singleToken_bounds (maxScalars := maxScalars) cfg seed hTok word
  have hZ0Ge : (1 / 256 : ℚ) ≤
      |numerical32 ((encodeAndForwardCosted cfg s0 obsTok).val.zLatent.get
        ⟨0, cfg.latentDimPos⟩).value| := by
    rw [encodeAndForward_zLatent_get cfg s0 obsTok ⟨0, cfg.latentDimPos⟩]
    exact initial_trunk_forward_sensitive cfg hAct seed
      (encodeAndRtuCosted cfg s0 obsTok).val.1 hRtu.1 hRtu.2
  have hEmpty := encodeAndForward_zeroLatent_of_emptyObs cfg hAct s0
    (State.initial_rtuZeroHidden cfg seed) (State.initial_trunkZeroBias cfg seed)
    (emptyObs maxTokens maxScalars) rfl
  refine ⟨hZ0Ge, fun hEq => ?_⟩
  have h0 :=
    congrArg (fun v : LatentVec cfg.latentDim => (v.get ⟨0, cfg.latentDimPos⟩).value) hEq
  rw [hEmpty.1] at h0
  have hRep : ((Vector.replicate cfg.latentDim zeroLatent).get ⟨0, cfg.latentDimPos⟩).value =
      Binary32.zero := by
    change ((Vector.replicate cfg.latentDim zeroLatent)[0]'cfg.latentDimPos).value = _
    rw [Vector.getElem_replicate cfg.latentDimPos]; rfl
  rw [hRep] at h0
  rw [h0, binary32_zero_numerical, abs_zero] at hZ0Ge
  norm_num at hZ0Ge

theorem wireStep_token_sensitive (w : WireInterface) (hTok : 0 < w.iface.maxTokens)
    (seed : UInt64) (word : Features.SensorWord) (reward : Binary32)
    (mask : ActionMask w.iface.maxActions) (signals : Vector Binary32 w.iface.signalCount) :
    let s0 := v2WireFactory.init w seed
    let pEmpty : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, mask, reward, signals⟩
    let pTok : PolyPercept w.iface :=
      ⟨singleTokenObs (maxScalars := w.iface.maxScalars) hTok word, mask, reward, signals⟩
    let outEmpty := v2WireFactory.step w s0 pEmpty
    let outTok := v2WireFactory.step w s0 pTok
    outTok.2.prevStep.map (·.latent) ≠ outEmpty.2.prevStep.map (·.latent) ∧
      outTok.2.control ≠ outEmpty.2.control := by
  let cfg := AgentConfig.forWire w
  let s0 := State.initial cfg seed
  let obsEmpty := emptyObs w.iface.maxTokens w.iface.maxScalars
  let obsTok := singleTokenObs (maxScalars := w.iface.maxScalars) hTok word
  let pEmpty : PolyPercept w.iface := ⟨obsEmpty, mask, reward, signals⟩
  let pTok : PolyPercept w.iface := ⟨obsTok, mask, reward, signals⟩
  have hSens := encodeAndForward_token_sensitive (maxScalars := w.iface.maxScalars)
    cfg rfl seed hTok word
  have hEmptyFwd := encodeAndForward_zeroLatent_of_emptyObs cfg rfl s0
    (State.initial_rtuZeroHidden cfg seed) (State.initial_trunkZeroBias cfg seed) obsEmpty rfl
  rcases step_exists_projection cfg s0 obsTok reward mask signals with
    ⟨selTok, tgtTok, hTokBias, hTokLat, hTokCtrl, hTokPrev⟩
  rcases step_exists_projection cfg s0 obsEmpty reward mask signals with
    ⟨selEmpty, tgtEmpty, hEmptyBias, hEmptyLat, hEmptyCtrl, hEmptyPrev⟩
  have hStepEmpty : v2WireFactory.step w s0 pEmpty =
      let r := Acorn.V2.Agent.step cfg s0 obsEmpty reward mask signals; (r.1, r.2.1) :=
    (v2WireFactory_step_eq w s0 pEmpty).trans (v2WireStep_eq_step w s0 pEmpty)
  have hStepTok : v2WireFactory.step w s0 pTok =
      let r := Acorn.V2.Agent.step cfg s0 obsTok reward mask signals; (r.1, r.2.1) :=
    (v2WireFactory_step_eq w s0 pTok).trans (v2WireStep_eq_step w s0 pTok)
  have hInit : v2WireFactory.init w seed = s0 := v2WireFactory_init_eq w seed
  dsimp only
  rw [hInit]
  constructor
  · intro hEq
    rw [hStepTok, hStepEmpty] at hEq
    dsimp only at hEq
    rw [hTokPrev, hEmptyPrev] at hEq
    simp only [Option.map_some] at hEq
    exact hSens.2 (Option.some.inj hEq)
  · have hPhiEmpty0 :
        (encodeAndForwardCosted cfg s0 obsEmpty).val.controlFeats.get ⟨0, cfg.controlDimPos⟩ =
        Binary32.zero := by
      rw [hEmptyFwd.2.1]
      exact zeroBiasFeatures_latent_zero cfg ⟨0, cfg.latentDimPos⟩
    have hPhiTok0 : (1 / 5000 : ℚ) ≤
        |numerical32 ((encodeAndForwardCosted cfg s0 obsTok).val.controlFeats.get
          ⟨0, cfg.controlDimPos⟩)| := by
      rw [encodeAndForward_controlFeats_eq cfg s0 obsTok]
      exact controlFeature0_token_lower cfg _ hSens.1
    exact control_ne_of_projections w seed mask reward _ _ _ _
      selTok.1.action selEmpty.1.action
      tgtTok.value selTok.1.behaviorProb.value
      tgtEmpty.value selEmpty.1.behaviorProb.value
      hTokBias hTokLat hEmptyBias hEmptyLat
      ((congrArg (fun x => x.2.control) hStepTok).trans hTokCtrl)
      ((congrArg (fun x => x.2.control) hStepEmpty).trans hEmptyCtrl)
      hPhiTok0 hPhiEmpty0

end AcornVerif.V2.AgentV2Sensitivity
