module

public import AcornVerif.V2.AgentV2SensitivityFloat
public import AcornVerif.V2.CompactTrunk
public import AcornVerif.PortableActivationError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace AcornVerif.V2.AgentV2SensitivityTrunk

open Acorn Acorn.Poly Acorn.Wire
open Acorn.CompactTrunk Acorn.DiagonalRtu Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentDivision AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.V2.CompactTrunk AcornVerif.V2.RealSwiftTd
open AcornVerif.V2.AgentV2SensitivityFloat
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat

theorem tanh_eq_zero_of_num32 (x : Binary32) (hx : x.Finite) (h0 : numerical32 x = 0) :
    Portable.tanh x = Binary32.zero := by
  rcases b32_eq_zero_or_negZero x hx h0 with rfl | rfl <;> decide

theorem tanhWide64_zero_of_num64 (x : Binary64) (hx : x.Finite) (h0 : numerical64 x = 0) :
    (PortableTrig.tanhWide64 x).Finite ∧ numerical64 (PortableTrig.tanhWide64 x) = 0 := by
  unfold PortableTrig.tanhWide64
  have hNN : x.isNaN = false := b64_finite_not_nan x hx
  have hMag0 : PortableTrig.isZero64 x = true := by
    have hU : (Conversion.magnitudeUnits64 x : ℚ) * (2 : ℚ) ^ (-1074 : Int) = 0 := by
      have hNum := numerical64_units x hx
      rw [h0] at hNum
      cases hSg : UnpackedFloat.Sign.ofBitVec
          (UnpackedFloat.unpackSign (spec := Format.binary64) x.bits.toBitVec) <;>
        simp only [hSg, signCoefficient] at hNum <;> linarith
    have hPow : (0 : ℚ) < (2 : ℚ) ^ (-1074 : Int) := zpow_pos (by norm_num) _
    have hMag : Conversion.magnitudeUnits64 x = 0 := by
      have hQ : (Conversion.magnitudeUnits64 x : ℚ) = 0 := by nlinarith
      exact_mod_cast hQ
    rw [Conversion.fields64_units] at hMag; dsimp only at hMag
    have hExp0 : ((x.bits >>> 52) &&& 0x7ff).toNat = 0 := by
      by_contra hNe
      rw [ite_eq_right hNe] at hMag
      have hPos : 0 < (2 ^ 52 + (x.bits &&& 0xfffffffffffff).toNat) *
          2 ^ (((x.bits >>> 52) &&& 0x7ff).toNat - 1) :=
        Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      omega
    rw [ite_eq_left hExp0] at hMag
    have hFracMod : x.bits.toNat % 2 ^ 52 = 0 := by
      have hM : (0xfffffffffffff : UInt64).toNat = 2 ^ 52 - 1 := by decide
      rw [UInt64.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod] at hMag
      exact hMag
    have hExpMod : (x.bits.toNat / 2 ^ 52) % 2 ^ 11 = 0 := by
      have hM : (0x7ff : UInt64).toNat = 2 ^ 11 - 1 := by decide
      have hS : (52 : UInt64).toNat % 64 = 52 := by decide
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hS, Nat.shiftRight_eq_div_pow, hM,
        Nat.and_two_pow_sub_one_eq_mod] at hExp0
      exact hExp0
    have hLt := x.bits.toNat_lt
    have hM63 : (0x7fffffffffffffff : UInt64).toNat = 2 ^ 63 - 1 := by decide
    have hAnd : (x.bits &&& (0x7fffffffffffffff : UInt64)).toNat = 0 := by
      rw [UInt64.toNat_and, hM63, Nat.and_two_pow_sub_one_eq_mod]; omega
    unfold PortableTrig.isZero64
    exact beq_iff_eq.mpr (UInt64.toNat_inj.mp hAnd)
  simp only [hNN, hMag0, Bool.false_eq_true, ↓reduceIte]
  exact ⟨b64_zero_fin, b64_zero_num⟩

theorem rtu_linearStep_zero_of_zero {units inputDim : Nat}
    (params : Acorn.DiagonalRtu.Params units inputDim)
    (hDynFin : ∀ u : Fin units,
      let dyn := UnitDynamics.compute (params.nuLog.get u) (params.thetaLog.get u)
      dyn.g.Finite ∧ dyn.phi.Finite ∧ dyn.gamma.Finite)
    (rtu : Acorn.DiagonalRtu.LinearState units inputDim) (hRtu : RtuZeroHidden rtu)
    (x : Vector Binary32 inputDim)
    (hx : ∀ j : Fin inputDim, (x.get j).Finite ∧ numerical32 (x.get j) = 0) :
    let res := (Acorn.DiagonalRtu.linearStepCosted .tanh params rtu x).val
    RtuZeroHidden res.2 ∧
      (∀ u : Fin units, (res.1.out1.get u).Finite ∧ numerical32 (res.1.out1.get u) = 0) ∧
      (∀ u : Fin units, (res.1.out2.get u).Finite ∧ numerical32 (res.1.out2.get u) = 0) := by
  have hUnit : ∀ u : Fin units,
      let r := (Acorn.DiagonalRtu.linearUnitStepCosted .tanh params rtu x u).val
      ((r.h1.value = Binary32.zero ∨ r.h1.value = Binary32.zero.negate) ∧
        (r.h2.value = Binary32.zero ∨ r.h2.value = Binary32.zero.negate)) ∧
      (r.out1.Finite ∧ numerical32 r.out1 = 0) ∧
      (r.out2.Finite ∧ numerical32 r.out2 = 0) := fun u => by
    have hDyn := hDynFin u
    set dyn := UnitDynamics.compute (params.nuLog.get u) (params.thetaLog.get u)
    have hU1 := dotProduct64_zero_rhs (params.wx1.get u) x hx
    have hU2 := dotProduct64_zero_rhs (params.wx2.get u) x hx
    have hH1 : (rtu.h1.get u).value.Finite ∧ numerical32 (rtu.h1.get u).value = 0 := by
      rcases hRtu.1 u with h | h <;> rw [h] <;> exact ⟨by decide, by decide⟩
    have hH2 : (rtu.h2.get u).value.Finite ∧ numerical32 (rtu.h2.get u).value = 0 := by
      rcases hRtu.2 u with h | h <;> rw [h] <;> exact ⟨by decide, by decide⟩
    have hPre1 : (linearPre1 dyn (Conversion.widen (rtu.h1.get u).value)
        (Conversion.widen (rtu.h2.get u).value)
        (Acorn.DiagonalRtu.dotProduct64 (params.wx1.get u) x)).Finite ∧
        numerical64 (linearPre1 dyn (Conversion.widen (rtu.h1.get u).value)
          (Conversion.widen (rtu.h2.get u).value)
          (Acorn.DiagonalRtu.dotProduct64 (params.wx1.get u) x)) = 0 := by
      unfold linearPre1
      have m1 := b64_mul_zero_r _ _ hDyn.1 (Conversion.widen_finite _ hH1.1)
        (by rw [numerical_widen_exact _ hH1.1, hH1.2])
      have m2 := b64_mul_zero_r _ _ hDyn.2.1 (Conversion.widen_finite _ hH2.1)
        (by rw [numerical_widen_exact _ hH2.1, hH2.2])
      have s1 := b64_sub_zero_zero _ _ m1.1 m2.1 m1.2 m2.2
      have m3 := b64_mul_zero_r _ _ hDyn.2.2 hU1.1 hU1.2
      have a1 := b64_add_zero_l _ _ s1.1 m3.1 s1.2 (by rw [m3.2]; norm_num)
      exact ⟨a1.1, a1.2.trans m3.2⟩
    have hPre2 : (linearPre2 dyn (Conversion.widen (rtu.h1.get u).value)
        (Conversion.widen (rtu.h2.get u).value)
        (Acorn.DiagonalRtu.dotProduct64 (params.wx2.get u) x)).Finite ∧
        numerical64 (linearPre2 dyn (Conversion.widen (rtu.h1.get u).value)
          (Conversion.widen (rtu.h2.get u).value)
          (Acorn.DiagonalRtu.dotProduct64 (params.wx2.get u) x)) = 0 := by
      unfold linearPre2
      have m1 := b64_mul_zero_r _ _ hDyn.1 (Conversion.widen_finite _ hH2.1)
        (by rw [numerical_widen_exact _ hH2.1, hH2.2])
      have m2 := b64_mul_zero_r _ _ hDyn.2.1 (Conversion.widen_finite _ hH1.1)
        (by rw [numerical_widen_exact _ hH1.1, hH1.2])
      have s1 := b64_add_zero_l _ _ m1.1 m2.1 m1.2 (by rw [m2.2]; norm_num)
      have m3 := b64_mul_zero_r _ _ hDyn.2.2 hU2.1 hU2.2
      have a1 := b64_add_zero_l _ _ s1.1 m3.1 (s1.2.trans m2.2) (by rw [m3.2]; norm_num)
      exact ⟨a1.1, a1.2.trans m3.2⟩
    have hN1 := narrow_zero_of_num64 _ hPre1.1 hPre1.2
    have hN2 := narrow_zero_of_num64 _ hPre2.1 hPre2.2
    have hFb1 : (Acorn.DiagonalRtu.Finite32.orFallback (rtu.h1.get u)
        (Conversion.narrow (linearPre1 dyn (Conversion.widen (rtu.h1.get u).value)
          (Conversion.widen (rtu.h2.get u).value)
          (Acorn.DiagonalRtu.dotProduct64 (params.wx1.get u) x)))).value =
        Conversion.narrow (linearPre1 dyn (Conversion.widen (rtu.h1.get u).value)
          (Conversion.widen (rtu.h2.get u).value)
          (Acorn.DiagonalRtu.dotProduct64 (params.wx1.get u) x)) := by
      unfold Acorn.DiagonalRtu.Finite32.orFallback; simp only [hN1.1, ↓reduceDIte]
    have hFb2 : (Acorn.DiagonalRtu.Finite32.orFallback (rtu.h2.get u)
        (Conversion.narrow (linearPre2 dyn (Conversion.widen (rtu.h1.get u).value)
          (Conversion.widen (rtu.h2.get u).value)
          (Acorn.DiagonalRtu.dotProduct64 (params.wx2.get u) x)))).value =
        Conversion.narrow (linearPre2 dyn (Conversion.widen (rtu.h1.get u).value)
          (Conversion.widen (rtu.h2.get u).value)
          (Acorn.DiagonalRtu.dotProduct64 (params.wx2.get u) x)) := by
      unfold Acorn.DiagonalRtu.Finite32.orFallback; simp only [hN2.1, ↓reduceDIte]
    have hT1 := tanhWide64_zero_of_num64 _ (Conversion.widen_finite _ hN1.1)
      (by rw [numerical_widen_exact _ hN1.1, hN1.2])
    have hT2 := tanhWide64_zero_of_num64 _ (Conversion.widen_finite _ hN2.1)
      (by rw [numerical_widen_exact _ hN2.1, hN2.2])
    have hO1 := narrow_zero_of_num64 _ hT1.1 hT1.2
    have hO2 := narrow_zero_of_num64 _ hT2.1 hT2.2
    simp only [Acorn.DiagonalRtu.linearUnitStepCosted, PostActivation.eval64,
      CostedWith.bind_val, CostedWith.op_val, CostedWith.pure_val]
    have hDot1 : (Acorn.DiagonalRtu.dotProduct64Costed (params.wx1.get u) x).val =
        Acorn.DiagonalRtu.dotProduct64 (params.wx1.get u) x := rfl
    have hDot2 : (Acorn.DiagonalRtu.dotProduct64Costed (params.wx2.get u) x).val =
        Acorn.DiagonalRtu.dotProduct64 (params.wx2.get u) x := rfl
    change ((_ = _ ∨ _ = _) ∧ (_ = _ ∨ _ = _)) ∧ _ ∧ _
    rw [hDot1, hDot2]
    dsimp only [dyn] at hFb1 hFb2 hN1 hN2 hO1 hO2
    rw [hFb1, hFb2]
    exact ⟨⟨b32_eq_zero_or_negZero _ hN1.1 hN1.2,
      b32_eq_zero_or_negZero _ hN2.1 hN2.2⟩, hO1, hO2⟩
  simp only [Acorn.DiagonalRtu.linearStepCosted, CostedWith.bind_val, CostedWith.ofFn_val,
    CostedWith.mapVector_val, CostedWith.op_val, CostedWith.pure_val]
  refine ⟨⟨fun u => ?_, fun u => ?_⟩, fun u => ?_, fun u => ?_⟩
  · rw [vec_get_map, vec_get_ofFn]; exact (hUnit u).1.1
  · rw [vec_get_map, vec_get_ofFn]; exact (hUnit u).1.2
  · rw [vec_get_map, vec_get_ofFn]; exact (hUnit u).2.1
  · rw [vec_get_map, vec_get_ofFn]; exact (hUnit u).2.2

theorem trunk_forwardWithCache_zero_of_zero {shape : CompactTrunk.Shape}
    (config : CompactTrunk.Config) (hAct : config.activation = .tanh)
    (trunk : TrunkState shape) (hZero : TrunkZeroBias trunk)
    (x : Vector Binary32 shape.inputDim)
    (hx : ∀ j : Fin shape.inputDim, (x[j]).Finite ∧ numerical32 x[j] = 0) :
    ∀ k : Fin shape.outputDim,
      ((forwardWithCache config trunk x).output[k]).Finite ∧
        numerical32 ((forwardWithCache config trunk x).output[k]) = 0 := by
  rcases hZero with ⟨hBH, hBO, _, _⟩
  have hDenom := rmsDenom64_finite_and_pos shape.inputPos shape.inputBound x
    (fun j => (hx j).1) config.rmsEps
  have hNorm : ∀ j : Fin shape.inputDim,
      ((rmsNorm x shape.inputPos config.rmsEps)[j]).Finite ∧
        numerical32 ((rmsNorm x shape.inputPos config.rmsEps)[j]) = 0 := fun j => by
    unfold rmsNorm
    rw [Fin.getElem_fin, Vector.getElem_ofFn]
    have hDiv := b64_div_zero_l _ _ (Conversion.widen_finite _ (hx j).1) hDenom.1
      (by rw [numerical_widen_exact _ (hx j).1, (hx j).2]) (ne_of_gt hDenom.2.2.1)
    exact narrow_zero_of_num64 _ hDiv.1 hDiv.2
  have hHid : ∀ i : Fin shape.hiddenDim,
      ((forwardWithCache config trunk x).hidden[i]).Finite ∧
        numerical32 ((forwardWithCache config trunk x).hidden[i]) = 0 := fun i => by
    unfold forwardWithCache; dsimp only
    rw [Fin.getElem_fin, Vector.getElem_ofFn, hBH, hAct]
    have hB : (Vector.replicate shape.hiddenDim CompactTrunk.zeroWeight)[i] =
        CompactTrunk.zeroWeight := Vector.getElem_replicate i.isLt
    have hD := dot64_zero_rhs trunk.wIn[i] _ hNorm
    have hA := b64_add_zero_l _ (Conversion.widen CompactTrunk.zeroWeight.value)
      hD.1 widenZeroWeight_fin hD.2 (by rw [widenZeroWeight_num]; norm_num)
    have hN := narrow_zero_of_num64 _ hA.1 (hA.2.trans widenZeroWeight_num)
    have hEta : (⟨i.val, i.isLt⟩ : Fin shape.hiddenDim) = i := Fin.eta i i.isLt
    simp only [hEta, hB, Activation.apply]
    rw [tanh_eq_zero_of_num32 _ hN.1 hN.2]
    exact ⟨by decide, binary32_zero_numerical⟩
  intro k
  unfold forwardWithCache; dsimp only
  rw [Fin.getElem_fin, Vector.getElem_ofFn, hBO]
  have hB : (Vector.replicate shape.outputDim CompactTrunk.zeroWeight)[k] =
      CompactTrunk.zeroWeight := Vector.getElem_replicate k.isLt
  rw [hB]
  have hD := dot64_zero_rhs trunk.wOut[k] _ (fun i => by
    have hi := hHid i
    simpa only [forwardWithCache] using hi)
  have hA := b64_add_zero_l _ (Conversion.widen CompactTrunk.zeroWeight.value)
    hD.1 widenZeroWeight_fin hD.2 (by rw [widenZeroWeight_num]; norm_num)
  exact narrow_zero_of_num64 _ hA.1 (hA.2.trans widenZeroWeight_num)

theorem encodeAndForward_zeroLatent_of_emptyObs {maxTokens maxScalars : Nat}
    (cfg : AgentConfig) (hAct : cfg.trunkCfg.activation = .tanh)
    (state : State cfg)
    (hDynFin : ∀ u : Fin cfg.rtuUnits,
      let dyn := UnitDynamics.compute (state.rtuParams.nuLog.get u) (state.rtuParams.thetaLog.get u)
      dyn.g.Finite ∧ dyn.phi.Finite ∧ dyn.gamma.Finite)
    (hRtu : RtuZeroHidden state.rtuState)
    (hZero : TrunkZeroBias state.trunk)
    (obs : StructuredObs maxTokens maxScalars) (hObs : obs = emptyObs maxTokens maxScalars) :
    let fwd := (encodeAndForwardCosted cfg state obs).val
    fwd.zLatent = Vector.replicate cfg.latentDim zeroLatent ∧
      fwd.controlFeats = zeroBiasFeatures cfg ∧
      RtuZeroHidden fwd.nextRtuState := by
  subst hObs
  have hObsZ : ∀ j : Fin cfg.obsDim,
      ((unitScalarVecToBinary32 (encodeObs cfg (emptyObs maxTokens maxScalars))).get j).Finite ∧
        numerical32 ((unitScalarVecToBinary32
          (encodeObs cfg (emptyObs maxTokens maxScalars))).get j) = 0 := fun j => by
    unfold unitScalarVecToBinary32
    have hG : (Vector.ofFn fun i : Fin cfg.obsDim =>
        ((encodeObs cfg (emptyObs maxTokens maxScalars)).get i).value).get j = Binary32.zero := by
      change (Vector.ofFn _)[j.val]'j.isLt = _
      rw [Vector.getElem_ofFn, encodeObs_empty_zero]; rfl
    rw [hG]; exact ⟨by decide, binary32_zero_numerical⟩
  have hRtuStep := rtu_linearStep_zero_of_zero state.rtuParams hDynFin state.rtuState hRtu _ hObsZ
  have hRtuFeats : ∀ j : Fin cfg.trunkShape.inputDim,
      (((encodeAndRtuCosted cfg state (emptyObs maxTokens maxScalars)).val.1)[j]).Finite ∧
        numerical32 (((encodeAndRtuCosted cfg state (emptyObs maxTokens maxScalars)).val.1)[j]) =
          0 := fun j => by
    have hG := encodeAndRtu_feats_get cfg state (emptyObs maxTokens maxScalars) j
    change ((encodeAndRtuCosted cfg state (emptyObs maxTokens maxScalars)).val.1.get j).Finite ∧
      numerical32
        ((encodeAndRtuCosted cfg state (emptyObs maxTokens maxScalars)).val.1.get j) = 0
    rw [hG]; dsimp only
    split
    · rename_i hj
      simpa [Vector.get] using hRtuStep.2.1 ⟨j.val, hj⟩
    · rename_i hj
      have hLt : j.val - cfg.rtuUnits < cfg.rtuUnits := by
        have h := j.isLt; change j.val < 2 * cfg.rtuUnits at h; omega
      simpa [Vector.get] using hRtuStep.2.2 ⟨j.val - cfg.rtuUnits, hLt⟩
  have hOutZ := trunk_forwardWithCache_zero_of_zero cfg.trunkCfg hAct state.trunk hZero _ hRtuFeats
  have hZ : (encodeAndForwardCosted cfg state (emptyObs maxTokens maxScalars)).val.zLatent =
      Vector.replicate cfg.latentDim zeroLatent := by
    ext k hk
    have hG := encodeAndForward_zLatent_get cfg state (emptyObs maxTokens maxScalars) ⟨k, hk⟩
    change (encodeAndForwardCosted cfg state (emptyObs maxTokens maxScalars)).val.zLatent.get
        ⟨k, hk⟩ = (Vector.replicate cfg.latentDim zeroLatent)[k]'hk
    rw [hG, Vector.getElem_replicate hk]
    have hK :
        ((forwardWithCache cfg.trunkCfg state.trunk
          (encodeAndRtuCosted cfg state (emptyObs maxTokens maxScalars)).val.1).output.get
            ⟨k, hk⟩).Finite ∧
        numerical32 ((forwardWithCache cfg.trunkCfg state.trunk
          (encodeAndRtuCosted cfg state (emptyObs maxTokens maxScalars)).val.1).output.get
            ⟨k, hk⟩) = 0 := hOutZ ⟨k, hk⟩
    have hTk := tanh_eq_zero_of_num32 _ hK.1 hK.2
    exact (congrArg (Bounded32.project unitSigned) hTk).trans
      (by decide : Bounded32.project unitSigned Binary32.zero = zeroLatent)
  have hNextRtu : RtuZeroHidden
      (encodeAndForwardCosted cfg state (emptyObs maxTokens maxScalars)).val.nextRtuState := by
    rw [encodeAndForward_nextRtuState_eq, encodeAndRtu_nextRtuState_eq]
    exact hRtuStep.1
  refine ⟨hZ, ?_, hNextRtu⟩
  rw [encodeAndForward_controlFeats_eq, hZ]; rfl

theorem realTanh_lower_ratio (u : ℝ) (hu : 0 ≤ u) :
    u / (1 + u) ≤ realTanh u := by
  rw [realTanh_eq_neg_exp]
  have hExp : 1 + 2 * u ≤ Real.exp (2 * u) := by
    linarith [Real.add_one_le_exp (2 * u)]
  have hPos : (0 : ℝ) < Real.exp (2 * u) := Real.exp_pos _
  have hNeg : Real.exp (-(2 * u)) ≤ 1 / (1 + 2 * u) := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hPos (by linarith)]
    linarith
  have hDen : (0 : ℝ) < 1 + Real.exp (-(2 * u)) := by linarith [Real.exp_pos (-(2 * u))]
  rw [div_le_div_iff₀ (by linarith) hDen]
  have hMul : Real.exp (-(2 * u)) * (1 + 2 * u) ≤ 1 :=
    (le_div_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * u)).mp hNeg
  nlinarith

theorem realTanh_upper_ratio (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 4 / 10) :
    realTanh u ≤ (13 / 10 : ℝ) * u := by
  unfold realTanh
  have hPos : (0 : ℝ) < Real.exp u + Real.exp (-u) := by
    linarith [Real.exp_pos u, Real.exp_pos (-u)]
  have hLo : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hHalfLo : 1 - u / 2 ≤ Real.exp (-(u / 2)) := by
    linarith [Real.add_one_le_exp (-(u / 2))]
  have hHalfUp : Real.exp (u / 2) ≤ 1 / (1 - u / 2) := by
    have hE : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by rw [← Real.exp_add]; simp
    rw [le_div_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (u / 2)]
  have hUp : Real.exp u ≤ 1 / (1 - u / 2) ^ 2 := by
    have hEq : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
      rw [← Real.exp_add]; ring_nf
    have hHalfPos : (0 : ℝ) < 1 - u / 2 := by linarith
    rw [hEq, show (1 : ℝ) / (1 - u / 2) ^ 2 = (1 / (1 - u / 2)) * (1 / (1 - u / 2)) by
      rw [div_mul_div_comm, one_mul, sq]]
    exact mul_le_mul hHalfUp hHalfUp (le_of_lt (Real.exp_pos _)) (by positivity)
  have hSum : (2 : ℝ) ≤ Real.exp u + Real.exp (-u) := by
    linarith [Real.add_one_le_exp u, Real.add_one_le_exp (-u)]
  have hDiff : Real.exp u - Real.exp (-u) ≤ 1 / (1 - u / 2) ^ 2 - (1 - u) := by linarith
  have hNum : 1 / (1 - u / 2) ^ 2 - (1 - u) ≤ (13 / 5 : ℝ) * u := by
    have hHalfPos : (0 : ℝ) < 1 - u / 2 := by linarith
    have h1 : (0 : ℝ) < (1 - u / 2) ^ 2 := sq_pos_of_pos hHalfPos
    rw [sub_le_iff_le_add, div_le_iff₀ h1]
    have hPoly : (0 : ℝ) ≤ u * (6 / 10 - 27 / 20 * u + 2 / 5 * u ^ 2) :=
      mul_nonneg hu0 (by nlinarith [sq_nonneg u])
    nlinarith
  rw [div_le_iff₀ hPos]
  nlinarith

theorem realTanh_abs_ge_three_eighths (r : ℝ) (hr : 1 / 2 ≤ |r|) :
    3 / 8 ≤ |realTanh r| := by
  have hExpHalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hExpOne : (9 / 4 : ℝ) ≤ Real.exp (1 : ℝ) := by
    have hEq : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [hEq]; nlinarith
  have hNegOne : Real.exp (-(1 : ℝ)) ≤ 4 / 9 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hPos : ∀ u : ℝ, 1 / 2 ≤ u → 3 / 8 ≤ realTanh u := fun u hu => by
    rw [realTanh_eq_neg_exp]
    have hE := le_trans (Real.exp_le_exp.mpr (by linarith : -(2 * u) ≤ -1)) hNegOne
    have hD : (0 : ℝ) < 1 + Real.exp (-(2 * u)) := by linarith [Real.exp_pos (-(2 * u))]
    rw [le_div_iff₀ hD]; linarith
  rcases le_or_gt 0 r with hNN | hNeg
  · rw [abs_of_nonneg hNN] at hr
    have hT := hPos r hr
    rwa [abs_of_nonneg (by linarith)]
  · rw [abs_of_neg hNeg] at hr
    have hT := hPos (-r) hr
    rw [realTanh_odd] at hT
    rw [abs_of_neg (by linarith)]; linarith

theorem realTanh_abs_eq (r : ℝ) : |realTanh r| = realTanh |r| := by
  rcases le_or_gt (0 : ℝ) r with hNN | hNeg
  · rw [abs_of_nonneg hNN, abs_of_nonneg]
    have := realTanh_lower_ratio _ hNN
    linarith [div_nonneg hNN (by linarith : (0 : ℝ) ≤ 1 + r)]
  · rw [abs_of_neg hNeg]
    have hT := realTanh_lower_ratio (-r) (by linarith)
    have hPos : 0 ≤ realTanh (-r) := le_trans (div_nonneg (by linarith) (by linarith)) hT
    rw [realTanh_odd] at hPos
    rw [abs_of_nonpos (by linarith), realTanh_odd]

theorem rmsNorm_singleToken_bounds {d : Nat} (hdPos : 0 < d) (hdLe : d ≤ 128)
    (eps : RmsEps32) (x : Vector Binary32 d)
    (hx : ∀ j : Fin d,
      (x[j]).Finite ∧ (1 / 30 : ℚ) ≤ |numerical32 x[j]| ∧ |numerical32 x[j]| ≤ 3 / 8)
    (hRatio : ∀ j : Fin d,
      |numerical32 x[j]| ≤ (37 / 10 : ℚ) * |numerical32 (x.get ⟨0, hdPos⟩)|) :
    let xN := rmsNorm x hdPos eps
    (∀ j : Fin d, (xN[j]).Finite ∧ |numerical32 xN[j]| ≤ 15) ∧
    (1 / 40 : ℚ) ≤ |numerical32 (xN.get ⟨0, hdPos⟩)| ∧
    (∀ j : Fin d,
      |numerical32 xN[j]| ≤ (38 / 10 : ℚ) * |numerical32 (xN.get ⟨0, hdPos⟩)|) := by
  have hdBound : d ≤ CompactTrunk.maxDim := Nat.le_trans hdLe (by decide)
  have hDenom := rmsDenom64_finite_and_pos hdPos hdBound x (fun j => (hx j).1) eps
  have hSumB := rmsSumSq64_bounds hdLe x hx
  have hdPosQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hdPos
  have hSumNN : 0 ≤ numerical64 (rmsSumSq64 x) := by
    have : (0 : ℚ) ≤ (d : ℚ) * (1 / 950) := by positivity
    linarith [hSumB.2.1]
  have hDimEq : (Binary64.ofUInt64 d.toUInt64).Finite ∧
      numerical64 (Binary64.ofUInt64 d.toUInt64) = (d : ℚ) := by
    have hU64 : UInt64.size = 2 ^ 64 := rfl
    have hdEq : d.toUInt64.toNat = d := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' (by omega)]
    have hdLt : d.toUInt64.toNat < 2 ^ 53 := by omega
    have hFin : (Binary64.ofUInt64 d.toUInt64).Finite := by
      unfold Binary64.Finite Binary64.magnitude
      rw [UInt64.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_left (ofUInt64_word_bound d.toUInt64 hdLt)
    exact ⟨hFin, by rw [numerical64_ofUInt64 d.toUInt64 hdLt, hdEq]⟩
  have hMean := binary64_div_finite_error (rmsSumSq64 x) (Binary64.ofUInt64 d.toUInt64)
    hSumB.1 hDimEq.1 (by rw [hDimEq.2]; exact ne_of_gt hdPosQ) (by
      rw [hDimEq.2, abs_of_nonneg (div_nonneg hSumNN (le_of_lt hdPosQ)), div_le_iff₀ hdPosQ]
      linarith [hSumB.2.2])
  have hMeanHi : numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 d.toUInt64)) ≤ 1 / 5 := by
    have h1 := (abs_le.mp hMean.2).2
    rw [hDimEq.2] at h1
    have hDiv : numerical64 (rmsSumSq64 x) / (d : ℚ) ≤ 9 / 64 + 1 / 100000000 := by
      rw [div_le_iff₀ hdPosQ]; linarith [hSumB.2.2]
    linarith
  have hMeanNN : 0 ≤ numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 d.toUInt64)) := by
    have hM := roundNearestEven_mono Format.binary64
      (show (0 : ℝ) ≤ (numerical64 (rmsSumSq64 x) : ℝ) /
          (numerical64 (Binary64.ofUInt64 d.toUInt64) : ℝ) by
        exact_mod_cast div_nonneg hSumNN (by rw [hDimEq.2]; exact le_of_lt hdPosQ))
    rw [← binary64_div_roundNearestEven _ _ hSumB.1 hDimEq.1
      (by rw [hDimEq.2]; exact ne_of_gt hdPosQ) hMean.1, roundNearestEven_zero] at hM
    exact_mod_cast hM
  have hEpsHi : numerical32 eps.value ≤ 1 := by
    have := (numerical32_order eps.value rmsEpsRange.upper eps.legal.1 rmsEpsRange.upperFinite).mpr
      eps.legal.2.2
    simpa [rmsEpsRange, binary32_one_numerical] using this
  have hEpsLo : 0 ≤ numerical32 eps.value := by
    have hL := (numerical32_order rmsEpsRange.lower eps.value
      rmsEpsRange.lowerFinite eps.legal.1).mpr eps.legal.2.1
    have hLv : (0 : ℚ) ≤ numerical32 rmsEpsRange.lower := by
      change (0 : ℚ) ≤ (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-57 : Int); norm_num
    linarith
  set rad := rmsMeanSqPlusEps64 x hdPos eps
  have hRadAdd := binary64_add_finite_error _ (Conversion.widen eps.value)
    hMean.1 (Conversion.widen_finite _ eps.legal.1) (by
      rw [numerical_widen_exact _ eps.legal.1, abs_of_nonneg (by linarith)]; linarith)
  have hRadHi : numerical64 rad ≤ 6 / 5 + 1 / 100000 := by
    have h1 := (abs_le.mp hRadAdd.2).2
    rw [numerical_widen_exact _ eps.legal.1] at h1
    change numerical64 ((rmsSumSq64 x).div _ |>.add (Conversion.widen eps.value)) ≤ _
    linarith
  have hRadNN : 0 ≤ numerical64 rad := by
    change 0 ≤ numerical64 ((rmsSumSq64 x).div _ |>.add (Conversion.widen eps.value))
    have hM := roundNearestEven_mono Format.binary64 (show (0 : ℝ) ≤
      (numerical64 ((rmsSumSq64 x).div _) : ℝ) +
        (numerical64 (Conversion.widen eps.value) : ℝ) by
        rw [numerical_widen_exact _ eps.legal.1]; exact_mod_cast (by linarith))
    rw [← binary64_add_roundNearestEven _ _ hMean.1 (Conversion.widen_finite _ eps.legal.1)
      hRadAdd.1, roundNearestEven_zero] at hM
    exact_mod_cast hM
  have hRadLo : (1 / 1000 : ℚ) ≤ numerical64 rad := by
    have hML : (1 / 950 : ℚ) - 1 / 34359738368 ≤
        numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 d.toUInt64)) := by
      have hT := (abs_le.mp hMean.2).1; rw [hDimEq.2] at hT
      have hDiv : (1 / 950 : ℚ) ≤ numerical64 (rmsSumSq64 x) / (d : ℚ) := by
        rw [le_div_iff₀ hdPosQ]; linarith [hSumB.2.1]
      linarith
    have hT := (abs_le.mp hRadAdd.2).1; rw [numerical_widen_exact _ eps.legal.1] at hT
    change (1 / 1000 : ℚ) ≤
      numerical64 ((rmsSumSq64 x).div _ |>.add (Conversion.widen eps.value))
    linarith
  have hSmall : rad.less rmsScaleThreshold64 = true := by
    have hThF : rmsScaleThreshold64.Finite := by decide
    have hThV : numerical64 rmsScaleThreshold64 = (2 : ℚ) ^ (120 : Int) := by
      change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (68 : Int) = (2 : ℚ) ^ (120 : Int)
      norm_num
    rw [numerical64_less rad rmsScaleThreshold64 hRadAdd.1 hThF, decide_eq_true_eq, hThV]
    linarith [show (2 : ℚ) ^ (120 : Int) ≥ 100 by norm_num]
  have hDenomEq :
      rmsDenom64 x hdPos eps = Conversion.widen (Portable.sqrt (Conversion.narrow rad)) := by
    unfold rmsDenom64 rmsDenomOfRad64; rw [hSmall]; rfl
  have hNRad := narrow_error_of_abs_le rad hRadAdd.1 (by rw [abs_of_nonneg hRadNN]; linarith)
  have hNRadLo : (1 / 1024 : ℚ) ≤ numerical32 (Conversion.narrow rad) := by
    linarith [(abs_le.mp hNRad.2).1]
  have hNRadHi : numerical32 (Conversion.narrow rad) ≤ 5 / 4 := by
    linarith [(abs_le.mp hNRad.2).2]
  have hSqF := sqrt_finite (Conversion.narrow rad) hNRad.1 (by linarith)
  have hSqLo : (1 / 33 : ℚ) ≤ numerical32 (Portable.sqrt (Conversion.narrow rad)) := by
    have h1 := sqrt_mono ⟨0x3a800000⟩ (Conversion.narrow rad) (by decide) hNRad.1
      (by change (0 : ℚ) ≤ (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-33 : Int); norm_num)
      (by change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-33 : Int) ≤ _; norm_num; exact hNRadLo)
    have hSE := sqrt_error ⟨0x3a800000⟩ (by decide)
      (by change (0 : ℚ) ≤ (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-33 : Int); norm_num)
    have h1024 : numerical32 ⟨0x3a800000⟩ = 1 / 1024 := by
      change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-33 : Int) = 1 / 1024; norm_num
    have hSqrt32 : Real.sqrt (numerical32 ⟨0x3a800000⟩ : ℝ) = 1 / 32 := by
      have hSq : (1 / 1024 : ℝ) = (1 / 32 : ℝ) ^ 2 := by norm_num
      rw [h1024]; push_cast; rw [hSq, Real.sqrt_sq (by norm_num)]
    have hUlp := ulp_zpow Format.binary32 (-5)
    have hUlpV : ulp Format.binary32 (1 / 32 : ℝ) = (2 : ℝ) ^ (-28 : Int) := by
      simpa [show (2 : ℝ) ^ (-5 : Int) = 1 / 32 by norm_num,
        Format.targetExponent, Format.mantissaBits, Format.minExponent] using hUlp
    have hErr := hSE.2.2
    rw [hSqrt32, hUlpV] at hErr
    have hLoR :
        ((1 / 33 : ℚ) : ℝ) ≤ (numerical32 (Portable.sqrt ⟨0x3a800000⟩) : ℝ) := by
      push_cast
      linarith [(abs_le.mp hErr).1, show (2 : ℝ) ^ (-28 : Int) / 2 ≤ 1 / 1000000 by norm_num]
    have hLoQ : (1 / 33 : ℚ) ≤ numerical32 (Portable.sqrt ⟨0x3a800000⟩) := by
      exact_mod_cast hLoR
    linarith
  have hSqHi : numerical32 (Portable.sqrt (Conversion.narrow rad)) ≤ 6 / 5 := by
    have h1 := sqrt_mono (Conversion.narrow rad) ⟨0x3fa00000⟩ hNRad.1 (by decide) (by linarith)
      (by change _ ≤ (1 : ℚ) * 10485760 * (2 : ℚ) ^ (-23 : Int); norm_num; exact hNRadHi)
    have hSE := sqrt_error ⟨0x3fa00000⟩ (by decide)
      (by change (0 : ℚ) ≤ (1 : ℚ) * 10485760 * (2 : ℚ) ^ (-23 : Int); norm_num)
    have h54 : numerical32 ⟨0x3fa00000⟩ = 5 / 4 := by
      change (1 : ℚ) * 10485760 * (2 : ℚ) ^ (-23 : Int) = 5 / 4; norm_num
    have hSqrtHi : Real.sqrt (numerical32 ⟨0x3fa00000⟩ : ℝ) ≤ 115 / 100 := by
      rw [h54]; push_cast
      have hSq : (5 / 4 : ℝ) ≤ (115 / 100 : ℝ) ^ 2 := by norm_num
      have := Real.sqrt_le_sqrt hSq
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hUlp := ulp_mono Format.binary32 (Real.sqrt_nonneg _)
      (le_trans hSqrtHi (by norm_num : (115 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : Int)))
    rw [ulp_zpow] at hUlp
    norm_num [Format.targetExponent, Format.mantissaBits, Format.minExponent] at hUlp
    have hErr := hSE.2.2
    have hHiR : (numerical32 (Portable.sqrt ⟨0x3fa00000⟩) : ℝ) ≤ ((6 / 5 : ℚ) : ℝ) := by
      push_cast
      have h2 := le_trans hErr (div_le_div_of_nonneg_right hUlp (by norm_num))
      linarith [(abs_le.mp h2).2, show (2 : ℝ) ^ (-22 : Int) / 2 ≤ 1 / 100000 by norm_num]
    have hHiQ : numerical32 (Portable.sqrt ⟨0x3fa00000⟩) ≤ 6 / 5 := by exact_mod_cast hHiR
    linarith
  have hDenLo : (1 / 33 : ℚ) ≤ numerical64 (rmsDenom64 x hdPos eps) := by
    rw [hDenomEq, numerical_widen_exact _ hSqF]; exact hSqLo
  have hDenHi : numerical64 (rmsDenom64 x hdPos eps) ≤ 6 / 5 := by
    rw [hDenomEq, numerical_widen_exact _ hSqF]; exact hSqHi
  exact rmsNorm_from_denom_bounds hdPos eps x (rmsDenom64 x hdPos eps) rfl
    hDenom.1 hDenLo hDenHi hx hRatio

theorem portableTanh_abs_ge_of_ge {x : Binary32} (hx : x.Finite) {c : ℚ}
    (hc0 : 0 ≤ c) (hGe : c ≤ |numerical32 x|) :
    c / (1 + c) - 1 / 1000000 ≤ |numerical32 (Portable.tanh x)| := by
  have hT := tanh_error x hx
  have hReal : (c : ℝ) / (1 + (c : ℝ)) ≤ |realTanh (numerical32 x : ℝ)| := by
    rw [realTanh_abs_eq]
    have hGeR : (c : ℝ) ≤ |(numerical32 x : ℝ)| := by exact_mod_cast hGe
    have hL := realTanh_lower_ratio |(numerical32 x : ℝ)| (abs_nonneg _)
    have hMono : (c : ℝ) / (1 + (c : ℝ)) ≤
        |(numerical32 x : ℝ)| / (1 + |(numerical32 x : ℝ)|) := by
      have hc0R : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc0
      rw [div_le_div_iff₀ (by linarith) (by linarith [abs_nonneg (numerical32 x : ℝ)])]
      nlinarith
    linarith
  have hUlp : ulp Format.binary32 (realTanh (numerical32 x : ℝ)) ≤ (2 : ℝ) ^ (-23 : Int) := by
    rw [← ulp_abs]
    have hB : |realTanh (numerical32 x : ℝ)| ≤ 1 := by
      rw [abs_le]
      have hE : (0 : ℝ) < Real.exp (numerical32 x : ℝ) := Real.exp_pos _
      have hEN : (0 : ℝ) < Real.exp (-(numerical32 x : ℝ)) := Real.exp_pos _
      unfold realTanh; constructor
      · rw [le_div_iff₀ (by linarith)]; linarith
      · rw [div_le_iff₀ (by linarith)]; linarith
    have hz := ulp_zpow Format.binary32 0
    rw [zpow_zero] at hz
    exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) hB) (le_of_eq hz)
  have hTri := abs_sub_abs_le_abs_sub (realTanh (numerical32 x : ℝ))
    (numerical32 (Portable.tanh x) : ℝ)
  rw [abs_sub_comm] at hTri
  have hErrLe : |(numerical32 (Portable.tanh x) : ℝ) - realTanh (numerical32 x : ℝ)| ≤
      1 / 1000000 := by
    have h1 := hT.2.2.2.1
    have h2 :
        ((1 / 2 : ℝ) + (2 : ℝ) ^ (-14 : Int)) * (2 : ℝ) ^ (-23 : Int) ≤ 1 / 1000000 := by
      norm_num
    have hC : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-14 : Int) := by positivity
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hUlp hC) h2)
  have hR :
      ((c / (1 + c) - 1 / 1000000 : ℚ) : ℝ) ≤ (|numerical32 (Portable.tanh x)| : ℝ) := by
    push_cast; linarith
  exact_mod_cast hR

theorem initial_trunk_hidden_all_bounded (cfg : AgentConfig)
    (hAct : cfg.trunkCfg.activation = .tanh) (seed : UInt64)
    (x xN : Vector Binary32 cfg.trunkShape.inputDim)
    (hxNEq : rmsNorm x cfg.trunkShape.inputPos cfg.trunkCfg.rmsEps = xN)
    (hNorm : ∀ j : Fin cfg.trunkShape.inputDim, (xN[j]).Finite ∧ |numerical32 xN[j]| ≤ 15) :
    ∀ i : Fin cfg.trunkShape.hiddenDim,
      ((forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden[i]).Finite ∧
      |numerical32 (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden[i]| ≤
        1 := fun i => by
  have hEq : (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden[i] =
      Portable.tanh (Conversion.narrow
        ((dot64 (State.initial cfg seed).trunk.wIn[i] xN).add
          (Conversion.widen ((State.initial cfg seed).trunk.bHidden[i]).value))) := by
    unfold forwardWithCache; dsimp only
    change (Vector.ofFn _).get i = _
    rw [vec_get_ofFn, hAct, hxNEq]
    simp only [Activation.apply]
  have hBi0 : (State.initial cfg seed).trunk.bHidden[i] = CompactTrunk.zeroWeight := by
    have hEqB := (State.initial_trunkZeroBias cfg seed).1
    change (State.initial cfg seed).trunk.bHidden.get i = CompactTrunk.zeroWeight
    rw [hEqB, vec_get_replicate]
  have hPreFin : (Conversion.narrow ((dot64 (State.initial cfg seed).trunk.wIn[i] xN).add
      (Conversion.widen CompactTrunk.zeroWeight.value))).Finite := by
    have hInLe : cfg.trunkShape.inputDim ≤ 128 := cfg.rtuFeatureDimBound
    have hDotF := dot64_bounded_of_le hInLe
      (State.initial cfg seed).trunk.wIn[i] xN (fun j => by
        obtain ⟨w, hw⟩ := State.initial_trunk_wIn_entry cfg seed i j
        rw [hw]; split
        · rw [v2DiagTrunkWeight_abs]
        · linarith [v2OffDiagInWeight_abs w]) hNorm
    have hA := b64_add_zero_r (dot64 (State.initial cfg seed).trunk.wIn[i] xN)
      (Conversion.widen CompactTrunk.zeroWeight.value) hDotF.1
      widenZeroWeight_fin widenZeroWeight_num (by linarith [hDotF.2])
    exact narrow_finite_of_abs_lt _ hA.1 (by
      have hR : ((|numerical64 ((dot64 (State.initial cfg seed).trunk.wIn[i] xN).add
          (Conversion.widen CompactTrunk.zeroWeight.value))| : ℚ) : ℝ) ≤
          ((3000 : ℚ) : ℝ) := by
        rw [hA.2]; exact_mod_cast hDotF.2
      push_cast at hR
      have hLim : (3000 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
        norm_num
      linarith)
  rw [hEq, hBi0]
  exact ⟨tanh_finite _ hPreFin, abs_le.mpr (tanh_bounds _ hPreFin)⟩

theorem initial_trunk_hidden0_lower (cfg : AgentConfig)
    (hAct : cfg.trunkCfg.activation = .tanh) (seed : UInt64)
    (x xN : Vector Binary32 cfg.trunkShape.inputDim)
    (hxNEq : rmsNorm x cfg.trunkShape.inputPos cfg.trunkCfg.rmsEps = xN)
    (hNorm : (∀ j : Fin cfg.trunkShape.inputDim,
        (xN[j]).Finite ∧ |numerical32 xN[j]| ≤ 15) ∧
      (1 / 40 : ℚ) ≤ |numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩)| ∧
      (∀ j : Fin cfg.trunkShape.inputDim,
        |numerical32 xN[j]| ≤
          (38 / 10 : ℚ) * |numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩)|)) :
    (1 / 82 : ℚ) ≤
      |numerical32 ((forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden.get
        ⟨0, cfg.trunkShape.hiddenPos⟩)| := by
  let in0 : Fin cfg.trunkShape.inputDim := ⟨0, cfg.trunkShape.inputPos⟩
  let hid0 : Fin cfg.trunkShape.hiddenDim := ⟨0, cfg.trunkShape.hiddenPos⟩
  have hWIn0 : |numerical32 (((State.initial cfg seed).trunk.wIn[hid0]).get in0).value| = 1 := by
    obtain ⟨w, hw⟩ := State.initial_trunk_wIn_entry cfg seed hid0 in0
    change |numerical32 (((State.initial cfg seed).trunk.wIn[hid0])[in0]).value| = 1
    have hEqV : (hid0.val == in0.val) = true := rfl
    rw [hw, hEqV]; simp only [↓reduceIte]; exact v2DiagTrunkWeight_abs w
  have hWInOff : ∀ j : Fin cfg.trunkShape.inputDim, j ≠ in0 →
      |numerical32 (((State.initial cfg seed).trunk.wIn[hid0])[j]).value| ≤ 1 / 1024 :=
    fun j hNe => by
      obtain ⟨w, hw⟩ := State.initial_trunk_wIn_entry cfg seed hid0 j
      have hNeV : (hid0.val == j.val) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hNe (Fin.ext h.symm))
      rw [hw]; simp only [hNeV, Bool.false_eq_true, ↓reduceIte]; exact v2OffDiagInWeight_abs w
  have hInLe : cfg.trunkShape.inputDim ≤ 128 := cfg.rtuFeatureDimBound
  have hDotIn := dot64_diag_dom_row0 cfg.trunkShape.inputPos hInLe
    (State.initial cfg seed).trunk.wIn[hid0] xN (1 / 1024) 15
    ((1 / 1024 : ℚ) * ((38 / 10 : ℚ) * |numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩)|))
    (by norm_num) (by norm_num) hWIn0 hWInOff hNorm.1 (fun j hNe =>
      mul_le_mul (hWInOff j hNe) (hNorm.2.2 j) (abs_nonneg _) (by norm_num))
  have hB0 : (State.initial cfg seed).trunk.bHidden[hid0] = CompactTrunk.zeroWeight := by
    have hEq := (State.initial_trunkZeroBias cfg seed).1
    change ((State.initial cfg seed).trunk.bHidden.get hid0) = CompactTrunk.zeroWeight
    rw [hEq, vec_get_replicate]
  have hdQ : ((cfg.trunkShape.inputDim - 1 : Nat) : ℚ) ≤ 127 := by
    exact_mod_cast (by omega : cfg.trunkShape.inputDim - 1 ≤ 127)
  have hx0Le : |numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩)| ≤ 15 := (hNorm.1 in0).2
  have hx0Ge :
      (1 / 40 : ℚ) ≤ |numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩)| := hNorm.2.1
  have hDotHi : |numerical64 (dot64 (State.initial cfg seed).trunk.wIn[hid0] xN)| ≤ 30 := by
    have hR : ((cfg.trunkShape.inputDim - 1 : Nat) : ℚ) *
        ((1 / 1024 : ℚ) *
          ((38 / 10 : ℚ) * |numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩)|)) ≤
        127 * ((1 / 1024 : ℚ) * ((38 / 10 : ℚ) * 15)) :=
      mul_le_mul hdQ
        (by linarith [abs_nonneg (numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩))])
        (by positivity) (by norm_num)
    linarith [hDotIn.2.2]
  have hDotLo :
      (1 / 78 : ℚ) ≤ |numerical64 (dot64 (State.initial cfg seed).trunk.wIn[hid0] xN)| := by
    have hR : ((cfg.trunkShape.inputDim - 1 : Nat) : ℚ) *
        ((1 / 1024 : ℚ) *
          ((38 / 10 : ℚ) * |numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩)|)) ≤
        127 * ((1 / 1024 : ℚ) * ((38 / 10 : ℚ) *
          |numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩)|)) :=
      mul_le_mul_of_nonneg_right hdQ (by positivity)
    linarith [hDotIn.2.1]
  have hAdd := b64_add_zero_r (dot64 (State.initial cfg seed).trunk.wIn[hid0] xN)
    (Conversion.widen CompactTrunk.zeroWeight.value) hDotIn.1
    widenZeroWeight_fin widenZeroWeight_num (by linarith)
  have hN := narrow_error_of_abs_le_30 _ hAdd.1 (by rw [hAdd.2]; exact hDotHi)
  have hS64Lo : (1 / 78 : ℚ) ≤
      |numerical64 ((dot64 (State.initial cfg seed).trunk.wIn[hid0] xN).add
        (Conversion.widen CompactTrunk.zeroWeight.value))| := by
    rw [hAdd.2]; exact hDotLo
  have hPreLo : (1 / 80 : ℚ) ≤ |numerical32 (Conversion.narrow
      ((dot64 (State.initial cfg seed).trunk.wIn[hid0] xN).add
        (Conversion.widen CompactTrunk.zeroWeight.value)))| := by
    have hT := abs_sub_abs_le_abs_sub
      (numerical64 ((dot64 (State.initial cfg seed).trunk.wIn[hid0] xN).add
        (Conversion.widen CompactTrunk.zeroWeight.value)))
      (numerical32 (Conversion.narrow ((dot64 (State.initial cfg seed).trunk.wIn[hid0] xN).add
        (Conversion.widen CompactTrunk.zeroWeight.value))))
    rw [abs_sub_comm] at hT
    linarith [hN.2]
  have hEq : (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden.get hid0 =
      Portable.tanh (Conversion.narrow ((dot64 (State.initial cfg seed).trunk.wIn[hid0] xN).add
        (Conversion.widen CompactTrunk.zeroWeight.value))) := by
    unfold forwardWithCache; dsimp only
    rw [vec_get_ofFn, hAct, hxNEq, hB0]
    simp only [Activation.apply]
  rw [hEq]
  have hT := portableTanh_abs_ge_of_ge hN.1 (by norm_num) hPreLo
  linarith

theorem initial_trunk_output0_lower (cfg : AgentConfig) (seed : UInt64)
    (x : Vector Binary32 cfg.trunkShape.inputDim)
    (hidden : Vector Binary32 cfg.trunkShape.hiddenDim)
    (hHidEq : (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden = hidden)
    (hHid0 : (1 / 82 : ℚ) ≤ |numerical32 (hidden.get ⟨0, cfg.trunkShape.hiddenPos⟩)|)
    (hHidB : ∀ i : Fin cfg.trunkShape.hiddenDim,
      (hidden[i]).Finite ∧ |numerical32 hidden[i]| ≤ 1) :
    ((forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).output.get
      ⟨0, cfg.trunkShape.outputPos⟩).Finite ∧
      (1 / 250 : ℚ) ≤
        |numerical32 ((forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).output.get
          ⟨0, cfg.trunkShape.outputPos⟩)| := by
  let hid0 : Fin cfg.trunkShape.hiddenDim := ⟨0, cfg.trunkShape.hiddenPos⟩
  let out0 : Fin cfg.trunkShape.outputDim := ⟨0, cfg.trunkShape.outputPos⟩
  have hWOut0 :
      |numerical32 (((State.initial cfg seed).trunk.wOut[out0]).get hid0).value| = 1 := by
    obtain ⟨w, hw⟩ := State.initial_trunk_wOut_entry cfg seed out0 hid0
    change |numerical32 (((State.initial cfg seed).trunk.wOut[out0])[hid0]).value| = 1
    have hEqV : (out0.val == hid0.val) = true := rfl
    rw [hw, hEqV]; simp only [↓reduceIte]; exact v2DiagTrunkWeight_abs w
  have hWOutOff : ∀ i : Fin cfg.trunkShape.hiddenDim, i ≠ hid0 →
      |numerical32 (((State.initial cfg seed).trunk.wOut[out0])[i]).value| ≤ 1 / 8192 :=
    fun i hNe => by
      obtain ⟨w, hw⟩ := State.initial_trunk_wOut_entry cfg seed out0 i
      have hNeV : (out0.val == i.val) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hNe (Fin.ext h.symm))
      rw [hw]; simp only [hNeV, Bool.false_eq_true, ↓reduceIte]; exact v2OffDiagOutWeight_abs w
  have hHidLe64 : cfg.trunkShape.hiddenDim ≤ 64 := by
    have h := cfg.trunkHiddenBound
    have hMax : maxTrunkHidden = 64 := rfl
    change cfg.trunkShape.hiddenDim ≤ maxTrunkHidden at h
    omega
  have hDotOut := dot64_diag_dom_row0 cfg.trunkShape.hiddenPos
    (Nat.le_trans hHidLe64 (by decide))
    (State.initial cfg seed).trunk.wOut[out0] hidden (1 / 8192) 1 (1 / 8192)
    (by norm_num) (by norm_num) hWOut0 hWOutOff hHidB (fun i hNe => by
      have hM := mul_le_mul (hWOutOff i hNe) (hHidB i).2 (abs_nonneg _) (by norm_num)
      linarith)
  have hEq : (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).output.get out0 =
      Conversion.narrow ((dot64 (State.initial cfg seed).trunk.wOut[out0] hidden).add
        (Conversion.widen ((State.initial cfg seed).trunk.bOut[out0]).value)) := by
    unfold forwardWithCache; dsimp only
    rw [vec_get_ofFn]
    have hHE : (Vector.ofFn fun i : Fin cfg.trunkShape.hiddenDim =>
        cfg.trunkCfg.activation.apply (Conversion.narrow
          ((dot64 (State.initial cfg seed).trunk.wIn[i]
            (rmsNorm x cfg.trunkShape.inputPos cfg.trunkCfg.rmsEps)).add
          (Conversion.widen ((State.initial cfg seed).trunk.bHidden[i]).value)))) = hidden :=
      hHidEq
    rw [hHE]
  rw [hEq]
  have hB0 : (State.initial cfg seed).trunk.bOut[out0] = CompactTrunk.zeroWeight := by
    have hEqB := (State.initial_trunkZeroBias cfg seed).2.1
    change (State.initial cfg seed).trunk.bOut.get out0 = CompactTrunk.zeroWeight
    rw [hEqB, vec_get_replicate]
  rw [hB0]
  have hdQ : ((cfg.trunkShape.hiddenDim - 1 : Nat) : ℚ) ≤ 63 := by
    exact_mod_cast (by omega : cfg.trunkShape.hiddenDim - 1 ≤ 63)
  have h1 : ((cfg.trunkShape.hiddenDim - 1 : Nat) : ℚ) * (1 / 8192) ≤ 63 / 8192 := by linarith
  have hLo64 : (1 / 240 : ℚ) ≤
      |numerical64 (dot64 (State.initial cfg seed).trunk.wOut[out0] hidden)| := by
    linarith [hDotOut.2.1]
  have hHi64 : |numerical64 (dot64 (State.initial cfg seed).trunk.wOut[out0] hidden)| ≤ 2 := by
    have hH0 : |numerical32 (hidden.get ⟨0, cfg.trunkShape.hiddenPos⟩)| ≤ 1 := (hHidB hid0).2
    linarith [hDotOut.2.2]
  have hAdd := b64_add_zero_r (dot64 (State.initial cfg seed).trunk.wOut[out0] hidden)
    (Conversion.widen CompactTrunk.zeroWeight.value) hDotOut.1
    widenZeroWeight_fin widenZeroWeight_num (by linarith)
  have hN := narrow_error_of_abs_le _ hAdd.1 (by rw [hAdd.2]; linarith)
  have hAddLo : (1 / 240 : ℚ) ≤
      |numerical64 ((dot64 (State.initial cfg seed).trunk.wOut[out0] hidden).add
        (Conversion.widen CompactTrunk.zeroWeight.value))| := by
    rw [hAdd.2]; exact hLo64
  have hT := abs_sub_abs_le_abs_sub
    (numerical64 ((dot64 (State.initial cfg seed).trunk.wOut[out0] hidden).add
      (Conversion.widen CompactTrunk.zeroWeight.value)))
    (numerical32 (Conversion.narrow ((dot64 (State.initial cfg seed).trunk.wOut[out0] hidden).add
      (Conversion.widen CompactTrunk.zeroWeight.value))))
  rw [abs_sub_comm] at hT
  exact ⟨hN.1, by linarith [hN.2]⟩

theorem initial_trunk_forward_sensitive (cfg : AgentConfig)
    (hAct : cfg.trunkCfg.activation = .tanh) (seed : UInt64)
    (x : Vector Binary32 cfg.trunkShape.inputDim)
    (hx : ∀ j : Fin cfg.trunkShape.inputDim,
      (x[j]).Finite ∧ (1 / 30 : ℚ) ≤ |numerical32 x[j]| ∧ |numerical32 x[j]| ≤ 3 / 8)
    (hRatio : ∀ j : Fin cfg.trunkShape.inputDim,
      |numerical32 x[j]| ≤
        (37 / 10 : ℚ) * |numerical32 (x.get ⟨0, cfg.trunkShape.inputPos⟩)|) :
    let out0 := (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).output.get
      ⟨0, cfg.trunkShape.outputPos⟩
    (1 / 256 : ℚ) ≤
      |numerical32 (Bounded32.project unitSigned (Portable.tanh out0)).value| := by
  have hNorm := rmsNorm_singleToken_bounds cfg.trunkShape.inputPos cfg.rtuFeatureDimBound
    cfg.trunkCfg.rmsEps x hx hRatio
  have hHid0 := initial_trunk_hidden0_lower cfg hAct seed x _ rfl hNorm
  have hHidB := initial_trunk_hidden_all_bounded cfg hAct seed x _ rfl hNorm.1
  have hOut0 := initial_trunk_output0_lower cfg seed x _ rfl hHid0 hHidB
  set out0 := (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).output.get
    ⟨0, cfg.trunkShape.outputPos⟩
  have hTF := tanh_finite out0 hOut0.1
  have hTB := tanh_bounds out0 hOut0.1
  have hCont : unitSigned.Contains (Portable.tanh out0) :=
    unitSigned_contains_of_bounds (Portable.tanh out0) hTF hTB.1 hTB.2
  dsimp only
  change (1 / 256 : ℚ) ≤ |numerical32 (unitSigned.saturate (Portable.tanh out0))|
  rw [unitSigned.saturate_identity _ hCont]
  have hT := portableTanh_abs_ge_of_ge hOut0.1 (by norm_num) hOut0.2
  linarith

end AcornVerif.V2.AgentV2SensitivityTrunk
