module

public import AcornVerif.V2.AgentV2Frame2Float
public import AcornVerif.V2.AgentV2CapacityMemory
public import AcornVerif.V2.AgentV2CapacityTenDoorSarsa

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityTenDoorPlanner

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire
open Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.CompactTrunk
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Float
open AcornVerif.V2.AgentV2CapacityMemory AcornVerif.V2.AgentV2CapacityTenDoorSarsa
open Float.Model (Format)

private theorem b32_eq_one_of_num10 (x : Binary32) (hF : x.Finite) (h1 : numerical32 x = 1) :
    x = Binary32.one :=
  b32_eq_of_num_nonzero10 x Binary32.one hF binary32_one_finite
    (h1.trans binary32_one_numerical.symm) (by rw [h1]; exact one_ne_zero)

private theorem rewardRange_lo_nonpos10 : numerical32 rewardRange.lower ≤ 0 := by
  rw [rewardRange_bounds.1]; exact q_neg_nat_le_zero10 64

private theorem rewardRange_hi_nonneg10 : 0 ≤ numerical32 rewardRange.upper := by
  rw [rewardRange_bounds.2]; exact Nat.cast_nonneg 64

private theorem b64_add_00 : binary64Zero.add binary64Zero = binary64Zero := by decide
private theorem b64_add_01 : binary64Zero.add binary64One = binary64One := by decide
private theorem b64_add_10 : binary64One.add binary64Zero = binary64One := by decide
private theorem b64_one_not_less_one10 : binary64One.less binary64One = false := by decide

private theorem widen_oneUnit10 : Conversion.widen oneUnit.value = binary64One := by decide
private theorem widen_zeroUnit10 : Conversion.widen zeroUnit.value = binary64Zero := by decide

private theorem policySum_oneHot_fold {n : Nat} (tgt : Fin n)
    (pol : Vector UnitProb n)
    (hPol : ∀ a : Fin n, pol.get a = if a.val = tgt.val then oneUnit else zeroUnit) :
    ∀ (xs : List (Fin n)), xs.Nodup →
      (tgt ∉ xs →
        xs.foldl (fun acc a => acc.add (Conversion.widen (pol.get a).value)) binary64Zero =
          binary64Zero ∧
        xs.foldl (fun acc a => acc.add (Conversion.widen (pol.get a).value)) binary64One =
          binary64One) ∧
      (tgt ∈ xs →
        xs.foldl (fun acc a => acc.add (Conversion.widen (pol.get a).value)) binary64Zero =
          binary64One)
  | [], _ => ⟨fun _ => ⟨rfl, rfl⟩, fun h => nomatch h⟩
  | x :: rest, hNd => by
    obtain ⟨hNotIn, hRestNd⟩ := List.nodup_cons.mp hNd
    have ih := policySum_oneHot_fold tgt pol hPol rest hRestNd
    constructor
    · intro hOut
      have hNe : x.val ≠ tgt.val := fun he => hOut (by rw [← Fin.ext he]; exact .head _)
      have hOutRest : tgt ∉ rest := fun hm => hOut (.tail _ hm)
      have hPx : Conversion.widen (pol.get x).value = binary64Zero := by
        rw [hPol x, ite_eq_right hNe, widen_zeroUnit10]
      simp only [List.foldl_cons, hPx, b64_add_00, b64_add_10]
      exact ih.1 hOutRest
    · intro hIn
      by_cases hEq : x = tgt
      · subst hEq
        have hPx : Conversion.widen (pol.get x).value = binary64One := by
          rw [hPol x, ite_eq_left rfl, widen_oneUnit10]
        simp only [List.foldl_cons, hPx, b64_add_01]
        exact (ih.1 hNotIn).2
      · have hNe : x.val ≠ tgt.val := fun he => hEq (Fin.ext he)
        have hInRest : tgt ∈ rest := by
          rcases List.mem_cons.mp hIn with rfl | hr
          · exact absurd rfl hEq
          · exact hr
        have hPx : Conversion.widen (pol.get x).value = binary64Zero := by
          rw [hPol x, ite_eq_right hNe, widen_zeroUnit10]
        simp only [List.foldl_cons, hPx, b64_add_00]
        exact ih.2 hInRest

private theorem weightedScalar_oneHot_fold {n : Nat} (tgt : Fin n)
    (pol : Vector UnitProb n)
    (hPol : ∀ a : Fin n, pol.get a = if a.val = tgt.val then oneUnit else zeroUnit)
    (read : Fin n → Binary32) (hFin : ∀ a : Fin n, (read a).Finite)
    (hB : ∀ a : Fin n, |numerical32 (read a)| ≤ 100) :
    ∀ (xs : List (Fin n)), xs.Nodup →
      (tgt ∉ xs → ∀ (acc : Binary64) (v : ℚ),
        acc.Finite → numerical64 acc = v → |v| ≤ 100 →
        let out := xs.foldl (fun a idx =>
          a.add ((Conversion.widen (pol.get idx).value).mul (Conversion.widen (read idx)))) acc
        out.Finite ∧ numerical64 out = v) ∧
      (tgt ∈ xs → ∀ (acc : Binary64), acc.Finite → numerical64 acc = 0 →
        let out := xs.foldl (fun a idx =>
          a.add ((Conversion.widen (pol.get idx).value).mul (Conversion.widen (read idx)))) acc
        out.Finite ∧ numerical64 out = numerical32 (read tgt))
  | [], _ => ⟨fun _ _ _ hF hV _ => ⟨hF, hV⟩, fun h => nomatch h⟩
  | x :: rest, hNd => by
    obtain ⟨hNotIn, hRestNd⟩ := List.nodup_cons.mp hNd
    have ih := weightedScalar_oneHot_fold tgt pol hPol read hFin hB rest hRestNd
    constructor
    · intro hOut acc v hF hV hVB
      have hNe : x.val ≠ tgt.val := fun he => hOut (by rw [← Fin.ext he]; exact .head _)
      have hOutRest : tgt ∉ rest := fun hm => hOut (.tail _ hm)
      have hPx : Conversion.widen (pol.get x).value = binary64Zero := by
        rw [hPol x, ite_eq_right hNe, widen_zeroUnit10]
      have hRx := Conversion.widen_finite _ (hFin x)
      have hMul := b64_mul_zero_l binary64Zero _ b64_zero_fin hRx b64_zero_num
      have hAdd := b64_add_zero_r acc _ hF hMul.1 hMul.2
        (by rw [hV]; exact hVB.trans (q_nat_le10 100 1000000 rfl))
      simp only [List.foldl_cons, hPx]
      exact ih.1 hOutRest _ v hAdd.1 (hAdd.2.trans hV) hVB
    · intro hIn acc hF h0
      by_cases hEq : x = tgt
      · subst hEq
        have hPx : Conversion.widen (pol.get x).value = binary64One := by
          rw [hPol x, ite_eq_left rfl, widen_oneUnit10]
        have hRx := Conversion.widen_finite _ (hFin x)
        have hRxN := numerical_widen_exact _ (hFin x)
        have hRxB : |numerical32 (read x)| ≤ 1000 := (hB x).trans (q_nat_le10 100 1000 rfl)
        have hMul := b64_mul_one_l _ hRx (by rw [hRxN]; exact hRxB)
        have hAdd := b64_add_zero_l acc _ hF hMul.1 h0 (by rw [hMul.2, hRxN]; exact hRxB)
        simp only [List.foldl_cons, hPx]
        exact ih.1 hNotIn _ (numerical32 (read x)) hAdd.1 (hAdd.2.trans (hMul.2.trans hRxN))
          (hB x)
      · have hNe : x.val ≠ tgt.val := fun he => hEq (Fin.ext he)
        have hInRest : tgt ∈ rest := by
          rcases List.mem_cons.mp hIn with rfl | hr
          · exact absurd rfl hEq
          · exact hr
        have hPx : Conversion.widen (pol.get x).value = binary64Zero := by
          rw [hPol x, ite_eq_right hNe, widen_zeroUnit10]
        have hRx := Conversion.widen_finite _ (hFin x)
        have hMul := b64_mul_zero_l binary64Zero _ b64_zero_fin hRx b64_zero_num
        have hAdd := b64_add_zero_zero10 acc _ hF hMul.1 h0 hMul.2
        simp only [List.foldl_cons, hPx]
        exact ih.2 hInRest _ hAdd.1 hAdd.2

theorem weightedScalar_oneHot10 (mask : ActionMask tenDoorCfg.maxActions)
    (opt : Fin tenDoorCfg.optionCount) (z : LatentVec tenDoorCfg.latentDim)
    (read : Fin 10 → Binary32) (hFin : ∀ a : Fin 10, (read a).Finite)
    (hB : ∀ a : Fin 10, |numerical32 (read a)| ≤ 100) :
    let pol : Vector UnitProb 10 := v2OptionPolicy tenDoorCfg mask opt z
    let pSum := (policySumCosted pol).val
    let ws := (weightedScalarCosted pol pSum read).val
    ws.Finite ∧
      numerical64 ws = numerical32 (read (v2OptionTargetAction tenDoorCfg mask opt)) := by
  intro pol pSum ws
  set tgt : Fin 10 := v2OptionTargetAction tenDoorCfg mask opt
  have hPol : ∀ a : Fin 10, pol.get a = if a.val = tgt.val then oneUnit else zeroUnit := fun a =>
    vec_get_ofFn (fun b : Fin 10 => if b.val = tgt.val then oneUnit else zeroUnit) a
  have hSumEq : pSum = binary64One := by
    dsimp only [pSum]; unfold policySumCosted
    rw [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.finRange_val, CostedWith.foldl_val]
    simp only [CostedWith.op_val]
    exact (policySum_oneHot_fold tgt pol hPol (List.finRange 10) (List.nodup_finRange 10)).2
      (List.mem_finRange tgt)
  have hNotLess : binary64One.less pSum = false := by rw [hSumEq]; exact b64_one_not_less_one10
  dsimp only [ws]; unfold weightedScalarCosted
  simp only [CostedWith.bind_val, CostedWith.finRange_val, CostedWith.foldl_val,
    CostedWith.op_val, hNotLess, Bool.false_eq_true, ↓reduceIte]
  exact (weightedScalar_oneHot_fold tgt pol hPol read hFin hB (List.finRange 10)
    (List.nodup_finRange 10)).2 (List.mem_finRange tgt) binary64Zero b64_zero_fin b64_zero_num

theorem smdpOptionModel10_expectedPredict_signed (m : SmdpOptionModel tenDoorCfg.latentDim 10)
    (mask : ActionMask tenDoorCfg.maxActions) (opt : Fin tenDoorCfg.optionCount)
    (z : LatentVec tenDoorCfg.latentDim) (hz : ZeroLatentVec z) (hit : Bool)
    (hRB : ∀ a : Fin 10, 0 ≤ hitSign hit * numerical32 (m.slices.get a).rewardBias.value)
    (hOB : ∀ (a : Fin 10) (i : Fin tenDoorCfg.latentDim),
      numerical32 ((m.slices.get a).outcomeBias.get i).value = 0) :
    let pred := (m.expectedPredictCosted z (v2OptionPolicy tenDoorCfg mask opt z)).val
    0 ≤ hitSign hit * numerical32 pred.reward.value ∧ ZeroLatentVec pred.discountedLatent := by
  let preds := (CostedWith.mapVector (fun sl => sl.predictCosted m.gamma z) m.slices).val
  have hPredGet : ∀ a : Fin 10, preds.get a = ((m.slices.get a).predictCosted m.gamma z).val :=
    fun a => by dsimp only [preds]; rw [CostedWith.mapVector_val, vec_get_map10]
  have hSl : ∀ a : Fin 10, 0 ≤ hitSign hit * numerical32 (preds.get a).reward.value ∧
      ZeroLatentVec (preds.get a).discountedLatent := fun a => by
    rw [hPredGet a]
    exact smdpOptionSlice_predict_signed (m.slices.get a) m.gamma z hz hit (hRB a) (hOB a)
  let idx : Fin 10 := v2OptionTargetAction tenDoorCfg mask opt
  have hRewWs := weightedScalar_oneHot10 mask opt z (fun a => (preds.get a).reward.value)
    (fun a => (preds.get a).reward.legal.1)
    (fun a => le_trans (valueScalar_abs_le (preds.get a).reward) (q_nat_le10 64 100 rfl))
  have hRewNar := b64_sign_pres_narrow hit _ hRewWs.1
    (by
      rw [hRewWs.2]
      exact le_trans (valueScalar_abs_le (preds.get idx).reward) (q_nat_le10 64 1000 rfl))
    (by rw [hRewWs.2]; exact (hSl idx).1)
  refine ⟨?_, ?_⟩
  · simp only [SmdpOptionModel.expectedPredictCosted, CostedWith.bind_val, CostedWith.op_val]
    exact project_sign_pres rewardRange rewardRange_lo_nonpos10 rewardRange_hi_nonneg10 hit _
      hRewNar.1 hRewNar.2
  · intro i
    simp only [SmdpOptionModel.expectedPredictCosted, expectedOutcomeVecCosted,
      CostedWith.bind_val, CostedWith.op_val, CostedWith.attach_val, CostedWith.ofFn_val]
    rw [vec_get_ofFn]
    have hLatWs := weightedScalar_oneHot10 mask opt z
      (fun a => ((preds.get a).discountedLatent.get i).value)
      (fun a => ((preds.get a).discountedLatent.get i).legal.1)
      (fun a => by rw [(hSl a).2 i, abs_zero]; exact Nat.cast_nonneg _)
    exact clampExpectedCoord_zero _ _ hLatWs.1 (hLatWs.2.trans ((hSl idx).2 i))

theorem smdpOptionModel10_expectedPredict_zero (m : SmdpOptionModel tenDoorCfg.latentDim 10)
    (mask : ActionMask tenDoorCfg.maxActions) (opt : Fin tenDoorCfg.optionCount)
    (z : LatentVec tenDoorCfg.latentDim) (hz : ZeroLatentVec z)
    (hRB : ∀ a : Fin 10, numerical32 (m.slices.get a).rewardBias.value = 0)
    (hOB : ∀ (a : Fin 10) (i : Fin tenDoorCfg.latentDim),
      numerical32 ((m.slices.get a).outcomeBias.get i).value = 0) :
    let pred := (m.expectedPredictCosted z (v2OptionPolicy tenDoorCfg mask opt z)).val
    numerical32 pred.reward.value = 0 ∧ ZeroLatentVec pred.discountedLatent := by
  have hP := smdpOptionModel10_expectedPredict_signed m mask opt z hz true
    (fun a => by rw [hRB a, mul_zero]) hOB
  have hN := smdpOptionModel10_expectedPredict_signed m mask opt z hz false
    (fun a => by rw [hRB a, mul_zero]) hOB
  have hP1 := hP.1; have hN1 := hN.1
  simp only [hitSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at hP1 hN1
  exact ⟨q_zero_of_le_and_neg_le10 hP1 hN1, hP.2⟩

def ZeroLatentPlannerZero10
    (p : SmdpPlannerState tenDoorCfg.plannerConfig) (a0 : Fin 10) : Prop :=
  (∀ a : Fin 10, p.transitions.get a = TransitionSlice.initial tenDoorCfg.latentDim) ∧
  (∀ opt : Fin tenDoorCfg.optionCount,
    p.smdpOptions.get opt =
      SmdpOptionModel.initial tenDoorCfg.latentDim 10 tenDoorCfg.plannerConfig.gamma) ∧
  numerical32 p.stateValue.bias.value = 0 ∧
  p.stateValueTrace = LinearTrace.zero tenDoorCfg.latentDim ∧
  (∀ a : Fin 10, numerical32 (p.actionValues.get a).bias.value = 0) ∧
  (∀ a : Fin 10, p.actionValueTraces.get a = LinearTrace.zero tenDoorCfg.latentDim) ∧
  p.queries.PopulatedSatisfies (fun q => q.latent = probeZeroLatent ∧ q.action = a0)

def ZeroLatentPlannerSigned10 (p : SmdpPlannerState tenDoorCfg.plannerConfig)
    (a0 : Fin 10) (hit : Bool) : Prop :=
  (∀ i : Fin tenDoorCfg.latentDim, numerical32 ((p.transitions.get a0).bias.get i).value = 0) ∧
  0 ≤ hitSign hit * numerical32 (p.transitions.get a0).rewardBias.value ∧
  (∀ (opt : Fin tenDoorCfg.optionCount) (a : Fin 10),
    0 ≤ hitSign hit * numerical32 ((p.smdpOptions.get opt).slices.get a).rewardBias.value ∧
    ∀ i : Fin tenDoorCfg.latentDim,
      numerical32 (((p.smdpOptions.get opt).slices.get a).outcomeBias.get i).value = 0) ∧
  0 ≤ hitSign hit * numerical32 p.stateValue.bias.value ∧
  0 ≤ hitSign hit * numerical32 (p.actionValues.get a0).bias.value ∧
  (∀ b : Fin 10, b ≠ a0 → numerical32 (p.actionValues.get b).bias.value = 0) ∧
  p.queries.PopulatedSatisfies (fun q => q.latent = probeZeroLatent ∧ q.action = a0)

private theorem smdpDynaBackupStep10_preserves_signed
    (mask : ActionMask tenDoorCfg.maxActions)
    (p : SmdpPlannerState tenDoorCfg.plannerConfig) (a0 : Fin 10) (hit : Bool)
    (hInv : ZeroLatentPlannerSigned10 p a0 hit) :
    ZeroLatentPlannerSigned10 (smdpDynaBackupStep p (v2OptionPolicy tenDoorCfg mask)) a0 hit := by
  unfold smdpDynaBackupStep smdpDynaBackupStepCosted
  rw [CostedWith.dite_val]
  split_ifs with hPop
  · simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    rcases hInv with ⟨hTrB, hTrRB, hOptS, hV, hQA0, hQOther, hQSat⟩
    have hPull := QuerySet.nextPopulatedQuery_satisfies p.queries hPop _ hQSat
    set pulled := p.queries.nextPopulatedQuery hPop
    have hLatEq : pulled.2.1.latent = probeZeroLatent := hPull.1.1
    have hActEq : pulled.2.1.action = a0 := hPull.1.2
    have hZ0 : ZeroLatentVec pulled.2.1.latent := hLatEq ▸ probeZeroLatent_zero
    let primPred :=
      ((p.transitions.get pulled.2.1.action).predictCosted pulled.2.1.latent).val
    let primTarget := bellmanTarget tenDoorCfg.plannerConfig.gamma primPred.reward
      (p.stateValue.evalCosted primPred.nextLatent).val
    let optOut :=
      (smdpOptionBackupCosted p (v2OptionPolicy tenDoorCfg mask) pulled.2.1.latent).val
    let jointTarget := if optOut.2.2 then maxValueScalar primTarget optOut.1 else primTarget
    have hPrim := transitionSlice_predict_signed (p.transitions.get pulled.2.1.action)
      pulled.2.1.latent hZ0 hit (hActEq ▸ hTrB) (hActEq ▸ hTrRB)
    have hVNextN := linearHead_eval_zeroLatent p.stateValue primPred.nextLatent hPrim.1
    have hPrimTgt : 0 ≤ hitSign hit * numerical32 primTarget.value :=
      bellmanTarget_sign_pres _ _ _ hit hPrim.2 (by
        change 0 ≤ hitSign hit * numerical32 (p.stateValue.eval primPred.nextLatent).value
        rw [hVNextN]; exact hV)
    have hQUpd : 0 ≤ hitSign hit * numerical32
        (((p.actionValues.get pulled.2.1.action).updateCosted
          tenDoorCfg.plannerConfig.planStepSize pulled.2.1.latent primTarget).val.bias.value) := by
      have hBiasEq := LinearHead.update_bias_eq (p.actionValues.get pulled.2.1.action)
        tenDoorCfg.plannerConfig.planStepSize pulled.2.1.latent primTarget
      change 0 ≤ hitSign hit *
        numerical32 ((p.actionValues.get pulled.2.1.action).update _ _ _).bias.value
      rw [hBiasEq]
      exact updateBias64_sign_pres hit (p.actionValues.get pulled.2.1.action).bias _ _
        ((p.actionValues.get pulled.2.1.action).eval pulled.2.1.latent).legal.1
        primTarget.legal.1 (linearHead_eval_zeroLatent _ _ hZ0)
        (valueScalar_abs_le _) (hActEq ▸ hQA0) hPrimTgt
    have hOptRes : 0 ≤ hitSign hit * numerical32 optOut.1.value := by
      dsimp only [optOut]; unfold smdpOptionBackupCosted; rw [CostedWith.dite_val]
      have hOptPos : 0 < tenDoorCfg.plannerConfig.model.optionCount := by decide
      rw [dite_eq_left hOptPos]
      simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
      let opt : Fin tenDoorCfg.optionCount :=
        ⟨p.totalBackups.toNat % tenDoorCfg.plannerConfig.model.optionCount,
          Nat.mod_lt _ hOptPos⟩
      have hPol : (CostedWith.op SmdpSite.expectedBootstrap
          (v2OptionPolicy tenDoorCfg mask opt pulled.2.1.latent)).val =
          v2OptionPolicy tenDoorCfg mask opt pulled.2.1.latent := CostedWith.op_val _ _
      have hExp := smdpOptionModel10_expectedPredict_signed (p.smdpOptions.get opt) mask opt
        pulled.2.1.latent hZ0 hit (fun a => (hOptS opt a).1) (fun a => (hOptS opt a).2)
      exact (congrArg (fun pol => 0 ≤ hitSign hit * numerical32
          (smdpBellmanTargetCosted p.stateValue
            ((p.smdpOptions.get opt).expectedPredictCosted pulled.2.1.latent pol).val).val.value)
          hPol).mpr (smdpBellmanTarget_sign_pres p.stateValue
        ((p.smdpOptions.get opt).expectedPredictCosted pulled.2.1.latent
          (v2OptionPolicy tenDoorCfg mask opt pulled.2.1.latent)).val
        hit hExp.2 hExp.1 hV)
    have hJoint : 0 ≤ hitSign hit * numerical32 jointTarget.value := by
      dsimp only [jointTarget]
      split
      · exact maxValueScalar_sign_pres _ _ hit hPrimTgt hOptRes
      · exact hPrimTgt
    have hVUpd : 0 ≤ hitSign hit * numerical32
        ((p.stateValue.updateCosted tenDoorCfg.plannerConfig.planStepSize
          pulled.2.1.latent jointTarget).val.bias.value) := by
      have hBiasEq := LinearHead.update_bias_eq p.stateValue
        tenDoorCfg.plannerConfig.planStepSize pulled.2.1.latent jointTarget
      change 0 ≤ hitSign hit * numerical32 (p.stateValue.update _ _ _).bias.value
      rw [hBiasEq]
      exact updateBias64_sign_pres hit p.stateValue.bias _ _
        (p.stateValue.eval pulled.2.1.latent).legal.1 jointTarget.legal.1
        (linearHead_eval_zeroLatent _ _ hZ0) (valueScalar_abs_le _) hV hJoint
    refine ⟨hTrB, hTrRB, hOptS, hVUpd, ?_, fun b hb => ?_, hPull.2⟩
    · have hSet : (p.actionValues.set pulled.2.1.action.val
          ((p.actionValues.get pulled.2.1.action).updateCosted
            tenDoorCfg.plannerConfig.planStepSize pulled.2.1.latent primTarget).val
          pulled.2.1.action.isLt).get a0 =
          ((p.actionValues.get pulled.2.1.action).updateCosted
            tenDoorCfg.plannerConfig.planStepSize pulled.2.1.latent primTarget).val := by
        rw [← hActEq]; exact vec_get_set_self10 _ _ _
      rw [hSet]; exact hQUpd
    · have hNe : pulled.2.1.action.val ≠ b.val := by
        rw [hActEq]; intro hE; exact hb (Fin.ext hE.symm)
      rw [vec_get_set_ne10 _ _ hNe]
      exact hQOther b hb
  · simp only [CostedWith.op_val]; exact hInv

private theorem runSmdpBackups10_preserves_signed (budget : Nat)
    (mask : ActionMask tenDoorCfg.maxActions)
    (p : SmdpPlannerState tenDoorCfg.plannerConfig) (a0 : Fin 10) (hit : Bool)
    (hInv : ZeroLatentPlannerSigned10 p a0 hit) :
    ZeroLatentPlannerSigned10
      (runSmdpBackups budget p (v2OptionPolicy tenDoorCfg mask)).1 a0 hit := by
  unfold runSmdpBackups runSmdpBackupsCosted
  rw [CostedWith.bind_val, CostedWith.range_val, CostedWith.foldl_val]
  have hFold : ∀ (steps : List Nat) (s : SmdpPlannerState tenDoorCfg.plannerConfig) (done : Nat),
      ZeroLatentPlannerSigned10 s a0 hit →
      ZeroLatentPlannerSigned10 (steps.foldl
        (fun (acc : SmdpPlannerState tenDoorCfg.plannerConfig × Nat) (_ : Nat) =>
          (CostedWith.dite (0 < acc.1.queries.populatedCount)
            (fun _ => do
              let next ← smdpDynaBackupStepCosted acc.1 (v2OptionPolicy tenDoorCfg mask)
              CostedWith.pure (next, acc.2 + 1))
            (fun _ => CostedWith.pure acc)).val) (s, done)).1 a0 hit := by
    intro steps; induction steps with
    | nil => intro s done h; exact h
    | cons _ rest ih =>
      intro s done h; rw [List.foldl_cons]
      by_cases hP : 0 < s.queries.populatedCount
      · have hStep : (CostedWith.dite (0 < s.queries.populatedCount)
            (fun _ => do
              let next ← smdpDynaBackupStepCosted s (v2OptionPolicy tenDoorCfg mask)
              CostedWith.pure (next, done + 1))
            (fun _ => CostedWith.pure (s, done))).val =
          (smdpDynaBackupStep s (v2OptionPolicy tenDoorCfg mask), done + 1) := by
          rw [CostedWith.dite_val, dite_eq_left hP, CostedWith.bind_val, CostedWith.pure_val]; rfl
        rw [hStep]; exact ih _ _ (smdpDynaBackupStep10_preserves_signed mask s a0 hit h)
      · have hStep : (CostedWith.dite (0 < s.queries.populatedCount)
            (fun _ => do
              let next ← smdpDynaBackupStepCosted s (v2OptionPolicy tenDoorCfg mask)
              CostedWith.pure (next, done + 1))
            (fun _ => CostedWith.pure (s, done))).val = (s, done) := by
          rw [CostedWith.dite_val, dite_eq_right hP, CostedWith.pure_val]
        rw [hStep]; exact ih _ _ h
  exact hFold (List.range budget) p 0 hInv

private theorem zeroLatentPlannerZero10_to_signed (p : SmdpPlannerState tenDoorCfg.plannerConfig)
    (a0 : Fin 10) (hit : Bool) (hZ : ZeroLatentPlannerZero10 p a0) :
    ZeroLatentPlannerSigned10 p a0 hit := by
  rcases hZ with ⟨hTr, hOpt, hV, _, hQ, _, hSat⟩
  refine ⟨fun i => ?_, ?_, fun opt a => ⟨?_, fun i => ?_⟩, ?_, ?_, fun b _ => hQ b, hSat⟩
  · rw [hTr a0, (TransitionSlice.initial_bias_eq tenDoorCfg.latentDim).1]
    change numerical32 ((Vector.replicate tenDoorCfg.latentDim zeroWeight).get i).value = 0
    rw [vec_get_replicate10]; exact binary32_zero_numerical
  · rw [hTr a0, (TransitionSlice.initial_bias_eq tenDoorCfg.latentDim).2]
    change 0 ≤ hitSign hit * numerical32 Binary32.zero
    rw [binary32_zero_numerical, mul_zero]
  · rw [hOpt opt]
    change 0 ≤ hitSign hit *
      numerical32 ((Vector.replicate 10 (SmdpOptionSlice.initial _)).get a).rewardBias.value
    rw [vec_get_replicate10]
    change 0 ≤ hitSign hit * numerical32 Binary32.zero
    rw [binary32_zero_numerical, mul_zero]
  · rw [hOpt opt]
    change numerical32
      (((Vector.replicate 10 (SmdpOptionSlice.initial _)).get a).outcomeBias.get i).value = 0
    rw [vec_get_replicate10]
    change numerical32 ((Vector.replicate tenDoorCfg.latentDim zeroWeight).get i).value = 0
    rw [vec_get_replicate10]; exact binary32_zero_numerical
  · rw [hV, mul_zero]
  · rw [hQ a0, mul_zero]

private theorem smdpDynaBackupStep10_preserves_zero
    (mask : ActionMask tenDoorCfg.maxActions)
    (p : SmdpPlannerState tenDoorCfg.plannerConfig) (a0 : Fin 10)
    (hZ : ZeroLatentPlannerZero10 p a0) :
    ZeroLatentPlannerZero10 (smdpDynaBackupStep p (v2OptionPolicy tenDoorCfg mask)) a0 := by
  have hP := smdpDynaBackupStep10_preserves_signed mask p a0 true
    (zeroLatentPlannerZero10_to_signed p a0 true hZ)
  have hN := smdpDynaBackupStep10_preserves_signed mask p a0 false
    (zeroLatentPlannerZero10_to_signed p a0 false hZ)
  have hTrEq : (smdpDynaBackupStep p (v2OptionPolicy tenDoorCfg mask)).transitions =
      p.transitions := by
    unfold smdpDynaBackupStep smdpDynaBackupStepCosted; rw [CostedWith.dite_val]
    split <;> simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  have hOptEq : (smdpDynaBackupStep p (v2OptionPolicy tenDoorCfg mask)).smdpOptions =
      p.smdpOptions := by
    unfold smdpDynaBackupStep smdpDynaBackupStepCosted; rw [CostedWith.dite_val]
    split <;> simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  have hSVTrEq : (smdpDynaBackupStep p (v2OptionPolicy tenDoorCfg mask)).stateValueTrace =
      p.stateValueTrace := by
    unfold smdpDynaBackupStep smdpDynaBackupStepCosted; rw [CostedWith.dite_val]
    split <;> simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  have hAVTrEq : (smdpDynaBackupStep p (v2OptionPolicy tenDoorCfg mask)).actionValueTraces =
      p.actionValueTraces := by
    unfold smdpDynaBackupStep smdpDynaBackupStepCosted; rw [CostedWith.dite_val]
    split <;> simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  have hVp := hP.2.2.2.1; have hVn := hN.2.2.2.1
  have hQp := hP.2.2.2.2.1; have hQn := hN.2.2.2.2.1
  simp only [hitSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at hVp hVn hQp hQn
  refine ⟨fun a => hTrEq ▸ hZ.1 a, fun opt => hOptEq ▸ hZ.2.1 opt,
    q_zero_of_le_and_neg_le10 hVp hVn,
    hSVTrEq ▸ hZ.2.2.2.1, fun a => ?_, fun a => hAVTrEq ▸ hZ.2.2.2.2.2.1 a, hP.2.2.2.2.2.2⟩
  by_cases ha : a = a0
  · subst ha; exact q_zero_of_le_and_neg_le10 hQp hQn
  · exact hP.2.2.2.2.2.1 a ha

theorem runSmdpBackups10_preserves_zero (budget : Nat)
    (mask : ActionMask tenDoorCfg.maxActions)
    (p : SmdpPlannerState tenDoorCfg.plannerConfig) (a0 : Fin 10)
    (hZ : ZeroLatentPlannerZero10 p a0) :
    ZeroLatentPlannerZero10 (runSmdpBackups budget p (v2OptionPolicy tenDoorCfg mask)).1 a0 := by
  unfold runSmdpBackups runSmdpBackupsCosted
  rw [CostedWith.bind_val, CostedWith.range_val, CostedWith.foldl_val]
  have hFold : ∀ (steps : List Nat) (s : SmdpPlannerState tenDoorCfg.plannerConfig) (done : Nat),
      ZeroLatentPlannerZero10 s a0 →
      ZeroLatentPlannerZero10 (steps.foldl
        (fun (acc : SmdpPlannerState tenDoorCfg.plannerConfig × Nat) (_ : Nat) =>
          (CostedWith.dite (0 < acc.1.queries.populatedCount)
            (fun _ => do
              let next ← smdpDynaBackupStepCosted acc.1 (v2OptionPolicy tenDoorCfg mask)
              CostedWith.pure (next, acc.2 + 1))
            (fun _ => CostedWith.pure acc)).val) (s, done)).1 a0 := by
    intro steps; induction steps with
    | nil => intro s done h; exact h
    | cons _ rest ih =>
      intro s done h; rw [List.foldl_cons]
      by_cases hP : 0 < s.queries.populatedCount
      · have hStep : (CostedWith.dite (0 < s.queries.populatedCount)
            (fun _ => do
              let next ← smdpDynaBackupStepCosted s (v2OptionPolicy tenDoorCfg mask)
              CostedWith.pure (next, done + 1))
            (fun _ => CostedWith.pure (s, done))).val =
          (smdpDynaBackupStep s (v2OptionPolicy tenDoorCfg mask), done + 1) := by
          rw [CostedWith.dite_val, dite_eq_left hP, CostedWith.bind_val, CostedWith.pure_val]; rfl
        rw [hStep]; exact ih _ _ (smdpDynaBackupStep10_preserves_zero mask s a0 h)
      · have hStep : (CostedWith.dite (0 < s.queries.populatedCount)
            (fun _ => do
              let next ← smdpDynaBackupStepCosted s (v2OptionPolicy tenDoorCfg mask)
              CostedWith.pure (next, done + 1))
            (fun _ => CostedWith.pure (s, done))).val = (s, done) := by
          rw [CostedWith.dite_val, dite_eq_right hP, CostedWith.pure_val]
        rw [hStep]; exact ih _ _ h
  exact hFold (List.range budget) p 0 hZ

private theorem probeReward10_val (hit : Bool) :
    let r := Bounded32.project rewardRange (if hit then Binary32.one else Binary32.one.negate)
    r.value = (if hit then Binary32.one else Binary32.one.negate) ∧
      numerical32 r.value = hitSign hit := by
  intro r
  cases hit
  · have hEq : r.value = Binary32.one.negate := by decide
    refine ⟨hEq, ?_⟩; rw [hEq]
    change (-1 : ℚ) * ((2 ^ 23 : Nat) : ℚ) * (2 : ℚ) ^ (-23 : Int) = -1
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, mul_assoc, ← zpow_add₀ two_ne_zero]
    exact mul_one (-1)
  · have hEq : r.value = Binary32.one := by decide
    refine ⟨hEq, ?_⟩; rw [hEq]; exact binary32_one_numerical

private theorem safeUpdateWeight64_zero10 (stepSize : UnitProb)
    (err64 : Binary64) (tr : ModelTrace) (hEF : err64.Finite) (hE0 : numerical64 err64 = 0) :
    numerical32 (safeUpdateWeight64 stepSize err64 zeroWeight tr).value = 0 := by
  unfold safeUpdateWeight64; split
  · exact binary32_zero_numerical
  · rw [updateWeight64_eq]
    have hM1 := b64_mul_zero_r _ err64 (Conversion.widen_finite _ stepSize.legal.1) hEF hE0
    have hM2 := b64_mul_zero_l _ (Conversion.widen tr.value)
      hM1.1 (Conversion.widen_finite _ tr.legal.1) hM1.2
    have hA := b64_add_zero_l (Conversion.widen zeroWeight.value) _
      (by decide) hM2.1 (by decide) (by rw [hM2.2, abs_zero]; exact Nat.cast_nonneg _)
    have hN := narrow_zero_of_num64 _ hA.1 (hA.2.trans hM2.2)
    rcases weightRange_bounds with ⟨hWL, hWU⟩
    exact project_zero_of_num weightRange (hWL.le.trans (q_neg_nat_le_zero10 16))
      ((Nat.cast_nonneg 16).trans hWU.symm.le) _ hN.1 hN.2

private theorem b64_mul_right_nonneg_sign10 (hit : Bool) (x c : Binary64)
    (hx : x.Finite) (hc : c.Finite) (hc0 : 0 ≤ numerical64 c)
    (hB : |numerical64 x * numerical64 c| ≤ 1000) (hSx : 0 ≤ hitSign hit * numerical64 x) :
    (x.mul c).Finite ∧ 0 ≤ hitSign hit * numerical64 (x.mul c) := by
  have hF := (binary64_mul_finite_error x c hx hc (hB.trans (q_nat_le10 1000 1000000 rfl))).1
  have hR := binary64_mul_roundNearestEven x c hx hc hF
  rw [← Rat.cast_mul] at hR; refine ⟨hF, ?_⟩
  cases hit
  · simp only [hitSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hSx ⊢
    have hM := roundNearestEven_mono Format.binary64
      ((Rat.cast_le (K := ℝ)).mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonneg.mp hSx) hc0))
    rw [← hR, Rat.cast_zero, roundNearestEven_zero] at hM
    exact neg_nonneg.mpr ((Rat.cast_nonpos (K := ℝ)).mp hM)
  · simp only [hitSign, ↓reduceIte, one_mul] at hSx ⊢
    have hM := roundNearestEven_mono Format.binary64
      ((Rat.cast_le (K := ℝ)).mpr (mul_nonneg hSx hc0))
    rw [← hR, Rat.cast_zero, roundNearestEven_zero] at hM
    exact (Rat.cast_nonneg (K := ℝ)).mp hM

private theorem safeUpdateWeight64_sign10 (hit : Bool) (err64 : Binary64)
    (b : ModelWeight) (tr : ModelTrace) (hEF : err64.Finite) (hEB : |numerical64 err64| ≤ 128)
    (hES : 0 ≤ hitSign hit * numerical64 err64) (hB0 : numerical32 b.value = 0)
    (hTr0 : 0 ≤ numerical32 tr.value) (hTr1 : numerical32 tr.value ≤ 1) :
    0 ≤ hitSign hit *
      numerical32 (safeUpdateWeight64 defaultPlannerStepSize err64 b tr).value := by
  unfold safeUpdateWeight64; split
  · rw [hB0, mul_zero]
  · rw [updateWeight64_eq]
    have hSt := defaultPlannerStepSize_bounds
    have hWS := Conversion.widen_finite defaultPlannerStepSize.value
      defaultPlannerStepSize.legal.1
    have hWSN := numerical_widen_exact defaultPlannerStepSize.value
      defaultPlannerStepSize.legal.1
    have hMulB : |numerical64 (Conversion.widen defaultPlannerStepSize.value) *
        numerical64 err64| ≤ 100 := by
      rw [hWSN, abs_mul, abs_of_pos hSt.1]
      exact (mul_le_mul hSt.2 hEB (abs_nonneg _)
        (div_nonneg zero_le_one zero_le_two)).trans (q_div_mul_nat_le_nat10 1 2 128 100 rfl rfl)
    have hM1 := b64_mul_nonneg_sign_pres hit _ err64 hWS hEF
      (by rw [hWSN]; exact le_of_lt hSt.1) (hMulB.trans (q_nat_le10 100 1000 rfl)) hES
    have hM1Err := binary64_mul_finite_error _ err64 hWS hEF
      (hMulB.trans (q_nat_le10 100 1000000 rfl))
    have hM1Abs : |numerical64 ((Conversion.widen defaultPlannerStepSize.value).mul err64)| ≤
        110 := by
      have hStep : (100 : ℚ) + 1 / 137438953472 ≤ 110 :=
        (add_le_add le_rfl (div_le_one_of_le₀ (q_nat_le10 1 137438953472 rfl)
          (Nat.cast_nonneg _))).trans (q_nat_add_le10 100 1 110 rfl)
      exact (q_abs_le_of_sub_le10 hM1Err.2 hMulB).trans hStep
    have hWTr := Conversion.widen_finite tr.value tr.legal.1
    have hWTrN := numerical_widen_exact tr.value tr.legal.1
    have hM2B : |numerical64 ((Conversion.widen defaultPlannerStepSize.value).mul err64) *
        numerical64 (Conversion.widen tr.value)| ≤ 110 := by
      rw [hWTrN, abs_mul, abs_of_nonneg hTr0]
      simpa only [mul_one] using mul_le_mul hM1Abs hTr1 hTr0 (Nat.cast_nonneg 110)
    have hM2 := b64_mul_right_nonneg_sign10 hit _ _ hM1.1 hWTr (by rw [hWTrN]; exact hTr0)
      (hM2B.trans (q_nat_le10 110 1000 rfl)) hM1.2
    have hM2Err := binary64_mul_finite_error _ _ hM1.1 hWTr
      (hM2B.trans (q_nat_le10 110 1000000 rfl))
    have hM2Abs : |numerical64 (((Conversion.widen defaultPlannerStepSize.value).mul err64).mul
        (Conversion.widen tr.value))| ≤ 120 := by
      have hStep : (110 : ℚ) + 1 / 137438953472 ≤ 120 :=
        (add_le_add le_rfl (div_le_one_of_le₀ (q_nat_le10 1 137438953472 rfl)
          (Nat.cast_nonneg _))).trans (q_nat_add_le10 110 1 120 rfl)
      exact (q_abs_le_of_sub_le10 hM2Err.2 hM2B).trans hStep
    have hWB := Conversion.widen_finite b.value b.legal.1
    have hWB0 : numerical64 (Conversion.widen b.value) = 0 := by
      rw [numerical_widen_exact _ b.legal.1, hB0]
    have hA := b64_add_zero_l _ _ hWB hM2.1 hWB0 (hM2Abs.trans (q_nat_le10 120 1000000 rfl))
    have hNar := b64_sign_pres_narrow hit _ hA.1
      (by rw [hA.2]; exact hM2Abs.trans (q_nat_le10 120 1000000 rfl)) (by rw [hA.2]; exact hM2.2)
    rcases weightRange_bounds with ⟨hWL, hWU⟩
    exact project_sign_pres weightRange (hWL.le.trans (q_neg_nat_le_zero10 16))
      ((Nat.cast_nonneg 16).trans hWU.symm.le) hit _ hNar.1 hNar.2

private theorem unitProb_bounds10 (u : UnitProb) :
    0 ≤ numerical32 u.value ∧ numerical32 u.value ≤ 1 := by
  have hLo := (numerical32_order .zero u.value binary32_zero_finite u.legal.1).mpr u.legal.2.1
  have hHi := (numerical32_order u.value .one u.legal.1 binary32_one_finite).mpr u.legal.2.2
  rw [binary32_zero_numerical] at hLo; rw [binary32_one_numerical] at hHi
  exact ⟨hLo, hHi⟩

private theorem updateStateTraceEntry_bounds10 (gamma : StrictDiscount) (tc rho : UnitProb) :
    let tr := updateStateTraceEntry gamma tc rho zeroTrace oneLatent
    0 ≤ numerical32 tr.value ∧ numerical32 tr.value ≤ 1 := by
  intro tr; dsimp only [tr]; unfold updateStateTraceEntry; split
  · have hGB := strictDiscount_bounds gamma
    have hTCB := unitProb_bounds10 tc
    have hRhoB := unitProb_bounds10 rho
    have hWG := Conversion.widen_finite gamma.value gamma.legal.1
    have hWGN := numerical_widen_exact gamma.value gamma.legal.1
    have hWTC := Conversion.widen_finite tc.value tc.legal.1
    have hWTCN := numerical_widen_exact tc.value tc.legal.1
    have hDecB : |numerical64 (Conversion.widen gamma.value) *
        numerical64 (Conversion.widen tc.value)| ≤ 1 := by
      rw [hWGN, hWTCN, abs_mul, abs_of_nonneg hGB.1, abs_of_nonneg hTCB.1]
      simpa only [mul_one] using mul_le_mul hGB.2 hTCB.2 hTCB.1 zero_le_one
    have hDecF :=
      (binary64_mul_finite_error _ _ hWG hWTC (hDecB.trans (q_nat_le10 1 1000000 rfl))).1
    have hZ0 := b64_mul_zero_r _ (Conversion.widen zeroTrace.value) hDecF (by decide) (by decide)
    have hWR := Conversion.widen_finite rho.value rho.legal.1
    have hWRN := numerical_widen_exact rho.value rho.legal.1
    have hW1 : Conversion.widen oneLatent.value = binary64One := by decide
    rw [hW1]
    have hCurF := (binary64_mul_finite_error _ binary64One hWR b64_one_fin
      (by rw [hWRN, b64_one_num, mul_one, abs_of_nonneg hRhoB.1]
          exact hRhoB.2.trans (q_nat_le10 1 1000000 rfl))).1
    have hCurR := binary64_mul_roundNearestEven _ binary64One hWR b64_one_fin hCurF
    rw [b64_one_num, Rat.cast_one, mul_one, roundNearestEven_exact64 _ hWR] at hCurR
    have hCurN : numerical64 ((Conversion.widen rho.value).mul binary64One) =
        numerical32 rho.value := (Rat.cast_inj (α := ℝ) |>.mp hCurR).trans hWRN
    have hAdd := b64_add_zero_l _ _ hZ0.1 hCurF hZ0.2
      (by rw [hCurN, abs_of_nonneg hRhoB.1]; exact hRhoB.2.trans (q_nat_le10 1 1000000 rfl))
    have hNarF := narrow_finite_of_abs_le _ hAdd.1
      (by rw [hAdd.2, hCurN, abs_of_nonneg hRhoB.1]; exact hRhoB.2.trans (q_nat_le10 1 1000000 rfl))
    have hNarR := narrow_roundNearestEven _ hAdd.1 hNarF
    rw [hAdd.2, hCurN, roundNearestEven_exact32 rho.value rho.legal.1] at hNarR
    have hNarN : numerical32 (Conversion.narrow _) = numerical32 rho.value := Rat.cast_inj.mp hNarR
    rcases rewardRange_bounds with ⟨hTL, hTU⟩
    have hC : traceRange.Contains (Conversion.narrow _) :=
      ⟨hNarF,
        (numerical32_order _ _ traceRange.lowerFinite hNarF).mp
          (by rw [show traceRange.lower = rewardRange.lower from rfl, hTL, hNarN]
              exact (q_neg_nat_le_zero10 64).trans hRhoB.1),
        (numerical32_order _ _ hNarF traceRange.upperFinite).mp
          (by rw [show traceRange.upper = rewardRange.upper from rfl, hTU, hNarN]
              exact hRhoB.2.trans (q_nat_le10 1 64 rfl))⟩
    rw [project_eq_of_contains traceRange _ hC, hNarN]; exact hRhoB
  · rw [show zeroTrace.value = Binary32.zero from rfl, binary32_zero_numerical]
    exact ⟨le_rfl, zero_le_one⟩

private theorem updateActionTraceEntry_zero_one10 (gamma : StrictDiscount) (tc : UnitProb) :
    updateActionTraceEntry gamma tc zeroTrace oneLatent true = ⟨Binary32.one, by decide⟩ ∧
    (updateActionTraceEntry gamma tc zeroTrace oneLatent false).value.magnitudeEq 0 = true := by
  have hGB := strictDiscount_bounds gamma
  have hTCB := unitProb_bounds10 tc
  have hWG := Conversion.widen_finite gamma.value gamma.legal.1
  have hWGN := numerical_widen_exact gamma.value gamma.legal.1
  have hWTC := Conversion.widen_finite tc.value tc.legal.1
  have hWTCN := numerical_widen_exact tc.value tc.legal.1
  have hDecB : |numerical64 (Conversion.widen gamma.value) *
      numerical64 (Conversion.widen tc.value)| ≤ 1 := by
    rw [hWGN, hWTCN, abs_mul, abs_of_nonneg hGB.1, abs_of_nonneg hTCB.1]
    simpa only [mul_one] using mul_le_mul hGB.2 hTCB.2 hTCB.1 zero_le_one
  have hDecF := (binary64_mul_finite_error _ _ hWG hWTC (hDecB.trans (q_nat_le10 1 1000000 rfl))).1
  have hZ0 := b64_mul_zero_r _ (Conversion.widen zeroTrace.value) hDecF (by decide) (by decide)
  constructor
  · unfold updateActionTraceEntry; simp only [↓reduceIte]; split
    · have hW1 : Conversion.widen oneLatent.value = binary64One := by decide
      rw [hW1]
      have hAdd := b64_add_zero_l _ binary64One hZ0.1 b64_one_fin hZ0.2
        (by rw [b64_one_num, abs_one]; exact q_nat_le10 1 1000000 rfl)
      have hNar := narrow_finite_of_abs_le _ hAdd.1
        (by rw [hAdd.2, b64_one_num, abs_one]; exact q_nat_le10 1 1000000 rfl)
      have hNarR := narrow_roundNearestEven _ hAdd.1 hNar
      rw [hAdd.2, b64_one_num, Rat.cast_one, roundNearestEven_binary32_one] at hNarR
      have hNarEq : Conversion.narrow _ = Binary32.one :=
        b32_eq_one_of_num10 _ hNar (Rat.cast_inj (α := ℝ) |>.mp (hNarR.trans Rat.cast_one.symm))
      rw [hNarEq]; decide
    · decide
  · unfold updateActionTraceEntry; simp only [Bool.false_eq_true, ↓reduceIte]; split
    · have hNar := narrow_zero_of_num64 _ hZ0.1 hZ0.2
      have hTR : numerical32 traceRange.lower = -64 ∧ numerical32 traceRange.upper = 64 :=
        rewardRange_bounds
      have hP0 := project_zero_of_num traceRange (hTR.1.le.trans (q_neg_nat_le_zero10 64))
        ((Nat.cast_nonneg 64).trans hTR.2.symm.le) _ hNar.1 hNar.2
      have hFin := (Bounded32.project traceRange
        (Conversion.narrow (((Conversion.widen gamma.value).mul
          (Conversion.widen tc.value)).mul (Conversion.widen zeroTrace.value)))).legal.1
      rcases b32_eq_zero_or_negZero _ hFin hP0 with hEq | hEq <;> rw [hEq] <;> decide
    · decide

private theorem smdpOptionModel10_update_initial_signed
    (mask : ActionMask tenDoorCfg.maxActions)
    (opt : Fin tenDoorCfg.optionCount) (a0 : Fin 10) (hit : Bool) (piProb muProb : UnitProb) :
    let m0 := SmdpOptionModel.initial tenDoorCfg.latentDim 10 tenDoorCfg.plannerConfig.gamma
    let rew := Bounded32.project rewardRange (if hit then Binary32.one else Binary32.one.negate)
    let m1 := (m0.updateCosted tenDoorCfg.plannerTraceMode tenDoorCfg.plannerLambda
      tenDoorCfg.plannerStepSize piProb muProb defaultOptionTermProb
      (v2OptionPolicy tenDoorCfg mask opt probeZeroLatent) probeZeroLatent probeZeroLatent a0
      rew).val
    ∀ a : Fin 10,
      0 ≤ hitSign hit * numerical32 (m1.slices.get a).rewardBias.value ∧
      ∀ i : Fin tenDoorCfg.latentDim,
        numerical32 ((m1.slices.get a).outcomeBias.get i).value = 0 := by
  intro m0 rew m1 a
  have hM0RB : ∀ b : Fin 10, numerical32 (m0.slices.get b).rewardBias.value = 0 := fun b => by
    change numerical32
      ((Vector.replicate 10 (SmdpOptionSlice.initial _)).get b).rewardBias.value = 0
    rw [vec_get_replicate10]; exact binary32_zero_numerical
  have hM0OB : ∀ (b : Fin 10) (i : Fin tenDoorCfg.latentDim),
      numerical32 ((m0.slices.get b).outcomeBias.get i).value = 0 := fun b i => by
    change numerical32
      (((Vector.replicate 10 (SmdpOptionSlice.initial _)).get b).outcomeBias.get i).value = 0
    rw [vec_get_replicate10]
    change numerical32 ((Vector.replicate tenDoorCfg.latentDim zeroWeight).get i).value = 0
    rw [vec_get_replicate10]; exact binary32_zero_numerical
  let curPredWithJac := ((m0.slices.get a0).predictWithJacCosted m0.gamma probeZeroLatent).val
  let curPred := curPredWithJac.pred
  let expPred := (m0.expectedPredictCosted probeZeroLatent
    (v2OptionPolicy tenDoorCfg mask opt probeZeroLatent)).val
  have hCurEq : curPred = ((m0.slices.get a0).predictCosted m0.gamma probeZeroLatent).val :=
    (m0.slices.get a0).predictWithJacCosted_pred_eq m0.gamma probeZeroLatent
  have hPrev : numerical32 curPred.reward.value = 0 ∧ ZeroLatentVec curPred.discountedLatent := by
    rw [hCurEq]
    exact smdpOptionSlice_predict_zero (m0.slices.get a0) m0.gamma probeZeroLatent
      probeZeroLatent_zero (hM0RB a0) (hM0OB a0)
  have hNext : numerical32 expPred.reward.value = 0 ∧ ZeroLatentVec expPred.discountedLatent :=
    smdpOptionModel10_expectedPredict_zero m0 mask opt probeZeroLatent probeZeroLatent_zero
      hM0RB hM0OB
  have hRew := probeReward10_val hit
  have hEffF : ((Conversion.widen m0.gamma.value).mul
      (binary64One.sub (Conversion.widen defaultOptionTermProb.value))).Finite := by decide
  let tgtRew64 := smdpRewardTarget64 m0.gamma defaultOptionTermProb rew expPred.reward
  let dRew64 := tgtRew64.sub (Conversion.widen curPred.reward.value)
  let tgtGt := smdpGammaTauTarget m0.gamma defaultOptionTermProb expPred.gammaTau
  let dGt64 := (Conversion.widen tgtGt.value).sub (Conversion.widen curPred.gammaTau.value)
  let dLat64 : Vector Binary64 tenDoorCfg.latentDim := Vector.ofFn fun idx =>
    (smdpOutcomeCoordTarget64 m0.gamma defaultOptionTermProb (probeZeroLatent.get idx)
      (expPred.discountedLatent.get idx)).sub
      (Conversion.widen (curPred.discountedLatent.get idx).value)
  have hTgtRew : tgtRew64.Finite ∧ numerical64 tgtRew64 = hitSign hit := by
    dsimp only [tgtRew64]; unfold smdpRewardTarget64
    have hNR := Conversion.widen_finite _ expPred.reward.legal.1
    have hNR0 : numerical64 (Conversion.widen expPred.reward.value) = 0 := by
      rw [numerical_widen_exact _ expPred.reward.legal.1, hNext.1]
    have hMul := b64_mul_zero_r _ _ hEffF hNR hNR0
    have hWR := Conversion.widen_finite rew.value rew.legal.1
    have hWRN : numerical64 (Conversion.widen rew.value) = hitSign hit := by
      rw [numerical_widen_exact _ rew.legal.1, hRew.2]
    have hAdd := b64_add_zero_r _ _ hWR hMul.1 hMul.2
      (by rw [hWRN, q_hitSign_abs10]; exact q_nat_le10 1 1000000 rfl)
    exact ⟨hAdd.1, hAdd.2.trans hWRN⟩
  have hDeltaRew : dRew64.Finite ∧ numerical64 dRew64 = hitSign hit := by
    dsimp only [dRew64]
    have hPR := Conversion.widen_finite _ curPred.reward.legal.1
    have hPR0 : numerical64 (Conversion.widen curPred.reward.value) = 0 := by
      rw [numerical_widen_exact _ curPred.reward.legal.1, hPrev.1]
    have hSubF := (binary64_sub_finite_error _ _ hTgtRew.1 hPR
      (by rw [hTgtRew.2, hPR0, sub_zero, q_hitSign_abs10]; exact q_nat_le10 1 1000000 rfl)).1
    have hSubR := binary64_sub_roundNearestEven _ _ hTgtRew.1 hPR hSubF
    rw [hPR0, Rat.cast_zero, sub_zero, roundNearestEven_exact64 _ hTgtRew.1] at hSubR
    exact ⟨hSubF, (Rat.cast_inj (α := ℝ) |>.mp hSubR).trans hTgtRew.2⟩
  have hDeltaLat : ∀ i : Fin tenDoorCfg.latentDim,
      (dLat64.get i).Finite ∧ numerical64 (dLat64.get i) = 0 := fun i => by
    dsimp only [dLat64]; rw [vec_get_ofFn]
    have hGB : ((Conversion.widen m0.gamma.value).mul
        (Conversion.widen defaultOptionTermProb.value)).Finite := by decide
    have hT1 := b64_mul_zero_r _ _ hGB (Conversion.widen_finite _ (probeZeroLatent.get i).legal.1)
      (by rw [numerical_widen_exact _ (probeZeroLatent.get i).legal.1, probeZeroLatent_zero i])
    have hT2 := b64_mul_zero_r _ _ hEffF
      (Conversion.widen_finite _ (expPred.discountedLatent.get i).legal.1)
      (by rw [numerical_widen_exact _ (expPred.discountedLatent.get i).legal.1, hNext.2 i])
    have hTgt := b64_add_zero_l _ _ hT1.1 hT2.1 hT1.2
      (by rw [hT2.2, abs_zero]; exact Nat.cast_nonneg _)
    have hPL := Conversion.widen_finite _ (curPred.discountedLatent.get i).legal.1
    have hPL0 : numerical64 (Conversion.widen (curPred.discountedLatent.get i).value) = 0 := by
      rw [numerical_widen_exact _ (curPred.discountedLatent.get i).legal.1, hPrev.2 i]
    have hSubF := (binary64_sub_finite_error _ _ hTgt.1 hPL
      (by rw [hTgt.2, hT2.2, hPL0, sub_zero, abs_zero]; exact Nat.cast_nonneg _)).1
    have hSubR := binary64_sub_roundNearestEven _ _ hTgt.1 hPL hSubF
    rw [hTgt.2, hT2.2, hPL0, Rat.cast_zero, sub_zero, roundNearestEven_zero] at hSubR
    exact ⟨hSubF, Rat.cast_inj (α := ℝ) |>.mp (hSubR.trans Rat.cast_zero.symm)⟩
  set tc := offPolicyTraceWeight tenDoorCfg.plannerTraceMode tenDoorCfg.plannerLambda piProb muProb
  let outJacs := (CostedWith.mapVector
    (fun j : OptionDiscount curPred.gammaTau.toStrictDiscount =>
      CostedWith.op SmdpSite.smdpTarget j.toUnitProb)
    curPredWithJac.outcomeJacs).val
  have hSliceEq : m1.slices.get a = ((m0.slices.get a).applyTdCosted m0.gamma
      tenDoorCfg.plannerStepSize tc defaultOptionTermProb probeZeroLatent
      (a.val == a0.val) curPredWithJac.gammaTauJac.toUnitProb outJacs dRew64 dGt64 dLat64).val := by
    simp only [m1, SmdpOptionModel.updateCosted, CostedWith.bind_val, CostedWith.ofFn_val,
      CostedWith.mapFinIdx_val, CostedWith.op_val, vec_get_mapFinIdx10]
    rfl
  have hSlInit : m0.slices.get a = SmdpOptionSlice.initial tenDoorCfg.latentDim :=
    vec_get_replicate10 _ a
  have hActBias :
      ((a.val == a0.val) = true →
        activateBiasTrace tc zeroTrace (a.val == a0.val) = ⟨Binary32.one, by decide⟩) ∧
      ((a.val == a0.val) = false →
        (activateBiasTrace tc zeroTrace (a.val == a0.val)).value.magnitudeEq 0 = true) := by
    constructor
    · intro hT; rw [hT]; unfold activateBiasTrace activateTraceEntry
      simp only [↓reduceIte]; split
      · have hMul := b64_mul_zero_r (Conversion.widen tc.value) (Conversion.widen zeroTrace.value)
          (Conversion.widen_finite _ tc.legal.1) (by decide) (by decide)
        have hW1 : Conversion.widen oneLatent.value = binary64One := by decide
        rw [hW1]
        have hAdd := b64_add_zero_l _ binary64One hMul.1 b64_one_fin hMul.2
          (by rw [b64_one_num, abs_one]; exact q_nat_le10 1 1000000 rfl)
        have hNar := narrow_finite_of_abs_le _ hAdd.1
          (by rw [hAdd.2, b64_one_num, abs_one]; exact q_nat_le10 1 1000000 rfl)
        have hNarR := narrow_roundNearestEven _ hAdd.1 hNar
        rw [hAdd.2, b64_one_num, Rat.cast_one, roundNearestEven_binary32_one] at hNarR
        have hNarEq : Conversion.narrow _ = Binary32.one :=
          b32_eq_one_of_num10 _ hNar
            (Rat.cast_inj (α := ℝ) |>.mp (hNarR.trans Rat.cast_one.symm))
        rw [hNarEq]; decide
      · decide
    · intro hF; rw [hF]; unfold activateBiasTrace activateTraceEntry
      simp only [Bool.false_eq_true, ↓reduceIte]; split
      · have hMul := b64_mul_zero_r (Conversion.widen tc.value) (Conversion.widen zeroTrace.value)
          (Conversion.widen_finite _ tc.legal.1) (by decide) (by decide)
        have hNar := narrow_zero_of_num64 _ hMul.1 hMul.2
        have hTR : numerical32 traceRange.lower = -64 ∧ numerical32 traceRange.upper = 64 :=
          rewardRange_bounds
        have hZ0 := project_zero_of_num traceRange (hTR.1.le.trans (q_neg_nat_le_zero10 64))
          ((Nat.cast_nonneg 64).trans hTR.2.symm.le) _ hNar.1 hNar.2
        have hFin := (Bounded32.project traceRange
          (Conversion.narrow ((Conversion.widen tc.value).mul
            (Conversion.widen zeroTrace.value)))).legal.1
        rcases b32_eq_zero_or_negZero _ hFin hZ0 with hEq | hEq <;> rw [hEq] <;> decide
      · decide
  rw [hSliceEq, hSlInit]
  simp only [SmdpOptionSlice.applyTdCosted, activateSliceTracesCosted, updateSliceScalarHeadCosted,
    updateSliceOutcomeCosted, storeSliceTracesCosted, SmdpOptionSlice.initial,
    CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
  refine ⟨?_, fun i => ?_⟩
  · cases hEq : (a.val == a0.val)
    · unfold safeUpdateWeight64
      have hB := hActBias.2 hEq; rw [hEq] at hB; rw [hB]; simp only [↓reduceIte]
      change 0 ≤ hitSign hit * numerical32 Binary32.zero
      rw [binary32_zero_numerical, mul_zero]
    · have hB := hActBias.1 hEq; rw [hEq] at hB; rw [hB]
      exact safeUpdateWeight64_sign10 hit dRew64 zeroWeight
        ⟨Binary32.one, by decide⟩ hDeltaRew.1
        (by rw [hDeltaRew.2, q_hitSign_abs10]; exact q_nat_le10 1 128 rfl)
        (by rw [hDeltaRew.2, q_hitSign_sq10]; exact zero_le_one)
        binary32_zero_numerical
        (by rw [binary32_one_numerical]; exact zero_le_one)
        (by rw [binary32_one_numerical])
  · rw [vec_get_ofFn, vec_get_replicate10]
    exact safeUpdateWeight64_zero10 tenDoorCfg.plannerStepSize (dLat64.get i) _
      (hDeltaLat i).1 (hDeltaLat i).2

private theorem updateRealStateValue_bias10 {d : Nat} (gamma : StrictDiscount)
    (stepSize traceCoeff rho : UnitProb) (head : LinearHead d) (trace : LinearTrace d)
    (prevLatent : LatentVec d) (target : ValueScalar) :
    (updateRealStateValueCosted gamma stepSize traceCoeff rho head trace prevLatent
      target).val.1.bias =
      safeUpdateWeight64 stepSize
        ((Conversion.widen target.value).sub
          (Conversion.widen (head.evalCosted prevLatent).val.value))
        head.bias
        (updateStateTraceEntry gamma traceCoeff rho trace.bias oneLatent) := by
  simp only [updateRealStateValueCosted, updateSliceScalarHeadCosted,
    CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.ofFn_val,
    CostedWith.op_val, CostedWith.pure_val]

private theorem updateRealActionValues_get_bias10 {d actionCount : Nat} (gamma : StrictDiscount)
    (stepSize traceCoeff : UnitProb) (heads : Vector (LinearHead d) actionCount)
    (traces : Vector (LinearTrace d) actionCount) (prevLatent : LatentVec d)
    (action : Fin actionCount) (target : ValueScalar) (a : Fin actionCount) :
    ((updateRealActionValuesCosted gamma stepSize traceCoeff heads traces prevLatent action
      target).val.1.get a).bias =
      safeUpdateWeight64 stepSize
        ((Conversion.widen target.value).sub
          (Conversion.widen ((heads.get action).evalCosted prevLatent).val.value))
        (heads.get a).bias
        (updateActionTraceEntry gamma traceCoeff (traces.get a).bias oneLatent
          (a.val == action.val)) := by
  unfold updateRealActionValuesCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.mapFinIdx_val,
    CostedWith.mapVector_val, CostedWith.op_val, CostedWith.pure_val]
  rw [vec_get_map10, vec_get_mapFinIdx10]
  simp only [updateRealActionSliceCosted, updateSliceScalarHeadCosted,
    CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]

theorem smdpLearnAndPlan10_step1_signed (mask : ActionMask tenDoorCfg.maxActions)
    (p : SmdpPlannerState tenDoorCfg.plannerConfig)
    (a0 : Fin 10) (hit : Bool) (hZ : ZeroLatentPlannerZero10 p a0)
    (behaviorProb targetProb : UnitProb)
    (optionTargetProbs : Vector UnitProb tenDoorCfg.optionCount)
    (gvfTargetProbs : Vector UnitProb tenDoorCfg.gvfCount)
    (extCum : Vector LatentScalar tenDoorCfg.gvfCount)
    (trEv : TrackEvent tenDoorCfg.optionCount) :
    let inp : SmdpTransitionInput tenDoorCfg.plannerConfig.model :=
      { prevLatent := probeZeroLatent
        action := a0
        reward := Bounded32.project rewardRange (if hit then Binary32.one else Binary32.one.negate)
        nextLatent := probeZeroLatent
        behaviorProb := behaviorProb
        targetProb := targetProb
        optionTargetProbs := optionTargetProbs
        optionTermProbs := v2OptionTermProbs tenDoorCfg
        optionNextPolicies := v2OptionNextPolicies tenDoorCfg mask probeZeroLatent
        gvfTargetProbs := gvfTargetProbs
        externalCumulants := extCum
        trackEvent := trEv }
    ZeroLatentPlannerSigned10
      (smdpLearnAndPlan p (v2OptionPolicy tenDoorCfg mask) inp).1 a0 hit := by
  intro inp
  unfold smdpLearnAndPlan smdpLearnAndPlanCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  apply runSmdpBackups10_preserves_signed tenDoorCfg.plannerConfig.planBudget mask _ a0 hit
  generalize hLearned : (smdpModelLearnCosted p inp).val = learned
  let vNextReal := (learned.stateValue.evalCosted inp.nextLatent).val
  let realTarget := bellmanTarget tenDoorCfg.plannerConfig.gamma inp.reward vNextReal
  let realRho := realTransitionWeight tenDoorCfg.plannerConfig.model.traceMode
    inp.targetProb inp.behaviorProb
  let realTraceCoeff := offPolicyTraceWeight tenDoorCfg.plannerConfig.model.traceMode
    tenDoorCfg.plannerConfig.model.lambda inp.targetProb inp.behaviorProb
  have hLearnedTr : learned.transitions.get a0 =
      ((TransitionSlice.initial tenDoorCfg.latentDim).updateCosted tenDoorCfg.plannerStepSize
        probeZeroLatent probeZeroLatent inp.reward).val := by
    rw [← hLearned]
    simp only [smdpModelLearnCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, CostedWith.attach_val]
    rw [vec_get_set_self10, hZ.1 a0]; rfl
  have hTrInitB : ∀ i : Fin tenDoorCfg.latentDim,
      numerical32 ((TransitionSlice.initial tenDoorCfg.latentDim).bias.get i).value =
        0 := fun i => by
    rw [(TransitionSlice.initial_bias_eq tenDoorCfg.latentDim).1, vec_get_replicate10]
    exact binary32_zero_numerical
  have hTrInitRB :
      numerical32 (TransitionSlice.initial tenDoorCfg.latentDim).rewardBias.value = 0 := by
    rw [(TransitionSlice.initial_bias_eq tenDoorCfg.latentDim).2]; exact binary32_zero_numerical
  have hTrPred := transitionSlice_predict_zero (TransitionSlice.initial tenDoorCfg.latentDim)
    probeZeroLatent probeZeroLatent_zero hTrInitB hTrInitRB
  have hTrUpd := TransitionSlice.updateCosted_bias_eq
    (TransitionSlice.initial tenDoorCfg.latentDim) tenDoorCfg.plannerStepSize
    probeZeroLatent probeZeroLatent inp.reward
  dsimp only at hTrUpd
  have hRew := probeReward10_val hit
  have hTrBias : ∀ i : Fin tenDoorCfg.latentDim,
      numerical32 ((learned.transitions.get a0).bias.get i).value = 0 := fun i => by
    have hGet : (learned.transitions.get a0).bias.get i =
        updateBias64 tenDoorCfg.plannerStepSize
          ((Conversion.widen (probeZeroLatent.get i).value).sub
            (Conversion.widen
              ((((TransitionSlice.initial tenDoorCfg.latentDim).predictCosted
                probeZeroLatent).val.nextLatent).get i).value))
          ((TransitionSlice.initial tenDoorCfg.latentDim).bias.get i) := by
      have h1 : (learned.transitions.get a0).bias =
          ((TransitionSlice.initial tenDoorCfg.latentDim).updateCosted tenDoorCfg.plannerStepSize
            probeZeroLatent probeZeroLatent inp.reward).val.bias :=
        congrArg TransitionSlice.bias hLearnedTr
      rw [h1, hTrUpd.1]; exact vec_get_ofFn _ i
    rw [hGet]
    let pNext := ((TransitionSlice.initial tenDoorCfg.latentDim).predictCosted
      probeZeroLatent).val.nextLatent
    have hW0 := Conversion.widen_finite _ (probeZeroLatent.get i).legal.1
    have hWp := Conversion.widen_finite _ (pNext.get i).legal.1
    have hSubF := (binary64_sub_finite_error _ _ hW0 hWp
      (by rw [numerical_widen_exact _ (probeZeroLatent.get i).legal.1,
            numerical_widen_exact _ (pNext.get i).legal.1,
            probeZeroLatent_zero i, hTrPred.1 i, sub_zero, abs_zero]
          exact Nat.cast_nonneg _)).1
    have hSubR := binary64_sub_roundNearestEven _ _ hW0 hWp hSubF
    rw [numerical_widen_exact _ (probeZeroLatent.get i).legal.1,
      numerical_widen_exact _ (pNext.get i).legal.1,
      probeZeroLatent_zero i, hTrPred.1 i, Rat.cast_zero, sub_zero, roundNearestEven_zero] at hSubR
    exact updateBias64_zero_of_zero _ _ _ hSubF
      (Rat.cast_inj (α := ℝ) |>.mp (hSubR.trans Rat.cast_zero.symm)) (hTrInitB i)
  have hTrRB :
      0 ≤ hitSign hit * numerical32 (learned.transitions.get a0).rewardBias.value := by
    rw [hLearnedTr, hTrUpd.2]
    let pRew := ((TransitionSlice.initial tenDoorCfg.latentDim).predictCosted
      probeZeroLatent).val.reward
    have hWR := Conversion.widen_finite inp.reward.value inp.reward.legal.1
    have hWP := Conversion.widen_finite pRew.value pRew.legal.1
    have hWRN : numerical64 (Conversion.widen inp.reward.value) = hitSign hit := by
      rw [numerical_widen_exact _ inp.reward.legal.1]; exact hRew.2
    have hWPN : numerical64 (Conversion.widen pRew.value) = 0 := by
      rw [numerical_widen_exact _ pRew.legal.1]; exact hTrPred.2
    have hSubF := (binary64_sub_finite_error _ _ hWR hWP
      (by rw [hWRN, hWPN, sub_zero, q_hitSign_abs10]; exact q_nat_le10 1 1000000 rfl)).1
    have hSubR := binary64_sub_roundNearestEven _ _ hWR hWP hSubF
    rw [hWPN, Rat.cast_zero, sub_zero, roundNearestEven_exact64 _ hWR] at hSubR
    have hSubN : numerical64 _ = hitSign hit := (Rat.cast_inj (α := ℝ) |>.mp hSubR).trans hWRN
    exact updateBias64_from_zero_sign hit _ _ hSubF
      (by rw [hSubN, q_hitSign_abs10]; exact q_nat_le10 1 128 rfl)
      (by rw [hSubN, q_hitSign_sq10]; exact zero_le_one) hTrInitRB
  have hOptInv : ∀ (opt : Fin tenDoorCfg.optionCount) (a : Fin 10),
      0 ≤ hitSign hit *
        numerical32 ((learned.smdpOptions.get opt).slices.get a).rewardBias.value ∧
      ∀ i : Fin tenDoorCfg.latentDim,
        numerical32 (((learned.smdpOptions.get opt).slices.get a).outcomeBias.get i).value =
          0 := fun opt a => by
    have hOptGet : learned.smdpOptions.get opt =
        ((SmdpOptionModel.initial tenDoorCfg.latentDim 10
          tenDoorCfg.plannerConfig.gamma).updateCosted
          tenDoorCfg.plannerTraceMode tenDoorCfg.plannerLambda tenDoorCfg.plannerStepSize
          (optionTargetProbs.get opt) behaviorProb defaultOptionTermProb
          (v2OptionPolicy tenDoorCfg mask opt probeZeroLatent) probeZeroLatent probeZeroLatent a0
          inp.reward).val := by
      rw [← hLearned]
      simp only [smdpModelLearnCosted, CostedWith.bind_val, CostedWith.mapSite_val,
        CostedWith.op_val, CostedWith.attach_val, CostedWith.mapFinIdx_val]
      have hGet := vec_get_mapFinIdx10 (n := tenDoorCfg.plannerConfig.model.optionCount)
        p.smdpOptions
        (fun idx optModel bound =>
          (optModel.updateCosted tenDoorCfg.plannerConfig.model.traceMode
            tenDoorCfg.plannerConfig.model.lambda tenDoorCfg.plannerConfig.model.stepSize
            (inp.optionTargetProbs.get ⟨idx, bound⟩) inp.behaviorProb
            (inp.optionTermProbs.get ⟨idx, bound⟩) (inp.optionNextPolicies.get ⟨idx, bound⟩)
            inp.prevLatent inp.nextLatent inp.action inp.reward).val)
        opt
      refine hGet.trans ?_
      have hG := hZ.2.1 opt
      have hTp : (v2OptionTermProbs tenDoorCfg).get opt = defaultOptionTermProb :=
        vec_get_replicate10 _ opt
      have hNp : (v2OptionNextPolicies tenDoorCfg mask probeZeroLatent).get opt =
          v2OptionPolicy tenDoorCfg mask opt probeZeroLatent := vec_get_ofFn _ opt
      change ((p.smdpOptions.get opt).updateCosted _ _ _ _ _
        ((v2OptionTermProbs tenDoorCfg).get opt)
        ((v2OptionNextPolicies tenDoorCfg mask probeZeroLatent).get opt) _ _ _ _).val = _
      rw [hG, hTp, hNp]; rfl
    rw [hOptGet]
    exact smdpOptionModel10_update_initial_signed mask opt a0 hit
      (optionTargetProbs.get opt) behaviorProb a
  have hLearnedSV : learned.stateValue = p.stateValue := by
    rw [← hLearned]; simp only [smdpModelLearnCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, CostedWith.attach_val]
  have hLearnedSVTr : learned.stateValueTrace = p.stateValueTrace := by
    rw [← hLearned]; simp only [smdpModelLearnCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, CostedWith.attach_val]
  have hLearnedAV : learned.actionValues = p.actionValues := by
    rw [← hLearned]; simp only [smdpModelLearnCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, CostedWith.attach_val]
  have hLearnedAVTr : learned.actionValueTraces = p.actionValueTraces := by
    rw [← hLearned]; simp only [smdpModelLearnCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, CostedWith.attach_val]
  have hLearnedQ : learned.queries = p.queries := by
    rw [← hLearned]; simp only [smdpModelLearnCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, CostedWith.attach_val]
  have hVN0 : numerical32 vNextReal.value = 0 := by
    have hEv := linearHead_eval_zeroLatent (d := tenDoorCfg.latentDim)
      learned.stateValue probeZeroLatent probeZeroLatent_zero
    exact hEv.trans (by rw [hLearnedSV]; exact hZ.2.2.1)
  have hRTgt : 0 ≤ hitSign hit * numerical32 realTarget.value :=
    bellmanTarget_sign_pres _ _ _ hit
      (by rw [hRew.2, q_hitSign_sq10]; exact zero_le_one) (by rw [hVN0, mul_zero])
  have hRTgtAbs : |numerical32 realTarget.value| ≤ 64 := valueScalar_abs_le realTarget
  have hSubErr0 : ∀ (pred : ValueScalar), numerical32 pred.value = 0 →
      let err64 := (Conversion.widen realTarget.value).sub (Conversion.widen pred.value)
      err64.Finite ∧ |numerical64 err64| ≤ 128 ∧ 0 ≤ hitSign hit * numerical64 err64 := by
    intro pred hP0 err64
    have hWT := Conversion.widen_finite realTarget.value realTarget.legal.1
    have hWTN := numerical_widen_exact realTarget.value realTarget.legal.1
    have hWP := Conversion.widen_finite pred.value pred.legal.1
    have hWPN : numerical64 (Conversion.widen pred.value) = 0 := by
      rw [numerical_widen_exact pred.value pred.legal.1, hP0]
    have hSubF := (binary64_sub_finite_error _ _ hWT hWP
      (by rw [hWTN, hWPN, sub_zero]; exact hRTgtAbs.trans (q_nat_le10 64 1000000 rfl))).1
    have hSubR := binary64_sub_roundNearestEven _ _ hWT hWP hSubF
    rw [hWPN, Rat.cast_zero, sub_zero, roundNearestEven_exact64 _ hWT] at hSubR
    have hSubN : numerical64 err64 = numerical32 realTarget.value :=
      (Rat.cast_inj (α := ℝ) |>.mp hSubR).trans hWTN
    exact ⟨hSubF, by rw [hSubN]; exact hRTgtAbs.trans (q_nat_le10 64 128 rfl),
      by rw [hSubN]; exact hRTgt⟩
  have hVUpd : 0 ≤ hitSign hit * numerical32
      (updateRealStateValueCosted tenDoorCfg.plannerConfig.gamma
        tenDoorCfg.plannerConfig.planStepSize realTraceCoeff realRho learned.stateValue
        learned.stateValueTrace inp.prevLatent realTarget).val.1.bias.value := by
    rw [updateRealStateValue_bias10]
    have hTr0 : learned.stateValueTrace.bias = zeroTrace := by rw [hLearnedSVTr, hZ.2.2.2.1]; rfl
    rw [hTr0]
    have hErr := hSubErr0 (learned.stateValue.evalCosted inp.prevLatent).val
      ((linearHead_eval_zeroLatent (d := tenDoorCfg.latentDim)
        learned.stateValue probeZeroLatent probeZeroLatent_zero).trans
        (by rw [hLearnedSV]; exact hZ.2.2.1))
    have hTrB := updateStateTraceEntry_bounds10 tenDoorCfg.plannerConfig.gamma
      realTraceCoeff realRho
    exact safeUpdateWeight64_sign10 hit _ learned.stateValue.bias _
      hErr.1 hErr.2.1 hErr.2.2 (by rw [hLearnedSV]; exact hZ.2.2.1) hTrB.1 hTrB.2
  have hQPred0 : numerical32 ((learned.actionValues.get a0).evalCosted inp.prevLatent).val.value =
      0 :=
    (linearHead_eval_zeroLatent (d := tenDoorCfg.latentDim)
      (learned.actionValues.get a0) probeZeroLatent probeZeroLatent_zero).trans
      (by rw [hLearnedAV]; exact hZ.2.2.2.2.1 a0)
  have hQErr := hSubErr0 ((learned.actionValues.get a0).evalCosted inp.prevLatent).val hQPred0
  have hQTrAct := updateActionTraceEntry_zero_one10 tenDoorCfg.plannerConfig.gamma realTraceCoeff
  have hQA0Upd : 0 ≤ hitSign hit * numerical32
      ((updateRealActionValuesCosted tenDoorCfg.plannerConfig.gamma
        tenDoorCfg.plannerConfig.planStepSize realTraceCoeff learned.actionValues
        learned.actionValueTraces inp.prevLatent inp.action realTarget).val.1.get
        a0).bias.value := by
    have hUpd := updateRealActionValues_get_bias10
      tenDoorCfg.plannerConfig.gamma tenDoorCfg.plannerConfig.planStepSize realTraceCoeff
      learned.actionValues learned.actionValueTraces inp.prevLatent inp.action realTarget a0
    rw [hUpd]
    have hSelf : (a0.val == inp.action.val) = true := beq_self_eq_true a0.val
    have hTrZ : (learned.actionValueTraces.get a0).bias = zeroTrace := by
      rw [hLearnedAVTr, hZ.2.2.2.2.2.1 a0]; rfl
    rw [hSelf, hTrZ, hQTrAct.1]
    exact safeUpdateWeight64_sign10 hit _ (learned.actionValues.get a0).bias
      ⟨Binary32.one, by decide⟩ hQErr.1 hQErr.2.1 hQErr.2.2
      (by rw [hLearnedAV]; exact hZ.2.2.2.2.1 a0)
      (by rw [binary32_one_numerical]; exact zero_le_one) (by rw [binary32_one_numerical])
  have hQOtherUpd : ∀ b : Fin 10, b ≠ a0 → numerical32
      ((updateRealActionValuesCosted tenDoorCfg.plannerConfig.gamma
        tenDoorCfg.plannerConfig.planStepSize realTraceCoeff learned.actionValues
        learned.actionValueTraces inp.prevLatent inp.action realTarget).val.1.get
        b).bias.value = 0 := fun b hb => by
    have hUpd := updateRealActionValues_get_bias10
      tenDoorCfg.plannerConfig.gamma tenDoorCfg.plannerConfig.planStepSize realTraceCoeff
      learned.actionValues learned.actionValueTraces inp.prevLatent inp.action realTarget b
    rw [hUpd]
    have hNe : (b.val == inp.action.val) = false :=
      beq_false_of_ne (fun hE => hb (Fin.ext hE))
    have hTrZ : (learned.actionValueTraces.get b).bias = zeroTrace := by
      rw [hLearnedAVTr, hZ.2.2.2.2.2.1 b]; rfl
    rw [hNe, hTrZ]; unfold safeUpdateWeight64
    rw [hQTrAct.2, ite_eq_left rfl, hLearnedAV]
    exact hZ.2.2.2.2.1 b
  refine ⟨hTrBias, hTrRB, hOptInv, hVUpd, hQA0Upd, hQOtherUpd, ?_⟩
  dsimp only [inp]; rw [hLearnedQ]
  exact QuerySet.push_populatedSatisfies p.queries tenDoorCfg.plannerConfig.queryCapacityPos
    ⟨probeZeroLatent, a0⟩ _ hZ.2.2.2.2.2.2 ⟨rfl, rfl⟩


end AcornVerif.V2.AgentV2CapacityTenDoorPlanner
