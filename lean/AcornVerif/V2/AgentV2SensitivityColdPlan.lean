module

public import AcornVerif.V2.AgentV2SensitivityColdCtrl

@[expose] public section

namespace AcornVerif.V2.AgentV2SensitivityColdPlan

open Acorn Acorn.Poly Acorn.Wire
open Acorn.V2.Agent Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2SensitivityColdFloat
open AcornVerif.V2.AgentV2SensitivityColdCtrl

def ColdStartPlanInv (w : WireInterface) (sgn : ℚ) (rLo rHi vLo vHi oLo oHi tHi : ℚ)
    (p : SmdpPlannerState (AgentConfig.forWire w).plannerConfig) : Prop :=
  let a0 : Fin w.iface.maxActions.word.toNat := ⟨0, w.iface.maxActions.positive⟩
  (rLo ≤ sgn * numerical32 (p.transitions.get a0).rewardBias.value ∧
    sgn * numerical32 (p.transitions.get a0).rewardBias.value ≤ rHi) ∧
  (∀ opt : Fin 4,
    rLo ≤ sgn * numerical32 ((p.smdpOptions.get opt).slices.get a0).rewardBias.value ∧
    sgn * numerical32 ((p.smdpOptions.get opt).slices.get a0).rewardBias.value ≤ rHi ∧
    0 ≤ numerical32 ((p.smdpOptions.get opt).slices.get a0).biasTrace.value ∧
    numerical32 ((p.smdpOptions.get opt).slices.get a0).biasTrace.value ≤ tHi) ∧
  (∀ j : Fin 16, numerical32 ((p.transitions.get a0).bias.get j).value = 0) ∧
  (∀ opt : Fin 4, ∀ j : Fin 16,
    numerical32 (((p.smdpOptions.get opt).slices.get a0).outcomeBias.get j).value = 0) ∧
  (0 ≤ numerical32 p.stateValueTrace.bias.value ∧
    numerical32 p.stateValueTrace.bias.value ≤ tHi) ∧
  (vLo ≤ sgn * numerical32 p.stateValue.bias.value ∧
    sgn * numerical32 p.stateValue.bias.value ≤ vHi) ∧
  (∀ opt : Fin 4,
    oLo ≤ sgn * numerical32 (p.optionValues.get opt).bias.value ∧
    sgn * numerical32 (p.optionValues.get opt).bias.value ≤ oHi) ∧
  (∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
    p.actionValues.get a = LinearHead.initial 16 ∧
    p.actionValueTraces.get a = LinearTrace.zero 16) ∧
  p.queries.PopulatedSatisfies
    (fun q => q.latent = Vector.replicate 16 zeroLatent ∧ q.action = a0)
theorem v2OptionPolicy_maskOnly0_support (w : WireInterface)
    (opt : Fin (AgentConfig.forWire w).optionCount) (z : LatentVec 16) :
    (v2OptionPolicy (AgentConfig.forWire w) maskOnly0 opt z).get ⟨0, w.iface.maxActions.positive⟩ =
      oneUnit ∧
    ∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
      (v2OptionPolicy (AgentConfig.forWire w) maskOnly0 opt z).get a = zeroUnit := by
  have hTgt := v2OptionTargetAction_maskOnly0 (AgentConfig.forWire w) opt
  refine ⟨?_, fun a ha => ?_⟩
  · unfold v2OptionPolicy v2OptionPolicyWithFallback
    change (Vector.ofFn (fun x : Fin w.iface.maxActions.word.toNat =>
      if x.val = (v2OptionTargetAction (AgentConfig.forWire w) maskOnly0 opt).val then oneUnit
      else zeroUnit))[0]'w.iface.maxActions.positive = oneUnit
    rw [Vector.getElem_ofFn, hTgt]; rfl
  · unfold v2OptionPolicy v2OptionPolicyWithFallback
    change (Vector.ofFn (fun x : Fin w.iface.maxActions.word.toNat =>
      if x.val = (v2OptionTargetAction (AgentConfig.forWire w) maskOnly0 opt).val then oneUnit
      else zeroUnit))[a.val]'a.isLt = zeroUnit
    rw [Vector.getElem_ofFn, hTgt, ite_eq_right ha]
private theorem smdpOptionBackupCosted_val_eq {cfg : PlannerConfig}
    (p : SmdpPlannerState cfg) (optPol : OptionPolicyFn cfg.model)
    (z : LatentVec cfg.model.latentDim) (hOpt : 0 < cfg.model.optionCount) :
    (smdpOptionBackupCosted p optPol z).val =
      let opt : Fin cfg.model.optionCount :=
        ⟨p.totalBackups.toNat % cfg.model.optionCount, Nat.mod_lt _ hOpt⟩
      let pred := ((p.smdpOptions.get opt).expectedPredictCosted z (optPol opt z)).val
      let optTarget := (smdpBellmanTargetCosted p.stateValue pred).val
      let updated := ((p.optionValues.get opt).updateCosted cfg.planStepSize z optTarget).val
      (optTarget, p.optionValues.set opt.val updated opt.isLt, true) := by
  unfold smdpOptionBackupCosted
  rw [CostedWith.dite_val, dite_eq_left hOpt]
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
theorem smdpDynaBackupStep_coldStart_zero (w : WireInterface) (sgn : ℚ)
    (p : SmdpPlannerState (AgentConfig.forWire w).plannerConfig)
    (hInv : ColdStartPlanInv w sgn 0 0 0 0 0 0 0 p) (hPop : 0 < p.queries.populatedCount)
    (hSgn : sgn = 1 ∨ sgn = -1) :
    let next := smdpDynaBackupStep p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
    ColdStartPlanInv w sgn 0 0 0 0 0 0 0 next ∧
      next.queries.populatedCount = p.queries.populatedCount ∧
      next.track = p.track ∧
      next.totalBackups = p.totalBackups + 1 := by
  intro next
  rcases hInv with ⟨hTrR, hOptR, hTrBias0, hOptOutBias0, hSVTB, hSVB, hOptV, hAV, hQSat⟩
  have hNum0 : ∀ x : ℚ, 0 ≤ sgn * x → sgn * x ≤ 0 → x = 0 := fun x h1 h2 => by
    rcases hSgn with rfl | rfl <;> linarith only [h1, h2]
  have hPull := QuerySet.nextPopulatedQuery_satisfies p.queries hPop _ hQSat
  set pulled := p.queries.nextPopulatedQuery hPop
  have hQLat : pulled.2.1.latent = Vector.replicate 16 zeroLatent := hPull.1.1
  have hQAct : pulled.2.1.action = ⟨0, w.iface.maxActions.positive⟩ := hPull.1.2
  have hNextDef : next =
      let primPred := ((p.transitions.get pulled.2.1.action).predictCosted pulled.2.1.latent).val
      let vNextPrim := (p.stateValue.evalCosted primPred.nextLatent).val
      let primTarget := bellmanTarget (AgentConfig.forWire w).plannerConfig.gamma
        primPred.reward vNextPrim
      let updatedQ := ((p.actionValues.get pulled.2.1.action).updateCosted
        (AgentConfig.forWire w).plannerConfig.planStepSize pulled.2.1.latent primTarget).val
      let optRes := (smdpOptionBackupCosted p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
        pulled.2.1.latent).val
      let jointTarget := if optRes.2.2 then maxValueScalar primTarget optRes.1 else primTarget
      let updatedV := (p.stateValue.updateCosted (AgentConfig.forWire w).plannerConfig.planStepSize
        pulled.2.1.latent jointTarget).val
      { p with
        queries := pulled.2.2
        stateValue := updatedV
        actionValues := p.actionValues.set pulled.2.1.action.val updatedQ pulled.2.1.action.isLt
        optionValues := optRes.2.1
        totalBackups := p.totalBackups + 1 } := by
    dsimp only [next]; unfold smdpDynaBackupStep smdpDynaBackupStepCosted
    rw [CostedWith.dite_val, dite_eq_left hPop]
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]; rfl
  have hSVB0 : numerical32 p.stateValue.bias.value = 0 := hNum0 _ hSVB.1 hSVB.2
  have hTr0 : numerical32 (p.transitions.get ⟨0, w.iface.maxActions.positive⟩).rewardBias.value =
      0 := hNum0 _ hTrR.1 hTrR.2
  have hPrimRew0 : numerical32 ((p.transitions.get pulled.2.1.action).predictCosted
      pulled.2.1.latent).val.reward.value = 0 := by
    rw [hQAct, hQLat]; exact (transitionSlice_predict_zero_reward_num _).trans hTr0
  have hPrimLat0 : ∀ j : Fin 16, numerical32 (((p.transitions.get pulled.2.1.action).predictCosted
      pulled.2.1.latent).val.nextLatent.get j).value = 0 := fun j => by
    rw [hQAct, hQLat]; exact transitionSlice_predict_zero_nextLatent_num _ hTrBias0 j
  have hVNext0 : numerical32 (p.stateValue.evalCosted
      ((p.transitions.get pulled.2.1.action).predictCosted
        pulled.2.1.latent).val.nextLatent).val.value = 0 := by
    change numerical32 (p.stateValue.eval _).value = 0
    exact (linearHead_eval_zeroCoords_num p.stateValue _ hPrimLat0).trans hSVB0
  set primTarget0 := bellmanTarget (AgentConfig.forWire w).plannerConfig.gamma
    ((p.transitions.get pulled.2.1.action).predictCosted pulled.2.1.latent).val.reward
    (p.stateValue.evalCosted ((p.transitions.get pulled.2.1.action).predictCosted
      pulled.2.1.latent).val.nextLatent).val
  have hPrimTgt0 : numerical32 primTarget0.value = 0 := by
    have hGam : (AgentConfig.forWire w).plannerConfig.gamma = defaultPlannerGamma := rfl
    dsimp only [primTarget0]; rw [hGam]; unfold bellmanTarget
    rcases b32_zero_or_negZero _ ((p.transitions.get pulled.2.1.action).predictCosted
        pulled.2.1.latent).val.reward.legal.1 hPrimRew0 with hR | hR <;>
    rcases b32_zero_or_negZero _ (p.stateValue.evalCosted _).val.legal.1 hVNext0 with hV | hV <;>
    · rw [hR, hV]; decide
  have hOptIdx : 0 < (AgentConfig.forWire w).plannerConfig.model.optionCount := by
    change 0 < 4; omega
  let opt : Fin 4 := ⟨p.totalBackups.toNat % 4, Nat.mod_lt _ (by omega)⟩
  have hOptResEq : (smdpOptionBackupCosted p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
      pulled.2.1.latent).val =
      let policyProbs := v2OptionPolicy (AgentConfig.forWire w) maskOnly0 opt pulled.2.1.latent
      let pred := ((p.smdpOptions.get opt).expectedPredictCosted pulled.2.1.latent policyProbs).val
      let optTarget := (smdpBellmanTargetCosted p.stateValue pred).val
      let updatedOptHead := ((p.optionValues.get opt).updateCosted defaultPlannerStepSize
        pulled.2.1.latent optTarget).val
      (optTarget, p.optionValues.set opt.val updatedOptHead opt.isLt, true) :=
    smdpOptionBackupCosted_val_eq p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
      pulled.2.1.latent hOptIdx
  have hOptPredRew0 : numerical32 (((p.smdpOptions.get opt).expectedPredictCosted pulled.2.1.latent
      (v2OptionPolicy (AgentConfig.forWire w) maskOnly0 opt
        pulled.2.1.latent)).val.reward.value) = 0 := by
    rw [hQLat]
    have hSup := v2OptionPolicy_maskOnly0_support w opt (Vector.replicate 16 zeroLatent)
    exact (expectedPredict_maskOnly0_reward w.iface.maxActions.positive _ _ hSup.1 hSup.2).trans
      (hNum0 _ (hOptR opt).1 (hOptR opt).2.1)
  have hOptPredLat0 : ∀ j : Fin 16, numerical32 (((p.smdpOptions.get opt).expectedPredictCosted
      pulled.2.1.latent (v2OptionPolicy (AgentConfig.forWire w) maskOnly0 opt
        pulled.2.1.latent)).val.discountedLatent.get j).value = 0 := fun j => by
    rw [hQLat]
    have hSup := v2OptionPolicy_maskOnly0_support w opt (Vector.replicate 16 zeroLatent)
    exact expectedPredict_maskOnly0_zero_outcome_num w.iface.maxActions.positive _ _
      hSup.1 hSup.2 (hOptOutBias0 opt) j
  set optPred0 := ((p.smdpOptions.get opt).expectedPredictCosted pulled.2.1.latent
    (v2OptionPolicy (AgentConfig.forWire w) maskOnly0 opt pulled.2.1.latent)).val
  have hOptTgt0 : numerical32 (smdpBellmanTargetCosted p.stateValue optPred0).val.value = 0 := by
    unfold smdpBellmanTargetCosted
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    have hDot0 : (dotProductWideCosted p.stateValue.weights optPred0.discountedLatent).val =
        binary64Zero :=
      dotProductWide_anyWeights_zeroCoords p.stateValue.weights _ hOptPredLat0
    rw [hDot0]
    have hR0 : (Conversion.widen optPred0.reward.value).add binary64Zero = binary64Zero := by
      rcases b32_zero_or_negZero _ optPred0.reward.legal.1 hOptPredRew0 with hE | hE <;>
        rw [hE] <;> decide
    have hMul0 := b64_mul_zero_l (Conversion.widen p.stateValue.bias.value)
      (Conversion.widen optPred0.gammaTau.value)
      (Conversion.widen_finite _ p.stateValue.bias.legal.1)
      (Conversion.widen_finite _ optPred0.gammaTau.legal.1)
      (by rw [numerical_widen_exact _ p.stateValue.bias.legal.1, hSVB0])
    have hB0 := b64_zero_or_negZero _ hMul0.1 hMul0.2
    rw [hR0]; rcases hB0 with hE | hE <;> rw [hE] <;> decide
  have hUpdate0 : ∀ (head : LinearHead 16) (tgt : ValueScalar),
      numerical32 head.bias.value = 0 → numerical32 tgt.value = 0 →
      numerical32 ((head.updateCosted defaultPlannerStepSize
        (Vector.replicate 16 zeroLatent) tgt).val.bias.value) = 0 := by
    intro head tgt hH0 hT0
    change numerical32 (head.update defaultPlannerStepSize
      (Vector.replicate 16 zeroLatent) tgt).bias.value = 0
    rw [LinearHead.update_bias_eq, updateBias64_eq]
    have hEv0 : numerical32 (head.eval (Vector.replicate 16 zeroLatent)).value = 0 := by
      rw [linearHead_eval_zero_num, hH0]
    rcases b32_zero_or_negZero _ head.bias.legal.1 hH0 with hHB | hHB <;>
    rcases b32_zero_or_negZero _ tgt.legal.1 hT0 with hTB | hTB <;>
    rcases b32_zero_or_negZero _ (head.eval (Vector.replicate 16 zeroLatent)).legal.1 hEv0 with
      hEB | hEB <;>
    · rw [hHB, hTB, hEB]; decide
  rw [hNextDef]
  refine ⟨⟨hTrR, hOptR, hTrBias0, hOptOutBias0, hSVTB, ?_, ?_, ?_, hPull.2⟩,
    QuerySet.nextPopulatedQuery_populatedCount p.queries hPop, rfl, rfl⟩
  · set joint0 := if (smdpOptionBackupCosted p
        (v2OptionPolicy (AgentConfig.forWire w) maskOnly0) pulled.2.1.latent).val.2.2 then
        maxValueScalar primTarget0 (smdpOptionBackupCosted p
          (v2OptionPolicy (AgentConfig.forWire w) maskOnly0) pulled.2.1.latent).val.1
        else primTarget0
    have hJT0 : numerical32 joint0.value = 0 := by
      dsimp only [joint0]; rw [hOptResEq]; simp only [↓reduceIte]; unfold maxValueScalar
      split
      · exact hOptTgt0
      · exact hPrimTgt0
    change 0 ≤ sgn * numerical32 (p.stateValue.updateCosted defaultPlannerStepSize
        pulled.2.1.latent joint0).val.bias.value ∧
      sgn * numerical32 (p.stateValue.updateCosted defaultPlannerStepSize
        pulled.2.1.latent joint0).val.bias.value ≤ 0
    rw [hQLat]
    have hZ : numerical32 (p.stateValue.updateCosted defaultPlannerStepSize
        (Vector.replicate 16 zeroLatent) joint0).val.bias.value = 0 :=
      hUpdate0 p.stateValue joint0 hSVB0 hJT0
    rw [hZ, mul_zero]; exact ⟨le_refl 0, le_refl 0⟩
  · intro o
    rw [hOptResEq]; dsimp only
    set updOpt0 := ((p.optionValues.get opt).updateCosted defaultPlannerStepSize
      pulled.2.1.latent (smdpBellmanTargetCosted p.stateValue optPred0).val).val
    by_cases hEq : o.val = opt.val
    · have hGet : (p.optionValues.set opt.val updOpt0 opt.isLt).get o = updOpt0 := by
        have hFin : o = opt := Fin.ext hEq
        rw [hFin]; exact Vector.getElem_set_self opt.isLt
      rw [hGet]; dsimp only [updOpt0]; rw [hQLat]
      have hZ : numerical32 ((p.optionValues.get opt).updateCosted defaultPlannerStepSize
          (Vector.replicate 16 zeroLatent)
          (smdpBellmanTargetCosted p.stateValue optPred0).val).val.bias.value = 0 :=
        hUpdate0 (p.optionValues.get opt) _ (hNum0 _ (hOptV opt).1 (hOptV opt).2) hOptTgt0
      rw [hZ, mul_zero]; exact ⟨le_refl 0, le_refl 0⟩
    · have hGet : (p.optionValues.set opt.val updOpt0 opt.isLt).get o = p.optionValues.get o :=
        Vector.getElem_set_ne opt.isLt o.isLt (Ne.symm hEq)
      rw [hGet]; exact hOptV o
  · intro a ha
    have hNe : pulled.2.1.action.val ≠ a.val := by rw [hQAct]; exact Ne.symm ha
    set updQ0 := ((p.actionValues.get pulled.2.1.action).updateCosted
      (AgentConfig.forWire w).plannerConfig.planStepSize pulled.2.1.latent primTarget0).val
    have hGet : (p.actionValues.set pulled.2.1.action.val updQ0 pulled.2.1.action.isLt).get a =
        p.actionValues.get a := Vector.getElem_set_ne pulled.2.1.action.isLt a.isLt hNe
    rw [hGet]; exact hAV a ha
theorem smdpDynaBackupStep_coldStart_signed (w : WireInterface) (sgn : ℚ)
    (hSgn : sgn = 1 ∨ sgn = -1) (rHi vHi tHi : ℚ)
    (hrHi : rHi ≤ 1 / 4) (hvLo : 1 / 256 ≤ vHi) (hvHi : vHi ≤ 1 / 2)
    (p : SmdpPlannerState (AgentConfig.forWire w).plannerConfig)
    (hInv : ColdStartPlanInv w sgn (1 / 128) rHi (1 / 256) vHi 0 1 tHi p)
    (hPop : 0 < p.queries.populatedCount) :
    let next := smdpDynaBackupStep p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
    let hitOpt : Fin 4 := ⟨p.totalBackups.toNat % 4, Nat.mod_lt _ (by omega)⟩
    ColdStartPlanInv w sgn (1 / 128) rHi (1 / 256) (vHi + 1 / 128) 0 1 tHi next ∧
      (1 / 65536 : ℚ) ≤ sgn * numerical32 (next.optionValues.get hitOpt).bias.value ∧
      (∀ o : Fin 4, o ≠ hitOpt → next.optionValues.get o = p.optionValues.get o) ∧
      next.queries.populatedCount = p.queries.populatedCount ∧
      next.track = p.track ∧
      next.totalBackups = p.totalBackups + 1 := by
  intro next hitOpt
  rcases hInv with ⟨hTrR, hOptR, hTrBias0, hOptOutBias0, hSVTB, hSVB, hOptV, hAV, hQSat⟩
  have hAbsOf : ∀ {x lo hi : ℚ}, 0 ≤ lo → lo ≤ sgn * x → sgn * x ≤ hi → |x| ≤ hi :=
    fun h0 h1 h2 => by
      rcases hSgn with rfl | rfl <;>
        exact abs_le.mpr ⟨by linarith only [h0, h1, h2], by linarith only [h0, h1, h2]⟩
  have hPull := QuerySet.nextPopulatedQuery_satisfies p.queries hPop _ hQSat
  set pulled := p.queries.nextPopulatedQuery hPop
  have hQLat : pulled.2.1.latent = Vector.replicate 16 zeroLatent := hPull.1.1
  have hQAct : pulled.2.1.action = ⟨0, w.iface.maxActions.positive⟩ := hPull.1.2
  have hNextDef : next =
      let primPred := ((p.transitions.get pulled.2.1.action).predictCosted pulled.2.1.latent).val
      let vNextPrim := (p.stateValue.evalCosted primPred.nextLatent).val
      let primTarget := bellmanTarget (AgentConfig.forWire w).plannerConfig.gamma
        primPred.reward vNextPrim
      let updatedQ := ((p.actionValues.get pulled.2.1.action).updateCosted
        (AgentConfig.forWire w).plannerConfig.planStepSize pulled.2.1.latent primTarget).val
      let optRes := (smdpOptionBackupCosted p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
        pulled.2.1.latent).val
      let jointTarget := if optRes.2.2 then maxValueScalar primTarget optRes.1 else primTarget
      let updatedV := (p.stateValue.updateCosted (AgentConfig.forWire w).plannerConfig.planStepSize
        pulled.2.1.latent jointTarget).val
      { p with
        queries := pulled.2.2
        stateValue := updatedV
        actionValues := p.actionValues.set pulled.2.1.action.val updatedQ pulled.2.1.action.isLt
        optionValues := optRes.2.1
        totalBackups := p.totalBackups + 1 } := by
    dsimp only [next]; unfold smdpDynaBackupStep smdpDynaBackupStepCosted
    rw [CostedWith.dite_val, dite_eq_left hPop]
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]; rfl
  have hGB := defaultPlannerGamma_bounds
  have hAB := defaultPlannerStepSize_bounds
  have hPrimRewEq : numerical32 ((p.transitions.get pulled.2.1.action).predictCosted
      pulled.2.1.latent).val.reward.value =
      numerical32 (p.transitions.get ⟨0, w.iface.maxActions.positive⟩).rewardBias.value := by
    rw [hQAct, hQLat]; exact transitionSlice_predict_zero_reward_num _
  have hPrimLat0 : ∀ j : Fin 16, numerical32 (((p.transitions.get pulled.2.1.action).predictCosted
      pulled.2.1.latent).val.nextLatent.get j).value = 0 := fun j => by
    rw [hQAct, hQLat]; exact transitionSlice_predict_zero_nextLatent_num _ hTrBias0 j
  have hVNextEq : numerical32 (p.stateValue.evalCosted
      ((p.transitions.get pulled.2.1.action).predictCosted
        pulled.2.1.latent).val.nextLatent).val.value =
      numerical32 p.stateValue.bias.value := by
    change numerical32 (p.stateValue.eval _).value = _
    exact linearHead_eval_zeroCoords_num p.stateValue _ hPrimLat0
  set primTarget := bellmanTarget (AgentConfig.forWire w).plannerConfig.gamma
    ((p.transitions.get pulled.2.1.action).predictCosted pulled.2.1.latent).val.reward
    (p.stateValue.evalCosted ((p.transitions.get pulled.2.1.action).predictCosted
      pulled.2.1.latent).val.nextLatent).val
  have hPrimTgtB : (3 / 512 : ℚ) ≤ sgn * numerical32 primTarget.value ∧
      sgn * numerical32 primTarget.value ≤ rHi + vHi + 1 / 1024 := by
    have hApp : |numerical32 primTarget.value -
        (numerical32 ((p.transitions.get pulled.2.1.action).predictCosted
            pulled.2.1.latent).val.reward.value +
          numerical32 defaultPlannerGamma.value * numerical32 (p.stateValue.evalCosted
            ((p.transitions.get pulled.2.1.action).predictCosted
              pulled.2.1.latent).val.nextLatent).val.value)| ≤ 1 / 2097152 :=
      bellmanTarget_approx defaultPlannerGamma _ _
        (by
          rw [hPrimRewEq]
          exact le_trans (hAbsOf (by norm_num) hTrR.1 hTrR.2) (by linarith only [hrHi]))
        (by
          rw [hVNextEq]
          exact le_trans (hAbsOf (by norm_num) hSVB.1 hSVB.2) (by linarith only [hvHi]))
    rw [hVNextEq] at hApp
    have hE := abs_le.mp hApp
    have hTrRP : (1 / 128 : ℚ) ≤ sgn * numerical32
        ((p.transitions.get pulled.2.1.action).predictCosted pulled.2.1.latent).val.reward.value ∧
      sgn * numerical32 ((p.transitions.get pulled.2.1.action).predictCosted
        pulled.2.1.latent).val.reward.value ≤ rHi := by rw [hPrimRewEq]; exact hTrR
    have hGV0 : 0 ≤ numerical32 defaultPlannerGamma.value *
        (sgn * numerical32 p.stateValue.bias.value) :=
      mul_nonneg (by linarith only [hGB.1]) (by linarith only [hSVB.1])
    have hGVHi : numerical32 defaultPlannerGamma.value *
        (sgn * numerical32 p.stateValue.bias.value) ≤ vHi := by
      have hM := mul_le_mul (by linarith only [hGB.2] :
        numerical32 defaultPlannerGamma.value ≤ 1) hSVB.2 (by linarith only [hSVB.1]) (by norm_num)
      linarith only [hM]
    rcases hSgn with rfl | rfl
    · rw [one_mul] at hTrRP hGV0 hGVHi ⊢
      exact ⟨by linarith only [hE.1, hTrRP.1, hGV0], by linarith only [hE.2, hTrRP.2, hGVHi]⟩
    · have hG1 : (-1 : ℚ) * (numerical32 defaultPlannerGamma.value *
          numerical32 p.stateValue.bias.value) =
          numerical32 defaultPlannerGamma.value *
            ((-1 : ℚ) * numerical32 p.stateValue.bias.value) := by ring
      exact ⟨by linarith only [hE.2, hTrRP.1, hGV0, hG1],
        by linarith only [hE.1, hTrRP.2, hGVHi, hG1]⟩
  have hOptIdx : 0 < (AgentConfig.forWire w).plannerConfig.model.optionCount := by
    change 0 < 4; omega
  set optPred := ((p.smdpOptions.get hitOpt).expectedPredictCosted pulled.2.1.latent
    (v2OptionPolicy (AgentConfig.forWire w) maskOnly0 hitOpt pulled.2.1.latent)).val
  set optTarget := (smdpBellmanTargetCosted p.stateValue optPred).val
  have hOptResEq : (smdpOptionBackupCosted p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
      pulled.2.1.latent).val =
      (optTarget, p.optionValues.set hitOpt.val
        ((p.optionValues.get hitOpt).updateCosted defaultPlannerStepSize pulled.2.1.latent
          optTarget).val hitOpt.isLt, true) :=
    smdpOptionBackupCosted_val_eq p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
      pulled.2.1.latent hOptIdx
  have hOptRewEq : numerical32 optPred.reward.value =
      numerical32 ((p.smdpOptions.get hitOpt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value := by
    dsimp only [optPred]; rw [hQLat]
    have hSup := v2OptionPolicy_maskOnly0_support w hitOpt (Vector.replicate 16 zeroLatent)
    exact expectedPredict_maskOnly0_reward w.iface.maxActions.positive _ _ hSup.1 hSup.2
  have hOptLat0 : ∀ j : Fin 16, numerical32 (optPred.discountedLatent.get j).value = 0 := by
    intro j; dsimp only [optPred]; rw [hQLat]
    have hSup := v2OptionPolicy_maskOnly0_support w hitOpt (Vector.replicate 16 zeroLatent)
    exact expectedPredict_maskOnly0_zero_outcome_num w.iface.maxActions.positive _ _
      hSup.1 hSup.2 (hOptOutBias0 hitOpt) j
  have hOptTgtB : (3 / 512 : ℚ) ≤ sgn * numerical32 optTarget.value ∧
      sgn * numerical32 optTarget.value ≤ rHi + vHi + 1 / 1024 := by
    have hApp : |numerical32 optTarget.value -
        (numerical32 optPred.reward.value +
          numerical32 p.stateValue.bias.value * numerical32 optPred.gammaTau.value)| ≤
        1 / 2097152 :=
      smdpBellmanTarget_zeroCoords_approx p.stateValue optPred hOptLat0
        (by
          rw [hOptRewEq]
          exact le_trans (hAbsOf (by norm_num) (hOptR hitOpt).1 (hOptR hitOpt).2.1)
            (by linarith only [hrHi]))
        (le_trans (hAbsOf (by norm_num) hSVB.1 hSVB.2) (by linarith only [hvHi]))
    have hE := abs_le.mp hApp
    have hGtC := (unitInterval_contains_iff optPred.gammaTau.value).mp
      optPred.gammaTau.toUnitProb.legal
    have hGV0 : 0 ≤ (sgn * numerical32 p.stateValue.bias.value) *
        numerical32 optPred.gammaTau.value :=
      mul_nonneg (by linarith only [hSVB.1]) hGtC.2.1
    have hGVHi : (sgn * numerical32 p.stateValue.bias.value) *
        numerical32 optPred.gammaTau.value ≤ vHi := by
      have hM := mul_le_mul hSVB.2 hGtC.2.2 hGtC.2.1 (by linarith only [hvLo])
      linarith only [hM]
    have hOR : (1 / 128 : ℚ) ≤ sgn * numerical32 optPred.reward.value ∧
        sgn * numerical32 optPred.reward.value ≤ rHi := by
      rw [hOptRewEq]; exact ⟨(hOptR hitOpt).1, (hOptR hitOpt).2.1⟩
    rcases hSgn with rfl | rfl
    · rw [one_mul] at hOR hGV0 hGVHi ⊢
      exact ⟨by linarith only [hE.1, hOR.1, hGV0], by linarith only [hE.2, hOR.2, hGVHi]⟩
    · have hG1 : (-1 : ℚ) * (numerical32 p.stateValue.bias.value *
          numerical32 optPred.gammaTau.value) =
          ((-1 : ℚ) * numerical32 p.stateValue.bias.value) * numerical32 optPred.gammaTau.value :=
        by ring
      exact ⟨by linarith only [hE.2, hOR.1, hGV0, hG1],
        by linarith only [hE.1, hOR.2, hGVHi, hG1]⟩
  have hLinUpd : ∀ (head : LinearHead 16) (tgt : ValueScalar) (hLo hHi tLo tHi : ℚ),
      0 ≤ hLo → hLo ≤ sgn * numerical32 head.bias.value →
      sgn * numerical32 head.bias.value ≤ hHi → hHi ≤ 1 →
      (3 / 512 : ℚ) ≤ tLo → tLo ≤ sgn * numerical32 tgt.value →
      sgn * numerical32 tgt.value ≤ tHi → tHi ≤ 1 →
      let newB := (head.updateCosted defaultPlannerStepSize
        (Vector.replicate 16 zeroLatent) tgt).val.bias
      (1 - numerical32 defaultPlannerStepSize.value) * hLo +
        numerical32 defaultPlannerStepSize.value * tLo - 1 / 1048576 ≤
          sgn * numerical32 newB.value ∧
      sgn * numerical32 newB.value ≤
        (1 - numerical32 defaultPlannerStepSize.value) * hHi +
        numerical32 defaultPlannerStepSize.value * tHi + 1 / 1048576 := by
    intro head tgt hLo hHi tLo tHi hh0 hh1 hh2 hhU ht0 ht1 ht2 htU
    change _ ∧ _
    have hBiEq : (head.updateCosted defaultPlannerStepSize
        (Vector.replicate 16 zeroLatent) tgt).val.bias =
        updateBias64 defaultPlannerStepSize
          ((Conversion.widen tgt.value).sub
            (Conversion.widen (head.eval (Vector.replicate 16 zeroLatent)).value)) head.bias :=
      LinearHead.update_bias_eq head defaultPlannerStepSize (Vector.replicate 16 zeroLatent) tgt
    rw [hBiEq]
    have hHB1 : |numerical32 head.bias.value| ≤ 1 := le_trans (hAbsOf hh0 hh1 hh2) hhU
    have hTB1 : |numerical32 tgt.value| ≤ 1 :=
      le_trans (hAbsOf (by linarith only [ht0]) ht1 ht2) htU
    have hEvN : numerical32 (head.eval (Vector.replicate 16 zeroLatent)).value =
        numerical32 head.bias.value := linearHead_eval_zero_num head
    set err64 := (Conversion.widen tgt.value).sub
      (Conversion.widen (head.eval (Vector.replicate 16 zeroLatent)).value)
    have hSub := b64_sub_err_8 (Conversion.widen tgt.value)
      (Conversion.widen (head.eval (Vector.replicate 16 zeroLatent)).value)
      (Conversion.widen_finite _ tgt.legal.1)
      (Conversion.widen_finite _ (head.eval (Vector.replicate 16 zeroLatent)).legal.1)
      (by rw [numerical_widen_exact _ tgt.legal.1]; linarith only [hTB1])
      (by rw [numerical_widen_exact _ (head.eval (Vector.replicate 16 zeroLatent)).legal.1, hEvN]
          linarith only [hHB1])
    have hSE := abs_le.mp hSub.2
    rw [numerical_widen_exact _ tgt.legal.1,
      numerical_widen_exact _ (head.eval (Vector.replicate 16 zeroLatent)).legal.1, hEvN] at hSE
    have hSubAbs : |numerical64 err64| ≤ 4 := by
      have hA := abs_sub (numerical32 tgt.value) (numerical32 head.bias.value)
      have hT := abs_sub_abs_le_abs_sub (numerical64 err64)
        (numerical32 tgt.value - numerical32 head.bias.value)
      have hSE0 : |numerical64 err64 - (numerical32 tgt.value - numerical32 head.bias.value)| ≤
          1 / 68719476736 := abs_le.mpr hSE
      linarith only [hT, hSE0, hA, hTB1, hHB1]
    have hUpd := updateBias64_approx err64 head.bias hSub.1 hSubAbs (le_trans hHB1 (by norm_num))
    have hUE := abs_le.mp hUpd
    have hA1 : 0 ≤ 1 - numerical32 defaultPlannerStepSize.value := by linarith only [hAB.2]
    have hA0 : 0 ≤ numerical32 defaultPlannerStepSize.value := by linarith only [hAB.1]
    have hC1 : (1 - numerical32 defaultPlannerStepSize.value) * hLo ≤
        (1 - numerical32 defaultPlannerStepSize.value) * (sgn * numerical32 head.bias.value) :=
      mul_le_mul_of_nonneg_left hh1 hA1
    have hC2 : (1 - numerical32 defaultPlannerStepSize.value) *
        (sgn * numerical32 head.bias.value) ≤
        (1 - numerical32 defaultPlannerStepSize.value) * hHi :=
      mul_le_mul_of_nonneg_left hh2 hA1
    have hD1 : numerical32 defaultPlannerStepSize.value * tLo ≤
        numerical32 defaultPlannerStepSize.value * (sgn * numerical32 tgt.value) :=
      mul_le_mul_of_nonneg_left ht1 hA0
    have hD2 : numerical32 defaultPlannerStepSize.value * (sgn * numerical32 tgt.value) ≤
        numerical32 defaultPlannerStepSize.value * tHi :=
      mul_le_mul_of_nonneg_left ht2 hA0
    rcases hSgn with rfl | rfl
    · constructor <;> nlinarith only [hUE.1, hUE.2, hSE.1, hSE.2, hC1, hC2, hD1, hD2, hAB.1, hAB.2]
    · constructor <;> nlinarith only [hUE.1, hUE.2, hSE.1, hSE.2, hC1, hC2, hD1, hD2, hAB.1, hAB.2]
  have hOptNew := hLinUpd (p.optionValues.get hitOpt) optTarget 0 1 (3 / 512)
    (rHi + vHi + 1 / 1024) (le_refl 0) (hOptV hitOpt).1 (hOptV hitOpt).2 (le_refl 1) (le_refl _)
    hOptTgtB.1 hOptTgtB.2 (by linarith only [hrHi, hvHi])
  dsimp only at hOptNew
  set optB : ℚ := sgn * numerical32 ((p.optionValues.get hitOpt).updateCosted
    defaultPlannerStepSize (Vector.replicate 16 zeroLatent) optTarget).val.bias.value
  have hOptNew1 : (1 - numerical32 defaultPlannerStepSize.value) * 0 +
      numerical32 defaultPlannerStepSize.value * (3 / 512) - 1 / 1048576 ≤ optB := hOptNew.1
  have hOptNew2 : optB ≤ (1 - numerical32 defaultPlannerStepSize.value) * 1 +
      numerical32 defaultPlannerStepSize.value * (rHi + vHi + 1 / 1024) + 1 / 1048576 := hOptNew.2
  have hOptNewLo : (1 / 65536 : ℚ) ≤ optB := by
    have hR : (1 - numerical32 defaultPlannerStepSize.value) * 0 +
        numerical32 defaultPlannerStepSize.value * (3 / 512) =
        (3 / 512) * numerical32 defaultPlannerStepSize.value := by ring
    linarith only [hOptNew1, hR, hAB.1]
  have hOptNewHi : optB ≤ 1 := by
    have hMul : numerical32 defaultPlannerStepSize.value * (1 - (rHi + vHi + 1 / 1024)) ≥
        (9 / 1024) * (1 - (1 / 4 + 1 / 2 + 1 / 1024)) :=
      mul_le_mul hAB.1 (by linarith only [hrHi, hvHi]) (by norm_num) (by linarith only [hAB.1])
    have hR : (1 - numerical32 defaultPlannerStepSize.value) * 1 +
        numerical32 defaultPlannerStepSize.value * (rHi + vHi + 1 / 1024) =
        1 - numerical32 defaultPlannerStepSize.value * (1 - (rHi + vHi + 1 / 1024)) := by ring
    linarith only [hOptNew2, hR, hMul]
  have hJointB : (3 / 512 : ℚ) ≤ sgn * numerical32 (maxValueScalar primTarget optTarget).value ∧
      sgn * numerical32 (maxValueScalar primTarget optTarget).value ≤ rHi + vHi + 1 / 1024 := by
    unfold maxValueScalar
    split
    · exact hOptTgtB
    · exact hPrimTgtB
  have hVNew := hLinUpd p.stateValue (maxValueScalar primTarget optTarget) (1 / 256) vHi
    (3 / 512) (rHi + vHi + 1 / 1024) (by norm_num) hSVB.1 hSVB.2 (by linarith only [hvHi])
    (le_refl _) hJointB.1 hJointB.2 (by linarith only [hrHi, hvHi])
  dsimp only at hVNew
  set vB : ℚ := sgn * numerical32 (p.stateValue.updateCosted defaultPlannerStepSize
    (Vector.replicate 16 zeroLatent) (maxValueScalar primTarget optTarget)).val.bias.value
  have hVNew1 : (1 - numerical32 defaultPlannerStepSize.value) * (1 / 256) +
      numerical32 defaultPlannerStepSize.value * (3 / 512) - 1 / 1048576 ≤ vB := hVNew.1
  have hVNew2 : vB ≤ (1 - numerical32 defaultPlannerStepSize.value) * vHi +
      numerical32 defaultPlannerStepSize.value * (rHi + vHi + 1 / 1024) + 1 / 1048576 := hVNew.2
  have hVNewLo : (1 / 256 : ℚ) ≤ vB := by
    have hR : (1 - numerical32 defaultPlannerStepSize.value) * (1 / 256) +
        numerical32 defaultPlannerStepSize.value * (3 / 512) =
        1 / 256 + (1 / 512) * numerical32 defaultPlannerStepSize.value := by ring
    linarith only [hVNew1, hR, hAB.1]
  have hVNewHi : vB ≤ vHi + 1 / 128 := by
    have hR0 : 0 ≤ rHi := by linarith only [hTrR.1, hTrR.2]
    have hMul : numerical32 defaultPlannerStepSize.value * (rHi + 1 / 1024) ≤
        (11 / 1024) * (1 / 4 + 1 / 1024) :=
      mul_le_mul hAB.2 (by linarith only [hrHi]) (by linarith only [hR0]) (by norm_num)
    have hR : (1 - numerical32 defaultPlannerStepSize.value) * vHi +
        numerical32 defaultPlannerStepSize.value * (rHi + vHi + 1 / 1024) =
        vHi + numerical32 defaultPlannerStepSize.value * (rHi + 1 / 1024) := by ring
    linarith only [hVNew2, hR, hMul]
  rw [hNextDef]
  refine ⟨⟨hTrR, hOptR, hTrBias0, hOptOutBias0, hSVTB, ?_, ?_, ?_, hPull.2⟩, ?_, ?_,
    QuerySet.nextPopulatedQuery_populatedCount p.queries hPop, rfl, rfl⟩
  · dsimp only
    rw [hOptResEq]; dsimp only
    change (1 / 256 : ℚ) ≤ sgn * numerical32 (p.stateValue.updateCosted defaultPlannerStepSize
        pulled.2.1.latent (maxValueScalar primTarget optTarget)).val.bias.value ∧
      sgn * numerical32 (p.stateValue.updateCosted defaultPlannerStepSize
        pulled.2.1.latent (maxValueScalar primTarget optTarget)).val.bias.value ≤ vHi + 1 / 128
    rw [hQLat]; exact ⟨hVNewLo, hVNewHi⟩
  · intro o
    rw [hOptResEq]; dsimp only
    set updOpt := ((p.optionValues.get hitOpt).updateCosted defaultPlannerStepSize
      pulled.2.1.latent optTarget).val
    by_cases hEq : o.val = hitOpt.val
    · have hGet : (p.optionValues.set hitOpt.val updOpt hitOpt.isLt).get o = updOpt := by
        have hFin : o = hitOpt := Fin.ext hEq
        rw [hFin]; exact Vector.getElem_set_self hitOpt.isLt
      rw [hGet]; dsimp only [updOpt]; change 0 ≤ _ ∧ _ ≤ 1; rw [hQLat]
      exact ⟨by linarith only [hOptNewLo], hOptNewHi⟩
    · have hGet : (p.optionValues.set hitOpt.val updOpt hitOpt.isLt).get o =
          p.optionValues.get o := Vector.getElem_set_ne hitOpt.isLt o.isLt (Ne.symm hEq)
      rw [hGet]; exact hOptV o
  · intro a ha
    have hNe : pulled.2.1.action.val ≠ a.val := by rw [hQAct]; exact Ne.symm ha
    set updQ := ((p.actionValues.get pulled.2.1.action).updateCosted
      (AgentConfig.forWire w).plannerConfig.planStepSize pulled.2.1.latent primTarget).val
    have hGet : (p.actionValues.set pulled.2.1.action.val updQ pulled.2.1.action.isLt).get a =
        p.actionValues.get a := Vector.getElem_set_ne pulled.2.1.action.isLt a.isLt hNe
    rw [hGet]; exact hAV a ha
  · rw [hOptResEq]; dsimp only
    set updOpt := ((p.optionValues.get hitOpt).updateCosted defaultPlannerStepSize
      pulled.2.1.latent optTarget).val
    have hGet : (p.optionValues.set hitOpt.val updOpt hitOpt.isLt).get hitOpt = updOpt :=
      Vector.getElem_set_self hitOpt.isLt
    rw [hGet]; dsimp only [updOpt]; change (1 / 65536 : ℚ) ≤ _; rw [hQLat]; exact hOptNewLo
  · intro o hNe
    rw [hOptResEq]; dsimp only
    exact Vector.getElem_set_ne hitOpt.isLt o.isLt (fun h => hNe (Fin.ext h.symm))
end AcornVerif.V2.AgentV2SensitivityColdPlan
