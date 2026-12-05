module

public import AcornVerif.V2.AgentV2SensitivityColdPlan

@[expose] public section

namespace AcornVerif.V2.AgentV2SensitivityColdAfterLearn

open Acorn Acorn.Poly Acorn.Wire
open Acorn.V2.Agent Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2Sensitivity
open AcornVerif.V2.AgentV2SensitivityColdFloat AcornVerif.V2.AgentV2SensitivityColdCtrl
open AcornVerif.V2.AgentV2SensitivityColdPlan

theorem smdpOptionSlice_predictWithJac_zero_reward_num
    (sl : SmdpOptionSlice 16) (gamma : StrictDiscount) :
    numerical32 (sl.predictWithJacCosted gamma
      (Vector.replicate 16 zeroLatent)).val.pred.reward.value =
      numerical32 sl.rewardBias.value := by
  rw [SmdpOptionSlice.predictWithJacCosted_pred_eq]
  exact smdpOptionSlice_predict_zero_reward_num sl gamma
theorem smdpOptionSlice_predictWithJac_zero_outcome_num
    (sl : SmdpOptionSlice 16) (gamma : StrictDiscount)
    (hBias0 : ∀ j : Fin 16, numerical32 (sl.outcomeBias.get j).value = 0) (j : Fin 16) :
    numerical32 ((sl.predictWithJacCosted gamma
      (Vector.replicate 16 zeroLatent)).val.pred.discountedLatent.get j).value = 0 := by
  rw [SmdpOptionSlice.predictWithJacCosted_pred_eq]
  exact smdpOptionSlice_predict_zero_outcome_num sl gamma hBias0 j
theorem runSmdpBackups4_eq {cfg : PlannerConfig}
    (st : SmdpPlannerState cfg)
    (optPol : OptionPolicyFn cfg.model)
    (h0 : 0 < st.queries.populatedCount)
    (h1 : 0 < (smdpDynaBackupStep st optPol).queries.populatedCount)
    (h2 : 0 < (smdpDynaBackupStep (smdpDynaBackupStep st optPol) optPol).queries.populatedCount)
    (h3 : 0 < (smdpDynaBackupStep (smdpDynaBackupStep (smdpDynaBackupStep st optPol) optPol)
      optPol).queries.populatedCount) :
    (runSmdpBackups 4 st optPol).1 =
      smdpDynaBackupStep (smdpDynaBackupStep (smdpDynaBackupStep (smdpDynaBackupStep st optPol)
        optPol) optPol) optPol := by
  unfold runSmdpBackups runSmdpBackupsCosted
  simp only [CostedWith.bind_val, CostedWith.range_val, CostedWith.foldl_val]
  change (([0, 1, 2, 3].foldl _ (st, 0)).1) = _
  simp only [List.foldl_cons, List.foldl_nil, CostedWith.dite_val, CostedWith.bind_val,
    CostedWith.pure_val]
  rw [dite_eq_left h0]
  dsimp only [smdpDynaBackupStep] at h1 h2 h3 ⊢
  rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]

theorem smdpLearnAndPlan_fst_eq {cfg : PlannerConfig} (state : SmdpPlannerState cfg)
    (optionPolicy : OptionPolicyFn cfg.model) (input : SmdpTransitionInput cfg.model) :
    (smdpLearnAndPlan state optionPolicy input).1 =
      (runSmdpBackups cfg.planBudget (AcornVerif.V2.SmdpOptionPlanner.afterSmdpLearn state input)
        optionPolicy).1 := by
  simp only [smdpLearnAndPlan, smdpLearnAndPlanCosted,
    AcornVerif.V2.SmdpOptionPlanner.afterSmdpLearn, runSmdpBackups, CostedWith.bind_val,
    CostedWith.op_val, CostedWith.mapSite_val]
theorem v2OptionTargetProbs_maskOnly0_all_one (w : WireInterface) (opt : Fin 4) :
    (v2OptionTargetProbs (AgentConfig.forWire w) maskOnly0
      ⟨0, w.iface.maxActions.positive⟩).get opt = oneUnit := by
  unfold v2OptionTargetProbs
  have hLt : opt.val < (AgentConfig.forWire w).optionCount := opt.isLt
  change (Vector.ofFn (fun o : Fin (AgentConfig.forWire w).optionCount =>
    if 0 = (v2OptionTargetAction (AgentConfig.forWire w) maskOnly0 o).val then oneUnit
    else zeroUnit))[opt.val]'hLt = oneUnit
  rw [Vector.getElem_ofFn, v2OptionTargetAction_maskOnly0]; rfl


private theorem coldStart_afterLearn_smdpOpt (w : WireInterface) (sgn : ℚ)
    (hSgn : sgn = 1 ∨ sgn = -1) (rHi0 tHi0 rHi1 tHi1 : ℚ)
    (hrHi0 : rHi0 ≤ 1 / 8) (htHi0 : tHi0 ≤ 3)
    (hStepR : rHi0 + 1 / 8 ≤ rHi1) (hStepT : (7 / 8) * tHi0 + 5 / 4 ≤ tHi1)
    (p : SmdpPlannerState (AgentConfig.forWire w).plannerConfig)
    (inp : SmdpTransitionInput (AgentConfig.forWire w).modelConfig)
    (hOptR : ∀ opt : Fin 4,
      0 ≤ sgn * numerical32 ((p.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ∧
      sgn * numerical32 ((p.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ≤ rHi0 ∧
      0 ≤ numerical32 ((p.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).biasTrace.value ∧
      numerical32 ((p.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).biasTrace.value ≤ tHi0)
    (hOpt0 : ∀ opt : Fin 4,
      (1 / 128 : ℚ) ≤ sgn * numerical32
        ((p.smdpOptions.get opt).slices.get ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ∨
      numerical32 ((p.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value = 0)
    (hOptOutBias0 : ∀ opt : Fin 4, ∀ j : Fin 16,
      numerical32 (((p.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).outcomeBias.get j).value = 0)
    (hRew : numerical32 inp.reward.value = sgn)
    (hOptNP : ∀ opt : Fin 4,
      (inp.optionNextPolicies.get opt).get ⟨0, w.iface.maxActions.positive⟩ = oneUnit ∧
      ∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
        (inp.optionNextPolicies.get opt).get a = zeroUnit)
    (learned : SmdpPlannerState (AgentConfig.forWire w).plannerConfig)
    (hGetOpt : ∀ opt : Fin 4, learned.smdpOptions.get opt =
      ((p.smdpOptions.get opt).updateCosted .retrace defaultPlannerLambda defaultPlannerStepSize
        oneUnit oneUnit defaultOptionTermProb (inp.optionNextPolicies.get opt)
        (Vector.replicate 16 zeroLatent) (Vector.replicate 16 zeroLatent)
        ⟨0, w.iface.maxActions.positive⟩ inp.reward).val) :
    (∀ opt : Fin 4,
      (1 / 128 : ℚ) ≤ sgn * numerical32 ((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ∧
      sgn * numerical32 ((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ≤ rHi1 ∧
      0 ≤ numerical32 ((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).biasTrace.value ∧
      numerical32 ((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).biasTrace.value ≤ tHi1) ∧
    (∀ opt : Fin 4, ∀ j : Fin 16,
      numerical32 (((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).outcomeBias.get j).value = 0) := by
  have hAbsOf : ∀ {x hi : ℚ}, 0 ≤ sgn * x → sgn * x ≤ hi → |x| ≤ hi := fun h1 h2 => by
    rcases hSgn with rfl | rfl <;>
      exact abs_le.mpr ⟨by linarith only [h1, h2], by linarith only [h1, h2]⟩
  have hAB := defaultPlannerStepSize_bounds
  have hGB := defaultPlannerGamma_bounds
  have hRewAbs : |numerical32 inp.reward.value| ≤ 1 := by
    rw [hRew]; rcases hSgn with rfl | rfl <;> norm_num
  have hOptNew : ∀ opt : Fin 4,
      (1 / 128 : ℚ) ≤ sgn * numerical32 ((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ∧
      sgn * numerical32 ((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ≤ rHi1 ∧
      0 ≤ numerical32 ((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).biasTrace.value ∧
      numerical32 ((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).biasTrace.value ≤ tHi1 := by
    intro opt
    rw [hGetOpt opt]; unfold SmdpOptionModel.updateCosted
    simp only [CostedWith.bind_val, CostedWith.mapVector_val, CostedWith.ofFn_val,
      CostedWith.mapFinIdx_val, CostedWith.op_val]
    set om := p.smdpOptions.get opt
    set sl := om.slices.get ⟨0, w.iface.maxActions.positive⟩
    have hGam : om.gamma = defaultPlannerGamma := p.optionsGammaAligned opt
    have hPos : 0 < (AgentConfig.forWire w).plannerConfig.model.actionCount :=
      w.iface.maxActions.positive
    have hSlGet : ∀ (f : (idx : Nat) →
        SmdpOptionSlice (AgentConfig.forWire w).plannerConfig.model.latentDim →
        idx < (AgentConfig.forWire w).plannerConfig.model.actionCount →
        SmdpOptionSlice (AgentConfig.forWire w).plannerConfig.model.latentDim),
        (om.slices.mapFinIdx f).get ⟨0, hPos⟩ = f 0 sl hPos := fun f =>
      Vector.getElem_mapFinIdx hPos
    have hRTCR : offPolicyTraceWeight .retrace defaultPlannerLambda oneUnit oneUnit =
        defaultPlannerLambda := by decide
    rw [hSlGet, hRTCR]; simp only [beq_self_eq_true]
    unfold SmdpOptionSlice.applyTdCosted activateSliceTracesCosted
      updateSliceScalarHeadCosted storeSliceTracesCosted
    simp only [CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
    have hGamR : smdpRewardTarget64 om.gamma = smdpRewardTarget64 defaultPlannerGamma :=
      congrArg smdpRewardTarget64 hGam
    have hGamS : storeTraceAfterTermination om.gamma =
        storeTraceAfterTermination defaultPlannerGamma :=
      congrArg storeTraceAfterTermination hGam
    rw [hGamR, hGamS]
    have hOptRSl : (0 : ℚ) ≤ sgn * numerical32 sl.rewardBias.value ∧
        sgn * numerical32 sl.rewardBias.value ≤ rHi0 ∧
        0 ≤ numerical32 sl.biasTrace.value ∧ numerical32 sl.biasTrace.value ≤ tHi0 := hOptR opt
    have hOpt0Sl : (1 / 128 : ℚ) ≤ sgn * numerical32 sl.rewardBias.value ∨
        numerical32 sl.rewardBias.value = 0 := hOpt0 opt
    have hPredPrevN : numerical32 ((sl.predictWithJacCosted om.gamma
        (Vector.replicate 16 zeroLatent)).val.pred.reward.value) =
        numerical32 sl.rewardBias.value :=
      smdpOptionSlice_predictWithJac_zero_reward_num sl om.gamma
    have hPredNextN : numerical32 ((om.expectedPredictCosted (Vector.replicate 16 zeroLatent)
        (inp.optionNextPolicies.get opt)).val.reward.value) = numerical32 sl.rewardBias.value :=
      expectedPredict_maskOnly0_reward w.iface.maxActions.positive om _
        (hOptNP opt).1 (hOptNP opt).2
    have hOldAbs : |numerical32 sl.rewardBias.value| ≤ 1 / 8 :=
      le_trans (hAbsOf hOptRSl.1 hOptRSl.2.1) hrHi0
    have hTgt64 := smdpRewardTarget64_approx inp.reward
      ((om.expectedPredictCosted (Vector.replicate 16 zeroLatent)
        (inp.optionNextPolicies.get opt)).val.reward) hRewAbs
      (by rw [hPredNextN]; linarith only [hOldAbs])
    set tgt64 := smdpRewardTarget64 defaultPlannerGamma defaultOptionTermProb inp.reward
      ((om.expectedPredictCosted (Vector.replicate 16 zeroLatent)
        (inp.optionNextPolicies.get opt)).val.reward)
    have hTgt64' : tgt64.Finite ∧ |numerical64 tgt64 - (numerical32 inp.reward.value +
        numerical32 defaultPlannerGamma.value * (3 / 4) * numerical32 sl.rewardBias.value)| ≤
        1 / 1048576 := by simpa only [hPredNextN] using hTgt64
    have hTgtAbs : |numerical64 tgt64| ≤ 2 := by
      have hT := abs_sub_abs_le_abs_sub (numerical64 tgt64)
        (numerical32 inp.reward.value +
          numerical32 defaultPlannerGamma.value * (3 / 4) * numerical32 sl.rewardBias.value)
      have hA := abs_add_le (numerical32 inp.reward.value)
        (numerical32 defaultPlannerGamma.value * (3 / 4) * numerical32 sl.rewardBias.value)
      have hP : |numerical32 defaultPlannerGamma.value * (3 / 4) *
          numerical32 sl.rewardBias.value| ≤ 1 / 8 := by
        rw [abs_mul, abs_of_nonneg (by linarith only [hGB.1])]
        have hM := mul_le_mul (by linarith only [hGB.2] :
          numerical32 defaultPlannerGamma.value * (3 / 4) ≤ 1) hOldAbs (abs_nonneg _) (by norm_num)
        linarith only [hM]
      linarith only [hT, hTgt64'.2, hA, hRewAbs, hP]
    set predRew := (sl.predictWithJacCosted om.gamma
      (Vector.replicate 16 zeroLatent)).val.pred.reward
    set delta64 := tgt64.sub (Conversion.widen predRew.value)
    have hDelta := b64_sub_err_8 tgt64 (Conversion.widen predRew.value)
      hTgt64'.1 (Conversion.widen_finite _ predRew.legal.1) (le_trans hTgtAbs (by norm_num))
      (by rw [numerical_widen_exact _ predRew.legal.1, hPredPrevN]; linarith only [hOldAbs])
    have hDE := abs_le.mp hDelta.2; have hTE := abs_le.mp hTgt64'.2
    rw [numerical_widen_exact _ predRew.legal.1, hPredPrevN] at hDE
    have hDeltaSgn : (1 / 2 : ℚ) ≤ sgn * numerical64 delta64 ∧
        sgn * numerical64 delta64 ≤ 3 / 2 := by
      have hSubC : 0 ≤ (1 - numerical32 defaultPlannerGamma.value * (3 / 4)) *
          (sgn * numerical32 sl.rewardBias.value) ∧
          (1 - numerical32 defaultPlannerGamma.value * (3 / 4)) *
          (sgn * numerical32 sl.rewardBias.value) ≤ 1 / 16 := by
        have hK0 : 0 ≤ 1 - numerical32 defaultPlannerGamma.value * (3 / 4) := by
          linarith only [hGB.2]
        have hK1 : 1 - numerical32 defaultPlannerGamma.value * (3 / 4) ≤ 1 / 2 := by
          linarith only [hGB.1]
        exact ⟨mul_nonneg hK0 hOptRSl.1, by
          have hM := mul_le_mul hK1 (le_trans hOptRSl.2.1 hrHi0) hOptRSl.1 (by norm_num)
          linarith only [hM]⟩
      rcases hSgn with rfl | rfl
      · rw [hRew] at hTE; rw [one_mul] at hSubC ⊢
        exact ⟨by linarith only [hDE.1, hTE.1, hSubC.2], by linarith only [hDE.2, hTE.2, hSubC.1]⟩
      · rw [hRew] at hTE
        exact ⟨by linarith only [hDE.2, hTE.2, hSubC.2], by linarith only [hDE.1, hTE.1, hSubC.1]⟩
    have hDeltaAbs : |numerical64 delta64| ≤ 4 :=
      le_trans (hAbsOf (by linarith only [hDeltaSgn.1]) hDeltaSgn.2) (by norm_num)
    set actTr := activateBiasTrace defaultPlannerLambda sl.biasTrace true
    have hActB := activateBiasTrace_default_bounds sl.biasTrace tHi0 htHi0
      hOptRSl.2.2.1 hOptRSl.2.2.2
    have hActB1 : (1 - 1 / 1024 : ℚ) ≤ numerical32 actTr.value := hActB.1
    have hActB2 : numerical32 actTr.value ≤ (7 / 8) * tHi0 + 5 / 4 := hActB.2
    have hActNz : actTr.value.magnitudeEq 0 = false :=
      magnitudeEq_zero_false_of_pos _ actTr.legal.1 (by linarith only [hActB1])
    have hSafeEq : safeUpdateWeight64 defaultPlannerStepSize delta64 sl.rewardBias actTr =
        updateWeight64 defaultPlannerStepSize delta64 sl.rewardBias actTr.value := by
      unfold safeUpdateWeight64; rw [hActNz]; rfl
    have hUpd := updateWeight64_approx delta64 sl.rewardBias actTr.value hDelta.1 hDeltaAbs
      (le_trans hOldAbs (by norm_num)) actTr.legal.1 (by linarith only [hActB1])
      (by linarith only [hActB2, htHi0])
    have hUE := abs_le.mp hUpd
    have hStoredB := storeTrace_default_bounds actTr ((7 / 8) * tHi0 + 5 / 4)
      (by linarith only [htHi0]) (by linarith only [hActB1]) hActB2
    have hDTLo : (1 / 4 : ℚ) ≤ (sgn * numerical64 delta64) * numerical32 actTr.value := by
      have hM := mul_le_mul hDeltaSgn.1 hActB1 (by norm_num) (by linarith only [hDeltaSgn.1])
      linarith only [hM]
    have hDTHi : (sgn * numerical64 delta64) * numerical32 actTr.value ≤
        (3 / 2) * (tHi0 + 5 / 4) := by
      have hM := mul_le_mul hDeltaSgn.2
        (by linarith only [hActB2, hOptRSl.2.2.1, hOptRSl.2.2.2] :
          numerical32 actTr.value ≤ tHi0 + 5 / 4) (by linarith only [hActB1]) (by norm_num)
      linarith only [hM]
    have hRingP : ∀ a e t : ℚ, a * e * t = a * (e * t) := fun _ _ _ => mul_assoc _ _ _
    have hRingN : ∀ a e t : ℚ, (-1 : ℚ) * (a * e * t) = a * (((-1 : ℚ) * e) * t) := fun _ _ _ => by
      ring
    refine ⟨?_, ?_, hStoredB.1, le_trans hStoredB.2 hStepT⟩
    · rw [hSafeEq]
      rcases hOpt0Sl with hGe | hZ
      · rcases hSgn with rfl | rfl
        · rw [one_mul] at hDTLo hGe ⊢
          have hRg := hRingP (numerical32 defaultPlannerStepSize.value) (numerical64 delta64)
            (numerical32 actTr.value)
          nlinarith only [hUE.1, hDTLo, hAB.1, hGe, hRg]
        · have hRg := hRingN (numerical32 defaultPlannerStepSize.value) (numerical64 delta64)
            (numerical32 actTr.value)
          nlinarith only [hUE.2, hDTLo, hAB.1, hGe, hRg]
      · have hProd1 : (1 - 1 / 512 : ℚ) ≤ sgn * numerical64 delta64 := by
          rcases hSgn with rfl | rfl
          · rw [hRew, hZ] at hTE; rw [hZ] at hDE; rw [one_mul]; linarith only [hDE.1, hTE.1]
          · rw [hRew, hZ] at hTE; rw [hZ] at hDE; linarith only [hDE.2, hTE.2]
        have hDT1 : (63 / 64 : ℚ) ≤ (sgn * numerical64 delta64) * numerical32 actTr.value := by
          have hM := mul_le_mul hProd1 hActB1 (by norm_num) (by linarith only [hProd1])
          linarith only [hM]
        rcases hSgn with rfl | rfl
        · rw [one_mul] at hDT1 ⊢; rw [hZ] at hUE
          have hRg := hRingP (numerical32 defaultPlannerStepSize.value) (numerical64 delta64)
            (numerical32 actTr.value)
          nlinarith only [hUE.1, hDT1, hAB.1, hRg]
        · rw [hZ] at hUE
          have hRg := hRingN (numerical32 defaultPlannerStepSize.value) (numerical64 delta64)
            (numerical32 actTr.value)
          nlinarith only [hUE.2, hDT1, hAB.1, hRg]
    · rw [hSafeEq]
      rcases hSgn with rfl | rfl
      · rw [one_mul] at hDTLo hDTHi hOptRSl ⊢
        have hRg := hRingP (numerical32 defaultPlannerStepSize.value) (numerical64 delta64)
          (numerical32 actTr.value)
        nlinarith only [hUE.2, hDTLo, hDTHi, htHi0, hAB.1, hAB.2, hOptRSl.2.1, hStepR, hRg]
      · have hRg := hRingN (numerical32 defaultPlannerStepSize.value) (numerical64 delta64)
          (numerical32 actTr.value)
        nlinarith only [hUE.1, hDTLo, hDTHi, htHi0, hAB.1, hAB.2, hOptRSl.2.1, hStepR, hRg]
  have hOptOutNew : ∀ opt : Fin 4, ∀ j : Fin 16,
      numerical32 (((learned.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).outcomeBias.get j).value = 0 := by
    intro opt j
    rw [hGetOpt opt]; unfold SmdpOptionModel.updateCosted
    simp only [CostedWith.bind_val, CostedWith.mapVector_val, CostedWith.ofFn_val,
      CostedWith.mapFinIdx_val, CostedWith.op_val]
    set om := p.smdpOptions.get opt
    set sl := om.slices.get ⟨0, w.iface.maxActions.positive⟩
    have hGam : om.gamma = defaultPlannerGamma := p.optionsGammaAligned opt
    have hPos : 0 < (AgentConfig.forWire w).plannerConfig.model.actionCount :=
      w.iface.maxActions.positive
    have hSlGet : ∀ (f : (idx : Nat) →
        SmdpOptionSlice (AgentConfig.forWire w).plannerConfig.model.latentDim →
        idx < (AgentConfig.forWire w).plannerConfig.model.actionCount →
        SmdpOptionSlice (AgentConfig.forWire w).plannerConfig.model.latentDim),
        (om.slices.mapFinIdx f).get ⟨0, hPos⟩ = f 0 sl hPos := fun f =>
      Vector.getElem_mapFinIdx hPos
    have hRTCR : offPolicyTraceWeight .retrace defaultPlannerLambda oneUnit oneUnit =
        defaultPlannerLambda := by decide
    rw [hSlGet, hRTCR]; simp only [beq_self_eq_true]
    unfold SmdpOptionSlice.applyTdCosted updateSliceOutcomeCosted
    simp only [CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
    have hOfFnOut : ∀ {α : Type}
        (f : Fin (AgentConfig.forWire w).plannerConfig.model.latentDim → α),
        (Vector.ofFn f).get j = f j := fun _ => Vector.getElem_ofFn j.isLt
    rw [hOfFnOut, hOfFnOut]
    have hPredNext0 : numerical32 ((om.expectedPredictCosted (Vector.replicate 16 zeroLatent)
        (inp.optionNextPolicies.get opt)).val.discountedLatent.get j).value = 0 :=
      expectedPredict_maskOnly0_zero_outcome_num w.iface.maxActions.positive om _
        (hOptNP opt).1 (hOptNP opt).2 (hOptOutBias0 opt) j
    have hPredPrev0 : numerical32 ((sl.predictWithJacCosted om.gamma
        (Vector.replicate 16 zeroLatent)).val.pred.discountedLatent.get j).value = 0 :=
      smdpOptionSlice_predictWithJac_zero_outcome_num sl om.gamma (hOptOutBias0 opt) j
    have hTgtEq : smdpOutcomeCoordTarget64 om.gamma defaultOptionTermProb
        ((Vector.replicate 16 zeroLatent).get j)
        ((om.expectedPredictCosted (Vector.replicate 16 zeroLatent)
          (inp.optionNextPolicies.get opt)).val.discountedLatent.get j) =
        smdpOutcomeCoordTarget64 defaultPlannerGamma defaultOptionTermProb zeroLatent
          ((om.expectedPredictCosted (Vector.replicate 16 zeroLatent)
            (inp.optionNextPolicies.get opt)).val.discountedLatent.get j) := by
      have hNextZ : (Vector.replicate 16 zeroLatent).get j = zeroLatent :=
        AgentV2SensitivityFloat.vec_get_replicate zeroLatent j
      exact (congrArg (fun g => smdpOutcomeCoordTarget64 g defaultOptionTermProb
        ((Vector.replicate 16 zeroLatent).get j) _) hGam).trans
        (congrArg (fun x => smdpOutcomeCoordTarget64 defaultPlannerGamma
          defaultOptionTermProb x _) hNextZ)
    set tgt64 := smdpOutcomeCoordTarget64 om.gamma defaultOptionTermProb
      ((Vector.replicate 16 zeroLatent).get j)
      ((om.expectedPredictCosted (Vector.replicate 16 zeroLatent)
        (inp.optionNextPolicies.get opt)).val.discountedLatent.get j)
    have hTgt0 : tgt64.Finite ∧ numerical64 tgt64 = 0 :=
      hTgtEq.symm ▸ smdpOutcomeCoordTarget64_zero _ hPredNext0
    set prevOut := (sl.predictWithJacCosted om.gamma
      (Vector.replicate 16 zeroLatent)).val.pred.discountedLatent.get j
    have hDiff0 : (tgt64.sub (Conversion.widen prevOut.value)).Finite ∧
        numerical64 (tgt64.sub (Conversion.widen prevOut.value)) = 0 := by
      rcases b64_zero_or_negZero _ hTgt0.1 hTgt0.2 with hT | hT <;>
      rcases b32_zero_or_negZero _ prevOut.legal.1 hPredPrev0 with hP | hP <;>
        rw [hT, hP] <;> exact ⟨by decide, by decide⟩
    exact safeUpdateWeight64_zero_of_zero_err _ (sl.outcomeBias.get j) _ hDiff0.1 hDiff0.2
      (hOptOutBias0 opt j)
  exact ⟨hOptNew, hOptOutNew⟩

private theorem coldStart_afterLearn_realVal (w : WireInterface) (sgn : ℚ)
    (hSgn : sgn = 1 ∨ sgn = -1) (vHi0 tHi0 vHi1 tHi1 : ℚ)
    (hvHi0 : vHi0 ≤ 1 / 4) (htHi0 : tHi0 ≤ 3)
    (hStepV : vHi0 + 1 / 8 ≤ vHi1) (hStepT : (7 / 8) * tHi0 + 5 / 4 ≤ tHi1)
    (p : SmdpPlannerState (AgentConfig.forWire w).plannerConfig)
    (inp : SmdpTransitionInput (AgentConfig.forWire w).modelConfig)
    (hSVTB : 0 ≤ numerical32 p.stateValueTrace.bias.value ∧
      numerical32 p.stateValueTrace.bias.value ≤ tHi0)
    (hSVB : 0 ≤ sgn * numerical32 p.stateValue.bias.value ∧
      sgn * numerical32 p.stateValue.bias.value ≤ vHi0)
    (hSV0 : (1 / 256 : ℚ) ≤ sgn * numerical32 p.stateValue.bias.value ∨
      numerical32 p.stateValue.bias.value = 0)
    (hAV : ∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
      p.actionValues.get a = LinearHead.initial 16 ∧
      p.actionValueTraces.get a = LinearTrace.zero 16)
    (hPrevLat : inp.prevLatent = Vector.replicate 16 zeroLatent)
    (hNextLat : inp.nextLatent = Vector.replicate 16 zeroLatent)
    (hAct : inp.action = ⟨0, w.iface.maxActions.positive⟩)
    (hRew : numerical32 inp.reward.value = sgn)
    (hBeh : inp.behaviorProb = oneUnit) (hTgt : inp.targetProb = oneUnit) :
    let after := AcornVerif.V2.SmdpOptionPlanner.afterSmdpLearn p inp
    (0 ≤ numerical32 after.stateValueTrace.bias.value ∧
      numerical32 after.stateValueTrace.bias.value ≤ tHi1) ∧
    ((1 / 256 : ℚ) ≤ sgn * numerical32 after.stateValue.bias.value ∧
      sgn * numerical32 after.stateValue.bias.value ≤ vHi1) ∧
    (∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
      after.actionValues.get a = LinearHead.initial 16 ∧
      after.actionValueTraces.get a = LinearTrace.zero 16) := by
  intro after
  have hAbsOf : ∀ {x hi : ℚ}, 0 ≤ sgn * x → sgn * x ≤ hi → |x| ≤ hi := fun h1 h2 => by
    rcases hSgn with rfl | rfl <;>
      exact abs_le.mpr ⟨by linarith only [h1, h2], by linarith only [h1, h2]⟩
  have hAB := defaultPlannerStepSize_bounds
  have hGB := defaultPlannerGamma_bounds
  have hRewAbs : |numerical32 inp.reward.value| ≤ 1 := by
    rw [hRew]; rcases hSgn with rfl | rfl <;> norm_num
  have hRealRho : realTransitionWeight (AgentConfig.forWire w).plannerConfig.model.traceMode
      oneUnit oneUnit = oneUnit := by
    change realTransitionWeight .retrace oneUnit oneUnit = oneUnit; decide
  have hRealTC : offPolicyTraceWeight (AgentConfig.forWire w).plannerConfig.model.traceMode
      (AgentConfig.forWire w).plannerConfig.model.lambda oneUnit oneUnit =
      defaultPlannerLambda := by
    change offPolicyTraceWeight .retrace defaultPlannerLambda oneUnit oneUnit =
      defaultPlannerLambda; decide
  have hGamCfg : (AgentConfig.forWire w).plannerConfig.gamma = defaultPlannerGamma := rfl
  have hStpCfg : (AgentConfig.forWire w).plannerConfig.planStepSize = defaultPlannerStepSize := rfl
  have hStepEq := AcornVerif.V2.SmdpOptionPlanner.smdpRealUpdate_step_eq p inp
  dsimp only at hStepEq
  have hAfterSVTB : 0 ≤ numerical32 after.stateValueTrace.bias.value ∧
      numerical32 after.stateValueTrace.bias.value ≤ tHi1 := by
    rw [hStepEq.1, hTgt, hBeh, hRealRho, hRealTC, hGamCfg]
    have hB := updateStateTraceEntry_default_bounds p.stateValueTrace.bias tHi0 htHi0
      hSVTB.1 hSVTB.2
    exact ⟨by linarith only [hB.1], le_trans hB.2 hStepT⟩
  have hAfterSVB : (1 / 256 : ℚ) ≤ sgn * numerical32 after.stateValue.bias.value ∧
      sgn * numerical32 after.stateValue.bias.value ≤ vHi1 := by
    rw [hStepEq.2.2.1, hStepEq.1, hPrevLat, hNextLat, hTgt, hBeh, hRealRho, hRealTC, hGamCfg,
      hStpCfg]
    have hTrB := updateStateTraceEntry_default_bounds p.stateValueTrace.bias tHi0 htHi0
      hSVTB.1 hSVTB.2
    have hTrNz : (updateStateTraceEntry defaultPlannerGamma defaultPlannerLambda oneUnit
        p.stateValueTrace.bias oneLatent).value.magnitudeEq 0 = false :=
      magnitudeEq_zero_false_of_pos _ (updateStateTraceEntry _ _ _ _ _).legal.1
        (by linarith only [hTrB.1])
    unfold safeUpdateWeight64; rw [hTrNz]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hVN : numerical32 (p.stateValue.eval (Vector.replicate 16 zeroLatent)).value =
        numerical32 p.stateValue.bias.value := linearHead_eval_zero_num p.stateValue
    have hOldAbs : |numerical32 p.stateValue.bias.value| ≤ 1 / 4 :=
      le_trans (hAbsOf hSVB.1 hSVB.2) hvHi0
    set realTgt := bellmanTarget defaultPlannerGamma inp.reward
      (p.stateValue.eval (Vector.replicate 16 zeroLatent))
    have hRealTgtApp := bellmanTarget_approx defaultPlannerGamma inp.reward
      (p.stateValue.eval (Vector.replicate 16 zeroLatent)) hRewAbs
      (by rw [hVN]; linarith only [hOldAbs])
    rw [hVN] at hRealTgtApp
    have hRTE := abs_le.mp hRealTgtApp
    have hRTgtAbs : |numerical32 realTgt.value| ≤ 2 := by
      have hT := abs_sub_abs_le_abs_sub (numerical32 realTgt.value)
        (numerical32 inp.reward.value +
          numerical32 defaultPlannerGamma.value * numerical32 p.stateValue.bias.value)
      have hA := abs_add_le (numerical32 inp.reward.value)
        (numerical32 defaultPlannerGamma.value * numerical32 p.stateValue.bias.value)
      have hP : |numerical32 defaultPlannerGamma.value *
          numerical32 p.stateValue.bias.value| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_nonneg (by linarith only [hGB.1])]
        have hM := mul_le_mul (by linarith only [hGB.2] :
          numerical32 defaultPlannerGamma.value ≤ 1) hOldAbs (abs_nonneg _) (by norm_num)
        linarith only [hM]
      linarith only [hT, hRealTgtApp, hA, hRewAbs, hP]
    set err64 := (Conversion.widen realTgt.value).sub
      (Conversion.widen (p.stateValue.eval (Vector.replicate 16 zeroLatent)).value)
    have hErr := b64_sub_err_8 (Conversion.widen realTgt.value)
      (Conversion.widen (p.stateValue.eval (Vector.replicate 16 zeroLatent)).value)
      (Conversion.widen_finite _ realTgt.legal.1)
      (Conversion.widen_finite _ (p.stateValue.eval (Vector.replicate 16 zeroLatent)).legal.1)
      (by rw [numerical_widen_exact _ realTgt.legal.1]; linarith only [hRTgtAbs])
      (by
        rw [numerical_widen_exact _ (p.stateValue.eval (Vector.replicate 16 zeroLatent)).legal.1,
          hVN]
        linarith only [hOldAbs])
    have hEE := abs_le.mp hErr.2
    rw [numerical_widen_exact _ realTgt.legal.1,
      numerical_widen_exact _ (p.stateValue.eval (Vector.replicate 16 zeroLatent)).legal.1,
      hVN] at hEE
    have hErrSgn : (1 / 2 : ℚ) ≤ sgn * numerical64 err64 ∧ sgn * numerical64 err64 ≤ 3 / 2 := by
      have hK0 : 0 ≤ (1 - numerical32 defaultPlannerGamma.value) *
          (sgn * numerical32 p.stateValue.bias.value) :=
        mul_nonneg (by linarith only [hGB.2]) hSVB.1
      have hK1 : (1 - numerical32 defaultPlannerGamma.value) *
          (sgn * numerical32 p.stateValue.bias.value) ≤ 1 / 16 := by
        have hM := mul_le_mul (by linarith only [hGB.1] :
          1 - numerical32 defaultPlannerGamma.value ≤ 1 / 32)
          (le_trans hSVB.2 hvHi0) hSVB.1 (by norm_num)
        linarith only [hM]
      rcases hSgn with rfl | rfl
      · rw [hRew] at hRTE
        exact ⟨by linarith only [hEE.1, hRTE.1, hK1], by linarith only [hEE.2, hRTE.2, hK0]⟩
      · rw [hRew] at hRTE
        exact ⟨by linarith only [hEE.2, hRTE.2, hK1], by linarith only [hEE.1, hRTE.1, hK0]⟩
    have hErrAbs : |numerical64 err64| ≤ 4 :=
      le_trans (hAbsOf (by linarith only [hErrSgn.1]) hErrSgn.2) (by norm_num)
    have hUpd := updateWeight64_approx err64 p.stateValue.bias _ hErr.1 hErrAbs
      (le_trans hOldAbs (by norm_num)) (updateStateTraceEntry _ _ _ _ _).legal.1
      (by linarith only [hTrB.1]) (by linarith only [hTrB.2, htHi0])
    have hUE := abs_le.mp hUpd
    set trB := updateStateTraceEntry defaultPlannerGamma defaultPlannerLambda oneUnit
      p.stateValueTrace.bias oneLatent
    have hTrB1 : (15 / 16 : ℚ) ≤ numerical32 trB.value := hTrB.1
    have hTrB2 : numerical32 trB.value ≤ (7 / 8) * tHi0 + 5 / 4 := hTrB.2
    have hETLo : (15 / 32 : ℚ) ≤ (sgn * numerical64 err64) * numerical32 trB.value := by
      have hM := mul_le_mul hErrSgn.1 hTrB1 (by norm_num) (by linarith only [hErrSgn.1])
      linarith only [hM]
    have hETHi : (sgn * numerical64 err64) * numerical32 trB.value ≤ (3 / 2) * (tHi0 + 5 / 4) := by
      have hM := mul_le_mul hErrSgn.2 (by linarith only [hTrB2, hSVTB.1, hSVTB.2] :
        numerical32 trB.value ≤ tHi0 + 5 / 4) (by linarith only [hTrB1]) (by norm_num)
      linarith only [hM]
    change (1 / 256 : ℚ) ≤ sgn * numerical32
        (updateWeight64 defaultPlannerStepSize err64 p.stateValue.bias trB.value).value ∧
      sgn * numerical32
        (updateWeight64 defaultPlannerStepSize err64 p.stateValue.bias trB.value).value ≤ vHi1
    have hRingP : ∀ a e t : ℚ, a * e * t = a * (e * t) := fun _ _ _ => mul_assoc _ _ _
    have hRingN : ∀ a e t : ℚ, (-1 : ℚ) * (a * e * t) = a * (((-1 : ℚ) * e) * t) := fun _ _ _ => by
      ring
    constructor
    · rcases hSV0 with hGe | hZ
      · rcases hSgn with rfl | rfl
        · rw [one_mul] at hETLo hGe ⊢
          have hRg := hRingP (numerical32 defaultPlannerStepSize.value) (numerical64 err64)
            (numerical32 trB.value)
          nlinarith only [hUE.1, hETLo, hAB.1, hGe, hRg]
        · have hRg := hRingN (numerical32 defaultPlannerStepSize.value) (numerical64 err64)
            (numerical32 trB.value)
          nlinarith only [hUE.2, hETLo, hAB.1, hGe, hRg]
      · rcases hSgn with rfl | rfl
        · rw [one_mul] at hETLo ⊢; rw [hZ] at hUE
          have hRg := hRingP (numerical32 defaultPlannerStepSize.value) (numerical64 err64)
            (numerical32 trB.value)
          nlinarith only [hUE.1, hETLo, hAB.1, hRg]
        · rw [hZ] at hUE
          have hRg := hRingN (numerical32 defaultPlannerStepSize.value) (numerical64 err64)
            (numerical32 trB.value)
          nlinarith only [hUE.2, hETLo, hAB.1, hRg]
    · rcases hSgn with rfl | rfl
      · rw [one_mul] at hETLo hETHi hSVB ⊢
        have hRg := hRingP (numerical32 defaultPlannerStepSize.value) (numerical64 err64)
          (numerical32 trB.value)
        nlinarith only [hUE.2, hETLo, hETHi, htHi0, hAB.1, hAB.2, hSVB.2, hStepV, hRg]
      · have hRg := hRingN (numerical32 defaultPlannerStepSize.value) (numerical64 err64)
          (numerical32 trB.value)
        nlinarith only [hUE.1, hETLo, hETHi, htHi0, hAB.1, hAB.2, hSVB.2, hStepV, hRg]
  have hAfterAV : ∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
      after.actionValues.get a = LinearHead.initial 16 ∧
      after.actionValueTraces.get a = LinearTrace.zero 16 := by
    intro a ha
    have hBeqF : (a.val == inp.action.val) = false := beq_false_of_ne (by rw [hAct]; exact ha)
    have hAvOld := hAV a ha
    have hNT := hStepEq.2.2.2.2.1 a
    rcases hNT with ⟨hNTB, hNTW, hNHB, hNHW⟩
    have hTrEq : after.actionValueTraces.get a = LinearTrace.zero 16 := by
      cases hAT : after.actionValueTraces.get a with | mk ws bs =>
      unfold LinearTrace.zero; congr 1
      · ext i hi
        have hGi := hNTW ⟨i, hi⟩
        rw [hAT, hAvOld.2, hTgt, hBeh, hRealTC, hGamCfg, hBeqF] at hGi
        have hZ : (LinearTrace.zero 16).weights.get ⟨i, hi⟩ = zeroTrace :=
          AgentV2SensitivityFloat.vec_get_replicate zeroTrace ⟨i, hi⟩
        have hGi' : ws.get ⟨i, hi⟩ = updateActionTraceEntry defaultPlannerGamma
            defaultPlannerLambda zeroTrace (inp.prevLatent.get ⟨i, hi⟩) false :=
          hGi.trans (congrArg (fun t => updateActionTraceEntry defaultPlannerGamma
            defaultPlannerLambda t (inp.prevLatent.get ⟨i, hi⟩) false) hZ)
        have hDec : updateActionTraceEntry defaultPlannerGamma defaultPlannerLambda zeroTrace
            (inp.prevLatent.get ⟨i, hi⟩) false = zeroTrace := by
          unfold updateActionTraceEntry; simp only [Bool.false_eq_true, ↓reduceIte]; decide
        rw [hDec] at hGi'
        exact hGi'.trans (AgentV2SensitivityFloat.vec_get_replicate zeroTrace ⟨i, hi⟩).symm
      · rw [hAT, hAvOld.2, hTgt, hBeh, hRealTC, hGamCfg, hBeqF] at hNTB
        have hDec : updateActionTraceEntry defaultPlannerGamma defaultPlannerLambda zeroTrace
            oneLatent false = zeroTrace := by unfold updateActionTraceEntry; decide
        rw [show (LinearTrace.zero 16).bias = zeroTrace from rfl, hDec] at hNTB
        exact hNTB
    have hHeadEq : after.actionValues.get a = LinearHead.initial 16 := by
      have hSame : after.actionValues.get a = p.actionValues.get a := by
        cases hAH : after.actionValues.get a with | mk ws1 bs1 =>
        cases hPH : p.actionValues.get a with | mk ws2 bs2 =>
        congr 1
        · ext i hi
          have hGi := hNHW ⟨i, hi⟩
          rw [hAH, hPH, hTrEq] at hGi
          have hZ : (LinearTrace.zero 16).weights.get ⟨i, hi⟩ = zeroTrace :=
            AgentV2SensitivityFloat.vec_get_replicate zeroTrace ⟨i, hi⟩
          have hGi' : ws1.get ⟨i, hi⟩ = safeUpdateWeight64
              (AgentConfig.forWire w).plannerConfig.planStepSize _ (ws2.get ⟨i, hi⟩) zeroTrace :=
            hGi.trans (congrArg (safeUpdateWeight64 _ _ (ws2.get ⟨i, hi⟩)) hZ)
          unfold safeUpdateWeight64 at hGi'
          have hM0 : zeroTrace.value.magnitudeEq 0 = true := by decide
          rw [hM0] at hGi'; simp only [↓reduceIte] at hGi'; exact hGi'
        · rw [hAH, hPH, hTrEq] at hNHB
          rw [show (LinearTrace.zero 16).bias = zeroTrace from rfl] at hNHB
          unfold safeUpdateWeight64 at hNHB
          have hM0 : zeroTrace.value.magnitudeEq 0 = true := by decide
          rw [hM0] at hNHB; simp only [↓reduceIte] at hNHB; exact hNHB
      exact hSame.trans hAvOld.1
    exact ⟨hHeadEq, hTrEq⟩
  exact ⟨hAfterSVTB, hAfterSVB, hAfterAV⟩

theorem coldStart_afterLearn_step (w : WireInterface) (sgn : ℚ) (hSgn : sgn = 1 ∨ sgn = -1)
    (rHi0 vHi0 oLo0 oHi0 tHi0 rHi1 vHi1 tHi1 : ℚ)
    (hrHi0 : rHi0 ≤ 1 / 8) (hvHi0 : vHi0 ≤ 1 / 4) (htHi0 : tHi0 ≤ 3)
    (hStepR : rHi0 + 1 / 8 ≤ rHi1) (hStepV : vHi0 + 1 / 8 ≤ vHi1)
    (hStepT : (7 / 8) * tHi0 + 5 / 4 ≤ tHi1)
    (p : SmdpPlannerState (AgentConfig.forWire w).plannerConfig)
    (hInv : ColdStartPlanInv w sgn 0 rHi0 0 vHi0 oLo0 oHi0 tHi0 p)
    (hRB0 : (1 / 128 : ℚ) ≤ sgn * numerical32
        (p.transitions.get ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ∨
      numerical32 (p.transitions.get ⟨0, w.iface.maxActions.positive⟩).rewardBias.value = 0)
    (hOpt0 : ∀ opt : Fin 4,
      (1 / 128 : ℚ) ≤ sgn * numerical32
        ((p.smdpOptions.get opt).slices.get ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ∨
      numerical32 ((p.smdpOptions.get opt).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value = 0)
    (hSV0 : (1 / 256 : ℚ) ≤ sgn * numerical32 p.stateValue.bias.value ∨
      numerical32 p.stateValue.bias.value = 0)
    (inp : SmdpTransitionInput (AgentConfig.forWire w).modelConfig)
    (hPrevLat : inp.prevLatent = Vector.replicate 16 zeroLatent)
    (hNextLat : inp.nextLatent = Vector.replicate 16 zeroLatent)
    (hAct : inp.action = ⟨0, w.iface.maxActions.positive⟩)
    (hRew : numerical32 inp.reward.value = sgn)
    (hBeh : inp.behaviorProb = oneUnit) (hTgt : inp.targetProb = oneUnit)
    (hOptTP : ∀ opt : Fin 4, inp.optionTargetProbs.get opt = oneUnit)
    (hOptTerm : inp.optionTermProbs = Vector.replicate 4 defaultOptionTermProb)
    (hOptNP : ∀ opt : Fin 4,
      (inp.optionNextPolicies.get opt).get ⟨0, w.iface.maxActions.positive⟩ = oneUnit ∧
      ∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
        (inp.optionNextPolicies.get opt).get a = zeroUnit) :
    let after := AcornVerif.V2.SmdpOptionPlanner.afterSmdpLearn p inp
    ColdStartPlanInv w sgn (1 / 128) rHi1 (1 / 256) vHi1 oLo0 oHi0 tHi1 after ∧
      0 < after.queries.populatedCount ∧
      after.track = advanceTrack p.track inp.optionTermProbs inp.trackEvent ∧
      after.totalBackups = p.totalBackups ∧
      after.optionValues = p.optionValues := by
  intro after
  rcases hInv with ⟨hTrR, hOptR, hTrBias0, hOptOutBias0, hSVTB, hSVB, hOptV, hAV, hQSat⟩
  have hAbsOf : ∀ {x hi : ℚ}, 0 ≤ sgn * x → sgn * x ≤ hi → |x| ≤ hi := fun h1 h2 => by
    rcases hSgn with rfl | rfl <;>
      exact abs_le.mpr ⟨by linarith only [h1, h2], by linarith only [h1, h2]⟩
  have hAB := defaultPlannerStepSize_bounds
  have hRewAbs : |numerical32 inp.reward.value| ≤ 1 := by
    rw [hRew]; rcases hSgn with rfl | rfl <;> norm_num
  set learned := (smdpModelLearnCosted p inp).val
  have hTrGet : learned.transitions.get ⟨0, w.iface.maxActions.positive⟩ =
      ((p.transitions.get ⟨0, w.iface.maxActions.positive⟩).updateCosted defaultPlannerStepSize
        (Vector.replicate 16 zeroLatent) (Vector.replicate 16 zeroLatent) inp.reward).val := by
    dsimp only [learned]; unfold smdpModelLearnCosted
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val,
      CostedWith.attach_val]
    set updT := ((p.transitions.get inp.action).updateCosted
      (AgentConfig.forWire w).plannerConfig.model.stepSize inp.prevLatent inp.nextLatent
      inp.reward).val
    have hSet : (p.transitions.set inp.action.val updT inp.action.isLt).get inp.action = updT :=
      Vector.getElem_set_self inp.action.isLt
    have hEq0 : (p.transitions.set inp.action.val updT inp.action.isLt).get
        ⟨0, w.iface.maxActions.positive⟩ = updT := hAct ▸ hSet
    rw [hEq0]; dsimp only [updT]; rw [hAct, hPrevLat, hNextLat]; rfl
  have hTrNew : (1 / 128 : ℚ) ≤
      sgn * numerical32 (learned.transitions.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ∧
      sgn * numerical32 (learned.transitions.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ≤ rHi1 := by
    rw [hTrGet]
    set sl := p.transitions.get ⟨0, w.iface.maxActions.positive⟩
    have hTrRSl : (0 : ℚ) ≤ sgn * numerical32 sl.rewardBias.value ∧
        sgn * numerical32 sl.rewardBias.value ≤ rHi0 := hTrR
    have hRB0Sl : (1 / 128 : ℚ) ≤ sgn * numerical32 sl.rewardBias.value ∨
        numerical32 sl.rewardBias.value = 0 := hRB0
    rw [(TransitionSlice.updateCosted_bias_eq sl defaultPlannerStepSize
      (Vector.replicate 16 zeroLatent) (Vector.replicate 16 zeroLatent) inp.reward).2]
    have hPredN : numerical32 (sl.predictCosted (Vector.replicate 16 zeroLatent)).val.reward.value =
        numerical32 sl.rewardBias.value := transitionSlice_predict_zero_reward_num sl
    have hOldAbs : |numerical32 sl.rewardBias.value| ≤ 1 / 8 :=
      le_trans (hAbsOf hTrRSl.1 hTrRSl.2) hrHi0
    set err64 := (Conversion.widen inp.reward.value).sub
      (Conversion.widen (sl.predictCosted (Vector.replicate 16 zeroLatent)).val.reward.value)
    have hSub := b64_sub_err_8 (Conversion.widen inp.reward.value)
      (Conversion.widen (sl.predictCosted (Vector.replicate 16 zeroLatent)).val.reward.value)
      (Conversion.widen_finite _ inp.reward.legal.1)
      (Conversion.widen_finite _
        (sl.predictCosted (Vector.replicate 16 zeroLatent)).val.reward.legal.1)
      (by rw [numerical_widen_exact _ inp.reward.legal.1]; linarith only [hRewAbs])
      (by
        rw [numerical_widen_exact _
          (sl.predictCosted (Vector.replicate 16 zeroLatent)).val.reward.legal.1, hPredN]
        linarith only [hOldAbs])
    have hSE := abs_le.mp hSub.2
    rw [numerical_widen_exact _ inp.reward.legal.1,
      numerical_widen_exact _
        (sl.predictCosted (Vector.replicate 16 zeroLatent)).val.reward.legal.1, hPredN] at hSE
    have hSubAbs : |numerical64 err64| ≤ 4 := by
      have hA := abs_le.mp hOldAbs
      rw [hRew] at hSE; rcases hSgn with rfl | rfl <;>
        exact abs_le.mpr ⟨by linarith only [hSE.1, hA.1, hA.2],
          by linarith only [hSE.2, hA.1, hA.2]⟩
    have hUpd := updateBias64_approx err64 sl.rewardBias hSub.1 hSubAbs
      (le_trans hOldAbs (by norm_num))
    have hUE := abs_le.mp hUpd
    have hErrSgn : (7 / 8 - 1 / 68719476736 : ℚ) ≤ sgn * numerical64 err64 ∧
        sgn * numerical64 err64 ≤ 1 + 1 / 68719476736 := by
      rcases hSgn with rfl | rfl
      · rw [hRew] at hSE; rw [one_mul] at hTrRSl ⊢
        exact ⟨by linarith only [hSE.1, hTrRSl.2, hrHi0], by linarith only [hSE.2, hTrRSl.1]⟩
      · rw [hRew] at hSE
        exact ⟨by linarith only [hSE.2, hTrRSl.2, hrHi0], by linarith only [hSE.1, hTrRSl.1]⟩
    rcases hSgn with rfl | rfl
    · rw [one_mul] at hTrRSl hErrSgn hRB0Sl ⊢
      constructor
      · rcases hRB0Sl with hGe | hZ
        · nlinarith only [hUE.1, hErrSgn.1, hAB.1, hGe]
        · rw [hRew, hZ] at hSE; rw [hZ] at hUE
          have hSE1 : -(1 / 68719476736 : ℚ) ≤ numerical64 err64 - (1 - 0) := hSE.1
          have hE1 : (1 - 1 / 68719476736 : ℚ) ≤ numerical64 err64 := by linarith only [hSE1]
          nlinarith only [hUE.1, hE1, hAB.1]
      · nlinarith only [hUE.2, hErrSgn.1, hErrSgn.2, hAB.1, hAB.2, hTrRSl.2, hStepR]
    · constructor
      · rcases hRB0Sl with hGe | hZ
        · nlinarith only [hUE.2, hErrSgn.1, hAB.1, hGe]
        · rw [hRew, hZ] at hSE; rw [hZ] at hUE
          have hSE2 : numerical64 err64 - (-1 - 0) ≤ 1 / 68719476736 := hSE.2
          have hE1 : (1 - 1 / 68719476736 : ℚ) ≤ (-1 : ℚ) * numerical64 err64 := by
            linarith only [hSE2]
          nlinarith only [hUE.2, hE1, hAB.1]
      · nlinarith only [hUE.1, hErrSgn.1, hErrSgn.2, hAB.1, hAB.2, hTrRSl.2, hStepR]
  have hTrBiasNew : ∀ j : Fin 16,
      numerical32 ((learned.transitions.get ⟨0, w.iface.maxActions.positive⟩).bias.get j).value =
        0 := fun j => by
    rw [hTrGet]; exact transitionSlice_update_zero_bias_num _ hTrBias0 inp.reward j
  have hGetOpt : ∀ opt : Fin 4, learned.smdpOptions.get opt =
      ((p.smdpOptions.get opt).updateCosted .retrace defaultPlannerLambda defaultPlannerStepSize
        oneUnit oneUnit defaultOptionTermProb (inp.optionNextPolicies.get opt)
        (Vector.replicate 16 zeroLatent) (Vector.replicate 16 zeroLatent)
        ⟨0, w.iface.maxActions.positive⟩ inp.reward).val := fun opt => by
    dsimp only [learned]; unfold smdpModelLearnCosted
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val,
      CostedWith.attach_val, CostedWith.mapFinIdx_val]
    have hOptLt : opt.val < (AgentConfig.forWire w).plannerConfig.model.optionCount := opt.isLt
    change (p.smdpOptions.mapFinIdx _)[opt.val]'hOptLt = _
    rw [Vector.getElem_mapFinIdx hOptLt]
    change ((p.smdpOptions.get opt).updateCosted .retrace defaultPlannerLambda
      defaultPlannerStepSize (inp.optionTargetProbs.get opt) inp.behaviorProb
      (inp.optionTermProbs.get opt) (inp.optionNextPolicies.get opt) inp.prevLatent
      inp.nextLatent inp.action inp.reward).val = _
    have hTermG : inp.optionTermProbs.get opt = defaultOptionTermProb := by
      have h1 : inp.optionTermProbs.get opt = (Vector.replicate 4 defaultOptionTermProb).get opt :=
        congrArg (fun v => v.get opt) hOptTerm
      exact h1.trans (AgentV2SensitivityFloat.vec_get_replicate _ opt)
    rw [hOptTP opt, hBeh, hTermG, hPrevLat, hNextLat, hAct]; rfl
  have hOptAll := coldStart_afterLearn_smdpOpt w sgn hSgn rHi0 tHi0 rHi1 tHi1 hrHi0 htHi0
    hStepR hStepT p inp hOptR hOpt0 hOptOutBias0 hRew hOptNP learned hGetOpt
  have hOptNew := hOptAll.1
  have hOptOutNew := hOptAll.2
  have hLOptV : learned.optionValues = p.optionValues := by
    dsimp only [learned]; unfold smdpModelLearnCosted
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val,
      CostedWith.attach_val]
  have hLTrk : learned.track = advanceTrack p.track inp.optionTermProbs inp.trackEvent := by
    dsimp only [learned]; unfold smdpModelLearnCosted
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val,
      CostedWith.attach_val]; rfl
  have hLTB : learned.totalBackups = p.totalBackups := by
    dsimp only [learned]; unfold smdpModelLearnCosted
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val,
      CostedWith.attach_val]
  have hLQ : learned.queries = p.queries := by
    dsimp only [learned]; unfold smdpModelLearnCosted
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val,
      CostedWith.attach_val]
  have hRealAll := coldStart_afterLearn_realVal w sgn hSgn vHi0 tHi0 vHi1 tHi1 hvHi0 htHi0
    hStepV hStepT p inp hSVTB hSVB hSV0 hAV hPrevLat hNextLat hAct hRew hBeh hTgt
  dsimp only at hRealAll
  have hAfterSVTB := hRealAll.1
  have hAfterSVB := hRealAll.2.1
  have hAfterAV := hRealAll.2.2
  have hAfterQ : after.queries.PopulatedSatisfies
      (fun q => q.latent = Vector.replicate 16 zeroLatent ∧
        q.action = ⟨0, w.iface.maxActions.positive⟩) := by
    change (learned.queries.push (AgentConfig.forWire w).plannerConfig.queryCapacityPos
      ⟨inp.prevLatent, inp.action⟩).PopulatedSatisfies _
    rw [hLQ]
    exact QuerySet.push_populatedSatisfies p.queries _ ⟨inp.prevLatent, inp.action⟩ _ hQSat
      ⟨hPrevLat, hAct⟩
  refine ⟨⟨hTrNew, hOptNew, hTrBiasNew, hOptOutNew, hAfterSVTB, hAfterSVB, ?_, hAfterAV,
    hAfterQ⟩, QuerySet.push_populatedCount_pos learned.queries
      (AgentConfig.forWire w).plannerConfig.queryCapacityPos _, hLTrk, hLTB, hLOptV⟩
  change ∀ opt : Fin 4, oLo0 ≤ sgn * numerical32 (learned.optionValues.get opt).bias.value ∧
    sgn * numerical32 (learned.optionValues.get opt).bias.value ≤ oHi0
  rw [hLOptV]; exact hOptV

end AcornVerif.V2.AgentV2SensitivityColdAfterLearn
