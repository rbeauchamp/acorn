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

private theorem q_abs_le_of_sub {x y c e : ℚ} (h : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e := by
  have h1 := sub_le_iff_le_add.mp (le_trans (abs_sub_abs_le_abs_sub x y) h)
  rw [add_comm] at h1; exact h1.trans (add_le_add hy le_rfl)

private theorem q_mul_le_of_one {a b c : ℚ} (ha : a ≤ 1) (hb : b ≤ c) (hb0 : 0 ≤ b) :
    a * b ≤ c := by
  have h := mul_le_mul ha hb hb0 zero_le_one
  rw [one_mul] at h; exact h

private theorem q_delta_id (d t b g : ℚ) :
    d - (1 - (1 - g) * b) = (d - (t - b)) + (t - (1 + g * b)) := by
  have hL : d - (1 - (1 - g) * b) = (d + b) - (1 + g * b) := by
    rw [sub_mul, one_mul, sub_sub_eq_add_sub, ← add_sub_assoc, sub_sub, add_comm (g * b) 1]
  have hR : (d - (t - b)) + (t - (1 + g * b)) = (d + b) - (1 + g * b) := by
    rw [sub_sub_eq_add_sub, sub_add_sub_cancel]
  exact hL.trans hR.symm

private theorem q_sgn_abs {s : ℚ} (hS : s = 1 ∨ s = -1) : |s| = 1 := by
  rcases hS with rfl | rfl
  · exact abs_one
  · rw [abs_neg, abs_one]

private theorem q_sgn_sq {s : ℚ} (hS : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases hS with rfl | rfl
  · exact one_mul 1
  · rw [neg_mul_neg, one_mul]

private theorem q_abs_mul_sgn {s x : ℚ} (hS : s = 1 ∨ s = -1) : |s * x| = |x| := by
  rw [abs_mul, q_sgn_abs hS, one_mul]

private theorem q_abs_sub_sgn {s x y e : ℚ} (hS : s = 1 ∨ s = -1) (h : |x - y| ≤ e) :
    |s * x - s * y| ≤ e := by
  rw [← mul_sub, q_abs_mul_sgn hS]; exact h

private theorem q_abs_of_nonneg_sgn {s x hi : ℚ} (hS : s = 1 ∨ s = -1)
    (h1 : 0 ≤ s * x) (h2 : s * x ≤ hi) : |x| ≤ hi := by
  rw [← q_abs_mul_sgn hS, abs_of_nonneg h1]; exact h2

private theorem q_lower_of_abs {x y e : ℚ} (h : |x - y| ≤ e) : y - e ≤ x :=
  sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp h).1)

private theorem q_upper_of_abs {x y e : ℚ} (h : |x - y| ≤ e) : x ≤ y + e := by
  have h1 := sub_le_iff_le_add.mp (abs_le.mp h).2
  rwa [add_comm] at h1

private theorem q_step_bounds_dir {sgn w' w a e t hi0 hi1 loB dtLo dtZ : ℚ}
    (hSgn : sgn = 1 ∨ sgn = -1)
    (hUpd : |w' - (w + a * e * t)| ≤ 1 / 2097152)
    (hA1 : (9 / 1024 : ℚ) ≤ a) (hA2 : a ≤ 11 / 1024)
    (hW0 : loB ≤ sgn * w ∨ w = 0) (hWHi : sgn * w ≤ hi0) (hStep : hi0 + 1 / 8 ≤ hi1)
    (hDTLo : dtLo ≤ (sgn * e) * t) (hDTLoNN : 0 ≤ dtLo)
    (hDTLoGe : (1 / 2097152 : ℚ) ≤ (9 / 1024) * dtLo)
    (hDTHi : (sgn * e) * t ≤ 51 / 8)
    (hZeroCase : w = 0 → dtZ ≤ (sgn * e) * t) (hDTZNN : 0 ≤ dtZ)
    (hZeroB : loB ≤ (9 / 1024) * dtZ - 1 / 2097152) :
    loB ≤ sgn * w' ∧ sgn * w' ≤ hi1 := by
  have hU := q_abs_sub_sgn hSgn hUpd
  have hMulEq : sgn * (a * e * t) = a * ((sgn * e) * t) := by
    rw [mul_assoc a e t, mul_left_comm sgn a, ← mul_assoc sgn e t]
  rw [mul_add, hMulEq] at hU
  have hANN : 0 ≤ a := (by decide +kernel : (0 : ℚ) ≤ 9 / 1024).trans hA1
  have hDTNN : 0 ≤ (sgn * e) * t := hDTLoNN.trans hDTLo
  refine ⟨?_, ?_⟩
  · rcases hW0 with hGe | hZ
    · have hP : (1 / 2097152 : ℚ) ≤ a * ((sgn * e) * t) :=
        hDTLoGe.trans (mul_le_mul hA1 hDTLo hDTLoNN hANN)
      have h1 : sgn * w ≤ sgn * w + a * ((sgn * e) * t) - 1 / 2097152 := by
        rw [add_sub_assoc]; exact le_add_of_nonneg_right (sub_nonneg.mpr hP)
      exact (hGe.trans h1).trans (q_lower_of_abs hU)
    · have hZ' := hZeroCase hZ
      rw [hZ, mul_zero, zero_add] at hU
      have hP : (9 / 1024 : ℚ) * dtZ ≤ a * ((sgn * e) * t) :=
        mul_le_mul hA1 hZ' hDTZNN hANN
      exact (hZeroB.trans (sub_le_sub_right hP _)).trans (q_lower_of_abs hU)
  · have hP : a * ((sgn * e) * t) ≤ (11 / 1024) * (51 / 8) :=
      mul_le_mul hA2 hDTHi hDTNN (by decide +kernel)
    have hInc : a * ((sgn * e) * t) + 1 / 2097152 ≤ 1 / 8 :=
      (add_le_add hP le_rfl).trans (by decide +kernel)
    have h1 := q_upper_of_abs hU
    rw [add_assoc] at h1
    exact h1.trans ((add_le_add hWHi hInc).trans hStep)

private theorem q_t3_add_54 (tHi0 : ℚ) (hT : tHi0 ≤ 3) :
    (7 / 8 : ℚ) * tHi0 + 5 / 4 ≤ 4 :=
  (add_le_add (mul_le_mul_of_nonneg_left hT (by decide +kernel)) le_rfl).trans (by decide +kernel)

private theorem q_32_t54 (tHi0 : ℚ) (hT : tHi0 ≤ 3) :
    (3 / 2 : ℚ) * (tHi0 + 5 / 4) ≤ 51 / 8 :=
  (mul_le_mul_of_nonneg_left (add_le_add hT le_rfl) (by decide +kernel)).trans (by decide +kernel)

private theorem default_realTransitionWeight_one :
    realTransitionWeight .retrace oneUnit oneUnit = oneUnit := by decide +kernel

private theorem default_offPolicyTraceWeight_one :
    offPolicyTraceWeight .retrace defaultPlannerLambda oneUnit oneUnit =
      defaultPlannerLambda := by decide +kernel

private theorem zeroTrace_magEq0 : zeroTrace.value.magnitudeEq 0 = true := by decide +kernel

private theorem default_updateActionTraceEntry_false (x : LatentScalar) :
    updateActionTraceEntry defaultPlannerGamma defaultPlannerLambda zeroTrace x false =
      zeroTrace := by
  unfold updateActionTraceEntry
  rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
  decide +kernel

private theorem b64_sub_b32_zero_of_zero (x : Binary64) (y : Binary32)
    (hxF : x.Finite) (hx0 : numerical64 x = 0) (hyF : y.Finite) (hy0 : numerical32 y = 0) :
    (x.sub (Conversion.widen y)).Finite ∧ numerical64 (x.sub (Conversion.widen y)) = 0 := by
  rcases b64_zero_or_negZero x hxF hx0 with rfl | rfl <;>
  rcases b32_zero_or_negZero y hyF hy0 with rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel⟩

private theorem smdpModelLearn_fields {cfg : PlannerConfig}
    (p : SmdpPlannerState cfg) (inp : SmdpTransitionInput cfg.model) :
    let learned := (smdpModelLearnCosted p inp).val
    learned.transitions.get inp.action =
      ((p.transitions.get inp.action).updateCosted cfg.model.stepSize
        inp.prevLatent inp.nextLatent inp.reward).val ∧
    (∀ opt : Fin cfg.model.optionCount, learned.smdpOptions.get opt =
      ((p.smdpOptions.get opt).updateCosted cfg.model.traceMode cfg.model.lambda
        cfg.model.stepSize (inp.optionTargetProbs.get opt) inp.behaviorProb
        (inp.optionTermProbs.get opt) (inp.optionNextPolicies.get opt)
        inp.prevLatent inp.nextLatent inp.action inp.reward).val) ∧
    learned.optionValues = p.optionValues ∧
    learned.track = advanceTrack p.track inp.optionTermProbs inp.trackEvent ∧
    learned.totalBackups = p.totalBackups ∧
    learned.queries = p.queries := by
  intro learned
  dsimp only [learned]; unfold smdpModelLearnCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val,
    CostedWith.attach_val, CostedWith.mapFinIdx_val]
  refine ⟨Vector.getElem_set_self inp.action.isLt,
    fun opt => ?_, trivial, trivial, trivial, trivial⟩
  change (p.smdpOptions.mapFinIdx _)[opt.val]'opt.isLt = _
  rw [Vector.getElem_mapFinIdx opt.isLt]; rfl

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
  have hAB := defaultPlannerStepSize_bounds
  have hGB := defaultPlannerGamma_bounds
  have hGNN : 0 ≤ numerical32 defaultPlannerGamma.value :=
    (by decide +kernel : (0 : ℚ) ≤ 62 / 64).trans hGB.1
  have hRewAbs : |numerical32 inp.reward.value| ≤ 1 := by
    rw [hRew, q_sgn_abs hSgn]
  have hBoth : ∀ opt : Fin 4,
      ((1 / 128 : ℚ) ≤ sgn * numerical32 ((learned.smdpOptions.get opt).slices.get
          ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ∧
        sgn * numerical32 ((learned.smdpOptions.get opt).slices.get
          ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ≤ rHi1 ∧
        0 ≤ numerical32 ((learned.smdpOptions.get opt).slices.get
          ⟨0, w.iface.maxActions.positive⟩).biasTrace.value ∧
        numerical32 ((learned.smdpOptions.get opt).slices.get
          ⟨0, w.iface.maxActions.positive⟩).biasTrace.value ≤ tHi1) ∧
      (∀ j : Fin 16,
        numerical32 (((learned.smdpOptions.get opt).slices.get
          ⟨0, w.iface.maxActions.positive⟩).outcomeBias.get j).value = 0) := by
    intro opt
    rw [hGetOpt opt]; unfold SmdpOptionModel.updateCosted
    simp only [CostedWith.bind_val, CostedWith.mapVector_val, CostedWith.ofFn_val,
      CostedWith.mapFinIdx_val, CostedWith.op_val]
    let om := p.smdpOptions.get opt
    let sl := om.slices.get ⟨0, w.iface.maxActions.positive⟩
    have hGam : om.gamma = defaultPlannerGamma := p.optionsGammaAligned opt
    have hPos : 0 < (AgentConfig.forWire w).plannerConfig.model.actionCount :=
      w.iface.maxActions.positive
    have hSlGet : ∀ (f : (idx : Nat) →
        SmdpOptionSlice (AgentConfig.forWire w).plannerConfig.model.latentDim →
        idx < (AgentConfig.forWire w).plannerConfig.model.actionCount →
        SmdpOptionSlice (AgentConfig.forWire w).plannerConfig.model.latentDim),
        (om.slices.mapFinIdx f).get ⟨0, hPos⟩ = f 0 sl hPos := fun _ =>
      Vector.getElem_mapFinIdx hPos
    rw [hSlGet, default_offPolicyTraceWeight_one]
    simp only [beq_self_eq_true]
    unfold SmdpOptionSlice.applyTdCosted activateSliceTracesCosted
      updateSliceScalarHeadCosted storeSliceTracesCosted updateSliceOutcomeCosted
    simp only [CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
    refine ⟨?_, fun j => ?_⟩
    · rw [congrArg smdpRewardTarget64 hGam, congrArg storeTraceAfterTermination hGam]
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
        (q_abs_of_nonneg_sgn hSgn hOptRSl.1 hOptRSl.2.1).trans hrHi0
      have hTgt64 := smdpRewardTarget64_approx inp.reward
        ((om.expectedPredictCosted (Vector.replicate 16 zeroLatent)
          (inp.optionNextPolicies.get opt)).val.reward) hRewAbs
        (by rw [hPredNextN]; exact hOldAbs.trans (by decide +kernel))
      rw [hPredNextN] at hTgt64
      let tgt64 := smdpRewardTarget64 defaultPlannerGamma defaultOptionTermProb inp.reward
        ((om.expectedPredictCosted (Vector.replicate 16 zeroLatent)
          (inp.optionNextPolicies.get opt)).val.reward)
      have hG34Le : numerical32 defaultPlannerGamma.value * (3 / 4) ≤ 1 :=
        (mul_le_mul_of_nonneg_right hGB.2 (by decide +kernel)).trans (by decide +kernel)
      have hTgtAbs : |numerical64 tgt64| ≤ 2 := by
        have hP : |numerical32 defaultPlannerGamma.value * (3 / 4) *
            numerical32 sl.rewardBias.value| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hGNN (by decide +kernel))]
          exact q_mul_le_of_one hG34Le hOldAbs (abs_nonneg _)
        have hSum : |numerical32 inp.reward.value +
            numerical32 defaultPlannerGamma.value * (3 / 4) * numerical32 sl.rewardBias.value| ≤
            1 + 1 / 8 := (abs_add_le _ _).trans (add_le_add hRewAbs hP)
        exact (q_abs_le_of_sub hTgt64.2 hSum).trans (by decide +kernel)
      let predRew := (sl.predictWithJacCosted om.gamma
        (Vector.replicate 16 zeroLatent)).val.pred.reward
      let delta64 := tgt64.sub (Conversion.widen predRew.value)
      have hDelta := b64_sub_err_8 tgt64 (Conversion.widen predRew.value)
        hTgt64.1 (Conversion.widen_finite _ predRew.legal.1)
        (hTgtAbs.trans (by decide +kernel))
        (by
          rw [numerical_widen_exact _ predRew.legal.1, hPredPrevN]
          exact hOldAbs.trans (by decide +kernel))
      have hD2 : |numerical64 delta64 - (numerical64 tgt64 - numerical32 sl.rewardBias.value)| ≤
          1 / 68719476736 := by
        have h := hDelta.2
        rw [numerical_widen_exact _ predRew.legal.1, hPredPrevN] at h
        exact h
      have hSgnDelta : |sgn * numerical64 delta64 -
          (1 - (1 - numerical32 defaultPlannerGamma.value * (3 / 4)) *
            (sgn * numerical32 sl.rewardBias.value))| ≤ 1 / 1048576 + 1 / 68719476736 := by
        have h1 := q_abs_sub_sgn hSgn hD2
        have h2 := q_abs_sub_sgn hSgn hTgt64.2
        rw [mul_sub] at h1
        rw [hRew, mul_add, q_sgn_sq hSgn, mul_left_comm sgn] at h2
        rw [q_delta_id _ (sgn * numerical64 tgt64), add_comm (1 / 1048576 : ℚ)]
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      have hSgnD512 := hSgnDelta.trans
        (by decide +kernel : (1 / 1048576 : ℚ) + 1 / 68719476736 ≤ 1 / 512)
      have hDeltaSgn : (1 / 2 : ℚ) ≤ sgn * numerical64 delta64 ∧
          sgn * numerical64 delta64 ≤ 3 / 2 := by
        have hK0 : 0 ≤ 1 - numerical32 defaultPlannerGamma.value * (3 / 4) := sub_nonneg.mpr hG34Le
        have hK1 : 1 - numerical32 defaultPlannerGamma.value * (3 / 4) ≤ 1 / 2 := by
          have hG34Lo : (1 / 2 : ℚ) ≤ numerical32 defaultPlannerGamma.value * (3 / 4) :=
            (by decide +kernel : (1 / 2 : ℚ) ≤ (62 / 64) * (3 / 4)).trans
              (mul_le_mul_of_nonneg_right hGB.1 (by decide +kernel))
          exact sub_le_iff_le_add.mpr ((by decide +kernel : (1 : ℚ) ≤ 1 / 2 + 1 / 2).trans
            (add_le_add le_rfl hG34Lo))
        have hSub0 : 0 ≤ (1 - numerical32 defaultPlannerGamma.value * (3 / 4)) *
            (sgn * numerical32 sl.rewardBias.value) := mul_nonneg hK0 hOptRSl.1
        have hSub1 : (1 - numerical32 defaultPlannerGamma.value * (3 / 4)) *
            (sgn * numerical32 sl.rewardBias.value) ≤ 1 / 16 :=
          (mul_le_mul hK1 (hOptRSl.2.1.trans hrHi0) hOptRSl.1 (by decide +kernel)).trans
            (by decide +kernel)
        refine ⟨?_, ?_⟩
        · exact ((by decide +kernel : (1 / 2 : ℚ) ≤ 1 - 1 / 16 - 1 / 512).trans
            (sub_le_sub_right (sub_le_sub_left hSub1 1) _)).trans (q_lower_of_abs hSgnD512)
        · exact (q_upper_of_abs hSgnD512).trans
            ((add_le_add (sub_le_sub_left hSub0 1) le_rfl).trans (by decide +kernel))
      have hDeltaAbs : |numerical64 delta64| ≤ 4 :=
        (q_abs_of_nonneg_sgn hSgn
          ((by decide +kernel : (0 : ℚ) ≤ 1 / 2).trans hDeltaSgn.1) hDeltaSgn.2).trans
          (by decide +kernel)
      let actTr := activateBiasTrace defaultPlannerLambda sl.biasTrace true
      have hActB := activateBiasTrace_default_bounds sl.biasTrace tHi0 htHi0
        hOptRSl.2.2.1 hOptRSl.2.2.2
      have hActB1 : (1 - 1 / 1024 : ℚ) ≤ numerical32 actTr.value := hActB.1
      have hActB2 : numerical32 actTr.value ≤ (7 / 8) * tHi0 + 5 / 4 := hActB.2
      have hActPos : (0 : ℚ) < numerical32 actTr.value :=
        lt_of_lt_of_le (by decide +kernel) hActB1
      have hActNz : actTr.value.magnitudeEq 0 = false :=
        magnitudeEq_zero_false_of_pos _ actTr.legal.1 hActPos
      have hSafeEq : safeUpdateWeight64 defaultPlannerStepSize delta64 sl.rewardBias actTr =
          updateWeight64 defaultPlannerStepSize delta64 sl.rewardBias actTr.value := by
        unfold safeUpdateWeight64; rw [hActNz]; rfl
      have hUpd := updateWeight64_approx delta64 sl.rewardBias actTr.value hDelta.1 hDeltaAbs
        (hOldAbs.trans (by decide +kernel)) actTr.legal.1 hActPos.le
        (hActB2.trans (q_t3_add_54 tHi0 htHi0))
      have hStoredB := storeTrace_default_bounds actTr ((7 / 8) * tHi0 + 5 / 4)
        (q_t3_add_54 tHi0 htHi0) hActPos.le hActB2
      have hActLo : (1 / 2 : ℚ) ≤ numerical32 actTr.value :=
        (by decide +kernel : (1 / 2 : ℚ) ≤ 1 - 1 / 1024).trans hActB1
      have hDTLo : (1 / 4 : ℚ) ≤ (sgn * numerical64 delta64) * numerical32 actTr.value :=
        (by decide +kernel : (1 / 4 : ℚ) ≤ (1 / 2) * (1 / 2)).trans
          (mul_le_mul hDeltaSgn.1 hActLo (by decide +kernel)
            ((by decide +kernel : (0 : ℚ) ≤ 1 / 2).trans hDeltaSgn.1))
      have hDTHi : (sgn * numerical64 delta64) * numerical32 actTr.value ≤ 51 / 8 := by
        have htNN : 0 ≤ tHi0 := hOptRSl.2.2.1.trans hOptRSl.2.2.2
        have hMul := mul_le_mul_of_nonneg_right (by decide +kernel : (7 / 8 : ℚ) ≤ 1) htNN
        rw [one_mul] at hMul
        have hActLe : numerical32 actTr.value ≤ tHi0 + 5 / 4 :=
          hActB2.trans (add_le_add hMul le_rfl)
        exact (mul_le_mul hDeltaSgn.2 hActLe hActPos.le (by decide +kernel)).trans
          (q_32_t54 tHi0 htHi0)
      have hZeroDT : numerical32 sl.rewardBias.value = 0 →
          (63 / 64 : ℚ) ≤ (sgn * numerical64 delta64) * numerical32 actTr.value := fun hZ => by
        have h1 := q_lower_of_abs hSgnD512
        rw [hZ, mul_zero, mul_zero, sub_zero] at h1
        have hP1 : (511 / 512 : ℚ) ≤ sgn * numerical64 delta64 :=
          (by decide +kernel : (511 / 512 : ℚ) ≤ 1 - 1 / 512).trans h1
        have hA1 : (1023 / 1024 : ℚ) ≤ numerical32 actTr.value :=
          (by decide +kernel : (1023 / 1024 : ℚ) ≤ 1 - 1 / 1024).trans hActB1
        exact (by decide +kernel : (63 / 64 : ℚ) ≤ (511 / 512) * (1023 / 1024)).trans
          (mul_le_mul hP1 hA1 (by decide +kernel)
            ((by decide +kernel : (0 : ℚ) ≤ 511 / 512).trans hP1))
      have hMain := q_step_bounds_dir hSgn hUpd hAB.1 hAB.2 hOpt0Sl hOptRSl.2.1 hStepR
        hDTLo (by decide +kernel) (by decide +kernel) hDTHi
        hZeroDT (by decide +kernel) (by decide +kernel)
      rw [hSafeEq]
      exact ⟨hMain.1, hMain.2, hStoredB.1, hStoredB.2.trans hStepT⟩
    · have hOfFnOut : ∀ {α : Type}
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
              (inp.optionNextPolicies.get opt)).val.discountedLatent.get j) :=
        (congrArg (fun g => smdpOutcomeCoordTarget64 g defaultOptionTermProb
          ((Vector.replicate 16 zeroLatent).get j) _) hGam).trans
          (congrArg (fun x => smdpOutcomeCoordTarget64 defaultPlannerGamma
            defaultOptionTermProb x _) (AgentV2SensitivityFloat.vec_get_replicate zeroLatent j))
      let tgt64 := smdpOutcomeCoordTarget64 om.gamma defaultOptionTermProb
        ((Vector.replicate 16 zeroLatent).get j)
        ((om.expectedPredictCosted (Vector.replicate 16 zeroLatent)
          (inp.optionNextPolicies.get opt)).val.discountedLatent.get j)
      have hTgt0 : tgt64.Finite ∧ numerical64 tgt64 = 0 := by
        dsimp only [tgt64]; rw [hTgtEq]; exact smdpOutcomeCoordTarget64_zero _ hPredNext0
      let prevOut := (sl.predictWithJacCosted om.gamma
        (Vector.replicate 16 zeroLatent)).val.pred.discountedLatent.get j
      have hDiff0 := b64_sub_b32_zero_of_zero tgt64 prevOut.value hTgt0.1 hTgt0.2
        prevOut.legal.1 hPredPrev0
      exact safeUpdateWeight64_zero_of_zero_err _ (sl.outcomeBias.get j) _ hDiff0.1 hDiff0.2
        (hOptOutBias0 opt j)
  exact ⟨fun opt => (hBoth opt).1, fun opt j => (hBoth opt).2 j⟩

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
  have hAB := defaultPlannerStepSize_bounds
  have hGB := defaultPlannerGamma_bounds
  have hGNN : 0 ≤ numerical32 defaultPlannerGamma.value :=
    (by decide +kernel : (0 : ℚ) ≤ 62 / 64).trans hGB.1
  have hGLe1 : numerical32 defaultPlannerGamma.value ≤ 1 :=
    hGB.2.trans (by decide +kernel)
  have hRewAbs : |numerical32 inp.reward.value| ≤ 1 := by
    rw [hRew, q_sgn_abs hSgn]
  have hRealRho : realTransitionWeight (AgentConfig.forWire w).plannerConfig.model.traceMode
      oneUnit oneUnit = oneUnit := default_realTransitionWeight_one
  have hRealTC : offPolicyTraceWeight (AgentConfig.forWire w).plannerConfig.model.traceMode
      (AgentConfig.forWire w).plannerConfig.model.lambda oneUnit oneUnit =
      defaultPlannerLambda := default_offPolicyTraceWeight_one
  have hGamCfg : (AgentConfig.forWire w).plannerConfig.gamma = defaultPlannerGamma := rfl
  have hStpCfg : (AgentConfig.forWire w).plannerConfig.planStepSize = defaultPlannerStepSize := rfl
  have hStepEq := AcornVerif.V2.SmdpOptionPlanner.smdpRealUpdate_step_eq p inp
  dsimp only at hStepEq
  have hAfterSVTB : 0 ≤ numerical32 after.stateValueTrace.bias.value ∧
      numerical32 after.stateValueTrace.bias.value ≤ tHi1 := by
    rw [hStepEq.1, hTgt, hBeh, hRealRho, hRealTC, hGamCfg]
    have hB := updateStateTraceEntry_default_bounds p.stateValueTrace.bias tHi0 htHi0
      hSVTB.1 hSVTB.2
    exact ⟨(by decide +kernel : (0 : ℚ) ≤ 15 / 16).trans hB.1, hB.2.trans hStepT⟩
  have hAfterSVB : (1 / 256 : ℚ) ≤ sgn * numerical32 after.stateValue.bias.value ∧
      sgn * numerical32 after.stateValue.bias.value ≤ vHi1 := by
    rw [hStepEq.2.2.1, hStepEq.1, hPrevLat, hNextLat, hTgt, hBeh, hRealRho, hRealTC, hGamCfg,
      hStpCfg]
    let trB := updateStateTraceEntry defaultPlannerGamma defaultPlannerLambda oneUnit
      p.stateValueTrace.bias oneLatent
    have hTrB := updateStateTraceEntry_default_bounds p.stateValueTrace.bias tHi0 htHi0
      hSVTB.1 hSVTB.2
    have hTrPos : (0 : ℚ) < numerical32 trB.value :=
      lt_of_lt_of_le (by decide +kernel) hTrB.1
    have hTrNz : trB.value.magnitudeEq 0 = false :=
      magnitudeEq_zero_false_of_pos _ trB.legal.1 hTrPos
    unfold safeUpdateWeight64; rw [hTrNz, ite_eq_right Bool.false_ne_true]
    have hVN : numerical32 (p.stateValue.eval (Vector.replicate 16 zeroLatent)).value =
        numerical32 p.stateValue.bias.value := linearHead_eval_zero_num p.stateValue
    have hOldAbs : |numerical32 p.stateValue.bias.value| ≤ 1 / 4 :=
      (q_abs_of_nonneg_sgn hSgn hSVB.1 hSVB.2).trans hvHi0
    let realTgt := bellmanTarget defaultPlannerGamma inp.reward
      (p.stateValue.eval (Vector.replicate 16 zeroLatent))
    have hRealTgtApp := bellmanTarget_approx defaultPlannerGamma inp.reward
      (p.stateValue.eval (Vector.replicate 16 zeroLatent)) hRewAbs
      (by rw [hVN]; exact hOldAbs.trans (by decide +kernel))
    rw [hVN] at hRealTgtApp
    have hRTgtAbs : |numerical32 realTgt.value| ≤ 2 := by
      have hP : |numerical32 defaultPlannerGamma.value *
          numerical32 p.stateValue.bias.value| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_nonneg hGNN]
        exact q_mul_le_of_one hGLe1 hOldAbs (abs_nonneg _)
      have hSum : |numerical32 inp.reward.value +
          numerical32 defaultPlannerGamma.value * numerical32 p.stateValue.bias.value| ≤
          1 + 1 / 4 := (abs_add_le _ _).trans (add_le_add hRewAbs hP)
      exact (q_abs_le_of_sub hRealTgtApp hSum).trans (by decide +kernel)
    let err64 := (Conversion.widen realTgt.value).sub
      (Conversion.widen (p.stateValue.eval (Vector.replicate 16 zeroLatent)).value)
    have hErr := b64_sub_err_8 (Conversion.widen realTgt.value)
      (Conversion.widen (p.stateValue.eval (Vector.replicate 16 zeroLatent)).value)
      (Conversion.widen_finite _ realTgt.legal.1)
      (Conversion.widen_finite _ (p.stateValue.eval (Vector.replicate 16 zeroLatent)).legal.1)
      (by
        rw [numerical_widen_exact _ realTgt.legal.1]
        exact hRTgtAbs.trans (by decide +kernel))
      (by
        rw [numerical_widen_exact _ (p.stateValue.eval (Vector.replicate 16 zeroLatent)).legal.1,
          hVN]
        exact hOldAbs.trans (by decide +kernel))
    have hE2 : |numerical64 err64 - (numerical32 realTgt.value -
        numerical32 p.stateValue.bias.value)| ≤ 1 / 68719476736 := by
      have h := hErr.2
      rw [numerical_widen_exact _ realTgt.legal.1,
        numerical_widen_exact _ (p.stateValue.eval (Vector.replicate 16 zeroLatent)).legal.1,
        hVN] at h
      exact h
    have hSgnErr : |sgn * numerical64 err64 -
        (1 - (1 - numerical32 defaultPlannerGamma.value) *
          (sgn * numerical32 p.stateValue.bias.value))| ≤ 1 / 2097152 + 1 / 68719476736 := by
      have h1 := q_abs_sub_sgn hSgn hE2
      have h2 := q_abs_sub_sgn hSgn hRealTgtApp
      rw [mul_sub] at h1
      rw [hRew, mul_add, q_sgn_sq hSgn, mul_left_comm sgn] at h2
      rw [q_delta_id _ (sgn * numerical32 realTgt.value), add_comm (1 / 2097152 : ℚ)]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hSgnE512 := hSgnErr.trans
      (by decide +kernel : (1 / 2097152 : ℚ) + 1 / 68719476736 ≤ 1 / 512)
    have hErrSgn : (1 / 2 : ℚ) ≤ sgn * numerical64 err64 ∧ sgn * numerical64 err64 ≤ 3 / 2 := by
      have hK0 : 0 ≤ 1 - numerical32 defaultPlannerGamma.value := sub_nonneg.mpr hGLe1
      have hK1 : 1 - numerical32 defaultPlannerGamma.value ≤ 1 / 32 :=
        (sub_le_sub_left ((by decide +kernel : (31 / 32 : ℚ) ≤ 62 / 64).trans hGB.1) 1).trans
          (by decide +kernel)
      have hSub0 : 0 ≤ (1 - numerical32 defaultPlannerGamma.value) *
          (sgn * numerical32 p.stateValue.bias.value) := mul_nonneg hK0 hSVB.1
      have hSub1 : (1 - numerical32 defaultPlannerGamma.value) *
          (sgn * numerical32 p.stateValue.bias.value) ≤ 1 / 16 :=
        (mul_le_mul hK1 (hSVB.2.trans hvHi0) hSVB.1 (by decide +kernel)).trans (by decide +kernel)
      refine ⟨?_, ?_⟩
      · exact ((by decide +kernel : (1 / 2 : ℚ) ≤ 1 - 1 / 16 - 1 / 512).trans
          (sub_le_sub_right (sub_le_sub_left hSub1 1) _)).trans (q_lower_of_abs hSgnE512)
      · exact (q_upper_of_abs hSgnE512).trans
          ((add_le_add (sub_le_sub_left hSub0 1) le_rfl).trans (by decide +kernel))
    have hErrAbs : |numerical64 err64| ≤ 4 :=
      (q_abs_of_nonneg_sgn hSgn
        ((by decide +kernel : (0 : ℚ) ≤ 1 / 2).trans hErrSgn.1) hErrSgn.2).trans
        (by decide +kernel)
    have hUpd := updateWeight64_approx err64 p.stateValue.bias trB.value hErr.1 hErrAbs
      (hOldAbs.trans (by decide +kernel)) trB.legal.1 hTrPos.le
      (hTrB.2.trans (q_t3_add_54 tHi0 htHi0))
    have hETLo : (15 / 32 : ℚ) ≤ (sgn * numerical64 err64) * numerical32 trB.value :=
      (by decide +kernel : (15 / 32 : ℚ) ≤ (1 / 2) * (15 / 16)).trans
        (mul_le_mul hErrSgn.1 hTrB.1 (by decide +kernel)
          ((by decide +kernel : (0 : ℚ) ≤ 1 / 2).trans hErrSgn.1))
    have hETHi : (sgn * numerical64 err64) * numerical32 trB.value ≤ 51 / 8 := by
      have htNN : 0 ≤ tHi0 := hSVTB.1.trans hSVTB.2
      have hMul := mul_le_mul_of_nonneg_right (by decide +kernel : (7 / 8 : ℚ) ≤ 1) htNN
      rw [one_mul] at hMul
      have hTrLe : numerical32 trB.value ≤ tHi0 + 5 / 4 :=
        hTrB.2.trans (add_le_add hMul le_rfl)
      exact (mul_le_mul hErrSgn.2 hTrLe hTrPos.le (by decide +kernel)).trans (q_32_t54 tHi0 htHi0)
    exact q_step_bounds_dir hSgn hUpd hAB.1 hAB.2 hSV0 hSVB.2 hStepV
      hETLo (by decide +kernel) (by decide +kernel) hETHi
      (fun _ => hETLo) (by decide +kernel) (by decide +kernel)
  have hAfterAV : ∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
      after.actionValues.get a = LinearHead.initial 16 ∧
      after.actionValueTraces.get a = LinearTrace.zero 16 := by
    intro a ha
    have hBeqF : (a.val == inp.action.val) = false := beq_false_of_ne (by rw [hAct]; exact ha)
    have hAvOld := hAV a ha
    rcases hStepEq.2.2.2.2.1 a with ⟨hNTB, hNTW, hNHB, hNHW⟩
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
        rw [default_updateActionTraceEntry_false] at hGi'
        exact hGi'.trans (AgentV2SensitivityFloat.vec_get_replicate zeroTrace ⟨i, hi⟩).symm
      · rw [hAT, hAvOld.2, hTgt, hBeh, hRealTC, hGamCfg, hBeqF] at hNTB
        rw [show (LinearTrace.zero 16).bias = zeroTrace from rfl,
          default_updateActionTraceEntry_false] at hNTB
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
          rw [zeroTrace_magEq0, ite_eq_left rfl] at hGi'; exact hGi'
        · rw [hAH, hPH, hTrEq] at hNHB
          rw [show (LinearTrace.zero 16).bias = zeroTrace from rfl] at hNHB
          unfold safeUpdateWeight64 at hNHB
          rw [zeroTrace_magEq0, ite_eq_left rfl] at hNHB; exact hNHB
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
  have hAB := defaultPlannerStepSize_bounds
  have hRewAbs : |numerical32 inp.reward.value| ≤ 1 := by
    rw [hRew, q_sgn_abs hSgn]
  let learned := (smdpModelLearnCosted p inp).val
  have hLF := smdpModelLearn_fields p inp
  dsimp only at hLF
  rcases hLF with ⟨hLTr, hLOpt, hLOptV, hLTrk, hLTB, hLQ⟩
  have hTrGet : learned.transitions.get ⟨0, w.iface.maxActions.positive⟩ =
      ((p.transitions.get ⟨0, w.iface.maxActions.positive⟩).updateCosted defaultPlannerStepSize
        (Vector.replicate 16 zeroLatent) (Vector.replicate 16 zeroLatent) inp.reward).val := by
    have hT := hLTr
    change learned.transitions.get inp.action =
      ((p.transitions.get inp.action).updateCosted defaultPlannerStepSize
        inp.prevLatent inp.nextLatent inp.reward).val at hT
    rw [hAct, hPrevLat, hNextLat] at hT; exact hT
  have hTrNew : (1 / 128 : ℚ) ≤
      sgn * numerical32 (learned.transitions.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ∧
      sgn * numerical32 (learned.transitions.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value ≤ rHi1 := by
    rw [hTrGet]
    let sl := p.transitions.get ⟨0, w.iface.maxActions.positive⟩
    have hTrRSl : (0 : ℚ) ≤ sgn * numerical32 sl.rewardBias.value ∧
        sgn * numerical32 sl.rewardBias.value ≤ rHi0 := hTrR
    have hRB0Sl : (1 / 128 : ℚ) ≤ sgn * numerical32 sl.rewardBias.value ∨
        numerical32 sl.rewardBias.value = 0 := hRB0
    rw [(TransitionSlice.updateCosted_bias_eq sl defaultPlannerStepSize
      (Vector.replicate 16 zeroLatent) (Vector.replicate 16 zeroLatent) inp.reward).2]
    have hPredN : numerical32 (sl.predictCosted (Vector.replicate 16 zeroLatent)).val.reward.value =
        numerical32 sl.rewardBias.value := transitionSlice_predict_zero_reward_num sl
    have hOldAbs : |numerical32 sl.rewardBias.value| ≤ 1 / 8 :=
      (q_abs_of_nonneg_sgn hSgn hTrRSl.1 hTrRSl.2).trans hrHi0
    let err64 := (Conversion.widen inp.reward.value).sub
      (Conversion.widen (sl.predictCosted (Vector.replicate 16 zeroLatent)).val.reward.value)
    have hSub := b64_sub_err_8 (Conversion.widen inp.reward.value)
      (Conversion.widen (sl.predictCosted (Vector.replicate 16 zeroLatent)).val.reward.value)
      (Conversion.widen_finite _ inp.reward.legal.1)
      (Conversion.widen_finite _
        (sl.predictCosted (Vector.replicate 16 zeroLatent)).val.reward.legal.1)
      (by
        rw [numerical_widen_exact _ inp.reward.legal.1]
        exact hRewAbs.trans (by decide +kernel))
      (by
        rw [numerical_widen_exact _
          (sl.predictCosted (Vector.replicate 16 zeroLatent)).val.reward.legal.1, hPredN]
        exact hOldAbs.trans (by decide +kernel))
    have hS2 : |numerical64 err64 - (sgn - numerical32 sl.rewardBias.value)| ≤
        1 / 68719476736 := by
      have h := hSub.2
      rw [numerical_widen_exact _ inp.reward.legal.1,
        numerical_widen_exact _
          (sl.predictCosted (Vector.replicate 16 zeroLatent)).val.reward.legal.1,
        hPredN, hRew] at h
      exact h
    have hSgnE : |sgn * numerical64 err64 - (1 - sgn * numerical32 sl.rewardBias.value)| ≤
        1 / 68719476736 := by
      have h1 := q_abs_sub_sgn hSgn hS2
      rwa [mul_sub, q_sgn_sq hSgn] at h1
    have hErrLo : (1 / 2 : ℚ) ≤ sgn * numerical64 err64 :=
      ((by decide +kernel : (1 / 2 : ℚ) ≤ 1 - 1 / 8 - 1 / 68719476736).trans
        (sub_le_sub_right (sub_le_sub_left (hTrRSl.2.trans hrHi0) 1) _)).trans
        (q_lower_of_abs hSgnE)
    have hErrHi : sgn * numerical64 err64 ≤ 2 :=
      (q_upper_of_abs hSgnE).trans
        ((add_le_add (sub_le_sub_left hTrRSl.1 1) le_rfl).trans (by decide +kernel))
    have hSubAbs : |numerical64 err64| ≤ 4 :=
      (q_abs_of_nonneg_sgn hSgn
        ((by decide +kernel : (0 : ℚ) ≤ 1 / 2).trans hErrLo) hErrHi).trans (by decide +kernel)
    have hUpd := updateBias64_approx err64 sl.rewardBias hSub.1 hSubAbs
      (hOldAbs.trans (by decide +kernel))
    have hUpd1 : |numerical32 (updateBias64 defaultPlannerStepSize err64 sl.rewardBias).value -
        (numerical32 sl.rewardBias.value +
          numerical32 defaultPlannerStepSize.value * numerical64 err64 * 1)| ≤ 1 / 2097152 := by
      rw [mul_one]; exact hUpd
    have hZeroE : numerical32 sl.rewardBias.value = 0 →
        (15 / 16 : ℚ) ≤ (sgn * numerical64 err64) * 1 := fun hZ => by
      rw [mul_one]
      have h1 := q_lower_of_abs hSgnE
      rw [hZ, mul_zero, sub_zero] at h1
      exact (by decide +kernel : (15 / 16 : ℚ) ≤ 1 - 1 / 68719476736).trans h1
    exact q_step_bounds_dir (dtLo := 1 / 2) hSgn hUpd1 hAB.1 hAB.2 hRB0Sl hTrRSl.2 hStepR
      (by rw [mul_one]; exact hErrLo) (by decide +kernel) (by decide +kernel)
      (by rw [mul_one]; exact hErrHi.trans (by decide +kernel))
      hZeroE (by decide +kernel) (by decide +kernel)
  have hTrBiasNew : ∀ j : Fin 16,
      numerical32 ((learned.transitions.get ⟨0, w.iface.maxActions.positive⟩).bias.get j).value =
        0 := fun j => by
    rw [hTrGet]; exact transitionSlice_update_zero_bias_num _ hTrBias0 inp.reward j
  have hGetOpt : ∀ opt : Fin 4, learned.smdpOptions.get opt =
      ((p.smdpOptions.get opt).updateCosted .retrace defaultPlannerLambda defaultPlannerStepSize
        oneUnit oneUnit defaultOptionTermProb (inp.optionNextPolicies.get opt)
        (Vector.replicate 16 zeroLatent) (Vector.replicate 16 zeroLatent)
        ⟨0, w.iface.maxActions.positive⟩ inp.reward).val := fun opt => by
    have hTermG : inp.optionTermProbs.get opt = defaultOptionTermProb :=
      (congrArg (fun v => v.get opt) hOptTerm).trans
        (AgentV2SensitivityFloat.vec_get_replicate _ opt)
    have hO := hLOpt opt
    change learned.smdpOptions.get opt =
      ((p.smdpOptions.get opt).updateCosted .retrace defaultPlannerLambda defaultPlannerStepSize
        (inp.optionTargetProbs.get opt) inp.behaviorProb (inp.optionTermProbs.get opt)
        (inp.optionNextPolicies.get opt) inp.prevLatent inp.nextLatent inp.action
        inp.reward).val at hO
    rw [hOptTP opt, hBeh, hTermG, hPrevLat, hNextLat, hAct] at hO
    exact hO
  have hOptAll := coldStart_afterLearn_smdpOpt w sgn hSgn rHi0 tHi0 rHi1 tHi1 hrHi0 htHi0
    hStepR hStepT p inp hOptR hOpt0 hOptOutBias0 hRew hOptNP learned hGetOpt
  have hRealAll := coldStart_afterLearn_realVal w sgn hSgn vHi0 tHi0 vHi1 tHi1 hvHi0 htHi0
    hStepV hStepT p inp hSVTB hSVB hSV0 hAV hPrevLat hNextLat hAct hRew hBeh hTgt
  dsimp only at hRealAll
  have hAfterQ : after.queries.PopulatedSatisfies
      (fun q => q.latent = Vector.replicate 16 zeroLatent ∧
        q.action = ⟨0, w.iface.maxActions.positive⟩) := by
    change (learned.queries.push (AgentConfig.forWire w).plannerConfig.queryCapacityPos
      ⟨inp.prevLatent, inp.action⟩).PopulatedSatisfies _
    rw [hLQ]
    exact QuerySet.push_populatedSatisfies p.queries _ ⟨inp.prevLatent, inp.action⟩ _ hQSat
      ⟨hPrevLat, hAct⟩
  refine ⟨⟨hTrNew, hOptAll.1, hTrBiasNew, hOptAll.2, hRealAll.1, hRealAll.2.1, ?_, hRealAll.2.2,
    hAfterQ⟩, QuerySet.push_populatedCount_pos learned.queries
      (AgentConfig.forWire w).plannerConfig.queryCapacityPos _, hLTrk, hLTB, hLOptV⟩
  change ∀ opt : Fin 4, oLo0 ≤ sgn * numerical32 (learned.optionValues.get opt).bias.value ∧
    sgn * numerical32 (learned.optionValues.get opt).bias.value ≤ oHi0
  rw [hLOptV]; exact hOptV

end AcornVerif.V2.AgentV2SensitivityColdAfterLearn
