module

public import AcornVerif.V2.AgentV2CapacityRegimeShiftPlanBase

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityRegimeShiftPlan

open Acorn Acorn.Poly Acorn.Wire
open Acorn.RealSwiftTd Acorn.V2.Agent
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Float
open AcornVerif.V2.AgentV2PerceivingFrame2PlanAux AcornVerif.V2.AgentV2PerceivingFrame2PlanOps
open AcornVerif.V2.AgentV2PerceivingFrame2PlanStep AcornVerif.V2.AgentV2PerceivingFrame2PlanBackup
open AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix
open AcornVerif.V2.AgentV2RegimeShiftFrame2PlanBase
open AcornVerif.V2.AgentV2RegimeShiftFrame2PlanStep

private theorem regime_t5_smallReward_afterLearn
    (p5 : SmdpPlannerState probeCfg.plannerConfig)
    (a2 act : Fin 2) (s3 : ℚ) (hS3Or : s3 = 1 ∨ s3 = -1)
    (z4 z5 : LatentVec 16) (hZ4 : ZeroLatentVec z4)
    (mask5 : ActionMask probeCfg.maxActions) (r5 : ModelReward)
    (hR5 : |numerical32 r5.value| ≤ 1 / 128)
    (beh4 tgt4 : UnitProb) (optTgt4 : Vector UnitProb 4) (ext4 : Vector LatentScalar 4)
    (trEv4 : TrackEvent probeCfg.plannerConfig.model.optionCount)
    (hInv : RegimeInv a2 s3 5 (3 / 80) (146 / 1000) (3 / 10000) (47 / 100) (1 / 4000)
      (212 / 100) (450 / 1000) (92 / 1000) (365 / 1000) (35 / 1000) (59 / 1000) (297 / 100)
      (245 / 100) (194 / 100) p5) :
    let inp5 : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨z4, act, r5, z5, beh4, tgt4, optTgt4, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask5 z5, Vector.replicate 4 tgt4, ext4, trEv4⟩
    ∃ afterLearn : SmdpPlannerState probeCfg.plannerConfig,
      (smdpLearnAndPlanCosted p5 (v2OptionPolicy probeCfg mask5) inp5).val.1 =
        (runSmdpBackups 4 afterLearn (v2OptionPolicy probeCfg mask5)).1 ∧
      RegimeInv a2 s3 6 (4 / 80) (144 / 1000) (4 / 10000) (51 / 100) (1 / 4000)
        (235 / 100) (451 / 1000) (93 / 1000) (380 / 1000) (50 / 1000) (46 / 1000) (34 / 10)
        3 (26 / 10) afterLearn := by
  intro inp5
  set learned := (smdpModelLearnCosted p5 inp5).val
  set realTc := offPolicyTraceWeight .retrace defaultPlannerLambda tgt4 beh4
  set realRho := realTransitionWeight .retrace tgt4 beh4
  set realTgt := bellmanTarget defaultPlannerGamma r5 (p5.stateValue.eval z5)
  set qRes := (updateRealActionValuesCosted defaultPlannerGamma defaultPlannerStepSize realTc
    p5.actionValues p5.actionValueTraces z4 act realTgt).val
  set vRes := (updateRealStateValueCosted defaultPlannerGamma defaultPlannerStepSize realTc
    realRho p5.stateValue p5.stateValueTrace z4 realTgt).val
  set afterLearn : SmdpPlannerState probeCfg.plannerConfig :=
    { learned with
      queries := learned.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z4, act⟩
      stateValue := vRes.1
      stateValueTrace := vRes.2
      actionValues := qRes.1
      actionValueTraces := qRes.2 }
  have hML := smdpModelLearn_fields p5 inp5
  dsimp only [inp5] at hML
  set trAct : TransitionSlice 16 := p5.transitions.get act
  have hTrU := transitionSlice_update_bounds trAct z4 z5 r5 0 (1 / 16) 0
    (3 / 80) 0 (2 / 10) (hInv.tr act) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) true (fun _ => hZ4)
  dsimp only at hTrU
  have hTP := transitionSlice_predict_bounds trAct z4 0 (1 / 16) 0 (3 / 80) 0
    (2 / 10) (hInv.tr act) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hPredDiff : |numerical32 (trAct.predictCosted z4).val.reward.value -
      numerical32 trAct.rewardBias.value| ≤ 1 / 50000 := by
    have h1 := hTP.2
    have hS0 : ((List.finRange 16).map fun i =>
        numerical32 (trAct.rewardWeights.get i).value *
          numerical32 (z4.get i).value).sum = 0 :=
      list_sum16_zero_right (fun i => numerical32 (trAct.rewardWeights.get i).value) z4 hZ4
    rw [hS0, zero_add] at h1; exact h1
  have hRBUpd : |numerical32 (trAct.updateCosted defaultPlannerStepSize z4
      z5 r5).val.rewardBias.value -
      (99 / 100) * numerical32 trAct.rewardBias.value| ≤ 12 / 100000 := by
    have hA : |numerical32 (trAct.updateCosted defaultPlannerStepSize z4
        z5 r5).val.rewardBias.value - (numerical32 trAct.rewardBias.value +
        (1 / 100) * (numerical32 r5.value -
          numerical32 (trAct.predictCosted z4).val.reward.value))| ≤ 1 / 30000 := hTrU.2.2.1
    have hId : numerical32 (trAct.updateCosted defaultPlannerStepSize z4
        z5 r5).val.rewardBias.value - (99 / 100) * numerical32 trAct.rewardBias.value =
        (numerical32 (trAct.updateCosted defaultPlannerStepSize z4
          z5 r5).val.rewardBias.value - (numerical32 trAct.rewardBias.value +
          (1 / 100) * (numerical32 r5.value -
            numerical32 (trAct.predictCosted z4).val.reward.value))) +
        ((1 / 100) * numerical32 r5.value -
          (1 / 100) * (numerical32 (trAct.predictCosted z4).val.reward.value -
            numerical32 trAct.rewardBias.value)) := by ring
    rw [hId]
    have hR : |(1 / 100 : ℚ) * numerical32 r5.value| ≤ (1 / 100) * (1 / 128) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      exact mul_le_mul_of_nonneg_left hR5 (by norm_num)
    have hP : |(1 / 100 : ℚ) * (numerical32 (trAct.predictCosted z4).val.reward.value -
        numerical32 trAct.rewardBias.value)| ≤ (1 / 100) * (1 / 50000) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      exact mul_le_mul_of_nonneg_left hPredDiff (by norm_num)
    exact (abs_add_le _ _).trans ((add_le_add hA ((abs_sub _ _).trans (add_le_add hR hP))).trans
      (by norm_num))
  have hLTr : ∀ a : Fin 2, TransInv 0 (1 / 16) 0 (4 / 80) 0 (2 / 10)
      (learned.transitions.get a) := fun a => by
    by_cases hEq : a = act
    · rw [hEq, hML.1]
      have h1 := hTrU.1; simp only [↓reduceIte] at h1
      have hRB' : |numerical32 (trAct.updateCosted defaultPlannerStepSize z4
          z5 r5).val.rewardBias.value| ≤ 2 / 10 :=
        q_rb_contract_small hRBUpd (hInv.tr act).rewB (by norm_num)
      exact transInv_mono ⟨h1.diagW, h1.rankIn, h1.rankOut, h1.bias, h1.rewW, hRB'⟩
        le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl
    · rw [hML.2.1 a hEq]
      exact transInv_mono (hInv.tr a) le_rfl le_rfl le_rfl (by norm_num) le_rfl le_rfl
  have hLTrA2 : 144 / 1000 ≤ s3 * numerical32 (learned.transitions.get a2).rewardBias.value ∧
      s3 * numerical32 (learned.transitions.get a2).rewardBias.value ≤ 18 / 100 ∧
      |numerical32 (learned.transitions.get (otherFin2 a2)).rewardBias.value| ≤ 15 / 1000 := by
    have hM1 := hML.1
    have hM2 := hML.2.1
    rcases fin2_eq_or_eq_other a2 act with rfl | rfl
    · have hO : learned.transitions.get (otherFin2 act) = p5.transitions.get (otherFin2 act) :=
        hM2 (otherFin2 act) (otherFin2_ne act)
      rw [hO, hM1]
      have hU := q_abs_sub_sgn hS3Or hRBUpd
      rw [mul_left_comm s3 (99 / 100)] at hU
      have hLo : 146 / 1000 ≤ s3 * numerical32 trAct.rewardBias.value := hInv.trA2Lo
      have hHi : s3 * numerical32 trAct.rewardBias.value ≤ 18 / 100 := hInv.trA2Hi
      have hMLo := mul_le_mul_of_nonneg_left hLo (by norm_num : (0 : ℚ) ≤ 99 / 100)
      have hMHi := mul_le_mul_of_nonneg_left hHi (by norm_num : (0 : ℚ) ≤ 99 / 100)
      have hL1 : (144 / 1000 : ℚ) ≤
          (99 / 100) * (s3 * numerical32 trAct.rewardBias.value) - 12 / 100000 :=
        (by norm_num : (144 / 1000 : ℚ) ≤ (99 / 100) * (146 / 1000) - 12 / 100000).trans
          (sub_le_sub_right hMLo _)
      have hU1 : (99 / 100) * (s3 * numerical32 trAct.rewardBias.value) + 12 / 100000 ≤
          18 / 100 :=
        (add_le_add hMHi le_rfl).trans
          (by norm_num : (99 / 100 : ℚ) * (18 / 100) + 12 / 100000 ≤ 18 / 100)
      exact ⟨hL1.trans (q_lower_of_abs hU), (q_upper_of_abs hU).trans hU1, hInv.trOth⟩
    · have hA : learned.transitions.get a2 = p5.transitions.get a2 :=
        hM2 a2 (fun h => otherFin2_ne a2 h.symm)
      rw [hA, hM1]
      exact ⟨by linarith [hInv.trA2Lo], hInv.trA2Hi,
        q_rb_contract_small hRBUpd hInv.trOth (by norm_num)⟩
  have hLOpt : ∀ o : Fin 4, OptRewardInv (4 / 10000) (51 / 100) (1 / 4000) (235 / 100)
      (learned.smdpOptions.get o) := by
    intro o; rw [hML.2.2.1 o]
    change OptRewardInv _ _ _ _ (((p5.smdpOptions.get o).updateCosted .retrace
      defaultPlannerLambda defaultPlannerStepSize (optTgt4.get o) beh4
      ((v2OptionTermProbs probeCfg).get o) ((v2OptionNextPolicies probeCfg mask5 z5).get o)
      z4 z5 act r5).val)
    rw [v2OptionTermProbs_get o, v2OptionNextPolicies_get mask5 z5 o]
    have hU := smdpOptionModel_update_reward_inv (p5.smdpOptions.get o)
      (p5.optionsGammaAligned o) mask5 o (optTgt4.get o) beh4 z4 z5 act r5 (1 / 128) (3 / 10000)
      (47 / 100) (1 / 4000) (212 / 100) 0 (11 / 10) (hInv.opt o) hR5
      (fun i => by rw [hZ4 i, abs_zero]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact optRewardInv_mono hU (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hTcB := retraceWeight_default_bounds tgt4 beh4
  have hVNext : numerical32 (p5.stateValue.eval z5).value = numerical32 p5.stateValue.bias.value :=
    linearHead_eval16_zeroWeights p5.stateValue z5 hInv.vZW
  have hRTApprox := bellmanTarget_approx r5 (p5.stateValue.eval z5)
    (by linarith) (by rw [hVNext]; exact hInv.vAbs.trans (by norm_num))
  have hRT0 : |numerical32 realTgt.value - (127 / 128) * numerical32 p5.stateValue.bias.value| ≤
      8 / 1000 := by
    rw [hVNext] at hRTApprox
    have hId : numerical32 realTgt.value - (127 / 128) * numerical32 p5.stateValue.bias.value =
        (numerical32 realTgt.value -
          (numerical32 r5.value + (127 / 128) * numerical32 p5.stateValue.bias.value)) +
        numerical32 r5.value := by ring
    rw [hId]
    exact (abs_add_le _ _).trans ((add_le_add hRTApprox hR5).trans (by norm_num))
  have hRTAbs' : |numerical32 realTgt.value| ≤ 458 / 1000 := by
    have h127 : |(127 / 128 : ℚ) * numerical32 p5.stateValue.bias.value| ≤ 450 / 1000 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 127 / 128)]
      have h := hInv.vAbs
      nlinarith
    exact (plan_q_abs_le_of_sub hRT0 h127).trans (by norm_num)
  have hQBA : ∀ a : Fin 2, |numerical32 (p5.actionValues.get a).bias.value| ≤ 1 := fun a => by
    rcases fin2_eq_or_eq_other a2 a with rfl | rfl
    · exact q_abs_of_sgn_bounds hS3Or hInv.qA2Lo hInv.qA2Hi (by norm_num) (by norm_num)
    · exact q_abs_of_sgn_bounds hS3Or hInv.qOthLo hInv.qOthHi (by norm_num) (by norm_num)
  have hQTBA : ∀ a : Fin 2, |numerical32 (p5.actionValueTraces.get a).bias.value| ≤ 245 / 100 :=
    fun a => abs_le.mpr ⟨(by norm_num : -(245 / 100 : ℚ) ≤ -(1 / 1000)).trans (hInv.qTBLo a),
      hInv.qTBHi a⟩
  have hQU := updateRealActionValues_bounds realTc p5.actionValues p5.actionValueTraces z4 act
    realTgt 0 1 0 (245 / 100) (458 / 1000)
    (fun a => headZeroWeights_abs_zero (hInv.qZW a)) hQBA
    (fun a => traceZeroWeights_abs_zero (hInv.qTZ a)) hQTBA hRTAbs'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hVU := updateRealStateValue_bounds realTc realRho p5.stateValue p5.stateValueTrace z4
    realTgt 0 (450 / 1000) 0 (297 / 100) (458 / 1000) hTcB.2
    (headZeroWeights_abs_zero hInv.vZW) hInv.vAbs
    (traceZeroWeights_abs_zero hInv.vTZ) hInv.vTBLo hInv.vTBHi (by norm_num)
    hRTAbs' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hQU hVU
  have hQPred : numerical32 ((p5.actionValues.get act).eval z4).value =
      numerical32 (p5.actionValues.get act).bias.value := hQU.2.2.2.2.2.2.2.2.2 (hInv.qZW act)
  have hVPred : numerical32 (p5.stateValue.eval z4).value =
      numerical32 p5.stateValue.bias.value := hVU.2.2.2.2.2.2.2 hInv.vZW
  have hDeltaQ : |numerical32 realTgt.value - numerical32 (p5.actionValues.get act).bias.value| ≤
      493 / 1000 := by
    have hRT := q_abs_sub_sgn hS3Or hRT0
    rw [mul_left_comm s3 (127 / 128)] at hRT
    have hQAct : -(35 / 1000) ≤ s3 * numerical32 (p5.actionValues.get act).bias.value ∧
        s3 * numerical32 (p5.actionValues.get act).bias.value ≤ 365 / 1000 := by
      rcases fin2_eq_or_eq_other a2 act with rfl | rfl
      · exact ⟨hInv.qA2Lo, hInv.qA2Hi⟩
      · exact ⟨hInv.qOthLo, hInv.qOthHi⟩
    have hSVHi : s3 * numerical32 p5.stateValue.bias.value ≤ 450 / 1000 :=
      (abs_le.mp (by rw [q_abs_mul_sgn hS3Or]; exact hInv.vAbs)).2
    have hRTHi : s3 * numerical32 realTgt.value ≤ 458 / 1000 := by
      linarith [q_upper_of_abs hRT]
    have hRTLo : -(100 / 1000) ≤ s3 * numerical32 realTgt.value := by
      have h1 := hInv.vNeg
      linarith [q_lower_of_abs hRT]
    rw [← q_abs_mul_sgn hS3Or, mul_sub]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hGammaTc : 0 ≤ (127 / 128) * numerical32 realTc.value ∧
      (127 / 128) * numerical32 realTc.value ≤ 8 / 10 :=
    ⟨mul_nonneg (by norm_num) hTcB.1,
     (mul_le_mul_of_nonneg_left hTcB.2 (by norm_num)).trans (by norm_num)⟩
  have hQUB : ∀ a : Fin 2, |numerical32 (qRes.2.get a).bias.value -
      ((127 / 128) * numerical32 realTc.value *
        numerical32 (p5.actionValueTraces.get a).bias.value +
        if a = act then 1 else 0)| ≤ 1 / 50000 := hQU.1
  have hQTB' : (∀ a : Fin 2, -(1 / 1000) ≤ numerical32 (qRes.2.get a).bias.value) ∧
      (∀ a : Fin 2, numerical32 (qRes.2.get a).bias.value ≤ 3) ∧
      |numerical32 (qRes.2.get a2).bias.value -
        numerical32 (qRes.2.get (otherFin2 a2)).bias.value| ≤ 26 / 10 := by
    refine ⟨fun a => ?_, fun a => ?_, ?_⟩
    · have hLo1 := q_lower_of_abs (hQUB a)
      have hP : -((8 / 10 : ℚ) * (1 / 1000)) ≤ (127 / 128) * numerical32 realTc.value *
          numerical32 (p5.actionValueTraces.get a).bias.value := by
        have h1 := mul_le_mul_of_nonneg_left (hInv.qTBLo a) hGammaTc.1
        nlinarith
      have hIfNN : (0 : ℚ) ≤ if a = act then 1 else 0 := by split_ifs <;> norm_num
      linarith
    · have hHi1 := q_upper_of_abs (hQUB a)
      have hP : (127 / 128) * numerical32 realTc.value *
          numerical32 (p5.actionValueTraces.get a).bias.value ≤ (8 / 10) * (245 / 100) :=
        (mul_le_mul_of_nonneg_left (hInv.qTBHi a) hGammaTc.1).trans (by nlinarith)
      have hIfLe : (if a = act then (1 : ℚ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
    · have h1 := hQUB a2
      have h2 := hQUB (otherFin2 a2)
      have hP : |(127 / 128) * numerical32 realTc.value *
          (numerical32 (p5.actionValueTraces.get a2).bias.value -
            numerical32 (p5.actionValueTraces.get (otherFin2 a2)).bias.value)| ≤
          (8 / 10) * (194 / 100) := by
        rw [abs_mul, abs_of_nonneg hGammaTc.1]
        exact mul_le_mul hGammaTc.2 hInv.qTBDiff (abs_nonneg _) (by norm_num)
      have hIfD : |(if a2 = act then (1 : ℚ) else 0) -
          (if otherFin2 a2 = act then (1 : ℚ) else 0)| ≤ 1 := by
        have hNeO := otherFin2_ne a2
        rcases fin2_eq_or_eq_other a2 act with hEq | hEq
        · rw [hEq]; simp [hNeO]
        · rw [hEq]; simp [hNeO.symm]
      have hPA := abs_le.mp hP
      have hIA := abs_le.mp hIfD
      have h1L := q_lower_of_abs h1; have h1U := q_upper_of_abs h1
      have h2L := q_lower_of_abs h2; have h2U := q_upper_of_abs h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hQUBias : ∀ a : Fin 2, |numerical32 (qRes.1.get a).bias.value -
      (numerical32 (p5.actionValues.get a).bias.value +
        (1 / 100) * (numerical32 realTgt.value -
          numerical32 (p5.actionValues.get act).bias.value) *
          numerical32 (qRes.2.get a).bias.value)| ≤ 1 / 30000 := fun a => by
    have h1 : |numerical32 (qRes.1.get a).bias.value -
        (numerical32 (p5.actionValues.get a).bias.value +
          (1 / 100) * (numerical32 realTgt.value -
            numerical32 ((p5.actionValues.get act).eval z4).value) *
            numerical32 (qRes.2.get a).bias.value)| ≤ 1 / 30000 := hQU.2.2.2.2.2.1 a
    rw [hQPred] at h1; exact h1
  have hQShift : ∀ a : Fin 2, |numerical32 (qRes.1.get a).bias.value -
      numerical32 (p5.actionValues.get a).bias.value| ≤ 15 / 1000 := fun a => by
    have hTA : |numerical32 (qRes.2.get a).bias.value| ≤ 3 :=
      abs_le.mpr ⟨(by norm_num : -(3 : ℚ) ≤ -(1 / 1000)).trans (hQTB'.1 a), hQTB'.2.1 a⟩
    have hP : |(1 / 100) * (numerical32 realTgt.value -
        numerical32 (p5.actionValues.get act).bias.value) *
        numerical32 (qRes.2.get a).bias.value| ≤ (1 / 100) * (493 / 1000) * 3 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100), mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hDeltaQ hTA (abs_nonneg _) (by norm_num)) (by norm_num)
    exact (q_shift_of_upd (hQUBias a) hP).trans (by norm_num)
  have hQGap : 46 / 1000 ≤ s3 * (numerical32 (qRes.1.get a2).bias.value -
      numerical32 (qRes.1.get (otherFin2 a2)).bias.value) := by
    have hA1 := hQUBias a2
    have hA2 := hQUBias (otherFin2 a2)
    have hP : |(1 / 100) * (numerical32 realTgt.value -
        numerical32 (p5.actionValues.get act).bias.value) *
        (numerical32 (qRes.2.get a2).bias.value -
          numerical32 (qRes.2.get (otherFin2 a2)).bias.value)| ≤
        (1 / 100) * (493 / 1000) * (26 / 10) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100), mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hDeltaQ hQTB'.2.2 (abs_nonneg _) (by norm_num)) (by norm_num)
    have hDiffE : |(numerical32 (qRes.1.get a2).bias.value -
          numerical32 (qRes.1.get (otherFin2 a2)).bias.value) -
        (numerical32 (p5.actionValues.get a2).bias.value -
          numerical32 (p5.actionValues.get (otherFin2 a2)).bias.value)| ≤ 13 / 1000 := by
      have hPA := abs_le.mp hP
      have h1L := q_lower_of_abs hA1; have h1U := q_upper_of_abs hA1
      have h2L := q_lower_of_abs hA2; have h2U := q_upper_of_abs hA2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hS := q_abs_sub_sgn hS3Or hDiffE
    have hG := hInv.gapH
    linarith [q_lower_of_abs hS]
  have hVShift : |numerical32 vRes.1.bias.value - numerical32 p5.stateValue.bias.value| ≤
      1 / 1000 := by
    have hA : |numerical32 vRes.1.bias.value - (numerical32 p5.stateValue.bias.value +
        (1 / 100) * (numerical32 realTgt.value - numerical32 p5.stateValue.bias.value) *
          numerical32 vRes.2.bias.value)| ≤ 1 / 30000 := by
      have h1 : |numerical32 vRes.1.bias.value - (numerical32 p5.stateValue.bias.value +
          (1 / 100) * (numerical32 realTgt.value - numerical32 (p5.stateValue.eval z4).value) *
            numerical32 vRes.2.bias.value)| ≤ 1 / 30000 := hVU.2.2.2.1
      rw [hVPred] at h1; exact h1
    have hVD : |numerical32 realTgt.value - numerical32 p5.stateValue.bias.value| ≤ 12 / 1000 := by
      have hId : numerical32 realTgt.value - numerical32 p5.stateValue.bias.value =
          (numerical32 realTgt.value - (127 / 128) * numerical32 p5.stateValue.bias.value) -
          (1 / 128) * numerical32 p5.stateValue.bias.value := by ring
      rw [hId]
      have h128 : |(1 / 128 : ℚ) * numerical32 p5.stateValue.bias.value| ≤
          (1 / 128) * (450 / 1000) := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 128)]
        exact mul_le_mul_of_nonneg_left hInv.vAbs (by norm_num)
      exact (abs_sub _ _).trans ((add_le_add hRT0 h128).trans (by norm_num))
    have hVT : |numerical32 vRes.2.bias.value| ≤ 4 :=
      abs_le.mpr ⟨(by norm_num : -(4 : ℚ) ≤ -(1 / 1000)).trans hVU.1.1,
        hVU.1.2.trans (by norm_num)⟩
    have hP : |(1 / 100) * (numerical32 realTgt.value - numerical32 p5.stateValue.bias.value) *
        numerical32 vRes.2.bias.value| ≤ (1 / 100) * (12 / 1000) * 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100), mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hVD hVT (abs_nonneg _) (by norm_num)) (by norm_num)
    exact (q_shift_of_upd hA hP).trans (by norm_num)
  have hPush := querySet_push_eq p5.queries probeCfg.plannerConfig.queryCapacityPos ⟨z4, act⟩
    (by rw [hInv.popEq]; decide)
  have hALQ : afterLearn.queries =
      p5.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z4, act⟩ :=
    congrArg (fun qs => qs.push probeCfg.plannerConfig.queryCapacityPos ⟨z4, act⟩) hML.2.2.2.1
  have hALPop : afterLearn.queries.populatedCount = 6 :=
    (congrArg QuerySet.populatedCount hALQ).trans (hPush.1.trans (by rw [hInv.popEq]))
  have hALEnt : ∀ k : Fin 16, k.val < 6 →
      ZeroLatentVec (afterLearn.queries.entries.get k).latent := by
    intro k hk
    by_cases hLt : k.val < 5
    · have hE : afterLearn.queries.entries.get k = p5.queries.entries.get k :=
        (congrArg (fun qs => qs.entries.get k) hALQ).trans
          (hPush.2.2.2.2 k (by rw [hInv.popEq]; exact hLt))
      rw [hE]; exact hInv.ent k hLt
    · have hEqK : k.val = p5.queries.populatedCount := by rw [hInv.popEq]; omega
      have hE : afterLearn.queries.entries.get k = ⟨z4, act⟩ :=
        (congrArg (fun qs => qs.entries.get k) hALQ).trans
          ((congrArg (fun idx => (p5.queries.push probeCfg.plannerConfig.queryCapacityPos
            ⟨z4, act⟩).entries.get idx) (Fin.ext hEqK)).trans hPush.2.2.2.1)
      rw [hE]; exact hZ4
  have hQTZ : ∀ a : Fin 2, TraceZeroWeights (qRes.2.get a) := fun a i =>
    hQU.2.2.2.1 a i (hInv.qTZ a i) (Or.inr (hZ4 i))
  have hVTZ : TraceZeroWeights vRes.2 := fun i => hVU.2.2.1 i (hInv.vTZ i) (hZ4 i)
  have hALInv : RegimeInv a2 s3 6 (4 / 80) (144 / 1000) (4 / 10000) (51 / 100) (1 / 4000)
      (235 / 100) (451 / 1000) (93 / 1000) (380 / 1000) (50 / 1000) (46 / 1000) (34 / 10)
      3 (26 / 10) afterLearn :=
    ⟨hALPop, hALEnt, hLTr, hLTrA2.1, hLTrA2.2.1, hLTrA2.2.2, hLOpt,
     fun i => (hVU.2.2.2.2.2.1 i (hVTZ i)).trans (hInv.vZW i), hVTZ,
     (plan_q_abs_le_of_sub hVShift hInv.vAbs).trans (by norm_num),
     (by linarith [q_sgn_lower_shift hS3Or hVShift hInv.vNeg]),
     hVU.1.1, hVU.1.2.trans (by norm_num),
     fun a i => (hQU.2.2.2.2.2.2.2.1 a i (hQTZ a i)).trans (hInv.qZW a i), hQTZ,
     (q_sgn_upper_shift hS3Or (hQShift a2) hInv.qA2Hi).trans (by norm_num),
     (by linarith [q_sgn_lower_shift hS3Or (hQShift a2) hInv.qA2Lo]),
     (q_sgn_upper_shift hS3Or (hQShift (otherFin2 a2)) hInv.qOthHi).trans (by norm_num),
     (by linarith [q_sgn_lower_shift hS3Or (hQShift (otherFin2 a2)) hInv.qOthLo]),
     hQGap, hQTB'.1, hQTB'.2.1, hQTB'.2.2⟩
  have hPlanEq : (smdpLearnAndPlanCosted p5 (v2OptionPolicy probeCfg mask5) inp5).val.1 =
      (runSmdpBackups 4 afterLearn (v2OptionPolicy probeCfg mask5)).1 := by
    have hF := smdpLearnAndPlan_fields p5 (v2OptionPolicy probeCfg mask5) inp5
    dsimp only at hF
    rw [hML.2.2.2.2.1, hML.2.2.2.2.2.1, hML.2.2.2.2.2.2.1, hML.2.2.2.2.2.2.2.1] at hF
    exact hF
  exact ⟨afterLearn, hPlanEq, hALInv⟩

theorem regime_t5_smallReward_step
    (p5 : SmdpPlannerState probeCfg.plannerConfig)
    (a2 act : Fin 2) (s3 : ℚ) (hS3Or : s3 = 1 ∨ s3 = -1)
    (z4 z5 : LatentVec 16) (hZ4 : ZeroLatentVec z4)
    (mask5 : ActionMask probeCfg.maxActions) (r5 : ModelReward)
    (hR5 : |numerical32 r5.value| ≤ 1 / 128)
    (beh4 tgt4 : UnitProb) (optTgt4 : Vector UnitProb 4) (ext4 : Vector LatentScalar 4)
    (trEv4 : TrackEvent probeCfg.plannerConfig.model.optionCount)
    (hInv : RegimeInv a2 s3 5 (3 / 80) (146 / 1000) (3 / 10000) (47 / 100) (1 / 4000)
      (212 / 100) (450 / 1000) (92 / 1000) (365 / 1000) (35 / 1000) (59 / 1000) (297 / 100)
      (245 / 100) (194 / 100) p5) :
    let inp5 : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨z4, act, r5, z5, beh4, tgt4, optTgt4, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask5 z5, Vector.replicate 4 tgt4, ext4, trEv4⟩
    RegimeInv a2 s3 6 (4 / 80) (144 / 1000) (4 / 10000) (51 / 100) (1 / 4000)
      (235 / 100) (476 / 1000) (136 / 1000) (412 / 1000) (58 / 1000) (23 / 1000) (34 / 10)
      3 (26 / 10)
      (smdpLearnAndPlanCosted p5 (v2OptionPolicy probeCfg mask5) inp5).val.1 := by
  intro inp5
  obtain ⟨afterLearn, hPlanEq, hALInv⟩ := regime_t5_smallReward_afterLearn p5 a2 act s3 hS3Or
    z4 z5 hZ4 mask5 r5 hR5 beh4 tgt4 optTgt4 ext4 trEv4 hInv
  have hB4 := regime_backup_4 afterLearn mask5 a2 s3 hS3Or 6 (by decide) (by decide)
    (4 / 80) (144 / 1000) (4 / 10000) (51 / 100) (1 / 4000) (235 / 100)
    (451 / 1000) (93 / 1000) (380 / 1000) (50 / 1000) (46 / 1000) (34 / 10) 3 (26 / 10)
    (52 / 100) (6 / 1000) (105 / 10000) (7 / 1000) (15 / 10000) (55 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hALInv
  rw [hPlanEq, runSmdpBackups_4_eq afterLearn (v2OptionPolicy probeCfg mask5)
    (by rw [hALInv.popEq]; decide)]
  exact regimeInv_mono hB4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem regimeInv_gap_at
    (p : SmdpPlannerState probeCfg.plannerConfig)
    (a2 t2 : Fin 2) (z : LatentVec 16) (s3 : ℚ)
    (pop : Nat) (TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff : ℚ)
    (hS3 : (a2 = t2 ∧ s3 = 1) ∨ (a2 ≠ t2 ∧ s3 = -1))
    (hQHi : QHi ≤ 2) (hQLo : QLo ≤ 2)
    (hInv : RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap
      eVHi eQHi eQDiff p) :
    gap ≤ numerical32 ((p.actionValues.get t2).eval z).value -
      numerical32 ((p.actionValues.get (otherFin2 t2)).eval z).value ∧
    (∀ a : Fin 2, |numerical32 ((p.actionValues.get a).eval z).value| ≤ 2) := by
  have hS3Or : s3 = 1 ∨ s3 = -1 := by
    rcases hS3 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [left; right] <;> rfl
  have hEv : ∀ a : Fin 2, numerical32 ((p.actionValues.get a).eval z).value =
      numerical32 (p.actionValues.get a).bias.value :=
    fun a => linearHead_eval16_zeroWeights (p.actionValues.get a) z (hInv.qZW a)
  refine ⟨?_, ?_⟩
  · rw [hEv t2, hEv (otherFin2 t2)]
    rcases hS3 with ⟨rfl, rfl⟩ | ⟨hNe2, rfl⟩
    · have h1 := hInv.gapH; rwa [one_mul] at h1
    · have hEqO : a2 = otherFin2 t2 := by
        rcases fin2_eq_or_eq_other t2 a2 with h | h
        · exact False.elim (hNe2 h)
        · exact h
      have h1 := hInv.gapH
      rw [hEqO, otherFin2_other, neg_one_mul, neg_sub] at h1
      exact h1
  · intro a; rw [hEv a]
    rcases fin2_eq_or_eq_other a2 a with rfl | rfl
    · exact q_abs_of_sgn_bounds hS3Or hInv.qA2Lo hInv.qA2Hi hQLo hQHi
    · exact q_abs_of_sgn_bounds hS3Or hInv.qOthLo hInv.qOthHi hQLo hQHi

theorem planner_t3_to_t6_regimeShiftHold
    (p3 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 a2 a3 a4 t2 : Fin 2) (hNe : a1 ≠ a0)
    (z0 z1 z2 z3 z4 z5 z6 : LatentVec 16)
    (hZ0 : ZeroLatentVec z0) (hZ1 : ZeroLatentVec z1) (hZ2 : ZeroLatentVec z2)
    (hZ3 : ZeroLatentVec z3) (hZ4 : ZeroLatentVec z4)
    (s1 s3 : ℚ) (hS1 : s1 = 1 ∨ s1 = -1)
    (hS3 : (a2 = t2 ∧ s3 = 1) ∨ (a2 ≠ t2 ∧ s3 = -1))
    (hP3 : PrefixP3 a0 a1 z0 z1 s1 1 p3)
    (mask3 mask4 mask5 : ActionMask probeCfg.maxActions)
    (r3 r4 r5 : ModelReward)
    (hR3 : numerical32 r3.value = s3 * 16)
    (hR4 : numerical32 r4.value = 0)
    (hR5 : |numerical32 r5.value| ≤ 1 / 128)
    (beh2 tgt2 beh3 tgt3 beh4 tgt4 : UnitProb)
    (optTgt2 optTgt3 optTgt4 : Vector UnitProb 4)
    (ext2 ext3 ext4 : Vector LatentScalar 4)
    (trEv2 trEv3 trEv4 : TrackEvent probeCfg.plannerConfig.model.optionCount) :
    let inp3 : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨z2, a2, r3, z3, beh2, tgt2, optTgt2, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask3 z3, Vector.replicate 4 tgt2, ext2, trEv2⟩
    let p4 := (smdpLearnAndPlanCosted p3 (v2OptionPolicy probeCfg mask3) inp3).val.1
    let inp4 : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨z3, a3, r4, z4, beh3, tgt3, optTgt3, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask4 z4, Vector.replicate 4 tgt3, ext3, trEv3⟩
    let p5 := (smdpLearnAndPlanCosted p4 (v2OptionPolicy probeCfg mask4) inp4).val.1
    let inp5 : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨z4, a4, r5, z5, beh4, tgt4, optTgt4, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask5 z5, Vector.replicate 4 tgt4, ext4, trEv4⟩
    let p6 := (smdpLearnAndPlanCosted p5 (v2OptionPolicy probeCfg mask5) inp5).val.1
    ((88 / 1000 : ℚ) ≤ numerical32 ((p4.actionValues.get t2).eval z4).value -
        numerical32 ((p4.actionValues.get (otherFin2 t2)).eval z4).value ∧
      (∀ a : Fin 2, |numerical32 ((p4.actionValues.get a).eval z4).value| ≤ 2)) ∧
    ((23 / 1000 : ℚ) ≤ numerical32 ((p6.actionValues.get t2).eval z6).value -
        numerical32 ((p6.actionValues.get (otherFin2 t2)).eval z6).value ∧
      (∀ a : Fin 2, |numerical32 ((p6.actionValues.get a).eval z6).value| ≤ 2)) := by
  intro inp3 p4 inp4 p5 inp5 p6
  have hS3Or : s3 = 1 ∨ s3 = -1 := by
    rcases hS3 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [left; right] <;> rfl
  have hInv4 := regime_t3_step_hold p3 a0 a1 a2 hNe z0 z1 z2 z3 hZ0 hZ1 hZ2 s1 s3 hS1 hS3Or hP3
    mask3 r3 hR3 beh2 tgt2 optTgt2 ext2 trEv2
  have hInv5 := regime_t4_step_hold p4 a2 a3 s3 hS3Or z3 z4 hZ3 mask4 r4 hR4 beh3 tgt3 optTgt3
    ext3 trEv3 hInv4
  have hInv6 := regime_t5_smallReward_step p5 a2 a4 s3 hS3Or z4 z5 hZ4 mask5 r5 hR5 beh4 tgt4
    optTgt4 ext4 trEv4 hInv5
  exact ⟨regimeInv_gap_at p4 a2 t2 z4 s3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS3
      (by norm_num) (by norm_num) hInv4,
    regimeInv_gap_at p6 a2 t2 z6 s3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS3
      (by norm_num) (by norm_num) hInv6⟩

end AcornVerif.V2.AgentV2CapacityRegimeShiftPlan
