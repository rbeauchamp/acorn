module

public import AcornVerif.V2.AgentV2RegimeShiftFrame2PlanBase

@[expose] public section

namespace AcornVerif.V2.AgentV2RegimeShiftFrame2PlanStep

open Acorn Acorn.Poly Acorn.Wire
open Acorn.V2.Agent
open Acorn.V2.LatentActionModel
open Acorn.V2.AmortizedPlanner
open Acorn.V2.SmdpOptionPlanner
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2Frame2
open AcornVerif.V2.AgentV2Frame2Float
open AcornVerif.V2.AgentV2PerceivingFrame2PlanAux
open AcornVerif.V2.AgentV2PerceivingFrame2PlanOps
open AcornVerif.V2.AgentV2PerceivingFrame2PlanStep
open AcornVerif.V2.AgentV2PerceivingFrame2PlanBackup
open AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix
open AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix2
open AcornVerif.V2.AgentV2PerceivingFrame2PlanNoCue
open AcornVerif.V2.AgentV2RegimeShiftFrame2PlanBase

private theorem regime_zeroReward_learn
    (st : SmdpPlannerState probeCfg.plannerConfig)
    (a2 act : Fin 2) (s3 : ℚ) (hS3 : s3 = 1 ∨ s3 = -1)
    (zPrev zNext : LatentVec 16) (hZP : ZeroLatentVec zPrev)
    (mask : ActionMask probeCfg.maxActions) (r : ModelReward) (hR0 : numerical32 r.value = 0)
    (beh tgt : UnitProb) (optTgt : Vector UnitProb 4) (ext : Vector LatentScalar 4)
    (trEv : TrackEvent probeCfg.plannerConfig.model.optionCount)
    (pop : Nat) (hPopLt : pop < 16)
    (TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff : ℚ)
    (hTBLe : TB ≤ 3 / 80) (_hRMin : 146 / 1000 ≤ RMin)
    (hOWNN : 0 ≤ OW) (hOWLe : OW ≤ 1 / 2000) (hOBLe : OB ≤ 5 / 10)
    (_hOTrWNN : 0 ≤ OTrW) (hOTrWLe : OTrW ≤ 1 / 4000)
    (_hOTrBNN : 0 ≤ OTrB) (hOTrBLe : OTrB ≤ 22 / 10)
    (hVAbsGe : 1 / 100 ≤ VAbs) (hVAbsLe : VAbs ≤ 5 / 10)
    (hVNegNN : 0 ≤ VNeg) (_hVNegLe : VNeg ≤ 15 / 100)
    (_hQHiNN : 0 ≤ QHi) (hQHiLe : QHi ≤ 4 / 10) (hQLoNN : 0 ≤ QLo) (hQLoLe : QLo ≤ 1 / 10)
    (hEVHiNN : 0 ≤ eVHi) (hEVHiLe : eVHi ≤ 35 / 10)
    (hEQHiLo : 1 / 1000 ≤ eQHi) (hEQHiLe : eQHi ≤ 3) (_hEQDiffLe : eQDiff ≤ 2)
    (hDQDom : QHi + VNeg + 1 / 50000 ≤ VAbs + QLo)
    (hInv : RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap
      eVHi eQHi eQDiff st) :
    let inp : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨zPrev, act, r, zNext, beh, tgt, optTgt, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask zNext, Vector.replicate 4 tgt, ext, trEv⟩
    let learned := (smdpModelLearnCosted st inp).val
    let realTc := offPolicyTraceWeight .retrace defaultPlannerLambda tgt beh
    let realRho := realTransitionWeight .retrace tgt beh
    let realTgt := bellmanTarget defaultPlannerGamma r (st.stateValue.eval zNext)
    let qRes := (updateRealActionValuesCosted defaultPlannerGamma defaultPlannerStepSize realTc
      st.actionValues st.actionValueTraces zPrev act realTgt).val
    let vRes := (updateRealStateValueCosted defaultPlannerGamma defaultPlannerStepSize realTc
      realRho st.stateValue st.stateValueTrace zPrev realTgt).val
    let afterLearn : SmdpPlannerState probeCfg.plannerConfig :=
      { learned with
        queries := learned.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨zPrev, act⟩
        stateValue := vRes.1
        stateValueTrace := vRes.2
        actionValues := qRes.1
        actionValueTraces := qRes.2 }
    afterLearn.track = advanceTrack st.track (v2OptionTermProbs probeCfg) trEv ∧
    (smdpLearnAndPlanCosted st (v2OptionPolicy probeCfg mask) inp).val.1 =
      (runSmdpBackups 4 afterLearn (v2OptionPolicy probeCfg mask)).1 ∧
    RegimeInv a2 s3 (pop + 1) (TB + 1 / 80) (RMin - 2 / 1000) (OW + 1 / 10000) (OB + 4 / 100)
      (1 / 4000) ((3 / 4) * (OTrB + 1 + 1 / 50000) + 1 / 50000)
      (VAbs + 2 / 10000) (VNeg + 2 / 10000)
      (QHi + (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) + 1 / 30000)
      (QLo + (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) + 1 / 30000)
      (gap - (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQDiff + 1 + 2 / 50000) - 2 / 30000)
      ((4 / 5) * eVHi + 1 + 1 / 50000) ((8 / 10) * eQHi + 1 + 1 / 50000)
      ((8 / 10) * eQDiff + 1 + 2 / 50000) afterLearn := by
  intro inp learned realTc realRho realTgt qRes vRes afterLearn
  have hVAbsNN : 0 ≤ VAbs := by linarith only [hVAbsGe]
  have hEQHiNN : 0 ≤ eQHi := by linarith only [hEQHiLo]
  have hTBNN : 0 ≤ TB := le_trans (abs_nonneg _) ((hInv.tr act).bias ⟨0, by decide⟩)
  have hEQDiffNN : 0 ≤ eQDiff := le_trans (abs_nonneg _) hInv.qTBDiff
  have hML := smdpModelLearn_fields st inp
  dsimp only [inp] at hML
  set trAct : TransitionSlice 16 := st.transitions.get act
  have hTrU := transitionSlice_update_bounds trAct zPrev zNext r 0 (1 / 16) 0
    TB 0 (2 / 10) (hInv.tr act) (by linarith only [hTBNN, hTBLe]) (by norm_num) (by norm_num)
    (by norm_num) (by linarith only [hTBLe]) (by norm_num) (by norm_num)
    (by rw [hR0, abs_zero]; norm_num) true (fun _ => hZP)
  dsimp only at hTrU
  have hTP := transitionSlice_predict_bounds trAct zPrev 0 (1 / 16) 0 TB 0
    (2 / 10) (hInv.tr act) (by linarith only [hTBNN, hTBLe]) (by norm_num) (by norm_num)
    (by norm_num)
  have hPredDiff : |numerical32 (trAct.predictCosted zPrev).val.reward.value -
      numerical32 trAct.rewardBias.value| ≤ 1 / 50000 := by
    have h1 := hTP.2
    have hS0 : ((List.finRange 16).map fun i =>
        numerical32 (trAct.rewardWeights.get i).value *
          numerical32 (zPrev.get i).value).sum = 0 :=
      list_sum16_zero_right
        (fun i => numerical32 (trAct.rewardWeights.get i).value) zPrev hZP
    rw [hS0, zero_add] at h1; exact h1
  have hRBUpd : |numerical32 (trAct.updateCosted defaultPlannerStepSize zPrev
      zNext r).val.rewardBias.value -
      (99 / 100) * numerical32 trAct.rewardBias.value| ≤ 1 / 25000 := by
    have hA : |numerical32 (trAct.updateCosted defaultPlannerStepSize zPrev
        zNext r).val.rewardBias.value - (numerical32 trAct.rewardBias.value +
        (1 / 100) * (numerical32 r.value -
          numerical32 (trAct.predictCosted zPrev).val.reward.value))| ≤
        1 / 30000 := hTrU.2.2.1
    rw [hR0, zero_sub] at hA
    have hId : numerical32 (trAct.updateCosted defaultPlannerStepSize zPrev
          zNext r).val.rewardBias.value -
        (99 / 100) * numerical32 trAct.rewardBias.value =
        (numerical32 (trAct.updateCosted defaultPlannerStepSize zPrev
          zNext r).val.rewardBias.value - (numerical32 trAct.rewardBias.value +
          (1 / 100) * (-numerical32 (trAct.predictCosted zPrev).val.reward.value))) -
        (1 / 100) * (numerical32 (trAct.predictCosted zPrev).val.reward.value -
          numerical32 trAct.rewardBias.value) := by ring
    rw [hId]; have h1 := abs_le.mp hA; have h2 := abs_le.mp hPredDiff
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩
  have hLTr : ∀ a : Fin 2, TransInv 0 (1 / 16) 0 (TB + 1 / 80) 0 (2 / 10)
      (learned.transitions.get a) := fun a => by
    by_cases hEq : a = act
    · rw [hEq, hML.1]
      have h1 := hTrU.1; simp only [↓reduceIte, hR0, abs_zero] at h1
      have hRB' : |numerical32 (trAct.updateCosted defaultPlannerStepSize zPrev
          zNext r).val.rewardBias.value| ≤ 2 / 10 := by
        have hA1 := abs_le.mp hRBUpd; have hA2 := abs_le.mp (hInv.tr act).rewB
        exact abs_le.mpr ⟨by linarith only [hA1.1, hA2.1], by linarith only [hA1.2, hA2.2]⟩
      exact ⟨h1.diagW, h1.rankIn, h1.rankOut, h1.bias, h1.rewW, hRB'⟩
    · rw [hML.2.1 a hEq]
      exact transInv_mono (hInv.tr a) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
  have hLTrA2 :
      RMin - 2 / 1000 ≤ s3 * numerical32 (learned.transitions.get a2).rewardBias.value ∧
      s3 * numerical32 (learned.transitions.get a2).rewardBias.value ≤ 18 / 100 ∧
      |numerical32 (learned.transitions.get (otherFin2 a2)).rewardBias.value| ≤ 15 / 1000 := by
    have hM1 : learned.transitions.get act =
        (trAct.updateCosted defaultPlannerStepSize zPrev zNext r).val := hML.1
    have hM2 : ∀ a : Fin 2, a ≠ act →
        learned.transitions.get a = st.transitions.get a := hML.2.1
    rcases fin2_eq_or_eq_other a2 act with rfl | rfl
    · have hO : learned.transitions.get (otherFin2 act) = st.transitions.get (otherFin2 act) :=
        hM2 (otherFin2 act) (otherFin2_ne act)
      have hLo : RMin ≤ s3 * numerical32 trAct.rewardBias.value := hInv.trA2Lo
      have hHi : s3 * numerical32 trAct.rewardBias.value ≤ 18 / 100 := hInv.trA2Hi
      rw [hO, hM1]; have h1 := abs_le.mp hRBUpd
      rcases hS3 with rfl | rfl
      · exact ⟨by linarith only [h1.1, hLo, hHi],
          by linarith only [h1.2, hLo, hHi], hInv.trOth⟩
      · exact ⟨by linarith only [h1.2, hLo, hHi],
          by linarith only [h1.1, hLo, hHi], hInv.trOth⟩
    · have hA : learned.transitions.get a2 = st.transitions.get a2 :=
        hM2 a2 (fun h => otherFin2_ne a2 h.symm)
      have hOth : |numerical32 trAct.rewardBias.value| ≤ 15 / 1000 := hInv.trOth
      rw [hA, hM1]; have h1 := abs_le.mp hRBUpd; have h2 := abs_le.mp hOth
      exact ⟨by linarith only [hInv.trA2Lo], hInv.trA2Hi,
        abs_le.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩⟩
  have hLOpt : ∀ o : Fin 4, OptRewardInv (OW + 1 / 10000) (OB + 4 / 100) (1 / 4000)
      ((3 / 4) * (OTrB + 1 + 1 / 50000) + 1 / 50000) (learned.smdpOptions.get o) := by
    intro o; rw [hML.2.2.1 o]
    change OptRewardInv _ _ _ _ (((st.smdpOptions.get o).updateCosted .retrace
      defaultPlannerLambda defaultPlannerStepSize (optTgt.get o) beh
      ((v2OptionTermProbs probeCfg).get o) ((v2OptionNextPolicies probeCfg mask zNext).get o)
      zPrev zNext act r).val)
    rw [v2OptionTermProbs_get o, v2OptionNextPolicies_get mask zNext o]
    have hU := smdpOptionModel_update_reward_inv (st.smdpOptions.get o)
      (st.optionsGammaAligned o) mask o (optTgt.get o) beh zPrev zNext act r 0 OW OB OTrW OTrB 0
      (11 / 10) (hInv.opt o) (by rw [hR0, abs_zero]) (fun i => by rw [hZP i, abs_zero])
      (by norm_num) hOWNN (by linarith only [hOWLe]) (by linarith only [hOBLe])
      (by linarith only [hOTrWLe]) (by linarith only [hOTrBLe])
      (by linarith only [hOWLe, hOBLe]) (by norm_num)
    exact optRewardInv_mono hU
      (by linarith only [hOTrWLe]) (by linarith only [hOTrBLe])
      (by linarith only [hOTrWLe]) le_rfl
  have hTcB : 0 ≤ numerical32 realTc.value ∧ numerical32 realTc.value ≤ 801 / 1000 :=
    retraceWeight_default_bounds tgt beh
  have hVNext : numerical32 (st.stateValue.eval zNext).value =
      numerical32 st.stateValue.bias.value :=
    linearHead_eval16_zeroWeights st.stateValue zNext hInv.vZW
  have hRTApprox := bellmanTarget_approx r (st.stateValue.eval zNext)
    (by rw [hR0, abs_zero]; norm_num) (by rw [hVNext]; linarith only [hInv.vAbs, hVAbsLe])
  have hRTAbs' : |numerical32 realTgt.value| ≤ VAbs + 1 / 50000 := by
    have h1 := abs_le.mp hRTApprox; have h2 := abs_le.mp hInv.vAbs
    rw [hR0, zero_add, hVNext] at h1
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, hVAbsNN],
      by linarith only [h1.2, h2.2, hVAbsNN]⟩
  have hQBA : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value| ≤ 1 := fun a => by
    rcases fin2_eq_or_eq_other a2 a with rfl | rfl
    · rcases hS3 with rfl | rfl
      · exact abs_le.mpr ⟨by linarith only [hInv.qA2Lo, hQLoLe],
          by linarith only [hInv.qA2Hi, hQHiLe]⟩
      · exact abs_le.mpr ⟨by linarith only [hInv.qA2Hi, hQHiLe],
          by linarith only [hInv.qA2Lo, hQLoLe]⟩
    · rcases hS3 with rfl | rfl
      · exact abs_le.mpr ⟨by linarith only [hInv.qOthLo, hQLoLe],
          by linarith only [hInv.qOthHi, hQHiLe]⟩
      · exact abs_le.mpr ⟨by linarith only [hInv.qOthHi, hQHiLe],
          by linarith only [hInv.qOthLo, hQLoLe]⟩
  have hQTBA : ∀ a : Fin 2, |numerical32 (st.actionValueTraces.get a).bias.value| ≤ eQHi :=
    fun a => abs_le.mpr ⟨by linarith only [hInv.qTBLo a, hEQHiLo], hInv.qTBHi a⟩
  have hQU := updateRealActionValues_bounds realTc st.actionValues st.actionValueTraces zPrev act
    realTgt 0 1 0 eQHi (VAbs + 1 / 50000)
    (fun a => headZeroWeights_abs_zero (hInv.qZW a)) hQBA
    (fun a => traceZeroWeights_abs_zero (hInv.qTZ a)) hQTBA hRTAbs'
    (by norm_num) (by norm_num) (by norm_num) (by linarith only [hEQHiLe])
    (by linarith only [hVAbsLe])
  have hVU := updateRealStateValue_bounds realTc realRho st.stateValue st.stateValueTrace zPrev
    realTgt 0 VAbs 0 eVHi (VAbs + 1 / 50000) hTcB.2
    (headZeroWeights_abs_zero hInv.vZW) hInv.vAbs
    (traceZeroWeights_abs_zero hInv.vTZ) hInv.vTBLo hInv.vTBHi hEVHiNN
    hRTAbs' (by norm_num) (by linarith only [hVAbsLe]) (by norm_num)
    (by linarith only [hEVHiLe]) (by linarith only [hVAbsLe])
  dsimp only at hQU hVU
  have hQPred : numerical32 ((st.actionValues.get act).eval zPrev).value =
      numerical32 (st.actionValues.get act).bias.value := hQU.2.2.2.2.2.2.2.2.2 (hInv.qZW act)
  have hVPred : numerical32 (st.stateValue.eval zPrev).value =
      numerical32 st.stateValue.bias.value := hVU.2.2.2.2.2.2.2 hInv.vZW
  have hDeltaQ : |numerical32 realTgt.value - numerical32 (st.actionValues.get act).bias.value| ≤
      VAbs + QLo := by
    have hRT := abs_le.mp hRTApprox; rw [hR0, zero_add, hVNext] at hRT
    have hV1 := abs_le.mp hInv.vAbs
    have hQAct : -QLo ≤ s3 * numerical32 (st.actionValues.get act).bias.value ∧
        s3 * numerical32 (st.actionValues.get act).bias.value ≤ QHi := by
      rcases fin2_eq_or_eq_other a2 act with rfl | rfl
      · exact ⟨hInv.qA2Lo, hInv.qA2Hi⟩
      · exact ⟨hInv.qOthLo, hInv.qOthHi⟩
    rcases hS3 with rfl | rfl
    · exact abs_le.mpr ⟨by linarith only [hRT.1, hInv.vNeg, hVNegNN, hQAct.2, hDQDom],
        by linarith only [hRT.2, hV1.2, hQAct.1, hVAbsGe]⟩
    · exact abs_le.mpr ⟨by linarith only [hRT.1, hV1.1, hQAct.1, hVAbsGe],
        by linarith only [hRT.2, hInv.vNeg, hVNegNN, hQAct.2, hDQDom]⟩
  have hQTB' : (∀ a : Fin 2, -(1 / 1000) ≤ numerical32 (qRes.2.get a).bias.value) ∧
      (∀ a : Fin 2, numerical32 (qRes.2.get a).bias.value ≤ (8 / 10) * eQHi + 1 + 1 / 50000) ∧
      |numerical32 (qRes.2.get a2).bias.value -
        numerical32 (qRes.2.get (otherFin2 a2)).bias.value| ≤
        (8 / 10) * eQDiff + 1 + 2 / 50000 := by
    have hGammaTc : 0 ≤ (127 / 128) * numerical32 realTc.value ∧
        (127 / 128) * numerical32 realTc.value ≤ 8 / 10 :=
      ⟨by linarith only [hTcB.1], by linarith only [hTcB.2]⟩
    have hQUB : ∀ a : Fin 2, |numerical32 (qRes.2.get a).bias.value -
        ((127 / 128) * numerical32 realTc.value *
          numerical32 (st.actionValueTraces.get a).bias.value +
          if a = act then 1 else 0)| ≤ 1 / 50000 := hQU.1
    refine ⟨fun a => ?_, fun a => ?_, ?_⟩
    · have h1 := (abs_le.mp (hQUB a)).1
      have hP : -(1 / 1000) * (8 / 10) ≤ (127 / 128) * numerical32 realTc.value *
          numerical32 (st.actionValueTraces.get a).bias.value := by
        nlinarith only [hGammaTc.1, hGammaTc.2, hInv.qTBLo a]
      split_ifs at h1 <;> linarith only [h1, hP]
    · have h1 := (abs_le.mp (hQUB a)).2
      have hP : (127 / 128) * numerical32 realTc.value *
          numerical32 (st.actionValueTraces.get a).bias.value ≤ (8 / 10) * eQHi := by
        nlinarith only [hGammaTc.1, hGammaTc.2, hInv.qTBHi a, hEQHiNN]
      split_ifs at h1 <;> linarith only [h1, hP]
    · have h1 := abs_le.mp (hQUB a2); have h2 := abs_le.mp (hQUB (otherFin2 a2))
      have hP : |(127 / 128) * numerical32 realTc.value *
          (numerical32 (st.actionValueTraces.get a2).bias.value -
            numerical32 (st.actionValueTraces.get (otherFin2 a2)).bias.value)| ≤
          (8 / 10) * eQDiff := by
        rw [abs_mul, abs_of_nonneg hGammaTc.1]
        exact mul_le_mul hGammaTc.2 hInv.qTBDiff (abs_nonneg _) (by norm_num)
      have hPA := abs_le.mp hP
      have hNeO : otherFin2 a2 ≠ a2 := otherFin2_ne a2
      rcases fin2_eq_or_eq_other a2 act with hEq | hEq
      · rw [hEq] at h1 h2; simp only [↓reduceIte, hNeO] at h1 h2
        exact abs_le.mpr ⟨by linarith only [h1.1, h2.2, hPA.1],
          by linarith only [h1.2, h2.1, hPA.2]⟩
      · have hNeO' : a2 ≠ otherFin2 a2 := fun h => hNeO h.symm
        rw [hEq] at h1 h2; simp only [↓reduceIte, hNeO'] at h1 h2
        exact abs_le.mpr ⟨by linarith only [h1.1, h2.2, hPA.1],
          by linarith only [h1.2, h2.1, hPA.2]⟩
  have hQUBias : ∀ a : Fin 2, |numerical32 (qRes.1.get a).bias.value -
      (numerical32 (st.actionValues.get a).bias.value +
        (1 / 100) * (numerical32 realTgt.value -
          numerical32 (st.actionValues.get act).bias.value) *
          numerical32 (qRes.2.get a).bias.value)| ≤ 1 / 30000 := fun a => by
    have h1 : |numerical32 (qRes.1.get a).bias.value -
        (numerical32 (st.actionValues.get a).bias.value +
          (1 / 100) * (numerical32 realTgt.value -
            numerical32 ((st.actionValues.get act).eval zPrev).value) *
            numerical32 (qRes.2.get a).bias.value)| ≤ 1 / 30000 := hQU.2.2.2.2.2.1 a
    rw [hQPred] at h1; exact h1
  have hQShift : ∀ a : Fin 2, |numerical32 (qRes.1.get a).bias.value -
      numerical32 (st.actionValues.get a).bias.value| ≤
      (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) + 1 / 30000 := fun a => by
    have hA := hQUBias a
    have hTA : |numerical32 (qRes.2.get a).bias.value| ≤ (8 / 10) * eQHi + 1 + 1 / 50000 :=
      abs_le.mpr ⟨by linarith only [hQTB'.1 a, hEQHiNN], hQTB'.2.1 a⟩
    have hP : |(1 / 100) * (numerical32 realTgt.value -
        numerical32 (st.actionValues.get act).bias.value) *
        numerical32 (qRes.2.get a).bias.value| ≤
        (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      have hM := mul_le_mul hDeltaQ hTA (abs_nonneg _) (by linarith only [hVAbsNN, hQLoNN])
      linarith only [hM]
    have hId : numerical32 (qRes.1.get a).bias.value -
        numerical32 (st.actionValues.get a).bias.value =
        (numerical32 (qRes.1.get a).bias.value -
          (numerical32 (st.actionValues.get a).bias.value +
            (1 / 100) * (numerical32 realTgt.value -
              numerical32 (st.actionValues.get act).bias.value) *
              numerical32 (qRes.2.get a).bias.value)) +
        (1 / 100) * (numerical32 realTgt.value -
          numerical32 (st.actionValues.get act).bias.value) *
          numerical32 (qRes.2.get a).bias.value := by ring
    rw [hId]; exact le_trans (abs_add_le _ _) (by linarith only [hA, hP])
  have hQGap : gap - (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQDiff + 1 + 2 / 50000) - 2 / 30000 ≤
      s3 * (numerical32 (qRes.1.get a2).bias.value -
        numerical32 (qRes.1.get (otherFin2 a2)).bias.value) := by
    have hA1 := hQUBias a2
    have hA2 := hQUBias (otherFin2 a2)
    have hP : |(1 / 100) * (numerical32 realTgt.value -
        numerical32 (st.actionValues.get act).bias.value) *
        (numerical32 (qRes.2.get a2).bias.value -
          numerical32 (qRes.2.get (otherFin2 a2)).bias.value)| ≤
        (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQDiff + 1 + 2 / 50000) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      have hM := mul_le_mul hDeltaQ hQTB'.2.2 (abs_nonneg _) (by linarith only [hVAbsNN, hQLoNN])
      linarith only [hM]
    have h1 := abs_le.mp hA1; have h2 := abs_le.mp hA2; have h3 := abs_le.mp hP
    rcases hS3 with rfl | rfl
    · linarith only [h1.1, h2.2, h3.1, hInv.gapH]
    · linarith only [h1.2, h2.1, h3.2, hInv.gapH]
  have hVShift : |numerical32 vRes.1.bias.value - numerical32 st.stateValue.bias.value| ≤
      2 / 10000 := by
    have hA : |numerical32 vRes.1.bias.value - (numerical32 st.stateValue.bias.value +
        (1 / 100) * (numerical32 realTgt.value - numerical32 st.stateValue.bias.value) *
          numerical32 vRes.2.bias.value)| ≤ 1 / 30000 := by
      have h1 : |numerical32 vRes.1.bias.value - (numerical32 st.stateValue.bias.value +
          (1 / 100) * (numerical32 realTgt.value - numerical32 (st.stateValue.eval zPrev).value) *
            numerical32 vRes.2.bias.value)| ≤ 1 / 30000 := hVU.2.2.2.1
      rw [hVPred] at h1; exact h1
    have hVD : |numerical32 realTgt.value - numerical32 st.stateValue.bias.value| ≤
        (1 / 128) * VAbs + 1 / 50000 := by
      have hId : numerical32 realTgt.value - numerical32 st.stateValue.bias.value =
          (numerical32 realTgt.value - (numerical32 r.value +
            (127 / 128) * numerical32 (st.stateValue.eval zNext).value)) -
          (1 / 128) * numerical32 st.stateValue.bias.value := by rw [hR0, zero_add, hVNext]; ring
      rw [hId]
      have h1 := abs_le.mp hRTApprox; have h2 := abs_le.mp hInv.vAbs
      exact abs_le.mpr ⟨by linarith only [h1.1, h2.2], by linarith only [h1.2, h2.1]⟩
    have hVTLo : -(1 / 1000) ≤ numerical32 vRes.2.bias.value := hVU.1.1
    have hVTHi : numerical32 vRes.2.bias.value ≤ (4 / 5) * eVHi + 1 + 1 / 50000 := hVU.1.2
    have hVT : |numerical32 vRes.2.bias.value| ≤ 4 :=
      abs_le.mpr ⟨by linarith only [hVTLo], by linarith only [hVTHi, hEVHiLe]⟩
    have hP : |(1 / 100) * (numerical32 realTgt.value - numerical32 st.stateValue.bias.value) *
        numerical32 vRes.2.bias.value| ≤ 16 / 100000 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      have hM := mul_le_mul hVD hVT (abs_nonneg _) (by linarith only [hVAbsNN])
      linarith only [hM, hVAbsLe]
    have hId : numerical32 vRes.1.bias.value - numerical32 st.stateValue.bias.value =
        (numerical32 vRes.1.bias.value - (numerical32 st.stateValue.bias.value +
          (1 / 100) * (numerical32 realTgt.value - numerical32 st.stateValue.bias.value) *
            numerical32 vRes.2.bias.value)) +
        (1 / 100) * (numerical32 realTgt.value - numerical32 st.stateValue.bias.value) *
          numerical32 vRes.2.bias.value := by ring
    rw [hId]; exact le_trans (abs_add_le _ _) (by linarith only [hA, hP])
  have hPush := querySet_push_eq st.queries probeCfg.plannerConfig.queryCapacityPos ⟨zPrev, act⟩
    (by rw [hInv.popEq]; exact hPopLt)
  have hALQ : afterLearn.queries =
      st.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨zPrev, act⟩ :=
    congrArg (fun qs => qs.push probeCfg.plannerConfig.queryCapacityPos ⟨zPrev, act⟩)
      hML.2.2.2.1
  have hQTZ : ∀ a : Fin 2, TraceZeroWeights (qRes.2.get a) := fun a i =>
    hQU.2.2.2.1 a i (hInv.qTZ a i) (Or.inr (hZP i))
  have hVTZ : TraceZeroWeights vRes.2 := fun i => hVU.2.2.1 i (hInv.vTZ i) (hZP i)
  have hPlanEq : (smdpLearnAndPlanCosted st (v2OptionPolicy probeCfg mask) inp).val.1 =
      (runSmdpBackupsCosted 4 afterLearn (v2OptionPolicy probeCfg mask)).val.1 := by
    have hF := smdpLearnAndPlan_fields st (v2OptionPolicy probeCfg mask) inp
    dsimp only at hF
    rw [hML.2.2.2.2.1, hML.2.2.2.2.2.1, hML.2.2.2.2.2.2.1, hML.2.2.2.2.2.2.2.1] at hF
    exact hF
  have hALPop : afterLearn.queries.populatedCount = pop + 1 :=
    (congrArg QuerySet.populatedCount hALQ).trans (hPush.1.trans (by rw [hInv.popEq]))
  have hALEnt : ∀ k : Fin 16, k.val < pop + 1 →
      ZeroLatentVec (afterLearn.queries.entries.get k).latent := by
    intro k hk
    by_cases hLt : k.val < pop
    · have hE : afterLearn.queries.entries.get k = st.queries.entries.get k :=
        (congrArg (fun qs => qs.entries.get k) hALQ).trans
          (hPush.2.2.2.2 k (by rw [hInv.popEq]; exact hLt))
      rw [hE]; exact hInv.ent k hLt
    · have hEqK : k.val = st.queries.populatedCount := by rw [hInv.popEq]; omega
      have hE : afterLearn.queries.entries.get k = ⟨zPrev, act⟩ :=
        (congrArg (fun qs => qs.entries.get k) hALQ).trans
          ((congrArg (fun idx => (st.queries.push probeCfg.plannerConfig.queryCapacityPos
            ⟨zPrev, act⟩).entries.get idx) (Fin.ext hEqK)).trans hPush.2.2.2.1)
      rw [hE]; exact hZP
  have hVAbs' : |numerical32 vRes.1.bias.value| ≤ VAbs + 2 / 10000 := by
    have h1 := abs_le.mp hVShift; have h2 := abs_le.mp hInv.vAbs
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩
  have hVNeg' : -(VNeg + 2 / 10000) ≤ s3 * numerical32 vRes.1.bias.value := by
    have h1 := abs_le.mp hVShift
    rcases hS3 with rfl | rfl <;> linarith only [h1.1, h1.2, hInv.vNeg]
  have hQA2Hi' : s3 * numerical32 (qRes.1.get a2).bias.value ≤
      QHi + (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) + 1 / 30000 := by
    have h1 := abs_le.mp (hQShift a2)
    rcases hS3 with rfl | rfl <;> linarith only [h1.1, h1.2, hInv.qA2Hi]
  have hQA2Lo' : -(QLo + (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) +
      1 / 30000) ≤ s3 * numerical32 (qRes.1.get a2).bias.value := by
    have h1 := abs_le.mp (hQShift a2)
    rcases hS3 with rfl | rfl <;> linarith only [h1.1, h1.2, hInv.qA2Lo]
  have hQOthHi' : s3 * numerical32 (qRes.1.get (otherFin2 a2)).bias.value ≤
      QHi + (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) + 1 / 30000 := by
    have h1 := abs_le.mp (hQShift (otherFin2 a2))
    rcases hS3 with rfl | rfl <;> linarith only [h1.1, h1.2, hInv.qOthHi]
  have hQOthLo' : -(QLo + (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) +
      1 / 30000) ≤ s3 * numerical32 (qRes.1.get (otherFin2 a2)).bias.value := by
    have h1 := abs_le.mp (hQShift (otherFin2 a2))
    rcases hS3 with rfl | rfl <;> linarith only [h1.1, h1.2, hInv.qOthLo]
  exact ⟨hML.2.2.2.2.2.2.2.2, hPlanEq,
    ⟨hALPop, hALEnt, hLTr, hLTrA2.1, hLTrA2.2.1, hLTrA2.2.2, hLOpt,
     fun i => (hVU.2.2.2.2.2.1 i (hVTZ i)).trans (hInv.vZW i), hVTZ,
     hVAbs', hVNeg', hVU.1.1, hVU.1.2,
     fun a i => (hQU.2.2.2.2.2.2.2.1 a i (hQTZ a i)).trans (hInv.qZW a i), hQTZ,
     hQA2Hi', hQA2Lo', hQOthHi', hQOthLo', hQGap, hQTB'.1, hQTB'.2.1, hQTB'.2.2⟩⟩

theorem regime_zeroReward_step
    (st : SmdpPlannerState probeCfg.plannerConfig)
    (a2 act : Fin 2) (s3 : ℚ) (hS3 : s3 = 1 ∨ s3 = -1)
    (zPrev zNext : LatentVec 16) (hZP : ZeroLatentVec zPrev)
    (mask : ActionMask probeCfg.maxActions) (r : ModelReward) (hR0 : numerical32 r.value = 0)
    (beh tgt : UnitProb) (optTgt : Vector UnitProb 4) (ext : Vector LatentScalar 4)
    (trEv : TrackEvent probeCfg.plannerConfig.model.optionCount)
    (pop : Nat) (hPopLt : pop < 16)
    (TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff : ℚ)
    (TB' RMin' OW' OB' OTrW' OTrB' VAbs' VNeg' QHi' QLo' gap' eVHi' eQHi' eQDiff' : ℚ)
    (M dV dN dH dL dG : ℚ)
    (hTBLe : TB ≤ 3 / 80) (hRMin : 146 / 1000 ≤ RMin)
    (hOWNN : 0 ≤ OW) (hOWLe : OW ≤ 1 / 2000) (hOBLe : OB ≤ 5 / 10)
    (hOTrWNN : 0 ≤ OTrW) (hOTrWLe : OTrW ≤ 1 / 4000)
    (hOTrBNN : 0 ≤ OTrB) (hOTrBLe : OTrB ≤ 22 / 10)
    (hVAbsGe : 1 / 100 ≤ VAbs) (hVAbsLe : VAbs ≤ 5 / 10)
    (hVNegNN : 0 ≤ VNeg) (hVNegLe : VNeg ≤ 15 / 100)
    (hQHiNN : 0 ≤ QHi) (hQHiLe : QHi ≤ 4 / 10) (hQLoNN : 0 ≤ QLo) (hQLoLe : QLo ≤ 1 / 10)
    (hEVHiNN : 0 ≤ eVHi) (hEVHiLe : eVHi ≤ 35 / 10)
    (hEQHiLo : 1 / 1000 ≤ eQHi) (hEQHiLe : eQHi ≤ 3) (hEQDiffLe : eQDiff ≤ 2)
    (hDQDom : QHi + VNeg + 1 / 50000 ≤ VAbs + QLo)
    (hTB' : TB + 1 / 80 ≤ TB') (hRM' : RMin' ≤ RMin - 2 / 1000)
    (hOW' : OW + 1 / 10000 ≤ OW') (hOB' : OB + 4 / 100 ≤ OB')
    (hOWt' : 1 / 4000 ≤ OTrW') (hOBt' : (3 / 4) * (OTrB + 1 + 1 / 50000) + 1 / 50000 ≤ OTrB')
    (hVA' : VAbs + 2 / 10000 ≤ VAbs') (hVN' : VNeg + 2 / 10000 ≤ VNeg')
    (hQH' : QHi + (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) + 1 / 30000 ≤ QHi')
    (hQL' : QLo + (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQHi + 1 + 1 / 50000) + 1 / 30000 ≤ QLo')
    (hG' : gap' ≤ gap -
      (1 / 100) * (VAbs + QLo) * ((8 / 10) * eQDiff + 1 + 2 / 50000) - 2 / 30000)
    (hEV' : (4 / 5) * eVHi + 1 + 1 / 50000 ≤ eVHi')
    (hEQ' : (8 / 10) * eQHi + 1 + 1 / 50000 ≤ eQHi')
    (hED' : (8 / 10) * eQDiff + 1 + 2 / 50000 ≤ eQDiff')
    (hTB'Le : TB' ≤ 1 / 20) (hRM'Ge : 14 / 100 ≤ RMin')
    (hOW'NN : 0 ≤ OW') (hOW'Le : OW' ≤ 1 / 1000) (hOB'Le : OB' ≤ 6 / 10)
    (hM1 : 16 * OW' + OB' ≤ M) (hM2 : 2 / 10 ≤ M) (hMLe : M ≤ 6 / 10)
    (hDV : 0 ≤ dV) (hDN : 0 ≤ dN) (hDH : 0 ≤ dH) (hDL : 0 ≤ dL) (hDG : 0 ≤ dG)
    (hVAbs4 : VAbs' + 3 * dV ≤ 1) (hVNeg'NN : 0 ≤ VNeg') (hVNeg4 : VNeg' + 3 * dN ≤ 1)
    (hQHi'NN : 0 ≤ QHi') (hQHi4 : QHi' + 3 * dH ≤ 1)
    (hQLo'NN : 0 ≤ QLo') (hQLo4 : QLo' + 3 * dL ≤ 1)
    (hDom4 : (QHi' + 3 * dH) + (VNeg' + 3 * dN) - 14 / 100 ≤ 15 / 1000 + VAbs' + QLo')
    (hdV : (1 / 100) * M + 1 / 20000 ≤ dV)
    (hdN : (1 / 100) * (M + (VAbs' + 3 * dV)) + 1 / 20000 ≤ dN)
    (hdH : (1 / 100) * (18 / 100 + (VAbs' + 3 * dV)) + 1 / 20000 ≤ dH)
    (hdL : (1 / 100) * (15 / 1000 + (VNeg' + 3 * dN)) + 1 / 20000 ≤ dL)
    (hdG : (1 / 100) * (15 / 1000 + (VAbs' + 3 * dV) + (QLo' + 3 * dL)) + 1 / 20000 ≤ dG)
    (hInv : RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap
      eVHi eQHi eQDiff st) :
    let inp : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨zPrev, act, r, zNext, beh, tgt, optTgt, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask zNext, Vector.replicate 4 tgt, ext, trEv⟩
    RegimeInv a2 s3 (pop + 1) TB' RMin' OW' OB' OTrW' OTrB'
      (VAbs' + 4 * dV) (VNeg' + 4 * dN) (QHi' + 4 * dH) (QLo' + 4 * dL) (gap' - 4 * dG)
      eVHi' eQHi' eQDiff'
      (smdpLearnAndPlanCosted st (v2OptionPolicy probeCfg mask) inp).val.1 := by
  intro inp
  have hL := regime_zeroReward_learn st a2 act s3 hS3 zPrev zNext hZP mask r hR0 beh tgt optTgt
    ext trEv pop hPopLt TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff
    hTBLe hRMin hOWNN hOWLe hOBLe hOTrWNN hOTrWLe hOTrBNN hOTrBLe hVAbsGe hVAbsLe
    hVNegNN hVNegLe hQHiNN hQHiLe hQLoNN hQLoLe hEVHiNN hEVHiLe hEQHiLo hEQHiLe hEQDiffLe
    hDQDom hInv
  dsimp only at hL
  have hAL := regimeInv_mono_all hL.2.2 hTB' hRM' hOW' hOB' hOWt' hOBt'
    hVA' hVN' hQH' hQL' hG' hEV' hEQ' hED'
  have hB4 := regime_backup_4 _ mask a2 s3 hS3 (pop + 1) (by omega) (by omega)
    TB' RMin' OW' OB' OTrW' OTrB' VAbs' VNeg' QHi' QLo' gap' eVHi' eQHi' eQDiff'
    M dV dN dH dL dG hTB'Le hRM'Ge hOW'NN hOW'Le hOB'Le hM1 hM2 hMLe
    hDV hDN hDH hDL hDG hVAbs4 hVNeg'NN hVNeg4 hQHi'NN hQHi4 hQLo'NN hQLo4
    hDom4 hdV hdN hdH hdL hdG hAL
  rw [hL.2.1, runSmdpBackups_4_eq _ (v2OptionPolicy probeCfg mask) (by rw [hAL.popEq]; omega)]
  exact hB4


end AcornVerif.V2.AgentV2RegimeShiftFrame2PlanStep
