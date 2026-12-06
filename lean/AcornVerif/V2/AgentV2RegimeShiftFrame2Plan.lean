module

public import AcornVerif.V2.AgentV2RegimeShiftFrame2PlanStep

@[expose] public section

namespace AcornVerif.V2.AgentV2RegimeShiftFrame2Plan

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
open AcornVerif.V2.AgentV2RegimeShiftFrame2PlanBase
open AcornVerif.V2.AgentV2RegimeShiftFrame2PlanStep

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

private theorem q_abs_of_sgn_bounds {s x lo hi B : ℚ} (hS : s = 1 ∨ s = -1)
    (hLo : -lo ≤ s * x) (hHi : s * x ≤ hi) (hLoB : lo ≤ B) (hHiB : hi ≤ B) : |x| ≤ B := by
  rw [← q_abs_mul_sgn hS]
  exact abs_le.mpr ⟨(neg_le_neg hLoB).trans hLo, hHi.trans hHiB⟩

private theorem q_lower_of_abs {x y e : ℚ} (h : |x - y| ≤ e) : y - e ≤ x :=
  sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp h).1)

private theorem q_upper_of_abs {x y e : ℚ} (h : |x - y| ≤ e) : x ≤ y + e := by
  have h1 := sub_le_iff_le_add.mp (abs_le.mp h).2
  rwa [add_comm] at h1

private theorem q_mul_bounds_pos_hi {a b aLo aHi bHi : ℚ}
    (ha0 : 0 ≤ aLo) (ha1 : aLo ≤ a) (ha2 : a ≤ aHi) (hb2 : b ≤ bHi) (hbHi0 : 0 ≤ bHi) :
    a * b ≤ aHi * bHi := by
  have haNN : 0 ≤ a := ha0.trans ha1
  exact (mul_le_mul_of_nonneg_left hb2 haNN).trans (mul_le_mul_of_nonneg_right ha2 hbHi0)

private theorem q_mul_bounds_pos_lo_neg {a b aLo aHi bNeg : ℚ}
    (ha0 : 0 ≤ aLo) (ha1 : aLo ≤ a) (ha2 : a ≤ aHi) (hb1 : -bNeg ≤ b) (hbN0 : 0 ≤ bNeg) :
    -(aHi * bNeg) ≤ a * b := by
  have haNN : 0 ≤ a := ha0.trans ha1
  have h1 : -(a * bNeg) ≤ a * b := by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left hb1 haNN
  exact (neg_le_neg (mul_le_mul_of_nonneg_right ha2 hbN0)).trans h1

private theorem regime_t3_backups
    (al3 : SmdpPlannerState probeCfg.plannerConfig)
    (mask3 : ActionMask probeCfg.maxActions) (a2 : Fin 2) (s3 : ℚ) (hS3Or : s3 = 1 ∨ s3 = -1)
    (hInv30 : RegimeInv a2 s3 4 (2 / 80) (148 / 1000) (1 / 5000) (43 / 100) (1 / 5000)
      (181 / 100) (409 / 1000) (17 / 1000) (302 / 1000) (15 / 1000) (107 / 1000) (245 / 100)
      (180 / 100) (117 / 100) al3) :
    RegimeInv a2 s3 4 (2 / 80) (148 / 1000) (1 / 5000) (43 / 100) (1 / 5000)
      (181 / 100) (429 / 1000) (53 / 1000) (328 / 1000) (19 / 1000) (88 / 1000) (245 / 100)
      (180 / 100) (117 / 100)
      (runSmdpBackups 4 al3 (v2OptionPolicy probeCfg mask3)).1 := by
  have hB34 := regime_backup_4 al3 mask3 a2 s3 hS3Or 4 (by decide) (by decide)
    (2 / 80) (148 / 1000) (1 / 5000) (43 / 100) (1 / 5000) (181 / 100)
    (409 / 1000) (17 / 1000) (302 / 1000) (15 / 1000) (107 / 1000)
    (245 / 100) (180 / 100) (117 / 100)
    (44 / 100) (5 / 1000) (9 / 1000) (65 / 10000) (1 / 1000) (47 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hInv30
  rw [runSmdpBackups_4_eq al3 (v2OptionPolicy probeCfg mask3) (by rw [hInv30.popEq]; decide)]
  exact regimeInv_mono hB34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem regime_t3_step
    (p3 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 a2 : Fin 2) (hNe : a1 ≠ a0) (z0 z1 z2 z3 : LatentVec 16)
    (hZ0 : ZeroLatentVec z0) (hZ1 : ZeroLatentVec z1) (hZ2 : ZeroLatentVec z2)
    (s1 s3 : ℚ) (hS1 : s1 = 1 ∨ s1 = -1) (hS3Or : s3 = 1 ∨ s3 = -1)
    (hP3 : PrefixP3 a0 a1 z0 z1 s1 1 p3)
    (mask3 : ActionMask probeCfg.maxActions)
    (r3 : ModelReward) (hR3 : numerical32 r3.value = s3 * 16)
    (beh2 tgt2 : UnitProb) (optTgt2 : Vector UnitProb 4) (ext2 : Vector LatentScalar 4)
    (trEv2 : TrackEvent probeCfg.plannerConfig.model.optionCount) :
    let inp3 : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨z2, a2, r3, z3, beh2, tgt2, optTgt2, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask3 z3, Vector.replicate 4 tgt2, ext2, trEv2⟩
    let p4 := (smdpLearnAndPlanCosted p3 (v2OptionPolicy probeCfg mask3) inp3).val.1
    RegimeInv a2 s3 4 (2 / 80) (148 / 1000) (1 / 5000) (43 / 100) (1 / 5000)
      (181 / 100) (429 / 1000) (53 / 1000) (328 / 1000) (19 / 1000) (88 / 1000) (245 / 100)
      (180 / 100) (117 / 100) p4 := by
  intro inp3 p4
  have hR3Abs : |numerical32 r3.value| = 16 := by
    rw [hR3, q_abs_mul_sgn hS3Or]; norm_num
  have hVB3 : |numerical32 p3.stateValue.bias.value| ≤ 16 / 1000 :=
    hP3.vB.trans (by norm_num)
  have hQB3 : ∀ a : Fin 2, |numerical32 (p3.actionValues.get a).bias.value| ≤ 13 / 1000 := by
    intro a
    rcases fin2_cases_ne hNe a with rfl | rfl
    · have hS1B : |s1 * (1 / 100)| ≤ 1 / 100 := by
        rw [q_abs_mul_sgn hS1]; norm_num
      exact (plan_q_abs_le_of_sub hP3.qB0 hS1B).trans (by norm_num)
    · exact hP3.qB1.trans (by norm_num)
  have hTr3 : ∀ a : Fin 2, TransInv 0 (1 / 16) 0 (1 / 80) 0 (11 / 1000) (p3.transitions.get a) :=
    fun a => by
      rcases fin2_cases_ne hNe a with rfl | rfl
      · exact transInv_mono hP3.tr0 le_rfl le_rfl le_rfl le_rfl le_rfl (by norm_num)
      · exact transInv_mono hP3.tr1 le_rfl le_rfl le_rfl le_rfl le_rfl (by norm_num)
  have hML3 := smdpModelLearn_fields p3 inp3
  set learned3 := (smdpModelLearnCosted p3 inp3).val
  set trA2 : TransitionSlice 16 := p3.transitions.get a2
  have hTr3U := transitionSlice_update_bounds trA2 z2 z3 r3 0 (1 / 16) 0
    (1 / 80) 0 (11 / 1000) (hTr3 a2) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by rw [hR3Abs]; norm_num) true (fun _ => hZ2)
  dsimp only at hTr3U
  have hPred3Abs : |numerical32 (trA2.predictCosted z2).val.reward.value| ≤
      12 / 1000 := by
    have hTP := transitionSlice_predict_bounds trA2 z2 0 (1 / 16) 0 (1 / 80) 0
      (11 / 1000) (hTr3 a2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h1 := hTP.2
    have hS0 : ((List.finRange 16).map fun i =>
        numerical32 (trA2.rewardWeights.get i).value *
          numerical32 (z2.get i).value).sum = 0 :=
      list_sum16_zero_right
        (fun i => numerical32 (trA2.rewardWeights.get i).value) z2 hZ2
    rw [hS0, zero_add] at h1
    exact (plan_q_abs_le_of_sub h1 (hTr3 a2).rewB).trans (by norm_num)
  have hLTr3 : ∀ a : Fin 2,
      TransInv 0 (1 / 16) 0 (2 / 80) 0 (2 / 10) (learned3.transitions.get a) := fun a => by
      by_cases hEq : a = a2
      · rw [hEq, hML3.1]
        have h1 := hTr3U.1; simp only [↓reduceIte, hR3Abs] at h1
        exact transInv_mono h1 le_rfl le_rfl le_rfl (by norm_num) le_rfl (by norm_num)
      · rw [hML3.2.1 a hEq]
        exact transInv_mono (hTr3 a) le_rfl le_rfl le_rfl (by norm_num) le_rfl (by norm_num)
  have hLTr3A2 : 148 / 1000 ≤ s3 * numerical32 (learned3.transitions.get a2).rewardBias.value ∧
      s3 * numerical32 (learned3.transitions.get a2).rewardBias.value ≤ 18 / 100 := by
    rw [hML3.1]
    have hU := q_abs_sub_sgn hS3Or (hTr3U.2.2.1 : |numerical32 (trA2.updateCosted
      defaultPlannerStepSize z2 z3 r3).val.rewardBias.value - (numerical32 trA2.rewardBias.value +
      (1 / 100) * (numerical32 r3.value -
        numerical32 (trA2.predictCosted z2).val.reward.value))| ≤ 1 / 30000)
    rw [hR3, mul_add, mul_left_comm s3 (1 / 100), mul_sub, ← mul_assoc, q_sgn_sq hS3Or,
      one_mul] at hU
    have hRB : |s3 * numerical32 trA2.rewardBias.value| ≤ 11 / 1000 := by
      rw [q_abs_mul_sgn hS3Or]; exact (hTr3 a2).rewB
    have hPr : |s3 * numerical32 (trA2.predictCosted z2).val.reward.value| ≤ 12 / 1000 := by
      rw [q_abs_mul_sgn hS3Or]; exact hPred3Abs
    have hRB1 := abs_le.mp hRB
    have hPr1 := abs_le.mp hPr
    have hLo : 148 / 1000 ≤ s3 * numerical32 trA2.rewardBias.value +
        (1 / 100) * (16 - s3 * numerical32 (trA2.predictCosted z2).val.reward.value) -
        1 / 30000 := by
      have hSub := sub_le_sub (le_rfl : (16 : ℚ) ≤ 16) hPr1.2
      have hM := mul_le_mul_of_nonneg_left hSub (by norm_num : (0 : ℚ) ≤ 1 / 100)
      exact (by norm_num : (148 / 1000 : ℚ) ≤ -(11 / 1000) + (1 / 100) * (16 - 12 / 1000) -
        1 / 30000).trans (sub_le_sub_right (add_le_add hRB1.1 hM) _)
    have hHi : s3 * numerical32 trA2.rewardBias.value +
        (1 / 100) * (16 - s3 * numerical32 (trA2.predictCosted z2).val.reward.value) +
        1 / 30000 ≤ 18 / 100 := by
      have hSub := sub_le_sub (le_rfl : (16 : ℚ) ≤ 16) hPr1.1
      have hM := mul_le_mul_of_nonneg_left hSub (by norm_num : (0 : ℚ) ≤ 1 / 100)
      exact (add_le_add (add_le_add hRB1.2 hM) le_rfl).trans
        (by norm_num : (11 / 1000 : ℚ) + (1 / 100) * (16 - -(12 / 1000)) + 1 / 30000 ≤ 18 / 100)
    exact ⟨hLo.trans (q_lower_of_abs hU), (q_upper_of_abs hU).trans hHi⟩
  have hLTr3Oth : |numerical32 (learned3.transitions.get (otherFin2 a2)).rewardBias.value| ≤
      15 / 1000 := by
    rw [hML3.2.1 (otherFin2 a2) (otherFin2_ne a2)]
    exact (hTr3 (otherFin2 a2)).rewB.trans (by norm_num)
  have hLOpt3 : ∀ o : Fin 4, OptRewardInv (1 / 5000) (43 / 100) (1 / 5000) (181 / 100)
      (learned3.smdpOptions.get o) := by
    intro o; rw [hML3.2.2.1 o]
    change OptRewardInv _ _ _ _ (((p3.smdpOptions.get o).updateCosted .retrace
      defaultPlannerLambda defaultPlannerStepSize (optTgt2.get o) beh2
      ((v2OptionTermProbs probeCfg).get o) ((v2OptionNextPolicies probeCfg mask3 z3).get o)
      z2 z3 a2 r3).val)
    rw [v2OptionTermProbs_get o, v2OptionNextPolicies_get mask3 z3 o]
    have hO3 : OptRewardInv (1 / 10000) (13 / 1000) (1 / 12000) (7 / 5) (p3.smdpOptions.get o) :=
      optRewardInv_mono (hP3.opt o) le_rfl (by norm_num) le_rfl le_rfl
    have hU := smdpOptionModel_update_reward_inv (p3.smdpOptions.get o)
      (p3.optionsGammaAligned o) mask3 o (optTgt2.get o) beh2 z2 z3 a2 r3 16 (1 / 10000)
      (13 / 1000) (1 / 12000) (7 / 5) 0 17 hO3 (by rw [hR3Abs])
      (fun i => by rw [hZ2 i, abs_zero]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact optRewardInv_mono hU (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set realTc3 := offPolicyTraceWeight .retrace defaultPlannerLambda tgt2 beh2
  set realRho3 := realTransitionWeight .retrace tgt2 beh2
  set realTgt3 := bellmanTarget defaultPlannerGamma r3 (p3.stateValue.eval z3)
  set qRes3 := (updateRealActionValuesCosted defaultPlannerGamma defaultPlannerStepSize realTc3
    p3.actionValues p3.actionValueTraces z2 a2 realTgt3).val
  set vRes3 := (updateRealStateValueCosted defaultPlannerGamma defaultPlannerStepSize realTc3
    realRho3 p3.stateValue p3.stateValueTrace z2 realTgt3).val
  have hTcB3 : 0 ≤ numerical32 realTc3.value ∧ numerical32 realTc3.value ≤ 801 / 1000 :=
    retraceWeight_default_bounds tgt2 beh2
  have hVN3 : numerical32 (p3.stateValue.eval z3).value = numerical32 p3.stateValue.bias.value :=
    linearHead_eval16_zeroWeights p3.stateValue z3 hP3.vZW
  have hRT3A := bellmanTarget_approx r3 (p3.stateValue.eval z3)
    (by rw [hR3Abs]; norm_num) (by rw [hVN3]; exact hVB3.trans (by norm_num))
  have hRT3Diff : |numerical32 realTgt3.value - s3 * 16| ≤ 17 / 1000 := by
    rw [hR3, hVN3] at hRT3A
    have hId : numerical32 realTgt3.value - s3 * 16 =
        (numerical32 realTgt3.value -
          (s3 * 16 + (127 / 128) * numerical32 p3.stateValue.bias.value)) +
        (127 / 128) * numerical32 p3.stateValue.bias.value := by
      rw [sub_add_eq_sub_sub, sub_add_cancel]
    rw [hId]
    have h127 : |(127 / 128 : ℚ) * numerical32 p3.stateValue.bias.value| ≤
        (127 / 128) * (16 / 1000) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 127 / 128)]
      exact mul_le_mul_of_nonneg_left hVB3 (by norm_num)
    exact (abs_add_le _ _).trans ((add_le_add hRT3A h127).trans (by norm_num))
  have hRT3Abs : |numerical32 realTgt3.value| ≤ 1602 / 100 := by
    have hS316 : |s3 * 16| ≤ 16 := by rw [q_abs_mul_sgn hS3Or]; norm_num
    exact (plan_q_abs_le_of_sub hRT3Diff hS316).trans (by norm_num)
  have hQTB3A : ∀ a : Fin 2, |numerical32 (p3.actionValueTraces.get a).bias.value| ≤ 1 := by
    intro a
    rcases fin2_cases_ne hNe a with rfl | rfl
    · exact (plan_q_abs_le_of_sub hP3.qTB0 (by norm_num : |(127 / 128 : ℚ) * (4 / 5)| ≤
        795 / 1000)).trans (by norm_num)
    · rw [hP3.qTB1]; norm_num
  have hQU3 := updateRealActionValues_bounds realTc3 p3.actionValues p3.actionValueTraces z2 a2
    realTgt3 0 1 0 1 (1602 / 100)
    (fun a => headZeroWeights_abs_zero (hP3.qZW a)) (fun a => (hQB3 a).trans (by norm_num))
    (fun a => traceZeroWeights_abs_zero (hP3.qTZ a)) hQTB3A hRT3Abs
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hVU3 := updateRealStateValue_bounds realTc3 realRho3 p3.stateValue p3.stateValueTrace z2
    realTgt3 0 1 0 (9 / 5 + 1 / 1000) (1602 / 100) hTcB3.2
    (headZeroWeights_abs_zero hP3.vZW) (hVB3.trans (by norm_num))
    (traceZeroWeights_abs_zero hP3.vTZ) hP3.vTBLo hP3.vTBHi (by norm_num) hRT3Abs
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hQU3 hVU3
  have hQPred3 : numerical32 ((p3.actionValues.get a2).eval z2).value =
      numerical32 (p3.actionValues.get a2).bias.value := hQU3.2.2.2.2.2.2.2.2.2 (hP3.qZW a2)
  have hVPred3 : numerical32 (p3.stateValue.eval z2).value = numerical32 p3.stateValue.bias.value :=
    hVU3.2.2.2.2.2.2.2 hP3.vZW
  set deltaQ3 := numerical32 realTgt3.value - numerical32 (p3.actionValues.get a2).bias.value
  have hDQ3 : |deltaQ3 - s3 * 16| ≤ 30 / 1000 := by
    have hId : deltaQ3 - s3 * 16 =
        (numerical32 realTgt3.value - s3 * 16) -
          numerical32 (p3.actionValues.get a2).bias.value := sub_right_comm _ _ _
    rw [hId]
    exact (abs_sub _ _).trans ((add_le_add hRT3Diff (hQB3 a2)).trans (by norm_num))
  have hE3Bounds : ∀ a : Fin 2,
      7935 / 10000 ≤ numerical32 (p3.actionValueTraces.get a).bias.value ∧
      numerical32 (p3.actionValueTraces.get a).bias.value ≤ 1 := fun a => by
    rcases fin2_cases_ne hNe a with rfl | rfl
    · exact ⟨(by norm_num : (7935 / 10000 : ℚ) ≤ (127 / 128) * (4 / 5) - 1 / 5000).trans
        (q_lower_of_abs hP3.qTB0),
        (q_upper_of_abs hP3.qTB0).trans (by norm_num)⟩
    · rw [hP3.qTB1]; exact ⟨by norm_num, le_rfl⟩
  have hGTc3 : 0 ≤ (127 / 128) * numerical32 realTc3.value ∧
      (127 / 128) * numerical32 realTc3.value ≤ 795 / 1000 :=
    ⟨mul_nonneg (by norm_num) hTcB3.1,
     (mul_le_mul_of_nonneg_left hTcB3.2 (by norm_num)).trans (by norm_num)⟩
  have hQUB3 : ∀ a : Fin 2, |numerical32 (qRes3.2.get a).bias.value -
      ((127 / 128) * numerical32 realTc3.value *
        numerical32 (p3.actionValueTraces.get a).bias.value +
        if a = a2 then 1 else 0)| ≤ 1 / 50000 := hQU3.1
  have hQTB3A2 : 9999 / 10000 ≤ numerical32 (qRes3.2.get a2).bias.value ∧
      numerical32 (qRes3.2.get a2).bias.value ≤ 180 / 100 := by
    have h1 := hQUB3 a2; simp only [↓reduceIte] at h1
    have hE := hE3Bounds a2
    have hENN : 0 ≤ numerical32 (p3.actionValueTraces.get a2).bias.value :=
      (by norm_num : (0 : ℚ) ≤ 7935 / 10000).trans hE.1
    have hLo : 0 ≤ (127 / 128) * numerical32 realTc3.value *
        numerical32 (p3.actionValueTraces.get a2).bias.value :=
      mul_nonneg hGTc3.1 hENN
    have hHi : (127 / 128) * numerical32 realTc3.value *
        numerical32 (p3.actionValueTraces.get a2).bias.value ≤ (795 / 1000) * 1 :=
      mul_le_mul hGTc3.2 hE.2 hENN (by norm_num)
    exact ⟨((by norm_num : (9999 / 10000 : ℚ) ≤ 0 + 1 - 1 / 50000).trans
        (sub_le_sub_right (add_le_add hLo le_rfl) _)).trans (q_lower_of_abs h1),
      (q_upper_of_abs h1).trans
        ((add_le_add (add_le_add hHi le_rfl) le_rfl).trans (by norm_num))⟩
  have hQTB3Oth : -(1 / 1000) ≤ numerical32 (qRes3.2.get (otherFin2 a2)).bias.value ∧
      numerical32 (qRes3.2.get (otherFin2 a2)).bias.value ≤ 80 / 100 := by
    have hNeO : otherFin2 a2 ≠ a2 := otherFin2_ne a2
    have h1 := hQUB3 (otherFin2 a2); simp only [hNeO, ↓reduceIte, add_zero] at h1
    have hE := hE3Bounds (otherFin2 a2)
    have hENN : 0 ≤ numerical32 (p3.actionValueTraces.get (otherFin2 a2)).bias.value :=
      (by norm_num : (0 : ℚ) ≤ 7935 / 10000).trans hE.1
    have hLo : 0 ≤ (127 / 128) * numerical32 realTc3.value *
        numerical32 (p3.actionValueTraces.get (otherFin2 a2)).bias.value :=
      mul_nonneg hGTc3.1 hENN
    have hHi : (127 / 128) * numerical32 realTc3.value *
        numerical32 (p3.actionValueTraces.get (otherFin2 a2)).bias.value ≤ (795 / 1000) * 1 :=
      mul_le_mul hGTc3.2 hE.2 hENN (by norm_num)
    exact ⟨((by norm_num : -(1 / 1000 : ℚ) ≤ 0 - 1 / 50000).trans
        (sub_le_sub_right hLo _)).trans (q_lower_of_abs h1),
      (q_upper_of_abs h1).trans ((add_le_add hHi le_rfl).trans (by norm_num))⟩
  have hQTB3Diff : 835 / 1000 ≤ numerical32 (qRes3.2.get a2).bias.value -
        numerical32 (qRes3.2.get (otherFin2 a2)).bias.value ∧
      numerical32 (qRes3.2.get a2).bias.value -
        numerical32 (qRes3.2.get (otherFin2 a2)).bias.value ≤ 117 / 100 := by
    have hNeO : otherFin2 a2 ≠ a2 := otherFin2_ne a2
    have h1 := hQUB3 a2; simp only [↓reduceIte] at h1
    have h2 := hQUB3 (otherFin2 a2); simp only [hNeO, ↓reduceIte, add_zero] at h2
    have hEa := hE3Bounds a2; have hEo := hE3Bounds (otherFin2 a2)
    have hDiffAbs : |numerical32 (p3.actionValueTraces.get a2).bias.value -
        numerical32 (p3.actionValueTraces.get (otherFin2 a2)).bias.value| ≤ 2065 / 10000 :=
      abs_le.mpr ⟨(by norm_num : -(2065 / 10000 : ℚ) ≤ 7935 / 10000 - 1).trans
          (sub_le_sub hEa.1 hEo.2),
        (sub_le_sub hEa.2 hEo.1).trans (by norm_num)⟩
    have hPAbs : |(127 / 128) * numerical32 realTc3.value *
        (numerical32 (p3.actionValueTraces.get a2).bias.value -
          numerical32 (p3.actionValueTraces.get (otherFin2 a2)).bias.value)| ≤
        (795 / 1000) * (2065 / 10000) := by
      rw [abs_mul, abs_of_nonneg hGTc3.1]
      exact mul_le_mul hGTc3.2 hDiffAbs (abs_nonneg _) (by norm_num)
    have hPA := abs_le.mp hPAbs
    set g := (127 / 128) * numerical32 realTc3.value
    set p1 := g * numerical32 (p3.actionValueTraces.get a2).bias.value + 1
    set p2 := g * numerical32 (p3.actionValueTraces.get (otherFin2 a2)).bias.value
    have hPSub : p1 - p2 = g * (numerical32 (p3.actionValueTraces.get a2).bias.value -
        numerical32 (p3.actionValueTraces.get (otherFin2 a2)).bias.value) + 1 := by
      dsimp only [p1, p2]; rw [add_sub_right_comm, ← mul_sub]
    have hLo1 := sub_le_sub (q_lower_of_abs h1) (q_upper_of_abs h2)
    have hLoEq : p1 - 1 / 50000 - (p2 + 1 / 50000) = (p1 - p2) - (1 / 50000 + 1 / 50000) := by
      rw [sub_add_eq_sub_sub, sub_right_comm _ (1 / 50000) p2, sub_sub]
    rw [hLoEq, hPSub] at hLo1
    have hHi1 := sub_le_sub (q_upper_of_abs h1) (q_lower_of_abs h2)
    have hHiEq : p1 + 1 / 50000 - (p2 - 1 / 50000) = (p1 - p2) + (1 / 50000 + 1 / 50000) := by
      rw [sub_sub_eq_add_sub, add_assoc p1, add_sub_right_comm p1]
    rw [hHiEq, hPSub] at hHi1
    exact ⟨((by norm_num : (835 / 1000 : ℚ) ≤ -((795 / 1000) * (2065 / 10000)) + 1 -
          (1 / 50000 + 1 / 50000)).trans
        (sub_le_sub_right (add_le_add hPA.1 le_rfl) _)).trans hLo1,
      hHi1.trans ((add_le_add (add_le_add hPA.2 le_rfl) le_rfl).trans (by norm_num))⟩
  have hQ3Main : s3 * numerical32 (qRes3.1.get a2).bias.value ≤ 302 / 1000 ∧
      -(15 / 1000) ≤ s3 * numerical32 (qRes3.1.get a2).bias.value ∧
      s3 * numerical32 (qRes3.1.get (otherFin2 a2)).bias.value ≤ 142 / 1000 ∧
      -(15 / 1000) ≤ s3 * numerical32 (qRes3.1.get (otherFin2 a2)).bias.value ∧
      107 / 1000 ≤ s3 * (numerical32 (qRes3.1.get a2).bias.value -
        numerical32 (qRes3.1.get (otherFin2 a2)).bias.value) := by
    have hU1 : |numerical32 (qRes3.1.get a2).bias.value -
        (numerical32 (p3.actionValues.get a2).bias.value +
          (1 / 100) * deltaQ3 * numerical32 (qRes3.2.get a2).bias.value)| ≤ 1 / 30000 := by
      have h1 : |numerical32 (qRes3.1.get a2).bias.value -
          (numerical32 (p3.actionValues.get a2).bias.value +
            (1 / 100) * (numerical32 realTgt3.value -
              numerical32 ((p3.actionValues.get a2).eval z2).value) *
              numerical32 (qRes3.2.get a2).bias.value)| ≤ 1 / 30000 := hQU3.2.2.2.2.2.1 a2
      rw [hQPred3] at h1; exact h1
    have hU2 : |numerical32 (qRes3.1.get (otherFin2 a2)).bias.value -
        (numerical32 (p3.actionValues.get (otherFin2 a2)).bias.value +
          (1 / 100) * deltaQ3 *
            numerical32 (qRes3.2.get (otherFin2 a2)).bias.value)| ≤ 1 / 30000 := by
      have h1 : |numerical32 (qRes3.1.get (otherFin2 a2)).bias.value -
          (numerical32 (p3.actionValues.get (otherFin2 a2)).bias.value +
            (1 / 100) * (numerical32 realTgt3.value -
              numerical32 ((p3.actionValues.get a2).eval z2).value) *
              numerical32 (qRes3.2.get (otherFin2 a2)).bias.value)| ≤ 1 / 30000 :=
        hQU3.2.2.2.2.2.1 (otherFin2 a2)
      rw [hQPred3] at h1; exact h1
    have hS3U1 := q_abs_sub_sgn hS3Or hU1
    rw [mul_add, mul_assoc (1 / 100 : ℚ), mul_left_comm s3 (1 / 100), ← mul_assoc s3] at hS3U1
    have hS3U2 := q_abs_sub_sgn hS3Or hU2
    rw [mul_add, mul_assoc (1 / 100 : ℚ), mul_left_comm s3 (1 / 100), ← mul_assoc s3] at hS3U2
    have hB1 := abs_le.mp (show |s3 * numerical32 (p3.actionValues.get a2).bias.value| ≤
        13 / 1000 by rw [q_abs_mul_sgn hS3Or]; exact hQB3 a2)
    have hB2 := abs_le.mp
      (show |s3 * numerical32 (p3.actionValues.get (otherFin2 a2)).bias.value| ≤
        13 / 1000 by rw [q_abs_mul_sgn hS3Or]; exact hQB3 (otherFin2 a2))
    have hS3D : 1597 / 100 ≤ s3 * deltaQ3 ∧ s3 * deltaQ3 ≤ 1603 / 100 := by
      have h1 := q_abs_sub_sgn hS3Or hDQ3
      rw [← mul_assoc, q_sgn_sq hS3Or, one_mul] at h1
      exact ⟨(by norm_num : (1597 / 100 : ℚ) ≤ 16 - 30 / 1000).trans (q_lower_of_abs h1),
        (q_upper_of_abs h1).trans (by norm_num)⟩
    have hP1Hi : (s3 * deltaQ3) * numerical32 (qRes3.2.get a2).bias.value ≤
        (1603 / 100) * (180 / 100) :=
      mul_le_mul hS3D.2 hQTB3A2.2 ((by norm_num : (0 : ℚ) ≤ 9999 / 10000).trans hQTB3A2.1)
        (by norm_num)
    have hP1Lo : (1597 / 100) * (9999 / 10000) ≤
        (s3 * deltaQ3) * numerical32 (qRes3.2.get a2).bias.value :=
      mul_le_mul hS3D.1 hQTB3A2.1 (by norm_num)
        ((by norm_num : (0 : ℚ) ≤ 1597 / 100).trans hS3D.1)
    have hP2Hi : (s3 * deltaQ3) * numerical32 (qRes3.2.get (otherFin2 a2)).bias.value ≤
        (1603 / 100) * (80 / 100) :=
      q_mul_bounds_pos_hi (by norm_num) hS3D.1 hS3D.2 hQTB3Oth.2 (by norm_num)
    have hP2Lo : -((1603 / 100) * (1 / 1000)) ≤
        (s3 * deltaQ3) * numerical32 (qRes3.2.get (otherFin2 a2)).bias.value :=
      q_mul_bounds_pos_lo_neg (by norm_num) hS3D.1 hS3D.2 hQTB3Oth.1 (by norm_num)
    have hPDiff : (1597 / 100) * (835 / 1000) ≤
        (s3 * deltaQ3) * (numerical32 (qRes3.2.get a2).bias.value -
          numerical32 (qRes3.2.get (otherFin2 a2)).bias.value) :=
      mul_le_mul hS3D.1 hQTB3Diff.1 (by norm_num)
        ((by norm_num : (0 : ℚ) ≤ 1597 / 100).trans hS3D.1)
    have hG1 : s3 * numerical32 (qRes3.1.get a2).bias.value ≤ 302 / 1000 :=
      (q_upper_of_abs hS3U1).trans
        ((add_le_add (add_le_add hB1.2
          (mul_le_mul_of_nonneg_left hP1Hi (by norm_num))) le_rfl).trans (by norm_num))
    have hG2 : -(15 / 1000) ≤ s3 * numerical32 (qRes3.1.get a2).bias.value :=
      ((by norm_num : -(15 / 1000 : ℚ) ≤ -(13 / 1000) +
          (1 / 100) * ((1597 / 100) * (9999 / 10000)) - 1 / 30000).trans
        (sub_le_sub_right (add_le_add hB1.1
          (mul_le_mul_of_nonneg_left hP1Lo (by norm_num))) _)).trans (q_lower_of_abs hS3U1)
    have hG3 : s3 * numerical32 (qRes3.1.get (otherFin2 a2)).bias.value ≤ 142 / 1000 :=
      (q_upper_of_abs hS3U2).trans
        ((add_le_add (add_le_add hB2.2
          (mul_le_mul_of_nonneg_left hP2Hi (by norm_num))) le_rfl).trans (by norm_num))
    have hG4 : -(15 / 1000) ≤ s3 * numerical32 (qRes3.1.get (otherFin2 a2)).bias.value :=
      ((by norm_num : -(15 / 1000 : ℚ) ≤ -(13 / 1000) +
          (1 / 100) * -((1603 / 100) * (1 / 1000)) - 1 / 30000).trans
        (sub_le_sub_right (add_le_add hB2.1
          (mul_le_mul_of_nonneg_left hP2Lo (by norm_num))) _)).trans (q_lower_of_abs hS3U2)
    have hG5 : 107 / 1000 ≤ s3 * (numerical32 (qRes3.1.get a2).bias.value -
        numerical32 (qRes3.1.get (otherFin2 a2)).bias.value) := by
      rw [mul_sub]
      have hSub := sub_le_sub (q_lower_of_abs hS3U1) (q_upper_of_abs hS3U2)
      set b1 := s3 * numerical32 (p3.actionValues.get a2).bias.value
      set b2 := s3 * numerical32 (p3.actionValues.get (otherFin2 a2)).bias.value
      set t1 := (1 / 100) * ((s3 * deltaQ3) * numerical32 (qRes3.2.get a2).bias.value)
      set t2 := (1 / 100) *
          ((s3 * deltaQ3) * numerical32 (qRes3.2.get (otherFin2 a2)).bias.value)
      have hEq : b1 + t1 - 1 / 30000 - (b2 + t2 + 1 / 30000) =
          (b1 - b2) + (t1 - t2) - (1 / 30000 + 1 / 30000) := by
        rw [sub_add_eq_sub_sub, sub_right_comm _ (1 / 30000), sub_sub, add_sub_add_comm]
      rw [hEq] at hSub
      have hTSub : (1 / 100) * ((1597 / 100) * (835 / 1000)) ≤ t1 - t2 := by
        dsimp only [t1, t2]; rw [← mul_sub, ← mul_sub]
        exact mul_le_mul_of_nonneg_left hPDiff (by norm_num)
      exact ((by norm_num : (107 / 1000 : ℚ) ≤ (-(13 / 1000) - 13 / 1000) +
          (1 / 100) * ((1597 / 100) * (835 / 1000)) - (1 / 30000 + 1 / 30000)).trans
        (sub_le_sub_right (add_le_add (sub_le_sub hB1.1 hB2.2) hTSub) _)).trans hSub
    exact ⟨hG1, hG2, hG3, hG4, hG5⟩
  have hV3Main : |numerical32 vRes3.1.bias.value| ≤ 409 / 1000 ∧
      -(17 / 1000) ≤ s3 * numerical32 vRes3.1.bias.value := by
    have hA : |numerical32 vRes3.1.bias.value - (numerical32 p3.stateValue.bias.value +
        (1 / 100) * (numerical32 realTgt3.value - numerical32 p3.stateValue.bias.value) *
          numerical32 vRes3.2.bias.value)| ≤ 1 / 30000 := by
      have h1 : |numerical32 vRes3.1.bias.value - (numerical32 p3.stateValue.bias.value +
          (1 / 100) * (numerical32 realTgt3.value - numerical32 (p3.stateValue.eval z2).value) *
            numerical32 vRes3.2.bias.value)| ≤ 1 / 30000 := hVU3.2.2.2.1
      rw [hVPred3] at h1; exact h1
    have hS3A := q_abs_sub_sgn hS3Or hA
    rw [mul_add, mul_assoc (1 / 100 : ℚ), mul_left_comm s3 (1 / 100), ← mul_assoc s3] at hS3A
    have hV := abs_le.mp (show |s3 * numerical32 p3.stateValue.bias.value| ≤ 16 / 1000 by
      rw [q_abs_mul_sgn hS3Or]; exact hVB3)
    have hTL : -(1 / 1000) ≤ numerical32 vRes3.2.bias.value := hVU3.1.1
    have hTH : numerical32 vRes3.2.bias.value ≤ 2441 / 1000 := hVU3.1.2.trans (by norm_num)
    set dv := numerical32 realTgt3.value - numerical32 p3.stateValue.bias.value
    have hS3DV : 1596 / 100 ≤ s3 * dv ∧ s3 * dv ≤ 1604 / 100 := by
      have hDV : |dv - s3 * 16| ≤ 33 / 1000 := by
        have hId : dv - s3 * 16 =
            (numerical32 realTgt3.value - s3 * 16) - numerical32 p3.stateValue.bias.value :=
          sub_right_comm _ _ _
        rw [hId]
        exact (abs_sub _ _).trans ((add_le_add hRT3Diff hVB3).trans (by norm_num))
      have h1 := q_abs_sub_sgn hS3Or hDV
      rw [← mul_assoc, q_sgn_sq hS3Or, one_mul] at h1
      exact ⟨(by norm_num : (1596 / 100 : ℚ) ≤ 16 - 33 / 1000).trans (q_lower_of_abs h1),
        (q_upper_of_abs h1).trans (by norm_num)⟩
    have hPVLo : -((1604 / 100) * (1 / 1000)) ≤ (s3 * dv) * numerical32 vRes3.2.bias.value :=
      q_mul_bounds_pos_lo_neg (by norm_num) hS3DV.1 hS3DV.2 hTL (by norm_num)
    have hPVHi : (s3 * dv) * numerical32 vRes3.2.bias.value ≤ (1604 / 100) * (2441 / 1000) :=
      q_mul_bounds_pos_hi (by norm_num) hS3DV.1 hS3DV.2 hTH (by norm_num)
    have hVLo : -(17 / 1000) ≤ s3 * numerical32 vRes3.1.bias.value :=
      ((by norm_num : -(17 / 1000 : ℚ) ≤ -(16 / 1000) +
          (1 / 100) * -((1604 / 100) * (1 / 1000)) - 1 / 30000).trans
        (sub_le_sub_right (add_le_add hV.1
          (mul_le_mul_of_nonneg_left hPVLo (by norm_num))) _)).trans (q_lower_of_abs hS3A)
    have hVHi : s3 * numerical32 vRes3.1.bias.value ≤ 409 / 1000 :=
      (q_upper_of_abs hS3A).trans
        ((add_le_add (add_le_add hV.2
          (mul_le_mul_of_nonneg_left hPVHi (by norm_num))) le_rfl).trans (by norm_num))
    exact ⟨q_abs_of_sgn_bounds hS3Or hVLo hVHi (by norm_num) le_rfl, hVLo⟩
  have hPush3 := querySet_push_eq p3.queries probeCfg.plannerConfig.queryCapacityPos ⟨z2, a2⟩
    (by rw [hP3.pop]; decide)
  set al3 : SmdpPlannerState probeCfg.plannerConfig :=
    { learned3 with
      queries := learned3.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z2, a2⟩
      stateValue := vRes3.1
      stateValueTrace := vRes3.2
      actionValues := qRes3.1
      actionValueTraces := qRes3.2 }
  have hAL3Q : al3.queries =
      p3.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z2, a2⟩ :=
    congrArg (fun qs => qs.push probeCfg.plannerConfig.queryCapacityPos ⟨z2, a2⟩) hML3.2.2.2.1
  have hAL3Pop : al3.queries.populatedCount = 4 :=
    (congrArg QuerySet.populatedCount hAL3Q).trans (hPush3.1.trans (by rw [hP3.pop]))
  have hAL3Ent :
      ∀ k : Fin 16, k.val < 4 → ZeroLatentVec (al3.queries.entries.get k).latent := by
    intro k hk
    have hC : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 := by omega
    rcases hC with h0 | h1 | h2 | h3
    · have hE : al3.queries.entries.get k = ⟨z0, a0⟩ :=
        (congrArg (fun qs => qs.entries.get k) hAL3Q).trans
          ((hPush3.2.2.2.2 k (by rw [hP3.pop]; omega)).trans
            ((congrArg (fun idx => p3.queries.entries.get idx) (Fin.ext h0)).trans hP3.e0))
      rw [hE]; exact hZ0
    · have hE : al3.queries.entries.get k = ⟨z0, a0⟩ :=
        (congrArg (fun qs => qs.entries.get k) hAL3Q).trans
          ((hPush3.2.2.2.2 k (by rw [hP3.pop]; omega)).trans
            ((congrArg (fun idx => p3.queries.entries.get idx) (Fin.ext h1)).trans hP3.e1))
      rw [hE]; exact hZ0
    · have hE : al3.queries.entries.get k = ⟨z1, a1⟩ :=
        (congrArg (fun qs => qs.entries.get k) hAL3Q).trans
          ((hPush3.2.2.2.2 k (by rw [hP3.pop]; omega)).trans
            ((congrArg (fun idx => p3.queries.entries.get idx) (Fin.ext h2)).trans hP3.e2))
      rw [hE]; exact hZ1
    · have hK3 : k.val = p3.queries.populatedCount := by have hP := hP3.pop; omega
      have hE : al3.queries.entries.get k = ⟨z2, a2⟩ :=
        (congrArg (fun qs => qs.entries.get k) hAL3Q).trans
          ((congrArg (fun idx => (p3.queries.push probeCfg.plannerConfig.queryCapacityPos
            ⟨z2, a2⟩).entries.get idx) (Fin.ext hK3)).trans hPush3.2.2.2.1)
      rw [hE]; exact hZ2
  have hQTZ3 : ∀ a : Fin 2, TraceZeroWeights (qRes3.2.get a) := fun a i =>
    hQU3.2.2.2.1 a i (hP3.qTZ a i) (Or.inr (hZ2 i))
  have hVTZ3 : TraceZeroWeights vRes3.2 := fun i => hVU3.2.2.1 i (hP3.vTZ i) (hZ2 i)
  have hInv30 : RegimeInv a2 s3 4 (2 / 80) (148 / 1000) (1 / 5000) (43 / 100) (1 / 5000)
      (181 / 100) (409 / 1000) (17 / 1000) (302 / 1000) (15 / 1000) (107 / 1000) (245 / 100)
      (180 / 100) (117 / 100) al3 :=
    ⟨hAL3Pop, hAL3Ent, hLTr3, hLTr3A2.1, hLTr3A2.2, hLTr3Oth, hLOpt3,
     fun i => (hVU3.2.2.2.2.2.1 i (hVTZ3 i)).trans (hP3.vZW i), hVTZ3,
     hV3Main.1, hV3Main.2, hVU3.1.1,
     hVU3.1.2.trans (by norm_num),
     fun a i => (hQU3.2.2.2.2.2.2.2.1 a i (hQTZ3 a i)).trans (hP3.qZW a i), hQTZ3,
     hQ3Main.1, hQ3Main.2.1, hQ3Main.2.2.1.trans (by norm_num), hQ3Main.2.2.2.1, hQ3Main.2.2.2.2,
     fun a => by rcases fin2_eq_or_eq_other a2 a with rfl | rfl
                 · exact (by norm_num : -(1 / 1000 : ℚ) ≤ 9999 / 10000).trans hQTB3A2.1
                 · exact hQTB3Oth.1,
     fun a => by rcases fin2_eq_or_eq_other a2 a with rfl | rfl
                 · exact hQTB3A2.2
                 · exact hQTB3Oth.2.trans (by norm_num),
     abs_le.mpr ⟨(by norm_num : -(117 / 100 : ℚ) ≤ 835 / 1000).trans hQTB3Diff.1,
       hQTB3Diff.2⟩⟩
  have hp4Eq : p4 = (runSmdpBackupsCosted 4 al3 (v2OptionPolicy probeCfg mask3)).val.1 := by
    have hF := smdpLearnAndPlan_fields p3 (v2OptionPolicy probeCfg mask3) inp3
    dsimp only at hF
    rw [hML3.2.2.2.2.1, hML3.2.2.2.2.2.1, hML3.2.2.2.2.2.2.1, hML3.2.2.2.2.2.2.2.1] at hF
    exact hF
  rw [hp4Eq]
  exact regime_t3_backups al3 mask3 a2 s3 hS3Or hInv30

private theorem regime_t4_step
    (p4 : SmdpPlannerState probeCfg.plannerConfig)
    (a2 a3 : Fin 2) (s3 : ℚ) (hS3Or : s3 = 1 ∨ s3 = -1)
    (z3 z4 : LatentVec 16) (hZ3 : ZeroLatentVec z3)
    (mask4 : ActionMask probeCfg.maxActions) (r4 : ModelReward) (hR4 : numerical32 r4.value = 0)
    (beh3 tgt3 : UnitProb) (optTgt3 : Vector UnitProb 4) (ext3 : Vector LatentScalar 4)
    (trEv3 : TrackEvent probeCfg.plannerConfig.model.optionCount)
    (hInv4 : RegimeInv a2 s3 4 (2 / 80) (148 / 1000) (1 / 5000) (43 / 100) (1 / 5000)
      (181 / 100) (429 / 1000) (53 / 1000) (328 / 1000) (19 / 1000) (88 / 1000) (245 / 100)
      (180 / 100) (117 / 100) p4) :
    let inp4 : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨z3, a3, r4, z4, beh3, tgt3, optTgt3, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask4 z4, Vector.replicate 4 tgt3, ext3, trEv3⟩
    RegimeInv a2 s3 5 (3 / 80) (146 / 1000) (3 / 10000) (47 / 100) (1 / 4000)
      (212 / 100) (450 / 1000) (92 / 1000) (365 / 1000) (35 / 1000) (59 / 1000) (297 / 100)
      (245 / 100) (194 / 100)
      (smdpLearnAndPlanCosted p4 (v2OptionPolicy probeCfg mask4) inp4).val.1 := by
  intro inp4
  have hStep4 := regime_zeroReward_step p4 a2 a3 s3 hS3Or z3 z4 hZ3 mask4 r4 hR4 beh3 tgt3
    optTgt3 ext3 trEv3 4 (by decide)
    (2 / 80) (148 / 1000) (1 / 5000) (43 / 100) (1 / 5000) (181 / 100)
    (429 / 1000) (53 / 1000) (328 / 1000) (19 / 1000) (88 / 1000) (245 / 100) (180 / 100)
    (117 / 100)
    (3 / 80) (146 / 1000) (3 / 10000) (47 / 100) (1 / 4000) (212 / 100)
    (430 / 1000) (54 / 1000) (339 / 1000) (30 / 1000) (79 / 1000) (297 / 100) (245 / 100)
    (194 / 100)
    (48 / 100) (5 / 1000) (95 / 10000) (65 / 10000) (12 / 10000) (5 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hInv4
  exact regimeInv_mono hStep4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem regime_t5_step
    (p5 : SmdpPlannerState probeCfg.plannerConfig)
    (a2 a4 : Fin 2) (s3 : ℚ) (hS3Or : s3 = 1 ∨ s3 = -1)
    (z4 z5 : LatentVec 16) (hZ4 : ZeroLatentVec z4)
    (mask5 : ActionMask probeCfg.maxActions) (r5 : ModelReward) (hR5 : numerical32 r5.value = 0)
    (beh4 tgt4 : UnitProb) (optTgt4 : Vector UnitProb 4) (ext4 : Vector LatentScalar 4)
    (trEv4 : TrackEvent probeCfg.plannerConfig.model.optionCount)
    (hInv5 : RegimeInv a2 s3 5 (3 / 80) (146 / 1000) (3 / 10000) (47 / 100) (1 / 4000)
      (212 / 100) (450 / 1000) (92 / 1000) (365 / 1000) (35 / 1000) (59 / 1000) (297 / 100)
      (245 / 100) (194 / 100) p5) :
    let inp5 : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨z4, a4, r5, z5, beh4, tgt4, optTgt4, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask5 z5, Vector.replicate 4 tgt4, ext4, trEv4⟩
    RegimeInv a2 s3 6 (4 / 80) (144 / 1000) (4 / 10000) (51 / 100) (1 / 4000)
      (235 / 100) (475 / 1000) (135 / 1000) (41 / 100) (56 / 1000) (24 / 1000) (34 / 10)
      (3) (26 / 10)
      (smdpLearnAndPlanCosted p5 (v2OptionPolicy probeCfg mask5) inp5).val.1 := by
  intro inp5
  have hStep5 := regime_zeroReward_step p5 a2 a4 s3 hS3Or z4 z5 hZ4 mask5 r5 hR5 beh4 tgt4
    optTgt4 ext4 trEv4 5 (by decide)
    (3 / 80) (146 / 1000) (3 / 10000) (47 / 100) (1 / 4000) (212 / 100)
    (450 / 1000) (92 / 1000) (365 / 1000) (35 / 1000) (59 / 1000) (297 / 100) (245 / 100)
    (194 / 100)
    (4 / 80) (144 / 1000) (4 / 10000) (51 / 100) (1 / 4000) (235 / 100)
    (451 / 1000) (93 / 1000) (380 / 1000) (50 / 1000) (465 / 10000) (34 / 10) 3 (26 / 10)
    (52 / 100) (6 / 1000) (105 / 10000) (7 / 1000) (15 / 10000) (55 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hInv5
  exact regimeInv_mono hStep5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem regime_t6_gap
    (p6 : SmdpPlannerState probeCfg.plannerConfig)
    (a2 t2 : Fin 2) (z6 : LatentVec 16) (s3 : ℚ)
    (hS3 : (a2 = t2 ∧ s3 = 1) ∨ (a2 ≠ t2 ∧ s3 = -1))
    (hP6Inv : RegimeInv a2 s3 6 (4 / 80) (144 / 1000) (4 / 10000) (51 / 100) (1 / 4000)
      (235 / 100) (475 / 1000) (135 / 1000) (41 / 100) (56 / 1000) (24 / 1000) (34 / 10)
      (3) (26 / 10) p6) :
    (24 / 1000 : ℚ) ≤ numerical32 ((p6.actionValues.get t2).eval z6).value -
      numerical32 ((p6.actionValues.get (otherFin2 t2)).eval z6).value ∧
    (∀ a : Fin 2, |numerical32 ((p6.actionValues.get a).eval z6).value| ≤ 2) := by
  have hS3Or : s3 = 1 ∨ s3 = -1 := by
    rcases hS3 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [left; right] <;> rfl
  have hEv : ∀ a : Fin 2, numerical32 ((p6.actionValues.get a).eval z6).value =
      numerical32 (p6.actionValues.get a).bias.value :=
    fun a => linearHead_eval16_zeroWeights (p6.actionValues.get a) z6 (hP6Inv.qZW a)
  refine ⟨?_, ?_⟩
  · rw [hEv t2, hEv (otherFin2 t2)]
    rcases hS3 with ⟨rfl, rfl⟩ | ⟨hNe2, rfl⟩
    · have h1 := hP6Inv.gapH; rwa [one_mul] at h1
    · have hEqO : a2 = otherFin2 t2 := by
        rcases fin2_eq_or_eq_other t2 a2 with h | h
        · exact False.elim (hNe2 h)
        · exact h
      have h1 := hP6Inv.gapH
      rw [hEqO, otherFin2_other, neg_one_mul, neg_sub] at h1
      exact h1
  · intro a; rw [hEv a]
    rcases fin2_eq_or_eq_other a2 a with rfl | rfl
    · exact q_abs_of_sgn_bounds hS3Or hP6Inv.qA2Lo hP6Inv.qA2Hi (by norm_num) (by norm_num)
    · exact q_abs_of_sgn_bounds hS3Or hP6Inv.qOthLo hP6Inv.qOthHi (by norm_num) (by norm_num)

theorem planner_t3_to_t6_regimeShift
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
    (hR4 : numerical32 r4.value = 0) (hR5 : numerical32 r5.value = 0)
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
    (24 / 1000 : ℚ) ≤ numerical32 ((p6.actionValues.get t2).eval z6).value -
      numerical32 ((p6.actionValues.get (otherFin2 t2)).eval z6).value ∧
    (∀ a : Fin 2, |numerical32 ((p6.actionValues.get a).eval z6).value| ≤ 2) := by
  intro inp3 p4 inp4 p5 inp5 p6
  have hS3Or : s3 = 1 ∨ s3 = -1 := by
    rcases hS3 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [left; right] <;> rfl
  have hInv4 := regime_t3_step p3 a0 a1 a2 hNe z0 z1 z2 z3 hZ0 hZ1 hZ2 s1 s3 hS1 hS3Or hP3
    mask3 r3 hR3 beh2 tgt2 optTgt2 ext2 trEv2
  have hInv5 := regime_t4_step p4 a2 a3 s3 hS3Or z3 z4 hZ3 mask4 r4 hR4 beh3 tgt3 optTgt3
    ext3 trEv3 hInv4
  have hInv6 := regime_t5_step p5 a2 a4 s3 hS3Or z4 z5 hZ4 mask5 r5 hR5 beh4 tgt4 optTgt4
    ext4 trEv4 hInv5
  exact regime_t6_gap p6 a2 t2 z6 s3 hS3 hInv6

end AcornVerif.V2.AgentV2RegimeShiftFrame2Plan
