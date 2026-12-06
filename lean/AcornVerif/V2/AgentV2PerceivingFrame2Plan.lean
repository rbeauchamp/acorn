module

public import AcornVerif.V2.AgentV2PerceivingFrame2PlanNoCue

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Plan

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

private theorem withCue_zeroLatent_backup
    (st : SmdpPlannerState probeCfg.plannerConfig) (mask3 : ActionMask probeCfg.maxActions)
    (t1 qAct : Fin 2) (qLat : LatentVec 16) (hPop : 0 < st.queries.populatedCount)
    (hQEq : (st.queries.nextPopulatedQuery hPop).2.1 = ⟨qLat, qAct⟩)
    (hZQ : ZeroLatentVec qLat)
    (refA : Fin 2 → ℚ) (VW VB dQ : ℚ)
    (hVWLe : VW ≤ 3 / 10) (hVBLe : VB ≤ 1) (hDQLe : dQ ≤ 1 / 5)
    (hTr : ∀ a : Fin 2, TransInv (1 / 80) (7 / 80) (1 / 80) (2 / 80) (17 / 100) (1 / 2)
      (st.transitions.get a) ∧
      |numerical32 (st.transitions.get a).rewardBias.value - refA a| ≤ 1 / 1000)
    (hOpt : ∀ o : Fin 4, OptRewardInv (18 / 100) (75 / 100) 1 2 (st.smdpOptions.get o))
    (hVW : ∀ i : Fin 16, |numerical32 (st.stateValue.weights.get i).value| ≤ VW)
    (hVB : |numerical32 st.stateValue.bias.value| ≤ VB)
    (hQRef : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value - refA a| ≤ dQ)
    (hRefAbs : ∀ a : Fin 2, |refA a| ≤ 3 / 10)
    (hQWT1 : ∀ i : Fin 16, |numerical32 ((st.actionValues.get t1).weights.get i).value| ≤ 1 / 5)
    (hQWO : HeadZeroWeights (st.actionValues.get (otherFin2 t1))) :
    let st' := smdpDynaBackupStep st (v2OptionPolicy probeCfg mask3)
    st'.transitions = st.transitions ∧ st'.smdpOptions = st.smdpOptions ∧
    st'.track = st.track ∧ st'.queries = (st.queries.nextPopulatedQuery hPop).2.2 ∧
    (∀ i : Fin 16, numerical32 (st'.stateValue.weights.get i).value =
      numerical32 (st.stateValue.weights.get i).value) ∧
    (∀ a : Fin 2, ∀ i : Fin 16, numerical32 ((st'.actionValues.get a).weights.get i).value =
      numerical32 ((st.actionValues.get a).weights.get i).value) ∧
    |numerical32 st'.stateValue.bias.value| ≤
      VB + (1 / 100) * (364 / 100 + 16 * VW) + 1 / 20000 ∧
    (∀ a : Fin 2, a ≠ qAct → st'.actionValues.get a = st.actionValues.get a) ∧
    |numerical32 (st'.actionValues.get qAct).bias.value -
      numerical32 (st.actionValues.get qAct).bias.value| ≤
      (1 / 100) * (dQ + (16 / 14) * VW + VB + 1 / 500) + 1 / 30000 := by
  intro st'
  have hVWNN : 0 ≤ VW := le_trans (abs_nonneg _) (hVW ⟨0, by decide⟩)
  have hVBNN : 0 ≤ VB := le_trans (abs_nonneg _) hVB
  have hF := smdpDynaBackupStep_fields st (v2OptionPolicy probeCfg mask3) hPop
  have hTB := smdpDynaBackupStep_target_bounds st mask3 hPop (1 / 80) (7 / 80) (1 / 80) (2 / 80)
    (17 / 100) (1 / 2) (18 / 100) (75 / 100) 1 2 VW VB (hTr _).1 (hOpt _) hVW hVB
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith only [hVWLe]) (by linarith only [hVBLe])
  dsimp only at hF hTB
  set q := (st.queries.nextPopulatedQuery hPop).2.1
  have hAct : q.action = qAct := congrArg LatentQuery.action hQEq
  have hLat : q.latent = qLat := congrArg LatentQuery.latent hQEq
  have hZQ' : ZeroLatentVec q.latent := fun i => by rw [hLat]; exact hZQ i
  set primPred := ((st.transitions.get q.action).predictCosted q.latent).val
  set vNextPrim := st.stateValue.eval primPred.nextLatent
  set primTarget := bellmanTarget defaultPlannerGamma primPred.reward vNextPrim
  set opt : Fin 4 := ⟨st.totalBackups.toNat % 4, Nat.mod_lt _ (by decide)⟩
  set optPred := ((st.smdpOptions.get opt).expectedPredictCosted q.latent
    (v2OptionPolicy probeCfg mask3 opt q.latent)).val
  set optTarget := (smdpBellmanTargetCosted st.stateValue optPred).val
  set jointTarget := maxValueScalar primTarget optTarget
  have hRewZ : |numerical32 primPred.reward.value -
      numerical32 (st.transitions.get q.action).rewardBias.value| ≤ 1 / 50000 := by
    have h2 : |numerical32 primPred.reward.value - (((List.finRange 16).map fun i =>
        numerical32 ((st.transitions.get q.action).rewardWeights.get i).value *
          numerical32 (q.latent.get i).value).sum +
        numerical32 (st.transitions.get q.action).rewardBias.value)| ≤ 1 / 50000 := hTB.2.1
    have hS0 : ((List.finRange 16).map fun i =>
        numerical32 ((st.transitions.get q.action).rewardWeights.get i).value *
          numerical32 (q.latent.get i).value).sum = 0 :=
      list_sum16_zero_right
        (fun i => numerical32 ((st.transitions.get q.action).rewardWeights.get i).value)
        q.latent hZQ'
    rw [hS0, zero_add] at h2; exact h2
  have hPrimDiff : |numerical32 primTarget.value -
      numerical32 (st.actionValues.get q.action).bias.value| ≤
      dQ + (16 / 14) * VW + VB + 1 / 500 := by
    have hId : numerical32 primTarget.value -
        numerical32 (st.actionValues.get q.action).bias.value =
        (numerical32 primTarget.value -
          (numerical32 primPred.reward.value + (127 / 128) * numerical32 vNextPrim.value)) +
        (numerical32 primPred.reward.value -
          numerical32 (st.transitions.get q.action).rewardBias.value) +
        (numerical32 (st.transitions.get q.action).rewardBias.value - refA q.action) -
        (numerical32 (st.actionValues.get q.action).bias.value - refA q.action) +
        (127 / 128) * numerical32 vNextPrim.value := by ring
    rw [hId]
    have h1 := abs_le.mp hTB.2.2.2.2.1; have h2 := abs_le.mp hRewZ
    have h3 := abs_le.mp (hTr q.action).2; have h4 := abs_le.mp (hQRef q.action)
    have h5 := abs_le.mp hTB.2.2.1
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, h3.1, h4.2, h5.1, hVWNN, hVBNN],
      by linarith only [h1.2, h2.2, h3.2, h4.1, h5.2, hVWNN, hVBNN]⟩
  have hQBA : |numerical32 (st.actionValues.get q.action).bias.value| ≤ 1 := by
    have h1 := plan_q_abs_le_of_sub (hQRef q.action) (hRefAbs q.action); linarith only [h1, hDQLe]
  have hPrimAbs : |numerical32 primTarget.value| ≤ 3 := by
    have h1 := plan_q_abs_le_of_sub hPrimDiff hQBA; linarith only [h1, hDQLe, hVWLe, hVBLe]
  have hJointAbs : |numerical32 jointTarget.value| ≤ 364 / 100 + 16 * VW + VB := by
    have h1 := hTB.2.2.2.2.2.2
    have hM : max (16 * (17 / 100 : ℚ) + 1 / 2 + (16 / 14) * VW + VB + 1 / 10000)
        ((16 * (18 / 100) + 75 / 100) + (16 * VW + VB) + 1 / 10000) ≤
        364 / 100 + 16 * VW + VB :=
      max_le (by linarith only [hVWNN]) (by linarith only [hVWNN])
    exact le_trans h1 hM
  have hQWA : ∀ i : Fin 16, |numerical32 ((st.actionValues.get q.action).weights.get i).value| ≤
      1 / 5 := fun i => by
    have hEq : q.action = t1 ∨ q.action = otherFin2 t1 := fin2_eq_or_eq_other t1 q.action
    rcases hEq with h | h
    · have hE : st.actionValues.get q.action = st.actionValues.get t1 :=
        congrArg (fun a => st.actionValues.get a) h
      rw [hE]; exact hQWT1 i
    · have hE : st.actionValues.get q.action = st.actionValues.get (otherFin2 t1) :=
        congrArg (fun a => st.actionValues.get a) h
      have h0 : numerical32 ((st.actionValues.get (otherFin2 t1)).weights.get i).value = 0 :=
        hQWO i
      rw [hE, h0, abs_zero]; norm_num
  have hQUpd := linearHead_update_bounds (st.actionValues.get q.action) q.latent primTarget
    (1 / 5) 1 3 hQWA hQBA hPrimAbs (by norm_num) (by norm_num) (by norm_num)
  have hVUpd := linearHead_update_bounds st.stateValue q.latent jointTarget
    VW VB (364 / 100 + 16 * VW + VB) hVW hVB hJointAbs
    (by linarith only [hVWLe]) (by linarith only [hVBLe]) (by linarith only [hVWLe, hVBLe])
  have hQPred : numerical32 ((st.actionValues.get q.action).eval q.latent).value =
      numerical32 (st.actionValues.get q.action).bias.value :=
    linearHead_eval_zeroLatent (st.actionValues.get q.action) q.latent hZQ'
  have hVPred : numerical32 (st.stateValue.eval q.latent).value =
      numerical32 st.stateValue.bias.value :=
    linearHead_eval_zeroLatent st.stateValue q.latent hZQ'
  refine ⟨hF.1, hF.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hF.2.2.2.2.2.2.2.2]; exact hVUpd.2.2.1 hZQ' i
  · intro a i
    by_cases hEq : a = q.action
    · subst hEq; rw [hF.2.2.2.2.2.2.1]; exact hQUpd.2.2.1 hZQ' i
    · rw [hF.2.2.2.2.2.2.2.1 a hEq]
  · rw [hF.2.2.2.2.2.2.2.2]
    have h1 : |numerical32 (st.stateValue.update defaultPlannerStepSize q.latent
        jointTarget).bias.value - (numerical32 st.stateValue.bias.value +
        (1 / 100) * (numerical32 jointTarget.value -
          numerical32 (st.stateValue.eval q.latent).value))| ≤ 1 / 30000 := hVUpd.1
    rw [hVPred] at h1
    have hEx : |numerical32 st.stateValue.bias.value +
        (1 / 100) * (numerical32 jointTarget.value - numerical32 st.stateValue.bias.value)| ≤
        VB + (1 / 100) * (364 / 100 + 16 * VW) := by
      have hId : numerical32 st.stateValue.bias.value +
          (1 / 100) * (numerical32 jointTarget.value - numerical32 st.stateValue.bias.value) =
          (99 / 100) * numerical32 st.stateValue.bias.value +
          (1 / 100) * numerical32 jointTarget.value := by ring
      rw [hId]
      have hTri := abs_add_le ((99 / 100) * numerical32 st.stateValue.bias.value)
        ((1 / 100) * numerical32 jointTarget.value)
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 99 / 100),
        abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)] at hTri
      linarith only [hTri, hVB, hJointAbs]
    have h2 := plan_q_abs_le_of_sub h1 hEx; linarith only [h2]
  · intro a hNeA; exact hF.2.2.2.2.2.2.2.1 a (by rw [hAct]; exact hNeA)
  · have hEqA : st'.actionValues.get qAct =
        (st.actionValues.get qAct).update defaultPlannerStepSize q.latent primTarget := by
      have h1 := hF.2.2.2.2.2.2.1; rw [hAct] at h1; exact h1
    have hStA : st.actionValues.get qAct = st.actionValues.get q.action :=
      congrArg (fun a => st.actionValues.get a) hAct.symm
    change |numerical32 (st'.actionValues.get qAct).bias.value -
        numerical32 (st.actionValues.get qAct).bias.value| ≤ _
    rw [hEqA, hStA]
    have h1 : |numerical32 ((st.actionValues.get q.action).update defaultPlannerStepSize q.latent
        primTarget).bias.value - (numerical32 (st.actionValues.get q.action).bias.value +
        (1 / 100) * (numerical32 primTarget.value -
          numerical32 ((st.actionValues.get q.action).eval q.latent).value))| ≤ 1 / 30000 :=
      hQUpd.1
    rw [hQPred] at h1
    have hId : numerical32 ((st.actionValues.get q.action).update defaultPlannerStepSize q.latent
          primTarget).bias.value - numerical32 (st.actionValues.get q.action).bias.value =
        (numerical32 ((st.actionValues.get q.action).update defaultPlannerStepSize q.latent
          primTarget).bias.value -
          (numerical32 (st.actionValues.get q.action).bias.value +
            (1 / 100) * (numerical32 primTarget.value -
              numerical32 (st.actionValues.get q.action).bias.value))) +
        (1 / 100) * (numerical32 primTarget.value -
          numerical32 (st.actionValues.get q.action).bias.value) := by ring
    rw [hId]
    have hTri := abs_add_le
      (numerical32 ((st.actionValues.get q.action).update defaultPlannerStepSize q.latent
        primTarget).bias.value -
        (numerical32 (st.actionValues.get q.action).bias.value +
          (1 / 100) * (numerical32 primTarget.value -
            numerical32 (st.actionValues.get q.action).bias.value)))
      ((1 / 100) * (numerical32 primTarget.value -
        numerical32 (st.actionValues.get q.action).bias.value))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)] at hTri
    linarith only [hTri, h1, hPrimDiff]

private theorem withCue_bias_step_diff {t1 qAct : Fin 2}
    {st st' : SmdpPlannerState probeCfg.plannerConfig}
    {refA : Fin 2 → ℚ} {dQ diff sh : ℚ}
    (hNE : ∀ a : Fin 2, a ≠ qAct → st'.actionValues.get a = st.actionValues.get a)
    (hShift : |numerical32 (st'.actionValues.get qAct).bias.value -
      numerical32 (st.actionValues.get qAct).bias.value| ≤ sh)
    (hQRef : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value - refA a| ≤ dQ)
    (hDiff : numerical32 (st.actionValues.get t1).bias.value -
      numerical32 (st.actionValues.get (otherFin2 t1)).bias.value ≤ diff) :
    (∀ a : Fin 2, |numerical32 (st'.actionValues.get a).bias.value - refA a| ≤ dQ + sh) ∧
    numerical32 (st'.actionValues.get t1).bias.value -
      numerical32 (st'.actionValues.get (otherFin2 t1)).bias.value ≤ diff + sh := by
  have hShNN : 0 ≤ sh := le_trans (abs_nonneg _) hShift
  refine ⟨fun a => ?_, ?_⟩
  · by_cases hEq : a = qAct
    · subst hEq
      have hId : numerical32 (st'.actionValues.get a).bias.value - refA a =
          (numerical32 (st'.actionValues.get a).bias.value -
            numerical32 (st.actionValues.get a).bias.value) +
          (numerical32 (st.actionValues.get a).bias.value - refA a) := by ring
      rw [hId]; exact le_trans (abs_add_le _ _) (by linarith only [hShift, hQRef a])
    · have hE := hNE a hEq
      change |numerical32 (st'.actionValues.get a).bias.value - refA a| ≤ _
      rw [hE]; linarith only [hQRef a, hShNN]
  · have h1 := abs_le.mp hShift
    rcases fin2_eq_or_eq_other t1 qAct with hEq | hEq
    · rw [hEq] at hNE hShift h1
      have hO : st'.actionValues.get (otherFin2 t1) = st.actionValues.get (otherFin2 t1) :=
        hNE (otherFin2 t1) (otherFin2_ne t1)
      rw [hO]; linarith only [h1.2, hDiff]
    · rw [hEq] at hNE hShift h1
      have hT : st'.actionValues.get t1 = st.actionValues.get t1 :=
        hNE t1 (fun h => otherFin2_ne t1 h.symm)
      rw [hT]; linarith only [h1.1, hDiff]

theorem planner_t3_perceiving_withCue
    (p3 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 t1 : Fin 2) (hNe : a1 ≠ a0) (z0 z1 z2 z3 z4 : LatentVec 16)
    (hZ0 : ZeroLatentVec z0) (hZ1 : ZeroLatentVec z1)
    (hDot : (220 / 100 : ℚ) ≤ ((List.finRange 16).map fun i =>
      numerical32 (z2.get i).value * numerical32 (z4.get i).value).sum)
    (s : ℚ) (hS : (a0 = t1 ∧ s = 1) ∨ (a0 ≠ t1 ∧ s = -1))
    (hP3 : PrefixP3 a0 a1 z0 z1 s 30 p3)
    (mask3 : ActionMask probeCfg.maxActions)
    (r3 : ModelReward) (hR3 : numerical32 r3.value = -16)
    (beh2 tgt2 : UnitProb) (optTgt2 : Vector UnitProb 4) (ext2 : Vector LatentScalar 4)
    (trEv : TrackEvent probeCfg.plannerConfig.model.optionCount) :
    let inp3 : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨z2, t1, r3, z3, beh2, tgt2, optTgt2, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask3 z3, Vector.replicate 4 tgt2, ext2, trEv⟩
    let p4 := (smdpLearnAndPlanCosted p3 (v2OptionPolicy probeCfg mask3) inp3).val.1
    (45 / 1000 : ℚ) ≤ numerical32 ((p4.actionValues.get (otherFin2 t1)).eval z4).value -
      numerical32 ((p4.actionValues.get t1).eval z4).value ∧
    (∀ a : Fin 2, |numerical32 ((p4.actionValues.get a).eval z4).value| ≤ 5) := by
  intro inp3 p4
  have hML := smdpModelLearn_fields p3 inp3
  set learned := (smdpModelLearnCosted p3 inp3).val
  have hTrT1 := t3_model_trans_bounds p3 a0 a1 t1 hNe z0 z1 z2 z3 s hS hP3 r3 hR3
    false (fun h => Bool.noConfusion h)
  dsimp only at hTrT1
  set refA : Fin 2 → ℚ := fun a =>
    if a = a0 then (if a0 = t1 then 137 / 1000 else -(3 / 10))
    else (if a1 = t1 then -(16 / 100) else 0)
  have hRefAbs : ∀ a : Fin 2, |refA a| ≤ 3 / 10 := fun a => by
    rcases fin2_cases_ne hNe a with rfl | rfl
    · simp only [refA, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [refA, hNe, ↓reduceIte]; split_ifs <;> norm_num
  have hLTr : ∀ a : Fin 2,
      TransInv (1 / 80) (7 / 80) (1 / 80) (2 / 80) (17 / 100) (1 / 2)
        (learned.transitions.get a) ∧
      |numerical32 (learned.transitions.get a).rewardBias.value - refA a| ≤ 1 / 1000 := by
    intro a
    by_cases hEq : a = t1
    · subst hEq
      have hE : learned.transitions.get a =
          ((p3.transitions.get a).updateCosted defaultPlannerStepSize z2 z3 r3).val := hML.1
      rw [hE]; refine ⟨hTrT1.1, ?_⟩
      rcases fin2_cases_t1 hNe hS with ⟨rfl, _, _⟩ | ⟨_, rfl, _⟩
      · have h1 := hTrT1.2.2.1; simp only [refA, ↓reduceIte] at h1 ⊢; exact h1
      · have h1 := hTrT1.2.2.1; have hNe0 : a0 ≠ a1 := fun h => hNe h.symm
        simp only [refA, hNe, hNe0, ↓reduceIte] at h1 ⊢; exact h1
    · rw [hML.2.1 a hEq]
      rcases fin2_cases_ne hNe a with rfl | rfl
      · have h1 := hP3.tr0B
        rcases fin2_cases_t1 hNe hS with ⟨rfl, _, _⟩ | ⟨_, _, rfl⟩
        · exact False.elim (hEq rfl)
        · simp only [refA, hEq, ↓reduceIte]
          have h2 := abs_le.mp h1
          refine ⟨transInv_mono hP3.tr0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num),
            abs_le.mpr ⟨by linarith only [h2.1], by linarith only [h2.2]⟩⟩
      · simp only [refA, hNe, hEq, ↓reduceIte, sub_zero]
        exact ⟨transInv_mono hP3.tr1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num), by linarith only [hP3.tr1B]⟩
  have hLOpt : ∀ o : Fin 4,
      OptRewardInv (18 / 100) (75 / 100) 1 2 (learned.smdpOptions.get o) := by
    intro o; rw [hML.2.2.1 o]
    change OptRewardInv _ _ _ _ (((p3.smdpOptions.get o).updateCosted .retrace
      defaultPlannerLambda defaultPlannerStepSize (optTgt2.get o) beh2
      ((v2OptionTermProbs probeCfg).get o) ((v2OptionNextPolicies probeCfg mask3 z3).get o)
      z2 z3 t1 r3).val)
    rw [v2OptionTermProbs_get o, v2OptionNextPolicies_get mask3 z3 o]
    have hO3 : OptRewardInv (1 / 10000) (314 / 1000) (1 / 12000) (7 / 5) (p3.smdpOptions.get o) :=
      optRewardInv_mono (hP3.opt o) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hU := smdpOptionModel_update_reward_inv (p3.smdpOptions.get o)
      (p3.optionsGammaAligned o) mask3 o (optTgt2.get o) beh2 z2 z3 t1 r3 16 (1 / 10000)
      (314 / 1000) (1 / 12000) (7 / 5) 1 17 hO3 (by rw [hR3]; norm_num)
      (fun i => latentScalar_abs_le (z2.get i)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact optRewardInv_mono hU (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hReal := t3_real_q_bounds p3 a0 a1 t1 hNe z0 z1 z2 z3 s hS hP3 r3 hR3 beh2 tgt2
  dsimp only at hReal
  set realTc := offPolicyTraceWeight .retrace defaultPlannerLambda tgt2 beh2
  set realRho := realTransitionWeight .retrace tgt2 beh2
  set realTgt := bellmanTarget defaultPlannerGamma r3 (p3.stateValue.eval z3)
  set qRes := (updateRealActionValuesCosted defaultPlannerGamma defaultPlannerStepSize realTc
    p3.actionValues p3.actionValueTraces z2 t1 realTgt).val
  set vRes := (updateRealStateValueCosted defaultPlannerGamma defaultPlannerStepSize realTc
    realRho p3.stateValue p3.stateValueTrace z2 realTgt).val
  set deltaQ := numerical32 realTgt.value - numerical32 (p3.actionValues.get t1).bias.value
  have hQRef : ∀ a : Fin 2, |numerical32 (qRes.1.get a).bias.value - refA a| ≤ 15 / 100 :=
    fun a => by
      rcases fin2_cases_ne hNe a with rfl | rfl
      · simp only [refA, ↓reduceIte]; exact hReal.2.2.2.1
      · simp only [refA, hNe, ↓reduceIte]; exact hReal.2.2.2.2.1
  have hQWT1Le : ∀ i : Fin 16, |numerical32 ((qRes.1.get t1).weights.get i).value| ≤ 17 / 100 :=
    fun i => by
      have h1 := hReal.2.2.2.2.2.2.1 i
      have hD : |deltaQ| ≤ 1667 / 100 :=
        abs_le.mpr ⟨hReal.1.1, by linarith only [hReal.1.2]⟩
      have hP : |(1 / 100) * deltaQ * numerical32 (z2.get i).value| ≤ 1667 / 10000 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
        have hM := mul_le_mul hD (latentScalar_abs_le (z2.get i)) (abs_nonneg _) (by norm_num)
        linarith only [hM]
      have h2 := plan_q_abs_le_of_sub h1 hP; linarith only [h2]
  have hRWQDiff : ∀ i : Fin 16,
      |numerical32 ((learned.transitions.get t1).rewardWeights.get i).value -
        numerical32 ((qRes.1.get t1).weights.get i).value| ≤ 1 / 100 := fun i => by
    have hE : learned.transitions.get t1 =
        ((p3.transitions.get t1).updateCosted defaultPlannerStepSize z2 z3 r3).val := hML.1
    rw [hE]
    have h1 := hTrT1.2.2.2 i; have h2 := hReal.2.2.2.2.2.2.1 i
    have hPred := hTrT1.2.1
    have hVNext : numerical32 (p3.stateValue.eval z3).value =
        numerical32 p3.stateValue.bias.value :=
      linearHead_eval16_zeroWeights p3.stateValue z3 hP3.vZW
    have hVB3 : |numerical32 p3.stateValue.bias.value| ≤ 335 / 1000 := by
      have hB := hP3.vB; norm_num at hB; linarith only [hB]
    have hRTApprox := bellmanTarget_approx r3 (p3.stateValue.eval z3)
      (by rw [hR3]; norm_num) (by rw [hVNext]; linarith only [hVB3])
    have hQT1Abs : |numerical32 (p3.actionValues.get t1).bias.value| ≤ 332 / 1000 := by
      rcases fin2_cases_t1 hNe hS with ⟨rfl, _, rfl⟩ | ⟨_, rfl, rfl⟩
      · have hB := hP3.qB0; norm_num at hB
        have hA := plan_q_abs_le_of_sub hB (by norm_num : |(3 / 10 : ℚ)| ≤ 3 / 10)
        linarith only [hA]
      · have hB := hP3.qB1; norm_num at hB; linarith only [hB]
    have hDC : |(-16 - numerical32 ((p3.transitions.get t1).predictCosted z2).val.reward.value) -
        deltaQ| ≤ 97 / 100 := by
      have hId : (-16 - numerical32 ((p3.transitions.get t1).predictCosted z2).val.reward.value) -
          deltaQ =
          -((numerical32 realTgt.value - (numerical32 r3.value +
              (127 / 128) * numerical32 (p3.stateValue.eval z3).value))) -
          numerical32 ((p3.transitions.get t1).predictCosted z2).val.reward.value -
          (127 / 128) * numerical32 p3.stateValue.bias.value +
          numerical32 (p3.actionValues.get t1).bias.value := by
        dsimp only [deltaQ]; rw [hR3, hVNext]; ring
      rw [hId]
      have hA1 := abs_le.mp hRTApprox; have hA2 := abs_le.mp hPred
      have hA3 := abs_le.mp hVB3; have hA4 := abs_le.mp hQT1Abs
      exact abs_le.mpr ⟨by linarith only [hA1.2, hA2.2, hA3.2, hA4.1],
        by linarith only [hA1.1, hA2.1, hA3.1, hA4.2]⟩
    have hProd : |(1 / 100) * ((-16 -
          numerical32 ((p3.transitions.get t1).predictCosted z2).val.reward.value) - deltaQ) *
          numerical32 (z2.get i).value| ≤ 97 / 10000 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      have hM := mul_le_mul hDC (latentScalar_abs_le (z2.get i)) (abs_nonneg _) (by norm_num)
      linarith only [hM]
    have hId : numerical32 (((p3.transitions.get t1).updateCosted defaultPlannerStepSize z2 z3
          r3).val.rewardWeights.get i).value - numerical32 ((qRes.1.get t1).weights.get i).value =
        (numerical32 (((p3.transitions.get t1).updateCosted defaultPlannerStepSize z2 z3
          r3).val.rewardWeights.get i).value -
          (1 / 100) * (-16 - numerical32
              ((p3.transitions.get t1).predictCosted z2).val.reward.value) *
            numerical32 (z2.get i).value) -
        (numerical32 ((qRes.1.get t1).weights.get i).value -
          (1 / 100) * deltaQ * numerical32 (z2.get i).value) +
        (1 / 100) * ((-16 - numerical32
            ((p3.transitions.get t1).predictCosted z2).val.reward.value) -
          deltaQ) * numerical32 (z2.get i).value := by ring
    rw [hId]
    have hA1 := abs_le.mp h1; have hA2 := abs_le.mp h2; have hA3 := abs_le.mp hProd
    exact abs_le.mpr ⟨by linarith only [hA1.1, hA2.2, hA3.1],
      by linarith only [hA1.2, hA2.1, hA3.2]⟩
  have hPush := querySet_push_eq p3.queries probeCfg.plannerConfig.queryCapacityPos ⟨z2, t1⟩
    (by rw [hP3.pop]; decide)
  set afterLearn : SmdpPlannerState probeCfg.plannerConfig :=
    { learned with
      queries := learned.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z2, t1⟩
      stateValue := vRes.1
      stateValueTrace := vRes.2
      actionValues := qRes.1
      actionValueTraces := qRes.2 }
  have hLap : p4 = (runSmdpBackups 4 afterLearn (v2OptionPolicy probeCfg mask3)).1 := by
    have hF := smdpLearnAndPlan_fields p3 (v2OptionPolicy probeCfg mask3) inp3
    dsimp only at hF
    rw [hML.2.2.2.2.1, hML.2.2.2.2.2.1, hML.2.2.2.2.2.2.1, hML.2.2.2.2.2.2.2.1] at hF
    exact hF
  have hALQ : afterLearn.queries =
      p3.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z2, t1⟩ :=
    congrArg (fun qs => qs.push probeCfg.plannerConfig.queryCapacityPos ⟨z2, t1⟩) hML.2.2.2.1
  have hALPop : afterLearn.queries.populatedCount = 4 :=
    (congrArg QuerySet.populatedCount hALQ).trans (hPush.1.trans (by rw [hP3.pop]))
  have hPopAL : 0 < afterLearn.queries.populatedCount := by rw [hALPop]; decide
  have hALRc : afterLearn.queries.readCursor.val = 1 :=
    (congrArg (fun qs => qs.readCursor.val) hALQ).trans
      ((congrArg Fin.val hPush.2.2.1).trans hP3.rc)
  have hALE0 : afterLearn.queries.entries.get ⟨0, by decide⟩ = ⟨z0, a0⟩ :=
    (congrArg (fun qs => qs.entries.get ⟨0, by decide⟩) hALQ).trans
      ((hPush.2.2.2.2 ⟨0, by decide⟩ (by rw [hP3.pop]; decide)).trans hP3.e0)
  have hALE1 : afterLearn.queries.entries.get ⟨1, by decide⟩ = ⟨z0, a0⟩ :=
    (congrArg (fun qs => qs.entries.get ⟨1, by decide⟩) hALQ).trans
      ((hPush.2.2.2.2 ⟨1, by decide⟩ (by rw [hP3.pop]; decide)).trans hP3.e1)
  have hALE2 : afterLearn.queries.entries.get ⟨2, by decide⟩ = ⟨z1, a1⟩ :=
    (congrArg (fun qs => qs.entries.get ⟨2, by decide⟩) hALQ).trans
      ((hPush.2.2.2.2 ⟨2, by decide⟩ (by rw [hP3.pop]; decide)).trans hP3.e2)
  have hALE3 : afterLearn.queries.entries.get ⟨3, by decide⟩ = ⟨z2, t1⟩ :=
    (congrArg (fun qs => qs.entries.get ⟨3, by decide⟩) hALQ).trans
      ((congrArg (fun idx => (p3.queries.push probeCfg.plannerConfig.queryCapacityPos
        ⟨z2, t1⟩).entries.get idx) (Fin.ext hP3.pop)).symm.trans hPush.2.2.2.1)
  set s1 := smdpDynaBackupStep afterLearn (v2OptionPolicy probeCfg mask3)
  have hNxt1 := querySet_next_eq afterLearn.queries hPopAL ⟨1, by decide⟩
    (by rw [hALPop, hALRc])
  have hQ1Eq : (afterLearn.queries.nextPopulatedQuery hPopAL).2.1 = ⟨z0, a0⟩ :=
    hNxt1.1.trans hALE1
  have hB1 := withCue_zeroLatent_backup afterLearn mask3 t1 a0 z0 hPopAL hQ1Eq hZ0
    refA (17 / 100) (75 / 100) (15 / 100) (by norm_num) (by norm_num) (by norm_num)
    hLTr hLOpt hReal.2.2.2.2.2.2.2.2.2.1 hReal.2.2.2.2.2.2.2.2.1 hQRef hRefAbs
    (fun i => le_trans (hQWT1Le i) (by norm_num)) hReal.2.2.2.2.2.1
  dsimp only at hB1
  have hS1Pop : s1.queries.populatedCount = 4 :=
    (congrArg QuerySet.populatedCount hB1.2.2.2.1).trans (hNxt1.2.2.2.1.trans hALPop)
  have hPop1 : 0 < s1.queries.populatedCount := by rw [hS1Pop]; decide
  have hS1Rc : s1.queries.readCursor.val = 2 :=
    (congrArg (fun qs => qs.readCursor.val) hB1.2.2.2.1).trans
      (hNxt1.2.2.2.2.trans (by rw [hALPop, hALRc]))
  have hS1Ent : s1.queries.entries = afterLearn.queries.entries :=
    (congrArg QuerySet.entries hB1.2.2.2.1).trans hNxt1.2.1
  have hS1BD := withCue_bias_step_diff hB1.2.2.2.2.2.2.2.1
    (le_trans hB1.2.2.2.2.2.2.2.2 (by norm_num : _ ≤ (12 / 1000 : ℚ))) hQRef hReal.2.2.1
  set s2 := smdpDynaBackupStep s1 (v2OptionPolicy probeCfg mask3)
  have hNxt2 := querySet_next_eq s1.queries hPop1 ⟨2, by decide⟩ (by rw [hS1Pop, hS1Rc])
  have hQ2Eq : (s1.queries.nextPopulatedQuery hPop1).2.1 = ⟨z1, a1⟩ :=
    hNxt2.1.trans ((congrArg (fun v => v.get ⟨2, by decide⟩) hS1Ent).trans hALE2)
  have hB2 := withCue_zeroLatent_backup s1 mask3 t1 a1 z1 hPop1 hQ2Eq hZ1
    refA (17 / 100) (815 / 1000) (162 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (fun a => by rw [hB1.1]; exact hLTr a) (fun o => by rw [hB1.2.1]; exact hLOpt o)
    (fun i => by rw [hB1.2.2.2.2.1 i]; exact hReal.2.2.2.2.2.2.2.2.2.1 i)
    (by linarith only [hB1.2.2.2.2.2.2.1])
    (fun a => by linarith only [hS1BD.1 a]) hRefAbs
    (fun i => by rw [hB1.2.2.2.2.2.1 t1 i]; exact le_trans (hQWT1Le i) (by norm_num))
    (fun i => (hB1.2.2.2.2.2.1 (otherFin2 t1) i).trans (hReal.2.2.2.2.2.1 i))
  dsimp only at hB2
  have hS2Pop : s2.queries.populatedCount = 4 :=
    (congrArg QuerySet.populatedCount hB2.2.2.2.1).trans (hNxt2.2.2.2.1.trans hS1Pop)
  have hPop2 : 0 < s2.queries.populatedCount := by rw [hS2Pop]; decide
  have hS2Rc : s2.queries.readCursor.val = 3 :=
    (congrArg (fun qs => qs.readCursor.val) hB2.2.2.2.1).trans
      (hNxt2.2.2.2.2.trans (by rw [hS1Pop, hS1Rc]))
  have hS2Ent : s2.queries.entries = afterLearn.queries.entries :=
    ((congrArg QuerySet.entries hB2.2.2.2.1).trans hNxt2.2.1).trans hS1Ent
  have hS2BD : (∀ a : Fin 2, |numerical32 (s2.actionValues.get a).bias.value - refA a| ≤
        15 / 100 + 12 / 1000 + 12 / 1000) ∧
      numerical32 (s2.actionValues.get t1).bias.value -
        numerical32 (s2.actionValues.get (otherFin2 t1)).bias.value ≤
      211 / 1000 + 12 / 1000 + 12 / 1000 :=
    withCue_bias_step_diff hB2.2.2.2.2.2.2.2.1
      (le_trans hB2.2.2.2.2.2.2.2.2 (by norm_num : _ ≤ (12 / 1000 : ℚ)))
      hS1BD.1 hS1BD.2
  have hS2Tr : s2.transitions = learned.transitions := hB2.1.trans hB1.1
  have hS2Opt : s2.smdpOptions = learned.smdpOptions := hB2.2.1.trans hB1.2.1
  have hS2VW : ∀ i : Fin 16, |numerical32 (s2.stateValue.weights.get i).value| ≤ 17 / 100 :=
    fun i => by rw [hB2.2.2.2.2.1 i, hB1.2.2.2.2.1 i]; exact hReal.2.2.2.2.2.2.2.2.2.1 i
  have hS2VB : |numerical32 s2.stateValue.bias.value| ≤ 88 / 100 := by
    linarith only [hB2.2.2.2.2.2.2.1]
  have hS2QWT1 : ∀ i : Fin 16, numerical32 ((s2.actionValues.get t1).weights.get i).value =
      numerical32 ((qRes.1.get t1).weights.get i).value :=
    fun i => (hB2.2.2.2.2.2.1 t1 i).trans (hB1.2.2.2.2.2.1 t1 i)
  have hS2QWO : HeadZeroWeights (s2.actionValues.get (otherFin2 t1)) :=
    fun i => (hB2.2.2.2.2.2.1 (otherFin2 t1) i).trans
      ((hB1.2.2.2.2.2.1 (otherFin2 t1) i).trans (hReal.2.2.2.2.2.1 i))
  set s3 := smdpDynaBackupStep s2 (v2OptionPolicy probeCfg mask3)
  have hNxt3 := querySet_next_eq s2.queries hPop2 ⟨3, by decide⟩ (by rw [hS2Pop, hS2Rc])
  have hQ3Eq : (s2.queries.nextPopulatedQuery hPop2).2.1 = ⟨z2, t1⟩ :=
    hNxt3.1.trans ((congrArg (fun v => v.get ⟨3, by decide⟩) hS2Ent).trans hALE3)
  have hF3 := smdpDynaBackupStep_fields s2 (v2OptionPolicy probeCfg mask3) hPop2
  have hTB3 := smdpDynaBackupStep_target_bounds s2 mask3 hPop2 (1 / 80) (7 / 80) (1 / 80) (2 / 80)
    (17 / 100) (1 / 2) (18 / 100) (75 / 100) 1 2 (17 / 100) (88 / 100)
    (by rw [hS2Tr]; exact (hLTr _).1) (by rw [hS2Opt]; exact hLOpt _) hS2VW hS2VB
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hF3 hTB3
  set q3 := (s2.queries.nextPopulatedQuery hPop2).2.1
  set primPred3 := ((s2.transitions.get q3.action).predictCosted q3.latent).val
  set vNext3 := s2.stateValue.eval primPred3.nextLatent
  set primTgt3 := bellmanTarget defaultPlannerGamma primPred3.reward vNext3
  set opt3 : Fin 4 := ⟨s2.totalBackups.toNat % 4, Nat.mod_lt _ (by decide)⟩
  set optPred3 := ((s2.smdpOptions.get opt3).expectedPredictCosted q3.latent
    (v2OptionPolicy probeCfg mask3 opt3 q3.latent)).val
  set optTgt3 := (smdpBellmanTargetCosted s2.stateValue optPred3).val
  set jointTgt3 := maxValueScalar primTgt3 optTgt3
  have hQ3Act : q3.action = t1 := congrArg LatentQuery.action hQ3Eq
  have hQ3Lat : q3.latent = z2 := congrArg LatentQuery.latent hQ3Eq
  set hS2T1 : LinearHead 16 := s2.actionValues.get t1
  set trS2T1 : TransitionSlice 16 := s2.transitions.get t1
  set vS2 : LinearHead 16 := s2.stateValue
  set hS2Q3 : LinearHead 16 := s2.actionValues.get q3.action
  have hTrS2Eq : trS2T1 = learned.transitions.get t1 := by
    dsimp only [trS2T1]; rw [hS2Tr]
  have hQPred3 := linearHead_eval16_approx hS2T1 z2 (17 / 100) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun i => (congrArg (fun x => |x| ≤ 17 / 100) (hS2QWT1 i)).mpr (hQWT1Le i))
    (by have h1 := plan_q_abs_le_of_sub (hS2BD.1 t1) (hRefAbs t1); linarith only [h1])
  have hDiff3 : |numerical32 primTgt3.value -
      numerical32 (hS2Q3.eval q3.latent).value| ≤ 141 / 100 := by
    have hDotDiff : |((List.finRange 16).map fun i =>
        numerical32 (trS2T1.rewardWeights.get i).value *
          numerical32 (z2.get i).value).sum -
        ((List.finRange 16).map fun i =>
          numerical32 (hS2T1.weights.get i).value *
            numerical32 (z2.get i).value).sum| ≤ 16 / 100 := by
      rw [plan_list_sum16_sub]
      have h1 := plan_list_sum16_abs_le (fun i =>
        numerical32 (trS2T1.rewardWeights.get i).value *
          numerical32 (z2.get i).value -
        numerical32 (hS2T1.weights.get i).value *
          numerical32 (z2.get i).value) (1 / 100) (fun i => by
        have hF : numerical32 (trS2T1.rewardWeights.get i).value *
            numerical32 (z2.get i).value -
          numerical32 (hS2T1.weights.get i).value *
            numerical32 (z2.get i).value =
          (numerical32 (trS2T1.rewardWeights.get i).value -
            numerical32 (hS2T1.weights.get i).value) *
            numerical32 (z2.get i).value := by ring
        have hD : |numerical32 (trS2T1.rewardWeights.get i).value -
            numerical32 (hS2T1.weights.get i).value| ≤ 1 / 100 := by
          have hW : numerical32 (hS2T1.weights.get i).value =
              numerical32 ((qRes.1.get t1).weights.get i).value := hS2QWT1 i
          rw [hTrS2Eq, hW]; exact hRWQDiff i
        rw [hF, abs_mul]
        have hM := mul_le_mul hD (latentScalar_abs_le (z2.get i))
          (abs_nonneg _) (by norm_num)
        linarith only [hM])
      linarith only [h1]
    have hR3Approx : |numerical32 primPred3.reward.value - (((List.finRange 16).map fun i =>
        numerical32 (trS2T1.rewardWeights.get i).value *
          numerical32 (z2.get i).value).sum +
        numerical32 trS2T1.rewardBias.value)| ≤ 1 / 50000 := by
      have h1 : |numerical32 primPred3.reward.value - (((List.finRange 16).map fun i =>
          numerical32 ((s2.transitions.get q3.action).rewardWeights.get i).value *
            numerical32 (q3.latent.get i).value).sum +
          numerical32 (s2.transitions.get q3.action).rewardBias.value)| ≤ 1 / 50000 := hTB3.2.1
      have hTrQ : s2.transitions.get q3.action = trS2T1 := by
        dsimp only [trS2T1]; rw [hQ3Act]
      rw [hTrQ, hQ3Lat] at h1; exact h1
    have hEvEq : numerical32 (hS2Q3.eval q3.latent).value =
        numerical32 (hS2T1.eval z2).value := by
      dsimp only [hS2Q3, hS2T1]; rw [hQ3Act, hQ3Lat]
    rw [hEvEq]
    have hId : numerical32 primTgt3.value - numerical32 (hS2T1.eval z2).value =
        (numerical32 primTgt3.value -
          (numerical32 primPred3.reward.value + (127 / 128) * numerical32 vNext3.value)) +
        (numerical32 primPred3.reward.value - (((List.finRange 16).map fun i =>
          numerical32 (trS2T1.rewardWeights.get i).value *
            numerical32 (z2.get i).value).sum +
          numerical32 trS2T1.rewardBias.value)) -
        (numerical32 (hS2T1.eval z2).value - (((List.finRange 16).map fun i =>
          numerical32 (hS2T1.weights.get i).value *
            numerical32 (z2.get i).value).sum +
          numerical32 hS2T1.bias.value)) +
        (((List.finRange 16).map fun i =>
          numerical32 (trS2T1.rewardWeights.get i).value *
            numerical32 (z2.get i).value).sum -
          ((List.finRange 16).map fun i =>
            numerical32 (hS2T1.weights.get i).value *
              numerical32 (z2.get i).value).sum) +
        (numerical32 trS2T1.rewardBias.value - refA t1) -
        (numerical32 hS2T1.bias.value - refA t1) +
        (127 / 128) * numerical32 vNext3.value := by ring
    rw [hId]
    have h1 := abs_le.mp hTB3.2.2.2.2.1; have h2 := abs_le.mp hR3Approx
    have h3 := abs_le.mp hQPred3; have h4 := abs_le.mp hDotDiff
    have h5T : |numerical32 trS2T1.rewardBias.value - refA t1| ≤ 1 / 1000 := by
      dsimp only [trS2T1]; rw [hS2Tr]; exact (hLTr t1).2
    have h5 := abs_le.mp h5T
    have h6 := abs_le.mp (hS2BD.1 t1); have h7 := abs_le.mp hTB3.2.2.1
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, h3.2, h4.1, h5.1, h6.2, h7.1],
      by linarith only [h1.2, h2.2, h3.1, h4.2, h5.2, h6.1, h7.2]⟩
  have hQPred3Abs : |numerical32 (hS2T1.eval z2).value| ≤ 33 / 10 := by
    have hSum := plan_list_sum16_abs_le (fun i =>
      numerical32 (hS2T1.weights.get i).value * numerical32 (z2.get i).value)
      (17 / 100) (fun i => by
        have hW : |numerical32 (hS2T1.weights.get i).value| ≤ 17 / 100 :=
          (congrArg (fun x => |x| ≤ 17 / 100) (hS2QWT1 i)).mpr (hQWT1Le i)
        rw [abs_mul]
        have hM := mul_le_mul hW (latentScalar_abs_le (z2.get i))
          (abs_nonneg _) (by norm_num)
        linarith only [hM])
    have hB : |numerical32 hS2T1.bias.value| ≤ 1 / 2 := by
      have h1 := plan_q_abs_le_of_sub (hS2BD.1 t1) (hRefAbs t1); linarith only [h1]
    have hAdd : |((List.finRange 16).map fun i =>
        numerical32 (hS2T1.weights.get i).value *
          numerical32 (z2.get i).value).sum +
        numerical32 hS2T1.bias.value| ≤ 322 / 100 :=
      le_trans (abs_add_le _ _) (by linarith only [hSum, hB])
    have h1 := plan_q_abs_le_of_sub hQPred3 hAdd
    linarith only [h1]
  have hPrim3Abs : |numerical32 primTgt3.value| ≤ 5 := by
    have hD3 : |numerical32 primTgt3.value -
        numerical32 (hS2T1.eval z2).value| ≤ 141 / 100 := by
      have hE := hDiff3; dsimp only [hS2Q3] at hE; rw [hQ3Act, hQ3Lat] at hE; exact hE
    have h1 := plan_q_abs_le_of_sub hD3 hQPred3Abs
    linarith only [h1]
  have hJoint3Abs : |numerical32 jointTgt3.value| ≤ 73 / 10 := by
    have h1 := hTB3.2.2.2.2.2.2
    have hM : max (16 * (17 / 100 : ℚ) + 1 / 2 + (16 / 14) * (17 / 100) + 88 / 100 + 1 / 10000)
        ((16 * (18 / 100) + 75 / 100) + (16 * (17 / 100) + 88 / 100) + 1 / 10000) ≤ 73 / 10 :=
      max_le (by norm_num) (by norm_num)
    exact le_trans h1 hM
  have hQUpd3 := linearHead_update_bounds hS2Q3 q3.latent primTgt3
    (17 / 100) (1 / 2) 5
    (fun i => by
      have hE : hS2Q3 = hS2T1 := congrArg (fun a => s2.actionValues.get a) hQ3Act
      have hW : numerical32 (hS2Q3.weights.get i).value =
          numerical32 ((qRes.1.get t1).weights.get i).value :=
        (congrArg (fun h : LinearHead 16 => numerical32 (h.weights.get i).value) hE).trans
          (hS2QWT1 i)
      rw [hW]; exact hQWT1Le i)
    (by
      have hE : hS2Q3 = hS2T1 := congrArg (fun a => s2.actionValues.get a) hQ3Act
      rw [hE]; have h1 := plan_q_abs_le_of_sub (hS2BD.1 t1) (hRefAbs t1); linarith only [h1])
    hPrim3Abs (by norm_num) (by norm_num) (by norm_num)
  have hVUpd3 := linearHead_update_bounds vS2 q3.latent jointTgt3
    (17 / 100) (88 / 100) (73 / 10) hS2VW hS2VB hJoint3Abs
    (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hQUpd3 hVUpd3
  have hVPred3Abs : |numerical32 (vS2.eval q3.latent).value| ≤ 37 / 10 := by
    have hSum := plan_list_sum16_abs_le (fun i =>
      numerical32 (vS2.weights.get i).value * numerical32 (q3.latent.get i).value)
      (17 / 100) (fun i => by
        have hW : |numerical32 (vS2.weights.get i).value| ≤ 17 / 100 := hS2VW i
        rw [abs_mul]
        have hM := mul_le_mul hW (latentScalar_abs_le (q3.latent.get i))
          (abs_nonneg _) (by norm_num)
        linarith only [hM])
    have hAdd : |((List.finRange 16).map fun i =>
        numerical32 (vS2.weights.get i).value *
          numerical32 (q3.latent.get i).value).sum +
        numerical32 vS2.bias.value| ≤ 36 / 10 :=
      le_trans (abs_add_le _ _) (by linarith only [hSum, hS2VB])
    have h1 := plan_q_abs_le_of_sub hVUpd3.2.2.2.1 hAdd
    linarith only [h1]
  have hVDiff3 : |numerical32 jointTgt3.value -
      numerical32 (vS2.eval q3.latent).value| ≤
      11 := le_trans (abs_sub _ _) (by linarith only [hJoint3Abs, hVPred3Abs])
  have hS3VW : ∀ i : Fin 16, |numerical32 (s3.stateValue.weights.get i).value| ≤ 29 / 100 := by
    intro i; rw [hF3.2.2.2.2.2.2.2.2]
    change |numerical32 ((vS2.update defaultPlannerStepSize q3.latent jointTgt3).weights.get
      i).value| ≤ 29 / 100
    have hW : |numerical32 (vS2.weights.get i).value| ≤ 17 / 100 := hS2VW i
    have h1 : |numerical32 ((vS2.update defaultPlannerStepSize q3.latent jointTgt3).weights.get
          i).value -
        (numerical32 (vS2.weights.get i).value +
          (1 / 100) * (numerical32 jointTgt3.value - numerical32 (vS2.eval q3.latent).value) *
            numerical32 (q3.latent.get i).value)| ≤ 1 / 30000 := hVUpd3.2.1 i
    have hP : |(1 / 100) * (numerical32 jointTgt3.value -
        numerical32 (vS2.eval q3.latent).value) *
        numerical32 (q3.latent.get i).value| ≤ 11 / 100 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      have hM := mul_le_mul hVDiff3 (latentScalar_abs_le (q3.latent.get i))
        (abs_nonneg _) (by norm_num)
      linarith only [hM]
    have hEx : |numerical32 (vS2.weights.get i).value +
        (1 / 100) * (numerical32 jointTgt3.value -
          numerical32 (vS2.eval q3.latent).value) *
          numerical32 (q3.latent.get i).value| ≤ 28 / 100 :=
      le_trans (abs_add_le _ _) (by linarith only [hW, hP])
    have h2 := plan_q_abs_le_of_sub h1 hEx; linarith only [h2]
  have hS3VB : |numerical32 s3.stateValue.bias.value| ≤ 1 := by
    rw [hF3.2.2.2.2.2.2.2.2]
    change |numerical32 (vS2.update defaultPlannerStepSize q3.latent jointTgt3).bias.value| ≤ 1
    have h1 : |numerical32 (vS2.update defaultPlannerStepSize q3.latent jointTgt3).bias.value -
        (numerical32 vS2.bias.value +
          (1 / 100) * (numerical32 jointTgt3.value - numerical32 (vS2.eval q3.latent).value))| ≤
        1 / 30000 := hVUpd3.1
    have hEx : |numerical32 vS2.bias.value +
        (1 / 100) * (numerical32 jointTgt3.value -
          numerical32 (vS2.eval q3.latent).value)| ≤ 99 / 100 := by
      have hA := abs_add_le (numerical32 vS2.bias.value)
        ((1 / 100) * (numerical32 jointTgt3.value -
          numerical32 (vS2.eval q3.latent).value))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)] at hA
      linarith only [hA, hS2VB, hVDiff3]
    have h2 := plan_q_abs_le_of_sub h1 hEx; linarith only [h2]
  set c3 : ℚ := (1 / 100) * (deltaQ + (numerical32 primTgt3.value -
    numerical32 (hS2Q3.eval q3.latent).value))
  have hC3Le : c3 ≤ -(1424 / 10000) := by
    have h1 := (abs_le.mp hDiff3).2; dsimp only [c3]; linarith only [hReal.1.2, h1]
  have hC3Abs : |c3| ≤ 19 / 100 := by
    have h1 := abs_le.mp hDiff3; dsimp only [c3]
    exact abs_le.mpr ⟨by linarith only [hReal.1.1, h1.1], by linarith only [hReal.1.2, h1.2]⟩
  have hS3T1Eq' : s3.actionValues.get t1 =
      hS2Q3.update defaultPlannerStepSize q3.latent primTgt3 := by
    have h1 := hF3.2.2.2.2.2.2.1; rw [hQ3Act] at h1; exact h1
  have hS3QWT1 : ∀ i : Fin 16, |numerical32 ((s3.actionValues.get t1).weights.get i).value -
      c3 * numerical32 (z2.get i).value| ≤ 2 / 30000 := fun i => by
    rw [hS3T1Eq']
    change |numerical32 ((hS2Q3.update defaultPlannerStepSize q3.latent primTgt3).weights.get
      i).value - c3 * numerical32 (z2.get i).value| ≤ 2 / 30000
    have h1 : |numerical32 ((hS2Q3.update defaultPlannerStepSize q3.latent primTgt3).weights.get
          i).value -
        (numerical32 (hS2Q3.weights.get i).value +
          (1 / 100) * (numerical32 primTgt3.value - numerical32 (hS2Q3.eval q3.latent).value) *
            numerical32 (q3.latent.get i).value)| ≤ 1 / 30000 := hQUpd3.2.1 i
    have h2 := hReal.2.2.2.2.2.2.1 i
    have hW2 : numerical32 (hS2Q3.weights.get i).value =
        numerical32 ((qRes.1.get t1).weights.get i).value := by
      have hE : hS2Q3 = hS2T1 := congrArg (fun a => s2.actionValues.get a) hQ3Act
      exact (congrArg (fun h : LinearHead 16 => numerical32 (h.weights.get i).value) hE).trans
        (hS2QWT1 i)
    have hL2 : numerical32 (q3.latent.get i).value = numerical32 (z2.get i).value :=
      congrArg (fun z : LatentVec 16 => numerical32 (z.get i).value) hQ3Lat
    have hId : numerical32 ((hS2Q3.update defaultPlannerStepSize
          q3.latent primTgt3).weights.get i).value - c3 * numerical32 (z2.get i).value =
        (numerical32 ((hS2Q3.update defaultPlannerStepSize q3.latent
          primTgt3).weights.get i).value -
          (numerical32 (hS2Q3.weights.get i).value +
            (1 / 100) * (numerical32 primTgt3.value -
              numerical32 (hS2Q3.eval q3.latent).value) *
              numerical32 (q3.latent.get i).value)) +
        (numerical32 ((qRes.1.get t1).weights.get i).value -
          (1 / 100) * deltaQ * numerical32 (z2.get i).value) := by
      dsimp only [c3]; rw [hW2, hL2]; ring
    rw [hId]
    have hTri := abs_add_le
      (numerical32 ((hS2Q3.update defaultPlannerStepSize q3.latent
        primTgt3).weights.get i).value -
        (numerical32 (hS2Q3.weights.get i).value +
          (1 / 100) * (numerical32 primTgt3.value -
            numerical32 (hS2Q3.eval q3.latent).value) *
            numerical32 (q3.latent.get i).value))
      (numerical32 ((qRes.1.get t1).weights.get i).value -
        (1 / 100) * deltaQ * numerical32 (z2.get i).value)
    linarith only [hTri, h1, h2]
  have hS3QWT1Abs : ∀ i : Fin 16, |numerical32 ((s3.actionValues.get t1).weights.get i).value| ≤
      1 / 5 := fun i => by
    have hP : |c3 * numerical32 (z2.get i).value| ≤ 19 / 100 := by
      rw [abs_mul]
      have hM := mul_le_mul hC3Abs (latentScalar_abs_le (z2.get i)) (abs_nonneg _) (by norm_num)
      linarith only [hM]
    have h1 := plan_q_abs_le_of_sub (hS3QWT1 i) hP; linarith only [h1]
  have hS3QWO : HeadZeroWeights (s3.actionValues.get (otherFin2 t1)) := fun i => by
    have hNE := hF3.2.2.2.2.2.2.2.1 (otherFin2 t1) (by rw [hQ3Act]; exact otherFin2_ne t1)
    change numerical32 ((s3.actionValues.get (otherFin2 t1)).weights.get i).value = 0
    rw [hNE]; exact hS2QWO i
  have hS3Shift : |numerical32 (s3.actionValues.get t1).bias.value -
      numerical32 (s2.actionValues.get t1).bias.value| ≤ 142 / 10000 := by
    have hStA : s2.actionValues.get t1 = hS2Q3 :=
      congrArg (fun a => s2.actionValues.get a) hQ3Act.symm
    change |numerical32 (s3.actionValues.get t1).bias.value -
        numerical32 (s2.actionValues.get t1).bias.value| ≤ _
    rw [hS3T1Eq', hStA]
    have h1 : |numerical32 (hS2Q3.update defaultPlannerStepSize q3.latent primTgt3).bias.value -
        (numerical32 hS2Q3.bias.value +
          (1 / 100) * (numerical32 primTgt3.value - numerical32 (hS2Q3.eval q3.latent).value))| ≤
        1 / 30000 := hQUpd3.1
    have hId : numerical32 (hS2Q3.update defaultPlannerStepSize q3.latent
          primTgt3).bias.value - numerical32 hS2Q3.bias.value =
        (numerical32 (hS2Q3.update defaultPlannerStepSize q3.latent
          primTgt3).bias.value -
          (numerical32 hS2Q3.bias.value +
            (1 / 100) * (numerical32 primTgt3.value -
              numerical32 (hS2Q3.eval q3.latent).value))) +
        (1 / 100) * (numerical32 primTgt3.value -
          numerical32 (hS2Q3.eval q3.latent).value) := by ring
    rw [hId]
    have hTri := abs_add_le
      (numerical32 (hS2Q3.update defaultPlannerStepSize q3.latent
        primTgt3).bias.value -
        (numerical32 hS2Q3.bias.value +
          (1 / 100) * (numerical32 primTgt3.value -
            numerical32 (hS2Q3.eval q3.latent).value)))
      ((1 / 100) * (numerical32 primTgt3.value -
        numerical32 (hS2Q3.eval q3.latent).value))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)] at hTri
    linarith only [hTri, h1, hDiff3]
  have hS3BD : (∀ a : Fin 2, |numerical32 (s3.actionValues.get a).bias.value - refA a| ≤
        15 / 100 + 12 / 1000 + 12 / 1000 + 142 / 10000) ∧
      numerical32 (s3.actionValues.get t1).bias.value -
        numerical32 (s3.actionValues.get (otherFin2 t1)).bias.value ≤
      211 / 1000 + 12 / 1000 + 12 / 1000 + 142 / 10000 :=
    withCue_bias_step_diff (qAct := t1)
      (fun a hNeA => hF3.2.2.2.2.2.2.2.1 a (by rw [hQ3Act]; exact hNeA))
      hS3Shift hS2BD.1 hS2BD.2
  have hS3Pop : s3.queries.populatedCount = 4 :=
    (congrArg QuerySet.populatedCount hF3.2.2.2.2.2.1).trans (hNxt3.2.2.2.1.trans hS2Pop)
  have hPop3 : 0 < s3.queries.populatedCount := by rw [hS3Pop]; decide
  have hS3Rc : s3.queries.readCursor.val = 0 :=
    (congrArg (fun qs => qs.readCursor.val) hF3.2.2.2.2.2.1).trans
      (hNxt3.2.2.2.2.trans (by rw [hS2Pop, hS2Rc]))
  have hS3Ent : s3.queries.entries = afterLearn.queries.entries :=
    ((congrArg QuerySet.entries hF3.2.2.2.2.2.1).trans hNxt3.2.1).trans hS2Ent
  set s4 := smdpDynaBackupStep s3 (v2OptionPolicy probeCfg mask3)
  have hNxt4 := querySet_next_eq s3.queries hPop3 ⟨0, by decide⟩ (by rw [hS3Pop, hS3Rc])
  have hQ4Eq : (s3.queries.nextPopulatedQuery hPop3).2.1 = ⟨z0, a0⟩ :=
    hNxt4.1.trans ((congrArg (fun v => v.get ⟨0, by decide⟩) hS3Ent).trans hALE0)
  have hB4 := withCue_zeroLatent_backup s3 mask3 t1 a0 z0 hPop3 hQ4Eq hZ0
    refA (29 / 100) 1 (189 / 1000) (by norm_num) (by norm_num) (by norm_num)
    (fun a => by rw [hF3.1, hS2Tr]; exact hLTr a)
    (fun o => by rw [hF3.2.1, hS2Opt]; exact hLOpt o)
    hS3VW hS3VB (fun a => by linarith only [hS3BD.1 a]) hRefAbs hS3QWT1Abs hS3QWO
  dsimp only at hB4
  have hS4BD : (∀ a : Fin 2, |numerical32 (s4.actionValues.get a).bias.value - refA a| ≤
        15 / 100 + 12 / 1000 + 12 / 1000 + 142 / 10000 + 16 / 1000) ∧
      numerical32 (s4.actionValues.get t1).bias.value -
        numerical32 (s4.actionValues.get (otherFin2 t1)).bias.value ≤
      211 / 1000 + 12 / 1000 + 12 / 1000 + 142 / 10000 + 16 / 1000 :=
    withCue_bias_step_diff hB4.2.2.2.2.2.2.2.1
      (le_trans hB4.2.2.2.2.2.2.2.2 (by norm_num : _ ≤ (16 / 1000 : ℚ)))
      hS3BD.1 hS3BD.2
  set hS4T1 : LinearHead 16 := s4.actionValues.get t1
  have hS4QWT1 : ∀ i : Fin 16, |numerical32 (hS4T1.weights.get i).value -
      c3 * numerical32 (z2.get i).value| ≤ 2 / 30000 := fun i =>
    (congrArg (fun x => |x - c3 * numerical32 (z2.get i).value| ≤ 2 / 30000)
      (hB4.2.2.2.2.2.1 t1 i)).mpr (hS3QWT1 i)
  have hS4QWO : HeadZeroWeights (s4.actionValues.get (otherFin2 t1)) :=
    fun i => (hB4.2.2.2.2.2.1 (otherFin2 t1) i).trans (hS3QWO i)
  have hS4EvO : numerical32 ((s4.actionValues.get (otherFin2 t1)).eval z4).value =
      numerical32 (s4.actionValues.get (otherFin2 t1)).bias.value :=
    linearHead_eval16_zeroWeights _ z4 hS4QWO
  have hS4EvT1Approx := linearHead_eval16_approx hS4T1 z4 (1 / 5) (6 / 10)
    (by norm_num) (by norm_num) (by norm_num)
    (fun i => (congrArg (fun x => |x| ≤ 1 / 5) (hB4.2.2.2.2.2.1 t1 i)).mpr (hS3QWT1Abs i))
    (by have h1 := plan_q_abs_le_of_sub (hS4BD.1 t1) (hRefAbs t1); linarith only [h1])
  have hDotT1 : ((List.finRange 16).map fun i =>
      numerical32 (hS4T1.weights.get i).value *
        numerical32 (z4.get i).value).sum ≤ -(312 / 1000) := by
    have hDiffSum : |((List.finRange 16).map fun i =>
        numerical32 (hS4T1.weights.get i).value *
          numerical32 (z4.get i).value).sum -
        c3 * ((List.finRange 16).map fun i =>
          numerical32 (z2.get i).value * numerical32 (z4.get i).value).sum| ≤ 32 / 30000 := by
      rw [← plan_list_sum16_mul_const, plan_list_sum16_sub]
      have h1 := plan_list_sum16_abs_le (fun i =>
        numerical32 (hS4T1.weights.get i).value *
          numerical32 (z4.get i).value -
        c3 * (numerical32 (z2.get i).value * numerical32 (z4.get i).value)) (2 / 30000) (fun i => by
        have hF : numerical32 (hS4T1.weights.get i).value *
            numerical32 (z4.get i).value -
          c3 * (numerical32 (z2.get i).value * numerical32 (z4.get i).value) =
          (numerical32 (hS4T1.weights.get i).value -
            c3 * numerical32 (z2.get i).value) * numerical32 (z4.get i).value := by ring
        rw [hF, abs_mul]
        have hM := mul_le_mul (hS4QWT1 i) (latentScalar_abs_le (z4.get i))
          (abs_nonneg _) (by norm_num)
        linarith only [hM])
      linarith only [h1]
    have hCProd : c3 * ((List.finRange 16).map fun i =>
        numerical32 (z2.get i).value * numerical32 (z4.get i).value).sum ≤
        -(1424 / 10000) * (220 / 100) := by
      nlinarith only [hC3Le, hDot]
    have h1 := (abs_le.mp hDiffSum).2; linarith only [h1, hCProd]
  have hp4Eq : p4 = s4 :=
    hLap.trans (runSmdpBackups_4_eq afterLearn (v2OptionPolicy probeCfg mask3) hPopAL)
  rw [hp4Eq]
  refine ⟨?_, ?_⟩
  · rw [hS4EvO]
    change (45 / 1000 : ℚ) ≤
      numerical32 (s4.actionValues.get (otherFin2 t1)).bias.value -
        numerical32 (hS4T1.eval z4).value
    have h1 := (abs_le.mp hS4EvT1Approx).2; linarith only [h1, hDotT1, hS4BD.2]
  · intro a
    rcases fin2_eq_or_eq_other t1 a with hA | hA
    · rw [hA]
      change |numerical32 (hS4T1.eval z4).value| ≤ 5
      have hSum := plan_list_sum16_abs_le (fun i =>
        numerical32 (hS4T1.weights.get i).value *
          numerical32 (z4.get i).value) (1 / 5) (fun i => by
        have hW : |numerical32 (hS4T1.weights.get i).value| ≤ 1 / 5 :=
          (congrArg (fun x => |x| ≤ 1 / 5) (hB4.2.2.2.2.2.1 t1 i)).mpr (hS3QWT1Abs i)
        rw [abs_mul]
        have hM := mul_le_mul hW (latentScalar_abs_le (z4.get i))
          (abs_nonneg _) (by norm_num)
        linarith only [hM])
      have hB : |numerical32 hS4T1.bias.value| ≤ 6 / 10 := by
        have h1 := plan_q_abs_le_of_sub (hS4BD.1 t1) (hRefAbs t1); linarith only [h1]
      have hAdd : |((List.finRange 16).map fun i =>
          numerical32 (hS4T1.weights.get i).value *
            numerical32 (z4.get i).value).sum +
          numerical32 hS4T1.bias.value| ≤ 38 / 10 :=
        le_trans (abs_add_le _ _) (by linarith only [hSum, hB])
      have h1 := plan_q_abs_le_of_sub hS4EvT1Approx hAdd
      linarith only [h1]
    · rw [hA, hS4EvO]
      have h1 := plan_q_abs_le_of_sub (hS4BD.1 (otherFin2 t1)) (hRefAbs (otherFin2 t1))
      linarith only [h1]

end AcornVerif.V2.AgentV2PerceivingFrame2Plan
