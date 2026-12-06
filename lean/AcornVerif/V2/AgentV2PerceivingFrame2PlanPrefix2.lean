module

public import AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix2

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

private structure T2BkInv (a0 a1 : Fin 2) (z0 z1 : LatentVec 16)
    (s u : ℚ) (rc : Nat) (VB dQ0 dQ1 : ℚ)
    (st : SmdpPlannerState probeCfg.plannerConfig) : Prop where
  pop : st.queries.populatedCount = 3
  wc : st.queries.writeCursor.val = 3
  rcEq : st.queries.readCursor.val = rc
  e0 : st.queries.entries.get ⟨0, by decide⟩ = ⟨z0, a0⟩
  e1 : st.queries.entries.get ⟨1, by decide⟩ = ⟨z0, a0⟩
  e2 : st.queries.entries.get ⟨2, by decide⟩ = ⟨z1, a1⟩
  tr0 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (u + 1 / 10000) (st.transitions.get a0)
  tr0B : |numerical32 (st.transitions.get a0).rewardBias.value - s * u| ≤ 1 / 25000
  tr1 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (1 / 10000) (st.transitions.get a1)
  tr1B : |numerical32 (st.transitions.get a1).rewardBias.value| ≤ 1 / 20000
  opt : ∀ o : Fin 4, OptRewardInv (1 / 10000) ((104 / 100) * u + 2 / 1000)
    (1 / 12000) (7 / 5) (st.smdpOptions.get o)
  vZW : HeadZeroWeights st.stateValue
  vTZ : TraceZeroWeights st.stateValueTrace
  vB : |numerical32 st.stateValue.bias.value| ≤ VB
  vTBLo : -(1 / 1000) ≤ numerical32 st.stateValueTrace.bias.value
  vTBHi : numerical32 st.stateValueTrace.bias.value ≤ 9 / 5 + 1 / 1000
  qZW : ∀ a : Fin 2, HeadZeroWeights (st.actionValues.get a)
  qTZ : ∀ a : Fin 2, TraceZeroWeights (st.actionValueTraces.get a)
  qB0 : |numerical32 (st.actionValues.get a0).bias.value - s * u| ≤ dQ0
  qB1 : |numerical32 (st.actionValues.get a1).bias.value| ≤ dQ1
  qTB0 : |numerical32 (st.actionValueTraces.get a0).bias.value - (127 / 128) * (4 / 5)| ≤
    1 / 5000
  qTB1 : numerical32 (st.actionValueTraces.get a1).bias.value = 1

private theorem t2_backup_step
    (st : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 : Fin 2) (hNe : a1 ≠ a0) (z0 z1 : LatentVec 16)
    (hZ0 : ZeroLatentVec z0) (hZ1 : ZeroLatentVec z1)
    (mask2 : ActionMask probeCfg.maxActions)
    (s u : ℚ) (hSUAbs : |s * u| = u) (huLo : 1 / 100 ≤ u) (huHi : u ≤ 3 / 10)
    (rc : Nat) (VB dQ0 dQ1 : ℚ) (hVBLe : VB ≤ 1) (hDQ0Le : dQ0 ≤ 1) (hDQ1Le : dQ1 ≤ 1)
    (hInv : T2BkInv a0 a1 z0 z1 s u rc VB dQ0 dQ1 st) :
    T2BkInv a0 a1 z0 z1 s u ((rc + 1) % 3)
      (VB + (11 / 1000) * u + 1 / 10000)
      (if rc % 3 = 2 then dQ0 else dQ0 + (1 / 100) * VB + 1 / 15000)
      (if rc % 3 = 2 then dQ1 + (1 / 100) * VB + 1 / 15000 else dQ1)
      (smdpDynaBackupStep st (v2OptionPolicy probeCfg mask2)) := by
  set st' := smdpDynaBackupStep st (v2OptionPolicy probeCfg mask2)
  have hPopS : 0 < st.queries.populatedCount := by rw [hInv.pop]; decide
  have hSlotLt : rc % 3 < 16 := by omega
  have hNxt := querySet_next_eq st.queries hPopS ⟨rc % 3, hSlotLt⟩ (by rw [hInv.pop, hInv.rcEq])
  have hQBAll : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value| ≤ 2 := fun a => by
    rcases fin2_cases_ne hNe a with rfl | rfl
    · have h1 := plan_q_abs_le_of_sub hInv.qB0 (by rw [hSUAbs]); linarith only [h1, huHi, hDQ0Le]
    · linarith only [hInv.qB1, hDQ1Le]
  by_cases hC2 : rc % 3 = 2
  · have hQEq : (st.queries.nextPopulatedQuery hPopS).2.1 = ⟨z1, a1⟩ :=
      hNxt.1.trans ((congrArg (fun idx => st.queries.entries.get idx) (Fin.ext hC2)).trans hInv.e2)
    have hActEq : (st.queries.nextPopulatedQuery hPopS).2.1.action = a1 := by rw [hQEq]
    have hLatZ : ZeroLatentVec (st.queries.nextPopulatedQuery hPopS).2.1.latent := by
      rw [hQEq]; exact hZ1
    have hBk := zeroLatent_backup_step st mask2 hPopS hLatZ 0 (1 / 16) 0 (1 / 80) 0 (1 / 10000)
      (1 / 10000) ((104 / 100) * u + 2 / 1000) (1 / 12000) (7 / 5) VB 2
      ((104 / 100) * u + 4 / 1000) 0 (1 / 20000) dQ1
      (by rw [hActEq]; exact hInv.tr1) (hInv.opt _) hInv.vZW hInv.qZW hInv.vB hQBAll
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [huHi]) (by linarith only [hVBLe]) (by norm_num)
      (by linarith only [huLo]) (by linarith only [huLo]) (by linarith only [huHi])
      (by rw [hActEq, sub_zero]; exact hInv.tr1B) (by rw [hActEq, sub_zero]; exact hInv.qB1)
    have hQSt : st'.queries = (st.queries.nextPopulatedQuery hPopS).2.2 := hBk.2.2.2.2.2.1
    refine ⟨(congrArg QuerySet.populatedCount hQSt).trans (hNxt.2.2.2.1.trans hInv.pop),
      (congrArg (fun qs => qs.writeCursor.val) hQSt).trans
        ((congrArg Fin.val hNxt.2.2.1).trans hInv.wc),
      (congrArg (fun qs => qs.readCursor.val) hQSt).trans
        (hNxt.2.2.2.2.trans (by rw [hInv.pop, hInv.rcEq])),
      (congrArg (fun qs => qs.entries.get ⟨0, by decide⟩) hQSt).trans
        ((congrArg (fun v => v.get ⟨0, by decide⟩) hNxt.2.1).trans hInv.e0),
      (congrArg (fun qs => qs.entries.get ⟨1, by decide⟩) hQSt).trans
        ((congrArg (fun v => v.get ⟨1, by decide⟩) hNxt.2.1).trans hInv.e1),
      (congrArg (fun qs => qs.entries.get ⟨2, by decide⟩) hQSt).trans
        ((congrArg (fun v => v.get ⟨2, by decide⟩) hNxt.2.1).trans hInv.e2),
      by rw [hBk.1]; exact hInv.tr0, by rw [hBk.1]; exact hInv.tr0B,
      by rw [hBk.1]; exact hInv.tr1, by rw [hBk.1]; exact hInv.tr1B,
      fun o => by rw [hBk.2.1]; exact hInv.opt o, hBk.2.2.2.2.2.2.1,
      by rw [hBk.2.2.1]; exact hInv.vTZ,
      by have h1 : |numerical32 st'.stateValue.bias.value| ≤
          VB + (1 / 100) * ((104 / 100) * u + 4 / 1000) + 1 / 20000 := hBk.2.2.2.2.2.2.2.2.1
         linarith only [h1, huLo],
      by rw [hBk.2.2.1]; exact hInv.vTBLo, by rw [hBk.2.2.1]; exact hInv.vTBHi,
      hBk.2.2.2.2.2.2.2.1, fun a => by rw [hBk.2.2.2.1]; exact hInv.qTZ a, ?_, ?_,
      by rw [hBk.2.2.2.1]; exact hInv.qTB0, by rw [hBk.2.2.2.1]; exact hInv.qTB1⟩
    · simp only [hC2, ↓reduceIte]
      have hNE := hBk.2.2.2.2.2.2.2.2.2.1 a0 (by rw [hActEq]; exact fun h => hNe h.symm)
      change |numerical32 (st'.actionValues.get a0).bias.value - s * u| ≤ _
      rw [hNE]; exact hInv.qB0
    · simp only [hC2, ↓reduceIte]
      have h1 : |numerical32 (st'.actionValues.get _).bias.value - 0| ≤
          dQ1 + (1 / 100) * (1 / 20000 + VB) + 1 / 20000 := hBk.2.2.2.2.2.2.2.2.2.2
      rw [hActEq, sub_zero] at h1; linarith only [h1]
  · have hQEq : (st.queries.nextPopulatedQuery hPopS).2.1 = ⟨z0, a0⟩ := by
      refine hNxt.1.trans ?_
      have hC : rc % 3 = 0 ∨ rc % 3 = 1 := by omega
      rcases hC with h0 | h1
      · exact (congrArg (fun idx => st.queries.entries.get idx) (Fin.ext h0)).trans hInv.e0
      · exact (congrArg (fun idx => st.queries.entries.get idx) (Fin.ext h1)).trans hInv.e1
    have hActEq : (st.queries.nextPopulatedQuery hPopS).2.1.action = a0 := by rw [hQEq]
    have hLatZ : ZeroLatentVec (st.queries.nextPopulatedQuery hPopS).2.1.latent := by
      rw [hQEq]; exact hZ0
    have hBk := zeroLatent_backup_step st mask2 hPopS hLatZ 0 (1 / 16) 0 (1 / 80) 0
      (u + 1 / 10000) (1 / 10000) ((104 / 100) * u + 2 / 1000) (1 / 12000) (7 / 5) VB 2
      ((104 / 100) * u + 4 / 1000) (s * u) (1 / 25000) dQ0
      (by rw [hActEq]; exact hInv.tr0) (hInv.opt _) hInv.vZW hInv.qZW hInv.vB hQBAll
      (by norm_num) (by norm_num) (by norm_num) (by linarith only [huHi]) (by norm_num)
      (by norm_num) (by linarith only [huHi]) (by linarith only [hVBLe]) (by norm_num)
      (by linarith only [huLo]) (by linarith only [huLo]) (by linarith only [huHi])
      (by rw [hActEq]; exact hInv.tr0B) (by rw [hActEq]; exact hInv.qB0)
    have hQSt : st'.queries = (st.queries.nextPopulatedQuery hPopS).2.2 := hBk.2.2.2.2.2.1
    refine ⟨(congrArg QuerySet.populatedCount hQSt).trans (hNxt.2.2.2.1.trans hInv.pop),
      (congrArg (fun qs => qs.writeCursor.val) hQSt).trans
        ((congrArg Fin.val hNxt.2.2.1).trans hInv.wc),
      (congrArg (fun qs => qs.readCursor.val) hQSt).trans
        (hNxt.2.2.2.2.trans (by rw [hInv.pop, hInv.rcEq])),
      (congrArg (fun qs => qs.entries.get ⟨0, by decide⟩) hQSt).trans
        ((congrArg (fun v => v.get ⟨0, by decide⟩) hNxt.2.1).trans hInv.e0),
      (congrArg (fun qs => qs.entries.get ⟨1, by decide⟩) hQSt).trans
        ((congrArg (fun v => v.get ⟨1, by decide⟩) hNxt.2.1).trans hInv.e1),
      (congrArg (fun qs => qs.entries.get ⟨2, by decide⟩) hQSt).trans
        ((congrArg (fun v => v.get ⟨2, by decide⟩) hNxt.2.1).trans hInv.e2),
      by rw [hBk.1]; exact hInv.tr0, by rw [hBk.1]; exact hInv.tr0B,
      by rw [hBk.1]; exact hInv.tr1, by rw [hBk.1]; exact hInv.tr1B,
      fun o => by rw [hBk.2.1]; exact hInv.opt o, hBk.2.2.2.2.2.2.1,
      by rw [hBk.2.2.1]; exact hInv.vTZ,
      by have h1 : |numerical32 st'.stateValue.bias.value| ≤
          VB + (1 / 100) * ((104 / 100) * u + 4 / 1000) + 1 / 20000 := hBk.2.2.2.2.2.2.2.2.1
         linarith only [h1, huLo],
      by rw [hBk.2.2.1]; exact hInv.vTBLo, by rw [hBk.2.2.1]; exact hInv.vTBHi,
      hBk.2.2.2.2.2.2.2.1, fun a => by rw [hBk.2.2.2.1]; exact hInv.qTZ a, ?_, ?_,
      by rw [hBk.2.2.2.1]; exact hInv.qTB0, by rw [hBk.2.2.2.1]; exact hInv.qTB1⟩
    · simp only [hC2, ↓reduceIte]
      have h1 : |numerical32 (st'.actionValues.get _).bias.value - s * u| ≤
          dQ0 + (1 / 100) * (1 / 25000 + VB) + 1 / 20000 := hBk.2.2.2.2.2.2.2.2.2.2
      rw [hActEq] at h1; linarith only [h1]
    · simp only [hC2, ↓reduceIte]
      have hNE := hBk.2.2.2.2.2.2.2.2.2.1 a1 (by rw [hActEq]; exact hNe)
      change |numerical32 (st'.actionValues.get a1).bias.value| ≤ _
      rw [hNE]; exact hInv.qB1

private theorem t2BkInv_mono {a0 a1 : Fin 2} {z0 z1 : LatentVec 16}
    {s u : ℚ} {rc : Nat} {VB dQ0 dQ1 VB' dQ0' dQ1' : ℚ}
    {st : SmdpPlannerState probeCfg.plannerConfig}
    (h : T2BkInv a0 a1 z0 z1 s u rc VB dQ0 dQ1 st)
    (hV : VB ≤ VB') (h0 : dQ0 ≤ dQ0') (h1 : dQ1 ≤ dQ1') :
    T2BkInv a0 a1 z0 z1 s u rc VB' dQ0' dQ1' st :=
  ⟨h.pop, h.wc, h.rcEq, h.e0, h.e1, h.e2, h.tr0, h.tr0B, h.tr1, h.tr1B,
   h.opt, h.vZW, h.vTZ, le_trans h.vB hV, h.vTBLo, h.vTBHi, h.qZW, h.qTZ,
   le_trans h.qB0 h0, le_trans h.qB1 h1, h.qTB0, h.qTB1⟩

theorem planner_t2_step
    (p2 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 : Fin 2) (hNe : a1 ≠ a0) (z0 z1 z2 : LatentVec 16)
    (hZ0 : ZeroLatentVec z0) (hZ1 : ZeroLatentVec z1)
    (s R1 : ℚ) (hS : s = 1 ∨ s = -1) (hR1Lo : 1 ≤ R1) (hR1Hi : R1 ≤ 30)
    (hP2 : PrefixP2 a0 a1 z0 s R1 p2)
    (mask2 : ActionMask probeCfg.maxActions)
    (r2 : ModelReward) (hR2Eq : numerical32 r2.value = 0)
    (optTgt1 : Vector UnitProb 4) (ext1 : Vector LatentScalar 4)
    (trEv : TrackEvent probeCfg.plannerConfig.model.optionCount) :
    let inp2 : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨z1, a1, r2, z2, oneUnit, oneUnit, optTgt1, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask2 z2, Vector.replicate 4 oneUnit, ext1, trEv⟩
    PrefixP3 a0 a1 z0 z1 s R1
      (smdpLearnAndPlanCosted p2 (v2OptionPolicy probeCfg mask2) inp2).val.1 := by
  intro inp2
  have hSAbs : |s| = 1 := by rcases hS with rfl | rfl <;> norm_num
  set u : ℚ := R1 / 100
  have huLo : 1 / 100 ≤ u := by dsimp only [u]; linarith only [hR1Lo]
  have huHi : u ≤ 3 / 10 := by dsimp only [u]; linarith only [hR1Hi]
  have hSUAbs : |s * u| = u := by
    rw [abs_mul, hSAbs, one_mul, abs_of_nonneg (by linarith only [huLo])]
  have hP2VB : |numerical32 p2.stateValue.bias.value| ≤ (104 / 100) * u + 1 / 500 := hP2.vB
  have hP2QB0 : |numerical32 (p2.actionValues.get a0).bias.value - s * u| ≤
      (5 / 100) * u + 1 / 1000 := hP2.qB0
  have hML := smdpModelLearn_fields p2 inp2
  set learned := (smdpModelLearnCosted p2 inp2).val
  have hTr1U := transitionSlice_update_bounds (p2.transitions.get a1) z1 z2 r2 0 (1 / 16) 0 0 0 0
    hP2.tr1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [hR2Eq, abs_zero]; norm_num) true (fun _ => hZ1)
  dsimp only at hTr1U
  have hPred1 : |numerical32 ((p2.transitions.get a1).predictCosted z1).val.reward.value| ≤
      1 / 50000 := by
    have hTP := transitionSlice_predict_bounds (p2.transitions.get a1) z1 0 (1 / 16) 0 0 0 0
      hP2.tr1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 : |numerical32 ((p2.transitions.get a1).predictCosted z1).val.reward.value -
        (((List.finRange 16).map fun i =>
          numerical32 ((p2.transitions.get a1).rewardWeights.get i).value *
            numerical32 (z1.get i).value).sum +
          numerical32 (p2.transitions.get a1).rewardBias.value)| ≤ 1 / 50000 := hTP.2
    have hS0 : ((List.finRange 16).map fun i =>
        numerical32 ((p2.transitions.get a1).rewardWeights.get i).value *
          numerical32 (z1.get i).value).sum = 0 := list_sum16_zero_right _ z1 hZ1
    rw [hS0, zero_add] at h2
    have h1 := plan_q_abs_le_of_sub h2 hP2.tr1.rewB; linarith only [h1]
  have hLTr0 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (u + 1 / 10000) (learned.transitions.get a0) := by
    rw [hML.2.1 a0 (fun h => hNe h.symm)]; exact hP2.tr0
  have hLTr0B : |numerical32 (learned.transitions.get a0).rewardBias.value - s * u| ≤
      1 / 25000 := by rw [hML.2.1 a0 (fun h => hNe h.symm)]; exact hP2.tr0B
  have hLTr1Eq : learned.transitions.get a1 =
      ((p2.transitions.get a1).updateCosted defaultPlannerStepSize z1 z2 r2).val := hML.1
  have hLTr1 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (1 / 10000) (learned.transitions.get a1) := by
    rw [hLTr1Eq]
    exact transInv_mono hTr1U.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hR2Eq, abs_zero]; norm_num)
  have hLTr1B : |numerical32 (learned.transitions.get a1).rewardBias.value| ≤ 1 / 20000 := by
    rw [hLTr1Eq]
    have hRB1 : numerical32 (p2.transitions.get a1).rewardBias.value = 0 :=
      abs_eq_zero.mp (le_antisymm hP2.tr1.rewB (abs_nonneg _))
    have hA : |numerical32 ((p2.transitions.get a1).updateCosted defaultPlannerStepSize z1 z2
          r2).val.rewardBias.value -
        (1 / 100) * (-numerical32 ((p2.transitions.get a1).predictCosted z1).val.reward.value)| ≤
        1 / 30000 := by
      have h1 := hTr1U.2.2.1; rw [hRB1, zero_add, hR2Eq, zero_sub] at h1; exact h1
    have hEx : |(1 / 100) * (-numerical32
        ((p2.transitions.get a1).predictCosted z1).val.reward.value)| ≤ 1 / 5000000 := by
      rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      linarith only [hPred1]
    have h1 := plan_q_abs_le_of_sub hA hEx; linarith only [h1]
  have hLOpt : ∀ o : Fin 4, OptRewardInv (1 / 10000) ((104 / 100) * u + 2 / 1000)
      (1 / 12000) (7 / 5) (learned.smdpOptions.get o) := by
    intro o; rw [hML.2.2.1 o]
    change OptRewardInv _ _ _ _ (((p2.smdpOptions.get o).updateCosted .retrace
      defaultPlannerLambda defaultPlannerStepSize (optTgt1.get o) oneUnit
      ((v2OptionTermProbs probeCfg).get o) ((v2OptionNextPolicies probeCfg mask2 z2).get o)
      z1 z2 a1 r2).val)
    rw [v2OptionTermProbs_get o, v2OptionNextPolicies_get mask2 z2 o]
    have hU := smdpOptionModel_update_reward_inv (p2.smdpOptions.get o)
      (p2.optionsGammaAligned o) mask2 o (optTgt1.get o) oneUnit z1 z2 a1 r2 0 (1 / 25000)
      (u + 1 / 1000) (1 / 20000) (4 / 5) 0 (2 * u + 1 / 100) (hP2.opt o)
      (by rw [hR2Eq, abs_zero]) (fun i => by rw [hZ1 i, abs_zero]) (by norm_num) (by norm_num)
      (by norm_num) (by linarith only [huHi]) (by norm_num) (by norm_num)
      (by linarith only []) (by linarith only [huHi])
    exact optRewardInv_mono hU (by linarith only [huHi]) (by linarith only [huLo])
      (by norm_num) (by norm_num)
  have hPush := querySet_push_eq p2.queries probeCfg.plannerConfig.queryCapacityPos ⟨z1, a1⟩
    (by rw [hP2.pop]; decide)
  set realTc := offPolicyTraceWeight .retrace defaultPlannerLambda oneUnit oneUnit
  set realRho := realTransitionWeight .retrace oneUnit oneUnit
  have hTcEq : realTc = defaultPlannerLambda := retraceWeight_default_one_one
  have hTcB := retraceWeight_default_bounds oneUnit oneUnit
  have hVNext : numerical32 (p2.stateValue.eval z2).value =
      numerical32 p2.stateValue.bias.value := linearHead_eval16_zeroWeights p2.stateValue z2 hP2.vZW
  set realTgt := bellmanTarget defaultPlannerGamma r2 (p2.stateValue.eval z2)
  have hRTApprox := bellmanTarget_approx r2 (p2.stateValue.eval z2)
    (by rw [hR2Eq, abs_zero]; norm_num) (by rw [hVNext]; linarith only [hP2VB, huHi])
  have hRTAbs : |numerical32 realTgt.value| ≤ (104 / 100) * u + 1 / 400 := by
    have hEx : |numerical32 r2.value + (127 / 128) * numerical32 (p2.stateValue.eval z2).value| ≤
        (104 / 100) * u + 1 / 500 := by
      rw [hR2Eq, zero_add, hVNext, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 127 / 128)]
      linarith only [hP2VB, huLo]
    have h1 := plan_q_abs_le_of_sub hRTApprox hEx; linarith only [h1]
  have hQBAll2 : ∀ a : Fin 2, |numerical32 (p2.actionValues.get a).bias.value| ≤ 1 :=
    fun a => by
    rcases fin2_cases_ne hNe a with rfl | rfl
    · have h1 := plan_q_abs_le_of_sub hP2QB0 (by rw [hSUAbs]); linarith only [h1, huHi]
    · linarith only [hP2.qB1]
  have hQTBAll2 : ∀ a : Fin 2, |numerical32 (p2.actionValueTraces.get a).bias.value| ≤ 1 :=
    fun a => by
      rcases fin2_cases_ne hNe a with rfl | rfl
      · rw [hP2.qTB0]; norm_num
      · rw [hP2.qTB1, abs_zero]; norm_num
  set qRes := (updateRealActionValuesCosted defaultPlannerGamma defaultPlannerStepSize realTc
    p2.actionValues p2.actionValueTraces z1 a1 realTgt).val
  set vRes := (updateRealStateValueCosted defaultPlannerGamma defaultPlannerStepSize realTc
    realRho p2.stateValue p2.stateValueTrace z1 realTgt).val
  have hQU := updateRealActionValues_bounds realTc p2.actionValues p2.actionValueTraces z1 a1
    realTgt 0 1 0 1 ((104 / 100) * u + 1 / 400)
    (fun a => headZeroWeights_abs_zero (hP2.qZW a)) hQBAll2
    (fun a => traceZeroWeights_abs_zero (hP2.qTZ a)) hQTBAll2 hRTAbs
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [huHi])
  have hVU := updateRealStateValue_bounds realTc realRho p2.stateValue p2.stateValueTrace z1
    realTgt 0 1 0 (1 + 1 / 50000) ((104 / 100) * u + 1 / 400) hTcB.2
    (headZeroWeights_abs_zero hP2.vZW) (by linarith only [hP2VB, huHi])
    (traceZeroWeights_abs_zero hP2.vTZ) hP2.vTBLo hP2.vTBHi (by norm_num) hRTAbs
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [huHi])
  have hQTB0 : |numerical32 (qRes.2.get a0).bias.value - (127 / 128) * (4 / 5)| ≤ 1 / 5000 := by
    have hA : |numerical32 (qRes.2.get a0).bias.value -
        ((127 / 128) * numerical32 realTc.value *
          numerical32 (p2.actionValueTraces.get a0).bias.value +
          if a0 = a1 then 1 else 0)| ≤ 1 / 50000 := hQU.1 a0
    have hNe' : a0 ≠ a1 := fun h => hNe h.symm
    simp only [hNe', ↓reduceIte, add_zero] at hA
    rw [hP2.qTB0, mul_one] at hA
    have hLam := defaultPlannerLambda_approx
    have hTcN : numerical32 realTc.value = numerical32 defaultPlannerLambda.value := by rw [hTcEq]
    rw [hTcN] at hA
    have hId : numerical32 (qRes.2.get a0).bias.value - (127 / 128) * (4 / 5) =
        (numerical32 (qRes.2.get a0).bias.value -
          (127 / 128) * numerical32 defaultPlannerLambda.value) +
        (127 / 128) * (numerical32 defaultPlannerLambda.value - 4 / 5) := by ring
    rw [hId]
    have hTri := abs_add_le
      (numerical32 (qRes.2.get a0).bias.value -
        (127 / 128) * numerical32 defaultPlannerLambda.value)
      ((127 / 128) * (numerical32 defaultPlannerLambda.value - 4 / 5))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 127 / 128)] at hTri
    linarith only [hTri, hA, hLam]
  have hQTB1 : numerical32 (qRes.2.get a1).bias.value = 1 := hQU.2.2.1 a1 hP2.qTB1 rfl
  have hQTZ : ∀ a : Fin 2, TraceZeroWeights (qRes.2.get a) := fun a i =>
    hQU.2.2.2.1 a i (hP2.qTZ a i) (Or.inr (hZ1 i))
  have hQZW : ∀ a : Fin 2, HeadZeroWeights (qRes.1.get a) := fun a i =>
    (hQU.2.2.2.2.2.2.2.1 a i (hQTZ a i)).trans (hP2.qZW a i)
  have hDeltaQ2 : |numerical32 realTgt.value -
      numerical32 ((p2.actionValues.get a1).eval z1).value| ≤ (104 / 100) * u + 3 / 1000 := by
    have hP1E : numerical32 ((p2.actionValues.get a1).eval z1).value =
        numerical32 (p2.actionValues.get a1).bias.value := hQU.2.2.2.2.2.2.2.2.2 (hP2.qZW a1)
    rw [hP1E]; exact le_trans (abs_sub _ _) (by linarith only [hRTAbs, hP2.qB1])
  have hQB0 : |numerical32 (qRes.1.get a0).bias.value - s * u| ≤
      (6 / 100) * u + 11 / 10000 := by
    have hA : |numerical32 (qRes.1.get a0).bias.value -
        (numerical32 (p2.actionValues.get a0).bias.value +
          (1 / 100) * (numerical32 realTgt.value -
            numerical32 ((p2.actionValues.get a1).eval z1).value) *
            numerical32 (qRes.2.get a0).bias.value)| ≤ 1 / 30000 := hQU.2.2.2.2.2.1 a0
    have hT0Abs : |numerical32 (qRes.2.get a0).bias.value| ≤ 8 / 10 := by
      have h1 := plan_q_abs_le_of_sub hQTB0
        (by norm_num : |(127 / 128 : ℚ) * (4 / 5)| ≤ 795 / 1000)
      linarith only [h1]
    have hProd : |(1 / 100) * (numerical32 realTgt.value -
        numerical32 ((p2.actionValues.get a1).eval z1).value) *
        numerical32 (qRes.2.get a0).bias.value| ≤ (9 / 1000) * u + 3 / 100000 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      have h1 := mul_le_mul hDeltaQ2 hT0Abs (abs_nonneg _) (by linarith only [huLo])
      linarith only [h1, huLo]
    have hId : numerical32 (qRes.1.get a0).bias.value - s * u =
        (numerical32 (qRes.1.get a0).bias.value -
          (numerical32 (p2.actionValues.get a0).bias.value +
            (1 / 100) * (numerical32 realTgt.value -
              numerical32 ((p2.actionValues.get a1).eval z1).value) *
              numerical32 (qRes.2.get a0).bias.value)) +
        ((numerical32 (p2.actionValues.get a0).bias.value - s * u) +
          (1 / 100) * (numerical32 realTgt.value -
            numerical32 ((p2.actionValues.get a1).eval z1).value) *
            numerical32 (qRes.2.get a0).bias.value) := by ring
    rw [hId]
    have hT1 := abs_add_le
      (numerical32 (qRes.1.get a0).bias.value -
        (numerical32 (p2.actionValues.get a0).bias.value +
          (1 / 100) * (numerical32 realTgt.value -
            numerical32 ((p2.actionValues.get a1).eval z1).value) *
            numerical32 (qRes.2.get a0).bias.value))
      ((numerical32 (p2.actionValues.get a0).bias.value - s * u) +
        (1 / 100) * (numerical32 realTgt.value -
          numerical32 ((p2.actionValues.get a1).eval z1).value) *
          numerical32 (qRes.2.get a0).bias.value)
    have hT2 := abs_add_le (numerical32 (p2.actionValues.get a0).bias.value - s * u)
      ((1 / 100) * (numerical32 realTgt.value -
        numerical32 ((p2.actionValues.get a1).eval z1).value) *
        numerical32 (qRes.2.get a0).bias.value)
    linarith only [hT1, hT2, hA, hP2QB0, hProd, huLo]
  have hQB1 : |numerical32 (qRes.1.get a1).bias.value| ≤ (11 / 1000) * u + 45 / 100000 := by
    have hA : |numerical32 (qRes.1.get a1).bias.value -
        (numerical32 (p2.actionValues.get a1).bias.value +
          (1 / 100) * (numerical32 realTgt.value -
            numerical32 ((p2.actionValues.get a1).eval z1).value) *
            numerical32 (qRes.2.get a1).bias.value)| ≤ 1 / 30000 := hQU.2.2.2.2.2.1 a1
    rw [hQTB1, mul_one] at hA
    have hEx : |numerical32 (p2.actionValues.get a1).bias.value +
        (1 / 100) * (numerical32 realTgt.value -
          numerical32 ((p2.actionValues.get a1).eval z1).value)| ≤
        (11 / 1000) * u + 37 / 100000 := by
      have hTri := abs_add_le (numerical32 (p2.actionValues.get a1).bias.value)
        ((1 / 100) * (numerical32 realTgt.value -
          numerical32 ((p2.actionValues.get a1).eval z1).value))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)] at hTri
      linarith only [hTri, hP2.qB1, hDeltaQ2, huLo]
    have h1 := plan_q_abs_le_of_sub hA hEx; linarith only [h1]
  have hVTZ : TraceZeroWeights vRes.2 := fun i => hVU.2.2.1 i (hP2.vTZ i) (hZ1 i)
  have hVZW : HeadZeroWeights vRes.1 := fun i => (hVU.2.2.2.2.2.1 i (hVTZ i)).trans (hP2.vZW i)
  have hVTBLo : -(1 / 1000) ≤ numerical32 vRes.2.bias.value := hVU.1.1
  have hVTBHi : numerical32 vRes.2.bias.value ≤ 9 / 5 + 1 / 1000 := by
    have h1 : numerical32 vRes.2.bias.value ≤ (4 / 5) * (1 + 1 / 50000) + 1 + 1 / 50000 := hVU.1.2
    linarith only [h1]
  have hVB : |numerical32 vRes.1.bias.value| ≤ (105 / 100) * u + 22 / 10000 := by
    have hVP2 : numerical32 (p2.stateValue.eval z1).value =
        numerical32 p2.stateValue.bias.value := hVU.2.2.2.2.2.2.2 hP2.vZW
    have hA : |numerical32 vRes.1.bias.value - (numerical32 p2.stateValue.bias.value +
        (1 / 100) * (numerical32 realTgt.value - numerical32 p2.stateValue.bias.value) *
          numerical32 vRes.2.bias.value)| ≤ 1 / 30000 := by
      have h1 : |numerical32 vRes.1.bias.value - (numerical32 p2.stateValue.bias.value +
          (1 / 100) * (numerical32 realTgt.value -
            numerical32 (p2.stateValue.eval z1).value) *
            numerical32 vRes.2.bias.value)| ≤ 1 / 30000 := hVU.2.2.2.1
      rw [hVP2] at h1; exact h1
    have hVDiff : |numerical32 realTgt.value - numerical32 p2.stateValue.bias.value| ≤
        (1 / 100) * u + 1 / 10000 := by
      have hId : numerical32 realTgt.value - numerical32 p2.stateValue.bias.value =
          (numerical32 realTgt.value - (numerical32 r2.value +
            (127 / 128) * numerical32 (p2.stateValue.eval z2).value)) -
          (1 / 128) * numerical32 p2.stateValue.bias.value := by
        rw [hR2Eq, zero_add, hVNext]; ring
      rw [hId]
      have hTri := abs_sub
        (numerical32 realTgt.value - (numerical32 r2.value +
          (127 / 128) * numerical32 (p2.stateValue.eval z2).value))
        ((1 / 128) * numerical32 p2.stateValue.bias.value)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 128)] at hTri
      linarith only [hTri, hRTApprox, hP2VB, huLo]
    have hTrAbs : |numerical32 vRes.2.bias.value| ≤ 2 :=
      abs_le.mpr ⟨by linarith only [hVTBLo], by linarith only [hVTBHi]⟩
    have hProd : |(1 / 100) * (numerical32 realTgt.value - numerical32 p2.stateValue.bias.value) *
        numerical32 vRes.2.bias.value| ≤ (1 / 1000) * u + 1 / 100000 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      have h1 := mul_le_mul hVDiff hTrAbs (abs_nonneg _) (by linarith only [huLo])
      linarith only [h1, huLo]
    have hEx : |numerical32 p2.stateValue.bias.value +
        (1 / 100) * (numerical32 realTgt.value - numerical32 p2.stateValue.bias.value) *
          numerical32 vRes.2.bias.value| ≤ (105 / 100) * u + 21 / 10000 :=
      le_trans (abs_add_le _ _) (by linarith only [hP2VB, hProd, huLo])
    have h1 := plan_q_abs_le_of_sub hA hEx; linarith only [h1]
  set afterLearn : SmdpPlannerState probeCfg.plannerConfig :=
    { learned with
      queries := learned.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z1, a1⟩
      stateValue := vRes.1
      stateValueTrace := vRes.2
      actionValues := qRes.1
      actionValueTraces := qRes.2 }
  have hLap : (smdpLearnAndPlanCosted p2 (v2OptionPolicy probeCfg mask2) inp2).val.1 =
      (runSmdpBackups 4 afterLearn (v2OptionPolicy probeCfg mask2)).1 := by
    have hF := smdpLearnAndPlan_fields p2 (v2OptionPolicy probeCfg mask2) inp2
    dsimp only at hF
    rw [hML.2.2.2.2.1, hML.2.2.2.2.2.1, hML.2.2.2.2.2.2.1, hML.2.2.2.2.2.2.2.1] at hF
    exact hF
  have hALQ : afterLearn.queries =
      p2.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z1, a1⟩ :=
    congrArg (fun qs => qs.push probeCfg.plannerConfig.queryCapacityPos ⟨z1, a1⟩) hML.2.2.2.1
  have hPopAL : 0 < afterLearn.queries.populatedCount := by
    have h1 : afterLearn.queries.populatedCount = 3 :=
      (congrArg QuerySet.populatedCount hALQ).trans (hPush.1.trans (by rw [hP2.pop]))
    rw [h1]; decide
  have hALE0 : afterLearn.queries.entries.get ⟨0, by decide⟩ = ⟨z0, a0⟩ :=
    (congrArg (fun qs => qs.entries.get ⟨0, by decide⟩) hALQ).trans
      ((hPush.2.2.2.2 ⟨0, by decide⟩ (by rw [hP2.pop]; decide)).trans hP2.e0)
  have hALE1 : afterLearn.queries.entries.get ⟨1, by decide⟩ = ⟨z0, a0⟩ :=
    (congrArg (fun qs => qs.entries.get ⟨1, by decide⟩) hALQ).trans
      ((hPush.2.2.2.2 ⟨1, by decide⟩ (by rw [hP2.pop]; decide)).trans hP2.e1)
  have hALE2 : afterLearn.queries.entries.get ⟨2, by decide⟩ = ⟨z1, a1⟩ :=
    (congrArg (fun qs => qs.entries.get ⟨2, by decide⟩) hALQ).trans
      ((congrArg (fun idx => (p2.queries.push probeCfg.plannerConfig.queryCapacityPos
        ⟨z1, a1⟩).entries.get idx) (Fin.ext hP2.pop)).symm.trans hPush.2.2.2.1)
  have h0 : T2BkInv a0 a1 z0 z1 s u 0 ((105 / 100) * u + 22 / 10000)
      ((6 / 100) * u + 11 / 10000) ((11 / 1000) * u + 45 / 100000) afterLearn :=
    ⟨(congrArg QuerySet.populatedCount hALQ).trans (hPush.1.trans (by rw [hP2.pop])),
     (congrArg (fun qs => qs.writeCursor.val) hALQ).trans
       (hPush.2.1.trans (by rw [hP2.pop]; decide)),
     (congrArg (fun qs => qs.readCursor.val) hALQ).trans
       ((congrArg Fin.val hPush.2.2.1).trans hP2.rc),
     hALE0, hALE1, hALE2, hLTr0, hLTr0B, hLTr1, hLTr1B, hLOpt, hVZW, hVTZ, hVB, hVTBLo, hVTBHi,
     hQZW, hQTZ, hQB0, hQB1, hQTB0, hQTB1⟩
  have h1 : T2BkInv a0 a1 z0 z1 s u 1 ((1061 / 1000) * u + 23 / 10000)
      ((71 / 1000) * u + 12 / 10000) ((11 / 1000) * u + 45 / 100000)
      (smdpDynaBackupStep afterLearn (v2OptionPolicy probeCfg mask2)) :=
    t2BkInv_mono (t2_backup_step afterLearn a0 a1 hNe z0 z1 hZ0 hZ1 mask2 s u hSUAbs huLo
      huHi 0 _ _ _ (by linarith only [huHi]) (by linarith only [huHi]) (by linarith only [huHi])
      h0) (by linarith only [])
      (by simp only [Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte]; linarith only [huLo])
      (by simp only [Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte]; exact le_rfl)
  have h2 : T2BkInv a0 a1 z0 z1 s u 2 ((1072 / 1000) * u + 24 / 10000)
      ((82 / 1000) * u + 13 / 10000) ((11 / 1000) * u + 45 / 100000) _ :=
    t2BkInv_mono (t2_backup_step _ a0 a1 hNe z0 z1 hZ0 hZ1 mask2 s u hSUAbs huLo huHi 1
      _ _ _ (by linarith only [huHi]) (by linarith only [huHi]) (by linarith only [huHi]) h1)
      (by linarith only [])
      (by simp only [Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte]; linarith only [huLo])
      (by simp only [Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte]; exact le_rfl)
  have h3 : T2BkInv a0 a1 z0 z1 s u 0 ((1083 / 1000) * u + 25 / 10000)
      ((82 / 1000) * u + 13 / 10000) ((22 / 1000) * u + 6 / 10000) _ :=
    t2BkInv_mono (t2_backup_step _ a0 a1 hNe z0 z1 hZ0 hZ1 mask2 s u hSUAbs huLo huHi 2
      _ _ _ (by linarith only [huHi]) (by linarith only [huHi]) (by linarith only [huHi]) h2)
      (by linarith only [])
      (by simp only [Nat.reduceMod, ↓reduceIte]; exact le_rfl)
      (by simp only [Nat.reduceMod, ↓reduceIte]; linarith only [huLo])
  have h4 : T2BkInv a0 a1 z0 z1 s u 1 ((11 / 10) * u + 1 / 200)
      ((1 / 10) * u + 2 / 1000) ((25 / 1000) * u + 1 / 1000) _ :=
    t2BkInv_mono (t2_backup_step _ a0 a1 hNe z0 z1 hZ0 hZ1 mask2 s u hSUAbs huLo huHi 0
      _ _ _ (by linarith only [huHi]) (by linarith only [huHi]) (by linarith only [huHi]) h3)
      (by linarith only [huLo])
      (by simp only [Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte]; linarith only [huLo])
      (by simp only [Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte]; linarith only [huLo])
  rw [hLap, runSmdpBackups_4_eq afterLearn (v2OptionPolicy probeCfg mask2) hPopAL]
  exact ⟨h4.pop, h4.wc, h4.rcEq, h4.e0, h4.e1, h4.e2, h4.tr0, h4.tr0B, h4.tr1, h4.tr1B,
    h4.opt, h4.vZW, h4.vTZ, h4.vB, h4.vTBLo, h4.vTBHi, h4.qZW, h4.qTZ, h4.qB0, h4.qB1,
    h4.qTB0, h4.qTB1⟩

end AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix2
