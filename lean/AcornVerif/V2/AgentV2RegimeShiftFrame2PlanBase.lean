module

public import AcornVerif.V2.AgentV2PerceivingFrame2PlanNoCue

@[expose] public section

namespace AcornVerif.V2.AgentV2RegimeShiftFrame2PlanBase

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

theorem planner_t2_regimeShift_gap
    (p2 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 t1 : Fin 2) (hNe : a1 ≠ a0) (z0 z2 : LatentVec 16)
    (s : ℚ) (hS : (a0 = t1 ∧ s = 1) ∨ (a0 ≠ t1 ∧ s = -1))
    (hP2 : PrefixP2 a0 a1 z0 s 1 p2) :
    (8 / 1000 : ℚ) ≤ numerical32 ((p2.actionValues.get t1).eval z2).value -
      numerical32 ((p2.actionValues.get (otherFin2 t1)).eval z2).value ∧
    (∀ a : Fin 2, |numerical32 ((p2.actionValues.get a).eval z2).value| ≤ 1) := by
  have hEval : ∀ a : Fin 2,
      numerical32 ((p2.actionValues.get a).eval z2).value =
        numerical32 (p2.actionValues.get a).bias.value :=
    fun a => linearHead_eval16_zeroWeights (p2.actionValues.get a) z2 (hP2.qZW a)
  have hB0 : |numerical32 (p2.actionValues.get a0).bias.value - s * (1 / 100)| ≤ 15 / 10000 := by
    have h1 := hP2.qB0; norm_num at h1; linarith only [h1]
  have hB1 : |numerical32 (p2.actionValues.get a1).bias.value| ≤ 1 / 3000 := hP2.qB1
  refine ⟨?_, ?_⟩
  · rw [hEval t1, hEval (otherFin2 t1)]
    rcases fin2_cases_t1 hNe hS with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have h0 := (abs_le.mp hB0).1; have h1 := (abs_le.mp hB1).2; linarith only [h0, h1]
    · have h0 := (abs_le.mp hB0).2; have h1 := (abs_le.mp hB1).1; linarith only [h0, h1]
  · intro a; rw [hEval a]
    rcases fin2_cases_ne hNe a with rfl | rfl
    · rcases hS with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · have h1 := plan_q_abs_le_of_sub hB0 (by norm_num : |(1 : ℚ) * (1 / 100)| ≤ 1 / 100)
        linarith only [h1]
      · have h1 := plan_q_abs_le_of_sub hB0 (by norm_num : |(-1 : ℚ) * (1 / 100)| ≤ 1 / 100)
        linarith only [h1]
    · linarith only [hB1]

structure RegimeInv (a2 : Fin 2) (s3 : ℚ) (pop : Nat)
    (TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff : ℚ)
    (st : SmdpPlannerState probeCfg.plannerConfig) : Prop where
  popEq : st.queries.populatedCount = pop
  ent : ∀ k : Fin 16, k.val < pop → ZeroLatentVec (st.queries.entries.get k).latent
  tr : ∀ a : Fin 2, TransInv 0 (1 / 16) 0 TB 0 (2 / 10) (st.transitions.get a)
  trA2Lo : RMin ≤ s3 * numerical32 (st.transitions.get a2).rewardBias.value
  trA2Hi : s3 * numerical32 (st.transitions.get a2).rewardBias.value ≤ 18 / 100
  trOth : |numerical32 (st.transitions.get (otherFin2 a2)).rewardBias.value| ≤ 15 / 1000
  opt : ∀ o : Fin 4, OptRewardInv OW OB OTrW OTrB (st.smdpOptions.get o)
  vZW : HeadZeroWeights st.stateValue
  vTZ : TraceZeroWeights st.stateValueTrace
  vAbs : |numerical32 st.stateValue.bias.value| ≤ VAbs
  vNeg : -VNeg ≤ s3 * numerical32 st.stateValue.bias.value
  vTBLo : -(1 / 1000) ≤ numerical32 st.stateValueTrace.bias.value
  vTBHi : numerical32 st.stateValueTrace.bias.value ≤ eVHi
  qZW : ∀ a : Fin 2, HeadZeroWeights (st.actionValues.get a)
  qTZ : ∀ a : Fin 2, TraceZeroWeights (st.actionValueTraces.get a)
  qA2Hi : s3 * numerical32 (st.actionValues.get a2).bias.value ≤ QHi
  qA2Lo : -QLo ≤ s3 * numerical32 (st.actionValues.get a2).bias.value
  qOthHi : s3 * numerical32 (st.actionValues.get (otherFin2 a2)).bias.value ≤ QHi
  qOthLo : -QLo ≤ s3 * numerical32 (st.actionValues.get (otherFin2 a2)).bias.value
  gapH : gap ≤ s3 * (numerical32 (st.actionValues.get a2).bias.value -
    numerical32 (st.actionValues.get (otherFin2 a2)).bias.value)
  qTBLo : ∀ a : Fin 2, -(1 / 1000) ≤ numerical32 (st.actionValueTraces.get a).bias.value
  qTBHi : ∀ a : Fin 2, numerical32 (st.actionValueTraces.get a).bias.value ≤ eQHi
  qTBDiff : |numerical32 (st.actionValueTraces.get a2).bias.value -
    numerical32 (st.actionValueTraces.get (otherFin2 a2)).bias.value| ≤ eQDiff

theorem regimeInv_mono {a2 : Fin 2} {s3 : ℚ} {pop : Nat}
    {TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff : ℚ}
    {VAbs' VNeg' QHi' QLo' gap' : ℚ} {st : SmdpPlannerState probeCfg.plannerConfig}
    (h : RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff st)
    (hVA : VAbs ≤ VAbs') (hVN : VNeg ≤ VNeg') (hQH : QHi ≤ QHi') (hQL : QLo ≤ QLo')
    (hG : gap' ≤ gap) :
    RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB VAbs' VNeg' QHi' QLo' gap' eVHi eQHi eQDiff st :=
  ⟨h.popEq, h.ent, h.tr, h.trA2Lo, h.trA2Hi, h.trOth, h.opt, h.vZW, h.vTZ,
   le_trans h.vAbs hVA, by linarith only [h.vNeg, hVN], h.vTBLo, h.vTBHi,
   h.qZW, h.qTZ, le_trans h.qA2Hi hQH, by linarith only [h.qA2Lo, hQL],
   le_trans h.qOthHi hQH, by linarith only [h.qOthLo, hQL], le_trans hG h.gapH,
   h.qTBLo, h.qTBHi, h.qTBDiff⟩

theorem regimeInv_mono_all {a2 : Fin 2} {s3 : ℚ} {pop : Nat}
    {TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff
      TB' RMin' OW' OB' OTrW' OTrB' VAbs' VNeg' QHi' QLo' gap' eVHi' eQHi' eQDiff' : ℚ}
    {st : SmdpPlannerState probeCfg.plannerConfig}
    (h : RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff st)
    (hTB : TB ≤ TB') (hRM : RMin' ≤ RMin) (hOW : OW ≤ OW') (hOB : OB ≤ OB')
    (hOWt : OTrW ≤ OTrW') (hOBt : OTrB ≤ OTrB')
    (hVA : VAbs ≤ VAbs') (hVN : VNeg ≤ VNeg') (hQH : QHi ≤ QHi') (hQL : QLo ≤ QLo')
    (hG : gap' ≤ gap) (hEV : eVHi ≤ eVHi') (hEQ : eQHi ≤ eQHi') (hED : eQDiff ≤ eQDiff') :
    RegimeInv a2 s3 pop TB' RMin' OW' OB' OTrW' OTrB' VAbs' VNeg' QHi' QLo' gap'
      eVHi' eQHi' eQDiff' st :=
  ⟨h.popEq, h.ent,
   fun a => transInv_mono (h.tr a) le_rfl le_rfl le_rfl hTB le_rfl le_rfl,
   le_trans hRM h.trA2Lo, h.trA2Hi, h.trOth,
   fun o => optRewardInv_mono (h.opt o) hOW hOB hOWt hOBt,
   h.vZW, h.vTZ, le_trans h.vAbs hVA, by linarith only [h.vNeg, hVN], h.vTBLo,
   le_trans h.vTBHi hEV, h.qZW, h.qTZ, le_trans h.qA2Hi hQH, by linarith only [h.qA2Lo, hQL],
   le_trans h.qOthHi hQH, by linarith only [h.qOthLo, hQL], le_trans hG h.gapH,
   h.qTBLo, fun a => le_trans (h.qTBHi a) hEQ, le_trans h.qTBDiff hED⟩

private theorem regime_backup_step
    (st : SmdpPlannerState probeCfg.plannerConfig) (mask : ActionMask probeCfg.maxActions)
    (a2 : Fin 2) (s3 : ℚ) (hS3 : s3 = 1 ∨ s3 = -1) (pop : Nat) (hPopPos : 0 < pop)
    (hPopLe : pop ≤ 16)
    (TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff M : ℚ)
    (hTBLe : TB ≤ 1 / 20) (hRMin : 14 / 100 ≤ RMin)
    (hOWNN : 0 ≤ OW) (hOWLe : OW ≤ 1 / 1000) (hOBLe : OB ≤ 6 / 10)
    (hM1 : 16 * OW + OB ≤ M) (hM2 : 2 / 10 ≤ M) (hMLe : M ≤ 6 / 10)
    (hVAbsLe : VAbs ≤ 1) (hVNegNN : 0 ≤ VNeg) (_hVNegLe : VNeg ≤ 1)
    (hQHiNN : 0 ≤ QHi) (hQHiLe : QHi ≤ 1) (hQLoNN : 0 ≤ QLo) (hQLoLe : QLo ≤ 1)
    (hDom : QHi + VNeg - 14 / 100 ≤ 15 / 1000 + VAbs + QLo)
    (hInv : RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap
      eVHi eQHi eQDiff st) :
    let st' := smdpDynaBackupStep st (v2OptionPolicy probeCfg mask)
    st'.track = st.track ∧
    RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB
      (VAbs + (1 / 100) * M + 1 / 20000)
      (VNeg + (1 / 100) * (M + VAbs) + 1 / 20000)
      (QHi + (1 / 100) * (18 / 100 + VAbs) + 1 / 20000)
      (QLo + (1 / 100) * (15 / 1000 + VNeg) + 1 / 20000)
      (gap - ((1 / 100) * (15 / 1000 + VAbs + QLo) + 1 / 20000))
      eVHi eQHi eQDiff st' := by
  intro st'
  have hPopS : 0 < st.queries.populatedCount := by rw [hInv.popEq]; exact hPopPos
  have hSlotLt : st.queries.readCursor.val % pop < pop := Nat.mod_lt _ hPopPos
  have hNxt := querySet_next_eq st.queries hPopS
    ⟨st.queries.readCursor.val % pop, Nat.lt_of_lt_of_le hSlotLt hPopLe⟩ (by rw [hInv.popEq])
  set q := (st.queries.nextPopulatedQuery hPopS).2.1
  have hZQ : ZeroLatentVec q.latent := by
    have h1 : q = st.queries.entries.get
        ⟨st.queries.readCursor.val % pop, Nat.lt_of_lt_of_le hSlotLt hPopLe⟩ := hNxt.1
    rw [h1]; exact hInv.ent _ hSlotLt
  have hF := smdpDynaBackupStep_fields st (v2OptionPolicy probeCfg mask) hPopS
  have hTB := smdpDynaBackupStep_target_bounds st mask hPopS 0 (1 / 16) 0 TB 0 (2 / 10)
    OW OB OTrW OTrB 0 VAbs (hInv.tr q.action) (hInv.opt _)
    (headZeroWeights_abs_zero hInv.vZW) hInv.vAbs (by linarith only [hTBLe]) (by norm_num)
    (by norm_num) (by norm_num) hOWNN (by linarith only [hOWLe]) (by linarith only [hOBLe])
    (by norm_num) (by linarith only [hVAbsLe])
  dsimp only at hF hTB
  set primPred := ((st.transitions.get q.action).predictCosted q.latent).val
  set vNextPrim := st.stateValue.eval primPred.nextLatent
  set primTarget := bellmanTarget defaultPlannerGamma primPred.reward vNextPrim
  set opt : Fin 4 := ⟨st.totalBackups.toNat % 4, Nat.mod_lt _ (by decide)⟩
  set optPred := ((st.smdpOptions.get opt).expectedPredictCosted q.latent
    (v2OptionPolicy probeCfg mask opt q.latent)).val
  set optTarget := (smdpBellmanTargetCosted st.stateValue optPred).val
  set jointTarget := maxValueScalar primTarget optTarget
  have hVAbsNN : 0 ≤ VAbs := le_trans (abs_nonneg _) hInv.vAbs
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
        q.latent hZQ
    rw [hS0, zero_add] at h2; exact h2
  have hVN : numerical32 vNextPrim.value = numerical32 st.stateValue.bias.value :=
    linearHead_eval16_zeroWeights st.stateValue primPred.nextLatent hInv.vZW
  have hPrimApprox : |numerical32 primTarget.value -
      (numerical32 (st.transitions.get q.action).rewardBias.value +
        (127 / 128) * numerical32 st.stateValue.bias.value)| ≤ 2 / 50000 := by
    have hId : numerical32 primTarget.value -
        (numerical32 (st.transitions.get q.action).rewardBias.value +
          (127 / 128) * numerical32 st.stateValue.bias.value) =
        (numerical32 primTarget.value -
          (numerical32 primPred.reward.value + (127 / 128) * numerical32 vNextPrim.value)) +
        (numerical32 primPred.reward.value -
          numerical32 (st.transitions.get q.action).rewardBias.value) := by rw [hVN]; ring
    rw [hId]
    have h1 := abs_le.mp hTB.2.2.2.2.1; have h2 := abs_le.mp hRewZ
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1], by linarith only [h1.2, h2.2]⟩
  have hPrimAbs : |numerical32 primTarget.value| ≤ M + VAbs + 1 / 10000 := by
    have h1 := abs_le.mp hPrimApprox; have h2 := abs_le.mp (hInv.tr q.action).rewB
    have h3 := abs_le.mp hInv.vAbs
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, h3.1, hM2, hVAbsNN],
      by linarith only [h1.2, h2.2, h3.2, hM2, hVAbsNN]⟩
  have hJointAbs : |numerical32 jointTarget.value| ≤ M + VAbs + 1 / 10000 := by
    have h1 := hTB.2.2.2.2.2.2
    exact le_trans h1 (max_le (by linarith only [hM2]) (by linarith only [hM1]))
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
  have hQUpd := linearHead_update_bounds (st.actionValues.get q.action) q.latent primTarget
    0 1 (M + VAbs + 1 / 10000) (headZeroWeights_abs_zero (hInv.qZW q.action)) (hQBA q.action)
    hPrimAbs (by norm_num) (by norm_num) (by linarith only [hMLe, hVAbsLe])
  have hVUpd := linearHead_update_bounds st.stateValue q.latent jointTarget
    0 VAbs (M + VAbs + 1 / 10000) (headZeroWeights_abs_zero hInv.vZW) hInv.vAbs hJointAbs
    (by norm_num) (by linarith only [hVAbsLe]) (by linarith only [hMLe, hVAbsLe])
  have hQPred : numerical32 ((st.actionValues.get q.action).eval q.latent).value =
      numerical32 (st.actionValues.get q.action).bias.value := hQUpd.2.2.2.2 (hInv.qZW q.action)
  have hVPred : numerical32 (st.stateValue.eval q.latent).value =
      numerical32 st.stateValue.bias.value := hVUpd.2.2.2.2 hInv.vZW
  have hVUpdA : |numerical32 st'.stateValue.bias.value -
      ((99 / 100) * numerical32 st.stateValue.bias.value +
        (1 / 100) * numerical32 jointTarget.value)| ≤ 1 / 30000 := by
    rw [hF.2.2.2.2.2.2.2.2]
    have h1 : |numerical32 (st.stateValue.update defaultPlannerStepSize q.latent
        jointTarget).bias.value - (numerical32 st.stateValue.bias.value +
        (1 / 100) * (numerical32 jointTarget.value -
          numerical32 (st.stateValue.eval q.latent).value))| ≤ 1 / 30000 := hVUpd.1
    rw [hVPred] at h1
    have hId : numerical32 st.stateValue.bias.value +
        (1 / 100) * (numerical32 jointTarget.value - numerical32 st.stateValue.bias.value) =
        (99 / 100) * numerical32 st.stateValue.bias.value +
        (1 / 100) * numerical32 jointTarget.value := by ring
    rwa [hId] at h1
  have hQUpdA : |numerical32 (st'.actionValues.get q.action).bias.value -
      ((99 / 100) * numerical32 (st.actionValues.get q.action).bias.value +
        (1 / 100) * (numerical32 (st.transitions.get q.action).rewardBias.value +
          (127 / 128) * numerical32 st.stateValue.bias.value))| ≤ 1 / 20000 := by
    rw [hF.2.2.2.2.2.2.1]
    have h1 : |numerical32 ((st.actionValues.get q.action).update defaultPlannerStepSize q.latent
        primTarget).bias.value - (numerical32 (st.actionValues.get q.action).bias.value +
        (1 / 100) * (numerical32 primTarget.value -
          numerical32 ((st.actionValues.get q.action).eval q.latent).value))| ≤ 1 / 30000 :=
      hQUpd.1
    rw [hQPred] at h1
    have hId : numerical32 ((st.actionValues.get q.action).update defaultPlannerStepSize q.latent
          primTarget).bias.value -
        ((99 / 100) * numerical32 (st.actionValues.get q.action).bias.value +
          (1 / 100) * (numerical32 (st.transitions.get q.action).rewardBias.value +
            (127 / 128) * numerical32 st.stateValue.bias.value)) =
        (numerical32 ((st.actionValues.get q.action).update defaultPlannerStepSize q.latent
          primTarget).bias.value - (numerical32 (st.actionValues.get q.action).bias.value +
          (1 / 100) * (numerical32 primTarget.value -
            numerical32 (st.actionValues.get q.action).bias.value))) +
        (1 / 100) * (numerical32 primTarget.value -
          (numerical32 (st.transitions.get q.action).rewardBias.value +
            (127 / 128) * numerical32 st.stateValue.bias.value)) := by ring
    rw [hId]
    have hA1 := abs_le.mp h1; have hA2 := abs_le.mp hPrimApprox
    exact abs_le.mpr ⟨by linarith only [hA1.1, hA2.1], by linarith only [hA1.2, hA2.2]⟩
  have hQSt : st'.queries = (st.queries.nextPopulatedQuery hPopS).2.2 := hF.2.2.2.2.2.1
  have hVAbs' : |numerical32 st'.stateValue.bias.value| ≤ VAbs + (1 / 100) * M + 1 / 20000 := by
    have h1 := abs_le.mp hVUpdA; have h2 := abs_le.mp hInv.vAbs; have h3 := abs_le.mp hJointAbs
    exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, h3.1], by linarith only [h1.2, h2.2, h3.2]⟩
  have hVNeg' : -(VNeg + (1 / 100) * (M + VAbs) + 1 / 20000) ≤
      s3 * numerical32 st'.stateValue.bias.value := by
    have h1 := abs_le.mp hVUpdA; have h2 := abs_le.mp hJointAbs
    rcases hS3 with rfl | rfl
    · linarith only [h1.1, h2.1, hInv.vNeg, hVNegNN]
    · linarith only [h1.2, h2.2, hInv.vNeg, hVNegNN]
  have hSV : s3 * numerical32 st.stateValue.bias.value ≤ VAbs := by
    have h1 := abs_le.mp hInv.vAbs
    rcases hS3 with rfl | rfl <;> linarith only [h1.1, h1.2]
  have hQGoals : s3 * numerical32 (st'.actionValues.get a2).bias.value ≤
        QHi + (1 / 100) * (18 / 100 + VAbs) + 1 / 20000 ∧
      -(QLo + (1 / 100) * (15 / 1000 + VNeg) + 1 / 20000) ≤
        s3 * numerical32 (st'.actionValues.get a2).bias.value ∧
      s3 * numerical32 (st'.actionValues.get (otherFin2 a2)).bias.value ≤
        QHi + (1 / 100) * (18 / 100 + VAbs) + 1 / 20000 ∧
      -(QLo + (1 / 100) * (15 / 1000 + VNeg) + 1 / 20000) ≤
        s3 * numerical32 (st'.actionValues.get (otherFin2 a2)).bias.value ∧
      gap - ((1 / 100) * (15 / 1000 + VAbs + QLo) + 1 / 20000) ≤
        s3 * (numerical32 (st'.actionValues.get a2).bias.value -
          numerical32 (st'.actionValues.get (otherFin2 a2)).bias.value) := by
    rcases fin2_eq_or_eq_other a2 q.action with hAct | hAct
    · have hNE : st'.actionValues.get (otherFin2 a2) = st.actionValues.get (otherFin2 a2) :=
        hF.2.2.2.2.2.2.2.1 (otherFin2 a2) (by
          change otherFin2 a2 ≠ q.action; rw [hAct]; exact otherFin2_ne a2)
      have hQA := hQUpdA; rw [hAct] at hQA
      have h1 := abs_le.mp hQA
      have hA2Step : s3 * numerical32 (st'.actionValues.get a2).bias.value ≤
            QHi + (1 / 100) * (18 / 100 + VAbs) + 1 / 20000 ∧
          -(QLo + (1 / 100) * (15 / 1000 + VNeg) + 1 / 20000) ≤
            s3 * numerical32 (st'.actionValues.get a2).bias.value ∧
          s3 * (numerical32 (st'.actionValues.get a2).bias.value -
              numerical32 (st.actionValues.get a2).bias.value) ≥
            -((1 / 100) * (QHi + VNeg - 14 / 100) + 1 / 20000) := by
        rcases hS3 with rfl | rfl
        · exact ⟨by linarith only [h1.2, hInv.qA2Hi, hInv.trA2Hi, hSV, hQHiNN, hVAbsNN],
            by linarith only [h1.1, hInv.qA2Lo, hInv.trA2Lo, hRMin, hInv.vNeg, hQLoNN, hVNegNN],
            by linarith only [h1.1, hInv.qA2Hi, hInv.trA2Lo, hRMin, hInv.vNeg, hVNegNN]⟩
        · exact ⟨by linarith only [h1.1, hInv.qA2Hi, hInv.trA2Hi, hSV, hQHiNN, hVAbsNN],
            by linarith only [h1.2, hInv.qA2Lo, hInv.trA2Lo, hRMin, hInv.vNeg, hQLoNN, hVNegNN],
            by linarith only [h1.2, hInv.qA2Hi, hInv.trA2Lo, hRMin, hInv.vNeg, hVNegNN]⟩
      rw [hNE]
      exact ⟨hA2Step.1, hA2Step.2.1,
        by linarith only [hInv.qOthHi, hVAbsNN],
        by linarith only [hInv.qOthLo, hVNegNN],
        by linarith only [hInv.gapH, hA2Step.2.2, hDom]⟩
    · have hNE : st'.actionValues.get a2 = st.actionValues.get a2 :=
        hF.2.2.2.2.2.2.2.1 a2 (by
          change a2 ≠ q.action; rw [hAct]; exact fun h => otherFin2_ne a2 h.symm)
      have hQA := hQUpdA; rw [hAct] at hQA
      have h1 := abs_le.mp hQA; have hRO := abs_le.mp hInv.trOth
      have hOthStep : s3 * numerical32 (st'.actionValues.get (otherFin2 a2)).bias.value ≤
            QHi + (1 / 100) * (18 / 100 + VAbs) + 1 / 20000 ∧
          -(QLo + (1 / 100) * (15 / 1000 + VNeg) + 1 / 20000) ≤
            s3 * numerical32 (st'.actionValues.get (otherFin2 a2)).bias.value ∧
          s3 * (numerical32 (st'.actionValues.get (otherFin2 a2)).bias.value -
              numerical32 (st.actionValues.get (otherFin2 a2)).bias.value) ≤
            (1 / 100) * (15 / 1000 + VAbs + QLo) + 1 / 20000 := by
        rcases hS3 with rfl | rfl
        · exact ⟨by linarith only [h1.2, hInv.qOthHi, hRO.2, hSV, hQHiNN, hVAbsNN],
            by linarith only [h1.1, hInv.qOthLo, hRO.1, hInv.vNeg, hQLoNN, hVNegNN],
            by linarith only [h1.2, hInv.qOthLo, hRO.2, hSV, hVAbsNN]⟩
        · exact ⟨by linarith only [h1.1, hInv.qOthHi, hRO.1, hSV, hQHiNN, hVAbsNN],
            by linarith only [h1.2, hInv.qOthLo, hRO.2, hInv.vNeg, hQLoNN, hVNegNN],
            by linarith only [h1.1, hInv.qOthLo, hRO.1, hSV, hVAbsNN]⟩
      rw [hNE]
      exact ⟨by linarith only [hInv.qA2Hi, hVAbsNN],
        by linarith only [hInv.qA2Lo, hVNegNN],
        hOthStep.1, hOthStep.2.1,
        by linarith only [hInv.gapH, hOthStep.2.2]⟩
  refine ⟨hF.2.2.2.2.1,
    (congrArg QuerySet.populatedCount hQSt).trans (hNxt.2.2.2.1.trans hInv.popEq),
    fun k hk => by
      have hEq := (congrArg (fun qs => qs.entries.get k) hQSt).trans
        (congrArg (fun v => v.get k) hNxt.2.1)
      rw [hEq]; exact hInv.ent k hk,
    fun a => by rw [hF.1]; exact hInv.tr a,
    by rw [hF.1]; exact hInv.trA2Lo, by rw [hF.1]; exact hInv.trA2Hi,
    by rw [hF.1]; exact hInv.trOth, fun o => by rw [hF.2.1]; exact hInv.opt o,
    fun i => by rw [hF.2.2.2.2.2.2.2.2]; exact (hVUpd.2.2.1 hZQ i).trans (hInv.vZW i),
    by rw [hF.2.2.1]; exact hInv.vTZ, hVAbs', hVNeg',
    by rw [hF.2.2.1]; exact hInv.vTBLo, by rw [hF.2.2.1]; exact hInv.vTBHi,
    fun a i => by
      by_cases hEq : a = q.action
      · subst hEq; rw [hF.2.2.2.2.2.2.1]; exact (hQUpd.2.2.1 hZQ i).trans (hInv.qZW _ i)
      · rw [hF.2.2.2.2.2.2.2.1 a hEq]; exact hInv.qZW a i,
    fun a => by rw [hF.2.2.2.1]; exact hInv.qTZ a,
    hQGoals.1, hQGoals.2.1, hQGoals.2.2.1, hQGoals.2.2.2.1, hQGoals.2.2.2.2,
    fun a => by rw [hF.2.2.2.1]; exact hInv.qTBLo a,
    fun a => by rw [hF.2.2.2.1]; exact hInv.qTBHi a,
    by rw [hF.2.2.2.1]; exact hInv.qTBDiff⟩

theorem regime_backup_4
    (st : SmdpPlannerState probeCfg.plannerConfig) (mask : ActionMask probeCfg.maxActions)
    (a2 : Fin 2) (s3 : ℚ) (hS3 : s3 = 1 ∨ s3 = -1) (pop : Nat) (hPopPos : 0 < pop)
    (hPopLe : pop ≤ 16)
    (TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap eVHi eQHi eQDiff M dV dN dH dL dG : ℚ)
    (hTBLe : TB ≤ 1 / 20) (hRMin : 14 / 100 ≤ RMin)
    (hOWNN : 0 ≤ OW) (hOWLe : OW ≤ 1 / 1000) (hOBLe : OB ≤ 6 / 10)
    (hM1 : 16 * OW + OB ≤ M) (hM2 : 2 / 10 ≤ M) (hMLe : M ≤ 6 / 10)
    (hDV : 0 ≤ dV) (hDN : 0 ≤ dN) (hDH : 0 ≤ dH) (hDL : 0 ≤ dL) (_hDG : 0 ≤ dG)
    (hVAbs4 : VAbs + 3 * dV ≤ 1) (hVNegNN : 0 ≤ VNeg) (hVNeg4 : VNeg + 3 * dN ≤ 1)
    (hQHiNN : 0 ≤ QHi) (hQHi4 : QHi + 3 * dH ≤ 1)
    (hQLoNN : 0 ≤ QLo) (hQLo4 : QLo + 3 * dL ≤ 1)
    (hDom4 : (QHi + 3 * dH) + (VNeg + 3 * dN) - 14 / 100 ≤ 15 / 1000 + VAbs + QLo)
    (hdV : (1 / 100) * M + 1 / 20000 ≤ dV)
    (hdN : (1 / 100) * (M + (VAbs + 3 * dV)) + 1 / 20000 ≤ dN)
    (hdH : (1 / 100) * (18 / 100 + (VAbs + 3 * dV)) + 1 / 20000 ≤ dH)
    (hdL : (1 / 100) * (15 / 1000 + (VNeg + 3 * dN)) + 1 / 20000 ≤ dL)
    (hdG : (1 / 100) * (15 / 1000 + (VAbs + 3 * dV) + (QLo + 3 * dL)) + 1 / 20000 ≤ dG)
    (hInv : RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB VAbs VNeg QHi QLo gap
      eVHi eQHi eQDiff st) :
    RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB
      (VAbs + 4 * dV) (VNeg + 4 * dN) (QHi + 4 * dH) (QLo + 4 * dL) (gap - 4 * dG)
      eVHi eQHi eQDiff
      (smdpDynaBackupStep (smdpDynaBackupStep (smdpDynaBackupStep
        (smdpDynaBackupStep st (v2OptionPolicy probeCfg mask))
        (v2OptionPolicy probeCfg mask)) (v2OptionPolicy probeCfg mask))
        (v2OptionPolicy probeCfg mask)) := by
  have hOne : ∀ (k : ℚ) (s : SmdpPlannerState probeCfg.plannerConfig),
      0 ≤ k → k ≤ 3 →
      RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB
        (VAbs + k * dV) (VNeg + k * dN) (QHi + k * dH) (QLo + k * dL) (gap - k * dG)
        eVHi eQHi eQDiff s →
      RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB
        (VAbs + (k + 1) * dV) (VNeg + (k + 1) * dN) (QHi + (k + 1) * dH) (QLo + (k + 1) * dL)
        (gap - (k + 1) * dG) eVHi eQHi eQDiff
        (smdpDynaBackupStep s (v2OptionPolicy probeCfg mask)) := by
    intro k s hk0 hk3 hs
    have hV : k * dV ≤ 3 * dV := mul_le_mul_of_nonneg_right hk3 hDV
    have hN : k * dN ≤ 3 * dN := mul_le_mul_of_nonneg_right hk3 hDN
    have hH : k * dH ≤ 3 * dH := mul_le_mul_of_nonneg_right hk3 hDH
    have hL : k * dL ≤ 3 * dL := mul_le_mul_of_nonneg_right hk3 hDL
    have hV0 : 0 ≤ k * dV := mul_nonneg hk0 hDV
    have hN0 : 0 ≤ k * dN := mul_nonneg hk0 hDN
    have hH0 : 0 ≤ k * dH := mul_nonneg hk0 hDH
    have hL0 : 0 ≤ k * dL := mul_nonneg hk0 hDL
    have hB := regime_backup_step s mask a2 s3 hS3 pop hPopPos hPopLe
      TB RMin OW OB OTrW OTrB (VAbs + k * dV) (VNeg + k * dN) (QHi + k * dH) (QLo + k * dL)
      (gap - k * dG) eVHi eQHi eQDiff M hTBLe hRMin hOWNN hOWLe hOBLe hM1 hM2 hMLe
      (by linarith only [hV, hVAbs4]) (by linarith only [hVNegNN, hN0])
      (by linarith only [hN, hVNeg4]) (by linarith only [hQHiNN, hH0])
      (by linarith only [hH, hQHi4]) (by linarith only [hQLoNN, hL0])
      (by linarith only [hL, hQLo4]) (by linarith only [hH, hN, hV0, hL0, hDom4]) hs
    exact regimeInv_mono hB.2 (by linarith only [hdV]) (by linarith only [hdN, hV])
      (by linarith only [hdH, hV]) (by linarith only [hdL, hN])
      (by linarith only [hdG, hV, hL])
  have h0 : RegimeInv a2 s3 pop TB RMin OW OB OTrW OTrB
      (VAbs + 0 * dV) (VNeg + 0 * dN) (QHi + 0 * dH) (QLo + 0 * dL) (gap - 0 * dG)
      eVHi eQHi eQDiff st :=
    regimeInv_mono hInv (by linarith only []) (by linarith only []) (by linarith only [])
      (by linarith only []) (by linarith only [])
  have h1 := hOne 0 st (by norm_num) (by norm_num) h0
  have h2 := hOne 1 _ (by norm_num) (by norm_num)
    (regimeInv_mono h1 (by linarith only []) (by linarith only []) (by linarith only [])
      (by linarith only []) (by linarith only []))
  have h3 := hOne 2 _ (by norm_num) (by norm_num)
    (regimeInv_mono h2 (by linarith only []) (by linarith only []) (by linarith only [])
      (by linarith only []) (by linarith only []))
  have h4 := hOne 3 _ (by norm_num) (by norm_num)
    (regimeInv_mono h3 (by linarith only []) (by linarith only []) (by linarith only [])
      (by linarith only []) (by linarith only []))
  exact regimeInv_mono h4 (by linarith only []) (by linarith only []) (by linarith only [])
    (by linarith only []) (by linarith only [])


end AcornVerif.V2.AgentV2RegimeShiftFrame2PlanBase
