module

public import AcornVerif.V2.AgentV2PerceivingFrame2PlanBackup

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix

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

theorem headZeroWeights_abs_zero {h : LinearHead 16} (hz : HeadZeroWeights h) (i : Fin 16) :
    |numerical32 (h.weights.get i).value| ≤ 0 := by
  rw [hz i, abs_zero]

theorem traceZeroWeights_abs_zero {tr : LinearTrace 16} (hz : TraceZeroWeights tr) (i : Fin 16) :
    |numerical32 (tr.weights.get i).value| ≤ 0 := by
  rw [hz i, abs_zero]

theorem fin2_cases_t1 {a0 a1 t1 : Fin 2} {s : ℚ} (hNe : a1 ≠ a0)
    (hS : (a0 = t1 ∧ s = 1) ∨ (a0 ≠ t1 ∧ s = -1)) :
    (a0 = t1 ∧ a1 = otherFin2 t1 ∧ s = 1) ∨
    (a0 = otherFin2 t1 ∧ a1 = t1 ∧ s = -1) := by
  rcases hS with ⟨rfl, rfl⟩ | ⟨hNt, rfl⟩
  · rcases fin2_eq_or_eq_other a0 a1 with rfl | rfl
    · exact False.elim (hNe rfl)
    · exact Or.inl ⟨rfl, rfl, rfl⟩
  · rcases fin2_eq_or_eq_other t1 a0 with rfl | rfl
    · exact False.elim (hNt rfl)
    · rcases fin2_eq_or_eq_other t1 a1 with rfl | rfl
      · exact Or.inr ⟨rfl, rfl, rfl⟩
      · exact False.elim (hNe rfl)

theorem v2OptionNextPolicies_get (mask : ActionMask probeCfg.maxActions) (z : LatentVec 16)
    (o : Fin 4) :
    (v2OptionNextPolicies probeCfg mask z).get o = v2OptionPolicy probeCfg mask o z := by
  unfold v2OptionNextPolicies
  exact plan_vec_get_ofFn
    (fun opt : Fin probeCfg.optionCount => v2OptionPolicy probeCfg mask opt z) o

theorem v2OptionTermProbs_get (o : Fin 4) :
    (v2OptionTermProbs probeCfg).get o = defaultOptionTermProb := by
  unfold v2OptionTermProbs
  exact plan_vec_get_replicate defaultOptionTermProb o

theorem list_sum16_zero_right (w : Fin 16 → ℚ) (z : LatentVec 16) (hZ : ZeroLatentVec z) :
    ((List.finRange 16).map fun i => w i * numerical32 (z.get i).value).sum = 0 := by
  have hL : ∀ xs : List (Fin 16),
      (xs.map fun i => w i * numerical32 (z.get i).value).sum = 0 := by
    intro xs; induction xs with
    | nil => rfl
    | cons i rest ih => simp [hZ i, ih]
  exact hL (List.finRange 16)

theorem querySet_push_eq {cap : Nat} (qs : QuerySet 16 2 cap) (hCap : 0 < cap)
    (q : LatentQuery 16 2) (hLt : qs.populatedCount < cap) :
    let qs' := qs.push hCap q
    qs'.populatedCount = qs.populatedCount + 1 ∧
    qs'.writeCursor.val = (qs.populatedCount + 1) % cap ∧
    qs'.readCursor = qs.readCursor ∧
    qs'.entries.get ⟨qs.populatedCount, hLt⟩ = q ∧
    (∀ i : Fin cap, i.val < qs.populatedCount → qs'.entries.get i = qs.entries.get i) := by
  intro qs'
  have hW : qs.writeCursor.val = qs.populatedCount := qs.writeCursorAligned hLt
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · change min (qs.populatedCount + 1) cap = qs.populatedCount + 1; omega
  · change (qs.writeCursor.val + 1) % cap = (qs.populatedCount + 1) % cap; rw [hW]
  · change (qs.entries.set qs.writeCursor.val q qs.writeCursor.isLt).get
      ⟨qs.populatedCount, hLt⟩ = q
    exact plan_vec_get_set_eq qs.entries qs.writeCursor ⟨qs.populatedCount, hLt⟩ q hW.symm
  · intro i hi
    change (qs.entries.set qs.writeCursor.val q qs.writeCursor.isLt).get i = qs.entries.get i
    exact plan_vec_get_set_ne qs.entries qs.writeCursor i q (by omega)

theorem querySet_next_eq {cap : Nat} (qs : QuerySet 16 2 cap)
    (hPop : 0 < qs.populatedCount) (slot : Fin cap)
    (hSlot : qs.readCursor.val % qs.populatedCount = slot.val) :
    let p := qs.nextPopulatedQuery hPop
    p.2.1 = qs.entries.get slot ∧
    p.2.2.entries = qs.entries ∧
    p.2.2.writeCursor = qs.writeCursor ∧
    p.2.2.populatedCount = qs.populatedCount ∧
    p.2.2.readCursor.val = (qs.readCursor.val + 1) % qs.populatedCount := by
  intro p
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  dsimp only [p, QuerySet.nextPopulatedQuery]
  congr 1; exact Fin.ext hSlot

theorem zeroLatent_backup_step
    (state : SmdpPlannerState probeCfg.plannerConfig)
    (mask : ActionMask probeCfg.maxActions)
    (hPop : 0 < state.queries.populatedCount)
    (hZQ : ZeroLatentVec (state.queries.nextPopulatedQuery hPop).2.1.latent)
    (DW RIn ROut B RW RB OW OB OTrW OTrB VB QB M refQ eR dQ : ℚ)
    (hTrans : TransInv DW RIn ROut B RW RB
      (state.transitions.get (state.queries.nextPopulatedQuery hPop).2.1.action))
    (hOpt : OptRewardInv OW OB OTrW OTrB
      (state.smdpOptions.get ⟨state.totalBackups.toNat % 4, Nat.mod_lt _ (by decide)⟩))
    (hVZW : HeadZeroWeights state.stateValue)
    (hQZW : ∀ a : Fin 2, HeadZeroWeights (state.actionValues.get a))
    (hVB : |numerical32 state.stateValue.bias.value| ≤ VB)
    (hQB : ∀ a : Fin 2, |numerical32 (state.actionValues.get a).bias.value| ≤ QB)
    (hSmall : DW + (16 * RIn + 1 / 1000000) * ROut + B ≤ 3 / 50)
    (hRInLe : RIn ≤ 1 / 8) (hRWLe : RW ≤ 1) (hRBLe : RB ≤ 5)
    (hOWNN : 0 ≤ OW) (hOWLe : OW ≤ 1) (hOBLe : OB ≤ 5)
    (hVBLe : VB ≤ 5) (hQBLe : QB ≤ 5)
    (hRBM : 16 * RW + RB ≤ M) (hOM : 16 * OW + OB ≤ M) (hMLe : M ≤ 5)
    (hER : |numerical32
      (state.transitions.get (state.queries.nextPopulatedQuery hPop).2.1.action).rewardBias.value -
      refQ| ≤ eR)
    (hDQ : |numerical32
      (state.actionValues.get (state.queries.nextPopulatedQuery hPop).2.1.action).bias.value -
      refQ| ≤ dQ) :
    let next := smdpDynaBackupStep state (v2OptionPolicy probeCfg mask)
    let pulled := state.queries.nextPopulatedQuery hPop
    let q := pulled.2.1
    next.transitions = state.transitions ∧
    next.smdpOptions = state.smdpOptions ∧
    next.stateValueTrace = state.stateValueTrace ∧
    next.actionValueTraces = state.actionValueTraces ∧
    next.track = state.track ∧
    next.queries = pulled.2.2 ∧
    HeadZeroWeights next.stateValue ∧
    (∀ a : Fin 2, HeadZeroWeights (next.actionValues.get a)) ∧
    |numerical32 next.stateValue.bias.value| ≤ VB + (1 / 100) * M + 1 / 20000 ∧
    (∀ a : Fin 2, a ≠ q.action → next.actionValues.get a = state.actionValues.get a) ∧
    |numerical32 (next.actionValues.get q.action).bias.value - refQ| ≤
      dQ + (1 / 100) * (eR + VB) + 1 / 20000 := by
  intro next pulled q
  have hVBNN : 0 ≤ VB := le_trans (abs_nonneg _) hVB
  have hDQNN : 0 ≤ dQ := le_trans (abs_nonneg _) hDQ
  have hF := smdpDynaBackupStep_fields state (v2OptionPolicy probeCfg mask) hPop
  have hVW0 : ∀ i : Fin 16, |numerical32 (state.stateValue.weights.get i).value| ≤ 0 :=
    headZeroWeights_abs_zero hVZW
  have hTB := smdpDynaBackupStep_target_bounds state mask hPop DW RIn ROut B RW RB OW OB OTrW OTrB
    0 VB hTrans hOpt hVW0 hVB hSmall hRInLe hRWLe hRBLe hOWNN hOWLe hOBLe (by norm_num) hVBLe
  dsimp only at hF hTB
  set primPred := ((state.transitions.get q.action).predictCosted q.latent).val
  set vNextPrim := state.stateValue.eval primPred.nextLatent
  set primTarget := bellmanTarget defaultPlannerGamma primPred.reward vNextPrim
  set opt : Fin 4 := ⟨state.totalBackups.toNat % 4, Nat.mod_lt _ (by decide)⟩
  set optPred := ((state.smdpOptions.get opt).expectedPredictCosted q.latent
    (v2OptionPolicy probeCfg mask opt q.latent)).val
  set optTarget := (smdpBellmanTargetCosted state.stateValue optPred).val
  set jointTarget := maxValueScalar primTarget optTarget
  have hRewZ : |numerical32 primPred.reward.value -
      numerical32 (state.transitions.get q.action).rewardBias.value| ≤ 1 / 50000 := by
    have h2 : |numerical32 primPred.reward.value - (((List.finRange 16).map fun i =>
        numerical32 ((state.transitions.get q.action).rewardWeights.get i).value *
          numerical32 (q.latent.get i).value).sum +
        numerical32 (state.transitions.get q.action).rewardBias.value)| ≤ 1 / 50000 := hTB.2.1
    have hS0 : ((List.finRange 16).map fun i =>
        numerical32 ((state.transitions.get q.action).rewardWeights.get i).value *
          numerical32 (q.latent.get i).value).sum = 0 := list_sum16_zero_right _ q.latent hZQ
    rw [hS0, zero_add] at h2
    exact h2
  have hVN : numerical32 vNextPrim.value = numerical32 state.stateValue.bias.value :=
    linearHead_eval16_zeroWeights state.stateValue primPred.nextLatent hVZW
  have hPrimApprox : |numerical32 primTarget.value -
      (numerical32 (state.transitions.get q.action).rewardBias.value +
        (127 / 128) * numerical32 state.stateValue.bias.value)| ≤ 2 / 50000 := by
    have hId : numerical32 primTarget.value -
        (numerical32 (state.transitions.get q.action).rewardBias.value +
          (127 / 128) * numerical32 state.stateValue.bias.value) =
        (numerical32 primTarget.value -
          (numerical32 primPred.reward.value + (127 / 128) * numerical32 vNextPrim.value)) +
        (numerical32 primPred.reward.value -
          numerical32 (state.transitions.get q.action).rewardBias.value) := by
      rw [hVN]; ring
    rw [hId]
    have hTri := abs_add_le
      (numerical32 primTarget.value -
        (numerical32 primPred.reward.value + (127 / 128) * numerical32 vNextPrim.value))
      (numerical32 primPred.reward.value -
        numerical32 (state.transitions.get q.action).rewardBias.value)
    linarith only [hTri, hTB.2.2.2.2.1, hRewZ]
  have hPrimAbs : |numerical32 primTarget.value| ≤ M + VB + 1 / 10000 := by
    have hEx : |numerical32 (state.transitions.get q.action).rewardBias.value +
        (127 / 128) * numerical32 state.stateValue.bias.value| ≤ M + VB := by
      have h1 := abs_add_le (numerical32 (state.transitions.get q.action).rewardBias.value)
        ((127 / 128) * numerical32 state.stateValue.bias.value)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 127 / 128)] at h1
      have hRWNN : 0 ≤ RW := le_trans (abs_nonneg _) (hTrans.rewW ⟨0, by decide⟩)
      have hRB : |numerical32 (state.transitions.get q.action).rewardBias.value| ≤ RB :=
        hTrans.rewB
      linarith only [h1, hRB, hRBM, hRWNN, hVB, hVBNN]
    have h2 := plan_q_abs_le_of_sub hPrimApprox hEx; linarith only [h2]
  have hJointAbs : |numerical32 jointTarget.value| ≤ M + VB + 1 / 10000 := by
    have hOptLe : |numerical32 optTarget.value| ≤ M + VB + 1 / 10000 := by
      have hO : |numerical32 optTarget.value| ≤ (16 * OW + OB) + (16 * 0 + VB) + 1 / 10000 :=
        hTB.2.2.2.2.2.1
      linarith only [hO, hOM]
    exact maxValueScalar_abs_le primTarget optTarget _ hPrimAbs hOptLe
  have hQUpd := linearHead_update_bounds (state.actionValues.get q.action) q.latent primTarget
    0 QB (M + VB + 1 / 10000) (headZeroWeights_abs_zero (hQZW q.action)) (hQB q.action) hPrimAbs
    (by norm_num) (by linarith only [hQBLe]) (by linarith only [hMLe, hVBLe, hQBLe])
  have hVUpd := linearHead_update_bounds state.stateValue q.latent jointTarget
    0 VB (M + VB + 1 / 10000) hVW0 hVB hJointAbs
    (by norm_num) (by linarith only [hVBLe]) (by linarith only [hMLe, hVBLe])
  refine ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, ?_, ?_, ?_,
    hF.2.2.2.2.2.2.2.1, ?_⟩
  · intro i
    have hE := hF.2.2.2.2.2.2.2.2
    change numerical32 (next.stateValue.weights.get i).value = 0
    rw [hE]
    exact (hVUpd.2.2.1 hZQ i).trans (hVZW i)
  · intro a i
    by_cases hEq : a = q.action
    · subst hEq
      have hE := hF.2.2.2.2.2.2.1
      change numerical32 ((next.actionValues.get q.action).weights.get i).value = 0
      rw [hE]
      exact (hQUpd.2.2.1 hZQ i).trans (hQZW q.action i)
    · have hE := hF.2.2.2.2.2.2.2.1 a hEq
      change numerical32 ((next.actionValues.get a).weights.get i).value = 0
      rw [hE]; exact hQZW a i
  · rw [hF.2.2.2.2.2.2.2.2]
    have hVPred : numerical32 (state.stateValue.eval q.latent).value =
        numerical32 state.stateValue.bias.value := hVUpd.2.2.2.2 hVZW
    have hUB : |numerical32 (state.stateValue.update defaultPlannerStepSize q.latent
        jointTarget).bias.value - (numerical32 state.stateValue.bias.value +
        (1 / 100) * (numerical32 jointTarget.value - numerical32 state.stateValue.bias.value))| ≤
        1 / 30000 := by
      have h1 : |numerical32 (state.stateValue.update defaultPlannerStepSize q.latent
          jointTarget).bias.value - (numerical32 state.stateValue.bias.value +
          (1 / 100) * (numerical32 jointTarget.value -
            numerical32 (state.stateValue.eval q.latent).value))| ≤ 1 / 30000 := hVUpd.1
      rw [hVPred] at h1; exact h1
    have hEx : |numerical32 state.stateValue.bias.value +
        (1 / 100) * (numerical32 jointTarget.value - numerical32 state.stateValue.bias.value)| ≤
        VB + (1 / 100) * M + 1 / 1000000 := by
      have hId : numerical32 state.stateValue.bias.value +
          (1 / 100) * (numerical32 jointTarget.value - numerical32 state.stateValue.bias.value) =
          (99 / 100) * numerical32 state.stateValue.bias.value +
          (1 / 100) * numerical32 jointTarget.value := by ring
      rw [hId]
      have hTri := abs_add_le ((99 / 100) * numerical32 state.stateValue.bias.value)
        ((1 / 100) * numerical32 jointTarget.value)
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 99 / 100),
        abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)] at hTri
      linarith only [hTri, hVB, hJointAbs]
    have h1 := plan_q_abs_le_of_sub hUB hEx; linarith only [h1]
  · rw [hF.2.2.2.2.2.2.1]
    have hQPred : numerical32 ((state.actionValues.get q.action).eval q.latent).value =
        numerical32 (state.actionValues.get q.action).bias.value := hQUpd.2.2.2.2 (hQZW q.action)
    set bOld := numerical32 (state.actionValues.get q.action).bias.value
    set rOld := numerical32 (state.transitions.get q.action).rewardBias.value
    set vOld := numerical32 state.stateValue.bias.value
    have hUB : |numerical32 ((state.actionValues.get q.action).update defaultPlannerStepSize
        q.latent primTarget).bias.value -
        (bOld + (1 / 100) * (numerical32 primTarget.value - bOld))| ≤ 1 / 30000 := by
      have h1 : |numerical32 ((state.actionValues.get q.action).update defaultPlannerStepSize
          q.latent primTarget).bias.value -
          (bOld + (1 / 100) * (numerical32 primTarget.value -
            numerical32 ((state.actionValues.get q.action).eval q.latent).value))| ≤
          1 / 30000 := hQUpd.1
      rw [hQPred] at h1; exact h1
    have hId : numerical32 ((state.actionValues.get q.action).update defaultPlannerStepSize
          q.latent primTarget).bias.value - refQ =
        (numerical32 ((state.actionValues.get q.action).update defaultPlannerStepSize
          q.latent primTarget).bias.value -
          (bOld + (1 / 100) * (numerical32 primTarget.value - bOld))) +
        ((99 / 100) * (bOld - refQ) +
          (1 / 100) * ((numerical32 primTarget.value - (rOld + (127 / 128) * vOld)) +
            ((rOld - refQ) + (127 / 128) * vOld))) := by ring
    rw [hId]
    have hT1 := abs_add_le
      (numerical32 ((state.actionValues.get q.action).update defaultPlannerStepSize
        q.latent primTarget).bias.value -
        (bOld + (1 / 100) * (numerical32 primTarget.value - bOld)))
      ((99 / 100) * (bOld - refQ) +
        (1 / 100) * ((numerical32 primTarget.value - (rOld + (127 / 128) * vOld)) +
          ((rOld - refQ) + (127 / 128) * vOld)))
    have hT2 := abs_add_le ((99 / 100) * (bOld - refQ))
      ((1 / 100) * ((numerical32 primTarget.value - (rOld + (127 / 128) * vOld)) +
        ((rOld - refQ) + (127 / 128) * vOld)))
    have hT3 := abs_add_le (numerical32 primTarget.value - (rOld + (127 / 128) * vOld))
      ((rOld - refQ) + (127 / 128) * vOld)
    have hT4 := abs_add_le (rOld - refQ) ((127 / 128) * vOld)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 99 / 100)] at hT2
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)] at hT2
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 127 / 128)] at hT4
    linarith only [hT1, hT2, hT3, hT4, hUB, hDQ, hDQNN, hPrimApprox, hER, hVB, hVBNN]

structure PrefixP1 (a0 : Fin 2) (z0 : LatentVec 16)
    (p1 : SmdpPlannerState probeCfg.plannerConfig) : Prop where
  pop : p1.queries.populatedCount = 1
  wc : p1.queries.writeCursor.val = 1
  rc : p1.queries.readCursor.val = 0
  e0 : p1.queries.entries.get ⟨0, by decide⟩ = ⟨z0, a0⟩
  tr : ∀ a : Fin 2, TransInv 0 (1 / 16) 0 0 0 0 (p1.transitions.get a)
  opt : ∀ o : Fin 4, OptRewardInv 0 0 0 0 (p1.smdpOptions.get o)
  vZW : HeadZeroWeights p1.stateValue
  vTZ : TraceZeroWeights p1.stateValueTrace
  vB : |numerical32 p1.stateValue.bias.value| ≤ 1 / 4000
  vTB : numerical32 p1.stateValueTrace.bias.value = 0
  qZW : ∀ a : Fin 2, HeadZeroWeights (p1.actionValues.get a)
  qTZ : ∀ a : Fin 2, TraceZeroWeights (p1.actionValueTraces.get a)
  qB : ∀ a : Fin 2, |numerical32 (p1.actionValues.get a).bias.value| ≤ 1 / 4000
  qTB : ∀ a : Fin 2, numerical32 (p1.actionValueTraces.get a).bias.value = 0

structure PrefixP2 (a0 a1 : Fin 2) (z0 : LatentVec 16) (s R1 : ℚ)
    (p2 : SmdpPlannerState probeCfg.plannerConfig) : Prop where
  pop : p2.queries.populatedCount = 2
  wc : p2.queries.writeCursor.val = 2
  rc : p2.queries.readCursor.val = 0
  e0 : p2.queries.entries.get ⟨0, by decide⟩ = ⟨z0, a0⟩
  e1 : p2.queries.entries.get ⟨1, by decide⟩ = ⟨z0, a0⟩
  tr0 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (R1 / 100 + 1 / 10000) (p2.transitions.get a0)
  tr0B : |numerical32 (p2.transitions.get a0).rewardBias.value - s * (R1 / 100)| ≤ 1 / 25000
  tr1 : TransInv 0 (1 / 16) 0 0 0 0 (p2.transitions.get a1)
  opt : ∀ o : Fin 4,
    OptRewardInv (1 / 25000) (R1 / 100 + 1 / 1000) (1 / 20000) (4 / 5) (p2.smdpOptions.get o)
  vZW : HeadZeroWeights p2.stateValue
  vTZ : TraceZeroWeights p2.stateValueTrace
  vB : |numerical32 p2.stateValue.bias.value| ≤ (104 / 100) * (R1 / 100) + 1 / 500
  vTBLo : -(1 / 1000) ≤ numerical32 p2.stateValueTrace.bias.value
  vTBHi : numerical32 p2.stateValueTrace.bias.value ≤ 1 + 1 / 50000
  qZW : ∀ a : Fin 2, HeadZeroWeights (p2.actionValues.get a)
  qTZ : ∀ a : Fin 2, TraceZeroWeights (p2.actionValueTraces.get a)
  qB0 : |numerical32 (p2.actionValues.get a0).bias.value - s * (R1 / 100)| ≤
    (5 / 100) * (R1 / 100) + 1 / 1000
  qB1 : |numerical32 (p2.actionValues.get a1).bias.value| ≤ 1 / 3000
  qTB0 : numerical32 (p2.actionValueTraces.get a0).bias.value = 1
  qTB1 : numerical32 (p2.actionValueTraces.get a1).bias.value = 0

structure PrefixP3 (a0 a1 : Fin 2) (z0 z1 : LatentVec 16) (s R1 : ℚ)
    (p3 : SmdpPlannerState probeCfg.plannerConfig) : Prop where
  pop : p3.queries.populatedCount = 3
  wc : p3.queries.writeCursor.val = 3
  rc : p3.queries.readCursor.val = 1
  e0 : p3.queries.entries.get ⟨0, by decide⟩ = ⟨z0, a0⟩
  e1 : p3.queries.entries.get ⟨1, by decide⟩ = ⟨z0, a0⟩
  e2 : p3.queries.entries.get ⟨2, by decide⟩ = ⟨z1, a1⟩
  tr0 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (R1 / 100 + 1 / 10000) (p3.transitions.get a0)
  tr0B : |numerical32 (p3.transitions.get a0).rewardBias.value - s * (R1 / 100)| ≤ 1 / 25000
  tr1 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (1 / 10000) (p3.transitions.get a1)
  tr1B : |numerical32 (p3.transitions.get a1).rewardBias.value| ≤ 1 / 20000
  opt : ∀ o : Fin 4, OptRewardInv (1 / 10000) ((104 / 100) * (R1 / 100) + 2 / 1000)
    (1 / 12000) (7 / 5) (p3.smdpOptions.get o)
  vZW : HeadZeroWeights p3.stateValue
  vTZ : TraceZeroWeights p3.stateValueTrace
  vB : |numerical32 p3.stateValue.bias.value| ≤ (11 / 10) * (R1 / 100) + 1 / 200
  vTBLo : -(1 / 1000) ≤ numerical32 p3.stateValueTrace.bias.value
  vTBHi : numerical32 p3.stateValueTrace.bias.value ≤ 9 / 5 + 1 / 1000
  qZW : ∀ a : Fin 2, HeadZeroWeights (p3.actionValues.get a)
  qTZ : ∀ a : Fin 2, TraceZeroWeights (p3.actionValueTraces.get a)
  qB0 : |numerical32 (p3.actionValues.get a0).bias.value - s * (R1 / 100)| ≤
    (1 / 10) * (R1 / 100) + 2 / 1000
  qB1 : |numerical32 (p3.actionValues.get a1).bias.value| ≤
    (25 / 1000) * (R1 / 100) + 1 / 1000
  qTB0 : |numerical32 (p3.actionValueTraces.get a0).bias.value - (127 / 128) * (4 / 5)| ≤
    1 / 5000
  qTB1 : numerical32 (p3.actionValueTraces.get a1).bias.value = 1

theorem fin2_cases_ne {a0 a1 : Fin 2} (hNe : a1 ≠ a0) (a : Fin 2) : a = a0 ∨ a = a1 := by
  omega

theorem planner_t0_step (a0 : Fin 2) (z0 : LatentVec 16) (hZ0 : ZeroLatentVec z0)
    (mask0 : ActionMask probeCfg.maxActions) (tr : OptionTrack)
    (hTr : tr.Valid probeCfg.optionCount) :
    let p0 := SmdpPlannerState.initial probeCfg.plannerConfig
    let seeded : SmdpPlannerState probeCfg.plannerConfig :=
      { p0 with
        queries := p0.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z0, a0⟩
        track := tr
        trackValid := hTr }
    PrefixP1 a0 z0 (runSmdpBackups 4 seeded (v2OptionPolicy probeCfg mask0)).1 := by
  intro p0 seeded
  have hQ0 : p0.queries.writeCursor = ⟨0, by decide⟩ ∧
      p0.queries.readCursor = ⟨0, by decide⟩ ∧
      p0.queries.populatedCount = 0 := QuerySet.initial_fields 16 2 16 (by decide) (by decide)
  have hPush := querySet_push_eq p0.queries probeCfg.plannerConfig.queryCapacityPos ⟨z0, a0⟩
    (by rw [hQ0.2.2]; decide)
  have hPop : 0 < seeded.queries.populatedCount := by
    have h1 : seeded.queries.populatedCount = p0.queries.populatedCount + 1 := hPush.1
    rw [h1, hQ0.2.2]; decide
  have hStep : ∀ (st : SmdpPlannerState probeCfg.plannerConfig) (B : ℚ),
      0 ≤ B → B ≤ 1 / 4000 →
      st.queries.populatedCount = 1 → st.queries.writeCursor.val = 1 →
      st.queries.readCursor.val = 0 → st.queries.entries.get ⟨0, by decide⟩ = ⟨z0, a0⟩ →
      (∀ a : Fin 2, TransInv 0 (1 / 16) 0 0 0 0 (st.transitions.get a)) →
      (∀ o : Fin 4, OptRewardInv 0 0 0 0 (st.smdpOptions.get o)) →
      HeadZeroWeights st.stateValue → TraceZeroWeights st.stateValueTrace →
      |numerical32 st.stateValue.bias.value| ≤ B →
      numerical32 st.stateValueTrace.bias.value = 0 →
      (∀ a : Fin 2, HeadZeroWeights (st.actionValues.get a)) →
      (∀ a : Fin 2, TraceZeroWeights (st.actionValueTraces.get a)) →
      (∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value| ≤ B) →
      (∀ a : Fin 2, numerical32 (st.actionValueTraces.get a).bias.value = 0) →
      let st' := smdpDynaBackupStep st (v2OptionPolicy probeCfg mask0)
      st'.queries.populatedCount = 1 ∧ st'.queries.writeCursor.val = 1 ∧
      st'.queries.readCursor.val = 0 ∧
      st'.queries.entries.get ⟨0, by decide⟩ = ⟨z0, a0⟩ ∧
      (∀ a : Fin 2, TransInv 0 (1 / 16) 0 0 0 0 (st'.transitions.get a)) ∧
      (∀ o : Fin 4, OptRewardInv 0 0 0 0 (st'.smdpOptions.get o)) ∧
      HeadZeroWeights st'.stateValue ∧ TraceZeroWeights st'.stateValueTrace ∧
      |numerical32 st'.stateValue.bias.value| ≤ B + 1 / 16000 ∧
      numerical32 st'.stateValueTrace.bias.value = 0 ∧
      (∀ a : Fin 2, HeadZeroWeights (st'.actionValues.get a)) ∧
      (∀ a : Fin 2, TraceZeroWeights (st'.actionValueTraces.get a)) ∧
      (∀ a : Fin 2, |numerical32 (st'.actionValues.get a).bias.value| ≤ B + 1 / 16000) ∧
      (∀ a : Fin 2, numerical32 (st'.actionValueTraces.get a).bias.value = 0) := by
    intro st B hBNN hBLe hP hW hR hE hTI hOI hVZW hVTZ hVB hVTB hQZW hQTZ hQB hQTB st'
    have hPopS : 0 < st.queries.populatedCount := by omega
    have hNxt := querySet_next_eq st.queries hPopS ⟨0, by decide⟩ (by rw [hP, hR])
    have hQEq : (st.queries.nextPopulatedQuery hPopS).2.1 = ⟨z0, a0⟩ := hNxt.1.trans hE
    have hZ : ZeroLatentVec (st.queries.nextPopulatedQuery hPopS).2.1.latent := by
      rw [hQEq]; exact hZ0
    have hBk := zeroLatent_backup_step st mask0 hPopS hZ 0 (1 / 16) 0 0 0 0 0 0 0 0 B B 0 0 0 B
      (hTI _) (hOI _) hVZW hQZW hVB hQB
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith only [hBLe]) (by linarith only [hBLe])
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [sub_zero]; exact (hTI _).rewB) (by rw [sub_zero]; exact hQB _)
    have hQSt : st'.queries = (st.queries.nextPopulatedQuery hPopS).2.2 := hBk.2.2.2.2.2.1
    refine ⟨(congrArg QuerySet.populatedCount hQSt).trans (hNxt.2.2.2.1.trans hP),
      (congrArg (fun qs => qs.writeCursor.val) hQSt).trans
        ((congrArg Fin.val hNxt.2.2.1).trans hW),
      (congrArg (fun qs => qs.readCursor.val) hQSt).trans
        (hNxt.2.2.2.2.trans (by rw [hP, hR])),
      (congrArg (fun qs => qs.entries.get ⟨0, by decide⟩) hQSt).trans
        ((congrArg (fun v => v.get ⟨0, by decide⟩) hNxt.2.1).trans hE),
      fun a => by rw [hBk.1]; exact hTI a,
      fun o => by rw [hBk.2.1]; exact hOI o,
      hBk.2.2.2.2.2.2.1, by rw [hBk.2.2.1]; exact hVTZ,
      by have h1 : |numerical32 st'.stateValue.bias.value| ≤ B + (1 / 100) * 0 + 1 / 20000 :=
          hBk.2.2.2.2.2.2.2.2.1; linarith only [h1],
      by rw [hBk.2.2.1]; exact hVTB, hBk.2.2.2.2.2.2.2.1,
      fun a => by rw [hBk.2.2.2.1]; exact hQTZ a, fun a => ?_,
      fun a => by rw [hBk.2.2.2.1]; exact hQTB a⟩
    by_cases hEq : a = (st.queries.nextPopulatedQuery hPopS).2.1.action
    · subst hEq
      have h1 : |numerical32 (st'.actionValues.get _).bias.value - 0| ≤
          B + (1 / 100) * (0 + B) + 1 / 20000 := hBk.2.2.2.2.2.2.2.2.2.2
      rw [sub_zero] at h1; linarith only [h1, hBNN, hBLe]
    · have hNE := hBk.2.2.2.2.2.2.2.2.2.1 a hEq
      change |numerical32 (st'.actionValues.get a).bias.value| ≤ _
      rw [hNE]; linarith only [hQB a]
  have hE0 : seeded.queries.entries.get ⟨0, by decide⟩ = ⟨z0, a0⟩ :=
    (congrArg (fun idx => (p0.queries.push probeCfg.plannerConfig.queryCapacityPos
      ⟨z0, a0⟩).entries.get idx) (Fin.ext hQ0.2.2)).symm.trans hPush.2.2.2.1
  have h1 := hStep seeded 0 (by norm_num) (by norm_num)
    (hPush.1.trans (by rw [hQ0.2.2]))
    (hPush.2.1.trans (by rw [hQ0.2.2]; decide))
    ((congrArg Fin.val hPush.2.2.1).trans (congrArg Fin.val hQ0.2.1)) hE0
    (fun a => by
      change TransInv 0 (1 / 16) 0 0 0 0
        ((Vector.replicate 2 (TransitionSlice.initial 16)).get a)
      rw [plan_vec_get_replicate]; exact transInv_initial)
    (fun o => by
      change OptRewardInv 0 0 0 0
        ((Vector.replicate 4 (SmdpOptionModel.initial 16 2 defaultPlannerGamma)).get o)
      rw [plan_vec_get_replicate]; exact optRewardInv_initial)
    headZeroWeights_initial traceZeroWeights_initial
    (by change |numerical32 (LinearHead.initial 16).bias.value| ≤ 0
        rw [linearHead_initial_bias_num, abs_zero])
    linearTrace_zero_bias_num
    (fun a => by
      change HeadZeroWeights ((Vector.replicate 2 (LinearHead.initial 16)).get a)
      rw [plan_vec_get_replicate]; exact headZeroWeights_initial)
    (fun a => by
      change TraceZeroWeights ((Vector.replicate 2 (LinearTrace.zero 16)).get a)
      rw [plan_vec_get_replicate]; exact traceZeroWeights_initial)
    (fun a => by
      change |numerical32 ((Vector.replicate 2 (LinearHead.initial 16)).get a).bias.value| ≤ 0
      rw [plan_vec_get_replicate, linearHead_initial_bias_num, abs_zero])
    (fun a => by
      change numerical32 ((Vector.replicate 2 (LinearTrace.zero 16)).get a).bias.value = 0
      rw [plan_vec_get_replicate]; exact linearTrace_zero_bias_num)
  have h2 := hStep _ (1 / 16000) (by norm_num) (by norm_num) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1
    h1.2.2.2.2.1 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.1
    (by linarith only [h1.2.2.2.2.2.2.2.2.1]) h1.2.2.2.2.2.2.2.2.2.1
    h1.2.2.2.2.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2.2.2.2.1
    (fun a => by linarith only [h1.2.2.2.2.2.2.2.2.2.2.2.2.1 a])
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h3 := hStep _ (2 / 16000) (by norm_num) (by norm_num) h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1
    h2.2.2.2.2.1 h2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.1
    (by linarith only [h2.2.2.2.2.2.2.2.2.1]) h2.2.2.2.2.2.2.2.2.2.1
    h2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.1
    (fun a => by linarith only [h2.2.2.2.2.2.2.2.2.2.2.2.2.1 a])
    h2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h4 := hStep _ (3 / 16000) (by norm_num) (by norm_num) h3.1 h3.2.1 h3.2.2.1 h3.2.2.2.1
    h3.2.2.2.2.1 h3.2.2.2.2.2.1 h3.2.2.2.2.2.2.1 h3.2.2.2.2.2.2.2.1
    (by linarith only [h3.2.2.2.2.2.2.2.2.1]) h3.2.2.2.2.2.2.2.2.2.1
    h3.2.2.2.2.2.2.2.2.2.2.1 h3.2.2.2.2.2.2.2.2.2.2.2.1
    (fun a => by linarith only [h3.2.2.2.2.2.2.2.2.2.2.2.2.1 a])
    h3.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [runSmdpBackups_4_eq seeded (v2OptionPolicy probeCfg mask0) hPop]
  exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1,
    h4.2.2.2.2.2.2.2.1, by linarith only [h4.2.2.2.2.2.2.2.2.1],
    h4.2.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.2.2.1,
    fun a => by linarith only [h4.2.2.2.2.2.2.2.2.2.2.2.2.1 a],
    h4.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem planner_t1_step
    (p1 : SmdpPlannerState probeCfg.plannerConfig)
    (a0 a1 : Fin 2) (hNe : a1 ≠ a0) (z0 z1 : LatentVec 16)
    (hZ0 : ZeroLatentVec z0) (hP1 : PrefixP1 a0 z0 p1)
    (mask1 : ActionMask probeCfg.maxActions)
    (r1 : ModelReward) (s R1 : ℚ) (hS : s = 1 ∨ s = -1) (hR1Lo : 1 ≤ R1) (hR1Hi : R1 ≤ 30)
    (hR1Eq : numerical32 r1.value = s * R1)
    (beh0 tgt0 : UnitProb) (optTgt0 : Vector UnitProb 4) (ext0 : Vector LatentScalar 4)
    (trEv : TrackEvent probeCfg.plannerConfig.model.optionCount) :
    let inp1 : SmdpTransitionInput probeCfg.plannerConfig.model :=
      ⟨z0, a0, r1, z1, beh0, tgt0, optTgt0, v2OptionTermProbs probeCfg,
        v2OptionNextPolicies probeCfg mask1 z1, Vector.replicate 4 tgt0, ext0, trEv⟩
    PrefixP2 a0 a1 z0 s R1
      (smdpLearnAndPlanCosted p1 (v2OptionPolicy probeCfg mask1) inp1).val.1 := by
  intro inp1
  have hSAbs : |s| = 1 := by rcases hS with rfl | rfl <;> norm_num
  have hR1Abs : |numerical32 r1.value| = R1 := by
    rw [hR1Eq, abs_mul, hSAbs, one_mul, abs_of_nonneg (by linarith only [hR1Lo])]
  set u : ℚ := R1 / 100
  have huLo : 1 / 100 ≤ u := by dsimp only [u]; linarith only [hR1Lo]
  have huHi : u ≤ 3 / 10 := by dsimp only [u]; linarith only [hR1Hi]
  have hSUAbs : |s * u| = u := by
    rw [abs_mul, hSAbs, one_mul, abs_of_nonneg (by linarith only [huLo])]
  have hML := smdpModelLearn_fields p1 inp1
  set learned := (smdpModelLearnCosted p1 inp1).val
  have hTr0U := transitionSlice_update_bounds (p1.transitions.get a0) z0 z1 r1 0 (1 / 16) 0 0 0 0
    (hP1.tr a0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [hR1Abs]; linarith only [hR1Hi]) true (fun _ => hZ0)
  dsimp only at hTr0U
  have hPred0 : |numerical32 ((p1.transitions.get a0).predictCosted z0).val.reward.value| ≤
      1 / 50000 := by
    have hTP := transitionSlice_predict_bounds (p1.transitions.get a0) z0 0 (1 / 16) 0 0 0 0
      (hP1.tr a0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have h2 : |numerical32 ((p1.transitions.get a0).predictCosted z0).val.reward.value -
        (((List.finRange 16).map fun i =>
          numerical32 ((p1.transitions.get a0).rewardWeights.get i).value *
            numerical32 (z0.get i).value).sum +
          numerical32 (p1.transitions.get a0).rewardBias.value)| ≤ 1 / 50000 := hTP.2
    have hS0 : ((List.finRange 16).map fun i =>
        numerical32 ((p1.transitions.get a0).rewardWeights.get i).value *
          numerical32 (z0.get i).value).sum = 0 := list_sum16_zero_right _ z0 hZ0
    rw [hS0, zero_add] at h2
    have h1 := plan_q_abs_le_of_sub h2 (hP1.tr a0).rewB; linarith only [h1]
  have hLTr0Eq : learned.transitions.get a0 =
      ((p1.transitions.get a0).updateCosted defaultPlannerStepSize z0 z1 r1).val := hML.1
  have hLTr0 : TransInv 0 (1 / 16) 0 (1 / 80) 0 (u + 1 / 10000) (learned.transitions.get a0) := by
    rw [hLTr0Eq]
    exact transInv_mono hTr0U.1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rw [hR1Abs]; dsimp only [u]; linarith only [hR1Hi])
  have hLTr0B : |numerical32 (learned.transitions.get a0).rewardBias.value - s * u| ≤
      1 / 25000 := by
    rw [hLTr0Eq]
    have hRB0 : numerical32 (p1.transitions.get a0).rewardBias.value = 0 :=
      abs_eq_zero.mp (le_antisymm (hP1.tr a0).rewB (abs_nonneg _))
    have hA : |numerical32 ((p1.transitions.get a0).updateCosted defaultPlannerStepSize z0 z1
          r1).val.rewardBias.value - (1 / 100) * (s * R1 -
            numerical32 ((p1.transitions.get a0).predictCosted z0).val.reward.value)| ≤
        1 / 30000 := by
      have h1 := hTr0U.2.2.1; rw [hRB0, zero_add, hR1Eq] at h1; exact h1
    have hId : numerical32 ((p1.transitions.get a0).updateCosted defaultPlannerStepSize z0 z1
          r1).val.rewardBias.value - s * u =
        (numerical32 ((p1.transitions.get a0).updateCosted defaultPlannerStepSize z0 z1
          r1).val.rewardBias.value - (1 / 100) * (s * R1 -
            numerical32 ((p1.transitions.get a0).predictCosted z0).val.reward.value)) -
        (1 / 100) * numerical32 ((p1.transitions.get a0).predictCosted z0).val.reward.value := by
      dsimp only [u]; ring
    rw [hId]
    have hTri := abs_sub
      (numerical32 ((p1.transitions.get a0).updateCosted defaultPlannerStepSize z0 z1
        r1).val.rewardBias.value - (1 / 100) * (s * R1 -
          numerical32 ((p1.transitions.get a0).predictCosted z0).val.reward.value))
      ((1 / 100) * numerical32 ((p1.transitions.get a0).predictCosted z0).val.reward.value)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)] at hTri
    linarith only [hTri, hA, hPred0]
  have hLTr1 : TransInv 0 (1 / 16) 0 0 0 0 (learned.transitions.get a1) := by
    rw [hML.2.1 a1 hNe]; exact hP1.tr a1
  have hLOpt : ∀ o : Fin 4,
      OptRewardInv (1 / 25000) (u + 1 / 1000) (1 / 20000) (4 / 5) (learned.smdpOptions.get o) := by
    intro o; rw [hML.2.2.1 o]
    change OptRewardInv _ _ _ _ (((p1.smdpOptions.get o).updateCosted .retrace
      defaultPlannerLambda defaultPlannerStepSize (optTgt0.get o) beh0
      ((v2OptionTermProbs probeCfg).get o) ((v2OptionNextPolicies probeCfg mask1 z1).get o)
      z0 z1 a0 r1).val)
    rw [v2OptionTermProbs_get o, v2OptionNextPolicies_get mask1 z1 o]
    have hU := smdpOptionModel_update_reward_inv (p1.smdpOptions.get o)
      (p1.optionsGammaAligned o) mask1 o (optTgt0.get o) beh0 z0 z1 a0 r1 R1 0 0 0 0 0
      (R1 + 1 / 1000) (hP1.opt o) (by rw [hR1Abs]) (fun i => by rw [hZ0 i, abs_zero])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by linarith only [hR1Hi])
    exact optRewardInv_mono hU (by linarith only [hR1Hi])
      (by dsimp only [u]; linarith only [hR1Hi]) (by norm_num) (by norm_num)
  have hPush := querySet_push_eq p1.queries probeCfg.plannerConfig.queryCapacityPos ⟨z0, a0⟩
    (by rw [hP1.pop]; decide)
  set realTc := offPolicyTraceWeight .retrace defaultPlannerLambda tgt0 beh0
  set realRho := realTransitionWeight .retrace tgt0 beh0
  have hTcB := retraceWeight_default_bounds tgt0 beh0
  have hVNext : numerical32 (p1.stateValue.eval z1).value =
      numerical32 p1.stateValue.bias.value := linearHead_eval16_zeroWeights p1.stateValue z1 hP1.vZW
  set realTgt := bellmanTarget defaultPlannerGamma r1 (p1.stateValue.eval z1)
  have hRTApprox := bellmanTarget_approx r1 (p1.stateValue.eval z1)
    (by rw [hR1Abs]; linarith only [hR1Hi]) (by rw [hVNext]; linarith only [hP1.vB])
  have hRTDiff : |numerical32 realTgt.value - s * R1| ≤ 1 / 3000 := by
    have hId : numerical32 realTgt.value - s * R1 =
        (numerical32 realTgt.value -
          (numerical32 r1.value + (127 / 128) * numerical32 (p1.stateValue.eval z1).value)) +
        (127 / 128) * numerical32 p1.stateValue.bias.value := by
      rw [hR1Eq, hVNext]; ring
    rw [hId]
    have hTri := abs_add_le
      (numerical32 realTgt.value -
        (numerical32 r1.value + (127 / 128) * numerical32 (p1.stateValue.eval z1).value))
      ((127 / 128) * numerical32 p1.stateValue.bias.value)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 127 / 128)] at hTri
    linarith only [hTri, hRTApprox, hP1.vB]
  have hRTAbs : |numerical32 realTgt.value| ≤ R1 + 1 / 3000 := by
    have hEx : |s * R1| ≤ R1 := by
      rw [abs_mul, hSAbs, one_mul, abs_of_nonneg (by linarith only [hR1Lo])]
    exact plan_q_abs_le_of_sub hRTDiff hEx
  set qRes := (updateRealActionValuesCosted defaultPlannerGamma defaultPlannerStepSize realTc
    p1.actionValues p1.actionValueTraces z0 a0 realTgt).val
  set vRes := (updateRealStateValueCosted defaultPlannerGamma defaultPlannerStepSize realTc
    realRho p1.stateValue p1.stateValueTrace z0 realTgt).val
  have hQU := updateRealActionValues_bounds realTc p1.actionValues p1.actionValueTraces z0 a0
    realTgt 0 (1 / 4000) 0 0 (R1 + 1 / 3000)
    (fun a => headZeroWeights_abs_zero (hP1.qZW a)) hP1.qB
    (fun a => traceZeroWeights_abs_zero (hP1.qTZ a))
    (fun a => by
      change |numerical32 (p1.actionValueTraces.get a).bias.value| ≤ 0
      rw [hP1.qTB a, abs_zero])
    hRTAbs (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [hR1Hi])
  have hVU := updateRealStateValue_bounds realTc realRho p1.stateValue p1.stateValueTrace z0
    realTgt 0 (1 / 4000) 0 0 (R1 + 1 / 3000) hTcB.2
    (headZeroWeights_abs_zero hP1.vZW) hP1.vB
    (traceZeroWeights_abs_zero hP1.vTZ) (by rw [hP1.vTB]; norm_num)
    (by rw [hP1.vTB]) (by norm_num) hRTAbs (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith only [hR1Hi])
  have hQTB0 : numerical32 (qRes.2.get a0).bias.value = 1 := hQU.2.2.1 a0 (hP1.qTB a0) rfl
  have hQTB1 : numerical32 (qRes.2.get a1).bias.value = 0 := hQU.2.1 a1 (hP1.qTB a1) hNe
  have hQTZ : ∀ a : Fin 2, TraceZeroWeights (qRes.2.get a) := fun a i =>
    hQU.2.2.2.1 a i (hP1.qTZ a i) (Or.inr (hZ0 i))
  have hQZW : ∀ a : Fin 2, HeadZeroWeights (qRes.1.get a) := fun a i =>
    (hQU.2.2.2.2.2.2.2.1 a i (hQTZ a i)).trans (hP1.qZW a i)
  have hQB0 : |numerical32 (qRes.1.get a0).bias.value - s * u| ≤ 1 / 3000 := by
    have hP0 : numerical32 ((p1.actionValues.get a0).eval z0).value =
        numerical32 (p1.actionValues.get a0).bias.value := hQU.2.2.2.2.2.2.2.2.2 (hP1.qZW a0)
    have hA : |numerical32 (qRes.1.get a0).bias.value -
        (numerical32 (p1.actionValues.get a0).bias.value +
          (1 / 100) * (numerical32 realTgt.value -
            numerical32 (p1.actionValues.get a0).bias.value))| ≤ 1 / 30000 := by
      have h1 : |numerical32 (qRes.1.get a0).bias.value -
          (numerical32 (p1.actionValues.get a0).bias.value +
            (1 / 100) * (numerical32 realTgt.value -
              numerical32 ((p1.actionValues.get a0).eval z0).value) *
              numerical32 (qRes.2.get a0).bias.value)| ≤ 1 / 30000 := hQU.2.2.2.2.2.1 a0
      rw [hQTB0, mul_one, hP0] at h1; exact h1
    have hId : numerical32 (qRes.1.get a0).bias.value - s * u =
        (numerical32 (qRes.1.get a0).bias.value -
          (numerical32 (p1.actionValues.get a0).bias.value +
            (1 / 100) * (numerical32 realTgt.value -
              numerical32 (p1.actionValues.get a0).bias.value))) +
        ((99 / 100) * numerical32 (p1.actionValues.get a0).bias.value +
          (1 / 100) * (numerical32 realTgt.value - s * R1)) := by dsimp only [u]; ring
    rw [hId]
    have hT1 := abs_add_le
      (numerical32 (qRes.1.get a0).bias.value -
        (numerical32 (p1.actionValues.get a0).bias.value +
          (1 / 100) * (numerical32 realTgt.value -
            numerical32 (p1.actionValues.get a0).bias.value)))
      ((99 / 100) * numerical32 (p1.actionValues.get a0).bias.value +
        (1 / 100) * (numerical32 realTgt.value - s * R1))
    have hT2 := abs_add_le ((99 / 100) * numerical32 (p1.actionValues.get a0).bias.value)
      ((1 / 100) * (numerical32 realTgt.value - s * R1))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 99 / 100)] at hT2
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)] at hT2
    linarith only [hT1, hT2, hA, hP1.qB a0, hRTDiff]
  have hQB1 : |numerical32 (qRes.1.get a1).bias.value| ≤ 1 / 3000 := by
    have hA : |numerical32 (qRes.1.get a1).bias.value -
        (numerical32 (p1.actionValues.get a1).bias.value +
          (1 / 100) * (numerical32 realTgt.value -
            numerical32 ((p1.actionValues.get a0).eval z0).value) *
            numerical32 (qRes.2.get a1).bias.value)| ≤ 1 / 30000 := hQU.2.2.2.2.2.1 a1
    rw [hQTB1, mul_zero, add_zero] at hA
    have h1 := plan_q_abs_le_of_sub hA (hP1.qB a1); linarith only [h1]
  have hVTZ : TraceZeroWeights vRes.2 := fun i => hVU.2.2.1 i (hP1.vTZ i) (hZ0 i)
  have hVZW : HeadZeroWeights vRes.1 := fun i => (hVU.2.2.2.2.2.1 i (hVTZ i)).trans (hP1.vZW i)
  have hVTBLo : -(1 / 1000) ≤ numerical32 vRes.2.bias.value := hVU.1.1
  have hVTBHi : numerical32 vRes.2.bias.value ≤ 1 + 1 / 50000 := by
    have h1 : numerical32 vRes.2.bias.value ≤ (4 / 5) * 0 + 1 + 1 / 50000 := hVU.1.2
    linarith only [h1]
  have hVB : |numerical32 vRes.1.bias.value| ≤ u + 1 / 2000 := by
    have hVP0 : numerical32 (p1.stateValue.eval z0).value =
        numerical32 p1.stateValue.bias.value := hVU.2.2.2.2.2.2.2 hP1.vZW
    have hA : |numerical32 vRes.1.bias.value - (numerical32 p1.stateValue.bias.value +
        (1 / 100) * (numerical32 realTgt.value - numerical32 p1.stateValue.bias.value) *
          numerical32 vRes.2.bias.value)| ≤ 1 / 30000 := by
      have h1 : |numerical32 vRes.1.bias.value - (numerical32 p1.stateValue.bias.value +
          (1 / 100) * (numerical32 realTgt.value -
            numerical32 (p1.stateValue.eval z0).value) *
            numerical32 vRes.2.bias.value)| ≤ 1 / 30000 := hVU.2.2.2.1
      rw [hVP0] at h1; exact h1
    have hDiff : |numerical32 realTgt.value - numerical32 p1.stateValue.bias.value| ≤
        R1 + 1 / 1500 := le_trans (abs_sub _ _) (by linarith only [hRTAbs, hP1.vB])
    have hTrAbs : |numerical32 vRes.2.bias.value| ≤ 1 + 1 / 50000 :=
      abs_le.mpr ⟨by linarith only [hVTBLo], hVTBHi⟩
    have hProd : |(1 / 100) * (numerical32 realTgt.value - numerical32 p1.stateValue.bias.value) *
        numerical32 vRes.2.bias.value| ≤ u + 1 / 5000 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 100)]
      have h1 := mul_le_mul hDiff hTrAbs (abs_nonneg _) (by linarith only [hR1Lo])
      dsimp only [u]; nlinarith only [h1, hR1Hi]
    have hEx : |numerical32 p1.stateValue.bias.value +
        (1 / 100) * (numerical32 realTgt.value - numerical32 p1.stateValue.bias.value) *
          numerical32 vRes.2.bias.value| ≤ u + 9 / 20000 :=
      le_trans (abs_add_le _ _) (by linarith only [hP1.vB, hProd])
    have h1 := plan_q_abs_le_of_sub hA hEx; linarith only [h1]
  set afterLearn : SmdpPlannerState probeCfg.plannerConfig :=
    { learned with
      queries := learned.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z0, a0⟩
      stateValue := vRes.1
      stateValueTrace := vRes.2
      actionValues := qRes.1
      actionValueTraces := qRes.2 }
  have hLap : (smdpLearnAndPlanCosted p1 (v2OptionPolicy probeCfg mask1) inp1).val.1 =
      (runSmdpBackups 4 afterLearn (v2OptionPolicy probeCfg mask1)).1 := by
    have hF := smdpLearnAndPlan_fields p1 (v2OptionPolicy probeCfg mask1) inp1
    dsimp only at hF
    rw [hML.2.2.2.2.1, hML.2.2.2.2.2.1, hML.2.2.2.2.2.2.1, hML.2.2.2.2.2.2.2.1] at hF
    exact hF
  have hALQ : afterLearn.queries =
      p1.queries.push probeCfg.plannerConfig.queryCapacityPos ⟨z0, a0⟩ :=
    congrArg (fun qs => qs.push probeCfg.plannerConfig.queryCapacityPos ⟨z0, a0⟩) hML.2.2.2.1
  have hPopAL : 0 < afterLearn.queries.populatedCount := by
    have h1 : afterLearn.queries.populatedCount = 2 :=
      (congrArg QuerySet.populatedCount hALQ).trans (hPush.1.trans (by rw [hP1.pop]))
    rw [h1]; decide
  have hBkStep : ∀ (st : SmdpPlannerState probeCfg.plannerConfig) (rc : Nat) (VB dQ : ℚ),
      VB ≤ 1 → dQ ≤ 1 →
      st.queries.populatedCount = 2 → st.queries.writeCursor.val = 2 →
      st.queries.readCursor.val = rc →
      st.queries.entries.get ⟨0, by decide⟩ = ⟨z0, a0⟩ →
      st.queries.entries.get ⟨1, by decide⟩ = ⟨z0, a0⟩ →
      TransInv 0 (1 / 16) 0 (1 / 80) 0 (u + 1 / 10000) (st.transitions.get a0) →
      |numerical32 (st.transitions.get a0).rewardBias.value - s * u| ≤ 1 / 25000 →
      TransInv 0 (1 / 16) 0 0 0 0 (st.transitions.get a1) →
      (∀ o : Fin 4, OptRewardInv (1 / 25000) (u + 1 / 1000) (1 / 20000) (4 / 5)
        (st.smdpOptions.get o)) →
      HeadZeroWeights st.stateValue → TraceZeroWeights st.stateValueTrace →
      |numerical32 st.stateValue.bias.value| ≤ VB →
      -(1 / 1000) ≤ numerical32 st.stateValueTrace.bias.value →
      numerical32 st.stateValueTrace.bias.value ≤ 1 + 1 / 50000 →
      (∀ a : Fin 2, HeadZeroWeights (st.actionValues.get a)) →
      (∀ a : Fin 2, TraceZeroWeights (st.actionValueTraces.get a)) →
      |numerical32 (st.actionValues.get a0).bias.value - s * u| ≤ dQ →
      |numerical32 (st.actionValues.get a1).bias.value| ≤ 1 / 3000 →
      numerical32 (st.actionValueTraces.get a0).bias.value = 1 →
      numerical32 (st.actionValueTraces.get a1).bias.value = 0 →
      let st' := smdpDynaBackupStep st (v2OptionPolicy probeCfg mask1)
      st'.queries.populatedCount = 2 ∧ st'.queries.writeCursor.val = 2 ∧
      st'.queries.readCursor.val = (rc + 1) % 2 ∧
      st'.queries.entries.get ⟨0, by decide⟩ = ⟨z0, a0⟩ ∧
      st'.queries.entries.get ⟨1, by decide⟩ = ⟨z0, a0⟩ ∧
      TransInv 0 (1 / 16) 0 (1 / 80) 0 (u + 1 / 10000) (st'.transitions.get a0) ∧
      |numerical32 (st'.transitions.get a0).rewardBias.value - s * u| ≤ 1 / 25000 ∧
      TransInv 0 (1 / 16) 0 0 0 0 (st'.transitions.get a1) ∧
      (∀ o : Fin 4, OptRewardInv (1 / 25000) (u + 1 / 1000) (1 / 20000) (4 / 5)
        (st'.smdpOptions.get o)) ∧
      HeadZeroWeights st'.stateValue ∧ TraceZeroWeights st'.stateValueTrace ∧
      |numerical32 st'.stateValue.bias.value| ≤ VB + (1 / 100) * u + 1 / 10000 ∧
      -(1 / 1000) ≤ numerical32 st'.stateValueTrace.bias.value ∧
      numerical32 st'.stateValueTrace.bias.value ≤ 1 + 1 / 50000 ∧
      (∀ a : Fin 2, HeadZeroWeights (st'.actionValues.get a)) ∧
      (∀ a : Fin 2, TraceZeroWeights (st'.actionValueTraces.get a)) ∧
      |numerical32 (st'.actionValues.get a0).bias.value - s * u| ≤
        dQ + (1 / 100) * VB + 1 / 15000 ∧
      |numerical32 (st'.actionValues.get a1).bias.value| ≤ 1 / 3000 ∧
      numerical32 (st'.actionValueTraces.get a0).bias.value = 1 ∧
      numerical32 (st'.actionValueTraces.get a1).bias.value = 0 := by
    intro st rc VB dQ hVBLe hDQLe hP hW hR hE0 hE1 hT0 hT0B hT1 hO hVZW hVTZ
      hVB' hVTLo hVTHi hQZW' hQTZ' hQB0' hQB1' hQTB0' hQTB1' st'
    have hPopS : 0 < st.queries.populatedCount := by omega
    have hSlotLt : rc % 2 < 16 := by omega
    have hNxt := querySet_next_eq st.queries hPopS ⟨rc % 2, hSlotLt⟩ (by rw [hP, hR])
    have hQEq : (st.queries.nextPopulatedQuery hPopS).2.1 = ⟨z0, a0⟩ := by
      refine hNxt.1.trans ?_
      have hC : rc % 2 = 0 ∨ rc % 2 = 1 := by omega
      rcases hC with h0 | h1
      · exact (congrArg (fun idx => st.queries.entries.get idx) (Fin.ext h0)).trans hE0
      · exact (congrArg (fun idx => st.queries.entries.get idx) (Fin.ext h1)).trans hE1
    have hActEq : (st.queries.nextPopulatedQuery hPopS).2.1.action = a0 := by rw [hQEq]
    have hLatZ : ZeroLatentVec (st.queries.nextPopulatedQuery hPopS).2.1.latent := by
      rw [hQEq]; exact hZ0
    have hQBAll : ∀ a : Fin 2, |numerical32 (st.actionValues.get a).bias.value| ≤ 2 :=
      fun a => by
        rcases fin2_cases_ne hNe a with rfl | rfl
        · have h1 := plan_q_abs_le_of_sub hQB0' (by rw [hSUAbs])
          linarith only [h1, huHi, hDQLe]
        · linarith only [hQB1']
    have hBk := zeroLatent_backup_step st mask1 hPopS hLatZ 0 (1 / 16) 0 (1 / 80) 0
      (u + 1 / 10000) (1 / 25000) (u + 1 / 1000) (1 / 20000) (4 / 5) VB 2 (u + 1 / 500)
      (s * u) (1 / 25000) dQ
      (by rw [hActEq]; exact hT0) (hO _) hVZW hQZW' hVB' hQBAll
      (by norm_num) (by norm_num) (by norm_num) (by linarith only [huHi]) (by norm_num)
      (by norm_num) (by linarith only [huHi]) (by linarith only [hVBLe]) (by norm_num)
      (by linarith only [huLo]) (by linarith only [huLo]) (by linarith only [huHi])
      (by rw [hActEq]; exact hT0B) (by rw [hActEq]; exact hQB0')
    have hQSt : st'.queries = (st.queries.nextPopulatedQuery hPopS).2.2 := hBk.2.2.2.2.2.1
    refine ⟨(congrArg QuerySet.populatedCount hQSt).trans (hNxt.2.2.2.1.trans hP),
      (congrArg (fun qs => qs.writeCursor.val) hQSt).trans
        ((congrArg Fin.val hNxt.2.2.1).trans hW),
      (congrArg (fun qs => qs.readCursor.val) hQSt).trans
        (hNxt.2.2.2.2.trans (by rw [hP, hR])),
      (congrArg (fun qs => qs.entries.get ⟨0, by decide⟩) hQSt).trans
        ((congrArg (fun v => v.get ⟨0, by decide⟩) hNxt.2.1).trans hE0),
      (congrArg (fun qs => qs.entries.get ⟨1, by decide⟩) hQSt).trans
        ((congrArg (fun v => v.get ⟨1, by decide⟩) hNxt.2.1).trans hE1),
      by rw [hBk.1]; exact hT0, by rw [hBk.1]; exact hT0B, by rw [hBk.1]; exact hT1,
      fun o => by rw [hBk.2.1]; exact hO o, hBk.2.2.2.2.2.2.1,
      by rw [hBk.2.2.1]; exact hVTZ,
      by have h1 : |numerical32 st'.stateValue.bias.value| ≤
          VB + (1 / 100) * (u + 1 / 500) + 1 / 20000 := hBk.2.2.2.2.2.2.2.2.1
         linarith only [h1],
      by rw [hBk.2.2.1]; exact hVTLo, by rw [hBk.2.2.1]; exact hVTHi,
      hBk.2.2.2.2.2.2.2.1, fun a => by rw [hBk.2.2.2.1]; exact hQTZ' a, ?_, ?_,
      by rw [hBk.2.2.2.1]; exact hQTB0', by rw [hBk.2.2.2.1]; exact hQTB1'⟩
    · have h1 : |numerical32 (st'.actionValues.get _).bias.value - s * u| ≤
          dQ + (1 / 100) * (1 / 25000 + VB) + 1 / 20000 := hBk.2.2.2.2.2.2.2.2.2.2
      rw [hActEq] at h1; linarith only [h1]
    · have hNE := hBk.2.2.2.2.2.2.2.2.2.1 a1 (by rw [hActEq]; exact hNe)
      change |numerical32 (st'.actionValues.get a1).bias.value| ≤ _
      rw [hNE]; exact hQB1'
  have hALE0 : afterLearn.queries.entries.get ⟨0, by decide⟩ = ⟨z0, a0⟩ :=
    (congrArg (fun qs => qs.entries.get ⟨0, by decide⟩) hALQ).trans
      ((hPush.2.2.2.2 ⟨0, by decide⟩ (by rw [hP1.pop]; decide)).trans hP1.e0)
  have hALE1 : afterLearn.queries.entries.get ⟨1, by decide⟩ = ⟨z0, a0⟩ :=
    (congrArg (fun qs => qs.entries.get ⟨1, by decide⟩) hALQ).trans
      ((congrArg (fun idx => (p1.queries.push probeCfg.plannerConfig.queryCapacityPos
        ⟨z0, a0⟩).entries.get idx) (Fin.ext hP1.pop)).symm.trans hPush.2.2.2.1)
  have h1 := hBkStep afterLearn 0 (u + 1 / 2000) (1 / 3000) (by linarith only [huHi]) (by norm_num)
    ((congrArg QuerySet.populatedCount hALQ).trans (hPush.1.trans (by rw [hP1.pop])))
    ((congrArg (fun qs => qs.writeCursor.val) hALQ).trans
      (hPush.2.1.trans (by rw [hP1.pop]; decide)))
    ((congrArg (fun qs => qs.readCursor.val) hALQ).trans
      ((congrArg Fin.val hPush.2.2.1).trans hP1.rc))
    hALE0 hALE1 hLTr0 hLTr0B hLTr1 hLOpt hVZW hVTZ hVB hVTBLo hVTBHi
    hQZW hQTZ hQB0 hQB1 hQTB0 hQTB1
  have h2 := hBkStep _ 1 ((101 / 100) * u + 6 / 10000) ((1 / 100) * u + 5 / 10000)
    (by linarith only [huHi]) (by linarith only [huHi]) h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1
    h1.2.2.2.2.1 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2.1
    h1.2.2.2.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2.2.2.1
    (by linarith only [h1.2.2.2.2.2.2.2.2.2.2.2.1])
    h1.2.2.2.2.2.2.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by linarith only [h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h3 := hBkStep _ 0 ((102 / 100) * u + 7 / 10000) ((21 / 1000) * u + 6 / 10000)
    (by linarith only [huHi]) (by linarith only [huHi]) h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1
    h2.2.2.2.2.1 h2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.1
    h2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.1
    (by linarith only [h2.2.2.2.2.2.2.2.2.2.2.2.1])
    h2.2.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by linarith only [h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, huLo])
    h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    h2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h4 := hBkStep _ 1 ((103 / 100) * u + 8 / 10000) ((32 / 1000) * u + 7 / 10000)
    (by linarith only [huHi]) (by linarith only [huHi]) h3.1 h3.2.1 h3.2.2.1 h3.2.2.2.1
    h3.2.2.2.2.1 h3.2.2.2.2.2.1 h3.2.2.2.2.2.2.1 h3.2.2.2.2.2.2.2.1 h3.2.2.2.2.2.2.2.2.1
    h3.2.2.2.2.2.2.2.2.2.1 h3.2.2.2.2.2.2.2.2.2.2.1
    (by linarith only [h3.2.2.2.2.2.2.2.2.2.2.2.1])
    h3.2.2.2.2.2.2.2.2.2.2.2.2.1 h3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by linarith only [h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, huLo])
    h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    h3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [hLap, runSmdpBackups_4_eq afterLearn (v2OptionPolicy probeCfg mask1) hPopAL]
  exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1,
    h4.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.2.1,
    by dsimp only [u] at *; linarith only [h4.2.2.2.2.2.2.2.2.2.2.2.1],
    h4.2.2.2.2.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by dsimp only [u] at *; linarith only [h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, huLo],
    h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end AcornVerif.V2.AgentV2PerceivingFrame2PlanPrefix
