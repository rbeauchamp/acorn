module

public import AcornVerif.V2.AgentV2SensitivityColdAfterLearn

@[expose] public section

namespace AcornVerif.V2.AgentV2SensitivityColdSteps

open Acorn Acorn.Poly Acorn.Wire
open Acorn.V2.Agent Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2Sensitivity
open AcornVerif.V2.AgentV2SensitivityColdFloat AcornVerif.V2.AgentV2SensitivityColdCtrl
open AcornVerif.V2.AgentV2SensitivityColdPlan AcornVerif.V2.AgentV2SensitivityColdAfterLearn

private theorem runSmdpBackups_fst_congr {cfg : PlannerConfig} {n1 n2 : Nat}
    {s1 s2 : SmdpPlannerState cfg} {p1 p2 : OptionPolicyFn cfg.model}
    (hn : n1 = n2) (hs : s1 = s2) (hp : p1 = p2) :
    (runSmdpBackups n1 s1 p1).1 = (runSmdpBackups n2 s2 p2).1 := by
  subst hn; subst hs; subst hp; rfl

private theorem prevStep_proj_of_eq {cfg : AgentConfig} {op : Option (PrevStep cfg)}
    {rtuF : Vector Acorn.DiagonalRtu.Finite32 cfg.rtuFeatureDim}
    {lat : LatentVec cfg.latentDim} {act : Fin cfg.maxActions.word.toNat}
    {beh tgt : UnitProb} {optT : Vector UnitProb cfg.optionCount}
    (hEq : op = some ⟨rtuF, lat, act, beh, tgt, optT⟩) :
    ∃ prev : PrevStep cfg, op = some prev ∧
      prev.latent = lat ∧ prev.action = act ∧ prev.behaviorProb = beh ∧
      prev.targetProb = tgt ∧ prev.optionTargetProbs = optT :=
  ⟨⟨rtuF, lat, act, beh, tgt, optT⟩, hEq, rfl, rfl, rfl, rfl, rfl⟩

private theorem coldStart_seeded_planInv (w : WireInterface) (sgn : ℚ)
    (pInit : SmdpPlannerState (AgentConfig.forWire w).plannerConfig)
    (hInitPl : pInit = SmdpPlannerState.initial (AgentConfig.forWire w).plannerConfig)
    (zLat : LatentVec (AgentConfig.forWire w).latentDim)
    (act : Fin (AgentConfig.forWire w).maxActions.word.toNat)
    (tr : OptionTrack) (hTr : tr.Valid (AgentConfig.forWire w).optionCount)
    (hLat : zLat = Vector.replicate 16 zeroLatent)
    (hAct : act = ⟨0, w.iface.maxActions.positive⟩) :
    let seeded : SmdpPlannerState (AgentConfig.forWire w).plannerConfig :=
      { pInit with
        queries := pInit.queries.push (AgentConfig.forWire w).queryCapacityPos ⟨zLat, act⟩
        track := tr
        trackValid := hTr }
    ColdStartPlanInv w sgn 0 0 0 0 0 0 0 seeded ∧
      0 < seeded.queries.populatedCount ∧
      seeded.totalBackups = 0 := by
  intro seeded
  have hZ0 : (0 : ℚ) ≤ sgn * 0 ∧ sgn * 0 ≤ 0 := by rw [mul_zero]; exact ⟨le_refl 0, le_refl 0⟩
  have hInitTr : pInit.transitions.get ⟨0, w.iface.maxActions.positive⟩ =
      TransitionSlice.initial 16 := by
    rw [hInitPl]; unfold SmdpPlannerState.initial; dsimp only
    exact Vector.getElem_replicate w.iface.maxActions.positive
  have hInitOpt : ∀ o : Fin 4,
      (pInit.smdpOptions.get o).slices.get ⟨0, w.iface.maxActions.positive⟩ =
        SmdpOptionSlice.initial 16 := fun o => by
    have h1 : pInit.smdpOptions.get o =
        SmdpOptionModel.initial 16 w.iface.maxActions.word.toNat defaultPlannerGamma := by
      rw [hInitPl]; unfold SmdpPlannerState.initial; dsimp only
      exact Vector.getElem_replicate o.isLt
    rw [h1]; unfold SmdpOptionModel.initial; dsimp only
    exact Vector.getElem_replicate w.iface.maxActions.positive
  have hTr0B : numerical32 (seeded.transitions.get
      ⟨0, w.iface.maxActions.positive⟩).rewardBias.value = 0 := by
    change numerical32 ((pInit.transitions.get
      ⟨0, w.iface.maxActions.positive⟩).rewardBias.value) = 0
    rw [hInitTr, (TransitionSlice.initial_bias_eq 16).2]; exact binary32_zero_numerical
  have hOpt0B : ∀ o : Fin 4,
      numerical32 ((seeded.smdpOptions.get o).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value = 0 ∧
      numerical32 ((seeded.smdpOptions.get o).slices.get
        ⟨0, w.iface.maxActions.positive⟩).biasTrace.value = 0 := fun o => by
    change numerical32 (((pInit.smdpOptions.get o).slices.get
        ⟨0, w.iface.maxActions.positive⟩).rewardBias.value) = 0 ∧
      numerical32 (((pInit.smdpOptions.get o).slices.get
        ⟨0, w.iface.maxActions.positive⟩).biasTrace.value) = 0
    rw [hInitOpt o]
    exact ⟨binary32_zero_numerical, binary32_zero_numerical⟩
  have hInv : ColdStartPlanInv w sgn 0 0 0 0 0 0 0 seeded := by
    refine ⟨hTr0B.symm ▸ hZ0,
      fun o => ⟨(hOpt0B o).1.symm ▸ hZ0.1, (hOpt0B o).1.symm ▸ hZ0.2,
        (hOpt0B o).2.symm ▸ le_refl 0, (hOpt0B o).2.symm ▸ le_refl 0⟩,
      fun j => by
        change numerical32 ((pInit.transitions.get
          ⟨0, w.iface.maxActions.positive⟩).bias.get j).value = 0
        have hB : (pInit.transitions.get ⟨0, w.iface.maxActions.positive⟩).bias =
            Vector.replicate 16 zeroWeight := by
          rw [hInitTr]; exact (TransitionSlice.initial_bias_eq 16).1
        have hBj := (congrArg (fun v => v.get j) hB).trans
          (AgentV2SensitivityFloat.vec_get_replicate _ j)
        exact (congrArg (fun x : ModelWeight => numerical32 x.value) hBj).trans
          binary32_zero_numerical,
      fun o j => by
        change numerical32 (((pInit.smdpOptions.get o).slices.get
          ⟨0, w.iface.maxActions.positive⟩).outcomeBias.get j).value = 0
        have hOB : ((pInit.smdpOptions.get o).slices.get
            ⟨0, w.iface.maxActions.positive⟩).outcomeBias = Vector.replicate 16 zeroWeight := by
          rw [hInitOpt o]; rfl
        have hOBj := (congrArg (fun v => v.get j) hOB).trans
          (AgentV2SensitivityFloat.vec_get_replicate zeroWeight j)
        exact (congrArg (fun x : ModelWeight => numerical32 x.value) hOBj).trans
          binary32_zero_numerical,
      by
        change 0 ≤ numerical32 pInit.stateValueTrace.bias.value ∧
          numerical32 pInit.stateValueTrace.bias.value ≤ 0
        have hT0 : pInit.stateValueTrace.bias = zeroTrace := by rw [hInitPl]; rfl
        have hTN := (congrArg (fun x : ModelTrace => numerical32 x.value) hT0).trans
          binary32_zero_numerical
        exact hTN.symm ▸ ⟨le_refl 0, le_refl 0⟩,
      by
        change 0 ≤ sgn * numerical32 pInit.stateValue.bias.value ∧
          sgn * numerical32 pInit.stateValue.bias.value ≤ 0
        have hS0 : pInit.stateValue.bias = zeroWeight := by
          rw [hInitPl]; exact LinearHead.initial_bias 16
        have hSN := (congrArg (fun x : ModelWeight => numerical32 x.value) hS0).trans
          binary32_zero_numerical
        exact hSN.symm ▸ hZ0,
      fun o => by
        have hO : pInit.optionValues.get o = LinearHead.initial 16 := by
          rw [hInitPl]; unfold SmdpPlannerState.initial; dsimp only
          exact Vector.getElem_replicate o.isLt
        have hOB0 : (pInit.optionValues.get o).bias = zeroWeight := by
          rw [hO]; exact LinearHead.initial_bias 16
        have hON := (congrArg (fun x : ModelWeight => numerical32 x.value) hOB0).trans
          binary32_zero_numerical
        change 0 ≤ sgn * numerical32 (pInit.optionValues.get o).bias.value ∧
          sgn * numerical32 (pInit.optionValues.get o).bias.value ≤ 0
        exact hON.symm ▸ hZ0,
      fun a _ => by
        change pInit.actionValues.get a = LinearHead.initial 16 ∧
          pInit.actionValueTraces.get a = LinearTrace.zero 16
        rw [hInitPl]; unfold SmdpPlannerState.initial; dsimp only
        exact ⟨Vector.getElem_replicate a.isLt, Vector.getElem_replicate a.isLt⟩, ?_⟩
    change (pInit.queries.push (AgentConfig.forWire w).queryCapacityPos _).PopulatedSatisfies _
    rw [hInitPl]; unfold SmdpPlannerState.initial; dsimp only
    exact QuerySet.push_populatedSatisfies _ (AgentConfig.forWire w).queryCapacityPos _ _
      (QuerySet.initial_populatedSatisfies _ _ _) ⟨hLat, hAct⟩
  have hP0 : 0 < seeded.queries.populatedCount :=
    QuerySet.push_populatedCount_pos _ (AgentConfig.forWire w).queryCapacityPos _
  have hTB0 : seeded.totalBackups = 0 := by
    change pInit.totalBackups = 0; rw [hInitPl]; rfl
  exact ⟨hInv, hP0, hTB0⟩

private theorem coldStart_zero_backups4 (w : WireInterface) (sgn : ℚ)
    (hSgn : sgn = 1 ∨ sgn = -1)
    (p : SmdpPlannerState (AgentConfig.forWire w).plannerConfig)
    (hInv : ColdStartPlanInv w sgn 0 0 0 0 0 0 0 p)
    (hP0 : 0 < p.queries.populatedCount) (hTB0 : p.totalBackups = 0) :
    let out := (runSmdpBackups 4 p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)).1
    ColdStartPlanInv w sgn 0 0 0 0 0 0 0 out ∧
      0 < out.queries.populatedCount ∧
      out.totalBackups = 4 := by
  intro out
  set b1 := smdpDynaBackupStep p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
  set b2 := smdpDynaBackupStep b1 (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
  set b3 := smdpDynaBackupStep b2 (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
  set b4 := smdpDynaBackupStep b3 (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
  have h1 := smdpDynaBackupStep_coldStart_zero w sgn p hInv hP0 hSgn
  have hP1 : 0 < b1.queries.populatedCount := h1.2.1.symm ▸ hP0
  have h2 := smdpDynaBackupStep_coldStart_zero w sgn b1 h1.1 hP1 hSgn
  have hP2 : 0 < b2.queries.populatedCount := h2.2.1.symm ▸ hP1
  have h3 := smdpDynaBackupStep_coldStart_zero w sgn b2 h2.1 hP2 hSgn
  have hP3 : 0 < b3.queries.populatedCount := h3.2.1.symm ▸ hP2
  have h4 := smdpDynaBackupStep_coldStart_zero w sgn b3 h3.1 hP3 hSgn
  have hP4 : 0 < b4.queries.populatedCount := h4.2.1.symm ▸ hP3
  have hEq : out = b4 :=
    runSmdpBackups4_eq p (v2OptionPolicy (AgentConfig.forWire w) maskOnly0) hP0 hP1 hP2 hP3
  have hTB4 : b4.totalBackups = 4 := by
    rw [h4.2.2.2, h3.2.2.2, h2.2.2.2, h1.2.2.2, hTB0]; decide
  exact ⟨hEq.symm ▸ h4.1, hEq.symm ▸ hP4, hEq.symm ▸ hTB4⟩

private theorem coldStart_step1_backups4 (w : WireInterface) (sgn : ℚ)
    (hSgn : sgn = 1 ∨ sgn = -1)
    (after : SmdpPlannerState (AgentConfig.forWire w).plannerConfig)
    (hInv : ColdStartPlanInv w sgn (1 / 128) (1 / 8) (1 / 256) (1 / 8) 0 1 3 after)
    (hP0 : 0 < after.queries.populatedCount) (hTB0 : after.totalBackups = 4) :
    let out := (runSmdpBackups 4 after (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)).1
    ColdStartPlanInv w sgn (1 / 128) (1 / 8) (1 / 256) (1 / 4) (1 / 65536) 1 3 out ∧
      0 < out.queries.populatedCount := by
  intro out
  set b1 := smdpDynaBackupStep after (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
  set b2 := smdpDynaBackupStep b1 (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
  set b3 := smdpDynaBackupStep b2 (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
  set b4 := smdpDynaBackupStep b3 (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
  have h1 := smdpDynaBackupStep_coldStart_signed w sgn hSgn (1 / 8) (1 / 8) 3
    (by norm_num) (by norm_num) (by norm_num) after hInv hP0
  have hP1 : 0 < b1.queries.populatedCount := h1.2.2.2.1.symm ▸ hP0
  have h2 := smdpDynaBackupStep_coldStart_signed w sgn hSgn (1 / 8) (1 / 8 + 1 / 128) 3
    (by norm_num) (by norm_num) (by norm_num) b1 h1.1 hP1
  have hP2 : 0 < b2.queries.populatedCount := h2.2.2.2.1.symm ▸ hP1
  have h3 := smdpDynaBackupStep_coldStart_signed w sgn hSgn (1 / 8) (1 / 8 + 1 / 128 + 1 / 128) 3
    (by norm_num) (by norm_num) (by norm_num) b2 h2.1 hP2
  have hP3 : 0 < b3.queries.populatedCount := h3.2.2.2.1.symm ▸ hP2
  have h4 := smdpDynaBackupStep_coldStart_signed w sgn hSgn (1 / 8)
    (1 / 8 + 1 / 128 + 1 / 128 + 1 / 128) 3 (by norm_num) (by norm_num) (by norm_num) b3 h3.1 hP3
  have hP4 : 0 < b4.queries.populatedCount := h4.2.2.2.1.symm ▸ hP3
  have hTB1 : b1.totalBackups = 5 := by rw [h1.2.2.2.2.2, hTB0]; decide
  have hTB2 : b2.totalBackups = 6 := by rw [h2.2.2.2.2.2, hTB1]; decide
  have hTB3 : b3.totalBackups = 7 := by rw [h3.2.2.2.2.2, hTB2]; decide
  have hAllOpt : ∀ o : Fin 4,
      (1 / 65536 : ℚ) ≤ sgn * numerical32 (b4.optionValues.get o).bias.value ∧
      sgn * numerical32 (b4.optionValues.get o).bias.value ≤ 1 := by
    intro o
    refine ⟨?_, (h4.1.2.2.2.2.2.2.1 o).2⟩
    have hHit0 : (⟨after.totalBackups.toNat % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) =
        ⟨0, by omega⟩ := by
      apply Fin.ext; change after.totalBackups.toNat % 4 = 0; rw [hTB0]; decide
    have hHit1 : (⟨b1.totalBackups.toNat % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) =
        ⟨1, by omega⟩ := by apply Fin.ext; change b1.totalBackups.toNat % 4 = 1; rw [hTB1]; decide
    have hHit2 : (⟨b2.totalBackups.toNat % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) =
        ⟨2, by omega⟩ := by apply Fin.ext; change b2.totalBackups.toNat % 4 = 2; rw [hTB2]; decide
    have hHit3 : (⟨b3.totalBackups.toNat % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) =
        ⟨3, by omega⟩ := by apply Fin.ext; change b3.totalBackups.toNat % 4 = 3; rw [hTB3]; decide
    have hNe03 : (⟨0, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by decide
    have hNe02 : (⟨0, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
    have hNe01 : (⟨0, by decide⟩ : Fin 4) ≠ ⟨1, by decide⟩ := by decide
    have hNe13 : (⟨1, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by decide
    have hNe12 : (⟨1, by decide⟩ : Fin 4) ≠ ⟨2, by decide⟩ := by decide
    have hNe23 : (⟨2, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by decide
    match o with
    | ⟨0, _⟩ =>
      rw [h4.2.2.1 ⟨0, by decide⟩ (by rw [hHit3]; exact hNe03),
        h3.2.2.1 ⟨0, by decide⟩ (by rw [hHit2]; exact hNe02),
        h2.2.2.1 ⟨0, by decide⟩ (by rw [hHit1]; exact hNe01), ← hHit0]
      exact h1.2.1
    | ⟨1, _⟩ =>
      rw [h4.2.2.1 ⟨1, by decide⟩ (by rw [hHit3]; exact hNe13),
        h3.2.2.1 ⟨1, by decide⟩ (by rw [hHit2]; exact hNe12), ← hHit1]
      exact h2.2.1
    | ⟨2, _⟩ =>
      rw [h4.2.2.1 ⟨2, by decide⟩ (by rw [hHit3]; exact hNe23), ← hHit2]
      exact h3.2.1
    | ⟨3, _⟩ => rw [← hHit3]; exact h4.2.1
  have hB4Inv : ColdStartPlanInv w sgn (1 / 128) (1 / 8) (1 / 256) (1 / 4) (1 / 65536) 1 3 b4 :=
    ⟨h4.1.1, h4.1.2.1, h4.1.2.2.1, h4.1.2.2.2.1, h4.1.2.2.2.2.1,
     ⟨h4.1.2.2.2.2.2.1.1, le_trans h4.1.2.2.2.2.2.1.2 (by norm_num)⟩,
     hAllOpt, h4.1.2.2.2.2.2.2.2.1, h4.1.2.2.2.2.2.2.2.2⟩
  have hEq : out = b4 :=
    runSmdpBackups4_eq after (v2OptionPolicy (AgentConfig.forWire w) maskOnly0) hP0 hP1 hP2 hP3
  exact ⟨hEq.symm ▸ hB4Inv, hEq.symm ▸ hP4⟩

private theorem coldStart_step2_backups4 (w : WireInterface) (sgn : ℚ)
    (hSgn : sgn = 1 ∨ sgn = -1)
    (after : SmdpPlannerState (AgentConfig.forWire w).plannerConfig)
    (hInv : ColdStartPlanInv w sgn (1 / 128) (1 / 4) (1 / 256) (3 / 8) 0 1 4 after)
    (hOptLo : ∀ o : Fin 4,
      (1 / 65536 : ℚ) ≤ sgn * numerical32 (after.optionValues.get o).bias.value)
    (hP0 : 0 < after.queries.populatedCount) :
    let out := (runSmdpBackups 4 after (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)).1
    (∀ o : Fin 4,
      (1 / 65536 : ℚ) ≤ sgn * numerical32 (out.optionValues.get o).bias.value ∧
      sgn * numerical32 (out.optionValues.get o).bias.value ≤ 1) ∧
    (∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
      out.actionValues.get a = LinearHead.initial 16) := by
  intro out
  have hStepPres : ∀ (st : SmdpPlannerState (AgentConfig.forWire w).plannerConfig) (vH : ℚ),
      1 / 256 ≤ vH → vH ≤ 1 / 2 →
      ColdStartPlanInv w sgn (1 / 128) (1 / 4) (1 / 256) vH 0 1 4 st →
      (∀ o : Fin 4, (1 / 65536 : ℚ) ≤ sgn * numerical32 (st.optionValues.get o).bias.value) →
      0 < st.queries.populatedCount →
      let nx := smdpDynaBackupStep st (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
      ColdStartPlanInv w sgn (1 / 128) (1 / 4) (1 / 256) (vH + 1 / 128) 0 1 4 nx ∧
        (∀ o : Fin 4, (1 / 65536 : ℚ) ≤ sgn * numerical32 (nx.optionValues.get o).bias.value) ∧
        0 < nx.queries.populatedCount := by
    intro st vH hvL hvH hI hO hP nx
    have hS := smdpDynaBackupStep_coldStart_signed w sgn hSgn (1 / 4) vH 4
      (le_refl _) hvL hvH st hI hP
    refine ⟨hS.1, fun o => ?_, hS.2.2.2.1.symm ▸ hP⟩
    by_cases hEq : o = ⟨st.totalBackups.toNat % 4, Nat.mod_lt _ (by omega)⟩
    · rw [hEq]; exact hS.2.1
    · rw [hS.2.2.1 o hEq]; exact hO o
  set b1 := smdpDynaBackupStep after (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
  set b2 := smdpDynaBackupStep b1 (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
  set b3 := smdpDynaBackupStep b2 (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
  set b4 := smdpDynaBackupStep b3 (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
  have h1 := hStepPres after (3 / 8) (by norm_num) (by norm_num) hInv hOptLo hP0
  have h2 := hStepPres b1 (3 / 8 + 1 / 128) (by norm_num) (by norm_num) h1.1 h1.2.1 h1.2.2
  have h3 := hStepPres b2 (3 / 8 + 1 / 128 + 1 / 128) (by norm_num) (by norm_num)
    h2.1 h2.2.1 h2.2.2
  have h4 := hStepPres b3 (3 / 8 + 1 / 128 + 1 / 128 + 1 / 128) (by norm_num) (by norm_num)
    h3.1 h3.2.1 h3.2.2
  have hEq : out = b4 :=
    runSmdpBackups4_eq after (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)
      hP0 h1.2.2 h2.2.2 h3.2.2
  refine ⟨fun o => ?_, fun a ha => ?_⟩
  · rw [hEq]; exact ⟨h4.2.1 o, (h4.1.2.2.2.2.2.2.1 o).2⟩
  · rw [hEq]; exact (h4.1.2.2.2.2.2.2.2.1 a ha).1

private theorem coldStart_step0_of_state (w : WireInterface) (seed : UInt64) (sgn : ℚ)
    (hSgn : sgn = 1 ∨ sgn = -1) (signals : Vector Binary32 w.iface.signalCount)
    (sInit : WireState w)
    (hInitRtu : RtuZeroHidden sInit.rtuState)
    (hInitTrk : TrunkZeroBias sInit.trunk)
    (hInitCtrl : ColdStartCtrlInv w sInit.control)
    (hInitPrev : sInit.prevStep = none)
    (hInitRng : sInit.controlRng.val = Rng.Xoshiro256.seed (seed ^^^ controlRngSeedSalt))
    (hInitTrack : sInit.planner.track = .idle)
    (hInitPl : sInit.planner = SmdpPlannerState.initial (AgentConfig.forWire w).plannerConfig) :
    let p0 : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, Binary32.zero, signals⟩
    let s0 := (v2WireStep w sInit p0).2
    RtuZeroHidden s0.rtuState ∧
      TrunkZeroBias s0.trunk ∧
      ColdStartCtrlInv w s0.control ∧
      ColdStartPlanInv w sgn 0 0 0 0 0 0 0 s0.planner ∧
      0 < s0.planner.queries.populatedCount ∧
      s0.planner.totalBackups = 4 ∧
      s0.planner.track.isIdle = false ∧
      s0.controlRng.val = advanceRngSingleton w.iface.maxActions
        (Rng.Xoshiro256.seed (seed ^^^ controlRngSeedSalt)) ∧
      ∃ prev : PrevStep (AgentConfig.forWire w),
        s0.prevStep = some prev ∧
        prev.latent = Vector.replicate 16 zeroLatent ∧
        prev.action = ⟨0, w.iface.maxActions.positive⟩ ∧
        prev.behaviorProb = oneUnit ∧
        prev.targetProb = oneUnit ∧
        ∀ opt : Fin 4, prev.optionTargetProbs.get opt = oneUnit := by
  intro p0 s0
  have hFwd := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    (AgentConfig.forWire w) rfl sInit hInitRtu hInitTrk
    (emptyObs w.iface.maxTokens w.iface.maxScalars) rfl
  dsimp only at hFwd
  have hProj := v2WireStep_uniform_projection w sInit p0
  dsimp only at hProj
  set bv0 := (blendActionValuesCosted
    (sInit.control.predictAllCosted
      (encodeAndForwardCosted (AgentConfig.forWire w) sInit p0.obs).val.controlFeats).val
    (plannerActionValuesCosted (AgentConfig.forWire w) sInit.planner
      (encodeAndForwardCosted (AgentConfig.forWire w) sInit p0.obs).val.zLatent).val
    (defaultActionBonusCosted (AgentConfig.forWire w) sInit.planner
      (encodeAndForwardCosted (AgentConfig.forWire w) sInit p0.obs).val.zLatent
      p0.available).val).val
  have hSel0 := selectMaskedAction_maskOnly0 bv0 sInit.controlRng.val
  dsimp only at hSel0
  have hTgt0 := sarsaTargetProb_maskOnly0
    (sInit.control.predictAllCosted
      (encodeAndForwardCosted (AgentConfig.forWire w) sInit p0.obs).val.controlFeats).val
  have hStepRaw : s0 = (step (AgentConfig.forWire w) sInit p0.obs p0.reward p0.available
      p0.signals).2.1 := by
    dsimp only [s0]; rw [v2WireStep_eq_step]
  have hRtu0 : RtuZeroHidden s0.rtuState := by
    have hEq := (congrArg State.rtuState hStepRaw).trans
      (step_rtuState_eq (AgentConfig.forWire w) sInit p0.obs p0.reward p0.available p0.signals)
    exact hEq.symm ▸ hFwd.2.2
  have hTrk0 : TrunkZeroBias s0.trunk := by
    change TrunkZeroBias (v2WireStep w sInit p0).2.trunk
    rw [hProj.2.2.2.2.2.2.2 hInitPrev]; exact hInitTrk
  have hSelAct : (Acorn.RealSwiftTd.selectMaskedAction bv0 p0.available
      sInit.control.epsilon (AgentConfig.forWire w).sarsaCfg.targetEpsilon
      sInit.controlRng.val).1.action = ⟨0, (AgentConfig.forWire w).maxActions.positive⟩ := by
    rw [hInitCtrl.1]; exact hSel0.1
  have hSelBeh : (Acorn.RealSwiftTd.selectMaskedAction bv0 p0.available
      sInit.control.epsilon (AgentConfig.forWire w).sarsaCfg.targetEpsilon
      sInit.controlRng.val).1.behaviorProb = oneUnit := by
    rw [hInitCtrl.1]; exact hSel0.2.1
  have hSelTgt : (sarsaTargetProbRawCosted (sInit.control.predictAllCosted
      (encodeAndForwardCosted (AgentConfig.forWire w) sInit p0.obs).val.controlFeats).val
      p0.available (AgentConfig.forWire w).sarsaCfg.targetEpsilon
      (Acorn.RealSwiftTd.selectMaskedAction bv0 p0.available
        sInit.control.epsilon (AgentConfig.forWire w).sarsaCfg.targetEpsilon
        sInit.controlRng.val).1.action).val = oneUnit :=
    (congrArg (fun a => (sarsaTargetProbRawCosted (sInit.control.predictAllCosted
      (encodeAndForwardCosted (AgentConfig.forWire w) sInit p0.obs).val.controlFeats).val
      p0.available (AgentConfig.forWire w).sarsaCfg.targetEpsilon a).val) hSelAct).trans hTgt0
  have hCtrl0 : ColdStartCtrlInv w s0.control := by
    have hInpEq : (Acorn.RealSwiftTd.ControlStepInput.mk
        (encodeAndForwardCosted (AgentConfig.forWire w) sInit p0.obs).val.controlFeats
        p0.available
        (Acorn.RealSwiftTd.selectMaskedAction bv0 p0.available
          sInit.control.epsilon (AgentConfig.forWire w).sarsaCfg.targetEpsilon
          sInit.controlRng.val).1.action
        p0.reward
        (AgentConfig.forWire w).sarsaCfg.td.gamma.value
        (sarsaTargetProbRawCosted (sInit.control.predictAllCosted
          (encodeAndForwardCosted (AgentConfig.forWire w) sInit p0.obs).val.controlFeats).val
          p0.available (AgentConfig.forWire w).sarsaCfg.targetEpsilon
          (Acorn.RealSwiftTd.selectMaskedAction bv0 p0.available
            sInit.control.epsilon (AgentConfig.forWire w).sarsaCfg.targetEpsilon
            sInit.controlRng.val).1.action).val.value
        (Acorn.RealSwiftTd.selectMaskedAction bv0 p0.available
          sInit.control.epsilon (AgentConfig.forWire w).sarsaCfg.targetEpsilon
          sInit.controlRng.val).1.behaviorProb.value :
        Acorn.RealSwiftTd.ControlStepInput (AgentConfig.forWire w).controlDim
          (AgentConfig.forWire w).maxActions) =
      ⟨zeroBiasFeatures (AgentConfig.forWire w), maskOnly0,
        ⟨0, (AgentConfig.forWire w).maxActions.positive⟩, Binary32.zero,
        (AgentConfig.forWire w).sarsaCfg.td.gamma.value, oneUnit.value, oneUnit.value⟩ :=
      controlStepInput_mk_eq hFwd.2.1 hSelAct (congrArg Bounded32.value hSelTgt)
        (congrArg Bounded32.value hSelBeh)
    change ColdStartCtrlInv w (v2WireStep w sInit p0).2.control
    rw [hProj.2.2.2.1, hInpEq]
    exact coldStartCtrlInv_step_maskOnly0 w sInit.control hInitCtrl Binary32.zero (by decide)
      (by rw [binary32_zero_numerical, abs_zero]; norm_num)
  have hRng0 : s0.controlRng.val = advanceRngSingleton w.iface.maxActions
      (Rng.Xoshiro256.seed (seed ^^^ controlRngSeedSalt)) := by
    have h2 : (Acorn.RealSwiftTd.selectMaskedAction bv0 p0.available
        sInit.control.epsilon (AgentConfig.forWire w).sarsaCfg.targetEpsilon
        sInit.controlRng.val).2 =
        advanceRngSingleton w.iface.maxActions sInit.controlRng.val := by
      rw [hInitCtrl.1]; exact hSel0.2.2.2
    exact hProj.2.2.2.2.1.trans (h2.trans (congrArg (advanceRngSingleton w.iface.maxActions)
      hInitRng))
  have hTr0Eq : s0.planner.track =
      advanceTrack sInit.planner.track (v2OptionTermProbs (AgentConfig.forWire w))
        (defaultTrackEventCosted (AgentConfig.forWire w) sInit.planner
          (Vector.replicate 16 zeroLatent)).val := by
    have hEq := (congrArg (fun st => st.planner.track) hStepRaw).trans
      (step_planner_track (AgentConfig.forWire w) sInit p0.obs p0.reward p0.available p0.signals)
    have hZL : (encodeAndForwardCosted (AgentConfig.forWire w) sInit p0.obs).val.zLatent =
        Vector.replicate 16 zeroLatent := hFwd.1
    exact hEq.trans (congrArg (fun z => advanceTrack sInit.planner.track
      (v2OptionTermProbs (AgentConfig.forWire w))
      (defaultTrackEventCosted (AgentConfig.forWire w) sInit.planner z).val) hZL)
  obtain ⟨opt0, hEv0⟩ := defaultTrackEvent_idle (AgentConfig.forWire w) sInit.planner
    (Vector.replicate 16 zeroLatent) (by change 0 < 4; omega) hInitTrack
  have hTr0Exec : s0.planner.track = .executing opt0.val := by
    rw [hTr0Eq, hEv0, hInitTrack]; rfl
  obtain ⟨tr, hTr, hPlNone⟩ := step_planner_none (AgentConfig.forWire w) sInit hInitPrev
    p0.obs p0.reward p0.available p0.signals
  dsimp only at hPlNone
  have hAct0 : (step (AgentConfig.forWire w) sInit p0.obs p0.reward p0.available p0.signals).1 =
      ⟨0, w.iface.maxActions.positive⟩ := by
    have h1 : (step (AgentConfig.forWire w) sInit p0.obs p0.reward p0.available p0.signals).1 =
        (v2WireStep w sInit p0).1 :=
      (congrArg Prod.fst (v2WireStep_eq_step w sInit p0)).symm
    exact h1.trans (hProj.2.2.1.trans hSelAct)
  have hSeed := coldStart_seeded_planInv w sgn sInit.planner hInitPl
    (encodeAndForwardCosted (AgentConfig.forWire w) sInit p0.obs).val.zLatent
    (step (AgentConfig.forWire w) sInit p0.obs p0.reward p0.available p0.signals).1
    tr hTr hFwd.1 hAct0
  dsimp only at hSeed
  have hB4 := coldStart_zero_backups4 w sgn hSgn _ hSeed.1 hSeed.2.1 hSeed.2.2
  dsimp only at hB4
  have hPlEq : s0.planner =
      (runSmdpBackups 4
        { sInit.planner with
          queries := sInit.planner.queries.push (AgentConfig.forWire w).queryCapacityPos
            ⟨(encodeAndForwardCosted (AgentConfig.forWire w) sInit p0.obs).val.zLatent,
              (step (AgentConfig.forWire w) sInit p0.obs p0.reward p0.available p0.signals).1⟩
          track := tr
          trackValid := hTr }
        (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)).1 := by
    rw [hStepRaw, hPlNone]
    exact runSmdpBackups_fst_congr (rfl : (AgentConfig.forWire w).planBudget = 4) rfl rfl
  obtain ⟨prev, hPrevEq, hPrevLat, hPrevAct, hPrevBeh, hPrevTgt, hPrevOpt⟩ :=
    prevStep_proj_of_eq hProj.2.2.2.2.2.1
  refine ⟨hRtu0, hTrk0, hCtrl0, hPlEq.symm ▸ hB4.1, hPlEq.symm ▸ hB4.2.1, hPlEq.symm ▸ hB4.2.2,
    by rw [hTr0Exec]; rfl, hRng0,
    prev, hPrevEq, hPrevLat.trans hFwd.1, hPrevAct.trans hSelAct, hPrevBeh.trans hSelBeh,
    hPrevTgt.trans hSelTgt, fun opt => ?_⟩
  rw [hPrevOpt]
  exact (congrArg (fun a => (v2OptionTargetProbs (AgentConfig.forWire w) p0.available a).get opt)
    hSelAct).trans (v2OptionTargetProbs_maskOnly0_all_one w opt)

private theorem coldStart_step0_inv (w : WireInterface) (seed : UInt64) (sgn : ℚ)
    (hSgn : sgn = 1 ∨ sgn = -1) (signals : Vector Binary32 w.iface.signalCount) :
    let p0 : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, Binary32.zero, signals⟩
    let s0 := (v2WireFactory.step w (v2WireFactory.init w seed) p0).2
    RtuZeroHidden s0.rtuState ∧
      TrunkZeroBias s0.trunk ∧
      ColdStartCtrlInv w s0.control ∧
      ColdStartPlanInv w sgn 0 0 0 0 0 0 0 s0.planner ∧
      0 < s0.planner.queries.populatedCount ∧
      s0.planner.totalBackups = 4 ∧
      s0.planner.track.isIdle = false ∧
      s0.controlRng.val = advanceRngSingleton w.iface.maxActions
        (Rng.Xoshiro256.seed (seed ^^^ controlRngSeedSalt)) ∧
      ∃ prev : PrevStep (AgentConfig.forWire w),
        s0.prevStep = some prev ∧
        prev.latent = Vector.replicate 16 zeroLatent ∧
        prev.action = ⟨0, w.iface.maxActions.positive⟩ ∧
        prev.behaviorProb = oneUnit ∧
        prev.targetProb = oneUnit ∧
        ∀ opt : Fin 4, prev.optionTargetProbs.get opt = oneUnit := by
  intro p0 s0
  have hStep : s0 = (v2WireStep w (State.initial (AgentConfig.forWire w) seed) p0).2 := by
    dsimp only [s0]; rw [v2WireFactory_step_eq, v2WireFactory_init_eq]
  rw [hStep]
  exact coldStart_step0_of_state w seed sgn hSgn signals
    (State.initial (AgentConfig.forWire w) seed)
    (State.initial_rtuZeroHidden (AgentConfig.forWire w) seed)
    (State.initial_trunkZeroBias (AgentConfig.forWire w) seed)
    (coldStartCtrlInv_initial w seed)
    (State.initial_prevStep (AgentConfig.forWire w) seed)
    (State.initial_controlRng (AgentConfig.forWire w) seed)
    (State.initial_optionTrack (AgentConfig.forWire w) seed)
    (State.initial_planner (AgentConfig.forWire w) seed)

private theorem coldStart_step1_of_state (w : WireInterface) (seed : UInt64) (sgn : ℚ)
    (hSgn : sgn = 1 ∨ sgn = -1) (signals : Vector Binary32 w.iface.signalCount)
    (s0 : WireState w)
    (hRtu0 : RtuZeroHidden s0.rtuState)
    (hTrk0 : TrunkZeroBias s0.trunk)
    (hCtrl0 : ColdStartCtrlInv w s0.control)
    (hPl0 : ColdStartPlanInv w sgn 0 0 0 0 0 0 0 s0.planner)
    (hTB0 : s0.planner.totalBackups = 4)
    (hNotIdle0 : s0.planner.track.isIdle = false)
    (hRng0 : s0.controlRng.val = advanceRngSingleton w.iface.maxActions
      (Rng.Xoshiro256.seed (seed ^^^ controlRngSeedSalt)))
    (prev0 : PrevStep (AgentConfig.forWire w))
    (hPrev0Eq : s0.prevStep = some prev0)
    (hPrev0Lat : prev0.latent = Vector.replicate 16 zeroLatent)
    (hPrev0Act : prev0.action = ⟨0, w.iface.maxActions.positive⟩)
    (hPrev0Beh : prev0.behaviorProb = oneUnit)
    (hPrev0Tgt : prev0.targetProb = oneUnit)
    (hPrev0Opt : ∀ opt : Fin 4, prev0.optionTargetProbs.get opt = oneUnit) :
    let rew32 : Binary32 := if sgn = 1 then Binary32.one else Binary32.one.negate
    let p1 : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, rew32, signals⟩
    let s1 := (v2WireStep w s0 p1).2
    RtuZeroHidden s1.rtuState ∧
      TrunkZeroBias s1.trunk ∧
      ColdStartCtrlInv w s1.control ∧
      ColdStartPlanInv w sgn (1 / 128) (1 / 8) (1 / 256) (1 / 4) (1 / 65536) 1 3 s1.planner ∧
      0 < s1.planner.queries.populatedCount ∧
      s1.planner.track = .idle ∧
      s1.controlRng.val = advanceRngSingleton w.iface.maxActions
        (advanceRngSingleton w.iface.maxActions
          (Rng.Xoshiro256.seed (seed ^^^ controlRngSeedSalt))) ∧
      ∃ prev : PrevStep (AgentConfig.forWire w),
        s1.prevStep = some prev ∧
        prev.latent = Vector.replicate 16 zeroLatent ∧
        prev.action = ⟨0, w.iface.maxActions.positive⟩ ∧
        prev.behaviorProb = oneUnit ∧
        prev.targetProb = oneUnit ∧
        ∀ opt : Fin 4, prev.optionTargetProbs.get opt = oneUnit := by
  intro rew32 p1 s1
  have hRewF : rew32.Finite := by dsimp only [rew32]; rcases hSgn with rfl | rfl <;> decide
  have hRewN : numerical32 rew32 = sgn := by
    dsimp only [rew32]; rcases hSgn with rfl | rfl
    · simp only [↓reduceIte]; exact binary32_one_numerical
    · simp only [show (-1 : ℚ) ≠ 1 by norm_num, ↓reduceIte]
      change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num
  have hRewB : |numerical32 rew32| ≤ 2 := by rw [hRewN]; rcases hSgn with rfl | rfl <;> norm_num
  have hFwd := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    (AgentConfig.forWire w) rfl s0 hRtu0 hTrk0 (emptyObs w.iface.maxTokens w.iface.maxScalars) rfl
  dsimp only at hFwd
  have hProj := v2WireStep_uniform_projection w s0 p1
  dsimp only at hProj
  set bv1 := (blendActionValuesCosted
    (s0.control.predictAllCosted
      (encodeAndForwardCosted (AgentConfig.forWire w) s0 p1.obs).val.controlFeats).val
    (plannerActionValuesCosted (AgentConfig.forWire w) s0.planner
      (encodeAndForwardCosted (AgentConfig.forWire w) s0 p1.obs).val.zLatent).val
    (defaultActionBonusCosted (AgentConfig.forWire w) s0.planner
      (encodeAndForwardCosted (AgentConfig.forWire w) s0 p1.obs).val.zLatent
      p1.available).val).val
  have hSel0 := selectMaskedAction_maskOnly0 bv1 s0.controlRng.val
  dsimp only at hSel0
  have hTgt0 := sarsaTargetProb_maskOnly0
    (s0.control.predictAllCosted
      (encodeAndForwardCosted (AgentConfig.forWire w) s0 p1.obs).val.controlFeats).val
  have hStepRaw : s1 = (step (AgentConfig.forWire w) s0 p1.obs p1.reward p1.available
      p1.signals).2.1 := by
    dsimp only [s1]; rw [v2WireStep_eq_step]
  have hRtu1 : RtuZeroHidden s1.rtuState := by
    have hEq := (congrArg State.rtuState hStepRaw).trans
      (step_rtuState_eq (AgentConfig.forWire w) s0 p1.obs p1.reward p1.available p1.signals)
    exact hEq.symm ▸ hFwd.2.2
  have hSelAct : (Acorn.RealSwiftTd.selectMaskedAction bv1 p1.available s0.control.epsilon
      (AgentConfig.forWire w).sarsaCfg.targetEpsilon s0.controlRng.val).1.action =
      ⟨0, (AgentConfig.forWire w).maxActions.positive⟩ := by rw [hCtrl0.1]; exact hSel0.1
  have hSelBeh : (Acorn.RealSwiftTd.selectMaskedAction bv1 p1.available s0.control.epsilon
      (AgentConfig.forWire w).sarsaCfg.targetEpsilon s0.controlRng.val).1.behaviorProb =
      oneUnit := by
    rw [hCtrl0.1]; exact hSel0.2.1
  have hSelTgt : (sarsaTargetProbRawCosted (s0.control.predictAllCosted
      (encodeAndForwardCosted (AgentConfig.forWire w) s0 p1.obs).val.controlFeats).val
      p1.available (AgentConfig.forWire w).sarsaCfg.targetEpsilon
      (Acorn.RealSwiftTd.selectMaskedAction bv1 p1.available s0.control.epsilon
        (AgentConfig.forWire w).sarsaCfg.targetEpsilon s0.controlRng.val).1.action).val =
      oneUnit :=
    (congrArg (fun a => (sarsaTargetProbRawCosted (s0.control.predictAllCosted
      (encodeAndForwardCosted (AgentConfig.forWire w) s0 p1.obs).val.controlFeats).val
      p1.available (AgentConfig.forWire w).sarsaCfg.targetEpsilon a).val) hSelAct).trans hTgt0
  have hCtrl1 : ColdStartCtrlInv w s1.control := by
    have hInpEq : (Acorn.RealSwiftTd.ControlStepInput.mk
        (encodeAndForwardCosted (AgentConfig.forWire w) s0 p1.obs).val.controlFeats
        p1.available
        (Acorn.RealSwiftTd.selectMaskedAction bv1 p1.available s0.control.epsilon
          (AgentConfig.forWire w).sarsaCfg.targetEpsilon s0.controlRng.val).1.action
        p1.reward
        (AgentConfig.forWire w).sarsaCfg.td.gamma.value
        (sarsaTargetProbRawCosted (s0.control.predictAllCosted
          (encodeAndForwardCosted (AgentConfig.forWire w) s0 p1.obs).val.controlFeats).val
          p1.available (AgentConfig.forWire w).sarsaCfg.targetEpsilon
          (Acorn.RealSwiftTd.selectMaskedAction bv1 p1.available s0.control.epsilon
            (AgentConfig.forWire w).sarsaCfg.targetEpsilon s0.controlRng.val).1.action).val.value
        (Acorn.RealSwiftTd.selectMaskedAction bv1 p1.available s0.control.epsilon
          (AgentConfig.forWire w).sarsaCfg.targetEpsilon s0.controlRng.val).1.behaviorProb.value :
        Acorn.RealSwiftTd.ControlStepInput (AgentConfig.forWire w).controlDim
          (AgentConfig.forWire w).maxActions) =
      ⟨zeroBiasFeatures (AgentConfig.forWire w), maskOnly0,
        ⟨0, (AgentConfig.forWire w).maxActions.positive⟩, rew32,
        (AgentConfig.forWire w).sarsaCfg.td.gamma.value, oneUnit.value, oneUnit.value⟩ :=
      controlStepInput_mk_eq hFwd.2.1 hSelAct (congrArg Bounded32.value hSelTgt)
        (congrArg Bounded32.value hSelBeh)
    change ColdStartCtrlInv w (v2WireStep w s0 p1).2.control
    rw [hProj.2.2.2.1, hInpEq]
    exact coldStartCtrlInv_step_maskOnly0 w s0.control hCtrl0 rew32 hRewF hRewB
  have hRng1 : s1.controlRng.val = advanceRngSingleton w.iface.maxActions
      (advanceRngSingleton w.iface.maxActions
        (Rng.Xoshiro256.seed (seed ^^^ controlRngSeedSalt))) := by
    have h2 : (Acorn.RealSwiftTd.selectMaskedAction bv1 p1.available s0.control.epsilon
        (AgentConfig.forWire w).sarsaCfg.targetEpsilon s0.controlRng.val).2 =
        advanceRngSingleton w.iface.maxActions s0.controlRng.val := by
      rw [hCtrl0.1]; exact hSel0.2.2.2
    exact hProj.2.2.2.2.1.trans (h2.trans (congrArg (advanceRngSingleton w.iface.maxActions) hRng0))
  have hSome := step_some_transitions (AgentConfig.forWire w) s0 prev0 hPrev0Eq
    p1.obs p1.reward p1.available p1.signals
  dsimp only at hSome
  rcases hSome with ⟨hTrunkEq, trEv, hPlSome⟩
  have hTrunk1 : TrunkZeroBias s1.trunk := by
    rw [hStepRaw, hTrunkEq]
    exact trunk_step_zeroBias_forWire w s0 prev0 _ hTrk0 (fun k => by
      rw [hPrev0Act]
      exact b32_zero_or_negZero _
        ((s0.control.heads.get ⟨0, (AgentConfig.forWire w).maxActions.positive⟩).slots.get
          ⟨k.val, by unfold AgentConfig.controlDim; omega⟩).weight.legal.1
        (hCtrl0.2.2 k).1) hPrev0Lat
  have hTr1Idle : s1.planner.track = .idle := by
    have hEq := (congrArg (fun st => st.planner.track) hStepRaw).trans
      (step_planner_track (AgentConfig.forWire w) s0 p1.obs p1.reward p1.available p1.signals)
    have hZL : (encodeAndForwardCosted (AgentConfig.forWire w) s0 p1.obs).val.zLatent =
        Vector.replicate 16 zeroLatent := hFwd.1
    have hEvTerm := defaultTrackEvent_not_idle (AgentConfig.forWire w) s0.planner
      (Vector.replicate 16 zeroLatent) (by change 0 < 4; omega) hNotIdle0
    have hEq2 : s1.planner.track = advanceTrack s0.planner.track
        (v2OptionTermProbs (AgentConfig.forWire w)) .terminate :=
      hEq.trans ((congrArg (fun z => advanceTrack s0.planner.track
        (v2OptionTermProbs (AgentConfig.forWire w))
        (defaultTrackEventCosted (AgentConfig.forWire w) s0.planner z).val) hZL).trans
        (congrArg (advanceTrack s0.planner.track
          (v2OptionTermProbs (AgentConfig.forWire w))) hEvTerm))
    rw [hEq2]; unfold advanceTrack; split
    · rfl
    · cases s0.planner.track <;> rfl
  have hRewProj : numerical32 (Bounded32.project rewardRange rew32).value = sgn := by
    rw [project_in_range_eq_4 rewardRange rewardRange_bounds.1 rewardRange_bounds.2 rew32 hRewF
      (by linarith only [hRewB]), hRewN]
  set smdpInp : SmdpTransitionInput (AgentConfig.forWire w).modelConfig :=
    { prevLatent := prev0.latent
      action := prev0.action
      reward := Bounded32.project rewardRange rew32
      nextLatent := (encodeAndForwardCosted (AgentConfig.forWire w) s0 p1.obs).val.zLatent
      behaviorProb := prev0.behaviorProb
      targetProb := prev0.targetProb
      optionTargetProbs := prev0.optionTargetProbs
      optionTermProbs := v2OptionTermProbs (AgentConfig.forWire w)
      optionNextPolicies := v2OptionNextPolicies (AgentConfig.forWire w) maskOnly0
        (encodeAndForwardCosted (AgentConfig.forWire w) s0 p1.obs).val.zLatent
      gvfTargetProbs := Vector.replicate (AgentConfig.forWire w).gvfCount prev0.targetProb
      externalCumulants := (extractExternalCumulantsCosted (AgentConfig.forWire w) signals).val
      trackEvent := trEv }
  have hNum0 : ∀ x : ℚ, 0 ≤ sgn * x → sgn * x ≤ 0 → x = 0 := fun x h1 h2 => by
    rcases hSgn with rfl | rfl <;> linarith only [h1, h2]
  have hAfter := coldStart_afterLearn_step w sgn hSgn 0 0 0 0 0 (1 / 8) (1 / 8) 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    s0.planner hPl0
    (Or.inr (hNum0 _ hPl0.1.1 hPl0.1.2))
    (fun o => Or.inr (hNum0 _ (hPl0.2.1 o).1 (hPl0.2.1 o).2.1))
    (Or.inr (hNum0 _ hPl0.2.2.2.2.2.1.1 hPl0.2.2.2.2.2.1.2))
    smdpInp hPrev0Lat hFwd.1 hPrev0Act hRewProj hPrev0Beh hPrev0Tgt hPrev0Opt rfl
    (fun opt => by
      have hG : smdpInp.optionNextPolicies.get opt =
          v2OptionPolicy (AgentConfig.forWire w) maskOnly0 opt
            (encodeAndForwardCosted (AgentConfig.forWire w) s0 p1.obs).val.zLatent :=
        Vector.getElem_ofFn opt.isLt
      rw [hG]; exact v2OptionPolicy_maskOnly0_support w opt _)
  dsimp only at hAfter
  set after := AcornVerif.V2.SmdpOptionPlanner.afterSmdpLearn s0.planner smdpInp
  have hAfterInv01 : ColdStartPlanInv w sgn (1 / 128) (1 / 8) (1 / 256) (1 / 8) 0 1 3 after :=
    ⟨hAfter.1.1, hAfter.1.2.1, hAfter.1.2.2.1, hAfter.1.2.2.2.1, hAfter.1.2.2.2.2.1,
     hAfter.1.2.2.2.2.2.1,
     fun o => ⟨(hAfter.1.2.2.2.2.2.2.1 o).1, le_trans (hAfter.1.2.2.2.2.2.2.1 o).2 (by norm_num)⟩,
     hAfter.1.2.2.2.2.2.2.2.1, hAfter.1.2.2.2.2.2.2.2.2⟩
  have hB4 := coldStart_step1_backups4 w sgn hSgn after hAfterInv01 hAfter.2.1
    (hAfter.2.2.2.1.trans hTB0)
  dsimp only at hB4
  have hPlEq : s1.planner =
      (runSmdpBackups 4 after (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)).1 :=
    (((congrArg State.planner hStepRaw).trans hPlSome).trans
      (smdpLearnAndPlan_fst_eq s0.planner
        (v2OptionPolicy (AgentConfig.forWire w) maskOnly0) smdpInp)).trans
      (runSmdpBackups_fst_congr (rfl : (AgentConfig.forWire w).plannerConfig.planBudget = 4)
        rfl rfl)
  obtain ⟨prev, hPrevEq, hPrevLat, hPrevAct, hPrevBeh, hPrevTgt, hPrevOpt⟩ :=
    prevStep_proj_of_eq hProj.2.2.2.2.2.1
  refine ⟨hRtu1, hTrunk1, hCtrl1, hPlEq.symm ▸ hB4.1, hPlEq.symm ▸ hB4.2, hTr1Idle, hRng1,
    prev, hPrevEq, hPrevLat.trans hFwd.1, hPrevAct.trans hSelAct, hPrevBeh.trans hSelBeh,
    hPrevTgt.trans hSelTgt, fun opt => ?_⟩
  rw [hPrevOpt]
  exact (congrArg (fun a => (v2OptionTargetProbs (AgentConfig.forWire w) p1.available a).get opt)
    hSelAct).trans (v2OptionTargetProbs_maskOnly0_all_one w opt)

private theorem coldStart_step1_inv (w : WireInterface) (seed : UInt64) (sgn : ℚ)
    (hSgn : sgn = 1 ∨ sgn = -1) (signals : Vector Binary32 w.iface.signalCount) :
    let rew32 : Binary32 := if sgn = 1 then Binary32.one else Binary32.one.negate
    let p0 : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, Binary32.zero, signals⟩
    let p1 : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, rew32, signals⟩
    let s0 := (v2WireFactory.step w (v2WireFactory.init w seed) p0).2
    let s1 := (v2WireFactory.step w s0 p1).2
    RtuZeroHidden s1.rtuState ∧
      TrunkZeroBias s1.trunk ∧
      ColdStartCtrlInv w s1.control ∧
      ColdStartPlanInv w sgn (1 / 128) (1 / 8) (1 / 256) (1 / 4) (1 / 65536) 1 3 s1.planner ∧
      0 < s1.planner.queries.populatedCount ∧
      s1.planner.track = .idle ∧
      s1.controlRng.val = advanceRngSingleton w.iface.maxActions
        (advanceRngSingleton w.iface.maxActions
          (Rng.Xoshiro256.seed (seed ^^^ controlRngSeedSalt))) ∧
      ∃ prev : PrevStep (AgentConfig.forWire w),
        s1.prevStep = some prev ∧
        prev.latent = Vector.replicate 16 zeroLatent ∧
        prev.action = ⟨0, w.iface.maxActions.positive⟩ ∧
        prev.behaviorProb = oneUnit ∧
        prev.targetProb = oneUnit ∧
        ∀ opt : Fin 4, prev.optionTargetProbs.get opt = oneUnit := by
  intro rew32 p0 p1 s0 s1
  have hS0 := coldStart_step0_inv w seed sgn hSgn signals
  dsimp only at hS0
  rcases hS0 with ⟨hRtu0, hTrk0, hCtrl0, hPl0, _, hTB0, hNotIdle0, hRng0, prev0, hPrev0Eq,
    hPrev0Lat, hPrev0Act, hPrev0Beh, hPrev0Tgt, hPrev0Opt⟩
  have hStep : s1 = (v2WireStep w s0 p1).2 := by dsimp only [s1]; rw [v2WireFactory_step_eq]
  rw [hStep]
  exact coldStart_step1_of_state w seed sgn hSgn signals s0 hRtu0 hTrk0 hCtrl0 hPl0 hTB0 hNotIdle0
    hRng0 prev0 hPrev0Eq hPrev0Lat hPrev0Act hPrev0Beh hPrev0Tgt hPrev0Opt

private theorem coldStart_step2_of_state (w : WireInterface) (seed : UInt64) (sgn : ℚ)
    (hSgn : sgn = 1 ∨ sgn = -1) (signals : Vector Binary32 w.iface.signalCount)
    (s1 : WireState w)
    (hRtu1 : RtuZeroHidden s1.rtuState)
    (hTrk1 : TrunkZeroBias s1.trunk)
    (hCtrl1 : ColdStartCtrlInv w s1.control)
    (hPl1 : ColdStartPlanInv w sgn (1 / 128) (1 / 8) (1 / 256) (1 / 4) (1 / 65536) 1 3 s1.planner)
    (hIdle1 : s1.planner.track = .idle)
    (hRng1 : s1.controlRng.val = advanceRngSingleton w.iface.maxActions
      (advanceRngSingleton w.iface.maxActions
        (Rng.Xoshiro256.seed (seed ^^^ controlRngSeedSalt))))
    (prev1 : PrevStep (AgentConfig.forWire w))
    (hPrev1Eq : s1.prevStep = some prev1)
    (hPrev1Lat : prev1.latent = Vector.replicate 16 zeroLatent)
    (hPrev1Act : prev1.action = ⟨0, w.iface.maxActions.positive⟩)
    (hPrev1Beh : prev1.behaviorProb = oneUnit)
    (hPrev1Tgt : prev1.targetProb = oneUnit)
    (hPrev1Opt : ∀ opt : Fin 4, prev1.optionTargetProbs.get opt = oneUnit) :
    let rew32 : Binary32 := if sgn = 1 then Binary32.one else Binary32.one.negate
    let pR : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, rew32, signals⟩
    let s2 := (v2WireStep w s1 pR).2
    RtuZeroHidden s2.rtuState ∧
      TrunkZeroBias s2.trunk ∧
      ColdStartCtrlInv w s2.control ∧
      (∀ opt : Fin 4,
        (1 / 65536 : ℚ) ≤ sgn * numerical32 (s2.planner.optionValues.get opt).bias.value ∧
        sgn * numerical32 (s2.planner.optionValues.get opt).bias.value ≤ 1) ∧
      (∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
        s2.planner.actionValues.get a = LinearHead.initial 16) ∧
      (∃ opt2 : Fin 4, s2.planner.track = .executing opt2.val) ∧
      s2.controlRng.val = coldStartStep3Rng w.iface.maxActions seed := by
  intro rew32 pR s2
  have hRewF : rew32.Finite := by dsimp only [rew32]; rcases hSgn with rfl | rfl <;> decide
  have hRewN : numerical32 rew32 = sgn := by
    dsimp only [rew32]; rcases hSgn with rfl | rfl
    · simp only [↓reduceIte]; exact binary32_one_numerical
    · simp only [show (-1 : ℚ) ≠ 1 by norm_num, ↓reduceIte]
      change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num
  have hRewB : |numerical32 rew32| ≤ 2 := by rw [hRewN]; rcases hSgn with rfl | rfl <;> norm_num
  have hFwd := AcornVerif.V2.AgentV2Sensitivity.encodeAndForward_zeroLatent_of_emptyObs
    (AgentConfig.forWire w) rfl s1 hRtu1 hTrk1 (emptyObs w.iface.maxTokens w.iface.maxScalars) rfl
  dsimp only at hFwd
  have hProj := v2WireStep_uniform_projection w s1 pR
  dsimp only at hProj
  set bv2 := (blendActionValuesCosted
    (s1.control.predictAllCosted
      (encodeAndForwardCosted (AgentConfig.forWire w) s1 pR.obs).val.controlFeats).val
    (plannerActionValuesCosted (AgentConfig.forWire w) s1.planner
      (encodeAndForwardCosted (AgentConfig.forWire w) s1 pR.obs).val.zLatent).val
    (defaultActionBonusCosted (AgentConfig.forWire w) s1.planner
      (encodeAndForwardCosted (AgentConfig.forWire w) s1 pR.obs).val.zLatent
      pR.available).val).val
  have hSel0 := selectMaskedAction_maskOnly0 bv2 s1.controlRng.val
  dsimp only at hSel0
  have hTgt0 := sarsaTargetProb_maskOnly0
    (s1.control.predictAllCosted
      (encodeAndForwardCosted (AgentConfig.forWire w) s1 pR.obs).val.controlFeats).val
  have hStepRaw : s2 = (step (AgentConfig.forWire w) s1 pR.obs pR.reward pR.available
      pR.signals).2.1 := by
    dsimp only [s2]; rw [v2WireStep_eq_step]
  have hRtu2 : RtuZeroHidden s2.rtuState := by
    have hEq := (congrArg State.rtuState hStepRaw).trans
      (step_rtuState_eq (AgentConfig.forWire w) s1 pR.obs pR.reward pR.available pR.signals)
    exact hEq.symm ▸ hFwd.2.2
  have hSelAct : (Acorn.RealSwiftTd.selectMaskedAction bv2 pR.available s1.control.epsilon
      (AgentConfig.forWire w).sarsaCfg.targetEpsilon s1.controlRng.val).1.action =
      ⟨0, (AgentConfig.forWire w).maxActions.positive⟩ := by rw [hCtrl1.1]; exact hSel0.1
  have hSelBeh : (Acorn.RealSwiftTd.selectMaskedAction bv2 pR.available s1.control.epsilon
      (AgentConfig.forWire w).sarsaCfg.targetEpsilon s1.controlRng.val).1.behaviorProb =
      oneUnit := by
    rw [hCtrl1.1]; exact hSel0.2.1
  have hSelTgt : (sarsaTargetProbRawCosted (s1.control.predictAllCosted
      (encodeAndForwardCosted (AgentConfig.forWire w) s1 pR.obs).val.controlFeats).val
      pR.available (AgentConfig.forWire w).sarsaCfg.targetEpsilon
      (Acorn.RealSwiftTd.selectMaskedAction bv2 pR.available s1.control.epsilon
        (AgentConfig.forWire w).sarsaCfg.targetEpsilon s1.controlRng.val).1.action).val =
      oneUnit :=
    (congrArg (fun a => (sarsaTargetProbRawCosted (s1.control.predictAllCosted
      (encodeAndForwardCosted (AgentConfig.forWire w) s1 pR.obs).val.controlFeats).val
      pR.available (AgentConfig.forWire w).sarsaCfg.targetEpsilon a).val) hSelAct).trans hTgt0
  have hCtrl2 : ColdStartCtrlInv w s2.control := by
    have hInpEq : (Acorn.RealSwiftTd.ControlStepInput.mk
        (encodeAndForwardCosted (AgentConfig.forWire w) s1 pR.obs).val.controlFeats
        pR.available
        (Acorn.RealSwiftTd.selectMaskedAction bv2 pR.available s1.control.epsilon
          (AgentConfig.forWire w).sarsaCfg.targetEpsilon s1.controlRng.val).1.action
        pR.reward
        (AgentConfig.forWire w).sarsaCfg.td.gamma.value
        (sarsaTargetProbRawCosted (s1.control.predictAllCosted
          (encodeAndForwardCosted (AgentConfig.forWire w) s1 pR.obs).val.controlFeats).val
          pR.available (AgentConfig.forWire w).sarsaCfg.targetEpsilon
          (Acorn.RealSwiftTd.selectMaskedAction bv2 pR.available s1.control.epsilon
            (AgentConfig.forWire w).sarsaCfg.targetEpsilon s1.controlRng.val).1.action).val.value
        (Acorn.RealSwiftTd.selectMaskedAction bv2 pR.available s1.control.epsilon
          (AgentConfig.forWire w).sarsaCfg.targetEpsilon s1.controlRng.val).1.behaviorProb.value :
        Acorn.RealSwiftTd.ControlStepInput (AgentConfig.forWire w).controlDim
          (AgentConfig.forWire w).maxActions) =
      ⟨zeroBiasFeatures (AgentConfig.forWire w), maskOnly0,
        ⟨0, (AgentConfig.forWire w).maxActions.positive⟩, rew32,
        (AgentConfig.forWire w).sarsaCfg.td.gamma.value, oneUnit.value, oneUnit.value⟩ :=
      controlStepInput_mk_eq hFwd.2.1 hSelAct (congrArg Bounded32.value hSelTgt)
        (congrArg Bounded32.value hSelBeh)
    change ColdStartCtrlInv w (v2WireStep w s1 pR).2.control
    rw [hProj.2.2.2.1, hInpEq]
    exact coldStartCtrlInv_step_maskOnly0 w s1.control hCtrl1 rew32 hRewF hRewB
  have hRng2 : s2.controlRng.val = coldStartStep3Rng w.iface.maxActions seed := by
    have h2 : (Acorn.RealSwiftTd.selectMaskedAction bv2 pR.available s1.control.epsilon
        (AgentConfig.forWire w).sarsaCfg.targetEpsilon s1.controlRng.val).2 =
        advanceRngSingleton w.iface.maxActions s1.controlRng.val := by
      rw [hCtrl1.1]; exact hSel0.2.2.2
    exact hProj.2.2.2.2.1.trans (h2.trans (congrArg (advanceRngSingleton w.iface.maxActions) hRng1))
  have hSome := step_some_transitions (AgentConfig.forWire w) s1 prev1 hPrev1Eq
    pR.obs pR.reward pR.available pR.signals
  dsimp only at hSome
  rcases hSome with ⟨hTrunkEq, trEv, hPlSome⟩
  have hTrunk2 : TrunkZeroBias s2.trunk := by
    rw [hStepRaw, hTrunkEq]
    exact trunk_step_zeroBias_forWire w s1 prev1 _ hTrk1 (fun k => by
      rw [hPrev1Act]
      exact b32_zero_or_negZero _
        ((s1.control.heads.get ⟨0, (AgentConfig.forWire w).maxActions.positive⟩).slots.get
          ⟨k.val, by unfold AgentConfig.controlDim; omega⟩).weight.legal.1
        (hCtrl1.2.2 k).1) hPrev1Lat
  obtain ⟨opt2, hEv2⟩ := defaultTrackEvent_idle (AgentConfig.forWire w) s1.planner
    (Vector.replicate 16 zeroLatent) (by change 0 < 4; omega) hIdle1
  have hTr2Exec : s2.planner.track = .executing opt2.val := by
    have hEq := (congrArg (fun st => st.planner.track) hStepRaw).trans
      (step_planner_track (AgentConfig.forWire w) s1 pR.obs pR.reward pR.available pR.signals)
    have hZL : (encodeAndForwardCosted (AgentConfig.forWire w) s1 pR.obs).val.zLatent =
        Vector.replicate 16 zeroLatent := hFwd.1
    have hEq2 := hEq.trans ((congrArg (fun z => advanceTrack s1.planner.track
      (v2OptionTermProbs (AgentConfig.forWire w))
      (defaultTrackEventCosted (AgentConfig.forWire w) s1.planner z).val) hZL).trans
      (congrArg (advanceTrack s1.planner.track
        (v2OptionTermProbs (AgentConfig.forWire w))) hEv2))
    rw [hEq2, hIdle1]; rfl
  have hRewProj : numerical32 (Bounded32.project rewardRange rew32).value = sgn := by
    rw [project_in_range_eq_4 rewardRange rewardRange_bounds.1 rewardRange_bounds.2 rew32 hRewF
      (by linarith only [hRewB]), hRewN]
  have hPl1W : ColdStartPlanInv w sgn 0 (1 / 8) 0 (1 / 4) (1 / 65536) 1 3 s1.planner :=
    ⟨⟨by linarith only [hPl1.1.1], hPl1.1.2⟩,
     fun o => ⟨by linarith only [(hPl1.2.1 o).1], (hPl1.2.1 o).2.1,
       (hPl1.2.1 o).2.2.1, (hPl1.2.1 o).2.2.2⟩,
     hPl1.2.2.1, hPl1.2.2.2.1, hPl1.2.2.2.2.1,
     ⟨by linarith only [hPl1.2.2.2.2.2.1.1], hPl1.2.2.2.2.2.1.2⟩,
     hPl1.2.2.2.2.2.2.1, hPl1.2.2.2.2.2.2.2.1, hPl1.2.2.2.2.2.2.2.2⟩
  set smdpInp : SmdpTransitionInput (AgentConfig.forWire w).modelConfig :=
    { prevLatent := prev1.latent
      action := prev1.action
      reward := Bounded32.project rewardRange rew32
      nextLatent := (encodeAndForwardCosted (AgentConfig.forWire w) s1 pR.obs).val.zLatent
      behaviorProb := prev1.behaviorProb
      targetProb := prev1.targetProb
      optionTargetProbs := prev1.optionTargetProbs
      optionTermProbs := v2OptionTermProbs (AgentConfig.forWire w)
      optionNextPolicies := v2OptionNextPolicies (AgentConfig.forWire w) maskOnly0
        (encodeAndForwardCosted (AgentConfig.forWire w) s1 pR.obs).val.zLatent
      gvfTargetProbs := Vector.replicate (AgentConfig.forWire w).gvfCount prev1.targetProb
      externalCumulants := (extractExternalCumulantsCosted (AgentConfig.forWire w) signals).val
      trackEvent := trEv }
  have hAfter := coldStart_afterLearn_step w sgn hSgn (1 / 8) (1 / 4) (1 / 65536) 1 3
    (1 / 4) (3 / 8) 4 (le_refl _) (le_refl _) (le_refl _) (by norm_num) (by norm_num) (by norm_num)
    s1.planner hPl1W (Or.inl hPl1.1.1) (fun o => Or.inl (hPl1.2.1 o).1)
    (Or.inl hPl1.2.2.2.2.2.1.1) smdpInp hPrev1Lat hFwd.1 hPrev1Act hRewProj hPrev1Beh hPrev1Tgt
    hPrev1Opt rfl (fun opt => by
      have hG : smdpInp.optionNextPolicies.get opt =
          v2OptionPolicy (AgentConfig.forWire w) maskOnly0 opt
            (encodeAndForwardCosted (AgentConfig.forWire w) s1 pR.obs).val.zLatent :=
        Vector.getElem_ofFn opt.isLt
      rw [hG]; exact v2OptionPolicy_maskOnly0_support w opt _)
  dsimp only at hAfter
  set after := AcornVerif.V2.SmdpOptionPlanner.afterSmdpLearn s1.planner smdpInp
  have hAfter01 : ColdStartPlanInv w sgn (1 / 128) (1 / 4) (1 / 256) (3 / 8) 0 1 4 after :=
    ⟨hAfter.1.1, hAfter.1.2.1, hAfter.1.2.2.1, hAfter.1.2.2.2.1, hAfter.1.2.2.2.2.1,
     hAfter.1.2.2.2.2.2.1,
     fun o => ⟨by linarith only [(hAfter.1.2.2.2.2.2.2.1 o).1], (hAfter.1.2.2.2.2.2.2.1 o).2⟩,
     hAfter.1.2.2.2.2.2.2.2.1, hAfter.1.2.2.2.2.2.2.2.2⟩
  have hB4 := coldStart_step2_backups4 w sgn hSgn after hAfter01
    (fun o => (hAfter.1.2.2.2.2.2.2.1 o).1) hAfter.2.1
  dsimp only at hB4
  have hPlEq : s2.planner =
      (runSmdpBackups 4 after (v2OptionPolicy (AgentConfig.forWire w) maskOnly0)).1 :=
    (((congrArg State.planner hStepRaw).trans hPlSome).trans
      (smdpLearnAndPlan_fst_eq s1.planner
        (v2OptionPolicy (AgentConfig.forWire w) maskOnly0) smdpInp)).trans
      (runSmdpBackups_fst_congr (rfl : (AgentConfig.forWire w).plannerConfig.planBudget = 4)
        rfl rfl)
  exact ⟨hRtu2, hTrunk2, hCtrl2, hPlEq.symm ▸ hB4.1, hPlEq.symm ▸ hB4.2, ⟨opt2, hTr2Exec⟩, hRng2⟩

theorem coldStart_step2_inv (w : WireInterface) (seed : UInt64) (sgn : ℚ)
    (hSgn : sgn = 1 ∨ sgn = -1) (signals : Vector Binary32 w.iface.signalCount) :
    let rew32 : Binary32 := if sgn = 1 then Binary32.one else Binary32.one.negate
    let p0 : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, Binary32.zero, signals⟩
    let pR : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, maskOnly0, rew32, signals⟩
    let s0 := (v2WireFactory.step w (v2WireFactory.init w seed) p0).2
    let s1 := (v2WireFactory.step w s0 pR).2
    let s2 := (v2WireFactory.step w s1 pR).2
    RtuZeroHidden s2.rtuState ∧
      TrunkZeroBias s2.trunk ∧
      ColdStartCtrlInv w s2.control ∧
      (∀ opt : Fin 4,
        (1 / 65536 : ℚ) ≤ sgn * numerical32 (s2.planner.optionValues.get opt).bias.value ∧
        sgn * numerical32 (s2.planner.optionValues.get opt).bias.value ≤ 1) ∧
      (∀ a : Fin w.iface.maxActions.word.toNat, a.val ≠ 0 →
        s2.planner.actionValues.get a = LinearHead.initial 16) ∧
      (∃ opt2 : Fin 4, s2.planner.track = .executing opt2.val) ∧
      s2.controlRng.val = coldStartStep3Rng w.iface.maxActions seed := by
  intro rew32 p0 pR s0 s1 s2
  have hS1 := coldStart_step1_inv w seed sgn hSgn signals
  dsimp only at hS1
  rcases hS1 with ⟨hRtu1, hTrk1, hCtrl1, hPl1, _, hIdle1, hRng1, prev1, hPrev1Eq,
    hPrev1Lat, hPrev1Act, hPrev1Beh, hPrev1Tgt, hPrev1Opt⟩
  have hStep : s2 = (v2WireStep w s1 pR).2 := by dsimp only [s2]; rw [v2WireFactory_step_eq]
  rw [hStep]
  exact coldStart_step2_of_state w seed sgn hSgn signals s1 hRtu1 hTrk1 hCtrl1 hPl1 hIdle1 hRng1
    prev1 hPrev1Eq hPrev1Lat hPrev1Act hPrev1Beh hPrev1Tgt hPrev1Opt

end AcornVerif.V2.AgentV2SensitivityColdSteps
