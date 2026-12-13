module

public import AcornContracts.Poly
public import AcornContracts.Wire.Session
public import AcornAgentV2.Config
public import AcornAgentV2.State
public import AcornAgentV2.Backward
public import AcornAgentV2.Select

public section

namespace Acorn.V2.Agent

inductive UpdateKind where
  | learnCurrent
  | planBackup
  deriving DecidableEq, Repr

structure StepReceipt where
  backupsExecuted : Nat
  updates : List UpdateKind
  deriving DecidableEq, Repr

def extractExternalCumulantsCosted {signalCount : Nat} (cfg : AgentConfig)
    (signals : Vector Binary32 signalCount) :
    AgentCosted (Vector Acorn.V2.LatentActionModel.LatentScalar cfg.gvfCount) :=
  CostedWith.ofFn fun i : Fin cfg.gvfCount =>
    let raw :=
      if h : i.val < signalCount then
        Bounded32.project Acorn.Poly.unitSigned (signals[i.val]'h)
      else
        Acorn.V2.LatentActionModel.zeroLatent
    CostedWith.op .bridgeStep raw

@[expose] def mkSmdpTransitionInput {HookState : Type} (cfg : AgentConfig)
    (prev : PrevStep cfg) (reward : Binary32)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (sigOut : SmdpStepSignals cfg HookState)
    (extCumulants : Vector Acorn.V2.LatentActionModel.LatentScalar cfg.gvfCount) :
    Acorn.V2.SmdpOptionPlanner.SmdpTransitionInput cfg.modelConfig where
  prevLatent := prev.latent
  action := prev.action
  reward := Bounded32.project Acorn.V2.LatentActionModel.rewardRange reward
  nextLatent := zLatent
  behaviorProb := Acorn.V2.LatentActionModel.oneUnit
  targetProb := Acorn.V2.LatentActionModel.oneUnit
  optionTargetProbs := prev.optionTargetProbs
  optionTermProbs := sigOut.optionTermProbs
  optionNextPolicies := sigOut.optionNextPolicies
  gvfTargetProbs := Vector.replicate cfg.gvfCount Acorn.V2.LatentActionModel.oneUnit
  externalCumulants := extCumulants
  trackEvent := sigOut.trackEvent

theorem mkSmdpTransitionInput_aligned {HookState : Type} (cfg : AgentConfig)
    (prev : PrevStep cfg) (reward : Binary32)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (sigOut : SmdpStepSignals cfg HookState)
    (extCumulants : Vector Acorn.V2.LatentActionModel.LatentScalar cfg.gvfCount) :
    let inp := mkSmdpTransitionInput cfg prev reward zLatent sigOut extCumulants
    inp.prevLatent = prev.latent ∧
    inp.action = prev.action ∧
    inp.nextLatent = zLatent ∧
    inp.behaviorProb = Acorn.V2.LatentActionModel.oneUnit ∧
    inp.targetProb = Acorn.V2.LatentActionModel.oneUnit ∧
    inp.optionTargetProbs = prev.optionTargetProbs ∧
    inp.optionTermProbs = sigOut.optionTermProbs ∧
    inp.optionNextPolicies = sigOut.optionNextPolicies ∧
    inp.gvfTargetProbs = Vector.replicate cfg.gvfCount Acorn.V2.LatentActionModel.oneUnit ∧
    inp.trackEvent = sigOut.trackEvent :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def stepPlannerNoPrevCosted {HookState : Type} (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (action : Fin cfg.maxActions.word.toNat)
    (sigOut : SmdpStepSignals cfg HookState) :
    AgentCosted (Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig × StepReceipt) := do
  let fallback ← firstLegalActionCosted mask
  let nextTrack := Acorn.V2.SmdpOptionPlanner.advanceTrack planner.track
    sigOut.optionTermProbs sigOut.trackEvent
  let nextTrackValid := Acorn.V2.SmdpOptionPlanner.advanceTrack_valid planner.track
    planner.trackValid sigOut.optionTermProbs sigOut.trackEvent
  let pushedQueries := planner.queries.push cfg.queryCapacityPos ⟨zLatent, action⟩
  let seeded : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig :=
    { planner with
      queries := pushedQueries
      track := nextTrack
      trackValid := nextTrackValid }
  let planned ← (Acorn.V2.SmdpOptionPlanner.runSmdpBackupsCosted cfg.planBudget seeded
    (v2OptionPolicyWithFallback cfg mask fallback)).mapSite AgentSite.smdp
  let receipt : StepReceipt :=
    ⟨planned.2, .learnCurrent :: List.replicate planned.2 .planBackup⟩
  CostedWith.op .bridgeStep (planned.1, receipt)

def stepPlannerWithPrevCosted {HookState : Type} {signalCount : Nat} (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (prev : PrevStep cfg) (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (sigOut : SmdpStepSignals cfg HookState) (signals : Vector Binary32 signalCount) :
    AgentCosted (Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig × StepReceipt) := do
  let fallback ← firstLegalActionCosted mask
  let extCum ← extractExternalCumulantsCosted cfg signals
  let smdpInput := mkSmdpTransitionInput cfg prev reward zLatent sigOut extCum
  let res ← (Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlanCosted planner
    (v2OptionPolicyWithFallback cfg mask fallback) smdpInput).mapSite AgentSite.smdp
  let receipt : StepReceipt :=
    ⟨res.2.backupsExecuted, .learnCurrent :: List.replicate res.2.backupsExecuted .planBackup⟩
  CostedWith.op .bridgeStep (res.1, receipt)

@[inline]
def stepWithHookCosted {HookState : Type} (cfg : AgentConfig) (hook : SmdpHook cfg HookState)
    (state : State cfg) (hookState : HookState)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    AgentCosted (Fin cfg.maxActions.word.toNat × State cfg × HookState × StepReceipt) := do
  let percept : Acorn.Poly.PolyPercept cfg.wire.iface := ⟨obs, mask, reward, signals⟩
  let r2Res ← r2a2StepSnapshotCosted cfg.wire cfg.r2a2Cfg state.r2a2 percept
  let fwd ← encodeAndRtuLatentCosted cfg state obs
  let sigOut ← hook.stepSignalsCosted hookState state.planner fwd.zLatent mask r2Res.1
  let nextPrev : PrevStep cfg := ⟨fwd.zLatent, r2Res.1, sigOut.optionTargetProbs⟩
  match state.prevStep with
  | none => do
    let planRes ← stepPlannerNoPrevCosted cfg state.planner mask fwd.zLatent r2Res.1 sigOut
    let nextState : State cfg :=
      { r2a2 := r2Res.2
        rtuParams := state.rtuParams
        rtuState := fwd.nextRtuState
        planner := planRes.1
        prevStep := some nextPrev }
    CostedWith.op .stepClose (r2Res.1, nextState, sigOut.nextHookState, planRes.2)
  | some prev => do
    let nextRtuParams ← updateRtuCosted cfg state.rtuParams state.rtuState state.planner.stateValue
      prev fwd.zLatent reward
    let planRes ← stepPlannerWithPrevCosted cfg state.planner prev reward mask fwd.zLatent
      sigOut signals
    let nextState : State cfg :=
      { r2a2 := r2Res.2
        rtuParams := nextRtuParams
        rtuState := fwd.nextRtuState
        planner := planRes.1
        prevStep := some nextPrev }
    CostedWith.op .stepClose (r2Res.1, nextState, sigOut.nextHookState, planRes.2)

def stepWithHook {HookState : Type} (cfg : AgentConfig) (hook : SmdpHook cfg HookState)
    (state : State cfg) (hookState : HookState)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    Fin cfg.maxActions.word.toNat × State cfg × HookState × StepReceipt :=
  (stepWithHookCosted cfg hook state hookState obs reward mask signals).val

@[inline] def stepCosted (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    AgentCosted (Fin cfg.maxActions.word.toNat × State cfg × StepReceipt) := do
  let res ← stepWithHookCosted cfg (defaultSmdpHook cfg) state () obs reward mask signals
  CostedWith.op .stepClose (res.1, res.2.1, res.2.2.2)

def step (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    Fin cfg.maxActions.word.toNat × State cfg × StepReceipt :=
  (stepCosted cfg state obs reward mask signals).val

theorem step_eq_stepCosted_val (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    step cfg state obs reward mask signals =
      (stepCosted cfg state obs reward mask signals).val := by rfl

@[expose] def v2AgentId : Acorn.Wire.BoundedBytes Acorn.Wire.maxAgentIdBytes :=
  ⟨[97, 99, 111, 114, 110, 45, 97, 103, 101, 110, 116, 45, 118, 50], by decide⟩

@[expose] def v2BuildId : Acorn.Wire.BoundedBytes Acorn.Wire.maxAgentIdBytes :=
  ⟨[118, 50, 46, 50, 45, 111, 114, 52, 45, 114, 50, 97, 50, 99, 97, 112], by decide⟩

@[expose] def v2Envelope (w : Acorn.Wire.WireInterface) : Acorn.Wire.ResourceEnvelope :=
  let cfg := AgentConfig.forWire w
  ⟨(v2MaxEnvelopeBytes cfg).toUInt64,
   (v2StepUnitWorkBound cfg w.iface.maxTokens w.iface.maxScalars).toUInt64⟩

abbrev WireState (w : Acorn.Wire.WireInterface) := State (AgentConfig.forWire w)

@[noinline] def v2WireInit (w : Acorn.Wire.WireInterface) (seed : UInt64) : WireState w :=
  State.initial (AgentConfig.forWire w) seed

@[noinline] def v2WireStep (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction w.iface × WireState w :=
  let res := step (AgentConfig.forWire w) state percept.obs percept.reward
    percept.available percept.signals
  (res.1, res.2.1)

@[noinline] def v2WireFactory : Acorn.Wire.PolyWireFactory WireState where
  agentId := v2AgentId
  buildId := v2BuildId
  envelope := v2Envelope
  admitInterface _ := true
  init := v2WireInit
  step := v2WireStep

theorem stepWithHook_r2a2_eq {HookState : Type} (cfg : AgentConfig) (hook : SmdpHook cfg HookState)
    (state : State cfg) (hookState : HookState)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    let percept : Acorn.Poly.PolyPercept cfg.wire.iface := ⟨obs, mask, reward, signals⟩
    let raw := Acorn.R2A2Cap.r2a2CapStep cfg.wire (state.r2a2.toState cfg.wire) percept
    let res := stepWithHook cfg hook state hookState obs reward mask signals
    res.1 = raw.1 ∧
      res.2.1.r2a2 = (Acorn.R2A2Cap.R2A2CapSnapshot.ofState cfg.wire raw.2).getD state.r2a2 := by
  unfold stepWithHook stepWithHookCosted
  cases state.prevStep with
  | none =>
    simp only [CostedWith.bind_val, CostedWith.op_val,
      r2a2StepSnapshotCosted_val cfg.wire cfg.r2a2Cfg cfg.r2a2CfgEq]
    exact ⟨rfl, trivial⟩
  | some prev =>
    simp only [CostedWith.bind_val, CostedWith.op_val,
      r2a2StepSnapshotCosted_val cfg.wire cfg.r2a2Cfg cfg.r2a2CfgEq]
    exact ⟨rfl, trivial⟩

theorem step_r2a2_eq (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    let percept : Acorn.Poly.PolyPercept cfg.wire.iface := ⟨obs, mask, reward, signals⟩
    let raw := Acorn.R2A2Cap.r2a2CapStep cfg.wire (state.r2a2.toState cfg.wire) percept
    let res := step cfg state obs reward mask signals
    res.1 = raw.1 ∧
      res.2.1.r2a2 = (Acorn.R2A2Cap.R2A2CapSnapshot.ofState cfg.wire raw.2).getD state.r2a2 := by
  have h := stepWithHook_r2a2_eq cfg (defaultSmdpHook cfg) state () obs reward mask signals
  simpa only [step, stepCosted, stepWithHook, CostedWith.bind_val, CostedWith.op_val] using h

theorem step_action_legal (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    Acorn.Poly.PolyAction.Legal mask (step cfg state obs reward mask signals).1 := by
  rw [(step_r2a2_eq cfg state obs reward mask signals).1]
  exact Acorn.R2A2Cap.r2a2CapStep_legal cfg.wire (state.r2a2.toState cfg.wire)
    ⟨obs, mask, reward, signals⟩

private theorem smdpDynaBackupStep_populated_inv {cfg : Acorn.V2.AmortizedPlanner.PlannerConfig}
    (s : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg)
    (optPol : Acorn.V2.SmdpOptionPlanner.OptionPolicyFn cfg.model)
    (hPop : 0 < s.queries.populatedCount) :
    (Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStep s optPol).queries.populatedCount =
        s.queries.populatedCount ∧
      (Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStep s optPol).stepsApplied = s.stepsApplied ∧
      (Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStep s optPol).track = s.track := by
  unfold Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStep
    Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStepCosted
  rw [CostedWith.dite_val, dite_eq_left hPop]
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  exact ⟨Acorn.V2.AmortizedPlanner.QuerySet.nextPopulatedQuery_populatedCount s.queries hPop,
    trivial, trivial⟩

private theorem runSmdpBackups_populated_inv {cfg : Acorn.V2.AmortizedPlanner.PlannerConfig}
    (budget : Nat) (s : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg)
    (optPol : Acorn.V2.SmdpOptionPlanner.OptionPolicyFn cfg.model)
    (hPop : 0 < s.queries.populatedCount) :
    (Acorn.V2.SmdpOptionPlanner.runSmdpBackups budget s optPol).2 = budget ∧
      (Acorn.V2.SmdpOptionPlanner.runSmdpBackups budget s optPol).1.stepsApplied = s.stepsApplied ∧
      (Acorn.V2.SmdpOptionPlanner.runSmdpBackups budget s optPol).1.track = s.track := by
  unfold Acorn.V2.SmdpOptionPlanner.runSmdpBackups
    Acorn.V2.SmdpOptionPlanner.runSmdpBackupsCosted
  rw [CostedWith.bind_val, CostedWith.range_val, CostedWith.foldl_val]
  simp only [CostedWith.dite_val, CostedWith.bind_val, CostedWith.pure_val]
  have hFold : ∀ (steps : List Nat) (st : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg)
      (done : Nat), 0 < st.queries.populatedCount →
      let out := steps.foldl
        (fun (acc : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg × Nat) (_ : Nat) =>
          if 0 < acc.1.queries.populatedCount then
            ((Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStepCosted acc.1 optPol).val, acc.2 + 1)
          else acc)
        (st, done)
      out.2 = done + steps.length ∧ out.1.stepsApplied = st.stepsApplied ∧
        out.1.track = st.track := by
    intro steps
    induction steps with
    | nil => intro st done _; exact ⟨by simp, rfl, rfl⟩
    | cons _ rest ih =>
      intro st done hP
      have hInv := smdpDynaBackupStep_populated_inv st optPol hP
      rw [List.foldl_cons]
      simp only [hP, ↓reduceIte]
      have hRec := ih (Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStep st optPol) (done + 1)
        (hInv.1.symm ▸ hP)
      dsimp only [Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStep] at hRec
      exact ⟨by simp only [List.length_cons]; omega, hRec.2.1.trans hInv.2.1,
        hRec.2.2.trans hInv.2.2⟩
  have h := hFold (List.range budget) s 0 hPop
  rw [List.length_range, Nat.zero_add] at h
  exact h

private theorem stepPlannerNoPrev_inv {HookState : Type} (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (action : Fin cfg.maxActions.word.toNat)
    (sigOut : SmdpStepSignals cfg HookState) :
    (stepPlannerNoPrevCosted cfg planner mask zLatent action sigOut).val.2 =
        ⟨cfg.planBudget, .learnCurrent :: List.replicate cfg.planBudget .planBackup⟩ ∧
      (stepPlannerNoPrevCosted cfg planner mask zLatent action sigOut).val.1.stepsApplied =
        planner.stepsApplied ∧
      (stepPlannerNoPrevCosted cfg planner mask zLatent action sigOut).val.1.track =
        Acorn.V2.SmdpOptionPlanner.advanceTrack planner.track
          sigOut.optionTermProbs sigOut.trackEvent := by
  unfold stepPlannerNoPrevCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  have hPop : 0 < (planner.queries.push cfg.queryCapacityPos ⟨zLatent, action⟩).populatedCount :=
    Acorn.V2.AmortizedPlanner.QuerySet.push_populatedCount_pos planner.queries
      cfg.queryCapacityPos ⟨zLatent, action⟩
  have hInv := runSmdpBackups_populated_inv cfg.planBudget
    { planner with
      queries := planner.queries.push cfg.queryCapacityPos ⟨zLatent, action⟩
      track := Acorn.V2.SmdpOptionPlanner.advanceTrack planner.track
        sigOut.optionTermProbs sigOut.trackEvent
      trackValid := Acorn.V2.SmdpOptionPlanner.advanceTrack_valid planner.track
        planner.trackValid sigOut.optionTermProbs sigOut.trackEvent }
    (v2OptionPolicyWithFallback cfg mask (firstLegalActionCosted mask).val) hPop
  exact ⟨by dsimp only [Acorn.V2.SmdpOptionPlanner.runSmdpBackups] at hInv; rw [hInv.1],
    hInv.2.1, hInv.2.2⟩

private theorem stepPlannerWithPrev_inv {HookState : Type} {signalCount : Nat}
    (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (prev : PrevStep cfg) (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (sigOut : SmdpStepSignals cfg HookState) (signals : Vector Binary32 signalCount) :
    (stepPlannerWithPrevCosted cfg planner prev reward mask zLatent sigOut signals).val.2 =
        ⟨cfg.planBudget, .learnCurrent :: List.replicate cfg.planBudget .planBackup⟩ ∧
      (stepPlannerWithPrevCosted cfg planner prev reward mask zLatent sigOut signals).val.1.stepsApplied =
        planner.stepsApplied + 1 ∧
      (stepPlannerWithPrevCosted cfg planner prev reward mask zLatent sigOut signals).val.1.track =
        Acorn.V2.SmdpOptionPlanner.advanceTrack planner.track
          sigOut.optionTermProbs sigOut.trackEvent := by
  unfold stepPlannerWithPrevCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  let inp : Acorn.V2.SmdpOptionPlanner.SmdpTransitionInput cfg.plannerConfig.model :=
    mkSmdpTransitionInput cfg prev reward zLatent sigOut
      (extractExternalCumulantsCosted cfg signals).val
  unfold Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlanCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  let learned := (Acorn.V2.SmdpOptionPlanner.smdpModelLearnCosted planner inp).val
  have hML : learned.stepsApplied = planner.stepsApplied + 1 ∧
      learned.track = Acorn.V2.SmdpOptionPlanner.advanceTrack planner.track
        sigOut.optionTermProbs sigOut.trackEvent := by
    simp only [learned, inp, mkSmdpTransitionInput,
      Acorn.V2.SmdpOptionPlanner.smdpModelLearnCosted,
      CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    exact ⟨trivial, rfl⟩
  have hPop : 0 < (learned.queries.push cfg.plannerConfig.queryCapacityPos ⟨inp.prevLatent, inp.action⟩).populatedCount :=
    Acorn.V2.AmortizedPlanner.QuerySet.push_populatedCount_pos learned.queries
      cfg.plannerConfig.queryCapacityPos ⟨inp.prevLatent, inp.action⟩
  let vNextReal := (learned.stateValue.evalCosted inp.nextLatent).val
  let realTarget := Acorn.V2.AmortizedPlanner.bellmanTarget cfg.plannerConfig.gamma inp.reward vNextReal
  let realRho := Acorn.V2.SmdpOptionPlanner.realTransitionWeight
    cfg.plannerConfig.model.traceMode inp.targetProb inp.behaviorProb
  let realTraceCoeff := Acorn.V2.LatentActionModel.offPolicyTraceWeight
    cfg.plannerConfig.model.traceMode cfg.plannerConfig.model.lambda inp.targetProb inp.behaviorProb
  let qRes := (Acorn.V2.SmdpOptionPlanner.updateRealActionValuesCosted cfg.plannerConfig.gamma
    cfg.plannerConfig.planStepSize realTraceCoeff learned.actionValues learned.actionValueTraces
    inp.prevLatent inp.action realTarget).val
  let vRes := (Acorn.V2.SmdpOptionPlanner.updateRealStateValueCosted cfg.plannerConfig.gamma
    cfg.plannerConfig.planStepSize realTraceCoeff realRho learned.stateValue
    learned.stateValueTrace inp.prevLatent realTarget).val
  have hInv := runSmdpBackups_populated_inv cfg.plannerConfig.planBudget
    { learned with
      queries := learned.queries.push cfg.plannerConfig.queryCapacityPos ⟨inp.prevLatent, inp.action⟩
      stateValue := vRes.1
      stateValueTrace := vRes.2
      actionValues := qRes.1
      actionValueTraces := qRes.2 }
    (v2OptionPolicyWithFallback cfg mask (firstLegalActionCosted mask).val) hPop
  dsimp only [Acorn.V2.SmdpOptionPlanner.runSmdpBackups] at hInv
  refine ⟨?_, ?_, ?_⟩
  · change StepReceipt.mk _ (.learnCurrent :: List.replicate _ .planBackup) = _
    rw [hInv.1]
    rfl
  · exact hInv.2.1.trans hML.1
  · exact hInv.2.2.trans hML.2

theorem stepWithHook_receipt {HookState : Type} (cfg : AgentConfig)
    (hook : SmdpHook cfg HookState) (state : State cfg) (hookState : HookState)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    (stepWithHook cfg hook state hookState obs reward mask signals).2.2.2 =
      ⟨cfg.planBudget, .learnCurrent :: List.replicate cfg.planBudget .planBackup⟩ := by
  unfold stepWithHook stepWithHookCosted
  cases state.prevStep with
  | none =>
    simp only [CostedWith.bind_val, CostedWith.op_val]
    exact (stepPlannerNoPrev_inv cfg state.planner mask _ _ _).1
  | some prev =>
    simp only [CostedWith.bind_val, CostedWith.op_val]
    exact (stepPlannerWithPrev_inv cfg state.planner prev reward mask _ _ signals).1

theorem step_receipt (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    (step cfg state obs reward mask signals).2.2 =
      ⟨cfg.planBudget, .learnCurrent :: List.replicate cfg.planBudget .planBackup⟩ := by
  unfold step stepCosted
  simp only [CostedWith.bind_val, CostedWith.op_val]
  exact stepWithHook_receipt cfg (defaultSmdpHook cfg) state () obs reward mask signals

theorem step_backupsExecuted (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    (step cfg state obs reward mask signals).2.2.backupsExecuted = cfg.planBudget := by
  rw [step_receipt]

theorem step_backups_pos (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    0 < (step cfg state obs reward mask signals).2.2.backupsExecuted := by
  rw [step_backupsExecuted]
  exact cfg.planBudgetPos

theorem step_plansEveryStep (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    UpdateKind.planBackup ∈ (step cfg state obs reward mask signals).2.2.updates := by
  rw [step_receipt]
  exact List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨Nat.ne_of_gt cfg.planBudgetPos, rfl⟩)

theorem step_updates_eq (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    (step cfg state obs reward mask signals).2.2.updates =
      .learnCurrent :: List.replicate cfg.planBudget .planBackup := by
  rw [step_receipt]

theorem step_rtuState_eq (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    (step cfg state obs reward mask signals).2.1.rtuState =
      (encodeAndRtuLatentCosted cfg state obs).val.nextRtuState := by
  unfold step stepCosted stepWithHookCosted
  cases state.prevStep <;> simp only [CostedWith.bind_val, CostedWith.op_val]

theorem step_prevStep_eq (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    let act := (step cfg state obs reward mask signals).1
    let fwd := (encodeAndRtuLatentCosted cfg state obs).val
    (step cfg state obs reward mask signals).2.1.prevStep =
      some ⟨fwd.zLatent, act, v2OptionTargetProbs cfg mask act⟩ := by
  unfold step stepCosted stepWithHookCosted defaultSmdpHook
  have hSig := (defaultStepSignals_fields cfg state.planner
    (encodeAndRtuLatentCosted cfg state obs).val.zLatent mask
    (r2a2StepSnapshotCosted cfg.wire cfg.r2a2Cfg state.r2a2 ⟨obs, mask, reward, signals⟩).val.1).2.1
  cases state.prevStep <;>
    simp only [CostedWith.bind_val, CostedWith.op_val, hSig]

theorem step_planner_none (cfg : AgentConfig) (state : State cfg)
    (hNone : state.prevStep = none)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    ∃ (tr : Acorn.V2.LatentActionModel.OptionTrack) (hTr : tr.Valid cfg.optionCount),
      (step cfg state obs reward mask signals).2.1.planner =
        (Acorn.V2.SmdpOptionPlanner.runSmdpBackups cfg.planBudget
          { state.planner with
            queries := state.planner.queries.push cfg.queryCapacityPos
              ⟨(encodeAndRtuLatentCosted cfg state obs).val.zLatent,
                (step cfg state obs reward mask signals).1⟩
            track := tr
            trackValid := hTr }
          (v2OptionPolicy cfg mask)).1 := by
  unfold step stepCosted stepWithHookCosted stepPlannerNoPrevCosted
  rw [hNone]
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.mapSite_val]
  refine ⟨_, Acorn.V2.SmdpOptionPlanner.advanceTrack_valid state.planner.track
    state.planner.trackValid _ _, rfl⟩

theorem step_some_planner (cfg : AgentConfig) (state : State cfg) (prev : PrevStep cfg)
    (hSome : state.prevStep = some prev)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    ∃ (extCum : Vector Acorn.V2.LatentActionModel.LatentScalar cfg.gvfCount)
      (trEv : Acorn.V2.SmdpOptionPlanner.TrackEvent cfg.optionCount),
      (step cfg state obs reward mask signals).2.1.planner =
        (Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlan state.planner (v2OptionPolicy cfg mask)
          { prevLatent := prev.latent
            action := prev.action
            reward := Bounded32.project Acorn.V2.LatentActionModel.rewardRange reward
            nextLatent := (encodeAndRtuLatentCosted cfg state obs).val.zLatent
            behaviorProb := Acorn.V2.LatentActionModel.oneUnit
            targetProb := Acorn.V2.LatentActionModel.oneUnit
            optionTargetProbs := prev.optionTargetProbs
            optionTermProbs := v2OptionTermProbs cfg
            optionNextPolicies := v2OptionNextPolicies cfg mask
              (encodeAndRtuLatentCosted cfg state obs).val.zLatent
            gvfTargetProbs := Vector.replicate cfg.gvfCount Acorn.V2.LatentActionModel.oneUnit
            externalCumulants := extCum
            trackEvent := trEv }).1 := by
  have hSig := defaultStepSignals_fields cfg state.planner
    (encodeAndRtuLatentCosted cfg state obs).val.zLatent mask
    (r2a2StepSnapshotCosted cfg.wire cfg.r2a2Cfg state.r2a2 ⟨obs, mask, reward, signals⟩).val.1
  unfold step stepCosted stepWithHookCosted stepPlannerWithPrevCosted defaultSmdpHook
    mkSmdpTransitionInput
  rw [hSome]
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.mapSite_val,
    hSig.2.2.1, hSig.2.2.2]
  exact ⟨_, _, rfl⟩

theorem v2WireFactory_init_eq (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    v2WireFactory.init w seed = State.initial (AgentConfig.forWire w) seed := by rfl

theorem v2WireFactory_step_eq (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    v2WireFactory.step w state percept = v2WireStep w state percept := by rfl

theorem v2WireFactory_envelope_eq (w : Acorn.Wire.WireInterface) :
    v2WireFactory.envelope w = v2Envelope w := by rfl

theorem v2WireStep_eq_step (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    v2WireStep w state percept =
      let res := step (AgentConfig.forWire w) state percept.obs percept.reward
        percept.available percept.signals
      (res.1, res.2.1) := by rfl

theorem v2WireFactory_step_legal (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction.Legal percept.available (v2WireFactory.step w state percept).1 := by
  rw [v2WireFactory_step_eq, v2WireStep_eq_step]
  exact step_action_legal (AgentConfig.forWire w) state percept.obs percept.reward
    percept.available percept.signals

theorem step_eq_of_r2a2_and_encodeObs_eq (cfg : AgentConfig) (state : State cfg)
    (obs₁ obs₂ : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount)
    (hR2 : Acorn.R2A2Cap.r2a2CapStep cfg.wire (state.r2a2.toState cfg.wire)
        ⟨obs₁, mask, reward, signals⟩ =
      Acorn.R2A2Cap.r2a2CapStep cfg.wire (state.r2a2.toState cfg.wire)
        ⟨obs₂, mask, reward, signals⟩)
    (hEnc : encodeObs cfg obs₁ = encodeObs cfg obs₂) :
    step cfg state obs₁ reward mask signals =
      step cfg state obs₂ reward mask signals := by
  have hSnap :
      (r2a2StepSnapshotCosted cfg.wire cfg.r2a2Cfg state.r2a2 ⟨obs₁, mask, reward, signals⟩).val =
      (r2a2StepSnapshotCosted cfg.wire cfg.r2a2Cfg state.r2a2
        ⟨obs₂, mask, reward, signals⟩).val := by
    rw [r2a2StepSnapshotCosted_val cfg.wire cfg.r2a2Cfg cfg.r2a2CfgEq,
      r2a2StepSnapshotCosted_val cfg.wire cfg.r2a2Cfg cfg.r2a2CfgEq, hR2]
  have hFwd :
      (encodeAndRtuLatentCosted cfg state obs₁).val =
        (encodeAndRtuLatentCosted cfg state obs₂).val := by
    have hNext := (encodeAndRtuLatent_nextRtuState_eq cfg state obs₁).trans
      ((congrArg (fun x =>
        (Acorn.DiagonalRtu.linearStepCosted .tanh state.rtuParams state.rtuState
          (unitScalarVecToBinary32 x)).val.2) hEnc).trans
      (encodeAndRtuLatent_nextRtuState_eq cfg state obs₂).symm)
    have hLat : (encodeAndRtuLatentCosted cfg state obs₁).val.zLatent =
        (encodeAndRtuLatentCosted cfg state obs₂).val.zLatent := by
      apply Vector.ext
      intro k hk
      change (encodeAndRtuLatentCosted cfg state obs₁).val.zLatent.get ⟨k, hk⟩ =
        (encodeAndRtuLatentCosted cfg state obs₂).val.zLatent.get ⟨k, hk⟩
      rw [encodeAndRtuLatent_zLatent_get cfg state obs₁ ⟨k, hk⟩,
        encodeAndRtuLatent_zLatent_get cfg state obs₂ ⟨k, hk⟩, hEnc]
    cases h1 : (encodeAndRtuLatentCosted cfg state obs₁).val
    cases h2 : (encodeAndRtuLatentCosted cfg state obs₂).val
    rw [h1, h2] at hNext hLat
    dsimp only at hNext hLat
    subst hNext hLat
    rfl
  unfold step stepCosted stepWithHookCosted
  cases state.prevStep <;>
    simp only [CostedWith.bind_val, CostedWith.op_val, hSnap, hFwd]

@[expose] def stepPlannerNoPrevWork (cfg : AgentConfig) (κ : CostsOf AgentSite) : Nat :=
  firstLegalActionWork cfg.maxActions.word.toNat κ +
    (Acorn.V2.SmdpOptionPlanner.smdpPlanBackupsWorkBound cfg.planBudget
      cfg.plannerConfig.model.actionCount cfg.plannerConfig.model.latentDim (κ ∘ AgentSite.smdp) +
      κ .bridgeStep)

@[expose] def stepPlannerWithPrevWork (cfg : AgentConfig) (κ : CostsOf AgentSite) : Nat :=
  firstLegalActionWork cfg.maxActions.word.toNat κ +
    (Library.ofFn.work (κ .visit) cfg.gvfCount (κ .bridgeStep) +
      (Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlanWorkBound cfg.plannerConfig
        (κ ∘ AgentSite.smdp) + κ .bridgeStep))

@[expose] def stepPlannerMaxWork (cfg : AgentConfig) (κ : CostsOf AgentSite) : Nat :=
  max (stepPlannerNoPrevWork cfg κ) (updateRtuWork cfg κ + stepPlannerWithPrevWork cfg κ)

theorem stepPlannerNoPrevCosted_within {HookState : Type} (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (action : Fin cfg.maxActions.word.toNat)
    (sigOut : SmdpStepSignals cfg HookState) (κ : CostsOf AgentSite) :
    (stepPlannerNoPrevCosted cfg planner mask zLatent action sigOut).Within κ
      (stepPlannerNoPrevWork cfg κ) := by
  unfold stepPlannerNoPrevCosted stepPlannerNoPrevWork
  refine CostedWith.bind_within_all (firstLegalActionCosted_within mask κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.mapSite_within
      (Acorn.V2.SmdpOptionPlanner.runSmdpBackupsCosted_within cfg.planBudget _ _ _))
    fun _ => ?_
  exact CostedWith.op_within .bridgeStep _ κ

theorem stepPlannerWithPrevCosted_within {HookState : Type} {signalCount : Nat}
    (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (prev : PrevStep cfg) (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (sigOut : SmdpStepSignals cfg HookState) (signals : Vector Binary32 signalCount)
    (κ : CostsOf AgentSite) :
    (stepPlannerWithPrevCosted cfg planner prev reward mask zLatent sigOut signals).Within κ
      (stepPlannerWithPrevWork cfg κ) := by
  unfold stepPlannerWithPrevCosted stepPlannerWithPrevWork extractExternalCumulantsCosted
  refine CostedWith.bind_within_all (firstLegalActionCosted_within mask κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.mapSite_within
      (Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlanCosted_within planner _ _ _))
    fun _ => ?_
  exact CostedWith.op_within .bridgeStep _ κ

theorem stepCosted_within_of_r2a2 (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount)
    (κ : CostsOf AgentSite) (r2Work : Nat)
    (hR2 : (r2a2StepSnapshotCosted cfg.wire cfg.r2a2Cfg state.r2a2
      ⟨obs, mask, reward, signals⟩).Within κ r2Work) :
    (stepCosted cfg state obs reward mask signals).Within κ
      ((r2Work +
        (encodeAndRtuLatentWork cfg cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars κ +
          (defaultStepSignalsWork cfg κ + (stepPlannerMaxWork cfg κ + κ .stepClose)))) +
        κ .stepClose) := by
  unfold stepCosted stepWithHookCosted defaultSmdpHook
  refine CostedWith.bind_within_all ?_ (fun _ => CostedWith.op_within .stepClose _ κ)
  refine CostedWith.bind_within_all hR2 fun r2Res => ?_
  refine CostedWith.bind_within_all (encodeAndRtuLatentCosted_within cfg state obs κ) fun fwd => ?_
  refine CostedWith.bind_within_all
    (defaultStepSignalsCosted_within cfg state.planner fwd.zLatent mask r2Res.1 κ) fun sigOut => ?_
  cases state.prevStep with
  | none =>
    refine CostedWith.bind_within_all
      ((stepPlannerNoPrevCosted_within cfg state.planner mask fwd.zLatent r2Res.1 sigOut κ).mono
        (Nat.le_max_left _ _))
      fun _ => CostedWith.op_within .stepClose _ κ
  | some prev =>
    have hJoin : (do
        let nextRtuParams ← updateRtuCosted cfg state.rtuParams state.rtuState
          state.planner.stateValue prev fwd.zLatent reward
        let planRes ← stepPlannerWithPrevCosted cfg state.planner prev reward mask fwd.zLatent
          sigOut signals
        let nextState : State cfg :=
          { r2a2 := r2Res.2
            rtuParams := nextRtuParams
            rtuState := fwd.nextRtuState
            planner := planRes.1
            prevStep := some ⟨fwd.zLatent, r2Res.1, sigOut.optionTargetProbs⟩ }
        CostedWith.op .stepClose (r2Res.1, nextState, sigOut.nextHookState, planRes.2)).Within κ
      (updateRtuWork cfg κ + (stepPlannerWithPrevWork cfg κ + κ .stepClose)) := by
      refine CostedWith.bind_within_all
        (updateRtuCosted_within cfg state.rtuParams state.rtuState state.planner.stateValue
          prev fwd.zLatent reward κ) fun _ => ?_
      refine CostedWith.bind_within_all
        (stepPlannerWithPrevCosted_within cfg state.planner prev reward mask fwd.zLatent
          sigOut signals κ) fun _ => ?_
      exact CostedWith.op_within .stepClose _ κ
    refine hJoin.mono ?_
    unfold stepPlannerMaxWork
    have hLe := Nat.le_max_right (stepPlannerNoPrevWork cfg κ)
      (updateRtuWork cfg κ + stepPlannerWithPrevWork cfg κ)
    omega

end Acorn.V2.Agent
