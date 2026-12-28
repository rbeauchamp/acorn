module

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
def stepWithHookFieldsCosted {HookState : Type} (cfg : AgentConfig) (hook : SmdpHook cfg HookState)
    (cslu : Acorn.Cslu.CsluSnapshot cfg.wire)
    (or2 : { s : Acorn.Or2.Or2State // Acorn.Or2.Or2WellFormed cfg.wire s })
    (or3 : { s : Acorn.Or3.Or3State // Acorn.Or3.Or3WellFormed cfg.wire s })
    (rtuParams : Acorn.DiagonalRtu.Params cfg.rtuUnits cfg.obsDim)
    (rtuState : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (prevStep : Option (PrevStep cfg))
    (hookState : HookState)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    AgentCosted (Fin cfg.maxActions.word.toNat × State cfg × HookState × StepReceipt) := do
  let percept : Acorn.Poly.PolyPercept cfg.wire.iface := ⟨obs, mask, reward, signals⟩
  let coreRes ← csluOr2Or3StepSnapshotCosted cfg.wire cfg.csluCfg cslu or2 or3 percept
  let fwd ← encodeAndRtuLatentFieldsCosted cfg rtuParams rtuState obs
  let sigOut ← hook.stepSignalsCosted hookState planner fwd.zLatent mask coreRes.1
  let nextPrev : PrevStep cfg := ⟨fwd.zLatent, coreRes.1, sigOut.optionTargetProbs⟩
  match prevStep with
  | none => do
    let planRes ← stepPlannerNoPrevCosted cfg planner mask fwd.zLatent coreRes.1 sigOut
    let nextState : State cfg :=
      { cslu := coreRes.2.1
        or2 := coreRes.2.2.1
        or3 := coreRes.2.2.2
        rtuParams := rtuParams
        rtuState := fwd.nextRtuState
        planner := planRes.1
        prevStep := some nextPrev }
    CostedWith.op .stepClose (coreRes.1, nextState, sigOut.nextHookState, planRes.2)
  | some prev => do
    let nextRtuParams ← updateRtuCosted cfg rtuParams rtuState planner.stateValue
      prev fwd.zLatent reward
    let planRes ← stepPlannerWithPrevCosted cfg planner prev reward mask fwd.zLatent
      sigOut signals
    let nextState : State cfg :=
      { cslu := coreRes.2.1
        or2 := coreRes.2.2.1
        or3 := coreRes.2.2.2
        rtuParams := nextRtuParams
        rtuState := fwd.nextRtuState
        planner := planRes.1
        prevStep := some nextPrev }
    CostedWith.op .stepClose (coreRes.1, nextState, sigOut.nextHookState, planRes.2)

@[inline]
def stepWithHookCosted {HookState : Type} (cfg : AgentConfig) (hook : SmdpHook cfg HookState)
    (state : State cfg) (hookState : HookState)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    AgentCosted (Fin cfg.maxActions.word.toNat × State cfg × HookState × StepReceipt) :=
  let { cslu, or2, or3, rtuParams, rtuState, planner, prevStep } := state
  stepWithHookFieldsCosted cfg hook cslu or2 or3 rtuParams rtuState planner prevStep
    hookState obs reward mask signals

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
  ⟨[118, 50, 46, 52, 45, 111, 114, 50, 45, 111, 114, 51], by decide⟩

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

theorem stepWithHook_csluOr2Or3_eq {HookState : Type} (cfg : AgentConfig)
    (hook : SmdpHook cfg HookState) (state : State cfg) (hookState : HookState)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    let percept : Acorn.Poly.PolyPercept cfg.wire.iface := ⟨obs, mask, reward, signals⟩
    let rawIn : Acorn.Or3.CsluOr2Or3State cfg.wire :=
      { cslu := state.cslu.toState cfg.wire, or2 := state.or2.val, or3 := state.or3.val }
    let raw := Acorn.Or3.csluOr2Or3Step cfg.wire rawIn percept
    let res := stepWithHook cfg hook state hookState obs reward mask signals
    res.1 = raw.1 ∧
      res.2.1.cslu = (Acorn.Cslu.CsluSnapshot.ofState cfg.wire raw.2.cslu).getD state.cslu ∧
      res.2.1.or2.val = raw.2.or2 ∧
      res.2.1.or3.val = raw.2.or3 := by
  rcases state with ⟨cslu, or2, or3, rtuParams, rtuState, planner, prevStep⟩
  have hCore := csluOr2Or3StepSnapshotCosted_val cfg.wire cfg.csluCfg cfg.csluCfgEq
    cslu or2 or3 ⟨obs, mask, reward, signals⟩
  unfold stepWithHook stepWithHookCosted stepWithHookFieldsCosted
  dsimp only
  cases prevStep with
  | none =>
    simp only [CostedWith.bind_val, CostedWith.op_val]
    exact ⟨hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2⟩
  | some prev =>
    simp only [CostedWith.bind_val, CostedWith.op_val]
    exact ⟨hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2⟩

theorem step_csluOr2Or3_eq (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    let percept : Acorn.Poly.PolyPercept cfg.wire.iface := ⟨obs, mask, reward, signals⟩
    let rawIn : Acorn.Or3.CsluOr2Or3State cfg.wire :=
      { cslu := state.cslu.toState cfg.wire, or2 := state.or2.val, or3 := state.or3.val }
    let raw := Acorn.Or3.csluOr2Or3Step cfg.wire rawIn percept
    let res := step cfg state obs reward mask signals
    res.1 = raw.1 ∧
      res.2.1.cslu = (Acorn.Cslu.CsluSnapshot.ofState cfg.wire raw.2.cslu).getD state.cslu ∧
      res.2.1.or2.val = raw.2.or2 ∧
      res.2.1.or3.val = raw.2.or3 := by
  have h := stepWithHook_csluOr2Or3_eq cfg (defaultSmdpHook cfg) state () obs reward mask signals
  simpa only [step, stepCosted, stepWithHook, CostedWith.bind_val, CostedWith.op_val] using h

theorem step_action_legal (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    Acorn.Poly.PolyAction.Legal mask (step cfg state obs reward mask signals).1 := by
  rw [(step_csluOr2Or3_eq cfg state obs reward mask signals).1]
  exact Acorn.Or3.csluOr2Or3Step_legal cfg.wire
    { cslu := state.cslu.toState cfg.wire, or2 := state.or2.val, or3 := state.or3.val }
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
  rcases state with ⟨cslu, or2, or3, rtuParams, rtuState, planner, prevStep⟩
  unfold stepWithHook stepWithHookCosted stepWithHookFieldsCosted
  dsimp only
  cases prevStep with
  | none =>
    simp only [CostedWith.bind_val, CostedWith.op_val]
    exact (stepPlannerNoPrev_inv cfg planner mask _ _ _).1
  | some prev =>
    simp only [CostedWith.bind_val, CostedWith.op_val]
    exact (stepPlannerWithPrev_inv cfg planner prev reward mask _ _ signals).1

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
  rcases state with ⟨cslu, or2, or3, rtuParams, rtuState, planner, prevStep⟩
  unfold step stepCosted stepWithHookCosted stepWithHookFieldsCosted encodeAndRtuLatentCosted
  dsimp only
  cases prevStep <;> simp only [CostedWith.bind_val, CostedWith.op_val]

theorem step_prevStep_eq (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    let act := (step cfg state obs reward mask signals).1
    let fwd := (encodeAndRtuLatentCosted cfg state obs).val
    (step cfg state obs reward mask signals).2.1.prevStep =
      some ⟨fwd.zLatent, act, v2OptionTargetProbs cfg mask act⟩ := by
  dsimp only
  rcases state with ⟨cslu, or2, or3, rtuParams, rtuState, planner, prevStep⟩
  unfold step stepCosted stepWithHookCosted stepWithHookFieldsCosted defaultSmdpHook
    encodeAndRtuLatentCosted
  dsimp only
  have hSig := (defaultStepSignals_fields cfg planner
    (encodeAndRtuLatentFieldsCosted cfg rtuParams rtuState obs).val.zLatent mask
    (csluOr2Or3StepSnapshotCosted cfg.wire cfg.csluCfg cslu or2 or3
      ⟨obs, mask, reward, signals⟩).val.1).2.1
  cases prevStep <;>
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
  rcases state with ⟨cslu, or2, or3, rtuParams, rtuState, planner, prevStep⟩
  dsimp only at hNone
  subst hNone
  unfold step stepCosted stepWithHookCosted stepWithHookFieldsCosted stepPlannerNoPrevCosted
    encodeAndRtuLatentCosted
  dsimp only
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.mapSite_val]
  refine ⟨_, Acorn.V2.SmdpOptionPlanner.advanceTrack_valid planner.track
    planner.trackValid _ _, rfl⟩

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
  rcases state with ⟨cslu, or2, or3, rtuParams, rtuState, planner, prevStep⟩
  dsimp only at hSome
  subst hSome
  have hSig := defaultStepSignals_fields cfg planner
    (encodeAndRtuLatentFieldsCosted cfg rtuParams rtuState obs).val.zLatent mask
    (csluOr2Or3StepSnapshotCosted cfg.wire cfg.csluCfg cslu or2 or3
      ⟨obs, mask, reward, signals⟩).val.1
  unfold step stepCosted stepWithHookCosted stepWithHookFieldsCosted stepPlannerWithPrevCosted
    defaultSmdpHook mkSmdpTransitionInput encodeAndRtuLatentCosted
  dsimp only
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

theorem step_eq_of_csluOr2Or3_and_encodeObs_eq (cfg : AgentConfig) (state : State cfg)
    (obs₁ obs₂ : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward₁ reward₂ : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount)
    (hCore : Acorn.Or3.csluOr2Or3Step cfg.wire
        { cslu := state.cslu.toState cfg.wire, or2 := state.or2.val, or3 := state.or3.val }
        ⟨obs₁, mask, reward₁, signals⟩ =
      Acorn.Or3.csluOr2Or3Step cfg.wire
        { cslu := state.cslu.toState cfg.wire, or2 := state.or2.val, or3 := state.or3.val }
        ⟨obs₂, mask, reward₂, signals⟩)
    (hEnc : encodeObs cfg obs₁ = encodeObs cfg obs₂)
    (hRew : Bounded32.project Acorn.V2.LatentActionModel.rewardRange reward₁ =
      Bounded32.project Acorn.V2.LatentActionModel.rewardRange reward₂) :
    step cfg state obs₁ reward₁ mask signals =
      step cfg state obs₂ reward₂ mask signals := by
  rcases state with ⟨cslu, or2, or3, rtuParams, rtuState, planner, prevStep⟩
  dsimp only at hCore
  have hSnap :
      (csluOr2Or3StepSnapshotCosted cfg.wire cfg.csluCfg cslu or2 or3
        ⟨obs₁, mask, reward₁, signals⟩).val =
      (csluOr2Or3StepSnapshotCosted cfg.wire cfg.csluCfg cslu or2 or3
        ⟨obs₂, mask, reward₂, signals⟩).val := by
    have h1 := csluOr2Or3StepSnapshotCosted_val cfg.wire cfg.csluCfg cfg.csluCfgEq
      cslu or2 or3 ⟨obs₁, mask, reward₁, signals⟩
    have h2 := csluOr2Or3StepSnapshotCosted_val cfg.wire cfg.csluCfg cfg.csluCfgEq
      cslu or2 or3 ⟨obs₂, mask, reward₂, signals⟩
    dsimp only at h1 h2
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
    · rw [h1.1, h2.1, hCore]
    · rw [h1.2.1, h2.2.1, hCore]
    · rw [h1.2.2.1, h2.2.2.1, hCore]
    · rw [h1.2.2.2, h2.2.2.2, hCore]
  have hFwd :
      (encodeAndRtuLatentFieldsCosted cfg rtuParams rtuState obs₁).val =
        (encodeAndRtuLatentFieldsCosted cfg rtuParams rtuState obs₂).val := by
    let st : State cfg := ⟨cslu, or2, or3, rtuParams, rtuState, planner, prevStep⟩
    have hNext := (encodeAndRtuLatent_nextRtuState_eq cfg st obs₁).trans
      ((congrArg (fun x =>
        (Acorn.DiagonalRtu.linearStepCosted .tanh rtuParams rtuState
          (unitScalarVecToBinary32 x)).val.2) hEnc).trans
      (encodeAndRtuLatent_nextRtuState_eq cfg st obs₂).symm)
    have hLat : (encodeAndRtuLatentCosted cfg st obs₁).val.zLatent =
        (encodeAndRtuLatentCosted cfg st obs₂).val.zLatent := by
      apply Vector.ext
      intro k hk
      change (encodeAndRtuLatentCosted cfg st obs₁).val.zLatent.get ⟨k, hk⟩ =
        (encodeAndRtuLatentCosted cfg st obs₂).val.zLatent.get ⟨k, hk⟩
      rw [encodeAndRtuLatent_zLatent_get cfg st obs₁ ⟨k, hk⟩,
        encodeAndRtuLatent_zLatent_get cfg st obs₂ ⟨k, hk⟩, hEnc]
    dsimp only [encodeAndRtuLatentCosted, st] at hNext hLat
    cases h1 : (encodeAndRtuLatentFieldsCosted cfg rtuParams rtuState obs₁).val
    cases h2 : (encodeAndRtuLatentFieldsCosted cfg rtuParams rtuState obs₂).val
    rw [h1, h2] at hNext hLat
    dsimp only at hNext hLat
    subst hNext hLat
    rfl
  unfold step stepCosted stepWithHookCosted stepWithHookFieldsCosted
  dsimp only
  cases prevStep with
  | none =>
    simp only [CostedWith.bind_val, CostedWith.op_val, hSnap, hFwd]
  | some prev =>
    simp only [CostedWith.bind_val, CostedWith.op_val, hSnap, hFwd]
    have hUpd := updateRtuCosted_val_eq_of_project_eq cfg rtuParams rtuState planner.stateValue
      prev (encodeAndRtuLatentFieldsCosted cfg rtuParams rtuState obs₂).val.zLatent
      reward₁ reward₂ hRew
    have hPlan :
        (stepPlannerWithPrevCosted cfg planner prev reward₁ mask
          (encodeAndRtuLatentFieldsCosted cfg rtuParams rtuState obs₂).val.zLatent
          (defaultSmdpHook cfg |>.stepSignalsCosted () planner
            (encodeAndRtuLatentFieldsCosted cfg rtuParams rtuState obs₂).val.zLatent
            mask (csluOr2Or3StepSnapshotCosted cfg.wire cfg.csluCfg cslu or2 or3
              ⟨obs₂, mask, reward₂, signals⟩).val.1).val signals).val =
        (stepPlannerWithPrevCosted cfg planner prev reward₂ mask
          (encodeAndRtuLatentFieldsCosted cfg rtuParams rtuState obs₂).val.zLatent
          (defaultSmdpHook cfg |>.stepSignalsCosted () planner
            (encodeAndRtuLatentFieldsCosted cfg rtuParams rtuState obs₂).val.zLatent
            mask (csluOr2Or3StepSnapshotCosted cfg.wire cfg.csluCfg cslu or2 or3
              ⟨obs₂, mask, reward₂, signals⟩).val.1).val signals).val := by
      unfold stepPlannerWithPrevCosted mkSmdpTransitionInput
      simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val, hRew]
    rw [hUpd, hPlan]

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

theorem stepCosted_within_of_csluOr2Or3 (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount)
    (κ : CostsOf AgentSite) (coreWork : Nat)
    (hCore : (csluOr2Or3StepSnapshotCosted cfg.wire cfg.csluCfg state.cslu state.or2 state.or3
      ⟨obs, mask, reward, signals⟩).Within κ coreWork) :
    (stepCosted cfg state obs reward mask signals).Within κ
      ((coreWork +
        (encodeAndRtuLatentWork cfg cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars κ +
          (defaultStepSignalsWork cfg κ + (stepPlannerMaxWork cfg κ + κ .stepClose)))) +
        κ .stepClose) := by
  rcases state with ⟨cslu, or2, or3, rtuParams, rtuState, planner, prevStep⟩
  unfold stepCosted stepWithHookCosted stepWithHookFieldsCosted defaultSmdpHook
  dsimp only
  refine CostedWith.bind_within_all ?_ (fun _ => CostedWith.op_within .stepClose _ κ)
  refine CostedWith.bind_within_all hCore fun coreRes => ?_
  refine CostedWith.bind_within_all
    (encodeAndRtuLatentFieldsCosted_within cfg rtuParams rtuState obs κ) fun fwd => ?_
  refine CostedWith.bind_within_all
    (defaultStepSignalsCosted_within cfg planner fwd.zLatent mask coreRes.1 κ) fun sigOut => ?_
  cases prevStep with
  | none =>
    refine CostedWith.bind_within_all
      ((stepPlannerNoPrevCosted_within cfg planner mask fwd.zLatent coreRes.1 sigOut κ).mono
        (Nat.le_max_left _ _))
      fun _ => CostedWith.op_within .stepClose _ κ
  | some prev =>
    have hJoin : (do
        let nextRtuParams ← updateRtuCosted cfg rtuParams rtuState
          planner.stateValue prev fwd.zLatent reward
        let planRes ← stepPlannerWithPrevCosted cfg planner prev reward mask fwd.zLatent
          sigOut signals
        let nextState : State cfg :=
          { cslu := coreRes.2.1
            or2 := coreRes.2.2.1
            or3 := coreRes.2.2.2
            rtuParams := nextRtuParams
            rtuState := fwd.nextRtuState
            planner := planRes.1
            prevStep := some ⟨fwd.zLatent, coreRes.1, sigOut.optionTargetProbs⟩ }
        CostedWith.op .stepClose (coreRes.1, nextState, sigOut.nextHookState, planRes.2)).Within κ
      (updateRtuWork cfg κ + (stepPlannerWithPrevWork cfg κ + κ .stepClose)) := by
      refine CostedWith.bind_within_all
        (updateRtuCosted_within cfg rtuParams rtuState planner.stateValue
          prev fwd.zLatent reward κ) fun _ => ?_
      refine CostedWith.bind_within_all
        (stepPlannerWithPrevCosted_within cfg planner prev reward mask fwd.zLatent
          sigOut signals κ) fun _ => ?_
      exact CostedWith.op_within .stepClose _ κ
    refine hJoin.mono ?_
    unfold stepPlannerMaxWork
    have hLe := Nat.le_max_right (stepPlannerNoPrevWork cfg κ)
      (updateRtuWork cfg κ + stepPlannerWithPrevWork cfg κ)
    omega

end Acorn.V2.Agent
