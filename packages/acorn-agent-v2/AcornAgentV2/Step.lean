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

@[inline]
def chooseWithHookCosted {HookState : Type} {maxTokens maxScalars : Nat}
    (cfg : AgentConfig) (hook : SmdpHook cfg HookState) (state : State cfg)
    (hookState : HookState) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) :
    AgentCosted (ChoiceOutput cfg HookState) := do
  let fwd ← encodeAndForwardCosted cfg state obs
  let hookVals ← hook.actionBonusCosted hookState state.planner fwd.zLatent mask
  let vals ← evalBlendedValuesCosted cfg state fwd.controlFeats fwd.zLatent hookVals
  let sel ← selectBlendedFromValuesCosted cfg state vals.1 vals.2 mask
  let signals ← hook.stepSignalsCosted hookState state.planner fwd.zLatent mask sel.action
  CostedWith.op .chooseClose
    ⟨fwd.rtuFeatsFinite, fwd.nextRtuState, fwd.zLatent, fwd.controlFeats,
      sel.action, sel.behaviorProb, sel.targetProb, sel.nextControlRng, signals⟩

def chooseWithHook {HookState : Type} {maxTokens maxScalars : Nat}
    (cfg : AgentConfig) (hook : SmdpHook cfg HookState) (state : State cfg)
    (hookState : HookState) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) : ChoiceOutput cfg HookState :=
  (chooseWithHookCosted cfg hook state hookState obs mask).val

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
    (choice : ChoiceOutput cfg HookState)
    (extCumulants : Vector Acorn.V2.LatentActionModel.LatentScalar cfg.gvfCount) :
    Acorn.V2.SmdpOptionPlanner.SmdpTransitionInput cfg.modelConfig where
  prevLatent := prev.latent
  action := prev.action
  reward := Bounded32.project Acorn.V2.LatentActionModel.rewardRange reward
  nextLatent := choice.zLatent
  behaviorProb := prev.behaviorProb
  targetProb := prev.targetProb
  optionTargetProbs := prev.optionTargetProbs
  optionTermProbs := choice.signals.optionTermProbs
  optionNextPolicies := choice.signals.optionNextPolicies
  gvfTargetProbs := Vector.replicate cfg.gvfCount prev.targetProb
  externalCumulants := extCumulants
  trackEvent := choice.signals.trackEvent

theorem mkSmdpTransitionInput_aligned {HookState : Type} (cfg : AgentConfig)
    (prev : PrevStep cfg) (reward : Binary32)
    (choice : ChoiceOutput cfg HookState)
    (extCumulants : Vector Acorn.V2.LatentActionModel.LatentScalar cfg.gvfCount) :
    let inp := mkSmdpTransitionInput cfg prev reward choice extCumulants
    inp.prevLatent = prev.latent ∧
    inp.action = prev.action ∧
    inp.nextLatent = choice.zLatent ∧
    inp.behaviorProb = prev.behaviorProb ∧
    inp.targetProb = prev.targetProb ∧
    inp.optionTargetProbs = prev.optionTargetProbs ∧
    inp.optionTermProbs = choice.signals.optionTermProbs ∧
    inp.optionNextPolicies = choice.signals.optionNextPolicies ∧
    inp.gvfTargetProbs = Vector.replicate cfg.gvfCount prev.targetProb ∧
    inp.trackEvent = choice.signals.trackEvent :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def stepPlannerNoPrevCosted {HookState : Type} (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (choice : ChoiceOutput cfg HookState) :
    AgentCosted (Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig × StepReceipt) := do
  let fallback ← firstLegalActionCosted mask
  let nextTrack := Acorn.V2.SmdpOptionPlanner.advanceTrack planner.track
    choice.signals.optionTermProbs choice.signals.trackEvent
  let nextTrackValid := Acorn.V2.SmdpOptionPlanner.advanceTrack_valid planner.track
    planner.trackValid choice.signals.optionTermProbs choice.signals.trackEvent
  let pushedQueries := planner.queries.push cfg.queryCapacityPos ⟨choice.zLatent, choice.action⟩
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
    (choice : ChoiceOutput cfg HookState) (signals : Vector Binary32 signalCount) :
    AgentCosted (Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig × StepReceipt) := do
  let fallback ← firstLegalActionCosted mask
  let extCum ← extractExternalCumulantsCosted cfg signals
  let smdpInput := mkSmdpTransitionInput cfg prev reward choice extCum
  let res ← (Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlanCosted planner
    (v2OptionPolicyWithFallback cfg mask fallback) smdpInput).mapSite AgentSite.smdp
  let receipt : StepReceipt :=
    ⟨res.2.backupsExecuted, .learnCurrent :: List.replicate res.2.backupsExecuted .planBackup⟩
  CostedWith.op .bridgeStep (res.1, receipt)

def learnAndPlanWithHookCosted {HookState : Type} {signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (choice : ChoiceOutput cfg HookState)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    AgentCosted (State cfg × HookState × StepReceipt) := do
  let controlInput : Acorn.RealSwiftTd.ControlStepInput cfg.controlDim cfg.maxActions :=
    { features := choice.controlFeats
      mask := mask
      action := choice.action
      reward := reward
      gamma := cfg.sarsaCfg.td.gamma.value
      targetProb := choice.targetProb.value
      behaviorProb := choice.behaviorProb.value }
  let controlRes ← (state.control.stepCosted controlInput).mapSite AgentSite.control
  let nextPrev : PrevStep cfg :=
    ⟨choice.rtuFeatsFinite, choice.zLatent, choice.action, choice.behaviorProb,
      choice.targetProb, choice.signals.optionTargetProbs⟩
  match state.prevStep with
  | none => do
    let planRes ← stepPlannerNoPrevCosted cfg state.planner mask choice
    let nextState : State cfg :=
      { rtuParams := state.rtuParams
        rtuState := choice.nextRtuState
        trunk := state.trunk
        control := controlRes.1
        planner := planRes.1
        controlRng := choice.nextControlRng
        prevStep := some nextPrev }
    CostedWith.op .learnClose (nextState, choice.signals.nextHookState, planRes.2)
  | some prev => do
    let repRes ← updateTrunkAndRtuCosted cfg state prev controlRes.2.tdError
    let planRes ← stepPlannerWithPrevCosted cfg state.planner prev reward mask choice signals
    let nextState : State cfg :=
      { rtuParams := repRes.1
        rtuState := choice.nextRtuState
        trunk := repRes.2
        control := controlRes.1
        planner := planRes.1
        controlRng := choice.nextControlRng
        prevStep := some nextPrev }
    CostedWith.op .learnClose (nextState, choice.signals.nextHookState, planRes.2)

def learnAndPlanWithHook {HookState : Type} {signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (choice : ChoiceOutput cfg HookState)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) : State cfg × HookState × StepReceipt :=
  (learnAndPlanWithHookCosted cfg state choice reward mask signals).val

@[inline]
def stepWithHookCosted {HookState : Type} {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (hook : SmdpHook cfg HookState) (state : State cfg)
    (hookState : HookState) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    AgentCosted (Fin cfg.maxActions.word.toNat × State cfg × HookState × StepReceipt) := do
  let choice ← chooseWithHookCosted cfg hook state hookState obs mask
  let res ← learnAndPlanWithHookCosted cfg state choice reward mask signals
  CostedWith.op .stepClose (choice.action, res.1, res.2.1, res.2.2)

def stepWithHook {HookState : Type} {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (hook : SmdpHook cfg HookState) (state : State cfg)
    (hookState : HookState) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    Fin cfg.maxActions.word.toNat × State cfg × HookState × StepReceipt :=
  (stepWithHookCosted cfg hook state hookState obs reward mask signals).val

@[inline] def chooseCosted {maxTokens maxScalars : Nat} (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) :
    AgentCosted (ChoiceOutput cfg Unit) :=
  chooseWithHookCosted cfg (defaultSmdpHook cfg) state () obs mask

def choose {maxTokens maxScalars : Nat} (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) : ChoiceOutput cfg Unit :=
  (chooseCosted cfg state obs mask).val

@[inline] def learnAndPlanCosted {signalCount : Nat} (cfg : AgentConfig) (state : State cfg)
    (choice : ChoiceOutput cfg Unit) (reward : Binary32)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    AgentCosted (State cfg × StepReceipt) := do
  let res ← learnAndPlanWithHookCosted cfg state choice reward mask signals
  CostedWith.op .learnClose (res.1, res.2.2)

def learnAndPlan {signalCount : Nat} (cfg : AgentConfig) (state : State cfg)
    (choice : ChoiceOutput cfg Unit) (reward : Binary32)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    State cfg × StepReceipt :=
  (learnAndPlanCosted cfg state choice reward mask signals).val

@[inline] def stepCosted {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    AgentCosted (Fin cfg.maxActions.word.toNat × State cfg × StepReceipt) := do
  let res ← stepWithHookCosted cfg (defaultSmdpHook cfg) state () obs reward mask signals
  CostedWith.op .stepClose (res.1, res.2.1, res.2.2.2)

def step {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    Fin cfg.maxActions.word.toNat × State cfg × StepReceipt :=
  (stepCosted cfg state obs reward mask signals).val

theorem step_eq_stepCosted_val {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    step cfg state obs reward mask signals =
      (stepCosted cfg state obs reward mask signals).val := by rfl

@[expose] def v2AgentId : Acorn.Wire.BoundedBytes Acorn.Wire.maxAgentIdBytes :=
  ⟨[97, 99, 111, 114, 110, 45, 97, 103, 101, 110, 116, 45, 118, 50], by decide⟩

@[expose] def v2BuildId : Acorn.Wire.BoundedBytes Acorn.Wire.maxAgentIdBytes :=
  ⟨[118, 50, 46, 48, 45, 112, 114, 105, 111, 114, 45, 97, 114, 116], by decide⟩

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

theorem chooseWithHook_action_exists_select {HookState : Type} {maxTokens maxScalars : Nat}
    (cfg : AgentConfig) (hook : SmdpHook cfg HookState) (state : State cfg)
    (hookState : HookState) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) :
    ∃ blendedVals : Vector Binary32 cfg.maxActions.word.toNat,
      (chooseWithHook cfg hook state hookState obs mask).action =
        (Acorn.RealSwiftTd.selectMaskedAction blendedVals mask
          state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val).1.action := by
  let fwd := (encodeAndForwardCosted cfg state obs).val
  let hookVals := (hook.actionBonusCosted hookState state.planner fwd.zLatent mask).val
  let vals := (evalBlendedValuesCosted cfg state fwd.controlFeats fwd.zLatent hookVals).val
  refine ⟨vals.2, ?_⟩
  have hAct := selectBlendedFromValues_action_eq cfg state vals.1 vals.2 mask
  simpa only [chooseWithHook, chooseWithHookCosted, CostedWith.bind_val, CostedWith.op_val,
    fwd, hookVals, vals] using hAct

theorem stepWithHook_action_eq_choose {HookState : Type} {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (hook : SmdpHook cfg HookState) (state : State cfg)
    (hookState : HookState) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    (stepWithHook cfg hook state hookState obs reward mask signals).1 =
      (chooseWithHook cfg hook state hookState obs mask).action := by
  simp only [stepWithHook, stepWithHookCosted, chooseWithHook,
    CostedWith.bind_val, CostedWith.op_val]

theorem step_action_eq_choose {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    (step cfg state obs reward mask signals).1 = (choose cfg state obs mask).action := by
  simp only [step, stepCosted, choose, chooseCosted, stepWithHookCosted,
    CostedWith.bind_val, CostedWith.op_val]

theorem step_action_exists_select {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    ∃ blendedVals : Vector Binary32 cfg.maxActions.word.toNat,
      (step cfg state obs reward mask signals).1 =
        (Acorn.RealSwiftTd.selectMaskedAction blendedVals mask
          state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val).1.action := by
  rw [step_action_eq_choose]
  exact chooseWithHook_action_exists_select cfg (defaultSmdpHook cfg) state () obs mask

theorem v2WireStep_eq_step (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    v2WireStep w state percept =
      let res := step (AgentConfig.forWire w) state percept.obs percept.reward
        percept.available percept.signals
      (res.1, res.2.1) := by rfl

theorem v2WireFactory_init_eq (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    v2WireFactory.init w seed = State.initial (AgentConfig.forWire w) seed := by rfl

theorem v2WireFactory_step_eq (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    v2WireFactory.step w state percept = v2WireStep w state percept := by rfl

theorem v2WireFactory_envelope_eq (w : Acorn.Wire.WireInterface) :
    v2WireFactory.envelope w = v2Envelope w := by rfl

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
    (choice : ChoiceOutput cfg HookState) :
    (stepPlannerNoPrevCosted cfg planner mask choice).val.2 =
        ⟨cfg.planBudget, .learnCurrent :: List.replicate cfg.planBudget .planBackup⟩ ∧
      (stepPlannerNoPrevCosted cfg planner mask choice).val.1.stepsApplied = planner.stepsApplied ∧
      (stepPlannerNoPrevCosted cfg planner mask choice).val.1.track =
        Acorn.V2.SmdpOptionPlanner.advanceTrack planner.track
          choice.signals.optionTermProbs choice.signals.trackEvent := by
  unfold stepPlannerNoPrevCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  have hPop : 0 < (planner.queries.push cfg.queryCapacityPos ⟨choice.zLatent, choice.action⟩).populatedCount :=
    Acorn.V2.AmortizedPlanner.QuerySet.push_populatedCount_pos planner.queries
      cfg.queryCapacityPos ⟨choice.zLatent, choice.action⟩
  have hInv := runSmdpBackups_populated_inv cfg.planBudget
    { planner with
      queries := planner.queries.push cfg.queryCapacityPos ⟨choice.zLatent, choice.action⟩
      track := Acorn.V2.SmdpOptionPlanner.advanceTrack planner.track
        choice.signals.optionTermProbs choice.signals.trackEvent
      trackValid := Acorn.V2.SmdpOptionPlanner.advanceTrack_valid planner.track
        planner.trackValid choice.signals.optionTermProbs choice.signals.trackEvent }
    (v2OptionPolicyWithFallback cfg mask (firstLegalActionCosted mask).val) hPop
  exact ⟨by dsimp only [Acorn.V2.SmdpOptionPlanner.runSmdpBackups] at hInv; rw [hInv.1],
    hInv.2.1, hInv.2.2⟩

private theorem stepPlannerWithPrev_inv {HookState : Type} {signalCount : Nat}
    (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (prev : PrevStep cfg) (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (choice : ChoiceOutput cfg HookState) (signals : Vector Binary32 signalCount) :
    (stepPlannerWithPrevCosted cfg planner prev reward mask choice signals).val.2 =
        ⟨cfg.planBudget, .learnCurrent :: List.replicate cfg.planBudget .planBackup⟩ ∧
      (stepPlannerWithPrevCosted cfg planner prev reward mask choice signals).val.1.stepsApplied =
        planner.stepsApplied + 1 ∧
      (stepPlannerWithPrevCosted cfg planner prev reward mask choice signals).val.1.track =
        Acorn.V2.SmdpOptionPlanner.advanceTrack planner.track
          choice.signals.optionTermProbs choice.signals.trackEvent := by
  unfold stepPlannerWithPrevCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  let inp : Acorn.V2.SmdpOptionPlanner.SmdpTransitionInput cfg.plannerConfig.model :=
    mkSmdpTransitionInput cfg prev reward choice (extractExternalCumulantsCosted cfg signals).val
  unfold Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlanCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  let learned := (Acorn.V2.SmdpOptionPlanner.smdpModelLearnCosted planner inp).val
  have hML : learned.stepsApplied = planner.stepsApplied + 1 ∧
      learned.track = Acorn.V2.SmdpOptionPlanner.advanceTrack planner.track
        choice.signals.optionTermProbs choice.signals.trackEvent := by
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

theorem learnAndPlanWithHook_receipt {HookState : Type} {signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (choice : ChoiceOutput cfg HookState)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    (learnAndPlanWithHook cfg state choice reward mask signals).2.2 =
      ⟨cfg.planBudget, .learnCurrent :: List.replicate cfg.planBudget .planBackup⟩ := by
  unfold learnAndPlanWithHook learnAndPlanWithHookCosted
  cases hPrev : state.prevStep with
  | none =>
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    exact (stepPlannerNoPrev_inv cfg state.planner mask choice).1
  | some prev =>
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    exact (stepPlannerWithPrev_inv cfg state.planner prev reward mask choice signals).1

theorem stepWithHook_receipt {HookState : Type} {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (hook : SmdpHook cfg HookState) (state : State cfg)
    (hookState : HookState) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    (stepWithHook cfg hook state hookState obs reward mask signals).2.2.2 =
      ⟨cfg.planBudget, .learnCurrent :: List.replicate cfg.planBudget .planBackup⟩ := by
  unfold stepWithHook stepWithHookCosted
  simp only [CostedWith.bind_val, CostedWith.op_val]
  exact learnAndPlanWithHook_receipt cfg state _ reward mask signals

theorem step_receipt {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    (step cfg state obs reward mask signals).2.2 =
      ⟨cfg.planBudget, .learnCurrent :: List.replicate cfg.planBudget .planBackup⟩ := by
  unfold step stepCosted
  simp only [CostedWith.bind_val, CostedWith.op_val]
  exact stepWithHook_receipt cfg (defaultSmdpHook cfg) state () obs reward mask signals

theorem step_backupsExecuted {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    (step cfg state obs reward mask signals).2.2.backupsExecuted = cfg.planBudget := by
  rw [step_receipt]

theorem step_plansEveryStep {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    UpdateKind.planBackup ∈ (step cfg state obs reward mask signals).2.2.updates := by
  rw [step_receipt]
  exact List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨Nat.ne_of_gt cfg.planBudgetPos, rfl⟩)

private theorem step_state_eq_learnAndPlan {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    (step cfg state obs reward mask signals).2.1 =
      (learnAndPlanWithHookCosted cfg state (choose cfg state obs mask) reward mask signals).val.1 := by
  simp only [step, stepCosted, stepWithHookCosted, choose, chooseCosted,
    CostedWith.bind_val, CostedWith.op_val]

private theorem learnAndPlan_control {HookState : Type} {signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg) (choice : ChoiceOutput cfg HookState)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    (learnAndPlanWithHookCosted cfg state choice reward mask signals).val.1.control =
      (state.control.step
        { features := choice.controlFeats
          mask := mask
          action := choice.action
          reward := reward
          gamma := cfg.sarsaCfg.td.gamma.value
          targetProb := choice.targetProb.value
          behaviorProb := choice.behaviorProb.value }).1 := by
  unfold learnAndPlanWithHookCosted
  cases hPrev : state.prevStep <;>
    simp only [Acorn.RealSwiftTd.RealSwiftSarsaState.step,
      CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]

private theorem learnAndPlan_controlRng {HookState : Type} {signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg) (choice : ChoiceOutput cfg HookState)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    (learnAndPlanWithHookCosted cfg state choice reward mask signals).val.1.controlRng =
      choice.nextControlRng := by
  unfold learnAndPlanWithHookCosted
  cases hPrev : state.prevStep <;>
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]

private theorem learnAndPlan_prevStep {HookState : Type} {signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg) (choice : ChoiceOutput cfg HookState)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    (learnAndPlanWithHookCosted cfg state choice reward mask signals).val.1.prevStep =
      some ⟨choice.rtuFeatsFinite, choice.zLatent, choice.action,
        choice.behaviorProb, choice.targetProb, choice.signals.optionTargetProbs⟩ := by
  unfold learnAndPlanWithHookCosted
  cases hPrev : state.prevStep <;>
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]

private theorem learnAndPlan_stepsApplied {HookState : Type} {signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg) (choice : ChoiceOutput cfg HookState)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    (learnAndPlanWithHookCosted cfg state choice reward mask signals).val.1.planner.stepsApplied =
      (if state.prevStep.isSome then state.planner.stepsApplied + 1
       else state.planner.stepsApplied) := by
  unfold learnAndPlanWithHookCosted
  cases hPrev : state.prevStep with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    exact (stepPlannerNoPrev_inv cfg state.planner mask choice).2.1
  | some prev =>
    simp only [Option.isSome_some, ↓reduceIte,
      CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    exact (stepPlannerWithPrev_inv cfg state.planner prev reward mask choice signals).2.1

private theorem learnAndPlan_track {HookState : Type} {signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg) (choice : ChoiceOutput cfg HookState)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    (learnAndPlanWithHookCosted cfg state choice reward mask signals).val.1.planner.track =
      Acorn.V2.SmdpOptionPlanner.advanceTrack state.planner.track
        choice.signals.optionTermProbs choice.signals.trackEvent := by
  unfold learnAndPlanWithHookCosted
  cases hPrev : state.prevStep with
  | none =>
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    exact (stepPlannerNoPrev_inv cfg state.planner mask choice).2.2
  | some prev =>
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    exact (stepPlannerWithPrev_inv cfg state.planner prev reward mask choice signals).2.2

private theorem learnAndPlan_rtuState {HookState : Type} {signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg) (choice : ChoiceOutput cfg HookState)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    (learnAndPlanWithHookCosted cfg state choice reward mask signals).val.1.rtuState =
      choice.nextRtuState := by
  unfold learnAndPlanWithHookCosted
  cases hPrev : state.prevStep <;>
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]

private theorem learnAndPlan_trunk_none {HookState : Type} {signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg) (choice : ChoiceOutput cfg HookState)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) (hNone : state.prevStep = none) :
    (learnAndPlanWithHookCosted cfg state choice reward mask signals).val.1.trunk = state.trunk := by
  unfold learnAndPlanWithHookCosted
  rw [hNone]
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]

private theorem chooseWithHook_val_of {HookState : Type} {maxTokens maxScalars : Nat}
    (cfg : AgentConfig) (hook : SmdpHook cfg HookState) (state : State cfg)
    (hookState : HookState) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (fwd : ForwardOutput cfg) (hFwd : (encodeAndForwardCosted cfg state obs).val = fwd)
    (hookVals : Option (Vector Binary32 cfg.maxActions.word.toNat))
    (hHook : (hook.actionBonusCosted hookState state.planner fwd.zLatent mask).val = hookVals)
    (sarsaVals blendedVals : Vector Binary32 cfg.maxActions.word.toNat)
    (hVals : (evalBlendedValuesCosted cfg state fwd.controlFeats fwd.zLatent hookVals).val =
      (sarsaVals, blendedVals))
    (selOut : SelectionOutput cfg)
    (hSel : (selectBlendedFromValuesCosted cfg state sarsaVals blendedVals mask).val = selOut) :
    chooseWithHook cfg hook state hookState obs mask =
      ⟨fwd.rtuFeatsFinite, fwd.nextRtuState, fwd.zLatent, fwd.controlFeats,
        selOut.action, selOut.behaviorProb, selOut.targetProb, selOut.nextControlRng,
        (hook.stepSignalsCosted hookState state.planner fwd.zLatent mask selOut.action).val⟩ := by
  unfold chooseWithHook chooseWithHookCosted
  rw [CostedWith.bind_val, hFwd]
  rw [CostedWith.bind_val, hHook]
  rw [CostedWith.bind_val, hVals]
  rw [CostedWith.bind_val, hSel]
  rw [CostedWith.bind_val, CostedWith.op_val]

private theorem choose_eq_mk_of {maxTokens maxScalars : Nat} (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (fwd : ForwardOutput cfg) (hFwd : (encodeAndForwardCosted cfg state obs).val = fwd)
    (hookVals : Option (Vector Binary32 cfg.maxActions.word.toNat))
    (hHook : (defaultActionBonusCosted cfg state.planner fwd.zLatent mask).val = hookVals)
    (sarsaVals : Vector Binary32 cfg.maxActions.word.toNat)
    (hSarsa : (state.control.predictAllCosted fwd.controlFeats).val = sarsaVals)
    (planVals : Vector Binary32 cfg.maxActions.word.toNat)
    (hPlan : (plannerActionValuesCosted cfg state.planner fwd.zLatent).val = planVals)
    (blendedVals : Vector Binary32 cfg.maxActions.word.toNat)
    (hBlend : (blendActionValuesCosted sarsaVals planVals hookVals).val = blendedVals)
    (sel : Acorn.RealSwiftTd.ActionSelection cfg.maxActions × Acorn.Rng.Xoshiro256)
    (hSel : Acorn.RealSwiftTd.selectMaskedAction blendedVals mask
      state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val = sel)
    (tgt : Acorn.V2.LatentActionModel.UnitProb)
    (hTgt : (sarsaTargetProbRawCosted sarsaVals mask cfg.sarsaCfg.targetEpsilon sel.1.action).val =
      tgt) :
    choose cfg state obs mask =
      ⟨fwd.rtuFeatsFinite, fwd.nextRtuState, fwd.zLatent, fwd.controlFeats,
        sel.1.action, sel.1.behaviorProb, tgt, preserveNonZeroRng sel.2 state.controlRng,
        ((defaultSmdpHook cfg).stepSignalsCosted () state.planner fwd.zLatent mask
          sel.1.action).val⟩ :=
  chooseWithHook_val_of cfg (defaultSmdpHook cfg) state () obs mask
    fwd hFwd hookVals hHook sarsaVals blendedVals
    (evalBlendedValues_val_of cfg state fwd.controlFeats fwd.zLatent hookVals
      sarsaVals hSarsa planVals hPlan blendedVals hBlend)
    ⟨sel.1.action, sel.1.behaviorProb, tgt, preserveNonZeroRng sel.2 state.controlRng⟩
    (selectBlendedFromValues_val_of cfg state sarsaVals blendedVals mask sel hSel tgt hTgt)

private theorem choose_eq_mk {maxTokens maxScalars : Nat} (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) :
    let fwd := (encodeAndForwardCosted cfg state obs).val
    let hookVals := (defaultActionBonusCosted cfg state.planner fwd.zLatent mask).val
    let sarsaVals := (state.control.predictAllCosted fwd.controlFeats).val
    let planVals := (plannerActionValuesCosted cfg state.planner fwd.zLatent).val
    let blendedVals := (blendActionValuesCosted sarsaVals planVals hookVals).val
    let sel := Acorn.RealSwiftTd.selectMaskedAction blendedVals mask
      state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val
    let tgt := (sarsaTargetProbRawCosted sarsaVals mask cfg.sarsaCfg.targetEpsilon sel.1.action).val
    choose cfg state obs mask =
      ⟨fwd.rtuFeatsFinite, fwd.nextRtuState, fwd.zLatent, fwd.controlFeats,
        sel.1.action, sel.1.behaviorProb, tgt, preserveNonZeroRng sel.2 state.controlRng,
        ((defaultSmdpHook cfg).stepSignalsCosted () state.planner fwd.zLatent mask
          sel.1.action).val⟩ :=
  choose_eq_mk_of cfg state obs mask _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

theorem step_uniform_projection_of {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount)
    (fwd : ForwardOutput cfg) (hFwd : (encodeAndForwardCosted cfg state obs).val = fwd)
    (hookVals : Option (Vector Binary32 cfg.maxActions.word.toNat))
    (hHook : (defaultActionBonusCosted cfg state.planner fwd.zLatent mask).val = hookVals)
    (sarsaVals : Vector Binary32 cfg.maxActions.word.toNat)
    (hSarsa : (state.control.predictAllCosted fwd.controlFeats).val = sarsaVals)
    (planVals : Vector Binary32 cfg.maxActions.word.toNat)
    (hPlan : (plannerActionValuesCosted cfg state.planner fwd.zLatent).val = planVals)
    (blendedVals : Vector Binary32 cfg.maxActions.word.toNat)
    (hBlend : (blendActionValuesCosted sarsaVals planVals hookVals).val = blendedVals)
    (sel : Acorn.RealSwiftTd.ActionSelection cfg.maxActions × Acorn.Rng.Xoshiro256)
    (hSel : Acorn.RealSwiftTd.selectMaskedAction blendedVals mask
      state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val = sel)
    (tgt : Acorn.V2.LatentActionModel.UnitProb)
    (hTgt : (sarsaTargetProbRawCosted sarsaVals mask cfg.sarsaCfg.targetEpsilon sel.1.action).val =
      tgt) :
    let out := step cfg state obs reward mask signals
    fwd.controlFeats.get ⟨cfg.latentDim, by unfold AgentConfig.controlDim; omega⟩ = Binary32.one ∧
      (∀ j : Fin cfg.latentDim,
        controlLatentRange.Contains
          (fwd.controlFeats.get ⟨j.val, by unfold AgentConfig.controlDim; omega⟩)) ∧
      out.1 = sel.1.action ∧
      out.2.1.control = (state.control.step
        { features := fwd.controlFeats
          mask := mask
          action := sel.1.action
          reward := reward
          gamma := cfg.sarsaCfg.td.gamma.value
          targetProb := tgt.value
          behaviorProb := sel.1.behaviorProb.value }).1 ∧
      out.2.1.controlRng.val = sel.2 ∧
      out.2.1.prevStep =
        some ⟨fwd.rtuFeatsFinite, fwd.zLatent, sel.1.action, sel.1.behaviorProb, tgt,
          v2OptionTargetProbs cfg mask sel.1.action⟩ ∧
      out.2.1.planner.stepsApplied =
        (if state.prevStep.isSome then state.planner.stepsApplied + 1
         else state.planner.stepsApplied) ∧
      (state.prevStep = none → out.2.1.trunk = state.trunk) := by
  intro out
  have hPhiEq : fwd.controlFeats = buildControlFeatures cfg fwd.zLatent := by
    rw [← hFwd]; exact encodeAndForward_controlFeats_eq cfg state obs
  have hChoice := choose_eq_mk_of cfg state obs mask fwd hFwd hookVals hHook sarsaVals hSarsa
    planVals hPlan blendedVals hBlend sel hSel tgt hTgt
  have hSelNz : sel.2 ≠ .zero := by
    rw [← hSel]
    exact selectMaskedAction_rng_nonzero blendedVals mask state.control.epsilon
      cfg.sarsaCfg.targetEpsilon state.controlRng.val state.controlRng.property
  have hState : out.2.1 =
      (learnAndPlanWithHookCosted cfg state (choose cfg state obs mask) reward mask signals).val.1 :=
    step_state_eq_learnAndPlan cfg state obs reward mask signals
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPhiEq]; exact buildControlFeatures_bias_one cfg fwd.zLatent
  · intro j; rw [hPhiEq]; exact buildControlFeatures_latent_bounded cfg fwd.zLatent j
  · change (step cfg state obs reward mask signals).1 = sel.1.action
    rw [step_action_eq_choose, hChoice]
  · rw [hState, learnAndPlan_control, hChoice]
  · rw [hState, learnAndPlan_controlRng, hChoice]
    exact preserveNonZeroRng_of_nonzero sel.2 state.controlRng hSelNz
  · rw [hState, learnAndPlan_prevStep, hChoice]
    have hF := defaultStepSignals_fields cfg state.planner fwd.zLatent mask sel.1.action
    dsimp only at hF
    change some (PrevStep.mk _ _ _ _ _
      (defaultStepSignalsCosted cfg state.planner fwd.zLatent mask
        sel.1.action).val.optionTargetProbs) = _
    rw [hF.2.1]
  · rw [hState, learnAndPlan_stepsApplied]
  · intro hNone
    rw [hState, learnAndPlan_trunk_none cfg state _ reward mask signals hNone]

theorem step_uniform_projection {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    let fwd := (encodeAndForwardCosted cfg state obs).val
    let φ := fwd.controlFeats
    let z := fwd.zLatent
    let hookVals := (defaultActionBonusCosted cfg state.planner z mask).val
    let sarsaVals := (state.control.predictAllCosted φ).val
    let planVals := (plannerActionValuesCosted cfg state.planner z).val
    let blendedVals := (blendActionValuesCosted sarsaVals planVals hookVals).val
    let sel := Acorn.RealSwiftTd.selectMaskedAction blendedVals mask
      state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val
    let tgt := (sarsaTargetProbRawCosted sarsaVals mask cfg.sarsaCfg.targetEpsilon sel.1.action).val
    let out := step cfg state obs reward mask signals
    φ.get ⟨cfg.latentDim, by unfold AgentConfig.controlDim; omega⟩ = Binary32.one ∧
      (∀ j : Fin cfg.latentDim,
        controlLatentRange.Contains (φ.get ⟨j.val, by unfold AgentConfig.controlDim; omega⟩)) ∧
      out.1 = sel.1.action ∧
      out.2.1.control = (state.control.step
        { features := φ
          mask := mask
          action := sel.1.action
          reward := reward
          gamma := cfg.sarsaCfg.td.gamma.value
          targetProb := tgt.value
          behaviorProb := sel.1.behaviorProb.value }).1 ∧
      out.2.1.controlRng.val = sel.2 ∧
      out.2.1.prevStep =
        some ⟨fwd.rtuFeatsFinite, z, sel.1.action, sel.1.behaviorProb, tgt,
          v2OptionTargetProbs cfg mask sel.1.action⟩ ∧
      out.2.1.planner.stepsApplied =
        (if state.prevStep.isSome then state.planner.stepsApplied + 1
         else state.planner.stepsApplied) ∧
      (state.prevStep = none → out.2.1.trunk = state.trunk) :=
  step_uniform_projection_of cfg state obs reward mask signals
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

theorem step_planner_track {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    (step cfg state obs reward mask signals).2.1.planner.track =
      Acorn.V2.SmdpOptionPlanner.advanceTrack state.planner.track (v2OptionTermProbs cfg)
        (defaultTrackEventCosted cfg state.planner
          (encodeAndForwardCosted cfg state obs).val.zLatent).val := by
  have hState := step_state_eq_learnAndPlan cfg state obs reward mask signals
  have hCh := choose_eq_mk cfg state obs mask
  have hF := defaultStepSignals_fields cfg state.planner
    (encodeAndForwardCosted cfg state obs).val.zLatent mask (choose cfg state obs mask).action
  dsimp only at hF
  rw [hState, learnAndPlan_track]
  have hSig : (choose cfg state obs mask).signals =
      (defaultStepSignalsCosted cfg state.planner
        (encodeAndForwardCosted cfg state obs).val.zLatent mask
        (choose cfg state obs mask).action).val := by
    rw [hCh]; rfl
  rw [hSig, hF.1, hF.2.2.1]

theorem step_rtuState_eq {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    (step cfg state obs reward mask signals).2.1.rtuState =
      (encodeAndForwardCosted cfg state obs).val.nextRtuState := by
  rw [step_state_eq_learnAndPlan, learnAndPlan_rtuState]
  simp only [choose, chooseCosted, chooseWithHookCosted, CostedWith.bind_val, CostedWith.op_val]

theorem step_planner_none {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (hNone : state.prevStep = none)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    let out := step cfg state obs reward mask signals
    let z := (encodeAndForwardCosted cfg state obs).val.zLatent
    ∃ (tr : Acorn.V2.LatentActionModel.OptionTrack) (hTr : tr.Valid cfg.optionCount),
      out.2.1.planner =
        (Acorn.V2.SmdpOptionPlanner.runSmdpBackups cfg.planBudget
          { state.planner with
            queries := state.planner.queries.push cfg.queryCapacityPos ⟨z, out.1⟩
            track := tr
            trackValid := hTr }
          (v2OptionPolicy cfg mask)).1 := by
  intro out z
  have hState := step_state_eq_learnAndPlan cfg state obs reward mask signals
  have hCh := choose_eq_mk cfg state obs mask
  have hAct : out.1 = (choose cfg state obs mask).action := step_action_eq_choose cfg state obs reward mask signals
  have hZ : (choose cfg state obs mask).zLatent = z := by rw [hCh]
  refine ⟨Acorn.V2.SmdpOptionPlanner.advanceTrack state.planner.track
      (choose cfg state obs mask).signals.optionTermProbs
      (choose cfg state obs mask).signals.trackEvent,
    Acorn.V2.SmdpOptionPlanner.advanceTrack_valid state.planner.track state.planner.trackValid
      (choose cfg state obs mask).signals.optionTermProbs
      (choose cfg state obs mask).signals.trackEvent, ?_⟩
  rw [hState]
  unfold learnAndPlanWithHookCosted
  rw [hNone]
  simp only [stepPlannerNoPrevCosted, Acorn.V2.SmdpOptionPlanner.runSmdpBackups,
    v2OptionPolicy, v2FirstLegal,
    CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val, hZ, ← hAct]

theorem step_some_transitions {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (prev : PrevStep cfg) (hSome : state.prevStep = some prev)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    let out := step cfg state obs reward mask signals
    let z := (encodeAndForwardCosted cfg state obs).val.zLatent
    let choice := choose cfg state obs mask
    let tdErr := (state.control.step
      { features := choice.controlFeats, mask := mask, action := choice.action, reward := reward,
        gamma := cfg.sarsaCfg.td.gamma.value, targetProb := choice.targetProb.value,
        behaviorProb := choice.behaviorProb.value }).2.tdError
    out.2.1.trunk = (updateTrunkAndRtuCosted cfg state prev tdErr).val.2 ∧
      ∃ (trEv : Acorn.V2.SmdpOptionPlanner.TrackEvent cfg.optionCount),
        out.2.1.planner =
          (Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlan state.planner (v2OptionPolicy cfg mask)
            { prevLatent := prev.latent
              action := prev.action
              reward := Bounded32.project Acorn.V2.LatentActionModel.rewardRange reward
              nextLatent := z
              behaviorProb := prev.behaviorProb
              targetProb := prev.targetProb
              optionTargetProbs := prev.optionTargetProbs
              optionTermProbs := v2OptionTermProbs cfg
              optionNextPolicies := v2OptionNextPolicies cfg mask z
              gvfTargetProbs := Vector.replicate cfg.gvfCount prev.targetProb
              externalCumulants := (extractExternalCumulantsCosted cfg signals).val
              trackEvent := trEv }).1 := by
  intro out z choice tdErr
  have hState := step_state_eq_learnAndPlan cfg state obs reward mask signals
  have hCh := choose_eq_mk cfg state obs mask
  have hSig := defaultStepSignals_fields cfg state.planner z mask (choose cfg state obs mask).action
  dsimp only at hSig
  have hZ : (choose cfg state obs mask).zLatent = z := by rw [hCh]
  have hSigEq : (choose cfg state obs mask).signals =
      (defaultStepSignalsCosted cfg state.planner z mask (choose cfg state obs mask).action).val := by
    rw [hCh]; rfl
  refine ⟨?_, (choose cfg state obs mask).signals.trackEvent, ?_⟩
  · rw [hState]; unfold learnAndPlanWithHookCosted; rw [hSome]
    simp only [Acorn.RealSwiftTd.RealSwiftSarsaState.step, CostedWith.bind_val,
      CostedWith.mapSite_val, CostedWith.op_val, tdErr, choice]
  · rw [hState]; unfold learnAndPlanWithHookCosted; rw [hSome]
    simp only [stepPlannerWithPrevCosted, mkSmdpTransitionInput,
      Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlan, v2OptionPolicy, v2FirstLegal,
      CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    rw [hZ, hSigEq, hSig.2.2.1, hSig.2.2.2]
    rfl

theorem step_rtuParams_none {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (hNone : state.prevStep = none)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    (step cfg state obs reward mask signals).2.1.rtuParams = state.rtuParams := by
  rw [step_state_eq_learnAndPlan]
  unfold learnAndPlanWithHookCosted
  rw [hNone]
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]

theorem step_rtuParams_some {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (prev : PrevStep cfg) (hSome : state.prevStep = some prev)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    let choice := choose cfg state obs mask
    let tdErr := (state.control.step
      { features := choice.controlFeats, mask := mask, action := choice.action, reward := reward,
        gamma := cfg.sarsaCfg.td.gamma.value, targetProb := choice.targetProb.value,
        behaviorProb := choice.behaviorProb.value }).2.tdError
    (step cfg state obs reward mask signals).2.1.rtuParams =
      (updateTrunkAndRtuCosted cfg state prev tdErr).val.1 := by
  rw [step_state_eq_learnAndPlan]
  unfold learnAndPlanWithHookCosted
  rw [hSome]
  simp only [Acorn.RealSwiftTd.RealSwiftSarsaState.step, CostedWith.bind_val,
    CostedWith.mapSite_val, CostedWith.op_val]

theorem v2WireStep_uniform_projection (w : Acorn.Wire.WireInterface)
    (state : WireState w) (percept : Acorn.Poly.PolyPercept w.iface) :
    let cfg := AgentConfig.forWire w
    let mask : Acorn.Poly.ActionMask cfg.maxActions := percept.available
    let fwd := (encodeAndForwardCosted cfg state percept.obs).val
    let φ := fwd.controlFeats
    let z := fwd.zLatent
    let hookVals := (defaultActionBonusCosted cfg state.planner z mask).val
    let sarsaVals := (state.control.predictAllCosted φ).val
    let planVals := (plannerActionValuesCosted cfg state.planner z).val
    let blendedVals := (blendActionValuesCosted sarsaVals planVals hookVals).val
    let sel := Acorn.RealSwiftTd.selectMaskedAction blendedVals mask
      state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val
    let tgt := (sarsaTargetProbRawCosted sarsaVals mask cfg.sarsaCfg.targetEpsilon sel.1.action).val
    let out := v2WireStep w state percept
    φ.get ⟨cfg.latentDim, by unfold AgentConfig.controlDim; omega⟩ = Binary32.one ∧
      (∀ j : Fin cfg.latentDim,
        controlLatentRange.Contains (φ.get ⟨j.val, by unfold AgentConfig.controlDim; omega⟩)) ∧
      out.1 = sel.1.action ∧
      out.2.control = (state.control.step
        { features := φ
          mask := mask
          action := sel.1.action
          reward := percept.reward
          gamma := cfg.sarsaCfg.td.gamma.value
          targetProb := tgt.value
          behaviorProb := sel.1.behaviorProb.value }).1 ∧
      out.2.controlRng.val = sel.2 ∧
      out.2.prevStep =
        some ⟨fwd.rtuFeatsFinite, z, sel.1.action, sel.1.behaviorProb, tgt,
          v2OptionTargetProbs cfg mask sel.1.action⟩ ∧
      out.2.planner.stepsApplied =
        (if state.prevStep.isSome then state.planner.stepsApplied + 1
         else state.planner.stepsApplied) ∧
      (state.prevStep = none → out.2.trunk = state.trunk) := by
  intro cfg mask fwd φ z hookVals sarsaVals planVals blendedVals sel tgt out
  exact step_uniform_projection_of cfg state percept.obs percept.reward mask percept.signals
    fwd rfl hookVals rfl sarsaVals rfl planVals rfl blendedVals rfl sel rfl tgt rfl

theorem v2WireStep_eq_of_encodeObs_eq (w : Acorn.Wire.WireInterface) (state : WireState w)
    (obs₁ obs₂ : Acorn.Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars)
    (mask : Acorn.Poly.ActionMask w.iface.maxActions) (reward : Binary32)
    (signals : Vector Binary32 w.iface.signalCount)
    (hEnc : encodeObs (AgentConfig.forWire w) obs₁ = encodeObs (AgentConfig.forWire w) obs₂) :
    v2WireStep w state ⟨obs₁, mask, reward, signals⟩ =
      v2WireStep w state ⟨obs₂, mask, reward, signals⟩ := by
  let cfg := AgentConfig.forWire w
  have hFeats : (encodeAndRtuCosted cfg state obs₁).val.1 =
      (encodeAndRtuCosted cfg state obs₂).val.1 := by
    apply Vector.ext
    intro i hi
    change ((encodeAndRtuCosted cfg state obs₁).val.1).get ⟨i, hi⟩ =
      ((encodeAndRtuCosted cfg state obs₂).val.1).get ⟨i, hi⟩
    rw [encodeAndRtu_feats_get, encodeAndRtu_feats_get, hEnc]
  have hRtuF : (encodeAndForwardCosted cfg state obs₁).val.rtuFeatsFinite =
      (encodeAndForwardCosted cfg state obs₂).val.rtuFeatsFinite := by
    apply Vector.ext
    intro i hi
    change (encodeAndForwardCosted cfg state obs₁).val.rtuFeatsFinite.get ⟨i, hi⟩ =
      (encodeAndForwardCosted cfg state obs₂).val.rtuFeatsFinite.get ⟨i, hi⟩
    rw [encodeAndForward_rtuFeatsFinite_get, encodeAndForward_rtuFeatsFinite_get, hFeats]
  have hNextRtu : (encodeAndForwardCosted cfg state obs₁).val.nextRtuState =
      (encodeAndForwardCosted cfg state obs₂).val.nextRtuState := by
    rw [encodeAndForward_nextRtuState_eq, encodeAndForward_nextRtuState_eq,
      encodeAndRtu_nextRtuState_eq, encodeAndRtu_nextRtuState_eq, hEnc]
  have hZ : (encodeAndForwardCosted cfg state obs₁).val.zLatent =
      (encodeAndForwardCosted cfg state obs₂).val.zLatent := by
    apply Vector.ext
    intro k hk
    change (encodeAndForwardCosted cfg state obs₁).val.zLatent.get ⟨k, hk⟩ =
      (encodeAndForwardCosted cfg state obs₂).val.zLatent.get ⟨k, hk⟩
    rw [encodeAndForward_zLatent_get, encodeAndForward_zLatent_get, hFeats]
  have hPhi : (encodeAndForwardCosted cfg state obs₁).val.controlFeats =
      (encodeAndForwardCosted cfg state obs₂).val.controlFeats := by
    rw [encodeAndForward_controlFeats_eq, encodeAndForward_controlFeats_eq, hZ]
  have hChoice : (chooseWithHookCosted cfg (defaultSmdpHook cfg) state () obs₁ mask).val =
      (chooseWithHookCosted cfg (defaultSmdpHook cfg) state () obs₂ mask).val := by
    simp only [chooseWithHookCosted, CostedWith.bind_val, CostedWith.op_val]
    rw [hRtuF, hNextRtu, hZ, hPhi]
  simp only [v2WireStep, step, stepCosted, stepWithHookCosted, CostedWith.bind_val,
    CostedWith.op_val]
  rw [hChoice]

@[expose] def stepPlannerWork (cfg : AgentConfig) (κ : CostsOf AgentSite) : Nat :=
  firstLegalActionWork cfg.maxActions.word.toNat κ +
    (Library.ofFn.work (κ .visit) cfg.gvfCount (κ .bridgeStep) +
      (Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlanWorkBound cfg.plannerConfig (fun s => κ (.smdp s)) +
        κ .bridgeStep))

theorem stepPlannerNoPrevCosted_within {HookState : Type} (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (choice : ChoiceOutput cfg HookState) (κ : CostsOf AgentSite) :
    (stepPlannerNoPrevCosted cfg planner mask choice).Within κ (stepPlannerWork cfg κ) := by
  unfold stepPlannerNoPrevCosted stepPlannerWork
    Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlanWorkBound
  refine CostedWith.bind_within_all (firstLegalActionCosted_within mask κ) fun fallback => ?_
  have hRun := CostedWith.bind_mapSite_within_all
    (f := AgentSite.smdp)
    (Acorn.V2.SmdpOptionPlanner.runSmdpBackupsCosted_within cfg.planBudget
      { planner with
        queries := planner.queries.push cfg.queryCapacityPos ⟨choice.zLatent, choice.action⟩
        track := Acorn.V2.SmdpOptionPlanner.advanceTrack planner.track
          choice.signals.optionTermProbs choice.signals.trackEvent
        trackValid := Acorn.V2.SmdpOptionPlanner.advanceTrack_valid planner.track
          planner.trackValid choice.signals.optionTermProbs choice.signals.trackEvent }
      (v2OptionPolicyWithFallback cfg mask fallback) (fun s => κ (.smdp s)))
    (fun planned => CostedWith.op_within .bridgeStep
      (planned.1, StepReceipt.mk planned.2 (.learnCurrent :: List.replicate planned.2 .planBackup)) κ)
  exact hRun.mono (by simp only [AgentConfig.plannerConfig, AgentConfig.modelConfig]; omega)

theorem stepPlannerWithPrevCosted_within {HookState : Type} {signalCount : Nat}
    (cfg : AgentConfig)
    (planner : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig)
    (prev : PrevStep cfg) (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (choice : ChoiceOutput cfg HookState) (signals : Vector Binary32 signalCount)
    (κ : CostsOf AgentSite) :
    (stepPlannerWithPrevCosted cfg planner prev reward mask choice signals).Within κ
      (stepPlannerWork cfg κ) := by
  unfold stepPlannerWithPrevCosted stepPlannerWork extractExternalCumulantsCosted
  refine CostedWith.bind_within_all (firstLegalActionCosted_within mask κ) fun fallback => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) fun extCum => ?_
  exact CostedWith.bind_mapSite_within_all
    (Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlanCosted_within planner
      (v2OptionPolicyWithFallback cfg mask fallback)
      (mkSmdpTransitionInput cfg prev reward choice extCum) (fun s => κ (.smdp s)))
    fun _ => CostedWith.op_within .bridgeStep _ κ

theorem chooseCosted_within_of {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (κ : CostsOf AgentSite) (selBound : Nat)
    (hSel : ∀ vals : Vector Binary32 cfg.maxActions.word.toNat,
      (Acorn.RealSwiftTd.selectMaskedActionCosted vals mask
        state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val).Within
        (fun s => κ (.control s)) selBound) :
    (chooseCosted cfg state obs mask).Within κ
      (encodeAndForwardWork cfg maxTokens maxScalars κ +
        (defaultActionBonusWork cfg κ + (selectPolicyWork cfg κ selBound +
          (defaultStepSignalsWork cfg κ + κ .chooseClose)))) := by
  unfold chooseCosted chooseWithHookCosted defaultSmdpHook selectPolicyWork
  refine CostedWith.Within.mono
    (a := encodeAndForwardWork cfg maxTokens maxScalars κ +
      (defaultActionBonusWork cfg κ +
        ((Library.vectorMap.work (κ (.control CostSite.visit)) cfg.maxActions.word.toNat
            (Acorn.RealSwiftTd.dotReduceWork (fun s => κ (.control s)) cfg.controlDim) +
          (plannerActionValuesWork cfg κ +
            (Library.ofFn.work (κ .visit) cfg.maxActions.word.toNat (κ .bridgeStep) +
              κ .bridgeStep))) +
          ((selBound + (sarsaTargetProbWork cfg.maxActions.word.toNat (fun s => κ (.control s)) +
              κ .bridgeStep)) +
            (defaultStepSignalsWork cfg κ + κ .chooseClose))))) ?_ (by omega)
  refine CostedWith.bind_within_all (encodeAndForwardCosted_within cfg state obs κ) fun fwd => ?_
  refine CostedWith.bind_within_all
    (defaultActionBonusCosted_within cfg state.planner fwd.zLatent mask κ) fun hookVals => ?_
  refine CostedWith.bind_within_all
    (evalBlendedValuesCosted_within cfg state fwd.controlFeats fwd.zLatent hookVals κ)
    fun vals => ?_
  refine CostedWith.bind_within_all
    (selectBlendedFromValuesCosted_within_of cfg state vals.1 vals.2 mask κ selBound (hSel vals.2))
    fun sel => ?_
  exact CostedWith.bind_within_all
    (defaultStepSignalsCosted_within cfg state.planner fwd.zLatent mask sel.action κ) fun _ =>
    CostedWith.op_within .chooseClose _ κ

theorem learnAndPlanWithHookCosted_within_of {HookState : Type} {signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg) (choice : ChoiceOutput cfg HookState)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) (κ : CostsOf AgentSite) (ctrlBound : Nat)
    (hCtrl : ∀ inp : Acorn.RealSwiftTd.ControlStepInput cfg.controlDim cfg.maxActions,
      (state.control.stepCosted inp).Within (fun s => κ (.control s)) ctrlBound) :
    (learnAndPlanWithHookCosted cfg state choice reward mask signals).Within κ
      (ctrlBound + (updateTrunkAndRtuWork cfg κ + (stepPlannerWork cfg κ + κ .learnClose))) := by
  unfold learnAndPlanWithHookCosted
  refine CostedWith.bind_mapSite_within_all (hCtrl _) fun controlRes => ?_
  cases hPrev : state.prevStep with
  | none =>
    refine (CostedWith.bind_within_all
      (stepPlannerNoPrevCosted_within cfg state.planner mask choice κ)
      fun _ => CostedWith.op_within .learnClose _ κ).mono (by omega)
  | some prev =>
    refine CostedWith.bind_within_all
      (updateTrunkAndRtuCosted_within cfg state prev controlRes.2.tdError κ) fun _ => ?_
    exact CostedWith.bind_within_all
      (stepPlannerWithPrevCosted_within cfg state.planner prev reward mask choice signals κ)
      fun _ => CostedWith.op_within .learnClose _ κ

theorem stepCosted_within_of {maxTokens maxScalars signalCount : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) (κ : CostsOf AgentSite)
    (selBound ctrlBound : Nat)
    (hSel : ∀ vals : Vector Binary32 cfg.maxActions.word.toNat,
      (Acorn.RealSwiftTd.selectMaskedActionCosted vals mask
        state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val).Within
        (fun s => κ (.control s)) selBound)
    (hCtrl : ∀ inp : Acorn.RealSwiftTd.ControlStepInput cfg.controlDim cfg.maxActions,
      (state.control.stepCosted inp).Within (fun s => κ (.control s)) ctrlBound) :
    (stepCosted cfg state obs reward mask signals).Within κ
      ((encodeAndForwardWork cfg maxTokens maxScalars κ +
        (defaultActionBonusWork cfg κ + (selectPolicyWork cfg κ selBound +
          (defaultStepSignalsWork cfg κ + κ .chooseClose)))) +
        ((ctrlBound + (updateTrunkAndRtuWork cfg κ + (stepPlannerWork cfg κ + κ .learnClose))) +
          κ .stepClose) + κ .stepClose) := by
  unfold stepCosted stepWithHookCosted
  have hMain :
      (do
        let choice ← chooseWithHookCosted cfg (defaultSmdpHook cfg) state () obs mask
        let res ← learnAndPlanWithHookCosted cfg state choice reward mask signals
        CostedWith.op .stepClose (choice.action, res.1, res.2.1, res.2.2)).Within κ
      ((encodeAndForwardWork cfg maxTokens maxScalars κ +
        (defaultActionBonusWork cfg κ + (selectPolicyWork cfg κ selBound +
          (defaultStepSignalsWork cfg κ + κ .chooseClose)))) +
        ((ctrlBound + (updateTrunkAndRtuWork cfg κ + (stepPlannerWork cfg κ + κ .learnClose))) +
          κ .stepClose)) :=
    CostedWith.bind_within_all
      (chooseCosted_within_of cfg state obs mask κ selBound hSel) fun choice =>
      CostedWith.bind_within_all
        (learnAndPlanWithHookCosted_within_of cfg state choice reward mask signals κ ctrlBound hCtrl)
        fun _ => CostedWith.op_within .stepClose _ κ
  exact CostedWith.bind_within_all hMain fun _ => CostedWith.op_within .stepClose _ κ

end Acorn.V2.Agent
