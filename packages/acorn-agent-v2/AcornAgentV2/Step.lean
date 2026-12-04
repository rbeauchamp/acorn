module

public import AcornContracts.Conversion
public import AcornContracts.Poly
public import AcornContracts.Portable
public import AcornContracts.Wire.Session
public import AcornAgentV2.Config
public import AcornAgentV2.Encoder
public import AcornAgentV2.State
public import AcornAgentV2.Backward

public section

namespace Acorn.V2.Agent

structure SmdpStepSignals (cfg : AgentConfig) (HookState : Type) where
  nextHookState : HookState
  nextTrack : Acorn.V2.LatentActionModel.OptionTrack
  nextTrackValid : nextTrack.Valid cfg.optionCount
  optionTargetProbs : Vector Acorn.V2.LatentActionModel.UnitProb cfg.optionCount
  optionContinuations : Vector Acorn.V2.LatentActionModel.UnitProb cfg.optionCount

structure SmdpHook (cfg : AgentConfig) (HookState : Type) where
  initial : HookState
  actionBonusCosted : HookState → Acorn.V2.AmortizedPlanner.PlannerState cfg.plannerConfig →
    Acorn.V2.LatentActionModel.LatentVec cfg.latentDim →
    Acorn.Poly.ActionMask cfg.maxActions →
    AgentCosted (Option (Vector Binary32 cfg.maxActions.word.toNat))
  stepSignalsCosted : HookState → Acorn.V2.AmortizedPlanner.PlannerState cfg.plannerConfig →
    Acorn.V2.LatentActionModel.LatentVec cfg.latentDim →
    Fin cfg.maxActions.word.toNat →
    AgentCosted (SmdpStepSignals cfg HookState)

def defaultSmdpHook (cfg : AgentConfig) : SmdpHook cfg Unit where
  initial := ()
  actionBonusCosted _ _ _ _ := CostedWith.op .smdpHook none
  stepSignalsCosted _ _ _ _ :=
    CostedWith.op .smdpHook
      { nextHookState := ()
        nextTrack := .idle
        nextTrackValid := trivial
        optionTargetProbs := Vector.replicate cfg.optionCount Acorn.V2.LatentActionModel.zeroUnit
        optionContinuations := Vector.replicate cfg.optionCount Acorn.V2.LatentActionModel.zeroUnit }

inductive UpdateKind where
  | learnCurrent
  | planBackup
  deriving DecidableEq, Repr

structure StepReceipt where
  backupsExecuted : Nat
  updates : List UpdateKind
  deriving DecidableEq, Repr

structure ForwardOutput (cfg : AgentConfig) where
  rtuFeats32 : Vector Binary32 cfg.rtuFeatureDim
  rtuFeatsFinite : Vector Acorn.DiagonalRtu.Finite32 cfg.rtuFeatureDim
  nextRtuState : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim
  zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim
  controlFeats : Vector Binary32 cfg.controlDim

structure SelectionOutput (cfg : AgentConfig) where
  action : Fin cfg.maxActions.word.toNat
  behaviorProb : Acorn.V2.LatentActionModel.UnitProb
  targetProb : Acorn.V2.LatentActionModel.UnitProb
  nextControlRng : Acorn.CompactTrunk.NonZeroXoshiro

structure ChoiceOutput (cfg : AgentConfig) (HookState : Type) where
  rtuFeatsFinite : Vector Acorn.DiagonalRtu.Finite32 cfg.rtuFeatureDim
  nextRtuState : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim
  zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim
  controlFeats : Vector Binary32 cfg.controlDim
  action : Fin cfg.maxActions.word.toNat
  behaviorProb : Acorn.V2.LatentActionModel.UnitProb
  targetProb : Acorn.V2.LatentActionModel.UnitProb
  nextControlRng : Acorn.CompactTrunk.NonZeroXoshiro
  signals : SmdpStepSignals cfg HookState

@[expose] def half64 : Binary64 := ⟨0x3fe0000000000000⟩

@[expose] def preserveNonZeroRng (raw : Rng.Xoshiro256)
    (fallback : Acorn.CompactTrunk.NonZeroXoshiro) : Acorn.CompactTrunk.NonZeroXoshiro :=
  if h : raw = .zero then fallback else ⟨raw, h⟩

@[expose] def controlFeatureEntry (cfg : AgentConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) (idx : Fin cfg.controlDim) :
    Binary32 :=
  if h : idx.val < cfg.latentDim then
    (Bounded32.project controlLatentRange
      ((zLatent.get ⟨idx.val, h⟩).value.mul controlLatentScale32)).value
  else
    Binary32.one

@[expose] def buildControlFeatures (cfg : AgentConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) :
    Vector Binary32 cfg.controlDim :=
  Vector.ofFn (controlFeatureEntry cfg zLatent)

def buildControlFeaturesCosted (cfg : AgentConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) :
    AgentCosted (Vector Binary32 cfg.controlDim) :=
  CostedWith.ofFn fun idx : Fin cfg.controlDim =>
    CostedWith.op .bridgeStep (controlFeatureEntry cfg zLatent idx)

theorem buildControlFeaturesCosted_val (cfg : AgentConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) :
    (buildControlFeaturesCosted cfg zLatent).val = buildControlFeatures cfg zLatent := by
  simp only [buildControlFeaturesCosted, buildControlFeatures, CostedWith.ofFn_val, CostedWith.op_val]

theorem buildControlFeatures_bias_one (cfg : AgentConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) :
    (buildControlFeatures cfg zLatent).get
        ⟨cfg.latentDim, by unfold AgentConfig.controlDim; omega⟩ = Binary32.one := by
  have hDim : cfg.latentDim < cfg.controlDim := by unfold AgentConfig.controlDim; omega
  change (Vector.ofFn (controlFeatureEntry cfg zLatent))[cfg.latentDim]'hDim = Binary32.one
  rw [Vector.getElem_ofFn]
  simp only [controlFeatureEntry, Nat.lt_irrefl, ↓reduceDIte]

theorem buildControlFeatures_latent_bounded (cfg : AgentConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) (j : Fin cfg.latentDim) :
    controlLatentRange.Contains
      ((buildControlFeatures cfg zLatent).get ⟨j.val, by unfold AgentConfig.controlDim; omega⟩) := by
  have hDim : j.val < cfg.controlDim := by unfold AgentConfig.controlDim; omega
  change controlLatentRange.Contains ((Vector.ofFn (controlFeatureEntry cfg zLatent))[j.val]'hDim)
  rw [Vector.getElem_ofFn]
  simp only [controlFeatureEntry, j.isLt, ↓reduceDIte]
  exact (Bounded32.project controlLatentRange _).legal

def concatRtuOutCosted (cfg : AgentConfig)
    (out : Acorn.DiagonalRtu.LinearStepOutput cfg.rtuUnits) :
    AgentCosted (Vector Binary32 cfg.rtuFeatureDim) :=
  CostedWith.ofFn fun idx : Fin cfg.rtuFeatureDim =>
    let v :=
      if h : idx.val < cfg.rtuUnits then
        out.out1[idx.val]'h
      else
        out.out2[idx.val - cfg.rtuUnits]'(by
          have hLt := idx.isLt
          unfold AgentConfig.rtuFeatureDim at hLt
          omega)
    CostedWith.op .bridgeStep v

def toFiniteRtuFeatsCosted {n : Nat} (xs : Vector Binary32 n) :
    AgentCosted (Vector Acorn.DiagonalRtu.Finite32 n) :=
  CostedWith.ofFn fun idx : Fin n =>
    CostedWith.op .bridgeStep (Acorn.DiagonalRtu.Finite32.orFallback .zero (xs.get idx))

def clampLatentCosted (cfg : AgentConfig) (raw : Vector Binary32 cfg.latentDim) :
    AgentCosted (Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) :=
  CostedWith.ofFn fun idx : Fin cfg.latentDim =>
    CostedWith.op .bridgeStep
      (Bounded32.project Acorn.Poly.unitSigned (Portable.tanh (raw.get idx)))

def encodeAndRtuCosted {maxTokens maxScalars : Nat} (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    AgentCosted
      (Vector Binary32 cfg.rtuFeatureDim ×
        Vector Acorn.DiagonalRtu.Finite32 cfg.rtuFeatureDim ×
        Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim) := do
  let obsVec ← encodeObsCosted cfg obs
  let obs32 := unitScalarVecToBinary32 obsVec
  let rtuStep ← (Acorn.DiagonalRtu.linearStepCosted .tanh state.rtuParams state.rtuState obs32).mapSite
    AgentSite.rtu
  let rtuFeats32 ← concatRtuOutCosted cfg rtuStep.1
  let rtuFeatsFinite ← toFiniteRtuFeatsCosted rtuFeats32
  CostedWith.op .bridgeStep (rtuFeats32, rtuFeatsFinite, rtuStep.2)

def encodeAndForwardCosted {maxTokens maxScalars : Nat} (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    AgentCosted (ForwardOutput cfg) := do
  let rtuRes ← encodeAndRtuCosted cfg state obs
  let cache ← (Acorn.CompactTrunk.forwardWithCacheCosted cfg.trunkCfg state.trunk rtuRes.1).mapSite
    AgentSite.trunk
  let zLatent ← clampLatentCosted cfg cache.output
  let controlFeats ← buildControlFeaturesCosted cfg zLatent
  CostedWith.op .bridgeStep ⟨rtuRes.1, rtuRes.2.1, rtuRes.2.2, zLatent, controlFeats⟩

def plannerActionValuesCosted (cfg : AgentConfig)
    (planner : Acorn.V2.AmortizedPlanner.PlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) :
    AgentCosted (Vector Binary32 cfg.maxActions.word.toNat) :=
  CostedWith.ofFn fun a : Fin cfg.maxActions.word.toNat =>
    CostedWith.bind
      ((planner.actionValues.get a).evalCosted zLatent |>.mapSite AgentSite.planner)
      fun v => CostedWith.op .bridgeStep v.value

def blendActionValuesCosted {n : Nat}
    (sarsaVals planVals : Vector Binary32 n)
    (hookVals : Option (Vector Binary32 n)) :
    AgentCosted (Vector Binary32 n) :=
  CostedWith.ofFn fun a : Fin n =>
    let base64 := half64.mul
      ((Conversion.widen (sarsaVals.get a)).add (Conversion.widen (planVals.get a)))
    let total64 :=
      match hookVals with
      | none => base64
      | some bonus => base64.add (Conversion.widen (bonus.get a))
    CostedWith.op .bridgeStep (Conversion.narrow total64)

def sarsaTargetProbRawCosted {maxActions : Word.Count}
    (sarsaVals : Vector Binary32 maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask maxActions)
    (targetEpsilon : Bounded32 Acorn.Poly.unitInterval)
    (action : Fin maxActions.word.toNat) :
    CostedWith Acorn.RealSwiftTd.RealTdSite (Bounded32 Acorn.Poly.unitInterval) := do
  let legal ← Acorn.RealSwiftTd.legalActionsCosted mask
  let cands ← Acorn.RealSwiftTd.maskedCandidatesCosted sarsaVals legal
  let legalCount ← CostedWith.length legal
  let greedyCount ← CostedWith.length cands
  let inCands ← CostedWith.foldl
    (fun found a => CostedWith.op .compare (found || (a == action))) false cands
  CostedWith.op .policyOp
    (Acorn.RealSwiftTd.maskedActionProb targetEpsilon legalCount greedyCount
      mask.allowed[action] inCands)

def evalBlendedValuesCosted (cfg : AgentConfig) (state : State cfg)
    (controlFeats : Vector Binary32 cfg.controlDim)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (hookVals : Option (Vector Binary32 cfg.maxActions.word.toNat)) :
    AgentCosted (Vector Binary32 cfg.maxActions.word.toNat × Vector Binary32 cfg.maxActions.word.toNat) := do
  let sarsaVals ← (state.control.predictAllCosted controlFeats).mapSite AgentSite.control
  let planVals ← plannerActionValuesCosted cfg state.planner zLatent
  let blendedVals ← blendActionValuesCosted sarsaVals planVals hookVals
  CostedWith.op .bridgeStep (sarsaVals, blendedVals)

def selectBlendedFromValuesCosted (cfg : AgentConfig) (state : State cfg)
    (sarsaVals blendedVals : Vector Binary32 cfg.maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) :
    AgentCosted (SelectionOutput cfg) := do
  let selPair ← (Acorn.RealSwiftTd.selectMaskedActionCosted blendedVals mask
    state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val).mapSite AgentSite.control
  let targetProb ← (sarsaTargetProbRawCosted sarsaVals mask cfg.sarsaCfg.targetEpsilon
    selPair.1.action).mapSite AgentSite.control
  let nextRng := preserveNonZeroRng selPair.2 state.controlRng
  CostedWith.op .bridgeStep ⟨selPair.1.action, selPair.1.behaviorProb, targetProb, nextRng⟩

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
  let signals ← hook.stepSignalsCosted hookState state.planner fwd.zLatent sel.action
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

@[expose] def mkModelTransitionInput {HookState : Type} (cfg : AgentConfig)
    (prev : PrevStep cfg) (reward : Binary32)
    (choice : ChoiceOutput cfg HookState)
    (extCumulants : Vector Acorn.V2.LatentActionModel.LatentScalar cfg.gvfCount) :
    Acorn.V2.LatentActionModel.ModelTransitionInput cfg.modelConfig where
  prevLatent := prev.latent
  action := prev.action
  reward := Bounded32.project Acorn.V2.LatentActionModel.rewardRange reward
  nextLatent := choice.zLatent
  behaviorProb := prev.behaviorProb
  optionTargetProbs := prev.optionTargetProbs
  optionContinuations := choice.signals.optionContinuations
  gvfTargetProbs := Vector.replicate cfg.gvfCount prev.targetProb
  externalCumulants := extCumulants
  nextTrack := choice.signals.nextTrack
  nextTrackValid := choice.signals.nextTrackValid

theorem mkModelTransitionInput_aligned {HookState : Type} (cfg : AgentConfig)
    (prev : PrevStep cfg) (reward : Binary32)
    (choice : ChoiceOutput cfg HookState)
    (extCumulants : Vector Acorn.V2.LatentActionModel.LatentScalar cfg.gvfCount) :
    let inp := mkModelTransitionInput cfg prev reward choice extCumulants
    inp.prevLatent = prev.latent ∧
    inp.action = prev.action ∧
    inp.nextLatent = choice.zLatent ∧
    inp.behaviorProb = prev.behaviorProb ∧
    inp.optionTargetProbs = prev.optionTargetProbs ∧
    inp.optionContinuations = choice.signals.optionContinuations ∧
    inp.gvfTargetProbs = Vector.replicate cfg.gvfCount prev.targetProb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def stepPlannerNoPrevCosted {HookState : Type} (cfg : AgentConfig)
    (planner : Acorn.V2.AmortizedPlanner.PlannerState cfg.plannerConfig)
    (choice : ChoiceOutput cfg HookState) :
    AgentCosted (Acorn.V2.AmortizedPlanner.PlannerState cfg.plannerConfig × StepReceipt) := do
  let nextModel : Acorn.V2.LatentActionModel.LatentModelState cfg.modelConfig :=
    { planner.model with
      track := choice.signals.nextTrack
      trackValid := choice.signals.nextTrackValid }
  let pushedQueries := planner.queries.push cfg.queryCapacityPos ⟨choice.zLatent, choice.action⟩
  let seeded : Acorn.V2.AmortizedPlanner.PlannerState cfg.plannerConfig :=
    { planner with
      model := nextModel
      queries := pushedQueries }
  let planned ← (Acorn.V2.AmortizedPlanner.runBackupsCosted cfg.planBudget seeded).mapSite
    AgentSite.planner
  let receipt : StepReceipt :=
    ⟨planned.2, .learnCurrent :: List.replicate planned.2 .planBackup⟩
  CostedWith.op .bridgeStep (planned.1, receipt)

def stepPlannerWithPrevCosted {HookState : Type} {signalCount : Nat} (cfg : AgentConfig)
    (planner : Acorn.V2.AmortizedPlanner.PlannerState cfg.plannerConfig)
    (prev : PrevStep cfg) (reward : Binary32)
    (choice : ChoiceOutput cfg HookState) (signals : Vector Binary32 signalCount) :
    AgentCosted (Acorn.V2.AmortizedPlanner.PlannerState cfg.plannerConfig × StepReceipt) := do
  let extCum ← extractExternalCumulantsCosted cfg signals
  let modelInput := mkModelTransitionInput cfg prev reward choice extCum
  let res ← (Acorn.V2.AmortizedPlanner.learnAndPlanCosted planner modelInput).mapSite
    AgentSite.planner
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
    let planRes ← stepPlannerNoPrevCosted cfg state.planner choice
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
    let planRes ← stepPlannerWithPrevCosted cfg state.planner prev reward choice signals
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

def stepPolyCosted {iface : Acorn.Poly.PolyInterface} (cfg : AgentConfig)
    (hAct : iface.maxActions = cfg.maxActions) (state : State cfg)
    (percept : Acorn.Poly.PolyPercept iface) :
    AgentCosted (Acorn.Poly.PolyAction iface × State cfg × StepReceipt) := do
  let mask : Acorn.Poly.ActionMask cfg.maxActions := hAct ▸ percept.available
  let res ← stepCosted cfg state percept.obs percept.reward mask percept.signals
  let act : Acorn.Poly.PolyAction iface :=
    res.1.cast (congrArg (fun c : Word.Count => c.word.toNat) hAct.symm)
  CostedWith.op .stepClose (act, res.2.1, res.2.2)

def stepPoly {iface : Acorn.Poly.PolyInterface} (cfg : AgentConfig)
    (hAct : iface.maxActions = cfg.maxActions) (state : State cfg)
    (percept : Acorn.Poly.PolyPercept iface) :
    Acorn.Poly.PolyAction iface × State cfg × StepReceipt :=
  (stepPolyCosted cfg hAct state percept).val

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

private theorem reservoir_rng_advance {actions : Nat} (pending : List (Fin actions))
    (seen : UInt64) (pick : Fin actions) (rng : Rng.Xoshiro256) :
    (Acorn.RealSwiftTd.reservoir pending seen pick rng).2 = Rng.advance pending.length rng := by
  induction pending generalizing seen pick rng with
  | nil =>
    simp only [Acorn.RealSwiftTd.reservoir, Acorn.RealSwiftTd.reservoirCosted,
      CostedWith.op_val, List.length_nil, Rng.advance]
  | cons a rest ih =>
    simp only [Acorn.RealSwiftTd.reservoir, Acorn.RealSwiftTd.reservoirCosted,
      CostedWith.charge_val, List.length_cons]
    have hNext := ih (seen + 1)
      (if (rng.nextBelow (Word.Count.ofWord (seen + 1))).1.val == 0 then a else pick)
      (rng.nextBelow (Word.Count.ofWord (seen + 1))).2
    rw [Acorn.RealSwiftTd.reservoir] at hNext
    rw [hNext, Rng.nextBelow_transition]
    rfl

private theorem foldl_pad_rng_advance {maxActions : Word.Count} (items : List Nat)
    (drawn : Fin maxActions.word.toNat × Rng.Xoshiro256) :
    (items.foldl (fun d _ => (d.1, (d.2.nextBelow maxActions).2)) drawn).2 =
      Rng.advance items.length drawn.2 := by
  induction items generalizing drawn with
  | nil => rfl
  | cons _ rest ih =>
    rw [List.foldl_cons, ih, Rng.nextBelow_transition]
    rfl

theorem selectMaskedAction_rng_nonzero {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask maxActions)
    (behaviorEpsilon targetEpsilon : Bounded32 Acorn.Poly.unitInterval)
    (rng : Rng.Xoshiro256) (hNz : rng ≠ .zero) :
    (Acorn.RealSwiftTd.selectMaskedAction values mask behaviorEpsilon targetEpsilon rng).2 ≠ .zero := by
  unfold Acorn.RealSwiftTd.selectMaskedAction Acorn.RealSwiftTd.selectMaskedActionCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.length_val,
    CostedWith.range_val, CostedWith.foldl_val]
  rw [foldl_pad_rng_advance]
  change Rng.advance _ (Acorn.RealSwiftTd.reservoir _ 0 _ rng.nextF64.2).2 ≠ .zero
  rw [reservoir_rng_advance, Rng.nextF64_transition]
  exact Rng.advance_nonzero _ _ (Rng.advance_nonzero _ _ (Rng.advance_nonzero 1 rng hNz))

theorem preserveNonZeroRng_of_nonzero (raw : Rng.Xoshiro256)
    (fallback : Acorn.CompactTrunk.NonZeroXoshiro) (hNz : raw ≠ .zero) :
    (preserveNonZeroRng raw fallback).val = raw := by
  simp only [preserveNonZeroRng, hNz, ↓reduceDIte]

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
  simp only [chooseWithHook, chooseWithHookCosted, selectBlendedFromValuesCosted,
    Acorn.RealSwiftTd.selectMaskedAction, CostedWith.bind_val, CostedWith.op_val,
    CostedWith.mapSite_val, fwd, hookVals, vals]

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

theorem stepPoly_action_eq {iface : Acorn.Poly.PolyInterface} (cfg : AgentConfig)
    (hAct : iface.maxActions = cfg.maxActions) (state : State cfg)
    (percept : Acorn.Poly.PolyPercept iface) :
    (stepPoly cfg hAct state percept).1 =
      (step cfg state percept.obs percept.reward (hAct ▸ percept.available) percept.signals).1.cast
        (congrArg (fun c : Word.Count => c.word.toNat) hAct.symm) := by
  simp only [stepPoly, stepPolyCosted, step, CostedWith.bind_val, CostedWith.op_val]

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

private theorem stepPlannerNoPrev_receipt {HookState : Type} (cfg : AgentConfig)
    (planner : Acorn.V2.AmortizedPlanner.PlannerState cfg.plannerConfig)
    (choice : ChoiceOutput cfg HookState) :
    (stepPlannerNoPrevCosted cfg planner choice).val.2 =
      ⟨cfg.planBudget, .learnCurrent :: List.replicate cfg.planBudget .planBackup⟩ := by
  unfold stepPlannerNoPrevCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val,
    Acorn.V2.AmortizedPlanner.runBackupsCosted_val]
  let seeded : Acorn.V2.AmortizedPlanner.PlannerState cfg.plannerConfig :=
    { planner with
      model :=
        { planner.model with
          track := choice.signals.nextTrack
          trackValid := choice.signals.nextTrackValid }
      queries := planner.queries.push cfg.queryCapacityPos ⟨choice.zLatent, choice.action⟩ }
  have hPop : 0 < seeded.queries.populatedCount :=
    Acorn.V2.AmortizedPlanner.QuerySet.push_populatedCount_pos planner.queries
      cfg.queryCapacityPos ⟨choice.zLatent, choice.action⟩
  have hBack := (Acorn.V2.AmortizedPlanner.runBackups_invariants cfg.planBudget seeded hPop).1
  change StepReceipt.mk (Acorn.V2.AmortizedPlanner.runBackups cfg.planBudget seeded).2
      (.learnCurrent :: List.replicate (Acorn.V2.AmortizedPlanner.runBackups cfg.planBudget seeded).2 .planBackup) = _
  rw [hBack]

private theorem stepPlannerNoPrev_stepsApplied {HookState : Type} (cfg : AgentConfig)
    (planner : Acorn.V2.AmortizedPlanner.PlannerState cfg.plannerConfig)
    (choice : ChoiceOutput cfg HookState) :
    (stepPlannerNoPrevCosted cfg planner choice).val.1.model.stepsApplied =
      planner.model.stepsApplied := by
  unfold stepPlannerNoPrevCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val,
    Acorn.V2.AmortizedPlanner.runBackupsCosted_val]
  let seeded : Acorn.V2.AmortizedPlanner.PlannerState cfg.plannerConfig :=
    { planner with
      model :=
        { planner.model with
          track := choice.signals.nextTrack
          trackValid := choice.signals.nextTrackValid }
      queries := planner.queries.push cfg.queryCapacityPos ⟨choice.zLatent, choice.action⟩ }
  have hPop : 0 < seeded.queries.populatedCount :=
    Acorn.V2.AmortizedPlanner.QuerySet.push_populatedCount_pos planner.queries
      cfg.queryCapacityPos ⟨choice.zLatent, choice.action⟩
  have hMod := (Acorn.V2.AmortizedPlanner.runBackups_invariants cfg.planBudget seeded hPop).2.2.2.1
  change (Acorn.V2.AmortizedPlanner.runBackups cfg.planBudget seeded).1.model.stepsApplied = _
  rw [hMod]

private theorem stepPlannerWithPrev_receipt {HookState : Type} {signalCount : Nat}
    (cfg : AgentConfig)
    (planner : Acorn.V2.AmortizedPlanner.PlannerState cfg.plannerConfig)
    (prev : PrevStep cfg) (reward : Binary32)
    (choice : ChoiceOutput cfg HookState) (signals : Vector Binary32 signalCount) :
    (stepPlannerWithPrevCosted cfg planner prev reward choice signals).val.2 =
      ⟨cfg.planBudget, .learnCurrent :: List.replicate cfg.planBudget .planBackup⟩ := by
  unfold stepPlannerWithPrevCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  let inp : Acorn.V2.LatentActionModel.ModelTransitionInput cfg.plannerConfig.model :=
    mkModelTransitionInput cfg prev reward choice (extractExternalCumulantsCosted cfg signals).val
  have hVal : (Acorn.V2.AmortizedPlanner.learnAndPlanCosted planner inp).val =
      Acorn.V2.AmortizedPlanner.learnAndPlan planner inp :=
    Acorn.V2.AmortizedPlanner.learnAndPlanCosted_val planner inp
  have hBack : (Acorn.V2.AmortizedPlanner.learnAndPlan planner inp).2.backupsExecuted =
      cfg.planBudget :=
    Acorn.V2.AmortizedPlanner.learnAndPlan_backupsExecuted planner inp
  change StepReceipt.mk (Acorn.V2.AmortizedPlanner.learnAndPlanCosted planner inp).val.2.backupsExecuted
    (.learnCurrent :: List.replicate
      (Acorn.V2.AmortizedPlanner.learnAndPlanCosted planner inp).val.2.backupsExecuted .planBackup) = _
  rw [hVal, hBack]

private theorem stepPlannerWithPrev_stepsApplied {HookState : Type} {signalCount : Nat}
    (cfg : AgentConfig)
    (planner : Acorn.V2.AmortizedPlanner.PlannerState cfg.plannerConfig)
    (prev : PrevStep cfg) (reward : Binary32)
    (choice : ChoiceOutput cfg HookState) (signals : Vector Binary32 signalCount) :
    (stepPlannerWithPrevCosted cfg planner prev reward choice signals).val.1.model.stepsApplied =
      planner.model.stepsApplied + 1 := by
  unfold stepPlannerWithPrevCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  let inp : Acorn.V2.LatentActionModel.ModelTransitionInput cfg.plannerConfig.model :=
    mkModelTransitionInput cfg prev reward choice (extractExternalCumulantsCosted cfg signals).val
  have hVal : (Acorn.V2.AmortizedPlanner.learnAndPlanCosted planner inp).val =
      Acorn.V2.AmortizedPlanner.learnAndPlan planner inp :=
    Acorn.V2.AmortizedPlanner.learnAndPlanCosted_val planner inp
  change (Acorn.V2.AmortizedPlanner.learnAndPlanCosted planner inp).val.1.model.stepsApplied =
    planner.model.stepsApplied + 1
  rw [hVal, Acorn.V2.AmortizedPlanner.learnAndPlan_model_eq,
    Acorn.V2.LatentActionModel.step_stepsApplied_eq]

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
    exact stepPlannerNoPrev_receipt cfg state.planner choice
  | some prev =>
    simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    exact stepPlannerWithPrev_receipt cfg state.planner prev reward choice signals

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

@[expose] def zeroBiasFeatures (cfg : AgentConfig) : Vector Binary32 cfg.controlDim :=
  buildControlFeatures cfg (Vector.replicate cfg.latentDim Acorn.V2.LatentActionModel.zeroLatent)

theorem zeroBiasFeatures_bias_one (cfg : AgentConfig) :
    (zeroBiasFeatures cfg).get ⟨cfg.latentDim, by unfold AgentConfig.controlDim; omega⟩ =
      Binary32.one :=
  buildControlFeatures_bias_one cfg _

theorem zeroBiasFeatures_latent_zero (cfg : AgentConfig) (j : Fin cfg.latentDim) :
    (zeroBiasFeatures cfg).get ⟨j.val, by unfold AgentConfig.controlDim; omega⟩ = Binary32.zero := by
  have hDim : j.val < cfg.controlDim := by unfold AgentConfig.controlDim; omega
  change (Vector.ofFn (controlFeatureEntry cfg
    (Vector.replicate cfg.latentDim Acorn.V2.LatentActionModel.zeroLatent)))[j.val]'hDim =
    Binary32.zero
  rw [Vector.getElem_ofFn]
  simp only [controlFeatureEntry, j.isLt, ↓reduceDIte]
  have hRep :
      (Vector.replicate cfg.latentDim Acorn.V2.LatentActionModel.zeroLatent).get j =
        Acorn.V2.LatentActionModel.zeroLatent := by
    change (Vector.replicate cfg.latentDim Acorn.V2.LatentActionModel.zeroLatent)[j.val]'j.isLt = _
    exact Vector.getElem_replicate j.isLt
  rw [hRep]
  decide

private theorem dot64_zeroWeight_fold {d : Nat} (xs : Vector Binary32 d) :
    ∀ (items : List (Fin d)),
      items.foldl
        (fun acc i => Acorn.CompactTrunk.dot64Step acc
          (Vector.replicate d Acorn.CompactTrunk.zeroWeight)[i] xs[i])
        Acorn.CompactTrunk.zero64 = Acorn.CompactTrunk.zero64
  | [] => rfl
  | head :: rest => by
    rw [List.foldl_cons]
    have hHead : (Vector.replicate d Acorn.CompactTrunk.zeroWeight)[head] =
        Acorn.CompactTrunk.zeroWeight := Vector.getElem_replicate head.isLt
    have hStep : Acorn.CompactTrunk.dot64Step Acorn.CompactTrunk.zero64
        Acorn.CompactTrunk.zeroWeight xs[head] = Acorn.CompactTrunk.zero64 := by
      unfold Acorn.CompactTrunk.dot64Step
      have hMag : Acorn.CompactTrunk.zeroWeight.value.magnitudeEq 0 = true := by decide
      rw [hMag]
      rfl
    rw [hHead, hStep]
    exact dot64_zeroWeight_fold xs rest

private theorem trunkZeroOutput_forward {shape : Acorn.CompactTrunk.Shape}
    (config : Acorn.CompactTrunk.Config) (trunk : Acorn.CompactTrunk.TrunkState shape)
    (hZero : TrunkZeroOutput trunk) (x : Vector Binary32 shape.inputDim) :
    (Acorn.CompactTrunk.forwardWithCache config trunk x).output =
      Vector.replicate shape.outputDim Binary32.zero := by
  rcases hZero with ⟨hwOut, hbOut, _, _⟩
  unfold Acorn.CompactTrunk.forwardWithCache
  dsimp only
  ext k hk
  rw [Vector.getElem_ofFn, Vector.getElem_replicate hk, hwOut, hbOut]
  have hRow : (Vector.replicate shape.outputDim
      (Vector.replicate shape.hiddenDim Acorn.CompactTrunk.zeroWeight))[(⟨k, hk⟩ : Fin shape.outputDim)] =
      Vector.replicate shape.hiddenDim Acorn.CompactTrunk.zeroWeight :=
    Vector.getElem_replicate hk
  have hBias : (Vector.replicate shape.outputDim Acorn.CompactTrunk.zeroWeight)[(⟨k, hk⟩ : Fin shape.outputDim)] =
      Acorn.CompactTrunk.zeroWeight :=
    Vector.getElem_replicate hk
  rw [hRow, hBias]
  unfold Acorn.CompactTrunk.dot64
  rw [dot64_zeroWeight_fold]
  decide

theorem encodeAndForward_zeroLatent_of_trunkZeroOutput {maxTokens maxScalars : Nat}
    (cfg : AgentConfig) (state : State cfg) (hZero : TrunkZeroOutput state.trunk)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    let fwd := (encodeAndForwardCosted cfg state obs).val
    fwd.zLatent = Vector.replicate cfg.latentDim Acorn.V2.LatentActionModel.zeroLatent ∧
      fwd.controlFeats = zeroBiasFeatures cfg := by
  let xIn : Vector Binary32 cfg.trunkShape.inputDim := (encodeAndRtuCosted cfg state obs).val.1
  have hOut :
      (Acorn.CompactTrunk.forwardWithCacheCosted cfg.trunkCfg state.trunk xIn).val.output =
      Vector.replicate cfg.latentDim Binary32.zero := by
    rw [Acorn.CompactTrunk.forwardWithCacheCosted_val]
    exact trunkZeroOutput_forward cfg.trunkCfg state.trunk hZero xIn
  have hZ : (encodeAndForwardCosted cfg state obs).val.zLatent =
      Vector.replicate cfg.latentDim Acorn.V2.LatentActionModel.zeroLatent := by
    simp only [encodeAndForwardCosted, clampLatentCosted, CostedWith.bind_val,
      CostedWith.mapSite_val, CostedWith.ofFn_val, CostedWith.op_val]
    change Vector.ofFn (fun idx : Fin cfg.latentDim =>
      Bounded32.project Acorn.Poly.unitSigned
        (Portable.tanh
          ((Acorn.CompactTrunk.forwardWithCacheCosted cfg.trunkCfg state.trunk xIn).val.output.get idx))) = _
    rw [hOut]
    ext k hk
    rw [Vector.getElem_ofFn, Vector.getElem_replicate hk]
    change Bounded32.project Acorn.Poly.unitSigned
      (Portable.tanh ((Vector.replicate cfg.latentDim Binary32.zero)[k]'hk)) =
      Acorn.V2.LatentActionModel.zeroLatent
    rw [Vector.getElem_replicate hk]
    decide
  refine ⟨hZ, ?_⟩
  have hFeat :
      (encodeAndForwardCosted cfg state obs).val.controlFeats =
        buildControlFeatures cfg (encodeAndForwardCosted cfg state obs).val.zLatent := by
    simp only [encodeAndForwardCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, buildControlFeaturesCosted_val]
  rw [hFeat, hZ]
  rfl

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
    (learnAndPlanWithHookCosted cfg state choice reward mask signals).val.1.planner.model.stepsApplied =
      (if state.prevStep.isSome then state.planner.model.stepsApplied + 1
       else state.planner.model.stepsApplied) := by
  unfold learnAndPlanWithHookCosted
  cases hPrev : state.prevStep with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    exact stepPlannerNoPrev_stepsApplied cfg state.planner choice
  | some prev =>
    simp only [Option.isSome_some, ↓reduceIte,
      CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
    exact stepPlannerWithPrev_stepsApplied cfg state.planner prev reward choice signals

private theorem learnAndPlan_trunk_none {HookState : Type} {signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg) (choice : ChoiceOutput cfg HookState)
    (reward : Binary32) (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (signals : Vector Binary32 signalCount) (hNone : state.prevStep = none) :
    (learnAndPlanWithHookCosted cfg state choice reward mask signals).val.1.trunk = state.trunk := by
  unfold learnAndPlanWithHookCosted
  rw [hNone]
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]

private theorem evalBlendedValues_val_of (cfg : AgentConfig) (state : State cfg)
    (controlFeats : Vector Binary32 cfg.controlDim)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (hookVals : Option (Vector Binary32 cfg.maxActions.word.toNat))
    (sarsaVals : Vector Binary32 cfg.maxActions.word.toNat)
    (hSarsa : (state.control.predictAllCosted controlFeats).val = sarsaVals)
    (planVals : Vector Binary32 cfg.maxActions.word.toNat)
    (hPlan : (plannerActionValuesCosted cfg state.planner zLatent).val = planVals)
    (blendedVals : Vector Binary32 cfg.maxActions.word.toNat)
    (hBlend : (blendActionValuesCosted sarsaVals planVals hookVals).val = blendedVals) :
    (evalBlendedValuesCosted cfg state controlFeats zLatent hookVals).val =
      (sarsaVals, blendedVals) := by
  unfold evalBlendedValuesCosted
  rw [CostedWith.bind_val, CostedWith.mapSite_val, hSarsa]
  rw [CostedWith.bind_val, hPlan]
  rw [CostedWith.bind_val, hBlend]
  rw [CostedWith.op_val]

private theorem selectBlendedFromValues_val_of (cfg : AgentConfig) (state : State cfg)
    (sarsaVals blendedVals : Vector Binary32 cfg.maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask cfg.maxActions)
    (sel : Acorn.RealSwiftTd.ActionSelection cfg.maxActions × Rng.Xoshiro256)
    (hSel : Acorn.RealSwiftTd.selectMaskedAction blendedVals mask
      state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val = sel)
    (tgt : Bounded32 Acorn.Poly.unitInterval)
    (hTgt : (sarsaTargetProbRawCosted sarsaVals mask cfg.sarsaCfg.targetEpsilon sel.1.action).val = tgt) :
    (selectBlendedFromValuesCosted cfg state sarsaVals blendedVals mask).val =
      ⟨sel.1.action, sel.1.behaviorProb, tgt, preserveNonZeroRng sel.2 state.controlRng⟩ := by
  unfold selectBlendedFromValuesCosted
  have hSelC :
      (Acorn.RealSwiftTd.selectMaskedActionCosted blendedVals mask
        state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val).val = sel := hSel
  rw [CostedWith.bind_val, CostedWith.mapSite_val, hSelC]
  rw [CostedWith.bind_val, CostedWith.mapSite_val, hTgt]
  rw [CostedWith.op_val]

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
        (hook.stepSignalsCosted hookState state.planner fwd.zLatent selOut.action).val⟩ := by
  unfold chooseWithHook chooseWithHookCosted
  rw [CostedWith.bind_val, hFwd]
  rw [CostedWith.bind_val, hHook]
  rw [CostedWith.bind_val, hVals]
  rw [CostedWith.bind_val, hSel]
  rw [CostedWith.bind_val, CostedWith.op_val]

private theorem choose_eq_mk {maxTokens maxScalars : Nat} (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) :
    let fwd := (encodeAndForwardCosted cfg state obs).val
    let sarsaVals := (state.control.predictAllCosted fwd.controlFeats).val
    let planVals := (plannerActionValuesCosted cfg state.planner fwd.zLatent).val
    let blendedVals := (blendActionValuesCosted sarsaVals planVals none).val
    let sel := Acorn.RealSwiftTd.selectMaskedAction blendedVals mask
      state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val
    let tgt := (sarsaTargetProbRawCosted sarsaVals mask cfg.sarsaCfg.targetEpsilon sel.1.action).val
    choose cfg state obs mask =
      ⟨fwd.rtuFeatsFinite, fwd.nextRtuState, fwd.zLatent, fwd.controlFeats,
        sel.1.action, sel.1.behaviorProb, tgt, preserveNonZeroRng sel.2 state.controlRng,
        ((defaultSmdpHook cfg).stepSignalsCosted () state.planner fwd.zLatent sel.1.action).val⟩ := by
  intro fwd sarsaVals planVals blendedVals sel tgt
  have hHook :
      ((defaultSmdpHook cfg).actionBonusCosted () state.planner fwd.zLatent mask).val = none := by
    simp only [defaultSmdpHook, CostedWith.op_val]
  exact chooseWithHook_val_of cfg (defaultSmdpHook cfg) state () obs mask
    fwd rfl none hHook sarsaVals blendedVals
    (evalBlendedValues_val_of cfg state fwd.controlFeats fwd.zLatent none
      sarsaVals rfl planVals rfl blendedVals rfl)
    ⟨sel.1.action, sel.1.behaviorProb, tgt, preserveNonZeroRng sel.2 state.controlRng⟩
    (selectBlendedFromValues_val_of cfg state sarsaVals blendedVals mask sel rfl tgt rfl)

theorem step_uniform_projection {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    let fwd := (encodeAndForwardCosted cfg state obs).val
    let φ := fwd.controlFeats
    let z := fwd.zLatent
    let sarsaVals := (state.control.predictAllCosted φ).val
    let planVals := (plannerActionValuesCosted cfg state.planner z).val
    let blendedVals := (blendActionValuesCosted sarsaVals planVals none).val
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
          Vector.replicate cfg.optionCount Acorn.V2.LatentActionModel.zeroUnit⟩ ∧
      out.2.1.planner.model.stepsApplied =
        (if state.prevStep.isSome then state.planner.model.stepsApplied + 1
         else state.planner.model.stepsApplied) ∧
      (state.prevStep = none → out.2.1.trunk = state.trunk) := by
  intro fwd φ z sarsaVals planVals blendedVals sel tgt out
  have hPhiEq : φ = buildControlFeatures cfg z := by
    simp only [φ, z, fwd, encodeAndForwardCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, buildControlFeaturesCosted_val]
  have hChoice :
      choose cfg state obs mask =
        ⟨fwd.rtuFeatsFinite, fwd.nextRtuState, z, φ,
          sel.1.action, sel.1.behaviorProb, tgt, preserveNonZeroRng sel.2 state.controlRng,
          ((defaultSmdpHook cfg).stepSignalsCosted () state.planner z sel.1.action).val⟩ :=
    choose_eq_mk cfg state obs mask
  have hSelNz : sel.2 ≠ .zero :=
    selectMaskedAction_rng_nonzero blendedVals mask state.control.epsilon
      cfg.sarsaCfg.targetEpsilon state.controlRng.val state.controlRng.property
  have hState : out.2.1 =
      (learnAndPlanWithHookCosted cfg state (choose cfg state obs mask) reward mask signals).val.1 :=
    step_state_eq_learnAndPlan cfg state obs reward mask signals
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPhiEq]; exact buildControlFeatures_bias_one cfg z
  · intro j; rw [hPhiEq]; exact buildControlFeatures_latent_bounded cfg z j
  · change (step cfg state obs reward mask signals).1 = sel.1.action
    rw [step_action_eq_choose, hChoice]
  · rw [hState, learnAndPlan_control, hChoice]
  · rw [hState, learnAndPlan_controlRng, hChoice]
    exact preserveNonZeroRng_of_nonzero sel.2 state.controlRng hSelNz
  · rw [hState, learnAndPlan_prevStep, hChoice]
    simp only [defaultSmdpHook, CostedWith.op_val]
  · rw [hState, learnAndPlan_stepsApplied]
  · intro hNone
    rw [hState, learnAndPlan_trunk_none cfg state _ reward mask signals hNone]

theorem v2WireStep_uniform_projection (w : Acorn.Wire.WireInterface)
    (state : WireState w) (percept : Acorn.Poly.PolyPercept w.iface) :
    let cfg := AgentConfig.forWire w
    let mask : Acorn.Poly.ActionMask cfg.maxActions := percept.available
    let fwd := (encodeAndForwardCosted cfg state percept.obs).val
    let φ := fwd.controlFeats
    let z := fwd.zLatent
    let sarsaVals := (state.control.predictAllCosted φ).val
    let planVals := (plannerActionValuesCosted cfg state.planner z).val
    let blendedVals := (blendActionValuesCosted sarsaVals planVals none).val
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
          Vector.replicate cfg.optionCount Acorn.V2.LatentActionModel.zeroUnit⟩ ∧
      out.2.planner.model.stepsApplied =
        (if state.prevStep.isSome then state.planner.model.stepsApplied + 1
         else state.planner.model.stepsApplied) ∧
      (state.prevStep = none → out.2.trunk = state.trunk) := by
  intro cfg mask fwd φ z sarsaVals planVals blendedVals sel tgt out
  exact step_uniform_projection cfg state
    percept.obs percept.reward mask percept.signals

@[expose] def encodeAndRtuWork (cfg : AgentConfig) (maxTokens maxScalars : Nat)
    (κ : CostsOf AgentSite) : Nat :=
  encodeObsWork cfg maxTokens maxScalars κ +
    (Acorn.DiagonalRtu.linearStepWork (fun s => κ (.rtu s)) cfg.rtuUnits cfg.obsDim +
      (Library.ofFn.work (κ .visit) cfg.rtuFeatureDim (κ .bridgeStep) +
        (Library.ofFn.work (κ .visit) cfg.rtuFeatureDim (κ .bridgeStep) + κ .bridgeStep)))

@[expose] def encodeAndForwardWork (cfg : AgentConfig) (maxTokens maxScalars : Nat)
    (κ : CostsOf AgentSite) : Nat :=
  encodeAndRtuWork cfg maxTokens maxScalars κ +
    (Acorn.CompactTrunk.forwardWork cfg.trunkShape (fun s => κ (.trunk s)) +
      (Library.ofFn.work (κ .visit) cfg.latentDim (κ .bridgeStep) +
        (Library.ofFn.work (κ .visit) cfg.controlDim (κ .bridgeStep) + κ .bridgeStep)))

@[expose] def plannerActionValuesWork (cfg : AgentConfig) (κ : CostsOf AgentSite) : Nat :=
  Library.ofFn.work (κ .visit) cfg.maxActions.word.toNat
    (Acorn.V2.AmortizedPlanner.linearEvalWork cfg.latentDim (fun s => κ (.planner s)) +
      κ .bridgeStep)

@[expose] def sarsaTargetProbWork (actions : Nat) (κ : CostsOf Acorn.RealSwiftTd.RealTdSite) : Nat :=
  (Library.finRange.control (κ CostSite.visit) actions +
      Library.filter.work (κ CostSite.visit) actions (κ .read)) +
    ((κ .read + Library.foldl.work (κ CostSite.visit) actions (κ .compare) +
        κ .policyOp + Library.filter.work (κ CostSite.visit) actions (κ .compare) + κ .policyOp) +
      (Library.length.control (κ CostSite.visit) actions +
        (Library.length.control (κ CostSite.visit) actions +
          (Library.foldl.work (κ CostSite.visit) actions (κ .compare) + κ .policyOp))))

@[expose] def selectPolicyWork (cfg : AgentConfig) (κ : CostsOf AgentSite) (selBound : Nat) : Nat :=
  (Library.vectorMap.work (κ (.control CostSite.visit)) cfg.maxActions.word.toNat
      (Acorn.RealSwiftTd.dotReduceWork (fun s => κ (.control s)) cfg.controlDim) +
    (plannerActionValuesWork cfg κ +
      (Library.ofFn.work (κ .visit) cfg.maxActions.word.toNat (κ .bridgeStep) + κ .bridgeStep))) +
  (selBound + (sarsaTargetProbWork cfg.maxActions.word.toNat (fun s => κ (.control s)) +
    κ .bridgeStep))

@[expose] def stepPlannerWork (cfg : AgentConfig) (κ : CostsOf AgentSite) : Nat :=
  Library.ofFn.work (κ .visit) cfg.gvfCount (κ .bridgeStep) +
    (Acorn.V2.AmortizedPlanner.learnAndPlanWorkBound cfg.plannerConfig (fun s => κ (.planner s)) +
      κ .bridgeStep)

theorem concatRtuOutCosted_within (cfg : AgentConfig)
    (out : Acorn.DiagonalRtu.LinearStepOutput cfg.rtuUnits) (κ : CostsOf AgentSite) :
    (concatRtuOutCosted cfg out).Within κ
      (Library.ofFn.work (κ .visit) cfg.rtuFeatureDim (κ .bridgeStep)) :=
  CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ

theorem toFiniteRtuFeatsCosted_within {n : Nat} (xs : Vector Binary32 n)
    (κ : CostsOf AgentSite) :
    (toFiniteRtuFeatsCosted xs).Within κ (Library.ofFn.work (κ .visit) n (κ .bridgeStep)) :=
  CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ

theorem clampLatentCosted_within (cfg : AgentConfig) (raw : Vector Binary32 cfg.latentDim)
    (κ : CostsOf AgentSite) :
    (clampLatentCosted cfg raw).Within κ
      (Library.ofFn.work (κ .visit) cfg.latentDim (κ .bridgeStep)) :=
  CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ

theorem buildControlFeaturesCosted_within (cfg : AgentConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) (κ : CostsOf AgentSite) :
    (buildControlFeaturesCosted cfg zLatent).Within κ
      (Library.ofFn.work (κ .visit) cfg.controlDim (κ .bridgeStep)) :=
  CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ

theorem encodeAndRtuCosted_within {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (κ : CostsOf AgentSite) :
    (encodeAndRtuCosted cfg state obs).Within κ (encodeAndRtuWork cfg maxTokens maxScalars κ) := by
  unfold encodeAndRtuCosted encodeAndRtuWork
  refine CostedWith.bind_within_all (encodeObsCosted_within cfg obs κ) fun obsVec => ?_
  refine CostedWith.bind_mapSite_within_all
    (Acorn.DiagonalRtu.linearStepCosted_within .tanh state.rtuParams state.rtuState
      (unitScalarVecToBinary32 obsVec) (fun s => κ (.rtu s))) fun rtuStep => ?_
  refine CostedWith.bind_within_all (concatRtuOutCosted_within cfg rtuStep.1 κ) fun rtuFeats32 => ?_
  exact CostedWith.bind_within_all (toFiniteRtuFeatsCosted_within rtuFeats32 κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ

theorem encodeAndForwardCosted_within {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (state : State cfg) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars)
    (κ : CostsOf AgentSite) :
    (encodeAndForwardCosted cfg state obs).Within κ
      (encodeAndForwardWork cfg maxTokens maxScalars κ) := by
  unfold encodeAndForwardCosted encodeAndForwardWork
  refine CostedWith.bind_within_all (encodeAndRtuCosted_within cfg state obs κ) fun rtuRes => ?_
  refine CostedWith.bind_mapSite_within_all
    (Acorn.CompactTrunk.forwardWithCacheCosted_within cfg.trunkCfg state.trunk rtuRes.1
      (fun s => κ (.trunk s))) fun cache => ?_
  refine CostedWith.bind_within_all (clampLatentCosted_within cfg cache.output κ) fun zLatent => ?_
  exact CostedWith.bind_within_all (buildControlFeaturesCosted_within cfg zLatent κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ

theorem plannerActionValuesCosted_within (cfg : AgentConfig)
    (planner : Acorn.V2.AmortizedPlanner.PlannerState cfg.plannerConfig)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim) (κ : CostsOf AgentSite) :
    (plannerActionValuesCosted cfg planner zLatent).Within κ (plannerActionValuesWork cfg κ) := by
  unfold plannerActionValuesCosted plannerActionValuesWork
  refine CostedWith.ofFn_within fun a => ?_
  rw [← CostedWith.bind_eq]
  exact CostedWith.bind_mapSite_within_all
    ((planner.actionValues.get a).evalCosted_within zLatent (fun s => κ (.planner s)))
    fun _ => CostedWith.op_within .bridgeStep _ κ

theorem blendActionValuesCosted_within {n : Nat}
    (sarsaVals planVals : Vector Binary32 n) (hookVals : Option (Vector Binary32 n))
    (κ : CostsOf AgentSite) :
    (blendActionValuesCosted sarsaVals planVals hookVals).Within κ
      (Library.ofFn.work (κ .visit) n (κ .bridgeStep)) :=
  CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ

theorem stepPlannerNoPrevCosted_within {HookState : Type} (cfg : AgentConfig)
    (planner : Acorn.V2.AmortizedPlanner.PlannerState cfg.plannerConfig)
    (choice : ChoiceOutput cfg HookState) (κ : CostsOf AgentSite) :
    (stepPlannerNoPrevCosted cfg planner choice).Within κ (stepPlannerWork cfg κ) := by
  unfold stepPlannerNoPrevCosted stepPlannerWork
    Acorn.V2.AmortizedPlanner.learnAndPlanWorkBound
  have hRun := CostedWith.bind_mapSite_within_all
    (f := AgentSite.planner)
    (Acorn.V2.AmortizedPlanner.runBackupsCosted_within cfg.planBudget
      { planner with
        model :=
          { planner.model with
            track := choice.signals.nextTrack
            trackValid := choice.signals.nextTrackValid }
        queries := planner.queries.push cfg.queryCapacityPos ⟨choice.zLatent, choice.action⟩ }
      (fun s => κ (.planner s)))
    (fun planned => CostedWith.op_within .bridgeStep
      (planned.1, StepReceipt.mk planned.2 (.learnCurrent :: List.replicate planned.2 .planBackup)) κ)
  exact hRun.mono (by simp only [AgentConfig.plannerConfig, AgentConfig.modelConfig]; omega)

theorem stepPlannerWithPrevCosted_within {HookState : Type} {signalCount : Nat}
    (cfg : AgentConfig)
    (planner : Acorn.V2.AmortizedPlanner.PlannerState cfg.plannerConfig)
    (prev : PrevStep cfg) (reward : Binary32)
    (choice : ChoiceOutput cfg HookState) (signals : Vector Binary32 signalCount)
    (κ : CostsOf AgentSite) :
    (stepPlannerWithPrevCosted cfg planner prev reward choice signals).Within κ
      (stepPlannerWork cfg κ) := by
  unfold stepPlannerWithPrevCosted stepPlannerWork extractExternalCumulantsCosted
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within fun _ => CostedWith.op_within .bridgeStep _ κ) fun extCum => ?_
  exact CostedWith.bind_mapSite_within_all
    (Acorn.V2.AmortizedPlanner.learnAndPlanCosted_within planner
      (mkModelTransitionInput cfg prev reward choice extCum) (fun s => κ (.planner s)))
    fun _ => CostedWith.op_within .bridgeStep _ κ

theorem sarsaTargetProbRawCosted_within {maxActions : Word.Count}
    (sarsaVals : Vector Binary32 maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask maxActions)
    (targetEpsilon : Bounded32 Acorn.Poly.unitInterval)
    (action : Fin maxActions.word.toNat) (κ : CostsOf Acorn.RealSwiftTd.RealTdSite) :
    (sarsaTargetProbRawCosted sarsaVals mask targetEpsilon action).Within κ
      (sarsaTargetProbWork maxActions.word.toNat κ) := by
  unfold sarsaTargetProbRawCosted sarsaTargetProbWork
  have hLegalLen : (Acorn.RealSwiftTd.legalActionsCosted mask).val.length ≤
      maxActions.word.toNat := by
    change (Acorn.RealSwiftTd.legalActions mask).length ≤ maxActions.word.toNat
    rw [Acorn.RealSwiftTd.legalActions_def]
    simpa only [List.length_finRange] using
      List.length_filter_le (fun a => mask.allowed[a]) (List.finRange maxActions.word.toNat)
  have hLegalW : (Acorn.RealSwiftTd.legalActionsCosted mask).Within κ
      (Library.finRange.control (κ CostSite.visit) maxActions.word.toNat +
        Library.filter.work (κ CostSite.visit) maxActions.word.toNat (κ .read)) := by
    unfold Acorn.RealSwiftTd.legalActionsCosted
    refine CostedWith.bind_within (CostedWith.finRange_within maxActions.word.toNat κ) ?_
    have hF := CostedWith.filter_within (κ := κ) (bound := κ .read)
      (items := List.finRange maxActions.word.toNat)
      (test := fun a => CostedWith.op .read mask.allowed[a])
      (fun _ _ => CostedWith.op_within .read _ κ)
    simpa only [CostedWith.finRange_val, List.length_finRange] using hF
  have hCandW :
      (Acorn.RealSwiftTd.maskedCandidatesCosted sarsaVals
        (Acorn.RealSwiftTd.legalActionsCosted mask).val).Within κ
      (κ .read + Library.foldl.work (κ CostSite.visit) maxActions.word.toNat (κ .compare) +
        κ .policyOp + Library.filter.work (κ CostSite.visit) maxActions.word.toNat (κ .compare) +
        κ .policyOp) := by
    unfold Acorn.RealSwiftTd.maskedCandidatesCosted Acorn.RealSwiftTd.maskedBestCosted
    refine CostedWith.Within.mono
      (a := (κ .read + Library.foldl.work (κ CostSite.visit) maxActions.word.toNat (κ .compare)) +
        (κ .policyOp +
          (Library.filter.work (κ CostSite.visit) maxActions.word.toNat (κ .compare) +
            κ .policyOp))) ?_ (by omega)
    refine CostedWith.bind_within_all
      (CostedWith.bind_within_all (CostedWith.op_within .read _ κ) fun _ =>
        (CostedWith.foldl_within (κ := κ) (bound := κ .compare)
          (fun _ _ _ => CostedWith.op_within .compare _ κ)).mono
          (Library.work_mono .foldl hLegalLen (Nat.le_refl _))) fun _ => ?_
    refine CostedWith.bind_within_all (CostedWith.op_within .policyOp _ κ) fun _ => ?_
    exact CostedWith.bind_within_all
      ((CostedWith.filter_within (κ := κ) (bound := κ .compare)
        (fun _ _ => CostedWith.op_within .compare _ κ)).mono
        (Library.work_mono .filter hLegalLen (Nat.le_refl _))) fun _ =>
      CostedWith.op_within .policyOp _ κ
  have hCandLen :
      (Acorn.RealSwiftTd.maskedCandidatesCosted sarsaVals
        (Acorn.RealSwiftTd.legalActionsCosted mask).val).val.length ≤ maxActions.word.toNat := by
    unfold Acorn.RealSwiftTd.maskedCandidatesCosted
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.filter_val]
    split
    · exact hLegalLen
    · exact Nat.le_trans (List.length_filter_le _ _) hLegalLen
  refine CostedWith.bind_within hLegalW ?_
  refine CostedWith.bind_within hCandW ?_
  refine CostedWith.bind_within_all
    ((CostedWith.length_within _ κ).mono (Library.control_mono .length hLegalLen)) fun _ => ?_
  refine CostedWith.bind_within_all
    ((CostedWith.length_within _ κ).mono (Library.control_mono .length hCandLen)) fun _ => ?_
  exact CostedWith.bind_within_all
    ((CostedWith.foldl_within (κ := κ) (bound := κ .compare)
      (fun _ _ _ => CostedWith.op_within .compare _ κ)).mono
      (Library.work_mono .foldl hCandLen (Nat.le_refl _))) fun _ =>
    CostedWith.op_within .policyOp _ κ

theorem evalBlendedValuesCosted_within (cfg : AgentConfig) (state : State cfg)
    (controlFeats : Vector Binary32 cfg.controlDim)
    (zLatent : Acorn.V2.LatentActionModel.LatentVec cfg.latentDim)
    (hookVals : Option (Vector Binary32 cfg.maxActions.word.toNat)) (κ : CostsOf AgentSite) :
    (evalBlendedValuesCosted cfg state controlFeats zLatent hookVals).Within κ
      (Library.vectorMap.work (κ (.control CostSite.visit)) cfg.maxActions.word.toNat
          (Acorn.RealSwiftTd.dotReduceWork (fun s => κ (.control s)) cfg.controlDim) +
        (plannerActionValuesWork cfg κ +
          (Library.ofFn.work (κ .visit) cfg.maxActions.word.toNat (κ .bridgeStep) +
            κ .bridgeStep))) := by
  unfold evalBlendedValuesCosted Acorn.RealSwiftTd.RealSwiftSarsaState.predictAllCosted
  have hPred := CostedWith.mapVector_within (κ := fun s => κ (.control s))
    (bound := Acorn.RealSwiftTd.dotReduceWork (fun s => κ (.control s)) cfg.controlDim)
    (items := state.control.heads) (operation := fun head => head.predictCosted controlFeats)
    (fun head _ => head.predictCosted_within (fun s => κ (.control s)) controlFeats)
  refine CostedWith.bind_mapSite_within_all hPred fun sarsaVals => ?_
  refine CostedWith.bind_within_all
    (plannerActionValuesCosted_within cfg state.planner zLatent κ) fun planVals => ?_
  exact CostedWith.bind_within_all
    (blendActionValuesCosted_within sarsaVals planVals hookVals κ) fun _ =>
    CostedWith.op_within .bridgeStep _ κ

theorem selectBlendedFromValuesCosted_within_of (cfg : AgentConfig) (state : State cfg)
    (sarsaVals blendedVals : Vector Binary32 cfg.maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask cfg.maxActions) (κ : CostsOf AgentSite) (selBound : Nat)
    (hSel : (Acorn.RealSwiftTd.selectMaskedActionCosted blendedVals mask
      state.control.epsilon cfg.sarsaCfg.targetEpsilon state.controlRng.val).Within
      (fun s => κ (.control s)) selBound) :
    (selectBlendedFromValuesCosted cfg state sarsaVals blendedVals mask).Within κ
      (selBound + (sarsaTargetProbWork cfg.maxActions.word.toNat (fun s => κ (.control s)) +
        κ .bridgeStep)) := by
  unfold selectBlendedFromValuesCosted
  refine CostedWith.bind_mapSite_within_all hSel fun selPair => ?_
  exact CostedWith.bind_mapSite_within_all
    (sarsaTargetProbRawCosted_within sarsaVals mask cfg.sarsaCfg.targetEpsilon
      selPair.1.action (fun s => κ (.control s)))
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
        (κ .smdpHook + (selectPolicyWork cfg κ selBound + (κ .smdpHook + κ .chooseClose)))) := by
  unfold chooseCosted chooseWithHookCosted defaultSmdpHook selectPolicyWork
  refine CostedWith.Within.mono
    (a := encodeAndForwardWork cfg maxTokens maxScalars κ +
      (κ .smdpHook +
        ((Library.vectorMap.work (κ (.control CostSite.visit)) cfg.maxActions.word.toNat
            (Acorn.RealSwiftTd.dotReduceWork (fun s => κ (.control s)) cfg.controlDim) +
          (plannerActionValuesWork cfg κ +
            (Library.ofFn.work (κ .visit) cfg.maxActions.word.toNat (κ .bridgeStep) +
              κ .bridgeStep))) +
          ((selBound + (sarsaTargetProbWork cfg.maxActions.word.toNat (fun s => κ (.control s)) +
              κ .bridgeStep)) +
            (κ .smdpHook + κ .chooseClose))))) ?_ (by omega)
  refine CostedWith.bind_within_all (encodeAndForwardCosted_within cfg state obs κ) fun fwd => ?_
  refine CostedWith.bind_within_all (CostedWith.op_within .smdpHook _ κ) fun hookVals => ?_
  refine CostedWith.bind_within_all
    (evalBlendedValuesCosted_within cfg state fwd.controlFeats fwd.zLatent hookVals κ)
    fun vals => ?_
  refine CostedWith.bind_within_all
    (selectBlendedFromValuesCosted_within_of cfg state vals.1 vals.2 mask κ selBound (hSel vals.2))
    fun _ => ?_
  exact CostedWith.bind_within_all (CostedWith.op_within .smdpHook _ κ) fun _ =>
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
      (stepPlannerNoPrevCosted_within cfg state.planner choice κ)
      fun _ => CostedWith.op_within .learnClose _ κ).mono (by omega)
  | some prev =>
    refine CostedWith.bind_within_all
      (updateTrunkAndRtuCosted_within cfg state prev controlRes.2.tdError κ) fun _ => ?_
    exact CostedWith.bind_within_all
      (stepPlannerWithPrevCosted_within cfg state.planner prev reward choice signals κ)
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
        (κ .smdpHook + (selectPolicyWork cfg κ selBound + (κ .smdpHook + κ .chooseClose)))) +
        ((ctrlBound + (updateTrunkAndRtuWork cfg κ + (stepPlannerWork cfg κ + κ .learnClose))) +
          κ .stepClose) + κ .stepClose) := by
  unfold stepCosted stepWithHookCosted
  have hMain :
      (do
        let choice ← chooseWithHookCosted cfg (defaultSmdpHook cfg) state () obs mask
        let res ← learnAndPlanWithHookCosted cfg state choice reward mask signals
        CostedWith.op .stepClose (choice.action, res.1, res.2.1, res.2.2)).Within κ
      ((encodeAndForwardWork cfg maxTokens maxScalars κ +
        (κ .smdpHook + (selectPolicyWork cfg κ selBound + (κ .smdpHook + κ .chooseClose)))) +
        ((ctrlBound + (updateTrunkAndRtuWork cfg κ + (stepPlannerWork cfg κ + κ .learnClose))) +
          κ .stepClose)) :=
    CostedWith.bind_within_all
      (chooseCosted_within_of cfg state obs mask κ selBound hSel) fun choice =>
      CostedWith.bind_within_all
        (learnAndPlanWithHookCosted_within_of cfg state choice reward mask signals κ ctrlBound hCtrl)
        fun _ => CostedWith.op_within .stepClose _ κ
  exact CostedWith.bind_within_all hMain fun _ => CostedWith.op_within .stepClose _ κ

end Acorn.V2.Agent
