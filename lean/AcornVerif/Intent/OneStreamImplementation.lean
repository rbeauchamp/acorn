module

public import AcornContractsVerif.OnceOnly
public import AcornVerif.Intent.Decisions
public import AcornVerif.V2.AgentV2Core
public import AcornVerif.V2.AgentV2Frame2Bridge

@[expose] public section

namespace AcornVerif.Intent.OneStreamImplementation

open LeanIntent Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire Acorn.V2.Agent
open AcornVerif.PolyKernel AcornVerif.OnceOnly
open AcornVerif.Intent AcornVerif.Intent.Decisions AcornVerif.Intent.OneStream
open AcornVerif.Intent.WorldInterface AcornVerif.V2.AgentV2Core

def oneStreamPolyInterface : PolyInterface where
  maxActions := ⟨2, by decide⟩
  maxTokens := 1
  maxScalars := 0
  signalCount := 0

def oneStreamWireInterface : WireInterface where
  iface := oneStreamPolyInterface
  actionsBounded := by decide
  tokensBounded := by decide
  scalarsBounded := by decide
  signalsBounded := by decide

def oneStreamWorld : WorldInterface.World where
  State := Nat
  Obs := Nat
  Act := PolyAction oneStreamPolyInterface
  start := 0
  observe s := s
  reward s := if s % 2 = 0 then 0 else 1
  available _ _ := True
  step s a := s + 1 + a.val

def oneStreamPerceptOf (pair : oneStreamWorld.Obs × Rat) :
    PolyPercept oneStreamWireInterface.iface where
  obs :=
    { tokens := [⟨0, pair.1.toUInt64⟩]
      tokensBounded := Nat.le_refl 1
      scalars := #v[]
      scalarMask := #v[] }
  available := ActionMask.all oneStreamPolyInterface.maxActions
  reward := if pair.2 = 0 then Binary32.zero else Binary32.one
  signals := #v[]

def resumeFallbackState {cfg : AgentConfig} (m : State cfg) : State cfg :=
  { m with planner := { m.planner with totalBackups := m.planner.totalBackups + 1 } }

private theorem uint64_add_one_ne (x : UInt64) : x + 1 ≠ x := by
  intro hEq
  have hNat := congrArg UInt64.toNat hEq
  rw [UInt64.toNat_add] at hNat
  have h1 : (1 : UInt64).toNat = 1 := rfl
  rw [h1] at hNat
  have hLt := x.toNat_lt
  have hSz : UInt64.size = 2 ^ 64 := rfl
  by_cases hTop : x.toNat + 1 < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hTop] at hNat
    omega
  · have hEqTop : x.toNat + 1 = 2 ^ 64 := by omega
    rw [hEqTop, Nat.mod_self] at hNat
    omega

theorem resumeFallbackState_ne {cfg : AgentConfig} (m : State cfg) :
    resumeFallbackState m ≠ m := by
  intro hEq
  have hBack := congrArg (fun s : State cfg => s.planner.totalBackups) hEq
  exact uint64_add_one_ne m.planner.totalBackups hBack

private theorem uint64_sub_self (x : UInt64) : x - x = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  simp

private theorem uint64_add_sub_cancel (x y : UInt64) : (x + y) - x = y := by
  apply UInt64.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_sub, UInt64.toBitVec_add, BitVec.add_comm, BitVec.add_sub_cancel]

private theorem uint64_toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

private theorem uint64_toUInt64_succ (n : Nat) : (n + 1).toUInt64 = n.toUInt64 + 1 := by
  apply UInt64.eq_of_toBitVec_eq
  simp [Nat.toUInt64_eq, UInt64.toBitVec_add]

private theorem uint64_sub_one_sub_self (x : UInt64) : ((x - 1) - x).toNat = 2 ^ 64 - 1 := by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hLt := x.toNat_lt
  rw [UInt64.toNat_sub, UInt64.toNat_sub, h1]
  by_cases hx : x.toNat = 0
  · simp [hx]
  · have hPos : 0 < x.toNat := Nat.pos_of_ne_zero hx
    have hSub1 : (2 ^ 64 - 1 + x.toNat) % 2 ^ 64 = x.toNat - 1 := by
      have hSplit : 2 ^ 64 - 1 + x.toNat = (x.toNat - 1) + 2 ^ 64 := by omega
      rw [hSplit, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hSub1]
    have hSub2 : 2 ^ 64 - x.toNat + (x.toNat - 1) = 2 ^ 64 - 1 := by omega
    rw [hSub2, Nat.mod_eq_of_lt (by omega)]

def wireFactoryResume (w : WireInterface) (factory : PolyWireFactory WireState)
    (m : WireState w) : WireState w :=
  let cfg := AgentConfig.forWire w
  let bytes := encodeState cfg m
  if bytes.length ≤ (factory.envelope w).maxStateBytes.toNat then
    match decodeState cfg bytes with
    | .ok restored => restored
    | .error _ => resumeFallbackState m
  else
    resumeFallbackState m

def wireFactoryArrivingTransition (w : WireInterface)
    (m next : WireState w) (act : PolyAction w.iface) (p : PolyPercept w.iface) : Bool :=
  let cfg := AgentConfig.forWire w
  let fwd := (encodeAndForwardCosted cfg m p.obs).val
  let rtuMatchesArrival : Bool :=
    decide
      (next.rtuState.h1.toList.map Acorn.DiagonalRtu.Finite32.value =
          fwd.nextRtuState.h1.toList.map Acorn.DiagonalRtu.Finite32.value ∧
        next.rtuState.h2.toList.map Acorn.DiagonalRtu.Finite32.value =
          fwd.nextRtuState.h2.toList.map Acorn.DiagonalRtu.Finite32.value)
  let prevMatchesArrival : Bool :=
    match next.prevStep with
    | none => false
    | some prev =>
      decide (prev.rtuFeats = fwd.rtuFeatsFinite) &&
      decide (prev.latent = fwd.zLatent) &&
      (prev.action.val == act.val)
  let controlMatchesArrival : Bool :=
    match next.prevStep with
    | none => false
    | some prev =>
      let expectedCtrl := (m.control.step
        { features := fwd.controlFeats
          mask := p.available
          action := act
          reward := p.reward
          gamma := cfg.sarsaCfg.td.gamma.value
          targetProb := prev.targetProb.value
          behaviorProb := prev.behaviorProb.value }).1
      decide (next.control = expectedCtrl)
  rtuMatchesArrival && prevMatchesArrival && controlMatchesArrival

def wireFactoryIsReset (w : WireInterface) (init0 m next : WireState w)
    (arrivingTransition : Bool) : Bool :=
  (m.prevStep.isSome && next.prevStep.isNone) ||
  (decide (0 < m.planner.queries.populatedCount) &&
    next.planner.queries.populatedCount == 0) ||
  (m.planner.stepsApplied != 0 && next.planner.stepsApplied == 0 &&
    m.planner.stepsApplied + 1 != 0) ||
  (m.prevStep.isSome && !arrivingTransition &&
    ((decide (next.control = init0.control) && !decide (m.control = init0.control)) ||
     (decide (next.trunk = init0.trunk) && !decide (m.trunk = init0.trunk)) ||
     (decide (next.rtuParams.nuLog.toList.map Bounded32.value =
          init0.rtuParams.nuLog.toList.map Bounded32.value) &&
      !decide (m.rtuParams.nuLog.toList.map Bounded32.value =
          init0.rtuParams.nuLog.toList.map Bounded32.value))))

def wireFactoryObservedUpdates (w : WireInterface) {W : WorldInterface.World}
    (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (factory : PolyWireFactory WireState) (m : WireState w) (pair : W.Obs × Rat) :
    List OneStream.Update :=
  let p := perceptOf pair
  let out := factory.step w m p
  let act := out.1
  let next := out.2
  let arrivingTransition : Bool := wireFactoryArrivingTransition w m next act p
  let isReset : Bool := wireFactoryIsReset w (factory.init w 0) m next arrivingTransition
  let resetUpdates : List OneStream.Update :=
    if isReset then [.reset] else []
  let stepDelta : Nat := (next.planner.stepsApplied - m.planner.stepsApplied).toNat
  let learnedCount : Nat :=
    if isReset then
      0
    else if m.prevStep.isNone then
      (if arrivingTransition then 1 else 0) + stepDelta
    else
      stepDelta
  let learnedDatum : OneStream.Datum :=
    if arrivingTransition then .stream 0 else .stream 1
  let backupCount : Nat :=
    if isReset then 0
    else (next.planner.totalBackups - m.planner.totalBackups).toNat
  List.replicate learnedCount (.learn learnedDatum) ++
    List.replicate backupCount .plan ++
    resetUpdates

def wireFactoryWork (w : WireInterface) {W : WorldInterface.World}
    (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (overflowPenalty : W.Obs × Rat → Nat)
    (factory : PolyWireFactory WireState) (m : WireState w) (pair : W.Obs × Rat) : Nat :=
  let maxWork := (factory.envelope w).maxStepWorkUnits.toNat
  let ups := wireFactoryObservedUpdates w perceptOf factory m pair
  if ups.length ≤ maxWork then maxWork else overflowPenalty pair

def oneStreamWireAgent (w : WireInterface) (seed : UInt64)
    (W : WorldInterface.World)
    (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (decodeAct : PolyAction w.iface → W.Act)
    (factory : PolyWireFactory WireState) :
    WorldInterface.Agent W.Obs W.Act where
  Memory := WireState w
  initial := factory.init w seed
  act m pair :=
    let out := factory.step w m (perceptOf pair)
    (decodeAct out.1, out.2)

def wireFactoryOneStreamView (w : WireInterface) (seed : UInt64)
    (W : WorldInterface.World)
    (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (decodeAct : PolyAction w.iface → W.Act)
    (overflowPenalty : W.Obs × Rat → Nat)
    (factory : PolyWireFactory WireState) :
    OneStream.Learner :=
  OneStream.learner W
    (oneStreamWireAgent w seed W perceptOf decodeAct factory)
    (wireFactoryObservedUpdates w perceptOf factory)
    (wireFactoryWork w perceptOf overflowPenalty factory)
    (wireFactoryResume w factory)

def oneStreamView (factory : PolyWireFactory WireState) : OneStream.Learner :=
  wireFactoryOneStreamView oneStreamWireInterface 0 oneStreamWorld oneStreamPerceptOf id
    (fun pair => pair.1) factory

private theorem smdpDynaBackupStep_totalBackups
    {cfg : Acorn.V2.AmortizedPlanner.PlannerConfig}
    (s : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg)
    (optPol : Acorn.V2.SmdpOptionPlanner.OptionPolicyFn cfg.model)
    (hPop : 0 < s.queries.populatedCount) :
    (Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStep s optPol).queries.populatedCount =
        s.queries.populatedCount ∧
      (Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStep s optPol).totalBackups =
        s.totalBackups + 1 := by
  unfold Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStep
    Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStepCosted
  rw [CostedWith.dite_val, dite_eq_left hPop]
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  exact ⟨rfl, trivial⟩

private theorem runSmdpBackups_totalBackups
    {cfg : Acorn.V2.AmortizedPlanner.PlannerConfig}
    (budget : Nat)
    (s : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg)
    (optPol : Acorn.V2.SmdpOptionPlanner.OptionPolicyFn cfg.model)
    (hPop : 0 < s.queries.populatedCount) :
    (Acorn.V2.SmdpOptionPlanner.runSmdpBackups budget s optPol).1.totalBackups =
      s.totalBackups + budget.toUInt64 := by
  unfold Acorn.V2.SmdpOptionPlanner.runSmdpBackups
    Acorn.V2.SmdpOptionPlanner.runSmdpBackupsCosted
  rw [CostedWith.bind_val, CostedWith.range_val, CostedWith.foldl_val]
  simp only [CostedWith.dite_val, CostedWith.bind_val, CostedWith.pure_val]
  have hFold :
      ∀ (steps : List Nat) (st : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg) (done : Nat),
        0 < st.queries.populatedCount →
        (steps.foldl
          (fun (acc : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg × Nat) (_ : Nat) =>
            if 0 < acc.1.queries.populatedCount then
              ((Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStepCosted acc.1 optPol).val, acc.2 + 1)
            else acc)
          (st, done)).1.totalBackups = st.totalBackups + steps.length.toUInt64 := by
    intro steps
    induction steps with
    | nil =>
      intro st _ _
      simp
    | cons _ rest ih =>
      intro st done hP
      have hStep := smdpDynaBackupStep_totalBackups st optPol hP
      rw [List.foldl_cons]
      simp only [hP, ↓reduceIte]
      have hRec := ih (Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStep st optPol) (done + 1)
        (hStep.1.symm ▸ hP)
      dsimp only [Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStep] at hRec hStep
      rw [hRec, hStep.2, List.length_cons, uint64_toUInt64_succ]
      rw [UInt64.add_assoc, UInt64.add_comm (1 : UInt64) rest.length.toUInt64]
  have h := hFold (List.range budget) s 0 hPop
  rw [List.length_range] at h
  exact h

private theorem smdpLearnAndPlan_totalBackups
    {cfg : Acorn.V2.AmortizedPlanner.PlannerConfig}
    (s : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg)
    (optPol : Acorn.V2.SmdpOptionPlanner.OptionPolicyFn cfg.model)
    (inp : Acorn.V2.SmdpOptionPlanner.SmdpTransitionInput cfg.model) :
    (Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlan s optPol inp).1.totalBackups =
      s.totalBackups + cfg.planBudget.toUInt64 := by
  unfold Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlan
    Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlanCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  let learned := (Acorn.V2.SmdpOptionPlanner.smdpModelLearnCosted s inp).val
  have hLearnedBack : learned.totalBackups = s.totalBackups := by
    simp only [learned, Acorn.V2.SmdpOptionPlanner.smdpModelLearnCosted,
      CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  have hPop :
      0 < (learned.queries.push cfg.queryCapacityPos
        ⟨inp.prevLatent, inp.action⟩).populatedCount :=
    Acorn.V2.AmortizedPlanner.QuerySet.push_populatedCount_pos learned.queries
      cfg.queryCapacityPos ⟨inp.prevLatent, inp.action⟩
  let vNextReal := (learned.stateValue.evalCosted inp.nextLatent).val
  let realTarget := Acorn.V2.AmortizedPlanner.bellmanTarget cfg.gamma inp.reward vNextReal
  let realRho := Acorn.V2.SmdpOptionPlanner.realTransitionWeight
    cfg.model.traceMode inp.targetProb inp.behaviorProb
  let realTraceCoeff := Acorn.V2.LatentActionModel.offPolicyTraceWeight
    cfg.model.traceMode cfg.model.lambda inp.targetProb inp.behaviorProb
  let qRes := (Acorn.V2.SmdpOptionPlanner.updateRealActionValuesCosted cfg.gamma
    cfg.planStepSize realTraceCoeff learned.actionValues learned.actionValueTraces
    inp.prevLatent inp.action realTarget).val
  let vRes := (Acorn.V2.SmdpOptionPlanner.updateRealStateValueCosted cfg.gamma
    cfg.planStepSize realTraceCoeff realRho learned.stateValue
    learned.stateValueTrace inp.prevLatent realTarget).val
  have hRun := runSmdpBackups_totalBackups cfg.planBudget
    { learned with
      queries := learned.queries.push cfg.queryCapacityPos ⟨inp.prevLatent, inp.action⟩
      stateValue := vRes.1
      stateValueTrace := vRes.2
      actionValues := qRes.1
      actionValueTraces := qRes.2 }
    optPol hPop
  dsimp only [Acorn.V2.SmdpOptionPlanner.runSmdpBackups] at hRun
  exact hRun.trans (congrArg (· + cfg.planBudget.toUInt64) hLearnedBack)

theorem v2Step_totalBackups {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    (Acorn.V2.Agent.step cfg state obs reward mask signals).2.1.planner.totalBackups =
      state.planner.totalBackups + cfg.planBudget.toUInt64 := by
  cases hPrev : state.prevStep with
  | none =>
    obtain ⟨tr, hTr, hEq⟩ := step_planner_none cfg state hPrev obs reward mask signals
    rw [hEq]
    have hPop : 0 < (state.planner.queries.push cfg.queryCapacityPos
        ⟨(encodeAndForwardCosted cfg state obs).val.zLatent,
          (Acorn.V2.Agent.step cfg state obs reward mask signals).1⟩).populatedCount :=
      Acorn.V2.AmortizedPlanner.QuerySet.push_populatedCount_pos state.planner.queries
        cfg.queryCapacityPos _
    exact runSmdpBackups_totalBackups cfg.planBudget
      { state.planner with
        queries := state.planner.queries.push cfg.queryCapacityPos
          ⟨(encodeAndForwardCosted cfg state obs).val.zLatent,
            (Acorn.V2.Agent.step cfg state obs reward mask signals).1⟩
        track := tr
        trackValid := hTr }
      (v2OptionPolicy cfg mask) hPop
  | some prev =>
    obtain ⟨_, trEv, hEq⟩ := step_some_transitions cfg state prev hPrev obs reward mask signals
    rw [hEq]
    exact smdpLearnAndPlan_totalBackups state.planner (v2OptionPolicy cfg mask) _

theorem v2WireFactory_step_totalBackups (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    (v2WireFactory.step w state percept).2.planner.totalBackups =
      state.planner.totalBackups + (AgentConfig.forWire w).planBudget.toUInt64 := by
  rw [v2WireFactory_step_eq, v2WireStep_eq_step]
  exact v2Step_totalBackups (AgentConfig.forWire w) state percept.obs percept.reward
    percept.available percept.signals

private theorem runSmdpBackups_queries_populatedCount
    {cfg : Acorn.V2.AmortizedPlanner.PlannerConfig}
    (budget : Nat)
    (s : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg)
    (optPol : Acorn.V2.SmdpOptionPlanner.OptionPolicyFn cfg.model)
    (hPop : 0 < s.queries.populatedCount) :
    (Acorn.V2.SmdpOptionPlanner.runSmdpBackups budget s optPol).1.queries.populatedCount =
      s.queries.populatedCount := by
  unfold Acorn.V2.SmdpOptionPlanner.runSmdpBackups
    Acorn.V2.SmdpOptionPlanner.runSmdpBackupsCosted
  rw [CostedWith.bind_val, CostedWith.range_val, CostedWith.foldl_val]
  simp only [CostedWith.dite_val, CostedWith.bind_val, CostedWith.pure_val]
  have hFold :
      ∀ (steps : List Nat) (st : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg) (done : Nat),
        0 < st.queries.populatedCount →
        (steps.foldl
          (fun (acc : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg × Nat) (_ : Nat) =>
            if 0 < acc.1.queries.populatedCount then
              ((Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStepCosted acc.1 optPol).val, acc.2 + 1)
            else acc)
          (st, done)).1.queries.populatedCount = st.queries.populatedCount := by
    intro steps
    induction steps with
    | nil =>
      intro st _ _
      rfl
    | cons _ rest ih =>
      intro st done hP
      have hStep := smdpDynaBackupStep_totalBackups st optPol hP
      rw [List.foldl_cons]
      simp only [hP, ↓reduceIte]
      have hRec := ih (Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStep st optPol) (done + 1)
        (hStep.1.symm ▸ hP)
      dsimp only [Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStep] at hRec hStep
      exact hRec.trans hStep.1
  exact hFold (List.range budget) s 0 hPop

private theorem smdpLearnAndPlan_queries_populatedCount_pos
    {cfg : Acorn.V2.AmortizedPlanner.PlannerConfig}
    (s : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg)
    (optPol : Acorn.V2.SmdpOptionPlanner.OptionPolicyFn cfg.model)
    (inp : Acorn.V2.SmdpOptionPlanner.SmdpTransitionInput cfg.model) :
    0 < (Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlan s optPol inp).1.queries.populatedCount := by
  unfold Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlan
    Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlanCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  let learned := (Acorn.V2.SmdpOptionPlanner.smdpModelLearnCosted s inp).val
  have hPop :
      0 < (learned.queries.push cfg.queryCapacityPos
        ⟨inp.prevLatent, inp.action⟩).populatedCount :=
    Acorn.V2.AmortizedPlanner.QuerySet.push_populatedCount_pos learned.queries
      cfg.queryCapacityPos ⟨inp.prevLatent, inp.action⟩
  let vNextReal := (learned.stateValue.evalCosted inp.nextLatent).val
  let realTarget := Acorn.V2.AmortizedPlanner.bellmanTarget cfg.gamma inp.reward vNextReal
  let realRho := Acorn.V2.SmdpOptionPlanner.realTransitionWeight
    cfg.model.traceMode inp.targetProb inp.behaviorProb
  let realTraceCoeff := Acorn.V2.LatentActionModel.offPolicyTraceWeight
    cfg.model.traceMode cfg.model.lambda inp.targetProb inp.behaviorProb
  let qRes := (Acorn.V2.SmdpOptionPlanner.updateRealActionValuesCosted cfg.gamma
    cfg.planStepSize realTraceCoeff learned.actionValues learned.actionValueTraces
    inp.prevLatent inp.action realTarget).val
  let vRes := (Acorn.V2.SmdpOptionPlanner.updateRealStateValueCosted cfg.gamma
    cfg.planStepSize realTraceCoeff realRho learned.stateValue
    learned.stateValueTrace inp.prevLatent realTarget).val
  have hRun := runSmdpBackups_queries_populatedCount cfg.planBudget
    { learned with
      queries := learned.queries.push cfg.queryCapacityPos ⟨inp.prevLatent, inp.action⟩
      stateValue := vRes.1
      stateValueTrace := vRes.2
      actionValues := qRes.1
      actionValueTraces := qRes.2 }
    optPol hPop
  dsimp only [Acorn.V2.SmdpOptionPlanner.runSmdpBackups] at hRun
  rw [hRun]
  exact hPop

theorem v2Step_queries_populatedCount_pos {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    0 < (Acorn.V2.Agent.step cfg state obs reward mask
      signals).2.1.planner.queries.populatedCount := by
  cases hPrev : state.prevStep with
  | none =>
    obtain ⟨tr, hTr, hEq⟩ := step_planner_none cfg state hPrev obs reward mask signals
    rw [hEq]
    let seeded : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig :=
      { state.planner with
        queries := state.planner.queries.push cfg.queryCapacityPos
          ⟨(encodeAndForwardCosted cfg state obs).val.zLatent,
            (Acorn.V2.Agent.step cfg state obs reward mask signals).1⟩
        track := tr
        trackValid := hTr }
    have hPop : 0 < seeded.queries.populatedCount :=
      Acorn.V2.AmortizedPlanner.QuerySet.push_populatedCount_pos state.planner.queries
        cfg.queryCapacityPos _
    have hRun := runSmdpBackups_queries_populatedCount cfg.planBudget seeded
      (v2OptionPolicy cfg mask) hPop
    rw [hRun]
    exact hPop
  | some prev =>
    obtain ⟨_, _, hEq⟩ := step_some_transitions cfg state prev hPrev obs reward mask signals
    rw [hEq]
    exact smdpLearnAndPlan_queries_populatedCount_pos state.planner (v2OptionPolicy cfg mask) _

theorem v2WireFactory_step_queries_populatedCount_pos (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    0 < (v2WireFactory.step w state percept).2.planner.queries.populatedCount := by
  rw [v2WireFactory_step_eq, v2WireStep_eq_step]
  exact v2Step_queries_populatedCount_pos (AgentConfig.forWire w) state percept.obs percept.reward
    percept.available percept.signals

theorem v2WireFactory_step_rtuState (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    (v2WireFactory.step w state percept).2.rtuState =
      (encodeAndForwardCosted (AgentConfig.forWire w) state percept.obs).val.nextRtuState := by
  rw [v2WireFactory_step_eq, v2WireStep_eq_step]
  exact step_rtuState_eq (AgentConfig.forWire w) state percept.obs percept.reward
    percept.available percept.signals

private theorem uint64_self_reset_false (x : UInt64) :
    (x != 0 && x == 0 && x + 1 != 0) = false := by
  cases h : (x == 0) <;> simp [bne, h]

private theorem uint64_succ_reset_false (x : UInt64) :
    (x != 0 && x + 1 == 0 && x + 1 != 0) = false := by
  cases h : (x + 1 == 0) <;> simp [bne, h]

private theorem bool_and_not_self (b : Bool) : (b && !b) = false := by
  cases b <;> rfl

private theorem wireFactoryObservedUpdates_v2_transition (w : WireInterface)
    (m : WireState w) (p : PolyPercept w.iface) :
    let out := v2WireFactory.step w m p
    let cfg := AgentConfig.forWire w
    let fwd := (encodeAndForwardCosted cfg m p.obs).val
    out.2.rtuState = fwd.nextRtuState ∧
    (∃ prev : PrevStep cfg,
      out.2.prevStep = some prev ∧
      prev.rtuFeats = fwd.rtuFeatsFinite ∧
      prev.latent = fwd.zLatent ∧
      prev.action = out.1 ∧
      out.2.control = (m.control.step
        { features := fwd.controlFeats
          mask := p.available
          action := out.1
          reward := p.reward
          gamma := cfg.sarsaCfg.td.gamma.value
          targetProb := prev.targetProb.value
          behaviorProb := prev.behaviorProb.value }).1) := by
  have hStepEq : v2WireFactory.step w m p = v2WireStep w m p := v2WireFactory_step_eq w m p
  have hProj := v2WireStep_uniform_projection w m p
  refine ⟨v2WireFactory_step_rtuState w m p, ?_⟩
  refine ⟨_, by rw [hStepEq]; exact hProj.2.2.2.2.2.1, rfl, rfl,
    by rw [hStepEq]; exact hProj.2.2.1.symm, ?_⟩
  rw [hStepEq, hProj.2.2.1]
  exact hProj.2.2.2.1

private theorem wireFactoryArrivingTransition_eq_true_of (w : WireInterface)
    (m next : WireState w) (act : PolyAction w.iface) (p : PolyPercept w.iface)
    (hRtu : next.rtuState =
      (encodeAndForwardCosted (AgentConfig.forWire w) m p.obs).val.nextRtuState)
    (prev : PrevStep (AgentConfig.forWire w))
    (hPrevEq : next.prevStep = some prev)
    (hRtuF : prev.rtuFeats =
      (encodeAndForwardCosted (AgentConfig.forWire w) m p.obs).val.rtuFeatsFinite)
    (hLat : prev.latent = (encodeAndForwardCosted (AgentConfig.forWire w) m p.obs).val.zLatent)
    (hAct : prev.action = act)
    (hCtrl : next.control = (m.control.step
      { features := (encodeAndForwardCosted (AgentConfig.forWire w) m p.obs).val.controlFeats
        mask := p.available
        action := act
        reward := p.reward
        gamma := (AgentConfig.forWire w).sarsaCfg.td.gamma.value
        targetProb := prev.targetProb.value
        behaviorProb := prev.behaviorProb.value }).1) :
    wireFactoryArrivingTransition w m next act p = true := by
  unfold wireFactoryArrivingTransition
  dsimp only
  rw [hRtu, hPrevEq]
  dsimp only
  rw [hRtuF, hLat, hAct, hCtrl]
  simp only [and_self, decide_true, beq_self_eq_true, Bool.true_and]

theorem wireFactoryObservedUpdates_v2_eq (w : WireInterface) {W : WorldInterface.World}
    (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (m : WireState w) (pair : W.Obs × Rat) :
    wireFactoryObservedUpdates w perceptOf v2WireFactory m pair =
      OneStream.Update.learn (.stream 0) ::
        List.replicate (AgentConfig.forWire w).planBudget .plan := by
  let p := perceptOf pair
  let cfg := AgentConfig.forWire w
  have hProj := v2WireStep_uniform_projection w m p
  have hStepEq : v2WireFactory.step w m p = v2WireStep w m p := v2WireFactory_step_eq w m p
  obtain ⟨hRtu, prev, hPrevEq, hRtuF, hLat, hAct, hCtrl⟩ :=
    wireFactoryObservedUpdates_v2_transition w m p
  have hSteps : (v2WireFactory.step w m p).2.planner.stepsApplied =
      if m.prevStep.isSome then m.planner.stepsApplied + 1 else m.planner.stepsApplied := by
    rw [hStepEq]; exact hProj.2.2.2.2.2.2.1
  have hPopPos : 0 < (v2WireFactory.step w m p).2.planner.queries.populatedCount :=
    v2WireFactory_step_queries_populatedCount_pos w m p
  have hPopNeZero : ((v2WireFactory.step w m p).2.planner.queries.populatedCount == 0) = false :=
    beq_false_of_ne (Nat.ne_of_gt hPopPos)
  have hBack := v2WireFactory_step_totalBackups w m p
  have hBudgetLt : cfg.planBudget < 2 ^ 64 := by
    have hB := cfg.planBudgetBound
    unfold maxAgentPlanBudget at hB
    omega
  have hBackDelta : ((v2WireFactory.step w m p).2.planner.totalBackups -
      m.planner.totalBackups).toNat = cfg.planBudget := by
    rw [hBack, uint64_add_sub_cancel]
    exact uint64_toNat_ofNat_lt hBudgetLt
  have hArrTrue : wireFactoryArrivingTransition w m (v2WireFactory.step w m p).2
      (v2WireFactory.step w m p).1 p = true :=
    wireFactoryArrivingTransition_eq_true_of w m _ _ p hRtu prev hPrevEq hRtuF hLat hAct hCtrl
  have h1 : (1 : UInt64).toNat = 1 := rfl
  unfold wireFactoryObservedUpdates
  dsimp only [p]
  rw [hArrTrue]
  unfold wireFactoryIsReset
  rw [hPrevEq, hSteps, hPopNeZero, hBackDelta]
  cases hm : m.prevStep with
  | none =>
    simp only [Option.isSome_none, Option.isNone_none, Option.isNone_some, Bool.false_and,
      Bool.and_false, Bool.or_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, uint64_self_reset_false,
      uint64_sub_self, UInt64.toNat_zero, Nat.add_zero, List.replicate_one,
      List.singleton_append, List.append_nil]
    rfl
  | some prev0 =>
    simp only [Option.isSome_some, Option.isNone_some, Bool.and_false,
      Bool.false_or, Bool.or_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, uint64_succ_reset_false, uint64_add_sub_cancel, h1]
    rfl

theorem wireFactoryObservedUpdates_v2_eq_stepReceipt (w : WireInterface)
    {W : WorldInterface.World} (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (m : WireState w) (pair : W.Obs × Rat) :
    wireFactoryObservedUpdates w perceptOf v2WireFactory m pair =
      let p := perceptOf pair
      (Acorn.V2.Agent.step (AgentConfig.forWire w) m
        p.obs p.reward p.available p.signals).2.2.updates.map toOneStreamUpdate := by
  rw [wireFactoryObservedUpdates_v2_eq]
  dsimp only
  rw [step_receipt (AgentConfig.forWire w) m (perceptOf pair).obs (perceptOf pair).reward
    (perceptOf pair).available (perceptOf pair).signals]
  simp only [List.map_cons, List.map_replicate, toOneStreamUpdate]

theorem wireFactoryResume_v2_eq (w : WireInterface) (m : WireState w) :
    wireFactoryResume w v2WireFactory m = m := by
  unfold wireFactoryResume
  dsimp only
  have hBound := v2WireFactory_envelope_stateBytes_sound w m
  rw [ite_eq_left hBound, v2Envelope_roundtrip]

theorem wireFactoryResume_v2_eq_resumeState (w : WireInterface) (m : WireState w) :
    wireFactoryResume w v2WireFactory m = resumeState (AgentConfig.forWire w) m := by
  rw [wireFactoryResume_v2_eq, v2ResumeState_roundtrip]

theorem wireFactoryObservedUpdates_v2_length_le_maxWork (w : WireInterface)
    {W : WorldInterface.World} (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (m : WireState w) (pair : W.Obs × Rat) :
    (wireFactoryObservedUpdates w perceptOf v2WireFactory m pair).length ≤
      (v2WireFactory.envelope w).maxStepWorkUnits.toNat := by
  rw [wireFactoryObservedUpdates_v2_eq, List.length_cons, List.length_replicate,
    v2Envelope_maxStepWorkUnits_eq]
  have hPlanLe : (AgentConfig.forWire w).planBudget ≤ maxAgentPlanBudget :=
    (AgentConfig.forWire w).planBudgetBound
  unfold maxAgentPlanBudget at hPlanLe
  unfold v2StepUnitWorkBound
  omega

theorem wireFactoryWork_v2_eq (w : WireInterface) {W : WorldInterface.World}
    (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (overflowPenalty : W.Obs × Rat → Nat)
    (m : WireState w) (pair : W.Obs × Rat) :
    wireFactoryWork w perceptOf overflowPenalty v2WireFactory m pair =
      (v2WireFactory.envelope w).maxStepWorkUnits.toNat := by
  unfold wireFactoryWork
  dsimp only
  exact ite_eq_left (wireFactoryObservedUpdates_v2_length_le_maxWork w perceptOf m pair)

theorem v2WireFactory_wireFactoryOneStreamView_meets
    (w : WireInterface) (seed : UInt64) (W : WorldInterface.World)
    (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (decodeAct : PolyAction w.iface → W.Act)
    (overflowPenalty : W.Obs × Rat → Nat) :
    OneStream.oneStream.Meets
      (wireFactoryOneStreamView w seed W perceptOf decodeAct overflowPenalty v2WireFactory) := by
  let cfg := AgentConfig.forWire w
  refine OneStream.learner_meets W
    (oneStreamWireAgent w seed W perceptOf decodeAct v2WireFactory)
    (wireFactoryObservedUpdates w perceptOf v2WireFactory)
    (wireFactoryWork w perceptOf overflowPenalty v2WireFactory)
    (wireFactoryResume w v2WireFactory)
    ?_ ?_ ?_ (v2State_finite_enumeration cfg) ?_ ?_ ?_ (wireFactoryResume_v2_eq w)
  · intro m pair
    change WireState w at m
    rw [wireFactoryObservedUpdates_v2_eq, learnCount_cons_learn, learnCount_replicate_plan]
  · intro m pair d hMem
    change WireState w at m
    rw [wireFactoryObservedUpdates_v2_eq] at hMem
    simp only [List.mem_cons, List.mem_replicate] at hMem
    rcases hMem with hEq | ⟨_, hEq⟩
    · exact OneStream.Update.learn.inj hEq
    · exact nomatch hEq
  · refine ⟨(v2WireFactory.envelope w).maxStepWorkUnits.toNat, ?_⟩
    intro m pair
    change WireState w at m
    refine ⟨?_, wireFactoryObservedUpdates_v2_length_le_maxWork w perceptOf m pair⟩
    rw [wireFactoryWork_v2_eq]
  · exact Or.inl fun m pair => by
      change WireState w at m
      rw [wireFactoryObservedUpdates_v2_eq]
      exact ⟨.stream 0, List.mem_cons_self⟩
  · exact Or.inl fun m pair => by
      change WireState w at m
      rw [wireFactoryObservedUpdates_v2_eq_stepReceipt]
      exact v2Step_updates_plansEveryStep cfg m _ _ _ _
  · intro m pair hMem
    change WireState w at m
    rw [wireFactoryObservedUpdates_v2_eq] at hMem
    simp only [List.mem_cons, List.mem_replicate] at hMem
    rcases hMem with hEq | ⟨_, hEq⟩
    · exact nomatch hEq
    · exact nomatch hEq

theorem v2WireFactory_meets_oneStream :
    OneStream.oneStream.Meets (oneStreamView v2WireFactory) :=
  v2WireFactory_wireFactoryOneStreamView_meets oneStreamWireInterface 0 oneStreamWorld
    oneStreamPerceptOf id (fun pair => pair.1)

theorem oneStreamView_v2_work_eq
    (m : WireState oneStreamWireInterface) (pair : oneStreamWorld.Obs × Rat) :
    (oneStreamView v2WireFactory).work m pair =
      (v2WireFactory.envelope oneStreamWireInterface).maxStepWorkUnits.toNat :=
  wireFactoryWork_v2_eq oneStreamWireInterface oneStreamPerceptOf (fun p => p.1) m pair

theorem oneStreamView_v2_meets_worldInterface :
    WorldInterface.worldInterface.Meets (oneStreamView v2WireFactory).toSystem :=
  WorldInterface.couple_meets oneStreamWorld
    (oneStreamWireAgent oneStreamWireInterface 0 oneStreamWorld oneStreamPerceptOf id v2WireFactory)
    fun _ _ => trivial

theorem oneStreamView_v2_updates_eq_stepReceipt
    (m : WireState oneStreamWireInterface) (pair : oneStreamWorld.Obs × Rat) :
    (oneStreamView v2WireFactory).updates m pair =
      let p := oneStreamPerceptOf pair
      (Acorn.V2.Agent.step (AgentConfig.forWire oneStreamWireInterface) m
        p.obs p.reward p.available p.signals).2.2.updates.map toOneStreamUpdate :=
  wireFactoryObservedUpdates_v2_eq_stepReceipt oneStreamWireInterface oneStreamPerceptOf m pair

theorem oneStreamView_v2_learns_once
    (m : WireState oneStreamWireInterface) (pair : oneStreamWorld.Obs × Rat) :
    OneStream.learnCount ((oneStreamView v2WireFactory).updates m pair) = 1 ∧
      OneStream.Update.learn (.stream 0) ∈ (oneStreamView v2WireFactory).updates m pair := by
  change OneStream.learnCount
      (wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf v2WireFactory m pair) =
      1 ∧
    OneStream.Update.learn (.stream 0) ∈
      wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf v2WireFactory m pair
  rw [wireFactoryObservedUpdates_v2_eq]
  refine ⟨?_, List.mem_cons_self⟩
  rw [learnCount_cons_learn, learnCount_replicate_plan]

theorem oneStreamView_v2_backups_pos
    (m : WireState oneStreamWireInterface) (pair : oneStreamWorld.Obs × Rat) :
    let p := oneStreamPerceptOf pair
    0 < (Acorn.V2.Agent.step (AgentConfig.forWire oneStreamWireInterface) m
        p.obs p.reward p.available p.signals).2.2.backupsExecuted ∧
      OneStream.Update.plan ∈ (oneStreamView v2WireFactory).updates m pair := by
  refine ⟨v2Step_backups_pos (AgentConfig.forWire oneStreamWireInterface) m _ _ _ _, ?_⟩
  rw [oneStreamView_v2_updates_eq_stepReceipt]
  exact v2Step_updates_plansEveryStep (AgentConfig.forWire oneStreamWireInterface) m _ _ _ _

theorem oneStreamView_v2_stepCosted_within_work
    (m : WireState oneStreamWireInterface) (pair : oneStreamWorld.Obs × Rat) :
    let p := oneStreamPerceptOf pair
    (stepCosted (AgentConfig.forWire oneStreamWireInterface) m
      p.obs p.reward p.available p.signals).Within (fun _ => 1)
      ((oneStreamView v2WireFactory).work m pair) := by
  dsimp only
  rw [oneStreamView_v2_work_eq]
  exact v2WireFactory_envelope_stepWork_sound oneStreamWireInterface m (oneStreamPerceptOf pair)

theorem oneStreamView_v2_actualWork_le_work
    (m : WireState oneStreamWireInterface) (pair : oneStreamWorld.Obs × Rat) :
    let p := oneStreamPerceptOf pair
    v2StepActualWork (AgentConfig.forWire oneStreamWireInterface) m
      p.obs p.reward p.available p.signals ≤
      (oneStreamView v2WireFactory).work m pair := by
  dsimp only
  rw [oneStreamView_v2_work_eq, v2Envelope_maxStepWorkUnits_eq]
  exact v2StepActualWork_le_bound (AgentConfig.forWire oneStreamWireInterface) m _ _ _ _

theorem oneStreamView_v2_resume_eq_resumeState (m : WireState oneStreamWireInterface) :
    (oneStreamView v2WireFactory).resume m =
        resumeState (AgentConfig.forWire oneStreamWireInterface) m ∧
      (oneStreamView v2WireFactory).resume m = m :=
  ⟨wireFactoryResume_v2_eq_resumeState oneStreamWireInterface m,
   wireFactoryResume_v2_eq oneStreamWireInterface m⟩

theorem wireSession_handshake_matches_oneStreamView :
    Acorn.Wire.Session.step (v2WireFactory.opsFor oneStreamWireInterface) .awaitingHandshake
      (.handshake ⟨currentProtocolVersion, oneStreamWireInterface, 0⟩) =
      .ok (.handshakeAck ⟨currentProtocolVersion, v2WireFactory.agentId, v2WireFactory.buildId,
          v2WireFactory.envelope oneStreamWireInterface⟩,
        .active (oneStreamView v2WireFactory).initial 0) := by
  simp [Acorn.Wire.Session.step, PolyWireFactory.opsFor, oneStreamView,
    wireFactoryOneStreamView, OneStream.learner, WorldInterface.couple, oneStreamWireAgent]

theorem wireSession_step_matches_oneStreamView
    (s : oneStreamWorld.State)
    (m : WireState oneStreamWireInterface)
    (t : Nat) (ht : t < 2 ^ 64) :
    let p := oneStreamPerceptOf (oneStreamWorld.observe s, oneStreamWorld.reward s)
    let ans := (oneStreamView v2WireFactory).answer s m false
    Acorn.Wire.Session.step (v2WireFactory.opsFor oneStreamWireInterface) (.active m t)
      (.stepPercept ⟨t.toUInt64, p⟩) =
      .ok (.stepAction ⟨t.toUInt64, ans.1⟩,
        .active ((oneStreamView v2WireFactory).kept s m false ans.2) (t + 1)) := by
  let p := oneStreamPerceptOf (oneStreamWorld.observe s, oneStreamWorld.reward s)
  have htNat : t.toUInt64.toNat = t := uint64_toNat_ofNat_lt ht
  have hLeg : p.available.allowed[(v2WireFactory.step oneStreamWireInterface m p).1] = true :=
    v2WireFactory_legal oneStreamWireInterface m p
  unfold Acorn.Wire.Session.step PolyWireFactory.opsFor
  simp only [htNat, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  change (if p.available.allowed[(v2WireFactory.step oneStreamWireInterface m p).1] = true then
      Except.ok
        (AgentMessage.stepAction
            ⟨t.toUInt64, (v2WireFactory.step oneStreamWireInterface m p).1⟩,
          SessionPhase.active (v2WireFactory.step oneStreamWireInterface m p).2 (t + 1))
    else Except.error WireError.illegalAction) = _
  rw [ite_eq_left hLeg]
  rfl

private theorem encodeState_length_pos (cfg : AgentConfig) (m : State cfg) :
    0 < (encodeState cfg m).length := by
  have hHdr := envelopeHeaderFormat_encode_length
    ⟨(v2EnvelopeSpec cfg).version, (v2EnvelopeSpec cfg).schemaTag,
      ((stateFormat cfg).encode m).length.toUInt32⟩
  unfold encodeState encodeEnvelope taggedFormat
  simp only [List.length_append]
  rw [hHdr]
  unfold envelopeHeaderBytes
  omega

def badEnvelopeV2WireFactory : PolyWireFactory WireState where
  agentId := v2WireFactory.agentId
  buildId := v2WireFactory.buildId
  envelope _ := ⟨0, 0⟩
  admitInterface := v2WireFactory.admitInterface
  init := v2WireFactory.init
  step := v2WireFactory.step

abbrev badV2WireFactory : PolyWireFactory WireState :=
  badEnvelopeV2WireFactory

def resettingV2WireFactory : PolyWireFactory WireState where
  agentId := v2WireFactory.agentId
  buildId := v2WireFactory.buildId
  envelope := v2WireFactory.envelope
  admitInterface := v2WireFactory.admitInterface
  init := v2WireFactory.init
  step w m p :=
    if m.prevStep.isSome then
      (p.available.firstLegal, v2WireFactory.init w 0)
    else
      v2WireFactory.step w m p

def learnsOnceV2WireFactory : PolyWireFactory WireState where
  agentId := v2WireFactory.agentId
  buildId := v2WireFactory.buildId
  envelope := v2WireFactory.envelope
  admitInterface := v2WireFactory.admitInterface
  init := v2WireFactory.init
  step w m p :=
    if m.prevStep.isSome then
      (p.available.firstLegal, m)
    else
      v2WireFactory.step w m p

def plansOnceV2WireFactory : PolyWireFactory WireState where
  agentId := v2WireFactory.agentId
  buildId := v2WireFactory.buildId
  envelope := v2WireFactory.envelope
  admitInterface := v2WireFactory.admitInterface
  init := v2WireFactory.init
  step w m p :=
    let out := v2WireFactory.step w m p
    if m.prevStep.isSome then
      (out.1,
        { out.2 with planner := { out.2.planner with totalBackups := m.planner.totalBackups } })
    else
      out

def doubleLearningV2WireFactory : PolyWireFactory WireState where
  agentId := v2WireFactory.agentId
  buildId := v2WireFactory.buildId
  envelope := v2WireFactory.envelope
  admitInterface := v2WireFactory.admitInterface
  init := v2WireFactory.init
  step w m p :=
    let out := v2WireFactory.step w m p
    if m.prevStep.isSome then
      (out.1,
        { out.2 with planner := { out.2.planner with stepsApplied := m.planner.stepsApplied + 2 } })
    else
      out

def zeroWorkEnvelopeV2WireFactory : PolyWireFactory WireState where
  agentId := v2WireFactory.agentId
  buildId := v2WireFactory.buildId
  envelope w := ⟨(v2WireFactory.envelope w).maxStateBytes, 0⟩
  admitInterface := v2WireFactory.admitInterface
  init := v2WireFactory.init
  step := v2WireFactory.step

def fakePlanDecrementV2WireFactory : PolyWireFactory WireState where
  agentId := v2WireFactory.agentId
  buildId := v2WireFactory.buildId
  envelope := v2WireFactory.envelope
  admitInterface := v2WireFactory.admitInterface
  init := v2WireFactory.init
  step w m p :=
    let out := v2WireFactory.step w m p
    if m.prevStep.isSome then
      (out.1,
        { out.2 with
          planner := { out.2.planner with totalBackups := m.planner.totalBackups - 1 } })
    else
      out

private theorem init_prevStep_none :
    (v2WireFactory.init oneStreamWireInterface 0).prevStep = none := by
  rw [v2WireFactory_init_eq]
  exact State.initial_prevStep _ 0

private theorem v2_step_prevStep_isSome (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamPolyInterface) :
    (v2WireFactory.step oneStreamWireInterface m p).2.prevStep.isSome = true := by
  have hStepEq := v2WireFactory_step_eq oneStreamWireInterface m p
  have hProj := v2WireStep_uniform_projection oneStreamWireInterface m p
  rw [hStepEq, hProj.2.2.2.2.2.1]
  rfl

private theorem step1_reaches_of_agree_step0 (factory : PolyWireFactory WireState)
    (m0 : WireState oneStreamWireInterface)
    (out0 : PolyAction oneStreamPolyInterface × WireState oneStreamWireInterface)
    (hInit : factory.init oneStreamWireInterface 0 = m0)
    (hStep0 : factory.step oneStreamWireInterface m0
        (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
          oneStreamWorld.reward oneStreamWorld.start)) = out0) :
    (oneStreamView factory).Takes neverStop 1
      (oneStreamWorld.step oneStreamWorld.start out0.1) out0.2 := by
  have hStart : (oneStreamView factory).Reaches neverStop 0 oneStreamWorld.start m0 := by
    rw [← hInit]
    exact .start
  have hNext : (oneStreamView factory).Reaches neverStop 1
      (oneStreamWorld.step oneStreamWorld.start out0.1) out0.2 := by
    have hRaw := WorldInterface.System.Reaches.next hStart (rfl :
      (oneStreamView factory).goesOn oneStreamWorld.start m0 (neverStop 0) = true)
    have hAns : (oneStreamView factory).answer oneStreamWorld.start m0 (neverStop 0) = out0 := by
      let p0 := oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
        oneStreamWorld.reward oneStreamWorld.start)
      change (id (factory.step oneStreamWireInterface m0 p0).1,
        (factory.step oneStreamWireInterface m0 p0).2) = out0
      rw [hStep0]
      rfl
    have hState : (oneStreamView factory).moved oneStreamWorld.start m0 (neverStop 0)
        ((oneStreamView factory).applied oneStreamWorld.start m0 (neverStop 0)
          ((oneStreamView factory).answer oneStreamWorld.start m0 (neverStop 0)).1) =
        oneStreamWorld.step oneStreamWorld.start out0.1 := by
      rw [hAns]; rfl
    have hMem : (oneStreamView factory).kept oneStreamWorld.start m0 (neverStop 0)
        ((oneStreamView factory).answer oneStreamWorld.start m0 (neverStop 0)).2 = out0.2 := by
      rw [hAns]; rfl
    rw [hState, hMem] at hRaw
    exact hRaw
  exact ⟨hNext, rfl⟩

private theorem stepUpdates_eq_of_step_eq (factory : PolyWireFactory WireState)
    (s : oneStreamWorld.State) (m : WireState oneStreamWireInterface)
    (ins : Bool)
    (hInit : factory.init oneStreamWireInterface 0 = v2WireFactory.init oneStreamWireInterface 0)
    (hStep : factory.step oneStreamWireInterface m
        (oneStreamPerceptOf (oneStreamWorld.observe s, oneStreamWorld.reward s)) =
      v2WireFactory.step oneStreamWireInterface m
        (oneStreamPerceptOf (oneStreamWorld.observe s, oneStreamWorld.reward s))) :
    (oneStreamView factory).stepUpdates s m ins =
      wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf v2WireFactory m
        (oneStreamWorld.observe s, oneStreamWorld.reward s) := by
  unfold OneStream.Learner.stepUpdates oneStreamView wireFactoryOneStreamView
    OneStream.learner WorldInterface.couple wireFactoryObservedUpdates
  dsimp only
  rw [hStep, hInit]

private theorem wireFactoryObservedUpdates_eq_reset_of
    (factory : PolyWireFactory WireState) (m next : WireState oneStreamWireInterface)
    (pair : oneStreamWorld.Obs × Rat)
    (hStep : (factory.step oneStreamWireInterface m (oneStreamPerceptOf pair)).2 = next)
    (hMSome : m.prevStep.isSome = true) (hNextNone : next.prevStep = none) :
    wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf factory m pair =
      [OneStream.Update.reset] := by
  unfold wireFactoryObservedUpdates wireFactoryIsReset
  dsimp only
  rw [hStep, hMSome, hNextNone]
  simp

private theorem wireFactoryObservedUpdates_eq_reset_of_queries
    (factory : PolyWireFactory WireState) (m next : WireState oneStreamWireInterface)
    (pair : oneStreamWorld.Obs × Rat)
    (hStep : (factory.step oneStreamWireInterface m (oneStreamPerceptOf pair)).2 = next)
    (hMPos : 0 < m.planner.queries.populatedCount)
    (hNextZero : next.planner.queries.populatedCount = 0) :
    wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf factory m pair =
      [OneStream.Update.reset] := by
  unfold wireFactoryObservedUpdates wireFactoryIsReset
  dsimp only
  rw [hStep, hNextZero, decide_eq_true hMPos]
  simp

private theorem nat_pos_and_zero_false (n : Nat) :
    (decide (0 < n) && (n == 0)) = false := by
  cases n <;> rfl

private theorem wireFactoryObservedUpdates_eq_nil_of
    (factory : PolyWireFactory WireState) (m : WireState oneStreamWireInterface)
    (pair : oneStreamWorld.Obs × Rat)
    (hStep : (factory.step oneStreamWireInterface m (oneStreamPerceptOf pair)).2 = m)
    (hMSome : m.prevStep.isSome = true) :
    wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf factory m pair = [] := by
  have hMNone : m.prevStep.isNone = false := by
    cases h : m.prevStep <;> simp [h] at hMSome ⊢
  unfold wireFactoryObservedUpdates wireFactoryIsReset
  dsimp only
  rw [hStep, hMSome, hMNone, nat_pos_and_zero_false, uint64_self_reset_false,
    bool_and_not_self, bool_and_not_self, bool_and_not_self, uint64_sub_self, uint64_sub_self]
  simp

private theorem wireFactoryObservedUpdates_not_mem_plan_of
    (factory : PolyWireFactory WireState) (m next : WireState oneStreamWireInterface)
    (pair : oneStreamWorld.Obs × Rat)
    (hStep : (factory.step oneStreamWireInterface m (oneStreamPerceptOf pair)).2 = next)
    (hBack : next.planner.totalBackups = m.planner.totalBackups) :
    OneStream.Update.plan ∉
      wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf factory m pair := by
  intro hMem
  unfold wireFactoryObservedUpdates at hMem
  dsimp only at hMem
  rw [hStep, hBack, uint64_sub_self] at hMem
  cases hR : wireFactoryIsReset oneStreamWireInterface
      (factory.init oneStreamWireInterface 0) m next
      (wireFactoryArrivingTransition oneStreamWireInterface m next
        (factory.step oneStreamWireInterface m (oneStreamPerceptOf pair)).1
        (oneStreamPerceptOf pair))
  · rw [hR] at hMem
    simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_zero, List.replicate_zero,
      List.append_nil, List.mem_replicate] at hMem
    exact nomatch hMem.2
  · rw [hR] at hMem
    simp only [↓reduceIte, List.replicate_zero, List.nil_append, List.mem_singleton] at hMem
    exact nomatch hMem

private theorem learnCount_replicate_learn (d : Datum) (n : Nat) :
    learnCount (List.replicate n (OneStream.Update.learn d)) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, learnCount_cons_learn, ih]

private theorem wireFactoryObservedUpdates_learnCount_two_of
    (factory : PolyWireFactory WireState) (m : WireState oneStreamWireInterface)
    (pair : oneStreamWorld.Obs × Rat)
    (hMSome : m.prevStep.isSome = true)
    (hMSteps : m.planner.stepsApplied = 0)
    (hStep : factory.step oneStreamWireInterface m (oneStreamPerceptOf pair) =
      let out := v2WireFactory.step oneStreamWireInterface m (oneStreamPerceptOf pair)
      (out.1, { out.2 with planner := { out.2.planner with
        stepsApplied := m.planner.stepsApplied + 2 } })) :
    learnCount
        (wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf factory m pair) =
      2 := by
  let p := oneStreamPerceptOf pair
  have hMNone : m.prevStep.isNone = false := by
    cases h : m.prevStep <;> simp [h] at hMSome ⊢
  obtain ⟨hRtu, prev, hPrevEq, hRtuF, hLat, hAct, hCtrl⟩ :=
    wireFactoryObservedUpdates_v2_transition oneStreamWireInterface m p
  have hPopPos :
      0 < (v2WireFactory.step oneStreamWireInterface m p).2.planner.queries.populatedCount :=
    v2WireFactory_step_queries_populatedCount_pos oneStreamWireInterface m p
  have hPopNeZero :
      ((v2WireFactory.step oneStreamWireInterface m p).2.planner.queries.populatedCount == 0) =
        false :=
    beq_false_of_ne (Nat.ne_of_gt hPopPos)
  have hArrTrue : wireFactoryArrivingTransition oneStreamWireInterface m
      { (v2WireFactory.step oneStreamWireInterface m p).2 with
        planner := { (v2WireFactory.step oneStreamWireInterface m p).2.planner with
          stepsApplied := m.planner.stepsApplied + 2 } }
      (v2WireFactory.step oneStreamWireInterface m p).1 p = true :=
    wireFactoryArrivingTransition_eq_true_of oneStreamWireInterface m _ _ p
      hRtu prev hPrevEq hRtuF hLat hAct hCtrl
  have hResetFalse : wireFactoryIsReset oneStreamWireInterface
      (factory.init oneStreamWireInterface 0) m
      { (v2WireFactory.step oneStreamWireInterface m p).2 with
        planner := { (v2WireFactory.step oneStreamWireInterface m p).2.planner with
          stepsApplied := m.planner.stepsApplied + 2 } } true = false := by
    unfold wireFactoryIsReset
    dsimp only
    rw [hPrevEq, hPopNeZero, hMSteps]
    simp only [Option.isNone_some, Bool.and_false, Bool.false_and, Bool.or_false,
      Bool.not_true, bne_self_eq_false]
  unfold wireFactoryObservedUpdates
  dsimp only
  rw [hStep]
  dsimp only
  rw [hArrTrue, hResetFalse]
  rw [hMNone, uint64_add_sub_cancel]
  have h2 : (2 : UInt64).toNat = 2 := rfl
  simp only [Bool.false_eq_true, ↓reduceIte, h2, List.append_nil,
    learnCount_append, learnCount_replicate_learn, learnCount_replicate_plan, Nat.add_zero]

private theorem resetting_step_of_none (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamPolyInterface) (h : m.prevStep = none) :
    resettingV2WireFactory.step oneStreamWireInterface m p =
      v2WireFactory.step oneStreamWireInterface m p := by
  simp [resettingV2WireFactory, h]

private theorem resetting_step_snd_of_some (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamPolyInterface) (h : m.prevStep.isSome = true) :
    (resettingV2WireFactory.step oneStreamWireInterface m p).2 =
      v2WireFactory.init oneStreamWireInterface 0 := by
  simp [resettingV2WireFactory, h]

private theorem learnsOnce_step_of_none (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamPolyInterface) (h : m.prevStep = none) :
    learnsOnceV2WireFactory.step oneStreamWireInterface m p =
      v2WireFactory.step oneStreamWireInterface m p := by
  simp [learnsOnceV2WireFactory, h]

private theorem learnsOnce_step_snd_of_some (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamPolyInterface) (h : m.prevStep.isSome = true) :
    (learnsOnceV2WireFactory.step oneStreamWireInterface m p).2 = m := by
  simp [learnsOnceV2WireFactory, h]

private theorem plansOnce_step_of_none (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamPolyInterface) (h : m.prevStep = none) :
    plansOnceV2WireFactory.step oneStreamWireInterface m p =
      v2WireFactory.step oneStreamWireInterface m p := by
  simp [plansOnceV2WireFactory, h]

private theorem plansOnce_step_snd_of_some (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamPolyInterface) (h : m.prevStep.isSome = true) :
    (plansOnceV2WireFactory.step oneStreamWireInterface m p).2 =
      { (v2WireFactory.step oneStreamWireInterface m p).2 with
        planner := { (v2WireFactory.step oneStreamWireInterface m p).2.planner with
          totalBackups := m.planner.totalBackups } } := by
  simp [plansOnceV2WireFactory, h]

private theorem doubleLearning_step_of_none (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamPolyInterface) (h : m.prevStep = none) :
    doubleLearningV2WireFactory.step oneStreamWireInterface m p =
      v2WireFactory.step oneStreamWireInterface m p := by
  simp [doubleLearningV2WireFactory, h]

private theorem doubleLearning_step_of_some (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamPolyInterface) (h : m.prevStep.isSome = true) :
    doubleLearningV2WireFactory.step oneStreamWireInterface m p =
      let out := v2WireFactory.step oneStreamWireInterface m p
      (out.1, { out.2 with
        planner := { out.2.planner with stepsApplied := m.planner.stepsApplied + 2 } }) := by
  simp [doubleLearningV2WireFactory, h]

private theorem fakePlanDecrement_step_of_none (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamPolyInterface) (h : m.prevStep = none) :
    fakePlanDecrementV2WireFactory.step oneStreamWireInterface m p =
      v2WireFactory.step oneStreamWireInterface m p := by
  simp [fakePlanDecrementV2WireFactory, h]

private theorem badEnvelope_resume_ne (m : WireState oneStreamWireInterface) :
    wireFactoryResume oneStreamWireInterface badEnvelopeV2WireFactory m ≠ m := by
  have hPos := encodeState_length_pos (AgentConfig.forWire oneStreamWireInterface) m
  have hNotLe : ¬ (encodeState (AgentConfig.forWire oneStreamWireInterface) m).length ≤
      (badEnvelopeV2WireFactory.envelope oneStreamWireInterface).maxStateBytes.toNat := by
    change ¬ _ ≤ 0
    omega
  unfold wireFactoryResume
  dsimp only
  rw [ite_eq_right hNotLe]
  exact resumeFallbackState_ne m

theorem oneStreamView_refutes_badEnvelope :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView badEnvelopeV2WireFactory) := by
  intro hMeets
  have hResume := (oneStream_meets.mp hMeets).2.2.2.2.2.2.2
  have hStop : (oneStreamView badEnvelopeV2WireFactory).Stops stopAtOnce 0 oneStreamWorld.start
      (badEnvelopeV2WireFactory.init oneStreamWireInterface 0) := ⟨.start, rfl⟩
  exact badEnvelope_resume_ne _ (hResume stopAtOnce 0 oneStreamWorld.start _ hStop)

theorem oneStreamView_refutes_bad :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView badV2WireFactory) :=
  oneStreamView_refutes_badEnvelope

theorem oneStreamView_no_bad_impl :
    ¬ ∃ v : ImplementationVia oneStreamDeliverable oneStreamView,
      @Eq (PolyWireFactory WireState) v.subject badV2WireFactory :=
  ImplementationVia.refutes oneStreamView_refutes_bad

theorem oneStreamView_nonConstant :
    oneStreamView badV2WireFactory ≠ oneStreamView v2WireFactory := by
  intro hEq
  exact oneStreamView_refutes_bad (hEq.symm ▸ v2WireFactory_meets_oneStream)

private theorem oneStreamView_refutes_resetting_aux
    (m0 : WireState oneStreamWireInterface)
    (out0 : PolyAction oneStreamPolyInterface × WireState oneStreamWireInterface)
    (hInit : resettingV2WireFactory.init oneStreamWireInterface 0 = m0)
    (hM0None : m0.prevStep = none)
    (hOut0 : v2WireFactory.step oneStreamWireInterface m0
        (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
          oneStreamWorld.reward oneStreamWorld.start)) = out0)
    (hM1Some : out0.2.prevStep.isSome = true) :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView resettingV2WireFactory) := by
  intro hMeets
  have hNoReset := (oneStream_meets.mp hMeets).2.2.2.2.2.1
  have hStep0 : resettingV2WireFactory.step oneStreamWireInterface m0
      (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
        oneStreamWorld.reward oneStreamWorld.start)) = out0 :=
    (resetting_step_of_none m0 _ hM0None).trans hOut0
  have hTakes1 := step1_reaches_of_agree_step0 resettingV2WireFactory m0 out0 hInit hStep0
  have hNotMem := hNoReset neverStop 1 (oneStreamWorld.step oneStreamWorld.start out0.1)
    out0.2 hTakes1
  apply hNotMem
  change OneStream.Update.reset ∈
    wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf resettingV2WireFactory
      out0.2 (oneStreamWorld.observe (oneStreamWorld.step oneStreamWorld.start out0.1),
        oneStreamWorld.reward (oneStreamWorld.step oneStreamWorld.start out0.1))
  rw [wireFactoryObservedUpdates_eq_reset_of resettingV2WireFactory out0.2
    (v2WireFactory.init oneStreamWireInterface 0) _
    (resetting_step_snd_of_some out0.2 _ hM1Some) hM1Some init_prevStep_none]
  exact List.mem_singleton_self _

theorem oneStreamView_refutes_resetting :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView resettingV2WireFactory) :=
  oneStreamView_refutes_resetting_aux
    (v2WireFactory.init oneStreamWireInterface 0)
    (v2WireFactory.step oneStreamWireInterface (v2WireFactory.init oneStreamWireInterface 0)
      (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
        oneStreamWorld.reward oneStreamWorld.start)))
    rfl init_prevStep_none rfl (v2_step_prevStep_isSome _ _)

theorem oneStreamView_no_resetting_impl :
    ¬ ∃ v : ImplementationVia oneStreamDeliverable oneStreamView,
      @Eq (PolyWireFactory WireState) v.subject resettingV2WireFactory :=
  ImplementationVia.refutes oneStreamView_refutes_resetting

theorem oneStreamView_nonConstant_resetting :
    oneStreamView resettingV2WireFactory ≠ oneStreamView v2WireFactory := by
  intro hEq
  exact oneStreamView_refutes_resetting (hEq.symm ▸ v2WireFactory_meets_oneStream)

private theorem oneStreamView_refutes_learnsOnce_aux
    (m0 : WireState oneStreamWireInterface)
    (out0 : PolyAction oneStreamPolyInterface × WireState oneStreamWireInterface)
    (hInit : learnsOnceV2WireFactory.init oneStreamWireInterface 0 = m0)
    (hM0None : m0.prevStep = none)
    (hOut0 : v2WireFactory.step oneStreamWireInterface m0
        (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
          oneStreamWorld.reward oneStreamWorld.start)) = out0)
    (hM1Some : out0.2.prevStep.isSome = true) :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView learnsOnceV2WireFactory) := by
  intro hMeets
  have hEvery := (oneStream_meets.mp hMeets).2.2.2.1
  have hStep0Eq := learnsOnce_step_of_none m0
    (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
      oneStreamWorld.reward oneStreamWorld.start)) hM0None
  have hStep0 : learnsOnceV2WireFactory.step oneStreamWireInterface m0
      (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
        oneStreamWorld.reward oneStreamWorld.start)) = out0 :=
    hStep0Eq.trans hOut0
  have hTakes0 : (oneStreamView learnsOnceV2WireFactory).Takes neverStop 0
      oneStreamWorld.start m0 := by
    rw [← hInit]
    exact takes_first rfl
  have hLearns0 : OneStream.Update.learn (.stream 0) ∈
      (oneStreamView learnsOnceV2WireFactory).stepUpdates oneStreamWorld.start m0
        (neverStop 0) := by
    rw [stepUpdates_eq_of_step_eq learnsOnceV2WireFactory oneStreamWorld.start m0 (neverStop 0)
      rfl hStep0Eq, wireFactoryObservedUpdates_v2_eq]
    exact List.mem_cons_self
  have hTakes1 := step1_reaches_of_agree_step0 learnsOnceV2WireFactory m0 out0 hInit hStep0
  obtain ⟨d, hd⟩ := hEvery
    ⟨neverStop, 0, oneStreamWorld.start, m0, .stream 0, hTakes0, hLearns0⟩
    neverStop 1 (oneStreamWorld.step oneStreamWorld.start out0.1) out0.2 hTakes1
  change OneStream.Update.learn d ∈
    wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf learnsOnceV2WireFactory
      out0.2 (oneStreamWorld.observe (oneStreamWorld.step oneStreamWorld.start out0.1),
        oneStreamWorld.reward (oneStreamWorld.step oneStreamWorld.start out0.1)) at hd
  rw [wireFactoryObservedUpdates_eq_nil_of learnsOnceV2WireFactory out0.2 _
    (learnsOnce_step_snd_of_some out0.2 _ hM1Some) hM1Some] at hd
  exact nomatch hd

theorem oneStreamView_refutes_learnsOnce :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView learnsOnceV2WireFactory) :=
  oneStreamView_refutes_learnsOnce_aux
    (v2WireFactory.init oneStreamWireInterface 0)
    (v2WireFactory.step oneStreamWireInterface (v2WireFactory.init oneStreamWireInterface 0)
      (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
        oneStreamWorld.reward oneStreamWorld.start)))
    rfl init_prevStep_none rfl (v2_step_prevStep_isSome _ _)

theorem oneStreamView_no_learnsOnce_impl :
    ¬ ∃ v : ImplementationVia oneStreamDeliverable oneStreamView,
      @Eq (PolyWireFactory WireState) v.subject learnsOnceV2WireFactory :=
  ImplementationVia.refutes oneStreamView_refutes_learnsOnce

private theorem oneStreamView_refutes_plansOnce_aux
    (m0 : WireState oneStreamWireInterface)
    (out0 : PolyAction oneStreamPolyInterface × WireState oneStreamWireInterface)
    (hInit : plansOnceV2WireFactory.init oneStreamWireInterface 0 = m0)
    (hM0None : m0.prevStep = none)
    (hOut0 : v2WireFactory.step oneStreamWireInterface m0
        (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
          oneStreamWorld.reward oneStreamWorld.start)) = out0)
    (hM1Some : out0.2.prevStep.isSome = true) :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView plansOnceV2WireFactory) := by
  intro hMeets
  have hEvery := (oneStream_meets.mp hMeets).2.2.2.2.1
  have hStep0Eq := plansOnce_step_of_none m0
    (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
      oneStreamWorld.reward oneStreamWorld.start)) hM0None
  have hStep0 : plansOnceV2WireFactory.step oneStreamWireInterface m0
      (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
        oneStreamWorld.reward oneStreamWorld.start)) = out0 :=
    hStep0Eq.trans hOut0
  have hTakes0 : (oneStreamView plansOnceV2WireFactory).Takes neverStop 0
      oneStreamWorld.start m0 := by
    rw [← hInit]
    exact takes_first rfl
  have hPlans0 : OneStream.Update.plan ∈
      (oneStreamView plansOnceV2WireFactory).stepUpdates oneStreamWorld.start m0
        (neverStop 0) := by
    rw [stepUpdates_eq_of_step_eq plansOnceV2WireFactory oneStreamWorld.start m0 (neverStop 0)
      rfl hStep0Eq, wireFactoryObservedUpdates_v2_eq_stepReceipt]
    exact v2Step_updates_plansEveryStep (AgentConfig.forWire oneStreamWireInterface) m0 _ _ _ _
  have hTakes1 := step1_reaches_of_agree_step0 plansOnceV2WireFactory m0 out0 hInit hStep0
  let s1 := oneStreamWorld.step oneStreamWorld.start out0.1
  have hPlans1 := hEvery
    ⟨neverStop, 0, oneStreamWorld.start, m0, hTakes0, hPlans0⟩
    neverStop 1 s1 out0.2 hTakes1
  change OneStream.Update.plan ∈
    wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf plansOnceV2WireFactory
      out0.2 (oneStreamWorld.observe s1, oneStreamWorld.reward s1) at hPlans1
  exact wireFactoryObservedUpdates_not_mem_plan_of plansOnceV2WireFactory out0.2 _
    (oneStreamWorld.observe s1, oneStreamWorld.reward s1)
    (plansOnce_step_snd_of_some out0.2 _ hM1Some) rfl hPlans1

theorem oneStreamView_refutes_plansOnce :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView plansOnceV2WireFactory) :=
  oneStreamView_refutes_plansOnce_aux
    (v2WireFactory.init oneStreamWireInterface 0)
    (v2WireFactory.step oneStreamWireInterface (v2WireFactory.init oneStreamWireInterface 0)
      (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
        oneStreamWorld.reward oneStreamWorld.start)))
    rfl init_prevStep_none rfl (v2_step_prevStep_isSome _ _)

theorem oneStreamView_no_plansOnce_impl :
    ¬ ∃ v : ImplementationVia oneStreamDeliverable oneStreamView,
      @Eq (PolyWireFactory WireState) v.subject plansOnceV2WireFactory :=
  ImplementationVia.refutes oneStreamView_refutes_plansOnce

private theorem oneStreamView_refutes_doubleLearning_aux
    (m0 : WireState oneStreamWireInterface)
    (out0 : PolyAction oneStreamPolyInterface × WireState oneStreamWireInterface)
    (hInit : doubleLearningV2WireFactory.init oneStreamWireInterface 0 = m0)
    (hM0None : m0.prevStep = none)
    (hOut0 : v2WireFactory.step oneStreamWireInterface m0
        (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
          oneStreamWorld.reward oneStreamWorld.start)) = out0)
    (hM1Some : out0.2.prevStep.isSome = true)
    (hM1Steps : out0.2.planner.stepsApplied = 0) :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView doubleLearningV2WireFactory) := by
  intro hMeets
  have hArr := (oneStream_meets.mp hMeets).1
  have hStep0 : doubleLearningV2WireFactory.step oneStreamWireInterface m0
      (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
        oneStreamWorld.reward oneStreamWorld.start)) = out0 :=
    (doubleLearning_step_of_none m0 _ hM0None).trans hOut0
  have hTakes1 := step1_reaches_of_agree_step0 doubleLearningV2WireFactory m0 out0 hInit hStep0
  let s1 := oneStreamWorld.step oneStreamWorld.start out0.1
  have hLe1 := (hArr neverStop 1 s1 out0.2 hTakes1).1
  change learnCount
      (wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf
        doubleLearningV2WireFactory out0.2
        (oneStreamWorld.observe s1, oneStreamWorld.reward s1)) ≤ 1 at hLe1
  rw [wireFactoryObservedUpdates_learnCount_two_of doubleLearningV2WireFactory out0.2
    (oneStreamWorld.observe s1, oneStreamWorld.reward s1)
    hM1Some hM1Steps (doubleLearning_step_of_some out0.2 _ hM1Some)] at hLe1
  omega

private theorem init_stepsApplied_zero (w : WireInterface) (seed : UInt64) :
    (v2WireFactory.init w seed).planner.stepsApplied = 0 := by
  rw [v2WireFactory_init_eq]
  exact State.initial_stepsApplied (AgentConfig.forWire w) seed

private theorem init_queries_populatedCount_zero (w : WireInterface) (seed : UInt64) :
    (v2WireFactory.init w seed).planner.queries.populatedCount = 0 := by
  rw [v2WireFactory_init_eq, State.initial_planner]
  exact (Acorn.V2.AmortizedPlanner.QuerySet.initial_fields _ _ _ _ _).2.2

theorem oneStreamView_refutes_doubleLearning :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView doubleLearningV2WireFactory) := by
  have hM1Steps :
      (v2WireFactory.step oneStreamWireInterface (v2WireFactory.init oneStreamWireInterface 0)
        (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
          oneStreamWorld.reward oneStreamWorld.start))).2.planner.stepsApplied = 0 := by
    have hProj := v2WireStep_uniform_projection oneStreamWireInterface
      (v2WireFactory.init oneStreamWireInterface 0)
      (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
        oneStreamWorld.reward oneStreamWorld.start))
    rw [v2WireFactory_step_eq, hProj.2.2.2.2.2.2.1, init_prevStep_none]
    exact init_stepsApplied_zero oneStreamWireInterface 0
  exact oneStreamView_refutes_doubleLearning_aux
    (v2WireFactory.init oneStreamWireInterface 0)
    (v2WireFactory.step oneStreamWireInterface (v2WireFactory.init oneStreamWireInterface 0)
      (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
        oneStreamWorld.reward oneStreamWorld.start)))
    rfl init_prevStep_none rfl (v2_step_prevStep_isSome _ _) hM1Steps

theorem oneStreamView_no_doubleLearning_impl :
    ¬ ∃ v : ImplementationVia oneStreamDeliverable oneStreamView,
      @Eq (PolyWireFactory WireState) v.subject doubleLearningV2WireFactory :=
  ImplementationVia.refutes oneStreamView_refutes_doubleLearning

private theorem oneStreamView_reaches_neverStop_ge (factory : PolyWireFactory WireState) :
    ∀ t : Nat, ∃ s : Nat, ∃ m : WireState oneStreamWireInterface,
      (oneStreamView factory).Takes neverStop t s m ∧ t ≤ s := by
  intro t
  induction t with
  | zero =>
    refine ⟨0, factory.init oneStreamWireInterface 0,
      ⟨.start, rfl⟩, Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨s, m, ⟨hReach, _⟩, hGe⟩ := ih
    have hNext := WorldInterface.System.Reaches.next hReach (rfl :
      (oneStreamView factory).goesOn s m (neverStop t) = true)
    refine ⟨s + 1 + ((factory.step oneStreamWireInterface m
        (oneStreamPerceptOf (s, oneStreamWorld.reward s))).1).val, _, ⟨hNext, rfl⟩, ?_⟩
    omega

theorem oneStreamView_refutes_zeroWorkEnvelope :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView zeroWorkEnvelopeV2WireFactory) := by
  intro hMeets
  obtain ⟨W, hBound⟩ := (oneStream_meets.mp hMeets).2.1
  obtain ⟨s, m, hTakes, hGe⟩ :=
    oneStreamView_reaches_neverStop_ge zeroWorkEnvelopeV2WireFactory (W + 1)
  have hLe := (hBound neverStop (W + 1) s m hTakes).1
  have hUpsEq :
      wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf
        zeroWorkEnvelopeV2WireFactory m (s, oneStreamWorld.reward s) =
      wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf
        v2WireFactory m (s, oneStreamWorld.reward s) := rfl
  have hWorkGt :
      ¬ (wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf
          zeroWorkEnvelopeV2WireFactory m (s, oneStreamWorld.reward s)).length ≤
        (zeroWorkEnvelopeV2WireFactory.envelope oneStreamWireInterface).maxStepWorkUnits.toNat := by
    rw [hUpsEq, wireFactoryObservedUpdates_v2_eq, List.length_cons, List.length_replicate]
    change ¬ _ ≤ 0
    omega
  change (if (wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf
        zeroWorkEnvelopeV2WireFactory m (s, oneStreamWorld.reward s)).length ≤
      (zeroWorkEnvelopeV2WireFactory.envelope oneStreamWireInterface).maxStepWorkUnits.toNat then
    (zeroWorkEnvelopeV2WireFactory.envelope oneStreamWireInterface).maxStepWorkUnits.toNat
    else s) ≤ W at hLe
  rw [ite_eq_right hWorkGt] at hLe
  omega

theorem oneStreamView_no_zeroWorkEnvelope_impl :
    ¬ ∃ v : ImplementationVia oneStreamDeliverable oneStreamView,
      @Eq (PolyWireFactory WireState) v.subject zeroWorkEnvelopeV2WireFactory :=
  ImplementationVia.refutes oneStreamView_refutes_zeroWorkEnvelope

theorem oneStreamView_nonConstant_zeroWorkEnvelope :
    oneStreamView zeroWorkEnvelopeV2WireFactory ≠ oneStreamView v2WireFactory := by
  intro hEq
  exact oneStreamView_refutes_zeroWorkEnvelope (hEq.symm ▸ v2WireFactory_meets_oneStream)

private theorem fakePlanDecrement_reaches_step1
    (m0 : WireState oneStreamWireInterface)
    (out0 : PolyAction oneStreamPolyInterface × WireState oneStreamWireInterface)
    (hInit : fakePlanDecrementV2WireFactory.init oneStreamWireInterface 0 = m0)
    (hStep0 : fakePlanDecrementV2WireFactory.step oneStreamWireInterface m0
        (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
          oneStreamWorld.reward oneStreamWorld.start)) = out0)
    (hSome : out0.2.prevStep.isSome = true) :
    ∃ s : Nat, ∃ m : WireState oneStreamWireInterface,
      (oneStreamView fakePlanDecrementV2WireFactory).Takes neverStop 1 s m ∧
        1 ≤ s ∧ m.prevStep.isSome = true :=
  ⟨0 + 1 + out0.1.val, out0.2,
    step1_reaches_of_agree_step0 fakePlanDecrementV2WireFactory m0 out0 hInit hStep0,
    Nat.le_add_right 1 out0.1.val, hSome⟩

private theorem fakePlanDecrement_reaches_neverStop :
    ∀ t : Nat, ∃ s : Nat, ∃ m : WireState oneStreamWireInterface,
      (oneStreamView fakePlanDecrementV2WireFactory).Takes neverStop (t + 1) s m ∧
        t + 1 ≤ s ∧ m.prevStep.isSome = true := by
  intro t
  induction t with
  | zero =>
    exact fakePlanDecrement_reaches_step1
      (v2WireFactory.init oneStreamWireInterface 0)
      (v2WireFactory.step oneStreamWireInterface (v2WireFactory.init oneStreamWireInterface 0)
        (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
          oneStreamWorld.reward oneStreamWorld.start)))
      rfl
      (fakePlanDecrement_step_of_none (v2WireFactory.init oneStreamWireInterface 0) _
        init_prevStep_none)
      (v2_step_prevStep_isSome _ _)
  | succ t ih =>
    obtain ⟨s, m, ⟨hReach, _⟩, hGe, hSome⟩ := ih
    have hNext := WorldInterface.System.Reaches.next hReach (rfl :
      (oneStreamView fakePlanDecrementV2WireFactory).goesOn s m (neverStop (t + 1)) = true)
    refine ⟨s + 1 + ((fakePlanDecrementV2WireFactory.step oneStreamWireInterface m
        (oneStreamPerceptOf (s, oneStreamWorld.reward s))).1).val, _, ⟨hNext, rfl⟩, ?_, ?_⟩
    · omega
    · let p := oneStreamPerceptOf (s, oneStreamWorld.reward s)
      have hStepEq := v2WireFactory_step_eq oneStreamWireInterface m p
      have hProj := v2WireStep_uniform_projection oneStreamWireInterface m p
      change (fakePlanDecrementV2WireFactory.step oneStreamWireInterface m p).2.prevStep.isSome =
        true
      simp only [fakePlanDecrementV2WireFactory, hSome, ↓reduceIte]
      rw [hStepEq, hProj.2.2.2.2.2.1]
      rfl

theorem oneStreamView_refutes_fakePlanDecrement :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView fakePlanDecrementV2WireFactory) := by
  intro hMeets
  obtain ⟨W, hBound⟩ := (oneStream_meets.mp hMeets).2.1
  obtain ⟨s, m, hTakes, hGe, hMSome⟩ := fakePlanDecrement_reaches_neverStop W
  have hLe := (hBound neverStop (W + 1) s m hTakes).1
  let p := oneStreamPerceptOf (s, oneStreamWorld.reward s)
  let out := v2WireFactory.step oneStreamWireInterface m p
  have hStep : fakePlanDecrementV2WireFactory.step oneStreamWireInterface m p =
      (out.1, { out.2 with
        planner := { out.2.planner with totalBackups := m.planner.totalBackups - 1 } }) := by
    simp [fakePlanDecrementV2WireFactory, hMSome, out]
  obtain ⟨hRtu, prev, hPrevEq, hRtuF, hLat, hAct, hCtrl⟩ :=
    wireFactoryObservedUpdates_v2_transition oneStreamWireInterface m p
  have hPopPos : 0 < out.2.planner.queries.populatedCount :=
    v2WireFactory_step_queries_populatedCount_pos oneStreamWireInterface m p
  have hPopNeZero : (out.2.planner.queries.populatedCount == 0) = false :=
    beq_false_of_ne (Nat.ne_of_gt hPopPos)
  have hStepsEq : out.2.planner.stepsApplied = m.planner.stepsApplied + 1 := by
    have hProj := v2WireStep_uniform_projection oneStreamWireInterface m p
    have hEq := v2WireFactory_step_eq oneStreamWireInterface m p
    dsimp only [out]
    rw [hEq, hProj.2.2.2.2.2.2.1, hMSome]
    rfl
  have hArrTrue : wireFactoryArrivingTransition oneStreamWireInterface m
      { out.2 with planner := { out.2.planner with
        totalBackups := m.planner.totalBackups - 1 } } out.1 p = true :=
    wireFactoryArrivingTransition_eq_true_of oneStreamWireInterface m _ _ p
      hRtu prev hPrevEq hRtuF hLat hAct hCtrl
  have hResetFalse : wireFactoryIsReset oneStreamWireInterface
      (fakePlanDecrementV2WireFactory.init oneStreamWireInterface 0) m
      { out.2 with planner := { out.2.planner with
        totalBackups := m.planner.totalBackups - 1 } } true = false := by
    unfold wireFactoryIsReset
    dsimp only
    rw [hPrevEq, hPopNeZero, hStepsEq, uint64_succ_reset_false]
    simp only [Option.isNone_some, Bool.and_false, Bool.false_and, Bool.or_false,
      Bool.not_true]
  have hUpsGe : 2 ^ 64 - 1 ≤
      (wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf
        fakePlanDecrementV2WireFactory m (s, oneStreamWorld.reward s)).length := by
    unfold wireFactoryObservedUpdates
    dsimp only
    rw [hStep]
    dsimp only
    rw [hArrTrue, hResetFalse]
    rw [uint64_sub_one_sub_self]
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_replicate,
      List.length_nil]
    omega
  have hMaxLt :
      (fakePlanDecrementV2WireFactory.envelope oneStreamWireInterface).maxStepWorkUnits.toNat <
        2 ^ 64 - 1 := by
    change (v2WireFactory.envelope oneStreamWireInterface).maxStepWorkUnits.toNat < 2 ^ 64 - 1
    rw [v2Envelope_maxStepWorkUnits_eq]
    have hParam := AgentConfig.default_compact_paramCount
      oneStreamWireInterface.iface.maxActions oneStreamWireInterface.actionsBounded
    unfold v2StepUnitWorkBound AgentConfig.forWire
    rw [hParam]
    unfold oneStreamWireInterface oneStreamPolyInterface
    decide
  have hWorkGt :
      ¬ (wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf
          fakePlanDecrementV2WireFactory m (s, oneStreamWorld.reward s)).length ≤
        (fakePlanDecrementV2WireFactory.envelope oneStreamWireInterface).maxStepWorkUnits.toNat :=
    Nat.not_le.mpr (Nat.lt_of_lt_of_le hMaxLt hUpsGe)
  change (if (wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf
        fakePlanDecrementV2WireFactory m (s, oneStreamWorld.reward s)).length ≤
      (fakePlanDecrementV2WireFactory.envelope oneStreamWireInterface).maxStepWorkUnits.toNat then
    (fakePlanDecrementV2WireFactory.envelope oneStreamWireInterface).maxStepWorkUnits.toNat
    else s) ≤ W at hLe
  rw [ite_eq_right hWorkGt] at hLe
  omega

theorem oneStreamView_no_fakePlanDecrement_impl :
    ¬ ∃ v : ImplementationVia oneStreamDeliverable oneStreamView,
      @Eq (PolyWireFactory WireState) v.subject fakePlanDecrementV2WireFactory :=
  ImplementationVia.refutes oneStreamView_refutes_fakePlanDecrement

theorem oneStreamView_nonConstant_fakePlanDecrement :
    oneStreamView fakePlanDecrementV2WireFactory ≠ oneStreamView v2WireFactory := by
  intro hEq
  exact oneStreamView_refutes_fakePlanDecrement (hEq.symm ▸ v2WireFactory_meets_oneStream)

def stubDummyPrev (cfg : AgentConfig) : PrevStep cfg where
  rtuFeats := Vector.replicate cfg.rtuFeatureDim ⟨Binary32.zero, by decide⟩
  latent := Vector.replicate cfg.latentDim Acorn.V2.LatentActionModel.zeroLatent
  action :=
    if h : 1 < cfg.maxActions.word.toNat then ⟨1, h⟩
    else ⟨0, cfg.maxActions.positive⟩
  behaviorProb := Acorn.V2.LatentActionModel.zeroUnit
  targetProb := Acorn.V2.LatentActionModel.zeroUnit
  optionTargetProbs := Vector.replicate cfg.optionCount Acorn.V2.LatentActionModel.zeroUnit

def counterStubV2WireFactory : PolyWireFactory WireState where
  agentId := v2WireFactory.agentId
  buildId := v2WireFactory.buildId
  envelope := v2WireFactory.envelope
  admitInterface := v2WireFactory.admitInterface
  init := v2WireFactory.init
  step w m p :=
    let cfg := AgentConfig.forWire w
    let act := p.available.firstLegal
    let wrongAct : Fin cfg.maxActions.word.toNat :=
      ⟨(act.val + 1) % cfg.maxActions.word.toNat, Nat.mod_lt _ cfg.maxActions.positive⟩
    (act,
      { m with
        planner :=
          { m.planner with
            stepsApplied :=
              if m.prevStep.isSome then m.planner.stepsApplied + 1 else m.planner.stepsApplied
            totalBackups := m.planner.totalBackups + cfg.planBudget.toUInt64 }
        prevStep := some { stubDummyPrev cfg with action := wrongAct } })

private theorem counterStub_arriving_false (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamWireInterface.iface) :
    let out := counterStubV2WireFactory.step oneStreamWireInterface m p
    wireFactoryArrivingTransition oneStreamWireInterface m out.2 out.1 p = false := by
  unfold wireFactoryArrivingTransition counterStubV2WireFactory
  dsimp only
  have hNe : (p.available.firstLegal.val + 1) %
      (AgentConfig.forWire oneStreamWireInterface).maxActions.word.toNat ≠
      p.available.firstLegal.val := by
    have hLt : p.available.firstLegal.val < 2 := p.available.firstLegal.isLt
    change (p.available.firstLegal.val + 1) % 2 ≠ p.available.firstLegal.val
    omega
  rw [beq_false_of_ne hNe]
  simp only [Bool.and_false, Bool.false_and]

private theorem counterStub_step0_isReset_false (init0 m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamWireInterface.iface)
    (hSome : m.prevStep.isSome = false)
    (hPop : decide (0 < m.planner.queries.populatedCount) = false)
    (hSteps : m.planner.stepsApplied = 0) :
    wireFactoryIsReset oneStreamWireInterface init0 m
      (counterStubV2WireFactory.step oneStreamWireInterface m p).2 false = false := by
  unfold wireFactoryIsReset counterStubV2WireFactory
  dsimp only
  rw [hSome, hPop, hSteps]
  simp only [Bool.false_and, Bool.false_or, bne_self_eq_false]

private theorem counterStub_step1_isReset_false (init0 m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamWireInterface.iface)
    (hPop : decide (0 < m.planner.queries.populatedCount) = false)
    (hSteps : m.planner.stepsApplied = 0) :
    wireFactoryIsReset oneStreamWireInterface init0 m
      (counterStubV2WireFactory.step oneStreamWireInterface m p).2 false = false := by
  unfold wireFactoryIsReset counterStubV2WireFactory
  dsimp only
  rw [hPop, hSteps, bool_and_not_self, bool_and_not_self, bool_and_not_self]
  simp only [Option.isNone_some, Bool.and_false, Bool.false_and, Bool.or_false,
    bne_self_eq_false]

private theorem counterStub_observed_learnCount_zero (m : WireState oneStreamWireInterface)
    (pair : oneStreamWorld.Obs × Rat)
    (hSome : m.prevStep.isSome = false)
    (hIsNone : m.prevStep.isNone = true)
    (hPop : decide (0 < m.planner.queries.populatedCount) = false)
    (hSteps : m.planner.stepsApplied = 0) :
    learnCount (wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf
      counterStubV2WireFactory m pair) = 0 := by
  have hArrFalse := counterStub_arriving_false m (oneStreamPerceptOf pair)
  have hResetFalse := counterStub_step0_isReset_false
    (counterStubV2WireFactory.init oneStreamWireInterface 0) m (oneStreamPerceptOf pair)
    hSome hPop hSteps
  unfold wireFactoryObservedUpdates
  dsimp only
  rw [hArrFalse, hResetFalse]
  dsimp only [counterStubV2WireFactory]
  rw [hSome, hIsNone]
  simp only [Bool.false_eq_true, ↓reduceIte, uint64_sub_self, UInt64.toNat_zero, Nat.add_zero,
    List.replicate_zero, List.nil_append, List.append_nil, learnCount_replicate_plan]

private theorem counterStub_observed_mem_stream1 (m : WireState oneStreamWireInterface)
    (pair : oneStreamWorld.Obs × Rat)
    (hSome : m.prevStep.isSome = true)
    (hNone : m.prevStep.isNone = false)
    (hPop : decide (0 < m.planner.queries.populatedCount) = false)
    (hSteps : m.planner.stepsApplied = 0) :
    OneStream.Update.learn (.stream 1) ∈
      wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf
        counterStubV2WireFactory m pair := by
  have hArrFalse := counterStub_arriving_false m (oneStreamPerceptOf pair)
  have hResetFalse := counterStub_step1_isReset_false
    (counterStubV2WireFactory.init oneStreamWireInterface 0) m (oneStreamPerceptOf pair)
    hPop hSteps
  unfold wireFactoryObservedUpdates
  dsimp only
  rw [hArrFalse, hResetFalse]
  dsimp only [counterStubV2WireFactory]
  rw [hSome, hNone]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  simp only [Bool.false_eq_true, ↓reduceIte, uint64_add_sub_cancel, h1, List.replicate_one,
    List.singleton_append, List.append_nil, List.mem_cons]
  exact Or.inl trivial

private theorem counterStub_init (w : WireInterface) (seed : UInt64) :
    counterStubV2WireFactory.init w seed = v2WireFactory.init w seed := rfl

theorem counterStub_step0_no_fabricated_learn :
    learnCount
        ((oneStreamView counterStubV2WireFactory).stepUpdates oneStreamWorld.start
          (counterStubV2WireFactory.init oneStreamWireInterface 0) (neverStop 0)) = 0 :=
  counterStub_observed_learnCount_zero
    (counterStubV2WireFactory.init oneStreamWireInterface 0)
    (oneStreamWorld.observe oneStreamWorld.start, oneStreamWorld.reward oneStreamWorld.start)
    (by rw [counterStub_init, init_prevStep_none]; rfl)
    (by rw [counterStub_init, init_prevStep_none]; rfl)
    (by rw [counterStub_init, init_queries_populatedCount_zero oneStreamWireInterface 0]; rfl)
    (by rw [counterStub_init]; exact init_stepsApplied_zero oneStreamWireInterface 0)

theorem oneStreamView_refutes_counterStub :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView counterStubV2WireFactory) := by
  intro hMeets
  have hArr := (oneStream_meets.mp hMeets).1
  let m0 := v2WireFactory.init oneStreamWireInterface 0
  let pair0 : oneStreamWorld.Obs × Rat :=
    (oneStreamWorld.observe oneStreamWorld.start, oneStreamWorld.reward oneStreamWorld.start)
  let out0 := counterStubV2WireFactory.step oneStreamWireInterface m0 (oneStreamPerceptOf pair0)
  have hTakes1 := step1_reaches_of_agree_step0 counterStubV2WireFactory m0 out0
    (counterStub_init oneStreamWireInterface 0).symm rfl
  let s1 := oneStreamWorld.step oneStreamWorld.start out0.1
  let pair1 : oneStreamWorld.Obs × Rat := (oneStreamWorld.observe s1, oneStreamWorld.reward s1)
  have hStream0 := (hArr neverStop 1 s1 out0.2 hTakes1).2 (.stream 1)
  have hM1PopDec : decide (0 < out0.2.planner.queries.populatedCount) = false := by
    rw [show out0.2.planner.queries.populatedCount = 0 from
      init_queries_populatedCount_zero oneStreamWireInterface 0]
    rfl
  have hM1Steps : out0.2.planner.stepsApplied = 0 := by
    change (if m0.prevStep.isSome then m0.planner.stepsApplied + 1 else m0.planner.stepsApplied) = 0
    rw [init_prevStep_none]
    exact init_stepsApplied_zero oneStreamWireInterface 0
  have hMem : OneStream.Update.learn (.stream 1) ∈
      (oneStreamView counterStubV2WireFactory).stepUpdates s1 out0.2 (neverStop 1) :=
    counterStub_observed_mem_stream1 out0.2 pair1 rfl rfl hM1PopDec hM1Steps
  exact absurd (hStream0 hMem) (by decide)

theorem oneStreamView_no_counterStub_impl :
    ¬ ∃ v : ImplementationVia oneStreamDeliverable oneStreamView,
      @Eq (PolyWireFactory WireState) v.subject counterStubV2WireFactory :=
  ImplementationVia.refutes oneStreamView_refutes_counterStub

theorem oneStreamView_nonConstant_counterStub :
    oneStreamView counterStubV2WireFactory ≠ oneStreamView v2WireFactory := by
  intro hEq
  exact oneStreamView_refutes_counterStub (hEq.symm ▸ v2WireFactory_meets_oneStream)

def hiddenResetKeepPrevV2WireFactory : PolyWireFactory WireState where
  agentId := v2WireFactory.agentId
  buildId := v2WireFactory.buildId
  envelope := v2WireFactory.envelope
  admitInterface := v2WireFactory.admitInterface
  init := v2WireFactory.init
  step w m p :=
    if m.prevStep.isSome then
      (p.available.firstLegal, { v2WireFactory.init w 0 with prevStep := m.prevStep })
    else
      v2WireFactory.step w m p

private theorem hiddenResetKeepPrev_step_of_none (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamPolyInterface) (h : m.prevStep = none) :
    hiddenResetKeepPrevV2WireFactory.step oneStreamWireInterface m p =
      v2WireFactory.step oneStreamWireInterface m p := by
  simp [hiddenResetKeepPrevV2WireFactory, h]

private theorem hiddenResetKeepPrev_step_snd_of_some (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamPolyInterface) (h : m.prevStep.isSome = true) :
    (hiddenResetKeepPrevV2WireFactory.step oneStreamWireInterface m p).2 =
      { v2WireFactory.init oneStreamWireInterface 0 with prevStep := m.prevStep } := by
  simp [hiddenResetKeepPrevV2WireFactory, h]

private theorem oneStreamView_refutes_hiddenResetKeepPrev_aux
    (m0 : WireState oneStreamWireInterface)
    (out0 : PolyAction oneStreamPolyInterface × WireState oneStreamWireInterface)
    (hInit : hiddenResetKeepPrevV2WireFactory.init oneStreamWireInterface 0 = m0)
    (hM0None : m0.prevStep = none)
    (hOut0 : v2WireFactory.step oneStreamWireInterface m0
        (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
          oneStreamWorld.reward oneStreamWorld.start)) = out0)
    (hM1Some : out0.2.prevStep.isSome = true)
    (hM1Pop : 0 < out0.2.planner.queries.populatedCount) :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView hiddenResetKeepPrevV2WireFactory) := by
  intro hMeets
  have hNoReset := (oneStream_meets.mp hMeets).2.2.2.2.2.1
  have hStep0 : hiddenResetKeepPrevV2WireFactory.step oneStreamWireInterface m0
      (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
        oneStreamWorld.reward oneStreamWorld.start)) = out0 :=
    (hiddenResetKeepPrev_step_of_none m0 _ hM0None).trans hOut0
  have hTakes1 := step1_reaches_of_agree_step0 hiddenResetKeepPrevV2WireFactory m0 out0 hInit hStep0
  have hNotMem := hNoReset neverStop 1 (oneStreamWorld.step oneStreamWorld.start out0.1)
    out0.2 hTakes1
  apply hNotMem
  change OneStream.Update.reset ∈
    wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf
      hiddenResetKeepPrevV2WireFactory out0.2
      (oneStreamWorld.observe (oneStreamWorld.step oneStreamWorld.start out0.1),
        oneStreamWorld.reward (oneStreamWorld.step oneStreamWorld.start out0.1))
  rw [wireFactoryObservedUpdates_eq_reset_of_queries hiddenResetKeepPrevV2WireFactory out0.2
    { v2WireFactory.init oneStreamWireInterface 0 with prevStep := out0.2.prevStep } _
    (hiddenResetKeepPrev_step_snd_of_some out0.2 _ hM1Some) hM1Pop
    (init_queries_populatedCount_zero oneStreamWireInterface 0)]
  exact List.mem_singleton_self _

theorem oneStreamView_refutes_hiddenResetKeepPrev :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView hiddenResetKeepPrevV2WireFactory) :=
  oneStreamView_refutes_hiddenResetKeepPrev_aux
    (v2WireFactory.init oneStreamWireInterface 0)
    (v2WireFactory.step oneStreamWireInterface (v2WireFactory.init oneStreamWireInterface 0)
      (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
        oneStreamWorld.reward oneStreamWorld.start)))
    rfl init_prevStep_none rfl (v2_step_prevStep_isSome _ _)
    (v2WireFactory_step_queries_populatedCount_pos _ _ _)

theorem oneStreamView_no_hiddenResetKeepPrev_impl :
    ¬ ∃ v : ImplementationVia oneStreamDeliverable oneStreamView,
      @Eq (PolyWireFactory WireState) v.subject hiddenResetKeepPrevV2WireFactory :=
  ImplementationVia.refutes oneStreamView_refutes_hiddenResetKeepPrev

theorem oneStreamView_nonConstant_hiddenResetKeepPrev :
    oneStreamView hiddenResetKeepPrevV2WireFactory ≠ oneStreamView v2WireFactory := by
  intro hEq
  exact oneStreamView_refutes_hiddenResetKeepPrev (hEq.symm ▸ v2WireFactory_meets_oneStream)

def stalePrevReplayV2WireFactory : PolyWireFactory WireState where
  agentId := v2WireFactory.agentId
  buildId := v2WireFactory.buildId
  envelope := v2WireFactory.envelope
  admitInterface := v2WireFactory.admitInterface
  init := v2WireFactory.init
  step w m p :=
    match m.prevStep with
    | none => v2WireFactory.step w m p
    | some prev =>
      let out := v2WireFactory.step w m p
      let altAct : PolyAction w.iface :=
        if 1 < w.iface.maxActions.word.toNat then
          ⟨(prev.action.val + 1) % w.iface.maxActions.word.toNat,
            Nat.mod_lt _ w.iface.maxActions.positive⟩
        else
          out.1
      let act := legalOrFallback p.available altAct
      (act, { out.2 with
        control := m.control
        trunk := m.trunk
        rtuParams := m.rtuParams
        prevStep := some prev })

private theorem stalePrevReplay_step_of_none (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamPolyInterface) (h : m.prevStep = none) :
    stalePrevReplayV2WireFactory.step oneStreamWireInterface m p =
      v2WireFactory.step oneStreamWireInterface m p := by
  simp [stalePrevReplayV2WireFactory, h]

private theorem oneStreamView_refutes_stalePrevReplay_aux
    (m0 : WireState oneStreamWireInterface)
    (out0 : PolyAction oneStreamPolyInterface × WireState oneStreamWireInterface)
    (prev0 : PrevStep (AgentConfig.forWire oneStreamWireInterface))
    (hInit : stalePrevReplayV2WireFactory.init oneStreamWireInterface 0 = m0)
    (hM0None : m0.prevStep = none)
    (hOut0 : v2WireFactory.step oneStreamWireInterface m0
        (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
          oneStreamWorld.reward oneStreamWorld.start)) = out0)
    (hM1Prev : out0.2.prevStep = some prev0)
    (hM1Steps : out0.2.planner.stepsApplied = 0) :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView stalePrevReplayV2WireFactory) := by
  intro hMeets
  have hArr := (oneStream_meets.mp hMeets).1
  have hStep0 : stalePrevReplayV2WireFactory.step oneStreamWireInterface m0
      (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
        oneStreamWorld.reward oneStreamWorld.start)) = out0 :=
    (stalePrevReplay_step_of_none m0 _ hM0None).trans hOut0
  have hTakes1 := step1_reaches_of_agree_step0 stalePrevReplayV2WireFactory m0 out0 hInit hStep0
  let s1 := oneStreamWorld.step oneStreamWorld.start out0.1
  let pair1 := (oneStreamWorld.observe s1, oneStreamWorld.reward s1)
  let p1 := oneStreamPerceptOf pair1
  have hStream0 := (hArr neverStop 1 s1 out0.2 hTakes1).2 (.stream 1)
  let out1 := v2WireFactory.step oneStreamWireInterface out0.2 p1
  have hPopPos : 0 < out1.2.planner.queries.populatedCount :=
    v2WireFactory_step_queries_populatedCount_pos oneStreamWireInterface out0.2 p1
  have hPopNeZero : (out1.2.planner.queries.populatedCount == 0) = false :=
    beq_false_of_ne (Nat.ne_of_gt hPopPos)
  have hSteps1 : out1.2.planner.stepsApplied = out0.2.planner.stepsApplied + 1 := by
    have hProj := v2WireStep_uniform_projection oneStreamWireInterface out0.2 p1
    have hEq := v2WireFactory_step_eq oneStreamWireInterface out0.2 p1
    dsimp only [out1]
    rw [hEq, hProj.2.2.2.2.2.2.1, hM1Prev]
    rfl
  let altAct : PolyAction oneStreamWireInterface.iface :=
    ⟨(prev0.action.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
  have hStep1 : stalePrevReplayV2WireFactory.step oneStreamWireInterface out0.2 p1 =
      (altAct, { out1.2 with
        control := out0.2.control
        trunk := out0.2.trunk
        rtuParams := out0.2.rtuParams
        prevStep := some prev0 }) := by
    unfold stalePrevReplayV2WireFactory
    dsimp only
    rw [hM1Prev]
    have hAllow : p1.available.allowed[altAct] = true := by
      change (Vector.replicate oneStreamWireInterface.iface.maxActions.word.toNat
        true)[altAct.val]'altAct.isLt = true
      exact Vector.getElem_replicate altAct.isLt
    change (legalOrFallback p1.available altAct, _) = (altAct, _)
    unfold legalOrFallback
    simp only [hAllow, ↓reduceIte]
    rfl
  have hActNe : prev0.action.val ≠ altAct.val := by
    have hLt : prev0.action.val < 2 := prev0.action.isLt
    dsimp only [altAct]
    omega
  have hArrFalse : wireFactoryArrivingTransition oneStreamWireInterface out0.2
      { out1.2 with
        control := out0.2.control
        trunk := out0.2.trunk
        rtuParams := out0.2.rtuParams
        prevStep := some prev0 } altAct p1 = false := by
    unfold wireFactoryArrivingTransition
    dsimp only
    rw [beq_false_of_ne hActNe]
    simp only [Bool.and_false, Bool.false_and]
  have hMem : OneStream.Update.learn (.stream 1) ∈
      (oneStreamView stalePrevReplayV2WireFactory).stepUpdates s1 out0.2 (neverStop 1) := by
    change OneStream.Update.learn (.stream 1) ∈
      wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf
        stalePrevReplayV2WireFactory out0.2 pair1
    unfold wireFactoryObservedUpdates
    dsimp only
    rw [hStep1]
    dsimp only
    rw [hArrFalse]
    unfold wireFactoryIsReset
    dsimp only
    rw [hM1Prev, hPopNeZero, hSteps1, hM1Steps, uint64_add_sub_cancel,
      bool_and_not_self, bool_and_not_self, bool_and_not_self]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    simp only [Option.isSome_some, Option.isNone_some, Bool.and_false, Bool.false_and,
      Bool.or_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      h1, List.replicate_one, List.singleton_append, List.append_nil, List.mem_cons]
    exact Or.inl trivial
  exact absurd (hStream0 hMem) (by decide)

theorem oneStreamView_refutes_stalePrevReplay :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView stalePrevReplayV2WireFactory) := by
  let m0 := v2WireFactory.init oneStreamWireInterface 0
  let p0 := oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
    oneStreamWorld.reward oneStreamWorld.start)
  let out0 := v2WireFactory.step oneStreamWireInterface m0 p0
  have hProj := v2WireStep_uniform_projection oneStreamWireInterface m0 p0
  have hEq := v2WireFactory_step_eq oneStreamWireInterface m0 p0
  have hPrev : ∃ prev0, out0.2.prevStep = some prev0 :=
    ⟨_, by dsimp only [out0]; rw [hEq]; exact hProj.2.2.2.2.2.1⟩
  obtain ⟨prev0, hPrev0⟩ := hPrev
  have hSteps : out0.2.planner.stepsApplied = 0 := by
    dsimp only [out0]
    rw [hEq, hProj.2.2.2.2.2.2.1, init_prevStep_none]
    exact init_stepsApplied_zero oneStreamWireInterface 0
  exact oneStreamView_refutes_stalePrevReplay_aux m0 out0 prev0 rfl init_prevStep_none rfl
    hPrev0 hSteps

theorem oneStreamView_no_stalePrevReplay_impl :
    ¬ ∃ v : ImplementationVia oneStreamDeliverable oneStreamView,
      @Eq (PolyWireFactory WireState) v.subject stalePrevReplayV2WireFactory :=
  ImplementationVia.refutes oneStreamView_refutes_stalePrevReplay

theorem oneStreamView_nonConstant_stalePrevReplay :
    oneStreamView stalePrevReplayV2WireFactory ≠ oneStreamView v2WireFactory := by
  intro hEq
  exact oneStreamView_refutes_stalePrevReplay (hEq.symm ▸ v2WireFactory_meets_oneStream)

inductive V2Site where
  | controlTrunkRtuAndPlanner
  deriving DecidableEq, Repr

structure V2TrunkLearned (shape : Acorn.CompactTrunk.Shape) where
  wIn : Vector (Vector Acorn.CompactTrunk.Weight32 shape.inputDim) shape.hiddenDim
  bHidden : Vector Acorn.CompactTrunk.Weight32 shape.hiddenDim
  wOut : Vector (Vector Acorn.CompactTrunk.Weight32 shape.hiddenDim) shape.outputDim
  bOut : Vector Acorn.CompactTrunk.Weight32 shape.outputDim
  utility : Vector Acorn.CompactTrunk.Utility32 shape.hiddenDim

structure V2TrunkCredit (shape : Acorn.CompactTrunk.Shape) where
  eIn : Vector (Vector Acorn.CompactTrunk.Weight32 shape.inputDim) shape.hiddenDim
  eBias : Vector Acorn.CompactTrunk.Weight32 shape.hiddenDim
  eOut : Vector (Vector Acorn.CompactTrunk.Weight32 shape.hiddenDim) shape.outputDim
  eOutBias : Vector Acorn.CompactTrunk.Weight32 shape.outputDim

structure V2TrunkAuxiliary (shape : Acorn.CompactTrunk.Shape) where
  age : Vector UInt64 shape.hiddenDim
  replacementAcc : Acorn.CompactTrunk.UnitRate32
  rng : Acorn.Rng.Xoshiro256
  rngNonzero : rng ≠ .zero

structure V2ControlSlotLearned (cfg : Acorn.RealSwiftTd.RealSwiftTdConfig) where
  weight : Bounded32 cfg.weightBound.range
  beta : Bounded32 cfg.betaRange

structure V2ControlSlotCredit (cfg : Acorn.RealSwiftTd.RealSwiftTdConfig) where
  z : Bounded32 cfg.traceBound.range
  zDelta : Bounded32 cfg.traceBound.range
  zBar : Bounded32 cfg.traceBound.range
  p : Bounded32 cfg.traceBound.range
  h : Bounded32 cfg.traceBound.range
  hOld : Bounded32 cfg.traceBound.range
  hTemp : Bounded32 cfg.traceBound.range
  deltaWeight : Bounded32 cfg.traceBound.range

structure V2ControlHeadCredit (cfg : Acorn.RealSwiftTd.RealSwiftTdConfig) (dim : Nat) where
  slots : Vector (V2ControlSlotCredit cfg) dim
  vOld : Bounded32 cfg.valueBound.range
  vDelta : Bounded32 cfg.valueBound.range

structure V2SmdpOptionSliceLearned (d : Nat) where
  rewardWeights : Vector Acorn.V2.LatentActionModel.ModelWeight d
  rewardBias : Acorn.V2.LatentActionModel.ModelWeight
  gammaTauWeights : Vector Acorn.V2.LatentActionModel.ModelWeight d
  gammaTauBias : Acorn.V2.LatentActionModel.ModelWeight
  outcomeDiag : Vector Acorn.V2.LatentActionModel.ModelWeight d
  outcomeBias : Vector Acorn.V2.LatentActionModel.ModelWeight d

structure V2SmdpOptionSliceCredit (d : Nat) where
  trace : Vector Acorn.V2.LatentActionModel.ModelTrace d
  biasTrace : Acorn.V2.LatentActionModel.ModelTrace
  gammaTauTrace : Vector Acorn.V2.LatentActionModel.ModelTrace d
  gammaTauBiasTrace : Acorn.V2.LatentActionModel.ModelTrace
  outcomeDiagTrace : Vector Acorn.V2.LatentActionModel.ModelTrace d
  outcomeBiasTrace : Vector Acorn.V2.LatentActionModel.ModelTrace d

structure V2SmdpOptionAuxiliary where
  gamma : Acorn.V2.LatentActionModel.StrictDiscount
  lastTraceCoeff : Acorn.V2.LatentActionModel.UnitProb
  lastGammaTau : Acorn.V2.LatentActionModel.StrictDiscount
  lastGammaTauLe : lastGammaTau.value.key ≤ gamma.value.key

structure V2GvfHeadLearned (d : Nat) where
  weights : Vector Acorn.V2.LatentActionModel.ModelWeight d
  bias : Acorn.V2.LatentActionModel.ModelWeight

def projectTrunkLearned {shape : Acorn.CompactTrunk.Shape}
    (t : Acorn.CompactTrunk.TrunkState shape) : V2TrunkLearned shape where
  wIn := t.wIn
  bHidden := t.bHidden
  wOut := t.wOut
  bOut := t.bOut
  utility := t.utility

def projectTrunkCredit {shape : Acorn.CompactTrunk.Shape}
    (t : Acorn.CompactTrunk.TrunkState shape) : V2TrunkCredit shape where
  eIn := t.eIn
  eBias := t.eBias
  eOut := t.eOut
  eOutBias := t.eOutBias

def projectTrunkAuxiliary {shape : Acorn.CompactTrunk.Shape}
    (t : Acorn.CompactTrunk.TrunkState shape) : V2TrunkAuxiliary shape where
  age := t.age
  replacementAcc := t.replacementAcc
  rng := t.rng
  rngNonzero := t.rngNonzero

def projectControlLearned {cfg : Acorn.RealSwiftTd.RealSwiftSarsaConfig} {dim : Nat}
    {maxActions : Word.Count}
    (c : Acorn.RealSwiftTd.RealSwiftSarsaState cfg dim maxActions) :
    Vector (Vector (V2ControlSlotLearned cfg.td) dim) maxActions.word.toNat :=
  c.heads.map fun hd => hd.slots.map fun sl => ⟨sl.weight, sl.beta⟩

def projectControlHeadCredit {cfg : Acorn.RealSwiftTd.RealSwiftTdConfig} {dim : Nat}
    (hd : Acorn.RealSwiftTd.RealSwiftTdState cfg dim) : V2ControlHeadCredit cfg dim where
  slots := hd.slots.map fun sl =>
    ⟨sl.z, sl.zDelta, sl.zBar, sl.p, sl.h, sl.hOld, sl.hTemp, sl.deltaWeight⟩
  vOld := hd.vOld
  vDelta := hd.vDelta

def projectSmdpOptionSliceLearned {d : Nat}
    (s : Acorn.V2.SmdpOptionPlanner.SmdpOptionSlice d) : V2SmdpOptionSliceLearned d where
  rewardWeights := s.rewardWeights
  rewardBias := s.rewardBias
  gammaTauWeights := s.gammaTauWeights
  gammaTauBias := s.gammaTauBias
  outcomeDiag := s.outcomeDiag
  outcomeBias := s.outcomeBias

def projectSmdpOptionSliceCredit {d : Nat}
    (s : Acorn.V2.SmdpOptionPlanner.SmdpOptionSlice d) : V2SmdpOptionSliceCredit d where
  trace := s.trace
  biasTrace := s.biasTrace
  gammaTauTrace := s.gammaTauTrace
  gammaTauBiasTrace := s.gammaTauBiasTrace
  outcomeDiagTrace := s.outcomeDiagTrace
  outcomeBiasTrace := s.outcomeBiasTrace

def projectSmdpOptionAux {d actionCount : Nat}
    (m : Acorn.V2.SmdpOptionPlanner.SmdpOptionModel d actionCount) : V2SmdpOptionAuxiliary where
  gamma := m.gamma
  lastTraceCoeff := m.lastTraceCoeff
  lastGammaTau := m.lastGammaTau
  lastGammaTauLe := m.lastGammaTauLe

def projectGvfHeadLearned {d : Nat}
    (g : Acorn.V2.LatentActionModel.GvfHeadState d) : V2GvfHeadLearned d where
  weights := g.weights
  bias := g.bias

structure V2Learned (cfg : AgentConfig) where
  rtuParams : Acorn.DiagonalRtu.Params cfg.rtuUnits cfg.obsDim
  trunk : V2TrunkLearned cfg.trunkShape
  control :
    Vector (Vector (V2ControlSlotLearned cfg.sarsaCfg.td) cfg.controlDim)
      cfg.maxActions.word.toNat
  transitions :
    Vector (Acorn.V2.LatentActionModel.TransitionSlice cfg.plannerConfig.model.latentDim)
      cfg.plannerConfig.model.actionCount
  smdpOptions :
    Vector
      (Vector (V2SmdpOptionSliceLearned cfg.plannerConfig.model.latentDim)
        cfg.plannerConfig.model.actionCount)
      cfg.plannerConfig.model.optionCount
  gvfs :
    Vector (V2GvfHeadLearned cfg.plannerConfig.model.latentDim)
      cfg.plannerConfig.model.gvfCount
  stateValue : Acorn.V2.AmortizedPlanner.LinearHead cfg.plannerConfig.model.latentDim
  actionValues :
    Vector (Acorn.V2.AmortizedPlanner.LinearHead cfg.plannerConfig.model.latentDim)
      cfg.plannerConfig.model.actionCount
  optionValues :
    Vector (Acorn.V2.AmortizedPlanner.LinearHead cfg.plannerConfig.model.latentDim)
      cfg.plannerConfig.model.optionCount

structure V2Credit (cfg : AgentConfig) where
  trunk : V2TrunkCredit cfg.trunkShape
  controlHeads :
    Vector (V2ControlHeadCredit cfg.sarsaCfg.td cfg.controlDim)
      cfg.maxActions.word.toNat
  controlVOld : Bounded32 cfg.sarsaCfg.td.valueBound.range
  controlVDelta : Bounded32 cfg.sarsaCfg.td.valueBound.range
  smdpOptionTraces :
    Vector
      (Vector (V2SmdpOptionSliceCredit cfg.plannerConfig.model.latentDim)
        cfg.plannerConfig.model.actionCount)
      cfg.plannerConfig.model.optionCount
  gvfTraces :
    Vector (Vector Acorn.V2.LatentActionModel.ModelTrace cfg.plannerConfig.model.latentDim)
      cfg.plannerConfig.model.gvfCount
  stateValueTrace : Acorn.V2.SmdpOptionPlanner.LinearTrace cfg.plannerConfig.model.latentDim
  actionValueTraces :
    Vector (Acorn.V2.SmdpOptionPlanner.LinearTrace cfg.plannerConfig.model.latentDim)
      cfg.plannerConfig.model.actionCount

structure V2Auxiliary (cfg : AgentConfig) where
  rtuState : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim
  trunk : V2TrunkAuxiliary cfg.trunkShape
  controlEpsilon : Bounded32 Acorn.Poly.unitInterval
  controlRng : Acorn.CompactTrunk.NonZeroXoshiro
  smdpOptionAux : Vector V2SmdpOptionAuxiliary cfg.plannerConfig.model.optionCount
  optionsGammaAligned : ∀ opt : Fin cfg.plannerConfig.model.optionCount,
    (smdpOptionAux.get opt).gamma = cfg.plannerConfig.gamma
  gvfPredictions :
    Vector Acorn.V2.LatentActionModel.LatentScalar cfg.plannerConfig.model.gvfCount
  queries :
    Acorn.V2.AmortizedPlanner.QuerySet cfg.plannerConfig.model.latentDim
      cfg.plannerConfig.model.actionCount cfg.plannerConfig.queryCapacity
  track : Acorn.V2.LatentActionModel.OptionTrack
  trackValid : track.Valid cfg.plannerConfig.model.optionCount
  stepsApplied : UInt64
  totalBackups : UInt64

private theorem trunkState_eq_of_parts {shape : Acorn.CompactTrunk.Shape}
    {t₁ t₂ : Acorn.CompactTrunk.TrunkState shape}
    (hL : projectTrunkLearned t₁ = projectTrunkLearned t₂)
    (hC : projectTrunkCredit t₁ = projectTrunkCredit t₂)
    (hA : projectTrunkAuxiliary t₁ = projectTrunkAuxiliary t₂) : t₁ = t₂ := by
  rcases t₁ with ⟨wI1, bH1, wO1, bO1, eI1, eB1, eO1, eOB1, u1, ag1, ra1, r1, rn1⟩
  rcases t₂ with ⟨wI2, bH2, wO2, bO2, eI2, eB2, eO2, eOB2, u2, ag2, ra2, r2, rn2⟩
  simp only [projectTrunkLearned, projectTrunkCredit, projectTrunkAuxiliary,
    V2TrunkLearned.mk.injEq, V2TrunkCredit.mk.injEq, V2TrunkAuxiliary.mk.injEq] at hL hC hA
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hL
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hC
  obtain ⟨rfl, rfl, rfl⟩ := hA
  rfl

private theorem controlState_eq_of_parts
    {cfg : Acorn.RealSwiftTd.RealSwiftSarsaConfig} {dim : Nat} {maxActions : Word.Count}
    {c₁ c₂ : Acorn.RealSwiftTd.RealSwiftSarsaState cfg dim maxActions}
    (hL : projectControlLearned c₁ = projectControlLearned c₂)
    (hH : c₁.heads.map projectControlHeadCredit = c₂.heads.map projectControlHeadCredit)
    (hVO : c₁.vOld = c₂.vOld) (hVD : c₁.vDelta = c₂.vDelta)
    (hE : c₁.epsilon = c₂.epsilon) : c₁ = c₂ := by
  rcases c₁ with ⟨hds1, vo1, vd1, ep1⟩
  rcases c₂ with ⟨hds2, vo2, vd2, ep2⟩
  simp only at hVO hVD hE
  subst hVO hVD hE
  congr 1
  apply Vector.ext
  intro a ha
  have hLa := congrArg (fun v => v[a]'ha) hL
  have hHa := congrArg (fun v => v[a]'ha) hH
  simp only [projectControlLearned, Vector.getElem_map] at hLa hHa
  rcases h1 : hds1[a]'ha with ⟨sls1, hvo1, hvd1⟩
  rcases h2 : hds2[a]'ha with ⟨sls2, hvo2, hvd2⟩
  rw [h1, h2] at hLa hHa
  simp only [projectControlHeadCredit, V2ControlHeadCredit.mk.injEq] at hHa
  obtain ⟨hSlsC, rfl, rfl⟩ := hHa
  congr 1
  apply Vector.ext
  intro i hi
  have hSiL := congrArg (fun v => v[i]'hi) hLa
  have hSiC := congrArg (fun v => v[i]'hi) hSlsC
  simp only [Vector.getElem_map, V2ControlSlotLearned.mk.injEq,
    V2ControlSlotCredit.mk.injEq] at hSiL hSiC
  obtain ⟨hw, hb⟩ := hSiL
  obtain ⟨hz, hzd, hzb, hp, hh, hho, hht, hdw⟩ := hSiC
  exact Acorn.RealSwiftTd.Slot.ext hw hb hz hzd hzb hp hh hho hht hdw

private theorem smdpOptionSlice_eq_of_parts {d : Nat}
    {s₁ s₂ : Acorn.V2.SmdpOptionPlanner.SmdpOptionSlice d}
    (hL : projectSmdpOptionSliceLearned s₁ = projectSmdpOptionSliceLearned s₂)
    (hC : projectSmdpOptionSliceCredit s₁ = projectSmdpOptionSliceCredit s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨rw1, rb1, gw1, gb1, od1, ob1, t1, bt1, gt1, gbt1, odt1, obt1⟩
  rcases s₂ with ⟨rw2, rb2, gw2, gb2, od2, ob2, t2, bt2, gt2, gbt2, odt2, obt2⟩
  simp only [projectSmdpOptionSliceLearned, projectSmdpOptionSliceCredit,
    V2SmdpOptionSliceLearned.mk.injEq, V2SmdpOptionSliceCredit.mk.injEq] at hL hC
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hL
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hC
  rfl

private theorem smdpOptions_eq_of_parts {d actionCount optionCount : Nat}
    {o₁ o₂ : Vector (Acorn.V2.SmdpOptionPlanner.SmdpOptionModel d actionCount) optionCount}
    (hL : (o₁.map fun m => m.slices.map projectSmdpOptionSliceLearned) =
      (o₂.map fun m => m.slices.map projectSmdpOptionSliceLearned))
    (hC : (o₁.map fun m => m.slices.map projectSmdpOptionSliceCredit) =
      (o₂.map fun m => m.slices.map projectSmdpOptionSliceCredit))
    (hA : o₁.map projectSmdpOptionAux = o₂.map projectSmdpOptionAux) : o₁ = o₂ := by
  apply Vector.ext
  intro k hk
  have hLk := congrArg (fun v => v[k]'hk) hL
  have hCk := congrArg (fun v => v[k]'hk) hC
  have hAk := congrArg (fun v => v[k]'hk) hA
  simp only [Vector.getElem_map] at hLk hCk hAk
  rcases h1 : o₁[k]'hk with ⟨g1, sl1, lt1, lg1, lgl1⟩
  rcases h2 : o₂[k]'hk with ⟨g2, sl2, lt2, lg2, lgl2⟩
  rw [h1, h2] at hLk hCk hAk
  simp only [projectSmdpOptionAux, V2SmdpOptionAuxiliary.mk.injEq] at hAk
  obtain ⟨rfl, rfl, rfl⟩ := hAk
  congr 1
  apply Vector.ext
  intro a ha
  have hLa := congrArg (fun v => v[a]'ha) hLk
  have hCa := congrArg (fun v => v[a]'ha) hCk
  simp only [Vector.getElem_map] at hLa hCa
  exact smdpOptionSlice_eq_of_parts hLa hCa

private theorem gvfs_eq_of_parts {d gvfCount : Nat}
    {g₁ g₂ : Vector (Acorn.V2.LatentActionModel.GvfHeadState d) gvfCount}
    (hL : g₁.map projectGvfHeadLearned = g₂.map projectGvfHeadLearned)
    (hC : (g₁.map fun h => h.trace) = (g₂.map fun h => h.trace))
    (hA : (g₁.map fun h => h.prediction) = (g₂.map fun h => h.prediction)) : g₁ = g₂ := by
  apply Vector.ext
  intro k hk
  have hLk := congrArg (fun v => v[k]'hk) hL
  have hCk := congrArg (fun v => v[k]'hk) hC
  have hAk := congrArg (fun v => v[k]'hk) hA
  simp only [Vector.getElem_map] at hLk hCk hAk
  rcases h1 : g₁[k]'hk with ⟨w1, b1, t1, p1⟩
  rcases h2 : g₂[k]'hk with ⟨w2, b2, t2, p2⟩
  rw [h1, h2] at hLk hCk hAk
  simp only [projectGvfHeadLearned, V2GvfHeadLearned.mk.injEq] at hLk hCk hAk
  obtain ⟨rfl, rfl⟩ := hLk
  subst hCk hAk
  rfl

def v2PolyAgent (w : WireInterface) (seed : UInt64) : PolyAgent w.iface :=
  wireFactoryToPolyAgent v2WireFactory w seed (v2WireFactory_legal w)

def v2MemoryPartition (w : WireInterface) : MemoryPartition (WireState w) where
  Learned := V2Learned (AgentConfig.forWire w)
  Credit := V2Credit (AgentConfig.forWire w)
  Pending := Option (PrevStep (AgentConfig.forWire w))
  Auxiliary := V2Auxiliary (AgentConfig.forWire w)
  learned s :=
    { rtuParams := s.rtuParams
      trunk := projectTrunkLearned s.trunk
      control := projectControlLearned s.control
      transitions := s.planner.transitions
      smdpOptions := s.planner.smdpOptions.map fun m =>
        m.slices.map projectSmdpOptionSliceLearned
      gvfs := s.planner.gvfs.map projectGvfHeadLearned
      stateValue := s.planner.stateValue
      actionValues := s.planner.actionValues
      optionValues := s.planner.optionValues }
  credit s :=
    { trunk := projectTrunkCredit s.trunk
      controlHeads := s.control.heads.map projectControlHeadCredit
      controlVOld := s.control.vOld
      controlVDelta := s.control.vDelta
      smdpOptionTraces := s.planner.smdpOptions.map fun m =>
        m.slices.map projectSmdpOptionSliceCredit
      gvfTraces := s.planner.gvfs.map fun h => h.trace
      stateValueTrace := s.planner.stateValueTrace
      actionValueTraces := s.planner.actionValueTraces }
  pending s := s.prevStep
  auxiliary s :=
    { rtuState := s.rtuState
      trunk := projectTrunkAuxiliary s.trunk
      controlEpsilon := s.control.epsilon
      controlRng := s.controlRng
      smdpOptionAux := s.planner.smdpOptions.map projectSmdpOptionAux
      optionsGammaAligned := fun opt => by
        rw [AcornVerif.V2.AgentV2Frame2Float.vec_get_map]
        exact s.planner.optionsGammaAligned opt
      gvfPredictions := s.planner.gvfs.map fun h => h.prediction
      queries := s.planner.queries
      track := s.planner.track
      trackValid := s.planner.trackValid
      stepsApplied := s.planner.stepsApplied
      totalBackups := s.planner.totalBackups }
  sealed m₁ m₂ hL hC hP hA := by
    rcases m₁ with ⟨rp1, rs1, tr1, ct1, pl1, rng1, pr1⟩
    rcases m₂ with ⟨rp2, rs2, tr2, ct2, pl2, rng2, pr2⟩
    rcases pl1 with ⟨t1, o1, og1, g1, q1, sv1, svt1, av1, avt1, ov1, tk1, tkv1, sa1, tb1⟩
    rcases pl2 with ⟨t2, o2, og2, g2, q2, sv2, svt2, av2, avt2, ov2, tk2, tkv2, sa2, tb2⟩
    simp only [V2Learned.mk.injEq, V2Credit.mk.injEq, V2Auxiliary.mk.injEq] at hL hC hP hA
    obtain ⟨rfl, hTrL, hCtL, rfl, hOpL, hGvL, rfl, rfl, rfl⟩ := hL
    obtain ⟨hTrC, hCtH, hCtVO, hCtVD, hOpC, hGvC, rfl, rfl⟩ := hC
    obtain ⟨rfl, hTrA, hCtE, rfl, hOpA, hGvA, rfl, rfl, rfl, rfl⟩ := hA
    have hTr := trunkState_eq_of_parts hTrL hTrC hTrA
    have hCt := controlState_eq_of_parts hCtL hCtH hCtVO hCtVD hCtE
    have hOp := smdpOptions_eq_of_parts hOpL hOpC hOpA
    have hGv := gvfs_eq_of_parts hGvL hGvC hGvA
    subst hTr hCt hOp hGv hP
    rfl

def v2DeclaredPartition (w : WireInterface) : OneStream.DeclaredPartition (WireState w) where
  Learned := V2Learned (AgentConfig.forWire w)
  Auxiliary :=
    V2Credit (AgentConfig.forWire w) ×
      Option (PrevStep (AgentConfig.forWire w)) ×
      V2Auxiliary (AgentConfig.forWire w)
  learned s := (v2MemoryPartition w).learned s
  auxiliary s :=
    ((v2MemoryPartition w).credit s, s.prevStep, (v2MemoryPartition w).auxiliary s)
  sealed m₁ m₂ hL hA := by
    have hPair := Prod.mk.inj hA
    have hPair2 := Prod.mk.inj hPair.2
    exact (v2MemoryPartition w).sealed m₁ m₂ hL hPair.1 hPair2.1 hPair2.2

private theorem trunk_forwardWithCache_eq_of_learned {shape : Acorn.CompactTrunk.Shape}
    (config : Acorn.CompactTrunk.Config)
    (t₁ t₂ : Acorn.CompactTrunk.TrunkState shape)
    (hL : projectTrunkLearned t₁ = projectTrunkLearned t₂)
    (x : Vector Binary32 shape.inputDim) :
    Acorn.CompactTrunk.forwardWithCache config t₁ x =
      Acorn.CompactTrunk.forwardWithCache config t₂ x := by
  have hIn : t₁.wIn = t₂.wIn := congrArg V2TrunkLearned.wIn hL
  have hBH : t₁.bHidden = t₂.bHidden := congrArg V2TrunkLearned.bHidden hL
  have hOut : t₁.wOut = t₂.wOut := congrArg V2TrunkLearned.wOut hL
  have hBO : t₁.bOut = t₂.bOut := congrArg V2TrunkLearned.bOut hL
  unfold Acorn.CompactTrunk.forwardWithCache
  rw [hIn, hBH, hOut, hBO]

private theorem control_predictAll_eq_of_learned
    {cfg : Acorn.RealSwiftTd.RealSwiftSarsaConfig} {dim : Nat} {maxActions : Word.Count}
    (c₁ c₂ : Acorn.RealSwiftTd.RealSwiftSarsaState cfg dim maxActions)
    (hL : projectControlLearned c₁ = projectControlLearned c₂)
    (φ : Vector Binary32 dim) :
    (c₁.predictAllCosted φ).val = (c₂.predictAllCosted φ).val := by
  apply Vector.ext
  intro a ha
  have hHead := congrArg (fun v => v[a]'ha) hL
  simp only [projectControlLearned, Vector.getElem_map] at hHead
  simp only [Acorn.RealSwiftTd.RealSwiftSarsaState.predictAllCosted,
    CostedWith.mapVector_val, Vector.getElem_map]
  change (c₁.heads[a]'ha).predict φ = (c₂.heads[a]'ha).predict φ
  rw [Acorn.RealSwiftTd.RealSwiftTdState.predict_eq_dotProduct32,
    Acorn.RealSwiftTd.RealSwiftTdState.predict_eq_dotProduct32]
  congr 1
  apply Vector.ext
  intro i hi
  have hSlot := congrArg (fun v => v[i]'hi) hHead
  simp only [Vector.getElem_map] at hSlot ⊢
  exact congrArg (fun s : V2ControlSlotLearned cfg.td => s.weight.value) hSlot

def v2DummyTrunk {shape : Acorn.CompactTrunk.Shape}
    (trL : V2TrunkLearned shape) (trA : V2TrunkAuxiliary shape) :
    Acorn.CompactTrunk.TrunkState shape where
  wIn := trL.wIn
  bHidden := trL.bHidden
  wOut := trL.wOut
  bOut := trL.bOut
  eIn := Vector.replicate shape.hiddenDim
    (Vector.replicate shape.inputDim Acorn.CompactTrunk.zeroWeight)
  eBias := Vector.replicate shape.hiddenDim Acorn.CompactTrunk.zeroWeight
  eOut := Vector.replicate shape.outputDim
    (Vector.replicate shape.hiddenDim Acorn.CompactTrunk.zeroWeight)
  eOutBias := Vector.replicate shape.outputDim Acorn.CompactTrunk.zeroWeight
  utility := trL.utility
  age := trA.age
  replacementAcc := trA.replacementAcc
  rng := trA.rng
  rngNonzero := trA.rngNonzero

def v2DummyControl {cfg : Acorn.RealSwiftTd.RealSwiftSarsaConfig} {dim : Nat}
    {maxActions : Word.Count}
    (ctrlL : Vector (Vector (V2ControlSlotLearned cfg.td) dim) maxActions.word.toNat)
    (eps : Bounded32 Acorn.Poly.unitInterval) :
    Acorn.RealSwiftTd.RealSwiftSarsaState cfg dim maxActions :=
  let z0 : Bounded32 cfg.td.traceBound.range := ⟨.zero, cfg.td.traceBound.zeroLegal⟩
  let v0 : Bounded32 cfg.td.valueBound.range := ⟨.zero, cfg.td.valueBound.zeroLegal⟩
  { heads := ctrlL.map fun slots =>
      { slots := slots.map fun sl =>
          { weight := sl.weight
            beta := sl.beta
            alpha := Portable.exp sl.beta.value
            alphaEq := rfl
            z := z0
            zDelta := z0
            zBar := z0
            p := z0
            h := z0
            hOld := z0
            hTemp := z0
            deltaWeight := z0 }
        vOld := v0
        vDelta := v0 }
    vOld := v0
    vDelta := v0
    epsilon := eps }

def v2DummyPlanner (cfg : AgentConfig) (preL : V2Learned cfg) (aux : V2Auxiliary cfg) :
    Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig :=
  let d := cfg.plannerConfig.model.latentDim
  let zT := Vector.replicate d Acorn.V2.LatentActionModel.zeroTrace
  { transitions := preL.transitions
    smdpOptions := Vector.ofFn fun opt =>
      let optAux := aux.smdpOptionAux.get opt
      { gamma := optAux.gamma
        slices := (preL.smdpOptions.get opt).map fun sl =>
          { rewardWeights := sl.rewardWeights
            rewardBias := sl.rewardBias
            gammaTauWeights := sl.gammaTauWeights
            gammaTauBias := sl.gammaTauBias
            outcomeDiag := sl.outcomeDiag
            outcomeBias := sl.outcomeBias
            trace := zT
            biasTrace := Acorn.V2.LatentActionModel.zeroTrace
            gammaTauTrace := zT
            gammaTauBiasTrace := Acorn.V2.LatentActionModel.zeroTrace
            outcomeDiagTrace := zT
            outcomeBiasTrace := zT }
        lastTraceCoeff := optAux.lastTraceCoeff
        lastGammaTau := optAux.lastGammaTau
        lastGammaTauLe := optAux.lastGammaTauLe }
    optionsGammaAligned := fun opt => by
      rw [AcornVerif.V2.AgentV2Frame2Float.vec_get_ofFn]
      exact aux.optionsGammaAligned opt
    gvfs := Vector.ofFn fun g =>
      { weights := (preL.gvfs.get g).weights
        bias := (preL.gvfs.get g).bias
        trace := zT
        prediction := aux.gvfPredictions.get g }
    queries := aux.queries
    stateValue := preL.stateValue
    stateValueTrace := Acorn.V2.SmdpOptionPlanner.LinearTrace.zero d
    actionValues := preL.actionValues
    actionValueTraces := Vector.replicate cfg.plannerConfig.model.actionCount
      (Acorn.V2.SmdpOptionPlanner.LinearTrace.zero d)
    optionValues := preL.optionValues
    track := aux.track
    trackValid := aux.trackValid
    stepsApplied := aux.stepsApplied
    totalBackups := aux.totalBackups }

def v2NextPending (w : WireInterface)
    (preL : V2Learned (AgentConfig.forWire w))
    (aux : V2Auxiliary (AgentConfig.forWire w))
    (p : PolyPercept w.iface) (_act : PolyAction w.iface) :
    Option (PrevStep (AgentConfig.forWire w)) :=
  let cfg := AgentConfig.forWire w
  let dummy : WireState w :=
    { rtuParams := preL.rtuParams
      rtuState := aux.rtuState
      trunk := v2DummyTrunk preL.trunk aux.trunk
      control := v2DummyControl preL.control aux.controlEpsilon
      planner := v2DummyPlanner cfg preL aux
      controlRng := aux.controlRng
      prevStep := none }
  let fwd := (encodeAndForwardCosted cfg dummy p.obs).val
  let φ := fwd.controlFeats
  let z := fwd.zLatent
  let hookVals := (defaultActionBonusCosted cfg dummy.planner z p.available).val
  let sarsaVals := (dummy.control.predictAllCosted φ).val
  let planVals := (plannerActionValuesCosted cfg dummy.planner z).val
  let blendedVals := (blendActionValuesCosted sarsaVals planVals hookVals).val
  let sel := Acorn.RealSwiftTd.selectMaskedAction blendedVals p.available
    dummy.control.epsilon cfg.sarsaCfg.targetEpsilon dummy.controlRng.val
  let tgt := (sarsaTargetProbRawCosted sarsaVals p.available cfg.sarsaCfg.targetEpsilon
    sel.1.action).val
  some ⟨fwd.rtuFeatsFinite, z, sel.1.action, sel.1.behaviorProb, tgt,
    v2OptionTargetProbs cfg p.available sel.1.action⟩

theorem v2_pendingPreStepOverwrite (w : WireInterface) (seed : UInt64) :
    PendingPreStepOverwrite (v2PolyAgent w seed) (v2MemoryPartition w) (fun _ => True) := by
  refine ⟨v2NextPending w, fun m p _ => ?_⟩
  change WireState w at m
  let cfg := AgentConfig.forWire w
  let preL := (v2MemoryPartition w).learned m
  let aux := (v2MemoryPartition w).auxiliary m
  let dummy : WireState w :=
    { rtuParams := preL.rtuParams
      rtuState := aux.rtuState
      trunk := v2DummyTrunk preL.trunk aux.trunk
      control := v2DummyControl preL.control aux.controlEpsilon
      planner := v2DummyPlanner cfg preL aux
      controlRng := aux.controlRng
      prevStep := none }
  have hTrunkL : projectTrunkLearned m.trunk = projectTrunkLearned dummy.trunk := rfl
  have hCtrlL : projectControlLearned m.control = projectControlLearned dummy.control := by
    apply Vector.ext
    intro a ha
    apply Vector.ext
    intro i hi
    simp only [dummy, preL, v2DummyControl, projectControlLearned, v2MemoryPartition,
      Vector.getElem_map]
  have hFeats : (encodeAndRtuCosted cfg m p.obs).val.1 =
      (encodeAndRtuCosted cfg dummy p.obs).val.1 := by
    apply Vector.ext
    intro i hi
    change ((encodeAndRtuCosted cfg m p.obs).val.1).get ⟨i, hi⟩ =
      ((encodeAndRtuCosted cfg dummy p.obs).val.1).get ⟨i, hi⟩
    rw [encodeAndRtu_feats_get cfg m p.obs ⟨i, hi⟩,
      encodeAndRtu_feats_get cfg dummy p.obs ⟨i, hi⟩]
    rfl
  have hRtuF : (encodeAndForwardCosted cfg m p.obs).val.rtuFeatsFinite =
      (encodeAndForwardCosted cfg dummy p.obs).val.rtuFeatsFinite := by
    apply Vector.ext
    intro i hi
    change (encodeAndForwardCosted cfg m p.obs).val.rtuFeatsFinite.get ⟨i, hi⟩ =
      (encodeAndForwardCosted cfg dummy p.obs).val.rtuFeatsFinite.get ⟨i, hi⟩
    rw [encodeAndForward_rtuFeatsFinite_get cfg m p.obs ⟨i, hi⟩,
      encodeAndForward_rtuFeatsFinite_get cfg dummy p.obs ⟨i, hi⟩, hFeats]
  have hZ : (encodeAndForwardCosted cfg m p.obs).val.zLatent =
      (encodeAndForwardCosted cfg dummy p.obs).val.zLatent := by
    apply Vector.ext
    intro k hk
    change (encodeAndForwardCosted cfg m p.obs).val.zLatent.get ⟨k, hk⟩ =
      (encodeAndForwardCosted cfg dummy p.obs).val.zLatent.get ⟨k, hk⟩
    rw [encodeAndForward_zLatent_get cfg m p.obs ⟨k, hk⟩,
      encodeAndForward_zLatent_get cfg dummy p.obs ⟨k, hk⟩, hFeats]
    have hOut :
        (Acorn.CompactTrunk.forwardWithCache cfg.trunkCfg m.trunk
          (encodeAndRtuCosted cfg dummy p.obs).val.1).output =
        (Acorn.CompactTrunk.forwardWithCache cfg.trunkCfg dummy.trunk
          (encodeAndRtuCosted cfg dummy p.obs).val.1).output :=
      congrArg Acorn.CompactTrunk.ForwardCache.output
        (trunk_forwardWithCache_eq_of_learned cfg.trunkCfg m.trunk dummy.trunk hTrunkL
          (encodeAndRtuCosted cfg dummy p.obs).val.1)
    rw [hOut]
  have hPhi : (encodeAndForwardCosted cfg m p.obs).val.controlFeats =
      (encodeAndForwardCosted cfg dummy p.obs).val.controlFeats := by
    rw [encodeAndForward_controlFeats_eq cfg m p.obs,
      encodeAndForward_controlFeats_eq cfg dummy p.obs, hZ]
  have hSarsaVals :
      (m.control.predictAllCosted (encodeAndForwardCosted cfg dummy p.obs).val.controlFeats).val =
      (dummy.control.predictAllCosted
        (encodeAndForwardCosted cfg dummy p.obs).val.controlFeats).val :=
    control_predictAll_eq_of_learned m.control dummy.control hCtrlL _
  have hPlanVals :
      (plannerActionValuesCosted cfg m.planner
        (encodeAndForwardCosted cfg dummy p.obs).val.zLatent).val =
      (plannerActionValuesCosted cfg dummy.planner
        (encodeAndForwardCosted cfg dummy p.obs).val.zLatent).val := by
    apply Vector.ext
    intro a ha
    change (plannerActionValuesCosted cfg m.planner _).val.get ⟨a, ha⟩ =
      (plannerActionValuesCosted cfg dummy.planner _).val.get ⟨a, ha⟩
    rw [plannerActionValues_get, plannerActionValues_get]
    rfl
  have hHookVals :
      (defaultActionBonusCosted cfg m.planner
        (encodeAndForwardCosted cfg dummy p.obs).val.zLatent p.available).val =
      (defaultActionBonusCosted cfg dummy.planner
        (encodeAndForwardCosted cfg dummy p.obs).val.zLatent p.available).val :=
    (v2DefaultActionBonus_eq_none cfg m.planner _ _).trans
      (v2DefaultActionBonus_eq_none cfg dummy.planner _ _).symm
  have hProj := v2WireStep_uniform_projection w m p
  change (v2WireFactory.step w m p).2.prevStep =
    v2NextPending w ((v2MemoryPartition w).learned m) ((v2MemoryPartition w).auxiliary m) p _
  rw [v2WireFactory_step_eq, hProj.2.2.2.2.2.1]
  unfold v2NextPending
  have hDummyEq :
      (encodeAndForwardCosted cfg m p.obs).val.rtuFeatsFinite =
        (encodeAndForwardCosted cfg dummy p.obs).val.rtuFeatsFinite ∧
      (encodeAndForwardCosted cfg m p.obs).val.zLatent =
        (encodeAndForwardCosted cfg dummy p.obs).val.zLatent ∧
      (encodeAndForwardCosted cfg m p.obs).val.controlFeats =
        (encodeAndForwardCosted cfg dummy p.obs).val.controlFeats :=
    ⟨hRtuF, hZ, hPhi⟩
  dsimp only [dummy, preL, aux, v2MemoryPartition, v2DummyControl, v2DummyPlanner]
    at hDummyEq hSarsaVals hPlanVals hHookVals ⊢
  rw [hDummyEq.1, hDummyEq.2.1, hDummyEq.2.2, hSarsaVals, hPlanVals, hHookVals]

theorem v2_finiteBehavioralQuotient (w : WireInterface) (seed : UInt64) :
    FiniteBehavioralQuotient (v2PolyAgent w seed) (v2MemoryPartition w) (fun _ => True) := by
  obtain ⟨L, hL⟩ := v2State_finite_enumeration (AgentConfig.forWire w)
  exact ⟨WireState w, id, L, fun m _ => hL m,
    fun _ _ _ _ _ hEq => by subst hEq; exact ⟨rfl, rfl⟩,
    fun _ _ _ _ hEq => by subst hEq; exact ⟨rfl, rfl, rfl⟩⟩

def v2_onceOnlyNoReplay (w : WireInterface) (seed : UInt64) :
    OnceOnlyNoReplay (v2PolyAgent w seed) (v2MemoryPartition w) V2Site where
  Inv _ := True
  inv_init := trivial
  inv_step _ _ _ := trivial
  stages := [⟨.direct .controlTrunkRtuAndPlanner .arriving,
    fun m p => (v2WireFactory.step w m p).2⟩]
  exec_sound _ _ _ := rfl
  stages_sound st hMem := by
    rw [List.mem_singleton] at hMem
    subst hMem
    have hQ := v2_finiteBehavioralQuotient w seed
    obtain ⟨L, hL⟩ := hQ.learned_finite
    obtain ⟨C, hC⟩ := hQ.credit_finite
    obtain ⟨P, hP⟩ := hQ.pending_finite
    exact ⟨fun _ _ _ => trivial, ⟨L, C, P, fun m p _ =>
      ⟨hL _ trivial, hC _ trivial, hP _ trivial⟩⟩⟩
  onceOnly := by
    refine ⟨?_, List.nodup_singleton V2Site.controlTrunkRtuAndPlanner⟩
    intro s src hMem
    simp only [stageEvents, List.map_singleton, List.mem_singleton] at hMem
    exact (ConsumptionEvent.direct.inj hMem).2
  noReset := by
    intro hMem
    simp only [stageEvents, List.map_singleton, List.mem_singleton] at hMem
    cases hMem
  pending_overwrite := (v2_pendingPreStepOverwrite w seed).toMarkov
  finite_quotient := v2_finiteBehavioralQuotient w seed

def v2WireFactory_onceOnly :
    PolyWireFactoryOnceOnly v2WireFactory v2MemoryPartition (fun _ => V2Site) where
  legal w _ := v2WireFactory_legal w
  contract w _ seed := v2_onceOnlyNoReplay w seed

theorem v2_directCountUpTo_le_one (w : WireInterface) (seed : UInt64)
    (horizon : Nat) (site : V2Site) (experience : Nat) :
    directCountUpTo (v2_onceOnlyNoReplay w seed).trace horizon site experience ≤ 1 :=
  (v2_onceOnlyNoReplay w seed).directCountUpTo_le_one horizon site experience

theorem v2_directCountUpTo_eq_one (w : WireInterface) (seed : UInt64)
    (horizon : Nat) {experience : Nat} (hlt : experience < horizon) :
    directCountUpTo (v2_onceOnlyNoReplay w seed).trace
      horizon .controlTrunkRtuAndPlanner experience = 1 :=
  (v2_onceOnlyNoReplay w seed).directCountUpTo_eq_one_of_mem horizon
    .controlTrunkRtuAndPlanner hlt (List.mem_map.mpr ⟨_, List.mem_cons_self .., rfl⟩)

theorem v2WireFactory_onceOnly_certified :
    ∃ cert : PolyWireFactoryOnceOnly v2WireFactory v2MemoryPartition (fun _ => V2Site),
      (∀ w (hAdmit : v2WireFactory.admitInterface w = true) seed horizon site experience,
        directCountUpTo (cert.contract w hAdmit seed).trace horizon site experience ≤ 1) ∧
      (∀ w (hAdmit : v2WireFactory.admitInterface w = true) seed horizon experience,
        experience < horizon →
        directCountUpTo (cert.contract w hAdmit seed).trace
          horizon .controlTrunkRtuAndPlanner experience = 1) :=
  ⟨v2WireFactory_onceOnly,
    fun w _ seed horizon site experience =>
      v2_directCountUpTo_le_one w seed horizon site experience,
    fun w _ seed horizon _ hlt =>
      v2_directCountUpTo_eq_one w seed horizon hlt⟩

theorem v2_exists_history_collision (w : WireInterface) (seed : UInt64) :
    ∃ horizon : Nat, ∀ m : WireState w,
      ∃ (s₁ s₂ : Nat → PolyPercept w.iface),
        (∃ j, j < horizon ∧ s₁ j ≠ s₂ j) ∧
        (v2MemoryPartition w).learned (driven ((v2PolyAgent w seed).resume m) s₁ horizon) =
          (v2MemoryPartition w).learned (driven ((v2PolyAgent w seed).resume m) s₂ horizon) ∧
        (v2MemoryPartition w).credit (driven ((v2PolyAgent w seed).resume m) s₁ horizon) =
          (v2MemoryPartition w).credit (driven ((v2PolyAgent w seed).resume m) s₂ horizon) ∧
        (v2MemoryPartition w).pending (driven ((v2PolyAgent w seed).resume m) s₁ horizon) =
          (v2MemoryPartition w).pending (driven ((v2PolyAgent w seed).resume m) s₂ horizon) ∧
        (∀ tail k,
          response ((v2PolyAgent w seed).resume
              (driven ((v2PolyAgent w seed).resume m) s₁ horizon)) tail k =
            response ((v2PolyAgent w seed).resume
              (driven ((v2PolyAgent w seed).resume m) s₂ horizon)) tail k) := by
  obtain ⟨h, hCol⟩ := (v2_onceOnlyNoReplay w seed).exists_history_collision
  exact ⟨h, fun m => hCol m trivial⟩

private def collidingTokenA : Features.SensorWord :=
  ⟨splitMix64 (0 + 0x517cc1b727220a95), 0⟩

private def collidingTokenB : Features.SensorWord :=
  ⟨splitMix64 (1 + 0x517cc1b727220a95), 1⟩

private theorem collidingTokens_ne : collidingTokenA ≠ collidingTokenB := by
  intro hEq
  exact absurd (congrArg Features.SensorWord.value hEq) (by decide)

private theorem collidingTokens_hash_eq :
    tokenHash collidingTokenA = tokenHash collidingTokenB := by
  unfold tokenHash collidingTokenA collidingTokenB
  simp only [UInt64.xor_self]

private theorem v2_obs_eq_of_encodeObs_parts (w : WireInterface)
    (obs₁ obs₂ : StructuredObs w.iface.maxTokens w.iface.maxScalars)
    (hTok : accumTokensVal (AgentConfig.forWire w).tokenBuckets
        (AgentConfig.forWire w).tokenBucketsPos obs₁.tokens =
      accumTokensVal (AgentConfig.forWire w).tokenBuckets
        (AgentConfig.forWire w).tokenBucketsPos obs₂.tokens)
    (hSc : accumScalarsVal (AgentConfig.forWire w).scalarBuckets
        (AgentConfig.forWire w).scalarBucketsPos obs₁.scalars obs₁.scalarMask =
      accumScalarsVal (AgentConfig.forWire w).scalarBuckets
        (AgentConfig.forWire w).scalarBucketsPos obs₂.scalars obs₂.scalarMask) :
    encodeObs (AgentConfig.forWire w) obs₁ = encodeObs (AgentConfig.forWire w) obs₂ := by
  apply Vector.ext
  intro idx hIdx
  change (encodeObs (AgentConfig.forWire w) obs₁).get ⟨idx, hIdx⟩ =
    (encodeObs (AgentConfig.forWire w) obs₂).get ⟨idx, hIdx⟩
  by_cases hT : idx < (AgentConfig.forWire w).tokenBuckets
  · have h1 := encodeObs_get_token (AgentConfig.forWire w) obs₁ ⟨idx, hT⟩
    have h2 := encodeObs_get_token (AgentConfig.forWire w) obs₂ ⟨idx, hT⟩
    rw [h1, h2, hTok]
  · by_cases hV :
        idx < (AgentConfig.forWire w).tokenBuckets + (AgentConfig.forWire w).scalarBuckets
    · let j : Fin (AgentConfig.forWire w).scalarBuckets :=
        ⟨idx - (AgentConfig.forWire w).tokenBuckets, by omega⟩
      have hJ :
          (⟨(AgentConfig.forWire w).tokenBuckets + j.val,
            by unfold AgentConfig.obsDim; omega⟩ : Fin (AgentConfig.forWire w).obsDim) =
          ⟨idx, hIdx⟩ := Fin.ext (by dsimp only [j]; omega)
      rw [← hJ, encodeObs_get_scalarVal (AgentConfig.forWire w) obs₁ j,
        encodeObs_get_scalarVal (AgentConfig.forWire w) obs₂ j, hSc]
    · let j : Fin (AgentConfig.forWire w).scalarBuckets :=
        ⟨idx - ((AgentConfig.forWire w).tokenBuckets + (AgentConfig.forWire w).scalarBuckets), by
          unfold AgentConfig.obsDim at hIdx; omega⟩
      have hJ :
          (⟨(AgentConfig.forWire w).tokenBuckets + (AgentConfig.forWire w).scalarBuckets + j.val,
            by unfold AgentConfig.obsDim; omega⟩ : Fin (AgentConfig.forWire w).obsDim) =
          ⟨idx, hIdx⟩ := Fin.ext (by dsimp only [j]; omega)
      rw [← hJ, encodeObs_get_scalarMask (AgentConfig.forWire w) obs₁ j,
        encodeObs_get_scalarMask (AgentConfig.forWire w) obs₂ j, hSc]

theorem v2_encodeObs_token_collision (w : WireInterface) (hTok : 0 < w.iface.maxTokens)
    (m : WireState w) :
    ∃ p₁ p₂ : PolyPercept w.iface, p₁ ≠ p₂ ∧
      encodeObs (AgentConfig.forWire w) p₁.obs = encodeObs (AgentConfig.forWire w) p₂.obs ∧
      v2WireFactory.step w m p₁ = v2WireFactory.step w m p₂ := by
  let obs₁ : StructuredObs w.iface.maxTokens w.iface.maxScalars :=
    { tokens := [collidingTokenA]
      tokensBounded := hTok
      scalars := Vector.replicate w.iface.maxScalars zeroUnitScalar
      scalarMask := Vector.replicate w.iface.maxScalars false }
  let obs₂ : StructuredObs w.iface.maxTokens w.iface.maxScalars :=
    { tokens := [collidingTokenB]
      tokensBounded := hTok
      scalars := Vector.replicate w.iface.maxScalars zeroUnitScalar
      scalarMask := Vector.replicate w.iface.maxScalars false }
  let p₁ : PolyPercept w.iface :=
    ⟨obs₁, ActionMask.all w.iface.maxActions, Binary32.zero,
      Vector.replicate w.iface.signalCount Binary32.zero⟩
  let p₂ : PolyPercept w.iface :=
    ⟨obs₂, ActionMask.all w.iface.maxActions, Binary32.zero,
      Vector.replicate w.iface.signalCount Binary32.zero⟩
  have hTokEq :
      accumTokensVal (AgentConfig.forWire w).tokenBuckets
          (AgentConfig.forWire w).tokenBucketsPos obs₁.tokens =
        accumTokensVal (AgentConfig.forWire w).tokenBuckets
          (AgentConfig.forWire w).tokenBucketsPos obs₂.tokens := by
    unfold accumTokensVal tokenBucket tokenContribution64
    simp only [obs₁, obs₂, List.foldl_cons, List.foldl_nil, collidingTokens_hash_eq]
  have hEnc := v2_obs_eq_of_encodeObs_parts w obs₁ obs₂ hTokEq rfl
  have hStep : v2WireFactory.step w m p₁ = v2WireFactory.step w m p₂ := by
    rw [v2WireFactory_step_eq, v2WireFactory_step_eq]
    exact v2WireStep_eq_of_encodeObs_eq w m obs₁ obs₂
      (ActionMask.all w.iface.maxActions) Binary32.zero
      (Vector.replicate w.iface.signalCount Binary32.zero) hEnc
  refine ⟨p₁, p₂, ?_, hEnc, hStep⟩
  intro hEq
  have hT := congrArg (fun p : PolyPercept w.iface => p.obs.tokens) hEq
  exact collidingTokens_ne (List.cons.inj hT).1

private def oneUnitScalar : UnitScalar :=
  ⟨Binary32.one, by decide⟩

private theorem zeroUnitScalar_ne_oneUnitScalar : zeroUnitScalar ≠ oneUnitScalar := by
  intro hEq
  exact absurd (congrArg Bounded32.value hEq) (by decide)

private theorem accumScalarsVal_allFalse {maxScalars : Nat} (scalarBuckets : Nat)
    (hPos : 0 < scalarBuckets) (scalars : Vector UnitScalar maxScalars) :
    accumScalarsVal scalarBuckets hPos scalars (Vector.replicate maxScalars false) =
      (Vector.replicate scalarBuckets PortableTrig.zero64,
        Vector.replicate scalarBuckets PortableTrig.zero64) := by
  unfold accumScalarsVal
  generalize (Vector.replicate scalarBuckets PortableTrig.zero64,
    Vector.replicate scalarBuckets PortableTrig.zero64) = init
  have hFold : ∀ (xs : List (Fin maxScalars))
      (acc : Vector Binary64 scalarBuckets × Vector Binary64 scalarBuckets),
      xs.foldl (fun acc idx =>
        if (Vector.replicate maxScalars false).get idx = true then
          let b : Fin scalarBuckets := ⟨idx.val % scalarBuckets, Nat.mod_lt _ hPos⟩
          let valSum := (acc.1.get b).add (Conversion.widen (scalars.get idx).value)
          let maskSum := (acc.2.get b).add PortableTrig.one64
          (acc.1.set b.val valSum b.isLt, acc.2.set b.val maskSum b.isLt)
        else acc) acc = acc := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x rest ih =>
      intro acc
      have hFalse : (Vector.replicate maxScalars false).get x = false := by
        simp [Vector.get]
      simp only [List.foldl_cons, hFalse, Bool.false_eq_true, ↓reduceIte]
      exact ih acc
  exact hFold (List.finRange maxScalars) init

theorem v2_encodeObs_maskedScalar_collision (w : WireInterface) (hSc : 0 < w.iface.maxScalars)
    (m : WireState w) :
    ∃ p₁ p₂ : PolyPercept w.iface, p₁ ≠ p₂ ∧
      encodeObs (AgentConfig.forWire w) p₁.obs = encodeObs (AgentConfig.forWire w) p₂.obs ∧
      v2WireFactory.step w m p₁ = v2WireFactory.step w m p₂ := by
  let obs₁ : StructuredObs w.iface.maxTokens w.iface.maxScalars :=
    { tokens := []
      tokensBounded := Nat.zero_le _
      scalars := Vector.replicate w.iface.maxScalars zeroUnitScalar
      scalarMask := Vector.replicate w.iface.maxScalars false }
  let obs₂ : StructuredObs w.iface.maxTokens w.iface.maxScalars :=
    { tokens := []
      tokensBounded := Nat.zero_le _
      scalars := Vector.replicate w.iface.maxScalars oneUnitScalar
      scalarMask := Vector.replicate w.iface.maxScalars false }
  let p₁ : PolyPercept w.iface :=
    ⟨obs₁, ActionMask.all w.iface.maxActions, Binary32.zero,
      Vector.replicate w.iface.signalCount Binary32.zero⟩
  let p₂ : PolyPercept w.iface :=
    ⟨obs₂, ActionMask.all w.iface.maxActions, Binary32.zero,
      Vector.replicate w.iface.signalCount Binary32.zero⟩
  have hScEq :
      accumScalarsVal (AgentConfig.forWire w).scalarBuckets
          (AgentConfig.forWire w).scalarBucketsPos obs₁.scalars obs₁.scalarMask =
        accumScalarsVal (AgentConfig.forWire w).scalarBuckets
          (AgentConfig.forWire w).scalarBucketsPos obs₂.scalars obs₂.scalarMask :=
    (accumScalarsVal_allFalse _ _ _).trans (accumScalarsVal_allFalse _ _ _).symm
  have hEnc := v2_obs_eq_of_encodeObs_parts w obs₁ obs₂ rfl hScEq
  have hStep : v2WireFactory.step w m p₁ = v2WireFactory.step w m p₂ := by
    rw [v2WireFactory_step_eq, v2WireFactory_step_eq]
    exact v2WireStep_eq_of_encodeObs_eq w m obs₁ obs₂
      (ActionMask.all w.iface.maxActions) Binary32.zero
      (Vector.replicate w.iface.signalCount Binary32.zero) hEnc
  refine ⟨p₁, p₂, ?_, hEnc, hStep⟩
  intro hEq
  have hS := congrArg (fun p : PolyPercept w.iface => p.obs.scalars[0]'hSc) hEq
  simp only [p₁, p₂, obs₁, obs₂, Vector.getElem_replicate] at hS
  exact zeroUnitScalar_ne_oneUnitScalar hS

def v2_strictOnceOnlyNoReplay_of_observing (w : WireInterface) (seed : UInt64)
    (hObs : 0 < w.iface.maxTokens ∨ 0 < w.iface.maxScalars) :
    StrictOnceOnlyNoReplay (v2PolyAgent w seed) (v2MemoryPartition w) V2Site where
  toOnceOnlyNoReplay := v2_onceOnlyNoReplay w seed
  no_raw_recall := by
    apply noRawPerceptRecall_of_step_collision (v2PolyAgent w seed) (v2MemoryPartition w)
      (fun _ => True)
    intro m _
    cases hObs with
    | inl hTok =>
      obtain ⟨p₁, p₂, hNe, _, hStep⟩ := v2_encodeObs_token_collision w hTok m
      exact ⟨p₁, p₂, hNe, congrArg Prod.snd hStep⟩
    | inr hSc =>
      obtain ⟨p₁, p₂, hNe, _, hStep⟩ := v2_encodeObs_maskedScalar_collision w hSc m
      exact ⟨p₁, p₂, hNe, congrArg Prod.snd hStep⟩

def v2_oneStream_strictOnceOnlyNoReplay (seed : UInt64) :
    StrictOnceOnlyNoReplay (v2PolyAgent oneStreamWireInterface seed)
      (v2MemoryPartition oneStreamWireInterface) V2Site :=
  v2_strictOnceOnlyNoReplay_of_observing oneStreamWireInterface seed (Or.inl (by decide))

private theorem v2Learned_ne_of_stateValue_bias_ne (w : WireInterface)
    (s₁ s₂ : WireState w)
    (hNe : s₁.planner.stateValue.bias ≠ s₂.planner.stateValue.bias) :
    (v2MemoryPartition w).learned s₁ ≠ (v2MemoryPartition w).learned s₂ :=
  fun hEq => hNe (congrArg (fun l => l.stateValue.bias) hEq)

private theorem v2Learned_ne_of_transitions_ne (w : WireInterface)
    (s₁ s₂ : WireState w)
    (hNe : s₁.planner.transitions ≠ s₂.planner.transitions) :
    (v2MemoryPartition w).learned s₁ ≠ (v2MemoryPartition w).learned s₂ :=
  fun hEq => hNe (congrArg V2Learned.transitions hEq)

private theorem smdpDynaBackupStep_transitions
    {cfg : Acorn.V2.AmortizedPlanner.PlannerConfig}
    (s : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg)
    (optPol : Acorn.V2.SmdpOptionPlanner.OptionPolicyFn cfg.model) :
    (Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStepCosted s optPol).val.transitions =
      s.transitions := by
  unfold Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStepCosted
  rw [CostedWith.dite_val]
  split
  · simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  · exact congrArg (fun st => st.transitions) (CostedWith.op_val _ s)

private theorem runSmdpBackups_transitions
    {cfg : Acorn.V2.AmortizedPlanner.PlannerConfig}
    (budget : Nat)
    (s : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg)
    (optPol : Acorn.V2.SmdpOptionPlanner.OptionPolicyFn cfg.model) :
    (Acorn.V2.SmdpOptionPlanner.runSmdpBackups budget s optPol).1.transitions =
      s.transitions := by
  unfold Acorn.V2.SmdpOptionPlanner.runSmdpBackups
    Acorn.V2.SmdpOptionPlanner.runSmdpBackupsCosted
  rw [CostedWith.bind_val, CostedWith.range_val, CostedWith.foldl_val]
  have hFold :
      ∀ (steps : List Nat) (acc : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg × Nat),
        (steps.foldl
          (fun (a : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg × Nat) (_ : Nat) =>
            (CostedWith.dite (0 < a.1.queries.populatedCount)
              (fun _ => do
                let next ← Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStepCosted a.1 optPol
                CostedWith.pure (next, a.2 + 1))
              (fun _ => CostedWith.pure a)).val)
          acc).1.transitions = acc.1.transitions := by
    intro steps
    induction steps with
    | nil => intro _; rfl
    | cons _ rest ih =>
      intro acc
      rw [List.foldl_cons, ih, CostedWith.dite_val]
      split
      · simp only [CostedWith.bind_val, CostedWith.pure_val]
        exact smdpDynaBackupStep_transitions acc.1 optPol
      · simp only [CostedWith.pure_val]
  exact hFold (List.range budget) (s, 0)

private theorem smdpLearnAndPlan_transitions
    {cfg : Acorn.V2.AmortizedPlanner.PlannerConfig}
    (s : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg)
    (optPol : Acorn.V2.SmdpOptionPlanner.OptionPolicyFn cfg.model)
    (inp : Acorn.V2.SmdpOptionPlanner.SmdpTransitionInput cfg.model) :
    (Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlan s optPol inp).1.transitions =
      s.transitions.set inp.action.val
        (((s.transitions.get inp.action).updateCosted cfg.model.stepSize
          inp.prevLatent inp.nextLatent inp.reward).val)
        inp.action.isLt := by
  unfold Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlan
    Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlanCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  change (Acorn.V2.SmdpOptionPlanner.runSmdpBackups cfg.planBudget _ optPol).1.transitions = _
  rw [runSmdpBackups_transitions]
  unfold Acorn.V2.SmdpOptionPlanner.smdpModelLearnCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]

private theorem dotProductWide_zeroWeights_num {d : Nat}
    (z : Acorn.V2.LatentActionModel.LatentVec d) :
    let v := (Acorn.V2.LatentActionModel.dotProductWideCosted
      (Vector.replicate d Acorn.V2.LatentActionModel.zeroWeight) z).val
    v.Finite ∧ AcornVerif.CurrentArithmetic.numerical64 v = 0 := by
  rw [Acorn.V2.LatentActionModel.dotProductWideCosted_val_eq]
  have hW0F : (Conversion.widen Acorn.V2.LatentActionModel.zeroWeight.value).Finite := by
    decide
  have hW0N :
      AcornVerif.CurrentArithmetic.numerical64
        (Conversion.widen Acorn.V2.LatentActionModel.zeroWeight.value) = 0 := by
    change AcornVerif.CurrentArithmetic.numerical64
      (Conversion.widen Binary32.zero) = 0
    rw [AcornVerif.CurrentOrder.numerical_widen_exact Binary32.zero (by decide)]
    exact AcornVerif.V2.RealSwiftTd.binary32_zero_numerical
  have hFold :
      ∀ (xs : List (Fin d)) (acc : Binary64),
        acc.Finite → AcornVerif.CurrentArithmetic.numerical64 acc = 0 →
        let r := xs.foldl
          (fun a idx =>
            a.add ((Conversion.widen
                ((Vector.replicate d Acorn.V2.LatentActionModel.zeroWeight).get idx).value).mul
              (Conversion.widen (z.get idx).value)))
          acc
        r.Finite ∧ AcornVerif.CurrentArithmetic.numerical64 r = 0 := by
    intro xs
    induction xs with
    | nil => intro acc hF hN; exact ⟨hF, hN⟩
    | cons idx rest ih =>
      intro acc hF hN
      rw [List.foldl_cons]
      have hW : (Vector.replicate d Acorn.V2.LatentActionModel.zeroWeight).get idx =
          Acorn.V2.LatentActionModel.zeroWeight := Vector.getElem_replicate idx.isLt
      rw [hW]
      have hMul := AcornVerif.V2.AgentV2Frame2Float.b64_mul_zero_l
        (Conversion.widen Acorn.V2.LatentActionModel.zeroWeight.value)
        (Conversion.widen (z.get idx).value) hW0F
        (Conversion.widen_finite _ (z.get idx).legal.1) hW0N
      have hAdd := AcornVerif.V2.AgentV2Frame2Float.b64_add_zero_r acc _ hF hMul.1 hMul.2
        (by rw [hN, abs_zero]; decide)
      exact ih _ hAdd.1 (hAdd.2.trans hN)
  exact hFold (List.finRange d) Acorn.V2.LatentActionModel.binary64Zero
    (by decide) AcornVerif.V2.AgentV2Frame2Float.b64_zero_num

private theorem transitionSlice_initial_update_rewardBias_ne {d : Nat}
    (prevLatent nextLatent : Acorn.V2.LatentActionModel.LatentVec d) :
    ((Acorn.V2.LatentActionModel.TransitionSlice.initial d).updateCosted
      defaultPlannerStepSize prevLatent nextLatent
      (Bounded32.project Acorn.V2.LatentActionModel.rewardRange Binary32.one)).val.rewardBias ≠
      Acorn.V2.LatentActionModel.zeroWeight := by
  have hUpd := (Acorn.V2.LatentActionModel.TransitionSlice.updateCosted_bias_eq
    (Acorn.V2.LatentActionModel.TransitionSlice.initial d)
    defaultPlannerStepSize prevLatent nextLatent
    (Bounded32.project Acorn.V2.LatentActionModel.rewardRange Binary32.one)).2
  have hPred := (Acorn.V2.LatentActionModel.TransitionSlice.predictCosted_val_eq
    (Acorn.V2.LatentActionModel.TransitionSlice.initial d) prevLatent).2
  have hInitW := (Acorn.V2.LatentActionModel.TransitionSlice.initial_weights_eq d).2
  have hInitB := (Acorn.V2.LatentActionModel.TransitionSlice.initial_bias_eq d).2
  rw [Acorn.V2.LatentActionModel.affineWideCosted_val_eq, hInitW, hInitB] at hPred
  rw [hUpd, hPred, hInitB, Acorn.V2.LatentActionModel.updateBias64_eq]
  have hDot := dotProductWide_zeroWeights_num prevLatent
  have hW0F : (Conversion.widen Acorn.V2.LatentActionModel.zeroWeight.value).Finite := by decide
  have hW0N :
      AcornVerif.CurrentArithmetic.numerical64
        (Conversion.widen Acorn.V2.LatentActionModel.zeroWeight.value) = 0 := by
    change AcornVerif.CurrentArithmetic.numerical64 (Conversion.widen Binary32.zero) = 0
    rw [AcornVerif.CurrentOrder.numerical_widen_exact Binary32.zero (by decide)]
    exact AcornVerif.V2.RealSwiftTd.binary32_zero_numerical
  have hAff := AcornVerif.V2.AgentV2Frame2Float.b64_add_zero_r _ _ hDot.1 hW0F hW0N
    (by rw [hDot.2, abs_zero]; decide)
  have hNar := AcornVerif.V2.AgentV2Frame2Float.narrow_zero_of_num64 _
    hAff.1 (hAff.2.trans hDot.2)
  rcases AcornVerif.V2.AgentV2Frame2Float.b32_eq_zero_or_negZero _ hNar.1 hNar.2 with hZ | hZ
  · rw [hZ]; decide
  · rw [hZ]; decide

theorem v2WireFactory_twoStep_transitionRewardBias_changes (w : WireInterface) (seed : UInt64)
    (p0 p1 : PolyPercept w.iface) (hRew1 : p1.reward = Binary32.one) :
    let s0 := v2WireFactory.init w seed
    let s1 := (v2WireFactory.step w s0 p0).2
    let s2 := (v2WireFactory.step w s1 p1).2
    s2.planner.transitions ≠ s0.planner.transitions := by
  intro s0 s1 s2 hEq
  let cfg := AgentConfig.forWire w
  have hInit : s0 = State.initial cfg seed := v2WireFactory_init_eq w seed
  have hPrev0 : s0.prevStep = none := hInit ▸ State.initial_prevStep cfg seed
  have hPl0 : s0.planner = Acorn.V2.SmdpOptionPlanner.SmdpPlannerState.initial cfg.plannerConfig :=
    hInit ▸ State.initial_planner cfg seed
  have hStep0 : s1 = (Acorn.V2.Agent.step cfg s0 p0.obs p0.reward p0.available p0.signals).2.1 :=
    congrArg Prod.snd ((v2WireFactory_step_eq w s0 p0).trans (v2WireStep_eq_step w s0 p0))
  obtain ⟨tr, hTr, hPl1⟩ := step_planner_none cfg s0 hPrev0 p0.obs p0.reward p0.available p0.signals
  have hTrans1 : s1.planner.transitions = s0.planner.transitions := by
    rw [hStep0, hPl1]
    exact runSmdpBackups_transitions (cfg := cfg.plannerConfig) cfg.planBudget _
      (v2OptionPolicy cfg p0.available)
  have hProj0 := v2WireStep_uniform_projection w s0 p0
  obtain ⟨prev0, hPrev1⟩ : ∃ prev0 : PrevStep cfg, s1.prevStep = some prev0 :=
    ⟨_, (congrArg (fun x => x.2.prevStep) (v2WireFactory_step_eq w s0 p0)).trans
      hProj0.2.2.2.2.2.1⟩
  have hStep1 : s2 = (Acorn.V2.Agent.step cfg s1 p1.obs p1.reward p1.available p1.signals).2.1 :=
    congrArg Prod.snd ((v2WireFactory_step_eq w s1 p1).trans (v2WireStep_eq_step w s1 p1))
  obtain ⟨_, trEv, hPl2⟩ :=
    step_some_transitions cfg s1 prev0 hPrev1 p1.obs p1.reward p1.available p1.signals
  have hTrans2 :
      s2.planner.transitions =
        s1.planner.transitions.set prev0.action.val
          (((s1.planner.transitions.get prev0.action).updateCosted cfg.plannerConfig.model.stepSize
            prev0.latent (encodeAndForwardCosted cfg s1 p1.obs).val.zLatent
            (Bounded32.project Acorn.V2.LatentActionModel.rewardRange p1.reward)).val)
          prev0.action.isLt := by
    rw [hStep1, hPl2]
    exact smdpLearnAndPlan_transitions s1.planner (v2OptionPolicy cfg p1.available) _
  have hAct0Eq := congrArg (fun v => (v.get prev0.action).rewardBias) hEq
  rw [hTrans2] at hAct0Eq
  have hGetSet :
      ((s1.planner.transitions.set prev0.action.val
        (((s1.planner.transitions.get prev0.action).updateCosted cfg.plannerConfig.model.stepSize
          prev0.latent (encodeAndForwardCosted cfg s1 p1.obs).val.zLatent
          (Bounded32.project Acorn.V2.LatentActionModel.rewardRange p1.reward)).val)
        prev0.action.isLt).get prev0.action) =
      ((s1.planner.transitions.get prev0.action).updateCosted cfg.plannerConfig.model.stepSize
        prev0.latent (encodeAndForwardCosted cfg s1 p1.obs).val.zLatent
        (Bounded32.project Acorn.V2.LatentActionModel.rewardRange p1.reward)).val := by
    change (Vector.set ..)[prev0.action.val]'prev0.action.isLt = _
    exact Vector.getElem_set_self prev0.action.isLt
  rw [hGetSet, hTrans1, hPl0, hRew1] at hAct0Eq
  have hInitSlice :
      ((Acorn.V2.SmdpOptionPlanner.SmdpPlannerState.initial cfg.plannerConfig).transitions.get
        prev0.action) =
      Acorn.V2.LatentActionModel.TransitionSlice.initial cfg.plannerConfig.model.latentDim :=
    Vector.getElem_replicate prev0.action.isLt
  rw [hInitSlice, (Acorn.V2.LatentActionModel.TransitionSlice.initial_bias_eq _).2] at hAct0Eq
  exact transitionSlice_initial_update_rewardBias_ne prev0.latent
    (encodeAndForwardCosted cfg s1 p1.obs).val.zLatent hAct0Eq

theorem v2MemoryPartition_nonVacuous (w : WireInterface) (seed : UInt64) :
    NonVacuousLearnedPartition (v2MemoryPartition w) := by
  let s0 : WireState w := v2WireFactory.init w seed
  let s1 : WireState w :=
    { s0 with
      planner :=
        { s0.planner with
          stateValue :=
            { s0.planner.stateValue with
              bias := Acorn.V2.LatentActionModel.posSixteenthWeight } } }
  refine ⟨s0, s1, v2Learned_ne_of_stateValue_bias_ne w s0 s1 ?_⟩
  have h0 : s0.planner.stateValue.bias = Acorn.V2.LatentActionModel.zeroWeight := by
    dsimp only [s0]
    rw [v2WireFactory_init_eq, State.initial_planner]
    exact Acorn.V2.AmortizedPlanner.LinearHead.initial_bias _
  rw [h0]
  change Acorn.V2.LatentActionModel.zeroWeight ≠ Acorn.V2.LatentActionModel.posSixteenthWeight
  decide

theorem v2DeclaredPartition_nonVacuous (w : WireInterface) (seed : UInt64) :
    (v2DeclaredPartition w).NonVacuous := by
  unfold DeclaredPartition.NonVacuous
  exact v2MemoryPartition_nonVacuous w seed

theorem v2_not_counterfactuallyFrozen (w : WireInterface) (seed : UInt64) :
    ¬ PolyCounterfactuallyFrozen (v2PolyAgent w seed) (v2MemoryPartition w)
      (v2PolyAgent w seed).initial := by
  intro hFrozen
  let obs : StructuredObs w.iface.maxTokens w.iface.maxScalars :=
    { tokens := []
      tokensBounded := Nat.zero_le _
      scalars := Vector.replicate w.iface.maxScalars zeroUnitScalar
      scalarMask := Vector.replicate w.iface.maxScalars false }
  let mask := ActionMask.all w.iface.maxActions
  let sigs := Vector.replicate w.iface.signalCount Binary32.zero
  let p0 : PolyPercept w.iface := ⟨obs, mask, Binary32.zero, sigs⟩
  let p1 : PolyPercept w.iface := ⟨obs, mask, Binary32.one, sigs⟩
  let stream : Nat → PolyPercept w.iface := fun t => if t = 0 then p0 else p1
  have h2 := hFrozen stream 2
  have hNe := v2Learned_ne_of_transitions_ne w _ _
    (v2WireFactory_twoStep_transitionRewardBias_changes w seed p0 p1 rfl)
  exact hNe h2

theorem v2_probe_not_counterfactuallyFrozen (seed : UInt64) :
    ¬ PolyCounterfactuallyFrozen
      (v2PolyAgent AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface seed)
      (v2MemoryPartition AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface)
      (v2PolyAgent AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface seed).initial := by
  intro hFrozen
  let cfg := AgentConfig.forWire AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface
  let m0 := v2WireFactory.init AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface seed
  let p0 := AcornVerif.V2.AgentV2Frame2.binaryProbePercept Binary32.zero
  let step0 := v2WireFactory.step AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface m0 p0
  let p1T := AcornVerif.V2.AgentV2Frame2.binaryProbePercept Binary32.one
  let p1F := AcornVerif.V2.AgentV2Frame2.binaryProbePercept Binary32.one.negate
  let step1T := v2WireFactory.step AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface step0.2 p1T
  let step1F := v2WireFactory.step AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface step0.2 p1F
  let sT : Nat → PolyPercept AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface.iface :=
    fun t => if t = 0 then p0 else p1T
  let sF : Nat → PolyPercept AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface.iface :=
    fun t => if t = 0 then p0 else p1F
  have hLT :
      (v2MemoryPartition AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface).learned step1T.2 =
        (v2MemoryPartition AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface).learned m0 :=
    hFrozen sT 2
  have hLF :
      (v2MemoryPartition AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface).learned step1F.2 =
        (v2MemoryPartition AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface).learned m0 :=
    hFrozen sF 2
  have hL :
      (v2MemoryPartition AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface).learned step1T.2 =
        (v2MemoryPartition AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface).learned step1F.2 :=
    hLT.trans hLF.symm
  have hRtuParams : step1T.2.rtuParams = step1F.2.rtuParams :=
    congrArg (fun l : V2Learned cfg => l.rtuParams) hL
  have hTrunkL : projectTrunkLearned step1T.2.trunk = projectTrunkLearned step1F.2.trunk :=
    congrArg (fun l : V2Learned cfg => l.trunk) hL
  have hControlL : projectControlLearned step1T.2.control =
      projectControlLearned step1F.2.control :=
    congrArg (fun l : V2Learned cfg => l.control) hL
  have hActVals : step1T.2.planner.actionValues = step1F.2.planner.actionValues :=
    congrArg (fun l : V2Learned cfg => l.actionValues) hL
  have hRtuState : step1T.2.rtuState = step1F.2.rtuState := by
    dsimp only [step1T, step1F]
    rw [v2WireFactory_step_rtuState
        AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface step0.2 p1T,
      v2WireFactory_step_rtuState
        AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface step0.2 p1F,
      encodeAndForward_nextRtuState_eq, encodeAndForward_nextRtuState_eq,
      encodeAndRtu_nextRtuState_eq, encodeAndRtu_nextRtuState_eq]
    rfl
  have hFeats : (encodeAndRtuCosted cfg step1T.2 p0.obs).val.1 =
      (encodeAndRtuCosted cfg step1F.2 p0.obs).val.1 := by
    apply Vector.ext
    intro i hi
    change ((encodeAndRtuCosted cfg step1T.2 p0.obs).val.1).get ⟨i, hi⟩ =
      ((encodeAndRtuCosted cfg step1F.2 p0.obs).val.1).get ⟨i, hi⟩
    rw [encodeAndRtu_feats_get, encodeAndRtu_feats_get, hRtuParams, hRtuState]
  have hZ : (encodeAndForwardCosted cfg step1T.2 p0.obs).val.zLatent =
      (encodeAndForwardCosted cfg step1F.2 p0.obs).val.zLatent := by
    apply Vector.ext
    intro k hk
    change (encodeAndForwardCosted cfg step1T.2 p0.obs).val.zLatent.get ⟨k, hk⟩ =
      (encodeAndForwardCosted cfg step1F.2 p0.obs).val.zLatent.get ⟨k, hk⟩
    rw [encodeAndForward_zLatent_get, encodeAndForward_zLatent_get, hFeats]
    have hOut :
        (Acorn.CompactTrunk.forwardWithCache cfg.trunkCfg step1T.2.trunk
          (encodeAndRtuCosted cfg step1F.2 p0.obs).val.1).output =
        (Acorn.CompactTrunk.forwardWithCache cfg.trunkCfg step1F.2.trunk
          (encodeAndRtuCosted cfg step1F.2 p0.obs).val.1).output :=
      congrArg Acorn.CompactTrunk.ForwardCache.output
        (trunk_forwardWithCache_eq_of_learned cfg.trunkCfg step1T.2.trunk step1F.2.trunk hTrunkL
          (encodeAndRtuCosted cfg step1F.2 p0.obs).val.1)
    rw [hOut]
  have hPhi : (encodeAndForwardCosted cfg step1T.2 p0.obs).val.controlFeats =
      (encodeAndForwardCosted cfg step1F.2 p0.obs).val.controlFeats := by
    rw [encodeAndForward_controlFeats_eq, encodeAndForward_controlFeats_eq, hZ]
  have hSarsaVals :
      (step1T.2.control.predictAllCosted
        (encodeAndForwardCosted cfg step1F.2 p0.obs).val.controlFeats).val =
      (step1F.2.control.predictAllCosted
        (encodeAndForwardCosted cfg step1F.2 p0.obs).val.controlFeats).val :=
    control_predictAll_eq_of_learned step1T.2.control step1F.2.control hControlL _
  have hPlanVals :
      (plannerActionValuesCosted cfg step1T.2.planner
        (encodeAndForwardCosted cfg step1F.2 p0.obs).val.zLatent).val =
      (plannerActionValuesCosted cfg step1F.2.planner
        (encodeAndForwardCosted cfg step1F.2 p0.obs).val.zLatent).val := by
    apply Vector.ext
    intro a ha
    change (plannerActionValuesCosted cfg step1T.2.planner _).val.get ⟨a, ha⟩ =
      (plannerActionValuesCosted cfg step1F.2.planner _).val.get ⟨a, ha⟩
    rw [plannerActionValues_get, plannerActionValues_get, hActVals]
  have hValEq : AcornVerif.V2.AgentV2Frame2Bridge.v2ValProj step1T.2 p0 =
      AcornVerif.V2.AgentV2Frame2Bridge.v2ValProj step1F.2 p0 := by
    unfold AcornVerif.V2.AgentV2Frame2Bridge.v2ValProj
    dsimp only
    rw [hPhi, hZ, hSarsaVals, hPlanVals]
    have hBonusEq :=
      (v2DefaultActionBonus_eq_none cfg step1T.2.planner
        (encodeAndForwardCosted cfg step1F.2 p0.obs).val.zLatent p0.available).trans
      (v2DefaultActionBonus_eq_none cfg step1F.2.planner
        (encodeAndForwardCosted cfg step1F.2 p0.obs).val.zLatent p0.available).symm
    rw [hBonusEq]
  have hSepT :=
    (AcornVerif.V2.AgentV2Frame2Bridge.v2WireFactory_probe2_separated seed true).2.2.2.2.1
  have hSepF :=
    (AcornVerif.V2.AgentV2Frame2Bridge.v2WireFactory_probe2_separated seed false).2.2.2.2.1
  simp only [↓reduceIte] at hSepT hSepF
  have hGetEq :
      (AcornVerif.V2.AgentV2Frame2Bridge.v2ValProj step1T.2 p0).get step0.1 =
        (AcornVerif.V2.AgentV2Frame2Bridge.v2ValProj step1F.2 p0).get step0.1 :=
    congrArg (fun v => v.get step0.1) hValEq
  change (1 : ℚ) / 200000 ≤
      1 * AcornVerif.CurrentArithmetic.numerical32
        ((AcornVerif.V2.AgentV2Frame2Bridge.v2ValProj step1T.2 p0).get step0.1) at hSepT
  change (1 : ℚ) / 200000 ≤
      (-1) * AcornVerif.CurrentArithmetic.numerical32
        ((AcornVerif.V2.AgentV2Frame2Bridge.v2ValProj step1F.2 p0).get step0.1) at hSepF
  rw [hGetEq] at hSepT
  linarith

theorem v2_oneStreamWireAgent_not_counterfactuallyFrozen :
    ¬ OneStream.CounterfactuallyFrozen
      (oneStreamWireAgent oneStreamWireInterface 0 oneStreamWorld oneStreamPerceptOf id
        v2WireFactory)
      (v2DeclaredPartition oneStreamWireInterface)
      (v2WireFactory.init oneStreamWireInterface 0) := by
  intro hFrozen
  let pair0 : oneStreamWorld.Obs × Rat := ((0 : Nat), (0 : Rat))
  let pair1 : oneStreamWorld.Obs × Rat := ((0 : Nat), (1 : Rat))
  let stream : Nat → oneStreamWorld.Obs × Rat := fun t => if t = 0 then pair0 else pair1
  have h2 := hFrozen stream 2
  have hRew1 : (oneStreamPerceptOf pair1).reward = Binary32.one := by decide
  have hNe := v2Learned_ne_of_transitions_ne oneStreamWireInterface _ _
    (v2WireFactory_twoStep_transitionRewardBias_changes oneStreamWireInterface 0
      (oneStreamPerceptOf pair0) (oneStreamPerceptOf pair1) hRew1)
  exact hNe h2

end AcornVerif.Intent.OneStreamImplementation
