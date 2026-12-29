module

public import AcornVerif.V2.AgentV2Or3OnceOnly

@[expose] public section

namespace AcornVerif.Intent.OneStreamImplementation

open LeanIntent Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire Acorn.V2.Agent
open AcornVerif.PolyKernel AcornVerif.OnceOnly
open AcornVerif.Intent AcornVerif.Intent.Decisions AcornVerif.Intent.OneStream
open AcornVerif.Intent.WorldInterface AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Or3OnceOnly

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
  let fwd := (encodeAndRtuLatentCosted cfg m p.obs).val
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
      decide (prev.latent = fwd.zLatent) &&
      (prev.action.val == act.val)
  let coreMatchesArrival : Bool :=
    let expectedCore :=
      (csluOr2Or3StepSnapshotCosted w cfg.csluCfg m.cslu m.or2 m.or3 p).val
    (act.val == expectedCore.1.val) &&
    (Acorn.Or3.csluOr2Or3EncodeSnapshot w (next.cslu, (next.or2, next.or3)) ==
      Acorn.Or3.csluOr2Or3EncodeSnapshot w
        (expectedCore.2.1, (expectedCore.2.2.1, expectedCore.2.2.2)))
  rtuMatchesArrival && prevMatchesArrival && coreMatchesArrival

def wireFactoryIsReset (w : WireInterface) (init0 m next : WireState w)
    (arrivingTransition : Bool) : Bool :=
  (m.prevStep.isSome && next.prevStep.isNone) ||
  (decide (0 < m.planner.queries.populatedCount) &&
    next.planner.queries.populatedCount == 0) ||
  (m.planner.stepsApplied != 0 && next.planner.stepsApplied == 0 &&
    m.planner.stepsApplied + 1 != 0) ||
  (m.prevStep.isSome && !arrivingTransition &&
    (((Acorn.Or3.csluOr2Or3EncodeSnapshot w (next.cslu, (next.or2, next.or3)) ==
        Acorn.Or3.csluOr2Or3EncodeSnapshot w (init0.cslu, (init0.or2, init0.or3))) &&
      !(Acorn.Or3.csluOr2Or3EncodeSnapshot w (m.cslu, (m.or2, m.or3)) ==
        Acorn.Or3.csluOr2Or3EncodeSnapshot w (init0.cslu, (init0.or2, init0.or3)))) ||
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

theorem v2Step_totalBackups (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    (Acorn.V2.Agent.step cfg state obs reward mask signals).2.1.planner.totalBackups =
      state.planner.totalBackups + cfg.planBudget.toUInt64 := by
  cases hPrev : state.prevStep with
  | none =>
    obtain ⟨tr, hTr, hEq⟩ := step_planner_none cfg state hPrev obs reward mask signals
    rw [hEq]
    have hPop : 0 < (state.planner.queries.push cfg.queryCapacityPos
        ⟨(encodeAndRtuLatentCosted cfg state obs).val.zLatent,
          (Acorn.V2.Agent.step cfg state obs reward mask signals).1⟩).populatedCount :=
      Acorn.V2.AmortizedPlanner.QuerySet.push_populatedCount_pos state.planner.queries
        cfg.queryCapacityPos _
    exact runSmdpBackups_totalBackups cfg.planBudget
      { state.planner with
        queries := state.planner.queries.push cfg.queryCapacityPos
          ⟨(encodeAndRtuLatentCosted cfg state obs).val.zLatent,
            (Acorn.V2.Agent.step cfg state obs reward mask signals).1⟩
        track := tr
        trackValid := hTr }
      (v2OptionPolicy cfg mask) hPop
  | some prev =>
    obtain ⟨_, trEv, hEq⟩ := step_some_planner cfg state prev hPrev obs reward mask signals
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

theorem v2Step_queries_populatedCount_pos (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    0 < (Acorn.V2.Agent.step cfg state obs reward mask
      signals).2.1.planner.queries.populatedCount := by
  cases hPrev : state.prevStep with
  | none =>
    obtain ⟨tr, hTr, hEq⟩ := step_planner_none cfg state hPrev obs reward mask signals
    rw [hEq]
    let seeded : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg.plannerConfig :=
      { state.planner with
        queries := state.planner.queries.push cfg.queryCapacityPos
          ⟨(encodeAndRtuLatentCosted cfg state obs).val.zLatent,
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
    obtain ⟨_, _, hEq⟩ := step_some_planner cfg state prev hPrev obs reward mask signals
    rw [hEq]
    exact smdpLearnAndPlan_queries_populatedCount_pos state.planner (v2OptionPolicy cfg mask) _

private theorem smdpDynaBackupStep_stepsApplied
    {cfg : Acorn.V2.AmortizedPlanner.PlannerConfig}
    (s : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg)
    (optPol : Acorn.V2.SmdpOptionPlanner.OptionPolicyFn cfg.model)
    (hPop : 0 < s.queries.populatedCount) :
    (Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStep s optPol).stepsApplied = s.stepsApplied := by
  unfold Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStep
    Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStepCosted
  rw [CostedWith.dite_val, dite_eq_left hPop]
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]

private theorem runSmdpBackups_stepsApplied
    {cfg : Acorn.V2.AmortizedPlanner.PlannerConfig}
    (budget : Nat)
    (s : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg)
    (optPol : Acorn.V2.SmdpOptionPlanner.OptionPolicyFn cfg.model)
    (hPop : 0 < s.queries.populatedCount) :
    (Acorn.V2.SmdpOptionPlanner.runSmdpBackups budget s optPol).1.stepsApplied =
      s.stepsApplied := by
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
          (st, done)).1.stepsApplied = st.stepsApplied := by
    intro steps
    induction steps with
    | nil => intro st _ _; rfl
    | cons _ rest ih =>
      intro st done hP
      have hStepPop := (smdpDynaBackupStep_totalBackups st optPol hP).1
      have hStepApp := smdpDynaBackupStep_stepsApplied st optPol hP
      rw [List.foldl_cons]
      simp only [hP, ↓reduceIte]
      have hRec := ih (Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStep st optPol) (done + 1)
        (hStepPop.symm ▸ hP)
      dsimp only [Acorn.V2.SmdpOptionPlanner.smdpDynaBackupStep] at hRec hStepApp
      exact hRec.trans hStepApp
  exact hFold (List.range budget) s 0 hPop

private theorem smdpLearnAndPlan_stepsApplied
    {cfg : Acorn.V2.AmortizedPlanner.PlannerConfig}
    (s : Acorn.V2.SmdpOptionPlanner.SmdpPlannerState cfg)
    (optPol : Acorn.V2.SmdpOptionPlanner.OptionPolicyFn cfg.model)
    (inp : Acorn.V2.SmdpOptionPlanner.SmdpTransitionInput cfg.model) :
    (Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlan s optPol inp).1.stepsApplied =
      s.stepsApplied + 1 := by
  unfold Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlan
    Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlanCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  let learned := (Acorn.V2.SmdpOptionPlanner.smdpModelLearnCosted s inp).val
  have hLearnedSteps : learned.stepsApplied = s.stepsApplied + 1 := by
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
  have hRun := runSmdpBackups_stepsApplied cfg.planBudget
    { learned with
      queries := learned.queries.push cfg.queryCapacityPos ⟨inp.prevLatent, inp.action⟩
      stateValue := vRes.1
      stateValueTrace := vRes.2
      actionValues := qRes.1
      actionValueTraces := qRes.2 }
    optPol hPop
  dsimp only [Acorn.V2.SmdpOptionPlanner.runSmdpBackups] at hRun
  exact hRun.trans hLearnedSteps

theorem v2Step_stepsApplied (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars)
    (reward : Binary32) (mask : ActionMask cfg.maxActions)
    (signals : Vector Binary32 cfg.wire.iface.signalCount) :
    (Acorn.V2.Agent.step cfg state obs reward mask signals).2.1.planner.stepsApplied =
      if state.prevStep.isSome then state.planner.stepsApplied + 1
      else state.planner.stepsApplied := by
  cases hPrev : state.prevStep with
  | none =>
    obtain ⟨tr, hTr, hEq⟩ := step_planner_none cfg state hPrev obs reward mask signals
    rw [hEq]
    have hPop : 0 < (state.planner.queries.push cfg.queryCapacityPos
        ⟨(encodeAndRtuLatentCosted cfg state obs).val.zLatent,
          (Acorn.V2.Agent.step cfg state obs reward mask signals).1⟩).populatedCount :=
      Acorn.V2.AmortizedPlanner.QuerySet.push_populatedCount_pos state.planner.queries
        cfg.queryCapacityPos _
    exact runSmdpBackups_stepsApplied cfg.planBudget
      { state.planner with
        queries := state.planner.queries.push cfg.queryCapacityPos
          ⟨(encodeAndRtuLatentCosted cfg state obs).val.zLatent,
            (Acorn.V2.Agent.step cfg state obs reward mask signals).1⟩
        track := tr
        trackValid := hTr }
      (v2OptionPolicy cfg mask) hPop
  | some prev =>
    obtain ⟨_, _, hEq⟩ := step_some_planner cfg state prev hPrev obs reward mask signals
    rw [hEq]
    exact smdpLearnAndPlan_stepsApplied state.planner (v2OptionPolicy cfg mask) _

theorem v2WireFactory_step_stepsApplied (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    (v2WireFactory.step w state percept).2.planner.stepsApplied =
      if state.prevStep.isSome then state.planner.stepsApplied + 1
      else state.planner.stepsApplied := by
  rw [v2WireFactory_step_eq, v2WireStep_eq_step]
  exact v2Step_stepsApplied (AgentConfig.forWire w) state percept.obs percept.reward
    percept.available percept.signals

theorem v2WireFactory_step_queries_populatedCount_pos (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    0 < (v2WireFactory.step w state percept).2.planner.queries.populatedCount := by
  rw [v2WireFactory_step_eq, v2WireStep_eq_step]
  exact v2Step_queries_populatedCount_pos (AgentConfig.forWire w) state percept.obs percept.reward
    percept.available percept.signals

theorem v2WireFactory_step_rtuState (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    (v2WireFactory.step w state percept).2.rtuState =
      (encodeAndRtuLatentCosted (AgentConfig.forWire w) state percept.obs).val.nextRtuState := by
  rw [v2WireFactory_step_eq, v2WireStep_eq_step]
  exact step_rtuState_eq (AgentConfig.forWire w) state percept.obs percept.reward
    percept.available percept.signals

theorem v2WireFactory_step_prevStep (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    (v2WireFactory.step w state percept).2.prevStep =
      some ⟨(encodeAndRtuLatentCosted (AgentConfig.forWire w) state percept.obs).val.zLatent,
        (v2WireFactory.step w state percept).1,
        v2OptionTargetProbs (AgentConfig.forWire w) percept.available
          (v2WireFactory.step w state percept).1⟩ := by
  rw [v2WireFactory_step_eq, v2WireStep_eq_step]
  exact step_prevStep_eq (AgentConfig.forWire w) state percept.obs percept.reward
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
    let fwd := (encodeAndRtuLatentCosted cfg m p.obs).val
    let expectedCore := (csluOr2Or3StepSnapshotCosted w cfg.csluCfg m.cslu m.or2 m.or3 p).val
    out.2.rtuState = fwd.nextRtuState ∧
    (∃ prev : PrevStep cfg,
      out.2.prevStep = some prev ∧
      prev.latent = fwd.zLatent ∧
      prev.action = out.1) ∧
    out.1 = expectedCore.1 ∧
    out.2.cslu = expectedCore.2.1 ∧
    out.2.or2 = expectedCore.2.2.1 ∧
    out.2.or3 = expectedCore.2.2.2 := by
  have hStep := step_csluOr2Or3_eq (AgentConfig.forWire w) m p.obs p.reward
    p.available p.signals
  have hSnap := csluOr2Or3StepSnapshotCosted_val w (AgentConfig.forWire w).csluCfg rfl
    m.cslu m.or2 m.or3 p
  dsimp only at hStep hSnap
  refine ⟨v2WireFactory_step_rtuState w m p,
    ⟨_, v2WireFactory_step_prevStep w m p, rfl, rfl⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [v2WireFactory_step_eq, v2WireStep_eq_step]; exact hStep.1.trans hSnap.1.symm
  · rw [v2WireFactory_step_eq, v2WireStep_eq_step]; exact hStep.2.1.trans hSnap.2.1.symm
  · rw [v2WireFactory_step_eq, v2WireStep_eq_step]
    exact Subtype.ext (hStep.2.2.1.trans hSnap.2.2.1.symm)
  · rw [v2WireFactory_step_eq, v2WireStep_eq_step]
    exact Subtype.ext (hStep.2.2.2.trans hSnap.2.2.2.symm)

private theorem wireFactoryArrivingTransition_eq_true_of (w : WireInterface)
    (m next : WireState w) (act : PolyAction w.iface) (p : PolyPercept w.iface)
    (hRtu : next.rtuState =
      (encodeAndRtuLatentCosted (AgentConfig.forWire w) m p.obs).val.nextRtuState)
    (prev : PrevStep (AgentConfig.forWire w))
    (hPrevEq : next.prevStep = some prev)
    (hLat : prev.latent =
      (encodeAndRtuLatentCosted (AgentConfig.forWire w) m p.obs).val.zLatent)
    (hAct : prev.action = act)
    (hCoreAct : act = (csluOr2Or3StepSnapshotCosted w (AgentConfig.forWire w).csluCfg
      m.cslu m.or2 m.or3 p).val.1)
    (hCoreCslu : next.cslu = (csluOr2Or3StepSnapshotCosted w (AgentConfig.forWire w).csluCfg
      m.cslu m.or2 m.or3 p).val.2.1)
    (hCoreOr2 : next.or2 = (csluOr2Or3StepSnapshotCosted w (AgentConfig.forWire w).csluCfg
      m.cslu m.or2 m.or3 p).val.2.2.1)
    (hCoreOr3 : next.or3 = (csluOr2Or3StepSnapshotCosted w (AgentConfig.forWire w).csluCfg
      m.cslu m.or2 m.or3 p).val.2.2.2) :
    wireFactoryArrivingTransition w m next act p = true := by
  unfold wireFactoryArrivingTransition
  dsimp only
  rw [hRtu, hPrevEq]
  dsimp only
  rw [hLat, hAct, hCoreAct, hCoreCslu, hCoreOr2, hCoreOr3]
  simp only [and_self, decide_true, beq_self_eq_true, Bool.true_and]

theorem wireFactoryObservedUpdates_v2_eq (w : WireInterface) {W : WorldInterface.World}
    (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (m : WireState w) (pair : W.Obs × Rat) :
    wireFactoryObservedUpdates w perceptOf v2WireFactory m pair =
      OneStream.Update.learn (.stream 0) ::
        List.replicate (AgentConfig.forWire w).planBudget .plan := by
  let p := perceptOf pair
  let cfg := AgentConfig.forWire w
  obtain ⟨hRtu, ⟨prev, hPrevEq, hLat, hAct⟩, hCoreAct, hCoreCslu, hCoreOr2, hCoreOr3⟩ :=
    wireFactoryObservedUpdates_v2_transition w m p
  have hSteps := v2WireFactory_step_stepsApplied w m p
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
    wireFactoryArrivingTransition_eq_true_of w m _ _ p hRtu prev hPrevEq hLat hAct
      hCoreAct hCoreCslu hCoreOr2 hCoreOr3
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
  rw [v2WireFactory_step_prevStep oneStreamWireInterface m p]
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
    bool_and_not_self, bool_and_not_self, uint64_sub_self, uint64_sub_self]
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
  obtain ⟨hRtu, ⟨prev, hPrevEq, hLat, hAct⟩, hCoreAct, hCoreCslu, hCoreOr2, hCoreOr3⟩ :=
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
      hRtu prev hPrevEq hLat hAct hCoreAct hCoreCslu hCoreOr2 hCoreOr3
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
    rw [v2WireFactory_step_stepsApplied, init_prevStep_none]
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
        v2WireFactory m (s, oneStreamWorld.reward s) := by
    have hInit : zeroWorkEnvelopeV2WireFactory.init = v2WireFactory.init := rfl
    have hStep : zeroWorkEnvelopeV2WireFactory.step = v2WireFactory.step := rfl
    unfold wireFactoryObservedUpdates
    rw [hInit, hStep]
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
      change (fakePlanDecrementV2WireFactory.step oneStreamWireInterface m p).2.prevStep.isSome =
        true
      simp only [fakePlanDecrementV2WireFactory, hSome, ↓reduceIte]
      exact v2_step_prevStep_isSome m p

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
  obtain ⟨hRtu, ⟨prev, hPrevEq, hLat, hAct⟩, hCoreAct, hCoreCslu, hCoreOr2, hCoreOr3⟩ :=
    wireFactoryObservedUpdates_v2_transition oneStreamWireInterface m p
  have hPopPos : 0 < out.2.planner.queries.populatedCount :=
    v2WireFactory_step_queries_populatedCount_pos oneStreamWireInterface m p
  have hPopNeZero : (out.2.planner.queries.populatedCount == 0) = false :=
    beq_false_of_ne (Nat.ne_of_gt hPopPos)
  have hStepsEq : out.2.planner.stepsApplied = m.planner.stepsApplied + 1 := by
    dsimp only [out]
    rw [v2WireFactory_step_stepsApplied, hMSome]
    rfl
  have hArrTrue : wireFactoryArrivingTransition oneStreamWireInterface m
      { out.2 with planner := { out.2.planner with
        totalBackups := m.planner.totalBackups - 1 } } out.1 p = true :=
    wireFactoryArrivingTransition_eq_true_of oneStreamWireInterface m _ _ p
      hRtu prev hPrevEq hLat hAct hCoreAct hCoreCslu hCoreOr2 hCoreOr3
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
    have hParam := v2ForWire_paramCount oneStreamWireInterface
    unfold v2StepUnitWorkBound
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
  latent := Vector.replicate cfg.latentDim Acorn.V2.LatentActionModel.zeroLatent
  action :=
    if h : 1 < cfg.maxActions.word.toNat then ⟨1, h⟩
    else ⟨0, cfg.maxActions.positive⟩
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
  rw [hPop, hSteps, bool_and_not_self, bool_and_not_self]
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

private theorem counterStub_step0_no_fabricated_learn_aux
    (m0 : WireState oneStreamWireInterface)
    (hPrev : m0.prevStep = none)
    (hPop : m0.planner.queries.populatedCount = 0)
    (hSteps : m0.planner.stepsApplied = 0) :
    learnCount
        ((oneStreamView counterStubV2WireFactory).stepUpdates oneStreamWorld.start
          m0 (neverStop 0)) = 0 := by
  exact counterStub_observed_learnCount_zero m0
    (oneStreamWorld.observe oneStreamWorld.start, oneStreamWorld.reward oneStreamWorld.start)
    (by rw [hPrev]; rfl) (by rw [hPrev]; rfl) (by rw [hPop]; rfl) hSteps

theorem counterStub_step0_no_fabricated_learn :
    learnCount
        ((oneStreamView counterStubV2WireFactory).stepUpdates oneStreamWorld.start
          (counterStubV2WireFactory.init oneStreamWireInterface 0) (neverStop 0)) = 0 :=
  counterStub_step0_no_fabricated_learn_aux
    (counterStubV2WireFactory.init oneStreamWireInterface 0)
    (by rw [counterStub_init]; exact init_prevStep_none)
    (by rw [counterStub_init]; exact init_queries_populatedCount_zero oneStreamWireInterface 0)
    (by rw [counterStub_init]; exact init_stepsApplied_zero oneStreamWireInterface 0)

private theorem counterStub_step_prevStep_isSome (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamWireInterface.iface) :
    (counterStubV2WireFactory.step oneStreamWireInterface m p).2.prevStep.isSome = true := by
  rfl

private theorem counterStub_step_prevStep_isNone (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamWireInterface.iface) :
    (counterStubV2WireFactory.step oneStreamWireInterface m p).2.prevStep.isNone = false := by
  rfl

private theorem counterStub_step_queries_populatedCount (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamWireInterface.iface) :
    (counterStubV2WireFactory.step oneStreamWireInterface m p).2.planner.queries.populatedCount =
      m.planner.queries.populatedCount := by
  rfl

private theorem counterStub_step_stepsApplied (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamWireInterface.iface) :
    (counterStubV2WireFactory.step oneStreamWireInterface m p).2.planner.stepsApplied =
      if m.prevStep.isSome then m.planner.stepsApplied + 1 else m.planner.stepsApplied := by
  rfl

private theorem oneStreamView_refutes_counterStub_aux
    (m0 : WireState oneStreamWireInterface)
    (out0 : PolyAction oneStreamPolyInterface × WireState oneStreamWireInterface)
    (hInit : counterStubV2WireFactory.init oneStreamWireInterface 0 = m0)
    (hStep0 : counterStubV2WireFactory.step oneStreamWireInterface m0
        (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
          oneStreamWorld.reward oneStreamWorld.start)) = out0)
    (hSome : out0.2.prevStep.isSome = true)
    (hNone : out0.2.prevStep.isNone = false)
    (hPop : out0.2.planner.queries.populatedCount = 0)
    (hSteps : out0.2.planner.stepsApplied = 0) :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView counterStubV2WireFactory) := by
  intro hMeets
  have hArr := (oneStream_meets.mp hMeets).1
  have hTakes1 := step1_reaches_of_agree_step0 counterStubV2WireFactory m0 out0 hInit hStep0
  let s1 := oneStreamWorld.step oneStreamWorld.start out0.1
  let pair1 : oneStreamWorld.Obs × Rat := (oneStreamWorld.observe s1, oneStreamWorld.reward s1)
  have hStream0 := (hArr neverStop 1 s1 out0.2 hTakes1).2 (.stream 1)
  have hM1PopDec : decide (0 < out0.2.planner.queries.populatedCount) = false := by
    rw [hPop]
    rfl
  have hMem : OneStream.Update.learn (.stream 1) ∈
      (oneStreamView counterStubV2WireFactory).stepUpdates s1 out0.2 (neverStop 1) :=
    counterStub_observed_mem_stream1 out0.2 pair1 hSome hNone hM1PopDec hSteps
  exact absurd (hStream0 hMem) (by decide)

theorem oneStreamView_refutes_counterStub :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView counterStubV2WireFactory) := by
  let m0 := v2WireFactory.init oneStreamWireInterface 0
  let p0 := oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
    oneStreamWorld.reward oneStreamWorld.start)
  let out0 := counterStubV2WireFactory.step oneStreamWireInterface m0 p0
  have hPop : out0.2.planner.queries.populatedCount = 0 := by
    dsimp only [out0]
    rw [counterStub_step_queries_populatedCount]
    exact init_queries_populatedCount_zero oneStreamWireInterface 0
  have hSteps : out0.2.planner.stepsApplied = 0 := by
    dsimp only [out0]
    rw [counterStub_step_stepsApplied, init_prevStep_none]
    exact init_stepsApplied_zero oneStreamWireInterface 0
  exact oneStreamView_refutes_counterStub_aux m0 out0
    (counterStub_init oneStreamWireInterface 0) rfl
    (counterStub_step_prevStep_isSome m0 p0) (counterStub_step_prevStep_isNone m0 p0) hPop hSteps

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
        cslu := m.cslu
        or2 := m.or2
        or3 := m.or3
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
    dsimp only [out1]
    rw [v2WireFactory_step_stepsApplied, hM1Prev]
    rfl
  let altAct : PolyAction oneStreamWireInterface.iface :=
    ⟨(prev0.action.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
  have hStep1 : stalePrevReplayV2WireFactory.step oneStreamWireInterface out0.2 p1 =
      (altAct, { out1.2 with
        cslu := out0.2.cslu
        or2 := out0.2.or2
        or3 := out0.2.or3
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
        cslu := out0.2.cslu
        or2 := out0.2.or2
        or3 := out0.2.or3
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
      bool_and_not_self, bool_and_not_self]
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
  have hPrev : ∃ prev0, out0.2.prevStep = some prev0 :=
    ⟨_, v2WireFactory_step_prevStep oneStreamWireInterface m0 p0⟩
  obtain ⟨prev0, hPrev0⟩ := hPrev
  have hSteps : out0.2.planner.stepsApplied = 0 := by
    dsimp only [out0]
    rw [v2WireFactory_step_stepsApplied, init_prevStep_none]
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
  | csluRtuAndPlanner
  deriving DecidableEq, Repr

structure V2CsluLearned (actCount : Nat) where
  sigmaR : Acorn.R2A2Cap.NonnegFinite32
  sparse : Acorn.R2A2Cap.SparseSnapshot
  cross : Acorn.Cslu.CrossExtraSnapshot
  wLin : Vector Acorn.DiagonalRtu.Finite32 (actCount * Acorn.R2A2Cap.r2a2CapObsDim)
  betaLin :
    Vector (Bounded32 Acorn.R2A2Cap.r2a2CapBetaLinRange) (actCount * Acorn.R2A2Cap.r2a2CapObsDim)
  vLin : Vector Acorn.R2A2Cap.NonnegFinite32 (actCount * Acorn.R2A2Cap.r2a2CapObsDim)
  wNl : Vector Acorn.DiagonalRtu.Finite32 (actCount * Acorn.R2A2Cap.r2a2CapBankSize)
  betaNl :
    Vector (Bounded32 Acorn.R2A2Cap.r2a2CapBetaNlRange) (actCount * Acorn.R2A2Cap.r2a2CapBankSize)
  vNl : Vector Acorn.R2A2Cap.NonnegFinite32 (actCount * Acorn.R2A2Cap.r2a2CapBankSize)
  wBias : Vector Acorn.DiagonalRtu.Finite32 actCount
  betaBias : Vector (Bounded32 Acorn.R2A2Cap.r2a2CapBetaBiasRange) actCount
  vBias : Vector Acorn.R2A2Cap.NonnegFinite32 actCount
  wMem : Vector Acorn.DiagonalRtu.Finite32 (actCount * Acorn.Cslu.csluMemUnits)
  betaMem :
    Vector (Bounded32 Acorn.R2A2Cap.r2a2CapBetaLinRange) (actCount * Acorn.Cslu.csluMemUnits)
  vMem : Vector Acorn.R2A2Cap.NonnegFinite32 (actCount * Acorn.Cslu.csluMemUnits)
  fMean : Vector Acorn.DiagonalRtu.Finite32 Acorn.R2A2Cap.r2a2CapBankSize
  fVar : Vector Acorn.DiagonalRtu.Finite32 Acorn.R2A2Cap.r2a2CapBankSize
  rankUtil : Vector Acorn.DiagonalRtu.Finite32 Acorn.R2A2Cap.r2a2CapBankSize
  memParams : Acorn.Cslu.RecParamsSnapshot
  hCur : Vector Acorn.DiagonalRtu.Finite32 Acorn.Cslu.csluMemUnits
  hPrev : Vector Acorn.DiagonalRtu.Finite32 Acorn.Cslu.csluMemUnits
  hMean : Vector Acorn.DiagonalRtu.Finite32 Acorn.Cslu.csluMemUnits
  hVar : Vector Acorn.R2A2Cap.NonnegFinite32 Acorn.Cslu.csluMemUnits
  recUtil : Vector Acorn.R2A2Cap.NonnegFinite32 Acorn.Cslu.csluMemUnits
  vBg : Vector Acorn.R2A2Cap.NonnegFinite32 Acorn.Cslu.csluMemUnits
  vBv : Vector Acorn.R2A2Cap.NonnegFinite32 Acorn.Cslu.csluMemUnits
  vWg : Vector Acorn.R2A2Cap.NonnegFinite32 Acorn.Cslu.csluMemSlots
  vWv : Vector Acorn.R2A2Cap.NonnegFinite32 Acorn.Cslu.csluMemSlots
  inIdx : Vector (Fin Acorn.Cslu.csluObsIdxCap) Acorn.Cslu.csluMemSlots
  slotUtil : Vector Acorn.R2A2Cap.NonnegFinite32 Acorn.Cslu.csluMemSlots
  recResetCnt : Vector UInt32 Acorn.Cslu.csluMemUnits
  prop : Acorn.Cslu.ProposerSnapshot actCount

structure V2CsluCredit (actCount : Nat) where
  hLin : Vector Acorn.DiagonalRtu.Finite32 (actCount * Acorn.R2A2Cap.r2a2CapObsDim)
  hNl : Vector Acorn.DiagonalRtu.Finite32 (actCount * Acorn.R2A2Cap.r2a2CapBankSize)
  hBias : Vector Acorn.DiagonalRtu.Finite32 actCount
  hMem : Vector Acorn.DiagonalRtu.Finite32 (actCount * Acorn.Cslu.csluMemUnits)
  eBg : Vector Acorn.DiagonalRtu.Finite32 Acorn.Cslu.csluMemUnits
  eBv : Vector Acorn.DiagonalRtu.Finite32 Acorn.Cslu.csluMemUnits
  eWg : Vector Acorn.DiagonalRtu.Finite32 Acorn.Cslu.csluMemSlots
  eWv : Vector Acorn.DiagonalRtu.Finite32 Acorn.Cslu.csluMemSlots

structure V2CsluAuxiliary where
  baseSeed : UInt64
  actRng : Acorn.CompactTrunk.NonZeroXoshiro
  stepCount : Fin Acorn.Cslu.csluStepCountCap
  gtAccrualP0 : Acorn.DiagonalRtu.Finite32
  gtAccrualP1 : Acorn.DiagonalRtu.Finite32
  unitAge : Vector (Fin Acorn.R2A2Cap.r2a2CapMaturityCap) Acorn.R2A2Cap.r2a2CapBankSize
  recAge : Vector (Fin Acorn.Cslu.csluRecAgeCap) Acorn.Cslu.csluMemUnits
  slotAge : Vector (Fin Acorn.Cslu.csluSlotAgeCap) Acorn.Cslu.csluMemSlots

def projectCsluLearned {w : WireInterface} (s : Acorn.Cslu.CsluSnapshot w) :
    V2CsluLearned w.iface.maxActions.word.toNat where
  sigmaR := s.coreMeta.2.2.2.2.2
  sparse := s.sparse
  cross := s.cross
  wLin := s.head.wLin
  betaLin := s.head.betaLin
  vLin := s.head.vLin
  wNl := s.head.wNl
  betaNl := s.head.betaNl
  vNl := s.head.vNl
  wBias := s.head.wBias
  betaBias := s.head.betaBias
  vBias := s.head.vBias
  wMem := s.memHead.1
  betaMem := s.memHead.2.1
  vMem := s.memHead.2.2.2
  fMean := s.stats.fMean
  fVar := s.stats.fVar
  rankUtil := s.stats.rankUtil
  memParams := s.mem.1.1
  hCur := s.mem.2.1.1.1
  hPrev := s.mem.2.1.1.2.1
  hMean := s.mem.2.1.1.2.2
  hVar := s.mem.2.1.2.1
  recUtil := s.mem.2.1.2.2.1
  vBg := s.mem.1.2.2.1
  vBv := s.mem.1.2.2.2.1
  vWg := s.mem.1.2.2.2.2.1
  vWv := s.mem.1.2.2.2.2.2
  inIdx := s.mem.2.2.1
  slotUtil := s.mem.2.2.2.1
  recResetCnt := s.mem.2.2.2.2.2
  prop := s.prop

def projectCsluCredit {w : WireInterface} (s : Acorn.Cslu.CsluSnapshot w) :
    V2CsluCredit w.iface.maxActions.word.toNat where
  hLin := s.head.hLin
  hNl := s.head.hNl
  hBias := s.head.hBias
  hMem := s.memHead.2.2.1
  eBg := s.mem.1.2.1.1
  eBv := s.mem.1.2.1.2.1
  eWg := s.mem.1.2.1.2.2.1
  eWv := s.mem.1.2.1.2.2.2

def projectCsluAuxiliary {w : WireInterface} (s : Acorn.Cslu.CsluSnapshot w) :
    V2CsluAuxiliary where
  baseSeed := s.coreMeta.1
  actRng := s.coreMeta.2.1
  stepCount := s.coreMeta.2.2.1
  gtAccrualP0 := s.coreMeta.2.2.2.1
  gtAccrualP1 := s.coreMeta.2.2.2.2.1
  unitAge := s.stats.unitAge
  recAge := s.mem.2.1.2.2.2
  slotAge := s.mem.2.2.2.2.1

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

structure V2Or2Learned where
  baseE0 : Binary64
  hasBaseE0 : Bool
  baseB0 : Array Binary32
  baseBs : Array Binary32
  chan : Acorn.Or2.Or2ChanBank
  pairs : Array Acorn.Or2.Or2PairSlot
  prCellTag : Array UInt32
  prCellGen : Array UInt32
  prCellLru : Array UInt64
  prCellMu : Array Binary32
  admittedPairs : Array UInt16
  allocKey : Array UInt64
  allocOcc : Array Bool
  allocLru : Array UInt64
  wAlloc : Array Binary32
  betaAlloc : Array Binary32
  vAlloc : Array Binary32

def projectOr2Learned (s : Acorn.Or2.Or2State) : V2Or2Learned where
  baseE0 := s.base.baseE0
  hasBaseE0 := s.base.hasBaseE0
  baseB0 := s.base.baseB0
  baseBs := s.base.baseBs
  chan := s.chan
  pairs := s.pair.pairs
  prCellTag := s.pair.prCellTag
  prCellGen := s.pair.prCellGen
  prCellLru := s.pair.prCellLru
  prCellMu := s.pair.prCellMu
  admittedPairs := s.pair.admittedPairs
  allocKey := s.alloc.allocKey
  allocOcc := s.alloc.allocOcc
  allocLru := s.alloc.allocLru
  wAlloc := s.alloc.wAlloc
  betaAlloc := s.alloc.betaAlloc
  vAlloc := s.alloc.vAlloc

structure V2Or3Learned where
  ctrl : Array Acorn.Or3.Or3CtrlChan
  evtO : Array Binary64
  evtE : Array Binary64
  evtGen : Array UInt32
  trTag : Array UInt32
  trGen : Array UInt32
  trPred : Array UInt64
  trLru : Array UInt64
  naTag : Array UInt32
  naGen : Array UInt32
  naPred : Array UInt64
  naLru : Array UInt64
  ctrlChans : Array UInt16
  activeSetHash : UInt64
  everOverflowed : Bool
  autChg : Array UInt16
  autPTries : Array UInt16
  autQRev : Array UInt16
  autRTries : Array UInt16
  autAdm : Array UInt8
  autGen : Array UInt32
  graphGen : UInt32
  confirmedCtrlEvents : UInt64
  compositeControllable : Bool
  graphDetHit : Binary32
  graphDetSeen : UInt64
  nodeKey : Array UInt64
  nodeGen : Array UInt32
  nodeLru : Array UInt64
  nodeVExp : Array Binary32
  nodeRVar : Array Binary32
  nodeInQ : Array UInt8
  nodeInHead : Array UInt8
  inEdges : Array Acorn.Or3.Or3InEdge
  edges : Acorn.Or3.Or3GraphEdges

structure V2Or3Credit where
  fifoQ : Array UInt16
  fifoHead : UInt32
  fifoTail : UInt32
  fifoCount : UInt32

structure V2Or3Pending where
  prevPolicyPi : Array Binary64
  hasPrevNode : Bool
  prevNode : UInt16
  prevNodeGen : UInt32
  prevActPlan : UInt32
  prevScalBuf : Array Binary32

structure V2Or3Auxiliary where
  stepIdx : UInt64
  diagNodeEvictions : UInt64
  diagGraphResets : UInt64
  diagPlanBackups : UInt64

def projectOr3Learned (s : Acorn.Or3.Or3State) : V2Or3Learned where
  ctrl := s.disc.ctrl
  evtO := s.disc.evtO
  evtE := s.disc.evtE
  evtGen := s.disc.evtGen
  trTag := s.disc.trTag
  trGen := s.disc.trGen
  trPred := s.disc.trPred
  trLru := s.disc.trLru
  naTag := s.disc.naTag
  naGen := s.disc.naGen
  naPred := s.disc.naPred
  naLru := s.disc.naLru
  ctrlChans := s.disc.ctrlChans
  activeSetHash := s.disc.activeSetHash
  everOverflowed := s.disc.everOverflowed
  autChg := s.disc.autChg
  autPTries := s.disc.autPTries
  autQRev := s.disc.autQRev
  autRTries := s.disc.autRTries
  autAdm := s.disc.autAdm
  autGen := s.disc.autGen
  graphGen := s.nodes.graphGen
  confirmedCtrlEvents := s.nodes.confirmedCtrlEvents
  compositeControllable := s.nodes.compositeControllable
  graphDetHit := s.nodes.graphDetHit
  graphDetSeen := s.nodes.graphDetSeen
  nodeKey := s.nodes.nodeKey
  nodeGen := s.nodes.nodeGen
  nodeLru := s.nodes.nodeLru
  nodeVExp := s.nodes.nodeVExp
  nodeRVar := s.nodes.nodeRVar
  nodeInQ := s.nodes.nodeInQ
  nodeInHead := s.nodes.nodeInHead
  inEdges := s.nodes.inEdges
  edges := s.edges

def projectOr3Credit (s : Acorn.Or3.Or3State) : V2Or3Credit where
  fifoQ := s.fifo.fifoQ
  fifoHead := s.fifo.fifoHead
  fifoTail := s.fifo.fifoTail
  fifoCount := s.fifo.fifoCount

def projectOr3Pending (s : Acorn.Or3.Or3State) : V2Or3Pending where
  prevPolicyPi := s.disc.prevPolicyPi
  hasPrevNode := s.fifo.hasPrevNode
  prevNode := s.fifo.prevNode
  prevNodeGen := s.fifo.prevNodeGen
  prevActPlan := s.fifo.prevActPlan
  prevScalBuf := s.fifo.prevScalBuf

def projectOr3Auxiliary (s : Acorn.Or3.Or3State) : V2Or3Auxiliary where
  stepIdx := s.fifo.stepIdx
  diagNodeEvictions := s.nodes.diagNodeEvictions
  diagGraphResets := s.nodes.diagGraphResets
  diagPlanBackups := s.nodes.diagPlanBackups

structure V2Learned (cfg : AgentConfig) where
  cslu : V2CsluLearned cfg.wire.iface.maxActions.word.toNat
  or2 : V2Or2Learned
  or3 : V2Or3Learned
  rtuParams : Acorn.DiagonalRtu.Params cfg.rtuUnits cfg.obsDim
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
  cslu : V2CsluCredit cfg.wire.iface.maxActions.word.toNat
  or2HAlloc : Array Binary32
  or3 : V2Or3Credit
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
  cslu : V2CsluAuxiliary
  or2StepIdx : UInt64
  or2PairCursor : UInt64
  or2PairSeed : UInt64
  or2DiagAllocEvictions : UInt64
  or3 : V2Or3Auxiliary
  rtuState : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim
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

private theorem csluSnapshot_eq_of_parts {w : WireInterface}
    {s₁ s₂ : Acorn.Cslu.CsluSnapshot w}
    (hL : projectCsluLearned s₁ = projectCsluLearned s₂)
    (hC : projectCsluCredit s₁ = projectCsluCredit s₂)
    (hP : s₁.prev = s₂.prev)
    (hA : projectCsluAuxiliary s₁ = projectCsluAuxiliary s₂) : s₁ = s₂ := by
  rcases s₁ with ⟨⟨bs1, rng1, sc1, gt0_1, gt1_1, sig1⟩, sp1, cr1, hd1,
    ⟨wm1, bm1, hm1, vm1⟩, ⟨fm1, fv1, ru1, ua1⟩,
    ⟨⟨mp1, ⟨⟨ebg1, ebv1, ewg1, ewv1⟩, ⟨vbg1, vbv1, vwg1, vwv1⟩⟩⟩,
      ⟨⟨⟨hc1, hp1, hm_1⟩, ⟨hv1, rcu1, ra1⟩⟩, ⟨ii1, su1, sa1, rrc1⟩⟩⟩, prop1, pr1⟩
  rcases s₂ with ⟨⟨bs2, rng2, sc2, gt0_2, gt1_2, sig2⟩, sp2, cr2, hd2,
    ⟨wm2, bm2, hm2, vm2⟩, ⟨fm2, fv2, ru2, ua2⟩,
    ⟨⟨mp2, ⟨⟨ebg2, ebv2, ewg2, ewv2⟩, ⟨vbg2, vbv2, vwg2, vwv2⟩⟩⟩,
      ⟨⟨⟨hc2, hp2, hm_2⟩, ⟨hv2, rcu2, ra2⟩⟩, ⟨ii2, su2, sa2, rrc2⟩⟩⟩, prop2, pr2⟩
  rcases hd1 with ⟨wl1, bl1, hl1, vl1, wn1, bn1, hn1, vn1, wb1, bb1, hb1, vb1⟩
  rcases hd2 with ⟨wl2, bl2, hl2, vl2, wn2, bn2, hn2, vn2, wb2, bb2, hb2, vb2⟩
  simp only [projectCsluLearned, projectCsluCredit, projectCsluAuxiliary,
    V2CsluLearned.mk.injEq, V2CsluCredit.mk.injEq, V2CsluAuxiliary.mk.injEq] at hL hC hP hA
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hL
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hC
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hA
  subst hP
  rfl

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

private theorem or2State_eq_of_parts {s₁ s₂ : Acorn.Or2.Or2State}
    (hL : projectOr2Learned s₁ = projectOr2Learned s₂)
    (hH : s₁.alloc.hAlloc = s₂.alloc.hAlloc)
    (hP : s₁.prev = s₂.prev)
    (hStep : s₁.base.stepIdx = s₂.base.stepIdx)
    (hCur : s₁.pair.pairCursor = s₂.pair.pairCursor)
    (hSeed : s₁.pair.pairSeed = s₂.pair.pairSeed)
    (hEv : s₁.alloc.diagAllocEvictions = s₂.alloc.diagAllocEvictions) : s₁ = s₂ := by
  rcases s₁ with ⟨⟨si1, be1, hb1, b01, bs1⟩, ch1, ⟨ps1, pt1, pg1, pl1, pm1, pc1, pss1, ap1⟩,
    ⟨ak1, ao1, al1, wa1, ba1, ha1, va1, de1⟩, pr1⟩
  rcases s₂ with ⟨⟨si2, be2, hb2, b02, bs2⟩, ch2, ⟨ps2, pt2, pg2, pl2, pm2, pc2, pss2, ap2⟩,
    ⟨ak2, ao2, al2, wa2, ba2, ha2, va2, de2⟩, pr2⟩
  simp only [projectOr2Learned, V2Or2Learned.mk.injEq] at hL hH hP hStep hCur hSeed hEv
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩ := hL
  subst hH hP hStep hCur hSeed hEv
  rfl

private theorem or3State_eq_of_parts {s₁ s₂ : Acorn.Or3.Or3State}
    (hL : projectOr3Learned s₁ = projectOr3Learned s₂)
    (hC : projectOr3Credit s₁ = projectOr3Credit s₂)
    (hP : projectOr3Pending s₁ = projectOr3Pending s₂)
    (hA : projectOr3Auxiliary s₁ = projectOr3Auxiliary s₂) : s₁ = s₂ := by
  rcases s₁ with
    ⟨⟨ct1, eo1, ee1, eg1, pp1, tt1, tg1, tp1, tl1, nt1, ng1, np1, nl1, cc1, ah1,
      ov1, ac1, ap1, aq1, ar1, aa1, ag1⟩,
     ⟨gg1, ce1, co1, dh1, ds1, de1, dr1, db1, nk1, ngen1, nlru1, nv1, nr1, niq1, nih1, ie1⟩,
     ed1,
     ⟨si1, fq1, fh1, ft1, fc1, hpn1, pn1, png1, pap1, psb1⟩⟩
  rcases s₂ with
    ⟨⟨ct2, eo2, ee2, eg2, pp2, tt2, tg2, tp2, tl2, nt2, ng2, np2, nl2, cc2, ah2,
      ov2, ac2, ap2, aq2, ar2, aa2, ag2⟩,
     ⟨gg2, ce2, co2, dh2, ds2, de2, dr2, db2, nk2, ngen2, nlru2, nv2, nr2, niq2, nih2, ie2⟩,
     ed2,
     ⟨si2, fq2, fh2, ft2, fc2, hpn2, pn2, png2, pap2, psb2⟩⟩
  cases hL; cases hC; cases hP; cases hA
  rfl

def v2PolyAgent (w : WireInterface) (seed : UInt64) : PolyAgent w.iface :=
  wireFactoryToPolyAgent v2WireFactory w seed (v2WireFactory_legal w)

def v2MemoryPartition (w : WireInterface) : MemoryPartition (WireState w) where
  Learned := V2Learned (AgentConfig.forWire w)
  Credit := V2Credit (AgentConfig.forWire w)
  Pending :=
    Option (PrevStep (AgentConfig.forWire w)) ×
      (Option (Acorn.Cslu.CsluPrevSnapshot w.iface.maxActions.word.toNat) ×
        (Acorn.Or2.Or2PrevCache × V2Or3Pending))
  Auxiliary := V2Auxiliary (AgentConfig.forWire w)
  learned s :=
    { cslu := projectCsluLearned s.cslu
      or2 := projectOr2Learned s.or2.val
      or3 := projectOr3Learned s.or3.val
      rtuParams := s.rtuParams
      transitions := s.planner.transitions
      smdpOptions := s.planner.smdpOptions.map fun m =>
        m.slices.map projectSmdpOptionSliceLearned
      gvfs := s.planner.gvfs.map projectGvfHeadLearned
      stateValue := s.planner.stateValue
      actionValues := s.planner.actionValues
      optionValues := s.planner.optionValues }
  credit s :=
    { cslu := projectCsluCredit s.cslu
      or2HAlloc := s.or2.val.alloc.hAlloc
      or3 := projectOr3Credit s.or3.val
      smdpOptionTraces := s.planner.smdpOptions.map fun m =>
        m.slices.map projectSmdpOptionSliceCredit
      gvfTraces := s.planner.gvfs.map fun h => h.trace
      stateValueTrace := s.planner.stateValueTrace
      actionValueTraces := s.planner.actionValueTraces }
  pending s := (s.prevStep, (s.cslu.prev, (s.or2.val.prev, projectOr3Pending s.or3.val)))
  auxiliary s :=
    { cslu := projectCsluAuxiliary s.cslu
      or2StepIdx := s.or2.val.base.stepIdx
      or2PairCursor := s.or2.val.pair.pairCursor
      or2PairSeed := s.or2.val.pair.pairSeed
      or2DiagAllocEvictions := s.or2.val.alloc.diagAllocEvictions
      or3 := projectOr3Auxiliary s.or3.val
      rtuState := s.rtuState
      smdpOptionAux := s.planner.smdpOptions.map projectSmdpOptionAux
      optionsGammaAligned := fun opt => by
        rw [AcornVerif.V2.AgentV2SensitivityFloat.vec_get_map]
        exact s.planner.optionsGammaAligned opt
      gvfPredictions := s.planner.gvfs.map fun h => h.prediction
      queries := s.planner.queries
      track := s.planner.track
      trackValid := s.planner.trackValid
      stepsApplied := s.planner.stepsApplied
      totalBackups := s.planner.totalBackups }
  sealed m₁ m₂ hL hC hP hA := by
    rcases m₁ with ⟨c1, ⟨o2_1, hw2_1⟩, ⟨o3_1, hw3_1⟩, rp1, rs1, pl1, pr1⟩
    rcases m₂ with ⟨c2, ⟨o2_2, hw2_2⟩, ⟨o3_2, hw3_2⟩, rp2, rs2, pl2, pr2⟩
    rcases pl1 with ⟨t1, o1, og1, g1, q1, sv1, svt1, av1, avt1, ov1, tk1, tkv1, sa1, tb1⟩
    rcases pl2 with ⟨t2, o2, og2, g2, q2, sv2, svt2, av2, avt2, ov2, tk2, tkv2, sa2, tb2⟩
    simp only [V2Learned.mk.injEq, V2Credit.mk.injEq, V2Auxiliary.mk.injEq] at hL hC hP hA
    obtain ⟨hCL, hO2L, hO3L, rfl, rfl, hOpL, hGvL, rfl, rfl, rfl⟩ := hL
    obtain ⟨hCC, hO2H, hO3C, hOpC, hGvC, rfl, rfl⟩ := hC
    have hP' := Prod.mk.inj hP
    have hP'' := Prod.mk.inj hP'.2
    have hP''' := Prod.mk.inj hP''.2
    obtain ⟨hCA, hO2S, hO2C, hO2Sd, hO2Ev, hO3A, rfl, hOpA, hGvA, rfl, rfl, rfl, rfl⟩ := hA
    have hCslu := csluSnapshot_eq_of_parts hCL hCC hP''.1 hCA
    have hOr2 := or2State_eq_of_parts hO2L hO2H hP'''.1 hO2S hO2C hO2Sd hO2Ev
    have hOr3 := or3State_eq_of_parts hO3L hO3C hP'''.2 hO3A
    have hOp := smdpOptions_eq_of_parts hOpL hOpC hOpA
    have hGv := gvfs_eq_of_parts hGvL hGvC hGvA
    have hP1 : pr1 = pr2 := hP'.1
    subst hCslu hOr2 hOr3 hOp hGv hP1
    rfl

def v2DeclaredPartition (w : WireInterface) : OneStream.DeclaredPartition (WireState w) where
  Learned := V2Learned (AgentConfig.forWire w)
  Auxiliary :=
    V2Credit (AgentConfig.forWire w) ×
      (v2MemoryPartition w).Pending ×
      V2Auxiliary (AgentConfig.forWire w)
  learned s := (v2MemoryPartition w).learned s
  auxiliary s :=
    ((v2MemoryPartition w).credit s, (v2MemoryPartition w).pending s,
      (v2MemoryPartition w).auxiliary s)
  sealed m₁ m₂ hL hA := by
    have hPair := Prod.mk.inj hA
    have hPair2 := Prod.mk.inj hPair.2
    exact (v2MemoryPartition w).sealed m₁ m₂ hL hPair.1 hPair2.1 hPair2.2

def v2CsluLearnedToCslu {actCount : Nat} (l : V2CsluLearned actCount) :
    AcornVerif.CsluOnceOnly.CsluLearned where
  sigmaR := l.sigmaR.value
  sparse := Acorn.R2A2Cap.sparseToParams l.sparse
  cross := Acorn.Cslu.crossToState l.cross
  wLin := Acorn.R2A2Cap.mapVectorToArray Acorn.DiagonalRtu.Finite32.value l.wLin
  betaLin := Acorn.R2A2Cap.mapVectorToArray Bounded32.value l.betaLin
  vLin := Acorn.R2A2Cap.mapVectorToArray Acorn.R2A2Cap.NonnegFinite32.value l.vLin
  wNl := Acorn.R2A2Cap.mapVectorToArray Acorn.DiagonalRtu.Finite32.value l.wNl
  betaNl := Acorn.R2A2Cap.mapVectorToArray Bounded32.value l.betaNl
  vNl := Acorn.R2A2Cap.mapVectorToArray Acorn.R2A2Cap.NonnegFinite32.value l.vNl
  wBias := Acorn.R2A2Cap.mapVectorToArray Acorn.DiagonalRtu.Finite32.value l.wBias
  betaBias := Acorn.R2A2Cap.mapVectorToArray Bounded32.value l.betaBias
  vBias := Acorn.R2A2Cap.mapVectorToArray Acorn.R2A2Cap.NonnegFinite32.value l.vBias
  wMem := Acorn.R2A2Cap.mapVectorToArray Acorn.DiagonalRtu.Finite32.value l.wMem
  betaMem := Acorn.R2A2Cap.mapVectorToArray Bounded32.value l.betaMem
  vMem := Acorn.R2A2Cap.mapVectorToArray Acorn.R2A2Cap.NonnegFinite32.value l.vMem
  fMean := Acorn.R2A2Cap.mapVectorToArray Acorn.DiagonalRtu.Finite32.value l.fMean
  fVar := Acorn.R2A2Cap.mapVectorToArray Acorn.DiagonalRtu.Finite32.value l.fVar
  rankUtil := Acorn.R2A2Cap.mapVectorToArray Acorn.DiagonalRtu.Finite32.value l.rankUtil
  memParams := Acorn.Cslu.recParamsToState l.memParams
  hCur := Acorn.R2A2Cap.mapVectorToArray Acorn.DiagonalRtu.Finite32.value l.hCur
  hPrev := Acorn.R2A2Cap.mapVectorToArray Acorn.DiagonalRtu.Finite32.value l.hPrev
  hMean := Acorn.R2A2Cap.mapVectorToArray Acorn.DiagonalRtu.Finite32.value l.hMean
  hVar := Acorn.R2A2Cap.mapVectorToArray Acorn.R2A2Cap.NonnegFinite32.value l.hVar
  recUtil := Acorn.R2A2Cap.mapVectorToArray Acorn.R2A2Cap.NonnegFinite32.value l.recUtil
  vBg := Acorn.R2A2Cap.mapVectorToArray Acorn.R2A2Cap.NonnegFinite32.value l.vBg
  vBv := Acorn.R2A2Cap.mapVectorToArray Acorn.R2A2Cap.NonnegFinite32.value l.vBv
  vWg := Acorn.R2A2Cap.mapVectorToArray Acorn.R2A2Cap.NonnegFinite32.value l.vWg
  vWv := Acorn.R2A2Cap.mapVectorToArray Acorn.R2A2Cap.NonnegFinite32.value l.vWv
  inIdx := Acorn.R2A2Cap.mapVectorToArray Fin.val l.inIdx
  slotUtil := Acorn.R2A2Cap.mapVectorToArray Acorn.R2A2Cap.NonnegFinite32.value l.slotUtil
  recResetCnt := l.recResetCnt.toArray
  prop := Acorn.Cslu.propToState l.prop

def v2CsluAuxToCslu (w : WireInterface) (a : V2CsluAuxiliary) :
    AcornVerif.CsluOnceOnly.CsluAuxiliary where
  cfg := Acorn.Cslu.Config.forWire w
  baseSeed := a.baseSeed
  actRng := a.actRng.val
  stepCount := a.stepCount.val
  gtAccrualP0 := a.gtAccrualP0.value
  gtAccrualP1 := a.gtAccrualP1.value
  unitAge := Acorn.R2A2Cap.mapVectorToArray Fin.val a.unitAge
  recAge := Acorn.R2A2Cap.mapVectorToArray Fin.val a.recAge
  slotAge := Acorn.R2A2Cap.mapVectorToArray Fin.val a.slotAge

def v2NextLatent (cfg : AgentConfig)
    (rtuParams : Acorn.DiagonalRtu.Params cfg.rtuUnits cfg.obsDim)
    (rtuState : Acorn.DiagonalRtu.LinearState cfg.rtuUnits cfg.obsDim)
    (obs : StructuredObs cfg.wire.iface.maxTokens cfg.wire.iface.maxScalars) :
    Acorn.V2.LatentActionModel.LatentVec cfg.latentDim :=
  let rtuOut := (Acorn.DiagonalRtu.linearStepCosted .tanh rtuParams rtuState
    (unitScalarVecToBinary32 (encodeObs cfg obs))).val.1
  Vector.ofFn fun i : Fin cfg.latentDim =>
    Bounded32.project Acorn.Poly.unitSigned
      (if h : i.val < cfg.rtuUnits then
        rtuOut.out1.get ⟨i.val, h⟩
      else
        rtuOut.out2.get ⟨i.val - cfg.rtuUnits, by
          have hLt := i.isLt
          unfold AgentConfig.latentDim AgentConfig.rtuFeatureDim at hLt
          omega⟩)

def v2Or2DummyState (l : V2Or2Learned) (stepIdx pairCursor pairSeed diagAllocEvictions : UInt64) :
    Acorn.Or2.Or2State where
  base :=
    { stepIdx := stepIdx
      baseE0 := l.baseE0
      hasBaseE0 := l.hasBaseE0
      baseB0 := l.baseB0
      baseBs := l.baseBs }
  chan := l.chan
  pair :=
    { pairs := l.pairs
      prCellTag := l.prCellTag
      prCellGen := l.prCellGen
      prCellLru := l.prCellLru
      prCellMu := l.prCellMu
      pairCursor := pairCursor
      pairSeed := pairSeed
      admittedPairs := l.admittedPairs }
  alloc :=
    { allocKey := l.allocKey
      allocOcc := l.allocOcc
      allocLru := l.allocLru
      wAlloc := l.wAlloc
      betaAlloc := l.betaAlloc
      hAlloc := #[]
      vAlloc := l.vAlloc
      diagAllocEvictions := diagAllocEvictions }
  prev := { prevFeats := #[], prevToks := #[], prevScal := #[] }

def v2Or3DummyNodes (l : V2Or3Learned) : Acorn.Or3.Or3GraphNodes where
  graphGen := l.graphGen
  confirmedCtrlEvents := l.confirmedCtrlEvents
  compositeControllable := l.compositeControllable
  graphDetHit := l.graphDetHit
  graphDetSeen := l.graphDetSeen
  diagNodeEvictions := 0
  diagGraphResets := 0
  diagPlanBackups := 0
  nodeKey := l.nodeKey
  nodeGen := l.nodeGen
  nodeLru := l.nodeLru
  nodeVExp := l.nodeVExp
  nodeRVar := l.nodeRVar
  nodeInQ := l.nodeInQ
  nodeInHead := l.nodeInHead
  inEdges := l.inEdges

def v2NextPending (w : WireInterface)
    (preL postL : V2Learned (AgentConfig.forWire w))
    (aux : V2Auxiliary (AgentConfig.forWire w))
    (p : PolyPercept w.iface) (act : PolyAction w.iface) :
    Option (PrevStep (AgentConfig.forWire w)) ×
      (Option (Acorn.Cslu.CsluPrevSnapshot w.iface.maxActions.word.toNat) ×
        (Acorn.Or2.Or2PrevCache × V2Or3Pending)) :=
  let cfg := AgentConfig.forWire w
  let z := v2NextLatent cfg preL.rtuParams aux.rtuState p.obs
  let nextV2Prev : Option (PrevStep cfg) :=
    some ⟨z, act, v2OptionTargetProbs cfg p.available act⟩
  let preCslu := v2CsluLearnedToCslu preL.cslu
  let postCslu := v2CsluLearnedToCslu postL.cslu
  let auxCslu := v2CsluAuxToCslu w aux.cslu
  let dummyCslu := AcornVerif.CsluOnceOnly.csluDummyState w preCslu auxCslu
  let fwd := (Acorn.Or3.csluForwardStageCosted w dummyCslu p.obs).val
  let dummyOr2 := v2Or2DummyState preL.or2 aux.or2StepIdx aux.or2PairCursor aux.or2PairSeed
    aux.or2DiagAllocEvictions
  let or2Pre := (Acorn.Or2.or2PreLearnCosted (Acorn.Or2.Or2Config.forWire w) dummyOr2 p.obs).val
  let qMf := (Acorn.Or2.addAllocQCosted (Acorn.Or2.Or2Config.forWire w) or2Pre.1
    or2Pre.2.curFeats fwd.qBase).val
  let halfB := auxCslu.cfg.baseCfg.bankSize / 2
  let rep0? := AcornVerif.CsluOnceOnly.findChangedU32
    preCslu.cross.bankResetCnt postCslu.cross.bankResetCnt 0 halfB
  let rep1? := AcornVerif.CsluOnceOnly.findChangedU32
    preCslu.cross.bankResetCnt postCslu.cross.bankResetCnt
    halfB (auxCslu.cfg.baseCfg.bankSize - halfB)
  let (f1, p1, q1) := match rep0? with
    | none => (fwd.feats, fwd.pPre, fwd.qPre)
    | some u =>
      (Acorn.R2A2Cap.setB32 fwd.feats u .zero,
       Acorn.R2A2Cap.setB32 fwd.pPre u .zero,
       Acorn.R2A2Cap.setB32 fwd.qPre u .zero)
  let (f2, p2, q2) := match rep1? with
    | none => (f1, p1, q1)
    | some u =>
      (Acorn.R2A2Cap.setB32 f1 u .zero,
       Acorn.R2A2Cap.setB32 p1 u .zero,
       Acorn.R2A2Cap.setB32 q1 u .zero)
  let nextCsluPrev : Option (Acorn.Cslu.CsluPrevSnapshot w.iface.maxActions.word.toNat) :=
    (some
      { base :=
          { obs := fwd.obs, feats := f2, pPre := p2, qPre := q2,
            action := act, qVal := Acorn.R2A2Cap.getB32 qMf act.val }
        prevH := postCslu.hCur }).bind Acorn.Cslu.csluPrevOfRecord?
  let nextOr2Prev : Acorn.Or2.Or2PrevCache :=
    { prevFeats := or2Pre.2.curFeats, prevToks := or2Pre.2.curToks, prevScal := or2Pre.2.curScal }
  let or3Cfg := Acorn.Or3.Or3Config.forWire w
  let postNodes := v2Or3DummyNodes postL.or3
  let planActive := !postL.or3.ctrlChans.isEmpty
  let zKey := (Acorn.Or3.computeStateKeyCosted or2Pre.1.chan.chans postL.or3.ctrl
    or2Pre.2.curPresent or2Pre.2.curSlotVal postL.or3.ctrlChans postL.or3.activeSetHash).val
  let sets := max 1 or3Cfg.nSets
  let setBase := ((zKey &&& (sets - 1).toUInt64).toNat % sets) * Acorn.Or3.nWays
  let curNode :=
    if planActive then
      (setBase + (Acorn.Or3.scanNodeWays postNodes setBase zKey).hitWay).toUInt16
    else 0
  let qOut :=
    if planActive then
      (Acorn.Or3.overlayPlanAndExpCosted or3Cfg postNodes postL.or3.edges aux.or3.stepIdx curNode
        or2Pre.2.curScal qMf).val
    else qMf
  let canPrev := planActive && decide (curNode.toNat < or3Cfg.nStates) &&
    decide (act.val < or3Cfg.actCount)
  let nextOr3Pending : V2Or3Pending :=
    { prevPolicyPi := (Acorn.Or3.recordPolicyPiCosted qOut p.available).val
      hasPrevNode := canPrev
      prevNode := if canPrev then curNode else 0
      prevNodeGen := if canPrev then Acorn.Or2.getU32 postL.or3.nodeGen curNode.toNat else 0
      prevActPlan := if canPrev then act.val.toUInt32 else 0
      prevScalBuf := or2Pre.2.curScal }
  (nextV2Prev, (nextCsluPrev, (nextOr2Prev, nextOr3Pending)))

private theorem csluSnapshot_toState_learned_eq (w : WireInterface)
    (snap : Acorn.Cslu.CsluSnapshot w) :
    (AcornVerif.CsluOnceOnly.csluMemoryPartition w).learned (snap.toState w) =
      v2CsluLearnedToCslu (projectCsluLearned snap) := rfl

private theorem cslu_learned_eq_of_stateEquiv (w : WireInterface)
    {s₁ s₂ : Acorn.Cslu.WireState w} (h : Acorn.Cslu.CsluStateEquiv w s₁ s₂) :
    (AcornVerif.CsluOnceOnly.csluMemoryPartition w).learned s₁ =
      (AcornVerif.CsluOnceOnly.csluMemoryPartition w).learned s₂ := by
  unfold AcornVerif.CsluOnceOnly.csluMemoryPartition
  dsimp only
  rw [h.sigmaREq, h.sparseEq, h.crossEq, h.headEq, h.memHeadEq,
    h.statsEq.fMeanEq, h.statsEq.fVarEq, h.statsEq.rankUtilEq,
    h.memEq.paramsEq, h.memEq.hCurEq, h.memEq.hPrevEq, h.memEq.hMeanEq, h.memEq.hVarEq,
    h.memEq.recUtilEq, h.memEq.tracesEq, h.memEq.inIdxEq, h.memEq.slotUtilEq,
    h.memEq.recResetCntEq, h.propEq]

private theorem ofWellFormed_prev_eq (w : WireInterface) (s : Acorn.Cslu.WireState w)
    (hWf : Acorn.Cslu.WellFormedState w s) :
    (Acorn.Cslu.CsluSnapshot.ofWellFormed w s hWf).prev =
      s.prev.bind Acorn.Cslu.csluPrevOfRecord? := by
  have hOf := Acorn.Cslu.CsluSnapshot.ofState_ofWellFormed w s hWf
  unfold Acorn.Cslu.CsluSnapshot.ofState at hOf
  simp only [bind, Option.bind] at hOf
  cases h1 : Acorn.CompactTrunk.admitNonZeroXoshiro s.actRng <;> rw [h1] at hOf
  · cases hOf
  cases h2 : Acorn.DiagonalRtu.Finite32.admit s.gtAccrualP0 <;> rw [h2] at hOf
  · cases hOf
  cases h3 : Acorn.DiagonalRtu.Finite32.admit s.gtAccrualP1 <;> rw [h3] at hOf
  · cases hOf
  cases h4 : Acorn.R2A2Cap.NonnegFinite32.admit s.sigmaR <;> rw [h4] at hOf
  · cases hOf
  cases h5 : Acorn.R2A2Cap.sparseOfParams? s.sparse <;> rw [h5] at hOf
  · cases hOf
  cases h6 : Acorn.Cslu.crossOfState? s.cross <;> rw [h6] at hOf
  · cases hOf
  cases h7 : Acorn.R2A2Cap.readoutOfParams? w.iface.maxActions.word.toNat s.head <;>
    rw [h7] at hOf
  · cases hOf
  cases h8 : Acorn.Cslu.memHeadOfState? w.iface.maxActions.word.toNat s.memHead <;>
    rw [h8] at hOf
  · cases hOf
  cases h9 : Acorn.R2A2Cap.statsOfUnitStats? s.stats <;> rw [h9] at hOf
  · cases hOf
  cases h10 : Acorn.Cslu.recOfState? s.mem <;> rw [h10] at hOf
  · cases hOf
  cases h11 : Acorn.Cslu.propOfState? w.iface.maxActions.word.toNat s.prop <;>
    rw [h11] at hOf
  · cases hOf
  dsimp only at hOf
  cases hPr : s.prev with
  | none =>
    rw [hPr] at hOf
    exact (congrArg Acorn.Cslu.CsluSnapshot.prev (Option.some.inj hOf)).symm
  | some rec =>
    rw [hPr] at hOf
    dsimp only at hOf
    cases h12 : Acorn.Cslu.csluPrevOfRecord? rec with
    | none =>
      rw [h12] at hOf
      cases hOf
    | some ps =>
      rw [h12] at hOf
      dsimp only [Option.map] at hOf
      have hEq := Option.some.inj hOf
      exact (congrArg Acorn.Cslu.CsluSnapshot.prev hEq).symm.trans h12.symm

private theorem csluForwardStage_eq_dummy (w : WireInterface) (snap : Acorn.Cslu.CsluSnapshot w)
    (obs : StructuredObs w.iface.maxTokens w.iface.maxScalars) :
    Acorn.Or3.csluForwardStageCosted w
        (AcornVerif.CsluOnceOnly.csluDummyState w
          (v2CsluLearnedToCslu (projectCsluLearned snap))
          (v2CsluAuxToCslu w (projectCsluAuxiliary snap))) obs =
      Acorn.Or3.csluForwardStageCosted w (snap.toState w) obs := by
  unfold Acorn.Or3.csluForwardStageCosted Acorn.Cslu.recForwardCosted
    Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.evalQValuesCsluCosted
    AcornVerif.CsluOnceOnly.csluDummyState
  rfl

private theorem addAllocQ_congr_wAlloc (cfg : Acorn.Or2.Or2Config)
    {s1 s2 : Acorn.Or2.Or2State} (curFeats : Array Acorn.Or2.Or2ActiveFeat)
    (baseQ : Array Binary32) (hW : s1.alloc.wAlloc = s2.alloc.wAlloc) :
    Acorn.Or2.addAllocQCosted cfg s1 curFeats baseQ =
      Acorn.Or2.addAllocQCosted cfg s2 curFeats baseQ := by
  unfold Acorn.Or2.addAllocQCosted
  rw [hW]

theorem v2_pendingMarkovOverwrite (w : WireInterface) (seed : UInt64) :
    PendingMarkovOverwrite (v2PolyAgent w seed) (v2MemoryPartition w) (fun _ => True) := by
  refine ⟨v2NextPending w, fun m p _ => ?_⟩
  change WireState w at m
  let cfg := AgentConfig.forWire w
  have hZ : (encodeAndRtuLatentCosted cfg m p.obs).val.zLatent =
      v2NextLatent cfg m.rtuParams m.rtuState p.obs := by
    apply Vector.ext
    intro k hk
    change (encodeAndRtuLatentCosted cfg m p.obs).val.zLatent.get ⟨k, hk⟩ =
      (v2NextLatent cfg m.rtuParams m.rtuState p.obs).get ⟨k, hk⟩
    rw [encodeAndRtuLatent_zLatent_get cfg m p.obs ⟨k, hk⟩]
    unfold v2NextLatent
    rw [AcornVerif.V2.AgentV2SensitivityFloat.vec_get_ofFn]
    rfl
  let rawIn : Acorn.Or3.CsluOr2Or3State w :=
    { cslu := m.cslu.toState w, or2 := m.or2.val, or3 := m.or3.val }
  have hWfPre := m.cslu.toState_wellFormed w
  have hRawWf : Acorn.Or3.CsluOr2Or3WellFormed w rawIn :=
    ⟨hWfPre, m.or2.property, m.or3.property⟩
  have hStep := v2Step_csluOr2Or3_eq cfg m p.obs p.reward p.available p.signals
  have hPres := Acorn.Or3.csluOr2Or3Step_preserves_wf w rawIn p hRawWf
  have hWfPost := hPres.1.csluWf
  have hActEq : (v2WireFactory.step w m p).1 = (Acorn.Or3.csluOr2Or3Step w rawIn p).1 := by
    rw [v2WireFactory_step_eq, v2WireStep_eq_step]
    exact hStep.1
  have hCsluSnapEq : (v2WireFactory.step w m p).2.cslu =
      Acorn.Cslu.CsluSnapshot.ofWellFormed w
        (Acorn.Or3.csluOr2Or3Step w rawIn p).2.cslu hWfPost := by
    rw [v2WireFactory_step_eq, v2WireStep_eq_step]
    exact hStep.2.1
  have hOr2PostEq : (v2WireFactory.step w m p).2.or2.val =
      (Acorn.Or3.csluOr2Or3Step w rawIn p).2.or2 := by
    rw [v2WireFactory_step_eq, v2WireStep_eq_step]
    exact hStep.2.2.1
  have hOr3PostEq : (v2WireFactory.step w m p).2.or3.val =
      (Acorn.Or3.csluOr2Or3Step w rawIn p).2.or3 := by
    rw [v2WireFactory_step_eq, v2WireStep_eq_step]
    exact hStep.2.2.2
  have hCsluPrevEq : (v2WireFactory.step w m p).2.cslu.prev =
      ((Acorn.Or3.csluOr2Or3Step w rawIn p).2.cslu.prev).bind
        Acorn.Cslu.csluPrevOfRecord? := by
    rw [hCsluSnapEq]
    exact ofWellFormed_prev_eq w _ hWfPost
  have hBrcSz : rawIn.cslu.cross.bankResetCnt.size = rawIn.cslu.cfg.baseCfg.bankSize := by
    rw [hWfPre.cfgEq]
    exact hWfPre.crossWf.bankResetCntSize
  have hNext := csluOr2Or3Step_prev_eq_findChanged w rawIn p hBrcSz
  dsimp only at hNext
  have hNextOr3 := csluOr2Or3Step_or3_pending_eq w rawIn p m.or3.property
  dsimp only at hNextOr3
  have hPostEquiv := Acorn.Cslu.CsluSnapshot.toState_ofWellFormed_equiv w
    (Acorn.Or3.csluOr2Or3Step w rawIn p).2.cslu hWfPost
  have hPostL :
      (AcornVerif.CsluOnceOnly.csluMemoryPartition w).learned
        (Acorn.Or3.csluOr2Or3Step w rawIn p).2.cslu =
      v2CsluLearnedToCslu (projectCsluLearned (v2WireFactory.step w m p).2.cslu) := by
    rw [hCsluSnapEq]
    exact (cslu_learned_eq_of_stateEquiv w hPostEquiv).symm.trans
      (csluSnapshot_toState_learned_eq w _)
  have hPostBrc :
      (Acorn.Or3.csluOr2Or3Step w rawIn p).2.cslu.cross.bankResetCnt =
        (v2CsluLearnedToCslu
          (projectCsluLearned (v2WireFactory.step w m p).2.cslu)).cross.bankResetCnt :=
    congrArg (fun l => l.cross.bankResetCnt) hPostL
  have hPostHCur :
      (Acorn.Or3.csluOr2Or3Step w rawIn p).2.cslu.mem.dyn.hCur =
        (v2CsluLearnedToCslu (projectCsluLearned (v2WireFactory.step w m p).2.cslu)).hCur :=
    congrArg AcornVerif.CsluOnceOnly.CsluLearned.hCur hPostL
  have hPreBrc : rawIn.cslu.cross.bankResetCnt =
      (v2CsluLearnedToCslu (projectCsluLearned m.cslu)).cross.bankResetCnt := rfl
  have hOr2Indep := or2PreLearn_indep_hAlloc_prev (Acorn.Or2.Or2Config.forWire w)
    (st1 := v2Or2DummyState (projectOr2Learned m.or2.val) m.or2.val.base.stepIdx
      m.or2.val.pair.pairCursor m.or2.val.pair.pairSeed m.or2.val.alloc.diagAllocEvictions)
    (st2 := m.or2.val) p.obs rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only at hOr2Indep
  have hFwdEq :
      (Acorn.Or3.csluForwardStageCosted w
        (AcornVerif.CsluOnceOnly.csluDummyState w
          (v2CsluLearnedToCslu (projectCsluLearned m.cslu))
          (v2CsluAuxToCslu w (projectCsluAuxiliary m.cslu))) p.obs).val =
      (Acorn.Or3.csluForwardStageCosted w rawIn.cslu p.obs).val :=
    congrArg CostedWith.val (csluForwardStage_eq_dummy w m.cslu p.obs)
  have hQMfEq :
      (Acorn.Or2.addAllocQCosted (Acorn.Or2.Or2Config.forWire w)
        (Acorn.Or2.or2PreLearnCosted (Acorn.Or2.Or2Config.forWire w)
          (v2Or2DummyState (projectOr2Learned m.or2.val) m.or2.val.base.stepIdx
            m.or2.val.pair.pairCursor m.or2.val.pair.pairSeed m.or2.val.alloc.diagAllocEvictions)
          p.obs).val.1
        (Acorn.Or2.or2PreLearnCosted (Acorn.Or2.Or2Config.forWire w)
          (v2Or2DummyState (projectOr2Learned m.or2.val) m.or2.val.base.stepIdx
            m.or2.val.pair.pairCursor m.or2.val.pair.pairSeed m.or2.val.alloc.diagAllocEvictions)
          p.obs).val.2.curFeats
        (Acorn.Or3.csluForwardStageCosted w
          (AcornVerif.CsluOnceOnly.csluDummyState w
            (v2CsluLearnedToCslu (projectCsluLearned m.cslu))
            (v2CsluAuxToCslu w (projectCsluAuxiliary m.cslu))) p.obs).val.qBase).val =
      (Acorn.Or2.addAllocQCosted (Acorn.Or2.Or2Config.forWire w)
        (Acorn.Or2.or2PreLearnCosted (Acorn.Or2.Or2Config.forWire w) rawIn.or2 p.obs).val.1
        (Acorn.Or2.or2PreLearnCosted (Acorn.Or2.Or2Config.forWire w) rawIn.or2 p.obs).val.2.curFeats
        (Acorn.Or3.csluForwardStageCosted w rawIn.cslu p.obs).val.qBase).val := by
    rw [hFwdEq, hOr2Indep.2.2]
    exact congrArg CostedWith.val (addAllocQ_congr_wAlloc _ _ _ hOr2Indep.2.1)
  change ((v2WireFactory.step w m p).2.prevStep,
      ((v2WireFactory.step w m p).2.cslu.prev,
        ((v2WireFactory.step w m p).2.or2.val.prev,
          projectOr3Pending (v2WireFactory.step w m p).2.or3.val))) =
    v2NextPending w ((v2MemoryPartition w).learned m)
      ((v2MemoryPartition w).learned (v2WireFactory.step w m p).2)
      ((v2MemoryPartition w).auxiliary m) p (v2WireFactory.step w m p).1
  dsimp only [v2MemoryPartition]
  unfold v2NextPending
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · rw [v2WireFactory_step_prevStep w m p, hZ]
  · rw [hCsluPrevEq, hNext.1, hQMfEq, hFwdEq, ← hActEq, ← hPreBrc, ← hPostBrc, ← hPostHCur]
    rfl
  · rw [hOr2PostEq, hNext.2, hOr2Indep.2.2]
  · unfold projectOr3Pending
    rw [hOr3PostEq]
    have hChanEq :
        (Acorn.Or2.or2PreLearnCosted (Acorn.Or2.Or2Config.forWire w)
          (v2Or2DummyState (projectOr2Learned m.or2.val) m.or2.val.base.stepIdx
            m.or2.val.pair.pairCursor m.or2.val.pair.pairSeed m.or2.val.alloc.diagAllocEvictions)
          p.obs).val.1.chan =
        (Acorn.Or2.or2PreLearnCosted (Acorn.Or2.Or2Config.forWire w) rawIn.or2 p.obs).val.1.chan :=
      hOr2Indep.1
    have hNodesScan : ∀ (baseIdx : Nat) (zKey : UInt64),
        Acorn.Or3.scanNodeWays
            (v2Or3DummyNodes (projectOr3Learned (Acorn.Or3.csluOr2Or3Step w rawIn p).2.or3))
            baseIdx zKey =
          Acorn.Or3.scanNodeWays (Acorn.Or3.csluOr2Or3Step w rawIn p).2.or3.nodes baseIdx zKey :=
      fun _ _ => rfl
    have hNodesOverlay : ∀ (edges : Acorn.Or3.Or3GraphEdges) (stepIdx : UInt64)
        (curNode : UInt16) (curScal qMf' : Array Binary32),
        Acorn.Or3.overlayPlanAndExpCosted (Acorn.Or3.Or3Config.forWire w)
            (v2Or3DummyNodes (projectOr3Learned (Acorn.Or3.csluOr2Or3Step w rawIn p).2.or3))
            edges stepIdx curNode curScal qMf' =
          Acorn.Or3.overlayPlanAndExpCosted (Acorn.Or3.Or3Config.forWire w)
            (Acorn.Or3.csluOr2Or3Step w rawIn p).2.or3.nodes
            edges stepIdx curNode curScal qMf' :=
      fun edges stepIdx curNode curScal qMf' =>
        overlayPlanAndExp_congr_learned (Acorn.Or3.Or3Config.forWire w) edges
          stepIdx curNode curScal qMf' rfl rfl rfl rfl rfl
    have hOr2Pre2 :
        (Acorn.Or2.or2PreLearnCosted (Acorn.Or2.Or2Config.forWire w)
          (v2Or2DummyState (projectOr2Learned m.or2.val) m.or2.val.base.stepIdx
            m.or2.val.pair.pairCursor m.or2.val.pair.pairSeed m.or2.val.alloc.diagAllocEvictions)
          p.obs).val.2 =
        (Acorn.Or2.or2PreLearnCosted (Acorn.Or2.Or2Config.forWire w) rawIn.or2 p.obs).val.2 :=
      hOr2Indep.2.2
    rw [hNextOr3.1, hNextOr3.2.1, hNextOr3.2.2.1, hNextOr3.2.2.2.1,
      hNextOr3.2.2.2.2.1, hNextOr3.2.2.2.2.2, hQMfEq, hNodesScan, hNodesOverlay,
      hChanEq, hOr2Pre2, hActEq]
    rfl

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
  stages := [⟨.direct .csluRtuAndPlanner .arriving,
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
    refine ⟨?_, List.nodup_singleton V2Site.csluRtuAndPlanner⟩
    intro s src hMem
    simp only [stageEvents, List.map_singleton, List.mem_singleton] at hMem
    exact (ConsumptionEvent.direct.inj hMem).2
  noReset := by
    intro hMem
    simp only [stageEvents, List.map_singleton, List.mem_singleton] at hMem
    cases hMem
  pending_overwrite := v2_pendingMarkovOverwrite w seed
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
      horizon .csluRtuAndPlanner experience = 1 :=
  (v2_onceOnlyNoReplay w seed).directCountUpTo_eq_one_of_mem horizon
    .csluRtuAndPlanner hlt (List.mem_map.mpr ⟨_, List.mem_cons_self .., rfl⟩)

theorem v2WireFactory_onceOnly_certified :
    ∃ cert : PolyWireFactoryOnceOnly v2WireFactory v2MemoryPartition (fun _ => V2Site),
      (∀ w (hAdmit : v2WireFactory.admitInterface w = true) seed horizon site experience,
        directCountUpTo (cert.contract w hAdmit seed).trace horizon site experience ≤ 1) ∧
      (∀ w (hAdmit : v2WireFactory.admitInterface w = true) seed horizon experience,
        experience < horizon →
        directCountUpTo (cert.contract w hAdmit seed).trace
          horizon .csluRtuAndPlanner experience = 1) :=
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

theorem v2_nan_reward_collision (w : WireInterface) (m : WireState w) :
    ∃ p₁ p₂ : PolyPercept w.iface, p₁ ≠ p₂ ∧
      v2WireFactory.step w m p₁ = v2WireFactory.step w m p₂ := by
  let obs : StructuredObs w.iface.maxTokens w.iface.maxScalars :=
    { tokens := []
      tokensBounded := Nat.zero_le _
      scalars := Vector.replicate w.iface.maxScalars zeroUnitScalar
      scalarMask := Vector.replicate w.iface.maxScalars false }
  let mask := ActionMask.all w.iface.maxActions
  let sigs := Vector.replicate w.iface.signalCount Binary32.zero
  let r₁ : Binary32 := ⟨0x7fc00001⟩
  let r₂ : Binary32 := ⟨0x7fc00002⟩
  let p₁ : PolyPercept w.iface := ⟨obs, mask, r₁, sigs⟩
  let p₂ : PolyPercept w.iface := ⟨obs, mask, r₂, sigs⟩
  have hAdmit :
      Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps r₁ =
        Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps r₂ := by
    decide
  have hProj :
      Bounded32.project Acorn.V2.LatentActionModel.rewardRange r₁ =
        Bounded32.project Acorn.V2.LatentActionModel.rewardRange r₂ := by
    decide
  have hCore := csluOr2Or3Step_eq_of_admitReward_eq w
    { cslu := m.cslu.toState w, or2 := m.or2.val, or3 := m.or3.val }
    obs mask r₁ r₂ sigs hAdmit
  have hStep := step_eq_of_csluOr2Or3_and_encodeObs_eq (AgentConfig.forWire w) m
    obs obs r₁ r₂ mask sigs hCore rfl hProj
  refine ⟨p₁, p₂, ?_, ?_⟩
  · intro hEq
    have hR : r₁ = r₂ := congrArg PolyPercept.reward hEq
    exact absurd hR (by decide)
  · rw [v2WireFactory_step_eq, v2WireFactory_step_eq, v2WireStep_eq_step, v2WireStep_eq_step]
    exact congrArg (fun res => (res.1, res.2.1)) hStep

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
  have hEncCslu :
      (Acorn.R2A2Cap.encodeObsCosted
        (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
        (Acorn.Cslu.Config.forWire w).baseCfg obs₁).val =
      (Acorn.R2A2Cap.encodeObsCosted
        (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
        (Acorn.Cslu.Config.forWire w).baseCfg obs₂).val := by
    have hFold :
        ∀ (scalars : Vector UnitScalar w.iface.maxScalars)
          (sInit1 sInit2 : Array Binary64),
          (Acorn.R2A2Cap.foldNatCosted w.iface.maxScalars (sInit1, sInit2) fun acc i =>
            let next :=
              if hI : i < w.iface.maxScalars then
                let idx : Fin w.iface.maxScalars := ⟨i, hI⟩
                if (Vector.replicate w.iface.maxScalars false).get idx = true then
                  let b := i % max 1 (Acorn.Cslu.Config.forWire w).baseCfg.scalarBuckets
                  let vArr := if h : b < acc.1.size then
                    acc.1.set b ((acc.1[b]'h).add (Conversion.widen (scalars.get idx).value)) h
                  else acc.1
                  let mArr := if h : b < acc.2.size then
                    acc.2.set b ((acc.2[b]'h).add PortableTrig.one64) h
                  else acc.2
                  (vArr, mArr)
                else acc
              else acc
            CostedWith.op .encodeScalar next).val = (sInit1, sInit2) := by
      intro scalars sInit1 sInit2
      rw [Acorn.R2A2Cap.foldNatCosted_val]
      unfold Acorn.R2A2Cap.foldNat
      have hRec : ∀ rem idx (acc : Array Binary64 × Array Binary64),
          Acorn.R2A2Cap.foldNatRec rem idx acc
            (fun (a : Array Binary64 × Array Binary64) i =>
              if hI : i < w.iface.maxScalars then
                let j : Fin w.iface.maxScalars := ⟨i, hI⟩
                if (Vector.replicate w.iface.maxScalars false).get j = true then
                  let b := i % max 1 (Acorn.Cslu.Config.forWire w).baseCfg.scalarBuckets
                  let vArr := if h : b < a.1.size then
                    a.1.set b ((a.1[b]'h).add (Conversion.widen (scalars.get j).value)) h
                  else a.1
                  let mArr := if h : b < a.2.size then
                    a.2.set b ((a.2[b]'h).add PortableTrig.one64) h
                  else a.2
                  (vArr, mArr)
                else a
              else a) = acc := by
        intro rem
        induction rem with
        | zero => intro idx acc; rfl
        | succ rem ih =>
          intro idx acc
          unfold Acorn.R2A2Cap.foldNatRec
          have hStep :
              (if hI : idx < w.iface.maxScalars then
                let j : Fin w.iface.maxScalars := ⟨idx, hI⟩
                if (Vector.replicate w.iface.maxScalars false).get j = true then
                  let b := idx % max 1 (Acorn.Cslu.Config.forWire w).baseCfg.scalarBuckets
                  let vArr := if h : b < acc.1.size then
                    acc.1.set b ((acc.1[b]'h).add (Conversion.widen (scalars.get j).value)) h
                  else acc.1
                  let mArr := if h : b < acc.2.size then
                    acc.2.set b ((acc.2[b]'h).add PortableTrig.one64) h
                  else acc.2
                  (vArr, mArr)
                else acc
              else acc) = acc := by
            split
            · rename_i hI
              have hF : (Vector.replicate w.iface.maxScalars false).get ⟨idx, hI⟩ = false := by
                simp [Vector.get]
              simp [hF]
            · rfl
          dsimp only
          rw [hStep]
          exact ih (idx + 1) acc
      simp only [CostedWith.op_val]
      exact hRec w.iface.maxScalars 0 (sInit1, sInit2)
    unfold Acorn.R2A2Cap.encodeObsCosted
    simp only [Acorn.R2A2Cap.costedBind_val, obs₁, obs₂]
    rw [hFold (Vector.replicate w.iface.maxScalars zeroUnitScalar),
      hFold (Vector.replicate w.iface.maxScalars oneUnitScalar)]
  have hCore := csluOr2Or3Step_eq_of_maskedScalar_and_encodeObs_eq w
    { cslu := m.cslu.toState w, or2 := m.or2.val, or3 := m.or3.val }
    [] (Nat.zero_le _) (Vector.replicate w.iface.maxScalars zeroUnitScalar)
    (Vector.replicate w.iface.maxScalars oneUnitScalar)
    (ActionMask.all w.iface.maxActions) Binary32.zero
    (Vector.replicate w.iface.signalCount Binary32.zero) hEncCslu
  have hStepRaw := step_eq_of_csluOr2Or3_and_encodeObs_eq (AgentConfig.forWire w) m
    obs₁ obs₂ Binary32.zero Binary32.zero (ActionMask.all w.iface.maxActions)
    (Vector.replicate w.iface.signalCount Binary32.zero) hCore hEnc rfl
  have hStep : v2WireFactory.step w m p₁ = v2WireFactory.step w m p₂ := by
    rw [v2WireFactory_step_eq, v2WireFactory_step_eq, v2WireStep_eq_step, v2WireStep_eq_step]
    exact congrArg (fun res => (res.1, res.2.1)) hStepRaw
  refine ⟨p₁, p₂, ?_, hEnc, hStep⟩
  intro hEq
  have hS := congrArg (fun p : PolyPercept w.iface => p.obs.scalars[0]'hSc) hEq
  simp only [p₁, p₂, obs₁, obs₂, Vector.getElem_replicate] at hS
  exact zeroUnitScalar_ne_oneUnitScalar hS

def v2_strictOnceOnlyNoReplay (w : WireInterface) (seed : UInt64) :
    StrictOnceOnlyNoReplay (v2PolyAgent w seed) (v2MemoryPartition w) V2Site where
  toOnceOnlyNoReplay := v2_onceOnlyNoReplay w seed
  no_raw_recall := by
    apply noRawPerceptRecall_of_step_collision (v2PolyAgent w seed) (v2MemoryPartition w)
      (fun _ => True)
    intro m _
    obtain ⟨p₁, p₂, hNe, hStep⟩ := v2_nan_reward_collision w m
    exact ⟨p₁, p₂, hNe, congrArg Prod.snd hStep⟩

def v2_strictOnceOnlyNoReplay_of_observing (w : WireInterface) (seed : UInt64)
    (_ : 0 < w.iface.maxTokens ∨ 0 < w.iface.maxScalars) :
    StrictOnceOnlyNoReplay (v2PolyAgent w seed) (v2MemoryPartition w) V2Site :=
  v2_strictOnceOnlyNoReplay w seed

def v2_oneStream_strictOnceOnlyNoReplay (seed : UInt64) :
    StrictOnceOnlyNoReplay (v2PolyAgent oneStreamWireInterface seed)
      (v2MemoryPartition oneStreamWireInterface) V2Site :=
  v2_strictOnceOnlyNoReplay_of_observing oneStreamWireInterface seed (Or.inl (by decide))

private theorem v2Learned_ne_of_stateValue_bias_ne (w : WireInterface)
    (s₁ s₂ : WireState w)
    (hNe : s₁.planner.stateValue.bias ≠ s₂.planner.stateValue.bias) :
    (v2MemoryPartition w).learned s₁ ≠ (v2MemoryPartition w).learned s₂ :=
  fun hEq => hNe (congrArg (fun l => l.stateValue.bias) hEq)

private theorem v2Learned_ne_of_csluWBias_ne (w : WireInterface)
    (s₁ s₂ : WireState w)
    (hNe : s₁.cslu.head.wBias ≠ s₂.cslu.head.wBias) :
    (v2MemoryPartition w).learned s₁ ≠ (v2MemoryPartition w).learned s₂ :=
  fun hEq => hNe (congrArg (fun l => l.cslu.wBias) hEq)

private theorem toState_head_wBias_congr {w : WireInterface}
    (a b : Acorn.Cslu.CsluSnapshot w) (h : a.head.wBias = b.head.wBias) :
    (a.toState w).head.wBias = (b.toState w).head.wBias := by
  change Acorn.R2A2Cap.mapVectorToArray Acorn.DiagonalRtu.Finite32.value a.head.wBias =
    Acorn.R2A2Cap.mapVectorToArray Acorn.DiagonalRtu.Finite32.value b.head.wBias
  rw [h]

private def CsluIsZero32 (x : Binary32) : Prop :=
  x.Finite ∧ AcornVerif.CurrentArithmetic.numerical32 x = 0

private def CsluIsZero64 (y : Binary64) : Prop :=
  y.Finite ∧ AcornVerif.CurrentArithmetic.numerical64 y = 0

private theorem csluIsZero32_zero : CsluIsZero32 Binary32.zero :=
  ⟨by decide, AcornVerif.V2.RealSwiftTd.binary32_zero_numerical⟩

private theorem csluIsZero32_negZero : CsluIsZero32 ⟨0x80000000⟩ :=
  ⟨by decide, by decide⟩

private theorem csluIsZero64_zero : CsluIsZero64 PortableTrig.zero64 :=
  ⟨by decide, AcornVerif.V2.AgentV2SensitivityFloat.b64_zero_num⟩

private theorem csluNarrow_isZero64 {y : Binary64} (hy : CsluIsZero64 y) :
    CsluIsZero32 (Acorn.R2A2Cap.admit32 (Conversion.narrow y)) := by
  have hNar := AcornVerif.V2.AgentV2SensitivityFloat.narrow_zero_of_num64 y hy.1 hy.2
  rw [AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hNar.1]
  exact hNar

private theorem csluAdd64_isZero {a b : Binary64} (ha : CsluIsZero64 a) (hb : CsluIsZero64 b) :
    CsluIsZero64 (a.add b) := by
  have hA := AcornVerif.V2.AgentV2SensitivityFloat.b64_add_zero_r a b ha.1 hb.1 hb.2
    (by rw [ha.2, abs_zero]; decide)
  exact ⟨hA.1, hA.2.trans ha.2⟩

private theorem csluMul64_isZero_right {a b : Binary64} (ha : a.Finite) (hb : CsluIsZero64 b) :
    CsluIsZero64 (a.mul b) :=
  AcornVerif.V2.AgentV2SensitivityFloat.b64_mul_zero_r a b ha hb.1 hb.2

private theorem csluMul32_isZero_right {a b : Binary32} (ha : a.Finite) (hb : CsluIsZero32 b) :
    CsluIsZero32 (a.mul b) :=
  AcornVerif.Intent.R2A2CapImplementation.Internal.mul32_zero_val_right a b ha hb.1 hb.2

private theorem csluGetB32_push_pred {P : Binary32 → Prop} (arr : Array Binary32) (v : Binary32)
    (hArr : ∀ i, P (Acorn.R2A2Cap.getB32 arr i)) (hV : P v) (hZero : P .zero) (i : Nat) :
    P (Acorn.R2A2Cap.getB32 (arr.push v) i) := by
  unfold Acorn.R2A2Cap.getB32
  by_cases hLt : i < (arr.push v).size
  · rw [dite_eq_left hLt]
    rw [Array.size_push] at hLt
    by_cases hOld : i < arr.size
    · rw [Array.getElem_push_lt hOld]
      have hI := hArr i
      unfold Acorn.R2A2Cap.getB32 at hI
      simpa only [dite_eq_left hOld] using hI
    · have hEq : i = arr.size := by omega
      subst hEq
      rw [Array.getElem_push_eq]
      exact hV
  · rw [dite_eq_right hLt]
    exact hZero

private theorem csluDotWide_isZero_split (ws xs : Array Binary32) (count base : Nat)
    (init64 : Binary64) (hInit : CsluIsZero64 init64)
    (hEntry : ∀ i, i < count →
      Acorn.R2A2Cap.getB32 ws (base + i) = .zero ∨
        ((Acorn.R2A2Cap.getB32 ws (base + i)).Finite ∧
          CsluIsZero32 (Acorn.R2A2Cap.getB32 xs i))) :
    CsluIsZero64 (Acorn.Cslu.dotWideCosted ws xs count base init64).val := by
  unfold Acorn.Cslu.dotWideCosted Acorn.R2A2Cap.foldNatCosted
  have hRec : ∀ (rem start : Nat) (s : Binary64), start + rem = count → CsluIsZero64 s →
      CsluIsZero64 (Acorn.R2A2Cap.foldNatRecCosted rem start s fun acc i =>
        let wi := Acorn.R2A2Cap.getB32 ws (base + i)
        let xi := Acorn.R2A2Cap.getB32 xs i
        let next :=
          if wi == .zero || xi == .zero then acc
          else acc.add ((Conversion.widen wi).mul (Conversion.widen xi))
        CostedWith.op .readoutDot next).val := by
    intro rem
    induction rem with
    | zero =>
      intro start s _ hs
      unfold Acorn.R2A2Cap.foldNatRecCosted; rw [CostedWith.op_val]; exact hs
    | succ rem ih =>
      intro start s hSum hs
      unfold Acorn.R2A2Cap.foldNatRecCosted
      rw [CostedWith.charge_val, Acorn.R2A2Cap.costedBind_val, CostedWith.op_val]
      apply ih (start + 1) _ (by omega)
      rcases hEntry start (by omega) with hW0 | ⟨hWF, hXZ⟩
      · simp [hW0, hs]
      · split
        · exact hs
        · have hwF := Conversion.widen_finite _ hWF
          have hx64 : CsluIsZero64 (Conversion.widen (Acorn.R2A2Cap.getB32 xs start)) :=
            ⟨Conversion.widen_finite _ hXZ.1,
              (AcornVerif.CurrentOrder.numerical_widen_exact _ hXZ.1).trans hXZ.2⟩
          exact csluAdd64_isZero hs (csluMul64_isZero_right hwF hx64)
  exact hRec count 0 init64 (Nat.zero_add count) hInit

private theorem csluUnitAct_value_isZero {z : Binary32} (hz : CsluIsZero32 z) :
    CsluIsZero32 (Acorn.Cslu.defaultCsluOps.unitAct .value z) := by
  rcases AcornVerif.Intent.CsluImplementation.Internal.zero_or_negZero_of_numerical_eq_zero
      z hz.1 hz.2 with rfl | rfl
  · have hEq : Acorn.Cslu.defaultCsluOps.unitAct .value .zero = .zero :=
      (AcornVerif.Intent.CsluImplementation.unitAct32_props .zero).2.2.2.2.2.2.1
    rw [hEq]; exact csluIsZero32_zero
  · have hEq : Acorn.Cslu.defaultCsluOps.unitAct .value ⟨0x80000000⟩ = .zero ∨
        Acorn.Cslu.defaultCsluOps.unitAct .value ⟨0x80000000⟩ = ⟨0x80000000⟩ := by
      unfold Acorn.Cslu.defaultCsluOps Acorn.Cslu.unitAct32; decide
    rcases hEq with h0 | hN
    · rw [h0]; exact csluIsZero32_zero
    · rw [hN]; exact csluIsZero32_negZero

private theorem csluTanh_isZero {z : Binary32} (hz : CsluIsZero32 z) :
    CsluIsZero32 (Portable.tanh (Acorn.R2A2Cap.admit32 z)) := by
  rcases AcornVerif.Intent.CsluImplementation.Internal.zero_or_negZero_of_numerical_eq_zero
      z hz.1 hz.2 with rfl | rfl
  · have hEq : Portable.tanh (Acorn.R2A2Cap.admit32 .zero) = .zero := by decide
    rw [hEq]; exact csluIsZero32_zero
  · have hEq : Portable.tanh (Acorn.R2A2Cap.admit32 ⟨0x80000000⟩) = .zero ∨
        Portable.tanh (Acorn.R2A2Cap.admit32 ⟨0x80000000⟩) = ⟨0x80000000⟩ := by decide
    rcases hEq with h0 | hN
    · rw [h0]; exact csluIsZero32_zero
    · rw [hN]; exact csluIsZero32_negZero

private theorem csluStep32_isZero_any {hPrev g v : Binary32}
    (hh : CsluIsZero32 hPrev) (hgF : g.Finite)
    (hgLo : 0 ≤ AcornVerif.CurrentArithmetic.numerical32 g)
    (hgHi : AcornVerif.CurrentArithmetic.numerical32 g ≤ 1)
    (hv : CsluIsZero32 v) : CsluIsZero32 (Acorn.Cslu.csluStep32 hPrev g v) := by
  unfold Acorn.Cslu.csluStep32; dsimp only
  rw [AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite hPrev hh.1,
    AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite g hgF,
    AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite v hv.1]
  have hh64 : CsluIsZero64 (Conversion.widen hPrev) :=
    ⟨Conversion.widen_finite hPrev hh.1,
      (AcornVerif.CurrentOrder.numerical_widen_exact hPrev hh.1).trans hh.2⟩
  have hg64F := Conversion.widen_finite g hgF
  have hg64V : AcornVerif.CurrentArithmetic.numerical64 (Conversion.widen g) =
      AcornVerif.CurrentArithmetic.numerical32 g :=
    AcornVerif.CurrentOrder.numerical_widen_exact g hgF
  have hv64 : CsluIsZero64 (Conversion.widen v) :=
    ⟨Conversion.widen_finite v hv.1,
      (AcornVerif.CurrentOrder.numerical_widen_exact v hv.1).trans hv.2⟩
  have hOneV : AcornVerif.CurrentArithmetic.numerical64 PortableTrig.one64 = 1 :=
    AcornVerif.Intent.CsluImplementation.Internal.one64_val
  have hOm := (AcornVerif.CurrentOperations.binary64_sub_finite_error PortableTrig.one64
    (Conversion.widen g) (by decide) hg64F
    (by rw [hOneV, hg64V, abs_le]; constructor <;> linarith)).1
  exact csluNarrow_isZero64
    (csluAdd64_isZero (csluMul64_isZero_right hOm hh64) (csluMul64_isZero_right hg64F hv64))

private theorem csluRecForward_isZero_anyObs (cfg : Acorn.Cslu.Config) (rec : Acorn.Cslu.RecState)
    (obs : Array Binary32)
    (hBv : ∀ i, Acorn.R2A2Cap.getB32 rec.params.bv i = .zero)
    (hWv : ∀ idx, Acorn.R2A2Cap.getB32 rec.params.wv idx = .zero)
    (hCur : ∀ i, CsluIsZero32 (Acorn.R2A2Cap.getB32 rec.dyn.hCur i)) :
    ∀ j, CsluIsZero32 (Acorn.R2A2Cap.getB32
      (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg rec obs).val.2.2 j) := by
  have hAd0 : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps Binary32.zero = .zero := by
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  have hW0 : Conversion.widen Binary32.zero = PortableTrig.zero64 := by decide
  have hUnit : ∀ i, CsluIsZero32
      (Acorn.Cslu.recForwardUnitCosted Acorn.Cslu.defaultCsluOps cfg rec obs i).val.2.2 := by
    intro i
    unfold Acorn.Cslu.recForwardUnitCosted Acorn.R2A2Cap.foldNatCosted
    simp only [Acorn.R2A2Cap.costedBind_val, CostedWith.op_val]
    have hZv : ∀ (rem start : Nat) (acc : Binary64 × Binary64), CsluIsZero64 acc.2 →
        CsluIsZero64 (Acorn.R2A2Cap.foldNatRecCosted rem start acc fun (zg, zv) k =>
          let idx := i * cfg.sparseFanIn + k
          let ch := Acorn.R2A2Cap.getNat rec.wiring.inIdx idx
          let xk := Acorn.R2A2Cap.getB32 obs ch
          let next :=
            if xk == .zero then (zg, zv)
            else
              let x64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps xk)
              let wg64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                (Acorn.R2A2Cap.getB32 rec.params.wg idx))
              let wv64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                (Acorn.R2A2Cap.getB32 rec.params.wv idx))
              (zg.add (wg64.mul x64), zv.add (wv64.mul x64))
          CostedWith.op .sparseForward next).val.2 := by
      intro rem
      induction rem with
      | zero =>
        intro start acc hZ
        unfold Acorn.R2A2Cap.foldNatRecCosted; rw [CostedWith.op_val]; exact hZ
      | succ rem ih =>
        intro start acc hZ
        unfold Acorn.R2A2Cap.foldNatRecCosted
        rw [CostedWith.charge_val, Acorn.R2A2Cap.costedBind_val, CostedWith.op_val]
        apply ih (start + 1)
        split
        · exact hZ
        · rw [hWv, hAd0, hW0]
          have hXF := Conversion.widen_finite _
            (AcornVerif.Intent.R2A2CapImplementation.admit32_finite
              (Acorn.R2A2Cap.getB32 obs
                (Acorn.R2A2Cap.getNat rec.wiring.inIdx (i * cfg.sparseFanIn + start))))
          have hMul := AcornVerif.V2.AgentV2SensitivityFloat.b64_mul_zero_l
            PortableTrig.zero64 _ (by decide) hXF
            AcornVerif.V2.AgentV2SensitivityFloat.b64_zero_num
          exact csluAdd64_isZero hZ hMul
    have hZv0 : CsluIsZero64
        (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Acorn.R2A2Cap.getB32 rec.params.bv i))) := by
      rw [hBv i, hAd0, hW0]; exact csluIsZero64_zero
    set foldRes := (Acorn.R2A2Cap.foldNatRecCosted cfg.sparseFanIn 0
      (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Acorn.R2A2Cap.getB32 rec.params.bg i)),
       Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Acorn.R2A2Cap.getB32 rec.params.bv i)))
      fun (zg, zv) k =>
        let idx := i * cfg.sparseFanIn + k
        let ch := Acorn.R2A2Cap.getNat rec.wiring.inIdx idx
        let xk := Acorn.R2A2Cap.getB32 obs ch
        let next :=
          if xk == .zero then (zg, zv)
          else
            let x64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps xk)
            let wg64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (Acorn.R2A2Cap.getB32 rec.params.wg idx))
            let wv64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (Acorn.R2A2Cap.getB32 rec.params.wv idx))
            (zg.add (wg64.mul x64), zv.add (wv64.mul x64))
        CostedWith.op .sparseForward next).val
    have hZvEnd : CsluIsZero64 foldRes.2 := hZv cfg.sparseFanIn 0 _ hZv0
    have hV : CsluIsZero32 (Acorn.Cslu.defaultCsluOps.unitAct .value
        (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow foldRes.2))) :=
      csluUnitAct_value_isZero (csluNarrow_isZero64 hZvEnd)
    have hG := AcornVerif.Intent.CsluImplementation.unitAct32_props
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow foldRes.1))
    exact csluStep32_isZero_any (hCur i) hG.1 hG.2.1 hG.2.2.1 hV
  unfold Acorn.Cslu.recForwardCosted Acorn.R2A2Cap.foldNatCosted
  have hRec : ∀ (rem start : Nat) (acc : Array Binary32 × Array Binary32 × Array Binary32),
      (∀ j, CsluIsZero32 (Acorn.R2A2Cap.getB32 acc.2.2 j)) →
      ∀ j, CsluIsZero32 (Acorn.R2A2Cap.getB32 (Acorn.R2A2Cap.foldNatRecCosted rem start acc
        fun (gs, vs, hs) i =>
          CostedWith.bind (Acorn.Cslu.recForwardUnitCosted Acorn.Cslu.defaultCsluOps cfg rec obs i)
            fun (g, v, hNext) =>
              CostedWith.op .sparseForward (gs.push g, vs.push v, hs.push hNext)).val.2.2 j) := by
    intro rem
    induction rem with
    | zero =>
      intro start acc hAcc
      unfold Acorn.R2A2Cap.foldNatRecCosted; rw [CostedWith.op_val]; exact hAcc
    | succ rem ih =>
      intro start acc hAcc
      unfold Acorn.R2A2Cap.foldNatRecCosted
      rw [CostedWith.charge_val, Acorn.R2A2Cap.costedBind_val, Acorn.R2A2Cap.costedBind_val,
        CostedWith.op_val]
      exact ih (start + 1) _
        (csluGetB32_push_pred acc.2.2 _ hAcc (hUnit start) csluIsZero32_zero)
  exact hRec cfg.memUnits 0 _ (fun j => by unfold Acorn.R2A2Cap.getB32; simp [csluIsZero32_zero])

private theorem csluForwardBank_isZero_pool1 {w : WireInterface} (state : Acorn.Cslu.CsluState w)
    (obs hNext : Array Binary32)
    (hGateB : ∀ u, Acorn.R2A2Cap.getB32 state.sparse.gateB u = .zero)
    (hGwF : ∀ i, (Acorn.R2A2Cap.getB32 state.cross.gateWMem i).Finite)
    (hHNext : ∀ j, CsluIsZero32 (Acorn.R2A2Cap.getB32 hNext j)) :
    ∀ u, state.cfg.baseCfg.bankSize / 2 ≤ u →
      CsluIsZero32 (Acorn.R2A2Cap.getB32
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps state obs hNext).val.1 u) := by
  have hAd0 : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps Binary32.zero = .zero := by
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  have hW0 : Conversion.widen Binary32.zero = PortableTrig.zero64 := by decide
  have hPool1 : ∀ u, CsluIsZero32
      (Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps state.cfg state.sparse
        state.cross obs hNext u).val.1 := by
    intro u
    unfold Acorn.Cslu.forwardPool1UnitCosted
    simp only [Acorn.R2A2Cap.costedBind_val, CostedWith.op_val, hGateB u, hAd0, hW0]
    have hQ64 := csluDotWide_isZero_split state.cross.gateWMem hNext state.cfg.memUnits
      ((u - state.cfg.baseCfg.bankSize / 2) * state.cfg.memUnits) PortableTrig.zero64
      csluIsZero64_zero (fun i _ => Or.inr ⟨hGwF _, hHNext i⟩)
    have hQ := csluNarrow_isZero64 hQ64
    unfold Acorn.R2A2Cap.sparseUnit32
    dsimp only
    have hBi : ∀ (p q : Binary32), CsluIsZero32 q →
        CsluIsZero32 (Acorn.R2A2Cap.admit32
          ((Portable.tanh (Acorn.R2A2Cap.admit32 p)).mul
            (Portable.tanh (Acorn.R2A2Cap.admit32 q)))) := fun p q hq => by
      have hMul := csluMul32_isZero_right
        (AcornVerif.PortableActivationError.tanh_finite _
          (AcornVerif.Intent.R2A2CapImplementation.admit32_finite p))
        (csluTanh_isZero hq)
      rw [AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hMul.1]
      exact hMul
    exact hBi _ _ hQ
  unfold Acorn.Cslu.forwardBankCsluCosted Acorn.R2A2Cap.foldNatCosted
  have hRec : ∀ (rem start : Nat) (acc : Array Binary32 × Array Binary32 × Array Binary32),
      acc.1.size = start →
      (∀ u, state.cfg.baseCfg.bankSize / 2 ≤ u →
        CsluIsZero32 (Acorn.R2A2Cap.getB32 acc.1 u)) →
      ∀ u, state.cfg.baseCfg.bankSize / 2 ≤ u →
        CsluIsZero32 (Acorn.R2A2Cap.getB32 (Acorn.R2A2Cap.foldNatRecCosted rem start acc
          fun (fs, ps, qs) u =>
            CostedWith.bind
              (CostedWith.ite (decide (u < state.cfg.baseCfg.bankSize / 2))
                (fun _ => Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps
                  state.cfg state.sparse obs u)
                (fun _ => Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps
                  state.cfg state.sparse state.cross obs hNext u))
              fun (f, p, q) =>
                CostedWith.op .sparseForward (fs.push f, ps.push p, qs.push q)).val.1 u) := by
    intro rem
    induction rem with
    | zero =>
      intro start acc _ hAcc
      unfold Acorn.R2A2Cap.foldNatRecCosted; rw [CostedWith.op_val]; exact hAcc
    | succ rem ih =>
      intro start acc hSz hAcc
      unfold Acorn.R2A2Cap.foldNatRecCosted
      rw [CostedWith.charge_val, Acorn.R2A2Cap.costedBind_val, Acorn.R2A2Cap.costedBind_val,
        CostedWith.ite_val, CostedWith.op_val]
      apply ih (start + 1) _ (by simp [hSz])
      have hPush : ∀ (v : Binary32),
          (state.cfg.baseCfg.bankSize / 2 ≤ start → CsluIsZero32 v) →
          ∀ u, state.cfg.baseCfg.bankSize / 2 ≤ u →
            CsluIsZero32 (Acorn.R2A2Cap.getB32 (acc.1.push v) u) := fun v hv u hu => by
        unfold Acorn.R2A2Cap.getB32
        by_cases hLt : u < (acc.1.push v).size
        · rw [dite_eq_left hLt]
          rw [Array.size_push] at hLt
          by_cases hOld : u < acc.1.size
          · rw [Array.getElem_push_lt hOld]
            have hI := hAcc u hu
            unfold Acorn.R2A2Cap.getB32 at hI
            simpa only [dite_eq_left hOld] using hI
          · have hEq : u = acc.1.size := by omega
            subst hEq
            rw [Array.getElem_push_eq]
            exact hv (by omega)
        · rw [dite_eq_right hLt]
          exact csluIsZero32_zero
      refine hPush _ fun hGe => ?_
      have hNotLt : decide (start < state.cfg.baseCfg.bankSize / 2) = false :=
        decide_eq_false (by omega)
      rw [hNotLt]
      exact hPool1 start
  exact hRec state.cfg.baseCfg.bankSize 0 _ rfl
    (fun u _ => by unfold Acorn.R2A2Cap.getB32; simp [csluIsZero32_zero])

private theorem csluEvalQValues_isZero_anyObs {w : WireInterface} (state : Acorn.Cslu.CsluState w)
    (obs feats hNext : Array Binary32)
    (hBias : ∀ a, Acorn.R2A2Cap.getB32 state.head.wBias a = .zero)
    (hWLin : ∀ i, Acorn.R2A2Cap.getB32 state.head.wLin i = .zero)
    (hWNlP0 : ∀ a u, u < state.cfg.baseCfg.bankSize / 2 →
      Acorn.R2A2Cap.getB32 state.head.wNl (a * state.cfg.baseCfg.bankSize + u) = .zero)
    (hWNlF : ∀ i, (Acorn.R2A2Cap.getB32 state.head.wNl i).Finite)
    (hFeatsP1 : ∀ u, state.cfg.baseCfg.bankSize / 2 ≤ u →
      CsluIsZero32 (Acorn.R2A2Cap.getB32 feats u))
    (hWMemF : ∀ i, (Acorn.R2A2Cap.getB32 state.memHead.wMem i).Finite)
    (hHNext : ∀ j, CsluIsZero32 (Acorn.R2A2Cap.getB32 hNext j)) :
    ∀ idx, CsluIsZero32 (Acorn.R2A2Cap.getB32
      (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps
        state obs feats hNext).val idx) := by
  have hAd0 : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps Binary32.zero = .zero := by
    unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  have hW0 : Conversion.widen Binary32.zero = PortableTrig.zero64 := by decide
  unfold Acorn.Cslu.evalQValuesCsluCosted Acorn.R2A2Cap.foldNatCosted
  have hRec : ∀ (rem start : Nat) (acc : Array Binary32),
      (∀ idx, CsluIsZero32 (Acorn.R2A2Cap.getB32 acc idx)) →
      ∀ idx, CsluIsZero32 (Acorn.R2A2Cap.getB32 (Acorn.R2A2Cap.foldNatRecCosted rem start acc
        fun out a =>
          let q0 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (Acorn.R2A2Cap.getB32 state.head.wBias a))
          CostedWith.bind
            (Acorn.Cslu.dotWideCosted state.head.wLin obs state.cfg.baseCfg.obsDim
              (a * state.cfg.baseCfg.obsDim) q0) fun q1 =>
            CostedWith.bind
              (Acorn.Cslu.dotWideCosted state.head.wNl feats state.cfg.baseCfg.bankSize
                (a * state.cfg.baseCfg.bankSize) q1) fun q2 =>
              CostedWith.bind
                (Acorn.Cslu.dotWideCosted state.memHead.wMem hNext state.cfg.memUnits
                  (a * state.cfg.memUnits) q2) fun q3 =>
                CostedWith.op .readoutDot
                  (out.push (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                    (Conversion.narrow q3)))).val idx) := by
    intro rem
    induction rem with
    | zero =>
      intro start acc hAcc
      unfold Acorn.R2A2Cap.foldNatRecCosted; rw [CostedWith.op_val]; exact hAcc
    | succ rem ih =>
      intro start acc hAcc
      unfold Acorn.R2A2Cap.foldNatRecCosted
      rw [CostedWith.charge_val, Acorn.R2A2Cap.costedBind_val]
      simp only [Acorn.R2A2Cap.costedBind_val, CostedWith.op_val, hBias start, hAd0, hW0]
      have hQ1 := csluDotWide_isZero_split state.head.wLin obs state.cfg.baseCfg.obsDim
        (start * state.cfg.baseCfg.obsDim) PortableTrig.zero64 csluIsZero64_zero
        (fun i _ => Or.inl (hWLin _))
      have hQ2 := csluDotWide_isZero_split state.head.wNl feats state.cfg.baseCfg.bankSize
        (start * state.cfg.baseCfg.bankSize) _ hQ1 (fun u _ => by
          by_cases hU : u < state.cfg.baseCfg.bankSize / 2
          · exact Or.inl (hWNlP0 start u hU)
          · exact Or.inr ⟨hWNlF _, hFeatsP1 u (Nat.not_lt.mp hU)⟩)
      have hQ3 := csluDotWide_isZero_split state.memHead.wMem hNext state.cfg.memUnits
        (start * state.cfg.memUnits) _ hQ2 (fun i _ => Or.inr ⟨hWMemF _, hHNext i⟩)
      exact ih (start + 1) _
        (csluGetB32_push_pred acc _ hAcc (csluNarrow_isZero64 hQ3) csluIsZero32_zero)
  exact hRec w.iface.maxActions.word.toNat 0 _
    (fun idx => by unfold Acorn.R2A2Cap.getB32; simp [csluIsZero32_zero])

private theorem csluInitBalancedCol_preserves_other_col (ops : Acorn.Cslu.CsluOps)
    (mat : Array Binary32) (stride col actCount : Nat) (scale : Binary32)
    (rng : Acorn.Rng.Xoshiro256) (a col' : Nat)
    (hCol : col < stride) (hCol' : col' < stride) (hNe : col' ≠ col) :
    Acorn.R2A2Cap.getB32 (Acorn.Cslu.initBalancedCol ops mat stride col actCount scale rng).1
      (a * stride + col') = Acorn.R2A2Cap.getB32 mat (a * stride + col') := by
  have hSetNe : ∀ (arr : Array Binary32) (a' : Nat) (v : Binary32),
      Acorn.R2A2Cap.getB32 (Acorn.R2A2Cap.setB32 arr (a' * stride + col) v) (a * stride + col') =
        Acorn.R2A2Cap.getB32 arr (a * stride + col') := by
    intro arr a' v
    have hIdxNe : a * stride + col' ≠ a' * stride + col := by
      intro hEq
      have hMod := congrArg (· % stride) hEq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hCol', Nat.mod_eq_of_lt hCol] at hMod
      exact hNe hMod
    unfold Acorn.R2A2Cap.setB32 Acorn.R2A2Cap.getB32
    split
    · rename_i hLt
      by_cases h2 : a * stride + col' < arr.size
      · have h2' : a * stride + col' < (arr.set (a' * stride + col) v hLt).size := by
          rw [Array.size_set]; exact h2
        rw [dite_eq_left h2', dite_eq_left h2, Array.getElem_set_ne hLt h2 (Ne.symm hIdxNe)]
      · have h2' : ¬ a * stride + col' < (arr.set (a' * stride + col) v hLt).size := by
          rw [Array.size_set]; exact h2
        rw [dite_eq_right h2', dite_eq_right h2]
    · rfl
  unfold Acorn.Cslu.initBalancedCol Acorn.R2A2Cap.foldNat
  have hLoop1 : ∀ (rem start : Nat) (st : Array Binary32 × Binary64 × Acorn.Rng.Xoshiro256),
      Acorn.R2A2Cap.getB32 (Acorn.R2A2Cap.foldNatRec rem start st fun (arr, s, r) a' =>
        let (v, r1) := Acorn.Cslu.unifWeight ops scale r
        (Acorn.R2A2Cap.setB32 arr (a' * stride + col) v, s.add (Conversion.widen v), r1)).1
        (a * stride + col') = Acorn.R2A2Cap.getB32 st.1 (a * stride + col') := by
    intro rem
    induction rem with
    | zero => intro start st; rfl
    | succ rem ih =>
      intro start st
      unfold Acorn.R2A2Cap.foldNatRec
      dsimp only
      rw [ih (start + 1)]
      exact hSetNe st.1 start _
  have hLoop2 : ∀ (rem start : Nat) (mean64 : Binary64) (arr : Array Binary32),
      Acorn.R2A2Cap.getB32 (Acorn.R2A2Cap.foldNatRec rem start arr fun arr a' =>
        let idx := a' * stride + col
        let v := Conversion.narrow ((Conversion.widen (Acorn.R2A2Cap.getB32 arr idx)).sub mean64)
        Acorn.R2A2Cap.setB32 arr idx (Acorn.Cslu.admitCsluOp ops v)) (a * stride + col') =
        Acorn.R2A2Cap.getB32 arr (a * stride + col') := by
    intro rem
    induction rem with
    | zero => intro start mean64 arr; rfl
    | succ rem ih =>
      intro start mean64 arr
      unfold Acorn.R2A2Cap.foldNatRec
      dsimp only
      rw [ih (start + 1)]
      exact hSetNe arr start _
  dsimp only
  rw [hLoop2 actCount 0 _ _, hLoop1 actCount 0 (mat, PortableTrig.zero64, rng)]

private theorem csluInitPool1WNl_preserves_pool0 (ops : Acorn.Cslu.CsluOps)
    (hd : Acorn.R2A2Cap.ReadoutParams) (cfg : Acorn.Cslu.Config) (actCount : Nat)
    (rng : Acorn.Rng.Xoshiro256) (a u : Nat)
    (hBank : cfg.baseCfg.bankSize = 64) (hU : u < 32) :
    Acorn.R2A2Cap.getB32 (Acorn.Cslu.initPool1WNl ops hd cfg actCount rng).1.wNl
      (a * cfg.baseCfg.bankSize + u) =
      Acorn.R2A2Cap.getB32 hd.wNl (a * cfg.baseCfg.bankSize + u) := by
  unfold Acorn.Cslu.initPool1WNl Acorn.R2A2Cap.foldNat
  have hLoop : ∀ (rem start : Nat) (st : Array Binary32 × Acorn.Rng.Xoshiro256),
      start + rem = cfg.baseCfg.bankSize / 2 →
      Acorn.R2A2Cap.getB32 (Acorn.R2A2Cap.foldNatRec rem start st fun (arr, r) pu =>
        Acorn.Cslu.initBalancedCol ops arr cfg.baseCfg.bankSize
          (cfg.baseCfg.bankSize / 2 + pu) actCount Acorn.Cslu.defaultWnlScale r).1
        (a * cfg.baseCfg.bankSize + u) =
      Acorn.R2A2Cap.getB32 st.1 (a * cfg.baseCfg.bankSize + u) := by
    intro rem
    induction rem with
    | zero => intro start st _; rfl
    | succ rem ih =>
      intro start st hSum
      unfold Acorn.R2A2Cap.foldNatRec
      dsimp only
      rw [ih (start + 1) _ (by omega)]
      exact csluInitBalancedCol_preserves_other_col ops st.1 cfg.baseCfg.bankSize
        (cfg.baseCfg.bankSize / 2 + start) actCount Acorn.Cslu.defaultWnlScale st.2 a u
        (by omega) (by omega) (by omega)
  exact hLoop (cfg.baseCfg.bankSize / 2) 0 (hd.wNl, rng) (Nat.zero_add _)

private theorem csluRunBankGtPool_early {w : WireInterface} (state : Acorn.Cslu.CsluState w)
    (uStart count : Nat) (accrual : Binary32) (isCross : Bool)
    (hLt : state.stepCount < state.cfg.baseCfg.maturity) (hAcc : accrual = .zero) :
    (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps state uStart count accrual
      isCross).val = (state, .zero, none) := by
  unfold Acorn.Cslu.runBankGtPoolCosted
  dsimp only
  have hNotGe : ¬ state.cfg.baseCfg.maturity ≤ state.stepCount := Nat.not_le.mpr hLt
  have hAd0 : Acorn.Cslu.admitNonneg32 Binary32.zero = .zero := by decide
  have hZLt1 : Binary32.zero.less Binary32.one = true := by decide
  rw [ite_eq_right hNotGe, hAcc, hAd0, CostedWith.ite_val, ite_eq_left hZLt1, CostedWith.op_val]

private theorem csluStepPostLearn_early_any {w : WireInterface} (st2 : Acorn.Cslu.CsluState w)
    (obs fwdG fwdV fwdHNext feats pPre qPre : Array Binary32)
    (act : Fin w.iface.maxActions.word.toNat) (qAct : Binary32)
    (hCfg : st2.cfg = Acorn.Cslu.Config.forWire w)
    (hStepLt : st2.stepCount + 1 < 128)
    (hP0 : st2.gtAccrualP0 = .zero) (hP1 : st2.gtAccrualP1 = .zero) :
    let out := (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps w st2 obs fwdG fwdV fwdHNext feats pPre qPre act qAct).val.2
    out.cfg = st2.cfg ∧ out.head = st2.head ∧ out.memHead = st2.memHead ∧
      out.sparse = st2.sparse ∧ out.cross = st2.cross ∧ out.mem.params = st2.mem.params ∧
      out.mem.dyn.hCur = fwdHNext ∧ out.sigmaR = st2.sigmaR ∧
      out.gtAccrualP0 = .zero ∧ out.gtAccrualP1 = .zero ∧
      out.stepCount = st2.stepCount + 1 ∧
      ∃ pr1, out.prev = some pr1 ∧ pr1.base.qVal = qAct := by
  unfold Acorn.Cslu.stepCorePostLearnCosted
  simp only [Acorn.R2A2Cap.costedBind_val, CostedWith.op_val]
  have hRecPar : (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.mem
      obs fwdG fwdV fwdHNext).val.params = st2.mem.params ∧
    (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.mem
      obs fwdG fwdV fwdHNext).val.dyn.hCur = fwdHNext := by
    unfold Acorn.Cslu.recAdvanceTracesCosted
    simp only [Acorn.R2A2Cap.costedBind_val, CostedWith.op_val]
    exact ⟨trivial, trivial⟩
  set rec3 := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.mem
    obs fwdG fwdV fwdHNext).val
  set gBcast := (Acorn.Cslu.pickGBcastCosted st2.cfg rec3.dyn.recUtil fwdG).val
  set prop3 := (Acorn.Cslu.proposerAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg
    st2.prop obs gBcast).val
  set stats3 := (Acorn.Cslu.updateBankUtilitiesCsluCosted st2.cfg w.iface.maxActions.word.toNat
    st2.head.wNl feats rec3.dyn.hCur st2.stats).val
  set st3 : Acorn.Cslu.CsluState w :=
    { st2 with mem := rec3, prop := prop3, stats := stats3, stepCount := st2.stepCount + 1 }
  have hMat : st3.stepCount < st3.cfg.baseCfg.maturity := by
    change st2.stepCount + 1 < st2.cfg.baseCfg.maturity
    rw [hCfg]; change st2.stepCount + 1 < 400; omega
  rw [csluRunBankGtPool_early st3 0 (st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false hMat hP0]
  dsimp only
  rw [csluRunBankGtPool_early { st3 with gtAccrualP0 := .zero }
    (st3.cfg.baseCfg.bankSize / 2) (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2)
    st3.gtAccrualP1 true hMat hP1]
  dsimp only
  set st5 : Acorn.Cslu.CsluState w := { st3 with gtAccrualP0 := .zero, gtAccrualP1 := .zero }
  have hS6 :
      let out := (Acorn.Cslu.recSlotAndCrossGtStepCosted Acorn.Cslu.defaultProposerOps st5).val
      out.cfg = st5.cfg ∧ out.head = st5.head ∧ out.memHead = st5.memHead ∧
        out.sparse = st5.sparse ∧ out.cross = st5.cross ∧ out.mem.params = st5.mem.params ∧
        out.mem.dyn = st5.mem.dyn ∧ out.sigmaR = st5.sigmaR ∧
        out.gtAccrualP0 = st5.gtAccrualP0 ∧ out.gtAccrualP1 = st5.gtAccrualP1 ∧
        out.stepCount = st5.stepCount := by
    unfold Acorn.Cslu.recSlotAndCrossGtStepCosted
    have hDec : decide (st5.stepCount % 128 = 0) = false :=
      decide_eq_false (by change (st2.stepCount + 1) % 128 ≠ 0; omega)
    dsimp only
    rw [Acorn.R2A2Cap.costedBind_val, CostedWith.ite_val, ite_eq_right (by rw [hDec]; decide),
      CostedWith.op_val]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  set st6 := (Acorn.Cslu.recSlotAndCrossGtStepCosted Acorn.Cslu.defaultProposerOps st5).val
  have hDynHCur : (Acorn.Cslu.updateRecUnitStatsCosted st6.cfg w.iface.maxActions.word.toNat
      st6.mem st6.memHead.wMem st6.head.wNl st6.cross.gateWMem).val.hCur = st6.mem.dyn.hCur := by
    unfold Acorn.Cslu.updateRecUnitStatsCosted
    simp only [Acorn.R2A2Cap.costedBind_val, CostedWith.op_val]
  have hS7Eq : (Acorn.Cslu.recUnitGtStepCosted Acorn.Cslu.defaultCsluOps st6).val =
      { st6 with
        mem := { st6.mem with
          dyn := (Acorn.Cslu.updateRecUnitStatsCosted st6.cfg w.iface.maxActions.word.toNat
            st6.mem st6.memHead.wMem st6.head.wNl st6.cross.gateWMem).val } } := by
    unfold Acorn.Cslu.recUnitGtStepCosted
    have hDec : decide (6000 ≤ st6.stepCount ∧ st6.stepCount % 2500 = 0) = false :=
      decide_eq_false (by
        rw [hS6.2.2.2.2.2.2.2.2.2.2]
        change ¬ (6000 ≤ st2.stepCount + 1 ∧ _); omega)
    rw [Acorn.R2A2Cap.costedBind_val, CostedWith.ite_val, ite_eq_right (by rw [hDec]; decide),
      CostedWith.op_val]
  rw [hS7Eq]
  exact ⟨hS6.1, hS6.2.1, hS6.2.2.1, hS6.2.2.2.1, hS6.2.2.2.2.1,
    hS6.2.2.2.2.2.1.trans hRecPar.1,
    hDynHCur.trans ((congrArg Acorn.Cslu.RecDyn.hCur hS6.2.2.2.2.2.2.1).trans hRecPar.2),
    hS6.2.2.2.2.2.2.2.1, hS6.2.2.2.2.2.2.2.2.1, hS6.2.2.2.2.2.2.2.2.2.1,
    hS6.2.2.2.2.2.2.2.2.2.2, _, rfl, rfl⟩

set_option maxRecDepth 8192 in
private theorem csluTwoStepBias_eval :
    let bInit := ((Acorn.R2A2Cap.admit32 (Portable.ln Acorn.R2A2Cap.defaultAlphaInitBias)).add
      (Acorn.R2A2Cap.admit32 .zero)).saturate
      Acorn.R2A2Cap.defaultBetaMin (Portable.ln Acorn.R2A2Cap.defaultEtaBias)
    let b0 := ((Acorn.R2A2Cap.admit32 bInit).add (Acorn.R2A2Cap.admit32 .zero)).saturate
      Acorn.R2A2Cap.defaultBetaMin (Portable.ln Acorn.R2A2Cap.defaultEtaBias)
    let a0 := Acorn.R2A2Cap.stepSize32 b0
    let eff :=
      if Acorn.R2A2Cap.defaultEtaBias.less a0 then
        Acorn.R2A2Cap.admit32
          (a0.mul (Acorn.R2A2Cap.admit32 (Acorn.R2A2Cap.defaultEtaBias.div a0)))
      else a0
    (Binary32.zero.add (eff.mul Binary32.one)).saturate
      Acorn.R2A2Cap.defaultWeightBound.negate Acorn.R2A2Cap.defaultWeightBound =
    Acorn.R2A2Cap.twoStepBiasNewConst := by
  decide

private theorem csluLearnFromPrev_wBias_any {w : WireInterface} (state : Acorn.Cslu.CsluState w)
    (pr : Acorn.Cslu.CsluPrevRecord w.iface.maxActions.word.toNat) (qAct : Binary32)
    (hCfg : state.cfg = Acorn.Cslu.Config.forWire w)
    (hBeta : Acorn.R2A2Cap.getB32 state.head.betaBias pr.base.action.val =
      Acorn.R2A2Cap.updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg .bias
        (Portable.ln Acorn.R2A2Cap.defaultAlphaInitBias) .zero)
    (hH : Acorn.R2A2Cap.getB32 state.head.hBias pr.base.action.val = .zero)
    (hV : Acorn.R2A2Cap.getB32 state.head.vBias pr.base.action.val = .zero)
    (hW : Acorn.R2A2Cap.getB32 state.head.wBias pr.base.action.val = .zero)
    (hQA : CsluIsZero32 qAct) (hQV : CsluIsZero32 pr.base.qVal) :
    (Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultProposerOps
      state pr Binary32.one qAct).val.head.wBias =
      Acorn.R2A2Cap.setB32 state.head.wBias pr.base.action.val
        Acorn.R2A2Cap.twoStepBiasNewConst := by
  have hTd : (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (Binary32.one.add (((Acorn.Cslu.Config.forWire w).baseCfg.gamma.mul qAct).sub
        pr.base.qVal))).project Acorn.Cslu.defaultTdClip = Binary32.one := by
    change (Acorn.R2A2Cap.admit32
      (Binary32.one.add ((Acorn.R2A2Cap.defaultGamma.mul qAct).sub pr.base.qVal))).project
      Acorn.Cslu.defaultTdClip = Binary32.one
    rcases AcornVerif.Intent.CsluImplementation.Internal.zero_or_negZero_of_numerical_eq_zero
      qAct hQA.1 hQA.2 with h1 | h1 <;>
    rcases AcornVerif.Intent.CsluImplementation.Internal.zero_or_negZero_of_numerical_eq_zero
      pr.base.qVal hQV.1 hQV.2 with h2 | h2 <;>
    (rw [h1, h2]; decide)
  have hDb : Acorn.R2A2Cap.computeDb
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
      (Acorn.Cslu.Config.forWire w).baseCfg Binary32.one Binary32.one .zero .zero =
      (.zero, .zero) := by
    have hBase :
        (Acorn.Cslu.Config.forWire w).baseCfg.lambdaV = Acorn.R2A2Cap.defaultLambdaV ∧
        (Acorn.Cslu.Config.forWire w).baseCfg.oneMinusLambdaV =
          Acorn.R2A2Cap.defaultOneMinusLambdaV ∧
        (Acorn.Cslu.Config.forWire w).baseCfg.normMin = Acorn.R2A2Cap.defaultNormMin ∧
        (Acorn.Cslu.Config.forWire w).baseCfg.metaStep = Acorn.R2A2Cap.defaultMetaStep ∧
        (Acorn.Cslu.Config.forWire w).baseCfg.itoKappa = Acorn.R2A2Cap.defaultItoKappa :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    unfold Acorn.R2A2Cap.computeDb Acorn.R2A2Cap.maxEmaUpdate Acorn.R2A2Cap.maxEmaNorm
      Acorn.R2A2Cap.admitOp Acorn.Cslu.r2a2OpsFor
    dsimp only [Acorn.Cslu.defaultCsluOps]
    rw [hBase.1, hBase.2.1, hBase.2.2.1, hBase.2.2.2.1, hBase.2.2.2.2]
    decide
  have hBMin : (Acorn.Cslu.Config.forWire w).baseCfg.betaMin = Acorn.R2A2Cap.defaultBetaMin := rfl
  have hBMax : (Acorn.Cslu.Config.forWire w).baseCfg.betaMaxOf .bias =
      Portable.ln Acorn.R2A2Cap.defaultEtaBias :=
    AcornVerif.Intent.R2A2CapImplementation.Internal.forWire_betaMaxOf_bias w
  have hBetaEq : ∀ x y,
      Acorn.R2A2Cap.updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg .bias x y =
      ((Acorn.R2A2Cap.admit32 x).add (Acorn.R2A2Cap.admit32 y)).saturate
        Acorn.R2A2Cap.defaultBetaMin (Portable.ln Acorn.R2A2Cap.defaultEtaBias) := by
    intro x y; unfold Acorn.R2A2Cap.updateBeta32; rw [hBMin, hBMax]
  unfold Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.updateReadoutCsluCosted
  simp only [Acorn.R2A2Cap.costedBind_val, CostedWith.op_val, hCfg, hTd, hBeta, hH, hV, hW,
    hDb, hBetaEq]
  have hAd : ∀ x : Binary32,
      Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps x = Acorn.R2A2Cap.admit32 x := fun _ => rfl
  have hWb : (Acorn.Cslu.Config.forWire w).baseCfg.weightBound =
      Acorn.R2A2Cap.defaultWeightBound := rfl
  have hEb : (Acorn.Cslu.Config.forWire w).baseCfg.etaBias = Acorn.R2A2Cap.defaultEtaBias := rfl
  simp only [hAd, hWb, hEb]
  refine congrArg (Acorn.R2A2Cap.setB32 state.head.wBias pr.base.action.val) ?_
  rw [apply_ite Prod.snd]
  exact csluTwoStepBias_eval

private theorem csluInitialWith_fields_any (ops : Acorn.Cslu.CsluOps) (w : WireInterface)
    (cfg : Acorn.Cslu.Config) (seed : UInt64) :
    let s0 := Acorn.Cslu.CsluState.initialWith ops w cfg seed
    s0.stepCount = 0 ∧
    s0.prev = none ∧
    s0.gtAccrualP0 = .zero ∧
    s0.gtAccrualP1 = .zero ∧
    s0.sigmaR = .zero ∧
    s0.mem.params.bv = Array.replicate cfg.memUnits .zero ∧
    s0.mem.params.wv = Array.replicate (cfg.memUnits * cfg.sparseFanIn) .zero ∧
    s0.mem.dyn.hCur = Array.replicate cfg.memUnits .zero ∧
    s0.sparse.gateB = Array.replicate cfg.baseCfg.bankSize .zero ∧
    s0.head.wLin = Array.replicate (w.iface.maxActions.word.toNat * cfg.baseCfg.obsDim) .zero ∧
    s0.head.wBias = Array.replicate w.iface.maxActions.word.toNat .zero ∧
    s0.head.hBias = Array.replicate w.iface.maxActions.word.toNat .zero ∧
    s0.head.vBias = Array.replicate w.iface.maxActions.word.toNat .zero ∧
    s0.head.betaBias = Array.replicate w.iface.maxActions.word.toNat
      (Acorn.R2A2Cap.updateBetaOp (Acorn.Cslu.r2a2OpsFor ops cfg) cfg.baseCfg .bias
        (Portable.ln cfg.baseCfg.alphaInitBias) .zero) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem csluStep_twoStep_step0_any (w : WireInterface) (c0 : Acorn.Cslu.WireState w)
    (p0 : PolyPercept w.iface)
    (hc0Cfg : c0.cfg = Acorn.Cslu.Config.forWire w)
    (hc0Step : c0.stepCount = 0)
    (hc0Prev : c0.prev = none)
    (hc0P0 : c0.gtAccrualP0 = .zero)
    (hc0P1 : c0.gtAccrualP1 = .zero)
    (hc0Sig : c0.sigmaR = .zero)
    (hc0Bv : ∀ i, Acorn.R2A2Cap.getB32 c0.mem.params.bv i = .zero)
    (hc0Wv : ∀ i, Acorn.R2A2Cap.getB32 c0.mem.params.wv i = .zero)
    (hc0HCur : ∀ i, CsluIsZero32 (Acorn.R2A2Cap.getB32 c0.mem.dyn.hCur i))
    (hc0GateB : ∀ u, Acorn.R2A2Cap.getB32 c0.sparse.gateB u = .zero)
    (hc0WBias : ∀ a, Acorn.R2A2Cap.getB32 c0.head.wBias a = .zero)
    (hc0WLin : ∀ i, Acorn.R2A2Cap.getB32 c0.head.wLin i = .zero)
    (hc0WNlP0 : ∀ a u, u < c0.cfg.baseCfg.bankSize / 2 →
      Acorn.R2A2Cap.getB32 c0.head.wNl (a * c0.cfg.baseCfg.bankSize + u) = .zero)
    (hc0WNlF : ∀ i, (Acorn.R2A2Cap.getB32 c0.head.wNl i).Finite)
    (hc0WMemF : ∀ i, (Acorn.R2A2Cap.getB32 c0.memHead.wMem i).Finite)
    (hc0GwF : ∀ i, (Acorn.R2A2Cap.getB32 c0.cross.gateWMem i).Finite) :
    let c1 := (Acorn.Cslu.csluStep w c0 p0).2
    c1.cfg = Acorn.Cslu.Config.forWire w ∧ c1.head = c0.head ∧ c1.memHead = c0.memHead ∧
      c1.sparse = c0.sparse ∧ c1.cross = c0.cross ∧ c1.mem.params = c0.mem.params ∧
      (∀ j, CsluIsZero32 (Acorn.R2A2Cap.getB32 c1.mem.dyn.hCur j)) ∧
      c1.sigmaR = .zero ∧ c1.gtAccrualP0 = .zero ∧ c1.gtAccrualP1 = .zero ∧
      c1.stepCount = 1 ∧ ∃ pr1, c1.prev = some pr1 ∧ CsluIsZero32 pr1.base.qVal := by
  dsimp only
  rw [← Acorn.Cslu.csluStepCosted_val, Acorn.Cslu.csluStepCosted_eq,
    Acorn.Cslu.csluStepCostedWith_eq]
  simp only [Acorn.R2A2Cap.costedBind_val, CostedWith.op_val, CostedWith.ite_val,
    CostedWith.pure_val, Acorn.R2A2Cap.firstLegalCosted_val]
  unfold Acorn.Cslu.stepCoreCsluCosted
  simp only [Acorn.R2A2Cap.costedBind_val, CostedWith.ite_val, CostedWith.pure_val,
    Acorn.R2A2Cap.firstLegalCosted_val]
  set obs0 := (Acorn.R2A2Cap.encodeObsCosted
    (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps c0.cfg) c0.cfg.baseCfg p0.obs).val
  set fwdRec0 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps c0.cfg c0.mem obs0).val
  have hH0 := csluRecForward_isZero_anyObs c0.cfg c0.mem obs0 hc0Bv hc0Wv hc0HCur
  set fwdB0 := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps c0 obs0
    fwdRec0.2.2).val
  have hF0 := csluForwardBank_isZero_pool1 c0 obs0 fwdRec0.2.2 hc0GateB hc0GwF hH0
  set qVals0 := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps c0 obs0 fwdB0.1
    fwdRec0.2.2).val
  have hQ0 := csluEvalQValues_isZero_anyObs c0 obs0 fwdB0.1 fwdRec0.2.2 hc0WBias hc0WLin
    hc0WNlP0 hc0WNlF hF0 hc0WMemF hH0
  set sel0 := (Acorn.R2A2Cap.selectActionRawCosted
    (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps c0.cfg) c0.cfg.baseCfg qVals0
    p0.available c0.actRng).val
  set act0 := if p0.available.allowed[sel0.1] = true then sel0.1 else p0.available.firstLegal
  have hUpd0 : (Acorn.Cslu.stepCoreUpdateCsluCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps w c0 obs0 fwdRec0.1 fwdRec0.2.1 fwdRec0.2.2 fwdB0.1
      fwdB0.2.1 fwdB0.2.2 act0 (Acorn.R2A2Cap.getB32 qVals0 act0.val) sel0.2
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p0.reward)).val =
    (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultProposerOps w
      { c0 with actRng := sel0.2 } obs0 fwdRec0.1 fwdRec0.2.1 fwdRec0.2.2 fwdB0.1 fwdB0.2.1
      fwdB0.2.2 act0 (Acorn.R2A2Cap.getB32 qVals0 act0.val)).val := by
    unfold Acorn.Cslu.stepCoreUpdateCsluCosted
    rw [Acorn.R2A2Cap.costedBind_val, hc0Prev, CostedWith.pure_val]
  rw [hUpd0]
  have hPost0 := csluStepPostLearn_early_any { c0 with actRng := sel0.2 } obs0 fwdRec0.1
    fwdRec0.2.1 fwdRec0.2.2 fwdB0.1 fwdB0.2.1 fwdB0.2.2 act0
    (Acorn.R2A2Cap.getB32 qVals0 act0.val) hc0Cfg (by change c0.stepCount + 1 < 128; omega)
    hc0P0 hc0P1
  rcases hPost0 with ⟨_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, pr1, hPr, hQV⟩
  exact ⟨hc0Cfg, h2, h3, h4, h5, h6, fun j => by rw [h7]; exact hH0 j,
    h8.trans hc0Sig, h9, h10, h11.trans (by rw [hc0Step]), pr1, hPr, by rw [hQV]; exact hQ0 _⟩

private theorem csluStepUpdate_some_val {w : WireInterface} (s : Acorn.Cslu.CsluState w)
    (obs fwdG fwdV fwdHNext feats pPre qPre : Array Binary32)
    (act : Fin w.iface.maxActions.word.toNat) (qAct : Binary32)
    (rng1 : Acorn.Rng.Xoshiro256) (rew : Binary32)
    (pr1 : Acorn.Cslu.CsluPrevRecord w.iface.maxActions.word.toNat) (hSome : s.prev = some pr1)
    (hRn : Acorn.R2A2Cap.applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
      s.cfg.baseCfg s.sigmaR rew = (Binary32.one, Binary32.one)) :
    (Acorn.Cslu.stepCoreUpdateCsluCosted Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultProposerOps w s
      obs fwdG fwdV fwdHNext feats pPre qPre act qAct rng1 rew).val =
    (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultProposerOps w
      (Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultProposerOps
        { s with actRng := rng1, sigmaR := Binary32.one } pr1 Binary32.one qAct).val
      obs fwdG fwdV fwdHNext feats pPre qPre act qAct).val := by
  unfold Acorn.Cslu.stepCoreUpdateCsluCosted
  rw [Acorn.R2A2Cap.costedBind_val, hSome]
  simp only [Acorn.R2A2Cap.costedBind_val, CostedWith.op_val, hRn]

private theorem csluStep_twoStep_step1_any (w : WireInterface) (c1 : Acorn.Cslu.WireState w)
    (p1 : PolyPercept w.iface) (pr1 : Acorn.Cslu.CsluPrevRecord w.iface.maxActions.word.toNat)
    (hRew1 : p1.reward = Binary32.one)
    (hc1Cfg : c1.cfg = Acorn.Cslu.Config.forWire w)
    (hc1Step : c1.stepCount = 1)
    (hc1Prev : c1.prev = some pr1)
    (hc1P0 : c1.gtAccrualP0 = .zero)
    (hc1P1 : c1.gtAccrualP1 = .zero)
    (hc1Sig : c1.sigmaR = .zero)
    (hc1Bv : ∀ i, Acorn.R2A2Cap.getB32 c1.mem.params.bv i = .zero)
    (hc1Wv : ∀ i, Acorn.R2A2Cap.getB32 c1.mem.params.wv i = .zero)
    (hc1HCur : ∀ i, CsluIsZero32 (Acorn.R2A2Cap.getB32 c1.mem.dyn.hCur i))
    (hc1GateB : ∀ u, Acorn.R2A2Cap.getB32 c1.sparse.gateB u = .zero)
    (hc1WBias : ∀ a, Acorn.R2A2Cap.getB32 c1.head.wBias a = .zero)
    (hc1HBias : ∀ a, Acorn.R2A2Cap.getB32 c1.head.hBias a = .zero)
    (hc1VBias : ∀ a, Acorn.R2A2Cap.getB32 c1.head.vBias a = .zero)
    (hc1BetaBias : Acorn.R2A2Cap.getB32 c1.head.betaBias pr1.base.action.val =
      Acorn.R2A2Cap.updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg .bias
        (Portable.ln Acorn.R2A2Cap.defaultAlphaInitBias) .zero)
    (hc1WLin : ∀ i, Acorn.R2A2Cap.getB32 c1.head.wLin i = .zero)
    (hc1WNlP0 : ∀ a u, u < c1.cfg.baseCfg.bankSize / 2 →
      Acorn.R2A2Cap.getB32 c1.head.wNl (a * c1.cfg.baseCfg.bankSize + u) = .zero)
    (hc1WNlF : ∀ i, (Acorn.R2A2Cap.getB32 c1.head.wNl i).Finite)
    (hc1WMemF : ∀ i, (Acorn.R2A2Cap.getB32 c1.memHead.wMem i).Finite)
    (hc1GwF : ∀ i, (Acorn.R2A2Cap.getB32 c1.cross.gateWMem i).Finite)
    (hpr1Q : CsluIsZero32 pr1.base.qVal) :
    (Acorn.Cslu.csluStep w c1 p1).2.head.wBias =
      Acorn.R2A2Cap.setB32 c1.head.wBias pr1.base.action.val
        Acorn.R2A2Cap.twoStepBiasNewConst := by
  rw [← Acorn.Cslu.csluStepCosted_val, Acorn.Cslu.csluStepCosted_eq,
    Acorn.Cslu.csluStepCostedWith_eq]
  simp only [Acorn.R2A2Cap.costedBind_val, CostedWith.op_val, CostedWith.ite_val,
    CostedWith.pure_val, Acorn.R2A2Cap.firstLegalCosted_val]
  unfold Acorn.Cslu.stepCoreCsluCosted
  simp only [Acorn.R2A2Cap.costedBind_val, CostedWith.ite_val, CostedWith.pure_val,
    Acorn.R2A2Cap.firstLegalCosted_val]
  obtain ⟨obs1, hObs1⟩ : ∃ x, x = (Acorn.R2A2Cap.encodeObsCosted
    (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps c1.cfg) c1.cfg.baseCfg p1.obs).val := ⟨_, rfl⟩
  rw [← hObs1]
  obtain ⟨fwdRec1, hFwdRec1⟩ : ∃ x, x =
    (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps c1.cfg c1.mem obs1).val := ⟨_, rfl⟩
  rw [← hFwdRec1]
  have hH1 : ∀ j, CsluIsZero32 (Acorn.R2A2Cap.getB32 fwdRec1.2.2 j) := by
    rw [hFwdRec1]; exact csluRecForward_isZero_anyObs c1.cfg c1.mem obs1 hc1Bv hc1Wv hc1HCur
  obtain ⟨fwdB1, hFwdB1⟩ : ∃ x, x =
    (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps c1 obs1 fwdRec1.2.2).val := ⟨_, rfl⟩
  rw [← hFwdB1]
  have hF1 : ∀ u, c1.cfg.baseCfg.bankSize / 2 ≤ u →
      CsluIsZero32 (Acorn.R2A2Cap.getB32 fwdB1.1 u) := by
    rw [hFwdB1]; exact csluForwardBank_isZero_pool1 c1 obs1 fwdRec1.2.2 hc1GateB hc1GwF hH1
  obtain ⟨qVals1, hQVals1⟩ : ∃ x, x =
    (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps c1 obs1 fwdB1.1
      fwdRec1.2.2).val := ⟨_, rfl⟩
  rw [← hQVals1]
  have hQ1 : ∀ idx, CsluIsZero32 (Acorn.R2A2Cap.getB32 qVals1 idx) := by
    rw [hQVals1]
    exact csluEvalQValues_isZero_anyObs c1 obs1 fwdB1.1 fwdRec1.2.2 hc1WBias hc1WLin
      hc1WNlP0 hc1WNlF hF1 hc1WMemF hH1
  obtain ⟨sel1, hSel1⟩ : ∃ x, x = (Acorn.R2A2Cap.selectActionRawCosted
    (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps c1.cfg) c1.cfg.baseCfg qVals1
    p1.available c1.actRng).val := ⟨_, rfl⟩
  rw [← hSel1]
  obtain ⟨act1, hAct1⟩ : ∃ x, x =
    (if p1.available.allowed[sel1.1] = true then sel1.1 else p1.available.firstLegal) := ⟨_, rfl⟩
  rw [← hAct1]
  have hAdOne : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p1.reward = Binary32.one := by
    rw [hRew1]; unfold Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps; decide
  have hRnOne : Acorn.R2A2Cap.applyRewNorm
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps c1.cfg) c1.cfg.baseCfg c1.sigmaR
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p1.reward) =
      (Binary32.one, Binary32.one) := by
    have hOps : ∀ (cfg : Acorn.Cslu.Config) (bCfg : Acorn.R2A2Cap.Config) (s r : Binary32),
        Acorn.R2A2Cap.applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) bCfg s r =
          Acorn.R2A2Cap.applyRewNorm Acorn.R2A2Cap.defaultR2A2CapOps bCfg s r :=
      fun _ _ _ _ => rfl
    have hBaseCfg : (Acorn.Cslu.Config.forWire w).baseCfg = Acorn.R2A2Cap.Config.forWire w := rfl
    rw [hc1Cfg, hc1Sig, hAdOne, hOps, hBaseCfg]
    exact (AcornVerif.Intent.R2A2CapImplementation.applyRewNorm_unit_from_zero w).1
  rw [csluStepUpdate_some_val c1 obs1 fwdRec1.1 fwdRec1.2.1 fwdRec1.2.2 fwdB1.1 fwdB1.2.1
    fwdB1.2.2 act1 (Acorn.R2A2Cap.getB32 qVals1 act1.val) sel1.2
    (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p1.reward) pr1 hc1Prev hRnOne]
  obtain ⟨st2, hSt2⟩ : ∃ x, x = (Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.defaultCsluOps
    Acorn.Cslu.defaultProposerOps { c1 with actRng := sel1.2, sigmaR := Binary32.one }
    pr1 Binary32.one (Acorn.R2A2Cap.getB32 qVals1 act1.val)).val := ⟨_, rfl⟩
  rw [← hSt2]
  have hSt2Info : st2.cfg = Acorn.Cslu.Config.forWire w ∧ st2.stepCount = 1 ∧
      st2.gtAccrualP0 = .zero ∧ st2.gtAccrualP1 = .zero := by
    rw [hSt2]; unfold Acorn.Cslu.learnFromPrevCsluCosted
    simp only [Acorn.R2A2Cap.costedBind_val, CostedWith.op_val]
    exact ⟨hc1Cfg, hc1Step, hc1P0, hc1P1⟩
  have hPost2 := csluStepPostLearn_early_any st2 obs1 fwdRec1.1 fwdRec1.2.1 fwdRec1.2.2
    fwdB1.1 fwdB1.2.1 fwdB1.2.2 act1 (Acorn.R2A2Cap.getB32 qVals1 act1.val)
    hSt2Info.1 (by rw [hSt2Info.2.1]; decide) hSt2Info.2.2.1 hSt2Info.2.2.2
  rw [hPost2.2.1, hSt2]
  exact csluLearnFromPrev_wBias_any { c1 with actRng := sel1.2, sigmaR := Binary32.one } pr1
    (Acorn.R2A2Cap.getB32 qVals1 act1.val) hc1Cfg hc1BetaBias (hc1HBias _) (hc1VBias _)
    (hc1WBias _) (hQ1 _) hpr1Q

private theorem csluWireFactory_twoStep_wBias_anyObs (w : WireInterface) (seed : UInt64)
    (p0 p1 : PolyPercept w.iface) (hRew1 : p1.reward = Binary32.one) :
    let c0 := Acorn.Cslu.csluWireFactory.init w seed
    let c1 := (Acorn.Cslu.csluWireFactory.step w c0 p0).2
    let c2 := (Acorn.Cslu.csluWireFactory.step w c1 p1).2
    c2.head.wBias ≠ c1.head.wBias := by
  intro c0 c1 c2 hEq
  have hc0Eq : c0 = Acorn.Cslu.CsluState.initialWith Acorn.Cslu.defaultCsluOps w
      (Acorn.Cslu.Config.forWire w) seed := Acorn.Cslu.csluWireFactory_init_eq w seed
  have hc0Wf : Acorn.Cslu.WellFormedState w c0 := Acorn.Cslu.csluWireInit_wellFormed w seed
  have hc0Cfg : c0.cfg = Acorn.Cslu.Config.forWire w := Acorn.Cslu.csluWireFactory_init_cfg w seed
  have hInit := csluInitialWith_fields_any Acorn.Cslu.defaultCsluOps w
    (Acorn.Cslu.Config.forWire w) seed
  rw [← hc0Eq] at hInit
  rcases hInit with ⟨hc0Step, hc0Prev, hc0P0, hc0P1, hc0Sig, hc0BvArr, hc0WvArr, hc0HCurArr,
    hc0GateBArr, hc0WLinArr, hc0WBiasArr, hc0HBiasArr, hc0VBiasArr, hc0BetaBiasArr⟩
  have hArrFin : ∀ arr, Acorn.R2A2Cap.ArrayAll (fun x : Binary32 => x.Finite) arr →
      ∀ i, (Acorn.R2A2Cap.getB32 arr i).Finite := fun arr hAll i => by
    unfold Acorn.R2A2Cap.getB32
    split
    · exact hAll i ‹_›
    · decide
  have hRepZ : ∀ n i, Acorn.R2A2Cap.getB32 (Array.replicate n Binary32.zero) i = .zero :=
    fun n i => by unfold Acorn.R2A2Cap.getB32; split <;> simp
  have hc0Bv : ∀ i, Acorn.R2A2Cap.getB32 c0.mem.params.bv i = .zero := fun i => by
    rw [hc0BvArr]; exact hRepZ _ i
  have hc0Wv : ∀ i, Acorn.R2A2Cap.getB32 c0.mem.params.wv i = .zero := fun i => by
    rw [hc0WvArr]; exact hRepZ _ i
  have hc0HCur : ∀ i, CsluIsZero32 (Acorn.R2A2Cap.getB32 c0.mem.dyn.hCur i) := fun i => by
    rw [hc0HCurArr, hRepZ]; exact csluIsZero32_zero
  have hc0GateB : ∀ u, Acorn.R2A2Cap.getB32 c0.sparse.gateB u = .zero := fun u => by
    rw [hc0GateBArr]; exact hRepZ _ u
  have hc0WBias : ∀ a, Acorn.R2A2Cap.getB32 c0.head.wBias a = .zero := fun a => by
    rw [hc0WBiasArr]; exact hRepZ _ a
  have hc0HBias : ∀ a, Acorn.R2A2Cap.getB32 c0.head.hBias a = .zero := fun a => by
    rw [hc0HBiasArr]; exact hRepZ _ a
  have hc0VBias : ∀ a, Acorn.R2A2Cap.getB32 c0.head.vBias a = .zero := fun a => by
    rw [hc0VBiasArr]; exact hRepZ _ a
  have hc0WLin : ∀ i, Acorn.R2A2Cap.getB32 c0.head.wLin i = .zero := fun i => by
    rw [hc0WLinArr]; exact hRepZ _ i
  have hc0WNlP0 : ∀ a u, u < c0.cfg.baseCfg.bankSize / 2 →
      Acorn.R2A2Cap.getB32 c0.head.wNl (a * c0.cfg.baseCfg.bankSize + u) = .zero := fun a u hU => by
    rw [hc0Cfg] at hU ⊢
    have hBank : (Acorn.Cslu.Config.forWire w).baseCfg.bankSize = 64 := rfl
    have hU32 : u < 32 := by rw [hBank] at hU; omega
    rw [hc0Eq]
    change Acorn.R2A2Cap.getB32
      (Acorn.Cslu.initPool1WNl Acorn.Cslu.defaultCsluOps _ (Acorn.Cslu.Config.forWire w)
        w.iface.maxActions.word.toNat _).1.wNl
      (a * (Acorn.Cslu.Config.forWire w).baseCfg.bankSize + u) = .zero
    rw [csluInitPool1WNl_preserves_pool0 _ _ _ _ _ a u hBank hU32]
    exact hRepZ _ _
  have hc0BetaBias : ∀ a < w.iface.maxActions.word.toNat,
      Acorn.R2A2Cap.getB32 c0.head.betaBias a =
        Acorn.R2A2Cap.updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg .bias
          (Portable.ln Acorn.R2A2Cap.defaultAlphaInitBias) .zero := fun a ha => by
    have hAlpha : (Acorn.Cslu.Config.forWire w).baseCfg.alphaInitBias =
        Acorn.R2A2Cap.defaultAlphaInitBias := rfl
    have hUpd : ∀ (cfg : Acorn.Cslu.Config) (bCfg : Acorn.R2A2Cap.Config)
        (k : Acorn.R2A2Cap.Block) (b db : Binary32),
        Acorn.R2A2Cap.updateBetaOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg)
          bCfg k b db = Acorn.R2A2Cap.updateBeta32 bCfg k b db := fun _ _ _ _ _ => rfl
    rw [hc0BetaBiasArr, hAlpha, hUpd]
    unfold Acorn.R2A2Cap.getB32
    simp [ha]
  have hc0WNlF : ∀ i, (Acorn.R2A2Cap.getB32 c0.head.wNl i).Finite :=
    hArrFin _ hc0Wf.headWf.wNlFinite
  have hc0WMemF : ∀ i, (Acorn.R2A2Cap.getB32 c0.memHead.wMem i).Finite :=
    hArrFin _ hc0Wf.memHeadWf.wMemFinite
  have hc0GwF : ∀ i, (Acorn.R2A2Cap.getB32 c0.cross.gateWMem i).Finite :=
    hArrFin _ hc0Wf.crossWf.gateWMemFinite
  have hc1StepEq : c1 = (Acorn.Cslu.csluStep w c0 p0).2 := by
    dsimp only [c1]; rw [Acorn.Cslu.csluWireFactory_step_eq]
  have hc2StepEq : c2 = (Acorn.Cslu.csluStep w c1 p1).2 := by
    dsimp only [c2]; rw [Acorn.Cslu.csluWireFactory_step_eq]
  have hStep0 := csluStep_twoStep_step0_any w c0 p0 hc0Cfg hc0Step hc0Prev hc0P0 hc0P1 hc0Sig
    hc0Bv hc0Wv hc0HCur hc0GateB hc0WBias hc0WLin hc0WNlP0 hc0WNlF hc0WMemF hc0GwF
  rw [← hc1StepEq] at hStep0
  rcases hStep0 with ⟨hc1Cfg, hc1Head, hc1MemHead, hc1Sparse, hc1Cross, hc1Params, hc1HCur,
    hc1Sig, hc1P0, hc1P1, hc1Step, pr1, hc1Prev, hpr1Q⟩
  have hc2Bias : c2.head.wBias =
      Acorn.R2A2Cap.setB32 c1.head.wBias pr1.base.action.val
        Acorn.R2A2Cap.twoStepBiasNewConst := by
    rw [hc2StepEq]
    exact csluStep_twoStep_step1_any w c1 p1 pr1 hRew1 hc1Cfg hc1Step hc1Prev hc1P0 hc1P1 hc1Sig
      (fun i => by rw [hc1Params]; exact hc0Bv i)
      (fun i => by rw [hc1Params]; exact hc0Wv i) hc1HCur
      (fun u => by rw [hc1Sparse]; exact hc0GateB u)
      (fun a => by rw [hc1Head]; exact hc0WBias a)
      (fun a => by rw [hc1Head]; exact hc0HBias a)
      (fun a => by rw [hc1Head]; exact hc0VBias a)
      (by rw [hc1Head]; exact hc0BetaBias _ pr1.base.action.isLt)
      (fun i => by rw [hc1Head]; exact hc0WLin i)
      (fun a u hU => by
        rw [hc1Head, hc1Cfg, ← hc0Cfg]
        exact hc0WNlP0 a u (by rw [hc0Cfg, ← hc1Cfg]; exact hU))
      (fun i => by rw [hc1Head]; exact hc0WNlF i)
      (fun i => by rw [hc1MemHead]; exact hc0WMemF i)
      (fun i => by rw [hc1Cross]; exact hc0GwF i) hpr1Q
  have hSz : c1.head.wBias.size = w.iface.maxActions.word.toNat := by
    rw [hc1Head, hc0WBiasArr]; exact Array.size_replicate
  have hLt : pr1.base.action.val < c1.head.wBias.size := by rw [hSz]; exact pr1.base.action.isLt
  have hAt := congrArg (fun a => a[pr1.base.action.val]?) hEq
  rw [hc2Bias, Array.getElem?_eq_getElem hLt] at hAt
  have hZ : c1.head.wBias[pr1.base.action.val]'hLt = .zero := by
    have h0 := hc0WBias pr1.base.action.val
    rw [← hc1Head] at h0
    unfold Acorn.R2A2Cap.getB32 at h0
    simpa only [dite_eq_left hLt] using h0
  rw [hZ] at hAt
  unfold Acorn.R2A2Cap.setB32 at hAt
  simp only [hLt, ↓reduceDIte, Array.getElem?_set_self] at hAt
  exact (by decide : Acorn.R2A2Cap.twoStepBiasNewConst ≠ .zero) (Option.some.inj hAt)

theorem v2WireFactory_twoStep_csluWBias_changes (w : WireInterface) (seed : UInt64)
    (p0 p1 : PolyPercept w.iface) (hRew1 : p1.reward = Binary32.one) :
    let s0 := v2WireFactory.init w seed
    let s1 := (v2WireFactory.step w s0 p0).2
    let s2 := (v2WireFactory.step w s1 p1).2
    s2.cslu.head.wBias ≠ s1.cslu.head.wBias := by
  intro s0 s1 s2 hEq
  let c0 := Acorn.Cslu.csluWireFactory.init w seed
  let c1 := (Acorn.Cslu.csluWireFactory.step w c0 p0).2
  let c2 := (Acorn.Cslu.csluWireFactory.step w c1 p1).2
  have hE0 := v2WireStep_cslu_equiv_lt16 w s0 c0 p0 (v2WireInit_cslu_equiv w seed)
    (by rw [v2WireInit_or2_stepIdx]; decide) (by rw [v2WireInit_or3_stepIdx]; decide)
  have hE1 := v2WireStep_cslu_equiv_lt16 w s1 c1 p1 hE0.2.1
    (by rw [hE0.2.2.1, v2WireInit_or2_stepIdx]; decide)
    (by rw [hE0.2.2.2, v2WireInit_or3_stepIdx]; decide)
  have hC1 : (s1.cslu.toState w).head = c1.head := hE0.2.1.headEq
  have hC2 : (s2.cslu.toState w).head = c2.head := hE1.2.1.headEq
  have hCW : c2.head.wBias = c1.head.wBias := by
    calc c2.head.wBias
      _ = (s2.cslu.toState w).head.wBias := congrArg Acorn.R2A2Cap.ReadoutParams.wBias hC2.symm
      _ = (s1.cslu.toState w).head.wBias := toState_head_wBias_congr s2.cslu s1.cslu hEq
      _ = c1.head.wBias := congrArg Acorn.R2A2Cap.ReadoutParams.wBias hC1
  exact csluWireFactory_twoStep_wBias_anyObs w seed p0 p1 hRew1 hCW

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
      have hMul := AcornVerif.V2.AgentV2SensitivityFloat.b64_mul_zero_l
        (Conversion.widen Acorn.V2.LatentActionModel.zeroWeight.value)
        (Conversion.widen (z.get idx).value) hW0F
        (Conversion.widen_finite _ (z.get idx).legal.1) hW0N
      have hAdd := AcornVerif.V2.AgentV2SensitivityFloat.b64_add_zero_r acc _ hF hMul.1 hMul.2
        (by rw [hN, abs_zero]; decide)
      exact ih _ hAdd.1 (hAdd.2.trans hN)
  exact hFold (List.finRange d) Acorn.V2.LatentActionModel.binary64Zero
    (by decide) AcornVerif.V2.AgentV2SensitivityFloat.b64_zero_num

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
  have hAff := AcornVerif.V2.AgentV2SensitivityFloat.b64_add_zero_r _ _ hDot.1 hW0F hW0N
    (by rw [hDot.2, abs_zero]; decide)
  have hNar := AcornVerif.V2.AgentV2SensitivityFloat.narrow_zero_of_num64 _
    hAff.1 (hAff.2.trans hDot.2)
  rcases AcornVerif.V2.AgentV2SensitivityFloat.b32_eq_zero_or_negZero _ hNar.1 hNar.2 with hZ | hZ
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
  obtain ⟨tr, hTr, hPl1⟩ :=
    step_planner_none cfg s0 hPrev0 p0.obs p0.reward p0.available p0.signals
  have hTrans1 : s1.planner.transitions = s0.planner.transitions := by
    rw [hStep0, hPl1]
    exact runSmdpBackups_transitions (cfg := cfg.plannerConfig) cfg.planBudget _
      (v2OptionPolicy cfg p0.available)
  obtain ⟨prev0, hPrev1⟩ : ∃ prev0 : PrevStep cfg, s1.prevStep = some prev0 :=
    ⟨_, v2WireFactory_step_prevStep w s0 p0⟩
  have hStep1 : s2 = (Acorn.V2.Agent.step cfg s1 p1.obs p1.reward p1.available p1.signals).2.1 :=
    congrArg Prod.snd ((v2WireFactory_step_eq w s1 p1).trans (v2WireStep_eq_step w s1 p1))
  obtain ⟨_, trEv, hPl2⟩ :=
    step_some_planner cfg s1 prev0 hPrev1 p1.obs p1.reward p1.available p1.signals
  have hTrans2 :
      s2.planner.transitions =
        s1.planner.transitions.set prev0.action.val
          (((s1.planner.transitions.get prev0.action).updateCosted cfg.plannerConfig.model.stepSize
            prev0.latent (encodeAndRtuLatentCosted cfg s1 p1.obs).val.zLatent
            (Bounded32.project Acorn.V2.LatentActionModel.rewardRange p1.reward)).val)
          prev0.action.isLt := by
    rw [hStep1, hPl2]
    exact smdpLearnAndPlan_transitions s1.planner (v2OptionPolicy cfg p1.available) _
  have hAct0Eq := congrArg (fun v => (v.get prev0.action).rewardBias) hEq
  rw [hTrans2] at hAct0Eq
  have hGetSet :
      ((s1.planner.transitions.set prev0.action.val
        (((s1.planner.transitions.get prev0.action).updateCosted cfg.plannerConfig.model.stepSize
          prev0.latent (encodeAndRtuLatentCosted cfg s1 p1.obs).val.zLatent
          (Bounded32.project Acorn.V2.LatentActionModel.rewardRange p1.reward)).val)
        prev0.action.isLt).get prev0.action) =
      ((s1.planner.transitions.get prev0.action).updateCosted cfg.plannerConfig.model.stepSize
        prev0.latent (encodeAndRtuLatentCosted cfg s1 p1.obs).val.zLatent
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
    (encodeAndRtuLatentCosted cfg s1 p1.obs).val.zLatent hAct0Eq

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
  have h1 := hFrozen stream 1
  have h2 := hFrozen stream 2
  have hEq :
      (v2MemoryPartition w).learned
        (v2WireFactory.step w (v2WireFactory.step w (v2WireFactory.init w seed) p0).2 p1).2 =
      (v2MemoryPartition w).learned
        (v2WireFactory.step w (v2WireFactory.init w seed) p0).2 :=
    h2.trans h1.symm
  exact v2Learned_ne_of_csluWBias_ne w _ _
    (v2WireFactory_twoStep_csluWBias_changes w seed p0 p1 rfl) hEq

theorem v2_probe_not_counterfactuallyFrozen (seed : UInt64) :
    ¬ PolyCounterfactuallyFrozen
      (v2PolyAgent AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface seed)
      (v2MemoryPartition AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface)
      (v2PolyAgent AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface seed).initial :=
  v2_not_counterfactuallyFrozen AcornVerif.V2.AgentV2Frame2.binaryProbeWireInterface seed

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
  have h1 := hFrozen stream 1
  have h2 := hFrozen stream 2
  have hEq :
      (v2MemoryPartition oneStreamWireInterface).learned
        (v2WireFactory.step oneStreamWireInterface
          (v2WireFactory.step oneStreamWireInterface
            (v2WireFactory.init oneStreamWireInterface 0) (oneStreamPerceptOf pair0)).2
          (oneStreamPerceptOf pair1)).2 =
      (v2MemoryPartition oneStreamWireInterface).learned
        (v2WireFactory.step oneStreamWireInterface
          (v2WireFactory.init oneStreamWireInterface 0) (oneStreamPerceptOf pair0)).2 :=
    h2.trans h1.symm
  have hRew1 : (oneStreamPerceptOf pair1).reward = Binary32.one := by decide
  exact v2Learned_ne_of_csluWBias_ne oneStreamWireInterface _ _
    (v2WireFactory_twoStep_csluWBias_changes oneStreamWireInterface 0
      (oneStreamPerceptOf pair0) (oneStreamPerceptOf pair1) hRew1) hEq

end AcornVerif.Intent.OneStreamImplementation
