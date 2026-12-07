module

public import AcornVerif.Intent.Decisions
public import AcornVerif.V2.AgentV2Core

@[expose] public section

namespace AcornVerif.Intent.OneStreamImplementation

open LeanIntent Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire Acorn.V2.Agent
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

def wireFactoryObservedUpdates (w : WireInterface) {W : WorldInterface.World}
    (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (factory : PolyWireFactory WireState) (m : WireState w) (pair : W.Obs × Rat) :
    List OneStream.Update :=
  let next := (factory.step w m (perceptOf pair)).2
  let isReset := m.prevStep.isSome && next.prevStep.isNone
  let resetUpdates : List OneStream.Update :=
    if isReset then [.reset] else []
  let stepDelta : Nat := (next.planner.stepsApplied - m.planner.stepsApplied).toNat
  let learnedCount : Nat :=
    if m.prevStep.isNone then
      (if next.prevStep.isSome then 1 else 0) + stepDelta
    else if next.prevStep.isNone then
      0
    else
      stepDelta
  let backupCount : Nat :=
    if isReset then 0
    else (next.planner.totalBackups - m.planner.totalBackups).toNat
  List.replicate learnedCount (.learn (.stream 0)) ++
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
  have hPrevSome : (v2WireFactory.step w m p).2.prevStep.isSome = true := by
    rw [hStepEq, hProj.2.2.2.2.2.1]; rfl
  have hPrevNone : (v2WireFactory.step w m p).2.prevStep.isNone = false := by
    rw [hStepEq, hProj.2.2.2.2.2.1]; rfl
  have hSteps : (v2WireFactory.step w m p).2.planner.stepsApplied =
      if m.prevStep.isSome then m.planner.stepsApplied + 1 else m.planner.stepsApplied := by
    rw [hStepEq]; exact hProj.2.2.2.2.2.2.1
  have hBack := v2WireFactory_step_totalBackups w m p
  have hBudgetLt : cfg.planBudget < 2 ^ 64 := by
    have hB := cfg.planBudgetBound
    unfold maxAgentPlanBudget at hB
    omega
  have hBackDelta : ((v2WireFactory.step w m p).2.planner.totalBackups -
      m.planner.totalBackups).toNat = cfg.planBudget := by
    rw [hBack, uint64_add_sub_cancel]
    exact uint64_toNat_ofNat_lt hBudgetLt
  have h1 : (1 : UInt64).toNat = 1 := rfl
  unfold wireFactoryObservedUpdates
  dsimp only [p]
  rw [hPrevNone, hPrevSome, hSteps, hBackDelta]
  cases hm : m.prevStep with
  | none =>
    simp only [Option.isSome_none, Option.isNone_none, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, uint64_sub_self, UInt64.toNat_zero, Nat.add_zero, List.replicate_one,
      List.singleton_append, List.append_nil]
    rfl
  | some prev =>
    simp only [Option.isSome_some, Option.isNone_some, Bool.true_and, Bool.false_eq_true,
      ↓reduceIte, uint64_add_sub_cancel, h1, List.replicate_one, List.singleton_append,
      List.append_nil]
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

private theorem v2_step_prevStep_isNone (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamPolyInterface) :
    (v2WireFactory.step oneStreamWireInterface m p).2.prevStep.isNone = false := by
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
  rw [hStep]

private theorem wireFactoryObservedUpdates_eq_reset_of
    (factory : PolyWireFactory WireState) (m next : WireState oneStreamWireInterface)
    (pair : oneStreamWorld.Obs × Rat)
    (hStep : (factory.step oneStreamWireInterface m (oneStreamPerceptOf pair)).2 = next)
    (hMSome : m.prevStep.isSome = true) (hNextNone : next.prevStep = none) :
    wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf factory m pair =
      [OneStream.Update.reset] := by
  have hMNone : m.prevStep.isNone = false := by
    cases h : m.prevStep <;> simp [h] at hMSome ⊢
  unfold wireFactoryObservedUpdates
  dsimp only
  rw [hStep, hMSome, hMNone, hNextNone]
  simp

private theorem wireFactoryObservedUpdates_eq_nil_of
    (factory : PolyWireFactory WireState) (m : WireState oneStreamWireInterface)
    (pair : oneStreamWorld.Obs × Rat)
    (hStep : (factory.step oneStreamWireInterface m (oneStreamPerceptOf pair)).2 = m)
    (hMSome : m.prevStep.isSome = true) :
    wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf factory m pair = [] := by
  have hMNone : m.prevStep.isNone = false := by
    cases h : m.prevStep <;> simp [h] at hMSome ⊢
  unfold wireFactoryObservedUpdates
  dsimp only
  rw [hStep, hMSome, hMNone, uint64_sub_self, uint64_sub_self]
  simp

private theorem wireFactoryObservedUpdates_not_mem_plan_of
    (factory : PolyWireFactory WireState) (m next : WireState oneStreamWireInterface)
    (pair : oneStreamWorld.Obs × Rat)
    (hStep : (factory.step oneStreamWireInterface m (oneStreamPerceptOf pair)).2 = next)
    (hMSome : m.prevStep.isSome = true) (hNextNone : next.prevStep.isNone = false)
    (hBack : next.planner.totalBackups = m.planner.totalBackups) :
    OneStream.Update.plan ∉
      wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf factory m pair := by
  intro hMem
  have hMNone : m.prevStep.isNone = false := by
    cases h : m.prevStep <;> simp [h] at hMSome ⊢
  unfold wireFactoryObservedUpdates at hMem
  dsimp only at hMem
  rw [hStep, hMSome, hMNone, hNextNone, hBack, uint64_sub_self] at hMem
  simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_zero,
    List.replicate_zero, List.append_nil, List.mem_replicate] at hMem
  exact nomatch hMem.2

private theorem learnCount_replicate_learn (d : Datum) (n : Nat) :
    learnCount (List.replicate n (OneStream.Update.learn d)) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, learnCount_cons_learn, ih]

private theorem wireFactoryObservedUpdates_learnCount_two_of
    (factory : PolyWireFactory WireState) (m next : WireState oneStreamWireInterface)
    (pair : oneStreamWorld.Obs × Rat)
    (hStep : (factory.step oneStreamWireInterface m (oneStreamPerceptOf pair)).2 = next)
    (hMSome : m.prevStep.isSome = true) (hNextNone : next.prevStep.isNone = false)
    (hSteps : next.planner.stepsApplied = m.planner.stepsApplied + 2) :
    learnCount
        (wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf factory m pair) =
      2 := by
  have hMNone : m.prevStep.isNone = false := by
    cases h : m.prevStep <;> simp [h] at hMSome ⊢
  unfold wireFactoryObservedUpdates
  dsimp only
  rw [hStep, hMSome, hMNone, hNextNone, hSteps, uint64_add_sub_cancel]
  have h2 : (2 : UInt64).toNat = 2 := rfl
  simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, h2, List.append_nil,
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

private theorem doubleLearning_step_snd_of_some (m : WireState oneStreamWireInterface)
    (p : PolyPercept oneStreamPolyInterface) (h : m.prevStep.isSome = true) :
    (doubleLearningV2WireFactory.step oneStreamWireInterface m p).2 =
      { (v2WireFactory.step oneStreamWireInterface m p).2 with
        planner := { (v2WireFactory.step oneStreamWireInterface m p).2.planner with
          stepsApplied := m.planner.stepsApplied + 2 } } := by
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
      hStep0Eq, wireFactoryObservedUpdates_v2_eq]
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
      hStep0Eq, wireFactoryObservedUpdates_v2_eq_stepReceipt]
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
    (plansOnce_step_snd_of_some out0.2 _ hM1Some)
    hM1Some (v2_step_prevStep_isNone out0.2 _) rfl hPlans1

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
    (hM1Some : out0.2.prevStep.isSome = true) :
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
  rw [wireFactoryObservedUpdates_learnCount_two_of doubleLearningV2WireFactory out0.2 _
    (oneStreamWorld.observe s1, oneStreamWorld.reward s1)
    (doubleLearning_step_snd_of_some out0.2 _ hM1Some)
    hM1Some (v2_step_prevStep_isNone out0.2 _) rfl] at hLe1
  omega

theorem oneStreamView_refutes_doubleLearning :
    ¬ oneStreamDeliverable.record.Meets (oneStreamView doubleLearningV2WireFactory) :=
  oneStreamView_refutes_doubleLearning_aux
    (v2WireFactory.init oneStreamWireInterface 0)
    (v2WireFactory.step oneStreamWireInterface (v2WireFactory.init oneStreamWireInterface 0)
      (oneStreamPerceptOf (oneStreamWorld.observe oneStreamWorld.start,
        oneStreamWorld.reward oneStreamWorld.start)))
    rfl init_prevStep_none rfl (v2_step_prevStep_isSome _ _)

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
  have hOutNone : out.2.prevStep.isNone = false := by
    have hStepEq : out = v2WireStep oneStreamWireInterface m p :=
      v2WireFactory_step_eq oneStreamWireInterface m p
    have hProj := v2WireStep_uniform_projection oneStreamWireInterface m p
    rw [hStepEq, hProj.2.2.2.2.2.1]
    rfl
  have hStep : (fakePlanDecrementV2WireFactory.step oneStreamWireInterface m p).2 =
      { out.2 with
        planner := { out.2.planner with totalBackups := m.planner.totalBackups - 1 } } := by
    simp [fakePlanDecrementV2WireFactory, hMSome, out]
  have hUpsGe : 2 ^ 64 - 1 ≤
      (wireFactoryObservedUpdates oneStreamWireInterface oneStreamPerceptOf
        fakePlanDecrementV2WireFactory m (s, oneStreamWorld.reward s)).length := by
    unfold wireFactoryObservedUpdates
    dsimp only
    rw [hStep]
    dsimp only
    rw [hOutNone, Bool.and_false, uint64_sub_one_sub_self]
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

end AcornVerif.Intent.OneStreamImplementation
