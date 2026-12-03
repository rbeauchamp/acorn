module

public import AcornContractsVerif.Comparators
public import AcornVerif.CurrentFirstChoice
public import AcornVerif.CurrentHostLoop
public import AcornContractsVerif.KernelPersistence

@[expose] public section

namespace AcornVerif.Targets.ExecutedKeepsOnly
open Acorn Acorn.Features Acorn.Handcrafted Acorn.Composition
open AcornVerif.Kernel AcornVerif.Comparators
open AcornVerif.CurrentGridWorld AcornVerif.CurrentAccounting AcornVerif.CurrentHostLoop
open AcornVerif.CurrentFirstCredit

variable {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
  {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}

structure ExecutedLearned (interface : Interface) (profile : FeatureProfile)
    (config : Features.Config) (criterion : Criterion) (dimension : Dimension) where
  runtime : FeatureRuntime interface.symbols interface.actions config criterion dimension
    interface.layout (OptionActivation (profile.mode != .frozen))
    (CommittedRun interface.actions (profile.mode != .frozen))
    (Option (TemporalDecision interface.actions))
  credit : PrimitiveCredit
  creditMatches : creditKind credit = profile.credit
  average : AverageRewardTracker
  rate : RateState profile.rate

def executedLearnedOf (state : Agent interface profile config criterion dimension planning) :
    ExecutedLearned interface profile config criterion dimension where
  runtime := state.control.runtime
  credit := state.control.credit
  creditMatches := state.control.creditMatches
  average := state.control.average
  rate := state.control.rate

def executedControlOf (learned : ExecutedLearned interface profile config criterion dimension)
    (lifetime : Lifetime.Stats interface.layout) :
    TemporalControl interface profile config criterion dimension where
  runtime := learned.runtime
  credit := learned.credit
  creditMatches := learned.creditMatches
  average := learned.average
  rate := learned.rate
  lifetime := lifetime

theorem executedControlOf_self
    (state : Agent interface profile config criterion dimension planning) :
    executedControlOf (executedLearnedOf state) state.control.lifetime = state.control := by
  cases state with
  | mk control aligned episodes =>
    cases control
    rfl

theorem learners_eq_of_executedLearned
    {left right : Agent interface profile config criterion dimension planning}
    (same : executedLearnedOf left = executedLearnedOf right) :
    learners left.control = learners right.control := by
  have hRuntime : left.control.runtime = right.control.runtime :=
    congrArg ExecutedLearned.runtime same
  have hCredit : left.control.credit = right.control.credit :=
    congrArg ExecutedLearned.credit same
  have hAvg : left.control.average = right.control.average :=
    congrArg ExecutedLearned.average same
  have hRate : left.control.rate = right.control.rate :=
    congrArg ExecutedLearned.rate same
  simp only [learners, hRuntime, hCredit, hAvg, hRate]

def stepControlOrdered (order : StepOrder) (planning : PlanningSelection)
    (control : TemporalControl interface profile config criterion dimension)
    (percept : Percept interface) :
    Option (TemporalControl interface profile config criterion dimension) :=
  let advanced : TemporalControl interface profile config criterion dimension :=
    { control with runtime := { control.runtime with
        lifecycle := control.runtime.lifecycle.advance } }
  let words := percept.frame.words ++
    feedbackWords interface.feedback interface.layout
      advanced.runtime.references.demonPredictions.words 0
  let frame := advanced.runtime.encodeCurrent words percept.frame.symbols
  match order with
  | .actThenLearn =>
    match advanced.drawFirst (modelOperations criterion dimension) (planningBoundary .none)
        frame.active percept.frame.declared percept.frame.achieved with
    | some (selected, owed, decision) =>
      some ((selected.deferred .actThenLearn planning frame.active owed
        percept.reward percept.frame.achieved decision).learn
        frame.active percept.frame percept.reward percept.frame.achieved decision)
    | none => none
  | .learnThenAct =>
    match advanced.select (firstPlanning .learnThenAct planning) frame.active
        percept.frame.declared percept.reward percept.frame.achieved with
    | some (selected, decision) =>
      some ((selected.deferred .learnThenAct planning frame.active .settled
        percept.reward percept.frame.achieved decision).learn
        frame.active percept.frame percept.reward percept.frame.achieved decision)
    | none => none
  | .planAfterAct =>
    match advanced.select (firstPlanning .planAfterAct planning) frame.active
        percept.frame.declared percept.reward percept.frame.achieved with
    | some (selected, decision) =>
      some ((selected.deferred .planAfterAct planning frame.active .settled
        percept.reward percept.frame.achieved decision).learn
        frame.active percept.frame percept.reward percept.frame.achieved decision)
    | none => none

def orderedLifetimeLaw (order : StepOrder) (planning : PlanningSelection)
    (lifetime : Lifetime.Stats interface.layout)
    (learned : ExecutedLearned interface profile config criterion dimension)
    (percept : Percept interface) : Lifetime.Stats interface.layout :=
  match stepControlOrdered order planning (executedControlOf learned lifetime) percept with
  | some next => next.lifetime
  | none => lifetime

theorem retire_lifetime
    (state : Agent interface profile config criterion dimension planning)
    (active : Vector Bool config.units.count) :
    (state.retire active).control.lifetime = state.control.lifetime := by
  unfold Agent.retire
  split <;> rfl

theorem stepControlOrdered_eq_chosen
    (state : Agent interface profile config criterion dimension planning)
    (order : StepOrder) (percept : Percept interface) :
    stepControlOrdered order planning state.control percept =
      some (state.choose order percept).learned.control := by
  have hAdv : ({ state.control with runtime := { state.control.runtime with
      lifecycle := state.control.runtime.lifecycle.advance } } :
      TemporalControl interface profile config criterion dimension) =
      state.advanceClock.control := rfl
  have hFrameActive :
      ({ lifecycle := state.control.runtime.lifecycle.advance,
          references := state.control.runtime.references : FeatureRuntime _ _ _ _ _ _ _ _ _
        }.encodeCurrent
        (percept.frame.words ++
          feedbackWords interface.feedback interface.layout
            state.control.runtime.references.demonPredictions.words 0)
        percept.frame.symbols).active = (state.advanceClock.frame percept.frame).active := by
    rw [EncodingFrame.fresh, (state.advanceClock.frame percept.frame).fresh,
      state.advanceClock.words_def percept.frame]
    rfl
  cases order with
  | actThenLearn =>
    obtain ⟨hDrawn, hOrder, hPercept, hFeatures, _⟩ := state.choose_drawn percept
    unfold stepControlOrdered
    dsimp only
    rw [hAdv, hFrameActive, hDrawn]
    simp only [Option.some.injEq]
    change _ = ((state.choose .actThenLearn percept).control.deferred
      (state.choose .actThenLearn percept).order planning
      (state.choose .actThenLearn percept).features
      (state.choose .actThenLearn percept).owed
      (state.choose .actThenLearn percept).percept.reward
      (state.choose .actThenLearn percept).percept.frame.achieved
      (state.choose .actThenLearn percept).decision).learn
      (state.choose .actThenLearn percept).features
      (state.choose .actThenLearn percept).percept.frame
      (state.choose .actThenLearn percept).percept.reward
      (state.choose .actThenLearn percept).percept.frame.achieved
      (state.choose .actThenLearn percept).decision
    rw [hOrder, hPercept, hFeatures]
  | learnThenAct =>
    obtain ⟨hSel, hOrder, hPercept, hFeatures, _, hOwed⟩ :=
      state.choose_selected .learnThenAct (by decide) percept
    unfold stepControlOrdered
    dsimp only
    rw [hAdv, hFrameActive, hSel]
    simp only [Option.some.injEq]
    change _ = ((state.choose .learnThenAct percept).control.deferred
      (state.choose .learnThenAct percept).order planning
      (state.choose .learnThenAct percept).features
      (state.choose .learnThenAct percept).owed
      (state.choose .learnThenAct percept).percept.reward
      (state.choose .learnThenAct percept).percept.frame.achieved
      (state.choose .learnThenAct percept).decision).learn
      (state.choose .learnThenAct percept).features
      (state.choose .learnThenAct percept).percept.frame
      (state.choose .learnThenAct percept).percept.reward
      (state.choose .learnThenAct percept).percept.frame.achieved
      (state.choose .learnThenAct percept).decision
    rw [hOrder, hPercept, hFeatures, hOwed]
  | planAfterAct =>
    obtain ⟨hSel, hOrder, hPercept, hFeatures, _, hOwed⟩ :=
      state.choose_selected .planAfterAct (by decide) percept
    unfold stepControlOrdered
    dsimp only
    rw [hAdv, hFrameActive, hSel]
    simp only [Option.some.injEq]
    change _ = ((state.choose .planAfterAct percept).control.deferred
      (state.choose .planAfterAct percept).order planning
      (state.choose .planAfterAct percept).features
      (state.choose .planAfterAct percept).owed
      (state.choose .planAfterAct percept).percept.reward
      (state.choose .planAfterAct percept).percept.frame.achieved
      (state.choose .planAfterAct percept).decision).learn
      (state.choose .planAfterAct percept).features
      (state.choose .planAfterAct percept).percept.frame
      (state.choose .planAfterAct percept).percept.reward
      (state.choose .planAfterAct percept).percept.frame.achieved
      (state.choose .planAfterAct percept).decision
    rw [hOrder, hPercept, hFeatures, hOwed]

theorem executedLearned_sealed
    {left right : Agent interface profile config criterion dimension planning}
    (same : (executedLearnedOf left, left.control.lifetime) =
      (executedLearnedOf right, right.control.lifetime)) :
    left = right := by
  have hL : executedLearnedOf left = executedLearnedOf right := congrArg Prod.fst same
  have hLt : left.control.lifetime = right.control.lifetime := congrArg Prod.snd same
  apply Agent.ext_control
  rw [← executedControlOf_self left, ← executedControlOf_self right, hL, hLt]

def orderedAgent_keepsOnly (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning) :
    KeepsOnly (orderedAgent order state)
      (ExecutedLearned interface profile config criterion dimension)
      (Lifetime.Stats interface.layout)
      (orderedLifetimeLaw order planning) where
  learned := executedLearnedOf
  named := fun memory => memory.control.lifetime
  isSealed := fun _ _ same => executedLearned_sealed same
  lawful := fun memory percept => by
    let m : Agent interface profile config criterion dimension planning := memory
    change ((m.choose order percept).learn).control.lifetime =
      orderedLifetimeLaw order planning m.control.lifetime (executedLearnedOf m) percept
    unfold Chosen.learn orderedLifetimeLaw
    rw [retire_lifetime, executedControlOf_self, stepControlOrdered_eq_chosen]

def executedAgent_keepsOnly
    (state : Agent interface profile config criterion dimension planning) :
    KeepsOnly (executedAgent state)
      (ExecutedLearned interface profile config criterion dimension)
      (Lifetime.Stats interface.layout)
      (orderedLifetimeLaw .learnThenAct planning) where
  learned := executedLearnedOf
  named := fun memory => memory.control.lifetime
  isSealed := fun _ _ same => executedLearned_sealed same
  lawful := fun memory percept => by
    let m : Agent interface profile config criterion dimension planning := memory
    have hEq : (m.actOrdered .learnThenAct percept).1.control.lifetime =
        orderedLifetimeLaw .learnThenAct planning m.control.lifetime
          (executedLearnedOf m) percept :=
      (orderedAgent_keepsOnly .learnThenAct state).lawful m percept
    change (m.act percept).1.control.lifetime = _
    rw [Agent.act_parts]
    exact hEq

theorem executedAgent_lifetime_action_independent
    (first second : Agent interface profile config criterion dimension planning)
    (same : (executedAgent_keepsOnly first).learned first =
      (executedAgent_keepsOnly first).learned second)
    (world : Kernel.World interface) (start : world.State) (time : ℕ) :
    Kernel.actionAt world (executedAgent first) start time =
      Kernel.actionAt world (executedAgent second) start time :=
  executed_actions first second (learners_eq_of_executedLearned same) world start time

structure PrimitiveSealedLearned (interface : Interface) (profile : FeatureProfile)
    (config : Features.Config) (criterion : Criterion) (dimension : Dimension) where
  core : ExecutedLearned interface profile config criterion dimension
  aligned : (executedControlOf core (Lifetime.Stats.initial interface.layout)).Aligned
  activeNone : (executedControlOf core (Lifetime.Stats.initial interface.layout)).activeSlot = none
  unlinked : (executedControlOf core (Lifetime.Stats.initial interface.layout)).ExecutingUnlinked

abbrev PrimitiveAuxiliary (interface : Interface) : Type :=
  { lt : Lifetime.Stats interface.layout // Lifetime.OptionsValid lt.options none }

def executedPrimitive_statePartition (primitive : profile.usesHierarchy = false) :
    StatePartition (Agent interface profile config criterion dimension planning) where
  learned :=
    { Carrier := PrimitiveSealedLearned interface profile config criterion dimension
      project := fun memory =>
        ⟨executedLearnedOf memory, memory.aligned, memory.episodes.2.1 primitive,
          memory.episodes.2.2⟩ }
  auxiliary :=
    { Carrier := PrimitiveAuxiliary interface
      project := fun memory =>
        ⟨memory.control.lifetime, by
          have hAct := memory.episodes.2.1 primitive
          have hOpt := memory.episodes.1
          rwa [hAct] at hOpt⟩ }
  reconstruct := fun l a =>
    ⟨executedControlOf l.core a.1, l.aligned,
      ⟨by
          change Lifetime.OptionsValid a.1.options
            (executedControlOf l.core (Lifetime.Stats.initial interface.layout)).activeSlot
          rw [l.activeNone]
          exact a.2,
        fun _ => l.activeNone,
        l.unlinked⟩⟩
  splitReconstruct := fun memory => by
    apply Agent.ext_control
    exact executedControlOf_self memory
  learnedReconstruct := fun l a => by
    cases l
    rfl
  auxiliaryReconstruct := fun l a => by
    cases a
    rfl

def primitiveAuxSubLaw (planning : PlanningSelection)
    (aux : PrimitiveAuxiliary interface)
    (learned : PrimitiveSealedLearned interface profile config criterion dimension)
    (percept : Percept interface) : PrimitiveAuxiliary interface :=
  let next := orderedLifetimeLaw .learnThenAct planning aux.1 learned.core percept
  if h : Lifetime.OptionsValid next.options none then ⟨next, h⟩ else aux

def executedPrimitive_statePartition_keepsOnly
    (state : Agent interface profile config criterion dimension planning)
    (primitive : profile.usesHierarchy = false) :
    KeepsOnly (executedAgent state)
      (PrimitiveSealedLearned interface profile config criterion dimension)
      (PrimitiveAuxiliary interface)
      (primitiveAuxSubLaw planning) :=
  Comparators.StatePartition.toKeepsOnly
    (agent := executedAgent state)
    (executedPrimitive_statePartition (interface := interface) (profile := profile)
      (config := config) (criterion := criterion) (dimension := dimension)
      (planning := planning) primitive)
    (primitiveAuxSubLaw planning)
    (fun memory percept => by
      let m : Agent interface profile config criterion dimension planning := memory
      let next := orderedLifetimeLaw .learnThenAct planning m.control.lifetime
        (executedLearnedOf m) percept
      have hLaw : (m.act percept).1.control.lifetime = next :=
        (executedAgent_keepsOnly state).lawful m percept
      have hNextValid : Lifetime.OptionsValid next.options none := by
        have hOpt := (m.act percept).1.episodes.1
        have hAct := (m.act percept).1.episodes.2.1 primitive
        rw [hAct] at hOpt
        rwa [hLaw] at hOpt
      apply Subtype.ext
      change (m.act percept).1.control.lifetime =
        (if h : Lifetime.OptionsValid next.options none then
          (⟨next, h⟩ : PrimitiveAuxiliary interface)
        else
          (⟨m.control.lifetime, by
            have hOpt := m.episodes.1
            have hAct := m.episodes.2.1 primitive
            rwa [hAct] at hOpt⟩ : PrimitiveAuxiliary interface)).1
      rw [dite_eq_left hNextValid]
      exact hLaw)

structure ProgressWithoutClock (config : Features.Config) where
  stream : UInt64
  units : Vector UnitState config.units.count
  credit : Fin config.tester.period
  replaced : UInt64
  last : Option (Event config)

def progressWithoutClockOf (progress : Progress config) : ProgressWithoutClock config where
  stream := progress.stream
  units := progress.units
  credit := progress.credit
  replaced := progress.replaced
  last := progress.last

theorem progress_ext_clock {left right : Progress config}
    (sameCore : progressWithoutClockOf left = progressWithoutClockOf right)
    (sameClock : left.clock = right.clock) : left = right := by
  cases left with
  | mk c1 s1 u1 cr1 r1 l1 b1 rec1 =>
    cases right with
    | mk c2 s2 u2 cr2 r2 l2 b2 rec2 =>
      simp only [progressWithoutClockOf, ProgressWithoutClock.mk.injEq] at sameCore
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := sameCore
      cases sameClock
      rfl

def admitProgressWithClock (clock : UInt64) (core : ProgressWithoutClock config) :
    Option (Progress config) :=
  if legal : (∀ unit : Fin config.units.count, core.units[unit.val].birth.toNat ≤ clock.toNat) ∧
      Recent clock core.last then
    some ⟨clock, core.stream, core.units, core.credit, core.replaced, core.last, legal.1, legal.2⟩
  else none

theorem admitProgressWithClock_self (progress : Progress config) :
    admitProgressWithClock progress.clock (progressWithoutClockOf progress) = some progress := by
  unfold admitProgressWithClock progressWithoutClockOf
  rw [dite_eq_left ⟨progress.born, progress.recent⟩]

structure PrimitiveClockLearned (interface : Interface) (profile : FeatureProfile)
    (config : Features.Config) (criterion : Criterion) (dimension : Dimension) where
  progressCore : ProgressWithoutClock config
  consumers : Ensemble interface.actions config criterion dimension interface.layout
  references : TemporalReferences dimension interface.layout
    (OptionActivation (profile.mode != .frozen))
    (CommittedRun interface.actions (profile.mode != .frozen))
    (Option (TemporalDecision interface.actions))
  credit : PrimitiveCredit
  creditMatches : creditKind credit = profile.credit
  average : AverageRewardTracker
  rate : RateState profile.rate

def primitiveClockLearnedOf
    (state : Agent interface profile config criterion dimension planning) :
    PrimitiveClockLearned interface profile config criterion dimension where
  progressCore := progressWithoutClockOf state.control.runtime.lifecycle.representation.progress
  consumers := state.control.runtime.lifecycle.consumers
  references := state.control.runtime.references
  credit := state.control.credit
  creditMatches := state.control.creditMatches
  average := state.control.average
  rate := state.control.rate

def rebuildExecutedLearned (clock : UInt64)
    (learned : PrimitiveClockLearned interface profile config criterion dimension) :
    Option (ExecutedLearned interface profile config criterion dimension) :=
  (admitProgressWithClock clock learned.progressCore).map fun progress =>
    ⟨⟨⟨Representation.restore interface.symbols progress, learned.consumers⟩,
        learned.references⟩,
      learned.credit, learned.creditMatches, learned.average, learned.rate⟩

theorem rebuildExecutedLearned_self
    (state : Agent interface profile config criterion dimension planning) :
    rebuildExecutedLearned state.clock (primitiveClockLearnedOf state) =
      some (executedLearnedOf state) := by
  cases state with
  | mk control aligned episodes =>
    cases control with
    | mk runtime credit creditMatches average rate lifetime =>
      cases runtime with
      | mk lifecycle references =>
        cases lifecycle with
        | mk representation consumers =>
          cases representation with
          | mk progress bank identity =>
            subst identity
            unfold rebuildExecutedLearned primitiveClockLearnedOf Agent.clock
            rw [admitProgressWithClock_self]
            rfl

def primitiveClockAuxLaw (planning : PlanningSelection)
    (named : UInt64 × Lifetime.Stats interface.layout)
    (learned : PrimitiveClockLearned interface profile config criterion dimension)
    (percept : Percept interface) :
    UInt64 × Lifetime.Stats interface.layout :=
  (advanceClock named.1,
    match rebuildExecutedLearned named.1 learned with
    | some full => orderedLifetimeLaw .learnThenAct planning named.2 full percept
    | none => named.2)

theorem primitiveClockAuxLaw_clock_autonomous (planning : PlanningSelection)
    (named : UInt64 × Lifetime.Stats interface.layout)
    (learned : PrimitiveClockLearned interface profile config criterion dimension)
    (percept : Percept interface) :
    (primitiveClockAuxLaw planning named learned percept).1 = advanceClock named.1 := rfl

theorem primitiveClock_sealed
    {left right : Agent interface profile config criterion dimension planning}
    (same : (primitiveClockLearnedOf left, (left.clock, left.control.lifetime)) =
      (primitiveClockLearnedOf right, (right.clock, right.control.lifetime))) :
    left = right := by
  have hL : primitiveClockLearnedOf left = primitiveClockLearnedOf right := congrArg Prod.fst same
  have hPair : (left.clock, left.control.lifetime) = (right.clock, right.control.lifetime) :=
    congrArg Prod.snd same
  have hClock : left.clock = right.clock := congrArg Prod.fst hPair
  have hLt : left.control.lifetime = right.control.lifetime := congrArg Prod.snd hPair
  have hFull : executedLearnedOf left = executedLearnedOf right := by
    have hRebuild :
        some (executedLearnedOf left) = some (executedLearnedOf right) := by
      rw [← rebuildExecutedLearned_self left, ← rebuildExecutedLearned_self right, hClock, hL]
    exact Option.some.inj hRebuild
  exact executedLearned_sealed (Prod.ext hFull hLt)

def executedPrimitiveClock_keepsOnly
    (state : Agent interface profile config criterion dimension planning)
    (primitive : profile.usesHierarchy = false) :
    KeepsOnly (executedAgent state)
      (PrimitiveClockLearned interface profile config criterion dimension)
      (UInt64 × Lifetime.Stats interface.layout)
      (primitiveClockAuxLaw planning) where
  learned := primitiveClockLearnedOf
  named := fun memory => (memory.clock, memory.control.lifetime)
  isSealed := fun _ _ same => primitiveClock_sealed same
  lawful := fun memory percept => by
    let m : Agent interface profile config criterion dimension planning := memory
    apply Prod.ext
    · change (m.act percept).1.clock = advanceClock m.clock
      rw [Agent.act_parts]
      exact (step_clock m primitive percept).2
    · change (m.act percept).1.control.lifetime =
        (primitiveClockAuxLaw planning (m.clock, m.control.lifetime)
          (primitiveClockLearnedOf m) percept).2
      unfold primitiveClockAuxLaw
      dsimp only
      rw [rebuildExecutedLearned_self m]
      exact (executedAgent_keepsOnly state).lawful m percept

theorem executedPrimitiveClock_clock_at
    (state : Agent interface profile config criterion dimension planning)
    (primitive : profile.usesHierarchy = false)
    (world : Kernel.World interface) (start : world.State) (time : ℕ) :
    (Kernel.memoryAt world (executedAgent state) start time).clock =
      Kernel.advanced advanceClock state.clock time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    have hLaw :=
      congrArg Prod.fst ((executedPrimitiveClock_keepsOnly state primitive).lawful
        (Kernel.memoryAt world (executedAgent state) start time)
        (Kernel.perceptAt world (executedAgent state) start time))
    change ((Kernel.memoryAt world (executedAgent state) start time).act
      (Kernel.perceptAt world (executedAgent state) start time)).1.clock =
      advanceClock (Kernel.advanced advanceClock state.clock time)
    rw [← ih]
    exact hLaw

theorem executedAgent_declaresNothing_vacuous
    (state : Agent interface profile config criterion dimension planning) :
    CounterfactuallyFrozen (declaresNothing (executedAgent state)) state :=
  fun _ _ => rfl

theorem retire_lastDecision
    (state : Agent interface profile config criterion dimension planning)
    (active : Vector Bool config.units.count) :
    (state.retire active).control.runtime.references.lastDecision =
      state.control.runtime.references.lastDecision := by
  unfold Agent.retire
  split
  · rfl
  · exact congrArg (·.lastDecision) (state.control.runtime.retire_references active)

theorem learn_lastDecision
    (selected : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (obs : Frame interface) (reward : Binary32)
    (goal : Bool) (decision : TemporalDecision interface.actions) :
    (selected.learn features obs reward goal decision).runtime.references.lastDecision =
      some decision := by
  unfold TemporalControl.learn
  dsimp only
  rw [TemporalControl.finish_eq]

theorem executedPrimitiveClock_initial_not_counterfactuallyFrozen
    (primitive : profile.usesHierarchy = false) (percept : Percept interface) :
    let init := Agent.initial interface profile config criterion dimension planning
    ¬ CounterfactuallyFrozen (executedPrimitiveClock_keepsOnly init primitive) init := by
  intro init hFrozen
  have hStep1 :
      primitiveClockLearnedOf (init.act percept).1 = primitiveClockLearnedOf init :=
    hFrozen (fun _ => percept) 1
  have hRef :
      ((init.act percept).1).control.runtime.references.lastDecision =
        init.control.runtime.references.lastDecision :=
    congrArg (fun l : PrimitiveClockLearned interface profile config criterion dimension =>
      l.references.lastDecision) hStep1
  rw [Agent.act_parts] at hRef
  change ((init.choose .learnThenAct percept).learn).control.runtime.references.lastDecision = none
    at hRef
  unfold Chosen.learn Chosen.learned at hRef
  rw [retire_lastDecision, learn_lastDecision] at hRef
  cases hRef

def gridBlankPercept : Percept Grid.interface :=
  Grid.percept .complete CurrentGridWorld.blank .zero false

theorem executedGrid_primitive_not_counterfactuallyFrozen
    (profile : FeatureProfile) (config : Features.Config) (criterion : Criterion)
    (dimension : Dimension) (planning : PlanningSelection)
    (primitive : profile.usesHierarchy = false) :
    let init := Agent.initial Grid.interface profile config criterion dimension planning
    ¬ CounterfactuallyFrozen (executedPrimitiveClock_keepsOnly init primitive) init :=
  executedPrimitiveClock_initial_not_counterfactuallyFrozen primitive gridBlankPercept

def executed_keepsOnly_sealed : Prop :=
  (∀ {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
      {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}
      (order : StepOrder) (state : Agent interface profile config criterion dimension planning),
      Nonempty (KeepsOnly (orderedAgent order state)
        (ExecutedLearned interface profile config criterion dimension)
        (Lifetime.Stats interface.layout)
        (orderedLifetimeLaw order planning))) ∧
  (∀ {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
      {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}
      (first second : Agent interface profile config criterion dimension planning),
      executedLearnedOf first = executedLearnedOf second →
      ∀ (world : Kernel.World interface) (start : world.State) (time : ℕ),
        Kernel.actionAt world (executedAgent first) start time =
          Kernel.actionAt world (executedAgent second) start time) ∧
  (∀ (profile : FeatureProfile) (config : Features.Config) (criterion : Criterion)
      (dimension : Dimension) (planning : PlanningSelection)
      (primitive : profile.usesHierarchy = false),
      let init := Agent.initial Grid.interface profile config criterion dimension planning
      (∀ (named : UInt64 × Lifetime.Stats Grid.interface.layout)
          (learned : PrimitiveClockLearned Grid.interface profile config criterion dimension)
          (percept : Percept Grid.interface),
          (primitiveClockAuxLaw planning named learned percept).1 = advanceClock named.1) ∧
      (∀ (world : Kernel.World Grid.interface) (start : world.State) (time : ℕ),
          (Kernel.memoryAt world (executedAgent init) start time).clock =
            Kernel.advanced advanceClock init.clock time) ∧
      ¬ CounterfactuallyFrozen (executedPrimitiveClock_keepsOnly init primitive) init)

theorem executed_keepsOnly_sealed_holds : executed_keepsOnly_sealed :=
  ⟨fun order state => ⟨orderedAgent_keepsOnly order state⟩,
    fun first second same world start time =>
      executedAgent_lifetime_action_independent first second same world start time,
    fun _ _ _ _ _ primitive =>
      ⟨fun named learned percept =>
          primitiveClockAuxLaw_clock_autonomous _ named learned percept,
        fun world start time => executedPrimitiveClock_clock_at _ primitive world start time,
        executedGrid_primitive_not_counterfactuallyFrozen _ _ _ _ _ primitive⟩⟩

end AcornVerif.Targets.ExecutedKeepsOnly
