module

public import AcornContractsVerif.Comparators
public import AcornVerif.CurrentFirstChoice
public import AcornVerif.CurrentHostLoop
public import AcornContractsVerif.KernelPersistence

@[expose] public section

namespace AcornVerif.Targets.ExecutedKeepsOnly
open Acorn Acorn.Features Acorn.Handcrafted Acorn.Composition Acorn.SwiftTd
open AcornVerif.Kernel AcornVerif.Comparators
open AcornVerif.CurrentGridWorld AcornVerif.CurrentAccounting AcornVerif.CurrentHostLoop
open AcornVerif.CurrentFirstCredit AcornVerif.CurrentCreditHorizon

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

def referencesWithoutDecision {discounts : List Discount} {activation exploration decision : Type}
    (refs : TemporalReferences dimension discounts activation exploration decision) :
    TemporalReferences dimension discounts activation exploration Unit :=
  { refs with lastDecision := () }

def restoreDecision {discounts : List Discount} {activation exploration decision : Type}
    (refs : TemporalReferences dimension discounts activation exploration Unit)
    (last : decision) :
    TemporalReferences dimension discounts activation exploration decision :=
  { refs with lastDecision := last }

theorem restoreDecision_without {discounts : List Discount} {activation exploration decision : Type}
    (refs : TemporalReferences dimension discounts activation exploration decision) :
    restoreDecision (referencesWithoutDecision refs) refs.lastDecision = refs := by
  cases refs
  rfl

structure PrimitiveClockLearned (interface : Interface) (profile : FeatureProfile)
    (config : Features.Config) (criterion : Criterion) (dimension : Dimension) where
  progressCore : ProgressWithoutClock config
  consumers : Ensemble interface.actions config criterion dimension interface.layout
  references : TemporalReferences dimension interface.layout
    (OptionActivation (profile.mode != .frozen))
    (CommittedRun interface.actions (profile.mode != .frozen))
    Unit
  credit : PrimitiveCredit
  creditMatches : creditKind credit = profile.credit
  average : AverageRewardTracker
  rate : RateState profile.rate

def primitiveClockLearnedOf
    (state : Agent interface profile config criterion dimension planning) :
    PrimitiveClockLearned interface profile config criterion dimension where
  progressCore := progressWithoutClockOf state.control.runtime.lifecycle.representation.progress
  consumers := state.control.runtime.lifecycle.consumers
  references := referencesWithoutDecision state.control.runtime.references
  credit := state.control.credit
  creditMatches := state.control.creditMatches
  average := state.control.average
  rate := state.control.rate

def rebuildExecutedLearned (clock : UInt64)
    (lastDecision : Option (TemporalDecision interface.actions))
    (learned : PrimitiveClockLearned interface profile config criterion dimension) :
    Option (ExecutedLearned interface profile config criterion dimension) :=
  (admitProgressWithClock clock learned.progressCore).map fun progress =>
    ⟨⟨⟨Representation.restore interface.symbols progress, learned.consumers⟩,
        restoreDecision learned.references lastDecision⟩,
      learned.credit, learned.creditMatches, learned.average, learned.rate⟩

theorem rebuildExecutedLearned_self
    (state : Agent interface profile config criterion dimension planning) :
    rebuildExecutedLearned state.clock state.control.runtime.references.lastDecision
      (primitiveClockLearnedOf state) = some (executedLearnedOf state) := by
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
            simp only [Option.map_some, restoreDecision_without, Representation.restore_def]
            rfl

abbrev PrimitiveClockAux (interface : Interface) : Type :=
  UInt64 × Option (TemporalDecision interface.actions) × Lifetime.Stats interface.layout

def primitiveClockAuxOf (state : Agent interface profile config criterion dimension planning) :
    PrimitiveClockAux interface :=
  (state.clock, state.control.runtime.references.lastDecision, state.control.lifetime)

def primitiveClockAuxLaw (planning : PlanningSelection)
    (named : PrimitiveClockAux interface)
    (learned : PrimitiveClockLearned interface profile config criterion dimension)
    (percept : Percept interface) :
    PrimitiveClockAux interface :=
  (advanceClock named.1,
    match rebuildExecutedLearned named.1 named.2.1 learned with
    | some full =>
      match stepControlOrdered .learnThenAct planning
          (executedControlOf full named.2.2) percept with
      | some next => next.runtime.references.lastDecision
      | none => named.2.1
    | none => named.2.1,
    match rebuildExecutedLearned named.1 named.2.1 learned with
    | some full => orderedLifetimeLaw .learnThenAct planning named.2.2 full percept
    | none => named.2.2)

theorem primitiveClockAuxLaw_clock_autonomous (planning : PlanningSelection)
    (named : PrimitiveClockAux interface)
    (learned : PrimitiveClockLearned interface profile config criterion dimension)
    (percept : Percept interface) :
    (primitiveClockAuxLaw planning named learned percept).1 = advanceClock named.1 := rfl

theorem primitiveClock_sealed
    {left right : Agent interface profile config criterion dimension planning}
    (same : (primitiveClockLearnedOf left, primitiveClockAuxOf left) =
      (primitiveClockLearnedOf right, primitiveClockAuxOf right)) :
    left = right := by
  have hL : primitiveClockLearnedOf left = primitiveClockLearnedOf right := congrArg Prod.fst same
  have hAux : primitiveClockAuxOf left = primitiveClockAuxOf right := congrArg Prod.snd same
  have hClock : left.clock = right.clock := congrArg Prod.fst hAux
  have hDec : left.control.runtime.references.lastDecision =
      right.control.runtime.references.lastDecision :=
    congrArg (fun a => a.2.1) hAux
  have hLt : left.control.lifetime = right.control.lifetime :=
    congrArg (fun a => a.2.2) hAux
  have hFull : executedLearnedOf left = executedLearnedOf right := by
    have hRebuild :
        some (executedLearnedOf left) = some (executedLearnedOf right) := by
      rw [← rebuildExecutedLearned_self left, ← rebuildExecutedLearned_self right,
        hClock, hDec, hL]
    exact Option.some.inj hRebuild
  exact executedLearned_sealed (Prod.ext hFull hLt)

theorem retire_lastDecision
    (state : Agent interface profile config criterion dimension planning)
    (active : Vector Bool config.units.count) :
    (state.retire active).control.runtime.references.lastDecision =
      state.control.runtime.references.lastDecision := by
  unfold Agent.retire
  split
  · rfl
  · exact congrArg (·.lastDecision) (state.control.runtime.retire_references active)

def executedPrimitiveClock_keepsOnly
    (state : Agent interface profile config criterion dimension planning)
    (primitive : profile.usesHierarchy = false) :
    KeepsOnly (executedAgent state)
      (PrimitiveClockLearned interface profile config criterion dimension)
      (PrimitiveClockAux interface)
      (primitiveClockAuxLaw planning) where
  learned := primitiveClockLearnedOf
  named := primitiveClockAuxOf
  isSealed := fun _ _ same => primitiveClock_sealed same
  lawful := fun memory percept => by
    let m : Agent interface profile config criterion dimension planning := memory
    apply Prod.ext
    · change (m.act percept).1.clock = advanceClock m.clock
      rw [Agent.act_parts]
      exact (step_clock m primitive percept).2
    · apply Prod.ext
      · change (m.act percept).1.control.runtime.references.lastDecision =
          (primitiveClockAuxLaw planning (primitiveClockAuxOf m)
            (primitiveClockLearnedOf m) percept).2.1
        unfold primitiveClockAuxLaw primitiveClockAuxOf
        dsimp only
        rw [rebuildExecutedLearned_self m]
        dsimp only
        rw [executedControlOf_self m,
          stepControlOrdered_eq_chosen m .learnThenAct percept, Agent.act_parts]
        dsimp only
        change ((m.choose .learnThenAct percept).learn).control.runtime.references.lastDecision = _
        unfold Chosen.learn
        exact retire_lastDecision (m.choose .learnThenAct percept).learned _
      · change (m.act percept).1.control.lifetime =
          (primitiveClockAuxLaw planning (primitiveClockAuxOf m)
            (primitiveClockLearnedOf m) percept).2.2
        unfold primitiveClockAuxLaw primitiveClockAuxOf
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

def gridBlankPercept : Percept Grid.interface :=
  Grid.percept .complete CurrentGridWorld.blank .zero false

def gridCreditWord : SensorWord := ⟨0, 0⟩

def gridCreditFrame : Frame Grid.interface where
  words := [gridCreditWord]
  bounded := show 1 ≤ Grid.interface.words by decide
  clear := fun w hw => by
    simp only [List.mem_singleton] at hw
    subst hw
    decide
  symbols := gridBlankPercept.frame.symbols
  signals := gridBlankPercept.frame.signals
  potentials := gridBlankPercept.frame.potentials
  achieved := false

def gridSilentCreditPercept : Percept Grid.interface :=
  ⟨gridCreditFrame, .zero⟩

def gridPaidCreditPercept : Percept Grid.interface :=
  ⟨gridCreditFrame, .one⟩

abbrev gridCreditWorld : Kernel.World Grid.interface where
  State := ℕ
  step s _ := s + 1
  percept s := if s = 0 then gridSilentCreditPercept else gridPaidCreditPercept

private theorem gridCreditWorld_stateAt (agent : Kernel.Agent Grid.interface) :
    ∀ t : ℕ, Kernel.stateAt gridCreditWorld agent 0 t = t
  | 0 => rfl
  | t + 1 => by
    change Kernel.stateAt gridCreditWorld agent 0 t + 1 = t + 1
    rw [gridCreditWorld_stateAt agent t]

private theorem driven_perceptAt_eq {iface : Interface} (world : Kernel.World iface)
    (agent : Kernel.Agent iface) (start : world.State) :
    ∀ t : ℕ, Kernel.driven agent (Kernel.perceptAt world agent start) t =
      Kernel.memoryAt world agent start t
  | 0 => rfl
  | t + 1 => by
    change (agent.act (Kernel.driven agent (Kernel.perceptAt world agent start) t)
      (Kernel.perceptAt world agent start t)).2 =
      (agent.act (Kernel.memoryAt world agent start t)
        (Kernel.perceptAt world agent start t)).2
    rw [driven_perceptAt_eq world agent start t]

private theorem initial_control_weight_zero (profile : FeatureProfile) (config : Features.Config)
    (dimension : Dimension) (planning : PlanningSelection)
    (row : Action Grid.interface.actions.word.toNat) (slot : FeatIdx dimension) :
    (((controlOf (Agent.initial Grid.interface profile config .discounted dimension
      planning)).learners.get row).state.weights.get slot).value = Binary32.zero := by
  have hCtrl : controlOf (Handcrafted.Agent.initial Grid.interface profile config .discounted
      dimension planning) = Controller.initial (Criterion.discounted.config .control) dimension
        Grid.interface.actions.word.toNat := by
    simp only [controlOf, Handcrafted.Agent.initial, TemporalControl.initial, Ensemble.initial_def]
  rw [hCtrl]
  have hRow : (Controller.initial (Criterion.discounted.config .control) dimension
      Grid.interface.actions.word.toNat).learners.get row =
      Managed.initial (Criterion.discounted.config .control) dimension := by
    rw [Controller.initial_def, CurrentLearner.vector_get, Vector.getElem_ofFn]
  rw [hRow, Managed.initial_state]
  change ((Vector.replicate dimension.capacity
    (Weight.project (Criterion.discounted.config .control).rule .zero)).get slot).value =
      Binary32.zero
  rw [CurrentLearner.vector_get, Vector.getElem_replicate]
  exact Weight.project_zero _

theorem executedGrid_primitive_weight_moves
    (profile : FeatureProfile) (config : Features.Config) (dimension : Dimension)
    (planning : PlanningSelection) (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (mature : 2 ≤ config.tester.maturity)
    (smallDim : dimension.capacity ≤ 1900) :
    let init := Agent.initial Grid.interface profile config .discounted dimension planning
    let mem2 := Kernel.memoryAt gridCreditWorld (executedAgent init) 0 2
    let row := (laidAt init gridCreditWorld 0 0).row
    let slot := FeatIdx.fromHash dimension
      (Rng.hash3 (config.seed ^^^ (0 : Nat).toUInt64)
        gridCreditWord.channel gridCreditWord.value)
    0 < CurrentArithmetic.numerical32 (((controlOf mem2).learners.get row).state.weights.get
      slot).value ∧
      (primitiveClockLearnedOf mem2).consumers.control ≠
        (primitiveClockLearnedOf init).consumers.control := by
  intro init mem2 row slot
  have hSlotMem : slot ∈ (laidAt init gridCreditWorld 0 0).features.indices := by
    have hPer0 : Kernel.perceptAt gridCreditWorld (executedAgent init) 0 0 =
        gridSilentCreditPercept := rfl
    have hFeatEq : (laidAt init gridCreditWorld 0 0).features =
        encode dimension init.advanceClock.control.runtime.lifecycle.representation.bank
          (gridSilentCreditPercept.frame.words ++
            feedbackWords Grid.interface.feedback Grid.interface.layout
              init.advanceClock.control.runtime.references.demonPredictions.words 0)
          gridSilentCreditPercept.frame.symbols := by
      unfold laidAt
      rw [hPer0]
      change (init.choose .learnThenAct gridSilentCreditPercept).features = _
      have hChosen :=
        (init.choose_selected .learnThenAct (by decide) gridSilentCreditPercept).2.2.2.1
      rw [hChosen, (init.advanceClock.frame gridSilentCreditPercept.frame).fresh,
        init.advanceClock.words_def gridSilentCreditPercept.frame]
    rw [hFeatEq, encode_membership, rawEncode_def, rawEncodeWith_def, tiledFeatures_def,
      List.mem_append]
    left
    refine List.mem_flatMap.mpr ⟨0, List.mem_range.mpr config.tilingsPositive, ?_⟩
    refine List.mem_map.mpr ⟨gridCreditWord,
      List.mem_append_left _ (List.mem_singleton.mpr rfl), rfl⟩
  have hSilent : ∀ time, time ≤ 0 + 0 →
      (Kernel.perceptAt gridCreditWorld (executedAgent init) 0 time).reward = .zero := by
    intro time ht
    have hZ : time = 0 := by omega
    subst hZ
    rfl
  have hPays :
      (Kernel.perceptAt gridCreditWorld (executedAgent init) 0 (0 + 1 + 0)).reward = .one := by
    change (gridCreditWorld.percept
      (Kernel.stateAt gridCreditWorld (executedAgent init) 0 1)).reward = .one
    rw [gridCreditWorld_stateAt (executedAgent init) 1]
    rfl
  have hFits : ∀ time, time ≤ 0 + 0 →
      (laidAt init gridCreditWorld 0 time).features.indices.length ≤ 1999 := fun time _ =>
    Nat.le_trans (CurrentLearner.active_cardinality _) (by omega)
  have hFits0 : (laidAt init gridCreditWorld 0 0).features.indices.length ≤ 1900 :=
    Nat.le_trans (CurrentLearner.active_cardinality _) smallDim
  have hWeight := loop_first_credit primitive perStep planning gridCreditWorld 0 0 0 (by decide)
    mature hSilent hPays hFits hFits0 slot hSlotMem
  have hPos : 0 < CurrentArithmetic.numerical32
      (((controlOf mem2).learners.get row).state.weights.get slot).value :=
    lt_of_lt_of_le (CurrentCreditHorizon.lowChain_positive .discounted 0 (by decide)) hWeight
  refine ⟨hPos, fun hEq => ?_⟩
  have hW0 : (((controlOf init).learners.get row).state.weights.get slot).value = Binary32.zero :=
    initial_control_weight_zero profile config dimension planning row slot
  have hCtrlEq : controlOf mem2 = controlOf init := hEq
  rw [hCtrlEq, hW0, CurrentCreditHorizon.zero_value] at hPos
  exact lt_irrefl 0 hPos

theorem executedGrid_primitive_not_counterfactuallyFrozen
    (profile : FeatureProfile) (config : Features.Config) (dimension : Dimension)
    (planning : PlanningSelection) (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (mature : 2 ≤ config.tester.maturity)
    (smallDim : dimension.capacity ≤ 1900) :
    let init := Agent.initial Grid.interface profile config .discounted dimension planning
    ¬ CounterfactuallyFrozen (executedPrimitiveClock_keepsOnly init primitive) init := by
  intro init hFrozen
  have hMove := executedGrid_primitive_weight_moves profile config dimension planning primitive
    perStep mature smallDim
  have hEq : primitiveClockLearnedOf
      (Kernel.driven (executedAgent init)
        (Kernel.perceptAt gridCreditWorld (executedAgent init) 0) 2) =
      primitiveClockLearnedOf init :=
    hFrozen (Kernel.perceptAt gridCreditWorld (executedAgent init) 0) 2
  rw [driven_perceptAt_eq gridCreditWorld (executedAgent init) 0 2] at hEq
  exact hMove.2 (congrArg (fun l => l.consumers.control) hEq)

def gridPrimitiveProfile : FeatureProfile where
  mode := .primitiveOnly
  credit := .perStep
  rate := .declared
  subtasks := .learned

def gridCreditConfig : Features.Config :=
  ⟨1, 1, by decide, ⟨1, by decide, by decide⟩, ⟨1, by decide, by decide, 2, .zero, .zero⟩⟩

def gridCreditDimension : Dimension :=
  ⟨64, by decide, ⟨6, rfl⟩, by decide⟩

theorem gridPrimitiveProfile_primitive : gridPrimitiveProfile.usesHierarchy = false := rfl

theorem executedGrid_primitive_witness :
    let init := Agent.initial Grid.interface gridPrimitiveProfile gridCreditConfig .discounted
      gridCreditDimension .none
    gridPrimitiveProfile.usesHierarchy = false ∧
      gridPrimitiveProfile.mode ≠ .frozen ∧
      ¬ CounterfactuallyFrozen
        (executedPrimitiveClock_keepsOnly init gridPrimitiveProfile_primitive) init :=
  ⟨gridPrimitiveProfile_primitive, by decide,
    executedGrid_primitive_not_counterfactuallyFrozen gridPrimitiveProfile
      gridCreditConfig gridCreditDimension .none gridPrimitiveProfile_primitive rfl
      (by decide) (by decide)⟩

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
      (_primitive : profile.usesHierarchy = false),
      let init := Agent.initial Grid.interface profile config criterion dimension planning
      (∀ (named : PrimitiveClockAux Grid.interface)
          (learned : PrimitiveClockLearned Grid.interface profile config criterion dimension)
          (percept : Percept Grid.interface),
          (primitiveClockAuxLaw planning named learned percept).1 = advanceClock named.1) ∧
      (∀ (world : Kernel.World Grid.interface) (start : world.State) (time : ℕ),
          (Kernel.memoryAt world (executedAgent init) start time).clock =
            Kernel.advanced advanceClock init.clock time)) ∧
  (∀ (profile : FeatureProfile) (config : Features.Config) (dimension : Dimension)
      (planning : PlanningSelection) (primitive : profile.usesHierarchy = false),
      profile.credit = .perStep → 2 ≤ config.tester.maturity → dimension.capacity ≤ 1900 →
      let init := Agent.initial Grid.interface profile config .discounted dimension planning
      ¬ CounterfactuallyFrozen (executedPrimitiveClock_keepsOnly init primitive) init) ∧
  (∃ (profile : FeatureProfile) (config : Features.Config) (dimension : Dimension)
      (planning : PlanningSelection) (primitive : profile.usesHierarchy = false),
      profile.mode ≠ .frozen ∧
      let init := Agent.initial Grid.interface profile config .discounted dimension planning
      ¬ CounterfactuallyFrozen (executedPrimitiveClock_keepsOnly init primitive) init)

theorem executed_keepsOnly_sealed_holds : executed_keepsOnly_sealed :=
  ⟨fun order state => ⟨orderedAgent_keepsOnly order state⟩,
    fun first second same world start time =>
      executedAgent_lifetime_action_independent first second same world start time,
    fun _ _ _ _ _ primitive =>
      ⟨fun named learned percept =>
          primitiveClockAuxLaw_clock_autonomous _ named learned percept,
        fun world start time => executedPrimitiveClock_clock_at _ primitive world start time⟩,
    fun profile config dimension planning primitive perStep mature smallDim =>
      executedGrid_primitive_not_counterfactuallyFrozen profile config dimension planning
        primitive perStep mature smallDim,
    ⟨gridPrimitiveProfile, gridCreditConfig, gridCreditDimension, .none,
      gridPrimitiveProfile_primitive,
      executedGrid_primitive_witness.2.1, executedGrid_primitive_witness.2.2⟩⟩

end AcornVerif.Targets.ExecutedKeepsOnly
