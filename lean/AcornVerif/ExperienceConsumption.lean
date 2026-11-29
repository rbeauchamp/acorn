module

public import AcornVerif.Intent.MissionTheorem
public import AcornVerif.MissionVisits
public import AcornVerif.CurrentHostLoop
public import AcornVerif.CurrentCheckpoint

@[expose] public section

namespace AcornVerif.ExperienceConsumption

open Acorn Acorn.Features Acorn.Handcrafted
open AcornVerif.Intent AcornVerif.Intent.WorldInterface AcornVerif.Intent.OneStream
open AcornVerif.Intent.MissionTheorem AcornVerif.CurrentAccounting
open AcornVerif.CurrentHostLoop AcornVerif.CurrentCheckpoint

inductive DataSource where
  | arriving
  | stored (lag : Nat)
  | external
  deriving DecidableEq

def DataSource.toDatum : DataSource → OneStream.Datum
  | .arriving => .stream 0
  | .stored lag => .stream (lag + 1)
  | .external => .other

theorem DataSource.toDatum_arriving_iff (source : DataSource) :
    source.toDatum = .stream 0 ↔ source = .arriving := by
  cases source <;> simp [DataSource.toDatum]

inductive MemoryRole where
  | learnedParameters
  | creditAssignment
  | designedState
  | searchControlQuery
  | accounting
  deriving DecidableEq

inductive QueryOrigin where
  | currentState
  | searchControlState
  deriving DecidableEq

inductive ConsumptionEvent (Site : Type) where
  | direct (site : Site) (source : DataSource)
  | creditTrace (site : Site)
  | modelPlan (site : Site) (origin : QueryOrigin)
  | stateMaintenance (role : MemoryRole)
  | reset
  deriving DecidableEq

def ConsumptionEvent.toUpdate {Site : Type} : ConsumptionEvent Site → OneStream.Update
  | .direct _ source => .learn source.toDatum
  | .creditTrace _ => .other
  | .modelPlan _ _ => .plan
  | .stateMaintenance _ => .other
  | .reset => .reset

def ConsumptionEvent.directSite? {Site : Type} : ConsumptionEvent Site → Option Site
  | .direct site _ => some site
  | _ => none

def directSites {Site : Type} (events : List (ConsumptionEvent Site)) : List Site :=
  events.filterMap ConsumptionEvent.directSite?

def OnArrival {Site : Type} (events : List (ConsumptionEvent Site)) : Prop :=
  ∀ site source, ConsumptionEvent.direct site source ∈ events → source = .arriving

def OncePerSitePerStep {Site : Type} (events : List (ConsumptionEvent Site)) : Prop :=
  (directSites events).Nodup

def OnceOnlyNoReplay {Site : Type} (events : List (ConsumptionEvent Site)) : Prop :=
  OnArrival events ∧ OncePerSitePerStep events

def ConsumesAt {Site : Type} (step : Nat) (site : Site) (experience : Nat) :
    ConsumptionEvent Site → Prop
  | .direct s .arriving => s = site ∧ experience = step
  | .direct s (.stored lag) => s = site ∧ experience + lag + 1 = step
  | _ => False

def consumesAtBool {Site : Type} [DecidableEq Site] (step : Nat) (site : Site) (experience : Nat) :
    ConsumptionEvent Site → Bool
  | .direct s .arriving => decide (s = site ∧ experience = step)
  | .direct s (.stored lag) => decide (s = site ∧ experience + lag + 1 = step)
  | _ => false

def directCountInStep {Site : Type} [DecidableEq Site] (events : List (ConsumptionEvent Site))
    (step : Nat) (site : Site) (experience : Nat) : Nat :=
  (events.filter (consumesAtBool step site experience)).length

def directCountUpTo {Site : Type} [DecidableEq Site]
    (trace : Nat → List (ConsumptionEvent Site)) (horizon : Nat) (site : Site)
    (experience : Nat) : Nat :=
  ((List.range horizon).map fun step => directCountInStep (trace step) step site experience).sum

theorem consumesAtBool_eq_true {Site : Type} [DecidableEq Site] (step : Nat) (site : Site)
    (experience : Nat) (event : ConsumptionEvent Site) :
    consumesAtBool step site experience event = true ↔ ConsumesAt step site experience event := by
  cases event with
  | direct s source =>
    cases source <;> simp [consumesAtBool, ConsumesAt]
  | creditTrace _ => simp [consumesAtBool, ConsumesAt]
  | modelPlan _ _ => simp [consumesAtBool, ConsumesAt]
  | stateMaintenance _ => simp [consumesAtBool, ConsumesAt]
  | reset => simp [consumesAtBool, ConsumesAt]

theorem onArrival_iff_toUpdate {Site : Type} (events : List (ConsumptionEvent Site)) :
    OnArrival events ↔
      ∀ datum, OneStream.Update.learn datum ∈ events.map ConsumptionEvent.toUpdate →
        datum = .stream 0 := by
  constructor
  · intro arrived datum listed
    obtain ⟨event, held, same⟩ := List.mem_map.mp listed
    cases event with
    | direct site source =>
      have exact := OneStream.Update.learn.inj same.symm
      rw [exact, arrived site source held]
      rfl
    | creditTrace _ => cases same
    | modelPlan _ _ => cases same
    | stateMaintenance _ => cases same
    | reset => cases same
  · intro learned site source held
    have mapped : OneStream.Update.learn source.toDatum ∈ events.map ConsumptionEvent.toUpdate :=
      List.mem_map.mpr ⟨.direct site source, held, rfl⟩
    exact (DataSource.toDatum_arriving_iff source).mp (learned source.toDatum mapped)

theorem plan_mem_toUpdate_iff {Site : Type} (events : List (ConsumptionEvent Site)) :
    OneStream.Update.plan ∈ events.map ConsumptionEvent.toUpdate ↔
      ∃ site origin, ConsumptionEvent.modelPlan site origin ∈ events := by
  constructor
  · intro listed
    obtain ⟨event, held, same⟩ := List.mem_map.mp listed
    cases event with
    | modelPlan site origin => exact ⟨site, origin, held⟩
    | direct _ _ => cases same
    | creditTrace _ => cases same
    | stateMaintenance _ => cases same
    | reset => cases same
  · rintro ⟨site, origin, held⟩
    exact List.mem_map.mpr ⟨.modelPlan site origin, held, rfl⟩

theorem reset_not_mem_toUpdate_iff {Site : Type} (events : List (ConsumptionEvent Site)) :
    OneStream.Update.reset ∉ events.map ConsumptionEvent.toUpdate ↔
      ConsumptionEvent.reset ∉ events := by
  constructor
  · intro absent held
    exact absent (List.mem_map.mpr ⟨.reset, held, rfl⟩)
  · intro absent listed
    obtain ⟨event, held, same⟩ := List.mem_map.mp listed
    cases event with
    | reset => exact absent held
    | direct _ _ => cases same
    | creditTrace _ => cases same
    | modelPlan _ _ => cases same
    | stateMaintenance _ => cases same

theorem direct_mem_toUpdate_iff {Site : Type} (events : List (ConsumptionEvent Site)) :
    (∃ datum, OneStream.Update.learn datum ∈ events.map ConsumptionEvent.toUpdate) ↔
      ∃ site source, ConsumptionEvent.direct site source ∈ events := by
  constructor
  · rintro ⟨datum, listed⟩
    obtain ⟨event, held, same⟩ := List.mem_map.mp listed
    cases event with
    | direct site source => exact ⟨site, source, held⟩
    | creditTrace _ => cases same
    | modelPlan _ _ => cases same
    | stateMaintenance _ => cases same
    | reset => cases same
  · rintro ⟨site, source, held⟩
    exact ⟨source.toDatum, List.mem_map.mpr ⟨.direct site source, held, rfl⟩⟩

theorem onceOnly_noReplay_past {Site : Type} {events : List (ConsumptionEvent Site)}
    (valid : OnceOnlyNoReplay events) {step experience : Nat} {site : Site}
    {event : ConsumptionEvent Site} (held : event ∈ events)
    (consumed : ConsumesAt step site experience event) : experience = step := by
  cases event with
  | direct s source =>
    have arrived := valid.1 s source held
    subst arrived
    exact consumed.2
  | creditTrace _ => exact False.elim consumed
  | modelPlan _ _ => exact False.elim consumed
  | stateMaintenance _ => exact False.elim consumed
  | reset => exact False.elim consumed

theorem onceOnly_directCountInStep_eq_zero_of_ne {Site : Type} [DecidableEq Site]
    {events : List (ConsumptionEvent Site)} (valid : OnceOnlyNoReplay events)
    {step experience : Nat} (site : Site) (differ : experience ≠ step) :
    directCountInStep events step site experience = 0 := by
  unfold directCountInStep
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro event held hit
  have consumed := (consumesAtBool_eq_true step site experience event).mp hit
  exact differ (onceOnly_noReplay_past valid held consumed)

private theorem filter_length_le_one_of_directSites_nodup {Site : Type} [DecidableEq Site]
    (step experience : Nat) (site : Site) :
    ∀ (events : List (ConsumptionEvent Site)),
      (directSites events).Nodup →
      (events.filter (consumesAtBool step site experience)).length ≤ 1 := by
  intro events nodup
  induction events with
  | nil => simp
  | cons head rest ih =>
    cases head with
    | direct s source =>
      simp only [directSites, List.filterMap_cons, ConsumptionEvent.directSite?, List.nodup_cons]
        at nodup
      obtain ⟨absent, restNodup⟩ := nodup
      by_cases hit : consumesAtBool step site experience (.direct s source) = true
      · have consumed := (consumesAtBool_eq_true step site experience (.direct s source)).mp hit
        have sameSite : s = site := by
          cases source with
          | arriving => exact consumed.1
          | stored _ => exact consumed.1
          | external => exact False.elim consumed
        subst sameSite
        have tailZero : rest.filter (consumesAtBool step s experience) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro other held hitOther
          have consumedOther := (consumesAtBool_eq_true step s experience other).mp hitOther
          cases other with
          | direct s' src' =>
            have eqSite : s' = s := by
              cases src' with
              | arriving => exact consumedOther.1
              | stored _ => exact consumedOther.1
              | external => exact False.elim consumedOther
            subst eqSite
            exact absent (List.mem_filterMap.mpr ⟨.direct s' src', held, rfl⟩)
          | creditTrace _ => exact False.elim consumedOther
          | modelPlan _ _ => exact False.elim consumedOther
          | stateMaintenance _ => exact False.elim consumedOther
          | reset => exact False.elim consumedOther
        simp [hit, tailZero]
      · have hitFalse : consumesAtBool step site experience (.direct s source) = false :=
          Bool.eq_false_iff.mpr hit
        simp only [List.filter_cons, hitFalse]
        exact ih restNodup
    | creditTrace _ =>
      simp only [directSites, List.filterMap_cons, ConsumptionEvent.directSite?] at nodup
      simp only [List.filter_cons, consumesAtBool]
      exact ih nodup
    | modelPlan _ _ =>
      simp only [directSites, List.filterMap_cons, ConsumptionEvent.directSite?] at nodup
      simp only [List.filter_cons, consumesAtBool]
      exact ih nodup
    | stateMaintenance _ =>
      simp only [directSites, List.filterMap_cons, ConsumptionEvent.directSite?] at nodup
      simp only [List.filter_cons, consumesAtBool]
      exact ih nodup
    | reset =>
      simp only [directSites, List.filterMap_cons, ConsumptionEvent.directSite?] at nodup
      simp only [List.filter_cons, consumesAtBool]
      exact ih nodup

theorem onceOnly_directCountInStep_le_one {Site : Type} [DecidableEq Site]
    {events : List (ConsumptionEvent Site)} (valid : OnceOnlyNoReplay events)
    (step : Nat) (site : Site) (experience : Nat) :
    directCountInStep events step site experience ≤ 1 :=
  filter_length_le_one_of_directSites_nodup step experience site events valid.2

theorem onceOnly_global_le_one {Site : Type} [DecidableEq Site]
    (trace : Nat → List (ConsumptionEvent Site))
    (valid : ∀ step, OnceOnlyNoReplay (trace step))
    (horizon : Nat) (site : Site) (experience : Nat) :
    directCountUpTo trace horizon site experience ≤ 1 := by
  unfold directCountUpTo
  induction horizon with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    by_cases here : experience = n
    · subst here
      have prevZero : ((List.range experience).map
          fun step => directCountInStep (trace step) step site experience).sum = 0 := by
        apply List.sum_eq_zero
        intro count listed
        obtain ⟨step, inRange, rfl⟩ := List.mem_map.mp listed
        have lt : step < experience := List.mem_range.mp inRange
        exact onceOnly_directCountInStep_eq_zero_of_ne (valid step) site (by omega)
      rw [prevZero, Nat.zero_add]
      exact onceOnly_directCountInStep_le_one (valid experience) experience site experience
    · have zeroHere : directCountInStep (trace n) n site experience = 0 :=
        onceOnly_directCountInStep_eq_zero_of_ne (valid n) site here
      rw [zeroHere, Nat.add_zero]
      exact ih

theorem onceOnly_stream_order {Site : Type} (trace : Nat → List (ConsumptionEvent Site))
    (valid : ∀ step, OnceOnlyNoReplay (trace step))
    {t₁ t₂ k₁ k₂ : Nat} {s₁ s₂ : Site} {e₁ e₂ : ConsumptionEvent Site}
    (h₁ : e₁ ∈ trace t₁) (c₁ : ConsumesAt t₁ s₁ k₁ e₁)
    (h₂ : e₂ ∈ trace t₂) (c₂ : ConsumesAt t₂ s₂ k₂ e₂)
    (earlier : t₁ < t₂) : k₁ < k₂ := by
  rw [onceOnly_noReplay_past (valid t₁) h₁ c₁, onceOnly_noReplay_past (valid t₂) h₂ c₂]
  exact earlier

structure ConsumingSystem (Site : Type) extends WorldInterface.System where
  events : Memory → Obs × Rat → List (ConsumptionEvent Site)
  work : Memory → Obs × Rat → Nat
  resume : Memory → Memory

namespace ConsumingSystem

variable {Site : Type} (w : ConsumingSystem Site)

def stepEvents (s : w.State) (m : w.Memory) (e : w.Input) : List (ConsumptionEvent Site) :=
  w.events m (w.given s m e)

def toLearner : OneStream.Learner where
  toSystem := w.toSystem
  updates := fun m o => (w.events m o).map ConsumptionEvent.toUpdate
  work := w.work
  resume := w.resume

def OnArrivalOnRuns : Prop :=
  ∀ ins t s m, w.Takes ins t s m → OnArrival (w.stepEvents s m (ins t))

def OnceOnlyOnRuns : Prop :=
  ∀ ins t s m, w.Takes ins t s m → OnceOnlyNoReplay (w.stepEvents s m (ins t))

theorem onArrivalOnRuns_iff_learnsOnArrival :
    w.OnArrivalOnRuns ↔ OneStream.learnsOnArrival.holds w.toLearner := by
  constructor
  · intro arrived ins t s m takes datum listed
    exact (onArrival_iff_toUpdate (w.stepEvents s m (ins t))).mp (arrived ins t s m takes)
      datum listed
  · intro learned ins t s m takes
    exact (onArrival_iff_toUpdate (w.stepEvents s m (ins t))).mpr (learned ins t s m takes)

theorem onceOnlyOnRuns_implies_learnsOnArrival (valid : w.OnceOnlyOnRuns) :
    OneStream.learnsOnArrival.holds w.toLearner :=
  w.onArrivalOnRuns_iff_learnsOnArrival.mp fun ins t s m takes => (valid ins t s m takes).1

end ConsumingSystem

def consumingLearner {Site : Type} (W : World) (A : WorldInterface.Agent W.Obs W.Act)
    (ev : A.Memory → W.Obs × Rat → List (ConsumptionEvent Site))
    (cost : A.Memory → W.Obs × Rat → Nat) (back : A.Memory → A.Memory) :
    ConsumingSystem Site where
  toSystem := couple W A
  events := ev
  work := cost
  resume := back

theorem rung_learnsOnArrival_of_onceOnly {Site : Type} (r : Rung)
    (ev : r.agent.Memory → r.Obs × Rat → List (ConsumptionEvent Site))
    (factors : ∀ m o, r.updates m o = (ev m o).map ConsumptionEvent.toUpdate)
    (valid : ∀ i ins t s m, (r.learner i).Takes ins t s m →
      OnceOnlyNoReplay (ev m ((r.learner i).given s m (ins t)))) :
    MissionTheorem.LearnsOnArrival r := by
  intro i ins t s m takes datum listed
  have stepEq : (r.learner i).stepUpdates s m (ins t) =
      (ev m ((r.learner i).given s m (ins t))).map ConsumptionEvent.toUpdate :=
    factors m ((r.learner i).given s m (ins t))
  rw [stepEq] at listed
  exact (onArrival_iff_toUpdate _).mp (valid i ins t s m takes).1 datum listed

section Adequacy

def onlineMultiComponentEvents : List (ConsumptionEvent (Fin 3)) :=
  [.direct ⟨0, by decide⟩ .arriving,
   .direct ⟨1, by decide⟩ .arriving,
   .direct ⟨2, by decide⟩ .arriving,
   .creditTrace ⟨0, by decide⟩,
   .stateMaintenance .accounting]

def onlineMultiComponent : ConsumingSystem (Fin 3) :=
  consumingLearner mirror lastSeen (fun _ _ => onlineMultiComponentEvents) (fun _ _ => 5) id

theorem onlineMultiComponent_onceOnly : onlineMultiComponent.OnceOnlyOnRuns := by
  intro ins t s m _
  change OnceOnlyNoReplay onlineMultiComponentEvents
  constructor
  · intro site source held
    simp only [onlineMultiComponentEvents, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with h | h | h | h | h
    · exact (ConsumptionEvent.direct.inj h).2
    · exact (ConsumptionEvent.direct.inj h).2
    · exact (ConsumptionEvent.direct.inj h).2
    · cases h
    · cases h
  · change ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] : List (Fin 3)).Nodup
    decide

theorem onlineMultiComponent_meets : oneStream.Meets onlineMultiComponent.toLearner := by
  change oneStream.Meets
    (OneStream.learner mirror lastSeen
      (fun _ _ => onlineMultiComponentEvents.map ConsumptionEvent.toUpdate) (fun _ _ => 5) id)
  refine OneStream.learner_meets mirror lastSeen _ _ id ?_
    ⟨5, fun _ _ => ⟨Nat.le_refl _, by decide⟩⟩ lastSeen_finite
    (.inl fun _ _ => ⟨.stream 0, List.mem_cons_self⟩) ?_ ?_ (fun _ => rfl)
  · intro _ _ datum listed
    exact (onArrival_iff_toUpdate onlineMultiComponentEvents).mp
      (onlineMultiComponent_onceOnly neverStop 0 false false
        (takes_first (w := onlineMultiComponent.toSystem) rfl)).1 datum listed
  · right
    intro _ _ listed
    simp only [onlineMultiComponentEvents, List.map, ConsumptionEvent.toUpdate, DataSource.toDatum,
      List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with h | h | h | h | h <;> cases h
  · intro _ _ listed
    simp only [onlineMultiComponentEvents, List.map, ConsumptionEvent.toUpdate, DataSource.toDatum,
      List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with h | h | h | h | h <;> cases h

structure ModelPlanPure (ModelState QueryKey Target Value : Type) where
  predictTarget : ModelState → QueryKey → Target
  planUpdate : Value → QueryKey → Target → Value

def modelPlannerEvents : List (ConsumptionEvent Unit) :=
  [.direct () .arriving,
   .modelPlan () .currentState,
   .modelPlan () .searchControlState,
   .stateMaintenance .searchControlQuery]

def modelPlanner : ConsumingSystem Unit :=
  consumingLearner mirror lastSeen (fun _ _ => modelPlannerEvents) (fun _ _ => 4) id

theorem modelPlanner_onceOnly : modelPlanner.OnceOnlyOnRuns := by
  intro ins t s m _
  change OnceOnlyNoReplay modelPlannerEvents
  constructor
  · intro site source held
    simp only [modelPlannerEvents, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with h | h | h | h
    · exact (ConsumptionEvent.direct.inj h).2
    · cases h
    · cases h
    · cases h
  · change ([()] : List Unit).Nodup
    decide

theorem modelPlanner_meets : oneStream.Meets modelPlanner.toLearner := by
  change oneStream.Meets
    (OneStream.learner mirror lastSeen
      (fun _ _ => modelPlannerEvents.map ConsumptionEvent.toUpdate) (fun _ _ => 4) id)
  refine OneStream.learner_meets mirror lastSeen _ _ id ?_
    ⟨4, fun _ _ => ⟨Nat.le_refl _, by decide⟩⟩ lastSeen_finite
    (.inl fun _ _ => ⟨.stream 0, List.mem_cons_self⟩) ?_ ?_ (fun _ => rfl)
  · intro _ _ datum listed
    exact (onArrival_iff_toUpdate modelPlannerEvents).mp
      (modelPlanner_onceOnly neverStop 0 false false
        (takes_first (w := modelPlanner.toSystem) rfl)).1 datum listed
  · left
    intro _ _
    simp [modelPlannerEvents, ConsumptionEvent.toUpdate]
  · intro _ _ listed
    simp only [modelPlannerEvents, List.map, ConsumptionEvent.toUpdate, DataSource.toDatum,
      List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with h | h | h | h <;> cases h

def fixedWindowAgent : WorldInterface.Agent Bool Bool where
  Memory := Bool × Bool
  initial := (false, false)
  act m o := (m.1 || o.1, (o.1, m.1))

theorem fixedWindowAgent_finite : ∃ L : List fixedWindowAgent.Memory, ∀ m, m ∈ L :=
  ⟨[(false, false), (false, true), (true, false), (true, true)], fun m => by
    rcases m with ⟨_ | _, _ | _⟩
    · exact .head _
    · exact .tail _ (.head _)
    · exact .tail _ (.tail _ (.head _))
    · exact .tail _ (.tail _ (.tail _ (.head _)))⟩

def fixedWindowStateEvents : List (ConsumptionEvent Unit) :=
  [.direct () .arriving, .stateMaintenance .designedState]

def fixedWindowReplayEvents : List (ConsumptionEvent Unit) :=
  [.direct () .arriving, .direct () (.stored 0), .stateMaintenance .designedState]

def fixedWindowStateAgent : ConsumingSystem Unit :=
  consumingLearner mirror fixedWindowAgent (fun _ _ => fixedWindowStateEvents) (fun _ _ => 2) id

def fixedWindowReplayAgent : ConsumingSystem Unit :=
  consumingLearner mirror fixedWindowAgent (fun _ _ => fixedWindowReplayEvents) (fun _ _ => 3) id

theorem fixedWindowStateAgent_onceOnly : fixedWindowStateAgent.OnceOnlyOnRuns := by
  intro ins t s m _
  change OnceOnlyNoReplay fixedWindowStateEvents
  constructor
  · intro site source held
    simp only [fixedWindowStateEvents, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with h | h
    · exact (ConsumptionEvent.direct.inj h).2
    · cases h
  · change ([()] : List Unit).Nodup
    decide

theorem fixedWindowStateAgent_meets : oneStream.Meets fixedWindowStateAgent.toLearner := by
  change oneStream.Meets
    (OneStream.learner mirror fixedWindowAgent
      (fun _ _ => fixedWindowStateEvents.map ConsumptionEvent.toUpdate) (fun _ _ => 2) id)
  refine OneStream.learner_meets mirror fixedWindowAgent _ _ id ?_
    ⟨2, fun _ _ => ⟨Nat.le_refl _, by decide⟩⟩ fixedWindowAgent_finite
    (.inl fun _ _ => ⟨.stream 0, List.mem_cons_self⟩) ?_ ?_ (fun _ => rfl)
  · intro _ _ datum listed
    exact (onArrival_iff_toUpdate fixedWindowStateEvents).mp
      (fixedWindowStateAgent_onceOnly neverStop 0 false (false, false)
        (takes_first (w := fixedWindowStateAgent.toSystem) rfl)).1 datum listed
  · right
    intro _ _ listed
    simp only [fixedWindowStateEvents, List.map, ConsumptionEvent.toUpdate, DataSource.toDatum,
      List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with h | h <;> cases h
  · intro _ _ listed
    simp only [fixedWindowStateEvents, List.map, ConsumptionEvent.toUpdate, DataSource.toDatum,
      List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with h | h <;> cases h

theorem fixedWindowReplayAgent_refused : ¬ fixedWindowReplayAgent.OnceOnlyOnRuns := by
  intro valid
  have step0 := (valid neverStop 0 false (false, false)
    (takes_first (w := fixedWindowReplayAgent.toSystem) rfl)).1
  have bad := step0 () (.stored 0)
    (by simp [ConsumingSystem.stepEvents, fixedWindowReplayAgent, consumingLearner,
      fixedWindowReplayEvents])
  cases bad

theorem useAndTiming_separates_fixedWindow :
    fixedWindowStateAgent.toSystem = fixedWindowReplayAgent.toSystem ∧
      fixedWindowStateAgent.OnceOnlyOnRuns ∧
      oneStream.Meets fixedWindowStateAgent.toLearner ∧
      ¬ fixedWindowReplayAgent.OnceOnlyOnRuns ∧
      ¬ OneStream.learnsOnArrival.holds fixedWindowReplayAgent.toLearner := by
  refine ⟨rfl, fixedWindowStateAgent_onceOnly, fixedWindowStateAgent_meets,
    fixedWindowReplayAgent_refused, ?_⟩
  intro learned
  have step0 := learned neverStop 0 false (false, false)
    (takes_first (w := fixedWindowReplayAgent.toSystem) rfl) (.stream 1)
    (by simp [ConsumingSystem.toLearner, OneStream.Learner.stepUpdates, fixedWindowReplayAgent,
      consumingLearner, fixedWindowReplayEvents, ConsumptionEvent.toUpdate, DataSource.toDatum])
  cases step0

def replayBufferEvents : List (ConsumptionEvent Unit) :=
  [.direct () .arriving, .direct () (.stored 0)]

def replayBufferAgent : ConsumingSystem Unit :=
  consumingLearner mirror lastSeen (fun _ _ => replayBufferEvents) (fun _ _ => 2) id

theorem replayBufferAgent_refused :
    ¬ replayBufferAgent.OnceOnlyOnRuns ∧
      ¬ OneStream.learnsOnArrival.holds replayBufferAgent.toLearner := by
  have notLearned : ¬ OneStream.learnsOnArrival.holds replayBufferAgent.toLearner := by
    intro learned
    have bad := learned neverStop 0 false false
      (takes_first (w := replayBufferAgent.toSystem) rfl) (.stream 1)
      (by simp [ConsumingSystem.toLearner, OneStream.Learner.stepUpdates, replayBufferAgent,
        consumingLearner, replayBufferEvents, ConsumptionEvent.toUpdate, DataSource.toDatum])
    cases bad
  exact ⟨fun h => notLearned (replayBufferAgent.onceOnlyOnRuns_implies_learnsOnArrival h),
    notLearned⟩

def delayedLearnerEvents : List (ConsumptionEvent Unit) :=
  [.direct () (.stored 0)]

def delayedLearnerAgent : ConsumingSystem Unit :=
  consumingLearner mirror lastSeen (fun _ _ => delayedLearnerEvents) (fun _ _ => 1) id

theorem delayedLearnerAgent_refused :
    ¬ delayedLearnerAgent.OnceOnlyOnRuns ∧
      ¬ OneStream.learnsOnArrival.holds delayedLearnerAgent.toLearner := by
  have notLearned : ¬ OneStream.learnsOnArrival.holds delayedLearnerAgent.toLearner := by
    intro learned
    have bad := learned neverStop 0 false false
      (takes_first (w := delayedLearnerAgent.toSystem) rfl) (.stream 1)
      (by simp [ConsumingSystem.toLearner, OneStream.Learner.stepUpdates, delayedLearnerAgent,
        consumingLearner, delayedLearnerEvents, ConsumptionEvent.toUpdate, DataSource.toDatum])
    cases bad
  exact ⟨fun h => notLearned (delayedLearnerAgent.onceOnlyOnRuns_implies_learnsOnArrival h),
    notLearned⟩

def externalDatumEvents : List (ConsumptionEvent Unit) :=
  [.direct () .external]

def externalDatumAgent : ConsumingSystem Unit :=
  consumingLearner mirror lastSeen (fun _ _ => externalDatumEvents) (fun _ _ => 1) id

theorem externalDatumAgent_refused :
    ¬ externalDatumAgent.OnceOnlyOnRuns ∧
      ¬ OneStream.learnsOnArrival.holds externalDatumAgent.toLearner := by
  have notLearned : ¬ OneStream.learnsOnArrival.holds externalDatumAgent.toLearner := by
    intro learned
    have bad := learned neverStop 0 false false
      (takes_first (w := externalDatumAgent.toSystem) rfl) .other
      (by simp [ConsumingSystem.toLearner, OneStream.Learner.stepUpdates, externalDatumAgent,
        consumingLearner, externalDatumEvents, ConsumptionEvent.toUpdate, DataSource.toDatum])
    cases bad
  exact ⟨fun h => notLearned (externalDatumAgent.onceOnlyOnRuns_implies_learnsOnArrival h),
    notLearned⟩

def doubleDirectEvents : List (ConsumptionEvent Unit) :=
  [.direct () .arriving, .direct () .arriving]

def doubleDirectSameSite : ConsumingSystem Unit :=
  consumingLearner mirror lastSeen (fun _ _ => doubleDirectEvents) (fun _ _ => 2) id

theorem doubleDirectSameSite_meets_oneStream :
    oneStream.Meets doubleDirectSameSite.toLearner := by
  change oneStream.Meets
    (OneStream.learner mirror lastSeen
      (fun _ _ => doubleDirectEvents.map ConsumptionEvent.toUpdate) (fun _ _ => 2) id)
  refine OneStream.learner_meets mirror lastSeen _ _ id ?_
    ⟨2, fun _ _ => ⟨Nat.le_refl _, by decide⟩⟩ lastSeen_finite
    (.inl fun _ _ => ⟨.stream 0, List.mem_cons_self⟩) ?_ ?_ (fun _ => rfl)
  · intro _ _ datum listed
    simp only [doubleDirectEvents, List.map, ConsumptionEvent.toUpdate, DataSource.toDatum,
      List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with h | h <;> exact OneStream.Update.learn.inj h
  · right
    intro _ _ listed
    simp only [doubleDirectEvents, List.map, ConsumptionEvent.toUpdate, DataSource.toDatum,
      List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with h | h <;> cases h
  · intro _ _ listed
    simp only [doubleDirectEvents, List.map, ConsumptionEvent.toUpdate, DataSource.toDatum,
      List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with h | h <;> cases h

theorem doubleDirectSameSite_refused : ¬ doubleDirectSameSite.OnceOnlyOnRuns := by
  intro valid
  have nodup := (valid neverStop 0 false false
    (takes_first (w := doubleDirectSameSite.toSystem) rfl)).2
  simp [OncePerSitePerStep, directSites, ConsumingSystem.stepEvents, doubleDirectSameSite,
    consumingLearner, doubleDirectEvents, ConsumptionEvent.directSite?] at nodup

theorem learnsOnArrival_not_implies_onceOnly :
    ∃ w : ConsumingSystem Unit,
      oneStream.Meets w.toLearner ∧
      OneStream.learnsOnArrival.holds w.toLearner ∧
      ¬ w.OnceOnlyOnRuns :=
  ⟨doubleDirectSameSite, doubleDirectSameSite_meets_oneStream,
    (oneStream_meets.mp doubleDirectSameSite_meets_oneStream).1,
    doubleDirectSameSite_refused⟩

end Adequacy

section Mechanisms

variable {config : Acorn.Config} {dimension : Dimension} {actions : Nat}

private theorem vec_get_eq {α : Type} {n : Nat} (v : Vector α n) (i : Fin n) :
    v.get i = v[i.val] :=
  rfl

def SameNumericTransientBeta (first second : NumericState config dimension) : Prop :=
  first.rails = second.rails ∧
    first.transient = second.transient ∧
    first.alpha = second.alpha ∧
    ∀ i : FeatIdx dimension, (first.beta[i.val]).value = (second.beta[i.val]).value

theorem SameNumericTransientBeta.refl (state : NumericState config dimension) :
    SameNumericTransientBeta state state :=
  ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem SameNumericTransientBeta.trans {first middle second : NumericState config dimension}
    (h₁ : SameNumericTransientBeta first middle)
    (h₂ : SameNumericTransientBeta middle second) :
    SameNumericTransientBeta first second :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
    fun i => (h₁.2.2.2 i).trans (h₂.2.2.2 i)⟩

def SameControllerWeights (first second : Controller config dimension actions) : Prop :=
  ∀ a : Action actions, first.learners[a.val].state.weights = second.learners[a.val].state.weights

def SameControllerTransientBeta (first second : Controller config dimension actions) : Prop :=
  first.vOld = second.vOld ∧
    first.vDelta = second.vDelta ∧
    first.restartPending = second.restartPending ∧
    ∀ a : Action actions,
      SameNumericTransientBeta first.learners[a.val].state second.learners[a.val].state

theorem SameControllerTransientBeta.refl (controller : Controller config dimension actions) :
    SameControllerTransientBeta controller controller :=
  ⟨rfl, rfl, rfl, fun _ => SameNumericTransientBeta.refl _⟩

theorem SameControllerTransientBeta.trans
    {first middle second : Controller config dimension actions}
    (h₁ : SameControllerTransientBeta first middle)
    (h₂ : SameControllerTransientBeta middle second) :
    SameControllerTransientBeta first second :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
    fun a => (h₁.2.2.2 a).trans (h₂.2.2.2 a)⟩

def SameTransitionWeights {criterion : Criterion}
    (first second : Transition dimension criterion) : Prop :=
  first.ranked = second.ranked ∧
    (∀ i : RankIdx dimension,
      first.rows[i.val].state.weights = second.rows[i.val].state.weights) ∧
    (∀ a : Action metaCount.word.toNat,
      first.deviations[a.val].state.weights = second.deviations[a.val].state.weights)

def SameModelWeights : {criterion : Criterion} →
    Model dimension criterion → Model dimension criterion → Prop
  | .discounted, .discounted r₁ c₁ t₁, .discounted r₂ c₂ t₂ =>
    r₁.state.weights = r₂.state.weights ∧ c₁.state.weights = c₂.state.weights ∧
      SameTransitionWeights t₁ t₂
  | .differential, .differential r₁ c₁ d₁ t₁, .differential r₂ c₂ d₂ t₂ =>
    r₁.state.weights = r₂.state.weights ∧ c₁.state.weights = c₂.state.weights ∧
      d₁.state.weights = d₂.state.weights ∧ SameTransitionWeights t₁ t₂

theorem swiftTd_writeWeight_preserves_transient_beta (state : NumericState config dimension)
    (idx : FeatIdx dimension) (raw : Binary32) :
    SameNumericTransientBeta (state.writeWeight idx raw) state :=
  ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem swiftTd_planWeightsGo_preserves_transient_beta (scale delta : Binary32)
    (indices : List (FeatIdx dimension)) (alphas : List Binary32)
    (state : NumericState config dimension) :
    SameNumericTransientBeta
      (NumericState.planWeightsGo scale delta indices alphas state) state := by
  induction indices generalizing alphas state with
  | nil =>
    rw [NumericState.planWeightsGo_def]
    exact SameNumericTransientBeta.refl state
  | cons idx rest ih =>
    cases alphas with
    | nil =>
      rw [NumericState.planWeightsGo_def]
      exact SameNumericTransientBeta.refl state
    | cons alpha more =>
      rw [NumericState.planWeightsGo_def]
      let next := state.writeWeight idx
        ((state.weights.get idx).value.add ((scale.mul alpha).mul delta))
      exact (ih more next).trans (swiftTd_writeWeight_preserves_transient_beta state idx _)

theorem swiftTd_planStep_preserves_transient_beta (state : NumericState config dimension)
    (features : SwiftTd.ActiveSet dimension) (target : Binary32) :
    SameNumericTransientBeta (state.planStep config features target).1 state := by
  rw [NumericState.planStep_def]
  dsimp only
  split
  · exact SameNumericTransientBeta.refl state
  · exact swiftTd_planWeightsGo_preserves_transient_beta _ _ _ _ state

theorem swiftTd_secondLoopElementAt_preserves_weights (overshoot : Bool)
    (scale oneSubT alpha : Binary32) (state : NumericState config dimension)
    (vDelta : Binary32) (idx : FeatIdx dimension) :
    (NumericState.secondLoopElementAt overshoot scale oneSubT alpha state vDelta idx).1.weights =
      state.weights := by
  cases overshoot <;> rfl

theorem swiftTd_learnSecondLoopGo_preserves_weights (overshoot : Bool)
    (scale oneSubT : Binary32) (indices : List (FeatIdx dimension)) (alphas : List Binary32)
    (state : NumericState config dimension) (vDelta : Binary32) :
    (NumericState.learnSecondLoopGo overshoot scale oneSubT indices alphas state vDelta).1.weights =
      state.weights := by
  induction indices generalizing alphas state vDelta with
  | nil =>
    rw [NumericState.learnSecondLoopGo_def]
  | cons idx rest ih =>
    cases alphas with
    | nil =>
      rw [NumericState.learnSecondLoopGo_def]
    | cons alpha more =>
      rw [NumericState.learnSecondLoopGo_def]
      dsimp only
      exact (ih more _ _).trans
        (swiftTd_secondLoopElementAt_preserves_weights
          overshoot scale oneSubT alpha state vDelta idx)

theorem swiftTd_learnSecondLoop_preserves_weights (state : NumericState config dimension)
    (features : SwiftTd.ActiveSet dimension) (vDelta : Binary32) :
    (state.learnSecondLoop config features vDelta).1.weights = state.weights := by
  rw [NumericState.learnSecondLoop_def]
  exact swiftTd_learnSecondLoopGo_preserves_weights _ _ _ _ _ state vDelta

theorem swiftTd_clearTransient_preserves_weights_and_empty
    (state : NumericState config dimension) :
    state.clearTransient.weights = state.weights ∧
      state.clearTransient.transient.eligible = #[] := by
  rw [NumericState.clearTransient_def, TransientState.zero_def]
  exact ⟨rfl, rfl⟩

theorem swiftTd_beginTrajectory_preserves_weights (state : NumericState config dimension)
    (features : SwiftTd.ActiveSet dimension) :
    (state.beginTrajectory config features).weights = state.weights := by
  rw [NumericState.beginTrajectory_def]
  dsimp only
  exact (swiftTd_learnSecondLoop_preserves_weights state.clearTransient features .zero).trans
    (swiftTd_clearTransient_preserves_weights_and_empty state).1

theorem swiftTd_clearFeatureRegisters_preserves_weights (state : NumericState config dimension)
    (idx : FeatIdx dimension) :
    (state.clearFeatureRegisters idx).weights = state.weights := by
  simp only [NumericState.clearFeatureRegisters, NumericState.writeLastAlpha,
    NumericState.writeHTemp, NumericState.writeHOld, NumericState.writeH,
    NumericState.writeDeltaWeight, NumericState.writeZDelta, NumericState.writeZBar,
    NumericState.writeP, NumericState.writeZ]

private theorem list_foldl_preserves {α β : Type} (P : α → Prop) (f : α → β → α)
    (step : ∀ a b, P a → P (f a b)) (items : List β) (init : α) (h : P init) :
    P (items.foldl f init) := by
  induction items generalizing init with
  | nil => exact h
  | cons b rest ih => exact ih (f init b) (step init b h)

private theorem array_foldl_preserves {α β : Type} (P : α → Prop) (f : α → β → α)
    (step : ∀ a b, P a → P (f a b)) (items : Array β) (init : α) (h : P init) :
    P (items.foldl f init) := by
  rw [← Array.foldl_toList]
  exact list_foldl_preserves P f step items.toList init h

theorem swiftTd_releaseEligible_preserves_weights_and_empty
    (state : NumericState config dimension) :
    state.releaseEligible.weights = state.weights ∧
      state.releaseEligible.transient.eligible = #[] := by
  rw [NumericState.releaseEligible_def]
  refine ⟨?_, rfl⟩
  exact array_foldl_preserves (fun st => st.weights = state.weights)
    (fun next idx => next.clearFeatureRegisters idx)
    (fun next idx h => (swiftTd_clearFeatureRegisters_preserves_weights next idx).trans h)
    state.transient.eligible state rfl

theorem swiftTd_learnFirstLoop_empty_preserves_weights (state : NumericState config dimension)
    (delta vDelta traceDecay : Binary32) (empty : state.transient.eligible = #[]) :
    (state.learnFirstLoop config delta vDelta traceDecay).weights = state.weights := by
  rw [NumericState.learnFirstLoop_def]
  dsimp only
  rw [empty, NumericState.learnFirstLoopGo_def]
  rfl

theorem managed_credit_empty_preserves_weights (learner : Managed config dimension)
    (delta vd decay : Binary32) (restart : Bool)
    (empty : learner.state.transient.eligible = #[]) :
    (learner.credit delta vd decay restart).val.state.weights = learner.state.weights := by
  rw [Managed.credit_def]
  dsimp only
  have firstWeights :
      (learner.apply (.first delta vd decay) trivial).state.weights = learner.state.weights := by
    rw [Managed.apply_state, SwiftTd.Entry.apply_def]
    exact swiftTd_learnFirstLoop_empty_preserves_weights learner.state delta vd decay empty
  cases restart with
  | false => exact firstWeights
  | true =>
    simp only [↓reduceIte]
    rw [Managed.apply_state, SwiftTd.Entry.apply_def]
    exact (swiftTd_clearTransient_preserves_weights_and_empty _).1.trans firstWeights

theorem managed_restartTrajectory_preserves_weights (learner : Managed config dimension)
    (features : SwiftTd.ActiveSet dimension) :
    (learner.restartTrajectory features).state.weights = learner.state.weights := by
  rw [Managed.restartTrajectory_def, Managed.apply_state, SwiftTd.Entry.apply_def,
    Managed.apply_state, SwiftTd.Entry.apply_def]
  dsimp only
  have released := swiftTd_releaseEligible_preserves_weights_and_empty learner.state
  rw [NumericState.step_def]
  dsimp only
  exact (swiftTd_learnSecondLoop_preserves_weights _ features .zero).trans
    ((swiftTd_learnFirstLoop_empty_preserves_weights learner.state.releaseEligible _ _ _
      released.2).trans released.1)

theorem controller_creditStep_empty_preserves_weights
    (controller : Controller config dimension actions) (features : SwiftTd.ActiveSet dimension)
    (action : Action actions) (lag delta decay : Binary32)
    (empty : ∀ a : Action actions, controller.learners[a.val].state.transient.eligible = #[]) :
    SameControllerWeights (controller.creditStep features action lag delta decay) controller := by
  intro a
  rw [Controller.creditStep_eq]
  dsimp only
  by_cases here : a.val = action.val
  · have eqAct : a = action := Fin.ext here
    subst eqAct
    rw [Vector.getElem_set_self, vec_get_eq, Vector.getElem_map]
    exact (swiftTd_learnSecondLoop_preserves_weights _ features .zero).trans
      (managed_credit_empty_preserves_weights controller.learners[a.val] delta controller.vDelta
        decay controller.restartPending (empty a))
  · have neq : action.val ≠ a.val := fun h => here h.symm
    rw [Vector.getElem_set_ne action.isLt a.isLt neq, Vector.getElem_map, Vector.getElem_map]
    exact managed_credit_empty_preserves_weights controller.learners[a.val] delta
      controller.vDelta decay controller.restartPending (empty a)

theorem controller_clear_preserves_weights_and_empty
    (controller : Controller config dimension actions) :
    SameControllerWeights controller.clear controller ∧
      ∀ a : Action actions, controller.clear.learners[a.val].state.transient.eligible = #[] := by
  rw [Controller.clear_def]
  constructor
  · intro a
    rw [Vector.getElem_map, Managed.apply_state, SwiftTd.Entry.apply_def]
    exact (swiftTd_clearTransient_preserves_weights_and_empty _).1
  · intro a
    rw [Vector.getElem_map, Managed.apply_state, SwiftTd.Entry.apply_def]
    exact (swiftTd_clearTransient_preserves_weights_and_empty _).2

theorem controller_release_preserves_weights_and_empty
    (controller : Controller config dimension actions) :
    SameControllerWeights controller.release controller ∧
      ∀ a : Action actions,
        controller.release.learners[a.val].state.transient.eligible = #[] := by
  rw [Controller.release_def]
  constructor
  · intro a
    rw [Vector.getElem_map, Managed.apply_state, SwiftTd.Entry.apply_def]
    exact (swiftTd_releaseEligible_preserves_weights_and_empty _).1
  · intro a
    rw [Vector.getElem_map, Managed.apply_state, SwiftTd.Entry.apply_def]
    exact (swiftTd_releaseEligible_preserves_weights_and_empty _).2

theorem controller_startStep_preserves_weights (controller : Controller config dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (lag : Binary32) :
    SameControllerWeights (controller.startStep features action lag) controller := by
  intro a
  rw [Controller.startStep_def]
  have released := controller_release_preserves_weights_and_empty controller
  exact (controller_creditStep_empty_preserves_weights controller.release features action lag .zero
    .zero released.2 a).trans (released.1 a)

theorem controller_clear_persistentStep_preserves_weights {count : Word.Count}
    (controller : Controller config dimension count.word.toNat)
    (features : SwiftTd.ActiveSet dimension) (snapshot : PolicySnapshot count)
    (drawn : PersistentDecision count) (reward : Binary32) (duration : UInt32) :
    SameControllerWeights
      (controller.clear.persistentStep features snapshot drawn reward duration) controller := by
  intro a
  rw [Controller.persistentStep_def, Controller.valuesStep_def]
  have cleared := controller_clear_preserves_weights_and_empty controller
  exact (controller_creditStep_empty_preserves_weights controller.clear features drawn.action _ _ _
    cleared.2 a).trans (cleared.1 a)

theorem transition_begin_preserves_weights {criterion : Criterion}
    (transition : Transition dimension criterion) (features : SwiftTd.ActiveSet dimension) :
    SameTransitionWeights (transition.begin features) transition := by
  rw [Transition.begin_def]
  cases transition with
  | mk ranked rows deviations =>
    refine ⟨rfl, ?_, ?_⟩
    · intro i
      dsimp only [Transition.updateRows]
      rw [Vector.getElem_mapFinIdx]
      split
      · rw [Managed.apply_state, SwiftTd.Entry.apply_def]
        exact swiftTd_beginTrajectory_preserves_weights _ _
      · rfl
    · intro a
      dsimp only [Transition.updateRows]
      rw [Vector.getElem_mapFinIdx, Managed.apply_state, SwiftTd.Entry.apply_def]
      exact swiftTd_beginTrajectory_preserves_weights _ _

theorem transition_restart_preserves_weights {criterion : Criterion}
    (transition : Transition dimension criterion) (features : SwiftTd.ActiveSet dimension) :
    SameTransitionWeights (transition.restart features) transition := by
  rw [Transition.restart_def]
  cases transition with
  | mk ranked rows deviations =>
    refine ⟨rfl, ?_, ?_⟩
    · intro i
      dsimp only [Transition.updateRows]
      rw [Vector.getElem_mapFinIdx]
      split
      · exact managed_restartTrajectory_preserves_weights _ _
      · rfl
    · intro a
      dsimp only [Transition.updateRows]
      rw [Vector.getElem_mapFinIdx]
      exact managed_restartTrajectory_preserves_weights _ _

theorem model_begin_preserves_weights {criterion : Criterion}
    (model : Model dimension criterion) (base : SwiftTd.ActiveSet dimension) :
    SameModelWeights (model.begin base) model := by
  rw [Model.begin_def]
  cases model with
  | discounted r c t =>
    refine ⟨?_, ?_, transition_begin_preserves_weights t base⟩
    · rw [Managed.apply_state, SwiftTd.Entry.apply_def]
      exact swiftTd_beginTrajectory_preserves_weights _ _
    · rw [Managed.apply_state, SwiftTd.Entry.apply_def]
      exact swiftTd_beginTrajectory_preserves_weights _ _
  | differential r c d t =>
    refine ⟨?_, ?_, ?_, transition_begin_preserves_weights t base⟩
    · rw [Managed.apply_state, SwiftTd.Entry.apply_def]
      exact swiftTd_beginTrajectory_preserves_weights _ _
    · rw [Managed.apply_state, SwiftTd.Entry.apply_def]
      exact swiftTd_beginTrajectory_preserves_weights _ _
    · rw [Managed.apply_state, SwiftTd.Entry.apply_def]
      exact swiftTd_beginTrajectory_preserves_weights _ _

theorem model_restart_preserves_weights {criterion : Criterion}
    (model : Model dimension criterion) (base : SwiftTd.ActiveSet dimension) (age : ModelAge) :
    SameModelWeights (model.restart base age) model := by
  rw [Model.restart_def]
  cases model with
  | discounted r c t =>
    exact ⟨managed_restartTrajectory_preserves_weights r _,
      managed_restartTrajectory_preserves_weights c _,
      transition_restart_preserves_weights t base⟩
  | differential r c d t =>
    exact ⟨managed_restartTrajectory_preserves_weights r _,
      managed_restartTrajectory_preserves_weights c _,
      managed_restartTrajectory_preserves_weights d _,
      transition_restart_preserves_weights t base⟩

theorem SameModelWeights.refl {criterion : Criterion} (model : Model dimension criterion) :
    SameModelWeights model model := by
  cases model with
  | discounted r c t => exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  | differential r c d t => exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

theorem skill_startFollowing_preserves_weights {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {discounts : List Discount}
    (skill : Skill wordActions fConfig criterion dimension discounts)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential) (rate : ConsumerRate)
    (action : Action wordActions.word.toNat)
    (behaviour : Vector Binary32 wordActions.word.toNat) :
    let started := skill.startFollowing (modelOperations criterion dimension) features potential
      rate action behaviour
    SameControllerWeights started.policy skill.policy ∧
      SameModelWeights started.model skill.model := by
  rw [Skill.startFollowing_def]
  cases skill with
  | mk interest policy model following =>
    dsimp only
    constructor
    · exact controller_startStep_preserves_weights policy features action _
    · split
      · exact model_restart_preserves_weights model features ⟨0, by decide⟩
      · exact SameModelWeights.refl model

theorem skill_begin_then_stepTemporal_preserves_weights {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {discounts : List Discount}
    (skill : Skill wordActions fConfig criterion dimension discounts)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential) (learning : Bool)
    (rate : ConsumerRate) (reward : Binary32) (gain : RewardRate) (rng : Rng.Xoshiro256) :
    let begun := skill.beginTemporal (modelOperations criterion dimension) features potential
      learning rate
    let stepped := begun.1.stepTemporal (modelOperations criterion dimension) begun.2.1 begun.2.2
      reward gain rng
    SameControllerWeights stepped.1.policy skill.policy ∧
      SameModelWeights stepped.1.model skill.model := by
  have hBegin := Skill.beginTemporal_def skill (modelOperations criterion dimension) features
    potential learning rate
  have hAge : (skill.beginOption features potential learning rate).2.1.age.val = 0 :=
    (skill.begin_coordinate features potential learning rate).2
  have hOpt := Skill.beginOption_def skill features potential learning rate
  dsimp only
  rw [Skill.stepTemporal_eq]
  have noModelStep :
      ((skill.beginTemporal (modelOperations criterion dimension) features potential learning
        rate).2.1.learning &&
       (skill.beginTemporal (modelOperations criterion dimension) features potential learning
        rate).2.1.age.val > 0) = false := by
    have ageZero :
        (skill.beginTemporal (modelOperations criterion dimension) features potential learning
          rate).2.1.age.val = 0 := by
      rw [hBegin]
      exact hAge
    simp [ageZero]
  simp only [noModelStep, Bool.false_eq_true, ↓reduceIte, Skill.optionStep_def]
  rw [hBegin]
  cases learning with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, OptionActivation.learning, hOpt.1]
    exact ⟨fun _ => rfl, SameModelWeights.refl skill.model⟩
  | true =>
    simp only [↓reduceIte, OptionActivation.learning, hOpt.1]
    constructor
    · exact controller_clear_persistentStep_preserves_weights skill.policy _ _ _ _ 1
    · exact model_begin_preserves_weights skill.model features

theorem following_carries_only_scalars (f : Following) :
    f = ⟨f.age, f.live, f.previous⟩ :=
  rfl

theorem recentFeatures_carries_only_feature_keys (recent : RecentFeatures dimension) :
    recent = ⟨recent.frames, recent.next, recent.cursor⟩ :=
  rfl

theorem followSlot_executing_clears_only {interface : Interface} {fConfig : Features.Config}
    {criterion : Criterion} (models : OptionModelOps criterion dimension)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (declared : DeclaredPotentials) (goal : Bool) (estimate : Binary32) (rate : ConsumerRate)
    (action : Action interface.actions.word.toNat)
    (behaviour : Vector Binary32 interface.actions.word.toNat) (reward : Binary32)
    (gain : RewardRate)
    (skill : Skill interface.actions fConfig criterion dimension interface.layout) :
    followSlot models value features declared goal estimate rate action behaviour reward gain
        true skill = { skill with following := none } := by
  rw [followSlot_def]
  rfl

theorem followSlot_unlinked_preserves_weights {interface : Interface} {fConfig : Features.Config}
    {criterion : Criterion} (value : ValueFunction criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials) (goal : Bool)
    (estimate : Binary32) (rate : ConsumerRate) (action : Action interface.actions.word.toNat)
    (behaviour : Vector Binary32 interface.actions.word.toNat) (reward : Binary32)
    (gain : RewardRate) (executing : Bool)
    (skill : Skill interface.actions fConfig criterion dimension interface.layout)
    (unlinked : skill.following = none) :
    let followed := followSlot (modelOperations criterion dimension) value features declared goal
      estimate rate action behaviour reward gain executing skill
    SameControllerWeights followed.policy skill.policy ∧
      SameModelWeights followed.model skill.model := by
  dsimp only
  rw [followSlot_def]
  cases executing with
  | true => exact ⟨fun _ => rfl, SameModelWeights.refl skill.model⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases skill.interest.potential features declared with
    | none => exact ⟨fun _ => rfl, SameModelWeights.refl skill.model⟩
    | some potential =>
      dsimp only
      rw [Skill.followTemporal_def, unlinked]
      exact skill_startFollowing_preserves_weights skill features potential rate action behaviour

theorem skill_followTemporal_ending_no_second_weight_update {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {discounts : List Discount}
    (skill : Skill wordActions fConfig criterion dimension discounts)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (potential : Potential) (goal : Bool) (estimate : Binary32) (rate : ConsumerRate)
    (action : Action wordActions.word.toNat)
    (behaviour : Vector Binary32 wordActions.word.toNat) (reward : Binary32) (gain : RewardRate)
    (following : Following) (reason : OptionEnd)
    (linked : skill.following = some following)
    (ending : skill.decideOption following.activation features potential goal estimate rate =
      .ending reason) :
    let models := modelOperations criterion dimension
    let stopped := skill.stopFollowing models value features following potential estimate reward
      gain
    let followed := skill.followTemporal models value features potential goal estimate rate action
      behaviour reward gain
    SameControllerWeights followed.policy stopped.policy ∧
      SameModelWeights followed.model stopped.model := by
  dsimp only
  rw [Skill.followTemporal_def, linked]
  dsimp only
  rw [ending]
  exact skill_startFollowing_preserves_weights _ features potential rate action behaviour

theorem skill_followTemporal_continuing_unlive_preserves_model_weights {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {discounts : List Discount}
    (skill : Skill wordActions fConfig criterion dimension discounts)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (potential : Potential) (goal : Bool) (estimate : Binary32) (rate : ConsumerRate)
    (action : Action wordActions.word.toNat)
    (behaviour : Vector Binary32 wordActions.word.toNat) (reward : Binary32) (gain : RewardRate)
    (following : Following)
    (next : OptionContinuation wordActions dimension following.activation)
    (linked : skill.following = some following) (unlive : following.live = false)
    (cont : skill.decideOption following.activation features potential goal estimate rate =
      .continuing next) :
    SameModelWeights
      (skill.followTemporal (modelOperations criterion dimension) value features potential goal
        estimate rate action behaviour reward gain).model
      skill.model := by
  rw [Skill.followTemporal_def, linked]
  dsimp only
  rw [cont]
  cases skill with
  | mk interest policy model _ =>
    dsimp only
    simp only [unlive, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.and_true]
    split
    · exact model_restart_preserves_weights model features following.age
    · exact SameModelWeights.refl model

theorem planningResult_lookAhead_eq_modelPlanPure {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {discounts : List Discount}
    (state : PlanningResult criterion dimension)
    (skills : Vector (Skill wordActions fConfig criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (features : SwiftTd.ActiveSet dimension) (gain : RewardRate) (rate : SwiftTd.ExploreRate)
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    let purePlan : ModelPlanPure
        (Controller (criterion.config .control) dimension metaCount.word.toNat)
        (SwiftTd.ActiveSet dimension) Binary32
        (Controller (criterion.config .control) dimension metaCount.word.toNat) :=
      ⟨fun ctrl key =>
          ((skills.get slot).model.predict ⟨ctrl, rate⟩ key ⟨0, by decide⟩).target gain,
       fun ctrl key target => (ctrl.plan (metaOfSkill slot) key target).1⟩
    (state.lookAhead skills features gain rate slot).1.controller =
      purePlan.planUpdate state.controller features
        (purePlan.predictTarget state.controller features) :=
  rfl

theorem controller_plan_preserves_transient_beta
    (controller : Controller config dimension actions) (action : Action actions)
    (features : SwiftTd.ActiveSet dimension) (target : Binary32) :
    SameControllerTransientBeta (controller.plan action features target).1 controller := by
  rw [Controller.plan_def]
  refine ⟨rfl, rfl, rfl, fun a => ?_⟩
  by_cases here : a.val = action.val
  · have eqAct : a = action := Fin.ext here
    subst eqAct
    rw [Vector.getElem_set_self]
    exact swiftTd_planStep_preserves_transient_beta controller.learners[a.val].state features target
  · have neq : action.val ≠ a.val := fun h => here h.symm
    rw [Vector.getElem_set_ne action.isLt a.isLt neq]
    exact SameNumericTransientBeta.refl _

theorem planningResult_lookAhead_preserves_transient_beta {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {discounts : List Discount}
    (state : PlanningResult criterion dimension)
    (skills : Vector (Skill wordActions fConfig criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (features : SwiftTd.ActiveSet dimension) (gain : RewardRate) (rate : SwiftTd.ExploreRate)
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    SameControllerTransientBeta (state.lookAhead skills features gain rate slot).1.controller
        state.controller ∧
      (state.lookAhead skills features gain rate slot).1.recent = state.recent :=
  ⟨controller_plan_preserves_transient_beta state.controller (metaOfSkill slot) features _, rfl⟩

private theorem planning_fold_preserves {criterion : Criterion}
    (stepFn : PlanningResult criterion dimension → Fin Acorn.FeatureConstants.skillCount →
      PlanningResult criterion dimension)
    (preserves : ∀ st slot,
      SameControllerTransientBeta (stepFn st slot).controller st.controller ∧
        (stepFn st slot).recent = st.recent)
    (slots : List (Fin Acorn.FeatureConstants.skillCount))
    (state : PlanningResult criterion dimension) :
    SameControllerTransientBeta (slots.foldl stepFn state).controller state.controller ∧
      (slots.foldl stepFn state).recent = state.recent := by
  induction slots generalizing state with
  | nil => exact ⟨SameControllerTransientBeta.refl state.controller, rfl⟩
  | cons slot rest ih =>
    have one := preserves state slot
    have more := ih (stepFn state slot)
    exact ⟨more.1.trans one.1, more.2.trans one.2⟩

theorem planningBoundary_preserves_transient_beta {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {discounts : List Discount}
    (selection : PlanningSelection) (state : PlanningResult criterion dimension)
    (skills : Vector (Skill wordActions fConfig criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (features : SwiftTd.ActiveSet dimension) (gain : RewardRate) (rate : SwiftTd.ExploreRate) :
    let planned := planningBoundary selection state skills features gain rate
    SameControllerTransientBeta planned.controller state.controller ∧
      planned.recent.frames = state.recent.frames := by
  cases selection with
  | none =>
    exact ⟨SameControllerTransientBeta.refl state.controller, rfl⟩
  | expectation =>
    have hBackup := planning_fold_preserves
      (fun st slot => st.backup skills features gain rate slot)
      (fun st slot => planningResult_lookAhead_preserves_transient_beta st skills features gain
        rate slot)
      planningSlots state
    have hSweep := planning_fold_preserves
      (fun st slot => st.sweep skills (state.backupAll skills features gain rate).recent.selected
        gain rate slot)
      (fun st slot => planningResult_lookAhead_preserves_transient_beta st skills _ gain rate slot)
      planningSlots (state.backupAll skills features gain rate)
    refine ⟨hSweep.1.trans hBackup.1, ?_⟩
    have hRec := hSweep.2.trans hBackup.2
    rw [planning_expectation]
    dsimp only [RecentFeatures.advance]
    exact congrArg RecentFeatures.frames hRec

theorem planFree_preserves_non_planning_state {interface : Interface} {profile : FeatureProfile}
    {fConfig : Features.Config} {criterion : Criterion}
    (state : TemporalControl interface profile fConfig criterion dimension)
    (selection : PlanningSelection) (features : SwiftTd.ActiveSet dimension) :
    let planned := state.planFree (planningBoundary selection) features
    planned.runtime.lifecycle.consumers.control = state.runtime.lifecycle.consumers.control ∧
      planned.runtime.lifecycle.consumers.demons = state.runtime.lifecycle.consumers.demons ∧
      planned.runtime.lifecycle.consumers.skills = state.runtime.lifecycle.consumers.skills ∧
      planned.runtime.lifecycle.representation = state.runtime.lifecycle.representation ∧
      planned.credit = state.credit ∧
      planned.average = state.average ∧
      planned.rate = state.rate ∧
      planned.lifetime = state.lifetime ∧
      planned.runtime.references.recent.frames = state.runtime.references.recent.frames ∧
      SameControllerTransientBeta planned.runtime.lifecycle.consumers.metaController
        state.runtime.lifecycle.consumers.metaController := by
  unfold TemporalControl.planFree
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · split
    · rfl
    · exact (planningBoundary_preserves_transient_beta selection _ _ features _ _).2
  · split
    · exact SameControllerTransientBeta.refl state.runtime.lifecycle.consumers.metaController
    · exact (planningBoundary_preserves_transient_beta selection _ _ features _ _).1

theorem planFree_inactive_preserves_meta {interface : Interface} {profile : FeatureProfile}
    {fConfig : Features.Config} {criterion : Criterion}
    (state : TemporalControl interface profile fConfig criterion dimension)
    (selection : PlanningSelection) (features : SwiftTd.ActiveSet dimension)
    (inactive : profile.mode = .frozen ∨ selection = .none) :
    let planned := state.planFree (planningBoundary selection) features
    planned.runtime.lifecycle.consumers.metaController =
      state.runtime.lifecycle.consumers.metaController := by
  unfold TemporalControl.planFree
  dsimp only
  rcases inactive with frozen | nonePlan
  · simp [frozen]
  · subst nonePlan
    split <;> rfl

end Mechanisms

section ExecutedContract

variable {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
  {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}

inductive ExecutedSite (layoutLen : Nat) where
  | primitiveControl
  | demon (index : Fin layoutLen)
  | metaController
  | skillPolicy (slot : Fin Acorn.FeatureConstants.skillCount)
  | skillModel (slot : Fin Acorn.FeatureConstants.skillCount)
  deriving DecidableEq

def skillDirectEvents (layoutLen : Nat) : List (ConsumptionEvent (ExecutedSite layoutLen)) :=
  (List.finRange Acorn.FeatureConstants.skillCount).flatMap fun slot =>
    [.direct (.skillPolicy slot) .arriving, .direct (.skillModel slot) .arriving]

def hierDirectEvents (layoutLen : Nat) (usesHierarchy metaFlag : Bool) :
    List (ConsumptionEvent (ExecutedSite layoutLen)) :=
  if usesHierarchy then
    (if metaFlag then .direct .metaController .arriving else .creditTrace .metaController) ::
      skillDirectEvents layoutLen
  else []

def demonDirectEvents (layoutLen : Nat) : List (ConsumptionEvent (ExecutedSite layoutLen)) :=
  (List.finRange layoutLen).map fun i => .direct (.demon i) .arriving

def executedDirectEvents (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    List (ConsumptionEvent (ExecutedSite interface.layout.length)) :=
  let decision := (state.actOrdered order percept).2
  if profile.mode == .frozen then []
  else
    let controlEvent : ConsumptionEvent (ExecutedSite interface.layout.length) :=
      if profile.credit == .perStep || decision.own then .direct .primitiveControl .arriving
      else .creditTrace .primitiveControl
    let metaFlag := decision.metaDecision.isSome ||
      (decision.source == .explorationContinuation && decision.ended.isSome)
    controlEvent ::
      (demonDirectEvents interface.layout.length ++
        hierDirectEvents interface.layout.length profile.usesHierarchy metaFlag)

def executedPlanEvents (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    List (ConsumptionEvent (ExecutedSite interface.layout.length)) :=
  let decision := (state.actOrdered order percept).2
  if profile.mode != .frozen && profile.usesHierarchy && planning == .expectation &&
      decision.metaDecision.isSome then
    [.modelPlan .metaController .currentState, .modelPlan .metaController .searchControlState]
  else []

def executedStepEvents (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    List (ConsumptionEvent (ExecutedSite interface.layout.length)) :=
  executedDirectEvents order state percept ++
    executedPlanEvents order state percept ++
    [.stateMaintenance .searchControlQuery, .stateMaintenance .accounting]

def executedUpdates (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (input : Percept interface × Rat) : List OneStream.Update :=
  (executedStepEvents order state input.1).map ConsumptionEvent.toUpdate

def executedEventBound (layoutLen : Nat) : Nat :=
  1 + layoutLen + 1 + 2 * Acorn.FeatureConstants.skillCount + 4

private theorem directSites_append {Site : Type} (first second : List (ConsumptionEvent Site)) :
    directSites (first ++ second) = directSites first ++ directSites second :=
  List.filterMap_append

private theorem directSites_planEvents_nil (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    directSites (executedPlanEvents order state percept) = [] := by
  unfold executedPlanEvents
  dsimp only
  split <;> rfl

private theorem filterMap_some_map {α β : Type} (f : α → β) (xs : List α) :
    xs.filterMap (fun x => some (f x)) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ih]

private theorem demonDirectSites_eq (layoutLen : Nat) :
    directSites (demonDirectEvents layoutLen) =
      (List.finRange layoutLen).map ExecutedSite.demon := by
  unfold directSites demonDirectEvents
  rw [List.filterMap_map]
  exact filterMap_some_map ExecutedSite.demon (List.finRange layoutLen)

private theorem skillDirectSites_eq (layoutLen : Nat) :
    directSites (skillDirectEvents layoutLen) =
      [ExecutedSite.skillPolicy ⟨0, by decide⟩, ExecutedSite.skillModel ⟨0, by decide⟩,
       ExecutedSite.skillPolicy ⟨1, by decide⟩, ExecutedSite.skillModel ⟨1, by decide⟩,
       ExecutedSite.skillPolicy ⟨2, by decide⟩,
       ExecutedSite.skillModel ⟨2, by decide⟩] := by
  have hRange : List.finRange Acorn.FeatureConstants.skillCount =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
  unfold directSites skillDirectEvents
  rw [hRange]
  rfl

private theorem skillDirectSites_nodup (layoutLen : Nat) :
    (directSites (skillDirectEvents layoutLen)).Nodup := by
  rw [skillDirectSites_eq]
  simp

private theorem skillDirectSites_mem_inv {layoutLen : Nat} {site : ExecutedSite layoutLen}
    (mem : site ∈ directSites (skillDirectEvents layoutLen)) :
    (∃ slot, site = .skillPolicy slot) ∨ (∃ slot, site = .skillModel slot) := by
  rw [skillDirectSites_eq] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

private theorem hierDirectSites_nodup (layoutLen : Nat) (usesHierarchy metaFlag : Bool) :
    (directSites (hierDirectEvents layoutLen usesHierarchy metaFlag)).Nodup := by
  cases usesHierarchy with
  | false => exact List.nodup_nil
  | true =>
    cases metaFlag with
    | false =>
      change (directSites (skillDirectEvents layoutLen)).Nodup
      exact skillDirectSites_nodup layoutLen
    | true =>
      change (ExecutedSite.metaController :: directSites (skillDirectEvents layoutLen)).Nodup
      refine List.nodup_cons.mpr ⟨?_, skillDirectSites_nodup layoutLen⟩
      intro mem
      rcases skillDirectSites_mem_inv mem with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

private theorem hierDirectSites_mem_inv {layoutLen : Nat} {usesHierarchy metaFlag : Bool}
    {site : ExecutedSite layoutLen}
    (mem : site ∈ directSites (hierDirectEvents layoutLen usesHierarchy metaFlag)) :
    site = .metaController ∨ (∃ slot, site = .skillPolicy slot) ∨
      (∃ slot, site = .skillModel slot) := by
  cases usesHierarchy with
  | false => cases mem
  | true =>
    cases metaFlag with
    | false =>
      exact .inr (skillDirectSites_mem_inv mem)
    | true =>
      have mem' : site ∈
          ExecutedSite.metaController :: directSites (skillDirectEvents layoutLen) := mem
      rcases List.mem_cons.mp mem' with rfl | tail
      · exact .inl rfl
      · exact .inr (skillDirectSites_mem_inv tail)

theorem executedStepEvents_onArrival (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    OnArrival (executedStepEvents order state percept) := by
  intro site source held
  unfold executedStepEvents at held
  rcases List.mem_append.mp held with beforeMaint | maint
  · rcases List.mem_append.mp beforeMaint with inDirect | inPlan
    · unfold executedDirectEvents at inDirect
      dsimp only at inDirect
      split at inDirect
      · cases inDirect
      · rcases List.mem_cons.mp inDirect with hCtrl | hRest
        · split at hCtrl
          · exact (ConsumptionEvent.direct.inj hCtrl).2
          · cases hCtrl
        · rcases List.mem_append.mp hRest with hDemon | hHier
          · obtain ⟨i, _, hEq⟩ := List.mem_map.mp hDemon
            exact (ConsumptionEvent.direct.inj hEq.symm).2
          · unfold hierDirectEvents at hHier
            split at hHier
            · rcases List.mem_cons.mp hHier with hMeta | hSkills
              · split at hMeta
                · exact (ConsumptionEvent.direct.inj hMeta).2
                · cases hMeta
              · obtain ⟨slot, _, hSlot⟩ := List.mem_flatMap.mp hSkills
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hSlot
                rcases hSlot with hPol | hMod
                · exact (ConsumptionEvent.direct.inj hPol).2
                · exact (ConsumptionEvent.direct.inj hMod).2
            · cases hHier
    · unfold executedPlanEvents at inPlan
      dsimp only at inPlan
      split at inPlan
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at inPlan
        rcases inPlan with h | h <;> cases h
      · cases inPlan
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at maint
    rcases maint with h | h <;> cases h

theorem executedStepEvents_oncePerSite (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    OncePerSitePerStep (executedStepEvents order state percept) := by
  unfold OncePerSitePerStep executedStepEvents
  rw [directSites_append, directSites_append, directSites_planEvents_nil]
  have maintNil : directSites
      ([ConsumptionEvent.stateMaintenance .searchControlQuery,
        ConsumptionEvent.stateMaintenance .accounting] :
        List (ConsumptionEvent (ExecutedSite interface.layout.length))) = [] := rfl
  rw [maintNil, List.append_nil, List.append_nil]
  unfold executedDirectEvents
  dsimp only
  split
  · exact List.nodup_nil
  · have demonNodup : (directSites (demonDirectEvents interface.layout.length)).Nodup := by
      rw [demonDirectSites_eq]
      exact (List.nodup_finRange _).map (fun _ _ h => ExecutedSite.demon.inj h)
    have tailNodup : ∀ (metaFlag : Bool),
        (directSites (demonDirectEvents interface.layout.length ++
          hierDirectEvents interface.layout.length profile.usesHierarchy metaFlag)).Nodup := by
      intro metaFlag
      rw [directSites_append]
      refine List.nodup_append.mpr
        ⟨demonNodup, hierDirectSites_nodup interface.layout.length profile.usesHierarchy metaFlag,
          fun a ha b hb eq => ?_⟩
      subst eq
      rw [demonDirectSites_eq] at ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      rcases hierDirectSites_mem_inv hb with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    have ctrlAbsent : ∀ (metaFlag : Bool),
        ExecutedSite.primitiveControl (layoutLen := interface.layout.length) ∉
          directSites (demonDirectEvents interface.layout.length ++
            hierDirectEvents interface.layout.length profile.usesHierarchy metaFlag) := by
      intro metaFlag mem
      rw [directSites_append] at mem
      rcases List.mem_append.mp mem with inD | inH
      · rw [demonDirectSites_eq] at inD
        obtain ⟨i, _, hEq⟩ := List.mem_map.mp inD
        cases hEq
      · rcases hierDirectSites_mem_inv inH with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    split
    · exact List.nodup_cons.mpr ⟨ctrlAbsent _, tailNodup _⟩
    · exact tailNodup _

theorem executedStepEvents_onceOnlyNoReplay (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    OnceOnlyNoReplay (executedStepEvents order state percept) :=
  ⟨executedStepEvents_onArrival order state percept,
   executedStepEvents_oncePerSite order state percept⟩

theorem executedStepEvents_no_reset (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    ConsumptionEvent.reset ∉ executedStepEvents order state percept := by
  intro held
  unfold executedStepEvents at held
  rcases List.mem_append.mp held with beforeMaint | maint
  · rcases List.mem_append.mp beforeMaint with inDirect | inPlan
    · unfold executedDirectEvents at inDirect
      dsimp only at inDirect
      split at inDirect
      · cases inDirect
      · rcases List.mem_cons.mp inDirect with hCtrl | hRest
        · split at hCtrl <;> cases hCtrl
        · rcases List.mem_append.mp hRest with hDemon | hHier
          · obtain ⟨i, _, hEq⟩ := List.mem_map.mp hDemon
            cases hEq
          · unfold hierDirectEvents at hHier
            split at hHier
            · rcases List.mem_cons.mp hHier with hMeta | hSkills
              · split at hMeta <;> cases hMeta
              · obtain ⟨slot, _, hSlot⟩ := List.mem_flatMap.mp hSkills
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hSlot
                rcases hSlot with h | h <;> cases h
            · cases hHier
    · unfold executedPlanEvents at inPlan
      dsimp only at inPlan
      split at inPlan
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at inPlan
        rcases inPlan with h | h <;> cases h
      · cases inPlan
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at maint
    rcases maint with h | h <;> cases h

private theorem skillDirectEvents_length (layoutLen : Nat) :
    (skillDirectEvents layoutLen).length = 2 * Acorn.FeatureConstants.skillCount := by
  have hRange : List.finRange Acorn.FeatureConstants.skillCount =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
  unfold skillDirectEvents
  rw [hRange]
  rfl

theorem executedStepEvents_length_le (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    (executedStepEvents order state percept).length ≤
      executedEventBound interface.layout.length := by
  have hDirect : (executedDirectEvents order state percept).length ≤
      1 + interface.layout.length + 1 + 2 * Acorn.FeatureConstants.skillCount := by
    unfold executedDirectEvents
    dsimp only
    split
    · simp
    · simp only [List.length_cons, List.length_append, demonDirectEvents, List.length_map,
        List.length_finRange, hierDirectEvents]
      split
      · simp only [List.length_cons, skillDirectEvents_length]
        omega
      · simp only [List.length_nil]
        omega
  have hPlan : (executedPlanEvents order state percept).length ≤ 2 := by
    unfold executedPlanEvents
    dsimp only
    split <;> simp
  unfold executedStepEvents executedEventBound
  have hLayout : interface.layout.length = interface.signals.length + 1 := rfl
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem executedStepEvents_frozen_no_direct (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (frozen : profile.mode = .frozen) :
    ∀ site source,
      ConsumptionEvent.direct site source ∉ executedStepEvents order state percept := by
  intro site source held
  unfold executedStepEvents executedDirectEvents executedPlanEvents at held
  simp [frozen] at held

theorem executedStepEvents_plan_iff (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    (∃ site origin,
        ConsumptionEvent.modelPlan site origin ∈ executedStepEvents order state percept) ↔
      profile.mode ≠ .frozen ∧ profile.usesHierarchy = true ∧ planning = .expectation ∧
        (state.actOrdered order percept).2.metaDecision.isSome = true := by
  constructor
  · rintro ⟨site, origin, held⟩
    unfold executedStepEvents at held
    rcases List.mem_append.mp held with beforeMaint | maint
    · rcases List.mem_append.mp beforeMaint with inDirect | inPlan
      · unfold executedDirectEvents at inDirect
        dsimp only at inDirect
        split at inDirect
        · cases inDirect
        · rcases List.mem_cons.mp inDirect with hCtrl | hRest
          · split at hCtrl <;> cases hCtrl
          · rcases List.mem_append.mp hRest with hDemon | hHier
            · obtain ⟨i, _, hEq⟩ := List.mem_map.mp hDemon
              cases hEq
            · unfold hierDirectEvents at hHier
              split at hHier
              · rcases List.mem_cons.mp hHier with hMeta | hSkills
                · split at hMeta <;> cases hMeta
                · obtain ⟨slot, _, hSlot⟩ := List.mem_flatMap.mp hSkills
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hSlot
                  rcases hSlot with h | h <;> cases h
              · cases hHier
      · unfold executedPlanEvents at inPlan
        dsimp only at inPlan
        split at inPlan
        · rename_i cond
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at cond
          exact ⟨cond.1.1.1, cond.1.1.2, cond.1.2, cond.2⟩
        · cases inPlan
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at maint
      rcases maint with h | h <;> cases h
  · rintro ⟨notFrozen, usesHier, isExp, hasMeta⟩
    refine ⟨.metaController, .currentState, ?_⟩
    unfold executedStepEvents executedPlanEvents
    apply List.mem_append_left
    apply List.mem_append_right
    have cond : (profile.mode != .frozen && profile.usesHierarchy && planning == .expectation &&
        (state.actOrdered order percept).2.metaDecision.isSome) = true := by
      simp [notFrozen, usesHier, isExp, hasMeta]
    simp [cond]

theorem executedStepEvents_nonfrozen_learns (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (active : profile.mode ≠ .frozen)
    (hasDemon : 0 < interface.layout.length) :
    ∃ site,
      ConsumptionEvent.direct site .arriving ∈ executedStepEvents order state percept := by
  refine ⟨.demon ⟨0, hasDemon⟩, ?_⟩
  unfold executedStepEvents executedDirectEvents demonDirectEvents
  apply List.mem_append_left
  apply List.mem_append_left
  have nf : (profile.mode == .frozen) = false := by simp [active]
  simp only [nf, Bool.false_eq_true, ↓reduceIte]
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨⟨0, hasDemon⟩, List.mem_finRange _, rfl⟩

def executedConsumingSystem {State : Type} (start : State) (observe : State → Percept interface)
    (reward : State → Rat) (available : State → Kernel.Act interface → Prop)
    (step : State → Kernel.Act interface → State) (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (cost : Agent interface profile config criterion dimension planning →
      Percept interface × Rat → Nat) :
    ConsumingSystem (ExecutedSite interface.layout.length) :=
  consumingLearner
    ⟨State, Percept interface, Kernel.Act interface, start, observe, reward, available, step⟩
    (MissionVisits.recordAgent (orderedAgent order state))
    (fun m o => executedStepEvents order m o.1) cost id

theorem executedConsumingSystem_onceOnly {State : Type} (start : State)
    (observe : State → Percept interface) (reward : State → Rat)
    (available : State → Kernel.Act interface → Prop)
    (step : State → Kernel.Act interface → State) (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (cost : Agent interface profile config criterion dimension planning →
      Percept interface × Rat → Nat) :
    (executedConsumingSystem start observe reward available step order state cost).OnceOnlyOnRuns :=
  fun _ _ _ m _ => executedStepEvents_onceOnlyNoReplay order m _

theorem executedVisitsRung_learnsOnArrival (family : Kernel.WorldClass interface)
    (length horizon lapses : ℕ) (pay : Percept interface → ℚ)
    (met : (index : family.Index) → (family.world index).State → Bool)
    (counted : List family.Index) (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (work : Agent interface profile config criterion dimension planning →
      Percept interface × Rat → Nat)
    (resume : Agent interface profile config criterion dimension planning →
      Agent interface profile config criterion dimension planning) :
    MissionTheorem.LearnsOnArrival
      (MissionVisits.visitsRung family length horizon lapses pay met counted
        (orderedAgent order state) (executedUpdates order) work resume) :=
  rung_learnsOnArrival_of_onceOnly
    (MissionVisits.visitsRung family length horizon lapses pay met counted
      (orderedAgent order state) (executedUpdates order) work resume)
    (fun m o => executedStepEvents order m o.1)
    (fun _ _ => rfl)
    (fun _ _ _ _ m _ => executedStepEvents_onceOnlyNoReplay order m _)

theorem executedVisitsRung_neverResets (family : Kernel.WorldClass interface)
    (length horizon lapses : ℕ) (pay : Percept interface → ℚ)
    (met : (index : family.Index) → (family.world index).State → Bool)
    (counted : List family.Index) (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (work : Agent interface profile config criterion dimension planning →
      Percept interface × Rat → Nat)
    (resume : Agent interface profile config criterion dimension planning →
      Agent interface profile config criterion dimension planning) :
    ∀ i, OneStream.neverResetsItself.holds
      ((MissionVisits.visitsRung family length horizon lapses pay met counted
        (orderedAgent order state) (executedUpdates order) work resume).learner i) := by
  intro i ins t s m _
  exact (reset_not_mem_toUpdate_iff _).mpr (executedStepEvents_no_reset order m _)

theorem frozen_advanceWith_preserves_learners
    (state : PredictionControl interface profile criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (cumulants : Features.Cumulants interface.layout)
    (reward : Binary32) (action : Action interface.actions.word.toNat) (own : Bool)
    (clock : UInt64) (frozen : profile.mode = .frozen) :
    (state.advanceWith features cumulants reward action own clock).control.controller =
        state.control.controller ∧
      (state.advanceWith features cumulants reward action own clock).demons = state.demons := by
  simp [PredictionControl.advanceWith, PrimitiveControl.finish, frozen]

theorem frozen_temporal_updates_preserve_state
    (state : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (declared : DeclaredPotentials) (reward : Binary32) (goal : Bool)
    (decision : TemporalDecision interface.actions) (metaDecision : PolicyDecision metaCount)
    (frozen : profile.mode = .frozen) :
    state.learnMeta features metaDecision = state ∧
      state.followOptions models features declared reward goal decision = state ∧
      state.takeoverValue features declared goal decision = none := by
  refine ⟨?_, ?_, ?_⟩
  · rw [TemporalControl.learnMeta_eq]
    simp [frozen]
  · rw [TemporalControl.followOptions_eq]
    simp [frozen]
  · simp [TemporalControl.takeoverValue, frozen]

theorem frozen_retire_preserves_agent
    (state : Agent interface profile config criterion dimension planning)
    (active : Vector Bool config.units.count) (frozen : profile.mode = .frozen) :
    state.retire active = state := by
  simp [Agent.retire, frozen]

theorem frozen_skill_ops_preserve_skill {wordActions : Word.Count}
    (skill : Skill wordActions config criterion dimension interface.layout)
    (models : OptionModelOps criterion dimension) (value : ValueFunction criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential) (goal : Bool)
    (estimate reward terminal : Binary32) (rate : ConsumerRate) (gain : RewardRate)
    (rng : Rng.Xoshiro256) (activation : OptionActivation false)
    (next : OptionContinuation wordActions dimension activation)
    (ending : EndingPayload false) :
    (skill.beginTemporal models features potential false rate).1 = skill ∧
      (skill.stepTemporal models activation next reward gain rng).1 = skill ∧
      skill.endTemporal models value features ending reward terminal gain = skill ∧
      skill.settleTemporal models value features potential goal estimate rate reward gain false =
        skill := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Skill.beginTemporal_def]
    simp only [Bool.false_eq_true, ↓reduceIte,
      (skill.beginOption_def features potential false rate).1]
  · rw [Skill.stepTemporal_eq]
    simp only [OptionActivation.learning, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Skill.step_frozen skill activation next reward gain rng rfl]
  · rw [Skill.endTemporal_def, Skill.terminateOption_def]
    simp only [OptionActivation.learning, Bool.false_eq_true, ↓reduceIte]
  · rw [Skill.settleTemporal_def]
    simp only [Bool.false_eq_true, ↓reduceIte]

theorem primitiveControl_nonOwn_preserves_controller {actions : Nat}
    (state : PrimitiveControl criterion dimension actions)
    (features : SwiftTd.ActiveSet dimension) (action : Action actions) (reward : Binary32)
    (notPerStep : state.credit ≠ .perStep) :
    (state.creditStep features action false reward).controller = state.controller := by
  cases h : state.credit with
  | perStep => exact absurd h notPerStep
  | catchUp gap => simp [PrimitiveControl.creditStep, h]
  | noSpan => simp [PrimitiveControl.creditStep, h]

theorem host_step_eq_actOrdered (construction : AgentConstruction) (state : construction.State)
    (observation : Host.Observation) (result : Host.RawStepResult) :
    let percept := Grid.percept construction.profile.taskMode observation result.reward
      result.events.done
    (construction.callbacks.act state observation result).1 =
        Host.Action.fromIndex (state.agent.actOrdered construction.order percept).2.action.val ∧
      (construction.callbacks.act state observation result).2.agent =
        (state.agent.actOrdered construction.order percept).1 := by
  have whole := AgentConstruction.callbacks_act construction state observation result
  have ordered := Agent.callbacks_ordered construction.order state.agent observation result
  exact ⟨(congrArg Prod.fst whole).trans (congrArg Prod.fst ordered),
    (congrArg Prod.snd whole).trans (congrArg Prod.snd ordered)⟩

theorem host_nonstep_preserves_learners (construction : AgentConstruction)
    (state : construction.State) (family : Host.GoalFamily) (reward : Binary32)
    (cycle steps : UInt64) (achieved : Bool) :
    learners (construction.callbacks.recordEnvironment state family reward).agent.control =
        learners state.agent.control ∧
      learners
          (construction.callbacks.recordAttempt state family cycle steps achieved).agent.control =
        learners state.agent.control ∧
      learners state.censorObservations.agent.control = learners state.agent.control ∧
      learners state.beginSession.agent.control = learners state.agent.control := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [AgentConstruction.callbacks_recordEnvironment]
    rfl
  · rw [AgentConstruction.callbacks_recordAttempt]
    rfl
  · rw [AgentConstruction.State.censorObservations_agent]
    rfl
  · rw [AgentConstruction.State.beginSession_agent]
    rfl

theorem checkpoint_load_resume_preserves_learners (construction : AgentConstruction)
    (receiver state : construction.State) (bytes : List UInt8)
    (saved : Checkpoint.saveBytes construction state = .ok bytes) :
    Checkpoint.load construction receiver bytes = .ok state ∧
      ∃ resumed, Checkpoint.resume construction receiver bytes = .ok resumed ∧
        learners resumed.agent.control = learners state.agent.control := by
  refine ⟨load_saved construction receiver state bytes saved,
    state.beginSession, resume_saved construction receiver state bytes saved, ?_⟩
  rw [AgentConstruction.State.beginSession_agent]
  rfl

inductive ReachedConsumption (construction : AgentConstruction) :
    Agent Grid.interface construction.profile construction.config construction.criterion
      construction.dimension construction.planning → Prop where
  | initial :
      ReachedConsumption construction (Agent.initial _ _ _ _ _ _)
  | loaded {bytes : List UInt8} {image : construction.Image}
      (admitted : Checkpoint.loadCandidate construction bytes = .ok image) :
      ReachedConsumption construction image.agent
  | step {agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning}
      (before : ReachedConsumption construction agent)
      (observation : Host.Observation) (result : Host.RawStepResult)
      (onceOnly : OnceOnlyNoReplay (executedStepEvents construction.order agent
        (Grid.percept construction.profile.taskMode observation result.reward
          result.events.done))) :
      ReachedConsumption construction
        (agent.actOrdered construction.order
          (Grid.percept construction.profile.taskMode observation result.reward
            result.events.done)).1
  | maintenance {agent next : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning}
      (before : ReachedConsumption construction agent)
      (preserved : learners next.control = learners agent.control) :
      ReachedConsumption construction next

theorem reached_consumption_sound (construction : AgentConstruction) :
    ∀ {agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning},
      construction.Reached agent → ReachedConsumption construction agent := by
  intro agent reached
  induction reached with
  | initial => exact .initial
  | loaded admitted => exact .loaded admitted
  | @step prev _ observation result ih =>
    have stepped :
        construction.agentCallbacks.learn
          (construction.agentCallbacks.choose prev observation result).2 =
        (prev.actOrdered construction.order
          (Grid.percept construction.profile.taskMode observation result.reward
            result.events.done)).1 :=
      congrArg Prod.snd (Agent.callbacks_ordered construction.order prev observation result)
    rw [stepped]
    exact .step ih observation result
      (executedStepEvents_onceOnlyNoReplay construction.order prev _)
  | environment _ family reward ih =>
    exact .maintenance ih rfl
  | attempt _ family cycle steps achieved ih =>
    exact .maintenance ih rfl
  | censored _ ih =>
    exact .maintenance ih rfl
  | session _ ih =>
    exact .maintenance ih rfl

structure ExecutedOnceOnlyContract (construction : AgentConstruction) : Prop where
  perStep :
    ∀ (agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning)
      (percept : Percept Grid.interface),
      OnceOnlyNoReplay (executedStepEvents construction.order agent percept) ∧
        ConsumptionEvent.reset ∉ executedStepEvents construction.order agent percept ∧
        (executedStepEvents construction.order agent percept).length ≤
          executedEventBound Grid.interface.layout.length
  globalStream :
    ∀ (run : Nat → Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning ×
        Percept Grid.interface)
      (horizon : Nat) (site : ExecutedSite Grid.interface.layout.length) (experience : Nat),
      directCountUpTo (fun step => executedStepEvents construction.order (run step).1 (run step).2)
        horizon site experience ≤ 1
  unifiedOneStream :
    ∀ (agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning)
      (percept : Percept Grid.interface) (pay : Rat) (datum : OneStream.Datum),
      OneStream.Update.learn datum ∈ executedUpdates construction.order agent (percept, pay) →
        datum = .stream 0
  planningPurity :
    ∀ (state : TemporalControl Grid.interface construction.profile construction.config
        construction.criterion construction.dimension)
      (features : SwiftTd.ActiveSet construction.dimension),
      let planned := state.planFree (planningBoundary construction.planning) features
      planned.runtime.lifecycle.consumers.control = state.runtime.lifecycle.consumers.control ∧
        planned.runtime.lifecycle.consumers.demons = state.runtime.lifecycle.consumers.demons ∧
        planned.runtime.lifecycle.consumers.skills = state.runtime.lifecycle.consumers.skills ∧
        planned.runtime.references.recent.frames = state.runtime.references.recent.frames ∧
        SameControllerTransientBeta planned.runtime.lifecycle.consumers.metaController
          state.runtime.lifecycle.consumers.metaController
  hostNonStepPreserves :
    ∀ (state : construction.State) (family : Host.GoalFamily) (reward : Binary32)
      (cycle steps : UInt64) (achieved : Bool),
      learners (construction.callbacks.recordEnvironment state family reward).agent.control =
          learners state.agent.control ∧
        learners
            (construction.callbacks.recordAttempt state family cycle steps achieved).agent.control =
          learners state.agent.control ∧
        learners state.censorObservations.agent.control = learners state.agent.control ∧
        learners state.beginSession.agent.control = learners state.agent.control
  checkpointPreserves :
    ∀ (receiver state : construction.State) (bytes : List UInt8),
      Checkpoint.saveBytes construction state = .ok bytes →
      Checkpoint.load construction receiver bytes = .ok state ∧
        ∃ resumed, Checkpoint.resume construction receiver bytes = .ok resumed ∧
          learners resumed.agent.control = learners state.agent.control
  reachedCovered :
    ∀ (agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning),
      construction.Reached agent → ReachedConsumption construction agent

theorem executed_onceOnly_contract (construction : AgentConstruction) :
    ExecutedOnceOnlyContract construction where
  perStep := fun agent percept =>
    ⟨executedStepEvents_onceOnlyNoReplay construction.order agent percept,
     executedStepEvents_no_reset construction.order agent percept,
     executedStepEvents_length_le construction.order agent percept⟩
  globalStream := fun run horizon site experience =>
    onceOnly_global_le_one
      (fun step => executedStepEvents construction.order (run step).1 (run step).2)
      (fun step => executedStepEvents_onceOnlyNoReplay construction.order (run step).1 (run step).2)
      horizon site experience
  unifiedOneStream := fun agent percept _ datum listed =>
    (onArrival_iff_toUpdate (executedStepEvents construction.order agent percept)).mp
      (executedStepEvents_onArrival construction.order agent percept) datum listed
  planningPurity := fun state features => by
    have h := planFree_preserves_non_planning_state state construction.planning features
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩
  hostNonStepPreserves := fun state family reward cycle steps achieved =>
    host_nonstep_preserves_learners construction state family reward cycle steps achieved
  checkpointPreserves := fun receiver state bytes saved =>
    checkpoint_load_resume_preserves_learners construction receiver state bytes saved
  reachedCovered := fun _ reached =>
    reached_consumption_sound construction reached

end ExecutedContract

end AcornVerif.ExperienceConsumption
