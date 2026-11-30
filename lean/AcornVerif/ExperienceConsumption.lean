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

theorem consumesAt_stored_lt {Site : Type} {step experience lag : Nat} {site s : Site}
    (consumed : ConsumesAt step site experience (.direct s (.stored lag))) :
    experience < step := by
  have eq := consumed.2
  omega

theorem consumesAt_step_zero_stored_false {Site : Type} (experience lag : Nat) (site s : Site) :
    ¬ ConsumesAt 0 site experience (.direct s (.stored lag)) := by
  intro consumed
  have lt := consumesAt_stored_lt consumed
  omega

theorem onceOnly_no_stored_or_external {Site : Type} {events : List (ConsumptionEvent Site)}
    (valid : OnceOnlyNoReplay events) :
    (∀ s lag, ConsumptionEvent.direct s (.stored lag) ∉ events) ∧
      (∀ s, ConsumptionEvent.direct s .external ∉ events) := by
  refine ⟨fun s lag held => ?_, fun s held => ?_⟩
  · cases valid.1 s (.stored lag) held
  · cases valid.1 s .external held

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

theorem SameControllerWeights.refl (controller : Controller config dimension actions) :
    SameControllerWeights controller controller :=
  fun _ => rfl

theorem SameControllerWeights.symm {first second : Controller config dimension actions}
    (h : SameControllerWeights first second) : SameControllerWeights second first :=
  fun a => (h a).symm

theorem SameControllerWeights.trans {first middle second : Controller config dimension actions}
    (h₁ : SameControllerWeights first middle) (h₂ : SameControllerWeights middle second) :
    SameControllerWeights first second :=
  fun a => (h₁ a).trans (h₂ a)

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

theorem SameTransitionWeights.refl {criterion : Criterion} (t : Transition dimension criterion) :
    SameTransitionWeights t t :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

theorem SameTransitionWeights.symm {criterion : Criterion}
    {first second : Transition dimension criterion} (h : SameTransitionWeights first second) :
    SameTransitionWeights second first :=
  ⟨h.1.symm, fun i => (h.2.1 i).symm, fun a => (h.2.2 a).symm⟩

theorem SameTransitionWeights.trans {criterion : Criterion}
    {first middle second : Transition dimension criterion}
    (h₁ : SameTransitionWeights first middle) (h₂ : SameTransitionWeights middle second) :
    SameTransitionWeights first second :=
  ⟨h₁.1.trans h₂.1, fun i => (h₁.2.1 i).trans (h₂.2.1 i), fun a => (h₁.2.2 a).trans (h₂.2.2 a)⟩

def SameModelWeights : {criterion : Criterion} →
    Model dimension criterion → Model dimension criterion → Prop
  | .discounted, .discounted r₁ c₁ t₁, .discounted r₂ c₂ t₂ =>
    r₁.state.weights = r₂.state.weights ∧ c₁.state.weights = c₂.state.weights ∧
      SameTransitionWeights t₁ t₂
  | .differential, .differential r₁ c₁ d₁ t₁, .differential r₂ c₂ d₂ t₂ =>
    r₁.state.weights = r₂.state.weights ∧ c₁.state.weights = c₂.state.weights ∧
      d₁.state.weights = d₂.state.weights ∧ SameTransitionWeights t₁ t₂

theorem SameModelWeights.refl {criterion : Criterion} (model : Model dimension criterion) :
    SameModelWeights model model := by
  cases model with
  | discounted r c t => exact ⟨rfl, rfl, SameTransitionWeights.refl t⟩
  | differential r c d t => exact ⟨rfl, rfl, rfl, SameTransitionWeights.refl t⟩

theorem SameModelWeights.symm {criterion : Criterion}
    {first second : Model dimension criterion} (h : SameModelWeights first second) :
    SameModelWeights second first := by
  cases first <;> cases second
  · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  · exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem SameModelWeights.trans {criterion : Criterion}
    {first middle second : Model dimension criterion}
    (h₁ : SameModelWeights first middle) (h₂ : SameModelWeights middle second) :
    SameModelWeights first second := by
  cases first <;> cases middle <;> cases second
  · exact ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩
  · exact ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
      h₁.2.2.2.trans h₂.2.2.2⟩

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

theorem skill_begin_then_creditTemporal_preserves_weights {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {discounts : List Discount}
    (skill : Skill wordActions fConfig criterion dimension discounts)
    (features : SwiftTd.ActiveSet dimension) (potential : Potential) (learning : Bool)
    (rate : ConsumerRate) (drawn : PersistentDecision wordActions) (reward : Binary32)
    (gain : RewardRate) :
    let begun := skill.beginTemporal (modelOperations criterion dimension) features potential
      learning rate
    let credited := begun.1.creditTemporal (modelOperations criterion dimension) begun.2.1 begun.2.2
      drawn reward gain
    SameControllerWeights credited.policy skill.policy ∧
      SameModelWeights credited.model skill.model := by
  have hBegin := Skill.beginTemporal_def skill (modelOperations criterion dimension) features
    potential learning rate
  have hAge : (skill.beginOption features potential learning rate).2.1.age.val = 0 :=
    (skill.begin_coordinate features potential learning rate).2
  have hOpt := Skill.beginOption_def skill features potential learning rate
  dsimp only
  rw [Skill.creditTemporal_def]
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
  simp only [noModelStep, Bool.false_eq_true, ↓reduceIte, Skill.optionCredit_def]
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

def demonSlotState : {discounts : List Discount} →
    DemonBank dimension discounts → (i : Fin discounts.length) →
    NumericState ⟨.demon, .discounted (discounts[i.val])⟩ dimension
  | _ :: _, .cons learner _, ⟨0, _⟩ => learner.state
  | _ :: _, .cons _ tail, ⟨k + 1, hk⟩ => demonSlotState tail ⟨k, Nat.lt_of_succ_lt_succ hk⟩

def cumulantSlotVal : {discounts : List Discount} →
    Cumulants discounts → Fin discounts.length → Binary32
  | _ :: _, .cons _ value _, ⟨0, _⟩ => value
  | _ :: _, .cons _ _ tail, ⟨k + 1, hk⟩ => cumulantSlotVal tail ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem demonBank_step_slot_exact :
    ∀ {discounts : List Discount} (bank : DemonBank dimension discounts)
      (features : SwiftTd.ActiveSet dimension) (rewards : Cumulants discounts)
      (i : Fin discounts.length),
      demonSlotState (bank.step features rewards).bank i =
        ((demonSlotState bank i).step ⟨.demon, .discounted (discounts[i.val])⟩
          features (cumulantSlotVal rewards i)).1
  | [], .nil, _, .nil, ⟨_, hk⟩ => absurd hk (Nat.not_lt_zero _)
  | _ :: _, .cons learner tail, features, .cons origin reward rest, ⟨0, _⟩ => by
      rw [DemonBank.step_def]
      rfl
  | _ :: _, .cons learner tail, features, .cons origin reward rest, ⟨k + 1, hk⟩ => by
      rw [DemonBank.step_def]
      exact demonBank_step_slot_exact tail features rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩

def PolicyRefreshStep {wordActions : Word.Count} {criterion : Criterion}
    (before after : Controller (criterion.config .optionSkill) dimension wordActions.word.toNat) :
    Prop :=
  after = before ∨ after = Controller.initial _ _ _

theorem PolicyRefreshStep.refl {wordActions : Word.Count} {criterion : Criterion}
    (c : Controller (criterion.config .optionSkill) dimension wordActions.word.toNat) :
    PolicyRefreshStep c c :=
  Or.inl rfl

theorem PolicyRefreshStep.trans {wordActions : Word.Count} {criterion : Criterion}
    {a b c : Controller (criterion.config .optionSkill) dimension wordActions.word.toNat}
    (h₁ : PolicyRefreshStep a b) (h₂ : PolicyRefreshStep b c) : PolicyRefreshStep a c := by
  rcases h₂ with rfl | hInit
  · exact h₁
  · exact Or.inr hInit

def ModelRefreshStep {criterion : Criterion} (before after : Model dimension criterion) : Prop :=
  ∃ mid, (mid = before ∨ mid = Model.initial dimension criterion) ∧
    (after = mid ∨ ∃ (order : List (FeatIdx dimension)) (fresh : order.Nodup),
      after = mid.rerank order fresh)

theorem ModelRefreshStep.refl {criterion : Criterion} (m : Model dimension criterion) :
    ModelRefreshStep m m :=
  ⟨m, Or.inl rfl, Or.inl rfl⟩

inductive MetaRefreshStep {criterion : Criterion} :
    Controller (criterion.config .control) dimension metaCount.word.toNat →
    Controller (criterion.config .control) dimension metaCount.word.toNat → Prop where
  | refl (c : Controller (criterion.config .control) dimension metaCount.word.toNat) :
      MetaRefreshStep c c
  | reset (slot : Fin Acorn.FeatureConstants.skillCount)
      {c cMid : Controller (criterion.config .control) dimension metaCount.word.toNat}
      (before : MetaRefreshStep c cMid) :
      MetaRefreshStep c (cMid.resetAction (metaOfSkill slot))

theorem freeDispatch_install_refresh {shape : PatchShape} {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape wordActions fConfig criterion dimension discounts payload)
    (slot : Fin Acorn.FeatureConstants.skillCount) (target : Assignment fConfig) :
    (∀ idx : Fin Acorn.FeatureConstants.skillCount,
      PolicyRefreshStep state.lifecycle.consumers.skills[idx.val].policy
        (state.install slot target).lifecycle.consumers.skills[idx.val].policy ∧
      ((state.install slot target).lifecycle.consumers.skills[idx.val].model =
          state.lifecycle.consumers.skills[idx.val].model ∨
        (state.install slot target).lifecycle.consumers.skills[idx.val].model =
          Model.initial dimension criterion) ∧
      (state.lifecycle.consumers.skills[idx.val].following = none →
        (state.install slot target).lifecycle.consumers.skills[idx.val].following = none)) ∧
    MetaRefreshStep state.lifecycle.consumers.metaController
      (state.install slot target).lifecycle.consumers.metaController := by
  unfold FreeDispatch.install
  dsimp only
  split
  · refine ⟨fun idx => ?_, .refl _⟩
    by_cases eq : slot.val = idx.val
    · have hEq : slot = idx := Fin.ext eq
      subst hEq
      simp [PolicyRefreshStep]
    · simp [Vector.getElem_set_ne slot.isLt idx.isLt eq, PolicyRefreshStep]
  · refine ⟨fun idx => ?_, .reset slot (.refl _)⟩
    by_cases eq : slot.val = idx.val
    · have hEq : slot = idx := Fin.ext eq
      subst hEq
      simp [Skill.initial, PolicyRefreshStep]
    · simp [Vector.getElem_set_ne slot.isLt idx.isLt eq, PolicyRefreshStep]

theorem MetaRefreshStep.trans {criterion : Criterion}
    {a b c : Controller (criterion.config .control) dimension metaCount.word.toNat}
    (h₁ : MetaRefreshStep a b) (h₂ : MetaRefreshStep b c) : MetaRefreshStep a c := by
  induction h₂ with
  | refl _ => exact h₁
  | reset slot _ ih => exact .reset slot (ih h₁)

theorem freeDispatch_refreshModels_structure {shape : PatchShape} {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {discounts : List Discount} {payload : Type}
    (state : FreeDispatch shape wordActions fConfig criterion dimension discounts payload)
    (assign : Bool) :
    (∀ idx : Fin Acorn.FeatureConstants.skillCount,
      PolicyRefreshStep state.lifecycle.consumers.skills[idx.val].policy
        (state.refreshModels assign).lifecycle.consumers.skills[idx.val].policy ∧
      ModelRefreshStep state.lifecycle.consumers.skills[idx.val].model
        (state.refreshModels assign).lifecycle.consumers.skills[idx.val].model ∧
      (state.lifecycle.consumers.skills[idx.val].following = none →
        (state.refreshModels assign).lifecycle.consumers.skills[idx.val].following = none)) ∧
    MetaRefreshStep state.lifecycle.consumers.metaController
      (state.refreshModels assign).lifecycle.consumers.metaController := by
  have hRerank :
      ∀ st : FreeDispatch shape wordActions fConfig criterion dimension discounts payload,
      (∀ idx : Fin Acorn.FeatureConstants.skillCount,
        st.rerankModels.lifecycle.consumers.skills[idx.val].policy =
          st.lifecycle.consumers.skills[idx.val].policy ∧
        (∃ (order : List (FeatIdx dimension)) (fresh : order.Nodup),
          st.rerankModels.lifecycle.consumers.skills[idx.val].model =
            st.lifecycle.consumers.skills[idx.val].model.rerank order fresh) ∧
        st.rerankModels.lifecycle.consumers.skills[idx.val].following =
          st.lifecycle.consumers.skills[idx.val].following) ∧
      st.rerankModels.lifecycle.consumers.metaController =
        st.lifecycle.consumers.metaController := by
    intro st
    refine ⟨fun idx => ?_, rfl⟩
    rw [FreeDispatch.rerankModels_skill]
    exact ⟨rfl, ⟨_, _, rfl⟩, rfl⟩
  cases assign with
  | false =>
    rw [FreeDispatch.refreshModels_keep]
    obtain ⟨hSkills, hMeta⟩ := hRerank state
    refine ⟨fun idx => ?_, hMeta ▸ .refl _⟩
    obtain ⟨hPol, ⟨ord, fr, hMod⟩, hFol⟩ := hSkills idx
    exact ⟨hPol ▸ .refl _, ⟨_, Or.inl rfl, Or.inr ⟨ord, fr, hMod⟩⟩, fun h => hFol.trans h⟩
  | true =>
    rw [FreeDispatch.refreshModels_assign]
    have hFold : ∀ (slots : List (Fin Acorn.FeatureConstants.skillCount))
        (targets : Vector (Assignment fConfig) Acorn.FeatureConstants.skillCount)
        (cur : FreeDispatch shape wordActions fConfig criterion dimension discounts payload),
        (∀ idx : Fin Acorn.FeatureConstants.skillCount,
          PolicyRefreshStep cur.lifecycle.consumers.skills[idx.val].policy
            (slots.foldl (fun s sl => s.install sl targets[sl.val])
              cur).lifecycle.consumers.skills[idx.val].policy ∧
          ((slots.foldl (fun s sl => s.install sl targets[sl.val])
              cur).lifecycle.consumers.skills[idx.val].model =
              cur.lifecycle.consumers.skills[idx.val].model ∨
            (slots.foldl (fun s sl => s.install sl targets[sl.val])
              cur).lifecycle.consumers.skills[idx.val].model =
              Model.initial dimension criterion) ∧
          (cur.lifecycle.consumers.skills[idx.val].following = none →
            (slots.foldl (fun s sl => s.install sl targets[sl.val])
              cur).lifecycle.consumers.skills[idx.val].following = none)) ∧
        MetaRefreshStep cur.lifecycle.consumers.metaController
          (slots.foldl (fun s sl => s.install sl targets[sl.val])
            cur).lifecycle.consumers.metaController := by
      intro slots targets
      induction slots with
      | nil =>
        intro cur
        exact ⟨fun _ => ⟨.refl _, Or.inl rfl, id⟩, .refl _⟩
      | cons sl rest ih =>
        intro cur
        obtain ⟨hStepSkills, hStepMeta⟩ := freeDispatch_install_refresh cur sl targets[sl.val]
        obtain ⟨hRestSkills, hRestMeta⟩ := ih (cur.install sl targets[sl.val])
        refine ⟨fun idx => ?_, hStepMeta.trans hRestMeta⟩
        obtain ⟨hp1, hm1, hf1⟩ := hStepSkills idx
        obtain ⟨hp2, hm2, hf2⟩ := hRestSkills idx
        refine ⟨hp1.trans hp2, ?_, fun h => hf2 (hf1 h)⟩
        simp only [List.foldl_cons]
        rcases hm2 with hEq | hInit
        · rw [hEq]
          exact hm1
        · exact Or.inr hInit
    obtain ⟨hRefSkills, hRefMeta⟩ := hFold (List.finRange Acorn.FeatureConstants.skillCount)
      (rankAssignments dimension fConfig state.lifecycle.consumers.demons.rankingWeights
        (state.lifecycle.consumers.skills.map (·.interest.held))) state
    obtain ⟨hRkSkills, hRkMeta⟩ := hRerank state.refreshRanked
    refine ⟨fun idx => ?_, hRkMeta ▸ hRefMeta⟩
    obtain ⟨hp, hm, hf⟩ := hRefSkills idx
    obtain ⟨hpRk, ⟨ord, fr, hmRk⟩, hfRk⟩ := hRkSkills idx
    exact ⟨hpRk ▸ hp, ⟨_, hm, Or.inr ⟨ord, fr, hmRk⟩⟩, fun h => hfRk.trans (hf h)⟩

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

def planOneSlot {wordActions : Word.Count} {fConfig : Features.Config} {criterion : Criterion}
    {discounts : List Discount}
    (skills : Vector (Skill wordActions fConfig criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (query : SwiftTd.ActiveSet dimension) (gain : RewardRate) (rate : SwiftTd.ExploreRate)
    (slot : Fin Acorn.FeatureConstants.skillCount)
    (controller : Controller (criterion.config .control) dimension metaCount.word.toNat) :
    Controller (criterion.config .control) dimension metaCount.word.toNat :=
  (controller.plan (metaOfSkill slot) query
    (((skills.get slot).model.predict ⟨controller, rate⟩ query ⟨0, by decide⟩).target gain)).1

theorem planningBoundary_expectation_six_calls {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {discounts : List Discount}
    (state : PlanningResult criterion dimension)
    (skills : Vector (Skill wordActions fConfig criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (features : SwiftTd.ActiveSet dimension) (gain : RewardRate) (rate : SwiftTd.ExploreRate) :
    (planningBoundary .expectation state skills features gain rate).controller =
      let c0 := state.controller
      let c1 := planOneSlot skills features gain rate ⟨0, by decide⟩ c0
      let c2 := planOneSlot skills features gain rate ⟨1, by decide⟩ c1
      let c3 := planOneSlot skills features gain rate ⟨2, by decide⟩ c2
      let c4 := planOneSlot skills state.recent.selected gain rate ⟨0, by decide⟩ c3
      let c5 := planOneSlot skills state.recent.selected gain rate ⟨1, by decide⟩ c4
      planOneSlot skills state.recent.selected gain rate ⟨2, by decide⟩ c5 := by
  have hSlots : planningSlots = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by decide
  rw [planning_expectation]
  dsimp only [PlanningResult.backupAll, PlanningResult.sweepAll]
  rw [hSlots]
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

private theorem planningResult_backupAll_preserves_transient_beta {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {discounts : List Discount}
    (state : PlanningResult criterion dimension)
    (skills : Vector (Skill wordActions fConfig criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (features : SwiftTd.ActiveSet dimension) (gain : RewardRate) (rate : SwiftTd.ExploreRate) :
    SameControllerTransientBeta (state.backupAll skills features gain rate).controller
        state.controller ∧
      (state.backupAll skills features gain rate).recent = state.recent :=
  planning_fold_preserves
    (fun st slot => st.backup skills features gain rate slot)
    (fun st slot => planningResult_lookAhead_preserves_transient_beta st skills features gain
      rate slot)
    planningSlots state

private theorem planningResult_sweepAll_preserves_transient_beta {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {discounts : List Discount}
    (state : PlanningResult criterion dimension)
    (skills : Vector (Skill wordActions fConfig criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (features : SwiftTd.ActiveSet dimension) (gain : RewardRate) (rate : SwiftTd.ExploreRate) :
    SameControllerTransientBeta (state.sweepAll skills features gain rate).controller
        state.controller ∧
      (state.sweepAll skills features gain rate).recent = state.recent :=
  planning_fold_preserves
    (fun st slot => st.sweep skills features gain rate slot)
    (fun st slot => planningResult_lookAhead_preserves_transient_beta st skills features gain
      rate slot)
    planningSlots state

private theorem recentFeatures_advance_frames
    (store : RecentFeatures dimension) :
    store.advance.frames = store.frames :=
  rfl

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
    dsimp only
    rw [planning_expectation]
    dsimp only
    rw [recentFeatures_advance_frames]
    have hBackup := planningResult_backupAll_preserves_transient_beta
      state skills features gain rate
    have hSweep := planningResult_sweepAll_preserves_transient_beta
      (state.backupAll skills features gain rate) skills
      (state.backupAll skills features gain rate).recent.selected gain rate
    exact ⟨hSweep.1.trans hBackup.1, congrArg RecentFeatures.frames (hSweep.2.trans hBackup.2)⟩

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

theorem agent_retire_structure {interface : Interface} {profile : FeatureProfile}
    {fConfig : Features.Config} {criterion : Criterion} {planning : PlanningSelection}
    (state : Agent interface profile fConfig criterion dimension planning)
    (active : Vector Bool fConfig.units.count) :
    (profile.mode = .frozen → state.retire active = state) ∧
      (profile.mode ≠ .frozen →
        (state.retire active).control.runtime = state.control.runtime.retire active ∧
          (state.retire active).control.credit = state.control.credit ∧
          (state.retire active).control.average = state.control.average ∧
          (state.retire active).control.rate = state.control.rate ∧
          (state.retire active).control.lifetime = state.control.lifetime ∧
          (state.retire active).control.activeSlot = state.control.activeSlot) := by
  constructor
  · intro frozen
    simp [Agent.retire, frozen]
  · intro activeMode
    have nf : (profile.mode == .frozen) = false := by simp [activeMode]
    simp only [Agent.retire, nf, Bool.false_eq_true, ↓reduceIte, TemporalControl.activeSlot]
    exact ⟨trivial, trivial, trivial, trivial, trivial,
      by rw [state.control.runtime.retire_references active]⟩

end Mechanisms

section UnlinkedAndCounterexample

variable {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
  {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}

def ExecutingUnlinked
    (state : TemporalControl interface profile config criterion dimension) : Prop :=
  (∀ slot : Fin Acorn.FeatureConstants.skillCount,
    state.activeSlot = some slot →
      (state.runtime.lifecycle.consumers.skills.get slot).following = none) ∧
    (profile.mode = .frozen →
      ∀ slot : Fin Acorn.FeatureConstants.skillCount,
        (state.runtime.lifecycle.consumers.skills.get slot).following = none)

theorem executingUnlinked_initial :
    ExecutingUnlinked (TemporalControl.initial interface profile config criterion dimension) := by
  refine ⟨fun slot active => ?_, fun _ slot => ?_⟩
  · simp [TemporalControl.initial, TemporalControl.activeSlot, TemporalReferences.cold,
      Occupancy.executing] at active
  · simp [TemporalControl.initial, Ensemble.initial, vec_get_eq, Skill.initial]

theorem executingUnlinked_of_all_unlinked
    (state : TemporalControl interface profile config criterion dimension)
    (allNone : ∀ slot : Fin Acorn.FeatureConstants.skillCount,
      (state.runtime.lifecycle.consumers.skills.get slot).following = none) :
    ExecutingUnlinked state :=
  ⟨fun slot _ => allNone slot, fun _ slot => allNone slot⟩

private theorem ensemble_release_preserves_following_none {wordActions : Word.Count}
    {discounts : List Discount}
    (ensemble : Ensemble wordActions config criterion dimension discounts)
    (unit : Fin config.units.count) (slot : Fin Acorn.FeatureConstants.skillCount)
    (unlinked : (ensemble.skills.get slot).following = none) :
    ((ensemble.release unit).skills.get slot).following = none := by
  simp only [vec_get_eq, Ensemble.release, Vector.getElem_map] at unlinked ⊢
  split
  · rfl
  · exact unlinked

private theorem ensemble_releaseAll_preserves_following_none {wordActions : Word.Count}
    {discounts : List Discount} (units : List (Fin config.units.count))
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    ∀ (ensemble : Ensemble wordActions config criterion dimension discounts),
      (ensemble.skills.get slot).following = none →
      ((ensemble.releaseAll units).skills.get slot).following = none := by
  induction units with
  | nil => intro _ h; exact h
  | cons u rest ih =>
    intro ensemble h
    exact ih _ (ensemble_release_preserves_following_none ensemble u slot h)

private theorem featureRuntime_retire_preserves_following_none {shape : PatchShape}
    {wordActions : Word.Count} {discounts : List Discount} {act exp dec : Type}
    (rt : FeatureRuntime shape wordActions config criterion dimension discounts act exp dec)
    (active : Vector Bool config.units.count) (slot : Fin Acorn.FeatureConstants.skillCount)
    (unlinked : (rt.lifecycle.consumers.skills.get slot).following = none) :
    ((rt.retire active).lifecycle.consumers.skills.get slot).following = none := by
  unfold FeatureRuntime.retire
  dsimp only
  apply ensemble_releaseAll_preserves_following_none
  exact rt.lifecycle.test_preserves rt.references.phase.free active
    (fun ens => (ens.skills.get slot).following = none)
    (fun ens feat h => by simpa [vec_get_eq, Ensemble.retire, Skill.retire] using h) unlinked

theorem executingUnlinked_retire
    (state : Agent interface profile config criterion dimension planning)
    (active : Vector Bool config.units.count)
    (unlinked : ExecutingUnlinked state.control) :
    ExecutingUnlinked (state.retire active).control := by
  by_cases frozen : profile.mode = .frozen
  · rw [(agent_retire_structure state active).1 frozen]
    exact unlinked
  · obtain ⟨hRt, _, _, _, _, hAct⟩ := (agent_retire_structure state active).2 frozen
    refine ⟨fun slot isAct => ?_, fun hF => absurd hF frozen⟩
    rw [hAct] at isAct
    rw [hRt]
    exact featureRuntime_retire_preserves_following_none state.control.runtime active slot
      (unlinked.1 slot isAct)

theorem frozen_skills_following_preserved_select
    (state next : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials) (reward : Binary32)
    (goal : Bool) (decision : TemporalDecision interface.actions)
    (frozen : profile.mode = .frozen)
    (allNone : ∀ slot : Fin Acorn.FeatureConstants.skillCount,
      (state.runtime.lifecycle.consumers.skills.get slot).following = none)
    (executed : state.selectWithOperations models plan features declared reward goal =
      some (next, decision)) :
    ∀ slot : Fin Acorn.FeatureConstants.skillCount,
      (next.runtime.lifecycle.consumers.skills.get slot).following = none := by
  have hFrozenBool : (profile.mode != .frozen) = false := by simp [frozen]
  have hPrep : ∀ s : TemporalControl interface profile config criterion dimension,
      (s.prepareSelection models features reward).runtime.lifecycle.consumers.skills =
        s.runtime.lifecycle.consumers.skills := by
    intro s; unfold TemporalControl.prepareSelection; dsimp only; split <;> split <;> rfl
  have hClose : ∀ (s : TemporalControl interface profile config criterion dimension)
      (cl : Closing interface.actions config criterion dimension interface.layout
        (EndingPayload (profile.mode != .frozen))) (t : Binary32),
      (s.closeOption models features cl reward t).1.runtime.lifecycle.consumers.skills =
        s.runtime.lifecycle.consumers.skills := by
    intro s cl t
    rw [TemporalControl.closeOption_eq]
    dsimp only
    cases cl.oldOwner with
    | some _ => rfl
    | none =>
      simp only [Option.getD_none, Skill.endTemporal_def, Skill.terminateOption_def,
        OptionActivation.learning, hFrozenBool, Bool.false_eq_true, ↓reduceIte,
        TemporalControl.withSkill]
      ext i hi
      by_cases hEq : cl.slot.val = i
      · subst hEq
        simp [vec_get_eq]
      · simp [Vector.getElem_set_ne cl.slot.isLt hi hEq]
  have hStepOpt : ∀ (s : TemporalControl interface profile config criterion dimension)
      (sl : Fin Acorn.FeatureConstants.skillCount)
      (act : OptionActivation (profile.mode != .frozen))
      (cont : OptionContinuation interface.actions dimension act)
      (mv : Vector Binary32 metaCount.word.toNat) (md : Option (PolicyDecision metaCount))
      (st : Bool) (en : Option EndEvent),
      (s.stepOption models sl act cont reward mv md st en).1.runtime.lifecycle.consumers.skills =
        s.runtime.lifecycle.consumers.skills := by
    intro s sl act cont mv md st en
    rw [TemporalControl.stepOption_eq]
    dsimp only
    rw [Skill.stepTemporal_eq]
    simp only [OptionActivation.learning, hFrozenBool, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, Skill.optionStep_def, TemporalControl.withPhase, TemporalControl.withSkill]
    ext i hi
    by_cases hEq : sl.val = i
    · subst hEq
      simp [vec_get_eq]
    · simp [Vector.getElem_set_ne sl.isLt hi hEq]
  have hDispatch : ∀ (s n : TemporalControl interface profile config criterion dimension)
      (md : PolicyDecision metaCount) (en : Option EndEvent)
      (dec : TemporalDecision interface.actions),
      s.dispatchMeta models features declared reward goal md en = some (n, dec) →
      (∀ sl, (s.runtime.lifecycle.consumers.skills.get sl).following = none) →
      ∀ sl, (n.runtime.lifecycle.consumers.skills.get sl).following = none := by
    intro s n md en dec hD hNone
    rw [TemporalControl.dispatchMeta_eq] at hD
    have hLM : s.learnMeta features md = s := by rw [TemporalControl.learnMeta_eq]; simp [frozen]
    rw [hLM] at hD
    dsimp only at hD
    cases hMeta : skillOfMeta md.action with
    | none =>
      simp only [hMeta, pure, Option.some.injEq] at hD
      cases hD
      exact hNone
    | some sl =>
      simp only [hMeta] at hD
      cases hPot : (s.runtime.lifecycle.consumers.skills.get sl).interest.potential features
          declared with
      | none => simp [hPot, bind, Option.bind] at hD
      | some pot =>
        simp only [hPot, bind, Option.bind, pure, Option.some.injEq] at hD
        have hEqN : n = (TemporalControl.stepOption _ _ _ _ _ _ _ _ _ _).1 :=
          (congrArg Prod.fst hD).symm
        rw [hEqN, hStepOpt]
        simp only [Skill.settleTemporal_def, hFrozenBool, Bool.false_eq_true, ↓reduceIte,
          Skill.beginTemporal_def, (Skill.beginOption_def ..).1, TemporalControl.withSkill]
        intro idx
        by_cases hEq : sl.val = idx.val
        · have hIdx : sl = idx := Fin.ext hEq
          subst hIdx
          simpa [vec_get_eq] using hNone sl
        · simp only [vec_get_eq, Vector.getElem_set_ne sl.isLt idx.isLt hEq]
          exact hNone idx
  have hBound : ∀ (s n : TemporalControl interface profile config criterion dimension)
      (cl : Option (Closing interface.actions config criterion dimension interface.layout
        (EndingPayload (profile.mode != .frozen)))) (en : Option EndEvent)
      (dec : TemporalDecision interface.actions),
      s.atBoundary models plan features declared reward goal cl en = some (n, dec) →
      (∀ sl, (s.runtime.lifecycle.consumers.skills.get sl).following = none) →
      ∀ sl, (n.runtime.lifecycle.consumers.skills.get sl).following = none := by
    intro s n cl en dec hB hNone
    unfold TemporalControl.atBoundary at hB
    have hRefNone : ∀ sl,
        ((s.refreshFree cl).1.runtime.lifecycle.consumers.skills.get sl).following = none := by
      intro sl
      exact ((freeDispatch_refreshModels_structure
        ⟨s.runtime.lifecycle, s.runtime.references.modelPredictions, cl⟩
        profile.ranksSubtasks).1 sl).2.2 (hNone sl)
    generalize s.refreshFree cl = ref at hB hRefNone
    dsimp only at hB
    have hPlanNone : ∀ sl,
        (((ref.1.planFree plan features).drawMeta features).1.runtime.lifecycle.consumers.skills.get
          sl).following = none := hRefNone
    generalize (ref.1.planFree plan features).drawMeta features = drawn at hB hPlanNone
    cases hRef2 : ref.2 with
    | none =>
      simp only [hRef2] at hB
      exact hDispatch drawn.1 n drawn.2 en dec hB hPlanNone
    | some cl' =>
      simp only [hRef2] at hB
      apply hDispatch _ n drawn.2 _ dec hB
      intro sl
      rw [hClose]
      exact hPlanNone sl
  unfold TemporalControl.selectWithOperations at executed
  have hPrepNone : ∀ sl,
      ((state.prepareSelection models features reward).runtime.lifecycle.consumers.skills.get
        sl).following = none := by
    intro sl; rw [hPrep]; exact allNone sl
  generalize state.prepareSelection models features reward = prep at executed hPrepNone
  dsimp only at executed
  cases hServe : prep.serve features with
  | some res =>
    simp only [hServe, pure, Option.some.injEq] at executed
    cases executed
    unfold TemporalControl.serve at hServe
    cases hPh : prep.runtime.references.phase with
    | idle => simp [hPh] at hServe
    | option _ _ => simp [hPh] at hServe
    | exploring committed =>
      simp only [hPh] at hServe
      cases hSrv : committed.run.serve with
      | none => simp [hSrv, bind, Option.bind] at hServe
      | some pair =>
        simp only [hSrv, bind, Option.bind, pure, Option.some.injEq] at hServe
        have hEqN : next = _ := (congrArg Prod.fst hServe).symm
        rw [hEqN]
        have hIntSkills :
            (prep.interrupt committed.origin).1.runtime.lifecycle.consumers.skills =
              prep.runtime.lifecycle.consumers.skills := by
          cases committed.origin with
          | none => rfl
          | some p =>
            simp [TemporalControl.interrupt, OptionActivation.learning, hFrozenBool]
        have hSkip : ∀ s : TemporalControl interface profile config criterion dimension,
            s.skipMeta.runtime.lifecycle.consumers.skills =
              s.runtime.lifecycle.consumers.skills := by
          intro s; unfold TemporalControl.skipMeta; split <;> rfl
        have hWo : ∀ s : TemporalControl interface profile config criterion dimension,
            s.withoutPlanning.runtime.lifecycle.consumers.skills =
              s.runtime.lifecycle.consumers.skills := fun _ => rfl
        intro sl
        have hBase :
            ((prep.interrupt committed.origin).1.runtime.lifecycle.consumers.skills.get
              sl).following = none := by
          rw [hIntSkills]
          exact hPrepNone sl
        split <;> split
        all_goals
          first
            | (rw [hWo, hSkip]; exact hBase)
            | (rw [hWo]; exact hBase)
            | (rw [hSkip]; exact hBase)
            | exact hBase
  | none =>
    simp only [hServe] at executed
    split at executed
    · simp only [pure, Option.some.injEq] at executed
      cases executed
      exact hPrepNone
    · cases hPh : prep.runtime.references.phase with
      | idle =>
        simp only [hPh] at executed
        exact hBound (prep.withPhase .idle) next none none decision executed hPrepNone
      | exploring committed =>
        simp only [hPh] at executed
        exact hBound (prep.withPhase .idle) next none none decision executed hPrepNone
      | option optSlot act =>
        simp only [hPh] at executed
        cases hPot : ((prep.withPhase .idle).runtime.lifecycle.consumers.skills.get
            optSlot).interest.potential features declared with
        | none => simp [hPot, bind, Option.bind] at executed
        | some pot =>
          simp only [hPot, bind, Option.bind] at executed
          split at executed
          · simp only [pure, Option.some.injEq] at executed
            have hEqN : next = _ := (congrArg Prod.fst executed).symm
            rw [hEqN]
            have hSkip : ∀ s : TemporalControl interface profile config criterion dimension,
                s.skipMeta.runtime.lifecycle.consumers.skills =
                  s.runtime.lifecycle.consumers.skills := by
              intro s; unfold TemporalControl.skipMeta; split <;> rfl
            intro sl
            rw [hSkip, hStepOpt]
            exact hPrepNone sl
          · cases criterion with
            | differential =>
              exact hBound (prep.withPhase .idle) next _ none decision executed hPrepNone
            | discounted =>
              apply hBound _ next none _ decision executed
              intro sl
              rw [hClose]
              exact hPrepNone sl

theorem frozen_skills_following_preserved_draw
    (state next : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials) (goal : Bool)
    (owed : Owed interface profile config criterion dimension)
    (decision : TemporalDecision interface.actions) (reward : Binary32)
    (frozen : profile.mode = .frozen)
    (allNone : ∀ slot : Fin Acorn.FeatureConstants.skillCount,
      (state.runtime.lifecycle.consumers.skills.get slot).following = none)
    (executed : state.drawFirst models plan features declared goal =
      some (next, owed, decision)) :
    ∀ slot : Fin Acorn.FeatureConstants.skillCount,
      ((next.settle owed models features reward goal).runtime.lifecycle.consumers.skills.get
        slot).following = none := by
  have hFrozenBool : (profile.mode != .frozen) = false := by simp [frozen]
  have hSettle : ∀ (s : TemporalControl interface profile config criterion dimension),
      (s.settle owed models features reward goal).runtime.lifecycle.consumers.skills =
        s.runtime.lifecycle.consumers.skills := by
    intro s
    have hOwe : ∀ t : TemporalControl interface profile config criterion dimension,
        (t.oweReward reward).runtime.lifecycle.consumers.skills =
          t.runtime.lifecycle.consumers.skills := by
      intro t; unfold TemporalControl.oweReward; split <;> rfl
    have hSkip : ∀ t : TemporalControl interface profile config criterion dimension,
        t.skipMeta.runtime.lifecycle.consumers.skills =
          t.runtime.lifecycle.consumers.skills := by
      intro t; unfold TemporalControl.skipMeta; split <;> rfl
    have hClose : ∀ (t : TemporalControl interface profile config criterion dimension)
        (cl : Closing interface.actions config criterion dimension interface.layout
          (EndingPayload (profile.mode != .frozen))) (term : Binary32),
        (t.closeOption models features cl reward term).1.runtime.lifecycle.consumers.skills =
          t.runtime.lifecycle.consumers.skills := by
      intro t cl term
      rw [TemporalControl.closeOption_eq]
      dsimp only
      cases cl.oldOwner with
      | some _ => rfl
      | none =>
        simp only [Option.getD_none, Skill.endTemporal_def, Skill.terminateOption_def,
          OptionActivation.learning, hFrozenBool, Bool.false_eq_true, ↓reduceIte,
          TemporalControl.withSkill]
        ext i hi
        by_cases hEq : cl.slot.val = i
        · subst hEq; simp [vec_get_eq]
        · simp [Vector.getElem_set_ne cl.slot.isLt hi hEq]
    cases owed with
    | settled => rfl
    | served skip =>
      cases skip <;> simp only [TemporalControl.settle, ↓reduceIte, Bool.false_eq_true, hSkip, hOwe]
    | continuing sl act cont dr =>
      simp only [TemporalControl.settle, hSkip, TemporalControl.creditOption_eq,
        Skill.creditTemporal_def, OptionActivation.learning, hFrozenBool, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Skill.optionCredit_def, TemporalControl.withSkill]
      rw [← hOwe s]
      ext i hi
      by_cases hEq : sl.val = i
      · subst hEq; simp [vec_get_eq]
      · simp [Vector.getElem_set_ne sl.isLt hi hEq]
    | boundary cl md st =>
      have hLM : ∀ t : TemporalControl interface profile config criterion dimension,
          (t.learnMeta features md).runtime.lifecycle.consumers.skills =
            t.runtime.lifecycle.consumers.skills := by
        intro t; rw [TemporalControl.learnMeta_eq]; split <;> rfl
      cases st with
      | none =>
        cases cl with
        | none => simp only [TemporalControl.settle, hLM, hOwe]
        | some c => simp only [TemporalControl.settle, hLM, hClose, hOwe]
      | some sd =>
        simp only [TemporalControl.settle, TemporalControl.startOption_eq,
          Skill.startTemporal_def, Skill.settleTemporal_def, hFrozenBool, Bool.false_eq_true,
          ↓reduceIte, Skill.beginTemporal_def, (Skill.beginOption_def ..).1,
          Skill.creditTemporal_def, OptionActivation.learning, Bool.false_and,
          Skill.optionCredit_def, TemporalControl.withSkill]
        cases cl with
        | none =>
          ext i hi
          by_cases hEq : sd.slot.val = i
          · subst hEq; simp [vec_get_eq, hLM, hOwe]
          · simp [Vector.getElem_set_ne sd.slot.isLt hi hEq, hLM, hOwe]
        | some c =>
          ext i hi
          by_cases hEq : sd.slot.val = i
          · subst hEq; simp [vec_get_eq, hLM, hClose, hOwe]
          · simp [Vector.getElem_set_ne sd.slot.isLt hi hEq, hLM, hClose, hOwe]
  intro sl
  rw [hSettle next]
  have hDrawNone : ∀ s : TemporalControl interface profile config criterion dimension,
      (s.prepareDraw models features).runtime.lifecycle.consumers.skills =
        s.runtime.lifecycle.consumers.skills := by
    intro s; unfold TemporalControl.prepareDraw; dsimp only; split <;> rfl
  have hBound : ∀ (s n : TemporalControl interface profile config criterion dimension)
      (cl : Option (Closing interface.actions config criterion dimension interface.layout
        (EndingPayload (profile.mode != .frozen)))) (est : Binary32)
      (ow : Owed interface profile config criterion dimension)
      (dec : TemporalDecision interface.actions),
      s.drawBoundary plan features declared cl est = some (n, ow, dec) →
      (∀ idx, (s.runtime.lifecycle.consumers.skills.get idx).following = none) →
      ∀ idx, (n.runtime.lifecycle.consumers.skills.get idx).following = none := by
    intro s n cl est ow dec hB hN
    unfold TemporalControl.drawBoundary at hB
    have hRefNone : ∀ idx,
        ((s.refreshFree cl).1.runtime.lifecycle.consumers.skills.get idx).following = none := by
      intro idx
      exact ((freeDispatch_refreshModels_structure
        ⟨s.runtime.lifecycle, s.runtime.references.modelPredictions, cl⟩
        profile.ranksSubtasks).1 idx).2.2 (hN idx)
    generalize s.refreshFree cl = ref at hB hRefNone
    dsimp only at hB
    have hDrNone : ∀ idx,
        (((ref.1.planFree plan features).drawMeta features).1.runtime.lifecycle.consumers.skills.get
          idx).following = none := hRefNone
    generalize (ref.1.planFree plan features).drawMeta features = drawn at hB hDrNone
    cases hMeta : skillOfMeta drawn.2.action with
    | none =>
      simp only [hMeta, Option.some.injEq] at hB
      cases hB
      exact hDrNone
    | some idx =>
      simp only [hMeta] at hB
      cases hPot : (drawn.1.runtime.lifecycle.consumers.skills.get idx).interest.potential features
          declared with
      | none => simp [hPot, bind, Option.bind] at hB
      | some pot =>
        simp only [hPot, bind, Option.bind, pure, Option.some.injEq] at hB
        cases hB
        exact hDrNone
  unfold TemporalControl.drawFirst at executed
  have hPrepNone : ∀ idx,
      ((state.prepareDraw models features).runtime.lifecycle.consumers.skills.get
        idx).following = none := by
    intro idx; rw [hDrawNone]; exact allNone idx
  generalize state.prepareDraw models features = prep at executed hPrepNone
  dsimp only at executed
  cases hServe : prep.serveDraw features with
  | some res =>
    simp only [hServe, pure, Option.some.injEq] at executed
    cases executed
    unfold TemporalControl.serveDraw at hServe
    cases hPh : prep.runtime.references.phase with
    | idle => simp [hPh] at hServe
    | option _ _ => simp [hPh] at hServe
    | exploring committed =>
      simp only [hPh] at hServe
      cases hSrv : committed.run.serve with
      | none => simp [hSrv, bind, Option.bind] at hServe
      | some pair =>
        simp only [hSrv, bind, Option.bind, pure, Option.some.injEq] at hServe
        have hEqN : res.1 = _ := (congrArg Prod.fst hServe).symm
        rw [hEqN]
        have hIntSkills :
            (prep.interrupt committed.origin).1.runtime.lifecycle.consumers.skills =
              prep.runtime.lifecycle.consumers.skills := by
          cases committed.origin with
          | none => rfl
          | some p =>
            simp [TemporalControl.interrupt, OptionActivation.learning, hFrozenBool]
        split
        · change ((prep.interrupt committed.origin).1.runtime.lifecycle.consumers.skills.get
            sl).following = none
          rw [hIntSkills]; exact hPrepNone sl
        · change ((prep.interrupt committed.origin).1.runtime.lifecycle.consumers.skills.get
            sl).following = none
          rw [hIntSkills]; exact hPrepNone sl
  | none =>
    simp only [hServe] at executed
    split at executed
    · simp only [pure, Option.some.injEq] at executed
      cases executed
      exact hPrepNone sl
    · cases hPh : prep.runtime.references.phase with
      | idle =>
        simp only [hPh] at executed
        exact hBound (prep.withPhase .idle) next none .zero owed decision executed hPrepNone sl
      | exploring committed =>
        simp only [hPh] at executed
        exact hBound (prep.withPhase .idle) next none .zero owed decision executed hPrepNone sl
      | option optSlot act =>
        simp only [hPh] at executed
        cases hPot : ((prep.withPhase .idle).runtime.lifecycle.consumers.skills.get
            optSlot).interest.potential features declared with
        | none => simp [hPot, bind, Option.bind] at executed
        | some pot =>
          simp only [hPot, bind, Option.bind] at executed
          split at executed
          · simp only [pure, Option.some.injEq] at executed
            cases executed
            exact hPrepNone sl
          · exact hBound (prep.withPhase .idle) next _ _ owed decision executed hPrepNone sl

theorem executingUnlinked_learn
    (mid : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (obs : Frame interface) (reward : Binary32)
    (goal : Bool) (decision : TemporalDecision interface.actions)
    (noHierActive : profile.usesHierarchy = false → mid.activeSlot = none)
    (frozenNone : profile.mode = .frozen →
      ∀ slot : Fin Acorn.FeatureConstants.skillCount,
        (mid.runtime.lifecycle.consumers.skills.get slot).following = none) :
    ExecutingUnlinked (mid.learn features obs reward goal decision) := by
  unfold TemporalControl.learn
  dsimp only
  have hFinish : ∀ s : TemporalControl interface profile config criterion dimension,
      (s.finish features obs reward decision).activeSlot = s.activeSlot ∧
        (s.finish features obs reward decision).runtime.lifecycle.consumers.skills =
          s.runtime.lifecycle.consumers.skills := by
    intro s
    rw [TemporalControl.finish_eq]
    exact ⟨rfl, rfl⟩
  have hClose : ∀ (s : TemporalControl interface profile config criterion dimension)
      (c : Option Binary32),
      (s.closeSpan c).activeSlot = s.activeSlot ∧
        (s.closeSpan c).runtime.lifecycle.consumers.skills =
          s.runtime.lifecycle.consumers.skills := by
    intro s c
    cases c with
    | none => exact ⟨rfl, rfl⟩
    | some v => rw [TemporalControl.closeSpan_eq]; exact ⟨rfl, rfl⟩
  have hFollowActive :
      (mid.followOptions (modelOperations criterion dimension) features obs.declared reward goal
        decision).activeSlot = mid.activeSlot := by
    rw [TemporalControl.followOptions_eq]
    split <;> rfl
  refine ⟨fun slot isAct => ?_, fun frozen slot => ?_⟩
  · rw [(hFinish _).1, (hClose _ _).1, hFollowActive] at isAct
    rw [(hFinish _).2, (hClose _ _).2, TemporalControl.followOptions_eq]
    by_cases hHier : profile.usesHierarchy = true
    · by_cases hF : profile.mode = .frozen
      · simp only [hHier, hF, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact frozenNone hF slot
      · have hCond : (profile.usesHierarchy && profile.mode != .frozen) = true := by
          simp [hHier, hF]
        simp only [hCond, ↓reduceIte, vec_get_eq, Vector.getElem_mapFinIdx]
        have hEq : (mid.activeSlot == some slot) = true := by simp [isAct]
        rw [hEq, followSlot_executing_clears_only]
    · have hNoHier : profile.usesHierarchy = false := Bool.eq_false_iff.mpr hHier
      rw [noHierActive hNoHier] at isAct
      cases isAct
  · rw [(hFinish _).2, (hClose _ _).2, TemporalControl.followOptions_eq]
    simp only [frozen, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact frozenNone frozen slot

theorem executingUnlinked_actOrdered (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (unlinked : ExecutingUnlinked state.control) :
    ExecutingUnlinked (state.actOrdered order percept).1.control := by
  change ExecutingUnlinked ((state.choose order percept).learned.retire
    (state.choose order percept).units).control
  apply executingUnlinked_retire
  change ExecutingUnlinked ((_ : TemporalControl interface profile config criterion dimension).learn
    _ _ _ _ _)
  apply executingUnlinked_learn
  · intro noHier
    have hEp := (state.choose order percept).episodes.2 noHier
    have hF : ∀ s : TemporalControl interface profile config criterion dimension,
        (s.learn (state.choose order percept).features (state.choose order percept).percept.frame
          (state.choose order percept).percept.reward
          (state.choose order percept).percept.frame.achieved
          (state.choose order percept).decision).activeSlot = s.activeSlot := by
      intro s
      unfold TemporalControl.learn
      dsimp only
      rw [TemporalControl.finish_eq]
      change ((s.followOptions _ _ _ _ _ _).closeSpan _).activeSlot = s.activeSlot
      cases s.takeoverValue _ _ _ _ with
      | none =>
        rw [TemporalControl.followOptions_eq]
        split <;> rfl
      | some v =>
        rw [TemporalControl.closeSpan_eq]
        change (s.followOptions _ _ _ _ _ _).activeSlot = s.activeSlot
        rw [TemporalControl.followOptions_eq]
        split <;> rfl
    rw [← hF]
    exact hEp
  · intro frozen
    have hPlanSkills : ∀ (s : TemporalControl interface profile config criterion dimension)
        (dec : TemporalDecision interface.actions) (feat : SwiftTd.ActiveSet dimension),
        (s.planAfter planning feat dec).runtime.lifecycle.consumers.skills =
          s.runtime.lifecycle.consumers.skills := by
      intro s dec feat
      unfold TemporalControl.planAfter
      split <;> rfl
    cases order with
    | learnThenAct =>
      obtain ⟨hSel, hOrd, hPerc, hFeat, _, hOwed⟩ :=
        state.choose_selected .learnThenAct (by decide) percept
      rw [hOrd, hPerc, hFeat, hOwed]
      exact frozen_skills_following_preserved_select state.advanceClock.control _ _ _ _ _ _ _ _
        frozen (unlinked.2 frozen) hSel
    | planAfterAct =>
      obtain ⟨hSel, hOrd, hPerc, hFeat, _, hOwed⟩ :=
        state.choose_selected .planAfterAct (by decide) percept
      rw [hOrd, hPerc, hFeat, hOwed]
      intro slot
      change (((state.choose .planAfterAct percept).control.planAfter planning _
        _).runtime.lifecycle.consumers.skills.get slot).following = none
      rw [hPlanSkills]
      exact frozen_skills_following_preserved_select state.advanceClock.control _ _ _ _ _ _ _ _
        frozen (unlinked.2 frozen) hSel slot
    | actThenLearn =>
      obtain ⟨hDr, hOrd, hPerc, hFeat, _⟩ := state.choose_drawn percept
      rw [hOrd, hPerc, hFeat]
      intro slot
      change ((((state.choose .actThenLearn percept).control.settle _ _ _ _ _).planAfter planning
        _ _).runtime.lifecycle.consumers.skills.get slot).following = none
      rw [hPlanSkills]
      exact frozen_skills_following_preserved_draw state.advanceClock.control _ _ _ _ _ _ _ _ _
        frozen (unlinked.2 frozen) hDr slot

theorem executingUnlinked_host_nonstep (construction : AgentConstruction)
    (state : construction.State) (family : Host.GoalFamily) (reward : Binary32)
    (cycle steps : UInt64) (achieved : Bool)
    (unlinked : ExecutingUnlinked state.agent.control) :
    ExecutingUnlinked (construction.callbacks.recordEnvironment state family reward).agent.control ∧
      ExecutingUnlinked
        (construction.callbacks.recordAttempt state family cycle steps achieved).agent.control ∧
      ExecutingUnlinked state.censorObservations.agent.control ∧
      ExecutingUnlinked state.beginSession.agent.control ∧
      ExecutingUnlinked state.agent.clear.control := by
  refine ⟨?_, ?_, ?_, ?_, executingUnlinked_initial⟩
  · rw [AgentConstruction.callbacks_recordEnvironment]; exact unlinked
  · rw [AgentConstruction.callbacks_recordAttempt]; exact unlinked
  · rw [AgentConstruction.State.censorObservations_agent]; exact unlinked
  · rw [AgentConstruction.State.beginSession_agent]; exact unlinked

theorem executingUnlinked_checkpoint_roundtrip (construction : AgentConstruction)
    (receiver state : construction.State) (bytes : List UInt8)
    (saved : Checkpoint.saveBytes construction state = .ok bytes)
    (unlinked : ExecutingUnlinked state.agent.control) :
    ∃ loaded resumed,
      Checkpoint.load construction receiver bytes = .ok loaded ∧
      Checkpoint.resume construction receiver bytes = .ok resumed ∧
      ExecutingUnlinked loaded.agent.control ∧
      ExecutingUnlinked resumed.agent.control := by
  refine ⟨state, state.beginSession, load_saved construction receiver state bytes saved,
    resume_saved construction receiver state bytes saved, unlinked, ?_⟩
  rw [AgentConstruction.State.beginSession_agent]
  exact unlinked

inductive ColdReached (construction : AgentConstruction) :
    Agent Grid.interface construction.profile construction.config construction.criterion
      construction.dimension construction.planning → Prop where
  | initial :
      ColdReached construction (Agent.initial _ _ _ _ _ _)
  | step {agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning}
      (before : ColdReached construction agent) (observation : Host.Observation)
      (result : Host.RawStepResult) :
      ColdReached construction
        (agent.actOrdered construction.order
          (Grid.percept construction.profile.taskMode observation result.reward
            result.events.done)).1
  | environment {agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning}
      (before : ColdReached construction agent) (family : Host.GoalFamily) (reward : Binary32) :
      ColdReached construction
        (construction.agentCallbacks.recordEnvironment agent family reward)
  | attempt {agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning}
      (before : ColdReached construction agent) (family : Host.GoalFamily)
      (cycle steps : UInt64) (achieved : Bool) :
      ColdReached construction
        (construction.agentCallbacks.recordAttempt agent family cycle steps achieved)
  | censored {agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning}
      (before : ColdReached construction agent) :
      ColdReached construction agent.censorObservations
  | session {agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning}
      (before : ColdReached construction agent) :
      ColdReached construction agent.beginSession
  | cleared {agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning}
      (before : ColdReached construction agent) :
      ColdReached construction agent.clear
  | roundtrip {state : construction.State} {receiver : construction.State} {bytes : List UInt8}
      (before : ColdReached construction state.agent)
      (saved : Checkpoint.saveBytes construction state = .ok bytes)
      {loaded : construction.State}
      (restored : Checkpoint.load construction receiver bytes = .ok loaded) :
      ColdReached construction loaded.agent

theorem coldReached_executingUnlinked (construction : AgentConstruction)
    {agent : Agent Grid.interface construction.profile construction.config construction.criterion
      construction.dimension construction.planning}
    (reached : ColdReached construction agent) :
    ExecutingUnlinked agent.control := by
  induction reached with
  | initial => exact executingUnlinked_initial
  | step _ _ _ ih => exact executingUnlinked_actOrdered construction.order _ _ ih
  | environment _ _ _ ih => exact ih
  | attempt _ _ _ _ _ ih => exact ih
  | censored _ ih => exact ih
  | session _ ih => exact ih
  | cleared _ _ => exact executingUnlinked_initial
  | @roundtrip state receiver bytes _ saved loaded restored ih =>
    have same := load_saved construction receiver state bytes saved
    rw [same] at restored
    cases Except.ok.inj restored
    exact ih

theorem coldReached_subset_reached (construction : AgentConstruction)
    {agent : Agent Grid.interface construction.profile construction.config construction.criterion
      construction.dimension construction.planning}
    (reached : ColdReached construction agent) :
    construction.Reached agent := by
  induction reached with
  | initial => exact .initial
  | @step prev _ observation result ih =>
    have stepped :
        construction.agentCallbacks.learn
          (construction.agentCallbacks.choose prev observation result).2 =
        (prev.actOrdered construction.order
          (Grid.percept construction.profile.taskMode observation result.reward
            result.events.done)).1 :=
      congrArg Prod.snd (Agent.callbacks_ordered construction.order prev observation result)
    rw [← stepped]
    exact .step ih observation result
  | environment _ family reward ih => exact .environment ih family reward
  | attempt _ family cycle steps achieved ih => exact .attempt ih family cycle steps achieved
  | censored _ ih => exact .censored ih
  | session _ ih => exact .session ih
  | cleared _ _ => exact .initial
  | @roundtrip state receiver bytes _ saved loaded restored _ =>
    have same := load_saved construction receiver state bytes saved
    rw [same] at restored
    cases Except.ok.inj restored
    exact state.reached

theorem agentInput_clear_resets_to_initial
    (state : Agent Grid.interface profile config criterion dimension planning) :
    state.input .clear = (Agent.initial Grid.interface profile config criterion dimension planning,
      false) ∧
      ExecutingUnlinked (state.input .clear).1.control :=
  ⟨rfl, executingUnlinked_initial⟩

theorem defaultConstruction_runPrefix_coldReached (admitted : DefaultConstruction) :
    ∀ (inputs : List (AgentInput admitted.construction.config admitted.construction.criterion
        admitted.construction.dimension))
      {agent : Agent Grid.interface admitted.construction.profile admitted.construction.config
        admitted.construction.criterion admitted.construction.dimension
        admitted.construction.planning},
      ColdReached admitted.construction agent →
        ColdReached admitted.construction (agent.runPrefix inputs).1
  | [], _, reached => reached
  | event :: rest, agent, reached => by
    cases event with
    | act observation result =>
      change ColdReached admitted.construction
        (((agent.act (Grid.percept admitted.construction.profile.taskMode observation result.reward
          result.events.done)).1).runPrefix rest).1
      rw [Agent.act_parts, ← admitted.default]
      exact defaultConstruction_runPrefix_coldReached admitted rest
        (.step reached observation result)
    | environment family reward =>
      exact defaultConstruction_runPrefix_coldReached admitted rest
        (.environment reached family reward)
    | attempt family cycle steps achieved =>
      exact defaultConstruction_runPrefix_coldReached admitted rest
        (.attempt reached family cycle steps achieved)
    | clear =>
      exact defaultConstruction_runPrefix_coldReached admitted rest (.cleared reached)
    | stop => exact reached

inductive DirectPolicyOp {wordActions : Word.Count} {criterion : Criterion} {dimension : Dimension}
    (features : SwiftTd.ActiveSet dimension) (reward : Binary32) (gain : RewardRate) :
    Controller (criterion.config .optionSkill) dimension wordActions.word.toNat →
    Controller (criterion.config .optionSkill) dimension wordActions.word.toNat → Prop where
  | persistentStep
      (c : Controller (criterion.config .optionSkill) dimension wordActions.word.toNat)
      (snapshot : PolicySnapshot wordActions) (drawn : PersistentDecision wordActions)
      (nextPot prevPot : Potential) :
      DirectPolicyOp features reward gain c
        (c.persistentStep features snapshot drawn
          (shapedCumulant (criterion.center reward 1 gain) criterion.rule.gamma nextPot prevPot) 1)
  | terminal
      (c : Controller (criterion.config .optionSkill) dimension wordActions.word.toNat)
      (stopping : Binary32) (prevPot : Potential) :
      DirectPolicyOp features reward gain c
        (c.terminal (terminalCumulant (criterion.center reward 1 gain) stopping prevPot))
  | backupStep
      (c : Controller (criterion.config .optionSkill) dimension wordActions.word.toNat)
      (snapshot : PolicySnapshot wordActions) (action : Action wordActions.word.toNat)
      (nextPot prevPot : Potential) :
      DirectPolicyOp features reward gain c
        (c.backupStep (count := wordActions) features snapshot action
          (shapedCumulant (criterion.center reward 1 gain) criterion.rule.gamma nextPot prevPot))
  | settleStop
      (c : Controller (criterion.config .optionSkill) dimension wordActions.word.toNat)
      (snapshot : PolicySnapshot wordActions) (nextPot prevPot : Potential) :
      DirectPolicyOp features reward gain c
        (c.stopStep (c.backupError (count := wordActions) snapshot
          (shapedCumulant (criterion.center reward 1 gain) criterion.rule.gamma nextPot prevPot)))
  | stopFollowing
      (c : Controller (criterion.config .optionSkill) dimension wordActions.word.toNat)
      (stopping : Binary32) (prevPot : Potential) :
      DirectPolicyOp features reward gain c
        (c.stopStep
          ((terminalCumulant (criterion.center reward 1 gain) stopping prevPot).sub c.vOld))

inductive DirectModelOp {criterion : Criterion} {dimension : Dimension}
    (features : SwiftTd.ActiveSet dimension) (reward : Binary32) :
    Model dimension criterion → Model dimension criterion → Prop where
  | step (m : Model dimension criterion) (age : ModelAge) :
      DirectModelOp features reward m (m.step features age reward)
  | terminal (m : Model dimension criterion) (value : ValueFunction criterion dimension) :
      DirectModelOp features reward m (m.terminal value features reward)
  | stop (m : Model dimension criterion) (value : ValueFunction criterion dimension) :
      DirectModelOp features reward m (m.stop value features reward)

def checkpointCounterexampleConstruction (seed : UInt64) : AgentConstruction :=
  AgentConstruction.standard seed ⟨.ranked, .discounted⟩ .none .learnThenAct

private theorem initial_weight_zero (dim : Dimension) (idx : FeatIdx dim) :
    ((NumericState.initial ⟨.demon, .discounted .g99⟩ dim).weights.get idx).value = .zero := by
  simp only [NumericState.initial, vec_get_eq, Vector.getElem_replicate]
  decide

private theorem initial_candidateOfWeight_none (dim : Dimension) (cfg : Features.Config)
    (unit : Fin cfg.units.count) :
    candidateOfWeight cfg (NumericState.initial ⟨.demon, .discounted .g99⟩ dim).weights unit =
      none := by
  unfold candidateOfWeight
  dsimp only
  have hNotPos :
      ¬ (0 < ((NumericState.initial ⟨.demon, .discounted .g99⟩ dim).weights.get
        (unitFeature dim cfg unit)).value.key) := by
    rw [initial_weight_zero dim (unitFeature dim cfg unit)]
    decide
  exact dite_eq_right hNotPos

private theorem initial_rankedCandidates_nil (dim : Dimension) (cfg : Features.Config) :
    rankedCandidates dim cfg
      (NumericState.initial ⟨.demon, .discounted .g99⟩ dim).weights = [] := by
  unfold rankedCandidates
  have hFilterNil :
      (List.finRange cfg.units.count).filterMap
        (candidateOfWeight cfg (NumericState.initial ⟨.demon, .discounted .g99⟩ dim).weights) =
        [] := by
    rw [List.filterMap_eq_nil_iff]
    intro unit _
    exact initial_candidateOfWeight_none dim cfg unit
  rw [hFilterNil]
  rfl

private theorem initial_rankAssignments_neutral (dim : Dimension) (cfg : Features.Config)
    (held : Vector (Assignment cfg) Acorn.FeatureConstants.skillCount)
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    (rankAssignments dim cfg (NumericState.initial ⟨.demon, .discounted .g99⟩ dim).weights
      held)[slot.val] = .neutral := by
  unfold rankAssignments
  rw [initial_rankedCandidates_nil dim cfg]
  simp only [Vector.getElem_ofFn, kept, entrants]
  have hRetain : Assignment.retain [] held[slot.val] = none := by
    cases held[slot.val] <;> simp [Assignment.retain]
  rw [hRetain, ite_self]
  rfl

def resumableProfile : FeatureProfile :=
  ⟨.final, .perStep, .declared, .learned⟩

def checkpointCorruptedAgentFor (cfg : Features.Config) (dim : Dimension) :
    Agent Grid.interface resumableProfile cfg .discounted dim .none :=
  let base := Handcrafted.Agent.initial Grid.interface resumableProfile cfg .discounted dim .none
  let slot0 : Fin Acorn.FeatureConstants.skillCount := ⟨0, by decide⟩
  let act : OptionActivation (resumableProfile.mode != .frozen) :=
    OptionActivation.stored ⟨1, by decide⟩ false
  let linkedSkill :=
    { base.control.runtime.lifecycle.consumers.skills.get slot0 with
      following := some ⟨⟨1, by decide⟩, true, false⟩ }
  let ctrl1 := (base.control.withSkill slot0 linkedSkill).withPhase (.option slot0 act)
  let opts := base.control.lifetime.options.set 0
    base.control.lifetime.options[0].start (by decide)
  let ctrl : TemporalControl Grid.interface resumableProfile cfg .discounted dim :=
    { ctrl1 with lifetime := { ctrl1.lifetime with options := opts } }
  ⟨ctrl,
    base.control.withSkill_aligned base.aligned slot0 linkedSkill rfl,
    ⟨Lifetime.options_start_valid base.control.lifetime.options slot0 base.episodes.1,
      fun h => by cases h⟩⟩

def checkpointCorruptedAgent (seed : UInt64) :
    Agent Grid.interface (checkpointCounterexampleConstruction seed).profile
      (checkpointCounterexampleConstruction seed).config
      (checkpointCounterexampleConstruction seed).criterion
      (checkpointCounterexampleConstruction seed).dimension
      (checkpointCounterexampleConstruction seed).planning :=
  checkpointCorruptedAgentFor (checkpointCounterexampleConstruction seed).config
    (checkpointCounterexampleConstruction seed).dimension

private theorem corruptedAgentFor_fields (cfg : Features.Config) (dim : Dimension) :
    let slot0 : Fin Acorn.FeatureConstants.skillCount := ⟨0, by decide⟩
    let act0 : OptionActivation (resumableProfile.mode != .frozen) :=
      OptionActivation.stored ⟨1, by decide⟩ false
    let ag := checkpointCorruptedAgentFor cfg dim
    ag.control.runtime.references.phase = .option slot0 act0 ∧
      (ag.control.runtime.lifecycle.consumers.skills.get slot0).interest = .learned .neutral ∧
      (ag.control.runtime.lifecycle.consumers.skills.get slot0).following =
        some ⟨⟨1, by decide⟩, true, false⟩ ∧
      ag.control.runtime.lifecycle.consumers.demons =
        DemonBank.initial dim Grid.interface.layout := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · simp [checkpointCorruptedAgentFor, TemporalControl.withPhase, TemporalControl.withSkill,
      Handcrafted.Agent.initial, TemporalControl.initial, Ensemble.initial,
      FeatureProfile.interests, resumableProfile, Skill.initial, vec_get_eq]
  · simp [checkpointCorruptedAgentFor, TemporalControl.withPhase, TemporalControl.withSkill,
      vec_get_eq]

private theorem refreshFree_keeps_neutral_slot (cfg : Features.Config) (dim : Dimension)
    (state : TemporalControl Grid.interface resumableProfile cfg .discounted dim)
    (slot : Fin Acorn.FeatureConstants.skillCount)
    (hDem : state.runtime.lifecycle.consumers.demons =
      DemonBank.initial dim Grid.interface.layout)
    (hInt : (state.runtime.lifecycle.consumers.skills.get slot).interest = .learned .neutral) :
    let ref := state.refreshFree none
    (ref.1.runtime.lifecycle.consumers.skills.get slot).policy =
        (state.runtime.lifecycle.consumers.skills.get slot).policy ∧
      ModelRefreshStep (state.runtime.lifecycle.consumers.skills.get slot).model
        (ref.1.runtime.lifecycle.consumers.skills.get slot).model ∧
      (ref.1.runtime.lifecycle.consumers.skills.get slot).following =
        (state.runtime.lifecycle.consumers.skills.get slot).following ∧
      (ref.1.runtime.lifecycle.consumers.skills.get slot).interest = .learned .neutral ∧
      ref.2 = none := by
  let fd : FreeDispatch Grid.interface.symbols Grid.interface.actions cfg .discounted dim
      Grid.interface.signals (EndingPayload (resumableProfile.mode != .frozen)) :=
    ⟨state.runtime.lifecycle, state.runtime.references.modelPredictions, none⟩
  have hTargetNeutral :
      (rankAssignments dim cfg fd.lifecycle.consumers.demons.rankingWeights
        (fd.lifecycle.consumers.skills.map (·.interest.held)))[slot.val] = .neutral := by
    have hRw : fd.lifecycle.consumers.demons.rankingWeights =
        (NumericState.initial ⟨.demon, .discounted .g99⟩ dim).weights := by
      change state.runtime.lifecycle.consumers.demons.rankingWeights = _
      rw [hDem]
      rfl
    rw [hRw]
    exact initial_rankAssignments_neutral dim cfg _ slot
  have hSameAssgn :
      fd.lifecycle.consumers.skills[slot.val].interest.sameAssignment
        (rankAssignments dim cfg fd.lifecycle.consumers.demons.rankingWeights
          (fd.lifecycle.consumers.skills.map (·.interest.held)))[slot.val] = true := by
    rw [hTargetNeutral]
    change (state.runtime.lifecycle.consumers.skills.get slot).interest.sameAssignment
      .neutral = true
    rw [hInt]
    rfl
  have hRefKeep := FreeDispatch.fold_retains (List.finRange Acorn.FeatureConstants.skillCount)
    _ fd slot hSameAssgn
  have hRefFol : fd.refreshRanked.lifecycle.consumers.skills[slot.val].following =
      fd.lifecycle.consumers.skills[slot.val].following := by
    have hFoldFol : ∀ (slots : List (Fin Acorn.FeatureConstants.skillCount))
        (targets : Vector (Assignment cfg) Acorn.FeatureConstants.skillCount)
        (cur : FreeDispatch Grid.interface.symbols Grid.interface.actions cfg .discounted dim
          Grid.interface.signals (EndingPayload (resumableProfile.mode != .frozen))),
        cur.lifecycle.consumers.skills[slot.val].interest.sameAssignment
          targets[slot.val] = true →
        (slots.foldl (fun s sl => s.install sl targets[sl.val])
          cur).lifecycle.consumers.skills[slot.val].following =
            cur.lifecycle.consumers.skills[slot.val].following := by
      intro slots targets
      induction slots with
      | nil => intro cur _; rfl
      | cons sl rest ih =>
        intro cur hKeep
        simp only [List.foldl_cons]
        by_cases hEq : slot = sl
        · subst hEq
          have hIns := cur.install_same slot targets[slot.val] hKeep
          have hNext := ih (cur.install slot targets[slot.val]) (by
            rw [hIns.1]; exact Assignment.same_refl _)
          rw [hNext, hIns.1]
        · have hOth := cur.install_other sl slot targets[sl.val] hEq
          have hNext := ih (cur.install sl targets[sl.val]) (by rw [hOth.1]; exact hKeep)
          rw [hNext, hOth.1]
    exact hFoldFol _ _ fd hSameAssgn
  have hRefClosing : fd.refreshRanked.closing = none := by
    have hFoldNone : ∀ (slots : List (Fin Acorn.FeatureConstants.skillCount))
        (targets : Vector (Assignment cfg) Acorn.FeatureConstants.skillCount)
        (cur : FreeDispatch Grid.interface.symbols Grid.interface.actions cfg .discounted dim
          Grid.interface.signals (EndingPayload (resumableProfile.mode != .frozen))),
        cur.closing = none →
        (slots.foldl (fun s sl => s.install sl targets[sl.val]) cur).closing = none := by
      intro slots targets
      induction slots with
      | nil => intro cur h; exact h
      | cons sl rest ih =>
        intro cur h
        simp only [List.foldl_cons]
        apply ih
        unfold FreeDispatch.install
        dsimp only
        split <;> simp [h]
    exact hFoldNone _ _ fd rfl
  have hRank : resumableProfile.ranksSubtasks = true := rfl
  have hRefLc : (state.refreshFree none).1.runtime.lifecycle = (fd.refreshModels true).lifecycle :=
    state.refreshFree_assigns hRank none
  have hRefCl : (state.refreshFree none).2 = (fd.refreshModels true).closing := by
    unfold TemporalControl.refreshFree
    dsimp only
    rw [hRank]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [vec_get_eq, hRefLc, FreeDispatch.refreshModels_assign,
      FreeDispatch.rerankModels_skill]
    exact hRefKeep.1
  · simp only [vec_get_eq, hRefLc, FreeDispatch.refreshModels_assign,
      FreeDispatch.rerankModels_skill]
    exact ⟨_, Or.inl hRefKeep.2.1, Or.inr ⟨_, _, rfl⟩⟩
  · simp only [vec_get_eq, hRefLc, FreeDispatch.refreshModels_assign,
      FreeDispatch.rerankModels_skill]
    exact hRefFol
  · simp only [vec_get_eq, hRefLc, FreeDispatch.refreshModels_assign,
      FreeDispatch.rerankModels_skill]
    exact (fd.refresh_targets slot).trans (by rw [hTargetNeutral])
  · rw [hRefCl, FreeDispatch.refreshModels_assign]
    exact hRefClosing

private theorem corrupted_state_double_update (cfg : Features.Config) (dim : Dimension)
    (agent : Agent Grid.interface resumableProfile cfg .discounted dim .none)
    (hAgPhase : agent.control.runtime.references.phase =
      .option ⟨0, by decide⟩ (OptionActivation.stored ⟨1, by decide⟩ false))
    (hAgInt : (agent.control.runtime.lifecycle.consumers.skills.get ⟨0, by decide⟩).interest =
      .learned .neutral)
    (hAgFol : (agent.control.runtime.lifecycle.consumers.skills.get ⟨0, by decide⟩).following =
      some ⟨⟨1, by decide⟩, true, false⟩)
    (hAgDemons : agent.control.runtime.lifecycle.consumers.demons =
      DemonBank.initial dim Grid.interface.layout)
    (percept : Percept Grid.interface) (hAchieved : percept.frame.achieved = true) :
    let slot0 : Fin Acorn.FeatureConstants.skillCount := ⟨0, by decide⟩
    let features := (agent.advanceClock.frame percept.frame).active
    let beforeSkill := agent.control.runtime.lifecycle.consumers.skills.get slot0
    let learnedCtrl := (agent.choose .learnThenAct percept).learned.control
    let learnedSkill := learnedCtrl.runtime.lifecycle.consumers.skills.get slot0
    (∃ p1 p2,
      DirectPolicyOp features percept.reward agent.control.average.rate beforeSkill.policy p1 ∧
      DirectPolicyOp features percept.reward agent.control.average.rate p1 p2 ∧
      SameControllerWeights learnedSkill.policy p2) ∧
    (∃ m1 m2 m3,
      DirectModelOp features percept.reward beforeSkill.model m1 ∧
      ModelRefreshStep m1 m2 ∧
      DirectModelOp features percept.reward m2 m3 ∧
      SameModelWeights learnedSkill.model m3) := by
  let slot0 : Fin Acorn.FeatureConstants.skillCount := ⟨0, by decide⟩
  let act0 : OptionActivation (resumableProfile.mode != .frozen) :=
    OptionActivation.stored ⟨1, by decide⟩ false
  let f0 : Following := ⟨⟨1, by decide⟩, true, false⟩
  let features := (agent.advanceClock.frame percept.frame).active
  obtain ⟨hSel, hOrd, hPerc, hFeat, _, hOwed⟩ :=
    agent.choose_selected .learnThenAct (by decide) percept
  let prep := agent.advanceClock.control.prepareSelection
    (modelOperations .discounted dim) features percept.reward
  have hPrepPhase : prep.runtime.references.phase = .option slot0 act0 := hAgPhase
  have hPrepDemons : prep.runtime.lifecycle.consumers.demons =
      DemonBank.initial dim Grid.interface.layout := hAgDemons
  have hServeNone : prep.serve features = none := by
    unfold TemporalControl.serve
    rw [hPrepPhase]
  let free := prep.withPhase .idle
  let skill0 := free.runtime.lifecycle.consumers.skills.get slot0
  have hSkill0Eq : skill0 = agent.control.runtime.lifecycle.consumers.skills.get slot0 := rfl
  have hSkill0Int : skill0.interest = .learned .neutral := hSkill0Eq ▸ hAgInt
  have hSkill0Fol : skill0.following = some f0 := hSkill0Eq ▸ hAgFol
  have hPot0 : skill0.interest.potential features percept.frame.declared = some false := by
    rw [hSkill0Int]
    simp [Interest.potential_def, Assignment.potential_def, Assignment.feature]
  let metaPol := free.runtime.lifecycle.consumers.metaController.snapshot
    (count := metaCount) features free.metaRate
  let est := comparisonValue .discounted metaPol
  have hDecide : skill0.decideOption act0 features false true est free.skillRate =
      .ending .goal :=
    Skill.goal_ends skill0 act0 features false est free.skillRate
  let closing : Closing Grid.interface.actions cfg .discounted dim Grid.interface.layout
      (EndingPayload (resumableProfile.mode != .frozen)) :=
    ⟨slot0, ⟨act0, false, .goal⟩, none⟩
  let closed := free.closeOption (modelOperations .discounted dim) features closing
    percept.reward est
  have hSelBound :
      closed.1.atBoundary (modelOperations .discounted dim) (planningBoundary .none) features
        percept.frame.declared percept.reward true none (some closed.2) =
      some ((agent.choose .learnThenAct percept).control,
        (agent.choose .learnThenAct percept).decision) := by
    have hSel' : agent.advanceClock.control.selectWithOperations
        (modelOperations .discounted dim) (planningBoundary .none) features
        percept.frame.declared percept.reward true =
        some ((agent.choose .learnThenAct percept).control,
          (agent.choose .learnThenAct percept).decision) := by
      simpa [TemporalControl.select, firstPlanning, hAchieved] using hSel
    unfold TemporalControl.selectWithOperations at hSel'
    dsimp only at hSel'
    have hServeNone' : (agent.advanceClock.control.prepareSelection
        (modelOperations .discounted dim) features percept.reward).serve features = none :=
      hServeNone
    rw [hServeNone'] at hSel'
    dsimp only at hSel'
    have hUseHier : (!resumableProfile.usesHierarchy) = false := rfl
    rw [hUseHier] at hSel'
    simp only [Bool.false_eq_true, ↓reduceIte] at hSel'
    have hPhase' : (agent.advanceClock.control.prepareSelection
        (modelOperations .discounted dim) features percept.reward).runtime.references.phase =
        .option slot0 act0 := hPrepPhase
    rw [hPhase'] at hSel'
    dsimp only at hSel'
    have hPotFree : (free.runtime.lifecycle.consumers.skills.get slot0).interest.potential
        features percept.frame.declared = some false := hPot0
    rw [hPotFree] at hSel'
    simp only [bind, Option.bind] at hSel'
    have hDecFree : (free.runtime.lifecycle.consumers.skills.get slot0).decideOption act0
        features false true est free.skillRate = .ending .goal := hDecide
    rw [hDecFree] at hSel'
    exact hSel'
  have hClosedSkill0 :
      closed.1.runtime.lifecycle.consumers.skills.get slot0 =
        skill0.endTemporal (modelOperations .discounted dim) free.valueFunction features
          closing.activation percept.reward est free.average.rate := by
    simp [closed, TemporalControl.closeOption_eq, closing, TemporalControl.withSkill,
      vec_get_eq, skill0]
  have hClosedPol :
      (closed.1.runtime.lifecycle.consumers.skills.get slot0).policy =
        skill0.policy.terminal (terminalCumulant (Criterion.discounted.center percept.reward 1
          agent.control.average.rate) (skill0.interest.stoppingValue est false) false) := by
    rw [hClosedSkill0, Skill.endTemporal_def, Skill.terminateOption_def]
    simp only [closing, act0, OptionActivation.learning, OptionActivation.stored_previous]
    rfl
  have hClosedMod :
      (closed.1.runtime.lifecycle.consumers.skills.get slot0).model =
        skill0.model.terminal free.valueFunction features percept.reward := by
    rw [hClosedSkill0, Skill.endTemporal_def, Skill.terminateOption_def]
    simp only [closing, act0, OptionActivation.learning]
    rfl
  have hClosedFol :
      (closed.1.runtime.lifecycle.consumers.skills.get slot0).following = some f0 := by
    rw [hClosedSkill0, Skill.endTemporal_def, Skill.terminateOption_def]
    simp only [closing, act0, OptionActivation.learning]
    exact hSkill0Fol
  have hClosedInt :
      (closed.1.runtime.lifecycle.consumers.skills.get slot0).interest = .learned .neutral := by
    rw [hClosedSkill0, Skill.endTemporal_interest]
    exact hSkill0Int
  have hDemonsInit : closed.1.runtime.lifecycle.consumers.demons =
      DemonBank.initial dim Grid.interface.layout := by
    have hK := free.closeOption_keeps free ⟨rfl, rfl⟩
      (modelOperations .discounted dim) features closing percept.reward est
    exact hK.2.trans hPrepDemons
  let ref := closed.1.refreshFree none
  obtain ⟨hRefPol, hRefModStep, hRefFolEq, hRefInt', hRef2None⟩ :=
    refreshFree_keeps_neutral_slot cfg dim closed.1 slot0 hDemonsInit hClosedInt
  have hRefFol' : (ref.1.runtime.lifecycle.consumers.skills.get slot0).following = some f0 :=
    hRefFolEq.trans hClosedFol
  unfold TemporalControl.atBoundary at hSelBound
  dsimp only at hSelBound
  have hRef2' : (closed.1.refreshFree none).2 = none := hRef2None
  rw [hRef2'] at hSelBound
  dsimp only at hSelBound
  let drawn := (ref.1.planFree (planningBoundary .none) features).drawMeta features
  let learnedMeta := drawn.1.learnMeta features drawn.2
  have hLmSkills : learnedMeta.runtime.lifecycle.consumers.skills =
      ref.1.runtime.lifecycle.consumers.skills := by
    change (drawn.1.learnMeta features drawn.2).runtime.lifecycle.consumers.skills = _
    rw [TemporalControl.learnMeta_eq]
    rfl
  have hLmAvg : learnedMeta.average = agent.control.average := by
    change (drawn.1.learnMeta features drawn.2).average = _
    rw [TemporalControl.learnMeta_eq]
    rfl
  have hLearnCtrl :
      (agent.choose .learnThenAct percept).learned.control =
        ((agent.choose .learnThenAct percept).control.followOptions
          (modelOperations .discounted dim) features percept.frame.declared percept.reward
          true (agent.choose .learnThenAct percept).decision
          |>.closeSpan ((agent.choose .learnThenAct percept).control.takeoverValue features
            percept.frame.declared true (agent.choose .learnThenAct percept).decision)).finish
          features percept.frame percept.reward
          (agent.choose .learnThenAct percept).decision := by
    simp only [Chosen.learned, hOrd, hPerc, hFeat, hAchieved, TemporalControl.deferred,
      TemporalControl.learn]
    rfl
  have hCloseFinishSkills :
      ∀ (s : TemporalControl Grid.interface resumableProfile cfg .discounted dim)
        (cont : Option Binary32) (dec : TemporalDecision Grid.interface.actions),
        ((s.closeSpan cont).finish features percept.frame percept.reward
          dec).runtime.lifecycle.consumers.skills = s.runtime.lifecycle.consumers.skills := by
    intro s cont dec
    rw [TemporalControl.finish_skills]
    cases cont with
    | none => rfl
    | some v => rw [TemporalControl.closeSpan_eq]; rfl
  change drawn.1.dispatchMeta (modelOperations .discounted dim) features percept.frame.declared
      percept.reward true drawn.2 (some closed.2) =
    some ((agent.choose .learnThenAct percept).control,
      (agent.choose .learnThenAct percept).decision) at hSelBound
  rw [TemporalControl.dispatchMeta_eq] at hSelBound
  dsimp only at hSelBound
  let refSkill0 := ref.1.runtime.lifecycle.consumers.skills.get slot0
  have hOp1Pol : DirectPolicyOp features percept.reward agent.control.average.rate
      (agent.control.runtime.lifecycle.consumers.skills.get slot0).policy refSkill0.policy := by
    change DirectPolicyOp features percept.reward agent.control.average.rate
      (agent.control.runtime.lifecycle.consumers.skills.get slot0).policy
      (ref.1.runtime.lifecycle.consumers.skills.get slot0).policy
    rw [hRefPol, hClosedPol, ← hSkill0Eq]
    exact DirectPolicyOp.terminal skill0.policy _ false
  have hOp1Mod : DirectModelOp features percept.reward
      (agent.control.runtime.lifecycle.consumers.skills.get slot0).model
      (closed.1.runtime.lifecycle.consumers.skills.get slot0).model := by
    rw [hClosedMod, ← hSkill0Eq]
    exact DirectModelOp.terminal skill0.model free.valueFunction
  have hPotRef : refSkill0.interest.potential features percept.frame.declared = some false := by
    change (ref.1.runtime.lifecycle.consumers.skills.get slot0).interest.potential features
      percept.frame.declared = some false
    rw [hRefInt']
    simp [Interest.potential_def, Assignment.potential_def, Assignment.feature]
  cases hMetaAct : skillOfMeta drawn.2.action with
  | none =>
    simp only [hMetaAct, pure, Option.some.injEq] at hSelBound
    have hChCtrl : (agent.choose .learnThenAct percept).control =
        (learnedMeta.choosePrimitive features drawn.2.snapshot.values (some drawn.2)
          (some closed.2)).1 := (congrArg Prod.fst hSelBound).symm
    have hChActive : (agent.choose .learnThenAct percept).control.activeSlot = none := by
      rw [hChCtrl]
      exact (learnedMeta.primitive_episodes features drawn.2.snapshot.values (some drawn.2)
        (some closed.2)).2.1
    have hChSkills :
        (agent.choose .learnThenAct percept).control.runtime.lifecycle.consumers.skills =
          ref.1.runtime.lifecycle.consumers.skills := by
      rw [hChCtrl]
      exact hLmSkills
    have hChAvg :
        (agent.choose .learnThenAct percept).control.average = agent.control.average := by
      rw [hChCtrl]
      exact hLmAvg
    have hFollow0 :
        ((agent.choose .learnThenAct percept).learned.control.runtime.lifecycle.consumers.skills
          |>.get slot0) =
        refSkill0.followTemporal (modelOperations .discounted dim)
          (agent.choose .learnThenAct percept).control.valueFunction features false true
          ((agent.choose .learnThenAct percept).control.stoppingEstimate
            (agent.choose .learnThenAct percept).decision)
          (agent.choose .learnThenAct percept).control.skillRate
          (agent.choose .learnThenAct percept).decision.action
          (agent.choose .learnThenAct percept).decision.probabilities percept.reward
          agent.control.average.rate := by
      rw [hLearnCtrl, hCloseFinishSkills, TemporalControl.followOptions_eq]
      have hCond :
          (resumableProfile.usesHierarchy && resumableProfile.mode != .frozen) = true := rfl
      simp only [hCond, ↓reduceIte, vec_get_eq, Vector.getElem_mapFinIdx, hChActive, hChAvg]
      have hNe : (none == some slot0) = false := rfl
      rw [hNe, followSlot_def]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hSkillAt :
          (agent.choose .learnThenAct percept).control.runtime.lifecycle.consumers.skills[0] =
            refSkill0 := by
        rw [hChSkills]; rfl
      rw [hSkillAt, hPotRef]
    have hEndF0 :
        refSkill0.decideOption f0.activation features false true
          ((agent.choose .learnThenAct percept).control.stoppingEstimate
            (agent.choose .learnThenAct percept).decision)
          (agent.choose .learnThenAct percept).control.skillRate = .ending .goal :=
      Skill.goal_ends refSkill0 f0.activation features false _ _
    have hStopW := skill_followTemporal_ending_no_second_weight_update refSkill0
      (agent.choose .learnThenAct percept).control.valueFunction features false true
      ((agent.choose .learnThenAct percept).control.stoppingEstimate
        (agent.choose .learnThenAct percept).decision)
      (agent.choose .learnThenAct percept).control.skillRate
      (agent.choose .learnThenAct percept).decision.action
      (agent.choose .learnThenAct percept).decision.probabilities percept.reward
      agent.control.average.rate f0 .goal hRefFol' hEndF0
    let stopped := refSkill0.stopFollowing (modelOperations .discounted dim)
      (agent.choose .learnThenAct percept).control.valueFunction features f0 false
      ((agent.choose .learnThenAct percept).control.stoppingEstimate
        (agent.choose .learnThenAct percept).decision) percept.reward agent.control.average.rate
    refine ⟨⟨refSkill0.policy, stopped.policy, hOp1Pol, ?_, ?_⟩,
      ⟨(closed.1.runtime.lifecycle.consumers.skills.get slot0).model, refSkill0.model,
        stopped.model, hOp1Mod, hRefModStep, ?_, ?_⟩⟩
    · simp only [stopped, Skill.stopFollowing_def]
      exact DirectPolicyOp.stopFollowing refSkill0.policy _ false
    · rw [hFollow0]; exact hStopW.1
    · simp only [stopped, Skill.stopFollowing_def, f0, ↓reduceIte]
      exact DirectModelOp.stop refSkill0.model _
    · rw [hFollow0]; exact hStopW.2
  | some startSlot =>
    simp only [hMetaAct] at hSelBound
    cases hPotStart :
        ((drawn.1.learnMeta features drawn.2).runtime.lifecycle.consumers.skills.get
          startSlot).interest.potential features percept.frame.declared with
    | none => simp [hPotStart, bind, Option.bind] at hSelBound
    | some potStart =>
      simp only [hPotStart, bind, Option.bind, pure, Option.some.injEq] at hSelBound
      have hChCtrl : (agent.choose .learnThenAct percept).control =
          ((learnedMeta.withSkill startSlot
            (((learnedMeta.runtime.lifecycle.consumers.skills.get startSlot).settleTemporal
              (modelOperations .discounted dim) learnedMeta.valueFunction features potStart true
              (comparisonValue .discounted drawn.2.snapshot) learnedMeta.skillRate
              percept.reward learnedMeta.average.rate true).beginTemporal
              (modelOperations .discounted dim) features potStart true
              learnedMeta.skillRate).1).stepOption
            (modelOperations .discounted dim) startSlot _ _ percept.reward
            drawn.2.snapshot.values (some drawn.2) true (some closed.2)).1 :=
        (congrArg Prod.fst hSelBound).symm
      have hChActive :
          (agent.choose .learnThenAct percept).control.activeSlot = some startSlot := by
        rw [hChCtrl]
        exact (TemporalControl.option_episodes ..).2.1
      have hChAvg :
          (agent.choose .learnThenAct percept).control.average = agent.control.average := by
        rw [hChCtrl, TemporalControl.stepOption_eq]
        exact hLmAvg
      by_cases hSameSlot : startSlot = slot0
      · subst hSameSlot
        have hStartSkill :
            learnedMeta.runtime.lifecycle.consumers.skills.get slot0 = refSkill0 := by
          simp [vec_get_eq, hLmSkills, refSkill0]
        have hPotFalse : potStart = false := by
          rw [hStartSkill, hPotRef] at hPotStart
          exact Option.some.inj hPotStart.symm
        subst hPotFalse
        let settled := refSkill0.settleTemporal (modelOperations .discounted dim)
          learnedMeta.valueFunction features false true
          (comparisonValue .discounted drawn.2.snapshot) learnedMeta.skillRate percept.reward
          agent.control.average.rate true
        have hSettledEq :
            settled = refSkill0.stopFollowing (modelOperations .discounted dim)
              learnedMeta.valueFunction features f0 false
              (comparisonValue .discounted drawn.2.snapshot) percept.reward
              agent.control.average.rate := by
          simp only [settled, Skill.settleTemporal_def, ↓reduceIte, Skill.settleFollowing_def]
          rw [show refSkill0.following = some f0 from hRefFol']
          dsimp only
          rw [Skill.goal_ends]
        have hLearnedSlot0 :
            ((agent.choose .learnThenAct percept).learned.control.runtime.lifecycle.consumers.skills
              |>.get slot0) =
            { ((agent.choose .learnThenAct percept).control.runtime.lifecycle.consumers.skills.get
                slot0) with following := none } := by
          rw [hLearnCtrl, hCloseFinishSkills, TemporalControl.followOptions_eq]
          have hCond :
              (resumableProfile.usesHierarchy && resumableProfile.mode != .frozen) = true := rfl
          simp only [hCond, ↓reduceIte, vec_get_eq, Vector.getElem_mapFinIdx, hChActive,
            beq_self_eq_true]
          rw [followSlot_executing_clears_only]
        have hStepSlot0 :
            ((agent.choose .learnThenAct percept).control.runtime.lifecycle.consumers.skills.get
              slot0) =
            let begun := settled.beginTemporal (modelOperations .discounted dim) features
              false true learnedMeta.skillRate
            (begun.1.stepTemporal (modelOperations .discounted dim) begun.2.1 begun.2.2
              percept.reward agent.control.average.rate
              learnedMeta.runtime.references.rng).1 := by
          rw [hChCtrl, TemporalControl.stepOption_eq]
          simp only [TemporalControl.withPhase, TemporalControl.withSkill, vec_get_eq,
            Vector.getElem_set_self, hLmAvg]
          rfl
        have hBegunW := skill_begin_then_stepTemporal_preserves_weights settled features false true
          learnedMeta.skillRate percept.reward agent.control.average.rate
          learnedMeta.runtime.references.rng
        refine ⟨⟨refSkill0.policy, settled.policy, hOp1Pol, ?_, ?_⟩,
          ⟨(closed.1.runtime.lifecycle.consumers.skills.get slot0).model, refSkill0.model,
            settled.model, hOp1Mod, hRefModStep, ?_, ?_⟩⟩
        · rw [hSettledEq, Skill.stopFollowing_def]
          exact DirectPolicyOp.stopFollowing refSkill0.policy _ false
        · rw [hLearnedSlot0, hStepSlot0]; exact hBegunW.1
        · rw [hSettledEq, Skill.stopFollowing_def]
          exact DirectModelOp.stop refSkill0.model _
        · rw [hLearnedSlot0, hStepSlot0]; exact hBegunW.2
      · have hNeVal : startSlot.val ≠ slot0.val := fun h => hSameSlot (Fin.ext h)
        have hChSkill0 :
            (agent.choose .learnThenAct percept).control.runtime.lifecycle.consumers.skills.get
              slot0 = refSkill0 := by
          rw [hChCtrl, TemporalControl.stepOption_eq]
          simp only [TemporalControl.withPhase, TemporalControl.withSkill, vec_get_eq,
            Vector.getElem_set_ne startSlot.isLt slot0.isLt hNeVal, hLmSkills, refSkill0]
        have hNeOpt : (some startSlot == some slot0) = false :=
          Bool.eq_false_iff.mpr fun h => hSameSlot (Option.some.inj (beq_iff_eq.mp h))
        have hFollow0 :
            ((agent.choose .learnThenAct percept).learned.control.runtime.lifecycle.consumers.skills
              |>.get slot0) =
            refSkill0.followTemporal (modelOperations .discounted dim)
              (agent.choose .learnThenAct percept).control.valueFunction features false true
              ((agent.choose .learnThenAct percept).control.stoppingEstimate
                (agent.choose .learnThenAct percept).decision)
              (agent.choose .learnThenAct percept).control.skillRate
              (agent.choose .learnThenAct percept).decision.action
              (agent.choose .learnThenAct percept).decision.probabilities percept.reward
              agent.control.average.rate := by
          rw [hLearnCtrl, hCloseFinishSkills, TemporalControl.followOptions_eq]
          have hCond :
              (resumableProfile.usesHierarchy && resumableProfile.mode != .frozen) = true := rfl
          simp only [hCond, ↓reduceIte, vec_get_eq, Vector.getElem_mapFinIdx, hChActive, hChAvg,
            hNeOpt]
          rw [followSlot_def]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hSkillAt :
              (agent.choose .learnThenAct percept).control.runtime.lifecycle.consumers.skills[0] =
                refSkill0 := hChSkill0
          rw [hSkillAt, hPotRef]
        have hEndF0 :
            refSkill0.decideOption f0.activation features false true
              ((agent.choose .learnThenAct percept).control.stoppingEstimate
                (agent.choose .learnThenAct percept).decision)
              (agent.choose .learnThenAct percept).control.skillRate = .ending .goal :=
          Skill.goal_ends refSkill0 f0.activation features false _ _
        have hStopW := skill_followTemporal_ending_no_second_weight_update refSkill0
          (agent.choose .learnThenAct percept).control.valueFunction features false true
          ((agent.choose .learnThenAct percept).control.stoppingEstimate
            (agent.choose .learnThenAct percept).decision)
          (agent.choose .learnThenAct percept).control.skillRate
          (agent.choose .learnThenAct percept).decision.action
          (agent.choose .learnThenAct percept).decision.probabilities percept.reward
          agent.control.average.rate f0 .goal hRefFol' hEndF0
        let stopped := refSkill0.stopFollowing (modelOperations .discounted dim)
          (agent.choose .learnThenAct percept).control.valueFunction features f0 false
          ((agent.choose .learnThenAct percept).control.stoppingEstimate
            (agent.choose .learnThenAct percept).decision) percept.reward agent.control.average.rate
        refine ⟨⟨refSkill0.policy, stopped.policy, hOp1Pol, ?_, ?_⟩,
          ⟨(closed.1.runtime.lifecycle.consumers.skills.get slot0).model, refSkill0.model,
            stopped.model, hOp1Mod, hRefModStep, ?_, ?_⟩⟩
        · simp only [stopped, Skill.stopFollowing_def]
          exact DirectPolicyOp.stopFollowing refSkill0.policy _ false
        · rw [hFollow0]; exact hStopW.1
        · simp only [stopped, Skill.stopFollowing_def, f0, ↓reduceIte]
          exact DirectModelOp.stop refSkill0.model _
        · rw [hFollow0]; exact hStopW.2

theorem checkpoint_admitted_double_update_for (cfg : Features.Config) (dim : Dimension) :
    let c : AgentConstruction :=
      ⟨resumableProfile, .discounted, .none, .learnThenAct, cfg, dim⟩
    let agent := checkpointCorruptedAgentFor cfg dim
    let bytes := Checkpoint.encode (Checkpoint.imagePayload c ⟨agent.image⟩)
    Checkpoint.loadCandidate c bytes = .ok ⟨agent.image⟩ ∧
      c.Reached agent ∧
      ¬ ExecutingUnlinked agent.control ∧
      ∀ (percept : Percept Grid.interface), percept.frame.achieved = true →
        let slot0 : Fin Acorn.FeatureConstants.skillCount := ⟨0, by decide⟩
        let features := (agent.advanceClock.frame percept.frame).active
        let beforeSkill := agent.control.runtime.lifecycle.consumers.skills.get slot0
        let learnedCtrl := (agent.choose .learnThenAct percept).learned.control
        let learnedSkill := learnedCtrl.runtime.lifecycle.consumers.skills.get slot0
        (∃ p1 p2,
          DirectPolicyOp features percept.reward agent.control.average.rate beforeSkill.policy p1 ∧
          DirectPolicyOp features percept.reward agent.control.average.rate p1 p2 ∧
          SameControllerWeights learnedSkill.policy p2) ∧
        (∃ m1 m2 m3,
          DirectModelOp features percept.reward beforeSkill.model m1 ∧
          ModelRefreshStep m1 m2 ∧
          DirectModelOp features percept.reward m2 m3 ∧
          SameModelWeights learnedSkill.model m3) := by
  intro c agent bytes
  have hSupp : c.profile.checkpointSupported = true := rfl
  obtain ⟨hAgPhase, hAgInt, hAgFol, hAgDemons⟩ := corruptedAgentFor_fields cfg dim
  refine ⟨candidate_roundtrip c ⟨agent.image⟩ hSupp,
    loader_reaches c agent hSupp, ?_,
    fun percept hAchieved =>
      corrupted_state_double_update cfg dim agent hAgPhase hAgInt hAgFol hAgDemons
        percept hAchieved⟩
  intro unlinked
  have hAct : agent.control.activeSlot = some ⟨0, by decide⟩ := by
    unfold TemporalControl.activeSlot
    rw [hAgPhase]
    rfl
  have hSlot := unlinked.1 ⟨0, by decide⟩ hAct
  rw [hAgFol] at hSlot
  cases hSlot

theorem checkpoint_admitted_double_update_counterexample (seed : UInt64) :
    let c := checkpointCounterexampleConstruction seed
    let agent := checkpointCorruptedAgent seed
    let bytes := Checkpoint.encode (Checkpoint.imagePayload c ⟨agent.image⟩)
    Checkpoint.loadCandidate c bytes = .ok ⟨agent.image⟩ ∧
      c.Reached agent ∧
      ¬ ExecutingUnlinked agent.control ∧
      ∀ (percept : Percept Grid.interface), percept.frame.achieved = true →
        let slot0 : Fin Acorn.FeatureConstants.skillCount := ⟨0, by decide⟩
        let features := (agent.advanceClock.frame percept.frame).active
        let beforeSkill := agent.control.runtime.lifecycle.consumers.skills.get slot0
        let learnedCtrl := (agent.choose .learnThenAct percept).learned.control
        let learnedSkill := learnedCtrl.runtime.lifecycle.consumers.skills.get slot0
        (∃ p1 p2,
          DirectPolicyOp features percept.reward agent.control.average.rate beforeSkill.policy p1 ∧
          DirectPolicyOp features percept.reward agent.control.average.rate p1 p2 ∧
          SameControllerWeights learnedSkill.policy p2) ∧
        (∃ m1 m2 m3,
          DirectModelOp features percept.reward beforeSkill.model m1 ∧
          ModelRefreshStep m1 m2 ∧
          DirectModelOp features percept.reward m2 m3 ∧
          SameModelWeights learnedSkill.model m3) :=
  checkpoint_admitted_double_update_for (checkpointCounterexampleConstruction seed).config
    (checkpointCounterexampleConstruction seed).dimension

end UnlinkedAndCounterexample

section ExecutedContract

variable {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
  {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}

inductive ExecutedSite (layoutLen : Nat) where
  | control
  | demon (slot : Fin layoutLen)
  | metaController
  | skillPolicy (slot : Fin Acorn.FeatureConstants.skillCount)
  | skillModel (slot : Fin Acorn.FeatureConstants.skillCount)
  deriving DecidableEq

inductive DirectMetaOp {criterion : Criterion} {dimension : Dimension}
    (features : SwiftTd.ActiveSet dimension) (gap : CreditGap) (reward : Binary32)
    (gain : RewardRate) :
    Controller (criterion.config .control) dimension metaCount.word.toNat →
    Controller (criterion.config .control) dimension metaCount.word.toNat → Prop where
  | policyStep (c : Controller (criterion.config .control) dimension metaCount.word.toNat)
      (decision : PolicyDecision metaCount) :
      DirectMetaOp features gap reward gain c
        (c.policyStep features decision
          (criterion.center (gap.accumulate reward criterion.rule.gamma).close.1
            (gap.accumulate reward criterion.rule.gamma).close.2 gain)
          (gap.accumulate reward criterion.rule.gamma).close.2)
  | closeStep (c : Controller (criterion.config .control) dimension metaCount.word.toNat)
      (continuation : Binary32) :
      DirectMetaOp features gap reward gain c
        (c.closeStep
          (criterion.center (gap.accumulate reward criterion.rule.gamma).close.1
            (gap.accumulate reward criterion.rule.gamma).close.2 gain)
          continuation
          (gap.accumulate reward criterion.rule.gamma).close.2)

def MetaPlanStep {wordActions : Word.Count} {fConfig : Features.Config} {criterion : Criterion}
    {dimension : Dimension} {discounts : List Discount}
    (features query : SwiftTd.ActiveSet dimension) (gain : RewardRate)
    (cBefore cAfter : Controller (criterion.config .control) dimension metaCount.word.toNat) :
    Prop :=
  ∃ (skills : Vector (Skill wordActions fConfig criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (rate : SwiftTd.ExploreRate),
    let c1 := planOneSlot skills features gain rate ⟨0, by decide⟩ cBefore
    let c2 := planOneSlot skills features gain rate ⟨1, by decide⟩ c1
    let c3 := planOneSlot skills features gain rate ⟨2, by decide⟩ c2
    let c4 := planOneSlot skills query gain rate ⟨0, by decide⟩ c3
    let c5 := planOneSlot skills query gain rate ⟨1, by decide⟩ c4
    cAfter = planOneSlot skills query gain rate ⟨2, by decide⟩ c5

private theorem planOneSlot_preserves_transient_beta {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {dimension : Dimension}
    {discounts : List Discount}
    (skills : Vector (Skill wordActions fConfig criterion dimension discounts)
      Acorn.FeatureConstants.skillCount)
    (query : SwiftTd.ActiveSet dimension) (gain : RewardRate) (rate : SwiftTd.ExploreRate)
    (slot : Fin Acorn.FeatureConstants.skillCount)
    (c : Controller (criterion.config .control) dimension metaCount.word.toNat) :
    SameControllerTransientBeta (planOneSlot skills query gain rate slot c) c :=
  controller_plan_preserves_transient_beta c (metaOfSkill slot) query _

theorem metaPlanStep_preserves_transient_beta {wordActions : Word.Count}
    {fConfig : Features.Config} {criterion : Criterion} {dimension : Dimension}
    {discounts : List Discount} {features query : SwiftTd.ActiveSet dimension} {gain : RewardRate}
    {cBefore cAfter : Controller (criterion.config .control) dimension metaCount.word.toNat}
    (h : MetaPlanStep (wordActions := wordActions) (fConfig := fConfig) (discounts := discounts)
      features query gain cBefore cAfter) :
    SameControllerTransientBeta cAfter cBefore := by
  obtain ⟨skills, rate, rfl⟩ := h
  let c1 := planOneSlot skills features gain rate ⟨0, by decide⟩ cBefore
  let c2 := planOneSlot skills features gain rate ⟨1, by decide⟩ c1
  let c3 := planOneSlot skills features gain rate ⟨2, by decide⟩ c2
  let c4 := planOneSlot skills query gain rate ⟨0, by decide⟩ c3
  let c5 := planOneSlot skills query gain rate ⟨1, by decide⟩ c4
  have h1 := planOneSlot_preserves_transient_beta skills features gain rate ⟨0, by decide⟩ cBefore
  have h2 := planOneSlot_preserves_transient_beta skills features gain rate ⟨1, by decide⟩ c1
  have h3 := planOneSlot_preserves_transient_beta skills features gain rate ⟨2, by decide⟩ c2
  have h4 := planOneSlot_preserves_transient_beta skills query gain rate ⟨0, by decide⟩ c3
  have h5 := planOneSlot_preserves_transient_beta skills query gain rate ⟨1, by decide⟩ c4
  have h6 := planOneSlot_preserves_transient_beta skills query gain rate ⟨2, by decide⟩ c5
  exact (((((h6.trans h5).trans h4).trans h3).trans h2).trans h1)

def ZeroPolicyUpdate {wordActions : Word.Count} {criterion : Criterion} {dimension : Dimension}
    (before after : Controller (criterion.config .optionSkill) dimension
      wordActions.word.toNat) : Prop :=
  ∃ p1, PolicyRefreshStep before p1 ∧ SameControllerWeights after p1

def SinglePolicyUpdate {wordActions : Word.Count} {criterion : Criterion} {dimension : Dimension}
    (features : SwiftTd.ActiveSet dimension) (reward : Binary32) (gain : RewardRate)
    (before after : Controller (criterion.config .optionSkill) dimension
      wordActions.word.toNat) : Prop :=
  ∃ p1 p2 p3,
    PolicyRefreshStep before p1 ∧
    DirectPolicyOp features reward gain p1 p2 ∧
    PolicyRefreshStep p2 p3 ∧
    SameControllerWeights after p3

def ZeroModelUpdate {criterion : Criterion} {dimension : Dimension}
    (before after : Model dimension criterion) : Prop :=
  ∃ m1, ModelRefreshStep before m1 ∧ SameModelWeights after m1

def SingleModelUpdate {criterion : Criterion} {dimension : Dimension}
    (features : SwiftTd.ActiveSet dimension) (reward : Binary32)
    (before after : Model dimension criterion) : Prop :=
  ∃ m1 m2 m3,
    ModelRefreshStep before m1 ∧
    DirectModelOp features reward m1 m2 ∧
    ModelRefreshStep m2 m3 ∧
    SameModelWeights after m3

def postDeferredControl (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    TemporalControl interface profile config criterion dimension :=
  let chosen := state.choose order percept
  chosen.control.deferred order planning chosen.features chosen.owed
    chosen.percept.reward chosen.percept.frame.achieved chosen.decision

def boundaryPhase1Flags
    (s : TemporalControl interface profile config criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (closing : Option (Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen))))
    (preClosedSlot : Option (Fin Acorn.FeatureConstants.skillCount))
    (slot : Fin Acorn.FeatureConstants.skillCount) : Bool × Bool :=
  let ref := s.refreshFree closing
  let drawn := (ref.1.planFree plan features).drawMeta features
  let closedHere : Bool :=
    (preClosedSlot == some slot) ||
      match ref.2 with
      | some cl => cl.slot == slot && cl.oldOwner.isNone
      | none => false
  let settledHere : Bool × Bool :=
    match skillOfMeta drawn.2.action with
    | some startSlot =>
      if startSlot == slot then
        let sk := ref.1.runtime.lifecycle.consumers.skills.get slot
        match sk.interest.potential features declared, sk.following with
        | some _, some f => (true, f.live)
        | _, _ => (false, false)
      else (false, false)
    | none => (false, false)
  (closedHere || settledHere.1, closedHere || settledHere.2)

def selectPhase1Ending :
    {criterion : Criterion} →
    TemporalControl interface profile config criterion dimension →
    OptionModelOps criterion dimension →
    PlanBoundary interface.actions config criterion dimension interface.layout →
    SwiftTd.ActiveSet dimension → DeclaredPotentials → Binary32 → Binary32 →
    Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen)) →
    Fin Acorn.FeatureConstants.skillCount → Bool × Bool
  | .differential, free, _, plan, features, declared, _, _, closing, slot =>
    boundaryPhase1Flags free plan features declared (some closing) none slot
  | .discounted, free, models, plan, features, declared, reward, est, closing, slot =>
    let closed := free.closeOption models features closing reward est
    boundaryPhase1Flags closed.1 plan features declared none (some closing.slot) slot

def selectPhase1Flags
    (state : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (reward : Binary32) (goal : Bool)
    (slot : Fin Acorn.FeatureConstants.skillCount) : Bool × Bool :=
  if !(profile.usesHierarchy && profile.mode != .frozen) then (false, false) else
  let prep := state.prepareSelection models features reward
  match prep.serve features with
  | some _ => (false, false)
  | none =>
    let free := prep.withPhase .idle
    match prep.runtime.references.phase with
    | .idle | .exploring _ => boundaryPhase1Flags free plan features declared none none slot
    | .option optSlot act =>
      let sk := free.runtime.lifecycle.consumers.skills.get optSlot
      match sk.interest.potential features declared with
      | none => (false, false)
      | some pot =>
        let metaPol := free.runtime.lifecycle.consumers.metaController.snapshot
          (count := metaCount) features free.metaRate
        let est := comparisonValue criterion metaPol
        match sk.decideOption act features pot goal est free.skillRate with
        | .continuing _ =>
          if optSlot == slot then (true, act.age.val > 0) else (false, false)
        | .ending reason =>
          let closing : Closing interface.actions config criterion dimension interface.layout
              (EndingPayload (profile.mode != .frozen)) :=
            ⟨optSlot, ⟨act, pot, reason⟩, none⟩
          selectPhase1Ending free models plan features declared reward est closing slot

def drawPhase1Flags
    (state : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (goal : Bool) (slot : Fin Acorn.FeatureConstants.skillCount) : Bool × Bool :=
  if !(profile.usesHierarchy && profile.mode != .frozen) then (false, false) else
  let prep := state.prepareDraw models features
  match prep.serveDraw features with
  | some _ => (false, false)
  | none =>
    let free := prep.withPhase .idle
    match prep.runtime.references.phase with
    | .idle | .exploring _ => boundaryPhase1Flags free plan features declared none none slot
    | .option optSlot act =>
      let sk := free.runtime.lifecycle.consumers.skills.get optSlot
      match sk.interest.potential features declared with
      | none => (false, false)
      | some pot =>
        let metaPol := free.runtime.lifecycle.consumers.metaController.snapshot
          (count := metaCount) features free.metaRate
        let est := comparisonValue criterion metaPol
        match sk.decideOption act features pot goal est free.skillRate with
        | .continuing _ =>
          if optSlot == slot then (true, act.age.val > 0) else (false, false)
        | .ending reason =>
          let closing : Closing interface.actions config criterion dimension interface.layout
              (EndingPayload (profile.mode != .frozen)) :=
            ⟨optSlot, ⟨act, pot, reason⟩, none⟩
          boundaryPhase1Flags free plan features declared (some closing) none slot

def phase1SkillFlags (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface)
    (slot : Fin Acorn.FeatureConstants.skillCount) : Bool × Bool :=
  let features := (state.advanceClock.frame percept.frame).active
  match order with
  | .learnThenAct =>
    selectPhase1Flags state.advanceClock.control (modelOperations criterion dimension)
      (planningBoundary planning) features percept.frame.declared percept.reward
      percept.frame.achieved slot
  | .planAfterAct =>
    selectPhase1Flags state.advanceClock.control (modelOperations criterion dimension)
      (planningBoundary .none) features percept.frame.declared percept.reward
      percept.frame.achieved slot
  | .actThenLearn =>
    drawPhase1Flags state.advanceClock.control (modelOperations criterion dimension)
      (planningBoundary .none) features percept.frame.declared percept.frame.achieved slot

def boundaryPhase1Split
    (s : TemporalControl interface profile config criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (closing : Option (Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen))))
    (preClosedSlot : Option (Fin Acorn.FeatureConstants.skillCount))
    (slot : Fin Acorn.FeatureConstants.skillCount) : (Bool × Bool) × (Bool × Bool) :=
  let ref := s.refreshFree closing
  let drawn := (ref.1.planFree plan features).drawMeta features
  let closedHere : Bool :=
    (preClosedSlot == some slot) ||
      match ref.2 with
      | some cl => cl.slot == slot && cl.oldOwner.isNone
      | none => false
  let settledHere : Bool × Bool :=
    match skillOfMeta drawn.2.action with
    | some startSlot =>
      if startSlot == slot then
        let sk := ref.1.runtime.lifecycle.consumers.skills.get slot
        match sk.interest.potential features declared, sk.following with
        | some _, some f => (true, f.live)
        | _, _ => (false, false)
      else (false, false)
    | none => (false, false)
  ((closedHere, closedHere), settledHere)

def selectPhase1EndingSplit :
    {criterion : Criterion} →
    TemporalControl interface profile config criterion dimension →
    OptionModelOps criterion dimension →
    PlanBoundary interface.actions config criterion dimension interface.layout →
    SwiftTd.ActiveSet dimension → DeclaredPotentials → Binary32 → Binary32 →
    Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen)) →
    Fin Acorn.FeatureConstants.skillCount → (Bool × Bool) × (Bool × Bool)
  | .differential, free, _, plan, features, declared, _, _, closing, slot =>
    boundaryPhase1Split free plan features declared (some closing) none slot
  | .discounted, free, models, plan, features, declared, reward, est, closing, slot =>
    let closed := free.closeOption models features closing reward est
    boundaryPhase1Split closed.1 plan features declared none (some closing.slot) slot

def selectPhase1Split
    (state : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (reward : Binary32) (goal : Bool)
    (slot : Fin Acorn.FeatureConstants.skillCount) : (Bool × Bool) × (Bool × Bool) :=
  if !(profile.usesHierarchy && profile.mode != .frozen) then ((false, false), (false, false)) else
  let prep := state.prepareSelection models features reward
  match prep.serve features with
  | some _ => ((false, false), (false, false))
  | none =>
    let free := prep.withPhase .idle
    match prep.runtime.references.phase with
    | .idle | .exploring _ => boundaryPhase1Split free plan features declared none none slot
    | .option optSlot act =>
      let sk := free.runtime.lifecycle.consumers.skills.get optSlot
      match sk.interest.potential features declared with
      | none => ((false, false), (false, false))
      | some pot =>
        let metaPol := free.runtime.lifecycle.consumers.metaController.snapshot
          (count := metaCount) features free.metaRate
        let est := comparisonValue criterion metaPol
        match sk.decideOption act features pot goal est free.skillRate with
        | .continuing _ =>
          ((false, false), if optSlot == slot then (true, act.age.val > 0) else (false, false))
        | .ending reason =>
          let closing : Closing interface.actions config criterion dimension interface.layout
              (EndingPayload (profile.mode != .frozen)) :=
            ⟨optSlot, ⟨act, pot, reason⟩, none⟩
          selectPhase1EndingSplit free models plan features declared reward est closing slot

def drawPhase1Split
    (state : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (goal : Bool)
    (slot : Fin Acorn.FeatureConstants.skillCount) : (Bool × Bool) × (Bool × Bool) :=
  if !(profile.usesHierarchy && profile.mode != .frozen) then ((false, false), (false, false)) else
  let prep := state.prepareDraw models features
  match prep.serveDraw features with
  | some _ => ((false, false), (false, false))
  | none =>
    let free := prep.withPhase .idle
    match prep.runtime.references.phase with
    | .idle | .exploring _ => boundaryPhase1Split free plan features declared none none slot
    | .option optSlot act =>
      let sk := free.runtime.lifecycle.consumers.skills.get optSlot
      match sk.interest.potential features declared with
      | none => ((false, false), (false, false))
      | some pot =>
        let metaPol := free.runtime.lifecycle.consumers.metaController.snapshot
          (count := metaCount) features free.metaRate
        let est := comparisonValue criterion metaPol
        match sk.decideOption act features pot goal est free.skillRate with
        | .continuing _ =>
          ((false, false), if optSlot == slot then (true, act.age.val > 0) else (false, false))
        | .ending reason =>
          let closing : Closing interface.actions config criterion dimension interface.layout
              (EndingPayload (profile.mode != .frozen)) :=
            ⟨optSlot, ⟨act, pot, reason⟩, none⟩
          boundaryPhase1Split free plan features declared (some closing) none slot

def phase1SkillSplit (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface)
    (slot : Fin Acorn.FeatureConstants.skillCount) : (Bool × Bool) × (Bool × Bool) :=
  let features := (state.advanceClock.frame percept.frame).active
  match order with
  | .learnThenAct =>
    selectPhase1Split state.advanceClock.control (modelOperations criterion dimension)
      (planningBoundary planning) features percept.frame.declared percept.reward
      percept.frame.achieved slot
  | .planAfterAct =>
    selectPhase1Split state.advanceClock.control (modelOperations criterion dimension)
      (planningBoundary .none) features percept.frame.declared percept.reward
      percept.frame.achieved slot
  | .actThenLearn =>
    drawPhase1Split state.advanceClock.control (modelOperations criterion dimension)
      (planningBoundary .none) features percept.frame.declared percept.frame.achieved slot

private theorem boundaryPhase1Split_or_eq
    (s : TemporalControl interface profile config criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (closing : Option (Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen))))
    (preClosedSlot : Option (Fin Acorn.FeatureConstants.skillCount))
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    let sp := boundaryPhase1Split s plan features declared closing preClosedSlot slot
    (sp.1.1 || sp.2.1, sp.1.2 || sp.2.2) =
      boundaryPhase1Flags s plan features declared closing preClosedSlot slot := rfl

private theorem selectPhase1Split_or_eq
    (state : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (reward : Binary32) (goal : Bool) (slot : Fin Acorn.FeatureConstants.skillCount) :
    let sp := selectPhase1Split state models plan features declared reward goal slot
    (sp.1.1 || sp.2.1, sp.1.2 || sp.2.2) =
      selectPhase1Flags state models plan features declared reward goal slot := by
  dsimp only
  unfold selectPhase1Split selectPhase1Flags
  split
  · rfl
  · cases hS : (state.prepareSelection models features reward).serve features with
    | some _ => simp [hS]
    | none =>
      simp only [hS]
      cases (state.prepareSelection models features reward).runtime.references.phase with
      | idle => rfl
      | exploring _ => rfl
      | option optSlot act =>
        dsimp only
        cases ((state.prepareSelection models features reward).withPhase
            .idle).runtime.lifecycle.consumers.skills.get optSlot |>.interest.potential features
            declared with
        | none => rfl
        | some pot =>
          dsimp only
          cases ((state.prepareSelection models features reward).withPhase
              .idle).runtime.lifecycle.consumers.skills.get optSlot |>.decideOption act features
              pot goal _ _ with
          | continuing _ => simp
          | ending reason => cases criterion <;> rfl

private theorem drawPhase1Split_or_eq
    (state : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (goal : Bool) (slot : Fin Acorn.FeatureConstants.skillCount) :
    let sp := drawPhase1Split state models plan features declared goal slot
    (sp.1.1 || sp.2.1, sp.1.2 || sp.2.2) =
      drawPhase1Flags state models plan features declared goal slot := by
  dsimp only
  unfold drawPhase1Split drawPhase1Flags
  split
  · rfl
  · cases hS : (state.prepareDraw models features).serveDraw features with
    | some _ => simp [hS]
    | none =>
      simp only [hS]
      cases (state.prepareDraw models features).runtime.references.phase with
      | idle => rfl
      | exploring _ => rfl
      | option optSlot act =>
        dsimp only
        cases ((state.prepareDraw models features).withPhase
            .idle).runtime.lifecycle.consumers.skills.get optSlot |>.interest.potential features
            declared with
        | none => rfl
        | some pot =>
          dsimp only
          cases ((state.prepareDraw models features).withPhase
              .idle).runtime.lifecycle.consumers.skills.get optSlot |>.decideOption act features
              pot goal _ _ with
          | continuing _ => simp
          | ending reason => rfl

private theorem phase1SkillSplit_or_eq (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (slot : Fin Acorn.FeatureConstants.skillCount) :
    let sp := phase1SkillSplit order state percept slot
    (sp.1.1 || sp.2.1, sp.1.2 || sp.2.2) = phase1SkillFlags order state percept slot := by
  cases order with
  | learnThenAct => exact selectPhase1Split_or_eq _ _ _ _ _ _ _ _
  | planAfterAct => exact selectPhase1Split_or_eq _ _ _ _ _ _ _ _
  | actThenLearn => exact drawPhase1Split_or_eq _ _ _ _ _ _ _

def phase2SkillFlags
    (mid : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (slot : Fin Acorn.FeatureConstants.skillCount) : Bool × Bool :=
  if profile.usesHierarchy && profile.mode != .frozen && (mid.activeSlot != some slot) then
    let sk := mid.runtime.lifecycle.consumers.skills.get slot
    match sk.interest.potential features declared, sk.following with
    | some _, some f => (true, f.live)
    | _, _ => (false, false)
  else (false, false)

def skillDirectFlags (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface)
    (slot : Fin Acorn.FeatureConstants.skillCount) : Bool × Bool :=
  let p1 := phase1SkillFlags order state percept slot
  let p2 := phase2SkillFlags (postDeferredControl order state percept)
    (state.advanceClock.frame percept.frame).active percept.frame.declared slot
  (p1.1 || p2.1, p1.2 || p2.2)

def controlDirectFires (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) : Bool :=
  let decision := (state.choose order percept).decision
  profile.mode != .frozen && (profile.credit == .perStep || decision.own)

def metaDirectFires (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) : Bool :=
  let decision := (state.choose order percept).decision
  profile.mode != .frozen && profile.usesHierarchy &&
    (decision.metaDecision.isSome ||
      (decision.source == .explorationContinuation && decision.ended.isSome))

def metaPlanFires (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) : Bool :=
  let decision := (state.choose order percept).decision
  profile.mode != .frozen && profile.usesHierarchy && planning == .expectation &&
    decision.metaDecision.isSome

def demonDirectEvents (layoutLen : Nat) : List (ConsumptionEvent (ExecutedSite layoutLen)) :=
  (List.finRange layoutLen).map fun i => .direct (.demon i) .arriving

def skillPhaseEvents (layoutLen : Nat) (slot : Fin Acorn.FeatureConstants.skillCount)
    (flags : Bool × Bool) : List (ConsumptionEvent (ExecutedSite layoutLen)) :=
  (if flags.1 then [.direct (.skillPolicy slot) .arriving] else []) ++
    (if flags.2 then [.direct (.skillModel slot) .arriving] else [])

def skillSlotEvents (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface)
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    List (ConsumptionEvent (ExecutedSite interface.layout.length)) :=
  let sp1 := phase1SkillSplit order state percept slot
  let p2 := phase2SkillFlags (postDeferredControl order state percept)
    (state.advanceClock.frame percept.frame).active percept.frame.declared slot
  skillPhaseEvents interface.layout.length slot sp1.1 ++
    skillPhaseEvents interface.layout.length slot sp1.2 ++
    skillPhaseEvents interface.layout.length slot p2

def skillDirectEvents (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    List (ConsumptionEvent (ExecutedSite interface.layout.length)) :=
  (List.finRange Acorn.FeatureConstants.skillCount).flatMap
    (skillSlotEvents order state percept)

def hierDirectEvents (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    List (ConsumptionEvent (ExecutedSite interface.layout.length)) :=
  if profile.usesHierarchy then
    (if metaDirectFires order state percept then
        .direct .metaController .arriving
      else .creditTrace .metaController) ::
      skillDirectEvents order state percept
  else []

def executedDirectEvents (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    List (ConsumptionEvent (ExecutedSite interface.layout.length)) :=
  if profile.mode == .frozen then []
  else
    (if controlDirectFires order state percept then
        .direct .control .arriving
      else .creditTrace .control) ::
      (demonDirectEvents interface.layout.length ++ hierDirectEvents order state percept)

def executedPlanEvents (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    List (ConsumptionEvent (ExecutedSite interface.layout.length)) :=
  if metaPlanFires order state percept then
    (planningSlots.map fun _ => ConsumptionEvent.modelPlan .metaController .currentState) ++
      (planningSlots.map fun _ => ConsumptionEvent.modelPlan .metaController .searchControlState)
  else []

def executedStepEvents (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    List (ConsumptionEvent (ExecutedSite interface.layout.length)) :=
  executedDirectEvents order state percept ++
    executedPlanEvents order state percept ++
    [.stateMaintenance .designedState,
     .stateMaintenance .searchControlQuery,
     .stateMaintenance .accounting]

def executedUpdates (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (input : Percept interface × Rat) : List OneStream.Update :=
  (executedStepEvents order state input.1).map ConsumptionEvent.toUpdate

def executedEventBound (layoutLen : Nat) : Nat :=
  1 + layoutLen + 1 + 2 * Acorn.FeatureConstants.skillCount +
    planningFrames * planningSlots.length + 3

def executedMaxEventBound (layoutLen : Nat) : Nat :=
  1 + layoutLen + 1 + 6 * Acorn.FeatureConstants.skillCount +
    planningFrames * planningSlots.length + 3

private theorem directSites_append {Site : Type}
    (left right : List (ConsumptionEvent Site)) :
    directSites (left ++ right) = directSites left ++ directSites right :=
  List.filterMap_append

private theorem directSites_demonDirectEvents (layoutLen : Nat) :
    directSites (demonDirectEvents layoutLen) =
      (List.finRange layoutLen).map ExecutedSite.demon := by
  unfold directSites demonDirectEvents
  rw [List.filterMap_map]
  simp [Function.comp_def, ConsumptionEvent.directSite?]

private theorem skillPhaseEvents_mem_iff (layoutLen : Nat)
    (slot : Fin Acorn.FeatureConstants.skillCount) (flags : Bool × Bool)
    (e : ConsumptionEvent (ExecutedSite layoutLen)) :
    e ∈ skillPhaseEvents layoutLen slot flags ↔
      (flags.1 = true ∧ e = .direct (.skillPolicy slot) .arriving) ∨
      (flags.2 = true ∧ e = .direct (.skillModel slot) .arriving) := by
  unfold skillPhaseEvents
  rcases flags with ⟨bPol, bMod⟩
  cases bPol <;> cases bMod <;> simp

private theorem skillSlotEvents_mem_iff (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (slot : Fin Acorn.FeatureConstants.skillCount)
    (e : ConsumptionEvent (ExecutedSite interface.layout.length)) :
    e ∈ skillSlotEvents order state percept slot ↔
      ((skillDirectFlags order state percept slot).1 = true ∧
        e = .direct (.skillPolicy slot) .arriving) ∨
      ((skillDirectFlags order state percept slot).2 = true ∧
        e = .direct (.skillModel slot) .arriving) := by
  have hOr := phase1SkillSplit_or_eq order state percept slot
  have hOr1 :
      ((phase1SkillSplit order state percept slot).1.1 ||
        (phase1SkillSplit order state percept slot).2.1) =
      (phase1SkillFlags order state percept slot).1 := congrArg Prod.fst hOr
  have hOr2 :
      ((phase1SkillSplit order state percept slot).1.2 ||
        (phase1SkillSplit order state percept slot).2.2) =
      (phase1SkillFlags order state percept slot).2 := congrArg Prod.snd hOr
  unfold skillSlotEvents skillDirectFlags
  simp only [List.mem_append, skillPhaseEvents_mem_iff, Bool.or_eq_true, ← hOr1, ← hOr2]
  tauto

private theorem directSites_executedPlanEvents (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    directSites (executedPlanEvents order state percept) = [] := by
  unfold executedPlanEvents directSites
  split
  · rw [List.filterMap_append, List.filterMap_map, List.filterMap_map]
    simp [Function.comp_def, ConsumptionEvent.directSite?, planningSlots]
  · rfl

theorem executedStepEvents_onArrival (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    OnArrival (executedStepEvents order state percept) := by
  intro site source held
  unfold executedStepEvents at held
  rcases List.mem_append.mp held with beforeMaint | maint
  · rcases List.mem_append.mp beforeMaint with inDirect | inPlan
    · unfold executedDirectEvents at inDirect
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
                rcases (skillSlotEvents_mem_iff order state percept slot _).mp hSlot with
                  ⟨_, hEq⟩ | ⟨_, hEq⟩
                · exact (ConsumptionEvent.direct.inj hEq).2
                · exact (ConsumptionEvent.direct.inj hEq).2
            · cases hHier
    · unfold executedPlanEvents at inPlan
      split at inPlan
      · rcases List.mem_append.mp inPlan with h1 | h2
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp h1; cases hEq
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp h2; cases hEq
      · cases inPlan
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at maint
    rcases maint with h | h | h <;> cases h

theorem executedStepEvents_no_reset (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    ConsumptionEvent.reset ∉ executedStepEvents order state percept := by
  intro held
  unfold executedStepEvents at held
  rcases List.mem_append.mp held with beforeMaint | maint
  · rcases List.mem_append.mp beforeMaint with inDirect | inPlan
    · unfold executedDirectEvents at inDirect
      split at inDirect
      · cases inDirect
      · rcases List.mem_cons.mp inDirect with hCtrl | hRest
        · split at hCtrl <;> cases hCtrl
        · rcases List.mem_append.mp hRest with hDemon | hHier
          · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hDemon; cases hEq
          · unfold hierDirectEvents at hHier
            split at hHier
            · rcases List.mem_cons.mp hHier with hMeta | hSkills
              · split at hMeta <;> cases hMeta
              · obtain ⟨slot, _, hSlot⟩ := List.mem_flatMap.mp hSkills
                rcases (skillSlotEvents_mem_iff order state percept slot _).mp hSlot with
                  ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> cases hEq
            · cases hHier
    · unfold executedPlanEvents at inPlan
      split at inPlan
      · rcases List.mem_append.mp inPlan with h1 | h2
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp h1; cases hEq
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp h2; cases hEq
      · cases inPlan
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at maint
    rcases maint with h | h | h <;> cases h

private theorem flatMap_length_le_mul {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (bound : ∀ a, (f a).length ≤ k) :
    (l.flatMap f).length ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have ha := bound a
    omega

private theorem skillPhaseEvents_length_le (layoutLen : Nat)
    (slot : Fin Acorn.FeatureConstants.skillCount) (flags : Bool × Bool) :
    (skillPhaseEvents layoutLen slot flags).length ≤ 2 := by
  unfold skillPhaseEvents
  rcases flags with ⟨b1, b2⟩
  cases b1 <;> cases b2 <;> simp

theorem executedStepEvents_length_le_unconditional (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    (executedStepEvents order state percept).length ≤
      executedMaxEventBound interface.layout.length := by
  have hSkillSlot : ∀ slot, (skillSlotEvents order state percept slot).length ≤ 6 := by
    intro slot
    unfold skillSlotEvents
    simp only [List.length_append]
    have h1 := skillPhaseEvents_length_le interface.layout.length slot
      (phase1SkillSplit order state percept slot).1
    have h2 := skillPhaseEvents_length_le interface.layout.length slot
      (phase1SkillSplit order state percept slot).2
    have h3 := skillPhaseEvents_length_le interface.layout.length slot
      (phase2SkillFlags (postDeferredControl order state percept)
        (state.advanceClock.frame percept.frame).active percept.frame.declared slot)
    omega
  have hSkills :
      (skillDirectEvents order state percept).length ≤ 6 * Acorn.FeatureConstants.skillCount := by
    unfold skillDirectEvents
    have h := flatMap_length_le_mul (List.finRange Acorn.FeatureConstants.skillCount)
      (skillSlotEvents order state percept) 6 hSkillSlot
    simpa [List.length_finRange] using h
  have hHier :
      (hierDirectEvents order state percept).length ≤
        1 + 6 * Acorn.FeatureConstants.skillCount := by
    unfold hierDirectEvents
    split
    · simp only [List.length_cons]
      omega
    · simp
  have hLayout : interface.layout.length = interface.signals.length + 1 := rfl
  have hDemon :
      (demonDirectEvents (interface.signals.length + 1)).length =
        interface.signals.length + 1 := by
    simp [demonDirectEvents]
  have hDirect :
      (executedDirectEvents order state percept).length ≤
        1 + interface.layout.length + 1 + 6 * Acorn.FeatureConstants.skillCount := by
    unfold executedDirectEvents
    split
    · simp
    · simp only [List.length_cons, List.length_append]
      omega
  have hPlan :
      (executedPlanEvents order state percept).length ≤
        planningFrames * planningSlots.length := by
    unfold executedPlanEvents
    split
    · simp only [List.length_append, List.length_map, planningFrames]
      omega
    · simp
  unfold executedStepEvents executedMaxEventBound
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem executedStepEvents_frozen_no_direct (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (frozen : profile.mode = .frozen) :
    ∀ site source,
      ConsumptionEvent.direct site source ∉ executedStepEvents order state percept := by
  intro site source held
  unfold executedStepEvents executedDirectEvents executedPlanEvents metaPlanFires at held
  simp [frozen] at held

theorem executedPlanEvents_length_eq (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    (executedPlanEvents order state percept).length =
      if profile.mode != .frozen && profile.usesHierarchy && planning == .expectation &&
          (state.actOrdered order percept).2.metaDecision.isSome then
        planningFrames * planningSlots.length
      else 0 := by
  unfold executedPlanEvents metaPlanFires Agent.actOrdered
  dsimp only
  split
  · simp only [List.length_append, List.length_map, planningFrames]
    omega
  · rfl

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
        split at inDirect
        · cases inDirect
        · rcases List.mem_cons.mp inDirect with hCtrl | hRest
          · split at hCtrl <;> cases hCtrl
          · rcases List.mem_append.mp hRest with hDemon | hHier
            · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hDemon; cases hEq
            · unfold hierDirectEvents at hHier
              split at hHier
              · rcases List.mem_cons.mp hHier with hMeta | hSkills
                · split at hMeta <;> cases hMeta
                · obtain ⟨slot, _, hSlot⟩ := List.mem_flatMap.mp hSkills
                  rcases (skillSlotEvents_mem_iff order state percept slot _).mp hSlot with
                    ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> cases hEq
              · cases hHier
      · unfold executedPlanEvents metaPlanFires at inPlan
        split at inPlan
        · rename_i cond
          simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at cond
          exact ⟨cond.1.1.1, cond.1.1.2, cond.1.2, cond.2⟩
        · cases inPlan
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at maint
      rcases maint with h | h | h <;> cases h
  · rintro ⟨notFrozen, usesHier, isExp, hasMeta⟩
    refine ⟨.metaController, .currentState, ?_⟩
    unfold executedStepEvents executedPlanEvents metaPlanFires
    apply List.mem_append_left
    apply List.mem_append_right
    have hasMeta' : (state.choose order percept).decision.metaDecision.isSome = true := hasMeta
    have cond : (profile.mode != .frozen && profile.usesHierarchy && planning == .expectation &&
        (state.choose order percept).decision.metaDecision.isSome) = true := by
      simp [notFrozen, usesHier, isExp, hasMeta']
    simp only [cond, ↓reduceIte, List.mem_append, List.mem_map, planningSlots]
    left
    exact ⟨⟨0, by decide⟩, List.mem_cons_self, trivial⟩

theorem executedStepEvents_no_plan_on_continuation (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface)
    (cont : (state.actOrdered order percept).2.metaDecision = none) :
    ∀ site origin,
      ConsumptionEvent.modelPlan site origin ∉ executedStepEvents order state percept := by
  intro site origin held
  have h := (executedStepEvents_plan_iff order state percept).mp ⟨site, origin, held⟩
  rw [cont] at h
  cases h.2.2.2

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

private theorem direct_mem_stepEvents_iff (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (site : ExecutedSite interface.layout.length) :
    ConsumptionEvent.direct site .arriving ∈ executedStepEvents order state percept ↔
      ConsumptionEvent.direct site .arriving ∈ executedDirectEvents order state percept := by
  unfold executedStepEvents
  constructor
  · intro held
    rcases List.mem_append.mp held with beforeMaint | maint
    · rcases List.mem_append.mp beforeMaint with inDir | inPlan
      · exact inDir
      · unfold executedPlanEvents at inPlan
        split at inPlan
        · rcases List.mem_append.mp inPlan with h1 | h2
          · obtain ⟨_, _, hEq⟩ := List.mem_map.mp h1; cases hEq
          · obtain ⟨_, _, hEq⟩ := List.mem_map.mp h2; cases hEq
        · cases inPlan
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at maint
      rcases maint with h | h | h <;> cases h
  · intro held
    exact List.mem_append_left _ (List.mem_append_left _ held)

theorem control_direct_mem_iff (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    ConsumptionEvent.direct .control .arriving ∈ executedStepEvents order state percept ↔
      controlDirectFires order state percept = true := by
  rw [direct_mem_stepEvents_iff]
  unfold executedDirectEvents controlDirectFires
  by_cases hF : profile.mode = .frozen
  · simp [hF]
  · have nf : (profile.mode == .frozen) = false := by simp [hF]
    have nfb : (profile.mode != .frozen) = true := by simp [hF]
    simp only [nf, nfb, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    constructor
    · intro held
      rcases List.mem_cons.mp held with hCtrl | hRest
      · split at hCtrl
        · rename_i cond; exact cond
        · cases hCtrl
      · rcases List.mem_append.mp hRest with hDem | hHier
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hDem; cases hEq
        · unfold hierDirectEvents at hHier
          split at hHier
          · rcases List.mem_cons.mp hHier with hM | hSk
            · split at hM <;> cases hM
            · obtain ⟨slot, _, hSl⟩ := List.mem_flatMap.mp hSk
              rcases (skillSlotEvents_mem_iff order state percept slot _).mp hSl with
                ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> cases hEq
          · cases hHier
    · intro cond
      simp [cond]

theorem demon_direct_mem_iff (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (i : Fin interface.layout.length) :
    ConsumptionEvent.direct (.demon i) .arriving ∈ executedStepEvents order state percept ↔
      profile.mode ≠ .frozen := by
  rw [direct_mem_stepEvents_iff]
  unfold executedDirectEvents demonDirectEvents
  by_cases hF : profile.mode = .frozen
  · simp [hF]
  · have nf : (profile.mode == .frozen) = false := by simp [hF]
    simp only [nf, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun _ => hF, fun _ =>
      List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩))⟩

theorem meta_direct_mem_iff (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) :
    ConsumptionEvent.direct .metaController .arriving ∈ executedStepEvents order state percept ↔
      metaDirectFires order state percept = true := by
  rw [direct_mem_stepEvents_iff]
  unfold executedDirectEvents hierDirectEvents metaDirectFires
  by_cases hF : profile.mode = .frozen
  · simp [hF]
  · have nf : (profile.mode == .frozen) = false := by simp [hF]
    have nfb : (profile.mode != .frozen) = true := by simp [hF]
    simp only [nf, nfb, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    by_cases hH : profile.usesHierarchy = true
    · simp only [hH, ↓reduceIte, Bool.true_and]
      constructor
      · intro held
        rcases List.mem_cons.mp held with hCtrl | hRest
        · split at hCtrl <;> cases hCtrl
        · rcases List.mem_append.mp hRest with hDem | hHier
          · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hDem; cases hEq
          · rcases List.mem_cons.mp hHier with hM | hSk
            · split at hM
              · rename_i cond; exact cond
              · cases hM
            · obtain ⟨slot, _, hSl⟩ := List.mem_flatMap.mp hSk
              rcases (skillSlotEvents_mem_iff order state percept slot _).mp hSl with
                ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> cases hEq
      · intro cond
        apply List.mem_cons_of_mem
        apply List.mem_append_right
        simp [cond]
    · have hHf : profile.usesHierarchy = false := Bool.eq_false_iff.mpr hH
      simp only [hHf, Bool.false_eq_true, ↓reduceIte, Bool.false_and, iff_false]
      intro held
      rcases List.mem_cons.mp held with hCtrl | hRest
      · split at hCtrl <;> cases hCtrl
      · rcases List.mem_append.mp hRest with hDem | hHier
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hDem; cases hEq
        · cases hHier

theorem skillPolicy_direct_mem_iff (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (slot : Fin Acorn.FeatureConstants.skillCount) :
    ConsumptionEvent.direct (.skillPolicy slot) .arriving ∈
        executedStepEvents order state percept ↔
      profile.mode ≠ .frozen ∧ profile.usesHierarchy = true ∧
        (skillDirectFlags order state percept slot).1 = true := by
  rw [direct_mem_stepEvents_iff]
  unfold executedDirectEvents hierDirectEvents skillDirectEvents
  by_cases hF : profile.mode = .frozen
  · simp [hF]
  · have nf : (profile.mode == .frozen) = false := by simp [hF]
    have hNe : profile.mode ≠ .frozen := hF
    simp only [nf, Bool.false_eq_true, ↓reduceIte]
    by_cases hH : profile.usesHierarchy = true
    · simp only [hH, ↓reduceIte]
      constructor
      · intro held
        refine ⟨hNe, trivial, ?_⟩
        rcases List.mem_cons.mp held with hCtrl | hRest
        · split at hCtrl <;> cases hCtrl
        · rcases List.mem_append.mp hRest with hDem | hHier
          · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hDem; cases hEq
          · rcases List.mem_cons.mp hHier with hM | hSk
            · split at hM <;> cases hM
            · obtain ⟨sl, _, hSl⟩ := List.mem_flatMap.mp hSk
              rcases (skillSlotEvents_mem_iff order state percept sl _).mp hSl with
                ⟨flag, hEq⟩ | ⟨_, hEq⟩
              · have hSlEq := ExecutedSite.skillPolicy.inj (ConsumptionEvent.direct.inj hEq).1
                subst hSlEq
                exact flag
              · cases hEq
      · rintro ⟨_, _, flag⟩
        apply List.mem_cons_of_mem
        apply List.mem_append_right
        apply List.mem_cons_of_mem
        refine List.mem_flatMap.mpr ⟨slot, List.mem_finRange _, ?_⟩
        exact (skillSlotEvents_mem_iff order state percept slot _).mpr (Or.inl ⟨flag, rfl⟩)
    · have hHf : profile.usesHierarchy = false := Bool.eq_false_iff.mpr hH
      simp only [hHf, Bool.false_eq_true, ↓reduceIte, false_and, and_false, iff_false]
      intro held
      rcases List.mem_cons.mp held with hCtrl | hRest
      · split at hCtrl <;> cases hCtrl
      · rcases List.mem_append.mp hRest with hDem | hHier
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hDem; cases hEq
        · cases hHier

theorem skillModel_direct_mem_iff (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (slot : Fin Acorn.FeatureConstants.skillCount) :
    ConsumptionEvent.direct (.skillModel slot) .arriving ∈
        executedStepEvents order state percept ↔
      profile.mode ≠ .frozen ∧ profile.usesHierarchy = true ∧
        (skillDirectFlags order state percept slot).2 = true := by
  rw [direct_mem_stepEvents_iff]
  unfold executedDirectEvents hierDirectEvents skillDirectEvents
  by_cases hF : profile.mode = .frozen
  · simp [hF]
  · have nf : (profile.mode == .frozen) = false := by simp [hF]
    have hNe : profile.mode ≠ .frozen := hF
    simp only [nf, Bool.false_eq_true, ↓reduceIte]
    by_cases hH : profile.usesHierarchy = true
    · simp only [hH, ↓reduceIte]
      constructor
      · intro held
        refine ⟨hNe, trivial, ?_⟩
        rcases List.mem_cons.mp held with hCtrl | hRest
        · split at hCtrl <;> cases hCtrl
        · rcases List.mem_append.mp hRest with hDem | hHier
          · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hDem; cases hEq
          · rcases List.mem_cons.mp hHier with hM | hSk
            · split at hM <;> cases hM
            · obtain ⟨sl, _, hSl⟩ := List.mem_flatMap.mp hSk
              rcases (skillSlotEvents_mem_iff order state percept sl _).mp hSl with
                ⟨_, hEq⟩ | ⟨flag, hEq⟩
              · cases hEq
              · have hSlEq := ExecutedSite.skillModel.inj (ConsumptionEvent.direct.inj hEq).1
                subst hSlEq
                exact flag
      · rintro ⟨_, _, flag⟩
        apply List.mem_cons_of_mem
        apply List.mem_append_right
        apply List.mem_cons_of_mem
        refine List.mem_flatMap.mpr ⟨slot, List.mem_finRange _, ?_⟩
        exact (skillSlotEvents_mem_iff order state percept slot _).mpr (Or.inr ⟨flag, rfl⟩)
    · have hHf : profile.usesHierarchy = false := Bool.eq_false_iff.mpr hH
      simp only [hHf, Bool.false_eq_true, ↓reduceIte, false_and, and_false, iff_false]
      intro held
      rcases List.mem_cons.mp held with hCtrl | hRest
      · split at hCtrl <;> cases hCtrl
      · rcases List.mem_append.mp hRest with hDem | hHier
        · obtain ⟨_, _, hEq⟩ := List.mem_map.mp hDem; cases hEq
        · cases hHier

def ControlStepCoupled (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) : Prop :=
  let features := (state.advanceClock.frame percept.frame).active
  let before := state.control.runtime.lifecycle.consumers.control
  let decision := (state.choose order percept).decision
  let after := (state.choose order percept).learned.control.runtime.lifecycle.consumers.control
  let emitted := ConsumptionEvent.direct .control .arriving ∈ executedStepEvents order state percept
  (¬ emitted → after = before) ∧
  (emitted →
    match state.control.credit with
    | .perStep =>
      after = (before.step features decision.action
        (criterion.center percept.reward 1 state.control.average.rate)).1
    | .noSpan =>
      decision.own = true ∧
      after = (before.step features decision.action
        (criterion.center percept.reward 1 state.control.average.rate)).1
    | .catchUp gap =>
      decision.own = true ∧
      let owed := (gap.accumulate percept.reward criterion.rule.gamma).close
      after = (before.smdpStep features decision.action
        (criterion.center owed.1 owed.2 state.control.average.rate) owed.2).1)

def DemonStepCoupled (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) : Prop :=
  let features := (state.advanceClock.frame percept.frame).active
  let before := state.control.runtime.lifecycle.consumers.demons
  let after := (state.choose order percept).learned.control.runtime.lifecycle.consumers.demons
  let cumulants := signalValues percept.frame percept.reward
  ∀ i : Fin interface.layout.length,
    let emitted :=
      ConsumptionEvent.direct (.demon i) .arriving ∈ executedStepEvents order state percept
    (¬ emitted → demonSlotState after i = demonSlotState before i) ∧
    (emitted →
      demonSlotState after i =
        ((demonSlotState before i).step ⟨.demon, .discounted (interface.layout[i.val])⟩
          features (cumulantSlotVal cumulants i)).1)

def MetaStepCoupled (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) : Prop :=
  let features := (state.advanceClock.frame percept.frame).active
  let query := state.control.runtime.references.recent.selected
  let gap := state.control.gap
  let gain := state.control.average.rate
  let before := state.control.runtime.lifecycle.consumers.metaController
  let after :=
    (state.choose order percept).learned.control.runtime.lifecycle.consumers.metaController
  let events := executedStepEvents order state percept
  let directEmitted := ConsumptionEvent.direct .metaController .arriving ∈ events
  let planEmitted := ∃ origin, ConsumptionEvent.modelPlan .metaController origin ∈ events
  (¬ directEmitted → ¬ planEmitted → MetaRefreshStep before after) ∧
  (directEmitted → ¬ planEmitted →
    ∃ mRef, MetaRefreshStep before mRef ∧
      DirectMetaOp features gap percept.reward gain mRef after) ∧
  (directEmitted → planEmitted →
    ∃ mRef mMid,
      MetaRefreshStep before mRef ∧
      match order with
      | .learnThenAct =>
        MetaPlanStep (wordActions := interface.actions) (fConfig := config)
          (discounts := interface.layout) features query gain mRef mMid ∧
        DirectMetaOp features gap percept.reward gain mMid after
      | .planAfterAct | .actThenLearn =>
        DirectMetaOp features gap percept.reward gain mRef mMid ∧
        MetaPlanStep (wordActions := interface.actions) (fConfig := config)
          (discounts := interface.layout) features query gain mMid after) ∧
  (planEmitted → directEmitted)

def SkillPolicyStepCoupled (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) : Prop :=
  let features := (state.advanceClock.frame percept.frame).active
  let gain := state.control.average.rate
  let before := state.control.runtime.lifecycle.consumers.skills
  let after := (state.choose order percept).learned.control.runtime.lifecycle.consumers.skills
  ∀ slot : Fin Acorn.FeatureConstants.skillCount,
    let emitted :=
      ConsumptionEvent.direct (.skillPolicy slot) .arriving ∈
        executedStepEvents order state percept
    (¬ emitted → ZeroPolicyUpdate (before.get slot).policy (after.get slot).policy) ∧
    (emitted →
      SinglePolicyUpdate features percept.reward gain
        (before.get slot).policy (after.get slot).policy)

def SkillModelStepCoupled (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) : Prop :=
  let features := (state.advanceClock.frame percept.frame).active
  let before := state.control.runtime.lifecycle.consumers.skills
  let after := (state.choose order percept).learned.control.runtime.lifecycle.consumers.skills
  ∀ slot : Fin Acorn.FeatureConstants.skillCount,
    let emitted :=
      ConsumptionEvent.direct (.skillModel slot) .arriving ∈
        executedStepEvents order state percept
    (¬ emitted → ZeroModelUpdate (before.get slot).model (after.get slot).model) ∧
    (emitted →
      SingleModelUpdate features percept.reward (before.get slot).model (after.get slot).model)

def RetireStepCoupled (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) : Prop :=
  let learned := (state.choose order percept).learned
  let units := (state.advanceClock.frame percept.frame).units
  let final := (state.actOrdered order percept).1
  final = learned.retire units ∧
    (profile.mode = .frozen → final = learned) ∧
    (profile.mode ≠ .frozen →
      final.control.runtime = learned.control.runtime.retire units ∧
        final.control.credit = learned.control.credit ∧
        final.control.average = learned.control.average ∧
        final.control.rate = learned.control.rate ∧
        final.control.lifetime = learned.control.lifetime ∧
        final.control.activeSlot = learned.control.activeSlot)

structure StepCoupled (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) : Prop where
  control : ControlStepCoupled order state percept
  demons : DemonStepCoupled order state percept
  metaController : MetaStepCoupled order state percept
  skillPolicies : SkillPolicyStepCoupled order state percept
  skillModels : SkillModelStepCoupled order state percept
  retire : RetireStepCoupled order state percept
  onceOnly : OnceOnlyNoReplay (executedStepEvents order state percept)

private def KeepsCore
    (next origin : TemporalControl interface profile config criterion dimension) : Prop :=
  next.runtime.lifecycle.consumers.control = origin.runtime.lifecycle.consumers.control ∧
  next.runtime.lifecycle.consumers.demons = origin.runtime.lifecycle.consumers.demons ∧
  next.credit = origin.credit ∧
  next.average = origin.average

private theorem KeepsCore.refl
    (s : TemporalControl interface profile config criterion dimension) : KeepsCore s s :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem KeepsCore.trans
    {a b c : TemporalControl interface profile config criterion dimension}
    (h1 : KeepsCore a b) (h2 : KeepsCore b c) : KeepsCore a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

private theorem refreshFree_closing_structure
    (s : TemporalControl interface profile config criterion dimension)
    (closing : Option (Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen))))
    (hOldNone : ∀ cl, closing = some cl → cl.oldOwner = none) :
    let ref := s.refreshFree closing
    KeepsCore ref.1 s ∧
    ref.1.runtime.references.recent = s.runtime.references.recent ∧
    ref.1.gap = s.gap ∧
    MetaRefreshStep s.runtime.lifecycle.consumers.metaController
      ref.1.runtime.lifecycle.consumers.metaController ∧
    (∀ slot : Fin Acorn.FeatureConstants.skillCount,
      PolicyRefreshStep (s.runtime.lifecycle.consumers.skills.get slot).policy
        (ref.1.runtime.lifecycle.consumers.skills.get slot).policy ∧
      ModelRefreshStep (s.runtime.lifecycle.consumers.skills.get slot).model
        (ref.1.runtime.lifecycle.consumers.skills.get slot).model ∧
      ((s.runtime.lifecycle.consumers.skills.get slot).following = none →
        (ref.1.runtime.lifecycle.consumers.skills.get slot).following = none)) ∧
    (closing = none → ref.2 = none) ∧
    (∀ cl, closing = some cl →
      ∃ cl', ref.2 = some cl' ∧ cl'.slot = cl.slot ∧ cl'.activation = cl.activation ∧
        (cl'.oldOwner.isSome = true →
          (ref.1.runtime.lifecycle.consumers.skills.get cl.slot).following = none)) := by
  let fd : FreeDispatch interface.symbols interface.actions config criterion dimension
      interface.signals (EndingPayload (profile.mode != .frozen)) :=
    ⟨s.runtime.lifecycle, s.runtime.references.modelPredictions, closing⟩
  have hCrit := FreeDispatch.refreshModels_critics fd profile.ranksSubtasks
  have hStr := freeDispatch_refreshModels_structure fd profile.ranksSubtasks
  have hClosingNone : ∀ (assign : Bool), fd.closing = none →
      (fd.refreshModels assign).closing = none := by
    intro assign hNone
    cases assign with
    | false => rw [FreeDispatch.refreshModels_keep]; exact hNone
    | true =>
      rw [FreeDispatch.refreshModels_assign]
      have hFold : ∀ (slots : List (Fin Acorn.FeatureConstants.skillCount))
          (targets : Vector (Assignment config) Acorn.FeatureConstants.skillCount)
          (cur : FreeDispatch interface.symbols interface.actions config criterion dimension
            interface.signals (EndingPayload (profile.mode != .frozen))),
          cur.closing = none →
          (slots.foldl (fun st sl => st.install sl targets[sl.val]) cur).closing = none := by
        intro slots targets
        induction slots with
        | nil => intro cur h; exact h
        | cons sl rest ih =>
          intro cur h
          simp only [List.foldl_cons]
          apply ih
          unfold FreeDispatch.install
          dsimp only
          split <;> simp [h]
      exact hFold _ _ fd hNone
  have hClosingSome : ∀ (assign : Bool) cl, fd.closing = some cl → cl.oldOwner = none →
      ∃ cl', (fd.refreshModels assign).closing = some cl' ∧
        cl'.slot = cl.slot ∧ cl'.activation = cl.activation ∧
        (cl'.oldOwner.isSome = true →
          ((fd.refreshModels assign).lifecycle.consumers.skills.get cl.slot).following = none) := by
    intro assign cl hSome hClNone
    cases assign with
    | false =>
      rw [FreeDispatch.refreshModels_keep]
      exact ⟨cl, hSome, rfl, rfl, fun hOld => by simp [hClNone] at hOld⟩
    | true =>
      rw [FreeDispatch.refreshModels_assign]
      have hFold : ∀ (slots : List (Fin Acorn.FeatureConstants.skillCount))
          (targets : Vector (Assignment config) Acorn.FeatureConstants.skillCount)
          (cur : FreeDispatch interface.symbols interface.actions config criterion dimension
            interface.signals (EndingPayload (profile.mode != .frozen)))
          (c0 : Closing interface.actions config criterion dimension interface.layout
            (EndingPayload (profile.mode != .frozen))),
          cur.closing = some c0 →
          (c0.oldOwner.isSome = true →
            (cur.lifecycle.consumers.skills.get c0.slot).following = none) →
          ∃ c1, (slots.foldl (fun st sl => st.install sl targets[sl.val]) cur).closing = some c1 ∧
            c1.slot = c0.slot ∧ c1.activation = c0.activation ∧
            (c1.oldOwner.isSome = true →
              ((slots.foldl (fun st sl => st.install sl targets[sl.val])
                cur).lifecycle.consumers.skills.get c0.slot).following = none) := by
        intro slots targets
        induction slots with
        | nil => intro cur c0 hC hFol; exact ⟨c0, hC, rfl, rfl, hFol⟩
        | cons sl rest ih =>
          intro cur c0 hC hFol
          simp only [List.foldl_cons]
          unfold FreeDispatch.install
          dsimp only
          split
          · exact ih _ c0 (by simp [hC]) (fun hOld => by
              have hBase := hFol hOld
              by_cases hEq : sl.val = c0.slot.val
              · have hSl : sl = c0.slot := Fin.ext hEq
                subst hSl
                simpa [vec_get_eq] using hBase
              · simpa [vec_get_eq, Vector.getElem_set_ne sl.isLt c0.slot.isLt hEq] using hBase)
          · by_cases hEq : c0.slot = sl
            · subst hEq
              let c0' := { c0 with oldOwner := some (c0.oldOwner.getD
                cur.lifecycle.consumers.skills[c0.slot.val]) }
              have hC' : (Option.map (fun ending =>
                  if ending.slot == c0.slot then
                    { ending with oldOwner := some (ending.oldOwner.getD
                        cur.lifecycle.consumers.skills[c0.slot.val]) }
                  else ending) cur.closing) = some c0' := by
                simp [c0', hC]
              exact ih _ c0' hC' (fun _ => by simp [c0', vec_get_eq, Skill.initial])
            · have hNeVal : sl.val ≠ c0.slot.val := fun h => hEq (Fin.ext h.symm)
              have hC' : (Option.map (fun ending =>
                  if ending.slot == sl then
                    { ending with oldOwner := some (ending.oldOwner.getD
                        cur.lifecycle.consumers.skills[sl.val]) }
                  else ending) cur.closing) = some c0 := by
                simp [hC, hEq]
              exact ih _ c0 hC' (fun hOld => by
                simpa [vec_get_eq, Vector.getElem_set_ne sl.isLt c0.slot.isLt hNeVal] using
                  hFol hOld)
      obtain ⟨c1, hC1, hSl, hAct, hFol⟩ := hFold _ _ fd cl hSome
        (fun hOld => by simp [hClNone] at hOld)
      refine ⟨c1, hC1, hSl, hAct, fun hOld => ?_⟩
      simp only [vec_get_eq, FreeDispatch.rerankModels_skill]
      exact hFol hOld
  exact ⟨⟨hCrit.1, hCrit.2, rfl, rfl⟩, rfl, rfl, hStr.2, fun slot => hStr.1 slot,
    fun hNone => hClosingNone profile.ranksSubtasks hNone,
    fun cl hSome => hClosingSome profile.ranksSubtasks cl hSome (hOldNone cl hSome)⟩

private theorem planFree_structure
    (s : TemporalControl interface profile config criterion dimension)
    (sel : PlanningSelection) (features : SwiftTd.ActiveSet dimension) :
    let p := s.planFree (planningBoundary sel) features
    KeepsCore p s ∧
    p.runtime.lifecycle.consumers.skills = s.runtime.lifecycle.consumers.skills ∧
    p.gap = s.gap ∧
    p.activeSlot = s.activeSlot ∧
    (sel = .none ∨ profile.mode = .frozen →
      p.runtime.lifecycle.consumers.metaController = s.runtime.lifecycle.consumers.metaController ∧
      p.runtime.references.recent = s.runtime.references.recent) ∧
    (sel = .expectation → profile.mode ≠ .frozen →
      MetaPlanStep (wordActions := interface.actions) (fConfig := config)
        (discounts := interface.layout)
        features s.runtime.references.recent.selected s.average.rate
        s.runtime.lifecycle.consumers.metaController
        p.runtime.lifecycle.consumers.metaController) := by
  refine ⟨KeepsCore.refl _, rfl, rfl, rfl, ?_, ?_⟩
  · intro hInact
    unfold TemporalControl.planFree
    dsimp only
    rcases hInact with rfl | hF
    · split <;> exact ⟨rfl, rfl⟩
    · simp [hF]
  · intro hExp hNf
    subst hExp
    unfold TemporalControl.planFree
    dsimp only
    have nf : (profile.mode == .frozen) = false := by simp [hNf]
    simp only [nf, Bool.false_eq_true, ↓reduceIte]
    exact ⟨s.runtime.lifecycle.consumers.skills, s.metaRate,
      planningBoundary_expectation_six_calls
        ⟨s.runtime.lifecycle.consumers.metaController, s.runtime.references.modelPredictions,
          s.runtime.references.planningSteps, s.runtime.references.planningErrors,
          s.runtime.references.recent⟩
        s.runtime.lifecycle.consumers.skills features s.average.rate s.metaRate⟩

private theorem settleFollowing_coupled
    (sk : Skill interface.actions config criterion dimension interface.layout)
    (value : ValueFunction criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (pot : Potential) (goal : Bool) (est reward : Binary32) (rate : ConsumerRate)
    (gain : RewardRate) :
    let settled := sk.settleFollowing (modelOperations criterion dimension) value features pot goal
      est rate reward gain
    (sk.following = none → settled = sk) ∧
    (∀ f, sk.following = some f →
      DirectPolicyOp features reward gain sk.policy settled.policy ∧
      (f.live = true → DirectModelOp features reward sk.model settled.model) ∧
      (f.live = false → settled.model = sk.model)) := by
  refine ⟨fun hNone => by simp [Skill.settleFollowing_def, hNone], fun f hFol => ?_⟩
  rw [Skill.settleFollowing_def, hFol]
  dsimp only
  cases hDec : sk.decideOption f.activation features pot goal est rate with
  | continuing next =>
    have hFrame := sk.decide_frame f.activation features pot goal est rate next hDec
    refine ⟨?_, fun hLive => ?_, fun hUnlive => ?_⟩
    · exact DirectPolicyOp.settleStop sk.policy next.policy pot f.previous
    · simp only [hLive, ↓reduceIte]
      exact DirectModelOp.step sk.model f.age
    · simp only [hUnlive, Bool.false_eq_true, ↓reduceIte]
  | ending reason =>
    rw [Skill.stopFollowing_def]
    refine ⟨DirectPolicyOp.stopFollowing sk.policy _ f.previous, fun hLive => ?_, fun hUnlive => ?_⟩
    · simp only [hLive, ↓reduceIte]
      exact DirectModelOp.stop sk.model value
    · simp only [hUnlive, Bool.false_eq_true, ↓reduceIte]

private theorem closeOption_coupled
    (s : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension)
    (cl : Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen)))
    (reward term : Binary32) :
    let res := s.closeOption (modelOperations criterion dimension) features cl reward term
    KeepsCore res.1 s ∧
    res.1.runtime.references.recent = s.runtime.references.recent ∧
    res.1.gap = s.gap ∧
    res.1.runtime.lifecycle.consumers.metaController =
      s.runtime.lifecycle.consumers.metaController ∧
    (∀ slot,
      ((res.1.runtime.lifecycle.consumers.skills.get slot).following =
        (s.runtime.lifecycle.consumers.skills.get slot).following) ∧
      (cl.oldOwner.isSome = true ∨ cl.slot ≠ slot ∨ profile.mode = .frozen →
        res.1.runtime.lifecycle.consumers.skills.get slot =
          s.runtime.lifecycle.consumers.skills.get slot) ∧
      (cl.oldOwner = none → cl.slot = slot → profile.mode ≠ .frozen →
        DirectPolicyOp features reward s.average.rate
          (s.runtime.lifecycle.consumers.skills.get slot).policy
          (res.1.runtime.lifecycle.consumers.skills.get slot).policy ∧
        DirectModelOp features reward
          (s.runtime.lifecycle.consumers.skills.get slot).model
          (res.1.runtime.lifecycle.consumers.skills.get slot).model)) := by
  have hEq := s.closeOption_eq (modelOperations criterion dimension) features cl reward term
  cases hOld : cl.oldOwner with
  | some owner =>
    have hSame : (s.closeOption (modelOperations criterion dimension) features cl reward term).1 =
        s := by rw [hEq, hOld]
    refine ⟨by rw [hSame]; exact KeepsCore.refl _, by rw [hSame], by rw [hSame], by rw [hSame],
      fun slot => ⟨by rw [hSame], fun _ => by rw [hSame], fun hNone => by cases hNone⟩⟩
  | none =>
    have hStep : (s.closeOption (modelOperations criterion dimension) features cl reward term).1 =
        s.withSkill cl.slot
          ((s.runtime.lifecycle.consumers.skills.get cl.slot).endTemporal
            (modelOperations criterion dimension) s.valueFunction features cl.activation reward
            term s.average.rate) := by
      rw [hEq, hOld]
      rfl
    refine ⟨by rw [hStep]; exact ⟨rfl, rfl, rfl, rfl⟩,
      by rw [hStep]; rfl, by rw [hStep]; rfl, by rw [hStep]; rfl,
      fun slot => ?_⟩
    by_cases hSl : cl.slot = slot
    · subst hSl
      have hGet :
          ((s.closeOption (modelOperations criterion dimension) features cl reward
            term).1.runtime.lifecycle.consumers.skills.get cl.slot) =
          (s.runtime.lifecycle.consumers.skills.get cl.slot).endTemporal
            (modelOperations criterion dimension) s.valueFunction features cl.activation reward
            term s.average.rate := by
        rw [hStep]
        simp [TemporalControl.withSkill, vec_get_eq]
      rw [hGet, Skill.endTemporal_def, Skill.terminateOption_def]
      by_cases hF : profile.mode = .frozen
      · have hFb : (profile.mode != .frozen) = false := by simp [hF]
        simp only [OptionActivation.learning, hFb, Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, fun _ => trivial, fun _ _ hNf => absurd hF hNf⟩
      · have hNf : (profile.mode != .frozen) = true := by simp [hF]
        simp only [OptionActivation.learning, hNf, ↓reduceIte]
        refine ⟨trivial, ?_, fun _ _ _ => ?_⟩
        · rintro (hO | hNe | hF')
          · cases hO
          · exact absurd rfl hNe
          · exact absurd hF' hF
        · exact ⟨DirectPolicyOp.terminal _ _ _, DirectModelOp.terminal _ _⟩
    · have hNeVal : cl.slot.val ≠ slot.val := fun h => hSl (Fin.ext h)
      have hGet :
          ((s.closeOption (modelOperations criterion dimension) features cl reward
            term).1.runtime.lifecycle.consumers.skills.get slot) =
          s.runtime.lifecycle.consumers.skills.get slot := by
        rw [hStep]
        simp [TemporalControl.withSkill, vec_get_eq,
          Vector.getElem_set_ne cl.slot.isLt slot.isLt hNeVal]
      exact ⟨by rw [hGet], fun _ => hGet, fun _ hEq => absurd hEq hSl⟩

private theorem phase2_skill_coupled
    (mid : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (obs : Frame interface) (reward : Binary32)
    (goal : Bool) (decision : TemporalDecision interface.actions)
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    let after := mid.learn features obs reward goal decision
    let midSk := mid.runtime.lifecycle.consumers.skills.get slot
    let afterSk := after.runtime.lifecycle.consumers.skills.get slot
    let p2 := phase2SkillFlags mid features obs.declared slot
    (p2.1 = false → SameControllerWeights afterSk.policy midSk.policy) ∧
    (p2.1 = true → ∃ p', DirectPolicyOp features reward mid.average.rate midSk.policy p' ∧
      SameControllerWeights afterSk.policy p') ∧
    (p2.2 = false → SameModelWeights afterSk.model midSk.model) ∧
    (p2.2 = true → ∃ m', DirectModelOp features reward midSk.model m' ∧
      SameModelWeights afterSk.model m') := by
  have hAfterSkills :
      (mid.learn features obs reward goal decision).runtime.lifecycle.consumers.skills =
        (mid.followOptions (modelOperations criterion dimension) features obs.declared reward
          goal decision).runtime.lifecycle.consumers.skills := by
    unfold TemporalControl.learn
    dsimp only
    rw [TemporalControl.finish_skills]
    cases mid.takeoverValue features obs.declared goal decision with
    | none => rfl
    | some v => rw [TemporalControl.closeSpan_eq]; rfl
  dsimp only
  rw [hAfterSkills]
  unfold phase2SkillFlags
  rw [TemporalControl.followOptions_eq]
  by_cases hCond : (profile.usesHierarchy && profile.mode != .frozen) = true
  · simp only [hCond, ↓reduceIte, Bool.true_and, vec_get_eq, Vector.getElem_mapFinIdx]
    by_cases hAct : mid.activeSlot = some slot
    · have hBeq : (mid.activeSlot == some slot) = true := by simp [hAct]
      have hBne : (mid.activeSlot != some slot) = false := by simp [hAct]
      simp only [hBeq, hBne, Bool.false_eq_true, ↓reduceIte, followSlot_executing_clears_only]
      exact ⟨fun _ => SameControllerWeights.refl _, (fun h => by cases h),
        fun _ => SameModelWeights.refl _, (fun h => by cases h)⟩
    · have hBeq : (mid.activeSlot == some slot) = false :=
        Bool.eq_false_iff.mpr fun h => hAct (beq_iff_eq.mp h)
      have hBne : (mid.activeSlot != some slot) = true := by simp [hAct]
      simp only [hBeq, hBne, ↓reduceIte, followSlot_def, Bool.false_eq_true]
      cases hPot : (mid.runtime.lifecycle.consumers.skills.get slot).interest.potential features
          obs.declared with
      | none =>
        exact ⟨fun _ => SameControllerWeights.refl _, (fun h => by cases h),
          fun _ => SameModelWeights.refl _, (fun h => by cases h)⟩
      | some pot =>
        dsimp only
        cases hFol : (mid.runtime.lifecycle.consumers.skills.get slot).following with
        | none =>
          have hStart := followSlot_unlinked_preserves_weights mid.valueFunction features
            obs.declared goal (mid.stoppingEstimate decision) mid.skillRate decision.action
            decision.probabilities reward mid.average.rate false
            (mid.runtime.lifecycle.consumers.skills.get slot) hFol
          rw [followSlot_def] at hStart
          simp only [Bool.false_eq_true, ↓reduceIte, hPot] at hStart
          exact ⟨fun _ => hStart.1, (fun h => by cases h),
            fun _ => hStart.2, (fun h => by cases h)⟩
        | some f =>
          dsimp only
          cases hDec : (mid.runtime.lifecycle.consumers.skills.get slot).decideOption f.activation
              features pot goal (mid.stoppingEstimate decision) mid.skillRate with
          | continuing next =>
            have hFrame := (mid.runtime.lifecycle.consumers.skills.get slot).decide_frame
              f.activation features pot goal (mid.stoppingEstimate decision) mid.skillRate next hDec
            refine ⟨(fun h => by cases h), fun _ => ?_, fun hUnlive => ?_, fun hLive => ?_⟩
            · rw [Skill.followTemporal_def, ← vec_get_eq, hFol]
              dsimp only
              rw [hDec]
              exact ⟨_, DirectPolicyOp.backupStep _ next.policy decision.action pot f.previous,
                SameControllerWeights.refl _⟩
            · exact skill_followTemporal_continuing_unlive_preserves_model_weights
                (mid.runtime.lifecycle.consumers.skills.get slot) mid.valueFunction features pot
                goal (mid.stoppingEstimate decision) mid.skillRate decision.action
                decision.probabilities reward mid.average.rate f next hFol hUnlive hDec
            · rw [Skill.followTemporal_def, ← vec_get_eq, hFol]
              dsimp only
              rw [hDec]
              simp only [hLive, ↓reduceIte, Bool.not_true, Bool.and_false, Bool.false_eq_true]
              exact ⟨_, DirectModelOp.step _ f.age, SameModelWeights.refl _⟩
          | ending reason =>
            have hStopW := skill_followTemporal_ending_no_second_weight_update
              (mid.runtime.lifecycle.consumers.skills.get slot) mid.valueFunction features pot
              goal (mid.stoppingEstimate decision) mid.skillRate decision.action
              decision.probabilities reward mid.average.rate f reason hFol hDec
            refine ⟨(fun h => by cases h), fun _ => ?_, fun hUnlive => ?_, fun hLive => ?_⟩
            · refine ⟨_, ?_, hStopW.1⟩
              rw [Skill.stopFollowing_def]
              exact DirectPolicyOp.stopFollowing _ _ f.previous
            · have hUnl :
                  ((mid.runtime.lifecycle.consumers.skills.get slot).stopFollowing
                    (modelOperations criterion dimension) mid.valueFunction features f pot
                    (mid.stoppingEstimate decision) reward mid.average.rate).model =
                  (mid.runtime.lifecycle.consumers.skills.get slot).model := by
                rw [Skill.stopFollowing_def]
                simp [hUnlive]
              exact hUnl ▸ hStopW.2
            · refine ⟨_, ?_, hStopW.2⟩
              rw [Skill.stopFollowing_def]
              simp only [hLive, ↓reduceIte]
              exact DirectModelOp.stop _ mid.valueFunction
  · have hCondF : (profile.usesHierarchy && profile.mode != .frozen) = false :=
      Bool.eq_false_iff.mpr hCond
    simp only [hCondF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun _ => SameControllerWeights.refl _, (fun h => by cases h),
      fun _ => SameModelWeights.refl _, (fun h => by cases h)⟩

private def Phase1SkillSpec
    (features : SwiftTd.ActiveSet dimension) (reward : Binary32) (gain : RewardRate)
    (before mid : TemporalControl interface profile config criterion dimension)
    (p1 : Bool × Bool) (slot : Fin Acorn.FeatureConstants.skillCount) : Prop :=
  let bSk := before.runtime.lifecycle.consumers.skills.get slot
  let mSk := mid.runtime.lifecycle.consumers.skills.get slot
  (p1 = (false, false) ∧ PolicyRefreshStep bSk.policy mSk.policy ∧
      ModelRefreshStep bSk.model mSk.model) ∨
    ((mid.activeSlot = some slot ∨ mSk.following = none ∨
        profile.mode = .frozen ∨ profile.usesHierarchy = false) ∧
      (p1.1 = false → ZeroPolicyUpdate bSk.policy mSk.policy) ∧
      (p1.1 = true → SinglePolicyUpdate features reward gain bSk.policy mSk.policy) ∧
      (p1.2 = false → ZeroModelUpdate bSk.model mSk.model) ∧
      (p1.2 = true → SingleModelUpdate features reward bSk.model mSk.model))

private def Phase1MetaSpec (order : StepOrder) (planning : PlanningSelection)
    (features : SwiftTd.ActiveSet dimension) (reward : Binary32)
    (before mid : TemporalControl interface profile config criterion dimension)
    (decision : TemporalDecision interface.actions) : Prop :=
  let bMeta := before.runtime.lifecycle.consumers.metaController
  let mMeta := mid.runtime.lifecycle.consumers.metaController
  let query := before.runtime.references.recent.selected
  let gain := before.average.rate
  (decision.metaDecision.isSome = false →
    mMeta = bMeta ∧
    (profile.usesHierarchy = true → profile.mode ≠ .frozen →
      decision.source = .explorationContinuation → decision.ended.isSome = true →
      mid.gap = before.gap.accumulate reward criterion.rule.gamma)) ∧
  (decision.metaDecision.isSome = true →
    decision.source ≠ .explorationContinuation ∧
    (profile.mode = .frozen → MetaRefreshStep bMeta mMeta) ∧
    (profile.mode ≠ .frozen →
      profile.usesHierarchy = true ∧
      (planning = .none →
        ∃ mRef, MetaRefreshStep bMeta mRef ∧
          DirectMetaOp features before.gap reward gain mRef mMeta) ∧
      (planning = .expectation →
        ∃ mRef mMid, MetaRefreshStep bMeta mRef ∧
        match order with
        | .learnThenAct =>
          MetaPlanStep (wordActions := interface.actions) (fConfig := config)
            (discounts := interface.layout) features query gain mRef mMid ∧
          DirectMetaOp features before.gap reward gain mMid mMeta
        | .planAfterAct | .actThenLearn =>
          DirectMetaOp features before.gap reward gain mRef mMid ∧
          MetaPlanStep (wordActions := interface.actions) (fConfig := config)
            (discounts := interface.layout) features query gain mMid mMeta)))

private theorem compose_skill_phases
    (before mid : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (obs : Frame interface) (reward : Binary32)
    (goal : Bool) (decision : TemporalDecision interface.actions)
    (p1 : Bool × Bool) (slot : Fin Acorn.FeatureConstants.skillCount)
    (hCore : KeepsCore mid before)
    (hP1 : Phase1SkillSpec features reward before.average.rate before mid p1 slot) :
    let after := mid.learn features obs reward goal decision
    let bSk := before.runtime.lifecycle.consumers.skills.get slot
    let aSk := after.runtime.lifecycle.consumers.skills.get slot
    let p2 := phase2SkillFlags mid features obs.declared slot
    let flags := (p1.1 || p2.1, p1.2 || p2.2)
    (flags.1 = false → ZeroPolicyUpdate bSk.policy aSk.policy) ∧
    (flags.1 = true →
      SinglePolicyUpdate features reward before.average.rate bSk.policy aSk.policy) ∧
    (flags.2 = false → ZeroModelUpdate bSk.model aSk.model) ∧
    (flags.2 = true → SingleModelUpdate features reward bSk.model aSk.model) := by
  have hP2 := phase2_skill_coupled mid features obs reward goal decision slot
  rw [hCore.2.2.2] at hP2
  rcases hP1 with ⟨hP1F, hRefPol, hRefMod⟩ | ⟨hNoP2, hPol0, hPol1, hMod0, hMod1⟩
  · simp only [hP1F, Bool.false_or]
    refine ⟨fun h0 => ⟨_, hRefPol, hP2.1 h0⟩, fun h1 => ?_,
      fun h0 => ⟨_, hRefMod, hP2.2.2.1 h0⟩, fun h1 => ?_⟩
    · obtain ⟨p', hOp, hW⟩ := hP2.2.1 h1
      exact ⟨_, p', p', hRefPol, hOp, .refl p', hW⟩
    · obtain ⟨m', hOp, hW⟩ := hP2.2.2.2 h1
      exact ⟨_, m', m', hRefMod, hOp, .refl m', hW⟩
  · have hP2Zero : phase2SkillFlags mid features obs.declared slot = (false, false) := by
      unfold phase2SkillFlags
      rcases hNoP2 with hAct | hFol | hF | hH
      · simp [hAct]
      · split
        · simp [hFol]
        · rfl
      · simp [hF]
      · simp [hH]
    have hWPol : SameControllerWeights
        ((mid.learn features obs reward goal decision).runtime.lifecycle.consumers.skills.get
          slot).policy
        (mid.runtime.lifecycle.consumers.skills.get slot).policy :=
      hP2.1 (by simp [hP2Zero])
    have hWMod : SameModelWeights
        ((mid.learn features obs reward goal decision).runtime.lifecycle.consumers.skills.get
          slot).model
        (mid.runtime.lifecycle.consumers.skills.get slot).model :=
      hP2.2.2.1 (by simp [hP2Zero])
    simp only [hP2Zero, Bool.or_false]
    refine ⟨fun h0 => ?_, fun h1 => ?_, fun h0 => ?_, fun h1 => ?_⟩
    · obtain ⟨q1, hR, hW⟩ := hPol0 h0
      exact ⟨q1, hR, hWPol.trans hW⟩
    · obtain ⟨q1, q2, q3, hR1, hOp, hR2, hW⟩ := hPol1 h1
      exact ⟨q1, q2, q3, hR1, hOp, hR2, hWPol.trans hW⟩
    · obtain ⟨m1, hR, hW⟩ := hMod0 h0
      exact ⟨m1, hR, hWMod.trans hW⟩
    · obtain ⟨m1, m2, m3, hR1, hOp, hR2, hW⟩ := hMod1 h1
      exact ⟨m1, m2, m3, hR1, hOp, hR2, hWMod.trans hW⟩

private theorem dispatchMeta_phase1
    (before drawnState : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (reward : Binary32) (goal : Bool) (md : PolicyDecision metaCount) (ended : Option EndEvent)
    (next : TemporalControl interface profile config criterion dimension)
    (decision : TemporalDecision interface.actions)
    (closedSlot : Option (Fin Acorn.FeatureConstants.skillCount))
    (hCore : KeepsCore drawnState before)
    (hGap : profile.mode ≠ .frozen →
      drawnState.gap = before.gap.accumulate reward criterion.rule.gamma)
    (hClosedSpec : ∀ slot,
      let bSk := before.runtime.lifecycle.consumers.skills.get slot
      let dSk := drawnState.runtime.lifecycle.consumers.skills.get slot
      (closedSlot ≠ some slot →
        PolicyRefreshStep bSk.policy dSk.policy ∧ ModelRefreshStep bSk.model dSk.model) ∧
      (closedSlot = some slot →
        profile.mode ≠ .frozen ∧
        dSk.following = none ∧
        SinglePolicyUpdate features reward before.average.rate bSk.policy dSk.policy ∧
        SingleModelUpdate features reward bSk.model dSk.model))
    (hExec : drawnState.dispatchMeta (modelOperations criterion dimension) features declared
      reward goal md ended = some (next, decision)) :
    KeepsCore next before ∧
    next.runtime.references.recent = drawnState.runtime.references.recent ∧
    decision.metaDecision = some md ∧
    decision.source ≠ .explorationContinuation ∧
    (profile.mode = .frozen →
      next.runtime.lifecycle.consumers.metaController =
        drawnState.runtime.lifecycle.consumers.metaController) ∧
    (profile.mode ≠ .frozen →
      DirectMetaOp features before.gap reward before.average.rate
        drawnState.runtime.lifecycle.consumers.metaController
        next.runtime.lifecycle.consumers.metaController) ∧
    ∀ slot,
      let closedHere : Bool := closedSlot == some slot
      let settledHere : Bool × Bool :=
        if profile.mode != .frozen then
          match skillOfMeta md.action with
          | some startSlot =>
            if startSlot == slot then
              let sk := drawnState.runtime.lifecycle.consumers.skills.get slot
              match sk.interest.potential features declared, sk.following with
              | some _, some f => (true, f.live)
              | _, _ => (false, false)
            else (false, false)
          | none => (false, false)
        else (false, false)
      Phase1SkillSpec features reward before.average.rate before next
        (closedHere || settledHere.1, closedHere || settledHere.2) slot := by
  rw [TemporalControl.dispatchMeta_eq] at hExec
  set learned := drawnState.learnMeta features md
  have hLmCore : KeepsCore learned before := by
    change KeepsCore (drawnState.learnMeta features md) before
    rw [TemporalControl.learnMeta_eq]
    split <;> exact hCore
  have hLmRec : learned.runtime.references.recent = drawnState.runtime.references.recent := by
    change (drawnState.learnMeta features md).runtime.references.recent = _
    rw [TemporalControl.learnMeta_eq]
    split <;> rfl
  have hLmSkills : learned.runtime.lifecycle.consumers.skills =
      drawnState.runtime.lifecycle.consumers.skills := by
    change (drawnState.learnMeta features md).runtime.lifecycle.consumers.skills = _
    rw [TemporalControl.learnMeta_eq]
    split <;> rfl
  have hLmMetaF : profile.mode = .frozen →
      learned.runtime.lifecycle.consumers.metaController =
        drawnState.runtime.lifecycle.consumers.metaController := by
    intro hF
    change (drawnState.learnMeta features md).runtime.lifecycle.consumers.metaController = _
    rw [TemporalControl.learnMeta_eq]
    simp [hF]
  have hLmMetaA : profile.mode ≠ .frozen →
      DirectMetaOp features before.gap reward before.average.rate
        drawnState.runtime.lifecycle.consumers.metaController
        learned.runtime.lifecycle.consumers.metaController := by
    intro hNf
    change DirectMetaOp features before.gap reward before.average.rate _
      (drawnState.learnMeta features md).runtime.lifecycle.consumers.metaController
    rw [TemporalControl.learnMeta_eq]
    have nf : (profile.mode == .frozen) = false := by simp [hNf]
    simp only [nf, Bool.false_eq_true, ↓reduceIte, hGap hNf, hCore.2.2.2]
    exact DirectMetaOp.policyStep _ md
  cases hMeta : skillOfMeta md.action with
  | none =>
    simp only [hMeta, pure, Option.some.injEq] at hExec
    obtain ⟨hNext, hDec⟩ := Prod.mk.inj hExec
    refine ⟨by rw [← hNext]; exact hLmCore, by rw [← hNext]; exact hLmRec,
      by rw [← hDec],
      by rw [← hDec]; dsimp only [TemporalControl.choosePrimitive]; split <;> decide,
      fun hF => by rw [← hNext]; exact hLmMetaF hF,
      fun hNf => by rw [← hNext]; exact hLmMetaA hNf, fun slot => ?_⟩
    have hSkEq : next.runtime.lifecycle.consumers.skills.get slot =
        drawnState.runtime.lifecycle.consumers.skills.get slot := by
      rw [← hNext]
      simp [TemporalControl.withPhase, vec_get_eq, hLmSkills]
    by_cases hCl : closedSlot = some slot
    · have hBeq : (closedSlot == some slot) = true := by simp [hCl]
      obtain ⟨_, hFol, hPol, hMod⟩ := (hClosedSpec slot).2 hCl
      simp only [hBeq]
      right
      rw [hSkEq]
      exact ⟨Or.inr (Or.inl hFol), (fun h => by cases h), fun _ => hPol,
        (fun h => by cases h), fun _ => hMod⟩
    · have hBeq : (closedSlot == some slot) = false :=
        Bool.eq_false_iff.mpr fun h => hCl (beq_iff_eq.mp h)
      obtain ⟨hPol, hMod⟩ := (hClosedSpec slot).1 hCl
      simp only [hBeq]
      left
      rw [hSkEq]
      exact ⟨by simp, hPol, hMod⟩
  | some startSlot =>
    simp only [hMeta] at hExec
    cases hPot : (learned.runtime.lifecycle.consumers.skills.get startSlot).interest.potential
        features declared with
    | none => simp [hPot, bind, Option.bind] at hExec
    | some pot =>
      simp only [hPot, bind, Option.bind, pure, Option.some.injEq] at hExec
      obtain ⟨hNext, hDec⟩ := Prod.mk.inj hExec
      let settled0 := (learned.runtime.lifecycle.consumers.skills.get startSlot).settleTemporal
        (modelOperations criterion dimension) learned.valueFunction features pot goal
        (comparisonValue criterion md.snapshot) learned.skillRate reward learned.average.rate
        (profile.mode != .frozen)
      let begun0 := settled0.beginTemporal (modelOperations criterion dimension) features pot
        (profile.mode != .frozen) learned.skillRate
      let stepRes := (learned.withSkill startSlot begun0.1).stepOption
        (modelOperations criterion dimension) startSlot begun0.2.1 begun0.2.2 reward
        md.snapshot.values (some md) true ended
      have hNextEq : next = stepRes.1 := hNext.symm
      have hDecEq : decision = stepRes.2 := hDec.symm
      have hStepCore : KeepsCore next before := by
        rw [hNextEq]
        change KeepsCore ((learned.withSkill startSlot begun0.1).stepOption _ _ _ _ _ _ _ _ _).1 _
        rw [TemporalControl.stepOption_eq]
        exact hLmCore
      have hStepRec : next.runtime.references.recent =
          drawnState.runtime.references.recent := by
        rw [hNextEq]
        change ((learned.withSkill startSlot begun0.1).stepOption
          _ _ _ _ _ _ _ _ _).1.runtime.references.recent = _
        rw [TemporalControl.stepOption_eq]
        exact hLmRec
      have hStepMeta : next.runtime.lifecycle.consumers.metaController =
          learned.runtime.lifecycle.consumers.metaController := by
        rw [hNextEq]
        change ((learned.withSkill startSlot begun0.1).stepOption
          _ _ _ _ _ _ _ _ _).1.runtime.lifecycle.consumers.metaController = _
        rw [TemporalControl.stepOption_eq]
        rfl
      have hStepActive : next.activeSlot = some startSlot := by
        rw [hNextEq]
        change ((learned.withSkill startSlot begun0.1).stepOption
          _ _ _ _ _ _ _ _ _).1.activeSlot = _
        rw [TemporalControl.stepOption_eq]
        exact Occupancy.afterOption_executing startSlot _ _
      have hDecMeta : decision.metaDecision = some md := by
        rw [hDecEq]
        change ((learned.withSkill startSlot begun0.1).stepOption
          _ _ _ _ _ _ _ _ _).2.metaDecision = _
        rw [TemporalControl.stepOption_eq]
      have hDecSrc : decision.source ≠ .explorationContinuation := by
        rw [hDecEq]
        change ((learned.withSkill startSlot begun0.1).stepOption
          _ _ _ _ _ _ _ _ _).2.source ≠ _
        rw [TemporalControl.stepOption_eq]
        intro h; cases h
      refine ⟨hStepCore, hStepRec, hDecMeta, hDecSrc,
        fun hF => hStepMeta.trans (hLmMetaF hF),
        fun hNf => hStepMeta ▸ hLmMetaA hNf,
        fun slot => ?_⟩
      by_cases hStart : startSlot = slot
      · subst hStart
        have hBeqS : (startSlot == startSlot) = true := beq_self_eq_true _
        have hSkEq : (learned.runtime.lifecycle.consumers.skills.get startSlot) =
            drawnState.runtime.lifecycle.consumers.skills.get startSlot := by
          simp [vec_get_eq, hLmSkills]
        have hPotD : (drawnState.runtime.lifecycle.consumers.skills.get
            startSlot).interest.potential features declared = some pot := by
          rw [← hSkEq]; exact hPot
        let settledD := (drawnState.runtime.lifecycle.consumers.skills.get
          startSlot).settleTemporal (modelOperations criterion dimension)
          learned.valueFunction features pot goal (comparisonValue criterion md.snapshot)
          learned.skillRate reward before.average.rate (profile.mode != .frozen)
        let begunD := settledD.beginTemporal (modelOperations criterion dimension) features pot
          (profile.mode != .frozen) learned.skillRate
        have hEqB : begun0 = begunD := by
          unfold begun0 settled0 begunD settledD
          rw [hLmSkills, hLmCore.2.2.2]
        have hAfterSk :
            next.runtime.lifecycle.consumers.skills.get startSlot =
            (begunD.1.stepTemporal (modelOperations criterion dimension) begunD.2.1 begunD.2.2
              reward before.average.rate learned.runtime.references.rng).1 := by
          rw [hNextEq]
          change ((learned.withSkill startSlot begun0.1).stepOption
            _ _ _ _ _ _ _ _ _).1.runtime.lifecycle.consumers.skills.get startSlot = _
          rw [TemporalControl.stepOption_eq, hEqB]
          dsimp only [TemporalControl.withPhase, TemporalControl.withSkill]
          simp only [vec_get_eq, Vector.getElem_set_self, hLmCore.2.2.2]
        have hBegunW := skill_begin_then_stepTemporal_preserves_weights settledD
          features pot (profile.mode != .frozen) learned.skillRate reward before.average.rate
          learned.runtime.references.rng
        by_cases hCl : closedSlot = some startSlot
        · obtain ⟨_, hFolNone, hPol1, hMod1⟩ := (hClosedSpec startSlot).2 hCl
          have hBeqCl : (closedSlot == some startSlot) = true := by simp [hCl]
          have hSettleId : settledD =
              drawnState.runtime.lifecycle.consumers.skills.get startSlot := by
            unfold settledD
            rw [Skill.settleTemporal_def]
            split
            · exact (settleFollowing_coupled _ _ _ _ _ _ _ _ _).1 hFolNone
            · rfl
          simp only [hBeqCl, hBeqS, hPotD, hFolNone, Bool.true_or]
          right
          refine ⟨Or.inl hStepActive, (fun h => by cases h), fun _ => ?_,
            (fun h => by cases h), fun _ => ?_⟩
          · obtain ⟨p1, p2, p3, hr1, hop, hr2, hw⟩ := hPol1
            refine ⟨p1, p2, p3, hr1, hop, hr2, ?_⟩
            rw [hAfterSk]
            exact hBegunW.1.trans (by rw [hSettleId]; exact hw)
          · obtain ⟨m1, m2, m3, hr1, hop, hr2, hw⟩ := hMod1
            refine ⟨m1, m2, m3, hr1, hop, hr2, ?_⟩
            rw [hAfterSk]
            exact hBegunW.2.trans (by rw [hSettleId]; exact hw)
        · obtain ⟨hRefPol, hRefMod⟩ := (hClosedSpec startSlot).1 hCl
          have hBeqCl : (closedSlot == some startSlot) = false :=
            Bool.eq_false_iff.mpr fun h => hCl (beq_iff_eq.mp h)
          simp only [hBeqCl, hBeqS, hPotD, Bool.false_or]
          by_cases hF : profile.mode = .frozen
          · have hFb : (profile.mode != .frozen) = false := by simp [hF]
            simp only [hFb, Bool.false_eq_true, ↓reduceIte]
            have hSettleId : settledD =
                drawnState.runtime.lifecycle.consumers.skills.get startSlot := by
              unfold settledD
              rw [Skill.settleTemporal_def]
              simp only [hFb, Bool.false_eq_true, ↓reduceIte]
            right
            refine ⟨Or.inl hStepActive, fun _ => ?_, (fun h => by cases h),
              fun _ => ?_, (fun h => by cases h)⟩
            · refine ⟨_, hRefPol, ?_⟩
              rw [hAfterSk]
              exact hBegunW.1.trans (by rw [hSettleId]; exact SameControllerWeights.refl _)
            · refine ⟨_, hRefMod, ?_⟩
              rw [hAfterSk]
              exact hBegunW.2.trans (by rw [hSettleId]; exact SameModelWeights.refl _)
          · have hNf : (profile.mode != .frozen) = true := by simp [hF]
            simp only [hNf, ↓reduceIte]
            cases hFol :
                (drawnState.runtime.lifecycle.consumers.skills.get startSlot).following with
            | none =>
              have hSettleId : settledD =
                  drawnState.runtime.lifecycle.consumers.skills.get startSlot := by
                unfold settledD
                rw [Skill.settleTemporal_def]
                simp only [hNf, ↓reduceIte]
                exact (settleFollowing_coupled _ _ _ _ _ _ _ _ _).1 hFol
              right
              refine ⟨Or.inl hStepActive, fun _ => ?_, (fun h => by cases h),
                fun _ => ?_, (fun h => by cases h)⟩
              · refine ⟨_, hRefPol, ?_⟩
                rw [hAfterSk]
                exact hBegunW.1.trans (by rw [hSettleId]; exact SameControllerWeights.refl _)
              · refine ⟨_, hRefMod, ?_⟩
                rw [hAfterSk]
                exact hBegunW.2.trans (by rw [hSettleId]; exact SameModelWeights.refl _)
            | some f =>
              have hSettle := (settleFollowing_coupled
                (drawnState.runtime.lifecycle.consumers.skills.get startSlot)
                learned.valueFunction features pot goal (comparisonValue criterion md.snapshot)
                reward learned.skillRate before.average.rate).2 f hFol
              have hSettleEq : settledD =
                  (drawnState.runtime.lifecycle.consumers.skills.get startSlot).settleFollowing
                    (modelOperations criterion dimension) learned.valueFunction features pot goal
                    (comparisonValue criterion md.snapshot) learned.skillRate reward
                    before.average.rate := by
                unfold settledD
                rw [Skill.settleTemporal_def]
                simp only [hNf, ↓reduceIte]
              right
              refine ⟨Or.inl hStepActive, (fun h => by cases h), fun _ => ?_,
                fun hUnlive => ?_, fun hLive => ?_⟩
              · refine ⟨_, _, _, hRefPol, hSettle.1, .refl _, ?_⟩
                rw [hAfterSk]
                exact hBegunW.1.trans (by rw [hSettleEq]; exact SameControllerWeights.refl _)
              · refine ⟨_, hRefMod, ?_⟩
                rw [hAfterSk]
                exact hBegunW.2.trans
                  (by rw [hSettleEq, hSettle.2.2 hUnlive]; exact SameModelWeights.refl _)
              · refine ⟨_, _, _, hRefMod, hSettle.2.1 hLive, .refl _, ?_⟩
                rw [hAfterSk]
                exact hBegunW.2.trans (by rw [hSettleEq]; exact SameModelWeights.refl _)
      · have hNeVal : startSlot.val ≠ slot.val := fun h => hStart (Fin.ext h)
        have hBeqS : (startSlot == slot) = false :=
          Bool.eq_false_iff.mpr fun h => hStart (beq_iff_eq.mp h)
        have hOtherSk :
            next.runtime.lifecycle.consumers.skills.get slot =
            drawnState.runtime.lifecycle.consumers.skills.get slot := by
          rw [hNextEq]
          change ((learned.withSkill startSlot begun0.1).stepOption
            _ _ _ _ _ _ _ _ _).1.runtime.lifecycle.consumers.skills.get slot = _
          rw [TemporalControl.stepOption_eq]
          simp [TemporalControl.withPhase, TemporalControl.withSkill, vec_get_eq,
            Vector.getElem_set_ne startSlot.isLt slot.isLt hNeVal, hLmSkills]
        simp only [hBeqS, Bool.false_eq_true, ↓reduceIte, ite_self, Bool.or_false]
        by_cases hCl : closedSlot = some slot
        · have hBeqCl : (closedSlot == some slot) = true := by simp [hCl]
          obtain ⟨_, hFol, hPol, hMod⟩ := (hClosedSpec slot).2 hCl
          simp only [hBeqCl]
          right
          rw [hOtherSk]
          exact ⟨Or.inr (Or.inl hFol), (fun h => by cases h), fun _ => hPol,
            (fun h => by cases h), fun _ => hMod⟩
        · have hBeqCl : (closedSlot == some slot) = false :=
            Bool.eq_false_iff.mpr fun h => hCl (beq_iff_eq.mp h)
          obtain ⟨hPol, hMod⟩ := (hClosedSpec slot).1 hCl
          simp only [hBeqCl]
          left
          rw [hOtherSk]
          exact ⟨rfl, hPol, hMod⟩

private theorem atBoundary_phase1
    (before enter : TemporalControl interface profile config criterion dimension)
    (planSel : PlanningSelection)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (reward : Binary32) (goal : Bool)
    (closing : Option (Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen))))
    (ended : Option EndEvent)
    (preClosed : Option (Fin Acorn.FeatureConstants.skillCount))
    (next : TemporalControl interface profile config criterion dimension)
    (decision : TemporalDecision interface.actions)
    (hCore : KeepsCore enter before)
    (hRec : enter.runtime.references.recent = before.runtime.references.recent)
    (hMeta : enter.runtime.lifecycle.consumers.metaController =
      before.runtime.lifecycle.consumers.metaController)
    (hGap : profile.mode ≠ .frozen →
      enter.gap = before.gap.accumulate reward criterion.rule.gamma)
    (hOldNone : ∀ cl, closing = some cl →
      cl.oldOwner = none ∧ preClosed = none ∧
        (enter.runtime.lifecycle.consumers.skills.get cl.slot).following = none)
    (hEnterSkills : ∀ slot,
      let bSk := before.runtime.lifecycle.consumers.skills.get slot
      let eSk := enter.runtime.lifecycle.consumers.skills.get slot
      (preClosed ≠ some slot → eSk = bSk) ∧
      (preClosed = some slot →
        closing = none ∧
        (profile.mode = .frozen → eSk = bSk) ∧
        (profile.mode ≠ .frozen →
          eSk.following = none ∧
          DirectPolicyOp features reward before.average.rate bSk.policy eSk.policy ∧
          DirectModelOp features reward bSk.model eSk.model)))
    (hExec : enter.atBoundary (modelOperations criterion dimension) (planningBoundary planSel)
      features declared reward goal closing ended = some (next, decision)) :
    KeepsCore next before ∧
    (planSel = .none ∨ profile.mode = .frozen →
      next.runtime.references.recent = before.runtime.references.recent) ∧
    decision.metaDecision.isSome = true ∧
    decision.source ≠ .explorationContinuation ∧
    (profile.mode = .frozen →
      MetaRefreshStep before.runtime.lifecycle.consumers.metaController
        next.runtime.lifecycle.consumers.metaController) ∧
    (profile.mode ≠ .frozen →
      (planSel = .none →
        ∃ mRef, MetaRefreshStep before.runtime.lifecycle.consumers.metaController mRef ∧
          DirectMetaOp features before.gap reward before.average.rate mRef
            next.runtime.lifecycle.consumers.metaController) ∧
      (planSel = .expectation →
        ∃ mRef mMid, MetaRefreshStep before.runtime.lifecycle.consumers.metaController mRef ∧
          MetaPlanStep (wordActions := interface.actions) (fConfig := config)
            (discounts := interface.layout) features
            before.runtime.references.recent.selected before.average.rate mRef mMid ∧
          DirectMetaOp features before.gap reward before.average.rate mMid
            next.runtime.lifecycle.consumers.metaController)) ∧
    ∀ slot,
      Phase1SkillSpec features reward before.average.rate before next
        (if profile.mode != .frozen then
          boundaryPhase1Flags enter (planningBoundary planSel) features declared closing preClosed
            slot
         else (false, false)) slot := by
  unfold TemporalControl.atBoundary at hExec
  set ref := enter.refreshFree closing with hRefDef
  set planned := ref.1.planFree (planningBoundary planSel) features with hPlanDef
  set drawn := planned.drawMeta features with hDrawnDef
  have hRef := refreshFree_closing_structure enter closing (fun cl h => (hOldNone cl h).1)
  have hPlan := planFree_structure ref.1 planSel features
  have hDrawnCore : KeepsCore drawn.1 before := hPlan.1.trans (hRef.1.trans hCore)
  have hDrawnGap : profile.mode ≠ .frozen →
      drawn.1.gap = before.gap.accumulate reward criterion.rule.gamma := fun hNf =>
    hPlan.2.2.1.trans (hRef.2.2.1.trans (hGap hNf))
  have hDrawnRecInact : planSel = .none ∨ profile.mode = .frozen →
      drawn.1.runtime.references.recent = before.runtime.references.recent := fun hInact =>
    (hPlan.2.2.2.2.1 hInact).2.trans (hRef.2.1.trans hRec)
  have hDrawnSkills : drawn.1.runtime.lifecycle.consumers.skills =
      ref.1.runtime.lifecycle.consumers.skills := hPlan.2.1
  have hMetaRef : MetaRefreshStep before.runtime.lifecycle.consumers.metaController
      ref.1.runtime.lifecycle.consumers.metaController := hMeta ▸ hRef.2.2.2.1
  have hRefSkills := hRef.2.2.2.2.1
  cases hRef2 : ref.2 with
  | none =>
    simp only [hRef2] at hExec
    let effClosed : Option (Fin Acorn.FeatureConstants.skillCount) :=
      if profile.mode != .frozen then preClosed else none
    have hClosedSpec : ∀ slot,
        let bSk := before.runtime.lifecycle.consumers.skills.get slot
        let dSk := drawn.1.runtime.lifecycle.consumers.skills.get slot
        (effClosed ≠ some slot →
          PolicyRefreshStep bSk.policy dSk.policy ∧ ModelRefreshStep bSk.model dSk.model) ∧
        (effClosed = some slot →
          profile.mode ≠ .frozen ∧
          dSk.following = none ∧
          SinglePolicyUpdate features reward before.average.rate bSk.policy dSk.policy ∧
          SingleModelUpdate features reward bSk.model dSk.model) := by
      intro slot
      dsimp only
      rw [hDrawnSkills]
      obtain ⟨hPolR, hModR, hFolR⟩ := hRefSkills slot
      obtain ⟨hNotPre, hIsPre⟩ := hEnterSkills slot
      by_cases hF : profile.mode = .frozen
      · have hFb : (profile.mode != .frozen) = false := by simp [hF]
        have hEffN : effClosed = none := by simp [effClosed, hFb]
        refine ⟨fun _ => ?_, (fun hEq => by rw [hEffN] at hEq; cases hEq)⟩
        by_cases hPre : preClosed = some slot
        · have hEqE := (hIsPre hPre).2.1 hF
          exact ⟨hEqE ▸ hPolR, hEqE ▸ hModR⟩
        · have hEqE := hNotPre hPre
          exact ⟨hEqE ▸ hPolR, hEqE ▸ hModR⟩
      · have hNf : (profile.mode != .frozen) = true := by simp [hF]
        have hEffEq : effClosed = preClosed := by simp [effClosed, hNf]
        refine ⟨fun hNe => ?_, fun hEq => ?_⟩
        · rw [hEffEq] at hNe
          have hEqE := hNotPre hNe
          exact ⟨hEqE ▸ hPolR, hEqE ▸ hModR⟩
        · rw [hEffEq] at hEq
          obtain ⟨_, _, hAct⟩ := hIsPre hEq
          obtain ⟨hFolE, hPolE, hModE⟩ := hAct hF
          exact ⟨hF, hFolR hFolE,
            ⟨_, _, _, .refl _, hPolE, hPolR, SameControllerWeights.refl _⟩,
            ⟨_, _, _, .refl _, hModE, hModR, SameModelWeights.refl _⟩⟩
    obtain ⟨hNCore, hNRec, hNMetaDec, hNSrc, hNMetaF, hNMetaA, hNSkills⟩ :=
      dispatchMeta_phase1 before drawn.1 features declared reward goal drawn.2 ended next decision
        effClosed hDrawnCore hDrawnGap hClosedSpec hExec
    refine ⟨hNCore, fun hInact => hNRec.trans (hDrawnRecInact hInact),
      by simp [hNMetaDec], hNSrc, fun hF => ?_, fun hNf => ?_, fun slot => ?_⟩
    · have hMetaEq : next.runtime.lifecycle.consumers.metaController =
          ref.1.runtime.lifecycle.consumers.metaController :=
        (hNMetaF hF).trans (hPlan.2.2.2.2.1 (Or.inr hF)).1
      rw [hMetaEq]
      exact hMetaRef
    · refine ⟨fun hNone => ?_, fun hExp => ?_⟩
      · refine ⟨ref.1.runtime.lifecycle.consumers.metaController, hMetaRef, ?_⟩
        have hPlanId : drawn.1.runtime.lifecycle.consumers.metaController =
            ref.1.runtime.lifecycle.consumers.metaController :=
          (hPlan.2.2.2.2.1 (Or.inl hNone)).1
        rw [← hPlanId]
        exact hNMetaA hNf
      · refine ⟨ref.1.runtime.lifecycle.consumers.metaController,
          drawn.1.runtime.lifecycle.consumers.metaController, hMetaRef, ?_, hNMetaA hNf⟩
        have hPlanStep := hPlan.2.2.2.2.2 hExp hNf
        rw [hRef.2.1, hRec, (hRef.1.trans hCore).2.2.2] at hPlanStep
        exact hPlanStep
    · have hSl := hNSkills slot
      by_cases hF : profile.mode = .frozen
      · have hFb : (profile.mode != .frozen) = false := by simp [hF]
        have hEffN : effClosed = none := by simp [effClosed, hFb]
        simpa [hFb, hEffN] using hSl
      · have hNf : (profile.mode != .frozen) = true := by simp [hF]
        have hEffEq : effClosed = preClosed := by simp [effClosed, hNf]
        have hFlagEq :
            boundaryPhase1Flags enter (planningBoundary planSel) features declared closing
              preClosed slot =
            let closedHere : Bool := effClosed == some slot
            let settledHere : Bool × Bool :=
              if profile.mode != .frozen then
                match skillOfMeta drawn.2.action with
                | some startSlot =>
                  if startSlot == slot then
                    let sk := drawn.1.runtime.lifecycle.consumers.skills.get slot
                    match sk.interest.potential features declared, sk.following with
                    | some _, some f => (true, f.live)
                    | _, _ => (false, false)
                  else (false, false)
                | none => (false, false)
              else (false, false)
            (closedHere || settledHere.1, closedHere || settledHere.2) := by
          unfold boundaryPhase1Flags
          simp only [← hRefDef, ← hPlanDef, ← hDrawnDef, hRef2, hNf, hEffEq, hDrawnSkills,
            Bool.or_false, ↓reduceIte]
          cases skillOfMeta drawn.2.action with
          | none => rfl
          | some startSlot =>
            by_cases hS : (startSlot == slot) = true
            · simp only [hS, ↓reduceIte]
              cases (ref.1.runtime.lifecycle.consumers.skills.get slot).interest.potential features
                  declared <;>
                cases (ref.1.runtime.lifecycle.consumers.skills.get slot).following <;> rfl
            · have hSf : (startSlot == slot) = false := Bool.eq_false_iff.mpr hS
              simp only [hSf, Bool.false_eq_true, ↓reduceIte]
        simp only [hNf, ↓reduceIte]
        rw [hFlagEq]
        exact hSl
  | some cl' =>
    simp only [hRef2] at hExec
    have hClSome : ∃ cl0, closing = some cl0 := by
      cases hCl : closing with
      | none =>
        have hNone := hRef.2.2.2.2.2.1 hCl
        rw [hRef2] at hNone
        cases hNone
      | some cl0 => exact ⟨cl0, rfl⟩
    obtain ⟨cl0, hClosingEq⟩ := hClSome
    obtain ⟨hCl0Old, hPreNone, hCl0Fol⟩ := hOldNone cl0 hClosingEq
    obtain ⟨cl'', hRef2Eq, hClSlot, _, hOldFol⟩ := hRef.2.2.2.2.2.2 cl0 hClosingEq
    rw [hRef2] at hRef2Eq
    have hClEq : cl' = cl'' := Option.some.inj hRef2Eq
    subst hClEq
    let closed := drawn.1.closeOption (modelOperations criterion dimension) features cl' reward
      drawn.2.continuation
    have hClose := closeOption_coupled drawn.1 features cl' reward drawn.2.continuation
    let effClosed : Option (Fin Acorn.FeatureConstants.skillCount) :=
      if (profile.mode != .frozen) && cl'.oldOwner.isNone then some cl'.slot else none
    have hClosedSpec : ∀ slot,
        let bSk := before.runtime.lifecycle.consumers.skills.get slot
        let dSk := closed.1.runtime.lifecycle.consumers.skills.get slot
        (effClosed ≠ some slot →
          PolicyRefreshStep bSk.policy dSk.policy ∧ ModelRefreshStep bSk.model dSk.model) ∧
        (effClosed = some slot →
          profile.mode ≠ .frozen ∧
          dSk.following = none ∧
          SinglePolicyUpdate features reward before.average.rate bSk.policy dSk.policy ∧
          SingleModelUpdate features reward bSk.model dSk.model) := by
      intro slot
      dsimp only
      obtain ⟨hFolEq, hNoTouch, hTouched⟩ := hClose.2.2.2.2 slot
      obtain ⟨hPolR, hModR, hFolR⟩ := hRefSkills slot
      have hNotPre : enter.runtime.lifecycle.consumers.skills.get slot =
          before.runtime.lifecycle.consumers.skills.get slot :=
        (hEnterSkills slot).1 (by simp [hPreNone])
      by_cases hF : profile.mode = .frozen
      · have hFb : (profile.mode != .frozen) = false := by simp [hF]
        have hEffN : effClosed = none := by simp [effClosed, hFb]
        refine ⟨fun _ => ?_, (fun hEq => by rw [hEffN] at hEq; cases hEq)⟩
        have hSkEq := hNoTouch (Or.inr (Or.inr hF))
        rw [hSkEq, hDrawnSkills]
        exact ⟨hNotPre ▸ hPolR, hNotPre ▸ hModR⟩
      · have hNf : (profile.mode != .frozen) = true := by simp [hF]
        cases hOld : cl'.oldOwner with
        | some _ =>
          have hEffN : effClosed = none := by simp [effClosed, hOld]
          refine ⟨fun _ => ?_, (fun hEq => by rw [hEffN] at hEq; cases hEq)⟩
          have hSkEq := hNoTouch (Or.inl (by simp [hOld]))
          rw [hSkEq, hDrawnSkills]
          exact ⟨hNotPre ▸ hPolR, hNotPre ▸ hModR⟩
        | none =>
          have hEffS : effClosed = some cl'.slot := by simp [effClosed, hNf, hOld]
          refine ⟨fun hNe => ?_, fun hEq => ?_⟩
          · rw [hEffS] at hNe
            have hSlotNe : cl'.slot ≠ slot := fun h => hNe (congrArg some h)
            have hSkEq := hNoTouch (Or.inr (Or.inl hSlotNe))
            rw [hSkEq, hDrawnSkills]
            exact ⟨hNotPre ▸ hPolR, hNotPre ▸ hModR⟩
          · rw [hEffS] at hEq
            have hSlotEq : cl'.slot = slot := Option.some.inj hEq
            obtain ⟨hPolOp, hModOp⟩ := hTouched hOld hSlotEq hF
            rw [hDrawnCore.2.2.2] at hPolOp
            have hFolNone : (closed.1.runtime.lifecycle.consumers.skills.get slot).following =
                none := by
              rw [hFolEq, hDrawnSkills, ← hSlotEq, hClSlot]
              exact (hRefSkills cl0.slot).2.2 hCl0Fol
            rw [hDrawnSkills] at hPolOp hModOp
            exact ⟨hF, hFolNone,
              ⟨_, _, _, hNotPre ▸ hPolR, hPolOp, .refl _, SameControllerWeights.refl _⟩,
              ⟨_, _, _, hNotPre ▸ hModR, hModOp, .refl _, SameModelWeights.refl _⟩⟩
    obtain ⟨hNCore, hNRec, hNMetaDec, hNSrc, hNMetaF, hNMetaA, hNSkills⟩ :=
      dispatchMeta_phase1 before closed.1 features declared reward goal drawn.2 (some closed.2)
        next decision effClosed (hClose.1.trans hDrawnCore)
        (fun hNf => hClose.2.2.1.trans (hDrawnGap hNf)) hClosedSpec hExec
    refine ⟨hNCore, fun hInact => hNRec.trans (hClose.2.1.trans (hDrawnRecInact hInact)),
      by simp [hNMetaDec], hNSrc, fun hF => ?_, fun hNf => ?_, fun slot => ?_⟩
    · have hMetaEq : next.runtime.lifecycle.consumers.metaController =
          ref.1.runtime.lifecycle.consumers.metaController :=
        ((hNMetaF hF).trans hClose.2.2.2.1).trans (hPlan.2.2.2.2.1 (Or.inr hF)).1
      rw [hMetaEq]
      exact hMetaRef
    · refine ⟨fun hNone => ?_, fun hExp => ?_⟩
      · refine ⟨ref.1.runtime.lifecycle.consumers.metaController, hMetaRef, ?_⟩
        have hPlanId : closed.1.runtime.lifecycle.consumers.metaController =
            ref.1.runtime.lifecycle.consumers.metaController :=
          hClose.2.2.2.1.trans (hPlan.2.2.2.2.1 (Or.inl hNone)).1
        rw [← hPlanId]
        exact hNMetaA hNf
      · refine ⟨ref.1.runtime.lifecycle.consumers.metaController,
          closed.1.runtime.lifecycle.consumers.metaController, hMetaRef, ?_, hNMetaA hNf⟩
        have hPlanStep := hPlan.2.2.2.2.2 hExp hNf
        rw [hRef.2.1, hRec, (hRef.1.trans hCore).2.2.2] at hPlanStep
        rw [hClose.2.2.2.1]
        exact hPlanStep
    · have hSl := hNSkills slot
      by_cases hF : profile.mode = .frozen
      · have hFb : (profile.mode != .frozen) = false := by simp [hF]
        have hEffN : effClosed = none := by simp [effClosed, hFb]
        simpa [hFb, hEffN] using hSl
      · have hNf : (profile.mode != .frozen) = true := by simp [hF]
        have hFlagEq :
            boundaryPhase1Flags enter (planningBoundary planSel) features declared closing
              preClosed slot =
            let closedHere : Bool := effClosed == some slot
            let settledHere : Bool × Bool :=
              if profile.mode != .frozen then
                match skillOfMeta drawn.2.action with
                | some startSlot =>
                  if startSlot == slot then
                    let sk := closed.1.runtime.lifecycle.consumers.skills.get slot
                    match sk.interest.potential features declared, sk.following with
                    | some _, some f => (true, f.live)
                    | _, _ => (false, false)
                  else (false, false)
                | none => (false, false)
              else (false, false)
            (closedHere || settledHere.1, closedHere || settledHere.2) := by
          unfold boundaryPhase1Flags
          have hNoneSlot : (none == some slot) = false := rfl
          simp only [← hRefDef, ← hPlanDef, ← hDrawnDef, hRef2, hPreNone, hNf, hNoneSlot,
            Bool.false_or, ↓reduceIte]
          have hClBool :
              (cl'.slot == slot && cl'.oldOwner.isNone) = (effClosed == some slot) := by
            cases hOld : cl'.oldOwner <;> simp [effClosed, hNf, hOld]
          have hFolEq' : (closed.1.runtime.lifecycle.consumers.skills.get slot).following =
              (ref.1.runtime.lifecycle.consumers.skills.get slot).following :=
            (hClose.2.2.2.2 slot).1.trans (by rw [hDrawnSkills])
          have hIntEq' : (closed.1.runtime.lifecycle.consumers.skills.get slot).interest =
              (ref.1.runtime.lifecycle.consumers.skills.get slot).interest := by
            by_cases hCase : cl'.oldOwner.isSome = true ∨ cl'.slot ≠ slot
            · have hEq := (hClose.2.2.2.2 slot).2.1 (hCase.imp id Or.inl)
              rw [hEq, hDrawnSkills]
            · push Not at hCase
              have hOldN : cl'.oldOwner = none := by
                cases hO : cl'.oldOwner with
                | none => rfl
                | some _ => simp [hO] at hCase
              have hEqC := drawn.1.closeOption_eq (modelOperations criterion dimension) features cl'
                reward drawn.2.continuation
              have hGet : closed.1.runtime.lifecycle.consumers.skills.get slot =
                  (drawn.1.runtime.lifecycle.consumers.skills.get slot).endTemporal
                    (modelOperations criterion dimension) drawn.1.valueFunction features
                    cl'.activation reward drawn.2.continuation drawn.1.average.rate := by
                change (drawn.1.closeOption (modelOperations criterion dimension) features cl'
                  reward drawn.2.continuation).1.runtime.lifecycle.consumers.skills.get slot = _
                rw [hEqC, hOldN, ← hCase.2]
                simp [TemporalControl.withSkill, vec_get_eq]
              rw [hGet, Skill.endTemporal_interest, hDrawnSkills]
          rw [hClBool, hFolEq', hIntEq']
          cases skillOfMeta drawn.2.action with
          | none => rfl
          | some startSlot =>
            by_cases hS : (startSlot == slot) = true
            · simp only [hS, ↓reduceIte]
              cases (ref.1.runtime.lifecycle.consumers.skills.get slot).interest.potential features
                  declared <;>
                cases (ref.1.runtime.lifecycle.consumers.skills.get slot).following <;> rfl
            · have hSf : (startSlot == slot) = false := Bool.eq_false_iff.mpr hS
              simp only [hSf, Bool.false_eq_true, ↓reduceIte]
        simp only [hNf, ↓reduceIte]
        rw [hFlagEq]
        exact hSl

private theorem select_phase1_coupled
    (before next : TemporalControl interface profile config criterion dimension)
    (planSel : PlanningSelection)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (reward : Binary32) (goal : Bool)
    (decision : TemporalDecision interface.actions)
    (hUnlinked : ExecutingUnlinked before)
    (hExec : before.selectWithOperations (modelOperations criterion dimension)
      (planningBoundary planSel) features declared reward goal = some (next, decision)) :
    KeepsCore next before ∧
    (planSel = .none ∨ profile.mode = .frozen →
      next.runtime.references.recent = before.runtime.references.recent) ∧
    (decision.metaDecision.isSome = false →
      next.runtime.lifecycle.consumers.metaController =
        before.runtime.lifecycle.consumers.metaController ∧
      (profile.usesHierarchy = true → profile.mode ≠ .frozen →
        decision.source = .explorationContinuation → decision.ended.isSome = true →
        next.gap = before.gap.accumulate reward criterion.rule.gamma)) ∧
    (decision.metaDecision.isSome = true →
      decision.source ≠ .explorationContinuation ∧
      profile.usesHierarchy = true ∧
      (profile.mode = .frozen →
        MetaRefreshStep before.runtime.lifecycle.consumers.metaController
          next.runtime.lifecycle.consumers.metaController) ∧
      (profile.mode ≠ .frozen →
        (planSel = .none →
          ∃ mRef, MetaRefreshStep before.runtime.lifecycle.consumers.metaController mRef ∧
            DirectMetaOp features before.gap reward before.average.rate mRef
              next.runtime.lifecycle.consumers.metaController) ∧
        (planSel = .expectation →
          ∃ mRef mMid, MetaRefreshStep before.runtime.lifecycle.consumers.metaController mRef ∧
            MetaPlanStep (wordActions := interface.actions) (fConfig := config)
              (discounts := interface.layout) features
              before.runtime.references.recent.selected before.average.rate mRef mMid ∧
            DirectMetaOp features before.gap reward before.average.rate mMid
              next.runtime.lifecycle.consumers.metaController))) ∧
    ∀ slot,
      Phase1SkillSpec features reward before.average.rate before next
        (selectPhase1Flags before (modelOperations criterion dimension)
          (planningBoundary planSel) features declared reward goal slot) slot := by
  unfold TemporalControl.selectWithOperations at hExec
  dsimp only at hExec
  set prep := before.prepareSelection (modelOperations criterion dimension) features reward
    with hPrepDef
  have hPrepCore : KeepsCore prep before := by
    rw [hPrepDef]; unfold TemporalControl.prepareSelection; dsimp only
    split <;> split <;> exact KeepsCore.refl _
  have hPrepRec : prep.runtime.references.recent = before.runtime.references.recent := by
    rw [hPrepDef]; unfold TemporalControl.prepareSelection; dsimp only; split <;> split <;> rfl
  have hPrepMeta : prep.runtime.lifecycle.consumers.metaController =
      before.runtime.lifecycle.consumers.metaController := by
    rw [hPrepDef]; unfold TemporalControl.prepareSelection; dsimp only; split <;> split <;> rfl
  have hPrepSkills : prep.runtime.lifecycle.consumers.skills =
      before.runtime.lifecycle.consumers.skills := by
    rw [hPrepDef]; unfold TemporalControl.prepareSelection; dsimp only; split <;> split <;> rfl
  have hPrepPhase : prep.runtime.references.phase = before.runtime.references.phase := by
    rw [hPrepDef]; unfold TemporalControl.prepareSelection; dsimp only; split <;> split <;> rfl
  have hPrepGap : profile.usesHierarchy = true → profile.mode ≠ .frozen →
      prep.gap = before.gap.accumulate reward criterion.rule.gamma := by
    intro hH hNf
    have hC : (profile.usesHierarchy && profile.mode != .frozen) = true := by simp [hH, hNf]
    rw [hPrepDef]; unfold TemporalControl.prepareSelection
    dsimp only
    simp only [hC, ↓reduceIte]
    simp only [hH, ↓reduceIte]
    rfl
  cases hServe : prep.serve features with
  | some res =>
    rcases res with ⟨res1, res2⟩
    have hServeEq : prep.serve features = some (res1, res2) := hServe
    simp only [hServe, pure, Option.some.injEq] at hExec
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hExec
    unfold TemporalControl.serve at hServe
    cases hPh : prep.runtime.references.phase with
    | idle => simp [hPh] at hServe
    | option _ _ => simp [hPh] at hServe
    | exploring committed =>
      simp only [hPh] at hServe
      cases hSrv : committed.run.serve with
      | none => simp [hSrv, bind, Option.bind] at hServe
      | some pair =>
        simp only [hSrv, bind, Option.bind, pure, Option.some.injEq] at hServe
        obtain ⟨hN, hD⟩ := Prod.mk.inj hServe
        subst hN hD
        have hIntCore : KeepsCore (prep.interrupt committed.origin).1 before := by
          cases committed.origin with
          | none => exact hPrepCore
          | some p => unfold TemporalControl.interrupt; dsimp only; split <;> exact hPrepCore
        have hIntRec : (prep.interrupt committed.origin).1.runtime.references.recent =
            before.runtime.references.recent := by
          cases committed.origin with
          | none => exact hPrepRec
          | some p => unfold TemporalControl.interrupt; dsimp only; split <;> exact hPrepRec
        have hIntMeta :
            (prep.interrupt committed.origin).1.runtime.lifecycle.consumers.metaController =
              before.runtime.lifecycle.consumers.metaController := by
          cases committed.origin with
          | none => exact hPrepMeta
          | some p => unfold TemporalControl.interrupt; dsimp only; split <;> exact hPrepMeta
        have hIntGap : (prep.interrupt committed.origin).1.gap = prep.gap := by
          cases committed.origin with
          | none => rfl
          | some p => unfold TemporalControl.interrupt; dsimp only; split <;> rfl
        have hIntPolMod : ∀ slot,
            ((prep.interrupt committed.origin).1.runtime.lifecycle.consumers.skills.get
              slot).policy = (before.runtime.lifecycle.consumers.skills.get slot).policy ∧
            ((prep.interrupt committed.origin).1.runtime.lifecycle.consumers.skills.get
              slot).model = (before.runtime.lifecycle.consumers.skills.get slot).model := by
          intro slot
          cases committed.origin with
          | none =>
            change (prep.runtime.lifecycle.consumers.skills.get slot).policy = _ ∧
              (prep.runtime.lifecycle.consumers.skills.get slot).model = _
            simp [vec_get_eq, hPrepSkills]
          | some p =>
            unfold TemporalControl.interrupt
            dsimp only
            split
            · by_cases hEq : p.1.val = slot.val
              · have hS : p.1 = slot := Fin.ext hEq
                subst hS
                simp [TemporalControl.withSkill, vec_get_eq, hPrepSkills]
              · simp [TemporalControl.withSkill, vec_get_eq,
                  Vector.getElem_set_ne p.1.isLt slot.isLt hEq, hPrepSkills]
            · simp [vec_get_eq, hPrepSkills]
        let srvState :=
          if profile.usesHierarchy = true then
            (if committed.origin.isSome = true then
              (prep.interrupt committed.origin).1.withPhase (.exploring (.bare pair.2))
             else
              ((prep.interrupt committed.origin).1.withPhase
                (.exploring (.bare pair.2))).skipMeta).withoutPlanning
          else
            if committed.origin.isSome = true then
              (prep.interrupt committed.origin).1.withPhase (.exploring (.bare pair.2))
            else
              ((prep.interrupt committed.origin).1.withPhase
                (.exploring (.bare pair.2))).skipMeta
        have hCore' : KeepsCore srvState before := by
          unfold srvState
          split <;> split
          all_goals first
            | exact hIntCore
            | (unfold TemporalControl.skipMeta; split <;> exact hIntCore)
        have hRec' : srvState.runtime.references.recent = before.runtime.references.recent := by
          unfold srvState
          split <;> split
          all_goals first
            | exact hIntRec
            | (unfold TemporalControl.skipMeta; split <;> exact hIntRec)
        have hMeta' : srvState.runtime.lifecycle.consumers.metaController =
            before.runtime.lifecycle.consumers.metaController := by
          unfold srvState
          split <;> split
          all_goals first
            | exact hIntMeta
            | (unfold TemporalControl.skipMeta; split <;> exact hIntMeta)
        have hGap' : profile.usesHierarchy = true → profile.mode ≠ .frozen →
            (prep.interrupt committed.origin).2.isSome = true →
            srvState.gap = before.gap.accumulate reward criterion.rule.gamma := by
          intro hH hNf hEnded
          have hOrig : committed.origin.isSome = true := by
            cases hO : committed.origin with
            | none =>
              rw [hO] at hEnded
              change (none : Option EndEvent).isSome = true at hEnded
              cases hEnded
            | some _ => rfl
          unfold srvState
          simp only [hOrig, ↓reduceIte, hH]
          exact hIntGap.trans (hPrepGap hH hNf)
        refine ⟨hCore', fun _ => hRec', fun _ => ⟨hMeta', fun hH hNf _ hEnd => hGap' hH hNf hEnd⟩,
          (fun hSome => by cases hSome), fun slot => ?_⟩
        have hFlag : selectPhase1Flags before (modelOperations criterion dimension)
            (planningBoundary planSel) features declared reward goal slot = (false, false) := by
          unfold selectPhase1Flags
          split
          · rfl
          · simp only [← hPrepDef, hServeEq]
        rw [hFlag]
        left
        have hPM := hIntPolMod slot
        have hEqPolMod :
            (srvState.runtime.lifecycle.consumers.skills.get slot).policy =
              (before.runtime.lifecycle.consumers.skills.get slot).policy ∧
            (srvState.runtime.lifecycle.consumers.skills.get slot).model =
              (before.runtime.lifecycle.consumers.skills.get slot).model := by
          unfold srvState
          split <;> split
          all_goals first
            | exact hPM
            | (unfold TemporalControl.skipMeta; split <;> exact hPM)
        exact ⟨rfl, hEqPolMod.1 ▸ .refl _, hEqPolMod.2 ▸ .refl _⟩
  | none =>
    simp only [hServe] at hExec
    by_cases hHier : profile.usesHierarchy = true
    · have hNotH : (!profile.usesHierarchy) = false := by simp [hHier]
      simp only [hNotH, Bool.false_eq_true, ↓reduceIte] at hExec
      set free := prep.withPhase .idle with hFreeDef
      have hFreeCore : KeepsCore free before := hPrepCore
      have hFreeRec : free.runtime.references.recent = before.runtime.references.recent := hPrepRec
      have hFreeMeta : free.runtime.lifecycle.consumers.metaController =
          before.runtime.lifecycle.consumers.metaController := hPrepMeta
      have hFreeGap : profile.mode ≠ .frozen →
          free.gap = before.gap.accumulate reward criterion.rule.gamma := hPrepGap hHier
      have hFreeSk : ∀ slot, free.runtime.lifecycle.consumers.skills.get slot =
          before.runtime.lifecycle.consumers.skills.get slot := fun slot => by
        rw [hFreeDef]; simp [TemporalControl.withPhase, vec_get_eq, hPrepSkills]
      cases hPh : prep.runtime.references.phase with
      | idle =>
        simp only [hPh] at hExec
        obtain ⟨hC, hR, hM, hSrc, hMF, hMA, hSk⟩ :=
          atBoundary_phase1 before free planSel features declared reward goal none none none
            next decision hFreeCore hFreeRec hFreeMeta hFreeGap (fun _ h => by cases h)
            (fun slot => ⟨fun _ => hFreeSk slot, fun h => by cases h⟩) hExec
        refine ⟨hC, hR, (fun h => by rw [hM] at h; cases h),
          fun _ => ⟨hSrc, hHier, hMF, hMA⟩, fun slot => ?_⟩
        have hFlag : selectPhase1Flags before (modelOperations criterion dimension)
            (planningBoundary planSel) features declared reward goal slot =
            if profile.mode != .frozen then
              boundaryPhase1Flags free (planningBoundary planSel) features declared none none slot
            else (false, false) := by
          unfold selectPhase1Flags
          by_cases hF : profile.mode = .frozen
          · simp [hHier, hF]
          · have hCond : (profile.usesHierarchy && profile.mode != .frozen) = true := by
              simp [hHier, hF]
            have hNf : (profile.mode != .frozen) = true := by simp [hF]
            simp only [hCond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            simp only [hNf, ↓reduceIte, ← hPrepDef, hServe, hPh, ← hFreeDef]
        rw [hFlag]
        exact hSk slot
      | exploring committed =>
        simp only [hPh] at hExec
        obtain ⟨hC, hR, hM, hSrc, hMF, hMA, hSk⟩ :=
          atBoundary_phase1 before free planSel features declared reward goal none none none
            next decision hFreeCore hFreeRec hFreeMeta hFreeGap (fun _ h => by cases h)
            (fun slot => ⟨fun _ => hFreeSk slot, fun h => by cases h⟩) hExec
        refine ⟨hC, hR, (fun h => by rw [hM] at h; cases h),
          fun _ => ⟨hSrc, hHier, hMF, hMA⟩, fun slot => ?_⟩
        have hFlag : selectPhase1Flags before (modelOperations criterion dimension)
            (planningBoundary planSel) features declared reward goal slot =
            if profile.mode != .frozen then
              boundaryPhase1Flags free (planningBoundary planSel) features declared none none slot
            else (false, false) := by
          unfold selectPhase1Flags
          by_cases hF : profile.mode = .frozen
          · simp [hHier, hF]
          · have hCond : (profile.usesHierarchy && profile.mode != .frozen) = true := by
              simp [hHier, hF]
            have hNf : (profile.mode != .frozen) = true := by simp [hF]
            simp only [hCond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            simp only [hNf, ↓reduceIte, ← hPrepDef, hServe, hPh, ← hFreeDef]
        rw [hFlag]
        exact hSk slot
      | option optSlot act =>
        simp only [hPh] at hExec
        have hOptUnlinked :
            (before.runtime.lifecycle.consumers.skills.get optSlot).following = none := by
          apply hUnlinked.1 optSlot
          unfold TemporalControl.activeSlot
          rw [← hPrepPhase, hPh]
          rfl
        cases hPot : (free.runtime.lifecycle.consumers.skills.get optSlot).interest.potential
            features declared with
        | none => simp [hPot, bind, Option.bind] at hExec
        | some pot =>
          simp only [hPot, bind, Option.bind] at hExec
          cases hDec : (free.runtime.lifecycle.consumers.skills.get optSlot).decideOption act
              features pot goal
              (comparisonValue criterion
                (free.runtime.lifecycle.consumers.metaController.snapshot (count := metaCount)
                  features free.metaRate))
              free.skillRate with
          | continuing cont =>
            simp only [hDec, pure, Option.some.injEq] at hExec
            obtain ⟨hN, hD⟩ := Prod.mk.inj hExec
            let stepOpt := free.withoutPlanning.stepOption (modelOperations criterion dimension)
              optSlot act cont reward
              (free.runtime.lifecycle.consumers.metaController.snapshot (count := metaCount)
                features free.metaRate).values
              none false none
            have hNextEq : next = stepOpt.1.skipMeta := hN.symm
            have hDecEq : decision = stepOpt.2 := hD.symm
            have hFrame := (free.runtime.lifecycle.consumers.skills.get optSlot).decide_frame act
              features pot goal _ free.skillRate cont hDec
            have hSkipCore : ∀ s : TemporalControl interface profile config criterion dimension,
                KeepsCore s.skipMeta s := fun s => by
              unfold TemporalControl.skipMeta; split <;> exact KeepsCore.refl _
            have hSkipRec : ∀ s : TemporalControl interface profile config criterion dimension,
                s.skipMeta.runtime.references.recent = s.runtime.references.recent := fun s => by
              unfold TemporalControl.skipMeta; split <;> rfl
            have hSkipMeta : ∀ s : TemporalControl interface profile config criterion dimension,
                s.skipMeta.runtime.lifecycle.consumers.metaController =
                  s.runtime.lifecycle.consumers.metaController := fun s => by
              unfold TemporalControl.skipMeta; split <;> rfl
            have hSkipSkills : ∀ s : TemporalControl interface profile config criterion dimension,
                s.skipMeta.runtime.lifecycle.consumers.skills =
                  s.runtime.lifecycle.consumers.skills := fun s => by
              unfold TemporalControl.skipMeta; split <;> rfl
            have hSkipActive : ∀ s : TemporalControl interface profile config criterion dimension,
                s.skipMeta.activeSlot = s.activeSlot := fun s => by
              unfold TemporalControl.skipMeta; split <;> rfl
            have hFreeSkills : free.withoutPlanning.runtime.lifecycle.consumers.skills =
                before.runtime.lifecycle.consumers.skills := hPrepSkills
            have hFreeAvg : free.withoutPlanning.average = before.average := hFreeCore.2.2.2
            have hCore' : KeepsCore next before := by
              rw [hNextEq]
              refine (hSkipCore _).trans ?_
              change KeepsCore (free.withoutPlanning.stepOption _ _ _ _ _ _ _ _ _).1 before
              rw [TemporalControl.stepOption_eq]
              exact hFreeCore
            have hRec' : next.runtime.references.recent = before.runtime.references.recent := by
              rw [hNextEq, hSkipRec]
              change (free.withoutPlanning.stepOption
                _ _ _ _ _ _ _ _ _).1.runtime.references.recent = _
              rw [TemporalControl.stepOption_eq]
              exact hFreeRec
            have hMeta' : next.runtime.lifecycle.consumers.metaController =
                before.runtime.lifecycle.consumers.metaController := by
              rw [hNextEq, hSkipMeta]
              change (free.withoutPlanning.stepOption
                _ _ _ _ _ _ _ _ _).1.runtime.lifecycle.consumers.metaController = _
              rw [TemporalControl.stepOption_eq]
              exact hFreeMeta
            have hAct' : next.activeSlot = some optSlot := by
              rw [hNextEq, hSkipActive]
              change (free.withoutPlanning.stepOption _ _ _ _ _ _ _ _ _).1.activeSlot = _
              rw [TemporalControl.stepOption_eq]
              exact Occupancy.afterOption_executing optSlot _ _
            have hSrcNe : decision.source ≠ .explorationContinuation := by
              rw [hDecEq]
              change (free.withoutPlanning.stepOption _ _ _ _ _ _ _ _ _).2.source ≠ _
              rw [TemporalControl.stepOption_eq]
              intro h; cases h
            have hMetaNone : decision.metaDecision = none := by
              rw [hDecEq]
              change (free.withoutPlanning.stepOption _ _ _ _ _ _ _ _ _).2.metaDecision = none
              rw [TemporalControl.stepOption_eq]
            refine ⟨hCore', fun _ => hRec',
              fun _ => ⟨hMeta', fun _ _ hSrc _ => absurd hSrc hSrcNe⟩,
              (fun hSome => by rw [hMetaNone] at hSome; cases hSome),
              fun slot => ?_⟩
            by_cases hF : profile.mode = .frozen
            · have hFb : (profile.mode != .frozen) = false := by simp [hF]
              have hFlag : selectPhase1Flags before (modelOperations criterion dimension)
                  (planningBoundary planSel) features declared reward goal slot =
                  (false, false) := by
                unfold selectPhase1Flags; simp [hHier, hF]
              rw [hFlag]
              left
              have hSkEq : next.runtime.lifecycle.consumers.skills.get slot =
                  before.runtime.lifecycle.consumers.skills.get slot := by
                rw [hNextEq, vec_get_eq, hSkipSkills]
                change (free.withoutPlanning.stepOption
                  _ _ _ _ _ _ _ _ _).1.runtime.lifecycle.consumers.skills[slot.val] = _
                rw [TemporalControl.stepOption_eq]
                simp only [TemporalControl.withPhase, TemporalControl.withSkill, vec_get_eq]
                by_cases hEq : optSlot.val = slot.val
                · have hS : optSlot = slot := Fin.ext hEq
                  subst hS
                  rw [Vector.getElem_set_self, Skill.stepTemporal_eq]
                  simp only [OptionActivation.learning, hFb, Bool.false_and, Bool.false_eq_true,
                    ↓reduceIte, Skill.optionStep_def, hFreeSkills]
                · rw [Vector.getElem_set_ne optSlot.isLt slot.isLt hEq, hFreeSkills]
              rw [hSkEq]
              exact ⟨rfl, .refl _, .refl _⟩
            · have hNf : (profile.mode != .frozen) = true := by simp [hF]
              have hCond : (profile.usesHierarchy && profile.mode != .frozen) = true := by
                simp [hHier, hF]
              have hFlag : selectPhase1Flags before (modelOperations criterion dimension)
                  (planningBoundary planSel) features declared reward goal slot =
                  (if optSlot == slot then (true, decide (act.age.val > 0))
                   else (false, false) : Bool × Bool) := by
                unfold selectPhase1Flags
                simp only [hCond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                simp only [← hPrepDef, hServe, hPh, ← hFreeDef, hPot, hDec]
              rw [hFlag]
              by_cases hEq : optSlot = slot
              · subst hEq
                have hBeq : (optSlot == optSlot) = true := beq_self_eq_true _
                simp only [hBeq, ↓reduceIte]
                right
                refine ⟨Or.inl hAct', (fun h => by cases h), fun _ => ?_,
                  fun hAge0 => ?_, fun hAgePos => ?_⟩
                · have hSkStep :
                      (next.runtime.lifecycle.consumers.skills.get optSlot).policy =
                      ((before.runtime.lifecycle.consumers.skills.get optSlot).policy.persistentStep
                        features cont.policy
                        (cont.policy.drawPersistent free.runtime.references.rng).1
                        (shapedCumulant (criterion.center reward 1 before.average.rate)
                          criterion.rule.gamma cont.potential act.previous) 1) := by
                    rw [hNextEq, vec_get_eq, hSkipSkills]
                    change ((free.withoutPlanning.stepOption
                      _ _ _ _ _ _ _ _ _).1.runtime.lifecycle.consumers.skills[optSlot.val]
                      ).policy = _
                    rw [TemporalControl.stepOption_eq]
                    simp only [TemporalControl.withPhase, TemporalControl.withSkill, vec_get_eq,
                      Vector.getElem_set_self, Skill.stepTemporal_eq]
                    have hPolEq : ∀ (b : Bool) (m : Model dimension criterion)
                        (sk : Skill interface.actions config criterion dimension interface.layout),
                        (if b then { sk with model := m } else sk).policy = sk.policy := by
                      intro b m sk; split <;> rfl
                    rw [hPolEq, Skill.optionStep_def]
                    simp only [OptionActivation.learning, hNf, ↓reduceIte, hFrame.1,
                      hFreeAvg, hFreeSkills]
                    rfl
                  rw [hSkStep]
                  exact ⟨_, _, _, .refl _,
                    DirectPolicyOp.persistentStep _ cont.policy _ cont.potential act.previous,
                    .refl _, SameControllerWeights.refl _⟩
                · dsimp only at hAge0
                  have hSkStep :
                      (next.runtime.lifecycle.consumers.skills.get optSlot).model =
                      (before.runtime.lifecycle.consumers.skills.get optSlot).model := by
                    rw [hNextEq, vec_get_eq, hSkipSkills]
                    change ((free.withoutPlanning.stepOption
                      _ _ _ _ _ _ _ _ _).1.runtime.lifecycle.consumers.skills[optSlot.val]
                      ).model = _
                    rw [TemporalControl.stepOption_eq]
                    simp only [TemporalControl.withPhase, TemporalControl.withSkill, vec_get_eq,
                      Vector.getElem_set_self, Skill.stepTemporal_eq, OptionActivation.learning,
                      hNf, Bool.true_and, hAge0, Bool.false_eq_true, ↓reduceIte,
                      Skill.optionStep_def, hFreeSkills]
                  rw [hSkStep]
                  exact ⟨_, .refl _, SameModelWeights.refl _⟩
                · dsimp only at hAgePos
                  have hSkStep :
                      (next.runtime.lifecycle.consumers.skills.get optSlot).model =
                      ((before.runtime.lifecycle.consumers.skills.get optSlot).model.step
                        features act.age reward) := by
                    rw [hNextEq, vec_get_eq, hSkipSkills]
                    change ((free.withoutPlanning.stepOption
                      _ _ _ _ _ _ _ _ _).1.runtime.lifecycle.consumers.skills[optSlot.val]
                      ).model = _
                    rw [TemporalControl.stepOption_eq]
                    simp only [TemporalControl.withPhase, TemporalControl.withSkill, vec_get_eq,
                      Vector.getElem_set_self, Skill.stepTemporal_eq, OptionActivation.learning,
                      hNf, Bool.true_and, hAgePos, ↓reduceIte, Skill.optionStep_def, hFrame.1,
                      hFreeSkills]
                    rfl
                  rw [hSkStep]
                  exact ⟨_, _, _, .refl _, DirectModelOp.step _ act.age, .refl _,
                    SameModelWeights.refl _⟩
              · have hBeq : (optSlot == slot) = false :=
                  Bool.eq_false_iff.mpr fun h => hEq (beq_iff_eq.mp h)
                have hNeVal : optSlot.val ≠ slot.val := fun h => hEq (Fin.ext h)
                simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
                left
                have hSkEq : next.runtime.lifecycle.consumers.skills.get slot =
                    before.runtime.lifecycle.consumers.skills.get slot := by
                  rw [hNextEq, vec_get_eq, hSkipSkills]
                  change (free.withoutPlanning.stepOption
                    _ _ _ _ _ _ _ _ _).1.runtime.lifecycle.consumers.skills[slot.val] = _
                  rw [TemporalControl.stepOption_eq]
                  simp [TemporalControl.withPhase, TemporalControl.withSkill, vec_get_eq,
                    Vector.getElem_set_ne optSlot.isLt slot.isLt hNeVal, hFreeSkills]
                rw [hSkEq]
                exact ⟨rfl, .refl _, .refl _⟩
          | ending reason =>
            rw [hDec] at hExec
            dsimp only at hExec
            let cl : Closing interface.actions config criterion dimension interface.layout
                (EndingPayload (profile.mode != .frozen)) :=
              ⟨optSlot, ⟨act, pot, reason⟩, none⟩
            cases criterion with
            | differential =>
              obtain ⟨hC, hR, hM, hSrc, hMF, hMA, hSk⟩ :=
                atBoundary_phase1 before free planSel features declared reward goal (some cl) none
                  none next decision hFreeCore hFreeRec hFreeMeta hFreeGap
                  (fun cl0 hEq => by
                    cases Option.some.inj hEq
                    exact ⟨rfl, rfl, by rw [hFreeSk optSlot]; exact hOptUnlinked⟩)
                  (fun slot => ⟨fun _ => hFreeSk slot, fun h => by cases h⟩) hExec
              refine ⟨hC, hR, (fun h => by rw [hM] at h; cases h),
                fun _ => ⟨hSrc, hHier, hMF, hMA⟩, fun slot => ?_⟩
              have hFlag : selectPhase1Flags before (modelOperations .differential dimension)
                  (planningBoundary planSel) features declared reward goal slot =
                  if profile.mode != .frozen then
                    boundaryPhase1Flags free (planningBoundary planSel) features declared (some cl)
                      none slot
                  else (false, false) := by
                unfold selectPhase1Flags
                by_cases hF : profile.mode = .frozen
                · simp [hHier, hF]
                · have hCond : (profile.usesHierarchy && profile.mode != .frozen) = true := by
                    simp [hHier, hF]
                  have hNf : (profile.mode != .frozen) = true := by simp [hF]
                  simp only [hCond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  simp only [hNf, ↓reduceIte, ← hPrepDef, hServe, hPh, ← hFreeDef, hPot, hDec,
                    selectPhase1Ending]
                  rfl
              rw [hFlag]
              exact hSk slot
            | discounted =>
              let est := comparisonValue .discounted
                (free.runtime.lifecycle.consumers.metaController.snapshot (count := metaCount)
                  features free.metaRate)
              let closed := free.closeOption (modelOperations .discounted dimension) features cl
                reward est
              have hClose := closeOption_coupled free features cl reward est
              obtain ⟨hC, hR, hM, hSrc, hMF, hMA, hSk⟩ :=
                atBoundary_phase1 before closed.1 planSel features declared reward goal none
                  (some closed.2) (some optSlot) next decision (hClose.1.trans hFreeCore)
                  (hClose.2.1.trans hFreeRec) (hClose.2.2.2.1.trans hFreeMeta)
                  (fun hNf => hClose.2.2.1.trans (hFreeGap hNf))
                  (fun _ h => by cases h)
                  (fun slot => by
                    obtain ⟨hFol, hNoT, hT⟩ := hClose.2.2.2.2 slot
                    refine ⟨fun hNe => ?_, fun hEq => ?_⟩
                    · have hNe' : optSlot ≠ slot := fun h => hNe (congrArg some h)
                      exact (hNoT (Or.inr (Or.inl hNe'))).trans (hFreeSk slot)
                    · have hEq' : optSlot = slot := Option.some.inj hEq
                      refine ⟨rfl, fun hF => (hNoT (Or.inr (Or.inr hF))).trans (hFreeSk slot),
                        fun hNf => ?_⟩
                      obtain ⟨hP, hM⟩ := hT rfl hEq' hNf
                      rw [hFreeCore.2.2.2, hFreeSk slot] at hP
                      rw [hFreeSk slot] at hM
                      exact ⟨hFol.trans (by rw [hFreeSk slot, ← hEq']; exact hOptUnlinked), hP, hM⟩)
                  hExec
              refine ⟨hC, hR, (fun h => by rw [hM] at h; cases h),
                fun _ => ⟨hSrc, hHier, hMF, hMA⟩, fun slot => ?_⟩
              have hFlag : selectPhase1Flags before (modelOperations .discounted dimension)
                  (planningBoundary planSel) features declared reward goal slot =
                  if profile.mode != .frozen then
                    boundaryPhase1Flags closed.1 (planningBoundary planSel) features declared none
                      (some optSlot) slot
                  else (false, false) := by
                unfold selectPhase1Flags
                by_cases hF : profile.mode = .frozen
                · simp [hHier, hF]
                · have hCond : (profile.usesHierarchy && profile.mode != .frozen) = true := by
                    simp [hHier, hF]
                  have hNf : (profile.mode != .frozen) = true := by simp [hF]
                  simp only [hCond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  simp only [hNf, ↓reduceIte, ← hPrepDef, hServe, hPh, ← hFreeDef, hPot, hDec,
                    selectPhase1Ending]
                  rfl
              rw [hFlag]
              exact hSk slot
    · have hNoHier : profile.usesHierarchy = false := Bool.eq_false_iff.mpr hHier
      simp only [hNoHier, Bool.not_false, ↓reduceIte, pure, Option.some.injEq] at hExec
      obtain ⟨hN, hD⟩ := Prod.mk.inj hExec
      refine ⟨by rw [← hN]; exact hPrepCore, fun _ => by rw [← hN]; exact hPrepRec,
        fun _ => ⟨by rw [← hN]; exact hPrepMeta, fun hH => by rw [hNoHier] at hH; cases hH⟩,
        (fun hSome => by rw [← hD] at hSome; cases hSome), fun slot => ?_⟩
      have hFlag : selectPhase1Flags before (modelOperations criterion dimension)
          (planningBoundary planSel) features declared reward goal slot = (false, false) := by
        unfold selectPhase1Flags; simp [hNoHier]
      rw [hFlag]
      left
      have hSk : next.runtime.lifecycle.consumers.skills.get slot =
          before.runtime.lifecycle.consumers.skills.get slot := by
        rw [← hN]
        simp [TemporalControl.withPhase, vec_get_eq, hPrepSkills]
      rw [hSk]
      exact ⟨rfl, .refl _, .refl _⟩

private theorem drawBoundary_settle_phase1
    (before enter : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (reward : Binary32) (goal : Bool)
    (closing : Option (Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen))))
    (est : Binary32)
    (drawnNext : TemporalControl interface profile config criterion dimension)
    (owed : Owed interface profile config criterion dimension)
    (decision : TemporalDecision interface.actions)
    (hHier : profile.usesHierarchy = true)
    (hCore : KeepsCore enter before)
    (hRec : enter.runtime.references.recent = before.runtime.references.recent)
    (hMeta : enter.runtime.lifecycle.consumers.metaController =
      before.runtime.lifecycle.consumers.metaController)
    (hGap : enter.gap = before.gap)
    (hOldNone : ∀ cl, closing = some cl →
      cl.oldOwner = none ∧
        (enter.runtime.lifecycle.consumers.skills.get cl.slot).following = none)
    (hEnterSkills : ∀ slot, enter.runtime.lifecycle.consumers.skills.get slot =
      before.runtime.lifecycle.consumers.skills.get slot)
    (hExec : enter.drawBoundary (planningBoundary .none) features declared closing est =
      some (drawnNext, owed, decision)) :
    let settled := drawnNext.settle owed (modelOperations criterion dimension) features reward goal
    KeepsCore settled before ∧
    settled.runtime.references.recent = before.runtime.references.recent ∧
    decision.metaDecision.isSome = true ∧
    decision.source ≠ .explorationContinuation ∧
    (profile.mode = .frozen →
      MetaRefreshStep before.runtime.lifecycle.consumers.metaController
        settled.runtime.lifecycle.consumers.metaController) ∧
    (profile.mode ≠ .frozen →
      ∃ mRef, MetaRefreshStep before.runtime.lifecycle.consumers.metaController mRef ∧
        DirectMetaOp features before.gap reward before.average.rate mRef
          settled.runtime.lifecycle.consumers.metaController) ∧
    ∀ slot,
      Phase1SkillSpec features reward before.average.rate before settled
        (if profile.mode != .frozen then
          boundaryPhase1Flags enter (planningBoundary .none) features declared closing none slot
         else (false, false)) slot := by
  unfold TemporalControl.drawBoundary at hExec
  dsimp only at hExec
  set ref := enter.refreshFree closing with hRefDef
  set planned := ref.1.planFree (planningBoundary .none) features with hPlanDef
  set drawn := planned.drawMeta features with hDrawnDef
  have hRef := refreshFree_closing_structure enter closing (fun cl h => (hOldNone cl h).1)
  have hPlan := planFree_structure ref.1 .none features
  have hDrawnCore : KeepsCore drawn.1 before := hPlan.1.trans (hRef.1.trans hCore)
  have hDrawnRec : drawn.1.runtime.references.recent = before.runtime.references.recent :=
    (hPlan.2.2.2.2.1 (Or.inl rfl)).2.trans (hRef.2.1.trans hRec)
  have hDrawnMeta : drawn.1.runtime.lifecycle.consumers.metaController =
      ref.1.runtime.lifecycle.consumers.metaController :=
    (hPlan.2.2.2.2.1 (Or.inl rfl)).1
  have hDrawnGap : drawn.1.gap = before.gap := hPlan.2.2.1.trans (hRef.2.2.1.trans hGap)
  have hDrawnSkills : drawn.1.runtime.lifecycle.consumers.skills =
      ref.1.runtime.lifecycle.consumers.skills := hPlan.2.1
  have hMetaRef : MetaRefreshStep before.runtime.lifecycle.consumers.metaController
      ref.1.runtime.lifecycle.consumers.metaController := hMeta ▸ hRef.2.2.2.1
  have hRefSkills := hRef.2.2.2.2.1
  have hOweProps : ∀ (s : TemporalControl interface profile config criterion dimension),
      KeepsCore (s.oweReward reward) s ∧
      (s.oweReward reward).runtime.references.recent = s.runtime.references.recent ∧
      (s.oweReward reward).runtime.lifecycle.consumers.metaController =
        s.runtime.lifecycle.consumers.metaController ∧
      (s.oweReward reward).runtime.lifecycle.consumers.skills =
        s.runtime.lifecycle.consumers.skills ∧
      (s.oweReward reward).activeSlot = s.activeSlot ∧
      (profile.mode ≠ .frozen →
        (s.oweReward reward).gap = s.gap.accumulate reward criterion.rule.gamma) := by
    intro s
    unfold TemporalControl.oweReward
    refine ⟨by split <;> exact KeepsCore.refl _, by split <;> rfl, by split <;> rfl,
      by split <;> rfl, by split <;> rfl, fun hNf => ?_⟩
    have hC : (profile.usesHierarchy && profile.mode != .frozen) = true := by simp [hHier, hNf]
    simp only [hC, ↓reduceIte]
    rfl
  have hCloseMatch : ∀ (s : TemporalControl interface profile config criterion dimension),
      KeepsCore s before →
      s.runtime.references.recent = before.runtime.references.recent →
      s.runtime.lifecycle.consumers.metaController =
        ref.1.runtime.lifecycle.consumers.metaController →
      s.runtime.lifecycle.consumers.skills = ref.1.runtime.lifecycle.consumers.skills →
      s.gap = before.gap →
      let afterOwe := s.oweReward reward
      let afterCl := match ref.2.map fun cl => (cl, terminalValue criterion drawn.2 est) with
        | none => afterOwe
        | some pair =>
          (afterOwe.closeOption (modelOperations criterion dimension) features pair.1 reward
            pair.2).1
      let afterMeta := afterCl.learnMeta features drawn.2
      let effClosed : Option (Fin Acorn.FeatureConstants.skillCount) :=
        match ref.2 with
        | some cl => if (profile.mode != .frozen) && cl.oldOwner.isNone then some cl.slot else none
        | none => none
      KeepsCore afterMeta before ∧
      afterMeta.runtime.references.recent = before.runtime.references.recent ∧
      afterMeta.activeSlot = s.activeSlot ∧
      (profile.mode = .frozen →
        MetaRefreshStep before.runtime.lifecycle.consumers.metaController
          afterMeta.runtime.lifecycle.consumers.metaController) ∧
      (profile.mode ≠ .frozen →
        ∃ mRef, MetaRefreshStep before.runtime.lifecycle.consumers.metaController mRef ∧
          DirectMetaOp features before.gap reward before.average.rate mRef
            afterMeta.runtime.lifecycle.consumers.metaController) ∧
      (∀ slot,
        let bSk := before.runtime.lifecycle.consumers.skills.get slot
        let aSk := afterMeta.runtime.lifecycle.consumers.skills.get slot
        aSk.following = (ref.1.runtime.lifecycle.consumers.skills.get slot).following ∧
        aSk.interest = (ref.1.runtime.lifecycle.consumers.skills.get slot).interest ∧
        (effClosed ≠ some slot →
          PolicyRefreshStep bSk.policy aSk.policy ∧ ModelRefreshStep bSk.model aSk.model) ∧
        (effClosed = some slot →
          profile.mode ≠ .frozen ∧
          aSk.following = none ∧
          SinglePolicyUpdate features reward before.average.rate bSk.policy aSk.policy ∧
          SingleModelUpdate features reward bSk.model aSk.model)) := by
    intro s hSC hSR hSM hSS hSG
    have hOwe := hOweProps s
    let afterOwe := s.oweReward reward
    have hOweC : KeepsCore afterOwe before := hOwe.1.trans hSC
    have hOweR : afterOwe.runtime.references.recent = before.runtime.references.recent :=
      hOwe.2.1.trans hSR
    have hOweM : afterOwe.runtime.lifecycle.consumers.metaController =
        ref.1.runtime.lifecycle.consumers.metaController := hOwe.2.2.1.trans hSM
    have hOweS : afterOwe.runtime.lifecycle.consumers.skills =
        ref.1.runtime.lifecycle.consumers.skills := hOwe.2.2.2.1.trans hSS
    have hOweA : afterOwe.activeSlot = s.activeSlot := hOwe.2.2.2.2.1
    have hOweG : profile.mode ≠ .frozen →
        afterOwe.gap = before.gap.accumulate reward criterion.rule.gamma := fun hNf =>
      (hOwe.2.2.2.2.2 hNf).trans (by rw [hSG])
    have hFinishMeta : ∀ (st : TemporalControl interface profile config criterion dimension),
        KeepsCore st before →
        st.runtime.references.recent = before.runtime.references.recent →
        st.runtime.lifecycle.consumers.metaController =
          ref.1.runtime.lifecycle.consumers.metaController →
        st.activeSlot = s.activeSlot →
        (profile.mode ≠ .frozen →
          st.gap = before.gap.accumulate reward criterion.rule.gamma) →
        KeepsCore (st.learnMeta features drawn.2) before ∧
        (st.learnMeta features drawn.2).runtime.references.recent =
          before.runtime.references.recent ∧
        (st.learnMeta features drawn.2).activeSlot = s.activeSlot ∧
        (st.learnMeta features drawn.2).runtime.lifecycle.consumers.skills =
          st.runtime.lifecycle.consumers.skills ∧
        (profile.mode = .frozen →
          MetaRefreshStep before.runtime.lifecycle.consumers.metaController
            (st.learnMeta features drawn.2).runtime.lifecycle.consumers.metaController) ∧
        (profile.mode ≠ .frozen →
          ∃ mRef, MetaRefreshStep before.runtime.lifecycle.consumers.metaController mRef ∧
            DirectMetaOp features before.gap reward before.average.rate mRef
              (st.learnMeta features drawn.2).runtime.lifecycle.consumers.metaController) := by
      intro st hC' hR' hM' hA' hG'
      rw [TemporalControl.learnMeta_eq]
      refine ⟨by split <;> exact hC', by split <;> exact hR', by split <;> exact hA',
        by split <;> rfl,
        fun hF => by simp only [hF, beq_self_eq_true, ↓reduceIte, hM']; exact hMetaRef,
        fun hNf => ?_⟩
      have nf : (profile.mode == .frozen) = false := by simp [hNf]
      simp only [nf, Bool.false_eq_true, ↓reduceIte, hM', hG' hNf, hC'.2.2.2]
      exact ⟨ref.1.runtime.lifecycle.consumers.metaController, hMetaRef,
        DirectMetaOp.policyStep _ drawn.2⟩
    cases hR2 : ref.2 with
    | none =>
      simp only [Option.map_none]
      obtain ⟨h1, h2, h3, hSkLm, h4, h5⟩ :=
        hFinishMeta afterOwe hOweC hOweR hOweM hOweA hOweG
      refine ⟨h1, h2, h3, h4, h5, fun slot => ?_⟩
      rw [hSkLm]
      have hSk : afterOwe.runtime.lifecycle.consumers.skills.get slot =
          ref.1.runtime.lifecycle.consumers.skills.get slot := by simp [vec_get_eq, hOweS]
      rw [hSk]
      obtain ⟨hPolR, hModR, _⟩ := hRefSkills slot
      exact ⟨rfl, rfl, fun _ => ⟨hEnterSkills slot ▸ hPolR, hEnterSkills slot ▸ hModR⟩,
        (fun h => by cases h)⟩
    | some cl' =>
      simp only [Option.map_some]
      have hClSome : ∃ cl0, closing = some cl0 := by
        cases hCl : closing with
        | none =>
          have hNone := hRef.2.2.2.2.2.1 hCl
          rw [hR2] at hNone
          cases hNone
        | some cl0 => exact ⟨cl0, rfl⟩
      obtain ⟨cl0, hClosingEq⟩ := hClSome
      obtain ⟨_, hCl0Fol⟩ := hOldNone cl0 hClosingEq
      obtain ⟨cl'', hRef2Eq, hClSlot, _, _⟩ := hRef.2.2.2.2.2.2 cl0 hClosingEq
      rw [hR2] at hRef2Eq
      have hClEq : cl' = cl'' := Option.some.inj hRef2Eq
      subst hClEq
      let clRes := afterOwe.closeOption (modelOperations criterion dimension) features cl' reward
        (terminalValue criterion drawn.2 est)
      have hCl := closeOption_coupled afterOwe features cl' reward
        (terminalValue criterion drawn.2 est)
      have hClAct : clRes.1.activeSlot = s.activeSlot := by
        have hEq := afterOwe.closeOption_eq (modelOperations criterion dimension) features cl'
          reward (terminalValue criterion drawn.2 est)
        change (afterOwe.closeOption (modelOperations criterion dimension) features cl' reward
          (terminalValue criterion drawn.2 est)).1.activeSlot = s.activeSlot
        rw [hEq]
        cases cl'.oldOwner <;> exact hOweA
      obtain ⟨h1, h2, h3, hSkLm, h4, h5⟩ := hFinishMeta clRes.1 (hCl.1.trans hOweC)
        (hCl.2.1.trans hOweR) (hCl.2.2.2.1.trans hOweM) hClAct
        (fun hNf => hCl.2.2.1.trans (hOweG hNf))
      refine ⟨h1, h2, h3, h4, h5, fun slot => ?_⟩
      rw [hSkLm]
      obtain ⟨hFolEq, hNoT, hT⟩ := hCl.2.2.2.2 slot
      obtain ⟨hPolR, hModR, _⟩ := hRefSkills slot
      have hFolRef : (clRes.1.runtime.lifecycle.consumers.skills.get slot).following =
          (ref.1.runtime.lifecycle.consumers.skills.get slot).following :=
        hFolEq.trans (by simp [vec_get_eq, hOweS])
      have hIntRef : (clRes.1.runtime.lifecycle.consumers.skills.get slot).interest =
          (ref.1.runtime.lifecycle.consumers.skills.get slot).interest := by
        have hEq := afterOwe.closeOption_eq (modelOperations criterion dimension) features cl'
          reward (terminalValue criterion drawn.2 est)
        change ((afterOwe.closeOption (modelOperations criterion dimension) features cl' reward
          (terminalValue criterion drawn.2 est)).1.runtime.lifecycle.consumers.skills.get
          slot).interest = _
        rw [hEq]
        cases cl'.oldOwner with
        | some _ => simp [vec_get_eq, hOweS]
        | none =>
          by_cases hEqS : cl'.slot = slot
          · subst hEqS
            simp [TemporalControl.withSkill, vec_get_eq, Skill.endTemporal_interest, hOweS]
          · have hNeVal : cl'.slot.val ≠ slot.val := fun h => hEqS (Fin.ext h)
            simp [TemporalControl.withSkill, vec_get_eq,
              Vector.getElem_set_ne cl'.slot.isLt slot.isLt hNeVal, hOweS]
      refine ⟨hFolRef, hIntRef, ?_, ?_⟩
      · intro hNe
        by_cases hF : profile.mode = .frozen
        · have hEq := hNoT (Or.inr (Or.inr hF))
          rw [hEq]
          have hSk : afterOwe.runtime.lifecycle.consumers.skills.get slot =
              ref.1.runtime.lifecycle.consumers.skills.get slot := by simp [vec_get_eq, hOweS]
          rw [hSk]
          exact ⟨hEnterSkills slot ▸ hPolR, hEnterSkills slot ▸ hModR⟩
        · have hNf : (profile.mode != .frozen) = true := by simp [hF]
          cases hOld : cl'.oldOwner with
          | some _ =>
            have hEq := hNoT (Or.inl (by simp [hOld]))
            rw [hEq]
            have hSk : afterOwe.runtime.lifecycle.consumers.skills.get slot =
                ref.1.runtime.lifecycle.consumers.skills.get slot := by simp [vec_get_eq, hOweS]
            rw [hSk]
            exact ⟨hEnterSkills slot ▸ hPolR, hEnterSkills slot ▸ hModR⟩
          | none =>
            have hSlotNe : cl'.slot ≠ slot := by
              intro hEqS
              apply hNe
              simp [hNf, hOld, hEqS]
            have hEq := hNoT (Or.inr (Or.inl hSlotNe))
            rw [hEq]
            have hSk : afterOwe.runtime.lifecycle.consumers.skills.get slot =
                ref.1.runtime.lifecycle.consumers.skills.get slot := by simp [vec_get_eq, hOweS]
            rw [hSk]
            exact ⟨hEnterSkills slot ▸ hPolR, hEnterSkills slot ▸ hModR⟩
      · intro hEq
        by_cases hF : profile.mode = .frozen
        · simp [hF] at hEq
        · have hNf : (profile.mode != .frozen) = true := by simp [hF]
          cases hOld : cl'.oldOwner with
          | some _ => simp [hOld] at hEq
          | none =>
            simp only [hNf, hOld, Option.isNone_none, Bool.and_self, ↓reduceIte,
              Option.some.injEq] at hEq
            obtain ⟨hPolOp, hModOp⟩ := hT hOld hEq hF
            rw [hOweC.2.2.2] at hPolOp
            have hSk : afterOwe.runtime.lifecycle.consumers.skills.get slot =
                ref.1.runtime.lifecycle.consumers.skills.get slot := by simp [vec_get_eq, hOweS]
            rw [hSk] at hPolOp hModOp
            have hFolN :
                (clRes.1.runtime.lifecycle.consumers.skills.get slot).following = none := by
              rw [hFolRef, ← hEq, hClSlot]
              exact (hRefSkills cl0.slot).2.2 hCl0Fol
            exact ⟨hF, hFolN,
              ⟨_, _, _, hEnterSkills slot ▸ hPolR, hPolOp, .refl _, SameControllerWeights.refl _⟩,
              ⟨_, _, _, hEnterSkills slot ▸ hModR, hModOp, .refl _, SameModelWeights.refl _⟩⟩
  cases hMeta : skillOfMeta drawn.2.action with
  | none =>
    simp only [hMeta, Option.some.injEq] at hExec
    obtain ⟨rfl, hExec'⟩ := Prod.mk.inj hExec
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hExec'
    let prim := drawn.1.choosePrimitive features drawn.2.snapshot.values (some drawn.2)
      (ref.2.map closingEvent)
    obtain ⟨hC, hR, _, hMF, hMA, hSk⟩ := hCloseMatch prim.1 hDrawnCore hDrawnRec hDrawnMeta
      hDrawnSkills hDrawnGap
    refine ⟨hC, hR, rfl, by dsimp only [TemporalControl.choosePrimitive]; split <;> decide,
      hMF, hMA, fun slot => ?_⟩
    obtain ⟨_, _, hNoCl, hIsCl⟩ := hSk slot
    by_cases hF : profile.mode = .frozen
    · have hFb : (profile.mode != .frozen) = false := by simp [hF]
      have hNe : (match ref.2 with
          | some cl => if (profile.mode != .frozen) && cl.oldOwner.isNone then some cl.slot
              else none
          | none => none) ≠ some slot := by
        cases ref.2 <;> simp [hFb]
      simp only [hFb, Bool.false_eq_true, ↓reduceIte]
      left
      exact ⟨rfl, (hNoCl hNe).1, (hNoCl hNe).2⟩
    · have hNf : (profile.mode != .frozen) = true := by simp [hF]
      have hFlag : boundaryPhase1Flags enter (planningBoundary .none) features declared closing
          none slot =
          let b := match ref.2 with
            | some cl => cl.slot == slot && cl.oldOwner.isNone
            | none => false
          (b, b) := by
        unfold boundaryPhase1Flags
        have hNoneSlot : (none == some slot) = false := rfl
        simp only [← hRefDef, ← hPlanDef, ← hDrawnDef, hMeta, hNoneSlot, Bool.false_or,
          Bool.or_false]
      simp only [hNf, ↓reduceIte]
      rw [hFlag]
      cases hR2 : ref.2 with
      | none =>
        simp only [hR2] at hNoCl ⊢
        left
        exact ⟨rfl, (hNoCl (fun h => by cases h)).1, (hNoCl (fun h => by cases h)).2⟩
      | some cl' =>
        simp only [hR2] at hNoCl hIsCl ⊢
        by_cases hHit : cl'.slot = slot ∧ cl'.oldOwner = none
        · have hB : (cl'.slot == slot && cl'.oldOwner.isNone) = true := by
            simp [hHit.1, hHit.2]
          simp only [hB]
          obtain ⟨_, hFolN, hPol1, hMod1⟩ := hIsCl (by simp [hNf, hHit.1, hHit.2])
          right
          exact ⟨Or.inr (Or.inl hFolN), (fun h => by cases h), fun _ => hPol1,
            (fun h => by cases h), fun _ => hMod1⟩
        · have hB : (cl'.slot == slot && cl'.oldOwner.isNone) = false := by
            cases hOld : cl'.oldOwner with
            | some _ => simp
            | none =>
              have hNeS : cl'.slot ≠ slot := fun h => hHit ⟨h, hOld⟩
              simp [hNeS]
          simp only [hB]
          have hNe : (if (profile.mode != .frozen) && cl'.oldOwner.isNone then some cl'.slot
              else none) ≠ some slot := by
            cases hOld : cl'.oldOwner with
            | some _ => simp
            | none =>
              have hNeS : cl'.slot ≠ slot := fun h => hHit ⟨h, hOld⟩
              simp [hNf, hNeS]
          left
          exact ⟨rfl, (hNoCl hNe).1, (hNoCl hNe).2⟩
  | some startSlot =>
    simp only [hMeta] at hExec
    cases hPot : (drawn.1.runtime.lifecycle.consumers.skills.get startSlot).interest.potential
        features declared with
    | none => simp [hPot, bind, Option.bind] at hExec
    | some pot =>
      simp only [hPot, bind, Option.bind, pure, Option.some.injEq] at hExec
      obtain ⟨hDN, hExec'⟩ := Prod.mk.inj hExec
      obtain ⟨hO, hD⟩ := Prod.mk.inj hExec'
      let skDrawn := drawn.1.runtime.lifecycle.consumers.skills.get startSlot
      let first := (skDrawn.frozenPolicy features drawn.1.skillRate).drawPersistent
        drawn.1.runtime.references.rng
      let drawnS := { drawn.1.withPhase
        (Occupancy.afterOption startSlot (OptionActivation.first _ pot) first.1.run) with
        runtime := { (drawn.1.withPhase
          (Occupancy.afterOption startSlot (OptionActivation.first _ pot) first.1.run)).runtime with
          references := { (drawn.1.withPhase
            (Occupancy.afterOption startSlot (OptionActivation.first _ pot)
              first.1.run)).runtime.references with rng := first.2 } } }
      have hDrawnSAct : drawnS.activeSlot = some startSlot :=
        Occupancy.afterOption_executing startSlot _ _
      obtain ⟨hMC, hMR, hMAct, hMF, hMA, hMSk⟩ := hCloseMatch drawnS hDrawnCore hDrawnRec
        hDrawnMeta hDrawnSkills hDrawnGap
      let metaDone := (match ref.2.map fun cl => (cl, terminalValue criterion drawn.2 est) with
        | none => drawnS.oweReward reward
        | some pair =>
          ((drawnS.oweReward reward).closeOption (modelOperations criterion dimension) features
            pair.1 reward pair.2).1).learnMeta features drawn.2
      have hStartEq := metaDone.startOption_eq (modelOperations criterion dimension) features
        ⟨startSlot, pot, first.1⟩ goal (comparisonValue criterion drawn.2.snapshot) reward
      have hSettleEq :
          drawnNext.settle owed (modelOperations criterion dimension) features reward goal =
          metaDone.startOption (modelOperations criterion dimension) features
            ⟨startSlot, pot, first.1⟩ goal (comparisonValue criterion drawn.2.snapshot) reward := by
        rw [← hDN, ← hO]
        rfl
      dsimp only
      rw [hSettleEq, ← hD]
      have hSCore : KeepsCore (metaDone.startOption (modelOperations criterion dimension) features
          ⟨startSlot, pot, first.1⟩ goal (comparisonValue criterion drawn.2.snapshot) reward)
          before := by rw [hStartEq]; exact hMC
      have hSRec : (metaDone.startOption (modelOperations criterion dimension) features
          ⟨startSlot, pot, first.1⟩ goal (comparisonValue criterion drawn.2.snapshot)
          reward).runtime.references.recent = before.runtime.references.recent := by
        rw [hStartEq]; exact hMR
      have hSMeta : (metaDone.startOption (modelOperations criterion dimension) features
          ⟨startSlot, pot, first.1⟩ goal (comparisonValue criterion drawn.2.snapshot)
          reward).runtime.lifecycle.consumers.metaController =
          metaDone.runtime.lifecycle.consumers.metaController := by rw [hStartEq]; rfl
      have hSAct : (metaDone.startOption (modelOperations criterion dimension) features
          ⟨startSlot, pot, first.1⟩ goal (comparisonValue criterion drawn.2.snapshot)
          reward).activeSlot = some startSlot := by
        rw [hStartEq]; exact hMAct.trans hDrawnSAct
      refine ⟨hSCore, hSRec, rfl, (fun h => by cases h), fun hF => hSMeta ▸ hMF hF,
        fun hNf => hSMeta ▸ hMA hNf, fun slot => ?_⟩
      obtain ⟨hFolRef, hIntRef, hNoCl, hIsCl⟩ := hMSk slot
      have hPotRef : (ref.1.runtime.lifecycle.consumers.skills.get startSlot).interest.potential
          features declared = some pot := by
        rw [← hDrawnSkills]; exact hPot
      by_cases hStart : startSlot = slot
      · subst hStart
        let settledM := (metaDone.runtime.lifecycle.consumers.skills.get
          startSlot).settleTemporal (modelOperations criterion dimension)
          metaDone.valueFunction features pot goal (comparisonValue criterion drawn.2.snapshot)
          metaDone.skillRate reward before.average.rate (profile.mode != .frozen)
        let begunM := settledM.beginTemporal (modelOperations criterion dimension) features pot
          (profile.mode != .frozen) metaDone.skillRate
        have hAfterSk :
            ((metaDone.startOption (modelOperations criterion dimension) features
              ⟨startSlot, pot, first.1⟩ goal (comparisonValue criterion drawn.2.snapshot)
              reward).runtime.lifecycle.consumers.skills.get startSlot) =
            begunM.1.creditTemporal (modelOperations criterion dimension) begunM.2.1 begunM.2.2
              first.1 reward before.average.rate := by
          rw [hStartEq]
          dsimp only [TemporalControl.withSkill, begunM, settledM]
          rw [vec_get_eq, Vector.getElem_set_self, Skill.startTemporal_def]
          have hMetaAvg : metaDone.average = before.average := hMC.2.2.2
          rw [hMetaAvg]
        have hBegunW := skill_begin_then_creditTemporal_preserves_weights settledM
          features pot (profile.mode != .frozen) metaDone.skillRate first.1 reward
          before.average.rate
        by_cases hF : profile.mode = .frozen
        · have hFb : (profile.mode != .frozen) = false := by simp [hF]
          have hNe : (match ref.2 with
              | some cl => if (profile.mode != .frozen) && cl.oldOwner.isNone then some cl.slot
                  else none
              | none => none) ≠ some startSlot := by cases ref.2 <;> simp [hFb]
          have hSettleId : settledM =
              metaDone.runtime.lifecycle.consumers.skills.get startSlot := by
            unfold settledM
            rw [Skill.settleTemporal_def]
            simp only [hFb, Bool.false_eq_true, ↓reduceIte]
          simp only [hFb, Bool.false_eq_true, ↓reduceIte]
          right
          refine ⟨Or.inl hSAct, fun _ => ?_, (fun h => by cases h), fun _ => ?_,
            (fun h => by cases h)⟩
          · refine ⟨_, (hNoCl hNe).1, ?_⟩
            rw [hAfterSk]
            exact hBegunW.1.trans (by rw [hSettleId]; exact SameControllerWeights.refl _)
          · refine ⟨_, (hNoCl hNe).2, ?_⟩
            rw [hAfterSk]
            exact hBegunW.2.trans (by rw [hSettleId]; exact SameModelWeights.refl _)
        · have hNf : (profile.mode != .frozen) = true := by simp [hF]
          simp only [hNf, ↓reduceIte]
          by_cases hClosedHit :
              (match ref.2 with
               | some cl => if (profile.mode != .frozen) && cl.oldOwner.isNone then some cl.slot
                   else none
               | none => none) = some startSlot
          · obtain ⟨_, hFolN, hPol1, hMod1⟩ := hIsCl hClosedHit
            have hFlagTrue : boundaryPhase1Flags enter (planningBoundary .none) features declared
                closing none startSlot = (true, true) := by
              unfold boundaryPhase1Flags
              cases hR2 : ref.2 with
              | none => rw [hR2] at hClosedHit; cases hClosedHit
              | some cl' =>
                rw [hR2] at hClosedHit
                cases hOld : cl'.oldOwner with
                | some _ => simp [hOld] at hClosedHit
                | none =>
                  simp only [hNf, hOld, Option.isNone_none, Bool.and_self, ↓reduceIte,
                    Option.some.injEq] at hClosedHit
                  simp only [← hRefDef, hR2, hClosedHit, hOld, beq_self_eq_true, Option.isNone_none,
                    Bool.and_self, Bool.or_true, Bool.true_or]
            have hSettleId : settledM =
                metaDone.runtime.lifecycle.consumers.skills.get startSlot := by
              unfold settledM
              rw [Skill.settleTemporal_def]
              simp only [hNf, ↓reduceIte]
              exact (settleFollowing_coupled _ _ _ _ _ _ _ _ _).1 hFolN
            rw [hFlagTrue]
            right
            refine ⟨Or.inl hSAct, (fun h => by cases h), fun _ => ?_,
              (fun h => by cases h), fun _ => ?_⟩
            · obtain ⟨p1, p2, p3, hr1, hop, hr2, hw⟩ := hPol1
              refine ⟨p1, p2, p3, hr1, hop, hr2, ?_⟩
              rw [hAfterSk]
              exact hBegunW.1.trans (by rw [hSettleId]; exact hw)
            · obtain ⟨m1, m2, m3, hr1, hop, hr2, hw⟩ := hMod1
              refine ⟨m1, m2, m3, hr1, hop, hr2, ?_⟩
              rw [hAfterSk]
              exact hBegunW.2.trans (by rw [hSettleId]; exact hw)
          · obtain ⟨hRefPol, hRefMod⟩ := hNoCl hClosedHit
            have hClFalse : (match ref.2 with
                | some cl => cl.slot == startSlot && cl.oldOwner.isNone
                | none => false) = false := by
              cases hR2 : ref.2 with
              | none => rfl
              | some cl' =>
                rw [hR2] at hClosedHit
                cases hOld : cl'.oldOwner with
                | some _ => simp [hOld]
                | none =>
                  have hNeS : cl'.slot ≠ startSlot := fun h => hClosedHit (by simp [hNf, hOld, h])
                  simp [hNeS]
            have hFlagEq : boundaryPhase1Flags enter (planningBoundary .none) features declared
                closing none startSlot =
                match (metaDone.runtime.lifecycle.consumers.skills.get startSlot).following with
                | some f => (true, f.live)
                | none => (false, false) := by
              unfold boundaryPhase1Flags
              have hNoneSlot : (none == some startSlot) = false := rfl
              simp only [← hRefDef, ← hPlanDef, ← hDrawnDef, hNoneSlot, hClFalse, hMeta,
                beq_self_eq_true, ↓reduceIte, Bool.false_or, hPotRef, ← hFolRef]
              cases (metaDone.runtime.lifecycle.consumers.skills.get startSlot).following <;> rfl
            rw [hFlagEq]
            cases hFol : (metaDone.runtime.lifecycle.consumers.skills.get startSlot).following with
            | none =>
              have hSettleId : settledM =
                  metaDone.runtime.lifecycle.consumers.skills.get startSlot := by
                unfold settledM
                rw [Skill.settleTemporal_def]
                simp only [hNf, ↓reduceIte]
                exact (settleFollowing_coupled _ _ _ _ _ _ _ _ _).1 hFol
              right
              refine ⟨Or.inl hSAct, fun _ => ?_, (fun h => by cases h),
                fun _ => ?_, (fun h => by cases h)⟩
              · refine ⟨_, hRefPol, ?_⟩
                rw [hAfterSk]
                exact hBegunW.1.trans (by rw [hSettleId]; exact SameControllerWeights.refl _)
              · refine ⟨_, hRefMod, ?_⟩
                rw [hAfterSk]
                exact hBegunW.2.trans (by rw [hSettleId]; exact SameModelWeights.refl _)
            | some f =>
              have hSettle := (settleFollowing_coupled
                (metaDone.runtime.lifecycle.consumers.skills.get startSlot)
                metaDone.valueFunction features pot goal
                (comparisonValue criterion drawn.2.snapshot) reward metaDone.skillRate
                before.average.rate).2 f hFol
              have hSettleEq' : settledM =
                  (metaDone.runtime.lifecycle.consumers.skills.get startSlot).settleFollowing
                    (modelOperations criterion dimension) metaDone.valueFunction features pot goal
                    (comparisonValue criterion drawn.2.snapshot) metaDone.skillRate reward
                    before.average.rate := by
                unfold settledM
                rw [Skill.settleTemporal_def]
                simp only [hNf, ↓reduceIte]
              right
              refine ⟨Or.inl hSAct, (fun h => by cases h), fun _ => ?_,
                fun hUnlive => ?_, fun hLive => ?_⟩
              · refine ⟨_, _, _, hRefPol, hSettle.1, .refl _, ?_⟩
                rw [hAfterSk]
                exact hBegunW.1.trans (by rw [hSettleEq']; exact SameControllerWeights.refl _)
              · refine ⟨_, hRefMod, ?_⟩
                rw [hAfterSk]
                exact hBegunW.2.trans
                  (by rw [hSettleEq', hSettle.2.2 hUnlive]; exact SameModelWeights.refl _)
              · refine ⟨_, _, _, hRefMod, hSettle.2.1 hLive, .refl _, ?_⟩
                rw [hAfterSk]
                exact hBegunW.2.trans (by rw [hSettleEq']; exact SameModelWeights.refl _)
      · have hNeVal : startSlot.val ≠ slot.val := fun h => hStart (Fin.ext h)
        have hBeqS : (startSlot == slot) = false :=
          Bool.eq_false_iff.mpr fun h => hStart (beq_iff_eq.mp h)
        have hOtherSk :
            ((metaDone.startOption (modelOperations criterion dimension) features
              ⟨startSlot, pot, first.1⟩ goal (comparisonValue criterion drawn.2.snapshot)
              reward).runtime.lifecycle.consumers.skills.get slot) =
            metaDone.runtime.lifecycle.consumers.skills.get slot := by
          rw [hStartEq]
          simp [TemporalControl.withSkill, vec_get_eq,
            Vector.getElem_set_ne startSlot.isLt slot.isLt hNeVal]
        by_cases hF : profile.mode = .frozen
        · have hFb : (profile.mode != .frozen) = false := by simp [hF]
          have hNe : (match ref.2 with
              | some cl => if (profile.mode != .frozen) && cl.oldOwner.isNone then some cl.slot
                  else none
              | none => none) ≠ some slot := by cases ref.2 <;> simp [hFb]
          simp only [hFb, Bool.false_eq_true, ↓reduceIte]
          left
          rw [hOtherSk]
          exact ⟨rfl, (hNoCl hNe).1, (hNoCl hNe).2⟩
        · have hNf : (profile.mode != .frozen) = true := by simp [hF]
          have hFlag : boundaryPhase1Flags enter (planningBoundary .none) features declared closing
              none slot =
              let b := match ref.2 with
                | some cl => cl.slot == slot && cl.oldOwner.isNone
                | none => false
              (b, b) := by
            unfold boundaryPhase1Flags
            have hNoneSlot : (none == some slot) = false := rfl
            simp only [← hRefDef, ← hPlanDef, ← hDrawnDef, hMeta, hBeqS, hNoneSlot,
              Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.or_false]
          simp only [hNf, ↓reduceIte]
          rw [hFlag]
          cases hR2 : ref.2 with
          | none =>
            have hNe : (match ref.2 with
                | some cl => if (profile.mode != .frozen) && cl.oldOwner.isNone then some cl.slot
                    else none
                | none => none) ≠ some slot := by rw [hR2]; intro h; cases h
            left
            rw [hOtherSk]
            exact ⟨rfl, (hNoCl hNe).1, (hNoCl hNe).2⟩
          | some cl' =>
            by_cases hHit : cl'.slot = slot ∧ cl'.oldOwner = none
            · have hB : (cl'.slot == slot && cl'.oldOwner.isNone) = true := by
                simp [hHit.1, hHit.2]
              simp only [hB]
              obtain ⟨_, hFolN, hPol1, hMod1⟩ := hIsCl (by rw [hR2]; simp [hNf, hHit.1, hHit.2])
              right
              rw [hOtherSk]
              exact ⟨Or.inr (Or.inl hFolN), (fun h => by cases h), fun _ => hPol1,
                (fun h => by cases h), fun _ => hMod1⟩
            · have hB : (cl'.slot == slot && cl'.oldOwner.isNone) = false := by
                cases hOld : cl'.oldOwner with
                | some _ => simp
                | none =>
                  have hNeS : cl'.slot ≠ slot := fun h => hHit ⟨h, hOld⟩
                  simp [hNeS]
              simp only [hB]
              have hNe : (match ref.2 with
                  | some cl => if (profile.mode != .frozen) && cl.oldOwner.isNone then some cl.slot
                      else none
                  | none => none) ≠ some slot := by
                rw [hR2]
                cases hOld : cl'.oldOwner with
                | some _ => simp [hOld]
                | none =>
                  have hNeS : cl'.slot ≠ slot := fun h => hHit ⟨h, hOld⟩
                  simp [hNf, hNeS]
              left
              rw [hOtherSk]
              exact ⟨rfl, (hNoCl hNe).1, (hNoCl hNe).2⟩

private theorem drawFirst_phase1_coupled
    (before drawnNext : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (reward : Binary32) (goal : Bool)
    (owed : Owed interface profile config criterion dimension)
    (decision : TemporalDecision interface.actions)
    (hUnlinked : ExecutingUnlinked before)
    (hExec : before.drawFirst (modelOperations criterion dimension) (planningBoundary .none)
      features declared goal = some (drawnNext, owed, decision)) :
    let settled := drawnNext.settle owed (modelOperations criterion dimension) features reward goal
    KeepsCore settled before ∧
    settled.runtime.references.recent = before.runtime.references.recent ∧
    (decision.metaDecision.isSome = false →
      settled.runtime.lifecycle.consumers.metaController =
        before.runtime.lifecycle.consumers.metaController ∧
      (profile.usesHierarchy = true → profile.mode ≠ .frozen →
        decision.source = .explorationContinuation → decision.ended.isSome = true →
        settled.gap = before.gap.accumulate reward criterion.rule.gamma)) ∧
    (decision.metaDecision.isSome = true →
      decision.source ≠ .explorationContinuation ∧
      profile.usesHierarchy = true ∧
      (profile.mode = .frozen →
        MetaRefreshStep before.runtime.lifecycle.consumers.metaController
          settled.runtime.lifecycle.consumers.metaController) ∧
      (profile.mode ≠ .frozen →
        ∃ mRef, MetaRefreshStep before.runtime.lifecycle.consumers.metaController mRef ∧
          DirectMetaOp features before.gap reward before.average.rate mRef
            settled.runtime.lifecycle.consumers.metaController)) ∧
    ∀ slot,
      Phase1SkillSpec features reward before.average.rate before settled
        (drawPhase1Flags before (modelOperations criterion dimension)
          (planningBoundary .none) features declared goal slot) slot := by
  unfold TemporalControl.drawFirst at hExec
  dsimp only at hExec
  set prep := before.prepareDraw (modelOperations criterion dimension) features with hPrepDef
  have hPrepCore : KeepsCore prep before := by
    rw [hPrepDef]; unfold TemporalControl.prepareDraw; dsimp only; split <;> exact KeepsCore.refl _
  have hPrepRec : prep.runtime.references.recent = before.runtime.references.recent := by
    rw [hPrepDef]; unfold TemporalControl.prepareDraw; dsimp only; split <;> rfl
  have hPrepMeta : prep.runtime.lifecycle.consumers.metaController =
      before.runtime.lifecycle.consumers.metaController := by
    rw [hPrepDef]; unfold TemporalControl.prepareDraw; dsimp only; split <;> rfl
  have hPrepSkills : prep.runtime.lifecycle.consumers.skills =
      before.runtime.lifecycle.consumers.skills := by
    rw [hPrepDef]; unfold TemporalControl.prepareDraw; dsimp only; split <;> rfl
  have hPrepPhase : prep.runtime.references.phase = before.runtime.references.phase := by
    rw [hPrepDef]; unfold TemporalControl.prepareDraw; dsimp only; split <;> rfl
  have hPrepGap : prep.gap = before.gap := by
    rw [hPrepDef]; unfold TemporalControl.prepareDraw; dsimp only; split <;> rfl
  cases hServe : prep.serveDraw features with
  | some res =>
    rcases res with ⟨res1, res2, res3⟩
    have hServeEq : prep.serveDraw features = some (res1, res2, res3) := hServe
    simp only [hServe, pure, Option.some.injEq] at hExec
    obtain ⟨rfl, hExec'⟩ := Prod.mk.inj hExec
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hExec'
    unfold TemporalControl.serveDraw at hServe
    cases hPh : prep.runtime.references.phase with
    | idle => simp [hPh] at hServe
    | option _ _ => simp [hPh] at hServe
    | exploring committed =>
      simp only [hPh] at hServe
      cases hSrv : committed.run.serve with
      | none => simp [hSrv, bind, Option.bind] at hServe
      | some pair =>
        simp only [hSrv, bind, Option.bind, pure, Option.some.injEq] at hServe
        obtain ⟨hN, hServe'⟩ := Prod.mk.inj hServe
        obtain ⟨hSk, hD⟩ := Prod.mk.inj hServe'
        subst hN hSk hD
        have hIntCore : KeepsCore (prep.interrupt committed.origin).1 before := by
          cases committed.origin with
          | none => exact hPrepCore
          | some p => unfold TemporalControl.interrupt; dsimp only; split <;> exact hPrepCore
        have hIntRec : (prep.interrupt committed.origin).1.runtime.references.recent =
            before.runtime.references.recent := by
          cases committed.origin with
          | none => exact hPrepRec
          | some p => unfold TemporalControl.interrupt; dsimp only; split <;> exact hPrepRec
        have hIntMeta :
            (prep.interrupt committed.origin).1.runtime.lifecycle.consumers.metaController =
              before.runtime.lifecycle.consumers.metaController := by
          cases committed.origin with
          | none => exact hPrepMeta
          | some p => unfold TemporalControl.interrupt; dsimp only; split <;> exact hPrepMeta
        have hIntGap : (prep.interrupt committed.origin).1.gap = before.gap := by
          cases committed.origin with
          | none => exact hPrepGap
          | some p => unfold TemporalControl.interrupt; dsimp only; split <;> exact hPrepGap
        have hIntPolMod : ∀ slot,
            ((prep.interrupt committed.origin).1.runtime.lifecycle.consumers.skills.get
              slot).policy = (before.runtime.lifecycle.consumers.skills.get slot).policy ∧
            ((prep.interrupt committed.origin).1.runtime.lifecycle.consumers.skills.get
              slot).model = (before.runtime.lifecycle.consumers.skills.get slot).model := by
          intro slot
          cases committed.origin with
          | none =>
            change (prep.runtime.lifecycle.consumers.skills.get slot).policy = _ ∧
              (prep.runtime.lifecycle.consumers.skills.get slot).model = _
            simp [vec_get_eq, hPrepSkills]
          | some p =>
            unfold TemporalControl.interrupt
            dsimp only
            split
            · by_cases hEq : p.1.val = slot.val
              · have hS : p.1 = slot := Fin.ext hEq
                subst hS
                simp [TemporalControl.withSkill, vec_get_eq, hPrepSkills]
              · simp [TemporalControl.withSkill, vec_get_eq,
                  Vector.getElem_set_ne p.1.isLt slot.isLt hEq, hPrepSkills]
            · simp [vec_get_eq, hPrepSkills]
        have hOweS : ∀ s : TemporalControl interface profile config criterion dimension,
            KeepsCore (s.oweReward reward) s ∧
            (s.oweReward reward).runtime.references.recent = s.runtime.references.recent ∧
            (s.oweReward reward).runtime.lifecycle.consumers.metaController =
              s.runtime.lifecycle.consumers.metaController ∧
            (s.oweReward reward).runtime.lifecycle.consumers.skills =
              s.runtime.lifecycle.consumers.skills := fun s => by
          unfold TemporalControl.oweReward
          exact ⟨by split <;> exact KeepsCore.refl _, by split <;> rfl, by split <;> rfl,
            by split <;> rfl⟩
        have hSkipS : ∀ s : TemporalControl interface profile config criterion dimension,
            KeepsCore s.skipMeta s ∧
            s.skipMeta.runtime.references.recent = s.runtime.references.recent ∧
            s.skipMeta.runtime.lifecycle.consumers.metaController =
              s.runtime.lifecycle.consumers.metaController ∧
            s.skipMeta.runtime.lifecycle.consumers.skills =
              s.runtime.lifecycle.consumers.skills := fun s => by
          unfold TemporalControl.skipMeta
          exact ⟨by split <;> exact KeepsCore.refl _, by split <;> rfl, by split <;> rfl,
            by split <;> rfl⟩
        let woState := if profile.usesHierarchy = true then
          ((prep.interrupt committed.origin).1.withPhase
            (.exploring (.bare pair.2))).withoutPlanning
          else (prep.interrupt committed.origin).1.withPhase (.exploring (.bare pair.2))
        have hWoC : KeepsCore woState before := by unfold woState; split <;> exact hIntCore
        have hWoR : woState.runtime.references.recent = before.runtime.references.recent := by
          unfold woState; split <;> exact hIntRec
        have hWoM : woState.runtime.lifecycle.consumers.metaController =
            before.runtime.lifecycle.consumers.metaController := by
          unfold woState; split <;> exact hIntMeta
        have hWoG : woState.gap = before.gap := by unfold woState; split <;> exact hIntGap
        refine ⟨?_, ?_, fun _ => ⟨?_, fun hH hNf _ hEnd => ?_⟩, (fun h => by cases h),
          fun slot => ?_⟩
        · dsimp only [TemporalControl.settle]
          split
          · exact ((hSkipS _).1.trans (hOweS _).1).trans hWoC
          · exact (hOweS _).1.trans hWoC
        · dsimp only [TemporalControl.settle]
          split
          · exact ((hSkipS _).2.1.trans (hOweS _).2.1).trans hWoR
          · exact (hOweS _).2.1.trans hWoR
        · dsimp only [TemporalControl.settle]
          split
          · exact ((hSkipS _).2.2.1.trans (hOweS _).2.2.1).trans hWoM
          · exact (hOweS _).2.2.1.trans hWoM
        · have hOrig : committed.origin.isSome = true := by
            cases hO : committed.origin with
            | none => simp [TemporalControl.interrupt, hO] at hEnd
            | some _ => rfl
          dsimp only [TemporalControl.settle]
          simp only [hOrig, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          unfold TemporalControl.oweReward
          have hC : (profile.usesHierarchy && profile.mode != .frozen) = true := by simp [hH, hNf]
          simp only [hC, ↓reduceIte]
          change (woState.withGap (woState.gap.accumulate reward criterion.rule.gamma)).gap = _
          rw [← hWoG]; rfl
        · have hFlag : drawPhase1Flags before (modelOperations criterion dimension)
              (planningBoundary .none) features declared goal slot = (false, false) := by
            unfold drawPhase1Flags
            split
            · rfl
            · simp only [← hPrepDef, hServeEq]
          rw [hFlag]
          left
          have hPM := hIntPolMod slot
          have hSkEq :
              ((woState.settle (.served !committed.origin.isSome)
                (modelOperations criterion dimension) features reward
                goal).runtime.lifecycle.consumers.skills.get slot) =
              (prep.interrupt committed.origin).1.runtime.lifecycle.consumers.skills.get slot := by
            dsimp only [TemporalControl.settle]
            split
            · rw [vec_get_eq, (hSkipS _).2.2.2, (hOweS _).2.2.2]; unfold woState; split <;> rfl
            · rw [vec_get_eq, (hOweS _).2.2.2]; unfold woState; split <;> rfl
          rw [hSkEq]
          exact ⟨rfl, hPM.1 ▸ .refl _, hPM.2 ▸ .refl _⟩
  | none =>
    simp only [hServe] at hExec
    by_cases hHier : profile.usesHierarchy = true
    · have hNotH : (!profile.usesHierarchy) = false := by simp [hHier]
      simp only [hNotH, Bool.false_eq_true, ↓reduceIte] at hExec
      set free := prep.withPhase .idle with hFreeDef
      have hFreeCore : KeepsCore free before := hPrepCore
      have hFreeRec : free.runtime.references.recent = before.runtime.references.recent := hPrepRec
      have hFreeMeta : free.runtime.lifecycle.consumers.metaController =
          before.runtime.lifecycle.consumers.metaController := hPrepMeta
      have hFreeGap : free.gap = before.gap := hPrepGap
      have hFreeSk : ∀ slot, free.runtime.lifecycle.consumers.skills.get slot =
          before.runtime.lifecycle.consumers.skills.get slot := fun slot => by
        rw [hFreeDef]; simp [TemporalControl.withPhase, vec_get_eq, hPrepSkills]
      cases hPh : prep.runtime.references.phase with
      | idle =>
        simp only [hPh] at hExec
        obtain ⟨hC, hR, hM, hSrc, hMF, hMA, hSk⟩ :=
          drawBoundary_settle_phase1 before free features declared reward goal none .zero
            drawnNext owed decision hHier hFreeCore hFreeRec hFreeMeta hFreeGap
            (fun _ h => by cases h) hFreeSk hExec
        refine ⟨hC, hR, (fun h => by rw [hM] at h; cases h),
          fun _ => ⟨hSrc, hHier, hMF, hMA⟩, fun slot => ?_⟩
        have hFlag : drawPhase1Flags before (modelOperations criterion dimension)
            (planningBoundary .none) features declared goal slot =
            if profile.mode != .frozen then
              boundaryPhase1Flags free (planningBoundary .none) features declared none none slot
            else (false, false) := by
          unfold drawPhase1Flags
          by_cases hF : profile.mode = .frozen
          · simp [hHier, hF]
          · have hCond : (profile.usesHierarchy && profile.mode != .frozen) = true := by
              simp [hHier, hF]
            have hNf : (profile.mode != .frozen) = true := by simp [hF]
            simp only [hCond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            simp only [hNf, ↓reduceIte, ← hPrepDef, hServe, hPh, ← hFreeDef]
        rw [hFlag]
        exact hSk slot
      | exploring committed =>
        simp only [hPh] at hExec
        obtain ⟨hC, hR, hM, hSrc, hMF, hMA, hSk⟩ :=
          drawBoundary_settle_phase1 before free features declared reward goal none .zero
            drawnNext owed decision hHier hFreeCore hFreeRec hFreeMeta hFreeGap
            (fun _ h => by cases h) hFreeSk hExec
        refine ⟨hC, hR, (fun h => by rw [hM] at h; cases h),
          fun _ => ⟨hSrc, hHier, hMF, hMA⟩, fun slot => ?_⟩
        have hFlag : drawPhase1Flags before (modelOperations criterion dimension)
            (planningBoundary .none) features declared goal slot =
            if profile.mode != .frozen then
              boundaryPhase1Flags free (planningBoundary .none) features declared none none slot
            else (false, false) := by
          unfold drawPhase1Flags
          by_cases hF : profile.mode = .frozen
          · simp [hHier, hF]
          · have hCond : (profile.usesHierarchy && profile.mode != .frozen) = true := by
              simp [hHier, hF]
            have hNf : (profile.mode != .frozen) = true := by simp [hF]
            simp only [hCond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            simp only [hNf, ↓reduceIte, ← hPrepDef, hServe, hPh, ← hFreeDef]
        rw [hFlag]
        exact hSk slot
      | option optSlot act =>
        simp only [hPh] at hExec
        have hOptUnlinked :
            (before.runtime.lifecycle.consumers.skills.get optSlot).following = none := by
          apply hUnlinked.1 optSlot
          unfold TemporalControl.activeSlot
          rw [← hPrepPhase, hPh]
          rfl
        cases hPot : (free.runtime.lifecycle.consumers.skills.get optSlot).interest.potential
            features declared with
        | none => simp [hPot, bind, Option.bind] at hExec
        | some pot =>
          simp only [hPot, bind, Option.bind] at hExec
          cases hDec : (free.runtime.lifecycle.consumers.skills.get optSlot).decideOption act
              features pot goal
              (comparisonValue criterion
                (free.runtime.lifecycle.consumers.metaController.snapshot (count := metaCount)
                  features free.metaRate))
              free.skillRate with
          | continuing cont =>
            simp only [hDec, pure, Option.some.injEq] at hExec
            obtain ⟨hDN, hExec'⟩ := Prod.mk.inj hExec
            obtain ⟨hO, hD⟩ := Prod.mk.inj hExec'
            have hFrame := (free.runtime.lifecycle.consumers.skills.get optSlot).decide_frame act
              features pot goal _ free.skillRate cont hDec
            let dr := cont.policy.drawPersistent free.runtime.references.rng
            let contState := { free.withoutPlanning.withPhase
              (Occupancy.afterOption optSlot (act.advance cont) dr.1.run) with
              runtime := { (free.withoutPlanning.withPhase
                (Occupancy.afterOption optSlot (act.advance cont) dr.1.run)).runtime with
                references := { (free.withoutPlanning.withPhase
                  (Occupancy.afterOption optSlot (act.advance cont)
                    dr.1.run)).runtime.references with rng := dr.2 } } }
            have hSettledToCredit :
                drawnNext.settle owed (modelOperations criterion dimension) features reward goal =
                ((contState.oweReward reward).creditOption (modelOperations criterion dimension)
                  optSlot act cont dr.1 reward).skipMeta := by
              rw [← hDN, ← hO]
              rfl
            dsimp only
            rw [hSettledToCredit, ← hD]
            have hOweC : KeepsCore (contState.oweReward reward) before := by
              unfold TemporalControl.oweReward; split <;> exact hFreeCore
            have hOweR : (contState.oweReward reward).runtime.references.recent =
                before.runtime.references.recent := by
              unfold TemporalControl.oweReward; split <;> exact hFreeRec
            have hOweM : (contState.oweReward reward).runtime.lifecycle.consumers.metaController =
                before.runtime.lifecycle.consumers.metaController := by
              unfold TemporalControl.oweReward; split <;> exact hFreeMeta
            have hOweS : (contState.oweReward reward).runtime.lifecycle.consumers.skills =
                before.runtime.lifecycle.consumers.skills := by
              unfold TemporalControl.oweReward; split <;> exact hPrepSkills
            have hOweA : (contState.oweReward reward).activeSlot = some optSlot := by
              unfold TemporalControl.oweReward
              split <;> exact Occupancy.afterOption_executing optSlot _ _
            have hSkipC : ∀ s : TemporalControl interface profile config criterion dimension,
                KeepsCore s.skipMeta s := fun s => by
              unfold TemporalControl.skipMeta; split <;> exact KeepsCore.refl _
            have hSkipR : ∀ s : TemporalControl interface profile config criterion dimension,
                s.skipMeta.runtime.references.recent = s.runtime.references.recent := fun s => by
              unfold TemporalControl.skipMeta; split <;> rfl
            have hSkipM : ∀ s : TemporalControl interface profile config criterion dimension,
                s.skipMeta.runtime.lifecycle.consumers.metaController =
                  s.runtime.lifecycle.consumers.metaController := fun s => by
              unfold TemporalControl.skipMeta; split <;> rfl
            have hSkipS : ∀ s : TemporalControl interface profile config criterion dimension,
                s.skipMeta.runtime.lifecycle.consumers.skills =
                  s.runtime.lifecycle.consumers.skills := fun s => by
              unfold TemporalControl.skipMeta; split <;> rfl
            have hSkipA : ∀ s : TemporalControl interface profile config criterion dimension,
                s.skipMeta.activeSlot = s.activeSlot := fun s => by
              unfold TemporalControl.skipMeta; split <;> rfl
            have hSettCore : KeepsCore (((contState.oweReward reward).creditOption
                (modelOperations criterion dimension) optSlot act cont dr.1 reward).skipMeta)
                before := by
              refine (hSkipC _).trans ?_
              rw [TemporalControl.creditOption_eq]
              exact hOweC
            have hSettRec : (((contState.oweReward reward).creditOption
                (modelOperations criterion dimension) optSlot act cont dr.1
                reward).skipMeta).runtime.references.recent = before.runtime.references.recent := by
              rw [hSkipR, TemporalControl.creditOption_eq]; exact hOweR
            have hSettMeta : (((contState.oweReward reward).creditOption
                (modelOperations criterion dimension) optSlot act cont dr.1
                reward).skipMeta).runtime.lifecycle.consumers.metaController =
                before.runtime.lifecycle.consumers.metaController := by
              rw [hSkipM, TemporalControl.creditOption_eq]; exact hOweM
            have hSettAct : (((contState.oweReward reward).creditOption
                (modelOperations criterion dimension) optSlot act cont dr.1
                reward).skipMeta).activeSlot = some optSlot := by
              rw [hSkipA, TemporalControl.creditOption_eq]; exact hOweA
            refine ⟨hSettCore, hSettRec,
              fun _ => ⟨hSettMeta, fun _ _ hSrc _ => by cases hSrc⟩,
              (fun h => by cases h), fun slot => ?_⟩
            by_cases hF : profile.mode = .frozen
            · have hFb : (profile.mode != .frozen) = false := by simp [hF]
              have hFlag : drawPhase1Flags before (modelOperations criterion dimension)
                  (planningBoundary .none) features declared goal slot = (false, false) := by
                unfold drawPhase1Flags; simp [hHier, hF]
              rw [hFlag]
              left
              have hSkEq :
                  ((((contState.oweReward reward).creditOption
                    (modelOperations criterion dimension) optSlot act cont dr.1
                    reward).skipMeta).runtime.lifecycle.consumers.skills.get slot) =
                  before.runtime.lifecycle.consumers.skills.get slot := by
                rw [hSkipS, TemporalControl.creditOption_eq]
                simp only [TemporalControl.withSkill, vec_get_eq]
                by_cases hEq : optSlot.val = slot.val
                · have hS : optSlot = slot := Fin.ext hEq
                  subst hS
                  rw [Vector.getElem_set_self, Skill.creditTemporal_def]
                  simp only [OptionActivation.learning, hFb, Bool.false_and, Bool.false_eq_true,
                    ↓reduceIte, Skill.optionCredit_def, hOweS]
                · rw [Vector.getElem_set_ne optSlot.isLt slot.isLt hEq, hOweS]
              rw [hSkEq]
              exact ⟨rfl, .refl _, .refl _⟩
            · have hNf : (profile.mode != .frozen) = true := by simp [hF]
              have hCond : (profile.usesHierarchy && profile.mode != .frozen) = true := by
                simp [hHier, hF]
              have hFlag : drawPhase1Flags before (modelOperations criterion dimension)
                  (planningBoundary .none) features declared goal slot =
                  (if optSlot == slot then (true, decide (act.age.val > 0))
                   else (false, false) : Bool × Bool) := by
                unfold drawPhase1Flags
                simp only [hCond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                simp only [← hPrepDef, hServe, hPh, ← hFreeDef, hPot, hDec]
              rw [hFlag]
              by_cases hEq : optSlot = slot
              · subst hEq
                have hBeq : (optSlot == optSlot) = true := beq_self_eq_true _
                simp only [hBeq, ↓reduceIte]
                right
                refine ⟨Or.inl hSettAct, (fun h => by cases h), fun _ => ?_,
                  fun hAge0 => ?_, fun hAgePos => ?_⟩
                · have hSkPol :
                      ((((contState.oweReward reward).creditOption
                        (modelOperations criterion dimension) optSlot act cont dr.1
                        reward).skipMeta).runtime.lifecycle.consumers.skills.get optSlot).policy =
                      ((before.runtime.lifecycle.consumers.skills.get optSlot).policy.persistentStep
                        features cont.policy dr.1
                        (shapedCumulant (criterion.center reward 1 before.average.rate)
                          criterion.rule.gamma cont.potential act.previous) 1) := by
                    rw [hSkipS, TemporalControl.creditOption_eq]
                    simp only [TemporalControl.withSkill, vec_get_eq, Vector.getElem_set_self,
                      Skill.creditTemporal_def]
                    have hPolEq : ∀ (b : Bool) (m : Model dimension criterion)
                        (sk : Skill interface.actions config criterion dimension interface.layout),
                        (if b then { sk with model := m } else sk).policy = sk.policy := by
                      intro b m sk; split <;> rfl
                    rw [hPolEq, Skill.optionCredit_def]
                    simp only [OptionActivation.learning, hNf, ↓reduceIte, hFrame.1, hOweC.2.2.2,
                      hOweS]
                  rw [hSkPol]
                  exact ⟨_, _, _, .refl _,
                    DirectPolicyOp.persistentStep _ cont.policy dr.1 cont.potential act.previous,
                    .refl _, SameControllerWeights.refl _⟩
                · dsimp only at hAge0
                  have hSkMod :
                      ((((contState.oweReward reward).creditOption
                        (modelOperations criterion dimension) optSlot act cont dr.1
                        reward).skipMeta).runtime.lifecycle.consumers.skills.get optSlot).model =
                      (before.runtime.lifecycle.consumers.skills.get optSlot).model := by
                    rw [hSkipS, TemporalControl.creditOption_eq]
                    simp only [TemporalControl.withSkill, vec_get_eq, Vector.getElem_set_self,
                      Skill.creditTemporal_def, OptionActivation.learning, hNf, Bool.true_and,
                      hAge0, Bool.false_eq_true, ↓reduceIte, Skill.optionCredit_def, hOweS]
                  rw [hSkMod]
                  exact ⟨_, .refl _, SameModelWeights.refl _⟩
                · dsimp only at hAgePos
                  have hSkMod :
                      ((((contState.oweReward reward).creditOption
                        (modelOperations criterion dimension) optSlot act cont dr.1
                        reward).skipMeta).runtime.lifecycle.consumers.skills.get optSlot).model =
                      ((before.runtime.lifecycle.consumers.skills.get optSlot).model.step
                        features act.age reward) := by
                    rw [hSkipS, TemporalControl.creditOption_eq]
                    simp only [TemporalControl.withSkill, vec_get_eq, Vector.getElem_set_self,
                      Skill.creditTemporal_def, OptionActivation.learning, hNf, Bool.true_and,
                      hAgePos, ↓reduceIte, Skill.optionCredit_def, hFrame.1, hOweS]
                    rfl
                  rw [hSkMod]
                  exact ⟨_, _, _, .refl _, DirectModelOp.step _ act.age, .refl _,
                    SameModelWeights.refl _⟩
              · have hBeq : (optSlot == slot) = false :=
                  Bool.eq_false_iff.mpr fun h => hEq (beq_iff_eq.mp h)
                have hNeVal : optSlot.val ≠ slot.val := fun h => hEq (Fin.ext h)
                simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
                left
                have hSkEq :
                    ((((contState.oweReward reward).creditOption
                      (modelOperations criterion dimension) optSlot act cont dr.1
                      reward).skipMeta).runtime.lifecycle.consumers.skills.get slot) =
                    before.runtime.lifecycle.consumers.skills.get slot := by
                  rw [hSkipS, TemporalControl.creditOption_eq]
                  simp [TemporalControl.withSkill, vec_get_eq,
                    Vector.getElem_set_ne optSlot.isLt slot.isLt hNeVal, hOweS]
                rw [hSkEq]
                exact ⟨rfl, .refl _, .refl _⟩
          | ending reason =>
            rw [hDec] at hExec
            dsimp only at hExec
            let cl : Closing interface.actions config criterion dimension interface.layout
                (EndingPayload (profile.mode != .frozen)) :=
              ⟨optSlot, ⟨act, pot, reason⟩, none⟩
            obtain ⟨hC, hR, hM, hSrc, hMF, hMA, hSk⟩ :=
              drawBoundary_settle_phase1 before free features declared reward goal (some cl) _
                drawnNext owed decision hHier hFreeCore hFreeRec hFreeMeta hFreeGap
                (fun cl0 hEq => by
                  cases Option.some.inj hEq
                  exact ⟨rfl, by rw [hFreeSk optSlot]; exact hOptUnlinked⟩)
                hFreeSk hExec
            refine ⟨hC, hR, (fun h => by rw [hM] at h; cases h),
              fun _ => ⟨hSrc, hHier, hMF, hMA⟩, fun slot => ?_⟩
            have hFlag : drawPhase1Flags before (modelOperations criterion dimension)
                (planningBoundary .none) features declared goal slot =
                if profile.mode != .frozen then
                  boundaryPhase1Flags free (planningBoundary .none) features declared (some cl)
                    none slot
                else (false, false) := by
              unfold drawPhase1Flags
              by_cases hF : profile.mode = .frozen
              · simp [hHier, hF]
              · have hCond : (profile.usesHierarchy && profile.mode != .frozen) = true := by
                  simp [hHier, hF]
                have hNf : (profile.mode != .frozen) = true := by simp [hF]
                simp only [hCond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                simp only [hNf, ↓reduceIte, ← hPrepDef, hServe, hPh, ← hFreeDef, hPot, hDec]
                rfl
            rw [hFlag]
            exact hSk slot
    · have hNoHier : profile.usesHierarchy = false := Bool.eq_false_iff.mpr hHier
      simp only [hNoHier, Bool.not_false, ↓reduceIte, pure, Option.some.injEq] at hExec
      obtain ⟨hN, hExec'⟩ := Prod.mk.inj hExec
      obtain ⟨hO, hD⟩ := Prod.mk.inj hExec'
      have hSettEq : drawnNext.settle owed (modelOperations criterion dimension) features reward
          goal = drawnNext := by
        rw [← hO]
        rfl
      refine ⟨by rw [hSettEq, ← hN]; exact hPrepCore, by rw [hSettEq, ← hN]; exact hPrepRec,
        fun _ => ⟨by rw [hSettEq, ← hN]; exact hPrepMeta,
          fun hH => by rw [hNoHier] at hH; cases hH⟩,
        (fun h => by rw [← hD] at h; cases h), fun slot => ?_⟩
      have hFlag : drawPhase1Flags before (modelOperations criterion dimension)
          (planningBoundary .none) features declared goal slot = (false, false) := by
        unfold drawPhase1Flags; simp [hNoHier]
      rw [hFlag]
      left
      have hSk : (drawnNext.settle owed (modelOperations criterion dimension) features reward
          goal).runtime.lifecycle.consumers.skills.get slot =
          before.runtime.lifecycle.consumers.skills.get slot := by
        rw [hSettEq, ← hN]
        simp [TemporalControl.choosePrimitive, TemporalControl.withPhase, vec_get_eq, hPrepSkills]
      rw [hSk]
      exact ⟨rfl, .refl _, .refl _⟩

private theorem planning_eq_none_of_ne :
    ∀ {p : PlanningSelection}, p ≠ .expectation → p = .none
  | .none, _ => rfl
  | .expectation, h => absurd rfl h

private theorem actOrdered_phase1_spec (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (unlinked : ExecutingUnlinked state.control) :
    let chosen := state.choose order percept
    let features := (state.advanceClock.frame percept.frame).active
    let mid := postDeferredControl order state percept
    KeepsCore mid state.control ∧
    Phase1MetaSpec order planning features percept.reward state.control mid chosen.decision ∧
    ∀ slot, Phase1SkillSpec features percept.reward state.control.average.rate state.control mid
      (phase1SkillFlags order state percept slot) slot := by
  dsimp only
  set chosen := state.choose order percept
  let features := (state.advanceClock.frame percept.frame).active
  set mid := postDeferredControl order state percept
  have hAdvUnlinked : ExecutingUnlinked state.advanceClock.control := unlinked
  cases order with
  | learnThenAct =>
    obtain ⟨hSel, hOrd, hPerc, hFeat, _, hOwed⟩ :=
      state.choose_selected .learnThenAct (by decide) percept
    have hMidDef : mid = chosen.control := by
      simp only [mid, postDeferredControl, chosen, TemporalControl.deferred]
    rw [hMidDef]
    obtain ⟨hC, _, hNoM, hYesM, hSk⟩ := select_phase1_coupled state.advanceClock.control
      chosen.control planning features percept.frame.declared percept.reward
      percept.frame.achieved chosen.decision hAdvUnlinked
      (by simpa [TemporalControl.select, firstPlanning] using hSel)
    refine ⟨hC, ⟨hNoM, fun hSome => ?_⟩, hSk⟩
    obtain ⟨hSrc, hH, hMF, hMA⟩ := hYesM hSome
    exact ⟨hSrc, hMF, fun hNf => ⟨hH, (hMA hNf).1, (hMA hNf).2⟩⟩
  | planAfterAct =>
    obtain ⟨hSel, hOrd, hPerc, hFeat, _, hOwed⟩ :=
      state.choose_selected .planAfterAct (by decide) percept
    have hMidDef : mid = chosen.control.planAfter planning features chosen.decision := by
      simp only [mid, postDeferredControl, chosen, features, hFeat, TemporalControl.deferred]
    rw [hMidDef]
    obtain ⟨hC, hR, hNoM, hYesM, hSk⟩ := select_phase1_coupled state.advanceClock.control
      chosen.control .none features percept.frame.declared percept.reward
      percept.frame.achieved chosen.decision hAdvUnlinked
      (by simpa [TemporalControl.select, firstPlanning] using hSel)
    have hPlanA :
        KeepsCore (chosen.control.planAfter planning features chosen.decision) chosen.control ∧
        (chosen.control.planAfter planning features
          chosen.decision).runtime.lifecycle.consumers.skills =
          chosen.control.runtime.lifecycle.consumers.skills ∧
        (chosen.control.planAfter planning features chosen.decision).activeSlot =
          chosen.control.activeSlot ∧
        (chosen.control.planAfter planning features chosen.decision).gap =
          chosen.control.gap := by
      unfold TemporalControl.planAfter
      split
      · have hP := planFree_structure chosen.control planning features
        exact ⟨hP.1, hP.2.1, hP.2.2.2.1, hP.2.2.1⟩
      · exact ⟨KeepsCore.refl _, rfl, rfl, rfl⟩
    refine ⟨hPlanA.1.trans hC, ⟨fun hNone => ?_, fun hSome => ?_⟩, fun slot => ?_⟩
    · unfold TemporalControl.planAfter
      simp only [hNone, Bool.false_eq_true, ↓reduceIte]
      exact hNoM hNone
    · obtain ⟨hSrc, hH, hMF, hMA⟩ := hYesM hSome
      unfold TemporalControl.planAfter
      simp only [hSome, ↓reduceIte]
      have hP := planFree_structure chosen.control planning features
      refine ⟨hSrc, fun hF => (hP.2.2.2.2.1 (Or.inr hF)).1 ▸ hMF hF, fun hNf => ⟨hH, ?_, ?_⟩⟩
      · intro hPNone
        rw [(hP.2.2.2.2.1 (Or.inl hPNone)).1]
        exact (hMA hNf).1 rfl
      · intro hPExp
        obtain ⟨mRef, hMR, hOp⟩ := (hMA hNf).1 rfl
        have hStep := hP.2.2.2.2.2 hPExp hNf
        rw [hR (Or.inl rfl), hC.2.2.2] at hStep
        exact ⟨mRef, chosen.control.runtime.lifecycle.consumers.metaController, hMR, hOp, hStep⟩
    · have hSl := hSk slot
      unfold Phase1SkillSpec at hSl ⊢
      rw [vec_get_eq, hPlanA.2.1, hPlanA.2.2.1]
      exact hSl
  | actThenLearn =>
    obtain ⟨hDr, hOrd, hPerc, hFeat, _⟩ := state.choose_drawn percept
    let settled := chosen.control.settle chosen.owed (modelOperations criterion dimension)
      features percept.reward percept.frame.achieved
    have hMidDef : mid = settled.planAfter planning features chosen.decision := by
      simp only [mid, postDeferredControl, chosen, features, hPerc, hFeat,
        TemporalControl.deferred, settled]
    rw [hMidDef]
    obtain ⟨hC, hR, hNoM, hYesM, hSk⟩ := drawFirst_phase1_coupled state.advanceClock.control
      chosen.control features percept.frame.declared percept.reward percept.frame.achieved
      chosen.owed chosen.decision hAdvUnlinked hDr
    have hPlanA :
        KeepsCore (settled.planAfter planning features chosen.decision) settled ∧
        (settled.planAfter planning features chosen.decision).runtime.lifecycle.consumers.skills =
          settled.runtime.lifecycle.consumers.skills ∧
        (settled.planAfter planning features chosen.decision).activeSlot =
          settled.activeSlot ∧
        (settled.planAfter planning features chosen.decision).gap = settled.gap := by
      unfold TemporalControl.planAfter
      split
      · have hP := planFree_structure settled planning features
        exact ⟨hP.1, hP.2.1, hP.2.2.2.1, hP.2.2.1⟩
      · exact ⟨KeepsCore.refl _, rfl, rfl, rfl⟩
    refine ⟨hPlanA.1.trans hC, ⟨fun hNone => ?_, fun hSome => ?_⟩, fun slot => ?_⟩
    · unfold TemporalControl.planAfter
      simp only [hNone, Bool.false_eq_true, ↓reduceIte]
      exact hNoM hNone
    · obtain ⟨hSrc, hH, hMF, hMA⟩ := hYesM hSome
      unfold TemporalControl.planAfter
      simp only [hSome, ↓reduceIte]
      have hP := planFree_structure settled planning features
      refine ⟨hSrc, fun hF => (hP.2.2.2.2.1 (Or.inr hF)).1 ▸ hMF hF, fun hNf => ⟨hH, ?_, ?_⟩⟩
      · intro hPNone
        rw [(hP.2.2.2.2.1 (Or.inl hPNone)).1]
        exact hMA hNf
      · intro hPExp
        obtain ⟨mRef, hMR, hOp⟩ := hMA hNf
        have hStep := hP.2.2.2.2.2 hPExp hNf
        rw [hR, hC.2.2.2] at hStep
        exact ⟨mRef, settled.runtime.lifecycle.consumers.metaController, hMR, hOp, hStep⟩
    · have hSl := hSk slot
      unfold Phase1SkillSpec at hSl ⊢
      rw [vec_get_eq, hPlanA.2.1, hPlanA.2.2.1]
      exact hSl

private theorem boundaryPhase1Split_disjoint
    (s : TemporalControl interface profile config criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (closing : Option (Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen))))
    (preClosedSlot : Option (Fin Acorn.FeatureConstants.skillCount))
    (slot : Fin Acorn.FeatureConstants.skillCount)
    (hOldNone : ∀ cl, closing = some cl →
      cl.oldOwner = none ∧ (s.runtime.lifecycle.consumers.skills.get cl.slot).following = none)
    (hPreUnlinked : preClosedSlot = some slot →
      (s.runtime.lifecycle.consumers.skills.get slot).following = none) :
    let sp := boundaryPhase1Split s plan features declared closing preClosedSlot slot
    sp.1 = (false, false) ∨ sp.2 = (false, false) := by
  unfold boundaryPhase1Split
  dsimp only
  by_cases hClosed :
      ((preClosedSlot == some slot) ||
        match (s.refreshFree closing).2 with
        | some cl => cl.slot == slot && cl.oldOwner.isNone
        | none => false) = true
  · right
    have hRef := refreshFree_closing_structure s closing (fun cl h => (hOldNone cl h).1)
    have hRefFol :
        ((s.refreshFree closing).1.runtime.lifecycle.consumers.skills.get slot).following =
          none := by
      rcases Bool.or_eq_true_iff.mp hClosed with hPre | hRefCl
      · exact (hRef.2.2.2.2.1 slot).2.2 (hPreUnlinked (beq_iff_eq.mp hPre))
      · cases hCl : closing with
        | none =>
          rw [hRef.2.2.2.2.2.1 hCl] at hRefCl
          cases hRefCl
        | some cl =>
          obtain ⟨cl', hR2, hSlEq, _, _⟩ := hRef.2.2.2.2.2.2 cl hCl
          rw [hR2] at hRefCl
          have hSlotEq : cl'.slot = slot := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hRefCl).1
          have hEq : cl.slot = slot := hSlEq.symm.trans hSlotEq
          rw [← hCl]
          exact (hRef.2.2.2.2.1 slot).2.2 (hEq ▸ (hOldNone cl hCl).2)
    cases skillOfMeta
        (((s.refreshFree closing).1.planFree plan features).drawMeta features).2.action with
    | none => rfl
    | some startSlot =>
      dsimp only
      split
      · rw [hRefFol]
        cases ((s.refreshFree closing).1.runtime.lifecycle.consumers.skills.get
          slot).interest.potential features declared <;> rfl
      · rfl
  · left
    have hF : ((preClosedSlot == some slot) ||
        match (s.refreshFree closing).2 with
        | some cl => cl.slot == slot && cl.oldOwner.isNone
        | none => false) = false := Bool.eq_false_iff.mpr hClosed
    simp [hF]

private theorem selectPhase1EndingSplit_disjoint :
    {criterion : Criterion} →
    (free : TemporalControl interface profile config criterion dimension) →
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout) →
    (features : SwiftTd.ActiveSet dimension) → (declared : DeclaredPotentials) →
    (reward est : Binary32) →
    (closing : Closing interface.actions config criterion dimension interface.layout
      (EndingPayload (profile.mode != .frozen))) →
    (slot : Fin Acorn.FeatureConstants.skillCount) →
    closing.oldOwner = none →
    (free.runtime.lifecycle.consumers.skills.get closing.slot).following = none →
    let sp := selectPhase1EndingSplit free (modelOperations criterion dimension) plan features
      declared reward est closing slot
    sp.1 = (false, false) ∨ sp.2 = (false, false)
  | .differential, free, plan, features, declared, _, _, closing, slot, hOld, hUnl =>
    boundaryPhase1Split_disjoint free plan features declared (some closing) none slot
      (fun cl h => by cases Option.some.inj h; exact ⟨hOld, hUnl⟩) (fun h => by cases h)
  | .discounted, free, plan, features, declared, reward, est, closing, slot, _, hUnl =>
    boundaryPhase1Split_disjoint
      (free.closeOption (modelOperations .discounted dimension) features closing reward est).1
      plan features declared none (some closing.slot) slot (fun _ h => by cases h)
      (fun h => by
        cases Option.some.inj h
        rw [((closeOption_coupled free features closing reward est).2.2.2.2 closing.slot).1]
        exact hUnl)

private theorem selectPhase1Split_disjoint
    (state : TemporalControl interface profile config criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (reward : Binary32) (goal : Bool) (slot : Fin Acorn.FeatureConstants.skillCount)
    (unlinked : ExecutingUnlinked state) :
    let sp := selectPhase1Split state (modelOperations criterion dimension) plan features declared
      reward goal slot
    sp.1 = (false, false) ∨ sp.2 = (false, false) := by
  unfold selectPhase1Split
  dsimp only
  split
  · exact Or.inl rfl
  · set prep := state.prepareSelection (modelOperations criterion dimension) features reward
      with hPrepDef
    have hPrepSkills : prep.runtime.lifecycle.consumers.skills =
        state.runtime.lifecycle.consumers.skills := by
      rw [hPrepDef]; unfold TemporalControl.prepareSelection; dsimp only; split <;> split <;> rfl
    have hPrepPhase : prep.runtime.references.phase = state.runtime.references.phase := by
      rw [hPrepDef]; unfold TemporalControl.prepareSelection; dsimp only; split <;> split <;> rfl
    cases prep.serve features with
    | some _ => exact Or.inl rfl
    | none =>
      dsimp only
      cases hPh : prep.runtime.references.phase with
      | idle =>
        exact boundaryPhase1Split_disjoint _ _ _ _ none none slot (fun _ h => by cases h)
          (fun h => by cases h)
      | exploring _ =>
        exact boundaryPhase1Split_disjoint _ _ _ _ none none slot (fun _ h => by cases h)
          (fun h => by cases h)
      | option optSlot act =>
        have hOptUnl :
            ((prep.withPhase .idle).runtime.lifecycle.consumers.skills.get optSlot).following =
              none := by
          change (prep.runtime.lifecycle.consumers.skills.get optSlot).following = none
          rw [hPrepSkills]
          exact unlinked.1 optSlot (by
            unfold TemporalControl.activeSlot; rw [← hPrepPhase, hPh]; rfl)
        dsimp only
        cases ((prep.withPhase .idle).runtime.lifecycle.consumers.skills.get
            optSlot).interest.potential features declared with
        | none => exact Or.inl rfl
        | some pot =>
          dsimp only
          cases ((prep.withPhase .idle).runtime.lifecycle.consumers.skills.get
              optSlot).decideOption act features pot goal _ _ with
          | continuing _ => exact Or.inl rfl
          | ending reason =>
            exact selectPhase1EndingSplit_disjoint (prep.withPhase .idle) plan features declared
              reward _ ⟨optSlot, ⟨act, pot, reason⟩, none⟩ slot rfl hOptUnl

private theorem drawPhase1Split_disjoint
    (state : TemporalControl interface profile config criterion dimension)
    (plan : PlanBoundary interface.actions config criterion dimension interface.layout)
    (features : SwiftTd.ActiveSet dimension) (declared : DeclaredPotentials)
    (goal : Bool) (slot : Fin Acorn.FeatureConstants.skillCount)
    (unlinked : ExecutingUnlinked state) :
    let sp := drawPhase1Split state (modelOperations criterion dimension) plan features declared
      goal slot
    sp.1 = (false, false) ∨ sp.2 = (false, false) := by
  unfold drawPhase1Split
  dsimp only
  split
  · exact Or.inl rfl
  · set prep := state.prepareDraw (modelOperations criterion dimension) features with hPrepDef
    have hPrepSkills : prep.runtime.lifecycle.consumers.skills =
        state.runtime.lifecycle.consumers.skills := by
      rw [hPrepDef]; unfold TemporalControl.prepareDraw; dsimp only; split <;> rfl
    have hPrepPhase : prep.runtime.references.phase = state.runtime.references.phase := by
      rw [hPrepDef]; unfold TemporalControl.prepareDraw; dsimp only; split <;> rfl
    cases prep.serveDraw features with
    | some _ => exact Or.inl rfl
    | none =>
      dsimp only
      cases hPh : prep.runtime.references.phase with
      | idle =>
        exact boundaryPhase1Split_disjoint _ _ _ _ none none slot (fun _ h => by cases h)
          (fun h => by cases h)
      | exploring _ =>
        exact boundaryPhase1Split_disjoint _ _ _ _ none none slot (fun _ h => by cases h)
          (fun h => by cases h)
      | option optSlot act =>
        have hOptUnl :
            ((prep.withPhase .idle).runtime.lifecycle.consumers.skills.get optSlot).following =
              none := by
          change (prep.runtime.lifecycle.consumers.skills.get optSlot).following = none
          rw [hPrepSkills]
          exact unlinked.1 optSlot (by
            unfold TemporalControl.activeSlot; rw [← hPrepPhase, hPh]; rfl)
        dsimp only
        cases ((prep.withPhase .idle).runtime.lifecycle.consumers.skills.get
            optSlot).interest.potential features declared with
        | none => exact Or.inl rfl
        | some pot =>
          dsimp only
          cases ((prep.withPhase .idle).runtime.lifecycle.consumers.skills.get
              optSlot).decideOption act features pot goal _ _ with
          | continuing _ => exact Or.inl rfl
          | ending reason =>
            exact boundaryPhase1Split_disjoint (prep.withPhase .idle) plan features declared
              (some ⟨optSlot, ⟨act, pot, reason⟩, none⟩) none slot
              (fun cl h => by cases Option.some.inj h; exact ⟨rfl, hOptUnl⟩)
              (fun h => by cases h)

private theorem phase1SkillSplit_disjoint (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (slot : Fin Acorn.FeatureConstants.skillCount)
    (unlinked : ExecutingUnlinked state.control) :
    let sp := phase1SkillSplit order state percept slot
    sp.1 = (false, false) ∨ sp.2 = (false, false) := by
  cases order with
  | learnThenAct => exact selectPhase1Split_disjoint _ _ _ _ _ _ _ unlinked
  | planAfterAct => exact selectPhase1Split_disjoint _ _ _ _ _ _ _ unlinked
  | actThenLearn => exact drawPhase1Split_disjoint _ _ _ _ _ _ unlinked

theorem skillPhases_disjoint (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (unlinked : ExecutingUnlinked state.control)
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    let sp1 := phase1SkillSplit order state percept slot
    let p2 := phase2SkillFlags (postDeferredControl order state percept)
      (state.advanceClock.frame percept.frame).active percept.frame.declared slot
    (sp1.1 = (false, false) ∧ sp1.2 = (false, false)) ∨
      (sp1.1 = (false, false) ∧ p2 = (false, false)) ∨
      (sp1.2 = (false, false) ∧ p2 = (false, false)) := by
  dsimp only
  have hDisj1 := phase1SkillSplit_disjoint order state percept slot unlinked
  have hOr := phase1SkillSplit_or_eq order state percept slot
  have hSpec := (actOrdered_phase1_spec order state percept unlinked).2.2 slot
  rcases hSpec with ⟨hP1False, _, _⟩ | ⟨hNoP2, _, _, _, _⟩
  · left
    dsimp only at hOr
    rw [hP1False] at hOr
    rcases h1 : (phase1SkillSplit order state percept slot).1 with ⟨a1, b1⟩
    rcases h2 : (phase1SkillSplit order state percept slot).2 with ⟨a2, b2⟩
    rw [h1, h2] at hOr
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> simp at hOr ⊢
  · have hP2False : phase2SkillFlags (postDeferredControl order state percept)
        (state.advanceClock.frame percept.frame).active percept.frame.declared slot =
        (false, false) := by
      unfold phase2SkillFlags
      rcases hNoP2 with hAct | hFol | hF | hNoH
      · simp [hAct]
      · split
        · dsimp only
          rw [hFol]
          cases ((postDeferredControl order state percept).runtime.lifecycle.consumers.skills.get
            slot).interest.potential (state.advanceClock.frame percept.frame).active
            percept.frame.declared <;> rfl
        · rfl
      · simp [hF]
      · simp [hNoH]
    rcases hDisj1 with h1 | h2
    · exact Or.inr (Or.inl ⟨h1, hP2False⟩)
    · exact Or.inr (Or.inr ⟨h2, hP2False⟩)

private theorem directSites_skillPhaseEvents (layoutLen : Nat)
    (slot : Fin Acorn.FeatureConstants.skillCount) (flags : Bool × Bool) :
    (directSites (skillPhaseEvents layoutLen slot flags)).Nodup ∧
      ∀ s ∈ directSites (skillPhaseEvents layoutLen slot flags),
        s = .skillPolicy slot ∨ s = .skillModel slot := by
  rcases flags with ⟨b1, b2⟩
  cases b1 <;> cases b2 <;> simp [skillPhaseEvents, directSites, ConsumptionEvent.directSite?]

private theorem skillPhaseEvents_false (layoutLen : Nat)
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    skillPhaseEvents layoutLen slot (false, false) = [] := rfl

private theorem skillSlotEvents_eq_single_phase (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (unlinked : ExecutingUnlinked state.control)
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    ∃ flags : Bool × Bool,
      skillSlotEvents order state percept slot =
        skillPhaseEvents interface.layout.length slot flags := by
  rcases skillPhases_disjoint order state percept unlinked slot with
    ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
  · refine ⟨phase2SkillFlags (postDeferredControl order state percept)
        (state.advanceClock.frame percept.frame).active percept.frame.declared slot, ?_⟩
    unfold skillSlotEvents; dsimp only; rw [h1, h2, skillPhaseEvents_false]; simp
  · refine ⟨(phase1SkillSplit order state percept slot).2, ?_⟩
    unfold skillSlotEvents; dsimp only; rw [h1, h3, skillPhaseEvents_false]; simp
  · refine ⟨(phase1SkillSplit order state percept slot).1, ?_⟩
    unfold skillSlotEvents; dsimp only; rw [h2, h3, skillPhaseEvents_false]; simp

private theorem directSites_skillSlotEvents_of_unlinked (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (unlinked : ExecutingUnlinked state.control)
    (slot : Fin Acorn.FeatureConstants.skillCount) :
    (directSites (skillSlotEvents order state percept slot)).Nodup ∧
      (∀ s ∈ directSites (skillSlotEvents order state percept slot),
        s = .skillPolicy slot ∨ s = .skillModel slot) ∧
      (skillSlotEvents order state percept slot).length ≤ 2 := by
  obtain ⟨flags, hEq⟩ := skillSlotEvents_eq_single_phase order state percept unlinked slot
  rw [hEq]
  have hD := directSites_skillPhaseEvents interface.layout.length slot flags
  exact ⟨hD.1, hD.2, skillPhaseEvents_length_le interface.layout.length slot flags⟩

private theorem directSites_skillDirectEvents_nodup_of_unlinked (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (unlinked : ExecutingUnlinked state.control) :
    (directSites (skillDirectEvents order state percept)).Nodup ∧
      ∀ s ∈ directSites (skillDirectEvents order state percept),
        ∃ slot, s = .skillPolicy slot ∨ s = .skillModel slot := by
  have hAux : ∀ slots : List (Fin Acorn.FeatureConstants.skillCount), slots.Nodup →
      (directSites (slots.flatMap (skillSlotEvents order state percept))).Nodup ∧
        ∀ s ∈ directSites (slots.flatMap (skillSlotEvents order state percept)),
          ∃ slot ∈ slots, s = .skillPolicy slot ∨ s = .skillModel slot := by
    intro slots
    induction slots with
    | nil =>
      intro _
      simp [directSites]
    | cons slot rest ih =>
      intro nodup
      rw [List.nodup_cons] at nodup
      obtain ⟨hRestNodup, hRestMem⟩ := ih nodup.2
      have hHead := directSites_skillSlotEvents_of_unlinked order state percept unlinked slot
      rw [List.flatMap_cons, directSites_append]
      refine ⟨List.nodup_append.mpr ⟨hHead.1, hRestNodup, ?_⟩, ?_⟩
      · intro s hsHead s' hsRest hEq
        subst hEq
        obtain ⟨slot', hInRest, hKind'⟩ := hRestMem s hsRest
        rcases hHead.2.1 s hsHead with rfl | rfl <;> rcases hKind' with hK | hK
        · exact nodup.1 (ExecutedSite.skillPolicy.inj hK ▸ hInRest)
        · cases hK
        · cases hK
        · exact nodup.1 (ExecutedSite.skillModel.inj hK ▸ hInRest)
      · intro s hs
        rcases List.mem_append.mp hs with hInHead | hInRest
        · exact ⟨slot, List.mem_cons_self, hHead.2.1 s hInHead⟩
        · obtain ⟨slot', hInR, hKind⟩ := hRestMem s hInRest
          exact ⟨slot', List.mem_cons_of_mem _ hInR, hKind⟩
  obtain ⟨hNodup, hMem⟩ := hAux (List.finRange Acorn.FeatureConstants.skillCount)
    (List.nodup_finRange _)
  exact ⟨hNodup, fun s hs => let ⟨sl, _, hK⟩ := hMem s hs; ⟨sl, hK⟩⟩

theorem executedStepEvents_oncePerSite (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (unlinked : ExecutingUnlinked state.control) :
    OncePerSitePerStep (executedStepEvents order state percept) := by
  unfold OncePerSitePerStep executedStepEvents
  rw [directSites_append, directSites_append, directSites_executedPlanEvents]
  have hMaint : directSites (Site := ExecutedSite interface.layout.length)
      [.stateMaintenance .designedState, .stateMaintenance .searchControlQuery,
       .stateMaintenance .accounting] = [] := rfl
  rw [hMaint, List.append_nil, List.append_nil]
  unfold executedDirectEvents
  split
  · simp [directSites]
  · have hHead :
        directSites
            ((if controlDirectFires order state percept then
                ConsumptionEvent.direct
                  (ExecutedSite.control (layoutLen := interface.layout.length)) .arriving
              else .creditTrace .control) ::
              (demonDirectEvents interface.layout.length ++
                hierDirectEvents order state percept)) =
          (if controlDirectFires order state percept then [.control] else []) ++
            (directSites (demonDirectEvents interface.layout.length) ++
              directSites (hierDirectEvents order state percept)) := by
      split <;> simp [directSites, ConsumptionEvent.directSite?, List.filterMap_cons,
        List.filterMap_append]
    rw [hHead]
    have hDemonNodup : (directSites (demonDirectEvents interface.layout.length)).Nodup := by
      rw [directSites_demonDirectEvents]
      exact (List.nodup_finRange _).map (fun _ _ h => ExecutedSite.demon.inj h)
    have hHier :
        (directSites (hierDirectEvents order state percept)).Nodup ∧
          ∀ s ∈ directSites (hierDirectEvents order state percept),
            s = .metaController ∨ ∃ slot, s = .skillPolicy slot ∨ s = .skillModel slot := by
      unfold hierDirectEvents
      split
      · obtain ⟨hSkNodup, hSkMem⟩ :=
          directSites_skillDirectEvents_nodup_of_unlinked order state percept unlinked
        split
        · simp only [directSites, List.filterMap_cons, ConsumptionEvent.directSite?,
            List.nodup_cons]
          refine ⟨⟨?_, hSkNodup⟩, ?_⟩
          · intro hMeta
            obtain ⟨slot, hK⟩ := hSkMem .metaController hMeta
            rcases hK with hK | hK <;> cases hK
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hRest
            · exact Or.inl rfl
            · exact Or.inr (hSkMem s hRest)
        · simp only [directSites, List.filterMap_cons, ConsumptionEvent.directSite?]
          exact ⟨hSkNodup, fun s hs => Or.inr (hSkMem s hs)⟩
      · simp [directSites]
    have hTailNodup :
        (directSites (demonDirectEvents interface.layout.length) ++
          directSites (hierDirectEvents order state percept)).Nodup := by
      refine List.nodup_append.mpr ⟨hDemonNodup, hHier.1, ?_⟩
      intro s hsD s' hsH hEq
      subst hEq
      rw [directSites_demonDirectEvents] at hsD
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hsD
      rcases hHier.2 _ hsH with hM | ⟨_, hK | hK⟩
      · cases hM
      · cases hK
      · cases hK
    have hCtrlNotIn : ExecutedSite.control ∉
        directSites (demonDirectEvents interface.layout.length) ++
          directSites (hierDirectEvents order state percept) := by
      intro hIn
      rcases List.mem_append.mp hIn with hD | hH
      · rw [directSites_demonDirectEvents] at hD
        obtain ⟨_, _, hEq⟩ := List.mem_map.mp hD
        cases hEq
      · rcases hHier.2 _ hH with hM | ⟨_, hK | hK⟩
        · cases hM
        · cases hK
        · cases hK
    split
    · rw [List.singleton_append, List.nodup_cons]
      exact ⟨hCtrlNotIn, hTailNodup⟩
    · simpa using hTailNodup

theorem executedStepEvents_onceOnlyNoReplay (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (unlinked : ExecutingUnlinked state.control) :
    OnceOnlyNoReplay (executedStepEvents order state percept) :=
  ⟨executedStepEvents_onArrival order state percept,
   executedStepEvents_oncePerSite order state percept unlinked⟩

theorem executedStepEvents_length_le (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (unlinked : ExecutingUnlinked state.control) :
    (executedStepEvents order state percept).length ≤
      executedEventBound interface.layout.length := by
  have hSkillSlot : ∀ slot, (skillSlotEvents order state percept slot).length ≤ 2 := fun slot =>
    (directSites_skillSlotEvents_of_unlinked order state percept unlinked slot).2.2
  have hSkills :
      (skillDirectEvents order state percept).length ≤ 2 * Acorn.FeatureConstants.skillCount := by
    unfold skillDirectEvents
    have h := flatMap_length_le_mul (List.finRange Acorn.FeatureConstants.skillCount)
      (skillSlotEvents order state percept) 2 hSkillSlot
    simpa [List.length_finRange] using h
  have hHier :
      (hierDirectEvents order state percept).length ≤
        1 + 2 * Acorn.FeatureConstants.skillCount := by
    unfold hierDirectEvents
    split
    · simp only [List.length_cons]
      omega
    · simp
  have hLayout : interface.layout.length = interface.signals.length + 1 := rfl
  have hDemon :
      (demonDirectEvents (interface.signals.length + 1)).length =
        interface.signals.length + 1 := by
    simp [demonDirectEvents]
  have hDirect :
      (executedDirectEvents order state percept).length ≤
        1 + interface.layout.length + 1 + 2 * Acorn.FeatureConstants.skillCount := by
    unfold executedDirectEvents
    split
    · simp
    · simp only [List.length_cons, List.length_append]
      omega
  have hPlan :
      (executedPlanEvents order state percept).length ≤
        planningFrames * planningSlots.length := by
    unfold executedPlanEvents
    split
    · simp only [List.length_append, List.length_map, planningFrames]
      omega
    · simp
  unfold executedStepEvents executedEventBound
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem actOrdered_step_coupled (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (unlinked : ExecutingUnlinked state.control) :
    StepCoupled order state percept := by
  set chosen := state.choose order percept
  let features := (state.advanceClock.frame percept.frame).active
  let units := (state.advanceClock.frame percept.frame).units
  let mid := postDeferredControl order state percept
  have hMidEq : chosen.learned.control =
      mid.learn features percept.frame percept.reward percept.frame.achieved chosen.decision := by
    cases order with
    | learnThenAct =>
      obtain ⟨_, hOrd, hPerc, hFeat, _, _⟩ :=
        state.choose_selected .learnThenAct (by decide) percept
      simp only [chosen, Chosen.learned, mid, postDeferredControl, features, hOrd, hPerc, hFeat]
    | planAfterAct =>
      obtain ⟨_, hOrd, hPerc, hFeat, _, _⟩ :=
        state.choose_selected .planAfterAct (by decide) percept
      simp only [chosen, Chosen.learned, mid, postDeferredControl, features, hOrd, hPerc, hFeat]
    | actThenLearn =>
      obtain ⟨_, hOrd, hPerc, hFeat, _⟩ := state.choose_drawn percept
      simp only [chosen, Chosen.learned, mid, postDeferredControl, features, hOrd, hPerc, hFeat]
  obtain ⟨hMidCore, hMidMeta, hMidSkills⟩ := actOrdered_phase1_spec order state percept unlinked
  let cont := mid.takeoverValue features percept.frame.declared percept.frame.achieved
    chosen.decision
  let followed := mid.followOptions (modelOperations criterion dimension) features
    percept.frame.declared percept.reward percept.frame.achieved chosen.decision
  let spanned := followed.closeSpan cont
  have hFolCore : KeepsCore followed mid := by
    change KeepsCore (mid.followOptions _ _ _ _ _ _) mid
    rw [TemporalControl.followOptions_eq]
    split <;> exact KeepsCore.refl _
  have hFolGap : followed.gap = mid.gap := by
    change (mid.followOptions _ _ _ _ _ _).gap = mid.gap
    rw [TemporalControl.followOptions_eq]
    split <;> rfl
  have hFolMeta : followed.runtime.lifecycle.consumers.metaController =
      mid.runtime.lifecycle.consumers.metaController := by
    change (mid.followOptions _ _ _ _ _ _).runtime.lifecycle.consumers.metaController = _
    rw [TemporalControl.followOptions_eq]
    split <;> rfl
  have hSpanCore : KeepsCore spanned followed := by
    change KeepsCore (followed.closeSpan cont) followed
    cases cont with
    | none => exact KeepsCore.refl _
    | some v => rw [TemporalControl.closeSpan_eq]; exact KeepsCore.refl _
  have hAllCore : KeepsCore spanned state.control :=
    hSpanCore.trans (hFolCore.trans hMidCore)
  have hLearnDef : mid.learn features percept.frame percept.reward percept.frame.achieved
      chosen.decision = spanned.finish features percept.frame percept.reward chosen.decision := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, executedStepEvents_onceOnlyNoReplay order state percept unlinked⟩
  · unfold ControlStepCoupled
    dsimp only
    rw [hMidEq, hLearnDef, TemporalControl.finish_eq, control_direct_mem_iff]
    dsimp only [TemporalControl.predictionView, TemporalControl.recordEpisodes,
      PredictionControl.advanceWith, PrimitiveControl.finish]
    unfold controlDirectFires
    by_cases hF : profile.mode = .frozen
    · simp only [hF, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, not_false_eq_true,
        beq_self_eq_true, ↓reduceIte]
      exact ⟨fun _ => hAllCore.1, (fun h => by cases h)⟩
    · have nf : (profile.mode == .frozen) = false := by simp [hF]
      have nfb : (profile.mode != .frozen) = true := by simp [hF]
      simp only [nf, nfb, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      rw [hAllCore.1, hAllCore.2.2.1, hAllCore.2.2.2]
      cases hCr : state.control.credit with
      | perStep =>
        have hKind : profile.credit = .perStep := by
          rw [← state.control.creditMatches, hCr]; rfl
        simp [hKind, PrimitiveControl.creditStep, features, chosen]
      | noSpan =>
        have hKind : profile.credit = .noSpanCredit := by
          rw [← state.control.creditMatches, hCr]; rfl
        cases hOwn : chosen.decision.own <;>
          simp [hKind, PrimitiveControl.creditStep, features, chosen]
      | catchUp gap =>
        have hKind : profile.credit = .smdpCatchUp := by
          rw [← state.control.creditMatches, hCr]; rfl
        cases hOwn : chosen.decision.own <;>
          simp [hKind, PrimitiveControl.creditStep, features, chosen]
  · unfold DemonStepCoupled
    dsimp only
    intro i
    rw [hMidEq, hLearnDef, TemporalControl.finish_eq, demon_direct_mem_iff]
    dsimp only [TemporalControl.predictionView, TemporalControl.recordEpisodes,
      PredictionControl.advanceWith]
    rw [hAllCore.2.1]
    by_cases hF : profile.mode = .frozen
    · simp [hF]
    · have nf : (profile.mode == .frozen) = false := by simp [hF]
      simp only [nf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun h => absurd hF h, fun _ =>
        demonBank_step_slot_exact state.control.runtime.lifecycle.consumers.demons features
          (signalValues percept.frame percept.reward) i⟩
  · unfold MetaStepCoupled
    dsimp only
    rw [hMidEq, hLearnDef]
    have hFinMeta : (spanned.finish features percept.frame percept.reward
        chosen.decision).runtime.lifecycle.consumers.metaController =
        spanned.runtime.lifecycle.consumers.metaController := by
      rw [TemporalControl.finish_eq]
    rw [hFinMeta, meta_direct_mem_iff]
    have hPlanIff :
        (∃ origin, ConsumptionEvent.modelPlan .metaController origin ∈
          executedStepEvents order state percept) ↔
        profile.mode ≠ .frozen ∧ profile.usesHierarchy = true ∧ planning = .expectation ∧
          chosen.decision.metaDecision.isSome = true := by
      constructor
      · rintro ⟨origin, h⟩
        exact (executedStepEvents_plan_iff order state percept).mp ⟨.metaController, origin, h⟩
      · intro h
        obtain ⟨site, origin, held⟩ := (executedStepEvents_plan_iff order state percept).mpr h
        have hEqSite : site = .metaController := by
          unfold executedStepEvents at held
          rcases List.mem_append.mp held with bm | m
          · rcases List.mem_append.mp bm with d | p
            · exfalso
              unfold executedDirectEvents at d
              split at d
              · cases d
              · rcases List.mem_cons.mp d with hC | hR
                · split at hC <;> cases hC
                · rcases List.mem_append.mp hR with hD | hH
                  · obtain ⟨_, _, hE⟩ := List.mem_map.mp hD; cases hE
                  · unfold hierDirectEvents at hH
                    split at hH
                    · rcases List.mem_cons.mp hH with hM | hS
                      · split at hM <;> cases hM
                      · obtain ⟨slot, _, hSl⟩ := List.mem_flatMap.mp hS
                        rcases (skillSlotEvents_mem_iff order state percept slot _).mp hSl with
                          ⟨_, hEq⟩ | ⟨_, hEq⟩ <;> cases hEq
                    · cases hH
            · unfold executedPlanEvents at p
              split at p
              · rcases List.mem_append.mp p with h1 | h2
                · obtain ⟨_, _, hE⟩ := List.mem_map.mp h1
                  exact (ConsumptionEvent.modelPlan.inj hE.symm).1
                · obtain ⟨_, _, hE⟩ := List.mem_map.mp h2
                  exact (ConsumptionEvent.modelPlan.inj hE.symm).1
              · cases p
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
            rcases m with h | h | h <;> cases h
        subst hEqSite
        exact ⟨origin, held⟩
    rw [hPlanIff]
    cases hMD : chosen.decision.metaDecision.isSome with
    | false =>
      obtain ⟨hMidMetaEq, hMidGap⟩ := hMidMeta.1 hMD
      refine ⟨fun hNoD _ => ?_, fun hD _ => ?_, (fun _ hP => by cases hP.2.2.2),
        (fun hP => by cases hP.2.2.2)⟩
      · have hContNone : cont = none := by
          unfold cont TemporalControl.takeoverValue
          by_cases hC : (profile.usesHierarchy && profile.mode != .frozen &&
              chosen.decision.source == .explorationContinuation) = true
          · simp only [hC, ↓reduceIte]
            cases hEnd : chosen.decision.ended with
            | none => rfl
            | some ev =>
              exfalso
              apply hNoD
              unfold metaDirectFires
              simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hC
              simp [chosen, hC.1.1, hC.1.2, hC.2, hEnd]
          · have hCf : (profile.usesHierarchy && profile.mode != .frozen &&
                chosen.decision.source == .explorationContinuation) = false :=
              Bool.eq_false_iff.mpr hC
            simp [hCf]
        have hSpEq : spanned = followed := by simp [spanned, hContNone, TemporalControl.closeSpan]
        rw [hSpEq, hFolMeta, hMidMetaEq]
        exact .refl _
      · unfold metaDirectFires at hD
        simp only [chosen, hMD, Bool.false_or, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hD
        obtain ⟨⟨hNf, hH⟩, hSrc, hEnd⟩ := hD
        cases hEndVal : chosen.decision.ended with
        | none => rw [hEndVal] at hEnd; cases hEnd
        | some ev =>
          have hC : (profile.usesHierarchy && profile.mode != .frozen &&
              chosen.decision.source == .explorationContinuation) = true := by
            simp [chosen, hH, hNf, hSrc]
          have hContSome : ∃ v, cont = some v := by
            unfold cont TemporalControl.takeoverValue
            simp [hC, hEndVal]
          obtain ⟨v, hContEq⟩ := hContSome
          have hSpEq : spanned.runtime.lifecycle.consumers.metaController =
              state.control.runtime.lifecycle.consumers.metaController.closeStep
                (criterion.center (state.control.gap.accumulate percept.reward
                  criterion.rule.gamma).close.1
                  (state.control.gap.accumulate percept.reward criterion.rule.gamma).close.2
                  state.control.average.rate) v
                (state.control.gap.accumulate percept.reward criterion.rule.gamma).close.2 := by
            change (followed.closeSpan cont).runtime.lifecycle.consumers.metaController = _
            rw [hContEq, TemporalControl.closeSpan_eq]
            dsimp only
            rw [hFolMeta, hMidMetaEq, hFolGap, hMidGap hH hNf hSrc hEnd,
              (hFolCore.trans hMidCore).2.2.2]
          rw [hSpEq]
          exact ⟨_, .refl _, DirectMetaOp.closeStep _ v⟩
    | true =>
      obtain ⟨hSrcNe, hMF, hMA⟩ := hMidMeta.2 hMD
      have hContNone : cont = none := by
        unfold cont TemporalControl.takeoverValue
        have hBeq : (chosen.decision.source == .explorationContinuation) = false :=
          Bool.eq_false_iff.mpr fun h => hSrcNe (beq_iff_eq.mp h)
        simp [hBeq]
      have hSpEq : spanned.runtime.lifecycle.consumers.metaController =
          mid.runtime.lifecycle.consumers.metaController := by
        change (followed.closeSpan cont).runtime.lifecycle.consumers.metaController = _
        rw [hContNone]
        exact hFolMeta
      rw [hSpEq]
      refine ⟨fun hNoD _ => ?_, fun hD hNoP => ?_, fun _ hP => ?_, fun hP => ?_⟩
      · by_cases hF : profile.mode = .frozen
        · exact hMF hF
        · exfalso
          obtain ⟨hH, _, _⟩ := hMA hF
          apply hNoD
          unfold metaDirectFires
          simp [chosen, hF, hH, hMD]
      · unfold metaDirectFires at hD
        simp only [chosen, hMD, Bool.true_or, Bool.and_true, Bool.and_eq_true, bne_iff_ne] at hD
        obtain ⟨hNf, hH⟩ := hD
        by_cases hExp : planning = .expectation
        · exact absurd ⟨hNf, hH, hExp, rfl⟩ hNoP
        · exact (hMA hNf).2.1 (planning_eq_none_of_ne hExp)
      · obtain ⟨hNf, _, hPl, _⟩ := hP
        exact (hMA hNf).2.2 hPl
      · obtain ⟨hNf, hH, _, _⟩ := hP
        unfold metaDirectFires
        simp [chosen, hNf, hH, hMD]
  · unfold SkillPolicyStepCoupled
    dsimp only
    intro slot
    rw [hMidEq, skillPolicy_direct_mem_iff]
    have hComp := compose_skill_phases state.control mid features percept.frame percept.reward
      percept.frame.achieved chosen.decision (phase1SkillFlags order state percept slot) slot
      hMidCore (hMidSkills slot)
    unfold skillDirectFlags at *
    by_cases hActive : profile.mode ≠ .frozen ∧ profile.usesHierarchy = true
    · refine ⟨fun hNo => hComp.1 ?_, fun hYes => hComp.2.1 hYes.2.2⟩
      exact Bool.eq_false_iff.mpr fun hT => hNo ⟨hActive.1, hActive.2, hT⟩
    · refine ⟨fun _ => hComp.1 ?_, fun hYes => absurd ⟨hYes.1, hYes.2.1⟩ hActive⟩
      have hInact : (profile.usesHierarchy && profile.mode != .frozen) = false := by
        by_cases hH : profile.usesHierarchy = true
        · have hF : profile.mode = .frozen := by
            by_contra hNf; exact hActive ⟨hNf, hH⟩
          simp [hF]
        · have hHf : profile.usesHierarchy = false := Bool.eq_false_iff.mpr hH
          simp [hHf]
      have hP1 : (phase1SkillFlags order state percept slot).1 = false := by
        cases order <;> simp [phase1SkillFlags, selectPhase1Flags, drawPhase1Flags, hInact]
      have hP2 : (phase2SkillFlags mid features percept.frame.declared slot).1 = false := by
        simp [phase2SkillFlags, hInact]
      simp [hP1, hP2]
  · unfold SkillModelStepCoupled
    dsimp only
    intro slot
    rw [hMidEq, skillModel_direct_mem_iff]
    have hComp := compose_skill_phases state.control mid features percept.frame percept.reward
      percept.frame.achieved chosen.decision (phase1SkillFlags order state percept slot) slot
      hMidCore (hMidSkills slot)
    unfold skillDirectFlags at *
    by_cases hActive : profile.mode ≠ .frozen ∧ profile.usesHierarchy = true
    · refine ⟨fun hNo => hComp.2.2.1 ?_, fun hYes => hComp.2.2.2 hYes.2.2⟩
      exact Bool.eq_false_iff.mpr fun hT => hNo ⟨hActive.1, hActive.2, hT⟩
    · refine ⟨fun _ => hComp.2.2.1 ?_, fun hYes => absurd ⟨hYes.1, hYes.2.1⟩ hActive⟩
      have hInact : (profile.usesHierarchy && profile.mode != .frozen) = false := by
        by_cases hH : profile.usesHierarchy = true
        · have hF : profile.mode = .frozen := by
            by_contra hNf; exact hActive ⟨hNf, hH⟩
          simp [hF]
        · have hHf : profile.usesHierarchy = false := Bool.eq_false_iff.mpr hH
          simp [hHf]
      have hP1 : (phase1SkillFlags order state percept slot).2 = false := by
        cases order <;> simp [phase1SkillFlags, selectPhase1Flags, drawPhase1Flags, hInact]
      have hP2 : (phase2SkillFlags mid features percept.frame.declared slot).2 = false := by
        simp [phase2SkillFlags, hInact]
      simp [hP1, hP2]
  · unfold RetireStepCoupled
    have hUnits : chosen.units = units := by
      cases order with
      | learnThenAct => exact (state.choose_selected .learnThenAct (by decide) percept).2.2.2.2.1
      | planAfterAct => exact (state.choose_selected .planAfterAct (by decide) percept).2.2.2.2.1
      | actThenLearn => exact (state.choose_drawn percept).2.2.2.2
    have hFinal : (state.actOrdered order percept).1 = chosen.learned.retire units := by
      unfold Agent.actOrdered Chosen.learn
      rw [hUnits]
    rw [hFinal]
    exact ⟨rfl, agent_retire_structure chosen.learned units⟩

def actOrderedTrajectory (order : StepOrder)
    (start : Agent interface profile config criterion dimension planning)
    (percepts : Nat → Percept interface) :
    Nat → Agent interface profile config criterion dimension planning
  | 0 => start
  | step + 1 =>
    ((actOrderedTrajectory order start percepts step).actOrdered order (percepts step)).1

theorem executingUnlinked_actOrderedTrajectory (order : StepOrder)
    (start : Agent interface profile config criterion dimension planning)
    (percepts : Nat → Percept interface) (unlinked : ExecutingUnlinked start.control)
    (step : Nat) :
    ExecutingUnlinked (actOrderedTrajectory order start percepts step).control := by
  induction step with
  | zero => exact unlinked
  | succ k ih => exact executingUnlinked_actOrdered order _ _ ih

theorem executingUnlinked_kernelMemoryAt (world : Kernel.World interface) (order : StepOrder)
    (start : Agent interface profile config criterion dimension planning)
    (worldStart : world.State) (unlinked : ExecutingUnlinked start.control) (step : Nat) :
    ExecutingUnlinked
      (Kernel.memoryAt world (orderedAgent order start) worldStart step).control := by
  induction step with
  | zero => exact unlinked
  | succ k ih => exact executingUnlinked_actOrdered order _ _ ih

private theorem directCountInStep_append {Site : Type} [DecidableEq Site]
    (left right : List (ConsumptionEvent Site)) (step : Nat) (site : Site) (experience : Nat) :
    directCountInStep (left ++ right) step site experience =
      directCountInStep left step site experience +
        directCountInStep right step site experience := by
  simp [directCountInStep, List.filter_append]

private theorem directCountInStep_flatMap {α Site : Type} [DecidableEq Site]
    (l : List α) (f : α → List (ConsumptionEvent Site))
    (step : Nat) (site : Site) (experience : Nat) :
    directCountInStep (l.flatMap f) step site experience =
      (l.map fun a => directCountInStep (f a) step site experience).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, directCountInStep_append, List.map_cons, List.sum_cons, ih]

private theorem directCountInStep_eq_zero_of_forall {Site : Type} [DecidableEq Site]
    (events : List (ConsumptionEvent Site)) (step : Nat) (site : Site) (experience : Nat)
    (h : ∀ e ∈ events, consumesAtBool step site experience e = false) :
    directCountInStep events step site experience = 0 := by
  unfold directCountInStep
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he ht
  rw [h e he] at ht
  cases ht

private theorem sum_map_eq_single {α : Type} {l : List α} (nodup : l.Nodup)
    {a : α} (mem : a ∈ l) (f : α → Nat) (zero : ∀ x, x ≠ a → f x = 0) :
    (l.map f).sum = f a := by
  induction l with
  | nil => cases mem
  | cons head rest ih =>
    rw [List.nodup_cons] at nodup
    rcases List.mem_cons.mp mem with rfl | hIn
    · have hRest : (rest.map f).sum = 0 := by
        apply List.sum_eq_zero
        intro v hv
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
        exact zero x (fun h => nodup.1 (h ▸ hx))
      simp [hRest]
    · have hHead : f head = 0 := zero head (fun h => nodup.1 (h ▸ hIn))
      simp [hHead, ih nodup.2 hIn]

private theorem directCountInStep_skillPhaseEvents_policy (layoutLen : Nat)
    (slot target : Fin Acorn.FeatureConstants.skillCount) (flags : Bool × Bool) (step : Nat) :
    directCountInStep (skillPhaseEvents layoutLen slot flags) step (.skillPolicy target) step =
      if slot = target then (if flags.1 then 1 else 0) else 0 := by
  unfold directCountInStep skillPhaseEvents
  rcases flags with ⟨b1, b2⟩
  by_cases hEq : slot = target
  · subst hEq
    cases b1 <;> cases b2 <;> simp [consumesAtBool]
  · cases b1 <;> cases b2 <;> simp [consumesAtBool, hEq]

private theorem directCountInStep_skillPhaseEvents_model (layoutLen : Nat)
    (slot target : Fin Acorn.FeatureConstants.skillCount) (flags : Bool × Bool) (step : Nat) :
    directCountInStep (skillPhaseEvents layoutLen slot flags) step (.skillModel target) step =
      if slot = target then (if flags.2 then 1 else 0) else 0 := by
  unfold directCountInStep skillPhaseEvents
  rcases flags with ⟨b1, b2⟩
  by_cases hEq : slot = target
  · subst hEq
    cases b1 <;> cases b2 <;> simp [consumesAtBool]
  · cases b1 <;> cases b2 <;> simp [consumesAtBool, hEq]

theorem directCountInStep_skillPolicy_eq (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (notFrozen : profile.mode ≠ .frozen)
    (usesHier : profile.usesHierarchy = true)
    (slot : Fin Acorn.FeatureConstants.skillCount) (step : Nat) :
    let sp1 := phase1SkillSplit order state percept slot
    let p2 := phase2SkillFlags (postDeferredControl order state percept)
      (state.advanceClock.frame percept.frame).active percept.frame.declared slot
    directCountInStep (executedStepEvents order state percept) step (.skillPolicy slot) step =
      (if sp1.1.1 then 1 else 0) + (if sp1.2.1 then 1 else 0) + (if p2.1 then 1 else 0) := by
  dsimp only
  unfold executedStepEvents
  rw [directCountInStep_append, directCountInStep_append]
  have hPlan : directCountInStep (executedPlanEvents order state percept) step
      (.skillPolicy slot) step = 0 := by
    apply directCountInStep_eq_zero_of_forall
    intro e he
    unfold executedPlanEvents at he
    split at he
    · rcases List.mem_append.mp he with h1 | h2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
    · cases he
  have hMaint : directCountInStep (Site := ExecutedSite interface.layout.length)
      [.stateMaintenance .designedState, .stateMaintenance .searchControlQuery,
       .stateMaintenance .accounting] step (.skillPolicy slot) step = 0 := rfl
  simp only [hPlan, hMaint, Nat.add_zero]
  unfold executedDirectEvents
  have nf : (profile.mode == .frozen) = false := by simp [notFrozen]
  simp only [nf, Bool.false_eq_true, ↓reduceIte]
  have hCtrlHead :
      directCountInStep
          ((if controlDirectFires order state percept then
              ConsumptionEvent.direct (ExecutedSite.control (layoutLen := interface.layout.length))
                .arriving
            else .creditTrace .control) ::
            (demonDirectEvents interface.layout.length ++ hierDirectEvents order state percept))
          step (.skillPolicy slot) step =
        directCountInStep
          (demonDirectEvents interface.layout.length ++ hierDirectEvents order state percept)
          step (.skillPolicy slot) step := by
    unfold directCountInStep
    split <;> simp [consumesAtBool]
  rw [hCtrlHead, directCountInStep_append]
  have hDemon : directCountInStep (demonDirectEvents interface.layout.length) step
      (.skillPolicy slot) step = 0 := by
    apply directCountInStep_eq_zero_of_forall
    intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    simp [consumesAtBool]
  rw [hDemon, Nat.zero_add]
  unfold hierDirectEvents
  simp only [usesHier, ↓reduceIte]
  have hMetaHead :
      directCountInStep
          ((if metaDirectFires order state percept then
              ConsumptionEvent.direct
                (ExecutedSite.metaController (layoutLen := interface.layout.length)) .arriving
            else .creditTrace .metaController) :: skillDirectEvents order state percept)
          step (.skillPolicy slot) step =
        directCountInStep (skillDirectEvents order state percept) step (.skillPolicy slot)
          step := by
    unfold directCountInStep
    split <;> simp [consumesAtBool]
  rw [hMetaHead]
  unfold skillDirectEvents
  rw [directCountInStep_flatMap]
  rw [sum_map_eq_single (List.nodup_finRange _) (List.mem_finRange slot) _ (fun sl hNe => by
    unfold skillSlotEvents
    rw [directCountInStep_append, directCountInStep_append,
      directCountInStep_skillPhaseEvents_policy, directCountInStep_skillPhaseEvents_policy,
      directCountInStep_skillPhaseEvents_policy]
    simp [hNe])]
  unfold skillSlotEvents
  rw [directCountInStep_append, directCountInStep_append,
    directCountInStep_skillPhaseEvents_policy, directCountInStep_skillPhaseEvents_policy,
    directCountInStep_skillPhaseEvents_policy]
  simp

theorem directCountInStep_skillModel_eq (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (percept : Percept interface) (notFrozen : profile.mode ≠ .frozen)
    (usesHier : profile.usesHierarchy = true)
    (slot : Fin Acorn.FeatureConstants.skillCount) (step : Nat) :
    let sp1 := phase1SkillSplit order state percept slot
    let p2 := phase2SkillFlags (postDeferredControl order state percept)
      (state.advanceClock.frame percept.frame).active percept.frame.declared slot
    directCountInStep (executedStepEvents order state percept) step (.skillModel slot) step =
      (if sp1.1.2 then 1 else 0) + (if sp1.2.2 then 1 else 0) + (if p2.2 then 1 else 0) := by
  dsimp only
  unfold executedStepEvents
  rw [directCountInStep_append, directCountInStep_append]
  have hPlan : directCountInStep (executedPlanEvents order state percept) step
      (.skillModel slot) step = 0 := by
    apply directCountInStep_eq_zero_of_forall
    intro e he
    unfold executedPlanEvents at he
    split at he
    · rcases List.mem_append.mp he with h1 | h2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
    · cases he
  have hMaint : directCountInStep (Site := ExecutedSite interface.layout.length)
      [.stateMaintenance .designedState, .stateMaintenance .searchControlQuery,
       .stateMaintenance .accounting] step (.skillModel slot) step = 0 := rfl
  simp only [hPlan, hMaint, Nat.add_zero]
  unfold executedDirectEvents
  have nf : (profile.mode == .frozen) = false := by simp [notFrozen]
  simp only [nf, Bool.false_eq_true, ↓reduceIte]
  have hCtrlHead :
      directCountInStep
          ((if controlDirectFires order state percept then
              ConsumptionEvent.direct (ExecutedSite.control (layoutLen := interface.layout.length))
                .arriving
            else .creditTrace .control) ::
            (demonDirectEvents interface.layout.length ++ hierDirectEvents order state percept))
          step (.skillModel slot) step =
        directCountInStep
          (demonDirectEvents interface.layout.length ++ hierDirectEvents order state percept)
          step (.skillModel slot) step := by
    unfold directCountInStep
    split <;> simp [consumesAtBool]
  rw [hCtrlHead, directCountInStep_append]
  have hDemon : directCountInStep (demonDirectEvents interface.layout.length) step
      (.skillModel slot) step = 0 := by
    apply directCountInStep_eq_zero_of_forall
    intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
    simp [consumesAtBool]
  rw [hDemon, Nat.zero_add]
  unfold hierDirectEvents
  simp only [usesHier, ↓reduceIte]
  have hMetaHead :
      directCountInStep
          ((if metaDirectFires order state percept then
              ConsumptionEvent.direct
                (ExecutedSite.metaController (layoutLen := interface.layout.length)) .arriving
            else .creditTrace .metaController) :: skillDirectEvents order state percept)
          step (.skillModel slot) step =
        directCountInStep (skillDirectEvents order state percept) step (.skillModel slot) step := by
    unfold directCountInStep
    split <;> simp [consumesAtBool]
  rw [hMetaHead]
  unfold skillDirectEvents
  rw [directCountInStep_flatMap]
  rw [sum_map_eq_single (List.nodup_finRange _) (List.mem_finRange slot) _ (fun sl hNe => by
    unfold skillSlotEvents
    rw [directCountInStep_append, directCountInStep_append,
      directCountInStep_skillPhaseEvents_model, directCountInStep_skillPhaseEvents_model,
      directCountInStep_skillPhaseEvents_model]
    simp [hNe])]
  unfold skillSlotEvents
  rw [directCountInStep_append, directCountInStep_append,
    directCountInStep_skillPhaseEvents_model, directCountInStep_skillPhaseEvents_model,
    directCountInStep_skillPhaseEvents_model]
  simp

private theorem corrupted_state_violates_onceOnly (cfg : Features.Config) (dim : Dimension)
    (agent : Agent Grid.interface resumableProfile cfg .discounted dim .none)
    (hAgPhase : agent.control.runtime.references.phase =
      .option ⟨0, by decide⟩ (OptionActivation.stored ⟨1, by decide⟩ false))
    (hAgInt : (agent.control.runtime.lifecycle.consumers.skills.get ⟨0, by decide⟩).interest =
      .learned .neutral)
    (hAgFol : (agent.control.runtime.lifecycle.consumers.skills.get ⟨0, by decide⟩).following =
      some ⟨⟨1, by decide⟩, true, false⟩)
    (hAgDemons : agent.control.runtime.lifecycle.consumers.demons =
      DemonBank.initial dim Grid.interface.layout)
    (percept : Percept Grid.interface) (hAchieved : percept.frame.achieved = true) :
    let slot0 : Fin Acorn.FeatureConstants.skillCount := ⟨0, by decide⟩
    let events := executedStepEvents .learnThenAct agent percept
    ¬ OnceOnlyNoReplay events ∧
      ∀ step,
        directCountInStep events step (.skillPolicy slot0) step = 2 ∧
        directCountInStep events step (.skillModel slot0) step = 2 := by
  let slot0 : Fin Acorn.FeatureConstants.skillCount := ⟨0, by decide⟩
  let act0 : OptionActivation (resumableProfile.mode != .frozen) :=
    OptionActivation.stored ⟨1, by decide⟩ false
  let f0 : Following := ⟨⟨1, by decide⟩, true, false⟩
  let features := (agent.advanceClock.frame percept.frame).active
  obtain ⟨hSel, hOrd, _, _, _, _⟩ := agent.choose_selected .learnThenAct (by decide) percept
  let prep := agent.advanceClock.control.prepareSelection
    (modelOperations .discounted dim) features percept.reward
  have hPrepPhase : prep.runtime.references.phase = .option slot0 act0 := hAgPhase
  have hPrepDemons : prep.runtime.lifecycle.consumers.demons =
      DemonBank.initial dim Grid.interface.layout := hAgDemons
  have hServeNone : prep.serve features = none := by
    unfold TemporalControl.serve
    rw [hPrepPhase]
  let free := prep.withPhase .idle
  let skill0 := free.runtime.lifecycle.consumers.skills.get slot0
  have hSkill0Eq : skill0 = agent.control.runtime.lifecycle.consumers.skills.get slot0 := rfl
  have hSkill0Int : skill0.interest = .learned .neutral := hSkill0Eq ▸ hAgInt
  have hSkill0Fol : skill0.following = some f0 := hSkill0Eq ▸ hAgFol
  have hPot0 : skill0.interest.potential features percept.frame.declared = some false := by
    rw [hSkill0Int]
    simp [Interest.potential_def, Assignment.potential_def, Assignment.feature]
  let metaPol := free.runtime.lifecycle.consumers.metaController.snapshot
    (count := metaCount) features free.metaRate
  let est := comparisonValue .discounted metaPol
  have hDecide : skill0.decideOption act0 features false true est free.skillRate =
      .ending .goal :=
    Skill.goal_ends skill0 act0 features false est free.skillRate
  let closing : Closing Grid.interface.actions cfg .discounted dim Grid.interface.layout
      (EndingPayload (resumableProfile.mode != .frozen)) :=
    ⟨slot0, ⟨act0, false, .goal⟩, none⟩
  let closed := free.closeOption (modelOperations .discounted dim) features closing
    percept.reward est
  have hSelBound :
      closed.1.atBoundary (modelOperations .discounted dim) (planningBoundary .none) features
        percept.frame.declared percept.reward true none (some closed.2) =
      some ((agent.choose .learnThenAct percept).control,
        (agent.choose .learnThenAct percept).decision) := by
    have hSel' : agent.advanceClock.control.selectWithOperations
        (modelOperations .discounted dim) (planningBoundary .none) features
        percept.frame.declared percept.reward true =
        some ((agent.choose .learnThenAct percept).control,
          (agent.choose .learnThenAct percept).decision) := by
      simpa [TemporalControl.select, firstPlanning, hAchieved] using hSel
    unfold TemporalControl.selectWithOperations at hSel'
    dsimp only at hSel'
    have hServeNone' : (agent.advanceClock.control.prepareSelection
        (modelOperations .discounted dim) features percept.reward).serve features = none :=
      hServeNone
    rw [hServeNone'] at hSel'
    dsimp only at hSel'
    have hUseHier : (!resumableProfile.usesHierarchy) = false := rfl
    rw [hUseHier] at hSel'
    simp only [Bool.false_eq_true, ↓reduceIte] at hSel'
    have hPhase' : (agent.advanceClock.control.prepareSelection
        (modelOperations .discounted dim) features percept.reward).runtime.references.phase =
        .option slot0 act0 := hPrepPhase
    rw [hPhase'] at hSel'
    dsimp only at hSel'
    have hPotFree : (free.runtime.lifecycle.consumers.skills.get slot0).interest.potential
        features percept.frame.declared = some false := hPot0
    rw [hPotFree] at hSel'
    simp only [bind, Option.bind] at hSel'
    have hDecFree : (free.runtime.lifecycle.consumers.skills.get slot0).decideOption act0
        features false true est free.skillRate = .ending .goal := hDecide
    rw [hDecFree] at hSel'
    exact hSel'
  have hClosedSkill0 :
      closed.1.runtime.lifecycle.consumers.skills.get slot0 =
        skill0.endTemporal (modelOperations .discounted dim) free.valueFunction features
          closing.activation percept.reward est free.average.rate := by
    simp [closed, TemporalControl.closeOption_eq, closing, TemporalControl.withSkill,
      vec_get_eq, skill0]
  have hClosedFol :
      (closed.1.runtime.lifecycle.consumers.skills.get slot0).following = some f0 := by
    rw [hClosedSkill0, Skill.endTemporal_def, Skill.terminateOption_def]
    simp only [closing, act0, OptionActivation.learning]
    exact hSkill0Fol
  have hClosedInt :
      (closed.1.runtime.lifecycle.consumers.skills.get slot0).interest = .learned .neutral := by
    rw [hClosedSkill0, Skill.endTemporal_interest]
    exact hSkill0Int
  have hDemonsInit : closed.1.runtime.lifecycle.consumers.demons =
      DemonBank.initial dim Grid.interface.layout := by
    have hK := free.closeOption_keeps free ⟨rfl, rfl⟩
      (modelOperations .discounted dim) features closing percept.reward est
    exact hK.2.trans hPrepDemons
  let ref := closed.1.refreshFree none
  obtain ⟨_, _, hRefFolEq, hRefInt', hRef2None⟩ :=
    refreshFree_keeps_neutral_slot cfg dim closed.1 slot0 hDemonsInit hClosedInt
  have hRefFol' : (ref.1.runtime.lifecycle.consumers.skills.get slot0).following = some f0 :=
    hRefFolEq.trans hClosedFol
  unfold TemporalControl.atBoundary at hSelBound
  dsimp only at hSelBound
  have hRef2' : (closed.1.refreshFree none).2 = none := hRef2None
  rw [hRef2'] at hSelBound
  dsimp only at hSelBound
  let drawn := (ref.1.planFree (planningBoundary .none) features).drawMeta features
  let learnedMeta := drawn.1.learnMeta features drawn.2
  have hLmSkills : learnedMeta.runtime.lifecycle.consumers.skills =
      ref.1.runtime.lifecycle.consumers.skills := by
    change (drawn.1.learnMeta features drawn.2).runtime.lifecycle.consumers.skills = _
    rw [TemporalControl.learnMeta_eq]
    rfl
  change drawn.1.dispatchMeta (modelOperations .discounted dim) features percept.frame.declared
      percept.reward true drawn.2 (some closed.2) =
    some ((agent.choose .learnThenAct percept).control,
      (agent.choose .learnThenAct percept).decision) at hSelBound
  rw [TemporalControl.dispatchMeta_eq] at hSelBound
  dsimp only at hSelBound
  let refSkill0 := ref.1.runtime.lifecycle.consumers.skills.get slot0
  have hPotRef : refSkill0.interest.potential features percept.frame.declared = some false := by
    change (ref.1.runtime.lifecycle.consumers.skills.get slot0).interest.potential features
      percept.frame.declared = some false
    rw [hRefInt']
    simp [Interest.potential_def, Assignment.potential_def, Assignment.feature]
  have hSp1 : phase1SkillSplit .learnThenAct agent percept slot0 =
      boundaryPhase1Split closed.1 (planningBoundary .none) features percept.frame.declared
        none (some slot0) slot0 := by
    unfold phase1SkillSplit selectPhase1Split
    have hCond : (resumableProfile.usesHierarchy && resumableProfile.mode != .frozen) = true := rfl
    simp only [hCond, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hServeNone' : (agent.advanceClock.control.prepareSelection
        (modelOperations .discounted dim) features percept.reward).serve features = none :=
      hServeNone
    rw [hServeNone']
    dsimp only
    have hPhase' : (agent.advanceClock.control.prepareSelection
        (modelOperations .discounted dim) features percept.reward).runtime.references.phase =
        .option slot0 act0 := hPrepPhase
    rw [hPhase']
    dsimp only
    have hPotFree : (free.runtime.lifecycle.consumers.skills.get slot0).interest.potential
        features percept.frame.declared = some false := hPot0
    rw [hPotFree]
    dsimp only
    rw [hAchieved]
    have hDecFree : (free.runtime.lifecycle.consumers.skills.get slot0).decideOption act0
        features false true est free.skillRate = .ending .goal := hDecide
    rw [hDecFree]
    rfl
  have hSp1Fst : (phase1SkillSplit .learnThenAct agent percept slot0).1 = (true, true) := by
    rw [hSp1]
    unfold boundaryPhase1Split
    simp
  have hMidEq : postDeferredControl .learnThenAct agent percept =
      (agent.choose .learnThenAct percept).control := by
    simp only [postDeferredControl, TemporalControl.deferred]
  have hSum :
      let sp1 := phase1SkillSplit .learnThenAct agent percept slot0
      let p2 := phase2SkillFlags (postDeferredControl .learnThenAct agent percept) features
        percept.frame.declared slot0
      ((if sp1.1.1 then 1 else 0) + (if sp1.2.1 then 1 else 0) + (if p2.1 then 1 else 0) = 2) ∧
      ((if sp1.1.2 then 1 else 0) + (if sp1.2.2 then 1 else 0) + (if p2.2 then 1 else 0) = 2) := by
    cases hMetaAct : skillOfMeta drawn.2.action with
    | none =>
      simp only [hMetaAct, pure, Option.some.injEq] at hSelBound
      have hChCtrl : (agent.choose .learnThenAct percept).control =
          (learnedMeta.choosePrimitive features drawn.2.snapshot.values (some drawn.2)
            (some closed.2)).1 := (congrArg Prod.fst hSelBound).symm
      have hChActive : (agent.choose .learnThenAct percept).control.activeSlot = none := by
        rw [hChCtrl]
        exact (learnedMeta.primitive_episodes features drawn.2.snapshot.values (some drawn.2)
          (some closed.2)).2.1
      have hChSkills :
          (agent.choose .learnThenAct percept).control.runtime.lifecycle.consumers.skills =
            ref.1.runtime.lifecycle.consumers.skills := by
        rw [hChCtrl]
        exact hLmSkills
      have hSp1Snd : (phase1SkillSplit .learnThenAct agent percept slot0).2 = (false, false) := by
        have hAct' : skillOfMeta (((closed.1.refreshFree none).1.planFree
            (planningBoundary .none) features).drawMeta features).2.action = none := hMetaAct
        rw [hSp1]
        unfold boundaryPhase1Split
        dsimp only
        rw [hAct']
      have hP2 : phase2SkillFlags (postDeferredControl .learnThenAct agent percept) features
          percept.frame.declared slot0 = (true, true) := by
        rw [hMidEq]
        unfold phase2SkillFlags
        have hNe : ((agent.choose .learnThenAct percept).control.activeSlot != some slot0) =
            true := by rw [hChActive]; rfl
        have hC : (resumableProfile.usesHierarchy && resumableProfile.mode != .frozen &&
            ((agent.choose .learnThenAct percept).control.activeSlot != some slot0)) = true := by
          rw [hNe]; rfl
        simp only [hC, ↓reduceIte]
        have hSk :
            (agent.choose .learnThenAct percept).control.runtime.lifecycle.consumers.skills.get
              slot0 = refSkill0 := by simp [vec_get_eq, hChSkills, refSkill0]
        rw [hSk, hPotRef, hRefFol']
      simp [hSp1Fst, hSp1Snd, hP2]
    | some startSlot =>
      simp only [hMetaAct] at hSelBound
      cases hPotStart :
          ((drawn.1.learnMeta features drawn.2).runtime.lifecycle.consumers.skills.get
            startSlot).interest.potential features percept.frame.declared with
      | none => simp [hPotStart, bind, Option.bind] at hSelBound
      | some potStart =>
        simp only [hPotStart, bind, Option.bind, pure, Option.some.injEq] at hSelBound
        have hChCtrl : (agent.choose .learnThenAct percept).control =
            ((learnedMeta.withSkill startSlot
              (((learnedMeta.runtime.lifecycle.consumers.skills.get startSlot).settleTemporal
                (modelOperations .discounted dim) learnedMeta.valueFunction features potStart true
                (comparisonValue .discounted drawn.2.snapshot) learnedMeta.skillRate
                percept.reward learnedMeta.average.rate true).beginTemporal
                (modelOperations .discounted dim) features potStart true
                learnedMeta.skillRate).1).stepOption
              (modelOperations .discounted dim) startSlot _ _ percept.reward
              drawn.2.snapshot.values (some drawn.2) true (some closed.2)).1 :=
          (congrArg Prod.fst hSelBound).symm
        have hChActive :
            (agent.choose .learnThenAct percept).control.activeSlot = some startSlot := by
          rw [hChCtrl]
          exact (TemporalControl.option_episodes ..).2.1
        by_cases hSameSlot : startSlot = slot0
        · subst hSameSlot
          have hSp1Snd :
              (phase1SkillSplit .learnThenAct agent percept slot0).2 = (true, true) := by
            have hAct' : skillOfMeta (((closed.1.refreshFree none).1.planFree
                (planningBoundary .none) features).drawMeta features).2.action =
                some slot0 := hMetaAct
            have hBeq0 : (slot0 == slot0) = true := rfl
            rw [hSp1]
            unfold boundaryPhase1Split
            dsimp only
            rw [hAct']
            dsimp only
            rw [hBeq0]
            have hPot' : ((closed.1.refreshFree none).1.runtime.lifecycle.consumers.skills.get
                slot0).interest.potential features percept.frame.declared =
                some false := hPotRef
            have hFol' : ((closed.1.refreshFree none).1.runtime.lifecycle.consumers.skills.get
                slot0).following = some f0 := hRefFol'
            simp only [↓reduceIte]
            rw [hPot', hFol']
          have hP2 : phase2SkillFlags (postDeferredControl .learnThenAct agent percept) features
              percept.frame.declared slot0 = (false, false) := by
            rw [hMidEq]
            unfold phase2SkillFlags
            rw [hChActive]
            rfl
          simp [hSp1Fst, hSp1Snd, hP2]
        · have hBeqS : (startSlot == slot0) = false :=
            Bool.eq_false_iff.mpr fun h => hSameSlot (beq_iff_eq.mp h)
          have hNeVal : startSlot.val ≠ slot0.val := fun h => hSameSlot (Fin.ext h)
          have hSp1Snd :
              (phase1SkillSplit .learnThenAct agent percept slot0).2 = (false, false) := by
            have hAct' : skillOfMeta (((closed.1.refreshFree none).1.planFree
                (planningBoundary .none) features).drawMeta features).2.action =
                some startSlot := hMetaAct
            rw [hSp1]
            unfold boundaryPhase1Split
            dsimp only
            rw [hAct']
            simp [hBeqS]
          have hChSkill0 :
              (agent.choose .learnThenAct percept).control.runtime.lifecycle.consumers.skills.get
                slot0 = refSkill0 := by
            rw [hChCtrl, TemporalControl.stepOption_eq]
            simp only [TemporalControl.withPhase, TemporalControl.withSkill, vec_get_eq,
              Vector.getElem_set_ne startSlot.isLt slot0.isLt hNeVal, hLmSkills, refSkill0]
          have hP2 : phase2SkillFlags (postDeferredControl .learnThenAct agent percept) features
              percept.frame.declared slot0 = (true, true) := by
            rw [hMidEq]
            unfold phase2SkillFlags
            have hNe : ((agent.choose .learnThenAct percept).control.activeSlot != some slot0) =
                true := by
              rw [hChActive]
              simp [hSameSlot]
            have hC :
                (resumableProfile.usesHierarchy && resumableProfile.mode != .frozen &&
                  ((agent.choose .learnThenAct percept).control.activeSlot != some slot0)) =
                  true := by
              rw [hNe]; rfl
            simp only [hC, ↓reduceIte]
            rw [hChSkill0, hPotRef, hRefFol']
          simp [hSp1Fst, hSp1Snd, hP2]
  have hCounts : ∀ step,
      directCountInStep (executedStepEvents .learnThenAct agent percept) step
          (.skillPolicy slot0) step = 2 ∧
        directCountInStep (executedStepEvents .learnThenAct agent percept) step
          (.skillModel slot0) step = 2 := by
    intro step
    rw [directCountInStep_skillPolicy_eq .learnThenAct agent percept (by decide) rfl slot0 step,
      directCountInStep_skillModel_eq .learnThenAct agent percept (by decide) rfl slot0 step]
    exact hSum
  refine ⟨fun hOnce => ?_, hCounts⟩
  have hLe := onceOnly_directCountInStep_le_one hOnce 0 (.skillPolicy slot0) 0
  have hEq := (hCounts 0).1
  omega

theorem checkpoint_admitted_violates_onceOnly_for (cfg : Features.Config) (dim : Dimension) :
    let c : AgentConstruction :=
      ⟨resumableProfile, .discounted, .none, .learnThenAct, cfg, dim⟩
    let agent := checkpointCorruptedAgentFor cfg dim
    let bytes := Checkpoint.encode (Checkpoint.imagePayload c ⟨agent.image⟩)
    Checkpoint.loadCandidate c bytes = .ok ⟨agent.image⟩ ∧
      c.Reached agent ∧
      ¬ ExecutingUnlinked agent.control ∧
      (∀ (percept : Percept Grid.interface), percept.frame.achieved = true →
        let slot0 : Fin Acorn.FeatureConstants.skillCount := ⟨0, by decide⟩
        let events := executedStepEvents .learnThenAct agent percept
        ¬ OnceOnlyNoReplay events ∧
          ∀ step,
            directCountInStep events step (.skillPolicy slot0) step = 2 ∧
            directCountInStep events step (.skillModel slot0) step = 2) ∧
      (∀ (percepts : Nat → Percept Grid.interface), (percepts 0).frame.achieved = true →
        let slot0 : Fin Acorn.FeatureConstants.skillCount := ⟨0, by decide⟩
        let trace := fun step => executedStepEvents .learnThenAct
          (actOrderedTrajectory .learnThenAct agent percepts step) (percepts step)
        directCountUpTo trace 1 (.skillPolicy slot0) 0 = 2 ∧
          directCountUpTo trace 1 (.skillModel slot0) 0 = 2) := by
  intro c agent bytes
  have hSupp : c.profile.checkpointSupported = true := rfl
  obtain ⟨hAgPhase, hAgInt, hAgFol, hAgDemons⟩ := corruptedAgentFor_fields cfg dim
  have hStep : ∀ (percept : Percept Grid.interface), percept.frame.achieved = true →
      let slot0 : Fin Acorn.FeatureConstants.skillCount := ⟨0, by decide⟩
      let events := executedStepEvents .learnThenAct agent percept
      ¬ OnceOnlyNoReplay events ∧
        ∀ step,
          directCountInStep events step (.skillPolicy slot0) step = 2 ∧
          directCountInStep events step (.skillModel slot0) step = 2 :=
    fun percept hAchieved =>
      corrupted_state_violates_onceOnly cfg dim agent hAgPhase hAgInt hAgFol hAgDemons
        percept hAchieved
  refine ⟨candidate_roundtrip c ⟨agent.image⟩ hSupp, loader_reaches c agent hSupp, ?_, hStep, ?_⟩
  · intro unlinked
    have hAct : agent.control.activeSlot = some ⟨0, by decide⟩ := by
      unfold TemporalControl.activeSlot
      rw [hAgPhase]
      rfl
    have hSlot := unlinked.1 ⟨0, by decide⟩ hAct
    rw [hAgFol] at hSlot
    cases hSlot
  · intro percepts hAch0
    have hC0 := (hStep (percepts 0) hAch0).2 0
    simpa [directCountUpTo, actOrderedTrajectory] using hC0

theorem checkpoint_admitted_violates_onceOnly_counterexample (seed : UInt64) :
    let c := checkpointCounterexampleConstruction seed
    let agent := checkpointCorruptedAgent seed
    let bytes := Checkpoint.encode (Checkpoint.imagePayload c ⟨agent.image⟩)
    Checkpoint.loadCandidate c bytes = .ok ⟨agent.image⟩ ∧
      c.Reached agent ∧
      ¬ ExecutingUnlinked agent.control ∧
      (∀ (percept : Percept Grid.interface), percept.frame.achieved = true →
        let slot0 : Fin Acorn.FeatureConstants.skillCount := ⟨0, by decide⟩
        let events := executedStepEvents .learnThenAct agent percept
        ¬ OnceOnlyNoReplay events ∧
          ∀ step,
            directCountInStep events step (.skillPolicy slot0) step = 2 ∧
            directCountInStep events step (.skillModel slot0) step = 2) ∧
      (∀ (percepts : Nat → Percept Grid.interface), (percepts 0).frame.achieved = true →
        let slot0 : Fin Acorn.FeatureConstants.skillCount := ⟨0, by decide⟩
        let trace := fun step => executedStepEvents .learnThenAct
          (actOrderedTrajectory .learnThenAct agent percepts step) (percepts step)
        directCountUpTo trace 1 (.skillPolicy slot0) 0 = 2 ∧
          directCountUpTo trace 1 (.skillModel slot0) 0 = 2) :=
  checkpoint_admitted_violates_onceOnly_for (checkpointCounterexampleConstruction seed).config
    (checkpointCounterexampleConstruction seed).dimension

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
      Percept interface × Rat → Nat)
    (unlinked : ExecutingUnlinked state.control) :
    (executedConsumingSystem start observe reward available step order state
      cost).OnceOnlyOnRuns := by
  intro ins t s m takes
  have hUnl : ∀ t s m,
      (executedConsumingSystem start observe reward available step order state cost).Reaches
        ins t s m → ExecutingUnlinked m.control := by
    intro t' s' m' hReach
    induction hReach with
    | start => exact unlinked
    | next _ _ ih => exact executingUnlinked_actOrdered order _ _ ih
  exact executedStepEvents_onceOnlyNoReplay order m _ (hUnl t s m takes.1)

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
        (orderedAgent order state) (executedUpdates order) work resume) := by
  intro i ins t s m _ datum listed
  exact (onArrival_iff_toUpdate (executedStepEvents order m _)).mp
    (executedStepEvents_onArrival order m _) datum listed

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

theorem executedVisitsRung_plansEveryStep_of_noPlan (family : Kernel.WorldClass interface)
    (length horizon lapses : ℕ) (pay : Percept interface → ℚ)
    (met : (index : family.Index) → (family.world index).State → Bool)
    (counted : List family.Index) (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (work : Agent interface profile config criterion dimension planning →
      Percept interface × Rat → Nat)
    (resume : Agent interface profile config criterion dimension planning →
      Agent interface profile config criterion dimension planning)
    (noPlan : profile.mode = .frozen ∨ profile.usesHierarchy = false ∨ planning = .none) :
    ∀ i, OneStream.plansEveryStep.holds
      ((MissionVisits.visitsRung family length horizon lapses pay met counted
        (orderedAgent order state) (executedUpdates order) work resume).learner i) := by
  intro i ⟨ins, t, s, m, _, listed⟩
  have hPlan := (plan_mem_toUpdate_iff _).mp listed
  have hCond := (executedStepEvents_plan_iff order m _).mp hPlan
  rcases noPlan with hF | hH | hP
  · exact absurd hF hCond.1
  · rw [hH] at hCond; cases hCond.2.1
  · exact absurd (hP.symm.trans hCond.2.2.1) (by decide)

theorem executedVisitsRung_plansAtFreeBoundaries (family : Kernel.WorldClass interface)
    (length horizon lapses : ℕ) (pay : Percept interface → ℚ)
    (met : (index : family.Index) → (family.world index).State → Bool)
    (counted : List family.Index) (order : StepOrder)
    (state : Agent interface profile config criterion dimension planning)
    (work : Agent interface profile config criterion dimension planning →
      Percept interface × Rat → Nat)
    (resume : Agent interface profile config criterion dimension planning →
      Agent interface profile config criterion dimension planning) :
    ∀ i,
      let w := (MissionVisits.visitsRung family length horizon lapses pay met counted
        (orderedAgent order state) (executedUpdates order) work resume).learner i
      ∀ (ins : ℕ → w.Input) t s m,
        OneStream.Update.plan ∈ w.stepUpdates s m (ins t) ↔
          profile.mode ≠ .frozen ∧ profile.usesHierarchy = true ∧ planning = .expectation ∧
            (m.actOrdered order (w.given s m (ins t)).1).2.metaDecision.isSome = true := by
  intro i
  dsimp only
  intro ins t s m
  change OneStream.Update.plan ∈ (executedStepEvents order m _).map ConsumptionEvent.toUpdate ↔ _
  rw [plan_mem_toUpdate_iff]
  exact executedStepEvents_plan_iff order m _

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

theorem checkpoint_reload_restores_prior_state (construction : AgentConstruction)
    (prior later : construction.State) (bytes : List UInt8)
    (saved : Checkpoint.saveBytes construction prior = .ok bytes) :
    Checkpoint.load construction later bytes = .ok prior ∧
      Checkpoint.resume construction later bytes = .ok prior.beginSession ∧
      learners prior.beginSession.agent.control = learners prior.agent.control := by
  refine ⟨load_saved construction later prior bytes saved,
    resume_saved construction later prior bytes saved, ?_⟩
  rw [AgentConstruction.State.beginSession_agent]
  rfl

theorem attempt_reaches_consumption (construction : AgentConstruction)
    {wConfig : Host.WorldConfig} {goal : Host.Goal} {cap : UInt64}
    {attempt reached : Host.Attempt wConfig construction.State goal cap} {passes : ℕ}
    (run : Host.Attempt.Reaches construction.callbacks passes attempt reached)
    (unlinked : ExecutingUnlinked attempt.run.agent.agent.control) :
    ExecutingUnlinked reached.run.agent.agent.control ∧
      ∀ time, time < passes →
        ∃ (before : Host.Attempt wConfig construction.State goal cap)
          (input : Host.DecisionInput wConfig construction.State goal cap)
          (environment : Host.OwnedEnvironment wConfig construction.State goal cap),
          Host.Attempt.Reaches construction.callbacks time attempt before ∧
          before.sense = .ok (some input) ∧
          (input.selectOwned construction.callbacks).release = .accepted environment ∧
          ExecutingUnlinked before.run.agent.agent.control ∧
          StepCoupled construction.order before.run.agent.agent
            (Grid.percept construction.profile.taskMode input.observation
              before.run.carried.reward before.run.carried.events.done) := by
  induction run with
  | same att =>
    exact ⟨unlinked, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | pass rem att rch inp env unfinished sensed accepted rest ih =>
    have hBefore := CurrentHostLoop.sense_before sensed
    subst hBefore
    have hEnvSel := CurrentHostLoop.release_accepted accepted
    have hNextUnlinked :
        ExecutingUnlinked (env.record construction.callbacks).run.agent.agent.control := by
      cases env with
      | mk selected next result stepped =>
        dsimp only at hEnvSel
        subst hEnvSel
        change ExecutingUnlinked (construction.callbacks.recordEnvironment
          (inp.selectOwned construction.callbacks).agent _ _).agent.control
        rw [AgentConstruction.callbacks_recordEnvironment]
        change ExecutingUnlinked (inp.selectOwned construction.callbacks).agent.agent.control
        rw [CurrentHostLoop.selectOwned_agent,
          (host_step_eq_actOrdered construction inp.before.run.agent inp.observation
            inp.before.run.carried).2]
        exact executingUnlinked_actOrdered construction.order _ _ unlinked
    obtain ⟨hEndUnlinked, hRestSteps⟩ := ih hNextUnlinked
    refine ⟨hEndUnlinked, fun time hLt => ?_⟩
    cases time with
    | zero =>
      exact ⟨inp.before, inp, env, .same inp.before, sensed, accepted, unlinked,
        actOrdered_step_coupled construction.order inp.before.run.agent.agent _ unlinked⟩
    | succ k =>
      obtain ⟨bef, inp', env', hReach, hS', hAcc', hUnl', hCoup'⟩ :=
        hRestSteps k (Nat.lt_of_succ_lt_succ hLt)
      exact ⟨bef, inp', env',
        .pass k inp.before bef inp env unfinished sensed accepted hReach,
        hS', hAcc', hUnl', hCoup'⟩

theorem campaignStep_consumption (construction : AgentConstruction) {wConfig : Host.WorldConfig}
    (curriculum : Host.Curriculum) {plan : Host.CampaignPlan curriculum.size}
    (observer : Host.StreamObserver (AgentObservation construction.config construction.dimension))
    (readStop : BaseIO Bool)
    (progress next : Host.CampaignProgress wConfig construction.State plan)
    (world after : Void IO.RealWorld)
    (returned : Host.campaignStep curriculum construction.callbacks observer readStop progress
      world = .ok (.inl next) after)
    (unlinked : ExecutingUnlinked progress.run.agent.agent.control) :
    ExecutingUnlinked next.run.agent.agent.control ∧
      ∃ (cursor : Host.CampaignCursor plan) (bound : cursor.goal.val < curriculum.size)
        (passes : ℕ)
        (reached : Host.Attempt wConfig construction.State (curriculum[cursor.goal.val]'bound).1
          plan.stepCap),
        let started := Host.Attempt.start progress.run (curriculum[cursor.goal.val]'bound).1
          plan.stepCap
        let start : Option (CurrentGridWorld.Live wConfig) :=
          some ⟨started.run.world, started.run.carried⟩
        let kernelAgent := orderedAgent construction.order started.run.agent.agent
        let kernelWorld := CurrentGridWorld.gridWorld wConfig construction.profile.taskMode
        Host.Attempt.Reaches construction.callbacks passes started reached ∧
        (∀ time, time < passes →
          ∃ (before : Host.Attempt wConfig construction.State
              (curriculum[cursor.goal.val]'bound).1 plan.stepCap)
            (input : Host.DecisionInput wConfig construction.State
              (curriculum[cursor.goal.val]'bound).1 plan.stepCap)
            (environment : Host.OwnedEnvironment wConfig construction.State
              (curriculum[cursor.goal.val]'bound).1 plan.stepCap),
            Host.Attempt.Reaches construction.callbacks time started before ∧
            before.sense = .ok (some input) ∧
            (input.selectOwned construction.callbacks).release = .accepted environment ∧
            ExecutingUnlinked before.run.agent.agent.control ∧
            StepCoupled construction.order before.run.agent.agent
              (Grid.percept construction.profile.taskMode input.observation
                before.run.carried.reward before.run.carried.events.done)) ∧
        (∀ site experience,
          directCountUpTo
            (fun step => executedStepEvents construction.order
              (Kernel.memoryAt kernelWorld kernelAgent start step)
              (Kernel.perceptAt kernelWorld kernelAgent start step))
            passes site experience ≤ 1) := by
  obtain ⟨cursor, bound, passes, reached, _, _, run, _, hNextRun, _, _, _⟩ :=
    CurrentHostLoop.campaignStep_closed_loop construction curriculum observer readStop progress
      next world after returned
  have hStartUnlinked : ExecutingUnlinked
      (Host.Attempt.start progress.run (curriculum[cursor.goal.val]'bound).1
        plan.stepCap).run.agent.agent.control := unlinked
  obtain ⟨hEndUnl, hSteps⟩ := attempt_reaches_consumption construction run hStartUnlinked
  have hNextUnl : ExecutingUnlinked next.run.agent.agent.control := by
    rw [hNextRun]
    exact (executingUnlinked_host_nonstep construction reached.run.agent _ .zero _ _ _
      hEndUnl).2.1
  exact ⟨hNextUnl, cursor, bound, passes, reached, run, hSteps, fun site experience =>
    onceOnly_global_le_one _
      (fun step => executedStepEvents_onceOnlyNoReplay construction.order _ _
        (executingUnlinked_kernelMemoryAt _ construction.order _ _ hStartUnlinked step))
      passes site experience⟩

inductive ColdReachedConsumption (construction : AgentConstruction) :
    Agent Grid.interface construction.profile construction.config construction.criterion
      construction.dimension construction.planning → Prop where
  | initial :
      ColdReachedConsumption construction (Agent.initial _ _ _ _ _ _)
  | step {agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning}
      (before : ColdReachedConsumption construction agent)
      (observation : Host.Observation) (result : Host.RawStepResult)
      (coupled : StepCoupled construction.order agent
        (Grid.percept construction.profile.taskMode observation result.reward
          result.events.done)) :
      ColdReachedConsumption construction
        (agent.actOrdered construction.order
          (Grid.percept construction.profile.taskMode observation result.reward
            result.events.done)).1
  | maintenance {agent next : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning}
      (before : ColdReachedConsumption construction agent)
      (preserved : learners next.control = learners agent.control) :
      ColdReachedConsumption construction next
  | cleared {agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning}
      (before : ColdReachedConsumption construction agent) :
      ColdReachedConsumption construction agent.clear

theorem coldReached_consumption_sound (construction : AgentConstruction) :
    ∀ {agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning},
      ColdReached construction agent → ColdReachedConsumption construction agent := by
  intro agent reached
  induction reached with
  | initial => exact .initial
  | @step prev hPrev observation result ih =>
    exact .step ih observation result
      (actOrdered_step_coupled construction.order prev _
        (coldReached_executingUnlinked construction hPrev))
  | environment _ _ _ ih => exact .maintenance ih rfl
  | attempt _ _ _ _ _ ih => exact .maintenance ih rfl
  | censored _ ih => exact .maintenance ih rfl
  | session _ ih => exact .maintenance ih rfl
  | cleared _ ih => exact .cleared ih
  | @roundtrip state receiver bytes _ saved loaded restored ih =>
    have same := load_saved construction receiver state bytes saved
    rw [same] at restored
    cases Except.ok.inj restored
    exact ih

structure ExecutedOnceOnlyContract (construction : AgentConstruction) : Prop where
  stepCoupled :
    ∀ (agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning)
      (percept : Percept Grid.interface),
      ExecutingUnlinked agent.control →
      StepCoupled construction.order agent percept
  coldReachedUnlinked :
    ∀ (agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning),
      ColdReached construction agent → ExecutingUnlinked agent.control
  perStep :
    ∀ (agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning)
      (percept : Percept Grid.interface),
      ExecutingUnlinked agent.control →
      OnceOnlyNoReplay (executedStepEvents construction.order agent percept) ∧
        ConsumptionEvent.reset ∉ executedStepEvents construction.order agent percept ∧
        (executedStepEvents construction.order agent percept).length ≤
          executedEventBound Grid.interface.layout.length
  globalStream :
    ∀ (start : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning)
      (percepts : Nat → Percept Grid.interface),
      ExecutingUnlinked start.control →
      ∀ (horizon : Nat) (site : ExecutedSite Grid.interface.layout.length) (experience : Nat),
        directCountUpTo
          (fun step => executedStepEvents construction.order
            (actOrderedTrajectory construction.order start percepts step) (percepts step))
          horizon site experience ≤ 1
  unifiedOneStream :
    ∀ (agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning)
      (percept : Percept Grid.interface) (pay : Rat) (datum : OneStream.Datum),
      OneStream.Update.learn datum ∈ executedUpdates construction.order agent (percept, pay) →
        datum = .stream 0
  freeBoundaryPlanning :
    ∀ (agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning)
      (percept : Percept Grid.interface) (pay : Rat),
      (OneStream.Update.plan ∈ executedUpdates construction.order agent (percept, pay) ↔
        construction.profile.mode ≠ .frozen ∧ construction.profile.usesHierarchy = true ∧
          construction.planning = .expectation ∧
          (agent.actOrdered construction.order percept).2.metaDecision.isSome = true) ∧
      (executedPlanEvents construction.order agent percept).length =
        if construction.profile.mode != .frozen && construction.profile.usesHierarchy &&
            construction.planning == .expectation &&
            (agent.actOrdered construction.order percept).2.metaDecision.isSome then
          planningFrames * planningSlots.length
        else 0
  noPlanMeetsPlansEveryStep :
    construction.profile.mode = .frozen ∨ construction.profile.usesHierarchy = false ∨
        construction.planning = .none →
      ∀ (agent : Agent Grid.interface construction.profile construction.config
          construction.criterion construction.dimension construction.planning)
        (percept : Percept Grid.interface) (pay : Rat),
        OneStream.Update.plan ∉ executedUpdates construction.order agent (percept, pay)
  planningPurity :
    ∀ (state : TemporalControl Grid.interface construction.profile construction.config
        construction.criterion construction.dimension)
      (features : SwiftTd.ActiveSet construction.dimension),
      let planned := state.planFree (planningBoundary construction.planning) features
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
        learners state.beginSession.agent.control = learners state.agent.control ∧
        state.agent.input .clear =
          (Agent.initial Grid.interface construction.profile construction.config
            construction.criterion construction.dimension construction.planning, false)
  hostLoopCovered :
    ∀ {wConfig : Host.WorldConfig} {goal : Host.Goal} {cap : UInt64}
      {attempt reached : Host.Attempt wConfig construction.State goal cap} {passes : ℕ},
      Host.Attempt.Reaches construction.callbacks passes attempt reached →
      ExecutingUnlinked attempt.run.agent.agent.control →
      ExecutingUnlinked reached.run.agent.agent.control ∧
        ∀ time, time < passes →
          ∃ (before : Host.Attempt wConfig construction.State goal cap)
            (input : Host.DecisionInput wConfig construction.State goal cap)
            (environment : Host.OwnedEnvironment wConfig construction.State goal cap),
            Host.Attempt.Reaches construction.callbacks time attempt before ∧
            before.sense = .ok (some input) ∧
            (input.selectOwned construction.callbacks).release = .accepted environment ∧
            ExecutingUnlinked before.run.agent.agent.control ∧
            StepCoupled construction.order before.run.agent.agent
              (Grid.percept construction.profile.taskMode input.observation
                before.run.carried.reward before.run.carried.events.done)
  checkpointPreserves :
    ∀ (receiver state : construction.State) (bytes : List UInt8),
      Checkpoint.saveBytes construction state = .ok bytes →
      Checkpoint.load construction receiver bytes = .ok state ∧
        ∃ resumed, Checkpoint.resume construction receiver bytes = .ok resumed ∧
          learners resumed.agent.control = learners state.agent.control
  coldReachedCovered :
    ∀ (agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning),
      ColdReached construction agent → ColdReachedConsumption construction agent

theorem executed_onceOnly_contract (construction : AgentConstruction) :
    ExecutedOnceOnlyContract construction where
  stepCoupled := fun agent percept unlinked =>
    actOrdered_step_coupled construction.order agent percept unlinked
  coldReachedUnlinked := fun _ reached =>
    coldReached_executingUnlinked construction reached
  perStep := fun agent percept unlinked =>
    ⟨executedStepEvents_onceOnlyNoReplay construction.order agent percept unlinked,
     executedStepEvents_no_reset construction.order agent percept,
     executedStepEvents_length_le construction.order agent percept unlinked⟩
  globalStream := fun start percepts unlinked horizon site experience =>
    onceOnly_global_le_one
      (fun step => executedStepEvents construction.order
        (actOrderedTrajectory construction.order start percepts step) (percepts step))
      (fun step => executedStepEvents_onceOnlyNoReplay construction.order
        (actOrderedTrajectory construction.order start percepts step) (percepts step)
        (executingUnlinked_actOrderedTrajectory construction.order start percepts unlinked step))
      horizon site experience
  unifiedOneStream := fun agent percept _ datum listed =>
    (onArrival_iff_toUpdate (executedStepEvents construction.order agent percept)).mp
      (executedStepEvents_onArrival construction.order agent percept) datum listed
  freeBoundaryPlanning := fun agent percept _ =>
    ⟨by
      unfold executedUpdates
      rw [plan_mem_toUpdate_iff, executedStepEvents_plan_iff],
     executedPlanEvents_length_eq construction.order agent percept⟩
  noPlanMeetsPlansEveryStep := fun noPlan agent percept _ listed => by
    unfold executedUpdates at listed
    have hCond := (executedStepEvents_plan_iff construction.order agent percept).mp
      ((plan_mem_toUpdate_iff _).mp listed)
    rcases noPlan with hF | hH | hP
    · exact absurd hF hCond.1
    · rw [hH] at hCond; cases hCond.2.1
    · exact absurd (hP.symm.trans hCond.2.2.1) (by decide)
  planningPurity := fun state features =>
    planFree_preserves_non_planning_state state construction.planning features
  hostNonStepPreserves := fun state family reward cycle steps achieved =>
    let h := host_nonstep_preserves_learners construction state family reward cycle steps achieved
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, (agentInput_clear_resets_to_initial state.agent).1⟩
  hostLoopCovered := fun run unlinked =>
    attempt_reaches_consumption construction run unlinked
  checkpointPreserves := fun receiver state bytes saved =>
    checkpoint_load_resume_preserves_learners construction receiver state bytes saved
  coldReachedCovered := fun _ reached =>
    coldReached_consumption_sound construction reached

structure Obligation7Target (construction : AgentConstruction)
    (Admitted : Agent Grid.interface construction.profile construction.config
      construction.criterion construction.dimension construction.planning → Prop) : Prop where
  admittedUnlinked :
    ∀ agent, Admitted agent → ExecutingUnlinked agent.control
  stepPreservesAdmitted :
    ∀ agent (observation : Host.Observation) (result : Host.RawStepResult),
      Admitted agent →
      Admitted (agent.actOrdered construction.order
        (Grid.percept construction.profile.taskMode observation result.reward
          result.events.done)).1
  stepPreservesUnlinked :
    ∀ agent percept, Admitted agent →
      ExecutingUnlinked (agent.actOrdered construction.order percept).1.control
  stepCoupled :
    ∀ agent percept, Admitted agent →
      StepCoupled construction.order agent percept
  globalOnceOnly :
    ∀ (start : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning)
      (percepts : Nat → Percept Grid.interface),
      Admitted start →
      ∀ (horizon : Nat) (site : ExecutedSite Grid.interface.layout.length) (experience : Nat),
        directCountUpTo
          (fun step => executedStepEvents construction.order
            (actOrderedTrajectory construction.order start percepts step) (percepts step))
          horizon site experience ≤ 1
  learnsOnArrival :
    ∀ (agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning)
      (percept : Percept Grid.interface) (pay : Rat) (datum : OneStream.Datum),
      OneStream.Update.learn datum ∈ executedUpdates construction.order agent (percept, pay) →
        datum = .stream 0
  neverResets :
    ∀ (agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning)
      (percept : Percept Grid.interface) (pay : Rat),
      OneStream.Update.reset ∉ executedUpdates construction.order agent (percept, pay)
  workBounded :
    ∀ (agent : Agent Grid.interface construction.profile construction.config
        construction.criterion construction.dimension construction.planning)
      (percept : Percept Grid.interface) (pay : Rat),
      Admitted agent →
      (executedUpdates construction.order agent (percept, pay)).length ≤
        executedEventBound Grid.interface.layout.length

theorem obligation7_coldReached (construction : AgentConstruction) :
    Obligation7Target construction (ColdReached construction) where
  admittedUnlinked := fun _ reached => coldReached_executingUnlinked construction reached
  stepPreservesAdmitted := fun _ observation result reached =>
    ColdReached.step reached observation result
  stepPreservesUnlinked := fun agent percept reached =>
    executingUnlinked_actOrdered construction.order agent percept
      (coldReached_executingUnlinked construction reached)
  stepCoupled := fun agent percept reached =>
    actOrdered_step_coupled construction.order agent percept
      (coldReached_executingUnlinked construction reached)
  globalOnceOnly := fun start percepts hStart horizon site experience =>
    (executed_onceOnly_contract construction).globalStream start percepts
      (coldReached_executingUnlinked construction hStart) horizon site experience
  learnsOnArrival := (executed_onceOnly_contract construction).unifiedOneStream
  neverResets := fun agent percept _ =>
    (reset_not_mem_toUpdate_iff _).mpr
      (executedStepEvents_no_reset construction.order agent percept)
  workBounded := fun agent percept _ hAdmitted => by
    unfold executedUpdates
    rw [List.length_map]
    exact executedStepEvents_length_le construction.order agent percept
      (coldReached_executingUnlinked construction hAdmitted)

theorem obligation7_host_trajectory (construction : AgentConstruction)
    {Admitted : Agent Grid.interface construction.profile construction.config
      construction.criterion construction.dimension construction.planning → Prop}
    (target : Obligation7Target construction Admitted)
    (start : Agent Grid.interface construction.profile construction.config
      construction.criterion construction.dimension construction.planning)
    (hStart : Admitted start) (inputs : Nat → Host.Observation × Host.RawStepResult) :
    let percepts := fun step => Grid.percept construction.profile.taskMode (inputs step).1
      (inputs step).2.reward (inputs step).2.events.done
    let traj := actOrderedTrajectory construction.order start percepts
    (∀ step, Admitted (traj step)) ∧
      (∀ step, ExecutingUnlinked (traj step).control) ∧
      (∀ step, StepCoupled construction.order (traj step) (percepts step)) ∧
      (∀ horizon site experience,
        directCountUpTo
          (fun step => executedStepEvents construction.order (traj step) (percepts step))
          horizon site experience ≤ 1) := by
  intro percepts traj
  have hAdm : ∀ step, Admitted (traj step) := by
    intro step
    induction step with
    | zero => exact hStart
    | succ k ih => exact target.stepPreservesAdmitted _ (inputs k).1 (inputs k).2 ih
  exact ⟨hAdm, fun step => target.admittedUnlinked _ (hAdm step),
    fun step => target.stepCoupled _ (percepts step) (hAdm step),
    fun horizon site experience => target.globalOnceOnly start percepts hStart horizon site
      experience⟩

theorem obligation7_not_reached_before_446_for (cfg : Features.Config) (dim : Dimension) :
    let c : AgentConstruction :=
      ⟨resumableProfile, .discounted, .none, .learnThenAct, cfg, dim⟩
    ¬ Obligation7Target c c.Reached := by
  intro c hTarget
  have hCx := checkpoint_admitted_violates_onceOnly_for cfg dim
  exact hCx.2.2.1 (hTarget.admittedUnlinked _ hCx.2.1)

theorem obligation7_not_reached_before_446 (seed : UInt64) :
    ¬ Obligation7Target (checkpointCounterexampleConstruction seed)
      (checkpointCounterexampleConstruction seed).Reached :=
  obligation7_not_reached_before_446_for (checkpointCounterexampleConstruction seed).config
    (checkpointCounterexampleConstruction seed).dimension

end ExecutedContract

end AcornVerif.ExperienceConsumption
