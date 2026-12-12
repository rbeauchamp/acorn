module

public import AcornContracts.Wire.Session
public import AcornContractsVerif.PolyKernel

@[expose] public section

namespace AcornVerif.OnceOnly

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire AcornVerif.PolyKernel

def wireOpsToPolyAgent {w : WireInterface} {AgentState : Type}
    (ops : WireAgentOps w AgentState) (seed : UInt64)
    (hLegal : ∀ m p, PolyAction.Legal p.available (ops.step m p).1) :
    PolyAgent w.iface where
  Memory := AgentState
  initial := ops.init seed
  act := ops.step
  legal := hLegal

def wireFactoryToPolyAgent {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64)
    (hLegal : ∀ m p, PolyAction.Legal p.available (factory.step w m p).1) :
    PolyAgent w.iface :=
  wireOpsToPolyAgent (factory.opsFor w) seed hLegal

theorem wireFactoryToPolyAgent_initial {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64)
    (hLegal : ∀ m p, PolyAction.Legal p.available (factory.step w m p).1) :
    (wireFactoryToPolyAgent factory w seed hLegal).initial = factory.init w seed := rfl

theorem wireFactoryToPolyAgent_act {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64)
    (hLegal : ∀ m p, PolyAction.Legal p.available (factory.step w m p).1)
    (m : AgentState w) (p : PolyPercept w.iface) :
    (wireFactoryToPolyAgent factory w seed hLegal).act m p = factory.step w m p := rfl

theorem session_step_matches_wireFactoryToPolyAgent {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64)
    (hLegal : ∀ m p, PolyAction.Legal p.available (factory.step w m p).1)
    (m : AgentState w) (n : Nat) (sp : StepPercept w.iface) (hIdx : sp.stepIndex.toNat = n) :
    let out := (wireFactoryToPolyAgent factory w seed hLegal).act m sp.percept
    Session.step (factory.opsFor w) (.active m n) (.stepPercept sp) =
      .ok (.stepAction ⟨sp.stepIndex, out.1⟩, .active out.2 (n + 1)) := by
  have hLeg := hLegal m sp.percept
  unfold Session.step PolyWireFactory.opsFor wireFactoryToPolyAgent wireOpsToPolyAgent
  dsimp only
  simp only [hIdx, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  unfold PolyAction.Legal at hLeg
  rw [ite_eq_left hLeg]
  rfl

def polyRecollect {iface : PolyInterface} (agent : PolyAgent iface) :
    List (PolyPercept iface) → agent.Memory
  | [] => agent.initial
  | percept :: earlier => (agent.act (polyRecollect agent earlier) percept).2

def polyHistorian {iface : PolyInterface} (agent : PolyAgent iface) : PolyAgent iface where
  Memory := List (PolyPercept iface)
  initial := []
  act record percept := ((agent.act (polyRecollect agent record) percept).1, percept :: record)
  legal record percept := agent.legal (polyRecollect agent record) percept

theorem polyHistorian_driven {iface : PolyInterface} (agent : PolyAgent iface)
    (percepts : Nat → PolyPercept iface) (time : Nat) :
    polyRecollect agent (driven (polyHistorian agent) percepts time) =
      driven agent percepts time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    change (agent.act (polyRecollect agent (driven (polyHistorian agent) percepts time))
      (percepts time)).2 = (agent.act (driven agent percepts time) (percepts time)).2
    rw [ih]

theorem polyHistorian_keeps {iface : PolyInterface} (agent : PolyAgent iface)
    (percepts : Nat → PolyPercept iface) (time : Nat) :
    driven (polyHistorian agent) percepts time = ((List.range time).map percepts).reverse := by
  induction time with
  | zero => rfl
  | succ time ih =>
    change percepts time :: driven (polyHistorian agent) percepts time = _
    rw [ih, List.range_succ, List.map_append, List.reverse_append]
    rfl

theorem polyHistorian_response {iface : PolyInterface} (agent : PolyAgent iface)
    (percepts : Nat → PolyPercept iface) (time : Nat) :
    response (polyHistorian agent) percepts time = response agent percepts time := by
  change (agent.act (polyRecollect agent (driven (polyHistorian agent) percepts time))
    (percepts time)).1 = (agent.act (driven agent percepts time) (percepts time)).1
  rw [polyHistorian_driven]

theorem polyHistorian_stateAt_and_actionAt {iface : PolyInterface} (agent : PolyAgent iface)
    (world : PolyWorld iface) (start : world.State) (time : Nat) :
    stateAt world (polyHistorian agent) start time = stateAt world agent start time ∧
      actionAt world (polyHistorian agent) start time = actionAt world agent start time := by
  have hMem : ∀ t, polyRecollect agent (memoryAt world (polyHistorian agent) start t) =
      memoryAt world agent start t ∧
      stateAt world (polyHistorian agent) start t = stateAt world agent start t := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
      obtain ⟨hRec, hSt⟩ := ih
      have hPer : perceptAt world (polyHistorian agent) start t = perceptAt world agent start t :=
        congrArg world.percept hSt
      constructor
      · change (agent.act (polyRecollect agent (memoryAt world (polyHistorian agent) start t))
            (perceptAt world (polyHistorian agent) start t)).2 =
          (agent.act (memoryAt world agent start t) (perceptAt world agent start t)).2
        rw [hRec, hPer]
      · change world.step (stateAt world (polyHistorian agent) start t)
            (agent.act (polyRecollect agent (memoryAt world (polyHistorian agent) start t))
              (perceptAt world (polyHistorian agent) start t)).1 =
          world.step (stateAt world agent start t)
            (agent.act (memoryAt world agent start t) (perceptAt world agent start t)).1
        rw [hSt, hRec, hPer]
  obtain ⟨hRec, hSt⟩ := hMem time
  refine ⟨hSt, ?_⟩
  have hPer : perceptAt world (polyHistorian agent) start time = perceptAt world agent start time :=
    congrArg world.percept hSt
  change (agent.act (polyRecollect agent (memoryAt world (polyHistorian agent) start time))
      (perceptAt world (polyHistorian agent) start time)).1 =
    (agent.act (memoryAt world agent start time) (perceptAt world agent start time)).1
  rw [hRec, hPer]

theorem polyHistorian_actions {iface : PolyInterface} (agent : PolyAgent iface)
    (world : PolyWorld iface) (start : world.State) (time : Nat) :
    actionAt world (polyHistorian agent) start time = actionAt world agent start time :=
  (polyHistorian_stateAt_and_actionAt agent world start time).2

theorem polyHistorian_length {iface : PolyInterface} (agent : PolyAgent iface)
    (world : PolyWorld iface) (start : world.State) (time : Nat) :
    (memoryAt world (polyHistorian agent) start time).length = time := by
  induction time with
  | zero => rfl
  | succ time ih => exact congrArg Nat.succ ih

private theorem max_measure_on_list {α : Type} (measure : α → Nat) (held : List α) :
    ∃ top, ∀ item ∈ held, measure item ≤ top := by
  induction held with
  | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | cons head rest ih =>
    obtain ⟨top, below⟩ := ih
    refine ⟨max (measure head) top, fun item hMem => ?_⟩
    rcases List.mem_cons.mp hMem with rfl | hTail
    · exact Nat.le_max_left _ _
    · exact (below item hTail).trans (Nat.le_max_right _ _)

theorem polyHistorian_unbounded {iface : PolyInterface} (agent : PolyAgent iface)
    (world : PolyWorld iface) (start : world.State) :
    ¬ ∃ held : List (polyHistorian agent).Memory,
        ∀ time, memoryAt world (polyHistorian agent) start time ∈ held := by
  rintro ⟨held, hAll⟩
  obtain ⟨top, hTop⟩ := max_measure_on_list List.length held
  have hShort := hTop _ (hAll (top + 1))
  rw [polyHistorian_length] at hShort
  exact Nat.lt_irrefl _ hShort

inductive StreamDataSource where
  | arriving
  | stored (lag : Nat)
  | external
  deriving DecidableEq, Repr

inductive MemoryRole where
  | learnedParameters
  | learnedModel
  | creditAssignment
  | pendingTransition
  | designedState
  | searchControlQuery
  | accounting
  deriving DecidableEq, Repr

inductive QueryOrigin where
  | currentState
  | searchControlState
  deriving DecidableEq, Repr

inductive ConsumptionEvent (Site : Type) where
  | direct (site : Site) (source : StreamDataSource)
  | creditTrace (site : Site)
  | modelPlan (site : Site) (origin : QueryOrigin)
  | stateMaintenance (role : MemoryRole)
  | unitTurnover (site : Site)
  | reset
  deriving DecidableEq, Repr

def ConsumptionEvent.directSite? {Site : Type} : ConsumptionEvent Site → Option Site
  | .direct site _ => some site
  | _ => none

def directSites {Site : Type} (events : List (ConsumptionEvent Site)) : List Site :=
  events.filterMap ConsumptionEvent.directSite?

def OnArrival {Site : Type} (events : List (ConsumptionEvent Site)) : Prop :=
  ∀ site source, ConsumptionEvent.direct site source ∈ events → source = .arriving

def OncePerSitePerStep {Site : Type} (events : List (ConsumptionEvent Site)) : Prop :=
  (directSites events).Nodup

def NoAgentReset {Site : Type} (events : List (ConsumptionEvent Site)) : Prop :=
  ConsumptionEvent.reset ∉ events

def OnceOnlyEvents {Site : Type} (events : List (ConsumptionEvent Site)) : Prop :=
  OnArrival events ∧ OncePerSitePerStep events

def ConsumesAt {Site : Type} (step : Nat) (site : Site) (experience : Nat) :
    ConsumptionEvent Site → Prop
  | .direct s .arriving => s = site ∧ experience = step
  | .direct s (.stored lag) => s = site ∧ experience + lag + 1 = step
  | _ => False

def consumesAtBool {Site : Type} [DecidableEq Site] (step : Nat) (site : Site)
    (experience : Nat) : ConsumptionEvent Site → Bool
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
    cases source with
    | arriving => exact decide_eq_true_iff
    | stored lag => exact decide_eq_true_iff
    | external => exact ⟨(fun h => by cases h), False.elim⟩
  | creditTrace _ => exact ⟨(fun h => by cases h), False.elim⟩
  | modelPlan _ _ => exact ⟨(fun h => by cases h), False.elim⟩
  | stateMaintenance _ => exact ⟨(fun h => by cases h), False.elim⟩
  | unitTurnover _ => exact ⟨(fun h => by cases h), False.elim⟩
  | reset => exact ⟨(fun h => by cases h), False.elim⟩

theorem consumesAt_stored_lt {Site : Type} {step experience lag : Nat} {site s : Site}
    (consumed : ConsumesAt step site experience (.direct s (.stored lag))) :
    experience < step :=
  consumed.2 ▸ Nat.lt_add_of_pos_right (Nat.succ_pos lag)

theorem onceOnlyEvents_no_stored_or_external {Site : Type} {events : List (ConsumptionEvent Site)}
    (valid : OnceOnlyEvents events) :
    (∀ s lag, ConsumptionEvent.direct s (.stored lag) ∉ events) ∧
      (∀ s, ConsumptionEvent.direct s .external ∉ events) := by
  refine ⟨fun s lag held => ?_, fun s held => ?_⟩
  · cases valid.1 s (.stored lag) held
  · cases valid.1 s .external held

theorem stored_refutes_onceOnlyEvents {Site : Type} {events : List (ConsumptionEvent Site)}
    {s : Site} {lag : Nat} (held : ConsumptionEvent.direct s (.stored lag) ∈ events) :
    ¬ OnceOnlyEvents events := fun valid =>
  (onceOnlyEvents_no_stored_or_external valid).1 s lag held

theorem external_refutes_onceOnlyEvents {Site : Type} {events : List (ConsumptionEvent Site)}
    {s : Site} (held : ConsumptionEvent.direct s .external ∈ events) :
    ¬ OnceOnlyEvents events := fun valid =>
  (onceOnlyEvents_no_stored_or_external valid).2 s held

theorem duplicate_direct_refutes_onceOnlyEvents {Site : Type} (s : Site)
    (src₁ src₂ : StreamDataSource) (rest : List (ConsumptionEvent Site)) :
    ¬ OnceOnlyEvents (.direct s src₁ :: .direct s src₂ :: rest) := by
  intro valid
  have hNodup : (s :: s :: directSites rest).Nodup := valid.2
  rw [List.nodup_cons] at hNodup
  exact hNodup.1 (List.mem_cons_self ..)

theorem reset_refutes_noAgentReset {Site : Type} {events : List (ConsumptionEvent Site)}
    (held : ConsumptionEvent.reset ∈ events) :
    ¬ NoAgentReset events := fun hNo => hNo held

private theorem list_filter_eq_nil_of_all_false {α : Type} (p : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, p x = false) → xs.filter p = []
  | [], _ => rfl
  | x :: rest, h => by
    have hx : p x = false := h x (List.mem_cons_self ..)
    simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte]
    exact list_filter_eq_nil_of_all_false p rest
      (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem mem_directSites_of_mem {Site : Type} {events : List (ConsumptionEvent Site)}
    {s : Site} {src : StreamDataSource} (h : ConsumptionEvent.direct s src ∈ events) :
    s ∈ directSites events :=
  List.mem_filterMap.mpr ⟨.direct s src, h, rfl⟩

theorem onceOnlyEvents_directCountInStep_eq_zero_of_ne {Site : Type} [DecidableEq Site]
    {events : List (ConsumptionEvent Site)} (valid : OnceOnlyEvents events)
    (step : Nat) (site : Site) {experience : Nat} (hne : experience ≠ step) :
    directCountInStep events step site experience = 0 := by
  unfold directCountInStep
  have hNil : events.filter (consumesAtBool step site experience) = [] := by
    apply list_filter_eq_nil_of_all_false
    intro ev hMem
    cases ev with
    | direct s src =>
      have hArr := valid.1 s src hMem
      subst hArr
      exact decide_eq_false fun hc => hne hc.2
    | creditTrace _ => rfl
    | modelPlan _ _ => rfl
    | stateMaintenance _ => rfl
    | unitTurnover _ => rfl
    | reset => rfl
  rw [hNil]
  rfl

private theorem directCountInStep_self_le_one {Site : Type} [DecidableEq Site] (step : Nat)
    (site : Site) :
    ∀ events : List (ConsumptionEvent Site), OnceOnlyEvents events →
      directCountInStep events step site step ≤ 1
  | [], _ => Nat.zero_le 1
  | ev :: rest, valid => by
    have hRestArr : OnArrival rest := fun s src h => valid.1 s src (List.mem_cons_of_mem _ h)
    cases ev with
    | direct s src =>
      have hArr : src = .arriving := valid.1 s src (List.mem_cons_self ..)
      subst hArr
      have hNodup : (s :: directSites rest).Nodup := valid.2
      rw [List.nodup_cons] at hNodup
      by_cases hs : s = site
      · subst hs
        have hHead : consumesAtBool step s step (.direct s .arriving) = true :=
          decide_eq_true ⟨rfl, rfl⟩
        have hTailNil : rest.filter (consumesAtBool step s step) = [] := by
          apply list_filter_eq_nil_of_all_false
          intro ev' hMem'
          cases ev' with
          | direct s' src' =>
            have hArr' := hRestArr s' src' hMem'
            subst hArr'
            exact decide_eq_false fun hc =>
              hNodup.1 (hc.1 ▸ mem_directSites_of_mem hMem')
          | creditTrace _ => rfl
          | modelPlan _ _ => rfl
          | stateMaintenance _ => rfl
          | unitTurnover _ => rfl
          | reset => rfl
        unfold directCountInStep
        simp only [List.filter_cons, hHead, ↓reduceIte, hTailNil, List.length_singleton]
        exact Nat.le_refl 1
      · have hHead : consumesAtBool step site step (.direct s .arriving) = false :=
          decide_eq_false fun hc => hs hc.1
        unfold directCountInStep
        simp only [List.filter_cons, hHead, Bool.false_eq_true, ↓reduceIte]
        exact directCountInStep_self_le_one step site rest ⟨hRestArr, hNodup.2⟩
    | creditTrace _ =>
      exact directCountInStep_self_le_one step site rest ⟨hRestArr, valid.2⟩
    | modelPlan _ _ =>
      exact directCountInStep_self_le_one step site rest ⟨hRestArr, valid.2⟩
    | stateMaintenance _ =>
      exact directCountInStep_self_le_one step site rest ⟨hRestArr, valid.2⟩
    | unitTurnover _ =>
      exact directCountInStep_self_le_one step site rest ⟨hRestArr, valid.2⟩
    | reset =>
      exact directCountInStep_self_le_one step site rest ⟨hRestArr, valid.2⟩

theorem onceOnlyEvents_directCountInStep_le_one {Site : Type} [DecidableEq Site]
    {events : List (ConsumptionEvent Site)} (valid : OnceOnlyEvents events)
    (step : Nat) (site : Site) (experience : Nat) :
    directCountInStep events step site experience ≤ 1 := by
  by_cases hEq : experience = step
  · subst hEq
    exact directCountInStep_self_le_one experience site events valid
  · rw [onceOnlyEvents_directCountInStep_eq_zero_of_ne valid step site hEq]
    exact Nat.zero_le 1

theorem onceOnlyEvents_directCountInStep_eq_one_of_mem {Site : Type} [DecidableEq Site]
    (step : Nat) (site : Site) :
    ∀ {events : List (ConsumptionEvent Site)}, OnceOnlyEvents events →
      ConsumptionEvent.direct site .arriving ∈ events →
      directCountInStep events step site step = 1
  | [], _, hMem => nomatch hMem
  | ev :: rest, valid, hMem => by
    have hRestArr : OnArrival rest := fun s src h => valid.1 s src (List.mem_cons_of_mem _ h)
    cases ev with
    | direct s src =>
      have hArr : src = .arriving := valid.1 s src (List.mem_cons_self ..)
      subst hArr
      have hNodup : (s :: directSites rest).Nodup := valid.2
      rw [List.nodup_cons] at hNodup
      rcases List.mem_cons.mp hMem with hHeadEq | hTailMem
      · have hs : site = s := (ConsumptionEvent.direct.inj hHeadEq).1
        subst hs
        have hHead : consumesAtBool step site step (.direct site .arriving) = true :=
          decide_eq_true ⟨rfl, rfl⟩
        have hTailNil : rest.filter (consumesAtBool step site step) = [] := by
          apply list_filter_eq_nil_of_all_false
          intro ev' hMem'
          cases ev' with
          | direct s' src' =>
            have hArr' := hRestArr s' src' hMem'
            subst hArr'
            exact decide_eq_false fun hc =>
              hNodup.1 (hc.1 ▸ mem_directSites_of_mem hMem')
          | creditTrace _ => rfl
          | modelPlan _ _ => rfl
          | stateMaintenance _ => rfl
          | unitTurnover _ => rfl
          | reset => rfl
        unfold directCountInStep
        simp only [List.filter_cons, hHead, ↓reduceIte, hTailNil, List.length_singleton]
      · have hne : s ≠ site := fun hEq => hNodup.1 (hEq ▸ mem_directSites_of_mem hTailMem)
        have hHead : consumesAtBool step site step (.direct s .arriving) = false :=
          decide_eq_false fun hc => hne hc.1
        unfold directCountInStep
        simp only [List.filter_cons, hHead, Bool.false_eq_true, ↓reduceIte]
        exact onceOnlyEvents_directCountInStep_eq_one_of_mem step site
          ⟨hRestArr, hNodup.2⟩ hTailMem
    | creditTrace _ =>
      rcases List.mem_cons.mp hMem with hEq | hTail
      · cases hEq
      · change (rest.filter (consumesAtBool step site step)).length = 1
        exact onceOnlyEvents_directCountInStep_eq_one_of_mem step site ⟨hRestArr, valid.2⟩ hTail
    | modelPlan _ _ =>
      rcases List.mem_cons.mp hMem with hEq | hTail
      · cases hEq
      · change (rest.filter (consumesAtBool step site step)).length = 1
        exact onceOnlyEvents_directCountInStep_eq_one_of_mem step site ⟨hRestArr, valid.2⟩ hTail
    | stateMaintenance _ =>
      rcases List.mem_cons.mp hMem with hEq | hTail
      · cases hEq
      · change (rest.filter (consumesAtBool step site step)).length = 1
        exact onceOnlyEvents_directCountInStep_eq_one_of_mem step site ⟨hRestArr, valid.2⟩ hTail
    | unitTurnover _ =>
      rcases List.mem_cons.mp hMem with hEq | hTail
      · cases hEq
      · change (rest.filter (consumesAtBool step site step)).length = 1
        exact onceOnlyEvents_directCountInStep_eq_one_of_mem step site ⟨hRestArr, valid.2⟩ hTail
    | reset =>
      rcases List.mem_cons.mp hMem with hEq | hTail
      · cases hEq
      · change (rest.filter (consumesAtBool step site step)).length = 1
        exact onceOnlyEvents_directCountInStep_eq_one_of_mem step site ⟨hRestArr, valid.2⟩ hTail

theorem directCountUpTo_succ {Site : Type} [DecidableEq Site]
    (trace : Nat → List (ConsumptionEvent Site)) (horizon : Nat) (site : Site)
    (experience : Nat) :
    directCountUpTo trace (horizon + 1) site experience =
      directCountUpTo trace horizon site experience +
        directCountInStep (trace horizon) horizon site experience := by
  unfold directCountUpTo
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem onceOnlyEvents_directCountUpTo_eq_zero_of_ge {Site : Type} [DecidableEq Site]
    {trace : Nat → List (ConsumptionEvent Site)} (valid : ∀ step, OnceOnlyEvents (trace step))
    (horizon : Nat) (site : Site) {experience : Nat} (hle : horizon ≤ experience) :
    directCountUpTo trace horizon site experience = 0 := by
  induction horizon with
  | zero => rfl
  | succ h ih =>
    rw [directCountUpTo_succ, ih (Nat.le_of_succ_le hle),
      onceOnlyEvents_directCountInStep_eq_zero_of_ne (valid h) h site (by omega)]

theorem onceOnlyEvents_directCountUpTo_eq_directCountInStep {Site : Type} [DecidableEq Site]
    {trace : Nat → List (ConsumptionEvent Site)} (valid : ∀ step, OnceOnlyEvents (trace step))
    (horizon : Nat) (site : Site) {experience : Nat} (hlt : experience < horizon) :
    directCountUpTo trace horizon site experience =
      directCountInStep (trace experience) experience site experience := by
  induction horizon with
  | zero => exact absurd hlt (Nat.not_lt_zero experience)
  | succ h ih =>
    rw [directCountUpTo_succ]
    by_cases hEq : experience = h
    · subst hEq
      rw [onceOnlyEvents_directCountUpTo_eq_zero_of_ge valid experience site (Nat.le_refl _),
        Nat.zero_add]
    · have hLtH : experience < h := by omega
      rw [ih hLtH, onceOnlyEvents_directCountInStep_eq_zero_of_ne (valid h) h site hEq,
        Nat.add_zero]

theorem onceOnlyEvents_directCountUpTo_le_one {Site : Type} [DecidableEq Site]
    {trace : Nat → List (ConsumptionEvent Site)} (valid : ∀ step, OnceOnlyEvents (trace step))
    (horizon : Nat) (site : Site) (experience : Nat) :
    directCountUpTo trace horizon site experience ≤ 1 := by
  by_cases hlt : experience < horizon
  · rw [onceOnlyEvents_directCountUpTo_eq_directCountInStep valid horizon site hlt]
    exact onceOnlyEvents_directCountInStep_le_one (valid experience) experience site experience
  · rw [onceOnlyEvents_directCountUpTo_eq_zero_of_ge valid horizon site (by omega)]
    exact Nat.zero_le 1

theorem onceOnlyEvents_directCountUpTo_eq_one_of_mem {Site : Type} [DecidableEq Site]
    {trace : Nat → List (ConsumptionEvent Site)} (valid : ∀ step, OnceOnlyEvents (trace step))
    (horizon : Nat) (site : Site) {experience : Nat} (hlt : experience < horizon)
    (hMem : ConsumptionEvent.direct site .arriving ∈ trace experience) :
    directCountUpTo trace horizon site experience = 1 := by
  rw [onceOnlyEvents_directCountUpTo_eq_directCountInStep valid horizon site hlt]
  exact onceOnlyEvents_directCountInStep_eq_one_of_mem experience site (valid experience) hMem

theorem onceOnlyEvents_postCheckpoint_preserves_preCheckpoint_count {Site : Type}
    [DecidableEq Site] {trace : Nat → List (ConsumptionEvent Site)}
    (valid : ∀ step, OnceOnlyEvents (trace step))
    (checkpoint extra : Nat) (site : Site) {experience : Nat} (hlt : experience < checkpoint) :
    directCountUpTo trace (checkpoint + extra) site experience =
      directCountUpTo trace checkpoint site experience := by
  rw [onceOnlyEvents_directCountUpTo_eq_directCountInStep valid (checkpoint + extra) site
      (by omega),
    onceOnlyEvents_directCountUpTo_eq_directCountInStep valid checkpoint site hlt]

def isNonDirectNonReset {Site : Type} : ConsumptionEvent Site → Prop
  | .direct _ _ => False
  | .reset => False
  | .creditTrace _ => True
  | .modelPlan _ _ => True
  | .stateMaintenance _ => True
  | .unitTurnover _ => True

private theorem directSites_eq_nil_of_nonDirect {Site : Type} :
    ∀ extra : List (ConsumptionEvent Site),
      (∀ ev ∈ extra, isNonDirectNonReset ev) → directSites extra = []
  | [], _ => rfl
  | ev :: rest, h => by
    have hHead := h ev (List.mem_cons_self ..)
    have hTail : ∀ e ∈ rest, isNonDirectNonReset e := fun e he => h e (List.mem_cons_of_mem _ he)
    cases ev with
    | direct _ _ => exact False.elim hHead
    | reset => exact False.elim hHead
    | creditTrace _ => exact directSites_eq_nil_of_nonDirect rest hTail
    | modelPlan _ _ => exact directSites_eq_nil_of_nonDirect rest hTail
    | stateMaintenance _ => exact directSites_eq_nil_of_nonDirect rest hTail
    | unitTurnover _ => exact directSites_eq_nil_of_nonDirect rest hTail

theorem onceOnlyEvents_append_nonDirect {Site : Type}
    {base extra : List (ConsumptionEvent Site)} (hBase : OnceOnlyEvents base)
    (hNoReset : NoAgentReset base) (hExtra : ∀ ev ∈ extra, isNonDirectNonReset ev) :
    OnceOnlyEvents (base ++ extra) ∧ NoAgentReset (base ++ extra) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro s src hMem
    rcases List.mem_append.mp hMem with hB | hE
    · exact hBase.1 s src hB
    · exact False.elim (hExtra (.direct s src) hE)
  · unfold OncePerSitePerStep directSites
    rw [List.filterMap_append]
    have hNil : extra.filterMap ConsumptionEvent.directSite? = [] :=
      directSites_eq_nil_of_nonDirect extra hExtra
    rw [hNil, List.append_nil]
    exact hBase.2
  · intro hMem
    rcases List.mem_append.mp hMem with hB | hE
    · exact hNoReset hB
    · exact False.elim (hExtra .reset hE)

structure MemoryPartition (M : Type) where
  Learned : Type
  Credit : Type
  Pending : Type
  Auxiliary : Type
  learned : M → Learned
  credit : M → Credit
  pending : M → Pending
  auxiliary : M → Auxiliary
  sealed : ∀ m₁ m₂,
    learned m₁ = learned m₂ →
    credit m₁ = credit m₂ →
    pending m₁ = pending m₂ →
    auxiliary m₁ = auxiliary m₂ →
    m₁ = m₂

structure StepStage (M : Type) (iface : PolyInterface) (Site : Type) where
  event : ConsumptionEvent Site
  apply : M → PolyPercept iface → M

def execStages {M : Type} {iface : PolyInterface} {Site : Type}
    (stages : List (StepStage M iface Site)) (m : M) (p : PolyPercept iface) : M :=
  stages.foldl (fun acc st => st.apply acc p) m

def stageEvents {M : Type} {iface : PolyInterface} {Site : Type}
    (stages : List (StepStage M iface Site)) : List (ConsumptionEvent Site) :=
  stages.map StepStage.event

def StageSound {M : Type} {iface : PolyInterface} {Site : Type}
    (part : MemoryPartition M) (Inv : M → Prop) (st : StepStage M iface Site) : Prop :=
  match st.event with
  | .direct _ .arriving =>
    (∀ m p, Inv m → Inv (st.apply m p)) ∧
    (∃ (L : List part.Learned) (C : List part.Credit) (P : List part.Pending),
      ∀ m p, Inv m →
        part.learned (st.apply m p) ∈ L ∧
        part.credit (st.apply m p) ∈ C ∧
        part.pending (st.apply m p) ∈ P)
  | .direct _ (.stored _) => False
  | .direct _ .external => False
  | .creditTrace _ =>
    (∀ m p, Inv m → Inv (st.apply m p)) ∧
    (∀ m p, Inv m → part.learned (st.apply m p) = part.learned m) ∧
    (∀ m p, Inv m → part.pending (st.apply m p) = part.pending m)
  | .modelPlan _ _ =>
    (∀ m p, Inv m → Inv (st.apply m p)) ∧
    (∀ m p₁ p₂, Inv m → st.apply m p₁ = st.apply m p₂) ∧
    (∀ m p, Inv m → part.pending (st.apply m p) = part.pending m) ∧
    (∀ m₁ m₂ p, Inv m₁ → Inv m₂ →
      part.learned m₁ = part.learned m₂ →
      part.credit m₁ = part.credit m₂ →
      part.auxiliary m₁ = part.auxiliary m₂ →
      part.learned (st.apply m₁ p) = part.learned (st.apply m₂ p) ∧
      part.credit (st.apply m₁ p) = part.credit (st.apply m₂ p) ∧
      part.auxiliary (st.apply m₁ p) = part.auxiliary (st.apply m₂ p))
  | .stateMaintenance _ =>
    (∀ m p, Inv m → Inv (st.apply m p)) ∧
    (∀ m p, Inv m → part.learned (st.apply m p) = part.learned m) ∧
    (∀ m p, Inv m → part.credit (st.apply m p) = part.credit m) ∧
    (∀ m p, Inv m → part.pending (st.apply m p) = part.pending m) ∧
    (∀ m₁ m₂ p, Inv m₁ → Inv m₂ →
      part.learned m₁ = part.learned m₂ →
      part.credit m₁ = part.credit m₂ →
      part.auxiliary m₁ = part.auxiliary m₂ →
      part.credit (st.apply m₁ p) = part.credit (st.apply m₂ p) ∧
      part.auxiliary (st.apply m₁ p) = part.auxiliary (st.apply m₂ p))
  | .unitTurnover _ =>
    (∀ m p, Inv m → Inv (st.apply m p)) ∧
    (∀ m p₁ p₂, Inv m → st.apply m p₁ = st.apply m p₂) ∧
    (∀ m p, Inv m → part.pending (st.apply m p) = part.pending m) ∧
    (∀ m₁ m₂ p, Inv m₁ → Inv m₂ →
      part.learned m₁ = part.learned m₂ →
      part.credit m₁ = part.credit m₂ →
      part.auxiliary m₁ = part.auxiliary m₂ →
      part.learned (st.apply m₁ p) = part.learned (st.apply m₂ p) ∧
      part.credit (st.apply m₁ p) = part.credit (st.apply m₂ p) ∧
      part.auxiliary (st.apply m₁ p) = part.auxiliary (st.apply m₂ p))
  | .reset => False

def FiniteBehavioralQuotient {iface : PolyInterface} (agent : PolyAgent iface)
    (part : MemoryPartition agent.Memory) (Inv : agent.Memory → Prop) : Prop :=
  ∃ (Q : Type) (quot : agent.Memory → Q) (states : List Q),
    (∀ m, Inv m → quot m ∈ states) ∧
    (∀ m₁ m₂ p, Inv m₁ → Inv m₂ → quot m₁ = quot m₂ →
      (agent.act m₁ p).1 = (agent.act m₂ p).1 ∧
      quot (agent.act m₁ p).2 = quot (agent.act m₂ p).2) ∧
    (∀ m₁ m₂, Inv m₁ → Inv m₂ → quot m₁ = quot m₂ →
      part.learned m₁ = part.learned m₂ ∧
      part.credit m₁ = part.credit m₂ ∧
      part.pending m₁ = part.pending m₂)

def prependPercept {iface : PolyInterface} (p : PolyPercept iface)
    (tail : Nat → PolyPercept iface) : Nat → PolyPercept iface
  | 0 => p
  | t + 1 => tail t

def NoRawPerceptRecall {iface : PolyInterface} (agent : PolyAgent iface)
    (part : MemoryPartition agent.Memory) (Inv : agent.Memory → Prop) : Prop :=
  ∀ (m : agent.Memory), Inv m → ∀ (lag : Nat) (tail : Nat → PolyPercept iface),
    ∃ p₁ p₂ : PolyPercept iface, p₁ ≠ p₂ ∧
      part.learned (driven (agent.resume m) (prependPercept p₁ tail) (lag + 1)) =
        part.learned (driven (agent.resume m) (prependPercept p₂ tail) (lag + 1)) ∧
      part.credit (driven (agent.resume m) (prependPercept p₁ tail) (lag + 1)) =
        part.credit (driven (agent.resume m) (prependPercept p₂ tail) (lag + 1)) ∧
      part.auxiliary (driven (agent.resume m) (prependPercept p₁ tail) (lag + 1)) =
        part.auxiliary (driven (agent.resume m) (prependPercept p₂ tail) (lag + 1))

theorem driven_prependPercept_eq_of_step_eq {iface : PolyInterface}
    (agent : PolyAgent iface) (m : agent.Memory)
    (p₁ p₂ : PolyPercept iface) (tail : Nat → PolyPercept iface)
    (hStep : (agent.act m p₁).2 = (agent.act m p₂).2) :
    ∀ lag : Nat,
      driven (agent.resume m) (prependPercept p₁ tail) (lag + 1) =
        driven (agent.resume m) (prependPercept p₂ tail) (lag + 1)
  | 0 => hStep
  | lag + 1 => by
    change (agent.act (driven (agent.resume m) (prependPercept p₁ tail) (lag + 1)) (tail lag)).2 =
      (agent.act (driven (agent.resume m) (prependPercept p₂ tail) (lag + 1)) (tail lag)).2
    rw [driven_prependPercept_eq_of_step_eq agent m p₁ p₂ tail hStep lag]

theorem noRawPerceptRecall_of_step_collision {iface : PolyInterface}
    (agent : PolyAgent iface) (part : MemoryPartition agent.Memory)
    (Inv : agent.Memory → Prop)
    (hCol : ∀ m, Inv m → ∃ p₁ p₂ : PolyPercept iface, p₁ ≠ p₂ ∧
      (agent.act m p₁).2 = (agent.act m p₂).2) :
    NoRawPerceptRecall agent part Inv := by
  intro m hm lag tail
  obtain ⟨p₁, p₂, hNe, hStep⟩ := hCol m hm
  have hEq := driven_prependPercept_eq_of_step_eq agent m p₁ p₂ tail hStep lag
  exact ⟨p₁, p₂, hNe, congrArg part.learned hEq, congrArg part.credit hEq,
    congrArg part.auxiliary hEq⟩

theorem not_noRawPerceptRecall_of_decoder {iface : PolyInterface}
    (agent : PolyAgent iface) (part : MemoryPartition agent.Memory)
    (Inv : agent.Memory → Prop)
    (m : agent.Memory) (hm : Inv m) (lag : Nat) (tail : Nat → PolyPercept iface)
    (decode : part.Learned → Option (PolyPercept iface))
    (hDec : ∀ p : PolyPercept iface,
      decode (part.learned (driven (agent.resume m) (prependPercept p tail) (lag + 1))) = some p) :
    ¬ NoRawPerceptRecall agent part Inv := by
  intro hNo
  obtain ⟨p₁, p₂, hNe, hL, _, _⟩ := hNo m hm lag tail
  have hEq : (some p₁ : Option (PolyPercept iface)) = some p₂ :=
    (hDec p₁).symm.trans ((congrArg decode hL).trans (hDec p₂))
  exact hNe (Option.some.inj hEq)

def PendingPreStepOverwrite {iface : PolyInterface} (agent : PolyAgent iface)
    (part : MemoryPartition agent.Memory) (Inv : agent.Memory → Prop) : Prop :=
  ∃ nextPending : part.Learned → part.Auxiliary → PolyPercept iface → PolyAction iface →
      part.Pending,
    ∀ m p, Inv m →
      part.pending (agent.act m p).2 =
        nextPending (part.learned m) (part.auxiliary m) p (agent.act m p).1

def PendingMarkovOverwrite {iface : PolyInterface} (agent : PolyAgent iface)
    (part : MemoryPartition agent.Memory) (Inv : agent.Memory → Prop) : Prop :=
  ∃ nextPending : part.Learned → part.Learned → part.Auxiliary → PolyPercept iface →
      PolyAction iface → part.Pending,
    ∀ m p, Inv m →
      part.pending (agent.act m p).2 =
        nextPending (part.learned m) (part.learned (agent.act m p).2)
          (part.auxiliary m) p (agent.act m p).1

theorem PendingPreStepOverwrite.toMarkov {iface : PolyInterface} {agent : PolyAgent iface}
    {part : MemoryPartition agent.Memory} {Inv : agent.Memory → Prop}
    (h : PendingPreStepOverwrite agent part Inv) :
    PendingMarkovOverwrite agent part Inv := by
  obtain ⟨nextPending, hLaw⟩ := h
  exact ⟨fun preL _ aux p a => nextPending preL aux p a, hLaw⟩

structure StepTraceOnceOnly {iface : PolyInterface} (agent : PolyAgent iface)
    (part : MemoryPartition agent.Memory) (Site : Type) where
  Inv : agent.Memory → Prop
  inv_init : Inv agent.initial
  inv_step : ∀ m p, Inv m → Inv (agent.act m p).2
  stages : List (StepStage agent.Memory iface Site)
  exec_sound : ∀ m p, Inv m → execStages stages m p = (agent.act m p).2
  stages_sound : ∀ st ∈ stages, StageSound part Inv st
  onceOnly : OnceOnlyEvents (stageEvents stages)
  noReset : NoAgentReset (stageEvents stages)

structure OnceOnlyNoReplay {iface : PolyInterface} (agent : PolyAgent iface)
    (part : MemoryPartition agent.Memory) (Site : Type) extends
    StepTraceOnceOnly agent part Site where
  pending_overwrite : PendingMarkovOverwrite agent part Inv
  finite_quotient : FiniteBehavioralQuotient agent part Inv

structure StrictOnceOnlyNoReplay {iface : PolyInterface} (agent : PolyAgent iface)
    (part : MemoryPartition agent.Memory) (Site : Type) extends
    OnceOnlyNoReplay agent part Site where
  no_raw_recall : NoRawPerceptRecall agent part Inv

namespace StepTraceOnceOnly

variable {iface : PolyInterface} {agent : PolyAgent iface}
  {part : MemoryPartition agent.Memory} {Site : Type}

def trace (c : StepTraceOnceOnly agent part Site) : Nat → List (ConsumptionEvent Site) :=
  fun _ => stageEvents c.stages

theorem inv_driven (c : StepTraceOnceOnly agent part Site) (percepts : Nat → PolyPercept iface)
    (time : Nat) : c.Inv (driven agent percepts time) := by
  induction time with
  | zero => exact c.inv_init
  | succ time ih => exact c.inv_step _ _ ih

theorem inv_memoryAt (c : StepTraceOnceOnly agent part Site) (world : PolyWorld iface)
    (start : world.State) (time : Nat) : c.Inv (memoryAt world agent start time) := by
  rw [memoryAt_driven]
  exact c.inv_driven (perceptAt world agent start) time

theorem directCountUpTo_le_one [DecidableEq Site] (c : StepTraceOnceOnly agent part Site)
    (horizon : Nat) (site : Site) (experience : Nat) :
    directCountUpTo c.trace horizon site experience ≤ 1 :=
  onceOnlyEvents_directCountUpTo_le_one (fun _ => c.onceOnly) horizon site experience

theorem directCountUpTo_eq_zero_of_ge [DecidableEq Site] (c : StepTraceOnceOnly agent part Site)
    (horizon : Nat) (site : Site) {experience : Nat} (hle : horizon ≤ experience) :
    directCountUpTo c.trace horizon site experience = 0 :=
  onceOnlyEvents_directCountUpTo_eq_zero_of_ge (fun _ => c.onceOnly) horizon site hle

theorem directCountUpTo_eq_one_of_mem [DecidableEq Site] (c : StepTraceOnceOnly agent part Site)
    (horizon : Nat) (site : Site) {experience : Nat} (hlt : experience < horizon)
    (hMem : ConsumptionEvent.direct site .arriving ∈ stageEvents c.stages) :
    directCountUpTo c.trace horizon site experience = 1 :=
  onceOnlyEvents_directCountUpTo_eq_one_of_mem (fun _ => c.onceOnly) horizon site hlt hMem

def resume (c : StepTraceOnceOnly agent part Site) (m : agent.Memory) (hm : c.Inv m) :
    StepTraceOnceOnly (agent.resume m) part Site where
  Inv := c.Inv
  inv_init := hm
  inv_step := c.inv_step
  stages := c.stages
  exec_sound := c.exec_sound
  stages_sound := c.stages_sound
  onceOnly := c.onceOnly
  noReset := c.noReset

end StepTraceOnceOnly

namespace OnceOnlyNoReplay

variable {iface : PolyInterface} {agent : PolyAgent iface}
  {part : MemoryPartition agent.Memory} {Site : Type}

def resume (c : OnceOnlyNoReplay agent part Site) (m : agent.Memory) (hm : c.Inv m) :
    OnceOnlyNoReplay (agent.resume m) part Site where
  toStepTraceOnceOnly := c.toStepTraceOnceOnly.resume m hm
  pending_overwrite := c.pending_overwrite
  finite_quotient := c.finite_quotient

theorem checkpointRoundtrip_resume [DecidableEq Site] (c : OnceOnlyNoReplay agent part Site)
    (fmt : Format agent.Memory) (hLawful : fmt.Lawful)
    (world : PolyWorld iface) (start : world.State) (checkpoint : Nat) :
    let saved := memoryAt world agent start checkpoint
    ∃ restored,
      fmt.decode (fmt.encode saved) = some (restored, []) ∧
      restored = saved ∧
      Nonempty (OnceOnlyNoReplay (agent.resume restored) part Site) ∧
      (∀ k, loop world (agent.resume restored) (stateAt world agent start checkpoint) k =
        loop world agent start (checkpoint + k)) ∧
      (∀ k site e, e < checkpoint →
        directCountInStep (c.trace (checkpoint + k)) (checkpoint + k) site e = 0 ∧
        directCountUpTo c.trace (checkpoint + k) site e =
          directCountUpTo c.trace checkpoint site e ∧
        directCountUpTo c.trace (checkpoint + k) site e ≤ 1) := by
  let saved := memoryAt world agent start checkpoint
  have hDec : fmt.decode (fmt.encode saved) = some (saved, []) := by
    have h := hLawful saved []
    rw [List.append_nil] at h
    exact h
  have hInv : c.Inv saved := c.inv_memoryAt world start checkpoint
  refine ⟨saved, hDec, rfl, ⟨c.resume saved hInv⟩, ?_, ?_⟩
  · intro k
    exact (loop_add world agent start checkpoint k).symm
  · intro k site e hlt
    refine ⟨onceOnlyEvents_directCountInStep_eq_zero_of_ne c.onceOnly (checkpoint + k) site
        (by omega),
      onceOnlyEvents_postCheckpoint_preserves_preCheckpoint_count (fun _ => c.onceOnly)
        checkpoint k site hlt,
      c.directCountUpTo_le_one (checkpoint + k) site e⟩

@[reducible] def appendStageAgent {iface : PolyInterface} {Site : Type}
    (agent : PolyAgent iface) (extra : StepStage agent.Memory iface Site) :
    PolyAgent iface where
  Memory := agent.Memory
  initial := agent.initial
  act m p :=
    let res := agent.act m p
    (res.1, extra.apply res.2 p)
  legal m p := agent.legal m p

def composeModelPlan {Key : Type} (c : OnceOnlyNoReplay agent part Site)
    (planSite : Site) (origin : QueryOrigin)
    (planApply : agent.Memory → PolyPercept iface → agent.Memory)
    (hSound : StageSound part c.Inv ⟨.modelPlan planSite origin, planApply⟩)
    (hInv : ∀ m p, c.Inv m → c.Inv (planApply m p))
    (key : part.Learned → Key)
    (hKeyPlan : ∀ m p, key (part.learned (planApply m p)) = key (part.learned m))
    (hKeyOver : ∃ nextPending : part.Learned → Key → part.Auxiliary → PolyPercept iface →
        PolyAction iface → part.Pending,
      ∀ m p, c.Inv m →
        part.pending (agent.act m p).2 =
          nextPending (part.learned m) (key (part.learned (agent.act m p).2))
            (part.auxiliary m) p (agent.act m p).1)
    (hQuot : FiniteBehavioralQuotient
      (appendStageAgent agent ⟨.modelPlan planSite origin, planApply⟩) part c.Inv) :
    OnceOnlyNoReplay (appendStageAgent agent ⟨.modelPlan planSite origin, planApply⟩)
      part Site where
  Inv := c.Inv
  inv_init := c.inv_init
  inv_step m p hm := hInv _ p (c.inv_step m p hm)
  stages := c.stages ++ [⟨.modelPlan planSite origin, planApply⟩]
  exec_sound m p hm := by
    unfold execStages appendStageAgent
    dsimp only
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact congrArg (fun acc => planApply acc p) (c.exec_sound m p hm)
  stages_sound st hMem := by
    rw [List.mem_append] at hMem
    rcases hMem with hOld | hNew
    · exact c.stages_sound st hOld
    · rw [List.mem_singleton] at hNew
      subst hNew
      exact hSound
  onceOnly := by
    have hExtra : ∀ ev ∈ [ConsumptionEvent.modelPlan planSite origin],
        isNonDirectNonReset ev := by
      intro ev hM
      rw [List.mem_singleton] at hM
      rw [hM]
      trivial
    have hBoth := onceOnlyEvents_append_nonDirect c.onceOnly c.noReset hExtra
    unfold stageEvents
    rw [List.map_append, List.map_singleton]
    exact hBoth.1
  noReset := by
    have hExtra : ∀ ev ∈ [ConsumptionEvent.modelPlan planSite origin],
        isNonDirectNonReset ev := by
      intro ev hM
      rw [List.mem_singleton] at hM
      rw [hM]
      trivial
    have hBoth := onceOnlyEvents_append_nonDirect c.onceOnly c.noReset hExtra
    unfold stageEvents
    rw [List.map_append, List.map_singleton]
    exact hBoth.2
  pending_overwrite := by
    obtain ⟨nextPending, hLaw⟩ := hKeyOver
    refine ⟨fun preL postL aux p a => nextPending preL (key postL) aux p a, fun m p hm => ?_⟩
    change part.pending (planApply (agent.act m p).2 p) =
      nextPending (part.learned m) (key (part.learned (planApply (agent.act m p).2 p)))
        (part.auxiliary m) p (agent.act m p).1
    rw [hSound.2.2.1 (agent.act m p).2 p (c.inv_step m p hm), hKeyPlan (agent.act m p).2 p]
    exact hLaw m p hm
  finite_quotient := hQuot

def composeModelPlanOfPreStep (c : OnceOnlyNoReplay agent part Site)
    (planSite : Site) (origin : QueryOrigin)
    (planApply : agent.Memory → PolyPercept iface → agent.Memory)
    (hSound : StageSound part c.Inv ⟨.modelPlan planSite origin, planApply⟩)
    (hInv : ∀ m p, c.Inv m → c.Inv (planApply m p))
    (hPre : PendingPreStepOverwrite agent part c.Inv)
    (hQuot : FiniteBehavioralQuotient
      (appendStageAgent agent ⟨.modelPlan planSite origin, planApply⟩) part c.Inv) :
    OnceOnlyNoReplay (appendStageAgent agent ⟨.modelPlan planSite origin, planApply⟩)
      part Site :=
  c.composeModelPlan planSite origin planApply hSound hInv (fun _ => ()) (fun _ _ => rfl) (by
    obtain ⟨nextPending, hLaw⟩ := hPre
    exact ⟨fun preL _ aux p a => nextPending preL aux p a, hLaw⟩) hQuot

end OnceOnlyNoReplay

namespace StrictOnceOnlyNoReplay

variable {iface : PolyInterface} {agent : PolyAgent iface}
  {part : MemoryPartition agent.Memory} {Site : Type}

def resume (c : StrictOnceOnlyNoReplay agent part Site) (m : agent.Memory) (hm : c.Inv m) :
    StrictOnceOnlyNoReplay (agent.resume m) part Site where
  toOnceOnlyNoReplay := c.toOnceOnlyNoReplay.resume m hm
  no_raw_recall := c.no_raw_recall

end StrictOnceOnlyNoReplay

structure PolyWireFactoryStepTraceOnceOnly {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (part : (w : WireInterface) → MemoryPartition (AgentState w))
    (Site : WireInterface → Type) where
  legal : ∀ w, factory.admitInterface w = true →
    ∀ (m : AgentState w) (p : PolyPercept w.iface),
      PolyAction.Legal p.available (factory.step w m p).1
  contract : ∀ w (hAdmit : factory.admitInterface w = true) (seed : UInt64),
    StepTraceOnceOnly (wireFactoryToPolyAgent factory w seed (legal w hAdmit)) (part w) (Site w)

structure PolyWireFactoryOnceOnly {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (part : (w : WireInterface) → MemoryPartition (AgentState w))
    (Site : WireInterface → Type) where
  legal : ∀ w, factory.admitInterface w = true →
    ∀ (m : AgentState w) (p : PolyPercept w.iface),
      PolyAction.Legal p.available (factory.step w m p).1
  contract : ∀ w (hAdmit : factory.admitInterface w = true) (seed : UInt64),
    OnceOnlyNoReplay (wireFactoryToPolyAgent factory w seed (legal w hAdmit)) (part w) (Site w)

theorem PolyWireFactoryOnceOnly.session_step_preserves {AgentState : WireInterface → Type}
    {factory : PolyWireFactory AgentState}
    {part : (w : WireInterface) → MemoryPartition (AgentState w)}
    {Site : WireInterface → Type}
    (cert : PolyWireFactoryOnceOnly factory part Site) (w : WireInterface)
    (hAdmit : factory.admitInterface w = true) (seed : UInt64)
    (m : AgentState w) (n : Nat) (sp : StepPercept w.iface)
    (hIdx : sp.stepIndex.toNat = n)
    (hInv : (cert.contract w hAdmit seed).Inv m) :
    let out := factory.step w m sp.percept
    Session.step (factory.opsFor w) (.active m n) (.stepPercept sp) =
      .ok (.stepAction ⟨sp.stepIndex, out.1⟩, .active out.2 (n + 1)) ∧
      (cert.contract w hAdmit seed).Inv out.2 := by
  refine ⟨session_step_matches_wireFactoryToPolyAgent factory w seed
      (cert.legal w hAdmit) m n sp hIdx,
    (cert.contract w hAdmit seed).inv_step m sp.percept hInv⟩

def trivialAllLearnedPartition (M : Type) : MemoryPartition M where
  Learned := M
  Credit := Unit
  Pending := Unit
  Auxiliary := Unit
  learned := id
  credit _ := ()
  pending _ := ()
  auxiliary _ := ()
  sealed _ _ hL _ _ _ := hL

def declaresNothingPartition (M : Type) : MemoryPartition M where
  Learned := Unit
  Credit := Unit
  Pending := Unit
  Auxiliary := M
  learned _ := ()
  credit _ := ()
  pending _ := ()
  auxiliary := id
  sealed _ _ _ _ _ hA := hA

def NonVacuousLearnedPartition {M : Type} (part : MemoryPartition M) : Prop :=
  ∃ m₁ m₂ : M, part.learned m₁ ≠ part.learned m₂

theorem constantLearned_not_nonVacuous {M : Type} (part : MemoryPartition M)
    (c : part.Learned) (hConst : ∀ m, part.learned m = c) :
    ¬ NonVacuousLearnedPartition part := by
  rintro ⟨m₁, m₂, hNe⟩
  exact hNe ((hConst m₁).trans (hConst m₂).symm)

theorem declaresNothingPartition_not_nonVacuous (M : Type) :
    ¬ NonVacuousLearnedPartition (declaresNothingPartition M) :=
  constantLearned_not_nonVacuous (declaresNothingPartition M) () fun _ => rfl

def constBoolPartition (M : Type) : MemoryPartition M where
  Learned := Bool
  Credit := Unit
  Pending := Unit
  Auxiliary := M
  learned _ := false
  credit _ := ()
  pending _ := ()
  auxiliary := id
  sealed _ _ _ _ _ hA := hA

theorem constBoolPartition_not_nonVacuous (M : Type) :
    ¬ NonVacuousLearnedPartition (constBoolPartition M) :=
  constantLearned_not_nonVacuous (constBoolPartition M) false fun _ => rfl

def PolyCounterfactuallyFrozen {iface : PolyInterface} (agent : PolyAgent iface)
    (part : MemoryPartition agent.Memory) (frozen : agent.Memory) : Prop :=
  ∀ (percepts : Nat → PolyPercept iface) (later : Nat),
    part.learned (driven (agent.resume frozen) percepts later) = part.learned frozen

def PolyCounterfactuallyFrozenAt {iface : PolyInterface} (agent : PolyAgent iface)
    (part : MemoryPartition agent.Memory) (world : PolyWorld iface)
    (start : world.State) (time : Nat) : Prop :=
  PolyCounterfactuallyFrozen agent part (memoryAt world agent start time)

def PolyStopsLearningAt {iface : PolyInterface} (agent : PolyAgent iface)
    (part : MemoryPartition agent.Memory) (world : PolyWorld iface)
    (start : world.State) (time : Nat) : Prop :=
  ∀ later, time ≤ later →
    part.learned (memoryAt world agent start later) =
      part.learned (memoryAt world agent start time)

theorem PolyCounterfactuallyFrozenAt.stopsLearningAt {iface : PolyInterface}
    {agent : PolyAgent iface} {part : MemoryPartition agent.Memory}
    {world : PolyWorld iface} {start : world.State} {time : Nat}
    (hFrozen : PolyCounterfactuallyFrozenAt agent part world start time) :
    PolyStopsLearningAt agent part world start time := by
  intro later hLe
  have hSplit : later = time + (later - time) := (Nat.add_sub_of_le hLe).symm
  rw [hSplit, memoryAt_add, memoryAt_driven]
  exact hFrozen _ (later - time)

theorem declaresNothingPartition_vacuously_frozen {iface : PolyInterface}
    (agent : PolyAgent iface) (m : agent.Memory) :
    PolyCounterfactuallyFrozen agent (declaresNothingPartition agent.Memory) m :=
  fun _ _ => rfl

def PolyAllMemoryFrozen {iface : PolyInterface} (agent : PolyAgent iface)
    (frozen : agent.Memory) : Prop :=
  ∃ advance : agent.Memory → agent.Memory,
    ∀ (percepts : Nat → PolyPercept iface) (later : Nat),
      driven (agent.resume frozen) percepts later = Nat.repeat advance later frozen

def PolyExperienceFree {iface : PolyInterface} (agent : PolyAgent iface) : Prop :=
  ∃ policy : PolyPercept iface → PolyAction iface,
    ∀ (percepts : Nat → PolyPercept iface) (t : Nat),
      response agent percepts t = policy (percepts t)

private theorem nat_le_sum_of_mem : ∀ {L : List Nat} {n : Nat}, n ∈ L → n ≤ L.sum
  | _ :: _, _, .head _ => by simp only [List.sum_cons]; omega
  | _ :: _, _, .tail _ h => by have := nat_le_sum_of_mem h; simp only [List.sum_cons]; omega

private theorem pigeonhole_list {α : Type} :
    ∀ (L : List α) (n : Nat) (f : Fin n → α),
      L.length < n → (∀ i, f i ∈ L) → ∃ i j : Fin n, i ≠ j ∧ f i = f j
  | [], n, f, hLt, hMem => by
    exact absurd (hMem ⟨0, hLt⟩) (by simp)
  | a :: rest, n, f, hLt, hMem => by
    classical
    by_cases hTwo : ∃ i j : Fin n, i ≠ j ∧ f i = a ∧ f j = a
    · obtain ⟨i, j, hNe, hi, hj⟩ := hTwo
      exact ⟨i, j, hNe, hi.trans hj.symm⟩
    · by_cases hOne : ∃ k : Fin n, f k = a
      · obtain ⟨k, hk⟩ := hOne
        have hNPos : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
        let m := n - 1
        have hRestLt : rest.length < m := by
          simp only [List.length_cons] at hLt
          omega
        let liftIdx : Fin m → Fin n := fun i =>
          if h : i.val < k.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
        have hLiftNe : ∀ i : Fin m, liftIdx i ≠ k := by
          intro i hEq
          have hVal := congrArg Fin.val hEq
          dsimp only [liftIdx] at hVal
          by_cases hi : i.val < k.val
          · simp only [hi, ↓reduceDIte] at hVal
            omega
          · simp only [hi, ↓reduceDIte] at hVal
            omega
        have hLiftInj : ∀ i j : Fin m, liftIdx i = liftIdx j → i = j := by
          intro i j hEq
          have hVal := congrArg Fin.val hEq
          dsimp only [liftIdx] at hVal
          apply Fin.ext
          by_cases hi : i.val < k.val <;> by_cases hj : j.val < k.val
          · simp only [hi, hj, ↓reduceDIte] at hVal; omega
          · simp only [hi, hj, ↓reduceDIte] at hVal; omega
          · simp only [hi, hj, ↓reduceDIte] at hVal; omega
          · simp only [hi, hj, ↓reduceDIte] at hVal; omega
        have hMemRest : ∀ i : Fin m, f (liftIdx i) ∈ rest := by
          intro i
          rcases List.mem_cons.mp (hMem (liftIdx i)) with hEq | hIn
          · exact False.elim (hTwo ⟨liftIdx i, k, hLiftNe i, hEq, hk⟩)
          · exact hIn
        obtain ⟨i, j, hNe, hEq⟩ :=
          pigeonhole_list rest m (fun i => f (liftIdx i)) hRestLt hMemRest
        exact ⟨liftIdx i, liftIdx j, fun h => hNe (hLiftInj i j h), hEq⟩
      · have hMemRest : ∀ i : Fin n, f i ∈ rest := by
          intro i
          rcases List.mem_cons.mp (hMem i) with hEq | hIn
          · exact False.elim (hOne ⟨i, hEq⟩)
          · exact hIn
        exact pigeonhole_list rest n f (by simp only [List.length_cons] at hLt; omega) hMemRest

theorem FiniteBehavioralQuotient.image_finite {iface : PolyInterface}
    {agent : PolyAgent iface} {part : MemoryPartition agent.Memory}
    {Inv : agent.Memory → Prop} {β : Type}
    (hQ : FiniteBehavioralQuotient agent part Inv)
    (proj : agent.Memory → β)
    (hCongr : ∀ m₁ m₂, Inv m₁ → Inv m₂ →
      part.learned m₁ = part.learned m₂ →
      part.credit m₁ = part.credit m₂ →
      part.pending m₁ = part.pending m₂ →
      proj m₁ = proj m₂) :
    ∃ L : List β, ∀ m, Inv m → proj m ∈ L := by
  classical
  obtain ⟨Q, quot, states, hMem, _, hParts⟩ := hQ
  let pick : Q → Option β := fun q =>
    if h : ∃ m, Inv m ∧ quot m = q then some (proj (Classical.choose h)) else none
  refine ⟨states.filterMap pick, fun m hm => ?_⟩
  refine List.mem_filterMap.mpr ⟨quot m, hMem m hm, ?_⟩
  have hEx : ∃ m', Inv m' ∧ quot m' = quot m := ⟨m, hm, rfl⟩
  dsimp only [pick]
  rw [dite_eq_left hEx]
  have hSpec := Classical.choose_spec hEx
  have hP := hParts (Classical.choose hEx) m hSpec.1 hm hSpec.2
  exact congrArg some (hCongr _ _ hSpec.1 hm hP.1 hP.2.1 hP.2.2)

theorem FiniteBehavioralQuotient.learned_finite {iface : PolyInterface}
    {agent : PolyAgent iface} {part : MemoryPartition agent.Memory}
    {Inv : agent.Memory → Prop}
    (hQ : FiniteBehavioralQuotient agent part Inv) :
    ∃ L : List part.Learned, ∀ m, Inv m → part.learned m ∈ L :=
  hQ.image_finite part.learned fun _ _ _ _ hL _ _ => hL

theorem FiniteBehavioralQuotient.credit_finite {iface : PolyInterface}
    {agent : PolyAgent iface} {part : MemoryPartition agent.Memory}
    {Inv : agent.Memory → Prop}
    (hQ : FiniteBehavioralQuotient agent part Inv) :
    ∃ C : List part.Credit, ∀ m, Inv m → part.credit m ∈ C :=
  hQ.image_finite part.credit fun _ _ _ _ _ hC _ => hC

theorem FiniteBehavioralQuotient.pending_finite {iface : PolyInterface}
    {agent : PolyAgent iface} {part : MemoryPartition agent.Memory}
    {Inv : agent.Memory → Prop}
    (hQ : FiniteBehavioralQuotient agent part Inv) :
    ∃ P : List part.Pending, ∀ m, Inv m → part.pending m ∈ P :=
  hQ.image_finite part.pending fun _ _ _ _ _ _ hP => hP

theorem FiniteBehavioralQuotient.not_of_unbounded_measure {iface : PolyInterface}
    {agent : PolyAgent iface} {part : MemoryPartition agent.Memory}
    {Inv : agent.Memory → Prop}
    (hInit : Inv agent.initial)
    (hStep : ∀ m p, Inv m → Inv (agent.act m p).2)
    (proj : agent.Memory → Nat)
    (hCongr : ∀ m₁ m₂, Inv m₁ → Inv m₂ →
      part.learned m₁ = part.learned m₂ →
      part.credit m₁ = part.credit m₂ →
      part.pending m₁ = part.pending m₂ →
      proj m₁ = proj m₂)
    (percepts : Nat → PolyPercept iface)
    (hGrow : ∀ n : Nat, ∃ t : Nat, n ≤ proj (driven agent percepts t)) :
    ¬ FiniteBehavioralQuotient agent part Inv := by
  intro hQ
  obtain ⟨L, hL⟩ := hQ.image_finite proj hCongr
  obtain ⟨t, ht⟩ := hGrow (L.sum + 1)
  have hInv : ∀ k, Inv (driven agent percepts k) := by
    intro k
    induction k with
    | zero => exact hInit
    | succ k ih => exact hStep _ _ ih
  have hLe := nat_le_sum_of_mem (hL _ (hInv t))
  omega

theorem FiniteBehavioralQuotient.not_of_unbounded_learned {iface : PolyInterface}
    {agent : PolyAgent iface} {part : MemoryPartition agent.Memory}
    {Inv : agent.Memory → Prop}
    (hInit : Inv agent.initial)
    (hStep : ∀ m p, Inv m → Inv (agent.act m p).2)
    (measure : part.Learned → Nat)
    (percepts : Nat → PolyPercept iface)
    (hGrow : ∀ n : Nat, ∃ t : Nat, n ≤ measure (part.learned (driven agent percepts t))) :
    ¬ FiniteBehavioralQuotient agent part Inv :=
  FiniteBehavioralQuotient.not_of_unbounded_measure hInit hStep
    (fun m => measure (part.learned m))
    (fun _ _ _ _ hL _ _ => congrArg measure hL)
    percepts hGrow

theorem OnceOnlyNoReplay.not_of_unbounded_learned {iface : PolyInterface}
    {agent : PolyAgent iface} {part : MemoryPartition agent.Memory} {Site : Type}
    (measure : part.Learned → Nat)
    (percepts : Nat → PolyPercept iface)
    (hGrow : ∀ n : Nat, ∃ t : Nat, n ≤ measure (part.learned (driven agent percepts t))) :
    ¬ Nonempty (OnceOnlyNoReplay agent part Site) := by
  rintro ⟨c⟩
  exact FiniteBehavioralQuotient.not_of_unbounded_learned c.inv_init c.inv_step measure
    percepts hGrow c.finite_quotient

theorem driven_quot_congr {iface : PolyInterface} {Q : Type}
    (agent : PolyAgent iface) (Inv : agent.Memory → Prop) (quot : agent.Memory → Q)
    (hStep : ∀ m p, Inv m → Inv (agent.act m p).2)
    (hCongr : ∀ m₁ m₂ p, Inv m₁ → Inv m₂ → quot m₁ = quot m₂ →
      (agent.act m₁ p).1 = (agent.act m₂ p).1 ∧
      quot (agent.act m₁ p).2 = quot (agent.act m₂ p).2)
    (m₁ m₂ : agent.Memory) (hm₁ : Inv m₁) (hm₂ : Inv m₂) (hq : quot m₁ = quot m₂)
    (percepts : Nat → PolyPercept iface) :
    ∀ k : Nat,
      Inv (driven (agent.resume m₁) percepts k) ∧
      Inv (driven (agent.resume m₂) percepts k) ∧
      quot (driven (agent.resume m₁) percepts k) =
        quot (driven (agent.resume m₂) percepts k) ∧
      response (agent.resume m₁) percepts k = response (agent.resume m₂) percepts k
  | 0 => ⟨hm₁, hm₂, hq, (hCongr m₁ m₂ (percepts 0) hm₁ hm₂ hq).1⟩
  | k + 1 => by
    obtain ⟨hi₁, hi₂, hqk, _⟩ :=
      driven_quot_congr agent Inv quot hStep hCongr m₁ m₂ hm₁ hm₂ hq percepts k
    have hNext := hCongr _ _ (percepts k) hi₁ hi₂ hqk
    have hi₁' := hStep _ (percepts k) hi₁
    have hi₂' := hStep _ (percepts k) hi₂
    exact ⟨hi₁', hi₂', hNext.2, (hCongr _ _ (percepts (k + 1)) hi₁' hi₂' hNext.2).1⟩

theorem OnceOnlyNoReplay.learned_finite {iface : PolyInterface} {agent : PolyAgent iface}
    {part : MemoryPartition agent.Memory} {Site : Type}
    (c : OnceOnlyNoReplay agent part Site) :
    ∃ L : List part.Learned, ∀ m, c.Inv m → part.learned m ∈ L :=
  c.finite_quotient.learned_finite

theorem OnceOnlyNoReplay.credit_finite {iface : PolyInterface} {agent : PolyAgent iface}
    {part : MemoryPartition agent.Memory} {Site : Type}
    (c : OnceOnlyNoReplay agent part Site) :
    ∃ C : List part.Credit, ∀ m, c.Inv m → part.credit m ∈ C :=
  c.finite_quotient.credit_finite

theorem OnceOnlyNoReplay.pending_finite {iface : PolyInterface} {agent : PolyAgent iface}
    {part : MemoryPartition agent.Memory} {Site : Type}
    (c : OnceOnlyNoReplay agent part Site) :
    ∃ P : List part.Pending, ∀ m, c.Inv m → part.pending m ∈ P :=
  c.finite_quotient.pending_finite

def rewardBit (r : Binary32) : Nat :=
  if r == Binary32.zero then 0 else 1

theorem rewardBit_zero : rewardBit Binary32.zero = 0 := by decide

theorem rewardBit_one : rewardBit Binary32.one = 1 := by decide

theorem rewardBit_two : rewardBit ⟨2⟩ = 1 := by decide

def zeroUnitScalar : UnitScalar :=
  Bounded32.project unitSigned Binary32.zero

def blankObs (maxTokens maxScalars : Nat) : StructuredObs maxTokens maxScalars where
  tokens := []
  tokensBounded := Nat.zero_le maxTokens
  scalars := Vector.replicate maxScalars zeroUnitScalar
  scalarMask := Vector.replicate maxScalars false

def rewardPercept (iface : PolyInterface) (rew : Binary32) : PolyPercept iface where
  obs := blankObs iface.maxTokens iface.maxScalars
  available := ActionMask.all iface.maxActions
  reward := rew
  signals := Vector.replicate iface.signalCount Binary32.zero

def onlyFirstActionMask (maxActions : Word.Count) : ActionMask maxActions where
  allowed := Vector.ofFn fun i : Fin maxActions.word.toNat => decide (i.val = 0)
  nonempty := ⟨⟨0, maxActions.positive⟩, by simp⟩

theorem onlyFirstActionMask_unique {maxActions : Word.Count}
    (a : Fin maxActions.word.toNat)
    (hLeg : (onlyFirstActionMask maxActions).allowed[a] = true) :
    a = ⟨0, maxActions.positive⟩ := by
  simp only [onlyFirstActionMask, Fin.getElem_fin, Vector.getElem_ofFn, decide_eq_true_eq] at hLeg
  exact Fin.ext hLeg

def forcedActionPercept (iface : PolyInterface) (rew : Binary32) : PolyPercept iface where
  obs := blankObs iface.maxTokens iface.maxScalars
  available := onlyFirstActionMask iface.maxActions
  reward := rew
  signals := Vector.replicate iface.signalCount Binary32.zero

theorem rewardPercept_zero_ne_one (iface : PolyInterface) :
    rewardPercept iface Binary32.zero ≠ rewardPercept iface Binary32.one := by
  intro hEq
  have hRew : Binary32.zero = Binary32.one := congrArg PolyPercept.reward hEq
  exact absurd hRew (by decide)

theorem rewardPercept_one_ne_two (iface : PolyInterface) :
    rewardPercept iface Binary32.one ≠ rewardPercept iface ⟨2⟩ := by
  intro hEq
  have hRew : Binary32.one = ⟨2⟩ := congrArg PolyPercept.reward hEq
  exact absurd hRew (by decide)

def oneHotRewardStream (iface : PolyInterface) (spike : Nat) : Nat → PolyPercept iface :=
  fun t => if t = spike then rewardPercept iface Binary32.one else rewardPercept iface Binary32.zero

theorem FiniteBehavioralQuotient.exists_history_collision {iface : PolyInterface}
    {agent : PolyAgent iface} {part : MemoryPartition agent.Memory}
    {Inv : agent.Memory → Prop}
    (hStep : ∀ m p, Inv m → Inv (agent.act m p).2)
    (hQ : FiniteBehavioralQuotient agent part Inv) :
    ∃ horizon : Nat, ∀ m, Inv m →
      ∃ (s₁ s₂ : Nat → PolyPercept iface),
        (∃ j, j < horizon ∧ s₁ j ≠ s₂ j) ∧
        part.learned (driven (agent.resume m) s₁ horizon) =
          part.learned (driven (agent.resume m) s₂ horizon) ∧
        part.credit (driven (agent.resume m) s₁ horizon) =
          part.credit (driven (agent.resume m) s₂ horizon) ∧
        part.pending (driven (agent.resume m) s₁ horizon) =
          part.pending (driven (agent.resume m) s₂ horizon) ∧
        (∀ tail k,
          response (agent.resume (driven (agent.resume m) s₁ horizon)) tail k =
            response (agent.resume (driven (agent.resume m) s₂ horizon)) tail k) := by
  obtain ⟨Q, quot, states, hMem, hCongr, hParts⟩ := hQ
  let n := states.length + 1
  refine ⟨n, fun m hm => ?_⟩
  have hInvDriven : ∀ (s : Nat → PolyPercept iface) (k : Nat),
      Inv (driven (agent.resume m) s k) := by
    intro s k
    induction k with
    | zero => exact hm
    | succ k ih => exact hStep _ _ ih
  let f : Fin n → Q := fun i => quot (driven (agent.resume m) (oneHotRewardStream iface i.val) n)
  obtain ⟨i, j, hNe, hEq⟩ := pigeonhole_list states n f (Nat.lt_succ_self _)
    (fun i => hMem _ (hInvDriven _ n))
  let m₁ := driven (agent.resume m) (oneHotRewardStream iface i.val) n
  let m₂ := driven (agent.resume m) (oneHotRewardStream iface j.val) n
  have hm₁ : Inv m₁ := hInvDriven _ n
  have hm₂ : Inv m₂ := hInvDriven _ n
  have hP := hParts m₁ m₂ hm₁ hm₂ hEq
  refine ⟨oneHotRewardStream iface i.val, oneHotRewardStream iface j.val, ?_,
    hP.1, hP.2.1, hP.2.2, ?_⟩
  · refine ⟨i.val, i.isLt, ?_⟩
    unfold oneHotRewardStream
    have hValNe : i.val ≠ j.val := fun h => hNe (Fin.ext h)
    simp only [↓reduceIte, hValNe]
    exact (rewardPercept_zero_ne_one iface).symm
  · intro tail k
    exact (driven_quot_congr agent Inv quot hStep hCongr m₁ m₂ hm₁ hm₂ hEq tail k).2.2.2

theorem OnceOnlyNoReplay.exists_history_collision {iface : PolyInterface}
    {agent : PolyAgent iface} {part : MemoryPartition agent.Memory} {Site : Type}
    (c : OnceOnlyNoReplay agent part Site) :
    ∃ horizon : Nat, ∀ m, c.Inv m →
      ∃ (s₁ s₂ : Nat → PolyPercept iface),
        (∃ j, j < horizon ∧ s₁ j ≠ s₂ j) ∧
        part.learned (driven (agent.resume m) s₁ horizon) =
          part.learned (driven (agent.resume m) s₂ horizon) ∧
        part.credit (driven (agent.resume m) s₁ horizon) =
          part.credit (driven (agent.resume m) s₂ horizon) ∧
        part.pending (driven (agent.resume m) s₁ horizon) =
          part.pending (driven (agent.resume m) s₂ horizon) ∧
        (∀ tail k,
          response (agent.resume (driven (agent.resume m) s₁ horizon)) tail k =
            response (agent.resume (driven (agent.resume m) s₂ horizon)) tail k) :=
  c.finite_quotient.exists_history_collision c.inv_step

def polyHistorianAsPendingPart {iface : PolyInterface} (agent : PolyAgent iface) :
    MemoryPartition (polyHistorian agent).Memory where
  Learned := Unit
  Credit := Unit
  Pending := List (PolyPercept iface)
  Auxiliary := Unit
  learned _ := ()
  credit _ := ()
  pending record := record
  auxiliary _ := ()
  sealed _ _ _ _ hP _ := hP

theorem polyHistorian_not_pendingOverwrite {iface : PolyInterface} (agent : PolyAgent iface)
    (Inv : (polyHistorian agent).Memory → Prop)
    (hInit : Inv (polyHistorian agent).initial)
    (hStep : ∀ m p, Inv m → Inv ((polyHistorian agent).act m p).2) :
    ¬ PendingMarkovOverwrite (polyHistorian agent) (polyHistorianAsPendingPart agent) Inv := by
  rintro ⟨nextPending, hLaw⟩
  let p := forcedActionPercept iface Binary32.zero
  let m0 : (polyHistorian agent).Memory := (polyHistorian agent).initial
  let m1 : (polyHistorian agent).Memory := ((polyHistorian agent).act m0 p).2
  have hAct0 : ((polyHistorian agent).act m0 p).1 = ⟨0, iface.maxActions.positive⟩ :=
    onlyFirstActionMask_unique _ ((polyHistorian agent).legal m0 p)
  have hAct1 : ((polyHistorian agent).act m1 p).1 = ⟨0, iface.maxActions.positive⟩ :=
    onlyFirstActionMask_unique _ ((polyHistorian agent).legal m1 p)
  have h1 := hLaw m0 p hInit
  have h2 := hLaw m1 p (hStep m0 p hInit)
  change [p] = nextPending () () () p ((polyHistorian agent).act m0 p).1 at h1
  change [p, p] = nextPending () () () p ((polyHistorian agent).act m1 p).1 at h2
  rw [hAct0] at h1
  rw [hAct1] at h2
  have hEq : [p] = [p, p] := h1.trans h2.symm
  have hLen := congrArg List.length hEq
  simp only [List.length_cons, List.length_nil] at hLen
  omega

theorem polyHistorian_refuted_by_onceOnlyNoReplay {iface : PolyInterface}
    (agent : PolyAgent iface) (Site : Type) :
    ¬ Nonempty (OnceOnlyNoReplay (polyHistorian agent)
      (polyHistorianAsPendingPart agent) Site) := by
  rintro ⟨c⟩
  exact polyHistorian_not_pendingOverwrite agent c.Inv c.inv_init c.inv_step c.pending_overwrite

theorem polyHistorian_refuted_under_trivialPartition {iface : PolyInterface}
    (agent : PolyAgent iface) (Site : Type) :
    ¬ Nonempty (OnceOnlyNoReplay (polyHistorian agent)
      (trivialAllLearnedPartition (polyHistorian agent).Memory) Site) := by
  refine OnceOnlyNoReplay.not_of_unbounded_learned List.length
    (fun _ => rewardPercept iface Binary32.zero) (fun n => ⟨n, ?_⟩)
  have hLen : ∀ k,
      (driven (polyHistorian agent) (fun _ => rewardPercept iface Binary32.zero) k).length = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      let prev : List (PolyPercept iface) :=
        driven (polyHistorian agent) (fun _ => rewardPercept iface Binary32.zero) k
      change (rewardPercept iface Binary32.zero :: prev).length = k + 1
      rw [List.length_cons]
      exact congrArg Nat.succ ih
  change n ≤ (driven (polyHistorian agent)
    (fun _ => rewardPercept iface Binary32.zero) n).length
  rw [hLen n]

inductive DemoSite where
  | valueHead
  | modelAndValue
  | valueBackup
  deriving DecidableEq, Repr

structure StoredTransition (iface : PolyInterface) where
  percept : PolyPercept iface
  action : PolyAction iface
  reward : Binary32
  deriving DecidableEq

structure ReplayBufferState (iface : PolyInterface) where
  learnedWeight : Nat
  buffer : List (StoredTransition iface)
  deriving DecidableEq

def replayBufferDirectApply {iface : PolyInterface} (st : ReplayBufferState iface)
    (p : PolyPercept iface) : ReplayBufferState iface :=
  { st with learnedWeight := st.learnedWeight + rewardBit p.reward }

def replayBufferReplayApply {iface : PolyInterface} (st : ReplayBufferState iface)
    (_p : PolyPercept iface) : ReplayBufferState iface :=
  match st.buffer with
  | [] => st
  | old :: _ => { st with learnedWeight := st.learnedWeight + rewardBit old.reward }

def replayBufferAppendApply {iface : PolyInterface} (st : ReplayBufferState iface)
    (p : PolyPercept iface) : ReplayBufferState iface :=
  { st with buffer := ⟨p, p.available.firstLegal, p.reward⟩ :: st.buffer }

def replayBufferStages (iface : PolyInterface) :
    List (StepStage (ReplayBufferState iface) iface DemoSite) :=
  [⟨.direct .valueHead .arriving, replayBufferDirectApply⟩,
   ⟨.direct .valueHead (.stored 0), replayBufferReplayApply⟩,
   ⟨.stateMaintenance .accounting, replayBufferAppendApply⟩]

def replayBufferAgent (iface : PolyInterface) : PolyAgent iface where
  Memory := ReplayBufferState iface
  initial := ⟨0, []⟩
  act st p :=
    (p.available.firstLegal, execStages (replayBufferStages iface) st p)
  legal _ p := p.available.firstLegal_allowed

theorem replayBufferAgent_execSound (iface : PolyInterface)
    (st : ReplayBufferState iface) (p : PolyPercept iface) :
    execStages (replayBufferStages iface) st p = ((replayBufferAgent iface).act st p).2 := rfl

theorem replayBufferAgent_trace_refutes_onceOnly (iface : PolyInterface) :
    ¬ OnceOnlyEvents (stageEvents (replayBufferStages iface)) :=
  stored_refutes_onceOnlyEvents (s := DemoSite.valueHead) (lag := 0) (by simp [stageEvents,
    replayBufferStages])

theorem replayBufferAgent_violates_bufferNonInterference (iface : PolyInterface) :
    ∃ (m₁ m₂ : (replayBufferAgent iface).Memory) (p : PolyPercept iface),
      m₁.learnedWeight = m₂.learnedWeight ∧
      ((replayBufferAgent iface).act m₁ p).2.learnedWeight ≠
        ((replayBufferAgent iface).act m₂ p).2.learnedWeight := by
  let p0 := rewardPercept iface Binary32.zero
  let p1 := rewardPercept iface Binary32.one
  refine ⟨⟨0, [⟨p0, p0.available.firstLegal, Binary32.zero⟩]⟩,
    ⟨0, [⟨p1, p1.available.firstLegal, Binary32.one⟩]⟩, p0, rfl, ?_⟩
  simp only [replayBufferAgent, execStages, replayBufferStages, replayBufferDirectApply,
    replayBufferReplayApply, replayBufferAppendApply, List.foldl_cons, List.foldl_nil,
    p0, rewardPercept, rewardBit_zero, rewardBit_one]
  omega

def replayBufferAsPendingPart (iface : PolyInterface) :
    MemoryPartition (ReplayBufferState iface) where
  Learned := Nat
  Credit := Unit
  Pending := List (StoredTransition iface)
  Auxiliary := Unit
  learned st := st.learnedWeight
  credit _ := ()
  pending st := st.buffer
  auxiliary _ := ()
  sealed m₁ m₂ hL _ hP _ := by
    cases m₁
    cases m₂
    simp only at hL hP
    subst hL
    subst hP
    rfl

theorem replayBufferAgent_not_pendingOverwrite (iface : PolyInterface)
    (Inv : (replayBufferAgent iface).Memory → Prop)
    (hInit : Inv (replayBufferAgent iface).initial)
    (hStep : ∀ m p, Inv m → Inv ((replayBufferAgent iface).act m p).2) :
    ¬ PendingMarkovOverwrite (replayBufferAgent iface) (replayBufferAsPendingPart iface) Inv := by
  rintro ⟨nextPending, hLaw⟩
  let p0 := rewardPercept iface Binary32.zero
  let m0 := (replayBufferAgent iface).initial
  let sA1 := ((replayBufferAgent iface).act m0 p0).2
  have hA1 : sA1 = ⟨0, [⟨p0, p0.available.firstLegal, Binary32.zero⟩]⟩ := by
    simp [sA1, m0, replayBufferAgent, execStages, replayBufferStages, replayBufferDirectApply,
      replayBufferReplayApply, replayBufferAppendApply, p0, rewardPercept, rewardBit_zero]
  have hInvA1 : Inv sA1 := hStep m0 p0 hInit
  have hPost0 : ((replayBufferAgent iface).act m0 p0).2.learnedWeight = 0 := by
    simp [m0, replayBufferAgent, execStages, replayBufferStages, replayBufferDirectApply,
      replayBufferReplayApply, replayBufferAppendApply, p0, rewardPercept, rewardBit_zero]
  have hPost1 : ((replayBufferAgent iface).act sA1 p0).2.learnedWeight = 0 := by
    simp [hA1, replayBufferAgent, execStages, replayBufferStages, replayBufferDirectApply,
      replayBufferReplayApply, replayBufferAppendApply, p0, rewardPercept, rewardBit_zero]
  have hSame : ((replayBufferAgent iface).act m0 p0).2.buffer =
      ((replayBufferAgent iface).act sA1 p0).2.buffer := by
    have h1 := hLaw m0 p0 hInit
    have h2 := hLaw sA1 p0 hInvA1
    change ((replayBufferAgent iface).act m0 p0).2.buffer =
      nextPending m0.learnedWeight ((replayBufferAgent iface).act m0 p0).2.learnedWeight ()
        p0 p0.available.firstLegal at h1
    change ((replayBufferAgent iface).act sA1 p0).2.buffer =
      nextPending sA1.learnedWeight ((replayBufferAgent iface).act sA1 p0).2.learnedWeight ()
        p0 p0.available.firstLegal at h2
    have hPre0 : m0.learnedWeight = 0 := rfl
    have hPre1 : sA1.learnedWeight = 0 := by rw [hA1]
    rw [hPost0] at h1
    rw [hPost1] at h2
    rw [hPre0] at h1
    rw [hPre1] at h2
    exact h1.trans h2.symm
  have hLen1 : ((replayBufferAgent iface).act m0 p0).2.buffer.length = 1 := by
    simp [m0, replayBufferAgent, execStages, replayBufferStages, replayBufferDirectApply,
      replayBufferReplayApply, replayBufferAppendApply]
  have hLen2 : ((replayBufferAgent iface).act sA1 p0).2.buffer.length = 2 := by
    simp [hA1, replayBufferAgent, execStages, replayBufferStages, replayBufferDirectApply,
      replayBufferReplayApply, replayBufferAppendApply]
  have hLenEq := congrArg List.length hSame
  omega

theorem replayBufferAgent_refuted_by_onceOnlyNoReplay (iface : PolyInterface) (Site : Type) :
    ¬ Nonempty (OnceOnlyNoReplay (replayBufferAgent iface)
      (replayBufferAsPendingPart iface) Site) := by
  rintro ⟨c⟩
  exact replayBufferAgent_not_pendingOverwrite iface c.Inv c.inv_init c.inv_step
    c.pending_overwrite

theorem replayBufferAgent_refuted_under_trivialPartition (iface : PolyInterface) (Site : Type) :
    ¬ Nonempty (OnceOnlyNoReplay (replayBufferAgent iface)
      (trivialAllLearnedPartition (ReplayBufferState iface)) Site) := by
  refine OnceOnlyNoReplay.not_of_unbounded_learned (fun st => st.buffer.length)
    (fun _ => rewardPercept iface Binary32.zero) (fun n => ⟨n, ?_⟩)
  have hStepLen : ∀ (st : ReplayBufferState iface) (p : PolyPercept iface),
      ((replayBufferAgent iface).act st p).2.buffer.length = st.buffer.length + 1 := by
    intro st p
    cases st with
    | mk w buf =>
      cases buf <;>
        simp [replayBufferAgent, execStages, replayBufferStages, replayBufferDirectApply,
          replayBufferReplayApply, replayBufferAppendApply]
  have hLen : ∀ k, (driven (replayBufferAgent iface)
      (fun _ => rewardPercept iface Binary32.zero) k).buffer.length = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (hStepLen _ _).trans (congrArg Nat.succ ih)
  change n ≤ (driven (replayBufferAgent iface)
    (fun _ => rewardPercept iface Binary32.zero) n).buffer.length
  rw [hLen n]

theorem replayBufferAgent_reachable_replays_lag1 (iface : PolyInterface) :
    let stream : Nat → PolyPercept iface := fun t =>
      if t = 0 then rewardPercept iface Binary32.one else rewardPercept iface Binary32.zero
    (driven (replayBufferAgent iface) stream 1).learnedWeight = 1 ∧
      (driven (replayBufferAgent iface) stream 2).learnedWeight = 2 := by
  intro stream
  have h0 : stream 0 = rewardPercept iface Binary32.one := rfl
  have h1 : stream 1 = rewardPercept iface Binary32.zero := rfl
  have hd1 : driven (replayBufferAgent iface) stream 1 =
      ⟨1, [⟨stream 0, (stream 0).available.firstLegal, Binary32.one⟩]⟩ := by
    change ((replayBufferAgent iface).act ⟨0, []⟩ (stream 0)).2 = _
    simp [replayBufferAgent, execStages, replayBufferStages, replayBufferDirectApply,
      replayBufferReplayApply, replayBufferAppendApply, h0, rewardPercept, rewardBit_one]
  refine ⟨by rw [hd1], ?_⟩
  change ((replayBufferAgent iface).act (driven (replayBufferAgent iface) stream 1)
    (stream 1)).2.learnedWeight = 2
  rw [hd1]
  simp [replayBufferAgent, execStages, replayBufferStages, replayBufferDirectApply,
    replayBufferReplayApply, replayBufferAppendApply, h1, rewardPercept, rewardBit_zero,
    rewardBit_one]

structure StickySlotState (iface : PolyInterface) where
  learnedWeight : Nat
  slot : Option (PolyPercept iface)
  deriving DecidableEq

def stickySlotReplayAgent (iface : PolyInterface) : PolyAgent iface where
  Memory := StickySlotState iface
  initial := ⟨0, none⟩
  act st p :=
    let r := rewardBit p.reward
    let nextW := match st.slot with
      | none => st.learnedWeight
      | some old => st.learnedWeight + rewardBit old.reward + r
    let nextSlot := match st.slot with
      | none => some p
      | some old => some old
    (p.available.firstLegal, ⟨nextW, nextSlot⟩)
  legal _ p := p.available.firstLegal_allowed

def stickySlotPartition (iface : PolyInterface) : MemoryPartition (StickySlotState iface) where
  Learned := Nat
  Credit := Unit
  Pending := Option (PolyPercept iface)
  Auxiliary := Unit
  learned st := st.learnedWeight
  credit _ := ()
  pending st := st.slot
  auxiliary _ := ()
  sealed m₁ m₂ hL _ hP _ := by
    cases m₁
    cases m₂
    simp only at hL hP
    subst hL
    subst hP
    rfl

theorem stickySlotReplay_not_pendingOverwrite (iface : PolyInterface)
    (Inv : StickySlotState iface → Prop)
    (hInit : Inv (stickySlotReplayAgent iface).initial)
    (hStep : ∀ m p, Inv m → Inv ((stickySlotReplayAgent iface).act m p).2) :
    ¬ PendingMarkovOverwrite (stickySlotReplayAgent iface) (stickySlotPartition iface) Inv := by
  rintro ⟨nextPending, hLaw⟩
  let p0 := rewardPercept iface Binary32.zero
  let p1 := rewardPercept iface Binary32.one
  let p2 := rewardPercept iface ⟨2⟩
  let m0 := (stickySlotReplayAgent iface).initial
  let mA := ((stickySlotReplayAgent iface).act m0 p1).2
  let mB := ((stickySlotReplayAgent iface).act m0 p2).2
  have hInvA : Inv mA := hStep _ _ hInit
  have hInvB : Inv mB := hStep _ _ hInit
  have hA : mA = ⟨0, some p1⟩ := rfl
  have hB : mB = ⟨0, some p2⟩ := rfl
  have hPostA : ((stickySlotReplayAgent iface).act mA p0).2.learnedWeight = 1 := by
    simp [hA, stickySlotReplayAgent, p0, p1, rewardPercept, rewardBit_zero, rewardBit_one]
  have hPostB : ((stickySlotReplayAgent iface).act mB p0).2.learnedWeight = 1 := by
    simp [hB, stickySlotReplayAgent, p0, p2, rewardPercept, rewardBit_zero, rewardBit_two]
  have h1 := hLaw mA p0 hInvA
  have h2 := hLaw mB p0 hInvB
  change ((stickySlotReplayAgent iface).act mA p0).2.slot =
    nextPending mA.learnedWeight ((stickySlotReplayAgent iface).act mA p0).2.learnedWeight ()
      p0 p0.available.firstLegal at h1
  change ((stickySlotReplayAgent iface).act mB p0).2.slot =
    nextPending mB.learnedWeight ((stickySlotReplayAgent iface).act mB p0).2.learnedWeight ()
      p0 p0.available.firstLegal at h2
  rw [hPostA] at h1
  rw [hPostB] at h2
  rw [hA] at h1
  rw [hB] at h2
  have hEq : (some p1 : Option (PolyPercept iface)) = some p2 := h1.trans h2.symm
  have hRew : p1.reward = p2.reward := congrArg PolyPercept.reward (Option.some.inj hEq)
  have hNe : (Binary32.one : Binary32) ≠ ⟨2⟩ := by decide
  exact hNe hRew

theorem stickySlotReplay_refuted_by_onceOnlyNoReplay (iface : PolyInterface) (Site : Type) :
    ¬ Nonempty (OnceOnlyNoReplay (stickySlotReplayAgent iface)
      (stickySlotPartition iface) Site) := by
  rintro ⟨c⟩
  exact stickySlotReplay_not_pendingOverwrite iface c.Inv c.inv_init c.inv_step
    c.pending_overwrite

theorem stickySlotReplay_refuted_under_trivialPartition (iface : PolyInterface) (Site : Type) :
    ¬ Nonempty (OnceOnlyNoReplay (stickySlotReplayAgent iface)
      (trivialAllLearnedPartition (StickySlotState iface)) Site) := by
  refine OnceOnlyNoReplay.not_of_unbounded_learned (fun st => st.learnedWeight)
    (fun _ => rewardPercept iface Binary32.one) (fun n => ⟨n + 1, ?_⟩)
  have hStep : ∀ (st : StickySlotState iface),
      st.slot = some (rewardPercept iface Binary32.one) →
      ((stickySlotReplayAgent iface).act st (rewardPercept iface Binary32.one)).2.slot =
        some (rewardPercept iface Binary32.one) ∧
      st.learnedWeight + 1 ≤
        ((stickySlotReplayAgent iface).act st
          (rewardPercept iface Binary32.one)).2.learnedWeight := by
    intro st hSlot
    cases st with
    | mk w slot =>
      dsimp only at hSlot
      subst hSlot
      simp only [stickySlotReplayAgent, rewardPercept, rewardBit_one]
      exact ⟨trivial, by omega⟩
  have hGrow : ∀ k,
      (driven (stickySlotReplayAgent iface)
        (fun _ => rewardPercept iface Binary32.one) (k + 1)).slot =
        some (rewardPercept iface Binary32.one) ∧
      k ≤ (driven (stickySlotReplayAgent iface)
        (fun _ => rewardPercept iface Binary32.one) (k + 1)).learnedWeight := by
    intro k
    induction k with
    | zero =>
      refine ⟨rfl, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨hSlot, hLe⟩ := ih
      have hNext := hStep _ hSlot
      exact ⟨hNext.1, Nat.le_trans (Nat.succ_le_succ hLe) hNext.2⟩
  change n ≤ (driven (stickySlotReplayAgent iface)
    (fun _ => rewardPercept iface Binary32.one) (n + 1)).learnedWeight
  exact (hGrow n).2

structure AuxHiddenReplayState (iface : PolyInterface) where
  pending : Option (PolyPercept iface)
  hiddenLog : List (PolyPercept iface)

def legalOrFallback {maxActions : Word.Count} (mask : ActionMask maxActions)
    (a : Fin maxActions.word.toNat) : Fin maxActions.word.toNat :=
  if mask.allowed[a] = true then a else mask.firstLegal

theorem legalOrFallback_allowed {maxActions : Word.Count} (mask : ActionMask maxActions)
    (a : Fin maxActions.word.toNat) :
    mask.allowed[legalOrFallback mask a] = true := by
  unfold legalOrFallback
  split
  · assumption
  · exact mask.firstLegal_allowed

def auxHiddenReplayAgent (iface : PolyInterface) (hTwo : 2 ≤ iface.maxActions.word.toNat) :
    PolyAgent iface where
  Memory := AuxHiddenReplayState iface
  initial := ⟨none, []⟩
  act st p :=
    if rewardBit p.reward = 1 then
      (legalOrFallback p.available ⟨0, iface.maxActions.positive⟩,
        ⟨some p, p :: st.hiddenLog⟩)
    else
      match st.hiddenLog with
      | [] =>
        (legalOrFallback p.available ⟨0, iface.maxActions.positive⟩, ⟨some p, []⟩)
      | _ :: rest =>
        (legalOrFallback p.available ⟨1, by omega⟩, ⟨some p, rest⟩)
  legal st p := by
    dsimp only [PolyAction.Legal]
    split
    · exact legalOrFallback_allowed p.available _
    · cases st.hiddenLog with
      | nil => exact legalOrFallback_allowed p.available _
      | cons _ _ => exact legalOrFallback_allowed p.available _

def auxHiddenReplayPartition (iface : PolyInterface) :
    MemoryPartition (AuxHiddenReplayState iface) where
  Learned := Unit
  Credit := Unit
  Pending := Option (PolyPercept iface)
  Auxiliary := List (PolyPercept iface)
  learned _ := ()
  credit _ := ()
  pending st := st.pending
  auxiliary st := st.hiddenLog
  sealed m₁ m₂ _ _ hP hA := by
    cases m₁; cases m₂
    cases hP; cases hA
    rfl

private theorem auxHiddenReplay_push_len (iface : PolyInterface)
    (hTwo : 2 ≤ iface.maxActions.word.toNat) :
    ∀ k : Nat,
      (driven (auxHiddenReplayAgent iface hTwo)
        (fun _ => rewardPercept iface Binary32.one) k).hiddenLog.length = k
  | 0 => rfl
  | k + 1 => by
    change ((auxHiddenReplayAgent iface hTwo).act _
      (rewardPercept iface Binary32.one)).2.hiddenLog.length = k + 1
    simp only [auxHiddenReplayAgent, rewardPercept, rewardBit_one, ↓reduceIte, List.length_cons]
    exact congrArg Nat.succ (auxHiddenReplay_push_len iface hTwo k)

private theorem auxHiddenReplay_pop_len (iface : PolyInterface)
    (hTwo : 2 ≤ iface.maxActions.word.toNat) (m : AuxHiddenReplayState iface) :
    ∀ k : Nat,
      (driven ((auxHiddenReplayAgent iface hTwo).resume m)
        (fun _ => rewardPercept iface Binary32.zero) k).hiddenLog.length =
        m.hiddenLog.length - k
  | 0 => rfl
  | k + 1 => by
    have ih := auxHiddenReplay_pop_len iface hTwo m k
    let st := driven ((auxHiddenReplayAgent iface hTwo).resume m)
      (fun _ => rewardPercept iface Binary32.zero) k
    change ((auxHiddenReplayAgent iface hTwo).act st
      (rewardPercept iface Binary32.zero)).2.hiddenLog.length = _
    simp only [auxHiddenReplayAgent, rewardPercept, rewardBit_zero, Nat.zero_ne_one, ↓reduceIte]
    cases hL : st.hiddenLog with
    | nil =>
      rw [hL] at ih
      simp only [List.length_nil] at ih ⊢
      omega
    | cons hd tl =>
      rw [hL] at ih
      simp only [List.length_cons] at ih ⊢
      omega

private theorem auxHiddenReplay_pop_response (iface : PolyInterface)
    (hTwo : 2 ≤ iface.maxActions.word.toNat) (m : AuxHiddenReplayState iface) (k : Nat) :
    (response ((auxHiddenReplayAgent iface hTwo).resume m)
      (fun _ => rewardPercept iface Binary32.zero) k).val =
      if k < m.hiddenLog.length then 1 else 0 := by
  have hLen := auxHiddenReplay_pop_len iface hTwo m k
  let st := driven ((auxHiddenReplayAgent iface hTwo).resume m)
    (fun _ => rewardPercept iface Binary32.zero) k
  change ((auxHiddenReplayAgent iface hTwo).act st (rewardPercept iface Binary32.zero)).1.val = _
  simp only [auxHiddenReplayAgent, rewardPercept, rewardBit_zero, Nat.zero_ne_one, ↓reduceIte]
  cases hL : st.hiddenLog with
  | nil =>
    rw [hL] at hLen
    simp only [List.length_nil] at hLen
    have hGe : ¬ k < m.hiddenLog.length := by omega
    simp only [legalOrFallback, ActionMask.all, Fin.getElem_fin,
      Vector.getElem_replicate, ↓reduceIte, hGe]
  | cons hd tl =>
    rw [hL] at hLen
    simp only [List.length_cons] at hLen
    have hLt : k < m.hiddenLog.length := by omega
    simp only [legalOrFallback, ActionMask.all, Fin.getElem_fin,
      Vector.getElem_replicate, ↓reduceIte, hLt]

theorem auxHiddenReplayAgent_refuted_by_onceOnlyNoReplay (iface : PolyInterface)
    (hTwo : 2 ≤ iface.maxActions.word.toNat) (Site : Type) :
    ¬ Nonempty (OnceOnlyNoReplay (auxHiddenReplayAgent iface hTwo)
      (auxHiddenReplayPartition iface) Site) := by
  rintro ⟨c⟩
  obtain ⟨Q, quot, states, hMem, hCongr, _⟩ := c.finite_quotient
  let n := states.length + 1
  let stateAtPush : Fin n → AuxHiddenReplayState iface := fun k =>
    driven (auxHiddenReplayAgent iface hTwo) (fun _ => rewardPercept iface Binary32.one) k.val
  have hInvPush : ∀ k : Fin n, c.Inv (stateAtPush k) := fun k =>
    c.inv_driven (fun _ => rewardPercept iface Binary32.one) k.val
  obtain ⟨i, j, hNe, hQEq⟩ := pigeonhole_list states n (fun k => quot (stateAtPush k))
    (Nat.lt_succ_self _) (fun k => hMem _ (hInvPush k))
  have hValNe : i.val ≠ j.val := fun h => hNe (Fin.ext h)
  have hLi : (stateAtPush i).hiddenLog.length = i.val := auxHiddenReplay_push_len iface hTwo i.val
  have hLj : (stateAtPush j).hiddenLog.length = j.val := auxHiddenReplay_push_len iface hTwo j.val
  let probe := min i.val j.val
  have hResp := (driven_quot_congr (auxHiddenReplayAgent iface hTwo) c.Inv quot c.inv_step hCongr
    (stateAtPush i) (stateAtPush j) (hInvPush i) (hInvPush j) hQEq
    (fun _ => rewardPercept iface Binary32.zero) probe).2.2.2
  have hValEq := congrArg Fin.val hResp
  rw [auxHiddenReplay_pop_response iface hTwo (stateAtPush i) probe,
    auxHiddenReplay_pop_response iface hTwo (stateAtPush j) probe, hLi, hLj] at hValEq
  by_cases hLt : i.val < j.val
  · have hP : probe = i.val := Nat.min_eq_left (Nat.le_of_lt hLt)
    rw [hP] at hValEq
    simp only [Nat.lt_irrefl, hLt, ↓reduceIte] at hValEq
    exact Nat.zero_ne_one hValEq
  · have hGt : j.val < i.val := by omega
    have hP : probe = j.val := Nat.min_eq_right (Nat.le_of_lt hGt)
    rw [hP] at hValEq
    simp only [Nat.lt_irrefl, hGt, ↓reduceIte] at hValEq
    exact Nat.one_ne_zero hValEq

structure BoundedRingReplayState (iface : PolyInterface) where
  slot0 : Option (PolyPercept iface)
  slot1 : Option (PolyPercept iface)

def boundedRingReplayAgent (iface : PolyInterface) : PolyAgent iface where
  Memory := BoundedRingReplayState iface
  initial := ⟨none, none⟩
  act st p := (p.available.firstLegal, ⟨some p, st.slot0⟩)
  legal _ p := p.available.firstLegal_allowed

def boundedRingReplayPartition (iface : PolyInterface) :
    MemoryPartition (BoundedRingReplayState iface) where
  Learned := Option (PolyPercept iface)
  Credit := Unit
  Pending := Option (PolyPercept iface)
  Auxiliary := Unit
  learned st := st.slot1
  credit _ := ()
  pending st := st.slot0
  auxiliary _ := ()
  sealed m₁ m₂ hL _ hP _ := by
    cases m₁; cases m₂
    cases hL; cases hP
    rfl

theorem boundedRingReplayAgent_refuted_by_strictOnceOnly (iface : PolyInterface) (Site : Type) :
    ¬ Nonempty (StrictOnceOnlyNoReplay (boundedRingReplayAgent iface)
      (boundedRingReplayPartition iface) Site) := by
  rintro ⟨c⟩
  exact not_noRawPerceptRecall_of_decoder (boundedRingReplayAgent iface)
    (boundedRingReplayPartition iface) c.Inv (boundedRingReplayAgent iface).initial c.inv_init
    1 (fun _ => rewardPercept iface Binary32.zero) id (fun _ => rfl) c.no_raw_recall

structure SmuggledPendingState (iface : PolyInterface) where
  pending : Option (PolyPercept iface)
  smuggled : Option (PolyPercept iface)

def smuggledPendingAgent (iface : PolyInterface) : PolyAgent iface where
  Memory := SmuggledPendingState iface
  initial := ⟨none, none⟩
  act st p := (p.available.firstLegal, ⟨some p, st.pending⟩)
  legal _ p := p.available.firstLegal_allowed

def smuggledPendingPartition (iface : PolyInterface) :
    MemoryPartition (SmuggledPendingState iface) where
  Learned := Option (PolyPercept iface)
  Credit := Unit
  Pending := Option (PolyPercept iface)
  Auxiliary := Unit
  learned st := st.smuggled
  credit _ := ()
  pending st := st.pending
  auxiliary _ := ()
  sealed m₁ m₂ hL _ hP _ := by
    cases m₁; cases m₂
    cases hL; cases hP
    rfl

theorem smuggledPendingAgent_pendingOverwrite (iface : PolyInterface) :
    PendingPreStepOverwrite (smuggledPendingAgent iface) (smuggledPendingPartition iface)
      (fun _ => True) :=
  ⟨fun _ _ p _ => some p, fun _ _ _ => rfl⟩

theorem smuggledPendingAgent_refuted_by_strictOnceOnly (iface : PolyInterface) (Site : Type) :
    ¬ Nonempty (StrictOnceOnlyNoReplay (smuggledPendingAgent iface)
      (smuggledPendingPartition iface) Site) := by
  rintro ⟨c⟩
  exact not_noRawPerceptRecall_of_decoder (smuggledPendingAgent iface)
    (smuggledPendingPartition iface) c.Inv (smuggledPendingAgent iface).initial c.inv_init
    1 (fun _ => rewardPercept iface Binary32.zero) id (fun _ => rfl) c.no_raw_recall

structure SanitizedHiddenLogState where
  pending : Option Binary32
  sanitizedLog : List Binary32

def sanitizedHiddenLogAgent (iface : PolyInterface) : PolyAgent iface where
  Memory := SanitizedHiddenLogState
  initial := ⟨none, []⟩
  act st p :=
    let r := if p.reward.isNaN then Binary32.zero else p.reward
    (p.available.firstLegal, ⟨some r, r :: st.sanitizedLog⟩)
  legal _ p := p.available.firstLegal_allowed

def sanitizedHiddenLogPartition : MemoryPartition SanitizedHiddenLogState where
  Learned := List Binary32
  Credit := Unit
  Pending := Option Binary32
  Auxiliary := Unit
  learned st := st.sanitizedLog
  credit _ := ()
  pending st := st.pending
  auxiliary _ := ()
  sealed m₁ m₂ hL _ hP _ := by
    cases m₁; cases m₂
    cases hL; cases hP
    rfl

theorem sanitizedHiddenLogAgent_refuted_by_onceOnlyNoReplay (iface : PolyInterface) (Site : Type) :
    ¬ Nonempty (OnceOnlyNoReplay (sanitizedHiddenLogAgent iface)
      sanitizedHiddenLogPartition Site) := by
  refine OnceOnlyNoReplay.not_of_unbounded_learned List.length
    (fun _ => rewardPercept iface Binary32.zero) (fun n => ⟨n, ?_⟩)
  have hLen : ∀ k, (driven (sanitizedHiddenLogAgent iface)
      (fun _ => rewardPercept iface Binary32.zero) k).sanitizedLog.length = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      let prev : SanitizedHiddenLogState :=
        driven (sanitizedHiddenLogAgent iface) (fun _ => rewardPercept iface Binary32.zero) k
      change ((sanitizedHiddenLogAgent iface).act prev
        (rewardPercept iface Binary32.zero)).2.sanitizedLog.length = k + 1
      simp only [sanitizedHiddenLogAgent, List.length_cons]
      exact congrArg Nat.succ ih
  change n ≤ (driven (sanitizedHiddenLogAgent iface)
    (fun _ => rewardPercept iface Binary32.zero) n).sanitizedLog.length
  rw [hLen n]

theorem sanitizedHiddenLogAgent_refuted_under_trivialPartition (iface : PolyInterface)
    (Site : Type) :
    ¬ Nonempty (OnceOnlyNoReplay (sanitizedHiddenLogAgent iface)
      (trivialAllLearnedPartition SanitizedHiddenLogState) Site) := by
  refine OnceOnlyNoReplay.not_of_unbounded_learned (fun st => st.sanitizedLog.length)
    (fun _ => rewardPercept iface Binary32.zero) (fun n => ⟨n, ?_⟩)
  have hLen : ∀ k, (driven (sanitizedHiddenLogAgent iface)
      (fun _ => rewardPercept iface Binary32.zero) k).sanitizedLog.length = k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      let prev : SanitizedHiddenLogState :=
        driven (sanitizedHiddenLogAgent iface) (fun _ => rewardPercept iface Binary32.zero) k
      change ((sanitizedHiddenLogAgent iface).act prev
        (rewardPercept iface Binary32.zero)).2.sanitizedLog.length = k + 1
      simp only [sanitizedHiddenLogAgent, List.length_cons]
      exact congrArg Nat.succ ih
  change n ≤ (driven (sanitizedHiddenLogAgent iface)
    (fun _ => rewardPercept iface Binary32.zero) n).sanitizedLog.length
  rw [hLen n]

structure FixedWindowState where
  frozenWeight : Bool
  recentBit : Bool
  deriving DecidableEq, Repr

def fixedWeightWindowAgent (iface : PolyInterface) : PolyAgent iface where
  Memory := FixedWindowState
  initial := ⟨false, false⟩
  act st p :=
    let desired : PolyAction iface :=
      if h : 2 ≤ iface.maxActions.word.toNat then
        if st.recentBit then ⟨1, by omega⟩ else ⟨0, iface.maxActions.positive⟩
      else
        ⟨0, iface.maxActions.positive⟩
    (legalOrFallback p.available desired, ⟨st.frozenWeight, decide (rewardBit p.reward = 1)⟩)
  legal _ p := legalOrFallback_allowed p.available _

def fixedWeightWindowPartition : MemoryPartition FixedWindowState where
  Learned := Bool
  Credit := Unit
  Pending := Unit
  Auxiliary := Bool
  learned st := st.frozenWeight
  credit _ := ()
  pending _ := ()
  auxiliary st := st.recentBit
  sealed m₁ m₂ hL _ _ hA := by
    cases m₁; cases m₂
    simp only at hL hA
    subst hL; subst hA
    rfl

theorem fixedWeightWindowPartition_nonVacuous :
    NonVacuousLearnedPartition fixedWeightWindowPartition :=
  ⟨⟨false, false⟩, ⟨true, false⟩, Bool.false_ne_true⟩

theorem fixedWeightWindowAgent_counterfactuallyFrozen (iface : PolyInterface)
    (m : FixedWindowState) :
    PolyCounterfactuallyFrozen (fixedWeightWindowAgent iface) fixedWeightWindowPartition m := by
  intro percepts later
  induction later with
  | zero => rfl
  | succ later ih => exact ih

theorem fixedWeightWindowAgent_not_allMemoryFrozen (iface : PolyInterface)
    (m : FixedWindowState) :
    ¬ PolyAllMemoryFrozen (fixedWeightWindowAgent iface) m := by
  rintro ⟨advance, hAdv⟩
  have h0 := hAdv (fun _ => rewardPercept iface Binary32.zero) 1
  have h1 := hAdv (fun _ => rewardPercept iface Binary32.one) 1
  have hEq : (driven ((fixedWeightWindowAgent iface).resume m)
      (fun _ => rewardPercept iface Binary32.zero) 1).recentBit =
    (driven ((fixedWeightWindowAgent iface).resume m)
      (fun _ => rewardPercept iface Binary32.one) 1).recentBit :=
    congrArg FixedWindowState.recentBit (h0.trans h1.symm)
  simp only [driven, PolyAgent.resume, fixedWeightWindowAgent, rewardPercept, rewardBit_zero,
    rewardBit_one, Nat.zero_ne_one, decide_false, decide_true] at hEq
  exact Bool.false_ne_true hEq

theorem fixedWeightWindowAgent_not_experienceFree (iface : PolyInterface)
    (hTwo : 2 ≤ iface.maxActions.word.toNat) :
    ¬ PolyExperienceFree (fixedWeightWindowAgent iface) := by
  rintro ⟨policy, hPol⟩
  let p0 := rewardPercept iface Binary32.zero
  let p1 := rewardPercept iface Binary32.one
  let s0 : Nat → PolyPercept iface := fun _ => p0
  let s1 : Nat → PolyPercept iface := fun t => if t = 0 then p1 else p0
  have hA := hPol s0 1
  have hB := hPol s1 1
  have hEq : (response (fixedWeightWindowAgent iface) s0 1).val =
      (response (fixedWeightWindowAgent iface) s1 1).val := by
    have hP : s0 1 = s1 1 := rfl
    rw [hA, hB, hP]
  simp only [response, driven, fixedWeightWindowAgent, legalOrFallback, s0, s1, p0, p1,
    rewardPercept, rewardBit_zero, rewardBit_one, hTwo, ActionMask.all, Fin.getElem_fin,
    Vector.getElem_replicate, ↓reduceIte, Nat.zero_ne_one, Nat.one_ne_zero,
    decide_false, decide_true, Bool.false_eq_true] at hEq
  exact Nat.zero_ne_one hEq

private def allFixedWindowStates : List FixedWindowState :=
  [⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩]

private theorem mem_allFixedWindowStates (st : FixedWindowState) : st ∈ allFixedWindowStates := by
  cases st with
  | mk b1 b2 => cases b1 <;> cases b2 <;> decide

theorem fixedWeightWindowAgent_finiteQuotient (iface : PolyInterface) :
    FiniteBehavioralQuotient (fixedWeightWindowAgent iface)
      fixedWeightWindowPartition (fun _ => True) :=
  ⟨FixedWindowState, id, allFixedWindowStates, fun m _ => mem_allFixedWindowStates m,
    fun _ _ _ _ _ hEq => by subst hEq; exact ⟨rfl, rfl⟩,
    fun _ _ _ _ hEq => by subst hEq; exact ⟨rfl, rfl, rfl⟩⟩

def fixedWeightWindowAgent_strictOnceOnly (iface : PolyInterface) :
    StrictOnceOnlyNoReplay (fixedWeightWindowAgent iface) fixedWeightWindowPartition DemoSite where
  Inv _ := True
  inv_init := trivial
  inv_step _ _ _ := trivial
  stages :=
    [⟨.stateMaintenance .accounting, fun st p => ((fixedWeightWindowAgent iface).act st p).2⟩]
  exec_sound _ _ _ := rfl
  stages_sound st hMem := by
    rw [List.mem_singleton] at hMem
    subst hMem
    refine ⟨fun _ _ _ => trivial, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  onceOnly := by
    refine ⟨fun _ _ hM => by simp [stageEvents] at hM, ?_⟩
    exact List.nodup_nil
  noReset := by simp [NoAgentReset, stageEvents]
  pending_overwrite := ⟨fun _ _ _ _ _ => (), fun _ _ _ => rfl⟩
  finite_quotient := fixedWeightWindowAgent_finiteQuotient iface
  no_raw_recall := noRawPerceptRecall_of_step_collision (fixedWeightWindowAgent iface)
    fixedWeightWindowPartition (fun _ => True) fun m _ =>
      ⟨rewardPercept iface Binary32.one, rewardPercept iface ⟨2⟩,
        rewardPercept_one_ne_two iface, by
        simp [fixedWeightWindowAgent, rewardPercept, rewardBit_one, rewardBit_two]⟩

def externalInjectAct (iface : PolyInterface) (w : Nat) (p : PolyPercept iface)
    (extDatum : Binary32) : PolyAction iface × Nat :=
  (p.available.firstLegal, w + rewardBit p.reward + rewardBit extDatum)

def StreamDetermined {iface : PolyInterface} {M Ext : Type}
    (step : M → PolyPercept iface → Ext → PolyAction iface × M) : Prop :=
  ∃ pureStep : M → PolyPercept iface → PolyAction iface × M,
    ∀ m p ext, step m p ext = pureStep m p

theorem externalInjectAct_not_streamDetermined (iface : PolyInterface) :
    ¬ StreamDetermined (externalInjectAct iface) := by
  rintro ⟨pureStep, hPure⟩
  let p0 := rewardPercept iface Binary32.zero
  have h0 := hPure 0 p0 Binary32.zero
  have h1 := hPure 0 p0 Binary32.one
  have hEq : (externalInjectAct iface 0 p0 Binary32.zero).2 =
      (externalInjectAct iface 0 p0 Binary32.one).2 :=
    congrArg Prod.snd (h0.trans h1.symm)
  simp only [externalInjectAct, p0, rewardPercept, rewardBit_zero, rewardBit_one] at hEq
  omega

theorem externalInjectAct_no_onceOnlyNoReplay (iface : PolyInterface) (Site : Type) :
    ¬ ∃ (agent : PolyAgent iface) (part : MemoryPartition agent.Memory)
        (_ : OnceOnlyNoReplay agent part Site)
        (embed : Nat → agent.Memory) (proj : agent.Memory → Nat),
        ∀ m p ext, proj (agent.act (embed m) p).2 = (externalInjectAct iface m p ext).2 := by
  rintro ⟨agent, _, _, embed, proj, hSim⟩
  let p0 := rewardPercept iface Binary32.zero
  have h0 := hSim 0 p0 Binary32.zero
  have h1 := hSim 0 p0 Binary32.one
  have hEq : (externalInjectAct iface 0 p0 Binary32.zero).2 =
      (externalInjectAct iface 0 p0 Binary32.one).2 := h0.symm.trans h1
  simp only [externalInjectAct, p0, rewardPercept, rewardBit_zero, rewardBit_one] at hEq
  omega

structure ExternalDatasetState where
  learnedWeight : Nat
  externalDataset : List Binary32
  deriving DecidableEq

def externalDatasetDirectApply (st : ExternalDatasetState) {iface : PolyInterface}
    (p : PolyPercept iface) : ExternalDatasetState :=
  { st with learnedWeight := st.learnedWeight + rewardBit p.reward }

def externalDatasetInjectApply (st : ExternalDatasetState) {iface : PolyInterface}
    (_p : PolyPercept iface) : ExternalDatasetState :=
  match st.externalDataset with
  | [] => st
  | ext :: rest => { learnedWeight := st.learnedWeight + rewardBit ext, externalDataset := rest }

def externalDatasetStages (iface : PolyInterface) :
    List (StepStage ExternalDatasetState iface DemoSite) :=
  [⟨.direct .valueHead .arriving, fun st p => externalDatasetDirectApply st p⟩,
   ⟨.direct .valueHead .external, fun st p => externalDatasetInjectApply st p⟩]

def externalDatasetAgent (iface : PolyInterface) (dataset : List Binary32) :
    PolyAgent iface where
  Memory := ExternalDatasetState
  initial := ⟨0, dataset⟩
  act st p := (p.available.firstLegal, execStages (externalDatasetStages iface) st p)
  legal _ p := p.available.firstLegal_allowed

theorem externalDatasetAgent_execSound (iface : PolyInterface) (dataset : List Binary32)
    (st : ExternalDatasetState) (p : PolyPercept iface) :
    execStages (externalDatasetStages iface) st p =
      ((externalDatasetAgent iface dataset).act st p).2 := rfl

theorem externalDatasetAgent_trace_refutes_onceOnly (iface : PolyInterface) :
    ¬ OnceOnlyEvents (stageEvents (externalDatasetStages iface)) :=
  external_refutes_onceOnlyEvents (s := DemoSite.valueHead) (by simp [stageEvents,
    externalDatasetStages])

theorem externalDatasetAgent_violates_nonInterference (iface : PolyInterface) :
    ∃ (m₁ m₂ : ExternalDatasetState) (p : PolyPercept iface),
      m₁.learnedWeight = m₂.learnedWeight ∧
      ((externalDatasetAgent iface []).act m₁ p).2.learnedWeight ≠
        ((externalDatasetAgent iface []).act m₂ p).2.learnedWeight := by
  let p0 := rewardPercept iface Binary32.zero
  refine ⟨⟨0, [Binary32.zero]⟩, ⟨0, [Binary32.one]⟩, p0, rfl, ?_⟩
  simp only [externalDatasetAgent, execStages, externalDatasetStages, externalDatasetDirectApply,
    externalDatasetInjectApply, List.foldl_cons, List.foldl_nil, p0, rewardPercept,
    rewardBit_zero, rewardBit_one]
  omega

def externalDatasetAsPendingPart : MemoryPartition ExternalDatasetState where
  Learned := Nat
  Credit := Unit
  Pending := List Binary32
  Auxiliary := Unit
  learned st := st.learnedWeight
  credit _ := ()
  pending st := st.externalDataset
  auxiliary _ := ()
  sealed m₁ m₂ hL _ hP _ := by
    cases m₁
    cases m₂
    simp only at hL hP
    subst hL
    subst hP
    rfl

def sampleExternalBatch : List Binary32 :=
  [Binary32.zero, Binary32.zero, Binary32.one]

theorem externalDatasetAgent_not_pendingOverwrite (iface : PolyInterface)
    (Inv : ExternalDatasetState → Prop)
    (hInit : Inv (externalDatasetAgent iface sampleExternalBatch).initial)
    (hStep : ∀ m p, Inv m → Inv ((externalDatasetAgent iface sampleExternalBatch).act m p).2) :
    ¬ PendingMarkovOverwrite (externalDatasetAgent iface sampleExternalBatch)
        externalDatasetAsPendingPart Inv := by
  rintro ⟨nextPending, hLaw⟩
  let p0 := rewardPercept iface Binary32.zero
  let m0 := (externalDatasetAgent iface sampleExternalBatch).initial
  let m1 := ((externalDatasetAgent iface sampleExternalBatch).act m0 p0).2
  have hm1 : m1 = ⟨0, [Binary32.zero, Binary32.one]⟩ := by
    simp [m1, m0, sampleExternalBatch, externalDatasetAgent, execStages, externalDatasetStages,
      externalDatasetDirectApply, externalDatasetInjectApply, p0, rewardPercept, rewardBit_zero]
  have hPost0 : ((externalDatasetAgent iface sampleExternalBatch).act m0 p0).2.learnedWeight = 0 :=
    congrArg ExternalDatasetState.learnedWeight hm1
  have hPost1 : ((externalDatasetAgent iface sampleExternalBatch).act m1 p0).2.learnedWeight = 0 :=
    by
      simp [hm1, externalDatasetAgent, execStages, externalDatasetStages,
        externalDatasetDirectApply, externalDatasetInjectApply, p0, rewardPercept, rewardBit_zero]
  have h1 := hLaw m0 p0 hInit
  have h2 := hLaw m1 p0 (hStep _ _ hInit)
  change ((externalDatasetAgent iface sampleExternalBatch).act m0 p0).2.externalDataset =
    nextPending m0.learnedWeight
      ((externalDatasetAgent iface sampleExternalBatch).act m0 p0).2.learnedWeight ()
      p0 p0.available.firstLegal at h1
  change ((externalDatasetAgent iface sampleExternalBatch).act m1 p0).2.externalDataset =
    nextPending m1.learnedWeight
      ((externalDatasetAgent iface sampleExternalBatch).act m1 p0).2.learnedWeight ()
      p0 p0.available.firstLegal at h2
  rw [hPost0] at h1
  rw [hPost1] at h2
  have hPre0 : m0.learnedWeight = 0 := rfl
  have hPre1 : m1.learnedWeight = 0 := by rw [hm1]
  rw [hPre0] at h1
  rw [hPre1] at h2
  have hEq :
      ((externalDatasetAgent iface sampleExternalBatch).act m0 p0).2.externalDataset =
      ((externalDatasetAgent iface sampleExternalBatch).act m1 p0).2.externalDataset :=
    h1.trans h2.symm
  have hD0 : ((externalDatasetAgent iface sampleExternalBatch).act m0 p0).2.externalDataset =
      [Binary32.zero, Binary32.one] := by
    exact congrArg ExternalDatasetState.externalDataset hm1
  have hD1 : ((externalDatasetAgent iface sampleExternalBatch).act m1 p0).2.externalDataset =
      [Binary32.one] := by
    simp [hm1, externalDatasetAgent, execStages, externalDatasetStages,
      externalDatasetDirectApply, externalDatasetInjectApply]
  rw [hD0, hD1] at hEq
  cases hEq

theorem externalDatasetAgent_refuted_by_onceOnlyNoReplay (iface : PolyInterface) (Site : Type) :
    ¬ Nonempty (OnceOnlyNoReplay (externalDatasetAgent iface sampleExternalBatch)
      externalDatasetAsPendingPart Site) := by
  rintro ⟨c⟩
  exact externalDatasetAgent_not_pendingOverwrite iface c.Inv c.inv_init c.inv_step
    c.pending_overwrite

def doubleLearnStages (iface : PolyInterface) :
    List (StepStage Nat iface DemoSite) :=
  [⟨.direct .valueHead .arriving, fun w p => w + rewardBit p.reward⟩,
   ⟨.direct .valueHead .arriving, fun w p => w + rewardBit p.reward⟩]

theorem doubleLearn_refutes_onceOnly (iface : PolyInterface) :
    ¬ OnceOnlyEvents (stageEvents (doubleLearnStages iface)) :=
  duplicate_direct_refutes_onceOnlyEvents DemoSite.valueHead .arriving .arriving []

structure LearnedModelBackup (Learned Query Outcome : Type) where
  predict : Learned → Query → Outcome
  backup : Learned → Query → Outcome → Learned

def LearnedModelBackup.step {Learned Query Outcome : Type}
    (b : LearnedModelBackup Learned Query Outcome) (l : Learned) (q : Query) : Learned :=
  b.backup l q (b.predict l q)

structure CompactModel where
  predictedReward : Fin 2
  predictedNextBucket : Fin 256
  updatesSeen : Fin 256
  deriving DecidableEq, Repr

structure OnlinePlannerState where
  valueEstimate : Fin 256
  model : CompactModel
  lastQueryBucket : Fin 256
  backupsExecuted : Nat
  deriving DecidableEq, Repr

def compactModelBackup :
    LearnedModelBackup (Fin 256 × CompactModel) (Fin 256) (Fin 2 × Fin 256) where
  predict l q :=
    (l.2.predictedReward,
      ⟨(l.2.predictedNextBucket.val + q.val) % 256, Nat.mod_lt _ (by decide)⟩)
  backup l _ outcome :=
    (⟨(l.1.val + outcome.1.val + outcome.2.val) % 256, Nat.mod_lt _ (by decide)⟩, l.2)

def onlinePlannerDirectApply {iface : PolyInterface} (st : OnlinePlannerState)
    (p : PolyPercept iface) : OnlinePlannerState :=
  let r : Fin 2 := ⟨rewardBit p.reward, by unfold rewardBit; split <;> decide⟩
  let bucket : Fin 256 := ⟨p.obs.tokens.length % 256, Nat.mod_lt _ (by decide)⟩
  { st with
    valueEstimate := ⟨(st.valueEstimate.val + r.val) % 256, Nat.mod_lt _ (by decide)⟩
    model :=
      { predictedReward := r
        predictedNextBucket := bucket
        updatesSeen := ⟨(st.model.updatesSeen.val + 1) % 256, Nat.mod_lt _ (by decide)⟩ } }

def onlinePlannerQueryUpdate {iface : PolyInterface} (st : OnlinePlannerState)
    (p : PolyPercept iface) : OnlinePlannerState :=
  { st with lastQueryBucket := ⟨p.obs.tokens.length % 256, Nat.mod_lt _ (by decide)⟩ }

def onlinePlannerBackupApply {iface : PolyInterface} (st : OnlinePlannerState)
    (_p : PolyPercept iface) : OnlinePlannerState :=
  let updated := compactModelBackup.step (st.valueEstimate, st.model) st.lastQueryBucket
  { st with
    valueEstimate := updated.1
    model := updated.2
    backupsExecuted := st.backupsExecuted + 1 }

def onlinePlannerPlanStages (iface : PolyInterface) (planSteps : Nat) :
    List (StepStage OnlinePlannerState iface DemoSite) :=
  List.replicate planSteps ⟨.modelPlan .valueBackup .searchControlState, onlinePlannerBackupApply⟩

def onlinePlannerStages (iface : PolyInterface) (planSteps : Nat) :
    List (StepStage OnlinePlannerState iface DemoSite) :=
  [⟨.direct .modelAndValue .arriving, onlinePlannerDirectApply⟩,
   ⟨.stateMaintenance .searchControlQuery, onlinePlannerQueryUpdate⟩] ++
    onlinePlannerPlanStages iface planSteps

def onlineModelPlannerAgent (iface : PolyInterface) (planSteps : Nat) : PolyAgent iface where
  Memory := OnlinePlannerState
  initial :=
    ⟨⟨0, by decide⟩,
      ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩,
      ⟨0, by decide⟩, 0⟩
  act st p := (p.available.firstLegal, execStages (onlinePlannerStages iface planSteps) st p)
  legal _ p := p.available.firstLegal_allowed

def onlinePlannerPartition : MemoryPartition OnlinePlannerState where
  Learned := Fin 256 × CompactModel
  Credit := Unit
  Pending := Unit
  Auxiliary := Fin 256 × Nat
  learned st := (st.valueEstimate, st.model)
  credit _ := ()
  pending _ := ()
  auxiliary st := (st.lastQueryBucket, st.backupsExecuted)
  sealed m₁ m₂ hL _ _ hA := by
    cases m₁
    cases m₂
    simp only [Prod.mk.injEq] at hL hA
    obtain ⟨rfl, rfl⟩ := hL
    obtain ⟨rfl, rfl⟩ := hA
    rfl

private def listProd {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

private theorem mem_listProd {α β : Type} {xs : List α} {ys : List β} {a : α} {b : β}
    (ha : a ∈ xs) (hb : b ∈ ys) : (a, b) ∈ listProd xs ys := by
  unfold listProd
  exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

private def allCompactModels : List CompactModel :=
  (listProd (List.finRange 2) (listProd (List.finRange 256) (List.finRange 256))).map fun t =>
    ⟨t.1, t.2.1, t.2.2⟩

private theorem mem_allCompactModels (m : CompactModel) : m ∈ allCompactModels := by
  cases m with
  | mk r b u =>
    exact List.mem_map.mpr ⟨(r, (b, u)),
      mem_listProd (List.mem_finRange r)
        (mem_listProd (List.mem_finRange b) (List.mem_finRange u)), rfl⟩

private def allOnlinePlannerLearned : List (Fin 256 × CompactModel) :=
  listProd (List.finRange 256) allCompactModels

private theorem mem_allOnlinePlannerLearned (x : Fin 256 × CompactModel) :
    x ∈ allOnlinePlannerLearned :=
  mem_listProd (List.mem_finRange x.1) (mem_allCompactModels x.2)

private abbrev OnlinePlannerQuot := (Fin 256 × CompactModel) × Fin 256

private def onlinePlannerQuot (st : OnlinePlannerState) : OnlinePlannerQuot :=
  ((st.valueEstimate, st.model), st.lastQueryBucket)

private def allOnlinePlannerQuots : List OnlinePlannerQuot :=
  listProd allOnlinePlannerLearned (List.finRange 256)

private theorem mem_allOnlinePlannerQuots (q : OnlinePlannerQuot) : q ∈ allOnlinePlannerQuots :=
  mem_listProd (mem_allOnlinePlannerLearned q.1) (List.mem_finRange q.2)

private theorem onlinePlannerPlanStages_quot_congr (iface : PolyInterface) (k : Nat)
    (st₁ st₂ : OnlinePlannerState) (p : PolyPercept iface)
    (hEq : onlinePlannerQuot st₁ = onlinePlannerQuot st₂) :
    onlinePlannerQuot (execStages (onlinePlannerPlanStages iface k) st₁ p) =
      onlinePlannerQuot (execStages (onlinePlannerPlanStages iface k) st₂ p) := by
  induction k generalizing st₁ st₂ with
  | zero => exact hEq
  | succ k ih =>
    unfold execStages onlinePlannerPlanStages
    rw [List.replicate_succ, List.foldl_cons, List.foldl_cons]
    apply ih
    unfold onlinePlannerQuot onlinePlannerBackupApply compactModelBackup LearnedModelBackup.step
    simp only [onlinePlannerQuot, Prod.mk.injEq] at hEq ⊢
    obtain ⟨⟨hV, hM⟩, hQ⟩ := hEq
    rw [hV, hM, hQ]
    exact ⟨⟨rfl, rfl⟩, rfl⟩

theorem onlinePlannerStages_sound (iface : PolyInterface) (planSteps : Nat) :
    ∀ st ∈ onlinePlannerStages iface planSteps,
      StageSound onlinePlannerPartition (fun _ => True) st := by
  intro st hMem
  unfold onlinePlannerStages onlinePlannerPlanStages at hMem
  rw [List.mem_append] at hMem
  rcases hMem with hHead | hPlan
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hHead
    rcases hHead with rfl | rfl
    · refine ⟨fun _ _ _ => trivial,
        ⟨allOnlinePlannerLearned, [()], [()], fun m p _ =>
          ⟨mem_allOnlinePlannerLearned _,
            List.mem_singleton_self (), List.mem_singleton_self ()⟩⟩⟩
    · refine ⟨fun _ _ _ => trivial, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
        fun m₁ m₂ _ _ _ _ _ hA => ?_⟩
      simp only [onlinePlannerPartition, Prod.mk.injEq] at hA ⊢
      obtain ⟨_, hB⟩ := hA
      unfold onlinePlannerQueryUpdate
      exact ⟨trivial, rfl, hB⟩
  · rw [List.mem_replicate] at hPlan
    rw [hPlan.2]
    refine ⟨fun _ _ _ => trivial, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
      fun m₁ m₂ _ _ _ hL _ hA => ?_⟩
    simp only [onlinePlannerPartition, Prod.mk.injEq] at hL hA ⊢
    obtain ⟨hV, hM⟩ := hL
    obtain ⟨hQ, hB⟩ := hA
    unfold onlinePlannerBackupApply compactModelBackup LearnedModelBackup.step
    dsimp only
    rw [hV, hM, hQ, hB]
    exact ⟨⟨rfl, rfl⟩, trivial, rfl, rfl⟩

theorem onlinePlannerStages_onceOnly (iface : PolyInterface) (planSteps : Nat) :
    OnceOnlyEvents (stageEvents (onlinePlannerStages iface planSteps)) := by
  have hBase : OnceOnlyEvents
      [.direct DemoSite.modelAndValue .arriving, .stateMaintenance .searchControlQuery] := by
    refine ⟨?_, ?_⟩
    · intro s src hM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with hEq | hEq
      · exact (ConsumptionEvent.direct.inj hEq).2
      · cases hEq
    · exact List.nodup_singleton DemoSite.modelAndValue
  have hNoReset : NoAgentReset
      [.direct DemoSite.modelAndValue .arriving, .stateMaintenance .searchControlQuery] := by
    intro hM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with hEq | hEq <;> cases hEq
  have hExtra : ∀ ev ∈ stageEvents (onlinePlannerPlanStages iface planSteps),
      isNonDirectNonReset ev := by
    intro ev hM
    simp only [stageEvents, onlinePlannerPlanStages, List.map_replicate, List.mem_replicate] at hM
    rw [hM.2]
    trivial
  have hBoth := onceOnlyEvents_append_nonDirect hBase hNoReset hExtra
  have hEq : stageEvents (onlinePlannerStages iface planSteps) =
      [.direct DemoSite.modelAndValue .arriving, .stateMaintenance .searchControlQuery] ++
        stageEvents (onlinePlannerPlanStages iface planSteps) := by
    unfold stageEvents onlinePlannerStages
    rw [List.map_append]
    rfl
  rw [hEq]
  exact hBoth.1

theorem onlinePlannerStages_noReset (iface : PolyInterface) (planSteps : Nat) :
    NoAgentReset (stageEvents (onlinePlannerStages iface planSteps)) := by
  intro hM
  unfold stageEvents onlinePlannerStages onlinePlannerPlanStages at hM
  rw [List.map_append, List.mem_append] at hM
  rcases hM with hHead | hPlan
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hHead
    rcases hHead with hEq | hEq <;> cases hEq
  · rw [List.map_replicate, List.mem_replicate] at hPlan
    cases hPlan.2

theorem onlineModelPlanner_finiteQuotient (iface : PolyInterface) (planSteps : Nat) :
    FiniteBehavioralQuotient (onlineModelPlannerAgent iface planSteps)
      onlinePlannerPartition (fun _ => True) :=
  ⟨OnlinePlannerQuot, onlinePlannerQuot, allOnlinePlannerQuots,
    fun m _ => mem_allOnlinePlannerQuots _,
    fun m₁ m₂ p _ _ hEq => by
      refine ⟨rfl, ?_⟩
      change OnlinePlannerState at m₁ m₂
      cases m₁ with
      | mk v₁ mod₁ q₁ b₁ =>
        cases m₂ with
        | mk v₂ mod₂ q₂ b₂ =>
          simp only [onlinePlannerQuot, Prod.mk.injEq] at hEq
          rcases hEq with ⟨⟨rfl, rfl⟩, rfl⟩
          change onlinePlannerQuot (execStages (onlinePlannerStages iface planSteps) _ p) =
            onlinePlannerQuot (execStages (onlinePlannerStages iface planSteps) _ p)
          unfold execStages onlinePlannerStages
          rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
            List.foldl_nil, List.foldl_cons, List.foldl_cons, List.foldl_nil]
          exact onlinePlannerPlanStages_quot_congr iface planSteps _ _ p rfl,
    fun m₁ m₂ _ _ hEq => by
      change OnlinePlannerState at m₁ m₂
      simp only [onlinePlannerQuot, onlinePlannerPartition, Prod.mk.injEq] at hEq ⊢
      exact ⟨hEq.1, trivial, trivial⟩⟩

def onlineModelPlanner_onceOnlyNoReplay (iface : PolyInterface) (planSteps : Nat) :
    OnceOnlyNoReplay (onlineModelPlannerAgent iface planSteps)
      onlinePlannerPartition DemoSite where
  Inv _ := True
  inv_init := trivial
  inv_step _ _ _ := trivial
  stages := onlinePlannerStages iface planSteps
  exec_sound _ _ _ := rfl
  stages_sound := onlinePlannerStages_sound iface planSteps
  onceOnly := onlinePlannerStages_onceOnly iface planSteps
  noReset := onlinePlannerStages_noReset iface planSteps
  pending_overwrite := ⟨fun _ _ _ _ _ => (), fun _ _ _ => rfl⟩
  finite_quotient := onlineModelPlanner_finiteQuotient iface planSteps

theorem onlineModelPlanner_noRawRecall (iface : PolyInterface) (planSteps : Nat) :
    NoRawPerceptRecall (onlineModelPlannerAgent iface planSteps)
      onlinePlannerPartition (fun _ => True) :=
  noRawPerceptRecall_of_step_collision (onlineModelPlannerAgent iface planSteps)
    onlinePlannerPartition (fun _ => True) fun m _ =>
      ⟨rewardPercept iface Binary32.one, rewardPercept iface ⟨2⟩,
        rewardPercept_one_ne_two iface, by
        change OnlinePlannerState at m
        have hDirect :
            onlinePlannerDirectApply m (rewardPercept iface Binary32.one) =
              onlinePlannerDirectApply m (rewardPercept iface ⟨2⟩) := by
          simp [onlinePlannerDirectApply, rewardPercept, rewardBit_one, rewardBit_two]
        have hQuery :
            onlinePlannerQueryUpdate (onlinePlannerDirectApply m (rewardPercept iface Binary32.one))
                (rewardPercept iface Binary32.one) =
              onlinePlannerQueryUpdate (onlinePlannerDirectApply m (rewardPercept iface ⟨2⟩))
                (rewardPercept iface ⟨2⟩) := by
          rw [hDirect]
          rfl
        have hPlan : ∀ k (st : OnlinePlannerState),
            execStages (onlinePlannerPlanStages iface k) st (rewardPercept iface Binary32.one) =
              execStages (onlinePlannerPlanStages iface k) st (rewardPercept iface ⟨2⟩) := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro st
            unfold execStages onlinePlannerPlanStages
            rw [List.replicate_succ, List.foldl_cons, List.foldl_cons]
            exact ih _
        change execStages (onlinePlannerStages iface planSteps) m
            (rewardPercept iface Binary32.one) =
          execStages (onlinePlannerStages iface planSteps) m (rewardPercept iface ⟨2⟩)
        unfold execStages onlinePlannerStages
        rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
          List.foldl_nil, List.foldl_cons, List.foldl_cons, List.foldl_nil]
        dsimp only
        rw [hQuery]
        exact hPlan planSteps _⟩

def onlineModelPlanner_strictOnceOnlyNoReplay (iface : PolyInterface) (planSteps : Nat) :
    StrictOnceOnlyNoReplay (onlineModelPlannerAgent iface planSteps)
      onlinePlannerPartition DemoSite where
  toOnceOnlyNoReplay := onlineModelPlanner_onceOnlyNoReplay iface planSteps
  no_raw_recall := onlineModelPlanner_noRawRecall iface planSteps

private theorem onlinePlanner_plan_predictedReward (iface : PolyInterface) (k : Nat)
    (st : OnlinePlannerState) (p : PolyPercept iface) :
    (execStages (onlinePlannerPlanStages iface k) st p).model.predictedReward =
      st.model.predictedReward := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    unfold execStages onlinePlannerPlanStages
    rw [List.replicate_succ, List.foldl_cons]
    exact ih (onlinePlannerBackupApply st p)

theorem onlineModelPlanner_not_counterfactuallyFrozen (iface : PolyInterface) (planSteps : Nat) :
    ¬ PolyCounterfactuallyFrozen (onlineModelPlannerAgent iface planSteps)
      onlinePlannerPartition (onlineModelPlannerAgent iface planSteps).initial := by
  intro hFrozen
  let initSt : OnlinePlannerState :=
    ⟨⟨0, by decide⟩,
      ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩,
      ⟨0, by decide⟩, 0⟩
  have h1 := hFrozen (fun _ => rewardPercept iface Binary32.one) 1
  have hPred := congrArg (fun x : Fin 256 × CompactModel => x.2.predictedReward.val) h1
  change (execStages (onlinePlannerStages iface planSteps) initSt
    (rewardPercept iface Binary32.one)).model.predictedReward.val = 0 at hPred
  unfold execStages onlinePlannerStages at hPred
  rw [List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil] at hPred
  change (execStages (onlinePlannerPlanStages iface planSteps) _ _).model.predictedReward.val = 0
    at hPred
  rw [onlinePlanner_plan_predictedReward] at hPred
  simp [onlinePlannerQueryUpdate, onlinePlannerDirectApply, rewardPercept, rewardBit_one,
    initSt] at hPred

theorem onlineModelPlanner_directCountUpTo_le_one (iface : PolyInterface) (planSteps : Nat)
    (horizon : Nat) (site : DemoSite) (experience : Nat) :
    directCountUpTo (onlineModelPlanner_onceOnlyNoReplay iface planSteps).trace
      horizon site experience ≤ 1 :=
  (onlineModelPlanner_onceOnlyNoReplay iface planSteps).directCountUpTo_le_one
    horizon site experience

theorem onlineModelPlanner_directCountUpTo_eq_one (iface : PolyInterface) (planSteps : Nat)
    (horizon : Nat) {experience : Nat} (hlt : experience < horizon) :
    directCountUpTo (onlineModelPlanner_onceOnlyNoReplay iface planSteps).trace
      horizon .modelAndValue experience = 1 :=
  (onlineModelPlanner_onceOnlyNoReplay iface planSteps).directCountUpTo_eq_one_of_mem
    horizon .modelAndValue hlt
    (List.mem_map.mpr
      ⟨⟨.direct .modelAndValue .arriving, onlinePlannerDirectApply⟩,
        List.mem_cons_self .., rfl⟩)

def onlinePlannerWireId : BoundedBytes maxAgentIdBytes :=
  ⟨[111, 110, 108, 105, 110, 101, 45, 112, 108, 97, 110], by decide⟩

def onlineModelPlannerFactory (planSteps : Nat) :
    PolyWireFactory (fun _ => OnlinePlannerState) where
  agentId := onlinePlannerWireId
  buildId := onlinePlannerWireId
  envelope _ := ⟨64, (2 + planSteps).toUInt64⟩
  admitInterface _ := true
  init _ _ :=
    ⟨⟨0, by decide⟩,
      ⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩,
      ⟨0, by decide⟩, 0⟩
  step w st p := (onlineModelPlannerAgent w.iface planSteps).act st p

def onlineModelPlannerFactory_onceOnly (planSteps : Nat) :
    PolyWireFactoryOnceOnly (onlineModelPlannerFactory planSteps)
      (fun _ => onlinePlannerPartition) (fun _ => DemoSite) where
  legal w _ st p := (onlineModelPlannerAgent w.iface planSteps).legal st p
  contract w _ _ := onlineModelPlanner_onceOnlyNoReplay w.iface planSteps

private theorem onlinePlanner_foldl_backups (iface : PolyInterface) (k : Nat)
    (st : OnlinePlannerState) (p : PolyPercept iface) :
    (execStages (onlinePlannerPlanStages iface k) st p).backupsExecuted =
      st.backupsExecuted + k := by
  induction k generalizing st with
  | zero => simp [execStages, onlinePlannerPlanStages]
  | succ k ih =>
    unfold execStages onlinePlannerPlanStages
    rw [List.replicate_succ, List.foldl_cons]
    have hRec := ih (onlinePlannerBackupApply st p)
    unfold execStages onlinePlannerPlanStages at hRec
    rw [hRec]
    simp only [onlinePlannerBackupApply]
    omega

theorem onlineModelPlanner_executes_planBackups (iface : PolyInterface) (planSteps : Nat)
    (st : OnlinePlannerState) (p : PolyPercept iface) :
    ((onlineModelPlannerAgent iface planSteps).act st p).2.backupsExecuted =
      st.backupsExecuted + planSteps := by
  change (execStages (onlinePlannerStages iface planSteps) st p).backupsExecuted =
    st.backupsExecuted + planSteps
  unfold execStages onlinePlannerStages
  rw [List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  exact onlinePlanner_foldl_backups iface planSteps
    (onlinePlannerQueryUpdate (onlinePlannerDirectApply st p) p) p

end AcornVerif.OnceOnly
