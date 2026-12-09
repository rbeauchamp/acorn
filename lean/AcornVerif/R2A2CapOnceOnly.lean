module

public import AcornContractsVerif.OnceOnly
public import AcornPrimitives.R2A2Cap
public import AcornVerif.Intent.OneStream

@[expose] public section

namespace AcornVerif.R2A2CapOnceOnly

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire Acorn.R2A2Cap
open AcornVerif.PolyKernel AcornVerif.OnceOnly AcornVerif.Intent

inductive R2A2CapSite where
  | tdSparseAndStats
  deriving DecidableEq, Repr

def toOneStreamDatum : StreamDataSource → OneStream.Datum
  | .arriving => .stream 0
  | .stored lag => .stream (lag + 1)
  | .external => .other

theorem toOneStreamDatum_arriving_iff (source : StreamDataSource) :
    toOneStreamDatum source = .stream 0 ↔ source = .arriving := by
  cases source with
  | arriving => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | stored _ => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | external => exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

def toOneStreamUpdate {Site : Type} : ConsumptionEvent Site → OneStream.Update
  | .direct _ source => .learn (toOneStreamDatum source)
  | .creditTrace _ => .other
  | .modelPlan _ _ => .plan
  | .stateMaintenance _ => .other
  | .unitTurnover _ => .other
  | .reset => .reset

theorem onArrival_iff_toOneStreamUpdate {Site : Type} (events : List (ConsumptionEvent Site)) :
    OnArrival events ↔
      ∀ datum, OneStream.Update.learn datum ∈ events.map toOneStreamUpdate →
        datum = .stream 0 := by
  constructor
  · intro arrived datum listed
    obtain ⟨event, held, same⟩ := List.mem_map.mp listed
    cases event with
    | direct site source =>
      have hExact := OneStream.Update.learn.inj same.symm
      rw [hExact, arrived site source held]
      rfl
    | creditTrace _ => cases same
    | modelPlan _ _ => cases same
    | stateMaintenance _ => cases same
    | unitTurnover _ => cases same
    | reset => cases same
  · intro allStream site source held
    have hMem : OneStream.Update.learn (toOneStreamDatum source) ∈ events.map toOneStreamUpdate :=
      List.mem_map.mpr ⟨.direct site source, held, rfl⟩
    exact (toOneStreamDatum_arriving_iff source).mp (allStream (toOneStreamDatum source) hMem)

theorem noAgentReset_iff_toOneStreamUpdate {Site : Type} (events : List (ConsumptionEvent Site)) :
    NoAgentReset events ↔ OneStream.Update.reset ∉ events.map toOneStreamUpdate := by
  constructor
  · intro hNo hMem
    obtain ⟨ev, hEv, hEq⟩ := List.mem_map.mp hMem
    cases ev with
    | direct _ _ => cases hEq
    | creditTrace _ => cases hEq
    | modelPlan _ _ => cases hEq
    | stateMaintenance _ => cases hEq
    | unitTurnover _ => cases hEq
    | reset => exact hNo hEv
  · intro hNo hMem
    exact hNo (List.mem_map.mpr ⟨.reset, hMem, rfl⟩)

def nonDirectOneStreamUpdates {Site : Type} (events : List (ConsumptionEvent Site)) :
    List OneStream.Update :=
  events.filterMap fun
    | .direct _ _ => none
    | .creditTrace _ => some .other
    | .modelPlan _ _ => some .plan
    | .stateMaintenance _ => some .other
    | .unitTurnover _ => some .other
    | .reset => some .reset

theorem learnCount_nonDirectOneStreamUpdates {Site : Type} :
    ∀ events : List (ConsumptionEvent Site),
      OneStream.learnCount (nonDirectOneStreamUpdates events) = 0
  | [] => rfl
  | ev :: rest => by
    cases ev with
    | direct _ _ => exact learnCount_nonDirectOneStreamUpdates rest
    | creditTrace _ => exact learnCount_nonDirectOneStreamUpdates rest
    | modelPlan _ _ => exact learnCount_nonDirectOneStreamUpdates rest
    | stateMaintenance _ => exact learnCount_nonDirectOneStreamUpdates rest
    | unitTurnover _ => exact learnCount_nonDirectOneStreamUpdates rest
    | reset => exact learnCount_nonDirectOneStreamUpdates rest

theorem not_mem_learn_nonDirectOneStreamUpdates {Site : Type} (d : OneStream.Datum) :
    ∀ events : List (ConsumptionEvent Site),
      OneStream.Update.learn d ∉ nonDirectOneStreamUpdates events
  | [] => fun h => nomatch h
  | ev :: rest => by
    cases ev with
    | direct _ _ => exact not_mem_learn_nonDirectOneStreamUpdates d rest
    | creditTrace _ =>
      intro h
      rcases List.mem_cons.mp h with hEq | hTail
      · cases hEq
      · exact not_mem_learn_nonDirectOneStreamUpdates d rest hTail
    | modelPlan _ _ =>
      intro h
      rcases List.mem_cons.mp h with hEq | hTail
      · cases hEq
      · exact not_mem_learn_nonDirectOneStreamUpdates d rest hTail
    | stateMaintenance _ =>
      intro h
      rcases List.mem_cons.mp h with hEq | hTail
      · cases hEq
      · exact not_mem_learn_nonDirectOneStreamUpdates d rest hTail
    | unitTurnover _ =>
      intro h
      rcases List.mem_cons.mp h with hEq | hTail
      · cases hEq
      · exact not_mem_learn_nonDirectOneStreamUpdates d rest hTail
    | reset =>
      intro h
      rcases List.mem_cons.mp h with hEq | hTail
      · cases hEq
      · exact not_mem_learn_nonDirectOneStreamUpdates d rest hTail

theorem not_mem_reset_nonDirectOneStreamUpdates {Site : Type} :
    ∀ {events : List (ConsumptionEvent Site)}, NoAgentReset events →
      OneStream.Update.reset ∉ nonDirectOneStreamUpdates events
  | [], _ => fun h => nomatch h
  | ev :: rest, hNo => by
    have hRest : NoAgentReset rest := fun h => hNo (List.mem_cons_of_mem _ h)
    cases ev with
    | direct _ _ => exact not_mem_reset_nonDirectOneStreamUpdates (events := rest) hRest
    | creditTrace _ =>
      intro h
      rcases List.mem_cons.mp h with hEq | hTail
      · cases hEq
      · exact not_mem_reset_nonDirectOneStreamUpdates hRest hTail
    | modelPlan _ _ =>
      intro h
      rcases List.mem_cons.mp h with hEq | hTail
      · cases hEq
      · exact not_mem_reset_nonDirectOneStreamUpdates hRest hTail
    | stateMaintenance _ =>
      intro h
      rcases List.mem_cons.mp h with hEq | hTail
      · cases hEq
      · exact not_mem_reset_nonDirectOneStreamUpdates hRest hTail
    | unitTurnover _ =>
      intro h
      rcases List.mem_cons.mp h with hEq | hTail
      · cases hEq
      · exact not_mem_reset_nonDirectOneStreamUpdates hRest hTail
    | reset => exact absurd (List.mem_cons_self ..) hNo

def allArrivingBool {Site : Type} (events : List (ConsumptionEvent Site)) : Bool :=
  events.all fun
    | .direct _ source => source == .arriving
    | _ => true

theorem allArrivingBool_eq_true_of_onArrival {Site : Type}
    {events : List (ConsumptionEvent Site)} (hArr : OnArrival events) :
    allArrivingBool events = true := by
  unfold allArrivingBool
  rw [List.all_eq_true]
  intro ev hMem
  cases ev with
  | direct s src =>
    rw [hArr s src hMem]
    rfl
  | creditTrace _ => rfl
  | modelPlan _ _ => rfl
  | stateMaintenance _ => rfl
  | unitTurnover _ => rfl
  | reset => rfl

def eventsToOneStreamUpdates {Site : Type} [DecidableEq Site]
    (events : List (ConsumptionEvent Site)) : List OneStream.Update :=
  if allArrivingBool events && decide (directSites events).Nodup then
    if (directSites events).isEmpty then
      nonDirectOneStreamUpdates events
    else
      .learn (.stream 0) :: nonDirectOneStreamUpdates events
  else
    events.map toOneStreamUpdate

theorem eventsToOneStreamUpdates_onceOnly {Site : Type} [DecidableEq Site]
    {events : List (ConsumptionEvent Site)} (hOnce : OnceOnlyEvents events) :
    OneStream.learnCount (eventsToOneStreamUpdates events) ≤ 1 ∧
      ∀ d, OneStream.Update.learn d ∈ eventsToOneStreamUpdates events → d = .stream 0 := by
  have hNodup : (directSites events).Nodup := hOnce.2
  have hCond : (allArrivingBool events && decide (directSites events).Nodup) = true := by
    rw [allArrivingBool_eq_true_of_onArrival hOnce.1, decide_eq_true hNodup]
    rfl
  unfold eventsToOneStreamUpdates
  rw [hCond, ite_eq_left rfl]
  cases (directSites events).isEmpty with
  | true =>
    simp only [↓reduceIte, learnCount_nonDirectOneStreamUpdates]
    exact ⟨Nat.zero_le 1, fun d hMem =>
      absurd hMem (not_mem_learn_nonDirectOneStreamUpdates d events)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, OneStream.learnCount_cons_learn,
      learnCount_nonDirectOneStreamUpdates]
    refine ⟨Nat.le_refl 1, fun d hMem => ?_⟩
    rcases List.mem_cons.mp hMem with hEq | hTail
    · exact OneStream.Update.learn.inj hEq
    · exact absurd hTail (not_mem_learn_nonDirectOneStreamUpdates d events)

theorem eventsToOneStreamUpdates_noReset {Site : Type} [DecidableEq Site]
    {events : List (ConsumptionEvent Site)} (hOnce : OnceOnlyEvents events)
    (hNoReset : NoAgentReset events) :
    OneStream.Update.reset ∉ eventsToOneStreamUpdates events := by
  have hNodup : (directSites events).Nodup := hOnce.2
  have hCond : (allArrivingBool events && decide (directSites events).Nodup) = true := by
    rw [allArrivingBool_eq_true_of_onArrival hOnce.1, decide_eq_true hNodup]
    rfl
  unfold eventsToOneStreamUpdates
  rw [hCond, ite_eq_left rfl]
  cases (directSites events).isEmpty with
  | true =>
    simp only [↓reduceIte]
    exact not_mem_reset_nonDirectOneStreamUpdates hNoReset
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro hMem
    rcases List.mem_cons.mp hMem with hEq | hTail
    · cases hEq
    · exact not_mem_reset_nonDirectOneStreamUpdates hNoReset hTail

def onceOnlyOneStreamAgent {iface : PolyInterface} (agent : PolyAgent iface)
    (W : WorldInterface.World) (perceptOf : W.Obs × Rat → PolyPercept iface)
    (decodeAct : PolyAction iface → W.Act) :
    WorldInterface.Agent W.Obs W.Act where
  Memory := agent.Memory
  initial := agent.initial
  act m pair :=
    let out := agent.act m (perceptOf pair)
    (decodeAct out.1, out.2)

def onceOnlyNoReplayOneStreamLearner {iface : PolyInterface}
    {agent : PolyAgent iface} {part : MemoryPartition agent.Memory}
    {Site : Type} [DecidableEq Site]
    (cert : OnceOnlyNoReplay agent part Site)
    (W : WorldInterface.World) (perceptOf : W.Obs × Rat → PolyPercept iface)
    (decodeAct : PolyAction iface → W.Act)
    (cost : agent.Memory → W.Obs × Rat → Nat)
    (back : agent.Memory → agent.Memory) : OneStream.Learner :=
  OneStream.learner W
    (onceOnlyOneStreamAgent agent W perceptOf decodeAct)
    (fun _ _ => eventsToOneStreamUpdates (stageEvents cert.stages))
    cost
    back

theorem onceOnlyNoReplay_toOneStreamClauses {iface : PolyInterface}
    {agent : PolyAgent iface} {part : MemoryPartition agent.Memory}
    {Site : Type} [DecidableEq Site]
    (cert : OnceOnlyNoReplay agent part Site)
    (W : WorldInterface.World) (perceptOf : W.Obs × Rat → PolyPercept iface)
    (decodeAct : PolyAction iface → W.Act)
    (cost : agent.Memory → W.Obs × Rat → Nat)
    (back : agent.Memory → agent.Memory) (hBack : ∀ m, back m = m) :
    let L := onceOnlyNoReplayOneStreamLearner cert W perceptOf decodeAct cost back
    OneStream.learnsOnArrival.holds L ∧
      OneStream.learnsEveryStep.holds L ∧
      OneStream.plansEveryStep.holds L ∧
      OneStream.neverResetsItself.holds L ∧
      OneStream.keepsItsMemory.holds L ∧
      OneStream.resumesWhereStopped.holds L := by
  intro L
  have hOnce := eventsToOneStreamUpdates_onceOnly cert.onceOnly
  have hNoReset := eventsToOneStreamUpdates_noReset cert.onceOnly cert.noReset
  refine ⟨fun _ _ _ _ _ => hOnce, ?_, ?_, fun _ _ _ _ _ => hNoReset, fun _ _ _ _ _ => rfl,
    fun _ _ _ m _ => hBack m⟩
  · rintro ⟨_, _, _, _, d, _, hd⟩ _ _ _ _ _
    exact ⟨d, hd⟩
  · rintro ⟨_, _, _, _, _, hp⟩ _ _ _ _ _
    exact hp

def r2a2CapPolyAgent (w : WireInterface) (seed : UInt64) : PolyAgent w.iface :=
  wireFactoryToPolyAgent r2a2CapWireFactory w seed (r2a2CapWireFactory_legal w)

structure R2A2CapLearned where
  sparse : SparseParams
  wLin : Array Binary32
  betaLin : Array Binary32
  wNl : Array Binary32
  betaNl : Array Binary32
  wBias : Array Binary32
  betaBias : Array Binary32
  stats : UnitStats

structure R2A2CapCredit where
  hLin : Array Binary32
  hNl : Array Binary32
  hBias : Array Binary32

structure R2A2CapAuxiliary where
  cfg : Config
  rng : Acorn.Rng.Xoshiro256
  stepCount : Nat
  gtAccrual : Binary32

def r2a2CapMemoryPartition (w : WireInterface) : MemoryPartition (WireState w) where
  Learned := R2A2CapLearned
  Credit := R2A2CapCredit
  Pending := Option (PrevRecord w.iface.maxActions.word.toNat)
  Auxiliary := R2A2CapAuxiliary
  learned s :=
    { sparse := s.sparse
      wLin := s.head.wLin
      betaLin := s.head.betaLin
      wNl := s.head.wNl
      betaNl := s.head.betaNl
      wBias := s.head.wBias
      betaBias := s.head.betaBias
      stats := s.stats }
  credit s :=
    { hLin := s.head.hLin
      hNl := s.head.hNl
      hBias := s.head.hBias }
  pending s := s.prev
  auxiliary s :=
    { cfg := s.cfg
      rng := s.rng
      stepCount := s.stepCount
      gtAccrual := s.gtAccrual }
  sealed m₁ m₂ hL hC hP hA := by
    cases m₁ with
    | mk cfg₁ rng₁ sc₁ gt₁ sp₁ hd₁ st₁ pr₁ =>
      cases m₂ with
      | mk cfg₂ rng₂ sc₂ gt₂ sp₂ hd₂ st₂ pr₂ =>
        cases hd₁
        cases hd₂
        simp only [R2A2CapLearned.mk.injEq, R2A2CapCredit.mk.injEq,
          R2A2CapAuxiliary.mk.injEq] at hL hC hP hA
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hL
        obtain ⟨rfl, rfl, rfl⟩ := hC
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hA
        subst hP
        rfl

def R2A2CapInv (w : WireInterface) (s : WireState w) : Prop :=
  s.cfg = Config.forWire w ∧
    (s.stepCount = 0 → s.prev = none) ∧
    (0 < s.stepCount → s.prev.isSome = true ∧ s.prev.map (·.obs.size) = some s.cfg.obsDim)

theorem r2a2CapInv_init (w : WireInterface) (seed : UInt64) :
    R2A2CapInv w (r2a2CapWireFactory.init w seed) := by
  have hInit := r2a2CapWireFactory_init_eq w seed
  have hCfg := r2a2CapWireFactory_init_cfg w seed
  have hSz := AgentState.initial_sizes w (Config.forWire w) seed
  rw [hInit] at hCfg ⊢
  refine ⟨hCfg, fun _ => hSz.2.1, fun hPos => ?_⟩
  have hZero : (AgentState.initial w (Config.forWire w) seed).stepCount = 0 := hSz.1
  omega

theorem r2a2CapInv_step (w : WireInterface) (s : WireState w) (p : PolyPercept w.iface)
    (hInv : R2A2CapInv w s) :
    R2A2CapInv w (r2a2CapWireFactory.step w s p).2 := by
  rw [r2a2CapWireFactory_step_eq]
  have hCfg := r2a2CapStep_cfg_eq w s p
  have hCount := r2a2CapStep_stepCount w s p
  have hPrev := r2a2CapStep_prev_isSome w s p
  have hObs := r2a2CapStep_prev_obs_size w s p
  refine ⟨hCfg.trans hInv.1, fun hZero => by omega, fun _ => ⟨hPrev, by rw [hCfg]; exact hObs⟩⟩

theorem r2a2Cap_session_step_preserves (w : WireInterface) (m : WireState w) (n : Nat)
    (sp : StepPercept w.iface) (hIdx : sp.stepIndex.toNat = n) (hInv : R2A2CapInv w m) :
    let out := r2a2CapWireFactory.step w m sp.percept
    Session.step (r2a2CapWireFactory.opsFor w) (.active m n) (.stepPercept sp) =
      .ok (.stepAction ⟨sp.stepIndex, out.1⟩, .active out.2 (n + 1)) ∧
      R2A2CapInv w out.2 :=
  ⟨session_step_matches_wireFactoryToPolyAgent r2a2CapWireFactory w 0
      (r2a2CapWireFactory_legal w) m n sp hIdx,
    r2a2CapInv_step w m sp.percept hInv⟩

private theorem learned_wBias_of_wireFactory_step_entry
    (factory : PolyWireFactory WireState)
    (hLegal : ∀ w m p, PolyAction.Legal p.available (factory.step w m p).1)
    (w : WireInterface) (seed : UInt64) (p0 p1 : PolyPercept w.iface)
    (hEntry :
      let s0 := factory.init w seed
      let s1 := (factory.step w s0 p0).2
      let s2 := (factory.step w s1 p1).2
      ∃ pa : Fin w.iface.maxActions.word.toNat,
        s1.head.wBias[pa.val]? = some .zero ∧
        s2.head.wBias[pa.val]? = some twoStepBiasNewConst) :
    let agent := wireFactoryToPolyAgent factory w seed (hLegal w)
    let s0 := agent.initial
    let s1 := (agent.act s0 p0).2
    let s2 := (agent.act s1 p1).2
    ∃ pa : Fin w.iface.maxActions.word.toNat,
      ((r2a2CapMemoryPartition w).learned s1).wBias[pa.val]? = some .zero ∧
      ((r2a2CapMemoryPartition w).learned s2).wBias[pa.val]? = some twoStepBiasNewConst :=
  hEntry

theorem r2a2Cap_twoStep_learned_entry (w : WireInterface) (seed : UInt64)
    (p0 p1 : PolyPercept w.iface) (hRew : p1.reward = Binary32.one) :
    let s0 := (r2a2CapPolyAgent w seed).initial
    let s1 := ((r2a2CapPolyAgent w seed).act s0 p0).2
    let s2 := ((r2a2CapPolyAgent w seed).act s1 p1).2
    ∃ pa : Fin w.iface.maxActions.word.toNat,
      ((r2a2CapMemoryPartition w).learned s1).wBias[pa.val]? = some .zero ∧
      ((r2a2CapMemoryPartition w).learned s2).wBias[pa.val]? = some twoStepBiasNewConst :=
  learned_wBias_of_wireFactory_step_entry r2a2CapWireFactory r2a2CapWireFactory_legal
    w seed p0 p1 (r2a2CapStep_twoStep_wBias_entry w seed p0 p1 hRew)

private theorem pending_eq_prev (w : WireInterface) (s : WireState w) :
    (r2a2CapMemoryPartition w).pending s = s.prev :=
  rfl

def wireFactoryPendingOverwrite
    {State : WireInterface → Type}
    (factory : PolyWireFactory State)
    (w : WireInterface)
    (part : MemoryPartition (State w))
    (Inv : State w → Prop) : Prop :=
  ∃ nextPending : part.Learned → part.Learned → part.Auxiliary → PolyPercept w.iface →
      PolyAction w.iface → part.Pending,
    ∀ m p, Inv m →
      part.pending (factory.step w m p).2 =
        nextPending (part.learned m) (part.learned (factory.step w m p).2)
          (part.auxiliary m) p (factory.step w m p).1

def wireFactoryOnceOnlyOfSingleStage
    {State : WireInterface → Type} {Site : Type}
    (factory : PolyWireFactory State)
    (hLegal : ∀ w m p, PolyAction.Legal p.available (factory.step w m p).1)
    (w : WireInterface) (seed : UInt64)
    (part : MemoryPartition (State w))
    (Inv : State w → Prop)
    (hInit : Inv (factory.init w seed))
    (hStep : ∀ m p, Inv m → Inv (factory.step w m p).2)
    (site : Site)
    (hPrev : wireFactoryPendingOverwrite factory w part Inv) :
    OnceOnlyNoReplay (wireFactoryToPolyAgent factory w seed (hLegal w)) part Site where
  Inv := Inv
  inv_init := hInit
  inv_step := hStep
  stages := [⟨.direct site .arriving, fun m p => (factory.step w m p).2⟩]
  exec_sound _ _ _ := rfl
  stages_sound st hMem := by
    rw [List.mem_singleton] at hMem
    subst hMem
    trivial
  onceOnly := by
    refine ⟨?_, List.nodup_singleton site⟩
    intro s src hMem
    simp only [stageEvents, List.map_singleton, List.mem_singleton] at hMem
    exact (ConsumptionEvent.direct.inj hMem).2
  noReset := by
    intro hMem
    simp only [stageEvents, List.map_singleton, List.mem_singleton] at hMem
    cases hMem
  pending_overwrite := hPrev

private theorem wireFactoryOnceOnlyOfSingleStage_mem_stageEvents
    {State : WireInterface → Type} {Site : Type}
    (factory : PolyWireFactory State)
    (hLegal : ∀ w m p, PolyAction.Legal p.available (factory.step w m p).1)
    (w : WireInterface) (seed : UInt64)
    (part : MemoryPartition (State w))
    (Inv : State w → Prop)
    (hInit : Inv (factory.init w seed))
    (hStep : ∀ m p, Inv m → Inv (factory.step w m p).2)
    (site : Site)
    (hPrev : wireFactoryPendingOverwrite factory w part Inv) :
    ConsumptionEvent.direct site .arriving ∈
      stageEvents (wireFactoryOnceOnlyOfSingleStage factory hLegal w seed part Inv
        hInit hStep site hPrev).stages :=
  List.mem_map.mpr ⟨_, List.mem_cons_self .., rfl⟩

private theorem wireFactoryPendingOverwrite_iff
    {State : WireInterface → Type}
    (factory : PolyWireFactory State)
    (hLegal : ∀ w m p, PolyAction.Legal p.available (factory.step w m p).1)
    (w : WireInterface) (seed : UInt64)
    (part : MemoryPartition (State w))
    (Inv : State w → Prop) :
    wireFactoryPendingOverwrite factory w part Inv ↔
      PendingMarkovOverwrite (wireFactoryToPolyAgent factory w seed (hLegal w)) part Inv :=
  Iff.rfl

def R2A2CapPrevOverwriteLaw (w : WireInterface) : Prop :=
  wireFactoryPendingOverwrite r2a2CapWireFactory w (r2a2CapMemoryPartition w) (R2A2CapInv w)

theorem r2a2CapPrevOverwriteLaw_iff_pendingMarkovOverwrite (w : WireInterface) (seed : UInt64) :
    R2A2CapPrevOverwriteLaw w ↔
      PendingMarkovOverwrite (r2a2CapPolyAgent w seed) (r2a2CapMemoryPartition w) (R2A2CapInv w) :=
  wireFactoryPendingOverwrite_iff r2a2CapWireFactory r2a2CapWireFactory_legal w seed
    (r2a2CapMemoryPartition w) (R2A2CapInv w)

theorem r2a2CapPrevOverwriteLaw_of_step_prev_eq (w : WireInterface) (Inv : WireState w → Prop)
    (nextPending : R2A2CapLearned → R2A2CapLearned → R2A2CapAuxiliary → PolyPercept w.iface →
      PolyAction w.iface → Option (PrevRecord w.iface.maxActions.word.toNat))
    (hEq : ∀ m p, Inv m →
      (r2a2CapStep w m p).2.prev =
        nextPending ((r2a2CapMemoryPartition w).learned m)
          ((r2a2CapMemoryPartition w).learned (r2a2CapStep w m p).2)
          ((r2a2CapMemoryPartition w).auxiliary m) p (r2a2CapStep w m p).1) :
    wireFactoryPendingOverwrite r2a2CapWireFactory w (r2a2CapMemoryPartition w) Inv := by
  refine ⟨nextPending, fun m p hInv => ?_⟩
  rw [pending_eq_prev, r2a2CapWireFactory_step_eq]
  exact hEq m p hInv

def r2a2Cap_onceOnlyNoReplay_of_inv_prevOverwrite (w : WireInterface) (seed : UInt64)
    (Inv : WireState w → Prop)
    (hInit : Inv (r2a2CapWireFactory.init w seed))
    (hStep : ∀ m p, Inv m → Inv (r2a2CapWireFactory.step w m p).2)
    (hPrev : wireFactoryPendingOverwrite r2a2CapWireFactory w (r2a2CapMemoryPartition w) Inv) :
    OnceOnlyNoReplay (r2a2CapPolyAgent w seed) (r2a2CapMemoryPartition w) R2A2CapSite :=
  wireFactoryOnceOnlyOfSingleStage r2a2CapWireFactory r2a2CapWireFactory_legal w seed
    (r2a2CapMemoryPartition w) Inv hInit hStep R2A2CapSite.tdSparseAndStats hPrev

def r2a2Cap_onceOnlyNoReplay_of_prevOverwrite (w : WireInterface) (seed : UInt64)
    (hPrev : R2A2CapPrevOverwriteLaw w) :
    OnceOnlyNoReplay (r2a2CapPolyAgent w seed) (r2a2CapMemoryPartition w) R2A2CapSite :=
  r2a2Cap_onceOnlyNoReplay_of_inv_prevOverwrite w seed (R2A2CapInv w)
    (r2a2CapInv_init w seed) (fun m p hm => r2a2CapInv_step w m p hm) hPrev

def r2a2CapWireFactory_onceOnly_of_prevOverwrite
    (hPrev : ∀ w, R2A2CapPrevOverwriteLaw w) :
    PolyWireFactoryOnceOnly r2a2CapWireFactory r2a2CapMemoryPartition (fun _ => R2A2CapSite) where
  legal w _ := r2a2CapWireFactory_legal w
  contract w _ seed := r2a2Cap_onceOnlyNoReplay_of_prevOverwrite w seed (hPrev w)

theorem r2a2Cap_directCountUpTo_le_one_of_prevOverwrite (w : WireInterface) (seed : UInt64)
    (hPrev : R2A2CapPrevOverwriteLaw w)
    (horizon : Nat) (site : R2A2CapSite) (experience : Nat) :
    directCountUpTo (r2a2Cap_onceOnlyNoReplay_of_prevOverwrite w seed hPrev).trace
      horizon site experience ≤ 1 :=
  (r2a2Cap_onceOnlyNoReplay_of_prevOverwrite w seed hPrev).directCountUpTo_le_one
    horizon site experience

theorem r2a2Cap_directCountUpTo_eq_one_of_prevOverwrite (w : WireInterface) (seed : UInt64)
    (hPrev : R2A2CapPrevOverwriteLaw w)
    (horizon : Nat) {experience : Nat} (hlt : experience < horizon) :
    directCountUpTo (r2a2Cap_onceOnlyNoReplay_of_prevOverwrite w seed hPrev).trace
      horizon .tdSparseAndStats experience = 1 :=
  (r2a2Cap_onceOnlyNoReplay_of_prevOverwrite w seed hPrev).directCountUpTo_eq_one_of_mem
    horizon .tdSparseAndStats hlt
    (wireFactoryOnceOnlyOfSingleStage_mem_stageEvents r2a2CapWireFactory r2a2CapWireFactory_legal
      w seed (r2a2CapMemoryPartition w) (R2A2CapInv w)
      (r2a2CapInv_init w seed) (fun m p hm => r2a2CapInv_step w m p hm)
      R2A2CapSite.tdSparseAndStats hPrev)

def r2a2Cap_onceOnlyNoReplay_resume_of_prevOverwrite (w : WireInterface) (seed : UInt64)
    (hPrev : R2A2CapPrevOverwriteLaw w)
    (world : PolyWorld w.iface) (start : world.State) (checkpoint : Nat) :
    OnceOnlyNoReplay
      ((r2a2CapPolyAgent w seed).resume (memoryAt world (r2a2CapPolyAgent w seed) start checkpoint))
      (r2a2CapMemoryPartition w) R2A2CapSite :=
  (r2a2Cap_onceOnlyNoReplay_of_prevOverwrite w seed hPrev).resume _
    ((r2a2Cap_onceOnlyNoReplay_of_prevOverwrite w seed hPrev).inv_memoryAt world start checkpoint)

theorem r2a2Cap_checkpointRoundtrip_of_prevOverwrite (w : WireInterface) (seed : UInt64)
    (hPrev : R2A2CapPrevOverwriteLaw w)
    (fmt : Format (WireState w)) (hLawful : fmt.Lawful)
    (world : PolyWorld w.iface) (start : world.State) (checkpoint : Nat) :
    let cert := r2a2Cap_onceOnlyNoReplay_of_prevOverwrite w seed hPrev
    let saved := memoryAt world (r2a2CapPolyAgent w seed) start checkpoint
    ∃ restored,
      fmt.decode (fmt.encode saved) = some (restored, []) ∧
      restored = saved ∧
      Nonempty (OnceOnlyNoReplay ((r2a2CapPolyAgent w seed).resume restored)
        (r2a2CapMemoryPartition w) R2A2CapSite) ∧
      (∀ k, loop world ((r2a2CapPolyAgent w seed).resume restored)
          (stateAt world (r2a2CapPolyAgent w seed) start checkpoint) k =
        loop world (r2a2CapPolyAgent w seed) start (checkpoint + k)) ∧
      (∀ k site e, e < checkpoint →
        directCountInStep (cert.trace (checkpoint + k)) (checkpoint + k) site e = 0 ∧
        directCountUpTo cert.trace (checkpoint + k) site e =
          directCountUpTo cert.trace checkpoint site e ∧
        directCountUpTo cert.trace (checkpoint + k) site e ≤ 1) :=
  (r2a2Cap_onceOnlyNoReplay_of_prevOverwrite w seed hPrev).checkpointRoundtrip_resume
    fmt hLawful world start checkpoint

theorem r2a2Cap_oneStream_clauses_of_prevOverwrite (w : WireInterface) (seed : UInt64)
    (hPrev : R2A2CapPrevOverwriteLaw w)
    (W : WorldInterface.World) (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (decodeAct : PolyAction w.iface → W.Act)
    (cost : WireState w → W.Obs × Rat → Nat)
    (back : WireState w → WireState w) (hBack : ∀ m, back m = m) :
    let L := onceOnlyNoReplayOneStreamLearner
      (r2a2Cap_onceOnlyNoReplay_of_prevOverwrite w seed hPrev) W perceptOf decodeAct cost back
    OneStream.learnsOnArrival.holds L ∧
      OneStream.learnsEveryStep.holds L ∧
      OneStream.plansEveryStep.holds L ∧
      OneStream.neverResetsItself.holds L ∧
      OneStream.keepsItsMemory.holds L ∧
      OneStream.resumesWhereStopped.holds L :=
  onceOnlyNoReplay_toOneStreamClauses
    (r2a2Cap_onceOnlyNoReplay_of_prevOverwrite w seed hPrev) W perceptOf decodeAct cost back hBack

end AcornVerif.R2A2CapOnceOnly
