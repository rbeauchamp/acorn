module

public import AcornContractsVerif.OnceOnly
public import AcornPrimitives.R2A2Cap
public import AcornVerif.Intent.OneStream
public import AcornVerif.R2A2CapContracts
public import AcornVerif.R2A2CapWork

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
  fMean : Array Binary32
  fVar : Array Binary32
  rankUtil : Array Binary32
  unitAgeCap : Array (Fin r2a2CapMaturityCap)

structure R2A2CapCredit where
  hLin : Array Binary32
  hNl : Array Binary32
  hBias : Array Binary32

structure R2A2CapAuxiliary where
  cfg : Config
  rng : Acorn.Rng.Xoshiro256
  stepCount : Nat
  gtAccrual : Binary32
  unitAge : Array Nat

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
      fMean := s.stats.fMean
      fVar := s.stats.fVar
      rankUtil := s.stats.rankUtil
      unitAgeCap := s.stats.unitAge.map satMaturity }
  credit s :=
    { hLin := s.head.hLin
      hNl := s.head.hNl
      hBias := s.head.hBias }
  pending s := s.prev
  auxiliary s :=
    { cfg := s.cfg
      rng := s.rng
      stepCount := s.stepCount
      gtAccrual := s.gtAccrual
      unitAge := s.stats.unitAge }
  sealed m₁ m₂ hL hC hP hA := by
    cases m₁ with
    | mk cfg₁ rng₁ sc₁ gt₁ sp₁ hd₁ st₁ pr₁ =>
      cases m₂ with
      | mk cfg₂ rng₂ sc₂ gt₂ sp₂ hd₂ st₂ pr₂ =>
        cases hd₁
        cases hd₂
        cases st₁
        cases st₂
        simp only [R2A2CapLearned.mk.injEq, R2A2CapCredit.mk.injEq,
          R2A2CapAuxiliary.mk.injEq] at hL hC hP hA
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := hL
        obtain ⟨rfl, rfl, rfl⟩ := hC
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hA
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
    (hPrev : wireFactoryPendingOverwrite factory w part Inv)
    (hQuot : FiniteBehavioralQuotient (wireFactoryToPolyAgent factory w seed (hLegal w)) part Inv) :
    OnceOnlyNoReplay (wireFactoryToPolyAgent factory w seed (hLegal w)) part Site where
  Inv := Inv
  inv_init := hInit
  inv_step := hStep
  stages := [⟨.direct site .arriving, fun m p => (factory.step w m p).2⟩]
  exec_sound _ _ _ := rfl
  stages_sound st hMem := by
    rw [List.mem_singleton] at hMem
    subst hMem
    obtain ⟨L, hL⟩ := hQuot.learned_finite
    obtain ⟨C, hC⟩ := hQuot.credit_finite
    obtain ⟨P, hP⟩ := hQuot.pending_finite
    exact ⟨hStep, ⟨L, C, P, fun m p hm =>
      ⟨hL _ (hStep m p hm), hC _ (hStep m p hm), hP _ (hStep m p hm)⟩⟩⟩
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
  finite_quotient := hQuot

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
    (hPrev : wireFactoryPendingOverwrite factory w part Inv)
    (hQuot : FiniteBehavioralQuotient (wireFactoryToPolyAgent factory w seed (hLegal w)) part Inv) :
    ConsumptionEvent.direct site .arriving ∈
      stageEvents (wireFactoryOnceOnlyOfSingleStage factory hLegal w seed part Inv
        hInit hStep site hPrev hQuot).stages :=
  List.mem_map.mpr ⟨_, List.mem_cons_self .., rfl⟩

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
    (hPrev : wireFactoryPendingOverwrite r2a2CapWireFactory w (r2a2CapMemoryPartition w) Inv)
    (hQuot : FiniteBehavioralQuotient (r2a2CapPolyAgent w seed) (r2a2CapMemoryPartition w) Inv) :
    OnceOnlyNoReplay (r2a2CapPolyAgent w seed) (r2a2CapMemoryPartition w) R2A2CapSite :=
  wireFactoryOnceOnlyOfSingleStage r2a2CapWireFactory r2a2CapWireFactory_legal w seed
    (r2a2CapMemoryPartition w) Inv hInit hStep R2A2CapSite.tdSparseAndStats hPrev hQuot

private theorem foldNatRec_indexed {α : Type} (P : Nat → α → Prop) (rem i : Nat) (acc : α)
    (f : α → Nat → α) (hInit : P i acc) (hStep : ∀ k a, P k a → P (k + 1) (f a k)) :
    P (i + rem) (foldNatRec rem i acc f) := by
  induction rem generalizing i acc with
  | zero =>
    unfold foldNatRec
    simpa only [Nat.add_zero] using hInit
  | succ rem ih =>
    unfold foldNatRec
    have hNext := ih (i + 1) (f acc i) (hStep i acc hInit)
    have hEq : i + 1 + rem = i + (rem + 1) := by omega
    rwa [hEq] at hNext

private theorem foldNatCosted_indexed {α : Type} (P : Nat → α → Prop) (n : Nat) (init : α)
    (f : α → Nat → CostedWith Acorn.R2A2Cap.R2A2CapSite α) (hInit : P 0 init)
    (hStep : ∀ k a, P k a → P (k + 1) (f a k).val) :
    P n (foldNatCosted n init f).val := by
  rw [foldNatCosted_val]
  unfold foldNat
  simpa only [Nat.zero_add] using
    foldNatRec_indexed P n 0 init (fun a k => (f a k).val) hInit hStep

private theorem learnFromPrev_stats_cfg {w : WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat) (rew qAct : Binary32) :
    (learnFromPrevCosted ops state pr rew qAct).val.stats = state.stats ∧
      (learnFromPrevCosted ops state pr rew qAct).val.cfg = state.cfg := by
  unfold learnFromPrevCosted
  simp only [costedBind_val, CostedWith.op_val]
  exact ⟨trivial, trivial⟩

private theorem updateUtilities_unitAge_pos {w : WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (feats : Array Binary32)
    (hSz : state.stats.unitAge.size = state.cfg.bankSize) :
    let u := (updateUtilitiesCosted ops state feats).val.stats.unitAge
    (updateUtilitiesCosted ops state feats).val.cfg = state.cfg ∧
      u.size = state.cfg.bankSize ∧
      ∀ j (hj : j < u.size), u[j]'hj ≠ 0 := by
  unfold updateUtilitiesCosted
  simp only [costedBind_val, CostedWith.op_val]
  refine ⟨trivial, ?_⟩
  have hFold := foldNatCosted_indexed
    (fun k (t : Array Binary32 × Array Binary32 × Array Binary32 × Array Nat) =>
      t.2.2.2.size = state.cfg.bankSize ∧
      ∀ j (hj : j < t.2.2.2.size), j < k → t.2.2.2[j]'hj ≠ 0)
    state.cfg.bankSize
    (state.stats.fMean, state.stats.fVar, state.stats.rankUtil, state.stats.unitAge)
    (fun (fmArr, fvArr, ruArr, ageArr) u =>
      let fu := admitOp ops (getB32 feats u)
      let oldM := getB32 fmArr u
      let diff := admitOp ops (fu.sub oldM)
      let newM := admitOp ops (oldM.add (state.cfg.oneMinusUtilDecay.mul diff))
      let diff2 := admitOp ops (fu.sub newM)
      let oldV := getB32 fvArr u
      let newV := clampNonnegOp ops
        ((state.cfg.utilDecay.mul oldV).add (state.cfg.oneMinusUtilDecay.mul (diff.mul diff2)))
      let sigma := admitOp ops (Portable.sqrt newV)
      CostedWith.bind
        (foldNatCosted w.iface.maxActions.word.toNat .zero fun s a =>
          CostedWith.op .utilUpdate
            (admitOp ops (s.add (abs32 (getB32 state.head.wNl (a * state.cfg.bankSize + u))))))
        fun ws =>
          let instUtil := perturbationUtilOp ops sigma ws
          let newRu := admitOp ops ((state.cfg.utilDecay.mul (getB32 ruArr u)).add
            (state.cfg.oneMinusUtilDecay.mul instUtil))
          CostedWith.op .utilUpdate
            (setB32 fmArr u newM, setB32 fvArr u newV, setB32 ruArr u newRu,
              setNat ageArr u (getNat ageArr u + 1)))
    ⟨hSz, fun _ _ hLt => absurd hLt (Nat.not_lt_zero _)⟩
    (fun k a ⟨hSize, hPos⟩ => by
      simp only [costedBind_val, CostedWith.op_val]
      refine ⟨(setNat_size _ _ _).trans hSize, fun j hj hLt => ?_⟩
      unfold setNat
      split
      · rename_i hK
        by_cases hEq : j = k
        · subst hEq
          rw [Array.getElem_set_self]
          exact Nat.succ_ne_zero _
        · have hjOld : j < a.2.2.2.size := by rwa [setNat_size] at hj
          rw [Array.getElem_set_ne hK hjOld (Ne.symm hEq)]
          exact hPos j hjOld (by omega)
      · rename_i hNotK
        have hjOld : j < a.2.2.2.size := by rwa [setNat_size] at hj
        exact hPos j hjOld (Nat.lt_of_lt_of_le hjOld (Nat.le_of_not_lt hNotK)))
  exact ⟨hFold.1, fun j hj => hFold.2 j hj (hFold.1 ▸ hj)⟩

private theorem findGtVictim_lt {w : WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (accrualReady : Bool) (u : Nat)
    (hSome : (findGtVictimCosted ops state accrualReady).val = some u) :
    u < state.cfg.bankSize := by
  unfold findGtVictimCosted at hSome
  simp only [costedBind_val, CostedWith.op_val] at hSome
  rcases Option.map_eq_some_iff.mp hSome with ⟨v, hV, rfl⟩
  have hInv :
      ∀ (f : Option (Nat × Binary32) → Nat →
          CostedWith Acorn.R2A2Cap.R2A2CapSite (Option (Nat × Binary32))),
      (∀ k best? v', (f best? k).val = some v' → v'.1 = k ∨ best? = some v') →
      ∀ v', (foldNatCosted state.cfg.bankSize (none : Option (Nat × Binary32)) f).val = some v' →
        v'.1 < state.cfg.bankSize := by
    intro f hf
    exact foldNatCosted_indexed
      (fun k (best? : Option (Nat × Binary32)) => ∀ v', best? = some v' → v'.1 < k)
      state.cfg.bankSize none f (fun _ h => by cases h)
      (fun k best? hPrev v' hNext => by
        rcases hf k best? v' hNext with hEq | hOld
        · omega
        · exact Nat.lt_trans (hPrev v' hOld) (Nat.lt_succ_self k))
  refine hInv _ (fun k best? v' hNext => ?_) v hV
  simp only [CostedWith.op_val] at hNext
  split at hNext
  · cases hBest : best? with
    | none =>
      rw [hBest] at hNext
      cases hNext
      exact Or.inl rfl
    | some p =>
      rw [hBest] at hNext
      dsimp only at hNext
      split at hNext
      · cases hNext
        exact Or.inl rfl
      · exact Or.inr hNext
  · exact Or.inr hNext

private theorem array_findIdx?_zero_none (arr : Array Nat)
    (hPos : ∀ j (hj : j < arr.size), arr[j]'hj ≠ 0) :
    arr.findIdx? (· == 0) = none := by
  rw [Array.findIdx?_eq_none_iff]
  intro x hMem
  rcases Array.mem_iff_getElem.mp hMem with ⟨j, hj, rfl⟩
  exact beq_false_of_ne (hPos j hj)

private theorem array_findIdx?_zero_setNat (arr : Array Nat) (u : Nat)
    (hu : u < arr.size) (hPos : ∀ j (hj : j < arr.size), arr[j]'hj ≠ 0) :
    (setNat arr u 0).findIdx? (· == 0) = some u := by
  unfold setNat
  simp only [hu, ↓reduceDIte]
  rw [Array.findIdx?_eq_some_iff_getElem]
  refine ⟨by rw [Array.size_set]; exact hu, by rw [Array.getElem_set_self]; rfl, fun j hj => ?_⟩
  have hjOld : j < arr.size := Nat.lt_trans hj hu
  rw [Array.getElem_set_ne hu hjOld (Nat.ne_of_gt hj)]
  intro hEq
  exact hPos j hjOld (eq_of_beq hEq)

private theorem applyGtReplacement_findIdx?_unitAge {w : WireInterface} (ops : R2A2CapOps)
    (state : AgentState w)
    (hSz : state.stats.unitAge.size = state.cfg.bankSize)
    (hPos : ∀ j (hj : j < state.stats.unitAge.size), state.stats.unitAge[j]'hj ≠ 0) :
    let res := (applyGtReplacementCosted ops state).val
    res.1.stats.unitAge.findIdx? (· == 0) = res.2 := by
  unfold applyGtReplacementCosted
  simp only [CostedWith.ite_val, costedBind_val, CostedWith.op_val]
  generalize (if state.cfg.maturity ≤ state.stepCount then
      ((admitOp ops state.gtAccrual).add
        (admitOp ops
          (state.cfg.replaceRate.mul (Binary32.ofUInt64 state.cfg.bankSize.toUInt64)))).saturate
        .zero Binary32.one
    else admitOp ops state.gtAccrual) = gtA
  cases hLt : gtA.less Binary32.one with
  | true =>
    simp only [↓reduceIte]
    exact array_findIdx?_zero_none state.stats.unitAge hPos
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hVic : (findGtVictimCosted ops state true).val with
    | none =>
      simp only [CostedWith.op_val]
      exact array_findIdx?_zero_none state.stats.unitAge hPos
    | some u =>
      simp only [costedBind_val, CostedWith.op_val]
      unfold resetGtStats
      exact array_findIdx?_zero_setNat state.stats.unitAge u
        (hSz ▸ findGtVictim_lt ops state true u hVic) hPos

private theorem satMaturity_val_beq_zero (n : Nat) :
    ((satMaturity n).val == 0) = (n == 0) := by
  unfold satMaturity
  dsimp only
  cases n with
  | zero => rfl
  | succ k =>
    have hPos : min 400 (k + 1) ≠ 0 := by omega
    simp [beq_false_of_ne hPos]

private theorem array_map_satMaturity_findIdx?_zero (arr : Array Nat) :
    (arr.map satMaturity).findIdx? (fun x => x.val == 0) = arr.findIdx? (· == 0) := by
  cases h : arr.findIdx? (· == 0) with
  | none =>
    rw [Array.findIdx?_eq_none_iff] at h ⊢
    intro x hMem
    rcases Array.mem_map.mp hMem with ⟨n, hn, rfl⟩
    rw [satMaturity_val_beq_zero]
    exact h n hn
  | some idx =>
    rw [Array.findIdx?_eq_some_iff_getElem] at h ⊢
    obtain ⟨hLt, hHit, hPrev⟩ := h
    refine ⟨by rw [Array.size_map]; exact hLt, ?_, fun j hj => ?_⟩
    · rw [Array.getElem_map, satMaturity_val_beq_zero]
      exact hHit
    · rw [Array.getElem_map, satMaturity_val_beq_zero]
      exact hPrev j hj

def r2a2CapDummyState (w : WireInterface) (preL : R2A2CapLearned)
    (aux : R2A2CapAuxiliary) : WireState w :=
  { cfg := aux.cfg
    rng := aux.rng
    stepCount := aux.stepCount
    gtAccrual := aux.gtAccrual
    sparse := preL.sparse
    head :=
      { wLin := preL.wLin
        betaLin := preL.betaLin
        hLin := #[]
        wNl := preL.wNl
        betaNl := preL.betaNl
        hNl := #[]
        wBias := preL.wBias
        betaBias := preL.betaBias
        hBias := #[] }
    stats :=
      { fMean := preL.fMean
        fVar := preL.fVar
        rankUtil := preL.rankUtil
        unitAge := aux.unitAge }
    prev := none }

def r2a2CapNextPending (w : WireInterface)
    (preL postL : R2A2CapLearned) (aux : R2A2CapAuxiliary)
    (p : PolyPercept w.iface) (act : PolyAction w.iface) :
    Option (PrevRecord w.iface.maxActions.word.toNat) :=
  let dummy := r2a2CapDummyState w preL aux
  let obs := (encodeObsCosted defaultR2A2CapOps aux.cfg p.obs).val
  let fwd := (forwardBankCosted defaultR2A2CapOps dummy obs).val
  let qVals := (evalQValuesCosted defaultR2A2CapOps dummy obs fwd.1).val
  let qAct := getB32 qVals act.val
  let (featsPrev, pPrev, qPrev) :=
    match postL.unitAgeCap.findIdx? (fun x => x.val == 0) with
    | none => (fwd.1, fwd.2.1, fwd.2.2)
    | some u => (setB32 fwd.1 u .zero, setB32 fwd.2.1 u .zero, setB32 fwd.2.2 u .zero)
  some
    { obs := obs
      feats := featsPrev
      pPre := pPrev
      qPre := qPrev
      action := act
      qVal := qAct }

private theorem legalAct_eq_of_allowed {w : WireInterface}
    (mask : ActionMask w.iface.maxActions) (a b : Fin w.iface.maxActions.word.toNat)
    (hEq : a = b) (hAllow : mask.allowed[b] = true) :
    (if mask.allowed[a] = true then a else mask.firstLegal) = b := by
  subst hEq
  simp only [hAllow, ↓reduceIte]

private theorem forwardBankCosted_eq_dummy (w : WireInterface) (m : WireState w)
    (obs : Array Binary32) :
    forwardBankCosted defaultR2A2CapOps
        (r2a2CapDummyState w ((r2a2CapMemoryPartition w).learned m)
          ((r2a2CapMemoryPartition w).auxiliary m)) obs =
      forwardBankCosted defaultR2A2CapOps m obs := by
  unfold forwardBankCosted r2a2CapDummyState r2a2CapMemoryPartition
  rfl

private theorem evalQValuesCosted_eq_dummy (w : WireInterface) (m : WireState w)
    (obs feats : Array Binary32) :
    evalQValuesCosted defaultR2A2CapOps
        (r2a2CapDummyState w ((r2a2CapMemoryPartition w).learned m)
          ((r2a2CapMemoryPartition w).auxiliary m)) obs feats =
      evalQValuesCosted defaultR2A2CapOps m obs feats := by
  unfold evalQValuesCosted r2a2CapDummyState r2a2CapMemoryPartition
  rfl

private theorem stepCoreUpdate_prev_eq_findIdx? (w : WireInterface) (m : WireState w)
    (obs feats pPre qPre : Array Binary32) (act : Fin w.iface.maxActions.word.toNat)
    (qAct : Binary32) (rng1 : Acorn.Rng.Xoshiro256) (rew : Binary32)
    (hAgeSz : m.stats.unitAge.size = m.cfg.bankSize) :
    let res := (stepCoreUpdateCosted defaultR2A2CapOps w m obs feats pPre qPre
      act qAct rng1 rew).val
    let (featsPrev, pPrev, qPrev) :=
      match res.2.stats.unitAge.findIdx? (· == 0) with
      | none => (feats, pPre, qPre)
      | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero)
    res.2.prev = some
      { obs := obs
        feats := featsPrev
        pPre := pPrev
        qPre := qPrev
        action := act
        qVal := qAct } := by
  unfold stepCoreUpdateCosted
  simp only [costedBind_val, CostedWith.op_val]
  let st1 : AgentState w := { m with rng := rng1 }
  let st2 := (match st1.prev with
    | none => CostedWith.pure (σ := Acorn.R2A2Cap.R2A2CapSite) st1
    | some pr => learnFromPrevCosted defaultR2A2CapOps st1 pr rew qAct).val
  have hSt2 : st2.stats = m.stats ∧ st2.cfg = m.cfg := by
    dsimp only [st2]
    cases hP : st1.prev with
    | none =>
      simp only [CostedWith.pure_val]
      exact ⟨rfl, rfl⟩
    | some pr =>
      exact learnFromPrev_stats_cfg defaultR2A2CapOps st1 pr rew qAct
  have hSt3 := updateUtilities_unitAge_pos defaultR2A2CapOps st2 feats
    (by rw [hSt2.1, hSt2.2]; exact hAgeSz)
  let st3 := (updateUtilitiesCosted defaultR2A2CapOps st2 feats).val
  have hRep := applyGtReplacement_findIdx?_unitAge defaultR2A2CapOps
    { st3 with stepCount := st3.stepCount + 1 }
    (hSt3.2.1.trans (congrArg Config.bankSize hSt3.1.symm))
    hSt3.2.2
  exact congrArg (fun r? : Option Nat =>
    let (featsPrev, pPrev, qPrev) :=
      match r? with
      | none => (feats, pPre, qPre)
      | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero)
    some (PrevRecord.mk obs featsPrev pPrev qPrev act qAct)) hRep.symm

theorem r2a2CapStep_prev_eq_nextPending (w : WireInterface) (m : WireState w)
    (p : PolyPercept w.iface) (hWf : WellFormedState w m) :
    (r2a2CapStep w m p).2.prev =
      r2a2CapNextPending w
        ((r2a2CapMemoryPartition w).learned m)
        ((r2a2CapMemoryPartition w).learned (r2a2CapStep w m p).2)
        ((r2a2CapMemoryPartition w).auxiliary m)
        p
        (r2a2CapStep w m p).1 := by
  have hAgeSz : m.stats.unitAge.size = m.cfg.bankSize := by
    rw [hWf.cfgEq]
    exact hWf.unitAgeSize
  let obs := (encodeObsCosted defaultR2A2CapOps m.cfg p.obs).val
  let fwd := (forwardBankCosted defaultR2A2CapOps m obs).val
  let qVals := (evalQValuesCosted defaultR2A2CapOps m obs fwd.1).val
  let sel := (selectActionRawCosted defaultR2A2CapOps m.cfg qVals p.available m.rng).val
  let act := if p.available.allowed[sel.1] = true then sel.1 else p.available.firstLegal
  let qAct := getB32 qVals act.val
  let rew := admitOp defaultR2A2CapOps p.reward
  let res := (stepCoreUpdateCosted defaultR2A2CapOps w m obs fwd.1 fwd.2.1 fwd.2.2
    act qAct sel.2 rew).val
  have hCore : (stepCoreCosted defaultR2A2CapOps w m p.obs p.available rew).val = res := by
    unfold stepCoreCosted
    simp only [costedBind_val, CostedWith.ite_val, CostedWith.pure_val, firstLegalCosted_val]
    rfl
  have hResFst : res.1 = act := by
    dsimp only [res]
    unfold stepCoreUpdateCosted
    simp only [costedBind_val, CostedWith.op_val]
  have hActAllow : p.available.allowed[act] = true := by
    dsimp only [act]
    split
    · assumption
    · exact p.available.firstLegal_allowed
  have hActEq : (r2a2CapStep w m p).1 = act := by
    rw [r2a2CapStep_eq_with, r2a2CapStepWith_eq_costed_val]
    exact legalAct_eq_of_allowed p.available _ act ((congrArg Prod.fst hCore).trans hResFst)
      hActAllow
  have hStateEq : (r2a2CapStep w m p).2 = { res.2 with cfg := m.cfg } := by
    rw [r2a2CapStep_eq_with, r2a2CapStepWith_eq_costed_val]
    exact congrArg (fun x => { x.2 with cfg := m.cfg }) hCore
  rw [hActEq, hStateEq]
  dsimp only [r2a2CapNextPending]
  rw [forwardBankCosted_eq_dummy, evalQValuesCosted_eq_dummy]
  dsimp only [r2a2CapMemoryPartition]
  rw [array_map_satMaturity_findIdx?_zero]
  exact stepCoreUpdate_prev_eq_findIdx? w m obs fwd.1 fwd.2.1 fwd.2.2 act qAct sel.2 rew hAgeSz

theorem r2a2Cap_pendingMarkovOverwrite (w : WireInterface) :
    wireFactoryPendingOverwrite r2a2CapWireFactory w
      (r2a2CapMemoryPartition w) (WellFormedState w) :=
  r2a2CapPrevOverwriteLaw_of_step_prev_eq w (WellFormedState w) (r2a2CapNextPending w)
    (r2a2CapStep_prev_eq_nextPending w)

private theorem stateEquiv_symm {w : WireInterface} {s1 s2 : WireState w}
    (h : StateEquiv w s1 s2) : StateEquiv w s2 s1 := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  exact ⟨h2, h1, h3.symm, h4.symm, h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm,
    h12, h11, fun i => (h13 i).symm, h14.symm⟩

private theorem stateEquiv_trans {w : WireInterface} {s1 s2 s3 : WireState w}
    (h12 : StateEquiv w s1 s2) (h23 : StateEquiv w s2 s3) : StateEquiv w s1 s3 := by
  rcases h12 with ⟨a1, _, a3, a4, a5, a6, a7, a8, a9, a10, a11, _, a13, a14⟩
  rcases h23 with ⟨_, b2, b3, b4, b5, b6, b7, b8, b9, b10, _, b12, b13, b14⟩
  exact ⟨a1, b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6, a7.trans b7,
    a8.trans b8, a9.trans b9, a10.trans b10, a11, b12, fun i => (a13 i).trans (b13 i),
    a14.trans b14⟩

private theorem r2a2Cap_parts_eq_of_stateEquiv {w : WireInterface} {s1 s2 : WireState w}
    (h : StateEquiv w s1 s2) :
    (r2a2CapMemoryPartition w).learned s1 = (r2a2CapMemoryPartition w).learned s2 ∧
    (r2a2CapMemoryPartition w).credit s1 = (r2a2CapMemoryPartition w).credit s2 ∧
    (r2a2CapMemoryPartition w).pending s1 = (r2a2CapMemoryPartition w).pending s2 := by
  rcases h with ⟨_, _, _, _, _, hSp, hHd, hFM, hFV, hRU, hSz1, hSz2, hAge, hPr⟩
  have hAgeMap : s1.stats.unitAge.map satMaturity = s2.stats.unitAge.map satMaturity := by
    apply Array.ext
    · rw [Array.size_map, Array.size_map, hSz1, hSz2]
    · intro i hi1 hi2
      rw [Array.size_map] at hi1 hi2
      rw [Array.getElem_map, Array.getElem_map]
      have hAi := hAge i
      have hG1 : s1.stats.unitAge[i]?.getD 0 = s1.stats.unitAge[i]'hi1 := by
        rw [Array.getElem?_eq_getElem hi1]; rfl
      have hG2 : s2.stats.unitAge[i]?.getD 0 = s2.stats.unitAge[i]'hi2 := by
        rw [Array.getElem?_eq_getElem hi2]; rfl
      rw [hG1, hG2] at hAi
      exact Fin.ext hAi
  refine ⟨?_, ?_, hPr⟩
  · unfold r2a2CapMemoryPartition
    dsimp only
    rw [hSp, hHd, hFM, hFV, hRU, hAgeMap]
  · unfold r2a2CapMemoryPartition
    dsimp only
    rw [hHd]

theorem r2a2Cap_finiteBehavioralQuotient (w : WireInterface) (seed : UInt64) :
    FiniteBehavioralQuotient (r2a2CapPolyAgent w seed)
      (r2a2CapMemoryPartition w) (WellFormedState w) := by
  obtain ⟨L, hL⟩ := AcornVerif.R2A2CapContracts.r2a2CapSnapshot_finite w
  let quot : WireState w → R2A2CapSnapshot w :=
    fun s => (R2A2CapSnapshot.ofState w s).getD (r2a2CapSnapshotInit w seed)
  have hQuotWf : ∀ s (hWf : WellFormedState w s),
      quot s = R2A2CapSnapshot.ofWellFormed w s hWf := by
    intro s hWf
    dsimp only [quot]
    rw [R2A2CapSnapshot.ofState_ofWellFormed w s hWf]
    rfl
  have hEqOfQuot : ∀ m₁ m₂, WellFormedState w m₁ → WellFormedState w m₂ →
      quot m₁ = quot m₂ → StateEquiv w m₁ m₂ := by
    intro m₁ m₂ hw1 hw2 hq
    rw [hQuotWf m₁ hw1, hQuotWf m₂ hw2] at hq
    have h1 := R2A2CapSnapshot.toState_ofWellFormed_equiv w m₁ hw1
    have h2 := R2A2CapSnapshot.toState_ofWellFormed_equiv w m₂ hw2
    rw [hq] at h1
    exact stateEquiv_trans (stateEquiv_symm h1) h2
  refine ⟨R2A2CapSnapshot w, quot, L, fun m _ => hL (quot m), ?_, ?_⟩
  · intro m₁ m₂ p hw1 hw2 hq
    change WireState w at m₁ m₂
    have hEq := hEqOfQuot m₁ m₂ hw1 hw2 hq
    have hStep := r2a2CapStep_respects_stateEquiv w m₁ m₂ p hEq
    change (r2a2CapWireFactory.step w m₁ p).1 = (r2a2CapWireFactory.step w m₂ p).1 ∧
      quot (r2a2CapWireFactory.step w m₁ p).2 = quot (r2a2CapWireFactory.step w m₂ p).2
    rw [r2a2CapWireFactory_step_eq, r2a2CapWireFactory_step_eq]
    have hw1' := r2a2CapStep_preserves_wellFormed w m₁ p hw1
    have hw2' := r2a2CapStep_preserves_wellFormed w m₂ p hw2
    refine ⟨hStep.1, ?_⟩
    rw [hQuotWf _ hw1', hQuotWf _ hw2']
    exact R2A2CapSnapshot.ofWellFormed_stateEquiv w _ _ hw1' hw2' hStep.2
  · intro m₁ m₂ hw1 hw2 hq
    exact r2a2Cap_parts_eq_of_stateEquiv (hEqOfQuot m₁ m₂ hw1 hw2 hq)

theorem r2a2CapStep_nan_collision (w : WireInterface) (m : WireState w) :
    let p₁ := rewardPercept w.iface ⟨0x7fc00001⟩
    let p₂ := rewardPercept w.iface ⟨0x7fc00002⟩
    p₁ ≠ p₂ ∧ (r2a2CapStep w m p₁).2 = (r2a2CapStep w m p₂).2 := by
  refine ⟨fun hEq => ?_, ?_⟩
  · have hRew : (⟨0x7fc00001⟩ : Binary32) = ⟨0x7fc00002⟩ := congrArg PolyPercept.reward hEq
    exact absurd hRew (by decide)
  · have hAdm :
        admitOp defaultR2A2CapOps ⟨0x7fc00001⟩ = admitOp defaultR2A2CapOps ⟨0x7fc00002⟩ := by
      decide
    rw [r2a2CapStep_eq_with, r2a2CapStep_eq_with, r2a2CapStepWith_eq_costed_val,
      r2a2CapStepWith_eq_costed_val]
    dsimp only [rewardPercept]
    rw [hAdm]

def r2a2Cap_onceOnlyNoReplay (w : WireInterface) (seed : UInt64) :
    OnceOnlyNoReplay (r2a2CapPolyAgent w seed) (r2a2CapMemoryPartition w) R2A2CapSite :=
  r2a2Cap_onceOnlyNoReplay_of_inv_prevOverwrite w seed (WellFormedState w)
    (r2a2CapWireInit_wellFormed w seed)
    (fun m p hm => by
      rw [r2a2CapWireFactory_step_eq]
      exact r2a2CapStep_preserves_wellFormed w m p hm)
    (r2a2Cap_pendingMarkovOverwrite w)
    (r2a2Cap_finiteBehavioralQuotient w seed)

def r2a2Cap_strictOnceOnlyNoReplay (w : WireInterface) (seed : UInt64) :
    StrictOnceOnlyNoReplay (r2a2CapPolyAgent w seed) (r2a2CapMemoryPartition w) R2A2CapSite where
  toOnceOnlyNoReplay := r2a2Cap_onceOnlyNoReplay w seed
  no_raw_recall := noRawPerceptRecall_of_step_collision (r2a2CapPolyAgent w seed)
    (r2a2CapMemoryPartition w) (WellFormedState w) fun m _ => by
      change WireState w at m
      refine ⟨rewardPercept w.iface ⟨0x7fc00001⟩, rewardPercept w.iface ⟨0x7fc00002⟩,
        (r2a2CapStep_nan_collision w m).1, ?_⟩
      change (r2a2CapWireFactory.step w m _).2 = (r2a2CapWireFactory.step w m _).2
      rw [r2a2CapWireFactory_step_eq, r2a2CapWireFactory_step_eq]
      exact (r2a2CapStep_nan_collision w m).2

private theorem stepCoreUpdate_unitAge_pos_of_init (w : WireInterface) (m : WireState w)
    (obs feats pPre qPre : Array Binary32) (act : Fin w.iface.maxActions.word.toNat)
    (qAct : Binary32) (rng1 : Acorn.Rng.Xoshiro256) (rew : Binary32)
    (hCfg : m.cfg = Config.forWire w) (hPrev : m.prev = none)
    (hSc : m.stepCount = 0) (hGt : m.gtAccrual = Binary32.zero)
    (hSz : m.stats.unitAge.size = m.cfg.bankSize) :
    let u := (stepCoreUpdateCosted defaultR2A2CapOps w m obs feats pPre qPre
      act qAct rng1 rew).val.2.stats.unitAge
    u.size = m.cfg.bankSize ∧ ∀ j (hj : j < u.size), u[j]'hj ≠ 0 := by
  unfold stepCoreUpdateCosted
  simp only [costedBind_val, CostedWith.op_val, hPrev, CostedWith.pure_val]
  let st1 : AgentState w :=
    { cfg := m.cfg, rng := rng1, stepCount := m.stepCount, gtAccrual := m.gtAccrual,
      sparse := m.sparse, head := m.head, stats := m.stats, prev := none }
  let st3 := (updateUtilitiesCosted defaultR2A2CapOps st1 feats).val
  have hSt3 := updateUtilities_unitAge_pos defaultR2A2CapOps st1 feats hSz
  have hSc3 : st3.stepCount = 0 := by
    dsimp only [st3, st1]
    unfold updateUtilitiesCosted
    simp only [costedBind_val, CostedWith.op_val]
    exact hSc
  have hGt3 : st3.gtAccrual = Binary32.zero := by
    dsimp only [st3, st1]
    unfold updateUtilitiesCosted
    simp only [costedBind_val, CostedWith.op_val]
    exact hGt
  have hMatLt : ¬ st3.cfg.maturity ≤ st3.stepCount + 1 := by
    rw [hSt3.1, hCfg, hSc3]
    change ¬ 400 ≤ 0 + 1
    omega
  have hRepId : (applyGtReplacementCosted defaultR2A2CapOps
      { st3 with stepCount := st3.stepCount + 1 }).val.1.stats.unitAge =
      st3.stats.unitAge := by
    unfold applyGtReplacementCosted
    simp only [CostedWith.ite_val, costedBind_val, CostedWith.op_val, hMatLt, ↓reduceIte, hGt3]
    have hLt1 : (admitOp defaultR2A2CapOps Binary32.zero).less Binary32.one = true := by decide
    simp only [hLt1, ↓reduceIte]
  change (applyGtReplacementCosted defaultR2A2CapOps
      { st3 with stepCount := st3.stepCount + 1 }).val.1.stats.unitAge.size = m.cfg.bankSize ∧
    ∀ (j : Nat) hj, (applyGtReplacementCosted defaultR2A2CapOps
      { st3 with stepCount := st3.stepCount + 1 }).val.1.stats.unitAge[j]'hj ≠ 0
  rw [hRepId]
  exact hSt3.2

private theorem r2a2Cap_step1_unitAgeCap_ne (w : WireInterface) (seed : UInt64)
    (p : PolyPercept w.iface) :
    let s0 : WireState w := (r2a2CapPolyAgent w seed).initial
    let s1 : WireState w := ((r2a2CapPolyAgent w seed).act s0 p).2
    (r2a2CapMemoryPartition w).learned s1 ≠ (r2a2CapMemoryPartition w).learned s0 := by
  let s0 : WireState w := r2a2CapWireFactory.init w seed
  let s1 : WireState w := (r2a2CapStep w s0 p).2
  change (r2a2CapMemoryPartition w).learned (r2a2CapWireFactory.step w s0 p).2 ≠
    (r2a2CapMemoryPartition w).learned s0
  rw [r2a2CapWireFactory_step_eq]
  intro hEq
  have hInitEq : s0 = AgentState.initial w (Config.forWire w) seed :=
    r2a2CapWireFactory_init_eq w seed
  have hCfg0 : s0.cfg = Config.forWire w := r2a2CapWireFactory_init_cfg w seed
  have hSz0 : s0.stats.unitAge.size = s0.cfg.bankSize := by
    rw [hCfg0]
    exact (r2a2CapWireInit_wellFormed w seed).unitAgeSize
  have hPrev0 : s0.prev = none := by
    rw [hInitEq]
    exact (AgentState.initial_sizes w (Config.forWire w) seed).2.1
  have hSc0 : s0.stepCount = 0 := by
    rw [hInitEq]
    exact (AgentState.initial_sizes w (Config.forWire w) seed).1
  have hGt0 : s0.gtAccrual = Binary32.zero := by
    rw [hInitEq]
    rfl
  have hAge0 : s0.stats.unitAge[0]? = some 0 := by
    rw [hInitEq]
    change (Array.replicate (Config.forWire w).bankSize 0)[0]? = some 0
    have hB : (Config.forWire w).bankSize = 64 := rfl
    rw [hB]
    decide
  have hAgePos1 :
      s1.stats.unitAge.size = s0.cfg.bankSize ∧
      ∀ j (hj : j < s1.stats.unitAge.size), s1.stats.unitAge[j]'hj ≠ 0 := by
    have hStepEq : s1 =
        { (stepCoreCosted defaultR2A2CapOps w s0 p.obs p.available
            (admitOp defaultR2A2CapOps p.reward)).val.2 with cfg := s0.cfg } := by
      dsimp only [s1]
      rw [r2a2CapStep_eq_with, r2a2CapStepWith_eq_costed_val]
    rw [hStepEq]
    dsimp only
    unfold stepCoreCosted
    simp only [costedBind_val, CostedWith.ite_val, CostedWith.pure_val, firstLegalCosted_val]
    exact stepCoreUpdate_unitAge_pos_of_init w s0 _ _ _ _ _ _ _ _ hCfg0 hPrev0 hSc0 hGt0 hSz0
  have hCapEq := congrArg (fun l : R2A2CapLearned => l.unitAgeCap[0]?) hEq
  dsimp only [r2a2CapMemoryPartition] at hCapEq
  have hBankPos : 0 < (Config.forWire w).bankSize := by change 0 < 64; omega
  have hLt0 : 0 < s0.stats.unitAge.size := by rw [hSz0, hCfg0]; exact hBankPos
  have hLt1 : 0 < s1.stats.unitAge.size := by rw [hAgePos1.1, hCfg0]; exact hBankPos
  have h0 : (s0.stats.unitAge.map satMaturity)[0]? = some ⟨0, by decide⟩ := by
    rw [Array.getElem?_eq_getElem (by rw [Array.size_map]; exact hLt0), Array.getElem_map]
    have hG0 : s0.stats.unitAge[0]'hLt0 = 0 := by
      have hG := Array.getElem?_eq_getElem hLt0
      rw [hAge0] at hG
      exact (Option.some.inj hG).symm
    rw [hG0]
    rfl
  have h1 : (s1.stats.unitAge.map satMaturity)[0]? =
      some (satMaturity (s1.stats.unitAge[0]'hLt1)) := by
    rw [Array.getElem?_eq_getElem (by rw [Array.size_map]; exact hLt1), Array.getElem_map]
  rw [h0, h1] at hCapEq
  have hValEq := congrArg Fin.val (Option.some.inj hCapEq)
  have hNe0 := hAgePos1.2 0 hLt1
  unfold satMaturity at hValEq
  dsimp only at hValEq
  omega

theorem r2a2CapMemoryPartition_nonVacuous (w : WireInterface) (seed : UInt64) :
    NonVacuousLearnedPartition (r2a2CapMemoryPartition w) :=
  let p0 := rewardPercept w.iface Binary32.zero
  let s0 : WireState w := (r2a2CapPolyAgent w seed).initial
  let s1 : WireState w := ((r2a2CapPolyAgent w seed).act s0 p0).2
  ⟨(r2a2CapMemoryPartition w).learned s1, (r2a2CapMemoryPartition w).learned s0,
    r2a2Cap_step1_unitAgeCap_ne w seed p0⟩

theorem r2a2Cap_not_counterfactuallyFrozen (w : WireInterface) (seed : UInt64) :
    ¬ PolyCounterfactuallyFrozen (r2a2CapPolyAgent w seed) (r2a2CapMemoryPartition w)
      (r2a2CapPolyAgent w seed).initial := by
  intro hFrozen
  let p0 := rewardPercept w.iface Binary32.zero
  exact r2a2Cap_step1_unitAgeCap_ne w seed p0 (hFrozen (fun _ => p0) 1)

def r2a2CapWireFactory_onceOnly :
    PolyWireFactoryOnceOnly r2a2CapWireFactory r2a2CapMemoryPartition (fun _ => R2A2CapSite) where
  legal w _ := r2a2CapWireFactory_legal w
  contract w _ seed := r2a2Cap_onceOnlyNoReplay w seed

theorem r2a2Cap_directCountUpTo_le_one (w : WireInterface) (seed : UInt64)
    (horizon : Nat) (site : R2A2CapSite) (experience : Nat) :
    directCountUpTo (r2a2Cap_onceOnlyNoReplay w seed).trace horizon site experience ≤ 1 :=
  (r2a2Cap_onceOnlyNoReplay w seed).directCountUpTo_le_one horizon site experience

theorem r2a2Cap_directCountUpTo_eq_one (w : WireInterface) (seed : UInt64)
    (horizon : Nat) {experience : Nat} (hlt : experience < horizon) :
    directCountUpTo (r2a2Cap_onceOnlyNoReplay w seed).trace
      horizon .tdSparseAndStats experience = 1 :=
  (r2a2Cap_onceOnlyNoReplay w seed).directCountUpTo_eq_one_of_mem horizon .tdSparseAndStats hlt
    (wireFactoryOnceOnlyOfSingleStage_mem_stageEvents r2a2CapWireFactory r2a2CapWireFactory_legal
      w seed (r2a2CapMemoryPartition w) (WellFormedState w)
      (r2a2CapWireInit_wellFormed w seed)
      (fun m p hm => by
        rw [r2a2CapWireFactory_step_eq]
        exact r2a2CapStep_preserves_wellFormed w m p hm)
      R2A2CapSite.tdSparseAndStats (r2a2Cap_pendingMarkovOverwrite w)
      (r2a2Cap_finiteBehavioralQuotient w seed))

def r2a2Cap_onceOnlyNoReplay_resume (w : WireInterface) (seed : UInt64)
    (world : PolyWorld w.iface) (start : world.State) (checkpoint : Nat) :
    OnceOnlyNoReplay
      ((r2a2CapPolyAgent w seed).resume (memoryAt world (r2a2CapPolyAgent w seed) start checkpoint))
      (r2a2CapMemoryPartition w) R2A2CapSite :=
  (r2a2Cap_onceOnlyNoReplay w seed).resume _
    ((r2a2Cap_onceOnlyNoReplay w seed).inv_memoryAt world start checkpoint)

theorem r2a2Cap_checkpointRoundtrip_onceOnly (w : WireInterface) (seed : UInt64)
    (fmt : Format (WireState w)) (hLawful : fmt.Lawful)
    (world : PolyWorld w.iface) (start : world.State) (checkpoint : Nat) :
    let cert := r2a2Cap_onceOnlyNoReplay w seed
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
  (r2a2Cap_onceOnlyNoReplay w seed).checkpointRoundtrip_resume fmt hLawful world start checkpoint

theorem r2a2CapWireFactory_onceOnly_certified :
    ∃ cert : PolyWireFactoryOnceOnly r2a2CapWireFactory r2a2CapMemoryPartition
        (fun _ => R2A2CapSite),
      (∀ w seed horizon site experience,
        directCountUpTo (cert.contract w (r2a2CapWireFactory_admitInterface_eq w) seed).trace
          horizon site experience ≤ 1) ∧
      (∀ w seed horizon experience, experience < horizon →
        directCountUpTo (cert.contract w (r2a2CapWireFactory_admitInterface_eq w) seed).trace
          horizon .tdSparseAndStats experience = 1) :=
  ⟨r2a2CapWireFactory_onceOnly,
    fun w seed horizon site experience =>
      r2a2Cap_directCountUpTo_le_one w seed horizon site experience,
    fun w seed horizon _ hlt =>
      r2a2Cap_directCountUpTo_eq_one w seed horizon hlt⟩

end AcornVerif.R2A2CapOnceOnly
