module

public import AcornContractsVerif.OnceOnly
public import AcornPrimitives.R2A2Cap
public import AcornVerif.Intent.OneStream

@[expose] public section

namespace AcornVerif.R2A2CapOnceOnly

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap
open AcornVerif.PolyKernel AcornVerif.OnceOnly AcornVerif.Intent

inductive R2A2CapSite where
  | tdSparseAndStats
  | idbdMetaTraces
  | sparseBankGt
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

def r2a2CapStepStages (w : WireInterface) :
    List (StepStage (WireState w) w.iface R2A2CapSite) :=
  [⟨.direct .tdSparseAndStats .arriving, fun m p => (r2a2CapWireFactory.step w m p).2⟩]

theorem r2a2CapStepStages_sound (w : WireInterface) :
    ∀ st ∈ r2a2CapStepStages w, StageSound (r2a2CapMemoryPartition w) st := by
  intro st hMem
  unfold r2a2CapStepStages at hMem
  rw [List.mem_singleton] at hMem
  subst hMem
  trivial

theorem r2a2CapStepStages_onceOnly (w : WireInterface) :
    OnceOnlyEvents (stageEvents (r2a2CapStepStages w)) := by
  refine ⟨?_, List.nodup_singleton R2A2CapSite.tdSparseAndStats⟩
  intro s src hMem
  simp only [stageEvents, r2a2CapStepStages, List.map_singleton, List.mem_singleton] at hMem
  exact (ConsumptionEvent.direct.inj hMem).2

theorem r2a2CapStepStages_noReset (w : WireInterface) :
    NoAgentReset (stageEvents (r2a2CapStepStages w)) := by
  intro hMem
  simp only [stageEvents, r2a2CapStepStages, List.map_singleton, List.mem_singleton] at hMem
  cases hMem

def r2a2Cap_stepTraceOnceOnly (w : WireInterface) (seed : UInt64) :
    StepTraceOnceOnly (r2a2CapPolyAgent w seed) R2A2CapSite where
  part := r2a2CapMemoryPartition w
  Inv := R2A2CapInv w
  inv_init := r2a2CapInv_init w seed
  inv_step m p hm := r2a2CapInv_step w m p hm
  stages := r2a2CapStepStages w
  exec_sound _ _ _ := rfl
  stages_sound := r2a2CapStepStages_sound w
  onceOnly := r2a2CapStepStages_onceOnly w
  noReset := r2a2CapStepStages_noReset w

def r2a2CapWireFactory_stepTraceOnceOnly :
    PolyWireFactoryStepTraceOnceOnly r2a2CapWireFactory (fun _ => R2A2CapSite) where
  legal w _ := r2a2CapWireFactory_legal w
  contract w _ seed := r2a2Cap_stepTraceOnceOnly w seed

theorem r2a2Cap_directCountUpTo_le_one (w : WireInterface) (seed : UInt64)
    (horizon : Nat) (site : R2A2CapSite) (experience : Nat) :
    directCountUpTo (r2a2Cap_stepTraceOnceOnly w seed).trace horizon site experience ≤ 1 :=
  (r2a2Cap_stepTraceOnceOnly w seed).directCountUpTo_le_one horizon site experience

theorem r2a2Cap_directCountUpTo_eq_one (w : WireInterface) (seed : UInt64)
    (horizon : Nat) {experience : Nat} (hlt : experience < horizon) :
    directCountUpTo (r2a2Cap_stepTraceOnceOnly w seed).trace horizon .tdSparseAndStats experience =
      1 :=
  (r2a2Cap_stepTraceOnceOnly w seed).directCountUpTo_eq_one_of_mem horizon .tdSparseAndStats hlt
    (List.mem_map.mpr
      ⟨⟨.direct .tdSparseAndStats .arriving, fun m p => (r2a2CapWireFactory.step w m p).2⟩,
        List.mem_cons_self .., rfl⟩)

theorem r2a2Cap_directCountUpTo_eq_zero_of_ge (w : WireInterface) (seed : UInt64)
    (horizon : Nat) (site : R2A2CapSite) {experience : Nat} (hle : horizon ≤ experience) :
    directCountUpTo (r2a2Cap_stepTraceOnceOnly w seed).trace horizon site experience = 0 :=
  (r2a2Cap_stepTraceOnceOnly w seed).directCountUpTo_eq_zero_of_ge horizon site hle

def r2a2Cap_stepTraceOnceOnly_resume (w : WireInterface) (seed : UInt64)
    (world : PolyWorld w.iface) (start : world.State) (checkpoint : Nat) :
    StepTraceOnceOnly
      ((r2a2CapPolyAgent w seed).resume (memoryAt world (r2a2CapPolyAgent w seed) start checkpoint))
      R2A2CapSite :=
  (r2a2Cap_stepTraceOnceOnly w seed).resume _
    ((r2a2Cap_stepTraceOnceOnly w seed).inv_memoryAt world start checkpoint)

theorem r2a2Cap_session_step_preserves (w : WireInterface) (m : WireState w) (n : Nat)
    (sp : StepPercept w.iface) (hIdx : sp.stepIndex.toNat = n) (hInv : R2A2CapInv w m) :
    let out := r2a2CapWireFactory.step w m sp.percept
    Session.step (r2a2CapWireFactory.opsFor w) (.active m n) (.stepPercept sp) =
      .ok (.stepAction ⟨sp.stepIndex, out.1⟩, .active out.2 (n + 1)) ∧
      R2A2CapInv w out.2 :=
  ⟨session_step_matches_wireFactoryToPolyAgent r2a2CapWireFactory w 0
      (r2a2CapWireFactory_legal w) m n sp hIdx,
    r2a2CapInv_step w m sp.percept hInv⟩

def r2a2CapObservedEvents (w : WireInterface) (m : WireState w) (p : PolyPercept w.iface) :
    List (ConsumptionEvent R2A2CapSite) :=
  let next := (r2a2CapWireFactory.step w m p).2
  let isReset := decide (next.stepCount < m.stepCount) || (m.prev.isSome && next.prev.isNone)
  let stepDelta := next.stepCount - m.stepCount
  List.replicate stepDelta (.direct .tdSparseAndStats .arriving) ++
    [.creditTrace .idbdMetaTraces, .unitTurnover .sparseBankGt,
     .stateMaintenance .pendingTransition] ++
    if isReset then [.reset] else []

theorem r2a2CapObservedEvents_eq (w : WireInterface) (m : WireState w) (p : PolyPercept w.iface) :
    r2a2CapObservedEvents w m p =
      [.direct .tdSparseAndStats .arriving,
       .creditTrace .idbdMetaTraces,
       .unitTurnover .sparseBankGt,
       .stateMaintenance .pendingTransition] := by
  have hStep := r2a2CapWireFactory_step_eq w m p
  have hCount : (r2a2CapWireFactory.step w m p).2.stepCount = m.stepCount + 1 := by
    rw [hStep]
    exact r2a2CapStep_stepCount w m p
  have hPrevSome : (r2a2CapWireFactory.step w m p).2.prev.isSome = true := by
    rw [hStep]
    exact r2a2CapStep_prev_isSome w m p
  have hPrevNone : (r2a2CapWireFactory.step w m p).2.prev.isNone = false := by
    cases h : (r2a2CapWireFactory.step w m p).2.prev with
    | none => simp [h] at hPrevSome
    | some _ => rfl
  have hNotLt : ¬ (m.stepCount + 1 < m.stepCount) := by omega
  have hDelta : m.stepCount + 1 - m.stepCount = 1 := by omega
  unfold r2a2CapObservedEvents
  dsimp only
  rw [hCount, hPrevNone, hDelta, decide_eq_false hNotLt]
  simp

theorem r2a2CapObservedEvents_onceOnly (w : WireInterface) (m : WireState w)
    (p : PolyPercept w.iface) :
    OnceOnlyEvents (r2a2CapObservedEvents w m p) ∧ NoAgentReset (r2a2CapObservedEvents w m p) := by
  rw [r2a2CapObservedEvents_eq]
  refine ⟨⟨?_, List.nodup_singleton R2A2CapSite.tdSparseAndStats⟩, ?_⟩
  · intro s src hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with hEq | hEq | hEq | hEq
    · exact (ConsumptionEvent.direct.inj hEq).2
    · cases hEq
    · cases hEq
    · cases hEq
  · intro hMem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with hEq | hEq | hEq | hEq <;> cases hEq

def r2a2CapOneStreamAgent (w : WireInterface) (seed : UInt64)
    (W : WorldInterface.World) (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (decodeAct : PolyAction w.iface → W.Act) :
    WorldInterface.Agent W.Obs W.Act where
  Memory := WireState w
  initial := r2a2CapWireFactory.init w seed
  act m pair :=
    let out := r2a2CapWireFactory.step w m (perceptOf pair)
    (decodeAct out.1, out.2)

def r2a2CapOneStreamLearner (w : WireInterface) (seed : UInt64)
    (W : WorldInterface.World) (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (decodeAct : PolyAction w.iface → W.Act)
    (cost : WireState w → W.Obs × Rat → Nat)
    (back : WireState w → WireState w) : OneStream.Learner :=
  OneStream.learner W
    (r2a2CapOneStreamAgent w seed W perceptOf decodeAct)
    (fun m pair => (r2a2CapObservedEvents w m (perceptOf pair)).map toOneStreamUpdate)
    cost
    back

theorem r2a2Cap_oneStream_clauses (w : WireInterface) (seed : UInt64)
    (W : WorldInterface.World) (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (decodeAct : PolyAction w.iface → W.Act)
    (cost : WireState w → W.Obs × Rat → Nat)
    (back : WireState w → WireState w) :
    let L := r2a2CapOneStreamLearner w seed W perceptOf decodeAct cost back
    OneStream.learnsOnArrival.holds L ∧
      OneStream.learnsEveryStep.holds L ∧
      OneStream.plansEveryStep.holds L ∧
      OneStream.neverResetsItself.holds L ∧
      OneStream.keepsItsMemory.holds L := by
  intro L
  have hUpd : ∀ (m : L.Memory) (pair : L.Obs × Rat),
      L.updates m pair = [.learn (.stream 0), .other, .other, .other] := by
    intro m pair
    have hEq := r2a2CapObservedEvents_eq w m (perceptOf pair)
    change (r2a2CapObservedEvents w m (perceptOf pair)).map toOneStreamUpdate = _
    rw [hEq]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ins t s m _
    change OneStream.learnCount (L.updates m (L.given s m (ins t))) ≤ 1 ∧
      ∀ d, OneStream.Update.learn d ∈ L.updates m (L.given s m (ins t)) → d = .stream 0
    rw [hUpd]
    refine ⟨by decide, fun d hMem => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with hEq | hEq | hEq | hEq
    · exact OneStream.Update.learn.inj hEq
    · cases hEq
    · cases hEq
    · cases hEq
  · intro _ ins t s m _
    change ∃ d, OneStream.Update.learn d ∈ L.updates m (L.given s m (ins t))
    rw [hUpd]
    exact ⟨.stream 0, List.mem_cons_self ..⟩
  · rintro ⟨ins, t, s, m, _, hPlan⟩
    change OneStream.Update.plan ∈ L.updates m (L.given s m (ins t)) at hPlan
    rw [hUpd] at hPlan
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hPlan
    rcases hPlan with hEq | hEq | hEq | hEq <;> cases hEq
  · intro ins t s m _ hReset
    change OneStream.Update.reset ∈ L.updates m (L.given s m (ins t)) at hReset
    rw [hUpd] at hReset
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hReset
    rcases hReset with hEq | hEq | hEq | hEq <;> cases hEq
  · intro ins t s m _
    rfl

theorem r2a2Cap_twoStep_learned_entry (w : WireInterface) (seed : UInt64)
    (p0 p1 : PolyPercept w.iface) (hRew : p1.reward = Binary32.one) :
    let s0 := (r2a2CapPolyAgent w seed).initial
    let s1 := ((r2a2CapPolyAgent w seed).act s0 p0).2
    let s2 := ((r2a2CapPolyAgent w seed).act s1 p1).2
    ∃ pa : Fin w.iface.maxActions.word.toNat,
      ((r2a2CapMemoryPartition w).learned s1).wBias[pa.val]? = some .zero ∧
      ((r2a2CapMemoryPartition w).learned s2).wBias[pa.val]? = some twoStepBiasNewConst :=
  r2a2CapStep_twoStep_wBias_entry w seed p0 p1 hRew

def R2A2CapPrevOverwriteLaw (w : WireInterface) : Prop :=
  PendingMarkovOverwrite (r2a2CapPolyAgent w 0) (r2a2CapMemoryPartition w) (R2A2CapInv w)

def r2a2Cap_onceOnlyNoReplay_of_prevOverwrite (w : WireInterface) (seed : UInt64)
    (hPrev : R2A2CapPrevOverwriteLaw w) :
    OnceOnlyNoReplay (r2a2CapPolyAgent w seed) R2A2CapSite where
  toStepTraceOnceOnly := r2a2Cap_stepTraceOnceOnly w seed
  pending_overwrite := hPrev

def r2a2CapWireFactory_onceOnly_of_prevOverwrite
    (hPrev : ∀ w, R2A2CapPrevOverwriteLaw w) :
    PolyWireFactoryOnceOnly r2a2CapWireFactory (fun _ => R2A2CapSite) where
  legal w _ := r2a2CapWireFactory_legal w
  contract w _ seed := r2a2Cap_onceOnlyNoReplay_of_prevOverwrite w seed (hPrev w)

end AcornVerif.R2A2CapOnceOnly
