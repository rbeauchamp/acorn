module

public import AcornContracts.Composition
public import AcornContractsVerif.Capacity
public import AcornContractsVerif.Comparators
public import AcornVerif.CuedDoorsPupil
public import AcornVerif.CurrentGridWorld
public import AcornContractsVerif.Frame2
public import AcornContractsVerif.PolyKernel
public import AcornContractsVerif.Targets.TrackBRung

@[expose] public section

namespace AcornVerif.Targets.RLComparators
open Acorn Acorn.Features Acorn.Handcrafted Acorn.Poly Acorn.Composition Acorn.Checkpoint
open AcornVerif.Kernel AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2
open AcornVerif.CurrentGridWorld AcornVerif.Targets.TrackBRung

def polyGridInterface : PolyInterface :=
  PolyInterface.ofFixed Grid.interface

theorem polyGridInterface_actions : polyGridInterface.maxActions.word.toNat = 9 := by decide

theorem polyGridInterface_four : 4 ≤ Grid.interface.actions.word.toNat := by decide

theorem polyGridInterface_two : 2 ≤ polyGridInterface.maxActions.word.toNat := by decide

theorem polyGridInterface_hasTok : 1 ≤ polyGridInterface.maxTokens := by decide

def gridDefaultPercept : Percept Grid.interface :=
  Grid.percept .complete CurrentGridWorld.blank .zero false

def polyGridWorld (config : Host.WorldConfig) (mode : TaskFeatureMode) :
    PolyWorld polyGridInterface :=
  PolyWorld.ofKernel (CurrentGridWorld.gridWorld config mode)

def polyReachClass (config : Host.WorldConfig) (mode : TaskFeatureMode)
    (live : CurrentGridWorld.Live config) : PolyWorldClass polyGridInterface :=
  PolyWorldClass.ofKernel (CurrentGridWorld.reachClass config mode live)

def polyGridComparator (stream : Rng.Xoshiro256) : PolyAgent polyGridInterface :=
  PolyAgent.ofKernelWith (CurrentGridWorld.comparator stream) (fun _ => gridDefaultPercept)

def chargeWork {α : Type} : ℕ → α → CostedWith Unit α
  | 0, a => CostedWith.pure a
  | 1, a => CostedWith.op () a
  | n + 2, a => CostedWith.charge () (chargeWork (n + 1) a)

theorem chargeWork_val {α : Type} : ∀ (n : ℕ) (a : α), (chargeWork n a).val = a
  | 0, a => CostedWith.pure_val a
  | 1, a => CostedWith.op_val () a
  | n + 2, a => (CostedWith.charge_val () _).trans (chargeWork_val (n + 1) a)

theorem chargeWork_within {α : Type} : ∀ (n : ℕ) (a : α) (κ : Unit → ℕ),
    (chargeWork n a).Within κ (n * κ ())
  | 0, a, κ => by
    simp only [chargeWork, Nat.zero_mul]
    exact CostedWith.pure_within (σ := Unit) a κ
  | 1, a, κ => by
    simp only [chargeWork, Nat.one_mul]
    exact CostedWith.op_within () a κ
  | n + 2, a, κ => by
    simp only [chargeWork]
    have h := CostedWith.charge_within (site := ()) (chargeWork_within (n + 1) a κ)
    refine CostedWith.Within.mono h ?_
    show κ () + (n + 1) * κ () ≤ (n + 2) * κ ()
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.two_mul]
    omega

def exactCodecOfBounded {α : Type} {format : Format α} (be : format.BoundedExact) :
    ExactCodec α Unit where
  format := format
  exact := be.exact
  budget :=
    { maxBytes := be.bounds.maxBytes
      encodeWorkBound := be.bounds.maxEncodeSteps
      decodeWorkBound := be.bounds.maxDecodeSteps
      memoryBoundBytes := be.bounds.maxHeapBytes }
  encodedBounded := be.encodedBounded
  encodeCosted v := chargeWork be.bounds.maxEncodeSteps (format.encode v)
  decodeCosted bytes := chargeWork be.bounds.maxDecodeSteps (format.decode bytes)
  encodeMatches v := chargeWork_val _ _
  decodeMatches bytes := chargeWork_val _ _
  encodeWork κ := be.bounds.maxEncodeSteps * κ ()
  decodeWork κ := be.bounds.maxDecodeSteps * κ ()
  encodeWithin κ v := chargeWork_within _ _ κ
  decodeWithin κ bytes := chargeWork_within _ _ κ
  encodeUnitBound := by simp
  decodeUnitBound := by simp

theorem exactCodecOfBounded_polyCodecWithin {iface : PolyInterface} (agent : PolyAgent iface)
    {format : Format agent.Memory} (be : format.BoundedExact) :
    PolyCodecWithin agent be.bounds.maxBytes be.bounds.maxEncodeSteps
      be.bounds.maxDecodeSteps be.bounds.maxHeapBytes :=
  ⟨Unit, exactCodecOfBounded be, le_rfl, le_rfl, le_rfl, le_rfl, be.bounds.bytesLeHeap⟩

def sensorWordFormat_boundedExact : sensorWordFormat.BoundedExact :=
  Format.map_boundedExact
    (Format.pair_boundedExact
      (Format.ofCodecBounded u64Codec_boundedCanonical)
      (Format.ofCodecBounded u64Codec_boundedCanonical))
    (fun word => by cases word; rfl)
    (fun pair => by rcases pair with ⟨c, v⟩; rfl)

def xoshiro256Format : Format Rng.Xoshiro256 :=
  ((u64Codec.format.pair u64Codec.format).pair (u64Codec.format.pair u64Codec.format)).map
    (fun nested => ⟨nested.1.1, nested.1.2, nested.2.1, nested.2.2⟩)
    (fun stream => ((stream.s0, stream.s1), (stream.s2, stream.s3)))

def xoshiro256Format_boundedExact : xoshiro256Format.BoundedExact :=
  Format.map_boundedExact
    (Format.pair_boundedExact
      (Format.pair_boundedExact
        (Format.ofCodecBounded u64Codec_boundedCanonical)
        (Format.ofCodecBounded u64Codec_boundedCanonical))
      (Format.pair_boundedExact
        (Format.ofCodecBounded u64Codec_boundedCanonical)
        (Format.ofCodecBounded u64Codec_boundedCanonical)))
    (fun stream => by cases stream; rfl)
    (fun nested => by
      rcases nested with ⟨⟨a, b⟩, ⟨c, d⟩⟩
      rfl)

def xoshiro256Bounds : CodecResourceBounds :=
  xoshiro256Format_boundedExact.bounds

theorem xoshiro256Bounds_maxBytes : xoshiro256Bounds.maxBytes = 32 := rfl

theorem xoshiro256Format_exact : xoshiro256Format.Exact :=
  xoshiro256Format_boundedExact.exact

theorem xoshiro256Format_length (stream : Rng.Xoshiro256) :
    (xoshiro256Format.encode stream).length = 32 := by
  simp [xoshiro256Format, Format.map, Format.filterMap, Format.pair, Codec.format,
    u64Codec, Codec.iso, wordCodec, encodeNat_length]

def xoshiro256ExactCodec : ExactCodec Rng.Xoshiro256 Unit :=
  exactCodecOfBounded xoshiro256Format_boundedExact

theorem polyGridComparator_codecWithin (stream : Rng.Xoshiro256) :
    PolyCodecWithin (polyGridComparator stream)
      xoshiro256Bounds.maxBytes xoshiro256Bounds.maxEncodeSteps
      xoshiro256Bounds.maxDecodeSteps xoshiro256Bounds.maxHeapBytes :=
  exactCodecOfBounded_polyCodecWithin (polyGridComparator stream) xoshiro256Format_boundedExact

theorem polyGridComparator_openLoop (stream : Rng.Xoshiro256) :
    PolyOpenLoop (polyGridComparator stream) :=
  ⟨fun s => (Host.baselineAction s).2,
    fun s mask =>
      let res := CurrentGridWorld.code (Host.baselineAction s).1
      if mask.allowed[res] = true then res else mask.firstLegal,
    fun _ _ => rfl⟩

theorem polyGridComparator_experienceFree (stream : Rng.Xoshiro256) :
    PolyExperienceFree (polyGridComparator stream) :=
  (polyGridComparator_openLoop stream).experienceFree

theorem polyGridComparator_freezesOnClass (family : PolyWorldClass polyGridInterface)
    (stream : Rng.Xoshiro256) (cutoff : ℕ) :
    PolyFreezesOnClass family (polyGridComparator stream) cutoff :=
  (polyGridComparator_experienceFree stream).freezesOnClass family cutoff

theorem polyGridComparator_freezesWithWindowOnClass (family : PolyWorldClass polyGridInterface)
    (stream : Rng.Xoshiro256) (cutoff w : ℕ) :
    PolyFreezesWithWindowOnClass family (polyGridComparator stream) cutoff w :=
  (polyGridComparator_experienceFree stream).freezesWithWindowOnClass family cutoff w

theorem polyGridComparator_runsAsRewardOnly (family : PolyWorldClass polyGridInterface)
    (stream : Rng.Xoshiro256) :
    PolyRunsAsRewardOnly family (polyGridComparator stream) :=
  polySignalOnly_runsAsRewardOnly fun mem p₁ p₂ _ hAvail _ => by
    change (if p₁.available.allowed[CurrentGridWorld.code (Host.baselineAction mem).1] = true then
        CurrentGridWorld.code (Host.baselineAction mem).1 else p₁.available.firstLegal,
      (Host.baselineAction mem).2) =
      (if p₂.available.allowed[CurrentGridWorld.code (Host.baselineAction mem).1] = true then
        CurrentGridWorld.code (Host.baselineAction mem).1 else p₂.available.firstLegal,
      (Host.baselineAction mem).2)
    rw [hAvail]

theorem polyOpenLoop_toKernel {fixed : Features.Interface}
    {agent : PolyAgent (PolyInterface.ofFixed fixed)} (openLoop : PolyOpenLoop agent) :
    Kernel.OpenLoop agent.toKernel := by
  obtain ⟨advance, choose, law⟩ := openLoop
  refine ⟨advance, fun memory => choose memory (ActionMask.all fixed.actions),
    fun memory percept => ?_⟩
  exact law memory (PolyPercept.ofFixed percept)

def PolyReachesGoal (config : Host.WorldConfig) (mode : TaskFeatureMode)
    (live : CurrentGridWorld.Live config) (cap : ℕ)
    (agent : PolyAgent polyGridInterface) (target : Host.Position) : Prop :=
  ∃ time, 1 ≤ time ∧ time ≤ cap ∧
    ∃ reached,
      PolyKernel.stateAt ((polyReachClass config mode live).world target) agent
        ((polyReachClass config mode live).start target) time = some reached ∧
      reached.world.goalSatisfied = true

theorem polyReachesGoal_iff_toKernel (config : Host.WorldConfig) (mode : TaskFeatureMode)
    (live : CurrentGridWorld.Live config) (cap : ℕ)
    (agent : PolyAgent polyGridInterface) (target : Host.Position) :
    PolyReachesGoal config mode live cap agent target ↔
      Kernel.Solves (CurrentGridWorld.reachClass config mode live)
        (fun _ => CurrentGridWorld.completion config mode cap) agent.toKernel target := by
  constructor
  · rintro ⟨time, low, high, reached, hState, hDone⟩
    refine ⟨time, low, high, reached, ?_, hDone⟩
    exact (PolyKernel.stateAt_ofKernel_toKernel (CurrentGridWorld.gridWorld config mode)
      agent _ time).symm.trans hState
  · rintro ⟨time, low, high, reached, hPath, hDone⟩
    refine ⟨time, low, high, reached, ?_, hDone⟩
    exact (PolyKernel.stateAt_ofKernel_toKernel (CurrentGridWorld.gridWorld config mode)
      agent _ time).trans hPath

theorem polyReachClass_openLoop_bound (config : Host.WorldConfig) (mode : TaskFeatureMode)
    (live : CurrentGridWorld.Live config) (cap : ℕ)
    (agent : PolyAgent polyGridInterface) (openLoop : PolyOpenLoop agent)
    (solved : Finset Host.Position)
    (each : ∀ target ∈ solved, PolyReachesGoal config mode live cap agent target) :
    solved.card ≤ 49 + 7 * cap :=
  CurrentGridWorld.reach_need config mode live cap agent.toKernel
    (Kernel.openLoop_blind _ _ (polyOpenLoop_toKernel openLoop)) solved
    (fun target mem => (polyReachesGoal_iff_toKernel config mode live cap agent target).mp
      (each target mem))

theorem polyReachClass_comparator_bound (config : Host.WorldConfig) (mode : TaskFeatureMode)
    (live : CurrentGridWorld.Live config) (cap : ℕ) (stream : Rng.Xoshiro256)
    (solved : Finset Host.Position)
    (each : ∀ target ∈ solved,
      PolyReachesGoal config mode live cap (polyGridComparator stream) target) :
    solved.card ≤ 49 + 7 * cap :=
  polyReachClass_openLoop_bound config mode live cap (polyGridComparator stream)
    (polyGridComparator_openLoop stream) solved each

theorem polyReachClass_far_window_unsolved (config : Host.WorldConfig) (mode : TaskFeatureMode)
    (live : CurrentGridWorld.Live config) (side : Host.Coordinate)
    (agent : PolyAgent polyGridInterface) (openLoop : PolyOpenLoop agent)
    (solved : Finset Host.Position)
    (window : ∀ target ∈ solved, CurrentCurriculum.InWindow side 120 target)
    (each : ∀ target ∈ solved, PolyReachesGoal config mode live 3000 agent target) :
    solved.card ≤ 21049 ∧ (CurrentGridWorld.windowTiles side 120).card = 57600 ∧
      36551 ≤ (CurrentGridWorld.windowTiles side 120 \ solved.image CurrentGridWorld.tile).card ∧
      21049 * 1000 < 366 * 57600 := by
  obtain ⟨actions, hActs⟩ := Kernel.openLoop_actions (polyOpenLoop_toKernel openLoop)
  refine CurrentGridWorld.far_window_unsolved config mode live side actions solved window ?_
  intro target mem
  obtain ⟨time, low, high, reached, hPath, hDone⟩ :=
    (polyReachesGoal_iff_toKernel config mode live 3000 agent target).mp (each target mem)
  refine ⟨time, low, high, reached, ?_, hDone⟩
  have hEq :
      Kernel.stateAt (CurrentGridWorld.gridWorld config mode) agent.toKernel
        (some ⟨live.world.setGoal (.reach target), live.carried⟩) time = some reached := hPath
  rw [← hEq, Kernel.stateAt_eq_path]
  exact Kernel.path_congr _ _ _ _ time fun idx _ => (hActs _ _ idx).symm

def cuedDoorsCueWord (situation : Bool) : SensorWord :=
  ⟨0, if situation then 1 else 0⟩

theorem cuedDoorsCueWord_ne : cuedDoorsCueWord false ≠ cuedDoorsCueWord true := by decide

def cuedDoorsCueFrame (situation : Bool) : Frame Grid.interface where
  words := [cuedDoorsCueWord situation]
  bounded := show 1 ≤ Grid.interface.words by decide
  clear := fun word mem => by
    simp only [List.mem_singleton] at mem
    subst mem
    cases situation <;> decide
  symbols := gridDefaultPercept.frame.symbols
  signals := gridDefaultPercept.frame.signals
  potentials := gridDefaultPercept.frame.potentials
  achieved := false

def cuedDoorsCuePercept (situation : Bool) : Percept Grid.interface :=
  ⟨cuedDoorsCueFrame situation, .zero⟩

def cuedDoorsWinPercept : Percept Grid.interface :=
  ⟨{ cuedDoorsCueFrame false with achieved := true }, .one⟩

def cuedDoorsCueRead (percept : Percept Grid.interface) : Bool :=
  percept.frame.words.head? == some (cuedDoorsCueWord true)

def cuedDoorsWinRead (percept : Percept Grid.interface) : Bool :=
  percept.reward == .one

theorem cuedDoorsCueRead_eq (situation : Bool) :
    cuedDoorsCueRead (cuedDoorsCuePercept situation) = situation := by
  cases situation <;> decide

theorem cuedDoorsWinRead_win : cuedDoorsWinRead cuedDoorsWinPercept = true := by decide

theorem cuedDoorsWinRead_quiet (situation : Bool) :
    cuedDoorsWinRead (cuedDoorsCuePercept situation) = false := by
  cases situation <;> decide

abbrev cuedDoorsOnGridInterface : Kernel.WorldClass Grid.interface :=
  Kernel.cuedDoors polyGridInterface_four cuedDoorsCuePercept cuedDoorsWinPercept

def cuedDoorsGoals : cuedDoorsOnGridInterface.Goals :=
  Kernel.cuedGoals polyGridInterface_four cuedDoorsCuePercept cuedDoorsWinPercept

abbrev cuedDoorsVisitClass : Kernel.WorldClass Grid.interface where
  Index := Bool × Bool
  world idx :=
    Kernel.visits (cuedDoorsOnGridInterface.world idx) (cuedDoorsOnGridInterface.start idx) 1
  start idx :=
    Kernel.visitStart (cuedDoorsOnGridInterface.world idx) (cuedDoorsOnGridInterface.start idx) 1

def cuedDoorsPupil : Kernel.Agent Grid.interface :=
  Kernel.pupil polyGridInterface_four cuedDoorsWinRead cuedDoorsCueRead

def cuedDoorsPupil_statePartition : StatePartition cuedDoorsPupil.Memory where
  learned :=
    { Carrier := Bool × Bool
      project := fun mem => (mem.2.2.1, mem.2.2.2) }
  auxiliary :=
    { Carrier := Bool × Bool
      project := fun mem => (mem.1, mem.2.1) }
  reconstruct := fun l a => (a.1, a.2, l.1, l.2)
  splitReconstruct := fun mem => by
    rcases mem with ⟨p, s, f, g⟩
    rfl
  learnedReconstruct := fun l a => by
    rcases l with ⟨f, g⟩
    rfl
  auxiliaryReconstruct := fun l a => by
    rcases a with ⟨p, s⟩
    rfl

def cuedDoorsPupilAuxLaw (aux : Bool × Bool) (_learned : Bool × Bool)
    (percept : Percept Grid.interface) : Bool × Bool :=
  if aux.1 then (false, aux.2) else (true, cuedDoorsCueRead percept)

def cuedDoorsPupil_keepsOnly :
    KeepsOnly cuedDoorsPupil (Bool × Bool) (Bool × Bool) cuedDoorsPupilAuxLaw :=
  Comparators.StatePartition.toKeepsOnly cuedDoorsPupil_statePartition cuedDoorsPupilAuxLaw
    fun mem percept => by
      rcases mem with ⟨p, s, f, g⟩
      cases p <;> rfl

theorem cuedDoorsPupil_not_counterfactuallyFrozenOnClass :
    ¬ CounterfactuallyFrozenOnClass cuedDoorsVisitClass cuedDoorsPupil_keepsOnly 1 := by
  intro hFrozen
  have hAt1 := hFrozen (false, true) (fun _ => cuedDoorsCuePercept false) 1
  have hMem1 :
      Kernel.memoryAt (cuedDoorsVisitClass.world (false, true)) cuedDoorsPupil
        (cuedDoorsVisitClass.start (false, true)) 1 = (true, false, false, false) := by
    have hAsk := Kernel.pupil_ask polyGridInterface_four cuedDoorsCuePercept cuedDoorsWinPercept
      cuedDoorsWinRead cuedDoorsCueRead cuedDoorsCueRead_eq false true false false false
    exact congrArg Prod.snd hAsk
  rw [hMem1] at hAt1
  have hStep :
      cuedDoorsPupil_keepsOnly.learned
        (Kernel.driven (cuedDoorsPupil.resume (true, false, false, false))
          (fun _ => cuedDoorsCuePercept false) 1) = (true, false) := by
    change cuedDoorsPupil_keepsOnly.learned
      (cuedDoorsPupil.act (true, false, false, false) (cuedDoorsCuePercept false)).2 =
        (true, false)
    simp [cuedDoorsPupil, Kernel.pupil, cuedDoorsPupil_keepsOnly, cuedDoorsPupil_statePartition,
      StatePartition.toKeepsOnly, cuedDoorsWinRead_quiet]
  rw [hStep] at hAt1
  have hFalse : true = false := congrArg Prod.fst hAt1
  exact Bool.noConfusion hFalse

def stripWords (percept : Percept Grid.interface) : Percept Grid.interface :=
  ⟨{ percept.frame with words := [], bounded := Nat.zero_le _, clear := fun _ h => nomatch h },
    percept.reward⟩

theorem cuedDoors_rewardOnly_refused (rival : Kernel.Agent Grid.interface)
    (blind : IsRewardOnly cuedDoorsVisitClass rival) :
    ¬ Kernel.SeparatesBy cuedDoorsOnGridInterface cuedDoorsGoals 1 3 Kernel.cuedAll 2 rival := by
  obtain ⟨shadow, hDriven, hTrace⟩ := blind
  have hNeeded := Kernel.cuedNeeded
    (fun percept : Percept Grid.interface =>
      (percept.reward, percept.frame.signals, percept.frame.potentials, percept.frame.achieved))
    polyGridInterface_four cuedDoorsCuePercept cuedDoorsWinPercept stripWords
    (fun _ => rfl) (fun _ => rfl)
  intro hSep
  apply hNeeded.need hDriven Kernel.cuedAll
  obtain ⟨visit, solved, hLt, hCard, hEach⟩ := hSep
  refine ⟨visit, solved, hLt, hCard, fun idx mem => ?_⟩
  obtain ⟨hAll, step, hLow, hHigh, hReached⟩ := hEach idx mem
  refine ⟨hAll, step, hLow, hHigh, ?_⟩
  have hEq := (hTrace idx (visit * (1 + 1) + step)).1
  exact (congrArg Prod.fst hEq).symm.trans hReached

abbrev polyCuedDoorsClass : PolyWorldClass polyGridInterface :=
  PolyWorldClass.ofKernel cuedDoorsVisitClass

def polyCuedDoorsTask : PolyTask polyGridInterface where
  family := polyCuedDoorsClass
  horizon := 6
  Goal _ tr := (tr 3).1.1 = some true ∧ (tr 5).1.1 = some true
  withinHorizon _ tr₁ tr₂ hEq holds := by
    rw [← hEq 3 (by decide), ← hEq 5 (by decide)]
    exact holds
  sameWorld first second hw _ _ holds := by
    have hEq : first = second := by
      rcases first with ⟨s1, d1⟩
      rcases second with ⟨s2, d2⟩
      have hPer := eq_of_heq (PolyWorld.mk.inj hw).2.2
      have hStep := eq_of_heq (PolyWorld.mk.inj hw).2.1
      have hS : s1 = s2 := by
        have hEv := congrArg (fun p : PolyPercept polyGridInterface => p.obs.tokens.head?)
          (congrFun hPer (none, ⟨0, by decide⟩))
        cases s1 <;> cases s2 <;>
          first
          | rfl
          | (simp [cuedDoorsVisitClass, cuedDoorsOnGridInterface,
              Kernel.cuedDoors, Kernel.visits, Kernel.cued, PolyPercept.ofFixed,
              cuedDoorsCuePercept, cuedDoorsCueFrame, cuedDoorsCueWord] at hEv)
      subst hS
      have hD : d1 = d2 := by
        have hEv := congrArg Prod.fst
          (congrFun (congrFun hStep (none, ⟨0, by decide⟩))
            (Kernel.key polyGridInterface_four s1 d1))
        cases s1 <;> cases d1 <;> cases d2 <;>
          first
          | rfl
          | (simp [cuedDoorsVisitClass, cuedDoorsOnGridInterface,
              Kernel.cuedDoors, Kernel.visits, Kernel.cued, Kernel.key] at hEv)
      subst hD
      rfl
    subst hEq
    exact holds

def retractCuedDoorsPercept (percept : PolyPercept polyGridInterface) : Percept Grid.interface :=
  if percept.reward == .one then cuedDoorsWinPercept
  else cuedDoorsCuePercept (percept.obs.tokens.head? == some (cuedDoorsCueWord true))

theorem retractCuedDoorsPercept_exact (idx : Bool × Bool) (state : Option Bool × Fin 2) :
    retractCuedDoorsPercept
      (PolyPercept.ofFixed ((cuedDoorsVisitClass.world idx).percept state)) =
      (cuedDoorsVisitClass.world idx).percept state := by
  have hZ : Binary32.zero ≠ Binary32.one := by decide
  rcases idx with ⟨sit, door⟩
  rcases state with ⟨opt, step⟩
  cases opt with
  | none =>
    cases sit <;>
      simp [retractCuedDoorsPercept, cuedDoorsVisitClass, cuedDoorsOnGridInterface,
        Kernel.cuedDoors, Kernel.visits, Kernel.cued, PolyPercept.ofFixed, cuedDoorsCuePercept,
        cuedDoorsCueFrame, cuedDoorsCueWord, hZ]
  | some b =>
    cases b with
    | false =>
      cases sit <;>
        simp [retractCuedDoorsPercept, cuedDoorsVisitClass, cuedDoorsOnGridInterface,
          Kernel.cuedDoors, Kernel.visits, Kernel.cued, PolyPercept.ofFixed, cuedDoorsCuePercept,
          cuedDoorsCueFrame, cuedDoorsCueWord, hZ]
    | true =>
      simp [retractCuedDoorsPercept, cuedDoorsVisitClass, cuedDoorsOnGridInterface,
        Kernel.cuedDoors, Kernel.visits, Kernel.cued, PolyPercept.ofFixed, cuedDoorsWinPercept,
        cuedDoorsCueFrame, cuedDoorsCueWord]

def polyCuedDoorsPupil : PolyAgent polyGridInterface :=
  PolyAgent.ofKernelWith cuedDoorsPupil retractCuedDoorsPercept

def bool2Format_boundedExact : (Format.bool.pair Format.bool).BoundedExact :=
  Format.pair_boundedExact Format.bool_boundedExact Format.bool_boundedExact

def bool2Bounds : CodecResourceBounds :=
  bool2Format_boundedExact.bounds

def bool2ExactCodec : ExactCodec (Bool × Bool) Unit :=
  exactCodecOfBounded bool2Format_boundedExact

def bool4Format_boundedExact :
    (Format.bool.pair (Format.bool.pair (Format.bool.pair Format.bool))).BoundedExact :=
  Format.pair_boundedExact Format.bool_boundedExact
    (Format.pair_boundedExact Format.bool_boundedExact
      (Format.pair_boundedExact Format.bool_boundedExact Format.bool_boundedExact))

def bool4Bounds : CodecResourceBounds :=
  bool4Format_boundedExact.bounds

def bool4ExactCodec : ExactCodec (Bool × Bool × Bool × Bool) Unit :=
  exactCodecOfBounded bool4Format_boundedExact

theorem polyCuedDoorsPupil_codecWithin :
    PolyCodecWithin polyCuedDoorsPupil
      bool4Bounds.maxBytes bool4Bounds.maxEncodeSteps
      bool4Bounds.maxDecodeSteps bool4Bounds.maxHeapBytes :=
  exactCodecOfBounded_polyCodecWithin polyCuedDoorsPupil bool4Format_boundedExact

theorem polyCuedDoorsPupil_meets :
    PolyMeetsSingle polyCuedDoorsTask polyCuedDoorsPupil := by
  intro idx
  have hRun := Kernel.pupil_run polyGridInterface_four cuedDoorsCuePercept cuedDoorsWinPercept
    cuedDoorsWinRead cuedDoorsCueRead cuedDoorsWinRead_win cuedDoorsWinRead_quiet
    cuedDoorsCueRead_eq idx.1 idx.2
  have hS3 := PolyKernel.stateAt_ofKernel_ofKernelWith (cuedDoorsVisitClass.world idx)
    cuedDoorsPupil retractCuedDoorsPercept (retractCuedDoorsPercept_exact idx)
    (cuedDoorsVisitClass.start idx) 3
  have hS5 := PolyKernel.stateAt_ofKernel_ofKernelWith (cuedDoorsVisitClass.world idx)
    cuedDoorsPupil retractCuedDoorsPercept (retractCuedDoorsPercept_exact idx)
    (cuedDoorsVisitClass.start idx) 5
  exact ⟨(congrArg Prod.fst hS3).trans hRun.1, (congrArg Prod.fst hS5).trans hRun.2⟩

theorem polyCuedDoorsTask_experienceFree_fails (rival : PolyAgent polyGridInterface)
    (free : PolyExperienceFree rival) :
    PolyDeterministicFails polyCuedDoorsTask rival := by
  by_contra hAll
  have hKernelFree : Kernel.ExperienceFree rival.toKernel := by
    obtain ⟨adv, law⟩ := free
    exact ⟨adv, fun mem percept => law mem (PolyPercept.ofFixed percept)⟩
  have hSolves : ∀ idx ∈ Kernel.cuedAll.toFinset,
      Kernel.SolvesOnVisit cuedDoorsOnGridInterface cuedDoorsGoals 1 rival.toKernel 1 idx := by
    intro idx _
    have hMet : (polyTraceOf (polyCuedDoorsClass.world idx) rival
        (polyCuedDoorsClass.start idx) 3).1.1 = some true :=
      (Classical.byContradiction fun hNot => hAll ⟨idx, hNot⟩).1
    have hEq := PolyKernel.stateAt_ofKernel_toKernel (cuedDoorsVisitClass.world idx)
      rival (cuedDoorsVisitClass.start idx) 3
    refine ⟨1, Nat.le_refl 1, Nat.le_refl 1, ?_⟩
    exact (congrArg Prod.fst hEq).symm.trans hMet
  have hCard := Kernel.cued_need polyGridInterface_four cuedDoorsCuePercept cuedDoorsWinPercept
    hKernelFree 1 Kernel.cuedAll.toFinset hSolves
  have hFour : Kernel.cuedAll.toFinset.card = 4 := by decide
  omega

theorem polyCuedDoorsTask_reactive_fails (rival : PolyAgent polyGridInterface)
    (react : PolyReactive rival) :
    PolyDeterministicFails polyCuedDoorsTask rival := by
  obtain ⟨rule, hRule⟩ := react
  by_contra hAll
  have h0 : (PolyKernel.stateAt (polyCuedDoorsClass.world (false, false)) rival
      (polyCuedDoorsClass.start (false, false)) 3).1 = some true :=
    (Classical.byContradiction fun hNot => hAll ⟨(false, false), hNot⟩).1
  have h1 : (PolyKernel.stateAt (polyCuedDoorsClass.world (false, true)) rival
      (polyCuedDoorsClass.start (false, true)) 3).1 = some true :=
    (Classical.byContradiction fun hNot => hAll ⟨(false, true), hNot⟩).1
  have hState2 : ∀ door : Bool,
      PolyKernel.stateAt (polyCuedDoorsClass.world (false, door)) rival
        (polyCuedDoorsClass.start (false, door)) 2 = (none, ⟨0, by decide⟩) := fun _ => rfl
  have hAct0 : PolyKernel.actionAt (polyCuedDoorsClass.world (false, false)) rival
      (polyCuedDoorsClass.start (false, false)) 2 =
      rule (PolyPercept.ofFixed (cuedDoorsCuePercept false)) := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hState2 false]
    exact hRule _ _
  have hAct1 : PolyKernel.actionAt (polyCuedDoorsClass.world (false, true)) rival
      (polyCuedDoorsClass.start (false, true)) 2 =
      rule (PolyPercept.ofFixed (cuedDoorsCuePercept false)) := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hState2 true]
    exact hRule _ _
  have hStep0 : (PolyKernel.stateAt (polyCuedDoorsClass.world (false, false)) rival
      (polyCuedDoorsClass.start (false, false)) 3).1 =
      some (decide ((rule (PolyPercept.ofFixed (cuedDoorsCuePercept false))).val = 0)) := by
    change ((polyCuedDoorsClass.world (false, false)).step
      (PolyKernel.stateAt (polyCuedDoorsClass.world (false, false)) rival
        (polyCuedDoorsClass.start (false, false)) 2)
      (PolyKernel.actionAt (polyCuedDoorsClass.world (false, false)) rival
        (polyCuedDoorsClass.start (false, false)) 2)).1 = _
    rw [hState2 false, hAct0]
    rfl
  have hStep1 : (PolyKernel.stateAt (polyCuedDoorsClass.world (false, true)) rival
      (polyCuedDoorsClass.start (false, true)) 3).1 =
      some (decide ((rule (PolyPercept.ofFixed (cuedDoorsCuePercept false))).val = 1)) := by
    change ((polyCuedDoorsClass.world (false, true)).step
      (PolyKernel.stateAt (polyCuedDoorsClass.world (false, true)) rival
        (polyCuedDoorsClass.start (false, true)) 2)
      (PolyKernel.actionAt (polyCuedDoorsClass.world (false, true)) rival
        (polyCuedDoorsClass.start (false, true)) 2)).1 = _
    rw [hState2 true, hAct1]
    rfl
  rw [hStep0] at h0
  rw [hStep1] at h1
  have hv0 : (rule (PolyPercept.ofFixed (cuedDoorsCuePercept false))).val = 0 :=
    of_decide_eq_true (Option.some.inj h0)
  have hv1 : (rule (PolyPercept.ofFixed (cuedDoorsCuePercept false))).val = 1 :=
    of_decide_eq_true (Option.some.inj h1)
  omega

theorem polyCuedDoorsTask_rewardOnly_fails (rival : PolyAgent polyGridInterface)
    (blind : PolyRunsAsRewardOnly polyCuedDoorsClass rival) :
    PolyDeterministicFails polyCuedDoorsTask rival := by
  by_contra hAll
  obtain ⟨shadow, hDriven, hTrace⟩ := blind
  have hKernelRewardOnly : IsRewardOnly cuedDoorsVisitClass shadow.toKernel := by
    refine ⟨shadow.toKernel, fun first second time hAgree => ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    have hResp :
        PolyKernel.response shadow (fun t => PolyPercept.ofFixed (first t)) time =
          PolyKernel.response shadow (fun t => PolyPercept.ofFixed (second t)) time := by
      refine hDriven _ _ time fun earlier hle => ?_
      have hEq := hAgree earlier hle
      have hR : (first earlier).reward = (second earlier).reward := congrArg Prod.fst hEq
      have hS : (first earlier).frame.signals = (second earlier).frame.signals :=
        congrArg (fun t => t.2.1) hEq
      exact ⟨hR, rfl, congrArg cumulantsToVector hS⟩
    have hDrivenEq : ∀ (ps : ℕ → Percept Grid.interface) (t : ℕ),
        Kernel.driven shadow.toKernel ps t =
          PolyKernel.driven shadow (fun k => PolyPercept.ofFixed (ps k)) t := by
      intro ps t
      induction t with
      | zero => rfl
      | succ t ih =>
        change (shadow.act (Kernel.driven shadow.toKernel ps t) (PolyPercept.ofFixed (ps t))).2 =
          (shadow.act (PolyKernel.driven shadow (fun k => PolyPercept.ofFixed (ps k)) t)
            (PolyPercept.ofFixed (ps t))).2
        rw [ih]
    change (shadow.act (Kernel.driven shadow.toKernel first time)
        (PolyPercept.ofFixed (first time))).1 =
      (shadow.act (Kernel.driven shadow.toKernel second time)
        (PolyPercept.ofFixed (second time))).1
    rw [hDrivenEq first time, hDrivenEq second time]
    exact hResp
  apply cuedDoors_rewardOnly_refused shadow.toKernel hKernelRewardOnly
  refine ⟨1, Kernel.cuedAll.toFinset, by decide, by decide, fun idx _ => ?_⟩
  refine ⟨Kernel.cuedAll_mem idx, 1, Nat.le_refl 1, Nat.le_refl 1, ?_⟩
  have hMet : (polyTraceOf (polyCuedDoorsClass.world idx) rival
      (polyCuedDoorsClass.start idx) 3).1.1 = some true :=
    (Classical.byContradiction fun hNot => hAll ⟨idx, hNot⟩).1
  have hSh := (hTrace idx 3).1
  have hK := PolyKernel.stateAt_ofKernel_toKernel (cuedDoorsVisitClass.world idx)
    shadow (cuedDoorsVisitClass.start idx) 3
  exact (congrArg Prod.fst hK).symm.trans ((congrArg Prod.fst hSh).symm.trans hMet)

theorem polyCuedDoorsTask_freezesAt1_fails (rival : PolyAgent polyGridInterface)
    (frozen : PolyFreezesOnClass polyCuedDoorsClass rival 1) :
    PolyDeterministicFails polyCuedDoorsTask rival := by
  by_contra hAll
  have h0 : (PolyKernel.stateAt (polyCuedDoorsClass.world (false, false)) rival
      (polyCuedDoorsClass.start (false, false)) 3).1 = some true :=
    (Classical.byContradiction fun hNot => hAll ⟨(false, false), hNot⟩).1
  have h1 : (PolyKernel.stateAt (polyCuedDoorsClass.world (false, true)) rival
      (polyCuedDoorsClass.start (false, true)) 3).1 = some true :=
    (Classical.byContradiction fun hNot => hAll ⟨(false, true), hNot⟩).1
  have hMem1 :
      PolyKernel.memoryAt (polyCuedDoorsClass.world (false, false)) rival
        (polyCuedDoorsClass.start (false, false)) 1 =
      PolyKernel.memoryAt (polyCuedDoorsClass.world (false, true)) rival
        (polyCuedDoorsClass.start (false, true)) 1 := rfl
  obtain ⟨adv, hLaw⟩ := frozen (false, false)
  have hMem2F :
      PolyKernel.memoryAt (polyCuedDoorsClass.world (false, false)) rival
        (polyCuedDoorsClass.start (false, false)) 2 =
      adv (PolyKernel.memoryAt (polyCuedDoorsClass.world (false, false)) rival
        (polyCuedDoorsClass.start (false, false)) 1) := hLaw 0 _
  have hMem2T :
      PolyKernel.memoryAt (polyCuedDoorsClass.world (false, true)) rival
        (polyCuedDoorsClass.start (false, true)) 2 =
      adv (PolyKernel.memoryAt (polyCuedDoorsClass.world (false, false)) rival
        (polyCuedDoorsClass.start (false, false)) 1) := by
    change (rival.act
      (PolyKernel.memoryAt (polyCuedDoorsClass.world (false, true)) rival
        (polyCuedDoorsClass.start (false, true)) 1) _).2 = _
    rw [← hMem1]
    exact hLaw 0 _
  have hState2 : ∀ door : Bool,
      PolyKernel.stateAt (polyCuedDoorsClass.world (false, door)) rival
        (polyCuedDoorsClass.start (false, door)) 2 = (none, ⟨0, by decide⟩) := fun _ => rfl
  have hActEq :
      PolyKernel.actionAt (polyCuedDoorsClass.world (false, false)) rival
        (polyCuedDoorsClass.start (false, false)) 2 =
      PolyKernel.actionAt (polyCuedDoorsClass.world (false, true)) rival
        (polyCuedDoorsClass.start (false, true)) 2 := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hState2 false, hState2 true, hMem2F, hMem2T]
    rfl
  have hStep0 : (PolyKernel.stateAt (polyCuedDoorsClass.world (false, false)) rival
      (polyCuedDoorsClass.start (false, false)) 3).1 =
      some (decide ((PolyKernel.actionAt (polyCuedDoorsClass.world (false, false)) rival
        (polyCuedDoorsClass.start (false, false)) 2).val = 0)) := by
    change ((polyCuedDoorsClass.world (false, false)).step
      (PolyKernel.stateAt (polyCuedDoorsClass.world (false, false)) rival
        (polyCuedDoorsClass.start (false, false)) 2)
      (PolyKernel.actionAt (polyCuedDoorsClass.world (false, false)) rival
        (polyCuedDoorsClass.start (false, false)) 2)).1 = _
    rw [hState2 false]
    rfl
  have hStep1 : (PolyKernel.stateAt (polyCuedDoorsClass.world (false, true)) rival
      (polyCuedDoorsClass.start (false, true)) 3).1 =
      some (decide ((PolyKernel.actionAt (polyCuedDoorsClass.world (false, true)) rival
        (polyCuedDoorsClass.start (false, true)) 2).val = 1)) := by
    change ((polyCuedDoorsClass.world (false, true)).step
      (PolyKernel.stateAt (polyCuedDoorsClass.world (false, true)) rival
        (polyCuedDoorsClass.start (false, true)) 2)
      (PolyKernel.actionAt (polyCuedDoorsClass.world (false, true)) rival
        (polyCuedDoorsClass.start (false, true)) 2)).1 = _
    rw [hState2 true]
    rfl
  rw [hStep0] at h0
  rw [hStep1, ← hActEq] at h1
  have hv0 : (PolyKernel.actionAt (polyCuedDoorsClass.world (false, false)) rival
      (polyCuedDoorsClass.start (false, false)) 2).val = 0 :=
    of_decide_eq_true (Option.some.inj h0)
  have hv1 : (PolyKernel.actionAt (polyCuedDoorsClass.world (false, false)) rival
      (polyCuedDoorsClass.start (false, false)) 2).val = 1 :=
    of_decide_eq_true (Option.some.inj h1)
  omega

def polyTwoPhaseQuietPercept : PolyPercept polyGridInterface :=
  PolyPercept.ofFixed (cuedDoorsCuePercept false)

def polyTwoPhaseWinPercept : PolyPercept polyGridInterface :=
  PolyPercept.ofFixed cuedDoorsWinPercept

def polyTwoPhaseWinRead (percept : PolyPercept polyGridInterface) : Bool :=
  percept.reward == .one

theorem twoPhaseOnGridInterface_neverFinished :
    Kernel.NeverFinished
      (Kernel.twoPhaseSwitchClass (cuedDoorsCuePercept false) cuedDoorsWinPercept)
      (fun bits agent => Kernel.MemoryWithin agent bits)
      (Kernel.twoPhaseSwitchScore (cuedDoorsCuePercept false) cuedDoorsWinPercept) 2 2 6 :=
  Kernel.twoPhaseSwitch_neverFinished (by decide) (cuedDoorsCuePercept false) cuedDoorsWinPercept
    cuedDoorsWinRead (cuedDoorsWinRead_quiet false) cuedDoorsWinRead_win

theorem polyTwoPhase_separated :
    ∀ rival : PolyAgent polyGridInterface,
      PolyFreezesOnClass (polyTwoPhaseClass polyTwoPhaseQuietPercept polyTwoPhaseWinPercept)
        rival 2 →
      polyTwoPhaseScore polyTwoPhaseQuietPercept polyTwoPhaseWinPercept rival <
        polyTwoPhaseScore polyTwoPhaseQuietPercept polyTwoPhaseWinPercept
          (polyTwoBitLearner polyGridInterface_two polyTwoPhaseWinRead) :=
  poly_twoPhaseSwitch_separated polyGridInterface_two
    polyTwoPhaseQuietPercept polyTwoPhaseWinPercept rfl rfl polyTwoPhaseWinRead
    (by decide) (by decide)

theorem polyTwoBitLearner_codecWithin :
    PolyCodecWithin (polyTwoBitLearner polyGridInterface_two polyTwoPhaseWinRead)
      bool2Bounds.maxBytes bool2Bounds.maxEncodeSteps
      bool2Bounds.maxDecodeSteps bool2Bounds.maxHeapBytes :=
  exactCodecOfBounded_polyCodecWithin
    (polyTwoBitLearner polyGridInterface_two polyTwoPhaseWinRead) bool2Format_boundedExact

def rl_gridReach_openLoop_bound : Prop :=
  (xoshiro256Bounds.maxBytes ≤ xoshiro256Bounds.maxEncodeSteps ∧
    xoshiro256Bounds.maxBytes ≤ xoshiro256Bounds.maxDecodeSteps ∧
    xoshiro256Bounds.maxBytes = 32) ∧
  (∀ stream : Rng.Xoshiro256,
      PolyOpenLoop (polyGridComparator stream) ∧
      PolyExperienceFree (polyGridComparator stream) ∧
      PolyCodecWithin (polyGridComparator stream)
        xoshiro256Bounds.maxBytes xoshiro256Bounds.maxEncodeSteps
        xoshiro256Bounds.maxDecodeSteps xoshiro256Bounds.maxHeapBytes) ∧
  (∀ (config : Host.WorldConfig) (mode : TaskFeatureMode) (live : CurrentGridWorld.Live config)
      (cap : ℕ) (agent : PolyAgent polyGridInterface),
      PolyOpenLoop agent →
      ∀ solved : Finset Host.Position,
        (∀ target ∈ solved, PolyReachesGoal config mode live cap agent target) →
        solved.card ≤ 49 + 7 * cap) ∧
  (∀ (config : Host.WorldConfig) (mode : TaskFeatureMode) (live : CurrentGridWorld.Live config)
      (side : Host.Coordinate) (agent : PolyAgent polyGridInterface),
      PolyOpenLoop agent →
      ∀ solved : Finset Host.Position,
        (∀ target ∈ solved, CurrentCurriculum.InWindow side 120 target) →
        (∀ target ∈ solved, PolyReachesGoal config mode live 3000 agent target) →
        solved.card ≤ 21049 ∧ (CurrentGridWorld.windowTiles side 120).card = 57600 ∧
          36551 ≤ (CurrentGridWorld.windowTiles side 120 \
            solved.image CurrentGridWorld.tile).card)

theorem rl_gridReach_openLoop_bound_holds : rl_gridReach_openLoop_bound :=
  ⟨⟨xoshiro256Bounds.encodeNonTrivial, xoshiro256Bounds.decodeNonTrivial,
      xoshiro256Bounds_maxBytes⟩,
    fun stream =>
      ⟨polyGridComparator_openLoop stream, polyGridComparator_experienceFree stream,
        polyGridComparator_codecWithin stream⟩,
    fun config mode live cap agent openLoop solved each =>
      polyReachClass_openLoop_bound config mode live cap agent openLoop solved each,
    fun config mode live side agent openLoop solved win each =>
      let h := polyReachClass_far_window_unsolved config mode live side agent openLoop
        solved win each
      ⟨h.1, h.2.1, h.2.2.1⟩⟩

def polyCuedDoors_perceiving_separation : Prop :=
  (∃ (learner : Kernel.Agent Grid.interface)
      (retract : PolyPercept polyGridInterface → Percept Grid.interface)
      (Learned Named : Type)
      (auxLaw : Named → Learned → Percept Grid.interface → Named)
      (keeps : KeepsOnly learner Learned Named auxLaw),
      PolyCodecWithin (PolyAgent.ofKernelWith learner retract)
        bool4Bounds.maxBytes bool4Bounds.maxEncodeSteps
        bool4Bounds.maxDecodeSteps bool4Bounds.maxHeapBytes ∧
      PolyMeetsSingle polyCuedDoorsTask (PolyAgent.ofKernelWith learner retract) ∧
      ¬ CounterfactuallyFrozenOnClass cuedDoorsVisitClass keeps 1) ∧
  (∀ rival : PolyAgent polyGridInterface,
      PolyExperienceFree rival → PolyDeterministicFails polyCuedDoorsTask rival) ∧
  (∀ rival : PolyAgent polyGridInterface,
      PolyReactive rival → PolyDeterministicFails polyCuedDoorsTask rival) ∧
  (∀ rival : PolyAgent polyGridInterface,
      PolyRunsAsRewardOnly polyCuedDoorsClass rival →
        PolyDeterministicFails polyCuedDoorsTask rival) ∧
  (∀ rival : PolyAgent polyGridInterface,
      PolyFreezesOnClass polyCuedDoorsClass rival 1 →
        PolyDeterministicFails polyCuedDoorsTask rival)

theorem polyCuedDoors_perceiving_separation_holds : polyCuedDoors_perceiving_separation :=
  ⟨⟨cuedDoorsPupil, retractCuedDoorsPercept, Bool × Bool, Bool × Bool, cuedDoorsPupilAuxLaw,
      cuedDoorsPupil_keepsOnly, polyCuedDoorsPupil_codecWithin, polyCuedDoorsPupil_meets,
      cuedDoorsPupil_not_counterfactuallyFrozenOnClass⟩,
    polyCuedDoorsTask_experienceFree_fails,
    polyCuedDoorsTask_reactive_fails,
    polyCuedDoorsTask_rewardOnly_fails,
    polyCuedDoorsTask_freezesAt1_fails⟩

def polyTwoPhase_neverFinished : Prop :=
  Kernel.NeverFinished
      (Kernel.twoPhaseSwitchClass (cuedDoorsCuePercept false) cuedDoorsWinPercept)
      (fun bits agent => Kernel.MemoryWithin agent bits)
      (Kernel.twoPhaseSwitchScore (cuedDoorsCuePercept false) cuedDoorsWinPercept) 2 2 6 ∧
  (∃ learner : PolyAgent polyGridInterface,
    PolyCodecWithin learner bool2Bounds.maxBytes bool2Bounds.maxEncodeSteps
      bool2Bounds.maxDecodeSteps bool2Bounds.maxHeapBytes ∧
    ∀ rival : PolyAgent polyGridInterface,
      PolyFreezesOnClass (polyTwoPhaseClass polyTwoPhaseQuietPercept polyTwoPhaseWinPercept)
        rival 2 →
      polyTwoPhaseScore polyTwoPhaseQuietPercept polyTwoPhaseWinPercept rival <
        polyTwoPhaseScore polyTwoPhaseQuietPercept polyTwoPhaseWinPercept learner)

theorem polyTwoPhase_neverFinished_holds : polyTwoPhase_neverFinished :=
  ⟨twoPhaseOnGridInterface_neverFinished,
    ⟨polyTwoBitLearner polyGridInterface_two polyTwoPhaseWinRead,
      polyTwoBitLearner_codecWithin, polyTwoPhase_separated⟩⟩

end AcornVerif.Targets.RLComparators
