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

def xoshiro256Format : Format Rng.Xoshiro256 :=
  ((u64Codec.format.pair u64Codec.format).pair (u64Codec.format.pair u64Codec.format)).map
    (fun nested => ⟨nested.1.1, nested.1.2, nested.2.1, nested.2.2⟩)
    (fun stream => ((stream.s0, stream.s1), (stream.s2, stream.s3)))

theorem xoshiro256Format_exact : xoshiro256Format.Exact :=
  Format.map_exact
    (Format.pair_exact
      (Format.pair_exact (Codec.format_exact u64Codec_canonical)
        (Codec.format_exact u64Codec_canonical))
      (Format.pair_exact (Codec.format_exact u64Codec_canonical)
        (Codec.format_exact u64Codec_canonical)))
    (fun stream => by cases stream; rfl)
    (fun nested => by
      rcases nested with ⟨⟨a, b⟩, ⟨c, d⟩⟩
      rfl)

theorem xoshiro256Format_length (stream : Rng.Xoshiro256) :
    (xoshiro256Format.encode stream).length = 32 := by
  simp [xoshiro256Format, Format.map, Format.filterMap, Format.pair, Codec.format,
    u64Codec, Codec.iso, wordCodec, encodeNat_length]

def xoshiro256ExactCodec : ExactCodec Rng.Xoshiro256 Unit where
  format := xoshiro256Format
  exact := xoshiro256Format_exact
  budget :=
    { maxBytes := 32
      encodeWorkBound := 4
      decodeWorkBound := 4
      memoryBoundBytes := 32 }
  encodedBounded stream := le_of_eq (xoshiro256Format_length stream)
  encodeCosted stream :=
    CostedWith.charge () (CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op () (xoshiro256Format.encode stream))))
  decodeCosted bytes :=
    CostedWith.charge () (CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op () (xoshiro256Format.decode bytes))))
  encodeMatches _ :=
    (CostedWith.charge_val () _).trans ((CostedWith.charge_val () _).trans
      ((CostedWith.charge_val () _).trans (CostedWith.op_val () _)))
  decodeMatches _ :=
    (CostedWith.charge_val () _).trans ((CostedWith.charge_val () _).trans
      ((CostedWith.charge_val () _).trans (CostedWith.op_val () _)))
  encodeWork κ := κ () + (κ () + (κ () + κ ()))
  decodeWork κ := κ () + (κ () + (κ () + κ ()))
  encodeWithin κ _ :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.charge_within
      (CostedWith.op_within () _ κ)))
  decodeWithin κ _ :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.charge_within
      (CostedWith.op_within () _ κ)))
  encodeUnitBound := le_rfl
  decodeUnitBound := le_rfl

theorem polyGridComparator_codecWithin (stream : Rng.Xoshiro256) :
    PolyCodecWithin (polyGridComparator stream) 32 4 4 32 :=
  ⟨Unit, xoshiro256ExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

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

def gridCueWord (situation : Bool) : SensorWord :=
  ⟨0, if situation then 1 else 0⟩

theorem gridCueWord_ne : gridCueWord false ≠ gridCueWord true := by decide

def gridCueFrame (situation : Bool) : Frame Grid.interface where
  words := [gridCueWord situation]
  bounded := show 1 ≤ Grid.interface.words by decide
  clear := fun word mem => by
    simp only [List.mem_singleton] at mem
    subst mem
    cases situation <;> decide
  symbols := gridDefaultPercept.frame.symbols
  signals := gridDefaultPercept.frame.signals
  potentials := gridDefaultPercept.frame.potentials
  achieved := false

def gridCuePercept (situation : Bool) : Percept Grid.interface :=
  ⟨gridCueFrame situation, .zero⟩

def gridWinPercept : Percept Grid.interface :=
  ⟨{ gridCueFrame false with achieved := true }, .one⟩

def gridCueRead (percept : Percept Grid.interface) : Bool :=
  percept.frame.words.head? == some (gridCueWord true)

def gridWinRead (percept : Percept Grid.interface) : Bool :=
  percept.reward == .one

theorem gridCueRead_eq (situation : Bool) :
    gridCueRead (gridCuePercept situation) = situation := by
  cases situation <;> decide

theorem gridWinRead_win : gridWinRead gridWinPercept = true := by decide

theorem gridWinRead_quiet (situation : Bool) :
    gridWinRead (gridCuePercept situation) = false := by
  cases situation <;> decide

abbrev gridCuedClass : Kernel.WorldClass Grid.interface :=
  Kernel.cuedDoors polyGridInterface_four gridCuePercept gridWinPercept

def gridCuedGoals : gridCuedClass.Goals :=
  Kernel.cuedGoals polyGridInterface_four gridCuePercept gridWinPercept

abbrev gridCuedVisitClass : Kernel.WorldClass Grid.interface where
  Index := Bool × Bool
  world idx := Kernel.visits (gridCuedClass.world idx) (gridCuedClass.start idx) 1
  start idx := Kernel.visitStart (gridCuedClass.world idx) (gridCuedClass.start idx) 1

def gridCuedPupil : Kernel.Agent Grid.interface :=
  Kernel.pupil polyGridInterface_four gridWinRead gridCueRead

def gridCuedPupil_statePartition : StatePartition gridCuedPupil.Memory where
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

def gridCuedPupilAuxLaw (aux : Bool × Bool) (_learned : Bool × Bool)
    (percept : Percept Grid.interface) : Bool × Bool :=
  if aux.1 then (false, aux.2) else (true, gridCueRead percept)

def gridCuedPupil_keepsOnly :
    KeepsOnly gridCuedPupil (Bool × Bool) (Bool × Bool) gridCuedPupilAuxLaw :=
  Comparators.StatePartition.toKeepsOnly gridCuedPupil_statePartition gridCuedPupilAuxLaw
    fun mem percept => by
      rcases mem with ⟨p, s, f, g⟩
      cases p <;> rfl

theorem gridCuedPupil_not_counterfactuallyFrozenOnClass :
    ¬ CounterfactuallyFrozenOnClass gridCuedVisitClass gridCuedPupil_keepsOnly 1 := by
  intro hFrozen
  have hAt1 := hFrozen (false, true) (fun _ => gridCuePercept false) 1
  have hMem1 :
      Kernel.memoryAt (gridCuedVisitClass.world (false, true)) gridCuedPupil
        (gridCuedVisitClass.start (false, true)) 1 = (true, false, false, false) := by
    have hAsk := Kernel.pupil_ask polyGridInterface_four gridCuePercept gridWinPercept
      gridWinRead gridCueRead gridCueRead_eq false true false false false
    exact congrArg Prod.snd hAsk
  rw [hMem1] at hAt1
  have hStep :
      gridCuedPupil_keepsOnly.learned
        (Kernel.driven (gridCuedPupil.resume (true, false, false, false))
          (fun _ => gridCuePercept false) 1) = (true, false) := by
    change gridCuedPupil_keepsOnly.learned
      (gridCuedPupil.act (true, false, false, false) (gridCuePercept false)).2 = (true, false)
    simp [gridCuedPupil, Kernel.pupil, gridCuedPupil_keepsOnly, gridCuedPupil_statePartition,
      StatePartition.toKeepsOnly, gridWinRead_quiet]
  rw [hStep] at hAt1
  have hFalse : true = false := congrArg Prod.fst hAt1
  exact Bool.noConfusion hFalse

def stripWords (percept : Percept Grid.interface) : Percept Grid.interface :=
  ⟨{ percept.frame with words := [], bounded := Nat.zero_le _, clear := fun _ h => nomatch h },
    percept.reward⟩

theorem gridCued_rewardOnly_refused (rival : Kernel.Agent Grid.interface)
    (blind : IsRewardOnly gridCuedVisitClass rival) :
    ¬ Kernel.SeparatesBy gridCuedClass gridCuedGoals 1 3 Kernel.cuedAll 2 rival := by
  obtain ⟨shadow, hDriven, hTrace⟩ := blind
  have hNeeded := Kernel.cuedNeeded
    (fun percept : Percept Grid.interface =>
      (percept.reward, percept.frame.signals, percept.frame.potentials, percept.frame.achieved))
    polyGridInterface_four gridCuePercept gridWinPercept stripWords
    (fun _ => rfl) (fun _ => rfl)
  intro hSep
  apply hNeeded.need hDriven Kernel.cuedAll
  obtain ⟨visit, solved, hLt, hCard, hEach⟩ := hSep
  refine ⟨visit, solved, hLt, hCard, fun idx mem => ?_⟩
  obtain ⟨hAll, step, hLow, hHigh, hReached⟩ := hEach idx mem
  refine ⟨hAll, step, hLow, hHigh, ?_⟩
  have hEq := (hTrace idx (visit * (1 + 1) + step)).1
  exact (congrArg Prod.fst hEq).symm.trans hReached

abbrev polyGridCuedClass : PolyWorldClass polyGridInterface :=
  PolyWorldClass.ofKernel gridCuedVisitClass

def polyGridCuedTask : PolyTask polyGridInterface where
  family := polyGridCuedClass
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
          | (simp [gridCuedVisitClass, gridCuedClass,
              Kernel.cuedDoors, Kernel.visits, Kernel.cued, PolyPercept.ofFixed, gridCuePercept,
              gridCueFrame, gridCueWord] at hEv)
      subst hS
      have hD : d1 = d2 := by
        have hEv := congrArg Prod.fst
          (congrFun (congrFun hStep (none, ⟨0, by decide⟩))
            (Kernel.key polyGridInterface_four s1 d1))
        cases s1 <;> cases d1 <;> cases d2 <;>
          first
          | rfl
          | (simp [gridCuedVisitClass, gridCuedClass,
              Kernel.cuedDoors, Kernel.visits, Kernel.cued, Kernel.key] at hEv)
      subst hD
      rfl
    subst hEq
    exact holds

def retractGridCuedPercept (percept : PolyPercept polyGridInterface) : Percept Grid.interface :=
  if percept.reward == .one then gridWinPercept
  else gridCuePercept (percept.obs.tokens.head? == some (gridCueWord true))

theorem retractGridCuedPercept_exact (idx : Bool × Bool) (state : Option Bool × Fin 2) :
    retractGridCuedPercept
      (PolyPercept.ofFixed ((gridCuedVisitClass.world idx).percept state)) =
      (gridCuedVisitClass.world idx).percept state := by
  have hZ : Binary32.zero ≠ Binary32.one := by decide
  rcases idx with ⟨sit, door⟩
  rcases state with ⟨opt, step⟩
  cases opt with
  | none =>
    cases sit <;>
      simp [retractGridCuedPercept, gridCuedVisitClass, gridCuedClass, Kernel.cuedDoors,
        Kernel.visits, Kernel.cued, PolyPercept.ofFixed, gridCuePercept, gridCueFrame,
        gridCueWord, hZ]
  | some b =>
    cases b with
    | false =>
      cases sit <;>
        simp [retractGridCuedPercept, gridCuedVisitClass, gridCuedClass, Kernel.cuedDoors,
          Kernel.visits, Kernel.cued, PolyPercept.ofFixed, gridCuePercept, gridCueFrame,
          gridCueWord, hZ]
    | true =>
      simp [retractGridCuedPercept, gridCuedVisitClass, gridCuedClass, Kernel.cuedDoors,
        Kernel.visits, Kernel.cued, PolyPercept.ofFixed, gridWinPercept, gridCueFrame, gridCueWord]

def polyGridCuedPupil : PolyAgent polyGridInterface :=
  PolyAgent.ofKernelWith gridCuedPupil retractGridCuedPercept

def bool4ExactCodec : ExactCodec (Bool × Bool × Bool × Bool) Unit where
  format := Format.bool.pair (Format.bool.pair (Format.bool.pair Format.bool))
  exact := Format.pair_exact Format.bool_exact
    (Format.pair_exact Format.bool_exact (Format.pair_exact Format.bool_exact Format.bool_exact))
  budget :=
    { maxBytes := 4
      encodeWorkBound := 4
      decodeWorkBound := 4
      memoryBoundBytes := 4 }
  encodedBounded mem := by
    rcases mem with ⟨a, b, c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  encodeCosted mem :=
    CostedWith.charge () (CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op ()
        ((Format.bool.pair (Format.bool.pair (Format.bool.pair Format.bool))).encode mem))))
  decodeCosted bytes :=
    CostedWith.charge () (CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op ()
        ((Format.bool.pair (Format.bool.pair (Format.bool.pair Format.bool))).decode bytes))))
  encodeMatches _ :=
    (CostedWith.charge_val () _).trans ((CostedWith.charge_val () _).trans
      ((CostedWith.charge_val () _).trans (CostedWith.op_val () _)))
  decodeMatches _ :=
    (CostedWith.charge_val () _).trans ((CostedWith.charge_val () _).trans
      ((CostedWith.charge_val () _).trans (CostedWith.op_val () _)))
  encodeWork κ := κ () + (κ () + (κ () + κ ()))
  decodeWork κ := κ () + (κ () + (κ () + κ ()))
  encodeWithin κ _ :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.charge_within
      (CostedWith.op_within () _ κ)))
  decodeWithin κ _ :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.charge_within
      (CostedWith.op_within () _ κ)))
  encodeUnitBound := le_rfl
  decodeUnitBound := le_rfl

theorem polyGridCuedPupil_codecWithin :
    PolyCodecWithin polyGridCuedPupil 4 4 4 4 :=
  ⟨Unit, bool4ExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem polyGridCuedPupil_meets :
    PolyMeetsSingle polyGridCuedTask polyGridCuedPupil := by
  intro idx
  have hRun := Kernel.pupil_run polyGridInterface_four gridCuePercept gridWinPercept
    gridWinRead gridCueRead gridWinRead_win gridWinRead_quiet gridCueRead_eq idx.1 idx.2
  have hS3 := PolyKernel.stateAt_ofKernel_ofKernelWith (gridCuedVisitClass.world idx)
    gridCuedPupil retractGridCuedPercept (retractGridCuedPercept_exact idx)
    (gridCuedVisitClass.start idx) 3
  have hS5 := PolyKernel.stateAt_ofKernel_ofKernelWith (gridCuedVisitClass.world idx)
    gridCuedPupil retractGridCuedPercept (retractGridCuedPercept_exact idx)
    (gridCuedVisitClass.start idx) 5
  exact ⟨(congrArg Prod.fst hS3).trans hRun.1, (congrArg Prod.fst hS5).trans hRun.2⟩

theorem polyGridCuedTask_experienceFree_fails (rival : PolyAgent polyGridInterface)
    (free : PolyExperienceFree rival) :
    PolyDeterministicFails polyGridCuedTask rival := by
  by_contra hAll
  have hKernelFree : Kernel.ExperienceFree rival.toKernel := by
    obtain ⟨adv, law⟩ := free
    exact ⟨adv, fun mem percept => law mem (PolyPercept.ofFixed percept)⟩
  have hSolves : ∀ idx ∈ Kernel.cuedAll.toFinset,
      Kernel.SolvesOnVisit gridCuedClass gridCuedGoals 1 rival.toKernel 1 idx := by
    intro idx _
    have hMet : (polyTraceOf (polyGridCuedClass.world idx) rival
        (polyGridCuedClass.start idx) 3).1.1 = some true :=
      (Classical.byContradiction fun hNot => hAll ⟨idx, hNot⟩).1
    have hEq := PolyKernel.stateAt_ofKernel_toKernel (gridCuedVisitClass.world idx)
      rival (gridCuedVisitClass.start idx) 3
    refine ⟨1, Nat.le_refl 1, Nat.le_refl 1, ?_⟩
    exact (congrArg Prod.fst hEq).symm.trans hMet
  have hCard := Kernel.cued_need polyGridInterface_four gridCuePercept gridWinPercept
    hKernelFree 1 Kernel.cuedAll.toFinset hSolves
  have hFour : Kernel.cuedAll.toFinset.card = 4 := by decide
  omega

theorem polyGridCuedTask_reactive_fails (rival : PolyAgent polyGridInterface)
    (react : PolyReactive rival) :
    PolyDeterministicFails polyGridCuedTask rival := by
  obtain ⟨rule, hRule⟩ := react
  by_contra hAll
  have h0 : (PolyKernel.stateAt (polyGridCuedClass.world (false, false)) rival
      (polyGridCuedClass.start (false, false)) 3).1 = some true :=
    (Classical.byContradiction fun hNot => hAll ⟨(false, false), hNot⟩).1
  have h1 : (PolyKernel.stateAt (polyGridCuedClass.world (false, true)) rival
      (polyGridCuedClass.start (false, true)) 3).1 = some true :=
    (Classical.byContradiction fun hNot => hAll ⟨(false, true), hNot⟩).1
  have hState2 : ∀ door : Bool,
      PolyKernel.stateAt (polyGridCuedClass.world (false, door)) rival
        (polyGridCuedClass.start (false, door)) 2 = (none, ⟨0, by decide⟩) := fun _ => rfl
  have hAct0 : PolyKernel.actionAt (polyGridCuedClass.world (false, false)) rival
      (polyGridCuedClass.start (false, false)) 2 =
      rule (PolyPercept.ofFixed (gridCuePercept false)) := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hState2 false]
    exact hRule _ _
  have hAct1 : PolyKernel.actionAt (polyGridCuedClass.world (false, true)) rival
      (polyGridCuedClass.start (false, true)) 2 =
      rule (PolyPercept.ofFixed (gridCuePercept false)) := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hState2 true]
    exact hRule _ _
  have hStep0 : (PolyKernel.stateAt (polyGridCuedClass.world (false, false)) rival
      (polyGridCuedClass.start (false, false)) 3).1 =
      some (decide ((rule (PolyPercept.ofFixed (gridCuePercept false))).val = 0)) := by
    change ((polyGridCuedClass.world (false, false)).step
      (PolyKernel.stateAt (polyGridCuedClass.world (false, false)) rival
        (polyGridCuedClass.start (false, false)) 2)
      (PolyKernel.actionAt (polyGridCuedClass.world (false, false)) rival
        (polyGridCuedClass.start (false, false)) 2)).1 = _
    rw [hState2 false, hAct0]
    rfl
  have hStep1 : (PolyKernel.stateAt (polyGridCuedClass.world (false, true)) rival
      (polyGridCuedClass.start (false, true)) 3).1 =
      some (decide ((rule (PolyPercept.ofFixed (gridCuePercept false))).val = 1)) := by
    change ((polyGridCuedClass.world (false, true)).step
      (PolyKernel.stateAt (polyGridCuedClass.world (false, true)) rival
        (polyGridCuedClass.start (false, true)) 2)
      (PolyKernel.actionAt (polyGridCuedClass.world (false, true)) rival
        (polyGridCuedClass.start (false, true)) 2)).1 = _
    rw [hState2 true, hAct1]
    rfl
  rw [hStep0] at h0
  rw [hStep1] at h1
  have hv0 : (rule (PolyPercept.ofFixed (gridCuePercept false))).val = 0 :=
    of_decide_eq_true (Option.some.inj h0)
  have hv1 : (rule (PolyPercept.ofFixed (gridCuePercept false))).val = 1 :=
    of_decide_eq_true (Option.some.inj h1)
  omega

theorem polyGridCuedTask_rewardOnly_fails (rival : PolyAgent polyGridInterface)
    (blind : PolyRunsAsRewardOnly polyGridCuedClass rival) :
    PolyDeterministicFails polyGridCuedTask rival := by
  by_contra hAll
  obtain ⟨shadow, hDriven, hTrace⟩ := blind
  have hKernelRewardOnly : IsRewardOnly gridCuedVisitClass shadow.toKernel := by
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
  apply gridCued_rewardOnly_refused shadow.toKernel hKernelRewardOnly
  refine ⟨1, Kernel.cuedAll.toFinset, by decide, by decide, fun idx _ => ?_⟩
  refine ⟨Kernel.cuedAll_mem idx, 1, Nat.le_refl 1, Nat.le_refl 1, ?_⟩
  have hMet : (polyTraceOf (polyGridCuedClass.world idx) rival
      (polyGridCuedClass.start idx) 3).1.1 = some true :=
    (Classical.byContradiction fun hNot => hAll ⟨idx, hNot⟩).1
  have hSh := (hTrace idx 3).1
  have hK := PolyKernel.stateAt_ofKernel_toKernel (gridCuedVisitClass.world idx)
    shadow (gridCuedVisitClass.start idx) 3
  exact (congrArg Prod.fst hK).symm.trans ((congrArg Prod.fst hSh).symm.trans hMet)

theorem polyGridCuedTask_freezesAt1_fails (rival : PolyAgent polyGridInterface)
    (frozen : PolyFreezesOnClass polyGridCuedClass rival 1) :
    PolyDeterministicFails polyGridCuedTask rival := by
  by_contra hAll
  have h0 : (PolyKernel.stateAt (polyGridCuedClass.world (false, false)) rival
      (polyGridCuedClass.start (false, false)) 3).1 = some true :=
    (Classical.byContradiction fun hNot => hAll ⟨(false, false), hNot⟩).1
  have h1 : (PolyKernel.stateAt (polyGridCuedClass.world (false, true)) rival
      (polyGridCuedClass.start (false, true)) 3).1 = some true :=
    (Classical.byContradiction fun hNot => hAll ⟨(false, true), hNot⟩).1
  have hMem1 :
      PolyKernel.memoryAt (polyGridCuedClass.world (false, false)) rival
        (polyGridCuedClass.start (false, false)) 1 =
      PolyKernel.memoryAt (polyGridCuedClass.world (false, true)) rival
        (polyGridCuedClass.start (false, true)) 1 := rfl
  obtain ⟨adv, hLaw⟩ := frozen (false, false)
  have hMem2F :
      PolyKernel.memoryAt (polyGridCuedClass.world (false, false)) rival
        (polyGridCuedClass.start (false, false)) 2 =
      adv (PolyKernel.memoryAt (polyGridCuedClass.world (false, false)) rival
        (polyGridCuedClass.start (false, false)) 1) := hLaw 0 _
  have hMem2T :
      PolyKernel.memoryAt (polyGridCuedClass.world (false, true)) rival
        (polyGridCuedClass.start (false, true)) 2 =
      adv (PolyKernel.memoryAt (polyGridCuedClass.world (false, false)) rival
        (polyGridCuedClass.start (false, false)) 1) := by
    change (rival.act
      (PolyKernel.memoryAt (polyGridCuedClass.world (false, true)) rival
        (polyGridCuedClass.start (false, true)) 1) _).2 = _
    rw [← hMem1]
    exact hLaw 0 _
  have hState2 : ∀ door : Bool,
      PolyKernel.stateAt (polyGridCuedClass.world (false, door)) rival
        (polyGridCuedClass.start (false, door)) 2 = (none, ⟨0, by decide⟩) := fun _ => rfl
  have hActEq :
      PolyKernel.actionAt (polyGridCuedClass.world (false, false)) rival
        (polyGridCuedClass.start (false, false)) 2 =
      PolyKernel.actionAt (polyGridCuedClass.world (false, true)) rival
        (polyGridCuedClass.start (false, true)) 2 := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hState2 false, hState2 true, hMem2F, hMem2T]
    rfl
  have hStep0 : (PolyKernel.stateAt (polyGridCuedClass.world (false, false)) rival
      (polyGridCuedClass.start (false, false)) 3).1 =
      some (decide ((PolyKernel.actionAt (polyGridCuedClass.world (false, false)) rival
        (polyGridCuedClass.start (false, false)) 2).val = 0)) := by
    change ((polyGridCuedClass.world (false, false)).step
      (PolyKernel.stateAt (polyGridCuedClass.world (false, false)) rival
        (polyGridCuedClass.start (false, false)) 2)
      (PolyKernel.actionAt (polyGridCuedClass.world (false, false)) rival
        (polyGridCuedClass.start (false, false)) 2)).1 = _
    rw [hState2 false]
    rfl
  have hStep1 : (PolyKernel.stateAt (polyGridCuedClass.world (false, true)) rival
      (polyGridCuedClass.start (false, true)) 3).1 =
      some (decide ((PolyKernel.actionAt (polyGridCuedClass.world (false, true)) rival
        (polyGridCuedClass.start (false, true)) 2).val = 1)) := by
    change ((polyGridCuedClass.world (false, true)).step
      (PolyKernel.stateAt (polyGridCuedClass.world (false, true)) rival
        (polyGridCuedClass.start (false, true)) 2)
      (PolyKernel.actionAt (polyGridCuedClass.world (false, true)) rival
        (polyGridCuedClass.start (false, true)) 2)).1 = _
    rw [hState2 true]
    rfl
  rw [hStep0] at h0
  rw [hStep1, ← hActEq] at h1
  have hv0 : (PolyKernel.actionAt (polyGridCuedClass.world (false, false)) rival
      (polyGridCuedClass.start (false, false)) 2).val = 0 :=
    of_decide_eq_true (Option.some.inj h0)
  have hv1 : (PolyKernel.actionAt (polyGridCuedClass.world (false, false)) rival
      (polyGridCuedClass.start (false, false)) 2).val = 1 :=
    of_decide_eq_true (Option.some.inj h1)
  omega

def polyGridQuietPercept : PolyPercept polyGridInterface :=
  PolyPercept.ofFixed (gridCuePercept false)

def polyGridWinPercept : PolyPercept polyGridInterface :=
  PolyPercept.ofFixed gridWinPercept

def polyGridWinRead (percept : PolyPercept polyGridInterface) : Bool :=
  percept.reward == .one

theorem gridTwoPhase_neverFinished :
    Kernel.NeverFinished (Kernel.twoPhaseSwitchClass (gridCuePercept false) gridWinPercept)
      (fun bits agent => Kernel.MemoryWithin agent bits)
      (Kernel.twoPhaseSwitchScore (gridCuePercept false) gridWinPercept) 2 2 6 :=
  Kernel.twoPhaseSwitch_neverFinished (by decide) (gridCuePercept false) gridWinPercept
    gridWinRead (gridWinRead_quiet false) gridWinRead_win

theorem polyGridTwoPhase_separated :
    ∀ rival : PolyAgent polyGridInterface,
      PolyFreezesOnClass (polyTwoPhaseClass polyGridQuietPercept polyGridWinPercept) rival 2 →
      polyTwoPhaseScore polyGridQuietPercept polyGridWinPercept rival <
        polyTwoPhaseScore polyGridQuietPercept polyGridWinPercept
          (polyTwoBitLearner polyGridInterface_two polyGridWinRead) :=
  poly_twoPhaseSwitch_separated polyGridInterface_two polyGridQuietPercept polyGridWinPercept
    rfl rfl polyGridWinRead (by decide) (by decide)

def rl_gridReach_openLoop_bound : Prop :=
  (∀ stream : Rng.Xoshiro256,
      PolyOpenLoop (polyGridComparator stream) ∧
      PolyExperienceFree (polyGridComparator stream) ∧
      PolyCodecWithin (polyGridComparator stream) 32 4 4 32) ∧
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
  ⟨fun stream =>
      ⟨polyGridComparator_openLoop stream, polyGridComparator_experienceFree stream,
        polyGridComparator_codecWithin stream⟩,
    fun config mode live cap agent openLoop solved each =>
      polyReachClass_openLoop_bound config mode live cap agent openLoop solved each,
    fun config mode live side agent openLoop solved win each =>
      let h := polyReachClass_far_window_unsolved config mode live side agent openLoop
        solved win each
      ⟨h.1, h.2.1, h.2.2.1⟩⟩

def rl_gridCued_perceiving_separation : Prop :=
  (∃ learner : PolyAgent polyGridInterface,
      PolyCodecWithin learner 4 4 4 4 ∧ PolyMeetsSingle polyGridCuedTask learner) ∧
  (∀ rival : PolyAgent polyGridInterface,
      PolyExperienceFree rival → PolyDeterministicFails polyGridCuedTask rival) ∧
  (∀ rival : PolyAgent polyGridInterface,
      PolyReactive rival → PolyDeterministicFails polyGridCuedTask rival) ∧
  (∀ rival : PolyAgent polyGridInterface,
      PolyRunsAsRewardOnly polyGridCuedClass rival →
        PolyDeterministicFails polyGridCuedTask rival) ∧
  (∀ rival : PolyAgent polyGridInterface,
      PolyFreezesOnClass polyGridCuedClass rival 1 →
        PolyDeterministicFails polyGridCuedTask rival) ∧
  ¬ CounterfactuallyFrozenOnClass gridCuedVisitClass gridCuedPupil_keepsOnly 1

theorem rl_gridCued_perceiving_separation_holds : rl_gridCued_perceiving_separation :=
  ⟨⟨polyGridCuedPupil, polyGridCuedPupil_codecWithin, polyGridCuedPupil_meets⟩,
    polyGridCuedTask_experienceFree_fails,
    polyGridCuedTask_reactive_fails,
    polyGridCuedTask_rewardOnly_fails,
    polyGridCuedTask_freezesAt1_fails,
    gridCuedPupil_not_counterfactuallyFrozenOnClass⟩

def rl_gridTwoPhase_neverFinished : Prop :=
  Kernel.NeverFinished (Kernel.twoPhaseSwitchClass (gridCuePercept false) gridWinPercept)
      (fun bits agent => Kernel.MemoryWithin agent bits)
      (Kernel.twoPhaseSwitchScore (gridCuePercept false) gridWinPercept) 2 2 6 ∧
  (∃ learner : PolyAgent polyGridInterface,
    ∀ rival : PolyAgent polyGridInterface,
      PolyFreezesOnClass (polyTwoPhaseClass polyGridQuietPercept polyGridWinPercept) rival 2 →
      polyTwoPhaseScore polyGridQuietPercept polyGridWinPercept rival <
        polyTwoPhaseScore polyGridQuietPercept polyGridWinPercept learner)

theorem rl_gridTwoPhase_neverFinished_holds : rl_gridTwoPhase_neverFinished :=
  ⟨gridTwoPhase_neverFinished,
    ⟨polyTwoBitLearner polyGridInterface_two polyGridWinRead, polyGridTwoPhase_separated⟩⟩

end AcornVerif.Targets.RLComparators
