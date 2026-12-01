module

public import AcornVerif.CurrentAccounting
public import AcornVerif.CuedDoorsPupil
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace AcornVerif.Kernel
open Acorn.Features

variable {interface : Interface}

structure KeepsOnly (agent : Agent interface) (Learned Named : Type)
    (law : Named → Learned → Percept interface → Named) where
  learned : agent.Memory → Learned
  named : agent.Memory → Named
  isSealed : Function.Injective (fun memory => (learned memory, named memory))
  lawful : ∀ memory percept,
    named (agent.act memory percept).2 = law (named memory) (learned memory) percept

def pupilLaw (sees : Percept interface → Bool) (named : Bool × Bool) (_ : Bool × Bool)
    (percept : Percept interface) : Bool × Bool :=
  match named with
  | (false, _) => (true, sees percept)
  | (true, seen) => (false, seen)

def pupil_keepsOnly (four : 4 ≤ interface.actions.word.toNat)
    (signal sees : Percept interface → Bool) :
    KeepsOnly (pupil four signal sees) (Bool × Bool) (Bool × Bool) (pupilLaw sees) where
  learned := fun (memory : Bool × Bool × Bool × Bool) => (memory.2.2.1, memory.2.2.2)
  named := fun (memory : Bool × Bool × Bool × Bool) => (memory.1, memory.2.1)
  isSealed := by
    rintro ⟨phase, seen, first, second⟩ ⟨phase', seen', first', second'⟩ same
    have parts := Prod.mk.inj same
    have doors := Prod.mk.inj parts.1
    have clocks := Prod.mk.inj parts.2
    rw [show phase = phase' from clocks.1, show seen = seen' from clocks.2,
      show first = first' from doors.1, show second = second' from doors.2]
  lawful := by
    rintro ⟨phase, seen, first, second⟩ percept
    cases phase <;> rfl

theorem not_keepsOnly_of_card {agent : Agent interface} {Learned Named : Type}
    [Fintype agent.Memory] [Fintype Learned] [Fintype Named]
    (more : Fintype.card Learned * Fintype.card Named < Fintype.card agent.Memory)
    (law : Named → Learned → Percept interface → Named) :
    IsEmpty (KeepsOnly agent Learned Named law) :=
  ⟨fun keeps => by
    have fits := Fintype.card_le_of_injective _ keeps.isSealed
    rw [Fintype.card_prod] at fits
    exact absurd more (Nat.not_lt.mpr fits)⟩

theorem pupil_not_keepsOnly (four : 4 ≤ interface.actions.word.toNat)
    (signal sees : Percept interface → Bool)
    (law : Bool → Bool × Bool → Percept interface → Bool) :
    IsEmpty (KeepsOnly (pupil four signal sees) (Bool × Bool) Bool law) := by
  have more : Fintype.card (Bool × Bool) * Fintype.card Bool <
      Fintype.card (Bool × Bool × Bool × Bool) := by decide
  exact @not_keepsOnly_of_card interface (pupil four signal sees) (Bool × Bool) Bool
    (inferInstanceAs (Fintype (Bool × Bool × Bool × Bool))) _ _ more law

theorem not_sealed_beside {Memory Record Learned Named : Type} (learned : Memory → Learned)
    (named : Memory → Named) (memory : Memory) (first second : Record) (differ : first ≠ second) :
    ¬ Function.Injective
      (fun pair : Memory × Record => (learned pair.1, named pair.1)) :=
  fun injective => differ (congrArg Prod.snd
    (injective (a₁ := (memory, first)) (a₂ := (memory, second)) rfl))

theorem no_room_beside {Memory Record State : Type} [Fintype Memory] [Fintype Record]
    [Fintype State] [Nonempty Memory] (full : Fintype.card State ≤ Fintype.card Memory)
    (two : 2 ≤ Fintype.card Record) (view : Memory × Record → State) :
    ¬ Function.Injective view := by
  intro injective
  have fits := Fintype.card_le_of_injective view injective
  rw [Fintype.card_prod] at fits
  have twice : Fintype.card Memory * 2 ≤ Fintype.card Memory * Fintype.card Record :=
    Nat.mul_le_mul_left _ two
  have positive : 0 < Fintype.card Memory := Fintype.card_pos
  omega

def StopsLearningAt {agent : Agent interface} {Learned Named : Type}
    {law : Named → Learned → Percept interface → Named} (keeps : KeepsOnly agent Learned Named law)
    (world : World interface) (start : world.State) (time : ℕ) : Prop :=
  ∀ later, time ≤ later →
    keeps.learned (memoryAt world agent start later) =
      keeps.learned (memoryAt world agent start time)

def declaresNothing (agent : Agent interface) :
    KeepsOnly agent Unit agent.Memory (fun memory _ percept => (agent.act memory percept).2) where
  learned := fun _ => ()
  named := fun memory => memory
  isSealed := fun _ _ same => congrArg Prod.snd same
  lawful := fun _ _ => rfl

theorem nothing_stops (agent : Agent interface) (world : World interface) (start : world.State)
    (time : ℕ) : StopsLearningAt (declaresNothing agent) world start time :=
  fun _ _ => rfl

def FreezesFrom (agent : Agent interface) (frozen : agent.Memory) : Prop :=
  ∃ advance : agent.Memory → agent.Memory, ∀ (later : ℕ) (percept : Percept interface),
    (agent.act (advanced advance frozen later) percept).2 =
      advance (advanced advance frozen later)

def FreezesAt (agent : Agent interface) (world : World interface) (start : world.State)
    (time : ℕ) : Prop :=
  FreezesFrom agent (memoryAt world agent start time)

def FreezesOnClass (family : WorldClass interface) (agent : Agent interface) (time : ℕ) : Prop :=
  ∀ index, FreezesAt agent (family.world index) (family.start index) time

theorem ExperienceFree.freezesFrom {agent : Agent interface} (free : ExperienceFree agent)
    (frozen : agent.Memory) : FreezesFrom agent frozen := by
  obtain ⟨advance, law⟩ := free
  exact ⟨advance, fun later percept => law (advanced advance frozen later) percept⟩

theorem ExperienceFree.freezesAt {agent : Agent interface} (free : ExperienceFree agent)
    (world : World interface) (start : world.State) (time : ℕ) :
    FreezesAt agent world start time :=
  free.freezesFrom (memoryAt world agent start time)

theorem FreezesFrom.driven_eq {agent : Agent interface} {frozen : agent.Memory}
    {advance : agent.Memory → agent.Memory}
    (law : ∀ (later : ℕ) (percept : Percept interface),
      (agent.act (advanced advance frozen later) percept).2 =
        advance (advanced advance frozen later))
    (percepts : ℕ → Percept interface) (later : ℕ) :
    driven (agent.resume frozen) percepts later = advanced advance frozen later := by
  induction later with
  | zero => rfl
  | succ later ih =>
    change (agent.act (driven (agent.resume frozen) percepts later) (percepts later)).2 =
      advance (advanced advance frozen later)
    rw [ih]
    exact law later (percepts later)

theorem FreezesFrom.asExperienceFree {agent : Agent interface} {frozen : agent.Memory}
    (freezes : FreezesFrom agent frozen) :
    ∃ shadow : Agent interface, ExperienceFree shadow ∧
      ∀ (percepts : ℕ → Percept interface) (time : ℕ),
        response (agent.resume frozen) percepts time = response shadow percepts time := by
  obtain ⟨advance, law⟩ := freezes
  let shadow : Agent interface :=
    { Memory := ℕ
      initial := 0
      act := fun count percept =>
        ((agent.act (advanced advance frozen count) percept).1, count + 1) }
  have clock : ∀ (percepts : ℕ → Percept interface) (time : ℕ),
      driven shadow percepts time = time := by
    intro percepts time
    induction time with
    | zero => rfl
    | succ time ih => exact congrArg Nat.succ ih
  refine ⟨shadow, ⟨Nat.succ, fun _ _ => rfl⟩, fun percepts time => ?_⟩
  change (agent.act (driven (agent.resume frozen) percepts time) (percepts time)).1 =
    (agent.act (advanced advance frozen (driven shadow percepts time)) (percepts time)).1
  rw [FreezesFrom.driven_eq law percepts time, clock percepts time]

theorem FreezesFrom.memory_eq_of_zero {agent : Agent interface} {frozen : agent.Memory}
    (freezes : FreezesFrom agent frozen) (first second : Percept interface) :
    (agent.act frozen first).2 = (agent.act frozen second).2 := by
  obtain ⟨advance, law⟩ := freezes
  exact (law 0 first).trans (law 0 second).symm

def learnThenFreeze (cutoff : ℕ) (stepAct : Percept interface → Act interface)
    (defaultAct : Act interface) (record : Percept interface → Bool) : Agent interface where
  Memory := ℕ × Bool
  initial := (0, false)
  act := fun memory percept =>
    (if memory.2 then stepAct percept else defaultAct,
      if memory.1 < cutoff then (memory.1 + 1, memory.2 || record percept)
      else (memory.1 + 1, memory.2))

theorem learnThenFreeze_clock (cutoff : ℕ) (stepAct : Percept interface → Act interface)
    (defaultAct : Act interface) (record : Percept interface → Bool) (world : World interface)
    (start : world.State) (time : ℕ) :
    (memoryAt world (learnThenFreeze cutoff stepAct defaultAct record) start time).1 = time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    change (if (memoryAt world (learnThenFreeze cutoff stepAct defaultAct record) start time).1 <
        cutoff then
      ((memoryAt world (learnThenFreeze cutoff stepAct defaultAct record) start time).1 + 1,
        (memoryAt world (learnThenFreeze cutoff stepAct defaultAct record) start time).2 ||
          record (perceptAt world (learnThenFreeze cutoff stepAct defaultAct record) start time))
    else
      ((memoryAt world (learnThenFreeze cutoff stepAct defaultAct record) start time).1 + 1,
        (memoryAt world (learnThenFreeze cutoff stepAct defaultAct record) start time).2)).1 =
      time + 1
    split <;> exact congrArg Nat.succ ih

theorem learnThenFreeze_freezesAt (cutoff : ℕ) (stepAct : Percept interface → Act interface)
    (defaultAct : Act interface) (record : Percept interface → Bool) (world : World interface)
    (start : world.State) :
    FreezesAt (learnThenFreeze cutoff stepAct defaultAct record) world start cutoff := by
  let adv : ℕ × Bool → ℕ × Bool := fun pair => (pair.1 + 1, pair.2)
  let frozen : ℕ × Bool :=
    memoryAt world (learnThenFreeze cutoff stepAct defaultAct record) start cutoff
  have shift : ∀ (pair : ℕ × Bool) (later : ℕ),
      (advanced adv pair later).1 = pair.1 + later := by
    intro pair later
    induction later with
    | zero => rfl
    | succ later ih => exact (congrArg (· + 1) ih).trans (Nat.add_assoc pair.1 later 1)
  refine ⟨adv, fun later percept => ?_⟩
  have past : ¬ (advanced adv frozen later).1 < cutoff := by
    rw [shift]
    have clock : frozen.1 = cutoff :=
      learnThenFreeze_clock cutoff stepAct defaultAct record world start cutoff
    omega
  change (if (advanced adv frozen later).1 < cutoff then
      ((advanced adv frozen later).1 + 1, (advanced adv frozen later).2 || record percept)
    else adv (advanced adv frozen later)) = adv (advanced adv frozen later)
  exact ite_eq_right past

theorem learnThenFreeze_not_experienceFree {cutoff : ℕ} (positive : 0 < cutoff)
    (stepAct : Percept interface → Act interface) (defaultAct : Act interface)
    (record : Percept interface → Bool) {first second : Percept interface}
    (differ : record first ≠ record second) :
    ¬ ExperienceFree (learnThenFreeze cutoff stepAct defaultAct record) := by
  rintro ⟨advance, law⟩
  have same := (law (0, false) first).trans (law (0, false) second).symm
  change (if 0 < cutoff then (1, false || record first) else (1, false)) =
    (if 0 < cutoff then (1, false || record second) else (1, false)) at same
  rw [ite_eq_left positive, ite_eq_left positive] at same
  have flags := congrArg Prod.snd same
  simp only [Bool.false_or] at flags
  exact differ flags

theorem pupil_not_freezesAt_zero (four : 4 ≤ interface.actions.word.toNat)
    (signal sees : Percept interface → Bool) (world : World interface) (start : world.State)
    {first second : Percept interface} (differ : sees first ≠ sees second) :
    ¬ FreezesAt (pupil four signal sees) world start 0 := by
  intro freezes
  have same := freezes.memory_eq_of_zero first second
  have seen : sees first = sees second := congrArg (fun memory => memory.2.1) same
  exact differ seen

def smuggler (four : 4 ≤ interface.actions.word.toNat) (signal sees : Percept interface → Bool) :
    Agent interface where
  Memory := Bool × (Bool × Bool × Bool × Bool)
  initial := (false, (false, false, false, false))
  act := fun memory percept =>
    (((pupil four signal sees).act memory.2 percept).1,
      (memory.1, ((pupil four signal sees).act memory.2 percept).2))

def smuggler_keepsOnly (four : 4 ≤ interface.actions.word.toNat)
    (signal sees : Percept interface → Bool) :
    KeepsOnly (smuggler four signal sees) Bool (Bool × Bool × Bool × Bool)
      (fun named _ percept => ((pupil four signal sees).act named percept).2) where
  learned := Prod.fst
  named := Prod.snd
  isSealed := fun _ _ same =>
    Prod.ext (congrArg Prod.fst same) (congrArg Prod.snd same)
  lawful := fun _ _ => rfl

theorem smuggler_stops (four : 4 ≤ interface.actions.word.toNat)
    (signal sees : Percept interface → Bool) (world : World interface) (start : world.State)
    (time : ℕ) :
    StopsLearningAt (smuggler_keepsOnly four signal sees) world start time := by
  have fixed : ∀ count, (memoryAt world (smuggler four signal sees) start count).1 = false := by
    intro count
    induction count with
    | zero => rfl
    | succ count ih => exact ih
  intro later _
  exact (fixed later).trans (fixed time).symm

theorem smuggler_not_freezesAt_zero (four : 4 ≤ interface.actions.word.toNat)
    (signal sees : Percept interface → Bool) (world : World interface) (start : world.State)
    {first second : Percept interface} (differ : sees first ≠ sees second) :
    ¬ FreezesAt (smuggler four signal sees) world start 0 := by
  intro freezes
  have same := freezes.memory_eq_of_zero first second
  have seen : sees first = sees second := congrArg (fun memory => memory.2.2.1) same
  exact differ seen

theorem ExperienceFree.freezesOnClass {agent : Agent interface} (free : ExperienceFree agent)
    (family : WorldClass interface) (time : ℕ) :
    FreezesOnClass family agent time :=
  fun index => free.freezesAt (family.world index) (family.start index) time

theorem advanced_add {Memory : Type} (advance : Memory → Memory) (initial : Memory)
    (first second : ℕ) :
    advanced advance (advanced advance initial first) second =
      advanced advance initial (first + second) := by
  induction second with
  | zero => rfl
  | succ second ih => exact congrArg advance ih

theorem FreezesFrom.later {agent : Agent interface} {frozen : agent.Memory}
    (freezes : FreezesFrom agent frozen) (percepts : ℕ → Percept interface) (step : ℕ) :
    FreezesFrom agent (driven (agent.resume frozen) percepts step) := by
  obtain ⟨advance, law⟩ := freezes
  rw [FreezesFrom.driven_eq law percepts step]
  refine ⟨advance, fun later percept => ?_⟩
  rw [advanced_add]
  exact law (step + later) percept

theorem FreezesAt.mono {agent : Agent interface} {world : World interface} {start : world.State}
    {first second : ℕ} (freezes : FreezesAt agent world start first) (order : first ≤ second) :
    FreezesAt agent world start second := by
  have split : second = first + (second - first) := (Nat.add_sub_of_le order).symm
  rw [FreezesAt, split, memoryAt_add, memoryAt_driven]
  exact freezes.later _ (second - first)

theorem FreezesOnClass.mono {family : WorldClass interface} {agent : Agent interface}
    {first second : ℕ} (freezes : FreezesOnClass family agent first) (order : first ≤ second) :
    FreezesOnClass family agent second :=
  fun index => (freezes index).mono order

theorem FreezesFrom.memoryAt_eq {agent : Agent interface} {frozen : agent.Memory}
    {advance : agent.Memory → agent.Memory}
    (law : ∀ (later : ℕ) (percept : Percept interface),
      (agent.act (advanced advance frozen later) percept).2 =
        advance (advanced advance frozen later))
    (world : World interface) (start : world.State) (later : ℕ) :
    memoryAt world (agent.resume frozen) start later = advanced advance frozen later := by
  rw [memoryAt_driven]
  exact FreezesFrom.driven_eq law _ later

structure PerceptWindow (interface : Interface) where
  State : Type
  initial : State
  step : State → Frame interface → State

def runWindow (window : PerceptWindow interface) (percepts : ℕ → Percept interface) :
    ℕ → window.State
  | 0 => window.initial
  | time + 1 =>
    window.step (runWindow window percepts time) { (percepts time).frame with achieved := false }

theorem runWindow_reward_achieved_blind (window : PerceptWindow interface)
    (first second : ℕ → Percept interface) (time : ℕ)
    (same : ∀ earlier, earlier < time →
      { (first earlier).frame with achieved := false } =
        { (second earlier).frame with achieved := false }) :
    runWindow window first time = runWindow window second time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    change window.step (runWindow window first time)
        { (first time).frame with achieved := false } =
      window.step (runWindow window second time)
        { (second time).frame with achieved := false }
    rw [ih (fun earlier before => same earlier (Nat.lt_succ_of_lt before)),
      same time (Nat.lt_succ_self time)]

def clockWindow (interface : Interface) : PerceptWindow interface where
  State := ℕ
  initial := 0
  step := fun count _ => count + 1

theorem runWindow_clock (percepts : ℕ → Percept interface) (time : ℕ) :
    runWindow (clockWindow interface) percepts time = time := by
  induction time with
  | zero => rfl
  | succ time ih => exact congrArg Nat.succ ih

def FreezesWithWindowFrom (window : PerceptWindow interface) (agent : Agent interface)
    (frozen : agent.Memory) : Prop :=
  ∃ policy : window.State → Percept interface → Act interface,
    ∀ (percepts : ℕ → Percept interface) (time : ℕ),
      response (agent.resume frozen) percepts time =
        policy (runWindow window percepts time) (percepts time)

def FreezesWithWindowAt (window : PerceptWindow interface) (agent : Agent interface)
    (world : World interface) (start : world.State) (time : ℕ) : Prop :=
  FreezesWithWindowFrom window agent (memoryAt world agent start time)

theorem FreezesFrom.freezesWithClockWindow {agent : Agent interface} {frozen : agent.Memory}
    (freezes : FreezesFrom agent frozen) :
    FreezesWithWindowFrom (clockWindow interface) agent frozen := by
  obtain ⟨advance, law⟩ := freezes
  refine ⟨fun count percept => (agent.act (advanced advance frozen count) percept).1,
    fun percepts time => ?_⟩
  change (agent.act (driven (agent.resume frozen) percepts time) (percepts time)).1 = _
  rw [FreezesFrom.driven_eq law percepts time, runWindow_clock]

def CounterfactuallyFrozen {agent : Agent interface} {Learned Named : Type}
    {law : Named → Learned → Percept interface → Named}
    (keeps : KeepsOnly agent Learned Named law) (frozen : agent.Memory) : Prop :=
  ∀ (percepts : ℕ → Percept interface) (later : ℕ),
    keeps.learned (driven (agent.resume frozen) percepts later) = keeps.learned frozen

theorem CounterfactuallyFrozen.stopsLearningAt {agent : Agent interface} {Learned Named : Type}
    {law : Named → Learned → Percept interface → Named}
    {keeps : KeepsOnly agent Learned Named law} {world : World interface} {start : world.State}
    {time : ℕ} (frozen : CounterfactuallyFrozen keeps (memoryAt world agent start time)) :
    StopsLearningAt keeps world start time := by
  intro later order
  have split : later = time + (later - time) := (Nat.add_sub_of_le order).symm
  rw [split, memoryAt_add, memoryAt_driven]
  exact frozen _ (later - time)

theorem counterfactuallyFrozen_prod_iff {agent : Agent interface}
    {Weights Meta Named : Type}
    {law : Named → Weights × Meta → Percept interface → Named}
    (keeps : KeepsOnly agent (Weights × Meta) Named law) (frozen : agent.Memory) :
    CounterfactuallyFrozen keeps frozen ↔
      (∀ (percepts : ℕ → Percept interface) (later : ℕ),
        (keeps.learned (driven (agent.resume frozen) percepts later)).1 =
          (keeps.learned frozen).1) ∧
      (∀ (percepts : ℕ → Percept interface) (later : ℕ),
        (keeps.learned (driven (agent.resume frozen) percepts later)).2 =
          (keeps.learned frozen).2) := by
  constructor
  · intro frozenAll
    exact ⟨fun percepts later => congrArg Prod.fst (frozenAll percepts later),
      fun percepts later => congrArg Prod.snd (frozenAll percepts later)⟩
  · rintro ⟨weightsFixed, metaFixed⟩ percepts later
    exact Prod.ext (weightsFixed percepts later) (metaFixed percepts later)

theorem FreezesFrom.counterfactuallyFrozen_of_invariant {agent : Agent interface}
    {Learned Named : Type} {law : Named → Learned → Percept interface → Named}
    (keeps : KeepsOnly agent Learned Named law) {frozen : agent.Memory}
    {advance : agent.Memory → agent.Memory}
    (advLaw : ∀ (later : ℕ) (percept : Percept interface),
      (agent.act (advanced advance frozen later) percept).2 =
        advance (advanced advance frozen later))
    (keepsLearned : ∀ later,
      keeps.learned (advance (advanced advance frozen later)) =
        keeps.learned (advanced advance frozen later)) :
    CounterfactuallyFrozen keeps frozen := by
  intro percepts later
  rw [FreezesFrom.driven_eq advLaw percepts later]
  induction later with
  | zero => rfl
  | succ later ih => exact (keepsLearned later).trans ih

def fixedStepSizeLearner (stepAct : Bool → Act interface)
    (signal : Percept interface → Bool) : Agent interface where
  Memory := (Bool × Bool) × ℕ
  initial := ((false, false), 0)
  act := fun memory percept =>
    (stepAct memory.1.1, ((memory.1.1 || signal percept, memory.1.2), memory.2 + 1))

def fixedStepSizeLearner_keepsOnly (stepAct : Bool → Act interface)
    (signal : Percept interface → Bool) :
    KeepsOnly (fixedStepSizeLearner stepAct signal) (Bool × Bool) ℕ
      (fun count _ _ => count + 1) where
  learned := Prod.fst
  named := Prod.snd
  isSealed := fun _ _ same => Prod.ext (congrArg Prod.fst same) (congrArg Prod.snd same)
  lawful := fun _ _ => rfl

theorem fixedStepSizeLearner_meta_const (stepAct : Bool → Act interface)
    (signal : Percept interface → Bool) (percepts : ℕ → Percept interface) (later : ℕ) :
    ((fixedStepSizeLearner_keepsOnly stepAct signal).learned
      (driven (fixedStepSizeLearner stepAct signal) percepts later)).2 = false := by
  induction later with
  | zero => rfl
  | succ later ih => exact ih

theorem fixedStepSizeLearner_not_counterfactuallyFrozen (stepAct : Bool → Act interface)
    (signal : Percept interface → Bool) {hit : Percept interface} (fired : signal hit = true) :
    ¬ CounterfactuallyFrozen (fixedStepSizeLearner_keepsOnly stepAct signal)
      (fixedStepSizeLearner stepAct signal).initial := by
  intro frozen
  have step1 := frozen (fun _ => hit) 1
  have weight : (false || signal hit) = false := congrArg Prod.fst step1
  rw [fired] at weight
  exact Bool.noConfusion weight

theorem fixedStepSizeLearner_not_freezesAt_zero (stepAct : Bool → Act interface)
    (signal : Percept interface → Bool) (world : World interface) (start : world.State)
    {quiet hit : Percept interface} (differ : signal quiet ≠ signal hit) :
    ¬ FreezesAt (fixedStepSizeLearner stepAct signal) world start 0 := by
  intro freezes
  have same := freezes.memory_eq_of_zero quiet hit
  have weight : (false || signal quiet) = (false || signal hit) :=
    congrArg (fun memory => memory.1.1) same
  simp only [Bool.false_or] at weight
  exact differ weight

end AcornVerif.Kernel

namespace AcornVerif.Persistence
open Acorn Acorn.Features Acorn.Handcrafted

variable {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
  {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}

theorem control_sealed : Function.Injective
    (fun agent : Agent interface profile config criterion dimension planning => agent.control) := by
  rintro ⟨control, aligned, episodes⟩ ⟨other, aligned', episodes'⟩ same
  have equal : control = other := same
  subst equal
  rfl

structure Recorder (interface : Interface) (profile : FeatureProfile) (config : Features.Config)
    (criterion : Criterion) (dimension : Dimension) (planning : PlanningSelection) where
  learner : Agent interface profile config criterion dimension planning
  route : List ℕ

theorem recorder_unsealed
    (agent : Agent interface profile config criterion dimension planning) :
    ¬ Function.Injective
      (fun recorder : Recorder interface profile config criterion dimension planning =>
        recorder.learner.control) := by
  intro injective
  have same := injective (a₁ := ⟨agent, []⟩) (a₂ := ⟨agent, [0]⟩) rfl
  have routes := congrArg Recorder.route same
  cases routes

end AcornVerif.Persistence
