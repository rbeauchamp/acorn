module

public import Acorn.Composition
public import AcornVerif.Capacity
public import AcornVerif.KernelPersistence
public import AcornVerif.Perceiving
public import AcornVerif.PolyKernel

@[expose] public section

namespace AcornVerif.Comparators
open Acorn Acorn.Features Acorn.Poly Acorn.Composition AcornVerif.Kernel AcornVerif.PolyKernel

variable {iface : Interface} {piface : PolyInterface}

abbrev IsExperienceFree (agent : Kernel.Agent iface) : Prop :=
  Kernel.ExperienceFree agent

abbrev IsOpenLoop (agent : Kernel.Agent iface) : Prop :=
  Kernel.OpenLoop agent

abbrev IsReactive (agent : Kernel.Agent iface) : Prop :=
  Kernel.Reactive agent

def IsRewardDriven (agent : Kernel.Agent iface) : Prop :=
  Kernel.FeedbackDriven (fun p : Percept iface => p.reward) agent

def IsRewardOnly (family : WorldClass iface) (agent : Kernel.Agent iface) : Prop :=
  Kernel.RunsAsDriven (fun p : Percept iface => p.reward)
    (fun idx => ⟨family.world idx, family.start idx⟩) agent

theorem IsRewardDriven.isRewardOnly {family : WorldClass iface} {agent : Kernel.Agent iface}
    (driven : IsRewardDriven agent) : IsRewardOnly family agent :=
  driven.runsAsDriven _

def StatePartition.toKeepsOnly {agent : Kernel.Agent iface}
    (part : StatePartition agent.Memory)
    (auxLaw : part.auxiliary.Carrier → part.learned.Carrier → Percept iface →
      part.auxiliary.Carrier)
    (lawful : ∀ memory percept,
      part.auxiliary.project (agent.act memory percept).2 =
        auxLaw (part.auxiliary.project memory) (part.learned.project memory) percept) :
    KeepsOnly agent part.learned.Carrier part.auxiliary.Carrier auxLaw where
  learned := part.learned.project
  named := part.auxiliary.project
  isSealed := by
    intro left right same
    have hl : part.learned.project left = part.learned.project right := congrArg Prod.fst same
    have ha : part.auxiliary.project left = part.auxiliary.project right := congrArg Prod.snd same
    rw [← part.splitReconstruct left, ← part.splitReconstruct right, hl, ha]
  lawful := lawful

def StopsLearningBeforeHorizon {Resource : Type} (family : WorldClass iface)
    (within : Resource → Kernel.Agent iface → Prop) (bound : Resource)
    (cutoff horizon : ℕ) (agent : Kernel.Agent iface) : Prop :=
  cutoff < horizon ∧ within bound agent ∧ FreezesOnClass family agent cutoff

def CounterfactuallyFrozenOnClass (family : WorldClass iface)
    {agent : Kernel.Agent iface} {Learned Named : Type}
    {law : Named → Learned → Percept iface → Named}
    (keeps : KeepsOnly agent Learned Named law) (cutoff : ℕ) : Prop :=
  ∀ index, CounterfactuallyFrozen keeps (Kernel.memoryAt (family.world index) agent
    (family.start index) cutoff)

theorem CounterfactuallyFrozenOnClass.stopsOnClass {family : WorldClass iface}
    {agent : Kernel.Agent iface} {Learned Named : Type}
    {law : Named → Learned → Percept iface → Named}
    {keeps : KeepsOnly agent Learned Named law} {cutoff : ℕ}
    (frozen : CounterfactuallyFrozenOnClass family keeps cutoff) :
    ∀ index, StopsLearningAt keeps (family.world index) (family.start index) cutoff :=
  fun index => (frozen index).stopsLearningAt

structure PublicSolverClass (iface : Interface) (Within : Kernel.Agent iface → Prop) where
  Params : Type
  Admissible : Params → Prop
  nonempty : ∃ p, Admissible p
  solver : Params → Kernel.Agent iface
  within : ∀ p, Admissible p → Within (solver p)

structure UncomposedConstituents (iface : Interface) where
  ConstituentId : Type
  agent : ConstituentId → Kernel.Agent iface

structure SoundNaiveWiring (iface : Interface) (Within : Kernel.Agent iface → Prop) where
  Params : Type
  Admissible : Params → Prop
  nonempty : ∃ p, Admissible p
  wired : Params → Kernel.Agent iface
  within : ∀ p, Admissible p → Within (wired p)

def PolyExperienceFree (agent : PolyAgent piface) : Prop :=
  ∃ advance : agent.Memory → agent.Memory,
    ∀ memory percept, (agent.act memory percept).2 = advance memory

def PolyOpenLoop (agent : PolyAgent piface) : Prop :=
  ∃ (advance : agent.Memory → agent.Memory)
    (choose : agent.Memory → ActionMask piface.maxActions → PolyAction piface),
    ∀ memory percept,
      agent.act memory percept = (choose memory percept.available, advance memory)

def PolyReactive (agent : PolyAgent piface) : Prop :=
  ∃ rule : PolyPercept piface → PolyAction piface,
    ∀ memory percept, (agent.act memory percept).1 = rule percept

theorem PolyOpenLoop.experienceFree {agent : PolyAgent piface} (blind : PolyOpenLoop agent) :
    PolyExperienceFree agent := by
  obtain ⟨advance, choose, law⟩ := blind
  exact ⟨advance, fun memory percept => congrArg Prod.snd (law memory percept)⟩

def PolyRewardDriven (agent : PolyAgent piface) : Prop :=
  ∀ (first second : ℕ → PolyPercept piface) (time : ℕ),
    (∀ earlier, earlier ≤ time →
      (first earlier).reward = (second earlier).reward ∧
        (first earlier).available = (second earlier).available) →
    PolyKernel.response agent first time = PolyKernel.response agent second time

def PolyRunsAsRewardOnly (family : PolyWorldClass piface) (agent : PolyAgent piface) : Prop :=
  ∃ shadow : PolyAgent piface, PolyRewardDriven shadow ∧
    ∀ index time,
      PolyKernel.stateAt (family.world index) agent (family.start index) time =
        PolyKernel.stateAt (family.world index) shadow (family.start index) time

theorem PolyRewardDriven.runsAsRewardOnly {family : PolyWorldClass piface}
    {agent : PolyAgent piface} (driven : PolyRewardDriven agent) :
    PolyRunsAsRewardOnly family agent :=
  ⟨agent, driven, fun _ _ => rfl⟩

def PolyFreezesFrom (agent : PolyAgent piface) (frozen : agent.Memory) : Prop :=
  ∃ advance : agent.Memory → agent.Memory, ∀ (later : ℕ) (percept : PolyPercept piface),
    (agent.act (Kernel.advanced advance frozen later) percept).2 =
      advance (Kernel.advanced advance frozen later)

def PolyFreezesAt (agent : PolyAgent piface) (world : PolyWorld piface)
    (start : world.State) (time : ℕ) : Prop :=
  PolyFreezesFrom agent (PolyKernel.memoryAt world agent start time)

def PolyFreezesOnClass (family : PolyWorldClass piface) (agent : PolyAgent piface)
    (time : ℕ) : Prop :=
  ∀ index, PolyFreezesAt agent (family.world index) (family.start index) time

theorem PolyExperienceFree.freezesFrom {agent : PolyAgent piface}
    (free : PolyExperienceFree agent) (frozen : agent.Memory) :
    PolyFreezesFrom agent frozen := by
  obtain ⟨advance, law⟩ := free
  exact ⟨advance, fun later percept => law (Kernel.advanced advance frozen later) percept⟩

theorem PolyExperienceFree.freezesOnClass {agent : PolyAgent piface}
    (free : PolyExperienceFree agent) (family : PolyWorldClass piface) (time : ℕ) :
    PolyFreezesOnClass family agent time :=
  fun index => free.freezesFrom (PolyKernel.memoryAt (family.world index) agent
    (family.start index) time)

theorem PolyFreezesFrom.driven_eq {agent : PolyAgent piface} {frozen : agent.Memory}
    {advance : agent.Memory → agent.Memory}
    (law : ∀ (later : ℕ) (percept : PolyPercept piface),
      (agent.act (Kernel.advanced advance frozen later) percept).2 =
        advance (Kernel.advanced advance frozen later))
    (percepts : ℕ → PolyPercept piface) (later : ℕ) :
    PolyKernel.driven (agent.resume frozen) percepts later =
      Kernel.advanced advance frozen later := by
  induction later with
  | zero => rfl
  | succ later ih =>
    change (agent.act (PolyKernel.driven (agent.resume frozen) percepts later)
        (percepts later)).2 = advance (Kernel.advanced advance frozen later)
    rw [ih]
    exact law later (percepts later)

theorem PolyFreezesFrom.memoryAt_eq {agent : PolyAgent piface} {frozen : agent.Memory}
    {advance : agent.Memory → agent.Memory}
    (law : ∀ (later : ℕ) (percept : PolyPercept piface),
      (agent.act (Kernel.advanced advance frozen later) percept).2 =
        advance (Kernel.advanced advance frozen later))
    (world : PolyWorld piface) (start : world.State) (later : ℕ) :
    PolyKernel.memoryAt world (agent.resume frozen) start later =
      Kernel.advanced advance frozen later := by
  rw [PolyKernel.memoryAt_driven]
  exact PolyFreezesFrom.driven_eq law _ later

theorem PolyFreezesFrom.later {agent : PolyAgent piface} {frozen : agent.Memory}
    (freezes : PolyFreezesFrom agent frozen) (percepts : ℕ → PolyPercept piface) (step : ℕ) :
    PolyFreezesFrom agent (PolyKernel.driven (agent.resume frozen) percepts step) := by
  obtain ⟨advance, law⟩ := freezes
  rw [PolyFreezesFrom.driven_eq law percepts step]
  refine ⟨advance, fun later percept => ?_⟩
  rw [Kernel.advanced_add]
  exact law (step + later) percept

theorem PolyFreezesAt.mono {agent : PolyAgent piface} {world : PolyWorld piface}
    {start : world.State} {first second : ℕ}
    (freezes : PolyFreezesAt agent world start first) (order : first ≤ second) :
    PolyFreezesAt agent world start second := by
  have split : second = first + (second - first) := (Nat.add_sub_of_le order).symm
  rw [PolyFreezesAt, split, PolyKernel.memoryAt_add, PolyKernel.memoryAt_driven]
  exact freezes.later _ (second - first)

theorem PolyFreezesOnClass.mono {family : PolyWorldClass piface} {agent : PolyAgent piface}
    {first second : ℕ} (freezes : PolyFreezesOnClass family agent first) (order : first ≤ second) :
    PolyFreezesOnClass family agent second :=
  fun index => (freezes index).mono order

structure PolyPublicSolverClass (piface : PolyInterface) (Within : PolyAgent piface → Prop) where
  Params : Type
  Admissible : Params → Prop
  nonempty : ∃ p, Admissible p
  solver : Params → PolyAgent piface
  within : ∀ p, Admissible p → Within (solver p)

structure PolyUncomposedConstituents (piface : PolyInterface) where
  ConstituentId : Type
  agent : ConstituentId → PolyAgent piface

structure PolySoundNaiveWiring (piface : PolyInterface) (Within : PolyAgent piface → Prop) where
  Params : Type
  Admissible : Params → Prop
  nonempty : ∃ p, Admissible p
  wired : Params → PolyAgent piface
  within : ∀ p, Admissible p → Within (wired p)

def clockedPolicy (policy : ℕ → Percept iface → Act iface) : Kernel.Agent iface where
  Memory := ℕ × Unit
  initial := (0, ())
  act memory percept := (policy memory.1 percept, (memory.1 + 1, ()))

theorem clockedPolicy_experienceFree (policy : ℕ → Percept iface → Act iface) :
    IsExperienceFree (clockedPolicy policy) :=
  ⟨fun pair => (pair.1 + 1, ()), fun _ _ => rfl⟩

theorem clockedPolicy_freezesOnClass (policy : ℕ → Percept iface → Act iface)
    (family : WorldClass iface) (time : ℕ) :
    FreezesOnClass family (clockedPolicy policy) time :=
  (clockedPolicy_experienceFree policy).freezesOnClass family time

theorem twoPhaseSwitch_stopsLearning_separated (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ learner : Kernel.Agent iface,
      MemoryWithin learner 2 ∧
      ∀ rival : Kernel.Agent iface,
        StopsLearningBeforeHorizon (twoPhaseSwitchClass quiet hit)
          (fun bits a => MemoryWithin a bits) 2 2 6 rival →
        twoPhaseSwitchScore quiet hit 2 rival < twoPhaseSwitchScore quiet hit 2 learner := by
  obtain ⟨_, learner, fits, beats⟩ :=
    twoPhaseSwitch_neverFinished two quiet hit isHit quietFalse hitTrue
  exact ⟨learner, fits, fun rival ⟨_, rivalFits, frozen⟩ => beats rival rivalFits frozen⟩

def cuedBitWorld (two : 2 ≤ iface.actions.word.toNat) (cue : Bool → Percept iface)
    (target : Bool) : Kernel.World iface where
  State := Option Bool
  step state action :=
    match state with
    | none => some (decide (action = bitAct two target))
    | some won => some won
  percept _ := cue target

def cuedBitClass (two : 2 ≤ iface.actions.word.toNat) (cue : Bool → Percept iface) :
    WorldClass iface where
  Index := Bool
  world target := cuedBitWorld two cue target
  start _ := none

def cuedBitScore (two : 2 ≤ iface.actions.word.toNat) (cue : Bool → Percept iface)
    (agent : Kernel.Agent iface) : ℕ :=
  (match Kernel.stateAt (cuedBitWorld two cue false) agent none 1 with
    | some true => 1
    | _ => 0) +
  (match Kernel.stateAt (cuedBitWorld two cue true) agent none 1 with
    | some true => 1
    | _ => 0)

theorem cuedBit_rewardOnly_le_one (two : 2 ≤ iface.actions.word.toNat)
    (cue : Bool → Percept iface) (sameReward : (cue false).reward = (cue true).reward)
    (rival : Kernel.Agent iface) (blind : IsRewardOnly (cuedBitClass two cue) rival) :
    cuedBitScore two cue rival ≤ 1 := by
  obtain ⟨shadow, hDriven, hStates⟩ := blind
  have hActEq : Kernel.actionAt (cuedBitWorld two cue false) shadow none 0 =
      Kernel.actionAt (cuedBitWorld two cue true) shadow none 0 := by
    change Kernel.response shadow (Kernel.perceptAt (cuedBitWorld two cue false) shadow none) 0 =
      Kernel.response shadow (Kernel.perceptAt (cuedBitWorld two cue true) shadow none) 0
    refine hDriven _ _ 0 fun earlier hle => ?_
    cases Nat.le_zero.mp hle
    exact sameReward
  have hS0 : Kernel.stateAt (cuedBitWorld two cue false) rival none 1 =
      some (decide (Kernel.actionAt (cuedBitWorld two cue false) shadow none 0 =
        bitAct two false)) := by
    have hEq := hStates false 1
    exact hEq
  have hS1 : Kernel.stateAt (cuedBitWorld two cue true) rival none 1 =
      some (decide (Kernel.actionAt (cuedBitWorld two cue true) shadow none 0 =
        bitAct two true)) := by
    have hEq := hStates true 1
    exact hEq
  unfold cuedBitScore
  rw [hS0, hS1, ← hActEq]
  have hNe : bitAct two false ≠ bitAct two true := by
    intro same
    have hVal := congrArg Fin.val same
    simp [bitAct] at hVal
  by_cases h0 : Kernel.actionAt (cuedBitWorld two cue false) shadow none 0 = bitAct two false
  · simp [h0, hNe]
  · by_cases h1 : Kernel.actionAt (cuedBitWorld two cue false) shadow none 0 = bitAct two true
    · simp [h1, hNe.symm]
    · simp [h0, h1]

theorem cuedBit_rewardOnly_separated (two : 2 ≤ iface.actions.word.toNat)
    (cue : Bool → Percept iface) (readCue : Percept iface → Bool)
    (reads : ∀ b, readCue (cue b) = b)
    (sameReward : (cue false).reward = (cue true).reward) :
    ∃ learner : Kernel.Agent iface,
      ∀ rival : Kernel.Agent iface,
        IsRewardOnly (cuedBitClass two cue) rival →
          cuedBitScore two cue rival < cuedBitScore two cue learner := by
  refine ⟨zeroMutableTableAgent two readCue, fun rival blind => ?_⟩
  have hRival := cuedBit_rewardOnly_le_one two cue sameReward rival blind
  have hLearner : cuedBitScore two cue (zeroMutableTableAgent two readCue) = 2 := by
    simp [cuedBitScore, Kernel.stateAt, Kernel.loop, Kernel.interact, cuedBitWorld,
      zeroMutableTableAgent, reads]
  omega

def polyBitAct (two : 2 ≤ piface.maxActions.word.toNat) (choice : Bool) : PolyAction piface :=
  if choice then ⟨1, by omega⟩ else ⟨0, by omega⟩

def polyTwoPhaseWorld (quiet hit : PolyPercept piface) (secret : Bool) : PolyWorld piface where
  State := ℕ × Bool
  step state action :=
    if state.1 = 2 ∨ state.1 = 4 then
      (state.1 + 1, decide (action.val = if secret then 1 else 0))
    else
      (state.1 + 1, false)
  percept state := if state.2 then hit else quiet

def polyTwoPhaseClass (quiet hit : PolyPercept piface) : PolyWorldClass piface where
  Index := Bool
  world := polyTwoPhaseWorld quiet hit
  start _ := (0, false)

def polyTwoPhaseScore (quiet hit : PolyPercept piface) (agent : PolyAgent piface) : ℕ :=
  (if (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) agent (0, false) 3).2 then 1 else 0) +
  (if (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) agent (0, false) 5).2 then 1 else 0) +
  (if (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) agent (0, false) 3).2 then 1 else 0) +
  (if (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) agent (0, false) 5).2 then 1 else 0)

def polyTwoBitLearner (two : 2 ≤ piface.maxActions.word.toNat)
    (isHit : PolyPercept piface → Bool) : PolyAgent piface where
  Memory := Bool × Bool
  initial := (false, false)
  act memory percept :=
    let desired := polyBitAct two memory.2
    let chosen :=
      if percept.available.allowed[desired] = true then desired
      else percept.available.firstLegal
    (chosen,
      (!memory.1,
        if memory.1 then (if isHit percept then memory.2 else !memory.2) else memory.2))
  legal memory percept := by
    dsimp only
    split
    · rename_i h
      exact h
    · exact percept.available.firstLegal_allowed

theorem polyTwoPhase_state_step (quiet hit : PolyPercept piface) (secret : Bool)
    (agent : PolyAgent piface) :
    ∀ t, (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) agent (0, false) t).1 = t
  | 0 => rfl
  | t + 1 => by
    have ih := polyTwoPhase_state_step quiet hit secret agent t
    set st := PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) agent (0, false) t
    set act := PolyKernel.actionAt (polyTwoPhaseWorld quiet hit secret) agent (0, false) t
    change (if st.1 = 2 ∨ st.1 = 4 then (st.1 + 1, decide (act.val = if secret then 1 else 0))
      else (st.1 + 1, false)).1 = t + 1
    by_cases hc : st.1 = 2 ∨ st.1 = 4
    · simp only [hc, ↓reduceIte]
      exact congrArg Nat.succ ih
    · simp only [hc, ↓reduceIte]
      exact congrArg Nat.succ ih

theorem polyTwoPhase_step2_eq (quiet hit : PolyPercept piface) (agent : PolyAgent piface) :
    PolyKernel.loop (polyTwoPhaseWorld quiet hit false) agent (0, false) 2 =
      PolyKernel.loop (polyTwoPhaseWorld quiet hit true) agent (0, false) 2 := rfl

theorem polyTwoPhase_state_even (quiet hit : PolyPercept piface) (secret : Bool)
    (agent : PolyAgent piface) :
    PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) agent (0, false) 2 = (2, false) ∧
      PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) agent (0, false) 4 = (4, false) := by
  have h1 := polyTwoPhase_state_step quiet hit secret agent 1
  have h3 := polyTwoPhase_state_step quiet hit secret agent 3
  constructor
  · set st := PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) agent (0, false) 1
    set act := PolyKernel.actionAt (polyTwoPhaseWorld quiet hit secret) agent (0, false) 1
    change (if st.1 = 2 ∨ st.1 = 4 then (st.1 + 1, decide (act.val = if secret then 1 else 0))
      else (st.1 + 1, false)) = (2, false)
    rw [h1]
    simp
  · set st := PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) agent (0, false) 3
    set act := PolyKernel.actionAt (polyTwoPhaseWorld quiet hit secret) agent (0, false) 3
    change (if st.1 = 2 ∨ st.1 = 4 then (st.1 + 1, decide (act.val = if secret then 1 else 0))
      else (st.1 + 1, false)) = (4, false)
    rw [h3]
    simp

theorem polyTwoPhase_freezes_bound (quiet hit : PolyPercept piface) (rival : PolyAgent piface)
    (frozen : PolyFreezesOnClass (polyTwoPhaseClass quiet hit) rival 2) :
    polyTwoPhaseScore quiet hit rival ≤ 2 := by
  obtain ⟨advance, law⟩ := frozen false
  have hEq2 : PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2 =
      PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2 :=
    congrArg Prod.snd (polyTwoPhase_step2_eq quiet hit rival)
  have lawT : ∀ (later : ℕ) (percept : PolyPercept piface),
      (rival.act (Kernel.advanced advance
          (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2) later)
          percept).2 =
        advance (Kernel.advanced advance
          (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2) later) := by
    rw [← hEq2]
    exact law
  have hm4F : PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4 =
      Kernel.advanced advance
        (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2) 2 :=
    (PolyKernel.memoryAt_add (polyTwoPhaseWorld quiet hit false) rival (0, false) 2 2).trans
      (PolyFreezesFrom.memoryAt_eq law _ _ 2)
  have hm4T : PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4 =
      Kernel.advanced advance
        (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2) 2 :=
    ((PolyKernel.memoryAt_add (polyTwoPhaseWorld quiet hit true) rival (0, false) 2 2).trans
      (PolyFreezesFrom.memoryAt_eq lawT _ _ 2)).trans (by rw [← hEq2])
  have hS2F := (polyTwoPhase_state_even quiet hit false rival).1
  have hS4F := (polyTwoPhase_state_even quiet hit false rival).2
  have hS2T := (polyTwoPhase_state_even quiet hit true rival).1
  have hS4T := (polyTwoPhase_state_even quiet hit true rival).2
  have hAct2 : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2 =
      PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2 := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS2F, hS2T, hEq2]
    rfl
  have hAct4 : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4 =
      PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4 := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS4F, hS4T, hm4F, hm4T]
    rfl
  have hWon : ∀ (secret : Bool) (t : ℕ), (t = 2 ∨ t = 4) →
      (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) rival (0, false) (t + 1)).2 =
        decide ((PolyKernel.actionAt (polyTwoPhaseWorld quiet hit secret) rival (0, false) t).val =
          if secret then 1 else 0) := by
    intro secret t ht
    have hs := polyTwoPhase_state_step quiet hit secret rival t
    set st := PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) rival (0, false) t
    set act := PolyKernel.actionAt (polyTwoPhaseWorld quiet hit secret) rival (0, false) t
    change (if st.1 = 2 ∨ st.1 = 4 then (st.1 + 1, decide (act.val = if secret then 1 else 0))
      else (st.1 + 1, false)).2 = _
    rw [hs]
    simp only [ht, ↓reduceIte]
  unfold polyTwoPhaseScore
  rw [hWon false 2 (.inl rfl), hWon false 4 (.inr rfl),
    hWon true 2 (.inl rfl), hWon true 4 (.inr rfl), ← hAct2, ← hAct4]
  have hPair : ∀ n : ℕ,
      (if decide (n = 0) then 1 else 0) + (if decide (n = 1) then 1 else 0) ≤ 1 :=
    fun n => by by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp [h0, h1]
  have p2 := hPair (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2).val
  have p4 := hPair (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4).val
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

theorem poly_twoPhaseSwitch_separated (two : 2 ≤ piface.maxActions.word.toNat)
    (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (hitAll : hit.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∀ rival : PolyAgent piface,
      PolyFreezesOnClass (polyTwoPhaseClass quiet hit) rival 2 →
      polyTwoPhaseScore quiet hit rival <
        polyTwoPhaseScore quiet hit (polyTwoBitLearner two isHit) := by
  intro rival frozen
  have hBound := polyTwoPhase_freezes_bound quiet hit rival frozen
  have hScore : polyTwoPhaseScore quiet hit (polyTwoBitLearner two isHit) = 3 := by
    simp [polyTwoPhaseScore, PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact,
      polyTwoPhaseWorld, polyTwoBitLearner, polyBitAct, quietAll, hitAll, ActionMask.all,
      quietFalse, hitTrue]
  omega

end AcornVerif.Comparators
