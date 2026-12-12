module

public import AcornContractsVerif.Campaign
public import AcornContractsVerif.KernelPersistence
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order

@[expose] public section

namespace AcornVerif.Kernel
open Acorn.Features

variable {interface : Interface} {family : WorldClass interface} {goals : family.Goals}

abbrev WorldClass.copies (family : WorldClass interface) (count : ℕ) : WorldClass interface where
  Index := family.Index × Fin count
  world := fun index => family.world index.1
  start := fun index => family.start index.1

def copiesGoals (goals : family.Goals) (count : ℕ) : (family.copies count).Goals :=
  fun index => goals index.1

theorem covered_copies {count bound : ℕ}
    (covered : Covered (family.copies count) (copiesGoals goals count) bound)
    (actions : ℕ → Act interface) (solved : Finset family.Index)
    (each : ∀ index ∈ solved, (goals index).MetBy (family.start index) actions) :
    solved.card * count ≤ bound := by
  have all := covered actions (solved ×ˢ (Finset.univ : Finset (Fin count)))
    (fun index member => each index.1 (Finset.mem_product.mp member).1)
  rwa [Finset.card_product, Finset.card_univ, Fintype.card_fin] at all

theorem not_concealed_of_blindSolvable {length bound : ℕ} (actions : ℕ → Act interface)
    (solves : ∀ index, (visitGoals goals length index).MetBy (family.start index) actions) :
    IsEmpty (ConcealedClass family goals length bound) :=
  ⟨fun big => absurd big.large
    (Nat.not_lt.mpr (blindSolvable_covered actions solves big.covered big.members))⟩

def Diverse (world : World interface) (start : world.State) (count : ℕ) : Prop :=
  ∃ states : Fin count → world.State, Function.Injective states ∧
    ∀ index, Reachable world start (states index)

def idleWorld (interface : Interface) (shown : Percept interface) : World interface where
  State := ℕ
  step := fun state _ => state
  percept := fun _ => shown

def tallyWorld (interface : Interface) (shown : Percept interface) : World interface where
  State := ℕ
  step := fun state _ => state + 1
  percept := fun _ => shown

theorem idle_reach (shown : Percept interface) (start state : (idleWorld interface shown).State)
    (reach : Reachable (idleWorld interface shown) start state) : state = start := by
  induction reach with
  | here => rfl
  | next _ _ ih => exact ih

theorem idle_not_diverse (shown : Percept interface) :
    ¬ Diverse (idleWorld interface shown) (0 : ℕ) 2 := by
  rintro ⟨states, apart, reached⟩
  have same : states 0 = states 1 :=
    (idle_reach shown _ _ (reached 0)).trans (idle_reach shown _ _ (reached 1)).symm
  exact absurd (apart same) (by decide)

theorem tally_path (shown : Percept interface) (actions : ℕ → Act interface) (time : ℕ) :
    path (tallyWorld interface shown) (0 : ℕ) actions time = time := by
  induction time with
  | zero => rfl
  | succ time ih => exact congrArg Nat.succ ih

theorem tally_diverse (shown : Percept interface) (actions : ℕ → Act interface) (count : ℕ) :
    Diverse (tallyWorld interface shown) (0 : ℕ) count :=
  ⟨fun index => index.val, fun _ _ same => Fin.ext same, fun index => by
    have reach := path_reachable (tallyWorld interface shown) (0 : ℕ) actions index.val
    rwa [tally_path] at reach⟩

def ActionsDistinct (world : World interface) (start : world.State)
    (policy : world.State → Act interface) (count : ℕ) : Prop :=
  ∀ actions : ℕ → Act interface, ∃ times : Fin count → ℕ, ∀ first second, first ≠ second →
    policy (path world start actions (times first)) ≠
      policy (path world start actions (times second))

theorem actionsDistinct_small {world : World interface} {start : world.State}
    {policy : world.State → Act interface} {count : ℕ} (actions : ℕ → Act interface)
    (distinct : ActionsDistinct world start policy count) :
    count ≤ interface.actions.word.toNat := by
  obtain ⟨times, apart⟩ := distinct actions
  have injective : Function.Injective
      (fun index : Fin count => policy (path world start actions (times index))) := by
    intro first second same
    by_contra differ
    exact apart first second differ same
  have card := Fintype.card_le_of_injective _ injective
  rwa [Fintype.card_fin, Fintype.card_fin] at card

def CapacityDependent (decision : ℕ → Prop) (tight loose : ℕ) : Prop :=
  tight ≤ loose ∧ decision tight ∧ ¬ decision loose

theorem not_dependent_of_always {decision : ℕ → Prop} (always : ∀ bits, decision bits)
    (tight loose : ℕ) : ¬ CapacityDependent decision tight loose :=
  fun dependent => dependent.2.2 (always loose)

theorem not_dependent_of_never {decision : ℕ → Prop} {tight : ℕ} (never : ¬ decision tight)
    (loose : ℕ) : ¬ CapacityDependent decision tight loose :=
  fun dependent => never dependent.2.1

structure BeyondCapacity (family : WorldClass interface) (goals : family.Goals)
    (length slots bits margin : ℕ) where
  reference : World interface
  origin : reference.State
  conceals : Conceals family goals reference origin
  cover : ℕ
  covered : Covered family (visitGoals goals length) cover
  members : Finset family.Index
  distinct : DistinctMembers family goals length members
  beyond : 2 ^ (bits + margin) * cover ^ (slots + 1) < members.card ^ (slots + 1)

theorem BeyondCapacity.unsolved {length slots bits margin : ℕ}
    (beyond : BeyondCapacity family goals length slots bits margin) (agent : Agent interface)
    (fits : MemoryWithin agent bits) (cycle : ℕ) :
    ∃ assignment : Fin (slots + 1) → family.Index,
      (∀ slot, assignment slot ∈ beyond.members) ∧
        ¬ ∀ slot, SolvesSlot family goals length slots assignment agent cycle slot := by
  classical
  by_contra none
  have each : ∀ assignment ∈ Fintype.piFinset (fun _ : Fin (slots + 1) => beyond.members),
      ∀ slot, SolvesSlot family goals length slots assignment agent cycle slot := by
    intro assignment member
    by_contra unsolved
    exact none ⟨assignment, Fintype.mem_piFinset.mp member, unsolved⟩
  have count := campaign_count_bits beyond.conceals beyond.covered agent bits fits slots cycle
    _ each
  rw [Fintype.card_piFinset_const] at count
  have wider : 2 ^ bits * beyond.cover ^ (slots + 1) ≤
      2 ^ (bits + margin) * beyond.cover ^ (slots + 1) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_right bits margin))
  exact absurd beyond.beyond (Nat.not_lt.mpr (count.trans wider))

theorem memoryWithin_zero_experienceFree {agent : Agent interface}
    (zero : MemoryWithin agent 0) : ExperienceFree agent := by
  obtain ⟨embed⟩ := zero
  refine ⟨id, fun memory percept => ?_⟩
  apply embed.injective
  have first := (embed (agent.act memory percept).2).isLt
  have second := (embed memory).isLt
  exact Fin.ext (by omega)

theorem BeyondCapacity.solved_bound {length slots bits margin : ℕ}
    (beyond : BeyondCapacity family goals length slots bits margin) (agent : Agent interface)
    (fits : MemoryWithin agent bits) (cycle : ℕ)
    (solved : Finset (Fin (slots + 1) → family.Index))
    (each : ∀ assignment ∈ solved,
      ∀ slot, SolvesSlot family goals length slots assignment agent cycle slot) :
    solved.card ≤ 2 ^ bits * beyond.cover ^ (slots + 1) ∧
      2 ^ margin * solved.card < beyond.members.card ^ (slots + 1) := by
  have count := campaign_count_bits beyond.conceals beyond.covered agent bits fits slots cycle
    solved each
  refine ⟨count, ?_⟩
  calc 2 ^ margin * solved.card
      ≤ 2 ^ margin * (2 ^ bits * beyond.cover ^ (slots + 1)) := Nat.mul_le_mul_left _ count
    _ = 2 ^ (bits + margin) * beyond.cover ^ (slots + 1) := by
        rw [Nat.pow_add 2 bits margin, ← Nat.mul_assoc, Nat.mul_comm (2 ^ margin) (2 ^ bits)]
    _ < beyond.members.card ^ (slots + 1) := beyond.beyond

structure FeasibleBeyondCapacity (family : WorldClass interface) (goals : family.Goals)
    (length slots bits margin : ℕ) extends
    BeyondCapacity family goals length slots bits margin where
  feasible : ∀ index ∈ members, Feasible (visitGoals goals length index) (family.start index)

theorem FeasibleBeyondCapacity.cover_pos {length slots bits margin : ℕ}
    (beyond : FeasibleBeyondCapacity family goals length slots bits margin) :
    1 ≤ beyond.cover := by
  have nonempty : beyond.members.Nonempty := by
    by_contra empty
    have zero : beyond.members.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp empty)
    have bad := beyond.beyond
    rw [zero, Nat.zero_pow (Nat.succ_pos slots)] at bad
    exact Nat.not_lt_zero _ bad
  obtain ⟨index, inside⟩ := nonempty
  obtain ⟨actions, met⟩ := beyond.feasible index inside
  have one := beyond.covered actions {index} (fun member listed => by
    rw [Finset.mem_singleton.mp listed]
    exact met)
  simpa using one

abbrev unfeasibleClass (interface : Interface) (shown : Percept interface) :
    WorldClass interface where
  Index := Unit
  world := fun _ => idleWorld interface shown
  start := fun _ => (0 : ℕ)

def unfeasibleGoals (interface : Interface) (shown : Percept interface) :
    (unfeasibleClass interface shown).Goals :=
  fun _ => ⟨fun _ => False, 1⟩

theorem vacuous_beyondCapacity (shown : Percept interface) (length slots bits margin : ℕ) :
    Nonempty (BeyondCapacity (unfeasibleClass interface shown)
        (unfeasibleGoals interface shown) length slots bits margin) ∧
      IsEmpty (FeasibleBeyondCapacity (unfeasibleClass interface shown)
        (unfeasibleGoals interface shown) length slots bits margin) := by
  refine ⟨⟨{
      reference := idleWorld interface shown
      origin := (0 : ℕ)
      conceals := fun _ _ _ _ => rfl
      cover := 0
      covered := fun actions solved each => by
        have empty : solved = ∅ := Finset.eq_empty_of_forall_notMem (fun index inside => by
          obtain ⟨_, _, _, met⟩ := each index inside
          exact met)
        rw [empty]
        exact Nat.le_refl 0
      members := {()}
      distinct := fun i _ j _ hne => absurd (Subsingleton.elim i j) hne
      beyond := by simp [Nat.zero_pow (Nat.succ_pos slots)] }⟩,
    ⟨fun beyond => by
      have pos := beyond.cover_pos
      have zero : beyond.cover = 0 := by
        by_contra nonzero
        have one : beyond.members.card ≤ 1 := by
          have sub : beyond.members ⊆ {()} :=
            fun x _ => Finset.mem_singleton.mpr (Subsingleton.elim _ _)
          exact (Finset.card_le_card sub).trans (by simp)
        have lhs : 1 ≤ 2 ^ (bits + margin) * beyond.cover ^ (slots + 1) :=
          Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.pos_of_ne_zero nonzero))
        have rhs : beyond.members.card ^ (slots + 1) ≤ 1 := by
          have le := Nat.pow_le_pow_left one (slots + 1)
          simpa using le
        have bad := beyond.beyond
        omega
      omega⟩⟩

structure ResourceGap {Resource Score : Type} [LT Score]
    (le : Resource → Resource → Prop) (within : Resource → Agent interface → Prop)
    (score : Agent interface → Score) (tight loose : Resource) : Prop where
  looser : le tight loose
  monotone : ∀ first second agent, le first second → within first agent → within second agent
  strictlyBetter : ∃ agent : Agent interface, within loose agent ∧
    ∀ bounded : Agent interface, within tight bounded → score bounded < score agent

theorem ResourceGap.noShortcut {Resource Score : Type} [LT Score]
    {le : Resource → Resource → Prop} {within : Resource → Agent interface → Prop}
    {score : Agent interface → Score} {tight loose : Resource}
    (gap : ResourceGap le within score tight loose) :
    ∃ free : Agent interface, ∀ bounded : Agent interface,
      within tight bounded → score bounded < score free := by
  obtain ⟨agent, -, better⟩ := gap.strictlyBetter
  exact ⟨agent, better⟩

theorem ResourceGap.capacityDependent {Score : Type} [LT Score]
    (irrefl : ∀ x : Score, ¬ x < x) {within : ℕ → Agent interface → Prop}
    {score : Agent interface → Score} {tight loose : ℕ}
    (gap : ResourceGap (· ≤ ·) within score tight loose) :
    ∃ target : Score, CapacityDependent
      (fun width => ∀ agent : Agent interface, within width agent → score agent < target)
      tight loose := by
  obtain ⟨agent, fits, better⟩ := gap.strictlyBetter
  exact ⟨score agent, gap.looser, better, fun all => irrefl (score agent) (all agent fits)⟩

theorem not_resourceGap_self {Resource Score : Type} [LT Score]
    (irrefl : ∀ x : Score, ¬ x < x) {le : Resource → Resource → Prop}
    {within : Resource → Agent interface → Prop} {score : Agent interface → Score}
    (bound : Resource) : ¬ ResourceGap le within score bound bound := by
  intro gap
  obtain ⟨agent, fits, better⟩ := gap.strictlyBetter
  exact irrefl (score agent) (better agent fits)

structure BeyondCapacityFamily (interface : Interface) (minBits margin : ℕ) where
  positive : 1 ≤ minBits
  family : ℕ → WorldClass interface
  goals : (bits : ℕ) → (family bits).Goals
  length : ℕ → ℕ
  slots : ℕ → ℕ
  beyond : ∀ bits, minBits ≤ bits →
    FeasibleBeyondCapacity (family bits) (goals bits) (length bits) (slots bits) bits margin

structure ResourceBudget where
  mutableBits : ℕ
  staticBits : ℕ
  workPerStep : ℕ
  deriving DecidableEq

def ResourceBudget.le (tight loose : ResourceBudget) : Prop :=
  tight.mutableBits ≤ loose.mutableBits ∧
    tight.staticBits ≤ loose.staticBits ∧
    tight.workPerStep ≤ loose.workPerStep

theorem ResourceBudget.le_refl (budget : ResourceBudget) : budget.le budget :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem ResourceBudget.le_trans {first second third : ResourceBudget}
    (h₁ : first.le second) (h₂ : second.le third) : first.le third :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

structure ParameterizedClass (interface : Interface) where
  Code : Type
  decode : Code → Agent interface
  codeBits : Code → ℕ
  stepWork : Code → ℕ

def WithinResourceBudget (arch : ParameterizedClass interface)
    (budget : ResourceBudget) (agent : Agent interface) : Prop :=
  MemoryWithin agent budget.mutableBits ∧
    ∃ code : arch.Code, arch.decode code = agent ∧
      arch.codeBits code ≤ budget.staticBits ∧
      arch.stepWork code ≤ budget.workPerStep

theorem WithinResourceBudget.memoryWithin {arch : ParameterizedClass interface}
    {budget : ResourceBudget} {agent : Agent interface}
    (fits : WithinResourceBudget arch budget agent) :
    MemoryWithin agent budget.mutableBits :=
  fits.1

theorem WithinResourceBudget.mono {arch : ParameterizedClass interface}
    {tight loose : ResourceBudget} {agent : Agent interface}
    (order : tight.le loose) (fits : WithinResourceBudget arch tight agent) :
    WithinResourceBudget arch loose agent := by
  obtain ⟨⟨embed⟩, code, rfl, smallCode, smallWork⟩ := fits
  refine ⟨⟨embed.trans
    ⟨Fin.castLE (Nat.pow_le_pow_right (by decide) order.1),
      Fin.castLE_injective _⟩⟩,
    code, rfl, smallCode.trans order.2.1, smallWork.trans order.2.2⟩

theorem FeasibleBeyondCapacity.defeats_arbitrary_static_code {length slots bits margin : ℕ}
    (beyond : FeasibleBeyondCapacity family goals length slots bits margin)
    (arch : ParameterizedClass interface) (staticBits workPerStep : ℕ)
    (agent : Agent interface)
    (fits : WithinResourceBudget arch ⟨bits, staticBits, workPerStep⟩ agent) (cycle : ℕ) :
    ∃ assignment : Fin (slots + 1) → family.Index,
      (∀ slot, assignment slot ∈ beyond.members) ∧
        ¬ ∀ slot, SolvesSlot family goals length slots assignment agent cycle slot :=
  beyond.toBeyondCapacity.unsolved agent fits.memoryWithin cycle

def bitAct (two : 2 ≤ interface.actions.word.toNat) (choice : Bool) : Act interface :=
  if choice then ⟨1, by omega⟩ else ⟨0, by omega⟩

def observablePairScore (cue : Bool → Percept interface) (agent : Agent interface) : ℕ :=
  (if (agent.act agent.initial (cue false)).1.val = 0 then 1 else 0) +
    (if (agent.act agent.initial (cue true)).1.val = 1 then 1 else 0)

theorem observablePairScore_le_two (cue : Bool → Percept interface) (agent : Agent interface) :
    observablePairScore cue agent ≤ 2 := by
  unfold observablePairScore
  split <;> split <;> omega

def zeroMutableTableAgent (two : 2 ≤ interface.actions.word.toNat)
    (readCue : Percept interface → Bool) : Agent interface where
  Memory := Unit
  initial := ()
  act := fun _ percept => (bitAct two (readCue percept), ())

theorem zeroMutableTableAgent_memory (two : 2 ≤ interface.actions.word.toNat)
    (readCue : Percept interface → Bool) :
    MemoryWithin (zeroMutableTableAgent two readCue) 0 :=
  ⟨⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩⟩

theorem zeroMutableTableAgent_reactive (two : 2 ≤ interface.actions.word.toNat)
    (readCue : Percept interface → Bool) :
    Reactive (zeroMutableTableAgent two readCue) :=
  ⟨fun percept => bitAct two (readCue percept), fun _ _ => rfl⟩

theorem zeroMutable_solves_observablePair (two : 2 ≤ interface.actions.word.toNat)
    (cue : Bool → Percept interface) (readCue : Percept interface → Bool)
    (reads : ∀ b, readCue (cue b) = b) :
    observablePairScore cue (zeroMutableTableAgent two readCue) = 2 := by
  unfold observablePairScore zeroMutableTableAgent
  simp [reads, bitAct]

theorem zeroMutable_no_resourceGap_observable (two : 2 ≤ interface.actions.word.toNat)
    (cue : Bool → Percept interface) (readCue : Percept interface → Bool)
    (reads : ∀ b, readCue (cue b) = b) (loose : ℕ) :
    ¬ ResourceGap (· ≤ ·) (fun bits agent => MemoryWithin agent bits)
      (observablePairScore cue) 0 loose := by
  intro gap
  obtain ⟨agent, _, better⟩ := gap.strictlyBetter
  have lt := better (zeroMutableTableAgent two readCue) (zeroMutableTableAgent_memory two readCue)
  rw [zeroMutable_solves_observablePair two cue readCue reads] at lt
  have bound := observablePairScore_le_two cue agent
  omega

def constActionAgent (two : 2 ≤ interface.actions.word.toNat)
    (choice : Bool) : Agent interface where
  Memory := Unit
  initial := ()
  act := fun _ _ => (bitAct two choice, ())

def pairArch (two : 2 ≤ interface.actions.word.toNat)
    (readCue : Percept interface → Bool) : ParameterizedClass interface where
  Code := Option Bool
  decode := fun
    | none => zeroMutableTableAgent two readCue
    | some choice => constActionAgent two choice
  codeBits := fun
    | none => 1
    | some _ => 0
  stepWork := fun _ => 1

theorem staticBudget_resourceGap (two : 2 ≤ interface.actions.word.toNat)
    (cue : Bool → Percept interface) (readCue : Percept interface → Bool)
    (reads : ∀ b, readCue (cue b) = b) :
    ResourceGap ResourceBudget.le (WithinResourceBudget (pairArch two readCue))
      (observablePairScore cue) ⟨0, 0, 1⟩ ⟨0, 1, 1⟩ := by
  refine ⟨⟨Nat.le_refl 0, Nat.zero_le 1, Nat.le_refl 1⟩,
    fun _ _ _ order fits => fits.mono order,
    zeroMutableTableAgent two readCue,
    ⟨zeroMutableTableAgent_memory two readCue, none, rfl, Nat.le_refl 1, Nat.le_refl 1⟩, ?_⟩
  intro bounded ⟨_, code, hEq, hBits, _⟩
  rw [zeroMutable_solves_observablePair two cue readCue reads]
  cases code with
  | none =>
    have bad : 1 ≤ 0 := hBits
    omega
  | some choice =>
    rw [← hEq]
    cases choice <;> simp [observablePairScore, pairArch, constActionAgent, bitAct]

def twoStateObservableWorld (cue : Bool → Percept interface) : World interface where
  State := ℕ
  step := fun state _ => state + 1
  percept := fun state => cue (decide (state = 1))

theorem reactive_zero_bits_actionsDistinct (two : 2 ≤ interface.actions.word.toNat)
    (cue : Bool → Percept interface) (readCue : Percept interface → Bool)
    (reads : ∀ b, readCue (cue b) = b) :
    MemoryWithin (zeroMutableTableAgent two readCue) 0 ∧
      Reactive (zeroMutableTableAgent two readCue) ∧
      ActionsDistinct (twoStateObservableWorld cue) (0 : ℕ)
        (fun state => ((zeroMutableTableAgent two readCue).act ()
          ((twoStateObservableWorld cue).percept state)).1) 2 := by
  refine ⟨zeroMutableTableAgent_memory two readCue, zeroMutableTableAgent_reactive two readCue, ?_⟩
  intro actions
  have pathEq : ∀ t, path (twoStateObservableWorld cue) (0 : ℕ) actions t = t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => exact congrArg Nat.succ ih
  refine ⟨fun idx => idx.val, fun first second differ same => ?_⟩
  rw [pathEq, pathEq] at same
  have vals := congrArg Fin.val same
  simp only [zeroMutableTableAgent, twoStateObservableWorld, reads, bitAct] at vals
  have fLt := first.isLt
  have sLt := second.isLt
  have neVal : first.val ≠ second.val := fun eq => differ (Fin.ext eq)
  rcases (by omega : (first.val = 0 ∧ second.val = 1) ∨ (first.val = 1 ∧ second.val = 0)) with
    ⟨h0, h1⟩ | ⟨h1, h0⟩
  · simp [h0, h1] at vals
  · simp [h1, h0] at vals

structure NeverFinished {Resource Score : Type} [LT Score]
    (family : WorldClass interface)
    (within : Resource → Agent interface → Prop)
    (scoreAfter : ℕ → Agent interface → Score)
    (bound : Resource) (cutoff horizon : ℕ) : Prop where
  beforeHorizon : cutoff < horizon
  continuing : ∃ learner : Agent interface,
    within bound learner ∧
    ∀ rival : Agent interface,
      within bound rival →
      FreezesOnClass family rival cutoff →
      scoreAfter cutoff rival < scoreAfter cutoff learner

theorem NeverFinished.learner_not_freezes {Resource Score : Type} [LT Score]
    (irrefl : ∀ x : Score, ¬ x < x) {family : WorldClass interface}
    {within : Resource → Agent interface → Prop} {scoreAfter : ℕ → Agent interface → Score}
    {bound : Resource} {cutoff horizon : ℕ}
    (never : NeverFinished family within scoreAfter bound cutoff horizon) :
    ∃ learner : Agent interface,
      within bound learner ∧
        ¬ FreezesOnClass family learner cutoff ∧
        ¬ ExperienceFree learner := by
  obtain ⟨learner, fits, beats⟩ := never.continuing
  exact ⟨learner, fits, fun frozen => irrefl _ (beats learner fits frozen),
    fun free => irrefl _ (beats learner fits (free.freezesOnClass family cutoff))⟩

theorem not_neverFinished_of_cutoff_ge {Resource Score : Type} [LT Score]
    {family : WorldClass interface} {within : Resource → Agent interface → Prop}
    {scoreAfter : ℕ → Agent interface → Score} {bound : Resource} {cutoff horizon : ℕ}
    (late : horizon ≤ cutoff) :
    ¬ NeverFinished family within scoreAfter bound cutoff horizon :=
  fun never => Nat.not_lt.mpr late never.beforeHorizon

theorem not_neverFinished_of_zero_bits {Score : Type} [LT Score]
    (irrefl : ∀ x : Score, ¬ x < x) (family : WorldClass interface)
    (scoreAfter : ℕ → Agent interface → Score) (cutoff horizon : ℕ) :
    ¬ NeverFinished family (fun bits agent => MemoryWithin agent bits)
      scoreAfter 0 cutoff horizon := by
  intro never
  obtain ⟨learner, fits, _, notFree⟩ := never.learner_not_freezes irrefl
  exact notFree (memoryWithin_zero_experienceFree fits)

abbrev twoPhaseSwitchWorld (quiet hit : Percept interface) (secret : Bool) : World interface where
  State := ℕ × Bool
  step := fun state action =>
    if state.1 = 2 ∨ state.1 = 4 then
      (state.1 + 1, decide (action.val = if secret then 1 else 0))
    else
      (state.1 + 1, false)
  percept := fun state => if state.2 then hit else quiet

abbrev twoPhaseSwitchClass (quiet hit : Percept interface) : WorldClass interface where
  Index := Bool
  world := twoPhaseSwitchWorld quiet hit
  start := fun _ => (0, false)

def twoPhaseSwitchScore (quiet hit : Percept interface) (_cutoff : ℕ)
    (agent : Agent interface) : ℕ :=
  (if (stateAt (twoPhaseSwitchWorld quiet hit false) agent (0, false) 3).2 then 1 else 0) +
    (if (stateAt (twoPhaseSwitchWorld quiet hit false) agent (0, false) 5).2 then 1 else 0) +
    (if (stateAt (twoPhaseSwitchWorld quiet hit true) agent (0, false) 3).2 then 1 else 0) +
    (if (stateAt (twoPhaseSwitchWorld quiet hit true) agent (0, false) 5).2 then 1 else 0)

def twoBitSwitchLearner (two : 2 ≤ interface.actions.word.toNat)
    (isHit : Percept interface → Bool) : Agent interface where
  Memory := Bool × Bool
  initial := (false, false)
  act := fun memory percept =>
    (bitAct two memory.2,
      (!memory.1, if memory.1 then (if isHit percept then memory.2 else !memory.2) else memory.2))

theorem twoBitSwitchLearner_memory (two : 2 ≤ interface.actions.word.toNat)
    (isHit : Percept interface → Bool) :
    MemoryWithin (twoBitSwitchLearner two isHit) 2 :=
  ⟨⟨fun pair => ⟨(if pair.1 then 2 else 0) + (if pair.2 then 1 else 0), by
      cases pair.1 <;> cases pair.2 <;> decide⟩,
    by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩ same
      have vals := congrArg Fin.val same
      cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> first | rfl | simp at vals⟩⟩

theorem twoPhaseSwitchWorld_step (quiet hit : Percept interface) (secret : Bool)
    (state : ℕ × Bool) (action : Act interface) :
    (twoPhaseSwitchWorld quiet hit secret).step state action =
      if state.1 = 2 ∨ state.1 = 4 then
        (state.1 + 1, decide (action.val = if secret then 1 else 0))
      else (state.1 + 1, false) := rfl

theorem twoPhaseSwitch_step2_eq (quiet hit : Percept interface) (agent : Agent interface) :
    loop (twoPhaseSwitchWorld quiet hit false) agent (0, false) 2 =
      loop (twoPhaseSwitchWorld quiet hit true) agent (0, false) 2 := rfl

theorem twoPhaseSwitch_state_step (quiet hit : Percept interface) (secret : Bool)
    (agent : Agent interface) :
    ∀ t, (stateAt (twoPhaseSwitchWorld quiet hit secret) agent (0, false) t).1 = t
  | 0 => rfl
  | t + 1 => by
    have ih := twoPhaseSwitch_state_step quiet hit secret agent t
    change ((twoPhaseSwitchWorld quiet hit secret).step
      (stateAt (twoPhaseSwitchWorld quiet hit secret) agent (0, false) t)
      (actionAt (twoPhaseSwitchWorld quiet hit secret) agent (0, false) t)).1 = t + 1
    rw [twoPhaseSwitchWorld_step]
    split <;> exact congrArg Nat.succ ih

theorem twoPhaseSwitch_state_even (quiet hit : Percept interface) (secret : Bool)
    (agent : Agent interface) :
    stateAt (twoPhaseSwitchWorld quiet hit secret) agent (0, false) 2 = (2, false) ∧
      stateAt (twoPhaseSwitchWorld quiet hit secret) agent (0, false) 4 = (4, false) := by
  have h1 := twoPhaseSwitch_state_step quiet hit secret agent 1
  have h3 := twoPhaseSwitch_state_step quiet hit secret agent 3
  constructor
  · change (twoPhaseSwitchWorld quiet hit secret).step
      (stateAt (twoPhaseSwitchWorld quiet hit secret) agent (0, false) 1)
      (actionAt (twoPhaseSwitchWorld quiet hit secret) agent (0, false) 1) = (2, false)
    rw [twoPhaseSwitchWorld_step, h1]
    simp
  · change (twoPhaseSwitchWorld quiet hit secret).step
      (stateAt (twoPhaseSwitchWorld quiet hit secret) agent (0, false) 3)
      (actionAt (twoPhaseSwitchWorld quiet hit secret) agent (0, false) 3) = (4, false)
    rw [twoPhaseSwitchWorld_step, h3]
    simp

theorem twoPhaseSwitch_freezes_bound (quiet hit : Percept interface) (rival : Agent interface)
    (frozen : FreezesOnClass (twoPhaseSwitchClass quiet hit) rival 2) :
    twoPhaseSwitchScore quiet hit 2 rival ≤ 2 := by
  obtain ⟨advance, law⟩ := frozen false
  have hEq2 : memoryAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 2 =
      memoryAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 2 :=
    congrArg Prod.snd (twoPhaseSwitch_step2_eq quiet hit rival)
  have lawT : ∀ (later : ℕ) (percept : Percept interface),
      (rival.act (advanced advance
          (memoryAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 2) later) percept).2 =
        advance (advanced advance
          (memoryAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 2) later) := by
    rw [← hEq2]
    exact law
  have hm4F : memoryAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 4 =
      advanced advance (memoryAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 2) 2 :=
    (memoryAt_add (twoPhaseSwitchWorld quiet hit false) rival (0, false) 2 2).trans
      (FreezesFrom.memoryAt_eq law _ _ 2)
  have hm4T : memoryAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 4 =
      advanced advance (memoryAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 2) 2 :=
    ((memoryAt_add (twoPhaseSwitchWorld quiet hit true) rival (0, false) 2 2).trans
      (FreezesFrom.memoryAt_eq lawT _ _ 2)).trans (by rw [← hEq2])
  have hS2F := (twoPhaseSwitch_state_even quiet hit false rival).1
  have hS4F := (twoPhaseSwitch_state_even quiet hit false rival).2
  have hS2T := (twoPhaseSwitch_state_even quiet hit true rival).1
  have hS4T := (twoPhaseSwitch_state_even quiet hit true rival).2
  have hAct2 : actionAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 2 =
      actionAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 2 := by
    unfold actionAt perceptAt
    rw [hS2F, hS2T, hEq2]
  have hAct4 : actionAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 4 =
      actionAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 4 := by
    unfold actionAt perceptAt
    rw [hS4F, hS4T, hm4F, hm4T]
  have hWon : ∀ (secret : Bool) (t : ℕ), (t = 2 ∨ t = 4) →
      (stateAt (twoPhaseSwitchWorld quiet hit secret) rival (0, false) (t + 1)).2 =
        decide ((actionAt (twoPhaseSwitchWorld quiet hit secret) rival (0, false) t).val =
          if secret then 1 else 0) := by
    intro secret t ht
    have hs := twoPhaseSwitch_state_step quiet hit secret rival t
    change ((twoPhaseSwitchWorld quiet hit secret).step
      (stateAt (twoPhaseSwitchWorld quiet hit secret) rival (0, false) t)
      (actionAt (twoPhaseSwitchWorld quiet hit secret) rival (0, false) t)).2 = _
    rw [twoPhaseSwitchWorld_step, hs]
    simp [ht]
  unfold twoPhaseSwitchScore
  rw [hWon false 2 (.inl rfl), hWon false 4 (.inr rfl),
    hWon true 2 (.inl rfl), hWon true 4 (.inr rfl), ← hAct2, ← hAct4]
  have hPair : ∀ n : ℕ, (if decide (n = 0) then 1 else 0) + (if decide (n = 1) then 1 else 0) ≤ 1 :=
    fun n => by by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp [h0, h1]
  have p2 := hPair (actionAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 2).val
  have p4 := hPair (actionAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 4).val
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

theorem twoPhaseSwitch_neverFinished (two : 2 ≤ interface.actions.word.toNat)
    (quiet hit : Percept interface) (isHit : Percept interface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    NeverFinished (twoPhaseSwitchClass quiet hit)
      (fun bits agent => MemoryWithin agent bits) (twoPhaseSwitchScore quiet hit) 2 2 6 := by
  refine ⟨by decide, twoBitSwitchLearner two isHit, twoBitSwitchLearner_memory two isHit, ?_⟩
  intro rival _ frozen
  have hBound := twoPhaseSwitch_freezes_bound quiet hit rival frozen
  have hScore : twoPhaseSwitchScore quiet hit 2 (twoBitSwitchLearner two isHit) = 3 := by
    simp [twoPhaseSwitchScore, stateAt, loop, interact, twoPhaseSwitchWorld,
      twoBitSwitchLearner, bitAct, quietFalse, hitTrue]
  omega

def VanishingShare (cover total : ℕ → ℕ) : Prop :=
  ∀ denom : ℕ, ∃ threshold : ℕ, ∀ n, threshold ≤ n → 0 < total n ∧ denom * cover n ≤ total n

theorem vanishingShare_iff_rat {cover total : ℕ → ℕ} :
    VanishingShare cover total ↔
      ∀ ε : ℚ, 0 < ε → ∃ threshold : ℕ, ∀ n, threshold ≤ n →
        0 < total n ∧ (cover n : ℚ) / (total n : ℚ) < ε := by
  constructor
  · intro vanish ε hPos
    obtain ⟨threshold, hBound⟩ := vanish (ε.den + 1)
    refine ⟨threshold, fun n hn => ?_⟩
    obtain ⟨hTotPos, hMul⟩ := hBound n hn
    refine ⟨hTotPos, ?_⟩
    have hTotQ : (0 : ℚ) < (total n : ℚ) := Nat.cast_pos.mpr hTotPos
    rw [div_lt_iff₀ hTotQ]
    have hNumPos : (1 : ℤ) ≤ ε.num := by
      have hGt : (0 : ℤ) < ε.num := Rat.num_pos.mpr hPos
      omega
    have hDenPos : (0 : ℚ) < (ε.den : ℚ) := Nat.cast_pos.mpr ε.den_pos
    have hEpsGe : (1 : ℚ) / (ε.den : ℚ) ≤ ε := by
      have hOneLe : (1 : ℚ) ≤ (ε.num : ℚ) := by
        simpa using (Int.cast_le (R := ℚ)).mpr hNumPos
      calc
        (1 : ℚ) / (ε.den : ℚ) ≤ (ε.num : ℚ) / (ε.den : ℚ) :=
          div_le_div_of_nonneg_right hOneLe (le_of_lt hDenPos)
        _ = ε := Rat.num_div_den ε
    by_cases hCov : cover n = 0
    · rw [hCov]
      simpa using mul_pos hPos hTotQ
    · have hCovPos : 0 < cover n := Nat.pos_of_ne_zero hCov
      have hStrict : ε.den * cover n < total n := by
        have hStep : ε.den * cover n + cover n ≤ total n := by
          simpa [Nat.add_mul, Nat.one_mul] using hMul
        omega
      have hStrictQ : (ε.den : ℚ) * (cover n : ℚ) < (total n : ℚ) := by
        exact_mod_cast hStrict
      have hDiv : (cover n : ℚ) < (1 : ℚ) / (ε.den : ℚ) * (total n : ℚ) := by
        rw [one_div, inv_mul_eq_div, lt_div_iff₀ hDenPos]
        simpa [mul_comm] using hStrictQ
      exact lt_of_lt_of_le hDiv (mul_le_mul_of_nonneg_right hEpsGe (le_of_lt hTotQ))
  · intro hRat denom
    by_cases hZero : denom = 0
    · subst hZero
      obtain ⟨threshold, hSmall⟩ := hRat 1 (by decide)
      exact ⟨threshold, fun n hn => ⟨(hSmall n hn).1, by rw [Nat.zero_mul]; exact Nat.zero_le _⟩⟩
    · have hDenPos : 0 < denom := Nat.pos_of_ne_zero hZero
      have hDenQ : (0 : ℚ) < (denom : ℚ) := Nat.cast_pos.mpr hDenPos
      obtain ⟨threshold, hSmall⟩ := hRat (1 / (denom : ℚ)) (one_div_pos.mpr hDenQ)
      refine ⟨threshold, fun n hn => ?_⟩
      obtain ⟨hTotPos, hLt⟩ := hSmall n hn
      refine ⟨hTotPos, ?_⟩
      have hTotQ : (0 : ℚ) < (total n : ℚ) := Nat.cast_pos.mpr hTotPos
      rw [div_lt_div_iff₀ hTotQ hDenQ, one_mul] at hLt
      have hNat : cover n * denom < total n := by exact_mod_cast hLt
      rw [Nat.mul_comm]
      exact Nat.le_of_lt hNat

def campaignClass (family : WorldClass interface) (length slots : ℕ) : WorldClass interface where
  Index := Fin (slots + 1) → family.Index
  world := fun assignment => campaign family length slots assignment
  start := fun assignment => campaignStart family length slots assignment

def worldStreamSum (world : World interface) (start : world.State)
    (pay : Percept interface → ℚ) (agent : Agent interface) (fromStep toStep : ℕ) : ℚ :=
  ((List.range (toStep - fromStep)).map fun offset =>
    pay (perceptAt world agent start (fromStep + offset))).sum

def classStreamSum (family : WorldClass interface) (counted : List family.Index)
    (pay : Percept interface → ℚ) (agent : Agent interface) (fromStep toStep : ℕ) : ℚ :=
  (counted.map fun index =>
    worldStreamSum (family.world index) (family.start index) pay agent fromStep toStep).sum

theorem worldStreamSum_eq_of_const_percept (world : World interface) (start : world.State)
    (pay : Percept interface → ℚ) (shown : Percept interface)
    (const : ∀ state, world.percept state = shown)
    (first second : Agent interface) (fromStep toStep : ℕ) :
    worldStreamSum world start pay first fromStep toStep =
      worldStreamSum world start pay second fromStep toStep := by
  unfold worldStreamSum perceptAt
  congr 1
  apply List.map_congr_left
  intro offset _
  rw [const, const]

structure StationaryBigCampaign (interface : Interface) (arch : ParameterizedClass interface)
    (budget looseBudget : ResourceBudget) (denom length slots margin cutoff horizon : ℕ) where
  family : WorldClass interface
  goals : family.Goals
  cover : ℕ
  pay : Percept interface → ℚ
  assignments : List (Fin (slots + 1) → family.Index)
  assignmentsDistinct : assignments.Nodup
  concealed : SmallShareConcealedClass family goals length cover denom
  beyond : FeasibleBeyondCapacity family goals length slots budget.mutableBits margin
  gap : ResourceGap ResourceBudget.le (WithinResourceBudget arch)
    (fun agent =>
      classStreamSum (campaignClass family length slots) assignments pay agent 0 horizon)
    budget looseBudget
  neverFinished : NeverFinished (campaignClass family length slots) (WithinResourceBudget arch)
    (fun startStep agent =>
      classStreamSum (campaignClass family length slots) assignments pay agent startStep horizon)
    budget cutoff horizon

theorem StationaryBigCampaign.not_const_percept {arch : ParameterizedClass interface}
    {budget looseBudget : ResourceBudget} {denom length slots margin cutoff horizon : ℕ}
    (c : StationaryBigCampaign interface arch budget looseBudget
      denom length slots margin cutoff horizon)
    (shown : Percept interface)
    (const : ∀ index state, (c.family.world index).percept state = shown) : False := by
  obtain ⟨loose, _, beats⟩ := c.gap.strictlyBetter
  have hSame : ∀ first second : Agent interface,
      classStreamSum (campaignClass c.family length slots) c.assignments c.pay first 0 horizon =
        classStreamSum (campaignClass c.family length slots) c.assignments c.pay second 0 horizon :=
    by
    intro first second
    unfold classStreamSum
    congr 1
    apply List.map_congr_left
    intro assignment _
    exact worldStreamSum_eq_of_const_percept (campaign c.family length slots assignment)
      (campaignStart c.family length slots assignment) c.pay shown
      (fun state => const (assignment state.1) state.2.1) first second 0 horizon
  obtain ⟨_, learner, hWithin, _⟩ := c.neverFinished
  have hLt := beats learner hWithin
  rw [hSame learner loose] at hLt
  exact lt_irrefl _ hLt

structure BigScalingFamily (interface : Interface) (arch : ParameterizedClass interface)
    (minBudget : ResourceBudget) (denom margin : ℕ) where
  positive : 1 ≤ minBudget.mutableBits
  looseBudget : ResourceBudget → ResourceBudget
  length : ResourceBudget → ℕ
  slots : ResourceBudget → ℕ
  cutoff : ResourceBudget → ℕ
  horizon : ResourceBudget → ℕ
  campaignAt : (budget : ResourceBudget) → minBudget.le budget →
    StationaryBigCampaign interface arch budget (looseBudget budget) denom
      (length budget) (slots budget) margin (cutoff budget) (horizon budget)
  vanishing : ∀ q : ℕ, ∃ threshold : ℕ, ∀ (budget : ResourceBudget) (h : minBudget.le budget),
    threshold ≤ budget.mutableBits →
      0 < (campaignAt budget h).concealed.members.card ∧
      q * (campaignAt budget h).cover ≤ (campaignAt budget h).concealed.members.card

theorem BigScalingFamily.vanishingShare_along {arch : ParameterizedClass interface}
    {minBudget : ResourceBudget} {denom margin : ℕ}
    (fam : BigScalingFamily interface arch minBudget denom margin)
    (seq : ℕ → ResourceBudget) (admitted : ∀ n, minBudget.le (seq n))
    (grows : ∀ k, ∃ start, ∀ n, start ≤ n → k ≤ (seq n).mutableBits) :
    VanishingShare
      (fun n => (fam.campaignAt (seq n) (admitted n)).cover)
      (fun n => (fam.campaignAt (seq n) (admitted n)).concealed.members.card) := by
  intro q
  obtain ⟨threshold, hBound⟩ := fam.vanishing q
  obtain ⟨start, hGrow⟩ := grows threshold
  exact ⟨start, fun n hn => hBound (seq n) (admitted n) (hGrow n hn)⟩

def codeDoors_beyondCapacityFamily (two : 2 ≤ interface.actions.word.toNat)
    (shown : Percept interface) : BeyondCapacityFamily interface 1 1 where
  positive := Nat.le_refl 1
  family := fun bits => codeDoors interface shown (bits + 4)
  goals := fun bits => codeDoorsGoals shown (bits + 4)
  length := fun bits => bits + 4
  slots := fun bits => bits + 1
  beyond := fun bits _ =>
    { reference := codeWorld interface shown
      origin := (0, 0)
      conceals := fun _ _ _ _ => rfl
      cover := 1
      covered := codeDoors_covered shown (bits + 4)
      members := Finset.univ
      distinct := codeDoors_distinct two shown (by omega)
      beyond := by
        rw [Finset.card_univ, Fintype.card_fin, Nat.one_pow, Nat.mul_one, ← Nat.pow_mul]
        have hExp : bits + 1 < (bits + 4) * (bits + 2) := by
          have h1 : 1 * (bits + 2) ≤ (bits + 4) * (bits + 2) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        exact Nat.pow_lt_pow_right (by decide) hExp
      feasible := fun code _ => codeDoors_feasible two shown (by omega) code }

theorem codeDoors_scaling_smallShare_and_vanishing (two : 2 ≤ interface.actions.word.toNat)
    (shown : Percept interface) :
    (∀ bits, Nonempty (ConcealedClass10 (codeDoors interface shown (bits + 4))
      (codeDoorsGoals shown (bits + 4)) (bits + 4) 1)) ∧
    VanishingShare (fun _ => 1) (fun bits => 2 ^ (bits + 4)) := by
  constructor
  · intro bits
    have h16 : 16 ≤ 2 ^ (bits + 4) := by
      have hPow : 2 ^ 4 ≤ 2 ^ (bits + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      exact le_trans (by decide) hPow
    exact ⟨codeDoors_smallShareConcealed two shown (bits + 4) defaultShareDenom
      (by omega) (by decide) (by unfold defaultShareDenom; omega)⟩
  · intro denom
    refine ⟨denom, fun n hn => ⟨Nat.pow_pos (by decide), ?_⟩⟩
    dsimp only
    rw [Nat.mul_one]
    have hLt : n < 2 ^ n := Nat.lt_two_pow_self
    have hGrow : 2 ^ n ≤ 2 ^ (n + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

end AcornVerif.Kernel
