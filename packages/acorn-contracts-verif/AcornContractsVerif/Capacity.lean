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

theorem MemoryWithin.mono {agent : Agent interface} {tight loose : ℕ}
    (order : tight ≤ loose) (fits : MemoryWithin agent tight) :
    MemoryWithin agent loose := by
  obtain ⟨embed⟩ := fits
  exact ⟨embed.trans
    ⟨Fin.castLE (Nat.pow_le_pow_right (by decide) order), Fin.castLE_injective _⟩⟩

theorem constActionAgent_memoryWithin (two : 2 ≤ interface.actions.word.toNat)
    (choice : Bool) (bits : ℕ) :
    MemoryWithin (constActionAgent two choice) bits :=
  ⟨⟨fun _ => ⟨0, Nat.pow_pos (by decide)⟩, fun _ _ _ => rfl⟩⟩

theorem constActionAgent_experienceFree (two : 2 ≤ interface.actions.word.toNat)
    (choice : Bool) :
    ExperienceFree (constActionAgent two choice) :=
  ⟨id, fun _ _ => rfl⟩

theorem worldStreamSum_eq_of_const_pay (world : World interface) (start : world.State)
    (pay : Percept interface → ℚ) (value : ℚ) (constPay : ∀ percept, pay percept = value)
    (first second : Agent interface) (fromStep toStep : ℕ) :
    worldStreamSum world start pay first fromStep toStep =
      worldStreamSum world start pay second fromStep toStep := by
  unfold worldStreamSum
  congr 1
  apply List.map_congr_left
  intro offset _
  rw [constPay, constPay]

theorem classStreamSum_campaign_singleton (family : WorldClass interface) (length slots : ℕ)
    (assignment : Fin (slots + 1) → family.Index)
    (pay : Percept interface → ℚ) (agent : Agent interface) (fromStep toStep : ℕ) :
    classStreamSum (campaignClass family length slots) [assignment] pay agent fromStep toStep =
      worldStreamSum (campaign family length slots assignment)
        (campaignStart family length slots assignment) pay agent fromStep toStep := by
  unfold classStreamSum
  exact (congrArg List.sum List.map_singleton).trans List.sum_singleton

theorem experienceFree_simulated {bits horizon : ℕ} (hPos : 0 < horizon)
    (hFit : horizon ≤ 2 ^ bits) (free : Agent interface) (hFree : ExperienceFree free) :
    ∃ sim : Agent interface, MemoryWithin sim bits ∧ ExperienceFree sim ∧
      ∀ (world : World interface) (start : world.State) (t : ℕ), t ≤ horizon →
        stateAt world sim start t = stateAt world free start t := by
  obtain ⟨advance, law⟩ := hFree
  let next : Fin horizon → Fin horizon := fun k => ⟨min (k.val + 1) (horizon - 1), by omega⟩
  let sim : Agent interface :=
    { Memory := Fin horizon
      initial := ⟨0, hPos⟩
      act := fun k p => ((free.act (advanced advance free.initial k.val) p).1, next k) }
  have hLoop : ∀ (world : World interface) (start : world.State) (t : ℕ),
      (t ≤ horizon → (loop world sim start t).1 = (loop world free start t).1) ∧
      (t < horizon → (loop world sim start t).2.val = t) ∧
      (loop world free start t).2 = advanced advance free.initial t := by
    intro world start t
    induction t with
    | zero => exact ⟨fun _ => rfl, fun _ => rfl, rfl⟩
    | succ t ih =>
      obtain ⟨hS, hM, hF⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · intro hLe
        have hLt : t < horizon := Nat.lt_of_succ_le hLe
        have hSt := hS (Nat.le_of_lt hLt)
        have hMt := hM hLt
        change world.step (loop world sim start t).1
            (free.act (advanced advance free.initial (loop world sim start t).2.val)
              (world.percept (loop world sim start t).1)).1 =
          world.step (loop world free start t).1
            (free.act (loop world free start t).2 (world.percept (loop world free start t).1)).1
        rw [hSt, hMt, hF]
      · intro hLt
        have hMt := hM (Nat.lt_of_succ_lt hLt)
        change min ((loop world sim start t).2.val + 1) (horizon - 1) = t + 1
        rw [hMt]
        omega
      · change (free.act (loop world free start t).2
            (world.percept (loop world free start t).1)).2 =
          advance (advanced advance free.initial t)
        rw [hF]
        exact law _ _
  refine ⟨sim, ⟨⟨Fin.castLE hFit, Fin.castLE_injective hFit⟩⟩, ⟨next, fun _ _ => rfl⟩, ?_⟩
  intro world start t hLe
  exact (hLoop world start t).1 hLe

theorem experienceFree_simulated_classStreamSum {bits horizon : ℕ} (hPos : 0 < horizon)
    (hFit : horizon ≤ 2 ^ bits) (family : WorldClass interface) (members : List family.Index)
    (pay : Percept interface → ℚ) (free : Agent interface) (hFree : ExperienceFree free) :
    ∃ sim : Agent interface, MemoryWithin sim bits ∧ ExperienceFree sim ∧
      ∀ fromStep toStep : ℕ, toStep ≤ horizon →
        classStreamSum family members pay sim fromStep toStep =
          classStreamSum family members pay free fromStep toStep := by
  obtain ⟨sim, hMem, hSimFree, hState⟩ := experienceFree_simulated hPos hFit free hFree
  refine ⟨sim, hMem, hSimFree, fun fromStep toStep hTo => ?_⟩
  unfold classStreamSum
  exact congrArg List.sum (List.map_congr_left fun member _ => by
    unfold worldStreamSum perceptAt
    exact congrArg List.sum (List.map_congr_left fun offset hOff => by
      have hLt : offset < toStep - fromStep := List.mem_range.mp hOff
      exact congrArg (fun st => pay ((family.world member).percept st))
        (hState (family.world member) (family.start member) (fromStep + offset) (by omega))))

structure OpenStationaryBigCampaign (interface : Interface)
    (bits looseBits denom length slots margin cutoff horizon : ℕ) where
  family : WorldClass interface
  goals : family.Goals
  cover : ℕ
  pay : Percept interface → ℚ
  assignments : List (Fin (slots + 1) → family.Index)
  assignmentsDistinct : assignments.Nodup
  cutoffPos : 0 < cutoff
  postCutoffCausalRoom : cutoff + 2 < horizon
  twoCycles : 2 * (slots + 1) * (length + 1) ≤ horizon
  horizonFitsBits : horizon ≤ 2 ^ bits
  concealed : SmallShareConcealedClass family goals length cover denom
  beyond : FeasibleBeyondCapacity family goals length slots bits margin
  beyondCoverEq : beyond.cover = cover
  beyondMembersEq : beyond.members = concealed.members
  assignmentsInMembers : ∀ assignment ∈ assignments, ∀ slot, assignment slot ∈ concealed.members
  assignmentsComplete : ∀ assignment : Fin (slots + 1) → family.Index,
    (∀ slot, assignment slot ∈ concealed.members) → assignment ∈ assignments
  payLow : ℚ
  payHigh : ℚ
  payGap : payLow < payHigh
  payAligned : ∀ index ∈ concealed.members, ∀ state,
    Reachable (family.world index) (family.start index) state →
      ((goals index).satisfied state → pay ((family.world index).percept state) = payHigh) ∧
      (¬ (goals index).satisfied state → pay ((family.world index).percept state) = payLow)
  gap : ResourceGap (· ≤ ·) (fun width agent => MemoryWithin agent width)
    (fun agent =>
      classStreamSum (campaignClass family length slots) assignments pay agent 0 horizon)
    bits looseBits
  neverFinished : NeverFinished (campaignClass family length slots)
    (fun width agent => MemoryWithin agent width)
    (fun startStep agent =>
      classStreamSum (campaignClass family length slots) assignments pay agent startStep horizon)
    bits cutoff horizon
  frozenBeatsExperienceFree : ∃ frozen : Agent interface,
    MemoryWithin frozen bits ∧
    FreezesOnClass (campaignClass family length slots) frozen cutoff ∧
    ∀ rival : Agent interface, ExperienceFree rival →
      classStreamSum (campaignClass family length slots) assignments pay rival cutoff horizon <
        classStreamSum (campaignClass family length slots) assignments pay frozen cutoff horizon

theorem OpenStationaryBigCampaign.bits_pos
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon) : 1 ≤ bits := by
  by_contra hZero
  have hEq : bits = 0 := by omega
  subst hEq
  exact not_neverFinished_of_zero_bits lt_irrefl _ _ cutoff horizon c.neverFinished

theorem OpenStationaryBigCampaign.bits_lt_looseBits
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon) : bits < looseBits := by
  apply Nat.lt_of_le_of_ne c.gap.looser
  intro hEq
  subst hEq
  exact not_resourceGap_self lt_irrefl bits c.gap

theorem OpenStationaryBigCampaign.assignments_nonempty
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon) : c.assignments ≠ [] := by
  intro hEmpty
  obtain ⟨loose, _, beats⟩ := c.gap.strictlyBetter
  obtain ⟨_, learner, hWithin, _⟩ := c.neverFinished
  have hLt := beats learner hWithin
  simp only [classStreamSum, hEmpty] at hLt
  exact lt_irrefl _ hLt

theorem OpenStationaryBigCampaign.assignments_length_eq
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon) :
    c.assignments.length = c.concealed.members.card ^ (slots + 1) := by
  classical
  have hToFinset : c.assignments.toFinset =
      Fintype.piFinset (fun _ : Fin (slots + 1) => c.concealed.members) := by
    ext assignment
    rw [List.mem_toFinset, Fintype.mem_piFinset]
    exact ⟨c.assignmentsInMembers assignment, c.assignmentsComplete assignment⟩
  calc c.assignments.length
      = c.assignments.toFinset.card := (List.toFinset_card_of_nodup c.assignmentsDistinct).symm
    _ = (Fintype.piFinset (fun _ : Fin (slots + 1) => c.concealed.members)).card := by
        rw [hToFinset]
    _ = ∏ _ : Fin (slots + 1), c.concealed.members.card := Fintype.card_piFinset _
    _ = c.concealed.members.card ^ (slots + 1) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem OpenStationaryBigCampaign.beyond_lt_assignments_length
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon) :
    2 ^ (bits + margin) * c.cover ^ (slots + 1) < c.assignments.length := by
  have h := c.beyond.beyond
  rw [c.beyondCoverEq, c.beyondMembersEq] at h
  rwa [c.assignments_length_eq]

theorem OpenStationaryBigCampaign.pay_goal_gt_nonGoal
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon)
    {index : c.family.Index} (hMem : index ∈ c.concealed.members)
    {sGoal sMiss : (c.family.world index).State}
    (hReachGoal : Reachable (c.family.world index) (c.family.start index) sGoal)
    (hReachMiss : Reachable (c.family.world index) (c.family.start index) sMiss)
    (hSat : (c.goals index).satisfied sGoal) (hNot : ¬ (c.goals index).satisfied sMiss) :
    c.pay ((c.family.world index).percept sMiss) <
      c.pay ((c.family.world index).percept sGoal) := by
  rw [(c.payAligned index hMem sMiss hReachMiss).2 hNot,
    (c.payAligned index hMem sGoal hReachGoal).1 hSat]
  exact c.payGap

theorem OpenStationaryBigCampaign.length_pos
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon) : 1 ≤ length := by
  obtain ⟨index, _⟩ := Finset.card_pos.mp c.concealed.smallShare.2.1
  obtain ⟨_, time, hPos, hLe, _⟩ := c.concealed.feasible index
  exact Nat.le_trans hPos hLe

theorem OpenStationaryBigCampaign.horizon_pos
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon) : 0 < horizon := by
  have hPos : 0 < 2 * (slots + 1) * (length + 1) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos slots)) (Nat.succ_pos length)
  exact Nat.lt_of_lt_of_le hPos c.twoCycles

theorem OpenStationaryBigCampaign.gap_beats_experienceFree
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon) :
    ∃ loose : Agent interface,
      MemoryWithin loose looseBits ∧
      ¬ ExperienceFree loose ∧
      (∀ bounded : Agent interface, MemoryWithin bounded bits →
        classStreamSum (campaignClass c.family length slots) c.assignments c.pay bounded 0
            horizon <
          classStreamSum (campaignClass c.family length slots) c.assignments c.pay loose 0
            horizon) ∧
      (∀ free : Agent interface, ExperienceFree free →
        classStreamSum (campaignClass c.family length slots) c.assignments c.pay free 0
            horizon <
          classStreamSum (campaignClass c.family length slots) c.assignments c.pay loose 0
            horizon) := by
  obtain ⟨loose, hLooseMem, hBeats⟩ := c.gap.strictlyBetter
  have hBeatsFree : ∀ free : Agent interface, ExperienceFree free →
      classStreamSum (campaignClass c.family length slots) c.assignments c.pay free 0 horizon <
        classStreamSum (campaignClass c.family length slots) c.assignments c.pay loose 0
          horizon := by
    intro free hFree
    obtain ⟨sim, hSimMem, _, hEq⟩ := experienceFree_simulated_classStreamSum c.horizon_pos
      c.horizonFitsBits (campaignClass c.family length slots) c.assignments c.pay free hFree
    rw [← hEq 0 horizon le_rfl]
    exact hBeats sim hSimMem
  refine ⟨loose, hLooseMem, ?_, hBeats, hBeatsFree⟩
  intro hLooseFree
  exact lt_irrefl _ (hBeatsFree loose hLooseFree)

theorem OpenStationaryBigCampaign.two_le_cutoff
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon) : 2 ≤ cutoff := by
  by_contra hLt
  have hOne : cutoff = 1 := by
    have hPos := c.cutoffPos
    omega
  subst hOne
  obtain ⟨frozen, _, hFroz, hBeats⟩ := c.frozenBeatsExperienceFree
  let p0 : Percept interface := c.concealed.reference.percept c.concealed.origin
  let a0 : Act interface := (frozen.act frozen.initial p0).1
  let m1 : frozen.Memory := (frozen.act frozen.initial p0).2
  have hPer0 : ∀ index : c.family.Index,
      (c.family.world index).percept (c.family.start index) = p0 := by
    intro index
    exact c.concealed.conceals index (fun _ => a0) 0 (fun earlier h1 h0 => by omega)
  have hCampPer0 : ∀ assignment : Fin (slots + 1) → c.family.Index,
      (campaign c.family length slots assignment).percept
        (campaignStart c.family length slots assignment) = p0 :=
    fun assignment => hPer0 (assignment 0)
  have hMem1 : ∀ assignment : Fin (slots + 1) → c.family.Index,
      memoryAt (campaign c.family length slots assignment) frozen
        (campaignStart c.family length slots assignment) 1 = m1 := by
    intro assignment
    change (frozen.act frozen.initial
      ((campaign c.family length slots assignment).percept
        (campaignStart c.family length slots assignment))).2 = m1
    rw [hCampPer0 assignment]
  obtain ⟨witness, _, _⟩ := List.exists_cons_of_ne_nil c.assignments_nonempty
  have hFrozM1 : FreezesFrom frozen m1 := by
    have hW : FreezesFrom frozen (memoryAt (campaign c.family length slots witness) frozen
        (campaignStart c.family length slots witness) 1) := hFroz witness
    rwa [hMem1 witness] at hW
  obtain ⟨advance, law⟩ := hFrozM1
  let shadow : Agent interface :=
    { Memory := ℕ
      initial := 0
      act := fun step percept =>
        if step = 0 then (a0, 1)
        else ((frozen.act (advanced advance m1 (step - 1)) percept).1, step + 1) }
  have hShadowFree : ExperienceFree shadow :=
    ⟨Nat.succ, fun step _ => by cases step <;> rfl⟩
  have hLoop : ∀ (assignment : Fin (slots + 1) → c.family.Index) (t : ℕ),
      let w := campaign c.family length slots assignment
      let s0 := campaignStart c.family length slots assignment
      (loop w shadow s0 t).1 = (loop w frozen s0 t).1 ∧
      (loop w shadow s0 t).2 = t ∧
      (∀ k, t = k + 1 → (loop w frozen s0 t).2 = advanced advance m1 k) := by
    intro assignment t
    induction t with
    | zero => exact ⟨rfl, rfl, fun k hk => Nat.noConfusion hk⟩
    | succ t ih =>
      obtain ⟨hS, hM, hF⟩ := ih
      cases t with
      | zero =>
        change (campaign c.family length slots assignment).step
            (campaignStart c.family length slots assignment) a0 =
          (campaign c.family length slots assignment).step
            (campaignStart c.family length slots assignment)
            (frozen.act frozen.initial
              ((campaign c.family length slots assignment).percept
                (campaignStart c.family length slots assignment))).1 ∧
          (1 : ℕ) = 1 ∧
          ∀ k, (1 : ℕ) = k + 1 →
            (frozen.act frozen.initial
              ((campaign c.family length slots assignment).percept
                (campaignStart c.family length slots assignment))).2 = advanced advance m1 k
        rw [hCampPer0 assignment]
        exact ⟨rfl, rfl, fun k hk => by cases Nat.succ.inj hk; rfl⟩
      | succ k =>
        have hFk : (loop (campaign c.family length slots assignment) frozen
            (campaignStart c.family length slots assignment) (k + 1)).2 =
            advanced advance m1 k := hF k rfl
        refine ⟨?_, ?_, ?_⟩
        · change (campaign c.family length slots assignment).step
              (loop (campaign c.family length slots assignment) shadow
                (campaignStart c.family length slots assignment) (k + 1)).1
              (shadow.act
                (loop (campaign c.family length slots assignment) shadow
                  (campaignStart c.family length slots assignment) (k + 1)).2
                ((campaign c.family length slots assignment).percept
                  (loop (campaign c.family length slots assignment) shadow
                    (campaignStart c.family length slots assignment) (k + 1)).1)).1 =
            (campaign c.family length slots assignment).step
              (loop (campaign c.family length slots assignment) frozen
                (campaignStart c.family length slots assignment) (k + 1)).1
              (frozen.act
                (loop (campaign c.family length slots assignment) frozen
                  (campaignStart c.family length slots assignment) (k + 1)).2
                ((campaign c.family length slots assignment).percept
                  (loop (campaign c.family length slots assignment) frozen
                    (campaignStart c.family length slots assignment) (k + 1)).1)).1
          rw [hS, hM, hFk]
          rfl
        · change (shadow.act
              (loop (campaign c.family length slots assignment) shadow
                (campaignStart c.family length slots assignment) (k + 1)).2
              ((campaign c.family length slots assignment).percept
                (loop (campaign c.family length slots assignment) shadow
                  (campaignStart c.family length slots assignment) (k + 1)).1)).2 = k + 2
          rw [hM]
          rfl
        · intro k' hk'
          cases Nat.succ.inj hk'
          change (frozen.act
              (loop (campaign c.family length slots assignment) frozen
                (campaignStart c.family length slots assignment) (k + 1)).2
              ((campaign c.family length slots assignment).percept
                (loop (campaign c.family length slots assignment) frozen
                  (campaignStart c.family length slots assignment) (k + 1)).1)).2 =
            advance (advanced advance m1 k)
          rw [hFk]
          exact law k _
  have hSame : classStreamSum (campaignClass c.family length slots) c.assignments c.pay shadow 1
      horizon =
    classStreamSum (campaignClass c.family length slots) c.assignments c.pay frozen 1 horizon := by
    unfold classStreamSum
    exact congrArg List.sum (List.map_congr_left fun assignment _ => by
      unfold worldStreamSum perceptAt stateAt
      exact congrArg List.sum (List.map_congr_left fun offset _ =>
        congrArg (fun st => c.pay ((campaign c.family length slots assignment).percept st))
          (hLoop assignment (1 + offset)).1))
  have hLt := hBeats shadow hShadowFree
  rw [hSame] at hLt
  exact lt_irrefl _ hLt

theorem OpenStationaryBigCampaign.three_way_post_cutoff_separation
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon) :
    ∃ (frozen learner : Agent interface),
      MemoryWithin frozen bits ∧
      FreezesOnClass (campaignClass c.family length slots) frozen cutoff ∧
      MemoryWithin learner bits ∧
      ¬ FreezesOnClass (campaignClass c.family length slots) learner cutoff ∧
      ¬ ExperienceFree learner ∧
      (∀ rival : Agent interface, ExperienceFree rival →
        classStreamSum (campaignClass c.family length slots) c.assignments c.pay rival cutoff
            horizon <
          classStreamSum (campaignClass c.family length slots) c.assignments c.pay frozen cutoff
            horizon) ∧
      classStreamSum (campaignClass c.family length slots) c.assignments c.pay frozen cutoff
          horizon <
        classStreamSum (campaignClass c.family length slots) c.assignments c.pay learner cutoff
          horizon := by
  obtain ⟨frozen, hFrozMem, hFroz, hFrozBeats⟩ := c.frozenBeatsExperienceFree
  obtain ⟨learner, hLearnMem, hLearnBeats⟩ := c.neverFinished.continuing
  have hNotFroz : ¬ FreezesOnClass (campaignClass c.family length slots) learner cutoff :=
    fun hLF => lt_irrefl _ (hLearnBeats learner hLearnMem hLF)
  have hNotFree : ¬ ExperienceFree learner :=
    fun hLE => hNotFroz (hLE.freezesOnClass _ cutoff)
  exact ⟨frozen, learner, hFrozMem, hFroz, hLearnMem, hNotFroz, hNotFree, hFrozBeats,
    hLearnBeats frozen hFrozMem hFroz⟩

theorem OpenStationaryBigCampaign.not_const_percept
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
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

theorem OpenStationaryBigCampaign.not_const_pay
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon)
    (value : ℚ) (constPay : ∀ percept, c.pay percept = value) : False := by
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
    exact worldStreamSum_eq_of_const_pay (campaign c.family length slots assignment)
      (campaignStart c.family length slots assignment) c.pay value constPay first second 0 horizon
  obtain ⟨_, learner, hWithin, _⟩ := c.neverFinished
  have hLt := beats learner hWithin
  rw [hSame learner loose] at hLt
  exact lt_irrefl _ hLt

theorem OpenStationaryBigCampaign.capacityDependent
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon) :
    ∃ target : ℚ, CapacityDependent
      (fun width => ∀ agent : Agent interface, MemoryWithin agent width →
        classStreamSum (campaignClass c.family length slots) c.assignments c.pay agent 0 horizon <
          target)
      bits looseBits :=
  c.gap.capacityDependent lt_irrefl

theorem OpenStationaryBigCampaign.noShortcut
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon) :
    ∃ free : Agent interface, ∀ bounded : Agent interface, MemoryWithin bounded bits →
      classStreamSum (campaignClass c.family length slots) c.assignments c.pay bounded 0 horizon <
        classStreamSum (campaignClass c.family length slots) c.assignments c.pay free 0 horizon :=
  c.gap.noShortcut

theorem OpenStationaryBigCampaign.learner_not_freezes
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon) :
    ∃ learner : Agent interface,
      MemoryWithin learner bits ∧
        ¬ FreezesOnClass (campaignClass c.family length slots) learner cutoff ∧
        ¬ ExperienceFree learner :=
  c.neverFinished.learner_not_freezes lt_irrefl

theorem OpenStationaryBigCampaign.defeats_withinResourceBudget
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon)
    (arch : ParameterizedClass interface) (budget : ResourceBudget)
    (hBits : budget.mutableBits = bits) :
    (∃ loose : Agent interface, MemoryWithin loose looseBits ∧
      ∀ bounded : Agent interface, WithinResourceBudget arch budget bounded →
        classStreamSum (campaignClass c.family length slots) c.assignments c.pay bounded 0 horizon <
          classStreamSum (campaignClass c.family length slots) c.assignments c.pay loose 0
            horizon) ∧
    (∃ learner : Agent interface, MemoryWithin learner bits ∧
      ∀ rival : Agent interface, WithinResourceBudget arch budget rival →
        FreezesOnClass (campaignClass c.family length slots) rival cutoff →
          classStreamSum (campaignClass c.family length slots) c.assignments c.pay rival cutoff
            horizon <
          classStreamSum (campaignClass c.family length slots) c.assignments c.pay learner cutoff
            horizon) ∧
    (∀ bounded : Agent interface, WithinResourceBudget arch budget bounded → ∀ cycle : ℕ,
      ∃ assignment : Fin (slots + 1) → c.family.Index,
        (∀ slot, assignment slot ∈ c.beyond.members) ∧
          ¬ ∀ slot, SolvesSlot c.family c.goals length slots assignment bounded cycle slot) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨loose, hLoose, hBeats⟩ := c.gap.strictlyBetter
    exact ⟨loose, hLoose, fun bounded hFit => hBeats bounded (hBits ▸ hFit.memoryWithin)⟩
  · obtain ⟨learner, hLearner, hBeats⟩ := c.neverFinished.continuing
    exact ⟨learner, hLearner, fun rival hFit hFroz =>
      hBeats rival (hBits ▸ hFit.memoryWithin) hFroz⟩
  · intro bounded hFit cycle
    exact c.beyond.toBeyondCapacity.unsolved bounded (hBits ▸ hFit.memoryWithin) cycle

def StateTraceEquiv (first second : Agent interface) : Prop :=
  ∀ (world : World interface) (start : world.State) (t : ℕ),
    stateAt world first start t = stateAt world second start t

theorem StateTraceEquiv.worldStreamSum_eq {first second : Agent interface}
    (equiv : StateTraceEquiv first second) (world : World interface) (start : world.State)
    (pay : Percept interface → ℚ) (fromStep toStep : ℕ) :
    worldStreamSum world start pay first fromStep toStep =
      worldStreamSum world start pay second fromStep toStep := by
  unfold worldStreamSum perceptAt
  exact congrArg List.sum (List.map_congr_left fun offset _ =>
    congrArg (fun st => pay (world.percept st)) (equiv world start (fromStep + offset)))

theorem StateTraceEquiv.classStreamSum_eq {first second : Agent interface}
    (equiv : StateTraceEquiv first second) (family : WorldClass interface)
    (members : List family.Index) (pay : Percept interface → ℚ) (fromStep toStep : ℕ) :
    classStreamSum family members pay first fromStep toStep =
      classStreamSum family members pay second fromStep toStep := by
  unfold classStreamSum
  exact congrArg List.sum (List.map_congr_left fun member _ =>
    equiv.worldStreamSum_eq (family.world member) (family.start member) pay fromStep toStep)

def canonicalMemoryArch (interface : Interface) : ParameterizedClass interface where
  Code := Σ width : ℕ,
    Fin (2 ^ width) × (Fin (2 ^ width) → Percept interface → Act interface × Fin (2 ^ width))
  decode := fun ⟨width, init, step⟩ =>
    { Memory := Fin (2 ^ width)
      initial := init
      act := step }
  codeBits := fun _ => 0
  stepWork := fun _ => 0

theorem canonicalMemoryArch_admits (width : ℕ) (agent : Agent interface)
    (fits : MemoryWithin agent width) :
    ∃ code : (canonicalMemoryArch interface).Code,
      StateTraceEquiv ((canonicalMemoryArch interface).decode code) agent ∧
      MemoryWithin ((canonicalMemoryArch interface).decode code) width ∧
      (canonicalMemoryArch interface).codeBits code = 0 ∧
      (canonicalMemoryArch interface).stepWork code = 0 := by
  classical
  obtain ⟨embed⟩ := fits
  let step : Fin (2 ^ width) → Percept interface → Act interface × Fin (2 ^ width) :=
    fun idx p =>
      if h : ∃ m : agent.Memory, embed m = idx then
        let r := agent.act (Classical.choose h) p
        (r.1, embed r.2)
      else
        ((agent.act agent.initial p).1, embed agent.initial)
  let code : (canonicalMemoryArch interface).Code := ⟨width, embed agent.initial, step⟩
  have hLoop : ∀ (world : World interface) (start : world.State) (t : ℕ),
      (loop world ((canonicalMemoryArch interface).decode code) start t).1 =
        (loop world agent start t).1 ∧
      (loop world ((canonicalMemoryArch interface).decode code) start t).2 =
        embed (loop world agent start t).2 := by
    intro world start t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
      obtain ⟨hS, hM⟩ := ih
      change (interact world ((canonicalMemoryArch interface).decode code)
          (loop world ((canonicalMemoryArch interface).decode code) start t)).1 =
          (interact world agent (loop world agent start t)).1 ∧
        (interact world ((canonicalMemoryArch interface).decode code)
          (loop world ((canonicalMemoryArch interface).decode code) start t)).2 =
          embed (interact world agent (loop world agent start t)).2
      simp only [interact]
      rw [hS, hM]
      have hEx : ∃ m : agent.Memory, embed m = embed (loop world agent start t).2 :=
        ⟨(loop world agent start t).2, rfl⟩
      have hChoose : Classical.choose hEx = (loop world agent start t).2 :=
        embed.injective (Classical.choose_spec hEx)
      change world.step (loop world agent start t).1
          (step (embed (loop world agent start t).2)
            (world.percept (loop world agent start t).1)).1 = _ ∧
        (step (embed (loop world agent start t).2)
            (world.percept (loop world agent start t).1)).2 = _
      simp only [step, dite_eq_left hEx, hChoose, and_self]
  exact ⟨code, fun world start t => (hLoop world start t).1,
    ⟨Function.Embedding.refl (Fin (2 ^ width))⟩, rfl, rfl⟩

def OpenStationaryBigCampaign.toStationaryBigCampaign
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon)
    (arch : ParameterizedClass interface) (budget looseBudget : ResourceBudget)
    (hTight : budget.mutableBits = bits) (hLoose : looseBudget.mutableBits = looseBits)
    (hOrder : budget.le looseBudget)
    (hAdmitTight : ∀ agent : Agent interface, MemoryWithin agent bits →
      ∃ code : arch.Code, StateTraceEquiv (arch.decode code) agent ∧
        MemoryWithin (arch.decode code) bits ∧
        arch.codeBits code ≤ budget.staticBits ∧ arch.stepWork code ≤ budget.workPerStep)
    (hAdmitLoose : ∀ agent : Agent interface, MemoryWithin agent looseBits →
      ∃ code : arch.Code, StateTraceEquiv (arch.decode code) agent ∧
        MemoryWithin (arch.decode code) looseBits ∧
        arch.codeBits code ≤ looseBudget.staticBits ∧
        arch.stepWork code ≤ looseBudget.workPerStep) :
    StationaryBigCampaign interface arch budget looseBudget
      denom length slots margin cutoff horizon where
  family := c.family
  goals := c.goals
  cover := c.cover
  pay := c.pay
  assignments := c.assignments
  assignmentsDistinct := c.assignmentsDistinct
  concealed := c.concealed
  beyond := hTight.symm ▸ c.beyond
  gap :=
    { looser := hOrder
      monotone := fun _ _ _ hOrd hFit => hFit.mono hOrd
      strictlyBetter := by
        obtain ⟨loose, hLooseMem, hBeats⟩ := c.gap.strictlyBetter
        obtain ⟨code, hEquiv, hDecMem, hCode, hWork⟩ := hAdmitLoose loose hLooseMem
        refine ⟨arch.decode code, ⟨hLoose.symm ▸ hDecMem, code, rfl, hCode, hWork⟩, ?_⟩
        intro bounded hFit
        rw [hEquiv.classStreamSum_eq (campaignClass c.family length slots) c.assignments c.pay 0
          horizon]
        exact hBeats bounded (hTight ▸ hFit.memoryWithin) }
  neverFinished :=
    { beforeHorizon := c.neverFinished.beforeHorizon
      continuing := by
        obtain ⟨learner, hLearnerMem, hBeats⟩ := c.neverFinished.continuing
        obtain ⟨code, hEquiv, hDecMem, hCode, hWork⟩ := hAdmitTight learner hLearnerMem
        refine ⟨arch.decode code, ⟨hTight.symm ▸ hDecMem, code, rfl, hCode, hWork⟩, ?_⟩
        intro rival hFit hFroz
        rw [hEquiv.classStreamSum_eq (campaignClass c.family length slots) c.assignments c.pay
          cutoff horizon]
        exact hBeats rival (hTight ▸ hFit.memoryWithin) hFroz }

def OpenStationaryBigCampaign.toCanonicalStationaryBigCampaign
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon) :
    StationaryBigCampaign interface (canonicalMemoryArch interface)
      ⟨bits, 0, 0⟩ ⟨looseBits, 0, 0⟩ denom length slots margin cutoff horizon :=
  c.toStationaryBigCampaign (canonicalMemoryArch interface) ⟨bits, 0, 0⟩ ⟨looseBits, 0, 0⟩
    rfl rfl ⟨c.gap.looser, Nat.le_refl 0, Nat.le_refl 0⟩
    (fun agent hFit => by
      obtain ⟨code, hEquiv, hMem, hBits, hWork⟩ := canonicalMemoryArch_admits bits agent hFit
      exact ⟨code, hEquiv, hMem, hBits.le, hWork.le⟩)
    (fun agent hFit => by
      obtain ⟨code, hEquiv, hMem, hBits, hWork⟩ := canonicalMemoryArch_admits looseBits agent hFit
      exact ⟨code, hEquiv, hMem, hBits.le, hWork.le⟩)

theorem OpenStationaryBigCampaign.toCanonicalStationaryBigCampaign_inhabited
    {bits looseBits denom length slots margin cutoff horizon : ℕ}
    (c : OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin cutoff horizon) :
    Nonempty (StationaryBigCampaign interface (canonicalMemoryArch interface)
      ⟨bits, 0, 0⟩ ⟨looseBits, 0, 0⟩ denom length slots margin cutoff horizon) :=
  ⟨c.toCanonicalStationaryBigCampaign⟩

structure OpenBigScalingFamily (interface : Interface) (minBits denom margin : ℕ) where
  positive : 1 ≤ minBits
  looseBits : ℕ → ℕ
  length : ℕ → ℕ
  slots : ℕ → ℕ
  cutoff : ℕ → ℕ
  horizon : ℕ → ℕ
  campaignAt : (bits : ℕ) → minBits ≤ bits →
    OpenStationaryBigCampaign interface bits (looseBits bits) denom
      (length bits) (slots bits) margin (cutoff bits) (horizon bits)
  vanishing : ∀ q : ℕ, ∃ threshold : ℕ, ∀ (bits : ℕ) (h : minBits ≤ bits),
    threshold ≤ bits →
      0 < (campaignAt bits h).concealed.members.card ∧
      q * (campaignAt bits h).cover ≤ (campaignAt bits h).concealed.members.card

theorem OpenBigScalingFamily.vanishingShare_along {minBits denom margin : ℕ}
    (fam : OpenBigScalingFamily interface minBits denom margin)
    (seq : ℕ → ℕ) (admitted : ∀ n, minBits ≤ seq n)
    (grows : ∀ k, ∃ start, ∀ n, start ≤ n → k ≤ seq n) :
    VanishingShare
      (fun n => (fam.campaignAt (seq n) (admitted n)).cover)
      (fun n => (fam.campaignAt (seq n) (admitted n)).concealed.members.card) := by
  intro q
  obtain ⟨threshold, hBound⟩ := fam.vanishing q
  obtain ⟨start, hGrow⟩ := grows threshold
  exact ⟨start, fun n hn => hBound (seq n) (admitted n) (hGrow n hn)⟩

theorem OpenBigScalingFamily.capacityDependent_at {minBits denom margin : ℕ}
    (fam : OpenBigScalingFamily interface minBits denom margin)
    (bits : ℕ) (h : minBits ≤ bits) :
    ∃ target : ℚ, CapacityDependent
      (fun width => ∀ agent : Agent interface, MemoryWithin agent width →
        classStreamSum
          (campaignClass (fam.campaignAt bits h).family (fam.length bits) (fam.slots bits))
          (fam.campaignAt bits h).assignments (fam.campaignAt bits h).pay agent 0
          (fam.horizon bits) < target)
      bits (fam.looseBits bits) :=
  (fam.campaignAt bits h).capacityDependent

theorem OpenBigScalingFamily.unsolved_at {minBits denom margin : ℕ}
    (fam : OpenBigScalingFamily interface minBits denom margin)
    (bits : ℕ) (h : minBits ≤ bits) (agent : Agent interface) (fits : MemoryWithin agent bits)
    (cycle : ℕ) :
    ∃ assignment : Fin (fam.slots bits + 1) → (fam.campaignAt bits h).family.Index,
      (∀ slot, assignment slot ∈ (fam.campaignAt bits h).beyond.members) ∧
        ¬ ∀ slot, SolvesSlot (fam.campaignAt bits h).family (fam.campaignAt bits h).goals
          (fam.length bits) (fam.slots bits) assignment agent cycle slot :=
  (fam.campaignAt bits h).beyond.toBeyondCapacity.unsolved agent fits cycle

theorem OpenBigScalingFamily.learner_not_freezes_at {minBits denom margin : ℕ}
    (fam : OpenBigScalingFamily interface minBits denom margin)
    (bits : ℕ) (h : minBits ≤ bits) :
    ∃ learner : Agent interface,
      MemoryWithin learner bits ∧
        ¬ FreezesOnClass
            (campaignClass (fam.campaignAt bits h).family (fam.length bits) (fam.slots bits))
            learner (fam.cutoff bits) ∧
        ¬ ExperienceFree learner :=
  (fam.campaignAt bits h).learner_not_freezes

theorem OpenBigScalingFamily.gap_beats_experienceFree_at {minBits denom margin : ℕ}
    (fam : OpenBigScalingFamily interface minBits denom margin)
    (bits : ℕ) (h : minBits ≤ bits) :
    ∃ loose : Agent interface,
      MemoryWithin loose (fam.looseBits bits) ∧
      ¬ ExperienceFree loose ∧
      (∀ bounded : Agent interface, MemoryWithin bounded bits →
        classStreamSum
            (campaignClass (fam.campaignAt bits h).family (fam.length bits) (fam.slots bits))
            (fam.campaignAt bits h).assignments (fam.campaignAt bits h).pay bounded 0
            (fam.horizon bits) <
          classStreamSum
            (campaignClass (fam.campaignAt bits h).family (fam.length bits) (fam.slots bits))
            (fam.campaignAt bits h).assignments (fam.campaignAt bits h).pay loose 0
            (fam.horizon bits)) ∧
      (∀ free : Agent interface, ExperienceFree free →
        classStreamSum
            (campaignClass (fam.campaignAt bits h).family (fam.length bits) (fam.slots bits))
            (fam.campaignAt bits h).assignments (fam.campaignAt bits h).pay free 0
            (fam.horizon bits) <
          classStreamSum
            (campaignClass (fam.campaignAt bits h).family (fam.length bits) (fam.slots bits))
            (fam.campaignAt bits h).assignments (fam.campaignAt bits h).pay loose 0
            (fam.horizon bits)) :=
  (fam.campaignAt bits h).gap_beats_experienceFree

theorem OpenBigScalingFamily.two_le_cutoff_at {minBits denom margin : ℕ}
    (fam : OpenBigScalingFamily interface minBits denom margin)
    (bits : ℕ) (h : minBits ≤ bits) : 2 ≤ fam.cutoff bits :=
  (fam.campaignAt bits h).two_le_cutoff

abbrev hitCodeWorld (quiet hit : Percept interface) (width : ℕ) (target : Fin (2 ^ width)) :
    World interface where
  State := ℕ × ℕ
  step := fun state action =>
    (state.1 + 1, state.2 + if action.val = 1 then 2 ^ state.1 else 0)
  percept := fun state =>
    if state.1 = width ∧ state.2 % 2 ^ width = target.val then hit else quiet

abbrev hitCodeDoors (quiet hit : Percept interface) (width : ℕ) : WorldClass interface where
  Index := Fin (2 ^ width)
  world := hitCodeWorld quiet hit width
  start := fun _ => (0, 0)

def hitCodeDoorsGoals (quiet hit : Percept interface) (width : ℕ) :
    (hitCodeDoors quiet hit width).Goals :=
  fun target => ⟨fun state => state.1 = width ∧ state.2 % 2 ^ width = target.val, width⟩

theorem hitCodeWorld_path (quiet hit : Percept interface) (width : ℕ)
    (target : Fin (2 ^ width)) (actions : ℕ → Act interface) (time : ℕ) :
    path (hitCodeWorld quiet hit width target) (0, 0) actions time =
      (time, encodeBits actions time) := by
  induction time with
  | zero => rfl
  | succ time ih =>
    change (hitCodeWorld quiet hit width target).step
      (path (hitCodeWorld quiet hit width target) (0, 0) actions time) (actions time) = _
    rw [ih]
    rfl

theorem hitCodeDoors_conceals (quiet hit : Percept interface) {width : ℕ} (pos : 1 ≤ width) :
    Conceals (hitCodeDoors quiet hit width) (hitCodeDoorsGoals quiet hit width)
      (codeWorld interface quiet) (0, 0) := by
  intro target actions time unmet
  change (if (path (hitCodeWorld quiet hit width target) (0, 0) actions time).1 = width ∧
      (path (hitCodeWorld quiet hit width target) (0, 0) actions time).2 % 2 ^ width = target.val
    then hit else quiet) = quiet
  by_cases hHit : (path (hitCodeWorld quiet hit width target) (0, 0) actions time).1 = width ∧
      (path (hitCodeWorld quiet hit width target) (0, 0) actions time).2 % 2 ^ width = target.val
  · exfalso
    have hTime : time = width := by
      rw [hitCodeWorld_path] at hHit
      exact hHit.1
    exact unmet time (by omega) (by omega) hHit
  · rw [ite_eq_right hHit]

theorem hitCodeDoors_covered (quiet hit : Percept interface) (width : ℕ) :
    Covered (hitCodeDoors quiet hit width)
      (visitGoals (hitCodeDoorsGoals quiet hit width) width) 1 := by
  intro actions solved each
  refine Finset.card_le_one.mpr fun first hFirst second hSecond => Fin.ext ?_
  obtain ⟨t₁, _, _, hSat₁⟩ := each first hFirst
  obtain ⟨t₂, _, _, hSat₂⟩ := each second hSecond
  rw [hitCodeWorld_path] at hSat₁ hSat₂
  have h1 : t₁ = width := hSat₁.1
  have h2 : t₂ = width := hSat₂.1
  subst h1
  subst h2
  exact hSat₁.2.symm.trans hSat₂.2

theorem hitCodeDoors_feasible (two : 2 ≤ interface.actions.word.toNat)
    (quiet hit : Percept interface) {width : ℕ} (pos : 1 ≤ width) (target : Fin (2 ^ width)) :
    Feasible (visitGoals (hitCodeDoorsGoals quiet hit width) width target)
      ((hitCodeDoors quiet hit width).start target) := by
  refine ⟨bitActions two target.val, width, pos, Nat.le_refl width, ?_⟩
  change (path (hitCodeWorld quiet hit width target) (0, 0) (bitActions two target.val) width).1 =
      width ∧
    (path (hitCodeWorld quiet hit width target) (0, 0) (bitActions two target.val) width).2 %
      2 ^ width = target.val
  rw [hitCodeWorld_path, encodeBits_bitActions, Nat.mod_mod, Nat.mod_eq_of_lt target.isLt]
  exact ⟨rfl, rfl⟩

theorem hitCodeDoors_distinct (two : 2 ≤ interface.actions.word.toNat)
    (quiet hit : Percept interface) {width : ℕ} (pos : 1 ≤ width) :
    DistinctMembers (hitCodeDoors quiet hit width) (hitCodeDoorsGoals quiet hit width)
      width Finset.univ := by
  intro i _ j _ hne
  refine ⟨bitActions two i.val, width, .inl ⟨pos, Nat.le_refl width, fun hiff => hne ?_⟩⟩
  have hi : (hitCodeDoorsGoals quiet hit width i).satisfied
      (path (hitCodeWorld quiet hit width i) (0, 0) (bitActions two i.val) width) := by
    change (path (hitCodeWorld quiet hit width i) (0, 0) (bitActions two i.val) width).1 = width ∧
      (path (hitCodeWorld quiet hit width i) (0, 0) (bitActions two i.val) width).2 % 2 ^ width =
        i.val
    rw [hitCodeWorld_path, encodeBits_bitActions, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]
    exact ⟨rfl, rfl⟩
  have hj := hiff.mp hi
  change (path (hitCodeWorld quiet hit width j) (0, 0) (bitActions two i.val) width).1 = width ∧
    (path (hitCodeWorld quiet hit width j) (0, 0) (bitActions two i.val) width).2 % 2 ^ width =
      j.val at hj
  rw [hitCodeWorld_path, encodeBits_bitActions, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt] at hj
  exact Fin.ext hj.2

abbrev riggedDelayedHitAgent (two : 2 ≤ interface.actions.word.toNat)
    (isHit : Percept interface → Bool) : Agent interface where
  Memory := Bool
  initial := false
  act := fun memory percept => (bitAct two (!memory), !isHit percept)

theorem riggedDelayedHitAgent_memoryWithin (two : 2 ≤ interface.actions.word.toNat)
    (isHit : Percept interface → Bool) :
    MemoryWithin (riggedDelayedHitAgent two isHit) 1 :=
  ⟨⟨fun (b : Bool) => ⟨if b then 1 else 0, by cases b <;> decide⟩,
    fun (a b : Bool) h => by
      have hv := congrArg Fin.val h
      cases a <;> cases b <;> first | rfl | exact Nat.noConfusion hv⟩⟩

theorem riggedDelayedHitAgent_not_freezes (two : 2 ≤ interface.actions.word.toNat)
    (quiet hit : Percept interface) (isHit : Percept interface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true)
    (frozen : Bool) :
    ¬ FreezesFrom (riggedDelayedHitAgent two isHit) frozen := by
  intro hFroz
  have hSame := hFroz.memory_eq_of_zero quiet hit
  change (!isHit quiet) = (!isHit hit) at hSame
  rw [quietFalse, hitTrue] at hSame
  exact Bool.noConfusion hSame

abbrev riggedFourStateZeroAgent (two : 2 ≤ interface.actions.word.toNat) : Agent interface where
  Memory := Fin 4
  initial := 0
  act := fun memory _ => (bitAct two false, memory)

theorem riggedFourStateZeroAgent_memoryWithin_two (two : 2 ≤ interface.actions.word.toNat) :
    MemoryWithin (riggedFourStateZeroAgent two) 2 :=
  ⟨Function.Embedding.refl (Fin 4)⟩

theorem riggedFourStateZeroAgent_not_memoryWithin_one (two : 2 ≤ interface.actions.word.toNat) :
    ¬ MemoryWithin (riggedFourStateZeroAgent two) 1 := by
  rintro ⟨embed⟩
  have hCard := Fintype.card_le_of_injective embed embed.injective
  rw [Fintype.card_fin, Fintype.card_fin] at hCard
  omega

inductive ClosedEnumRiggedCode where
  | miss
  | delayed
  | fourStateHit
  deriving DecidableEq

def closedEnumRiggedArch (two : 2 ≤ interface.actions.word.toNat)
    (isHit : Percept interface → Bool) : ParameterizedClass interface where
  Code := ClosedEnumRiggedCode
  decode := fun
    | .miss => constActionAgent two true
    | .delayed => riggedDelayedHitAgent two isHit
    | .fourStateHit => riggedFourStateZeroAgent two
  codeBits := fun _ => 0
  stepWork := fun _ => 1

abbrev constZeroAssign : Fin 2 → Fin (2 ^ 4) := fun _ => ⟨0, by decide⟩

private theorem hitCodeDoors_campaign_pay_lt (quiet hit : Percept interface)
    (isHit : Percept interface → Bool) (quietFalse : isHit quiet = false)
    (agent : Agent interface) (slotIdx step : ℕ) (hStep : step < 4) :
    let w := campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign
    let s0 := campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign
    (if isHit (perceptAt w agent s0 (slotIdx * 5 + step)) then (1 : ℚ) else 0) = 0 := by
  intro w s0
  let m := memoryAt w agent s0 (slotIdx * 5)
  have hState : stateAt w agent s0 (slotIdx * 5 + step) =
      ⟨⟨slotIdx % 2, Nat.mod_lt _ (by decide)⟩,
        (loop (hitCodeWorld quiet hit 4 ⟨0, by decide⟩) (agent.resume m) (0, 0) step).1,
        ⟨step, by omega⟩⟩ := by
    rw [stateAt_add, campaign_period]
    exact congrArg Prod.fst
      (campaign_loop (family := hitCodeDoors quiet hit 4) (length := 4) (slots := 1)
        (assignment := constZeroAssign) (agent.resume m) ⟨slotIdx % 2, Nat.mod_lt _ (by decide)⟩
        step (Nat.le_of_lt hStep))
  have hTime : (loop (hitCodeWorld quiet hit 4 ⟨0, by decide⟩) (agent.resume m) (0, 0) step).1.1 =
      step := by
    change (stateAt (hitCodeWorld quiet hit 4 ⟨0, by decide⟩) (agent.resume m) (0, 0) step).1 = step
    rw [stateAt_eq_path, hitCodeWorld_path]
  have hPercept : perceptAt w agent s0 (slotIdx * 5 + step) = quiet := by
    unfold perceptAt
    rw [hState]
    exact ite_eq_right (fun ⟨hEq, _⟩ => Nat.ne_of_lt hStep (hTime.symm.trans hEq))
  rw [hPercept, quietFalse]
  rfl

private theorem hitCodeDoors_campaign_pay_end (quiet hit : Percept interface)
    (isHit : Percept interface → Bool) (quietFalse : isHit quiet = false)
    (hitTrue : isHit hit = true) (agent : Agent interface) (slotIdx : ℕ) :
    let w := campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign
    let s0 := campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign
    let m := memoryAt w agent s0 (slotIdx * 5)
    (if isHit (perceptAt w agent s0 (slotIdx * 5 + 4)) then (1 : ℚ) else 0) =
      if encodeBits (actionAt (hitCodeWorld quiet hit 4 ⟨0, by decide⟩)
          (agent.resume m) (0, 0)) 4 % 16 = 0
      then 1 else 0 := by
  intro w s0 m
  have hState : stateAt w agent s0 (slotIdx * 5 + 4) =
      ⟨⟨slotIdx % 2, Nat.mod_lt _ (by decide)⟩,
        (loop (hitCodeWorld quiet hit 4 ⟨0, by decide⟩) (agent.resume m) (0, 0) 4).1,
        ⟨4, by decide⟩⟩ := by
    rw [stateAt_add, campaign_period]
    exact congrArg Prod.fst
      (campaign_loop (family := hitCodeDoors quiet hit 4) (length := 4) (slots := 1)
        (assignment := constZeroAssign) (agent.resume m) ⟨slotIdx % 2, Nat.mod_lt _ (by decide)⟩
        4 (Nat.le_refl 4))
  have hLoop4 : (loop (hitCodeWorld quiet hit 4 ⟨0, by decide⟩) (agent.resume m) (0, 0) 4).1 =
      (4, encodeBits (actionAt (hitCodeWorld quiet hit 4 ⟨0, by decide⟩)
        (agent.resume m) (0, 0)) 4) := by
    change stateAt (hitCodeWorld quiet hit 4 ⟨0, by decide⟩) (agent.resume m) (0, 0) 4 = _
    rw [stateAt_eq_path, hitCodeWorld_path]
  have hPercept : perceptAt w agent s0 (slotIdx * 5 + 4) =
      if encodeBits (actionAt (hitCodeWorld quiet hit 4 ⟨0, by decide⟩)
          (agent.resume m) (0, 0)) 4 % 16 = 0
      then hit else quiet := by
    unfold perceptAt
    rw [hState]
    change (if (loop (hitCodeWorld quiet hit 4 ⟨0, by decide⟩) (agent.resume m) (0, 0) 4).1.1 = 4 ∧
        (loop (hitCodeWorld quiet hit 4 ⟨0, by decide⟩) (agent.resume m) (0, 0) 4).1.2 % 16 = 0
      then hit else quiet) = _
    by_cases hZero : encodeBits (actionAt (hitCodeWorld quiet hit 4 ⟨0, by decide⟩)
        (agent.resume m) (0, 0)) 4 % 16 = 0
    · rw [ite_eq_left hZero, ite_eq_left ⟨congrArg Prod.fst hLoop4, by rw [hLoop4]; exact hZero⟩]
    · rw [ite_eq_right hZero, ite_eq_right (fun ⟨_, hM⟩ => hZero (by rw [hLoop4] at hM; exact hM))]
  rw [hPercept]
  by_cases hZero : encodeBits (actionAt (hitCodeWorld quiet hit 4 ⟨0, by decide⟩)
      (agent.resume m) (0, 0)) 4 % 16 = 0
  · rw [ite_eq_left hZero, ite_eq_left hZero, hitTrue]; rfl
  · rw [ite_eq_right hZero, ite_eq_right hZero, quietFalse]; rfl

private theorem hitCodeDoors_worldStreamSum_split (quiet hit : Percept interface)
    (isHit : Percept interface → Bool) (quietFalse : isHit quiet = false)
    (agent : Agent interface) :
    let w := campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign
    let s0 := campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign
    let pay : Percept interface → ℚ := fun p => if isHit p then 1 else 0
    worldStreamSum w s0 pay agent 0 10 =
      pay (perceptAt w agent s0 4) + pay (perceptAt w agent s0 9) ∧
    worldStreamSum w s0 pay agent 5 10 = pay (perceptAt w agent s0 9) := by
  intro w s0 pay
  have h0 := hitCodeDoors_campaign_pay_lt quiet hit isHit quietFalse agent 0 0 (by decide)
  have h1 := hitCodeDoors_campaign_pay_lt quiet hit isHit quietFalse agent 0 1 (by decide)
  have h2 := hitCodeDoors_campaign_pay_lt quiet hit isHit quietFalse agent 0 2 (by decide)
  have h3 := hitCodeDoors_campaign_pay_lt quiet hit isHit quietFalse agent 0 3 (by decide)
  have h5 := hitCodeDoors_campaign_pay_lt quiet hit isHit quietFalse agent 1 0 (by decide)
  have h6 := hitCodeDoors_campaign_pay_lt quiet hit isHit quietFalse agent 1 1 (by decide)
  have h7 := hitCodeDoors_campaign_pay_lt quiet hit isHit quietFalse agent 1 2 (by decide)
  have h8 := hitCodeDoors_campaign_pay_lt quiet hit isHit quietFalse agent 1 3 (by decide)
  constructor
  · unfold worldStreamSum
    simp only [Nat.sub_zero, Nat.zero_add, List.range_succ, List.range_zero, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    change pay (perceptAt w agent s0 (0 * 5 + 0)) + (pay (perceptAt w agent s0 (0 * 5 + 1)) +
      (pay (perceptAt w agent s0 (0 * 5 + 2)) + (pay (perceptAt w agent s0 (0 * 5 + 3)) +
      (pay (perceptAt w agent s0 4) + (pay (perceptAt w agent s0 (1 * 5 + 0)) +
      (pay (perceptAt w agent s0 (1 * 5 + 1)) + (pay (perceptAt w agent s0 (1 * 5 + 2)) +
      (pay (perceptAt w agent s0 (1 * 5 + 3)) + pay (perceptAt w agent s0 9))))))))) = _
    dsimp only [pay]
    rw [h0, h1, h2, h3, h5, h6, h7, h8]
    simp only [zero_add]
  · unfold worldStreamSum
    simp only [show 10 - 5 = 5 from rfl, List.range_succ, List.range_zero, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    change pay (perceptAt w agent s0 (1 * 5 + 0)) + (pay (perceptAt w agent s0 (1 * 5 + 1)) +
      (pay (perceptAt w agent s0 (1 * 5 + 2)) + (pay (perceptAt w agent s0 (1 * 5 + 3)) +
      pay (perceptAt w agent s0 9)))) = _
    dsimp only [pay]
    rw [h5, h6, h7, h8]
    simp only [zero_add]

private theorem payBool_le_one (b : Bool) : (if b then (1 : ℚ) else 0) ≤ 1 := by
  cases b <;> decide

private theorem hitCodeDoors_worldStreamSum_le_two (quiet hit : Percept interface)
    (isHit : Percept interface → Bool) (quietFalse : isHit quiet = false)
    (agent : Agent interface) :
    worldStreamSum (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (fun p => if isHit p then (1 : ℚ) else 0) agent 0 10 ≤ 2 := by
  rw [(hitCodeDoors_worldStreamSum_split quiet hit isHit quietFalse agent).1]
  have hSum := add_le_add
    (payBool_le_one (isHit (perceptAt (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      agent (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) 4)))
    (payBool_le_one (isHit (perceptAt (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      agent (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) 9)))
  rwa [one_add_one_eq_two] at hSum

private theorem hitCodeDoors_worldStreamSum_post_le_one (quiet hit : Percept interface)
    (isHit : Percept interface → Bool) (quietFalse : isHit quiet = false)
    (agent : Agent interface) :
    worldStreamSum (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (fun p => if isHit p then (1 : ℚ) else 0) agent 5 10 ≤ 1 := by
  rw [(hitCodeDoors_worldStreamSum_split quiet hit isHit quietFalse agent).2]
  exact payBool_le_one _

private theorem hitCodeDoors_constZero_scores (two : 2 ≤ interface.actions.word.toNat)
    (quiet hit : Percept interface) (isHit : Percept interface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    worldStreamSum (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (fun p => if isHit p then (1 : ℚ) else 0) (constActionAgent two false) 0 10 = 2 ∧
    worldStreamSum (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (fun p => if isHit p then (1 : ℚ) else 0) (constActionAgent two false) 5 10 = 1 := by
  have hAct : ∀ (m : (constActionAgent two false).Memory) (t : ℕ),
      actionAt (hitCodeWorld quiet hit 4 ⟨0, by decide⟩)
        ((constActionAgent two false).resume m) (0, 0) t = bitAct two false :=
    fun _ _ => rfl
  have hEnc : ∀ (m : (constActionAgent two false).Memory),
      encodeBits (actionAt (hitCodeWorld quiet hit 4 ⟨0, by decide⟩)
        ((constActionAgent two false).resume m) (0, 0)) 4 = 0 := by
    intro m
    simp only [encodeBits, hAct m, bitAct, Bool.false_eq_true, ↓reduceIte,
      show (0 : ℕ) ≠ 1 by decide, add_zero]
  have hEnd : ∀ slotIdx : ℕ,
      (if isHit (perceptAt (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
        (constActionAgent two false)
        (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) (slotIdx * 5 + 4))
        then (1 : ℚ) else 0) = 1 := by
    intro slotIdx
    rw [hitCodeDoors_campaign_pay_end quiet hit isHit quietFalse hitTrue _ slotIdx, hEnc]
    rfl
  have h4 : (if isHit (perceptAt (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (constActionAgent two false)
      (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) 4)
      then (1 : ℚ) else 0) = 1 := hEnd 0
  have h9 : (if isHit (perceptAt (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (constActionAgent two false)
      (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) 9)
      then (1 : ℚ) else 0) = 1 := hEnd 1
  rw [(hitCodeDoors_worldStreamSum_split quiet hit isHit quietFalse _).1,
    (hitCodeDoors_worldStreamSum_split quiet hit isHit quietFalse _).2]
  exact ⟨by dsimp only; rw [h4, h9, one_add_one_eq_two], by dsimp only; exact h9⟩

private theorem hitCodeDoors_fourStateZero_score (two : 2 ≤ interface.actions.word.toNat)
    (quiet hit : Percept interface) (isHit : Percept interface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    worldStreamSum (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (fun p => if isHit p then (1 : ℚ) else 0) (riggedFourStateZeroAgent two) 0 10 = 2 := by
  have hSameState : ∀ t,
      stateAt (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
        (riggedFourStateZeroAgent two)
        (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) t =
      stateAt (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
        (constActionAgent two false)
        (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      exact congrArg
        (fun st => (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign).step st
          (bitAct two false)) ih
  have hEq : worldStreamSum (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (fun p => if isHit p then (1 : ℚ) else 0) (riggedFourStateZeroAgent two) 0 10 =
      worldStreamSum (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (fun p => if isHit p then (1 : ℚ) else 0) (constActionAgent two false) 0 10 := by
    unfold worldStreamSum perceptAt
    exact congrArg List.sum (List.map_congr_left fun offset _ =>
      congrArg
        (fun st => if isHit ((campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign).percept st)
          then (1 : ℚ) else 0)
        (hSameState (0 + offset)))
  exact hEq.trans (hitCodeDoors_constZero_scores two quiet hit isHit quietFalse hitTrue).1

private theorem hitCodeDoors_constOne_scores (two : 2 ≤ interface.actions.word.toNat)
    (quiet hit : Percept interface) (isHit : Percept interface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    worldStreamSum (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (fun p => if isHit p then (1 : ℚ) else 0) (constActionAgent two true) 0 10 = 0 ∧
    worldStreamSum (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (fun p => if isHit p then (1 : ℚ) else 0) (constActionAgent two true) 5 10 = 0 := by
  have hAct : ∀ (m : (constActionAgent two true).Memory) (t : ℕ),
      actionAt (hitCodeWorld quiet hit 4 ⟨0, by decide⟩)
        ((constActionAgent two true).resume m) (0, 0) t = bitAct two true :=
    fun _ _ => rfl
  have hEnc : ∀ (m : (constActionAgent two true).Memory),
      encodeBits (actionAt (hitCodeWorld quiet hit 4 ⟨0, by decide⟩)
        ((constActionAgent two true).resume m) (0, 0)) 4 = 15 := by
    intro m
    simp only [encodeBits, hAct m, bitAct, ↓reduceIte]
    decide
  have hEnd : ∀ slotIdx : ℕ,
      (if isHit (perceptAt (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
        (constActionAgent two true)
        (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) (slotIdx * 5 + 4))
        then (1 : ℚ) else 0) = 0 := by
    intro slotIdx
    rw [hitCodeDoors_campaign_pay_end quiet hit isHit quietFalse hitTrue _ slotIdx, hEnc]
    rfl
  have h4 : (if isHit (perceptAt (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (constActionAgent two true)
      (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) 4)
      then (1 : ℚ) else 0) = 0 := hEnd 0
  have h9 : (if isHit (perceptAt (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (constActionAgent two true)
      (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) 9)
      then (1 : ℚ) else 0) = 0 := hEnd 1
  rw [(hitCodeDoors_worldStreamSum_split quiet hit isHit quietFalse _).1,
    (hitCodeDoors_worldStreamSum_split quiet hit isHit quietFalse _).2]
  exact ⟨by dsimp only; rw [h4, h9, add_zero], by dsimp only; exact h9⟩

private theorem riggedDelayedHit_ref_loop (two : 2 ≤ interface.actions.word.toNat)
    (quiet hit : Percept interface) (isHit : Percept interface → Bool)
    (quietFalse : isHit quiet = false) (m0 : Bool) :
    let rw0 := hitCodeWorld quiet hit 4 ⟨0, by decide⟩
    let a := (riggedDelayedHitAgent two isHit).resume m0
    loop rw0 a (0, 0) 0 = ((0, 0), m0) ∧
    loop rw0 a (0, 0) 1 = ((1, if !m0 then 1 else 0), true) ∧
    loop rw0 a (0, 0) 2 = ((2, if !m0 then 1 else 0), true) ∧
    loop rw0 a (0, 0) 3 = ((3, if !m0 then 1 else 0), true) ∧
    loop rw0 a (0, 0) 4 = ((4, if !m0 then 1 else 0), true) := by
  intro rw0 a
  have h0 : loop rw0 a (0, 0) 0 = ((0, 0), m0) := rfl
  have h1 : loop rw0 a (0, 0) 1 = ((1, if !m0 then 1 else 0), true) := by
    change interact rw0 a (loop rw0 a (0, 0) 0) = _
    rw [h0]
    cases m0 <;> simp [interact, rw0, a, hitCodeWorld, riggedDelayedHitAgent, Agent.resume,
      bitAct, quietFalse]
  have h2 : loop rw0 a (0, 0) 2 = ((2, if !m0 then 1 else 0), true) := by
    change interact rw0 a (loop rw0 a (0, 0) 1) = _
    rw [h1]
    cases m0 <;> simp [interact, rw0, a, hitCodeWorld, riggedDelayedHitAgent, Agent.resume,
      bitAct, quietFalse]
  have h3 : loop rw0 a (0, 0) 3 = ((3, if !m0 then 1 else 0), true) := by
    change interact rw0 a (loop rw0 a (0, 0) 2) = _
    rw [h2]
    cases m0 <;> simp [interact, rw0, a, hitCodeWorld, riggedDelayedHitAgent, Agent.resume,
      bitAct, quietFalse]
  have h4 : loop rw0 a (0, 0) 4 = ((4, if !m0 then 1 else 0), true) := by
    change interact rw0 a (loop rw0 a (0, 0) 3) = _
    rw [h3]
    cases m0 <;> simp [interact, rw0, a, hitCodeWorld, riggedDelayedHitAgent, Agent.resume,
      bitAct, quietFalse]
  exact ⟨h0, h1, h2, h3, h4⟩

private theorem hitCodeDoors_delayed_scores (two : 2 ≤ interface.actions.word.toNat)
    (quiet hit : Percept interface) (isHit : Percept interface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    worldStreamSum (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (fun p => if isHit p then (1 : ℚ) else 0) (riggedDelayedHitAgent two isHit) 0 10 = 1 ∧
    worldStreamSum (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (fun p => if isHit p then (1 : ℚ) else 0) (riggedDelayedHitAgent two isHit) 5 10 = 1 := by
  have hLFalse := (riggedDelayedHit_ref_loop two quiet hit isHit quietFalse false).2.2.2.2
  have hLTrue := (riggedDelayedHit_ref_loop two quiet hit isHit quietFalse true).2.2.2.2
  have hMem5 : memoryAt (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (riggedDelayedHitAgent two isHit)
      (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) 5 = true := by
    have hRet := congrArg Prod.snd
      (campaign_return (family := hitCodeDoors quiet hit 4) (length := 4) (slots := 1)
        (assignment := constZeroAssign) (riggedDelayedHitAgent two isHit) 0 false)
    change memoryAt (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
        (riggedDelayedHitAgent two isHit)
        (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) 5 =
      visitEnd (riggedDelayedHitAgent two isHit) (hitCodeDoors quiet hit 4) false ⟨0, by decide⟩ 4
      at hRet
    rw [hRet]
    unfold visitEnd memoryAt perceptAt stateAt
    rw [hLFalse]
    simp [riggedDelayedHitAgent, quietFalse]
  have hEnd0 : (if isHit (perceptAt (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (riggedDelayedHitAgent two isHit)
      (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) 4)
      then (1 : ℚ) else 0) = 0 := by
    have hSt : stateAt (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
        (riggedDelayedHitAgent two isHit)
        (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) 4 =
        ⟨0, (4, 1), ⟨4, by decide⟩⟩ := by
      have hC := congrArg Prod.fst
        (campaign_loop (family := hitCodeDoors quiet hit 4) (length := 4) (slots := 1)
          (assignment := constZeroAssign) ((riggedDelayedHitAgent two isHit).resume false)
          0 4 (Nat.le_refl 4))
      change stateAt (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
          (riggedDelayedHitAgent two isHit)
          (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) 4 = _ at hC
      rw [hC, hLFalse]
      rfl
    unfold perceptAt
    rw [hSt]
    simp [campaign, hitCodeDoors, hitCodeWorld, quietFalse]
  have hEnd1 : (if isHit (perceptAt (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
      (riggedDelayedHitAgent two isHit)
      (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) 9)
      then (1 : ℚ) else 0) = 1 := by
    have hSt : stateAt (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
        (riggedDelayedHitAgent two isHit)
        (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) 9 =
        ⟨1, (4, 0), ⟨4, by decide⟩⟩ := by
      have hStep := stateAt_add (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
        (riggedDelayedHitAgent two isHit)
        (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) 5 4
      have hPer5 : stateAt (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
          (riggedDelayedHitAgent two isHit)
          (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign) 5 =
          slotStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign 1 :=
        campaign_period (family := hitCodeDoors quiet hit 4) (length := 4) (slots := 1)
          (assignment := constZeroAssign) (riggedDelayedHitAgent two isHit) 1
      have hC := congrArg Prod.fst
        (campaign_loop (family := hitCodeDoors quiet hit 4) (length := 4) (slots := 1)
          (assignment := constZeroAssign) ((riggedDelayedHitAgent two isHit).resume true)
          1 4 (Nat.le_refl 4))
      rw [show (9 : ℕ) = 5 + 4 from rfl, hStep, hPer5, hMem5]
      exact hC.trans (by rw [hLTrue]; rfl)
    unfold perceptAt
    rw [hSt]
    simp [campaign, hitCodeDoors, hitCodeWorld, hitTrue]
  rw [(hitCodeDoors_worldStreamSum_split quiet hit isHit quietFalse _).1,
    (hitCodeDoors_worldStreamSum_split quiet hit isHit quietFalse _).2]
  exact ⟨by dsimp only; rw [hEnd0, hEnd1, zero_add], by dsimp only; exact hEnd1⟩

def closedEnum_riggedStationaryBigCampaign (two : 2 ≤ interface.actions.word.toNat)
    (quiet hit : Percept interface) (isHit : Percept interface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    StationaryBigCampaign interface (closedEnumRiggedArch two isHit)
      ⟨1, 0, 1⟩ ⟨2, 0, 1⟩ defaultShareDenom 4 1 1 5 10 where
  family := hitCodeDoors quiet hit 4
  goals := hitCodeDoorsGoals quiet hit 4
  cover := 1
  pay := fun p => if isHit p then 1 else 0
  assignments := [constZeroAssign]
  assignmentsDistinct := List.nodup_singleton _
  concealed :=
    { reference := codeWorld interface quiet
      origin := (0, 0)
      conceals := hitCodeDoors_conceals quiet hit (by decide)
      covered := hitCodeDoors_covered quiet hit 4
      feasible := hitCodeDoors_feasible two quiet hit (by decide)
      members := Finset.univ
      distinct := hitCodeDoors_distinct two quiet hit (by decide)
      large := by rw [Finset.card_univ, Fintype.card_fin]; decide
      smallShare := by
        refine ⟨by decide, ?_, ?_⟩
        · rw [Finset.card_univ, Fintype.card_fin]; decide
        · rw [Finset.card_univ, Fintype.card_fin]; unfold defaultShareDenom; decide }
  beyond :=
    { reference := codeWorld interface quiet
      origin := (0, 0)
      conceals := hitCodeDoors_conceals quiet hit (by decide)
      cover := 1
      covered := hitCodeDoors_covered quiet hit 4
      members := Finset.univ
      distinct := hitCodeDoors_distinct two quiet hit (by decide)
      beyond := by rw [Finset.card_univ, Fintype.card_fin]; decide
      feasible := fun target _ => hitCodeDoors_feasible two quiet hit (by decide) target }
  gap :=
    { looser := ⟨by decide, Nat.le_refl 0, Nat.le_refl 1⟩
      monotone := fun _ _ _ order fits => fits.mono order
      strictlyBetter := by
        refine ⟨riggedFourStateZeroAgent two,
          ⟨riggedFourStateZeroAgent_memoryWithin_two two, .fourStateHit, rfl,
            Nat.le_refl 0, Nat.le_refl 1⟩, ?_⟩
        intro bounded ⟨hMem, code, hEq, _, _⟩
        have hLHS := classStreamSum_campaign_singleton (hitCodeDoors quiet hit 4) 4 1
          constZeroAssign (fun p => if isHit p then (1 : ℚ) else 0) bounded 0 10
        have hRHS := classStreamSum_campaign_singleton (hitCodeDoors quiet hit 4) 4 1
          constZeroAssign (fun p => if isHit p then (1 : ℚ) else 0)
          (riggedFourStateZeroAgent two) 0 10
        refine hLHS.trans_lt (lt_of_lt_of_eq ?_ hRHS.symm)
        rw [hitCodeDoors_fourStateZero_score two quiet hit isHit quietFalse hitTrue]
        cases code with
        | miss =>
          rw [← hEq]
          change worldStreamSum _ _ _ (constActionAgent two true) 0 10 < 2
          rw [(hitCodeDoors_constOne_scores two quiet hit isHit quietFalse hitTrue).1]
          decide
        | delayed =>
          rw [← hEq]
          change worldStreamSum _ _ _ (riggedDelayedHitAgent two isHit) 0 10 < 2
          rw [(hitCodeDoors_delayed_scores two quiet hit isHit quietFalse hitTrue).1]
          decide
        | fourStateHit =>
          rw [← hEq] at hMem
          exact absurd hMem (riggedFourStateZeroAgent_not_memoryWithin_one two) }
  neverFinished :=
    { beforeHorizon := by decide
      continuing := by
        refine ⟨riggedDelayedHitAgent two isHit,
          ⟨riggedDelayedHitAgent_memoryWithin two isHit, .delayed, rfl,
            Nat.le_refl 0, Nat.le_refl 1⟩, ?_⟩
        intro rival ⟨hMem, code, hEq, _, _⟩ hFroz
        have hLHS := classStreamSum_campaign_singleton (hitCodeDoors quiet hit 4) 4 1
          constZeroAssign (fun p => if isHit p then (1 : ℚ) else 0) rival 5 10
        have hRHS := classStreamSum_campaign_singleton (hitCodeDoors quiet hit 4) 4 1
          constZeroAssign (fun p => if isHit p then (1 : ℚ) else 0)
          (riggedDelayedHitAgent two isHit) 5 10
        refine hLHS.trans_lt (lt_of_lt_of_eq ?_ hRHS.symm)
        rw [(hitCodeDoors_delayed_scores two quiet hit isHit quietFalse hitTrue).2]
        cases code with
        | miss =>
          rw [← hEq]
          change worldStreamSum _ _ _ (constActionAgent two true) 5 10 < 1
          rw [(hitCodeDoors_constOne_scores two quiet hit isHit quietFalse hitTrue).2]
          decide
        | delayed =>
          rw [← hEq] at hFroz
          exact absurd (hFroz constZeroAssign)
            (riggedDelayedHitAgent_not_freezes two quiet hit isHit quietFalse hitTrue _)
        | fourStateHit =>
          rw [← hEq] at hMem
          exact absurd hMem (riggedFourStateZeroAgent_not_memoryWithin_one two) }

theorem closedEnum_stationaryBigCampaign_refutes_open
    (two : 2 ≤ interface.actions.word.toNat)
    (quiet hit : Percept interface) (isHit : Percept interface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    let c := closedEnum_riggedStationaryBigCampaign two quiet hit isHit quietFalse hitTrue
    Nonempty (StationaryBigCampaign interface (closedEnumRiggedArch two isHit)
      ⟨1, 0, 1⟩ ⟨2, 0, 1⟩ defaultShareDenom 4 1 1 5 10) ∧
    (∀ tight loose : ℕ,
      ¬ ResourceGap (· ≤ ·) (fun width agent => MemoryWithin agent width)
        (fun agent => classStreamSum (campaignClass c.family 4 1) c.assignments c.pay agent 0 10)
        tight loose) ∧
    (∀ bound : ℕ,
      ¬ NeverFinished (campaignClass c.family 4 1)
        (fun width agent => MemoryWithin agent width)
        (fun startStep agent =>
          classStreamSum (campaignClass c.family 4 1) c.assignments c.pay agent startStep 10)
        bound 5 10) := by
  intro c
  refine ⟨⟨c⟩, ?_, ?_⟩
  · intro tight loose hGap
    obtain ⟨agent, _, hBeats⟩ := hGap.strictlyBetter
    have hLt := hBeats (constActionAgent two false) (constActionAgent_memoryWithin two false tight)
    have hLHS := classStreamSum_campaign_singleton (hitCodeDoors quiet hit 4) 4 1
      constZeroAssign (fun p => if isHit p then (1 : ℚ) else 0) (constActionAgent two false) 0 10
    have hRHS := classStreamSum_campaign_singleton (hitCodeDoors quiet hit 4) 4 1
      constZeroAssign (fun p => if isHit p then (1 : ℚ) else 0) agent 0 10
    have hW : worldStreamSum (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
        (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
        (fun p => if isHit p then (1 : ℚ) else 0) (constActionAgent two false) 0 10 <
      worldStreamSum (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
        (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
        (fun p => if isHit p then (1 : ℚ) else 0) agent 0 10 :=
      hLHS.symm.trans_lt (hLt.trans_eq hRHS)
    rw [(hitCodeDoors_constZero_scores two quiet hit isHit quietFalse hitTrue).1] at hW
    have hLe := hitCodeDoors_worldStreamSum_le_two quiet hit isHit quietFalse agent
    exact absurd (lt_of_lt_of_le hW hLe) (lt_irrefl _)
  · intro bound hNever
    obtain ⟨learner, _, hBeats⟩ := hNever.continuing
    have hLt := hBeats (constActionAgent two false) (constActionAgent_memoryWithin two false bound)
      ((constActionAgent_experienceFree two false).freezesOnClass _ 5)
    have hLHS := classStreamSum_campaign_singleton (hitCodeDoors quiet hit 4) 4 1
      constZeroAssign (fun p => if isHit p then (1 : ℚ) else 0) (constActionAgent two false) 5 10
    have hRHS := classStreamSum_campaign_singleton (hitCodeDoors quiet hit 4) 4 1
      constZeroAssign (fun p => if isHit p then (1 : ℚ) else 0) learner 5 10
    have hW : worldStreamSum (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
        (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
        (fun p => if isHit p then (1 : ℚ) else 0) (constActionAgent two false) 5 10 <
      worldStreamSum (campaign (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
        (campaignStart (hitCodeDoors quiet hit 4) 4 1 constZeroAssign)
        (fun p => if isHit p then (1 : ℚ) else 0) learner 5 10 :=
      hLHS.symm.trans_lt (hLt.trans_eq hRHS)
    rw [(hitCodeDoors_constZero_scores two quiet hit isHit quietFalse hitTrue).2] at hW
    have hLe := hitCodeDoors_worldStreamSum_post_le_one quiet hit isHit quietFalse learner
    exact absurd (lt_of_lt_of_le hW hLe) (lt_irrefl _)

end AcornVerif.Kernel
