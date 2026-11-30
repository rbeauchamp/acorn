module

public import AcornVerif.Campaign
public import Mathlib.Data.Fintype.BigOperators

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

end AcornVerif.Kernel
