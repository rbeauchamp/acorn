module

public import AcornContractsVerif.Perceiving

@[expose] public section

namespace AcornVerif.Kernel
open Acorn.Features

variable {interface : Interface}

abbrev WorldClass.side (family : WorldClass interface) {Situation : Type}
    (situation : family.Index → Situation) (here : Situation) : WorldClass interface where
  Index := {index : family.Index // situation index = here}
  world := fun index => family.world index.val
  start := fun index => family.start index.val

def sideOf {family : WorldClass interface} (goals : family.Goals) {Situation : Type}
    (situation : family.Index → Situation) (here : Situation) :
    (family.side situation here).Goals :=
  fun index => goals index.val

structure SituatedClass (family : WorldClass interface) (goals : family.Goals) (length : ℕ)
    (Situation : Type) [Fintype Situation] where
  situation : family.Index → Situation
  reference : Situation → World interface
  origin : (here : Situation) → (reference here).State
  conceals : ∀ here, Conceals (family.side situation here) (sideOf goals situation here)
    (reference here) (origin here)
  cover : Situation → ℕ
  covered : ∀ here, Covered (family.side situation here)
    (visitGoals (sideOf goals situation here) length) (cover here)
  members : Finset family.Index
  distinct : DistinctMembers family goals length members
  eachConcealed : ∀ here, (∃ i ∈ members, situation i = here) →
    ∃ s : Finset family.Index, s ⊆ members ∧ (∀ i ∈ s, situation i = here) ∧ cover here < s.card
  large : ∑ here, cover here < members.card

theorem SituatedClass.need {family : WorldClass interface} {goals : family.Goals} {length : ℕ}
    {Situation : Type} [Fintype Situation]
    (situated : SituatedClass family goals length Situation) {agent : Agent interface}
    (free : ExperienceFree agent) (visit : ℕ) (solved : Finset family.Index)
    (each : ∀ index ∈ solved, SolvesOnVisit family goals length agent visit index) :
    solved.card ≤ ∑ here, situated.cover here := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := situated.situation) (t := Finset.univ)
    (fun index _ => Finset.mem_univ _)]
  refine Finset.sum_le_sum (fun here _ => ?_)
  rw [← Finset.card_subtype]
  exact visits_need (situated.conceals here) (situated.covered here) free visit
    (solved.subtype fun index => situated.situation index = here)
    (fun index member => each index.val (Finset.mem_subtype.mp member))

theorem not_situated_of_blindSolvable {family : WorldClass interface} {goals : family.Goals}
    {length : ℕ} {Situation : Type} [Fintype Situation] (actions : ℕ → Act interface)
    (solves : ∀ index, (visitGoals goals length index).MetBy (family.start index) actions) :
    IsEmpty (SituatedClass family goals length Situation) :=
  ⟨fun situated => by
    classical
    have few : situated.members.card ≤ ∑ here, situated.cover here := by
      rw [Finset.card_eq_sum_card_fiberwise (f := situated.situation) (t := Finset.univ)
        (fun index _ => Finset.mem_univ _)]
      refine Finset.sum_le_sum (fun here _ => ?_)
      rw [← Finset.card_subtype]
      exact situated.covered here actions
        (situated.members.subtype fun index => situated.situation index = here)
        (fun index _ => solves index.val)
    exact absurd situated.large (Nat.not_lt.mpr few)⟩

def ConcealedClass.situated {family : WorldClass interface} {goals : family.Goals}
    {length bound : ℕ} (concealed : ConcealedClass family goals length bound) :
    SituatedClass family goals length Unit where
  situation := fun _ => ()
  reference := fun _ => concealed.reference
  origin := fun _ => concealed.origin
  conceals := fun _ index actions time unmet => concealed.conceals index.val actions time unmet
  cover := fun _ => bound
  covered := by
    intro _ actions solved each
    have all := concealed.covered actions (solved.map ⟨Subtype.val, Subtype.val_injective⟩)
      (fun index member => by
        obtain ⟨inside, chosen, rfl⟩ := Finset.mem_map.mp member
        exact each inside chosen)
    rwa [Finset.card_map] at all
  members := concealed.members
  distinct := concealed.distinct
  eachConcealed := fun here _ =>
    ⟨concealed.members, Finset.Subset.rfl, fun _ _ => Subsingleton.elim _ _, concealed.large⟩
  large := by simpa using concealed.large

structure ObservableSituatedClass (family : WorldClass interface) (goals : family.Goals)
    (length : ℕ) (Situation : Type) [Fintype Situation] extends
    SituatedClass family goals length Situation where
  feasible : ∀ index ∈ members, Feasible (visitGoals goals length index) (family.start index)
  distinguishable : ∀ first second : Situation, first ≠ second →
    ∃ (actions : ℕ → Act interface) (time : ℕ), time ≤ length ∧
      (reference first).percept (path (reference first) (origin first) actions time) ≠
        (reference second).percept (path (reference second) (origin second) actions time)

def ConcealedClass.observableSituated {family : WorldClass interface} {goals : family.Goals}
    {length bound : ℕ} (concealed : ConcealedClass family goals length bound) :
    ObservableSituatedClass family goals length Unit where
  toSituatedClass := concealed.situated
  feasible := fun index _ => concealed.feasible index
  distinguishable := fun first second differ =>
    absurd (Subsingleton.elim first second) differ

private theorem percept_path_eq {first second : World interface} (sameWorld : first = second)
    {startFirst : first.State} {startSecond : second.State}
    (sameOrigin : HEq startFirst startSecond)
    (actions : ℕ → Act interface) (time : ℕ) :
    first.percept (path first startFirst actions time) =
      second.percept (path second startSecond actions time) := by
  cases sameWorld
  cases eq_of_heq sameOrigin
  rfl

theorem not_observableSituated_of_sameReference {family : WorldClass interface}
    {goals : family.Goals} {length : ℕ} {Situation : Type} [Fintype Situation]
    (situated : ObservableSituatedClass family goals length Situation)
    {first second : Situation} (differ : first ≠ second)
    (sameWorld : situated.reference first = situated.reference second)
    (sameOrigin : HEq (situated.origin first) (situated.origin second)) : False := by
  obtain ⟨actions, time, -, apart⟩ := situated.distinguishable first second differ
  exact apart (percept_path_eq sameWorld sameOrigin actions time)

structure SmallShareSituatedClass (family : WorldClass interface) (goals : family.Goals)
    (length denom : ℕ) (Situation : Type) [Fintype Situation] extends
    ObservableSituatedClass family goals length Situation where
  smallShare : SmallShare denom (∑ here, cover here) members.card

def SmallShareConcealedClass.smallShareSituated {family : WorldClass interface}
    {goals : family.Goals} {length bound denom : ℕ}
    (concealed : SmallShareConcealedClass family goals length bound denom) :
    SmallShareSituatedClass family goals length denom Unit where
  toObservableSituatedClass := concealed.toConcealedClass.observableSituated
  smallShare := by simpa [ConcealedClass.observableSituated, ConcealedClass.situated] using
    concealed.smallShare

theorem not_smallShareSituated_of_gt {family : WorldClass interface} {goals : family.Goals}
    {length denom : ℕ} {Situation : Type} [Fintype Situation]
    (situated : SituatedClass family goals length Situation)
    (over : situated.members.card < denom * ∑ here, situated.cover here) :
    ¬ SmallShare denom (∑ here, situated.cover here) situated.members.card :=
  not_smallShare_of_gt over

end AcornVerif.Kernel
