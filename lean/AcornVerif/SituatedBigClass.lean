module

public import AcornVerif.SituatedClass
public import AcornVerif.MissionVisits

@[expose] public section

namespace AcornVerif.SituatedBigClass
open Acorn.Features AcornVerif.Kernel AcornVerif.MissionVisits
open AcornVerif.Intent

variable {interface : Interface}

theorem situated_visits_frozen_bound
    {family : WorldClass interface} {goals : family.Goals}
    {length horizon lapses : ℕ} {Situation : Type} [Fintype Situation]
    {pay : Percept interface → ℚ}
    {met : (index : family.Index) → (family.world index).State → Bool}
    {counted : List family.Index} {agent : Agent interface}
    (situated : SituatedClass family goals length Situation)
    (stated : PaysAtGoals family goals pay met) (distinct : counted.Nodup)
    (other : WorldInterface.Agent (Percept interface) (Act interface))
    (frozen : Postcondition.KeepsNothing other) (attempt : ℕ) :
    (visitsTrial family length horizon lapses pay met counted agent).solvedCount other attempt ≤
      ∑ here, situated.cover here := by
  classical
  have each : ∀ index ∈ (counted.filter fun index =>
        (visitsTrial family length horizon lapses pay met counted agent).solves other index
          attempt).toFinset,
      SolvesOnVisit family goals length (kernelAgent pay other) attempt index :=
    fun index inside =>
      (solves_iff family goals length horizon lapses pay met counted agent stated other index
          attempt).mp
        (List.mem_filter.mp (List.mem_toFinset.mp inside)).2
  have few := situated.need (keepsNothing_experienceFree pay other frozen) attempt _ each
  have card := List.toFinset_card_of_nodup (distinct.filter fun index : family.Index =>
    (visitsTrial family length horizon lapses pay met counted agent).solves other index attempt)
  exact le_trans (le_of_eq card.symm) few

theorem smallShareSituated_visits_frozenShareAtMost
    {family : WorldClass interface} {goals : family.Goals}
    {length horizon lapses denom : ℕ} {Situation : Type} [Fintype Situation]
    {pay : Percept interface → ℚ}
    {met : (index : family.Index) → (family.world index).State → Bool}
    {counted : List family.Index} {agent : Agent interface}
    (situated : SmallShareSituatedClass family goals length denom Situation)
    (stated : PaysAtGoals family goals pay met) (distinct : counted.Nodup)
    (enough : situated.members.card ≤ counted.length) :
    (BigClass.frozenShareAtMost denom).holds
      (visitsTrial family length horizon lapses pay met counted agent) :=
  ⟨situated.smallShare.1, Nat.lt_of_lt_of_le situated.smallShare.2.1 enough,
    ∑ here, situated.cover here, le_trans situated.smallShare.2.2 enough,
    fun other frozen attempt =>
      situated_visits_frozen_bound situated.toSituatedClass stated distinct other frozen attempt⟩

theorem situated_visits_goalsConcealed_situation
    {family : WorldClass interface} {goals : family.Goals}
    {length horizon lapses : ℕ} {Situation : Type} [Fintype Situation]
    {pay : Percept interface → ℚ}
    {met : (index : family.Index) → (family.world index).State → Bool}
    {counted : List family.Index} {agent : Agent interface}
    (situated : SituatedClass family goals length Situation)
    (stated : PaysAtGoals family goals pay met) (here : Situation) :
    ∃ R : Postcondition.Member (Percept interface) (Act interface),
      ∀ (other : WorldInterface.Agent (Percept interface) (Act interface))
        (index : family.Index) (time : ℕ),
        situated.situation index = here →
        (∀ u, u ≤ time →
          ((visitsTrial family length horizon lapses pay met counted agent).member index).goal
            ((visitsTrial family length horizon lapses pay met counted agent).stateAt other
              index u) = false) →
        BigClass.given
            ((visitsTrial family length horizon lapses pay met counted agent).member index)
            other time =
          BigClass.given R other time := by
  let sideFamily := family.side situated.situation here
  let sideGoals := sideOf goals situated.situation here
  have sideStated : PaysAtGoals sideFamily sideGoals pay (fun index => met index.1) :=
    ⟨fun index state => stated.reads index.1 state,
      fun index state action => stated.pays index.1 state action,
      fun index => stated.quiet index.1⟩
  obtain ⟨R, hR⟩ := visits_goalsConcealed sideFamily sideGoals length horizon lapses pay
    (fun index => met index.1) [] agent sideStated (situated.conceals here)
  refine ⟨R, fun other index time inHere unmet => ?_⟩
  exact hR other ⟨index, inHere⟩ time unmet

theorem smallShareSituated_visits_four_clauses_and_situated_concealed
    {family : WorldClass interface} {goals : family.Goals}
    {length horizon lapses denom : ℕ} {Situation : Type} [Fintype Situation]
    {pay : Percept interface → ℚ}
    {met : (index : family.Index) → (family.world index).State → Bool}
    {counted : List family.Index} {agent : Agent interface}
    (situated : SmallShareSituatedClass family goals length denom Situation)
    (stated : PaysAtGoals family goals pay met)
    (allFeasible : ∀ index, Feasible (visitGoals goals length index) (family.start index))
    (distinct : counted.Nodup) (enough : situated.members.card ≤ counted.length) :
    BigClass.goalsReachable.holds
        (visitsTrial family length horizon lapses pay met counted agent) ∧
      (∀ here : Situation,
        ∃ R : Postcondition.Member (Percept interface) (Act interface),
          ∀ (other : WorldInterface.Agent (Percept interface) (Act interface))
            (index : family.Index) (time : ℕ),
            situated.situation index = here →
            (∀ u, u ≤ time →
              ((visitsTrial family length horizon lapses pay met counted agent).member index).goal
                ((visitsTrial family length horizon lapses pay met counted agent).stateAt other
                  index u) = false) →
            BigClass.given
                ((visitsTrial family length horizon lapses pay met counted agent).member index)
                other time =
              BigClass.given R other time) ∧
      (BigClass.frozenShareAtMost denom).holds
        (visitsTrial family length horizon lapses pay met counted agent) ∧
      BigClass.successShows.holds
        (visitsTrial family length horizon lapses pay met counted agent) ∧
      BigClass.attemptsRecur.holds
        (visitsTrial family length horizon lapses pay met counted agent) :=
  ⟨visits_goalsReachable family goals length horizon lapses pay met counted agent stated
      allFeasible,
    fun here => situated_visits_goalsConcealed_situation situated.toSituatedClass stated here,
    smallShareSituated_visits_frozenShareAtMost situated stated distinct enough,
    visits_successShows family goals length horizon lapses pay met counted agent stated,
    visits_attemptsRecur family length horizon lapses pay met counted agent⟩

theorem smallShareSituated_visits_meets_bigClassWithShare_of_subsingleton
    {family : WorldClass interface} {goals : family.Goals}
    {length horizon lapses denom : ℕ} {Situation : Type} [Fintype Situation]
    [Subsingleton Situation] [Nonempty Situation]
    {pay : Percept interface → ℚ}
    {met : (index : family.Index) → (family.world index).State → Bool}
    {counted : List family.Index} {agent : Agent interface}
    (situated : SmallShareSituatedClass family goals length denom Situation)
    (stated : PaysAtGoals family goals pay met)
    (allFeasible : ∀ index, Feasible (visitGoals goals length index) (family.start index))
    (distinct : counted.Nodup) (enough : situated.members.card ≤ counted.length) :
    (BigClass.bigClassWithShare denom).Meets
      (visitsTrial family length horizon lapses pay met counted agent) := by
  obtain ⟨hReach, hSitConc, hShare, hShows, hRecur⟩ :=
    smallShareSituated_visits_four_clauses_and_situated_concealed situated stated allFeasible
      distinct enough
  obtain ⟨only⟩ := ‹Nonempty Situation›
  obtain ⟨R, hR⟩ := hSitConc only
  refine BigClass.bigClassWithShare_meets.mpr ⟨hReach, ⟨R, ?_⟩, hShare, hShows, hRecur⟩
  intro other index time unmet
  exact hR other index time (Subsingleton.elim (situated.situation index) only) unmet

private theorem visits_visitScript_state (world : World interface) (start : world.State)
    (length : ℕ) (actions : ℕ → Act interface) (time : ℕ) (within : time ≤ length) :
    stateAt (visits world start length) (visitScript interface length actions)
        (visitStart world start length) time =
      (path world start actions time, ⟨time, Nat.lt_succ_of_le within⟩) := by
  have hloop := congrArg Prod.fst
    (visits_loop world start length (visitScript interface length actions) time within)
  refine hloop.trans ?_
  refine Prod.ext ?_ rfl
  change stateAt world (visitScript interface length actions) start time = _
  rw [stateAt_eq_path]
  exact path_congr world start _ actions time (fun step before =>
    visitScript_actionAt world start length actions step
      (Nat.le_of_lt (Nat.lt_of_lt_of_le before within)))

theorem situated_not_goalsConcealed_of_distinguishable_unmet
    {family : WorldClass interface} {goals : family.Goals}
    {length horizon lapses : ℕ} {Situation : Type} [Fintype Situation]
    {pay : Percept interface → ℚ}
    {met : (index : family.Index) → (family.world index).State → Bool}
    {counted : List family.Index} {agent : Agent interface}
    (situated : SituatedClass family goals length Situation)
    (stated : PaysAtGoals family goals pay met)
    {first second : Situation} {indexFirst indexSecond : family.Index}
    (inFirst : situated.situation indexFirst = first)
    (inSecond : situated.situation indexSecond = second)
    (actions : ℕ → Act interface) (time : ℕ) (within : time ≤ length)
    (apart :
      (situated.reference first).percept
          (path (situated.reference first) (situated.origin first) actions time) ≠
        (situated.reference second).percept
          (path (situated.reference second) (situated.origin second) actions time))
    (unmetFirst : ∀ earlier, 1 ≤ earlier → earlier ≤ time →
      ¬ (goals indexFirst).satisfied
        (path (family.world indexFirst) (family.start indexFirst) actions earlier))
    (unmetSecond : ∀ earlier, 1 ≤ earlier → earlier ≤ time →
      ¬ (goals indexSecond).satisfied
        (path (family.world indexSecond) (family.start indexSecond) actions earlier)) :
    ¬ BigClass.goalsConcealed.holds
      (visitsTrial family length horizon lapses pay met counted agent) := by
  rintro ⟨R, hConc⟩
  let runner := recordAgent (visitScript interface length actions)
  have hUnmet : ∀ (index : family.Index),
      (∀ earlier, 1 ≤ earlier → earlier ≤ time →
        ¬ (goals index).satisfied
            (path (family.world index) (family.start index) actions earlier)) →
      ∀ u, u ≤ time →
        ((visitsTrial family length horizon lapses pay met counted agent).member index).goal
          ((visitsTrial family length horizon lapses pay met counted agent).stateAt runner
            index u) = false := by
    intro index hU u hu
    rw [goal_eq, kernelAgent_recordAgent,
      visits_visitScript_state (family.world index) (family.start index) length actions u
        (Nat.le_trans hu within)]
    cases u with
    | zero => rfl
    | succ u' =>
      have hfalse : met index (path (family.world index) (family.start index) actions (u' + 1)) =
          false :=
        Bool.eq_false_iff.mpr fun htrue =>
          hU (u' + 1) (Nat.succ_pos u') hu ((stated.reads index _).mp htrue)
      simp [hfalse]
  have hGivenEq :=
    (hConc runner indexFirst time (hUnmet indexFirst unmetFirst)).trans
      (hConc runner indexSecond time (hUnmet indexSecond unmetSecond)).symm
  have hObsEq :
      (BigClass.given
          (visitMember (family.world indexFirst) (family.start indexFirst) length pay
            (met indexFirst))
          runner time).1 =
        (BigClass.given
          (visitMember (family.world indexSecond) (family.start indexSecond) length pay
            (met indexSecond))
          runner time).1 :=
    congrArg Prod.fst hGivenEq
  rw [given_eq, given_eq, kernelAgent_recordAgent, visits_percept, visits_percept,
    visits_visitScript_state (family.world indexFirst) (family.start indexFirst) length actions
      time within,
    visits_visitScript_state (family.world indexSecond) (family.start indexSecond) length actions
      time within] at hObsEq
  have hRef1 := situated.conceals first ⟨indexFirst, inFirst⟩ actions time unmetFirst
  have hRef2 := situated.conceals second ⟨indexSecond, inSecond⟩ actions time unmetSecond
  exact apart (hRef1.symm.trans (hObsEq.trans hRef2))

theorem situated_not_goalsConcealed_of_distinguishable_zero
    {family : WorldClass interface} {goals : family.Goals}
    {length horizon lapses : ℕ} {Situation : Type} [Fintype Situation]
    {pay : Percept interface → ℚ}
    {met : (index : family.Index) → (family.world index).State → Bool}
    {counted : List family.Index} {agent : Agent interface}
    (situated : SituatedClass family goals length Situation)
    (stated : PaysAtGoals family goals pay met)
    {first second : Situation} {indexFirst indexSecond : family.Index}
    (inFirst : situated.situation indexFirst = first)
    (inSecond : situated.situation indexSecond = second)
    (action0 : Act interface)
    (apart :
      (situated.reference first).percept (situated.origin first) ≠
        (situated.reference second).percept (situated.origin second)) :
    ¬ BigClass.goalsConcealed.holds
      (visitsTrial family length horizon lapses pay met counted agent) :=
  situated_not_goalsConcealed_of_distinguishable_unmet situated stated inFirst inSecond
    (fun _ => action0) 0 (Nat.zero_le length) apart
    (fun earlier low high => absurd (Nat.le_trans low high) (by decide))
    (fun earlier low high => absurd (Nat.le_trans low high) (by decide))

theorem situated_not_bigClassWithShare_of_distinguishable_zero
    {family : WorldClass interface} {goals : family.Goals}
    {length horizon lapses denom : ℕ} {Situation : Type} [Fintype Situation]
    {pay : Percept interface → ℚ}
    {met : (index : family.Index) → (family.world index).State → Bool}
    {counted : List family.Index} {agent : Agent interface}
    (situated : SituatedClass family goals length Situation)
    (stated : PaysAtGoals family goals pay met)
    {first second : Situation} {indexFirst indexSecond : family.Index}
    (inFirst : situated.situation indexFirst = first)
    (inSecond : situated.situation indexSecond = second)
    (action0 : Act interface)
    (apart :
      (situated.reference first).percept (situated.origin first) ≠
        (situated.reference second).percept (situated.origin second)) :
    ¬ (BigClass.bigClassWithShare denom).Meets
      (visitsTrial family length horizon lapses pay met counted agent) :=
  fun hMeets =>
    situated_not_goalsConcealed_of_distinguishable_zero situated stated inFirst inSecond action0
      apart (BigClass.bigClassWithShare_meets.mp hMeets).2.1

end AcornVerif.SituatedBigClass
