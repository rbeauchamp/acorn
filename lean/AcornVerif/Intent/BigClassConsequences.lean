module

public import AcornVerif.Intent.BigClass
public import AcornVerif.Intent.PostconditionConsequences

@[expose] public section

namespace AcornVerif.Intent.BigClass

open LeanIntent WorldInterface Postcondition

theorem reads_class (w : Trial) (A : Agent w.Obs w.Act) (f : List Rat → Rat)
    (horizon lapses : Nat) :
    bigClass.Meets { w with agent := A, total := f, horizon := horizon, lapses := lapses } ↔
      bigClass.Meets w := by
  rw [bigClass_meets, bigClass_meets]
  exact Iff.rfl

theorem reads_class_withShare (denom : Nat) (w : Trial) (A : Agent w.Obs w.Act)
    (f : List Rat → Rat) (horizon lapses : Nat) :
    (bigClassWithShare denom).Meets
        { w with agent := A, total := f, horizon := horizon, lapses := lapses } ↔
      (bigClassWithShare denom).Meets w := by
  rw [bigClassWithShare_meets, bigClassWithShare_meets]
  exact Iff.rfl

theorem reads_class10 (w : Trial) (A : Agent w.Obs w.Act) (f : List Rat → Rat)
    (horizon lapses : Nat) :
    bigClass10.Meets { w with agent := A, total := f, horizon := horizon, lapses := lapses } ↔
      bigClass10.Meets w :=
  reads_class_withShare 10 w A f horizon lapses

def noFrozenAgentSolvesAll : Consequence Trial :=
  ⟨"no agent that keeps nothing of its experience solves every counted member on an attempt",
    .entailment, fun w =>
    ∀ B : Agent w.Obs w.Act, KeepsNothing B → ∀ n, w.solvedCount B n < w.counted.length⟩

theorem noFrozenAgentSolvesAll_holds : noFrozenAgentSolvesAll.HoldsOf bigClass :=
  fun _ hw B hB n =>
    let ⟨_, hk, h⟩ := (bigClass_meets.mp hw).2.2.1
    Nat.lt_of_le_of_lt (h B hB n) hk

def hasCountedMember : Consequence Trial :=
  ⟨"the class counts at least one member", .entailment, fun w => w.counted ≠ []⟩

theorem hasCountedMember_holds : hasCountedMember.HoldsOf bigClass := by
  intro w hw he
  obtain ⟨k, hk, _⟩ := (bigClass_meets.mp hw).2.2.1
  rw [he] at hk
  exact Nat.not_lt_zero k hk

def script {Obs Act : Type} (R : Member Obs Act) (A : Agent Obs Act) : Agent Obs Act where
  Memory := Nat
  initial := 0
  act := fun t _ => ((A.act (R.run A t).2 (given R A t)).1, t + 1)

theorem script_keepsNothing {Obs Act : Type} (R : Member Obs Act) (A : Agent Obs Act) :
    KeepsNothing (script R A) :=
  fun _ _ _ => rfl

theorem script_memory {Obs Act : Type} (R : Member Obs Act) (A : Agent Obs Act)
    (M : Member Obs Act) : ∀ t, (M.run (script R A) t).2 = t
  | 0 => rfl
  | t + 1 => congrArg (· + 1) (script_memory R A M t)

theorem script_follows {Obs Act : Type} (R M : Member Obs Act) (A : Agent Obs Act)
    (hM : ∀ t, (∀ u, u ≤ t → M.goal (M.run A u).1 = false) → given M A t = given R A t) :
    ∀ t, (∀ u, u < t → M.goal (M.run A u).1 = false) →
      (M.run (script R A) t).1 = (M.run A t).1 ∧ (M.run A t).2 = (R.run A t).2
  | 0, _ => ⟨rfl, rfl⟩
  | t + 1, h => by
    obtain ⟨ihs, ihm⟩ := script_follows R M A hM t (fun u hu => h u (Nat.lt_succ_of_lt hu))
    have hg : given M A t = given R A t := hM t (fun u hu => h u (Nat.lt_succ_of_le hu))
    have hmem := script_memory R A M t
    refine ⟨?_, ?_⟩
    · show M.step (M.run (script R A) t).1
          ((script R A).act (M.run (script R A) t).2
            (M.observe (M.run (script R A) t).1, M.reward (M.run (script R A) t).1)).1 =
        M.step (M.run A t).1 (A.act (M.run A t).2 (given M A t)).1
      rw [hmem, ihs, ihm, hg]
      rfl
    · show (A.act (M.run A t).2 (given M A t)).2 = (A.act (R.run A t).2 (given R A t)).2
      rw [ihm, hg]

theorem script_meets {Obs Act : Type} (R M : Member Obs Act) (A : Agent Obs Act)
    (hM : ∀ t, (∀ u, u ≤ t → M.goal (M.run A u).1 = false) → given M A t = given R A t)
    (t : Nat) :
    M.goal (M.run A t).1 = true →
      ∃ t', t' ≤ t ∧ M.goal (M.run (script R A) t').1 = true := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    rcases Classical.em (∀ u, u < t → M.goal (M.run A u).1 = false) with hall | hall
    · exact ⟨t, Nat.le_refl t, by rw [(script_follows R M A hM t hall).1]; exact ht⟩
    · have hex : ∃ u, u < t ∧ M.goal (M.run A u).1 = true := by
        apply Classical.byContradiction
        intro hne
        apply hall
        intro u hu
        cases hgu : M.goal (M.run A u).1
        · rfl
        · exact absurd ⟨u, hu, hgu⟩ hne
      obtain ⟨u, hu, hgu⟩ := hex
      obtain ⟨t', ht', hg'⟩ := ih u hu hgu
      exact ⟨t', Nat.le_trans ht' (Nat.le_of_lt hu), hg'⟩

theorem solves_first_iff (w : Trial) (A : Agent w.Obs w.Act) (i : w.Index) :
    w.solves A i 0 = true ↔
      ∃ t, t < w.length ∧ (w.member i).goal (w.stateAt A i t) = true := by
  simp only [Trial.solves, Trial.attemptTimes, List.any_eq_true, List.mem_map, List.mem_range,
    Nat.mul_zero, Nat.zero_add]
  constructor
  · intro ⟨t, ⟨k, hk, hkt⟩, hg⟩
    exact ⟨t, hkt ▸ hk, hg⟩
  · intro ⟨t, ht, hg⟩
    exact ⟨t, ⟨t, ht, rfl⟩, hg⟩

theorem filter_length_mono {α : Type} (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length
  | [] => Nat.le_refl _
  | x :: l => by
    have ih := filter_length_mono p q h l
    cases hp : p x
    · cases hq : q x <;> simp only [List.filter, hp, hq, List.length_cons] <;> omega
    · have hq := h x hp
      simp only [List.filter, hp, hq, List.length_cons]
      omega

def firstAttemptSmall : Consequence Trial :=
  ⟨"on its first attempt, every agent solves at most a number of the counted members that is \
    smaller than their count", .entailment, fun w =>
    ∃ k, k < w.counted.length ∧ ∀ A : Agent w.Obs w.Act, w.solvedCount A 0 ≤ k⟩

theorem firstAttemptSmall_holds : firstAttemptSmall.HoldsOf bigClass := by
  intro w hw
  obtain ⟨_, ⟨R, hR⟩, ⟨k, hk, hfrozen⟩, _, _⟩ := bigClass_meets.mp hw
  refine ⟨k, hk, fun A => Nat.le_trans ?_ (hfrozen (script R A) (script_keepsNothing R A) 0)⟩
  show (w.counted.filter fun i => w.solves A i 0).length ≤
    (w.counted.filter fun i => w.solves (script R A) i 0).length
  apply filter_length_mono
  intro i hi
  obtain ⟨t, ht, hg⟩ := (solves_first_iff w A i).mp hi
  obtain ⟨t', ht', hg'⟩ := script_meets R (w.member i) A (fun t h => hR A i t h) t hg
  exact (solves_first_iff w (script R A) i).mpr ⟨t', Nat.lt_of_le_of_lt ht' ht, hg'⟩

theorem unreachable_fails : ¬ bigClass.Meets unreachable := fun h => by
  obtain ⟨acts, _, hg⟩ := (bigClass_meets.mp h).1 finder true 0
  have hf : false = true := hg
  exact Bool.noConfusion hf

def rulesOutUnreachableGoals : Consequence Trial :=
  ⟨"the trial unreachable, whose members' goals no state meets, is ruled out", .entailment,
    fun w => w ≠ unreachable⟩

theorem rulesOutUnreachableGoals_holds : rulesOutUnreachableGoals.HoldsOf bigClass :=
  fun _ hw he => unreachable_fails (he ▸ hw)

theorem revealing_fails : ¬ bigClass.Meets revealing := fun h => by
  obtain ⟨R, hR⟩ := (bigClass_meets.mp h).2.1
  have e := (hR finder true 0 (fun u hu => by cases Nat.le_zero.mp hu; rfl)).trans
    (hR finder false 0 (fun u hu => by cases Nat.le_zero.mp hu; rfl)).symm
  have e' : some true = some false := congrArg Prod.fst e
  exact absurd e' (by decide)

def rulesOutShownGoals : Consequence Trial :=
  ⟨"the trial revealing, whose members show their door before it is tried, is ruled out",
    .entailment, fun w => w ≠ revealing⟩

theorem rulesOutShownGoals_holds : rulesOutShownGoals.HoldsOf bigClass :=
  fun _ hw he => revealing_fails (he ▸ hw)

theorem sameDoor_fails : ¬ bigClass.Meets sameDoor := fun h => by
  obtain ⟨k, hk, hf⟩ := (bigClass_meets.mp h).2.2.1
  have h2 : sameDoor.solvedCount (always true) 0 ≤ k :=
    hf (always true) (always_keepsNothing true) 0
  have hk' : k < 2 := hk
  have h3 : sameDoor.solvedCount (always true) 0 = 2 := by decide
  omega

def rulesOutOneAnswer : Consequence Trial :=
  ⟨"the trial sameDoor, whose members are all solved by trying one door, is ruled out",
    .entailment, fun w => w ≠ sameDoor⟩

theorem rulesOutOneAnswer_holds : rulesOutOneAnswer.HoldsOf bigClass :=
  fun _ hw he => sameDoor_fails (he ▸ hw)

theorem hidden_fails : ¬ bigClass.Meets hidden := fun h => by
  obtain ⟨signal, hs⟩ := (bigClass_meets.mp h).2.2.2.1
  have h1 : signal (some false, 0) = true := hs (always true) true 1
  have h2 : signal (some false, 0) = false := hs (always true) false 1
  exact Bool.noConfusion (h1.symm.trans h2)

def rulesOutHiddenSuccess : Consequence Trial :=
  ⟨"the trial hidden, whose members show and pay the same whether or not their goal is met, is \
    ruled out", .entailment, fun w => w ≠ hidden⟩

theorem rulesOutHiddenSuccess_holds : rulesOutHiddenSuccess.HoldsOf bigClass :=
  fun _ hw he => hidden_fails (he ▸ hw)

theorem stuck_fails : ¬ bigClass.Meets stuck := fun h => by
  have e : Door.miss = Door.ask := (bigClass_meets.mp h).2.2.2.2 finder true 1
  exact absurd e (by decide)

def rulesOutNoRecurrence : Consequence Trial :=
  ⟨"the trial stuck, whose members never return to the state they start in, is ruled out",
    .entailment, fun w => w ≠ stuck⟩

theorem rulesOutNoRecurrence_holds : rulesOutNoRecurrence.HoldsOf bigClass :=
  fun _ hw he => stuck_fails (he ▸ hw)

def agentMayKeepNothing : Consequence Trial :=
  ⟨"a class may meet these conditions whatever its agent, even one that keeps nothing of its \
    experience", .possibility, fun w => KeepsNothing w.agent⟩

theorem agentMayKeepNothing_holds : agentMayKeepNothing.HoldsOf bigClass :=
  ⟨fixed, doors_big List.sum 1 (always true), always_keepsNothing true⟩

theorem frozenShareSmall_of_postcondition {w : Trial} (h : postcondition.Meets w) :
    frozenShareSmall.holds w := by
  obtain ⟨n, -, hn⟩ := solvesMoreInTime_holds w h
  have hle : w.solvedCount w.agent n ≤ w.counted.length := List.length_filter_le _ _
  have hpos := hn (shell w.agent) (shell_keepsNothing _) 0
  refine ⟨w.solvedCount w.agent n - 1, by omega, fun B hB k => ?_⟩
  have hlt := hn B hB k
  omega

theorem sameProblem_of_big {w : Trial} (hb : bigClass.Meets w) (i : w.Index) (n k : Nat) :
    w.SameProblem i n k :=
  ((bigClass_meets.mp hb).2.2.2.2 w.agent i k).trans
    ((bigClass_meets.mp hb).2.2.2.2 w.agent i n).symm

theorem retention_unconditional {w : Trial} (hb : bigClass.Meets w) (hk : keepsSolving.holds w)
    (i : w.Index) :
    ∃ lapsed : List Nat, lapsed.length ≤ w.lapses ∧ ∀ n n', n ≤ n' → n' < w.horizon →
      w.solves w.agent i n = true → n' ∉ lapsed → w.solves w.agent i n' = true := by
  obtain ⟨lapsed, few, keeps⟩ := hk i
  exact ⟨lapsed, few, fun n n' hle before hs out =>
    keeps n n' hle before (fun k _ _ => sameProblem_of_big hb i n k) hs out⟩

theorem advantage_solved_again {w : Trial} (hb : bigClass.Meets w)
    (hp : postcondition.Meets w) :
    ∃ n, (∀ B, KeepsNothing B → ∀ k, w.classReward B k < w.classReward w.agent n) ∧
      ∀ i, w.solves w.agent i n = true →
        ∃ n', n < n' ∧ n' < w.horizon ∧ w.solves w.agent i n' = true := by
  obtain ⟨n, more, again⟩ := advantageSolvedAgain_holds w hp
  exact ⟨n, more, fun i solved => again i solved fun k _ => sameProblem_of_big hb i n k⟩

def Served (w : Trial) : Prop :=
  ∃ A : Agent w.Obs w.Act, postcondition.Meets { w with agent := A }

theorem doors_served (total : List Rat → Rat) (pay : Rat) (X : Agent (Option Bool) Bool)
    (h : Fair total pay) : Served (doors total pay X) :=
  ⟨finder, doors_finder_meets total pay h⟩

theorem doors_fails_bigClass10 (total : List Rat → Rat) (pay : Rat)
    (X : Agent (Option Bool) Bool) :
    ¬ bigClass10.Meets (doors total pay X) := by
  intro h
  obtain ⟨_, _, ⟨_, _, k, hMul, hBound⟩, _, _⟩ := bigClassWithShare_meets.mp h
  have hLen : (doors total pay X).counted.length = 2 := rfl
  rw [hLen] at hMul
  have hOne : (doors total pay X).solvedCount (always (Obs := Option Bool) true) 0 = 1 :=
    (doors_solvedCount total pay X (always true) 0).trans
      (by rw [doors_solves, doors_solves]; rfl)
  have hLe := hBound (always (Obs := Option Bool) true) (always_keepsNothing true) 0
  omega

def noFrozenSolvesMoreThanTenth : Consequence Trial :=
  ⟨"no agent that keeps nothing of its experience solves more than a tenth of the counted members \
    on an attempt", .entailment, fun w =>
    ∀ B : Agent w.Obs w.Act, KeepsNothing B → ∀ n, 10 * w.solvedCount B n ≤ w.counted.length⟩

theorem noFrozenSolvesMoreThanTenth_holds :
    noFrozenSolvesMoreThanTenth.HoldsOf bigClass10 := by
  intro w hw B hB n
  obtain ⟨_, _, k, hMul, hBound⟩ := (bigClassWithShare_meets.mp hw).2.2.1
  exact Nat.le_trans (Nat.mul_le_mul_left 10 (hBound B hB n)) hMul

def firstAttemptAtMostTenth : Consequence Trial :=
  ⟨"on its first attempt, every agent solves at most a tenth of the counted members", .entailment,
    fun w => ∀ A : Agent w.Obs w.Act, 10 * w.solvedCount A 0 ≤ w.counted.length⟩

theorem firstAttemptAtMostTenth_holds :
    firstAttemptAtMostTenth.HoldsOf bigClass10 := by
  intro w hw A
  obtain ⟨_, ⟨R, hR⟩, ⟨_, _, k, hMul, hfrozen⟩, _, _⟩ := bigClassWithShare_meets.mp hw
  have hLe : w.solvedCount A 0 ≤ w.solvedCount (script R A) 0 := by
    show (w.counted.filter fun i => w.solves A i 0).length ≤
      (w.counted.filter fun i => w.solves (script R A) i 0).length
    apply filter_length_mono
    intro i hi
    obtain ⟨t, ht, hg⟩ := (solves_first_iff w A i).mp hi
    obtain ⟨t', ht', hg'⟩ := script_meets R (w.member i) A (fun t h => hR A i t h) t hg
    exact (solves_first_iff w (script R A) i).mpr ⟨t', Nat.lt_of_le_of_lt ht' ht, hg'⟩
  exact Nat.le_trans (Nat.mul_le_mul_left 10 (Nat.le_trans hLe
    (hfrozen (script R A) (script_keepsNothing R A) 0))) hMul

theorem noFrozenAgentSolvesAll_holds10 : noFrozenAgentSolvesAll.HoldsOf bigClass10 :=
  fun w hw => noFrozenAgentSolvesAll_holds w (bigClassWithShare_implies_bigClass hw)

theorem hasCountedMember_holds10 : hasCountedMember.HoldsOf bigClass10 :=
  fun w hw => hasCountedMember_holds w (bigClassWithShare_implies_bigClass hw)

theorem rulesOutUnreachableGoals_holds10 : rulesOutUnreachableGoals.HoldsOf bigClass10 :=
  fun w hw => rulesOutUnreachableGoals_holds w (bigClassWithShare_implies_bigClass hw)

theorem rulesOutShownGoals_holds10 : rulesOutShownGoals.HoldsOf bigClass10 :=
  fun w hw => rulesOutShownGoals_holds w (bigClassWithShare_implies_bigClass hw)

theorem rulesOutOneAnswer_holds10 : rulesOutOneAnswer.HoldsOf bigClass10 :=
  fun w hw => rulesOutOneAnswer_holds w (bigClassWithShare_implies_bigClass hw)

theorem rulesOutHiddenSuccess_holds10 : rulesOutHiddenSuccess.HoldsOf bigClass10 :=
  fun w hw => rulesOutHiddenSuccess_holds w (bigClassWithShare_implies_bigClass hw)

theorem rulesOutNoRecurrence_holds10 : rulesOutNoRecurrence.HoldsOf bigClass10 :=
  fun w hw => rulesOutNoRecurrence_holds w (bigClassWithShare_implies_bigClass hw)

def rulesOutTwoDoors : Consequence Trial :=
  ⟨"the trial base, a two-door class where an experience-free agent solves half the counted \
    members, is ruled out", .entailment, fun w => w ≠ Postcondition.base⟩

theorem rulesOutTwoDoors_holds10 : rulesOutTwoDoors.HoldsOf bigClass10 := by
  intro _ hw he
  subst he
  exact doors_fails_bigClass10 List.sum 1 finder hw

theorem agentMayKeepNothing_holds10 : agentMayKeepNothing.HoldsOf bigClass10 :=
  ⟨tenDoors List.sum 1, tenDoors_meets_bigClass10 List.sum 1, always_keepsNothing tenZero⟩

def bigClass10Explained : Explanation bigClass10 where
  shape :=
    { requires := "Nothing of its own: the subject is one Trial bundling a world class, its \
        counted member list, attempt length, reward aggregator, horizon, lapse allowance, and \
        agent, declared a plain value."
      rulesOut := "Nothing of its own."
      allows := "Any Trial value that meets all five properties."
      freedom := "Two trials meeting the record may differ in everything the properties leave \
        open: the observation, action, and index types, the members, counted list, attempt \
        length, reward aggregator, horizon, lapse allowance, and agent." }
  dom := []
  props := [
    { requires := "For every agent, every member of the class, and every attempt number, there is \
        a sequence of fewer than attempt-length actions that reaches a goal state of that member \
        from the state that attempt starts in."
      rulesOut := "A class containing any member whose goal cannot be reached within one attempt \
        from an attempt start state."
      allows := "Any reachable goal structure, whether deterministic search or multi-step \
        trajectories within the attempt length."
      freedom := "Which action sequence reaches each goal and how many steps under the attempt \
        length it takes." },
    { requires := "There is one reference world over the class's observation and action types such \
        that, for every agent, member, and time up to which that member's goal has not yet been \
        met, the member gives the agent the exact same observation and reward as that reference \
        world."
      rulesOut := "A class whose members leak which member the agent is in before the goal is \
        first met."
      allows := "Any shared pre-goal observation and reward dynamics, and arbitrary divergence \
        between members once a goal has been met."
      freedom := "What the shared reference world shows and what happens after a member's goal is \
        reached." },
    { requires := "The denominator is at least two, the counted member list is nonempty, and there \
        is an integer bound k with 10 * k at most the counted member count such that on every \
        attempt every agent that keeps nothing of its experience solves at most k counted \
        members."
      rulesOut := "Empty counted lists and classes where an experience-free agent can solve more \
        than a tenth (10%) of the counted members on some attempt, including two-door (50%) and \
        cued-door classes."
      allows := "Any concealed class with at least ten counted members where no experience-free \
        agent solves more than one-tenth of them on any attempt."
      freedom := "How small the share is below 10% and how many counted members the class holds." },
    { requires := "There is one fixed boolean reading of observation-and-reward pairs that equals \
        every member's goal predicate at every step of every agent's run."
      rulesOut := "A class whose members hide whether their goal was met behind identical \
        observation and reward pairs."
      allows := "Reading goal satisfaction from the observation, from the reward, or from both \
        together."
      freedom := "Which observation-and-reward pairs encode goal satisfaction." },
    { requires := "For every agent, every member, and every attempt number, the attempt begins in \
        that member's start state."
      rulesOut := "A class whose members fail to return to their start state at attempt \
        boundaries."
      allows := "Any internal dynamics during an attempt as long as every attempt boundary \
        returns to the member's start state while the agent's memory carries across."
      freedom := "How the world transitions within each attempt." }]
  vocab := [
    { requires := "The agent's next memory never depends on the observation or reward it receives."
      rulesOut := "Any agent whose memory update reads its observation or reward."
      allows := "Stateless or clocked open-loop agents whose actions may still read the current \
        percept."
      freedom := "None of its own: it is a definition the properties are written in." },
    { requires := "At the given time of the agent's run in the given member, that member's goal \
        predicate returns true."
      rulesOut := "Steps where the member's goal predicate is false."
      allows := "Any step where the member's goal predicate is true."
      freedom := "None of its own: it is a definition the properties are written in." }]
  restatement := .confirmed (.of "owner")
  consequences := [
    ⟨noFrozenSolvesMoreThanTenth, noFrozenSolvesMoreThanTenth_holds,
      { requires := "On every attempt, every agent that keeps nothing of its experience solves at \
          most a tenth of the counted members (10 * solvedCount ≤ counted.length)."
        rulesOut := "Any experience-free agent solving more than 10% of the counted members."
        allows := "Nothing more."
        freedom := "How far below 10% the experience-free solved count falls." }, .derived⟩,
    ⟨firstAttemptAtMostTenth, firstAttemptAtMostTenth_holds,
      { requires := "On its first attempt, every agent—even a learning agent—solves at most a \
          tenth of the counted members, because concealment forces first-attempt runs before a \
          goal hit to follow the reference-world script."
        rulesOut := "Any class where a learning agent can solve more than 10% of the counted \
          members on attempt zero before seeing any goal."
        allows := "Nothing more."
        freedom := "How well a learning agent performs on later attempts after learning." },
      .derived⟩,
    ⟨noFrozenAgentSolvesAll, noFrozenAgentSolvesAll_holds10,
      { requires := "On every attempt, no experience-free agent solves every counted member."
        rulesOut := "Classes solvable in one attempt by a fixed or experience-free policy."
        allows := "Nothing more."
        freedom := "Nothing of its own." }, .derived⟩,
    ⟨hasCountedMember, hasCountedMember_holds10,
      { requires := "The counted member list is nonempty."
        rulesOut := "Vacuous empty counted lists."
        allows := "Any nonempty counted list meeting the 10% small-share bound."
        freedom := "How many counted members the class has." }, .derived⟩,
    ⟨rulesOutUnreachableGoals, rulesOutUnreachableGoals_holds10,
      { requires := "The trial unreachable, whose members' goals no state satisfies, does not \
          meet the record."
        rulesOut := "That trial; tenDoors meets the record (tenDoors_meets_bigClass10)."
        allows := "Nothing more."
        freedom := "Everything except being that trial." }, .derived⟩,
    ⟨rulesOutShownGoals, rulesOutShownGoals_holds10,
      { requires := "The trial revealing, whose members show their secret door at start before it \
          is tried, does not meet the record."
        rulesOut := "That trial; tenDoors meets the record (tenDoors_meets_bigClass10)."
        allows := "Nothing more."
        freedom := "Everything except being that trial." }, .derived⟩,
    ⟨rulesOutOneAnswer, rulesOutOneAnswer_holds10,
      { requires := "The trial sameDoor, whose members are all solved by one door choice, does \
          not meet the record."
        rulesOut := "That trial; tenDoors meets the record (tenDoors_meets_bigClass10)."
        allows := "Nothing more."
        freedom := "Everything except being that trial." }, .derived⟩,
    ⟨rulesOutHiddenSuccess, rulesOutHiddenSuccess_holds10,
      { requires := "The trial hidden, whose members emit identical observation and reward whether \
          or not their goal is met, does not meet the record."
        rulesOut := "That trial; tenDoors meets the record (tenDoors_meets_bigClass10)."
        allows := "Nothing more."
        freedom := "Everything except being that trial." }, .derived⟩,
    ⟨rulesOutNoRecurrence, rulesOutNoRecurrence_holds10,
      { requires := "The trial stuck, whose members never return to their start state, does not \
          meet the record."
        rulesOut := "That trial; tenDoors meets the record (tenDoors_meets_bigClass10)."
        allows := "Nothing more."
        freedom := "Everything except being that trial." }, .derived⟩,
    ⟨rulesOutTwoDoors, rulesOutTwoDoors_holds10,
      { requires := "The two-door trial base, where an experience-free agent solves 1 of 2 (50%) \
          counted members, does not meet bigClass10."
        rulesOut := "That two-door class; tenDoors at 1 of 10 (10%) meets the record \
          (tenDoors_meets_bigClass10)."
        allows := "Nothing more."
        freedom := "Everything except being that trial." }, .derived⟩,
    ⟨agentMayKeepNothing, agentMayKeepNothing_holds10,
      { requires := "Nothing more: some trial meeting bigClass10 has an experience-free agent \
          (tenDoors_meets_bigClass10)."
        rulesOut := "Nothing."
        allows := "Separating world-class preconditions from agent postconditions."
        freedom := "Which agent is bundled into the Trial." }, .derived⟩]

end AcornVerif.Intent.BigClass
