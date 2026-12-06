module

public import AcornVerif.Intent.BigClassConsequences
public import AcornVerif.Intent.BigClassBlindReading

@[expose] public section

namespace AcornVerif.Intent.BigClass.Compare

open LeanIntent WorldInterface Postcondition AcornVerif.Intent.BigClass
open AcornVerif.Intent.BigClass.BlindReading

theorem bigClass10Blind_meets {w : Trial} :
    bigClass10Blind.Meets w ↔
      Feasible w ∧ Concealed w ∧ SmallShare10 w ∧ SuccessShows w ∧ RecurringAttempts w := by
  constructor
  · intro hm
    have h := hm.2
    exact ⟨h _ (.head _),
      h _ (.tail _ (.head _)),
      h _ (.tail _ (.tail _ (.head _))),
      h _ (.tail _ (.tail _ (.tail _ (.head _)))),
      h _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))⟩
  · intro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨(fun _ hd => nomatch hd), fun p hp => ?_⟩
    simp only [bigClass10Blind, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

theorem goalsReachable_implies_feasible {w : Trial} (h : goalsReachable.holds w) :
    Feasible w := fun i => h w.agent i 0

theorem feasible_and_recurring_implies_goalsReachable {w : Trial}
    (hF : Feasible w) (hR : RecurringAttempts w) : goalsReachable.holds w := by
  intro A i n
  rw [hR i A n]
  exact hF i

def trapDoor : Member (Option Bool) Bool where
  State := Door
  start := .ask
  observe := fun
    | .ask => none
    | .hit => some true
    | .miss => some false
  reward := fun _ => 0
  step := fun
    | .ask, true => .hit
    | _, _ => .miss
  goal := fun
    | .hit => true
    | _ => false

def trapAfterFirst : Trial where
  Obs := Option Bool
  Act := Bool
  Index := Unit
  member := fun _ => trapDoor
  counted := [()]
  length := 2
  total := List.sum
  horizon := 2
  lapses := 0
  agent := always false

theorem trapAfterFirst_feasible_not_goalsReachable :
    Feasible trapAfterFirst ∧ ¬ goalsReachable.holds trapAfterFirst := by
  refine ⟨fun _ => ⟨[true], Nat.lt_succ_self 1, rfl⟩, fun h => ?_⟩
  obtain ⟨acts, _, hg⟩ := h (always false) () 1
  have hMiss : ∀ l : List Bool, afterActions trapDoor Door.miss l = Door.miss := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih => exact ih
  change trapDoor.goal (afterActions trapDoor Door.miss acts) = true at hg
  rw [hMiss acts] at hg
  exact Bool.noConfusion hg

theorem goalsConcealed_implies_concealed {w : Trial} (h : goalsConcealed.holds w) :
    Concealed w := by
  obtain ⟨R, hR⟩ := h
  intro i j A t hi hj
  exact (hR A i t hi).trans (hR A j t hj).symm

def UnmetAlong (w : Trial) (i : w.Index) (acts : List w.Act) : Prop :=
  ∀ k, k ≤ acts.length →
    (w.member i).goal (afterActions (w.member i) (w.member i).start (acts.take k)) = false

def replayScript {Obs Act : Type} (a₀ : Act) (acts : List Act) : Agent Obs Act where
  Memory := Nat
  initial := 0
  act := fun t _ => (acts.getD t a₀, t + 1)

theorem replayScript_memory {Obs Act : Type} (M : Member Obs Act) (a₀ : Act) (acts : List Act) :
    ∀ t, (M.run (replayScript a₀ acts) t).2 = t
  | 0 => rfl
  | t + 1 => congrArg (· + 1) (replayScript_memory M a₀ acts t)

theorem afterActions_append {Obs Act : Type} (M : Member Obs Act) (s : M.State)
    (l₁ l₂ : List Act) :
    afterActions M s (l₁ ++ l₂) = afterActions M (afterActions M s l₁) l₂ :=
  List.foldl_append

theorem replayScript_state {Obs Act : Type} (M : Member Obs Act) (a₀ : Act) (acts : List Act) :
    ∀ k, k ≤ acts.length →
      (M.run (replayScript a₀ acts) k).1 = afterActions M M.start (acts.take k)
  | 0, _ => rfl
  | k + 1, hk => by
    have hkLt : k < acts.length := Nat.lt_of_succ_le hk
    have ih := replayScript_state M a₀ acts k (Nat.le_of_lt hkLt)
    have hMem := replayScript_memory M a₀ acts k
    have hTake : acts.take (k + 1) = acts.take k ++ [acts[k]'hkLt] :=
      List.take_succ_eq_append_getElem hkLt
    have hGetD : acts.getD k a₀ = acts[k]'hkLt := by
      simp [List.getD, List.getElem?_eq_getElem hkLt]
    rw [hTake, afterActions_append]
    change M.step (M.run (replayScript a₀ acts) k).1
        ((replayScript a₀ acts).act (M.run (replayScript a₀ acts) k).2 _).1 =
      M.step (afterActions M M.start (acts.take k)) (acts[k]'hkLt)
    rw [ih, hMem]
    change M.step (afterActions M M.start (acts.take k)) (acts.getD k a₀) = _
    rw [hGetD]

def actionTrace {Obs Act : Type} (M : Member Obs Act) (A : Agent Obs Act) : Nat → List Act
  | 0 => []
  | t + 1 => actionTrace M A t ++ [(A.act (M.run A t).2 (given M A t)).1]

theorem actionTrace_length {Obs Act : Type} (M : Member Obs Act) (A : Agent Obs Act) :
    ∀ t, (actionTrace M A t).length = t
  | 0 => rfl
  | t + 1 => by
    simp [actionTrace, actionTrace_length M A t]

theorem actionTrace_take {Obs Act : Type} (M : Member Obs Act) (A : Agent Obs Act) :
    ∀ t k, k ≤ t → (actionTrace M A t).take k = actionTrace M A k
  | 0, k, hk => by
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    rfl
  | t + 1, k, hk => by
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact List.take_of_length_le (by rw [actionTrace_length]; exact Nat.le_refl _)
    · have hle : k ≤ t := Nat.le_of_lt_succ hlt
      have hlen : k ≤ (actionTrace M A t).length := by
        rw [actionTrace_length]
        exact hle
      simp only [actionTrace, List.take_append_of_le_length hlen]
      exact actionTrace_take M A t k hle

theorem afterActions_actionTrace {Obs Act : Type} (M : Member Obs Act) (A : Agent Obs Act) :
    ∀ t, afterActions M M.start (actionTrace M A t) = (M.run A t).1
  | 0 => rfl
  | t + 1 => by
    simp only [actionTrace, afterActions_append, afterActions_actionTrace M A t]
    rfl

theorem concealed_implies_goalsConcealed {w : Trial} (hPos : 0 < w.counted.length)
    (hC : Concealed w) : goalsConcealed.holds w := by
  let i₀ : w.Index := w.counted[0]'hPos
  let o₀ : w.Obs := (w.member i₀).observe (w.member i₀).start
  let a₀ : w.Act := (w.agent.act w.agent.initial (o₀, 0)).1
  let pick : List w.Act → w.Obs × Rat := fun acts =>
    @dite _ (∃ i : w.Index, UnmetAlong w i acts) (Classical.propDecidable _)
      (fun h =>
        let j := Classical.choose h
        ((w.member j).observe (afterActions (w.member j) (w.member j).start acts),
          (w.member j).reward (afterActions (w.member j) (w.member j).start acts)))
      (fun _ => (o₀, 0))
  have hPick : ∀ (i : w.Index) (acts : List w.Act), UnmetAlong w i acts →
      pick acts =
        ((w.member i).observe (afterActions (w.member i) (w.member i).start acts),
          (w.member i).reward (afterActions (w.member i) (w.member i).start acts)) := by
    intro i acts hUi
    have hEx : ∃ j : w.Index, UnmetAlong w j acts := ⟨i, hUi⟩
    have hPickEq : pick acts =
        ((w.member (Classical.choose hEx)).observe
            (afterActions (w.member (Classical.choose hEx))
              (w.member (Classical.choose hEx)).start acts),
          (w.member (Classical.choose hEx)).reward
            (afterActions (w.member (Classical.choose hEx))
              (w.member (Classical.choose hEx)).start acts)) := by
      simp only [pick, hEx, ↓reduceDIte]
    rw [hPickEq]
    let j := Classical.choose hEx
    have hUj : UnmetAlong w j acts := Classical.choose_spec hEx
    let S := replayScript (Obs := w.Obs) a₀ acts
    have hUnmetI : GoalUnmetThrough w S i acts.length := by
      intro s hs
      show (w.member i).goal ((w.member i).run S s).1 = false
      rw [replayScript_state (w.member i) a₀ acts s hs]
      exact hUi s hs
    have hUnmetJ : GoalUnmetThrough w S j acts.length := by
      intro s hs
      show (w.member j).goal ((w.member j).run S s).1 = false
      rw [replayScript_state (w.member j) a₀ acts s hs]
      exact hUj s hs
    have hEq := hC j i S acts.length hUnmetJ hUnmetI
    have hSI : ((w.member i).run S acts.length).1 =
        afterActions (w.member i) (w.member i).start acts := by
      rw [replayScript_state (w.member i) a₀ acts acts.length (Nat.le_refl _), List.take_length]
    have hSJ : ((w.member j).run S acts.length).1 =
        afterActions (w.member j) (w.member j).start acts := by
      rw [replayScript_state (w.member j) a₀ acts acts.length (Nat.le_refl _), List.take_length]
    unfold perceives Trial.stateAt at hEq
    rw [hSI, hSJ] at hEq
    exact hEq
  let R : Member w.Obs w.Act :=
    { State := List w.Act
      start := []
      observe := fun acts => (pick acts).1
      reward := fun acts => (pick acts).2
      step := fun acts a => acts ++ [a]
      goal := fun _ => false }
  refine ⟨R, fun A i t hUnmet => ?_⟩
  have hMain : ∀ u, (∀ s, s ≤ u → (w.member i).goal (w.stateAt A i s) = false) →
      (R.run A u).1 = actionTrace (w.member i) A u ∧
      (R.run A u).2 = ((w.member i).run A u).2 ∧
      given (w.member i) A u = given R A u := by
    intro u
    induction u with
    | zero =>
      intro hu
      have hU0 : UnmetAlong w i [] := by
        intro k hk
        have hk0 : k = 0 := Nat.le_zero.mp hk
        subst hk0
        exact hu 0 (Nat.le_refl 0)
      refine ⟨rfl, rfl, ?_⟩
      change ((w.member i).observe (w.member i).start, (w.member i).reward (w.member i).start) =
        ((pick []).1, (pick []).2)
      rw [hPick i [] hU0]
      rfl
    | succ u ih =>
      intro hu
      obtain ⟨ihS, ihM, ihG⟩ := ih (fun s hs => hu s (Nat.le_succ_of_le hs))
      have hStep1 : (R.run A (u + 1)).1 = actionTrace (w.member i) A (u + 1) := by
        change (R.run A u).1 ++ [(A.act (R.run A u).2 (given R A u)).1] =
          actionTrace (w.member i) A u ++ [(A.act ((w.member i).run A u).2 (given (w.member i) A u)).1]
        rw [ihS, ihM, ihG]
      have hStep2 : (R.run A (u + 1)).2 = ((w.member i).run A (u + 1)).2 := by
        change (A.act (R.run A u).2 (given R A u)).2 =
          (A.act ((w.member i).run A u).2 (given (w.member i) A u)).2
        rw [ihM, ihG]
      have hUnmetTrace : UnmetAlong w i (actionTrace (w.member i) A (u + 1)) := by
        intro k hk
        rw [actionTrace_length] at hk
        rw [actionTrace_take (w.member i) A (u + 1) k hk, afterActions_actionTrace]
        exact hu k hk
      refine ⟨hStep1, hStep2, ?_⟩
      change ((w.member i).observe ((w.member i).run A (u + 1)).1,
          (w.member i).reward ((w.member i).run A (u + 1)).1) =
        ((pick (R.run A (u + 1)).1).1, (pick (R.run A (u + 1)).1).2)
      rw [hStep1, hPick i (actionTrace (w.member i) A (u + 1)) hUnmetTrace,
        afterActions_actionTrace]
  exact (hMain t hUnmet).2.2

def emptyObsTrial : Trial where
  Obs := Empty
  Act := Unit
  Index := Empty
  member := fun i => nomatch i
  counted := []
  length := 1
  total := List.sum
  horizon := 1
  lapses := 0
  agent := { Memory := Unit, initial := (), act := fun _ o => nomatch o.1 }

theorem emptyObsTrial_concealed_not_goalsConcealed :
    Concealed emptyObsTrial ∧ ¬ goalsConcealed.holds emptyObsTrial :=
  ⟨(fun i => nomatch i), fun ⟨R, _⟩ => nomatch (R.observe R.start)⟩

theorem frozenShareSmall10_iff_smallShare10 {w : Trial} :
    frozenShareSmall10.holds w ↔ SmallShare10 w := by
  constructor
  · intro ⟨_, hPos, k, hMul, hBound⟩
    exact ⟨hPos, k, hMul, hBound⟩
  · intro ⟨hPos, k, hMul, hBound⟩
    exact ⟨by decide, hPos, k, hMul, hBound⟩

theorem successShows_iff {w : Trial} :
    successShows.holds w ↔ SuccessShows w := by
  constructor
  · intro ⟨signal, h⟩
    exact ⟨signal, fun i A t => h A i t⟩
  · intro ⟨read, h⟩
    exact ⟨read, fun A i t => h i A t⟩

theorem attemptsRecur_iff {w : Trial} :
    attemptsRecur.holds w ↔ RecurringAttempts w := by
  constructor
  · intro h i A n
    exact h A i n
  · intro h A i n
    exact h i A n

theorem mine_implies_theirs (w : Trial) (h : bigClass10.Meets w) :
    bigClass10Blind.Meets w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := bigClassWithShare_meets.mp h
  exact bigClass10Blind_meets.mpr
    ⟨goalsReachable_implies_feasible h1,
      goalsConcealed_implies_concealed h2,
      frozenShareSmall10_iff_smallShare10.mp h3,
      successShows_iff.mp h4,
      attemptsRecur_iff.mp h5⟩

theorem theirs_implies_mine (w : Trial) (h : bigClass10Blind.Meets w) :
    bigClass10.Meets w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := bigClass10Blind_meets.mp h
  exact bigClassWithShare_meets.mpr
    ⟨feasible_and_recurring_implies_goalsReachable h1 h5,
      concealed_implies_goalsConcealed h3.1 h2,
      frozenShareSmall10_iff_smallShare10.mpr h3,
      successShows_iff.mpr h4,
      attemptsRecur_iff.mpr h5⟩

theorem meets_iff (w : Trial) :
    bigClass10.Meets w ↔ bigClass10Blind.Meets w :=
  ⟨mine_implies_theirs w, theirs_implies_mine w⟩

theorem fulfilled_iff (w : Trial) :
    bigClass10.Fulfilled w ↔ bigClass10Blind.Fulfilled w := by
  constructor
  · intro h _
    exact (mine_implies_theirs w ⟨(fun _ hd => nomatch hd), h (fun _ hd => nomatch hd)⟩).2
  · intro h _
    exact (theirs_implies_mine w ⟨(fun _ hd => nomatch hd), h (fun _ hd => nomatch hd)⟩).2

end AcornVerif.Intent.BigClass.Compare
