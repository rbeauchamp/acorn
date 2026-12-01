module

public import AcornVerif.Intent.Postcondition

@[expose] public section

namespace AcornVerif.Intent.BigClass

open LeanIntent WorldInterface Postcondition

def afterActions {Obs Act : Type} (M : Member Obs Act) (s : M.State) (acts : List Act) : M.State :=
  acts.foldl M.step s

def given {Obs Act : Type} (M : Member Obs Act) (A : Agent Obs Act) (t : Nat) : Obs × Rat :=
  (M.observe (M.run A t).1, M.reward (M.run A t).1)

def goalsReachable : Clause Trial :=
  ⟨"every member's goal can be reached within an attempt from the state the attempt starts in",
    fun w =>
    ∀ (A : Agent w.Obs w.Act) (i : w.Index) (n : Nat),
      ∃ acts : List w.Act, acts.length < w.length ∧
        (w.member i).goal
          (afterActions (w.member i) (w.stateAt A i (w.length * n)) acts) = true⟩

def goalsConcealed : Clause Trial :=
  ⟨"until a member's goal is first met, the member gives every agent what one reference world \
    gives it", fun w =>
    ∃ R : Member w.Obs w.Act, ∀ (A : Agent w.Obs w.Act) (i : w.Index) (t : Nat),
      (∀ u, u ≤ t → (w.member i).goal (w.stateAt A i u) = false) →
        given (w.member i) A t = given R A t⟩

def frozenShareSmall : Clause Trial :=
  ⟨"on every attempt, an agent that keeps nothing of its experience solves at most a number of \
    the counted members that is smaller than their count", fun w =>
    ∃ k, k < w.counted.length ∧
      ∀ B : Agent w.Obs w.Act, KeepsNothing B → ∀ n, w.solvedCount B n ≤ k⟩

def successShows : Clause Trial :=
  ⟨"one reading of what a member gives an agent says, at every time, whether the member's goal \
    is met then", fun w =>
    ∃ signal : w.Obs × Rat → Bool, ∀ (A : Agent w.Obs w.Act) (i : w.Index) (t : Nat),
      signal (given (w.member i) A t) = (w.member i).goal (w.stateAt A i t)⟩

def attemptsRecur : Clause Trial :=
  ⟨"every attempt of every agent's run in a member starts from the state the member's world \
    starts in", fun w =>
    ∀ (A : Agent w.Obs w.Act) (i : w.Index) (n : Nat),
      w.stateAt A i (w.length * n) = (w.member i).start⟩

abbrev Moment : Type 1 :=
  (w : Trial) × Agent w.Obs w.Act × w.Index × Nat

def bigClass : IntentRecord Trial where
  shape := .value _
  dom := []
  props := [goalsReachable, goalsConcealed, frozenShareSmall, successShows, attemptsRecur]
  vocab := [
    ⟨"the agent keeps nothing of its experience", Entrant, fun c => KeepsNothing c.2⟩,
    ⟨"the member's goal is met at the time", Moment,
      fun c => (c.1.member c.2.2.1).goal (c.1.stateAt c.2.1 c.2.2.1 c.2.2.2) = true⟩]

theorem bigClass_meets {w : Trial} :
    bigClass.Meets w ↔
      goalsReachable.holds w ∧ goalsConcealed.holds w ∧ frozenShareSmall.holds w ∧
        successShows.holds w ∧ attemptsRecur.holds w := by
  constructor
  · intro hm
    have h := hm.2
    exact ⟨h _ (by simp [bigClass]), h _ (by simp [bigClass]), h _ (by simp [bigClass]),
      h _ (by simp [bigClass]), h _ (by simp [bigClass])⟩
  · intro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨(fun d hd => nomatch hd), fun p hp => ?_⟩
    simp only [bigClass, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

def wall : Member (Option Bool) Bool where
  State := Door
  start := .ask
  observe := fun
    | .ask => none
    | .hit => some true
    | .miss => some false
  reward := fun _ => 0
  step := fun
    | .ask, _ => .miss
    | _, _ => .ask
  goal := fun _ => false

theorem door_next_wall (pay : Rat) (b : Bool) (A : Agent (Option Bool) Bool) (c : Door × A.Memory)
    (h : (door pay b).goal c.1 = false)
    (h' : (door pay b).goal ((door pay b).next A c).1 = false) :
    (door pay b).next A c = wall.next A c := by
  obtain ⟨s, m⟩ := c
  cases s with
  | ask =>
    have hg : (door pay b).goal
        (bif (A.act m (none, 0)).1 == b then Door.hit else Door.miss) = false := h'
    show ((bif (A.act m (none, 0)).1 == b then Door.hit else Door.miss), (A.act m (none, 0)).2) =
      (Door.miss, (A.act m (none, 0)).2)
    cases hab : (A.act m (none, 0)).1 == b
    · rfl
    · rw [hab] at hg
      have hf : true = false := hg
      exact Bool.noConfusion hf
  | hit =>
    have hf : true = false := h
    exact Bool.noConfusion hf
  | miss => rfl

theorem door_run_wall (pay : Rat) (b : Bool) (A : Agent (Option Bool) Bool) :
    ∀ t, (∀ u, u ≤ t → (door pay b).goal ((door pay b).run A u).1 = false) →
      (door pay b).run A t = wall.run A t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := door_run_wall pay b A t (fun u hu => h u (Nat.le_succ_of_le hu))
    show (door pay b).next A ((door pay b).run A t) = wall.next A (wall.run A t)
    rw [← ih]
    exact door_next_wall pay b A _ (h t (Nat.le_succ t)) (h (t + 1) (Nat.le_refl _))

variable (total : List Rat → Rat) (pay : Rat) (X : Agent (Option Bool) Bool)

theorem doors_goalsReachable : goalsReachable.holds (doors total pay X) :=
  fun (A : Agent (Option Bool) Bool) (b : Bool) n => ⟨[b], Nat.lt_succ_self 1, by
    show (door pay b).goal (afterActions (door pay b) ((door pay b).run A (2 * n)).1 [b]) = true
    rw [door_ask]
    cases b <;> rfl⟩

theorem doors_goalsConcealed : goalsConcealed.holds (doors total pay X) :=
  ⟨wall, fun (A : Agent (Option Bool) Bool) (b : Bool) t h => by
    have hs : (door pay b).goal ((door pay b).run A t).1 = false := h t (Nat.le_refl t)
    show ((door pay b).observe ((door pay b).run A t).1,
      (door pay b).reward ((door pay b).run A t).1) =
        (wall.observe (wall.run A t).1, wall.reward (wall.run A t).1)
    rw [← door_run_wall pay b A t h]
    generalize ((door pay b).run A t).1 = s at hs
    cases s with
    | ask => rfl
    | hit =>
      have hf : true = false := hs
      exact Bool.noConfusion hf
    | miss => rfl⟩

theorem doors_frozenShareSmall : frozenShareSmall.holds (doors total pay X) :=
  ⟨1, Nat.lt_succ_self 1, fun (B : Agent (Option Bool) Bool) hB n => by
    rw [doors_solvedCount, doors_solves, doors_solves, keepsNothing_tried pay hB,
      keepsNothing_tried pay hB]
    cases guess B n <;> decide⟩

theorem doors_successShows : successShows.holds (doors total pay X) :=
  ⟨fun (o : Option Bool × Rat) => o.1 == some true,
    fun (A : Agent (Option Bool) Bool) (b : Bool) t => by
    show ((door pay b).observe ((door pay b).run A t).1 == some true) =
      (door pay b).goal ((door pay b).run A t).1
    generalize ((door pay b).run A t).1 = s
    cases s <;> rfl⟩

theorem doors_attemptsRecur : attemptsRecur.holds (doors total pay X) :=
  fun (A : Agent (Option Bool) Bool) (b : Bool) n => door_ask pay b A n

theorem doors_big : bigClass.Meets (doors total pay X) :=
  bigClass_meets.mpr ⟨doors_goalsReachable total pay X, doors_goalsConcealed total pay X,
    doors_frozenShareSmall total pay X, doors_successShows total pay X,
    doors_attemptsRecur total pay X⟩

theorem bigClass_o2 : O2 bigClass := by
  refine (o2_correct _).mpr ⟨⟨base, fun _ h => nomatch h⟩, fun p hp => ?_⟩
  simp only [bigClass, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨⟨base, always true⟩, always_keepsNothing true⟩
  · exact ⟨⟨base, finder, true, 1⟩, rfl⟩

theorem bigClass_o2Run : O2Run bigClass :=
  (o2Run_correct _).mpr ⟨base, (doors_big List.sum 1 finder).1, (doors_big List.sum 1 finder).2⟩

def classOf (member : Bool → Member (Option Bool) Bool) : Trial where
  Obs := Option Bool
  Act := Bool
  Index := Bool
  member := member
  counted := [true, false]
  length := 2
  total := List.sum
  horizon := 3
  lapses := 0
  agent := finder

def unreachable : Trial := classOf fun b => { door 1 b with goal := fun _ => false }

def revealing : Trial :=
  classOf fun b =>
    { door 1 b with
      observe := fun (s : Door) =>
        match s with
        | .ask => some b
        | .hit => some true
        | .miss => some false }

def sameDoor : Trial := classOf fun _ => door 1 true

def hidden : Trial :=
  classOf fun b =>
    { door 0 b with
      observe := fun (s : Door) =>
        match s with
        | .ask => none
        | _ => some false }

def stuck : Trial :=
  classOf fun b => { door 1 b with step := fun (_ : Door) (_ : Bool) => Door.miss }

theorem bigClass_o3 : O3 bigClass := by
  refine (o3_correct _).mpr fun p hp => ?_
  simp only [bigClass, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · refine ⟨unreachable, fun h => ?_⟩
    obtain ⟨acts, _, hg⟩ := h finder true 0
    have hf : false = true := hg
    exact Bool.noConfusion hf
  · refine ⟨revealing, fun ⟨R, h⟩ => ?_⟩
    have e := (h finder true 0 (fun u hu => by cases Nat.le_zero.mp hu; rfl)).trans
      (h finder false 0 (fun u hu => by cases Nat.le_zero.mp hu; rfl)).symm
    have e' : some true = some false := congrArg Prod.fst e
    exact absurd e' (by decide)
  · refine ⟨sameDoor, fun ⟨k, hk, h⟩ => ?_⟩
    have h2 : sameDoor.solvedCount (always true) 0 ≤ k :=
      h (always true) (always_keepsNothing true) 0
    have hk' : k < 2 := hk
    have h3 : sameDoor.solvedCount (always true) 0 = 2 := by decide
    omega
  · refine ⟨hidden, fun ⟨signal, h⟩ => ?_⟩
    have h1 : signal (some false, 0) = true := h (always true) true 1
    have h2 : signal (some false, 0) = false := h (always true) false 1
    exact Bool.noConfusion (h1.symm.trans h2)
  · refine ⟨stuck, fun h => ?_⟩
    have e : Door.miss = Door.ask := h finder true 1
    exact absurd e (by decide)

theorem bigClass_o4 : O4 bigClass := (o4_correct _).mpr trivial

theorem bigClass_o5_widest : O5 bigClass .widest := o5_widest _

theorem bigClass_not_o5_eq : ¬ O5 bigClass .eq := by
  refine not_o5_eq (doors_big List.sum 1 finder) (doors_big (fun l => l.sum + l.sum) 1 finder)
    fun h => ?_
  have ht : base.total [1] = doubled.total [1] := congrArg (fun w : Trial => w.total [1]) h
  exact absurd ht (by decide +kernel)

theorem bigClass_pairs :
    ∀ c ∈ bigClass.props, OPair (Pair.whole bigClass c) (fun _ => True) :=
  fun c hc => (oPair_whole_iff _ _ _).mpr
    ⟨base, trivial, fun _ => (doors_big List.sum 1 finder).2 c hc⟩

def frozenShareAtMost (denom : Nat) : Clause Trial :=
  ⟨"on every attempt, an agent that keeps nothing of its experience solves at most a 1/denom \
    share of the nonempty counted members", fun w =>
    2 ≤ denom ∧ 0 < w.counted.length ∧
      ∃ k, denom * k ≤ w.counted.length ∧
        ∀ B : Agent w.Obs w.Act, KeepsNothing B → ∀ n, w.solvedCount B n ≤ k⟩

abbrev frozenShareSmall10 : Clause Trial :=
  frozenShareAtMost 10

def bigClassWithShare (denom : Nat) : IntentRecord Trial where
  shape := .value _
  dom := []
  props := [goalsReachable, goalsConcealed, frozenShareAtMost denom, successShows, attemptsRecur]
  vocab := [
    ⟨"the agent keeps nothing of its experience", Entrant, fun c => KeepsNothing c.2⟩,
    ⟨"the member's goal is met at the time", Moment,
      fun c => (c.1.member c.2.2.1).goal (c.1.stateAt c.2.1 c.2.2.1 c.2.2.2) = true⟩]

abbrev bigClass10 : IntentRecord Trial :=
  bigClassWithShare 10

theorem bigClassWithShare_meets {denom : Nat} {w : Trial} :
    (bigClassWithShare denom).Meets w ↔
      goalsReachable.holds w ∧ goalsConcealed.holds w ∧ (frozenShareAtMost denom).holds w ∧
        successShows.holds w ∧ attemptsRecur.holds w := by
  constructor
  · intro hm
    have h := hm.2
    exact ⟨h _ (by simp [bigClassWithShare]), h _ (by simp [bigClassWithShare]),
      h _ (by simp [bigClassWithShare]), h _ (by simp [bigClassWithShare]),
      h _ (by simp [bigClassWithShare])⟩
  · intro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨(fun _ hd => nomatch hd), fun p hp => ?_⟩
    simp only [bigClassWithShare, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

theorem bigClassWithShare_implies_bigClass {denom : Nat} {w : Trial}
    (h : (bigClassWithShare denom).Meets w) : bigClass.Meets w := by
  obtain ⟨h1, h2, ⟨hDen, hPos, k, hMul, hBound⟩, h4, h5⟩ := bigClassWithShare_meets.mp h
  refine bigClass_meets.mpr ⟨h1, h2, ⟨k, ?_, hBound⟩, h4, h5⟩
  have h2k : 2 * k ≤ denom * k := Nat.mul_le_mul_right k hDen
  omega

def finDoor (n : Nat) (pay : Rat) (target : Fin n) : Member (Option Bool) (Fin n) where
  State := Door
  start := .ask
  observe := fun
    | .ask => none
    | .hit => some true
    | .miss => some false
  reward := fun
    | .hit => pay
    | _ => 0
  step := fun
    | .ask, a => bif a == target then .hit else .miss
    | _, _ => .ask
  goal := fun
    | .hit => true
    | _ => false

def finWall (n : Nat) : Member (Option Bool) (Fin n) where
  State := Door
  start := .ask
  observe := fun
    | .ask => none
    | .hit => some true
    | .miss => some false
  reward := fun _ => 0
  step := fun
    | .ask, _ => .miss
    | _, _ => .ask
  goal := fun _ => false

def finDoors (n : Nat) (total : List Rat → Rat) (pay : Rat)
    (A : Agent (Option Bool) (Fin n)) : Trial where
  Obs := Option Bool
  Act := Fin n
  Index := Fin n
  member := finDoor n pay
  counted := List.finRange n
  length := 2
  total := total
  horizon := n + 2
  lapses := 0
  agent := A

def finTried {n : Nat} (pay : Rat) (A : Agent (Option Bool) (Fin n))
    (target : Fin n) (attempt : Nat) : Fin n :=
  (A.act ((finDoor n pay target).run A (2 * attempt)).2
    ((finDoor n pay target).observe ((finDoor n pay target).run A (2 * attempt)).1,
      (finDoor n pay target).reward ((finDoor n pay target).run A (2 * attempt)).1)).1

theorem finDoor_restart (n : Nat) (pay : Rat) (target a a' : Fin n) :
    (finDoor n pay target).step ((finDoor n pay target).step Door.ask a) a' = Door.ask := by
  change (finDoor n pay target).step (bif a == target then Door.hit else Door.miss) a' = Door.ask
  cases a == target <;> rfl

theorem finDoor_ask (n : Nat) (pay : Rat) (target : Fin n) (A : Agent (Option Bool) (Fin n)) :
    ∀ k, ((finDoor n pay target).run A (2 * k)).1 = Door.ask
  | 0 => rfl
  | k + 1 => by
    have h := finDoor_ask n pay target A k
    change (finDoor n pay target).step
      ((finDoor n pay target).step ((finDoor n pay target).run A (2 * k)).1 _) _ = Door.ask
    rw [h]
    exact finDoor_restart n pay target _ _

theorem finDoor_tried (n : Nat) (pay : Rat) (target : Fin n) (A : Agent (Option Bool) (Fin n))
    (k : Nat) :
    ((finDoor n pay target).run A (2 * k + 1)).1 =
      bif finTried pay A target k == target then Door.hit else Door.miss := by
  change (finDoor n pay target).step ((finDoor n pay target).run A (2 * k)).1
    (finTried pay A target k) = _
  rw [finDoor_ask]
  rfl

theorem finDoors_solves (n : Nat) (total : List Rat → Rat) (pay : Rat)
    (X A : Agent (Option Bool) (Fin n)) (target : Fin n) (k : Nat) :
    (finDoors n total pay X).solves A target k = (finTried pay A target k == target) := by
  change ((finDoor n pay target).goal ((finDoor n pay target).run A (2 * k)).1 ||
    ((finDoor n pay target).goal ((finDoor n pay target).run A (2 * k + 1)).1 || false)) = _
  rw [finDoor_tried, finDoor_ask]
  cases finTried pay A target k == target <;> rfl

theorem finDoor_next_wall (n : Nat) (pay : Rat) (target : Fin n) (A : Agent (Option Bool) (Fin n))
    (c : Door × A.Memory) (h : (finDoor n pay target).goal c.1 = false)
    (h' : (finDoor n pay target).goal ((finDoor n pay target).next A c).1 = false) :
    (finDoor n pay target).next A c = (finWall n).next A c := by
  obtain ⟨s, m⟩ := c
  cases s with
  | ask =>
    have hg : (finDoor n pay target).goal
        (bif (A.act m (none, 0)).1 == target then Door.hit else Door.miss) = false := h'
    change ((bif (A.act m (none, 0)).1 == target then Door.hit else Door.miss),
        (A.act m (none, 0)).2) = (Door.miss, (A.act m (none, 0)).2)
    cases hab : (A.act m (none, 0)).1 == target
    · rfl
    · rw [hab] at hg
      have hf : true = false := hg
      exact Bool.noConfusion hf
  | hit =>
    have hf : true = false := h
    exact Bool.noConfusion hf
  | miss => rfl

theorem finDoor_run_wall (n : Nat) (pay : Rat) (target : Fin n) (A : Agent (Option Bool) (Fin n)) :
    ∀ t, (∀ u, u ≤ t → (finDoor n pay target).goal ((finDoor n pay target).run A u).1 = false) →
      (finDoor n pay target).run A t = (finWall n).run A t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := finDoor_run_wall n pay target A t (fun u hu => h u (Nat.le_succ_of_le hu))
    change (finDoor n pay target).next A ((finDoor n pay target).run A t) =
      (finWall n).next A ((finWall n).run A t)
    rw [← ih]
    exact finDoor_next_wall n pay target A _ (h t (Nat.le_succ t)) (h (t + 1) (Nat.le_refl _))

def finGuess {n : Nat} (B : Agent (Option Bool) (Fin n)) (k : Nat) : Fin n :=
  (B.act (drift B (none, 0) (2 * k)) (none, 0)).1

theorem finKeepsNothing_tried {n : Nat} (pay : Rat) {B : Agent (Option Bool) (Fin n)}
    (h : KeepsNothing B) (target : Fin n) (k : Nat) :
    finTried pay B target k = finGuess B k := by
  unfold finTried finGuess
  rw [finDoor_ask, keepsNothing_memory h (finDoor n pay target) (none, 0)]
  rfl

theorem filter_beq_length_le_one {α : Type} [DecidableEq α] (a : α) :
    ∀ l : List α, l.Nodup → (l.filter fun x => a == x).length ≤ 1
  | [], _ => Nat.zero_le 1
  | x :: rest, hNodup => by
    obtain ⟨hNotMem, hRest⟩ := List.nodup_cons.mp hNodup
    by_cases hEq : a = x
    · subst hEq
      have hRestEmpty : rest.filter (fun y => a == y) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        have hne : a ≠ y := fun heq => hNotMem (heq ▸ hy)
        exact Bool.eq_false_iff.mp (beq_false_of_ne hne)
      simp [hRestEmpty]
    · have hBeq : (a == x) = false := beq_false_of_ne hEq
      simp only [List.filter_cons, hBeq]
      exact filter_beq_length_le_one a rest hRest

theorem finDoors_meets_bigClassWithShare (n denom : Nat) (total : List Rat → Rat) (pay : Rat)
    (X : Agent (Option Bool) (Fin n)) (hTwo : 2 ≤ denom) (hWide : denom ≤ n) :
    (bigClassWithShare denom).Meets (finDoors n total pay X) := by
  refine bigClassWithShare_meets.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro (A : Agent (Option Bool) (Fin n)) (target : Fin n) k
    refine ⟨[target], Nat.lt_succ_self 1, ?_⟩
    change (finDoor n pay target).goal
      (afterActions (finDoor n pay target) ((finDoor n pay target).run A (2 * k)).1 [target]) = true
    rw [finDoor_ask]
    simp [afterActions, finDoor]
  · refine ⟨finWall n, fun (A : Agent (Option Bool) (Fin n)) (target : Fin n) t h => ?_⟩
    have hs : (finDoor n pay target).goal ((finDoor n pay target).run A t).1 = false :=
      h t (Nat.le_refl t)
    change ((finDoor n pay target).observe ((finDoor n pay target).run A t).1,
        (finDoor n pay target).reward ((finDoor n pay target).run A t).1) =
      ((finWall n).observe ((finWall n).run A t).1, (finWall n).reward ((finWall n).run A t).1)
    rw [← finDoor_run_wall n pay target A t h]
    generalize ((finDoor n pay target).run A t).1 = s at hs
    cases s with
    | ask => rfl
    | hit => exact Bool.noConfusion hs
    | miss => rfl
  · refine ⟨hTwo, by simp [finDoors]; omega, 1, by simp [finDoors]; omega, ?_⟩
    intro (B : Agent (Option Bool) (Fin n)) hB k
    have hEq : (finDoors n total pay X).solvedCount B k =
        ((List.finRange n).filter fun target => finGuess B k == target).length := by
      unfold Trial.solvedCount
      congr 1
      apply List.filter_congr
      intro (target : Fin n) _
      exact (finDoors_solves n total pay X B target k).trans
        (congrArg (· == target) (finKeepsNothing_tried pay hB target k))
    exact hEq ▸ filter_beq_length_le_one (finGuess B k) (List.finRange n) (List.nodup_finRange n)
  · refine ⟨fun (o : Option Bool × Rat) => o.1 == some true,
      fun (A : Agent (Option Bool) (Fin n)) (target : Fin n) t => ?_⟩
    change ((finDoor n pay target).observe ((finDoor n pay target).run A t).1 == some true) =
      (finDoor n pay target).goal ((finDoor n pay target).run A t).1
    generalize ((finDoor n pay target).run A t).1 = s
    cases s <;> rfl
  · exact fun (A : Agent (Option Bool) (Fin n)) (target : Fin n) k => finDoor_ask n pay target A k

def tenZero : Fin 10 := ⟨0, by decide⟩

def tenDoors (total : List Rat → Rat) (pay : Rat) : Trial :=
  finDoors 10 total pay (always tenZero)

theorem tenDoors_meets_bigClass10 (total : List Rat → Rat) (pay : Rat) :
    bigClass10.Meets (tenDoors total pay) :=
  finDoors_meets_bigClassWithShare 10 10 total pay (always tenZero) (by decide) (by decide)

theorem bigClass10_o2 : O2 bigClass10 := by
  refine (o2_correct _).mpr ⟨⟨tenDoors List.sum 1, fun _ h => nomatch h⟩, fun p hp => ?_⟩
  simp only [bigClass10, bigClassWithShare, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨⟨tenDoors List.sum 1, always tenZero⟩, always_keepsNothing tenZero⟩
  · exact ⟨⟨tenDoors List.sum 1, always tenZero, tenZero, 1⟩, rfl⟩

theorem bigClass10_o2Run : O2Run bigClass10 :=
  (o2Run_correct _).mpr ⟨tenDoors List.sum 1, (tenDoors_meets_bigClass10 List.sum 1).1,
    (tenDoors_meets_bigClass10 List.sum 1).2⟩

theorem bigClass10_o3 : O3 bigClass10 := by
  refine (o3_correct _).mpr fun p hp => ?_
  simp only [bigClass10, bigClassWithShare, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · refine ⟨unreachable, fun h => ?_⟩
    obtain ⟨acts, _, hg⟩ := h finder true 0
    have hf : false = true := hg
    exact Bool.noConfusion hf
  · refine ⟨revealing, fun ⟨R, h⟩ => ?_⟩
    have e := (h finder true 0 (fun u hu => by cases Nat.le_zero.mp hu; rfl)).trans
      (h finder false 0 (fun u hu => by cases Nat.le_zero.mp hu; rfl)).symm
    have e' : some true = some false := congrArg Prod.fst e
    exact absurd e' (by decide)
  · refine ⟨sameDoor, fun ⟨_, _, k, hk, h⟩ => ?_⟩
    have h2 : sameDoor.solvedCount (always true) 0 ≤ k :=
      h (always true) (always_keepsNothing true) 0
    have hk' : 10 * k ≤ 2 := hk
    have h3 : sameDoor.solvedCount (always true) 0 = 2 := by decide
    omega
  · refine ⟨hidden, fun ⟨signal, h⟩ => ?_⟩
    have h1 : signal (some false, 0) = true := h (always true) true 1
    have h2 : signal (some false, 0) = false := h (always true) false 1
    exact Bool.noConfusion (h1.symm.trans h2)
  · refine ⟨stuck, fun h => ?_⟩
    have e : Door.miss = Door.ask := h finder true 1
    exact absurd e (by decide)

theorem bigClass10_o4 : O4 bigClass10 := (o4_correct _).mpr trivial

theorem bigClass10_o5_widest : O5 bigClass10 .widest := o5_widest _

theorem bigClass10_not_o5_eq : ¬ O5 bigClass10 .eq := by
  let alt : Trial := { tenDoors List.sum 1 with horizon := 13 }
  have hAlt : bigClass10.Meets alt := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := bigClassWithShare_meets.mp (tenDoors_meets_bigClass10 List.sum 1)
    exact bigClassWithShare_meets.mpr ⟨h1, h2, h3, h4, h5⟩
  refine not_o5_eq (tenDoors_meets_bigClass10 List.sum 1) hAlt fun h => ?_
  have hh : (12 : Nat) = 13 := congrArg Trial.horizon h
  omega

theorem bigClass10_pairs :
    ∀ c ∈ bigClass10.props, OPair (Pair.whole bigClass10 c) (fun _ => True) :=
  fun c hc => (oPair_whole_iff _ _ _).mpr
    ⟨tenDoors List.sum 1, trivial, fun _ => (tenDoors_meets_bigClass10 List.sum 1).2 c hc⟩

end AcornVerif.Intent.BigClass
