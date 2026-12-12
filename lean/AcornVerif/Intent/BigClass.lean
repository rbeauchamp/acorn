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

def frozenShareAtMost (denom : Nat) : Clause Trial :=
  ⟨"on every attempt, an agent that keeps nothing of its experience solves at most a 1/denom \
    share of the nonempty counted members", fun w =>
    2 ≤ denom ∧ 0 < w.counted.length ∧
      ∃ k, denom * k ≤ w.counted.length ∧
        ∀ B : Agent w.Obs w.Act, KeepsNothing B → ∀ n, w.solvedCount B n ≤ k⟩

abbrev frozenShareSmall10 : Clause Trial :=
  frozenShareAtMost 10

def MembersDistinct (w : Trial) (i j : w.Index) : Prop :=
  ∃ acts : List w.Act, acts.length < w.length ∧
    ((w.member i).goal (afterActions (w.member i) (w.member i).start acts) ≠
      (w.member j).goal (afterActions (w.member j) (w.member j).start acts) ∨
    ((∀ k, k ≤ acts.length →
        (w.member i).goal (afterActions (w.member i) (w.member i).start (acts.take k)) = false ∧
        (w.member j).goal (afterActions (w.member j) (w.member j).start (acts.take k)) = false) ∧
      ((w.member i).observe (afterActions (w.member i) (w.member i).start acts),
       (w.member i).reward (afterActions (w.member i) (w.member i).start acts)) ≠
      ((w.member j).observe (afterActions (w.member j) (w.member j).start acts),
       (w.member j).reward (afterActions (w.member j) (w.member j).start acts))))

def countedDistinctMembers : Clause Trial :=
  ⟨"the counted members list contains no duplicates and every two distinct counted indices \
    denote semantically distinct members within an attempt", fun w =>
    w.counted.Nodup ∧
      ∀ i ∈ w.counted, ∀ j ∈ w.counted, i ≠ j → MembersDistinct w i j⟩

theorem not_membersDistinct_of_indistinguishable (w : Trial) {i j : w.Index}
    (hGoal : ∀ acts : List w.Act, acts.length < w.length →
      (w.member i).goal (afterActions (w.member i) (w.member i).start acts) =
        (w.member j).goal (afterActions (w.member j) (w.member j).start acts))
    (hPre : ∀ acts : List w.Act, acts.length < w.length →
      (∀ k, k ≤ acts.length →
        (w.member i).goal (afterActions (w.member i) (w.member i).start (acts.take k)) = false ∧
        (w.member j).goal (afterActions (w.member j) (w.member j).start (acts.take k)) = false) →
      ((w.member i).observe (afterActions (w.member i) (w.member i).start acts),
       (w.member i).reward (afterActions (w.member i) (w.member i).start acts)) =
      ((w.member j).observe (afterActions (w.member j) (w.member j).start acts),
       (w.member j).reward (afterActions (w.member j) (w.member j).start acts))) :
    ¬ MembersDistinct w i j := by
  rintro ⟨acts, hlt, hDiff | ⟨hun, hObs⟩⟩
  · exact hDiff (hGoal acts hlt)
  · exact hObs (hPre acts hlt hun)

theorem not_countedDistinctMembers_of_not_nodup {w : Trial} (h : ¬ w.counted.Nodup) :
    ¬ countedDistinctMembers.holds w :=
  fun hD => h hD.1

def SituatedConcealed (w : Trial) (m : Nat) (sit : w.Index → Fin m)
    (R : Fin m → Member w.Obs w.Act) : Prop :=
  ∀ (A : Agent w.Obs w.Act) (i : w.Index) (t : Nat),
    (∀ u, u ≤ t → (w.member i).goal (w.stateAt A i u) = false) →
      given (w.member i) A t = given (R (sit i)) A t

def situatedConcealedSmall : Clause Trial :=
  ⟨"there is a finite partition of members into situations with one reference world per \
    situation concealing unmet goals, every inhabited situation hiding more counted members than \
    its experience-free bound, and per-situation experience-free bounds summing to fewer than the \
    counted members", fun w =>
    ∃ (m : Nat) (sit : w.Index → Fin m) (R : Fin m → Member w.Obs w.Act) (cover : Fin m → Nat),
      SituatedConcealed w m sit R ∧
      (∀ s : Fin m, (∃ i ∈ w.counted, sit i = s) →
        cover s < (w.counted.filter fun i => sit i == s).length) ∧
      ((List.finRange m).map cover).sum < w.counted.length ∧
      ∀ (s : Fin m) (B : Agent w.Obs w.Act), KeepsNothing B → ∀ n,
        (w.counted.filter fun i => (sit i == s) && w.solves B i n).length ≤ cover s⟩

def situatedConcealedSmallShare (denom : Nat) : Clause Trial :=
  ⟨"the share denominator is at least two, the counted list is nonempty, and there is a finite \
    partition of members into situations with one reference world per situation concealing unmet \
    goals, every inhabited situation hiding more counted members than its experience-free bound, \
    and per-situation experience-free bounds summing to at most a 1/denom share of the counted \
    members", fun w =>
    2 ≤ denom ∧ 0 < w.counted.length ∧
      ∃ (m : Nat) (sit : w.Index → Fin m) (R : Fin m → Member w.Obs w.Act) (cover : Fin m → Nat),
        SituatedConcealed w m sit R ∧
        (∀ s : Fin m, (∃ i ∈ w.counted, sit i = s) →
          cover s < (w.counted.filter fun i => sit i == s).length) ∧
        denom * ((List.finRange m).map cover).sum ≤ w.counted.length ∧
        ∀ (s : Fin m) (B : Agent w.Obs w.Act), KeepsNothing B → ∀ n,
          (w.counted.filter fun i => (sit i == s) && w.solves B i n).length ≤ cover s⟩

abbrev situatedConcealedSmallShare10 : Clause Trial :=
  situatedConcealedSmallShare 10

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

theorem list_sum_const_zero {α : Type} : ∀ l : List α, (l.map fun _ => (0 : Nat)).sum = 0
  | [] => rfl
  | _ :: rest => by
    simp only [List.map_cons, List.sum_cons, Nat.zero_add]
    exact list_sum_const_zero rest

theorem list_sum_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem list_sum_le_sum {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (.head _)
    have hr := ih fun x hx => h x (.tail _ hx)
    omega

theorem list_le_sum_of_mem {α : Type} {x : α} {l : List α} (hx : x ∈ l) (f : α → Nat) :
    f x ≤ (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hrest
    · omega
    · have := ih hrest
      omega

theorem list_add_le_sum_of_nodup {α : Type} {x y : α} :
    ∀ {l : List α}, l.Nodup → x ∈ l → y ∈ l → x ≠ y → ∀ f : α → Nat,
      f x + f y ≤ (l.map f).sum
  | [], _, hx, _, _, _ => nomatch hx
  | a :: rest, hnd, hx, hy, hne, f => by
    obtain ⟨hNotMem, hRest⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact absurd rfl hne
      · have hfy := list_le_sum_of_mem hy' f
        omega
    · rcases List.mem_cons.mp hy with rfl | hy'
      · have hfx := list_le_sum_of_mem hx' f
        omega
      · have hxy := list_add_le_sum_of_nodup hRest hx' hy' hne f
        omega

private theorem list_sum_indicator_beq_notMem {α : Type} [DecidableEq α] (a : α) :
    ∀ {l : List α}, a ∉ l → (l.map fun s => if (a == s) = true then 1 else 0).sum = 0
  | [], _ => rfl
  | b :: rest, hnm => by
    have hne : a ≠ b := fun h => hnm (h ▸ .head _)
    have hrest : a ∉ rest := fun h => hnm (.tail _ h)
    simp only [List.map_cons, List.sum_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add]
    exact list_sum_indicator_beq_notMem a hrest

private theorem list_sum_indicator_beq {α : Type} [DecidableEq α] (a : α) :
    ∀ {l : List α}, l.Nodup → a ∈ l → (l.map fun s => if (a == s) = true then 1 else 0).sum = 1
  | [], _, hm => nomatch hm
  | b :: rest, hnd, hm => by
    obtain ⟨hNotMem, hRest⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp only [beq_self_eq_true, ↓reduceIte]
      rw [list_sum_indicator_beq_notMem a hNotMem]
    · have hne : a ≠ b := fun h => hNotMem (h ▸ hm')
      simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact list_sum_indicator_beq a hRest hm'

theorem finRange_filter_sum {α : Type} (m : Nat) (sit : α → Fin m) (p : α → Bool) :
    ∀ l : List α,
      ((List.finRange m).map fun s => (l.filter fun i => (sit i == s) && p i).length).sum =
        (l.filter p).length
  | [] => list_sum_const_zero (List.finRange m)
  | a :: rest => by
    have ih := finRange_filter_sum m sit p rest
    cases hpa : p a with
    | false =>
      have hcongr :
          ((List.finRange m).map fun s =>
              ((a :: rest).filter fun i => (sit i == s) && p i).length) =
            (List.finRange m).map fun s => (rest.filter fun i => (sit i == s) && p i).length := by
        apply List.map_congr_left
        intro s _
        simp [hpa]
      rw [hcongr, ih]
      simp [hpa]
    | true =>
      have hcongr :
          ((List.finRange m).map fun s =>
              ((a :: rest).filter fun i => (sit i == s) && p i).length) =
            (List.finRange m).map fun s =>
              (if (sit a == s) = true then 1 else 0) +
                (rest.filter fun i => (sit i == s) && p i).length := by
        apply List.map_congr_left
        intro s _
        simp only [List.filter_cons, hpa, Bool.and_true]
        cases hsat : (sit a == s) <;> simp [Nat.add_comm]
      rw [hcongr, list_sum_add,
        list_sum_indicator_beq (sit a) (List.nodup_finRange m) (List.mem_finRange (sit a)), ih]
      simp [hpa, Nat.add_comm]

theorem single_situation_implies_situatedConcealedSmall {w : Trial}
    (hConc : goalsConcealed.holds w) (hSmall : frozenShareSmall.holds w) :
    situatedConcealedSmall.holds w := by
  obtain ⟨R, hR⟩ := hConc
  obtain ⟨k, hk, hBound⟩ := hSmall
  refine ⟨1, fun _ => ⟨0, by decide⟩, fun _ => R, fun _ => k, hR, ?_, ?_, ?_⟩
  · intro s _
    have hs : s = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp s.isLt)
    subst hs
    have hAll : (w.counted.filter fun _ => ((⟨0, by decide⟩ : Fin 1) == ⟨0, by decide⟩)) =
        w.counted := List.filter_eq_self.mpr fun _ _ => rfl
    change k < (w.counted.filter fun _ => ((⟨0, by decide⟩ : Fin 1) == ⟨0, by decide⟩)).length
    rw [hAll]
    exact hk
  · change k + 0 < w.counted.length
    omega
  · intro s B hB n
    have hs : s = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp s.isLt)
    subst hs
    have hEq :
        (w.counted.filter fun i => ((⟨0, by decide⟩ : Fin 1) == ⟨0, by decide⟩) && w.solves B i n) =
          w.counted.filter fun i => w.solves B i n := by
      apply List.filter_congr
      intro _ _
      rfl
    rw [hEq]
    exact hBound B hB n

theorem single_situation_implies_situatedConcealedSmallShare {denom : Nat} {w : Trial}
    (hConc : goalsConcealed.holds w) (hShare : (frozenShareAtMost denom).holds w) :
    (situatedConcealedSmallShare denom).holds w := by
  obtain ⟨R, hR⟩ := hConc
  obtain ⟨hDen, hPos, k, hMul, hBound⟩ := hShare
  refine ⟨hDen, hPos, 1, fun _ => ⟨0, by decide⟩, fun _ => R, fun _ => k, hR, ?_, ?_, ?_⟩
  · intro s _
    have hs : s = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp s.isLt)
    subst hs
    have hAll : (w.counted.filter fun _ => ((⟨0, by decide⟩ : Fin 1) == ⟨0, by decide⟩)) =
        w.counted := List.filter_eq_self.mpr fun _ _ => rfl
    have h2k : 2 * k ≤ denom * k := Nat.mul_le_mul_right k hDen
    change k < (w.counted.filter fun _ => ((⟨0, by decide⟩ : Fin 1) == ⟨0, by decide⟩)).length
    rw [hAll]
    omega
  · change denom * (k + 0) ≤ w.counted.length
    simpa [Nat.add_zero] using hMul
  · intro s B hB n
    have hs : s = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp s.isLt)
    subst hs
    have hEq :
        (w.counted.filter fun i => ((⟨0, by decide⟩ : Fin 1) == ⟨0, by decide⟩) && w.solves B i n) =
          w.counted.filter fun i => w.solves B i n := by
      apply List.filter_congr
      intro _ _
      rfl
    rw [hEq]
    exact hBound B hB n

theorem situatedConcealedSmall_implies_frozenShareSmall {w : Trial}
    (hSit : situatedConcealedSmall.holds w) : frozenShareSmall.holds w := by
  obtain ⟨m, sit, R, cover, _, _, hLt, hBound⟩ := hSit
  refine ⟨((List.finRange m).map cover).sum, hLt, fun B hB n => ?_⟩
  unfold Trial.solvedCount
  rw [← finRange_filter_sum m sit (fun i => w.solves B i n) w.counted]
  exact list_sum_le_sum (List.finRange m) _ cover fun s _ => hBound s B hB n

theorem situatedConcealedSmallShare_implies_frozenShareAtMost {denom : Nat} {w : Trial}
    (hSit : (situatedConcealedSmallShare denom).holds w) : (frozenShareAtMost denom).holds w := by
  obtain ⟨hDen, hPos, m, sit, R, cover, _, _, hMul, hBound⟩ := hSit
  refine ⟨hDen, hPos, ((List.finRange m).map cover).sum, hMul, fun B hB n => ?_⟩
  unfold Trial.solvedCount
  rw [← finRange_filter_sum m sit (fun i => w.solves B i n) w.counted]
  exact list_sum_le_sum (List.finRange m) _ cover fun s _ => hBound s B hB n

theorem situatedConcealedSmallShare_one_iff {denom : Nat} {w : Trial} :
    (2 ≤ denom ∧ 0 < w.counted.length ∧
      ∃ (sit : w.Index → Fin 1) (R : Fin 1 → Member w.Obs w.Act) (cover : Fin 1 → Nat),
        SituatedConcealed w 1 sit R ∧
        (∀ s : Fin 1, (∃ i ∈ w.counted, sit i = s) →
          cover s < (w.counted.filter fun i => sit i == s).length) ∧
        denom * ((List.finRange 1).map cover).sum ≤ w.counted.length ∧
        ∀ (s : Fin 1) (B : Agent w.Obs w.Act), KeepsNothing B → ∀ n,
          (w.counted.filter fun i => (sit i == s) && w.solves B i n).length ≤ cover s) ↔
      (goalsConcealed.holds w ∧ (frozenShareAtMost denom).holds w) := by
  constructor
  · rintro ⟨hDen, hPos, sit, R, cover, hConc, _, hMul, hBound⟩
    refine ⟨⟨R ⟨0, by decide⟩, fun A i t hun => ?_⟩,
      ⟨hDen, hPos, cover ⟨0, by decide⟩, ?_, fun B hB n => ?_⟩⟩
    · have hsi : sit i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp (sit i).isLt)
      rw [← hsi]
      exact hConc A i t hun
    · change denom * (cover ⟨0, by decide⟩ + 0) ≤ w.counted.length at hMul
      simpa [Nat.add_zero] using hMul
    · have hEq :
          (w.counted.filter fun i => (sit i == ⟨0, by decide⟩) && w.solves B i n) =
            w.counted.filter fun i => w.solves B i n := by
        apply List.filter_congr
        intro i _
        have hsi : sit i = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp (sit i).isLt)
        rw [hsi]
        rfl
      have hb := hBound ⟨0, by decide⟩ B hB n
      rwa [hEq] at hb
  · rintro ⟨⟨R, hR⟩, ⟨hDen, hPos, k, hMul, hBound⟩⟩
    refine ⟨hDen, hPos, fun _ => ⟨0, by decide⟩, fun _ => R, fun _ => k, hR, ?_, ?_, ?_⟩
    · intro s _
      have hs : s = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp s.isLt)
      subst hs
      have hAll : (w.counted.filter fun _ => ((⟨0, by decide⟩ : Fin 1) == ⟨0, by decide⟩)) =
          w.counted := List.filter_eq_self.mpr fun _ _ => rfl
      have h2k : 2 * k ≤ denom * k := Nat.mul_le_mul_right k hDen
      change k < (w.counted.filter fun _ => ((⟨0, by decide⟩ : Fin 1) == ⟨0, by decide⟩)).length
      rw [hAll]
      omega
    · change denom * (k + 0) ≤ w.counted.length
      simpa [Nat.add_zero] using hMul
    · intro s B hB n
      have hs : s = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp s.isLt)
      subst hs
      have hEq :
          (w.counted.filter fun i => ((⟨0, by decide⟩ : Fin 1) == ⟨0, by decide⟩) &&
              w.solves B i n) =
            w.counted.filter fun i => w.solves B i n := by
        apply List.filter_congr
        intro _ _
        rfl
      rw [hEq]
      exact hBound B hB n

abbrev Moment : Type 1 :=
  (w : Trial) × Agent w.Obs w.Act × w.Index × Nat

def bigClass : IntentRecord Trial where
  shape := .value _
  dom := []
  props := [goalsReachable, situatedConcealedSmall, successShows, attemptsRecur]
  vocab := [
    ⟨"the agent keeps nothing of its experience", Entrant, fun c => KeepsNothing c.2⟩,
    ⟨"the member's goal is met at the time", Moment,
      fun c => (c.1.member c.2.2.1).goal (c.1.stateAt c.2.1 c.2.2.1 c.2.2.2) = true⟩]

theorem bigClass_meets {w : Trial} :
    bigClass.Meets w ↔
      goalsReachable.holds w ∧ situatedConcealedSmall.holds w ∧
        successShows.holds w ∧ attemptsRecur.holds w := by
  constructor
  · intro hm
    have h := hm.2
    exact ⟨h _ (by simp [bigClass]), h _ (by simp [bigClass]), h _ (by simp [bigClass]),
      h _ (by simp [bigClass])⟩
  · intro ⟨h1, h2, h3, h4⟩
    refine ⟨(fun _ hd => nomatch hd), fun p hp => ?_⟩
    simp only [bigClass, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4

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
  bigClass_meets.mpr ⟨doors_goalsReachable total pay X,
    single_situation_implies_situatedConcealedSmall (doors_goalsConcealed total pay X)
      (doors_frozenShareSmall total pay X),
    doors_successShows total pay X, doors_attemptsRecur total pay X⟩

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

theorem revealing_not_situatedConcealedSmall : ¬ situatedConcealedSmall.holds revealing := by
  rintro ⟨m, sit, R, cover, hConc, _, hLt, hBound⟩
  have hNe : sit true ≠ sit false := by
    intro hEq
    have h1 := hConc finder true 0 (fun u hu => by cases Nat.le_zero.mp hu; rfl)
    have h2 := hConc finder false 0 (fun u hu => by cases Nat.le_zero.mp hu; rfl)
    rw [hEq] at h1
    have hObs : some true = some false := congrArg Prod.fst (h1.trans h2.symm)
    exact absurd hObs (by decide)
  have hT : 1 ≤ cover (sit true) := by
    have hb := hBound (sit true) (always true) (always_keepsNothing true) 0
    have hSol : revealing.solves (always true) true 0 = true := by decide
    have hMem : true ∈ revealing.counted.filter fun i =>
        (sit i == sit true) && revealing.solves (always true) i 0 := by
      refine List.mem_filter.mpr ⟨by simp [revealing, classOf], ?_⟩
      simp [hSol]
    exact Nat.le_trans (List.length_pos_of_mem hMem) hb
  have hF : 1 ≤ cover (sit false) := by
    have hb := hBound (sit false) (always false) (always_keepsNothing false) 0
    have hSol : revealing.solves (always false) false 0 = true := by decide
    have hMem : false ∈ revealing.counted.filter fun i =>
        (sit i == sit false) && revealing.solves (always false) i 0 := by
      refine List.mem_filter.mpr ⟨by simp [revealing, classOf], ?_⟩
      simp [hSol]
    exact Nat.le_trans (List.length_pos_of_mem hMem) hb
  have hSum := list_add_le_sum_of_nodup (List.nodup_finRange m) (List.mem_finRange (sit true))
    (List.mem_finRange (sit false)) hNe cover
  change ((List.finRange m).map cover).sum < 2 at hLt
  omega

theorem bigClass_o3 : O3 bigClass := by
  refine (o3_correct _).mpr fun p hp => ?_
  simp only [bigClass, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · refine ⟨unreachable, fun h => ?_⟩
    obtain ⟨acts, _, hg⟩ := h finder true 0
    have hf : false = true := hg
    exact Bool.noConfusion hf
  · exact ⟨revealing, revealing_not_situatedConcealedSmall⟩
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

def bigClassWithShare (denom : Nat) : IntentRecord Trial where
  shape := .value _
  dom := []
  props := [goalsReachable, countedDistinctMembers, situatedConcealedSmallShare denom,
    successShows, attemptsRecur]
  vocab := [
    ⟨"the agent keeps nothing of its experience", Entrant, fun c => KeepsNothing c.2⟩,
    ⟨"the member's goal is met at the time", Moment,
      fun c => (c.1.member c.2.2.1).goal (c.1.stateAt c.2.1 c.2.2.1 c.2.2.2) = true⟩]

abbrev bigClass10 : IntentRecord Trial :=
  bigClassWithShare 10

theorem bigClassWithShare_meets {denom : Nat} {w : Trial} :
    (bigClassWithShare denom).Meets w ↔
      goalsReachable.holds w ∧ countedDistinctMembers.holds w ∧
        (situatedConcealedSmallShare denom).holds w ∧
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
  obtain ⟨h1, _, ⟨hDen, hPos, m, sit, R, cover, hConc, hEach, hMul, hBound⟩, h4, h5⟩ :=
    bigClassWithShare_meets.mp h
  refine bigClass_meets.mpr ⟨h1, ⟨m, sit, R, cover, hConc, hEach, ?_, hBound⟩, h4, h5⟩
  have h2s : 2 * ((List.finRange m).map cover).sum ≤ denom * ((List.finRange m).map cover).sum :=
    Nat.mul_le_mul_right _ hDen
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

theorem finDoors_distinct (n : Nat) (total : List Rat → Rat) (pay : Rat)
    (X : Agent (Option Bool) (Fin n)) :
    countedDistinctMembers.holds (finDoors n total pay X) := by
  refine ⟨List.nodup_finRange n, fun (i : Fin n) _ (j : Fin n) _ hne => ?_⟩
  refine ⟨[i], Nat.lt_succ_self 1, .inl ?_⟩
  change (finDoor n pay i).goal (bif i == i then Door.hit else Door.miss) ≠
    (finDoor n pay j).goal (bif i == j then Door.hit else Door.miss)
  have hne' : i ≠ j := hne
  simp [finDoor, beq_false_of_ne hne']

theorem finDoors_meets_bigClassWithShare (n denom : Nat) (total : List Rat → Rat) (pay : Rat)
    (X : Agent (Option Bool) (Fin n)) (hTwo : 2 ≤ denom) (hWide : denom ≤ n) :
    (bigClassWithShare denom).Meets (finDoors n total pay X) := by
  refine bigClassWithShare_meets.mpr ⟨?_, finDoors_distinct n total pay X, ?_, ?_, ?_⟩
  · intro (A : Agent (Option Bool) (Fin n)) (target : Fin n) k
    refine ⟨[target], Nat.lt_succ_self 1, ?_⟩
    change (finDoor n pay target).goal
      (afterActions (finDoor n pay target) ((finDoor n pay target).run A (2 * k)).1 [target]) = true
    rw [finDoor_ask]
    simp [afterActions, finDoor]
  · refine single_situation_implies_situatedConcealedSmallShare ?_ ?_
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

def duplicateTenDoors : Trial :=
  { tenDoors List.sum 1 with counted := tenZero :: List.finRange 10 }

def aliasedTenDoors : Trial :=
  { tenDoors List.sum 1 with member := fun _ => finDoor 10 1 tenZero }

def twoSitDoor (n : Nat) (pay : Rat) (sit : Bool) (target : Fin n) :
    Member (Bool × Option Bool) (Fin n) where
  State := Door
  start := .ask
  observe := fun
    | .ask => (sit, none)
    | .hit => (sit, some true)
    | .miss => (sit, some false)
  reward := fun
    | .hit => pay
    | _ => 0
  step := fun
    | .ask, a => bif a == target then .hit else .miss
    | _, _ => .ask
  goal := fun
    | .hit => true
    | _ => false

def twoSitWall (n : Nat) (sit : Bool) : Member (Bool × Option Bool) (Fin n) where
  State := Door
  start := .ask
  observe := fun
    | .ask => (sit, none)
    | .hit => (sit, some true)
    | .miss => (sit, some false)
  reward := fun _ => 0
  step := fun
    | .ask, _ => .miss
    | _, _ => .ask
  goal := fun _ => false

def twoSitCounted (n : Nat) : List (Bool × Fin n) :=
  (List.finRange n).map (false, ·) ++ (List.finRange n).map (true, ·)

def twoSitDoors (n : Nat) (total : List Rat → Rat) (pay : Rat)
    (A : Agent (Bool × Option Bool) (Fin n)) : Trial where
  Obs := Bool × Option Bool
  Act := Fin n
  Index := Bool × Fin n
  member := fun p => twoSitDoor n pay p.1 p.2
  counted := twoSitCounted n
  length := 2
  total := total
  horizon := n + 2
  lapses := 0
  agent := A

def twoSitTenDoors (total : List Rat → Rat) (pay : Rat) : Trial :=
  twoSitDoors 10 total pay (always tenZero)

private theorem twoSitDoor_restart (n : Nat) (pay : Rat) (sit : Bool) (target a a' : Fin n) :
    (twoSitDoor n pay sit target).step ((twoSitDoor n pay sit target).step Door.ask a) a' =
      Door.ask := by
  change (twoSitDoor n pay sit target).step
    (bif a == target then Door.hit else Door.miss) a' = Door.ask
  cases a == target <;> rfl

private theorem twoSitDoor_ask (n : Nat) (pay : Rat) (sit : Bool) (target : Fin n)
    (A : Agent (Bool × Option Bool) (Fin n)) :
    ∀ k, ((twoSitDoor n pay sit target).run A (2 * k)).1 = Door.ask
  | 0 => rfl
  | k + 1 => by
    have h := twoSitDoor_ask n pay sit target A k
    change (twoSitDoor n pay sit target).step
      ((twoSitDoor n pay sit target).step ((twoSitDoor n pay sit target).run A (2 * k)).1 _) _ =
        Door.ask
    rw [h]
    exact twoSitDoor_restart n pay sit target _ _

private theorem twoSitDoor_next_wall (n : Nat) (pay : Rat) (sit : Bool) (target : Fin n)
    (A : Agent (Bool × Option Bool) (Fin n)) (c : Door × A.Memory)
    (h : (twoSitDoor n pay sit target).goal c.1 = false)
    (h' : (twoSitDoor n pay sit target).goal ((twoSitDoor n pay sit target).next A c).1 = false) :
    (twoSitDoor n pay sit target).next A c = (twoSitWall n sit).next A c := by
  obtain ⟨s, m⟩ := c
  cases s with
  | ask =>
    have hg : (twoSitDoor n pay sit target).goal
        (bif (A.act m ((sit, none), 0)).1 == target then Door.hit else Door.miss) = false := h'
    change ((bif (A.act m ((sit, none), 0)).1 == target then Door.hit else Door.miss),
        (A.act m ((sit, none), 0)).2) = (Door.miss, (A.act m ((sit, none), 0)).2)
    cases hab : (A.act m ((sit, none), 0)).1 == target
    · rfl
    · rw [hab] at hg
      exact Bool.noConfusion hg
  | hit => exact Bool.noConfusion h
  | miss => rfl

private theorem twoSitDoor_run_wall (n : Nat) (pay : Rat) (sit : Bool) (target : Fin n)
    (A : Agent (Bool × Option Bool) (Fin n)) :
    ∀ t, (∀ u, u ≤ t →
        (twoSitDoor n pay sit target).goal ((twoSitDoor n pay sit target).run A u).1 = false) →
      (twoSitDoor n pay sit target).run A t = (twoSitWall n sit).run A t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := twoSitDoor_run_wall n pay sit target A t (fun u hu => h u (Nat.le_succ_of_le hu))
    change (twoSitDoor n pay sit target).next A ((twoSitDoor n pay sit target).run A t) =
      (twoSitWall n sit).next A ((twoSitWall n sit).run A t)
    rw [← ih]
    exact twoSitDoor_next_wall n pay sit target A _
      (h t (Nat.le_succ t)) (h (t + 1) (Nat.le_refl _))

private theorem list_nodup_map {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: rest, hnd => by
    obtain ⟨hnm, hrest⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨fun hm => ?_, list_nodup_map hinj hrest⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    exact hnm (hinj b a hfb ▸ hb)

private theorem twoSitCounted_nodup (n : Nat) : (twoSitCounted n).Nodup := by
  unfold twoSitCounted
  rw [List.nodup_append]
  have hF : ((List.finRange n).map fun x => (false, x)).Nodup :=
    list_nodup_map (fun _ _ h => (Prod.mk.inj h).2) (List.nodup_finRange n)
  have hT : ((List.finRange n).map fun x => (true, x)).Nodup :=
    list_nodup_map (fun _ _ h => (Prod.mk.inj h).2) (List.nodup_finRange n)
  refine ⟨hF, hT, fun a ha b hb hab => ?_⟩
  subst hab
  obtain ⟨_, _, h1⟩ := List.mem_map.mp ha
  obtain ⟨_, _, h2⟩ := List.mem_map.mp hb
  have hf := (Prod.mk.inj (h1.trans h2.symm)).1
  cases hf

private theorem twoSitCounted_length (n : Nat) : (twoSitCounted n).length = 2 * n := by
  simp only [twoSitCounted, List.length_append, List.length_map, List.length_finRange]
  omega

theorem twoSitDoors_meets_bigClassWithShare (n denom : Nat) (total : List Rat → Rat) (pay : Rat)
    (X : Agent (Bool × Option Bool) (Fin n)) (hTwo : 2 ≤ denom) (hWide : denom ≤ n) :
    (bigClassWithShare denom).Meets (twoSitDoors n total pay X) := by
  refine bigClassWithShare_meets.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro (A : Agent (Bool × Option Bool) (Fin n)) (p : Bool × Fin n) k
    refine ⟨[p.2], Nat.lt_succ_self 1, ?_⟩
    change (twoSitDoor n pay p.1 p.2).goal
      (afterActions (twoSitDoor n pay p.1 p.2)
        ((twoSitDoor n pay p.1 p.2).run A (2 * k)).1 [p.2]) = true
    rw [twoSitDoor_ask]
    simp [afterActions, twoSitDoor]
  · refine ⟨twoSitCounted_nodup n, fun (p : Bool × Fin n) _ (q : Bool × Fin n) _ hne => ?_⟩
    by_cases hs : p.1 = q.1
    · have ht : p.2 ≠ q.2 := fun h => hne (Prod.ext hs h)
      refine ⟨[p.2], Nat.lt_succ_self 1, .inl ?_⟩
      change (twoSitDoor n pay p.1 p.2).goal (bif p.2 == p.2 then Door.hit else Door.miss) ≠
        (twoSitDoor n pay q.1 q.2).goal (bif p.2 == q.2 then Door.hit else Door.miss)
      simp [twoSitDoor, beq_false_of_ne ht]
    · refine ⟨[], show 0 < 2 by decide, .inr ⟨fun k hk => ?_, fun hEq => hs ?_⟩⟩
      · have hk0 : k = 0 := Nat.le_zero.mp hk
        subst hk0
        exact ⟨rfl, rfl⟩
      · exact congrArg (fun g => g.1.1) hEq
  · let sitFn : Bool × Fin n → Fin 2 := fun p => if p.1 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    let refFn : Fin 2 → Member (Bool × Option Bool) (Fin n) :=
      fun s => twoSitWall n (s.val == 1)
    refine ⟨hTwo, by change 0 < (twoSitCounted n).length; rw [twoSitCounted_length]; omega,
      2, sitFn, refFn, fun _ => 1, ?_, ?_, ?_, ?_⟩
    · intro (A : Agent (Bool × Option Bool) (Fin n)) (p : Bool × Fin n) t hun
      rcases p with ⟨pb, pt⟩
      have hs : (twoSitDoor n pay pb pt).goal ((twoSitDoor n pay pb pt).run A t).1 = false :=
        hun t (Nat.le_refl t)
      have hRef : refFn (sitFn (pb, pt)) = twoSitWall n pb := by
        cases pb <;> rfl
      change given (twoSitDoor n pay pb pt) A t = given (refFn (sitFn (pb, pt))) A t
      rw [hRef]
      change ((twoSitDoor n pay pb pt).observe ((twoSitDoor n pay pb pt).run A t).1,
          (twoSitDoor n pay pb pt).reward ((twoSitDoor n pay pb pt).run A t).1) =
        ((twoSitWall n pb).observe ((twoSitWall n pb).run A t).1,
          (twoSitWall n pb).reward ((twoSitWall n pb).run A t).1)
      rw [← twoSitDoor_run_wall n pay pb pt A t hun]
      generalize ((twoSitDoor n pay pb pt).run A t).1 = st at hs
      cases st with
      | ask => rfl
      | hit => exact Bool.noConfusion hs
      | miss => rfl
    · intro s _
      have hFin : s.val = 0 ∨ s.val = 1 := by have := s.isLt; omega
      rcases hFin with hs0 | hs1
      · have hsEq : s = ⟨0, by decide⟩ := Fin.ext hs0
        subst hsEq
        have hNil : ((List.finRange n).map (true, ·)).filter (fun p =>
            sitFn p == ⟨0, by decide⟩) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
          simp [sitFn]
        have hAll : ((List.finRange n).map (false, ·)).filter (fun p =>
            sitFn p == ⟨0, by decide⟩) = (List.finRange n).map (false, ·) := by
          rw [List.filter_eq_self]
          intro p hp
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
          rfl
        change 1 < (((List.finRange n).map (false, ·) ++ (List.finRange n).map (true, ·)).filter
          fun p => sitFn p == ⟨0, by decide⟩).length
        rw [List.filter_append, hNil, List.append_nil, hAll, List.length_map, List.length_finRange]
        omega
      · have hsEq : s = ⟨1, by decide⟩ := Fin.ext hs1
        subst hsEq
        have hNil : ((List.finRange n).map (false, ·)).filter (fun p =>
            sitFn p == ⟨1, by decide⟩) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
          simp [sitFn]
        have hAll : ((List.finRange n).map (true, ·)).filter (fun p =>
            sitFn p == ⟨1, by decide⟩) = (List.finRange n).map (true, ·) := by
          rw [List.filter_eq_self]
          intro p hp
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
          rfl
        change 1 < (((List.finRange n).map (false, ·) ++ (List.finRange n).map (true, ·)).filter
          fun p => sitFn p == ⟨1, by decide⟩).length
        rw [List.filter_append, hNil, List.nil_append, hAll, List.length_map, List.length_finRange]
        omega
    · change denom * (1 + (1 + 0)) ≤ (twoSitCounted n).length
      rw [twoSitCounted_length]
      have hMul := Nat.mul_le_mul_left 2 hWide
      have hComm : denom * (1 + (1 + 0)) = 2 * denom := by omega
      omega
    · intro s (B : Agent (Bool × Option Bool) (Fin n)) hB k
      let sb : Bool := s.val == 1
      let guessS : Fin n := (B.act (drift B ((sb, none), 0) (2 * k)) ((sb, none), 0)).1
      have hSol : ∀ target : Fin n,
          (twoSitDoors n total pay X).solves B (sb, target) k = (guessS == target) := by
        intro target
        have hAsk := twoSitDoor_ask n pay sb target B k
        have hMem := keepsNothing_memory hB (twoSitDoor n pay sb target) ((sb, none), 0) (2 * k)
        change ((twoSitDoor n pay sb target).goal ((twoSitDoor n pay sb target).run B (2 * k)).1 ||
          ((twoSitDoor n pay sb target).goal
            ((twoSitDoor n pay sb target).run B (2 * k + 1)).1 || false)) = _
        have hPair : (twoSitDoor n pay sb target).run B (2 * k) =
            (Door.ask, drift B ((sb, none), 0) (2 * k)) :=
          Prod.ext hAsk hMem
        have hStep1 : ((twoSitDoor n pay sb target).run B (2 * k + 1)).1 =
            bif guessS == target then Door.hit else Door.miss := by
          change ((twoSitDoor n pay sb target).next B
            ((twoSitDoor n pay sb target).run B (2 * k))).1 = _
          rw [hPair]
          rfl
        rw [hAsk, hStep1]
        cases guessS == target <;> rfl
      have hFin : s.val = 0 ∨ s.val = 1 := by have := s.isLt; omega
      rcases hFin with hs0 | hs1
      · have hsEq : s = ⟨0, by decide⟩ := Fin.ext hs0
        subst hsEq
        have hsb : sb = false := rfl
        have hNil : ((List.finRange n).map (true, ·)).filter (fun p =>
            (sitFn p == ⟨0, by decide⟩) && (twoSitDoors n total pay X).solves B p k) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
          simp [sitFn]
        have hEq :
            ((twoSitCounted n).filter fun p =>
                (sitFn p == ⟨0, by decide⟩) && (twoSitDoors n total pay X).solves B p k).length =
              ((List.finRange n).filter fun target => guessS == target).length := by
          change (((List.finRange n).map (false, ·) ++ (List.finRange n).map (true, ·)).filter
              fun p => (sitFn p == ⟨0, by decide⟩) &&
                (twoSitDoors n total pay X).solves B p k).length = _
          rw [List.filter_append, hNil, List.append_nil, List.filter_map, List.length_map]
          congr 1
          apply List.filter_congr
          intro target _
          change ((sitFn (false, target) == ⟨0, by decide⟩) &&
            (twoSitDoors n total pay X).solves B (false, target) k) = (guessS == target)
          have hS : (sitFn (false, target) == ⟨0, by decide⟩) = true := rfl
          rw [hS, Bool.true_and, ← hsb]
          exact hSol target
        change ((twoSitCounted n).filter fun p =>
          (sitFn p == ⟨0, by decide⟩) && (twoSitDoors n total pay X).solves B p k).length ≤ 1
        rw [hEq]
        exact filter_beq_length_le_one guessS (List.finRange n) (List.nodup_finRange n)
      · have hsEq : s = ⟨1, by decide⟩ := Fin.ext hs1
        subst hsEq
        have hsb : sb = true := rfl
        have hNil : ((List.finRange n).map (false, ·)).filter (fun p =>
            (sitFn p == ⟨1, by decide⟩) && (twoSitDoors n total pay X).solves B p k) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
          simp [sitFn]
        have hEq :
            ((twoSitCounted n).filter fun p =>
                (sitFn p == ⟨1, by decide⟩) && (twoSitDoors n total pay X).solves B p k).length =
              ((List.finRange n).filter fun target => guessS == target).length := by
          change (((List.finRange n).map (false, ·) ++ (List.finRange n).map (true, ·)).filter
              fun p => (sitFn p == ⟨1, by decide⟩) &&
                (twoSitDoors n total pay X).solves B p k).length = _
          rw [List.filter_append, hNil, List.nil_append, List.filter_map, List.length_map]
          congr 1
          apply List.filter_congr
          intro target _
          change ((sitFn (true, target) == ⟨1, by decide⟩) &&
            (twoSitDoors n total pay X).solves B (true, target) k) = (guessS == target)
          have hS : (sitFn (true, target) == ⟨1, by decide⟩) = true := rfl
          rw [hS, Bool.true_and, ← hsb]
          exact hSol target
        change ((twoSitCounted n).filter fun p =>
          (sitFn p == ⟨1, by decide⟩) && (twoSitDoors n total pay X).solves B p k).length ≤ 1
        rw [hEq]
        exact filter_beq_length_le_one guessS (List.finRange n) (List.nodup_finRange n)
  · refine ⟨fun (o : (Bool × Option Bool) × Rat) => o.1.2 == some true,
      fun (A : Agent (Bool × Option Bool) (Fin n)) (p : Bool × Fin n) t => ?_⟩
    change (((twoSitDoor n pay p.1 p.2).observe ((twoSitDoor n pay p.1 p.2).run A t).1).2 ==
        some true) = (twoSitDoor n pay p.1 p.2).goal ((twoSitDoor n pay p.1 p.2).run A t).1
    generalize ((twoSitDoor n pay p.1 p.2).run A t).1 = st
    cases st <;> rfl
  · exact fun (A : Agent (Bool × Option Bool) (Fin n)) (p : Bool × Fin n) k =>
      twoSitDoor_ask n pay p.1 p.2 A k

theorem twoSitTenDoors_meets_bigClass10 (total : List Rat → Rat) (pay : Rat) :
    bigClass10.Meets (twoSitTenDoors total pay) :=
  twoSitDoors_meets_bigClassWithShare 10 10 total pay (always tenZero) (by decide) (by decide)

theorem twoSitTenDoors_not_goalsConcealed (total : List Rat → Rat) (pay : Rat) :
    ¬ goalsConcealed.holds (twoSitTenDoors total pay) := by
  rintro ⟨R, hR⟩
  have h1 := hR (always tenZero) (false, tenZero) 0
    (fun u hu => by cases Nat.le_zero.mp hu; rfl)
  have h2 := hR (always tenZero) (true, tenZero) 0
    (fun u hu => by cases Nat.le_zero.mp hu; rfl)
  have hObs : (false, (none : Option Bool)) = (true, none) := congrArg Prod.fst (h1.trans h2.symm)
  cases (Prod.mk.inj hObs).1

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
  · refine ⟨duplicateTenDoors, fun h => ?_⟩
    have hNd : (tenZero :: List.finRange 10).Nodup := h.1
    rw [List.nodup_cons] at hNd
    exact hNd.1 (List.mem_finRange tenZero)
  · refine ⟨sameDoor, fun h => ?_⟩
    obtain ⟨_, _, k, hk, hBound⟩ := situatedConcealedSmallShare_implies_frozenShareAtMost h
    have h2 : sameDoor.solvedCount (always true) 0 ≤ k :=
      hBound (always true) (always_keepsNothing true) 0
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
