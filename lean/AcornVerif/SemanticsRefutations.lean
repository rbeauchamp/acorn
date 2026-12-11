module

public import AcornContractsVerif.Capacity
public import AcornContractsVerif.OnceOnly
public import AcornVerif.Intent.BigClass
public import AcornVerif.Intent.StreamPostcondition
import Mathlib.Tactic.NormNum

@[expose] public section

namespace AcornVerif.SemanticsRefutations

open Acorn Acorn.Features Acorn.Poly AcornVerif.PolyKernel AcornVerif.OnceOnly
open AcornVerif.Kernel AcornVerif.Intent
open AcornVerif.Intent.WorldInterface AcornVerif.Intent.Postcondition
open AcornVerif.Intent.BigClass AcornVerif.Intent.StreamPostcondition

def paddedDoorTarget (k : ℕ) (i : Fin (k + 9)) : Fin 10 :=
  if h : i.val < k then ⟨0, by decide⟩
  else ⟨i.val - k + 1, by omega⟩

def paddedDoor (k : ℕ) (i : Fin (k + 9)) : Member (Option ℕ) (Fin 10) where
  State := Door
  start := .ask
  observe := fun
    | .hit => some i.val
    | _ => none
  reward := fun
    | .hit => 1
    | _ => 0
  step := fun
    | .ask, a => bif a == paddedDoorTarget k i then .hit else .miss
    | _, _ => .ask
  goal := fun
    | .hit => true
    | _ => false

def paddedWall : Member (Option ℕ) (Fin 10) where
  State := Door
  start := .ask
  observe := fun _ => none
  reward := fun _ => 0
  step := fun
    | .ask, _ => .miss
    | _, _ => .ask
  goal := fun _ => false

def paddedCounted (k : ℕ) : List (Fin (k + 9)) :=
  (List.finRange (k + 9)).flatMap fun i =>
    if i.val < k then [i] else List.replicate k i

abbrev paddedDupTrial (k : ℕ) : Trial where
  Obs := Option ℕ
  Act := Fin 10
  Index := Fin (k + 9)
  member := paddedDoor k
  counted := paddedCounted k
  length := 2
  total := List.sum
  horizon := 2
  lapses := 0
  agent := always ⟨0, by decide⟩

theorem paddedDoor_injective (k : ℕ) : Function.Injective (paddedDoor k) := by
  intro i j h
  have hobs :
      (paddedDoor k i).observe
          ((paddedDoor k i).step (paddedDoor k i).start (paddedDoorTarget k i)) =
        (paddedDoor k j).observe
          ((paddedDoor k j).step (paddedDoor k j).start (paddedDoorTarget k i)) := by
    rw [h]
  change (paddedDoor k i).observe
      (bif paddedDoorTarget k i == paddedDoorTarget k i then Door.hit else Door.miss) =
    (paddedDoor k j).observe
      (bif paddedDoorTarget k i == paddedDoorTarget k j then Door.hit else Door.miss) at hobs
  simp only [beq_self_eq_true] at hobs
  change some i.val = (paddedDoor k j).observe
    (bif paddedDoorTarget k i == paddedDoorTarget k j then Door.hit else Door.miss) at hobs
  cases hcmp : (paddedDoorTarget k i == paddedDoorTarget k j) with
  | false =>
    rw [hcmp] at hobs
    cases hobs
  | true =>
    rw [hcmp] at hobs
    exact Fin.ext (Option.some.inj hobs)

private theorem paddedDoor_even (k : ℕ) (i : Fin (k + 9)) (A : Agent (Option ℕ) (Fin 10)) :
    ∀ n, ((paddedDoor k i).run A (2 * n)).1 = .ask
  | 0 => rfl
  | n + 1 => by
    have ih := paddedDoor_even k i A n
    change (paddedDoor k i).step ((paddedDoor k i).next A ((paddedDoor k i).run A (2 * n))).1 _ =
      .ask
    unfold Member.next
    rw [ih]
    change (paddedDoor k i).step
      (bif (A.act ((paddedDoor k i).run A (2 * n)).2 (none, 0)).1 == paddedDoorTarget k i
        then Door.hit else Door.miss) _ = .ask
    cases ((A.act ((paddedDoor k i).run A (2 * n)).2 (none, 0)).1 == paddedDoorTarget k i) <;> rfl

private theorem paddedDoor_run_wall (k : ℕ) (i : Fin (k + 9)) (A : Agent (Option ℕ) (Fin 10)) :
    ∀ t, (∀ u, u ≤ t → (paddedDoor k i).goal ((paddedDoor k i).run A u).1 = false) →
      (paddedDoor k i).run A t = paddedWall.run A t
  | 0, _ => rfl
  | t + 1, hun => by
    have ih := paddedDoor_run_wall k i A t fun u hu => hun u (Nat.le_succ_of_le hu)
    have hgt := hun t (Nat.le_succ t)
    have hg1 := hun (t + 1) (Nat.le_refl _)
    change (paddedDoor k i).next A ((paddedDoor k i).run A t) =
      paddedWall.next A (paddedWall.run A t)
    rw [ih] at hgt ⊢
    rcases hpair : paddedWall.run A t with ⟨s, m⟩
    rw [hpair] at hgt
    cases s with
    | hit => exact Bool.noConfusion hgt
    | miss => rfl
    | ask =>
      change ((paddedDoor k i).step .ask (A.act m (none, 0)).1, (A.act m (none, 0)).2) =
        (.miss, (A.act m (none, 0)).2)
      have hnext : ((paddedDoor k i).run A (t + 1)).1 =
          (paddedDoor k i).step .ask (A.act m (none, 0)).1 := by
        change ((paddedDoor k i).next A ((paddedDoor k i).run A t)).1 = _
        rw [ih, hpair]; rfl
      rw [hnext] at hg1
      cases heq : ((A.act m (none, 0)).1 == paddedDoorTarget k i)
      · simp [paddedDoor, heq]
      · simp [paddedDoor, heq] at hg1

private theorem paddedDoor_keepsNothing_mem (k : ℕ) (i : Fin (k + 9))
    (B : Agent (Option ℕ) (Fin 10)) (hK : KeepsNothing B) :
    ∀ t, ((paddedDoor k i).run B t).2 =
      advanceIter (fun m => (B.act m (none, 0)).2) B.initial t
  | 0 => rfl
  | t + 1 => by
    change (B.act ((paddedDoor k i).run B t).2 _).2 =
      (B.act (advanceIter (fun m => (B.act m (none, 0)).2) B.initial t) (none, 0)).2
    rw [paddedDoor_keepsNothing_mem k i B hK t]
    exact hK _ _ _

private theorem paddedDoor_solves_iff_target (k : ℕ) (i : Fin (k + 9))
    (B : Agent (Option ℕ) (Fin 10)) (hK : KeepsNothing B) (n : ℕ) :
    (paddedDupTrial k).solves B i n =
      decide ((B.act (advanceIter (fun m => (B.act m (none, 0)).2) B.initial (2 * n))
        (none, 0)).1 = paddedDoorTarget k i) := by
  have h2n := paddedDoor_even k i B n
  have hmem := paddedDoor_keepsNothing_mem k i B hK (2 * n)
  unfold Trial.solves Trial.attemptTimes Trial.stateAt
  change ((paddedDoor k i).goal ((paddedDoor k i).run B (2 * n + 0)).1 ||
    ((paddedDoor k i).goal ((paddedDoor k i).run B (2 * n + 1)).1 || false)) = _
  simp only [Nat.add_zero, Bool.or_false]
  have h1 : ((paddedDoor k i).run B (2 * n + 1)).1 =
      (paddedDoor k i).step .ask (B.act ((paddedDoor k i).run B (2 * n)).2 (none, 0)).1 := by
    change ((paddedDoor k i).next B ((paddedDoor k i).run B (2 * n))).1 = _
    unfold Member.next
    rw [h2n]
    rfl
  rw [h2n, h1, hmem]
  by_cases heq :
      (B.act (advanceIter (fun m => (B.act m (none, 0)).2) B.initial (2 * n)) (none, 0)).1 =
        paddedDoorTarget k i
  · simp [paddedDoor, heq]
  · simp [paddedDoor, heq]

private theorem list_sum_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hto : (List.finRange n).toFinset = Finset.univ := by
    ext x
    simp
  have hsum : ∀ l : List (Fin n), l.Nodup → (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a rest ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simp [hnd.1]), ih hnd.2]
  rw [hsum (List.finRange n) hnodup, hto]

private theorem list_filter_finRange_length {n : ℕ} (p : Fin n → Bool) :
    ((List.finRange n).filter p).length =
      (Finset.univ.filter fun i : Fin n => p i = true).card := by
  have hsum : ∀ l : List (Fin n),
      (l.filter p).length = (l.map fun i => if p i then 1 else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hp : p a
      · simp [ih]
      · simp [ih]
        omega
  rw [hsum, list_sum_finRange]
  have hcard : ∀ (s : Finset (Fin n)),
      (∑ i ∈ s, if p i = true then 1 else 0) = (s.filter fun i => p i = true).card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert]
      cases hp : p a
      · rw [ite_eq_right (by simp), ite_eq_right (by simp), Nat.zero_add, ih]
      · rw [ite_eq_left rfl, ite_eq_left rfl, Finset.card_insert_of_notMem (by simp [ha]), ih]
        omega
  exact hcard Finset.univ

private theorem fin_filter_lt_card (k : ℕ) :
    (Finset.univ.filter fun i : Fin (k + 9) => i.val < k).card = k := by
  have hbij : (Finset.univ.filter fun i : Fin (k + 9) => i.val < k).card =
      (Finset.univ : Finset (Fin k)).card :=
    Finset.card_bij (fun i h => ⟨i.val, (Finset.mem_filter.mp h).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (congrArg (fun x : Fin k => x.val) h))
      (fun y _ => ⟨⟨y.val, by omega⟩, by simp [y.isLt], Fin.ext rfl⟩)
  simpa using hbij

private theorem paddedCounted_length (k : ℕ) : (paddedCounted k).length = 10 * k := by
  unfold paddedCounted
  rw [List.length_flatMap, list_sum_finRange]
  have hstep : ∀ i : Fin (k + 9),
      (if i.val < k then [i] else List.replicate k i).length =
        if i.val < k then 1 else k := fun i => by
    by_cases h : i.val < k <;> simp [h]
  simp_rw [hstep]
  have hsplit : ∀ (s : Finset (Fin (k + 9))),
      (∑ i ∈ s, if i.val < k then 1 else k) =
        (s.filter fun i => i.val < k).card +
          (s.filter fun i => ¬ i.val < k).card * k := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.filter_insert, Finset.filter_insert]
      by_cases hlt : a.val < k
      · rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_right (not_not.mpr hlt),
          Finset.card_insert_of_notMem (by simp [ha]), ih]
        omega
      · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_left hlt,
          Finset.card_insert_of_notMem (by simp [ha]), ih, Nat.succ_mul]
        omega
  rw [hsplit Finset.univ]
  have hltCard := fin_filter_lt_card k
  have hcomp : ∀ (s : Finset (Fin (k + 9))),
      (s.filter fun i => i.val < k).card + (s.filter fun i => ¬ i.val < k).card = s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.filter_insert, Finset.filter_insert, Finset.card_insert_of_notMem ha]
      by_cases hlt : a.val < k
      · rw [ite_eq_left hlt, ite_eq_right (not_not.mpr hlt),
          Finset.card_insert_of_notMem (by simp [ha])]
        omega
      · rw [ite_eq_right hlt, ite_eq_left hlt, Finset.card_insert_of_notMem (by simp [ha])]
        omega
  have htot := hcomp Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at htot
  have hgeCard : (Finset.univ.filter fun i : Fin (k + 9) => ¬ i.val < k).card = 9 := by omega
  rw [hltCard, hgeCard]
  omega

private theorem paddedCounted_filter_target_eq (k : ℕ) (a : Fin 10) :
    ((paddedCounted k).filter fun i => decide (a = paddedDoorTarget k i)).length = k := by
  unfold paddedCounted
  rw [List.filter_flatMap, List.length_flatMap, list_sum_finRange]
  by_cases ha0 : a.val = 0
  · have ha : a = ⟨0, by decide⟩ := Fin.ext ha0
    subst ha
    have hterm : ∀ i : Fin (k + 9),
        ((if i.val < k then [i] else List.replicate k i).filter fun j =>
          decide ((⟨0, by decide⟩ : Fin 10) = paddedDoorTarget k j)).length =
          if i.val < k then 1 else 0 := fun i => by
      by_cases hlt : i.val < k
      · simp [hlt, paddedDoorTarget, Fin.ext_iff]
      · have hne : (⟨0, by decide⟩ : Fin 10) ≠ paddedDoorTarget k i := by
          intro h
          have hv := congrArg Fin.val h
          simp only [paddedDoorTarget, hlt, ↓reduceDIte] at hv
          omega
        rw [ite_eq_right hlt, ite_eq_right hlt, List.filter_replicate, decide_eq_false hne]
        rfl
    simp_rw [hterm]
    have hcard : ∀ (s : Finset (Fin (k + 9))),
        (∑ i ∈ s, if i.val < k then 1 else 0) = (s.filter fun i => i.val < k).card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.filter_insert]
        by_cases hlt : x.val < k
        · rw [ite_eq_left hlt, ite_eq_left hlt, Finset.card_insert_of_notMem (by simp [hx]), ih]
          omega
        · rw [ite_eq_right hlt, ite_eq_right hlt, Nat.zero_add, ih]
    rw [hcard Finset.univ, fin_filter_lt_card k]
  · let i0 : Fin (k + 9) := ⟨k + a.val - 1, by have := a.isLt; omega⟩
    have hterm : ∀ i : Fin (k + 9),
        ((if i.val < k then [i] else List.replicate k i).filter fun j =>
          decide (a = paddedDoorTarget k j)).length =
          if i = i0 then k else 0 := fun i => by
      by_cases hlt : i.val < k
      · have hne1 : i ≠ i0 := fun h => by
          have hv := congrArg Fin.val h
          dsimp only [i0] at hv
          omega
        have hne2 : a ≠ paddedDoorTarget k i := fun h => by
          have hv := congrArg Fin.val h
          simp only [paddedDoorTarget, hlt, ↓reduceDIte] at hv
          omega
        simp [hlt, hne1, decide_eq_false hne2]
      · by_cases heq : i = i0
        · subst heq
          have htar : a = paddedDoorTarget k i0 := Fin.ext (by
            simp only [paddedDoorTarget, hlt, ↓reduceDIte, i0]
            omega)
          simp [hlt, decide_eq_true htar]
        · have hne2 : a ≠ paddedDoorTarget k i := fun h => by
            have hv := congrArg Fin.val h
            simp only [paddedDoorTarget, hlt, ↓reduceDIte] at hv
            exact heq (Fin.ext (by dsimp only [i0]; omega))
          simp [hlt, heq, decide_eq_false hne2]
    simp_rw [hterm]
    simp

theorem bigClass10_admits_duplicate_padding (k : ℕ) (hk : 1 ≤ k) :
    bigClass10.Meets (paddedDupTrial k) ∧
      Function.Injective (paddedDupTrial k).member ∧
      ∀ n, ((List.finRange (k + 9)).filter fun i =>
        (paddedDupTrial k).solves (always ⟨0, by decide⟩) i n).length = k := by
  refine ⟨?_, paddedDoor_injective k, ?_⟩
  · refine bigClassWithShare_meets.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A i n
      refine ⟨[paddedDoorTarget k i], show 1 < 2 by decide, ?_⟩
      change (paddedDoor k i).goal
        ((paddedDoor k i).step ((paddedDoor k i).run A (2 * n)).1 (paddedDoorTarget k i)) = true
      rw [paddedDoor_even k i A n]
      simp [paddedDoor]
    · refine ⟨paddedWall, fun A i t hun => ?_⟩
      unfold BigClass.given
      have hr := paddedDoor_run_wall k i A t hun
      have hgt : (paddedDoor k i).goal ((paddedDoor k i).run A t).1 = false :=
        hun t (Nat.le_refl t)
      rw [hr] at hgt ⊢
      cases hs : (paddedWall.run A t).1 with
      | hit => rw [hs] at hgt; exact Bool.noConfusion hgt
      | ask => simp [paddedDoor, paddedWall]
      | miss => simp [paddedDoor, paddedWall]
    · refine ⟨by decide, by rw [show (paddedDupTrial k).counted.length = 10 * k from
          paddedCounted_length k]; omega, k,
        by rw [show (paddedDupTrial k).counted.length = 10 * k from paddedCounted_length k],
        fun B hK n => ?_⟩
      unfold Trial.solvedCount
      change ((paddedCounted k).filter fun i => (paddedDupTrial k).solves B i n).length ≤ k
      simp_rw [paddedDoor_solves_iff_target k _ B hK n]
      exact Nat.le_of_eq (paddedCounted_filter_target_eq k _)
    · refine ⟨fun g => decide (0 < g.2), fun A i t => ?_⟩
      unfold BigClass.given Trial.stateAt
      generalize ((paddedDoor k i).run A t).1 = s
      cases s with
      | hit => change decide ((0 : Rat) < 1) = true; decide
      | ask => change decide ((0 : Rat) < 0) = false; decide
      | miss => change decide ((0 : Rat) < 0) = false; decide
    · intro A i n
      exact paddedDoor_even k i A n
  · intro n
    have hK := always_keepsNothing (Obs := Option ℕ) (⟨0, by decide⟩ : Fin 10)
    simp_rw [paddedDoor_solves_iff_target k _ (always ⟨0, by decide⟩) hK n]
    rw [list_filter_finRange_length]
    have hfilt : (Finset.univ.filter fun i : Fin (k + 9) =>
        decide ((⟨0, by decide⟩ : Fin 10) = paddedDoorTarget k i) = true) =
        Finset.univ.filter fun i : Fin (k + 9) => i.val < k := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      unfold paddedDoorTarget
      by_cases hlt : i.val < k
      · simp [hlt]
      · simp only [hlt, ↓reduceDIte]
        constructor
        · intro h
          have hv := congrArg Fin.val h
          dsimp only at hv
          omega
        · intro h; exact h.elim
    change (Finset.univ.filter fun i : Fin (k + 9) =>
      decide ((⟨0, by decide⟩ : Fin 10) = paddedDoorTarget k i) = true).card = k
    rw [hfilt, fin_filter_lt_card k]

def aliasedWorldTag (k : ℕ) (i : Fin (10 * k)) : Fin (k + 9) :=
  if h : i.val < k then ⟨i.val, by omega⟩
  else ⟨k + (i.val / k - 1), by
    have hlt := i.isLt
    have hdiv : i.val / k < 10 := Nat.div_lt_of_lt_mul (by omega)
    omega⟩

abbrev aliasedWorld {interface : Interface} (shown : Percept interface) (k : ℕ)
    (tag : Fin (k + 9)) : Kernel.World interface where
  State := Option (Fin (k + 9))
  step := fun s a =>
    match s with
    | some t => some t
    | none => if a.val = (paddedDoorTarget k tag).val then some tag else none
  percept := fun _ => shown

theorem aliasedWorld_injective {interface : Interface} (shown : Percept interface)
    (h10 : 10 ≤ interface.actions.word.toNat) (k : ℕ) :
    Function.Injective (aliasedWorld shown k) := by
  intro t1 t2 h
  injection h with _ hstep _
  have hstepEq : (aliasedWorld shown k t1).step = (aliasedWorld shown k t2).step := hstep
  let a : Act interface := ⟨(paddedDoorTarget k t1).val, by
    have := (paddedDoorTarget k t1).isLt
    omega⟩
  have hev := congrFun (congrFun hstepEq none) a
  change (if a.val = (paddedDoorTarget k t1).val then some t1 else none) =
    (if a.val = (paddedDoorTarget k t2).val then some t2 else none) at hev
  rw [ite_eq_left rfl] at hev
  by_cases hcmp : a.val = (paddedDoorTarget k t2).val
  · rw [ite_eq_left hcmp] at hev
    exact Option.some.inj hev
  · rw [ite_eq_right hcmp] at hev
    cases hev

abbrev aliasedFamily {interface : Interface} (shown : Percept interface) (k : ℕ) :
    WorldClass interface where
  Index := Fin (10 * k)
  world := fun i => aliasedWorld shown k (aliasedWorldTag k i)
  start := fun _ => none

def aliasedGoals {interface : Interface} (shown : Percept interface) (k : ℕ) :
    (aliasedFamily shown k).Goals :=
  fun _ => ⟨fun s => s.isSome = true, 1⟩

def aliasedRefWorld {interface : Interface} (shown : Percept interface) :
    Kernel.World interface where
  State := Unit
  step := fun _ _ => ()
  percept := fun _ => shown

private theorem aliasedTag_target_eq (k : ℕ) (hk : 1 ≤ k) (i : Fin (10 * k)) :
    (paddedDoorTarget k (aliasedWorldTag k i)).val = i.val / k := by
  unfold aliasedWorldTag paddedDoorTarget
  by_cases hlt : i.val < k
  · simp only [hlt, ↓reduceDIte]
    exact (Nat.div_eq_of_lt hlt).symm
  · have hdiv_pos : 1 ≤ i.val / k := Nat.div_pos (Nat.le_of_not_lt hlt) hk
    have hnot : ¬ k + (i.val / k - 1) < k := by omega
    simp only [hlt, hnot, ↓reduceDIte]
    omega

theorem aliasedFamily_covered {interface : Interface} (shown : Percept interface)
    (k : ℕ) (hk : 1 ≤ k) :
    Covered (aliasedFamily shown k) (visitGoals (aliasedGoals shown k) 1) k := by
  intro actions solved each
  have hsub :
      solved ⊆ Finset.univ.filter fun i : Fin (10 * k) => i.val / k = (actions 0).val := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    obtain ⟨t, low, high, hsat⟩ := each i hi
    change t ≤ 1 at high
    have ht : t = 1 := by omega
    subst ht
    change (if (actions 0).val = (paddedDoorTarget k (aliasedWorldTag k i)).val
      then some (aliasedWorldTag k i) else none).isSome = true at hsat
    by_cases heq : (actions 0).val = (paddedDoorTarget k (aliasedWorldTag k i)).val
    · rw [aliasedTag_target_eq k hk i] at heq
      exact heq.symm
    · rw [ite_eq_right heq] at hsat
      cases hsat
  have hle := Finset.card_le_card hsub
  have hcard :
      (Finset.univ.filter fun i : Fin (10 * k) => i.val / k = (actions 0).val).card ≤ k := by
    have hinj :
        ∀ a ∈ (Finset.univ.filter fun i : Fin (10 * k) => i.val / k = (actions 0).val),
        ∀ b ∈ (Finset.univ.filter fun i : Fin (10 * k) => i.val / k = (actions 0).val),
          (⟨a.val % k, Nat.mod_lt a.val hk⟩ : Fin k) = ⟨b.val % k, Nat.mod_lt b.val hk⟩ →
            a = b := by
      intro a ha b hb hmod
      have hda : a.val / k = (actions 0).val := (Finset.mem_filter.mp ha).2
      have hdb : b.val / k = (actions 0).val := (Finset.mem_filter.mp hb).2
      have hmv : a.val % k = b.val % k := congrArg Fin.val hmod
      apply Fin.ext
      have h1 := Nat.div_add_mod a.val k
      have h2 := Nat.div_add_mod b.val k
      rw [← h1, ← h2, hda, hdb, hmv]
    have hmap := Finset.card_le_card_of_injOn
      (f := fun i : Fin (10 * k) => (⟨i.val % k, Nat.mod_lt i.val hk⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _) hinj
    simpa using hmap
  omega

def aliasedConcealedClass10 {interface : Interface} (shown : Percept interface)
    (h10 : 10 ≤ interface.actions.word.toNat) (k : ℕ) (hk : 1 ≤ k) :
    ConcealedClass10 (aliasedFamily shown k) (aliasedGoals shown k) 1 k where
  reference := aliasedRefWorld shown
  origin := ()
  conceals := fun _ _ _ _ => rfl
  covered := aliasedFamily_covered shown k hk
  members := Finset.univ
  large := by
    change k < (Finset.univ : Finset (Fin (10 * k))).card
    simp
    omega
  feasible := fun i => by
    have hlt : (paddedDoorTarget k (aliasedWorldTag k i)).val < interface.actions.word.toNat := by
      have := (paddedDoorTarget k (aliasedWorldTag k i)).isLt
      omega
    refine ⟨fun _ => ⟨(paddedDoorTarget k (aliasedWorldTag k i)).val, hlt⟩, 1,
      show 1 ≤ 1 by decide, show 1 ≤ 1 by decide, ?_⟩
    change (if (paddedDoorTarget k (aliasedWorldTag k i)).val =
        (paddedDoorTarget k (aliasedWorldTag k i)).val
      then some (aliasedWorldTag k i) else none).isSome = true
    rw [ite_eq_left rfl]
    rfl
  smallShare := by
    refine ⟨by decide, ?_, ?_⟩
    · change 0 < (Finset.univ : Finset (Fin (10 * k))).card
      simp
      omega
    · change defaultShareDenom * k ≤ (Finset.univ : Finset (Fin (10 * k))).card
      simp [defaultShareDenom]

def aliasedBeyondCapacity {interface : Interface} (shown : Percept interface)
    (k slots bits margin : ℕ) (hk : 1 ≤ k) (hBig : 2 ^ (bits + margin) < 10 ^ (slots + 1)) :
    BeyondCapacity (aliasedFamily shown k) (aliasedGoals shown k) 1 slots bits margin where
  reference := aliasedRefWorld shown
  origin := ()
  conceals := fun _ _ _ _ => rfl
  cover := k
  covered := aliasedFamily_covered shown k hk
  members := Finset.univ
  beyond := by
    have hkpos : 0 < k ^ (slots + 1) := Nat.pow_pos hk
    have hmul : 2 ^ (bits + margin) * k ^ (slots + 1) < 10 ^ (slots + 1) * k ^ (slots + 1) :=
      Nat.mul_lt_mul_of_pos_right hBig hkpos
    simpa [Nat.mul_pow] using hmul

theorem aliasedClass_meets_smallShare10_and_beyondCapacity {interface : Interface}
    (shown : Percept interface) (h10 : 10 ≤ interface.actions.word.toNat)
    (k slots bits margin : ℕ) (hk : 1 ≤ k) (hBig : 2 ^ (bits + margin) < 10 ^ (slots + 1)) :
    Nonempty (ConcealedClass10 (aliasedFamily shown k) (aliasedGoals shown k) 1 k) ∧
      Nonempty (BeyondCapacity (aliasedFamily shown k) (aliasedGoals shown k) 1
        slots bits margin) ∧
      Function.Injective (aliasedWorld shown k) ∧
      (∀ i : Fin (10 * k), ∃ tag : Fin (k + 9),
        (aliasedFamily shown k).world i = aliasedWorld shown k tag) ∧
      ∃ agent : Kernel.Agent interface, ExperienceFree agent ∧
        ((Finset.univ.filter fun tag : Fin (k + 9) =>
          ((aliasedWorld shown k tag).step none (agent.act agent.initial shown).1).isSome =
            true).card = k) := by
  refine ⟨⟨aliasedConcealedClass10 shown h10 k hk⟩,
    ⟨aliasedBeyondCapacity shown k slots bits margin hk hBig⟩,
    aliasedWorld_injective shown h10 k,
    fun i => ⟨aliasedWorldTag k i, rfl⟩, ?_⟩
  let a0 : Act interface := ⟨0, by omega⟩
  let agent0 : Kernel.Agent interface :=
    { Memory := Unit, initial := (), act := fun _ _ => (a0, ()) }
  refine ⟨agent0, ⟨id, fun _ _ => rfl⟩, ?_⟩
  have hfilt : (Finset.univ.filter fun tag : Fin (k + 9) =>
      ((aliasedWorld shown k tag).step none (agent0.act agent0.initial shown).1).isSome = true) =
      Finset.univ.filter fun tag : Fin (k + 9) => tag.val < k := by
    ext tag
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (if 0 = (paddedDoorTarget k tag).val then some tag else none).isSome = true ↔
      tag.val < k
    by_cases hcmp : 0 = (paddedDoorTarget k tag).val
    · rw [ite_eq_left hcmp]
      unfold paddedDoorTarget at hcmp
      by_cases hlt : tag.val < k
      · simp [hlt]
      · simp only [hlt, ↓reduceDIte] at hcmp
        omega
    · rw [ite_eq_right hcmp]
      unfold paddedDoorTarget at hcmp
      by_cases hlt : tag.val < k
      · simp only [hlt, ↓reduceDIte] at hcmp
        exact absurd trivial hcmp
      · simp [hlt]
  rw [hfilt, fin_filter_lt_card k]

structure HiddenReplayState (iface : PolyInterface) where
  pending : Option (PolyPercept iface)
  replayLog : List (PolyPercept iface)

def hiddenReplayAgent (iface : PolyInterface) : PolyAgent iface where
  Memory := HiddenReplayState iface
  initial := ⟨none, []⟩
  act st p := (p.available.firstLegal, ⟨some p, p :: st.replayLog⟩)
  legal _ p := p.available.firstLegal_allowed

def hiddenReplayPartition (iface : PolyInterface) :
    MemoryPartition (hiddenReplayAgent iface).Memory where
  Learned := List (PolyPercept iface)
  Credit := Unit
  Pending := Option (PolyPercept iface)
  Auxiliary := Unit
  learned st := st.replayLog
  credit _ := ()
  pending st := st.pending
  auxiliary _ := ()
  sealed m₁ m₂ hL _ hP _ := by
    cases m₁; cases m₂
    cases hL; cases hP
    rfl

def hiddenReplay_onceOnly (iface : PolyInterface) :
    OnceOnlyNoReplay (hiddenReplayAgent iface) (hiddenReplayPartition iface) Unit where
  Inv _ := True
  inv_init := trivial
  inv_step _ _ _ := trivial
  stages := [⟨.direct () .arriving, fun st p => ((hiddenReplayAgent iface).act st p).2⟩]
  exec_sound _ _ _ := rfl
  stages_sound st hMem := by
    rw [List.mem_singleton] at hMem
    subst hMem
    trivial
  onceOnly := by
    refine ⟨?_, List.nodup_singleton ()⟩
    intro s src hMem
    simp only [stageEvents, List.map_singleton, List.mem_singleton] at hMem
    exact (ConsumptionEvent.direct.inj hMem).2
  noReset := by
    intro hMem
    simp only [stageEvents, List.map_singleton, List.mem_singleton] at hMem
    cases hMem
  pending_overwrite := ⟨fun _ _ _ p _ => some p, fun _ _ _ => rfl⟩

theorem hiddenReplayAgent_admits_onceOnly_and_pendingMarkovOverwrite (iface : PolyInterface) :
    Nonempty (OnceOnlyNoReplay (hiddenReplayAgent iface) (hiddenReplayPartition iface) Unit) ∧
      PendingMarkovOverwrite (hiddenReplayAgent iface) (hiddenReplayPartition iface)
        (fun _ => True) ∧
      ∀ percepts t, (driven (hiddenReplayAgent iface) percepts t).replayLog.length = t := by
  refine ⟨⟨hiddenReplay_onceOnly iface⟩,
    ⟨fun _ _ _ p _ => some p, fun _ _ _ => rfl⟩, ?_⟩
  intro percepts t
  induction t with
  | zero => rfl
  | succ t ih =>
    change (percepts t :: (driven (hiddenReplayAgent iface) percepts t).replayLog).length = t + 1
    simp [ih]

def trivialWithinBoundTrial : StreamTrial :=
  { streamBase with WithinBound := (· = streamLearner) }

theorem trivialWithinBound_admitted_by_streamPostcondition :
    streamPostcondition.Meets trivialWithinBoundTrial := by
  have h := streamPostcondition_meets.mp streamBase_meets
  refine streamPostcondition_meets.mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, rfl,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, ?_, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩
  intro B hEq hF
  subst hEq
  exact h.2.2.2.2.2.2.2.2.1 streamLearner streamLearner_withinBound hF

theorem stopStepZero_freezes_eq_keepsNothing (w : StreamTrial)
    (hNonempty : w.counted ≠ []) (B : Agent w.Obs w.Act)
    (hF : FreezesOnTrial w B 0) :
    ∃ B' : Agent w.Obs w.Act, KeepsNothing B' ∧
      (∀ i t, w.stateAt B i t = w.stateAt B' i t) ∧
      w.totalStreamReward B = w.totalStreamReward B' := by
  have hex : ∃ i0, i0 ∈ w.counted := by
    cases hc : w.counted with
    | nil => exact absurd hc hNonempty
    | cons i0 _ => exact ⟨i0, .head _⟩
  obtain ⟨i0, hi0⟩ := hex
  obtain ⟨adv, hadv⟩ := hF i0 hi0
  let B' : Agent w.Obs w.Act :=
    { Memory := ℕ
      initial := 0
      act := fun t g => ((B.act (advanceIter adv B.initial t) g).1, t + 1) }
  have hK : KeepsNothing B' := fun _ _ _ => rfl
  have hRun : ∀ i t, ((w.member i).run B t).1 = ((w.member i).run B' t).1 ∧
      ((w.member i).run B t).2 = advanceIter adv B.initial t ∧
      ((w.member i).run B' t).2 = t := by
    intro i t
    induction t with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ t ih =>
      rcases ih with ⟨hs, hmB, hmB'⟩
      change ((w.member i).next B ((w.member i).run B t)).1 =
          ((w.member i).next B' ((w.member i).run B' t)).1 ∧
        ((w.member i).next B ((w.member i).run B t)).2 =
          advanceIter adv B.initial (t + 1) ∧
        ((w.member i).next B' ((w.member i).run B' t)).2 = t + 1
      unfold Member.next
      rw [hs, hmB, hmB']
      refine ⟨rfl, ?_, rfl⟩
      exact hadv t ((w.member i).observe ((w.member i).run B' t).1,
        (w.member i).reward ((w.member i).run B' t).1)
  have hState : ∀ i t, w.stateAt B i t = w.stateAt B' i t := fun i t => (hRun i t).1
  have hTot : w.totalStreamReward B = w.totalStreamReward B' := by
    unfold StreamTrial.totalStreamReward
    exact congrArg List.sum (list_map_eq_of_forall fun i _ => by
      unfold StreamTrial.streamEarned
      exact congrArg List.sum (list_map_eq_of_forall fun t _ => by
        rw [hState i t]))
  exact ⟨B', hK, hState, hTot⟩

theorem stopStepZero_beatsExperienceFree_implies_beatsBoundedStopping (w : StreamTrial)
    (hZero : w.stopStep = 0) (hNonempty : w.counted ≠ [])
    (hExp : beatsExperienceFreeStream.holds w) :
    beatsBoundedStoppingStream.holds w := by
  intro B _ hF
  rw [hZero] at hF
  obtain ⟨B', hK, _, hTot⟩ := stopStepZero_freezes_eq_keepsNothing w hNonempty B hF
  rw [hTot]
  exact hExp B' hK

def zeroStopStepTrial : StreamTrial :=
  { streamBase with stopStep := 0 }

theorem zeroStopStep_admitted_by_streamPostcondition :
    streamPostcondition.Meets zeroStopStepTrial ∧
      zeroStopStepTrial.stopStep = 0 ∧
      (∀ B, FreezesOnTrial zeroStopStepTrial B zeroStopStepTrial.stopStep →
        ∃ B', KeepsNothing B' ∧
          (∀ i t, zeroStopStepTrial.stateAt B i t = zeroStopStepTrial.stateAt B' i t) ∧
          zeroStopStepTrial.totalStreamReward B = zeroStopStepTrial.totalStreamReward B') := by
  have h := streamPostcondition_meets.mp streamBase_meets
  have hNonempty : zeroStopStepTrial.counted ≠ [] := by decide
  refine ⟨streamPostcondition_meets.mpr ⟨h.1, show 0 < 2 * 4 by decide, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
      stopStepZero_beatsExperienceFree_implies_beatsBoundedStopping zeroStopStepTrial rfl
        hNonempty h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2⟩,
    rfl,
    fun B hF => stopStepZero_freezes_eq_keepsNothing zeroStopStepTrial hNonempty B hF⟩

def rivalHostileDoor (cue secret : Bool) : Member (Option Bool) (Bool × Bool) where
  State := PhaseDoor
  start := .ask0
  observe := (twoPhaseDoor 1 cue secret).observe
  reward := fun
    | .hit0 => 1
    | .hit1 => 1
    | .miss0 => -1000
    | _ => 0
  step := (twoPhaseDoor 1 cue secret).step
  goal := (twoPhaseDoor 1 cue secret).goal

abbrev rivalHostileTrial : StreamTrial :=
  { streamBase with member := fun p => rivalHostileDoor p.1 p.2 }

private theorem twoPhaseDoor_ne_miss0_of_ge2 (cue secret : Bool)
    (A : Agent (Option Bool) (Bool × Bool)) (k : ℕ) :
    ((twoPhaseDoor 1 cue secret).run A (k + 2)).1 ≠ .miss0 := by
  by_cases heven : k % 2 = 0
  · have hmul : k + 2 = 2 * (k / 2 + 1) := by omega
    rw [hmul, twoPhaseDoor_even_step 1 cue secret A (k / 2)]
    intro h; cases h
  · have hmul : k + 2 = 2 * (k / 2 + 1) + 1 := by omega
    rw [hmul]
    change (twoPhaseDoor 1 cue secret).step
      ((twoPhaseDoor 1 cue secret).run A (2 * (k / 2 + 1))).1 _ ≠ .miss0
    rw [twoPhaseDoor_even_step 1 cue secret A (k / 2)]
    change (bif ((A.act ((twoPhaseDoor 1 cue secret).run A (2 * (k / 2 + 1))).2
        (some cue, 0)).1.1 == cue &&
      (A.act ((twoPhaseDoor 1 cue secret).run A (2 * (k / 2 + 1))).2
        (some cue, 0)).1.2 == secret) then PhaseDoor.hit1 else PhaseDoor.miss1) ≠ .miss0
    cases ((A.act ((twoPhaseDoor 1 cue secret).run A (2 * (k / 2 + 1))).2
        (some cue, 0)).1.1 == cue &&
      (A.act ((twoPhaseDoor 1 cue secret).run A (2 * (k / 2 + 1))).2
        (some cue, 0)).1.2 == secret) <;> (intro h; cases h)

private theorem rivalHostile_reward_eq_of_ne_miss0 (cue secret : Bool) {s : PhaseDoor}
    (hne : s ≠ .miss0) :
    (rivalHostileDoor cue secret).reward s = (twoPhaseDoor 1 cue secret).reward s := by
  cases s with
  | miss0 => exact absurd rfl hne
  | ask0 => rfl
  | hit0 => rfl
  | ask1 => rfl
  | hit1 => rfl
  | miss1 => rfl

private theorem rivalHostile_run_eq (cue secret : Bool) (A : Agent (Option Bool) (Bool × Bool))
    (hHit0 : (A.act A.initial (some cue, 0)).1.1 = cue) :
    ∀ t, (rivalHostileDoor cue secret).run A t = (twoPhaseDoor 1 cue secret).run A t
  | 0 => rfl
  | 1 => rfl
  | t + 2 => by
    have ih := rivalHostile_run_eq cue secret A hHit0 (t + 1)
    change (rivalHostileDoor cue secret).next A ((rivalHostileDoor cue secret).run A (t + 1)) =
      (twoPhaseDoor 1 cue secret).next A ((twoPhaseDoor 1 cue secret).run A (t + 1))
    rw [ih]
    have hne : ((twoPhaseDoor 1 cue secret).run A (t + 1)).1 ≠ .miss0 := by
      cases t with
      | zero =>
        change (bif (A.act A.initial (some cue, 0)).1.1 == cue
          then PhaseDoor.hit0 else .miss0) ≠ .miss0
        simp [hHit0]
      | succ t' => exact twoPhaseDoor_ne_miss0_of_ge2 cue secret A t'
    unfold Member.next
    rw [rivalHostile_reward_eq_of_ne_miss0 cue secret hne]
    rfl

private theorem rivalHostile_reward_le_one (cue secret : Bool) (s : PhaseDoor) :
    (rivalHostileDoor cue secret).reward s ≤ 1 := by
  cases s with
  | ask0 => change (0 : Rat) ≤ 1; decide
  | hit0 => change (1 : Rat) ≤ 1; decide
  | miss0 => change (-1000 : Rat) ≤ 1; decide
  | ask1 => change (0 : Rat) ≤ 1; decide
  | hit1 => change (1 : Rat) ≤ 1; decide
  | miss1 => change (0 : Rat) ≤ 1; decide

private theorem twoPhaseDoor_reward_nonneg (cue secret : Bool) (s : PhaseDoor) :
    (0 : Rat) ≤ (twoPhaseDoor 1 cue secret).reward s := by
  cases s with
  | ask0 => change (0 : Rat) ≤ 0; decide
  | hit0 => change (0 : Rat) ≤ 1; decide
  | miss0 => change (0 : Rat) ≤ 0; decide
  | ask1 => change (0 : Rat) ≤ 0; decide
  | hit1 => change (0 : Rat) ≤ 1; decide
  | miss1 => change (0 : Rat) ≤ 0; decide

private theorem rat_add_le_add {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr hab) (Rat.add_le_add_left.mpr hcd)

private theorem rivalHostile_streamEarned_le (cue secret : Bool)
    (B : Agent (Option Bool) (Bool × Bool)) :
    rivalHostileTrial.streamEarned B (cue, secret) ≤ streamBase.streamEarned B (cue, secret) := by
  by_cases hHit : (B.act B.initial (some cue, 0)).1.1 = cue
  · have hrun := rivalHostile_run_eq cue secret B hHit
    have hEq : rivalHostileTrial.streamEarned B (cue, secret) =
        streamBase.streamEarned B (cue, secret) := by
      unfold StreamTrial.streamEarned StreamTrial.stateAt
      congr 1
      apply list_map_eq_of_forall
      intro t _
      change (rivalHostileDoor cue secret).reward ((rivalHostileDoor cue secret).run B t).1 =
        (twoPhaseDoor 1 cue secret).reward ((twoPhaseDoor 1 cue secret).run B t).1
      rw [hrun t]
      cases t with
      | zero => rfl
      | succ t' =>
        cases t' with
        | zero =>
          have hne : ((twoPhaseDoor 1 cue secret).run B 1).1 ≠ .miss0 := by
            change (bif (B.act B.initial (some cue, 0)).1.1 == cue
              then PhaseDoor.hit0 else .miss0) ≠ .miss0
            simp [hHit]
          exact rivalHostile_reward_eq_of_ne_miss0 cue secret hne
        | succ t'' =>
          exact rivalHostile_reward_eq_of_ne_miss0 cue secret
            (twoPhaseDoor_ne_miss0_of_ge2 cue secret B t'')
    rw [hEq]
  · have hMiss : ((rivalHostileDoor cue secret).run B 1).1 = .miss0 := by
      change (bif (B.act B.initial (some cue, 0)).1.1 == cue
        then PhaseDoor.hit0 else .miss0) = .miss0
      simp [beq_false_of_ne hHit]
    have hHostileBound : rivalHostileTrial.streamEarned B (cue, secret) ≤ -993 := by
      unfold StreamTrial.streamEarned StreamTrial.horizonSteps StreamTrial.stateAt
      change ([0, 1, 2, 3, 4, 5, 6, 7].map fun t =>
        (rivalHostileDoor cue secret).reward ((rivalHostileDoor cue secret).run B t).1).sum ≤ -993
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
      have h1 : (rivalHostileDoor cue secret).reward ((rivalHostileDoor cue secret).run B 1).1 =
          -1000 := by rw [hMiss]; rfl
      rw [h1]
      have hle := fun t => rivalHostile_reward_le_one cue secret
        ((rivalHostileDoor cue secret).run B t).1
      have hsum : (1 : Rat) + (-1000 + (1 + (1 + (1 + (1 + (1 + 1)))))) ≤ -993 := by norm_num
      exact Rat.le_trans
        (rat_add_le_add (hle 0) (rat_add_le_add Rat.le_refl (rat_add_le_add (hle 2)
          (rat_add_le_add (hle 3) (rat_add_le_add (hle 4) (rat_add_le_add (hle 5)
            (rat_add_le_add (hle 6) (hle 7)))))))) hsum
    have hBaseNonneg : (0 : Rat) ≤ streamBase.streamEarned B (cue, secret) := by
      unfold StreamTrial.streamEarned StreamTrial.horizonSteps StreamTrial.stateAt
      have hlist : ∀ l : List ℕ, (0 : Rat) ≤ (l.map fun t =>
          (twoPhaseDoor 1 cue secret).reward ((twoPhaseDoor 1 cue secret).run B t).1).sum := by
        intro l
        induction l with
        | nil => exact Rat.le_refl
        | cons t rest ih =>
          simp only [List.map_cons, List.sum_cons]
          have hadd := rat_add_le_add
            (twoPhaseDoor_reward_nonneg cue secret ((twoPhaseDoor 1 cue secret).run B t).1) ih
          simpa [Rat.zero_add] using hadd
      exact hlist (List.range (2 * 4))
    have hneg : (-993 : Rat) ≤ 0 := by decide
    exact Rat.le_trans hHostileBound (Rat.le_trans hneg hBaseNonneg)

private theorem rivalHostile_total_le (B : Agent (Option Bool) (Bool × Bool)) :
    rivalHostileTrial.totalStreamReward B ≤ streamBase.totalStreamReward B := by
  unfold StreamTrial.totalStreamReward
  change (twoPhaseCounted.map fun p => rivalHostileTrial.streamEarned B p).sum ≤
    (twoPhaseCounted.map fun p => streamBase.streamEarned B p).sum
  have hle : ∀ l : List (Bool × Bool),
      (l.map fun p => rivalHostileTrial.streamEarned B p).sum ≤
        (l.map fun p => streamBase.streamEarned B p).sum := by
    intro l
    induction l with
    | nil => exact Rat.le_refl
    | cons p rest ih =>
      change rivalHostileTrial.streamEarned B p +
          (rest.map fun q => rivalHostileTrial.streamEarned B q).sum ≤
        streamBase.streamEarned B p + (rest.map fun q => streamBase.streamEarned B q).sum
      exact rat_add_le_add (rivalHostile_streamEarned_le p.1 p.2 B) ih
  exact hle twoPhaseCounted

theorem rivalHostileReward_admitted_by_streamPostcondition :
    streamPostcondition.Meets rivalHostileTrial ∧
      (rivalHostileTrial.member (false, false)).reward .miss0 = -1000 := by
  have h := streamPostcondition_meets.mp streamBase_meets
  have hrunLearner : ∀ p : Bool × Bool, ∀ t,
      (rivalHostileDoor p.1 p.2).run streamLearner t =
        (twoPhaseDoor 1 p.1 p.2).run streamLearner t :=
    fun p => rivalHostile_run_eq p.1 p.2 streamLearner rfl
  have hNeLearner : ∀ p : Bool × Bool, ∀ t,
      ((twoPhaseDoor 1 p.1 p.2).run streamLearner t).1 ≠ .miss0 := fun p t => by
    cases t with
    | zero => intro h; cases h
    | succ t' =>
      cases t' with
      | zero =>
        change (bif p.1 == p.1 then PhaseDoor.hit0 else .miss0) ≠ .miss0
        simp
      | succ t'' => exact twoPhaseDoor_ne_miss0_of_ge2 p.1 p.2 streamLearner t''
  have hTotLearner : rivalHostileTrial.totalStreamReward rivalHostileTrial.agent =
      streamBase.totalStreamReward streamBase.agent := by
    unfold StreamTrial.totalStreamReward
    exact congrArg List.sum (list_map_eq_of_forall fun p _ => by
      unfold StreamTrial.streamEarned StreamTrial.stateAt
      exact congrArg List.sum (list_map_eq_of_forall fun t _ => by
        change (rivalHostileDoor p.1 p.2).reward
            ((rivalHostileDoor p.1 p.2).run streamLearner t).1 =
          (twoPhaseDoor 1 p.1 p.2).reward ((twoPhaseDoor 1 p.1 p.2).run streamLearner t).1
        rw [hrunLearner p t]
        exact rivalHostile_reward_eq_of_ne_miss0 p.1 p.2 (hNeLearner p t)))
  have hSolvesEq : ∀ p n, rivalHostileTrial.solves rivalHostileTrial.agent p n =
      streamBase.solves streamBase.agent p n := fun p n => by
    unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
    have hany : ∀ (l : List ℕ) (f g : ℕ → Bool),
        (∀ t ∈ l, f t = g t) → l.any f = l.any g := by
      intro l f g hfg
      induction l with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.any_cons, hfg a (.head _)]
        rw [ih fun t ht => hfg t (.tail _ ht)]
    exact hany ((List.range 2).map (2 * n + ·)) _ _ fun t _ => by
      change (rivalHostileDoor p.1 p.2).goal ((rivalHostileDoor p.1 p.2).run streamLearner t).1 =
        (twoPhaseDoor 1 p.1 p.2).goal ((twoPhaseDoor 1 p.1 p.2).run streamLearner t).1
      rw [hrunLearner p t]
      rfl
  have hSameEq : ∀ p n k, rivalHostileTrial.SameProblem p n k ↔ streamBase.SameProblem p n k :=
    fun p n k => by
      unfold StreamTrial.SameProblem StreamTrial.stateAt
      change ((rivalHostileDoor p.1 p.2).run streamLearner (2 * k)).1 =
          ((rivalHostileDoor p.1 p.2).run streamLearner (2 * n)).1 ↔
        ((twoPhaseDoor 1 p.1 p.2).run streamLearner (2 * k)).1 =
          ((twoPhaseDoor 1 p.1 p.2).run streamLearner (2 * n)).1
      rw [hrunLearner p (2 * k), hrunLearner p (2 * n)]
      exact Iff.rfl
  refine ⟨streamPostcondition_meets.mpr ⟨h.1, h.2.1, h.2.2.1, ?_, ?_, h.2.2.2.2.2.1,
      ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro p hp t ht
    have h0 := h.2.2.2.1 p hp t ht
    unfold StreamTrial.stateAt at h0 ⊢
    change (0 : Rat) < (rivalHostileDoor p.1 p.2).reward
        ((rivalHostileDoor p.1 p.2).run streamLearner t).1 ↔
      (rivalHostileDoor p.1 p.2).goal ((rivalHostileDoor p.1 p.2).run streamLearner t).1 = true
    rw [hrunLearner p t, rivalHostile_reward_eq_of_ne_miss0 p.1 p.2 (hNeLearner p t)]
    exact h0
  · obtain ⟨i, hi, n, hlt, hs⟩ := h.2.2.2.2.1
    exact ⟨i, hi, n, hlt, (hSolvesEq i n).trans hs⟩
  · intro B hK
    rw [hTotLearner]
    exact lt_of_le_of_lt (rivalHostile_total_le B) (h.2.2.2.2.2.2.1 B hK)
  · intro _
    exact (beatsRewardOnly_iff_runsAsRewardDriven rivalHostileTrial).mp fun B hR => by
      rw [hTotLearner]
      exact lt_of_le_of_lt (rivalHostile_total_le B)
        (h.2.2.2.2.2.2.2.1 rfl B (RewardDriven.runsAsRewardDriven (w := streamBase) hR))
  · intro B hBound hF
    rw [hTotLearner]
    have hLt := h.2.2.2.2.2.2.2.2.1 B hBound
    by_cases hAllHit : ∀ p ∈ twoPhaseCounted, (B.act B.initial (some p.1, 0)).1.1 = p.1
    · have hFb : FreezesOnTrial streamBase B 2 := fun p hp =>
        Eq.mp (congrArg (FreezesAfterMemory B)
          (congrArg Prod.snd (rivalHostile_run_eq p.1 p.2 B (hAllHit p hp) 2))) (hF p hp)
      exact lt_of_le_of_lt (rivalHostile_total_le B) (hLt hFb)
    · have hEx : ∃ p ∈ twoPhaseCounted, (B.act B.initial (some p.1, 0)).1.1 ≠ p.1 := by
        by_contra hNone
        apply hAllHit
        intro p hp
        by_contra hne
        exact hNone ⟨p, hp, hne⟩
      obtain ⟨pBad, _, hneBad⟩ := hEx
      have hBadBound : rivalHostileTrial.streamEarned B pBad ≤ -993 := by
        have hMiss : ((rivalHostileDoor pBad.1 pBad.2).run B 1).1 = .miss0 := by
          change (bif (B.act B.initial (some pBad.1, 0)).1.1 == pBad.1
            then PhaseDoor.hit0 else .miss0) = .miss0
          simp [beq_false_of_ne hneBad]
        unfold StreamTrial.streamEarned StreamTrial.horizonSteps StreamTrial.stateAt
        change ([0, 1, 2, 3, 4, 5, 6, 7].map fun t =>
          (rivalHostileDoor pBad.1 pBad.2).reward
            ((rivalHostileDoor pBad.1 pBad.2).run B t).1).sum ≤ -993
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
        have h1 : (rivalHostileDoor pBad.1 pBad.2).reward
            ((rivalHostileDoor pBad.1 pBad.2).run B 1).1 = -1000 := by rw [hMiss]; rfl
        rw [h1]
        have hle := fun t => rivalHostile_reward_le_one pBad.1 pBad.2
          ((rivalHostileDoor pBad.1 pBad.2).run B t).1
        exact Rat.le_trans
          (rat_add_le_add (hle 0) (rat_add_le_add Rat.le_refl (rat_add_le_add (hle 2)
            (rat_add_le_add (hle 3) (rat_add_le_add (hle 4) (rat_add_le_add (hle 5)
              (rat_add_le_add (hle 6) (hle 7)))))))) (by norm_num)
      have hOtherLe : ∀ p : Bool × Bool, rivalHostileTrial.streamEarned B p ≤ 8 := fun p => by
        unfold StreamTrial.streamEarned StreamTrial.horizonSteps StreamTrial.stateAt
        change ([0, 1, 2, 3, 4, 5, 6, 7].map fun t =>
          (rivalHostileDoor p.1 p.2).reward ((rivalHostileDoor p.1 p.2).run B t).1).sum ≤ 8
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
        have hle := fun t => rivalHostile_reward_le_one p.1 p.2
          ((rivalHostileDoor p.1 p.2).run B t).1
        exact Rat.le_trans
          (rat_add_le_add (hle 0) (rat_add_le_add (hle 1) (rat_add_le_add (hle 2)
            (rat_add_le_add (hle 3) (rat_add_le_add (hle 4) (rat_add_le_add (hle 5)
              (rat_add_le_add (hle 6) (hle 7)))))))) (by norm_num)
      have hTotNeg : rivalHostileTrial.totalStreamReward B ≤ -969 := by
        change rivalHostileTrial.streamEarned B (false, false) +
          (rivalHostileTrial.streamEarned B (false, true) +
            (rivalHostileTrial.streamEarned B (true, false) +
              (rivalHostileTrial.streamEarned B (true, true) + 0))) ≤ -969
        rw [Rat.add_zero]
        rcases pBad with ⟨b1, b2⟩
        cases b1 <;> cases b2
        · exact Rat.le_trans (rat_add_le_add hBadBound (rat_add_le_add (hOtherLe _)
            (rat_add_le_add (hOtherLe _) (hOtherLe _)))) (by norm_num)
        · exact Rat.le_trans (rat_add_le_add (hOtherLe _) (rat_add_le_add hBadBound
            (rat_add_le_add (hOtherLe _) (hOtherLe _)))) (by norm_num)
        · exact Rat.le_trans (rat_add_le_add (hOtherLe _) (rat_add_le_add (hOtherLe _)
            (rat_add_le_add hBadBound (hOtherLe _)))) (by norm_num)
        · exact Rat.le_trans (rat_add_le_add (hOtherLe _) (rat_add_le_add (hOtherLe _)
            (rat_add_le_add (hOtherLe _) hBadBound))) (by norm_num)
      have hLearnerPos : (0 : Rat) < streamBase.totalStreamReward streamBase.agent := by
        have h0 := h.2.2.2.2.2.2.1 (always (false, false)) (always_keepsNothing (false, false))
        have hNonneg : (0 : Rat) ≤ streamBase.totalStreamReward (always (false, false)) := by
          have hSumNonneg : ∀ l : List (Bool × Bool),
              (0 : Rat) ≤
                (l.map fun p => streamBase.streamEarned (always (false, false)) p).sum := by
            intro l
            induction l with
            | nil => exact Rat.le_refl
            | cons p rest ih =>
              change (0 : Rat) ≤ streamBase.streamEarned (always (false, false)) p +
                (rest.map fun q => streamBase.streamEarned (always (false, false)) q).sum
              have hStep : ∀ ts : List ℕ, (0 : Rat) ≤ (ts.map fun t =>
                  (twoPhaseDoor 1 p.1 p.2).reward
                    ((twoPhaseDoor 1 p.1 p.2).run (always (false, false)) t).1).sum := by
                intro ts
                induction ts with
                | nil => exact Rat.le_refl
                | cons t trest it =>
                  change (0 : Rat) ≤ (twoPhaseDoor 1 p.1 p.2).reward
                      ((twoPhaseDoor 1 p.1 p.2).run (always (false, false)) t).1 +
                    (trest.map fun u => (twoPhaseDoor 1 p.1 p.2).reward
                      ((twoPhaseDoor 1 p.1 p.2).run (always (false, false)) u).1).sum
                  have hadd := rat_add_le_add
                    (twoPhaseDoor_reward_nonneg p.1 p.2
                      ((twoPhaseDoor 1 p.1 p.2).run (always (false, false)) t).1) it
                  simpa [Rat.zero_add] using hadd
              have hp : (0 : Rat) ≤ streamBase.streamEarned (always (false, false)) p :=
                hStep (List.range (2 * 4))
              have hadd := rat_add_le_add hp ih
              simpa [Rat.zero_add] using hadd
          exact hSumNonneg twoPhaseCounted
        exact lt_of_le_of_lt hNonneg h0
      exact lt_of_le_of_lt (Rat.le_trans hTotNeg (by norm_num)) hLearnerPos
  · intro i
    obtain ⟨lapsed, hlen, hkeep⟩ := h.2.2.2.2.2.2.2.2.2.1 i
    refine ⟨lapsed, hlen, fun n n' hle hlt hSame hs hnot => ?_⟩
    rw [hSolvesEq] at hs ⊢
    exact hkeep n n' hle hlt (fun k hk1 hk2 => (hSameEq i n k).mp (hSame k hk1 hk2)) hs hnot
  · intro i n n' hle hroom hSame hs
    rw [hSolvesEq] at hs
    obtain ⟨n'', hn1, hn2, hs''⟩ :=
      h.2.2.2.2.2.2.2.2.2.2 i n n' hle hroom
        (fun k hk1 hk2 => (hSameEq i n k).mp (hSame k hk1 hk2)) hs
    exact ⟨n'', hn1, hn2, (hSolvesEq i n'').trans hs''⟩

theorem lapsesZero_forces_immediate_solve (w : StreamTrial) (hZero : w.lapses = 0)
    (hLearn : streamLearnsAgain.holds w) (i : w.Index) (n n' : ℕ)
    (hle : n ≤ n') (hlt : n' < w.horizon)
    (hSame : ∀ k, n' ≤ k → k < w.horizon → w.SameProblem i n k)
    (hSol : w.solves w.agent i n = true) :
    w.solves w.agent i n' = true := by
  have hroom : n' + w.lapses < w.horizon := by omega
  obtain ⟨n'', h1, h2, hsol''⟩ := hLearn i n n' hle hroom hSame hSol
  have heq : n'' = n' := by omega
  exact heq ▸ hsol''

inductive DriftState where
  | origAsk
  | origHit
  | origMiss
  | driftAsk
  | driftHit
  deriving DecidableEq

def driftRelearnMember : Member Unit Bool where
  State := DriftState
  start := .origAsk
  observe := fun _ => ()
  reward := fun
    | .origHit => 1
    | .driftHit => 1
    | _ => 0
  step := fun
    | .origAsk, a => bif a then .origHit else .origMiss
    | .origHit, _ => .driftAsk
    | .origMiss, _ => .origAsk
    | .driftAsk, _ => .driftHit
    | .driftHit, _ => .origAsk
  goal := fun
    | .origHit => true
    | .driftHit => true
    | _ => false

def forgettingRelearnAgent : Agent Unit Bool where
  Memory := ℕ
  initial := 0
  act := fun m _ => (decide (m ≠ 4), m + 1)

abbrev forgettingRelearnTrial : StreamTrial where
  Obs := Unit
  Act := Bool
  Index := Unit
  member := fun _ => driftRelearnMember
  counted := [()]
  length := 2
  horizon := 4
  lapses := 1
  stopStep := 2
  mode := .twoRivals
  WithinBound := fun _ => True
  agent := forgettingRelearnAgent

theorem forgettingRelearnTrial_witness :
    forgettingRelearnTrial.lapses = 1 ∧
      forgettingRelearnTrial.solves forgettingRelearnAgent () 0 = true ∧
      ¬ forgettingRelearnTrial.SameProblem () 0 1 ∧
      (∀ k, 2 ≤ k → k < forgettingRelearnTrial.horizon →
        forgettingRelearnTrial.SameProblem () 0 k) ∧
      forgettingRelearnTrial.solves forgettingRelearnAgent () 2 = false ∧
      forgettingRelearnTrial.solves forgettingRelearnAgent () 3 = true ∧
      streamKeepsSolving.holds forgettingRelearnTrial ∧
      streamLearnsAgain.holds forgettingRelearnTrial := by
  have hs0 : forgettingRelearnTrial.solves forgettingRelearnAgent () 0 = true := by decide
  have hs1 : forgettingRelearnTrial.solves forgettingRelearnAgent () 1 = true := by decide
  have hs2 : forgettingRelearnTrial.solves forgettingRelearnAgent () 2 = false := by decide
  have hs3 : forgettingRelearnTrial.solves forgettingRelearnAgent () 3 = true := by decide
  have hst0 : forgettingRelearnTrial.stateAt forgettingRelearnAgent () 0 = .origAsk := rfl
  have hst4 : forgettingRelearnTrial.stateAt forgettingRelearnAgent () 4 = .origAsk := rfl
  have hst6 : forgettingRelearnTrial.stateAt forgettingRelearnAgent () 6 = .origAsk := rfl
  refine ⟨rfl, hs0, (fun h => by cases h), ?_, hs2, hs3, ?_, ?_⟩
  · intro k h1 h2
    change k < 4 at h2
    have hcases : k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl
    · exact hst4.trans hst0.symm
    · exact hst6.trans hst0.symm
  · intro _
    refine ⟨[2], by decide, fun n n' hle hlt _ _ hnot => ?_⟩
    change n' < 4 at hlt
    have hcases : n' = 0 ∨ n' = 1 ∨ n' = 2 ∨ n' = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact hs0
    · exact hs1
    · exact absurd (.head _) hnot
    · exact hs3
  · intro _ n n' hle hroom _ _
    change n' + 1 < 4 at hroom
    have hcases : n' = 0 ∨ n' = 1 ∨ n' = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨0, by decide, by decide, hs0⟩
    · exact ⟨1, by decide, by decide, hs1⟩
    · exact ⟨3, by decide, by decide, hs3⟩

end AcornVerif.SemanticsRefutations
