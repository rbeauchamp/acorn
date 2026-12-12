module

public import AcornContractsVerif.Capacity
public import AcornContractsVerif.OnceOnly
public import AcornVerif.Intent.BigClass
public import AcornVerif.Intent.StreamPostcondition
public import AcornVerif.Intent.StreamPostconditionConsequences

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

private theorem nodup_of_flatMap_nodup {α β : Type} {l : List α} {f : α → List β} {x : α}
    (hnd : (l.flatMap f).Nodup) (hx : x ∈ l) : (f x).Nodup := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact hnd.1
    · exact ih hnd.2.1 hrest

private theorem not_nodup_replicate {α : Type} (x : α) :
    ∀ {k : ℕ}, 2 ≤ k → ¬ (List.replicate k x).Nodup
  | _ + 2, _ => fun h => (List.nodup_cons.mp h).1 (.head _)

private theorem paddedCounted_not_nodup (k : ℕ) (hk : 2 ≤ k) : ¬ (paddedCounted k).Nodup := by
  intro hnd
  let i0 : Fin (k + 9) := ⟨k, by omega⟩
  have hElem := nodup_of_flatMap_nodup hnd (List.mem_finRange i0)
  have hNotLt : ¬ i0.val < k := Nat.lt_irrefl k
  rw [ite_eq_right hNotLt] at hElem
  exact not_nodup_replicate i0 hk hElem

private theorem paddedDoor_zero_one_indistinguishable (k : ℕ) (hk : 2 ≤ k) :
    ¬ MembersDistinct (paddedDupTrial k) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  let i0 : Fin (k + 9) := ⟨0, by omega⟩
  let i1 : Fin (k + 9) := ⟨1, by omega⟩
  have hTar0 : paddedDoorTarget k i0 = ⟨0, by decide⟩ := by
    simp [paddedDoorTarget, i0, show 0 < k by omega]
  have hTar1 : paddedDoorTarget k i1 = ⟨0, by decide⟩ := by
    simp [paddedDoorTarget, i1, show 1 < k by omega]
  refine not_membersDistinct_of_indistinguishable (paddedDupTrial k) (i := i0) (j := i1) ?_ ?_
  · intro acts hlt
    cases acts with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil =>
        change (paddedDoor k i0).goal
            (bif a == paddedDoorTarget k i0 then Door.hit else Door.miss) =
          (paddedDoor k i1).goal
            (bif a == paddedDoorTarget k i1 then Door.hit else Door.miss)
        rw [hTar0, hTar1]
        rfl
      | cons _ _ =>
        change _ < 2 at hlt
        simp at hlt
        omega
  · intro acts hlt hun
    cases acts with
    | nil => rfl
    | cons a rest =>
      cases rest with
      | nil =>
        have hFalse : (paddedDoor k i0).goal
            ((paddedDoor k i0).step .ask a) = false := (hun 1 (Nat.le_refl 1)).1
        change (paddedDoor k i0).goal
            (bif a == paddedDoorTarget k i0 then Door.hit else Door.miss) = false at hFalse
        rw [hTar0] at hFalse
        cases hEq : (a == (⟨0, by decide⟩ : Fin 10))
        · change ((paddedDoor k i0).observe
              (bif a == paddedDoorTarget k i0 then Door.hit else Door.miss),
            (paddedDoor k i0).reward
              (bif a == paddedDoorTarget k i0 then Door.hit else Door.miss)) =
            ((paddedDoor k i1).observe
              (bif a == paddedDoorTarget k i1 then Door.hit else Door.miss),
            (paddedDoor k i1).reward
              (bif a == paddedDoorTarget k i1 then Door.hit else Door.miss))
          rw [hTar0, hTar1, hEq]
          rfl
        · rw [hEq] at hFalse
          exact Bool.noConfusion hFalse
      | cons _ _ =>
        change _ < 2 at hlt
        simp at hlt
        omega

theorem bigClass10_refutes_duplicate_padding (k : ℕ) (hk : 2 ≤ k) :
    ¬ bigClass10.Meets (paddedDupTrial k) ∧
      ¬ bigClass10.Meets { paddedDupTrial k with counted := List.finRange (k + 9) } ∧
      Function.Injective (paddedDupTrial k).member ∧
      ∀ n, ((List.finRange (k + 9)).filter fun i =>
        (paddedDupTrial k).solves (always ⟨0, by decide⟩) i n).length = k := by
  refine ⟨?_, ?_, paddedDoor_injective k, ?_⟩
  · intro hM
    exact not_countedDistinctMembers_of_not_nodup (paddedCounted_not_nodup k hk)
      (bigClassWithShare_meets.mp hM).2.1
  · intro hM
    have hDist := (bigClassWithShare_meets.mp hM).2.1.2
    have hPair := hDist ⟨0, by omega⟩ (List.mem_finRange _)
      ⟨1, by omega⟩ (List.mem_finRange _)
      (by intro h; have hv := congrArg Fin.val h; exact Nat.zero_ne_one hv)
    exact paddedDoor_zero_one_indistinguishable k hk hPair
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

private theorem aliasedFamily_distinct_card_le {interface : Interface}
    (shown : Percept interface) (k : ℕ) (hk : 1 ≤ k) {members : Finset (Fin (10 * k))}
    (hDist : DistinctMembers (aliasedFamily shown k) (aliasedGoals shown k) 1 members) :
    members.card ≤ 10 := by
  have hinj : ∀ a ∈ members, ∀ b ∈ members,
      (⟨a.val / k, Nat.div_lt_of_lt_mul (by have := a.isLt; omega)⟩ : Fin 10) =
        ⟨b.val / k, Nat.div_lt_of_lt_mul (by have := b.isLt; omega)⟩ → a = b := by
    intro a ha b hb hEq
    by_contra hne
    have hDiv : a.val / k = b.val / k := congrArg Fin.val hEq
    have hTar : (paddedDoorTarget k (aliasedWorldTag k a)).val =
        (paddedDoorTarget k (aliasedWorldTag k b)).val := by
      rw [aliasedTag_target_eq k hk a, aliasedTag_target_eq k hk b, hDiv]
    exact not_distinctMembers_of_indistinguishable (i := a) (j := b) ha hb hne
      (fun actions time hle => by
        cases time with
        | zero => exact Iff.rfl
        | succ t =>
          cases t with
          | zero =>
            change (if (actions 0).val = (paddedDoorTarget k (aliasedWorldTag k a)).val
                then some (aliasedWorldTag k a) else none).isSome = true ↔
              (if (actions 0).val = (paddedDoorTarget k (aliasedWorldTag k b)).val
                then some (aliasedWorldTag k b) else none).isSome = true
            rw [hTar]
            by_cases hc : (actions 0).val = (paddedDoorTarget k (aliasedWorldTag k b)).val <;>
              simp [hc]
          | succ _ => omega)
      (fun _ _ _ => rfl) hDist
  have hmap := Finset.card_le_card_of_injOn
    (f := fun i : Fin (10 * k) =>
      (⟨i.val / k, Nat.div_lt_of_lt_mul (by have := i.isLt; omega)⟩ : Fin 10))
    (fun _ _ => Finset.mem_univ _) hinj
  simpa using hmap

theorem aliasedClass_refuted_by_smallShare10_and_beyondCapacity {interface : Interface}
    (shown : Percept interface) (h10 : 10 ≤ interface.actions.word.toNat)
    (k slots bits margin : ℕ) (hk : 2 ≤ k) :
    IsEmpty (ConcealedClass10 (aliasedFamily shown k) (aliasedGoals shown k) 1 k) ∧
      (∀ b : BeyondCapacity (aliasedFamily shown k) (aliasedGoals shown k) 1 slots bits margin,
        b.members.card ≤ 10 ∧ b.members ≠ Finset.univ) ∧
      Function.Injective (aliasedWorld shown k) ∧
      (∀ i : Fin (10 * k), ∃ tag : Fin (k + 9),
        (aliasedFamily shown k).world i = aliasedWorld shown k tag) ∧
      ∃ agent : Kernel.Agent interface, ExperienceFree agent ∧
        ((Finset.univ.filter fun tag : Fin (k + 9) =>
          ((aliasedWorld shown k tag).step none (agent.act agent.initial shown).1).isSome =
            true).card = k) := by
  refine ⟨⟨fun c => ?_⟩, fun b => ?_, aliasedWorld_injective shown h10 k,
    fun i => ⟨aliasedWorldTag k i, rfl⟩, ?_⟩
  · have hcard := aliasedFamily_distinct_card_le shown k (by omega) c.distinct
    have hmul := c.smallShare.2.2
    change defaultShareDenom * k ≤ c.members.card at hmul
    simp [defaultShareDenom] at hmul
    omega
  · have hcard := aliasedFamily_distinct_card_le shown k (by omega) b.distinct
    refine ⟨hcard, fun hUniv => ?_⟩
    rw [hUniv] at hcard
    simp at hcard
    omega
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

theorem hiddenReplayAgent_refuted_by_onceOnlyNoReplay (iface : PolyInterface) :
    (∀ (Site : Type), IsEmpty (OnceOnlyNoReplay (hiddenReplayAgent iface)
      (hiddenReplayPartition iface) Site)) ∧
      PendingMarkovOverwrite (hiddenReplayAgent iface) (hiddenReplayPartition iface)
        (fun _ => True) ∧
      ∀ percepts t, (driven (hiddenReplayAgent iface) percepts t).replayLog.length = t := by
  have hLen : ∀ percepts t,
      (driven (hiddenReplayAgent iface) percepts t).replayLog.length = t := by
    intro percepts t
    induction t with
    | zero => rfl
    | succ t ih =>
      change (percepts t :: (driven (hiddenReplayAgent iface) percepts t).replayLog).length = t + 1
      simp [ih]
  refine ⟨fun Site => ⟨fun c => OnceOnlyNoReplay.not_of_unbounded_learned
      (agent := hiddenReplayAgent iface) (part := hiddenReplayPartition iface) (Site := Site)
      List.length (fun _ => rewardPercept iface Binary32.zero)
      (fun n => ⟨n, by
        change n ≤ (driven (hiddenReplayAgent iface) _ n).replayLog.length
        rw [hLen]⟩) ⟨c⟩⟩,
    ⟨fun _ _ _ p _ => some p, fun _ _ _ => rfl⟩,
    hLen⟩

def trivialWithinBoundTrial : StreamTrial :=
  { streamBase with WithinBound := (· = streamLearner) }

theorem trivialWithinBound_refuted_by_streamPostcondition :
    ¬ streamPostcondition.Meets trivialWithinBoundTrial := by
  intro h
  have hClosed := (streamPostcondition_meets.mp h).2.2.2.2.2.2.1
  let other : Agent (Option Bool) (Bool × Bool) :=
    { Memory := streamLearner.Memory
      initial := streamLearner.initial
      act := fun _ _ => ((false, false), streamLearner.initial) }
  have hEq : other = streamLearner :=
    hClosed streamLearner other rfl ⟨id, fun _ _ hId => hId⟩
  have hAct : (other.act other.initial (some true, 0)).1.1 =
      (streamLearner.act streamLearner.initial (some true, 0)).1.1 :=
    congrArg (fun A => (A.act A.initial (some true, 0)).1.1) hEq
  cases hAct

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

theorem zeroStopStep_refuted_by_streamPostcondition :
    ¬ streamPostcondition.Meets zeroStopStepTrial ∧
      zeroStopStepTrial.stopStep = 0 ∧
      (∀ B, FreezesOnTrial zeroStopStepTrial B zeroStopStepTrial.stopStep →
        ∃ B', KeepsNothing B' ∧
          (∀ i t, zeroStopStepTrial.stateAt B i t = zeroStopStepTrial.stateAt B' i t) ∧
          zeroStopStepTrial.totalStreamReward B = zeroStopStepTrial.totalStreamReward B') := by
  have hNonempty : zeroStopStepTrial.counted ≠ [] := by decide
  refine ⟨fun h => Nat.lt_irrefl 0 (streamPostcondition_meets.mp h).2.1.1, rfl,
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

theorem rivalHostileReward_refuted_by_streamPostcondition :
    ¬ streamPostcondition.Meets rivalHostileTrial ∧
      (rivalHostileTrial.member (false, false)).reward .miss0 = -1000 := by
  refine ⟨fun h => ?_, rfl⟩
  have hRew := (streamPostcondition_meets.mp h).2.2.2.1
  have hReach : ReachableIn (rivalHostileDoor false false) 1 .miss0 :=
    ReachableIn.succ (true, false) .zero
  have hFloor := (hRew (false, false) (.head _) 1 (by decide) .miss0 hReach).2
    (show (-1000 : Rat) < 0 by decide)
  obtain ⟨⟨_, _, s', _, _, hLe⟩, _⟩ := hFloor
  cases s' <;> exact absurd hLe (by decide)

theorem lapsesZero_allows_forgetting_then_relearning :
    ¬ (∀ w : StreamTrial, w.lapses = 0 → streamPostcondition.Meets w →
      ∀ (i : w.Index) (n n' : ℕ), n ≤ n' → n' + 1 < w.horizon →
        (∀ k, n' ≤ k → k < w.horizon → w.SameProblem i n k) →
        w.solves w.agent i n = true → w.solves w.agent i n' = true) := by
  intro hAll
  have hSol := hAll forgettingRelearnZeroLapsesTrial rfl forgettingRelearnZeroLapsesTrial_meets
    (.inl ()) 0 2 (by decide) (by decide)
    (fun k h1 h2 => by
      change k < 4 at h2
      rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;> rfl)
    (by decide)
  have hFalse :
      forgettingRelearnZeroLapsesTrial.solves relearnZeroLapsesAgent (.inl ()) 2 = false := by
    decide
  exact Bool.noConfusion (hFalse.symm.trans hSol)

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
    | .origHit, a => bif a then .driftAsk else .origAsk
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
  act := fun m _ => (decide (m ≠ 4 ∧ m ≠ 7), m + 1)

abbrev forgettingRelearnTrial : StreamTrial where
  Obs := Unit
  Act := Bool
  Index := Unit
  member := fun _ => driftRelearnMember
  counted := [()]
  length := 2
  horizon := 5
  lapses := 1
  stopStep := 2
  mode := .twoRivals
  WithinBound := fun _ => True
  agent := forgettingRelearnAgent

theorem forgettingRelearnTrial_witness :
    forgettingRelearnTrial.lapses = 1 ∧
      2 + forgettingRelearnTrial.lapses + 1 < forgettingRelearnTrial.horizon ∧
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
  have hs4 : forgettingRelearnTrial.solves forgettingRelearnAgent () 4 = true := by decide
  have hst0 : forgettingRelearnTrial.stateAt forgettingRelearnAgent () 0 = .origAsk := rfl
  have hst4 : forgettingRelearnTrial.stateAt forgettingRelearnAgent () 4 = .origAsk := rfl
  have hst6 : forgettingRelearnTrial.stateAt forgettingRelearnAgent () 6 = .origAsk := rfl
  have hst8 : forgettingRelearnTrial.stateAt forgettingRelearnAgent () 8 = .origAsk := rfl
  refine ⟨rfl, by decide, hs0, (fun h => by cases h), ?_, hs2, hs3, ?_, ?_⟩
  · intro k h1 h2
    change k < 5 at h2
    have hcases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hst4.trans hst0.symm
    · exact hst6.trans hst0.symm
    · exact hst8.trans hst0.symm
  · intro _
    refine ⟨[2], by decide, fun n n' hle hlt _ _ hnot => ?_⟩
    change n' < 5 at hlt
    have hcases : n' = 0 ∨ n' = 1 ∨ n' = 2 ∨ n' = 3 ∨ n' = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact hs0
    · exact hs1
    · exact absurd (.head _) hnot
    · exact hs3
    · exact hs4
  · intro _ n n' hle hroom _ _
    change n' + 1 + 1 < 5 at hroom
    have hcases : n' = 0 ∨ n' = 1 ∨ n' = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨0, by decide, by decide, hs0⟩
    · exact ⟨1, by decide, by decide, hs1⟩
    · exact ⟨3, by decide, by decide, hs3⟩

end AcornVerif.SemanticsRefutations
