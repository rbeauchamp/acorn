module

public import AcornVerif.Intent.BigClassConsequences
public import AcornVerif.Intent.OneStream
public import AcornVerif.Intent.StreamPostconditionConsequences

@[expose] public section

namespace AcornVerif.Intent.MissionTheorem

open LeanIntent WorldInterface Postcondition BigClass OneStream

structure Rung extends Trial where
  updates : agent.Memory → Obs × Rat → List Update
  work : agent.Memory → Obs × Rat → Nat
  resume : agent.Memory → agent.Memory

def Rung.learner (r : Rung) (i : r.Index) : Learner :=
  OneStream.learner (r.member i).world r.agent r.updates r.work r.resume

structure Mission (r : Rung) : Prop where
  interface : ∀ i, worldInterface.Meets (couple (r.member i).world r.agent)
  big : bigClass.Meets r.toTrial
  stream : ∀ i, oneStream.Meets (r.learner i)
  achieves : postcondition.Meets r.toTrial

theorem Rung.interface_met (r : Rung) (i : r.Index) :
    worldInterface.Meets (couple (r.member i).world r.agent) :=
  couple_meets _ _ fun _ _ => trivial

theorem Mission.of_records {r : Rung} (big : bigClass.Meets r.toTrial)
    (stream : ∀ i, oneStream.Meets (r.learner i)) (achieves : postcondition.Meets r.toTrial) :
    Mission r :=
  ⟨r.interface_met, big, stream, achieves⟩

def MemoryBounded (r : Rung) : Prop :=
  ∃ L : List r.agent.Memory, ∀ i ins t s (m : r.agent.Memory),
    (r.learner i).Reaches ins t s m → m ∈ L

def WorkBounded (r : Rung) : Prop :=
  ∃ W : Nat, ∀ i ins t s m, (r.learner i).Takes ins t s m →
    (r.learner i).stepWork s m (ins t) ≤ W ∧ ((r.learner i).stepUpdates s m (ins t)).length ≤ W

def LearnsOnArrival (r : Rung) : Prop :=
  ∀ i, learnsOnArrival.holds (r.learner i)

def KeepsDiscipline (r : Rung) : Prop :=
  ∀ i, learnsEveryStep.holds (r.learner i) ∧ plansEveryStep.holds (r.learner i) ∧
    neverResetsItself.holds (r.learner i) ∧ resumesWhereStopped.holds (r.learner i)

theorem Rung.stream_met {r : Rung} (memory : MemoryBounded r) (work : WorkBounded r)
    (once : LearnsOnArrival r) (discipline : KeepsDiscipline r) :
    ∀ i, oneStream.Meets (r.learner i) := by
  obtain ⟨L, held⟩ := memory
  obtain ⟨W, spent⟩ := work
  exact fun i => oneStream_meets.mpr ⟨once i, ⟨W, spent i⟩, ⟨L, held i⟩, (discipline i).1,
    (discipline i).2.1, (discipline i).2.2.1, fun _ _ _ _ _ => rfl, (discipline i).2.2.2⟩

theorem six_memories : ∀ m : Option Bool × Bool, m ∈ ([(none, false), (none, true),
    (some false, false), (some false, true), (some true, false), (some true, true)] :
      List (Option Bool × Bool)) := by
  rintro ⟨_ | _ | _, _ | _⟩ <;> decide

theorem finder_finite : ∃ L : List finder.Memory, ∀ m, m ∈ L :=
  ⟨_, six_memories⟩

def doorsRung (total : List Rat → Rat) (pay : Rat) : Rung where
  toTrial := doors total pay finder
  updates := fun _ _ => [.learn (.stream 0), .other]
  work := fun _ _ => 2
  resume := id

theorem doors_mission (total : List Rat → Rat) (pay : Rat) (h : Fair total pay) :
    Mission (doorsRung total pay) :=
  Mission.of_records (doors_big total pay finder)
    (fun _ => learner_meets _ _ _ _ _ (fun _ _ => Nat.le_refl _)
      (fun _ _ d hd => by
        rcases List.mem_cons.mp hd with h1 | h2
        · exact Update.learn.inj h1
        · exact nomatch List.mem_singleton.mp h2)
      ⟨2, fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩⟩ finder_finite
      (.inl fun _ _ => ⟨_, List.mem_cons_self⟩)
      (.inr fun _ _ hp => by
        rcases List.mem_cons.mp hp with h1 | h2
        · exact nomatch h1
        · exact nomatch List.mem_singleton.mp h2)
      (fun _ _ hr => by
        rcases List.mem_cons.mp hr with h1 | h2
        · exact nomatch h1
        · exact nomatch List.mem_singleton.mp h2)
      fun _ => rfl)
    (doors_finder_meets total pay h)

abbrev ModeAMission (r : Rung) : Prop :=
  Mission r

structure ModeABoundedMission (r : Rung) : Prop where
  interface : ∀ i, worldInterface.Meets (couple (r.member i).world r.agent)
  big : bigClass.Meets r.toTrial
  stream : ∀ i, oneStream.Meets (r.learner i)
  achieves : boundedPostcondition.Meets r.toTrial

theorem ModeABoundedMission.of_records {r : Rung} (big : bigClass.Meets r.toTrial)
    (stream : ∀ i, oneStream.Meets (r.learner i))
    (achieves : boundedPostcondition.Meets r.toTrial) :
    ModeABoundedMission r :=
  ⟨r.interface_met, big, stream, achieves⟩

theorem doors_modeABounded_mission (total : List Rat → Rat) (pay : Rat) (h : Fair total pay) :
    ModeABoundedMission (doorsRung total pay) :=
  ModeABoundedMission.of_records (doors_big total pay finder)
    (doors_mission total pay h).stream
    (doors_finder_meets_bounded total pay h)

structure StreamRung extends StreamPostcondition.StreamTrial where
  available : (i : Index) → (member i).State → Act → Prop
  updates : agent.Memory → Obs × Rat → List Update
  work : agent.Memory → Obs × Rat → Nat
  resume : agent.Memory → agent.Memory

abbrev StreamRung.memberWorld (r : StreamRung) (i : r.Index) : WorldInterface.World where
  State := (r.member i).State
  Obs := r.Obs
  Act := r.Act
  start := (r.member i).start
  observe := (r.member i).observe
  reward := (r.member i).reward
  available := r.available i
  step := (r.member i).step

abbrev StreamRung.toBigClassTrial (r : StreamRung) : Postcondition.Trial where
  Obs := r.Obs
  Act := r.Act
  Index := r.Index
  member := r.member
  counted := r.counted
  length := r.length
  total := List.sum
  horizon := r.horizon
  lapses := r.lapses
  agent := r.agent

def StreamRung.learner (r : StreamRung) (i : r.Index) : Learner :=
  OneStream.learner (r.memberWorld i) r.agent r.updates r.work r.resume

theorem StreamRung.interface_of_available (r : StreamRung) (i : r.Index)
    (hanswer : ∀ s m, r.available i s
      (r.agent.act m ((r.member i).observe s, (r.member i).reward s)).1) :
    worldInterface.Meets (couple (r.memberWorld i) r.agent) :=
  couple_meets (r.memberWorld i) r.agent hanswer

structure ModeBMission (r : StreamRung) : Prop where
  interface : ∀ i, worldInterface.Meets (couple (r.memberWorld i) r.agent)
  big : bigClass10.Meets r.toBigClassTrial
  stream : ∀ i, oneStream.Meets (r.learner i)
  achieves : StreamPostcondition.streamPostcondition.Meets r.toStreamTrial

theorem ModeBMission.of_records {r : StreamRung}
    (interface : ∀ i, worldInterface.Meets (couple (r.memberWorld i) r.agent))
    (big : bigClass10.Meets r.toBigClassTrial)
    (stream : ∀ i, oneStream.Meets (r.learner i))
    (achieves : StreamPostcondition.streamPostcondition.Meets r.toStreamTrial) :
    ModeBMission r :=
  ⟨interface, big, stream, achieves⟩

theorem ModeBMission.bigClass_met {r : StreamRung} (m : ModeBMission r) :
    bigClass.Meets r.toBigClassTrial :=
  bigClassWithShare_implies_bigClass m.big

theorem ModeBMission.not_freezes {r : StreamRung} (m : ModeBMission r) :
    ¬ StreamPostcondition.FreezesOnTrial r.toStreamTrial r.agent r.stopStep :=
  StreamPostcondition.streamLearnerNotFreezes_holds r.toStreamTrial m.achieves

theorem ModeBMission.threeRivals_not_rewardDriven {r : StreamRung}
    (hMode : r.mode = .threeRivals) (m : ModeBMission r) :
    ¬ StreamPostcondition.RewardDriven r.agent :=
  StreamPostcondition.streamThreeRivals_refuses_rewardDriven hMode m.achieves

theorem ModeBMission.threeRivals_perceivingDecides {r : StreamRung}
    (hMode : r.mode = .threeRivals) (m : ModeBMission r) :
    StreamPostcondition.PerceivingDecidesPromise r.toStreamTrial :=
  StreamPostcondition.streamThreeRivalsPerceivingDecidesPromise_holds r.toStreamTrial m.achieves
    hMode

def natRat : Nat → Rat
  | 0 => 0
  | n + 1 => natRat n + 1

private theorem natRat_add (a : Nat) : ∀ b, natRat (a + b) = natRat a + natRat b
  | 0 => (Rat.add_zero _).symm
  | b + 1 => by
    change natRat (a + b) + 1 = natRat a + (natRat b + 1)
    rw [natRat_add a b, Rat.add_assoc]

private theorem natRat_lt_succ (n : Nat) : natRat n < natRat (n + 1) := by
  have h1 : (0 : Rat) < 1 := by decide
  have h2 := (Rat.add_lt_add_left (c := natRat n)).mpr h1
  rwa [Rat.add_zero] at h2

private theorem rat_lt_trans {x y z : Rat} (h1 : x < y) (h2 : y < z) : x < z :=
  Rat.not_le.mp fun hzx => Rat.not_le.mpr h1 (Rat.le_trans (Rat.le_of_lt h2) hzx)

private theorem natRat_lt {a b : Nat} (h : a < b) : natRat a < natRat b := by
  induction h with
  | refl => exact natRat_lt_succ a
  | @step m _ ih => exact rat_lt_trans ih (natRat_lt_succ m)

private theorem list_sum_natRat {α : Type} (l : List α) (f : α → Nat) :
    (l.map fun x => natRat (f x)).sum = natRat (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, ← natRat_add]

private theorem list_sum_nat_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem list_sum_nat_comm {α β : Type} (xs : List α) (ys : List β)
    (f : α → β → Nat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons _ rest ih =>
      simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, Nat.zero_add] at ih ⊢
      exact ih
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, list_sum_nat_add, ih]

private theorem list_sum_nat_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (.head _)
    have hr := ih fun x hx => h x (.tail _ hx)
    omega

private theorem list_sum_nat_le_mul {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h a (.head _)
    have hr := ih fun x hx => h x (.tail _ hx)
    omega

private theorem list_sum_nat_range_mul2 (f : Nat → Nat) :
    ∀ h, ((List.range (2 * h)).map f).sum =
      ((List.range h).map fun n => f (2 * n) + f (2 * n + 1)).sum
  | 0 => rfl
  | h + 1 => by
    have hmul : 2 * (h + 1) = 2 * h + 1 + 1 := by omega
    rw [hmul, List.range_succ, List.range_succ, List.range_succ]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, list_sum_nat_range_mul2 f h]
    omega

private theorem list_sum_nat_range_mul3 (f : Nat → Nat) :
    ∀ h, ((List.range (3 * h)).map f).sum =
      ((List.range h).map fun n => f (3 * n) + f (3 * n + 1) + f (3 * n + 2)).sum
  | 0 => rfl
  | h + 1 => by
    have hmul : 3 * (h + 1) = 3 * h + 1 + 1 + 1 := by omega
    rw [hmul, List.range_succ, List.range_succ, List.range_succ, List.range_succ]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, list_sum_nat_range_mul3 f h]
    omega

private theorem list_sum_nat_unique_add {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (target : α) (f : α → Nat) (bound : Nat) (h0 : ∀ x ∈ l, x ≠ target → f x = 0)
    (ht : f target ≤ bound) : (l.map f).sum ≤ bound := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases ha : a = target
    · subst ha
      have hrest : (rest.map f).sum = 0 := by
        have hle := list_sum_nat_le_mul rest f 0 fun x hx =>
          Nat.le_of_eq (h0 x (.tail _ hx) fun h => hnd.1 (h ▸ hx))
        omega
      omega
    · have hfa : f a = 0 := h0 a (.head _) ha
      have hrest := ih hnd.2 fun x hx hne => h0 x (.tail _ hx) hne
      omega

private theorem list_nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l hits : List α), l.Nodup → (∀ x ∈ l, x ∈ hits) → l.length ≤ hits.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, hits, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ hits := hsub a (.head _)
    have hsub' : ∀ x ∈ rest, x ∈ hits.erase a := fun x hx => by
      have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (.tail _ hx))
    have ih := list_nodup_length_le_of_subset rest (hits.erase a) hnd.2 hsub'
    have hpos : 0 < hits.length := List.length_pos_of_mem ha
    have her : (hits.erase a).length = hits.length - 1 := List.length_erase_of_mem ha
    simp only [List.length_cons]
    omega

private theorem list_filter_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [List.filter_cons]
    cases hp : p a
    · cases hq : q a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih fun x hx => h x (.tail _ hx)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hr := ih fun x hx => h x (.tail _ hx)
        omega
    · have hq := h a (.head _) hp
      simp only [hq, ↓reduceIte, List.length_cons]
      exact Nat.succ_le_succ (ih fun x hx => h x (.tail _ hx))

private theorem list_filter_eq_le_one {α : Type} [DecidableEq α] (l : List α)
    (hnd : l.Nodup) (x : α) : (l.filter fun y => decide (y = x)).length ≤ 1 := by
  induction l with
  | nil => exact Nat.zero_le 1
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    by_cases ha : a = x
    · subst ha
      have h0 : rest.filter (fun y => decide (y = a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        have hne : y ≠ a := fun h => hnd.1 (h ▸ hy)
        simp [hne]
      simp [h0]
    · simp [ha, ih hnd.2]

private theorem list_sum_nat_split_mem {α : Type} [DecidableEq α] (l hits : List α)
    (hnd : l.Nodup) (f : α → Nat) (c : Nat) (target : Option α) (cNew : Nat)
    (hHit : ∀ x ∈ l, x ∈ hits → f x ≤ c)
    (hNew : ∀ x ∈ l, x ∉ hits → target = some x → f x ≤ cNew)
    (hMiss : ∀ x ∈ l, x ∉ hits → target ≠ some x → f x = 0) :
    (l.map f).sum ≤ hits.length * c + cNew := by
  have hpart : ∀ x ∈ l, f x ≤ (if x ∈ hits then c else 0) +
      (if target = some x then cNew else 0) := by
    intro x hx
    by_cases hm : x ∈ hits
    · simp only [hm, ↓reduceIte]
      have h1 := hHit x hx hm
      omega
    · simp only [hm, ↓reduceIte, Nat.zero_add]
      by_cases ht : target = some x
      · simp only [ht, ↓reduceIte]
        exact hNew x hx hm ht
      · simp only [ht, ↓reduceIte]
        exact Nat.le_of_eq (hMiss x hx hm ht)
  have hsum := list_sum_nat_le l f _ hpart
  rw [list_sum_nat_add] at hsum
  have h1 : (l.map fun x => if x ∈ hits then c else 0).sum ≤ hits.length * c := by
    have hfilt : ∀ xs : List α, (xs.map fun x => if x ∈ hits then c else 0).sum =
        (xs.filter fun x => decide (x ∈ hits)).length * c := by
      intro xs
      induction xs with
      | nil => simp
      | cons a rest ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases ha : a ∈ hits
        · simp only [ha, decide_true, ↓reduceIte, List.length_cons, Nat.succ_mul, ih]
          omega
        · simp only [ha, decide_false, ↓reduceIte, Bool.false_eq_true, Nat.zero_add, ih]
    rw [hfilt l]
    have hsub : ∀ x ∈ l.filter (fun x => decide (x ∈ hits)), x ∈ hits := fun x hx =>
      of_decide_eq_true (List.mem_filter.mp hx).2
    have hndF : (l.filter fun x => decide (x ∈ hits)).Nodup := hnd.filter _
    exact Nat.mul_le_mul_right c (list_nodup_length_le_of_subset _ hits hndF hsub)
  have h2 : (l.map fun x => if target = some x then cNew else 0).sum ≤ cNew := by
    cases target with
    | none =>
      have h0 := list_sum_nat_le_mul l (fun x => if (none : Option α) = some x then cNew else 0) 0
        (fun _ _ => by simp)
      omega
    | some t =>
      exact list_sum_nat_unique_add l hnd t _ cNew
        (fun x _ hne => by
          have : some t ≠ some x := fun h => hne (Option.some.inj h).symm
          simp [this])
        (by simp)
  omega

private theorem freezesAfterMemory_canon {Obs Act : Type} (B : Agent Obs Act)
    (g₀ : Obs × Rat) (m₀ : B.Memory) (hF : StreamPostcondition.FreezesAfterMemory B m₀) :
    ∀ {M : Member Obs Act} (cutoff : Nat), (M.run B cutoff).2 = m₀ →
      ∀ t, cutoff ≤ t →
        (M.run B t).2 =
          StreamPostcondition.advanceIter (fun m => (B.act m g₀).2) m₀ (t - cutoff) := by
  obtain ⟨adv, hadv⟩ := hF
  have hIter : ∀ k, StreamPostcondition.advanceIter adv m₀ k =
      StreamPostcondition.advanceIter (fun m => (B.act m g₀).2) m₀ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change adv (StreamPostcondition.advanceIter adv m₀ k) =
        (B.act (StreamPostcondition.advanceIter (fun m => (B.act m g₀).2) m₀ k) g₀).2
      rw [← ih, ← hadv k g₀]
  intro M cutoff hcut t hle
  have hlaw : ∀ (later : Nat) (g : Obs × Rat),
      (B.act (StreamPostcondition.advanceIter adv (M.run B cutoff).2 later) g).2 =
        adv (StreamPostcondition.advanceIter adv (M.run B cutoff).2 later) := by
    rw [hcut]
    exact hadv
  have hrun := StreamPostcondition.freezesAfterMemory_memoryAt M B cutoff hlaw (t - cutoff)
  have hsub : cutoff + (t - cutoff) = t := Nat.add_sub_of_le hle
  rw [hsub, hcut] at hrun
  exact hrun.trans (hIter (t - cutoff))

inductive CueState where
  | ask
  | hit1
  | miss1
  | hit2
  | miss2
  deriving DecidableEq

inductive CueAct where
  | pick (d : Fin 10)
  | follow (b : Bool)
  | illegal
  deriving DecidableEq

def cueAvailable : CueState → CueAct → Prop
  | .ask, .pick _ => True
  | .hit1, .follow _ => True
  | .miss1, .follow false => True
  | .hit2, .follow false => True
  | .miss2, .follow false => True
  | _, _ => False

def cueRewardNat : CueState → Nat
  | .hit1 => 1
  | .hit2 => 1
  | _ => 0

def cueRewardRat : CueState → Rat
  | .hit1 => 1
  | .hit2 => 1
  | _ => 0

private theorem cueRewardRat_eq_natRat (s : CueState) :
    cueRewardRat s = natRat (cueRewardNat s) := by
  cases s <;> simp [cueRewardRat, cueRewardNat, natRat, Rat.zero_add]

def cueRevealDoor (door : Fin 10) (follow : Bool) : Member (Option Bool) CueAct where
  State := CueState
  start := .ask
  observe := fun
    | .hit1 => some follow
    | _ => none
  reward := cueRewardRat
  step := fun
    | .ask, .pick d => bif d == door then .hit1 else .miss1
    | .ask, _ => .miss1
    | .hit1, .follow b => bif b == follow then .hit2 else .miss2
    | .hit1, _ => .miss2
    | .miss1, _ => .miss2
    | .hit2, _ => .ask
    | .miss2, _ => .ask
  goal := fun
    | .hit1 => true
    | .hit2 => true
    | _ => false

def cueRefWorld : Member (Option Bool) CueAct where
  State := CueState
  start := .ask
  observe := fun _ => none
  reward := fun _ => 0
  step := fun
    | .ask, _ => .miss1
    | .hit1, _ => .miss2
    | .miss1, _ => .miss2
    | .hit2, _ => .ask
    | .miss2, _ => .ask
  goal := fun _ => false

def cueCounted : List (Fin 10 × Bool) :=
  (List.finRange 10).flatMap fun d => [(d, false), (d, true)]

def cueMemoryBound (A : Agent (Option Bool) CueAct) : Prop :=
  ∃ L : List A.Memory, L.length ≤ 60 ∧ ∀ m, m ∈ L

abbrev cueRevealLearner : Agent (Option Bool) CueAct where
  Memory := Fin 10 × Bool × Fin 3
  initial := (⟨0, by decide⟩, false, ⟨0, by decide⟩)
  act := fun m g =>
    match m.2.2.val with
    | 0 => (.pick m.1, (m.1, m.2.1, ⟨1, by decide⟩))
    | 1 =>
      match g.1 with
      | some b => (.follow b, (m.1, true, ⟨2, by decide⟩))
      | none =>
        (.follow false,
          (⟨(m.1.val + 1) % 10, Nat.mod_lt _ (by decide)⟩, false, ⟨2, by decide⟩))
    | _ => (.follow false, (m.1, m.2.1, ⟨0, by decide⟩))

abbrev cueStreamTrial : StreamPostcondition.StreamTrial where
  Obs := Option Bool
  Act := CueAct
  Index := Fin 10 × Bool
  member := fun p => cueRevealDoor p.1 p.2
  counted := cueCounted
  length := 3
  horizon := 11
  lapses := 0
  stopStep := 3
  mode := .threeRivals
  WithinBound := cueMemoryBound
  agent := cueRevealLearner

abbrev streamBaseRung : StreamRung where
  toStreamTrial := cueStreamTrial
  available := fun _ => cueAvailable
  updates := fun _ _ => [.learn (.stream 0), .other]
  work := fun _ _ => 2
  resume := id

private theorem cueRevealDoor_mod3 (door : Fin 10) (follow : Bool)
    (A : Agent (Option Bool) CueAct) :
    ∀ t,
      (t % 3 = 0 → ((cueRevealDoor door follow).run A t).1 = .ask) ∧
      (t % 3 = 1 → ((cueRevealDoor door follow).run A t).1 = .hit1 ∨
        ((cueRevealDoor door follow).run A t).1 = .miss1) ∧
      (t % 3 = 2 → ((cueRevealDoor door follow).run A t).1 = .hit2 ∨
        ((cueRevealDoor door follow).run A t).1 = .miss2)
  | 0 => ⟨fun _ => rfl, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | t + 1 => by
    obtain ⟨h0, h1, h2⟩ := cueRevealDoor_mod3 door follow A t
    refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
    · have ht2 : t % 3 = 2 := by omega
      rcases h2 ht2 with hs | hs
      · change (cueRevealDoor door follow).step ((cueRevealDoor door follow).run A t).1 _ = .ask
        rw [hs]; rfl
      · change (cueRevealDoor door follow).step ((cueRevealDoor door follow).run A t).1 _ = .ask
        rw [hs]; rfl
    · have ht0 : t % 3 = 0 := by omega
      have hs := h0 ht0
      change (cueRevealDoor door follow).step ((cueRevealDoor door follow).run A t).1 _ = .hit1 ∨
        (cueRevealDoor door follow).step ((cueRevealDoor door follow).run A t).1 _ = .miss1
      rw [hs]
      cases (A.act ((cueRevealDoor door follow).run A t).2 _).1 with
      | pick d => cases h : (d == door) <;> simp [cueRevealDoor, h]
      | follow _ => right; rfl
      | illegal => right; rfl
    · have ht1 : t % 3 = 1 := by omega
      rcases h1 ht1 with hs | hs
      · change (cueRevealDoor door follow).step ((cueRevealDoor door follow).run A t).1 _ =
            .hit2 ∨
          (cueRevealDoor door follow).step ((cueRevealDoor door follow).run A t).1 _ = .miss2
        rw [hs]
        cases (A.act ((cueRevealDoor door follow).run A t).2 _).1 with
        | follow b => cases h : (b == follow) <;> simp [cueRevealDoor, h]
        | pick _ => right; rfl
        | illegal => right; rfl
      · right
        change (cueRevealDoor door follow).step ((cueRevealDoor door follow).run A t).1 _ = .miss2
        rw [hs]; rfl

private theorem cueRevealDoor_start_3n (door : Fin 10) (follow : Bool)
    (A : Agent (Option Bool) CueAct) (n : Nat) :
    ((cueRevealDoor door follow).run A (3 * n)).1 = .ask :=
  (cueRevealDoor_mod3 door follow A (3 * n)).1 (by omega)

private theorem cueRevealDoor_run_ref (door : Fin 10) (follow : Bool)
    (A : Agent (Option Bool) CueAct) :
    ∀ t, (∀ u, u ≤ t → (cueRevealDoor door follow).goal
        ((cueRevealDoor door follow).run A u).1 = false) →
      (cueRevealDoor door follow).run A t = cueRefWorld.run A t
  | 0, _ => rfl
  | t + 1, hun => by
    have ih := cueRevealDoor_run_ref door follow A t fun u hu => hun u (Nat.le_succ_of_le hu)
    have hgt := hun t (Nat.le_succ t)
    have hg1 := hun (t + 1) (Nat.le_refl _)
    change (cueRevealDoor door follow).next A ((cueRevealDoor door follow).run A t) =
      cueRefWorld.next A (cueRefWorld.run A t)
    rw [ih] at hgt ⊢
    rcases hpair : cueRefWorld.run A t with ⟨s, m⟩
    rw [hpair] at hgt
    cases s with
    | hit1 => exact Bool.noConfusion hgt
    | hit2 => exact Bool.noConfusion hgt
    | miss1 => rfl
    | miss2 => rfl
    | ask =>
      change ((cueRevealDoor door follow).step .ask (A.act m (none, 0)).1,
        (A.act m (none, 0)).2) = (.miss1, (A.act m (none, 0)).2)
      have hnext : ((cueRevealDoor door follow).run A (t + 1)).1 =
          (cueRevealDoor door follow).step .ask (A.act m (none, 0)).1 := by
        change ((cueRevealDoor door follow).next A ((cueRevealDoor door follow).run A t)).1 = _
        rw [ih, hpair]; rfl
      rw [hnext] at hg1
      cases ha : (A.act m (none, 0)).1 with
      | pick d =>
        cases heq : (d == door)
        · simp [cueRevealDoor, heq]
        · simp [cueRevealDoor, ha, heq] at hg1
      | follow _ => rfl
      | illegal => rfl

private theorem cueRevealDoor_keepsNothing_mem (door : Fin 10) (follow : Bool)
    (B : Agent (Option Bool) CueAct) (hK : KeepsNothing B) :
    ∀ t, ((cueRevealDoor door follow).run B t).2 =
      StreamPostcondition.advanceIter (fun m => (B.act m (none, 0)).2) B.initial t
  | 0 => rfl
  | t + 1 => by
    change (B.act ((cueRevealDoor door follow).run B t).2 _).2 =
      (B.act (StreamPostcondition.advanceIter (fun m => (B.act m (none, 0)).2) B.initial t)
        (none, 0)).2
    rw [cueRevealDoor_keepsNothing_mem door follow B hK t]
    exact hK _ _ _

private theorem cueRevealDoor_attempt_zero_of_ne (door : Fin 10) (follow : Bool)
    (A : Agent (Option Bool) CueAct) (n : Nat)
    (hne : (A.act ((cueRevealDoor door follow).run A (3 * n)).2 (none, 0)).1 ≠ .pick door) :
    ((cueRevealDoor door follow).run A (3 * n + 1)).1 = .miss1 ∧
      ((cueRevealDoor door follow).run A (3 * n + 2)).1 = .miss2 := by
  have h3n := cueRevealDoor_start_3n door follow A n
  have h1 : ((cueRevealDoor door follow).run A (3 * n + 1)).1 = .miss1 := by
    change (cueRevealDoor door follow).step ((cueRevealDoor door follow).run A (3 * n)).1
      (A.act ((cueRevealDoor door follow).run A (3 * n)).2
        ((cueRevealDoor door follow).observe ((cueRevealDoor door follow).run A (3 * n)).1,
          (cueRevealDoor door follow).reward ((cueRevealDoor door follow).run A (3 * n)).1)).1 =
      .miss1
    rw [h3n]
    change (cueRevealDoor door follow).step .ask
      (A.act ((cueRevealDoor door follow).run A (3 * n)).2 (none, 0)).1 = .miss1
    cases ha : (A.act ((cueRevealDoor door follow).run A (3 * n)).2 (none, 0)).1 with
    | pick d =>
      have hd : (d == door) = false := beq_false_of_ne fun h => hne (ha.trans (congrArg _ h))
      simp [cueRevealDoor, hd]
    | follow _ => rfl
    | illegal => rfl
  refine ⟨h1, ?_⟩
  change (cueRevealDoor door follow).step ((cueRevealDoor door follow).run A (3 * n + 1)).1 _ =
    .miss2
  rw [h1]; rfl

private theorem cueRevealDoor_attempt_hit_bound (door : Fin 10) (follow : Bool)
    (A : Agent (Option Bool) CueAct) (n : Nat) :
    cueRewardNat ((cueRevealDoor door follow).run A (3 * n)).1 +
      cueRewardNat ((cueRevealDoor door follow).run A (3 * n + 1)).1 +
      cueRewardNat ((cueRevealDoor door follow).run A (3 * n + 2)).1 ≤ 2 := by
  rw [cueRevealDoor_start_3n door follow A n]
  cases ((cueRevealDoor door follow).run A (3 * n + 1)).1 <;>
    cases ((cueRevealDoor door follow).run A (3 * n + 2)).1 <;> decide

private theorem cueStreamTrial_bigClass10 : bigClass10.Meets streamBaseRung.toBigClassTrial := by
  refine bigClassWithShare_meets.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A p n
    refine ⟨[.pick p.1], show 1 < 3 by decide, ?_⟩
    change (cueRevealDoor p.1 p.2).goal
      ((cueRevealDoor p.1 p.2).step ((cueRevealDoor p.1 p.2).run A (3 * n)).1 (.pick p.1)) = true
    rw [cueRevealDoor_start_3n p.1 p.2 A n]
    simp [cueRevealDoor]
  · refine ⟨by decide, fun (p : Fin 10 × Bool) _ (q : Fin 10 × Bool) _ hne => ?_⟩
    by_cases hd : p.1 = q.1
    · have hb : p.2 ≠ q.2 := fun h => hne (Prod.ext hd h)
      refine ⟨[.pick p.1, .follow p.2], show 2 < 3 by decide, .inl ?_⟩
      change (cueRevealDoor p.1 p.2).goal
          ((cueRevealDoor p.1 p.2).step
            ((cueRevealDoor p.1 p.2).step .ask (.pick p.1)) (.follow p.2)) ≠
        (cueRevealDoor q.1 q.2).goal
          ((cueRevealDoor q.1 q.2).step
            ((cueRevealDoor q.1 q.2).step .ask (.pick p.1)) (.follow p.2))
      rw [← hd]
      simp [cueRevealDoor, beq_false_of_ne hb]
    · refine ⟨[.pick p.1], show 1 < 3 by decide, .inl ?_⟩
      change (cueRevealDoor p.1 p.2).goal ((cueRevealDoor p.1 p.2).step .ask (.pick p.1)) ≠
        (cueRevealDoor q.1 q.2).goal ((cueRevealDoor q.1 q.2).step .ask (.pick p.1))
      simp [cueRevealDoor, beq_false_of_ne hd]
  · refine single_situation_implies_situatedConcealedSmallShare ?_ ?_
    · refine ⟨cueRefWorld, fun A p t hun => ?_⟩
      unfold BigClass.given
      have hr := cueRevealDoor_run_ref p.1 p.2 A t hun
      have hgt : (cueRevealDoor p.1 p.2).goal ((cueRevealDoor p.1 p.2).run A t).1 = false :=
        hun t (Nat.le_refl t)
      rw [hr] at hgt ⊢
      cases hs : (cueRefWorld.run A t).1 with
      | hit1 => rw [hs] at hgt; exact Bool.noConfusion hgt
      | hit2 => rw [hs] at hgt; exact Bool.noConfusion hgt
      | ask => simp [cueRevealDoor, cueRefWorld, cueRewardRat]
      | miss1 => simp [cueRevealDoor, cueRefWorld, cueRewardRat]
      | miss2 => simp [cueRevealDoor, cueRefWorld, cueRewardRat]
    · refine ⟨by decide, by decide, 2, by decide, fun B hK n => ?_⟩
      let m0 := StreamPostcondition.advanceIter (fun m => (B.act m (none, 0)).2) B.initial (3 * n)
      have hsol : ∀ p : Fin 10 × Bool,
          streamBaseRung.toBigClassTrial.solves B p n = true →
            (B.act m0 (none, 0)).1 = .pick p.1 := by
        intro p hs
        apply Classical.byContradiction
        intro hne
        have hm : ((cueRevealDoor p.1 p.2).run B (3 * n)).2 = m0 :=
          cueRevealDoor_keepsNothing_mem p.1 p.2 B hK (3 * n)
        obtain ⟨h1, h2⟩ := cueRevealDoor_attempt_zero_of_ne p.1 p.2 B n (hm.symm ▸ hne)
        have h0 := cueRevealDoor_start_3n p.1 p.2 B n
        unfold Trial.solves Trial.attemptTimes Trial.stateAt at hs
        change ((cueRevealDoor p.1 p.2).goal ((cueRevealDoor p.1 p.2).run B (3 * n + 0)).1 ||
          ((cueRevealDoor p.1 p.2).goal ((cueRevealDoor p.1 p.2).run B (3 * n + 1)).1 ||
            ((cueRevealDoor p.1 p.2).goal ((cueRevealDoor p.1 p.2).run B (3 * n + 2)).1 ||
              false))) = true at hs
        simp only [Nat.add_zero] at hs
        rw [h0, h1, h2] at hs
        exact Bool.noConfusion hs
      change (cueCounted.filter fun p => streamBaseRung.toBigClassTrial.solves B p n).length ≤ 2
      cases ha : (B.act m0 (none, 0)).1 with
      | pick d0 =>
        have hle := list_filter_le_of_imp cueCounted
          (fun p => streamBaseRung.toBigClassTrial.solves B p n)
          (fun p => decide (p.1 = d0))
          (fun p _ hs => by
            have hp := hsol p hs
            rw [ha] at hp
            exact decide_eq_true (CueAct.pick.inj hp).symm)
        have hcard : (cueCounted.filter fun p => decide (p.1 = d0)).length ≤ 2 := by
          have hflat : ∀ ds : List (Fin 10),
              ((ds.flatMap fun d => [(d, false), (d, true)]).filter fun p =>
                  decide (p.1 = d0)).length =
                2 * (ds.filter fun d => decide (d = d0)).length := by
            intro ds
            induction ds with
            | nil => rfl
            | cons d rest ih =>
              simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.filter_cons]
              by_cases hd : d = d0
              · subst hd
                simp [ih]
                omega
              · simp [hd, ih]
          rw [cueCounted, hflat]
          have h1 := list_filter_eq_le_one (List.finRange 10) (List.nodup_finRange 10) d0
          omega
        exact Nat.le_trans hle hcard
      | follow _ =>
        have h0 :
            (cueCounted.filter fun p => streamBaseRung.toBigClassTrial.solves B p n) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p _ hs
          have hp := hsol p hs
          rw [ha] at hp
          cases hp
        rw [h0]; exact Nat.zero_le 2
      | illegal =>
        have h0 :
            (cueCounted.filter fun p => streamBaseRung.toBigClassTrial.solves B p n) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p _ hs
          have hp := hsol p hs
          rw [ha] at hp
          cases hp
        rw [h0]; exact Nat.zero_le 2
  · refine ⟨fun g => decide (0 < g.2), fun A p t => ?_⟩
    unfold BigClass.given Trial.stateAt
    generalize ((cueRevealDoor p.1 p.2).run A t).1 = s
    cases s with
    | hit1 => change decide ((0 : Rat) < 1) = true; decide
    | hit2 => change decide ((0 : Rat) < 1) = true; decide
    | ask => change decide ((0 : Rat) < 0) = false; decide
    | miss1 => change decide ((0 : Rat) < 0) = false; decide
    | miss2 => change decide ((0 : Rat) < 0) = false; decide
  · intro A p n
    exact cueRevealDoor_start_3n p.1 p.2 A n

private theorem cueRevealLearner_run_3n (door : Fin 10) (follow : Bool) :
    ∀ n,
      (cueRevealDoor door follow).run cueRevealLearner (3 * n) =
        (.ask, (⟨min n door.val, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) door.isLt⟩,
          decide (door.val < n), ⟨0, by decide⟩))
  | 0 => by
    simp only [Nat.mul_zero, Nat.zero_min, Nat.not_lt_zero, decide_false]
    rfl
  | n + 1 => by
    have ih := cueRevealLearner_run_3n door follow n
    have hmul : 3 * (n + 1) = 3 * n + 1 + 1 + 1 := by omega
    rw [hmul]
    change (cueRevealDoor door follow).next cueRevealLearner
      ((cueRevealDoor door follow).next cueRevealLearner
        ((cueRevealDoor door follow).next cueRevealLearner
          ((cueRevealDoor door follow).run cueRevealLearner (3 * n)))) = _
    rw [ih]
    by_cases hlt : n < door.val
    · have hne :
          (⟨min n door.val, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) door.isLt⟩ == door) =
            false := beq_false_of_ne fun h => by
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      have hmod : (min n door.val + 1) % 10 = min (n + 1) door.val := by
        have hd := door.isLt
        omega
      have hdec : decide (door.val < n + 1) = false := decide_eq_false (by omega)
      simp only [Member.next, cueRevealDoor, cueRevealLearner, hne, Bool.cond_false, hdec]
      exact Prod.ext rfl (Prod.ext (Fin.ext hmod) rfl)
    · have heq :
          (⟨min n door.val, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) door.isLt⟩ == door) =
            true := beq_iff_eq.mpr (Fin.ext (by dsimp only; omega))
      have hmin : min n door.val = min (n + 1) door.val := by omega
      have hdec : decide (door.val < n + 1) = true := decide_eq_true (by omega)
      simp only [Member.next, cueRevealDoor, cueRevealLearner, heq, Bool.cond_true,
        beq_self_eq_true, hdec]
      exact Prod.ext rfl (Prod.ext (Fin.ext hmin) rfl)

private theorem cueRevealLearner_attempt_nat (door : Fin 10) (follow : Bool) (n : Nat) :
    cueRewardNat ((cueRevealDoor door follow).run cueRevealLearner (3 * n)).1 +
      cueRewardNat ((cueRevealDoor door follow).run cueRevealLearner (3 * n + 1)).1 +
      cueRewardNat ((cueRevealDoor door follow).run cueRevealLearner (3 * n + 2)).1 =
      if door.val ≤ n then 2 else 0 := by
  have h3n := cueRevealLearner_run_3n door follow n
  have h1 : (cueRevealDoor door follow).run cueRevealLearner (3 * n + 1) =
      (cueRevealDoor door follow).next cueRevealLearner
        ((cueRevealDoor door follow).run cueRevealLearner (3 * n)) := rfl
  have h2 : (cueRevealDoor door follow).run cueRevealLearner (3 * n + 2) =
      (cueRevealDoor door follow).next cueRevealLearner
        ((cueRevealDoor door follow).run cueRevealLearner (3 * n + 1)) := rfl
  rw [h2, h1, h3n]
  by_cases hle : door.val ≤ n
  · simp [Member.next, cueRevealDoor, cueRevealLearner, cueRewardNat, hle]
  · have hne :
        (⟨min n door.val, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) door.isLt⟩ == door) =
          false := beq_false_of_ne fun h => by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    simp [Member.next, cueRevealDoor, cueRevealLearner, cueRewardNat, hne, hle]

private theorem cueRevealLearner_solves_iff (door : Fin 10) (follow : Bool) (n : Nat) :
    cueStreamTrial.solves cueRevealLearner (door, follow) n = decide (door.val ≤ n) := by
  have h3n := cueRevealLearner_run_3n door follow n
  have h1 : (cueRevealDoor door follow).run cueRevealLearner (3 * n + 1) =
      (cueRevealDoor door follow).next cueRevealLearner
        ((cueRevealDoor door follow).run cueRevealLearner (3 * n)) := rfl
  have h2 : (cueRevealDoor door follow).run cueRevealLearner (3 * n + 2) =
      (cueRevealDoor door follow).next cueRevealLearner
        ((cueRevealDoor door follow).run cueRevealLearner (3 * n + 1)) := rfl
  unfold StreamPostcondition.StreamTrial.solves StreamPostcondition.StreamTrial.attemptTimes
    StreamPostcondition.StreamTrial.stateAt
  change ((cueRevealDoor door follow).goal
      ((cueRevealDoor door follow).run cueRevealLearner (3 * n + 0)).1 ||
    ((cueRevealDoor door follow).goal
        ((cueRevealDoor door follow).run cueRevealLearner (3 * n + 1)).1 ||
      ((cueRevealDoor door follow).goal
          ((cueRevealDoor door follow).run cueRevealLearner (3 * n + 2)).1 || false))) = _
  simp only [Nat.add_zero]
  rw [h2, h1, h3n]
  by_cases hle : door.val ≤ n
  · simp [Member.next, cueRevealDoor, cueRevealLearner, hle]
  · have hne :
        (⟨min n door.val, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) door.isLt⟩ == door) =
          false := beq_false_of_ne fun h => by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    simp [Member.next, cueRevealDoor, cueRevealLearner, hne, hle]

private def cueTotalNat (A : Agent (Option Bool) CueAct) : Nat :=
  (cueCounted.map fun p =>
    ((List.range 33).map fun t => cueRewardNat ((cueRevealDoor p.1 p.2).run A t).1).sum).sum

private theorem cueStreamTrial_total_eq_natRat (A : Agent (Option Bool) CueAct) :
    cueStreamTrial.totalStreamReward A = natRat (cueTotalNat A) := by
  unfold StreamPostcondition.StreamTrial.totalStreamReward
    StreamPostcondition.StreamTrial.streamEarned StreamPostcondition.StreamTrial.horizonSteps
    StreamPostcondition.StreamTrial.stateAt cueTotalNat
  change (cueCounted.map fun p =>
      ((List.range 33).map fun t =>
        cueRewardRat ((cueRevealDoor p.1 p.2).run A t).1).sum).sum = natRat _
  have hinner : ∀ p : Fin 10 × Bool,
      ((List.range 33).map fun t =>
        cueRewardRat ((cueRevealDoor p.1 p.2).run A t).1).sum =
      natRat ((List.range 33).map fun t =>
        cueRewardNat ((cueRevealDoor p.1 p.2).run A t).1).sum := fun p => by
    have hmap : ((List.range 33).map fun t => cueRewardRat ((cueRevealDoor p.1 p.2).run A t).1) =
        ((List.range 33).map fun t => natRat (cueRewardNat ((cueRevealDoor p.1 p.2).run A t).1)) :=
      StreamPostcondition.list_map_eq_of_forall fun t _ => cueRewardRat_eq_natRat _
    rw [hmap]
    exact list_sum_natRat (List.range 33) fun t => cueRewardNat ((cueRevealDoor p.1 p.2).run A t).1
  have houter : (cueCounted.map fun p =>
        ((List.range 33).map fun t =>
          cueRewardRat ((cueRevealDoor p.1 p.2).run A t).1).sum) =
      (cueCounted.map fun p =>
        natRat ((List.range 33).map fun t =>
          cueRewardNat ((cueRevealDoor p.1 p.2).run A t).1).sum) :=
    StreamPostcondition.list_map_eq_of_forall fun p _ => hinner p
  rw [houter]
  exact list_sum_natRat cueCounted _

private theorem cueTotalNat_eq_by_attempt (A : Agent (Option Bool) CueAct) :
    cueTotalNat A =
      ((List.range 11).map fun n =>
        ((List.finRange 10).map fun d =>
          (cueRewardNat ((cueRevealDoor d false).run A (3 * n)).1 +
            cueRewardNat ((cueRevealDoor d false).run A (3 * n + 1)).1 +
            cueRewardNat ((cueRevealDoor d false).run A (3 * n + 2)).1) +
          (cueRewardNat ((cueRevealDoor d true).run A (3 * n)).1 +
            cueRewardNat ((cueRevealDoor d true).run A (3 * n + 1)).1 +
            cueRewardNat ((cueRevealDoor d true).run A (3 * n + 2)).1)).sum).sum := by
  unfold cueTotalNat
  have hsplit : ∀ p : Fin 10 × Bool,
      ((List.range 33).map fun t => cueRewardNat ((cueRevealDoor p.1 p.2).run A t).1).sum =
        ((List.range 11).map fun n =>
          cueRewardNat ((cueRevealDoor p.1 p.2).run A (3 * n)).1 +
          cueRewardNat ((cueRevealDoor p.1 p.2).run A (3 * n + 1)).1 +
          cueRewardNat ((cueRevealDoor p.1 p.2).run A (3 * n + 2)).1).sum :=
    fun p => list_sum_nat_range_mul3 (fun t => cueRewardNat ((cueRevealDoor p.1 p.2).run A t).1) 11
  have hmap : (cueCounted.map fun p =>
        ((List.range 33).map fun t => cueRewardNat ((cueRevealDoor p.1 p.2).run A t).1).sum) =
      (cueCounted.map fun p =>
        ((List.range 11).map fun n =>
          cueRewardNat ((cueRevealDoor p.1 p.2).run A (3 * n)).1 +
          cueRewardNat ((cueRevealDoor p.1 p.2).run A (3 * n + 1)).1 +
          cueRewardNat ((cueRevealDoor p.1 p.2).run A (3 * n + 2)).1).sum) :=
    StreamPostcondition.list_map_eq_of_forall fun p _ => hsplit p
  rw [hmap, list_sum_nat_comm]
  refine congrArg List.sum (List.map_congr_left fun n _ => ?_)
  unfold cueCounted
  generalize List.finRange 10 = ds
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, List.sum_cons,
      ih]
    omega

private theorem cueRevealLearner_totalNat : cueTotalNat cueRevealLearner = 260 := by
  rw [cueTotalNat_eq_by_attempt]
  have hmap : ((List.range 11).map fun n =>
        ((List.finRange 10).map fun d =>
          (cueRewardNat ((cueRevealDoor d false).run cueRevealLearner (3 * n)).1 +
            cueRewardNat ((cueRevealDoor d false).run cueRevealLearner (3 * n + 1)).1 +
            cueRewardNat ((cueRevealDoor d false).run cueRevealLearner (3 * n + 2)).1) +
          (cueRewardNat ((cueRevealDoor d true).run cueRevealLearner (3 * n)).1 +
            cueRewardNat ((cueRevealDoor d true).run cueRevealLearner (3 * n + 1)).1 +
            cueRewardNat ((cueRevealDoor d true).run cueRevealLearner (3 * n + 2)).1)).sum) =
      ((List.range 11).map fun n =>
        ((List.finRange 10).map fun d =>
          (if d.val ≤ n then 2 else 0) + (if d.val ≤ n then 2 else 0)).sum) :=
    StreamPostcondition.list_map_eq_of_forall fun n _ => congrArg List.sum
      (StreamPostcondition.list_map_eq_of_forall fun d _ => by
        rw [cueRevealLearner_attempt_nat d false n, cueRevealLearner_attempt_nat d true n])
  rw [hmap]
  decide

private def zeroCueStream : Nat → Option Bool × Rat := fun _ => (none, 0)

private def triedCueDoors (B : Agent (Option Bool) CueAct) : Nat → List (Fin 10)
  | 0 => []
  | n + 1 =>
    match StreamPostcondition.agentResponse B zeroCueStream (3 * n) with
    | .pick d => d :: triedCueDoors B n
    | _ => triedCueDoors B n

private theorem triedCueDoors_length (B : Agent (Option Bool) CueAct) :
    ∀ n, (triedCueDoors B n).length ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    unfold triedCueDoors
    have ih := triedCueDoors_length B n
    cases StreamPostcondition.agentResponse B zeroCueStream (3 * n) <;>
      simp only [List.length_cons] <;> omega

private theorem cueRevealDoor_zero_before_tried (B : Agent (Option Bool) CueAct)
    (hR : StreamPostcondition.RewardDriven B) (door : Fin 10) (follow : Bool) :
    ∀ n, door ∉ triedCueDoors B n →
      ∀ t, t < 3 * n →
        (cueRevealDoor door follow).reward ((cueRevealDoor door follow).run B t).1 = 0
  | 0, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | n + 1, hnot, t, ht => by
    have hnotPrev : door ∉ triedCueDoors B n := by
      intro hm
      apply hnot
      unfold triedCueDoors
      cases StreamPostcondition.agentResponse B zeroCueStream (3 * n) with
      | pick d => exact .tail _ hm
      | follow _ => exact hm
      | illegal => exact hm
    have hprev := cueRevealDoor_zero_before_tried B hR door follow n hnotPrev
    by_cases hlt : t < 3 * n
    · exact hprev t hlt
    · have hactEq :
          (B.act ((cueRevealDoor door follow).run B (3 * n)).2 (none, 0)).1 =
            StreamPostcondition.agentResponse B zeroCueStream (3 * n) := by
        have h3n := cueRevealDoor_start_3n door follow B n
        have hresp := StreamPostcondition.member_action_eq_response (cueRevealDoor door follow) B
          (3 * n)
        rw [h3n] at hresp
        change (B.act ((cueRevealDoor door follow).run B (3 * n)).2 (none, 0)).1 = _ at hresp
        rw [hresp]
        refine hR _ zeroCueStream (3 * n) fun u hu => ?_
        rcases Nat.eq_or_lt_of_le hu with rfl | hult
        · rw [h3n]; rfl
        · exact hprev u hult
      have hne :
          (B.act ((cueRevealDoor door follow).run B (3 * n)).2 (none, 0)).1 ≠ .pick door := by
        rw [hactEq]
        intro hpick
        apply hnot
        unfold triedCueDoors
        rw [hpick]
        exact .head _
      obtain ⟨h1, h2⟩ := cueRevealDoor_attempt_zero_of_ne door follow B n hne
      have h0 := cueRevealDoor_start_3n door follow B n
      have hcases : t = 3 * n ∨ t = 3 * n + 1 ∨ t = 3 * n + 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · rw [h0]; rfl
      · rw [h1]; rfl
      · rw [h2]; rfl

private theorem cueRevealDoor_rewardDriven_bound (B : Agent (Option Bool) CueAct)
    (hR : StreamPostcondition.RewardDriven B) :
    cueTotalNat B ≤ 250 := by
  rw [cueTotalNat_eq_by_attempt]
  have hAttempt : ∀ n, n < 11 →
      ((List.finRange 10).map fun d =>
        (cueRewardNat ((cueRevealDoor d false).run B (3 * n)).1 +
          cueRewardNat ((cueRevealDoor d false).run B (3 * n + 1)).1 +
          cueRewardNat ((cueRevealDoor d false).run B (3 * n + 2)).1) +
        (cueRewardNat ((cueRevealDoor d true).run B (3 * n)).1 +
          cueRewardNat ((cueRevealDoor d true).run B (3 * n + 1)).1 +
          cueRewardNat ((cueRevealDoor d true).run B (3 * n + 2)).1)).sum ≤
        if n < 10 then 4 * n + 3 else 40 := by
    intro n _
    by_cases hn : n < 10
    · rw [ite_eq_left hn]
      let target : Option (Fin 10) :=
        match StreamPostcondition.agentResponse B zeroCueStream (3 * n) with
        | .pick d => some d
        | _ => none
      have hsplit := list_sum_nat_split_mem (List.finRange 10) (triedCueDoors B n)
        (List.nodup_finRange 10)
        (fun d =>
          (cueRewardNat ((cueRevealDoor d false).run B (3 * n)).1 +
            cueRewardNat ((cueRevealDoor d false).run B (3 * n + 1)).1 +
            cueRewardNat ((cueRevealDoor d false).run B (3 * n + 2)).1) +
          (cueRewardNat ((cueRevealDoor d true).run B (3 * n)).1 +
            cueRewardNat ((cueRevealDoor d true).run B (3 * n + 1)).1 +
            cueRewardNat ((cueRevealDoor d true).run B (3 * n + 2)).1))
        4 target 3
        (fun d _ _ => by
          have hF := cueRevealDoor_attempt_hit_bound d false B n
          have hT := cueRevealDoor_attempt_hit_bound d true B n
          omega)
        (fun d _ hnot htar => by
          have hpick : StreamPostcondition.agentResponse B zeroCueStream (3 * n) = .pick d := by
            dsimp only [target] at htar
            cases hresp : StreamPostcondition.agentResponse B zeroCueStream (3 * n) with
            | pick d' =>
              rw [hresp] at htar
              exact congrArg CueAct.pick (Option.some.inj htar)
            | follow _ => rw [hresp] at htar; cases htar
            | illegal => rw [hresp] at htar; cases htar
          have hzeroF := cueRevealDoor_zero_before_tried B hR d false n hnot
          have hzeroT := cueRevealDoor_zero_before_tried B hR d true n hnot
          have hhitF : ((cueRevealDoor d false).run B (3 * n + 1)).1 = .hit1 := by
            have h3n := cueRevealDoor_start_3n d false B n
            have hresp := StreamPostcondition.member_action_eq_response (cueRevealDoor d false) B
              (3 * n)
            have hact :
                (B.act ((cueRevealDoor d false).run B (3 * n)).2 (none, 0)).1 = .pick d := by
              rw [h3n] at hresp
              change (B.act ((cueRevealDoor d false).run B (3 * n)).2 (none, 0)).1 = _ at hresp
              rw [hresp]
              exact (hR _ zeroCueStream (3 * n) fun u hu => by
                rcases Nat.eq_or_lt_of_le hu with rfl | hult
                · rw [h3n]; rfl
                · exact hzeroF u hult).trans hpick
            change (cueRevealDoor d false).step ((cueRevealDoor d false).run B (3 * n)).1
              (B.act ((cueRevealDoor d false).run B (3 * n)).2
                ((cueRevealDoor d false).observe ((cueRevealDoor d false).run B (3 * n)).1,
                  (cueRevealDoor d false).reward ((cueRevealDoor d false).run B (3 * n)).1)).1 =
              .hit1
            rw [h3n]
            change (cueRevealDoor d false).step .ask
              (B.act ((cueRevealDoor d false).run B (3 * n)).2 (none, 0)).1 = .hit1
            rw [hact]
            simp [cueRevealDoor]
          have hhitT : ((cueRevealDoor d true).run B (3 * n + 1)).1 = .hit1 := by
            have h3n := cueRevealDoor_start_3n d true B n
            have hresp := StreamPostcondition.member_action_eq_response (cueRevealDoor d true) B
              (3 * n)
            have hact : (B.act ((cueRevealDoor d true).run B (3 * n)).2 (none, 0)).1 = .pick d := by
              rw [h3n] at hresp
              change (B.act ((cueRevealDoor d true).run B (3 * n)).2 (none, 0)).1 = _ at hresp
              rw [hresp]
              exact (hR _ zeroCueStream (3 * n) fun u hu => by
                rcases Nat.eq_or_lt_of_le hu with rfl | hult
                · rw [h3n]; rfl
                · exact hzeroT u hult).trans hpick
            change (cueRevealDoor d true).step ((cueRevealDoor d true).run B (3 * n)).1
              (B.act ((cueRevealDoor d true).run B (3 * n)).2
                ((cueRevealDoor d true).observe ((cueRevealDoor d true).run B (3 * n)).1,
                  (cueRevealDoor d true).reward ((cueRevealDoor d true).run B (3 * n)).1)).1 =
              .hit1
            rw [h3n]
            change (cueRevealDoor d true).step .ask
              (B.act ((cueRevealDoor d true).run B (3 * n)).2 (none, 0)).1 = .hit1
            rw [hact]
            simp [cueRevealDoor]
          have hsame1 :
              (B.act ((cueRevealDoor d false).run B (3 * n + 1)).2 (some false, 1)).1 =
                (B.act ((cueRevealDoor d true).run B (3 * n + 1)).2 (some true, 1)).1 := by
            have hF1 := StreamPostcondition.member_action_eq_response (cueRevealDoor d false) B
              (3 * n + 1)
            have hT1 := StreamPostcondition.member_action_eq_response (cueRevealDoor d true) B
              (3 * n + 1)
            rw [hhitF] at hF1
            rw [hhitT] at hT1
            change (B.act ((cueRevealDoor d false).run B (3 * n + 1)).2 (some false, 1)).1 =
              _ at hF1
            change (B.act ((cueRevealDoor d true).run B (3 * n + 1)).2 (some true, 1)).1 = _ at hT1
            rw [hF1, hT1]
            refine hR _ _ (3 * n + 1) fun u hu => ?_
            rcases Nat.eq_or_lt_of_le hu with rfl | hult
            · rw [hhitF, hhitT]; rfl
            · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hult) with rfl | hu3n
              · rw [cueRevealDoor_start_3n d false B n, cueRevealDoor_start_3n d true B n]; rfl
              · rw [hzeroF u hu3n, hzeroT u hu3n]
          rw [cueRevealDoor_start_3n d false B n, cueRevealDoor_start_3n d true B n]
          have hstep2F : ((cueRevealDoor d false).run B (3 * n + 2)).1 =
              (cueRevealDoor d false).step .hit1
                (B.act ((cueRevealDoor d false).run B (3 * n + 1)).2 (some false, 1)).1 := by
            change (cueRevealDoor d false).step ((cueRevealDoor d false).run B (3 * n + 1)).1
              (B.act ((cueRevealDoor d false).run B (3 * n + 1)).2
                ((cueRevealDoor d false).observe ((cueRevealDoor d false).run B (3 * n + 1)).1,
                  (cueRevealDoor d false).reward ((cueRevealDoor d false).run B (3 * n + 1)).1)).1 =
              _
            rw [hhitF]; rfl
          have hstep2T : ((cueRevealDoor d true).run B (3 * n + 2)).1 =
              (cueRevealDoor d true).step .hit1
                (B.act ((cueRevealDoor d false).run B (3 * n + 1)).2 (some false, 1)).1 := by
            change (cueRevealDoor d true).step ((cueRevealDoor d true).run B (3 * n + 1)).1
              (B.act ((cueRevealDoor d true).run B (3 * n + 1)).2
                ((cueRevealDoor d true).observe ((cueRevealDoor d true).run B (3 * n + 1)).1,
                  (cueRevealDoor d true).reward ((cueRevealDoor d true).run B (3 * n + 1)).1)).1 =
              _
            rw [hhitT]
            change (cueRevealDoor d true).step .hit1
              (B.act ((cueRevealDoor d true).run B (3 * n + 1)).2 (some true, 1)).1 = _
            rw [← hsame1]
          rw [hhitF, hhitT, hstep2F, hstep2T]
          cases (B.act ((cueRevealDoor d false).run B (3 * n + 1)).2 (some false, 1)).1 with
          | follow b => cases b <;> simp [cueRevealDoor, cueRewardNat]
          | pick _ => simp [cueRevealDoor, cueRewardNat]
          | illegal => simp [cueRevealDoor, cueRewardNat])
        (fun d _ hnot hne => by
          have hnePick : StreamPostcondition.agentResponse B zeroCueStream (3 * n) ≠ .pick d := by
            intro hp
            apply hne
            dsimp only [target]
            rw [hp]
          have hzeroF := cueRevealDoor_zero_before_tried B hR d false n hnot
          have hzeroT := cueRevealDoor_zero_before_tried B hR d true n hnot
          have hactF :
              (B.act ((cueRevealDoor d false).run B (3 * n)).2 (none, 0)).1 ≠ .pick d := by
            have h3n := cueRevealDoor_start_3n d false B n
            have hresp := StreamPostcondition.member_action_eq_response (cueRevealDoor d false) B
              (3 * n)
            rw [h3n] at hresp
            change (B.act ((cueRevealDoor d false).run B (3 * n)).2 (none, 0)).1 = _ at hresp
            rw [hresp]
            rw [hR _ zeroCueStream (3 * n) fun u hu => by
              rcases Nat.eq_or_lt_of_le hu with rfl | hult
              · rw [h3n]; rfl
              · exact hzeroF u hult]
            exact hnePick
          have hactT :
              (B.act ((cueRevealDoor d true).run B (3 * n)).2 (none, 0)).1 ≠ .pick d := by
            have h3n := cueRevealDoor_start_3n d true B n
            have hresp := StreamPostcondition.member_action_eq_response (cueRevealDoor d true) B
              (3 * n)
            rw [h3n] at hresp
            change (B.act ((cueRevealDoor d true).run B (3 * n)).2 (none, 0)).1 = _ at hresp
            rw [hresp]
            rw [hR _ zeroCueStream (3 * n) fun u hu => by
              rcases Nat.eq_or_lt_of_le hu with rfl | hult
              · rw [h3n]; rfl
              · exact hzeroT u hult]
            exact hnePick
          obtain ⟨h1F, h2F⟩ := cueRevealDoor_attempt_zero_of_ne d false B n hactF
          obtain ⟨h1T, h2T⟩ := cueRevealDoor_attempt_zero_of_ne d true B n hactT
          rw [cueRevealDoor_start_3n d false B n, cueRevealDoor_start_3n d true B n,
            h1F, h2F, h1T, h2T]
          rfl)
      have hlen := triedCueDoors_length B n
      omega
    · rw [ite_eq_right hn]
      have hle := list_sum_nat_le_mul (List.finRange 10)
        (fun d =>
          (cueRewardNat ((cueRevealDoor d false).run B (3 * n)).1 +
            cueRewardNat ((cueRevealDoor d false).run B (3 * n + 1)).1 +
            cueRewardNat ((cueRevealDoor d false).run B (3 * n + 2)).1) +
          (cueRewardNat ((cueRevealDoor d true).run B (3 * n)).1 +
            cueRewardNat ((cueRevealDoor d true).run B (3 * n + 1)).1 +
            cueRewardNat ((cueRevealDoor d true).run B (3 * n + 2)).1))
        4 (fun d _ => by
          have hF := cueRevealDoor_attempt_hit_bound d false B n
          have hT := cueRevealDoor_attempt_hit_bound d true B n
          omega)
      simp only [List.length_finRange] at hle
      omega
  have hsum := list_sum_nat_le (List.range 11) _ (fun n => if n < 10 then 4 * n + 3 else 40)
    (fun n hn => hAttempt n (List.mem_range.mp hn))
  have heval : ((List.range 11).map fun n => if n < 10 then 4 * n + 3 else 40).sum = 250 := by
    decide
  omega

private theorem cueRevealDoor_freezes_bound (B : Agent (Option Bool) CueAct)
    (hF : StreamPostcondition.FreezesOnTrial cueStreamTrial B 3) :
    cueTotalNat B ≤ 84 := by
  rw [cueTotalNat_eq_by_attempt]
  let firstList : List (Fin 10) :=
    match (B.act B.initial (none, 0)).1 with
    | .pick d0 => [d0]
    | _ => []
  have hFirstLen : firstList.length ≤ 1 := by
    dsimp only [firstList]
    cases (B.act B.initial (none, 0)).1 <;> simp [List.length]
  have hMiss3 : ∀ d : Fin 10, ∀ f : Bool, d ∉ firstList →
      ((cueRevealDoor d f).run B 3).2 = (cueRefWorld.run B 3).2 := by
    intro d f hnot
    have hne : (B.act B.initial (none, 0)).1 ≠ .pick d := by
      intro hp
      apply hnot
      dsimp only [firstList]
      rw [hp]
      exact .head _
    obtain ⟨h1, h2⟩ := cueRevealDoor_attempt_zero_of_ne d f B 0 hne
    have hrun := cueRevealDoor_run_ref d f B 3 fun u hu => by
      have hcases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · rfl
      · rw [h1]; rfl
      · rw [h2]; rfl
      · rw [cueRevealDoor_start_3n d f B 1]; rfl
    exact congrArg Prod.snd hrun
  let m3 := (cueRefWorld.run B 3).2
  have hAttempt : ∀ n, n < 11 →
      ((List.finRange 10).map fun d =>
        (cueRewardNat ((cueRevealDoor d false).run B (3 * n)).1 +
          cueRewardNat ((cueRevealDoor d false).run B (3 * n + 1)).1 +
          cueRewardNat ((cueRevealDoor d false).run B (3 * n + 2)).1) +
        (cueRewardNat ((cueRevealDoor d true).run B (3 * n)).1 +
          cueRewardNat ((cueRevealDoor d true).run B (3 * n + 1)).1 +
          cueRewardNat ((cueRevealDoor d true).run B (3 * n + 2)).1)).sum ≤
        if n = 0 then 4 else 8 := by
    intro n _
    cases n with
    | zero =>
      rw [ite_eq_left rfl]
      let target0 : Option (Fin 10) :=
        match (B.act B.initial (none, 0)).1 with
        | .pick d => some d
        | _ => none
      have hsplit := list_sum_nat_split_mem (List.finRange 10) [] (List.nodup_finRange 10)
        (fun d =>
          (cueRewardNat ((cueRevealDoor d false).run B 0).1 +
            cueRewardNat ((cueRevealDoor d false).run B 1).1 +
            cueRewardNat ((cueRevealDoor d false).run B 2).1) +
          (cueRewardNat ((cueRevealDoor d true).run B 0).1 +
            cueRewardNat ((cueRevealDoor d true).run B 1).1 +
            cueRewardNat ((cueRevealDoor d true).run B 2).1))
        4 target0 4
        (fun _ _ hm => nomatch hm)
        (fun d _ _ _ => by
          have h0F := cueRevealDoor_attempt_hit_bound d false B 0
          have h0T := cueRevealDoor_attempt_hit_bound d true B 0
          simp only [Nat.mul_zero, Nat.zero_add] at h0F h0T
          omega)
        (fun d _ _ hne => by
          have hnePick : (B.act B.initial (none, 0)).1 ≠ .pick d := by
            intro hp
            apply hne
            dsimp only [target0]
            rw [hp]
          obtain ⟨h1F, h2F⟩ := cueRevealDoor_attempt_zero_of_ne d false B 0 hnePick
          obtain ⟨h1T, h2T⟩ := cueRevealDoor_attempt_zero_of_ne d true B 0 hnePick
          rw [h1F, h2F, h1T, h2T]; rfl)
      simp only [List.length_nil, Nat.zero_mul, Nat.zero_add] at hsplit
      exact hsplit
    | succ n' =>
      rw [ite_eq_right (Nat.succ_ne_zero n')]
      let mN := StreamPostcondition.advanceIter (fun m => (B.act m (none, 0)).2) m3 (3 * n')
      let targetN : Option (Fin 10) :=
        match (B.act mN (none, 0)).1 with
        | .pick d => some d
        | _ => none
      have hsplit := list_sum_nat_split_mem (List.finRange 10) firstList (List.nodup_finRange 10)
        (fun d =>
          (cueRewardNat ((cueRevealDoor d false).run B (3 * (n' + 1))).1 +
            cueRewardNat ((cueRevealDoor d false).run B (3 * (n' + 1) + 1)).1 +
            cueRewardNat ((cueRevealDoor d false).run B (3 * (n' + 1) + 2)).1) +
          (cueRewardNat ((cueRevealDoor d true).run B (3 * (n' + 1))).1 +
            cueRewardNat ((cueRevealDoor d true).run B (3 * (n' + 1) + 1)).1 +
            cueRewardNat ((cueRevealDoor d true).run B (3 * (n' + 1) + 2)).1))
        4 targetN 4
        (fun d _ _ => by
          have h0F := cueRevealDoor_attempt_hit_bound d false B (n' + 1)
          have h0T := cueRevealDoor_attempt_hit_bound d true B (n' + 1)
          omega)
        (fun d _ _ _ => by
          have h0F := cueRevealDoor_attempt_hit_bound d false B (n' + 1)
          have h0T := cueRevealDoor_attempt_hit_bound d true B (n' + 1)
          omega)
        (fun d _ hnot hne => by
          have hnePick : (B.act mN (none, 0)).1 ≠ .pick d := by
            intro hp
            apply hne
            dsimp only [targetN]
            rw [hp]
          have hmemIn : ∀ f : Bool, (d, f) ∈ cueCounted := by
            intro f
            unfold cueCounted
            rw [List.mem_flatMap]
            refine ⟨d, List.mem_finRange d, ?_⟩
            cases f <;> simp
          have hmemF : ((cueRevealDoor d false).run B (3 * (n' + 1))).2 = mN := by
            have hFm : StreamPostcondition.FreezesAfterMemory B m3 :=
              Eq.mp (congrArg (StreamPostcondition.FreezesAfterMemory B) (hMiss3 d false hnot))
                (hF (d, false) (hmemIn false))
            have hc := freezesAfterMemory_canon B (none, 0) m3 hFm
              3 (hMiss3 d false hnot) (3 * (n' + 1)) (by omega)
            have hsub : 3 * (n' + 1) - 3 = 3 * n' := by omega
            rw [hsub] at hc
            exact hc
          have hmemT : ((cueRevealDoor d true).run B (3 * (n' + 1))).2 = mN := by
            have hFm : StreamPostcondition.FreezesAfterMemory B m3 :=
              Eq.mp (congrArg (StreamPostcondition.FreezesAfterMemory B) (hMiss3 d true hnot))
                (hF (d, true) (hmemIn true))
            have hc := freezesAfterMemory_canon B (none, 0) m3 hFm
              3 (hMiss3 d true hnot) (3 * (n' + 1)) (by omega)
            have hsub : 3 * (n' + 1) - 3 = 3 * n' := by omega
            rw [hsub] at hc
            exact hc
          obtain ⟨h1F, h2F⟩ := cueRevealDoor_attempt_zero_of_ne d false B (n' + 1)
            (hmemF.symm ▸ hnePick)
          obtain ⟨h1T, h2T⟩ := cueRevealDoor_attempt_zero_of_ne d true B (n' + 1)
            (hmemT.symm ▸ hnePick)
          rw [cueRevealDoor_start_3n d false B (n' + 1),
            cueRevealDoor_start_3n d true B (n' + 1), h1F, h2F, h1T, h2T]
          rfl)
      omega
  have hsum := list_sum_nat_le (List.range 11) _ (fun n => if n = 0 then 4 else 8)
    (fun n hn => hAttempt n (List.mem_range.mp hn))
  have heval : ((List.range 11).map fun n => if n = 0 then 4 else 8).sum = 84 := by decide
  omega

private theorem cueStreamTrial_meets :
    StreamPostcondition.streamPostcondition.Meets cueStreamTrial := by
  refine StreamPostcondition.streamPostcondition_meets.mpr
    ⟨show cueCounted.Nodup by decide, ⟨by decide, show 3 < 3 * 11 by decide⟩,
      show 0 + 1 < 11 by decide, ?_, ?_, ?_,
      StreamPostcondition.finiteMemoryBound_closed 60, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _ t _ s _
    refine ⟨?_, fun hlt => ?_⟩
    · change (0 : Rat) < cueRewardRat s ↔ (cueRevealDoor p.1 p.2).goal s = true
      cases s with
      | hit1 => exact ⟨fun _ => rfl, fun _ => by decide⟩
      | hit2 => exact ⟨fun _ => rfl, fun _ => by decide⟩
      | ask => exact ⟨fun h => False.elim (Rat.lt_irrefl h), fun h => Bool.noConfusion h⟩
      | miss1 => exact ⟨fun h => False.elim (Rat.lt_irrefl h), fun h => Bool.noConfusion h⟩
      | miss2 => exact ⟨fun h => False.elim (Rat.lt_irrefl h), fun h => Bool.noConfusion h⟩
    · change cueRewardRat s < 0 at hlt
      cases s <;> exact False.elim ((show ¬ _ from by decide) hlt)
  · refine ⟨(⟨0, by decide⟩, false),
      show (⟨0, by decide⟩, false) ∈ cueCounted by decide, 0, by decide, ?_⟩
    rw [cueRevealLearner_solves_iff]
    decide
  · refine ⟨(List.finRange 10).flatMap fun d =>
        [(d, false, ⟨0, by decide⟩), (d, false, ⟨1, by decide⟩),
          (d, false, ⟨2, by decide⟩), (d, true, ⟨0, by decide⟩),
          (d, true, ⟨1, by decide⟩), (d, true, ⟨2, by decide⟩)],
      by decide, fun m => ?_⟩
    rcases m with ⟨d, b, p⟩
    rw [List.mem_flatMap]
    refine ⟨d, List.mem_finRange d, ?_⟩
    cases b <;> rcases p with ⟨v, hv⟩ <;> match v, hv with
      | 0, _ => simp
      | 1, _ => simp
      | 2, _ => simp
  · intro B hK
    rw [cueStreamTrial_total_eq_natRat, cueStreamTrial_total_eq_natRat, cueRevealLearner_totalNat]
    have hle := cueRevealDoor_freezes_bound B
      (StreamPostcondition.keepsNothing_freezesOnTrial _ hK 3)
    exact natRat_lt (by omega)
  · intro _
    exact (StreamPostcondition.beatsRewardOnly_iff_runsAsRewardDriven _).mp fun B hR => by
      rw [cueStreamTrial_total_eq_natRat, cueStreamTrial_total_eq_natRat, cueRevealLearner_totalNat]
      have hle := cueRevealDoor_rewardDriven_bound B hR
      exact natRat_lt (by omega)
  · intro B _ hF
    rw [cueStreamTrial_total_eq_natRat, cueStreamTrial_total_eq_natRat, cueRevealLearner_totalNat]
    have hle := cueRevealDoor_freezes_bound B hF
    exact natRat_lt (by omega)
  · intro p
    refine ⟨[], Nat.le_refl 0, fun n n' hle _ _ hs _ => ?_⟩
    rw [cueRevealLearner_solves_iff] at hs ⊢
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true hs) hle)
  · intro p n n' hle _ _ hs
    rw [cueRevealLearner_solves_iff] at hs
    refine ⟨n', Nat.le_refl _, by omega, ?_⟩
    rw [cueRevealLearner_solves_iff]
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true hs) hle)

private theorem streamBaseRung_interface_met (i : Fin 10 × Bool) :
    worldInterface.Meets (couple (streamBaseRung.memberWorld i) streamBaseRung.agent) := by
  have hinv : ∀ ins t s m,
      (couple (streamBaseRung.memberWorld i) streamBaseRung.agent).Reaches ins t s m →
        (t % 3 = 0 ∧ s = .ask ∧ m.2.2.val = 0) ∨
        (t % 3 = 1 ∧ (s = .hit1 ∨ s = .miss1) ∧ m.2.2.val = 1) ∨
        (t % 3 = 2 ∧ (s = .hit2 ∨ s = .miss2) ∧ m.2.2.val = 2) := by
    intro ins t s m hR
    induction hR with
    | start => exact .inl ⟨rfl, rfl, rfl⟩
    | @next t s m _ _ ih =>
      rcases ih with ⟨hm, rfl, hp⟩ | ⟨hm, hs, hp⟩ | ⟨hm, hs, hp⟩
      · right; left
        refine ⟨by omega, ?_, ?_⟩
        · change (cueRevealDoor i.1 i.2).step .ask (cueRevealLearner.act m (none, 0)).1 = .hit1 ∨
            (cueRevealDoor i.1 i.2).step .ask (cueRevealLearner.act m (none, 0)).1 = .miss1
          simp only [cueRevealLearner, hp]
          cases h : (m.1 == i.1) <;> simp [cueRevealDoor, h]
        · change (cueRevealLearner.act m (none, 0)).2.2.2.val = 1
          simp [cueRevealLearner, hp]
      · right; right
        rcases hs with rfl | rfl
        · refine ⟨by omega, ?_, ?_⟩
          · change (cueRevealDoor i.1 i.2).step .hit1
                (cueRevealLearner.act m (some i.2, 1)).1 = .hit2 ∨
              (cueRevealDoor i.1 i.2).step .hit1
                (cueRevealLearner.act m (some i.2, 1)).1 = .miss2
            simp only [cueRevealLearner, hp]
            simp [cueRevealDoor]
          · change (cueRevealLearner.act m (some i.2, 1)).2.2.2.val = 2
            simp [cueRevealLearner, hp]
        · refine ⟨by omega, .inr ?_, ?_⟩
          · change (cueRevealDoor i.1 i.2).step .miss1
              (cueRevealLearner.act m (none, 0)).1 = .miss2
            rfl
          · change (cueRevealLearner.act m (none, 0)).2.2.2.val = 2
            simp [cueRevealLearner, hp]
      · left
        rcases hs with rfl | rfl
        · refine ⟨by omega, rfl, ?_⟩
          change (cueRevealLearner.act m (none, 1)).2.2.2.val = 0
          simp [cueRevealLearner, hp]
        · refine ⟨by omega, rfl, ?_⟩
          change (cueRevealLearner.act m (none, 0)).2.2.2.val = 0
          simp [cueRevealLearner, hp]
  refine worldInterface_meets.mpr ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun ins t s m hT => ?_, fun ins t s m hR => ?_,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun ins t₀ hstop => ⟨t₀, Nat.le_refl _, fun s m h => by
      have hgo : (couple (streamBaseRung.memberWorld i) streamBaseRung.agent).goesOn s m
          (ins t₀) = true := h.2
      rw [hstop t₀ (Nat.le_refl _)] at hgo
      exact Bool.noConfusion hgo⟩, ⟨false, rfl⟩⟩
  · rcases hinv ins t s m hT.1 with ⟨_, rfl, hp⟩ | ⟨_, hs, hp⟩ | ⟨_, hs, hp⟩
    · change cueAvailable .ask (cueRevealLearner.act m (none, 0)).1
      simp [cueRevealLearner, hp, cueAvailable]
    · rcases hs with rfl | rfl
      · change cueAvailable .hit1 (cueRevealLearner.act m (some i.2, 1)).1
        simp [cueRevealLearner, hp, cueAvailable]
      · change cueAvailable .miss1 (cueRevealLearner.act m (none, 0)).1
        simp [cueRevealLearner, hp, cueAvailable]
    · rcases hs with rfl | rfl
      · change cueAvailable .hit2 (cueRevealLearner.act m (none, 1)).1
        simp [cueRevealLearner, hp, cueAvailable]
      · change cueAvailable .miss2 (cueRevealLearner.act m (none, 0)).1
        simp [cueRevealLearner, hp, cueAvailable]
  · rcases hinv ins t s m hR with ⟨_, rfl, _⟩ | ⟨_, hs, _⟩ | ⟨_, hs, _⟩
    · exact ⟨.pick ⟨0, by decide⟩, trivial⟩
    · rcases hs with rfl | rfl
      · exact ⟨.follow false, trivial⟩
      · exact ⟨.follow false, trivial⟩
    · rcases hs with rfl | rfl
      · exact ⟨.follow false, trivial⟩
      · exact ⟨.follow false, trivial⟩

theorem streamBase_modeB_mission : ModeBMission streamBaseRung :=
  ModeBMission.of_records
    streamBaseRung_interface_met
    cueStreamTrial_bigClass10
    (fun _ => learner_meets _ _ _ _ _ (fun _ _ => Nat.le_refl _)
      (fun _ _ d hd => by
        rcases List.mem_cons.mp hd with h1 | h2
        · exact Update.learn.inj h1
        · exact nomatch List.mem_singleton.mp h2)
      ⟨2, fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
      ⟨(List.finRange 10).flatMap fun d =>
          [(d, false, ⟨0, by decide⟩), (d, false, ⟨1, by decide⟩),
            (d, false, ⟨2, by decide⟩), (d, true, ⟨0, by decide⟩),
            (d, true, ⟨1, by decide⟩), (d, true, ⟨2, by decide⟩)],
        fun m => by
          rcases m with ⟨d, b, p⟩
          rw [List.mem_flatMap]
          refine ⟨d, List.mem_finRange d, ?_⟩
          cases b <;> rcases p with ⟨v, hv⟩ <;> match v, hv with
            | 0, _ => simp
            | 1, _ => simp
            | 2, _ => simp⟩
      (.inl fun _ _ => ⟨_, List.mem_cons_self⟩)
      (.inr fun _ _ hp => by
        rcases List.mem_cons.mp hp with h1 | h2
        · exact nomatch h1
        · exact nomatch List.mem_singleton.mp h2)
      (fun _ _ hr => by
        rcases List.mem_cons.mp hr with h1 | h2
        · exact nomatch h1
        · exact nomatch List.mem_singleton.mp h2)
      fun _ => rfl)
    cueStreamTrial_meets

inductive BlindTenAct where
  | pick (d : Fin 10)
  | wait
  | illegal
  deriving DecidableEq

def blindTenAvailable : Door → BlindTenAct → Prop
  | .ask, .pick _ => True
  | .hit, .wait => True
  | .miss, .wait => True
  | _, _ => False

def blindTenRewardNat : Door → Nat
  | .hit => 1
  | _ => 0

def blindTenRewardRat : Door → Rat
  | .hit => 1
  | _ => 0

private theorem blindTenRewardRat_eq_natRat (s : Door) :
    blindTenRewardRat s = natRat (blindTenRewardNat s) := by
  cases s <;> simp [blindTenRewardRat, blindTenRewardNat, natRat, Rat.zero_add]

def blindTenDoor (door : Fin 10) : Member Unit BlindTenAct where
  State := Door
  start := .ask
  observe := fun _ => ()
  reward := blindTenRewardRat
  step := fun
    | .ask, .pick d => bif d == door then .hit else .miss
    | .ask, _ => .miss
    | .hit, _ => .ask
    | .miss, _ => .ask
  goal := fun
    | .hit => true
    | _ => false

def blindTenRefWorld : Member Unit BlindTenAct where
  State := Door
  start := .ask
  observe := fun _ => ()
  reward := fun _ => 0
  step := fun
    | .ask, _ => .miss
    | .hit, _ => .ask
    | .miss, _ => .ask
  goal := fun _ => false

def blindTenMemoryBound (A : Agent Unit BlindTenAct) : Prop :=
  ∃ L : List A.Memory, L.length ≤ 20 ∧ ∀ m, m ∈ L

abbrev blindTenLearner : Agent Unit BlindTenAct where
  Memory := Fin 10 × Bool
  initial := (⟨0, by decide⟩, false)
  act := fun m g =>
    if m.2 then
      (.wait, (if g.2 == 0 then ⟨(m.1.val + 1) % 10, Nat.mod_lt _ (by decide)⟩ else m.1, false))
    else
      (.pick m.1, (m.1, true))

abbrev blindTenStreamTrial : StreamPostcondition.StreamTrial where
  Obs := Unit
  Act := BlindTenAct
  Index := Fin 10
  member := blindTenDoor
  counted := List.finRange 10
  length := 2
  horizon := 11
  lapses := 0
  stopStep := 2
  mode := .twoRivals
  WithinBound := blindTenMemoryBound
  agent := blindTenLearner

abbrev twoRivalsBaseRung : StreamRung where
  toStreamTrial := blindTenStreamTrial
  available := fun _ => blindTenAvailable
  updates := fun _ _ => [.learn (.stream 0), .other]
  work := fun _ _ => 2
  resume := id

private theorem blindTenDoor_mod2 (door : Fin 10) (A : Agent Unit BlindTenAct) :
    ∀ t,
      (t % 2 = 0 → ((blindTenDoor door).run A t).1 = .ask) ∧
      (t % 2 = 1 → ((blindTenDoor door).run A t).1 = .hit ∨
        ((blindTenDoor door).run A t).1 = .miss)
  | 0 => ⟨fun _ => rfl, fun h => absurd h (by decide)⟩
  | t + 1 => by
    obtain ⟨h0, h1⟩ := blindTenDoor_mod2 door A t
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · rcases h1 (by omega) with hs | hs
      · change (blindTenDoor door).step ((blindTenDoor door).run A t).1 _ = .ask
        rw [hs]; rfl
      · change (blindTenDoor door).step ((blindTenDoor door).run A t).1 _ = .ask
        rw [hs]; rfl
    · have hs := h0 (by omega)
      change (blindTenDoor door).step ((blindTenDoor door).run A t).1 _ = .hit ∨
        (blindTenDoor door).step ((blindTenDoor door).run A t).1 _ = .miss
      rw [hs]
      cases (A.act ((blindTenDoor door).run A t).2 _).1 with
      | pick d => cases h : (d == door) <;> simp [blindTenDoor, h]
      | wait => right; rfl
      | illegal => right; rfl

private theorem blindTenDoor_start_2n (door : Fin 10) (A : Agent Unit BlindTenAct) (n : Nat) :
    ((blindTenDoor door).run A (2 * n)).1 = .ask :=
  (blindTenDoor_mod2 door A (2 * n)).1 (by omega)

private theorem blindTenDoor_run_ref (door : Fin 10) (A : Agent Unit BlindTenAct) :
    ∀ t, (∀ u, u ≤ t → (blindTenDoor door).goal ((blindTenDoor door).run A u).1 = false) →
      (blindTenDoor door).run A t = blindTenRefWorld.run A t
  | 0, _ => rfl
  | t + 1, hun => by
    have ih := blindTenDoor_run_ref door A t fun u hu => hun u (Nat.le_succ_of_le hu)
    have hgt := hun t (Nat.le_succ t)
    have hg1 := hun (t + 1) (Nat.le_refl _)
    change (blindTenDoor door).next A ((blindTenDoor door).run A t) =
      blindTenRefWorld.next A (blindTenRefWorld.run A t)
    rw [ih] at hgt ⊢
    rcases hpair : blindTenRefWorld.run A t with ⟨s, m⟩
    rw [hpair] at hgt
    cases s with
    | hit => exact Bool.noConfusion hgt
    | miss => rfl
    | ask =>
      change ((blindTenDoor door).step .ask (A.act m ((), 0)).1, (A.act m ((), 0)).2) =
        (.miss, (A.act m ((), 0)).2)
      have hnext : ((blindTenDoor door).run A (t + 1)).1 =
          (blindTenDoor door).step .ask (A.act m ((), 0)).1 := by
        change ((blindTenDoor door).next A ((blindTenDoor door).run A t)).1 = _
        rw [ih, hpair]; rfl
      rw [hnext] at hg1
      cases ha : (A.act m ((), 0)).1 with
      | pick d =>
        cases heq : (d == door)
        · simp [blindTenDoor, heq]
        · simp [blindTenDoor, ha, heq] at hg1
      | wait => rfl
      | illegal => rfl

private theorem blindTenDoor_keepsNothing_mem (door : Fin 10) (B : Agent Unit BlindTenAct)
    (hK : KeepsNothing B) :
    ∀ t, ((blindTenDoor door).run B t).2 =
      StreamPostcondition.advanceIter (fun m => (B.act m ((), 0)).2) B.initial t
  | 0 => rfl
  | t + 1 => by
    change (B.act ((blindTenDoor door).run B t).2 _).2 =
      (B.act (StreamPostcondition.advanceIter (fun m => (B.act m ((), 0)).2) B.initial t)
        ((), 0)).2
    rw [blindTenDoor_keepsNothing_mem door B hK t]
    exact hK _ _ _

private theorem blindTenDoor_miss_of_ne (door : Fin 10) (A : Agent Unit BlindTenAct) (n : Nat)
    (hne : (A.act ((blindTenDoor door).run A (2 * n)).2 ((), 0)).1 ≠ .pick door) :
    ((blindTenDoor door).run A (2 * n + 1)).1 = .miss := by
  have h2n := blindTenDoor_start_2n door A n
  change (blindTenDoor door).step ((blindTenDoor door).run A (2 * n)).1
    (A.act ((blindTenDoor door).run A (2 * n)).2
      ((blindTenDoor door).observe ((blindTenDoor door).run A (2 * n)).1,
        (blindTenDoor door).reward ((blindTenDoor door).run A (2 * n)).1)).1 = .miss
  rw [h2n]
  change (blindTenDoor door).step .ask (A.act ((blindTenDoor door).run A (2 * n)).2 ((), 0)).1 =
    .miss
  cases ha : (A.act ((blindTenDoor door).run A (2 * n)).2 ((), 0)).1 with
  | pick d =>
    have hd : (d == door) = false := beq_false_of_ne fun h => hne (ha.trans (congrArg _ h))
    simp [blindTenDoor, hd]
  | wait => rfl
  | illegal => rfl

private theorem blindTenStreamTrial_bigClass10 :
    bigClass10.Meets twoRivalsBaseRung.toBigClassTrial := by
  refine bigClassWithShare_meets.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A d n
    refine ⟨[.pick d], show 1 < 2 by decide, ?_⟩
    change (blindTenDoor d).goal
        ((blindTenDoor d).step ((blindTenDoor d).run A (2 * n)).1 (.pick d)) = true
    rw [blindTenDoor_start_2n d A n]
    simp [blindTenDoor]
  · refine ⟨List.nodup_finRange 10, fun (d₁ : Fin 10) _ (d₂ : Fin 10) _ hne => ?_⟩
    refine ⟨[.pick d₁], show 1 < 2 by decide, .inl ?_⟩
    change (blindTenDoor d₁).goal ((blindTenDoor d₁).step .ask (.pick d₁)) ≠
      (blindTenDoor d₂).goal ((blindTenDoor d₂).step .ask (.pick d₁))
    simp [blindTenDoor, beq_false_of_ne hne]
  · refine single_situation_implies_situatedConcealedSmallShare ?_ ?_
    · refine ⟨blindTenRefWorld, fun A d t hun => ?_⟩
      unfold BigClass.given
      have hr := blindTenDoor_run_ref d A t hun
      have hgt : (blindTenDoor d).goal ((blindTenDoor d).run A t).1 = false := hun t (Nat.le_refl t)
      rw [hr] at hgt ⊢
      cases hs : (blindTenRefWorld.run A t).1 with
      | hit => rw [hs] at hgt; exact Bool.noConfusion hgt
      | ask => simp [blindTenDoor, blindTenRefWorld, blindTenRewardRat]
      | miss => simp [blindTenDoor, blindTenRefWorld, blindTenRewardRat]
    · refine ⟨by decide, by decide, 1, by decide, fun B hK n => ?_⟩
      let m0 := StreamPostcondition.advanceIter (fun m => (B.act m ((), 0)).2) B.initial (2 * n)
      have hsol : ∀ d : Fin 10,
          twoRivalsBaseRung.toBigClassTrial.solves B d n = true →
            (B.act m0 ((), 0)).1 = .pick d := by
        intro d hs
        apply Classical.byContradiction
        intro hne
        have hm := blindTenDoor_keepsNothing_mem d B hK (2 * n)
        have h1 := blindTenDoor_miss_of_ne d B n (hm.symm ▸ hne)
        have h0 := blindTenDoor_start_2n d B n
        unfold Trial.solves Trial.attemptTimes Trial.stateAt at hs
        change ((blindTenDoor d).goal ((blindTenDoor d).run B (2 * n + 0)).1 ||
          ((blindTenDoor d).goal ((blindTenDoor d).run B (2 * n + 1)).1 || false)) = true at hs
        simp only [Nat.add_zero] at hs
        rw [h0, h1] at hs
        exact Bool.noConfusion hs
      change ((List.finRange 10).filter fun d =>
        twoRivalsBaseRung.toBigClassTrial.solves B d n).length ≤ 1
      cases ha : (B.act m0 ((), 0)).1 with
      | pick d0 =>
        have hle := list_filter_le_of_imp (List.finRange 10)
          (fun d => twoRivalsBaseRung.toBigClassTrial.solves B d n)
          (fun d => decide (d = d0))
          (fun d _ hs => by
            have hp := hsol d hs
            rw [ha] at hp
            exact decide_eq_true (BlindTenAct.pick.inj hp).symm)
        have hcard := list_filter_eq_le_one (List.finRange 10) (List.nodup_finRange 10) d0
        exact Nat.le_trans hle hcard
      | wait =>
        have h0 : ((List.finRange 10).filter fun d =>
            twoRivalsBaseRung.toBigClassTrial.solves B d n) = [] := by
          rw [List.filter_eq_nil_iff]
          intro d _ hs
          have hp := hsol d hs; rw [ha] at hp; cases hp
        rw [h0]; exact Nat.zero_le 1
      | illegal =>
        have h0 : ((List.finRange 10).filter fun d =>
            twoRivalsBaseRung.toBigClassTrial.solves B d n) = [] := by
          rw [List.filter_eq_nil_iff]
          intro d _ hs
          have hp := hsol d hs; rw [ha] at hp; cases hp
        rw [h0]; exact Nat.zero_le 1
  · refine ⟨fun g => decide (0 < g.2), fun A d t => ?_⟩
    unfold BigClass.given Trial.stateAt
    generalize ((blindTenDoor d).run A t).1 = s
    cases s with
    | hit => change decide ((0 : Rat) < 1) = true; decide
    | ask => change decide ((0 : Rat) < 0) = false; decide
    | miss => change decide ((0 : Rat) < 0) = false; decide
  · intro A d n
    exact blindTenDoor_start_2n d A n

private theorem blindTenLearner_run_2n (door : Fin 10) :
    ∀ n,
      (blindTenDoor door).run blindTenLearner (2 * n) =
        (.ask, (⟨min n door.val, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) door.isLt⟩, false))
  | 0 => by
    simp only [Nat.mul_zero, Nat.zero_min]
    rfl
  | n + 1 => by
    have ih := blindTenLearner_run_2n door n
    have hmul : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [hmul]
    change (blindTenDoor door).next blindTenLearner
      ((blindTenDoor door).next blindTenLearner
        ((blindTenDoor door).run blindTenLearner (2 * n))) = _
    rw [ih]
    by_cases hlt : n < door.val
    · have hne :
          (⟨min n door.val, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) door.isLt⟩ == door) =
            false := beq_false_of_ne fun h => by
        have hv := congrArg Fin.val h; dsimp only at hv; omega
      have hmod : (min n door.val + 1) % 10 = min (n + 1) door.val := by
        have hd := door.isLt; omega
      simp only [Member.next, blindTenDoor, blindTenLearner, hne, Bool.cond_false,
        Bool.false_eq_true, ↓reduceIte, blindTenRewardRat, beq_self_eq_true]
      exact Prod.ext rfl (Prod.ext (Fin.ext hmod) rfl)
    · have heq :
          (⟨min n door.val, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) door.isLt⟩ == door) =
            true := beq_iff_eq.mpr (Fin.ext (by dsimp only; omega))
      have hmin : min n door.val = min (n + 1) door.val := by omega
      have h10 : ((1 : Rat) == 0) = false := by decide
      simp only [Member.next, blindTenDoor, blindTenLearner, heq, Bool.cond_true,
        Bool.false_eq_true, ↓reduceIte, blindTenRewardRat, h10]
      exact Prod.ext rfl (Prod.ext (Fin.ext hmin) rfl)

private theorem blindTenLearner_attempt_nat (door : Fin 10) (n : Nat) :
    blindTenRewardNat ((blindTenDoor door).run blindTenLearner (2 * n)).1 +
      blindTenRewardNat ((blindTenDoor door).run blindTenLearner (2 * n + 1)).1 =
      if door.val ≤ n then 1 else 0 := by
  have h2n := blindTenLearner_run_2n door n
  have h1 : (blindTenDoor door).run blindTenLearner (2 * n + 1) =
      (blindTenDoor door).next blindTenLearner
        ((blindTenDoor door).run blindTenLearner (2 * n)) := rfl
  rw [h1, h2n]
  by_cases hle : door.val ≤ n
  · simp [Member.next, blindTenDoor, blindTenLearner, blindTenRewardNat, hle]
  · have hne :
        (⟨min n door.val, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) door.isLt⟩ == door) =
          false := beq_false_of_ne fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    simp [Member.next, blindTenDoor, blindTenLearner, blindTenRewardNat, hne, hle]

private theorem blindTenLearner_solves_iff (door : Fin 10) (n : Nat) :
    blindTenStreamTrial.solves blindTenLearner door n = decide (door.val ≤ n) := by
  have h2n := blindTenLearner_run_2n door n
  have h1 : (blindTenDoor door).run blindTenLearner (2 * n + 1) =
      (blindTenDoor door).next blindTenLearner
        ((blindTenDoor door).run blindTenLearner (2 * n)) := rfl
  unfold StreamPostcondition.StreamTrial.solves StreamPostcondition.StreamTrial.attemptTimes
    StreamPostcondition.StreamTrial.stateAt
  change ((blindTenDoor door).goal ((blindTenDoor door).run blindTenLearner (2 * n + 0)).1 ||
    ((blindTenDoor door).goal ((blindTenDoor door).run blindTenLearner (2 * n + 1)).1 || false)) = _
  simp only [Nat.add_zero]
  rw [h1, h2n]
  by_cases hle : door.val ≤ n
  · simp [Member.next, blindTenDoor, blindTenLearner, hle]
  · have hne :
        (⟨min n door.val, Nat.lt_of_le_of_lt (Nat.min_le_right _ _) door.isLt⟩ == door) =
          false := beq_false_of_ne fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv; omega
    simp [Member.next, blindTenDoor, blindTenLearner, hne, hle]

private def blindTenTotalNat (A : Agent Unit BlindTenAct) : Nat :=
  ((List.finRange 10).map fun d =>
    ((List.range 22).map fun t => blindTenRewardNat ((blindTenDoor d).run A t).1).sum).sum

private theorem blindTenStreamTrial_total_eq_natRat (A : Agent Unit BlindTenAct) :
    blindTenStreamTrial.totalStreamReward A = natRat (blindTenTotalNat A) := by
  unfold StreamPostcondition.StreamTrial.totalStreamReward
    StreamPostcondition.StreamTrial.streamEarned StreamPostcondition.StreamTrial.horizonSteps
    StreamPostcondition.StreamTrial.stateAt blindTenTotalNat
  change ((List.finRange 10).map fun d =>
      ((List.range 22).map fun t =>
        blindTenRewardRat ((blindTenDoor d).run A t).1).sum).sum = natRat _
  have hinner : ∀ d : Fin 10,
      ((List.range 22).map fun t => blindTenRewardRat ((blindTenDoor d).run A t).1).sum =
        natRat ((List.range 22).map fun t =>
          blindTenRewardNat ((blindTenDoor d).run A t).1).sum := fun d => by
    have hmap : ((List.range 22).map fun t => blindTenRewardRat ((blindTenDoor d).run A t).1) =
        ((List.range 22).map fun t => natRat (blindTenRewardNat ((blindTenDoor d).run A t).1)) :=
      StreamPostcondition.list_map_eq_of_forall fun t _ => blindTenRewardRat_eq_natRat _
    rw [hmap]
    exact list_sum_natRat (List.range 22) fun t => blindTenRewardNat ((blindTenDoor d).run A t).1
  have houter : ((List.finRange 10).map fun d =>
        ((List.range 22).map fun t => blindTenRewardRat ((blindTenDoor d).run A t).1).sum) =
      ((List.finRange 10).map fun d =>
        natRat ((List.range 22).map fun t =>
          blindTenRewardNat ((blindTenDoor d).run A t).1).sum) :=
    StreamPostcondition.list_map_eq_of_forall fun d _ => hinner d
  rw [houter]
  exact list_sum_natRat (List.finRange 10) _

private theorem blindTenTotalNat_eq_by_attempt (A : Agent Unit BlindTenAct) :
    blindTenTotalNat A =
      ((List.range 11).map fun n =>
        ((List.finRange 10).map fun d =>
          blindTenRewardNat ((blindTenDoor d).run A (2 * n)).1 +
            blindTenRewardNat ((blindTenDoor d).run A (2 * n + 1)).1).sum).sum := by
  unfold blindTenTotalNat
  have hsplit : ∀ d : Fin 10,
      ((List.range 22).map fun t => blindTenRewardNat ((blindTenDoor d).run A t).1).sum =
        ((List.range 11).map fun n =>
          blindTenRewardNat ((blindTenDoor d).run A (2 * n)).1 +
            blindTenRewardNat ((blindTenDoor d).run A (2 * n + 1)).1).sum :=
    fun d => list_sum_nat_range_mul2 (fun t => blindTenRewardNat ((blindTenDoor d).run A t).1) 11
  have hmap : ((List.finRange 10).map fun d =>
        ((List.range 22).map fun t => blindTenRewardNat ((blindTenDoor d).run A t).1).sum) =
      ((List.finRange 10).map fun d =>
        ((List.range 11).map fun n =>
          blindTenRewardNat ((blindTenDoor d).run A (2 * n)).1 +
            blindTenRewardNat ((blindTenDoor d).run A (2 * n + 1)).1).sum) :=
    StreamPostcondition.list_map_eq_of_forall fun d _ => hsplit d
  rw [hmap]
  exact list_sum_nat_comm (List.finRange 10) (List.range 11) _

private theorem blindTenLearner_totalNat : blindTenTotalNat blindTenLearner = 65 := by
  rw [blindTenTotalNat_eq_by_attempt]
  have hmap : ((List.range 11).map fun n =>
        ((List.finRange 10).map fun d =>
          blindTenRewardNat ((blindTenDoor d).run blindTenLearner (2 * n)).1 +
            blindTenRewardNat ((blindTenDoor d).run blindTenLearner (2 * n + 1)).1).sum) =
      ((List.range 11).map fun n =>
        ((List.finRange 10).map fun d => if d.val ≤ n then 1 else 0).sum) :=
    StreamPostcondition.list_map_eq_of_forall fun n _ => congrArg List.sum
      (StreamPostcondition.list_map_eq_of_forall fun d _ => blindTenLearner_attempt_nat d n)
  rw [hmap]
  decide

private theorem blindTen_freezes_bound (B : Agent Unit BlindTenAct)
    (hF : StreamPostcondition.FreezesOnTrial blindTenStreamTrial B 2) :
    blindTenTotalNat B ≤ 21 := by
  rw [blindTenTotalNat_eq_by_attempt]
  let firstList : List (Fin 10) :=
    match (B.act B.initial ((), 0)).1 with
    | .pick d0 => [d0]
    | _ => []
  have hFirstLen : firstList.length ≤ 1 := by
    dsimp only [firstList]
    cases (B.act B.initial ((), 0)).1 <;> simp [List.length]
  have hMiss2 : ∀ d : Fin 10, d ∉ firstList →
      ((blindTenDoor d).run B 2).2 = (blindTenRefWorld.run B 2).2 := by
    intro d hnot
    have hne : (B.act B.initial ((), 0)).1 ≠ .pick d := by
      intro hp
      apply hnot
      dsimp only [firstList]
      rw [hp]
      exact .head _
    have h1 := blindTenDoor_miss_of_ne d B 0 hne
    have hrun := blindTenDoor_run_ref d B 2 fun u hu => by
      have hcases : u = 0 ∨ u = 1 ∨ u = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · rfl
      · rw [h1]; rfl
      · rw [blindTenDoor_start_2n d B 1]; rfl
    exact congrArg Prod.snd hrun
  let m2 := (blindTenRefWorld.run B 2).2
  have hAttempt : ∀ n, n < 11 →
      ((List.finRange 10).map fun d =>
        blindTenRewardNat ((blindTenDoor d).run B (2 * n)).1 +
          blindTenRewardNat ((blindTenDoor d).run B (2 * n + 1)).1).sum ≤
        if n = 0 then 1 else 2 := by
    intro n _
    cases n with
    | zero =>
      rw [ite_eq_left rfl]
      let target0 : Option (Fin 10) :=
        match (B.act B.initial ((), 0)).1 with
        | .pick d => some d
        | _ => none
      have hsplit := list_sum_nat_split_mem (List.finRange 10) [] (List.nodup_finRange 10)
        (fun d => blindTenRewardNat ((blindTenDoor d).run B 0).1 +
          blindTenRewardNat ((blindTenDoor d).run B 1).1)
        1 target0 1
        (fun _ _ hm => nomatch hm)
        (fun d _ _ _ => by
          change blindTenRewardNat .ask + blindTenRewardNat ((blindTenDoor d).run B 1).1 ≤ 1
          cases ((blindTenDoor d).run B 1).1 <;> simp [blindTenRewardNat])
        (fun d _ _ hne => by
          have hnePick : (B.act B.initial ((), 0)).1 ≠ .pick d := by
            intro hp; apply hne; dsimp only [target0]; rw [hp]
          rw [blindTenDoor_miss_of_ne d B 0 hnePick]; rfl)
      simp only [List.length_nil, Nat.zero_mul, Nat.zero_add] at hsplit
      exact hsplit
    | succ n' =>
      rw [ite_eq_right (Nat.succ_ne_zero n')]
      let mN := StreamPostcondition.advanceIter (fun m => (B.act m ((), 0)).2) m2 (2 * n')
      let targetN : Option (Fin 10) :=
        match (B.act mN ((), 0)).1 with
        | .pick d => some d
        | _ => none
      have hsplit := list_sum_nat_split_mem (List.finRange 10) firstList (List.nodup_finRange 10)
        (fun d => blindTenRewardNat ((blindTenDoor d).run B (2 * (n' + 1))).1 +
          blindTenRewardNat ((blindTenDoor d).run B (2 * (n' + 1) + 1)).1)
        1 targetN 1
        (fun d _ _ => by
          rw [blindTenDoor_start_2n d B (n' + 1)]
          cases ((blindTenDoor d).run B (2 * (n' + 1) + 1)).1 <;> decide)
        (fun d _ _ _ => by
          rw [blindTenDoor_start_2n d B (n' + 1)]
          cases ((blindTenDoor d).run B (2 * (n' + 1) + 1)).1 <;> decide)
        (fun d _ hnot hne => by
          have hnePick : (B.act mN ((), 0)).1 ≠ .pick d := by
            intro hp; apply hne; dsimp only [targetN]; rw [hp]
          have hmem : ((blindTenDoor d).run B (2 * (n' + 1))).2 = mN := by
            have hFm : StreamPostcondition.FreezesAfterMemory B m2 :=
              Eq.mp (congrArg (StreamPostcondition.FreezesAfterMemory B) (hMiss2 d hnot))
                (hF d (List.mem_finRange d))
            have hc := freezesAfterMemory_canon B ((), 0) m2 hFm
              2 (hMiss2 d hnot) (2 * (n' + 1)) (by omega)
            have hsub : 2 * (n' + 1) - 2 = 2 * n' := by omega
            rw [hsub] at hc
            exact hc
          rw [blindTenDoor_start_2n d B (n' + 1),
            blindTenDoor_miss_of_ne d B (n' + 1) (hmem.symm ▸ hnePick)]
          rfl)
      omega
  have hsum := list_sum_nat_le (List.range 11) _ (fun n => if n = 0 then 1 else 2)
    (fun n hn => hAttempt n (List.mem_range.mp hn))
  have heval : ((List.range 11).map fun n => if n = 0 then 1 else 2).sum = 21 := by decide
  omega

private theorem blindTenStreamTrial_meets :
    StreamPostcondition.streamPostcondition.Meets blindTenStreamTrial := by
  refine StreamPostcondition.streamPostcondition_meets.mpr
    ⟨show (List.finRange 10).Nodup by decide, ⟨by decide, show 2 < 2 * 11 by decide⟩,
      show 0 + 1 < 11 by decide, ?_, ?_, ?_,
      StreamPostcondition.finiteMemoryBound_closed 20, ?_, ?_, ?_, ?_, ?_⟩
  · intro d _ t _ s _
    refine ⟨?_, fun hlt => ?_⟩
    · change (0 : Rat) < blindTenRewardRat s ↔ (blindTenDoor d).goal s = true
      cases s with
      | hit => exact ⟨fun _ => rfl, fun _ => by decide⟩
      | ask => exact ⟨fun h => False.elim (Rat.lt_irrefl h), fun h => Bool.noConfusion h⟩
      | miss => exact ⟨fun h => False.elim (Rat.lt_irrefl h), fun h => Bool.noConfusion h⟩
    · change blindTenRewardRat s < 0 at hlt
      cases s <;> exact False.elim ((show ¬ _ from by decide) hlt)
  · refine ⟨⟨0, by decide⟩,
      show (⟨0, by decide⟩ : Fin 10) ∈ List.finRange 10 by decide, 0, by decide, ?_⟩
    rw [blindTenLearner_solves_iff]
    decide
  · refine ⟨(List.finRange 10).flatMap fun d => [(d, false), (d, true)],
      by decide, fun m => ?_⟩
    rcases m with ⟨d, b⟩
    rw [List.mem_flatMap]
    refine ⟨d, List.mem_finRange d, ?_⟩
    cases b <;> simp
  · intro B hK
    rw [blindTenStreamTrial_total_eq_natRat, blindTenStreamTrial_total_eq_natRat,
      blindTenLearner_totalNat]
    have hle := blindTen_freezes_bound B (StreamPostcondition.keepsNothing_freezesOnTrial _ hK 2)
    exact natRat_lt (by omega)
  · intro hMode
    cases hMode
  · intro B _ hF
    rw [blindTenStreamTrial_total_eq_natRat, blindTenStreamTrial_total_eq_natRat,
      blindTenLearner_totalNat]
    have hle := blindTen_freezes_bound B hF
    exact natRat_lt (by omega)
  · intro d
    refine ⟨[], Nat.le_refl 0, fun n n' hle _ _ hs _ => ?_⟩
    rw [blindTenLearner_solves_iff] at hs ⊢
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true hs) hle)
  · intro d n n' hle _ _ hs
    rw [blindTenLearner_solves_iff] at hs
    refine ⟨n', Nat.le_refl _, by omega, ?_⟩
    rw [blindTenLearner_solves_iff]
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true hs) hle)

private theorem twoRivalsBaseRung_interface_met (i : Fin 10) :
    worldInterface.Meets (couple (twoRivalsBaseRung.memberWorld i) twoRivalsBaseRung.agent) := by
  have hinv : ∀ ins t s m,
      (couple (twoRivalsBaseRung.memberWorld i) twoRivalsBaseRung.agent).Reaches ins t s m →
        (t % 2 = 0 ∧ s = .ask ∧ m.2 = false) ∨
        (t % 2 = 1 ∧ (s = .hit ∨ s = .miss) ∧ m.2 = true) := by
    intro ins t s m hR
    induction hR with
    | start => exact .inl ⟨rfl, rfl, rfl⟩
    | @next t s m _ _ ih =>
      rcases ih with ⟨hm, rfl, hp⟩ | ⟨hm, hs, hp⟩
      · right
        refine ⟨by omega, ?_, ?_⟩
        · change (blindTenDoor i).step .ask (blindTenLearner.act m ((), 0)).1 = .hit ∨
            (blindTenDoor i).step .ask (blindTenLearner.act m ((), 0)).1 = .miss
          simp only [blindTenLearner, hp, Bool.false_eq_true, ↓reduceIte]
          cases h : (m.1 == i) <;> simp [blindTenDoor, h]
        · change (blindTenLearner.act m ((), 0)).2.2 = true
          simp [blindTenLearner, hp]
      · left
        rcases hs with rfl | rfl
        · refine ⟨by omega, rfl, ?_⟩
          change (blindTenLearner.act m ((), 1)).2.2 = false
          simp [blindTenLearner, hp]
        · refine ⟨by omega, rfl, ?_⟩
          change (blindTenLearner.act m ((), 0)).2.2 = false
          simp [blindTenLearner, hp]
  refine worldInterface_meets.mpr ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun ins t s m hT => ?_, fun ins t s m hR => ?_,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun ins t₀ hstop => ⟨t₀, Nat.le_refl _, fun s m h => by
      have hgo : (couple (twoRivalsBaseRung.memberWorld i) twoRivalsBaseRung.agent).goesOn s m
          (ins t₀) = true := h.2
      rw [hstop t₀ (Nat.le_refl _)] at hgo
      exact Bool.noConfusion hgo⟩, ⟨false, rfl⟩⟩
  · rcases hinv ins t s m hT.1 with ⟨_, rfl, hp⟩ | ⟨_, hs, hp⟩
    · change blindTenAvailable .ask (blindTenLearner.act m ((), 0)).1
      simp [blindTenLearner, hp, blindTenAvailable]
    · rcases hs with rfl | rfl
      · change blindTenAvailable .hit (blindTenLearner.act m ((), 1)).1
        simp [blindTenLearner, hp, blindTenAvailable]
      · change blindTenAvailable .miss (blindTenLearner.act m ((), 0)).1
        simp [blindTenLearner, hp, blindTenAvailable]
  · rcases hinv ins t s m hR with ⟨_, rfl, _⟩ | ⟨_, hs, _⟩
    · exact ⟨.pick ⟨0, by decide⟩, trivial⟩
    · rcases hs with rfl | rfl
      · exact ⟨.wait, trivial⟩
      · exact ⟨.wait, trivial⟩

theorem twoRivalsBase_modeB_mission : ModeBMission twoRivalsBaseRung :=
  ModeBMission.of_records
    twoRivalsBaseRung_interface_met
    blindTenStreamTrial_bigClass10
    (fun _ => learner_meets _ _ _ _ _ (fun _ _ => Nat.le_refl _)
      (fun _ _ d hd => by
        rcases List.mem_cons.mp hd with h1 | h2
        · exact Update.learn.inj h1
        · exact nomatch List.mem_singleton.mp h2)
      ⟨2, fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
      ⟨(List.finRange 10).flatMap fun d => [(d, false), (d, true)], fun m => by
        rcases m with ⟨d, b⟩
        rw [List.mem_flatMap]
        refine ⟨d, List.mem_finRange d, ?_⟩
        cases b <;> simp⟩
      (.inl fun _ _ => ⟨_, List.mem_cons_self⟩)
      (.inr fun _ _ hp => by
        rcases List.mem_cons.mp hp with h1 | h2
        · exact nomatch h1
        · exact nomatch List.mem_singleton.mp h2)
      (fun _ _ hr => by
        rcases List.mem_cons.mp hr with h1 | h2
        · exact nomatch h1
        · exact nomatch List.mem_singleton.mp h2)
      fun _ => rfl)
    blindTenStreamTrial_meets

def legacyTwoPhaseRung : StreamRung where
  toStreamTrial := StreamPostcondition.streamBase
  available := fun _ _ _ => True
  updates := fun _ _ => [.learn (.stream 0), .other]
  work := fun _ _ => 2
  resume := id

theorem legacyTwoPhaseRung_not_modeBMission : ¬ ModeBMission legacyTwoPhaseRung := by
  intro hm
  obtain ⟨_, _, k, hmul, hbound⟩ :=
    situatedConcealedSmallShare_implies_frozenShareAtMost (bigClassWithShare_meets.mp hm.big).2.2.1
  have h1 := hbound (always (false, false)) (always_keepsNothing (false, false)) 0
  have hsol : legacyTwoPhaseRung.toBigClassTrial.solvedCount (always (false, false)) 0 = 2 := by
    decide
  have hlen : legacyTwoPhaseRung.toBigClassTrial.counted.length = 4 := rfl
  omega

def illegalActionRung : StreamRung :=
  { twoRivalsBaseRung with
    available := fun _ s a => (s = .ask → a ≠ .pick ⟨0, by decide⟩) ∧ blindTenAvailable s a }

theorem illegalActionRung_someActionAvailable (i : illegalActionRung.Index) (s : Door) :
    ∃ a : BlindTenAct, illegalActionRung.available i s a := by
  cases s with
  | ask =>
    exact ⟨.pick ⟨1, by decide⟩,
      ⟨fun _ h => Nat.noConfusion (Fin.mk.inj (BlindTenAct.pick.inj h)), trivial⟩⟩
  | hit => exact ⟨.wait, ⟨fun h => Door.noConfusion h, trivial⟩⟩
  | miss => exact ⟨.wait, ⟨fun h => Door.noConfusion h, trivial⟩⟩

theorem illegalActionRung_not_modeBMission : ¬ ModeBMission illegalActionRung := by
  intro hm
  have hI := (worldInterface_meets.mp (hm.interface ⟨0, by decide⟩)).2.2.1
  have hbad := hI neverStop 0 .ask blindTenLearner.initial ⟨.start, rfl⟩
  exact hbad.1 rfl rfl

theorem modeB_twoRivals_vs_threeRivals_separation :
    ModeBMission twoRivalsBaseRung ∧
      StreamPostcondition.RewardDriven twoRivalsBaseRung.agent ∧
      ∀ r : StreamRung, r.mode = .threeRivals → ModeBMission r →
        ¬ StreamPostcondition.RewardDriven r.agent :=
  ⟨twoRivalsBase_modeB_mission,
    StreamPostcondition.unitObs_rewardDriven blindTenLearner,
    fun _ hMode hm => hm.threeRivals_not_rewardDriven hMode⟩

theorem modeA_vs_modeB_separation :
    ModeAMission (doorsRung List.sum 1) ∧
      ModeBMission streamBaseRung ∧
      streamBaseRung.mode = .threeRivals ∧
      ¬ StreamPostcondition.RewardDriven streamBaseRung.agent ∧
      ¬ StreamPostcondition.FreezesOnTrial streamBaseRung.toStreamTrial
          streamBaseRung.agent streamBaseRung.stopStep :=
  ⟨doors_mission List.sum 1 fair_sum_one,
    streamBase_modeB_mission,
    rfl,
    streamBase_modeB_mission.threeRivals_not_rewardDriven rfl,
    streamBase_modeB_mission.not_freezes⟩

end AcornVerif.Intent.MissionTheorem
