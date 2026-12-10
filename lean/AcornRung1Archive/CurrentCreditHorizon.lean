module

public import Acorn.Handcrafted.StepParts
public import AcornRung1Archive.CurrentPreReward
public import AcornVerif.CurrentControl

@[expose] public section

namespace AcornVerif.CurrentCreditHorizon
open Acorn Acorn.Features Acorn.Handcrafted

def creditReach : Criterion → Nat
  | .discounted => 119
  | .differential => 132

structure Laid (dimension : Dimension) (actions : Nat) where
  features : SwiftTd.ActiveSet dimension
  row : Action actions

def Laid.Lays {dimension : Dimension} {actions : Nat} (step : Laid dimension actions)
    (row : Action actions) (slot : FeatIdx dimension) : Prop :=
  step.row = row ∧ slot ∈ step.features.indices

section Words

open AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.CurrentBackupBounds

def Small (word : Binary32) : Prop := word.Finite ∧ |numerical32 word| ≤ 4

def four : Binary32 := ⟨0x40800000⟩

def minusFour : Binary32 := ⟨0xc0800000⟩

theorem four_value : numerical32 four = 4 := by
  change (1:ℚ) * 8388608 * (2:ℚ) ^ (-21:Int) = 4
  norm_num

theorem minusFour_value : numerical32 minusFour = -4 := by
  change (-1:ℚ) * 8388608 * (2:ℚ) ^ (-21:Int) = -4
  norm_num

theorem num_le {left right : Binary32} (hl : left.Finite) (hr : right.Finite)
    (order : left.key ≤ right.key) : numerical32 left ≤ numerical32 right :=
  (numerical32_order left right hl hr).mpr order

theorem key_le {left right : Binary32} (hl : left.Finite) (hr : right.Finite)
    (order : numerical32 left ≤ numerical32 right) : left.key ≤ right.key :=
  (numerical32_order left right hl hr).mp order

theorem small_of_key {word : Binary32} (finite : word.Finite) (lower : minusFour.key ≤ word.key)
    (upper : word.key ≤ four.key) : Small word := by
  have lo := num_le (by decide) finite lower
  have hi := num_le finite (by decide) upper
  rw [minusFour_value] at lo
  rw [four_value] at hi
  exact ⟨finite, abs_le.mpr ⟨lo, hi⟩⟩

theorem small_between {word lower upper : Binary32} (finite : word.Finite) (hl : Small lower)
    (hu : Small upper) (lo : numerical32 lower ≤ numerical32 word)
    (hi : numerical32 word ≤ numerical32 upper) : Small word :=
  ⟨finite, abs_le.mpr ⟨le_trans (abs_le.mp hl.2).1 lo, le_trans hi (abs_le.mp hu.2).2⟩⟩

theorem zero_value : numerical32 Binary32.zero = 0 := rfl

private theorem q_consts :
    (0 : ℚ) ≤ 4 ∧ (-4 : ℚ) ≤ 0 ∧ (-4 : ℚ) ≤ -1 ∧ (1 : ℚ) ≤ 4 ∧
      (4 : ℚ) + 4 ≤ 512 ∧ (4 : ℚ) + 4 ≤ 8589934592 ∧ (4 : ℚ) * 4 ≤ 512 ∧
      (8388608 : ℚ) = (2 : ℚ) ^ (23 : Int) ∧ (0 : ℚ) < 8388608 ∧ (0 : ℚ) ≤ 8388608 ∧
      (2 : ℚ) ^ (2 : Int) ≤ 4 := by
  norm_num

theorem small_zero : Small Binary32.zero :=
  ⟨by decide, by rw [zero_value, abs_zero]; exact q_consts.1⟩

theorem rounded_unique {source first second : ℚ} (left : Rounded source first)
    (right : Rounded source second) : first = second :=
  le_antisymm (left.mono right le_rfl) (right.mono left le_rfl)

theorem add_small {left right : Binary32} (hl : Small left) (hr : Small right) :
    (left.add right).Finite ∧
      Rounded (numerical32 left + numerical32 right) (numerical32 (left.add right)) :=
  binary32_rounded_add left right hl.1 hr.1
    ((abs_add_le _ _).trans ((add_le_add hl.2 hr.2).trans q_consts.2.2.2.2.2.1))

theorem mul_small {left right : Binary32} (hl : Small left) (hr : Small right) :
    (left.mul right).Finite ∧
      Rounded (numerical32 left * numerical32 right) (numerical32 (left.mul right)) :=
  binary32_rounded_mul left right hl.1 hr.1 (by
    rw [abs_mul]
    exact (mul_le_mul hl.2 hr.2 (abs_nonneg _) q_consts.1).trans q_consts.2.2.2.2.2.2.1)

theorem sub_small {left right : Binary32} (hl : Small left) (hr : Small right) :
    (left.sub right).Finite ∧
      Rounded (numerical32 left - numerical32 right) (numerical32 (left.sub right)) :=
  binary32_rounded_sub left right hl.1 hr.1
    ((abs_sub _ _).trans ((add_le_add hl.2 hr.2).trans q_consts.2.2.2.2.1))

theorem exact_word {word : Binary32} (finite : word.Finite) :
    Rounded (numerical32 word) (numerical32 word) :=
  binary32_rounded_exact word finite

theorem add_mono {a b c d : Binary32} (ha : Small a) (hb : Small b) (hc : Small c)
    (hd : Small d) (ac : numerical32 a ≤ numerical32 c) (bd : numerical32 b ≤ numerical32 d) :
    numerical32 (a.add b) ≤ numerical32 (c.add d) :=
  (add_small ha hb).2.mono (add_small hc hd).2 (add_le_add ac bd)

theorem sub_mono {a b c d : Binary32} (ha : Small a) (hb : Small b) (hc : Small c)
    (hd : Small d) (ac : numerical32 a ≤ numerical32 c) (db : numerical32 d ≤ numerical32 b) :
    numerical32 (a.sub b) ≤ numerical32 (c.sub d) :=
  (sub_small ha hb).2.mono (sub_small hc hd).2 (sub_le_sub ac db)

theorem mul_mono {a b c d : Binary32} (ha : Small a) (hb : Small b) (hc : Small c)
    (hd : Small d) (a0 : 0 ≤ numerical32 a) (b0 : 0 ≤ numerical32 b)
    (ac : numerical32 a ≤ numerical32 c) (bd : numerical32 b ≤ numerical32 d) :
    numerical32 (a.mul b) ≤ numerical32 (c.mul d) :=
  (mul_small ha hb).2.mono (mul_small hc hd).2 (mul_le_mul ac bd b0 (le_trans a0 ac))

theorem rounded_nonneg {source result : ℚ} (rounded : Rounded source result)
    (nonneg : 0 ≤ source) : 0 ≤ result :=
  rounded_zero.mono rounded nonneg

theorem mul_nonneg' {a b : Binary32} (ha : Small a) (hb : Small b) (a0 : 0 ≤ numerical32 a)
    (b0 : 0 ≤ numerical32 b) : 0 ≤ numerical32 (a.mul b) :=
  rounded_nonneg (mul_small ha hb).2 (mul_nonneg a0 b0)

theorem add_nonneg' {a b : Binary32} (ha : Small a) (hb : Small b) (a0 : 0 ≤ numerical32 a)
    (b0 : 0 ≤ numerical32 b) : 0 ≤ numerical32 (a.add b) :=
  rounded_nonneg (add_small ha hb).2 (add_nonneg a0 b0)

theorem mul_le_self {a b : Binary32} (ha : Small a) (hb : Small b) (a0 : 0 ≤ numerical32 a)
    (b1 : numerical32 b ≤ 1) : numerical32 (a.mul b) ≤ numerical32 a :=
  (mul_small ha hb).2.mono (exact_word ha.1) (mul_le_of_le_one_right a0 b1)

theorem le_add_right {a b : Binary32} (ha : Small a) (hb : Small b) (b0 : 0 ≤ numerical32 b) :
    numerical32 a ≤ numerical32 (a.add b) :=
  (exact_word ha.1).mono (add_small ha hb).2 (le_add_of_nonneg_right b0)

theorem le_add_left {a b : Binary32} (ha : Small a) (hb : Small b) (a0 : 0 ≤ numerical32 a) :
    numerical32 b ≤ numerical32 (a.add b) :=
  (exact_word hb.1).mono (add_small ha hb).2 (le_add_of_nonneg_left a0)

private theorem small_of_unit {word : Binary32} (finite : word.Finite)
    (lo : 0 ≤ numerical32 word) (hi : numerical32 word ≤ 1) : Small word :=
  ⟨finite, abs_le.mpr ⟨le_trans q_consts.2.1 lo, le_trans hi q_consts.2.2.2.1⟩⟩

private theorem small_of_abs_le_one {word : Binary32} (finite : word.Finite)
    (lo : -1 ≤ numerical32 word) (hi : numerical32 word ≤ 1) : Small word :=
  ⟨finite, abs_le.mpr ⟨le_trans q_consts.2.2.1 lo, le_trans hi q_consts.2.2.2.1⟩⟩

end Words

section Slots

open AcornVerif.CurrentLearner
open SwiftTd (ActiveSet swapRemove)

variable {cfg : Acorn.Config} {dimension : Dimension}

structure Slot where
  weight : Binary32
  beta : Binary32
  regs : Vector Binary32 9

abbrev Slot.z (slot : Slot) : Binary32 := slot.regs[0]
abbrev Slot.zDelta (slot : Slot) : Binary32 := slot.regs[1]
abbrev Slot.zBar (slot : Slot) : Binary32 := slot.regs[2]
abbrev Slot.lastAlpha (slot : Slot) : Binary32 := slot.regs[3]
abbrev Slot.deltaWeight (slot : Slot) : Binary32 := slot.regs[4]
abbrev Slot.h (slot : Slot) : Binary32 := slot.regs[5]
abbrev Slot.hOld (slot : Slot) : Binary32 := slot.regs[6]
abbrev Slot.hTemp (slot : Slot) : Binary32 := slot.regs[7]
abbrev Slot.p (slot : Slot) : Binary32 := slot.regs[8]

def slotOf (state : NumericState cfg dimension) (idx : FeatIdx dimension) : Slot :=
  ⟨(state.weights.get idx).value, (state.beta.get idx).value, registers state idx⟩

section Reads
variable (state : NumericState cfg dimension) (idx : FeatIdx dimension)
theorem slotOf_weight : (slotOf state idx).weight = (state.weights.get idx).value := rfl
theorem slotOf_beta : (slotOf state idx).beta = (state.beta.get idx).value := rfl
theorem slotOf_z : (slotOf state idx).z = (state.transient.z.get idx).value := rfl
theorem slotOf_zDelta : (slotOf state idx).zDelta = (state.transient.zDelta.get idx).value := rfl
theorem slotOf_zBar : (slotOf state idx).zBar = (state.transient.zBar.get idx).value := rfl
theorem slotOf_lastAlpha :
    (slotOf state idx).lastAlpha = (state.transient.lastAlpha.get idx).value := rfl
theorem slotOf_deltaWeight :
    (slotOf state idx).deltaWeight = (state.transient.deltaWeight.get idx).value := rfl
theorem slotOf_h : (slotOf state idx).h = (state.transient.h.get idx).value := rfl
theorem slotOf_hOld : (slotOf state idx).hOld = (state.transient.hOld.get idx).value := rfl
theorem slotOf_hTemp : (slotOf state idx).hTemp = (state.transient.hTemp.get idx).value := rfl
theorem slotOf_p : (slotOf state idx).p = (state.transient.p.get idx).value := rfl
end Reads

theorem slotOf_first_other (state : NumericState cfg dimension) (idx other : FeatIdx dimension)
    (different : idx ≠ other) (delta vDelta decay : Binary32) :
    slotOf (state.firstLoopElement idx delta vDelta decay).1 other = slotOf state other := by
  have frame := first_element_frame state idx other different delta vDelta decay
  simp only [slotOf, frame.1, frame.2.1, frame.2.2]

theorem slotOf_clear_other (state : NumericState cfg dimension) (idx other : FeatIdx dimension)
    (different : idx ≠ other) :
    slotOf (state.clearFeatureRegisters idx) other = slotOf state other := by
  have knowledge := clear_feature_knowledge state idx other
  simp only [slotOf, knowledge.1, knowledge.2, clear_feature_other state idx other different]

theorem slotOf_second_other (state : NumericState cfg dimension) (idx other : FeatIdx dimension)
    (different : idx ≠ other) (overshoot : Bool) (denominator total vDelta : Binary32) :
    slotOf (NumericState.secondLoopElement cfg overshoot denominator total state vDelta idx).1
      other = slotOf state other := by
  have frame := second_element_frame state idx other different overshoot denominator total vDelta
  simp only [slotOf, frame.1, frame.2.1, frame.2.2]

theorem first_element_rails (state : NumericState cfg dimension) (idx : FeatIdx dimension)
    (delta vDelta decay : Binary32) :
    (state.firstLoopElement idx delta vDelta decay).1.rails = state.rails := rfl

theorem clear_rails (state : NumericState cfg dimension) (idx : FeatIdx dimension) :
    (state.clearFeatureRegisters idx).rails = state.rails := by
  simp only [NumericState.clearFeatureRegisters, NumericState.writeZ, NumericState.writeP,
    NumericState.writeZBar, NumericState.writeDeltaWeight, NumericState.writeZDelta,
    NumericState.writeH, NumericState.writeHOld, NumericState.writeHTemp,
    NumericState.writeLastAlpha]

theorem first_go_slots (Pre Post Out : FeatIdx dimension → Slot → Prop)
    (delta vDelta decay : Binary32) (rails : StepSizeRails cfg)
    (visit : ∀ (current : NumericState cfg dimension) (idx : FeatIdx dimension),
      current.rails = rails → Pre idx (slotOf current idx) →
      ((current.firstLoopElement idx delta vDelta decay).2 = true →
        Out idx (slotOf ((current.firstLoopElement idx delta vDelta decay).1.clearFeatureRegisters
          idx) idx)) ∧
      ((current.firstLoopElement idx delta vDelta decay).2 = false →
        Post idx (slotOf (current.firstLoopElement idx delta vDelta decay).1 idx)))
    (state : NumericState cfg dimension) (work : Array (FeatIdx dimension)) (pos : Nat)
    (sameRails : state.rails = rails) (unique : work.toList.Nodup)
    (done : ∀ (i : Nat) (inside : i < work.size), i < pos → Post work[i] (slotOf state work[i]))
    (todo : ∀ (i : Nat) (inside : i < work.size), pos ≤ i → Pre work[i] (slotOf state work[i]))
    (outside : ∀ idx, idx ∉ work → Out idx (slotOf state idx)) :
    let final := NumericState.learnFirstLoopGo cfg delta vDelta decay state work pos
    final.rails = rails ∧ final.transient.eligible.toList.Nodup ∧
      (∀ idx ∈ final.transient.eligible, Post idx (slotOf final idx)) ∧
      (∀ idx, idx ∉ final.transient.eligible → Out idx (slotOf final idx)) := by
  induction state, work, pos using
      NumericState.learnFirstLoopGo_induct cfg delta vDelta decay with
  | case1 state work pos valid idx next equation ih =>
    dsimp only [idx] at equation ih
    have here := visit state (work[pos]'valid) sameRails (todo pos valid le_rfl)
    rw [equation] at here
    have pruned := here.1 rfl
    have distinct : ∀ (i : Nat) (inside : i < work.size),
        i ≠ pos → work[pos]'valid ≠ work[i]'inside := by
      intro i inside different same
      exact different ((array_nodup_iff work).mp unique pos i valid inside same).symm
    have keep : ∀ other, work[pos]'valid ≠ other →
        slotOf (next.clearFeatureRegisters (work[pos]'valid)) other = slotOf state other := by
      intro other different
      rw [slotOf_clear_other next _ _ different]
      have first := slotOf_first_other state (work[pos]'valid) other different delta vDelta decay
      rw [equation] at first
      exact first
    have nextRails : next.rails = state.rails := by
      have read := congrArg (fun result : NumericState cfg dimension × Bool => result.1.rails)
        equation
      exact read.symm.trans (first_element_rails state (work[pos]'valid) delta vDelta decay)
    have result := ih (by rw [← sameRails, ← nextRails]; exact clear_rails next (work[pos]'valid))
      (swap_remove_nodup work pos valid unique)
      (by
        intro i inside before
        have original : i < work.size := Nat.lt_trans before valid
        have untouched : (swapRemove work pos valid)[i]'inside = work[i]'original := by
          rw [swap_remove_get, ite_eq_right (Nat.ne_of_gt before)]
        rw [untouched, keep _ (distinct i original (Nat.ne_of_lt before))]
        exact done i original before)
      (by
        intro i inside after
        have bound : i < work.size - 1 := by rw [swap_remove_size] at inside; exact inside
        rw [swap_remove_get]
        split
        · rename_i atPos
          have last : work.size - 1 < work.size :=
            Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) valid) Nat.one_pos
          have posLtLast : pos < work.size - 1 := atPos ▸ bound
          rw [keep _ (distinct _ last (Nat.ne_of_gt posLtLast))]
          exact todo _ last (Nat.le_of_lt posLtLast)
        · rename_i different
          have original : i < work.size := Nat.lt_of_lt_of_le bound (Nat.sub_le _ _)
          rw [keep _ (distinct i original (Ne.symm different))]
          exact todo i original after)
      (by
        intro other absent
        by_cases same : work[pos]'valid = other
        · subst other
          exact pruned
        · rw [keep other same]
          apply outside other
          intro member
          exact absent (swap_remove_preserves_other work pos valid other (Ne.symm same) member))
    rw [NumericState.learnFirstLoopGo_def, dite_eq_left valid]
    simpa only [equation, ite_true] using result
  | case2 state work pos valid idx next prune equation noPrune ih =>
    dsimp only [idx] at equation ih
    have here := visit state (work[pos]'valid) sameRails (todo pos valid le_rfl)
    rw [equation] at here
    have kept := here.2 (Bool.eq_false_iff.mpr noPrune)
    have distinct : ∀ (i : Nat) (inside : i < work.size),
        i ≠ pos → work[pos]'valid ≠ work[i]'inside := by
      intro i inside different same
      exact different ((array_nodup_iff work).mp unique pos i valid inside same).symm
    have keep : ∀ other, work[pos]'valid ≠ other → slotOf next other = slotOf state other := by
      intro other different
      have first := slotOf_first_other state (work[pos]'valid) other different delta vDelta decay
      rw [equation] at first
      exact first
    have nextRails : next.rails = state.rails := by
      have read := congrArg (fun result : NumericState cfg dimension × Bool => result.1.rails)
        equation
      exact read.symm.trans (first_element_rails state (work[pos]'valid) delta vDelta decay)
    have result := ih (by rw [← sameRails, ← nextRails]) unique
      (by
        intro i inside before
        by_cases atPos : i = pos
        · subst i
          exact kept
        · rw [keep _ (distinct i inside atPos)]
          exact done i inside (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ before) atPos))
      (by
        intro i inside after
        have gtPos : pos < i := Nat.lt_of_succ_le after
        rw [keep _ (distinct i inside (Nat.ne_of_gt gtPos))]
        exact todo i inside (Nat.le_of_lt gtPos))
      (by
        intro other absent
        have different : work[pos]'valid ≠ other := by
          intro same
          exact absent (same ▸ Array.getElem_mem valid)
        rw [keep other different]
        exact outside other absent)
    rw [NumericState.learnFirstLoopGo_def, dite_eq_left valid]
    simpa only [equation, ite_eq_right noPrune] using result
  | case3 state work pos finished =>
    rw [NumericState.learnFirstLoopGo_def, dite_eq_right finished]
    refine ⟨sameRails, unique, ?_, ?_⟩
    · intro other member
      obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
      exact done i inside (Nat.lt_of_lt_of_le inside (Nat.le_of_not_lt finished))
    · intro other absent
      exact outside other absent

theorem first_loop_slots (Pre Post Out : FeatIdx dimension → Slot → Prop)
    (delta vDelta decay : Binary32) (rails : StepSizeRails cfg)
    (visit : ∀ (current : NumericState cfg dimension) (idx : FeatIdx dimension),
      current.rails = rails → Pre idx (slotOf current idx) →
      ((current.firstLoopElement idx delta vDelta decay).2 = true →
        Out idx (slotOf ((current.firstLoopElement idx delta vDelta decay).1.clearFeatureRegisters
          idx) idx)) ∧
      ((current.firstLoopElement idx delta vDelta decay).2 = false →
        Post idx (slotOf (current.firstLoopElement idx delta vDelta decay).1 idx)))
    (state : NumericState cfg dimension) (sameRails : state.rails = rails)
    (unique : state.transient.eligible.toList.Nodup)
    (eligible : ∀ idx ∈ state.transient.eligible, Pre idx (slotOf state idx))
    (outside : ∀ idx, idx ∉ state.transient.eligible → Out idx (slotOf state idx)) :
    let final := state.learnFirstLoop cfg delta vDelta decay
    final.rails = rails ∧ final.transient.eligible.toList.Nodup ∧
      (∀ idx ∈ final.transient.eligible, Post idx (slotOf final idx)) ∧
      (∀ idx, idx ∉ final.transient.eligible → Out idx (slotOf final idx)) := by
  rw [NumericState.learnFirstLoop_def]
  exact first_go_slots Pre Post Out delta vDelta decay rails visit _ _ 0 sameRails unique
    (fun _ _ before => absurd before (Nat.not_lt_zero _))
    (fun i inside _ => eligible _ (Array.getElem_mem inside))
    outside

theorem second_element_rails (state : NumericState cfg dimension) (idx : FeatIdx dimension)
    (overshoot : Bool) (denominator total vDelta : Binary32) :
    (NumericState.secondLoopElement cfg overshoot denominator total state vDelta idx).1.rails =
      state.rails := by
  cases overshoot <;> rfl

theorem second_fold_slots (Pre Post : FeatIdx dimension → Slot → Prop) (Acc : Binary32 → Prop)
    (overshoot : Bool) (denominator total : Binary32) (rails : StepSizeRails cfg)
    (visit : ∀ (current : NumericState cfg dimension) (vd : Binary32) (idx : FeatIdx dimension),
      current.rails = rails → Acc vd → Pre idx (slotOf current idx) →
      Post idx (slotOf (NumericState.secondLoopElement cfg overshoot denominator total current vd
        idx).1 idx) ∧
      Acc (NumericState.secondLoopElement cfg overshoot denominator total current vd idx).2) :
    ∀ (indices : List (FeatIdx dimension)) (state : NumericState cfg dimension) (vd : Binary32),
      indices.Nodup → state.rails = rails → Acc vd → (∀ idx ∈ indices, Pre idx (slotOf state idx)) →
      let final := indices.foldl (fun (current, vd) idx =>
        NumericState.secondLoopElement cfg overshoot denominator total current vd idx) (state, vd)
      final.1.rails = rails ∧ Acc final.2 ∧ (∀ idx ∈ indices, Post idx (slotOf final.1 idx)) ∧
        (∀ idx, idx ∉ indices → slotOf final.1 idx = slotOf state idx) := by
  intro indices
  induction indices with
  | nil =>
    intro state vd _ sameRails acc _
    exact ⟨sameRails, acc, fun _ member => absurd member List.not_mem_nil, fun _ _ => rfl⟩
  | cons head rest ih =>
    intro state vd unique sameRails acc todo
    have fresh := (List.nodup_cons.mp unique).1
    have restUnique := (List.nodup_cons.mp unique).2
    have here := visit state vd head sameRails acc (todo head (List.mem_cons_self ..))
    let next := NumericState.secondLoopElement cfg overshoot denominator total state vd head
    have keep : ∀ other, head ≠ other → slotOf next.1 other = slotOf state other :=
      fun other different =>
        slotOf_second_other state head other different overshoot denominator total vd
    have result := ih next.1 next.2 restUnique
      ((second_element_rails state head overshoot denominator total vd).trans sameRails) here.2
      (fun idx member => by
        have different : head ≠ idx := fun same => fresh (same ▸ member)
        rw [keep idx different]
        exact todo idx (List.mem_cons_of_mem _ member))
    rw [List.foldl_cons]
    refine ⟨result.1, result.2.1, ?_, ?_⟩
    · intro idx member
      rcases List.mem_cons.mp member with same | later
      · subst idx
        rw [result.2.2.2 head fresh]
        exact here.1
      · exact result.2.2.1 idx later
    · intro idx absent
      have different : head ≠ idx := fun same => absent (same ▸ List.mem_cons_self ..)
      rw [result.2.2.2 idx (fun member => absent (List.mem_cons_of_mem _ member))]
      exact keep idx different

theorem second_loop_slots (Pre Post : FeatIdx dimension → Slot → Prop) (Acc : Binary32 → Prop)
    (rails : StepSizeRails cfg) (state : NumericState cfg dimension)
    (features : ActiveSet dimension) (vd : Binary32)
    (visit : ∀ (current : NumericState cfg dimension) (vd : Binary32) (idx : FeatIdx dimension),
      current.rails = rails → Acc vd → Pre idx (slotOf current idx) →
      let rate := Binary32.sumFrom .zero
        (features.indices.map fun idx => (state.beta.get idx).alpha)
      let overshoot := cfg.eta.less rate
      let e := if overshoot then rate else cfg.eta
      let t := Binary32.sumFrom .zero
        (features.indices.map fun idx => (state.transient.z.get idx).value)
      Post idx (slotOf (NumericState.secondLoopElement cfg overshoot e t current vd idx).1 idx) ∧
      Acc (NumericState.secondLoopElement cfg overshoot e t current vd idx).2)
    (sameRails : state.rails = rails) (acc : Acc vd)
    (todo : ∀ idx ∈ features.indices, Pre idx (slotOf state idx)) :
    let final := state.learnSecondLoop cfg features vd
    final.1.rails = rails ∧ Acc final.2 ∧
      (∀ idx ∈ features.indices, Post idx (slotOf final.1 idx)) ∧
      (∀ idx, idx ∉ features.indices → slotOf final.1 idx = slotOf state idx) := by
  rw [NumericState.learnSecondLoop_eq_sumFrom]
  exact second_fold_slots Pre Post Acc _ _ _ rails visit features.indices state vd features.nodup
    sameRails acc todo

end Slots

section Rows

open AcornVerif.CurrentLearner AcornVerif.CurrentPreReward AcornVerif.CurrentFeatureConsumers
open SwiftTd (ActiveSet)

variable {cfg : Acorn.Config} {dimension : Dimension} {actions : Nat}

theorem credit_state (learner : Managed cfg dimension) (delta vd decay : Binary32)
    (restart : Bool) :
    (learner.credit delta vd decay restart).val.state =
      if restart then (learner.state.learnFirstLoop cfg delta vd decay).clearTransient
      else learner.state.learnFirstLoop cfg delta vd decay := by
  rw [Managed.credit_def]
  cases restart <;>
    simp only [↓reduceIte, Bool.false_eq_true, Managed.apply_state, SwiftTd.Entry.apply_def]

theorem creditStep_row (controller : Controller cfg dimension actions)
    (features : ActiveSet dimension) (action : Action actions) (lag delta decay : Binary32)
    (row : Fin actions) :
    ((controller.creditStep features action lag delta decay).learners.get row).state =
      if action = row then
        (((controller.learners.get row).credit delta controller.vDelta decay
          controller.restartPending).val.state.learnSecondLoop cfg features .zero).1
      else ((controller.learners.get row).credit delta controller.vDelta decay
          controller.restartPending).val.state := by
  rw [Controller.creditStep_eq]
  dsimp only
  rw [get_set_vec]
  split
  · rename_i same
    subst same
    rw [get_map_vec]
  · rw [get_map_vec, get_map_vec]

theorem creditStep_lags (controller : Controller cfg dimension actions)
    (features : ActiveSet dimension) (action : Action actions) (lag delta decay : Binary32) :
    (controller.creditStep features action lag delta decay).vOld = lag ∧
      (controller.creditStep features action lag delta decay).vDelta =
        (((controller.learners.get action).credit delta controller.vDelta decay
          controller.restartPending).val.state.learnSecondLoop cfg features .zero).2 ∧
      (controller.creditStep features action lag delta decay).restartPending = false := by
  rw [Controller.creditStep_eq]
  dsimp only
  rw [get_map_vec]
  exact ⟨rfl, rfl, rfl⟩

theorem step_eq (controller : Controller cfg dimension actions) (features : ActiveSet dimension)
    (action : Action actions) (reward : Binary32) :
    (controller.step features action reward).1 =
      controller.creditStep features action ((controller.predictAll features).get action)
        ((reward.add (cfg.rule.gamma.mul ((controller.predictAll features).get action))).sub
          controller.vOld) (cfg.rule.gamma.mul cfg.lambda) := by
  simp only [Controller.step_def, Controller.valuesStep_def, Controller.traceDecay_def]

theorem retire_row (controller : Controller cfg dimension actions) (feature : FeatIdx dimension)
    (row : Fin actions) :
    ((controller.retire feature).learners.get row).state =
        ((controller.learners.get row).state).retireIndex feature ∧
      (controller.retire feature).vOld = controller.vOld ∧
      (controller.retire feature).vDelta = controller.vDelta ∧
      (controller.retire feature).restartPending = controller.restartPending := by
  rw [Controller.retire_def]
  dsimp only
  rw [get_map_vec, Managed.retire_def, Managed.apply_state, SwiftTd.Entry.apply_def]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem row_unique (controller : Controller cfg dimension actions) (row : Fin actions) :
    (controller.learners.get row).state.transient.eligible.toList.Nodup :=
  (managed_schedule (controller.learners.get row)).2.1

theorem row_supported (controller : Controller cfg dimension actions) (row : Fin actions) :
    Supported (controller.learners.get row).state
      (controller.learners.get row).state.transient.eligible :=
  (managed_schedule (controller.learners.get row)).1.1

def Dormant (controller : Controller cfg dimension actions) (row : Fin actions)
    (slot : FeatIdx dimension) : Prop :=
  slot ∉ (controller.learners.get row).state.transient.eligible ∧
    ((controller.learners.get row).state.weights.get slot).value.isZero = true

theorem first_loop_dormant (state : NumericState cfg dimension) (delta vDelta decay : Binary32)
    (slot : FeatIdx dimension) (unique : state.transient.eligible.toList.Nodup)
    (absent : slot ∉ state.transient.eligible)
    (weight : (state.weights.get slot).value.isZero = true) :
    slot ∉ (state.learnFirstLoop cfg delta vDelta decay).transient.eligible ∧
      ((state.learnFirstLoop cfg delta vDelta decay).weights.get slot).value.isZero = true := by
  have result := first_loop_slots (fun idx _ => idx ≠ slot) (fun idx _ => idx ≠ slot)
    (fun idx words => idx = slot → words.weight.isZero = true) delta vDelta decay state.rails
    (fun _ idx _ different => ⟨fun _ same => absurd same different, fun _ => different⟩)
    state rfl unique (fun idx member same => absent (same ▸ member))
    (fun idx _ same => by subst same; exact weight)
  have outside : slot ∉ (state.learnFirstLoop cfg delta vDelta decay).transient.eligible :=
    fun member => result.2.2.1 slot member rfl
  exact ⟨outside, result.2.2.2 slot outside rfl⟩

theorem second_loop_dormant (state : NumericState cfg dimension) (features : ActiveSet dimension)
    (vd : Binary32) (slot : FeatIdx dimension) (unlaid : slot ∉ features.indices)
    (absent : slot ∉ state.transient.eligible) :
    slot ∉ (state.learnSecondLoop cfg features vd).1.transient.eligible ∧
      ((state.learnSecondLoop cfg features vd).1.weights.get slot).value =
        (state.weights.get slot).value := by
  have frame := second_loop_slots (fun _ _ => True) (fun _ _ => True) (fun _ => True) state.rails
    state features vd (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) rfl trivial (fun _ _ => trivial)
  refine ⟨?_, congrArg Slot.weight (frame.2.2.2 slot unlaid)⟩
  intro member
  have listed := Array.mem_toList_iff.mpr member
  rw [second_loop_eligible] at listed
  rcases List.mem_append.mp listed with old | fresh
  · exact absent (Array.mem_toList_iff.mp old)
  · exact unlaid (List.mem_filter.mp fresh).1

theorem creditStep_dormant (controller : Controller cfg dimension actions)
    (features : ActiveSet dimension) (action : Action actions) (lag delta decay : Binary32)
    (row : Fin actions) (slot : FeatIdx dimension) (dormant : Dormant controller row slot)
    (unlaid : ¬(action = row ∧ slot ∈ features.indices)) :
    Dormant (controller.creditStep features action lag delta decay) row slot := by
  unfold Dormant
  rw [creditStep_row]
  have first := first_loop_dormant (controller.learners.get row).state delta controller.vDelta
    decay slot (row_unique controller row) dormant.1 dormant.2
  have credited : slot ∉ ((controller.learners.get row).credit delta controller.vDelta decay
        controller.restartPending).val.state.transient.eligible ∧
      (((controller.learners.get row).credit delta controller.vDelta decay
        controller.restartPending).val.state.weights.get slot).value.isZero = true := by
    rw [credit_state]
    split
    · refine ⟨?_, by rw [NumericState.clearTransient_def]; exact first.2⟩
      rw [NumericState.clearTransient_def, TransientState.zero_def]
      exact Array.not_mem_empty _
    · exact first
  split
  · rename_i taken
    have unlisted : slot ∉ features.indices := fun member => unlaid ⟨taken, member⟩
    have second := second_loop_dormant _ features .zero slot unlisted credited.1
    exact ⟨second.1, second.2 ▸ credited.2⟩
  · exact credited

theorem retire_weight_other (state : NumericState cfg dimension) (feature slot : FeatIdx dimension)
    (different : feature ≠ slot) :
    ((state.retireIndex feature).weights.get slot).value = (state.weights.get slot).value := by
  have distinct : feature.val ≠ slot.val := fun equal => different (Fin.ext equal)
  rw [NumericState.retireIndex_def]
  dsimp only
  split <;> (
    simp only [NumericState.writeBetaValue, NumericState.writeWeight, vector_get,
      Vector.getElem_set_ne _ _ distinct]
    rw [← vector_get, ← vector_get, (clear_feature_knowledge _ feature slot).1])
  rfl

theorem retire_dormant (controller : Controller cfg dimension actions) (feature : FeatIdx dimension)
    (row : Fin actions) (slot : FeatIdx dimension) (dormant : Dormant controller row slot) :
    Dormant (controller.retire feature) row slot := by
  unfold Dormant
  rw [(retire_row controller feature row).1, NumericState.retireIndex_def]
  dsimp only
  constructor
  · intro member
    apply dormant.1
    split at member
    · exact swap_remove_subset _ _ _ _ member
    · exact member
  · by_cases same : feature = slot
    · subst same
      simp only [NumericState.writeBetaValue, NumericState.writeWeight, vector_get,
        Vector.getElem_set_self]
      exact Inert32.project Inert32.zero cfg.rule
    · have kept := retire_weight_other (controller.learners.get row).state feature slot same
      rw [NumericState.retireIndex_def] at kept
      exact kept ▸ dormant.2

end Rows

section Constants

open AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.CurrentBackupBounds

def stepWord : Binary32 := ⟨0x3851b71c⟩

def logStepWord : Binary32 := ⟨0xc11e74af⟩

def pruneWord : Binary32 := ⟨0x30097062⟩

theorem prune_nonneg : 0 ≤ numerical32 pruneWord := by
  rw [← zero_value]
  exact num_le (by decide) (by decide) (by decide)

def traceBound : Criterion → Binary32
  | .discounted => ⟨0x39f07fbe⟩
  | .differential => ⟨0x3a03126b⟩

def decayOf (criterion : Criterion) : Binary32 :=
  (criterion.config .control).rule.gamma.mul (criterion.config .control).lambda

def chain (criterion : Criterion) : Nat → Binary32
  | 0 => traceBound criterion
  | j + 1 => (chain criterion j).mul (decayOf criterion)

theorem rails_initial_value (criterion : Criterion) :
    (StepSizeRails.ofConfig (criterion.config .control)).initial.value = logStepWord := by
  have hval := (StepSizeRails.ofConfig (criterion.config .control)).initial_value
  have hlo := (StepSizeRails.ofConfig (criterion.config .control)).lowerIdentity
  have hhi := (StepSizeRails.ofConfig (criterion.config .control)).upperIdentity
  have hInit : (criterion.config .control).alphaInitial =
      (Criterion.discounted.config .control).alphaInitial := by cases criterion <;> rfl
  have hMin : (criterion.config .control).etaMin =
      (Criterion.discounted.config .control).etaMin := by cases criterion <;> rfl
  have hMax : (criterion.config .control).eta =
      (Criterion.discounted.config .control).eta := by cases criterion <;> rfl
  rw [hval]
  unfold Interval32.saturate
  rw [hlo, hhi, hInit, hMin, hMax]
  decide +kernel

theorem logStep_alpha {cfg : Acorn.Config} {rails : StepSizeRails cfg} (beta : LogStepSize rails)
    (value : beta.value = logStepWord) : beta.alpha = stepWord := by
  unfold LogStepSize.alpha
  rw [value]
  decide +kernel

theorem prune_eq (criterion : Criterion) :
    stepWord.mul (criterion.config .control).epsilon = pruneWord := by
  cases criterion <;> decide +kernel

theorem scale_one (criterion : Criterion) :
    ((criterion.config .control).eta.div (criterion.config .control).eta).mul stepWord =
      stepWord := by
  cases criterion <;> decide +kernel

private theorem decay_eq (criterion : Criterion) :
    decayOf criterion = match criterion with
      | .discounted => ⟨0x3f641893⟩
      | .differential => ⟨0x3f666666⟩ := by
  cases criterion <;> decide +kernel

theorem fixed_point (criterion : Criterion) :
    (((traceBound criterion).mul (decayOf criterion)).add stepWord).key ≤
      (traceBound criterion).key := by
  rw [decay_eq]
  cases criterion <;> decide +kernel

theorem prune_below (criterion : Criterion) : pruneWord.key < (traceBound criterion).key := by
  cases criterion <;> decide

theorem decay_words (criterion : Criterion) :
    (decayOf criterion).Finite ∧ 0 ≤ (decayOf criterion).key ∧
      (decayOf criterion).key ≤ Binary32.one.key := by
  rw [decay_eq]
  cases criterion <;> decide

theorem bound_words (criterion : Criterion) :
    (traceBound criterion).Finite ∧ 0 ≤ (traceBound criterion).key ∧
      (traceBound criterion).key ≤ Binary32.one.key := by
  cases criterion <;> decide

private theorem two_zpow_log_le {n : Nat} (hn : n ≠ 0) :
    (2 : ℚ) ^ (Nat.log 2 n : Int) ≤ n := by
  rw [zpow_natCast, ← Nat.cast_ofNat (n := 2), ← Nat.cast_pow]
  exact Nat.cast_le.mpr (Nat.pow_log_le_self 2 hn)

private theorem lt_two_zpow_log_succ (n : Nat) :
    (n : ℚ) < (2 : ℚ) ^ ((Nat.log 2 n : Int) + 1) := by
  rw [show (Nat.log 2 n : Int) + 1 = ((Nat.log 2 n + 1 : Nat) : Int) from rfl,
    zpow_natCast, ← Nat.cast_ofNat (n := 2), ← Nat.cast_pow]
  exact Nat.cast_lt.mpr (Nat.lt_pow_succ_log_self Nat.one_lt_two n)

private theorem rounded_error_relative {source result : ℚ} (h : Rounded source result)
    (hNonneg : 0 ≤ source) :
    |result - source| ≤ source / 8388608 + 1 / 2 ^ 150 := by
  have hInv150 : (0 : ℚ) ≤ 1 / 2 ^ 150 :=
    one_div_nonneg.mpr (pow_nonneg zero_le_two 150)
  rcases eq_or_lt_of_le hNonneg with rfl | hPos
  · rw [rounded_unique h rounded_zero, sub_self, abs_zero, zero_div, zero_add]
    exact hInv150
  · obtain ⟨m, e, rfl, rfl⟩ := h
    have hNumPos : 0 < ((m : ℚ) * 2 ^ e).num := Rat.num_pos.mpr hPos
    let p := ((m : ℚ) * 2 ^ e).num.toNat
    let q := ((m : ℚ) * 2 ^ e).den
    have hpPos : p ≠ 0 := fun hz => not_lt_of_ge (Int.toNat_eq_zero.mp hz) hNumPos
    have hqPos : 0 < q := Rat.den_pos _
    have hqPosQ : (0 : ℚ) < q := Nat.cast_pos.mpr hqPos
    let lp : Int := (Nat.log 2 p : Int)
    let lq : Int := (Nat.log 2 q : Int)
    let L : Int := lp - lq + 1
    have hpLo : (2 : ℚ) ^ lp ≤ p := two_zpow_log_le hpPos
    have hpHi : (p : ℚ) < (2 : ℚ) ^ (lp + 1) := lt_two_zpow_log_succ p
    have hqLo : (2 : ℚ) ^ lq ≤ q := two_zpow_log_le (Nat.ne_of_gt hqPos)
    have hqHi : (q : ℚ) < (2 : ℚ) ^ (lq + 1) := lt_two_zpow_log_succ q
    have hVal : ((m : ℚ) * 2 ^ e) = (p : ℚ) / q := by
      have hn : (((m : ℚ) * 2 ^ e).num : ℚ) = (p : ℚ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.le_of_lt hNumPos)]
      rw [← hn, Rat.num_div_den]
    have hBound : |(m : ℚ) * 2 ^ e| < (2 : ℚ) ^ L := by
      rw [abs_of_pos hPos, hVal, div_lt_iff₀ hqPosQ]
      have hexp : L + lq = lp + 1 := by
        dsimp only [L]; rw [Int.add_right_comm, Int.sub_add_cancel]
      have h1 : (2 : ℚ) ^ (lp + 1) = (2 : ℚ) ^ L * (2 : ℚ) ^ lq := by
        rw [← zpow_add₀ two_ne_zero, hexp]
      exact lt_of_lt_of_le (h1 ▸ hpHi) (mul_le_mul_of_nonneg_left hqLo (zpow_nonneg zero_le_two _))
    have hLo : (2 : ℚ) ^ (L - 2) < (m : ℚ) * 2 ^ e := by
      rw [hVal, lt_div_iff₀ hqPosQ]
      have hexp : (L - 2) + (lq + 1) = lp := by
        dsimp only [L]
        rw [Int.add_sub_assoc, show (1 : Int) - 2 = -1 from rfl, Int.add_assoc,
          Int.add_left_comm (-1 : Int) lq 1, show (-1 : Int) + 1 = 0 from rfl,
          Int.add_zero, Int.sub_add_cancel]
      have h1 : (2 : ℚ) ^ (L - 2) * (2 : ℚ) ^ (lq + 1) = (2 : ℚ) ^ lp := by
        rw [← zpow_add₀ two_ne_zero, hexp]
      exact lt_of_lt_of_le (h1 ▸ mul_lt_mul_of_pos_left hqHi (zpow_pos zero_lt_two _)) hpLo
    have hErr := (AcornVerif.CurrentPrediction.model_signed_round_value_strict
      Float.Model.Format.binary32 m e .positive L hBound).2
    refine hErr.trans ?_
    change (2 : ℚ) ^ (max (L - 24) (-149)) / 2 ≤ _
    rcases le_total (-149 : Int) (L - 24) with hNorm | hSub
    · rw [max_eq_left hNorm]
      have hDiv : (2 : ℚ) ^ (L - 24) / 2 = (2 : ℚ) ^ (L - 2) / 8388608 := by
        rw [q_consts.2.2.2.2.2.2.2.1, div_eq_mul_inv, div_eq_mul_inv, ← zpow_neg_one, ← zpow_neg,
          ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]
        congr 1
        rw [Int.sub_eq_add_neg (a := L), Int.sub_eq_add_neg (a := L),
          Int.add_assoc L, Int.add_assoc L]; rfl
      rw [hDiv]
      have hLt : (2 : ℚ) ^ (L - 2) / 8388608 < (m : ℚ) * 2 ^ e / 8388608 :=
        div_lt_div_of_pos_right hLo q_consts.2.2.2.2.2.2.2.2.1
      exact le_add_of_le_of_nonneg hLt.le hInv150
    · rw [max_eq_right hSub]
      have h150 : (2 : ℚ) ^ (-149 : Int) / 2 = 1 / 2 ^ 150 := by
        rw [div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ two_ne_zero,
          show (-149 : Int) + -1 = -(150 : Nat) from rfl, zpow_neg, zpow_natCast, one_div]
      rw [h150]
      exact le_add_of_nonneg_left (div_nonneg hNonneg q_consts.2.2.2.2.2.2.2.2.2.1)

private theorem geo_step {r c : ℚ} (hr1 : r < 1) : r * (c / (1 - r)) + c = c / (1 - r) := by
  have hne : (1 : ℚ) - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  refine (eq_div_iff hne).mpr ?_
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hne, mul_sub, mul_one, mul_comm r c, add_sub_cancel]

private theorem mul_chain_facts {d : Binary32} {f : Nat → Binary32}
    (hf0 : Small (f 0)) (h0 : 0 ≤ numerical32 (f 0))
    (hd : Small d) (hd0 : 0 ≤ numerical32 d) (hd1 : numerical32 d ≤ 1)
    (hStep : ∀ j, f (j + 1) = (f j).mul d) (n : Nat) :
    Small (f n) ∧ 0 ≤ numerical32 (f n) := by
  induction n with
  | zero => exact ⟨hf0, h0⟩
  | succ n ih =>
    rw [hStep n]
    have prod := mul_small ih.1 hd
    have lo := mul_nonneg' ih.1 hd ih.2 hd0
    have hi := mul_le_self ih.1 hd ih.2 hd1
    exact ⟨small_between prod.1 small_zero ih.1 (by rw [zero_value]; exact lo) hi, lo⟩

private theorem mul_chain_upper {d : Binary32} {f : Nat → Binary32} {r : ℚ}
    (hf0 : Small (f 0)) (h0 : 0 ≤ numerical32 (f 0))
    (hd : Small d) (hd0 : 0 ≤ numerical32 d) (hd1 : numerical32 d ≤ 1)
    (hStep : ∀ j, f (j + 1) = (f j).mul d)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hr : numerical32 d * (1 + 1 / 8388608) ≤ r) (n : Nat) :
    numerical32 (f n) ≤ r ^ n * numerical32 (f 0) + (1 / 2 ^ 150) / (1 - r) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact le_add_of_nonneg_right
      (div_nonneg (one_div_nonneg.mpr (pow_nonneg zero_le_two 150)) (sub_pos.mpr hr1).le)
  | succ n ih =>
    have fn := mul_chain_facts hf0 h0 hd hd0 hd1 hStep n
    rw [hStep n]
    have hErr := (abs_le.mp (rounded_error_relative (mul_small fn.1 hd).2
      (mul_nonneg fn.2 hd0))).2
    have hOne : numerical32 ((f n).mul d) ≤ r * numerical32 (f n) + 1 / 2 ^ 150 := by
      have hMul : numerical32 (f n) * (numerical32 d * (1 + 1 / 8388608)) ≤
          r * numerical32 (f n) := by
        rw [mul_comm r]
        exact mul_le_mul_of_nonneg_left hr fn.2
      have hEq : numerical32 (f n) * numerical32 d + numerical32 (f n) * numerical32 d / 8388608 =
          numerical32 (f n) * (numerical32 d * (1 + 1 / 8388608)) := by
        rw [mul_add, mul_one, mul_add, ← mul_assoc, mul_one_div]
      have hSub := sub_le_iff_le_add'.mp hErr
      rw [← add_assoc, hEq] at hSub
      exact hSub.trans (add_le_add hMul le_rfl)
    have hScale := add_le_add (mul_le_mul_of_nonneg_left ih hr0) (le_refl (1 / (2 : ℚ) ^ 150))
    have hRearr : r * (r ^ n * numerical32 (f 0) + (1 / (2 : ℚ) ^ 150) / (1 - r)) + 1 / 2 ^ 150 =
        r ^ (n + 1) * numerical32 (f 0) + (1 / 2 ^ 150) / (1 - r) := by
      rw [mul_add, ← mul_assoc, ← pow_succ', add_assoc, geo_step hr1]
    exact hOne.trans (hScale.trans hRearr.le)

private theorem mul_chain_lower {d : Binary32} {f : Nat → Binary32} {r : ℚ}
    (hf0 : Small (f 0)) (h0 : 0 ≤ numerical32 (f 0))
    (hd : Small d) (hd0 : 0 ≤ numerical32 d) (hd1 : numerical32 d ≤ 1)
    (hStep : ∀ j, f (j + 1) = (f j).mul d)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hr : r ≤ numerical32 d * (1 - 1 / 8388608)) (n : Nat) :
    r ^ n * numerical32 (f 0) - (1 / 2 ^ 150) / (1 - r) ≤ numerical32 (f n) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact sub_le_self _
      (div_nonneg (one_div_nonneg.mpr (pow_nonneg zero_le_two 150)) (sub_pos.mpr hr1).le)
  | succ n ih =>
    have fn := mul_chain_facts hf0 h0 hd hd0 hd1 hStep n
    rw [hStep n]
    have hErr := (abs_le.mp (rounded_error_relative (mul_small fn.1 hd).2
      (mul_nonneg fn.2 hd0))).1
    have hOne : r * numerical32 (f n) - 1 / 2 ^ 150 ≤ numerical32 ((f n).mul d) := by
      have hMul : r * numerical32 (f n) ≤
          numerical32 (f n) * (numerical32 d * (1 - 1 / 8388608)) := by
        rw [mul_comm r]
        exact mul_le_mul_of_nonneg_left hr fn.2
      have hEq : numerical32 (f n) * numerical32 d - numerical32 (f n) * numerical32 d / 8388608 =
          numerical32 (f n) * (numerical32 d * (1 - 1 / 8388608)) := by
        rw [mul_sub, mul_one, mul_sub, ← mul_assoc, mul_one_div]
      have hSub : numerical32 (f n) * numerical32 d -
          (numerical32 (f n) * numerical32 d / 8388608 + 1 / 2 ^ 150) ≤
          numerical32 ((f n).mul d) := by
        rw [sub_eq_neg_add]
        exact le_sub_iff_add_le.mp hErr
      rw [sub_add_eq_sub_sub, hEq] at hSub
      exact (sub_le_sub hMul le_rfl).trans hSub
    have hScale := sub_le_sub (mul_le_mul_of_nonneg_left ih hr0) (le_refl (1 / (2 : ℚ) ^ 150))
    have hRearr : r ^ (n + 1) * numerical32 (f 0) - (1 / (2 : ℚ) ^ 150) / (1 - r) =
        r * (r ^ n * numerical32 (f 0) - (1 / 2 ^ 150) / (1 - r)) - 1 / 2 ^ 150 := by
      conv_lhs => rw [← geo_step hr1]
      rw [sub_add_eq_sub_sub, pow_succ', mul_assoc, ← mul_sub]
    exact (hRearr.le.trans hScale).trans hOne

private theorem decay_exact_value (criterion : Criterion) :
    numerical32 (decayOf criterion) = match criterion with
      | .discounted => 14948499 * (2 : ℚ) ^ (-24 : Int)
      | .differential => 15099494 * (2 : ℚ) ^ (-24 : Int) := by
  rw [decay_eq]
  cases criterion
  · change (1 : ℚ) * 14948499 * (2 : ℚ) ^ (-24 : Int) = _; rw [one_mul]
  · change (1 : ℚ) * 15099494 * (2 : ℚ) ^ (-24 : Int) = _; rw [one_mul]

private theorem inv_pow150_le : (1 : ℚ) / 2 ^ 150 ≤ 1 / 2 ^ 64 :=
  one_div_le_one_div_of_le (pow_pos zero_lt_two 64) (pow_le_pow_right₀ one_le_two (by decide))

private theorem prune_exact_value :
    numerical32 pruneWord = 9007202 * (2 : ℚ) ^ (-54 : Int) := by
  change (1 : ℚ) * 9007202 * (2 : ℚ) ^ (-54 : Int) = _; rw [one_mul]

theorem reach_pruned (criterion : Criterion) :
    (chain criterion (creditReach criterion)).key ≤ pruneWord.key := by
  have hdSmall : Small (decayOf criterion) := by
    refine small_of_key (decay_words criterion).1 ?_ ?_ <;>
      (rw [decay_eq]; cases criterion <;> decide)
  have hd0 : 0 ≤ numerical32 (decayOf criterion) := by
    rw [← zero_value]
    exact num_le (by decide) (decay_words criterion).1 (decay_words criterion).2.1
  have hd1 : numerical32 (decayOf criterion) ≤ 1 := by
    have h1 : numerical32 Binary32.one = 1 := by
      change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num
    rw [← h1]; exact num_le (decay_words criterion).1 (by decide) (decay_words criterion).2.2
  have hbSmall : Small (traceBound criterion) :=
    small_of_key (bound_words criterion).1 (by cases criterion <;> decide)
      (by cases criterion <;> decide)
  have hb0 : 0 ≤ numerical32 (traceBound criterion) := by
    rw [← zero_value]
    exact num_le (by decide) (bound_words criterion).1 (bound_words criterion).2.1
  have hFin : (chain criterion (creditReach criterion)).Finite :=
    (mul_chain_facts (f := chain criterion) hbSmall hb0 hdSmall hd0 hd1
      (fun _ => rfl) (creditReach criterion)).1.1
  refine key_le hFin (by decide) ?_
  cases criterion
  · dsimp only [creditReach]
    have hC : (0 : ℚ) ≤ 89101 / 100000 ∧ (89101 / 100000 : ℚ) < 1 ∧
        14948499 * (2 : ℚ) ^ (-24 : Int) * (1 + 1 / 8388608) ≤ 89101 / 100000 ∧
        (89101 / 100000 : ℚ) ^ 10 ≤ 3154 / 10000 ∧
        (0 : ℚ) ≤ 1 - 89101 / 100000 ∧
        (3154 / 10000 : ℚ) ^ 11 * (89101 / 100000) ^ 9 * (15761342 * (2 : ℚ) ^ (-35 : Int)) +
          (1 / (2 : ℚ) ^ 64) / (1 - 89101 / 100000) ≤ 9007202 * (2 : ℚ) ^ (-54 : Int) := by
      norm_num
    have hUp := mul_chain_upper (f := chain .discounted) (r := 89101 / 100000)
      hbSmall hb0 hdSmall hd0 hd1 (fun _ => rfl) hC.1 hC.2.1
      (by rw [decay_exact_value]; exact hC.2.2.1) 119
    refine le_trans hUp ?_
    have hPow : (89101 / 100000 : ℚ) ^ 119 ≤ (3154 / 10000 : ℚ) ^ 11 * (89101 / 100000) ^ 9 := by
      rw [show (119 : Nat) = 10 * 11 + 9 from rfl, pow_add, pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hC.1 10) hC.2.2.2.1 11)
        (pow_nonneg hC.1 9)
    have hStart : numerical32 (chain .discounted 0) = 15761342 * (2 : ℚ) ^ (-35 : Int) := by
      change (1 : ℚ) * 15761342 * (2 : ℚ) ^ (-35 : Int) = _; rw [one_mul]
    have hStep := mul_le_mul_of_nonneg_right hPow
      (show 0 ≤ numerical32 (chain .discounted 0) from hb0)
    rw [hStart] at hStep ⊢
    rw [prune_exact_value]
    have hSmallErr : (1 / (2 : ℚ) ^ 150) / (1 - 89101 / 100000) ≤
        (1 / (2 : ℚ) ^ 64) / (1 - 89101 / 100000) :=
      div_le_div_of_nonneg_right inv_pow150_le hC.2.2.2.2.1
    exact le_trans (add_le_add hStep hSmallErr) hC.2.2.2.2.2
  · dsimp only [creditReach]
    have hC : (0 : ℚ) ≤ 4501 / 5000 ∧ (4501 / 5000 : ℚ) < 1 ∧
        15099494 * (2 : ℚ) ^ (-24 : Int) * (1 + 1 / 8388608) ≤ 4501 / 5000 ∧
        (4501 / 5000 : ℚ) ^ 12 ≤ 284 / 1000 ∧
        (0 : ℚ) ≤ 1 - 4501 / 5000 ∧
        (284 / 1000 : ℚ) ^ 11 * (8589931 * (2 : ℚ) ^ (-34 : Int)) +
          (1 / (2 : ℚ) ^ 64) / (1 - 4501 / 5000) ≤ 9007202 * (2 : ℚ) ^ (-54 : Int) := by
      norm_num
    have hUp := mul_chain_upper (f := chain .differential) (r := 4501 / 5000)
      hbSmall hb0 hdSmall hd0 hd1 (fun _ => rfl) hC.1 hC.2.1
      (by rw [decay_exact_value]; exact hC.2.2.1) 132
    refine le_trans hUp ?_
    have hPow : (4501 / 5000 : ℚ) ^ 132 ≤ (284 / 1000 : ℚ) ^ 11 := by
      rw [show (132 : Nat) = 12 * 11 from rfl, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hC.1 12) hC.2.2.2.1 11
    have hStart : numerical32 (chain .differential 0) = 8589931 * (2 : ℚ) ^ (-34 : Int) := by
      change (1 : ℚ) * 8589931 * (2 : ℚ) ^ (-34 : Int) = _; rw [one_mul]
    have hStep := mul_le_mul_of_nonneg_right hPow
      (show 0 ≤ numerical32 (chain .differential 0) from hb0)
    rw [hStart] at hStep ⊢
    rw [prune_exact_value]
    have hSmallErr : (1 / (2 : ℚ) ^ 150) / (1 - 4501 / 5000) ≤
        (1 / (2 : ℚ) ^ 64) / (1 - 4501 / 5000) :=
      div_le_div_of_nonneg_right inv_pow150_le hC.2.2.2.2.1
    exact le_trans (add_le_add hStep hSmallErr) hC.2.2.2.2.2

end Constants

section Sums

open AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.CurrentBackupBounds

def repeatSum (word : Binary32) (count : Nat) : Binary32 :=
  Binary32.sumFrom .zero (List.replicate count word)

theorem repeatSum_zero (word : Binary32) : repeatSum word 0 = .zero := by
  unfold repeatSum
  rw [Binary32.sumFrom_def]
  rfl

theorem repeatSum_succ (word : Binary32) (count : Nat) :
    repeatSum word (count + 1) = (repeatSum word count).add word := by
  unfold repeatSum
  rw [List.replicate_succ', Binary32.sumFrom_append, Binary32.sumFrom_def]
  rfl

theorem repeatSum_analytic (word : Binary32) (count : Nat) (limit : Int)
    (wordSmall : Small word) (wordNonneg : 0 ≤ numerical32 word)
    (limitLow : -125 ≤ limit) (limitHigh : limit ≤ 2)
    (fitsLimit : (count : ℚ) * (numerical32 word + (2 : ℚ) ^ (limit - 25)) < (2 : ℚ) ^ limit) :
    ∀ k ≤ count, Small (repeatSum word k) ∧ 0 ≤ numerical32 (repeatSum word k) ∧
      numerical32 (repeatSum word k) ≤ (k : ℚ) * (numerical32 word + (2 : ℚ) ^ (limit - 25)) := by
  have errPos : (0 : ℚ) < (2 : ℚ) ^ (limit - 25) := zpow_pos zero_lt_two _
  have termNonneg : 0 ≤ numerical32 word + (2 : ℚ) ^ (limit - 25) :=
    add_nonneg wordNonneg errPos.le
  have radiusEq : (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 = (2 : ℚ) ^ (limit - 25) := by
    rw [max_eq_left (by omega : -149 ≤ limit - 24),
      show limit - 24 = (limit - 25) + 1 by omega, zpow_add_one₀ two_ne_zero,
      mul_div_cancel_right₀ _ two_ne_zero]
  have limitLeFour : (2 : ℚ) ^ limit ≤ 4 :=
    (zpow_le_zpow_right₀ one_le_two limitHigh).trans q_consts.2.2.2.2.2.2.2.2.2.2
  have limitBound : limit ≤ 33 := Int.le_trans limitHigh (by decide)
  intro k
  induction k with
  | zero =>
    intro _
    rw [repeatSum_zero]
    exact ⟨small_zero, by rw [zero_value], by rw [zero_value, Nat.cast_zero, zero_mul]⟩
  | succ k ih =>
    intro fits
    obtain ⟨prevSmall, prevNonneg, prevHigh⟩ := ih (Nat.le_of_succ_le fits)
    rw [repeatSum_succ]
    have nextNonneg : 0 ≤ numerical32 ((repeatSum word k).add word) :=
      add_nonneg' prevSmall wordSmall prevNonneg wordNonneg
    have kLe : ((k + 1 : Nat) : ℚ) ≤ (count : ℚ) := Nat.cast_le.mpr fits
    have scaledLe : ((k + 1 : Nat) : ℚ) * (numerical32 word + (2 : ℚ) ^ (limit - 25)) ≤
        (count : ℚ) * (numerical32 word + (2 : ℚ) ^ (limit - 25)) :=
      mul_le_mul_of_nonneg_right kLe termNonneg
    have hExpand : ((k + 1 : Nat) : ℚ) * (numerical32 word + (2 : ℚ) ^ (limit - 25)) =
        (k : ℚ) * (numerical32 word + (2 : ℚ) ^ (limit - 25)) +
          (numerical32 word + (2 : ℚ) ^ (limit - 25)) := by
      rw [Nat.cast_add_one, add_mul, one_mul]
    have exactLt : numerical32 (repeatSum word k) + numerical32 word < (2 : ℚ) ^ limit := by
      have step : (k : ℚ) * (numerical32 word + (2 : ℚ) ^ (limit - 25)) + numerical32 word <
          ((k + 1 : Nat) : ℚ) * (numerical32 word + (2 : ℚ) ^ (limit - 25)) := by
        rw [hExpand, ← add_assoc]
        exact lt_add_of_pos_right _ errPos
      exact lt_of_le_of_lt (add_le_add prevHigh (le_refl (numerical32 word)))
        (lt_of_lt_of_le step (scaledLe.trans fitsLimit.le))
    have absLt : |numerical32 (repeatSum word k) + numerical32 word| < (2 : ℚ) ^ limit := by
      rw [abs_of_nonneg (add_nonneg prevNonneg wordNonneg)]
      exact exactLt
    have op := AcornVerif.CurrentPrediction.binary32_add_finite_strict_error
      (repeatSum word k) word prevSmall.1 wordSmall.1 limit limitBound absLt
    have opErr : numerical32 ((repeatSum word k).add word) -
        (numerical32 (repeatSum word k) + numerical32 word) ≤ (2 : ℚ) ^ (limit - 25) := by
      have h := (abs_le.mp op.2).2
      rwa [radiusEq] at h
    have nextHigh : numerical32 ((repeatSum word k).add word) ≤
        ((k + 1 : Nat) : ℚ) * (numerical32 word + (2 : ℚ) ^ (limit - 25)) := by
      rw [hExpand, ← add_assoc]
      exact (sub_le_iff_le_add'.mp opErr).trans
        (add_le_add (add_le_add prevHigh (le_refl (numerical32 word))) le_rfl)
    have nextSmall : Small ((repeatSum word k).add word) :=
      ⟨op.1, abs_le.mpr ⟨le_trans q_consts.2.1 nextNonneg,
        nextHigh.trans (scaledLe.trans (fitsLimit.le.trans limitLeFour))⟩⟩
    exact ⟨nextSmall, nextNonneg, nextHigh⟩

theorem sumFrom_le_repeat (word : Binary32) (small : Small word) :
    ∀ (terms : List Binary32) (total : Binary32) (count : Nat),
      (∀ k ≤ count + terms.length, Small (repeatSum word k)) →
      Small total → 0 ≤ numerical32 total → numerical32 total ≤ numerical32 (repeatSum word count) →
      (∀ term ∈ terms, Small term ∧ 0 ≤ numerical32 term ∧ numerical32 term ≤ numerical32 word) →
      Small (Binary32.sumFrom total terms) ∧ 0 ≤ numerical32 (Binary32.sumFrom total terms) ∧
        numerical32 (Binary32.sumFrom total terms) ≤
          numerical32 (repeatSum word (count + terms.length)) := by
  intro terms
  induction terms with
  | nil =>
    intro total count _ smallTotal lower upper _
    have empty : Binary32.sumFrom total [] = total := by
      rw [Binary32.sumFrom_def]
      rfl
    rw [empty]
    exact ⟨smallTotal, lower, upper⟩
  | cons term rest ih =>
    intro total count partials smallTotal lower upper bounded
    have here := bounded term (List.mem_cons_self ..)
    have hLen : count + 1 + rest.length = count + (term :: rest).length := by
      rw [List.length_cons, Nat.add_right_comm, Nat.add_assoc]
    have before := partials count (Nat.le_add_right _ _)
    have after := partials (count + 1) (hLen ▸ Nat.le_add_right _ _)
    have sum := add_small smallTotal here.1
    have grown : numerical32 (total.add term) ≤ numerical32 (repeatSum word (count + 1)) := by
      rw [repeatSum_succ]
      exact add_mono smallTotal here.1 before small upper here.2.2
    have lowerNext : 0 ≤ numerical32 (total.add term) :=
      add_nonneg' smallTotal here.1 lower here.2.1
    have smallNext : Small (total.add term) :=
      small_between sum.1 small_zero after
        (by rw [show numerical32 Binary32.zero = 0 from rfl]; exact lowerNext) grown
    rw [Binary32.sumFrom_def, List.foldl_cons, ← Binary32.sumFrom_def]
    have result := ih (total.add term) (count + 1)
      (fun k bound => partials k (hLen ▸ bound)) smallNext lowerNext grown
      (fun other member => bounded other (List.mem_cons_of_mem _ member))
    rwa [hLen] at result

end Sums

section ZeroWords

open AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.CurrentPreReward
open Float.Model (Format UnpackedFloat)

theorem zero_finite {word : Binary32} (zero : word.isZero = true) : word.Finite := by
  rcases isZero_bits word zero with bits | bits <;>
  · obtain ⟨raw⟩ := word
    simp only at bits
    subst bits
    decide

theorem zero_reads {word : Binary32} (zero : word.isZero = true) : numerical32 word = 0 := by
  rcases isZero_bits word zero with bits | bits <;>
  · obtain ⟨raw⟩ := word
    simp only at bits
    subst bits
    rfl

theorem zero_small {word : Binary32} (zero : word.isZero = true) : Small word :=
  ⟨zero_finite zero, by rw [zero_reads zero, abs_zero]; exact q_consts.1⟩

theorem finite_mul_zero {left right : Binary32} (hl : left.Finite) (hr : right.isZero = true) :
    (left.mul right).isZero = true := by
  obtain ⟨sr, er⟩ := zeroWord_model hr
  have decoded := AcornVerif.CurrentArithmetic.model_ofBits32_decoded left hl
  have finiteModel := (AcornVerif.CurrentArithmetic.model_decoded32_finite left).mpr hl
  change (⟨(Float32.Model.pack (UnpackedFloat.mul Format.binary32
    (Float32.ofBits left.bits).toModel.unpack (Float32.ofBits right.bits).toModel.unpack)).toBits⟩ :
      Binary32).isZero = true
  rw [er]
  change (⟨(Float32.Model.pack (UnpackedFloat.mul Format.binary32
    (Float32.Model.ofBits left.bits).unpack (.zero sr))).toBits⟩ : Binary32).isZero = true
  rw [decoded]
  cases hd : AcornVerif.CurrentArithmetic.decoded32 left with
  | notANumber => rw [hd] at finiteModel; contradiction
  | infinity sign => rw [hd] at finiteModel; contradiction
  | zero sign => exact zeroWord_pack _
  | finite sign mantissa exponent positive => exact zeroWord_pack _

theorem zeros_equal {left right : Binary32} (hl : left.isZero = true) (hr : right.isZero = true) :
    left.numericallyEqual right = true := by
  rw [Binary32.numericallyEqual_eq_key, Binary32.finite_not_nan left (zero_finite hl),
    Binary32.finite_not_nan right (zero_finite hr), AcornVerif.CurrentLearner.zero_key left hl,
    AcornVerif.CurrentLearner.zero_key right hr]
  decide

theorem logStep_add_zero {word : Binary32} (zero : word.isZero = true) :
    logStepWord.add word = logStepWord := by
  rcases isZero_bits word zero with bits | bits <;>
  · obtain ⟨raw⟩ := word
    simp only at bits
    subst bits
    decide +kernel

end ZeroWords

section Laying

open AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.CurrentBackupBounds

theorem one_value : numerical32 Binary32.one = 1 := by
  change (1:ℚ) * 8388608 * (2:ℚ) ^ (-23:Int) = 1
  norm_num

theorem small_one : Small Binary32.one :=
  ⟨by decide, by rw [one_value, abs_one]; exact q_consts.2.2.2.1⟩

theorem small_named {word : Binary32}
    (check : word.Finite ∧ minusFour.key ≤ word.key ∧ word.key ≤ four.key) : Small word :=
  small_of_key check.1 check.2.1 check.2.2

theorem small_step : Small stepWord := small_named (by decide)

theorem small_tie : Small tieWindow := small_named (by decide)

theorem step_nonneg : 0 ≤ numerical32 stepWord := by
  rw [← zero_value]; exact num_le (by decide) (by decide) (by decide)

theorem step_value : numerical32 stepWord = 13743900 * (2 : ℚ) ^ (-38 : Int) := by
  change (1 : ℚ) * 13743900 * (2 : ℚ) ^ (-38 : Int) = _
  rw [one_mul]

theorem step_le_one : numerical32 stepWord ≤ 1 := by
  rw [← one_value]; exact num_le (by decide) (by decide) (by decide)

theorem small_bound (criterion : Criterion) : Small (traceBound criterion) :=
  small_named (by cases criterion <;> decide)

theorem small_decay (criterion : Criterion) : Small (decayOf criterion) := by
  rw [decay_eq]
  exact small_named (by cases criterion <;> decide)

theorem decay_nonneg (criterion : Criterion) : 0 ≤ numerical32 (decayOf criterion) := by
  rw [← zero_value]
  exact num_le (by decide) (decay_words criterion).1 (decay_words criterion).2.1

theorem decay_le_one (criterion : Criterion) : numerical32 (decayOf criterion) ≤ 1 := by
  rw [← one_value]
  exact num_le (decay_words criterion).1 (by decide) (decay_words criterion).2.2

theorem bound_nonneg (criterion : Criterion) : 0 ≤ numerical32 (traceBound criterion) := by
  rw [← zero_value]
  exact num_le (by decide) (bound_words criterion).1 (bound_words criterion).2.1

theorem mul_mono_right {a b c : Binary32} (ha : Small a) (hb : Small b) (hc : Small c)
    (a0 : 0 ≤ numerical32 a) (bc : numerical32 b ≤ numerical32 c) :
    numerical32 (a.mul b) ≤ numerical32 (a.mul c) :=
  (mul_small ha hb).2.mono (mul_small ha hc).2 (mul_le_mul_of_nonneg_left bc a0)

def decayedBound (criterion : Criterion) : Binary32 :=
  (traceBound criterion).mul (decayOf criterion)

private theorem decayedBound_eq (criterion : Criterion) :
    decayedBound criterion = match criterion with
      | .discounted => ⟨0x39d648db⟩
      | .differential => ⟨0x39ebedf3⟩ := by
  unfold decayedBound
  rw [decay_eq]
  cases criterion <;> decide +kernel

theorem small_decayedBound (criterion : Criterion) : Small (decayedBound criterion) := by
  rw [decayedBound_eq]
  exact small_named (by cases criterion <;> decide)

private theorem step_mul_one_eq : stepWord.mul Binary32.one = stepWord := by decide

theorem laid_trace (criterion : Criterion) {z complement : Binary32} (zs : Small z)
    (z0 : 0 ≤ numerical32 z) (zh : numerical32 z ≤ numerical32 (decayedBound criterion))
    (cs : Small complement) (c0 : 0 ≤ numerical32 complement)
    (c1 : numerical32 complement ≤ 1) :
    (z.add (stepWord.mul complement)).Finite ∧
      0 ≤ numerical32 (stepWord.mul complement) ∧
      numerical32 (stepWord.mul complement) ≤ numerical32 (z.add (stepWord.mul complement)) ∧
      numerical32 (z.add (stepWord.mul complement)) ≤ numerical32 (traceBound criterion) := by
  have product := mul_small small_step cs
  have inc0 := mul_nonneg' small_step cs step_nonneg c0
  have incHigh : numerical32 (stepWord.mul complement) ≤ numerical32 stepWord := by
    have below := mul_mono_right small_step cs small_one step_nonneg (by rw [one_value]; exact c1)
    rwa [step_mul_one_eq] at below
  have incSmall : Small (stepWord.mul complement) :=
    small_between product.1 small_zero small_step (by rw [zero_value]; exact inc0) incHigh
  have sum := add_small zs incSmall
  refine ⟨sum.1, inc0, le_add_left zs incSmall z0, ?_⟩
  have upper := add_mono zs incSmall (small_decayedBound criterion) small_step zh incHigh
  have fixedFin : ((decayedBound criterion).add stepWord).Finite := by
    rw [decayedBound_eq]; cases criterion <;> decide +kernel
  have fixed := num_le fixedFin (bound_words criterion).1 (fixed_point criterion)
  exact le_trans upper fixed

def nearOne : Binary32 := ⟨0x3f7fbe77⟩

private theorem one_sub_nearOne_eq : Binary32.one.sub nearOne = ⟨0x3a831200⟩ := by decide +kernel

private theorem step_mul_one_sub_nearOne_eq :
    stepWord.mul (Binary32.one.sub nearOne) = ⟨0x3356bee4⟩ := by
  rw [one_sub_nearOne_eq]; decide +kernel

theorem laid_dutch {zBar complement : Binary32} (finite : zBar.Finite)
    (z0 : 0 ≤ numerical32 zBar) (z1 : numerical32 zBar ≤ 1) (cs : Small complement)
    (c0 : 0 ≤ numerical32 complement) (c1 : numerical32 complement ≤ 1) :
    (zBar.add (stepWord.mul (complement.sub zBar))).Finite ∧
      0 ≤ numerical32 (zBar.add (stepWord.mul (complement.sub zBar))) ∧
      numerical32 (zBar.add (stepWord.mul (complement.sub zBar))) ≤ 1 := by
  have zs : Small zBar := small_of_unit finite z0 z1
  have difference := sub_small cs zs
  have diffHigh : numerical32 (complement.sub zBar) ≤ numerical32 (Binary32.one.sub zBar) :=
    sub_mono cs zs small_one zs (by rw [one_value]; exact c1) le_rfl
  have oneSub := sub_small small_one zs
  have oneSubLow : 0 ≤ numerical32 (Binary32.one.sub zBar) :=
    rounded_nonneg oneSub.2 (by rw [one_value]; exact sub_nonneg.mpr z1)
  have oneSubHigh : numerical32 (Binary32.one.sub zBar) ≤ 1 := by
    have := sub_mono small_one zs small_one small_zero le_rfl (by rw [zero_value]; exact z0)
    rwa [show Binary32.one.sub Binary32.zero = Binary32.one by decide, one_value] at this
  have oneSubSmall : Small (Binary32.one.sub zBar) := small_of_unit oneSub.1 oneSubLow oneSubHigh
  have negative : numerical32 (Binary32.zero.sub zBar) = -numerical32 zBar :=
    rounded_unique (sub_small small_zero zs).2
      (by rw [zero_value, zero_sub]; exact Rounded.neg (exact_word finite))
  have diffLow : -numerical32 zBar ≤ numerical32 (complement.sub zBar) := by
    rw [← negative]
    exact sub_mono small_zero zs cs zs (by rw [zero_value]; exact c0) le_rfl
  have diffSmall : Small (complement.sub zBar) :=
    small_of_abs_le_one difference.1 (le_trans (neg_le_neg z1) diffLow)
      (le_trans diffHigh oneSubHigh)
  have incSmall : Small (stepWord.mul (complement.sub zBar)) := by
    refine ⟨(mul_small small_step diffSmall).1, abs_le.mpr ⟨?_, ?_⟩⟩
    · have hlo := mul_mono_right small_step (small_named (by decide) : Small minusFour) diffSmall
        step_nonneg (by rw [minusFour_value]; exact (abs_le.mp diffSmall.2).1)
      rw [show stepWord.mul minusFour = ⟨0xb951b71c⟩ by decide] at hlo
      have floor : (-4 : ℚ) ≤ numerical32 (⟨0xb951b71c⟩ : Binary32) := by
        rw [← minusFour_value]; exact num_le (by decide) (by decide) (by decide)
      exact floor.trans hlo
    · have hhi := mul_mono_right small_step diffSmall (small_named (by decide) : Small four)
        step_nonneg (by rw [four_value]; exact (abs_le.mp diffSmall.2).2)
      rw [show stepWord.mul four = ⟨0x3951b71c⟩ by decide] at hhi
      have ceiling : numerical32 (⟨0x3951b71c⟩ : Binary32) ≤ 4 := by
        rw [← four_value]; exact num_le (by decide) (by decide) (by decide)
      exact hhi.trans ceiling
  have sum := add_small zs incSmall
  refine ⟨sum.1, ?_, ?_⟩
  · have scaled : numerical32 (stepWord.mul zBar) ≤ numerical32 zBar :=
      (mul_small small_step zs).2.mono (exact_word finite) (mul_le_of_le_one_left z0 step_le_one)
    have zeroSubSmall : Small (Binary32.zero.sub zBar) :=
      ⟨(sub_small small_zero zs).1, by rw [negative, abs_neg]; exact zs.2⟩
    have negated : numerical32 (stepWord.mul (Binary32.zero.sub zBar)) =
        -numerical32 (stepWord.mul zBar) :=
      rounded_unique (mul_small small_step zeroSubSmall).2
        (by rw [negative, mul_neg]; exact Rounded.neg (mul_small small_step zs).2)
    have lower : -numerical32 (stepWord.mul zBar) ≤
        numerical32 (stepWord.mul (complement.sub zBar)) := by
      rw [← negated]
      exact mul_mono_right small_step zeroSubSmall diffSmall step_nonneg
        (by rw [negative]; exact diffLow)
    exact rounded_nonneg sum.2
      (le_trans (sub_nonneg.mpr scaled)
        (by rw [sub_eq_add_neg]; exact add_le_add (le_refl (numerical32 zBar)) lower))
  · have incUpper := mul_mono_right small_step diffSmall oneSubSmall step_nonneg diffHigh
    rcases le_total (numerical32 zBar) (numerical32 nearOne) with low | high
    · have further := mul_mono_right small_step oneSubSmall small_one step_nonneg
        (by rw [one_value]; exact oneSubHigh)
      have total := add_mono zs incSmall (small_named (by decide) : Small nearOne)
        (by rw [step_mul_one_eq]; exact small_step) low (le_trans incUpper further)
      have closed : numerical32 (nearOne.add (stepWord.mul Binary32.one)) ≤ 1 := by
        rw [step_mul_one_eq, ← one_value]
        exact num_le (by decide +kernel) (by decide) (by decide +kernel)
      exact total.trans closed
    · have nearSmall : Small (Binary32.one.sub nearOne) := by
        rw [one_sub_nearOne_eq]; exact small_named (by decide)
      have shrink : numerical32 (Binary32.one.sub zBar) ≤ numerical32 (Binary32.one.sub nearOne) :=
        sub_mono small_one zs small_one (small_named (by decide)) le_rfl high
      have further := mul_mono_right small_step oneSubSmall nearSmall step_nonneg shrink
      have total := add_mono zs incSmall small_one
        (by rw [step_mul_one_sub_nearOne_eq]; exact small_named (by decide))
        (by rw [one_value]; exact z1) (le_trans incUpper further)
      have closed :
          numerical32 (Binary32.one.add (stepWord.mul (Binary32.one.sub nearOne))) ≤ 1 := by
        rw [step_mul_one_sub_nearOne_eq, ← one_value]
        exact num_le (by decide +kernel) (by decide) (by decide +kernel)
      exact total.trans closed

end Laying

section Quiet

open AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.CurrentBackupBounds
open AcornVerif.CurrentLearner AcornVerif.CurrentPreReward
open SwiftTd (ActiveSet)

variable {criterion : Criterion} {dimension : Dimension}

structure SlotQuiet (criterion : Criterion) (words : Slot) : Prop where
  weight : words.weight.isZero = true
  beta : words.beta = logStepWord
  deltaWeight : words.deltaWeight.isZero = true
  h : words.h.isZero = true
  hOld : words.hOld.isZero = true
  hTemp : words.hTemp.isZero = true
  p : words.p.isZero = true
  zDelta : words.zDelta.Finite
  zBarFinite : words.zBar.Finite
  zBarLow : 0 ≤ numerical32 words.zBar
  zBarHigh : numerical32 words.zBar ≤ 1
  zFinite : words.z.Finite
  zLow : 0 ≤ numerical32 words.z
  zHigh : numerical32 words.z ≤ numerical32 (traceBound criterion)
  reference : words.z.isZero = false → words.lastAlpha = stepWord
  referenceLegal : words.lastAlpha = .zero ∨ words.lastAlpha = stepWord

theorem slotQuiet_cleared {words : Slot} (weight : words.weight.isZero = true)
    (beta : words.beta = logStepWord) (cleared : words.regs = Vector.replicate 9 .zero) :
    SlotQuiet criterion words := by
  obtain ⟨w, b, regs⟩ := words
  simp only at weight beta cleared
  subst cleared
  have zz : Binary32.zero.isZero = true := by decide
  have zf : Binary32.zero.Finite := by decide
  refine ⟨weight, beta, zz, zz, zz, zz, zz, zf, zf, ?_, ?_, zf, ?_, ?_, ?_, Or.inl rfl⟩
  · change 0 ≤ numerical32 Binary32.zero
    rw [zero_value]
  · change numerical32 Binary32.zero ≤ 1
    rw [zero_value]; exact zero_le_one
  · change 0 ≤ numerical32 Binary32.zero
    rw [zero_value]
  · change numerical32 Binary32.zero ≤ _
    rw [zero_value]; exact bound_nonneg criterion
  · intro nonzero
    exact absurd nonzero (by change ¬Binary32.zero.isZero = false; decide)

theorem chain_facts (criterion : Criterion) (j : Nat) :
    Small (chain criterion j) ∧ 0 ≤ numerical32 (chain criterion j) ∧
      numerical32 (chain criterion j) ≤ numerical32 (traceBound criterion) := by
  induction j with
  | zero => exact ⟨small_bound criterion, bound_nonneg criterion, le_rfl⟩
  | succ j ih =>
    have product := mul_small ih.1 (small_decay criterion)
    have lower := mul_nonneg' ih.1 (small_decay criterion) ih.2.1 (decay_nonneg criterion)
    have upper := mul_le_self ih.1 (small_decay criterion) ih.2.1 (decay_le_one criterion)
    exact ⟨small_between product.1 small_zero ih.1 (by rw [zero_value]; exact lower) upper,
      lower, le_trans upper ih.2.2⟩

theorem quiet_beta (rails : StepSizeRails (criterion.config .control))
    (sameRails : rails = StepSizeRails.ofConfig (criterion.config .control))
    {zero : Binary32} (hz : zero.isZero = true) :
    (LogStepSize.project rails (logStepWord.add zero)).value = logStepWord := by
  rw [logStep_add_zero hz, sameRails, LogStepSize.project_value]
  have legal := (StepSizeRails.ofConfig (criterion.config .control)).initial.legal
  rw [rails_initial_value] at legal
  exact Interval32.saturate_identity _ _ legal

theorem quiet_first (current : NumericState (criterion.config .control) dimension)
    (idx : FeatIdx dimension)
    (sameRails : current.rails = StepSizeRails.ofConfig (criterion.config .control))
    {delta vDelta : Binary32} (hd : delta.isZero = true) (hv : vDelta.isZero = true)
    (quiet : SlotQuiet criterion (slotOf current idx)) :
    let result := current.firstLoopElement idx delta vDelta (decayOf criterion)
    (slotOf result.1 idx).weight.isZero = true ∧ (slotOf result.1 idx).beta = logStepWord ∧
      (slotOf result.1 idx).z = (slotOf current idx).z.mul (decayOf criterion) ∧
      (slotOf result.1 idx).zDelta = .zero ∧
      (slotOf result.1 idx).zBar = (slotOf current idx).zBar.mul (decayOf criterion) ∧
      (slotOf result.1 idx).lastAlpha = (slotOf current idx).lastAlpha ∧
      (slotOf result.1 idx).deltaWeight.isZero = true ∧ (slotOf result.1 idx).h.isZero = true ∧
      (slotOf result.1 idx).hOld.isZero = true ∧ (slotOf result.1 idx).hTemp.isZero = true ∧
      (slotOf result.1 idx).p.isZero = true ∧
      result.2 = ((slotOf current idx).z.mul (decayOf criterion)).lessOrEqual
        ((slotOf current idx).lastAlpha.mul (criterion.config .control).epsilon) := by
  obtain ⟨weight, beta, deltaWeight, h, hOld, hTemp, p, zDelta, zBarFinite, _, _, zFinite, _, _,
    _⟩ := quiet
  simp only [slotOf_weight, slotOf_beta, slotOf_z, slotOf_zDelta, slotOf_zBar, slotOf_lastAlpha,
    slotOf_deltaWeight, slotOf_h, slotOf_hOld, slotOf_hTemp, slotOf_p] at *
  have hdw : ((delta.mul (current.transient.z.get idx).value).sub
      ((current.transient.zDelta.get idx).value.mul vDelta)).isZero = true :=
    zeroWord_sub (zeroWord_mul_finite hd zFinite) (finite_mul_zero zDelta hv)
  have hraw := zeroWord_add weight hdw
  have hproj := Inert32.project (Inert32.ofZero hraw) (criterion.config .control).rule
  have heq := zeros_equal hproj hraw
  have alpha : current.stepSize idx = stepWord := by
    rw [NumericState.stepSize_eq]
    exact logStep_alpha _ beta
  simp only [NumericState.firstLoopElement, get_set_vec, ite_true, heq, Bool.not_true,
    Bool.false_eq_true, ite_false, alpha, beta]
  have metaFinite : ((criterion.config .control).metaStep.div stepWord).Finite := by
    cases criterion <;> decide +kernel
  have adapted :=
    zeroWord_mul_finite (finite_mul_zero metaFinite (zeroWord_sub hd hv)) (zero_finite p)
  have hNextH := zeroWord_sub (zeroWord_add hTemp (zeroWord_mul_finite hd zBarFinite))
    (finite_mul_zero zDelta hv)
  exact ⟨hproj, quiet_beta current.rails sameRails adapted, trivial, trivial, trivial, trivial, hdw,
    hNextH, h, hNextH, zeroWord_mul_finite p (decay_words criterion).1, trivial⟩

theorem quiet_second (current : NumericState (criterion.config .control) dimension)
    (idx : FeatIdx dimension) (total vd : Binary32)
    (beta : (slotOf current idx).beta = logStepWord) :
    let result := NumericState.secondLoopElement (criterion.config .control) false
      (criterion.config .control).eta total current vd idx
    let words := slotOf current idx
    let complement := Binary32.one.sub total
    let z := words.z.add (stepWord.mul complement)
    slotOf result.1 idx = ⟨words.weight, words.beta, #v[z, stepWord,
      words.zBar.add (stepWord.mul (complement.sub words.zBar)), stepWord, words.deltaWeight,
      words.h, words.hOld,
      (words.h.sub (words.hOld.mul (z.sub stepWord))).sub (words.h.mul stepWord),
      words.p.add words.h]⟩ ∧
    result.2 = vd.add words.deltaWeight := by
  rw [slotOf_beta] at beta
  have alpha := logStep_alpha _ beta
  have scale := scale_one criterion
  simp only [NumericState.secondLoopElement, NumericState.secondLoopElementAt, alpha, scale,
    slotOf, registers, get_set_vec, ite_true, Bool.false_eq_true, ite_false]
  exact ⟨rfl, rfl⟩

def notLaid {actions : Nat} (history : List (Laid dimension actions)) (row : Action actions)
    (slot : FeatIdx dimension) (j : Nat) : Prop :=
  ∀ step ∈ history.drop (history.length - j), ¬step.Lays row slot

theorem notLaid_snoc {actions : Nat} (history : List (Laid dimension actions))
    (step : Laid dimension actions) (row : Action actions) (slot : FeatIdx dimension) (j : Nat) :
    notLaid (history ++ [step]) row slot (j + 1) ↔
      ¬step.Lays row slot ∧ notLaid history row slot j := by
  unfold notLaid
  rw [List.length_append, List.length_singleton,
    show history.length + 1 - (j + 1) = history.length - j by omega,
    List.drop_append_of_le_length (by omega)]
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · intro all
    exact ⟨all step (Or.inr rfl), fun other member => all other (Or.inl member)⟩
  · rintro ⟨last, earlier⟩ other (member | rfl)
    · exact earlier other member
    · exact last

structure Kept {actions : Nat} (criterion : Criterion) (history : List (Laid dimension actions))
    (row : Action actions) (slot : FeatIdx dimension) (words : Slot) : Prop where
  quiet : SlotQuiet criterion words
  decayed : numerical32 words.z ≤ numerical32 (decayedBound criterion)
  trace : ∀ j, notLaid history row slot j →
    numerical32 words.z ≤ numerical32 (chain criterion (j + 1)) ∧
      pruneWord.key < (chain criterion (j + 1)).key

structure Cleared (criterion : Criterion) (words : Slot) : Prop where
  quiet : SlotQuiet criterion words
  zero : words.z = .zero

theorem quiet_visit {actions : Nat} (history : List (Laid dimension actions)) (row : Action actions)
    {delta vDelta : Binary32} (hd : delta.isZero = true) (hv : vDelta.isZero = true)
    (current : NumericState (criterion.config .control) dimension) (idx : FeatIdx dimension)
    (sameRails : current.rails = StepSizeRails.ofConfig (criterion.config .control))
    (pre : SlotQuiet criterion (slotOf current idx) ∧ ∀ j, notLaid history row idx j →
      numerical32 (slotOf current idx).z ≤ numerical32 (chain criterion j) ∧
        pruneWord.key < (chain criterion j).key) :
    ((current.firstLoopElement idx delta vDelta (decayOf criterion)).2 = true →
      Cleared criterion (slotOf ((current.firstLoopElement idx delta vDelta
        (decayOf criterion)).1.clearFeatureRegisters idx) idx)) ∧
    ((current.firstLoopElement idx delta vDelta (decayOf criterion)).2 = false →
      Kept criterion history row idx (slotOf (current.firstLoopElement idx delta vDelta
        (decayOf criterion)).1 idx)) := by
  obtain ⟨quiet, bounds⟩ := pre
  obtain ⟨weight, beta, z, zDelta, zBar, lastAlpha, deltaWeight, h, hOld, hTemp, p, prune⟩ :=
    quiet_first current idx sameRails hd hv quiet
  constructor
  · intro _
    have knowledge := clear_feature_knowledge
      (current.firstLoopElement idx delta vDelta (decayOf criterion)).1 idx idx
    have registers := clear_feature_self
      (current.firstLoopElement idx delta vDelta (decayOf criterion)).1 idx
    refine ⟨slotQuiet_cleared ?_ ?_ registers, ?_⟩
    · change ((_ : NumericState _ _).weights.get idx).value.isZero = true
      rw [knowledge.1]; exact weight
    · change ((_ : NumericState _ _).beta.get idx).value = _
      rw [knowledge.2]; exact beta
    · exact congrArg (fun words : Vector Binary32 9 => words[0]'(Nat.zero_lt_succ 8)) registers
  · intro kept
    rw [prune] at kept
    have zSmall : Small (slotOf current idx).z :=
      small_between quiet.zFinite small_zero (small_bound criterion)
        (by rw [zero_value]; exact quiet.zLow) quiet.zHigh
    have zBarSmall : Small (slotOf current idx).zBar :=
      small_between quiet.zBarFinite small_zero small_one
        (by rw [zero_value]; exact quiet.zBarLow) (by rw [one_value]; exact quiet.zBarHigh)
    have decayed := mul_small zSmall (small_decay criterion)
    have decayedLow :=
      mul_nonneg' zSmall (small_decay criterion) quiet.zLow (decay_nonneg criterion)
    have decayedHigh := mul_le_self zSmall (small_decay criterion) quiet.zLow
      (decay_le_one criterion)
    have dutch := mul_small zBarSmall (small_decay criterion)
    have dutchLow := mul_nonneg' zBarSmall (small_decay criterion) quiet.zBarLow
      (decay_nonneg criterion)
    have dutchHigh := mul_le_self zBarSmall (small_decay criterion) quiet.zBarLow
      (decay_le_one criterion)
    have nonzero : ((slotOf current idx).z.mul (decayOf criterion)).isZero = false := by
      apply Bool.eq_false_iff.mpr
      intro zero
      rcases quiet.referenceLegal with reference | reference
      · rw [reference] at kept
        rw [AcornVerif.CurrentLearner.zero_pruned _ _ zero (by cases criterion <;> decide)
          (by cases criterion <;> decide)] at kept
        cases kept
      · rw [reference, prune_eq] at kept
        rw [AcornVerif.CurrentLearner.zero_pruned _ _ zero (by decide) (by decide)] at kept
        cases kept
    have unpruned : (slotOf current idx).lastAlpha = stepWord := by
      apply quiet.reference
      apply Bool.eq_false_iff.mpr
      intro zero
      rw [zeroWord_mul_finite zero (decay_words criterion).1] at nonzero
      cases nonzero
    rw [unpruned, prune_eq, AcornVerif.CurrentLearner.finite_lessOrEqual _ _ decayed.1
      (by decide)] at kept
    have above : numerical32 pruneWord < numerical32 ((slotOf current idx).z.mul
        (decayOf criterion)) := lt_of_not_ge fun below => by
      rw [decide_eq_true below] at kept
      cases kept
    refine ⟨⟨weight, beta, deltaWeight, h, hOld, hTemp, p, by rw [zDelta]; decide,
      by rw [zBar]; exact dutch.1, by rw [zBar]; exact dutchLow,
      by rw [zBar]; exact le_trans dutchHigh quiet.zBarHigh, by rw [z]; exact decayed.1,
      by rw [z]; exact decayedLow, by rw [z]; exact le_trans decayedHigh quiet.zHigh,
      fun _ => by rw [lastAlpha]; exact unpruned, by rw [lastAlpha]; exact Or.inr unpruned⟩,
      ?_, ?_⟩
    · rw [z]
      exact mul_mono zSmall (small_decay criterion) (small_bound criterion) (small_decay criterion)
        quiet.zLow (decay_nonneg criterion) quiet.zHigh le_rfl
    · intro j unlaid
      have bound := bounds j unlaid
      have chainFacts := chain_facts criterion j
      have next : numerical32 ((slotOf current idx).z.mul (decayOf criterion)) ≤
          numerical32 (chain criterion (j + 1)) :=
        mul_mono zSmall (small_decay criterion) chainFacts.1 (small_decay criterion) quiet.zLow
          (decay_nonneg criterion) bound.1 le_rfl
      rw [z]
      refine ⟨next, ?_⟩
      have finiteNext := (chain_facts criterion (j + 1)).1.1
      exact (numerical32_strict_order _ _ (by decide) finiteNext).mp (lt_of_lt_of_le above next)

structure RowQuiet {actions : Nat} (criterion : Criterion)
    (state : NumericState (criterion.config .control) dimension)
    (history : List (Laid dimension actions)) (row : Action actions) : Prop where
  rails : state.rails = StepSizeRails.ofConfig (criterion.config .control)
  slots : ∀ slot, SlotQuiet criterion (slotOf state slot)
  trace : ∀ slot j, notLaid history row slot j →
    numerical32 (slotOf state slot).z ≤ numerical32 (chain criterion j) ∧
      ((chain criterion j).key ≤ pruneWord.key → slot ∉ state.transient.eligible)

theorem quiet_first_loop {actions : Nat}
    (state : NumericState (criterion.config .control) dimension)
    (history : List (Laid dimension actions)) (row : Action actions)
    (quiet : RowQuiet criterion state history row)
    (unique : state.transient.eligible.toList.Nodup)
    (supported : Supported state state.transient.eligible)
    {delta vDelta : Binary32} (hd : delta.isZero = true) (hv : vDelta.isZero = true) :
    let next := state.learnFirstLoop (criterion.config .control) delta vDelta (decayOf criterion)
    next.rails = StepSizeRails.ofConfig (criterion.config .control) ∧
      (∀ slot ∈ next.transient.eligible, Kept criterion history row slot (slotOf next slot)) ∧
      (∀ slot, slot ∉ next.transient.eligible → Cleared criterion (slotOf next slot)) := by
  have result := first_loop_slots
    (fun slot words => SlotQuiet criterion words ∧ ∀ j, notLaid history row slot j →
      numerical32 words.z ≤ numerical32 (chain criterion j) ∧
        pruneWord.key < (chain criterion j).key)
    (Kept criterion history row) (fun _ words => Cleared criterion words)
    delta vDelta (decayOf criterion) (StepSizeRails.ofConfig (criterion.config .control))
    (fun current idx sameRails pre => quiet_visit history row hd hv current idx sameRails pre)
    state quiet.rails unique
    (fun slot member => ⟨quiet.slots slot, fun j unlaid =>
      ⟨(quiet.trace slot j unlaid).1, lt_of_not_ge fun below =>
        (quiet.trace slot j unlaid).2 below member⟩⟩)
    (fun slot absent => ⟨quiet.slots slot, registers_zero_trace state slot (supported slot absent)⟩)
  exact ⟨result.1, result.2.2.1, result.2.2.2⟩

theorem quiet_first_entry {actions : Nat}
    (state : NumericState (criterion.config .control) dimension)
    (history : List (Laid dimension actions)) (row : Action actions)
    (quiet : RowQuiet criterion state history row)
    (unique : state.transient.eligible.toList.Nodup)
    (supported : Supported state state.transient.eligible)
    {delta vDelta : Binary32} (hd : delta.isZero = true) (hv : vDelta.isZero = true)
    (slot : FeatIdx dimension) :
    SlotQuiet criterion (slotOf (state.learnFirstLoop (criterion.config .control) delta vDelta
      (decayOf criterion)) slot) ∧
    numerical32 (slotOf (state.learnFirstLoop (criterion.config .control) delta vDelta
      (decayOf criterion)) slot).z ≤ numerical32 (decayedBound criterion) := by
  have first := quiet_first_loop state history row quiet unique supported hd hv
  by_cases member : slot ∈ (state.learnFirstLoop (criterion.config .control) delta vDelta
      (decayOf criterion)).transient.eligible
  · exact ⟨(first.2.1 slot member).quiet, (first.2.1 slot member).decayed⟩
  · have out := first.2.2 slot member
    refine ⟨out.quiet, ?_⟩
    rw [out.zero, zero_value]
    exact (chain_facts criterion 1).2.1

def totalBound : Criterion → Binary32
  | .discounted => ⟨0x3f6ac300⟩
  | .differential => ⟨0x3f7fe500⟩

def partialBound : Criterion → Binary32
  | .discounted => ⟨0x3f5f2300⟩
  | .differential => ⟨0x3f733700⟩

private theorem traceBound_value (criterion : Criterion) :
    numerical32 (traceBound criterion) = match criterion with
      | .discounted => 15761342 * (2 : ℚ) ^ (-35 : Int)
      | .differential => 8589931 * (2 : ℚ) ^ (-34 : Int) := by
  cases criterion
  · change (1 : ℚ) * 15761342 * (2 : ℚ) ^ (-35 : Int) = _
    rw [one_mul]
  · change (1 : ℚ) * 8589931 * (2 : ℚ) ^ (-34 : Int) = _
    rw [one_mul]

private theorem totalBound_value (criterion : Criterion) :
    numerical32 (totalBound criterion) = match criterion with
      | .discounted => 15385344 * (2 : ℚ) ^ (-24 : Int)
      | .differential => 16770304 * (2 : ℚ) ^ (-24 : Int) := by
  cases criterion
  · change (1 : ℚ) * 15385344 * (2 : ℚ) ^ (-24 : Int) = _
    rw [one_mul]
  · change (1 : ℚ) * 16770304 * (2 : ℚ) ^ (-24 : Int) = _
    rw [one_mul]

private theorem partialBound_value (criterion : Criterion) :
    numerical32 (partialBound criterion) = match criterion with
      | .discounted => 14623488 * (2 : ℚ) ^ (-24 : Int)
      | .differential => 15939328 * (2 : ℚ) ^ (-24 : Int) := by
  cases criterion
  · change (1 : ℚ) * 14623488 * (2 : ℚ) ^ (-24 : Int) = _
    rw [one_mul]
  · change (1 : ℚ) * 15939328 * (2 : ℚ) ^ (-24 : Int) = _
    rw [one_mul]

private theorem eta_value (criterion : Criterion) :
    numerical32 (criterion.config .control).eta = 13421773 * (2 : ℚ) ^ (-27 : Int) := by
  cases criterion <;> (change (1 : ℚ) * 13421773 * (2 : ℚ) ^ (-27 : Int) = _; rw [one_mul])

theorem repeatSum_rate (criterion : Criterion) :
    ∀ k ≤ 1999, Small (repeatSum stepWord k) ∧
      numerical32 (repeatSum stepWord k) ≤ numerical32 (criterion.config .control).eta := by
  have base := repeatSum_analytic stepWord 1999 (-3) small_step step_nonneg (by decide) (by decide)
    (by rw [step_value]; norm_num)
  intro k fits
  obtain ⟨small, -, high⟩ := base k fits
  have kLe : (k : ℚ) ≤ 1999 := Nat.cast_le.mpr fits
  have cap : (k : ℚ) * (numerical32 stepWord + (2 : ℚ) ^ ((-3 : Int) - 25)) ≤
      1999 * (numerical32 stepWord + (2 : ℚ) ^ ((-3 : Int) - 25)) :=
    mul_le_mul_of_nonneg_right kLe (by rw [step_value]; norm_num)
  refine ⟨small, le_trans high (le_trans cap ?_)⟩
  rw [step_value, eta_value]
  norm_num

theorem repeatSum_total (criterion : Criterion) :
    ∀ k ≤ 1999, Small (repeatSum (traceBound criterion) k) ∧
      0 ≤ numerical32 (repeatSum (traceBound criterion) k) ∧
      numerical32 (repeatSum (traceBound criterion) k) ≤ numerical32 (totalBound criterion) := by
  have base := repeatSum_analytic (traceBound criterion) 1999 0 (small_bound criterion)
    (bound_nonneg criterion) (by decide) (by decide)
    (by rw [traceBound_value]; cases criterion <;> norm_num)
  intro k fits
  obtain ⟨small, nonneg, high⟩ := base k fits
  have kLe : (k : ℚ) ≤ 1999 := Nat.cast_le.mpr fits
  have cap : (k : ℚ) * (numerical32 (traceBound criterion) + (2 : ℚ) ^ ((0 : Int) - 25)) ≤
      1999 * (numerical32 (traceBound criterion) + (2 : ℚ) ^ ((0 : Int) - 25)) :=
    mul_le_mul_of_nonneg_right kLe (by rw [traceBound_value]; cases criterion <;> norm_num)
  refine ⟨small, nonneg, le_trans high (le_trans cap ?_)⟩
  rw [traceBound_value, totalBound_value]
  cases criterion <;> norm_num

theorem repeatSum_partial (criterion : Criterion) :
    ∀ k ≤ 1900, Small (repeatSum (traceBound criterion) k) ∧
      numerical32 (repeatSum (traceBound criterion) k) ≤ numerical32 (partialBound criterion) := by
  have base := repeatSum_analytic (traceBound criterion) 1900 0 (small_bound criterion)
    (bound_nonneg criterion) (by decide) (by decide)
    (by rw [traceBound_value]; cases criterion <;> norm_num)
  intro k fits
  obtain ⟨small, -, high⟩ := base k fits
  have kLe : (k : ℚ) ≤ 1900 := Nat.cast_le.mpr fits
  have cap : (k : ℚ) * (numerical32 (traceBound criterion) + (2 : ℚ) ^ ((0 : Int) - 25)) ≤
      1900 * (numerical32 (traceBound criterion) + (2 : ℚ) ^ ((0 : Int) - 25)) :=
    mul_le_mul_of_nonneg_right kLe (by rw [traceBound_value]; cases criterion <;> norm_num)
  refine ⟨small, le_trans high (le_trans cap ?_)⟩
  rw [traceBound_value, partialBound_value]
  cases criterion <;> norm_num

private theorem one_sub_totalBound_eq (criterion : Criterion) :
    Binary32.one.sub (totalBound criterion) = match criterion with
      | .discounted => ⟨0x3da9e800⟩
      | .differential => ⟨0x39d80000⟩ := by
  cases criterion <;> decide +kernel

private theorem one_sub_partialBound_eq (criterion : Criterion) :
    Binary32.one.sub (partialBound criterion) = match criterion with
      | .discounted => ⟨0x3e037400⟩
      | .differential => ⟨0x3d4c9000⟩ := by
  cases criterion <;> decide +kernel

theorem quiet_entry (state : NumericState (criterion.config .control) dimension)
    (features : ActiveSet dimension) (fits : features.indices.length ≤ 1999)
    (slots : ∀ slot, SlotQuiet criterion (slotOf state slot) ∧
      numerical32 (slotOf state slot).z ≤ numerical32 (decayedBound criterion)) :
    (criterion.config .control).eta.less (Binary32.sumFrom .zero
      (features.indices.map fun idx => (state.beta.get idx).alpha)) = false ∧
    Small (Binary32.one.sub (Binary32.sumFrom .zero
      (features.indices.map fun idx => (state.transient.z.get idx).value))) ∧
    0 ≤ numerical32 (Binary32.one.sub (Binary32.sumFrom .zero
      (features.indices.map fun idx => (state.transient.z.get idx).value))) ∧
    numerical32 (Binary32.one.sub (Binary32.sumFrom .zero
      (features.indices.map fun idx => (state.transient.z.get idx).value))) ≤ 1 ∧
    (features.indices.length ≤ 1900 →
      numerical32 (Binary32.one.sub (partialBound criterion)) ≤
        numerical32 (Binary32.one.sub (Binary32.sumFrom .zero
          (features.indices.map fun idx => (state.transient.z.get idx).value)))) := by
  have rate : Binary32.sumFrom .zero
      (features.indices.map fun idx => (state.beta.get idx).alpha) =
      repeatSum stepWord features.indices.length := by
    unfold repeatSum
    congr 1
    rw [List.map_congr_left (fun idx _ => logStep_alpha _ (slots idx).1.beta), List.map_const']
  have rateBound := repeatSum_rate criterion features.indices.length fits
  have etaFinite : (criterion.config .control).eta.Finite := by cases criterion <;> decide
  have noOvershoot : (criterion.config .control).eta.less (Binary32.sumFrom .zero
      (features.indices.map fun idx => (state.beta.get idx).alpha)) = false := by
    rw [rate, Binary32.less_eq_key]
    have notLt : ¬(criterion.config .control).eta.key <
        (repeatSum stepWord features.indices.length).key := fun ltKey =>
      not_lt_of_ge rateBound.2 ((numerical32_strict_order _ _ etaFinite rateBound.1.1).mpr ltKey)
    simp only [notLt, decide_false, Bool.and_false]
  have zSmall : ∀ slot, Small (slotOf state slot).z := fun slot =>
    small_between (slots slot).1.zFinite small_zero (small_bound criterion)
      (by rw [zero_value]; exact (slots slot).1.zLow) (slots slot).1.zHigh
  have partials := repeatSum_total criterion
  have totalSmall : ∀ k ≤ 1999, Small (repeatSum (traceBound criterion) k) := fun k bound =>
    (partials k bound).1
  have totalTerms := sumFrom_le_repeat (traceBound criterion) (small_bound criterion)
    (features.indices.map fun idx => (state.transient.z.get idx).value) .zero 0
    (fun k bound => totalSmall k (by
      rw [Nat.zero_add, List.length_map] at bound; exact bound.trans fits))
    small_zero (le_of_eq zero_value.symm) (le_of_eq (by rw [repeatSum_zero]))
    (fun term member => by
      obtain ⟨slot, _, rfl⟩ := List.mem_map.mp member
      exact ⟨zSmall slot, (slots slot).1.zLow, (slots slot).1.zHigh⟩)
  rw [List.length_map, Nat.zero_add] at totalTerms
  have totalHigh : numerical32 (repeatSum (traceBound criterion) features.indices.length) ≤
      numerical32 (totalBound criterion) := (partials _ fits).2.2
  have totalSmallBound : Small (totalBound criterion) := small_named (by cases criterion <;> decide)
  have complement := sub_small small_one totalTerms.1
  have complementHigh : numerical32 (Binary32.one.sub (Binary32.sumFrom .zero
      (features.indices.map fun idx => (state.transient.z.get idx).value))) ≤ 1 := by
    have := sub_mono small_one totalTerms.1 small_one small_zero le_rfl
      (by rw [zero_value]; exact totalTerms.2.1)
    rwa [show Binary32.one.sub Binary32.zero = Binary32.one by decide, one_value] at this
  have complementLow : 0 ≤ numerical32 (Binary32.one.sub (Binary32.sumFrom .zero
      (features.indices.map fun idx => (state.transient.z.get idx).value))) := by
    have below := sub_mono small_one totalSmallBound small_one totalTerms.1 le_rfl
      (le_trans totalTerms.2.2 totalHigh)
    have floor : 0 ≤ numerical32 (Binary32.one.sub (totalBound criterion)) := by
      rw [← zero_value, one_sub_totalBound_eq]
      exact num_le (by decide) (by cases criterion <;> decide) (by cases criterion <;> decide)
    exact floor.trans below
  have complementSmall : Small (Binary32.one.sub (Binary32.sumFrom .zero
      (features.indices.map fun idx => (state.transient.z.get idx).value))) :=
    small_of_unit complement.1 complementLow complementHigh
  refine ⟨noOvershoot, complementSmall, complementLow, complementHigh, fun short => ?_⟩
  have shortHigh : numerical32 (repeatSum (traceBound criterion) features.indices.length) ≤
      numerical32 (partialBound criterion) :=
    (repeatSum_partial criterion _ short).2
  exact sub_mono small_one (small_named (by cases criterion <;> decide)) small_one totalTerms.1
    le_rfl (le_trans totalTerms.2.2 shortHigh)

private theorem slotQuiet_mk_vec {w b v0 v1 v2 v3 v4 v5 v6 v7 v8 : Binary32}
    (hw : w.isZero = true) (hb : b = logStepWord) (hv4 : v4.isZero = true)
    (hv5 : v5.isZero = true) (hv6 : v6.isZero = true) (hv7 : v7.isZero = true)
    (hv8 : v8.isZero = true) (hv1 : v1.Finite) (hv2f : v2.Finite)
    (hv2lo : 0 ≤ numerical32 v2) (hv2hi : numerical32 v2 ≤ 1)
    (hv0f : v0.Finite) (hv0lo : 0 ≤ numerical32 v0)
    (hv0hi : numerical32 v0 ≤ numerical32 (traceBound criterion))
    (href : v0.isZero = false → v3 = stepWord) (hleg : v3 = .zero ∨ v3 = stepWord) :
    SlotQuiet criterion ⟨w, b, #v[v0, v1, v2, v3, v4, v5, v6, v7, v8]⟩ :=
  ⟨hw, hb, hv4, hv5, hv6, hv7, hv8, hv1, hv2f, hv2lo, hv2hi, hv0f, hv0lo, hv0hi, href, hleg⟩

theorem quiet_second_loop (state : NumericState (criterion.config .control) dimension)
    (features : ActiveSet dimension) (fits : features.indices.length ≤ 1999)
    (sameRails : state.rails = StepSizeRails.ofConfig (criterion.config .control))
    (slots : ∀ slot, SlotQuiet criterion (slotOf state slot) ∧
      numerical32 (slotOf state slot).z ≤ numerical32 (decayedBound criterion)) :
    let final := state.learnSecondLoop (criterion.config .control) features .zero
    final.1.rails = StepSizeRails.ofConfig (criterion.config .control) ∧
      final.2.isZero = true ∧
      (∀ slot ∈ features.indices, SlotQuiet criterion (slotOf final.1 slot)) ∧
      (∀ slot, slot ∉ features.indices → slotOf final.1 slot = slotOf state slot) := by
  obtain ⟨noOvershoot, complementSmall, complementLow, complementHigh, _⟩ :=
    quiet_entry state features fits slots
  refine second_loop_slots (fun _ words => SlotQuiet criterion words ∧
      numerical32 words.z ≤ numerical32 (decayedBound criterion))
    (fun _ words => SlotQuiet criterion words) (fun word => word.isZero = true)
    (StepSizeRails.ofConfig (criterion.config .control)) state features .zero ?_ sameRails
    (by decide) (fun slot _ => slots slot)
  intro current vd idx _ acc pre
  simp only [noOvershoot, Bool.false_eq_true, ite_false]
  obtain ⟨words, accumulator⟩ := quiet_second current idx _ vd pre.1.beta
  rw [words, accumulator]
  obtain ⟨quiet, decayed⟩ := pre
  have zs : Small (slotOf current idx).z :=
    small_between quiet.zFinite small_zero (small_bound criterion)
      (by rw [zero_value]; exact quiet.zLow) quiet.zHigh
  have trace := laid_trace criterion zs quiet.zLow decayed complementSmall complementLow
    complementHigh
  have dutch := laid_dutch quiet.zBarFinite quiet.zBarLow quiet.zBarHigh complementSmall
    complementLow complementHigh
  have laidSmall : Small ((slotOf current idx).z.add (stepWord.mul (Binary32.one.sub
      (Binary32.sumFrom .zero
        (features.indices.map fun idx => (state.transient.z.get idx).value))))) :=
    small_between trace.1 small_zero (small_bound criterion)
      (by rw [zero_value]; exact le_trans trace.2.1 trace.2.2.1) trace.2.2.2
  have difference := (sub_small laidSmall small_step).1
  refine ⟨slotQuiet_mk_vec quiet.weight quiet.beta quiet.deltaWeight quiet.h quiet.hOld ?_ ?_
    (by decide : stepWord.Finite) dutch.1 dutch.2.1 dutch.2.2 trace.1
    (le_trans trace.2.1 trace.2.2.1) trace.2.2.2 (fun _ => rfl) (Or.inr rfl),
    zeroWord_add acc quiet.deltaWeight⟩
  · exact zeroWord_sub (zeroWord_sub quiet.h (zeroWord_mul_finite quiet.hOld difference))
      (zeroWord_mul_finite quiet.h (by decide))
  · exact zeroWord_add quiet.p quiet.h

theorem rowQuiet_after {actions : Nat}
    (first final : NumericState (criterion.config .control) dimension)
    (history : List (Laid dimension actions)) (row : Action actions) (step : Laid dimension actions)
    (sameRails : final.rails = StepSizeRails.ofConfig (criterion.config .control))
    (kept : ∀ slot ∈ first.transient.eligible, Kept criterion history row slot (slotOf first slot))
    (cleared : ∀ slot, slot ∉ first.transient.eligible → Cleared criterion (slotOf first slot))
    (laid : ∀ slot, step.Lays row slot → SlotQuiet criterion (slotOf final slot))
    (frame : ∀ slot, ¬step.Lays row slot → slotOf final slot = slotOf first slot ∧
      (slot ∈ final.transient.eligible ↔ slot ∈ first.transient.eligible)) :
    RowQuiet criterion final (history ++ [step]) row := by
  have firstQuiet : ∀ slot, SlotQuiet criterion (slotOf first slot) := fun slot =>
    if member : slot ∈ first.transient.eligible then (kept slot member).quiet
    else (cleared slot member).quiet
  refine ⟨sameRails, fun slot => ?_, fun slot j unlaid => ?_⟩
  · by_cases lays : step.Lays row slot
    · exact laid slot lays
    · rw [(frame slot lays).1]
      exact firstQuiet slot
  · cases j with
    | zero =>
      have quiet : SlotQuiet criterion (slotOf final slot) := by
        by_cases lays : step.Lays row slot
        · exact laid slot lays
        · rw [(frame slot lays).1]
          exact firstQuiet slot
      refine ⟨quiet.zHigh, fun below => False.elim (not_lt_of_ge below (prune_below criterion))⟩
    | succ j =>
      obtain ⟨lays, earlier⟩ := (notLaid_snoc history step row slot j).mp unlaid
      obtain ⟨same, member⟩ := frame slot lays
      rw [same]
      by_cases eligible : slot ∈ first.transient.eligible
      · have bound := (kept slot eligible).trace j earlier
        exact ⟨bound.1, fun below => False.elim (not_lt_of_ge below bound.2)⟩
      · have zero := (cleared slot eligible).zero
        refine ⟨?_, fun _ => fun inside => eligible (member.mp inside)⟩
        rw [zero, zero_value]
        exact (chain_facts criterion (j + 1)).2.1

end Quiet

section QuietController

open AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentLearner AcornVerif.CurrentPreReward
open SwiftTd (ActiveSet)

variable {criterion : Criterion} {dimension : Dimension} {actions : Nat}

structure CtrlQuiet (criterion : Criterion)
    (controller : Controller (criterion.config .control) dimension actions)
    (history : List (Laid dimension actions)) : Prop where
  vOld : controller.vOld.isZero = true
  vDelta : controller.vDelta.isZero = true
  restart : controller.restartPending = false
  rows : ∀ row, RowQuiet criterion (controller.learners.get row).state history row

theorem ctrlQuiet_initial :
    CtrlQuiet criterion (Controller.initial (criterion.config .control) dimension actions) [] := by
  rw [Controller.initial_def]
  refine ⟨(by decide : Binary32.zero.isZero = true), (by decide : Binary32.zero.isZero = true), rfl,
    fun row => ?_⟩
  have state : (Vector.ofFn (n := actions) fun _ =>
      Managed.initial (criterion.config .control) dimension).get row =
      Managed.initial (criterion.config .control) dimension := by
    rw [vec_get, Vector.getElem_ofFn]
  rw [state, Managed.initial_state]
  have cleared : ∀ slot, registers (NumericState.initial (criterion.config .control) dimension)
      slot = Vector.replicate 9 .zero := fun slot => (initial_core).1 slot (by
        change slot ∉ (TransientState.zero dimension).eligible
        rw [TransientState.zero_def]; exact Array.not_mem_empty _)
  have quiet : ∀ slot, SlotQuiet criterion
      (slotOf (NumericState.initial (criterion.config .control) dimension) slot) := by
    intro slot
    apply slotQuiet_cleared _ _ (cleared slot)
    · change ((Vector.replicate _ (Weight.project _ .zero)).get slot).value.isZero = true
      rw [get_replicate_vec, Weight.project_zero]
      decide
    · change ((Vector.replicate _ (StepSizeRails.ofConfig _).initial).get slot).value = _
      rw [get_replicate_vec, rails_initial_value]
  refine ⟨rfl, quiet, fun slot j _ => ⟨?_, fun _ inside => ?_⟩⟩
  · rw [slotOf_z, registers_zero_trace _ slot (cleared slot), zero_value]
    exact (chain_facts criterion j).2.1
  · change slot ∈ (TransientState.zero dimension).eligible at inside
    rw [TransientState.zero_def] at inside
    exact Array.not_mem_empty _ inside

theorem ctrlQuiet_predict {history : List (Laid dimension actions)}
    {controller : Controller (criterion.config .control) dimension actions}
    (quiet : CtrlQuiet criterion controller history) (features : ActiveSet dimension)
    (row : Fin actions) : ((controller.predictAll features).get row).isZero = true := by
  rw [Controller.predictAll_def, get_map_vec, NumericState.linearPrediction_eq_sumFrom,
    Binary32.sumFrom_def]
  apply zeroWord_foldlAdd _ _ (by decide)
  intro value held
  obtain ⟨slot, _, rfl⟩ := List.mem_map.mp held
  exact ((quiet.rows row).slots slot).weight

theorem quiet_step_row {history : List (Laid dimension actions)}
    {controller : Controller (criterion.config .control) dimension actions}
    (quiet : CtrlQuiet criterion controller history) (features : ActiveSet dimension)
    (action : Action actions) :
    ∃ δ : Binary32, δ.isZero = true ∧ ∀ row : Fin actions,
      ((controller.step features action .zero).1.learners.get row).state =
        if action = row then
          (((controller.learners.get row).state.learnFirstLoop (criterion.config .control) δ
            controller.vDelta (decayOf criterion)).learnSecondLoop (criterion.config .control)
            features .zero).1
        else (controller.learners.get row).state.learnFirstLoop (criterion.config .control) δ
          controller.vDelta (decayOf criterion) := by
  have lag := ctrlQuiet_predict quiet features action
  have gamma : (criterion.config .control).rule.gamma.Finite := by cases criterion <;> decide
  refine ⟨_, zeroWord_sub (zeroWord_add (by decide : Binary32.zero.isZero = true)
    (finite_mul_zero gamma lag)) quiet.vOld, fun row => ?_⟩
  have decay : (criterion.config .control).rule.gamma.mul (criterion.config .control).lambda =
      decayOf criterion := rfl
  rw [step_eq, decay, creditStep_row, credit_state, quiet.restart]
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem ctrlQuiet_step {history : List (Laid dimension actions)}
    {controller : Controller (criterion.config .control) dimension actions}
    (quiet : CtrlQuiet criterion controller history) (features : ActiveSet dimension)
    (action : Action actions) {reward : Binary32} (hr : reward.isZero = true)
    (fits : features.indices.length ≤ 1999) :
    CtrlQuiet criterion (controller.step features action reward).1
      (history ++ [⟨features, action⟩]) := by
  rw [step_eq]
  have lag := ctrlQuiet_predict quiet features action
  have gamma : (criterion.config .control).rule.gamma.Finite := by cases criterion <;> decide
  have delta := zeroWord_sub (zeroWord_add hr (finite_mul_zero gamma lag)) quiet.vOld
  generalize ((reward.add ((criterion.config .control).rule.gamma.mul
    ((controller.predictAll features).get action))).sub controller.vOld) = δ at delta ⊢
  generalize (controller.predictAll features).get action = lagWord at lag ⊢
  have decay : (criterion.config .control).rule.gamma.mul (criterion.config .control).lambda =
      decayOf criterion := rfl
  rw [decay]
  have credited : ∀ row, ((controller.learners.get row).credit δ controller.vDelta
      (decayOf criterion) controller.restartPending).val.state =
      (controller.learners.get row).state.learnFirstLoop (criterion.config .control) δ
        controller.vDelta (decayOf criterion) := fun row => by
    rw [credit_state, quiet.restart]
    rfl
  have first := fun row => quiet_first_loop (controller.learners.get row).state history row
    (quiet.rows row) (row_unique controller row) (row_supported controller row) delta quiet.vDelta
  have entry := quiet_first_entry (controller.learners.get action).state history action
    (quiet.rows action) (row_unique controller action) (row_supported controller action) delta
    quiet.vDelta
  have second := quiet_second_loop _ features fits (first action).1 entry
  obtain ⟨vOld, vDelta, restart⟩ := creditStep_lags controller features action lagWord δ
    (decayOf criterion)
  refine ⟨by rw [vOld]; exact lag, by rw [vDelta, credited]; exact second.2.1, restart,
    fun row => ?_⟩
  rw [creditStep_row, credited]
  split
  · rename_i taken
    subst taken
    refine rowQuiet_after _ _ history action ⟨features, action⟩ second.1 (first action).2.1
      (first action).2.2 (fun slot lays => second.2.2.1 slot lays.2) (fun slot lays => ?_)
    have unlisted : slot ∉ features.indices := fun member => lays ⟨rfl, member⟩
    refine ⟨second.2.2.2 slot unlisted, ?_⟩
    rw [← Array.mem_toList_iff, ← Array.mem_toList_iff, second_loop_eligible]
    simp only [List.mem_append, List.mem_filter, unlisted, false_and, or_false]
  · rename_i other
    exact rowQuiet_after _ _ history row ⟨features, action⟩ (first row).1 (first row).2.1
      (first row).2.2 (fun _ lays => absurd lays.1 other) (fun _ _ => ⟨rfl, Iff.rfl⟩)

theorem retire_other {cfg : Acorn.Config} (state : NumericState cfg dimension)
    (feature slot : FeatIdx dimension) (different : feature ≠ slot) :
    slotOf (state.retireIndex feature) slot = slotOf state slot := by
  have distinct : feature.val ≠ slot.val := fun equal => different (Fin.ext equal)
  rw [NumericState.retireIndex_def]
  dsimp only
  have hTail : ∀ (s : NumericState cfg dimension)
      (v : LogStepSize (s.clearFeatureRegisters feature).rails),
      slotOf (((s.clearFeatureRegisters feature).writeWeight feature .zero).writeBetaValue
        feature v) slot = slotOf s slot := fun s v => by
    have hC := slotOf_clear_other s feature slot different
    dsimp only [slotOf, NumericState.writeBetaValue, NumericState.writeWeight]
    rw [vector_get, vector_get, Vector.getElem_set_ne _ _ distinct,
      Vector.getElem_set_ne _ _ distinct, ← vector_get, ← vector_get]
    exact hC
  exact (hTail _ _).trans (by split <;> rfl)

theorem retire_rails {cfg : Acorn.Config} (state : NumericState cfg dimension)
    (feature : FeatIdx dimension) : (state.retireIndex feature).rails = state.rails := by
  rw [NumericState.retireIndex_def]
  dsimp only
  change ((match found : state.transient.eligible.findIdx? (· == feature) with
    | some pos => state.removeEligibleAt pos (Array.findIdx?_eq_some_iff_getElem.mp found).1
    | none => state).clearFeatureRegisters feature).rails = state.rails
  rw [clear_rails]
  split <;> rfl

theorem retire_eligible {cfg : Acorn.Config} (state : NumericState cfg dimension)
    (feature slot : FeatIdx dimension)
    (member : slot ∈ (state.retireIndex feature).transient.eligible) :
    slot ∈ state.transient.eligible := by
  rw [NumericState.retireIndex_def] at member
  split at member
  · exact swap_remove_subset _ _ _ _ member
  · exact member

theorem rowQuiet_retire (state : NumericState (criterion.config .control) dimension)
    (history : List (Laid dimension actions)) (row : Action actions)
    (quiet : RowQuiet criterion state history row) (feature : FeatIdx dimension) :
    RowQuiet criterion (state.retireIndex feature) history row := by
  have fresh := retire_registers state feature
  have retiredQuiet : SlotQuiet criterion (slotOf (state.retireIndex feature) feature) := by
    apply slotQuiet_cleared _ _ fresh.1
    · rw [slotOf_weight, fresh.2.1]; decide
    · rw [slotOf_beta, fresh.2.2.1, quiet.rails, rails_initial_value]
  refine ⟨(retire_rails state feature).trans quiet.rails, fun slot => ?_, fun slot j unlaid => ?_⟩
  · by_cases same : feature = slot
    · subst same; exact retiredQuiet
    · rw [retire_other state feature slot same]; exact quiet.slots slot
  · refine ⟨?_, fun below member => (quiet.trace slot j unlaid).2 below
      (retire_eligible state feature slot member)⟩
    by_cases same : feature = slot
    · subst same
      rw [slotOf_z, registers_zero_trace _ feature fresh.1, zero_value]
      exact (chain_facts criterion j).2.1
    · rw [retire_other state feature slot same]
      exact (quiet.trace slot j unlaid).1

theorem ctrlQuiet_retire {history : List (Laid dimension actions)}
    {controller : Controller (criterion.config .control) dimension actions}
    (quiet : CtrlQuiet criterion controller history) (feature : FeatIdx dimension) :
    CtrlQuiet criterion (controller.retire feature) history := by
  have lags : (controller.retire feature).vOld = controller.vOld ∧
      (controller.retire feature).vDelta = controller.vDelta ∧
      (controller.retire feature).restartPending = controller.restartPending := by
    rw [Controller.retire_def]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨lags.1 ▸ quiet.vOld, lags.2.1 ▸ quiet.vDelta, lags.2.2 ▸ quiet.restart, fun row => ?_⟩
  rw [(retire_row controller feature row).1]
  exact rowQuiet_retire _ history row (quiet.rows row) feature

theorem ctrlQuiet_dormant {history : List (Laid dimension actions)}
    {controller : Controller (criterion.config .control) dimension actions}
    (quiet : CtrlQuiet criterion controller history) (row : Action actions)
    (slot : FeatIdx dimension) (unlaid : notLaid history row slot (creditReach criterion)) :
    Dormant controller row slot :=
  ⟨(quiet.rows row).trace slot _ unlaid |>.2 (reach_pruned criterion),
    ((quiet.rows row).slots slot).weight⟩

end QuietController

section Moves

open AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.CurrentBackupBounds
open AcornVerif.CurrentLearner AcornVerif.CurrentPreReward
open SwiftTd (ActiveSet)

variable {criterion : Criterion} {dimension : Dimension} {actions : Nat}

def lowChain (criterion : Criterion) : Nat → Binary32
  | 0 => stepWord.mul (Binary32.one.sub (partialBound criterion))
  | i + 1 => (lowChain criterion i).mul (decayOf criterion)

private theorem lowChain_zero_eq (criterion : Criterion) :
    lowChain criterion 0 = match criterion with
      | .discounted => ⟨0x36d75f75⟩
      | .differential => ⟨0x362793e1⟩ := by
  dsimp only [lowChain]
  rw [one_sub_partialBound_eq]
  cases criterion <;> decide +kernel

private theorem lowChain_eight_eq (criterion : Criterion) :
    lowChain criterion 8 = match criterion with
      | .discounted => ⟨0x362b18d7⟩
      | .differential => ⟨0x359045fa⟩ := by
  dsimp only [lowChain]
  change ((((((((lowChain criterion 0).mul (decayOf criterion)).mul (decayOf criterion)).mul
    (decayOf criterion)).mul (decayOf criterion)).mul (decayOf criterion)).mul
    (decayOf criterion)).mul (decayOf criterion)).mul (decayOf criterion) = _
  rw [lowChain_zero_eq, decay_eq]
  cases criterion <;> decide +kernel

theorem low_above (criterion : Criterion) : pruneWord.key < (lowChain criterion 80).key := by
  have h0Small : Small (lowChain criterion 0) := by
    rw [lowChain_zero_eq]; exact small_named (by cases criterion <;> decide)
  have h0Nonneg : 0 ≤ numerical32 (lowChain criterion 0) := by
    rw [← zero_value, lowChain_zero_eq]
    exact num_le (by decide) (by cases criterion <;> decide) (by cases criterion <;> decide)
  have hFin : (lowChain criterion 80).Finite :=
    (mul_chain_facts (f := lowChain criterion) h0Small h0Nonneg (small_decay criterion)
      (decay_nonneg criterion) (decay_le_one criterion) (fun _ => rfl) 80).1.1
  refine (numerical32_strict_order _ _ (by decide) hFin).mp ?_
  cases criterion
  · have hC : (0 : ℚ) ≤ 89 / 100 ∧ (89 / 100 : ℚ) < 1 ∧
        (89 / 100 : ℚ) ≤ 14948499 * (2 : ℚ) ^ (-24 : Int) * (1 - 1 / 8388608) ∧
        (0 : ℚ) ≤ 393 / 1000 ∧ (393 / 1000 : ℚ) ≤ (89 / 100 : ℚ) ^ 8 ∧
        (0 : ℚ) ≤ 1 - 89 / 100 ∧
        9007202 * (2 : ℚ) ^ (-54 : Int) <
          (393 / 1000 : ℚ) ^ 10 * (14114677 * (2 : ℚ) ^ (-41 : Int)) -
            (1 / (2 : ℚ) ^ 64) / (1 - 89 / 100) := by
      norm_num
    have hLo := mul_chain_lower (f := lowChain .discounted) (r := 89 / 100) h0Small h0Nonneg
      (small_decay .discounted) (decay_nonneg .discounted) (decay_le_one .discounted)
      (fun _ => rfl) hC.1 hC.2.1 (by rw [decay_exact_value]; exact hC.2.2.1) 80
    refine lt_of_lt_of_le ?_ hLo
    have hPow : (393 / 1000 : ℚ) ^ 10 ≤ (89 / 100 : ℚ) ^ 80 := by
      rw [show (80 : Nat) = 8 * 10 from rfl, pow_mul]
      exact pow_le_pow_left₀ hC.2.2.2.1 hC.2.2.2.2.1 10
    have hStart : numerical32 (lowChain .discounted 0) = 14114677 * (2 : ℚ) ^ (-41 : Int) := by
      rw [lowChain_zero_eq]
      change (1 : ℚ) * 14114677 * (2 : ℚ) ^ (-41 : Int) = _; rw [one_mul]
    have hStep := mul_le_mul_of_nonneg_right hPow h0Nonneg
    rw [hStart] at hStep ⊢
    rw [prune_exact_value]
    have hSmallErr : (1 / (2 : ℚ) ^ 150) / (1 - 89 / 100) ≤
        (1 / (2 : ℚ) ^ 64) / (1 - 89 / 100) :=
      div_le_div_of_nonneg_right inv_pow150_le hC.2.2.2.2.2.1
    exact lt_of_lt_of_le hC.2.2.2.2.2.2 (sub_le_sub hStep hSmallErr)
  · have hC : (0 : ℚ) ≤ 8999 / 10000 ∧ (8999 / 10000 : ℚ) < 1 ∧
        (8999 / 10000 : ℚ) ≤ 15099494 * (2 : ℚ) ^ (-24 : Int) * (1 - 1 / 8388608) ∧
        (0 : ℚ) ≤ 43 / 100 ∧ (43 / 100 : ℚ) ≤ (8999 / 10000 : ℚ) ^ 8 ∧
        (0 : ℚ) ≤ 1 - 8999 / 10000 ∧
        9007202 * (2 : ℚ) ^ (-54 : Int) <
          (43 / 100 : ℚ) ^ 10 * (10982369 * (2 : ℚ) ^ (-42 : Int)) -
            (1 / (2 : ℚ) ^ 64) / (1 - 8999 / 10000) := by
      norm_num
    have hLo := mul_chain_lower (f := lowChain .differential) (r := 8999 / 10000) h0Small h0Nonneg
      (small_decay .differential) (decay_nonneg .differential) (decay_le_one .differential)
      (fun _ => rfl) hC.1 hC.2.1 (by rw [decay_exact_value]; exact hC.2.2.1) 80
    refine lt_of_lt_of_le ?_ hLo
    have hPow : (43 / 100 : ℚ) ^ 10 ≤ (8999 / 10000 : ℚ) ^ 80 := by
      rw [show (80 : Nat) = 8 * 10 from rfl, pow_mul]
      exact pow_le_pow_left₀ hC.2.2.2.1 hC.2.2.2.2.1 10
    have hStart : numerical32 (lowChain .differential 0) = 10982369 * (2 : ℚ) ^ (-42 : Int) := by
      rw [lowChain_zero_eq]
      change (1 : ℚ) * 10982369 * (2 : ℚ) ^ (-42 : Int) = _; rw [one_mul]
    have hStep := mul_le_mul_of_nonneg_right hPow h0Nonneg
    rw [hStart] at hStep ⊢
    rw [prune_exact_value]
    have hSmallErr : (1 / (2 : ℚ) ^ 150) / (1 - 8999 / 10000) ≤
        (1 / (2 : ℚ) ^ 64) / (1 - 8999 / 10000) :=
      div_le_div_of_nonneg_right inv_pow150_le hC.2.2.2.2.2.1
    exact lt_of_lt_of_le hC.2.2.2.2.2.2 (sub_le_sub hStep hSmallErr)

theorem lowChain_facts (criterion : Criterion) (i : Nat) :
    Small (lowChain criterion i) ∧ 0 ≤ numerical32 (lowChain criterion i) ∧
      numerical32 (lowChain criterion i) ≤ numerical32 (lowChain criterion 0) := by
  induction i with
  | zero =>
    have small : Small (lowChain criterion 0) := by
      rw [lowChain_zero_eq]; exact small_named (by cases criterion <;> decide)
    refine ⟨small, ?_, le_rfl⟩
    rw [← zero_value, lowChain_zero_eq]
    exact num_le (by decide) (by cases criterion <;> decide) (by cases criterion <;> decide)
  | succ i ih =>
    have product := mul_small ih.1 (small_decay criterion)
    have lower := mul_nonneg' ih.1 (small_decay criterion) ih.2.1 (decay_nonneg criterion)
    have upper := mul_le_self ih.1 (small_decay criterion) ih.2.1 (decay_le_one criterion)
    exact ⟨small_between product.1 small_zero ih.1 (by rw [zero_value]; exact lower) upper,
      lower, le_trans upper ih.2.2⟩

theorem lowChain_antitone (criterion : Criterion) (i k : Nat) :
    numerical32 (lowChain criterion (i + k)) ≤ numerical32 (lowChain criterion i) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have facts := lowChain_facts criterion (i + k)
    exact le_trans (mul_le_self facts.1 (small_decay criterion) facts.2.1 (decay_le_one criterion))
      ih

theorem lowChain_above (criterion : Criterion) (i : Nat) (near : i ≤ 80) :
    numerical32 pruneWord < numerical32 (lowChain criterion i) := by
  have far := lowChain_antitone criterion i (80 - i)
  rw [Nat.add_sub_of_le near] at far
  have above := (numerical32_strict_order _ _ (by decide)
    (lowChain_facts criterion 80).1.1).mpr (low_above criterion)
  exact lt_of_lt_of_le above far

theorem lowChain_positive (criterion : Criterion) (i : Nat) (near : i ≤ 80) :
    0 < numerical32 (lowChain criterion i) :=
  lt_of_le_of_lt prune_nonneg (lowChain_above criterion i near)

theorem low_above_tie (criterion : Criterion) : tieWindow.key < (lowChain criterion 8).key := by
  rw [lowChain_eight_eq]
  cases criterion <;> decide

theorem lowChain_above_tie (criterion : Criterion) (i : Nat) (near : i ≤ 8) :
    numerical32 tieWindow < numerical32 (lowChain criterion i) := by
  have far := lowChain_antitone criterion i (8 - i)
  rw [Nat.add_sub_of_le near] at far
  have above := (numerical32_strict_order _ _ (by decide)
    (lowChain_facts criterion 8).1.1).mpr (low_above_tie criterion)
  exact lt_of_lt_of_le above far

theorem low_clears_tie (criterion : Criterion) :
    0 < numerical32 ((lowChain criterion 8).sub tieWindow) := by
  have key : Binary32.zero.key < ((lowChain criterion 8).sub tieWindow).key := by
    rw [lowChain_eight_eq]
    cases criterion <;> decide +kernel
  rw [← zero_value]
  exact (numerical32_strict_order _ _ (by decide)
    (sub_small (lowChain_facts criterion 8).1 small_tie).1).mpr key

def Recent (controller : Controller (criterion.config .control) dimension actions)
    (row : Fin actions) (slot : FeatIdx dimension) (lower : Binary32) : Prop :=
  slot ∈ (controller.learners.get row).state.transient.eligible ∧
    numerical32 lower ≤ numerical32 (slotOf (controller.learners.get row).state slot).z

theorem recent_first_loop {history : List (Laid dimension actions)} {row : Action actions}
    (state : NumericState (criterion.config .control) dimension)
    (quiet : RowQuiet criterion state history row)
    (unique : state.transient.eligible.toList.Nodup)
    {delta vDelta : Binary32} (hd : delta.isZero = true) (hv : vDelta.isZero = true)
    (slot : FeatIdx dimension) (lower : Binary32) (lowerSmall : Small lower)
    (lowerNonneg : 0 ≤ numerical32 lower)
    (eligible : slot ∈ state.transient.eligible)
    (bound : numerical32 lower ≤ numerical32 (slotOf state slot).z)
    (above : numerical32 pruneWord < numerical32 (lower.mul (decayOf criterion))) :
    let next := state.learnFirstLoop (criterion.config .control) delta vDelta (decayOf criterion)
    slot ∈ next.transient.eligible ∧
      numerical32 (lower.mul (decayOf criterion)) ≤ numerical32 (slotOf next slot).z := by
  have result := first_loop_slots
    (fun idx words => idx = slot →
      SlotQuiet criterion words ∧ numerical32 lower ≤ numerical32 words.z)
    (fun idx words => idx = slot →
      numerical32 (lower.mul (decayOf criterion)) ≤ numerical32 words.z)
    (fun idx _ => idx ≠ slot) delta vDelta (decayOf criterion)
    (StepSizeRails.ofConfig (criterion.config .control)) ?_ state quiet.rails unique
    (fun idx _ same => by subst same; exact ⟨quiet.slots idx, bound⟩)
    (fun idx absent same => absent (same ▸ eligible))
  · exact ⟨by_contra fun absent => result.2.2.2 slot absent rfl, result.2.2.1 slot (by_contra
      fun absent => result.2.2.2 slot absent rfl) rfl⟩
  · intro current idx sameRails pre
    by_cases same : idx = slot
    · subst same
      obtain ⟨words, low⟩ := pre rfl
      obtain ⟨_, _, z, _, _, lastAlpha, _, _, _, _, _, prune⟩ :=
        quiet_first current idx sameRails hd hv words
      have zSmall : Small (slotOf current idx).z :=
        small_between words.zFinite small_zero (small_bound criterion)
          (by rw [zero_value]; exact words.zLow) words.zHigh
      have decayed := mul_mono lowerSmall (small_decay criterion) zSmall (small_decay criterion)
        lowerNonneg (decay_nonneg criterion) low le_rfl
      have nonzero : (slotOf current idx).z.isZero = false := by
        apply Bool.eq_false_iff.mpr
        intro zero
        have zeroRead := zero_reads zero
        have lowered := mul_le_self lowerSmall (small_decay criterion) lowerNonneg
          (decay_le_one criterion)
        exact not_lt_of_ge (le_trans lowered (le_trans low zeroRead.le))
          (lt_of_le_of_lt prune_nonneg above)
      have threshold := words.reference nonzero
      have keep : (current.firstLoopElement idx delta vDelta (decayOf criterion)).2 = false := by
        rw [prune, threshold, prune_eq, finite_lessOrEqual _ _ (mul_small zSmall
          (small_decay criterion)).1 (by decide)]
        exact decide_eq_false (not_le_of_gt (lt_of_lt_of_le above decayed))
      refine ⟨fun pruned => absurd (keep ▸ pruned) (by decide), fun _ _ => ?_⟩
      rw [z]
      exact decayed
    · exact ⟨fun _ => same, fun _ equal => absurd equal same⟩

theorem laid_lower (state : NumericState (criterion.config .control) dimension)
    (features : ActiveSet dimension) (fits : features.indices.length ≤ 1900)
    (sameRails : state.rails = StepSizeRails.ofConfig (criterion.config .control))
    (slots : ∀ slot, SlotQuiet criterion (slotOf state slot) ∧
      numerical32 (slotOf state slot).z ≤ numerical32 (decayedBound criterion))
    (slot : FeatIdx dimension) (held : slot ∈ features.indices) :
    numerical32 (lowChain criterion 0) ≤
      numerical32 (slotOf (state.learnSecondLoop (criterion.config .control) features .zero).1
        slot).z := by
  obtain ⟨noOvershoot, complementSmall, complementLow, complementHigh, short⟩ :=
    quiet_entry state features (by omega) slots
  have result := second_loop_slots (fun _ words => SlotQuiet criterion words ∧
      numerical32 words.z ≤ numerical32 (decayedBound criterion))
    (fun idx words => idx = slot → numerical32 (lowChain criterion 0) ≤ numerical32 words.z)
    (fun _ => True) (StepSizeRails.ofConfig (criterion.config .control)) state features .zero ?_
    sameRails trivial (fun idx _ => slots idx)
  · exact result.2.2.1 slot held rfl
  intro current vd idx _ _ pre
  simp only [noOvershoot, Bool.false_eq_true, ite_false]
  obtain ⟨words, _⟩ := quiet_second current idx _ vd pre.1.beta
  rw [words]
  refine ⟨fun _ => ?_, trivial⟩
  obtain ⟨quiet, decayed⟩ := pre
  have zs : Small (slotOf current idx).z :=
    small_between quiet.zFinite small_zero (small_bound criterion)
      (by rw [zero_value]; exact quiet.zLow) quiet.zHigh
  have trace := laid_trace criterion zs quiet.zLow decayed complementSmall complementLow
    complementHigh
  have least := mul_mono_right small_step
    (by rw [one_sub_partialBound_eq]; exact small_named (by cases criterion <;> decide))
    complementSmall step_nonneg (short fits)
  exact le_trans least trace.2.2.1

theorem recent_laid {history : List (Laid dimension actions)}
    {controller : Controller (criterion.config .control) dimension actions}
    (quiet : CtrlQuiet criterion controller history) (features : ActiveSet dimension)
    (row : Action actions) (fits : features.indices.length ≤ 1900) (slot : FeatIdx dimension)
    (held : slot ∈ features.indices) :
    Recent (controller.step features row .zero).1 row slot (lowChain criterion 0) := by
  unfold Recent
  obtain ⟨δ, delta, stepped⟩ := quiet_step_row quiet features row
  rw [stepped row]
  simp only [↓reduceIte]
  have first := quiet_first_loop (controller.learners.get row).state history row (quiet.rows row)
    (row_unique controller row) (row_supported controller row) delta quiet.vDelta
  have entry := quiet_first_entry (controller.learners.get row).state history row
    (quiet.rows row) (row_unique controller row) (row_supported controller row) delta
    quiet.vDelta
  refine ⟨?_, laid_lower _ features fits first.1 entry slot held⟩
  rw [← Array.mem_toList_iff, second_loop_eligible]
  by_cases zero : (((controller.learners.get row).state.learnFirstLoop (criterion.config .control)
      δ controller.vDelta (decayOf criterion)).transient.z.get slot).value.isZero
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨held, zero⟩)
  · apply List.mem_append_left
    rw [Array.mem_toList_iff]
    by_contra absent
    have cleared := (first.2.2 slot absent).zero
    rw [slotOf_z] at cleared
    rw [cleared] at zero
    exact zero (by decide)

theorem second_loop_weights {cfg : Acorn.Config} (state : NumericState cfg dimension)
    (features : ActiveSet dimension) (vd : Binary32) :
    (state.learnSecondLoop cfg features vd).1.weights = state.weights := by
  rw [NumericState.learnSecondLoop_eq_sumFrom]
  dsimp only
  generalize Binary32.sumFrom .zero (features.indices.map fun idx => (state.beta.get idx).alpha) =
    rate
  generalize Binary32.sumFrom .zero (features.indices.map fun idx =>
    (state.transient.z.get idx).value) = total
  induction features.indices generalizing state vd with
  | nil => rfl
  | cons head rest ih =>
    rw [List.foldl_cons]
    refine (ih _ _).trans ?_
    cases cfg.eta.less rate <;> rfl

theorem recent_after {history : List (Laid dimension actions)}
    {controller : Controller (criterion.config .control) dimension actions}
    (quiet : CtrlQuiet criterion controller history) (features : ActiveSet dimension)
    (action : Action actions) (fits : features.indices.length ≤ 1999) (row : Action actions)
    (slot : FeatIdx dimension) (lower : Binary32) (lowerSmall : Small lower)
    (lowerNonneg : 0 ≤ numerical32 lower) (recent : Recent controller row slot lower)
    (above : numerical32 pruneWord < numerical32 (lower.mul (decayOf criterion))) :
    Recent (controller.step features action .zero).1 row slot (lower.mul (decayOf criterion)) := by
  unfold Recent
  obtain ⟨δ, delta, stepped⟩ := quiet_step_row quiet features action
  rw [stepped row]
  have kept := recent_first_loop (controller.learners.get row).state (quiet.rows row)
    (row_unique controller row) delta quiet.vDelta slot lower lowerSmall lowerNonneg recent.1
    recent.2 above
  split
  · rename_i taken
    subst taken
    have first := quiet_first_loop (controller.learners.get action).state history action
      (quiet.rows action) (row_unique controller action) (row_supported controller action) delta
      quiet.vDelta
    have entry := quiet_first_entry (controller.learners.get action).state history action
      (quiet.rows action) (row_unique controller action) (row_supported controller action) delta
      quiet.vDelta
    refine ⟨?_, ?_⟩
    · rw [← Array.mem_toList_iff, second_loop_eligible]
      exact List.mem_append_left _ (Array.mem_toList_iff.mpr kept.1)
    · obtain ⟨noOvershoot, complementSmall, complementLow, complementHigh, _⟩ :=
        quiet_entry _ features fits entry
      have result := second_loop_slots (fun idx words => (SlotQuiet criterion words ∧
          numerical32 words.z ≤ numerical32 (decayedBound criterion)) ∧
          (idx = slot → numerical32 (lower.mul (decayOf criterion)) ≤ numerical32 words.z))
        (fun idx words => idx = slot →
          numerical32 (lower.mul (decayOf criterion)) ≤ numerical32 words.z)
        (fun _ => True) (StepSizeRails.ofConfig (criterion.config .control)) _ features .zero ?_
        first.1 trivial (fun idx _ => ⟨entry idx, fun same => by subst same; exact kept.2⟩)
      · by_cases held : slot ∈ features.indices
        · exact result.2.2.1 slot held rfl
        · rw [result.2.2.2 slot held]
          exact kept.2
      intro current vd idx _ _ pre
      simp only [noOvershoot, Bool.false_eq_true, ite_false]
      obtain ⟨words, _⟩ := quiet_second current idx _ vd pre.1.1.beta
      rw [words]
      refine ⟨fun same => ?_, trivial⟩
      obtain ⟨⟨quietSlot, decayed⟩, low⟩ := pre
      have zs : Small (slotOf current idx).z :=
        small_between quietSlot.zFinite small_zero (small_bound criterion)
          (by rw [zero_value]; exact quietSlot.zLow) quietSlot.zHigh
      have trace := laid_trace criterion zs quietSlot.zLow decayed complementSmall complementLow
        complementHigh
      have increment : Small (stepWord.mul (Binary32.one.sub (Binary32.sumFrom .zero
          (features.indices.map fun idx => (((controller.learners.get action).state.learnFirstLoop
            (criterion.config .control) δ controller.vDelta
            (decayOf criterion)).transient.z.get idx).value)))) :=
        small_between (mul_small small_step complementSmall).1 small_zero small_step
          (by rw [zero_value]; exact trace.2.1)
          (by
            have := mul_mono_right small_step complementSmall small_one step_nonneg
              (by rw [one_value]; exact complementHigh)
            rwa [step_mul_one_eq] at this)
      exact le_trans (low same) (le_add_right zs increment trace.2.1)
  · exact kept

theorem first_element_weight {cfg : Acorn.Config} (state : NumericState cfg dimension)
    (idx : FeatIdx dimension) (delta vDelta decay : Binary32) :
    (slotOf (state.firstLoopElement idx delta vDelta decay).1 idx).weight =
      (Weight.project cfg.rule ((slotOf state idx).weight.add
        ((delta.mul (slotOf state idx).z).sub ((slotOf state idx).zDelta.mul vDelta)))).value := by
  simp only [NumericState.firstLoopElement, slotOf_weight, slotOf_z, slotOf_zDelta, get_set_vec,
    ite_true]

theorem reward_weight_reads (rule : ValueRule) (inside : rule = criterion.rule)
    {weight z zDelta vDelta : Binary32} (hw : weight.isZero = true) (zs : Small z)
    (zh : numerical32 z ≤ numerical32 (traceBound criterion))
    (nonneg : 0 ≤ numerical32 z) (hd : zDelta.Finite) (hv : vDelta.isZero = true) :
    numerical32 (Weight.project rule
      (weight.add ((Binary32.one.mul z).sub (zDelta.mul vDelta)))).value = numerical32 z := by
  have product := mul_small small_one zs
  have same : numerical32 (Binary32.one.mul z) = numerical32 z :=
    by
      have source := product.2
      rw [one_value, one_mul] at source
      exact rounded_unique source (exact_word zs.1)
  have productSmall : Small (Binary32.one.mul z) := ⟨product.1, by rw [same]; exact zs.2⟩
  have zeroProduct := finite_mul_zero hd hv
  have difference := sub_small productSmall (zero_small zeroProduct)
  have differenceSame : numerical32 ((Binary32.one.mul z).sub (zDelta.mul vDelta)) =
      numerical32 z := by
    rw [← same]
    have source := difference.2
    rw [zero_reads zeroProduct, sub_zero] at source
    exact rounded_unique source (exact_word product.1)
  have differenceSmall : Small ((Binary32.one.mul z).sub (zDelta.mul vDelta)) :=
    ⟨difference.1, by rw [differenceSame]; exact zs.2⟩
  have sum := add_small (zero_small hw) differenceSmall
  have raw : numerical32 (weight.add ((Binary32.one.mul z).sub (zDelta.mul vDelta))) =
      numerical32 z := by
    rw [← differenceSame]
    have source := sum.2
    rw [zero_reads hw, zero_add] at source
    exact rounded_unique source (exact_word difference.1)
  have rawFinite := sum.1
  have contains : rule.domain.range.Contains
      (weight.add ((Binary32.one.mul z).sub (zDelta.mul vDelta))) := by
    refine ⟨rawFinite, ?_, ?_⟩
    · have nonnegKey :
          Binary32.zero.key ≤ (weight.add ((Binary32.one.mul z).sub (zDelta.mul vDelta))).key :=
        key_le (by decide : Binary32.zero.Finite) rawFinite (by rw [zero_value, raw]; exact nonneg)
      have lowerKey : rule.domain.range.lower.key ≤ Binary32.zero.key := by
        subst inside; cases criterion <;> decide +kernel
      exact le_trans lowerKey nonnegKey
    · have upper := key_le rawFinite (small_bound criterion).1 (by rw [raw]; exact zh)
      have boundKey : (traceBound criterion).key ≤ rule.domain.range.upper.key := by
        subst inside; cases criterion <;> decide +kernel
      exact le_trans upper boundKey
  rw [Weight.project_eq]
  change numerical32 (Binary32.project _ rule.domain.range.upper) = _
  rw [rule.domain.symmetric_project_identity _ contains]
  exact raw

theorem reward_weight (rule : ValueRule) (inside : rule = criterion.rule)
    {weight z zDelta vDelta : Binary32} (hw : weight.isZero = true) (zs : Small z)
    (zh : numerical32 z ≤ numerical32 (traceBound criterion))
    (positive : 0 < numerical32 z) (hd : zDelta.Finite) (hv : vDelta.isZero = true) :
    (Weight.project rule (weight.add ((Binary32.one.mul z).sub (zDelta.mul vDelta)))).value.isZero =
      false := by
  have reads := reward_weight_reads rule inside hw zs zh positive.le hd hv
  apply Bool.eq_false_iff.mpr
  intro zero
  rw [zero_reads zero] at reads
  exact lt_irrefl _ (reads ▸ positive)

theorem one_sub_zero {word : Binary32} (zero : word.isZero = true) :
    Binary32.one.sub word = Binary32.one := by
  rcases isZero_bits word zero with bits | bits <;>
  · obtain ⟨raw⟩ := word
    simp only at bits
    subst bits
    decide +kernel

theorem one_add_sub_zeros {first second : Binary32} (hf : first.isZero = true)
    (hs : second.isZero = true) : (Binary32.one.add first).sub second = Binary32.one := by
  have hAdd : Binary32.one.add first = Binary32.one := by
    rcases isZero_bits first hf with bf | bf <;>
    · obtain ⟨rf⟩ := first
      simp only at bf
      subst bf
      decide +kernel
  rw [hAdd]
  exact one_sub_zero hs

theorem recent_credited {history : List (Laid dimension actions)}
    {controller : Controller (criterion.config .control) dimension actions}
    (quiet : CtrlQuiet criterion controller history) (features : ActiveSet dimension)
    (action row : Action actions) (slot : FeatIdx dimension) (lower : Binary32)
    (recent : Recent controller row slot lower) (positive : 0 < numerical32 lower) :
    numerical32 lower ≤ numerical32 (((controller.step features action .one).1.learners.get
      row).state.weights.get slot).value := by
  rw [step_eq]
  have lag := ctrlQuiet_predict quiet features action
  have gamma : (criterion.config .control).rule.gamma.Finite := by cases criterion <;> decide
  rw [one_add_sub_zeros (finite_mul_zero gamma lag) quiet.vOld, creditStep_row, credit_state,
    quiet.restart]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have moved := first_loop_slots
    (fun idx words => idx = slot → SlotQuiet criterion words ∧
      numerical32 lower ≤ numerical32 words.z)
    (fun idx words => idx = slot → numerical32 lower ≤ numerical32 words.weight)
    (fun idx words => idx = slot → numerical32 lower ≤ numerical32 words.weight) Binary32.one
    controller.vDelta
    (decayOf criterion) (StepSizeRails.ofConfig (criterion.config .control)) ?_
    (controller.learners.get row).state (quiet.rows row).rails (row_unique controller row)
    (fun idx _ same => by subst same; exact ⟨(quiet.rows row).slots idx, recent.2⟩)
    (fun idx absent same => absurd (same ▸ recent.1) absent)
  · have weight : numerical32 lower ≤ numerical32 (slotOf
        ((controller.learners.get row).state.learnFirstLoop
          (criterion.config .control) Binary32.one controller.vDelta (decayOf criterion))
        slot).weight := by
      by_cases member : slot ∈ ((controller.learners.get row).state.learnFirstLoop
          (criterion.config .control) Binary32.one controller.vDelta
          (decayOf criterion)).transient.eligible
      · exact moved.2.2.1 slot member rfl
      · exact moved.2.2.2 slot member rfl
    split
    · rw [second_loop_weights]
      exact weight
    · exact weight
  · intro current idx _ pre
    have written : idx = slot → numerical32 lower ≤ numerical32
        (slotOf (current.firstLoopElement idx Binary32.one controller.vDelta
          (decayOf criterion)).1 idx).weight := by
      intro same
      subst same
      obtain ⟨words, low⟩ := pre rfl
      have zs : Small (slotOf current idx).z :=
        small_between words.zFinite small_zero (small_bound criterion)
          (by rw [zero_value]; exact words.zLow) words.zHigh
      rw [first_element_weight, reward_weight_reads (criterion.config .control).rule rfl
        words.weight zs words.zHigh (lt_of_lt_of_le positive low).le words.zDelta quiet.vDelta]
      exact low
    refine ⟨fun _ same => ?_, fun _ same => ?_⟩
    · have knowledge := clear_feature_knowledge
        (current.firstLoopElement idx Binary32.one controller.vDelta (decayOf criterion)).1 idx idx
      rw [slotOf_weight, knowledge.1, ← slotOf_weight]
      exact written same
    · exact written same

theorem recent_moves {history : List (Laid dimension actions)}
    {controller : Controller (criterion.config .control) dimension actions}
    (quiet : CtrlQuiet criterion controller history) (features : ActiveSet dimension)
    (action row : Action actions) (slot : FeatIdx dimension) (lower : Binary32)
    (recent : Recent controller row slot lower) (positive : 0 < numerical32 lower) :
    (((controller.step features action .one).1.learners.get row).state.weights.get
      slot).value.isZero = false := by
  have credited := recent_credited quiet features action row slot lower recent positive
  apply Bool.eq_false_iff.mpr
  intro zero
  rw [zero_reads zero] at credited
  exact not_lt_of_ge credited positive

theorem fold_quiet {cfgCriterion : Criterion} :
    ∀ (steps : List (Laid dimension actions))
      (controller : Controller (cfgCriterion.config .control) dimension actions)
      (history : List (Laid dimension actions)),
      CtrlQuiet cfgCriterion controller history →
      (∀ step ∈ steps, step.features.indices.length ≤ 1999) →
      CtrlQuiet cfgCriterion (steps.foldl (fun controller step =>
        (controller.step step.features step.row .zero).1) controller) (history ++ steps) := by
  intro steps
  induction steps with
  | nil => intro controller history quiet _; rw [List.append_nil]; exact quiet
  | cons step rest ih =>
    intro controller history quiet fits
    rw [List.foldl_cons]
    have next := ctrlQuiet_step quiet step.features step.row
      (by decide : Binary32.zero.isZero = true) (fits step (List.mem_cons_self ..))
    have result := ih _ _ next (fun other member => fits other (List.mem_cons_of_mem _ member))
    rwa [List.append_assoc, List.singleton_append] at result

theorem fold_recent {cfgCriterion : Criterion} (row : Action actions) (slot : FeatIdx dimension) :
    ∀ (steps : List (Laid dimension actions)) (i : Nat)
      (controller : Controller (cfgCriterion.config .control) dimension actions)
      (history : List (Laid dimension actions)),
      CtrlQuiet cfgCriterion controller history →
      Recent controller row slot (lowChain cfgCriterion i) →
      i + steps.length ≤ 80 →
      (∀ step ∈ steps, step.features.indices.length ≤ 1999) →
      Recent (steps.foldl (fun controller step =>
        (controller.step step.features step.row .zero).1) controller) row slot
        (lowChain cfgCriterion (i + steps.length)) := by
  intro steps
  induction steps with
  | nil => intro i controller history _ recent _ _; rw [List.length_nil, Nat.add_zero]; exact recent
  | cons step rest ih =>
    intro i controller history quiet recent near fits
    rw [List.foldl_cons]
    have facts := lowChain_facts cfgCriterion i
    have fitsHere := fits step (List.mem_cons_self ..)
    have hLen : i + 1 + rest.length = i + (step :: rest).length := by
      rw [List.length_cons, Nat.add_right_comm, Nat.add_assoc]
    have hNear : i + 1 + rest.length ≤ 80 := hLen ▸ near
    have next := recent_after quiet step.features step.row fitsHere row slot _ facts.1 facts.2.1
      recent (lowChain_above cfgCriterion (i + 1) (Nat.le_trans (Nat.le_add_right _ _) hNear))
    have quietNext := ctrlQuiet_step quiet step.features step.row
      (by decide : Binary32.zero.isZero = true) fitsHere
    have result := ih (i + 1) _ _ quietNext next hNear
      (fun other member => fits other (List.mem_cons_of_mem _ member))
    rwa [hLen] at result

end Moves

section Candidates

open AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.CurrentBackupBounds
open AcornVerif.CurrentLearner AcornVerif.CurrentControl

variable {count : Word.Count}

theorem zero_excluded (snapshot : PolicySnapshot count)
    (small : ∀ action, Small (snapshot.values.get action))
    (leader other : Action count.word.toNat) (lower : Binary32) (lowerSmall : Small lower)
    (gap : 0 < numerical32 (lower.sub tieWindow))
    (leads : numerical32 lower ≤ numerical32 (snapshot.values.get leader))
    (zero : (snapshot.values.get other).isZero = true) :
    other ∉ snapshot.candidates := by
  obtain ⟨⟨top, best⟩, above⟩ := best_bounds snapshot fun action => (small action).1
  have bestSmall : Small snapshot.best := best ▸ small top
  have leadsBest : numerical32 lower ≤ numerical32 snapshot.best :=
    le_trans leads (num_le (small leader).1 bestSmall.1 (above leader))
  have threshold := sub_mono lowerSmall small_tie bestSmall small_tie leadsBest le_rfl
  have strict := (numerical32_strict_order _ _ (by decide : Binary32.zero.Finite)
    (sub_small bestSmall small_tie).1).mp (by rw [zero_value]; exact lt_of_lt_of_le gap threshold)
  rw [PolicySnapshot.candidates_def]
  dsimp only
  intro member
  have kept := of_decide_eq_true (List.mem_filter.mp member).2
  have order := kept.2.2
  rw [zero_key _ zero] at order
  exact not_lt_of_ge order strict

theorem lone_candidate (snapshot : PolicySnapshot count) (leader : Action count.word.toNat)
    (leaderSmall : Small (snapshot.values.get leader)) (lower : Binary32)
    (lowerSmall : Small lower) (gap : 0 < numerical32 (lower.sub tieWindow))
    (leads : numerical32 lower ≤ numerical32 (snapshot.values.get leader))
    (zeros : ∀ action, action ≠ leader → (snapshot.values.get action).isZero = true) :
    snapshot.candidates = [leader] ∧ ∀ rng, (snapshot.greedy rng).1 = leader := by
  apply candidates_of_gap snapshot leader leaderSmall.1
  intro action other
  have threshold := sub_mono lowerSmall small_tie leaderSmall small_tie leads le_rfl
  have finite := (sub_small leaderSmall small_tie).1
  have strict := (numerical32_strict_order _ _ (by decide : Binary32.zero.Finite) finite).mp
    (by rw [zero_value]; exact lt_of_lt_of_le gap threshold)
  refine ⟨finite_not_isNaN (CurrentControl.zero_finite _ (zeros action other)),
    finite_not_isNaN finite, ?_⟩
  rw [zero_key _ (zeros action other)]
  exact strict

end Candidates

variable {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
  {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}

def traced (order : StepOrder) :
    Agent interface profile config criterion dimension planning → List (Percept interface) →
      Agent interface profile config criterion dimension planning ×
        List (Laid dimension interface.actions.word.toNat)
  | state, [] => (state, [])
  | state, percept :: rest =>
    let chosen := state.choose order percept
    let later := traced order chosen.learn rest
    (later.1, ⟨chosen.features, chosen.decision.action⟩ :: later.2)

abbrev controlOf (state : Agent interface profile config criterion dimension planning) :
    Controller (criterion.config .control) dimension interface.actions.word.toNat :=
  state.control.runtime.lifecycle.consumers.control

def window (criterion : Criterion) {actions : Nat} (quiet post : List (Laid dimension actions)) :
    List (Laid dimension actions) :=
  quiet.drop (quiet.length - creditReach criterion) ++ post

def sharedWith {actions : Nat} (features : SwiftTd.ActiveSet dimension)
    (steps : List (Laid dimension actions)) : SwiftTd.ActiveSet dimension :=
  ⟨features.indices.filter fun slot =>
      steps.any fun step => decide (slot ∈ step.features.indices),
    features.nodup.filter _⟩

section AgentSteps

open AcornVerif.CurrentPreReward

def finishInput (chosen : Chosen interface profile config criterion dimension planning) :
    TemporalControl interface profile config criterion dimension :=
  let deferred := chosen.control.deferred chosen.order planning chosen.features chosen.owed
    chosen.percept.reward chosen.percept.frame.achieved chosen.decision
  (deferred.followOptions (modelOperations criterion dimension) chosen.features
    chosen.percept.frame.declared chosen.percept.reward chosen.percept.frame.achieved
    chosen.decision).closeSpan (deferred.takeoverValue chosen.features
      chosen.percept.frame.declared chosen.percept.frame.achieved chosen.decision)

theorem choose_percept (state : Agent interface profile config criterion dimension planning)
    (order : StepOrder) (percept : Percept interface) :
    (state.choose order percept).percept = percept := by
  cases order <;>
    simp only [Agent.choose, Agent.chooseSelected_percept, Agent.chooseDrawn_percept]

theorem followOptions_control (state : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (declared : DeclaredPotentials) (reward : Binary32) (goal : Bool)
    (decision : TemporalDecision interface.actions) :
    (state.followOptions models features declared reward goal
        decision).runtime.lifecycle.consumers.control =
      state.runtime.lifecycle.consumers.control := by
  rw [TemporalControl.followOptions_eq]
  split <;> rfl

theorem closeSpan_control (state : TemporalControl interface profile config criterion dimension)
    (continuation : Option Binary32) :
    (state.closeSpan continuation).runtime.lifecycle.consumers.control =
      state.runtime.lifecycle.consumers.control := by
  cases continuation with
  | none => rfl
  | some value =>
    rw [TemporalControl.closeSpan_eq]
    rfl

theorem finishInput_control (state : Agent interface profile config criterion dimension planning)
    (order : StepOrder) (percept : Percept interface) :
    (finishInput (state.choose order percept)).runtime.lifecycle.consumers.control =
      controlOf state := by
  let chosen := state.choose order percept
  have deferred := (TemporalControl.deferred_keeps chosen.control chosen.control ⟨rfl, rfl⟩
    chosen.order planning chosen.features chosen.owed chosen.percept.reward
    chosen.percept.frame.achieved chosen.decision).1
  unfold finishInput
  rw [closeSpan_control, followOptions_control, deferred]
  exact (state.choose_keeps order percept).1

theorem followOptions_demons
    (state : TemporalControl interface profile config criterion dimension)
    (models : OptionModelOps criterion dimension) (features : SwiftTd.ActiveSet dimension)
    (declared : DeclaredPotentials) (reward : Binary32) (goal : Bool)
    (decision : TemporalDecision interface.actions) :
    (state.followOptions models features declared reward goal
        decision).runtime.lifecycle.consumers.demons =
      state.runtime.lifecycle.consumers.demons := by
  rw [TemporalControl.followOptions_eq]
  split <;> rfl

theorem closeSpan_demons (state : TemporalControl interface profile config criterion dimension)
    (continuation : Option Binary32) :
    (state.closeSpan continuation).runtime.lifecycle.consumers.demons =
      state.runtime.lifecycle.consumers.demons := by
  cases continuation with
  | none => rfl
  | some value =>
    rw [TemporalControl.closeSpan_eq]
    rfl

theorem finishInput_demons (state : Agent interface profile config criterion dimension planning)
    (order : StepOrder) (percept : Percept interface) :
    (finishInput (state.choose order percept)).runtime.lifecycle.consumers.demons =
      state.control.runtime.lifecycle.consumers.demons := by
  let chosen := state.choose order percept
  have deferred := (TemporalControl.deferred_keeps chosen.control chosen.control ⟨rfl, rfl⟩
    chosen.order planning chosen.features chosen.owed chosen.percept.reward
    chosen.percept.frame.achieved chosen.decision).2
  unfold finishInput
  rw [closeSpan_demons, followOptions_demons, deferred]
  exact (state.choose_keeps order percept).2

theorem finish_control (perStep : profile.credit = .perStep)
    (state : TemporalControl interface profile config criterion dimension)
    (features : SwiftTd.ActiveSet dimension) (obs : Frame interface) (reward : Binary32)
    (decision : TemporalDecision interface.actions) :
    (state.finish features obs reward decision).runtime.lifecycle.consumers.control =
      if profile.mode = .frozen then state.runtime.lifecycle.consumers.control
      else (state.runtime.lifecycle.consumers.control.step features decision.action
        (criterion.center reward 1 state.average.rate)).1 := by
  rw [TemporalControl.finish_credit]
  have credit : state.credit = .perStep := by
    have matched := state.creditMatches
    rw [perStep] at matched
    cases h : state.credit with
    | perStep => rfl
    | catchUp _ => rw [h] at matched; cases matched
    | noSpan => rw [h] at matched; cases matched
  unfold PredictionControl.advance PredictionControl.advanceWith
  by_cases frozen : profile.mode = .frozen
  · simp only [frozen, beq_self_eq_true, ↓reduceIte, PrimitiveControl.finish,
      TemporalControl.predictionView]
  · simp only [frozen, beq_eq_false_iff_ne.mpr frozen, Bool.false_eq_true, ↓reduceIte,
      PrimitiveControl.finish, TemporalControl.predictionView, PrimitiveControl.creditStep_def,
      credit]

theorem retire_closed (P : Controller (criterion.config .control) dimension
      interface.actions.word.toNat → Prop)
    (closed : ∀ controller feature, P controller → P (controller.retire feature))
    (agent : Agent interface profile config criterion dimension planning)
    (active : Vector Bool config.units.count) (holds : P (controlOf agent)) :
    P (controlOf (agent.retire active)) := by
  unfold Agent.retire
  split
  · exact holds
  · have tested := agent.control.runtime.lifecycle.test_preserves
      agent.control.runtime.references.phase.free active (fun ensemble => P ensemble.control)
      (fun ensemble feature held => by
        rw [Ensemble.retire_def]
        exact closed _ feature held) holds
    simp only [controlOf, FeatureRuntime.retire_consumers]
    have released : ∀ (units : List (Fin config.units.count))
        (ensemble : Ensemble interface.actions config criterion dimension interface.layout),
        (ensemble.releaseAll units).control = ensemble.control := by
      intro units
      induction units with
      | nil => intro ensemble; rw [Ensemble.releaseAll_nil]
      | cons unit rest ih =>
        intro ensemble
        rw [Ensemble.releaseAll_cons, ih, Ensemble.release_def]
    rw [released]
    exact tested

theorem frozen_step (frozen : profile.mode = .frozen) (perStep : profile.credit = .perStep)
    (state : Agent interface profile config criterion dimension planning) (order : StepOrder)
    (percept : Percept interface) :
    controlOf (state.choose order percept).learn = controlOf state := by
  unfold Chosen.learn Agent.retire
  simp only [frozen, beq_self_eq_true, ite_true]
  change ((finishInput (state.choose order percept)).finish _ _ _
    _).runtime.lifecycle.consumers.control = _
  rw [finish_control perStep, finishInput_control]
  simp only [frozen, ↓reduceIte]

theorem learning_step (learning : profile.mode ≠ .frozen) (perStep : profile.credit = .perStep)
    (state : Agent interface profile config criterion dimension planning) (order : StepOrder)
    (percept : Percept interface)
    (P : Controller (criterion.config .control) dimension interface.actions.word.toNat → Prop)
    (closed : ∀ controller feature, P controller → P (controller.retire feature))
    (stepped : P ((controlOf state).step (state.choose order percept).features
      (state.choose order percept).decision.action (criterion.center percept.reward 1
        (finishInput (state.choose order percept)).average.rate)).1) :
    P (controlOf (state.choose order percept).learn) := by
  apply retire_closed P closed
  change P ((finishInput (state.choose order percept)).finish _ _ _
    _).runtime.lifecycle.consumers.control
  rw [finish_control perStep, finishInput_control, choose_percept]
  simp only [learning, ↓reduceIte]
  exact stepped

theorem quiet_rate (state : Agent interface profile config criterion dimension planning)
    (quiet : Quiet state.control) (order : StepOrder) (percept : Percept interface)
    (silent : percept.reward.isZero = true) :
    (finishInput (state.choose order percept)).average.rate.value.isZero = true := by
  obtain ⟨chosen, owed, decision, perceived, _⟩ :=
    quiet.choose order percept (Inert32.ofZero silent)
  have reward : Inert32 (state.choose order percept).percept.reward := by
    rw [perceived]; exact Inert32.ofZero silent
  have deferred := chosen.deferred (state.choose order percept).order planning
    (state.choose order percept).features owed reward
    (state.choose order percept).percept.frame.achieved (state.choose order percept).decision
  have closed : Quiet (finishInput (state.choose order percept)) :=
    (deferred.followOptions (state.choose order percept).features
    (state.choose order percept).percept.frame.declared reward
    (state.choose order percept).percept.frame.achieved decision).closeSpan
    (Quiet.takeoverValue (state := (state.choose order percept).control.deferred
      (state.choose order percept).order planning (state.choose order percept).features
      (state.choose order percept).owed (state.choose order percept).percept.reward
      (state.choose order percept).percept.frame.achieved (state.choose order percept).decision)
      (state.choose order percept).features
      (state.choose order percept).percept.frame.declared
      (state.choose order percept).percept.frame.achieved decision)
  rcases closed.rate with zero | nan
  · exact zero
  · have finite := (finishInput (state.choose order percept)).average.rate.legal.1
    rw [Binary32.finite_not_nan _ finite] at nan
    cases nan

theorem center_zero {reward : Binary32} (hr : reward.isZero = true) {rate : RewardRate}
    (hg : rate.value.isZero = true) : (criterion.center reward 1 rate).isZero = true := by
  cases criterion
  · rw [Criterion.center_discounted]; exact hr
  · rw [Criterion.center_differential]; exact zeroWord_sub hr (finite_mul_zero (by decide) hg)

theorem traced_frozen (frozen : profile.mode = .frozen) (perStep : profile.credit = .perStep)
    (order : StepOrder) :
    ∀ (percepts : List (Percept interface))
      (agent : Agent interface profile config criterion dimension planning),
      controlOf (traced order agent percepts).1 = controlOf agent := by
  intro percepts
  induction percepts with
  | nil => intro agent; rfl
  | cons percept rest ih =>
    intro agent
    exact (ih _).trans (frozen_step frozen perStep agent order percept)

theorem traced_quiet (learning : profile.mode ≠ .frozen) (perStep : profile.credit = .perStep)
    (order : StepOrder) :
    ∀ (percepts : List (Percept interface))
      (agent : Agent interface profile config criterion dimension planning)
      (history : List (Laid dimension interface.actions.word.toNat)),
      Quiet agent.control → CtrlQuiet criterion (controlOf agent) history →
      (∀ percept ∈ percepts, percept.reward.isZero = true) →
      (∀ step ∈ (traced order agent percepts).2, step.features.indices.length ≤ 1999) →
      CtrlQuiet criterion (controlOf (traced order agent percepts).1)
        (history ++ (traced order agent percepts).2) := by
  intro percepts
  induction percepts with
  | nil =>
    intro agent history _ ctrl _ _
    simp only [traced, List.append_nil]
    exact ctrl
  | cons percept rest ih =>
    intro agent history quiet ctrl silent fits
    have silentHere := silent percept (List.mem_cons_self ..)
    have fitsHere := fits ⟨(agent.choose order percept).features,
      (agent.choose order percept).decision.action⟩ (List.mem_cons_self ..)
    have next := learning_step learning perStep agent order percept
      (fun controller => CtrlQuiet criterion controller
        (history ++ [⟨(agent.choose order percept).features,
          (agent.choose order percept).decision.action⟩]))
      (fun _ feature held => ctrlQuiet_retire held feature)
      (ctrlQuiet_step ctrl _ _ (center_zero silentHere (quiet_rate agent quiet order percept
        silentHere)) fitsHere)
    have quietNext : Quiet (agent.choose order percept).learn.control :=
      quiet.actOrdered order percept (Inert32.ofZero silentHere)
    have result := ih _ _ quietNext next
      (fun other member => silent other (List.mem_cons_of_mem _ member))
      (fun step member => fits step (List.mem_cons_of_mem _ member))
    dsimp only [traced]
    rwa [List.append_assoc, List.singleton_append] at result

theorem traced_dormant (learning : profile.mode ≠ .frozen) (perStep : profile.credit = .perStep)
    (order : StepOrder) (row : Action interface.actions.word.toNat) (slot : FeatIdx dimension) :
    ∀ (percepts : List (Percept interface))
      (agent : Agent interface profile config criterion dimension planning),
      Dormant (controlOf agent) row slot →
      (∀ step ∈ (traced order agent percepts).2, ¬step.Lays row slot) →
      Dormant (controlOf (traced order agent percepts).1) row slot := by
  intro percepts
  induction percepts with
  | nil => intro agent dormant _; exact dormant
  | cons percept rest ih =>
    intro agent dormant unlaid
    have here := unlaid ⟨(agent.choose order percept).features,
      (agent.choose order percept).decision.action⟩ (List.mem_cons_self ..)
    have next := learning_step learning perStep agent order percept
      (fun controller => Dormant controller row slot)
      (fun _ feature held => retire_dormant _ feature row slot held)
      (by rw [step_eq]; exact creditStep_dormant _ _ _ _ _ _ row slot dormant here)
    exact ih _ next (fun step member => unlaid step (List.mem_cons_of_mem _ member))

end AgentSteps

theorem dormant_weight_rests (interface : Interface) (profile : FeatureProfile)
    (config : Features.Config) (criterion : Criterion) (dimension : Dimension)
    (planning : PlanningSelection) (order : StepOrder) (perStep : profile.credit = .perStep)
    (quiet post : List (Percept interface))
    (silent : ∀ percept ∈ quiet, percept.reward.isZero = true) :
    let start := Agent.initial interface profile config criterion dimension planning
    let first := traced order start quiet
    let second := traced order first.1 post
    (∀ step ∈ first.2, step.features.indices.length ≤ 1999) →
    ∀ (row : Action interface.actions.word.toNat) (slot : FeatIdx dimension),
      (∀ step ∈ window criterion first.2 second.2, ¬step.Lays row slot) →
      (((controlOf second.1).learners.get row).state.weights.get slot).value.isZero = true := by
  intro start first second fits row slot unlaid
  have cold : CtrlQuiet criterion (controlOf start) [] := by
    simp only [controlOf, start, Agent.initial, TemporalControl.initial, Ensemble.initial_def]
    exact ctrlQuiet_initial
  by_cases frozen : profile.mode = .frozen
  · rw [traced_frozen frozen perStep order post first.1,
      traced_frozen frozen perStep order quiet start]
    exact ((cold.rows row).slots slot).weight
  · have reached := traced_quiet frozen perStep order quiet start [] CurrentPreReward.Quiet.initial
      cold silent fits
    rw [List.nil_append] at reached
    have recent : notLaid first.2 row slot (creditReach criterion) := fun step member =>
      unlaid step (List.mem_append_left _ member)
    have rested := traced_dormant frozen perStep order row slot post first.1
      (ctrlQuiet_dormant reached row slot recent)
      (fun step member => unlaid step (List.mem_append_right _ member))
    exact rested.2

theorem candidates_read_window (interface : Interface) (profile : FeatureProfile)
    (config : Features.Config) (criterion : Criterion) (dimension : Dimension)
    (planning : PlanningSelection) (order : StepOrder) (perStep : profile.credit = .perStep)
    (quiet post : List (Percept interface))
    (silent : ∀ percept ∈ quiet, percept.reward.isZero = true)
    (features : SwiftTd.ActiveSet dimension) (epsilon : SwiftTd.ExploreRate) :
    let start := Agent.initial interface profile config criterion dimension planning
    let first := traced order start quiet
    let second := traced order first.1 post
    (∀ step ∈ first.2, step.features.indices.length ≤ 1999) →
    ((controlOf second.1).snapshot (count := interface.actions) features epsilon).candidates =
      ((controlOf second.1).snapshot (count := interface.actions)
        (sharedWith features (window criterion first.2 second.2)) epsilon).candidates := by
  intro start first second fits
  apply AcornVerif.CurrentControl.candidates_of_resting
  · change features.indices.filter _ = features.indices.filter fun slot =>
      decide (slot ∈ features.indices.filter _)
    apply List.filter_congr
    intro slot member
    simp only [List.mem_filter, member, true_and]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, decide_eq_true_eq]
  · intro row slot member absent
    apply dormant_weight_rests interface profile config criterion dimension planning order perStep
      quiet post silent fits row slot
    intro step inside lays
    apply absent
    change slot ∈ features.indices.filter _
    simp only [List.mem_filter, member, true_and, List.any_eq_true, decide_eq_true_eq]
    exact ⟨step, inside, lays.2⟩

def quietRun {config : Acorn.Config} {actions : Nat}
    (steps : List (Laid dimension actions)) : Controller config dimension actions :=
  steps.foldl (fun controller step => (controller.step step.features step.row .zero).1)
    (Controller.initial config dimension actions)

theorem recent_weight_moves (criterion : Criterion) (dimension : Dimension) {actions : Nat}
    (before after : List (Laid dimension actions)) (laid : Laid dimension actions)
    (slot : FeatIdx dimension) (held : slot ∈ laid.features.indices)
    (near : after.length + 1 ≤ 81)
    (fits : ∀ step ∈ before ++ laid :: after, step.features.indices.length ≤ 1900)
    (next : Laid dimension actions) :
    let quiet : Controller (criterion.config .control) dimension actions :=
      quietRun (before ++ laid :: after)
    (((quiet.step next.features next.row .one).1.learners.get laid.row).state.weights.get
      slot).value.isZero = false := by
  intro quiet
  have fitsAll : ∀ step ∈ before ++ laid :: after, step.features.indices.length ≤ 1999 :=
    fun step member => le_trans (fits step member) (by omega)
  have split : quiet = after.foldl (fun controller step =>
      (controller.step step.features step.row .zero).1)
      ((before.foldl (fun controller step => (controller.step step.features step.row .zero).1)
        (Controller.initial (criterion.config .control) dimension actions)).step laid.features
        laid.row .zero).1 := by
    simp only [quiet, quietRun, List.foldl_append, List.foldl_cons]
  have early := fold_quiet before (Controller.initial (criterion.config .control) dimension actions)
    [] ctrlQuiet_initial (fun step member => fitsAll step (List.mem_append_left _ member))
  have laidRecent := recent_laid early laid.features laid.row
    (fits laid (List.mem_append_right _ (List.mem_cons_self ..))) slot held
  have laidQuiet := ctrlQuiet_step early laid.features laid.row
    (by decide : Binary32.zero.isZero = true)
    (fitsAll laid (List.mem_append_right _ (List.mem_cons_self ..)))
  have afterFits : ∀ step ∈ after, step.features.indices.length ≤ 1999 := fun step member =>
    fitsAll step (List.mem_append_right _ (List.mem_cons_of_mem _ member))
  have lateRecent := fold_recent laid.row slot after 0 _ _ laidQuiet laidRecent (by omega) afterFits
  have lateQuiet := fold_quiet after _ _ laidQuiet afterFits
  rw [Nat.zero_add] at lateRecent
  rw [split]
  exact recent_moves lateQuiet next.features next.row laid.row slot _ lateRecent
    (lowChain_positive criterion after.length (by omega))

end AcornVerif.CurrentCreditHorizon
