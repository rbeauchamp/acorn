module

public import AcornVerif.V2.AgentV2CapacityMemory
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityMemory.SlotCodeSpec

open Acorn Acorn.Features AcornVerif.Kernel

variable {interface : Interface} {length N : Nat} (spec : SlotCodeSpec interface length N)

theorem campaign_slot_step_state (slots : Nat) (assignment : Fin (slots + 1) → Fin N)
    (A : Kernel.Agent interface) (cycle : Nat) (slot : Fin (slots + 1)) (step : Nat)
    (hLe : step ≤ length) :
    stateAt (campaign spec.worldClass length slots assignment) A
      (campaignStart spec.worldClass length slots assignment)
      (campaignTime length slots cycle slot + step) =
      ⟨slot,
        (loop (spec.memberWorld (assignment slot))
          (A.resume (memoryAt (campaign spec.worldClass length slots assignment) A
            (campaignStart spec.worldClass length slots assignment)
            (campaignTime length slots cycle slot)))
          spec.start step).1,
        ⟨step, Nat.lt_succ_of_le hLe⟩⟩ := by
  rw [stateAt_add, campaign_state_slot]
  exact congrArg Prod.fst (campaign_loop _ slot step hLe)

theorem campaign_slot_pay_lt (slots : Nat) (assignment : Fin (slots + 1) → Fin N)
    (A : Kernel.Agent interface) (cycle : Nat) (slot : Fin (slots + 1)) (step : Nat)
    (hLt : step < length) :
    spec.pay (perceptAt (campaign spec.worldClass length slots assignment) A
      (campaignStart spec.worldClass length slots assignment)
      (campaignTime length slots cycle slot + step)) = 0 := by
  unfold perceptAt
  rw [spec.campaign_slot_step_state slots assignment A cycle slot step (Nat.le_of_lt hLt)]
  set mem := memoryAt (campaign spec.worldClass length slots assignment) A
    (campaignStart spec.worldClass length slots assignment) (campaignTime length slots cycle slot)
  set st := (loop (spec.memberWorld (assignment slot)) (A.resume mem) spec.start step).1
  change spec.pay (if spec.timeOf st = length ∧ spec.codeOf st = assignment slot
    then spec.hit else spec.quiet) = 0
  have hTime : spec.timeOf st = step := by
    change spec.timeOf (stateAt (spec.memberWorld (assignment slot)) (A.resume mem)
      spec.start step) = step
    rw [stateAt_eq_path, spec.path_member_eq_ref, spec.path_timeOf]
  have hNe : ¬ (spec.timeOf st = length ∧ spec.codeOf st = assignment slot) := by
    intro ⟨hT, _⟩; omega
  rw [ite_eq_right hNe]
  unfold pay
  rw [spec.isHit_quiet]
  rfl

def slotCode (slots : Nat) (A : Kernel.Agent interface)
    (assignment : Fin (slots + 1) → Fin N) (cycle : Nat) (slot : Fin (slots + 1)) : Fin N :=
  spec.codeOf (stateAt (spec.memberWorld (assignment slot))
    (A.resume (memoryAt (campaign spec.worldClass length slots assignment) A
      (campaignStart spec.worldClass length slots assignment)
      (campaignTime length slots cycle slot))) spec.start length)

def slotHit (slots : Nat) (A : Kernel.Agent interface)
    (assignment : Fin (slots + 1) → Fin N) (cycle : Nat) (slot : Fin (slots + 1)) : Bool :=
  decide (spec.slotCode slots A assignment cycle slot = assignment slot)

theorem campaign_slot_pay_end (slots : Nat) (assignment : Fin (slots + 1) → Fin N)
    (A : Kernel.Agent interface) (cycle : Nat) (slot : Fin (slots + 1)) :
    spec.pay (perceptAt (campaign spec.worldClass length slots assignment) A
      (campaignStart spec.worldClass length slots assignment)
      (campaignTime length slots cycle slot + length)) =
      if spec.slotHit slots A assignment cycle slot then 1 else 0 := by
  unfold perceptAt
  rw [spec.campaign_slot_step_state slots assignment A cycle slot length le_rfl]
  set mem := memoryAt (campaign spec.worldClass length slots assignment) A
    (campaignStart spec.worldClass length slots assignment) (campaignTime length slots cycle slot)
  set st := (loop (spec.memberWorld (assignment slot)) (A.resume mem) spec.start length).1
  change spec.pay (if spec.timeOf st = length ∧ spec.codeOf st = assignment slot
    then spec.hit else spec.quiet) =
    if decide (spec.codeOf st = assignment slot) = true then 1 else 0
  have hTime : spec.timeOf st = length := by
    change spec.timeOf (stateAt (spec.memberWorld (assignment slot)) (A.resume mem)
      spec.start length) = length
    rw [stateAt_eq_path, spec.path_member_eq_ref, spec.path_timeOf]
  by_cases hEq : spec.codeOf st = assignment slot
  · rw [ite_eq_left ⟨hTime, hEq⟩, decide_eq_true hEq]
    unfold pay
    rw [spec.isHit_hit]
  · rw [ite_eq_right (fun h => hEq h.2), decide_eq_false hEq]
    unfold pay
    rw [spec.isHit_quiet]

theorem member_loop_eq_ref_le (target : Fin N) (A : Kernel.Agent interface) :
    ∀ t, t ≤ length →
      loop (spec.memberWorld target) A spec.start t =
        loop spec.refWorld A spec.start t
  | 0, _ => rfl
  | t + 1, hLe => by
    have ih := member_loop_eq_ref_le target A t (Nat.le_of_succ_le hLe)
    have hLt : t < length := Nat.lt_of_succ_le hLe
    change interact (spec.memberWorld target) A (loop (spec.memberWorld target) A spec.start t) =
      interact spec.refWorld A (loop spec.refWorld A spec.start t)
    rw [ih]
    have hTime : spec.timeOf (loop spec.refWorld A spec.start t).1 = t := by
      change spec.timeOf (stateAt spec.refWorld A spec.start t) = t
      rw [stateAt_eq_path, spec.path_timeOf]
    have hPer : (spec.memberWorld target).percept (loop spec.refWorld A spec.start t).1 =
        spec.refWorld.percept (loop spec.refWorld A spec.start t).1 := by
      change (if spec.timeOf (loop spec.refWorld A spec.start t).1 = length ∧
          spec.codeOf (loop spec.refWorld A spec.start t).1 = target
        then spec.hit else spec.quiet) = spec.quiet
      rw [ite_eq_right (fun ⟨hT, _⟩ => by omega)]
    unfold interact
    rw [hPer]

theorem slotCode_eq_ref (slots : Nat) (A : Kernel.Agent interface)
    (assignment : Fin (slots + 1) → Fin N) (cycle : Nat) (slot : Fin (slots + 1)) :
    spec.slotCode slots A assignment cycle slot =
      spec.codeOf (stateAt spec.refWorld
        (A.resume (memoryAt (campaign spec.worldClass length slots assignment) A
          (campaignStart spec.worldClass length slots assignment)
          (campaignTime length slots cycle slot))) spec.start length) := by
  unfold slotCode stateAt
  rw [spec.member_loop_eq_ref_le (assignment slot) _ length le_rfl]

theorem slotCode_eq_of_mem_eq (slots : Nat) (A : Kernel.Agent interface)
    (f g : Fin (slots + 1) → Fin N) (cycle : Nat) (slot : Fin (slots + 1))
    (hMem : memoryAt (campaign spec.worldClass length slots f) A
        (campaignStart spec.worldClass length slots f) (campaignTime length slots cycle slot) =
      memoryAt (campaign spec.worldClass length slots g) A
        (campaignStart spec.worldClass length slots g) (campaignTime length slots cycle slot)) :
    spec.slotCode slots A f cycle slot = spec.slotCode slots A g cycle slot := by
  rw [spec.slotCode_eq_ref, spec.slotCode_eq_ref, hMem]

theorem visitEnd_eq_of_same_hit (A : Kernel.Agent interface) (m : A.Memory) (x y : Fin N)
    (hSame : decide (spec.codeOf (stateAt spec.refWorld (A.resume m) spec.start length) = x) =
      decide (spec.codeOf (stateAt spec.refWorld (A.resume m) spec.start length) = y)) :
    visitEnd A spec.worldClass m x length = visitEnd A spec.worldClass m y length := by
  unfold visitEnd memoryAt perceptAt stateAt
  have hL₁ := spec.member_loop_eq_ref_le x (A.resume m) length le_rfl
  have hL₂ := spec.member_loop_eq_ref_le y (A.resume m) length le_rfl
  change (A.act (loop (spec.memberWorld x) (A.resume m) spec.start length).2
      ((spec.memberWorld x).percept
        (loop (spec.memberWorld x) (A.resume m) spec.start length).1)).2 =
    (A.act (loop (spec.memberWorld y) (A.resume m) spec.start length).2
      ((spec.memberWorld y).percept
        (loop (spec.memberWorld y) (A.resume m) spec.start length).1)).2
  rw [hL₁, hL₂]
  have hTime : spec.timeOf (loop spec.refWorld (A.resume m) spec.start length).1 = length := by
    change spec.timeOf (stateAt spec.refWorld (A.resume m) spec.start length) = length
    rw [stateAt_eq_path, spec.path_timeOf]
  have hPer : (spec.memberWorld x).percept (loop spec.refWorld (A.resume m) spec.start length).1 =
      (spec.memberWorld y).percept (loop spec.refWorld (A.resume m) spec.start length).1 := by
    dsimp only [memberWorld]
    by_cases hx : spec.codeOf (loop spec.refWorld (A.resume m) spec.start length).1 = x
    · have hy : spec.codeOf (loop spec.refWorld (A.resume m) spec.start length).1 = y := by
        change decide (spec.codeOf (loop spec.refWorld (A.resume m) spec.start length).1 = x) =
          decide (spec.codeOf (loop spec.refWorld (A.resume m) spec.start length).1 = y) at hSame
        rw [decide_eq_true hx] at hSame
        exact of_decide_eq_true hSame.symm
      rw [ite_eq_left ⟨hTime, hx⟩, ite_eq_left ⟨hTime, hy⟩]
    · have hy : spec.codeOf (loop spec.refWorld (A.resume m) spec.start length).1 ≠ y := by
        change decide (spec.codeOf (loop spec.refWorld (A.resume m) spec.start length).1 = x) =
          decide (spec.codeOf (loop spec.refWorld (A.resume m) spec.start length).1 = y) at hSame
        rw [decide_eq_false hx] at hSame
        exact of_decide_eq_false hSame.symm
      rw [ite_eq_right (fun ⟨_, h⟩ => hx h), ite_eq_right (fun ⟨_, h⟩ => hy h)]
  rw [hPer]

theorem memoryAt_slot_eq_of_prefix (slots : Nat) (A : Kernel.Agent interface)
    (f g : Fin (slots + 1) → Fin N) (cycle : Nat)
    (hMem0 : memoryAt (campaign spec.worldClass length slots f) A
        (campaignStart spec.worldClass length slots f) (campaignTime length slots cycle 0) =
      memoryAt (campaign spec.worldClass length slots g) A
        (campaignStart spec.worldClass length slots g) (campaignTime length slots cycle 0)) :
    ∀ k (hk : k < slots + 1),
      (∀ j : Fin (slots + 1), j.val < k → f j = g j) →
      memoryAt (campaign spec.worldClass length slots f) A
          (campaignStart spec.worldClass length slots f)
          (campaignTime length slots cycle ⟨k, hk⟩) =
        memoryAt (campaign spec.worldClass length slots g) A
          (campaignStart spec.worldClass length slots g)
          (campaignTime length slots cycle ⟨k, hk⟩)
  | 0, _, _ => hMem0
  | k + 1, hk, hPre => by
    have hk' : k < slots + 1 := Nat.lt_of_succ_lt hk
    have ih := memoryAt_slot_eq_of_prefix slots A f g cycle hMem0 k hk'
      (fun j hj => hPre j (Nat.lt_succ_of_lt hj))
    rw [campaign_memory_next A cycle ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl,
      campaign_memory_next A cycle ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl,
      ih, hPre ⟨k, hk'⟩ (Nat.lt_succ_self k)]

theorem memoryAt_cycle0_slot_eq_of_prefix (slots : Nat) (A : Kernel.Agent interface)
    (f g : Fin (slots + 1) → Fin N) (slot : Fin (slots + 1))
    (hPre : ∀ j : Fin (slots + 1), j.val < slot.val → f j = g j) :
    memoryAt (campaign spec.worldClass length slots f) A
        (campaignStart spec.worldClass length slots f) (campaignTime length slots 0 slot) =
      memoryAt (campaign spec.worldClass length slots g) A
        (campaignStart spec.worldClass length slots g) (campaignTime length slots 0 slot) :=
  memoryAt_slot_eq_of_prefix spec slots A f g 0
    (by simp [campaignTime, memoryAt, loop]) slot.val slot.isLt hPre

theorem memoryAt_cycle1_start_eq_of_miss (slots : Nat) (A : Kernel.Agent interface)
    (f g : Fin (slots + 1) → Fin N) (s : Fin (slots + 1))
    (hOther : ∀ j : Fin (slots + 1), j ≠ s → f j = g j)
    (hMissF : spec.slotCode slots A f 0 s ≠ f s)
    (hMissG : spec.slotCode slots A g 0 s ≠ g s) :
    memoryAt (campaign spec.worldClass length slots f) A
        (campaignStart spec.worldClass length slots f) (campaignTime length slots 1 0) =
      memoryAt (campaign spec.worldClass length slots g) A
        (campaignStart spec.worldClass length slots g) (campaignTime length slots 1 0) := by
  have hMemS : memoryAt (campaign spec.worldClass length slots f) A
      (campaignStart spec.worldClass length slots f) (campaignTime length slots 0 s) =
      memoryAt (campaign spec.worldClass length slots g) A
      (campaignStart spec.worldClass length slots g) (campaignTime length slots 0 s) :=
    spec.memoryAt_cycle0_slot_eq_of_prefix slots A f g s
      (fun j hj => hOther j (fun he => by rw [he] at hj; exact Nat.lt_irrefl _ hj))
  have hAfterS : ∀ k (hk : s.val < k) (hLe : k ≤ slots + 1),
      memoryAt (campaign spec.worldClass length slots f) A
          (campaignStart spec.worldClass length slots f) (k * (length + 1)) =
        memoryAt (campaign spec.worldClass length slots g) A
          (campaignStart spec.worldClass length slots g) (k * (length + 1)) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk hLe
      have hkLt : k < slots + 1 := by omega
      have hStepF : memoryAt (campaign spec.worldClass length slots f) A
          (campaignStart spec.worldClass length slots f) ((k + 1) * (length + 1)) =
          visitEnd A spec.worldClass
            (memoryAt (campaign spec.worldClass length slots f) A
              (campaignStart spec.worldClass length slots f) (k * (length + 1)))
            (f ⟨k, hkLt⟩) length := by
        rw [Nat.add_mul, Nat.one_mul, memoryAt_add, campaign_period]
        have hMod : (⟨k % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ : Fin (slots + 1)) =
            ⟨k, hkLt⟩ := Fin.ext (Nat.mod_eq_of_lt hkLt)
        rw [hMod]
        unfold memoryAt
        exact congrArg Prod.snd (campaign_return (family := spec.worldClass) (length := length)
          (assignment := f) A ⟨k, hkLt⟩
          (memoryAt (campaign spec.worldClass length slots f) A
            (campaignStart spec.worldClass length slots f) (k * (length + 1))))
      have hStepG : memoryAt (campaign spec.worldClass length slots g) A
          (campaignStart spec.worldClass length slots g) ((k + 1) * (length + 1)) =
          visitEnd A spec.worldClass
            (memoryAt (campaign spec.worldClass length slots g) A
              (campaignStart spec.worldClass length slots g) (k * (length + 1)))
            (g ⟨k, hkLt⟩) length := by
        rw [Nat.add_mul, Nat.one_mul, memoryAt_add, campaign_period]
        have hMod : (⟨k % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ : Fin (slots + 1)) =
            ⟨k, hkLt⟩ := Fin.ext (Nat.mod_eq_of_lt hkLt)
        rw [hMod]
        unfold memoryAt
        exact congrArg Prod.snd (campaign_return (family := spec.worldClass) (length := length)
          (assignment := g) A ⟨k, hkLt⟩
          (memoryAt (campaign spec.worldClass length slots g) A
            (campaignStart spec.worldClass length slots g) (k * (length + 1))))
      rw [hStepF, hStepG]
      by_cases hEqS : k = s.val
      · have hFinS : (⟨k, by omega⟩ : Fin (slots + 1)) = s := Fin.ext hEqS
        rw [hFinS]
        have hTimeEq : s.val * (length + 1) = campaignTime length slots 0 s := by
          unfold campaignTime; simp
        rw [hEqS, hTimeEq, hMemS]
        apply spec.visitEnd_eq_of_same_hit
        have hF : spec.codeOf (stateAt spec.refWorld
            (A.resume (memoryAt (campaign spec.worldClass length slots g) A
              (campaignStart spec.worldClass length slots g)
              (campaignTime length slots 0 s))) spec.start length) ≠ f s := by
          rw [← hMemS, ← spec.slotCode_eq_ref]; exact hMissF
        have hG : spec.codeOf (stateAt spec.refWorld
            (A.resume (memoryAt (campaign spec.worldClass length slots g) A
              (campaignStart spec.worldClass length slots g)
              (campaignTime length slots 0 s))) spec.start length) ≠ g s := by
          rw [← spec.slotCode_eq_ref]; exact hMissG
        rw [decide_eq_false hF, decide_eq_false hG]
      · have hPrev := ih (by omega) (by omega)
        have hNeS : (⟨k, by omega⟩ : Fin (slots + 1)) ≠ s :=
          fun he => hEqS (congrArg Fin.val he)
        rw [hPrev, hOther ⟨k, by omega⟩ hNeS]
  have hEnd := hAfterS (slots + 1) s.isLt le_rfl
  simpa [campaignTime] using hEnd

theorem list_sum_range_mul_add {α : Type} [AddCommMonoid α] (f : Nat → α) (m n : Nat) :
    ((List.range (m * n)).map f).sum =
      ((List.range m).map fun q => ((List.range n).map fun r => f (q * n + r)).sum).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_mul, Nat.one_mul, List.range_add, List.map_append, List.sum_append, ih,
      List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.map_map]
    rfl

theorem list_sum_range_eq_fin_sum {α : Type} [AddCommMonoid α] (n : Nat) (f : Nat → α) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

theorem worldStreamSum_twoCycles (slots : Nat) (assignment : Fin (slots + 1) → Fin N)
    (A : Kernel.Agent interface) :
    worldStreamSum (campaign spec.worldClass length slots assignment)
        (campaignStart spec.worldClass length slots assignment) spec.pay A 0
        (2 * (slots + 1) * (length + 1)) =
      ∑ slot : Fin (slots + 1),
        ((if spec.slotHit slots A assignment 0 slot then (1 : ℚ) else 0) +
          (if spec.slotHit slots A assignment 1 slot then (1 : ℚ) else 0)) := by
  unfold worldStreamSum
  simp only [Nat.sub_zero, Nat.zero_add]
  rw [list_sum_range_mul_add _ (2 * (slots + 1)) (length + 1)]
  have hInner : ∀ q : Nat,
      ((List.range (length + 1)).map fun r =>
        spec.pay (perceptAt (campaign spec.worldClass length slots assignment) A
          (campaignStart spec.worldClass length slots assignment)
          (q * (length + 1) + r))).sum =
      if spec.slotHit slots A assignment (q / (slots + 1))
          ⟨q % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ then (1 : ℚ) else 0 := by
    intro q
    have hqEq : q = (q / (slots + 1)) * (slots + 1) + q % (slots + 1) := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod q (slots + 1)).symm
    have hTimeEq : q * (length + 1) =
        campaignTime length slots (q / (slots + 1))
          ⟨q % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ := by
      unfold campaignTime; rw [← hqEq]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hZeros : ((List.range length).map fun r =>
        spec.pay (perceptAt (campaign spec.worldClass length slots assignment) A
          (campaignStart spec.worldClass length slots assignment)
          (q * (length + 1) + r))).sum = 0 := by
      have hAll0 : ∀ x ∈ (List.range length).map (fun r =>
          spec.pay (perceptAt (campaign spec.worldClass length slots assignment) A
            (campaignStart spec.worldClass length slots assignment)
            (q * (length + 1) + r))), x = (0 : ℚ) := by
        intro x hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        rw [hTimeEq]
        exact spec.campaign_slot_pay_lt slots assignment A _ _ r (List.mem_range.mp hr)
      exact List.sum_eq_zero hAll0
    rw [hZeros, zero_add, hTimeEq]
    exact spec.campaign_slot_pay_end slots assignment A _ _
  have hMapEq : (List.range (2 * (slots + 1))).map (fun q =>
      ((List.range (length + 1)).map fun r =>
        spec.pay (perceptAt (campaign spec.worldClass length slots assignment) A
          (campaignStart spec.worldClass length slots assignment)
          (q * (length + 1) + r))).sum) =
      (List.range (2 * (slots + 1))).map (fun q =>
        if spec.slotHit slots A assignment (q / (slots + 1))
            ⟨q % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ then (1 : ℚ) else 0) :=
    List.map_congr_left fun q _ => hInner q
  rw [hMapEq, Nat.two_mul, List.range_add, List.map_append, List.sum_append, List.map_map]
  have hC0 : ((List.range (slots + 1)).map fun q =>
      if spec.slotHit slots A assignment (q / (slots + 1))
          ⟨q % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ then (1 : ℚ) else 0).sum =
      ∑ slot : Fin (slots + 1),
        if spec.slotHit slots A assignment 0 slot then (1 : ℚ) else 0 := by
    rw [list_sum_range_eq_fin_sum]
    apply Finset.sum_congr rfl
    intro slot _
    have hDiv : slot.val / (slots + 1) = 0 := Nat.div_eq_of_lt slot.isLt
    have hMod :
        (⟨slot.val % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ : Fin (slots + 1)) =
        slot := Fin.ext (Nat.mod_eq_of_lt slot.isLt)
    rw [hDiv, hMod]
  have hC1 : ((List.range (slots + 1)).map ((fun q =>
      if spec.slotHit slots A assignment (q / (slots + 1))
          ⟨q % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ then (1 : ℚ) else 0) ∘
        ((slots + 1) + ·))).sum =
      ∑ slot : Fin (slots + 1),
        if spec.slotHit slots A assignment 1 slot then (1 : ℚ) else 0 := by
    rw [list_sum_range_eq_fin_sum]
    apply Finset.sum_congr rfl
    intro slot _
    dsimp only [Function.comp_apply]
    have hDiv : (slots + 1 + slot.val) / (slots + 1) = 1 := by
      rw [Nat.add_div_left _ (Nat.succ_pos slots), Nat.div_eq_of_lt slot.isLt]
    have hMod : (⟨(slots + 1 + slot.val) % (slots + 1),
        Nat.mod_lt _ (Nat.succ_pos slots)⟩ : Fin (slots + 1)) = slot :=
      Fin.ext (by dsimp only; rw [Nat.add_mod_left, Nat.mod_eq_of_lt slot.isLt])
    rw [hDiv, hMod]
  rw [hC0, hC1, ← Finset.sum_add_distrib]

theorem worldStreamSum_from_cutoff_eq (slots : Nat) (assignment : Fin (slots + 1) → Fin N)
    (A : Kernel.Agent interface) (cutoff : Nat) (hCut : cutoff ≤ length) :
    worldStreamSum (campaign spec.worldClass length slots assignment)
        (campaignStart spec.worldClass length slots assignment) spec.pay A cutoff
        (2 * (slots + 1) * (length + 1)) =
      worldStreamSum (campaign spec.worldClass length slots assignment)
        (campaignStart spec.worldClass length slots assignment) spec.pay A 0
        (2 * (slots + 1) * (length + 1)) := by
  have hLe : cutoff ≤ 2 * (slots + 1) * (length + 1) := by
    have h1 : length + 1 ≤ 2 * (slots + 1) * (length + 1) := by
      have h2 : 1 ≤ 2 * (slots + 1) := by omega
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (length + 1) h2
    omega
  have hSplit : 2 * (slots + 1) * (length + 1) =
      cutoff + (2 * (slots + 1) * (length + 1) - cutoff) := (Nat.add_sub_cancel' hLe).symm
  unfold worldStreamSum
  simp only [Nat.sub_zero, Nat.zero_add]
  conv_rhs => rw [hSplit, List.range_add, List.map_append, List.sum_append, List.map_map]
  have hPrefix0 : ((List.range cutoff).map fun offset =>
      spec.pay (perceptAt (campaign spec.worldClass length slots assignment) A
        (campaignStart spec.worldClass length slots assignment) offset)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have hLt : t < length := lt_of_lt_of_le (List.mem_range.mp ht) hCut
    have h0 := spec.campaign_slot_pay_lt slots assignment A 0 0 t hLt
    simpa [campaignTime] using h0
  rw [hPrefix0, zero_add]
  rfl

noncomputable def allAssignments (N slots : Nat) : List (Fin (slots + 1) → Fin N) :=
  (Finset.univ : Finset (Fin (slots + 1) → Fin N)).toList

theorem allAssignments_nodup (N slots : Nat) : (allAssignments N slots).Nodup :=
  Finset.nodup_toList _

theorem classStreamSum_all_eq_sum (slots : Nat) (A : Kernel.Agent interface) :
    classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
        spec.pay A 0 (2 * (slots + 1) * (length + 1)) =
      ∑ slot : Fin (slots + 1), ∑ f : Fin (slots + 1) → Fin N,
        ((if spec.slotHit slots A f 0 slot then (1 : ℚ) else 0) +
          (if spec.slotHit slots A f 1 slot then (1 : ℚ) else 0)) := by
  unfold classStreamSum allAssignments
  have hToList : (List.map (fun f =>
      worldStreamSum (campaign spec.worldClass length slots f)
        (campaignStart spec.worldClass length slots f) spec.pay A 0
        (2 * (slots + 1) * (length + 1)))
      (Finset.univ : Finset (Fin (slots + 1) → Fin N)).toList).sum =
      ∑ f : Fin (slots + 1) → Fin N,
        worldStreamSum (campaign spec.worldClass length slots f)
          (campaignStart spec.worldClass length slots f) spec.pay A 0
          (2 * (slots + 1) * (length + 1)) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  change (List.map (fun f =>
      worldStreamSum (campaign spec.worldClass length slots f)
        (campaignStart spec.worldClass length slots f) spec.pay A 0
        (2 * (slots + 1) * (length + 1)))
      (Finset.univ : Finset (Fin (slots + 1) → Fin N)).toList).sum = _
  rw [hToList]
  have hEach : (∑ f : Fin (slots + 1) → Fin N,
      worldStreamSum (campaign spec.worldClass length slots f)
        (campaignStart spec.worldClass length slots f) spec.pay A 0
        (2 * (slots + 1) * (length + 1))) =
      ∑ f : Fin (slots + 1) → Fin N, ∑ slot : Fin (slots + 1),
        ((if spec.slotHit slots A f 0 slot then (1 : ℚ) else 0) +
          (if spec.slotHit slots A f 1 slot then (1 : ℚ) else 0)) :=
    Finset.sum_congr rfl fun f _ => spec.worldStreamSum_twoCycles slots f A
  rw [hEach, Finset.sum_comm]

theorem classStreamSum_all_from_cutoff_eq (slots : Nat) (A : Kernel.Agent interface)
    (cutoff : Nat) (hCut : cutoff ≤ length) :
    classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
        spec.pay A cutoff (2 * (slots + 1) * (length + 1)) =
      classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
        spec.pay A 0 (2 * (slots + 1) * (length + 1)) := by
  unfold classStreamSum
  congr 1
  apply List.map_congr_left
  intro f _
  exact spec.worldStreamSum_from_cutoff_eq slots f A cutoff hCut

def nextFinN {interface : Interface} {length N : Nat}
    (spec : SlotCodeSpec interface length N) (x : Fin N) : Fin N :=
  ⟨(x.val + 1) % N, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_two spec.nGeTwo)⟩

theorem nextFinN_ne (x : Fin N) : spec.nextFinN x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [nextFinN] at hv
  have hx := x.isLt
  have h2 := spec.nGeTwo
  by_cases hLast : x.val + 1 < N
  · rw [Nat.mod_eq_of_lt hLast] at hv; omega
  · have hEq : x.val + 1 = N := by omega
    rw [hEq, Nat.mod_self] at hv; omega

def slotSplitEquiv (N slots : Nat) (s : Fin (slots + 1)) :
    (Fin (slots + 1) → Fin N) ≃ (Fin N × ({j : Fin (slots + 1) // j ≠ s} → Fin N)) where
  toFun f := (f s, fun j => f j.1)
  invFun p j := if h : j = s then p.1 else p.2 ⟨j, h⟩
  left_inv f := by
    funext j
    by_cases h : j = s
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨x, rest⟩
    ext
    · simp
    · rename_i j
      simp [j.2]

theorem sum_fin_indicator_eq_one (c : Fin N) :
    (∑ x : Fin N, if decide (c = x) then (1 : ℚ) else 0) = 1 := by
  have hEq : (∑ x : Fin N, if decide (c = x) then (1 : ℚ) else 0) =
      ∑ x : Fin N, if x = c then (1 : ℚ) else 0 :=
    Finset.sum_congr rfl fun x _ => by
      by_cases h : x = c
      · subst h; simp
      · have hne : c ≠ x := fun he => h he.symm
        simp [h, hne]
  rw [hEq, Finset.sum_ite_eq' Finset.univ c]
  simp

theorem slice_twoCycle_le_three (slots : Nat) (A : Kernel.Agent interface)
    (s : Fin (slots + 1)) (rest : {j : Fin (slots + 1) // j ≠ s} → Fin N) :
    let fOf : Fin N → (Fin (slots + 1) → Fin N) :=
      fun x => (slotSplitEquiv N slots s).symm (x, rest)
    let a0 := spec.slotCode slots A (fOf ⟨0, by have := spec.nGeTwo; omega⟩) 0 s
    let a1 := spec.slotCode slots A (fOf (spec.nextFinN a0)) 1 s
    (∑ x : Fin N,
        ((if spec.slotHit slots A (fOf x) 0 s then (1 : ℚ) else 0) +
          (if spec.slotHit slots A (fOf x) 1 s then (1 : ℚ) else 0))) ≤ 3 ∧
      ((∑ x : Fin N,
        ((if spec.slotHit slots A (fOf x) 0 s then (1 : ℚ) else 0) +
          (if spec.slotHit slots A (fOf x) 1 s then (1 : ℚ) else 0))) = 3 →
        spec.slotCode slots A (fOf a0) 1 s = a0 ∧ a1 ≠ a0) := by
  intro fOf a0 a1
  have hOther : ∀ x y : Fin N, ∀ j : Fin (slots + 1), j ≠ s → fOf x j = fOf y j := by
    intro x y j hj; simp [fOf, slotSplitEquiv, hj]
  have hSelf : ∀ x : Fin N, fOf x s = x := fun x => by simp [fOf, slotSplitEquiv]
  have hCode0 : ∀ x : Fin N, spec.slotCode slots A (fOf x) 0 s = a0 := fun x =>
    spec.slotCode_eq_of_mem_eq slots A (fOf x) (fOf ⟨0, by have := spec.nGeTwo; omega⟩) 0 s
      (spec.memoryAt_cycle0_slot_eq_of_prefix slots A _ _ s
        fun j hj => hOther x _ j (fun he => by rw [he] at hj; exact Nat.lt_irrefl _ hj))
  have hCode1Miss : ∀ x : Fin N, x ≠ a0 → spec.slotCode slots A (fOf x) 1 s = a1 := by
    intro x hx
    apply spec.slotCode_eq_of_mem_eq slots A (fOf x) (fOf (spec.nextFinN a0)) 1 s
    apply spec.memoryAt_slot_eq_of_prefix slots A _ _ 1 _ s.val s.isLt
      (fun j hj => hOther x _ j (fun he => by rw [he] at hj; exact Nat.lt_irrefl _ hj))
    exact spec.memoryAt_cycle1_start_eq_of_miss slots A (fOf x) (fOf (spec.nextFinN a0)) s
      (hOther x _) (by rw [hCode0 x, hSelf x]; exact hx.symm)
      (by rw [hCode0 (spec.nextFinN a0), hSelf]; exact (spec.nextFinN_ne a0).symm)
  have hSum0 : (∑ x : Fin N, if spec.slotHit slots A (fOf x) 0 s then (1 : ℚ) else 0) = 1 := by
    have hR : (∑ x : Fin N, if spec.slotHit slots A (fOf x) 0 s then (1 : ℚ) else 0) =
        ∑ x : Fin N, if decide (a0 = x) then (1 : ℚ) else 0 :=
      Finset.sum_congr rfl fun x _ => by unfold slotHit; rw [hCode0 x, hSelf x]
    rw [hR]; exact sum_fin_indicator_eq_one a0
  have hSum1Split : (∑ x : Fin N, if spec.slotHit slots A (fOf x) 1 s then (1 : ℚ) else 0) =
      (if decide (spec.slotCode slots A (fOf a0) 1 s = a0) then (1 : ℚ) else 0) +
      (∑ x ∈ Finset.univ.erase a0, if decide (a1 = x) then (1 : ℚ) else 0) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a0)]
    congr 1
    · unfold slotHit; rw [hSelf a0]
    · exact Finset.sum_congr rfl fun x hx => by
        have hNe : x ≠ a0 := (Finset.mem_erase.mp hx).1
        unfold slotHit; rw [hCode1Miss x hNe, hSelf x]
  have hEraseSum : (∑ x ∈ Finset.univ.erase a0, if decide (a1 = x) then (1 : ℚ) else 0) =
      if a1 = a0 then (0 : ℚ) else 1 := by
    have hAll := sum_fin_indicator_eq_one a1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a0)] at hAll
    by_cases hEq : a1 = a0
    · rw [hEq, decide_eq_true rfl, ite_eq_left rfl] at hAll
      rw [ite_eq_left hEq]
      have hZero : (∑ x ∈ Finset.univ.erase a0, if decide (a1 = x) then (1 : ℚ) else 0) =
          (∑ x ∈ Finset.univ.erase a0, if decide (a0 = x) then (1 : ℚ) else 0) := by
        rw [hEq]
      linarith
    · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true, zero_add] at hAll
      rw [ite_eq_right hEq]
      exact hAll
  have hTot : (∑ x : Fin N,
      ((if spec.slotHit slots A (fOf x) 0 s then (1 : ℚ) else 0) +
        (if spec.slotHit slots A (fOf x) 1 s then (1 : ℚ) else 0))) =
      1 + ((if decide (spec.slotCode slots A (fOf a0) 1 s = a0) then (1 : ℚ) else 0) +
        (if a1 = a0 then (0 : ℚ) else 1)) := by
    rw [Finset.sum_add_distrib, hSum0, hSum1Split, hEraseSum]
  rw [hTot]
  constructor
  · by_cases h1 : spec.slotCode slots A (fOf a0) 1 s = a0
    · by_cases h2 : a1 = a0
      · simp only [h1, h2, decide_true, ↓reduceIte]; norm_num
      · simp only [h1, h2, decide_true, ↓reduceIte]; norm_num
    · by_cases h2 : a1 = a0
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]; norm_num
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]; norm_num
  · intro hEq3
    by_cases h1 : spec.slotCode slots A (fOf a0) 1 s = a0
    · by_cases h2 : a1 = a0
      · simp only [h1, h2, decide_true, ↓reduceIte] at hEq3; norm_num at hEq3
      · exact ⟨h1, h2⟩
    · by_cases h2 : a1 = a0
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte] at hEq3
        norm_num at hEq3
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte] at hEq3
        norm_num at hEq3

theorem classStreamSum_le_three_mul (slots : Nat) (A : Kernel.Agent interface) :
    classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
        spec.pay A 0 (2 * (slots + 1) * (length + 1)) ≤
      3 * ((slots + 1 : Nat) : ℚ) * ((N : ℚ) ^ slots) := by
  rw [spec.classStreamSum_all_eq_sum]
  have hCardRest : ∀ s : Fin (slots + 1),
      Fintype.card ({j : Fin (slots + 1) // j ≠ s} → Fin N) = N ^ slots := fun s => by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
    have hOne : Fintype.card {j : Fin (slots + 1) // j = s} = 1 :=
      Fintype.card_unique
    rw [hOne]; simp
  have hPerSlot : ∀ s : Fin (slots + 1),
      (∑ f : Fin (slots + 1) → Fin N,
        ((if spec.slotHit slots A f 0 s then (1 : ℚ) else 0) +
          (if spec.slotHit slots A f 1 s then (1 : ℚ) else 0))) ≤ 3 * ((N : ℚ) ^ slots) := by
    intro s
    rw [Fintype.sum_equiv (slotSplitEquiv N slots s) _ (fun p =>
      (if spec.slotHit slots A ((slotSplitEquiv N slots s).symm p) 0 s then (1 : ℚ) else 0) +
        (if spec.slotHit slots A ((slotSplitEquiv N slots s).symm p) 1 s then (1 : ℚ) else 0))
      (fun f => by simp), Fintype.sum_prod_type_right]
    have hLe : (∑ rest : {j : Fin (slots + 1) // j ≠ s} → Fin N,
        ∑ x : Fin N,
          ((if spec.slotHit slots A ((slotSplitEquiv N slots s).symm (x, rest)) 0 s
              then (1 : ℚ) else 0) +
            (if spec.slotHit slots A ((slotSplitEquiv N slots s).symm (x, rest)) 1 s
              then (1 : ℚ) else 0))) ≤
        ∑ _rest : {j : Fin (slots + 1) // j ≠ s} → Fin N, (3 : ℚ) :=
      Finset.sum_le_sum fun rest _ => (spec.slice_twoCycle_le_three slots A s rest).1
    refine le_trans hLe ?_
    rw [Finset.sum_const, Finset.card_univ, hCardRest s, nsmul_eq_mul, mul_comm]
    norm_cast
  have hAll := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin (slots + 1)))) =>
    hPerSlot s
  refine le_trans hAll ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf; rfl

theorem classStreamSum_eq_three_imp_slice_eq (slots : Nat) (A : Kernel.Agent interface)
    (hEq : classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
        spec.pay A 0 (2 * (slots + 1) * (length + 1)) =
      3 * ((slots + 1 : Nat) : ℚ) * ((N : ℚ) ^ slots))
    (f : Fin (slots + 1) → Fin N) (s : Fin (slots + 1)) :
    (spec.slotCode slots A f 0 s = f s →
      spec.slotCode slots A f 1 s = spec.slotCode slots A f 0 s) ∧
    (spec.slotCode slots A f 0 s ≠ f s →
      spec.slotCode slots A f 1 s ≠ spec.slotCode slots A f 0 s) := by
  have hCardRest : ∀ s' : Fin (slots + 1),
      Fintype.card ({j : Fin (slots + 1) // j ≠ s'} → Fin N) = N ^ slots := fun s' => by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
    have hOne : Fintype.card {j : Fin (slots + 1) // j = s'} = 1 := Fintype.card_unique
    rw [hOne]; simp
  let slotSum : Fin (slots + 1) → ℚ := fun s' =>
    ∑ g : Fin (slots + 1) → Fin N,
      ((if spec.slotHit slots A g 0 s' then (1 : ℚ) else 0) +
        (if spec.slotHit slots A g 1 s' then (1 : ℚ) else 0))
  have hSlotLe : ∀ s' : Fin (slots + 1), slotSum s' ≤ 3 * ((N : ℚ) ^ slots) := fun s' => by
    dsimp only [slotSum]
    rw [Fintype.sum_equiv (slotSplitEquiv N slots s') _ (fun p =>
      (if spec.slotHit slots A ((slotSplitEquiv N slots s').symm p) 0 s' then (1 : ℚ) else 0) +
        (if spec.slotHit slots A ((slotSplitEquiv N slots s').symm p) 1 s' then (1 : ℚ) else 0))
      (fun g => by simp), Fintype.sum_prod_type_right]
    refine le_trans (Finset.sum_le_sum fun rest _ =>
      (spec.slice_twoCycle_le_three slots A s' rest).1) ?_
    rw [Finset.sum_const, Finset.card_univ, hCardRest s', nsmul_eq_mul, mul_comm]; norm_cast
  have hSumSlots : (∑ s' : Fin (slots + 1), slotSum s') =
      ∑ _s' : Fin (slots + 1), (3 * ((N : ℚ) ^ slots)) := by
    rw [← spec.classStreamSum_all_eq_sum slots A, hEq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hSlotEq : slotSum s = 3 * ((N : ℚ) ^ slots) := by
    by_contra hNe
    have hLt : slotSum s < 3 * ((N : ℚ) ^ slots) := lt_of_le_of_ne (hSlotLe s) hNe
    have hStrict := Finset.sum_lt_sum (fun s' _ => hSlotLe s') ⟨s, Finset.mem_univ s, hLt⟩
    exact lt_irrefl _ (hSumSlots ▸ hStrict)
  let rest : {j : Fin (slots + 1) // j ≠ s} → Fin N := fun j => f j.1
  let sliceVal : ({j : Fin (slots + 1) // j ≠ s} → Fin N) → ℚ := fun r =>
    ∑ x : Fin N,
      ((if spec.slotHit slots A ((slotSplitEquiv N slots s).symm (x, r)) 0 s
          then (1 : ℚ) else 0) +
        (if spec.slotHit slots A ((slotSplitEquiv N slots s).symm (x, r)) 1 s
          then (1 : ℚ) else 0))
  have hSliceSum : (∑ r : {j : Fin (slots + 1) // j ≠ s} → Fin N, sliceVal r) =
      ∑ _r : {j : Fin (slots + 1) // j ≠ s} → Fin N, (3 : ℚ) := by
    have hRew : slotSum s = ∑ r : {j : Fin (slots + 1) // j ≠ s} → Fin N, sliceVal r := by
      dsimp only [slotSum, sliceVal]
      rw [Fintype.sum_equiv (slotSplitEquiv N slots s) _ (fun p =>
        (if spec.slotHit slots A ((slotSplitEquiv N slots s).symm p) 0 s then (1 : ℚ) else 0) +
          (if spec.slotHit slots A ((slotSplitEquiv N slots s).symm p) 1 s then (1 : ℚ) else 0))
        (fun g => by simp), Fintype.sum_prod_type_right]
    rw [← hRew, hSlotEq, Finset.sum_const, Finset.card_univ, hCardRest s, nsmul_eq_mul, mul_comm]
    norm_cast
  have hRestEq : sliceVal rest = 3 := by
    by_contra hNe
    have hLt : sliceVal rest < 3 :=
      lt_of_le_of_ne (spec.slice_twoCycle_le_three slots A s rest).1 hNe
    have hStrict := Finset.sum_lt_sum
      (fun r _ => (spec.slice_twoCycle_le_three slots A s r).1)
      ⟨rest, Finset.mem_univ rest, hLt⟩
    exact lt_irrefl _ (hSliceSum ▸ hStrict)
  have hCond := (spec.slice_twoCycle_le_three slots A s rest).2 hRestEq
  have hfEq : (slotSplitEquiv N slots s).symm (f s, rest) = f :=
    (slotSplitEquiv N slots s).left_inv f
  let fOf : Fin N → (Fin (slots + 1) → Fin N) :=
    fun x => (slotSplitEquiv N slots s).symm (x, rest)
  let a0 := spec.slotCode slots A (fOf ⟨0, by have := spec.nGeTwo; omega⟩) 0 s
  have hOther : ∀ x y : Fin N, ∀ j : Fin (slots + 1), j ≠ s → fOf x j = fOf y j := by
    intro x y j hj; simp [fOf, slotSplitEquiv, hj]
  have hSelf : ∀ x : Fin N, fOf x s = x := fun x => by simp [fOf, slotSplitEquiv]
  have hCode0F : spec.slotCode slots A f 0 s = a0 := by
    rw [← hfEq]
    exact spec.slotCode_eq_of_mem_eq slots A (fOf (f s))
      (fOf ⟨0, by have := spec.nGeTwo; omega⟩) 0 s
      (spec.memoryAt_cycle0_slot_eq_of_prefix slots A _ _ s
        fun j hj => hOther _ _ j (fun he => by rw [he] at hj; exact Nat.lt_irrefl _ hj))
  constructor
  · intro hHit
    rw [hCode0F] at hHit ⊢
    have hFIsA0 : f = fOf a0 := by rw [← hfEq, ← hHit]
    rw [hFIsA0]; exact hCond.1
  · intro hMiss
    rw [hCode0F] at hMiss ⊢
    have hNeA0 : f s ≠ a0 := hMiss.symm
    have hCode1Same : spec.slotCode slots A f 1 s =
        spec.slotCode slots A (fOf (spec.nextFinN a0)) 1 s := by
      rw [← hfEq]
      apply spec.slotCode_eq_of_mem_eq slots A (fOf (f s)) (fOf (spec.nextFinN a0)) 1 s
      apply spec.memoryAt_slot_eq_of_prefix slots A _ _ 1 _ s.val s.isLt
        (fun j hj => hOther _ _ j (fun he => by rw [he] at hj; exact Nat.lt_irrefl _ hj))
      exact spec.memoryAt_cycle1_start_eq_of_miss slots A (fOf (f s)) (fOf (spec.nextFinN a0)) s
        (hOther _ _) (by dsimp only [fOf]; rw [hfEq, hCode0F]; exact hMiss)
        (by
          have hC0 : spec.slotCode slots A (fOf (spec.nextFinN a0)) 0 s = a0 :=
            spec.slotCode_eq_of_mem_eq slots A _ _ 0 s
              (spec.memoryAt_cycle0_slot_eq_of_prefix slots A _ _ s
                fun j hj => hOther _ _ j (fun he => by rw [he] at hj; exact Nat.lt_irrefl _ hj))
          rw [hC0, hSelf]; exact (spec.nextFinN_ne a0).symm)
    rw [hCode1Same]; exact hCond.2

def prefixAssign (slots : Nat) (A : Kernel.Agent interface)
    (v : Fin (slots + 1) → Bool) : Nat → (Fin (slots + 1) → Fin N)
  | 0 => fun _ => ⟨0, by have := spec.nGeTwo; omega⟩
  | k + 1 =>
    let prev := prefixAssign slots A v k
    if hk : k < slots + 1 then
      let a0 := spec.slotCode slots A prev 0 ⟨k, hk⟩
      fun j => if j = ⟨k, hk⟩ then (if v ⟨k, hk⟩ then a0 else spec.nextFinN a0) else prev j
    else prev

theorem prefixAssign_stable (slots : Nat) (A : Kernel.Agent interface)
    (v : Fin (slots + 1) → Bool) :
    ∀ k m (j : Fin (slots + 1)), j.val < k → k ≤ m →
      prefixAssign spec slots A v m j = prefixAssign spec slots A v k j := by
  intro k m
  induction m with
  | zero => intro j hj hkm; omega
  | succ m ih =>
    intro j hj hkm
    by_cases hEq : k = m + 1
    · rw [hEq]
    · have hLe : k ≤ m := by omega
      have hStep : prefixAssign spec slots A v (m + 1) j = prefixAssign spec slots A v m j := by
        simp only [prefixAssign]
        by_cases hm : m < slots + 1
        · rw [dite_eq_left hm]
          have hNe : j ≠ ⟨m, hm⟩ := fun hjm => by
            have hV := congrArg Fin.val hjm
            dsimp only at hV
            omega
          exact ite_eq_right hNe
        · rw [dite_eq_right hm]
      exact hStep.trans (ih j hj hLe)

theorem prefixAssign_agree (slots : Nat) (A : Kernel.Agent interface)
    (v w : Fin (slots + 1) → Bool) :
    ∀ k, (∀ j : Fin (slots + 1), j.val < k → v j = w j) →
      prefixAssign spec slots A v k = prefixAssign spec slots A w k
  | 0, _ => rfl
  | k + 1, hPre => by
    have ih := prefixAssign_agree slots A v w k (fun j hj => hPre j (Nat.lt_succ_of_lt hj))
    simp only [prefixAssign]
    rw [ih]
    by_cases hk : k < slots + 1
    · rw [dite_eq_left hk, dite_eq_left hk]
      funext j
      by_cases hj : j = ⟨k, hk⟩
      · subst hj
        rw [ite_eq_left rfl, ite_eq_left rfl, hPre ⟨k, hk⟩ (Nat.lt_succ_self k)]
      · rw [ite_eq_right hj, ite_eq_right hj]
    · rw [dite_eq_right hk, dite_eq_right hk]

theorem memoryWithin_classStreamSum_lt (slots bits : Nat) (hSmall : bits < slots + 1)
    (B : Kernel.Agent interface) (hMem : MemoryWithin B bits) :
    classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
        spec.pay B 0 (2 * (slots + 1) * (length + 1)) <
      3 * ((slots + 1 : Nat) : ℚ) * ((N : ℚ) ^ slots) := by
  apply lt_of_le_of_ne (spec.classStreamSum_le_three_mul slots B)
  intro hEq
  obtain ⟨embed⟩ := hMem
  let build : (Fin (slots + 1) → Bool) → (Fin (slots + 1) → Fin N) :=
    fun v => spec.prefixAssign slots B v (slots + 1)
  let mem1 : (Fin (slots + 1) → Bool) → Fin (2 ^ bits) := fun v =>
    embed (memoryAt (campaign spec.worldClass length slots (build v)) B
      (campaignStart spec.worldClass length slots (build v)) (campaignTime length slots 1 0))
  have hCardLt : Fintype.card (Fin (2 ^ bits)) < Fintype.card (Fin (slots + 1) → Bool) := by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact Nat.pow_lt_pow_right (by decide) hSmall
  obtain ⟨v, w, hNe, hMemEq⟩ := Fintype.exists_ne_map_eq_of_card_lt mem1 hCardLt
  have hDiffExists : ∃ k : Nat, ∃ hk : k < slots + 1, v ⟨k, hk⟩ ≠ w ⟨k, hk⟩ := by
    by_contra hAll
    apply hNe
    funext s
    by_contra hDiff
    exact hAll ⟨s.val, s.isLt, hDiff⟩
  classical
  let k := Nat.find hDiffExists
  obtain ⟨hk, hDiffK⟩ := Nat.find_spec hDiffExists
  let s : Fin (slots + 1) := ⟨k, hk⟩
  have hPreVW : ∀ j : Fin (slots + 1), j.val < k → v j = w j := by
    intro j hj
    by_contra hNeJ
    exact Nat.find_min hDiffExists hj ⟨j.isLt, hNeJ⟩
  have hPreAssign : spec.prefixAssign slots B v k = spec.prefixAssign slots B w k :=
    prefixAssign_agree spec slots B v w k hPreVW
  have hBuildPre : ∀ j : Fin (slots + 1), j.val < s.val → build v j = build w j :=
    fun j hj => by
    dsimp only [build]
    rw [prefixAssign_stable spec slots B v k (slots + 1) j hj (Nat.le_of_lt hk),
      prefixAssign_stable spec slots B w k (slots + 1) j hj (Nat.le_of_lt hk), hPreAssign]
  have hBuildAt : ∀ u : Fin (slots + 1) → Bool,
      let a0 := spec.slotCode slots B (spec.prefixAssign slots B u k) 0 s
      build u s = (if u s then a0 else spec.nextFinN a0) ∧
        spec.slotCode slots B (build u) 0 s = a0 := by
    intro u
    have hStab : build u s = spec.prefixAssign slots B u (k + 1) s :=
      prefixAssign_stable spec slots B u (k + 1) (slots + 1) s (Nat.lt_succ_self k) hk
    have hCodeEq : spec.slotCode slots B (build u) 0 s =
        spec.slotCode slots B (spec.prefixAssign slots B u k) 0 s :=
      spec.slotCode_eq_of_mem_eq slots B (build u) (spec.prefixAssign slots B u k) 0 s
        (spec.memoryAt_cycle0_slot_eq_of_prefix slots B _ _ s fun j hj =>
          prefixAssign_stable spec slots B u k (slots + 1) j hj (Nat.le_of_lt hk))
    refine ⟨?_, hCodeEq⟩
    rw [hStab]
    simp only [prefixAssign]
    rw [dite_eq_left hk]
    simp [s]
  have hVAt := hBuildAt v
  have hWAt := hBuildAt w
  have hA0Eq : spec.slotCode slots B (build v) 0 s = spec.slotCode slots B (build w) 0 s := by
    rw [hVAt.2, hWAt.2, hPreAssign]
  have hMem1Eq : memoryAt (campaign spec.worldClass length slots (build v)) B
      (campaignStart spec.worldClass length slots (build v)) (campaignTime length slots 1 0) =
      memoryAt (campaign spec.worldClass length slots (build w)) B
      (campaignStart spec.worldClass length slots (build w)) (campaignTime length slots 1 0) :=
    embed.injective hMemEq
  have hCode1Eq : spec.slotCode slots B (build v) 1 s = spec.slotCode slots B (build w) 1 s :=
    spec.slotCode_eq_of_mem_eq slots B (build v) (build w) 1 s
      (spec.memoryAt_slot_eq_of_prefix slots B (build v) (build w) 1 hMem1Eq s.val s.isLt
        hBuildPre)
  have hCondV := spec.classStreamSum_eq_three_imp_slice_eq slots B hEq (build v) s
  have hCondW := spec.classStreamSum_eq_three_imp_slice_eq slots B hEq (build w) s
  cases hv : v s <;> cases hw : w s
  · exact hDiffK (hv.trans hw.symm)
  · have hMissV : spec.slotCode slots B (build v) 0 s ≠ build v s := by
      rw [hVAt.1, hv, hVAt.2]; exact (spec.nextFinN_ne _).symm
    have hHitW : spec.slotCode slots B (build w) 0 s = build w s := by
      rw [hWAt.1, hw, hWAt.2]; rfl
    have h1 := hCondV.2 hMissV
    have h2 := hCondW.1 hHitW
    rw [hCode1Eq, hA0Eq] at h1
    exact h1 h2
  · have hHitV : spec.slotCode slots B (build v) 0 s = build v s := by
      rw [hVAt.1, hv, hVAt.2]; rfl
    have hMissW : spec.slotCode slots B (build w) 0 s ≠ build w s := by
      rw [hWAt.1, hw, hWAt.2]; exact (spec.nextFinN_ne _).symm
    have h1 := hCondV.1 hHitV
    have h2 := hCondW.2 hMissW
    rw [← hCode1Eq, ← hA0Eq] at h2
    exact h2 h1
  · exact hDiffK (hv.trans hw.symm)


def code0 {interface : Interface} {length N : Nat}
    (spec : SlotCodeSpec interface length N) : Fin N :=
  ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two spec.nGeTwo⟩

def code1 {interface : Interface} {length N : Nat}
    (spec : SlotCodeSpec interface length N) : Fin N :=
  ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two spec.nGeTwo⟩

theorem code0_ne_code1 : spec.code0 ≠ spec.code1 := by
  intro h; have hv := congrArg Fin.val h; dsimp only [code0, code1] at hv; omega

theorem worldStreamSum_from_slot1_eq (slots : Nat) (assignment : Fin (slots + 1) → Fin N)
    (A : Kernel.Agent interface) :
    worldStreamSum (campaign spec.worldClass length slots assignment)
        (campaignStart spec.worldClass length slots assignment) spec.pay A 0
        (2 * (slots + 1) * (length + 1)) =
      (if spec.slotHit slots A assignment 0 0 then (1 : ℚ) else 0) +
        worldStreamSum (campaign spec.worldClass length slots assignment)
          (campaignStart spec.worldClass length slots assignment) spec.pay A (length + 1)
          (2 * (slots + 1) * (length + 1)) := by
  have hLe : length + 1 ≤ 2 * (slots + 1) * (length + 1) := by
    have h2 : 1 ≤ 2 * (slots + 1) := by omega
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (length + 1) h2
  have hSplit : 2 * (slots + 1) * (length + 1) =
      (length + 1) + (2 * (slots + 1) * (length + 1) - (length + 1)) :=
    (Nat.add_sub_cancel' hLe).symm
  unfold worldStreamSum
  simp only [Nat.sub_zero, Nat.zero_add]
  conv_lhs => rw [hSplit, List.range_add, List.map_append, List.sum_append, List.map_map]
  congr 1
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hPrefix0 : ((List.range length).map fun offset =>
      spec.pay (perceptAt (campaign spec.worldClass length slots assignment) A
        (campaignStart spec.worldClass length slots assignment) offset)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have h0 := spec.campaign_slot_pay_lt slots assignment A 0 0 t (List.mem_range.mp ht)
    simpa [campaignTime] using h0
  rw [hPrefix0, zero_add]
  have hEnd := spec.campaign_slot_pay_end slots assignment A 0 0
  simpa [campaignTime] using hEnd

theorem classStreamSum_all_from_slot1_eq (slots : Nat) (A : Kernel.Agent interface) :
    classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
        spec.pay A (length + 1) (2 * (slots + 1) * (length + 1)) =
      classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
          spec.pay A 0 (2 * (slots + 1) * (length + 1)) -
        ((N : ℚ) ^ slots) := by
  have hToList : ∀ fromStep,
      classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
          spec.pay A fromStep (2 * (slots + 1) * (length + 1)) =
        ∑ f : Fin (slots + 1) → Fin N,
          worldStreamSum (campaign spec.worldClass length slots f)
            (campaignStart spec.worldClass length slots f) spec.pay A fromStep
            (2 * (slots + 1) * (length + 1)) := by
    intro fromStep
    unfold classStreamSum allAssignments
    change (List.map (fun f =>
        worldStreamSum (campaign spec.worldClass length slots f)
          (campaignStart spec.worldClass length slots f) spec.pay A fromStep
          (2 * (slots + 1) * (length + 1)))
        (Finset.univ : Finset (Fin (slots + 1) → Fin N)).toList).sum = _
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hToList (length + 1), hToList 0]
  have hSumSplit : (∑ f : Fin (slots + 1) → Fin N,
      worldStreamSum (campaign spec.worldClass length slots f)
        (campaignStart spec.worldClass length slots f) spec.pay A 0
        (2 * (slots + 1) * (length + 1))) =
      (∑ f : Fin (slots + 1) → Fin N,
        if spec.slotHit slots A f 0 0 then (1 : ℚ) else 0) +
      (∑ f : Fin (slots + 1) → Fin N,
        worldStreamSum (campaign spec.worldClass length slots f)
          (campaignStart spec.worldClass length slots f) spec.pay A (length + 1)
          (2 * (slots + 1) * (length + 1))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => spec.worldStreamSum_from_slot1_eq slots f A
  have hSlot0 : (∑ f : Fin (slots + 1) → Fin N,
      if spec.slotHit slots A f 0 0 then (1 : ℚ) else 0) = ((N : ℚ) ^ slots) := by
    let c0 : Fin N := spec.codeOf (stateAt spec.refWorld (A.resume A.initial) spec.start length)
    have hCode0 : ∀ f : Fin (slots + 1) → Fin N, spec.slotCode slots A f 0 0 = c0 := by
      intro f
      rw [spec.slotCode_eq_ref]
      simp [campaignTime, memoryAt, loop, c0]
    have hCardRest : Fintype.card ({j : Fin (slots + 1) // j ≠ 0} → Fin N) = N ^ slots := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
      have hOne : Fintype.card {j : Fin (slots + 1) // j = 0} = 1 := Fintype.card_unique
      rw [hOne]; simp
    rw [Fintype.sum_equiv (slotSplitEquiv N slots 0) _
      (fun p => if spec.slotHit slots A ((slotSplitEquiv N slots 0).symm p) 0 0
        then (1 : ℚ) else 0)
      (fun f => by simp), Fintype.sum_prod_type_right]
    have hInner : ∀ rest : {j : Fin (slots + 1) // j ≠ 0} → Fin N,
        (∑ x : Fin N,
          if spec.slotHit slots A ((slotSplitEquiv N slots 0).symm (x, rest)) 0 0
            then (1 : ℚ) else 0) = 1 := by
      intro rest
      have hTerm : ∀ x : Fin N,
          (if spec.slotHit slots A ((slotSplitEquiv N slots 0).symm (x, rest)) 0 0
              then (1 : ℚ) else 0) =
            if decide (c0 = x) then (1 : ℚ) else 0 := by
        intro x
        unfold slotHit
        rw [hCode0]
        have hS : (slotSplitEquiv N slots 0).symm (x, rest) 0 = x := by simp [slotSplitEquiv]
        rw [hS]
      rw [Finset.sum_congr rfl fun x _ => hTerm x]
      exact sum_fin_indicator_eq_one c0
    rw [Finset.sum_congr rfl fun rest _ => hInner rest, Finset.sum_const, Finset.card_univ,
      hCardRest, nsmul_eq_mul, mul_one]
    norm_cast
  rw [hSumSplit, hSlot0]
  ring

theorem experienceFree_classStreamSum_eq (slots : Nat) (rival : Kernel.Agent interface)
    (hFree : ExperienceFree rival) :
    classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
        spec.pay rival 0 (2 * (slots + 1) * (length + 1)) =
      2 * ((slots + 1 : Nat) : ℚ) * ((N : ℚ) ^ slots) := by
  let f0 : Fin (slots + 1) → Fin N := fun _ => spec.code0
  obtain ⟨adv, law⟩ := hFree
  have hCodeConst : ∀ (f : Fin (slots + 1) → Fin N) (c : Nat) (s : Fin (slots + 1)),
      spec.slotCode slots rival f c s = spec.slotCode slots rival f0 c s := by
    intro f c s
    apply spec.slotCode_eq_of_mem_eq slots rival f f0 c s
    rw [experienceFree_memoryAt law, experienceFree_memoryAt law]
  rw [spec.classStreamSum_all_eq_sum]
  have hCardRest : ∀ s : Fin (slots + 1),
      Fintype.card ({j : Fin (slots + 1) // j ≠ s} → Fin N) = N ^ slots := fun s => by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
    have hOne : Fintype.card {j : Fin (slots + 1) // j = s} = 1 := Fintype.card_unique
    rw [hOne]; simp
  have hPerSlot : ∀ s : Fin (slots + 1),
      (∑ f : Fin (slots + 1) → Fin N,
        ((if spec.slotHit slots rival f 0 s then (1 : ℚ) else 0) +
          (if spec.slotHit slots rival f 1 s then (1 : ℚ) else 0))) =
        2 * ((N : ℚ) ^ slots) := by
    intro s
    rw [Fintype.sum_equiv (slotSplitEquiv N slots s) _ (fun p =>
      (if spec.slotHit slots rival ((slotSplitEquiv N slots s).symm p) 0 s then (1 : ℚ) else 0) +
        (if spec.slotHit slots rival ((slotSplitEquiv N slots s).symm p) 1 s then (1 : ℚ) else 0))
      (fun f => by simp), Fintype.sum_prod_type_right]
    have hInner : ∀ rest : {j : Fin (slots + 1) // j ≠ s} → Fin N,
        (∑ x : Fin N,
          ((if spec.slotHit slots rival ((slotSplitEquiv N slots s).symm (x, rest)) 0 s
              then (1 : ℚ) else 0) +
            (if spec.slotHit slots rival ((slotSplitEquiv N slots s).symm (x, rest)) 1 s
              then (1 : ℚ) else 0))) = 2 := by
      intro rest
      have hTerm : ∀ x : Fin N,
          ((if spec.slotHit slots rival ((slotSplitEquiv N slots s).symm (x, rest)) 0 s
              then (1 : ℚ) else 0) +
            (if spec.slotHit slots rival ((slotSplitEquiv N slots s).symm (x, rest)) 1 s
              then (1 : ℚ) else 0)) =
            (if decide (spec.slotCode slots rival f0 0 s = x) then (1 : ℚ) else 0) +
              (if decide (spec.slotCode slots rival f0 1 s = x) then (1 : ℚ) else 0) := by
        intro x
        unfold slotHit
        rw [hCodeConst _ 0 s, hCodeConst _ 1 s]
        have hS : (slotSplitEquiv N slots s).symm (x, rest) s = x := by simp [slotSplitEquiv]
        rw [hS]
      rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_add_distrib,
        sum_fin_indicator_eq_one _, sum_fin_indicator_eq_one _]
      norm_num
    rw [Finset.sum_congr rfl fun rest _ => hInner rest, Finset.sum_const, Finset.card_univ,
      hCardRest s, nsmul_eq_mul, mul_comm]
    norm_cast
  rw [Finset.sum_congr rfl fun s _ => hPerSlot s, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem freezes_after_slot0_classStreamSum_le (slots : Nat) (rival : Kernel.Agent interface)
    (hFroz : FreezesOnClass (campaignClass spec.worldClass length slots) rival (length + 1)) :
    classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
        spec.pay rival 0 (2 * (slots + 1) * (length + 1)) ≤
      (2 * ((slots + 1 : Nat) : ℚ) + 1) * ((N : ℚ) ^ slots) := by
  let c0 : Fin N :=
    spec.codeOf (stateAt spec.refWorld (rival.resume rival.initial) spec.start length)
  let fHit : Fin (slots + 1) → Fin N := fun _ => c0
  let fMiss : Fin (slots + 1) → Fin N := fun _ => spec.nextFinN c0
  obtain ⟨advH, lawH⟩ := hFroz fHit
  obtain ⟨advM, lawM⟩ := hFroz fMiss
  have hMem1Eq : ∀ f : Fin (slots + 1) → Fin N,
      memoryAt (campaign spec.worldClass length slots f) rival
          (campaignStart spec.worldClass length slots f) (length + 1) =
        visitEnd rival spec.worldClass rival.initial (f 0) length := by
    intro f
    have hRet := congrArg Prod.snd (campaign_return (family := spec.worldClass) (assignment := f)
      (length := length) rival 0 rival.initial)
    exact hRet
  have hMemCut : ∀ f : Fin (slots + 1) → Fin N,
      memoryAt (campaign spec.worldClass length slots f) rival
          (campaignStart spec.worldClass length slots f) (length + 1) =
        if f 0 = c0 then
          memoryAt (campaign spec.worldClass length slots fHit) rival
            (campaignStart spec.worldClass length slots fHit) (length + 1)
        else
          memoryAt (campaign spec.worldClass length slots fMiss) rival
            (campaignStart spec.worldClass length slots fMiss) (length + 1) := by
    intro f
    rw [hMem1Eq f, hMem1Eq fHit, hMem1Eq fMiss]
    by_cases hEq : f 0 = c0
    · rw [ite_eq_left hEq, hEq]
    · rw [ite_eq_right hEq]
      apply spec.visitEnd_eq_of_same_hit
      have hNe1 : c0 ≠ f 0 := fun h => hEq h.symm
      have hNe2 : c0 ≠ spec.nextFinN c0 := (spec.nextFinN_ne c0).symm
      change decide (c0 = f 0) = decide (c0 = spec.nextFinN c0)
      rw [decide_eq_false hNe1, decide_eq_false hNe2]
  have hMemGe : ∀ (f : Fin (slots + 1) → Fin N) (t : Nat), length + 1 ≤ t →
      memoryAt (campaign spec.worldClass length slots f) rival
          (campaignStart spec.worldClass length slots f) t =
        if f 0 = c0 then
          memoryAt (campaign spec.worldClass length slots fHit) rival
            (campaignStart spec.worldClass length slots fHit) t
        else
          memoryAt (campaign spec.worldClass length slots fMiss) rival
            (campaignStart spec.worldClass length slots fMiss) t := by
    intro f t ht
    have hSplit : t = (length + 1) + (t - (length + 1)) := (Nat.add_sub_cancel' ht).symm
    by_cases hEq : f 0 = c0
    · rw [ite_eq_left hEq]
      have hCut := (hMemCut f).trans (ite_eq_left hEq)
      have hLawF : ∀ (later : Nat) (p : Percept interface),
          (rival.act (advanced advH (memoryAt (campaign spec.worldClass length slots f) rival
              (campaignStart spec.worldClass length slots f) (length + 1)) later) p).2 =
            advH (advanced advH (memoryAt (campaign spec.worldClass length slots f) rival
              (campaignStart spec.worldClass length slots f) (length + 1)) later) := by
        rw [hCut]; exact lawH
      have h1 := (memoryAt_add (campaign spec.worldClass length slots f) rival
        (campaignStart spec.worldClass length slots f) (length + 1) (t - (length + 1))).trans
        (FreezesFrom.memoryAt_eq hLawF _ _ (t - (length + 1)))
      have h2 := (memoryAt_add (campaign spec.worldClass length slots fHit) rival
        (campaignStart spec.worldClass length slots fHit) (length + 1) (t - (length + 1))).trans
        (FreezesFrom.memoryAt_eq lawH _ _ (t - (length + 1)))
      rw [hSplit]
      exact h1.trans ((congrArg (fun m => advanced advH m (t - (length + 1))) hCut).trans h2.symm)
    · rw [ite_eq_right hEq]
      have hCut := (hMemCut f).trans (ite_eq_right hEq)
      have hLawF : ∀ (later : Nat) (p : Percept interface),
          (rival.act (advanced advM (memoryAt (campaign spec.worldClass length slots f) rival
              (campaignStart spec.worldClass length slots f) (length + 1)) later) p).2 =
            advM (advanced advM (memoryAt (campaign spec.worldClass length slots f) rival
              (campaignStart spec.worldClass length slots f) (length + 1)) later) := by
        rw [hCut]; exact lawM
      have h1 := (memoryAt_add (campaign spec.worldClass length slots f) rival
        (campaignStart spec.worldClass length slots f) (length + 1) (t - (length + 1))).trans
        (FreezesFrom.memoryAt_eq hLawF _ _ (t - (length + 1)))
      have h2 := (memoryAt_add (campaign spec.worldClass length slots fMiss) rival
        (campaignStart spec.worldClass length slots fMiss) (length + 1) (t - (length + 1))).trans
        (FreezesFrom.memoryAt_eq lawM _ _ (t - (length + 1)))
      rw [hSplit]
      exact h1.trans ((congrArg (fun m => advanced advM m (t - (length + 1))) hCut).trans h2.symm)
  have hCodeLater : ∀ (f : Fin (slots + 1) → Fin N) (c : Nat) (s : Fin (slots + 1)),
      (c ≠ 0 ∨ s ≠ 0) →
      spec.slotCode slots rival f c s =
        if f 0 = c0 then spec.slotCode slots rival fHit c s
        else spec.slotCode slots rival fMiss c s := by
    intro f c s hPos
    have hGe : length + 1 ≤ campaignTime length slots c s := by
      unfold campaignTime
      have hP : 1 ≤ c * (slots + 1) + s.val := by
        rcases hPos with hc | hs
        · have h1 : 1 * (slots + 1) ≤ c * (slots + 1) :=
            Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero hc)
          omega
        · have h1 : s.val ≠ 0 := fun hv => hs (Fin.ext hv)
          omega
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (length + 1) hP
    by_cases hEq : f 0 = c0
    · rw [ite_eq_left hEq]
      exact spec.slotCode_eq_of_mem_eq slots rival f fHit c s
        ((hMemGe f _ hGe).trans (ite_eq_left hEq))
    · rw [ite_eq_right hEq]
      exact spec.slotCode_eq_of_mem_eq slots rival f fMiss c s
        ((hMemGe f _ hGe).trans (ite_eq_right hEq))
  have hCode00 : ∀ f : Fin (slots + 1) → Fin N, spec.slotCode slots rival f 0 0 = c0 := by
    intro f; rw [spec.slotCode_eq_ref]; simp [campaignTime, memoryAt, loop, c0]
  rw [spec.classStreamSum_all_eq_sum]
  have hCardRest : ∀ s : Fin (slots + 1),
      Fintype.card ({j : Fin (slots + 1) // j ≠ s} → Fin N) = N ^ slots := fun s => by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
    have hOne : Fintype.card {j : Fin (slots + 1) // j = s} = 1 := Fintype.card_unique
    rw [hOne]; simp
  have hPerSlot : ∀ s : Fin (slots + 1),
      (∑ f : Fin (slots + 1) → Fin N,
        ((if spec.slotHit slots rival f 0 s then (1 : ℚ) else 0) +
          (if spec.slotHit slots rival f 1 s then (1 : ℚ) else 0))) ≤
        (if s = 0 then (3 : ℚ) else 2) * ((N : ℚ) ^ slots) := by
    intro s
    rw [Fintype.sum_equiv (slotSplitEquiv N slots s) _ (fun p =>
      (if spec.slotHit slots rival ((slotSplitEquiv N slots s).symm p) 0 s then (1 : ℚ) else 0) +
        (if spec.slotHit slots rival ((slotSplitEquiv N slots s).symm p) 1 s then (1 : ℚ) else 0))
      (fun f => by simp), Fintype.sum_prod_type_right]
    have hInner : ∀ rest : {j : Fin (slots + 1) // j ≠ s} → Fin N,
        (∑ x : Fin N,
          ((if spec.slotHit slots rival ((slotSplitEquiv N slots s).symm (x, rest)) 0 s
              then (1 : ℚ) else 0) +
            (if spec.slotHit slots rival ((slotSplitEquiv N slots s).symm (x, rest)) 1 s
              then (1 : ℚ) else 0))) ≤
          if s = 0 then (3 : ℚ) else 2 := by
      intro rest
      by_cases hs : s = 0
      · subst hs
        rw [ite_eq_left rfl]
        let cM := spec.slotCode slots rival fMiss 1 0
        have hTerm : ∀ x : Fin N,
            ((if spec.slotHit slots rival ((slotSplitEquiv N slots 0).symm (x, rest)) 0 0
                then (1 : ℚ) else 0) +
              (if spec.slotHit slots rival ((slotSplitEquiv N slots 0).symm (x, rest)) 1 0
                then (1 : ℚ) else 0)) ≤
              (if decide (c0 = x) then (1 : ℚ) else 0) +
                ((if decide (c0 = x) then (1 : ℚ) else 0) +
                  (if decide (cM = x) then (1 : ℚ) else 0)) := by
          intro x
          unfold slotHit
          rw [hCode00, hCodeLater _ 1 0 (Or.inl Nat.one_ne_zero)]
          have hS : (slotSplitEquiv N slots 0).symm (x, rest) 0 = x := by simp [slotSplitEquiv]
          rw [hS]
          by_cases hx : x = c0
          · rw [hx, ite_eq_left rfl, decide_eq_true rfl]
            simp only [↓reduceIte]
            have hInd : (if decide (spec.slotCode slots rival fHit 1 0 = c0)
                then (1 : ℚ) else 0) ≤ 1 := by split_ifs <;> norm_num
            have hNN : (0 : ℚ) ≤ if decide (cM = c0) then 1 else 0 := by
              split_ifs <;> norm_num
            linarith
          · rw [ite_eq_right hx]
            have hNe : c0 ≠ x := fun h => hx h.symm
            rw [decide_eq_false hNe]
            simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
            exact le_rfl
        have hSum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hTerm x
        have hRhs : (∑ x : Fin N,
            ((if decide (c0 = x) then (1 : ℚ) else 0) +
              ((if decide (c0 = x) then (1 : ℚ) else 0) +
                (if decide (cM = x) then (1 : ℚ) else 0)))) = 3 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            sum_fin_indicator_eq_one c0, sum_fin_indicator_eq_one cM]
          norm_num
        exact hSum.trans (le_of_eq hRhs)
      · rw [ite_eq_right hs]
        have h0Ne : (0 : Fin (slots + 1)) ≠ s := fun h => hs h.symm
        let r0 : Fin N := rest ⟨0, h0Ne⟩
        let k0 : Fin N :=
          if r0 = c0 then spec.slotCode slots rival fHit 0 s
          else spec.slotCode slots rival fMiss 0 s
        let k1 : Fin N :=
          if r0 = c0 then spec.slotCode slots rival fHit 1 s
          else spec.slotCode slots rival fMiss 1 s
        have hTerm : ∀ x : Fin N,
            ((if spec.slotHit slots rival ((slotSplitEquiv N slots s).symm (x, rest)) 0 s
                then (1 : ℚ) else 0) +
              (if spec.slotHit slots rival ((slotSplitEquiv N slots s).symm (x, rest)) 1 s
                then (1 : ℚ) else 0)) =
              (if decide (k0 = x) then (1 : ℚ) else 0) +
                (if decide (k1 = x) then (1 : ℚ) else 0) := by
          intro x
          unfold slotHit
          rw [hCodeLater _ 0 s (Or.inr hs), hCodeLater _ 1 s (Or.inl Nat.one_ne_zero)]
          have hS : (slotSplitEquiv N slots s).symm (x, rest) s = x := by simp [slotSplitEquiv]
          have h0 : (slotSplitEquiv N slots s).symm (x, rest) 0 = r0 := by
            simp [slotSplitEquiv, h0Ne, r0]
          rw [hS, h0]
        rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_add_distrib,
          sum_fin_indicator_eq_one k0, sum_fin_indicator_eq_one k1]
        norm_num
    have hOuter := Finset.sum_le_sum fun rest (_ : rest ∈ Finset.univ) => hInner rest
    rw [Finset.sum_const, Finset.card_univ, hCardRest s, nsmul_eq_mul, mul_comm] at hOuter
    exact_mod_cast hOuter
  have hAll := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hPerSlot s
  rw [← Finset.sum_mul] at hAll
  have hSumCoeff : (∑ s : Fin (slots + 1), if s = 0 then (3 : ℚ) else 2) =
      2 * ((slots + 1 : Nat) : ℚ) + 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (slots + 1))),
      ite_eq_left rfl]
    have hRest : (∑ s ∈ Finset.univ.erase (0 : Fin (slots + 1)),
        if s = 0 then (3 : ℚ) else 2) = 2 * (slots : ℚ) := by
      rw [Finset.sum_congr rfl fun s hs => ite_eq_right (Finset.mem_erase.mp hs).1,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    rw [hRest, Nat.cast_add, Nat.cast_one]; ring
  rw [hSumCoeff] at hAll
  exact hAll

theorem freezes_after_slot0_classStreamSum_from_slot1_le (slots : Nat)
    (rival : Kernel.Agent interface)
    (hFroz : FreezesOnClass (campaignClass spec.worldClass length slots) rival (length + 1)) :
    classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
        spec.pay rival (length + 1) (2 * (slots + 1) * (length + 1)) ≤
      2 * ((slots + 1 : Nat) : ℚ) * ((N : ℚ) ^ slots) := by
  rw [spec.classStreamSum_all_from_slot1_eq slots rival]
  have hLe := spec.freezes_after_slot0_classStreamSum_le slots rival hFroz
  linarith

theorem experienceFree_classStreamSum_from_slot1_eq (slots : Nat)
    (rival : Kernel.Agent interface) (hFree : ExperienceFree rival) :
    classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
        spec.pay rival (length + 1) (2 * (slots + 1) * (length + 1)) =
      (2 * ((slots + 1 : Nat) : ℚ) - 1) * ((N : ℚ) ^ slots) := by
  rw [spec.classStreamSum_all_from_slot1_eq slots rival,
    spec.experienceFree_classStreamSum_eq slots rival hFree]
  ring


end AcornVerif.V2.AgentV2CapacityMemory.SlotCodeSpec
