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
  let mem := memoryAt (campaign spec.worldClass length slots assignment) A
    (campaignStart spec.worldClass length slots assignment) (campaignTime length slots cycle slot)
  let st := (loop (spec.memberWorld (assignment slot)) (A.resume mem) spec.start step).1
  change spec.pay (if spec.timeOf st = length ∧ spec.codeOf st = assignment slot
    then spec.hit else spec.quiet) = 0
  have hTime : spec.timeOf st = step := by
    change spec.timeOf (stateAt (spec.memberWorld (assignment slot)) (A.resume mem)
      spec.start step) = step
    rw [stateAt_eq_path, spec.path_member_eq_ref, spec.path_timeOf]
  have hNe : ¬ (spec.timeOf st = length ∧ spec.codeOf st = assignment slot) :=
    fun ⟨hT, _⟩ => Nat.ne_of_lt hLt (hTime.symm.trans hT)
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
  let mem := memoryAt (campaign spec.worldClass length slots assignment) A
    (campaignStart spec.worldClass length slots assignment) (campaignTime length slots cycle slot)
  let st := (loop (spec.memberWorld (assignment slot)) (A.resume mem) spec.start length).1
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
      rw [ite_eq_right (fun ⟨hT, _⟩ => Nat.ne_of_lt hLt (hTime.symm.trans hT))]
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
    (by unfold campaignTime; rw [Nat.zero_mul, Fin.val_zero, Nat.add_zero, Nat.zero_mul]; rfl)
    slot.val slot.isLt hPre

private theorem memoryAt_campaign_step (slots : Nat) (A : Kernel.Agent interface)
    (f : Fin (slots + 1) → Fin N) {k : Nat} (hkLt : k < slots + 1) :
    memoryAt (campaign spec.worldClass length slots f) A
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
    | zero => intro hk; exact absurd hk (Nat.not_lt_zero _)
    | succ k ih =>
      intro hk hLe
      have hkLt : k < slots + 1 := Nat.lt_of_succ_le hLe
      rw [spec.memoryAt_campaign_step slots A f hkLt, spec.memoryAt_campaign_step slots A g hkLt]
      by_cases hEqS : k = s.val
      · have hFinS : (⟨k, hkLt⟩ : Fin (slots + 1)) = s := Fin.ext hEqS
        rw [hFinS]
        have hTimeEq : s.val * (length + 1) = campaignTime length slots 0 s := by
          unfold campaignTime; rw [Nat.zero_mul, Nat.zero_add]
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
      · have hPrev := ih
          (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) (Ne.symm hEqS)) (Nat.le_of_succ_le hLe)
        have hNeS : (⟨k, hkLt⟩ : Fin (slots + 1)) ≠ s :=
          fun he => hEqS (congrArg Fin.val he)
        rw [hPrev, hOther ⟨k, hkLt⟩ hNeS]
  have hEnd := hAfterS (slots + 1) s.isLt le_rfl
  have hT10 : campaignTime length slots 1 0 = (slots + 1) * (length + 1) := by
    unfold campaignTime; rw [Nat.one_mul, Fin.val_zero, Nat.add_zero]
  rw [hT10]; exact hEnd

theorem list_sum_range_mul_add {α : Type} [AddCommMonoid α] (f : Nat → α) (m n : Nat) :
    ((List.range (m * n)).map f).sum =
      ((List.range m).map fun q => ((List.range n).map fun r => f (q * n + r)).sum).sum := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih =>
    rw [Nat.add_mul, Nat.one_mul, List.range_add, List.map_append, List.sum_append, ih,
      List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.map_map]
    rfl

theorem list_sum_range_eq_fin_sum {α : Type} [AddCommMonoid α] (n : Nat) (f : Nat → α) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => rfl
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

private theorem succ_le_two_mul_mul (length slots : Nat) :
    length + 1 ≤ 2 * (slots + 1) * (length + 1) := by
  have h2 : 1 ≤ 2 * (slots + 1) :=
    Nat.le_trans (Nat.le_succ 1) (Nat.le_mul_of_pos_right 2 (Nat.succ_pos slots))
  have h1 := Nat.mul_le_mul_right (length + 1) h2
  rwa [Nat.one_mul] at h1

theorem worldStreamSum_from_cutoff_eq (slots : Nat) (assignment : Fin (slots + 1) → Fin N)
    (A : Kernel.Agent interface) (cutoff : Nat) (hCut : cutoff ≤ length) :
    worldStreamSum (campaign spec.worldClass length slots assignment)
        (campaignStart spec.worldClass length slots assignment) spec.pay A cutoff
        (2 * (slots + 1) * (length + 1)) =
      worldStreamSum (campaign spec.worldClass length slots assignment)
        (campaignStart spec.worldClass length slots assignment) spec.pay A 0
        (2 * (slots + 1) * (length + 1)) := by
  have hLe : cutoff ≤ 2 * (slots + 1) * (length + 1) :=
    Nat.le_trans (Nat.le_succ_of_le hCut) (succ_le_two_mul_mul length slots)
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
    have hT00 : campaignTime length slots 0 0 + t = t := by
      unfold campaignTime; rw [Nat.zero_mul, Fin.val_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
    rw [hT00] at h0; exact h0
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
  · rw [Nat.mod_eq_of_lt hLast] at hv
    exact Nat.succ_ne_self x.val hv
  · have hEq : x.val + 1 = N := Nat.le_antisymm hx (Nat.not_lt.mp hLast)
    rw [hEq, Nat.mod_self] at hv
    rw [← hv] at hEq
    rw [← hEq] at h2
    exact Nat.not_lt_of_le h2 Nat.one_lt_two

def slotSplitEquiv (N slots : Nat) (s : Fin (slots + 1)) :
    (Fin (slots + 1) → Fin N) ≃ (Fin N × ({j : Fin (slots + 1) // j ≠ s} → Fin N)) where
  toFun f := (f s, fun j => f j.1)
  invFun p j := if h : j = s then p.1 else p.2 ⟨j, h⟩
  left_inv f := by
    funext j
    by_cases h : j = s
    · subst h; exact dite_eq_left rfl
    · exact dite_eq_right h
  right_inv p := by
    rcases p with ⟨x, rest⟩
    refine Prod.ext (dite_eq_left rfl) (funext fun j => dite_eq_right j.2)

private theorem slotSplitEquiv_symm_self (N slots : Nat) (s : Fin (slots + 1)) (x : Fin N)
    (rest : {j : Fin (slots + 1) // j ≠ s} → Fin N) :
    (slotSplitEquiv N slots s).symm (x, rest) s = x := dite_eq_left rfl

private theorem slotSplitEquiv_symm_ne (N slots : Nat) (s : Fin (slots + 1)) (x : Fin N)
    (rest : {j : Fin (slots + 1) // j ≠ s} → Fin N) {j : Fin (slots + 1)} (hj : j ≠ s) :
    (slotSplitEquiv N slots s).symm (x, rest) j = rest ⟨j, hj⟩ := dite_eq_right hj

private theorem card_rest_eq (N slots : Nat) (s : Fin (slots + 1)) :
    Fintype.card ({j : Fin (slots + 1) // j ≠ s} → Fin N) = N ^ slots := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
  have hOne : Fintype.card {j : Fin (slots + 1) // j = s} = 1 := Fintype.card_unique
  rw [hOne, Nat.add_sub_cancel]

private theorem rat_one_add_two : (1 : ℚ) + 2 = 3 := by
  rw [← Int.cast_one, ← @Int.cast_ofNat ℚ _ 2, ← Int.cast_add, ← @Int.cast_ofNat ℚ _ 3]
  rfl

private theorem ite_one_zero_le_one (b : Bool) : (if b then (1 : ℚ) else 0) ≤ 1 := by
  cases b
  · exact zero_le_one
  · exact le_rfl

private theorem ite_one_zero_nonneg (b : Bool) : (0 : ℚ) ≤ if b then 1 else 0 := by
  cases b
  · exact le_rfl
  · exact zero_le_one

private theorem sum_assign_split (N slots : Nat) (s : Fin (slots + 1))
    (g : (Fin (slots + 1) → Fin N) → ℚ) :
    (∑ f : Fin (slots + 1) → Fin N, g f) =
      ∑ rest : {j : Fin (slots + 1) // j ≠ s} → Fin N,
        ∑ x : Fin N, g ((slotSplitEquiv N slots s).symm (x, rest)) := by
  rw [Fintype.sum_equiv (slotSplitEquiv N slots s) g
    (fun p => g ((slotSplitEquiv N slots s).symm p))
    (fun f => congrArg g ((slotSplitEquiv N slots s).left_inv f).symm),
    Fintype.sum_prod_type_right]

private theorem sum_rest_const (N slots : Nat) (s : Fin (slots + 1)) (c : ℚ) :
    (∑ _rest : {j : Fin (slots + 1) // j ≠ s} → Fin N, c) = c * ((N : ℚ) ^ slots) := by
  rw [Finset.sum_const, Finset.card_univ, card_rest_eq N slots s, nsmul_eq_mul, mul_comm,
    Nat.cast_pow]

private theorem indicator_sum3_bounds (p q : Prop) [Decidable p] [Decidable q] :
    (1 : ℚ) + ((if decide p then (1 : ℚ) else 0) + (if q then (0 : ℚ) else 1)) ≤ 3 ∧
      ((1 : ℚ) + ((if decide p then (1 : ℚ) else 0) + (if q then (0 : ℚ) else 1)) = 3 →
        p ∧ ¬ q) := by
  by_cases hp : p <;> by_cases hq : q
  · rw [decide_eq_true hp, ite_eq_left rfl, ite_eq_left hq, add_zero, one_add_one_eq_two]
    exact ⟨by decide, fun h => absurd h (by decide)⟩
  · rw [decide_eq_true hp, ite_eq_left rfl, ite_eq_right hq, one_add_one_eq_two, rat_one_add_two]
    exact ⟨le_rfl, fun _ => ⟨hp, hq⟩⟩
  · rw [decide_eq_false hp, ite_eq_right Bool.false_ne_true, ite_eq_left hq, add_zero, add_zero]
    exact ⟨by decide, fun h => absurd h (by decide)⟩
  · rw [decide_eq_false hp, ite_eq_right Bool.false_ne_true, ite_eq_right hq, zero_add,
      one_add_one_eq_two]
    exact ⟨by decide, fun h => absurd h (by decide)⟩

theorem sum_fin_indicator_eq_one (c : Fin N) :
    (∑ x : Fin N, if decide (c = x) then (1 : ℚ) else 0) = 1 := by
  have hEq : (∑ x : Fin N, if decide (c = x) then (1 : ℚ) else 0) =
      ∑ x : Fin N, if x = c then (1 : ℚ) else 0 :=
    Finset.sum_congr rfl fun x _ => by
      by_cases h : x = c
      · subst h; rw [decide_eq_true rfl, ite_eq_left rfl, ite_eq_left rfl]
      · rw [decide_eq_false (Ne.symm h), ite_eq_right Bool.false_ne_true, ite_eq_right h]
  rw [hEq, Finset.sum_ite_eq' Finset.univ c, ite_eq_left (Finset.mem_univ c)]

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
  have hOther : ∀ x y : Fin N, ∀ j : Fin (slots + 1), j ≠ s → fOf x j = fOf y j := fun x y j hj =>
    (slotSplitEquiv_symm_ne N slots s x rest hj).trans
      (slotSplitEquiv_symm_ne N slots s y rest hj).symm
  have hSelf : ∀ x : Fin N, fOf x s = x := fun x => slotSplitEquiv_symm_self N slots s x rest
  have hCode0 : ∀ x : Fin N, spec.slotCode slots A (fOf x) 0 s = a0 := fun x =>
    spec.slotCode_eq_of_mem_eq slots A (fOf x)
      (fOf ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two spec.nGeTwo⟩) 0 s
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
      rw [ite_eq_left hEq, hEq]
      exact add_left_cancel (hAll.trans (add_zero 1).symm)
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
  exact indicator_sum3_bounds (spec.slotCode slots A (fOf a0) 1 s = a0) (a1 = a0)

private theorem slotSum_le_three_mul (slots : Nat) (A : Kernel.Agent interface)
    (s : Fin (slots + 1)) :
    (∑ f : Fin (slots + 1) → Fin N,
      ((if spec.slotHit slots A f 0 s then (1 : ℚ) else 0) +
        (if spec.slotHit slots A f 1 s then (1 : ℚ) else 0))) ≤ 3 * ((N : ℚ) ^ slots) := by
  rw [sum_assign_split N slots s]
  refine le_trans (Finset.sum_le_sum fun rest _ =>
    (spec.slice_twoCycle_le_three slots A s rest).1) ?_
  rw [sum_rest_const N slots s]

theorem classStreamSum_le_three_mul (slots : Nat) (A : Kernel.Agent interface) :
    classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
        spec.pay A 0 (2 * (slots + 1) * (length + 1)) ≤
      3 * ((slots + 1 : Nat) : ℚ) * ((N : ℚ) ^ slots) := by
  rw [spec.classStreamSum_all_eq_sum]
  have hAll := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin (slots + 1)))) =>
    spec.slotSum_le_three_mul slots A s
  refine le_trans hAll ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
    ← mul_assoc]

theorem classStreamSum_eq_three_imp_slice_eq (slots : Nat) (A : Kernel.Agent interface)
    (hEq : classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
        spec.pay A 0 (2 * (slots + 1) * (length + 1)) =
      3 * ((slots + 1 : Nat) : ℚ) * ((N : ℚ) ^ slots))
    (f : Fin (slots + 1) → Fin N) (s : Fin (slots + 1)) :
    (spec.slotCode slots A f 0 s = f s →
      spec.slotCode slots A f 1 s = spec.slotCode slots A f 0 s) ∧
    (spec.slotCode slots A f 0 s ≠ f s →
      spec.slotCode slots A f 1 s ≠ spec.slotCode slots A f 0 s) := by
  let slotSum : Fin (slots + 1) → ℚ := fun s' =>
    ∑ g : Fin (slots + 1) → Fin N,
      ((if spec.slotHit slots A g 0 s' then (1 : ℚ) else 0) +
        (if spec.slotHit slots A g 1 s' then (1 : ℚ) else 0))
  have hSlotLe : ∀ s' : Fin (slots + 1), slotSum s' ≤ 3 * ((N : ℚ) ^ slots) :=
    fun s' => spec.slotSum_le_three_mul slots A s'
  have hSumSlots : (∑ s' : Fin (slots + 1), slotSum s') =
      ∑ _s' : Fin (slots + 1), (3 * ((N : ℚ) ^ slots)) := by
    rw [← spec.classStreamSum_all_eq_sum slots A, hEq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_left_comm, ← mul_assoc]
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
    have hRew : slotSum s = ∑ r : {j : Fin (slots + 1) // j ≠ s} → Fin N, sliceVal r :=
      sum_assign_split N slots s _
    rw [← hRew, hSlotEq, sum_rest_const N slots s]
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
  let a0 := spec.slotCode slots A (fOf ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two spec.nGeTwo⟩) 0 s
  have hOther : ∀ x y : Fin N, ∀ j : Fin (slots + 1), j ≠ s → fOf x j = fOf y j := fun x y j hj =>
    (slotSplitEquiv_symm_ne N slots s x rest hj).trans
      (slotSplitEquiv_symm_ne N slots s y rest hj).symm
  have hSelf : ∀ x : Fin N, fOf x s = x := fun x => slotSplitEquiv_symm_self N slots s x rest
  have hCode0F : spec.slotCode slots A f 0 s = a0 := by
    rw [← hfEq]
    exact spec.slotCode_eq_of_mem_eq slots A (fOf (f s))
      (fOf ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two spec.nGeTwo⟩) 0 s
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
  | zero => intro j hj hkm; exact absurd (Nat.lt_of_lt_of_le hj hkm) (Nat.not_lt_zero _)
  | succ m ih =>
    intro j hj hkm
    by_cases hEq : k = m + 1
    · rw [hEq]
    · have hLe : k ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hkm hEq)
      have hStep : prefixAssign spec slots A v (m + 1) j = prefixAssign spec slots A v m j := by
        simp only [prefixAssign]
        by_cases hm : m < slots + 1
        · rw [dite_eq_left hm]
          have hNe : j ≠ ⟨m, hm⟩ := fun hjm =>
            Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hLe) (congrArg Fin.val hjm)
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
    exact ite_eq_left rfl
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

theorem code0_ne_code1 : spec.code0 ≠ spec.code1 :=
  fun h => Nat.zero_ne_one (congrArg Fin.val h)

theorem worldStreamSum_from_slot1_eq (slots : Nat) (assignment : Fin (slots + 1) → Fin N)
    (A : Kernel.Agent interface) :
    worldStreamSum (campaign spec.worldClass length slots assignment)
        (campaignStart spec.worldClass length slots assignment) spec.pay A 0
        (2 * (slots + 1) * (length + 1)) =
      (if spec.slotHit slots A assignment 0 0 then (1 : ℚ) else 0) +
        worldStreamSum (campaign spec.worldClass length slots assignment)
          (campaignStart spec.worldClass length slots assignment) spec.pay A (length + 1)
          (2 * (slots + 1) * (length + 1)) := by
  have hLe : length + 1 ≤ 2 * (slots + 1) * (length + 1) := succ_le_two_mul_mul length slots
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
    have hT00 : campaignTime length slots 0 0 + t = t := by
      unfold campaignTime; rw [Nat.zero_mul, Fin.val_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
    rw [hT00] at h0; exact h0
  rw [hPrefix0, zero_add]
  have hEnd := spec.campaign_slot_pay_end slots assignment A 0 0
  have hT00L : campaignTime length slots 0 0 + length = length := by
    unfold campaignTime; rw [Nat.zero_mul, Fin.val_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
  rw [hT00L] at hEnd; exact hEnd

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
      have hT0 : campaignTime length slots 0 0 = 0 := by
        unfold campaignTime; rw [Nat.zero_mul, Fin.val_zero, Nat.add_zero, Nat.zero_mul]
      rw [hT0]; rfl
    rw [sum_assign_split N slots 0]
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
        rw [hCode0, slotSplitEquiv_symm_self]
      rw [Finset.sum_congr rfl fun x _ => hTerm x]
      exact sum_fin_indicator_eq_one c0
    rw [Finset.sum_congr rfl fun rest _ => hInner rest, sum_rest_const N slots 0, one_mul]
  rw [hSumSplit, hSlot0, add_sub_cancel_left]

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
  have hPerSlot : ∀ s : Fin (slots + 1),
      (∑ f : Fin (slots + 1) → Fin N,
        ((if spec.slotHit slots rival f 0 s then (1 : ℚ) else 0) +
          (if spec.slotHit slots rival f 1 s then (1 : ℚ) else 0))) =
        2 * ((N : ℚ) ^ slots) := by
    intro s
    rw [sum_assign_split N slots s]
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
        rw [hCodeConst _ 0 s, hCodeConst _ 1 s, slotSplitEquiv_symm_self]
      rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_add_distrib,
        sum_fin_indicator_eq_one _, sum_fin_indicator_eq_one _, one_add_one_eq_two]
    rw [Finset.sum_congr rfl fun rest _ => hInner rest, sum_rest_const N slots s]
  rw [Finset.sum_congr rfl fun s _ => hPerSlot s, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_left_comm, ← mul_assoc]

private theorem freezes_mem_eq_of_cut (slots : Nat) (rival : Kernel.Agent interface)
    (f g : Fin (slots + 1) → Fin N) (adv : rival.Memory → rival.Memory)
    (hLawG : ∀ (later : Nat) (p : Percept interface),
      (rival.act (advanced adv (memoryAt (campaign spec.worldClass length slots g) rival
          (campaignStart spec.worldClass length slots g) (length + 1)) later) p).2 =
        adv (advanced adv (memoryAt (campaign spec.worldClass length slots g) rival
          (campaignStart spec.worldClass length slots g) (length + 1)) later))
    (hCut : memoryAt (campaign spec.worldClass length slots f) rival
        (campaignStart spec.worldClass length slots f) (length + 1) =
      memoryAt (campaign spec.worldClass length slots g) rival
        (campaignStart spec.worldClass length slots g) (length + 1))
    (t : Nat) (ht : length + 1 ≤ t) :
    memoryAt (campaign spec.worldClass length slots f) rival
        (campaignStart spec.worldClass length slots f) t =
      memoryAt (campaign spec.worldClass length slots g) rival
        (campaignStart spec.worldClass length slots g) t := by
  have hSplit : t = (length + 1) + (t - (length + 1)) := (Nat.add_sub_cancel' ht).symm
  have hLawF : ∀ (later : Nat) (p : Percept interface),
      (rival.act (advanced adv (memoryAt (campaign spec.worldClass length slots f) rival
          (campaignStart spec.worldClass length slots f) (length + 1)) later) p).2 =
        adv (advanced adv (memoryAt (campaign spec.worldClass length slots f) rival
          (campaignStart spec.worldClass length slots f) (length + 1)) later) := by
    rw [hCut]; exact hLawG
  have h1 := (memoryAt_add (campaign spec.worldClass length slots f) rival
    (campaignStart spec.worldClass length slots f) (length + 1) (t - (length + 1))).trans
    (FreezesFrom.memoryAt_eq hLawF _ _ (t - (length + 1)))
  have h2 := (memoryAt_add (campaign spec.worldClass length slots g) rival
    (campaignStart spec.worldClass length slots g) (length + 1) (t - (length + 1))).trans
    (FreezesFrom.memoryAt_eq hLawG _ _ (t - (length + 1)))
  rw [hSplit]
  exact h1.trans ((congrArg (fun m => advanced adv m (t - (length + 1))) hCut).trans h2.symm)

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
        visitEnd rival spec.worldClass rival.initial (f 0) length := fun f =>
    congrArg Prod.snd (campaign_return (family := spec.worldClass) (assignment := f)
      (length := length) rival 0 rival.initial)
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
        · have h1 := Nat.mul_le_mul_right (slots + 1) (Nat.pos_of_ne_zero hc)
          rw [Nat.one_mul] at h1
          exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le slots))
            (Nat.le_trans h1 (Nat.le_add_right _ _))
        · exact Nat.le_trans (Nat.pos_of_ne_zero (fun hv => hs (Fin.ext hv)))
            (Nat.le_add_left _ _)
      have hM := Nat.mul_le_mul_right (length + 1) hP
      rwa [Nat.one_mul] at hM
    by_cases hEq : f 0 = c0
    · rw [ite_eq_left hEq]
      exact spec.slotCode_eq_of_mem_eq slots rival f fHit c s
        (spec.freezes_mem_eq_of_cut slots rival f fHit advH lawH
          ((hMemCut f).trans (ite_eq_left hEq)) _ hGe)
    · rw [ite_eq_right hEq]
      exact spec.slotCode_eq_of_mem_eq slots rival f fMiss c s
        (spec.freezes_mem_eq_of_cut slots rival f fMiss advM lawM
          ((hMemCut f).trans (ite_eq_right hEq)) _ hGe)
  have hCode00 : ∀ f : Fin (slots + 1) → Fin N, spec.slotCode slots rival f 0 0 = c0 := by
    intro f
    rw [spec.slotCode_eq_ref]
    have hT0 : campaignTime length slots 0 0 = 0 := by
      unfold campaignTime; rw [Nat.zero_mul, Fin.val_zero, Nat.add_zero, Nat.zero_mul]
    rw [hT0]; rfl
  rw [spec.classStreamSum_all_eq_sum]
  have hPerSlot : ∀ s : Fin (slots + 1),
      (∑ f : Fin (slots + 1) → Fin N,
        ((if spec.slotHit slots rival f 0 s then (1 : ℚ) else 0) +
          (if spec.slotHit slots rival f 1 s then (1 : ℚ) else 0))) ≤
        (if s = 0 then (3 : ℚ) else 2) * ((N : ℚ) ^ slots) := by
    intro s
    rw [sum_assign_split N slots s]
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
          rw [hCode00, hCodeLater _ 1 0 (Or.inl Nat.one_ne_zero), slotSplitEquiv_symm_self]
          by_cases hx : x = c0
          · rw [hx, ite_eq_left rfl, decide_eq_true rfl, ite_eq_left rfl]
            exact add_le_add le_rfl
              ((ite_one_zero_le_one _).trans (le_add_of_nonneg_right (ite_one_zero_nonneg _)))
          · rw [ite_eq_right hx, decide_eq_false (Ne.symm hx), ite_eq_right Bool.false_ne_true,
              zero_add, zero_add]
        have hSum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hTerm x
        have hRhs : (∑ x : Fin N,
            ((if decide (c0 = x) then (1 : ℚ) else 0) +
              ((if decide (c0 = x) then (1 : ℚ) else 0) +
                (if decide (cM = x) then (1 : ℚ) else 0)))) = 3 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            sum_fin_indicator_eq_one c0, sum_fin_indicator_eq_one cM,
            one_add_one_eq_two, rat_one_add_two]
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
          rw [hCodeLater _ 0 s (Or.inr hs), hCodeLater _ 1 s (Or.inl Nat.one_ne_zero),
            slotSplitEquiv_symm_self, slotSplitEquiv_symm_ne N slots s x rest h0Ne]
        rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_add_distrib,
          sum_fin_indicator_eq_one k0, sum_fin_indicator_eq_one k1, one_add_one_eq_two]
    have hOuter := Finset.sum_le_sum fun rest (_ : rest ∈ Finset.univ) => hInner rest
    rw [sum_rest_const N slots s] at hOuter
    exact hOuter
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
    rw [hRest, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc, add_comm (3 : ℚ)]
    congr 1
    rw [add_comm (2 : ℚ) 1, rat_one_add_two]
  rw [hSumCoeff] at hAll
  exact hAll

theorem freezes_after_slot0_classStreamSum_from_slot1_le (slots : Nat)
    (rival : Kernel.Agent interface)
    (hFroz : FreezesOnClass (campaignClass spec.worldClass length slots) rival (length + 1)) :
    classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
        spec.pay rival (length + 1) (2 * (slots + 1) * (length + 1)) ≤
      2 * ((slots + 1 : Nat) : ℚ) * ((N : ℚ) ^ slots) := by
  rw [spec.classStreamSum_all_from_slot1_eq slots rival]
  have hLe := sub_le_sub_right (spec.freezes_after_slot0_classStreamSum_le slots rival hFroz)
    ((N : ℚ) ^ slots)
  rwa [add_mul, one_mul, add_sub_cancel_right] at hLe

theorem experienceFree_classStreamSum_from_slot1_eq (slots : Nat)
    (rival : Kernel.Agent interface) (hFree : ExperienceFree rival) :
    classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
        spec.pay rival (length + 1) (2 * (slots + 1) * (length + 1)) =
      (2 * ((slots + 1 : Nat) : ℚ) - 1) * ((N : ℚ) ^ slots) := by
  rw [spec.classStreamSum_all_from_slot1_eq slots rival,
    spec.experienceFree_classStreamSum_eq slots rival hFree, sub_mul, one_mul]


end AcornVerif.V2.AgentV2CapacityMemory.SlotCodeSpec
