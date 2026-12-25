module

public import AcornVerif.V2.AgentV2CapacityCampaignLearners

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityMemory

open Acorn Acorn.Features Acorn.Wire Acorn.V2.Agent AcornVerif.Kernel

private theorem mod2_succ_ne_zero {t : Nat} (h : t % 2 = 0) : ¬ (t + 1) % 2 = 0 := by
  rw [Nat.add_mod, h]; decide

private theorem mod2_succ_eq_zero {t : Nat} (h : ¬ t % 2 = 0) : (t + 1) % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
  · exact absurd h0 h
  · rw [Nat.add_mod, h1]

private theorem mod2_succ_ne_one {t : Nat} (h : t % 2 = 1) : (t + 1) % 2 ≠ 1 := by
  rw [Nat.add_mod, h]; decide

private theorem mod2_succ_eq_one {t : Nat} (h : t % 2 ≠ 1) : (t + 1) % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
  · rw [Nat.add_mod, h0]
  · exact absurd h1 h

private theorem div_mod_eq {n m : Nat} (hd : n / 2 = m / 2) (hm : n % 2 = m % 2) : n = m := by
  rw [← Nat.div_add_mod n 2, ← Nat.div_add_mod m 2, hd, hm]

private theorem div2_lt_of_lt_pow_succ {n k : Nat} (h : n < 2 ^ (k + 1)) : n / 2 < 2 ^ k :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← Nat.pow_succ]; exact h)

private theorem two_add_one_mul_sub (x y : ℚ) : (2 * x + 1) * y - y = 2 * x * y := by
  rw [add_mul, one_mul, add_sub_cancel_right]

private theorem bernoulli_poly_diff (a b : ℚ) :
    (a - 2) * (a - 2 * b) - (a - 2 * (b + 1)) * a = 4 * b := by
  have h1 : (a - 2) * (a - 2 * b) = (a * a - (2 * b) * a - 2 * a) + 4 * b := by
    rw [sub_mul, mul_sub, mul_sub, sub_sub_eq_add_sub, mul_comm a (2 * b), ← mul_assoc,
      show (2 : ℚ) * 2 = 4 by change ((2 : Int) : ℚ) * (2 : Int) = (4 : Int); rw [← Int.cast_mul]
                              rfl,
      add_sub_right_comm]
  have h2 : (a - 2 * (b + 1)) * a = a * a - (2 * b) * a - 2 * a := by
    rw [sub_mul, mul_add, mul_one, add_mul, sub_add_eq_sub_sub]
  rw [h1, h2, add_sub_cancel_left]

private theorem gap_poly_diff (n s : ℚ) :
    2 * (s + 1) * (n - 2 * s) - n * (s + 2) = s * (n - 4 * (s + 1)) := by
  have h22 : (2 : ℚ) * 2 = 4 := by
    change ((2 : Int) : ℚ) * (2 : Int) = (4 : Int); rw [← Int.cast_mul]; rfl
  have hA : 2 * (s + 1) * n - n * (s + 2) = s * n := by
    rw [mul_add, mul_one, add_mul, mul_add, mul_comm n s, mul_comm n 2,
      sub_add_eq_sub_sub, sub_right_comm, add_sub_cancel_right, mul_assoc, two_mul,
      add_sub_cancel_right]
  have hB : 2 * (s + 1) * (2 * s) = s * (4 * (s + 1)) := by
    rw [mul_comm (2 : ℚ) s, ← mul_assoc, mul_comm (2 * (s + 1)) s, mul_assoc s,
      mul_comm (2 * (s + 1)) 2, ← mul_assoc 2 2, h22]
  rw [mul_sub, sub_right_comm, hA, hB, ← mul_sub]

def codeDoorSlotSpec (width : Nat) (hPos : 1 ≤ width) :
    SlotCodeSpec tenDoorKernelInterface width (2 ^ width) where
  lengthPos := hPos
  nGeTwo := by exact Nat.pow_le_pow_right (by decide : 0 < 2) hPos
  quiet := tenDoorQuietPercept
  hit := tenDoorHitPercept
  isHit := fun p => p.frame.achieved
  isHit_quiet := rfl
  isHit_hit := rfl
  State := Nat × Nat
  start := (0, 0)
  stepFn := fun s a => (s.1 + 1, s.2 + if a.val = 1 then 2 ^ s.1 else 0)
  timeOf := Prod.fst
  timeOf_start := rfl
  timeOf_step := fun _ _ => rfl
  codeOf := fun s => ⟨s.2 % 2 ^ width, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  codeAct := fun c => bitActions (interface := tenDoorKernelInterface) (by decide) c.val
  codeAct_hits := fun c => by
    have hPath : path (codeWorld tenDoorKernelInterface tenDoorQuietPercept) (0, 0)
        (bitActions (interface := tenDoorKernelInterface) (by decide) c.val) width =
        (width, encodeBits (bitActions (interface := tenDoorKernelInterface) (by decide) c.val)
          width) :=
      codeWorld_path tenDoorQuietPercept _ width
    apply Fin.ext
    change (path (codeWorld tenDoorKernelInterface tenDoorQuietPercept) (0, 0)
      (bitActions (interface := tenDoorKernelInterface) (by decide) c.val) width).2 % 2 ^ width =
      c.val
    rw [hPath, encodeBits_bitActions (interface := tenDoorKernelInterface) (by decide),
      Nat.mod_mod, Nat.mod_eq_of_lt c.isLt]

abbrev parityLearner : Kernel.Agent tenDoorKernelInterface where
  Memory := Bool
  initial := false
  act m p :=
    (if m then ⟨1, by decide⟩ else ⟨0, by decide⟩, if p.frame.achieved then m else !m)

theorem parityLearner_memoryWithin (bits : Nat) (hPos : 1 ≤ bits) :
    MemoryWithin parityLearner bits := by
  have h2 : 2 ≤ 2 ^ bits := Nat.le_self_pow (Nat.ne_of_gt hPos) 2
  refine ⟨⟨fun b =>
    ⟨if b then 1 else 0, by
      cases b
      · exact Nat.lt_of_lt_of_le Nat.zero_lt_two h2
      · exact Nat.lt_of_lt_of_le Nat.one_lt_two h2⟩,
    fun a b h => ?_⟩⟩
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> first | rfl | exact Nat.noConfusion hv

def parityAcc (m0 : Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => parityAcc m0 t + if (if t % 2 = 0 then m0 else !m0) then 2 ^ t else 0

theorem parityAcc_lt (m0 : Bool) : ∀ t, parityAcc m0 t < 2 ^ t
  | 0 => Nat.zero_lt_one
  | t + 1 => by
    have ih := parityAcc_lt m0 t
    rw [parityAcc, Nat.pow_succ, Nat.mul_two]
    cases (if t % 2 = 0 then m0 else !m0)
    · rw [ite_eq_right Bool.false_ne_true, Nat.add_zero]
      exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)
    · rw [ite_eq_left rfl]
      exact Nat.add_lt_add_right ih (2 ^ t)

theorem parityAcc_mod_two (m0 : Bool) : ∀ t, 1 ≤ t →
    parityAcc m0 t % 2 = if m0 then 1 else 0
  | 0, h => absurd h (by decide)
  | 1, _ => by cases m0 <;> decide
  | t + 2, _ => by
    have ih := parityAcc_mod_two m0 (t + 1) (Nat.succ_le_succ (Nat.zero_le t))
    rw [parityAcc]
    have hPowEven : 2 ^ (t + 1) % 2 = 0 := by rw [Nat.pow_succ, Nat.mul_mod_left]
    by_cases hC : (if (t + 1) % 2 = 0 then m0 else !m0) = true
    · rw [ite_eq_left hC, Nat.add_mod, hPowEven, Nat.add_zero, Nat.mod_mod, ih]
    · rw [ite_eq_right hC, Nat.add_zero, ih]

def parityCode (width : Nat) (m0 : Bool) : Fin (2 ^ width) :=
  ⟨parityAcc m0 width, parityAcc_lt m0 width⟩

theorem parityCode_false_ne_true (width : Nat) (hPos : 1 ≤ width) :
    parityCode width false ≠ parityCode width true := by
  intro h
  have hv := congrArg (fun x : Fin (2 ^ width) => x.val % 2) h
  dsimp only [parityCode] at hv
  rw [parityAcc_mod_two false width hPos, parityAcc_mod_two true width hPos] at hv
  exact absurd hv (by decide)

theorem parityLearner_ref_loop (width : Nat) (hPos : 1 ≤ width) (m0 : Bool) :
    ∀ t,
      loop (codeDoorSlotSpec width hPos).refWorld (parityLearner.resume m0) (0, 0) t =
        ((t, parityAcc m0 t), if t % 2 = 0 then m0 else !m0)
  | 0 => rfl
  | t + 1 => by
    have ih := parityLearner_ref_loop width hPos m0 t
    change interact (codeDoorSlotSpec width hPos).refWorld (parityLearner.resume m0)
      (loop (codeDoorSlotSpec width hPos).refWorld (parityLearner.resume m0) (0, 0) t) = _
    rw [ih]
    unfold interact parityLearner Agent.resume
    have hQ : (codeDoorSlotSpec width hPos).quiet.frame.achieved = false := rfl
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · change parityAcc m0 t +
        (if (if (if t % 2 = 0 then m0 else !m0) = true then (⟨1, by decide⟩ : Fin 10)
          else ⟨0, by decide⟩).val = 1 then 2 ^ t else 0) = parityAcc m0 (t + 1)
      rw [parityAcc]
      cases (if t % 2 = 0 then m0 else !m0) <;> rfl
    · change (if (codeDoorSlotSpec width hPos).quiet.frame.achieved = true then
          (if t % 2 = 0 then m0 else !m0) else !(if t % 2 = 0 then m0 else !m0)) = _
      rw [hQ]
      by_cases hE : t % 2 = 0
      · rw [ite_eq_left hE, ite_eq_right (mod2_succ_ne_zero hE)]; rfl
      · rw [ite_eq_right hE, ite_eq_left (mod2_succ_eq_zero hE)]; exact Bool.not_not m0

theorem parityLearner_visitEnd (width : Nat) (hPos : 1 ≤ width) (hEvenW : width % 2 = 0)
    (m0 : Bool) (target : Fin (2 ^ width)) :
    visitEnd parityLearner (codeDoorSlotSpec width hPos).worldClass m0 target width =
      if parityCode width m0 = target then m0 else !m0 := by
  unfold visitEnd memoryAt perceptAt stateAt
  rw [(codeDoorSlotSpec width hPos).member_loop_eq_ref_le target _ width le_rfl]
  change (parityLearner.act
      (loop (codeDoorSlotSpec width hPos).refWorld (parityLearner.resume m0) (0, 0) width).2
      (((codeDoorSlotSpec width hPos).memberWorld target).percept
        (loop (codeDoorSlotSpec width hPos).refWorld
          (parityLearner.resume m0) (0, 0) width).1)).2 = _
  rw [parityLearner_ref_loop width hPos m0 width, ite_eq_left hEvenW]
  have hCode : (codeDoorSlotSpec width hPos).codeOf (width, parityAcc m0 width) =
      parityCode width m0 := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (parityAcc_lt m0 width)
  have hAchieved : (((codeDoorSlotSpec width hPos).memberWorld target).percept
      (width, parityAcc m0 width)).frame.achieved = decide (parityCode width m0 = target) := by
    dsimp only [SlotCodeSpec.memberWorld]
    rw [hCode]
    by_cases hEq : parityCode width m0 = target
    · rw [ite_eq_left ⟨rfl, hEq⟩, decide_eq_true hEq]; rfl
    · rw [ite_eq_right (fun ⟨_, hC⟩ => hEq hC), decide_eq_false hEq]; rfl
  change (if (((codeDoorSlotSpec width hPos).memberWorld target).percept
      (width, parityAcc m0 width)).frame.achieved = true then m0 else !m0) = _
  rw [hAchieved]
  by_cases hEq : parityCode width m0 = target
  · rw [decide_eq_true hEq, ite_eq_left rfl, ite_eq_left hEq]
  · rw [decide_eq_false hEq, ite_eq_right hEq]; rfl

theorem parityLearner_step_visit (width : Nat) (hPos : 1 ≤ width) (hEvenW : width % 2 = 0)
    (slots : Nat) (f : Fin (slots + 1) → Fin (2 ^ width)) (k : Nat) :
    let spec := codeDoorSlotSpec width hPos
    let m := memoryAt (campaign spec.worldClass width slots f) parityLearner
      (campaignStart spec.worldClass width slots f) (k * (width + 1))
    let slot : Fin (slots + 1) := ⟨k % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩
    memoryAt (campaign spec.worldClass width slots f) parityLearner
        (campaignStart spec.worldClass width slots f) ((k + 1) * (width + 1)) =
      if parityCode width m = f slot then m else !m := by
  intro spec m slot
  rw [Nat.add_mul, Nat.one_mul, memoryAt_add, campaign_period]
  have hRet := congrArg Prod.snd (campaign_return (family := spec.worldClass) (assignment := f)
    (length := width) parityLearner slot m)
  exact hRet.trans (parityLearner_visitEnd width hPos hEvenW m (f slot))

theorem nat_bernoulli_sub_two (N : Nat) (hN : 2 ≤ N) :
    ∀ k : Nat, (N : ℚ) * ((N - 2 : Nat) : ℚ) ^ k ≥ ((N : ℚ) - 2 * (k : ℚ)) * (N : ℚ) ^ k
  | 0 => by
    simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, sub_zero, ge_iff_le, le_rfl]
  | k + 1 => by
    have ih := nat_bernoulli_sub_two N hN k
    have hCast : ((N - 2 : Nat) : ℚ) = (N : ℚ) - 2 := by
      rw [Nat.cast_sub hN, Nat.cast_ofNat]
    have hNN : (0 : ℚ) ≤ (N : ℚ) - 2 :=
      sub_nonneg.mpr (show ((2 : Nat) : ℚ) ≤ (N : ℚ) from Nat.cast_le.mpr hN)
    have hPowNN : (0 : ℚ) ≤ (N : ℚ) ^ k := pow_nonneg (Nat.cast_nonneg N) k
    have hStep : ((N : ℚ) - 2) * (((N : ℚ) - 2 * (k : ℚ)) * (N : ℚ) ^ k) ≤
        ((N : ℚ) - 2) * ((N : ℚ) * ((N - 2 : Nat) : ℚ) ^ k) :=
      mul_le_mul_of_nonneg_left ih hNN
    have hLHS : (N : ℚ) * ((N - 2 : Nat) : ℚ) ^ (k + 1) =
        ((N : ℚ) - 2) * ((N : ℚ) * ((N - 2 : Nat) : ℚ) ^ k) := by
      rw [pow_succ, hCast, mul_comm (((N : ℚ) - 2) ^ k), ← mul_assoc, mul_comm (N : ℚ), mul_assoc]
    have hPoly : ((N : ℚ) - 2 * ((k : ℚ) + 1)) * (N : ℚ) ≤
        ((N : ℚ) - 2) * ((N : ℚ) - 2 * (k : ℚ)) :=
      sub_nonneg.mp (bernoulli_poly_diff (N : ℚ) (k : ℚ) ▸
        mul_nonneg (by decide) (Nat.cast_nonneg k))
    have hLow : ((N : ℚ) - 2 * ((k : ℚ) + 1)) * ((N : ℚ) ^ k * (N : ℚ)) ≤
        ((N : ℚ) - 2) * (((N : ℚ) - 2 * (k : ℚ)) * (N : ℚ) ^ k) := by
      have hMul := mul_le_mul_of_nonneg_right hPoly hPowNN
      rw [mul_comm ((N : ℚ) ^ k) (N : ℚ), ← mul_assoc, ← mul_assoc]
      exact hMul
    rw [ge_iff_le, hLHS, pow_succ, Nat.cast_add, Nat.cast_one]
    exact hLow.trans hStep

private theorem parityLearner_slotCode (width slots : Nat) (hPos : 1 ≤ width)
    (f : Fin (slots + 1) → Fin (2 ^ width)) (c : Nat) (s : Fin (slots + 1)) :
    (codeDoorSlotSpec width hPos).slotCode slots parityLearner f c s =
      parityCode width (memoryAt (campaign (codeDoorSlotSpec width hPos).worldClass width slots f)
        parityLearner (campaignStart (codeDoorSlotSpec width hPos).worldClass width slots f)
        (campaignTime width slots c s)) := by
  rw [(codeDoorSlotSpec width hPos).slotCode_eq_ref]
  unfold stateAt
  change (codeDoorSlotSpec width hPos).codeOf
    (loop (codeDoorSlotSpec width hPos).refWorld (parityLearner.resume _) (0, 0) width).1 = _
  rw [parityLearner_ref_loop width hPos _ width]
  apply Fin.ext
  exact Nat.mod_eq_of_lt (parityAcc_lt _ width)

private theorem parityLearner_perSlot_ge1 (width slots : Nat) (hPos : 1 ≤ width)
    (s : Fin (slots + 1)) (rest : {j : Fin (slots + 1) // j ≠ s} → Fin (2 ^ width)) :
    let spec := codeDoorSlotSpec width hPos
    (1 : ℚ) ≤ ∑ x : Fin (2 ^ width),
      ((if spec.slotHit slots parityLearner
          ((SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 0 s
            then (1 : ℚ) else 0) +
        (if spec.slotHit slots parityLearner
          ((SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 1 s
            then (1 : ℚ) else 0)) := by
  intro spec
  let fRef :=
    (SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (parityCode width false, rest)
  let c0 := spec.slotCode slots parityLearner fRef 0 s
  have hSame0 : ∀ x : Fin (2 ^ width),
      spec.slotCode slots parityLearner
        ((SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 0 s = c0 := fun x =>
    spec.slotCode_eq_of_mem_eq slots parityLearner _ fRef 0 s
      (spec.memoryAt_cycle0_slot_eq_of_prefix slots parityLearner _ fRef s fun j hj => by
        have hNe : j ≠ s := fun he => by rw [he] at hj; exact Nat.lt_irrefl _ hj
        simp only [SlotCodeSpec.slotSplitEquiv, Equiv.coe_fn_symm_mk, fRef, dite_eq_right hNe])
  have hTerm : ∀ x : Fin (2 ^ width),
      (if decide (c0 = x) then (1 : ℚ) else 0) ≤
        (if spec.slotHit slots parityLearner
            ((SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 0 s
              then (1 : ℚ) else 0) +
          (if spec.slotHit slots parityLearner
            ((SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 1 s
              then (1 : ℚ) else 0) := by
    intro x
    unfold SlotCodeSpec.slotHit
    rw [hSame0 x]
    have hS : (SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest) s = x := by
      simp only [SlotCodeSpec.slotSplitEquiv, Equiv.coe_fn_symm_mk, dite_true]
    rw [hS]
    exact le_add_of_nonneg_right (by
      cases decide (spec.slotCode slots parityLearner
        ((SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 1 s = x) <;>
        decide)
  calc (1 : ℚ)
      = ∑ x : Fin (2 ^ width), if decide (c0 = x) then (1 : ℚ) else 0 :=
        (SlotCodeSpec.sum_fin_indicator_eq_one c0).symm
    _ ≤ _ := Finset.sum_le_sum fun x _ => hTerm x

private theorem parityLearner_clean_pre (width slots : Nat) (hPos : 1 ≤ width)
    (hEvenW : width % 2 = 0) (s : Fin (slots + 1))
    (rest : {j : Fin (slots + 1) // j ≠ s} → Fin (2 ^ width))
    (hClean : ∀ j, rest j ≠ parityCode width false ∧ rest j ≠ parityCode width true)
    (x : Fin (2 ^ width)) : ∀ (k : Nat), k ≤ s.val →
    memoryAt (campaign (codeDoorSlotSpec width hPos).worldClass width slots
        ((SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest))) parityLearner
      (campaignStart (codeDoorSlotSpec width hPos).worldClass width slots
        ((SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest))) (k * (width + 1)) =
      decide (k % 2 = 1)
  | 0, _ => by rw [Nat.zero_mul]; rfl
  | k + 1, hk => by
    have hkLt : k < slots + 1 := lt_of_lt_of_le (Nat.lt_of_succ_le hk) (Nat.le_of_lt s.isLt)
    rw [parityLearner_step_visit width hPos hEvenW slots _ k,
      parityLearner_clean_pre width slots hPos hEvenW s rest hClean x k (Nat.le_of_succ_le hk)]
    have hSlotNe :
        (⟨k % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ : Fin (slots + 1)) ≠ s := by
      intro hEq
      have hv := congrArg Fin.val hEq
      dsimp only at hv
      rw [Nat.mod_eq_of_lt hkLt] at hv
      exact absurd hv (Nat.ne_of_lt (Nat.lt_of_succ_le hk))
    have hFVal : ((SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest))
        ⟨k % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ =
        rest ⟨⟨k % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩, hSlotNe⟩ := by
      simp only [SlotCodeSpec.slotSplitEquiv, Equiv.coe_fn_symm_mk, dite_eq_right hSlotNe]
    rw [hFVal]
    have hMiss : parityCode width (decide (k % 2 = 1)) ≠
        rest ⟨⟨k % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩, hSlotNe⟩ := by
      have hC := hClean ⟨⟨k % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩, hSlotNe⟩
      cases decide (k % 2 = 1)
      · exact hC.1.symm
      · exact hC.2.symm
    rw [ite_eq_right hMiss]
    by_cases hOdd : k % 2 = 1
    · rw [decide_eq_true hOdd, decide_eq_false (mod2_succ_ne_one hOdd)]; rfl
    · rw [decide_eq_false hOdd, decide_eq_true (mod2_succ_eq_one hOdd)]; rfl

private theorem parityLearner_clean_mid (width slots : Nat) (hPos : 1 ≤ width)
    (hEvenW : width % 2 = 0) (s : Fin (slots + 1))
    (rest : {j : Fin (slots + 1) // j ≠ s} → Fin (2 ^ width))
    (hClean : ∀ j, rest j ≠ parityCode width false ∧ rest j ≠ parityCode width true)
    (x : Fin (2 ^ width)) : ∀ (r : Nat), r ≤ slots →
    memoryAt (campaign (codeDoorSlotSpec width hPos).worldClass width slots
        ((SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest))) parityLearner
      (campaignStart (codeDoorSlotSpec width hPos).worldClass width slots
        ((SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest)))
      ((s.val + 1 + r) * (width + 1)) =
      let m0 : Bool := decide (s.val % 2 = 1)
      let mAfter := if parityCode width m0 = x then m0 else !m0
      if r % 2 = 0 then mAfter else !mAfter
  | 0, _ => by
    simp only [Nat.add_zero, Nat.zero_mod, ↓reduceIte]
    rw [parityLearner_step_visit width hPos hEvenW slots _ s.val,
      parityLearner_clean_pre width slots hPos hEvenW s rest hClean x s.val le_rfl]
    have hSlotEq : (⟨s.val % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ :
        Fin (slots + 1)) = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
    rw [hSlotEq]
    have hS : (SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest) s = x := by
      simp only [SlotCodeSpec.slotSplitEquiv, Equiv.coe_fn_symm_mk, dite_true]
    rw [hS]
  | r + 1, hr => by
    have hrLt : r < slots := Nat.lt_of_succ_le hr
    rw [(Nat.add_assoc (s.val + 1) r 1).symm,
      parityLearner_step_visit width hPos hEvenW slots _ (s.val + 1 + r),
      parityLearner_clean_mid width slots hPos hEvenW s rest hClean x r (Nat.le_of_succ_le hr)]
    have hSlotNe : (⟨(s.val + 1 + r) % (slots + 1),
        Nat.mod_lt _ (Nat.succ_pos slots)⟩ : Fin (slots + 1)) ≠ s := by
      intro hEq
      have hv := congrArg Fin.val hEq
      dsimp only at hv
      have hModEq : (s.val + (1 + r)) % (slots + 1) = s.val := by
        rw [← Nat.add_assoc]; exact hv
      by_cases hSum : s.val + (1 + r) < slots + 1
      · rw [Nat.mod_eq_of_lt hSum] at hModEq
        have h0 : 1 + r = 0 := Nat.add_left_cancel (hModEq.trans (Nat.add_zero s.val).symm)
        exact Nat.succ_ne_zero r ((Nat.add_comm r 1).trans h0)
      · have hGe : slots + 1 ≤ s.val + (1 + r) := Nat.le_of_not_lt hSum
        have hLt2 : s.val + (1 + r) - (slots + 1) < slots + 1 :=
          Nat.sub_lt_left_of_lt_add hGe
            (Nat.add_lt_add s.isLt (Nat.add_comm r 1 ▸ Nat.succ_lt_succ hrLt))
        have hWrap : (s.val + (1 + r)) % (slots + 1) = s.val + (1 + r) - (slots + 1) := by
          rw [Nat.mod_eq_sub_mod hGe, Nat.mod_eq_of_lt hLt2]
        rw [hWrap] at hModEq
        have hEq2 : s.val + (1 + r) = s.val + (slots + 1) := Nat.eq_add_of_sub_eq hGe hModEq
        exact Nat.ne_of_lt (Nat.add_comm r 1 ▸ Nat.succ_lt_succ hrLt) (Nat.add_left_cancel hEq2)
    have hFVal : ((SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest))
        ⟨(s.val + 1 + r) % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ =
        rest ⟨⟨(s.val + 1 + r) % (slots + 1),
          Nat.mod_lt _ (Nat.succ_pos slots)⟩, hSlotNe⟩ := by
      simp only [SlotCodeSpec.slotSplitEquiv, Equiv.coe_fn_symm_mk, dite_eq_right hSlotNe]
    rw [hFVal]
    have hMiss : ∀ b : Bool, parityCode width b ≠
        rest ⟨⟨(s.val + 1 + r) % (slots + 1),
          Nat.mod_lt _ (Nat.succ_pos slots)⟩, hSlotNe⟩ := by
      intro b
      have hC := hClean ⟨⟨(s.val + 1 + r) % (slots + 1),
        Nat.mod_lt _ (Nat.succ_pos slots)⟩, hSlotNe⟩
      cases b
      · exact hC.1.symm
      · exact hC.2.symm
    rw [ite_eq_right (hMiss _)]
    by_cases hE : r % 2 = 0
    · rw [ite_eq_left hE, ite_eq_right (mod2_succ_ne_zero hE)]
    · rw [ite_eq_right hE, ite_eq_left (mod2_succ_eq_zero hE)]; exact Bool.not_not _

private theorem parityLearner_perSlot_clean3 (width slots : Nat) (hPos : 1 ≤ width)
    (hEvenW : width % 2 = 0) (hEvenS : slots % 2 = 0) (s : Fin (slots + 1))
    (rest : {j : Fin (slots + 1) // j ≠ s} → Fin (2 ^ width))
    (hClean : ∀ j, rest j ≠ parityCode width false ∧ rest j ≠ parityCode width true) :
    let spec := codeDoorSlotSpec width hPos
    (3 : ℚ) ≤ ∑ x : Fin (2 ^ width),
      ((if spec.slotHit slots parityLearner
          ((SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 0 s
            then (1 : ℚ) else 0) +
        (if spec.slotHit slots parityLearner
          ((SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 1 s
            then (1 : ℚ) else 0)) := by
  intro spec
  let m0 : Bool := decide (s.val % 2 = 1)
  have hCFNeT : parityCode width false ≠ parityCode width true :=
    parityCode_false_ne_true width hPos
  have hNeNot : parityCode width m0 ≠ parityCode width (!m0) := by
    cases m0
    · exact hCFNeT
    · exact hCFNeT.symm
  have hT0 : campaignTime width slots 0 s = s.val * (width + 1) := by
    unfold campaignTime; rw [Nat.zero_mul, Nat.zero_add]
  have hT1 : campaignTime width slots 1 s = (s.val + 1 + slots) * (width + 1) :=
    congrArg (· * (width + 1)) (by
      rw [Nat.one_mul, Nat.add_comm (slots + 1)]
      exact (congrArg (s.val + ·) (Nat.add_comm slots 1)).trans (Nat.add_assoc s.val 1 slots).symm)
  have hTerm : ∀ x : Fin (2 ^ width),
      ((if spec.slotHit slots parityLearner
          ((SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 0 s
            then (1 : ℚ) else 0) +
        (if spec.slotHit slots parityLearner
          ((SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 1 s
            then (1 : ℚ) else 0)) =
        (if decide (parityCode width m0 = x) then (1 : ℚ) else 0) +
        ((if decide (parityCode width m0 = x) then (1 : ℚ) else 0) +
          (if decide (parityCode width (!m0) = x) then (1 : ℚ) else 0)) := by
    intro x
    unfold SlotCodeSpec.slotHit
    rw [parityLearner_slotCode width slots hPos _ 0 s,
      parityLearner_slotCode width slots hPos _ 1 s,
      hT0, hT1,
      parityLearner_clean_pre width slots hPos hEvenW s rest hClean x s.val le_rfl,
      parityLearner_clean_mid width slots hPos hEvenW s rest hClean x slots le_rfl]
    dsimp only
    rw [ite_eq_left hEvenS]
    have hS : (SlotCodeSpec.slotSplitEquiv (2 ^ width) slots s).symm (x, rest) s = x := by
      simp only [SlotCodeSpec.slotSplitEquiv, Equiv.coe_fn_symm_mk, dite_true]
    rw [hS]
    by_cases h0 : parityCode width m0 = x
    · rw [ite_eq_left h0, decide_eq_true h0]
      have hN1 : parityCode width (!m0) ≠ x := fun h1 => hNeNot (h0.trans h1.symm)
      rw [decide_eq_false hN1]
      simp only [↓reduceIte, Bool.false_eq_true, add_zero]
    · rw [ite_eq_right h0, decide_eq_false h0]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]; rfl
  rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_add_distrib, Finset.sum_add_distrib,
    SlotCodeSpec.sum_fin_indicator_eq_one (parityCode width m0),
    SlotCodeSpec.sum_fin_indicator_eq_one (parityCode width (!m0))]
  exact le_of_eq (by
    change ((3 : Int) : ℚ) = (1 : Int) + ((1 : Int) + (1 : Int))
    rw [← Int.cast_add, ← Int.cast_add]; rfl)

private theorem parityLearner_perSlot_sum (width slots : Nat) (hPos : 1 ≤ width)
    (hEvenW : width % 2 = 0) (hEvenS : slots % 2 = 0) (s : Fin (slots + 1)) :
    let spec := codeDoorSlotSpec width hPos
    (((2 ^ width : Nat) : ℚ) ^ slots) + 2 * ((((2 ^ width - 2 : Nat) : ℚ)) ^ slots) ≤
      ∑ f : Fin (slots + 1) → Fin (2 ^ width),
        ((if spec.slotHit slots parityLearner f 0 s then (1 : ℚ) else 0) +
          (if spec.slotHit slots parityLearner f 1 s then (1 : ℚ) else 0)) := by
  intro spec
  let N := 2 ^ width
  have hCFNeT : parityCode width false ≠ parityCode width true :=
    parityCode_false_ne_true width hPos
  rw [Fintype.sum_equiv (SlotCodeSpec.slotSplitEquiv N slots s) _ (fun p =>
    (if spec.slotHit slots parityLearner
        ((SlotCodeSpec.slotSplitEquiv N slots s).symm p) 0 s then (1 : ℚ) else 0) +
      (if spec.slotHit slots parityLearner
        ((SlotCodeSpec.slotSplitEquiv N slots s).symm p) 1 s then (1 : ℚ) else 0))
    (fun f => by simp only [Equiv.symm_apply_apply]), Fintype.sum_prod_type_right]
  let Clean (rest : {j : Fin (slots + 1) // j ≠ s} → Fin N) : Prop :=
    ∀ j, rest j ≠ parityCode width false ∧ rest j ≠ parityCode width true
  classical
  let cleanSet : Finset ({j : Fin (slots + 1) // j ≠ s} → Fin N) :=
    Finset.univ.filter fun rest => Clean rest
  have hCleanCard : cleanSet.card = (N - 2) ^ slots := by
    let goodFin : Finset (Fin N) :=
      (Finset.univ.erase (parityCode width false)).erase (parityCode width true)
    have hGoodCard : goodFin.card = N - 2 := by
      have hMemT : parityCode width true ∈ Finset.univ.erase (parityCode width false) :=
        Finset.mem_erase.mpr ⟨hCFNeT.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hMemT, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
    have hEqPi : cleanSet =
        Fintype.piFinset (fun _ : {j : Fin (slots + 1) // j ≠ s} => goodFin) := by
      ext rest
      simp only [cleanSet, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
        goodFin, Finset.mem_erase, and_true, Clean]
      exact ⟨fun h j => ⟨(h j).2, (h j).1⟩, fun h j => ⟨(h j).2, (h j).1⟩⟩
    rw [hEqPi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hGoodCard,
      Fintype.card_subtype_compl, Fintype.card_fin]
    have hOne : Fintype.card {j : Fin (slots + 1) // j = s} = 1 := Fintype.card_unique
    rw [hOne, Nat.add_sub_cancel]
  have hCardAll : Fintype.card ({j : Fin (slots + 1) // j ≠ s} → Fin N) = N ^ slots := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
    have hOne : Fintype.card {j : Fin (slots + 1) // j = s} = 1 := Fintype.card_unique
    rw [hOne, Nat.add_sub_cancel]
  have hPoint : ∀ rest : {j : Fin (slots + 1) // j ≠ s} → Fin N,
      (1 : ℚ) + (if rest ∈ cleanSet then (2 : ℚ) else 0) ≤
        ∑ x : Fin N,
          ((if spec.slotHit slots parityLearner
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 0 s then (1 : ℚ) else 0) +
            (if spec.slotHit slots parityLearner
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 1 s
                then (1 : ℚ) else 0)) := by
    intro rest
    by_cases hc : rest ∈ cleanSet
    · rw [ite_eq_left hc]
      have hC : Clean rest := (Finset.mem_filter.mp hc).2
      exact (show (1 : ℚ) + 2 = 3 by
          change ((1 : Int) : ℚ) + (2 : Int) = (3 : Int); rw [← Int.cast_add]; rfl).trans_le
        (parityLearner_perSlot_clean3 width slots hPos hEvenW hEvenS s rest hC)
    · rw [ite_eq_right hc, add_zero]
      exact parityLearner_perSlot_ge1 width slots hPos s rest
  have hSumGe := Finset.sum_le_sum fun rest (_ : rest ∈ Finset.univ) => hPoint rest
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hCardAll, nsmul_eq_mul,
    mul_one, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hCleanCard, nsmul_eq_mul,
    mul_comm, Nat.cast_pow N slots, Nat.cast_pow (N - 2) slots] at hSumGe
  exact hSumGe

theorem parityLearner_classStreamSum_from_slot1_gt (width slots : Nat)
    (hPos : 1 ≤ width) (hEvenW : width % 2 = 0)
    (hSlotsPos : 1 ≤ slots) (hEvenS : slots % 2 = 0)
    (hWide : 4 * (slots + 1) < 2 ^ width) :
    let spec := codeDoorSlotSpec width hPos
    2 * ((slots + 1 : Nat) : ℚ) * ((2 ^ width : Nat) : ℚ) ^ slots <
      classStreamSum (campaignClass spec.worldClass width slots)
        (SlotCodeSpec.allAssignments (2 ^ width) slots)
        spec.pay parityLearner (width + 1) (2 * (slots + 1) * (width + 1)) := by
  intro spec
  let N := 2 ^ width
  have hNGe2 : 2 ≤ N := spec.nGeTwo
  rw [spec.classStreamSum_all_from_slot1_eq slots parityLearner, spec.classStreamSum_all_eq_sum]
  have hTotal : ((slots + 1 : Nat) : ℚ) * (((N : ℚ) ^ slots) + 2 * (((N - 2 : Nat) : ℚ) ^ slots)) ≤
      ∑ s : Fin (slots + 1), ∑ f : Fin (slots + 1) → Fin N,
        ((if spec.slotHit slots parityLearner f 0 s then (1 : ℚ) else 0) +
          (if spec.slotHit slots parityLearner f 1 s then (1 : ℚ) else 0)) := by
    have hS := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
      parityLearner_perSlot_sum width slots hPos hEvenW hEvenS s
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hS
    exact hS
  have hBern := nat_bernoulli_sub_two N hNGe2 slots
  have hNPos : (0 : ℚ) < (N : ℚ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (by decide : 0 < 2) hNGe2)
  have hPowPos : (0 : ℚ) < (N : ℚ) ^ slots := pow_pos hNPos slots
  have hWideQ : (4 : ℚ) * ((slots : ℚ) + 1) < (N : ℚ) := by
    have h1 : ((4 * (slots + 1) : Nat) : ℚ) < (N : ℚ) := Nat.cast_lt.mpr hWide
    rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h1
  have hSlotsPosQ : (0 : ℚ) < (slots : ℚ) := Nat.cast_pos.mpr hSlotsPos
  have hGap : (N : ℚ) * ((slots : ℚ) + 2) <
      2 * ((slots : ℚ) + 1) * ((N : ℚ) - 2 * (slots : ℚ)) :=
    sub_pos.mp (gap_poly_diff (N : ℚ) (slots : ℚ) ▸ mul_pos hSlotsPosQ (sub_pos.mpr hWideQ))
  have hGapPow : (N : ℚ) * (((slots : ℚ) + 2) * (N : ℚ) ^ slots) <
      2 * ((slots : ℚ) + 1) * (((N : ℚ) - 2 * (slots : ℚ)) * (N : ℚ) ^ slots) := by
    have hM := mul_lt_mul_of_pos_right hGap hPowPos
    rwa [mul_assoc, mul_assoc] at hM
  have hS1NN : (0 : ℚ) ≤ 2 * ((slots : ℚ) + 1) :=
    mul_nonneg (by decide) (add_nonneg (Nat.cast_nonneg slots) (by decide))
  have hBernMul : 2 * ((slots : ℚ) + 1) * (((N : ℚ) - 2 * (slots : ℚ)) * (N : ℚ) ^ slots) ≤
      (N : ℚ) * (2 * ((slots : ℚ) + 1) * (((N - 2 : Nat) : ℚ) ^ slots)) := by
    have hM := mul_le_mul_of_nonneg_left hBern hS1NN
    rwa [mul_left_comm (2 * ((slots : ℚ) + 1)) (N : ℚ)] at hM
  have hStrict : ((slots : ℚ) + 2) * (N : ℚ) ^ slots <
      2 * ((slots : ℚ) + 1) * (((N - 2 : Nat) : ℚ) ^ slots) :=
    lt_of_mul_lt_mul_left (lt_of_lt_of_le hGapPow hBernMul) (le_of_lt hNPos)
  have hCastS : ((slots + 1 : Nat) : ℚ) = (slots : ℚ) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
  rw [hCastS] at hTotal ⊢
  have hLtStep : 2 * ((slots : ℚ) + 1) * (N : ℚ) ^ slots <
      ((slots : ℚ) + 1) * ((N : ℚ) ^ slots + 2 * ((N - 2 : Nat) : ℚ) ^ slots) -
        (N : ℚ) ^ slots := by
    have hAdd := add_lt_add_of_le_of_lt (le_refl ((slots : ℚ) * (N : ℚ) ^ slots)) hStrict
    have hL : 2 * ((slots : ℚ) + 1) * (N : ℚ) ^ slots =
        (slots : ℚ) * (N : ℚ) ^ slots + ((slots : ℚ) + 2) * (N : ℚ) ^ slots := by
      rw [← add_mul, two_mul, add_assoc (slots : ℚ) 1, add_left_comm (1 : ℚ) (slots : ℚ),
        ← add_assoc (slots : ℚ) (slots : ℚ), add_assoc, one_add_one_eq_two]
    have hR : ((slots : ℚ) + 1) * ((N : ℚ) ^ slots + 2 * ((N - 2 : Nat) : ℚ) ^ slots) -
        (N : ℚ) ^ slots =
        (slots : ℚ) * (N : ℚ) ^ slots +
          2 * ((slots : ℚ) + 1) * ((N - 2 : Nat) : ℚ) ^ slots := by
      rw [mul_add, add_mul, one_mul, add_assoc, add_comm ((N : ℚ) ^ slots), ← add_assoc,
        add_sub_cancel_right, mul_left_comm ((slots : ℚ) + 1) 2, ← mul_assoc 2]
    rw [hL, hR]; exact hAdd
  exact lt_of_lt_of_le hLtStep (sub_le_sub_right hTotal _)

def natToBits : Nat → List Bool
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)
termination_by n => n

theorem natToBits_injective : ∀ n m : Nat, natToBits n = natToBits m → n = m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hEq
    cases n with
    | zero =>
      cases m with
      | zero => rfl
      | succ m' => rw [natToBits, natToBits] at hEq; cases hEq
    | succ n' =>
      cases m with
      | zero => rw [natToBits, natToBits] at hEq; cases hEq
      | succ m' =>
        simp only [natToBits, List.cons.injEq] at hEq
        have hDiv : (n' + 1) / 2 = (m' + 1) / 2 :=
          ih ((n' + 1) / 2) (Nat.div_lt_self (Nat.succ_pos n') (by decide)) ((m' + 1) / 2) hEq.2
        have hMod : (n' + 1) % 2 = (m' + 1) % 2 := by
          have hB := hEq.1
          rcases Nat.mod_two_eq_zero_or_one (n' + 1) with hn | hn <;>
            rcases Nat.mod_two_eq_zero_or_one (m' + 1) with hm | hm
          · rw [hn, hm]
          · rw [hn, hm] at hB; exact absurd hB (by decide)
          · rw [hn, hm] at hB; exact absurd hB (by decide)
          · rw [hn, hm]
        exact div_mod_eq hDiv hMod

theorem natToBits_len_le : ∀ k n : Nat, n < 2 ^ k → (natToBits n).length ≤ k
  | 0, n, hn => by
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn), natToBits]; exact Nat.zero_le _
  | k + 1, n, hn => by
    cases n with
    | zero => rw [natToBits]; exact Nat.zero_le _
    | succ n' =>
      simp only [natToBits, List.length_cons]
      exact Nat.succ_le_succ (natToBits_len_le k ((n' + 1) / 2) (div2_lt_of_lt_pow_succ hn))

def prefixEncodeBits : List Bool → List Bool
  | [] => [false]
  | b :: rest => true :: b :: prefixEncodeBits rest

theorem prefixEncodeBits_len (xs : List Bool) :
    (prefixEncodeBits xs).length = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons _ rest ih =>
    simp only [prefixEncodeBits, List.length_cons, ih, Nat.mul_add, Nat.mul_one, Nat.add_right_comm]

theorem prefixEncodeBits_prefixFree :
    ∀ xs ys r₁ r₂ : List Bool,
      prefixEncodeBits xs ++ r₁ = prefixEncodeBits ys ++ r₂ → xs = ys ∧ r₁ = r₂
  | [], [], r₁, r₂, h => by
    simp only [prefixEncodeBits, List.cons_append, List.nil_append, List.cons.injEq,
      true_and] at h
    exact ⟨rfl, h⟩
  | [], _ :: _, _, _, h => by
    simp only [prefixEncodeBits, List.cons_append, List.nil_append, List.cons.injEq] at h
    exact absurd h.1 (by decide)
  | _ :: _, [], _, _, h => by
    simp only [prefixEncodeBits, List.cons_append, List.nil_append, List.cons.injEq] at h
    exact absurd h.1 (by decide)
  | a :: xs, b :: ys, r₁, r₂, h => by
    simp only [prefixEncodeBits, List.cons_append, List.cons.injEq] at h
    obtain ⟨hTail, hRest⟩ := prefixEncodeBits_prefixFree xs ys r₁ r₂ h.2.2
    exact ⟨by rw [h.2.1, hTail], hRest⟩

def prefixEncodeNat (n : Nat) : List Bool :=
  prefixEncodeBits (natToBits n)

theorem prefixEncodeNat_prefixFree {n m : Nat} {r₁ r₂ : List Bool}
    (h : prefixEncodeNat n ++ r₁ = prefixEncodeNat m ++ r₂) : n = m ∧ r₁ = r₂ := by
  obtain ⟨hBits, hRest⟩ := prefixEncodeBits_prefixFree (natToBits n) (natToBits m) r₁ r₂ h
  exact ⟨natToBits_injective n m hBits, hRest⟩

theorem prefixEncodeNat_len_le {k n : Nat} (hn : n < 2 ^ k) :
    (prefixEncodeNat n).length ≤ 2 * k + 1 := by
  unfold prefixEncodeNat
  rw [prefixEncodeBits_len]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (natToBits_len_le k n hn)) 1

def u64ToBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: u64ToBitsAux k (n / 2)

theorem u64ToBitsAux_len : ∀ k n : Nat, (u64ToBitsAux k n).length = k
  | 0, _ => rfl
  | k + 1, n => by
    change (u64ToBitsAux k (n / 2)).length + 1 = k + 1
    rw [u64ToBitsAux_len k (n / 2)]

theorem u64ToBitsAux_injective :
    ∀ k n m : Nat, n < 2 ^ k → m < 2 ^ k → u64ToBitsAux k n = u64ToBitsAux k m → n = m
  | 0, n, m, hn, hm, _ =>
    (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hm)).symm
  | k + 1, n, m, hn, hm, hEq => by
    simp only [u64ToBitsAux, List.cons.injEq] at hEq
    have hDiv := u64ToBitsAux_injective k (n / 2) (m / 2)
      (div2_lt_of_lt_pow_succ hn) (div2_lt_of_lt_pow_succ hm) hEq.2
    have hMod : n % 2 = m % 2 := by
      have hB := hEq.1
      rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2 <;>
        rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
      · rw [hn2, hm2]
      · rw [hn2, hm2] at hB; exact absurd hB (by decide)
      · rw [hn2, hm2] at hB; exact absurd hB (by decide)
      · rw [hn2, hm2]
    exact div_mod_eq hDiv hMod

def u64ToBits (x : UInt64) : List Bool :=
  u64ToBitsAux 64 x.toNat

theorem u64ToBits_len (x : UInt64) : (u64ToBits x).length = 64 :=
  u64ToBitsAux_len 64 x.toNat

theorem u64ToBits_injective {x y : UInt64} (h : u64ToBits x = u64ToBits y) : x = y := by
  have hNat := u64ToBitsAux_injective 64 x.toNat y.toNat x.toNat_lt y.toNat_lt h
  exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hNat)

inductive TenDoorCapacityCode where
  | parityLearner
  | v2 (seed : UInt64)
  | tenDoorTwoSlot (slots : Nat)
  | tenDoorOneSlot (slots : Nat)
  | tenDoorLoose (slots : Nat)
  | codeDoorLoose (width : Nat) (hPos : 1 ≤ width) (slots : Nat)

def encodeCapacityCode : TenDoorCapacityCode → List Bool
  | .parityLearner => [false, false, false]
  | .v2 seed => [false, false, true] ++ u64ToBits seed
  | .tenDoorTwoSlot slots => [false, true, false] ++ prefixEncodeNat slots
  | .tenDoorOneSlot slots => [false, true, true] ++ prefixEncodeNat slots
  | .tenDoorLoose slots => [true, false, false] ++ prefixEncodeNat slots
  | .codeDoorLoose width _ slots =>
      [true, false, true] ++ prefixEncodeNat width ++ prefixEncodeNat slots

private theorem prefixEncodeNat_injective {n m : Nat}
    (h : prefixEncodeNat n = prefixEncodeNat m) : n = m :=
  (prefixEncodeNat_prefixFree (r₁ := []) (r₂ := [])
    (by rw [List.append_nil, List.append_nil]; exact h)).1

theorem tenDoorCapacityCode_encode_injective : Function.Injective encodeCapacityCode := by
  intro c₁ c₂ h
  cases c₁ with
  | parityLearner =>
    cases c₂ with
    | parityLearner => rfl
    | v2 _ | tenDoorTwoSlot _ | tenDoorOneSlot _ | tenDoorLoose _ | codeDoorLoose _ _ _ =>
      cases h
  | v2 s₁ =>
    cases c₂ with
    | v2 s₂ =>
      have hT : u64ToBits s₁ = u64ToBits s₂ := by
        dsimp only [encodeCapacityCode] at h; exact List.append_cancel_left h
      exact congrArg TenDoorCapacityCode.v2 (u64ToBits_injective hT)
    | parityLearner | tenDoorTwoSlot _ | tenDoorOneSlot _ | tenDoorLoose _
    | codeDoorLoose _ _ _ => cases h
  | tenDoorTwoSlot s₁ =>
    cases c₂ with
    | tenDoorTwoSlot s₂ =>
      have hT : prefixEncodeNat s₁ = prefixEncodeNat s₂ := by
        dsimp only [encodeCapacityCode] at h; exact List.append_cancel_left h
      exact congrArg TenDoorCapacityCode.tenDoorTwoSlot (prefixEncodeNat_injective hT)
    | parityLearner | v2 _ | tenDoorOneSlot _ | tenDoorLoose _ | codeDoorLoose _ _ _ => cases h
  | tenDoorOneSlot s₁ =>
    cases c₂ with
    | tenDoorOneSlot s₂ =>
      have hT : prefixEncodeNat s₁ = prefixEncodeNat s₂ := by
        dsimp only [encodeCapacityCode] at h; exact List.append_cancel_left h
      exact congrArg TenDoorCapacityCode.tenDoorOneSlot (prefixEncodeNat_injective hT)
    | parityLearner | v2 _ | tenDoorTwoSlot _ | tenDoorLoose _ | codeDoorLoose _ _ _ => cases h
  | tenDoorLoose s₁ =>
    cases c₂ with
    | tenDoorLoose s₂ =>
      have hT : prefixEncodeNat s₁ = prefixEncodeNat s₂ := by
        dsimp only [encodeCapacityCode] at h; exact List.append_cancel_left h
      exact congrArg TenDoorCapacityCode.tenDoorLoose (prefixEncodeNat_injective hT)
    | parityLearner | v2 _ | tenDoorTwoSlot _ | tenDoorOneSlot _ | codeDoorLoose _ _ _ => cases h
  | codeDoorLoose w₁ h₁ s₁ =>
    cases c₂ with
    | codeDoorLoose w₂ h₂ s₂ =>
      have hT : prefixEncodeNat w₁ ++ prefixEncodeNat s₁ =
          prefixEncodeNat w₂ ++ prefixEncodeNat s₂ := by
        dsimp only [encodeCapacityCode] at h
        rw [List.append_assoc, List.append_assoc] at h
        exact List.append_cancel_left h
      obtain ⟨hW, hRest⟩ := prefixEncodeNat_prefixFree hT
      have hS := prefixEncodeNat_injective hRest
      subst hW; subst hS; rfl
    | parityLearner | v2 _ | tenDoorTwoSlot _ | tenDoorOneSlot _ | tenDoorLoose _ => cases h

def tenDoorCapacityArch : ParameterizedClass tenDoorKernelInterface where
  Code := TenDoorCapacityCode
  decode := fun
    | .parityLearner => parityLearner
    | .v2 seed => v2TenDoorKernelAgent seed
    | .tenDoorTwoSlot slots => tenDoorSlotSpec.twoSlotLearner slots
    | .tenDoorOneSlot slots => tenDoorSlotSpec.oneSlotLearner slots
    | .tenDoorLoose slots => tenDoorSlotSpec.looseAgent slots
    | .codeDoorLoose width hPos slots => (codeDoorSlotSpec width hPos).looseAgent slots
  codeBits c := (encodeCapacityCode c).length
  stepWork := fun
    | .parityLearner => 2
    | .v2 _ => v2StepWorkBound tenDoorWireInterface
    | .tenDoorTwoSlot _ => 5
    | .tenDoorOneSlot _ => 4
    | .tenDoorLoose _ => 4
    | .codeDoorLoose _ _ _ => 4

theorem tenDoorCapacityArch_codeBits_pos (c : TenDoorCapacityCode) :
    3 ≤ tenDoorCapacityArch.codeBits c := by
  cases c with
  | parityLearner => exact Nat.le_refl 3
  | v2 _ | tenDoorTwoSlot _ | tenDoorOneSlot _ | tenDoorLoose _ =>
    dsimp only [tenDoorCapacityArch, encodeCapacityCode]
    rw [List.length_append]; exact Nat.le_add_right 3 _
  | codeDoorLoose _ _ _ =>
    dsimp only [tenDoorCapacityArch, encodeCapacityCode]
    rw [List.length_append, List.length_append, Nat.add_assoc]; exact Nat.le_add_right 3 _

theorem tenDoorCapacityArch_stepWork_pos (c : TenDoorCapacityCode) :
    2 ≤ tenDoorCapacityArch.stepWork c := by
  cases c with
  | v2 _ => exact le_trans (by decide : 2 ≤ 4096) (v2StepWorkBound_ge tenDoorWireInterface)
  | parityLearner | tenDoorTwoSlot _ | tenDoorOneSlot _ | tenDoorLoose _ | codeDoorLoose _ _ _ =>
    dsimp only [tenDoorCapacityArch]; decide

theorem v2TenDoorKernelAgent_withinBudget (seed : UInt64) :
    WithinResourceBudget tenDoorCapacityArch (v2ResourceBudget tenDoorWireInterface)
      (v2TenDoorKernelAgent seed) := by
  refine ⟨v2TenDoorKernelAgent_memoryWithin seed, .v2 seed, rfl, ?_, le_rfl⟩
  change ([false, false, true] ++ u64ToBits seed).length ≤ 80
  rw [List.length_append, u64ToBits_len]
  decide

noncomputable def SlotCodeSpec.stationaryBigCampaign
    {interface : Interface} {length N : Nat} (spec : SlotCodeSpec interface length N)
    (arch : ParameterizedClass interface)
    (budget looseBudget : ResourceBudget) (denom slots margin : Nat)
    (hDen : 2 ≤ denom) (hWide : denom ≤ N)
    (hSlots : budget.mutableBits + margin ≤ slots)
    (hLooser : budget.le looseBudget)
    (hLooseMem : MemoryWithin (spec.looseAgent slots) looseBudget.mutableBits)
    (hLooseArch : ∃ c : arch.Code,
      arch.decode c = spec.looseAgent slots ∧
        arch.codeBits c ≤ looseBudget.staticBits ∧ arch.stepWork c ≤ looseBudget.workPerStep)
    (learner : Kernel.Agent interface)
    (hLearnerMem : MemoryWithin learner budget.mutableBits)
    (hLearnerArch : ∃ c : arch.Code,
      arch.decode c = learner ∧
        arch.codeBits c ≤ budget.staticBits ∧ arch.stepWork c ≤ budget.workPerStep)
    (hLearnerBeats :
      2 * ((slots + 1 : Nat) : ℚ) * ((N : ℚ) ^ slots) <
        classStreamSum (campaignClass spec.worldClass length slots)
          (SlotCodeSpec.allAssignments N slots)
          spec.pay learner (length + 1) (2 * (slots + 1) * (length + 1))) :
    StationaryBigCampaign interface arch budget looseBudget
      denom length slots margin (length + 1)
      (2 * (slots + 1) * (length + 1)) where
  family := spec.worldClass
  goals := spec.goals
  cover := 1
  pay := spec.pay
  assignments := SlotCodeSpec.allAssignments N slots
  assignmentsDistinct := SlotCodeSpec.allAssignments_nodup N slots
  concealed := spec.smallShareConcealed denom hDen hWide
  beyond :=
    { reference := spec.refWorld
      origin := spec.start
      conceals := spec.conceals
      cover := 1
      covered := spec.covered
      members := Finset.univ
      distinct := spec.distinct
      beyond := by
        rw [Finset.card_univ, Fintype.card_fin, Nat.one_pow, Nat.mul_one]
        calc 2 ^ (budget.mutableBits + margin)
            < 2 ^ (slots + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le hSlots)
          _ ≤ N ^ (slots + 1) := Nat.pow_le_pow_left spec.nGeTwo _
      feasible := fun c _ => spec.feasible c }
  gap :=
    { looser := hLooser
      monotone := fun _ _ _ hOrd hFit => hFit.mono hOrd
      strictlyBetter := by
        obtain ⟨cL, hDecL, hCodeL, hWorkL⟩ := hLooseArch
        refine ⟨spec.looseAgent slots, ⟨hLooseMem, cL, hDecL, hCodeL, hWorkL⟩, ?_⟩
        intro B hBFit
        rw [spec.looseAgent_classStreamSum]
        exact spec.memoryWithin_classStreamSum_lt slots budget.mutableBits
          (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right _ margin) hSlots))
          B hBFit.memoryWithin }
  neverFinished :=
    { beforeHorizon := by
        have h1 : 1 * (length + 1) < 2 * (slots + 1) * (length + 1) :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.lt_of_lt_of_le (by decide : 1 < 2)
              (Nat.le_mul_of_pos_right 2 (Nat.succ_pos slots)))
            (Nat.succ_pos length)
        rwa [Nat.one_mul] at h1
      continuing := by
        obtain ⟨c1, hDec1, hCode1, hWork1⟩ := hLearnerArch
        refine ⟨learner, ⟨hLearnerMem, c1, hDec1, hCode1, hWork1⟩, ?_⟩
        intro rival _ hFroz
        exact lt_of_le_of_lt
          (spec.freezes_after_slot0_classStreamSum_from_slot1_le slots rival hFroz)
          hLearnerBeats }

theorem quad_le_two_pow : ∀ b : Nat, 10 ≤ b → 4 * (b + 3) * (b + 5) ≤ 2 ^ b := by
  intro b hb
  induction b with
  | zero => exact absurd hb (by decide)
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hb with h10 | hgt
    · rw [← h10]; decide
    · have hb10 : 10 ≤ b := Nat.le_of_lt_succ hgt
      have hPrev := ih hb10
      have hB6 : b + 6 ≤ 2 * (b + 3) := by
        rw [Nat.mul_add, Nat.two_mul]
        exact Nat.add_le_add_right (Nat.le_add_left b b) 6
      have hStep : 4 * (b + 1 + 3) * (b + 1 + 5) ≤ 2 * (4 * (b + 3) * (b + 5)) := by
        have h1 : 4 * (b + 1 + 3) * (b + 1 + 5) ≤ 4 * (b + 5) * (2 * (b + 3)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by rw [Nat.add_assoc]; exact Nat.le_succ (b + 4)))
            (by rw [Nat.add_assoc]; exact hB6)
        have hEq : 4 * (b + 5) * (2 * (b + 3)) = 2 * (4 * (b + 3) * (b + 5)) := by
          rw [Nat.mul_comm 2 (b + 3), ← Nat.mul_assoc, Nat.mul_comm _ 2,
            Nat.mul_assoc 4 (b + 5), Nat.mul_comm (b + 5) (b + 3), ← Nat.mul_assoc,
            Nat.mul_assoc 2, Nat.mul_assoc 4]
        exact Nat.le_trans h1 (Nat.le_of_eq hEq)
      calc 4 * (b + 1 + 3) * (b + 1 + 5)
          ≤ 2 * (4 * (b + 3) * (b + 5)) := hStep
        _ ≤ 2 * 2 ^ b := Nat.mul_le_mul_left 2 hPrev
        _ = 2 ^ (b + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem tenDoor_twoSlot_clock_le_two_pow (b : Nat) (hb : 10 ≤ b) :
    8 * (b + 1 + 1) * (1 + 1) ≤ 2 ^ b := by
  have hQ := quad_le_two_pow b hb
  have hEq : 8 * (b + 1 + 1) * (1 + 1) = (4 * (b + 2)) * 4 := by
    rw [Nat.add_assoc b 1 1, show 1 + 1 = 2 from rfl, Nat.mul_right_comm 8 (b + 2) 2,
      show 8 * 2 = 4 * 4 from rfl, Nat.mul_right_comm 4 4 (b + 2)]
  have hLe : 8 * (b + 1 + 1) * (1 + 1) ≤ 4 * (b + 3) * (b + 5) :=
    Nat.le_trans (Nat.le_of_eq hEq)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.le_succ (b + 2)))
        (Nat.le_trans (by decide : 4 ≤ 10 + 5) (Nat.add_le_add_right hb 5)))
  exact le_trans hLe hQ

theorem tenDoor_v2Slots_codeBits_le :
    (prefixEncodeNat (v2StateBits tenDoorCfg + 1)).length ≤ 73 :=
  prefixEncodeNat_len_le (v2StateBits_lt_pow36 tenDoorCfg)

private theorem len_tag3_le80 (tag : List Bool) (ht : tag.length = 3) :
    (tag ++ prefixEncodeNat (v2StateBits tenDoorCfg + 1)).length ≤ 80 := by
  rw [List.length_append, ht]
  exact Nat.le_trans (Nat.add_le_add_left tenDoor_v2Slots_codeBits_le 3) (by decide)

noncomputable def tenDoor_stationaryBigCampaign :
    StationaryBigCampaign tenDoorKernelInterface tenDoorCapacityArch
      (v2ResourceBudget tenDoorWireInterface)
      ⟨(v2ResourceBudget tenDoorWireInterface).mutableBits +
          ((v2ResourceBudget tenDoorWireInterface).mutableBits + 1 + 1),
        (v2ResourceBudget tenDoorWireInterface).staticBits,
        (v2ResourceBudget tenDoorWireInterface).workPerStep⟩
      defaultShareDenom 1 ((v2ResourceBudget tenDoorWireInterface).mutableBits + 1) 1 2
      (2 * ((v2ResourceBudget tenDoorWireInterface).mutableBits + 1 + 1) * (1 + 1)) :=
  tenDoorSlotSpec.stationaryBigCampaign tenDoorCapacityArch
    (v2ResourceBudget tenDoorWireInterface)
    ⟨(v2ResourceBudget tenDoorWireInterface).mutableBits +
        ((v2ResourceBudget tenDoorWireInterface).mutableBits + 1 + 1),
      (v2ResourceBudget tenDoorWireInterface).staticBits,
      (v2ResourceBudget tenDoorWireInterface).workPerStep⟩
    defaultShareDenom ((v2ResourceBudget tenDoorWireInterface).mutableBits + 1) 1
    (by decide) (by decide) le_rfl ⟨Nat.le_add_right _ _, le_rfl, le_rfl⟩
    (tenDoorSlotSpec.looseAgent_memoryWithin _ _
      (le_trans (by exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8)))
        (tenDoor_twoSlot_clock_le_two_pow _ tenDoorCfg_stateBits_ge_ten)))
    ⟨.tenDoorLoose ((v2ResourceBudget tenDoorWireInterface).mutableBits + 1), rfl,
      by exact len_tag3_le80 [true, false, false] rfl,
      le_trans (by decide : 4 ≤ 4096) (v2StepWorkBound_ge tenDoorWireInterface)⟩
    (tenDoorSlotSpec.twoSlotLearner ((v2ResourceBudget tenDoorWireInterface).mutableBits + 1))
    (tenDoorSlotSpec.twoSlotLearner_memoryWithin _ _
      (tenDoor_twoSlot_clock_le_two_pow _ tenDoorCfg_stateBits_ge_ten))
    ⟨.tenDoorTwoSlot ((v2ResourceBudget tenDoorWireInterface).mutableBits + 1), rfl,
      by exact len_tag3_le80 [false, true, false] rfl,
      le_trans (by decide : 5 ≤ 4096) (v2StepWorkBound_ge tenDoorWireInterface)⟩
    (by
      dsimp only [v2ResourceBudget]
      rw [tenDoorSlotSpec.twoSlotLearner_classStreamSum_from_slot1 _ (Nat.le_add_left 1 _)]
      have hPowPos : (0 : ℚ) < (((10 : Nat) : ℚ) ^ (v2StateBits tenDoorCfg + 1)) :=
        pow_pos (by decide) _
      exact mul_lt_mul_of_pos_right
        (lt_add_of_pos_right _ (by decide : (0 : ℚ) < 1)) hPowPos)

theorem tenDoor_frozen_beats_experienceFree :
    let slots := v2StateBits tenDoorCfg + 1
    let frozen := tenDoorSlotSpec.oneSlotLearner slots
    let learner := tenDoorSlotSpec.twoSlotLearner slots
    WithinResourceBudget tenDoorCapacityArch (v2ResourceBudget tenDoorWireInterface) frozen ∧
    FreezesOnClass (campaignClass tenDoorKernelClass 1 slots) frozen 2 ∧
    (∀ rival, ExperienceFree rival →
      classStreamSum (campaignClass tenDoorKernelClass 1 slots)
          (SlotCodeSpec.allAssignments 10 slots) tenDoorSlotSpec.pay rival 2
          (2 * (slots + 1) * (1 + 1)) <
        classStreamSum (campaignClass tenDoorKernelClass 1 slots)
          (SlotCodeSpec.allAssignments 10 slots) tenDoorSlotSpec.pay frozen 2
          (2 * (slots + 1) * (1 + 1))) ∧
    classStreamSum (campaignClass tenDoorKernelClass 1 slots)
        (SlotCodeSpec.allAssignments 10 slots) tenDoorSlotSpec.pay frozen 2
        (2 * (slots + 1) * (1 + 1)) <
      classStreamSum (campaignClass tenDoorKernelClass 1 slots)
        (SlotCodeSpec.allAssignments 10 slots) tenDoorSlotSpec.pay learner 2
        (2 * (slots + 1) * (1 + 1)) := by
  intro slots frozen learner
  refine ⟨⟨tenDoorSlotSpec.oneSlotLearner_memoryWithin slots (v2StateBits tenDoorCfg)
      (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 8)))
        (tenDoor_twoSlot_clock_le_two_pow _ tenDoorCfg_stateBits_ge_ten)),
      .tenDoorOneSlot slots, rfl,
      len_tag3_le80 [false, true, true] rfl,
      le_trans (by decide : 4 ≤ 4096) (v2StepWorkBound_ge tenDoorWireInterface)⟩,
    tenDoorSlotSpec.oneSlotLearner_freezes_after_slot0 slots,
    fun rival hFree => tenDoorSlotSpec.oneSlotLearner_beats_experienceFree_after_slot0
      slots rival hFree,
    ?_⟩
  dsimp only [tenDoorKernelClass]
  rw [tenDoorSlotSpec.classStreamSum_all_from_slot1_eq slots frozen,
    tenDoorSlotSpec.oneSlotLearner_classStreamSum slots,
    tenDoorSlotSpec.twoSlotLearner_classStreamSum_from_slot1 slots (Nat.le_add_left 1 _)]
  have hPowPos : (0 : ℚ) < (((10 : Nat) : ℚ) ^ slots) := pow_pos (by decide) _
  rw [two_add_one_mul_sub, add_mul, one_mul]
  exact lt_add_of_pos_right _ hPowPos

theorem tenDoor_capacityDependent :
    ∃ target : ℚ, CapacityDependent
      (fun width => ∀ agent : Kernel.Agent tenDoorKernelInterface,
        MemoryWithin agent width →
          classStreamSum (campaignClass tenDoorKernelClass 1 (v2StateBits tenDoorCfg + 1))
            (SlotCodeSpec.allAssignments 10 (v2StateBits tenDoorCfg + 1))
            tenDoorSlotSpec.pay agent 0
            (2 * (v2StateBits tenDoorCfg + 1 + 1) * (1 + 1)) < target)
      (v2StateBits tenDoorCfg)
      (v2StateBits tenDoorCfg + (v2StateBits tenDoorCfg + 1 + 1)) := by
  refine ⟨3 * ((v2StateBits tenDoorCfg + 1 + 1 : Nat) : ℚ) *
      ((10 : ℚ) ^ (v2StateBits tenDoorCfg + 1)),
    Nat.le_add_right _ _, ?_, ?_⟩
  · intro agent hMem
    exact tenDoorSlotSpec.memoryWithin_classStreamSum_lt (v2StateBits tenDoorCfg + 1)
      (v2StateBits tenDoorCfg) (Nat.le_succ _) agent hMem
  · intro hAll
    have hClock : 2 * (v2StateBits tenDoorCfg + 1 + 1) * (1 + 1) ≤
        2 ^ (v2StateBits tenDoorCfg) :=
      le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8)))
        (tenDoor_twoSlot_clock_le_two_pow (v2StateBits tenDoorCfg) tenDoorCfg_stateBits_ge_ten)
    have hLt := hAll (tenDoorSlotSpec.looseAgent (v2StateBits tenDoorCfg + 1))
      (tenDoorSlotSpec.looseAgent_memoryWithin (v2StateBits tenDoorCfg + 1)
        (v2StateBits tenDoorCfg) hClock)
    dsimp only [tenDoorKernelClass] at hLt
    rw [tenDoorSlotSpec.looseAgent_classStreamSum] at hLt
    exact lt_irrefl _ hLt

def scalingLength (b : ResourceBudget) : Nat :=
  2 * ((b.mutableBits + 4) / 2)

def scalingSlots (b : ResourceBudget) : Nat :=
  2 * ((b.mutableBits + 2) / 2)

private theorem two_mul_div2_bounds (n : Nat) :
    2 * (n / 2) ≤ n ∧ n ≤ 2 * (n / 2) + 1 := by
  have hD := Nat.div_add_mod n 2
  have hM : n % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt n (by decide))
  exact ⟨Nat.le_trans (Nat.le_add_right _ (n % 2)) (Nat.le_of_eq hD),
    Nat.le_trans (Nat.le_of_eq hD.symm) (Nat.add_le_add_left hM _)⟩

theorem scalingLength_bounds (b : ResourceBudget) (hb : 10 ≤ b.mutableBits) :
    1 ≤ scalingLength b ∧ scalingLength b % 2 = 0 ∧
      b.mutableBits + 3 ≤ scalingLength b ∧ scalingLength b ≤ b.mutableBits + 4 := by
  have ⟨hLe, hGe⟩ := two_mul_div2_bounds (b.mutableBits + 4)
  have hGe3 : b.mutableBits + 3 ≤ scalingLength b :=
    Nat.le_of_succ_le_succ hGe
  exact ⟨Nat.le_trans (by decide : 1 ≤ 13) (Nat.le_trans (Nat.add_le_add_right hb 3) hGe3),
    Nat.mul_mod_right 2 _, hGe3, hLe⟩

theorem scalingSlots_bounds (b : ResourceBudget) (hb : 10 ≤ b.mutableBits) :
    1 ≤ scalingSlots b ∧ scalingSlots b % 2 = 0 ∧
      b.mutableBits + 1 ≤ scalingSlots b ∧ scalingSlots b ≤ b.mutableBits + 2 := by
  have ⟨hLe, hGe⟩ := two_mul_div2_bounds (b.mutableBits + 2)
  have hGe1 : b.mutableBits + 1 ≤ scalingSlots b :=
    Nat.le_of_succ_le_succ hGe
  exact ⟨Nat.le_trans (by decide : 1 ≤ 11) (Nat.le_trans (Nat.add_le_add_right hb 1) hGe1),
    Nat.mul_mod_right 2 _, hGe1, hLe⟩

theorem scaling_wide (b : ResourceBudget) (hb : 10 ≤ b.mutableBits) :
    4 * (scalingSlots b + 1) < 2 ^ scalingLength b := by
  have hL := (scalingLength_bounds b hb).2.2.1
  have hS := (scalingSlots_bounds b hb).2.2.2
  have hQ := quad_le_two_pow b.mutableBits hb
  have hPow : 2 ^ b.mutableBits ≤ 2 ^ scalingLength b :=
    Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.le_add_right _ 3) hL)
  have hMul : 4 * (scalingSlots b + 1) < 4 * (b.mutableBits + 3) * (b.mutableBits + 5) :=
    calc 4 * (scalingSlots b + 1)
        = (4 * (scalingSlots b + 1)) * 1 := (Nat.mul_one _).symm
      _ ≤ (4 * (b.mutableBits + 3)) * 1 :=
        Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left 4 (Nat.succ_le_succ hS))
      _ < (4 * (b.mutableBits + 3)) * (b.mutableBits + 5) :=
        Nat.mul_lt_mul_of_pos_left
          (Nat.lt_of_lt_of_le (by decide : 1 < 15) (Nat.add_le_add_right hb 5))
          (Nat.mul_pos (by decide) (Nat.succ_pos _))
  exact lt_of_lt_of_le hMul (le_trans hQ hPow)

private theorem scalingLength_pos (b : ResourceBudget) : 1 ≤ scalingLength b :=
  Nat.le_trans (by decide : 1 ≤ 2)
    (Nat.le_mul_of_pos_right 2
      (Nat.div_pos (Nat.le_trans (by decide : 2 ≤ 4) (Nat.le_add_left 4 b.mutableBits))
        (by decide)))

noncomputable def codeDoors_bigScalingFamily :
    BigScalingFamily tenDoorKernelInterface tenDoorCapacityArch ⟨10, 3, 2⟩
      defaultShareDenom 1 where
  positive := by decide
  looseBudget b :=
    ⟨b.mutableBits + (scalingSlots b + 1),
      max b.staticBits
        (tenDoorCapacityArch.codeBits
          (.codeDoorLoose (scalingLength b) (by exact scalingLength_pos b) (scalingSlots b))),
      max b.workPerStep 4⟩
  length := scalingLength
  slots := scalingSlots
  cutoff b := scalingLength b + 1
  horizon b := 2 * (scalingSlots b + 1) * (scalingLength b + 1)
  campaignAt b hB :=
    (codeDoorSlotSpec (scalingLength b) (scalingLength_bounds b hB.1).1).stationaryBigCampaign
      tenDoorCapacityArch b
      ⟨b.mutableBits + (scalingSlots b + 1),
        max b.staticBits
          (tenDoorCapacityArch.codeBits
            (.codeDoorLoose (scalingLength b) (by exact scalingLength_pos b) (scalingSlots b))),
        max b.workPerStep 4⟩
      defaultShareDenom (scalingSlots b) 1 (by decide)
      (by
        have hBm : 10 ≤ b.mutableBits := hB.1
        have hL := (scalingLength_bounds b hBm).2.2.1
        have h16 : 2 ^ 4 ≤ 2 ^ scalingLength b :=
          Nat.pow_le_pow_right (by decide)
            (Nat.le_trans (by decide : 4 ≤ 13) (Nat.le_trans (Nat.add_le_add_right hBm 3) hL))
        exact Nat.le_trans (by decide : 10 ≤ 2 ^ 4) h16)
      (scalingSlots_bounds b hB.1).2.2.1
      ⟨Nat.le_add_right _ _, le_max_left _ _, le_max_left _ _⟩
      ((codeDoorSlotSpec (scalingLength b) (scalingLength_bounds b hB.1).1).looseAgent_memoryWithin
        (scalingSlots b) b.mutableBits
        (by
          have hL := (scalingLength_bounds b hB.1).2.2.2
          have hS := (scalingSlots_bounds b hB.1).2.2.2
          have hQ := quad_le_two_pow b.mutableBits hB.1
          have hLe : 2 * (scalingSlots b + 1) * (scalingLength b + 1) ≤
              4 * (b.mutableBits + 3) * (b.mutableBits + 5) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.succ_le_succ hS)) (Nat.succ_le_succ hL)
          exact le_trans hLe hQ))
      ⟨.codeDoorLoose (scalingLength b) (scalingLength_bounds b hB.1).1 (scalingSlots b),
        rfl, le_max_right _ _, le_max_right _ _⟩
      parityLearner
      (parityLearner_memoryWithin b.mutableBits (Nat.le_trans (by decide : 1 ≤ 10) hB.1))
      ⟨.parityLearner, rfl, hB.2.1, hB.2.2⟩
      (parityLearner_classStreamSum_from_slot1_gt (scalingLength b) (scalingSlots b)
        (scalingLength_bounds b hB.1).1 (scalingLength_bounds b hB.1).2.1
        (scalingSlots_bounds b hB.1).1 (scalingSlots_bounds b hB.1).2.1
        (scaling_wide b hB.1))
  vanishing q :=
    ⟨q, fun b hB hGe => by
      change 0 < (Finset.univ : Finset (Fin (2 ^ scalingLength b))).card ∧
        q * 1 ≤ (Finset.univ : Finset (Fin (2 ^ scalingLength b))).card
      rw [Finset.card_univ, Fintype.card_fin, Nat.mul_one]
      refine ⟨Nat.pow_pos (by decide), ?_⟩
      have hBm : 10 ≤ b.mutableBits := hB.1
      have hL := (scalingLength_bounds b hBm).2.2.1
      have h1 : b.mutableBits < 2 ^ b.mutableBits := Nat.lt_two_pow_self
      have h2 : 2 ^ b.mutableBits ≤ 2 ^ scalingLength b :=
        Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.le_add_right _ 3) hL)
      exact Nat.le_trans hGe (Nat.le_trans (Nat.le_of_lt h1) h2)⟩

theorem codeDoors_frozen_beats_experienceFree (b : ResourceBudget)
    (hB : (⟨10, 3, 2⟩ : ResourceBudget).le b) :
    let w := scalingLength b
    let s := scalingSlots b
    let spec := codeDoorSlotSpec w (scalingLength_bounds b hB.1).1
    let frozen := spec.oneSlotLearner s
    FreezesOnClass (campaignClass spec.worldClass w s) frozen (w + 1) ∧
    (∀ rival, ExperienceFree rival →
      classStreamSum (campaignClass spec.worldClass w s)
          (SlotCodeSpec.allAssignments (2 ^ w) s) spec.pay rival (w + 1)
          (2 * (s + 1) * (w + 1)) <
        classStreamSum (campaignClass spec.worldClass w s)
          (SlotCodeSpec.allAssignments (2 ^ w) s) spec.pay frozen (w + 1)
          (2 * (s + 1) * (w + 1))) ∧
    classStreamSum (campaignClass spec.worldClass w s)
        (SlotCodeSpec.allAssignments (2 ^ w) s) spec.pay frozen (w + 1)
        (2 * (s + 1) * (w + 1)) <
      classStreamSum (campaignClass spec.worldClass w s)
        (SlotCodeSpec.allAssignments (2 ^ w) s) spec.pay parityLearner (w + 1)
        (2 * (s + 1) * (w + 1)) := by
  intro w s spec frozen
  refine ⟨spec.oneSlotLearner_freezes_after_slot0 s,
    fun rival hFree => spec.oneSlotLearner_beats_experienceFree_after_slot0 s rival hFree,
    ?_⟩
  rw [spec.classStreamSum_all_from_slot1_eq s frozen, spec.oneSlotLearner_classStreamSum s,
    two_add_one_mul_sub]
  exact parityLearner_classStreamSum_from_slot1_gt w s
    (scalingLength_bounds b hB.1).1 (scalingLength_bounds b hB.1).2.1
    (scalingSlots_bounds b hB.1).1 (scalingSlots_bounds b hB.1).2.1
    (scaling_wide b hB.1)

theorem v2ResourceBudget_admitted_scaling :
    (⟨10, 3, 2⟩ : ResourceBudget).le (v2ResourceBudget tenDoorWireInterface) :=
  ⟨tenDoorCfg_stateBits_ge_ten, by decide,
    le_trans (by decide : 2 ≤ 4096) (v2StepWorkBound_ge tenDoorWireInterface)⟩

noncomputable def SlotCodeSpec.openStationaryBigCampaign
    {interface : Interface} {length N : Nat} (spec : SlotCodeSpec interface length N)
    (bits looseBits denom slots margin : Nat)
    (hDen : 2 ≤ denom) (hWide : denom ≤ N)
    (hSlots : bits + margin ≤ slots)
    (hLooser : bits ≤ looseBits)
    (hHorizon : 2 * (slots + 1) * (length + 1) ≤ 2 ^ bits)
    (hOneSlotMem : MemoryWithin (spec.oneSlotLearner slots) bits)
    (hLooseMem : MemoryWithin (spec.looseAgent slots) looseBits)
    (learner : Kernel.Agent interface)
    (hLearnerMem : MemoryWithin learner bits)
    (hLearnerBeats :
      2 * ((slots + 1 : Nat) : ℚ) * ((N : ℚ) ^ slots) <
        classStreamSum (campaignClass spec.worldClass length slots)
          (SlotCodeSpec.allAssignments N slots)
          spec.pay learner (length + 1) (2 * (slots + 1) * (length + 1))) :
    OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin (length + 1)
      (2 * (slots + 1) * (length + 1)) where
  family := spec.worldClass
  goals := spec.goals
  cover := 1
  pay := spec.pay
  assignments := SlotCodeSpec.allAssignments N slots
  assignmentsDistinct := SlotCodeSpec.allAssignments_nodup N slots
  cutoffPos := Nat.succ_pos length
  postCutoffCausalRoom := by
    have hLen : 1 ≤ length := spec.lengthPos
    have hS1 : 2 ≤ 2 * (slots + 1) := by omega
    have h4 : 4 ≤ 2 ^ bits :=
      Nat.le_trans (Nat.le_trans (by decide : 4 ≤ 2 * 2)
        (Nat.mul_le_mul hS1 (Nat.succ_le_succ hLen))) hHorizon
    have hBits : 2 ≤ bits := by
      by_contra hLt
      have hPow : 2 ^ bits ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
      exact absurd (Nat.le_trans h4 hPow) (by decide)
    have hMul : 6 * (length + 1) ≤ 2 * (slots + 1) * (length + 1) :=
      Nat.mul_le_mul_right (length + 1) (by omega)
    omega
  twoCycles := le_rfl
  horizonFitsBits := hHorizon
  concealed := spec.smallShareConcealed denom hDen hWide
  beyond :=
    { reference := spec.refWorld
      origin := spec.start
      conceals := spec.conceals
      cover := 1
      covered := spec.covered
      members := Finset.univ
      distinct := spec.distinct
      beyond := by
        rw [Finset.card_univ, Fintype.card_fin, Nat.one_pow, Nat.mul_one]
        calc 2 ^ (bits + margin)
            < 2 ^ (slots + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le hSlots)
          _ ≤ N ^ (slots + 1) := Nat.pow_le_pow_left spec.nGeTwo _
      feasible := fun c _ => spec.feasible c }
  beyondCoverEq := rfl
  beyondMembersEq := rfl
  assignmentsInMembers := fun _ _ _ => Finset.mem_univ _
  assignmentsComplete := fun f _ => Finset.mem_toList.mpr (Finset.mem_univ f)
  payLow := 0
  payHigh := 1
  payGap := by decide
  payAligned := fun index _ state _ => by
    constructor
    · intro hSat
      change spec.timeOf state = length ∧ spec.codeOf state = index at hSat
      change spec.pay (if spec.timeOf state = length ∧ spec.codeOf state = index
        then spec.hit else spec.quiet) = 1
      rw [ite_eq_left hSat]
      unfold SlotCodeSpec.pay
      rw [spec.isHit_hit]; rfl
    · intro hNot
      change ¬ (spec.timeOf state = length ∧ spec.codeOf state = index) at hNot
      change spec.pay (if spec.timeOf state = length ∧ spec.codeOf state = index
        then spec.hit else spec.quiet) = 0
      rw [ite_eq_right hNot]
      unfold SlotCodeSpec.pay
      rw [spec.isHit_quiet]; rfl
  gap :=
    { looser := hLooser
      monotone := fun _ _ _ hOrd hFit => hFit.mono hOrd
      strictlyBetter := by
        refine ⟨spec.looseAgent slots, hLooseMem, ?_⟩
        intro B hBMem
        rw [spec.looseAgent_classStreamSum]
        exact spec.memoryWithin_classStreamSum_lt slots bits
          (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right _ margin) hSlots))
          B hBMem }
  neverFinished :=
    { beforeHorizon := by
        have h1 : 1 * (length + 1) < 2 * (slots + 1) * (length + 1) :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.lt_of_lt_of_le (by decide : 1 < 2)
              (Nat.le_mul_of_pos_right 2 (Nat.succ_pos slots)))
            (Nat.succ_pos length)
        rwa [Nat.one_mul] at h1
      continuing := by
        refine ⟨learner, hLearnerMem, ?_⟩
        intro rival _ hFroz
        exact lt_of_le_of_lt
          (spec.freezes_after_slot0_classStreamSum_from_slot1_le slots rival hFroz)
          hLearnerBeats }
  frozenBeatsExperienceFree :=
    ⟨spec.oneSlotLearner slots, hOneSlotMem, spec.oneSlotLearner_freezes_after_slot0 slots,
      fun rival hFree => spec.oneSlotLearner_beats_experienceFree_after_slot0 slots rival hFree⟩

theorem SlotCodeSpec.openStationaryBigCampaign_inhabited
    {interface : Interface} {length N : Nat} (spec : SlotCodeSpec interface length N)
    (bits looseBits denom slots margin : Nat)
    (hDen : 2 ≤ denom) (hWide : denom ≤ N)
    (hSlots : bits + margin ≤ slots)
    (hLooser : bits ≤ looseBits)
    (hHorizon : 2 * (slots + 1) * (length + 1) ≤ 2 ^ bits)
    (hOneSlotMem : MemoryWithin (spec.oneSlotLearner slots) bits)
    (hLooseMem : MemoryWithin (spec.looseAgent slots) looseBits)
    (learner : Kernel.Agent interface)
    (hLearnerMem : MemoryWithin learner bits)
    (hLearnerBeats :
      2 * ((slots + 1 : Nat) : ℚ) * ((N : ℚ) ^ slots) <
        classStreamSum (campaignClass spec.worldClass length slots)
          (SlotCodeSpec.allAssignments N slots)
          spec.pay learner (length + 1) (2 * (slots + 1) * (length + 1))) :
    Nonempty (OpenStationaryBigCampaign interface bits looseBits
      denom length slots margin (length + 1)
      (2 * (slots + 1) * (length + 1))) :=
  ⟨spec.openStationaryBigCampaign bits looseBits denom slots margin hDen hWide hSlots hLooser
    hHorizon hOneSlotMem hLooseMem learner hLearnerMem hLearnerBeats⟩

theorem SlotCodeSpec.openStationaryBigCampaign_gap_and_neverFinished
    {interface : Interface} {length N : Nat} (spec : SlotCodeSpec interface length N)
    (bits looseBits denom slots margin : Nat)
    (hDen : 2 ≤ denom) (hWide : denom ≤ N)
    (hSlots : bits + margin ≤ slots)
    (hLooser : bits ≤ looseBits)
    (hHorizon : 2 * (slots + 1) * (length + 1) ≤ 2 ^ bits)
    (hOneSlotMem : MemoryWithin (spec.oneSlotLearner slots) bits)
    (hLooseMem : MemoryWithin (spec.looseAgent slots) looseBits)
    (learner : Kernel.Agent interface)
    (hLearnerMem : MemoryWithin learner bits)
    (hLearnerBeats :
      2 * ((slots + 1 : Nat) : ℚ) * ((N : ℚ) ^ slots) <
        classStreamSum (campaignClass spec.worldClass length slots)
          (SlotCodeSpec.allAssignments N slots)
          spec.pay learner (length + 1) (2 * (slots + 1) * (length + 1))) :
    ResourceGap (· ≤ ·) (fun width agent => MemoryWithin agent width)
      (fun agent => classStreamSum (campaignClass spec.worldClass length slots)
        (SlotCodeSpec.allAssignments N slots) spec.pay agent 0
        (2 * (slots + 1) * (length + 1)))
      bits looseBits ∧
    NeverFinished (campaignClass spec.worldClass length slots)
      (fun width agent => MemoryWithin agent width)
      (fun startStep agent => classStreamSum (campaignClass spec.worldClass length slots)
        (SlotCodeSpec.allAssignments N slots) spec.pay agent startStep
        (2 * (slots + 1) * (length + 1)))
      bits (length + 1) (2 * (slots + 1) * (length + 1)) := by
  let c := spec.openStationaryBigCampaign bits looseBits denom slots margin hDen hWide hSlots
    hLooser hHorizon hOneSlotMem hLooseMem learner hLearnerMem hLearnerBeats
  exact ⟨c.gap, c.neverFinished⟩

noncomputable def tenDoor_openStationaryBigCampaign (bits : Nat) (hb : 10 ≤ bits) :
    OpenStationaryBigCampaign tenDoorKernelInterface bits (bits + (bits + 1 + 1))
      defaultShareDenom 1 (bits + 1) 1 2 (2 * (bits + 1 + 1) * (1 + 1)) :=
  tenDoorSlotSpec.openStationaryBigCampaign bits (bits + (bits + 1 + 1))
    defaultShareDenom (bits + 1) 1 (by decide) (by decide) le_rfl (Nat.le_add_right _ _)
    (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8)))
      (tenDoor_twoSlot_clock_le_two_pow bits hb))
    (tenDoorSlotSpec.oneSlotLearner_memoryWithin (bits + 1) bits
      (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 8)))
        (tenDoor_twoSlot_clock_le_two_pow bits hb)))
    (tenDoorSlotSpec.looseAgent_memoryWithin (bits + 1) bits
      (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 8)))
        (tenDoor_twoSlot_clock_le_two_pow bits hb)))
    (tenDoorSlotSpec.twoSlotLearner (bits + 1))
    (tenDoorSlotSpec.twoSlotLearner_memoryWithin (bits + 1) bits
      (tenDoor_twoSlot_clock_le_two_pow bits hb))
    (by
      rw [tenDoorSlotSpec.twoSlotLearner_classStreamSum_from_slot1 (bits + 1) (Nat.le_add_left 1 _)]
      have hPowPos : (0 : ℚ) < (((10 : Nat) : ℚ) ^ (bits + 1)) := pow_pos (by decide) _
      exact mul_lt_mul_of_pos_right
        (lt_add_of_pos_right _ (by decide : (0 : ℚ) < 1)) hPowPos)

noncomputable def tenDoor_v2Bits_openStationaryBigCampaign :
    OpenStationaryBigCampaign tenDoorKernelInterface
      (v2StateBits (AgentConfig.forWire tenDoorWireInterface))
      (v2StateBits (AgentConfig.forWire tenDoorWireInterface) +
        (v2StateBits (AgentConfig.forWire tenDoorWireInterface) + 1 + 1))
      defaultShareDenom 1 (v2StateBits (AgentConfig.forWire tenDoorWireInterface) + 1) 1 2
      (2 * (v2StateBits (AgentConfig.forWire tenDoorWireInterface) + 1 + 1) * (1 + 1)) :=
  tenDoor_openStationaryBigCampaign (v2StateBits (AgentConfig.forWire tenDoorWireInterface))
    tenDoorCfg_stateBits_ge_ten

theorem tenDoor_openStationaryBigCampaign_inhabited (bits : Nat) (hb : 10 ≤ bits) :
    Nonempty (OpenStationaryBigCampaign tenDoorKernelInterface bits (bits + (bits + 1 + 1))
      defaultShareDenom 1 (bits + 1) 1 2 (2 * (bits + 1 + 1) * (1 + 1))) :=
  ⟨tenDoor_openStationaryBigCampaign bits hb⟩

theorem tenDoor_v2Bits_openStationaryBigCampaign_inhabited :
    Nonempty (OpenStationaryBigCampaign tenDoorKernelInterface
      (v2StateBits (AgentConfig.forWire tenDoorWireInterface))
      (v2StateBits (AgentConfig.forWire tenDoorWireInterface) +
        (v2StateBits (AgentConfig.forWire tenDoorWireInterface) + 1 + 1))
      defaultShareDenom 1 (v2StateBits (AgentConfig.forWire tenDoorWireInterface) + 1) 1 2
      (2 * (v2StateBits (AgentConfig.forWire tenDoorWireInterface) + 1 + 1) * (1 + 1))) :=
  ⟨tenDoor_v2Bits_openStationaryBigCampaign⟩

theorem tenDoor_canonicalStationaryBigCampaign_inhabited (bits : Nat) (hb : 10 ≤ bits) :
    Nonempty (StationaryBigCampaign tenDoorKernelInterface
      (canonicalMemoryArch tenDoorKernelInterface)
      ⟨bits, 0, 0⟩ ⟨bits + (bits + 1 + 1), 0, 0⟩
      defaultShareDenom 1 (bits + 1) 1 2 (2 * (bits + 1 + 1) * (1 + 1))) :=
  (tenDoor_openStationaryBigCampaign bits hb).toCanonicalStationaryBigCampaign_inhabited

theorem tenDoor_open_gap_and_neverFinished (bits : Nat) (hb : 10 ≤ bits) :
    ResourceGap (· ≤ ·) (fun width agent => MemoryWithin agent width)
      (fun agent => classStreamSum (campaignClass tenDoorKernelClass 1 (bits + 1))
        (SlotCodeSpec.allAssignments 10 (bits + 1)) tenDoorSlotSpec.pay agent 0
        (2 * (bits + 1 + 1) * (1 + 1)))
      bits (bits + (bits + 1 + 1)) ∧
    NeverFinished (campaignClass tenDoorKernelClass 1 (bits + 1))
      (fun width agent => MemoryWithin agent width)
      (fun startStep agent => classStreamSum (campaignClass tenDoorKernelClass 1 (bits + 1))
        (SlotCodeSpec.allAssignments 10 (bits + 1)) tenDoorSlotSpec.pay agent startStep
        (2 * (bits + 1 + 1) * (1 + 1)))
      bits 2 (2 * (bits + 1 + 1) * (1 + 1)) :=
  ⟨(tenDoor_openStationaryBigCampaign bits hb).gap,
    (tenDoor_openStationaryBigCampaign bits hb).neverFinished⟩

theorem tenDoor_open_capacityDependent (bits : Nat) (hb : 10 ≤ bits) :
    ∃ target : ℚ, CapacityDependent
      (fun width => ∀ agent : Kernel.Agent tenDoorKernelInterface, MemoryWithin agent width →
        classStreamSum (campaignClass tenDoorKernelClass 1 (bits + 1))
          (SlotCodeSpec.allAssignments 10 (bits + 1)) tenDoorSlotSpec.pay agent 0
          (2 * (bits + 1 + 1) * (1 + 1)) < target)
      bits (bits + (bits + 1 + 1)) :=
  (tenDoor_openStationaryBigCampaign bits hb).capacityDependent

theorem tenDoor_open_frozen_beats_experienceFree (bits : Nat) (hb : 10 ≤ bits) :
    let slots := bits + 1
    let frozen := tenDoorSlotSpec.oneSlotLearner slots
    let learner := tenDoorSlotSpec.twoSlotLearner slots
    MemoryWithin frozen bits ∧
    FreezesOnClass (campaignClass tenDoorKernelClass 1 slots) frozen 2 ∧
    (∀ rival, ExperienceFree rival →
      classStreamSum (campaignClass tenDoorKernelClass 1 slots)
          (SlotCodeSpec.allAssignments 10 slots) tenDoorSlotSpec.pay rival 2
          (2 * (slots + 1) * (1 + 1)) <
        classStreamSum (campaignClass tenDoorKernelClass 1 slots)
          (SlotCodeSpec.allAssignments 10 slots) tenDoorSlotSpec.pay frozen 2
          (2 * (slots + 1) * (1 + 1))) ∧
    classStreamSum (campaignClass tenDoorKernelClass 1 slots)
        (SlotCodeSpec.allAssignments 10 slots) tenDoorSlotSpec.pay frozen 2
        (2 * (slots + 1) * (1 + 1)) <
      classStreamSum (campaignClass tenDoorKernelClass 1 slots)
        (SlotCodeSpec.allAssignments 10 slots) tenDoorSlotSpec.pay learner 2
        (2 * (slots + 1) * (1 + 1)) := by
  intro slots frozen learner
  refine ⟨tenDoorSlotSpec.oneSlotLearner_memoryWithin slots bits
      (le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 8)))
        (tenDoor_twoSlot_clock_le_two_pow bits hb)),
    tenDoorSlotSpec.oneSlotLearner_freezes_after_slot0 slots,
    fun rival hFree => tenDoorSlotSpec.oneSlotLearner_beats_experienceFree_after_slot0
      slots rival hFree,
    ?_⟩
  dsimp only [tenDoorKernelClass]
  rw [tenDoorSlotSpec.classStreamSum_all_from_slot1_eq slots frozen,
    tenDoorSlotSpec.oneSlotLearner_classStreamSum slots,
    tenDoorSlotSpec.twoSlotLearner_classStreamSum_from_slot1 slots (Nat.le_add_left 1 _)]
  have hPowPos : (0 : ℚ) < (((10 : Nat) : ℚ) ^ slots) := pow_pos (by decide) _
  rw [two_add_one_mul_sub, add_mul, one_mul]
  exact lt_add_of_pos_right _ hPowPos

theorem v2TenDoorKernelAgent_lt_openTenDoor_loose (seed : UInt64) :
    let bits := v2StateBits (AgentConfig.forWire tenDoorWireInterface)
    let slots := bits + 1
    MemoryWithin (v2TenDoorKernelAgent seed) bits ∧
    classStreamSum (campaignClass tenDoorKernelClass 1 slots)
        (SlotCodeSpec.allAssignments 10 slots) tenDoorSlotSpec.pay
        (v2TenDoorKernelAgent seed) 0 (2 * (slots + 1) * (1 + 1)) <
      classStreamSum (campaignClass tenDoorKernelClass 1 slots)
        (SlotCodeSpec.allAssignments 10 slots) tenDoorSlotSpec.pay
        (tenDoorSlotSpec.looseAgent slots) 0 (2 * (slots + 1) * (1 + 1)) := by
  intro bits slots
  refine ⟨v2TenDoorKernelAgent_memoryWithin seed, ?_⟩
  dsimp only [tenDoorKernelClass]
  rw [tenDoorSlotSpec.looseAgent_classStreamSum slots]
  exact tenDoorSlotSpec.memoryWithin_classStreamSum_lt slots bits
    (Nat.lt_succ_of_lt (Nat.lt_succ_self bits))
    (v2TenDoorKernelAgent seed) (v2TenDoorKernelAgent_memoryWithin seed)

def scalingLengthBits (bits : Nat) : Nat :=
  2 * ((bits + 4) / 2)

def scalingSlotsBits (bits : Nat) : Nat :=
  2 * ((bits + 2) / 2)

theorem scalingLengthBits_bounds (bits : Nat) (hb : 10 ≤ bits) :
    1 ≤ scalingLengthBits bits ∧ scalingLengthBits bits % 2 = 0 ∧
      bits + 3 ≤ scalingLengthBits bits ∧ scalingLengthBits bits ≤ bits + 4 :=
  scalingLength_bounds ⟨bits, 0, 0⟩ hb

theorem scalingSlotsBits_bounds (bits : Nat) (hb : 10 ≤ bits) :
    1 ≤ scalingSlotsBits bits ∧ scalingSlotsBits bits % 2 = 0 ∧
      bits + 1 ≤ scalingSlotsBits bits ∧ scalingSlotsBits bits ≤ bits + 2 :=
  scalingSlots_bounds ⟨bits, 0, 0⟩ hb

theorem scalingBits_wide (bits : Nat) (hb : 10 ≤ bits) :
    4 * (scalingSlotsBits bits + 1) < 2 ^ scalingLengthBits bits :=
  scaling_wide ⟨bits, 0, 0⟩ hb

noncomputable def codeDoors_openBigScalingFamily :
    OpenBigScalingFamily tenDoorKernelInterface 10 defaultShareDenom 1 where
  positive := by decide
  looseBits bits := bits + (scalingSlotsBits bits + 1)
  length := scalingLengthBits
  slots := scalingSlotsBits
  cutoff bits := scalingLengthBits bits + 1
  horizon bits := 2 * (scalingSlotsBits bits + 1) * (scalingLengthBits bits + 1)
  campaignAt bits hb :=
    (codeDoorSlotSpec (scalingLengthBits bits)
        (scalingLengthBits_bounds bits hb).1).openStationaryBigCampaign
      bits (bits + (scalingSlotsBits bits + 1)) defaultShareDenom (scalingSlotsBits bits) 1
      (by decide)
      (by
        have hL := (scalingLengthBits_bounds bits hb).2.2.1
        have h16 : 2 ^ 4 ≤ 2 ^ scalingLengthBits bits :=
          Nat.pow_le_pow_right (by decide)
            (Nat.le_trans (by decide : 4 ≤ 13) (Nat.le_trans (Nat.add_le_add_right hb 3) hL))
        exact Nat.le_trans (by decide : 10 ≤ 2 ^ 4) h16)
      (scalingSlotsBits_bounds bits hb).2.2.1
      (Nat.le_add_right _ _)
      (by
        have hL := (scalingLengthBits_bounds bits hb).2.2.2
        have hS := (scalingSlotsBits_bounds bits hb).2.2.2
        have hQ := quad_le_two_pow bits hb
        have hLe : 2 * (scalingSlotsBits bits + 1) * (scalingLengthBits bits + 1) ≤
            4 * (bits + 3) * (bits + 5) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.succ_le_succ hS)) (Nat.succ_le_succ hL)
        exact le_trans hLe hQ)
      ((codeDoorSlotSpec (scalingLengthBits bits)
          (scalingLengthBits_bounds bits hb).1).oneSlotLearner_memoryWithin
        (scalingSlotsBits bits) bits
        (by
          have hL := (scalingLengthBits_bounds bits hb).2.2.2
          have hS := (scalingSlotsBits_bounds bits hb).2.2.2
          have hQ := quad_le_two_pow bits hb
          have hLe : 4 * (scalingSlotsBits bits + 1) * (scalingLengthBits bits + 1) ≤
              4 * (bits + 3) * (bits + 5) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.succ_le_succ hS)) (Nat.succ_le_succ hL)
          exact le_trans hLe hQ))
      ((codeDoorSlotSpec (scalingLengthBits bits)
          (scalingLengthBits_bounds bits hb).1).looseAgent_memoryWithin
        (scalingSlotsBits bits) bits
        (by
          have hL := (scalingLengthBits_bounds bits hb).2.2.2
          have hS := (scalingSlotsBits_bounds bits hb).2.2.2
          have hQ := quad_le_two_pow bits hb
          have hLe : 2 * (scalingSlotsBits bits + 1) * (scalingLengthBits bits + 1) ≤
              4 * (bits + 3) * (bits + 5) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.succ_le_succ hS)) (Nat.succ_le_succ hL)
          exact le_trans hLe hQ))
      parityLearner
      (parityLearner_memoryWithin bits (Nat.le_trans (by decide : 1 ≤ 10) hb))
      (parityLearner_classStreamSum_from_slot1_gt (scalingLengthBits bits) (scalingSlotsBits bits)
        (scalingLengthBits_bounds bits hb).1 (scalingLengthBits_bounds bits hb).2.1
        (scalingSlotsBits_bounds bits hb).1 (scalingSlotsBits_bounds bits hb).2.1
        (scalingBits_wide bits hb))
  vanishing q :=
    ⟨q, fun bits hb hGe => by
      change 0 < (Finset.univ : Finset (Fin (2 ^ scalingLengthBits bits))).card ∧
        q * 1 ≤ (Finset.univ : Finset (Fin (2 ^ scalingLengthBits bits))).card
      rw [Finset.card_univ, Fintype.card_fin, Nat.mul_one]
      refine ⟨Nat.pow_pos (by decide), ?_⟩
      have hL := (scalingLengthBits_bounds bits hb).2.2.1
      have h1 : bits < 2 ^ bits := Nat.lt_two_pow_self
      have h2 : 2 ^ bits ≤ 2 ^ scalingLengthBits bits :=
        Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.le_add_right _ 3) hL)
      exact Nat.le_trans hGe (Nat.le_trans (Nat.le_of_lt h1) h2)⟩

theorem codeDoors_openBigScalingFamily_inhabited :
    Nonempty (OpenBigScalingFamily tenDoorKernelInterface 10 defaultShareDenom 1) :=
  ⟨codeDoors_openBigScalingFamily⟩

theorem codeDoors_openBigScalingFamily_vanishingShare :
    VanishingShare
      (fun n => (codeDoors_openBigScalingFamily.campaignAt (n + 10) (Nat.le_add_left 10 n)).cover)
      (fun n => (codeDoors_openBigScalingFamily.campaignAt (n + 10)
        (Nat.le_add_left 10 n)).concealed.members.card) :=
  codeDoors_openBigScalingFamily.vanishingShare_along (fun n => n + 10)
    (fun n => Nat.le_add_left 10 n)
    (fun k => ⟨k, fun n hn => Nat.le_trans hn (Nat.le_add_right n 10)⟩)

theorem codeDoors_open_gap_and_neverFinished (bits : Nat) (hb : 10 ≤ bits) :
    let w := scalingLengthBits bits
    let s := scalingSlotsBits bits
    let spec := codeDoorSlotSpec w (scalingLengthBits_bounds bits hb).1
    ResourceGap (· ≤ ·) (fun width agent => MemoryWithin agent width)
      (fun agent => classStreamSum (campaignClass spec.worldClass w s)
        (SlotCodeSpec.allAssignments (2 ^ w) s) spec.pay agent 0
        (2 * (s + 1) * (w + 1)))
      bits (bits + (s + 1)) ∧
    NeverFinished (campaignClass spec.worldClass w s)
      (fun width agent => MemoryWithin agent width)
      (fun startStep agent => classStreamSum (campaignClass spec.worldClass w s)
        (SlotCodeSpec.allAssignments (2 ^ w) s) spec.pay agent startStep
        (2 * (s + 1) * (w + 1)))
      bits (w + 1) (2 * (s + 1) * (w + 1)) :=
  ⟨(codeDoors_openBigScalingFamily.campaignAt bits hb).gap,
    (codeDoors_openBigScalingFamily.campaignAt bits hb).neverFinished⟩

theorem codeDoors_open_frozen_beats_experienceFree (bits : Nat) (hb : 10 ≤ bits) :
    let w := scalingLengthBits bits
    let s := scalingSlotsBits bits
    let spec := codeDoorSlotSpec w (scalingLengthBits_bounds bits hb).1
    let frozen := spec.oneSlotLearner s
    MemoryWithin frozen bits ∧
    FreezesOnClass (campaignClass spec.worldClass w s) frozen (w + 1) ∧
    (∀ rival, ExperienceFree rival →
      classStreamSum (campaignClass spec.worldClass w s)
          (SlotCodeSpec.allAssignments (2 ^ w) s) spec.pay rival (w + 1)
          (2 * (s + 1) * (w + 1)) <
        classStreamSum (campaignClass spec.worldClass w s)
          (SlotCodeSpec.allAssignments (2 ^ w) s) spec.pay frozen (w + 1)
          (2 * (s + 1) * (w + 1))) ∧
    classStreamSum (campaignClass spec.worldClass w s)
        (SlotCodeSpec.allAssignments (2 ^ w) s) spec.pay frozen (w + 1)
        (2 * (s + 1) * (w + 1)) <
      classStreamSum (campaignClass spec.worldClass w s)
        (SlotCodeSpec.allAssignments (2 ^ w) s) spec.pay parityLearner (w + 1)
        (2 * (s + 1) * (w + 1)) := by
  intro w s spec frozen
  have hMem : MemoryWithin frozen bits :=
    spec.oneSlotLearner_memoryWithin s bits
      (by
        have hL := (scalingLengthBits_bounds bits hb).2.2.2
        have hS := (scalingSlotsBits_bounds bits hb).2.2.2
        have hQ := quad_le_two_pow bits hb
        have hLe : 4 * (s + 1) * (w + 1) ≤ 4 * (bits + 3) * (bits + 5) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.succ_le_succ hS)) (Nat.succ_le_succ hL)
        exact le_trans hLe hQ)
  exact ⟨hMem, codeDoors_frozen_beats_experienceFree ⟨bits, 3, 2⟩ ⟨hb, le_rfl, le_rfl⟩⟩

theorem v2TenDoorKernelAgent_lt_openCodeDoors_loose (seed : UInt64) :
    let bits := v2StateBits (AgentConfig.forWire tenDoorWireInterface)
    let w := scalingLengthBits bits
    let s := scalingSlotsBits bits
    let spec := codeDoorSlotSpec w (scalingLengthBits_bounds bits tenDoorCfg_stateBits_ge_ten).1
    MemoryWithin (v2TenDoorKernelAgent seed) bits ∧
    classStreamSum (campaignClass spec.worldClass w s)
        (SlotCodeSpec.allAssignments (2 ^ w) s) spec.pay
        (v2TenDoorKernelAgent seed) 0 (2 * (s + 1) * (w + 1)) <
      classStreamSum (campaignClass spec.worldClass w s)
        (SlotCodeSpec.allAssignments (2 ^ w) s) spec.pay
        (spec.looseAgent s) 0 (2 * (s + 1) * (w + 1)) := by
  intro bits w s spec
  refine ⟨v2TenDoorKernelAgent_memoryWithin seed, ?_⟩
  rw [spec.looseAgent_classStreamSum s]
  exact spec.memoryWithin_classStreamSum_lt s bits
    (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right bits 1)
      (scalingSlotsBits_bounds bits tenDoorCfg_stateBits_ge_ten).2.2.1))
    (v2TenDoorKernelAgent seed) (v2TenDoorKernelAgent_memoryWithin seed)

theorem tenDoorKernelInterface_closedEnum_refutes_open :
    let c := closedEnum_riggedStationaryBigCampaign (interface := tenDoorKernelInterface)
      (by decide) tenDoorQuietPercept tenDoorHitPercept (fun p => p.frame.achieved) rfl rfl
    Nonempty (StationaryBigCampaign tenDoorKernelInterface
      (closedEnumRiggedArch (interface := tenDoorKernelInterface) (by decide)
        (fun p => p.frame.achieved))
      ⟨1, 0, 1⟩ ⟨2, 0, 1⟩ defaultShareDenom 4 1 1 5 10) ∧
    (∀ tight loose : ℕ,
      ¬ ResourceGap (· ≤ ·) (fun width agent => MemoryWithin agent width)
        (fun agent => classStreamSum (campaignClass c.family 4 1) c.assignments c.pay agent 0 10)
        tight loose) ∧
    (∀ bound : ℕ,
      ¬ NeverFinished (campaignClass c.family 4 1)
        (fun width agent => MemoryWithin agent width)
        (fun startStep agent =>
          classStreamSum (campaignClass c.family 4 1) c.assignments c.pay agent startStep 10)
        bound 5 10) :=
  closedEnum_stationaryBigCampaign_refutes_open (interface := tenDoorKernelInterface)
    (by decide) tenDoorQuietPercept tenDoorHitPercept (fun p => p.frame.achieved) rfl rfl

abbrev paddedCodeDoor5LooseAgent : Kernel.Agent tenDoorKernelInterface where
  Memory := SlotCodeSpec.LooseMem 5 1 × Bool
  initial := (((codeDoorSlotSpec 5 (by decide)).looseAgent 1).initial, false)
  act m p :=
    let step := ((codeDoorSlotSpec 5 (by decide)).looseAgent 1).act m.1 p
    (step.1, (step.2, m.2))

private theorem paddedCodeDoor5LooseAgent_card :
    Nonempty (SlotCodeSpec.LooseMem 5 1 × Bool ≃ Fin 192) := by
  let e1 : SlotCodeSpec.LooseMem 5 1 ≃ (Bool × Fin 2 × Fin 6) × (Fin 2 → Bool) :=
    { toFun := fun m => ((m.cycle, m.slot, m.step), m.hits)
      invFun := fun p => ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
      left_inv := fun m => by cases m; rfl
      right_inv := fun p => by rcases p with ⟨⟨_, _, _⟩, _⟩; rfl }
  have : Fintype (SlotCodeSpec.LooseMem 5 1) := Fintype.ofEquiv _ e1.symm
  have hCard : Fintype.card (SlotCodeSpec.LooseMem 5 1 × Bool) = 192 := by
    rw [Fintype.card_prod, Fintype.card_congr e1, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    decide
  exact ⟨(Fintype.equivFin (SlotCodeSpec.LooseMem 5 1 × Bool)).trans (finCongr hCard)⟩

private theorem paddedCodeDoor5LooseAgent_memoryWithin_eight :
    MemoryWithin paddedCodeDoor5LooseAgent 8 := by
  obtain ⟨e⟩ := paddedCodeDoor5LooseAgent_card
  exact ⟨e.toEmbedding.trans ⟨Fin.castLE (by decide : 192 ≤ 2 ^ 8), Fin.castLE_injective _⟩⟩

private theorem paddedCodeDoor5LooseAgent_not_memoryWithin_seven :
    ¬ MemoryWithin paddedCodeDoor5LooseAgent 7 := by
  rintro ⟨embed⟩
  obtain ⟨e⟩ := paddedCodeDoor5LooseAgent_card
  have hInj : Function.Injective (embed ∘ e.symm) := embed.injective.comp e.symm.injective
  have hCard := Fintype.card_le_of_injective _ hInj
  rw [Fintype.card_fin, Fintype.card_fin] at hCard
  omega

private theorem paddedCodeDoor5LooseAgent_loop (w : Kernel.World tenDoorKernelInterface)
    (start : w.State) : ∀ t,
    (loop w paddedCodeDoor5LooseAgent start t).1 =
      (loop w ((codeDoorSlotSpec 5 (by decide)).looseAgent 1) start t).1 ∧
    (loop w paddedCodeDoor5LooseAgent start t).2.1 =
      (loop w ((codeDoorSlotSpec 5 (by decide)).looseAgent 1) start t).2
  | 0 => ⟨rfl, rfl⟩
  | t + 1 => by
    obtain ⟨hS, hM⟩ := paddedCodeDoor5LooseAgent_loop w start t
    constructor
    · change w.step (loop w paddedCodeDoor5LooseAgent start t).1
        (((codeDoorSlotSpec 5 (by decide)).looseAgent 1).act
          (loop w paddedCodeDoor5LooseAgent start t).2.1
          (w.percept (loop w paddedCodeDoor5LooseAgent start t).1)).1 = _
      rw [hS, hM]; rfl
    · change (((codeDoorSlotSpec 5 (by decide)).looseAgent 1).act
        (loop w paddedCodeDoor5LooseAgent start t).2.1
        (w.percept (loop w paddedCodeDoor5LooseAgent start t).1)).2 = _
      rw [hS, hM]; rfl

private theorem paddedCodeDoor5LooseAgent_score :
    let spec := codeDoorSlotSpec 5 (by decide)
    classStreamSum (campaignClass spec.worldClass 5 1) (SlotCodeSpec.allAssignments (2 ^ 5) 1)
      spec.pay paddedCodeDoor5LooseAgent 0 (2 * (1 + 1) * (5 + 1)) =
      3 * ((1 + 1 : Nat) : ℚ) * (((2 ^ 5 : Nat) : ℚ) ^ 1) := by
  intro spec
  have hEq : classStreamSum (campaignClass spec.worldClass 5 1)
      (SlotCodeSpec.allAssignments (2 ^ 5) 1) spec.pay paddedCodeDoor5LooseAgent 0
      (2 * (1 + 1) * (5 + 1)) =
    classStreamSum (campaignClass spec.worldClass 5 1)
      (SlotCodeSpec.allAssignments (2 ^ 5) 1) spec.pay (spec.looseAgent 1) 0
      (2 * (1 + 1) * (5 + 1)) := by
    unfold classStreamSum
    exact congrArg List.sum (List.map_congr_left fun assignment _ => by
      unfold worldStreamSum perceptAt stateAt
      exact congrArg List.sum (List.map_congr_left fun offset _ =>
        congrArg (fun st => spec.pay ((campaign spec.worldClass 5 1 assignment).percept st))
          (paddedCodeDoor5LooseAgent_loop (campaign spec.worldClass 5 1 assignment)
            (campaignStart spec.worldClass 5 1 assignment) (0 + offset)).1))
  exact hEq.trans (spec.looseAgent_classStreamSum 1)

inductive AllAssignmentsClosedEnumCode where
  | base
  | paddedLoose
  deriving DecidableEq

def allAssignmentsClosedEnumArch : ParameterizedClass tenDoorKernelInterface where
  Code := AllAssignmentsClosedEnumCode
  decode := fun
    | .base => constActionAgent (interface := tenDoorKernelInterface) (by decide) false
    | .paddedLoose => paddedCodeDoor5LooseAgent
  codeBits := fun _ => 0
  stepWork := fun _ => 1

theorem allAssignments_closedEnum_gap_refutes_open :
    let spec := codeDoorSlotSpec 5 (by decide)
    let score := fun agent : Kernel.Agent tenDoorKernelInterface =>
      classStreamSum (campaignClass spec.worldClass 5 1) (SlotCodeSpec.allAssignments (2 ^ 5) 1)
        spec.pay agent 0 (2 * (1 + 1) * (5 + 1))
    Nonempty (FeasibleBeyondCapacity spec.worldClass spec.goals 5 1 7 1) ∧
    ResourceGap ResourceBudget.le (WithinResourceBudget allAssignmentsClosedEnumArch)
      score ⟨7, 0, 1⟩ ⟨8, 0, 1⟩ ∧
    (∀ looseBits : Nat,
      ¬ ResourceGap (· ≤ ·) (fun width agent => MemoryWithin agent width) score 7 looseBits) := by
  intro spec score
  refine ⟨⟨{
      reference := spec.refWorld
      origin := spec.start
      conceals := spec.conceals
      cover := 1
      covered := spec.covered
      members := Finset.univ
      distinct := spec.distinct
      beyond := by rw [Finset.card_univ, Fintype.card_fin]; decide
      feasible := fun c _ => spec.feasible c }⟩, ?_, ?_⟩
  · refine ⟨⟨by decide, le_rfl, le_rfl⟩, fun _ _ _ hOrd hFit => hFit.mono hOrd,
      paddedCodeDoor5LooseAgent,
      ⟨paddedCodeDoor5LooseAgent_memoryWithin_eight, .paddedLoose, rfl, le_rfl, le_rfl⟩, ?_⟩
    intro bounded ⟨hMem, code, hEq, _, _⟩
    change score bounded < score paddedCodeDoor5LooseAgent
    dsimp only [score]
    rw [paddedCodeDoor5LooseAgent_score]
    cases code with
    | base =>
      rw [← hEq]
      have hBase := spec.experienceFree_classStreamSum_eq 1
        (constActionAgent (interface := tenDoorKernelInterface) (by decide) false)
        (constActionAgent_experienceFree (interface := tenDoorKernelInterface) (by decide) false)
      change classStreamSum (campaignClass spec.worldClass 5 1)
          (SlotCodeSpec.allAssignments (2 ^ 5) 1) spec.pay
          (constActionAgent (interface := tenDoorKernelInterface) (by decide) false) 0
          (2 * (1 + 1) * (5 + 1)) < _
      rw [hBase]
      have hPos : (0 : ℚ) < ((1 + 1 : Nat) : ℚ) * (((2 ^ 5 : Nat) : ℚ) ^ 1) :=
        mul_pos (Nat.cast_pos.mpr (by decide)) (pow_pos (Nat.cast_pos.mpr (by decide)) 1)
      have hMul := mul_lt_mul_of_pos_right (by decide : (2 : ℚ) < 3) hPos
      rwa [← mul_assoc, ← mul_assoc] at hMul
    | paddedLoose =>
      rw [← hEq] at hMem
      exact absurd hMem paddedCodeDoor5LooseAgent_not_memoryWithin_seven
  · intro looseBits hGap
    obtain ⟨agent, _, hBeats⟩ := hGap.strictlyBetter
    have hLoose7 : MemoryWithin (spec.looseAgent 1) 7 :=
      spec.looseAgent_memoryWithin 1 5 (by decide)
    have hLt := hBeats (spec.looseAgent 1) hLoose7
    dsimp only [score] at hLt
    rw [spec.looseAgent_classStreamSum 1] at hLt
    have hLe := spec.classStreamSum_le_three_mul 1 agent
    exact absurd (lt_of_lt_of_le hLt hLe) (lt_irrefl _)

end AcornVerif.V2.AgentV2CapacityMemory
