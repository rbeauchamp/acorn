module

public import AcornVerif.V2.AgentV2CapacityCampaignLearners

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityMemory

open Acorn Acorn.Features Acorn.Wire Acorn.V2.Agent AcornVerif.Kernel

def codeDoorSlotSpec (width : Nat) (hPos : 1 ≤ width) :
    SlotCodeSpec tenDoorKernelInterface width (2 ^ width) where
  lengthPos := hPos
  nGeTwo := by
    have h1 : 2 ^ 1 ≤ 2 ^ width := Nat.pow_le_pow_right (by decide) hPos
    omega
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
  have h2 : 2 ≤ 2 ^ bits := Nat.le_self_pow (by omega : bits ≠ 0) 2
  refine ⟨⟨fun b => ⟨if b then 1 else 0, by split_ifs <;> omega⟩, fun a b h => ?_⟩⟩
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> simp at hv ⊢

def parityAcc (m0 : Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => parityAcc m0 t + if (if t % 2 = 0 then m0 else !m0) then 2 ^ t else 0

theorem parityAcc_lt (m0 : Bool) : ∀ t, parityAcc m0 t < 2 ^ t
  | 0 => Nat.zero_lt_one
  | t + 1 => by
    have ih := parityAcc_lt m0 t
    simp only [parityAcc, Nat.pow_succ]
    split_ifs <;> omega

theorem parityAcc_mod_two (m0 : Bool) : ∀ t, 1 ≤ t →
    parityAcc m0 t % 2 = if m0 then 1 else 0
  | 0, h => by omega
  | 1, _ => by cases m0 <;> decide
  | t + 2, _ => by
    have ih := parityAcc_mod_two m0 (t + 1) (by omega)
    rw [parityAcc]
    have hPowEven : 2 ^ (t + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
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
  simp at hv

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
      cases (if t % 2 = 0 then m0 else !m0) <;> simp
    · change (if (codeDoorSlotSpec width hPos).quiet.frame.achieved = true then
          (if t % 2 = 0 then m0 else !m0) else !(if t % 2 = 0 then m0 else !m0)) = _
      rw [hQ]
      by_cases hE : t % 2 = 0
      · have hO : ¬ (t + 1) % 2 = 0 := by omega
        simp [hE, hO]
      · have hE1 : (t + 1) % 2 = 0 := by omega
        simp [hE, hE1]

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
  | 0 => by simp
  | k + 1 => by
    have ih := nat_bernoulli_sub_two N hN k
    have hCast : ((N - 2 : Nat) : ℚ) = (N : ℚ) - 2 := by rw [Nat.cast_sub hN]; norm_num
    have hNN : (0 : ℚ) ≤ (N : ℚ) - 2 := by
      have : (2 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
      linarith
    have hPowNN : (0 : ℚ) ≤ (N : ℚ) ^ k := pow_nonneg (Nat.cast_nonneg N) k
    have hStep : ((N : ℚ) - 2) * ((N : ℚ) * ((N - 2 : Nat) : ℚ) ^ k) ≥
        ((N : ℚ) - 2) * (((N : ℚ) - 2 * (k : ℚ)) * (N : ℚ) ^ k) :=
      mul_le_mul_of_nonneg_left ih hNN
    have hLHS : (N : ℚ) * ((N - 2 : Nat) : ℚ) ^ (k + 1) =
        ((N : ℚ) - 2) * ((N : ℚ) * ((N - 2 : Nat) : ℚ) ^ k) := by
      rw [pow_succ, hCast]; ring
    rw [hLHS, pow_succ, Nat.cast_add, Nat.cast_one]
    have hQuad : 0 ≤ 4 * (k : ℚ) * (N : ℚ) ^ k := by positivity
    nlinarith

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
  have hCFNeT : parityCode width false ≠ parityCode width true :=
    parityCode_false_ne_true width hPos
  have hSlotCode : ∀ (f : Fin (slots + 1) → Fin N) (c : Nat) (s : Fin (slots + 1)),
      spec.slotCode slots parityLearner f c s =
        parityCode width (memoryAt (campaign spec.worldClass width slots f) parityLearner
          (campaignStart spec.worldClass width slots f) (campaignTime width slots c s)) := by
    intro f c s
    rw [spec.slotCode_eq_ref]
    unfold stateAt
    change (codeDoorSlotSpec width hPos).codeOf
      (loop (codeDoorSlotSpec width hPos).refWorld (parityLearner.resume _) (0, 0) width).1 = _
    rw [parityLearner_ref_loop width hPos _ width]
    apply Fin.ext
    exact Nat.mod_eq_of_lt (parityAcc_lt _ width)
  have hPerSlot : ∀ s : Fin (slots + 1),
      ((N : ℚ) ^ slots) + 2 * (((N - 2 : Nat) : ℚ) ^ slots) ≤
        ∑ f : Fin (slots + 1) → Fin N,
          ((if spec.slotHit slots parityLearner f 0 s then (1 : ℚ) else 0) +
            (if spec.slotHit slots parityLearner f 1 s then (1 : ℚ) else 0)) := by
    intro s
    rw [Fintype.sum_equiv (SlotCodeSpec.slotSplitEquiv N slots s) _ (fun p =>
      (if spec.slotHit slots parityLearner
          ((SlotCodeSpec.slotSplitEquiv N slots s).symm p) 0 s then (1 : ℚ) else 0) +
        (if spec.slotHit slots parityLearner
          ((SlotCodeSpec.slotSplitEquiv N slots s).symm p) 1 s then (1 : ℚ) else 0))
      (fun f => by simp), Fintype.sum_prod_type_right]
    let Clean (rest : {j : Fin (slots + 1) // j ≠ s} → Fin N) : Prop :=
      ∀ j, rest j ≠ parityCode width false ∧ rest j ≠ parityCode width true
    classical
    have hGe1 : ∀ rest : {j : Fin (slots + 1) // j ≠ s} → Fin N,
        (1 : ℚ) ≤ ∑ x : Fin N,
          ((if spec.slotHit slots parityLearner
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 0 s
                then (1 : ℚ) else 0) +
            (if spec.slotHit slots parityLearner
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 1 s
                then (1 : ℚ) else 0)) := by
      intro rest
      let fRef := (SlotCodeSpec.slotSplitEquiv N slots s).symm (parityCode width false, rest)
      let c0 := spec.slotCode slots parityLearner fRef 0 s
      have hSame0 : ∀ x : Fin N,
          spec.slotCode slots parityLearner
            ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 0 s = c0 := fun x =>
        spec.slotCode_eq_of_mem_eq slots parityLearner _ fRef 0 s
          (spec.memoryAt_cycle0_slot_eq_of_prefix slots parityLearner _ fRef s fun j hj => by
            have hNe : j ≠ s := fun he => by rw [he] at hj; exact Nat.lt_irrefl _ hj
            simp [SlotCodeSpec.slotSplitEquiv, fRef, hNe])
      have hTerm : ∀ x : Fin N,
          (if decide (c0 = x) then (1 : ℚ) else 0) ≤
            (if spec.slotHit slots parityLearner
                ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 0 s then (1 : ℚ) else 0) +
              (if spec.slotHit slots parityLearner
                ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 1 s
                  then (1 : ℚ) else 0) := by
        intro x
        unfold SlotCodeSpec.slotHit
        rw [hSame0 x]
        have hS : (SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest) s = x := by
          simp [SlotCodeSpec.slotSplitEquiv]
        rw [hS]
        have hNN : (0 : ℚ) ≤ if decide (spec.slotCode slots parityLearner
            ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 1 s = x)
            then (1 : ℚ) else 0 := by split_ifs <;> norm_num
        linarith
      calc (1 : ℚ)
          = ∑ x : Fin N, if decide (c0 = x) then (1 : ℚ) else 0 :=
            (SlotCodeSpec.sum_fin_indicator_eq_one c0).symm
        _ ≤ _ := Finset.sum_le_sum fun x _ => hTerm x
    have hClean3 : ∀ rest : {j : Fin (slots + 1) // j ≠ s} → Fin N, Clean rest →
        (3 : ℚ) ≤ ∑ x : Fin N,
          ((if spec.slotHit slots parityLearner
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 0 s
                then (1 : ℚ) else 0) +
            (if spec.slotHit slots parityLearner
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 1 s
                then (1 : ℚ) else 0)) := by
      intro rest hClean
      let m0 : Bool := decide (s.val % 2 = 1)
      have hPre : ∀ (x : Fin N) (k : Nat), k ≤ s.val →
          memoryAt (campaign spec.worldClass width slots
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest))) parityLearner
            (campaignStart spec.worldClass width slots
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest))) (k * (width + 1)) =
            decide (k % 2 = 1) := by
        intro x k
        induction k with
        | zero => intro _; simp [memoryAt, loop, parityLearner]
        | succ k ih =>
          intro hk
          have hkLt : k < slots + 1 := lt_of_lt_of_le (Nat.lt_of_succ_le hk) (Nat.le_of_lt s.isLt)
          rw [parityLearner_step_visit width hPos hEvenW slots _ k, ih (Nat.le_of_succ_le hk)]
          have hSlotNe : (⟨k % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ : Fin (slots + 1)) ≠
              s := by
            intro hEq
            have hv := congrArg Fin.val hEq
            dsimp only at hv
            rw [Nat.mod_eq_of_lt hkLt] at hv
            omega
          have hFVal : ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest))
              ⟨k % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ =
              rest ⟨⟨k % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩, hSlotNe⟩ := by
            simp [SlotCodeSpec.slotSplitEquiv, hSlotNe]
          rw [hFVal]
          have hMiss : parityCode width (decide (k % 2 = 1)) ≠
              rest ⟨⟨k % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩, hSlotNe⟩ := by
            have hC := hClean ⟨⟨k % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩, hSlotNe⟩
            cases decide (k % 2 = 1)
            · exact hC.1.symm
            · exact hC.2.symm
          rw [ite_eq_right hMiss]
          by_cases hOdd : k % 2 = 1
          · have hE : (k + 1) % 2 ≠ 1 := by omega
            simp [hOdd, hE]
          · have hO : (k + 1) % 2 = 1 := by omega
            simp [hOdd, hO]
      have hMid : ∀ (x : Fin N) (r : Nat), r ≤ slots →
          memoryAt (campaign spec.worldClass width slots
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest))) parityLearner
            (campaignStart spec.worldClass width slots
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)))
            ((s.val + 1 + r) * (width + 1)) =
            let mAfter := if parityCode width m0 = x then m0 else !m0
            if r % 2 = 0 then mAfter else !mAfter := by
        intro x r
        induction r with
        | zero =>
          intro _
          simp only [Nat.add_zero, Nat.zero_mod, ↓reduceIte]
          rw [parityLearner_step_visit width hPos hEvenW slots _ s.val, hPre x s.val le_rfl]
          have hSlotEq : (⟨s.val % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ :
              Fin (slots + 1)) = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
          rw [hSlotEq]
          have hS : (SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest) s = x := by
            simp [SlotCodeSpec.slotSplitEquiv]
          rw [hS]
        | succ r ih =>
          intro hr
          have hrLt : r < slots := Nat.lt_of_succ_le hr
          rw [show s.val + 1 + (r + 1) = (s.val + 1 + r) + 1 by omega,
            parityLearner_step_visit width hPos hEvenW slots _ (s.val + 1 + r),
            ih (Nat.le_of_succ_le hr)]
          have hSlotNe : (⟨(s.val + 1 + r) % (slots + 1),
              Nat.mod_lt _ (Nat.succ_pos slots)⟩ : Fin (slots + 1)) ≠ s := by
            intro hEq
            have hv := congrArg Fin.val hEq
            dsimp only at hv
            have hModEq : (s.val + (1 + r)) % (slots + 1) = s.val % (slots + 1) := by
              rw [Nat.mod_eq_of_lt s.isLt]; simpa [Nat.add_assoc] using hv
            have hSub : (1 + r) % (slots + 1) = 0 := by
              have h1 : s.val + (1 + r) < s.val + (slots + 1) := by omega
              have hLt2 : 1 + r < slots + 1 := by omega
              by_cases hSum : s.val + (1 + r) < slots + 1
              · rw [Nat.mod_eq_of_lt hSum, Nat.mod_eq_of_lt s.isLt] at hModEq; omega
              · have hWrap : (s.val + (1 + r)) % (slots + 1) =
                    s.val + (1 + r) - (slots + 1) := by
                  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                rw [hWrap, Nat.mod_eq_of_lt s.isLt] at hModEq; omega
            rw [Nat.mod_eq_of_lt (by omega)] at hSub
            omega
          have hFVal : ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest))
              ⟨(s.val + 1 + r) % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ =
              rest ⟨⟨(s.val + 1 + r) % (slots + 1),
                Nat.mod_lt _ (Nat.succ_pos slots)⟩, hSlotNe⟩ := by
            simp [SlotCodeSpec.slotSplitEquiv, hSlotNe]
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
          · have hO : ¬ (r + 1) % 2 = 0 := by omega
            simp [hE, hO]
          · have hE1 : (r + 1) % 2 = 0 := by omega
            simp [hE, hE1]
      have hTerm : ∀ x : Fin N,
          ((if spec.slotHit slots parityLearner
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 0 s then (1 : ℚ) else 0) +
            (if spec.slotHit slots parityLearner
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 1 s then (1 : ℚ) else 0)) =
            (if decide (parityCode width m0 = x) then (1 : ℚ) else 0) +
            ((if decide (parityCode width m0 = x) then (1 : ℚ) else 0) +
              (if decide (parityCode width (!m0) = x) then (1 : ℚ) else 0)) := by
        intro x
        unfold SlotCodeSpec.slotHit
        rw [hSlotCode _ 0 s, hSlotCode _ 1 s]
        have hT0 : campaignTime width slots 0 s = s.val * (width + 1) := by
          unfold campaignTime; simp
        have hT1 : campaignTime width slots 1 s = (s.val + 1 + slots) * (width + 1) := by
          unfold campaignTime; ring
        rw [hT0, hT1, hPre x s.val le_rfl, hMid x slots le_rfl, ite_eq_left hEvenS]
        have hS : (SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest) s = x := by
          simp [SlotCodeSpec.slotSplitEquiv]
        rw [hS]
        have hNeNot : parityCode width m0 ≠ parityCode width (!m0) := by
          cases m0
          · exact hCFNeT
          · exact hCFNeT.symm
        by_cases h0 : parityCode width m0 = x
        · rw [ite_eq_left h0, decide_eq_true h0]
          have hN1 : parityCode width (!m0) ≠ x := fun h1 => hNeNot (h0.trans h1.symm)
          rw [decide_eq_false hN1]
          simp
        · rw [ite_eq_right h0, decide_eq_false h0]
          simp
      rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_add_distrib, Finset.sum_add_distrib,
        SlotCodeSpec.sum_fin_indicator_eq_one (parityCode width m0),
        SlotCodeSpec.sum_fin_indicator_eq_one (parityCode width (!m0))]
      norm_num
    let cleanSet : Finset ({j : Fin (slots + 1) // j ≠ s} → Fin N) :=
      Finset.univ.filter fun rest => Clean rest
    have hCleanCard : cleanSet.card = (N - 2) ^ slots := by
      let goodFin : Finset (Fin N) :=
        (Finset.univ.erase (parityCode width false)).erase (parityCode width true)
      have hGoodCard : goodFin.card = N - 2 := by
        have hMemT : parityCode width true ∈ Finset.univ.erase (parityCode width false) :=
          Finset.mem_erase.mpr ⟨hCFNeT.symm, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hMemT, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        omega
      have hEqPi : cleanSet =
          Fintype.piFinset (fun _ : {j : Fin (slots + 1) // j ≠ s} => goodFin) := by
        ext rest
        simp only [cleanSet, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
          goodFin, Finset.mem_erase, and_true, Clean]
        constructor
        · intro h j; exact ⟨(h j).2, (h j).1⟩
        · intro h j; exact ⟨(h j).2, (h j).1⟩
      rw [hEqPi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hGoodCard,
        Fintype.card_subtype_compl, Fintype.card_fin]
      have hOne : Fintype.card {j : Fin (slots + 1) // j = s} = 1 := Fintype.card_unique
      rw [hOne]; simp
    have hCardAll : Fintype.card ({j : Fin (slots + 1) // j ≠ s} → Fin N) = N ^ slots := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
      have hOne : Fintype.card {j : Fin (slots + 1) // j = s} = 1 := Fintype.card_unique
      rw [hOne]; simp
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
        linarith [hClean3 rest hC]
      · rw [ite_eq_right hc, add_zero]
        exact hGe1 rest
    have hSumGe := Finset.sum_le_sum fun rest (_ : rest ∈ Finset.univ) => hPoint rest
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hCardAll, nsmul_eq_mul,
      mul_one, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hCleanCard, nsmul_eq_mul,
      mul_comm] at hSumGe
    exact_mod_cast hSumGe
  rw [spec.classStreamSum_all_from_slot1_eq slots parityLearner, spec.classStreamSum_all_eq_sum]
  have hTotal : ((slots + 1 : Nat) : ℚ) * (((N : ℚ) ^ slots) + 2 * (((N - 2 : Nat) : ℚ) ^ slots)) ≤
      ∑ s : Fin (slots + 1), ∑ f : Fin (slots + 1) → Fin N,
        ((if spec.slotHit slots parityLearner f 0 s then (1 : ℚ) else 0) +
          (if spec.slotHit slots parityLearner f 1 s then (1 : ℚ) else 0)) := by
    have hS := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hPerSlot s
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hS
    exact hS
  have hBern := nat_bernoulli_sub_two N hNGe2 slots
  have hNPos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (by omega : 0 < N)
  have hPowPos : (0 : ℚ) < (N : ℚ) ^ slots := pow_pos hNPos slots
  have hWideQ : (4 : ℚ) * ((slots : ℚ) + 1) < (N : ℚ) := by
    have h1 : 4 * (slots + 1) < N := hWide
    exact_mod_cast h1
  have hSlotsPosQ : (1 : ℚ) ≤ (slots : ℚ) := by exact_mod_cast hSlotsPos
  have hStrictN : (N : ℚ) * (((slots : ℚ) + 2) * (N : ℚ) ^ slots) <
      (N : ℚ) * (2 * ((slots : ℚ) + 1) * (((N - 2 : Nat) : ℚ) ^ slots)) := by
    have h1 : 2 * ((slots : ℚ) + 1) * (((N : ℚ) - 2 * (slots : ℚ)) * (N : ℚ) ^ slots) ≤
        (N : ℚ) * (2 * ((slots : ℚ) + 1) * (((N - 2 : Nat) : ℚ) ^ slots)) := by
      have hMul := mul_le_mul_of_nonneg_left hBern (by positivity : (0 : ℚ) ≤ 2 * ((slots : ℚ) + 1))
      linarith
    have hGap : (N : ℚ) * ((slots : ℚ) + 2) <
        2 * ((slots : ℚ) + 1) * ((N : ℚ) - 2 * (slots : ℚ)) := by
      have hQuad : 4 * (slots : ℚ) * ((slots : ℚ) + 1) < (slots : ℚ) * (N : ℚ) := by
        nlinarith
      nlinarith
    have hGapPow := mul_lt_mul_of_pos_right hGap hPowPos
    nlinarith
  have hStrict : ((slots : ℚ) + 2) * (N : ℚ) ^ slots <
      2 * ((slots : ℚ) + 1) * (((N - 2 : Nat) : ℚ) ^ slots) :=
    lt_of_mul_lt_mul_left hStrictN (le_of_lt hNPos)
  have hCastS : ((slots + 1 : Nat) : ℚ) = (slots : ℚ) + 1 := by exact_mod_cast rfl
  rw [hCastS] at hTotal ⊢
  linarith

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
      | succ m' => simp [natToBits] at hEq
    | succ n' =>
      cases m with
      | zero => simp [natToBits] at hEq
      | succ m' =>
        simp only [natToBits, List.cons.injEq] at hEq
        have hDiv : (n' + 1) / 2 = (m' + 1) / 2 :=
          ih ((n' + 1) / 2) (by omega) ((m' + 1) / 2) hEq.2
        have hMod : (n' + 1) % 2 = (m' + 1) % 2 := by
          have hB := hEq.1
          have hn := Nat.mod_two_eq_zero_or_one (n' + 1)
          have hm := Nat.mod_two_eq_zero_or_one (m' + 1)
          rcases hn with hn | hn <;> rcases hm with hm | hm <;> simp [hn, hm] at hB ⊢
        omega

theorem natToBits_len_le : ∀ k n : Nat, n < 2 ^ k → (natToBits n).length ≤ k
  | 0, n, hn => by
    have h0 : n = 0 := by omega
    rw [h0]; simp [natToBits]
  | k + 1, n, hn => by
    cases n with
    | zero => simp [natToBits]
    | succ n' =>
      simp only [natToBits, List.length_cons]
      have hHalf : (n' + 1) / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hn; omega
      have ih := natToBits_len_le k ((n' + 1) / 2) hHalf
      omega

def prefixEncodeBits : List Bool → List Bool
  | [] => [false]
  | b :: rest => true :: b :: prefixEncodeBits rest

theorem prefixEncodeBits_len (xs : List Bool) :
    (prefixEncodeBits xs).length = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => simp only [prefixEncodeBits, List.length_cons, ih]; omega

theorem prefixEncodeBits_prefixFree :
    ∀ xs ys r₁ r₂ : List Bool,
      prefixEncodeBits xs ++ r₁ = prefixEncodeBits ys ++ r₂ → xs = ys ∧ r₁ = r₂
  | [], [], r₁, r₂, h => by
    simp only [prefixEncodeBits, List.cons_append, List.nil_append, List.cons.injEq,
      true_and] at h
    exact ⟨rfl, h⟩
  | [], _ :: _, _, _, h => by simp [prefixEncodeBits] at h
  | _ :: _, [], _, _, h => by simp [prefixEncodeBits] at h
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
  have h := natToBits_len_le k n hn
  omega

def u64ToBitsAux : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: u64ToBitsAux k (n / 2)

theorem u64ToBitsAux_len : ∀ k n : Nat, (u64ToBitsAux k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp [u64ToBitsAux, u64ToBitsAux_len k (n / 2)]

theorem u64ToBitsAux_injective :
    ∀ k n m : Nat, n < 2 ^ k → m < 2 ^ k → u64ToBitsAux k n = u64ToBitsAux k m → n = m
  | 0, n, m, hn, hm, _ => by omega
  | k + 1, n, m, hn, hm, hEq => by
    simp only [u64ToBitsAux, List.cons.injEq] at hEq
    have hDiv := u64ToBitsAux_injective k (n / 2) (m / 2)
      (by rw [Nat.pow_succ] at hn; omega) (by rw [Nat.pow_succ] at hm; omega) hEq.2
    have hMod : n % 2 = m % 2 := by
      have hB := hEq.1
      rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2 <;>
        rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2 <;>
        simp [hn2, hm2] at hB ⊢
    omega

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

theorem tenDoorCapacityCode_encode_injective : Function.Injective encodeCapacityCode := by
  intro c₁ c₂ h
  cases c₁ <;> cases c₂ <;> simp only [encodeCapacityCode, List.cons_append, List.nil_append,
    List.cons.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, and_false] at h
  · rfl
  · exact congrArg TenDoorCapacityCode.v2 (u64ToBits_injective h.2.2.2)
  · have hEq := (prefixEncodeNat_prefixFree (r₁ := []) (r₂ := [])
      (by simpa using h.2.2.2)).1
    exact congrArg TenDoorCapacityCode.tenDoorTwoSlot hEq
  · have hEq := (prefixEncodeNat_prefixFree (r₁ := []) (r₂ := [])
      (by simpa using h.2.2.2)).1
    exact congrArg TenDoorCapacityCode.tenDoorOneSlot hEq
  · have hEq := (prefixEncodeNat_prefixFree (r₁ := []) (r₂ := [])
      (by simpa using h.2.2.2)).1
    exact congrArg TenDoorCapacityCode.tenDoorLoose hEq
  · obtain ⟨hW, hRest⟩ := prefixEncodeNat_prefixFree h.2.2.2
    have hS := (prefixEncodeNat_prefixFree (r₁ := []) (r₂ := []) (by simpa using hRest)).1
    subst hW; subst hS; rfl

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
  cases c <;> simp [tenDoorCapacityArch, encodeCapacityCode]

theorem tenDoorCapacityArch_stepWork_pos (c : TenDoorCapacityCode) :
    2 ≤ tenDoorCapacityArch.stepWork c := by
  cases c with
  | v2 _ => exact le_trans (by decide : 2 ≤ 4096) (v2StepWorkBound_ge tenDoorWireInterface)
  | _ => simp [tenDoorCapacityArch]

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
      beyond := by
        rw [Finset.card_univ, Fintype.card_fin, Nat.one_pow, Nat.mul_one]
        calc 2 ^ (budget.mutableBits + margin)
            < 2 ^ (slots + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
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
        exact spec.memoryWithin_classStreamSum_lt slots budget.mutableBits (by omega)
          B hBFit.memoryWithin }
  neverFinished :=
    { beforeHorizon := by
        have h1 : 1 * (length + 1) < 2 * (slots + 1) * (length + 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos length)
        omega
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
  | zero => omega
  | succ b ih =>
    by_cases h10 : b + 1 = 10
    · rw [h10]; decide
    · have hb10 : 10 ≤ b := by omega
      have hPrev := ih hb10
      have hStep : 4 * (b + 4) * (b + 6) ≤ 2 * (4 * (b + 3) * (b + 5)) := by nlinarith
      calc 4 * (b + 1 + 3) * (b + 1 + 5)
          = 4 * (b + 4) * (b + 6) := by ring
        _ ≤ 2 * (4 * (b + 3) * (b + 5)) := hStep
        _ ≤ 2 * 2 ^ b := Nat.mul_le_mul_left 2 hPrev
        _ = 2 ^ (b + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem tenDoor_twoSlot_clock_le_two_pow (b : Nat) (hb : 10 ≤ b) :
    8 * (b + 1 + 1) * (1 + 1) ≤ 2 ^ b := by
  have hQ := quad_le_two_pow b hb
  have hLe : 8 * (b + 1 + 1) * (1 + 1) ≤ 4 * (b + 3) * (b + 5) := by nlinarith
  exact le_trans hLe hQ

theorem tenDoor_v2Slots_codeBits_le :
    (prefixEncodeNat (v2StateBits tenDoorCfg + 1)).length ≤ 73 :=
  prefixEncodeNat_len_le (v2StateBits_lt_pow36 tenDoorCfg)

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
      (le_trans (by nlinarith)
        (tenDoor_twoSlot_clock_le_two_pow _ tenDoorCfg_stateBits_ge_ten)))
    ⟨.tenDoorLoose ((v2ResourceBudget tenDoorWireInterface).mutableBits + 1), rfl,
      by
        change ([true, false, false] ++ prefixEncodeNat (v2StateBits tenDoorCfg + 1)).length ≤ 80
        rw [List.length_append]
        have h := tenDoor_v2Slots_codeBits_le
        simp only [List.length_cons, List.length_nil]
        omega,
      le_trans (by decide : 4 ≤ 4096) (v2StepWorkBound_ge tenDoorWireInterface)⟩
    (tenDoorSlotSpec.twoSlotLearner ((v2ResourceBudget tenDoorWireInterface).mutableBits + 1))
    (tenDoorSlotSpec.twoSlotLearner_memoryWithin _ _
      (tenDoor_twoSlot_clock_le_two_pow _ tenDoorCfg_stateBits_ge_ten))
    ⟨.tenDoorTwoSlot ((v2ResourceBudget tenDoorWireInterface).mutableBits + 1), rfl,
      by
        change ([false, true, false] ++ prefixEncodeNat (v2StateBits tenDoorCfg + 1)).length ≤ 80
        rw [List.length_append]
        have h := tenDoor_v2Slots_codeBits_le
        simp only [List.length_cons, List.length_nil]
        omega,
      le_trans (by decide : 5 ≤ 4096) (v2StepWorkBound_ge tenDoorWireInterface)⟩
    (by
      dsimp only [v2ResourceBudget]
      rw [tenDoorSlotSpec.twoSlotLearner_classStreamSum_from_slot1 _ (by omega)]
      have hPowPos : (0 : ℚ) < (((10 : Nat) : ℚ) ^ (v2StateBits tenDoorCfg + 1)) :=
        pow_pos (by norm_num) _
      nlinarith)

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
      (le_trans (by dsimp only [slots]; nlinarith)
        (tenDoor_twoSlot_clock_le_two_pow _ tenDoorCfg_stateBits_ge_ten)),
      .tenDoorOneSlot slots, rfl,
      by
        change ([false, true, true] ++ prefixEncodeNat (v2StateBits tenDoorCfg + 1)).length ≤ 80
        rw [List.length_append]
        have h := tenDoor_v2Slots_codeBits_le
        simp only [List.length_cons, List.length_nil]
        omega,
      le_trans (by decide : 4 ≤ 4096) (v2StepWorkBound_ge tenDoorWireInterface)⟩,
    tenDoorSlotSpec.oneSlotLearner_freezes_after_slot0 slots,
    fun rival hFree => tenDoorSlotSpec.oneSlotLearner_beats_experienceFree_after_slot0
      slots rival hFree,
    ?_⟩
  dsimp only [tenDoorKernelClass]
  rw [tenDoorSlotSpec.classStreamSum_all_from_slot1_eq slots frozen,
    tenDoorSlotSpec.oneSlotLearner_classStreamSum slots,
    tenDoorSlotSpec.twoSlotLearner_classStreamSum_from_slot1 slots (by omega)]
  have hPowPos : (0 : ℚ) < (((10 : Nat) : ℚ) ^ slots) := pow_pos (by norm_num) _
  nlinarith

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
      (v2StateBits tenDoorCfg) (by omega) agent hMem
  · intro hAll
    have hClock : 2 * (v2StateBits tenDoorCfg + 1 + 1) * (1 + 1) ≤
        2 ^ (v2StateBits tenDoorCfg) :=
      le_trans (by nlinarith)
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

theorem scalingLength_bounds (b : ResourceBudget) (hb : 10 ≤ b.mutableBits) :
    1 ≤ scalingLength b ∧ scalingLength b % 2 = 0 ∧
      b.mutableBits + 3 ≤ scalingLength b ∧ scalingLength b ≤ b.mutableBits + 4 := by
  unfold scalingLength; omega

theorem scalingSlots_bounds (b : ResourceBudget) (hb : 10 ≤ b.mutableBits) :
    1 ≤ scalingSlots b ∧ scalingSlots b % 2 = 0 ∧
      b.mutableBits + 1 ≤ scalingSlots b ∧ scalingSlots b ≤ b.mutableBits + 2 := by
  unfold scalingSlots; omega

theorem scaling_wide (b : ResourceBudget) (hb : 10 ≤ b.mutableBits) :
    4 * (scalingSlots b + 1) < 2 ^ scalingLength b := by
  have hL := (scalingLength_bounds b hb).2.2.1
  have hS := (scalingSlots_bounds b hb).2.2.2
  have hQ := quad_le_two_pow b.mutableBits hb
  have hPow : 2 ^ b.mutableBits ≤ 2 ^ scalingLength b :=
    Nat.pow_le_pow_right (by decide) (by omega)
  nlinarith

noncomputable def codeDoors_bigScalingFamily :
    BigScalingFamily tenDoorKernelInterface tenDoorCapacityArch ⟨10, 3, 2⟩
      defaultShareDenom 1 where
  positive := by decide
  looseBudget b :=
    ⟨b.mutableBits + (scalingSlots b + 1),
      max b.staticBits
        (tenDoorCapacityArch.codeBits
          (.codeDoorLoose (scalingLength b) (by unfold scalingLength; omega) (scalingSlots b))),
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
            (.codeDoorLoose (scalingLength b) (by unfold scalingLength; omega) (scalingSlots b))),
        max b.workPerStep 4⟩
      defaultShareDenom (scalingSlots b) 1 (by decide)
      (by
        have hBm : 10 ≤ b.mutableBits := hB.1
        have hL := (scalingLength_bounds b hBm).2.2.1
        have h16 : 2 ^ 4 ≤ 2 ^ scalingLength b :=
          Nat.pow_le_pow_right (by decide) (by omega)
        change 10 ≤ 2 ^ scalingLength b
        omega)
      (scalingSlots_bounds b hB.1).2.2.1
      ⟨Nat.le_add_right _ _, le_max_left _ _, le_max_left _ _⟩
      ((codeDoorSlotSpec (scalingLength b) (scalingLength_bounds b hB.1).1).looseAgent_memoryWithin
        (scalingSlots b) b.mutableBits
        (by
          have hL := (scalingLength_bounds b hB.1).2.2.2
          have hS := (scalingSlots_bounds b hB.1).2.2.2
          have hQ := quad_le_two_pow b.mutableBits hB.1
          nlinarith))
      ⟨.codeDoorLoose (scalingLength b) (scalingLength_bounds b hB.1).1 (scalingSlots b),
        rfl, le_max_right _ _, le_max_right _ _⟩
      parityLearner
      (parityLearner_memoryWithin b.mutableBits (by have hBm : 10 ≤ b.mutableBits := hB.1; omega))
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
        Nat.pow_le_pow_right (by decide) (by omega)
      omega⟩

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
  rw [spec.classStreamSum_all_from_slot1_eq s frozen, spec.oneSlotLearner_classStreamSum s]
  have hGt := parityLearner_classStreamSum_from_slot1_gt w s
    (scalingLength_bounds b hB.1).1 (scalingLength_bounds b hB.1).2.1
    (scalingSlots_bounds b hB.1).1 (scalingSlots_bounds b hB.1).2.1
    (scaling_wide b hB.1)
  linarith

theorem v2ResourceBudget_admitted_scaling :
    (⟨10, 3, 2⟩ : ResourceBudget).le (v2ResourceBudget tenDoorWireInterface) :=
  ⟨tenDoorCfg_stateBits_ge_ten, by decide,
    le_trans (by decide : 2 ≤ 4096) (v2StepWorkBound_ge tenDoorWireInterface)⟩

end AcornVerif.V2.AgentV2CapacityMemory
