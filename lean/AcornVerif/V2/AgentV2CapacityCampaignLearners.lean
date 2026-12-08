module

public import AcornVerif.V2.AgentV2CapacityCampaignBound

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityMemory.SlotCodeSpec

open Acorn Acorn.Features AcornVerif.Kernel

variable {interface : Interface} {length N : Nat} (spec : SlotCodeSpec interface length N)

private theorem q_one_add_one : (1 : ℚ) + 1 = 2 := by decide +kernel
private theorem q_one_add_two : (1 : ℚ) + ((1 : ℚ) + 1) = 3 := by decide +kernel
private theorem q_two_add_one : (2 : ℚ) + 1 = 3 := by decide +kernel
private theorem q_two_add_two : (2 : ℚ) + 2 = 4 := by decide +kernel
private theorem q_six_sub_two : (3 : ℚ) + 3 - 2 = 4 := by decide +kernel
private theorem q_two_sub_one : (2 : ℚ) - 1 = 1 := by decide +kernel

private theorem card_rest_slots (N slots : Nat) (s : Fin (slots + 1)) :
    Fintype.card ({j : Fin (slots + 1) // j ≠ s} → Fin N) = N ^ slots := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
  have hOne : Fintype.card {j : Fin (slots + 1) // j = s} = 1 := Fintype.card_unique
  rw [hOne, Nat.add_sub_cancel]

private theorem slotSplitEquiv_symm_self (N slots : Nat) (s : Fin (slots + 1))
    (x : Fin N) (rest : {j : Fin (slots + 1) // j ≠ s} → Fin N) :
    (SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest) s = x := by
  simp only [slotSplitEquiv, Equiv.coe_fn_symm_mk, ↓reduceDIte]

private theorem campaignTime_zero_zero (length slots : Nat) (hk : 0 < slots + 1) :
    campaignTime length slots 0 ⟨0, hk⟩ = 0 := by
  unfold campaignTime
  dsimp only
  rw [Nat.zero_mul, Nat.zero_add, Nat.zero_mul]

private theorem campaignTime_cycle1_zero (length slots : Nat) :
    campaignTime length slots 1 0 =
      campaignTime length slots 0 ⟨slots, Nat.lt_succ_self slots⟩ + (length + 1) := by
  unfold campaignTime
  change (1 * (slots + 1) + 0) * (length + 1) =
    (0 * (slots + 1) + slots) * (length + 1) + (length + 1)
  rw [Nat.one_mul, Nat.add_zero, Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.one_mul]

private theorem hit_pair_two_codes (c0 c1 x : Fin N) (hNe : c0 ≠ c1) :
    (if decide (c0 = x) = true then (1 : ℚ) else 0) +
      (if decide ((if decide (c0 = x) = true then c0 else c1) = x) = true then (1 : ℚ) else 0) =
    (if decide (c0 = x) = true then (1 : ℚ) else 0) +
      ((if decide (c0 = x) = true then (1 : ℚ) else 0) +
        (if decide (c1 = x) = true then (1 : ℚ) else 0)) := by
  by_cases h0 : c0 = x
  · subst h0
    rw [decide_eq_true rfl, decide_eq_false hNe.symm, ite_eq_left rfl, ite_eq_left rfl,
      decide_eq_true rfl, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, add_zero]
  · rw [decide_eq_false h0, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
      zero_add, zero_add]

structure LooseMem (length slots : Nat) where
  cycle : Bool
  slot : Fin (slots + 1)
  step : Fin (length + 1)
  hits : Fin (slots + 1) → Bool

def looseAgent (slots : Nat) : Kernel.Agent interface where
  Memory := LooseMem length slots
  initial := ⟨false, 0, ⟨0, Nat.succ_pos length⟩, fun _ => false⟩
  act m p :=
    let chosen : Fin N :=
      if !m.cycle then spec.code0
      else if m.hits m.slot then spec.code0 else spec.code1
    let act := spec.codeAct chosen m.step.val
    if hLt : m.step.val < length then
      (act, { m with step := ⟨m.step.val + 1, by omega⟩ })
    else
      let nextHits :=
        if !m.cycle then Function.update m.hits m.slot (spec.isHit p) else m.hits
      let nextSlot : Fin (slots + 1) :=
        ⟨(m.slot.val + 1) % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩
      let nextCycle := if m.slot.val + 1 = slots + 1 then true else m.cycle
      (act, ⟨nextCycle, nextSlot, ⟨0, Nat.succ_pos length⟩, nextHits⟩)

theorem looseAgent_memoryWithin (slots bits : Nat)
    (hClock : 2 * (slots + 1) * (length + 1) ≤ 2 ^ bits) :
    MemoryWithin (spec.looseAgent slots) (bits + (slots + 1)) := by
  let e1 : LooseMem length slots ≃
      (Bool × Fin (slots + 1) × Fin (length + 1)) × (Fin (slots + 1) → Bool) :=
    { toFun := fun m => ((m.cycle, m.slot, m.step), m.hits)
      invFun := fun p => ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
      left_inv := fun m => by cases m; rfl
      right_inv := fun p => by rcases p with ⟨⟨_, _, _⟩, _⟩; rfl }
  have : Fintype (LooseMem length slots) := Fintype.ofEquiv _ e1.symm
  have hCard : Fintype.card (LooseMem length slots) ≤ 2 ^ (bits + (slots + 1)) := by
    rw [Fintype.card_congr e1, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, Nat.pow_add 2 bits (slots + 1)]
    have hAssoc : 2 * ((slots + 1) * (length + 1)) = 2 * (slots + 1) * (length + 1) :=
      (Nat.mul_assoc 2 (slots + 1) (length + 1)).symm
    rw [hAssoc]
    exact Nat.mul_le_mul_right _ hClock
  exact ⟨(Fintype.equivFin (LooseMem length slots)).toEmbedding.trans
    ⟨Fin.castLE hCard, Fin.castLE_injective hCard⟩⟩

theorem looseAgent_ref_loop (slots : Nat) (cycle : Bool) (slot : Fin (slots + 1))
    (hits : Fin (slots + 1) → Bool) :
    ∀ t (hLe : t ≤ length),
      let chosen := if !cycle then spec.code0 else if hits slot then spec.code0 else spec.code1
      loop spec.refWorld
          ((spec.looseAgent slots).resume ⟨cycle, slot, ⟨0, Nat.succ_pos length⟩, hits⟩)
          spec.start t =
        (path spec.refWorld spec.start (spec.codeAct chosen) t,
          ⟨cycle, slot, ⟨t, Nat.lt_succ_of_le hLe⟩, hits⟩)
  | 0, _ => rfl
  | t + 1, hLe => by
    have hLt : t < length := Nat.lt_of_succ_le hLe
    have ih := looseAgent_ref_loop slots cycle slot hits t (Nat.le_of_succ_le hLe)
    change interact spec.refWorld _ (loop spec.refWorld _ spec.start t) = _
    rw [ih]
    simp only [interact, looseAgent, Agent.resume, dite_eq_left hLt]
    rfl

theorem looseAgent_visitEnd (slots : Nat) (cycle : Bool) (slot : Fin (slots + 1))
    (hits : Fin (slots + 1) → Bool) (target : Fin N) :
    let chosen := if !cycle then spec.code0 else if hits slot then spec.code0 else spec.code1
    visitEnd (spec.looseAgent slots) spec.worldClass
        ⟨cycle, slot, ⟨0, Nat.succ_pos length⟩, hits⟩ target length =
      ⟨if slot.val + 1 = slots + 1 then true else cycle,
        ⟨(slot.val + 1) % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩,
        ⟨0, Nat.succ_pos length⟩,
        if !cycle then Function.update hits slot (decide (chosen = target)) else hits⟩ := by
  intro chosen
  unfold visitEnd memoryAt perceptAt stateAt
  rw [spec.member_loop_eq_ref_le target _ length le_rfl,
    spec.looseAgent_ref_loop slots cycle slot hits length le_rfl]
  have hTime : spec.timeOf (path spec.refWorld spec.start (spec.codeAct chosen) length) = length :=
    spec.path_timeOf _ length
  have hCode : spec.codeOf (path spec.refWorld spec.start (spec.codeAct chosen) length) = chosen :=
    spec.codeAct_hits chosen
  have hIsHit : spec.isHit ((spec.memberWorld target).percept
      (path spec.refWorld spec.start (spec.codeAct chosen) length)) = decide (chosen = target) := by
    dsimp only [memberWorld]
    by_cases hEq : chosen = target
    · rw [ite_eq_left ⟨hTime, hCode.trans hEq⟩, decide_eq_true hEq, spec.isHit_hit]
    · rw [ite_eq_right (fun ⟨_, hC⟩ => hEq (hCode.symm.trans hC)),
        decide_eq_false hEq, spec.isHit_quiet]
  simp only [looseAgent, dite_eq_right (Nat.lt_irrefl length)]
  dsimp only [memberWorld] at hIsHit
  change ({ cycle := _, slot := _, step := _, hits := if (!cycle) = true then
      Function.update hits slot (spec.isHit (if _ then _ else _)) else hits } :
      LooseMem length slots) = _
  rw [hIsHit]

theorem looseAgent_memoryAt_cycle0 (slots : Nat) (f : Fin (slots + 1) → Fin N) :
    ∀ k (hk : k < slots + 1),
      memoryAt (campaign spec.worldClass length slots f) (spec.looseAgent slots)
          (campaignStart spec.worldClass length slots f)
          (campaignTime length slots 0 ⟨k, hk⟩) =
        ⟨false, ⟨k, hk⟩, ⟨0, Nat.succ_pos length⟩,
          fun j => if j.val < k then decide (spec.code0 = f j) else false⟩
  | 0, hk => by
    rw [campaignTime_zero_zero length slots hk]
    exact congrArg (LooseMem.mk false ⟨0, hk⟩ ⟨0, Nat.succ_pos length⟩)
      (funext fun j => (ite_eq_right (Nat.not_lt_zero j.val)).symm)
  | k + 1, hk => by
    have hk' : k < slots + 1 := Nat.lt_of_succ_lt hk
    rw [campaign_memory_next (spec.looseAgent slots) 0 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl,
      looseAgent_memoryAt_cycle0 slots f k hk',
      spec.looseAgent_visitEnd slots false ⟨k, hk'⟩ _ (f ⟨k, hk'⟩)]
    have hNe : k + 1 ≠ slots + 1 := Nat.ne_of_lt hk
    have hMod : (k + 1) % (slots + 1) = k + 1 := Nat.mod_eq_of_lt hk
    simp only [Bool.not_false, ↓reduceIte, hNe]
    congr 1
    · exact Fin.ext hMod
    · funext j
      by_cases hEq : j = ⟨k, hk'⟩
      · subst hEq
        rw [Function.update_self, ite_eq_left (Nat.lt_succ_self k)]
      · have hVNe : j.val ≠ k := fun hv => hEq (Fin.ext hv)
        rw [Function.update_of_ne hEq]
        by_cases hLt : j.val < k
        · rw [ite_eq_left hLt, ite_eq_left (Nat.lt_succ_of_lt hLt)]
        · have hNLt1 : ¬ j.val < k + 1 :=
            fun h => hLt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hVNe)
          rw [ite_eq_right hLt, ite_eq_right hNLt1]

theorem looseAgent_memoryAt_cycle1_start (slots : Nat) (f : Fin (slots + 1) → Fin N) :
    memoryAt (campaign spec.worldClass length slots f) (spec.looseAgent slots)
        (campaignStart spec.worldClass length slots f) (campaignTime length slots 1 0) =
      ⟨true, 0, ⟨0, Nat.succ_pos length⟩, fun j => decide (spec.code0 = f j)⟩ := by
  rw [campaignTime_cycle1_zero, memoryAt_add, campaign_state_slot]
  have hRet := congrArg Prod.snd (campaign_return (family := spec.worldClass) (assignment := f)
    (length := length) (spec.looseAgent slots) ⟨slots, Nat.lt_succ_self slots⟩
    (memoryAt (campaign spec.worldClass length slots f) (spec.looseAgent slots)
      (campaignStart spec.worldClass length slots f)
      (campaignTime length slots 0 ⟨slots, Nat.lt_succ_self slots⟩)))
  exact hRet.trans (by
    dsimp only
    rw [spec.looseAgent_memoryAt_cycle0 slots f slots (Nat.lt_succ_self slots),
      spec.looseAgent_visitEnd slots false ⟨slots, Nat.lt_succ_self slots⟩ _ (f ⟨slots, _⟩)]
    simp only [Bool.not_false, ↓reduceIte]
    congr 1
    · exact Fin.ext (Nat.mod_self (slots + 1))
    · funext j
      by_cases hEq : j = ⟨slots, Nat.lt_succ_self slots⟩
      · subst hEq; exact Function.update_self _ _ _
      · have hLt : j.val < slots :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun hv => hEq (Fin.ext hv))
        rw [Function.update_of_ne hEq, ite_eq_left hLt])

theorem looseAgent_memoryAt_cycle1 (slots : Nat) (f : Fin (slots + 1) → Fin N) :
    ∀ k (hk : k < slots + 1),
      memoryAt (campaign spec.worldClass length slots f) (spec.looseAgent slots)
          (campaignStart spec.worldClass length slots f)
          (campaignTime length slots 1 ⟨k, hk⟩) =
        ⟨true, ⟨k, hk⟩, ⟨0, Nat.succ_pos length⟩, fun j => decide (spec.code0 = f j)⟩
  | 0, _ => spec.looseAgent_memoryAt_cycle1_start slots f
  | k + 1, hk => by
    have hk' : k < slots + 1 := Nat.lt_of_succ_lt hk
    rw [campaign_memory_next (spec.looseAgent slots) 1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl,
      looseAgent_memoryAt_cycle1 slots f k hk',
      spec.looseAgent_visitEnd slots true ⟨k, hk'⟩ _ (f ⟨k, hk'⟩)]
    have hMod : (k + 1) % (slots + 1) = k + 1 := Nat.mod_eq_of_lt hk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ite_self]
    congr 1
    exact Fin.ext hMod

theorem looseAgent_classStreamSum (slots : Nat) :
    classStreamSum (campaignClass spec.worldClass length slots)
        (SlotCodeSpec.allAssignments N slots)
        spec.pay (spec.looseAgent slots) 0 (2 * (slots + 1) * (length + 1)) =
      3 * ((slots + 1 : Nat) : ℚ) * ((N : ℚ) ^ slots) := by
  rw [spec.classStreamSum_all_eq_sum]
  have hCode0 : ∀ f s,
      spec.slotCode slots (spec.looseAgent slots) f 0 s = spec.code0 := fun f s => by
    rw [spec.slotCode_eq_ref, spec.looseAgent_memoryAt_cycle0 slots f s.val s.isLt]
    unfold stateAt
    rw [spec.looseAgent_ref_loop slots false s _ length le_rfl]
    simp only [Bool.not_false, ↓reduceIte]
    exact spec.codeAct_hits spec.code0
  have hCode1 : ∀ f s, spec.slotCode slots (spec.looseAgent slots) f 1 s =
      if decide (spec.code0 = f s) then spec.code0 else spec.code1 := fun f s => by
    rw [spec.slotCode_eq_ref, spec.looseAgent_memoryAt_cycle1 slots f s.val s.isLt]
    unfold stateAt
    rw [spec.looseAgent_ref_loop slots true s _ length le_rfl]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact spec.codeAct_hits _
  have hPerSlot : ∀ s : Fin (slots + 1),
      (∑ f : Fin (slots + 1) → Fin N,
        ((if spec.slotHit slots (spec.looseAgent slots) f 0 s then (1 : ℚ) else 0) +
          (if spec.slotHit slots (spec.looseAgent slots) f 1 s then (1 : ℚ) else 0))) =
        3 * ((N : ℚ) ^ slots) := by
    intro s
    rw [Fintype.sum_equiv (SlotCodeSpec.slotSplitEquiv N slots s) _ (fun p =>
      (if spec.slotHit slots (spec.looseAgent slots)
          ((SlotCodeSpec.slotSplitEquiv N slots s).symm p) 0 s then (1 : ℚ) else 0) +
        (if spec.slotHit slots (spec.looseAgent slots)
          ((SlotCodeSpec.slotSplitEquiv N slots s).symm p) 1 s then (1 : ℚ) else 0))
      (fun f => by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type_right]
    have hInner : ∀ rest : {j : Fin (slots + 1) // j ≠ s} → Fin N,
        (∑ x : Fin N,
          ((if spec.slotHit slots (spec.looseAgent slots)
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 0 s then (1 : ℚ) else 0) +
            (if spec.slotHit slots (spec.looseAgent slots)
                ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 1 s
              then (1 : ℚ) else 0))) = 3 := by
      intro rest
      have hTerm : ∀ x : Fin N,
          ((if spec.slotHit slots (spec.looseAgent slots)
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 0 s then (1 : ℚ) else 0) +
            (if spec.slotHit slots (spec.looseAgent slots)
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 1 s then (1 : ℚ) else 0)) =
            (if decide (spec.code0 = x) then (1 : ℚ) else 0) +
            ((if decide (spec.code0 = x) then (1 : ℚ) else 0) +
              (if decide (spec.code1 = x) then (1 : ℚ) else 0)) := by
        intro x
        unfold slotHit
        rw [hCode0, hCode1, slotSplitEquiv_symm_self]
        exact hit_pair_two_codes spec.code0 spec.code1 x spec.code0_ne_code1
      rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_add_distrib, Finset.sum_add_distrib,
        sum_fin_indicator_eq_one spec.code0, sum_fin_indicator_eq_one spec.code1]
      exact q_one_add_two
    rw [Finset.sum_congr rfl fun rest _ => hInner rest, Finset.sum_const, Finset.card_univ,
      card_rest_slots N slots s, nsmul_eq_mul, mul_comm, Nat.cast_pow]
  rw [Finset.sum_congr rfl fun s _ => hPerSlot s, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_comm ((slots + 1 : Nat) : ℚ) 3]

structure OneSlotMem (length slots : Nat) where
  cycle : Bool
  slot : Fin (slots + 1)
  step : Fin (length + 1)
  hit0 : Bool

def oneSlotLearner (slots : Nat) : Kernel.Agent interface where
  Memory := OneSlotMem length slots
  initial := ⟨false, 0, ⟨0, Nat.succ_pos length⟩, false⟩
  act m p :=
    let chosen : Fin N :=
      if m.cycle && m.slot.val == 0 && !m.hit0 then spec.code1 else spec.code0
    let act := spec.codeAct chosen m.step.val
    if hLt : m.step.val < length then
      (act, { m with step := ⟨m.step.val + 1, by omega⟩ })
    else
      let nextHit0 :=
        if !m.cycle && m.slot.val == 0 then spec.isHit p else m.hit0
      let nextSlot : Fin (slots + 1) :=
        ⟨(m.slot.val + 1) % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩
      let nextCycle := if m.slot.val + 1 = slots + 1 then true else m.cycle
      (act, ⟨nextCycle, nextSlot, ⟨0, Nat.succ_pos length⟩, nextHit0⟩)

theorem oneSlotLearner_memoryWithin (slots bits : Nat)
    (hMem : 4 * (slots + 1) * (length + 1) ≤ 2 ^ bits) :
    MemoryWithin (spec.oneSlotLearner slots) bits := by
  let e1 : OneSlotMem length slots ≃ (Bool × Bool) × (Fin (slots + 1) × Fin (length + 1)) :=
    { toFun := fun m => ((m.cycle, m.hit0), (m.slot, m.step))
      invFun := fun p => ⟨p.1.1, p.2.1, p.2.2, p.1.2⟩
      left_inv := fun m => by cases m; rfl
      right_inv := fun p => by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl }
  have : Fintype (OneSlotMem length slots) := Fintype.ofEquiv _ e1.symm
  have hCard : Fintype.card (OneSlotMem length slots) ≤ 2 ^ bits := by
    rw [Fintype.card_congr e1, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    have hAssoc : 2 * 2 * ((slots + 1) * (length + 1)) = 4 * (slots + 1) * (length + 1) :=
      (Nat.mul_assoc 4 (slots + 1) (length + 1)).symm
    rw [hAssoc]; exact hMem
  exact ⟨(Fintype.equivFin (OneSlotMem length slots)).toEmbedding.trans
    ⟨Fin.castLE hCard, Fin.castLE_injective hCard⟩⟩

theorem oneSlotLearner_ref_loop (slots : Nat) (cycle : Bool) (slot : Fin (slots + 1))
    (hit0 : Bool) :
    ∀ t (hLe : t ≤ length),
      let chosen := if cycle && slot.val == 0 && !hit0 then spec.code1 else spec.code0
      loop spec.refWorld ((spec.oneSlotLearner slots).resume
          ⟨cycle, slot, ⟨0, Nat.succ_pos length⟩, hit0⟩) spec.start t =
        (path spec.refWorld spec.start (spec.codeAct chosen) t,
          ⟨cycle, slot, ⟨t, Nat.lt_succ_of_le hLe⟩, hit0⟩)
  | 0, _ => rfl
  | t + 1, hLe => by
    have hLt : t < length := Nat.lt_of_succ_le hLe
    have ih := oneSlotLearner_ref_loop slots cycle slot hit0 t (Nat.le_of_succ_le hLe)
    change interact spec.refWorld _ (loop spec.refWorld _ spec.start t) = _
    rw [ih]
    simp only [interact, oneSlotLearner, Agent.resume, dite_eq_left hLt]
    rfl

theorem oneSlotLearner_visitEnd (slots : Nat) (cycle : Bool) (slot : Fin (slots + 1))
    (hit0 : Bool) (target : Fin N) :
    let chosen := if cycle && slot.val == 0 && !hit0 then spec.code1 else spec.code0
    visitEnd (spec.oneSlotLearner slots) spec.worldClass
        ⟨cycle, slot, ⟨0, Nat.succ_pos length⟩, hit0⟩ target length =
      ⟨if slot.val + 1 = slots + 1 then true else cycle,
        ⟨(slot.val + 1) % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩,
        ⟨0, Nat.succ_pos length⟩,
        if !cycle && slot.val == 0 then decide (chosen = target) else hit0⟩ := by
  intro chosen
  unfold visitEnd memoryAt perceptAt stateAt
  rw [spec.member_loop_eq_ref_le target _ length le_rfl,
    spec.oneSlotLearner_ref_loop slots cycle slot hit0 length le_rfl]
  have hTime : spec.timeOf (path spec.refWorld spec.start (spec.codeAct chosen) length) = length :=
    spec.path_timeOf _ length
  have hCode : spec.codeOf (path spec.refWorld spec.start (spec.codeAct chosen) length) = chosen :=
    spec.codeAct_hits chosen
  have hIsHit : spec.isHit ((spec.memberWorld target).percept
      (path spec.refWorld spec.start (spec.codeAct chosen) length)) = decide (chosen = target) := by
    dsimp only [memberWorld]
    by_cases hEq : chosen = target
    · rw [ite_eq_left ⟨hTime, hCode.trans hEq⟩, decide_eq_true hEq, spec.isHit_hit]
    · rw [ite_eq_right (fun ⟨_, hC⟩ => hEq (hCode.symm.trans hC)),
        decide_eq_false hEq, spec.isHit_quiet]
  simp only [oneSlotLearner, dite_eq_right (Nat.lt_irrefl length)]
  dsimp only [memberWorld] at hIsHit
  change ({ cycle := _, slot := _, step := _, hit0 := if (!cycle && slot.val == 0) = true then
      spec.isHit (if _ then _ else _) else hit0 } :
      OneSlotMem length slots) = _
  rw [hIsHit]

theorem oneSlotLearner_memoryAt_cycle0 (slots : Nat) (f : Fin (slots + 1) → Fin N) :
    ∀ k (hk : k < slots + 1),
      memoryAt (campaign spec.worldClass length slots f) (spec.oneSlotLearner slots)
          (campaignStart spec.worldClass length slots f)
          (campaignTime length slots 0 ⟨k, hk⟩) =
        ⟨false, ⟨k, hk⟩, ⟨0, Nat.succ_pos length⟩,
          if k = 0 then false else decide (spec.code0 = f 0)⟩
  | 0, hk => by rw [campaignTime_zero_zero length slots hk]; rfl
  | k + 1, hk => by
    have hk' : k < slots + 1 := Nat.lt_of_succ_lt hk
    rw [campaign_memory_next (spec.oneSlotLearner slots) 0 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl,
      oneSlotLearner_memoryAt_cycle0 slots f k hk',
      spec.oneSlotLearner_visitEnd slots false ⟨k, hk'⟩ _ (f ⟨k, hk'⟩)]
    have hNe : k + 1 ≠ slots + 1 := Nat.ne_of_lt hk
    have hMod : (k + 1) % (slots + 1) = k + 1 := Nat.mod_eq_of_lt hk
    cases k with
    | zero =>
      simp only [Nat.zero_add, hNe, ↓reduceIte, Bool.not_false, beq_self_eq_true, Bool.and_self,
        Bool.false_and, Bool.false_eq_true]
      congr 1
      exact Fin.ext hMod
    | succ k' =>
      have hNz : k' + 1 ≠ 0 := Nat.succ_ne_zero k'
      have hBeq : (k' + 1 == 0) = false := beq_false_of_ne hNz
      simp only [hNe, hNz, hBeq, Nat.succ_ne_zero, ↓reduceIte, Bool.not_false, Bool.and_false,
        Bool.false_eq_true]
      congr 1
      exact Fin.ext hMod

theorem oneSlotLearner_memoryAt_cycle1_start (slots : Nat) (f : Fin (slots + 1) → Fin N) :
    memoryAt (campaign spec.worldClass length slots f) (spec.oneSlotLearner slots)
        (campaignStart spec.worldClass length slots f) (campaignTime length slots 1 0) =
      ⟨true, 0, ⟨0, Nat.succ_pos length⟩, decide (spec.code0 = f 0)⟩ := by
  rw [campaignTime_cycle1_zero, memoryAt_add, campaign_state_slot]
  have hRet := congrArg Prod.snd (campaign_return (family := spec.worldClass) (assignment := f)
    (length := length) (spec.oneSlotLearner slots) ⟨slots, Nat.lt_succ_self slots⟩
    (memoryAt (campaign spec.worldClass length slots f) (spec.oneSlotLearner slots)
      (campaignStart spec.worldClass length slots f)
      (campaignTime length slots 0 ⟨slots, Nat.lt_succ_self slots⟩)))
  exact hRet.trans (by
    dsimp only
    rw [spec.oneSlotLearner_memoryAt_cycle0 slots f slots (Nat.lt_succ_self slots),
      spec.oneSlotLearner_visitEnd slots false
        ⟨slots, Nat.lt_succ_self slots⟩ _ (f ⟨slots, _⟩)]
    cases slots with
    | zero =>
      simp only [Nat.zero_add, ↓reduceIte, Bool.not_false, beq_self_eq_true, Bool.and_self,
        Bool.false_and, Bool.false_eq_true]
      rfl
    | succ s' =>
      have hNz : s' + 1 ≠ 0 := Nat.succ_ne_zero s'
      have hBeq : (s' + 1 == 0) = false := beq_false_of_ne hNz
      simp only [hNz, hBeq, ↓reduceIte, Bool.not_false, Bool.and_false, Bool.false_eq_true]
      congr 1
      exact Fin.ext (Nat.mod_self (s' + 2)))

theorem oneSlotLearner_memoryAt_cycle1 (slots : Nat) (f : Fin (slots + 1) → Fin N) :
    ∀ k (hk : k < slots + 1),
      memoryAt (campaign spec.worldClass length slots f) (spec.oneSlotLearner slots)
          (campaignStart spec.worldClass length slots f)
          (campaignTime length slots 1 ⟨k, hk⟩) =
        ⟨true, ⟨k, hk⟩, ⟨0, Nat.succ_pos length⟩, decide (spec.code0 = f 0)⟩
  | 0, _ => spec.oneSlotLearner_memoryAt_cycle1_start slots f
  | k + 1, hk => by
    have hk' : k < slots + 1 := Nat.lt_of_succ_lt hk
    rw [campaign_memory_next (spec.oneSlotLearner slots) 1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl,
      oneSlotLearner_memoryAt_cycle1 slots f k hk',
      spec.oneSlotLearner_visitEnd slots true ⟨k, hk'⟩ _ (f ⟨k, hk'⟩)]
    have hMod : (k + 1) % (slots + 1) = k + 1 := Nat.mod_eq_of_lt hk
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ite_self]
    congr 1
    exact Fin.ext hMod

theorem oneSlotLearner_classStreamSum (slots : Nat) :
    classStreamSum (campaignClass spec.worldClass length slots)
        (SlotCodeSpec.allAssignments N slots)
        spec.pay (spec.oneSlotLearner slots) 0 (2 * (slots + 1) * (length + 1)) =
      (2 * ((slots + 1 : Nat) : ℚ) + 1) * ((N : ℚ) ^ slots) := by
  rw [spec.classStreamSum_all_eq_sum]
  have hCode0 : ∀ f s, spec.slotCode slots (spec.oneSlotLearner slots) f 0 s = spec.code0 := by
    intro f s
    rw [spec.slotCode_eq_ref, spec.oneSlotLearner_memoryAt_cycle0 slots f s.val s.isLt]
    unfold stateAt
    rw [spec.oneSlotLearner_ref_loop slots false s _ length le_rfl]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact spec.codeAct_hits spec.code0
  have hCode1 : ∀ f s, spec.slotCode slots (spec.oneSlotLearner slots) f 1 s =
      if s = 0 then (if decide (spec.code0 = f 0) then spec.code0 else spec.code1)
      else spec.code0 := by
    intro f s
    rw [spec.slotCode_eq_ref, spec.oneSlotLearner_memoryAt_cycle1 slots f s.val s.isLt]
    unfold stateAt
    rw [spec.oneSlotLearner_ref_loop slots true s _ length le_rfl]
    by_cases hs : s = 0
    · subst hs
      simp only [Fin.val_zero, beq_self_eq_true, Bool.and_self, Bool.true_and, ↓reduceIte]
      cases decide (spec.code0 = f 0)
      · exact spec.codeAct_hits spec.code1
      · exact spec.codeAct_hits spec.code0
    · have hNz : s.val ≠ 0 := fun hv => hs (Fin.ext hv)
      have hBeq : (s.val == 0) = false := beq_false_of_ne hNz
      simp only [hs, hBeq, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact spec.codeAct_hits spec.code0
  have hPerSlot : ∀ s : Fin (slots + 1),
      (∑ f : Fin (slots + 1) → Fin N,
        ((if spec.slotHit slots (spec.oneSlotLearner slots) f 0 s then (1 : ℚ) else 0) +
          (if spec.slotHit slots (spec.oneSlotLearner slots) f 1 s then (1 : ℚ) else 0))) =
        (if s = 0 then (3 : ℚ) else 2) * ((N : ℚ) ^ slots) := by
    intro s
    rw [Fintype.sum_equiv (SlotCodeSpec.slotSplitEquiv N slots s) _ (fun p =>
      (if spec.slotHit slots (spec.oneSlotLearner slots)
          ((SlotCodeSpec.slotSplitEquiv N slots s).symm p) 0 s then (1 : ℚ) else 0) +
        (if spec.slotHit slots (spec.oneSlotLearner slots)
          ((SlotCodeSpec.slotSplitEquiv N slots s).symm p) 1 s then (1 : ℚ) else 0))
      (fun f => by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type_right]
    have hInner : ∀ rest : {j : Fin (slots + 1) // j ≠ s} → Fin N,
        (∑ x : Fin N,
          ((if spec.slotHit slots (spec.oneSlotLearner slots)
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 0 s then (1 : ℚ) else 0) +
            (if spec.slotHit slots (spec.oneSlotLearner slots)
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 1 s
                then (1 : ℚ) else 0))) =
          if s = 0 then (3 : ℚ) else 2 := by
      intro rest
      by_cases hs : s = 0
      · subst hs
        have hTerm : ∀ x : Fin N,
            ((if spec.slotHit slots (spec.oneSlotLearner slots)
                ((SlotCodeSpec.slotSplitEquiv N slots 0).symm (x, rest)) 0 0
                  then (1 : ℚ) else 0) +
                (if spec.slotHit slots (spec.oneSlotLearner slots)
                  ((SlotCodeSpec.slotSplitEquiv N slots 0).symm (x, rest)) 1 0
                  then (1 : ℚ) else 0)) =
              (if decide (spec.code0 = x) then (1 : ℚ) else 0) +
              ((if decide (spec.code0 = x) then (1 : ℚ) else 0) +
                (if decide (spec.code1 = x) then (1 : ℚ) else 0)) := by
          intro x
          unfold slotHit
          rw [hCode0, hCode1, ite_eq_left rfl, slotSplitEquiv_symm_self]
          exact hit_pair_two_codes spec.code0 spec.code1 x spec.code0_ne_code1
        rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_add_distrib, Finset.sum_add_distrib,
          sum_fin_indicator_eq_one spec.code0, sum_fin_indicator_eq_one spec.code1, ite_eq_left rfl]
        exact q_one_add_two
      · have hTerm : ∀ x : Fin N,
            ((if spec.slotHit slots (spec.oneSlotLearner slots)
                ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 0 s
                  then (1 : ℚ) else 0) +
                (if spec.slotHit slots (spec.oneSlotLearner slots)
                  ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 1 s
                  then (1 : ℚ) else 0)) =
              (if decide (spec.code0 = x) then (1 : ℚ) else 0) +
                (if decide (spec.code0 = x) then (1 : ℚ) else 0) := by
          intro x
          unfold slotHit
          rw [hCode0, hCode1, ite_eq_right hs, slotSplitEquiv_symm_self]
        rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_add_distrib,
          sum_fin_indicator_eq_one spec.code0, ite_eq_right hs]
        exact q_one_add_one
    rw [Finset.sum_congr rfl fun rest _ => hInner rest, Finset.sum_const, Finset.card_univ,
      card_rest_slots N slots s, nsmul_eq_mul, mul_comm, Nat.cast_pow]
  rw [Finset.sum_congr rfl fun s _ => hPerSlot s, ← Finset.sum_mul]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (slots + 1))),
    ite_eq_left rfl]
  have hRest : (∑ s ∈ Finset.univ.erase (0 : Fin (slots + 1)),
      if s = 0 then (3 : ℚ) else 2) = 2 * (slots : ℚ) := by
    rw [Finset.sum_congr rfl fun s hs => ite_eq_right (Finset.mem_erase.mp hs).1, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  rw [hRest, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_assoc, q_two_add_one, add_comm]

def oneSlotAdv (length slots : Nat) (m : OneSlotMem length slots) : OneSlotMem length slots :=
  if hLt : m.step.val < length then
    { m with step := ⟨m.step.val + 1, by omega⟩ }
  else
    let nextSlot : Fin (slots + 1) :=
      ⟨(m.slot.val + 1) % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩
    let nextCycle := if m.slot.val + 1 = slots + 1 then true else m.cycle
    ⟨nextCycle, nextSlot, ⟨0, Nat.succ_pos length⟩, m.hit0⟩

def OneSlotFrozen (length slots : Nat) (m : OneSlotMem length slots) : Prop :=
  m.cycle = true ∨ 0 < m.slot.val

theorem oneSlotAdv_preserves_frozen (slots : Nat) (m : OneSlotMem length slots)
    (hF : OneSlotFrozen length slots m) :
    OneSlotFrozen length slots (oneSlotAdv length slots m) := by
  unfold oneSlotAdv
  by_cases hLt : m.step.val < length
  · rw [dite_eq_left hLt]; exact hF
  · rw [dite_eq_right hLt]
    unfold OneSlotFrozen
    rcases hF with hCyc | hPos
    · left; rw [hCyc]; exact ite_self true
    · by_cases hWrap : m.slot.val + 1 = slots + 1
      · left; rw [ite_eq_left hWrap]
      · right
        have hLtS : m.slot.val + 1 < slots + 1 := Nat.lt_of_le_of_ne m.slot.isLt hWrap
        change 0 < (m.slot.val + 1) % (slots + 1)
        rw [Nat.mod_eq_of_lt hLtS]
        exact Nat.succ_pos _

theorem oneSlotLearner_act_eq_adv_of_frozen (slots : Nat) (m : OneSlotMem length slots)
    (hF : OneSlotFrozen length slots m) (p : Percept interface) :
    ((spec.oneSlotLearner slots).act m p).2 = oneSlotAdv length slots m := by
  unfold oneSlotLearner oneSlotAdv
  dsimp only
  by_cases hLt : m.step.val < length
  · rw [dite_eq_left hLt, dite_eq_left hLt]
  · rw [dite_eq_right hLt, dite_eq_right hLt]
    have hGuard : (!m.cycle && m.slot.val == 0) = false := by
      rcases hF with hCyc | hPos
      · rw [hCyc, Bool.not_true, Bool.false_and]
      · rw [beq_false_of_ne (Nat.ne_of_gt hPos), Bool.and_false]
    rw [hGuard, ite_eq_right Bool.false_ne_true]

theorem oneSlotLearner_freezes_after_slot0 (slots : Nat) :
    FreezesOnClass (campaignClass spec.worldClass length slots)
      (spec.oneSlotLearner slots) (length + 1) := by
  intro f
  refine ⟨oneSlotAdv length slots, ?_⟩
  have hMemCut : memoryAt (campaign spec.worldClass length slots f) (spec.oneSlotLearner slots)
      (campaignStart spec.worldClass length slots f) (length + 1) =
      visitEnd (spec.oneSlotLearner slots) spec.worldClass
        (spec.oneSlotLearner slots).initial (f 0) length :=
    congrArg Prod.snd (campaign_return (family := spec.worldClass) (assignment := f)
      (length := length) (spec.oneSlotLearner slots) 0 (spec.oneSlotLearner slots).initial)
  have hInitFrozen : OneSlotFrozen length slots
      (memoryAt (campaign spec.worldClass length slots f) (spec.oneSlotLearner slots)
        (campaignStart spec.worldClass length slots f) (length + 1)) := by
    rw [hMemCut]
    change OneSlotFrozen length slots (visitEnd (spec.oneSlotLearner slots) spec.worldClass
      ⟨false, 0, ⟨0, Nat.succ_pos length⟩, false⟩ (f 0) length)
    rw [spec.oneSlotLearner_visitEnd slots false 0 false (f 0)]
    unfold OneSlotFrozen
    cases slots with
    | zero => left; rfl
    | succ s' =>
      right
      change 0 < (0 + 1) % (s' + 2)
      rw [Nat.zero_add, Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos s'))]
      exact Nat.zero_lt_one
  have hAdvFrozen : ∀ later : Nat,
      OneSlotFrozen length slots
        (advanced (oneSlotAdv length slots)
          (memoryAt (campaign spec.worldClass length slots f) (spec.oneSlotLearner slots)
            (campaignStart spec.worldClass length slots f) (length + 1)) later) := by
    intro later
    induction later with
    | zero => exact hInitFrozen
    | succ later ih => exact oneSlotAdv_preserves_frozen slots _ ih
  intro later p
  exact spec.oneSlotLearner_act_eq_adv_of_frozen slots _ (hAdvFrozen later) p

theorem oneSlotLearner_beats_experienceFree_after_slot0 (slots : Nat)
    (rival : Kernel.Agent interface) (hFree : ExperienceFree rival) :
    classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
        spec.pay rival (length + 1) (2 * (slots + 1) * (length + 1)) <
      classStreamSum (campaignClass spec.worldClass length slots) (allAssignments N slots)
        spec.pay (spec.oneSlotLearner slots) (length + 1) (2 * (slots + 1) * (length + 1)) := by
  rw [spec.experienceFree_classStreamSum_from_slot1_eq slots rival hFree,
    spec.classStreamSum_all_from_slot1_eq slots (spec.oneSlotLearner slots),
    spec.oneSlotLearner_classStreamSum slots, ← sub_one_mul, add_sub_cancel_right]
  have hPowPos : (0 : ℚ) < ((N : ℚ) ^ slots) :=
    pow_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.zero_lt_two) spec.nGeTwo)) _
  exact mul_lt_mul_of_pos_right (sub_lt_self _ zero_lt_one) hPowPos

structure TwoSlotMem (length slots : Nat) where
  cycle : Bool
  slot : Fin (slots + 1)
  step : Fin (length + 1)
  hit0 : Bool
  hit1 : Bool

def twoSlotLearner (slots : Nat) : Kernel.Agent interface where
  Memory := TwoSlotMem length slots
  initial := ⟨false, 0, ⟨0, Nat.succ_pos length⟩, false, false⟩
  act m p :=
    let chosen : Fin N :=
      if m.cycle && m.slot.val == 0 && !m.hit0 then spec.code1
      else if m.cycle && m.slot.val == 1 && !m.hit1 then spec.code1
      else spec.code0
    let act := spec.codeAct chosen m.step.val
    if hLt : m.step.val < length then
      (act, { m with step := ⟨m.step.val + 1, by omega⟩ })
    else
      let nextHit0 :=
        if !m.cycle && m.slot.val == 0 then spec.isHit p else m.hit0
      let nextHit1 :=
        if !m.cycle && m.slot.val == 1 then spec.isHit p else m.hit1
      let nextSlot : Fin (slots + 1) :=
        ⟨(m.slot.val + 1) % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩
      let nextCycle := if m.slot.val + 1 = slots + 1 then true else m.cycle
      (act, ⟨nextCycle, nextSlot, ⟨0, Nat.succ_pos length⟩, nextHit0, nextHit1⟩)

theorem twoSlotLearner_memoryWithin (slots bits : Nat)
    (hMem : 8 * (slots + 1) * (length + 1) ≤ 2 ^ bits) :
    MemoryWithin (spec.twoSlotLearner slots) bits := by
  let e1 : TwoSlotMem length slots ≃
      (Bool × Bool × Bool) × (Fin (slots + 1) × Fin (length + 1)) :=
    { toFun := fun m => ((m.cycle, m.hit0, m.hit1), (m.slot, m.step))
      invFun := fun p => ⟨p.1.1, p.2.1, p.2.2, p.1.2.1, p.1.2.2⟩
      left_inv := fun m => by cases m; rfl
      right_inv := fun p => by rcases p with ⟨⟨_, _, _⟩, ⟨_, _⟩⟩; rfl }
  have : Fintype (TwoSlotMem length slots) := Fintype.ofEquiv _ e1.symm
  have hCard : Fintype.card (TwoSlotMem length slots) ≤ 2 ^ bits := by
    rw [Fintype.card_congr e1, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    have hAssoc : 2 * (2 * 2) * ((slots + 1) * (length + 1)) =
        8 * (slots + 1) * (length + 1) :=
      (Nat.mul_assoc 8 (slots + 1) (length + 1)).symm
    rw [hAssoc]; exact hMem
  exact ⟨(Fintype.equivFin (TwoSlotMem length slots)).toEmbedding.trans
    ⟨Fin.castLE hCard, Fin.castLE_injective hCard⟩⟩

theorem twoSlotLearner_ref_loop (slots : Nat) (cycle : Bool) (slot : Fin (slots + 1))
    (hit0 hit1 : Bool) :
    ∀ t (hLe : t ≤ length),
      let chosen :=
        if cycle && slot.val == 0 && !hit0 then spec.code1
        else if cycle && slot.val == 1 && !hit1 then spec.code1
        else spec.code0
      loop spec.refWorld ((spec.twoSlotLearner slots).resume
          ⟨cycle, slot, ⟨0, Nat.succ_pos length⟩, hit0, hit1⟩) spec.start t =
        (path spec.refWorld spec.start (spec.codeAct chosen) t,
          ⟨cycle, slot, ⟨t, Nat.lt_succ_of_le hLe⟩, hit0, hit1⟩)
  | 0, _ => rfl
  | t + 1, hLe => by
    have hLt : t < length := Nat.lt_of_succ_le hLe
    have ih := twoSlotLearner_ref_loop slots cycle slot hit0 hit1 t (Nat.le_of_succ_le hLe)
    change interact spec.refWorld _ (loop spec.refWorld _ spec.start t) = _
    rw [ih]
    simp only [interact, twoSlotLearner, Agent.resume, dite_eq_left hLt]
    rfl

theorem twoSlotLearner_visitEnd (slots : Nat) (cycle : Bool) (slot : Fin (slots + 1))
    (hit0 hit1 : Bool) (target : Fin N) :
    let chosen :=
      if cycle && slot.val == 0 && !hit0 then spec.code1
      else if cycle && slot.val == 1 && !hit1 then spec.code1
      else spec.code0
    visitEnd (spec.twoSlotLearner slots) spec.worldClass
        ⟨cycle, slot, ⟨0, Nat.succ_pos length⟩, hit0, hit1⟩ target length =
      ⟨if slot.val + 1 = slots + 1 then true else cycle,
        ⟨(slot.val + 1) % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩,
        ⟨0, Nat.succ_pos length⟩,
        if !cycle && slot.val == 0 then decide (chosen = target) else hit0,
        if !cycle && slot.val == 1 then decide (chosen = target) else hit1⟩ := by
  intro chosen
  unfold visitEnd memoryAt perceptAt stateAt
  rw [spec.member_loop_eq_ref_le target _ length le_rfl,
    spec.twoSlotLearner_ref_loop slots cycle slot hit0 hit1 length le_rfl]
  have hTime : spec.timeOf (path spec.refWorld spec.start (spec.codeAct chosen) length) = length :=
    spec.path_timeOf _ length
  have hCode : spec.codeOf (path spec.refWorld spec.start (spec.codeAct chosen) length) = chosen :=
    spec.codeAct_hits chosen
  have hIsHit : spec.isHit ((spec.memberWorld target).percept
      (path spec.refWorld spec.start (spec.codeAct chosen) length)) = decide (chosen = target) := by
    dsimp only [memberWorld]
    by_cases hEq : chosen = target
    · rw [ite_eq_left ⟨hTime, hCode.trans hEq⟩, decide_eq_true hEq, spec.isHit_hit]
    · rw [ite_eq_right (fun ⟨_, hC⟩ => hEq (hCode.symm.trans hC)),
        decide_eq_false hEq, spec.isHit_quiet]
  simp only [twoSlotLearner, dite_eq_right (Nat.lt_irrefl length)]
  dsimp only [memberWorld] at hIsHit
  change (⟨_, _, _,
      if (!cycle && slot.val == 0) = true then spec.isHit (if _ then _ else _) else hit0,
      if (!cycle && slot.val == 1) = true then spec.isHit (if _ then _ else _) else hit1⟩ :
      TwoSlotMem length slots) = _
  rw [hIsHit]

theorem twoSlotLearner_memoryAt_cycle0 (slots : Nat) (hSlots : 1 ≤ slots)
    (f : Fin (slots + 1) → Fin N) :
    ∀ k (hk : k < slots + 1),
      memoryAt (campaign spec.worldClass length slots f) (spec.twoSlotLearner slots)
          (campaignStart spec.worldClass length slots f)
          (campaignTime length slots 0 ⟨k, hk⟩) =
        ⟨false, ⟨k, hk⟩, ⟨0, Nat.succ_pos length⟩,
          if k = 0 then false else decide (spec.code0 = f 0),
          if k ≤ 1 then false else decide (spec.code0 = f ⟨1, by omega⟩)⟩
  | 0, hk => by rw [campaignTime_zero_zero length slots hk]; rfl
  | k + 1, hk => by
    have hk' : k < slots + 1 := Nat.lt_of_succ_lt hk
    rw [campaign_memory_next (spec.twoSlotLearner slots) 0 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl,
      twoSlotLearner_memoryAt_cycle0 slots hSlots f k hk',
      spec.twoSlotLearner_visitEnd slots false ⟨k, hk'⟩ _ _ (f ⟨k, hk'⟩)]
    have hNe : k + 1 ≠ slots + 1 := Nat.ne_of_lt hk
    have hMod : (k + 1) % (slots + 1) = k + 1 := Nat.mod_eq_of_lt hk
    cases k with
    | zero =>
      simp only [Nat.zero_add, hNe, ↓reduceIte, Bool.not_false, beq_self_eq_true, Bool.and_self,
        Bool.false_and, Bool.false_eq_true]
      have h01 : ((0 : Nat) == 1) = false := rfl
      simp only [h01, Bool.and_false, Bool.false_eq_true, ↓reduceIte, le_refl]
      congr 1
      exact Fin.ext hMod
    | succ k' =>
      cases k' with
      | zero =>
        have h10 : ((1 : Nat) == 0) = false := rfl
        have h11 : ((1 : Nat) == 1) = true := rfl
        have hNLe : ¬ (2 ≤ 1) := Nat.not_succ_le_self 1
        simp only [Nat.zero_add, hNe, h10, h11, hNLe, Nat.one_ne_zero, ↓reduceIte,
          Bool.not_false, Bool.and_false, Bool.and_true, Bool.false_and, Bool.false_eq_true]
        congr 1
        exact Fin.ext hMod
      | succ k'' =>
        have hNz0 : k'' + 2 ≠ 0 := Nat.succ_ne_zero _
        have hNz1 : k'' + 2 ≠ 1 := fun h => Nat.succ_ne_zero k'' (Nat.succ.inj h)
        have hB0 : (k'' + 2 == 0) = false := beq_false_of_ne hNz0
        have hB1 : (k'' + 2 == 1) = false := beq_false_of_ne hNz1
        have hNLe1 : ¬ (k'' + 2 ≤ 1) := Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.succ_pos k''))
        have hNLe2 : ¬ (k'' + 3 ≤ 1) := Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.succ_pos (k'' + 1)))
        simp only [hNe, hNz0, hB0, hB1, hNLe1, hNLe2, Nat.succ_ne_zero, ↓reduceIte,
          Bool.not_false, Bool.and_false, Bool.false_eq_true]
        congr 1
        exact Fin.ext hMod

theorem twoSlotLearner_memoryAt_cycle1_start (slots : Nat) (hSlots : 1 ≤ slots)
    (f : Fin (slots + 1) → Fin N) :
    memoryAt (campaign spec.worldClass length slots f) (spec.twoSlotLearner slots)
        (campaignStart spec.worldClass length slots f) (campaignTime length slots 1 0) =
      ⟨true, 0, ⟨0, Nat.succ_pos length⟩,
        decide (spec.code0 = f 0), decide (spec.code0 = f ⟨1, by omega⟩)⟩ := by
  rw [campaignTime_cycle1_zero, memoryAt_add, campaign_state_slot]
  have hRet := congrArg Prod.snd (campaign_return (family := spec.worldClass) (assignment := f)
    (length := length) (spec.twoSlotLearner slots) ⟨slots, Nat.lt_succ_self slots⟩
    (memoryAt (campaign spec.worldClass length slots f) (spec.twoSlotLearner slots)
      (campaignStart spec.worldClass length slots f)
      (campaignTime length slots 0 ⟨slots, Nat.lt_succ_self slots⟩)))
  exact hRet.trans (by
    dsimp only
    rw [spec.twoSlotLearner_memoryAt_cycle0 slots hSlots f slots (Nat.lt_succ_self slots),
      spec.twoSlotLearner_visitEnd slots false
        ⟨slots, Nat.lt_succ_self slots⟩ _ _ (f ⟨slots, _⟩)]
    by_cases h1 : slots = 1
    · subst h1
      have h10 : ((1 : Nat) == 0) = false := rfl
      have h11 : ((1 : Nat) == 1) = true := rfl
      simp only [h10, h11, Nat.one_ne_zero, le_refl, ↓reduceIte, Bool.not_false, Bool.and_false,
        Bool.and_true, Bool.false_and, Bool.false_eq_true]
      rfl
    · have hNz0 : slots ≠ 0 := Nat.ne_of_gt hSlots
      have hB0 : (slots == 0) = false := beq_false_of_ne hNz0
      have hB1 : (slots == 1) = false := beq_false_of_ne h1
      have hNLe : ¬ (slots ≤ 1) := fun h => h1 (Nat.le_antisymm h hSlots)
      simp only [hNz0, hB0, hB1, hNLe, ↓reduceIte, Bool.not_false, Bool.and_false,
        Bool.false_eq_true]
      congr 1
      exact Fin.ext (Nat.mod_self (slots + 1)))

theorem twoSlotLearner_memoryAt_cycle1 (slots : Nat) (hSlots : 1 ≤ slots)
    (f : Fin (slots + 1) → Fin N) :
    ∀ k (hk : k < slots + 1),
      memoryAt (campaign spec.worldClass length slots f) (spec.twoSlotLearner slots)
          (campaignStart spec.worldClass length slots f)
          (campaignTime length slots 1 ⟨k, hk⟩) =
        ⟨true, ⟨k, hk⟩, ⟨0, Nat.succ_pos length⟩,
          decide (spec.code0 = f 0), decide (spec.code0 = f ⟨1, by omega⟩)⟩
  | 0, _ => spec.twoSlotLearner_memoryAt_cycle1_start slots hSlots f
  | k + 1, hk => by
    have hk' : k < slots + 1 := Nat.lt_of_succ_lt hk
    rw [campaign_memory_next (spec.twoSlotLearner slots) 1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl,
      twoSlotLearner_memoryAt_cycle1 slots hSlots f k hk',
      spec.twoSlotLearner_visitEnd slots true ⟨k, hk'⟩ _ _ (f ⟨k, hk'⟩)]
    have hMod : (k + 1) % (slots + 1) = k + 1 := Nat.mod_eq_of_lt hk
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ite_self]
    congr 1
    exact Fin.ext hMod

theorem twoSlotLearner_classStreamSum (slots : Nat) (hSlots : 1 ≤ slots) :
    classStreamSum (campaignClass spec.worldClass length slots)
        (SlotCodeSpec.allAssignments N slots)
        spec.pay (spec.twoSlotLearner slots) 0 (2 * (slots + 1) * (length + 1)) =
      (2 * ((slots + 1 : Nat) : ℚ) + 2) * ((N : ℚ) ^ slots) := by
  let s1 : Fin (slots + 1) := ⟨1, Nat.lt_succ_of_le hSlots⟩
  have hS1Ne0 : s1 ≠ 0 := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  rw [spec.classStreamSum_all_eq_sum]
  have hCode0 : ∀ f s, spec.slotCode slots (spec.twoSlotLearner slots) f 0 s = spec.code0 := by
    intro f s
    rw [spec.slotCode_eq_ref, spec.twoSlotLearner_memoryAt_cycle0 slots hSlots f s.val s.isLt]
    unfold stateAt
    rw [spec.twoSlotLearner_ref_loop slots false s _ _ length le_rfl]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact spec.codeAct_hits spec.code0
  have hCode1 : ∀ f s, spec.slotCode slots (spec.twoSlotLearner slots) f 1 s =
      if s = 0 then (if decide (spec.code0 = f 0) then spec.code0 else spec.code1)
      else if s = s1 then (if decide (spec.code0 = f s1) then spec.code0 else spec.code1)
      else spec.code0 := by
    intro f s
    rw [spec.slotCode_eq_ref, spec.twoSlotLearner_memoryAt_cycle1 slots hSlots f s.val s.isLt]
    unfold stateAt
    rw [spec.twoSlotLearner_ref_loop slots true s _ _ length le_rfl]
    by_cases hs0 : s = 0
    · subst hs0
      have h01 : ((0 : Nat) == 1) = false := rfl
      simp only [Fin.val_zero, beq_self_eq_true, h01, Bool.and_self, Bool.true_and,
        Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases decide (spec.code0 = f 0)
      · exact spec.codeAct_hits spec.code1
      · exact spec.codeAct_hits spec.code0
    · by_cases hs1 : s = s1
      · subst hs1
        have h10 : ((1 : Nat) == 0) = false := rfl
        have h11 : ((1 : Nat) == 1) = true := rfl
        simp only [s1, hs0, h10, h11, Bool.true_and, Bool.and_false, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        cases decide (spec.code0 = f s1)
        · exact spec.codeAct_hits spec.code1
        · exact spec.codeAct_hits spec.code0
      · have hNz0 : s.val ≠ 0 := fun hv => hs0 (Fin.ext hv)
        have hNz1 : s.val ≠ 1 := fun hv => hs1 (Fin.ext hv)
        have hB0 : (s.val == 0) = false := beq_false_of_ne hNz0
        have hB1 : (s.val == 1) = false := beq_false_of_ne hNz1
        simp only [hs0, hs1, hB0, hB1, Bool.and_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
        exact spec.codeAct_hits spec.code0
  have hPerSlot : ∀ s : Fin (slots + 1),
      (∑ f : Fin (slots + 1) → Fin N,
        ((if spec.slotHit slots (spec.twoSlotLearner slots) f 0 s then (1 : ℚ) else 0) +
          (if spec.slotHit slots (spec.twoSlotLearner slots) f 1 s then (1 : ℚ) else 0))) =
        (if s = 0 ∨ s = s1 then (3 : ℚ) else 2) * ((N : ℚ) ^ slots) := by
    intro s
    rw [Fintype.sum_equiv (SlotCodeSpec.slotSplitEquiv N slots s) _ (fun p =>
      (if spec.slotHit slots (spec.twoSlotLearner slots)
          ((SlotCodeSpec.slotSplitEquiv N slots s).symm p) 0 s then (1 : ℚ) else 0) +
        (if spec.slotHit slots (spec.twoSlotLearner slots)
          ((SlotCodeSpec.slotSplitEquiv N slots s).symm p) 1 s then (1 : ℚ) else 0))
      (fun f => by rw [Equiv.symm_apply_apply]), Fintype.sum_prod_type_right]
    have hInner : ∀ rest : {j : Fin (slots + 1) // j ≠ s} → Fin N,
        (∑ x : Fin N,
          ((if spec.slotHit slots (spec.twoSlotLearner slots)
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 0 s then (1 : ℚ) else 0) +
            (if spec.slotHit slots (spec.twoSlotLearner slots)
              ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 1 s
                then (1 : ℚ) else 0))) =
          if s = 0 ∨ s = s1 then (3 : ℚ) else 2 := by
      intro rest
      by_cases hHitSlot : s = 0 ∨ s = s1
      · rw [ite_eq_left hHitSlot]
        have hTerm : ∀ x : Fin N,
            ((if spec.slotHit slots (spec.twoSlotLearner slots)
                ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 0 s
                  then (1 : ℚ) else 0) +
                (if spec.slotHit slots (spec.twoSlotLearner slots)
                  ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 1 s
                  then (1 : ℚ) else 0)) =
              (if decide (spec.code0 = x) then (1 : ℚ) else 0) +
              ((if decide (spec.code0 = x) then (1 : ℚ) else 0) +
                (if decide (spec.code1 = x) then (1 : ℚ) else 0)) := by
          intro x
          unfold slotHit
          rw [hCode0, hCode1]
          rcases hHitSlot with rfl | rfl
          · rw [ite_eq_left rfl, slotSplitEquiv_symm_self]
            exact hit_pair_two_codes spec.code0 spec.code1 x spec.code0_ne_code1
          · rw [ite_eq_right hS1Ne0, ite_eq_left rfl, slotSplitEquiv_symm_self]
            exact hit_pair_two_codes spec.code0 spec.code1 x spec.code0_ne_code1
        rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_add_distrib, Finset.sum_add_distrib,
          sum_fin_indicator_eq_one spec.code0, sum_fin_indicator_eq_one spec.code1]
        exact q_one_add_two
      · rw [ite_eq_right hHitSlot]
        have hs0 : s ≠ 0 := fun h => hHitSlot (Or.inl h)
        have hs1 : s ≠ s1 := fun h => hHitSlot (Or.inr h)
        have hTerm : ∀ x : Fin N,
            ((if spec.slotHit slots (spec.twoSlotLearner slots)
                ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 0 s
                  then (1 : ℚ) else 0) +
                (if spec.slotHit slots (spec.twoSlotLearner slots)
                  ((SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest)) 1 s
                  then (1 : ℚ) else 0)) =
              (if decide (spec.code0 = x) then (1 : ℚ) else 0) +
                (if decide (spec.code0 = x) then (1 : ℚ) else 0) := by
          intro x
          unfold slotHit
          rw [hCode0, hCode1, ite_eq_right hs0, ite_eq_right hs1, slotSplitEquiv_symm_self]
        rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_add_distrib,
          sum_fin_indicator_eq_one spec.code0]
        exact q_one_add_one
    rw [Finset.sum_congr rfl fun rest _ => hInner rest, Finset.sum_const, Finset.card_univ,
      card_rest_slots N slots s, nsmul_eq_mul, mul_comm, Nat.cast_pow]
  rw [Finset.sum_congr rfl fun s _ => hPerSlot s, ← Finset.sum_mul]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (slots + 1))),
    ite_eq_left (Or.inl rfl)]
  have hS1Mem : s1 ∈ (Finset.univ : Finset (Fin (slots + 1))).erase 0 :=
    Finset.mem_erase.mpr ⟨hS1Ne0, Finset.mem_univ s1⟩
  rw [← Finset.add_sum_erase _ _ hS1Mem, ite_eq_left (Or.inr rfl)]
  have hRest : (∑ s ∈ ((Finset.univ : Finset (Fin (slots + 1))).erase 0).erase s1,
      if s = 0 ∨ s = s1 then (3 : ℚ) else 2) = 2 * ((slots - 1 : Nat) : ℚ) := by
    have hEach : ∀ s ∈ ((Finset.univ : Finset (Fin (slots + 1))).erase 0).erase s1,
        (if s = 0 ∨ s = s1 then (3 : ℚ) else 2) = 2 := by
      intro s hs
      have h1 := Finset.mem_erase.mp hs
      have h2 := Finset.mem_erase.mp h1.2
      exact ite_eq_right (fun h => h.elim h2.1 h1.1)
    rw [Finset.sum_congr rfl hEach, Finset.sum_const,
      Finset.card_erase_of_mem hS1Mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  rw [hRest, Nat.cast_sub hSlots, Nat.cast_add, Nat.cast_one, mul_sub, mul_one, mul_add, mul_one,
    ← add_assoc, ← add_sub_assoc, add_comm (3 + 3 : ℚ), add_sub_assoc, q_six_sub_two, add_assoc,
    q_two_add_two]

theorem twoSlotLearner_classStreamSum_from_slot1 (slots : Nat) (hSlots : 1 ≤ slots) :
    classStreamSum (campaignClass spec.worldClass length slots)
        (SlotCodeSpec.allAssignments N slots)
        spec.pay (spec.twoSlotLearner slots) (length + 1) (2 * (slots + 1) * (length + 1)) =
      (2 * ((slots + 1 : Nat) : ℚ) + 1) * ((N : ℚ) ^ slots) := by
  rw [spec.classStreamSum_all_from_slot1_eq slots (spec.twoSlotLearner slots),
    spec.twoSlotLearner_classStreamSum slots hSlots, ← sub_one_mul, add_sub_assoc, q_two_sub_one]

end AcornVerif.V2.AgentV2CapacityMemory.SlotCodeSpec
