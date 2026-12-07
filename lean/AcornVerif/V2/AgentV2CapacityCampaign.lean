module

public import AcornVerif.V2.AgentV2CapacityCampaignBound

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityMemory

open Acorn Acorn.Features Acorn.Wire Acorn.V2.Agent AcornVerif.Kernel

namespace SlotCodeSpec

variable {interface : Interface} {length N : Nat} (spec : SlotCodeSpec interface length N)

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
    have hAssoc : 2 * ((slots + 1) * (length + 1)) = 2 * (slots + 1) * (length + 1) := by ring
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
  | 0, _ => by
    simp [campaignTime, memoryAt, loop, looseAgent]
  | k + 1, hk => by
    have hk' : k < slots + 1 := Nat.lt_of_succ_lt hk
    rw [campaign_memory_next (spec.looseAgent slots) 0 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl,
      looseAgent_memoryAt_cycle0 slots f k hk',
      spec.looseAgent_visitEnd slots false ⟨k, hk'⟩ _ (f ⟨k, hk'⟩)]
    have hNe : k + 1 ≠ slots + 1 := by omega
    have hMod : (k + 1) % (slots + 1) = k + 1 := Nat.mod_eq_of_lt hk
    simp only [Bool.not_false, ↓reduceIte, hNe]
    congr 1
    · exact Fin.ext hMod
    · funext j
      by_cases hEq : j = ⟨k, hk'⟩
      · subst hEq; simp [Function.update]
      · have hVNe : j.val ≠ k := fun hv => hEq (Fin.ext hv)
        simp only [Function.update, dite_eq_right hEq]
        by_cases hLt : j.val < k
        · have hLt1 : j.val < k + 1 := Nat.lt_succ_of_lt hLt
          simp [hLt, hLt1]
        · have hNLt1 : ¬ j.val < k + 1 := by omega
          simp [hLt, hNLt1]

theorem looseAgent_memoryAt_cycle1_start (slots : Nat) (f : Fin (slots + 1) → Fin N) :
    memoryAt (campaign spec.worldClass length slots f) (spec.looseAgent slots)
        (campaignStart spec.worldClass length slots f) (campaignTime length slots 1 0) =
      ⟨true, 0, ⟨0, Nat.succ_pos length⟩, fun j => decide (spec.code0 = f j)⟩ := by
  have hTime : campaignTime length slots 1 0 =
      campaignTime length slots 0 ⟨slots, Nat.lt_succ_self slots⟩ + (length + 1) := by
    unfold campaignTime; simp [Nat.add_mul]
  rw [hTime, memoryAt_add, campaign_state_slot]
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
      · subst hEq; simp [Function.update]
      · have hLt : j.val < slots := by
          have := j.isLt
          have : j.val ≠ slots := fun hv => hEq (Fin.ext hv)
          omega
        simp [Function.update, hEq, hLt])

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
  have hCardRest : ∀ s : Fin (slots + 1),
      Fintype.card ({j : Fin (slots + 1) // j ≠ s} → Fin N) = N ^ slots := fun s => by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
    have hOne : Fintype.card {j : Fin (slots + 1) // j = s} = 1 := Fintype.card_unique
    rw [hOne]; simp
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
      (fun f => by simp), Fintype.sum_prod_type_right]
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
        rw [hCode0, hCode1]
        have hS : (SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest) s = x := by
          simp [slotSplitEquiv]
        rw [hS]
        by_cases h0 : spec.code0 = x
        · subst h0; simp [spec.code0_ne_code1.symm]
        · by_cases h1 : spec.code1 = x
          · subst h1; simp [h0]
          · simp [h0, h1]
      rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_add_distrib, Finset.sum_add_distrib,
        sum_fin_indicator_eq_one spec.code0, sum_fin_indicator_eq_one spec.code1]
      norm_num
    rw [Finset.sum_congr rfl fun rest _ => hInner rest, Finset.sum_const, Finset.card_univ,
      hCardRest s, nsmul_eq_mul, mul_comm]
    norm_cast
  rw [Finset.sum_congr rfl fun s _ => hPerSlot s, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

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
    have hAssoc : 2 * 2 * ((slots + 1) * (length + 1)) = 4 * (slots + 1) * (length + 1) := by ring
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
  | 0, _ => by simp [campaignTime, memoryAt, loop, oneSlotLearner]
  | k + 1, hk => by
    have hk' : k < slots + 1 := Nat.lt_of_succ_lt hk
    rw [campaign_memory_next (spec.oneSlotLearner slots) 0 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl,
      oneSlotLearner_memoryAt_cycle0 slots f k hk',
      spec.oneSlotLearner_visitEnd slots false ⟨k, hk'⟩ _ (f ⟨k, hk'⟩)]
    have hNe : k + 1 ≠ slots + 1 := by omega
    have hMod : (k + 1) % (slots + 1) = k + 1 := Nat.mod_eq_of_lt hk
    cases k with
    | zero =>
      simp only [Nat.zero_add, hNe, ↓reduceIte, Bool.not_false, beq_self_eq_true, Bool.and_self,
        Bool.false_and, Bool.false_eq_true]
      congr 1
      · exact Fin.ext hMod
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
  have hTime : campaignTime length slots 1 0 =
      campaignTime length slots 0 ⟨slots, Nat.lt_succ_self slots⟩ + (length + 1) := by
    unfold campaignTime; simp [Nat.add_mul]
  rw [hTime, memoryAt_add, campaign_state_slot]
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
  have hCardRest : ∀ s : Fin (slots + 1),
      Fintype.card ({j : Fin (slots + 1) // j ≠ s} → Fin N) = N ^ slots := fun s => by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
    have hOne : Fintype.card {j : Fin (slots + 1) // j = s} = 1 := Fintype.card_unique
    rw [hOne]; simp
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
      cases decide (spec.code0 = f 0) <;> simp [spec.codeAct_hits]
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
      (fun f => by simp), Fintype.sum_prod_type_right]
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
          rw [hCode0, hCode1]
          have hS : (SlotCodeSpec.slotSplitEquiv N slots 0).symm (x, rest) 0 = x := by
            simp [slotSplitEquiv]
          rw [ite_eq_left rfl, hS]
          by_cases h0 : spec.code0 = x
          · subst h0; simp [spec.code0_ne_code1.symm]
          · by_cases h1 : spec.code1 = x
            · subst h1; simp [h0]
            · simp [h0, h1]
        rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_add_distrib, Finset.sum_add_distrib,
          sum_fin_indicator_eq_one spec.code0, sum_fin_indicator_eq_one spec.code1]
        simp; norm_num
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
          rw [hCode0, hCode1, ite_eq_right hs]
          have hS : (SlotCodeSpec.slotSplitEquiv N slots s).symm (x, rest) s = x := by
            simp [slotSplitEquiv]
          rw [hS]
        rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_add_distrib,
          sum_fin_indicator_eq_one spec.code0, ite_eq_right hs]
        norm_num
    rw [Finset.sum_congr rfl fun rest _ => hInner rest, Finset.sum_const, Finset.card_univ,
      hCardRest s, nsmul_eq_mul, mul_comm]
    norm_cast
  rw [Finset.sum_congr rfl fun s _ => hPerSlot s, ← Finset.sum_mul]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (slots + 1))),
    ite_eq_left rfl]
  have hRest : (∑ s ∈ Finset.univ.erase (0 : Fin (slots + 1)),
      if s = 0 then (3 : ℚ) else 2) = 2 * (slots : ℚ) := by
    rw [Finset.sum_congr rfl fun s hs => ite_eq_right (Finset.mem_erase.mp hs).1, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  rw [hRest, Nat.cast_add, Nat.cast_one]; ring


end SlotCodeSpec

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

inductive TenDoorCapacityCode where
  | v2 (seed : UInt64)
  | tenDoorLoose (slots : Nat)
  | tenDoorOneSlot (slots : Nat)
  | codeDoorLoose (width : Nat) (hPos : 1 ≤ width) (slots : Nat)
  | codeDoorOneSlot (width : Nat) (hPos : 1 ≤ width) (slots : Nat)

def tenDoorCapacityArch : ParameterizedClass tenDoorKernelInterface where
  Code := TenDoorCapacityCode
  decode := fun
    | .v2 seed => v2TenDoorKernelAgent seed
    | .tenDoorLoose slots => tenDoorSlotSpec.looseAgent slots
    | .tenDoorOneSlot slots => tenDoorSlotSpec.oneSlotLearner slots
    | .codeDoorLoose width hPos slots => (codeDoorSlotSpec width hPos).looseAgent slots
    | .codeDoorOneSlot width hPos slots => (codeDoorSlotSpec width hPos).oneSlotLearner slots
  codeBits := fun
    | .v2 _ => 1
    | _ => 0
  stepWork := fun
    | .v2 _ => v2StepWorkBound tenDoorWireInterface
    | _ => 0

theorem v2TenDoorKernelAgent_withinBudget (seed : UInt64) :
    WithinResourceBudget tenDoorCapacityArch (v2ResourceBudget tenDoorWireInterface)
      (v2TenDoorKernelAgent seed) :=
  ⟨v2TenDoorKernelAgent_memoryWithin seed, .v2 seed, rfl, le_rfl, le_rfl⟩

noncomputable def SlotCodeSpec.stationaryBigCampaign
    {interface : Interface} {length N : Nat} (spec : SlotCodeSpec interface length N)
    (arch : ParameterizedClass interface)
    (budget : ResourceBudget) (denom margin : Nat)
    (hDen : 2 ≤ denom) (hWide : denom ≤ N)
    (hMem : 4 * (budget.mutableBits + margin + 1) * (length + 1) ≤ 2 ^ budget.mutableBits)
    (hLooseArch : ∃ c : arch.Code,
      arch.decode c = spec.looseAgent (budget.mutableBits + margin) ∧
        arch.codeBits c ≤ budget.staticBits ∧ arch.stepWork c ≤ budget.workPerStep)
    (hOneArch : ∃ c : arch.Code,
      arch.decode c = spec.oneSlotLearner (budget.mutableBits + margin) ∧
        arch.codeBits c ≤ budget.staticBits ∧ arch.stepWork c ≤ budget.workPerStep) :
    StationaryBigCampaign interface arch budget
      ⟨budget.mutableBits + (budget.mutableBits + margin + 1),
        budget.staticBits, budget.workPerStep⟩
      denom length (budget.mutableBits + margin) margin length
      (2 * (budget.mutableBits + margin + 1) * (length + 1)) where
  family := spec.worldClass
  goals := spec.goals
  cover := 1
  pay := spec.pay
  assignments := SlotCodeSpec.allAssignments N (budget.mutableBits + margin)
  assignmentsDistinct := SlotCodeSpec.allAssignments_nodup N (budget.mutableBits + margin)
  concealed := spec.smallShareConcealed denom hDen hWide
  beyond := spec.feasibleBeyondCapacity budget.mutableBits margin
  gap :=
    { looser := ⟨Nat.le_add_right _ _, le_rfl, le_rfl⟩
      monotone := fun _ _ _ hOrd hFit => hFit.mono hOrd
      strictlyBetter := by
        obtain ⟨cL, hDecL, hCodeL, hWorkL⟩ := hLooseArch
        have hClock : 2 * (budget.mutableBits + margin + 1) * (length + 1) ≤
            2 ^ budget.mutableBits :=
          le_trans (by nlinarith) hMem
        refine ⟨spec.looseAgent (budget.mutableBits + margin),
          ⟨spec.looseAgent_memoryWithin (budget.mutableBits + margin) budget.mutableBits hClock,
            cL, hDecL, hCodeL, hWorkL⟩, ?_⟩
        intro B hBFit
        rw [spec.looseAgent_classStreamSum]
        exact spec.memoryWithin_classStreamSum_lt (budget.mutableBits + margin)
          budget.mutableBits (by omega) B hBFit.memoryWithin }
  neverFinished :=
    { beforeHorizon := by
        have h1 : 1 * (length + 1) ≤
            2 * (budget.mutableBits + margin + 1) * (length + 1) :=
          Nat.mul_le_mul_right (length + 1) (by omega)
        omega
      continuing := by
        obtain ⟨c1, hDec1, hCode1, hWork1⟩ := hOneArch
        refine ⟨spec.oneSlotLearner (budget.mutableBits + margin),
          ⟨spec.oneSlotLearner_memoryWithin (budget.mutableBits + margin) budget.mutableBits hMem,
            c1, hDec1, hCode1, hWork1⟩, ?_⟩
        intro rival _ hFroz
        rw [spec.classStreamSum_all_from_cutoff_eq _ rival length le_rfl,
          spec.classStreamSum_all_from_cutoff_eq _ (spec.oneSlotLearner _) length le_rfl,
          spec.freezes_classStreamSum_eq _ rival hFroz,
          spec.oneSlotLearner_classStreamSum]
        have hPowPos : (0 : ℚ) < ((N : ℚ) ^ (budget.mutableBits + margin)) :=
          pow_pos (by exact_mod_cast (by have := spec.nGeTwo; omega : 0 < N)) _
        nlinarith }


theorem quad_le_two_pow : ∀ b : Nat, 10 ≤ b → 4 * (b + 2) * (b + 5) ≤ 2 ^ b := by
  intro b hb
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h10 : b + 1 = 10
    · rw [h10]; decide
    · have hb10 : 10 ≤ b := by omega
      have hPrev := ih hb10
      have hStep : 4 * (b + 3) * (b + 6) ≤ 2 * (4 * (b + 2) * (b + 5)) := by nlinarith
      calc 4 * (b + 1 + 2) * (b + 1 + 5)
          = 4 * (b + 3) * (b + 6) := by ring
        _ ≤ 2 * (4 * (b + 2) * (b + 5)) := hStep
        _ ≤ 2 * 2 ^ b := Nat.mul_le_mul_left 2 hPrev
        _ = 2 ^ (b + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem tenDoor_clock_le_two_pow (b : Nat) (hb : 10 ≤ b) :
    4 * (b + 1 + 1) * (1 + 1) ≤ 2 ^ b := by
  have hQ := quad_le_two_pow b hb
  have hLe : 4 * (b + 1 + 1) * (1 + 1) ≤ 4 * (b + 2) * (b + 5) := by nlinarith
  exact le_trans hLe hQ

noncomputable def tenDoor_stationaryBigCampaign :
    StationaryBigCampaign tenDoorKernelInterface tenDoorCapacityArch
      (v2ResourceBudget tenDoorWireInterface)
      ⟨(v2ResourceBudget tenDoorWireInterface).mutableBits +
          ((v2ResourceBudget tenDoorWireInterface).mutableBits + 1 + 1),
        (v2ResourceBudget tenDoorWireInterface).staticBits,
        (v2ResourceBudget tenDoorWireInterface).workPerStep⟩
      defaultShareDenom 1 ((v2ResourceBudget tenDoorWireInterface).mutableBits + 1) 1 1
      (2 * ((v2ResourceBudget tenDoorWireInterface).mutableBits + 1 + 1) * (1 + 1)) :=
  tenDoorSlotSpec.stationaryBigCampaign tenDoorCapacityArch
    (v2ResourceBudget tenDoorWireInterface) defaultShareDenom 1 (by decide) (by decide)
    (tenDoor_clock_le_two_pow (v2ResourceBudget tenDoorWireInterface).mutableBits
      tenDoorCfg_stateBits_ge_ten)
    ⟨.tenDoorLoose ((v2ResourceBudget tenDoorWireInterface).mutableBits + 1),
      rfl, Nat.zero_le _, Nat.zero_le _⟩
    ⟨.tenDoorOneSlot ((v2ResourceBudget tenDoorWireInterface).mutableBits + 1),
      rfl, Nat.zero_le _, Nat.zero_le _⟩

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
        (tenDoor_clock_le_two_pow (v2StateBits tenDoorCfg) tenDoorCfg_stateBits_ge_ten)
    have hLt := hAll (tenDoorSlotSpec.looseAgent (v2StateBits tenDoorCfg + 1))
      (tenDoorSlotSpec.looseAgent_memoryWithin (v2StateBits tenDoorCfg + 1)
        (v2StateBits tenDoorCfg) hClock)
    dsimp only [tenDoorKernelClass] at hLt
    rw [tenDoorSlotSpec.looseAgent_classStreamSum] at hLt
    exact lt_irrefl _ hLt

noncomputable def codeDoors_bigScalingFamily :
    BigScalingFamily tenDoorKernelInterface tenDoorCapacityArch ⟨10, 0, 0⟩
      defaultShareDenom 1 where
  positive := by decide
  looseBudget b := ⟨b.mutableBits + (b.mutableBits + 1 + 1), b.staticBits, b.workPerStep⟩
  length b := b.mutableBits + 4
  slots b := b.mutableBits + 1
  cutoff b := b.mutableBits + 4
  horizon b := 2 * (b.mutableBits + 1 + 1) * (b.mutableBits + 4 + 1)
  campaignAt b hB :=
    (codeDoorSlotSpec (b.mutableBits + 4) (by omega)).stationaryBigCampaign
      tenDoorCapacityArch b defaultShareDenom 1 (by decide)
      (by
        have h16 : 2 ^ 4 ≤ 2 ^ (b.mutableBits + 4) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        change 10 ≤ 2 ^ (b.mutableBits + 4)
        omega)
      (quad_le_two_pow b.mutableBits hB.1)
      ⟨.codeDoorLoose (b.mutableBits + 4) (by omega) (b.mutableBits + 1),
        rfl, Nat.zero_le _, Nat.zero_le _⟩
      ⟨.codeDoorOneSlot (b.mutableBits + 4) (by omega) (b.mutableBits + 1),
        rfl, Nat.zero_le _, Nat.zero_le _⟩
  vanishing q :=
    ⟨q, fun b _ hGe => by
      change 0 < (Finset.univ : Finset (Fin (2 ^ (b.mutableBits + 4)))).card ∧
        q * 1 ≤ (Finset.univ : Finset (Fin (2 ^ (b.mutableBits + 4)))).card
      rw [Finset.card_univ, Fintype.card_fin, Nat.mul_one]
      refine ⟨Nat.pow_pos (by decide), ?_⟩
      have h1 : b.mutableBits < 2 ^ b.mutableBits := Nat.lt_two_pow_self
      have h2 : 2 ^ b.mutableBits ≤ 2 ^ (b.mutableBits + 4) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega⟩

theorem v2ResourceBudget_admitted_scaling :
    (⟨10, 0, 0⟩ : ResourceBudget).le (v2ResourceBudget tenDoorWireInterface) :=
  ⟨tenDoorCfg_stateBits_ge_ten, Nat.zero_le _, Nat.zero_le _⟩

end AcornVerif.V2.AgentV2CapacityMemory
