module

public import AcornPrimitives.Or2Codec

public section

namespace Acorn.Or2

open Acorn.R2A2Cap

theorem or2ArrayAll_replicate {α : Type} {P : α → Prop} (n : Nat) {v : α} (hv : P v) :
    Or2ArrayAll P (Array.replicate n v) := by
  intro i hi
  rw [Array.getElem_replicate]
  exact hv

theorem or2ArrayAll_empty {α : Type} {P : α → Prop} {arr : Array α} (h : arr.size = 0 := by rfl) :
    Or2ArrayAll P arr := by
  intro i hi
  omega

theorem or2ArrayAll_emptyLit {α : Type} {P : α → Prop} :
    Or2ArrayAll P (#[] : Array α) :=
  or2ArrayAll_empty rfl

theorem or2ArrayAll_push {α : Type} {P : α → Prop} {arr : Array α} (h : Or2ArrayAll P arr)
    {v : α} (hv : P v) : Or2ArrayAll P (arr.push v) := by
  intro i hi
  rw [Array.size_push] at hi
  by_cases hlt : i < arr.size
  · rw [Array.getElem_push_lt hlt]; exact h i hlt
  · have hEq : i = arr.size := by omega
    subst hEq
    rw [Array.getElem_push_eq]
    exact hv

theorem or2ArrayAll_mono {α : Type} {P Q : α → Prop} {arr : Array α}
    (h : Or2ArrayAll P arr) (hImp : ∀ x, P x → Q x) : Or2ArrayAll Q arr :=
  fun i hi => hImp _ (h i hi)

theorem or2ArrayAll_setB32 {P : Binary32 → Prop} {arr : Array Binary32} (h : Or2ArrayAll P arr)
    (idx : Nat) {v : Binary32} (hv : P v) : Or2ArrayAll P (setB32 arr idx v) := by
  unfold setB32
  split
  · rename_i hIdx
    intro i hi
    rw [Array.size_set] at hi
    by_cases hEq : i = idx
    · subst hEq; rw [Array.getElem_set_self]; exact hv
    · rw [Array.getElem_set_ne hIdx hi (Ne.symm hEq)]; exact h i hi
  · exact h

theorem or2ArrayAll_setU16 {P : UInt16 → Prop} {arr : Array UInt16} (h : Or2ArrayAll P arr)
    (idx : Nat) {v : UInt16} (hv : P v) : Or2ArrayAll P (setU16 arr idx v) := by
  unfold setU16
  split
  · rename_i hIdx
    intro i hi
    rw [Array.size_set] at hi
    by_cases hEq : i = idx
    · subst hEq; rw [Array.getElem_set_self]; exact hv
    · rw [Array.getElem_set_ne hIdx hi (Ne.symm hEq)]; exact h i hi
  · exact h

theorem or2ArrayAll_setChan {P : Or2ChanInfo → Prop} {arr : Array Or2ChanInfo}
    (h : Or2ArrayAll P arr) (idx : Nat) {v : Or2ChanInfo} (hv : P v) :
    Or2ArrayAll P (setChan arr idx v) := by
  unfold setChan
  split
  · rename_i hIdx
    intro i hi
    rw [Array.size_set] at hi
    by_cases hEq : i = idx
    · subst hEq; rw [Array.getElem_set_self]; exact hv
    · rw [Array.getElem_set_ne hIdx hi (Ne.symm hEq)]; exact h i hi
  · exact h

theorem or2ArrayAll_setPair {P : Or2PairSlot → Prop} {arr : Array Or2PairSlot}
    (h : Or2ArrayAll P arr) (idx : Nat) {v : Or2PairSlot} (hv : P v) :
    Or2ArrayAll P (setPair arr idx v) := by
  unfold setPair
  split
  · rename_i hIdx
    intro i hi
    rw [Array.size_set] at hi
    by_cases hEq : i = idx
    · subst hEq; rw [Array.getElem_set_self]; exact hv
    · rw [Array.getElem_set_ne hIdx hi (Ne.symm hEq)]; exact h i hi
  · exact h

theorem getB32_prop {P : Binary32 → Prop} {arr : Array Binary32} (h : Or2ArrayAll P arr)
    (hZero : P Binary32.zero) (idx : Nat) : P (getB32 arr idx) := by
  unfold getB32; split; · exact h idx ‹_›
  · exact hZero

theorem getChan_prop {P : Or2ChanInfo → Prop} {arr : Array Or2ChanInfo} (h : Or2ArrayAll P arr)
    (hEmpty : P Or2ChanInfo.empty) (idx : Nat) : P (getChan arr idx) := by
  unfold getChan; split; · exact h idx ‹_›
  · exact hEmpty

theorem getPair_prop {P : Or2PairSlot → Prop} {arr : Array Or2PairSlot} (h : Or2ArrayAll P arr)
    (hEmpty : P Or2PairSlot.empty) (idx : Nat) : P (getPair arr idx) := by
  unfold getPair; split; · exact h idx ‹_›
  · exact hEmpty

theorem getChan_of_lt {arr : Array Or2ChanInfo} {i : Nat} (hi : i < arr.size) :
    getChan arr i = arr[i]'hi := by
  unfold getChan; simp only [hi, ↓reduceDIte]

theorem getPair_of_lt {arr : Array Or2PairSlot} {i : Nat} (hi : i < arr.size) :
    getPair arr i = arr[i]'hi := by
  unfold getPair; simp only [hi, ↓reduceDIte]

theorem getU16_of_lt {arr : Array UInt16} {i : Nat} (hi : i < arr.size) :
    getU16 arr i = arr[i]'hi := by
  unfold getU16; simp only [hi, ↓reduceDIte]

theorem getBool_setBool_self (arr : Array Bool) (i : Nat) (v : Bool) (hi : i < arr.size) :
    getBool (setBool arr i v) i = v := by
  unfold getBool setBool
  simp only [hi, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

theorem getBool_setBool_ne (arr : Array Bool) (i j : Nat) (v : Bool) (hne : j ≠ i) :
    getBool (setBool arr i v) j = getBool arr j := by
  unfold getBool setBool
  by_cases hi : i < arr.size
  · simp only [hi, ↓reduceDIte, Array.size_set]
    by_cases hj : j < arr.size
    · simp only [hj, ↓reduceDIte]; exact Array.getElem_set_ne hi hj (Ne.symm hne)
    · simp only [hj, ↓reduceDIte]
  · simp only [hi, ↓reduceDIte]

theorem getChan_setChan_self (arr : Array Or2ChanInfo) (i : Nat) (v : Or2ChanInfo)
    (hi : i < arr.size) : getChan (setChan arr i v) i = v := by
  unfold getChan setChan
  simp only [hi, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

theorem getChan_setChan_ne (arr : Array Or2ChanInfo) (i j : Nat) (v : Or2ChanInfo) (hne : j ≠ i) :
    getChan (setChan arr i v) j = getChan arr j := by
  unfold getChan setChan
  by_cases hi : i < arr.size
  · simp only [hi, ↓reduceDIte, Array.size_set]
    by_cases hj : j < arr.size
    · simp only [hj, ↓reduceDIte]; exact Array.getElem_set_ne hi hj (Ne.symm hne)
    · simp only [hj, ↓reduceDIte]
  · simp only [hi, ↓reduceDIte]

theorem getPair_setPair_self (arr : Array Or2PairSlot) (i : Nat) (v : Or2PairSlot)
    (hi : i < arr.size) : getPair (setPair arr i v) i = v := by
  unfold getPair setPair
  simp only [hi, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

theorem getPair_setPair_ne (arr : Array Or2PairSlot) (i j : Nat) (v : Or2PairSlot) (hne : j ≠ i) :
    getPair (setPair arr i v) j = getPair arr j := by
  unfold getPair setPair
  by_cases hi : i < arr.size
  · simp only [hi, ↓reduceDIte, Array.size_set]
    by_cases hj : j < arr.size
    · simp only [hj, ↓reduceDIte]; exact Array.getElem_set_ne hi hj (Ne.symm hne)
    · simp only [hj, ↓reduceDIte]
  · simp only [hi, ↓reduceDIte]

theorem or2ArrayAll_of_getPair {P : Or2PairSlot → Prop} {arr : Array Or2PairSlot}
    (h : ∀ i, i < arr.size → P (getPair arr i)) : Or2ArrayAll P arr := by
  intro i hi
  have h1 := h i hi
  rwa [getPair_of_lt hi] at h1

theorem or2FoldNatRecCosted_inv {α : Type} (P : Nat → α → Prop)
    (f : α → Nat → CostedWith Or2Site α) :
    ∀ (rem i : Nat) (acc : α), P i acc →
      (∀ k a, i ≤ k → k < i + rem → P k a → P (k + 1) (f a k).val) →
      P (i + rem) (or2FoldNatRecCosted rem i acc f).val
  | 0, i, acc, h0, _ => by
    unfold or2FoldNatRecCosted
    simpa only [CostedWith.op_val, Nat.add_zero] using h0
  | rem + 1, i, acc, h0, hStep => by
    unfold or2FoldNatRecCosted
    rw [CostedWith.charge_val, or2CostedBind_val]
    have h1 : P (i + 1) (f acc i).val := hStep i acc (Nat.le_refl _) (by omega) h0
    have hRec := or2FoldNatRecCosted_inv P f rem (i + 1) (f acc i).val h1
      (fun k a hk1 hk2 ha => hStep k a (by omega) (by omega) ha)
    have hEq : i + 1 + rem = i + (rem + 1) := by omega
    rwa [hEq] at hRec

theorem or2FoldNatCosted_inv {α : Type} (P : Nat → α → Prop) (n : Nat) (init : α)
    (f : α → Nat → CostedWith Or2Site α) (h0 : P 0 init)
    (hStep : ∀ k a, k < n → P k a → P (k + 1) (f a k).val) :
    P n (or2FoldNatCosted n init f).val := by
  unfold or2FoldNatCosted
  have h := or2FoldNatRecCosted_inv P f n 0 init h0 (fun k a _ hk ha => hStep k a (by omega) ha)
  simpa only [Nat.zero_add] using h

theorem or2FoldNatCosted_const_inv {α : Type} (P : α → Prop) (n : Nat) (init : α)
    (f : α → Nat → CostedWith Or2Site α) (h0 : P init)
    (hStep : ∀ k a, k < n → P a → P (f a k).val) :
    P (or2FoldNatCosted n init f).val :=
  or2FoldNatCosted_inv (fun _ a => P a) n init f h0 hStep

theorem or2Zero32_finite : Binary32.zero.Finite := by decide
theorem or2One32_finite : Binary32.one.Finite := by decide
theorem or2Zero32_nonneg : Nonneg32 Binary32.zero := by unfold Nonneg32; decide
theorem or2Zero64_finite : PortableTrig.zero64.Finite := by decide
theorem or2Zero64_nonneg : Nonneg64 PortableTrig.zero64 := by unfold Nonneg64; decide

theorem chanInfo_empty_wf (stepIdx : UInt64) :
    Or2ChanInfo.WellFormed stepIdx Or2ChanInfo.empty := by
  unfold Or2ChanInfo.WellFormed Or2ChanInfo.empty
  refine ⟨by decide, Nat.zero_le _, or2Zero64_finite, or2Zero64_nonneg, or2Zero64_nonneg,
    or2Zero64_nonneg, or2Zero64_finite, fun h => by cases h⟩

theorem pairSlot_empty_wf (stepIdx : UInt64) :
    Or2PairSlot.WellFormed stepIdx Or2PairSlot.empty := by
  unfold Or2PairSlot.WellFormed Or2PairSlot.empty cMax
  refine ⟨by decide, by decide, by decide, Nat.zero_le _, or2Zero64_finite, or2Zero64_nonneg,
    or2Zero64_nonneg, or2Zero64_nonneg, or2Zero64_finite, fun h => by cases h⟩

theorem chanInfo_wf_mono {s1 s2 : UInt64} {c : Or2ChanInfo} (hLe : s1.toNat ≤ s2.toNat)
    (h : Or2ChanInfo.WellFormed s1 c) : Or2ChanInfo.WellFormed s2 c :=
  ⟨h.1, Nat.le_trans h.2.1 hLe, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem pairSlot_wf_mono {s1 s2 : UInt64} {p : Or2PairSlot} (hLe : s1.toNat ≤ s2.toNat)
    (h : Or2PairSlot.WellFormed s1 p) : Or2PairSlot.WellFormed s2 p :=
  ⟨h.1, h.2.1, h.2.2.1, Nat.le_trans h.2.2.2.1 hLe, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

theorem chanBank_wf_mono {w : Acorn.Wire.WireInterface} {s1 s2 : UInt64} {c : Or2ChanBank}
    (hLe : s1.toNat ≤ s2.toNat) (h : Or2ChanWellFormed w s1 c) :
    Or2ChanWellFormed w s2 c where
  chansSize := h.chansSize
  chansWf := or2ArrayAll_mono h.chansWf (fun _ hx => chanInfo_wf_mono hLe hx)
  chMapSizeEq := h.chMapSizeEq
  chMapValid := h.chMapValid
  nChansLe := h.nChansLe
  chCellTagSize := h.chCellTagSize
  chCellGenSize := h.chCellGenSize
  chCellLruSize := h.chCellLruSize
  chCellMu0Size := h.chCellMu0Size
  chCellMu0Finite := h.chCellMu0Finite
  chCellMusSize := h.chCellMusSize
  chCellMusFinite := h.chCellMusFinite
  admittedChansLe := h.admittedChansLe
  admittedChansValid := h.admittedChansValid
  admittedChansIdle := fun hLt => h.admittedChansIdle (Nat.lt_of_le_of_lt hLe hLt)

theorem pairBank_wf_mono {s1 s2 : UInt64} {p : Or2PairBank}
    (hLe : s1.toNat ≤ s2.toNat) (h : Or2PairWellFormed s1 p) :
    Or2PairWellFormed s2 p where
  pairsSize := h.pairsSize
  pairsWf := or2ArrayAll_mono h.pairsWf (fun _ hx => pairSlot_wf_mono hLe hx)
  prCellTagSize := h.prCellTagSize
  prCellGenSize := h.prCellGenSize
  prCellLruSize := h.prCellLruSize
  prCellMuSize := h.prCellMuSize
  prCellMuFinite := h.prCellMuFinite
  admittedPairsLe := h.admittedPairsLe
  admittedPairsValid := h.admittedPairsValid
  admittedPairsIdle := fun hLt => h.admittedPairsIdle (Nat.lt_of_le_of_lt hLe hLt)

theorem or2Init_wellFormed (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    Or2WellFormed w (or2Init w seed) := by
  unfold or2Init or2InitCosted or2InitBaseCosted or2InitChanBankCosted or2InitPairBankCosted
    or2InitAllocTableCosted or2InitPrevCacheCosted Or2Config.forWire
  simp only [or2CostedBind_val, CostedWith.op_val, or2ReplicateArrayCosted_val]
  refine
    { baseWf :=
        { baseE0Nonneg := or2Zero64_nonneg
          baseB0Size := Array.size_replicate
          baseB0Finite := or2ArrayAll_replicate _ or2Zero32_finite
          baseBsSize := Array.size_replicate
          baseBsFinite := or2ArrayAll_replicate _ or2Zero32_finite }
      chanWf :=
        { chansSize := Array.size_replicate
          chansWf := or2ArrayAll_replicate _ (chanInfo_empty_wf 0)
          chMapSizeEq := Array.size_replicate
          chMapValid := or2ArrayAll_replicate _ (Or.inl rfl)
          nChansLe := Nat.zero_le _
          chCellTagSize := Array.size_replicate
          chCellGenSize := Array.size_replicate
          chCellLruSize := Array.size_replicate
          chCellMu0Size := Array.size_replicate
          chCellMu0Finite := or2ArrayAll_replicate _ or2Zero32_finite
          chCellMusSize := Array.size_replicate
          chCellMusFinite := or2ArrayAll_replicate _ or2Zero32_finite
          admittedChansLe := Nat.zero_le _
          admittedChansValid := or2ArrayAll_empty rfl
          admittedChansIdle := fun _ => rfl }
      pairWf :=
        { pairsSize := Array.size_replicate
          pairsWf := or2ArrayAll_replicate _ (pairSlot_empty_wf 0)
          prCellTagSize := Array.size_replicate
          prCellGenSize := Array.size_replicate
          prCellLruSize := Array.size_replicate
          prCellMuSize := Array.size_replicate
          prCellMuFinite := or2ArrayAll_replicate _ or2Zero32_finite
          admittedPairsLe := Nat.zero_le _
          admittedPairsValid := or2ArrayAll_empty rfl
          admittedPairsIdle := fun _ => rfl }
      allocWf :=
        { allocKeySize := Array.size_replicate
          allocOccSize := Array.size_replicate
          allocLruSize := Array.size_replicate
          wAllocSize := Array.size_replicate
          wAllocFinite := or2ArrayAll_replicate _ or2Zero32_finite
          betaAllocSize := Array.size_replicate
          betaAllocBounded := or2ArrayAll_replicate _ (or2UpdateBeta32_contains _ _)
          hAllocSize := Array.size_replicate
          hAllocFinite := or2ArrayAll_replicate _ or2Zero32_finite
          vAllocSize := Array.size_replicate
          vAllocNonneg := or2ArrayAll_replicate _ or2Zero32_nonneg }
      prevWf :=
        { prevFeatsLe := Nat.zero_le _
          prevFeatsWf := or2ArrayAll_emptyLit
          prevFeatsIdle := fun _ => rfl
          prevToksLe := Nat.zero_le _
          prevToksValid := or2ArrayAll_emptyLit
          prevScalSize := Array.size_replicate
          prevScalFinite := or2ArrayAll_replicate _ or2Zero32_finite } }

private theorem probeChMapRec_found_lt (chans : Array Or2ChanInfo) (chMap : Array UInt16)
    (chId : UInt64) :
    ∀ (fuel idx : Nat), (probeChMapRecCosted chans chMap chId fuel idx).val.found = true →
      (probeChMapRecCosted chans chMap chId fuel idx).val.idx < cMax
  | 0, idx, hF => by
    unfold probeChMapRecCosted at hF
    rw [CostedWith.op_val] at hF
    cases hF
  | fuel + 1, idx, hF => by
    unfold probeChMapRecCosted at hF ⊢
    rw [CostedWith.charge_val] at hF ⊢
    dsimp only at hF ⊢
    by_cases hEmp : (getU16 chMap idx == chMapEmpty) = true
    · simp only [hEmp, ↓reduceIte, CostedWith.op_val] at hF
      cases hF
    · simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hF ⊢
      by_cases hCond : (decide ((getU16 chMap idx).toNat < cMax) &&
          (getChan chans (getU16 chMap idx).toNat).valid &&
          ((getChan chans (getU16 chMap idx).toNat).chId == chId)) = true
      · simp only [hCond, ↓reduceIte, CostedWith.op_val]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
        exact hCond.1.1
      · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hF ⊢
        exact probeChMapRec_found_lt chans chMap chId fuel ((idx + 1) % chMapSize) hF

private theorem insertChMapRec_preserves (chMap : Array UInt16) (slot : UInt16)
    (hSlot : slot.toNat < cMax) :
    ∀ (fuel idx : Nat),
      chMap.size = chMapSize →
      Or2ArrayAll (fun v : UInt16 => v = chMapEmpty ∨ v.toNat < cMax) chMap →
      (insertChMapRecCosted chMap slot fuel idx).val.size = chMapSize ∧
      Or2ArrayAll (fun v : UInt16 => v = chMapEmpty ∨ v.toNat < cMax)
        (insertChMapRecCosted chMap slot fuel idx).val
  | 0, idx, hSz, hAll => by
    unfold insertChMapRecCosted
    rw [CostedWith.op_val]
    exact ⟨(setU16_size _ _ _).trans hSz, or2ArrayAll_setU16 hAll idx (Or.inr hSlot)⟩
  | fuel + 1, idx, hSz, hAll => by
    unfold insertChMapRecCosted
    rw [CostedWith.charge_val]
    split
    · rw [CostedWith.op_val]
      exact ⟨(setU16_size _ _ _).trans hSz, or2ArrayAll_setU16 hAll idx (Or.inr hSlot)⟩
    · exact insertChMapRec_preserves chMap slot hSlot fuel ((idx + 1) % chMapSize) hSz hAll

private theorem rebuildChMap_preserves (chans : Array Or2ChanInfo) :
    (rebuildChMapCosted chans).val.size = chMapSize ∧
    Or2ArrayAll (fun v : UInt16 => v = chMapEmpty ∨ v.toNat < cMax)
      (rebuildChMapCosted chans).val := by
  unfold rebuildChMapCosted
  rw [or2CostedBind_val, or2ReplicateArrayCosted_val]
  refine or2FoldNatCosted_const_inv
    (fun m => m.size = chMapSize ∧ Or2ArrayAll (fun v : UInt16 => v = chMapEmpty ∨ v.toNat < cMax) m)
    cMax (Array.replicate chMapSize chMapEmpty) _
    ⟨Array.size_replicate, or2ArrayAll_replicate _ (Or.inl rfl)⟩ ?_
  intro k m hk ⟨hSz, hAll⟩
  rw [CostedWith.ite_val]
  split
  · have hSlotLt : k.toUInt16.toNat < cMax := by
      rw [Nat.toUInt16_eq, UInt16.toNat_ofNat']; unfold cMax at hk ⊢; omega
    exact insertChMapRec_preserves m k.toUInt16 hSlotLt chMapSize _ hSz hAll
  · rw [CostedWith.op_val]
    exact ⟨hSz, hAll⟩

private theorem invalidatePairsForSlot_preserves (stepIdx : UInt64) (pairs : Array Or2PairSlot)
    (slot : UInt16) (hSz : pairs.size = pPair)
    (hWf : Or2ArrayAll (Or2PairSlot.WellFormed stepIdx) pairs) :
    (invalidatePairsForSlotCosted pairs slot).val.size = pPair ∧
    Or2ArrayAll (Or2PairSlot.WellFormed stepIdx)
      (invalidatePairsForSlotCosted pairs slot).val := by
  unfold invalidatePairsForSlotCosted
  refine or2FoldNatCosted_const_inv
    (fun ps => ps.size = pPair ∧ Or2ArrayAll (Or2PairSlot.WellFormed stepIdx) ps)
    pPair pairs _ ⟨hSz, hWf⟩ ?_
  intro k ps _ ⟨hS, hW⟩
  rw [CostedWith.op_val]
  split
  · refine ⟨(setPair_size _ _ _).trans hS, or2ArrayAll_setPair hW k ?_⟩
    unfold Or2PairSlot.WellFormed Or2PairSlot.empty cMax
    dsimp only
    exact ⟨by decide, by decide, nextGenU32_ne_zero _, Nat.zero_le _, or2Zero64_finite,
      or2Zero64_nonneg, or2Zero64_nonneg, or2Zero64_nonneg, or2Zero64_finite, fun h => by cases h⟩
  · exact ⟨hS, hW⟩

theorem costedBind_val_apply {α β : Type} {P : β → Prop}
    (x : CostedWith Or2Site α) (f : α → CostedWith Or2Site β)
    (h : ∀ v, x.val = v → P (f v).val) :
    P (CostedWith.bind x f).val := by
  rw [or2CostedBind_val]
  exact h x.val rfl

theorem findOrAllocChan_preserves_wf (w : Acorn.Wire.WireInterface) (stepIdx chId : UInt64)
    (chan : Or2ChanBank) (pair : Or2PairBank)
    (hC : Or2ChanWellFormed w stepIdx chan) (hP : Or2PairWellFormed stepIdx pair) :
    let res := (findOrAllocChanCosted chan pair stepIdx chId).val
    Or2ChanWellFormed w stepIdx res.chan ∧
    Or2PairWellFormed stepIdx res.pair ∧
    res.slot.toNat < cMax ∧
    res.chan.admittedChans = chan.admittedChans ∧
    res.pair.admittedPairs = pair.admittedPairs := by
  unfold findOrAllocChanCosted
  dsimp only
  refine costedBind_val_apply
    (P := fun res : ChanAllocRes =>
      Or2ChanWellFormed w stepIdx res.chan ∧
      Or2PairWellFormed stepIdx res.pair ∧
      res.slot.toNat < cMax ∧
      res.chan.admittedChans = chan.admittedChans ∧
      res.pair.admittedPairs = pair.admittedPairs) _ _ ?_
  intro pr hPr
  rw [CostedWith.ite_val]
  split
  · rename_i hFound
    rw [CostedWith.op_val]
    have hIdxLt : pr.idx < cMax := by
      have hF : (probeChMapRecCosted chan.chans chan.chMap chId chMapSize
          ((Acorn.Rng.mix64 chId &&& (chMapSize - 1).toUInt64).toNat)).val.found = true := by
        rw [hPr]; exact hFound
      have hL := probeChMapRec_found_lt _ _ _ _ _ hF
      rw [hPr] at hL; exact hL
    have hOldWf := getChan_prop hC.chansWf (chanInfo_empty_wf stepIdx) pr.idx
    have hSlotLt : pr.idx.toUInt16.toNat < cMax := by
      rw [Nat.toUInt16_eq, UInt16.toNat_ofNat']; unfold cMax at hIdxLt ⊢; omega
    have hCW' : Or2ChanWellFormed w stepIdx
        { chan with chans := setChan chan.chans pr.idx { getChan chan.chans pr.idx with lastSeen := stepIdx } } :=
      { hC with
        chansSize := (setChan_size _ _ _).trans hC.chansSize
        chansWf := or2ArrayAll_setChan hC.chansWf pr.idx hOldWf }
    exact ⟨hCW', hP, hSlotLt, rfl, rfl⟩
  · rw [CostedWith.ite_val]
    split
    · rename_i hLtDec
      have hLt : chan.nChans.toNat < cMax := of_decide_eq_true hLtDec
      rw [CostedWith.op_val]
      have hSlotLt : chan.nChans.toNat.toUInt16.toNat < cMax := by
        rw [Nat.toUInt16_eq, UInt16.toNat_ofNat']; unfold cMax at hLt ⊢; omega
      have hNLe : (chan.nChans + 1).toNat ≤ cMax := by
        rw [UInt16.toNat_add, UInt16.toNat_one]; unfold cMax at hLt ⊢; omega
      have hFreshWf : Or2ChanInfo.WellFormed stepIdx
          { Or2ChanInfo.empty with chId := chId, gen := 1, lastSeen := stepIdx, valid := true } := by
        unfold Or2ChanInfo.WellFormed Or2ChanInfo.empty; dsimp only
        exact ⟨by decide, Nat.zero_le _, or2Zero64_finite, or2Zero64_nonneg, or2Zero64_nonneg,
          or2Zero64_nonneg, or2Zero64_finite, fun h => by cases h⟩
      refine ⟨{ hC with
          chansSize := (setChan_size _ _ _).trans hC.chansSize
          chansWf := or2ArrayAll_setChan hC.chansWf _ hFreshWf
          chMapSizeEq := (setU16_size _ _ _).trans hC.chMapSizeEq
          chMapValid := or2ArrayAll_setU16 hC.chMapValid _ (Or.inr hSlotLt)
          nChansLe := hNLe }, hP, hSlotLt, rfl, rfl⟩
    · unfold evictAndInsertChanCosted
      dsimp only
      refine costedBind_val_apply
        (P := fun res : ChanAllocRes =>
          Or2ChanWellFormed w stepIdx res.chan ∧
          Or2PairWellFormed stepIdx res.pair ∧
          res.slot.toNat < cMax ∧
          res.chan.admittedChans = chan.admittedChans ∧
          res.pair.admittedPairs = pair.admittedPairs) _ _ ?_
      intro victim _
      refine costedBind_val_apply
        (P := fun res : ChanAllocRes =>
          Or2ChanWellFormed w stepIdx res.chan ∧
          Or2PairWellFormed stepIdx res.pair ∧
          res.slot.toNat < cMax ∧
          res.chan.admittedChans = chan.admittedChans ∧
          res.pair.admittedPairs = pair.admittedPairs) _ _ ?_
      intro pairs' hPairsEq
      refine costedBind_val_apply
        (P := fun res : ChanAllocRes =>
          Or2ChanWellFormed w stepIdx res.chan ∧
          Or2PairWellFormed stepIdx res.pair ∧
          res.slot.toNat < cMax ∧
          res.chan.admittedChans = chan.admittedChans ∧
          res.pair.admittedPairs = pair.admittedPairs) _ _ ?_
      intro chMap' hMapEq
      rw [CostedWith.op_val]
      let slot := if victim < cMax then victim else 0
      have hSlotNatLt : slot < cMax := by
        dsimp only [slot]
        split
        · assumption
        · unfold cMax; decide
      have hSlotU16Lt : slot.toUInt16.toNat < cMax := by
        rw [Nat.toUInt16_eq, UInt16.toNat_ofNat']; unfold cMax at hSlotNatLt ⊢; omega
      have hFreshWf : Or2ChanInfo.WellFormed stepIdx
          { Or2ChanInfo.empty with
            chId := chId, gen := nextGenU32 (getChan chan.chans slot).gen,
            lastSeen := stepIdx, valid := true } := by
        unfold Or2ChanInfo.WellFormed Or2ChanInfo.empty; dsimp only
        exact ⟨nextGenU32_ne_zero _, Nat.zero_le _, or2Zero64_finite, or2Zero64_nonneg,
          or2Zero64_nonneg, or2Zero64_nonneg, or2Zero64_finite, fun h => by cases h⟩
      have hPr := invalidatePairsForSlot_preserves stepIdx pair.pairs slot.toUInt16
        hP.pairsSize hP.pairsWf
      rw [hPairsEq] at hPr
      have hMap := rebuildChMap_preserves
        (setChan chan.chans slot
          { Or2ChanInfo.empty with
            chId := chId, gen := nextGenU32 (getChan chan.chans slot).gen,
            lastSeen := stepIdx, valid := true })
      rw [hMapEq] at hMap
      refine ⟨{ hC with
          chansSize := (setChan_size _ _ _).trans hC.chansSize
          chansWf := or2ArrayAll_setChan hC.chansWf slot hFreshWf
          chMapSizeEq := hMap.1
          chMapValid := hMap.2 },
        { hP with pairsSize := hPr.1, pairsWf := hPr.2 }, hSlotU16Lt, rfl, rfl⟩

private theorem decodePairLeaf_bounds (k : UInt64) (lo : UInt32) :
    let tri := (lo.toUInt64 * (lo - 1).toUInt64) / 2
    let a := if tri ≤ k then (k - tri).toUInt16 else 0
    (if a.toNat < cMax then a else 0).toNat < cMax ∧
    (if lo.toNat < cMax then lo.toUInt16 else 0).toNat < cMax := by
  constructor
  · by_cases hA : (if (lo.toUInt64 * (lo - 1).toUInt64) / 2 ≤ k then
        (k - (lo.toUInt64 * (lo - 1).toUInt64) / 2).toUInt16 else 0).toNat < cMax
    · simp only [hA, ↓reduceIte]
    · simp only [hA, ↓reduceIte]; unfold cMax; decide
  · split
    · rename_i hLo
      rw [UInt32.toNat_toUInt16]
      unfold cMax at hLo ⊢; omega
    · unfold cMax; decide

private theorem decodePairRec_bounds (k : UInt64) :
    ∀ (fuel : Nat) (lo hi : UInt32),
      (decodePairRecCosted k fuel lo hi).val.slotA.toNat < cMax ∧
      (decodePairRecCosted k fuel lo hi).val.slotB.toNat < cMax
  | 0, lo, _ => by
    unfold decodePairRecCosted
    rw [CostedWith.op_val]
    exact decodePairLeaf_bounds k lo
  | fuel + 1, lo, hi => by
    unfold decodePairRecCosted
    rw [CostedWith.charge_val]
    split
    · rw [CostedWith.op_val]; exact decodePairLeaf_bounds k lo
    · dsimp only
      split
      · exact decodePairRec_bounds k fuel _ hi
      · exact decodePairRec_bounds k fuel lo _

private theorem tryAssignPairRec_preserves (pIdx nChans : Nat) (totalPairs stride : UInt64) :
    ∀ (fuel : Nat) (pairs : Array Or2PairSlot) (cursor : UInt64),
      pairs.size = pPair →
      let out := (tryAssignPairRecCosted pIdx nChans totalPairs stride fuel pairs cursor).val
      out.pairs.size = pPair ∧
      (∀ q, q ≠ pIdx → getPair out.pairs q = getPair pairs q) ∧
      (getPair out.pairs pIdx = getPair pairs pIdx ∨
        (getPair out.pairs pIdx).evalSeen = 0 ∧
        Or2PairSlot.WellFormed 0 (getPair out.pairs pIdx)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro pairs cursor hSz
    unfold tryAssignPairRecCosted
    rw [CostedWith.op_val]
    exact ⟨hSz, fun _ _ => rfl, Or.inl rfl⟩
  | succ fuel ih =>
    intro pairs cursor hSz
    have hBranch : ∀ (cursor' : UInt64) (ab : PairDecodeRes) (act : Bool),
        ab.slotA.toNat < cMax → ab.slotB.toNat < cMax →
        let out :=
          if act = true then
            (tryAssignPairRecCosted pIdx nChans totalPairs stride fuel pairs cursor').val
          else
            (let old := getPair pairs pIdx
            let fresh : Or2PairSlot :=
              { Or2PairSlot.empty with
                slotA := ab.slotA, slotB := ab.slotB,
                gen := nextGenU32 old.gen, active := true }
            CostedWith.op Or2Site.pairAssign { pairs := setPair pairs pIdx fresh, cursor := cursor' }).val
        out.pairs.size = pPair ∧
        (∀ q, q ≠ pIdx → getPair out.pairs q = getPair pairs q) ∧
        (getPair out.pairs pIdx = getPair pairs pIdx ∨
          (getPair out.pairs pIdx).evalSeen = 0 ∧
          Or2PairSlot.WellFormed 0 (getPair out.pairs pIdx)) := by
      intro cursor' ab act hA hB
      cases act with
      | true =>
        simp only [↓reduceIte]
        exact ih pairs cursor' hSz
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.op_val]
        let fresh : Or2PairSlot :=
          { Or2PairSlot.empty with
            slotA := ab.slotA, slotB := ab.slotB,
            gen := nextGenU32 (getPair pairs pIdx).gen, active := true }
        have hFreshWf : Or2PairSlot.WellFormed 0 fresh := by
          dsimp only [fresh]
          unfold Or2PairSlot.WellFormed Or2PairSlot.empty; dsimp only
          exact ⟨hA, hB, nextGenU32_ne_zero _, Nat.zero_le _, or2Zero64_finite,
            or2Zero64_nonneg, or2Zero64_nonneg, or2Zero64_nonneg, or2Zero64_finite,
            fun h => by cases h⟩
        refine ⟨(setPair_size _ _ _).trans hSz,
          fun q hNe => getPair_setPair_ne pairs pIdx q fresh hNe, ?_⟩
        by_cases hp : pIdx < pairs.size
        · right
          have hGet := getPair_setPair_self pairs pIdx fresh hp
          exact ⟨by rw [hGet]; rfl, by rw [hGet]; exact hFreshWf⟩
        · left
          unfold setPair
          simp only [hp, ↓reduceDIte]
    unfold tryAssignPairRecCosted
    rw [CostedWith.charge_val, or2CostedBind_val, or2CostedBind_val, CostedWith.ite_val]
    have hAB := decodePairRec_bounds (if totalPairs == 0 then 0 else (cursor + stride) % totalPairs)
      or2DecodePairFuel 1 (nChans - 1).toUInt32
    exact hBranch (if totalPairs == 0 then 0 else (cursor + stride) % totalPairs) _ _ hAB.1 hAB.2

theorem assignNextPair_preserves_parts (pair : Or2PairBank) (pIdx nChans : Nat)
    (hSz : pair.pairs.size = pPair) :
    let out := (assignNextPairCosted pair pIdx nChans).val
    out.pairs.size = pPair ∧
    out.prCellTag = pair.prCellTag ∧
    out.prCellGen = pair.prCellGen ∧
    out.prCellLru = pair.prCellLru ∧
    out.prCellMu = pair.prCellMu ∧
    out.admittedPairs = pair.admittedPairs ∧
    (∀ q, q ≠ pIdx → getPair out.pairs q = getPair pair.pairs q) ∧
    (getPair out.pairs pIdx = getPair pair.pairs pIdx ∨
      (getPair out.pairs pIdx).evalSeen = 0 ∧
      Or2PairSlot.WellFormed 0 (getPair out.pairs pIdx)) := by
  unfold assignNextPairCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]
    exact ⟨hSz, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, Or.inl rfl⟩
  · rw [CostedWith.ite_val]
    split
    · rw [CostedWith.op_val]
      exact ⟨hSz, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, Or.inl rfl⟩
    · rw [or2CostedBind_val, or2CostedBind_val, CostedWith.op_val]
      let nBound := min cMax nChans
      let totalPairs : UInt64 := (nBound.toUInt64 * (nBound - 1).toUInt64) / 2
      let s0 : UInt64 :=
        if 2 < totalPairs then ((totalPairs * 618033989) / 1000000000) ||| 1 else 1
      let sInit : UInt64 := if totalPairs ≤ s0 then 1 else s0
      let stride := (findCoprimeStrideRecCosted totalPairs or2CoprimeFuel sInit).val
      let maxTry := min totalPairs.toNat (pPair + 16)
      have hT := tryAssignPairRec_preserves pIdx nBound totalPairs stride maxTry
        pair.pairs pair.pairCursor hSz
      exact ⟨hT.1, rfl, rfl, rfl, rfl, rfl, hT.2.1, hT.2.2⟩

theorem updateZStats_wf (g64 lu64 om64 : Binary64) (st : ZStats) (evalSeen : UInt64) :
    let out := updateZStats g64 lu64 om64 st evalSeen
    out.m.Finite ∧ Nonneg64 out.s2 ∧ Nonneg64 out.s1 ∧ Nonneg64 out.w2 ∧ out.z.Finite := by
  unfold updateZStats
  refine ⟨or2Admit64_finite _, or2AdmitNonneg64_nonneg _, or2AdmitNonneg64_nonneg _,
    or2AdmitNonneg64_nonneg _, ?_⟩
  dsimp only
  split
  · split
    · split
      · exact or2Admit64_finite _
      · exact or2Zero64_finite
    · exact or2Zero64_finite
  · exact or2Zero64_finite

theorem updateBaseline_preserves_wf (w : Acorn.Wire.WireInterface) (base : Or2BaseState)
    (prevScal : Array Binary32) (pa : Nat) (rewNorm : Binary32)
    (hB : Or2BaseWellFormed w base) :
    let res := (updateBaselineCosted (Or2Config.forWire w) base prevScal pa rewNorm).val
    Or2BaseWellFormed w res.1 ∧
    res.1.stepIdx = base.stepIdx ∧
    res.2.oldB0.Finite ∧
    Or2ArrayAll Binary32.Finite res.2.oldBs := by
  unfold updateBaselineCosted
  rw [or2CostedBind_val, or2CostedBind_val, CostedWith.op_val]
  let bOff := pa * (Or2Config.forWire w).scalCount
  let oldB0 := getB32 base.baseB0 pa
  let sh := (computeSNormAndHatY0Costed (Or2Config.forWire w).scalCount bOff base.baseBs prevScal oldB0).val
  let sNormSafe := if PortableTrig.one64.less sh.sNorm64 then sh.sNorm64 else PortableTrig.one64
  let y64 := or2Widen ((or2Admit32 rewNorm).project or2TdClip)
  let err0 := or2Sub64 y64 sh.hatY0
  let stepB := or2Div64 (or2Mul64 (or2Widen or2AlphaInitBias) err0) sNormSafe
  have hOldBsFin : Or2ArrayAll Binary32.Finite sh.oldBs := by
    dsimp only [sh]
    unfold computeSNormAndHatY0Costed
    refine or2FoldNatCosted_const_inv (fun (acc : SNormHatAcc) => Or2ArrayAll Binary32.Finite acc.oldBs)
      _ _ _ or2ArrayAll_empty ?_
    intro k acc _ hAcc
    rw [CostedWith.op_val]
    exact or2ArrayAll_push hAcc (getB32_prop hB.baseBsFinite or2Zero32_finite _)
  have hBaseBs :
      (updateBaseBsCosted (Or2Config.forWire w).scalCount bOff base.baseBs prevScal stepB).val.size =
        w.iface.maxActions.word.toNat * scalCountFor w ∧
      Or2ArrayAll Binary32.Finite
        (updateBaseBsCosted (Or2Config.forWire w).scalCount bOff base.baseBs prevScal stepB).val := by
    unfold updateBaseBsCosted
    refine or2FoldNatCosted_const_inv
      (fun (bs : Array Binary32) => bs.size = w.iface.maxActions.word.toNat * scalCountFor w ∧
        Or2ArrayAll Binary32.Finite bs) _ base.baseBs _ ⟨hB.baseBsSize, hB.baseBsFinite⟩ ?_
    intro k bs _ ⟨hSz, hFin⟩
    rw [CostedWith.op_val]
    split
    · exact ⟨hSz, hFin⟩
    · exact ⟨(setB32_size _ _ _).trans hSz, or2ArrayAll_setB32 hFin _ (or2ProjectWeight_finite _)⟩
  refine ⟨{ baseE0Nonneg := by split <;> exact or2AdmitNonneg64_nonneg _
            baseB0Size := (setB32_size _ _ _).trans hB.baseB0Size
            baseB0Finite := or2ArrayAll_setB32 hB.baseB0Finite pa (or2ProjectWeight_finite _)
            baseBsSize := hBaseBs.1
            baseBsFinite := hBaseBs.2 },
    rfl, getB32_prop hB.baseB0Finite or2Zero32_finite pa, hOldBsFin⟩

private theorem updateChanCellMiss_preserves (w : Acorn.Wire.WireInterface) (cell : Nat)
    (tag cGen : UInt32) (stepIdx evalSeen : UInt64) (ctx : Or2UtilCtx) (prevScal : Array Binary32)
    (tagArr genArr : Array UInt32) (lruArr : Array UInt64) (mu0Arr musArr : Array Binary32)
    (hTag : tagArr.size = chPredCells) (hGen : genArr.size = chPredCells)
    (hLru : lruArr.size = chPredCells) (hMu0Sz : mu0Arr.size = chPredCells)
    (hMu0F : Or2ArrayAll Binary32.Finite mu0Arr)
    (hMusSz : musArr.size = chPredCells * scalCountFor w)
    (hMusF : Or2ArrayAll Binary32.Finite musArr)
    (hOldBsF : Or2ArrayAll Binary32.Finite ctx.oldBs) :
    let out := (updateChanCellMissCosted (scalCountFor w) cell tag cGen stepIdx evalSeen ctx
      prevScal tagArr genArr lruArr mu0Arr musArr).val
    out.tag.size = chPredCells ∧ out.gen.size = chPredCells ∧ out.lru.size = chPredCells ∧
    out.mu0.size = chPredCells ∧ Or2ArrayAll Binary32.Finite out.mu0 ∧
    out.mus.size = chPredCells * scalCountFor w ∧ Or2ArrayAll Binary32.Finite out.mus ∧
    out.evalSeen = evalSeen := by
  unfold updateChanCellMissCosted
  rw [or2CostedBind_val, CostedWith.op_val]
  let stepC := or2Div64 (or2Mul64 ctx.ap64 ctx.err0) ctx.sNorm64
  have hMus :
      (or2FoldNatCosted (scalCountFor w) musArr fun curMus j =>
        let sj := getB32 prevScal j
        let oldBsj := getB32 ctx.oldBs j
        let val :=
          if sj == .zero then oldBsj
          else (or2Admit32 (or2Narrow (or2Add64 (or2Widen oldBsj) (or2Mul64 stepC (or2Widen sj))))).project
            or2WeightBound
        CostedWith.op .chanPredict (setB32 curMus (cell * scalCountFor w + j) val)).val.size =
        chPredCells * scalCountFor w ∧
      Or2ArrayAll Binary32.Finite
        (or2FoldNatCosted (scalCountFor w) musArr fun curMus j =>
          let sj := getB32 prevScal j
          let oldBsj := getB32 ctx.oldBs j
          let val :=
            if sj == .zero then oldBsj
            else (or2Admit32 (or2Narrow (or2Add64 (or2Widen oldBsj) (or2Mul64 stepC (or2Widen sj))))).project
              or2WeightBound
          CostedWith.op .chanPredict (setB32 curMus (cell * scalCountFor w + j) val)).val := by
    refine or2FoldNatCosted_const_inv
      (fun (ms : Array Binary32) => ms.size = chPredCells * scalCountFor w ∧ Or2ArrayAll Binary32.Finite ms)
      (scalCountFor w) musArr _ ⟨hMusSz, hMusF⟩ ?_
    intro j ms _ ⟨hS, hF⟩
    rw [CostedWith.op_val]
    refine ⟨(setB32_size _ _ _).trans hS, or2ArrayAll_setB32 hF _ ?_⟩
    split
    · exact getB32_prop hOldBsF or2Zero32_finite j
    · exact or2ProjectWeight_finite _
  exact ⟨(setU32_size _ _ _).trans hTag, (setU32_size _ _ _).trans hGen,
    (setU64_size _ _ _).trans hLru, (setB32_size _ _ _).trans hMu0Sz,
    or2ArrayAll_setB32 hMu0F cell (or2ProjectWeight_finite _), hMus.1, hMus.2, rfl⟩

private theorem updateChanCellMusHit_preserves (w : Acorn.Wire.WireInterface) (sOff : Nat)
    (musArr prevScal : Array Binary32) (stepC : Binary64)
    (hMusSz : musArr.size = chPredCells * scalCountFor w)
    (hMusF : Or2ArrayAll Binary32.Finite musArr) :
    (updateChanCellMusHitCosted (scalCountFor w) sOff musArr prevScal stepC).val.size =
      chPredCells * scalCountFor w ∧
    Or2ArrayAll Binary32.Finite
      (updateChanCellMusHitCosted (scalCountFor w) sOff musArr prevScal stepC).val := by
  unfold updateChanCellMusHitCosted
  refine or2FoldNatCosted_const_inv
    (fun (ms : Array Binary32) => ms.size = chPredCells * scalCountFor w ∧ Or2ArrayAll Binary32.Finite ms)
    (scalCountFor w) musArr _ ⟨hMusSz, hMusF⟩ ?_
  intro j ms _ ⟨hS, hF⟩
  rw [CostedWith.op_val]
  split
  · exact ⟨hS, hF⟩
  · exact ⟨(setB32_size _ _ _).trans hS, or2ArrayAll_setB32 hF _ (or2ProjectWeight_finite _)⟩

private theorem updateChanCellHit_preserves (w : Acorn.Wire.WireInterface) (cell : Nat)
    (stepIdx evalSeen : UInt64) (ctx : Or2UtilCtx) (prevScal : Array Binary32)
    (tagArr genArr : Array UInt32) (lruArr : Array UInt64) (mu0Arr musArr : Array Binary32)
    (hTag : tagArr.size = chPredCells) (hGen : genArr.size = chPredCells)
    (hLru : lruArr.size = chPredCells) (hMu0Sz : mu0Arr.size = chPredCells)
    (hMu0F : Or2ArrayAll Binary32.Finite mu0Arr)
    (hMusSz : musArr.size = chPredCells * scalCountFor w)
    (hMusF : Or2ArrayAll Binary32.Finite musArr) :
    let out := (updateChanCellHitCosted (scalCountFor w) cell stepIdx evalSeen ctx
      prevScal tagArr genArr lruArr mu0Arr musArr).val
    out.tag.size = chPredCells ∧ out.gen.size = chPredCells ∧ out.lru.size = chPredCells ∧
    out.mu0.size = chPredCells ∧ Or2ArrayAll Binary32.Finite out.mu0 ∧
    out.mus.size = chPredCells * scalCountFor w ∧ Or2ArrayAll Binary32.Finite out.mus ∧
    out.evalSeen = satIncU64 evalSeen := by
  unfold updateChanCellHitCosted
  rw [or2CostedBind_val, or2CostedBind_val, CostedWith.op_val]
  let hatYc := (evalChanCellHatYCosted (scalCountFor w) (cell * scalCountFor w) musArr prevScal
    (getB32 mu0Arr cell)).val
  let stepC := or2Div64 (or2Mul64 ctx.ap64 (or2Sub64 ctx.y64 hatYc)) ctx.sNorm64
  have hMus := updateChanCellMusHit_preserves w (cell * scalCountFor w) musArr prevScal stepC hMusSz hMusF
  exact ⟨hTag, hGen, (setU64_size _ _ _).trans hLru, (setB32_size _ _ _).trans hMu0Sz,
    or2ArrayAll_setB32 hMu0F cell (or2ProjectWeight_finite _), hMus.1, hMus.2, rfl⟩

theorem updateChanPredictors_preserves_wf (w : Acorn.Wire.WireInterface) (chan : Or2ChanBank)
    (prevToks : Array Or2PrevTok) (prevScal : Array Binary32) (stepIdx : UInt64) (pa : Nat)
    (ctx : Or2UtilCtx)
    (hC : Or2ChanWellFormed w stepIdx chan) (hOldBsF : Or2ArrayAll Binary32.Finite ctx.oldBs) :
    let res := (updateChanPredictorsCosted (Or2Config.forWire w) chan prevToks prevScal stepIdx pa ctx).val
    Or2ChanWellFormed w (satIncU64 stepIdx) res.1 := by
  unfold updateChanPredictorsCosted
  simp only [or2CostedBind_val, CostedWith.op_val, or2ReplicateArrayCosted_val]
  let Inv : ChanPredLoopAcc → Prop := fun acc =>
    Or2ChanWellFormed w (satIncU64 stepIdx) acc.chan ∧
    acc.scratch.prevPresent.size = cMax ∧
    ∀ s, s < cMax → getBool acc.scratch.prevPresent s = false →
      (getChan acc.chan.chans s).evalSeen.toNat ≤ stepIdx.toNat
  have hInit : Inv ⟨chan, ⟨Array.replicate cMax false, Array.replicate cMax 0,
      Array.replicate cMax PortableTrig.zero64⟩⟩ := by
    refine ⟨chanBank_wf_mono (satIncU64_le stepIdx) hC, Array.size_replicate, ?_⟩
    intro s hs _
    have hsC : s < chan.chans.size := by rw [hC.chansSize]; exact hs
    rw [getChan_of_lt hsC]
    exact (hC.chansWf s hsC).2.1
  have hEnd : Inv (or2FoldNatCosted prevToks.size
      { chan := chan
        scratch := ⟨Array.replicate cMax false, Array.replicate cMax 0,
          Array.replicate cMax PortableTrig.zero64⟩ }
      fun acc k =>
        updateOneChanPredCosted (Or2Config.forWire w) acc (getTok prevToks k) prevScal stepIdx pa ctx).val := by
    refine or2FoldNatCosted_const_inv Inv prevToks.size _ _ hInit ?_
    intro k acc _ ⟨hCW, hPP, hUnseen⟩
    unfold updateOneChanPredCosted
    rw [CostedWith.ite_val]
    split
    · rw [CostedWith.op_val]; exact ⟨hCW, hPP, hUnseen⟩
    · rename_i hNotSkip
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at hNotSkip
      obtain ⟨⟨hSlotLtN, _⟩, hUnseenSlot⟩ := hNotSkip
      let slot := (getTok prevToks k).slot.toNat
      have hSlotLt : slot < cMax := Nat.not_le.mp hSlotLtN
      have hSlotPP : slot < acc.scratch.prevPresent.size := by rw [hPP]; exact hSlotLt
      have hUnseenBool : getBool acc.scratch.prevPresent slot = false :=
        Bool.eq_false_iff.mpr hUnseenSlot
      have hOldEvalLe : (getChan acc.chan.chans slot).evalSeen.toNat ≤ stepIdx.toNat :=
        hUnseen slot hSlotLt hUnseenBool
      let c := getChan acc.chan.chans slot
      have hOldWf := getChan_prop hCW.chansWf (chanInfo_empty_wf (satIncU64 stepIdx)) slot
      rw [or2CostedBind_val, CostedWith.op_val]
      have hStep : ∀ (tag : UInt32) (cell : Nat) (hit : Bool),
          let cellOut := (CostedWith.ite hit
            (fun _ => updateChanCellHitCosted (Or2Config.forWire w).scalCount cell stepIdx c.evalSeen
              ctx prevScal acc.chan.chCellTag acc.chan.chCellGen acc.chan.chCellLru
              acc.chan.chCellMu0 acc.chan.chCellMus)
            (fun _ => updateChanCellMissCosted (Or2Config.forWire w).scalCount cell tag c.gen stepIdx
              c.evalSeen ctx prevScal acc.chan.chCellTag acc.chan.chCellGen acc.chan.chCellLru
              acc.chan.chCellMu0 acc.chan.chCellMus)).val
          let zs := updateZStats cellOut.g64 ctx.lu64 ctx.om64
            { m := c.m, s2 := c.s2, s1 := c.s1, w2 := c.w2, z := c.z } cellOut.evalSeen
          let c' : Or2ChanInfo :=
            { c with evalSeen := cellOut.evalSeen, m := zs.m, s2 := zs.s2, s1 := zs.s1, w2 := zs.w2, z := zs.z }
          Inv
            { chan :=
                { chans := setChan acc.chan.chans slot c', chMap := acc.chan.chMap,
                  nChans := acc.chan.nChans, chCellTag := cellOut.tag, chCellGen := cellOut.gen,
                  chCellLru := cellOut.lru, chCellMu0 := cellOut.mu0, chCellMus := cellOut.mus,
                  admittedChans := acc.chan.admittedChans }
              scratch :=
                { prevPresent := setBool acc.scratch.prevPresent slot true
                  prevSlotVal := setU64 acc.scratch.prevSlotVal slot (getTok prevToks k).val
                  prevSlotErr := setB64 acc.scratch.prevSlotErr slot cellOut.ec } } := by
        intro tag cell hit
        let cellOut := (CostedWith.ite hit
          (fun _ => updateChanCellHitCosted (Or2Config.forWire w).scalCount cell stepIdx c.evalSeen
            ctx prevScal acc.chan.chCellTag acc.chan.chCellGen acc.chan.chCellLru
            acc.chan.chCellMu0 acc.chan.chCellMus)
          (fun _ => updateChanCellMissCosted (Or2Config.forWire w).scalCount cell tag c.gen stepIdx
            c.evalSeen ctx prevScal acc.chan.chCellTag acc.chan.chCellGen acc.chan.chCellLru
            acc.chan.chCellMu0 acc.chan.chCellMus)).val
        have hCellOut :
            cellOut.tag.size = chPredCells ∧ cellOut.gen.size = chPredCells ∧
            cellOut.lru.size = chPredCells ∧ cellOut.mu0.size = chPredCells ∧
            Or2ArrayAll Binary32.Finite cellOut.mu0 ∧
            cellOut.mus.size = chPredCells * scalCountFor w ∧
            Or2ArrayAll Binary32.Finite cellOut.mus ∧
            c.evalSeen.toNat ≤ cellOut.evalSeen.toNat ∧
            cellOut.evalSeen.toNat ≤ (satIncU64 stepIdx).toNat := by
          dsimp only [cellOut]
          rw [CostedWith.ite_val]
          cases hit with
          | true =>
            simp only [↓reduceIte]
            have hRes := updateChanCellHit_preserves w cell stepIdx c.evalSeen ctx prevScal
              acc.chan.chCellTag acc.chan.chCellGen acc.chan.chCellLru acc.chan.chCellMu0
              acc.chan.chCellMus hCW.chCellTagSize hCW.chCellGenSize hCW.chCellLruSize
              hCW.chCellMu0Size hCW.chCellMu0Finite hCW.chCellMusSize hCW.chCellMusFinite
            exact ⟨hRes.1, hRes.2.1, hRes.2.2.1, hRes.2.2.2.1, hRes.2.2.2.2.1, hRes.2.2.2.2.2.1,
              hRes.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.symm ▸ satIncU64_le _,
              hRes.2.2.2.2.2.2.2.symm ▸ satIncU64_mono hOldEvalLe⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hMiss := updateChanCellMiss_preserves w cell tag c.gen stepIdx c.evalSeen ctx prevScal
              acc.chan.chCellTag acc.chan.chCellGen acc.chan.chCellLru acc.chan.chCellMu0
              acc.chan.chCellMus hCW.chCellTagSize hCW.chCellGenSize hCW.chCellLruSize
              hCW.chCellMu0Size hCW.chCellMu0Finite hCW.chCellMusSize hCW.chCellMusFinite hOldBsF
            exact ⟨hMiss.1, hMiss.2.1, hMiss.2.2.1, hMiss.2.2.2.1, hMiss.2.2.2.2.1, hMiss.2.2.2.2.2.1,
              hMiss.2.2.2.2.2.2.1, hMiss.2.2.2.2.2.2.2.symm ▸ Nat.le_refl _,
              hMiss.2.2.2.2.2.2.2.symm ▸ Nat.le_trans hOldEvalLe (satIncU64_le _)⟩
        let zs := updateZStats cellOut.g64 ctx.lu64 ctx.om64
          { m := c.m, s2 := c.s2, s1 := c.s1, w2 := c.w2, z := c.z } cellOut.evalSeen
        have hZs := updateZStats_wf cellOut.g64 ctx.lu64 ctx.om64
          { m := c.m, s2 := c.s2, s1 := c.s1, w2 := c.w2, z := c.z } cellOut.evalSeen
        have hNewChanWf : Or2ChanInfo.WellFormed (satIncU64 stepIdx)
            { c with
              evalSeen := cellOut.evalSeen, m := zs.m, s2 := zs.s2, s1 := zs.s1,
              w2 := zs.w2, z := zs.z } :=
          ⟨hOldWf.1, hCellOut.2.2.2.2.2.2.2.2, hZs.1, hZs.2.1, hZs.2.2.1, hZs.2.2.2.1, hZs.2.2.2.2,
            fun hAd =>
              let hOk := hOldWf.2.2.2.2.2.2.2 hAd
              ⟨hOk.1, Nat.le_trans hOk.2 hCellOut.2.2.2.2.2.2.2.1⟩⟩
        refine ⟨{ hCW with
            chansSize := (setChan_size _ _ _).trans hCW.chansSize
            chansWf := or2ArrayAll_setChan hCW.chansWf slot hNewChanWf
            chCellTagSize := hCellOut.1
            chCellGenSize := hCellOut.2.1
            chCellLruSize := hCellOut.2.2.1
            chCellMu0Size := hCellOut.2.2.2.1
            chCellMu0Finite := hCellOut.2.2.2.2.1
            chCellMusSize := hCellOut.2.2.2.2.2.1
            chCellMusFinite := hCellOut.2.2.2.2.2.2.1 },
          (setBool_size _ _ _).trans hPP, ?_⟩
        intro s hs hUnseenS
        by_cases hEq : s = slot
        · subst hEq
          rw [getBool_setBool_self _ _ _ hSlotPP] at hUnseenS
          cases hUnseenS
        · rw [getBool_setBool_ne _ _ _ _ hEq] at hUnseenS
          rw [getChan_setChan_ne _ _ _ _ hEq]
          exact hUnseen s hs hUnseenS
      exact hStep _ _ _
  exact hEnd.1

private theorem insertTopKChanRec_preserves (chans : Array Or2ChanInfo) (arr : Array UInt16)
    (cand : UInt16) (zCand : Binary64) (P : UInt16 → Prop)
    (hArr : Or2ArrayAll P arr) (hCand : P cand) :
    ∀ (rem i : Nat) (out : Array UInt16) (ins : Bool),
      out.size ≤ kSingMax → Or2ArrayAll P out →
      (insertTopKChanRecCosted chans arr cand zCand rem i out ins).val.size ≤ kSingMax ∧
      Or2ArrayAll P (insertTopKChanRecCosted chans arr cand zCand rem i out ins).val
  | 0, _, out, _, hLe, hOut => by
    unfold insertTopKChanRecCosted; rw [CostedWith.op_val]; exact ⟨hLe, hOut⟩
  | rem + 1, i, out, ins, hLe, hOut => by
    unfold insertTopKChanRecCosted; rw [CostedWith.charge_val]
    split
    · rw [CostedWith.op_val]; exact ⟨hLe, hOut⟩
    · rename_i hNotGe
      split
      · rename_i hi
        have hCur : P (getU16 arr i) := by rw [getU16_of_lt hi]; exact hArr i hi
        dsimp only
        split
        · split
          · rw [CostedWith.op_val]
            exact ⟨by rw [Array.size_push]; omega, or2ArrayAll_push hOut hCand⟩
          · rename_i hNotGe1
            exact insertTopKChanRec_preserves chans arr cand zCand P hArr hCand rem (i + 1) _ true
              (by rw [Array.size_push]; omega)
              (or2ArrayAll_push (or2ArrayAll_push hOut hCand) hCur)
        · exact insertTopKChanRec_preserves chans arr cand zCand P hArr hCand rem (i + 1) _ ins
            (by rw [Array.size_push]; omega) (or2ArrayAll_push hOut hCur)
      · rw [CostedWith.op_val]
        split
        · exact ⟨by rw [Array.size_push]; omega, or2ArrayAll_push hOut hCand⟩
        · exact ⟨hLe, hOut⟩

private theorem selectTopKChans_preserves (chans : Array Or2ChanInfo) (rawAdm : Array UInt16)
    (P : UInt16 → Prop) (hRaw : Or2ArrayAll P rawAdm) :
    (selectTopKChansCosted chans rawAdm).val.size ≤ kSingMax ∧
    Or2ArrayAll P (selectTopKChansCosted chans rawAdm).val := by
  unfold selectTopKChansCosted
  refine or2FoldNatCosted_const_inv (fun top => top.size ≤ kSingMax ∧ Or2ArrayAll P top)
    rawAdm.size (Array.mkEmpty kSingMax) _ ⟨Nat.zero_le _, or2ArrayAll_empty⟩ ?_
  intro k top hk ⟨_, hTop⟩
  have hCand : P (getU16 rawAdm k) := by rw [getU16_of_lt hk]; exact hRaw k hk
  exact insertTopKChanRec_preserves chans top _ _ P hTop hCand (kSingMax + 1) 0
    (Array.mkEmpty kSingMax) false (Nat.zero_le _) or2ArrayAll_empty

theorem refreshAdmittedChans_preserves_wf (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (chan : Or2ChanBank) (hC : Or2ChanWellFormed w stepIdx chan) :
    Or2ChanWellFormed w stepIdx (refreshAdmittedChansCosted chan).val := by
  let nBound := min cMax chan.nChans.toNat
  have hBody : ∀ (tauCh64 : Binary64),
      let res1 := (or2FoldNatCosted nBound (chan.chans, Array.mkEmpty nBound) fun (curChans, rawAdm) s =>
        let c := getChan curChans s
        let adm := c.valid && decide (minEvalSeen ≤ c.evalSeen.toNat) && tauCh64.less c.z
        let chans' := setChan curChans s { c with admitted := adm }
        let raw' := if adm then rawAdm.push s.toUInt16 else rawAdm
        CostedWith.op .admitRefresh (chans', raw')).val
      Or2ChanWellFormed w stepIdx
        (CostedWith.ite (decide (res1.2.size ≤ kSingMax))
          (fun _ =>
            CostedWith.op .admitRefresh
              { chans := res1.1, chMap := chan.chMap, nChans := chan.nChans,
                chCellTag := chan.chCellTag, chCellGen := chan.chCellGen, chCellLru := chan.chCellLru,
                chCellMu0 := chan.chCellMu0, chCellMus := chan.chCellMus, admittedChans := res1.2 })
          (fun _ =>
            CostedWith.bind (selectTopKChansCosted res1.1 res1.2) fun topK =>
              CostedWith.bind
                (or2FoldNatCosted res1.2.size res1.1 fun curChans k =>
                  let sl := (getU16 res1.2 k).toNat
                  let c := getChan curChans sl
                  CostedWith.op .admitRefresh (setChan curChans sl { c with admitted := false }))
                fun chans2 =>
                  CostedWith.bind
                    (or2FoldNatCosted topK.size chans2 fun curChans k =>
                      let sl := (getU16 topK k).toNat
                      let c := getChan curChans sl
                      CostedWith.op .admitRefresh (setChan curChans sl { c with admitted := true }))
                    fun chans3 =>
                      CostedWith.op .admitRefresh
                        { chans := chans3, chMap := chan.chMap, nChans := chan.nChans,
                          chCellTag := chan.chCellTag, chCellGen := chan.chCellGen, chCellLru := chan.chCellLru,
                          chCellMu0 := chan.chCellMu0, chCellMus := chan.chCellMus, admittedChans := topK })).val := by
    intro tauCh64
    let Eligible : Array Or2ChanInfo → UInt16 → Prop := fun chs sl =>
      sl.toNat < cMax ∧
      (getChan chs sl.toNat).valid = true ∧
      minEvalSeen ≤ (getChan chs sl.toNat).evalSeen.toNat
    let LoopInv : Array Or2ChanInfo × Array UInt16 → Prop := fun (chs, raw) =>
      chs.size = cMax ∧
      Or2ArrayAll (Or2ChanInfo.WellFormed stepIdx) chs ∧
      Or2ArrayAll (Eligible chs) raw ∧
      (stepIdx.toNat < minEvalSeen → raw.size = 0)
    let res1 := (or2FoldNatCosted nBound (chan.chans, Array.mkEmpty nBound) fun (curChans, rawAdm) s =>
      let c := getChan curChans s
      let adm := c.valid && decide (minEvalSeen ≤ c.evalSeen.toNat) && tauCh64.less c.z
      let chans' := setChan curChans s { c with admitted := adm }
      let raw' := if adm then rawAdm.push s.toUInt16 else rawAdm
      CostedWith.op .admitRefresh (chans', raw')).val
    have hPresElig : ∀ (chs : Array Or2ChanInfo) (s : Nat) (b : Bool), chs.size = cMax →
        ∀ sl, Eligible chs sl → Eligible (setChan chs s { getChan chs s with admitted := b }) sl := by
      intro chs s b hSz sl ⟨hLt, hV, hEv⟩
      dsimp only [Eligible]
      by_cases hEq : sl.toNat = s
      · have hsSz : s < chs.size := by rw [hSz, ← hEq]; exact hLt
        rw [hEq, getChan_setChan_self chs s _ hsSz]
        exact ⟨by rwa [← hEq], by rwa [← hEq], by rwa [← hEq]⟩
      · rw [getChan_setChan_ne chs s sl.toNat _ hEq]
        exact ⟨hLt, hV, hEv⟩
    have hLoop : LoopInv res1 := by
      refine or2FoldNatCosted_const_inv LoopInv nBound (chan.chans, Array.mkEmpty nBound) _
        ⟨hC.chansSize, hC.chansWf, or2ArrayAll_empty, fun _ => rfl⟩ ?_
      intro s ⟨chs, raw⟩ hs ⟨hSz, hWf, hRaw, hIdle⟩
      rw [CostedWith.op_val]
      have hsCMax : s < cMax := Nat.lt_of_lt_of_le hs (Nat.min_le_left _ _)
      have hsSz : s < chs.size := by rw [hSz]; exact hsCMax
      let c := getChan chs s
      let adm := c.valid && decide (minEvalSeen ≤ c.evalSeen.toNat) && tauCh64.less c.z
      have hOldWf := getChan_prop hWf (chanInfo_empty_wf stepIdx) s
      have hNewWf : Or2ChanInfo.WellFormed stepIdx { c with admitted := adm } := by
        refine ⟨hOldWf.1, hOldWf.2.1, hOldWf.2.2.1, hOldWf.2.2.2.1, hOldWf.2.2.2.2.1,
          hOldWf.2.2.2.2.2.1, hOldWf.2.2.2.2.2.2.1, fun hAd => ?_⟩
        dsimp only [adm] at hAd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hAd
        exact hAd.1
      refine ⟨(setChan_size _ _ _).trans hSz, or2ArrayAll_setChan hWf s hNewWf, ?_, ?_⟩
      · split
        · rename_i hAdm
          have hS16 : s.toUInt16.toNat = s := by
            rw [Nat.toUInt16_eq, UInt16.toNat_ofNat']; unfold cMax at hsCMax; omega
          apply or2ArrayAll_push (or2ArrayAll_mono hRaw (hPresElig chs s adm hSz))
          have hAdm' : c.valid = true ∧ minEvalSeen ≤ c.evalSeen.toNat := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hAdm
            exact hAdm.1
          refine ⟨by rw [hS16]; exact hsCMax, ?_, ?_⟩ <;>
            (rw [hS16, getChan_setChan_self chs s _ hsSz]; first | exact hAdm'.1 | exact hAdm'.2)
        · exact or2ArrayAll_mono hRaw (hPresElig chs s adm hSz)
      · intro hLtStep
        have hEvalLt : c.evalSeen.toNat < minEvalSeen := Nat.lt_of_le_of_lt hOldWf.2.1 hLtStep
        have hAdmF : adm = false := by
          dsimp only [adm]
          simp only [decide_eq_false (Nat.not_le.mpr hEvalLt), Bool.and_false, Bool.false_and]
        change (if adm = true then raw.push s.toUInt16 else raw).size = 0
        rw [hAdmF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hIdle hLtStep
    rcases hLoop with ⟨hSz1, hWf1, hRaw1, hIdle1⟩
    dsimp only
    rw [CostedWith.ite_val]
    split
    · rename_i hLeDec
      rw [CostedWith.op_val]
      exact { hC with
        chansSize := hSz1, chansWf := hWf1,
        admittedChansLe := of_decide_eq_true hLeDec,
        admittedChansValid := or2ArrayAll_mono hRaw1 (fun _ hx => hx.1),
        admittedChansIdle := hIdle1 }
    · rename_i hNotLe
      simp only [or2CostedBind_val, CostedWith.op_val]
      have hTop := selectTopKChans_preserves res1.1 res1.2 (Eligible res1.1) hRaw1
      let topK := (selectTopKChansCosted res1.1 res1.2).val
      let ch2 := (or2FoldNatCosted res1.2.size res1.1 fun curChans k =>
        let sl := (getU16 res1.2 k).toNat
        let c := getChan curChans sl
        CostedWith.op .admitRefresh (setChan curChans sl { c with admitted := false })).val
      have hClear : ch2.size = cMax ∧ Or2ArrayAll (Or2ChanInfo.WellFormed stepIdx) ch2 ∧
          Or2ArrayAll (Eligible ch2) topK := by
        refine or2FoldNatCosted_const_inv
          (fun ch => ch.size = cMax ∧ Or2ArrayAll (Or2ChanInfo.WellFormed stepIdx) ch ∧
            Or2ArrayAll (Eligible ch) topK)
          res1.2.size res1.1 _ ⟨hSz1, hWf1, hTop.2⟩ ?_
        intro k ch _ ⟨hS, hW, hE⟩
        rw [CostedWith.op_val]
        let sl := (getU16 res1.2 k).toNat
        have hOld := getChan_prop hW (chanInfo_empty_wf stepIdx) sl
        have hNew : Or2ChanInfo.WellFormed stepIdx { getChan ch sl with admitted := false } :=
          ⟨hOld.1, hOld.2.1, hOld.2.2.1, hOld.2.2.2.1, hOld.2.2.2.2.1, hOld.2.2.2.2.2.1,
            hOld.2.2.2.2.2.2.1, fun h => by cases h⟩
        exact ⟨(setChan_size _ _ _).trans hS, or2ArrayAll_setChan hW sl hNew,
          or2ArrayAll_mono hE (hPresElig ch sl false hS)⟩
      let ch3 := (or2FoldNatCosted topK.size ch2 fun curChans k =>
        let sl := (getU16 topK k).toNat
        let c := getChan curChans sl
        CostedWith.op .admitRefresh (setChan curChans sl { c with admitted := true })).val
      have hSet : ch3.size = cMax ∧ Or2ArrayAll (Or2ChanInfo.WellFormed stepIdx) ch3 ∧
          Or2ArrayAll (Eligible ch3) topK := by
        refine or2FoldNatCosted_const_inv
          (fun ch => ch.size = cMax ∧ Or2ArrayAll (Or2ChanInfo.WellFormed stepIdx) ch ∧
            Or2ArrayAll (Eligible ch) topK)
          topK.size ch2 _ hClear ?_
        intro k ch hk ⟨hS, hW, hE⟩
        rw [CostedWith.op_val]
        have hEligK := hE k hk
        let sl := (getU16 topK k).toNat
        have hOld := getChan_prop hW (chanInfo_empty_wf stepIdx) sl
        have hNew : Or2ChanInfo.WellFormed stepIdx { getChan ch sl with admitted := true } :=
          ⟨hOld.1, hOld.2.1, hOld.2.2.1, hOld.2.2.2.1, hOld.2.2.2.2.1, hOld.2.2.2.2.2.1,
            hOld.2.2.2.2.2.2.1, fun _ => by
              have hGetK := getU16_of_lt hk
              dsimp only [sl]; rw [hGetK]; exact ⟨hEligK.2.1, hEligK.2.2⟩⟩
        exact ⟨(setChan_size _ _ _).trans hS, or2ArrayAll_setChan hW sl hNew,
          or2ArrayAll_mono hE (hPresElig ch sl true hS)⟩
      have hIdleTop : stepIdx.toNat < minEvalSeen → topK.size = 0 := by
        intro hLt
        have hRawZ := hIdle1 hLt
        have hNotLe' : ¬ res1.2.size ≤ kSingMax := fun h => hNotLe (decide_eq_true h)
        rw [hRawZ] at hNotLe'
        exact absurd (Nat.zero_le _) hNotLe'
      exact { hC with
        chansSize := hSet.1, chansWf := hSet.2.1,
        admittedChansLe := hTop.1,
        admittedChansValid := or2ArrayAll_mono hTop.2 (fun _ hx => hx.1),
        admittedChansIdle := hIdleTop }
  unfold refreshAdmittedChansCosted
  rw [or2CostedBind_val]
  exact hBody _


end Acorn.Or2
