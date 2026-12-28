module

public import AcornPrimitives.CsluOr2Or3Step
public import AcornVerif.Or2WellFormed
public import AcornVerif.CsluWellFormed

public section

namespace Acorn.Or3

open Acorn.R2A2Cap
open Acorn.Or2

theorem or3ArrayAll_setU8 {P : UInt8 → Prop} {arr : Array UInt8} (h : Or2ArrayAll P arr)
    (idx : Nat) {v : UInt8} (hv : P v) : Or2ArrayAll P (setU8 arr idx v) := by
  unfold setU8
  split
  · rename_i hIdx
    intro i hi
    rw [Array.size_set] at hi
    by_cases hEq : i = idx
    · subst hEq; rw [Array.getElem_set_self]; exact hv
    · rw [Array.getElem_set_ne hIdx hi (Ne.symm hEq)]; exact h i hi
  · exact h

theorem or3ArrayAll_setB64 {P : Binary64 → Prop} {arr : Array Binary64} (h : Or2ArrayAll P arr)
    (idx : Nat) {v : Binary64} (hv : P v) : Or2ArrayAll P (setB64 arr idx v) := by
  unfold setB64
  split
  · rename_i hIdx
    intro i hi
    rw [Array.size_set] at hi
    by_cases hEq : i = idx
    · subst hEq; rw [Array.getElem_set_self]; exact hv
    · rw [Array.getElem_set_ne hIdx hi (Ne.symm hEq)]; exact h i hi
  · exact h

theorem or3ArrayAll_setCtrlChan {P : Or3CtrlChan → Prop} {arr : Array Or3CtrlChan}
    (h : Or2ArrayAll P arr) (idx : Nat) {v : Or3CtrlChan} (hv : P v) :
    Or2ArrayAll P (setCtrlChan arr idx v) := by
  unfold setCtrlChan
  split
  · rename_i hIdx
    intro i hi
    rw [Array.size_set] at hi
    by_cases hEq : i = idx
    · subst hEq; rw [Array.getElem_set_self]; exact hv
    · rw [Array.getElem_set_ne hIdx hi (Ne.symm hEq)]; exact h i hi
  · exact h

theorem or3ArrayAll_setInEdge {P : Or3InEdge → Prop} {arr : Array Or3InEdge}
    (h : Or2ArrayAll P arr) (idx : Nat) {v : Or3InEdge} (hv : P v) :
    Or2ArrayAll P (setInEdge arr idx v) := by
  unfold setInEdge
  split
  · rename_i hIdx
    intro i hi
    rw [Array.size_set] at hi
    by_cases hEq : i = idx
    · subst hEq; rw [Array.getElem_set_self]; exact hv
    · rw [Array.getElem_set_ne hIdx hi (Ne.symm hEq)]; exact h i hi
  · exact h

theorem getCtrlChan_prop {P : Or3CtrlChan → Prop} {arr : Array Or3CtrlChan}
    (h : Or2ArrayAll P arr) (hEmpty : P Or3CtrlChan.empty) (idx : Nat) :
    P (getCtrlChan arr idx) := by
  unfold getCtrlChan; split; · exact h idx ‹_›
  · exact hEmpty

theorem getU16_prop {P : UInt16 → Prop} {arr : Array UInt16}
    (h : Or2ArrayAll P arr) (hZero : P 0) (idx : Nat) : P (getU16 arr idx) := by
  unfold getU16; split; · exact h idx ‹_›
  · exact hZero

theorem getU8_prop {P : UInt8 → Prop} {arr : Array UInt8}
    (h : Or2ArrayAll P arr) (hZero : P 0) (idx : Nat) : P (getU8 arr idx) := by
  unfold getU8; split; · exact h idx ‹_›
  · exact hZero

theorem or3FoldNatRecCosted_inv {α : Type} (P : Nat → α → Prop)
    (f : α → Nat → CostedWith Or3Site α) :
    ∀ (rem i : Nat) (acc : α), P i acc →
      (∀ k a, i ≤ k → k < i + rem → P k a → P (k + 1) (f a k).val) →
      P (i + rem) (or3FoldNatRecCosted rem i acc f).val
  | 0, i, acc, h0, _ => by
    unfold or3FoldNatRecCosted
    simpa only [CostedWith.op_val, Nat.add_zero] using h0
  | rem + 1, i, acc, h0, hStep => by
    unfold or3FoldNatRecCosted
    rw [CostedWith.charge_val, or3CostedBind_val]
    have h1 : P (i + 1) (f acc i).val := hStep i acc (Nat.le_refl _) (by omega) h0
    have hRec := or3FoldNatRecCosted_inv P f rem (i + 1) (f acc i).val h1
      (fun k a hk1 hk2 ha => hStep k a (by omega) (by omega) ha)
    have hEq : i + 1 + rem = i + (rem + 1) := by omega
    rwa [hEq] at hRec

theorem or3FoldNatCosted_inv {α : Type} (P : Nat → α → Prop) (n : Nat) (init : α)
    (f : α → Nat → CostedWith Or3Site α) (h0 : P 0 init)
    (hStep : ∀ k a, k < n → P k a → P (k + 1) (f a k).val) :
    P n (or3FoldNatCosted n init f).val := by
  unfold or3FoldNatCosted
  have h := or3FoldNatRecCosted_inv P f n 0 init h0 (fun k a _ hk ha => hStep k a (by omega) ha)
  simpa only [Nat.zero_add] using h

theorem or3FoldNatCosted_const_inv {α : Type} (P : α → Prop) (n : Nat) (init : α)
    (f : α → Nat → CostedWith Or3Site α) (h0 : P init)
    (hStep : ∀ k a, k < n → P a → P (f a k).val) :
    P (or3FoldNatCosted n init f).val :=
  or3FoldNatCosted_inv (fun _ a => P a) n init f h0 hStep

theorem or3One32_nonneg : Nonneg32 Binary32.one := by unfold Nonneg32; decide
theorem or3EtaLin_nonneg : Nonneg32 or3EtaLin := by unfold Nonneg32 or3EtaLin; decide
theorem or3ProjectWeight_finite (x : Binary32) : (x.project or3WeightBound).Finite := by
  let iv : Interval32 := ⟨or3WeightBound.negate, or3WeightBound, by decide, by decide, by decide⟩
  let sym : Symmetric32 := ⟨iv, rfl, by decide⟩
  exact (sym.symmetric_project_contains x).1

theorem satIncU64_bound {x stepIdx : UInt64} (hStep : stepIdx ≠ 0)
    (h : x.toNat ≤ stepIdx.toNat - 1 ∨ stepIdx = or2U64Max) :
    (satIncU64 x).toNat ≤ (satIncU64 stepIdx).toNat - 1 ∨ satIncU64 stepIdx = or2U64Max := by
  rcases h with hLe | hMax
  · by_cases hS : stepIdx == or2U64Max
    · right
      unfold satIncU64
      simp only [hS, ↓reduceIte]
      exact beq_iff_eq.mp hS
    · left
      have hSNe : stepIdx.toNat ≠ or2U64Max.toNat := fun heq =>
        hS (beq_iff_eq.mpr (UInt64.toNat_inj.mp heq))
      have hStepPos : 0 < stepIdx.toNat := by
        by_cases h0 : 0 < stepIdx.toNat
        · exact h0
        · exfalso
          apply hStep
          apply UInt64.toNat_inj.mp
          change stepIdx.toNat = 0
          omega
      have hMaxVal : or2U64Max.toNat = 2 ^ 64 - 1 := by decide
      have hSLt : stepIdx.toNat < 2 ^ 64 - 1 := by
        have := stepIdx.toNat_lt; omega
      have hXLt : x.toNat < 2 ^ 64 - 1 := by omega
      have hXNe : (x == or2U64Max) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq; rw [heq] at hXLt; omega
      have hSatS : (satIncU64 stepIdx).toNat = stepIdx.toNat + 1 := by
        unfold satIncU64
        simp only [hS, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_one]
        omega
      have hSatX : (satIncU64 x).toNat = x.toNat + 1 := by
        unfold satIncU64
        simp only [hXNe, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_one]
        omega
      omega
  · right
    rw [hMax]
    unfold satIncU64
    simp only [beq_self_eq_true, ↓reduceIte]

theorem ctrlChan_empty_wf (stepIdx : UInt64) :
    Or3CtrlChan.WellFormed stepIdx Or3CtrlChan.empty := by
  unfold Or3CtrlChan.WellFormed Or3CtrlChan.empty
  refine ⟨by decide, Or.inl (Nat.zero_le _), or2Zero64_nonneg, or2Zero64_nonneg,
    (fun h => by cases h), Or.inl (Nat.zero_le _), or2Zero64_finite, Or.inl (Nat.zero_le _),
    or2Zero64_finite, or2Zero64_nonneg, or2Zero64_nonneg, or2Zero64_nonneg, or2Zero64_finite,
    (fun h => by cases h), (fun h => by cases h)⟩

theorem ctrlChan_wf_mono {s1 s2 : UInt64} {c : Or3CtrlChan}
    (hLe : s1.toNat ≤ s2.toNat) (h : Or3CtrlChan.WellFormed s1 c) :
    Or3CtrlChan.WellFormed s2 c := by
  have hStep : ∀ x : UInt64,
      (x.toNat ≤ s1.toNat - 1 ∨ s1 = or2U64Max) →
      (x.toNat ≤ s2.toNat - 1 ∨ s2 = or2U64Max) := by
    intro x hx
    rcases hx with h1 | hMax
    · exact Or.inl (by omega)
    · right
      have hM : or2U64Max.toNat = 2 ^ 64 - 1 := by decide
      rw [hMax] at hLe
      apply UInt64.toNat_inj.mp
      have := s2.toNat_lt
      omega
  exact ⟨h.1, hStep _ h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hStep _ h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, hStep _ h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem discover_wf_mono {w : Acorn.Wire.WireInterface} {s1 s2 : UInt64} {d : Or3DiscoverState}
    (hLe : s1.toNat ≤ s2.toNat) (h : Or3DiscoverWellFormed w s1 d) :
    Or3DiscoverWellFormed w s2 d where
  ctrlSize := h.ctrlSize
  ctrlWf := or2ArrayAll_mono h.ctrlWf (fun _ hc => ctrlChan_wf_mono hLe hc)
  evtOSize := h.evtOSize
  evtONonneg := h.evtONonneg
  evtESize := h.evtESize
  evtENonneg := h.evtENonneg
  evtGenSize := h.evtGenSize
  prevPolicyPiSize := h.prevPolicyPiSize
  prevPolicyPiNonneg := h.prevPolicyPiNonneg
  trTagSize := h.trTagSize
  trGenSize := h.trGenSize
  trPredSize := h.trPredSize
  trLruSize := h.trLruSize
  naTagSize := h.naTagSize
  naGenSize := h.naGenSize
  naPredSize := h.naPredSize
  naLruSize := h.naLruSize
  ctrlChansLe := h.ctrlChansLe
  ctrlChansValid := h.ctrlChansValid
  ctrlChansIdle := fun hS2 => h.ctrlChansIdle (Nat.le_trans hLe hS2)
  activeHashIdle := fun hS2 => h.activeHashIdle (Nat.le_trans hLe hS2)

theorem nodes_wf_mono {w : Acorn.Wire.WireInterface} {s1 s2 : UInt64} {n : Or3GraphNodes}
    (hLe : s1.toNat ≤ s2.toNat) (h : Or3NodesWellFormed w s1 n) :
    Or3NodesWellFormed w s2 n where
  graphGenNe := h.graphGenNe
  compositeIdle := fun hS2 => h.compositeIdle (Nat.le_trans hLe hS2)
  graphDetHitNonneg := h.graphDetHitNonneg
  nodeKeySize := h.nodeKeySize
  nodeGenSize := h.nodeGenSize
  nodeLruSize := h.nodeLruSize
  nodeVExpSize := h.nodeVExpSize
  nodeVExpNonneg := h.nodeVExpNonneg
  nodeRVarSize := h.nodeRVarSize
  nodeRVarNonneg := h.nodeRVarNonneg
  nodeInQSize := h.nodeInQSize
  nodeInQValid := h.nodeInQValid
  nodeInHeadSize := h.nodeInHeadSize
  nodeInHeadValid := h.nodeInHeadValid
  inEdgesSize := h.inEdgesSize
  inEdgesWf := h.inEdgesWf

theorem or3InitDiscover_wellFormed (w : Acorn.Wire.WireInterface) :
    Or3DiscoverWellFormed w 0 (or3InitDiscoverCosted (Or3Config.forWire w)).val := by
  unfold or3InitDiscoverCosted Or3Config.forWire
  simp only [or3CostedBind_val, or3ReplicateArrayCosted_val, CostedWith.op_val]
  exact
    { ctrlSize := Array.size_replicate
      ctrlWf := or2ArrayAll_replicate _ (ctrlChan_empty_wf 0)
      evtOSize := Array.size_replicate
      evtONonneg := or2ArrayAll_replicate _ or2Zero64_nonneg
      evtESize := Array.size_replicate
      evtENonneg := or2ArrayAll_replicate _ or2Zero64_nonneg
      evtGenSize := Array.size_replicate
      prevPolicyPiSize := Array.size_replicate
      prevPolicyPiNonneg := or2ArrayAll_replicate _ (or2AdmitNonneg64_nonneg _)
      trTagSize := Array.size_replicate
      trGenSize := Array.size_replicate
      trPredSize := Array.size_replicate
      trLruSize := Array.size_replicate
      naTagSize := Array.size_replicate
      naGenSize := Array.size_replicate
      naPredSize := Array.size_replicate
      naLruSize := Array.size_replicate
      ctrlChansLe := Nat.zero_le _
      ctrlChansValid := or2ArrayAll_emptyLit
      ctrlChansIdle := fun _ => rfl
      activeHashIdle := fun _ => rfl }

theorem or3InitNodes_wellFormed (w : Acorn.Wire.WireInterface) :
    Or3NodesWellFormed w 0 (or3InitNodesCosted (Or3Config.forWire w)).val := by
  have hNsPos : 0 < nStatesFor w.iface.maxActions.word.toNat :=
    nStatesFor_pos w.iface.maxActions.word.toNat
  have hActPos : 0 < w.iface.maxActions.word.toNat := w.iface.maxActions.positive
  unfold or3InitNodesCosted Or3Config.forWire
  simp only [or3CostedBind_val, or3ReplicateArrayCosted_val, CostedWith.op_val]
  exact
    { graphGenNe := by dsimp only; decide
      compositeIdle := fun _ => rfl
      graphDetHitNonneg := or3One32_nonneg
      nodeKeySize := Array.size_replicate
      nodeGenSize := Array.size_replicate
      nodeLruSize := Array.size_replicate
      nodeVExpSize := Array.size_replicate
      nodeVExpNonneg := or2ArrayAll_replicate _ or2Zero32_nonneg
      nodeRVarSize := Array.size_replicate
      nodeRVarNonneg := or2ArrayAll_replicate _ or2Zero32_nonneg
      nodeInQSize := Array.size_replicate
      nodeInQValid := or2ArrayAll_replicate _ (by decide)
      nodeInHeadSize := Array.size_replicate
      nodeInHeadValid := or2ArrayAll_replicate _ (by unfold inDeg; decide)
      inEdgesSize := Array.size_replicate
      inEdgesWf := or2ArrayAll_replicate _ ⟨hNsPos, hActPos⟩ }

theorem or3InitEdges_wellFormed (w : Acorn.Wire.WireInterface) :
    Or3EdgesWellFormed w (or3InitEdgesCosted (Or3Config.forWire w)).val := by
  have hNsPos : 0 < nStatesFor w.iface.maxActions.word.toNat :=
    nStatesFor_pos w.iface.maxActions.word.toNat
  unfold or3InitEdgesCosted Or3Config.forWire
  simp only [or3CostedBind_val, or3ReplicateArrayCosted_val, CostedWith.op_val]
  exact
    { edgeNextSize := Array.size_replicate
      edgeNextValid := or2ArrayAll_replicate _ hNsPos
      edgeNextGenSize := Array.size_replicate
      edgeHasNextSize := Array.size_replicate
      edgeHasNextValid := or2ArrayAll_replicate _ (by decide)
      edgeDetProbSize := Array.size_replicate
      edgeDetProbNonneg := or2ArrayAll_replicate _ or2Zero32_nonneg
      edgeVisitsSize := Array.size_replicate
      edgeVisitsValid := or2ArrayAll_replicate _ (by decide)
      edgeLastStepSize := Array.size_replicate
      edgeR0Size := Array.size_replicate
      edgeR0Finite := or2ArrayAll_replicate _ or2Zero32_finite
      edgeRVarSize := Array.size_replicate
      edgeRVarNonneg := or2ArrayAll_replicate _ or2Zero32_nonneg
      edgeQ0Size := Array.size_replicate
      edgeQ0Finite := or2ArrayAll_replicate _ or2Zero32_finite
      edgeRsSize := Array.size_replicate
      edgeRsFinite := or2ArrayAll_replicate _ or2Zero32_finite
      edgeQsSize := Array.size_replicate
      edgeQsFinite := or2ArrayAll_replicate _ or2Zero32_finite }

theorem or3InitFifo_wellFormed (w : Acorn.Wire.WireInterface) :
    Or3FifoWellFormed w (or3InitFifoCosted (Or3Config.forWire w)).val := by
  have hNsPos : 0 < nStatesFor w.iface.maxActions.word.toNat :=
    nStatesFor_pos w.iface.maxActions.word.toNat
  have hActPos : 0 < w.iface.maxActions.word.toNat := w.iface.maxActions.positive
  unfold or3InitFifoCosted Or3Config.forWire
  simp only [or3CostedBind_val, or3ReplicateArrayCosted_val, CostedWith.op_val]
  exact
    { fifoQSize := Array.size_replicate
      fifoQValid := or2ArrayAll_replicate _ hNsPos
      fifoHeadLt := by dsimp only; unfold qCap; decide
      fifoTailLt := by dsimp only; unfold qCap; decide
      fifoCountLe := by dsimp only; unfold qCap; decide
      prevNodeLt := hNsPos
      prevActLt := hActPos
      hasPrevIdle := fun _ => rfl
      prevScalSize := Array.size_replicate
      prevScalFinite := or2ArrayAll_replicate _ or2Zero32_finite }

theorem or3Init_wellFormed (w : Acorn.Wire.WireInterface) :
    Or3WellFormed w (or3Init w) := by
  unfold or3Init or3InitCosted
  simp only [or3CostedBind_val, CostedWith.op_val]
  have hStep : (or3InitFifoCosted (Or3Config.forWire w)).val.stepIdx = 0 := by
    unfold or3InitFifoCosted
    simp only [or3CostedBind_val, or3ReplicateArrayCosted_val, CostedWith.op_val]
  refine ⟨?_, ?_, or3InitEdges_wellFormed w, or3InitFifo_wellFormed w⟩
  · rw [hStep]; exact or3InitDiscover_wellFormed w
  · rw [hStep]; exact or3InitNodes_wellFormed w

theorem resetGraph_restores_invariants (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (nodes : Or3GraphNodes) (edges : Or3GraphEdges) (fifo : Or3FifoAndPrev)
    (hN : Or3NodesWellFormed w stepIdx nodes)
    (hE : Or3EdgesWellFormed w edges)
    (hF : Or3FifoWellFormed w fifo) :
    let rst := (resetGraphCosted (Or3Config.forWire w) nodes edges fifo).val
    Or3NodesWellFormed w stepIdx rst.nodes ∧
    Or3EdgesWellFormed w rst.edges ∧
    Or3FifoWellFormed w rst.fifo ∧
    rst.nodes.graphGen ≠ 0 ∧
    (∀ i (hi : i < rst.nodes.nodeGen.size), rst.nodes.nodeGen[i]'hi < rst.nodes.graphGen) ∧
    rst.fifo.fifoCount = 0 ∧
    (∀ i (hi : i < rst.nodes.nodeInQ.size), rst.nodes.nodeInQ[i]'hi = 0) ∧
    rst.fifo.hasPrevNode = false ∧
    rst.nodes.confirmedCtrlEvents = 0 ∧
    rst.nodes.compositeControllable = false ∧
    rst.nodes.graphDetHit = Binary32.one ∧
    rst.nodes.graphDetSeen = 0 ∧
    rst.nodes.diagNodeEvictions = 0 ∧
    rst.fifo.stepIdx = fifo.stepIdx := by
  dsimp only
  let ns := nStatesFor w.iface.maxActions.word.toNat
  have hNsPos : 0 < ns := nStatesFor_pos w.iface.maxActions.word.toNat
  have hActPos : 0 < w.iface.maxActions.word.toNat := w.iface.maxActions.positive
  have hScan :
      let scan := (or3FoldNatCosted ns (ResetScanAcc.mk nodes.graphGen nodes.nodeInQ) fun acc i =>
        let g := getU32 nodes.nodeGen i
        let maxG' := if acc.maxG < g then g else acc.maxG
        CostedWith.op .graphReset { maxG := maxG', nodeInQ := setU8 acc.nodeInQ i 0 }).val
      scan.nodeInQ.size = ns ∧
      (∀ i (hi : i < scan.nodeInQ.size), scan.nodeInQ[i]'hi = 0) ∧
      (∀ i (hi : i < nodes.nodeGen.size), nodes.nodeGen[i]'hi ≤ scan.maxG) := by
    have hInv := or3FoldNatCosted_inv
      (fun k (acc : ResetScanAcc) =>
        acc.nodeInQ.size = ns ∧
        (∀ j (hj : j < k) (hSz : j < acc.nodeInQ.size), acc.nodeInQ[j]'hSz = 0) ∧
        (∀ j (hj : j < k) (hSz : j < nodes.nodeGen.size), nodes.nodeGen[j]'hSz ≤ acc.maxG))
      ns (ResetScanAcc.mk nodes.graphGen nodes.nodeInQ)
      (fun acc i =>
        let g := getU32 nodes.nodeGen i
        let maxG' := if acc.maxG < g then g else acc.maxG
        CostedWith.op .graphReset { maxG := maxG', nodeInQ := setU8 acc.nodeInQ i 0 })
      ⟨hN.nodeInQSize, fun _ hj => absurd hj (Nat.not_lt_zero _),
        fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
      (fun k acc hk ⟨hSz, hInQ, hMax⟩ => by
        rw [CostedWith.op_val]
        refine ⟨(setU8_size _ _ _).trans hSz, ?_, ?_⟩
        · intro j hj hJSz
          have hKSz : k < acc.nodeInQ.size := by omega
          unfold setU8
          simp only [hKSz, ↓reduceDIte]
          by_cases hEq : j = k
          · subst hEq; rw [Array.getElem_set_self]
          · rw [Array.getElem_set_ne hKSz _ (Ne.symm hEq)]
            exact hInQ j (by omega) (by rw [setU8_size] at hJSz; exact hJSz)
        · intro j hj hJSz
          by_cases hEq : j = k
          · subst hEq
            have hGet : getU32 nodes.nodeGen j = nodes.nodeGen[j]'hJSz := by
              unfold getU32; simp only [hJSz, ↓reduceDIte]
            rw [hGet]
            split
            · exact UInt32.le_refl _
            · rename_i hNot
              exact UInt32.le_iff_toNat_le.mpr
                (Nat.le_of_not_lt (fun hLt => hNot (UInt32.lt_iff_toNat_lt.mpr hLt)))
          · have hPrev := hMax j (by omega) hJSz
            split
            · rename_i hLt
              exact UInt32.le_trans hPrev (UInt32.le_of_lt hLt)
            · exact hPrev)
    refine ⟨hInv.1, fun i hi => hInv.2.1 i (by omega) hi, fun i hi => hInv.2.2 i (by
      have := hN.nodeGenSize; omega) hi⟩
  unfold resetGraphCosted Or3Config.forWire
  rw [or3CostedBind_val, CostedWith.ite_val]
  dsimp only
  have hFifoWf : Or3FifoWellFormed w
      { stepIdx := fifo.stepIdx, fifoQ := fifo.fifoQ, fifoHead := 0, fifoTail := 0, fifoCount := 0,
        hasPrevNode := false, prevNode := fifo.prevNode, prevNodeGen := fifo.prevNodeGen,
        prevActPlan := fifo.prevActPlan, prevScalBuf := fifo.prevScalBuf } :=
    { fifoQSize := hF.fifoQSize
      fifoQValid := hF.fifoQValid
      fifoHeadLt := by dsimp only; unfold qCap; decide
      fifoTailLt := by dsimp only; unfold qCap; decide
      fifoCountLe := by dsimp only; unfold qCap; decide
      prevNodeLt := hF.prevNodeLt
      prevActLt := hF.prevActLt
      hasPrevIdle := fun _ => rfl
      prevScalSize := hF.prevScalSize
      prevScalFinite := hF.prevScalFinite }
  have hInQValid : Or2ArrayAll (fun x : UInt8 => x.toNat ≤ 1)
      (or3FoldNatCosted ns (ResetScanAcc.mk nodes.graphGen nodes.nodeInQ) fun acc i =>
        let g := getU32 nodes.nodeGen i
        let maxG' := if acc.maxG < g then g else acc.maxG
        CostedWith.op .graphReset { maxG := maxG', nodeInQ := setU8 acc.nodeInQ i 0 }).val.nodeInQ := by
    intro i hi
    rw [hScan.2.1 i hi]
    decide
  split
  · rw [or3CostedBind_val, or3CostedBind_val, or3CostedBind_val, or3CostedBind_val,
      or3ReplicateArrayCosted_val, or3ReplicateArrayCosted_val, or3ReplicateArrayCosted_val,
      or3ReplicateArrayCosted_val, CostedWith.op_val]
    refine ⟨?_, ?_, hFifoWf, (by dsimp only; decide), ?_, rfl, hScan.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact
        { graphGenNe := by dsimp only; decide
          compositeIdle := fun _ => rfl
          graphDetHitNonneg := or3One32_nonneg
          nodeKeySize := hN.nodeKeySize
          nodeGenSize := Array.size_replicate
          nodeLruSize := hN.nodeLruSize
          nodeVExpSize := hN.nodeVExpSize
          nodeVExpNonneg := hN.nodeVExpNonneg
          nodeRVarSize := hN.nodeRVarSize
          nodeRVarNonneg := hN.nodeRVarNonneg
          nodeInQSize := hScan.1
          nodeInQValid := hInQValid
          nodeInHeadSize := hN.nodeInHeadSize
          nodeInHeadValid := hN.nodeInHeadValid
          inEdgesSize := Array.size_replicate
          inEdgesWf := or2ArrayAll_replicate _ ⟨hNsPos, hActPos⟩ }
    · exact
        { hE with
          edgeNextGenSize := Array.size_replicate
          edgeHasNextSize := Array.size_replicate
          edgeHasNextValid := or2ArrayAll_replicate _ (by decide) }
    · intro i hi
      dsimp only
      rw [Array.getElem_replicate]
      decide
  · rename_i hNotMax
    rw [CostedWith.op_val]
    let scan := (or3FoldNatCosted ns (ResetScanAcc.mk nodes.graphGen nodes.nodeInQ) fun acc i =>
      let g := getU32 nodes.nodeGen i
      let maxG' := if acc.maxG < g then g else acc.maxG
      CostedWith.op .graphReset { maxG := maxG', nodeInQ := setU8 acc.nodeInQ i 0 }).val
    have hMaxLt : scan.maxG.toNat < 2 ^ 32 - 1 := by
      have hNe : scan.maxG ≠ or2U32Max := fun heq => hNotMax (beq_iff_eq.mpr heq)
      have hM : or2U32Max.toNat = 2 ^ 32 - 1 := by decide
      have hNeNat : scan.maxG.toNat ≠ 2 ^ 32 - 1 := fun heq =>
        hNe (UInt32.toNat_inj.mp (by omega))
      have := scan.maxG.toNat_lt
      omega
    have hAddToNat : (scan.maxG + 1).toNat = scan.maxG.toNat + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_one]
      omega
    have hGenNe : scan.maxG + 1 ≠ 0 := by
      intro h0
      have h0n := congrArg UInt32.toNat h0
      rw [hAddToNat] at h0n
      change scan.maxG.toNat + 1 = 0 at h0n
      omega
    refine ⟨?_, hE, hFifoWf, hGenNe, ?_, rfl, hScan.2.1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact
        { hN with
          graphGenNe := hGenNe
          compositeIdle := fun _ => rfl
          graphDetHitNonneg := or3One32_nonneg
          nodeInQSize := hScan.1
          nodeInQValid := hInQValid }
    · intro i hi
      dsimp only
      have hLe := hScan.2.2 i hi
      dsimp only at hLe
      rw [UInt32.le_iff_toNat_le] at hLe
      rw [UInt32.lt_iff_toNat_lt]
      change (nodes.nodeGen[i]'hi).toNat < (scan.maxG + 1).toNat
      rw [hAddToNat]
      have hEq : (nodes.nodeGen[i]'hi).toNat ≤ scan.maxG.toNat := hLe
      omega

theorem edgeHasNext_domain_and_transition (nStates : Nat)
    (curNode oldNext : UInt16) (curNodeGen oldNextGen : UInt32)
    (oldHasNext : UInt8) (oldDetProb : Binary32)
    (hCur : curNode.toNat < nStates) (hOld : oldNext.toNat < nStates)
    (hHas : oldHasNext.toNat ≤ 2) :
    let tr := stepEdgeTransition curNode curNodeGen oldNext oldNextGen oldHasNext oldDetProb
    tr.edgeNext.toNat < nStates ∧
    tr.edgeHasNext.toNat ≤ 2 ∧
    Nonneg32 tr.edgeDetProb ∧
    (oldHasNext = 0 → tr.edgeHasNext = 1 ∧ tr.edgeDetProb = Binary32.one ∧
      tr.edgeNext = curNode ∧ tr.edgeNextGen = curNodeGen) ∧
    (tr.edgeHasNext = 2 →
      oldHasNext = 2 ∨ (oldHasNext ≠ 0 ∧ oldNext = curNode ∧ oldNextGen = curNodeGen)) ∧
    (oldHasNext ≠ 0 → ¬(oldNext = curNode ∧ oldNextGen = curNodeGen) →
      let omDet64 := or2Sub64 PortableTrig.one64 (or2Widen or3EtaLin)
      let decayed := or2AdmitNonneg32 (or2Narrow (or2Mul64 omDet64 (or2Widen oldDetProb)))
      decayed.less or3DetThresh = true →
      tr.edgeHasNext = 1 ∧ tr.edgeDetProb = or3EtaLin ∧
      tr.edgeNext = curNode ∧ tr.edgeNextGen = curNodeGen) := by
  dsimp only
  unfold stepEdgeTransition
  dsimp only
  by_cases h0 : (oldHasNext == 0) = true
  · rw [ite_eq_left h0]
    have h0Eq : oldHasNext = 0 := beq_iff_eq.mp h0
    refine ⟨hCur, (by dsimp only; decide), or3One32_nonneg, (fun _ => ⟨rfl, rfl, rfl, rfl⟩),
      (fun h2 => by cases h2), (fun hNe => absurd h0Eq hNe)⟩
  · rw [ite_eq_right h0]
    have hNe0 : oldHasNext ≠ 0 := fun heq => h0 (beq_iff_eq.mpr heq)
    by_cases hMatch : (oldNext == curNode && oldNextGen == curNodeGen) = true
    · rw [ite_eq_left hMatch]
      have hM : oldNext = curNode ∧ oldNextGen = curNodeGen := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
        exact hMatch
      refine ⟨hOld, (by dsimp only; decide), or2AdmitNonneg32_nonneg _,
        (fun hEq0 => absurd hEq0 hNe0),
        (fun _ => Or.inr ⟨hNe0, hM.1, hM.2⟩),
        (fun _ hNotM => absurd hM hNotM)⟩
    · rw [ite_eq_right hMatch]
      by_cases hDec :
          (or2AdmitNonneg32
            (or2Narrow (or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen or3EtaLin))
              (or2Widen oldDetProb)))).less or3DetThresh = true
      · rw [ite_eq_left hDec]
        refine ⟨hCur, (by dsimp only; decide), or3EtaLin_nonneg,
          (fun hEq0 => absurd hEq0 hNe0),
          (fun h2 => by cases h2),
          (fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩)⟩
      · rw [ite_eq_right hDec]
        refine ⟨hOld, hHas, or2AdmitNonneg32_nonneg _,
          (fun hEq0 => absurd hEq0 hNe0),
          (fun h2 => Or.inl h2),
          (fun _ _ hT => absurd hT hDec)⟩

theorem recordPolicyPi_preserves_wf {maxActions : Word.Count}
    (qVals : Array Binary32) (mask : Acorn.Poly.ActionMask maxActions) :
    let pi := (recordPolicyPiCosted qVals mask).val
    pi.size = maxActions.word.toNat ∧ Or2ArrayAll Nonneg64 pi := by
  dsimp only
  unfold recordPolicyPiCosted
  simp only [or3CostedBind_val]
  refine or3FoldNatCosted_inv
    (fun k (out : Array Binary64) => out.size = k ∧ Or2ArrayAll Nonneg64 out)
    maxActions.word.toNat (Array.mkEmpty maxActions.word.toNat) _
    ⟨rfl, or2ArrayAll_empty⟩ ?_
  intro k out hk ⟨hSz, hAll⟩
  rw [CostedWith.op_val]
  refine ⟨by rw [Array.size_push, hSz], or2ArrayAll_push hAll ?_⟩
  simp only [hk, ↓reduceDIte]
  split
  · split
    · exact or2AdmitNonneg64_nonneg _
    · exact or2AdmitNonneg64_nonneg _
  · exact or2Zero64_nonneg

theorem resetSlotEvt_preserves (nEvt actCount aBase : Nat) (cGen : UInt32)
    (evtO evtE : Array Binary64) (evtGen : Array UInt32)
    (hOS : evtO.size = nEvt) (hON : Or2ArrayAll Nonneg64 evtO)
    (hES : evtE.size = nEvt) (hEN : Or2ArrayAll Nonneg64 evtE)
    (hGS : evtGen.size = nEvt) :
    let r := (resetSlotEvtCosted actCount aBase cGen evtO evtE evtGen).val
    r.evtO.size = nEvt ∧ Or2ArrayAll Nonneg64 r.evtO ∧
    r.evtE.size = nEvt ∧ Or2ArrayAll Nonneg64 r.evtE ∧
    r.evtGen.size = nEvt := by
  unfold resetSlotEvtCosted
  exact or3FoldNatCosted_const_inv
    (fun acc : EvtArrays =>
      acc.evtO.size = nEvt ∧ Or2ArrayAll Nonneg64 acc.evtO ∧
      acc.evtE.size = nEvt ∧ Or2ArrayAll Nonneg64 acc.evtE ∧
      acc.evtGen.size = nEvt)
    actCount ⟨evtO, evtE, evtGen⟩ _ ⟨hOS, hON, hES, hEN, hGS⟩
    (fun _ acc _ ⟨h1, h2, h3, h4, h5⟩ => by
      rw [CostedWith.op_val]
      exact ⟨(setB64_size _ _ _).trans h1, or3ArrayAll_setB64 h2 _ or2Zero64_nonneg,
        (setB64_size _ _ _).trans h3, or3ArrayAll_setB64 h4 _ or2Zero64_nonneg,
        (setU32_size _ _ _).trans h5⟩)

theorem updateSlotEvt_preserves (nEvt actCount slot pa : Nat) (cGen : UInt32)
    (om64 : Binary64) (stepIdx evalEvt : UInt64) (evtL : Binary64)
    (ev : EvtArrays) (prevPi : Array Binary64)
    (hStep : stepIdx ≠ 0)
    (hEvB : evalEvt.toNat ≤ stepIdx.toNat - 1 ∨ stepIdx = or2U64Max)
    (hLFin : evtL.Finite)
    (hOS : ev.evtO.size = nEvt) (hON : Or2ArrayAll Nonneg64 ev.evtO)
    (hES : ev.evtE.size = nEvt) (hEN : Or2ArrayAll Nonneg64 ev.evtE)
    (hGS : ev.evtGen.size = nEvt) :
    let r := (updateSlotEvtCosted actCount slot pa cGen om64 evalEvt evtL ev prevPi).val
    r.evtO.size = nEvt ∧ Or2ArrayAll Nonneg64 r.evtO ∧
    r.evtE.size = nEvt ∧ Or2ArrayAll Nonneg64 r.evtE ∧
    r.evtGen.size = nEvt ∧
    (r.evalEvt.toNat ≤ (satIncU64 stepIdx).toNat - 1 ∨ satIncU64 stepIdx = or2U64Max) ∧
    r.evtL.Finite := by
  dsimp only
  have hEvBMono : evalEvt.toNat ≤ (satIncU64 stepIdx).toNat - 1 ∨ satIncU64 stepIdx = or2U64Max := by
    have hInc := satIncU64_bound hStep hEvB
    rcases hInc with hL | hM
    · exact Or.inl (Nat.le_trans (satIncU64_le evalEvt) hL)
    · exact Or.inr hM
  unfold updateSlotEvtCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]
    exact ⟨hOS, hON, hES, hEN, hGS, hEvBMono, hLFin⟩
  · simp only [or3CostedBind_val]
    have hEv1 :
        let ev1 := (CostedWith.ite (getU32 ev.evtGen (slot * actCount) != cGen)
          (fun _ => resetSlotEvtCosted actCount (slot * actCount) cGen ev.evtO ev.evtE ev.evtGen)
          (fun _ => CostedWith.op .discoverUpdate ev)).val
        ev1.evtO.size = nEvt ∧ Or2ArrayAll Nonneg64 ev1.evtO ∧
        ev1.evtE.size = nEvt ∧ Or2ArrayAll Nonneg64 ev1.evtE ∧
        ev1.evtGen.size = nEvt := by
      rw [CostedWith.ite_val]
      split
      · exact resetSlotEvt_preserves nEvt actCount (slot * actCount) cGen ev.evtO ev.evtE ev.evtGen
          hOS hON hES hEN hGS
      · rw [CostedWith.op_val]; exact ⟨hOS, hON, hES, hEN, hGS⟩
    have hPair :
        let pr := (CostedWith.ite (or3S1Min64.less (getB64 prevPi pa))
          (fun _ =>
            CostedWith.bind
              (computeTiltSumsCosted actCount (slot * actCount) pa (or2Widen (or2Admit32 or3EvtEps))
                (CostedWith.ite (getU32 ev.evtGen (slot * actCount) != cGen)
                  (fun _ => resetSlotEvtCosted actCount (slot * actCount) cGen ev.evtO ev.evtE ev.evtGen)
                  (fun _ => CostedWith.op .discoverUpdate ev)).val.evtO
                (CostedWith.ite (getU32 ev.evtGen (slot * actCount) != cGen)
                  (fun _ => resetSlotEvtCosted actCount (slot * actCount) cGen ev.evtO ev.evtE ev.evtGen)
                  (fun _ => CostedWith.op .discoverUpdate ev)).val.evtE
                prevPi)
              fun ts =>
                if isFiniteBits64 ts.sumUn.bits && isFiniteBits64 ts.unPa.bits &&
                    or3S1Min64.less ts.sumUn && or3S1Min64.less ts.unPa then
                  let qTiltPa := or2Div64 ts.unPa ts.sumUn
                  if isFiniteBits64 qTiltPa.bits && PortableTrig.zero64.less qTiltPa then
                    let gEvt := or2Sub64 (PortableTrig.lnWide64 qTiltPa)
                      (PortableTrig.lnWide64 (getB64 prevPi pa))
                    let evtL' := or2Admit64 (or2Add64 (or2Mul64 om64 evtL) gEvt)
                    CostedWith.op .discoverUpdate (satIncU64 evalEvt, evtL')
                  else CostedWith.op .discoverUpdate (evalEvt, evtL)
                else CostedWith.op .discoverUpdate (evalEvt, evtL))
          (fun _ => CostedWith.op .discoverUpdate (evalEvt, evtL))).val
        (pr.1.toNat ≤ (satIncU64 stepIdx).toNat - 1 ∨ satIncU64 stepIdx = or2U64Max) ∧
        pr.2.Finite := by
      rw [CostedWith.ite_val]
      split
      · rw [or3CostedBind_val]
        split
        · dsimp only
          split
          · rw [CostedWith.op_val]
            exact ⟨satIncU64_bound hStep hEvB, or2Admit64_finite _⟩
          · rw [CostedWith.op_val]; exact ⟨hEvBMono, hLFin⟩
        · rw [CostedWith.op_val]; exact ⟨hEvBMono, hLFin⟩
      · rw [CostedWith.op_val]; exact ⟨hEvBMono, hLFin⟩
    have hCounts :
        ∀ (a : EvtArrays),
          a.evtO.size = nEvt ∧ Or2ArrayAll Nonneg64 a.evtO ∧
          a.evtE.size = nEvt ∧ Or2ArrayAll Nonneg64 a.evtE ∧ a.evtGen.size = nEvt →
          let r := (updateSlotEvtCountsCosted actCount (slot * actCount) pa om64
            a.evtO a.evtE prevPi a.evtGen).val
          r.evtO.size = nEvt ∧ Or2ArrayAll Nonneg64 r.evtO ∧
          r.evtE.size = nEvt ∧ Or2ArrayAll Nonneg64 r.evtE ∧ r.evtGen.size = nEvt := by
      intro a hA
      unfold updateSlotEvtCountsCosted
      exact or3FoldNatCosted_const_inv
        (fun acc : EvtArrays =>
          acc.evtO.size = nEvt ∧ Or2ArrayAll Nonneg64 acc.evtO ∧
          acc.evtE.size = nEvt ∧ Or2ArrayAll Nonneg64 acc.evtE ∧ acc.evtGen.size = nEvt)
        actCount a _ hA
        (fun _ acc _ ⟨h1, h2, h3, h4, h5⟩ => by
          rw [CostedWith.op_val]
          exact ⟨(setB64_size _ _ _).trans h1, or3ArrayAll_setB64 h2 _ (or2AdmitNonneg64_nonneg _),
            (setB64_size _ _ _).trans h3, or3ArrayAll_setB64 h4 _ (or2AdmitNonneg64_nonneg _), h5⟩)
    rw [CostedWith.op_val]
    have hC := hCounts _ hEv1
    exact ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2, hPair.1, hPair.2⟩

theorem updateSlotRule2_preserves (ctx : Rule2Ctx) (stepIdx : UInt64)
    (c : Or3CtrlChan) (tbl : Rule2Tables)
    (hStep : stepIdx ≠ 0)
    (hE1 : c.eval1.toNat ≤ stepIdx.toNat - 1 ∨ stepIdx = or2U64Max)
    (hTrT : tbl.trTag.size = trCells) (hTrG : tbl.trGen.size = trCells)
    (hTrP : tbl.trPred.size = trCells) (hTrL : tbl.trLru.size = trCells)
    (hNaT : tbl.naTag.size = naCells) (hNaG : tbl.naGen.size = naCells)
    (hNaP : tbl.naPred.size = naCells) (hNaL : tbl.naLru.size = naCells) :
    let r := updateSlotRule2 ctx c tbl
    r.trTag.size = trCells ∧ r.trGen.size = trCells ∧
    r.trPred.size = trCells ∧ r.trLru.size = trCells ∧
    r.naTag.size = naCells ∧ r.naGen.size = naCells ∧
    r.naPred.size = naCells ∧ r.naLru.size = naCells ∧
    (r.eval1.toNat ≤ (satIncU64 stepIdx).toNat - 1 ∨ satIncU64 stepIdx = or2U64Max) ∧
    r.zs.m.Finite ∧ Nonneg64 r.zs.s2 ∧ Nonneg64 r.zs.s1 ∧ Nonneg64 r.zs.w2 ∧ r.zs.z.Finite := by
  dsimp only
  unfold updateSlotRule2
  dsimp only
  have hZ := updateZStats_wf
    (if (lookup2WayCell tbl.trTag tbl.trGen tbl.trLru
        ((ctx.slot * ctrlSets + ((trCellHash ctx.vPrev ctx.pa &&& (ctrlSets - 1).toUInt64).toNat)) * ctrlWays)
        ctx.cGen (trCellHash ctx.vPrev ctx.pa >>> 32).toUInt32).hit then
      or2Sub64
        (if getU64 tbl.trPred (((ctx.slot * ctrlSets + ((trCellHash ctx.vPrev ctx.pa &&& (ctrlSets - 1).toUInt64).toNat)) * ctrlWays) +
            (lookup2WayCell tbl.trTag tbl.trGen tbl.trLru
              ((ctx.slot * ctrlSets + ((trCellHash ctx.vPrev ctx.pa &&& (ctrlSets - 1).toUInt64).toNat)) * ctrlWays)
              ctx.cGen (trCellHash ctx.vPrev ctx.pa >>> 32).toUInt32).way) == ctx.vCur
         then PortableTrig.one64 else PortableTrig.zero64)
        (if (!ctx.changed) || ((or3Lookup4Way tbl.naTag tbl.naGen tbl.naLru
            ((ctx.slot * noActSets + ((naCellHash ctx.vPrev &&& (noActSets - 1).toUInt64).toNat)) * noActWays)
            ctx.cGen (naCellHash ctx.vPrev >>> 32).toUInt32).hit &&
            getU64 tbl.naPred (((ctx.slot * noActSets + ((naCellHash ctx.vPrev &&& (noActSets - 1).toUInt64).toNat)) * noActWays) +
              (or3Lookup4Way tbl.naTag tbl.naGen tbl.naLru
                ((ctx.slot * noActSets + ((naCellHash ctx.vPrev &&& (noActSets - 1).toUInt64).toNat)) * noActWays)
                ctx.cGen (naCellHash ctx.vPrev >>> 32).toUInt32).way) == ctx.vCur)
         then PortableTrig.one64 else PortableTrig.zero64)
     else PortableTrig.zero64)
    ctx.lu64 ctx.om64 ⟨c.m1, c.s21, c.s11, c.w21, c.z1⟩
    (if (lookup2WayCell tbl.trTag tbl.trGen tbl.trLru
        ((ctx.slot * ctrlSets + ((trCellHash ctx.vPrev ctx.pa &&& (ctrlSets - 1).toUInt64).toNat)) * ctrlWays)
        ctx.cGen (trCellHash ctx.vPrev ctx.pa >>> 32).toUInt32).hit then satIncU64 c.eval1 else c.eval1)
  have hE1' :
      ((if (lookup2WayCell tbl.trTag tbl.trGen tbl.trLru
          ((ctx.slot * ctrlSets + ((trCellHash ctx.vPrev ctx.pa &&& (ctrlSets - 1).toUInt64).toNat)) * ctrlWays)
          ctx.cGen (trCellHash ctx.vPrev ctx.pa >>> 32).toUInt32).hit
        then satIncU64 c.eval1 else c.eval1).toNat ≤ (satIncU64 stepIdx).toNat - 1 ∨
       satIncU64 stepIdx = or2U64Max) := by
    split
    · exact satIncU64_bound hStep hE1
    · rcases satIncU64_bound hStep hE1 with hL | hM
      · exact Or.inl (Nat.le_trans (satIncU64_le c.eval1) hL)
      · exact Or.inr hM
  exact ⟨(setU32_size _ _ _).trans hTrT, (setU32_size _ _ _).trans hTrG,
    (setU64_size _ _ _).trans hTrP, (setU64_size _ _ _).trans hTrL,
    (setU32_size _ _ _).trans hNaT, (setU32_size _ _ _).trans hNaG,
    (setU64_size _ _ _).trans hNaP, (setU64_size _ _ _).trans hNaL,
    hE1', hZ.1, hZ.2.1, hZ.2.2.1, hZ.2.2.2.1, hZ.2.2.2.2⟩

theorem updateCtrlChanFlags_wf (stepIdx : UInt64) (c : Or3CtrlChan)
    (tauCh64 tauSq64 halfTau64 stayHi64 stayLo64 : Binary64)
    (hC : Or3CtrlChan.WellFormed stepIdx c) :
    Or3CtrlChan.WellFormed stepIdx
      (updateCtrlChanFlags c tauCh64 tauSq64 halfTau64 stayHi64 stayLo64) := by
  unfold updateCtrlChanFlags
  dsimp only
  have hPer :
      (if or3MinEvalSeen ≤ c.staySeen.toNat && or3S1Min64.less c.stayS1 then
        if !c.persistent then stayHi64.less (or2Div64 c.stayM c.stayS1)
        else stayLo64.less (or2Div64 c.stayM c.stayS1)
      else c.persistent) = true → or3MinEvalSeen ≤ c.staySeen.toNat := by
    split
    · rename_i hCond
      intro _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      exact hCond.1
    · exact hC.2.2.2.2.1
  have hFast :
      (if !c.fastCtrl then decide (or3MinEvalSeen ≤ c.eval1.toNat) && tauCh64.less c.z1
       else decide (or3MinEvalSeen ≤ c.eval1.toNat) && halfTau64.less c.z1) = true →
      or3MinEvalSeen ≤ c.eval1.toNat := by
    split
    · intro hT; simp only [Bool.and_eq_true, decide_eq_true_eq] at hT; exact hT.1
    · intro hT; simp only [Bool.and_eq_true, decide_eq_true_eq] at hT; exact hT.1
  refine ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hPer, hC.2.2.2.2.2.1, hC.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.1,
    hC.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hFast, ?_⟩
  intro hIn
  rcases Bool.or_eq_true_iff.mp hIn with hA | hf
  · exact Or.inl (Bool.and_eq_true_iff.mp hA).1
  · exact Or.inr hf

theorem updateStateChannels_preserves_wf_and_idle (w : Acorn.Wire.WireInterface)
    (or2Chans : Array Or2ChanInfo) (or2NChans : UInt16)
    (prevToks curToks : Array Or2PrevTok) (stepIdx : UInt64) (pa : Nat)
    (disc : Or3DiscoverState)
    (hStep : stepIdx ≠ 0)
    (hD : Or3DiscoverWellFormed w stepIdx disc) :
    let r := (updateStateChannelsCosted (Or3Config.forWire w) or2Chans or2NChans prevToks curToks
      stepIdx pa disc).val
    Or3DiscoverWellFormed w (satIncU64 stepIdx) r.1 ∧
    ((satIncU64 stepIdx).toNat ≤ or3MinEvalSeen → r.2 = false) := by
  dsimp only
  let stepNext := satIncU64 stepIdx
  have hStepLe : stepIdx.toNat ≤ stepNext.toNat := satIncU64_le stepIdx
  unfold updateStateChannelsCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact ⟨discover_wf_mono hStepLe hD, fun _ => rfl⟩
  · simp only [or3CostedBind_val]
    have hScratchSize :
        (buildPrevTokScratchCosted prevToks).val.prevPresent.size = cMax := by
      unfold buildPrevTokScratchCosted
      simp only [or3CostedBind_val, or3ReplicateArrayCosted_val]
      exact or3FoldNatCosted_const_inv (fun a : PrevTokScratch => a.prevPresent.size = cMax)
        prevToks.size _ _ Array.size_replicate (fun _ acc _ hSz => by
          rw [CostedWith.op_val]
          split
          · exact (setBool_size _ _ _).trans hSz
          · exact hSz)
    have hLoop :
        let accOut := (or3FoldNatCosted curToks.size
          (StateChanLoopAcc.mk disc (buildPrevTokScratchCosted prevToks).val) fun acc k =>
          updateOneStateChanCosted (Or3Config.forWire w) or2Chans stepIdx pa
            (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))
            (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU)))
            acc (getTok curToks k)).val
        Or3DiscoverWellFormed w stepNext accOut.disc ∧
        (∀ i (hi : i < accOut.disc.ctrl.size),
          getBool accOut.scratch.prevPresent i = true →
          Or3CtrlChan.WellFormed stepIdx (accOut.disc.ctrl[i]'hi)) := by
      let stepF : StateChanLoopAcc → Nat → CostedWith Or3Site StateChanLoopAcc := fun acc k =>
        updateOneStateChanCosted (Or3Config.forWire w) or2Chans stepIdx pa
          (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))
          (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU)))
          acc (getTok curToks k)
      have hInv := or3FoldNatCosted_const_inv
        (fun acc : StateChanLoopAcc =>
          Or3DiscoverWellFormed w stepNext acc.disc ∧
          acc.scratch.prevPresent.size = cMax ∧
          (∀ i (hi : i < acc.disc.ctrl.size),
            getBool acc.scratch.prevPresent i = true →
            Or3CtrlChan.WellFormed stepIdx (acc.disc.ctrl[i]'hi)))
        curToks.size
        (StateChanLoopAcc.mk disc (buildPrevTokScratchCosted prevToks).val) stepF
        ⟨discover_wf_mono hStepLe hD, hScratchSize, fun i hi _ => hD.ctrlWf i hi⟩
        (fun k acc _ ⟨hDWf, hPSz, hUntouched⟩ => by
          rcases acc with ⟨d0, ⟨pPres0, pVal0⟩⟩
          dsimp only [stepF] at *
          unfold updateOneStateChanCosted
          rw [CostedWith.ite_val]
          split
          · rw [CostedWith.op_val]; exact ⟨hDWf, hPSz, hUntouched⟩
          · rename_i hNoSkip
            simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq,
              not_or, Nat.not_le] at hNoSkip
            obtain ⟨⟨⟨⟨hSlotLt, _⟩, hPresNotFalse⟩, hValid⟩, hGenNe⟩ := hNoSkip
            have hPresTrue : getBool pPres0 (getTok curToks k).slot.toNat = true := by
              cases hB : getBool pPres0 (getTok curToks k).slot.toNat
              · exact absurd hB hPresNotFalse
              · rfl
            have hSlotCtrl : (getTok curToks k).slot.toNat < d0.ctrl.size := by
              rw [hDWf.ctrlSize]; exact hSlotLt
            have hC0Wf : Or3CtrlChan.WellFormed stepIdx
                (getCtrlChan d0.ctrl (getTok curToks k).slot.toNat) := by
              unfold getCtrlChan
              simp only [hSlotCtrl, ↓reduceDIte]
              exact hUntouched _ hSlotCtrl hPresTrue
            dsimp only
            let slot := (getTok curToks k).slot.toNat
            let cGen := (getChan or2Chans slot).gen
            rw [CostedWith.ite_val]
            split
            · rw [or3CostedBind_val, CostedWith.op_val]
              have hR := resetSlotEvt_preserves (cMax * w.iface.maxActions.word.toNat)
                w.iface.maxActions.word.toNat (slot * w.iface.maxActions.word.toNat) cGen
                d0.evtO d0.evtE d0.evtGen
                hDWf.evtOSize hDWf.evtONonneg hDWf.evtESize hDWf.evtENonneg hDWf.evtGenSize
              have hEmptyGen : Or3CtrlChan.WellFormed stepNext { Or3CtrlChan.empty with gen := cGen } :=
                ⟨hGenNe, (ctrlChan_empty_wf stepNext).2.1, (ctrlChan_empty_wf stepNext).2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.1, (ctrlChan_empty_wf stepNext).2.2.2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.2.2.1, (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.2.2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.2.2.2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
              refine ⟨{
                ctrlSize := (setCtrlChan_size _ _ _).trans hDWf.ctrlSize
                ctrlWf := or3ArrayAll_setCtrlChan hDWf.ctrlWf slot hEmptyGen
                evtOSize := hR.1
                evtONonneg := hR.2.1
                evtESize := hR.2.2.1
                evtENonneg := hR.2.2.2.1
                evtGenSize := hR.2.2.2.2
                prevPolicyPiSize := hDWf.prevPolicyPiSize
                prevPolicyPiNonneg := hDWf.prevPolicyPiNonneg
                trTagSize := hDWf.trTagSize
                trGenSize := hDWf.trGenSize
                trPredSize := hDWf.trPredSize
                trLruSize := hDWf.trLruSize
                naTagSize := hDWf.naTagSize
                naGenSize := hDWf.naGenSize
                naPredSize := hDWf.naPredSize
                naLruSize := hDWf.naLruSize
                ctrlChansLe := hDWf.ctrlChansLe
                ctrlChansValid := hDWf.ctrlChansValid
                ctrlChansIdle := hDWf.ctrlChansIdle
                activeHashIdle := hDWf.activeHashIdle },
                (setBool_size _ _ _).trans hPSz, ?_⟩
              intro i hi hPi
              have hNeSlot : i ≠ slot := by
                intro hEq; subst hEq
                rw [getBool_setBool_self pPres0 slot false (by omega)] at hPi
                cases hPi
              rw [getBool_setBool_ne pPres0 slot i false hNeSlot] at hPi
              have hOrigSz : i < d0.ctrl.size := by
                rw [setCtrlChan_size] at hi; exact hi
              unfold setCtrlChan
              simp only [hSlotCtrl, ↓reduceDIte]
              rw [Array.getElem_set_ne hSlotCtrl hOrigSz (Ne.symm hNeSlot)]
              exact hUntouched i hOrigSz hPi
            · rw [or3CostedBind_val, CostedWith.op_val]
              let c0 := getCtrlChan d0.ctrl slot
              let ev1 := EvtArrays.mk d0.evtO d0.evtE d0.evtGen
              have hEvOut :
                  let evOut := (CostedWith.ite ((getTok curToks k).val != getU64 pVal0 slot)
                    (fun _ =>
                      updateSlotEvtCosted (Or3Config.forWire w).actCount slot pa cGen
                        (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU)))
                        c0.evalEvt c0.evtL ev1 d0.prevPolicyPi)
                    (fun _ =>
                      CostedWith.op .discoverUpdate
                        { evtO := ev1.evtO, evtE := ev1.evtE, evtGen := ev1.evtGen,
                          evalEvt := c0.evalEvt, evtL := c0.evtL })).val
                  evOut.evtO.size = cMax * w.iface.maxActions.word.toNat ∧
                  Or2ArrayAll Nonneg64 evOut.evtO ∧
                  evOut.evtE.size = cMax * w.iface.maxActions.word.toNat ∧
                  Or2ArrayAll Nonneg64 evOut.evtE ∧
                  evOut.evtGen.size = cMax * w.iface.maxActions.word.toNat ∧
                  (evOut.evalEvt.toNat ≤ stepNext.toNat - 1 ∨ stepNext = or2U64Max) ∧
                  evOut.evtL.Finite := by
                rw [CostedWith.ite_val]
                split
                · exact updateSlotEvt_preserves (cMax * w.iface.maxActions.word.toNat)
                    w.iface.maxActions.word.toNat slot pa cGen _ stepIdx c0.evalEvt c0.evtL
                    ev1 d0.prevPolicyPi hStep hC0Wf.2.2.2.2.2.1 hC0Wf.2.2.2.2.2.2.1
                    hDWf.evtOSize hDWf.evtONonneg hDWf.evtESize hDWf.evtENonneg hDWf.evtGenSize
                · rw [CostedWith.op_val]
                  have hEvM : c0.evalEvt.toNat ≤ stepNext.toNat - 1 ∨ stepNext = or2U64Max :=
                    (ctrlChan_wf_mono hStepLe hC0Wf).2.2.2.2.2.1
                  exact ⟨hDWf.evtOSize, hDWf.evtONonneg, hDWf.evtESize, hDWf.evtENonneg,
                    hDWf.evtGenSize, hEvM, hC0Wf.2.2.2.2.2.2.1⟩
              have hR2 := updateSlotRule2_preserves
                ⟨slot, pa, cGen, getU64 pVal0 slot, (getTok curToks k).val,
                  stepIdx, (getTok curToks k).val != getU64 pVal0 slot,
                  or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU),
                  or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))⟩
                stepIdx c0
                ⟨d0.trTag, d0.trGen, d0.trPred, d0.trLru,
                  d0.naTag, d0.naGen, d0.naPred, d0.naLru⟩
                hStep hC0Wf.2.2.2.2.2.2.2.1
                hDWf.trTagSize hDWf.trGenSize hDWf.trPredSize hDWf.trLruSize
                hDWf.naTagSize hDWf.naGenSize hDWf.naPredSize hDWf.naLruSize
              have ⟨hC0Gen, hC0StayB, _, _, hC0Per, _, _, hC0E1B, _, _, _, _, _, hC0Fast, hC0In⟩ := hC0Wf
              have hC2Wf : Or3CtrlChan.WellFormed stepNext
                  { c0 with
                    staySeen := satIncU64 c0.staySeen
                    stayM := or2AdmitNonneg64 (or2Add64
                      (or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))) c0.stayM)
                      (or2Mul64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))
                        (if (getTok curToks k).val != getU64 pVal0 slot
                         then PortableTrig.zero64 else PortableTrig.one64)))
                    stayS1 := or2AdmitNonneg64 (or2Add64
                      (or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))) c0.stayS1)
                      (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU)))
                    evalEvt := (CostedWith.ite ((getTok curToks k).val != getU64 pVal0 slot)
                      (fun _ => updateSlotEvtCosted (Or3Config.forWire w).actCount slot pa cGen
                        (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU)))
                        c0.evalEvt c0.evtL ev1 d0.prevPolicyPi)
                      (fun _ => CostedWith.op .discoverUpdate
                        { evtO := ev1.evtO, evtE := ev1.evtE, evtGen := ev1.evtGen,
                          evalEvt := c0.evalEvt, evtL := c0.evtL })).val.evalEvt
                    evtL := (CostedWith.ite ((getTok curToks k).val != getU64 pVal0 slot)
                      (fun _ => updateSlotEvtCosted (Or3Config.forWire w).actCount slot pa cGen
                        (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU)))
                        c0.evalEvt c0.evtL ev1 d0.prevPolicyPi)
                      (fun _ => CostedWith.op .discoverUpdate
                        { evtO := ev1.evtO, evtE := ev1.evtE, evtGen := ev1.evtGen,
                          evalEvt := c0.evalEvt, evtL := c0.evtL })).val.evtL
                    eval1 := (updateSlotRule2 ⟨slot, pa, cGen, getU64 pVal0 slot, (getTok curToks k).val,
                      stepIdx, (getTok curToks k).val != getU64 pVal0 slot,
                      or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU),
                      or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))⟩ c0
                      ⟨d0.trTag, d0.trGen, d0.trPred, d0.trLru,
                        d0.naTag, d0.naGen, d0.naPred, d0.naLru⟩).eval1
                    m1 := (updateSlotRule2 ⟨slot, pa, cGen, getU64 pVal0 slot, (getTok curToks k).val,
                      stepIdx, (getTok curToks k).val != getU64 pVal0 slot,
                      or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU),
                      or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))⟩ c0
                      ⟨d0.trTag, d0.trGen, d0.trPred, d0.trLru,
                        d0.naTag, d0.naGen, d0.naPred, d0.naLru⟩).zs.m
                    s21 := (updateSlotRule2 ⟨slot, pa, cGen, getU64 pVal0 slot, (getTok curToks k).val,
                      stepIdx, (getTok curToks k).val != getU64 pVal0 slot,
                      or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU),
                      or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))⟩ c0
                      ⟨d0.trTag, d0.trGen, d0.trPred, d0.trLru,
                        d0.naTag, d0.naGen, d0.naPred, d0.naLru⟩).zs.s2
                    s11 := (updateSlotRule2 ⟨slot, pa, cGen, getU64 pVal0 slot, (getTok curToks k).val,
                      stepIdx, (getTok curToks k).val != getU64 pVal0 slot,
                      or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU),
                      or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))⟩ c0
                      ⟨d0.trTag, d0.trGen, d0.trPred, d0.trLru,
                        d0.naTag, d0.naGen, d0.naPred, d0.naLru⟩).zs.s1
                    w21 := (updateSlotRule2 ⟨slot, pa, cGen, getU64 pVal0 slot, (getTok curToks k).val,
                      stepIdx, (getTok curToks k).val != getU64 pVal0 slot,
                      or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU),
                      or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))⟩ c0
                      ⟨d0.trTag, d0.trGen, d0.trPred, d0.trLru,
                        d0.naTag, d0.naGen, d0.naPred, d0.naLru⟩).zs.w2
                    z1 := (updateSlotRule2 ⟨slot, pa, cGen, getU64 pVal0 slot, (getTok curToks k).val,
                      stepIdx, (getTok curToks k).val != getU64 pVal0 slot,
                      or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU),
                      or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))⟩ c0
                      ⟨d0.trTag, d0.trGen, d0.trPred, d0.trLru,
                        d0.naTag, d0.naGen, d0.naPred, d0.naLru⟩).zs.z } := by
                refine ⟨hC0Gen, satIncU64_bound hStep hC0StayB,
                  or2AdmitNonneg64_nonneg _, or2AdmitNonneg64_nonneg _,
                  (fun hp => Nat.le_trans (hC0Per hp) (satIncU64_le _)),
                  hEvOut.2.2.2.2.2.1, hEvOut.2.2.2.2.2.2,
                  hR2.2.2.2.2.2.2.2.2.1, hR2.2.2.2.2.2.2.2.2.2.1,
                  hR2.2.2.2.2.2.2.2.2.2.2.1, hR2.2.2.2.2.2.2.2.2.2.2.2.1,
                  hR2.2.2.2.2.2.2.2.2.2.2.2.2.1, hR2.2.2.2.2.2.2.2.2.2.2.2.2.2,
                  (fun hf => by
                    have hGe := hC0Fast hf
                    unfold updateSlotRule2
                    dsimp only
                    split
                    · exact Nat.le_trans hGe (satIncU64_le _)
                    · exact hGe),
                  hC0In⟩
              refine ⟨{
                ctrlSize := (setCtrlChan_size _ _ _).trans hDWf.ctrlSize
                ctrlWf := or3ArrayAll_setCtrlChan hDWf.ctrlWf slot hC2Wf
                evtOSize := hEvOut.1
                evtONonneg := hEvOut.2.1
                evtESize := hEvOut.2.2.1
                evtENonneg := hEvOut.2.2.2.1
                evtGenSize := hEvOut.2.2.2.2.1
                prevPolicyPiSize := hDWf.prevPolicyPiSize
                prevPolicyPiNonneg := hDWf.prevPolicyPiNonneg
                trTagSize := hR2.1
                trGenSize := hR2.2.1
                trPredSize := hR2.2.2.1
                trLruSize := hR2.2.2.2.1
                naTagSize := hR2.2.2.2.2.1
                naGenSize := hR2.2.2.2.2.2.1
                naPredSize := hR2.2.2.2.2.2.2.1
                naLruSize := hR2.2.2.2.2.2.2.2.1
                ctrlChansLe := hDWf.ctrlChansLe
                ctrlChansValid := hDWf.ctrlChansValid
                ctrlChansIdle := hDWf.ctrlChansIdle
                activeHashIdle := hDWf.activeHashIdle },
                (setBool_size _ _ _).trans hPSz, ?_⟩
              intro i hi hPi
              have hNeSlot : i ≠ slot := by
                intro hEq; subst hEq
                rw [getBool_setBool_self pPres0 slot false (by omega)] at hPi
                cases hPi
              rw [getBool_setBool_ne pPres0 slot i false hNeSlot] at hPi
              have hOrigSz : i < d0.ctrl.size := by
                rw [setCtrlChan_size] at hi; exact hi
              unfold setCtrlChan
              simp only [hSlotCtrl, ↓reduceDIte]
              rw [Array.getElem_set_ne hSlotCtrl hOrigSz (Ne.symm hNeSlot)]
              exact hUntouched i hOrigSz hPi)
      exact ⟨hInv.1, hInv.2.2⟩
    have hRebuild :
        ∀ (d : Or3DiscoverState), Or3DiscoverWellFormed w stepNext d →
          let rb := (rebuildCtrlChansCosted or2Chans or2NChans d).val
          Or3DiscoverWellFormed w stepNext rb.1 ∧
          (stepNext.toNat ≤ or3MinEvalSeen → rb.2 = false) := by
      intro d hDW
      dsimp only
      unfold rebuildCtrlChansCosted
      rw [or3CostedBind_val, CostedWith.op_val]
      let nBound := min cMax or2NChans.toNat
      let tauCh64 := bonferroniThreshold64 (2 * max 2 nBound)
      let tauSq64 := or2Mul64 tauCh64 tauCh64
      let halfTau64 := or2Mul64 (or2Widen or3ItoKappa) tauCh64
      let stayHi64 := or2Widen or3DetThresh
      let stayLo64 := or2Widen or3EvtEps
      have hNBLe : nBound ≤ cMax := Nat.min_le_left _ _
      let rebF : CtrlRebuildAcc → Nat → CostedWith Or3Site CtrlRebuildAcc := fun acc s =>
        let { ctrl := curCtrl, ctrlChans := curList, newHash := curHash } := acc
        let oc := getChan or2Chans s
        let c := getCtrlChan curCtrl s
        let nextAcc :=
          if !oc.valid || oc.gen == 0 then
            { ctrl := setCtrlChan curCtrl s { c with inState := false }
              ctrlChans := curList
              newHash := curHash }
          else if c.gen != oc.gen then
            { ctrl := setCtrlChan curCtrl s { Or3CtrlChan.empty with gen := oc.gen }
              ctrlChans := curList
              newHash := curHash }
          else
            let c' := updateCtrlChanFlags c tauCh64 tauSq64 halfTau64 stayHi64 stayLo64
            let list' := if c'.inState then curList.push s.toUInt16 else curList
            let hash' := if c'.inState then curHash ^^^ ctrlChanHashPart oc.chId else curHash
            { ctrl := setCtrlChan curCtrl s c', ctrlChans := list', newHash := hash' }
        CostedWith.op .ctrlRebuild nextAcc
      have hInv := or3FoldNatCosted_inv
        (fun k (acc : CtrlRebuildAcc) =>
          acc.ctrl.size = cMax ∧
          Or2ArrayAll (Or3CtrlChan.WellFormed stepNext) acc.ctrl ∧
          acc.ctrlChans.size ≤ k ∧
          Or2ArrayAll (fun s : UInt16 => s.toNat < cMax) acc.ctrlChans ∧
          (stepNext.toNat ≤ or3MinEvalSeen → acc.ctrlChans.size = 0) ∧
          (stepNext.toNat ≤ or3MinEvalSeen → acc.newHash = 0))
        nBound ⟨d.ctrl, Array.mkEmpty nBound, 0⟩ rebF
        ⟨hDW.ctrlSize, hDW.ctrlWf, Nat.zero_le _, or2ArrayAll_empty, fun _ => rfl, fun _ => rfl⟩
        (fun k acc hk ⟨hCSz, hCWf, hCCLe, hCCV, hCCIdle, hHashIdle⟩ => by
          dsimp only [rebF]
          rw [CostedWith.op_val]
          have hKLt : k < cMax := Nat.lt_of_lt_of_le hk hNBLe
          have hC : Or3CtrlChan.WellFormed stepNext (getCtrlChan acc.ctrl k) :=
            getCtrlChan_prop hCWf (ctrlChan_empty_wf stepNext) k
          split
          · refine ⟨(setCtrlChan_size _ _ _).trans hCSz,
              or3ArrayAll_setCtrlChan hCWf k
                ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hC.2.2.2.2.2.1,
                  hC.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.1,
                  hC.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.1,
                  hC.2.2.2.2.2.2.2.2.2.2.2.2.1, hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  (fun h => by cases h)⟩,
              Nat.le_succ_of_le hCCLe, hCCV, hCCIdle, hHashIdle⟩
          · rename_i hOcValid
            simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, not_or] at hOcValid
            have hOcGenNe : (getChan or2Chans k).gen ≠ 0 := hOcValid.2
            split
            · have hEmptyGen : Or3CtrlChan.WellFormed stepNext
                  { Or3CtrlChan.empty with gen := (getChan or2Chans k).gen } :=
                ⟨hOcGenNe, (ctrlChan_empty_wf stepNext).2.1, (ctrlChan_empty_wf stepNext).2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.1, (ctrlChan_empty_wf stepNext).2.2.2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.2.2.1, (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.2.2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.2.2.2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                  (ctrlChan_empty_wf stepNext).2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
              refine ⟨(setCtrlChan_size _ _ _).trans hCSz,
                or3ArrayAll_setCtrlChan hCWf k hEmptyGen,
                Nat.le_succ_of_le hCCLe, hCCV, hCCIdle, hHashIdle⟩
            · have hC' := updateCtrlChanFlags_wf stepNext (getCtrlChan acc.ctrl k)
                tauCh64 tauSq64 halfTau64 stayHi64 stayLo64 hC
              have hKToU16 : k.toUInt16.toNat < cMax := by
                rw [Nat.toUInt16, UInt16.toNat_ofNat']
                change k % 65536 < cMax
                rw [Nat.mod_eq_of_lt (Nat.lt_trans hKLt (by unfold cMax; decide))]
                exact hKLt
              have hNotInOfLe : stepNext.toNat ≤ or3MinEvalSeen →
                  (updateCtrlChanFlags (getCtrlChan acc.ctrl k)
                    tauCh64 tauSq64 halfTau64 stayHi64 stayLo64).inState = false := by
                intro hLe
                cases hIn : (updateCtrlChanFlags (getCtrlChan acc.ctrl k)
                    tauCh64 tauSq64 halfTau64 stayHi64 stayLo64).inState
                · rfl
                · exfalso
                  have hMaxVal : or2U64Max.toNat = 2 ^ 64 - 1 := by decide
                  have hM16 : or3MinEvalSeen = 16 := rfl
                  have hNotMax : stepNext ≠ or2U64Max := by
                    intro heq; rw [heq, hMaxVal] at hLe; omega
                  have ⟨_, hStayB, _, _, hPerC', _, _, hE1B, _, _, _, _, _, hFastC', hInC'⟩ := hC'
                  rcases hInC' hIn with hp | hf
                  · have hGe := hPerC' hp
                    rcases hStayB with hB | hM
                    · unfold or3MinEvalSeen minEvalSeen at hGe hLe; omega
                    · exact hNotMax hM
                  · have hGe := hFastC' hf
                    rcases hE1B with hB | hM
                    · unfold or3MinEvalSeen minEvalSeen at hGe hLe; omega
                    · exact hNotMax hM
              refine ⟨(setCtrlChan_size _ _ _).trans hCSz,
                or3ArrayAll_setCtrlChan hCWf k hC', ?_, ?_, ?_, ?_⟩
              · split
                · rw [Array.size_push]; omega
                · dsimp only; omega
              · split
                · exact or2ArrayAll_push hCCV hKToU16
                · exact hCCV
              · intro hLe
                simp only [hNotInOfLe hLe, Bool.false_eq_true, ↓reduceIte]
                exact hCCIdle hLe
              · intro hLe
                simp only [hNotInOfLe hLe, Bool.false_eq_true, ↓reduceIte]
                exact hHashIdle hLe)
      refine ⟨{ hDW with
          ctrlSize := hInv.1
          ctrlWf := hInv.2.1
          ctrlChansLe := Nat.le_trans hInv.2.2.1 hNBLe
          ctrlChansValid := hInv.2.2.2.1
          ctrlChansIdle := hInv.2.2.2.2.1
          activeHashIdle := hInv.2.2.2.2.2 }, ?_⟩
      intro hLe
      dsimp only
      rw [hInv.2.2.2.2.2 hLe, hDW.activeHashIdle hLe]
      rfl
    exact hRebuild _ hLoop.1

theorem updateStateChannels_preserves_wf (w : Acorn.Wire.WireInterface)
    (or2Chans : Array Or2ChanInfo) (or2NChans : UInt16)
    (prevToks curToks : Array Or2PrevTok) (stepIdx : UInt64) (pa : Nat)
    (disc : Or3DiscoverState)
    (hStep : stepIdx ≠ 0)
    (hD : Or3DiscoverWellFormed w stepIdx disc) :
    Or3DiscoverWellFormed w (satIncU64 stepIdx)
      (updateStateChannelsCosted (Or3Config.forWire w) or2Chans or2NChans prevToks curToks
        stepIdx pa disc).val.1 :=
  (updateStateChannels_preserves_wf_and_idle w or2Chans or2NChans prevToks curToks
    stepIdx pa disc hStep hD).1

theorem findOrAllocNode_preserves_wf (w : Acorn.Wire.WireInterface) (wfStepIdx lruStepIdx : UInt64)
    (nodes : Or3GraphNodes) (edges : Or3GraphEdges) (keyHash : UInt64)
    (hN : Or3NodesWellFormed w wfStepIdx nodes) (hE : Or3EdgesWellFormed w edges) :
    let r := (findOrAllocNodeCosted (Or3Config.forWire w) nodes edges lruStepIdx keyHash).val
    Or3NodesWellFormed w wfStepIdx r.nodes ∧
    Or3EdgesWellFormed w r.edges ∧
    r.node.toNat < nStatesFor w.iface.maxActions.word.toNat := by
  dsimp only
  let cfg := Or3Config.forWire w
  let ns := nStatesFor w.iface.maxActions.word.toNat
  have hNsPos : 0 < ns := nStatesFor_pos w.iface.maxActions.word.toNat
  have hActPos : 0 < w.iface.maxActions.word.toNat := w.iface.maxActions.positive
  have hSetsPos : 0 < nSetsFor w.iface.maxActions.word.toNat :=
    nSetsFor_pos w.iface.maxActions.word.toNat
  let baseIdx := (keyHash &&& (max 1 cfg.nSets - 1).toUInt64).toNat % max 1 cfg.nSets * nWays
  have hSetModLt : (keyHash &&& (max 1 cfg.nSets - 1).toUInt64).toNat % max 1 cfg.nSets < cfg.nSets := by
    have hMaxEq : max 1 cfg.nSets = cfg.nSets := Nat.max_eq_right hSetsPos
    rw [hMaxEq]
    exact Nat.mod_lt _ hSetsPos
  have hScanWay :
      let sc := scanNodeWays nodes baseIdx keyHash
      sc.hitWay < nWays ∧ sc.emptyWay < nWays ∧ sc.lruWay < nWays := by
    unfold scanNodeWays
    dsimp only
    let step : NodeWayScan → Nat → NodeWayScan := fun acc w =>
      if acc.hit then acc
      else
        let idx := baseIdx + w
        if nodes.graphGen ≤ getU32 nodes.nodeGen idx then
          if getU64 nodes.nodeKey idx == keyHash then
            { acc with hit := true, hitWay := w }
          else
            let lu := getU64 nodes.nodeLru idx
            if lu < acc.bestLru then { acc with lruWay := w, bestLru := lu } else acc
        else if !acc.hasEmpty then
          { acc with hasEmpty := true, emptyWay := w }
        else acc
    have hStep : ∀ (a : NodeWayScan) (way : Nat),
        a.hitWay < nWays → a.emptyWay < nWays → a.lruWay < nWays → way < nWays →
        (step a way).hitWay < nWays ∧ (step a way).emptyWay < nWays ∧
        (step a way).lruWay < nWays := by
      intro a way h1 h2 h3 hw
      dsimp only [step]
      split
      · exact ⟨h1, h2, h3⟩
      · split
        · split
          · exact ⟨hw, h2, h3⟩
          · split
            · exact ⟨h1, h2, hw⟩
            · exact ⟨h1, h2, h3⟩
        · split
          · exact ⟨h1, hw, h3⟩
          · exact ⟨h1, h2, h3⟩
    have s0 : (⟨false, 0, false, 0, 0, or2U64Max⟩ : NodeWayScan).hitWay < nWays ∧
        (⟨false, 0, false, 0, 0, or2U64Max⟩ : NodeWayScan).emptyWay < nWays ∧
        (⟨false, 0, false, 0, 0, or2U64Max⟩ : NodeWayScan).lruWay < nWays := by
      unfold nWays; decide
    have s1 := hStep _ 0 s0.1 s0.2.1 s0.2.2 (by unfold nWays; decide)
    have s2 := hStep _ 1 s1.1 s1.2.1 s1.2.2 (by unfold nWays; decide)
    have s3 := hStep _ 2 s2.1 s2.2.1 s2.2.2 (by unfold nWays; decide)
    exact hStep _ 3 s3.1 s3.2.1 s3.2.2 (by unfold nWays; decide)
  have hChosenLt : ∀ way, way < nWays →
      let ch := baseIdx + way
      ch < ns ∧ ch.toUInt16.toNat < ns := by
    intro way hw
    have hLt : baseIdx + way < ns := by
      change (keyHash &&& (max 1 cfg.nSets - 1).toUInt64).toNat % max 1 cfg.nSets * nWays + way <
        cfg.nSets * nWays
      have hMul : ((keyHash &&& (max 1 cfg.nSets - 1).toUInt64).toNat % max 1 cfg.nSets + 1) * nWays ≤
          cfg.nSets * nWays := Nat.mul_le_mul_right nWays hSetModLt
      rw [Nat.add_mul, Nat.one_mul] at hMul
      omega
    have hNsLe : ns ≤ 4096 := nStatesFor_le_4096 w.iface.maxActions.word.toNat
    have hU16 : (baseIdx + way).toUInt16.toNat = baseIdx + way := by
      rw [Nat.toUInt16, UInt16.toNat_ofNat']
      change (baseIdx + way) % 65536 = baseIdx + way
      exact Nat.mod_eq_of_lt (by omega)
    exact ⟨hLt, by rw [hU16]; exact hLt⟩
  unfold findOrAllocNodeCosted
  dsimp only
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]
    have hCh := hChosenLt _ hScanWay.1
    exact ⟨{ hN with nodeLruSize := (setU64_size _ _ _).trans hN.nodeLruSize }, hE, hCh.2⟩
  · simp only [or3CostedBind_val, CostedWith.op_val]
    have hClearIn :
        ∀ (ch : Nat),
          let inE' := (clearNodeInEdgesCosted nodes.inEdges ch).val
          inE'.size = ns * inDeg ∧
          Or2ArrayAll (Or3InEdge.WellFormed ns w.iface.maxActions.word.toNat) inE' := by
      intro ch
      unfold clearNodeInEdgesCosted
      exact or3FoldNatCosted_const_inv
        (fun arr : Array Or3InEdge => arr.size = ns * inDeg ∧
          Or2ArrayAll (Or3InEdge.WellFormed ns w.iface.maxActions.word.toNat) arr)
        inDeg nodes.inEdges _ ⟨hN.inEdgesSize, hN.inEdgesWf⟩
        (fun _ arr _ ⟨hS, hW⟩ => by
          rw [CostedWith.op_val]
          exact ⟨(setInEdge_size _ _ _).trans hS,
            or3ArrayAll_setInEdge hW _ ⟨hNsPos, hActPos⟩⟩)
    have hClearOut :
        ∀ (ch : Nat),
          Or3EdgesWellFormed w (clearNodeOutEdgesCosted (Or3Config.forWire w) edges ch).val := by
      intro ch
      unfold clearNodeOutEdgesCosted
      exact or3FoldNatCosted_const_inv (Or3EdgesWellFormed w) w.iface.maxActions.word.toNat edges _ hE
        (fun a ed _ hEd => by
          rw [or3CostedBind_val, CostedWith.op_val]
          have hScal :
              let sp := (clearEdgeScalarsCosted ed.edgeRs ed.edgeQs
                ((ch * (Or3Config.forWire w).actCount + a) * (Or3Config.forWire w).scalCount)
                (Or3Config.forWire w).scalCount).val
              sp.1.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ∧
              Or2ArrayAll Binary32.Finite sp.1 ∧
              sp.2.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ∧
              Or2ArrayAll Binary32.Finite sp.2 := by
            unfold clearEdgeScalarsCosted
            exact or3FoldNatCosted_const_inv
              (fun p : Array Binary32 × Array Binary32 =>
                p.1.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ∧
                Or2ArrayAll Binary32.Finite p.1 ∧
                p.2.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ∧
                Or2ArrayAll Binary32.Finite p.2)
              (Or3Config.forWire w).scalCount (ed.edgeRs, ed.edgeQs) _
              ⟨hEd.edgeRsSize, hEd.edgeRsFinite, hEd.edgeQsSize, hEd.edgeQsFinite⟩
              (fun _ p _ ⟨h1, h2, h3, h4⟩ => by
                rw [CostedWith.op_val]
                exact ⟨(setB32_size _ _ _).trans h1, or2ArrayAll_setB32 h2 _ or2Zero32_finite,
                  (setB32_size _ _ _).trans h3, or2ArrayAll_setB32 h4 _ or2Zero32_finite⟩)
          exact
            { edgeNextSize := (setU16_size _ _ _).trans hEd.edgeNextSize
              edgeNextValid := or2ArrayAll_setU16 hEd.edgeNextValid _ hNsPos
              edgeNextGenSize := (setU32_size _ _ _).trans hEd.edgeNextGenSize
              edgeHasNextSize := (setU8_size _ _ _).trans hEd.edgeHasNextSize
              edgeHasNextValid := or3ArrayAll_setU8 hEd.edgeHasNextValid _ (by decide)
              edgeDetProbSize := (setB32_size _ _ _).trans hEd.edgeDetProbSize
              edgeDetProbNonneg := or2ArrayAll_setB32 hEd.edgeDetProbNonneg _ or2Zero32_nonneg
              edgeVisitsSize := (setU8_size _ _ _).trans hEd.edgeVisitsSize
              edgeVisitsValid := or3ArrayAll_setU8 hEd.edgeVisitsValid _ (by decide)
              edgeLastStepSize := (setU64_size _ _ _).trans hEd.edgeLastStepSize
              edgeR0Size := (setB32_size _ _ _).trans hEd.edgeR0Size
              edgeR0Finite := or2ArrayAll_setB32 hEd.edgeR0Finite _ or2Zero32_finite
              edgeRVarSize := (setB32_size _ _ _).trans hEd.edgeRVarSize
              edgeRVarNonneg := or2ArrayAll_setB32 hEd.edgeRVarNonneg _ or2Zero32_nonneg
              edgeQ0Size := (setB32_size _ _ _).trans hEd.edgeQ0Size
              edgeQ0Finite := or2ArrayAll_setB32 hEd.edgeQ0Finite _ or2Zero32_finite
              edgeRsSize := hScal.1
              edgeRsFinite := hScal.2.1
              edgeQsSize := hScal.2.2.1
              edgeQsFinite := hScal.2.2.2 })
    have hChWay : (if (scanNodeWays nodes baseIdx keyHash).hasEmpty
        then (scanNodeWays nodes baseIdx keyHash).emptyWay
        else (scanNodeWays nodes baseIdx keyHash).lruWay) < nWays := by
      split
      · exact hScanWay.2.1
      · exact hScanWay.2.2
    have hCh := hChosenLt _ hChWay
    let chIdx := baseIdx + (if (scanNodeWays nodes baseIdx keyHash).hasEmpty
      then (scanNodeWays nodes baseIdx keyHash).emptyWay
      else (scanNodeWays nodes baseIdx keyHash).lruWay)
    have hIn := hClearIn chIdx
    refine ⟨?_, hClearOut chIdx, hCh.2⟩
    exact
      { graphGenNe := hN.graphGenNe
        compositeIdle := hN.compositeIdle
        graphDetHitNonneg := hN.graphDetHitNonneg
        nodeKeySize := (setU64_size _ _ _).trans hN.nodeKeySize
        nodeGenSize := (setU32_size _ _ _).trans hN.nodeGenSize
        nodeLruSize := (setU64_size _ _ _).trans hN.nodeLruSize
        nodeVExpSize := (setB32_size _ _ _).trans hN.nodeVExpSize
        nodeVExpNonneg := or2ArrayAll_setB32 hN.nodeVExpNonneg _ or3One32_nonneg
        nodeRVarSize := (setB32_size _ _ _).trans hN.nodeRVarSize
        nodeRVarNonneg := or2ArrayAll_setB32 hN.nodeRVarNonneg _ or2Zero32_nonneg
        nodeInQSize := (setU8_size _ _ _).trans hN.nodeInQSize
        nodeInQValid := or3ArrayAll_setU8 hN.nodeInQValid _ (by decide)
        nodeInHeadSize := (setU8_size _ _ _).trans hN.nodeInHeadSize
        nodeInHeadValid := or3ArrayAll_setU8 hN.nodeInHeadValid _ (by decide)
        inEdgesSize := hIn.1
        inEdgesWf := hIn.2 }

theorem recordInEdge_preserves_wf (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (nodes : Or3GraphNodes) (v u : UInt16) (uGen : UInt32) (a : UInt16)
    (hN : Or3NodesWellFormed w stepIdx nodes)
    (hU : u.toNat < nStatesFor w.iface.maxActions.word.toNat)
    (hA : a.toNat < w.iface.maxActions.word.toNat) :
    Or3NodesWellFormed w stepIdx
      (recordInEdgeCosted (Or3Config.forWire w) nodes v u uGen a).val := by
  unfold recordInEdgeCosted
  dsimp only
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact hN
  · rw [or3CostedBind_val, CostedWith.ite_val]
    split
    · rw [CostedWith.op_val]; exact hN
    · rw [CostedWith.op_val]
      have hHMod : ((getU8 nodes.nodeInHead v.toNat).toNat % inDeg + 1) % inDeg < inDeg :=
        Nat.mod_lt _ (by unfold inDeg; decide)
      have hHByte : (((getU8 nodes.nodeInHead v.toNat).toNat % inDeg + 1) % inDeg).toUInt8.toNat < inDeg := by
        rw [Nat.toUInt8, UInt8.toNat_ofNat']
        change (((getU8 nodes.nodeInHead v.toNat).toNat % inDeg + 1) % inDeg) % 256 < inDeg
        rw [Nat.mod_eq_of_lt (Nat.lt_trans hHMod (by unfold inDeg; decide))]
        exact hHMod
      exact
        { hN with
          nodeInHeadSize := (setU8_size _ _ _).trans hN.nodeInHeadSize
          nodeInHeadValid := or3ArrayAll_setU8 hN.nodeInHeadValid _ hHByte
          inEdgesSize := (setInEdge_size _ _ _).trans hN.inEdgesSize
          inEdgesWf := or3ArrayAll_setInEdge hN.inEdgesWf _ ⟨hU, hA⟩ }

theorem pushFifo_preserves_wf (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (nodes : Or3GraphNodes) (fifo : Or3FifoAndPrev) (u : UInt16)
    (hN : Or3NodesWellFormed w stepIdx nodes) (hF : Or3FifoWellFormed w fifo) :
    let r := (pushFifoCosted (Or3Config.forWire w) nodes fifo u).val
    Or3NodesWellFormed w stepIdx r.nodes ∧ Or3FifoWellFormed w r.fifo ∧
    r.fifo.stepIdx = fifo.stepIdx := by
  dsimp only
  unfold pushFifoCosted
  dsimp only
  split
  · rw [CostedWith.op_val]; exact ⟨hN, hF, rfl⟩
  · rename_i hNotSkip
    rw [CostedWith.op_val]
    dsimp only
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, Nat.not_le] at hNotSkip
    have hULt : u.toNat < nStatesFor w.iface.maxActions.word.toNat := hNotSkip.1.1
    have hCntLt : fifo.fifoCount.toNat < qCap := hNotSkip.2
    have hTailMod : (fifo.fifoTail.toNat % qCap + 1) % qCap < qCap :=
      Nat.mod_lt _ (by unfold qCap; decide)
    have hTailU32 : ((fifo.fifoTail.toNat % qCap + 1) % qCap).toUInt32.toNat < qCap := by
      rw [Nat.toUInt32, UInt32.toNat_ofNat']
      change ((fifo.fifoTail.toNat % qCap + 1) % qCap) % 4294967296 < qCap
      rw [Nat.mod_eq_of_lt (Nat.lt_trans hTailMod (by unfold qCap; decide))]
      exact hTailMod
    have hCntInc : (fifo.fifoCount + 1).toNat ≤ qCap := by
      rw [UInt32.toNat_add, UInt32.toNat_one]
      have hQ : qCap = 1024 := rfl
      omega
    exact
      ⟨{ hN with
          nodeInQSize := (setU8_size _ _ _).trans hN.nodeInQSize
          nodeInQValid := or3ArrayAll_setU8 hN.nodeInQValid _ (by decide) },
       { hF with
          fifoQSize := (setU16_size _ _ _).trans hF.fifoQSize
          fifoQValid := or2ArrayAll_setU16 hF.fifoQValid _ hULt
          fifoTailLt := hTailU32
          fifoCountLe := hCntInc },
       rfl⟩

theorem backupEdge_preserves_wf (w : Acorn.Wire.WireInterface)
    (nodes : Or3GraphNodes) (edges : Or3GraphEdges) (u : UInt16) (a : Nat)
    (hE : Or3EdgesWellFormed w edges) :
    Or3EdgesWellFormed w (backupEdgeCosted (Or3Config.forWire w) nodes edges u a).val.edges := by
  unfold backupEdgeCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact hE
  · dsimp only
    rw [or3CostedBind_val, or3CostedBind_val, CostedWith.op_val]
    have hScal :
        ∀ (ed : Or3GraphEdges) (ei : Nat) (rel gam64 : Binary64) (hasNext : Bool) (nxt : UInt16)
          (initDiff : Binary32),
          Or3EdgesWellFormed w ed →
          let qs' := (backupEdgeScalarsCosted (Or3Config.forWire w) ed ei rel gam64 hasNext nxt
            ed.edgeQs initDiff).val.edgeQs
          qs'.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ∧
          Or2ArrayAll Binary32.Finite qs' := by
      intro ed ei rel gam64 hasNext nxt initDiff hEd
      unfold backupEdgeScalarsCosted
      exact or3FoldNatCosted_const_inv
        (fun p : BackupScalAcc =>
          p.edgeQs.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ∧
          Or2ArrayAll Binary32.Finite p.edgeQs)
        (Or3Config.forWire w).scalCount ⟨ed.edgeQs, initDiff⟩ _
        ⟨hEd.edgeQsSize, hEd.edgeQsFinite⟩
        (fun _ p _ ⟨hS, hF⟩ => by
          rw [or3CostedBind_val, CostedWith.op_val]
          exact ⟨(setB32_size _ _ _).trans hS, or2ArrayAll_setB32 hF _ (or3ProjectWeight_finite _)⟩)
    exact
      { hE with
        edgeQ0Size := (setB32_size _ _ _).trans hE.edgeQ0Size
        edgeQ0Finite := or2ArrayAll_setB32 hE.edgeQ0Finite _ (or3ProjectWeight_finite _)
        edgeQsSize := (hScal edges _ _ _ _ _ _ hE).1
        edgeQsFinite := (hScal edges _ _ _ _ _ _ hE).2 }

theorem evalEdgeExp_nonneg (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (stepIdx : UInt64) (u : UInt16) (a : Nat) :
    Nonneg32 (evalEdgeExp cfg nodes edges stepIdx u a) := by
  have hNov : ∀ (vis : UInt8) (s lst : UInt64), Nonneg32 (evalEdgeNov vis s lst) := by
    intro vis s lst
    unfold evalEdgeNov
    split
    · exact or3One32_nonneg
    · dsimp only
      by_cases hA : ((if lst ≤ s then s - lst else 0) == 0) = true
      · rw [ite_eq_left hA]; exact or2Zero32_nonneg
      · rw [ite_eq_right hA]; exact or2AdmitNonneg32_nonneg _
  have hMax : ∀ (x y : Binary32), Nonneg32 x → Nonneg32 y →
      Nonneg32 (if x.less y then y else x) := by
    intro x y hx hy
    split
    · exact hy
    · exact hx
  unfold evalEdgeExp
  split
  · exact or2Zero32_nonneg
  · dsimp only
    apply hMax
    · exact hNov _ _ _
    · split
      · split
        · exact or2AdmitNonneg32_nonneg _
        · exact or2Zero32_nonneg
      · exact or2Zero32_nonneg

theorem recomputeNodeVExp_nonneg (w : Acorn.Wire.WireInterface) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (stepIdx : UInt64) (u : UInt16) :
    Nonneg32 (recomputeNodeVExpCosted (Or3Config.forWire w) nodes edges stepIdx u).val := by
  unfold recomputeNodeVExpCosted
  exact or3FoldNatCosted_const_inv Nonneg32 w.iface.maxActions.word.toNat Binary32.zero _
    or2Zero32_nonneg (fun a best _ hB => by
      rw [CostedWith.op_val]
      split
      · exact evalEdgeExp_nonneg (Or3Config.forWire w) nodes edges stepIdx u a
      · exact hB)

theorem runFifoBackups_preserves_wf (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (nodes : Or3GraphNodes) (edges : Or3GraphEdges) (fifo : Or3FifoAndPrev)
    (hN : Or3NodesWellFormed w stepIdx nodes)
    (hE : Or3EdgesWellFormed w edges)
    (hF : Or3FifoWellFormed w fifo) :
    let r := (runFifoBackupsCosted (Or3Config.forWire w) nodes edges fifo).val
    Or3NodesWellFormed w stepIdx r.nodes ∧
    Or3EdgesWellFormed w r.edges ∧
    Or3FifoWellFormed w r.fifo ∧
    r.fifo.stepIdx = fifo.stepIdx := by
  dsimp only
  unfold runFifoBackupsCosted
  exact or3FoldNatCosted_const_inv
    (fun acc : Or3BackupAcc =>
      Or3NodesWellFormed w stepIdx acc.nodes ∧
      Or3EdgesWellFormed w acc.edges ∧
      Or3FifoWellFormed w acc.fifo ∧
      acc.fifo.stepIdx = fifo.stepIdx)
    kPlan ⟨nodes, edges, fifo⟩ _ ⟨hN, hE, hF, rfl⟩
    (fun _ acc _ ⟨hAN, hAE, hAF, hAS⟩ => by
      rw [CostedWith.ite_val]
      split
      · rw [CostedWith.op_val]; exact ⟨hAN, hAE, hAF, hAS⟩
      · rename_i hCntNe
        have hCntPos : 0 < acc.fifo.fifoCount.toNat := by
          by_cases h0 : 0 < acc.fifo.fifoCount.toNat
          · exact h0
          · exfalso
            apply hCntNe
            apply beq_iff_eq.mpr
            apply UInt32.toNat_inj.mp
            change acc.fifo.fifoCount.toNat = 0
            omega
        have hHeadMod : (acc.fifo.fifoHead.toNat % qCap + 1) % qCap < qCap :=
          Nat.mod_lt _ (by unfold qCap; decide)
        have hHeadU32 : ((acc.fifo.fifoHead.toNat % qCap + 1) % qCap).toUInt32.toNat < qCap := by
          rw [Nat.toUInt32, UInt32.toNat_ofNat']
          change ((acc.fifo.fifoHead.toNat % qCap + 1) % qCap) % 4294967296 < qCap
          rw [Nat.mod_eq_of_lt (Nat.lt_trans hHeadMod (by unfold qCap; decide))]
          exact hHeadMod
        have hCntDec : (acc.fifo.fifoCount - 1).toNat ≤ qCap := by
          have hGe1 : (1 : UInt32) ≤ acc.fifo.fifoCount := UInt32.le_iff_toNat_le.mpr hCntPos
          rw [UInt32.toNat_sub_of_le _ _ hGe1, UInt32.toNat_one]
          have := hAF.fifoCountLe; omega
        let headIdx := acc.fifo.fifoHead.toNat % qCap
        let v := getU16 acc.fifo.fifoQ headIdx
        let ff1 : Or3FifoAndPrev :=
          { acc.fifo with
            fifoHead := ((headIdx + 1) % qCap).toUInt32
            fifoCount := acc.fifo.fifoCount - 1 }
        let nd1 : Or3GraphNodes :=
          { acc.nodes with nodeInQ := setU8 acc.nodes.nodeInQ v.toNat 0 }
        have hAF1 : Or3FifoWellFormed w ff1 :=
          { hAF with fifoHeadLt := hHeadU32, fifoCountLe := hCntDec }
        have hAN1 : Or3NodesWellFormed w stepIdx nd1 :=
          { hAN with
            nodeInQSize := (setU8_size _ _ _).trans hAN.nodeInQSize
            nodeInQValid := or3ArrayAll_setU8 hAN.nodeInQValid _ (by decide) }
        rw [CostedWith.ite_val]
        split
        · rw [CostedWith.op_val]; exact ⟨hAN1, hAE, hAF1, hAS⟩
        · let nd2 : Or3GraphNodes := { nd1 with diagPlanBackups := satIncU64 nd1.diagPlanBackups }
          have hAN2 : Or3NodesWellFormed w stepIdx nd2 := { hAN1 with }
          refine or3FoldNatCosted_const_inv
            (fun iAcc : Or3BackupAcc =>
              Or3NodesWellFormed w stepIdx iAcc.nodes ∧
              Or3EdgesWellFormed w iAcc.edges ∧
              Or3FifoWellFormed w iAcc.fifo ∧
              iAcc.fifo.stepIdx = fifo.stepIdx)
            inDeg ⟨nd2, acc.edges, ff1⟩ _ ⟨hAN2, hAE, hAF1, hAS⟩ ?_
          intro i iAcc _ ⟨hIN, hIE, hIF, hIS⟩
          unfold backupOneInEdgeCosted
          rw [CostedWith.ite_val]
          split
          · rw [CostedWith.op_val]; exact ⟨hIN, hIE, hIF, hIS⟩
          · rw [or3CostedBind_val, or3CostedBind_val, CostedWith.ite_val]
            let ie := getInEdge iAcc.nodes.inEdges (v.toNat * inDeg + i)
            have hIE' := backupEdge_preserves_wf w iAcc.nodes iAcc.edges ie.src ie.act.toNat hIE
            have hNewExp := recomputeNodeVExp_nonneg w iAcc.nodes
              (backupEdgeCosted (Or3Config.forWire w) iAcc.nodes iAcc.edges ie.src ie.act.toNat).val.edges
              iAcc.fifo.stepIdx ie.src
            let uNewE := (recomputeNodeVExpCosted (Or3Config.forWire w) iAcc.nodes
              (backupEdgeCosted (Or3Config.forWire w) iAcc.nodes iAcc.edges ie.src ie.act.toNat).val.edges
              iAcc.fifo.stepIdx ie.src).val
            have hIN1 : Or3NodesWellFormed w stepIdx
                { iAcc.nodes with nodeVExp := setB32 iAcc.nodes.nodeVExp ie.src.toNat uNewE } :=
              { hIN with
                nodeVExpSize := (setB32_size _ _ _).trans hIN.nodeVExpSize
                nodeVExpNonneg := or2ArrayAll_setB32 hIN.nodeVExpNonneg _ hNewExp }
            split
            · rw [or3CostedBind_val, CostedWith.op_val]
              have hP := pushFifo_preserves_wf w stepIdx _ iAcc.fifo ie.src hIN1 hIF
              exact ⟨hP.1, hIE', hP.2.1, hP.2.2.trans hIS⟩
            · rw [CostedWith.op_val]; exact ⟨hIN1, hIE', hIF, hIS⟩)

theorem updatePlanner_preserves_wf (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (nodes : Or3GraphNodes) (edges : Or3GraphEdges) (fifo : Or3FifoAndPrev)
    (curNode : UInt16) (rewNorm : Binary32)
    (hStepGt : or3MinEvalSeen < stepIdx.toNat)
    (hN : Or3NodesWellFormed w stepIdx nodes)
    (hE : Or3EdgesWellFormed w edges)
    (hF : Or3FifoWellFormed w fifo) :
    let r := (updatePlannerCosted (Or3Config.forWire w) nodes edges fifo curNode rewNorm).val
    Or3NodesWellFormed w stepIdx r.nodes ∧
    Or3EdgesWellFormed w r.edges ∧
    Or3FifoWellFormed w r.fifo ∧
    r.fifo.stepIdx = fifo.stepIdx := by
  dsimp only
  unfold updatePlannerCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact ⟨hN, hE, hF, rfl⟩
  · rename_i hValid
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne, not_or,
      Nat.not_le] at hValid
    obtain ⟨⟨⟨⟨⟨_, hPrevLt⟩, hPaLt⟩, hCurLt⟩, _⟩, _⟩ := hValid
    rw [or3CostedBind_val, or3CostedBind_val]
    have hNodes1 : Or3NodesWellFormed w stepIdx
        (checkCompositeCtrlCosted (Or3Config.forWire w) nodes edges fifo.prevNode curNode
          fifo.prevActPlan.toNat).val := by
      unfold checkCompositeCtrlCosted
      rw [CostedWith.ite_val]
      split
      · rw [CostedWith.op_val]; exact hN
      · rw [or3CostedBind_val]
        split
        · rw [CostedWith.op_val]
          exact { hN with compositeIdle := fun hLe => absurd hLe (Nat.not_le.mpr hStepGt) }
        · rw [CostedWith.op_val]; exact hN
    let nodes1 := (checkCompositeCtrlCosted (Or3Config.forWire w) nodes edges fifo.prevNode
      curNode fifo.prevActPlan.toNat).val
    have hRew :
        let rwOut := (updatePlannerRewardCosted (Or3Config.forWire w) nodes1 edges
          fifo.prevScalBuf fifo.prevNode
          (fifo.prevNode.toNat * (Or3Config.forWire w).actCount + fifo.prevActPlan.toNat)
          fifo.stepIdx rewNorm).val
        Or3NodesWellFormed w stepIdx rwOut.1 ∧ Or3EdgesWellFormed w rwOut.2 := by
      unfold updatePlannerRewardCosted
      rw [CostedWith.ite_val]
      split
      · rw [CostedWith.op_val]; exact ⟨hNodes1, hE⟩
      · rw [or3CostedBind_val, or3CostedBind_val, CostedWith.op_val]
        have hN2 : ∀ (v : Binary32), Nonneg32 v →
            Or3NodesWellFormed w stepIdx
              (if 2 ≤ (satIncVisit (getU8 edges.edgeVisits
                  (fifo.prevNode.toNat * (Or3Config.forWire w).actCount + fifo.prevActPlan.toNat))).toNat
               then { nodes1 with nodeRVar := setB32 nodes1.nodeRVar fifo.prevNode.toNat v }
               else nodes1) := by
          intro v hv
          split
          · exact { hNodes1 with
              nodeRVarSize := (setB32_size _ _ _).trans hNodes1.nodeRVarSize
              nodeRVarNonneg := or2ArrayAll_setB32 hNodes1.nodeRVarNonneg _ hv }
          · exact hNodes1
        have hRs :
            ∀ (stepRs : Binary64),
            let rs' := (CostedWith.ite (decide (0 < (Or3Config.forWire w).scalCount))
              (fun _ => updateEdgeRsCosted (Or3Config.forWire w).scalCount
                ((fifo.prevNode.toNat * (Or3Config.forWire w).actCount + fifo.prevActPlan.toNat) *
                  (Or3Config.forWire w).scalCount) edges.edgeRs fifo.prevScalBuf stepRs)
              (fun _ => CostedWith.op .edgeUpdate edges.edgeRs)).val
            rs'.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ∧
            Or2ArrayAll Binary32.Finite rs' := by
          intro stepRs
          rw [CostedWith.ite_val]
          split
          · unfold updateEdgeRsCosted
            exact or3FoldNatCosted_const_inv
              (fun arr : Array Binary32 =>
                arr.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ∧
                Or2ArrayAll Binary32.Finite arr)
              (Or3Config.forWire w).scalCount edges.edgeRs _ ⟨hE.edgeRsSize, hE.edgeRsFinite⟩
              (fun _ arr _ ⟨hS, hFi⟩ => by
                rw [CostedWith.op_val]
                split
                · exact ⟨hS, hFi⟩
                · exact ⟨(setB32_size _ _ _).trans hS,
                    or2ArrayAll_setB32 hFi _ (or3ProjectTd_finite _)⟩)
          · rw [CostedWith.op_val]; exact ⟨hE.edgeRsSize, hE.edgeRsFinite⟩
        exact ⟨hN2 _ (or2AdmitNonneg32_nonneg _),
          { hE with
            edgeVisitsSize := (setU8_size _ _ _).trans hE.edgeVisitsSize
            edgeVisitsValid := or3ArrayAll_setU8 hE.edgeVisitsValid _ (satIncVisit_le _)
            edgeLastStepSize := (setU64_size _ _ _).trans hE.edgeLastStepSize
            edgeR0Size := (setB32_size _ _ _).trans hE.edgeR0Size
            edgeR0Finite := or2ArrayAll_setB32 hE.edgeR0Finite _ (or3ProjectTd_finite _)
            edgeRVarSize := (setB32_size _ _ _).trans hE.edgeRVarSize
            edgeRVarNonneg := or2ArrayAll_setB32 hE.edgeRVarNonneg _ (or2AdmitNonneg32_nonneg _)
            edgeRsSize := (hRs _).1
            edgeRsFinite := (hRs _).2 }⟩
    let rwOut := (updatePlannerRewardCosted (Or3Config.forWire w) nodes1 edges
      fifo.prevScalBuf fifo.prevNode
      (fifo.prevNode.toNat * (Or3Config.forWire w).actCount + fifo.prevActPlan.toNat)
      fifo.stepIdx rewNorm).val
    let ei := fifo.prevNode.toNat * (Or3Config.forWire w).actCount + fifo.prevActPlan.toNat
    let detRate64 := or2Widen or3EtaLin
    let omDet64 := or2Sub64 PortableTrig.one64 detRate64
    let wasDetEdge :=
      getU8 rwOut.2.edgeHasNext ei == 2 && !(getB32 rwOut.2.edgeDetProb ei).less or3DetThresh
    let edgeMatched :=
      getU8 rwOut.2.edgeHasNext ei != 0 &&
      getU16 rwOut.2.edgeNext ei == curNode &&
      getU32 rwOut.2.edgeNextGen ei == getU32 rwOut.1.nodeGen curNode.toNat
    let trigPair : Or3GraphNodes × Bool :=
      if wasDetEdge then
        let gUpd :=
          if edgeMatched then or2Add64 (or2Mul64 omDet64 (or2Widen rwOut.1.graphDetHit)) detRate64
          else or2Mul64 omDet64 (or2Widen rwOut.1.graphDetHit)
        let gHit' := or2AdmitNonneg32 (or2Narrow gUpd)
        let gSeen' := satIncU64 rwOut.1.graphDetSeen
        let trig := rwOut.1.diagNodeEvictions == 0 &&
          decide (tStale ≤ gSeen'.toNat) && gHit'.less or3DetThresh
        ({ rwOut.1 with graphDetHit := gHit', graphDetSeen := gSeen' }, trig)
      else (rwOut.1, false)
    let nodes3 : Or3GraphNodes := trigPair.1
    have hNodes3 : Or3NodesWellFormed w stepIdx nodes3 := by
      dsimp only [nodes3, trigPair]
      split
      · exact { hRew.1 with graphDetHitNonneg := or2AdmitNonneg32_nonneg _ }
      · exact hRew.1
    rw [CostedWith.ite_val]
    by_cases hTrig : trigPair.2 = true
    · rw [ite_eq_left hTrig, or3CostedBind_val, CostedWith.op_val]
      have hRst := resetGraph_restores_invariants w stepIdx nodes3 rwOut.2 fifo hNodes3 hRew.2 hF
      exact ⟨hRst.1, hRst.2.1, hRst.2.2.1, hRst.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    · rw [ite_eq_right hTrig, or3CostedBind_val]
      have hOldNxt : (getU16 rwOut.2.edgeNext ei).toNat <
          nStatesFor w.iface.maxActions.word.toNat :=
        getU16_prop hRew.2.edgeNextValid (nStatesFor_pos _) _
      have hOldHas : (getU8 rwOut.2.edgeHasNext ei).toNat ≤ 2 :=
        getU8_prop hRew.2.edgeHasNextValid (by decide) _
      have hTr := edgeHasNext_domain_and_transition (nStatesFor w.iface.maxActions.word.toNat)
        curNode (getU16 rwOut.2.edgeNext ei)
        (getU32 rwOut.1.nodeGen curNode.toNat) (getU32 rwOut.2.edgeNextGen ei)
        (getU8 rwOut.2.edgeHasNext ei) (getB32 rwOut.2.edgeDetProb ei)
        hCurLt hOldNxt hOldHas
      let trOut := stepEdgeTransition curNode (getU32 rwOut.1.nodeGen curNode.toNat)
        (getU16 rwOut.2.edgeNext ei) (getU32 rwOut.2.edgeNextGen ei)
        (getU8 rwOut.2.edgeHasNext ei) (getB32 rwOut.2.edgeDetProb ei)
      have hE3 : Or3EdgesWellFormed w
          { rwOut.2 with
            edgeNext := setU16 rwOut.2.edgeNext ei trOut.edgeNext
            edgeNextGen := setU32 rwOut.2.edgeNextGen ei trOut.edgeNextGen
            edgeHasNext := setU8 rwOut.2.edgeHasNext ei trOut.edgeHasNext
            edgeDetProb := setB32 rwOut.2.edgeDetProb ei trOut.edgeDetProb } :=
        { hRew.2 with
          edgeNextSize := (setU16_size _ _ _).trans hRew.2.edgeNextSize
          edgeNextValid := or2ArrayAll_setU16 hRew.2.edgeNextValid _ hTr.1
          edgeNextGenSize := (setU32_size _ _ _).trans hRew.2.edgeNextGenSize
          edgeHasNextSize := (setU8_size _ _ _).trans hRew.2.edgeHasNextSize
          edgeHasNextValid := or3ArrayAll_setU8 hRew.2.edgeHasNextValid _ hTr.2.1
          edgeDetProbSize := (setB32_size _ _ _).trans hRew.2.edgeDetProbSize
          edgeDetProbNonneg := or2ArrayAll_setB32 hRew.2.edgeDetProbNonneg _ hTr.2.2.1 }
      let e3 : Or3GraphEdges :=
        { rwOut.2 with
          edgeNext := setU16 rwOut.2.edgeNext ei trOut.edgeNext
          edgeNextGen := setU32 rwOut.2.edgeNextGen ei trOut.edgeNextGen
          edgeHasNext := setU8 rwOut.2.edgeHasNext ei trOut.edgeHasNext
          edgeDetProb := setB32 rwOut.2.edgeDetProb ei trOut.edgeDetProb }
      have hNodes4 : Or3NodesWellFormed w stepIdx
          (CostedWith.ite (!trOut.edgeDetProb.less or3DetThresh && curNode != fifo.prevNode)
            (fun _ => recordInEdgeCosted (Or3Config.forWire w) nodes3 curNode
              fifo.prevNode fifo.prevNodeGen fifo.prevActPlan.toNat.toUInt16)
            (fun _ => CostedWith.op .edgeUpdate nodes3)).val := by
        rw [CostedWith.ite_val]
        split
        · have hActLe : w.iface.maxActions.word.toNat ≤ 4096 := w.actionsBounded
          have hPaLt' : fifo.prevActPlan.toNat < w.iface.maxActions.word.toNat := hPaLt
          have hPaU16 : fifo.prevActPlan.toNat.toUInt16.toNat < w.iface.maxActions.word.toNat := by
            rw [Nat.toUInt16, UInt16.toNat_ofNat']
            change fifo.prevActPlan.toNat % 65536 < w.iface.maxActions.word.toNat
            rw [Nat.mod_eq_of_lt (by omega)]
            exact hPaLt'
          exact recordInEdge_preserves_wf w stepIdx nodes3 curNode fifo.prevNode fifo.prevNodeGen _
            hNodes3 hPrevLt hPaU16
        · rw [CostedWith.op_val]; exact hNodes3
      let nodes4 :=
        (CostedWith.ite (!trOut.edgeDetProb.less or3DetThresh && curNode != fifo.prevNode)
          (fun _ => recordInEdgeCosted (Or3Config.forWire w) nodes3 curNode
            fifo.prevNode fifo.prevNodeGen fifo.prevActPlan.toNat.toUInt16)
          (fun _ => CostedWith.op .edgeUpdate nodes3)).val
      unfold finishPlannerBackupsCosted
      rw [CostedWith.ite_val]
      split
      · rw [CostedWith.op_val]; exact ⟨hNodes4, hE3, hF, rfl⟩
      · simp only [or3CostedBind_val, CostedWith.op_val]
        have hBE := backupEdge_preserves_wf w nodes4 e3 fifo.prevNode fifo.prevActPlan.toNat hE3
        let bOut := (backupEdgeCosted (Or3Config.forWire w) nodes4 e3 fifo.prevNode
          fifo.prevActPlan.toNat).val
        have hNewE := recomputeNodeVExp_nonneg w nodes4 bOut.edges fifo.stepIdx fifo.prevNode
        let newExp := (recomputeNodeVExpCosted (Or3Config.forWire w) nodes4 bOut.edges
          fifo.stepIdx fifo.prevNode).val
        let nodes5 : Or3GraphNodes :=
          { nodes4 with nodeVExp := setB32 nodes4.nodeVExp fifo.prevNode.toNat newExp }
        have hNodes5 : Or3NodesWellFormed w stepIdx nodes5 :=
          { hNodes4 with
            nodeVExpSize := (setB32_size _ _ _).trans hNodes4.nodeVExpSize
            nodeVExpNonneg := or2ArrayAll_setB32 hNodes4.nodeVExpNonneg _ hNewE }
        let dExp := abs32 (or2Admit32 (or2Sub32 newExp (getB32 nodes4.nodeVExp fifo.prevNode.toNat)))
        have hPush :
            let p := (CostedWith.ite (or3TieWindow.less bOut.maxDiff || or3TieWindow.less dExp)
              (fun _ => pushFifoCosted (Or3Config.forWire w) nodes5 fifo fifo.prevNode)
              (fun _ => CostedWith.op .backup ⟨nodes5, fifo⟩)).val
            Or3NodesWellFormed w stepIdx p.nodes ∧ Or3FifoWellFormed w p.fifo ∧
            p.fifo.stepIdx = fifo.stepIdx := by
          rw [CostedWith.ite_val]
          split
          · exact pushFifo_preserves_wf w stepIdx nodes5 fifo fifo.prevNode hNodes5 hF
          · rw [CostedWith.op_val]; exact ⟨hNodes5, hF, rfl⟩
        let pushed := (CostedWith.ite (or3TieWindow.less bOut.maxDiff || or3TieWindow.less dExp)
          (fun _ => pushFifoCosted (Or3Config.forWire w) nodes5 fifo fifo.prevNode)
          (fun _ => CostedWith.op .backup ⟨nodes5, fifo⟩)).val
        have hRun := runFifoBackups_preserves_wf w stepIdx pushed.nodes bOut.edges pushed.fifo
          hPush.1 hBE hPush.2.1
        exact ⟨hRun.1, hRun.2.1, hRun.2.2.1, hRun.2.2.2.trans hPush.2.2⟩

theorem or3PrePlan_preserves_wf (w : Acorn.Wire.WireInterface) (st : Or3State)
    (chan : Or2ChanBank) (prevToks : Array Or2PrevTok) (cur : Or2StepCache)
    (hasPrev : Bool) (pa : Nat) (rewNorm : Binary32) (qMf : Array Binary32)
    (hWf : Or3WellFormed w st) :
    let pre := (or3PrePlanCosted (Or3Config.forWire w) st chan prevToks cur hasPrev pa rewNorm qMf).val
    let stepNext := satIncU64 st.fifo.stepIdx
    Or3DiscoverWellFormed w stepNext pre.state.disc ∧
    Or3NodesWellFormed w stepNext pre.state.nodes ∧
    Or3EdgesWellFormed w pre.state.edges ∧
    Or3FifoWellFormed w pre.state.fifo ∧
    pre.state.fifo.stepIdx = st.fifo.stepIdx ∧
    (pre.planActive = true → pre.curNode.toNat < nStatesFor w.iface.maxActions.word.toNat) ∧
    (st.fifo.stepIdx.toNat < or3MinEvalSeen →
      pre.state.disc.ctrlChans.size = 0 ∧
      pre.state.disc.activeSetHash = 0 ∧
      pre.planActive = false ∧
      pre.qVals = qMf ∧
      pre.state.nodes = st.nodes ∧
      pre.state.edges = st.edges ∧
      pre.state.fifo = st.fifo ∧
      pre.state.nodes.compositeControllable = false ∧
      pre.state.fifo.hasPrevNode = false) := by
  dsimp only
  let stepNext := satIncU64 st.fifo.stepIdx
  have hStepLe : st.fifo.stepIdx.toNat ≤ stepNext.toNat := satIncU64_le st.fifo.stepIdx
  unfold or3PrePlanCosted
  rw [or3CostedBind_val]
  have hSt1 :
      let st1 := (CostedWith.ite (hasPrev && st.fifo.stepIdx != 0)
        (fun _ =>
          CostedWith.bind
            (updateStateChannelsCosted (Or3Config.forWire w) chan.chans chan.nChans prevToks
              cur.curToks st.fifo.stepIdx pa st.disc)
            fun (disc1, hashChanged) =>
              CostedWith.ite hashChanged
                (fun _ =>
                  CostedWith.bind
                    (resetGraphCosted (Or3Config.forWire w) st.nodes st.edges st.fifo)
                    fun rst => CostedWith.op .scalarOp (Or3State.mk disc1 rst.nodes rst.edges rst.fifo))
                (fun _ => CostedWith.op .scalarOp (Or3State.mk disc1 st.nodes st.edges st.fifo)))
        (fun _ => CostedWith.op .scalarOp st)).val
      Or3DiscoverWellFormed w stepNext st1.disc ∧
      Or3NodesWellFormed w stepNext st1.nodes ∧
      Or3EdgesWellFormed w st1.edges ∧
      Or3FifoWellFormed w st1.fifo ∧
      st1.fifo.stepIdx = st.fifo.stepIdx ∧
      (stepNext.toNat ≤ or3MinEvalSeen →
        st1.nodes = st.nodes ∧ st1.edges = st.edges ∧ st1.fifo = st.fifo) := by
    rw [CostedWith.ite_val]
    split
    · rename_i hDoPrev
      simp only [Bool.and_eq_true, bne_iff_ne] at hDoPrev
      rw [or3CostedBind_val, CostedWith.ite_val]
      have hD1 := updateStateChannels_preserves_wf_and_idle w chan.chans chan.nChans prevToks
        cur.curToks st.fifo.stepIdx pa st.disc hDoPrev.2 hWf.discWf
      split
      · rename_i hHashCh
        rw [or3CostedBind_val, CostedWith.op_val]
        have hR := resetGraph_restores_invariants w stepNext st.nodes st.edges st.fifo
          (nodes_wf_mono hStepLe hWf.nodesWf) hWf.edgesWf hWf.fifoWf
        refine ⟨hD1.1, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
        intro hLe
        have hF := hD1.2 hLe
        rw [hF] at hHashCh
        cases hHashCh
      · rw [CostedWith.op_val]
        exact ⟨hD1.1, nodes_wf_mono hStepLe hWf.nodesWf, hWf.edgesWf, hWf.fifoWf, rfl,
          fun _ => ⟨rfl, rfl, rfl⟩⟩
    · rw [CostedWith.op_val]
      exact ⟨discover_wf_mono hStepLe hWf.discWf, nodes_wf_mono hStepLe hWf.nodesWf,
        hWf.edgesWf, hWf.fifoWf, rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  have hStepNextLt : st.fifo.stepIdx.toNat < or3MinEvalSeen → stepNext.toNat ≤ or3MinEvalSeen := by
    intro hLt
    have hMax : or2U64Max.toNat = 2 ^ 64 - 1 := by decide
    have hM16 : or3MinEvalSeen = 16 := rfl
    have hNe : (st.fifo.stepIdx == or2U64Max) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq; rw [heq, hMax] at hLt; omega
    have hInc : stepNext.toNat = st.fifo.stepIdx.toNat + 1 := by
      change (satIncU64 st.fifo.stepIdx).toNat = st.fifo.stepIdx.toNat + 1
      unfold satIncU64
      simp only [hNe, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_one]
      omega
    omega
  rw [CostedWith.ite_val]
  split
  · rename_i hEmpty
    rw [CostedWith.op_val]
    refine ⟨hSt1.1, hSt1.2.1, hSt1.2.2.1, hSt1.2.2.2.1, hSt1.2.2.2.2.1,
      (fun h => by cases h), (fun hLt => ?_)⟩
    have hNLe := hStepNextLt hLt
    have hUnch := hSt1.2.2.2.2.2 hNLe
    exact ⟨hSt1.1.ctrlChansIdle hNLe, hSt1.1.activeHashIdle hNLe, rfl, rfl,
      hUnch.1, hUnch.2.1, hUnch.2.2,
      hSt1.2.1.compositeIdle hNLe,
      hSt1.2.2.2.1.hasPrevIdle (by rw [hSt1.2.2.2.2.1]; omega)⟩
  · rename_i hNotEmpty
    have hStepNextGt : or3MinEvalSeen < stepNext.toNat := by
      by_cases hGt : or3MinEvalSeen < stepNext.toNat
      · exact hGt
      · exfalso
        have h0 := hSt1.1.ctrlChansIdle (Nat.le_of_not_lt hGt)
        exact hNotEmpty (Array.isEmpty_iff_size_eq_zero.mpr h0)
    simp only [or3CostedBind_val, CostedWith.op_val]
    let st1 := (CostedWith.ite (hasPrev && st.fifo.stepIdx != 0)
      (fun _ =>
        CostedWith.bind
          (updateStateChannelsCosted (Or3Config.forWire w) chan.chans chan.nChans prevToks
            cur.curToks st.fifo.stepIdx pa st.disc)
          fun (disc1, hashChanged) =>
            CostedWith.ite hashChanged
              (fun _ =>
                CostedWith.bind
                  (resetGraphCosted (Or3Config.forWire w) st.nodes st.edges st.fifo)
                  fun rst => CostedWith.op .scalarOp (Or3State.mk disc1 rst.nodes rst.edges rst.fifo))
              (fun _ => CostedWith.op .scalarOp (Or3State.mk disc1 st.nodes st.edges st.fifo)))
      (fun _ => CostedWith.op .scalarOp st)).val
    let zKey := (computeStateKeyCosted chan.chans st1.disc.ctrl cur.curPresent cur.curSlotVal
      st1.disc.ctrlChans st1.disc.activeSetHash).val
    have hNa := findOrAllocNode_preserves_wf w stepNext st1.fifo.stepIdx st1.nodes st1.edges zKey
      hSt1.2.1 hSt1.2.2.1
    let na := (findOrAllocNodeCosted (Or3Config.forWire w) st1.nodes st1.edges st1.fifo.stepIdx zKey).val
    have hSt2 :
        let p2 := (CostedWith.ite (hasPrev && st.fifo.stepIdx != 0)
          (fun _ =>
            CostedWith.bind
              (updatePlannerCosted (Or3Config.forWire w) na.nodes na.edges st1.fifo na.node rewNorm)
              fun pl =>
                CostedWith.ite pl.wasReset
                  (fun _ =>
                    CostedWith.bind
                      (findOrAllocNodeCosted (Or3Config.forWire w) pl.nodes pl.edges pl.fifo.stepIdx zKey)
                      fun na2 => CostedWith.op .scalarOp (Or3State.mk st1.disc na2.nodes na2.edges pl.fifo, na2.node))
                  (fun _ => CostedWith.op .scalarOp (Or3State.mk st1.disc pl.nodes pl.edges pl.fifo, na.node)))
          (fun _ => CostedWith.op .scalarOp (Or3State.mk st1.disc na.nodes na.edges st1.fifo, na.node))).val
        Or3DiscoverWellFormed w stepNext p2.1.disc ∧
        Or3NodesWellFormed w stepNext p2.1.nodes ∧
        Or3EdgesWellFormed w p2.1.edges ∧
        Or3FifoWellFormed w p2.1.fifo ∧
        p2.1.fifo.stepIdx = st.fifo.stepIdx ∧
        p2.2.toNat < nStatesFor w.iface.maxActions.word.toNat := by
      rw [CostedWith.ite_val]
      split
      · rw [or3CostedBind_val, CostedWith.ite_val]
        have hPl := updatePlanner_preserves_wf w stepNext na.nodes na.edges st1.fifo na.node rewNorm
          hStepNextGt hNa.1 hNa.2.1 hSt1.2.2.2.1
        split
        · rw [or3CostedBind_val, CostedWith.op_val]
          let pl := (updatePlannerCosted (Or3Config.forWire w) na.nodes na.edges st1.fifo na.node rewNorm).val
          have hNa2 := findOrAllocNode_preserves_wf w stepNext pl.fifo.stepIdx pl.nodes pl.edges zKey hPl.1 hPl.2.1
          exact ⟨hSt1.1, hNa2.1, hNa2.2.1, hPl.2.2.1, hPl.2.2.2.trans hSt1.2.2.2.2.1, hNa2.2.2⟩
        · rw [CostedWith.op_val]
          exact ⟨hSt1.1, hPl.1, hPl.2.1, hPl.2.2.1, hPl.2.2.2.trans hSt1.2.2.2.2.1, hNa.2.2⟩
      · rw [CostedWith.op_val]
        exact ⟨hSt1.1, hNa.1, hNa.2.1, hSt1.2.2.2.1, hSt1.2.2.2.2.1, hNa.2.2⟩
    exact ⟨hSt2.1, hSt2.2.1, hSt2.2.2.1, hSt2.2.2.2.1, hSt2.2.2.2.2.1,
      fun _ => hSt2.2.2.2.2.2,
      fun hLt => absurd (hStepNextLt hLt) (Nat.not_le.mpr hStepNextGt)⟩

theorem or3PostStep_preserves_wf (w : Acorn.Wire.WireInterface)
    (st : Or3State) (qVals : Array Binary32)
    (mask : Acorn.Poly.ActionMask w.iface.maxActions)
    (curScal : Array Binary32) (planActive : Bool) (curNode : UInt16) (action : Nat)
    (hD : Or3DiscoverWellFormed w (satIncU64 st.fifo.stepIdx) st.disc)
    (hN : Or3NodesWellFormed w (satIncU64 st.fifo.stepIdx) st.nodes)
    (hE : Or3EdgesWellFormed w st.edges)
    (hF : Or3FifoWellFormed w st.fifo)
    (hScalSz : curScal.size = scalCountFor w)
    (hScalFin : Or2ArrayAll Binary32.Finite curScal)
    (hIdle : (satIncU64 st.fifo.stepIdx).toNat ≤ or3MinEvalSeen → planActive = false) :
    let st' := (or3PostStepCosted (Or3Config.forWire w) st qVals mask curScal planActive curNode action).val
    Or3WellFormed w st' ∧ st'.fifo.stepIdx = satIncU64 st.fifo.stepIdx := by
  dsimp only
  unfold or3PostStepCosted
  rw [or3CostedBind_val, CostedWith.op_val]
  have hPi := recordPolicyPi_preserves_wf qVals mask
  have hDisc' : Or3DiscoverWellFormed w (satIncU64 st.fifo.stepIdx)
      { st.disc with prevPolicyPi := (recordPolicyPiCosted qVals mask).val } :=
    { hD with prevPolicyPiSize := hPi.1, prevPolicyPiNonneg := hPi.2 }
  by_cases hCan : (planActive && decide (curNode.toNat < (Or3Config.forWire w).nStates) &&
      decide (action < (Or3Config.forWire w).actCount)) = true
  · rw [ite_eq_left hCan]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCan
    have hActLe : w.iface.maxActions.word.toNat ≤ 4096 := w.actionsBounded
    have hActU32 : action.toUInt32.toNat < w.iface.maxActions.word.toNat := by
      have hALt : action < w.iface.maxActions.word.toNat := hCan.2
      rw [Nat.toUInt32, UInt32.toNat_ofNat']
      change action % 4294967296 < w.iface.maxActions.word.toNat
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hALt
    refine ⟨⟨hDisc', hN, hE, ?_⟩, rfl⟩
    exact
      { hF with
        prevNodeLt := hCan.1.2
        prevActLt := hActU32
        hasPrevIdle := fun hLe => by
          have hP := hIdle hLe
          rw [hP] at hCan
          cases hCan.1.1
        prevScalSize := hScalSz
        prevScalFinite := hScalFin }
  · rw [ite_eq_right hCan]
    refine ⟨⟨hDisc', hN, hE, ?_⟩, rfl⟩
    exact
      { hF with
        prevNodeLt := nStatesFor_pos _
        prevActLt := w.iface.maxActions.positive
        hasPrevIdle := fun _ => rfl
        prevScalSize := hScalSz
        prevScalFinite := hScalFin }

theorem or3PostStep_nodes_edges_eq {maxActions : Word.Count} (cfg : Or3Config)
    (st : Or3State) (qVals : Array Binary32) (mask : Acorn.Poly.ActionMask maxActions)
    (curScal : Array Binary32) (planActive : Bool) (curNode : UInt16) (action : Nat) :
    let post := (or3PostStepCosted cfg st qVals mask curScal planActive curNode action).val
    post.nodes = st.nodes ∧ post.edges = st.edges := by
  dsimp only
  unfold or3PostStepCosted
  rw [or3CostedBind_val, CostedWith.op_val]
  exact ⟨rfl, rfl⟩

theorem or3_idle_lt16 (w : Acorn.Wire.WireInterface) (st : Or3State)
    (chan : Or2ChanBank) (prevToks : Array Or2PrevTok) (cur : Or2StepCache)
    (hasPrev : Bool) (pa : Nat) (rewNorm : Binary32) (qMf : Array Binary32)
    (mask : Acorn.Poly.ActionMask w.iface.maxActions) (action : Nat)
    (hWf : Or3WellFormed w st) (hLt : st.fifo.stepIdx.toNat < or3MinEvalSeen) :
    let pre := (or3PrePlanCosted (Or3Config.forWire w) st chan prevToks cur hasPrev pa rewNorm qMf).val
    let post := (or3PostStepCosted (Or3Config.forWire w) pre.state pre.qVals mask cur.curScal
      pre.planActive pre.curNode action).val
    st.disc.ctrlChans.size = 0 ∧
    st.disc.activeSetHash = 0 ∧
    pre.state.disc.ctrlChans.size = 0 ∧
    pre.state.disc.activeSetHash = 0 ∧
    pre.planActive = false ∧
    pre.qVals = qMf ∧
    pre.state.nodes = st.nodes ∧
    pre.state.edges = st.edges ∧
    pre.state.fifo = st.fifo ∧
    pre.state.nodes.compositeControllable = false ∧
    pre.state.fifo.hasPrevNode = false ∧
    post.nodes = st.nodes ∧
    post.edges = st.edges := by
  have hPre := or3PrePlan_preserves_wf w st chan prevToks cur hasPrev pa rewNorm qMf hWf
  have hIdle := hPre.2.2.2.2.2.2 hLt
  have hPost := or3PostStep_nodes_edges_eq (Or3Config.forWire w)
    (or3PrePlanCosted (Or3Config.forWire w) st chan prevToks cur hasPrev pa rewNorm qMf).val.state
    (or3PrePlanCosted (Or3Config.forWire w) st chan prevToks cur hasPrev pa rewNorm qMf).val.qVals
    mask cur.curScal
    (or3PrePlanCosted (Or3Config.forWire w) st chan prevToks cur hasPrev pa rewNorm qMf).val.planActive
    (or3PrePlanCosted (Or3Config.forWire w) st chan prevToks cur hasPrev pa rewNorm qMf).val.curNode
    action
  exact ⟨hWf.discWf.ctrlChansIdle (Nat.le_of_lt hLt),
    hWf.discWf.activeHashIdle (Nat.le_of_lt hLt),
    hIdle.1, hIdle.2.1, hIdle.2.2.1, hIdle.2.2.2.1,
    hIdle.2.2.2.2.1, hIdle.2.2.2.2.2.1, hIdle.2.2.2.2.2.2.1,
    hIdle.2.2.2.2.2.2.2.1, hIdle.2.2.2.2.2.2.2.2,
    hPost.1.trans hIdle.2.2.2.2.1, hPost.2.trans hIdle.2.2.2.2.2.1⟩

structure CsluOr2Or3WellFormed (w : Acorn.Wire.WireInterface) (s : CsluOr2Or3State w) : Prop where
  csluWf : Acorn.Cslu.WellFormedState w s.cslu
  or2Wf : Acorn.Or2.Or2WellFormed w s.or2
  or3Wf : Acorn.Or3.Or3WellFormed w s.or3

theorem CsluOr2Or3WellFormed.csluCfg {w : Acorn.Wire.WireInterface} {s : CsluOr2Or3State w}
    (h : CsluOr2Or3WellFormed w s) : s.cslu.cfg = Acorn.Cslu.Config.forWire w :=
  h.csluWf.cfgEq

private theorem csluCostedBind_val {α β σ : Type} (first : CostedWith σ α)
    (next : α → CostedWith σ β) : (CostedWith.bind first next).val = (next first.val).val := by
  rw [← CostedWith.bind_eq]; exact CostedWith.bind_val first next

private theorem csluSetU32_size (arr : Array UInt32) (idx : Nat) (v : UInt32) :
    (Acorn.Cslu.setU32 arr idx v).size = arr.size := by
  unfold Acorn.Cslu.setU32; split <;> simp

private theorem csluSetBool_size (arr : Array Bool) (idx : Nat) (v : Bool) :
    (Acorn.Cslu.setBool arr idx v).size = arr.size := by
  unfold Acorn.Cslu.setBool; split <;> simp

private theorem csluSetNat_size (arr : Array Nat) (idx : Nat) (v : Nat) :
    (setNat arr idx v).size = arr.size := by
  unfold setNat; split <;> simp

private theorem csluNonnegFinite_iff_lt_posInf (x : Binary32) :
    NonnegFinite x ↔ x.bits.toNat < 0x7f800000 := by
  rw [nonnegFinite_iff_bits_lt, UInt32.lt_iff_toNat_lt]
  rfl

private theorem csluAbs32_finite (x : Binary32) (hx : x.Finite) : (abs32 x).Finite := by
  have hMag : (abs32 x).magnitude = x.magnitude := by
    unfold abs32 Binary32.magnitude
    have hAnd : (x.bits &&& 0x7fffffff) &&& 0x7fffffff = x.bits &&& 0x7fffffff := by
      apply UInt32.eq_of_toBitVec_eq
      simp [UInt32.toBitVec_and, BitVec.and_assoc]
    rw [hAnd]
  unfold Binary32.Finite at hx ⊢
  rwa [hMag]

private theorem csluAbs32_not_negative (x : Binary32) : ¬ (abs32 x).Negative := by
  unfold abs32 Binary32.Negative
  rw [UInt32.toNat_and]
  have hlt : x.bits.toNat &&& (0x7fffffff : UInt32).toNat < 2 ^ 31 :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  omega

private theorem csluAbs32_nonnegFinite (x : Binary32) (hx : x.Finite) : NonnegFinite (abs32 x) :=
  ⟨csluAbs32_finite x hx, csluAbs32_not_negative x⟩

private def CsluUnpackedNonneg : Float.Model.UnpackedFloat → Prop
  | .zero .positive => True
  | .finite .positive _ _ _ => True
  | .infinity .positive => True
  | _ => False

private def CsluUnpackedNonnegFin : Float.Model.UnpackedFloat → Prop
  | .zero .positive => True
  | .finite .positive _ e _ => (e + 127 + 23).toNat < 255
  | _ => False

private theorem csluRoundWithAccuracy_pos_nonneg (spec : Float.Model.Format) (m : Nat) (e : Int)
    (acc : Float.Model.UnpackedFloat.Accuracy) :
    CsluUnpackedNonneg (Float.Model.UnpackedFloat.roundWithAccuracy spec .positive m e acc) := by
  unfold Float.Model.UnpackedFloat.roundWithAccuracy; dsimp only; split <;> trivial

private theorem csluPackComponents_pos_lt (ee : BitVec 8) (mm : BitVec 23) (hee : ee.toNat < 255) :
    (Float.Model.UnpackedFloat.packComponents Float.Model.Format.binary32 .positive ee mm).toNat <
      0x7f800000 := by
  change (0#1 ++ ee ++ mm).toNat < 0x7f800000
  simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hmm : mm.toNat < 2 ^ 23 := mm.isLt
  rw [Nat.zero_mod, Nat.zero_mul, Nat.zero_or, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hmm]
  omega

private theorem csluPack_nonneg_le_posInf (u : Float.Model.UnpackedFloat)
    (hu : CsluUnpackedNonneg u) :
    (Float.Model.UnpackedFloat.pack Float.Model.Format.binary32 u).toNat ≤ 0x7f800000 := by
  cases u with
  | notANumber => cases hu
  | infinity s => cases s with | negative => cases hu | positive => decide
  | zero s => cases s with | negative => cases hu | positive => decide
  | finite s m e hm =>
    cases s with
    | negative => cases hu
    | positive =>
      unfold Float.Model.UnpackedFloat.pack; dsimp only
      split
      · decide
      · rename_i hNotOv
        split
        · have hee : (BitVec.ofNat Float.Model.Format.binary32.exponentBits
              (e + ↑Float.Model.Format.binary32.exponentBias +
                ↑Float.Model.Format.binary32.mantissaBitsWithoutImplicit).toNat).toNat < 255 := by
            change (e + 127 + 23).toNat % 256 < 255
            change ¬ 256 ≤ (e + 127 + 23).toNat + 1 at hNotOv
            omega
          exact Nat.le_of_lt (csluPackComponents_pos_lt _ _ hee)
        · exact Nat.le_of_lt (csluPackComponents_pos_lt _ _ (by decide))

private theorem csluUnpack_of_le_posInf (b : BitVec 32) (hb : b.toNat ≤ 0x7f800000) :
    CsluUnpackedNonneg (Float.Model.UnpackedFloat.unpack Float.Model.Format.binary32 b) := by
  have hSign : Float.Model.UnpackedFloat.unpackSign (spec := Float.Model.Format.binary32) b = 0#1 := by
    apply BitVec.eq_of_toNat_eq; change (b.toNat >>> 31) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hSignPos : Float.Model.UnpackedFloat.Sign.ofBitVec
      (Float.Model.UnpackedFloat.unpackSign (spec := Float.Model.Format.binary32) b) = .positive := by
    rw [hSign]; rfl
  unfold Float.Model.UnpackedFloat.unpack; dsimp only; rw [hSignPos]
  split
  · rename_i hExp
    have hExpNat : b.toNat / 2 ^ 23 % 256 = 255 := by
      have h := congrArg BitVec.toNat hExp; change (b.toNat >>> 23) % 256 = 255 at h
      rwa [Nat.shiftRight_eq_div_pow] at h
    have hMant : Float.Model.UnpackedFloat.unpackMantissa (spec := Float.Model.Format.binary32) b = 0#23 := by
      apply BitVec.eq_of_toNat_eq; change b.toNat % 2 ^ 23 = 0; omega
    rw [ite_eq_left hMant]; trivial
  · split
    · split <;> trivial
    · trivial

private theorem csluPack_nonnegFin_lt_posInf (u : Float.Model.UnpackedFloat)
    (hu : CsluUnpackedNonnegFin u) :
    (Float.Model.UnpackedFloat.pack Float.Model.Format.binary32 u).toNat < 0x7f800000 := by
  cases u with
  | notANumber => cases hu
  | infinity _ => cases hu
  | zero s => cases s with | negative => cases hu | positive => decide
  | finite s m e hm =>
    cases s with
    | negative => cases hu
    | positive =>
      unfold CsluUnpackedNonnegFin at hu
      have hNotOv : ¬ 2 ^ Float.Model.Format.binary32.exponentBits ≤
          (e + ↑Float.Model.Format.binary32.exponentBias +
            ↑Float.Model.Format.binary32.mantissaBitsWithoutImplicit).toNat + 1 := by
        change ¬ 256 ≤ (e + 127 + 23).toNat + 1; omega
      unfold Float.Model.UnpackedFloat.pack; dsimp only; rw [ite_eq_right hNotOv]
      split
      · have hee : (BitVec.ofNat Float.Model.Format.binary32.exponentBits
            (e + ↑Float.Model.Format.binary32.exponentBias +
              ↑Float.Model.Format.binary32.mantissaBitsWithoutImplicit).toNat).toNat < 255 := by
          change (e + 127 + 23).toNat % 256 < 255; omega
        exact csluPackComponents_pos_lt _ _ hee
      · exact csluPackComponents_pos_lt _ _ (by decide)

private theorem csluUnpack_of_lt_posInf (b : BitVec 32) (hb : b.toNat < 0x7f800000) :
    CsluUnpackedNonnegFin (Float.Model.UnpackedFloat.unpack Float.Model.Format.binary32 b) := by
  have hSign : Float.Model.UnpackedFloat.unpackSign (spec := Float.Model.Format.binary32) b = 0#1 := by
    apply BitVec.eq_of_toNat_eq; change (b.toNat >>> 31) % 2 = 0
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hSignPos : Float.Model.UnpackedFloat.Sign.ofBitVec
      (Float.Model.UnpackedFloat.unpackSign (spec := Float.Model.Format.binary32) b) = .positive := by
    rw [hSign]; rfl
  have hExpLt : (Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat < 255 := by
    change (b.toNat >>> 23) % 256 < 255; rw [Nat.shiftRight_eq_div_pow]; omega
  have hExpNe : Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b ≠
      -1#Float.Model.Format.binary32.exponentBits := by
    intro hExp; have h := congrArg BitVec.toNat hExp
    change (Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat = 255 at h
    omega
  unfold Float.Model.UnpackedFloat.unpack; dsimp only; rw [hSignPos, ite_eq_right hExpNe]
  split
  · rename_i hExpZero
    split
    · trivial
    · unfold CsluUnpackedNonnegFin
      have h0 : (Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat = 0 := by
        rw [hExpZero]; rfl
      change (((Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat : Int) -
        (127 + 23) + 1 + 127 + 23).toNat < 255
      rw [h0]; decide
  · unfold CsluUnpackedNonnegFin
    change (((Float.Model.UnpackedFloat.unpackExponent (spec := Float.Model.Format.binary32) b).toNat : Int) -
      (127 + 23) + 127 + 23).toNat < 255
    omega

private theorem csluUnpacked_mul_nonneg (u₁ u₂ : Float.Model.UnpackedFloat)
    (h₁ : CsluUnpackedNonnegFin u₁) (h₂ : CsluUnpackedNonnegFin u₂) :
    CsluUnpackedNonneg (Float.Model.UnpackedFloat.mul Float.Model.Format.binary32 u₁ u₂) := by
  cases u₁ with
  | notANumber => cases h₁
  | infinity _ => cases h₁
  | zero s₁ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity _ => cases h₂
      | zero s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | finite s₂ _ _ _ => cases s₂ with | negative => cases h₂ | positive => trivial
  | finite s₁ m₁ e₁ _ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity _ => cases h₂
      | zero s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | finite s₂ m₂ e₂ _ =>
        cases s₂ with
        | negative => cases h₂
        | positive =>
          exact csluRoundWithAccuracy_pos_nonneg Float.Model.Format.binary32 (m₁ * m₂) (e₁ + e₂) .exact

private theorem csluDecreaseExponent_fst_pos (m : Nat) (e target : Int) (hm : 0 < m) :
    0 < (Float.Model.UnpackedFloat.decreaseExponent m e target).1 := by
  unfold Float.Model.UnpackedFloat.decreaseExponent; dsimp only; rw [Nat.shiftLeft_eq]
  exact Nat.mul_pos hm (Nat.two_pow_pos _)

private theorem csluUnpacked_add_nonneg (u₁ u₂ : Float.Model.UnpackedFloat)
    (h₁ : CsluUnpackedNonneg u₁) (h₂ : CsluUnpackedNonneg u₂) :
    CsluUnpackedNonneg (Float.Model.UnpackedFloat.add Float.Model.Format.binary32 u₁ u₂) := by
  cases u₁ with
  | notANumber => cases h₁
  | infinity s₁ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | zero s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | finite s₂ _ _ _ => cases s₂ with | negative => cases h₂ | positive => trivial
  | zero s₁ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | zero s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | finite s₂ _ _ _ => cases s₂ with | negative => cases h₂ | positive => trivial
  | finite s₁ m₁ e₁ hm₁ =>
    cases s₁ with
    | negative => cases h₁
    | positive =>
      cases u₂ with
      | notANumber => cases h₂
      | infinity s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | zero s₂ => cases s₂ with | negative => cases h₂ | positive => trivial
      | finite s₂ m₂ e₂ hm₂ =>
        cases s₂ with
        | negative => cases h₂
        | positive =>
          unfold Float.Model.UnpackedFloat.add; dsimp only
          have hp1 := csluDecreaseExponent_fst_pos m₁ e₁ (min e₁ e₂) hm₁
          have hp2 := csluDecreaseExponent_fst_pos m₂ e₂ (min e₁ e₂) hm₂
          have hSumPos : 0 <
              Float.Model.UnpackedFloat.Sign.positive.apply
                ↑(Float.Model.UnpackedFloat.decreaseExponent m₁ e₁ (min e₁ e₂)).1 +
              Float.Model.UnpackedFloat.Sign.positive.apply
                ↑(Float.Model.UnpackedFloat.decreaseExponent m₂ e₂ (min e₁ e₂)).1 := by
            simp only [Float.Model.UnpackedFloat.Sign.apply]; omega
          have hCmp : compare
              (Float.Model.UnpackedFloat.Sign.positive.apply
                ↑(Float.Model.UnpackedFloat.decreaseExponent m₁ e₁ (min e₁ e₂)).1 +
              Float.Model.UnpackedFloat.Sign.positive.apply
                ↑(Float.Model.UnpackedFloat.decreaseExponent m₂ e₂ (min e₁ e₂)).1) 0 = .gt :=
            Int.compare_eq_gt.mpr hSumPos
          unfold Float.Model.UnpackedFloat.normalize
          rw [hCmp]
          exact csluRoundWithAccuracy_pos_nonneg Float.Model.Format.binary32 _ _ .exact

private theorem csluBinary32_mul_le_posInf (a b : Binary32) (ha : NonnegFinite a)
    (hb : NonnegFinite b) : (a.mul b).bits.toNat ≤ 0x7f800000 := by
  have haLt : a.bits.toBitVec.toNat < 0x7f800000 := (csluNonnegFinite_iff_lt_posInf a).mp ha
  have hbLt : b.bits.toBitVec.toNat < 0x7f800000 := (csluNonnegFinite_iff_lt_posInf b).mp hb
  have hpA := csluPack_nonnegFin_lt_posInf _ (csluUnpack_of_lt_posInf a.bits.toBitVec haLt)
  have hpB := csluPack_nonnegFin_lt_posInf _ (csluUnpack_of_lt_posInf b.bits.toBitVec hbLt)
  exact csluPack_nonneg_le_posInf _
    (csluUnpacked_mul_nonneg _ _ (csluUnpack_of_lt_posInf _ hpA) (csluUnpack_of_lt_posInf _ hpB))

private theorem csluBinary32_add_le_posInf (a b : Binary32)
    (ha : a.bits.toNat ≤ 0x7f800000) (hb : b.bits.toNat ≤ 0x7f800000) :
    (a.add b).bits.toNat ≤ 0x7f800000 := by
  have hpA := csluPack_nonneg_le_posInf _ (csluUnpack_of_le_posInf a.bits.toBitVec ha)
  have hpB := csluPack_nonneg_le_posInf _ (csluUnpack_of_le_posInf b.bits.toBitVec hb)
  exact csluPack_nonneg_le_posInf _
    (csluUnpacked_add_nonneg _ _ (csluUnpack_of_le_posInf _ hpA) (csluUnpack_of_le_posInf _ hpB))

private theorem csluAdmitOp_default_nonnegFinite_of_le_posInf (x : Binary32)
    (hx : x.bits.toNat ≤ 0x7f800000) : NonnegFinite (admitOp defaultR2A2CapOps x) := by
  unfold admitOp defaultR2A2CapOps admitWord32; dsimp only
  by_cases h : isFiniteBits32 x.bits = true
  · rw [ite_eq_left h]
    have hFin := (isFiniteBits32_iff_or2 x).mp h
    unfold Binary32.Finite Binary32.magnitude at hFin
    rw [UInt32.toNat_and] at hFin
    have hMod : x.bits.toNat &&& (0x7fffffff : UInt32).toNat = x.bits.toNat % 2 ^ 31 :=
      Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 31
    rw [hMod] at hFin
    exact (csluNonnegFinite_iff_lt_posInf x).mpr (by omega)
  · rw [ite_eq_right h]; exact Acorn.Cslu.zero_nonnegFinite

private theorem csluMaxEmaUpdate_nonnegFinite (ops : R2A2CapOps)
    (hAdmit : ∀ x, admitOp ops x = admitOp defaultR2A2CapOps x)
    (lv om vOld mag : Binary32)
    (hlv : NonnegFinite lv) (hom : NonnegFinite om) (hv : NonnegFinite vOld) :
    NonnegFinite (maxEmaUpdate ops lv om vOld mag) := by
  have hm : NonnegFinite (abs32 (admitOp ops mag)) := by
    rw [hAdmit]; exact csluAbs32_nonnegFinite _ (Acorn.Cslu.admit32_finite mag)
  have hvOld : NonnegFinite (admitOp ops vOld) := by
    rw [hAdmit]
    exact csluAdmitOp_default_nonnegFinite_of_le_posInf vOld
      (Nat.le_of_lt ((csluNonnegFinite_iff_lt_posInf vOld).mp hv))
  have h1 := csluBinary32_mul_le_posInf om _ hom hvOld
  have h2 := csluBinary32_mul_le_posInf lv _ hlv hm
  have hDec : NonnegFinite (admitOp ops ((om.mul (admitOp ops vOld)).add
      (lv.mul (abs32 (admitOp ops mag))))) := by
    rw [hAdmit]
    exact csluAdmitOp_default_nonnegFinite_of_le_posInf _ (csluBinary32_add_le_posInf _ _ h1 h2)
  unfold maxEmaUpdate; dsimp only; split
  · exact hm
  · exact hDec

private theorem csluDefaultLambdaV_nn : NonnegFinite defaultLambdaV := ⟨by decide, by decide⟩
private theorem csluDefaultOneMinusLambdaV_nn : NonnegFinite defaultOneMinusLambdaV :=
  ⟨by decide, by decide⟩

private theorem csluApplyRewNorm_nonnegFinite_gen (ops : R2A2CapOps)
    (hAdmit : ∀ x, admitOp ops x = admitOp defaultR2A2CapOps x)
    (cfg : Acorn.R2A2Cap.Config)
    (hlv : NonnegFinite cfg.lambdaV) (hom : NonnegFinite cfg.oneMinusLambdaV)
    (sigmaR rew : Binary32) (hSig : NonnegFinite sigmaR) :
    NonnegFinite (applyRewNorm ops cfg sigmaR rew).1 := by
  unfold applyRewNorm; dsimp only; split
  · exact hSig
  · exact csluMaxEmaUpdate_nonnegFinite ops hAdmit _ _ _ _ hlv hom hSig

private theorem csluAdmitOp_r2a2For_cfg (cfg : Acorn.Cslu.Config) (x : Binary32) :
    admitOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) x =
      admitOp defaultR2A2CapOps x := rfl

private theorem csluApplyRewNorm_nonnegFinite (w : Acorn.Wire.WireInterface)
    (sigmaR rew : Binary32) (hSig : NonnegFinite sigmaR) :
    NonnegFinite
      (applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
        (Acorn.Cslu.Config.forWire w).baseCfg sigmaR rew).1 :=
  csluApplyRewNorm_nonnegFinite_gen _ (csluAdmitOp_r2a2For_cfg (Acorn.Cslu.Config.forWire w)) _
    csluDefaultLambdaV_nn csluDefaultOneMinusLambdaV_nn sigmaR rew hSig

private theorem csluComputeDb_nonnegFinite_gen (ops : R2A2CapOps)
    (hAdmit : ∀ x, admitOp ops x = admitOp defaultR2A2CapOps x)
    (cfg : Acorn.R2A2Cap.Config)
    (hlv : NonnegFinite cfg.lambdaV) (hom : NonnegFinite cfg.oneMinusLambdaV)
    (td xi hi vOld : Binary32) (hv : NonnegFinite vOld) :
    NonnegFinite (computeDb ops cfg td xi hi vOld).1 := by
  unfold computeDb; dsimp only; split
  · exact hv
  · exact csluMaxEmaUpdate_nonnegFinite ops hAdmit _ _ _ _ hlv hom hv

private theorem csluComputeDb_nonnegFinite (w : Acorn.Wire.WireInterface)
    (td xi hi vOld : Binary32) (hv : NonnegFinite vOld) :
    NonnegFinite
      (computeDb (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
        (Acorn.Cslu.Config.forWire w).baseCfg td xi hi vOld).1 :=
  csluComputeDb_nonnegFinite_gen _ (csluAdmitOp_r2a2For_cfg (Acorn.Cslu.Config.forWire w)) _
    csluDefaultLambdaV_nn csluDefaultOneMinusLambdaV_nn td xi hi vOld hv

private theorem csluUpdateBeta32_lin_contains (w : Acorn.Wire.WireInterface) (b db : Binary32) :
    r2a2CapBetaLinRange.Contains
      (updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg .linear b db) := by
  unfold updateBeta32 Acorn.R2A2Cap.Config.betaMaxOf Acorn.Cslu.Config.forWire Acorn.R2A2Cap.Config.forWire
  dsimp only; rw [← r2a2CapBetaMaxLin_eq]
  exact Interval32.saturate_contains r2a2CapBetaLinRange ((admit32 b).add (admit32 db))

private theorem csluUpdateBeta32_nl_contains (w : Acorn.Wire.WireInterface) (b db : Binary32) :
    r2a2CapBetaNlRange.Contains
      (updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg .nonlinear b db) := by
  unfold updateBeta32 Acorn.R2A2Cap.Config.betaMaxOf Acorn.Cslu.Config.forWire Acorn.R2A2Cap.Config.forWire
  dsimp only
  change r2a2CapBetaLinRange.Contains
    (((admit32 b).add (admit32 db)).saturate defaultBetaMin (Portable.ln defaultEtaLin))
  rw [← r2a2CapBetaMaxLin_eq]
  exact Interval32.saturate_contains r2a2CapBetaLinRange ((admit32 b).add (admit32 db))

private theorem csluUpdateBeta32_bias_contains (w : Acorn.Wire.WireInterface) (b db : Binary32) :
    r2a2CapBetaBiasRange.Contains
      (updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg .bias b db) := by
  unfold updateBeta32 Acorn.R2A2Cap.Config.betaMaxOf Acorn.Cslu.Config.forWire Acorn.R2A2Cap.Config.forWire
  dsimp only; rw [← r2a2CapBetaMaxBias_eq]
  exact Interval32.saturate_contains r2a2CapBetaBiasRange ((admit32 b).add (admit32 db))

private theorem csluSaturate_weight_finite (w : Acorn.Wire.WireInterface) (x : Binary32) :
    (x.saturate (Acorn.Cslu.Config.forWire w).baseCfg.weightBound.negate
      (Acorn.Cslu.Config.forWire w).baseCfg.weightBound).Finite := by
  unfold Acorn.Cslu.Config.forWire Acorn.R2A2Cap.Config.forWire; dsimp only
  let iv : Interval32 := ⟨defaultWeightBound.negate, defaultWeightBound, by decide, by decide, by decide⟩
  exact (Interval32.saturate_contains iv x).1

private theorem csluBiasTransfer32_finite (w : Acorn.Wire.WireInterface) (wb fm wu : Binary32) :
    (biasTransfer32 (Acorn.Cslu.Config.forWire w).baseCfg wb fm wu).Finite := by
  unfold biasTransfer32 Acorn.Cslu.Config.forWire Acorn.R2A2Cap.Config.forWire; dsimp only
  let iv : Interval32 := ⟨defaultWeightBound.negate, defaultWeightBound, by decide, by decide, by decide⟩
  let sym : Symmetric32 := ⟨iv, rfl, by decide⟩
  exact (sym.symmetric_project_contains _).1

private theorem csluUnifWeight_default_finite (scale : Binary32) (rng : Acorn.Rng.Xoshiro256) :
    (Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps scale rng).1.Finite := by
  unfold Acorn.Cslu.unifWeight; exact Acorn.Cslu.admitCsluOp_default_finite _

private theorem csluUpdateBetaOp_r2a2For_cfg (cfg : Acorn.Cslu.Config)
    (bCfg : Acorn.R2A2Cap.Config) (b : Block) (β dβ : Binary32) :
    updateBetaOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) bCfg b β dβ =
      updateBeta32 bCfg b β dβ := rfl

private theorem csluUpdateBetaOp_r2a2For (w : Acorn.Wire.WireInterface) (b : Block) (β dβ : Binary32) :
    updateBetaOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
      (Acorn.Cslu.Config.forWire w).baseCfg b β dβ =
      updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg b β dβ :=
  csluUpdateBetaOp_r2a2For_cfg (Acorn.Cslu.Config.forWire w) (Acorn.Cslu.Config.forWire w).baseCfg b β dβ

private theorem csluRecForward_wf (cfg : Acorn.Cslu.Config) (rec : Acorn.Cslu.RecState)
    (obs : Array Binary32) (hMem : cfg.memUnits = Acorn.Cslu.csluMemUnits) :
    let r := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg rec obs).val
    r.1.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite r.1 ∧
    r.2.1.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite r.2.1 ∧
    r.2.2.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite r.2.2 := by
  unfold Acorn.Cslu.recForwardCosted; dsimp only
  have hUnit : ∀ i,
      let u := (Acorn.Cslu.recForwardUnitCosted Acorn.Cslu.defaultCsluOps cfg rec obs i).val
      u.1.Finite ∧ u.2.1.Finite ∧ u.2.2.Finite := by
    intro i; unfold Acorn.Cslu.recForwardUnitCosted; simp only [csluCostedBind_val, CostedWith.op_val]
    have hAct : ∀ k x, (Acorn.Cslu.defaultCsluOps.unitAct k x).Finite := fun k x => by
      change (Acorn.Cslu.unitAct32 k x).Finite
      unfold Acorn.Cslu.unitAct32; cases k <;> exact Acorn.Cslu.admit32_finite _
    have hStep : ∀ h g v, (Acorn.Cslu.defaultCsluOps.csluStep h g v).Finite := fun h g v => by
      change (Acorn.Cslu.csluStep32 h g v).Finite
      unfold Acorn.Cslu.csluStep32; exact Acorn.Cslu.admit32_finite _
    exact ⟨hAct _ _, hAct _ _, hStep _ _ _⟩
  rw [← hMem]
  unfold foldNatCosted
  have h := Acorn.Cslu.foldNatRecCosted_indexed
    (fun k (t : Array Binary32 × Array Binary32 × Array Binary32) =>
      t.1.size = k ∧ ArrayAll Binary32.Finite t.1 ∧
      t.2.1.size = k ∧ ArrayAll Binary32.Finite t.2.1 ∧
      t.2.2.size = k ∧ ArrayAll Binary32.Finite t.2.2)
    cfg.memUnits 0 (Array.mkEmpty cfg.memUnits, Array.mkEmpty cfg.memUnits, Array.mkEmpty cfg.memUnits)
    (fun (gs, vs, hs) i =>
      CostedWith.bind (Acorn.Cslu.recForwardUnitCosted Acorn.Cslu.defaultCsluOps cfg rec obs i)
        fun (g, v, hNew) =>
          CostedWith.op .sparseForward (gs.push g, vs.push v, hs.push hNew))
    ⟨rfl, Acorn.Cslu.arrayAll_empty cfg.memUnits, rfl, Acorn.Cslu.arrayAll_empty cfg.memUnits,
      rfl, Acorn.Cslu.arrayAll_empty cfg.memUnits⟩
    fun k t ⟨s1, f1, s2, f2, s3, f3⟩ => by
      dsimp only; simp only [csluCostedBind_val, CostedWith.op_val]
      obtain ⟨u1, u2, u3⟩ := hUnit k
      exact ⟨by rw [Array.size_push, s1], Acorn.Cslu.arrayAll_push f1 u1,
        by rw [Array.size_push, s2], Acorn.Cslu.arrayAll_push f2 u2,
        by rw [Array.size_push, s3], Acorn.Cslu.arrayAll_push f3 u3⟩
  simpa only [Nat.zero_add] using h

private theorem csluSparseUnit32_finite (k : UnitKind) (p q : Binary32) :
    (sparseUnit32 k p q).Finite := by
  unfold sparseUnit32; cases k <;> exact Acorn.Cslu.admit32_finite _

private theorem csluForwardBank_wf {w : Acorn.Wire.WireInterface} (state : Acorn.Cslu.CsluState w)
    (obs hNext : Array Binary32) (hBank : state.cfg.baseCfg.bankSize = Acorn.Cslu.csluBankSize) :
    let r := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps state obs hNext).val
    r.1.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite r.1 ∧
    r.2.1.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite r.2.1 ∧
    r.2.2.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite r.2.2 := by
  unfold Acorn.Cslu.forwardBankCsluCosted; dsimp only
  have hP0 : ∀ u,
      let r := (Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps state.cfg state.sparse obs u).val
      r.1.Finite ∧ r.2.1.Finite ∧ r.2.2.Finite := by
    intro u; unfold Acorn.Cslu.forwardPool0UnitCosted; simp only [csluCostedBind_val, CostedWith.op_val]
    exact ⟨csluSparseUnit32_finite _ _ _, Acorn.Cslu.admitCsluOp_default_finite _,
      Acorn.Cslu.admitCsluOp_default_finite _⟩
  have hP1 : ∀ u,
      let r := (Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps state.cfg state.sparse
        state.cross obs hNext u).val
      r.1.Finite ∧ r.2.1.Finite ∧ r.2.2.Finite := by
    intro u; unfold Acorn.Cslu.forwardPool1UnitCosted; simp only [csluCostedBind_val, CostedWith.op_val]
    exact ⟨csluSparseUnit32_finite _ _ _, Acorn.Cslu.admitCsluOp_default_finite _,
      Acorn.Cslu.admitCsluOp_default_finite _⟩
  rw [← hBank]
  unfold foldNatCosted
  have h := Acorn.Cslu.foldNatRecCosted_indexed
    (fun k (t : Array Binary32 × Array Binary32 × Array Binary32) =>
      t.1.size = k ∧ ArrayAll Binary32.Finite t.1 ∧
      t.2.1.size = k ∧ ArrayAll Binary32.Finite t.2.1 ∧
      t.2.2.size = k ∧ ArrayAll Binary32.Finite t.2.2)
    state.cfg.baseCfg.bankSize 0
    (Array.mkEmpty state.cfg.baseCfg.bankSize, Array.mkEmpty state.cfg.baseCfg.bankSize,
      Array.mkEmpty state.cfg.baseCfg.bankSize)
    (fun (fs, ps, qs) u =>
      CostedWith.bind
        (CostedWith.ite (decide (u < state.cfg.baseCfg.bankSize / 2))
          (fun _ => Acorn.Cslu.forwardPool0UnitCosted Acorn.Cslu.defaultCsluOps state.cfg state.sparse obs u)
          (fun _ => Acorn.Cslu.forwardPool1UnitCosted Acorn.Cslu.defaultCsluOps state.cfg state.sparse
            state.cross obs hNext u))
        fun (f, p, q) =>
          CostedWith.op .sparseForward (fs.push f, ps.push p, qs.push q))
    ⟨rfl, Acorn.Cslu.arrayAll_empty state.cfg.baseCfg.bankSize,
      rfl, Acorn.Cslu.arrayAll_empty state.cfg.baseCfg.bankSize,
      rfl, Acorn.Cslu.arrayAll_empty state.cfg.baseCfg.bankSize⟩
    fun k t ⟨s1, f1, s2, f2, s3, f3⟩ => by
      dsimp only; simp only [csluCostedBind_val, CostedWith.ite_val, CostedWith.op_val]
      split
      · obtain ⟨u1, u2, u3⟩ := hP0 k
        exact ⟨by rw [Array.size_push, s1], Acorn.Cslu.arrayAll_push f1 u1,
          by rw [Array.size_push, s2], Acorn.Cslu.arrayAll_push f2 u2,
          by rw [Array.size_push, s3], Acorn.Cslu.arrayAll_push f3 u3⟩
      · obtain ⟨u1, u2, u3⟩ := hP1 k
        exact ⟨by rw [Array.size_push, s1], Acorn.Cslu.arrayAll_push f1 u1,
          by rw [Array.size_push, s2], Acorn.Cslu.arrayAll_push f2 u2,
          by rw [Array.size_push, s3], Acorn.Cslu.arrayAll_push f3 u3⟩
  simpa only [Nat.zero_add] using h

private theorem csluEvalQValues_wf {w : Acorn.Wire.WireInterface} (state : Acorn.Cslu.CsluState w)
    (obs feats hNext : Array Binary32) :
    let q := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps state obs feats hNext).val
    q.size = w.iface.maxActions.word.toNat ∧ Or2ArrayAll Binary32.Finite q := by
  unfold Acorn.Cslu.evalQValuesCsluCosted
  dsimp only
  unfold foldNatCosted
  have h := Acorn.Cslu.foldNatRecCosted_indexed
    (fun k (out : Array Binary32) => out.size = k ∧ Or2ArrayAll Binary32.Finite out)
    w.iface.maxActions.word.toNat 0 (Array.mkEmpty w.iface.maxActions.word.toNat)
    (fun out a =>
      let q0 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 state.head.wBias a))
      CostedWith.bind (Acorn.Cslu.dotWideCosted state.head.wLin obs state.cfg.baseCfg.obsDim (a * state.cfg.baseCfg.obsDim) q0)
        fun q1 =>
          CostedWith.bind (Acorn.Cslu.dotWideCosted state.head.wNl feats state.cfg.baseCfg.bankSize (a * state.cfg.baseCfg.bankSize) q1)
            fun q2 =>
              CostedWith.bind (Acorn.Cslu.dotWideCosted state.memHead.wMem hNext state.cfg.memUnits (a * state.cfg.memUnits) q2)
                fun q3 =>
                  CostedWith.op .readoutDot (out.push (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow q3))))
    ⟨rfl, or2ArrayAll_empty⟩
    fun k out ⟨hSz, hFin⟩ => by
      dsimp only
      simp only [csluCostedBind_val, CostedWith.op_val]
      exact ⟨by rw [Array.size_push, hSz],
        or2ArrayAll_push hFin (Acorn.Cslu.admitCsluOp_default_finite _)⟩
  simpa only [Nat.zero_add] using h

private theorem csluEncodeObs_wf (w : Acorn.Wire.WireInterface)
    (obs : Acorn.Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars) :
    let r := (encodeObsCosted
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
      (Acorn.Cslu.Config.forWire w).baseCfg obs).val
    r.size = Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite r := by
  have hSz := encodeObs_size
    (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
    (Acorn.Cslu.Config.forWire w).baseCfg obs
  have hFin : ArrayAll Binary32.Finite
      (encodeObsCosted
        (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
        (Acorn.Cslu.Config.forWire w).baseCfg obs).val := by
    unfold encodeObsCosted; simp only [csluCostedBind_val]
    exact Acorn.Cslu.foldNatCosted_preserves' (ArrayAll Binary32.Finite)
      (Acorn.Cslu.Config.forWire w).baseCfg.obsDim _ _
      (Acorn.Cslu.arrayAll_empty _) fun a _ hf => by
        simp only [CostedWith.op_val]
        exact Acorn.Cslu.arrayAll_push hf (Acorn.Cslu.admit32_finite _)
  exact ⟨hSz, hFin⟩

private theorem csluSelectActionRaw_rng_nonzero {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (cfg : Acorn.R2A2Cap.Config) (qVals : Array Binary32)
    (mask : Acorn.Poly.ActionMask w.iface.maxActions) (rng : Acorn.Rng.Xoshiro256)
    (hr : rng ≠ .zero) : (selectActionRawCosted ops cfg qVals mask rng).val.2 ≠ .zero := by
  unfold selectActionRawCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  have h1 : rng.nextF64.2 ≠ .zero := Acorn.Rng.advance_nonzero 1 rng hr
  have hPick : ∀ (items : Array (Fin w.iface.maxActions.word.toNat))
      (fb : Fin w.iface.maxActions.word.toNat),
      (pickFromArray items fb rng.nextF64.2).2 ≠ .zero := fun _ _ => by
    unfold pickFromArray; dsimp only; split <;> exact Acorn.Rng.advance_nonzero 1 _ h1
  split
  · exact hPick _ _
  · exact hPick _ _

private theorem csluUpdateBlockBetas_wf (w : Acorn.Wire.WireInterface)
    (block : Block) (range : Interval32)
    (hRange : ∀ b db, range.Contains (updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg block b db))
    (count base n : Nat) (td : Binary32) (xs betas hs vs : Array Binary32)
    (hBSz : betas.size = n) (hBBd : ArrayAll range.Contains betas)
    (hVSz : vs.size = n) (hVNn : ArrayAll NonnegFinite vs) :
    let u := (updateBlockBetasCosted
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
      (Acorn.Cslu.Config.forWire w).baseCfg block count base td xs betas hs vs).val
    u.2.1.size = n ∧ ArrayAll range.Contains u.2.1 ∧
    u.2.2.2.size = n ∧ ArrayAll NonnegFinite u.2.2.2 := by
  unfold updateBlockBetasCosted; simp only [csluCostedBind_val, CostedWith.ite_val]
  have hP1 : let t := (Acorn.R2A2Cap.foldNatCosted count (betas, Binary32.zero, vs) fun (bArr, acc, vArr) i =>
      let idx := base + i
      let xi := getB32 xs i
      let (vNew, dB) := computeDb
        (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
        (Acorn.Cslu.Config.forWire w).baseCfg td xi (getB32 hs idx) (getB32 vArr idx)
      let bNew := updateBetaOp
        (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
        (Acorn.Cslu.Config.forWire w).baseCfg block (getB32 bArr idx) dB
      let term := admitOp
        (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
        ((stepSizeOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
          bNew).mul (xi.mul xi))
      CostedWith.op .metaBeta (setB32 bArr idx bNew,
        admitOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
          (acc.add term), setB32 vArr idx vNew)).val
      t.1.size = n ∧ ArrayAll range.Contains t.1 ∧ t.2.2.size = n ∧ ArrayAll NonnegFinite t.2.2 := by
    refine Acorn.Cslu.r2a2FoldNatCosted_preserves'
      (fun acc : Array Binary32 × Binary32 × Array Binary32 =>
        acc.1.size = n ∧ ArrayAll range.Contains acc.1 ∧ acc.2.2.size = n ∧ ArrayAll NonnegFinite acc.2.2)
      count 0 _ _ ⟨hBSz, hBBd, hVSz, hVNn⟩ fun a k ⟨bs, bb, vsz, vnn⟩ => by
      dsimp only; simp only [CostedWith.op_val]
      rw [csluUpdateBetaOp_r2a2For]
      exact ⟨(setB32_size _ _ _).trans bs, Acorn.Cslu.arrayAll_setB32 bb _ (hRange _ _),
        (setB32_size _ _ _).trans vsz,
        Acorn.Cslu.arrayAll_setB32 vnn _
          (csluComputeDb_nonnegFinite w _ _ _ _ (Acorn.Cslu.getB32_nonnegFinite vnn _))⟩
  split
  · simp only [CostedWith.op_val]
    refine (fun (hP2 : _ ∧ _) => ⟨hP2.1, hP2.2, hP1.2.2.1, hP1.2.2.2⟩)
      (Acorn.Cslu.r2a2FoldNatCosted_preserves'
        (fun a : Array Binary32 => a.size = n ∧ ArrayAll range.Contains a)
        count 0 _ _ ⟨hP1.1, hP1.2.1⟩ fun a k ⟨bs, bb⟩ => by
          simp only [CostedWith.op_val]; split
          · rw [csluUpdateBetaOp_r2a2For]
            exact ⟨(setB32_size _ _ _).trans bs, Acorn.Cslu.arrayAll_setB32 bb _ (hRange _ _)⟩
          · exact ⟨bs, bb⟩)
  · simp only [CostedWith.op_val]; exact hP1

private theorem csluUpdateWeightSlice_wf (w : Acorn.Wire.WireInterface)
    (td effA : Binary32) (count base n : Nat) (xs ws alphas hs : Array Binary32)
    (hWSz : ws.size = n) (hWFin : ArrayAll Binary32.Finite ws)
    (hHSz : hs.size = n) (hHFin : ArrayAll Binary32.Finite hs) :
    let r := (updateWeightSliceCosted
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
      (Acorn.Cslu.Config.forWire w).baseCfg.weightBound.negate
      (Acorn.Cslu.Config.forWire w).baseCfg.weightBound
      td effA count base xs ws alphas hs).val
    r.1.size = n ∧ ArrayAll Binary32.Finite r.1 ∧ r.2.size = n ∧ ArrayAll Binary32.Finite r.2 := by
  unfold updateWeightSliceCosted
  exact Acorn.Cslu.r2a2FoldNatCosted_preserves'
    (fun acc : Array Binary32 × Array Binary32 =>
      acc.1.size = n ∧ ArrayAll Binary32.Finite acc.1 ∧ acc.2.size = n ∧ ArrayAll Binary32.Finite acc.2)
    count 0 (ws, hs) _ ⟨hWSz, hWFin, hHSz, hHFin⟩ fun p k ⟨wsz, wf, hsz, hf⟩ => by
    dsimp only; simp only [CostedWith.op_val]
    exact ⟨(setB32_size _ _ _).trans wsz, Acorn.Cslu.arrayAll_setB32 wf _ (csluSaturate_weight_finite w _),
      (setB32_size _ _ _).trans hsz, Acorn.Cslu.arrayAll_setB32 hf _ (csluSaturate_weight_finite w _)⟩

private theorem csluUpdateReadout_wf (w : Acorn.Wire.WireInterface)
    (hd : ReadoutParams) (mh : Acorn.Cslu.MemReadout)
    (pr : Acorn.Cslu.CsluPrevRecord w.iface.maxActions.word.toNat) (td : Binary32)
    (hHd : Acorn.Cslu.WellFormedReadout w.iface.maxActions.word.toNat hd)
    (hMh : Acorn.Cslu.WellFormedMemHead w.iface.maxActions.word.toNat mh) :
    let res := (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) hd mh pr td).val
    Acorn.Cslu.WellFormedReadout w.iface.maxActions.word.toNat res.1 ∧
      Acorn.Cslu.WellFormedMemHead w.iface.maxActions.word.toNat res.2 := by
  unfold Acorn.Cslu.updateReadoutCsluCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  have hLinB := csluUpdateBlockBetas_wf w .linear r2a2CapBetaLinRange
    (csluUpdateBeta32_lin_contains w) (Acorn.Cslu.Config.forWire w).baseCfg.obsDim
    (pr.base.action.val * (Acorn.Cslu.Config.forWire w).baseCfg.obsDim)
    (w.iface.maxActions.word.toNat * r2a2CapObsDim) td pr.base.obs hd.betaLin hd.hLin hd.vLin
    hHd.betaLinSize hHd.betaLinBounded hHd.vLinSize hHd.vLinNonneg
  have hNlB := csluUpdateBlockBetas_wf w .nonlinear r2a2CapBetaNlRange
    (csluUpdateBeta32_nl_contains w) (Acorn.Cslu.Config.forWire w).baseCfg.bankSize
    (pr.base.action.val * (Acorn.Cslu.Config.forWire w).baseCfg.bankSize)
    (w.iface.maxActions.word.toNat * r2a2CapBankSize) td pr.base.feats hd.betaNl hd.hNl hd.vNl
    hHd.betaNlSize hHd.betaNlBounded hHd.vNlSize hHd.vNlNonneg
  have hMemB := csluUpdateBlockBetas_wf w .linear r2a2CapBetaLinRange
    (csluUpdateBeta32_lin_contains w) (Acorn.Cslu.Config.forWire w).memUnits
    (pr.base.action.val * (Acorn.Cslu.Config.forWire w).memUnits)
    (w.iface.maxActions.word.toNat * Acorn.Cslu.csluMemUnits) td pr.prevH mh.betaMem mh.hMem mh.vMem
    hMh.betaMemSize hMh.betaMemBounded hMh.vMemSize hMh.vMemNonneg
  have hLinW := fun effA alphas => csluUpdateWeightSlice_wf w td effA
    (Acorn.Cslu.Config.forWire w).baseCfg.obsDim
    (pr.base.action.val * (Acorn.Cslu.Config.forWire w).baseCfg.obsDim)
    (w.iface.maxActions.word.toNat * r2a2CapObsDim) pr.base.obs hd.wLin alphas hd.hLin
    hHd.wLinSize hHd.wLinFinite hHd.hLinSize hHd.hLinFinite
  have hNlW := fun effA alphas => csluUpdateWeightSlice_wf w td effA
    (Acorn.Cslu.Config.forWire w).baseCfg.bankSize
    (pr.base.action.val * (Acorn.Cslu.Config.forWire w).baseCfg.bankSize)
    (w.iface.maxActions.word.toNat * r2a2CapBankSize) pr.base.feats hd.wNl alphas hd.hNl
    hHd.wNlSize hHd.wNlFinite hHd.hNlSize hHd.hNlFinite
  have hMemW := fun effA alphas => csluUpdateWeightSlice_wf w td effA
    (Acorn.Cslu.Config.forWire w).memUnits
    (pr.base.action.val * (Acorn.Cslu.Config.forWire w).memUnits)
    (w.iface.maxActions.word.toNat * Acorn.Cslu.csluMemUnits) pr.prevH mh.wMem alphas mh.hMem
    hMh.wMemSize hMh.wMemFinite hMh.hMemSize hMh.hMemFinite
  have hVB := csluComputeDb_nonnegFinite w td Binary32.one (getB32 hd.hBias pr.base.action.val)
    (getB32 hd.vBias pr.base.action.val) (Acorn.Cslu.getB32_nonnegFinite hHd.vBiasNonneg _)
  exact ⟨⟨(hLinW _ _).1, (hLinW _ _).2.1, hLinB.1, hLinB.2.1, (hLinW _ _).2.2.1, (hLinW _ _).2.2.2,
      hLinB.2.2.1, hLinB.2.2.2,
      (hNlW _ _).1, (hNlW _ _).2.1, hNlB.1, hNlB.2.1, (hNlW _ _).2.2.1, (hNlW _ _).2.2.2,
      hNlB.2.2.1, hNlB.2.2.2,
      (setB32_size _ _ _).trans hHd.wBiasSize,
      Acorn.Cslu.arrayAll_setB32 hHd.wBiasFinite _ (csluSaturate_weight_finite w _),
      (setB32_size _ _ _).trans hHd.betaBiasSize,
      Acorn.Cslu.arrayAll_setB32 hHd.betaBiasBounded _ (by split <;> exact csluUpdateBeta32_bias_contains w _ _),
      (setB32_size _ _ _).trans hHd.hBiasSize,
      Acorn.Cslu.arrayAll_setB32 hHd.hBiasFinite _ (csluSaturate_weight_finite w _),
      (setB32_size _ _ _).trans hHd.vBiasSize, Acorn.Cslu.arrayAll_setB32 hHd.vBiasNonneg _ hVB⟩,
    ⟨(hMemW _ _).1, (hMemW _ _).2.1, hMemB.1, hMemB.2.1, (hMemW _ _).2.2.1, (hMemW _ _).2.2.2,
      hMemB.2.2.1, hMemB.2.2.2⟩⟩

private theorem csluUpdateBankBackprop_wf (w : Acorn.Wire.WireInterface)
    (sp : SparseParams) (cr : Acorn.Cslu.CrossExtra) (oldWNl : Array Binary32)
    (pr : Acorn.Cslu.CsluPrevRecord w.iface.maxActions.word.toNat) (td : Binary32)
    (hSp : Acorn.Cslu.WellFormedSparse sp) (hCr : Acorn.Cslu.WellFormedCross cr) :
    let res := (Acorn.Cslu.updateBankBackpropCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) sp cr oldWNl pr td).val
    Acorn.Cslu.WellFormedSparse res.1 ∧ Acorn.Cslu.WellFormedCross res.2 := by
  unfold Acorn.Cslu.updateBankBackpropCosted; dsimp only
  refine Acorn.Cslu.foldNatCosted_preserves'
    (fun p : SparseParams × Acorn.Cslu.CrossExtra =>
      Acorn.Cslu.WellFormedSparse p.1 ∧ Acorn.Cslu.WellFormedCross p.2)
    (Acorn.Cslu.Config.forWire w).baseCfg.bankSize (sp, cr) _ ⟨hSp, hCr⟩ fun (curSp, curCr) u ⟨hS, hC⟩ => by
      simp only [CostedWith.ite_val]
      split
      · simp only [CostedWith.op_val]; exact ⟨hS, hC⟩
      · have hVSp : ∀ wOut pPre qPre spLr vSpOld isBilinear,
            NonnegFinite (Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps
              (Acorn.Cslu.Config.forWire w) td wOut pPre qPre spLr vSpOld isBilinear).2.2 := by
          intro _ _ _ _ _ _; unfold Acorn.Cslu.bankUnitSteps; exact Acorn.Cslu.admitNonneg32_nonnegFinite _
        split
        · unfold Acorn.Cslu.updatePool1BackpropCosted; simp only [csluCostedBind_val, CostedWith.op_val]
          refine Acorn.Cslu.foldNatCosted_apply
            (P := fun a => a.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite a)
            (Q := fun gw =>
              Acorn.Cslu.WellFormedSparse
                { curSp with
                  valW := setB32 curSp.valW _ (Acorn.Cslu.clampParam32 (Acorn.Cslu.Config.forWire w) .weight _)
                  gateB := setB32 curSp.gateB u (Acorn.Cslu.clampParam32 (Acorn.Cslu.Config.forWire w) .weight _)
                  vSp := setB32 curSp.vSp u _ } ∧
              Acorn.Cslu.WellFormedCross { curCr with gateWMem := gw }) _ _ _
            ⟨hC.gateWMemSize, hC.gateWMemFinite⟩
            (fun a _ ⟨sz, fn⟩ => by
              simp only [CostedWith.op_val]
              exact ⟨(setB32_size _ _ _).trans sz,
                Acorn.Cslu.arrayAll_setB32 fn _ (Acorn.Cslu.clampParam32_weight_finite w _)⟩)
            fun _ hGw =>
              ⟨⟨(setB32_size _ _ _).trans hS.valWSize,
                  Acorn.Cslu.arrayAll_setB32 hS.valWFinite _ (Acorn.Cslu.clampParam32_weight_finite w _),
                  hS.valBSize, hS.valBFinite, hS.gateWSize, hS.gateWFinite,
                  (setB32_size _ _ _).trans hS.gateBSize,
                  Acorn.Cslu.arrayAll_setB32 hS.gateBFinite _ (Acorn.Cslu.clampParam32_weight_finite w _),
                  (setB32_size _ _ _).trans hS.vSpSize,
                  Acorn.Cslu.arrayAll_setB32 hS.vSpNonneg _ (hVSp _ _ _ _ _ _)⟩,
                ⟨hC.pool1ValIdxSize, hC.pool1ValIdxLt, hGw.1, hGw.2, hC.crossBoundSize, hC.bankResetCntSize⟩⟩
        · simp only [csluCostedBind_val, CostedWith.op_val]
          unfold Acorn.Cslu.updatePool0BackpropCosted; simp only [csluCostedBind_val, CostedWith.op_val]
          refine Acorn.Cslu.foldNatCosted_apply
            (P := fun p : Array Binary32 × Array Binary32 =>
              p.1.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite p.1 ∧
              p.2.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite p.2)
            (Q := fun p =>
              Acorn.Cslu.WellFormedSparse
                { curSp with
                  valW := p.1
                  valB := setB32 curSp.valB u (Acorn.Cslu.clampParam32 (Acorn.Cslu.Config.forWire w) .weight _)
                  gateW := p.2
                  gateB := setB32 curSp.gateB u (Acorn.Cslu.clampParam32 (Acorn.Cslu.Config.forWire w) .weight _)
                  vSp := setB32 curSp.vSp u _ } ∧
              Acorn.Cslu.WellFormedCross curCr) _ _ _
            ⟨hS.valWSize, hS.valWFinite, hS.gateWSize, hS.gateWFinite⟩
            (fun p _ ⟨s1, f1, s2, f2⟩ => by
              simp only [CostedWith.op_val]
              exact ⟨(setB32_size _ _ _).trans s1,
                Acorn.Cslu.arrayAll_setB32 f1 _ (Acorn.Cslu.clampParam32_weight_finite w _),
                (setB32_size _ _ _).trans s2,
                Acorn.Cslu.arrayAll_setB32 f2 _ (Acorn.Cslu.clampParam32_weight_finite w _)⟩)
            fun _ hW =>
              ⟨⟨hW.1, hW.2.1,
                  (setB32_size _ _ _).trans hS.valBSize,
                  Acorn.Cslu.arrayAll_setB32 hS.valBFinite _ (Acorn.Cslu.clampParam32_weight_finite w _),
                  hW.2.2.1, hW.2.2.2,
                  (setB32_size _ _ _).trans hS.gateBSize,
                  Acorn.Cslu.arrayAll_setB32 hS.gateBFinite _ (Acorn.Cslu.clampParam32_weight_finite w _),
                  (setB32_size _ _ _).trans hS.vSpSize,
                  Acorn.Cslu.arrayAll_setB32 hS.vSpNonneg _ (hVSp _ _ _ _ _ _)⟩, hC⟩

private theorem csluL2ProjectMatrix_wf (rows cols n : Nat) (maxNorm : Binary32)
    (ws : Array Binary32) (hSz : ws.size = n) (hFin : ArrayAll Binary32.Finite ws) :
    let res := (Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.defaultCsluOps rows cols maxNorm ws).val
    res.size = n ∧ ArrayAll Binary32.Finite res := by
  unfold Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.l2ProjectRowCosted
  refine Acorn.Cslu.foldNatCosted_preserves'
    (fun a => a.size = n ∧ ArrayAll Binary32.Finite a) rows ws _
    ⟨hSz, hFin⟩ fun a _ ⟨sz, fn⟩ => by
      simp only [csluCostedBind_val, CostedWith.ite_val]
      split
      · exact Acorn.Cslu.foldNatCosted_preserves'
          (fun x => x.size = n ∧ ArrayAll Binary32.Finite x) cols a _
          ⟨sz, fn⟩ fun x _ ⟨xs, xf⟩ => by
            simp only [CostedWith.op_val]
            exact ⟨(setB32_size _ _ _).trans xs,
              Acorn.Cslu.arrayAll_setB32 xf _ (Acorn.Cslu.admitCsluOp_default_finite _)⟩
      · simp only [CostedWith.op_val]; exact ⟨sz, fn⟩

private theorem csluApplyParamSlice_wf (cfg : Acorn.Cslu.Config) (k : Acorn.Cslu.ParamKind)
    (P : Binary32 → Prop) (hClamp : ∀ x, P (Acorn.Cslu.clampParam32 cfg k x))
    (sc : Binary32) (count n : Nat) (th rs : Array Binary32)
    (hSz : th.size = n) (hP : ArrayAll P th) :
    let res := (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg k sc count th rs).val
    res.size = n ∧ ArrayAll P res := by
  unfold Acorn.Cslu.applyParamSliceCosted; dsimp only
  refine Acorn.Cslu.foldNatCosted_preserves' (fun a => a.size = n ∧ ArrayAll P a) count th _ ⟨hSz, hP⟩
    fun a _ ⟨sz, hp⟩ => by
      simp only [CostedWith.op_val]; split
      · exact ⟨sz, hp⟩
      · exact ⟨(setB32_size _ _ _).trans sz, Acorn.Cslu.arrayAll_setB32 hp _ (hClamp _)⟩

private theorem csluRecLearnBiasVec_wf (cfg : Acorn.Cslu.Config) (td : Binary32)
    (jPrev es vs : Array Binary32) (dq0 : Binary64)
    (hSz : vs.size = Acorn.Cslu.csluMemUnits) (hNn : ArrayAll NonnegFinite vs) :
    let r := (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg td jPrev es vs dq0).val
    r.1.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll NonnegFinite r.1 := by
  unfold Acorn.Cslu.recLearnBiasVecCosted; dsimp only
  refine Acorn.Cslu.foldNatCosted_preserves'
    (fun t : Array Binary32 × Array Binary32 × Binary64 =>
      t.1.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll NonnegFinite t.1) _ _ _ ⟨hSz, hNn⟩
    fun t _ ⟨s, n⟩ => by
      simp only [CostedWith.op_val]
      refine ⟨(setB32_size _ _ _).trans s, Acorn.Cslu.arrayAll_setB32 n _ ?_⟩
      unfold Acorn.Cslu.slotStepUpdate; dsimp only; split
      · exact Acorn.Cslu.getB32_nonnegFinite n _
      · exact Acorn.Cslu.admitNonneg32_nonnegFinite _

private theorem csluRecLearnMat_wf (cfg : Acorn.Cslu.Config) (td : Binary32)
    (jPrev es vs : Array Binary32) (dq0 : Binary64)
    (hSz : vs.size = Acorn.Cslu.csluMemSlots) (hNn : ArrayAll NonnegFinite vs) :
    let r := (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg td jPrev es vs dq0).val
    r.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll NonnegFinite r.1 := by
  unfold Acorn.Cslu.recLearnMatCosted; dsimp only
  refine Acorn.Cslu.foldNatCosted_preserves'
    (fun t : Array Binary32 × Array Binary32 × Binary64 =>
      t.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll NonnegFinite t.1) _ _ _ ⟨hSz, hNn⟩
    fun t _ ⟨s, n⟩ => by
      simp only [CostedWith.op_val]
      refine ⟨(setB32_size _ _ _).trans s, Acorn.Cslu.arrayAll_setB32 n _ ?_⟩
      unfold Acorn.Cslu.slotStepUpdate; dsimp only; split
      · exact Acorn.Cslu.getB32_nonnegFinite n _
      · exact Acorn.Cslu.admitNonneg32_nonnegFinite _

private theorem csluRecLearn_wf_gen (cfg : Acorn.Cslu.Config)
    (hBgClamp : ∀ x, Acorn.Cslu.csluBgRange.Contains (Acorn.Cslu.clampParam32 cfg .gateBias x))
    (hBvClamp : ∀ x, Acorn.Cslu.csluBvRange.Contains (Acorn.Cslu.clampParam32 cfg .valBias x))
    (hWClamp : ∀ x, (Acorn.Cslu.clampParam32 cfg .weight x).Finite)
    (rec : Acorn.Cslu.RecState) (jPrev : Array Binary32) (td : Binary32)
    (hR : Acorn.Cslu.WellFormedRec rec) :
    Acorn.Cslu.WellFormedRec
      (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps cfg rec jPrev td).val := by
  unfold Acorn.Cslu.recLearnCosted; simp only [CostedWith.ite_val]
  split
  · simp only [CostedWith.op_val]; exact hR
  · simp only [csluCostedBind_val, CostedWith.ite_val]
    split
    · unfold Acorn.Cslu.recLearnCoreCosted; dsimp only
      rw [csluCostedBind_val]
      have hvBg := csluRecLearnBiasVec_wf cfg td jPrev rec.traces.eBg rec.traces.vBg PortableTrig.zero64
        hR.vBgSize hR.vBgNonneg
      generalize (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
        rec.traces.eBg rec.traces.vBg PortableTrig.zero64).val = rBg at hvBg ⊢
      rw [csluCostedBind_val]
      have hvBv := csluRecLearnBiasVec_wf cfg td jPrev rec.traces.eBv rec.traces.vBv rBg.2.2
        hR.vBvSize hR.vBvNonneg
      generalize (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
        rec.traces.eBv rec.traces.vBv rBg.2.2).val = rBv at hvBv ⊢
      rw [csluCostedBind_val]
      have hvWg := csluRecLearnMat_wf cfg td jPrev rec.traces.eWg rec.traces.vWg rBv.2.2
        hR.vWgSize hR.vWgNonneg
      generalize (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
        rec.traces.eWg rec.traces.vWg rBv.2.2).val = rWg at hvWg ⊢
      rw [csluCostedBind_val]
      have hvWv := csluRecLearnMat_wf cfg td jPrev rec.traces.eWv rec.traces.vWv rWg.2.2
        hR.vWvSize hR.vWvNonneg
      generalize (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps cfg td jPrev
        rec.traces.eWv rec.traces.vWv rWg.2.2).val = rWv at hvWv ⊢
      generalize Acorn.Cslu.defaultCsluOps.capScale (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow (rWv.2.2.div (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td))))) cfg.etaRec = sc
      rw [csluCostedBind_val]
      have hBg := csluApplyParamSlice_wf cfg .gateBias Acorn.Cslu.csluBgRange.Contains
        hBgClamp sc cfg.memUnits Acorn.Cslu.csluMemUnits
        rec.params.bg rBg.2.1 hR.bgSize hR.bgBounded
      generalize (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg .gateBias sc
        cfg.memUnits rec.params.bg rBg.2.1).val = bg' at hBg ⊢
      rw [csluCostedBind_val]
      have hBv := csluApplyParamSlice_wf cfg .valBias Acorn.Cslu.csluBvRange.Contains
        hBvClamp sc cfg.memUnits Acorn.Cslu.csluMemUnits
        rec.params.bv rBv.2.1 hR.bvSize hR.bvBounded
      generalize (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg .valBias sc
        cfg.memUnits rec.params.bv rBv.2.1).val = bv' at hBv ⊢
      rw [csluCostedBind_val]
      have hWg1 := csluApplyParamSlice_wf cfg .weight Binary32.Finite
        hWClamp sc (cfg.memUnits * cfg.sparseFanIn)
        Acorn.Cslu.csluMemSlots rec.params.wg rWg.2.1 hR.wgSize hR.wgFinite
      generalize (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg .weight sc
        (cfg.memUnits * cfg.sparseFanIn) rec.params.wg rWg.2.1).val = wg1 at hWg1 ⊢
      rw [csluCostedBind_val]
      have hWv1 := csluApplyParamSlice_wf cfg .weight Binary32.Finite
        hWClamp sc (cfg.memUnits * cfg.sparseFanIn)
        Acorn.Cslu.csluMemSlots rec.params.wv rWv.2.1 hR.wvSize hR.wvFinite
      generalize (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps cfg .weight sc
        (cfg.memUnits * cfg.sparseFanIn) rec.params.wv rWv.2.1).val = wv1 at hWv1 ⊢
      rw [csluCostedBind_val]
      have hWg2 := csluL2ProjectMatrix_wf cfg.memUnits cfg.sparseFanIn Acorn.Cslu.csluMemSlots
        cfg.gateL2Max wg1 hWg1.1 hWg1.2
      generalize (Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.defaultCsluOps cfg.memUnits
        cfg.sparseFanIn cfg.gateL2Max wg1).val = wg2 at hWg2 ⊢
      rw [csluCostedBind_val, CostedWith.op_val]
      have hWv2 := csluL2ProjectMatrix_wf cfg.memUnits cfg.sparseFanIn Acorn.Cslu.csluMemSlots
        cfg.valL2Max wv1 hWv1.1 hWv1.2
      generalize (Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.defaultCsluOps cfg.memUnits
        cfg.sparseFanIn cfg.valL2Max wv1).val = wv2 at hWv2 ⊢
      exact { hR with
        bgSize := hBg.1, bgBounded := hBg.2, bvSize := hBv.1, bvBounded := hBv.2,
        wgSize := hWg2.1, wgFinite := hWg2.2, wvSize := hWv2.1, wvFinite := hWv2.2,
        vBgSize := hvBg.1, vBgNonneg := hvBg.2, vBvSize := hvBv.1, vBvNonneg := hvBv.2,
        vWgSize := hvWg.1, vWgNonneg := hvWg.2, vWvSize := hvWv.1, vWvNonneg := hvWv.2 }
    · simp only [CostedWith.op_val]; exact hR

private theorem csluRecLearn_wf (w : Acorn.Wire.WireInterface) (rec : Acorn.Cslu.RecState)
    (jPrev : Array Binary32) (td : Binary32) (hR : Acorn.Cslu.WellFormedRec rec) :
    Acorn.Cslu.WellFormedRec
      (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w) rec jPrev td).val :=
  csluRecLearn_wf_gen (Acorn.Cslu.Config.forWire w)
    (Acorn.Cslu.clampParam32_bg_contains w) (Acorn.Cslu.clampParam32_bv_contains w)
    (Acorn.Cslu.clampParam32_weight_finite w) rec jPrev td hR

private theorem csluProposerUpdateLearn_wf (w : Acorn.Wire.WireInterface)
    (prop : Acorn.Cslu.ProposerState) (pa : Nat) (td : Binary32) (prevObs : Array Binary32)
    (hP : Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat prop) :
    Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat
      (Acorn.Cslu.proposerUpdateLearnCosted Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultProposerOps
        (Acorn.Cslu.Config.forWire w) prop pa td prevObs).val := by
  unfold Acorn.Cslu.proposerUpdateLearnCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  have hTd :
      let t := (Acorn.Cslu.proposerUpdateTdStats Acorn.Cslu.defaultCsluOps
        Acorn.Cslu.defaultProposerOps (Acorn.Cslu.Config.forWire w).proposer prop.tdStats pa td).2.2
      NonnegFinite t.tdEma ∧ NonnegFinite t.tdExcS2 ∧ NonnegFinite t.s1Td ∧
      t.varSeen < Acorn.Cslu.csluVarSeenCap ∧
      t.tdMean.size = w.iface.maxActions.word.toNat ∧ ArrayAll Binary32.Finite t.tdMean ∧
      t.actDecay.size = w.iface.maxActions.word.toNat ∧ ArrayAll NonnegFinite t.actDecay ∧
      t.actSeen.size = w.iface.maxActions.word.toNat ∧ ArrayAll (· < Acorn.Cslu.csluActSeenCap) t.actSeen := by
    unfold Acorn.Cslu.proposerUpdateTdStats; dsimp only
    exact ⟨Acorn.Cslu.emaNonneg32Wide_nonnegFinite _ _ _ _,
      Acorn.Cslu.emaNonneg32Wide_nonnegFinite _ _ _ _,
      Acorn.Cslu.emaNonneg32Wide_nonnegFinite _ _ _ _, by unfold Acorn.Cslu.csluVarSeenCap; omega,
      (setB32_size _ _ _).trans hP.tdMeanSize,
      Acorn.Cslu.arrayAll_setB32 hP.tdMeanFinite _ (Acorn.Cslu.ema32Wide_default_finite _ _ _ _),
      (setB32_size _ _ _).trans hP.actDecaySize,
      Acorn.Cslu.arrayAll_setB32 hP.actDecayNonneg _ (Acorn.Cslu.admitNonneg32_nonnegFinite _),
      (csluSetNat_size _ _ _).trans hP.actSeenSize,
      Acorn.Cslu.arrayAll_setNat hP.actSeenLt _ (by unfold Acorn.Cslu.csluActSeenCap; omega)⟩
  refine Acorn.Cslu.foldNatCosted_apply
    (P := fun q : Acorn.Cslu.ProposerTraces × Acorn.Cslu.ProposerVar =>
      q.1.z0.size = Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite q.1.z0 ∧
      q.1.z1.size = Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite q.1.z1 ∧
      q.1.x2Ema.size = Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.1.x2Ema ∧
      q.1.trM0.size = w.iface.maxActions.word.toNat * Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite q.1.trM0 ∧
      q.1.trV0.size = w.iface.maxActions.word.toNat * Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.1.trV0 ∧
      q.1.trM1.size = w.iface.maxActions.word.toNat * Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite q.1.trM1 ∧
      q.1.trV1.size = w.iface.maxActions.word.toNat * Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.1.trV1 ∧
      q.2.varM.size = Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite q.2.varM ∧
      q.2.varS2.size = Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.2.varS2 ∧
      q.2.varE2.size = Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.2.varE2 ∧
      q.2.varS1.size = Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.2.varS1 ∧
      q.2.varW2.size = Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.2.varW2)
    (Q := fun q : Acorn.Cslu.ProposerTraces × Acorn.Cslu.ProposerVar =>
      Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat
        { prop with
          traces := q.1
          varStats := q.2
          tdStats := (Acorn.Cslu.proposerUpdateTdStats Acorn.Cslu.defaultCsluOps
            Acorn.Cslu.defaultProposerOps (Acorn.Cslu.Config.forWire w).proposer prop.tdStats pa td).2.2 })
    (Acorn.Cslu.Config.forWire w).baseCfg.obsDim (prop.traces, prop.varStats) _
    ⟨hP.z0Size, hP.z0Finite, hP.z1Size, hP.z1Finite, hP.x2EmaSize, hP.x2EmaNonneg,
      hP.trM0Size, hP.trM0Finite, hP.trV0Size, hP.trV0Nonneg,
      hP.trM1Size, hP.trM1Finite, hP.trV1Size, hP.trV1Nonneg,
      hP.varMSize, hP.varMFinite, hP.varS2Size, hP.varS2Nonneg,
      hP.varE2Size, hP.varE2Nonneg, hP.varS1Size, hP.varS1Nonneg, hP.varW2Size, hP.varW2Nonneg⟩
    (fun q j h => by
      simp only [CostedWith.op_val]
      unfold Acorn.Cslu.proposerUpdateTraceCell Acorn.Cslu.proposerUpdateVarCell; dsimp only
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.1 _ (Acorn.Cslu.ema32Wide_default_finite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.1 _ (Acorn.Cslu.emaNonneg32Wide_nonnegFinite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.1 _ (Acorn.Cslu.ema32Wide_default_finite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (Acorn.Cslu.emaNonneg32Wide_nonnegFinite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (Acorn.Cslu.ema32Wide_default_finite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (Acorn.Cslu.emaNonneg32Wide_nonnegFinite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (Acorn.Cslu.emaNonneg32Wide_nonnegFinite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (Acorn.Cslu.emaNonneg32Wide_nonnegFinite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (Acorn.Cslu.admitNonneg32_nonnegFinite _)⟩)
    fun _ hTV => { hP with
      z0Size := hTV.1, z0Finite := hTV.2.1, z1Size := hTV.2.2.1, z1Finite := hTV.2.2.2.1,
      x2EmaSize := hTV.2.2.2.2.1, x2EmaNonneg := hTV.2.2.2.2.2.1,
      trM0Size := hTV.2.2.2.2.2.2.1, trM0Finite := hTV.2.2.2.2.2.2.2.1,
      trV0Size := hTV.2.2.2.2.2.2.2.2.1, trV0Nonneg := hTV.2.2.2.2.2.2.2.2.2.1,
      trM1Size := hTV.2.2.2.2.2.2.2.2.2.2.1, trM1Finite := hTV.2.2.2.2.2.2.2.2.2.2.2.1,
      trV1Size := hTV.2.2.2.2.2.2.2.2.2.2.2.2.1, trV1Nonneg := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      varMSize := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, varMFinite := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      varS2Size := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, varS2Nonneg := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      varE2Size := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, varE2Nonneg := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      varS1Size := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, varS1Nonneg := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      varW2Size := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, varW2Nonneg := hTV.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      tdEmaNonneg := hTd.1, tdExcS2Nonneg := hTd.2.1, s1TdNonneg := hTd.2.2.1,
      varSeenLt := hTd.2.2.2.1,
      tdMeanSize := hTd.2.2.2.2.1, tdMeanFinite := hTd.2.2.2.2.2.1,
      actDecaySize := hTd.2.2.2.2.2.2.1, actDecayNonneg := hTd.2.2.2.2.2.2.2.1,
      actSeenSize := hTd.2.2.2.2.2.2.2.2.1, actSeenLt := hTd.2.2.2.2.2.2.2.2.2 }

private theorem csluRecAdvanceTraces_wf (w : Acorn.Wire.WireInterface) (rec : Acorn.Cslu.RecState)
    (obs fwdG fwdV fwdHNext : Array Binary32) (hR : Acorn.Cslu.WellFormedRec rec)
    (hHSz : fwdHNext.size = Acorn.Cslu.csluMemUnits) (hHFin : ArrayAll Binary32.Finite fwdHNext) :
    Acorn.Cslu.WellFormedRec
      (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
        rec obs fwdG fwdV fwdHNext).val := by
  unfold Acorn.Cslu.recAdvanceTracesCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  refine Acorn.Cslu.foldNatCosted_apply
    (P := fun q : Array Binary32 × Array Binary32 × Array Binary32 × Array Binary32 =>
      q.1.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite q.1 ∧
      q.2.1.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite q.2.1 ∧
      q.2.2.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite q.2.2.1 ∧
      q.2.2.2.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite q.2.2.2)
    (Q := fun q =>
      Acorn.Cslu.WellFormedRec
        { rec with
          traces := { rec.traces with eBg := q.1, eBv := q.2.1, eWg := q.2.2.1, eWv := q.2.2.2 }
          dyn := { rec.dyn with hCur := fwdHNext, hPrev := rec.dyn.hCur } })
    (Acorn.Cslu.Config.forWire w).memUnits
    (rec.traces.eBg, rec.traces.eBv, rec.traces.eWg, rec.traces.eWv) _
    ⟨hR.eBgSize, hR.eBgFinite, hR.eBvSize, hR.eBvFinite, hR.eWgSize, hR.eWgFinite, hR.eWvSize, hR.eWvFinite⟩
    (fun q i h => by
      simp only [csluCostedBind_val, CostedWith.op_val]
      refine Acorn.Cslu.foldNatCosted_apply
        (P := fun p : Array Binary32 × Array Binary32 =>
          p.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite p.1 ∧
          p.2.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite p.2)
        (Q := fun p =>
          (setB32 q.1 i _).size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite (setB32 q.1 i _) ∧
          (setB32 q.2.1 i _).size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite (setB32 q.2.1 i _) ∧
          p.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite p.1 ∧
          p.2.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite p.2)
        (Acorn.Cslu.Config.forWire w).sparseFanIn (q.2.2.1, q.2.2.2) _
        ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
        (fun p _ ⟨s1, f1, s2, f2⟩ => by
          simp only [CostedWith.op_val]
          exact ⟨(setB32_size _ _ _).trans s1,
            Acorn.Cslu.arrayAll_setB32 f1 _ (Acorn.Cslu.admitCsluOp_default_finite _),
            (setB32_size _ _ _).trans s2,
            Acorn.Cslu.arrayAll_setB32 f2 _ (Acorn.Cslu.admitCsluOp_default_finite _)⟩)
        fun _ hU =>
          ⟨(setB32_size _ _ _).trans h.1,
            Acorn.Cslu.arrayAll_setB32 h.2.1 _ (Acorn.Cslu.admitCsluOp_default_finite _),
            (setB32_size _ _ _).trans h.2.2.1,
            Acorn.Cslu.arrayAll_setB32 h.2.2.2.1 _ (Acorn.Cslu.admitCsluOp_default_finite _),
            hU.1, hU.2.1, hU.2.2.1, hU.2.2.2⟩)
    fun _ hTr => { hR with
      eBgSize := hTr.1, eBgFinite := hTr.2.1, eBvSize := hTr.2.2.1, eBvFinite := hTr.2.2.2.1,
      eWgSize := hTr.2.2.2.2.1, eWgFinite := hTr.2.2.2.2.2.1,
      eWvSize := hTr.2.2.2.2.2.2.1, eWvFinite := hTr.2.2.2.2.2.2.2,
      hCurSize := hHSz, hCurFinite := hHFin,
      hPrevSize := hR.hCurSize, hPrevFinite := hR.hCurFinite }

private theorem csluProposerAdvanceTraces_wf (w : Acorn.Wire.WireInterface)
    (prop : Acorn.Cslu.ProposerState) (obs : Array Binary32) (gBcast : Binary32)
    (hP : Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat prop) :
    Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat
      (Acorn.Cslu.proposerAdvanceTracesCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
        prop obs gBcast).val := by
  unfold Acorn.Cslu.proposerAdvanceTracesCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  refine Acorn.Cslu.foldNatCosted_apply
    (P := fun q : Array Binary32 × Array Binary32 × Array Binary32 =>
      q.1.size = Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite q.1 ∧
      q.2.1.size = Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite q.2.1 ∧
      q.2.2.size = Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.2.2)
    (Q := fun q =>
      Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat
        { prop with traces := { prop.traces with z0 := q.1, z1 := q.2.1, x2Ema := q.2.2 } })
    (Acorn.Cslu.Config.forWire w).baseCfg.obsDim (prop.traces.z0, prop.traces.z1, prop.traces.x2Ema) _
    ⟨hP.z0Size, hP.z0Finite, hP.z1Size, hP.z1Finite, hP.x2EmaSize, hP.x2EmaNonneg⟩
    (fun q _ h => by
      simp only [CostedWith.op_val]
      exact ⟨(setB32_size _ _ _).trans h.1,
        Acorn.Cslu.arrayAll_setB32 h.2.1 _ (Acorn.Cslu.ema32Wide_default_finite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.1 _ (Acorn.Cslu.ema32Wide_default_finite _ _ _ _),
        (setB32_size _ _ _).trans h.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2 _ (Acorn.Cslu.emaNonneg32Wide_nonnegFinite _ _ _ _)⟩)
    fun _ hT => { hP with
      z0Size := hT.1, z0Finite := hT.2.1, z1Size := hT.2.2.1, z1Finite := hT.2.2.2.1,
      x2EmaSize := hT.2.2.2.2.1, x2EmaNonneg := hT.2.2.2.2.2 }

private theorem csluUpdateBankUtilities_wf (w : Acorn.Wire.WireInterface)
    (wNl feats hCur : Array Binary32) (st : UnitStats) (hSt : Acorn.Cslu.WellFormedStats st) :
    Acorn.Cslu.WellFormedStats
      (Acorn.Cslu.updateBankUtilitiesCsluCosted (Acorn.Cslu.Config.forWire w)
        w.iface.maxActions.word.toNat wNl feats hCur st).val := by
  unfold Acorn.Cslu.updateBankUtilitiesCsluCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  refine Acorn.Cslu.foldNatCosted_apply
    (P := fun q : Array Binary32 × Array Binary32 × Array Binary32 × Array Nat =>
      q.1.size = r2a2CapBankSize ∧ ArrayAll Binary32.Finite q.1 ∧
      q.2.1.size = r2a2CapBankSize ∧ ArrayAll Binary32.Finite q.2.1 ∧
      q.2.2.1.size = r2a2CapBankSize ∧ ArrayAll Binary32.Finite q.2.2.1 ∧
      q.2.2.2.size = r2a2CapBankSize)
    (Q := fun q => Acorn.Cslu.WellFormedStats
      { fMean := q.1, fVar := q.2.1, rankUtil := q.2.2.1, unitAge := q.2.2.2 })
    (Acorn.Cslu.Config.forWire w).baseCfg.bankSize (st.fMean, st.fVar, st.rankUtil, st.unitAge) _
    ⟨hSt.fMeanSize, hSt.fMeanFinite, hSt.fVarSize, hSt.fVarFinite,
      hSt.rankUtilSize, hSt.rankUtilFinite, hSt.unitAgeSize⟩
    (fun q _ h => by
      simp only [csluCostedBind_val, CostedWith.op_val]
      exact ⟨(setB32_size _ _ _).trans h.1, Acorn.Cslu.arrayAll_setB32 h.2.1 _ (Acorn.Cslu.admit32_finite _),
        (setB32_size _ _ _).trans h.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.1 _ (Acorn.Cslu.admitNonneg32_finite _),
        (setB32_size _ _ _).trans h.2.2.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.1 _ (Acorn.Cslu.admitNonneg32_finite _),
        (csluSetNat_size _ _ _).trans h.2.2.2.2.2.2⟩)
    fun _ hU => ⟨hU.1, hU.2.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2.1, hU.2.2.2.2.2.1, hU.2.2.2.2.2.2⟩

private theorem csluResetPool1Unit_wf (w : Acorn.Wire.WireInterface) (u : Nat)
    (urRng : Acorn.Rng.Xoshiro256) (hd : ReadoutParams) (sp : SparseParams)
    (cr : Acorn.Cslu.CrossExtra) (prop : Acorn.Cslu.ProposerState)
    (hHd : Acorn.Cslu.WellFormedReadout w.iface.maxActions.word.toNat hd)
    (hSp : Acorn.Cslu.WellFormedSparse sp) (hCr : Acorn.Cslu.WellFormedCross cr)
    (hPr : Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat prop) :
    let t := (Acorn.Cslu.resetPool1UnitCosted Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
      w.iface.maxActions.word.toNat u urRng hd sp cr prop).val
    Acorn.Cslu.WellFormedReadout w.iface.maxActions.word.toNat t.1 ∧
    Acorn.Cslu.WellFormedSparse t.2.1 ∧ Acorn.Cslu.WellFormedCross t.2.2 := by
  unfold Acorn.Cslu.resetPool1UnitCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  have hW1 : let p := (foldNatCosted w.iface.maxActions.word.toNat (hd.wNl, PortableTrig.zero64, urRng)
      fun (arr, s, r) a =>
        let (v, r1) := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultWnlScale r
        CostedWith.op .gtReplace
          (setB32 arr (a * (Acorn.Cslu.Config.forWire w).baseCfg.bankSize + u) v, s.add (Conversion.widen v), r1)).val
      p.1.size = w.iface.maxActions.word.toNat * r2a2CapBankSize ∧ ArrayAll Binary32.Finite p.1 :=
    Acorn.Cslu.foldNatCosted_preserves'
      (fun p : Array Binary32 × Binary64 × Acorn.Rng.Xoshiro256 =>
        p.1.size = w.iface.maxActions.word.toNat * r2a2CapBankSize ∧ ArrayAll Binary32.Finite p.1)
      _ _ _ ⟨hHd.wNlSize, hHd.wNlFinite⟩ fun p _ ⟨sz, fn⟩ => by
        dsimp only; simp only [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans sz, Acorn.Cslu.arrayAll_setB32 fn _ (csluUnifWeight_default_finite _ _)⟩
  have hW2 : ∀ (wArr : Array Binary32) (m64 : Binary64),
      wArr.size = w.iface.maxActions.word.toNat * r2a2CapBankSize → ArrayAll Binary32.Finite wArr →
      let r := (foldNatCosted w.iface.maxActions.word.toNat wArr fun arr a =>
        let idx := a * (Acorn.Cslu.Config.forWire w).baseCfg.bankSize + u
        let v := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Conversion.narrow ((Conversion.widen (getB32 arr idx)).sub m64))
        CostedWith.op .gtReplace (setB32 arr idx v)).val
      r.size = w.iface.maxActions.word.toNat * r2a2CapBankSize ∧ ArrayAll Binary32.Finite r := by
    intro wArr m64 sz fn
    refine Acorn.Cslu.foldNatCosted_preserves'
      (fun a => a.size = w.iface.maxActions.word.toNat * r2a2CapBankSize ∧ ArrayAll Binary32.Finite a)
      _ _ _ ⟨sz, fn⟩ fun a _ ⟨s, f⟩ => by
        dsimp only; simp only [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans s,
          Acorn.Cslu.arrayAll_setB32 f _ (Acorn.Cslu.admitCsluOp_default_finite _)⟩
  have hW := hW2 _
    ((foldNatCosted w.iface.maxActions.word.toNat (hd.wNl, PortableTrig.zero64, urRng)
      fun (arr, s, r) a =>
        let (v, r1) := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultWnlScale r
        CostedWith.op .gtReplace
          (setB32 arr (a * (Acorn.Cslu.Config.forWire w).baseCfg.bankSize + u) v, s.add (Conversion.widen v), r1)).val.2.1.div
      (Binary64.ofUInt64 (max 1 w.iface.maxActions.word.toNat).toUInt64)) hW1.1 hW1.2
  have hGw : ∀ rng1,
      let t := (foldNatCosted (Acorn.Cslu.Config.forWire w).memUnits (cr.gateWMem, rng1) fun (gw, r) i =>
        let idx := (u - (Acorn.Cslu.Config.forWire w).baseCfg.bankSize / 2) * (Acorn.Cslu.Config.forWire w).memUnits + i
        if i % 2 == 1 then
          let (v, r1) := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultGwScale r
          CostedWith.op .gtReplace (setB32 gw idx v, r1)
        else CostedWith.op .gtReplace (setB32 gw idx .zero, r)).val
      t.1.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite t.1 := by
    intro rng1
    refine Acorn.Cslu.foldNatCosted_preserves'
      (fun p : Array Binary32 × Acorn.Rng.Xoshiro256 =>
        p.1.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite p.1)
      _ _ _ ⟨hCr.gateWMemSize, hCr.gateWMemFinite⟩ fun p _ ⟨sz, fn⟩ => by
        dsimp only; split
        · simp only [CostedWith.op_val]
          exact ⟨(setB32_size _ _ _).trans sz, Acorn.Cslu.arrayAll_setB32 fn _ (csluUnifWeight_default_finite _ _)⟩
        · simp only [CostedWith.op_val]
          exact ⟨(setB32_size _ _ _).trans sz, Acorn.Cslu.arrayAll_setB32 fn _ Acorn.Cslu.zero_finite⟩
  have hP1 : (if 0 < prop.scores.topVarCount then
      setNat cr.pool1ValIdx (u - (Acorn.Cslu.Config.forWire w).baseCfg.bankSize / 2)
        (getNat prop.scores.topVarChans
          ((u - (Acorn.Cslu.Config.forWire w).baseCfg.bankSize / 2) % min 8 prop.scores.topVarCount))
    else cr.pool1ValIdx).size = Acorn.Cslu.csluHalfBank ∧
    ArrayAll (· < Acorn.Cslu.csluVarChanCap) (if 0 < prop.scores.topVarCount then
      setNat cr.pool1ValIdx (u - (Acorn.Cslu.Config.forWire w).baseCfg.bankSize / 2)
        (getNat prop.scores.topVarChans
          ((u - (Acorn.Cslu.Config.forWire w).baseCfg.bankSize / 2) % min 8 prop.scores.topVarCount))
    else cr.pool1ValIdx) := by
    split
    · exact ⟨(csluSetNat_size _ _ _).trans hCr.pool1ValIdxSize,
        Acorn.Cslu.arrayAll_setNat hCr.pool1ValIdxLt _ (Acorn.Cslu.getNat_lt (by decide) hPr.topVarChansLt _)⟩
    · exact ⟨hCr.pool1ValIdxSize, hCr.pool1ValIdxLt⟩
  exact ⟨{ hHd with wNlSize := hW.1, wNlFinite := hW.2 },
    { hSp with
      valWSize := (setB32_size _ _ _).trans hSp.valWSize,
      valWFinite := Acorn.Cslu.arrayAll_setB32 hSp.valWFinite _ Acorn.Cslu.one_finite },
    ⟨hP1.1, hP1.2, (hGw _).1, (hGw _).2, (csluSetBool_size _ _ _).trans hCr.crossBoundSize, hCr.bankResetCntSize⟩⟩

private theorem csluRunBankGtPool_wf (w : Acorn.Wire.WireInterface) (state : Acorn.Cslu.CsluState w)
    (uStart count : Nat) (accrual : Binary32) (isCross : Bool)
    (hWf : Acorn.Cslu.WellFormedState w state) :
    let r := (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps state uStart count accrual isCross).val
    Acorn.Cslu.WellFormedState w r.1 ∧ r.2.1.Finite := by
  unfold Acorn.Cslu.runBankGtPoolCosted; dsimp only
  have hAccFin : (if state.cfg.baseCfg.maturity ≤ state.stepCount then
      ((Acorn.Cslu.admitNonneg32 accrual).add
        (Acorn.Cslu.admitNonneg32 (state.cfg.baseCfg.replaceRate.mul (Binary32.ofUInt64 count.toUInt64)))).saturate
        .zero Binary32.one
      else Acorn.Cslu.admitNonneg32 accrual).Finite := by
    split
    · let iv : Interval32 := ⟨.zero, Binary32.one, by decide, by decide, by decide⟩
      exact (Interval32.saturate_contains iv _).1
    · exact Acorn.Cslu.admitNonneg32_finite _
  generalize (if state.cfg.baseCfg.maturity ≤ state.stepCount then
      ((Acorn.Cslu.admitNonneg32 accrual).add
        (Acorn.Cslu.admitNonneg32 (state.cfg.baseCfg.replaceRate.mul (Binary32.ofUInt64 count.toUInt64)))).saturate
        .zero Binary32.one
      else Acorn.Cslu.admitNonneg32 accrual) = acc1 at hAccFin ⊢
  rw [CostedWith.ite_val]
  split
  · simp only [CostedWith.op_val]; exact ⟨hWf, hAccFin⟩
  · simp only [csluCostedBind_val]
    cases (Acorn.Cslu.findBankPoolVictimCosted Acorn.Cslu.defaultCsluOps state.cfg
        w.iface.maxActions.word.toNat uStart count state.head.betaNl state.stats).val with
    | none => simp only [CostedWith.op_val]; exact ⟨hWf, hAccFin⟩
    | some u =>
      simp only [csluCostedBind_val, CostedWith.ite_val, CostedWith.op_val]
      have hCfg := hWf.cfgEq
      have hHead1 : Acorn.Cslu.WellFormedReadout w.iface.maxActions.word.toNat
          (replaceGtHeadCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cfg) state.cfg.baseCfg
            w.iface.maxActions.word.toNat u (getB32 state.stats.fMean u) state.head).val := by
        rw [hCfg]
        unfold replaceGtHeadCosted; simp only [csluCostedBind_val, CostedWith.op_val]
        refine Acorn.Cslu.r2a2FoldNatCosted_preserves'
          (Acorn.Cslu.WellFormedReadout w.iface.maxActions.word.toNat)
          w.iface.maxActions.word.toNat 0 state.head _ hWf.headWf fun cur a hCur => by
            simp only [CostedWith.op_val]
            exact { hCur with
              wBiasSize := (setB32_size _ _ _).trans hCur.wBiasSize,
              wBiasFinite := Acorn.Cslu.arrayAll_setB32 hCur.wBiasFinite _ (csluBiasTransfer32_finite w _ _ _),
              wNlSize := (setB32_size _ _ _).trans hCur.wNlSize,
              wNlFinite := Acorn.Cslu.arrayAll_setB32 hCur.wNlFinite _ Acorn.Cslu.zero_finite,
              betaNlSize := (setB32_size _ _ _).trans hCur.betaNlSize,
              betaNlBounded := Acorn.Cslu.arrayAll_setB32 hCur.betaNlBounded _ (csluUpdateBeta32_nl_contains w _ _),
              hNlSize := (setB32_size _ _ _).trans hCur.hNlSize,
              hNlFinite := Acorn.Cslu.arrayAll_setB32 hCur.hNlFinite _ Acorn.Cslu.zero_finite,
              vNlSize := (setB32_size _ _ _).trans hCur.vNlSize,
              vNlNonneg := Acorn.Cslu.arrayAll_setB32 hCur.vNlNonneg _ Acorn.Cslu.zero_nonnegFinite }
      have hSt' : Acorn.Cslu.WellFormedStats (resetGtStats u state.stats) := by
        unfold resetGtStats
        exact ⟨(setB32_size _ _ _).trans hWf.statsWf.fMeanSize,
          Acorn.Cslu.arrayAll_setB32 hWf.statsWf.fMeanFinite _ Acorn.Cslu.zero_finite,
          (setB32_size _ _ _).trans hWf.statsWf.fVarSize,
          Acorn.Cslu.arrayAll_setB32 hWf.statsWf.fVarFinite _ Acorn.Cslu.zero_finite,
          (setB32_size _ _ _).trans hWf.statsWf.rankUtilSize,
          Acorn.Cslu.arrayAll_setB32 hWf.statsWf.rankUtilFinite _ Acorn.Cslu.zero_finite,
          (csluSetNat_size _ _ _).trans hWf.statsWf.unitAgeSize⟩
      have hReplaceSp : ∀ (rng0 : Acorn.Rng.Xoshiro256),
          Acorn.Cslu.WellFormedSparse (replaceGtSparseCosted
            (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cfg)
            state.cfg.baseCfg u state.sparse rng0).val.1 := by
        intro rng0
        unfold replaceGtSparseCosted; simp only [csluCostedBind_val, CostedWith.op_val]
        refine Acorn.Cslu.r2a2FoldNatCosted_apply
          (P := fun q : Array Binary32 × Array Binary32 × Acorn.Rng.Xoshiro256 =>
            q.1.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite q.1 ∧
            q.2.1.size = r2a2CapSparseCount ∧ ArrayAll Binary32.Finite q.2.1)
          (Q := fun q =>
            Acorn.Cslu.WellFormedSparse
              { state.sparse with
                valW := q.1
                valB := setB32 state.sparse.valB u .zero
                gateW := q.2.1
                gateB := setB32 state.sparse.gateB u .zero
                vSp := setB32 state.sparse.vSp u .zero })
          (state.cfg.baseCfg.fanIn / 2) _ _
          ⟨hWf.sparseWf.valWSize, hWf.sparseWf.valWFinite, hWf.sparseWf.gateWSize, hWf.sparseWf.gateWFinite⟩
          (fun q _ ⟨s1, f1, s2, f2⟩ => by
            simp only [CostedWith.op_val]
            exact ⟨(setB32_size _ _ _).trans s1, Acorn.Cslu.arrayAll_setB32 f1 _ (Acorn.Cslu.admit32_finite _),
              (setB32_size _ _ _).trans s2, Acorn.Cslu.arrayAll_setB32 f2 _ (Acorn.Cslu.admit32_finite _)⟩)
          fun _ hSp =>
            ⟨hSp.1, hSp.2.1, (setB32_size _ _ _).trans hWf.sparseWf.valBSize,
              Acorn.Cslu.arrayAll_setB32 hWf.sparseWf.valBFinite _ Acorn.Cslu.zero_finite,
              hSp.2.2.1, hSp.2.2.2, (setB32_size _ _ _).trans hWf.sparseWf.gateBSize,
              Acorn.Cslu.arrayAll_setB32 hWf.sparseWf.gateBFinite _ Acorn.Cslu.zero_finite,
              (setB32_size _ _ _).trans hWf.sparseWf.vSpSize,
              Acorn.Cslu.arrayAll_setB32 hWf.sparseWf.vSpNonneg _ Acorn.Cslu.zero_nonnegFinite⟩
      cases isCross with
      | true =>
        simp only [↓reduceIte]
        have hP1 := csluResetPool1Unit_wf w u
          (Acorn.Rng.Xoshiro256.seed
            (state.baseSeed ^^^ (0xa1b2c3d4e5f60718 : UInt64) ^^^ (u.toUInt64 <<< 32) ^^^
              (Acorn.Cslu.getU32 state.cross.bankResetCnt u + 1).toUInt64))
          (replaceGtHeadCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
            (Acorn.Cslu.Config.forWire w).baseCfg
            w.iface.maxActions.word.toNat u (getB32 state.stats.fMean u) state.head).val
          state.sparse state.cross state.prop (hCfg ▸ hHead1) hWf.sparseWf hWf.crossWf hWf.propWf
        rw [hCfg]
        exact ⟨{ hWf with
          cfgEq := rfl
          sparseWf := { hP1.2.1 with
            valBSize := (setB32_size _ _ _).trans hP1.2.1.valBSize,
            valBFinite := Acorn.Cslu.arrayAll_setB32 hP1.2.1.valBFinite _ Acorn.Cslu.zero_finite,
            gateBSize := (setB32_size _ _ _).trans hP1.2.1.gateBSize,
            gateBFinite := Acorn.Cslu.arrayAll_setB32 hP1.2.1.gateBFinite _ Acorn.Cslu.zero_finite,
            vSpSize := (setB32_size _ _ _).trans hP1.2.1.vSpSize,
            vSpNonneg := Acorn.Cslu.arrayAll_setB32 hP1.2.1.vSpNonneg _ Acorn.Cslu.zero_nonnegFinite }
          crossWf := { hP1.2.2 with bankResetCntSize := (csluSetU32_size _ _ _).trans hP1.2.2.bankResetCntSize }
          headWf := hP1.1
          statsWf := hSt' }, Acorn.Cslu.admitNonneg32_finite _⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨{ hWf with
          sparseWf := { hReplaceSp _ with
            valBSize := (setB32_size _ _ _).trans (hReplaceSp _).valBSize,
            valBFinite := Acorn.Cslu.arrayAll_setB32 (hReplaceSp _).valBFinite _ Acorn.Cslu.zero_finite,
            gateBSize := (setB32_size _ _ _).trans (hReplaceSp _).gateBSize,
            gateBFinite := Acorn.Cslu.arrayAll_setB32 (hReplaceSp _).gateBFinite _ Acorn.Cslu.zero_finite,
            vSpSize := (setB32_size _ _ _).trans (hReplaceSp _).vSpSize,
            vSpNonneg := Acorn.Cslu.arrayAll_setB32 (hReplaceSp _).vSpNonneg _ Acorn.Cslu.zero_nonnegFinite }
          crossWf := { hWf.crossWf with bankResetCntSize := (csluSetU32_size _ _ _).trans hWf.crossWf.bankResetCntSize }
          headWf := hHead1
          statsWf := hSt' }, Acorn.Cslu.admitNonneg32_finite _⟩

private theorem csluInsertTopK_preserves {k : Nat} (hk : 0 < k) (topN obsDim : Nat) (isVar : Bool)
    (sz : Nat) (idxs : Array Nat) (vals : Array Binary32) (ch : Nat) (sc : Binary32)
    (hSz : idxs.size = sz) (hLt : ArrayAll (· < k) idxs) (hCh : ch < k) :
    let r := (Acorn.Cslu.insertTopKCosted topN obsDim isVar idxs vals ch sc).val
    r.1.size = sz ∧ ArrayAll (· < k) r.1 := by
  unfold Acorn.Cslu.insertTopKCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  refine Acorn.Cslu.foldNatCosted_apply
    (P := fun t : Array Nat × Array Binary32 × Nat × Binary32 =>
      t.1.size = sz ∧ ArrayAll (· < k) t.1 ∧ t.2.2.1 < k)
    (Q := fun t => t.1.size = sz ∧ ArrayAll (· < k) t.1)
    topN (idxs, vals, ch, sc) _ ⟨hSz, hLt, hCh⟩
    (fun t _ ⟨s, al, cl⟩ => by
      simp only [CostedWith.op_val]; split
      · exact ⟨(csluSetNat_size _ _ _).trans s, Acorn.Cslu.arrayAll_setNat al _ cl,
          Acorn.Cslu.getNat_lt hk al _⟩
      · exact ⟨s, al, cl⟩)
    fun _ h => ⟨h.1, h.2.1⟩

private theorem csluComputeChanVarScores_nonneg (pOps : Acorn.Cslu.ProposerOps) (cfg : Acorn.Cslu.Config)
    (td : Acorn.Cslu.ProposerTd) (vs : Acorn.Cslu.ProposerVar) (j : Nat) :
    NonnegFinite (Acorn.Cslu.computeChanVarScores pOps cfg td vs j).2 := by
  unfold Acorn.Cslu.computeChanVarScores
  by_cases h1 : td.varSeen < 64
  · rw [ite_eq_left h1]; exact Acorn.Cslu.zero_nonnegFinite
  · rw [ite_eq_right h1]; dsimp only
    split
    · exact Acorn.Cslu.admitNonneg32_nonnegFinite _
    · exact Acorn.Cslu.zero_nonnegFinite

private theorem csluProposerRefreshScores_wf_gen (cfg : Acorn.Cslu.Config)
    (hObsEq : cfg.baseCfg.obsDim = Acorn.Cslu.csluObsDim) (actCount : Nat)
    (wLin : Array Binary32) (prop : Acorn.Cslu.ProposerState)
    (hP : Acorn.Cslu.WellFormedProposer actCount prop) :
    Acorn.Cslu.WellFormedProposer actCount
      (Acorn.Cslu.proposerRefreshScoresCosted Acorn.Cslu.defaultProposerOps
        cfg actCount wLin prop).val := by
  unfold Acorn.Cslu.proposerRefreshScoresCosted; dsimp only
  simp only [csluCostedBind_val, CostedWith.op_val]
  have hRep : ∀ {α : Type} (n : Nat) (v : α),
      (replicateArrayCosted n v : CostedWith Acorn.Cslu.CsluSite (Array α)).val =
        Array.replicate n v := by
    intro α n v; unfold replicateArrayCosted
    simp only [csluCostedBind_val, CostedWith.pure_val, CostedWith.replicate_val]
    rfl
  have hTopEq : min cfg.baseCfg.obsDim Acorn.Cslu.csluTopChansK = Acorn.Cslu.csluTopChans := by
    rw [hObsEq]; rfl
  have hVarEq : min cfg.baseCfg.obsDim Acorn.Cslu.csluTopVarK = Acorn.Cslu.csluTopVar := by
    rw [hObsEq]; rfl
  have hCnt : ∀ (vc : Array Nat),
      (foldNatCosted (min cfg.baseCfg.obsDim Acorn.Cslu.csluTopVarK) 0 fun cnt k =>
        CostedWith.op (σ := Acorn.Cslu.CsluSite) .read (if getNat vc k < cfg.baseCfg.obsDim then cnt + 1 else cnt)).val ≤
        Acorn.Cslu.csluTopVar := by
    intro vc; rw [hVarEq]; unfold foldNatCosted
    refine Acorn.Cslu.foldNatRecCosted_bounded (fun k cnt => cnt ≤ k) Acorn.Cslu.csluTopVar
      Acorn.Cslu.csluTopVar 0 0 _ (by omega) (by omega) fun k cnt _ hc => by
        simp only [CostedWith.op_val]; split <;> omega
  refine Acorn.Cslu.foldNatCosted_bounded_apply
    (P := fun _ (q : Array Binary32 × Array Binary32 × Array Binary32 × Array Nat × Array Binary32 × Array Nat × Array Binary32) =>
      q.1.size = Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.1 ∧
      q.2.1.size = Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.2.1 ∧
      q.2.2.1.size = Acorn.Cslu.csluObsDim ∧ ArrayAll NonnegFinite q.2.2.1 ∧
      q.2.2.2.1.size = Acorn.Cslu.csluTopChans ∧ ArrayAll (· < Acorn.Cslu.csluObsIdxCap) q.2.2.2.1 ∧
      q.2.2.2.2.2.1.size = Acorn.Cslu.csluTopVar ∧ ArrayAll (· < Acorn.Cslu.csluVarChanCap) q.2.2.2.2.2.1)
    (Q := fun q =>
      Acorn.Cslu.WellFormedProposer actCount
        { prop with
          scores :=
            { chanScore := q.1, chanPeak := q.2.1, varScore := q.2.2.1,
              topChans := q.2.2.2.1, topVarChans := q.2.2.2.2.2.1,
              topVarCount := (foldNatCosted
                (min cfg.baseCfg.obsDim Acorn.Cslu.csluTopVarK) 0
                fun cnt k => CostedWith.op (σ := Acorn.Cslu.CsluSite) .read
                  (if getNat q.2.2.2.2.2.1 k < cfg.baseCfg.obsDim then cnt + 1 else cnt)).val } })
    cfg.baseCfg.obsDim _ _
    ⟨hP.chanScoreSize, hP.chanScoreNonneg, hP.chanPeakSize, hP.chanPeakNonneg,
      hP.varScoreSize, hP.varScoreNonneg,
      by dsimp only; rw [hRep, hTopEq]; exact Array.size_replicate,
      by dsimp only; rw [hRep]; exact Acorn.Cslu.arrayAll_replicate _ (by change 0 < 64; omega),
      by dsimp only; rw [hRep, hVarEq]; exact Array.size_replicate,
      by dsimp only; rw [hRep]; exact Acorn.Cslu.arrayAll_replicate _ (by rw [hObsEq]; decide)⟩
    (fun j q hj h => by
      simp only [csluCostedBind_val, CostedWith.op_val]
      have hJ64 : j < Acorn.Cslu.csluObsIdxCap := by rw [hObsEq] at hj; exact hj
      have hJ65 : j < Acorn.Cslu.csluVarChanCap := by
        rw [hObsEq] at hj; unfold Acorn.Cslu.csluObsDim Acorn.Cslu.csluVarChanCap at *; omega
      have hIns1 := fun sc => csluInsertTopK_preserves (k := Acorn.Cslu.csluObsIdxCap) (by decide)
        (min cfg.baseCfg.obsDim Acorn.Cslu.csluTopChansK) cfg.baseCfg.obsDim false Acorn.Cslu.csluTopChans
        q.2.2.2.1 q.2.2.2.2.1 j sc h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 hJ64
      have hIns2 := fun sc => csluInsertTopK_preserves (k := Acorn.Cslu.csluVarChanCap) (by decide)
        (min cfg.baseCfg.obsDim Acorn.Cslu.csluTopVarK) cfg.baseCfg.obsDim true Acorn.Cslu.csluTopVar
        q.2.2.2.2.2.1 q.2.2.2.2.2.2 j sc h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2 hJ65
      exact ⟨(setB32_size _ _ _).trans h.1, Acorn.Cslu.arrayAll_setB32 h.2.1 _ (Acorn.Cslu.admitNonneg32_nonnegFinite _),
        (setB32_size _ _ _).trans h.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.1 _ (Acorn.Cslu.admitNonneg32_nonnegFinite _),
        (setB32_size _ _ _).trans h.2.2.2.2.1,
        Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.1 _ (csluComputeChanVarScores_nonneg _ _ _ _ j),
        (hIns1 _).1, (hIns1 _).2, (hIns2 _).1, (hIns2 _).2⟩)
    fun q hM => { hP with
      chanScoreSize := hM.1, chanScoreNonneg := hM.2.1,
      chanPeakSize := hM.2.2.1, chanPeakNonneg := hM.2.2.2.1,
      varScoreSize := hM.2.2.2.2.1, varScoreNonneg := hM.2.2.2.2.2.1,
      topChansSize := hM.2.2.2.2.2.2.1, topChansLt := hM.2.2.2.2.2.2.2.1,
      topVarChansSize := hM.2.2.2.2.2.2.2.2.1, topVarChansLt := hM.2.2.2.2.2.2.2.2.2,
      topVarCountLt := by
        have hc := hCnt q.2.2.2.2.2.1
        dsimp only; unfold Acorn.Cslu.csluTopVar at hc; unfold Acorn.Cslu.csluTopVarCountCap; omega }

private theorem csluProposerRefreshScores_wf (w : Acorn.Wire.WireInterface)
    (wLin : Array Binary32) (prop : Acorn.Cslu.ProposerState)
    (hP : Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat prop) :
    Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat
      (Acorn.Cslu.proposerRefreshScoresCosted Acorn.Cslu.defaultProposerOps
        (Acorn.Cslu.Config.forWire w) w.iface.maxActions.word.toNat wLin prop).val :=
  csluProposerRefreshScores_wf_gen (Acorn.Cslu.Config.forWire w) rfl
    w.iface.maxActions.word.toNat wLin prop hP

private theorem csluProposerTopMissing_lt (prop : Acorn.Cslu.ProposerState) (existing : Array Nat)
    (base count : Nat) (minScore : Binary32)
    (hTc : ArrayAll (· < Acorn.Cslu.csluObsIdxCap) prop.scores.topChans) :
    match (Acorn.Cslu.proposerTopMissingCosted prop existing base count minScore).val with
    | none => True
    | some c => c < Acorn.Cslu.csluObsIdxCap := by
  unfold Acorn.Cslu.proposerTopMissingCosted; dsimp only
  refine Acorn.Cslu.foldNatCosted_preserves'
    (fun o : Option Nat => match o with | none => True | some c => c < Acorn.Cslu.csluObsIdxCap)
    (min 16 prop.scores.topChans.size) none _ trivial fun picked? k h => by
      cases picked? with
      | some c => simp only [CostedWith.op_val]; exact h
      | none =>
        simp only [CostedWith.ite_val]
        by_cases hLt : (getB32 prop.scores.chanScore (getNat prop.scores.topChans k)).less minScore = true
        · rw [ite_eq_left hLt]; simp only [CostedWith.op_val]
        · rw [ite_eq_right hLt]; simp only [csluCostedBind_val, CostedWith.op_val]
          by_cases hDup : (Acorn.Cslu.containsInSliceCosted existing base count (getNat prop.scores.topChans k)).val = true
          · rw [ite_eq_left hDup]; trivial
          · rw [ite_eq_right hDup]; exact Acorn.Cslu.getNat_lt (by decide) hTc k

private theorem csluRecSlotRewireBatch_wf (cfg : Acorn.Cslu.Config) (stepCount : Nat)
    (rec : Acorn.Cslu.RecState) (prop : Acorn.Cslu.ProposerState)
    (hR : Acorn.Cslu.WellFormedRec rec)
    (hTc : ArrayAll (· < Acorn.Cslu.csluObsIdxCap) prop.scores.topChans) :
    Acorn.Cslu.WellFormedRec
      (Acorn.Cslu.recSlotRewireBatchCosted Acorn.Cslu.defaultProposerOps cfg stepCount rec prop).val := by
  unfold Acorn.Cslu.recSlotRewireBatchCosted; dsimp only
  refine Acorn.Cslu.foldNatCosted_preserves' Acorn.Cslu.WellFormedRec (min 4 cfg.memUnits) rec _ hR fun cur bi hC => by
    simp only [csluCostedBind_val]
    let h := max 1 cfg.memUnits
    let u := (((stepCount / 128) * 4) % h + bi) % h
    have hCand := csluProposerTopMissing_lt prop cur.wiring.inIdx (u * cfg.sparseFanIn)
      cfg.sparseFanIn cfg.proposer.minProposalScore hTc
    cases hM : (Acorn.Cslu.proposerTopMissingCosted prop cur.wiring.inIdx (u * cfg.sparseFanIn)
        cfg.sparseFanIn cfg.proposer.minProposalScore).val with
    | none => simp only [CostedWith.op_val]; exact hC
    | some newCh =>
      rw [hM] at hCand; simp only [csluCostedBind_val]
      cases (Acorn.Cslu.findRewireSlotCosted _ _ _ _ _ _).val with
      | none => simp only [CostedWith.op_val]; exact hC
      | some k =>
        simp only [CostedWith.op_val]; unfold Acorn.Cslu.rewireOneSlot
        exact { hC with
          wgSize := (setB32_size _ _ _).trans hC.wgSize,
          wgFinite := Acorn.Cslu.arrayAll_setB32 hC.wgFinite _ Acorn.Cslu.zero_finite,
          wvSize := (setB32_size _ _ _).trans hC.wvSize,
          wvFinite := Acorn.Cslu.arrayAll_setB32 hC.wvFinite _ Acorn.Cslu.zero_finite,
          eWgSize := (setB32_size _ _ _).trans hC.eWgSize,
          eWgFinite := Acorn.Cslu.arrayAll_setB32 hC.eWgFinite _ Acorn.Cslu.zero_finite,
          eWvSize := (setB32_size _ _ _).trans hC.eWvSize,
          eWvFinite := Acorn.Cslu.arrayAll_setB32 hC.eWvFinite _ Acorn.Cslu.zero_finite,
          vWgSize := (setB32_size _ _ _).trans hC.vWgSize,
          vWgNonneg := Acorn.Cslu.arrayAll_setB32 hC.vWgNonneg _ Acorn.Cslu.zero_nonnegFinite,
          vWvSize := (setB32_size _ _ _).trans hC.vWvSize,
          vWvNonneg := Acorn.Cslu.arrayAll_setB32 hC.vWvNonneg _ Acorn.Cslu.zero_nonnegFinite,
          inIdxSize := (csluSetNat_size _ _ _).trans hC.inIdxSize,
          inIdxLt := Acorn.Cslu.arrayAll_setNat hC.inIdxLt _ hCand,
          slotUtilSize := (setB32_size _ _ _).trans hC.slotUtilSize,
          slotUtilNonneg := Acorn.Cslu.arrayAll_setB32 hC.slotUtilNonneg _ Acorn.Cslu.zero_nonnegFinite,
          slotAgeSize := (csluSetNat_size _ _ _).trans hC.slotAgeSize }

private theorem csluCrossBindPool1_wf (cfg : Acorn.Cslu.Config) (sp : SparseParams)
    (cr : Acorn.Cslu.CrossExtra) (rankUtil : Array Binary32) (prop : Acorn.Cslu.ProposerState)
    (hSp : Acorn.Cslu.WellFormedSparse sp) (hCr : Acorn.Cslu.WellFormedCross cr)
    (hTv : ArrayAll (· < Acorn.Cslu.csluVarChanCap) prop.scores.topVarChans) :
    let t := (Acorn.Cslu.crossBindPool1Costed cfg sp cr rankUtil prop).val
    Acorn.Cslu.WellFormedSparse t.1 ∧ Acorn.Cslu.WellFormedCross t.2 := by
  unfold Acorn.Cslu.crossBindPool1Costed; simp only [CostedWith.ite_val]
  split
  · refine Acorn.Cslu.foldNatCosted_preserves'
      (fun p => Acorn.Cslu.WellFormedSparse p.1 ∧ Acorn.Cslu.WellFormedCross p.2)
      (cfg.baseCfg.bankSize / 2) (sp, cr) _ ⟨hSp, hCr⟩ fun (cSp, cCr) pu ⟨hS, hC⟩ => by
        simp only [CostedWith.op_val]; split
        · split
          · have hC' : Acorn.Cslu.WellFormedCross
                { cCr with
                  pool1ValIdx := setNat cCr.pool1ValIdx pu
                    (getNat prop.scores.topVarChans (pu % min 8 prop.scores.topVarCount))
                  crossBound := Acorn.Cslu.setBool cCr.crossBound pu true } :=
              { hC with
                pool1ValIdxSize := (csluSetNat_size _ _ _).trans hC.pool1ValIdxSize,
                pool1ValIdxLt := Acorn.Cslu.arrayAll_setNat hC.pool1ValIdxLt _ (Acorn.Cslu.getNat_lt (by decide) hTv _),
                crossBoundSize := (csluSetBool_size _ _ _).trans hC.crossBoundSize }
            split
            · exact ⟨{ hS with
                valWSize := (setB32_size _ _ _).trans hS.valWSize,
                valWFinite := Acorn.Cslu.arrayAll_setB32 hS.valWFinite _ Acorn.Cslu.one_finite,
                valBSize := (setB32_size _ _ _).trans hS.valBSize,
                valBFinite := Acorn.Cslu.arrayAll_setB32 hS.valBFinite _ Acorn.Cslu.zero_finite,
                vSpSize := (setB32_size _ _ _).trans hS.vSpSize,
                vSpNonneg := Acorn.Cslu.arrayAll_setB32 hS.vSpNonneg _ Acorn.Cslu.zero_nonnegFinite }, hC'⟩
            · exact ⟨hS, hC'⟩
          · exact ⟨hS, hC⟩
        · exact ⟨hS, hC⟩
  · simp only [CostedWith.op_val]; exact ⟨hSp, hCr⟩

private theorem csluRecSlotAndCrossGt_wf (w : Acorn.Wire.WireInterface) (state : Acorn.Cslu.CsluState w)
    (hWf : Acorn.Cslu.WellFormedState w state) :
    Acorn.Cslu.WellFormedState w
      (Acorn.Cslu.recSlotAndCrossGtStepCosted Acorn.Cslu.defaultProposerOps state).val := by
  have hCfg := hWf.cfgEq
  unfold Acorn.Cslu.recSlotAndCrossGtStepCosted; simp only [csluCostedBind_val, CostedWith.ite_val]
  have hWr1 : Acorn.Cslu.WellFormedRec { state.mem with
      wiring := (Acorn.Cslu.updateSlotUtilitiesCosted state.cfg state.mem state.prop.traces.x2Ema).val } := by
    unfold Acorn.Cslu.updateSlotUtilitiesCosted; simp only [csluCostedBind_val, CostedWith.op_val]
    refine Acorn.Cslu.foldNatCosted_apply
      (P := fun p : Array Binary32 × Array Nat =>
        p.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll NonnegFinite p.1 ∧ p.2.size = Acorn.Cslu.csluMemSlots)
      (Q := fun p =>
        Acorn.Cslu.WellFormedRec
          { state.mem with wiring := { state.mem.wiring with slotUtil := p.1, slotAge := p.2 } })
      (state.cfg.memUnits * state.cfg.sparseFanIn)
      (state.mem.wiring.slotUtil, state.mem.wiring.slotAge) _
      ⟨hWf.recWf.slotUtilSize, hWf.recWf.slotUtilNonneg, hWf.recWf.slotAgeSize⟩
      (fun p _ ⟨s1, n1, s2⟩ => by
        simp only [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans s1,
          Acorn.Cslu.arrayAll_setB32 n1 _ (Acorn.Cslu.admitNonneg32_nonnegFinite _),
          (csluSetNat_size _ _ _).trans s2⟩)
      fun _ hU => { hWf.recWf with slotUtilSize := hU.1, slotUtilNonneg := hU.2.1, slotAgeSize := hU.2.2 }
  split
  · simp only [CostedWith.op_val]
    have hProp1 : Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat
        (Acorn.Cslu.proposerRefreshScoresCosted Acorn.Cslu.defaultProposerOps state.cfg
          w.iface.maxActions.word.toNat state.head.wLin state.prop).val := by
      rw [hCfg]; exact csluProposerRefreshScores_wf w state.head.wLin state.prop hWf.propWf
    exact { hWf with
      sparseWf := by
        dsimp only; split
        · exact (csluCrossBindPool1_wf state.cfg state.sparse state.cross state.stats.rankUtil _
            hWf.sparseWf hWf.crossWf hProp1.topVarChansLt).1
        · exact hWf.sparseWf
      crossWf := by
        dsimp only; split
        · exact (csluCrossBindPool1_wf state.cfg state.sparse state.cross state.stats.rankUtil _
            hWf.sparseWf hWf.crossWf hProp1.topVarChansLt).2
        · exact hWf.crossWf
      recWf := by
        dsimp only; split
        · exact csluRecSlotRewireBatch_wf state.cfg state.stepCount _ _ hWr1 hProp1.topChansLt
        · exact hWr1
      propWf := hProp1 }
  · simp only [CostedWith.op_val]; exact { hWf with recWf := hWr1 }

private theorem csluResetRecUnitReadout_wf (w : Acorn.Wire.WireInterface) (v : Nat)
    (hMeanV : Binary32) (urRng : Acorn.Rng.Xoshiro256)
    (wb : Array Binary32) (mh : Acorn.Cslu.MemReadout)
    (hWbSz : wb.size = w.iface.maxActions.word.toNat) (hWbFin : ArrayAll Binary32.Finite wb)
    (hMh : Acorn.Cslu.WellFormedMemHead w.iface.maxActions.word.toNat mh) :
    let t := (Acorn.Cslu.resetRecUnitReadoutCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) w.iface.maxActions.word.toNat v hMeanV urRng wb mh).val
    t.1.size = w.iface.maxActions.word.toNat ∧ ArrayAll Binary32.Finite t.1 ∧
    Acorn.Cslu.WellFormedMemHead w.iface.maxActions.word.toNat t.2 := by
  unfold Acorn.Cslu.resetRecUnitReadoutCosted; simp only [csluCostedBind_val, CostedWith.ite_val]
  let p1 := (foldNatCosted w.iface.maxActions.word.toNat (wb, mh) fun (wb0, mh0) a =>
      let idx := a * (Acorn.Cslu.Config.forWire w).memUnits + v
      let wbNew := biasTransfer32 (Acorn.Cslu.Config.forWire w).baseCfg (getB32 wb0 a) hMeanV (getB32 mh0.wMem idx)
      CostedWith.op (σ := Acorn.Cslu.CsluSite) .gtReplace
        (setB32 wb0 a wbNew,
          { wMem := setB32 mh0.wMem idx .zero
            betaMem := setB32 mh0.betaMem idx
              (updateBeta32 (Acorn.Cslu.Config.forWire w).baseCfg .linear
                (Portable.ln (Acorn.Cslu.Config.forWire w).alphaInitMem) .zero)
            hMem := setB32 mh0.hMem idx .zero
            vMem := setB32 mh0.vMem idx .zero })).val
  have h1 : p1.1.size = w.iface.maxActions.word.toNat ∧ ArrayAll Binary32.Finite p1.1 ∧
      Acorn.Cslu.WellFormedMemHead w.iface.maxActions.word.toNat p1.2 :=
    Acorn.Cslu.foldNatCosted_preserves'
      (fun p : Array Binary32 × Acorn.Cslu.MemReadout =>
        p.1.size = w.iface.maxActions.word.toNat ∧ ArrayAll Binary32.Finite p.1 ∧
        Acorn.Cslu.WellFormedMemHead w.iface.maxActions.word.toNat p.2)
      w.iface.maxActions.word.toNat (wb, mh) _ ⟨hWbSz, hWbFin, hMh⟩ fun p _ ⟨ws, wf, hm⟩ => by
        simp only [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans ws,
          Acorn.Cslu.arrayAll_setB32 wf _ (csluBiasTransfer32_finite w _ _ _),
          ⟨(setB32_size _ _ _).trans hm.wMemSize, Acorn.Cslu.arrayAll_setB32 hm.wMemFinite _ Acorn.Cslu.zero_finite,
            (setB32_size _ _ _).trans hm.betaMemSize,
            Acorn.Cslu.arrayAll_setB32 hm.betaMemBounded _ (csluUpdateBeta32_lin_contains w _ _),
            (setB32_size _ _ _).trans hm.hMemSize, Acorn.Cslu.arrayAll_setB32 hm.hMemFinite _ Acorn.Cslu.zero_finite,
            (setB32_size _ _ _).trans hm.vMemSize, Acorn.Cslu.arrayAll_setB32 hm.vMemNonneg _ Acorn.Cslu.zero_nonnegFinite⟩⟩
  split
  · simp only [CostedWith.op_val]
    have h2 : let q := (foldNatCosted w.iface.maxActions.word.toNat
        (p1.2.wMem, PortableTrig.zero64, urRng)
        fun (arr, s, r) a =>
          let (val, r1) := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultWmScale r
          CostedWith.op (σ := Acorn.Cslu.CsluSite) .gtReplace
            (setB32 arr (a * (Acorn.Cslu.Config.forWire w).memUnits + v) val, s.add (Conversion.widen val), r1)).val
        q.1.size = w.iface.maxActions.word.toNat * Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite q.1 :=
      Acorn.Cslu.foldNatCosted_preserves'
        (fun q : Array Binary32 × Binary64 × Acorn.Rng.Xoshiro256 =>
          q.1.size = w.iface.maxActions.word.toNat * Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite q.1)
        _ _ _ ⟨h1.2.2.wMemSize, h1.2.2.wMemFinite⟩ fun q _ ⟨s, f⟩ => by
          simp only [CostedWith.op_val]
          exact ⟨(setB32_size _ _ _).trans s, Acorn.Cslu.arrayAll_setB32 f _ (csluUnifWeight_default_finite _ _)⟩
    refine Acorn.Cslu.foldNatCosted_apply
      (P := fun a => a.size = w.iface.maxActions.word.toNat * Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite a)
      (Q := fun a =>
        p1.1.size = w.iface.maxActions.word.toNat ∧ ArrayAll Binary32.Finite p1.1 ∧
        Acorn.Cslu.WellFormedMemHead w.iface.maxActions.word.toNat { p1.2 with wMem := a })
      w.iface.maxActions.word.toNat _ _ h2
      (fun a _ ⟨s, f⟩ => by
        simp only [CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans s, Acorn.Cslu.arrayAll_setB32 f _ (Acorn.Cslu.admitCsluOp_default_finite _)⟩)
      fun _ h3 => ⟨h1.1, h1.2.1, { h1.2.2 with wMemSize := h3.1, wMemFinite := h3.2 }⟩
  · simp only [CostedWith.op_val]; exact h1

private theorem csluResetRecUnitWeights_wf (cfg : Acorn.Cslu.Config) (v : Nat)
    (rec : Acorn.Cslu.RecState) (rcnt : UInt32) (hR : Acorn.Cslu.WellFormedRec rec) :
    Acorn.Cslu.WellFormedRec (Acorn.Cslu.resetRecUnitWeightsCosted cfg v rec rcnt).val := by
  unfold Acorn.Cslu.resetRecUnitWeightsCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  refine Acorn.Cslu.foldNatCosted_apply
    (P := fun t : Array Binary32 × Array Binary32 × Array Binary32 × Array Binary32 ×
        Array Binary32 × Array Binary32 × Array Binary32 × Array Nat =>
      t.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite t.1 ∧
      t.2.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite t.2.1 ∧
      t.2.2.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite t.2.2.1 ∧
      t.2.2.2.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll Binary32.Finite t.2.2.2.1 ∧
      t.2.2.2.2.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll NonnegFinite t.2.2.2.2.1 ∧
      t.2.2.2.2.2.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll NonnegFinite t.2.2.2.2.2.1 ∧
      t.2.2.2.2.2.2.1.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll NonnegFinite t.2.2.2.2.2.2.1 ∧
      t.2.2.2.2.2.2.2.size = Acorn.Cslu.csluMemSlots)
    (Q := fun t =>
      Acorn.Cslu.WellFormedRec
        { params :=
            { bg := setB32 rec.params.bg v (Acorn.Cslu.initBgForUnit v)
              bv := setB32 rec.params.bv v .zero
              wg := t.1, wv := t.2.1 }
          traces :=
            { eBg := setB32 rec.traces.eBg v .zero
              eBv := setB32 rec.traces.eBv v .zero
              eWg := t.2.2.1, eWv := t.2.2.2.1
              vBg := setB32 rec.traces.vBg v .zero
              vBv := setB32 rec.traces.vBv v .zero
              vWg := t.2.2.2.2.1, vWv := t.2.2.2.2.2.1 }
          dyn :=
            { hCur := setB32 rec.dyn.hCur v .zero
              hPrev := setB32 rec.dyn.hPrev v .zero
              hMean := setB32 rec.dyn.hMean v .zero
              hVar := setB32 rec.dyn.hVar v .zero
              recUtil := setB32 rec.dyn.recUtil v .zero
              recAge := setNat rec.dyn.recAge v 0 }
          wiring :=
            { rec.wiring with
              slotUtil := t.2.2.2.2.2.2.1
              slotAge := t.2.2.2.2.2.2.2
              recResetCnt := Acorn.Cslu.setU32 rec.wiring.recResetCnt v rcnt } })
    cfg.sparseFanIn _ _
    ⟨hR.wgSize, hR.wgFinite, hR.wvSize, hR.wvFinite,
      hR.eWgSize, hR.eWgFinite, hR.eWvSize, hR.eWvFinite,
      hR.vWgSize, hR.vWgNonneg, hR.vWvSize, hR.vWvNonneg,
      hR.slotUtilSize, hR.slotUtilNonneg, hR.slotAgeSize⟩
    (fun t _ h => by
      simp only [CostedWith.op_val]
      exact ⟨(setB32_size _ _ _).trans h.1, Acorn.Cslu.arrayAll_setB32 h.2.1 _ Acorn.Cslu.zero_finite,
        (setB32_size _ _ _).trans h.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.1 _ Acorn.Cslu.zero_finite,
        (setB32_size _ _ _).trans h.2.2.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.1 _ Acorn.Cslu.zero_finite,
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.1 _ Acorn.Cslu.zero_finite,
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.1 _ Acorn.Cslu.zero_nonnegFinite,
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.1 _ Acorn.Cslu.zero_nonnegFinite,
        (setB32_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ Acorn.Cslu.zero_nonnegFinite,
        (csluSetNat_size _ _ _).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
    fun _ hK => ⟨(setB32_size _ _ _).trans hR.bgSize,
      Acorn.Cslu.arrayAll_setB32 hR.bgBounded _ (Acorn.Cslu.initBgForUnit_contains v),
      (setB32_size _ _ _).trans hR.bvSize,
      Acorn.Cslu.arrayAll_setB32 hR.bvBounded _ Acorn.Cslu.zero_in_csluBvRange,
      hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.1,
      (setB32_size _ _ _).trans hR.eBgSize, Acorn.Cslu.arrayAll_setB32 hR.eBgFinite _ Acorn.Cslu.zero_finite,
      (setB32_size _ _ _).trans hR.eBvSize, Acorn.Cslu.arrayAll_setB32 hR.eBvFinite _ Acorn.Cslu.zero_finite,
      hK.2.2.2.2.1, hK.2.2.2.2.2.1, hK.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.1,
      (setB32_size _ _ _).trans hR.vBgSize, Acorn.Cslu.arrayAll_setB32 hR.vBgNonneg _ Acorn.Cslu.zero_nonnegFinite,
      (setB32_size _ _ _).trans hR.vBvSize, Acorn.Cslu.arrayAll_setB32 hR.vBvNonneg _ Acorn.Cslu.zero_nonnegFinite,
      hK.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.1,
      hK.2.2.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.2.2.1,
      (setB32_size _ _ _).trans hR.hCurSize, Acorn.Cslu.arrayAll_setB32 hR.hCurFinite _ Acorn.Cslu.zero_finite,
      (setB32_size _ _ _).trans hR.hPrevSize, Acorn.Cslu.arrayAll_setB32 hR.hPrevFinite _ Acorn.Cslu.zero_finite,
      (setB32_size _ _ _).trans hR.hMeanSize, Acorn.Cslu.arrayAll_setB32 hR.hMeanFinite _ Acorn.Cslu.zero_finite,
      (setB32_size _ _ _).trans hR.hVarSize, Acorn.Cslu.arrayAll_setB32 hR.hVarNonneg _ Acorn.Cslu.zero_nonnegFinite,
      (setB32_size _ _ _).trans hR.recUtilSize, Acorn.Cslu.arrayAll_setB32 hR.recUtilNonneg _ Acorn.Cslu.zero_nonnegFinite,
      (csluSetNat_size _ _ _).trans hR.recAgeSize,
      hR.inIdxSize, hR.inIdxLt,
      hK.2.2.2.2.2.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hK.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      (csluSetU32_size _ _ _).trans hR.recResetCntSize⟩

private theorem csluReloadRecAdaptSlots_wf (cfg : Acorn.Cslu.Config) (v : Nat)
    (rec : Acorn.Cslu.RecState) (prop : Acorn.Cslu.ProposerState)
    (hR : Acorn.Cslu.WellFormedRec rec)
    (hTc : ArrayAll (· < Acorn.Cslu.csluObsIdxCap) prop.scores.topChans) :
    Acorn.Cslu.WellFormedRec (Acorn.Cslu.reloadRecAdaptSlotsCosted cfg v rec prop).val := by
  unfold Acorn.Cslu.reloadRecAdaptSlotsCosted; simp only [csluCostedBind_val, CostedWith.op_val]
  refine Acorn.Cslu.foldNatCosted_apply
    (P := fun a => a.size = Acorn.Cslu.csluMemSlots ∧ ArrayAll (· < Acorn.Cslu.csluObsIdxCap) a)
    (Q := fun a => Acorn.Cslu.WellFormedRec { rec with wiring := { rec.wiring with inIdx := a } })
    (min cfg.sparseFanIn cfg.adaptSlots) rec.wiring.inIdx _ ⟨hR.inIdxSize, hR.inIdxLt⟩
    (fun a _ ⟨sz, lt⟩ => by
      simp only [csluCostedBind_val]
      have hCand := csluProposerTopMissing_lt prop a (v * cfg.sparseFanIn)
        cfg.sparseFanIn cfg.proposer.resetMinProposalScore hTc
      cases hM : (Acorn.Cslu.proposerTopMissingCosted prop a (v * cfg.sparseFanIn)
          cfg.sparseFanIn cfg.proposer.resetMinProposalScore).val with
      | none => simp only [CostedWith.op_val]; exact ⟨sz, lt⟩
      | some ch =>
        rw [hM] at hCand; simp only [CostedWith.op_val]
        exact ⟨(csluSetNat_size _ _ _).trans sz, Acorn.Cslu.arrayAll_setNat lt _ hCand⟩)
    fun _ hIn => { hR with inIdxSize := hIn.1, inIdxLt := hIn.2 }

private theorem csluRecUnitGt_wf (w : Acorn.Wire.WireInterface) (state : Acorn.Cslu.CsluState w)
    (hWf : Acorn.Cslu.WellFormedState w state) :
    Acorn.Cslu.WellFormedState w
      (Acorn.Cslu.recUnitGtStepCosted Acorn.Cslu.defaultCsluOps state).val := by
  have hCfg := hWf.cfgEq
  unfold Acorn.Cslu.recUnitGtStepCosted; simp only [csluCostedBind_val, CostedWith.ite_val]
  have hRec1 : Acorn.Cslu.WellFormedRec { state.mem with
      dyn := (Acorn.Cslu.updateRecUnitStatsCosted state.cfg w.iface.maxActions.word.toNat
        state.mem state.memHead.wMem state.head.wNl state.cross.gateWMem).val } := by
    unfold Acorn.Cslu.updateRecUnitStatsCosted; simp only [csluCostedBind_val, CostedWith.op_val]
    refine Acorn.Cslu.foldNatCosted_apply
      (P := fun q : Array Binary32 × Array Binary32 × Array Binary32 × Array Nat =>
        q.1.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite q.1 ∧
        q.2.1.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll NonnegFinite q.2.1 ∧
        q.2.2.1.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll NonnegFinite q.2.2.1 ∧
        q.2.2.2.size = Acorn.Cslu.csluMemUnits)
      (Q := fun q =>
        Acorn.Cslu.WellFormedRec
          { state.mem with dyn := { state.mem.dyn with hMean := q.1, hVar := q.2.1, recUtil := q.2.2.1, recAge := q.2.2.2 } })
      state.cfg.memUnits
      (state.mem.dyn.hMean, state.mem.dyn.hVar, state.mem.dyn.recUtil, state.mem.dyn.recAge) _
      ⟨hWf.recWf.hMeanSize, hWf.recWf.hMeanFinite, hWf.recWf.hVarSize, hWf.recWf.hVarNonneg,
        hWf.recWf.recUtilSize, hWf.recWf.recUtilNonneg, hWf.recWf.recAgeSize⟩
      (fun q _ h => by
        simp only [csluCostedBind_val, CostedWith.op_val]
        exact ⟨(setB32_size _ _ _).trans h.1, Acorn.Cslu.arrayAll_setB32 h.2.1 _ (Acorn.Cslu.admit32_finite _),
          (setB32_size _ _ _).trans h.2.2.1, Acorn.Cslu.arrayAll_setB32 h.2.2.2.1 _ (Acorn.Cslu.admitNonneg32_nonnegFinite _),
          (setB32_size _ _ _).trans h.2.2.2.2.1,
          Acorn.Cslu.arrayAll_setB32 h.2.2.2.2.2.1 _ (Acorn.Cslu.admitNonneg32_nonnegFinite _),
          (csluSetNat_size _ _ _).trans h.2.2.2.2.2.2⟩)
      fun _ hD => { hWf.recWf with
        hMeanSize := hD.1, hMeanFinite := hD.2.1, hVarSize := hD.2.2.1, hVarNonneg := hD.2.2.2.1,
        recUtilSize := hD.2.2.2.2.1, recUtilNonneg := hD.2.2.2.2.2.1, recAgeSize := hD.2.2.2.2.2.2 }
  split
  · simp only [CostedWith.op_val]
    refine Acorn.Cslu.foldNatCosted_apply
      (P := fun q : Array Binary32 × Acorn.Cslu.MemReadout × Acorn.Cslu.RecState =>
        q.1.size = w.iface.maxActions.word.toNat ∧ ArrayAll Binary32.Finite q.1 ∧
        Acorn.Cslu.WellFormedMemHead w.iface.maxActions.word.toNat q.2.1 ∧ Acorn.Cslu.WellFormedRec q.2.2)
      (Q := fun q =>
        Acorn.Cslu.WellFormedState w
          { state with head := { state.head with wBias := q.1 }, memHead := q.2.1, mem := q.2.2 })
      2 (state.head.wBias, state.memHead, { state.mem with dyn := _ }) _
      ⟨hWf.headWf.wBiasSize, hWf.headWf.wBiasFinite, hWf.memHeadWf, hRec1⟩
      (fun (wb, mh, rCur) _ ⟨hWbSz, hWbFin, hMh, hR⟩ => by
        simp only [csluCostedBind_val]
        cases (Acorn.Cslu.findDeadRecVictimCosted Acorn.Cslu.defaultCsluOps state.cfg rCur.dyn _).val with
        | none => simp only [CostedWith.op_val]; exact ⟨hWbSz, hWbFin, hMh, hR⟩
        | some v =>
          unfold Acorn.Cslu.recResetUnitCosted; simp only [csluCostedBind_val, CostedWith.op_val]
          have hRo := fun hm rng => csluResetRecUnitReadout_wf w v hm rng wb mh hWbSz hWbFin hMh
          have hWts := fun rc => csluResetRecUnitWeights_wf state.cfg v rCur rc hR
          have hRel := fun rc => csluReloadRecAdaptSlots_wf state.cfg v _ state.prop (hWts rc) hWf.propWf.topChansLt
          rw [hCfg]
          exact ⟨(hRo _ _).1, (hRo _ _).2.1, (hRo _ _).2.2, hCfg ▸ hRel _⟩)
      fun _ hLoop => { hWf with
        headWf := { hWf.headWf with wBiasSize := hLoop.1, wBiasFinite := hLoop.2.1 }
        memHeadWf := hLoop.2.2.1
        recWf := hLoop.2.2.2 }
  · simp only [CostedWith.op_val]; exact { hWf with recWf := hRec1 }

private theorem csluStepCorePostLearn_wf (w : Acorn.Wire.WireInterface)
    (st2 : Acorn.Cslu.CsluState w) (obs fwdG fwdV fwdHNext feats pPre qPre : Array Binary32)
    (action : Fin w.iface.maxActions.word.toNat) (qAct : Binary32)
    (hWf2 : Acorn.Cslu.WellFormedState w st2)
    (hObsWf : obs.size = Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite obs)
    (hHNextWf : fwdHNext.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite fwdHNext)
    (hBankWf : feats.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite feats ∧
      pPre.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite pPre ∧
      qPre.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite qPre)
    (hQActFin : qAct.Finite) :
    Acorn.Cslu.WellFormedState w
      (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultProposerOps
        w st2 obs fwdG fwdV fwdHNext feats pPre qPre action qAct).val.2 := by
  unfold Acorn.Cslu.stepCorePostLearnCosted
  simp only [csluCostedBind_val, CostedWith.op_val]
  let rec3 := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.mem obs
    fwdG fwdV fwdHNext).val
  let gBcast := (Acorn.Cslu.pickGBcastCosted st2.cfg rec3.dyn.recUtil fwdG).val
  have hRec3 : Acorn.Cslu.WellFormedRec rec3 := by
    dsimp only [rec3]; rw [hWf2.cfgEq]
    exact csluRecAdvanceTraces_wf w st2.mem obs fwdG fwdV fwdHNext hWf2.recWf hHNextWf.1 hHNextWf.2
  have hProp3 : Acorn.Cslu.WellFormedProposer w.iface.maxActions.word.toNat
      (Acorn.Cslu.proposerAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.prop obs gBcast).val := by
    rw [hWf2.cfgEq]
    exact csluProposerAdvanceTraces_wf w st2.prop obs gBcast hWf2.propWf
  have hStats3 : Acorn.Cslu.WellFormedStats
      (Acorn.Cslu.updateBankUtilitiesCsluCosted st2.cfg w.iface.maxActions.word.toNat
        st2.head.wNl feats rec3.dyn.hCur st2.stats).val := by
    rw [hWf2.cfgEq]
    exact csluUpdateBankUtilities_wf w st2.head.wNl feats rec3.dyn.hCur st2.stats hWf2.statsWf
  let st3 : Acorn.Cslu.CsluState w :=
    { st2 with
      mem := rec3
      prop := (Acorn.Cslu.proposerAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.prop obs gBcast).val
      stats := (Acorn.Cslu.updateBankUtilitiesCsluCosted st2.cfg w.iface.maxActions.word.toNat
        st2.head.wNl feats rec3.dyn.hCur st2.stats).val
      stepCount := st2.stepCount + 1 }
  have hWf3 : Acorn.Cslu.WellFormedState w st3 :=
    { hWf2 with recWf := hRec3, propWf := hProp3, statsWf := hStats3 }
  have hP0 := csluRunBankGtPool_wf w st3 0 (st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false hWf3
  let st4 : Acorn.Cslu.CsluState w :=
    { (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st3 0 (st3.cfg.baseCfg.bankSize / 2)
        st3.gtAccrualP0 false).val.1 with
      gtAccrualP0 := (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st3 0
        (st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false).val.2.1 }
  have hWf4 : Acorn.Cslu.WellFormedState w st4 := { hP0.1 with gtP0Finite := hP0.2 }
  have hP1 := csluRunBankGtPool_wf w st4 (st3.cfg.baseCfg.bankSize / 2)
    (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) st4.gtAccrualP1 true hWf4
  let st5 : Acorn.Cslu.CsluState w :=
    { (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st4 (st3.cfg.baseCfg.bankSize / 2)
        (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) st4.gtAccrualP1 true).val.1 with
      gtAccrualP1 := (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st4
        (st3.cfg.baseCfg.bankSize / 2) (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2)
        st4.gtAccrualP1 true).val.2.1 }
  have hWf5 : Acorn.Cslu.WellFormedState w st5 := { hP1.1 with gtP1Finite := hP1.2 }
  have hWf6 := csluRecSlotAndCrossGt_wf w st5 hWf5
  have hWf7 := csluRecUnitGt_wf w (Acorn.Cslu.recSlotAndCrossGtStepCosted Acorn.Cslu.defaultProposerOps st5).val hWf6
  have hZeroMask : ∀ (rep? : Option Nat) (a b c : Array Binary32),
      a.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite a ∧
      b.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite b ∧
      c.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite c →
      let t := match rep? with
        | none => (a, b, c)
        | some u => (setB32 a u .zero, setB32 b u .zero, setB32 c u .zero)
      t.1.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite t.1 ∧
      t.2.1.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite t.2.1 ∧
      t.2.2.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite t.2.2 := by
    intro rep? a b c ⟨s1, f1, s2, f2, s3, f3⟩
    cases rep? with
    | none => exact ⟨s1, f1, s2, f2, s3, f3⟩
    | some u =>
      exact ⟨(setB32_size _ _ _).trans s1, Acorn.Cslu.arrayAll_setB32 f1 _ Acorn.Cslu.zero_finite,
        (setB32_size _ _ _).trans s2, Acorn.Cslu.arrayAll_setB32 f2 _ Acorn.Cslu.zero_finite,
        (setB32_size _ _ _).trans s3, Acorn.Cslu.arrayAll_setB32 f3 _ Acorn.Cslu.zero_finite⟩
  have hM1 := hZeroMask
    (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st3 0 (st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false).val.2.2
    feats pPre qPre hBankWf
  have hM2 := hZeroMask
    (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st4 (st3.cfg.baseCfg.bankSize / 2)
      (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) st4.gtAccrualP1 true).val.2.2
    _ _ _ hM1
  exact { hWf7 with
    prevWf := ⟨hObsWf.1, hObsWf.2, hM2.1, hM2.2.1, hM2.2.2.1, hM2.2.2.2.1,
      hM2.2.2.2.2.1, hM2.2.2.2.2.2, hQActFin, hWf7.recWf.hCurSize, hWf7.recWf.hCurFinite⟩ }

theorem csluOr2Or3Init_wellFormed (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    CsluOr2Or3WellFormed w (csluOr2Or3Init w seed) := by
  unfold csluOr2Or3Init csluOr2Or3InitCosted
  simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  exact ⟨Acorn.Cslu.csluWireInit_wellFormed w seed, or2Init_wellFormed w seed, or3Init_wellFormed w⟩

theorem csluOr2Or3Step_preserves_wf (w : Acorn.Wire.WireInterface)
    (state : CsluOr2Or3State w) (percept : Acorn.Poly.PolyPercept w.iface)
    (hWf : CsluOr2Or3WellFormed w state) :
    CsluOr2Or3WellFormed w (csluOr2Or3Step w state percept).2 ∧
    (csluOr2Or3Step w state percept).2.or2.base.stepIdx = satIncU64 state.or2.base.stepIdx ∧
    (csluOr2Or3Step w state percept).2.or3.fifo.stepIdx = satIncU64 state.or3.fifo.stepIdx := by
  have hCfg := hWf.csluWf.cfgEq
  have hOr2Pre := or2PreLearn_preserves_wf w state.or2 percept.obs hWf.or2Wf
  unfold csluOr2Or3Step csluOr2Or3StepCosted
  simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  let or2Pre := (or2PreLearnCosted (Or2Config.forWire w) state.or2 percept.obs).val
  let rew := csluOr2Or3ComputeRewCtx w state.cslu
    (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps percept.reward)
  let fwd := (csluForwardStageCosted w state.cslu percept.obs).val
  let qMf := (addAllocQCosted (Or2Config.forWire w) or2Pre.1 or2Pre.2.curFeats fwd.qBase).val
  have hOr3Pre := or3PrePlan_preserves_wf w state.or3 or2Pre.1.chan or2Pre.1.prev.prevToks
    or2Pre.2 rew.hasPrev rew.prevAct rew.rewNorm qMf hWf.or3Wf
  let pre := (or3PrePlanCosted (Or3Config.forWire w) state.or3 or2Pre.1.chan
    or2Pre.1.prev.prevToks or2Pre.2 rew.hasPrev rew.prevAct rew.rewNorm qMf).val
  let sel := (csluOr2Or3SelectStageCosted w state.cslu pre.qVals qMf percept.available).val
  have hFwdWf :
      (fwd.obs.size = Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite fwd.obs) ∧
      (fwd.fwdHNext.size = Acorn.Cslu.csluMemUnits ∧ ArrayAll Binary32.Finite fwd.fwdHNext) ∧
      (fwd.feats.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite fwd.feats ∧
       fwd.pPre.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite fwd.pPre ∧
       fwd.qPre.size = Acorn.Cslu.csluBankSize ∧ ArrayAll Binary32.Finite fwd.qPre) ∧
      (fwd.qBase.size = w.iface.maxActions.word.toNat ∧ Or2ArrayAll Binary32.Finite fwd.qBase) := by
    dsimp only [fwd]
    unfold csluForwardStageCosted
    simp only [csluCostedBind_val, CostedWith.mapSite_val, CostedWith.op_val]
    let obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cslu.cfg)
      state.cslu.cfg.baseCfg percept.obs).val
    let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps state.cslu.cfg
      state.cslu.mem obs).val
    let fwdB := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps state.cslu obs
      fwdRec.2.2).val
    have hObs : obs.size = Acorn.Cslu.csluObsDim ∧ ArrayAll Binary32.Finite obs := by
      dsimp only [obs]; rw [hCfg]; exact csluEncodeObs_wf w percept.obs
    have hRec := csluRecForward_wf state.cslu.cfg state.cslu.mem obs (by rw [hCfg]; rfl)
    have hBank := csluForwardBank_wf state.cslu obs fwdRec.2.2 (by rw [hCfg]; rfl)
    have hQ := csluEvalQValues_wf state.cslu obs fwdB.1 fwdRec.2.2
    exact ⟨hObs, ⟨hRec.2.2.2.2.1, hRec.2.2.2.2.2⟩, hBank, hQ⟩
  have hQMfFin : Or2ArrayAll Binary32.Finite qMf :=
    (addAllocQ_size_and_finite w or2Pre.1 or2Pre.2.curFeats fwd.qBase
      hFwdWf.2.2.2.1 hFwdWf.2.2.2.2).2
  have hSelWf : sel.rng1 ≠ .zero ∧ sel.qMfAct.Finite := by
    dsimp only [sel]
    unfold csluOr2Or3SelectStageCosted
    simp only [csluCostedBind_val, CostedWith.mapSite_val, CostedWith.op_val]
    exact ⟨csluSelectActionRaw_rng_nonzero _ _ _ _ state.cslu.actRng hWf.csluWf.rngNonzero,
      getB32_prop hQMfFin (by decide) _⟩
  have hWf1 : Acorn.Cslu.WellFormedState w { state.cslu with actRng := sel.rng1 } :=
    { hWf.csluWf with rngNonzero := hSelWf.1 }
  have hCslu2Wf :
      Acorn.Cslu.WellFormedState w
        (csluOr2Or3LearnStageCosted w state.cslu or2Pre.1 or2Pre.2 rew sel).val.1 := by
    unfold csluOr2Or3LearnStageCosted
    cases hPrev : state.cslu.prev with
    | none =>
      simp only [csluCostedBind_val, CostedWith.mapSite_val, CostedWith.op_val]
      exact { hWf1 with prevWf := trivial }
    | some pr =>
      simp only [csluCostedBind_val, CostedWith.mapSite_val, CostedWith.op_val]
      unfold Acorn.Cslu.learnFromPrevCsluCosted
      simp only [csluCostedBind_val, CostedWith.op_val]
      have hSig : NonnegFinite rew.sigmaR' := by
        dsimp only [rew]
        unfold csluOr2Or3ComputeRewCtx
        rw [hPrev, hCfg]
        exact csluApplyRewNorm_nonnegFinite w state.cslu.sigmaR _ hWf.csluWf.sigmaRNonneg
      have hRo := fun td => csluUpdateReadout_wf w state.cslu.head state.cslu.memHead pr td
        hWf.csluWf.headWf hWf.csluWf.memHeadWf
      have hBk := fun td => csluUpdateBankBackprop_wf w state.cslu.sparse state.cslu.cross
        state.cslu.head.wNl pr td hWf.csluWf.sparseWf hWf.csluWf.crossWf
      have hRc := fun jPrev td => csluRecLearn_wf w state.cslu.mem jPrev td hWf.csluWf.recWf
      have hPr := fun td => csluProposerUpdateLearn_wf w state.cslu.prop pr.base.action.val td
        pr.base.obs hWf.csluWf.propWf
      rw [hCfg]
      exact { hWf1 with
        cfgEq := rfl
        sigmaRNonneg := hSig
        sparseWf := (hBk _).1
        crossWf := (hBk _).2
        headWf := (hRo _).1
        memHeadWf := (hRo _).2
        recWf := hRc _ _
        propWf := hPr _
        prevWf := hPrev ▸ hWf.csluWf.prevWf }
  have hCslu3Wf :
      Acorn.Cslu.WellFormedState w
        { (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultProposerOps
            w (csluOr2Or3LearnStageCosted w state.cslu or2Pre.1 or2Pre.2 rew sel).val.1
            fwd.obs fwd.fwdG fwd.fwdV fwd.fwdHNext fwd.feats fwd.pPre fwd.qPre
            sel.action sel.qMfAct).val.2 with cfg := state.cslu.cfg } := by
    have hPost := csluStepCorePostLearn_wf w
      (csluOr2Or3LearnStageCosted w state.cslu or2Pre.1 or2Pre.2 rew sel).val.1
      fwd.obs fwd.fwdG fwd.fwdV fwd.fwdHNext fwd.feats fwd.pPre fwd.qPre
      sel.action sel.qMfAct hCslu2Wf hFwdWf.1 hFwdWf.2.1 hFwdWf.2.2.1 hSelWf.2
    exact { hPost with cfgEq := hCfg }
  have hCachePre : Or2StepCacheWellFormed w or2Pre.1.base.stepIdx or2Pre.2 := by
    rw [hOr2Pre.2.2.1]; exact hOr2Pre.2.1
  have hOr2Post :
      let lrn := (csluOr2Or3LearnStageCosted w state.cslu or2Pre.1 or2Pre.2 rew sel).val
      Or2WellFormed w lrn.2 ∧ lrn.2.base.stepIdx = satIncU64 state.or2.base.stepIdx := by
    unfold csluOr2Or3LearnStageCosted
    cases hPrev : state.cslu.prev with
    | none =>
      simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
      have hPost := or2PostLearn_preserves_wf w or2Pre.1 or2Pre.2 false 0 .zero .zero
        hOr2Pre.1 hCachePre
      have hStepEq : (or2PostLearnCosted (Or2Config.forWire w) or2Pre.1 or2Pre.2 false 0 .zero .zero).val.base.stepIdx =
          satIncU64 state.or2.base.stepIdx := by
        unfold or2PostLearnCosted
        simp only [CostedWith.ite_val, Bool.not_false, ↓reduceIte, CostedWith.op_val]
        exact congrArg (fun b => satIncU64 b.stepIdx) hOr2Pre.2.2.1
      exact ⟨hPost, hStepEq⟩
    | some pr =>
      simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
      let td := (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (rew.rewNorm.add ((state.cslu.cfg.baseCfg.gamma.mul sel.qMfAct).sub pr.base.qVal))).project
          Acorn.Cslu.defaultTdClip
      have hPost := or2PostLearn_preserves_wf w or2Pre.1 or2Pre.2 true pr.base.action.val
        rew.rewNorm td hOr2Pre.1 hCachePre
      have hStepEq : (or2PostLearnCosted (Or2Config.forWire w) or2Pre.1 or2Pre.2 true
          pr.base.action.val rew.rewNorm td).val.base.stepIdx =
          satIncU64 state.or2.base.stepIdx := by
        unfold or2PostLearnCosted
        simp only [CostedWith.ite_val, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          or2CostedBind_val, CostedWith.op_val]
        have hB := updateBaseline_preserves_wf w or2Pre.1.base or2Pre.1.prev.prevScal
          pr.base.action.val rew.rewNorm hOr2Pre.1.baseWf
        rw [hB.2.1]
        exact congrArg (fun b => satIncU64 b.stepIdx) hOr2Pre.2.2.1
      exact ⟨hPost, hStepEq⟩
  have hIdlePost : (satIncU64 pre.state.fifo.stepIdx).toNat ≤ or3MinEvalSeen → pre.planActive = false := by
    intro hLe
    rw [hOr3Pre.2.2.2.2.1] at hLe
    have hLt : state.or3.fifo.stepIdx.toNat < or3MinEvalSeen := by
      have hMax : or2U64Max.toNat = 2 ^ 64 - 1 := by decide
      have hM16 : or3MinEvalSeen = 16 := rfl
      by_cases hM : state.or3.fifo.stepIdx == or2U64Max
      · have hEq : satIncU64 state.or3.fifo.stepIdx = or2U64Max := by
          unfold satIncU64; simp only [hM, ↓reduceIte]; exact beq_iff_eq.mp hM
        rw [hEq, hMax] at hLe; omega
      · have hInc : (satIncU64 state.or3.fifo.stepIdx).toNat = state.or3.fifo.stepIdx.toNat + 1 := by
          unfold satIncU64
          simp only [hM, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_add, UInt64.toNat_one]
          have hNe : state.or3.fifo.stepIdx.toNat ≠ 2 ^ 64 - 1 := fun heq =>
            hM (beq_iff_eq.mpr (UInt64.toNat_inj.mp (by omega)))
          have := state.or3.fifo.stepIdx.toNat_lt
          omega
        omega
    exact (hOr3Pre.2.2.2.2.2.2 hLt).2.2.1
  have hOr3Post := or3PostStep_preserves_wf w pre.state pre.qVals percept.available or2Pre.2.curScal
    pre.planActive pre.curNode sel.action.val
    (by rw [hOr3Pre.2.2.2.2.1]; exact hOr3Pre.1)
    (by rw [hOr3Pre.2.2.2.2.1]; exact hOr3Pre.2.1)
    hOr3Pre.2.2.1 hOr3Pre.2.2.2.1
    hOr2Pre.2.1.curScalSize hOr2Pre.2.1.curScalFinite hIdlePost
  refine ⟨⟨hCslu3Wf, hOr2Post.1, hOr3Post.1⟩, hOr2Post.2, ?_⟩
  rw [hOr3Post.2, hOr3Pre.2.2.2.2.1]

end Acorn.Or3
