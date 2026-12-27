module

public import AcornPrimitives.CsluOr2Or3Step
public import AcornVerif.Or2WellFormed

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
                if or3S1Min64.less ts.sumUn && or3S1Min64.less ts.unPa then
                  let qTiltPa := or2Div64 ts.unPa ts.sumUn
                  if PortableTrig.zero64.less qTiltPa then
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
        by_cases hCond :
            (or3S1Min64.less
                (computeTiltSumsCosted actCount (slot * actCount) pa (or2Widen (or2Admit32 or3EvtEps))
                    (CostedWith.ite (getU32 ev.evtGen (slot * actCount) != cGen)
                      (fun _ => resetSlotEvtCosted actCount (slot * actCount) cGen ev.evtO ev.evtE ev.evtGen)
                      (fun _ => CostedWith.op .discoverUpdate ev)).val.evtO
                    (CostedWith.ite (getU32 ev.evtGen (slot * actCount) != cGen)
                      (fun _ => resetSlotEvtCosted actCount (slot * actCount) cGen ev.evtO ev.evtE ev.evtGen)
                      (fun _ => CostedWith.op .discoverUpdate ev)).val.evtE
                    prevPi).val.sumUn &&
              or3S1Min64.less
                (computeTiltSumsCosted actCount (slot * actCount) pa (or2Widen (or2Admit32 or3EvtEps))
                    (CostedWith.ite (getU32 ev.evtGen (slot * actCount) != cGen)
                      (fun _ => resetSlotEvtCosted actCount (slot * actCount) cGen ev.evtO ev.evtE ev.evtGen)
                      (fun _ => CostedWith.op .discoverUpdate ev)).val.evtO
                    (CostedWith.ite (getU32 ev.evtGen (slot * actCount) != cGen)
                      (fun _ => resetSlotEvtCosted actCount (slot * actCount) cGen ev.evtO ev.evtE ev.evtGen)
                      (fun _ => CostedWith.op .discoverUpdate ev)).val.evtE
                    prevPi).val.unPa) = true
        · rw [ite_eq_left hCond]
          dsimp only
          split
          · rw [CostedWith.op_val]
            exact ⟨satIncU64_bound hStep hEvB, or2Admit64_finite _⟩
          · rw [CostedWith.op_val]; exact ⟨hEvBMono, hLFin⟩
        · rw [ite_eq_right hCond, CostedWith.op_val]; exact ⟨hEvBMono, hLFin⟩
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
            rw [or3CostedBind_val, or3CostedBind_val, CostedWith.op_val]
            let slot := (getTok curToks k).slot.toNat
            let cGen := (getChan or2Chans slot).gen
            have hC1Ev1 :
                let r1 := (CostedWith.ite ((getCtrlChan d0.ctrl slot).gen != cGen)
                  (fun _ =>
                    CostedWith.bind
                      (resetSlotEvtCosted (Or3Config.forWire w).actCount
                        (slot * (Or3Config.forWire w).actCount) cGen
                        d0.evtO d0.evtE d0.evtGen)
                      fun evR =>
                        CostedWith.op .discoverUpdate ({ Or3CtrlChan.empty with gen := cGen }, evR))
                  (fun _ =>
                    CostedWith.op .discoverUpdate
                      (getCtrlChan d0.ctrl slot,
                       EvtArrays.mk d0.evtO d0.evtE d0.evtGen))).val
                Or3CtrlChan.WellFormed stepIdx r1.1 ∧
                r1.2.evtO.size = cMax * w.iface.maxActions.word.toNat ∧
                Or2ArrayAll Nonneg64 r1.2.evtO ∧
                r1.2.evtE.size = cMax * w.iface.maxActions.word.toNat ∧
                Or2ArrayAll Nonneg64 r1.2.evtE ∧
                r1.2.evtGen.size = cMax * w.iface.maxActions.word.toNat := by
              rw [CostedWith.ite_val]
              split
              · rw [or3CostedBind_val, CostedWith.op_val]
                have hR := resetSlotEvt_preserves (cMax * w.iface.maxActions.word.toNat)
                  w.iface.maxActions.word.toNat (slot * w.iface.maxActions.word.toNat) cGen
                  d0.evtO d0.evtE d0.evtGen
                  hDWf.evtOSize hDWf.evtONonneg hDWf.evtESize hDWf.evtENonneg hDWf.evtGenSize
                have hEmptyGen : Or3CtrlChan.WellFormed stepIdx { Or3CtrlChan.empty with gen := cGen } :=
                  ⟨hGenNe, (ctrlChan_empty_wf stepIdx).2.1, (ctrlChan_empty_wf stepIdx).2.2.1,
                    (ctrlChan_empty_wf stepIdx).2.2.2.1, (ctrlChan_empty_wf stepIdx).2.2.2.2.1,
                    (ctrlChan_empty_wf stepIdx).2.2.2.2.2.1, (ctrlChan_empty_wf stepIdx).2.2.2.2.2.2.1,
                    (ctrlChan_empty_wf stepIdx).2.2.2.2.2.2.2.1,
                    (ctrlChan_empty_wf stepIdx).2.2.2.2.2.2.2.2.1,
                    (ctrlChan_empty_wf stepIdx).2.2.2.2.2.2.2.2.2.1,
                    (ctrlChan_empty_wf stepIdx).2.2.2.2.2.2.2.2.2.2.1,
                    (ctrlChan_empty_wf stepIdx).2.2.2.2.2.2.2.2.2.2.2.1,
                    (ctrlChan_empty_wf stepIdx).2.2.2.2.2.2.2.2.2.2.2.2.1,
                    (ctrlChan_empty_wf stepIdx).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    (ctrlChan_empty_wf stepIdx).2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
                exact ⟨hEmptyGen, hR.1, hR.2.1, hR.2.2.1, hR.2.2.2.1, hR.2.2.2.2⟩
              · rw [CostedWith.op_val]
                exact ⟨hC0Wf, hDWf.evtOSize, hDWf.evtONonneg, hDWf.evtESize, hDWf.evtENonneg,
                  hDWf.evtGenSize⟩
            let r1 := (CostedWith.ite ((getCtrlChan d0.ctrl slot).gen != cGen)
              (fun _ =>
                CostedWith.bind
                  (resetSlotEvtCosted (Or3Config.forWire w).actCount
                    (slot * (Or3Config.forWire w).actCount) cGen
                    d0.evtO d0.evtE d0.evtGen)
                  fun evR =>
                    CostedWith.op .discoverUpdate ({ Or3CtrlChan.empty with gen := cGen }, evR))
              (fun _ =>
                CostedWith.op .discoverUpdate
                  (getCtrlChan d0.ctrl slot,
                   EvtArrays.mk d0.evtO d0.evtE d0.evtGen))).val
            have hEvOut :
                let evOut := (CostedWith.ite ((getTok curToks k).val != getU64 pVal0 slot)
                  (fun _ =>
                    updateSlotEvtCosted (Or3Config.forWire w).actCount slot pa cGen
                      (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU)))
                      r1.1.evalEvt r1.1.evtL r1.2 d0.prevPolicyPi)
                  (fun _ =>
                    CostedWith.op .discoverUpdate
                      { evtO := r1.2.evtO, evtE := r1.2.evtE, evtGen := r1.2.evtGen,
                        evalEvt := r1.1.evalEvt, evtL := r1.1.evtL })).val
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
                  w.iface.maxActions.word.toNat slot pa cGen _ stepIdx r1.1.evalEvt r1.1.evtL
                  r1.2 d0.prevPolicyPi hStep hC1Ev1.1.2.2.2.2.2.1 hC1Ev1.1.2.2.2.2.2.2.1
                  hC1Ev1.2.1 hC1Ev1.2.2.1 hC1Ev1.2.2.2.1 hC1Ev1.2.2.2.2.1 hC1Ev1.2.2.2.2.2
              · rw [CostedWith.op_val]
                have hEvM : r1.1.evalEvt.toNat ≤ stepNext.toNat - 1 ∨ stepNext = or2U64Max :=
                  (ctrlChan_wf_mono hStepLe hC1Ev1.1).2.2.2.2.2.1
                exact ⟨hC1Ev1.2.1, hC1Ev1.2.2.1, hC1Ev1.2.2.2.1, hC1Ev1.2.2.2.2.1,
                  hC1Ev1.2.2.2.2.2, hEvM, hC1Ev1.1.2.2.2.2.2.2.1⟩
            have hR2 := updateSlotRule2_preserves
              ⟨slot, pa, cGen, getU64 pVal0 slot, (getTok curToks k).val,
                stepIdx, (getTok curToks k).val != getU64 pVal0 slot,
                or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU),
                or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))⟩
              stepIdx r1.1
              ⟨d0.trTag, d0.trGen, d0.trPred, d0.trLru,
                d0.naTag, d0.naGen, d0.naPred, d0.naLru⟩
              hStep hC1Ev1.1.2.2.2.2.2.2.2.1
              hDWf.trTagSize hDWf.trGenSize hDWf.trPredSize hDWf.trLruSize
              hDWf.naTagSize hDWf.naGenSize hDWf.naPredSize hDWf.naLruSize
            have ⟨hC1Gen, hC1StayB, _, _, hC1Per, _, _, hC1E1B, _, _, _, _, _, hC1Fast, hC1In⟩ := hC1Ev1.1
            have hC2Wf : Or3CtrlChan.WellFormed stepNext
                { r1.1 with
                  staySeen := satIncU64 r1.1.staySeen
                  stayM := or2AdmitNonneg64 (or2Add64
                    (or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))) r1.1.stayM)
                    (or2Mul64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))
                      (if (getTok curToks k).val != getU64 pVal0 slot
                       then PortableTrig.zero64 else PortableTrig.one64)))
                  stayS1 := or2AdmitNonneg64 (or2Add64
                    (or2Mul64 (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))) r1.1.stayS1)
                    (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU)))
                  evalEvt := (CostedWith.ite ((getTok curToks k).val != getU64 pVal0 slot)
                    (fun _ => updateSlotEvtCosted (Or3Config.forWire w).actCount slot pa cGen
                      (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU)))
                      r1.1.evalEvt r1.1.evtL r1.2 d0.prevPolicyPi)
                    (fun _ => CostedWith.op .discoverUpdate
                      { evtO := r1.2.evtO, evtE := r1.2.evtE, evtGen := r1.2.evtGen,
                        evalEvt := r1.1.evalEvt, evtL := r1.1.evtL })).val.evalEvt
                  evtL := (CostedWith.ite ((getTok curToks k).val != getU64 pVal0 slot)
                    (fun _ => updateSlotEvtCosted (Or3Config.forWire w).actCount slot pa cGen
                      (or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU)))
                      r1.1.evalEvt r1.1.evtL r1.2 d0.prevPolicyPi)
                    (fun _ => CostedWith.op .discoverUpdate
                      { evtO := r1.2.evtO, evtE := r1.2.evtE, evtGen := r1.2.evtGen,
                        evalEvt := r1.1.evalEvt, evtL := r1.1.evtL })).val.evtL
                  eval1 := (updateSlotRule2 ⟨slot, pa, cGen, getU64 pVal0 slot, (getTok curToks k).val,
                    stepIdx, (getTok curToks k).val != getU64 pVal0 slot,
                    or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU),
                    or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))⟩ r1.1
                    ⟨d0.trTag, d0.trGen, d0.trPred, d0.trLru,
                      d0.naTag, d0.naGen, d0.naPred, d0.naLru⟩).eval1
                  m1 := (updateSlotRule2 ⟨slot, pa, cGen, getU64 pVal0 slot, (getTok curToks k).val,
                    stepIdx, (getTok curToks k).val != getU64 pVal0 slot,
                    or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU),
                    or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))⟩ r1.1
                    ⟨d0.trTag, d0.trGen, d0.trPred, d0.trLru,
                      d0.naTag, d0.naGen, d0.naPred, d0.naLru⟩).zs.m
                  s21 := (updateSlotRule2 ⟨slot, pa, cGen, getU64 pVal0 slot, (getTok curToks k).val,
                    stepIdx, (getTok curToks k).val != getU64 pVal0 slot,
                    or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU),
                    or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))⟩ r1.1
                    ⟨d0.trTag, d0.trGen, d0.trPred, d0.trLru,
                      d0.naTag, d0.naGen, d0.naPred, d0.naLru⟩).zs.s2
                  s11 := (updateSlotRule2 ⟨slot, pa, cGen, getU64 pVal0 slot, (getTok curToks k).val,
                    stepIdx, (getTok curToks k).val != getU64 pVal0 slot,
                    or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU),
                    or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))⟩ r1.1
                    ⟨d0.trTag, d0.trGen, d0.trPred, d0.trLru,
                      d0.naTag, d0.naGen, d0.naPred, d0.naLru⟩).zs.s1
                  w21 := (updateSlotRule2 ⟨slot, pa, cGen, getU64 pVal0 slot, (getTok curToks k).val,
                    stepIdx, (getTok curToks k).val != getU64 pVal0 slot,
                    or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU),
                    or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))⟩ r1.1
                    ⟨d0.trTag, d0.trGen, d0.trPred, d0.trLru,
                      d0.naTag, d0.naGen, d0.naPred, d0.naLru⟩).zs.w2
                  z1 := (updateSlotRule2 ⟨slot, pa, cGen, getU64 pVal0 slot, (getTok curToks k).val,
                    stepIdx, (getTok curToks k).val != getU64 pVal0 slot,
                    or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU),
                    or2Sub64 PortableTrig.one64 (or2Widen (or2AdmitNonneg32 (Or3Config.forWire w).lambdaU))⟩ r1.1
                    ⟨d0.trTag, d0.trGen, d0.trPred, d0.trLru,
                      d0.naTag, d0.naGen, d0.naPred, d0.naLru⟩).zs.z } := by
              refine ⟨hC1Gen, satIncU64_bound hStep hC1StayB,
                or2AdmitNonneg64_nonneg _, or2AdmitNonneg64_nonneg _,
                (fun hp => Nat.le_trans (hC1Per hp) (satIncU64_le _)),
                hEvOut.2.2.2.2.2.1, hEvOut.2.2.2.2.2.2,
                hR2.2.2.2.2.2.2.2.2.1, hR2.2.2.2.2.2.2.2.2.2.1,
                hR2.2.2.2.2.2.2.2.2.2.2.1, hR2.2.2.2.2.2.2.2.2.2.2.2.1,
                hR2.2.2.2.2.2.2.2.2.2.2.2.2.1, hR2.2.2.2.2.2.2.2.2.2.2.2.2.2,
                (fun hf => by
                  have hGe := hC1Fast hf
                  unfold updateSlotRule2
                  dsimp only
                  split
                  · exact Nat.le_trans hGe (satIncU64_le _)
                  · exact hGe),
                hC1In⟩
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
      let stayHi64 := or2Widen or3ItoKappa
      let stayLo64 := or2Widen or3Epsilon
      have hNBLe : nBound ≤ cMax := Nat.min_le_left _ _
      let rebF : CtrlRebuildAcc → Nat → CostedWith Or3Site CtrlRebuildAcc := fun acc s =>
        let { ctrl := curCtrl, ctrlChans := curList, newHash := curHash } := acc
        let oc := getChan or2Chans s
        let c := getCtrlChan curCtrl s
        let nextAcc :=
          if !oc.valid then
            { ctrl := setCtrlChan curCtrl s { c with inState := false }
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

theorem csluOr2Or3Init_wellFormed (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    CsluOr2Or3WellFormed w (csluOr2Or3Init w seed) := by
  unfold csluOr2Or3Init csluOr2Or3InitCosted
  simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  refine ⟨?_, or2Init_wellFormed w seed, or3Init_wellFormed w⟩
  change (Acorn.Cslu.csluWireFactory.init w seed).cfg = Acorn.Cslu.Config.forWire w
  exact Acorn.Cslu.csluWireFactory_init_cfg w seed

theorem csluOr2Or3Step_preserves_wf (w : Acorn.Wire.WireInterface)
    (state : CsluOr2Or3State w) (percept : Acorn.Poly.PolyPercept w.iface)
    (hWf : CsluOr2Or3WellFormed w state) :
    CsluOr2Or3WellFormed w (csluOr2Or3Step w state percept).2 ∧
    (csluOr2Or3Step w state percept).2.or2.base.stepIdx = satIncU64 state.or2.base.stepIdx ∧
    (csluOr2Or3Step w state percept).2.or3.fifo.stepIdx = satIncU64 state.or3.fifo.stepIdx := by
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
  have hOr2Post :
      let lrn := (csluOr2Or3LearnStageCosted w state.cslu or2Pre.1 or2Pre.2 rew sel).val
      Or2WellFormed w lrn.2 ∧ lrn.2.base.stepIdx = satIncU64 state.or2.base.stepIdx := by
    unfold csluOr2Or3LearnStageCosted
    cases hPrev : state.cslu.prev with
    | none =>
      simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
      have hPost := or2PostLearn_preserves_wf w or2Pre.1 or2Pre.2 false 0 .zero .zero
        hOr2Pre.1 hOr2Pre.2.1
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
        rew.rewNorm td hOr2Pre.1 hOr2Pre.2.1
      have hStepEq : (or2PostLearnCosted (Or2Config.forWire w) or2Pre.1 or2Pre.2 true
          pr.base.action.val rew.rewNorm td).val.base.stepIdx =
          satIncU64 state.or2.base.stepIdx := by
        unfold or2PostLearnCosted
        simp only [CostedWith.ite_val, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          or2CostedBind_val]
        split
        · rw [CostedWith.op_val]
          exact congrArg (fun b => satIncU64 b.stepIdx) hOr2Pre.2.2.1
        · simp only [CostedWith.op_val]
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
  refine ⟨⟨hWf.csluCfg, hOr2Post.1, hOr3Post.1⟩, hOr2Post.2, ?_⟩
  rw [hOr3Post.2, hOr3Pre.2.2.2.2.1]

end Acorn.Or3
