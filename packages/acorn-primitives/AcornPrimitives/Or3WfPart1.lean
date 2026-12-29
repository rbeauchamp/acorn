module

public import AcornPrimitives.Or3Codec
public import AcornPrimitives.Or2WfPart1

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

theorem updateAutEma_le_one (val cnt : UInt16) (obs : Bool) (shift : Nat) :
    (updateAutEma val cnt obs shift).1.toNat ≤ autEmaOne.toNat := by
  have hMin : ∀ n : Nat, (min n autEmaOne.toNat).toUInt16.toNat ≤ autEmaOne.toNat := by
    intro n
    rw [Nat.toUInt16, UInt16.toNat_ofNat']
    have hLe : min n autEmaOne.toNat ≤ autEmaOne.toNat := Nat.min_le_right n autEmaOne.toNat
    have hOne : autEmaOne.toNat = 32768 := rfl
    change min n autEmaOne.toNat % 65536 ≤ autEmaOne.toNat
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hLe
  unfold updateAutEma
  exact hMin _

theorem discover_wf_setOverflow {w : Acorn.Wire.WireInterface} {stepIdx : UInt64}
    {d : Or3DiscoverState} (b : Bool) (h : Or3DiscoverWellFormed w stepIdx d) :
    Or3DiscoverWellFormed w stepIdx { d with everOverflowed := b } :=
  { h with }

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
  autChgSize := h.autChgSize
  autChgLe := h.autChgLe
  autPTriesSize := h.autPTriesSize
  autQRevSize := h.autQRevSize
  autQRevLe := h.autQRevLe
  autRTriesSize := h.autRTriesSize
  autAdmSize := h.autAdmSize
  autAdmValid := h.autAdmValid
  autGenSize := h.autGenSize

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
      activeHashIdle := fun _ => rfl
      autChgSize := Array.size_replicate
      autChgLe := or2ArrayAll_replicate _ (by decide)
      autPTriesSize := Array.size_replicate
      autQRevSize := Array.size_replicate
      autQRevLe := or2ArrayAll_replicate _ (by decide)
      autRTriesSize := Array.size_replicate
      autAdmSize := Array.size_replicate
      autAdmValid := or2ArrayAll_replicate _ (by decide)
      autGenSize := Array.size_replicate }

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

theorem resetAutSlot_preserves (nEvt actCount slot : Nat) (cGen : UInt32) (aut : AutArrays)
    (hChgS : aut.autChg.size = nEvt)
    (hChgL : Or2ArrayAll (fun v : UInt16 => v.toNat ≤ autEmaOne.toNat) aut.autChg)
    (hPtS : aut.autPTries.size = nEvt)
    (hQrS : aut.autQRev.size = nEvt)
    (hQrL : Or2ArrayAll (fun v : UInt16 => v.toNat ≤ autEmaOne.toNat) aut.autQRev)
    (hRtS : aut.autRTries.size = nEvt)
    (hAdmS : aut.autAdm.size = nEvt)
    (hAdmV : Or2ArrayAll (fun v : UInt8 => v.toNat ≤ 1) aut.autAdm)
    (hGenS : aut.autGen.size = cMax) :
    let r := (resetAutSlotCosted actCount slot cGen aut).val
    r.autChg.size = nEvt ∧
    Or2ArrayAll (fun v : UInt16 => v.toNat ≤ autEmaOne.toNat) r.autChg ∧
    r.autPTries.size = nEvt ∧
    r.autQRev.size = nEvt ∧
    Or2ArrayAll (fun v : UInt16 => v.toNat ≤ autEmaOne.toNat) r.autQRev ∧
    r.autRTries.size = nEvt ∧
    r.autAdm.size = nEvt ∧
    Or2ArrayAll (fun v : UInt8 => v.toNat ≤ 1) r.autAdm ∧
    r.autGen.size = cMax := by
  unfold resetAutSlotCosted
  exact or3FoldNatCosted_const_inv
    (fun acc : AutArrays =>
      acc.autChg.size = nEvt ∧
      Or2ArrayAll (fun v : UInt16 => v.toNat ≤ autEmaOne.toNat) acc.autChg ∧
      acc.autPTries.size = nEvt ∧
      acc.autQRev.size = nEvt ∧
      Or2ArrayAll (fun v : UInt16 => v.toNat ≤ autEmaOne.toNat) acc.autQRev ∧
      acc.autRTries.size = nEvt ∧
      acc.autAdm.size = nEvt ∧
      Or2ArrayAll (fun v : UInt8 => v.toNat ≤ 1) acc.autAdm ∧
      acc.autGen.size = cMax)
    actCount _ _
    ⟨hChgS, hChgL, hPtS, hQrS, hQrL, hRtS, hAdmS, hAdmV, (setU32_size _ _ _).trans hGenS⟩
    (fun _ acc _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => by
      rw [CostedWith.op_val]
      exact ⟨(setU16_size _ _ _).trans h1, or2ArrayAll_setU16 h2 _ (by decide),
        (setU16_size _ _ _).trans h3, (setU16_size _ _ _).trans h4,
        or2ArrayAll_setU16 h5 _ (by decide), (setU16_size _ _ _).trans h6,
        (setU8_size _ _ _).trans h7, or3ArrayAll_setU8 h8 _ (by decide), h9⟩)

theorem evalAutChan_preserves (nEvt actCount aBase nEffMax : Nat) (tauSqScaled64 : Binary64)
    (autChg autPTries autQRev autRTries : Array UInt16) (autAdm : Array UInt8)
    (hAdmS : autAdm.size = nEvt)
    (hAdmV : Or2ArrayAll (fun v : UInt8 => v.toNat ≤ 1) autAdm) :
    let r := (evalAutChanCosted actCount aBase nEffMax tauSqScaled64
      autChg autPTries autQRev autRTries autAdm).val
    r.1.size = nEvt ∧ Or2ArrayAll (fun v : UInt8 => v.toNat ≤ 1) r.1 := by
  unfold evalAutChanCosted
  exact or3FoldNatCosted_const_inv
    (fun acc : Array UInt8 × Bool =>
      acc.1.size = nEvt ∧ Or2ArrayAll (fun v : UInt8 => v.toNat ≤ 1) acc.1)
    actCount (autAdm, false) _ ⟨hAdmS, hAdmV⟩
    (fun _ acc _ ⟨hS, hV⟩ => by
      rw [CostedWith.op_val]
      refine ⟨(setU8_size _ _ _).trans hS, or3ArrayAll_setU8 hV _ ?_⟩
      split <;> decide)

theorem clearAutAdmSlot_preserves (nEvt actCount aBase : Nat) (autAdm : Array UInt8)
    (hAdmS : autAdm.size = nEvt)
    (hAdmV : Or2ArrayAll (fun v : UInt8 => v.toNat ≤ 1) autAdm) :
    let r := (clearAutAdmSlotCosted actCount aBase autAdm).val
    r.1.size = nEvt ∧ Or2ArrayAll (fun v : UInt8 => v.toNat ≤ 1) r.1 ∧ r.2 = false := by
  unfold clearAutAdmSlotCosted
  exact or3FoldNatCosted_const_inv
    (fun acc : Array UInt8 × Bool =>
      acc.1.size = nEvt ∧ Or2ArrayAll (fun v : UInt8 => v.toNat ≤ 1) acc.1 ∧ acc.2 = false)
    actCount (autAdm, false) _ ⟨hAdmS, hAdmV, rfl⟩
    (fun _ acc _ ⟨hS, hV, _⟩ => by
      rw [CostedWith.op_val]
      exact ⟨(setU8_size _ _ _).trans hS, or3ArrayAll_setU8 hV _ (by decide), rfl⟩)

structure AutArraysWf (nEvt : Nat) (aut : AutArrays) : Prop where
  autChgSize : aut.autChg.size = nEvt
  autChgLe : Or2ArrayAll (fun v : UInt16 => v.toNat ≤ autEmaOne.toNat) aut.autChg
  autPTriesSize : aut.autPTries.size = nEvt
  autQRevSize : aut.autQRev.size = nEvt
  autQRevLe : Or2ArrayAll (fun v : UInt16 => v.toNat ≤ autEmaOne.toNat) aut.autQRev
  autRTriesSize : aut.autRTries.size = nEvt
  autAdmSize : aut.autAdm.size = nEvt
  autAdmValid : Or2ArrayAll (fun v : UInt8 => v.toNat ≤ 1) aut.autAdm
  autGenSize : aut.autGen.size = cMax

theorem autArraysWf_of_disc (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (d : Or3DiscoverState) (hD : Or3DiscoverWellFormed w stepIdx d) :
    AutArraysWf (cMax * w.iface.maxActions.word.toNat)
      ⟨d.autChg, d.autPTries, d.autQRev, d.autRTries, d.autAdm, d.autGen⟩ :=
  ⟨hD.autChgSize, hD.autChgLe, hD.autPTriesSize, hD.autQRevSize, hD.autQRevLe,
   hD.autRTriesSize, hD.autAdmSize, hD.autAdmValid, hD.autGenSize⟩

theorem resetAutSlot_wf (nEvt actCount slot : Nat) (cGen : UInt32) (aut : AutArrays)
    (hA : AutArraysWf nEvt aut) :
    AutArraysWf nEvt (resetAutSlotCosted actCount slot cGen aut).val := by
  have h := resetAutSlot_preserves nEvt actCount slot cGen aut
    hA.autChgSize hA.autChgLe hA.autPTriesSize hA.autQRevSize hA.autQRevLe
    hA.autRTriesSize hA.autAdmSize hA.autAdmValid hA.autGenSize
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

private theorem updateAutChanArrays_wf (nEvt actCount slot pa : Nat)
    (changed trHit revDetChg : Bool) (aut : AutArrays)
    (hA : AutArraysWf nEvt aut) :
    AutArraysWf nEvt (updateAutChanArrays actCount slot pa changed trHit revDetChg aut) := by
  rcases aut with ⟨chg1, pt1, qr1, rt1, adm1, gen1⟩
  unfold updateAutChanArrays
  dsimp only
  split
  · exact {
      autChgSize := (setU16_size _ _ _).trans hA.autChgSize
      autChgLe := or2ArrayAll_setU16 hA.autChgLe _ (updateAutEma_le_one _ _ _ _)
      autPTriesSize := (setU16_size _ _ _).trans hA.autPTriesSize
      autQRevSize := (setU16_size _ _ _).trans hA.autQRevSize
      autQRevLe := or2ArrayAll_setU16 hA.autQRevLe _ (updateAutEma_le_one _ _ _ _)
      autRTriesSize := (setU16_size _ _ _).trans hA.autRTriesSize
      autAdmSize := hA.autAdmSize
      autAdmValid := hA.autAdmValid
      autGenSize := hA.autGenSize }
  · exact {
      autChgSize := (setU16_size _ _ _).trans hA.autChgSize
      autChgLe := or2ArrayAll_setU16 hA.autChgLe _ (updateAutEma_le_one _ _ _ _)
      autPTriesSize := (setU16_size _ _ _).trans hA.autPTriesSize
      autQRevSize := hA.autQRevSize
      autQRevLe := hA.autQRevLe
      autRTriesSize := hA.autRTriesSize
      autAdmSize := hA.autAdmSize
      autAdmValid := hA.autAdmValid
      autGenSize := hA.autGenSize }

private def StateChanStepInv (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (out : StateChanLoopAcc) : Prop :=
  Or3DiscoverWellFormed w (satIncU64 stepIdx) out.disc ∧
  out.scratch.prevPresent.size = cMax ∧
  (∀ i (hi : i < out.disc.ctrl.size),
    getBool out.scratch.prevPresent i = true →
    Or3CtrlChan.WellFormed stepIdx (out.disc.ctrl[i]'hi))

private theorem updateOneStateChan_else_wf (w : Acorn.Wire.WireInterface)
    (stepIdx : UInt64) (pa slot : Nat) (lu64 om64 : Binary64) (changed : Bool)
    (d0 : Or3DiscoverState) (pPres0 : Array Bool) (pVal0 : Array UInt64)
    (aut1 : AutArrays) (evOut : EvtUpdateOut) (r2 : Rule2Out)
    (hStep : stepIdx ≠ 0)
    (hDWf : Or3DiscoverWellFormed w (satIncU64 stepIdx) d0)
    (hPSz : pPres0.size = cMax)
    (hSlotLt : slot < cMax)
    (hSlotCtrl : slot < d0.ctrl.size)
    (hUntouched : ∀ i (hi : i < d0.ctrl.size),
      getBool pPres0 i = true →
      Or3CtrlChan.WellFormed stepIdx (d0.ctrl[i]'hi))
    (hC0Wf : Or3CtrlChan.WellFormed stepIdx (getCtrlChan d0.ctrl slot))
    (hAut1 : AutArraysWf (cMax * w.iface.maxActions.word.toNat) aut1)
    (hEvOut :
      evOut.evtO.size = cMax * w.iface.maxActions.word.toNat ∧
      Or2ArrayAll Nonneg64 evOut.evtO ∧
      evOut.evtE.size = cMax * w.iface.maxActions.word.toNat ∧
      Or2ArrayAll Nonneg64 evOut.evtE ∧
      evOut.evtGen.size = cMax * w.iface.maxActions.word.toNat ∧
      (evOut.evalEvt.toNat ≤ (satIncU64 stepIdx).toNat - 1 ∨ satIncU64 stepIdx = or2U64Max) ∧
      evOut.evtL.Finite)
    (hR2 :
      r2.trTag.size = trCells ∧ r2.trGen.size = trCells ∧
      r2.trPred.size = trCells ∧ r2.trLru.size = trCells ∧
      r2.naTag.size = naCells ∧ r2.naGen.size = naCells ∧
      r2.naPred.size = naCells ∧ r2.naLru.size = naCells ∧
      (r2.eval1.toNat ≤ (satIncU64 stepIdx).toNat - 1 ∨ satIncU64 stepIdx = or2U64Max) ∧
      r2.zs.m.Finite ∧ Nonneg64 r2.zs.s2 ∧ Nonneg64 r2.zs.s1 ∧ Nonneg64 r2.zs.w2 ∧ r2.zs.z.Finite)
    (hR2Fast : (getCtrlChan d0.ctrl slot).fastCtrl = true → or3MinEvalSeen ≤ r2.eval1.toNat) :
    let c0 := getCtrlChan d0.ctrl slot
    let stayed := if changed then PortableTrig.zero64 else PortableTrig.one64
    let aut2 := updateAutChanArrays (Or3Config.forWire w).actCount slot pa changed r2.trHit r2.revDetChg aut1
    let c2 : Or3CtrlChan :=
      { c0 with
        staySeen := satIncU64 c0.staySeen
        stayM := or2AdmitNonneg64 (or2Add64 (or2Mul64 om64 c0.stayM) (or2Mul64 lu64 stayed))
        stayS1 := or2AdmitNonneg64 (or2Add64 (or2Mul64 om64 c0.stayS1) lu64)
        evalEvt := evOut.evalEvt
        evtL := evOut.evtL
        eval1 := r2.eval1
        m1 := r2.zs.m
        s21 := r2.zs.s2
        s11 := r2.zs.s1
        w21 := r2.zs.w2
        z1 := r2.zs.z }
    StateChanStepInv w stepIdx
      { disc :=
          { ctrl := setCtrlChan d0.ctrl slot c2
            evtO := evOut.evtO
            evtE := evOut.evtE
            evtGen := evOut.evtGen
            prevPolicyPi := d0.prevPolicyPi
            trTag := r2.trTag, trGen := r2.trGen, trPred := r2.trPred, trLru := r2.trLru
            naTag := r2.naTag, naGen := r2.naGen, naPred := r2.naPred, naLru := r2.naLru
            ctrlChans := d0.ctrlChans
            activeSetHash := d0.activeSetHash
            everOverflowed := d0.everOverflowed
            autChg := aut2.autChg
            autPTries := aut2.autPTries
            autQRev := aut2.autQRev
            autRTries := aut2.autRTries
            autAdm := aut2.autAdm
            autGen := aut2.autGen }
        scratch := { prevPresent := setBool pPres0 slot false, prevTokVal := pVal0 } } := by
  dsimp only [StateChanStepInv]
  have ⟨hC0Gen, hC0StayB, _, _, hC0Per, _, _, _, _, _, _, _, _, _, hC0In⟩ := hC0Wf
  have hC2Wf : Or3CtrlChan.WellFormed (satIncU64 stepIdx)
      { getCtrlChan d0.ctrl slot with
        staySeen := satIncU64 (getCtrlChan d0.ctrl slot).staySeen
        stayM := or2AdmitNonneg64 (or2Add64 (or2Mul64 om64 (getCtrlChan d0.ctrl slot).stayM)
          (or2Mul64 lu64 (if changed then PortableTrig.zero64 else PortableTrig.one64)))
        stayS1 := or2AdmitNonneg64 (or2Add64 (or2Mul64 om64 (getCtrlChan d0.ctrl slot).stayS1) lu64)
        evalEvt := evOut.evalEvt
        evtL := evOut.evtL
        eval1 := r2.eval1
        m1 := r2.zs.m
        s21 := r2.zs.s2
        s11 := r2.zs.s1
        w21 := r2.zs.w2
        z1 := r2.zs.z } :=
    ⟨hC0Gen, satIncU64_bound hStep hC0StayB,
     or2AdmitNonneg64_nonneg _, or2AdmitNonneg64_nonneg _,
     (fun hp => Nat.le_trans (hC0Per hp) (satIncU64_le _)),
     hEvOut.2.2.2.2.2.1, hEvOut.2.2.2.2.2.2,
     hR2.2.2.2.2.2.2.2.2.1, hR2.2.2.2.2.2.2.2.2.2.1,
     hR2.2.2.2.2.2.2.2.2.2.2.1, hR2.2.2.2.2.2.2.2.2.2.2.2.1,
     hR2.2.2.2.2.2.2.2.2.2.2.2.2.1, hR2.2.2.2.2.2.2.2.2.2.2.2.2.2,
     hR2Fast, hC0In⟩
  have hAut2 := updateAutChanArrays_wf (cMax * w.iface.maxActions.word.toNat)
    (Or3Config.forWire w).actCount slot pa changed r2.trHit r2.revDetChg aut1 hAut1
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
    activeHashIdle := hDWf.activeHashIdle
    autChgSize := hAut2.autChgSize
    autChgLe := hAut2.autChgLe
    autPTriesSize := hAut2.autPTriesSize
    autQRevSize := hAut2.autQRevSize
    autQRevLe := hAut2.autQRevLe
    autRTriesSize := hAut2.autRTriesSize
    autAdmSize := hAut2.autAdmSize
    autAdmValid := hAut2.autAdmValid
    autGenSize := hAut2.autGenSize },
    (setBool_size _ _ _).trans hPSz, ?_⟩
  intro i hi hPi
  have hNeSlot : i ≠ slot := by
    intro hEq
    rw [hEq, getBool_setBool_self pPres0 slot false (by rw [hPSz]; exact hSlotLt)] at hPi
    cases hPi
  rw [getBool_setBool_ne pPres0 slot i false hNeSlot] at hPi
  have hOrigSz : i < d0.ctrl.size := by
    rw [setCtrlChan_size] at hi; exact hi
  unfold setCtrlChan
  simp only [hSlotCtrl, ↓reduceDIte]
  rw [Array.getElem_set_ne hSlotCtrl hOrigSz (Ne.symm hNeSlot)]
  exact hUntouched i hOrigSz hPi

private theorem updateOneStateChan_preserves_wf_inv (w : Acorn.Wire.WireInterface)
    (or2Chans : Array Or2ChanInfo) (stepIdx : UInt64) (pa : Nat)
    (lu64 om64 : Binary64) (acc : StateChanLoopAcc) (ct : Or2PrevTok)
    (hStep : stepIdx ≠ 0)
    (hDWf : Or3DiscoverWellFormed w (satIncU64 stepIdx) acc.disc)
    (hPSz : acc.scratch.prevPresent.size = cMax)
    (hUntouched : ∀ i (hi : i < acc.disc.ctrl.size),
      getBool acc.scratch.prevPresent i = true →
      Or3CtrlChan.WellFormed stepIdx (acc.disc.ctrl[i]'hi)) :
    StateChanStepInv w stepIdx
      (updateOneStateChanCosted (Or3Config.forWire w) or2Chans stepIdx pa lu64 om64 acc ct).val := by
  let stepNext := satIncU64 stepIdx
  have hStepLe : stepIdx.toNat ≤ stepNext.toNat := satIncU64_le stepIdx
  rcases acc with ⟨d0, ⟨pPres0, pVal0⟩⟩
  unfold updateOneStateChanCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact ⟨hDWf, hPSz, hUntouched⟩
  · rename_i hNoSkip
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq,
      not_or, Nat.not_le] at hNoSkip
    obtain ⟨⟨⟨⟨hSlotLt, _⟩, hPresNotFalse⟩, _⟩, hGenNe⟩ := hNoSkip
    have hPresTrue : getBool pPres0 ct.slot.toNat = true := by
      cases hB : getBool pPres0 ct.slot.toNat
      · exact absurd hB hPresNotFalse
      · rfl
    have hSlotCtrl : ct.slot.toNat < d0.ctrl.size := by
      rw [hDWf.ctrlSize]; exact hSlotLt
    have hC0Wf : Or3CtrlChan.WellFormed stepIdx (getCtrlChan d0.ctrl ct.slot.toNat) := by
      unfold getCtrlChan
      simp only [hSlotCtrl, ↓reduceDIte]
      exact hUntouched _ hSlotCtrl hPresTrue
    let slot := ct.slot.toNat
    let cGen := (getChan or2Chans slot).gen
    let nEvt := cMax * w.iface.maxActions.word.toNat
    have hAut0Wf : AutArraysWf nEvt
        ⟨d0.autChg, d0.autPTries, d0.autQRev, d0.autRTries, d0.autAdm, d0.autGen⟩ :=
      autArraysWf_of_disc w stepNext d0 hDWf
    rw [CostedWith.ite_val]
    split
    · rw [or3CostedBind_val, or3CostedBind_val, CostedWith.op_val]
      have hR := resetSlotEvt_preserves nEvt w.iface.maxActions.word.toNat
        (slot * w.iface.maxActions.word.toNat) cGen d0.evtO d0.evtE d0.evtGen
        hDWf.evtOSize hDWf.evtONonneg hDWf.evtESize hDWf.evtENonneg hDWf.evtGenSize
      have hAutR := resetAutSlot_wf nEvt w.iface.maxActions.word.toNat slot cGen
        ⟨d0.autChg, d0.autPTries, d0.autQRev, d0.autRTries, d0.autAdm, d0.autGen⟩ hAut0Wf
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
        activeHashIdle := hDWf.activeHashIdle
        autChgSize := hAutR.autChgSize
        autChgLe := hAutR.autChgLe
        autPTriesSize := hAutR.autPTriesSize
        autQRevSize := hAutR.autQRevSize
        autQRevLe := hAutR.autQRevLe
        autRTriesSize := hAutR.autRTriesSize
        autAdmSize := hAutR.autAdmSize
        autAdmValid := hAutR.autAdmValid
        autGenSize := hAutR.autGenSize },
        (setBool_size _ _ _).trans hPSz, ?_⟩
      intro i hi hPi
      have hNeSlot : i ≠ slot := by
        intro hEq
        rw [hEq, getBool_setBool_self pPres0 slot false (by rw [hPSz]; exact hSlotLt)] at hPi
        cases hPi
      rw [getBool_setBool_ne pPres0 slot i false hNeSlot] at hPi
      have hOrigSz : i < d0.ctrl.size := by
        rw [setCtrlChan_size] at hi; exact hi
      unfold setCtrlChan
      simp only [hSlotCtrl, ↓reduceDIte]
      rw [Array.getElem_set_ne hSlotCtrl hOrigSz (Ne.symm hNeSlot)]
      exact hUntouched i hOrigSz hPi
    · rw [or3CostedBind_val, or3CostedBind_val, CostedWith.op_val]
      let c0 := getCtrlChan d0.ctrl slot
      let ev1 := EvtArrays.mk d0.evtO d0.evtE d0.evtGen
      let aut0 := AutArrays.mk d0.autChg d0.autPTries d0.autQRev d0.autRTries d0.autAdm d0.autGen
      have hAut1 : AutArraysWf nEvt
          (CostedWith.ite (getU32 d0.autGen slot != cGen)
            (fun _ => resetAutSlotCosted (Or3Config.forWire w).actCount slot cGen aut0)
            (fun _ => CostedWith.op .discoverUpdate aut0)).val := by
        rw [CostedWith.ite_val]
        split
        · exact resetAutSlot_wf nEvt w.iface.maxActions.word.toNat slot cGen aut0 hAut0Wf
        · rw [CostedWith.op_val]; exact hAut0Wf
      have hEvOut :
          let evOut := (CostedWith.ite (ct.val != getU64 pVal0 slot)
            (fun _ =>
              updateSlotEvtCosted (Or3Config.forWire w).actCount slot pa cGen om64
                c0.evalEvt c0.evtL ev1 d0.prevPolicyPi)
            (fun _ =>
              CostedWith.op .discoverUpdate
                { evtO := ev1.evtO, evtE := ev1.evtE, evtGen := ev1.evtGen,
                  evalEvt := c0.evalEvt, evtL := c0.evtL })).val
          evOut.evtO.size = nEvt ∧ Or2ArrayAll Nonneg64 evOut.evtO ∧
          evOut.evtE.size = nEvt ∧ Or2ArrayAll Nonneg64 evOut.evtE ∧
          evOut.evtGen.size = nEvt ∧
          (evOut.evalEvt.toNat ≤ stepNext.toNat - 1 ∨ stepNext = or2U64Max) ∧
          evOut.evtL.Finite := by
        rw [CostedWith.ite_val]
        split
        · exact updateSlotEvt_preserves nEvt w.iface.maxActions.word.toNat slot pa cGen om64
            stepIdx c0.evalEvt c0.evtL ev1 d0.prevPolicyPi hStep
            hC0Wf.2.2.2.2.2.1 hC0Wf.2.2.2.2.2.2.1
            hDWf.evtOSize hDWf.evtONonneg hDWf.evtESize hDWf.evtENonneg hDWf.evtGenSize
        · rw [CostedWith.op_val]
          exact ⟨hDWf.evtOSize, hDWf.evtONonneg, hDWf.evtESize, hDWf.evtENonneg,
            hDWf.evtGenSize, (ctrlChan_wf_mono hStepLe hC0Wf).2.2.2.2.2.1,
            hC0Wf.2.2.2.2.2.2.1⟩
      have hR2 := updateSlotRule2_preserves
        ⟨slot, pa, cGen, getU64 pVal0 slot, ct.val, stepIdx, ct.val != getU64 pVal0 slot, lu64, om64⟩
        stepIdx c0
        ⟨d0.trTag, d0.trGen, d0.trPred, d0.trLru, d0.naTag, d0.naGen, d0.naPred, d0.naLru⟩
        hStep hC0Wf.2.2.2.2.2.2.2.1
        hDWf.trTagSize hDWf.trGenSize hDWf.trPredSize hDWf.trLruSize
        hDWf.naTagSize hDWf.naGenSize hDWf.naPredSize hDWf.naLruSize
      have hR2Fast : c0.fastCtrl = true →
          or3MinEvalSeen ≤ (updateSlotRule2
            ⟨slot, pa, cGen, getU64 pVal0 slot, ct.val, stepIdx, ct.val != getU64 pVal0 slot, lu64, om64⟩
            c0 ⟨d0.trTag, d0.trGen, d0.trPred, d0.trLru, d0.naTag, d0.naGen, d0.naPred, d0.naLru⟩).eval1.toNat := by
        intro hf
        have hGe := hC0Wf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hf
        unfold updateSlotRule2
        dsimp only
        split
        · exact Nat.le_trans hGe (satIncU64_le _)
        · exact hGe
      exact updateOneStateChan_else_wf w stepIdx pa slot lu64 om64 (ct.val != getU64 pVal0 slot)
        d0 pPres0 pVal0 _ _ _ hStep hDWf hPSz hSlotLt hSlotCtrl hUntouched hC0Wf
        hAut1 hEvOut hR2 hR2Fast

theorem updateOneStateChan_preserves_wf (w : Acorn.Wire.WireInterface)
    (or2Chans : Array Or2ChanInfo) (stepIdx : UInt64) (pa : Nat)
    (lu64 om64 : Binary64) (acc : StateChanLoopAcc) (ct : Or2PrevTok)
    (hStep : stepIdx ≠ 0)
    (hDWf : Or3DiscoverWellFormed w (satIncU64 stepIdx) acc.disc)
    (hPSz : acc.scratch.prevPresent.size = cMax)
    (hUntouched : ∀ i (hi : i < acc.disc.ctrl.size),
      getBool acc.scratch.prevPresent i = true →
      Or3CtrlChan.WellFormed stepIdx (acc.disc.ctrl[i]'hi)) :
    let out := (updateOneStateChanCosted (Or3Config.forWire w) or2Chans stepIdx pa lu64 om64 acc ct).val
    Or3DiscoverWellFormed w (satIncU64 stepIdx) out.disc ∧
    out.scratch.prevPresent.size = cMax ∧
    (∀ i (hi : i < out.disc.ctrl.size),
      getBool out.scratch.prevPresent i = true →
      Or3CtrlChan.WellFormed stepIdx (out.disc.ctrl[i]'hi)) :=
  updateOneStateChan_preserves_wf_inv w or2Chans stepIdx pa lu64 om64 acc ct hStep hDWf hPSz hUntouched

end Acorn.Or3
