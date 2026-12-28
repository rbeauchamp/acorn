module

public import AcornPrimitives.Or2WfPart2

public section

namespace Acorn.Or2

open Acorn.R2A2Cap

theorem addAllocQ_size_and_finite (w : Acorn.Wire.WireInterface) (st : Or2State)
    (curFeats : Array Or2ActiveFeat) (baseQ : Array Binary32)
    (hSz : baseQ.size = w.iface.maxActions.word.toNat) (hF : Or2ArrayAll Binary32.Finite baseQ) :
    let q := (addAllocQCosted (Or2Config.forWire w) st curFeats baseQ).val
    q.size = w.iface.maxActions.word.toNat ∧ Or2ArrayAll Binary32.Finite q := by
  unfold addAllocQCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact ⟨hSz, hF⟩
  · refine or2FoldNatCosted_inv (fun i out => out.size = i ∧ Or2ArrayAll Binary32.Finite out)
      w.iface.maxActions.word.toNat (Array.mkEmpty _) _ ⟨rfl, or2ArrayAll_empty⟩ ?_
    intro a out _ ⟨hS, hFin⟩
    rw [or2CostedBind_val, CostedWith.op_val]
    unfold evalAllocQActionCosted
    rw [or2CostedBind_val, CostedWith.op_val]
    exact ⟨by rw [Array.size_push, hS], or2ArrayAll_push hFin (or2Admit32_finite _)⟩

theorem or2_idle_lt16 (w : Acorn.Wire.WireInterface) (st : Or2State)
    (obs : Acorn.Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars)
    (baseQ : Array Binary32) (hasPrev : Bool) (pa : Nat) (rewNorm td : Binary32)
    (hWf : Or2WellFormed w st) (hLt : st.base.stepIdx.toNat < minEvalSeen) :
    let cfg := Or2Config.forWire w
    let pre := (or2PreLearnCosted cfg st obs).val
    let post := (or2PostLearnCosted cfg pre.1 pre.2 hasPrev pa rewNorm td).val
    st.chan.admittedChans.size = 0 ∧
    st.pair.admittedPairs.size = 0 ∧
    st.prev.prevFeats.size = 0 ∧
    pre.1.chan.admittedChans.size = 0 ∧
    pre.1.pair.admittedPairs.size = 0 ∧
    pre.1.alloc = st.alloc ∧
    pre.2.curFeats.size = 0 ∧
    (evalAllocQCosted cfg pre.1 pre.2.curFeats).val =
      Array.replicate w.iface.maxActions.word.toNat Binary32.zero ∧
    (addAllocQCosted cfg pre.1 pre.2.curFeats baseQ).val = baseQ ∧
    post.alloc = pre.1.alloc ∧
    post.alloc = st.alloc := by
  have hPre := or2PreLearn_preserves_wf w st obs hWf
  have hCh0 : st.chan.admittedChans.size = 0 := hWf.chanWf.admittedChansIdle hLt
  have hPr0 : st.pair.admittedPairs.size = 0 := hWf.pairWf.admittedPairsIdle hLt
  have hPrev0 : st.prev.prevFeats.size = 0 := hWf.prevWf.prevFeatsIdle hLt
  have hPrePrev : (or2PreLearnCosted (Or2Config.forWire w) st obs).val.1.prev = st.prev := by
    unfold or2PreLearnCosted
    simp only [or2CostedBind_val, CostedWith.op_val]
  have hPreAlloc : (or2PreLearnCosted (Or2Config.forWire w) st obs).val.1.alloc = st.alloc :=
    (hPre.2.2.2.2.2 hLt).2
  have hCur0 : (or2PreLearnCosted (Or2Config.forWire w) st obs).val.2.curFeats.size = 0 :=
    (hPre.2.2.2.2.2 hLt).1
  have hEmpty : (or2PreLearnCosted (Or2Config.forWire w) st obs).val.2.curFeats.isEmpty = true :=
    Array.isEmpty_iff_size_eq_zero.mpr hCur0
  have hPostAllocPre :
      (or2PostLearnCosted (Or2Config.forWire w)
        (or2PreLearnCosted (Or2Config.forWire w) st obs).val.1
        (or2PreLearnCosted (Or2Config.forWire w) st obs).val.2 hasPrev pa rewNorm td).val.alloc =
      (or2PreLearnCosted (Or2Config.forWire w) st obs).val.1.alloc := by
    unfold or2PostLearnCosted
    rw [CostedWith.ite_val]
    cases hasPrev with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, CostedWith.op_val]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, or2CostedBind_val,
        CostedWith.op_val]
      unfold updateAllocReadoutCosted
      rw [hPrePrev, CostedWith.ite_val]
      have hPrevEmpty : st.prev.prevFeats.isEmpty = true :=
        Array.isEmpty_iff_size_eq_zero.mpr hPrev0
      simp only [hPrevEmpty, Bool.true_or, ↓reduceIte, CostedWith.op_val]
  refine ⟨hCh0, hPr0, hPrev0, by rw [hPre.2.2.2.1]; exact hCh0, by rw [hPre.2.2.2.2.1]; exact hPr0,
    hPreAlloc, hCur0, ?_, ?_, hPostAllocPre, hPostAllocPre.trans hPreAlloc⟩
  · unfold evalAllocQCosted
    rw [CostedWith.ite_val]
    simp only [hEmpty, ↓reduceIte, or2ReplicateArrayCosted_val]
    rfl
  · unfold addAllocQCosted
    rw [CostedWith.ite_val]
    simp only [hEmpty, ↓reduceIte, CostedWith.op_val]

end Acorn.Or2
