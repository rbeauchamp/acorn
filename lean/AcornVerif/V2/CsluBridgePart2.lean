module

public import AcornVerif.V2.CsluBridgePart2a
public import AcornVerif.Intent.CsluImplScale

import AcornContractsVerif.CurrentRounding

@[expose] public section

namespace AcornVerif.V2.CsluBridge

open AcornVerif.V2.AgentV2Frame2 hiding getB32_replicate_zero

open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.CurrentDivision AcornVerif.PortableErrorBase AcornVerif.PortableActivationError

theorem recLearnBiasVec_props (w : WireInterface) (td : Binary32)
    (jPrev es vs : Array Binary32)
    (hJPrevOdd : ∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 jPrev i))
    (hVsOdd : ∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 vs i))
    (hVsSz : vs.size = 16) (dq0 : Binary64) :
    let out := (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) td jPrev es vs dq0).val
    out.1.size = 16 ∧
    (∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 out.1 i) ∧ IsZero32 (getB32 out.2.1 i)) ∧
    (∀ i, i < 16 → IsZero32 (getB32 es i) → IsZero32 (getB32 vs i) →
      IsZero32 (getB32 out.1 i) ∧ IsZero32 (getB32 out.2.1 i)) ∧
    (∀ i, i < 16 → (getB32 out.2.1 i).Finite ∧
      |numerical32 (getB32 out.2.1 i)| ≤ 501 / 10000) := by
  have hArB : numerical32 Acorn.Cslu.defaultAlphaRec ≤ 501 / 10000 := by
    rw [AcornVerif.Intent.CsluImplementation.Internal.defaultAlphaRec_val]; norm_num
  have hStepB : ∀ (ji eVal vOld : Binary32),
      let r := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
        td ji eVal vOld
      r.2.1.Finite ∧ |numerical32 r.2.1| ≤ 501 / 10000 := by
    intro ji eVal vOld; unfold Acorn.Cslu.slotStepUpdate; dsimp only
    split
    · exact ⟨AcornVerif.Intent.CsluImplementation.Internal.zero32_finite,
        by rw [AcornVerif.Intent.CsluImplementation.Internal.zero32_val, abs_zero]; norm_num⟩
    · set ph := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
        ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps ji)).mul
          (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps eVal))))
      set gp := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
        ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td)).mul
          (Conversion.widen ph)))
      set vNew := Acorn.Cslu.admitNonneg32 (Acorn.Cslu.defaultCsluOps.slotScaleUpdate
        (Acorn.Cslu.Config.forWire w) vOld (abs32 gp))
      have hS := AcornVerif.Intent.CsluImplementation.slotNormStep32_props w gp vNew
      change (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire w) gp vNew).Finite ∧
        |numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire w) gp vNew)| ≤
          501 / 10000
      exact ⟨hS.1, abs_le.mpr ⟨by linarith [hS.2.1, hArB], by linarith [hS.2.2.1, hArB]⟩⟩
  unfold Acorn.Cslu.recLearnBiasVecCosted foldNatCosted
  dsimp only [Acorn.Cslu.Config.forWire, Acorn.Cslu.csluMemUnits]
  have hRec : ∀ rem start (vArr rsArr : Array Binary32) (dq : Binary64),
      start + rem = 16 → vArr.size = 16 → rsArr.size = start →
      (∀ i, start ≤ i → getB32 vArr i = getB32 vs i) →
      (∀ i, i < start → i % 2 = 1 → IsZero32 (getB32 vArr i) ∧ IsZero32 (getB32 rsArr i)) →
      (∀ i, i < start → IsZero32 (getB32 es i) → IsZero32 (getB32 vs i) →
        IsZero32 (getB32 vArr i) ∧ IsZero32 (getB32 rsArr i)) →
      (∀ i, i < start → (getB32 rsArr i).Finite ∧ |numerical32 (getB32 rsArr i)| ≤ 501 / 10000) →
      let out := (foldNatRecCosted rem start (vArr, rsArr, dq) fun (vArr, rsArr, dq) i =>
        let (vNew, stp, dqi) := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire w) td (getB32 jPrev i) (getB32 es i) (getB32 vArr i)
        CostedWith.op .sparseBackprop (setB32 vArr i vNew, rsArr.push stp, dq.add dqi)).val
      out.1.size = 16 ∧
      (∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 out.1 i) ∧ IsZero32 (getB32 out.2.1 i)) ∧
      (∀ i, i < 16 → IsZero32 (getB32 es i) → IsZero32 (getB32 vs i) →
        IsZero32 (getB32 out.1 i) ∧ IsZero32 (getB32 out.2.1 i)) ∧
      (∀ i, i < 16 → (getB32 out.2.1 i).Finite ∧
        |numerical32 (getB32 out.2.1 i)| ≤ 501 / 10000) := by
    intro rem; induction rem with
    | zero =>
      intro start _ _ _ hSum hVSz _ _ hOdd hEz hB
      have hEq : start = 16 := by omega
      subst hEq
      unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hVSz, hOdd, hEz, hB⟩
    | succ rem ih =>
      intro start vArr rsArr dq hSum hVSz hRSz hTail hOdd hEz hB
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      have hStLt : start < 16 := by omega
      have hCurV : getB32 vArr start = getB32 vs start := hTail start le_rfl
      set stpCur := (Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) td (getB32 jPrev start) (getB32 es start)
        (getB32 vArr start)).2.1
      refine ih (start + 1) _ (rsArr.push stpCur) _ (by omega) (setB32_size_eq vArr _ _ ▸ hVSz)
        (by rw [Array.size_push, hRSz])
        (fun i hi => by rw [getB32_setB32_ne vArr start i _ (by omega)]; exact hTail i (by omega))
        (fun i hi hIOdd => ?_) (fun i hi hEs0 hVs0 => ?_) (fun i hi => ?_)
      · by_cases hE : i = start
        · subst hE; rw [getB32_setB32_eq vArr i _ (by omega)]
          have hP : getB32 (rsArr.push stpCur) i = stpCur := by
            unfold getB32; rw [dite_eq_left (by rw [Array.size_push, hRSz]; omega)]
            have hEqP := Array.getElem_push_eq (xs := rsArr) (x := stpCur)
            simpa only [hRSz] using hEqP
          rw [hP]; dsimp only [stpCur]; rw [hCurV]
          exact slotStepUpdate_zero_of_isZero w td (getB32 jPrev i) (getB32 es i) (getB32 vs i)
            (Or.inl (hJPrevOdd i hStLt hIOdd)) (hVsOdd i hStLt hIOdd)
        · rw [getB32_setB32_ne vArr start i _ hE]
          have hP : getB32 (rsArr.push stpCur) i = getB32 rsArr i := by
            unfold getB32
            rw [dite_eq_left (by rw [Array.size_push, hRSz]; omega),
              dite_eq_left (by omega), Array.getElem_push_lt (by omega)]
          rw [hP]; exact hOdd i (by omega) hIOdd
      · by_cases hE : i = start
        · subst hE; rw [getB32_setB32_eq vArr i _ (by omega)]
          have hP : getB32 (rsArr.push stpCur) i = stpCur := by
            unfold getB32; rw [dite_eq_left (by rw [Array.size_push, hRSz]; omega)]
            have hEqP := Array.getElem_push_eq (xs := rsArr) (x := stpCur)
            simpa only [hRSz] using hEqP
          rw [hP]; dsimp only [stpCur]; rw [hCurV]
          exact slotStepUpdate_zero_of_isZero w td (getB32 jPrev i) (getB32 es i) (getB32 vs i)
            (Or.inr hEs0) hVs0
        · rw [getB32_setB32_ne vArr start i _ hE]
          have hP : getB32 (rsArr.push stpCur) i = getB32 rsArr i := by
            unfold getB32
            rw [dite_eq_left (by rw [Array.size_push, hRSz]; omega),
              dite_eq_left (by omega), Array.getElem_push_lt (by omega)]
          rw [hP]; exact hEz i (by omega) hEs0 hVs0
      · by_cases hE : i = start
        · subst hE
          have hP : getB32 (rsArr.push stpCur) i = stpCur := by
            unfold getB32; rw [dite_eq_left (by rw [Array.size_push, hRSz]; omega)]
            have hEqP := Array.getElem_push_eq (xs := rsArr) (x := stpCur)
            simpa only [hRSz] using hEqP
          rw [hP]; exact hStepB _ _ _
        · have hP : getB32 (rsArr.push stpCur) i = getB32 rsArr i := by
            unfold getB32
            rw [dite_eq_left (by rw [Array.size_push, hRSz]; omega),
              dite_eq_left (by omega), Array.getElem_push_lt (by omega)]
          rw [hP]; exact hB i (by omega)
  exact hRec 16 0 vs (Array.mkEmpty 16) dq0 rfl hVsSz rfl (fun _ _ => rfl)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _))

theorem recLearnMat_zero (w : WireInterface) (td : Binary32)
    (jPrev es vs : Array Binary32)
    (hEs : ∀ idx, IsZero32 (getB32 es idx))
    (hVs : ∀ idx, IsZero32 (getB32 vs idx))
    (hVsSz : vs.size = 256) (dq0 : Binary64) :
    let out := (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) td jPrev es vs dq0).val
    out.1.size = 256 ∧
    (∀ idx, IsZero32 (getB32 out.1 idx)) ∧
    (∀ idx, IsZero32 (getB32 out.2.1 idx)) := by
  have hGen : ∀ (cfg : Acorn.Cslu.Config), cfg = Acorn.Cslu.Config.forWire w →
      let out := (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps
        cfg td jPrev es vs dq0).val
      out.1.size = 256 ∧
      (∀ idx, IsZero32 (getB32 out.1 idx)) ∧
      (∀ idx, IsZero32 (getB32 out.2.1 idx)) := by
    intro cfg hCfg
    have hNW : cfg.memUnits * cfg.sparseFanIn = 256 := by rw [hCfg]; rfl
    unfold Acorn.Cslu.recLearnMatCosted foldNatCosted
    have hRec : ∀ rem start (vArr rsArr : Array Binary32) (dq : Binary64),
        start + rem = 256 → vArr.size = 256 → rsArr.size = start →
        (∀ idx, IsZero32 (getB32 vArr idx)) →
        (∀ idx, IsZero32 (getB32 rsArr idx)) →
        let out := (foldNatRecCosted rem start (vArr, rsArr, dq) fun (vArr, rsArr, dq) idx =>
          let ji := getB32 jPrev (idx / cfg.sparseFanIn)
          let (vNew, stp, dqi) := Acorn.Cslu.slotStepUpdate Acorn.Cslu.defaultCsluOps
            cfg td ji (getB32 es idx) (getB32 vArr idx)
          CostedWith.op .sparseBackprop (setB32 vArr idx vNew, rsArr.push stp, dq.add dqi)).val
        out.1.size = 256 ∧ (∀ idx, IsZero32 (getB32 out.1 idx)) ∧
          (∀ idx, IsZero32 (getB32 out.2.1 idx)) := by
      intro rem; induction rem with
      | zero =>
        intro _ _ _ _ _ hVSz _ hV hR; unfold foldNatRecCosted; rw [CostedWith.op_val]
        exact ⟨hVSz, hV, hR⟩
      | succ rem ih =>
        intro start vArr rsArr dq hSum hVSz hRSz hV hR
        unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
        have hZ := slotStepUpdate_zero_of_isZero w td (getB32 jPrev (start / cfg.sparseFanIn))
          (getB32 es start) (getB32 vArr start) (Or.inr (hEs start)) (hV start)
        rw [← hCfg] at hZ
        refine ih (start + 1) _ _ _ (by omega) (setB32_size_eq vArr _ _ ▸ hVSz)
          (by rw [Array.size_push, hRSz]) (fun idx => ?_)
          (getB32_push_pred_gen rsArr _ hR hZ.2 isZero32_zero)
        by_cases hE : idx = start
        · subst hE; rw [getB32_setB32_eq vArr idx _ (by omega)]; exact hZ.1
        · rw [getB32_setB32_ne vArr start idx _ hE]; exact hV idx
    exact hRec (cfg.memUnits * cfg.sparseFanIn) 0 vs
      (Array.mkEmpty (cfg.memUnits * cfg.sparseFanIn)) dq0 (by omega) hVsSz rfl hVs
      (fun idx => by unfold getB32; simp [isZero32_zero])
  exact hGen (Acorn.Cslu.Config.forWire w) rfl

theorem l2ProjectMatrix_zero (maxNorm : Binary32)
    (hMaxPos : maxNorm = Acorn.Cslu.defaultGateL2Max ∨ maxNorm = Acorn.Cslu.defaultValL2Max)
    (ws : Array Binary32) (hWs : ∀ idx, IsZero32 (getB32 ws idx)) :
    (Acorn.Cslu.l2ProjectMatrixCosted Acorn.Cslu.defaultCsluOps 16 16 maxNorm ws).val = ws := by
  have hRow : ∀ base,
      (Acorn.Cslu.l2ProjectRowCosted Acorn.Cslu.defaultCsluOps 16 base maxNorm ws).val = ws := by
    intro base
    unfold Acorn.Cslu.l2ProjectRowCosted foldNatCosted
    simp only [costedBind_val, CostedWith.ite_val]
    set sq64 := (foldNatRecCosted 16 0 PortableTrig.zero64 fun sq k =>
      let w64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (getB32 ws (base + k)))
      CostedWith.op .sparseBackprop (sq.add (w64.mul w64))).val
    have hSq : IsZero64 sq64 := by
      have hRec : ∀ rem start (s : Binary64), IsZero64 s →
          IsZero64 (foldNatRecCosted rem start s fun sq k =>
            let w64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (getB32 ws (base + k)))
            CostedWith.op .sparseBackprop (sq.add (w64.mul w64))).val := by
        intro rem; induction rem with
        | zero => intro _ _ h; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact h
        | succ rem ih =>
          intro start s h
          unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
          apply ih (start + 1)
          have hW0 := widen_of_isZero32 (isZero32_admit32 (hWs (base + start)))
          have hM := mul64_zero_left hW0 hW0.1
          have hA := add64_zero_right h.1 hM (by rw [h.2, abs_zero]; norm_num)
          exact ⟨hA.1, hA.2.trans h.2⟩
      exact hRec 16 0 PortableTrig.zero64 isZero64_zero
    have hNar0 : IsZero32 (Acorn.Cslu.admitNonneg32 (Conversion.narrow sq64)) := by
      have hN := narrow_of_isZero64 hSq
      have hF := (narrow_finite_err_of_le sq64 hSq.1 0 1 (by decide) (by decide) (by norm_num)
        (by rw [hSq.2, abs_zero]; norm_num)).1
      rw [AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hF] at hN
      exact isZero32_admitNonneg32 hN
    have hNrm : Acorn.Cslu.admitNonneg32 (Portable.sqrt (Acorn.Cslu.admitNonneg32
        (Conversion.narrow sq64))) = .zero := by
      rcases isZero32_cases hNar0 with h | h <;> rw [h] <;> decide
    rw [hNrm]
    have hCond : (maxNorm.less .zero && defaultNormMin.less .zero) = false := by
      rcases hMaxPos with rfl | rfl <;> decide
    rw [ite_eq_right (by rw [hCond]; exact Bool.false_ne_true), CostedWith.op_val]
  unfold Acorn.Cslu.l2ProjectMatrixCosted foldNatCosted
  exact foldNatRec_const_cslu 16 0 ws _ fun k _ _ => hRow (k * 16)

theorem recAdvanceTraces_zeroObs (cfg : Acorn.Cslu.Config) (rec : Acorn.Cslu.RecState)
    (obs fwdG fwdV fwdHNext : Array Binary32)
    (hCfgM : cfg.memUnits = 16) (hCfgF : cfg.sparseFanIn = 16)
    (hObs : ∀ j, getB32 obs j = .zero)
    (hGUnit : ∀ i, i < 16 → (getB32 fwdG i).Finite ∧
      0 ≤ numerical32 (getB32 fwdG i) ∧ numerical32 (getB32 fwdG i) ≤ 1)
    (hEWg : ∀ idx, IsZero32 (getB32 rec.traces.eWg idx))
    (hEWv : ∀ idx, IsZero32 (getB32 rec.traces.eWv idx)) :
    let out := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps cfg rec
      obs fwdG fwdV fwdHNext).val
    out.params = rec.params ∧
    out.traces.vBg = rec.traces.vBg ∧
    out.traces.vBv = rec.traces.vBv ∧
    out.traces.vWg = rec.traces.vWg ∧
    out.traces.vWv = rec.traces.vWv ∧
    out.dyn.hCur = fwdHNext ∧
    (∀ idx, IsZero32 (getB32 out.traces.eWg idx)) ∧
    (∀ idx, IsZero32 (getB32 out.traces.eWv idx)) ∧
    ((∀ i, i < 16 → IsZero32 (getB32 fwdV i) ∧ IsZero32 (getB32 rec.dyn.hCur i) ∧
        IsZero32 (getB32 rec.traces.eBg i)) →
      ∀ i, i < 16 → IsZero32 (getB32 out.traces.eBg i)) := by
  have hRtrl0 : ∀ (ePrev g dLoc : Binary32), IsZero32 ePrev → IsZero32 dLoc →
      g.Finite → 0 ≤ numerical32 g → numerical32 g ≤ 1 →
      IsZero32 (Acorn.Cslu.rtrlTrace32 ePrev g dLoc) := by
    intro ePrev g dLoc he hd hgF hg0 hg1
    unfold Acorn.Cslu.rtrlTrace32; dsimp only
    rw [AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite g hgF]
    have hOmF := (binary64_sub_finite_error PortableTrig.one64 (Conversion.widen g)
      AcornVerif.Intent.CsluImplementation.Internal.one64_finite (Conversion.widen_finite g hgF) (by
        rw [AcornVerif.Intent.CsluImplementation.Internal.one64_val,
          numerical_widen_exact g hgF, abs_le]
        constructor <;> linarith)).1
    have hM := mul64_zero_right hOmF (widen_of_isZero32 (isZero32_admit32 he))
    have hA := add64_zero_right hM.1 (widen_of_isZero32 (isZero32_admit32 hd))
      (by rw [hM.2, abs_zero]; norm_num)
    exact narrow_of_isZero64 ⟨hA.1, hA.2.trans hM.2⟩
  have hUnitTr : ∀ (i : Nat) (g dg dv : Binary32) (eWg eWv : Array Binary32),
      g.Finite → 0 ≤ numerical32 g → numerical32 g ≤ 1 →
      (∀ idx, IsZero32 (getB32 eWg idx)) → (∀ idx, IsZero32 (getB32 eWv idx)) →
      let out := (Acorn.Cslu.recAdvanceUnitTracesCosted Acorn.Cslu.defaultCsluOps 16 i g dg dv
        rec.wiring.inIdx obs eWg eWv).val
      (∀ idx, IsZero32 (getB32 out.1 idx)) ∧ (∀ idx, IsZero32 (getB32 out.2 idx)) := by
    intro i g dg dv eWg eWv hgF hg0 hg1 hEg hEv
    unfold Acorn.Cslu.recAdvanceUnitTracesCosted foldNatCosted
    have hRec : ∀ rem start (eg ev : Array Binary32),
        (∀ idx, IsZero32 (getB32 eg idx)) → (∀ idx, IsZero32 (getB32 ev idx)) →
        let out := (foldNatRecCosted rem start (eg, ev) fun (eg, ev) k =>
          let idx := i * 16 + k
          let xk64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (getB32 obs (getNat rec.wiring.inIdx idx)))
          let locG := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
            ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps dg)).mul xk64))
          let locV := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
            ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps dv)).mul xk64))
          CostedWith.op .sparseBackprop
            (setB32 eg idx (Acorn.Cslu.defaultCsluOps.rtrlTrace (getB32 eg idx) g locG),
             setB32 ev idx (Acorn.Cslu.defaultCsluOps.rtrlTrace (getB32 ev idx) g locV))).val
        (∀ idx, IsZero32 (getB32 out.1 idx)) ∧ (∀ idx, IsZero32 (getB32 out.2 idx)) := by
      intro rem; induction rem with
      | zero => intro _ _ _ h1 h2; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨h1, h2⟩
      | succ rem ih =>
        intro start eg ev h1 h2
        unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
        have hXk0 : IsZero64 (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (getB32 obs (getNat rec.wiring.inIdx (i * 16 + start))))) := by
          rw [hObs]; exact widen_of_isZero32 (isZero32_admit32 isZero32_zero)
        have hLocG : IsZero32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
            ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps dg)).mul _))) :=
          narrow_of_isZero64 (mul64_zero_right
            (Conversion.widen_finite _ (AcornVerif.Intent.R2A2CapImplementation.admit32_finite _))
            hXk0)
        have hLocV : IsZero32 (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
            ((Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps dv)).mul _))) :=
          narrow_of_isZero64 (mul64_zero_right
            (Conversion.widen_finite _ (AcornVerif.Intent.R2A2CapImplementation.admit32_finite _))
            hXk0)
        have hSet0 : ∀ (arr : Array Binary32) (idx : Nat) (v : Binary32),
            (∀ k, IsZero32 (getB32 arr k)) → IsZero32 v →
            ∀ k, IsZero32 (getB32 (setB32 arr idx v) k) := fun arr idx v hA hv k => by
          by_cases hE : k = idx
          · subst hE
            by_cases hLt : k < arr.size
            · rw [getB32_setB32_eq arr k v hLt]; exact hv
            · unfold setB32; rw [dite_eq_right hLt]; exact hA k
          · rw [getB32_setB32_ne arr idx k v hE]; exact hA k
        exact ih (start + 1) _ _
          (hSet0 eg _ _ h1 (hRtrl0 _ _ _ (h1 _) hLocG hgF hg0 hg1))
          (hSet0 ev _ _ h2 (hRtrl0 _ _ _ (h2 _) hLocV hgF hg0 hg1))
    exact hRec 16 0 eWg eWv hEg hEv
  unfold Acorn.Cslu.recAdvanceTracesCosted foldNatCosted
  simp only [costedBind_val, CostedWith.op_val, hCfgM, hCfgF]
  have hMain : ∀ rem start (eBg eBv eWg eWv : Array Binary32), start + rem = 16 →
      (∀ idx, IsZero32 (getB32 eWg idx)) → (∀ idx, IsZero32 (getB32 eWv idx)) →
      ((∀ i, i < 16 → IsZero32 (getB32 fwdV i) ∧ IsZero32 (getB32 rec.dyn.hCur i) ∧
          IsZero32 (getB32 rec.traces.eBg i)) → ∀ i, i < 16 → IsZero32 (getB32 eBg i)) →
      let out := (foldNatRecCosted rem start (eBg, eBv, eWg, eWv) fun (eBg, eBv, eWg, eWv) i =>
        let g := getB32 fwdG i
        let v := getB32 fwdV i
        let g64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps g)
        let v64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps v)
        let h64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (getB32 rec.dyn.hCur i))
        let a64 := PortableTrig.one64.sub g64
        let dg := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Conversion.narrow (((v64.sub h64).mul g64).mul a64))
        let dv := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          (Conversion.narrow (g64.mul (PortableTrig.one64.sub (v64.mul v64))))
        let eBg' := setB32 eBg i (Acorn.Cslu.defaultCsluOps.rtrlTrace (getB32 eBg i) g dg)
        let eBv' := setB32 eBv i (Acorn.Cslu.defaultCsluOps.rtrlTrace (getB32 eBv i) g dv)
        CostedWith.bind (Acorn.Cslu.recAdvanceUnitTracesCosted Acorn.Cslu.defaultCsluOps
            16 i g dg dv rec.wiring.inIdx obs eWg eWv)
          fun (eWg', eWv') => CostedWith.op .sparseBackprop (eBg', eBv', eWg', eWv')).val
      (∀ idx, IsZero32 (getB32 out.2.2.1 idx)) ∧
      (∀ idx, IsZero32 (getB32 out.2.2.2 idx)) ∧
      ((∀ i, i < 16 → IsZero32 (getB32 fwdV i) ∧ IsZero32 (getB32 rec.dyn.hCur i) ∧
          IsZero32 (getB32 rec.traces.eBg i)) → ∀ i, i < 16 → IsZero32 (getB32 out.1 i)) := by
    intro rem; induction rem with
    | zero =>
      intro _ _ _ _ _ _ h1 h2 hB; unfold foldNatRecCosted; rw [CostedWith.op_val]
      exact ⟨h1, h2, hB⟩
    | succ rem ih =>
      intro start eBg eBv eWg eWv hSum h1 h2 hB
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, costedBind_val, CostedWith.op_val]
      have hG := hGUnit start (by omega)
      set g64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (getB32 fwdG start))
      set v64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (getB32 fwdV start))
      set h64 := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (getB32 rec.dyn.hCur start))
      set a64 := PortableTrig.one64.sub g64
      set dg := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow (((v64.sub h64).mul g64).mul a64))
      set dv := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow (g64.mul (PortableTrig.one64.sub (v64.mul v64))))
      have hU := hUnitTr start (getB32 fwdG start) dg dv eWg eWv hG.1 hG.2.1 hG.2.2 h1 h2
      refine ih (start + 1) _ _ _ _ (by omega) hU.1 hU.2 fun hAll i hi => ?_
      have hV0 := (hAll start (by omega)).1
      have hH0 := (hAll start (by omega)).2.1
      have hV64 : IsZero64 v64 := widen_of_isZero32 (isZero32_admit32 hV0)
      have hH64 : IsZero64 h64 := widen_of_isZero32 (isZero32_admit32 hH0)
      have hSubF := (binary64_sub_finite_error v64 h64 hV64.1 hH64.1
        (by rw [hV64.2, hH64.2, sub_self, abs_zero]; norm_num)).1
      have hSubR := binary64_sub_roundNearestEven v64 h64 hV64.1 hH64.1 hSubF
      rw [hV64.2, hH64.2, Rat.cast_zero, sub_self, roundNearestEven_zero] at hSubR
      have hSub0 : IsZero64 (v64.sub h64) := ⟨hSubF, Rat.cast_eq_zero.mp hSubR⟩
      have hAdG : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 fwdG start) =
          getB32 fwdG start := AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hG.1
      have hG64F : g64.Finite := by
        dsimp only [g64]; rw [hAdG]; exact Conversion.widen_finite _ hG.1
      have hOmF : a64.Finite := by
        dsimp only [a64, g64]; rw [hAdG]
        exact (binary64_sub_finite_error PortableTrig.one64 (Conversion.widen _)
          AcornVerif.Intent.CsluImplementation.Internal.one64_finite
          (Conversion.widen_finite _ hG.1) (by
            rw [AcornVerif.Intent.CsluImplementation.Internal.one64_val,
              numerical_widen_exact _ hG.1, abs_le]
            constructor <;> linarith [hG.2.1, hG.2.2])).1
      have hDg0 : IsZero32 dg :=
        narrow_of_isZero64 (mul64_zero_left (mul64_zero_left hSub0 hG64F) hOmF)
      have hTr0 := hRtrl0 _ _ _ (hB hAll start (by omega)) hDg0 hG.1 hG.2.1 hG.2.2
      by_cases hE : i = start
      · subst hE
        by_cases hLt : i < eBg.size
        · rw [getB32_setB32_eq eBg i _ hLt]; exact hTr0
        · unfold setB32; rw [dite_eq_right hLt]; exact hB hAll i hi
      · rw [getB32_setB32_ne eBg start i _ hE]; exact hB hAll i hi
  have hM := hMain 16 0 rec.traces.eBg rec.traces.eBv rec.traces.eWg rec.traces.eWv rfl hEWg hEWv
    (fun hAll i hi => (hAll i hi).2.2)
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, hM.1, hM.2.1, hM.2.2⟩

theorem updatePool1Backprop_zeroObs (w : WireInterface)
    (curSp : SparseParams) (curCr : Acorn.Cslu.CrossExtra) (prevObs prevH : Array Binary32)
    (u : Nat) (stepP stepQ vSp' : Binary32)
    (h1 : ∀ k, IsZero32 (getB32 curSp.valB k))
    (h2 : ∀ k, IsZero32 (getB32 curSp.gateB k))
    (h3 : ∀ k, IsZero32 (getB32 curSp.vSp k))
    (h4 : ∀ i, (getB32 curCr.gateWMem i).Finite)
    (h5 : ∀ pu i, i < 16 → i % 2 = 0 → IsZero32 (getB32 curCr.gateWMem (pu * 16 + i)))
    (hPrHF : ∀ i, (getB32 prevH i).Finite)
    (hStepQ : IsZero32 stepQ) (hVSp : IsZero32 vSp') :
    let out := (Acorn.Cslu.updatePool1BackpropCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) curSp curCr prevObs prevH u stepP stepQ vSp').val
    (∀ k, IsZero32 (getB32 out.1.valB k)) ∧
    (∀ k, IsZero32 (getB32 out.1.gateB k)) ∧
    (∀ k, IsZero32 (getB32 out.1.vSp k)) ∧
    (∀ i, (getB32 out.2.gateWMem i).Finite) ∧
    (∀ pu i, i < 16 → i % 2 = 0 → IsZero32 (getB32 out.2.gateWMem (pu * 16 + i))) := by
  have hSet0 : ∀ (arr : Array Binary32) (idx : Nat) (v : Binary32),
      (∀ k, IsZero32 (getB32 arr k)) → IsZero32 v →
      ∀ k, IsZero32 (getB32 (setB32 arr idx v) k) := fun arr idx v hA hv k => by
    by_cases hE : k = idx
    · subst hE; by_cases hLt : k < arr.size
      · rw [getB32_setB32_eq arr k v hLt]; exact hv
      · unfold setB32; rw [dite_eq_right hLt]; exact hA k
    · rw [getB32_setB32_ne arr idx k v hE]; exact hA k
  unfold Acorn.Cslu.updatePool1BackpropCosted foldNatCosted
  dsimp only
  have hBank64 : (Acorn.Cslu.Config.forWire w).baseCfg.bankSize = 64 := rfl
  have hMem16 : (Acorn.Cslu.Config.forWire w).memUnits = 16 := rfl
  rw [hBank64, hMem16, show (64 / 2 : Nat) = 32 from rfl]
  simp only [costedBind_val, CostedWith.op_val]
  have hGwLoop : ∀ r1 s1 (gwArr : Array Binary32), s1 + r1 = 16 →
      (∀ i, (getB32 gwArr i).Finite) →
      (∀ pu i, i < 16 → i % 2 = 0 → IsZero32 (getB32 gwArr (pu * 16 + i))) →
      let out := (foldNatRecCosted r1 s1 gwArr fun gwArr i =>
        let idx := (u - 32) * 16 + i
        let wNew := Acorn.Cslu.defaultCsluOps.clampParam (Acorn.Cslu.Config.forWire w)
          .weight ((getB32 gwArr idx).add (stepQ.mul (getB32 prevH i)))
        CostedWith.op .sparseBackprop (setB32 gwArr idx wNew)).val
      (∀ i, (getB32 out i).Finite) ∧
      (∀ pu i, i < 16 → i % 2 = 0 → IsZero32 (getB32 out (pu * 16 + i))) := by
    intro r1; induction r1 with
    | zero =>
      intro _ _ _ hF hE; unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨hF, hE⟩
    | succ r1 ih1 =>
      intro s1 gwArr hS1 hF hE
      unfold foldNatRecCosted
      rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      refine ih1 (s1 + 1) _ (by omega)
        (fun i => by
          by_cases hEq : i = (u - 32) * 16 + s1
          · subst hEq; by_cases hLt : (u - 32) * 16 + s1 < gwArr.size
            · rw [getB32_setB32_eq gwArr _ _ hLt]
              exact (AcornVerif.Intent.CsluImplementation.clampParam32_exact w .weight _).1
            · unfold setB32; rw [dite_eq_right hLt]; exact hF _
          · rw [getB32_setB32_ne gwArr _ i _ hEq]; exact hF i)
        fun pu i hi hEv => by
          by_cases hEq : pu * 16 + i = (u - 32) * 16 + s1
          · have hZ := hE pu i hi hEv; rw [hEq] at hZ; rw [hEq]
            by_cases hLt : (u - 32) * 16 + s1 < gwArr.size
            · rw [getB32_setB32_eq gwArr _ _ hLt]
              exact clampParam32_isZero w .weight
                (add32_zero_isZero hZ (mul32_zero_left_isZero hStepQ (hPrHF s1)))
            · unfold setB32; rw [dite_eq_right hLt]; exact hZ
          · rw [getB32_setB32_ne gwArr _ _ _ hEq]; exact hE pu i hi hEv
  have hGw := hGwLoop 16 0 curCr.gateWMem rfl h4 h5
  exact ⟨h1,
    hSet0 _ _ _ h2 (clampParam32_isZero w .weight (add32_zero_isZero (h2 u) hStepQ)),
    hSet0 _ _ _ h3 hVSp, hGw.1, hGw.2⟩


private theorem initBalancedCol_bound_gen (mat : Array Binary32)
    (stride col actCount : Nat) (scale : Binary32)
    (hActPos : 1 ≤ actCount) (hActLe : actCount ≤ 4096)
    (hColLt : col < stride) (hMatSz : mat.size = actCount * stride)
    (hScF : scale.Finite) (hSc0 : 0 ≤ numerical32 scale) (hSc1 : numerical32 scale ≤ 1)
    (hMat : ∀ idx, (getB32 mat idx).Finite ∧ |numerical32 (getB32 mat idx)| ≤ 512)
    (rng : Rng.Xoshiro256) :
    let res := (Acorn.Cslu.initBalancedCol Acorn.Cslu.defaultCsluOps mat stride col actCount
      scale rng).1
    res.size = actCount * stride ∧
    (∀ idx, (getB32 res idx).Finite ∧ |numerical32 (getB32 res idx)| ≤ 512) := by
  have hLoop1 : ∀ rem start (arr : Array Binary32) (s : Binary64) (r : Rng.Xoshiro256),
      start + rem = actCount → arr.size = actCount * stride → s.Finite →
      |numerical64 s| ≤ (start : ℚ) * (101 / 100) →
      (∀ idx, (getB32 arr idx).Finite ∧ |numerical32 (getB32 arr idx)| ≤ 512) →
      (∀ a, a < start → (getB32 arr (a * stride + col)).Finite ∧
        |numerical32 (getB32 arr (a * stride + col))| ≤ 1001 / 1000) →
      let out := foldNatRec rem start (arr, s, r) fun (arr, s, r) a =>
        let (v, r1) := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps scale r
        (setB32 arr (a * stride + col) v, s.add (Conversion.widen v), r1)
      out.1.size = actCount * stride ∧ out.2.1.Finite ∧
      |numerical64 out.2.1| ≤ (actCount : ℚ) * (101 / 100) ∧
      (∀ idx, (getB32 out.1 idx).Finite ∧ |numerical32 (getB32 out.1 idx)| ≤ 512) ∧
      (∀ a, a < actCount → (getB32 out.1 (a * stride + col)).Finite ∧
        |numerical32 (getB32 out.1 (a * stride + col))| ≤ 1001 / 1000) := by
    intro rem; induction rem with
    | zero =>
      intro start _ _ _ hSum hSz hSF hSB hAll hCol
      have hEq : start = actCount := by omega
      subst hEq
      exact ⟨hSz, hSF, hSB, hAll, hCol⟩
    | succ rem ih =>
      intro start arr s r hSum hSz hSF hSB hAll hCol
      unfold foldNatRec; dsimp only
      have hv := unifWeight_default_bound scale hScF hSc0 hSc1 r
      set v := (Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps scale r).1
      set r1 := (Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps scale r).2
      have hvB : |numerical32 v| ≤ 1001 / 1000 := hv.2.trans (by linarith)
      have hWVF := Conversion.widen_finite v hv.1
      have hWVV := numerical_widen_exact v hv.1
      have hStLe : (start : ℚ) ≤ 4096 := by exact_mod_cast (by omega : start ≤ 4096)
      have hAddAbs : |numerical64 s + numerical64 (Conversion.widen v)| ≤ 65536 := by
        rw [hWVV]
        have hT := abs_add_le (numerical64 s) (numerical32 v)
        linarith
      have hAdd := binary64_add_finite_error s (Conversion.widen v) hSF hWVF hAddAbs
      have hAddB : |numerical64 (s.add (Conversion.widen v))| ≤
          ((start + 1 : Nat) : ℚ) * (101 / 100) := by
        have hE := abs_le.mp hAdd.2; have hS := abs_le.mp hSB; have hV := abs_le.mp hvB
        rw [hWVV] at hE; push_cast; rw [abs_le]; constructor <;> linarith
      have hIdxLt : start * stride + col < arr.size := by
        rw [hSz]
        have h1 : (start + 1) * stride ≤ actCount * stride :=
          Nat.mul_le_mul_right stride (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      refine ih (start + 1) _ _ r1 (by omega) (setB32_size_eq arr _ v ▸ hSz) hAdd.1 hAddB
        (fun idx => by
          by_cases hE : idx = start * stride + col
          · subst hE; rw [getB32_setB32_eq arr _ v hIdxLt]; exact ⟨hv.1, hvB.trans (by norm_num)⟩
          · rw [getB32_setB32_ne arr _ idx v hE]; exact hAll idx)
        fun a ha => by
          by_cases hE : a = start
          · subst hE; rw [getB32_setB32_eq arr _ v hIdxLt]; exact ⟨hv.1, hvB⟩
          · have hNe : a * stride + col ≠ start * stride + col := fun h => by
              have hM : a * stride = start * stride := by omega
              exact hE (Nat.eq_of_mul_eq_mul_right (by omega : 0 < stride) hM)
            rw [getB32_setB32_ne arr _ _ v hNe]; exact hCol a (by omega)
  unfold Acorn.Cslu.initBalancedCol foldNat; dsimp only
  obtain ⟨hSz1, hSumF, hSumB, hAll1, hCol1⟩ := hLoop1 actCount 0 mat PortableTrig.zero64 rng
    (Nat.zero_add actCount) hMatSz AcornVerif.Intent.CsluImplementation.Internal.zero64_finite
    (by rw [AcornVerif.Intent.CsluImplementation.Internal.zero64_val, abs_zero]; norm_num)
    hMat (fun _ h => absurd h (Nat.not_lt_zero _))
  set p1 := foldNatRec actCount 0 (mat, PortableTrig.zero64, rng) fun (arr, s, r) a =>
    let (v, r1) := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps scale r
    (setB32 arr (a * stride + col) v, s.add (Conversion.widen v), r1)
  have hMax1 : max 1 actCount = actCount := Nat.max_eq_right hActPos
  have hDenLt : (max 1 actCount).toUInt64.toNat < 2 ^ 53 := by
    rw [hMax1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  have hDenNat : (max 1 actCount).toUInt64.toNat = actCount := by
    rw [hMax1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hDenF : (Binary64.ofUInt64 (max 1 actCount).toUInt64).Finite := by
    have hW := ofUInt64_word_bound (max 1 actCount).toUInt64 hDenLt
    unfold Binary64.Finite Binary64.magnitude
    have hAnd : ((Binary64.ofUInt64 (max 1 actCount).toUInt64).bits &&&
        0x7fffffffffffffff).toNat ≤
        (Binary64.ofUInt64 (max 1 actCount).toUInt64).bits.toNat := by
      rw [UInt64.toNat_and]; exact Nat.and_le_left
    omega
  have hDenV : numerical64 (Binary64.ofUInt64 (max 1 actCount).toUInt64) = (actCount : ℚ) := by
    rw [numerical64_ofUInt64 _ hDenLt, hDenNat]
  have hActPosQ : (0 : ℚ) < (actCount : ℚ) := by exact_mod_cast (by omega : 0 < actCount)
  have hDivAbs : |numerical64 p1.2.1 /
      numerical64 (Binary64.ofUInt64 (max 1 actCount).toUInt64)| ≤ 101 / 100 := by
    rw [hDenV, abs_div, abs_of_pos hActPosQ, div_le_iff₀ hActPosQ]; linarith [hSumB]
  have hMean := binary64_div_finite_error p1.2.1 (Binary64.ofUInt64 (max 1 actCount).toUInt64)
    hSumF hDenF (by rw [hDenV]; exact ne_of_gt hActPosQ) (hDivAbs.trans (by norm_num))
  set mean64 := p1.2.1.div (Binary64.ofUInt64 (max 1 actCount).toUInt64)
  have hMeanB : |numerical64 mean64| ≤ 2 := by
    have hE := abs_le.mp hMean.2; have hD := abs_le.mp hDivAbs
    rw [abs_le]; constructor <;> linarith
  have hLoop2 : ∀ rem start (arr : Array Binary32), start + rem = actCount →
      arr.size = actCount * stride →
      (∀ idx, (getB32 arr idx).Finite ∧ |numerical32 (getB32 arr idx)| ≤ 512) →
      (∀ a, start ≤ a → a < actCount → (getB32 arr (a * stride + col)).Finite ∧
        |numerical32 (getB32 arr (a * stride + col))| ≤ 1001 / 1000) →
      let out := foldNatRec rem start arr fun arr a =>
        let idx := a * stride + col
        let v := Conversion.narrow ((Conversion.widen (getB32 arr idx)).sub mean64)
        setB32 arr idx (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps v)
      out.size = actCount * stride ∧
      (∀ idx, (getB32 out idx).Finite ∧ |numerical32 (getB32 out idx)| ≤ 512) := by
    intro rem; induction rem with
    | zero => intro _ _ _ hSz hAll _; exact ⟨hSz, hAll⟩
    | succ rem ih =>
      intro start arr hSum hSz hAll hRem
      unfold foldNatRec; dsimp only
      have hCur := hRem start le_rfl (by omega)
      have hWF := Conversion.widen_finite _ hCur.1
      have hWV := numerical_widen_exact _ hCur.1
      have hSubAbs : |numerical64 (Conversion.widen (getB32 arr (start * stride + col))) -
          numerical64 mean64| ≤ 4 := by
        rw [hWV]
        have := abs_sub (numerical32 (getB32 arr (start * stride + col))) (numerical64 mean64)
        linarith [hCur.2, hMeanB]
      have hSub := binary64_sub_finite_error _ mean64 hWF hMean.1 (hSubAbs.trans (by norm_num))
      have hSubB : |numerical64 ((Conversion.widen (getB32 arr (start * stride + col))).sub
          mean64)| ≤ 5 := by
        have hE := abs_le.mp hSub.2; have hA := abs_le.mp hSubAbs
        rw [abs_le]; constructor <;> linarith
      have hNar := narrow_finite_err_of_le _ hSub.1 3 1 (by decide) (by decide) (by norm_num)
        (hSubB.trans (by norm_num))
      have hAdEq : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (Conversion.narrow
          ((Conversion.widen (getB32 arr (start * stride + col))).sub mean64)) =
          Conversion.narrow ((Conversion.widen (getB32 arr (start * stride + col))).sub mean64) :=
        AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hNar.1
      rw [hAdEq]
      set vNew := Conversion.narrow
        ((Conversion.widen (getB32 arr (start * stride + col))).sub mean64)
      have hvNewB : |numerical32 vNew| ≤ 512 := by
        have hNE := abs_le.mp hNar.2
        have hSR := abs_le.mp hSubB
        rw [abs_le]; constructor <;> linarith [hNE.1, hNE.2, hSR.1, hSR.2]
      have hIdxLt : start * stride + col < arr.size := by
        rw [hSz]
        have h1 : (start + 1) * stride ≤ actCount * stride :=
          Nat.mul_le_mul_right stride (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      refine ih (start + 1) _ (by omega) (setB32_size_eq arr _ vNew ▸ hSz)
        (fun idx => by
          by_cases hE : idx = start * stride + col
          · subst hE; rw [getB32_setB32_eq arr _ vNew hIdxLt]; exact ⟨hNar.1, hvNewB⟩
          · rw [getB32_setB32_ne arr _ idx vNew hE]; exact hAll idx)
        fun a ha1 ha2 => by
          have hNe : a * stride + col ≠ start * stride + col := fun h => by
            have hM : a * stride = start * stride := by omega
            have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < stride) hM; omega
          rw [getB32_setB32_ne arr _ _ vNew hNe]; exact hRem a (by omega) ha2
  exact hLoop2 actCount 0 p1.1 (Nat.zero_add actCount) hSz1 hAll1 (fun a _ ha => hCol1 a ha)

private theorem agentState_init_zero_fields (ops : R2A2CapOps) (w : WireInterface)
    (cfg : Config) (seed : UInt64) :
    let st := AgentState.initialWith ops w cfg seed
    st.sparse.valB = Array.replicate cfg.bankSize .zero ∧
    st.sparse.gateB = Array.replicate cfg.bankSize .zero ∧
    st.sparse.vSp = Array.replicate cfg.bankSize .zero ∧
    st.head.wLin = Array.replicate (w.iface.maxActions.word.toNat * cfg.obsDim) .zero ∧
    st.head.wNl = Array.replicate (w.iface.maxActions.word.toNat * cfg.bankSize) .zero ∧
    st.head.wBias = Array.replicate w.iface.maxActions.word.toNat .zero ∧
    st.head.betaBias = Array.replicate w.iface.maxActions.word.toNat
      (updateBetaOp ops cfg .bias (Portable.ln cfg.alphaInitBias) .zero) ∧
    st.head.hBias = Array.replicate w.iface.maxActions.word.toNat .zero ∧
    st.head.vBias = Array.replicate w.iface.maxActions.word.toNat .zero := by
  unfold AgentState.initialWith; dsimp only
  generalize initRandomWeights ops (cfg.bankSize * (cfg.fanIn / 2))
    (Rng.Xoshiro256.seed seed) = p1
  rcases p1 with ⟨vw, r1⟩
  generalize initRandomWeights ops (cfg.bankSize * (cfg.fanIn / 2)) r1 = p2
  rcases p2 with ⟨gw, r2⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem initPool1WNl_other_fields (ops : Acorn.Cslu.CsluOps) (hd : ReadoutParams)
    (cfg : Acorn.Cslu.Config) (actCount : Nat) (gtRng : Rng.Xoshiro256) :
    let h := (Acorn.Cslu.initPool1WNl ops hd cfg actCount gtRng).1
    h.wLin = hd.wLin ∧ h.wBias = hd.wBias ∧ h.betaBias = hd.betaBias ∧
    h.hBias = hd.hBias ∧ h.vBias = hd.vBias := by
  unfold Acorn.Cslu.initPool1WNl; dsimp only
  generalize foldNat (cfg.baseCfg.bankSize / 2) (hd.wNl, gtRng) (fun x pu =>
    Acorn.Cslu.initBalancedCol ops x.1 cfg.baseCfg.bankSize (cfg.baseCfg.bankSize / 2 + pu)
      actCount Acorn.Cslu.defaultWnlScale x.2) = p
  rcases p with ⟨wNl', r1⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem csluInit_raw_fields (ops : Acorn.Cslu.CsluOps) (w : WireInterface)
    (cfg : Acorn.Cslu.Config) (seed : UInt64) :
    let s := Acorn.Cslu.CsluState.initialWith ops w cfg seed
    let baseSt := AgentState.initialWith (Acorn.Cslu.r2a2OpsFor ops cfg) w cfg.baseCfg
      (seed ^^^ 0xbf58476d1ce4e5b9)
    s.cfg = cfg ∧ s.stepCount = 0 ∧
    s.actRng = Rng.Xoshiro256.seed (seed ^^^ 0x9e3779b97f4a7c15) ∧
    s.sigmaR = .zero ∧ s.prev = none ∧ s.gtAccrualP0 = .zero ∧ s.gtAccrualP1 = .zero ∧
    s.sparse.valB = baseSt.sparse.valB ∧ s.sparse.gateB = baseSt.sparse.gateB ∧
    s.sparse.vSp = baseSt.sparse.vSp ∧
    s.head.wLin = baseSt.head.wLin ∧ s.head.wBias = baseSt.head.wBias ∧
    s.head.betaBias = baseSt.head.betaBias ∧
    s.head.hBias = baseSt.head.hBias ∧ s.head.vBias = baseSt.head.vBias ∧
    s.mem = Acorn.Cslu.initRecState cfg ∧
    s.cross = (Acorn.Cslu.initCrossExtra ops cfg baseSt.rng).1 ∧
    (∃ r1 : Rng.Xoshiro256,
      s.head = (Acorn.Cslu.initPool1WNl ops baseSt.head cfg w.iface.maxActions.word.toNat r1).1) ∧
    (∃ r2 : Rng.Xoshiro256,
      s.memHead = (Acorn.Cslu.initMemReadout ops cfg w.iface.maxActions.word.toNat r2).1) := by
  unfold Acorn.Cslu.CsluState.initialWith Acorn.Cslu.initPool1ValW; dsimp only
  generalize hCrE : Acorn.Cslu.initCrossExtra ops cfg _ = pCr
  rcases pCr with ⟨cr, r1⟩
  have hP1 := initPool1WNl_other_fields ops
    (AgentState.initialWith (Acorn.Cslu.r2a2OpsFor ops cfg) w cfg.baseCfg
      (seed ^^^ 0xbf58476d1ce4e5b9)).head cfg w.iface.maxActions.word.toNat r1
  generalize hP1E : Acorn.Cslu.initPool1WNl ops
    (AgentState.initialWith (Acorn.Cslu.r2a2OpsFor ops cfg) w cfg.baseCfg
      (seed ^^^ 0xbf58476d1ce4e5b9)).head cfg w.iface.maxActions.word.toNat r1 = pHd
  rw [hP1E] at hP1
  rcases pHd with ⟨hd1, r2⟩
  generalize hMhE : Acorn.Cslu.initMemReadout ops cfg w.iface.maxActions.word.toNat r2 = pMh
  rcases pMh with ⟨mh, r3⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hP1.1, hP1.2.1, hP1.2.2.1, hP1.2.2.2.1, hP1.2.2.2.2, rfl,
    rfl, ⟨r1, by rw [hP1E]⟩, ⟨r2, by rw [hMhE]⟩⟩

theorem csluInit_rec_eSizes (w : WireInterface) (seed : UInt64) :
    (Acorn.Cslu.csluWireFactory.init w seed).mem.traces.eBg.size = 16 ∧
    (Acorn.Cslu.csluWireFactory.init w seed).mem.traces.eBv.size = 16 := by
  rw [Acorn.Cslu.csluWireFactory_init_eq]
  have hMem := (csluInit_raw_fields Acorn.Cslu.defaultCsluOps w
    (Acorn.Cslu.Config.forWire w) seed).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hM : (Acorn.Cslu.Config.forWire w).memUnits = 16 := rfl
  change (Acorn.Cslu.CsluState.initialWith Acorn.Cslu.defaultCsluOps w
    (Acorn.Cslu.Config.forWire w) seed).mem.traces.eBg.size = 16 ∧
    (Acorn.Cslu.CsluState.initialWith Acorn.Cslu.defaultCsluOps w
      (Acorn.Cslu.Config.forWire w) seed).mem.traces.eBv.size = 16
  rw [hMem]; unfold Acorn.Cslu.initRecState; dsimp only; rw [hM]
  exact ⟨Array.size_replicate, Array.size_replicate⟩

private theorem updateBetaOp_r2a2OpsFor_eq (cfg : Acorn.Cslu.Config) (bcfg : Config)
    (blk : Block) (b db : Binary32) :
    updateBetaOp (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) bcfg blk b db =
      updateBetaOp defaultR2A2CapOps bcfg blk b db := rfl

theorem applyRewNorm_r2a2OpsFor_eq (cfg : Acorn.Cslu.Config) (bcfg : Config)
    (sigmaR rew : Binary32) :
    applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) bcfg sigmaR rew =
      applyRewNorm defaultR2A2CapOps bcfg sigmaR rew := rfl

theorem computeDb_r2a2OpsFor_eq (cfg : Acorn.Cslu.Config) (bcfg : Config)
    (td x hOld vOld : Binary32) :
    computeDb (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) bcfg td x hOld vOld =
      computeDb defaultR2A2CapOps bcfg td x hOld vOld := rfl

theorem admitCsluOp_default_eq (x : Binary32) :
    Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps x = admit32 x := rfl

theorem csluForWire_baseCfg (w : WireInterface) :
    (Acorn.Cslu.Config.forWire w).baseCfg = Config.forWire w := rfl

theorem csluInit_fields (w : WireInterface) (seed : UInt64) :
    let s0 := Acorn.Cslu.csluWireFactory.init w seed
    s0.cfg = Acorn.Cslu.Config.forWire w ∧
    s0.stepCount = 0 ∧
    s0.actRng = Rng.Xoshiro256.seed (seed ^^^ 0x9e3779b97f4a7c15) ∧
    s0.sigmaR = .zero ∧
    s0.prev = none ∧
    s0.gtAccrualP0 = .zero ∧
    s0.gtAccrualP1 = .zero ∧
    (∀ a, getB32 s0.head.wBias a = .zero) ∧
    (∀ a, getB32 s0.head.hBias a = .zero) ∧
    (∀ a, getB32 s0.head.vBias a = .zero) ∧
    (∀ a, a < w.iface.maxActions.word.toNat →
      getB32 s0.head.betaBias a = r2a2BetaBiasInitConst) ∧
    (∀ i, getB32 s0.mem.params.bv i = .zero) ∧
    (∀ i, i < 16 → getB32 s0.mem.params.bg i = Acorn.Cslu.initBgForUnit i) ∧
    (∀ i, getB32 s0.mem.dyn.hCur i = .zero) ∧
    (∀ i, getB32 s0.mem.traces.eBg i = .zero) ∧
    (∀ i, getB32 s0.mem.traces.vBg i = .zero) ∧
    (∀ idx, (getB32 s0.memHead.wMem idx).Finite ∧
      |numerical32 (getB32 s0.memHead.wMem idx)| ≤ 18 / 100) ∧
    CsluZeroObsInv w s0 := by
  dsimp only
  have hWf := Acorn.Cslu.csluWireInit_wellFormed w seed
  rw [Acorn.Cslu.csluWireFactory_init_eq] at hWf ⊢
  set s0 := Acorn.Cslu.CsluState.initial w (Acorn.Cslu.Config.forWire w) seed
  have hArrFin : ∀ (arr : Array Binary32),
      ArrayAll (fun x : Binary32 => x.Finite) arr →
      ∀ i, (getB32 arr i).Finite := fun arr hAll i => by
    unfold getB32; split
    · exact hAll i ‹_›
    · exact AcornVerif.Intent.CsluImplementation.Internal.zero32_finite
  have hActPos : 1 ≤ w.iface.maxActions.word.toNat := w.iface.maxActions.positive
  have hActLe : w.iface.maxActions.word.toNat ≤ 4096 := w.actionsBounded
  have hCfgM : (Acorn.Cslu.Config.forWire w).memUnits = 16 := rfl
  have hCfgB : (Acorn.Cslu.Config.forWire w).baseCfg.bankSize = 64 := rfl
  have hCfgO : (Acorn.Cslu.Config.forWire w).baseCfg.obsDim = 64 := rfl
  have hCfgK : (Acorn.Cslu.Config.forWire w).sparseFanIn = 16 := rfl
  have hRaw := csluInit_raw_fields Acorn.Cslu.defaultCsluOps w (Acorn.Cslu.Config.forWire w) seed
  have hBase := agentState_init_zero_fields
    (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)) w
    (Acorn.Cslu.Config.forWire w).baseCfg (seed ^^^ 0xbf58476d1ce4e5b9)
  have hS0Mem : s0.mem = Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w) :=
    hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hBgAt : ∀ i, i < 16 →
      getB32 (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).params.bg i =
        Acorn.Cslu.initBgForUnit i := by
    unfold Acorn.Cslu.initRecState foldNat
    rw [hCfgM]
    have hLoop : ∀ rem start (acc : Array Binary32), start + rem = 16 → acc.size = start →
        (∀ j, j < start → getB32 acc j = Acorn.Cslu.initBgForUnit j) →
        ∀ i, i < 16 → getB32 (foldNatRec rem start acc fun a u =>
          a.push (Acorn.Cslu.initBgForUnit u)) i = Acorn.Cslu.initBgForUnit i := by
      intro rem; induction rem with
      | zero => intro start _ hSum _ hPre i hi; exact hPre i (by omega)
      | succ rem ih =>
        intro start acc hSum hSz hPre i hi
        unfold foldNatRec; dsimp only
        refine ih (start + 1) (acc.push (Acorn.Cslu.initBgForUnit start)) (by omega)
          (by rw [Array.size_push, hSz]) (fun j hj => ?_) i hi
        by_cases hJ : j < start
        · unfold getB32
          have hP : j < (acc.push (Acorn.Cslu.initBgForUnit start)).size := by
            rw [Array.size_push, hSz]; omega
          rw [dite_eq_left hP, Array.getElem_push_lt (by omega)]
          have hp := hPre j hJ; unfold getB32 at hp; rwa [dite_eq_left (by omega)] at hp
        · have hEq : j = start := by omega
          rw [hEq]; unfold getB32
          have hP : start < (acc.push (Acorn.Cslu.initBgForUnit start)).size := by
            rw [Array.size_push, hSz]; omega
          rw [dite_eq_left hP]
          have hEqP := Array.getElem_push_eq (xs := acc) (x := Acorn.Cslu.initBgForUnit start)
          simpa only [hSz] using hEqP
    exact hLoop 16 0 (Array.mkEmpty 16) rfl rfl (fun _ h => absurd h (Nat.not_lt_zero _))
  have hGateEven : ∀ pu i, i < 16 → i % 2 = 0 →
      getB32 s0.cross.gateWMem (pu * 16 + i) = .zero := by
    have hCE : ∀ (rng : Rng.Xoshiro256) (pu i : Nat), i < 16 → i % 2 = 0 →
        getB32 (Acorn.Cslu.initCrossExtra Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire w) rng).1.gateWMem (pu * 16 + i) = .zero := by
      intro rng
      unfold Acorn.Cslu.initCrossExtra foldNat
      dsimp only
      rw [hCfgM, hCfgB]
      have hLoop : ∀ rem start (acc : Array Binary32) (r : Rng.Xoshiro256),
          acc.size = start →
          (∀ idx, idx % 16 % 2 = 0 → getB32 acc idx = .zero) →
          ∀ idx, idx % 16 % 2 = 0 →
            getB32 (foldNatRec rem start (acc, r) fun (a, r) idx =>
              if idx % 16 % 2 == 1 then
                let (wt, r1) := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps
                  Acorn.Cslu.defaultGwScale r
                (a.push wt, r1)
              else (a.push .zero, r)).1 idx = .zero := by
        intro rem; induction rem with
        | zero => intro _ _ _ _ hA idx hIdx; exact hA idx hIdx
        | succ rem ih =>
          intro start acc r hSz hA idx hIdx
          unfold foldNatRec; dsimp only
          by_cases hOdd : (start % 16 % 2 == 1) = true
          · rw [ite_eq_left hOdd]
            set wt := (Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps
              Acorn.Cslu.defaultGwScale r).1
            refine ih (start + 1) (acc.push wt) _ (by rw [Array.size_push, hSz])
              (fun k hk => ?_) idx hIdx
            have hKNe : k ≠ start := fun hE => by
              subst hE; rw [hk] at hOdd; exact Bool.noConfusion hOdd
            unfold getB32
            by_cases hKLt : k < acc.size
            · have hP : k < (acc.push wt).size := by rw [Array.size_push]; omega
              rw [dite_eq_left hP, Array.getElem_push_lt hKLt]
              have hk' := hA k hk; unfold getB32 at hk'; rwa [dite_eq_left hKLt] at hk'
            · have hNP : ¬ k < (acc.push wt).size := by rw [Array.size_push, hSz]; omega
              rw [dite_eq_right hNP]
          · rw [ite_eq_right hOdd]
            refine ih (start + 1) _ _ (by rw [Array.size_push, hSz]) (fun k hk => ?_) idx hIdx
            unfold getB32
            by_cases hKLt : k < acc.size
            · have hP : k < (acc.push .zero).size := by rw [Array.size_push]; omega
              rw [dite_eq_left hP, Array.getElem_push_lt hKLt]
              have hk' := hA k hk; unfold getB32 at hk'; rwa [dite_eq_left hKLt] at hk'
            · by_cases hKE : k = acc.size
              · subst hKE
                have hP : acc.size < (acc.push .zero).size := by rw [Array.size_push]; omega
                rw [dite_eq_left hP, Array.getElem_push_eq]
              · have hNP : ¬ k < (acc.push .zero).size := by rw [Array.size_push]; omega
                rw [dite_eq_right hNP]
      intro pu i hi hEven
      have hMod : (pu * 16 + i) % 16 % 2 = 0 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]; exact hEven
      exact hLoop (64 / 2 * 16) 0 (Array.mkEmpty (64 / 2 * 16)) rng rfl
        (fun idx _ => by unfold getB32; simp) (pu * 16 + i) hMod
    have hCr : s0.cross = (Acorn.Cslu.initCrossExtra Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) _).1 :=
      hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    intro pu i hi hEven
    rw [hCr]; exact hCE _ pu i hi hEven
  have hWMemProps : (∀ idx, (getB32 s0.memHead.wMem idx).Finite ∧
      |numerical32 (getB32 s0.memHead.wMem idx)| ≤ 18 / 100) ∧
      (∀ a i, i < 16 → i % 2 = 1 → getB32 s0.memHead.wMem (a * 16 + i) = .zero) := by
    have hMR : ∀ (rng : Rng.Xoshiro256),
        let wm := (Acorn.Cslu.initMemReadout Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire w) w.iface.maxActions.word.toNat rng).1.wMem
        (∀ idx, (getB32 wm idx).Finite ∧ |numerical32 (getB32 wm idx)| ≤ 18 / 100) ∧
        (∀ a i, i < 16 → i % 2 = 1 → getB32 wm (a * 16 + i) = .zero) := by
      intro rng
      unfold Acorn.Cslu.initMemReadout foldNat
      rw [hCfgM]
      have hLoop : ∀ rem start (arr : Array Binary32) (r : Rng.Xoshiro256),
          start + rem = 16 → arr.size = w.iface.maxActions.word.toNat * 16 →
          (∀ idx, (getB32 arr idx).Finite ∧ |numerical32 (getB32 arr idx)| ≤ 18 / 100) →
          (∀ a i, i < 16 → i % 2 = 1 → getB32 arr (a * 16 + i) = .zero) →
          let out := (foldNatRec rem start (arr, r) fun (arr, r) i =>
            if i % 2 == 0 then
              Acorn.Cslu.initBalancedCol Acorn.Cslu.defaultCsluOps arr 16 i
                w.iface.maxActions.word.toNat Acorn.Cslu.defaultWmScale r
            else (arr, r)).1
          (∀ idx, (getB32 out idx).Finite ∧ |numerical32 (getB32 out idx)| ≤ 18 / 100) ∧
          (∀ a i, i < 16 → i % 2 = 1 → getB32 out (a * 16 + i) = .zero) := by
        intro rem; induction rem with
        | zero => intro _ _ _ _ _ hB hO; exact ⟨hB, hO⟩
        | succ rem ih =>
          intro start arr r hSum hSz hB hO
          unfold foldNatRec; dsimp only
          by_cases hEv : (start % 2 == 0) = true
          · rw [ite_eq_left hEv]
            have hCol := initBalancedCol_bound_aux arr 16 start w.iface.maxActions.word.toNat
              hActPos hActLe (by omega) hSz hB r
            refine ih (start + 1) _ _ (by omega) hCol.1 hCol.2.1 fun a i hi hOdd => ?_
            have hNe : i ≠ start := fun hE => by
              rw [hE] at hOdd; rw [hOdd] at hEv; exact Bool.noConfusion hEv
            exact (hCol.2.2 a i hi hNe).trans (hO a i hi hOdd)
          · rw [ite_eq_right hEv]
            exact ih (start + 1) arr r (by omega) hSz hB hO
      exact hLoop 16 0 (Array.replicate (w.iface.maxActions.word.toNat * 16) .zero) rng rfl
        Array.size_replicate
        (fun idx => by
          rw [getB32_replicate_zero]
          exact ⟨by decide, by
            rw [AcornVerif.Intent.CsluImplementation.Internal.zero32_val, abs_zero]; norm_num⟩)
        (fun a i _ _ => getB32_replicate_zero _ _)
    obtain ⟨r2, hMh⟩ := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hMh' : s0.memHead = (Acorn.Cslu.initMemReadout Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) w.iface.maxActions.word.toNat r2).1 := hMh
    rw [hMh']; exact hMR r2
  have hWNlProps : (∀ a u, u < 32 → getB32 s0.head.wNl (a * 64 + u) = .zero) ∧
      (∀ idx, (getB32 s0.head.wNl idx).Finite ∧ |numerical32 (getB32 s0.head.wNl idx)| ≤ 512) := by
    have hWnlSc : Acorn.Cslu.defaultWnlScale.Finite ∧
        0 ≤ numerical32 Acorn.Cslu.defaultWnlScale ∧
        numerical32 Acorn.Cslu.defaultWnlScale ≤ 1 := by
      have hV : numerical32 Acorn.Cslu.defaultWnlScale = 16608596 / 268435456 := by
        change (1 : ℚ) * 16608596 * (2 : ℚ) ^ (-28 : Int) = 16608596 / 268435456; norm_num
      exact ⟨by decide, by rw [hV]; norm_num, by rw [hV]; norm_num⟩
    have hP1 : ∀ (hd : ReadoutParams) (rng : Rng.Xoshiro256),
        hd.wNl.size = w.iface.maxActions.word.toNat * 64 →
        (∀ a u, u < 32 → getB32 hd.wNl (a * 64 + u) = .zero) →
        (∀ idx, (getB32 hd.wNl idx).Finite ∧ |numerical32 (getB32 hd.wNl idx)| ≤ 512) →
        let out := (Acorn.Cslu.initPool1WNl Acorn.Cslu.defaultCsluOps hd
          (Acorn.Cslu.Config.forWire w) w.iface.maxActions.word.toNat rng).1.wNl
        (∀ a u, u < 32 → getB32 out (a * 64 + u) = .zero) ∧
        (∀ idx, (getB32 out idx).Finite ∧ |numerical32 (getB32 out idx)| ≤ 512) := by
      intro hd rng hSz0 hZ hB0
      unfold Acorn.Cslu.initPool1WNl foldNat
      dsimp only
      rw [hCfgB, show (64 / 2 : Nat) = 32 from rfl]
      have hLoop : ∀ rem start (arr : Array Binary32) (r : Rng.Xoshiro256),
          start + rem = 32 → arr.size = w.iface.maxActions.word.toNat * 64 →
          (∀ a u, u < 32 → getB32 arr (a * 64 + u) = .zero) →
          (∀ idx, (getB32 arr idx).Finite ∧ |numerical32 (getB32 arr idx)| ≤ 512) →
          let out := (foldNatRec rem start (arr, r) fun (arr, r) pu =>
            Acorn.Cslu.initBalancedCol Acorn.Cslu.defaultCsluOps arr 64 (32 + pu)
              w.iface.maxActions.word.toNat Acorn.Cslu.defaultWnlScale r).1
          (∀ a u, u < 32 → getB32 out (a * 64 + u) = .zero) ∧
          (∀ idx, (getB32 out idx).Finite ∧ |numerical32 (getB32 out idx)| ≤ 512) := by
        intro rem; induction rem with
        | zero => intro _ _ _ _ _ hA hB; exact ⟨hA, hB⟩
        | succ rem ih =>
          intro start arr r hSum hSz hA hB
          unfold foldNatRec; dsimp only
          have hG := initBalancedCol_bound_gen arr 64 (32 + start) w.iface.maxActions.word.toNat
            Acorn.Cslu.defaultWnlScale hActPos hActLe (by omega) hSz
            hWnlSc.1 hWnlSc.2.1 hWnlSc.2.2 hB r
          refine ih (start + 1) _ _ (by omega) hG.1 (fun a u hu => ?_) hG.2
          have hColKeep : ∀ (m : Array Binary32) (col : Nat) (hC : 32 ≤ col) (hCLt : col < 64)
              (hCEq : getB32 m (a * 64 + u) = .zero) (rr : Rng.Xoshiro256),
              getB32 (Acorn.Cslu.initBalancedCol Acorn.Cslu.defaultCsluOps m 64 col
                w.iface.maxActions.word.toNat Acorn.Cslu.defaultWnlScale rr).1
                (a * 64 + u) = .zero := by
            intro m col hC hCLt hCEq rr
            unfold Acorn.Cslu.initBalancedCol foldNat; dsimp only
            have hL1 : ∀ n1 s1 (ar : Array Binary32) (s64 : Binary64) (r1 : Rng.Xoshiro256),
                getB32 ar (a * 64 + u) = .zero →
                getB32 (foldNatRec n1 s1 (ar, s64, r1) fun (ar, s64, r1) k =>
                  let (v, r2) := Acorn.Cslu.unifWeight Acorn.Cslu.defaultCsluOps
                    Acorn.Cslu.defaultWnlScale r1
                  (setB32 ar (k * 64 + col) v, s64.add (Conversion.widen v), r2)).1
                  (a * 64 + u) = .zero := by
              intro n1; induction n1 with
              | zero => intro _ _ _ _ h; exact h
              | succ n1 ih1 =>
                intro s1 ar s64 r1 h; unfold foldNatRec; dsimp only
                apply ih1 (s1 + 1)
                have hNe : a * 64 + u ≠ s1 * 64 + col := by omega
                rw [getB32_setB32_ne _ _ _ _ hNe]; exact h
            have hL2 : ∀ n2 s2 (ar : Array Binary32) (m64 : Binary64),
                getB32 ar (a * 64 + u) = .zero →
                getB32 (foldNatRec n2 s2 ar fun ar k =>
                  let idx := k * 64 + col
                  setB32 ar idx (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                    (Conversion.narrow ((Conversion.widen (getB32 ar idx)).sub m64))))
                  (a * 64 + u) = .zero := by
              intro n2; induction n2 with
              | zero => intro _ _ _ h; exact h
              | succ n2 ih2 =>
                intro s2 ar m64 h; unfold foldNatRec; dsimp only
                apply ih2 (s2 + 1)
                have hNe : a * 64 + u ≠ s2 * 64 + col := by omega
                rw [getB32_setB32_ne _ _ _ _ hNe]; exact h
            exact hL2 _ 0 _ _ (hL1 _ 0 m _ rr hCEq)
          exact hColKeep arr (32 + start) (by omega) (by omega) (hA a u hu) r
      exact hLoop 32 0 hd.wNl rng rfl hSz0 hZ hB0
    obtain ⟨r1, hHd⟩ := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hHd' : s0.head = (Acorn.Cslu.initPool1WNl Acorn.Cslu.defaultCsluOps
        (AgentState.initialWith (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire w)) w (Acorn.Cslu.Config.forWire w).baseCfg
          (seed ^^^ 0xbf58476d1ce4e5b9)).head (Acorn.Cslu.Config.forWire w)
        w.iface.maxActions.word.toNat r1).1 := hHd
    have hWNl0 : (AgentState.initialWith (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w)) w (Acorn.Cslu.Config.forWire w).baseCfg
        (seed ^^^ 0xbf58476d1ce4e5b9)).head.wNl =
        Array.replicate (w.iface.maxActions.word.toNat * 64) .zero :=
      hBase.2.2.2.2.1.trans (by rw [hCfgB])
    rw [hHd']
    exact hP1 _ r1 (by rw [hWNl0, Array.size_replicate])
      (fun a u _ => by rw [hWNl0]; exact getB32_replicate_zero _ _)
      (fun idx => by
        rw [hWNl0, getB32_replicate_zero]
        exact ⟨by decide, by
          rw [AcornVerif.Intent.CsluImplementation.Internal.zero32_val, abs_zero]; norm_num⟩)
  have hBetaBias : ∀ a, a < w.iface.maxActions.word.toNat →
      getB32 s0.head.betaBias a = r2a2BetaBiasInitConst := fun a ha => by
    have hHeadBb : s0.head.betaBias = Array.replicate w.iface.maxActions.word.toNat
        (updateBetaOp
          (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w))
          (Acorn.Cslu.Config.forWire w).baseCfg .bias
          (Portable.ln (Acorn.Cslu.Config.forWire w).baseCfg.alphaInitBias) .zero) :=
      hRaw.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hBase.2.2.2.2.2.2.1
    rw [hHeadBb, getB32_replicate_lt _ a _ ha, updateBetaOp_r2a2OpsFor_eq, csluForWire_baseCfg]
    exact r2a2_updateBeta_biasInit_zero w
  have hS0ZeroFields :
      s0.sparse.valB = Array.replicate 64 .zero ∧
      s0.sparse.gateB = Array.replicate 64 .zero ∧
      s0.sparse.vSp = Array.replicate 64 .zero ∧
      s0.head.wLin = Array.replicate (w.iface.maxActions.word.toNat * 64) .zero ∧
      s0.head.wBias = Array.replicate w.iface.maxActions.word.toNat .zero ∧
      s0.head.hBias = Array.replicate w.iface.maxActions.word.toNat .zero ∧
      s0.head.vBias = Array.replicate w.iface.maxActions.word.toNat .zero ∧
      s0.mem.params.bv = Array.replicate 16 .zero ∧
      s0.mem.dyn.hCur = Array.replicate 16 .zero ∧
      s0.mem.traces.eBg = Array.replicate 16 .zero ∧
      s0.mem.traces.vBg = Array.replicate 16 .zero ∧
      s0.mem.traces.vBv = Array.replicate 16 .zero ∧
      s0.mem.traces.vWg = Array.replicate (16 * 16) .zero ∧
      s0.mem.traces.vWv = Array.replicate (16 * 16) .zero ∧
      s0.mem.traces.eWg = Array.replicate (16 * 16) .zero ∧
      s0.mem.traces.eWv = Array.replicate (16 * 16) .zero ∧
      s0.mem.params.wg = Array.replicate (16 * 16) .zero ∧
      s0.mem.params.wv = Array.replicate (16 * 16) .zero := by
    have hRecZero :
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).params.bv =
          Array.replicate 16 .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).dyn.hCur =
          Array.replicate 16 .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).traces.eBg =
          Array.replicate 16 .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).traces.vBg =
          Array.replicate 16 .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).traces.vBv =
          Array.replicate 16 .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).traces.vWg =
          Array.replicate (16 * 16) .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).traces.vWv =
          Array.replicate (16 * 16) .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).traces.eWg =
          Array.replicate (16 * 16) .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).traces.eWv =
          Array.replicate (16 * 16) .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).params.wg =
          Array.replicate (16 * 16) .zero ∧
        (Acorn.Cslu.initRecState (Acorn.Cslu.Config.forWire w)).params.wv =
          Array.replicate (16 * 16) .zero := by
      unfold Acorn.Cslu.initRecState; dsimp only
      rw [hCfgM, hCfgK]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨hRaw.2.2.2.2.2.2.2.1.trans (hBase.1.trans (by rw [hCfgB])),
      hRaw.2.2.2.2.2.2.2.2.1.trans (hBase.2.1.trans (by rw [hCfgB])),
      hRaw.2.2.2.2.2.2.2.2.2.1.trans (hBase.2.2.1.trans (by rw [hCfgB])),
      hRaw.2.2.2.2.2.2.2.2.2.2.1.trans (hBase.2.2.2.1.trans (by rw [hCfgO])),
      hRaw.2.2.2.2.2.2.2.2.2.2.2.1.trans hBase.2.2.2.2.2.1,
      hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hBase.2.2.2.2.2.2.2.1,
      hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hBase.2.2.2.2.2.2.2.2,
      by rw [hS0Mem]; exact hRecZero.1,
      by rw [hS0Mem]; exact hRecZero.2.1,
      by rw [hS0Mem]; exact hRecZero.2.2.1,
      by rw [hS0Mem]; exact hRecZero.2.2.2.1,
      by rw [hS0Mem]; exact hRecZero.2.2.2.2.1,
      by rw [hS0Mem]; exact hRecZero.2.2.2.2.2.1,
      by rw [hS0Mem]; exact hRecZero.2.2.2.2.2.2.1,
      by rw [hS0Mem]; exact hRecZero.2.2.2.2.2.2.2.1,
      by rw [hS0Mem]; exact hRecZero.2.2.2.2.2.2.2.2.1,
      by rw [hS0Mem]; exact hRecZero.2.2.2.2.2.2.2.2.2.1,
      by rw [hS0Mem]; exact hRecZero.2.2.2.2.2.2.2.2.2.2⟩
  have hInv : CsluZeroObsInv w s0 :=
    { cfg_eq := hRaw.1
      gtP0_zero := hRaw.2.2.2.2.2.1
      gtP1_zero := hRaw.2.2.2.2.2.2.1
      valB_zero := fun u => by
        rw [hS0ZeroFields.1, getB32_replicate_zero]; exact isZero32_zero
      gateB_zero := fun u => by
        rw [hS0ZeroFields.2.1, getB32_replicate_zero]; exact isZero32_zero
      vSp_zero := fun u => by
        rw [hS0ZeroFields.2.2.1, getB32_replicate_zero]; exact isZero32_zero
      wLin_zero := fun i => by
        rw [hS0ZeroFields.2.2.2.1, getB32_replicate_zero]; exact isZero32_zero
      wNl_pool0_zero := fun a u hu => by rw [hWNlProps.1 a u hu]; exact isZero32_zero
      wNl_finite := fun i => (hWNlProps.2 i).1
      wNl_bound := fun i => (hWNlProps.2 i).2
      wBias_size := hWf.headWf.wBiasSize
      betaBias_size := hWf.headWf.betaBiasSize
      hBias_size := hWf.headWf.hBiasSize
      vBias_size := hWf.headWf.vBiasSize
      betaLin_size := hWf.headWf.betaLinSize
      betaNl_size := hWf.headWf.betaNlSize
      betaMem_size := hWf.memHeadWf.betaMemSize
      wMem_size := hWf.memHeadWf.wMemSize
      wMem_finite := fun i => (hWMemProps.1 i).1
      wMem_bound := fun i => (hWMemProps.1 i).2.trans (by norm_num)
      gateWMem_finite := hArrFin _ hWf.crossWf.gateWMemFinite
      gateWMem_even_zero := fun pu i hi hEv => by rw [hGateEven pu i hi hEv]; exact isZero32_zero
      wMem_odd_zero := fun a i hi hOdd => by rw [hWMemProps.2 a i hi hOdd]; exact isZero32_zero
      bv_size := hWf.recWf.bvSize
      bg_size := hWf.recWf.bgSize
      wg_size := hWf.recWf.wgSize
      wv_size := hWf.recWf.wvSize
      vBg_size := hWf.recWf.vBgSize
      vBv_size := hWf.recWf.vBvSize
      vWg_size := hWf.recWf.vWgSize
      vWv_size := hWf.recWf.vWvSize
      bv_odd_zero := fun i _ => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.1, getB32_replicate_zero]; exact isZero32_zero
      hCur_odd_zero := fun i _ => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.1, getB32_replicate_zero]; exact isZero32_zero
      hCur_finite := fun i => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.1, getB32_replicate_zero]
        exact AcornVerif.Intent.CsluImplementation.Internal.zero32_finite
      vBg_odd_zero := fun i _ => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.2.1, getB32_replicate_zero]; exact isZero32_zero
      vBv_odd_zero := fun i _ => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.2.2.1, getB32_replicate_zero]; exact isZero32_zero
      vWg_zero := fun idx => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.2.2.2.1, getB32_replicate_zero]; exact isZero32_zero
      vWv_zero := fun idx => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.2.2.2.2.1, getB32_replicate_zero]; exact isZero32_zero
      eWg_zero := fun idx => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, getB32_replicate_zero]; exact isZero32_zero
      eWv_zero := fun idx => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, getB32_replicate_zero]
        exact isZero32_zero
      wg_zero := fun idx => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, getB32_replicate_zero]
        exact isZero32_zero
      wv_zero := fun idx => by
        rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, getB32_replicate_zero]
        exact isZero32_zero
      prev_inv := fun _ h => by
        have hNone : s0.prev = none := hRaw.2.2.2.2.1
        rw [hNone] at h; cases h }
  exact ⟨hRaw.1, hRaw.2.1, hRaw.2.2.1, hRaw.2.2.2.1, hRaw.2.2.2.2.1,
    hRaw.2.2.2.2.2.1, hRaw.2.2.2.2.2.2.1,
    fun a => by rw [hS0ZeroFields.2.2.2.2.1]; exact getB32_replicate_zero _ a,
    fun a => by rw [hS0ZeroFields.2.2.2.2.2.1]; exact getB32_replicate_zero _ a,
    fun a => by rw [hS0ZeroFields.2.2.2.2.2.2.1]; exact getB32_replicate_zero _ a,
    hBetaBias,
    fun i => by rw [hS0ZeroFields.2.2.2.2.2.2.2.1]; exact getB32_replicate_zero _ i,
    fun i hi => by rw [hS0Mem]; exact hBgAt i hi,
    fun i => by rw [hS0ZeroFields.2.2.2.2.2.2.2.2.1]; exact getB32_replicate_zero _ i,
    fun i => by rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.1]; exact getB32_replicate_zero _ i,
    fun i => by rw [hS0ZeroFields.2.2.2.2.2.2.2.2.2.2.1]; exact getB32_replicate_zero _ i,
    hWMemProps.1,
    hInv⟩

end AcornVerif.V2.CsluBridge
