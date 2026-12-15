module

public import AcornVerif.V2.CsluBridgePart2

import AcornContractsVerif.CurrentRounding

@[expose] public section

namespace AcornVerif.V2.CsluBridge

open AcornVerif.V2.AgentV2Frame2

open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.CurrentDivision AcornVerif.PortableErrorBase AcornVerif.PortableActivationError

private theorem updatePool0Backprop_zeroObs (w : WireInterface)
    (curSp : SparseParams) (prevObs : Array Binary32)
    (u : Nat) (stepP stepQ vSp' : Binary32)
    (h1 : ∀ k, IsZero32 (getB32 curSp.valB k))
    (h2 : ∀ k, IsZero32 (getB32 curSp.gateB k))
    (h3 : ∀ k, IsZero32 (getB32 curSp.vSp k))
    (hStepP : IsZero32 stepP) (hStepQ : IsZero32 stepQ) (hVSp : IsZero32 vSp') :
    let out := (Acorn.Cslu.updatePool0BackpropCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) curSp prevObs u stepP stepQ vSp').val
    (∀ k, IsZero32 (getB32 out.valB k)) ∧
    (∀ k, IsZero32 (getB32 out.gateB k)) ∧
    (∀ k, IsZero32 (getB32 out.vSp k)) := by
  have hSet0 : ∀ (arr : Array Binary32) (idx : Nat) (v : Binary32),
      (∀ k, IsZero32 (getB32 arr k)) → IsZero32 v →
      ∀ k, IsZero32 (getB32 (setB32 arr idx v) k) := fun arr idx v hA hv k => by
    by_cases hE : k = idx
    · subst hE; by_cases hLt : k < arr.size
      · rw [getB32_setB32_eq arr k v hLt]; exact hv
      · unfold setB32; rw [dite_eq_right hLt]; exact hA k
    · rw [getB32_setB32_ne arr idx k v hE]; exact hA k
  unfold Acorn.Cslu.updatePool0BackpropCosted
  simp only [costedBind_val, CostedWith.op_val]
  exact ⟨hSet0 _ _ _ h1 (clampParam32_isZero w .weight (add32_zero_isZero (h1 u) hStepP)),
    hSet0 _ _ _ h2 (clampParam32_isZero w .weight (add32_zero_isZero (h2 u) hStepQ)),
    hSet0 _ _ _ h3 hVSp⟩

theorem updateBankBackprop_zeroObs (w : WireInterface)
    (cfg : Acorn.Cslu.Config) (hCfg : cfg = Acorn.Cslu.Config.forWire w)
    (sp : SparseParams) (cr : Acorn.Cslu.CrossExtra) (wNl : Array Binary32)
    (pr : Acorn.Cslu.CsluPrevRecord w.iface.maxActions.word.toNat) (td : Binary32)
    (hTdF : td.Finite)
    (hValB : ∀ u, IsZero32 (getB32 sp.valB u))
    (hGateB : ∀ u, IsZero32 (getB32 sp.gateB u))
    (hVSp : ∀ u, IsZero32 (getB32 sp.vSp u))
    (hGwF : ∀ i, (getB32 cr.gateWMem i).Finite)
    (hGwEv : ∀ pu i, i < 16 → i % 2 = 0 → IsZero32 (getB32 cr.gateWMem (pu * 16 + i)))
    (hWNlP0 : ∀ a u, u < 32 → IsZero32 (getB32 wNl (a * 64 + u)))
    (hPrP : ∀ u, IsZero32 (getB32 pr.base.pPre u))
    (hPrQ : ∀ u, IsZero32 (getB32 pr.base.qPre u))
    (hPrHF : ∀ i, (getB32 pr.prevH i).Finite) :
    let out := (Acorn.Cslu.updateBankBackpropCosted Acorn.Cslu.defaultCsluOps cfg
      sp cr wNl pr td).val
    (∀ u, IsZero32 (getB32 out.1.valB u)) ∧
    (∀ u, IsZero32 (getB32 out.1.gateB u)) ∧
    (∀ u, IsZero32 (getB32 out.1.vSp u)) ∧
    (∀ i, (getB32 out.2.gateWMem i).Finite) ∧
    (∀ pu i, i < 16 → i % 2 = 0 → IsZero32 (getB32 out.2.gateWMem (pu * 16 + i))) := by
  unfold Acorn.Cslu.updateBankBackpropCosted foldNatCosted
  dsimp only
  have hBank64 : (Acorn.Cslu.Config.forWire w).baseCfg.bankSize = 64 := rfl
  rw [hCfg, hBank64, show (64 / 2 : Nat) = 32 from rfl]
  set spLr := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
    ((Acorn.Cslu.Config.forWire w).baseCfg.etaSparse.div
      (Binary32.ofUInt64 (max 1 (Acorn.Cslu.Config.forWire w).baseCfg.fanIn).toUInt64))
  have hSpLrF : spLr.Finite := AcornVerif.Intent.R2A2CapImplementation.admit32_finite _
  have hRec : ∀ rem start (curSp : SparseParams) (curCr : Acorn.Cslu.CrossExtra),
      start + rem = 64 →
      (∀ u, IsZero32 (getB32 curSp.valB u)) →
      (∀ u, IsZero32 (getB32 curSp.gateB u)) →
      (∀ u, IsZero32 (getB32 curSp.vSp u)) →
      (∀ i, (getB32 curCr.gateWMem i).Finite) →
      (∀ pu i, i < 16 → i % 2 = 0 → IsZero32 (getB32 curCr.gateWMem (pu * 16 + i))) →
      let out := (foldNatRecCosted rem start (curSp, curCr) fun (curSp, curCr) u =>
        let cfg := Acorn.Cslu.Config.forWire w
        let wOut := getB32 wNl (pr.base.action.val * 64 + u)
        CostedWith.ite (wOut == .zero)
          (fun _ => CostedWith.op .scalarOp (curSp, curCr))
          (fun _ =>
            let isPool1 := decide (32 ≤ u)
            let isBil := isPool1 || (u % 2 == 0)
            let (stepP, stepQ, vSp') := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps
              cfg td wOut (getB32 pr.base.pPre u) (getB32 pr.base.qPre u) spLr
              (getB32 curSp.vSp u) isBil
            CostedWith.ite isPool1
              (fun _ => Acorn.Cslu.updatePool1BackpropCosted Acorn.Cslu.defaultCsluOps cfg
                curSp curCr pr.base.obs pr.prevH u stepP stepQ vSp')
              (fun _ =>
                CostedWith.bind (Acorn.Cslu.updatePool0BackpropCosted Acorn.Cslu.defaultCsluOps
                    cfg curSp pr.base.obs u stepP stepQ vSp')
                  fun sp' => CostedWith.op .sparseBackprop (sp', curCr)))).val
      (∀ u, IsZero32 (getB32 out.1.valB u)) ∧
      (∀ u, IsZero32 (getB32 out.1.gateB u)) ∧
      (∀ u, IsZero32 (getB32 out.1.vSp u)) ∧
      (∀ i, (getB32 out.2.gateWMem i).Finite) ∧
      (∀ pu i, i < 16 → i % 2 = 0 → IsZero32 (getB32 out.2.gateWMem (pu * 16 + i))) := by
    intro rem; induction rem with
    | zero =>
      intro _ _ _ _ h1 h2 h3 h4 h5
      unfold foldNatRecCosted; rw [CostedWith.op_val]; exact ⟨h1, h2, h3, h4, h5⟩
    | succ rem ih =>
      intro start curSp curCr hSum h1 h2 h3 h4 h5
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.ite_val]
      split
      · rw [CostedWith.op_val]; exact ih (start + 1) curSp curCr (by omega) h1 h2 h3 h4 h5
      · rw [CostedWith.ite_val]
        generalize hBuDef : Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire w) td
          (getB32 wNl (pr.base.action.val * 64 + start))
          (getB32 pr.base.pPre start) (getB32 pr.base.qPre start) spLr
          (getB32 curSp.vSp start) (decide (32 ≤ start) || (start % 2 == 0)) = bu
        rcases bu with ⟨stepP, stepQ, vSp'⟩
        by_cases hP1 : decide (32 ≤ start) = true
        · have hBu := bankUnitSteps_zero_of_vZero w td
            (getB32 wNl (pr.base.action.val * 64 + start))
            (getB32 pr.base.pPre start) (getB32 pr.base.qPre start) spLr
            (getB32 curSp.vSp start) (decide (32 ≤ start) || (start % 2 == 0))
            hTdF hSpLrF (h3 start) (Or.inr ⟨by rw [hP1]; rfl, hPrP start, hPrQ start⟩)
          rw [hBuDef] at hBu
          rw [ite_eq_left hP1]
          have hOut := updatePool1Backprop_zeroObs w curSp curCr pr.base.obs pr.prevH start
            stepP stepQ vSp' h1 h2 h3 h4 h5 hPrHF hBu.2.1 hBu.2.2
          set nxt := (Acorn.Cslu.updatePool1BackpropCosted Acorn.Cslu.defaultCsluOps
            (Acorn.Cslu.Config.forWire w) curSp curCr pr.base.obs pr.prevH start
            stepP stepQ vSp').val
          exact ih (start + 1) nxt.1 nxt.2 (by omega)
            hOut.1 hOut.2.1 hOut.2.2.1 hOut.2.2.2.1 hOut.2.2.2.2
        · have hStLt32 : start < 32 := by
            by_contra hGe; exact hP1 (decide_eq_true (by omega))
          have hBu := bankUnitSteps_zero_of_vZero w td
            (getB32 wNl (pr.base.action.val * 64 + start))
            (getB32 pr.base.pPre start) (getB32 pr.base.qPre start) spLr
            (getB32 curSp.vSp start) (decide (32 ≤ start) || (start % 2 == 0))
            hTdF hSpLrF (h3 start) (Or.inl (hWNlP0 pr.base.action.val start hStLt32))
          rw [hBuDef] at hBu
          rw [ite_eq_right hP1]
          rw [costedBind_val, CostedWith.op_val]
          have hOut := updatePool0Backprop_zeroObs w curSp pr.base.obs start
            stepP stepQ vSp' h1 h2 h3 hBu.1 hBu.2.1 hBu.2.2
          set nxtSp := (Acorn.Cslu.updatePool0BackpropCosted Acorn.Cslu.defaultCsluOps
            (Acorn.Cslu.Config.forWire w) curSp pr.base.obs start stepP stepQ vSp').val
          exact ih (start + 1) nxtSp curCr (by omega)
            hOut.1 hOut.2.1 hOut.2.2 h4 h5
  exact hRec 64 0 sp cr rfl hValB hGateB hVSp hGwF hGwEv

private theorem applyParamSlice_gateBias_zero_keep (w : WireInterface)
    (sc : Binary32) (bg bgRs : Array Binary32)
    (hBgSz : bg.size = 16) (hScFin : sc.Finite)
    (hRsZ : ∀ i, i < 16 → IsZero32 (getB32 bgRs i))
    (hBgB : ∀ i, i < 16 → (getB32 bg i).Finite ∧
      -5 ≤ numerical32 (getB32 bg i) ∧ numerical32 (getB32 bg i) ≤ 4) :
    ∀ i, i < 16 →
      (getB32 (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) .gateBias sc 16 bg bgRs).val i).Finite ∧
      numerical32 (getB32 (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) .gateBias sc 16 bg bgRs).val i) =
        numerical32 (getB32 bg i) := by
  intro i hi
  have hAdSc : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps sc = sc :=
    AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite sc hScFin
  have hBgKeep : ∀ rem start (arr : Array Binary32), start + rem = 16 → arr.size = 16 →
      (∀ j, start ≤ j → getB32 arr j = getB32 bg j) →
      (∀ j, j < start → (getB32 arr j).Finite ∧
        numerical32 (getB32 arr j) = numerical32 (getB32 bg j)) →
      ∀ j, j < 16 →
        let out := (foldNatRecCosted rem start arr fun arr idx =>
          let r := getB32 bgRs idx
          let next :=
            if r == .zero then arr
            else
              let cur := Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
                (getB32 arr idx))
              let upd := Conversion.narrow (cur.add ((Conversion.widen sc).mul
                (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps r))))
              setB32 arr idx (Acorn.Cslu.defaultCsluOps.clampParam
                (Acorn.Cslu.Config.forWire w) .gateBias upd)
          CostedWith.op .sparseBackprop next).val
        (getB32 out j).Finite ∧
        numerical32 (getB32 out j) = numerical32 (getB32 bg j) := by
    intro rem; induction rem with
    | zero =>
      intro start _ hSum _ _ hD j hj
      unfold foldNatRecCosted; rw [CostedWith.op_val]; exact hD j (by omega)
    | succ rem ih =>
      intro start arr hSum hSz hT hD j hj
      unfold foldNatRecCosted; rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      have hStLt : start < 16 := by omega
      have hCurEq : getB32 arr start = getB32 bg start := hT start le_rfl
      have hCur := hBgB start hStLt
      have hR0 := hRsZ start hStLt
      by_cases hRZ : (getB32 bgRs start == .zero) = true
      · rw [ite_eq_left hRZ]
        refine ih (start + 1) arr (by omega) hSz (fun k hk => hT k (by omega))
          (fun k hk => ?_) j hj
        by_cases hE : k = start
        · subst hE; rw [hCurEq]; exact ⟨hCur.1, rfl⟩
        · exact hD k (by omega)
      · rw [ite_eq_right hRZ, hCurEq]
        have hAdC : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (getB32 bg start) = getB32 bg start :=
          AcornVerif.Intent.R2A2CapImplementation.admit32_of_finite _ hCur.1
        rw [hAdC]
        have hM0 := mul64_zero_right (Conversion.widen_finite sc hScFin)
          (widen_of_isZero32 (isZero32_admit32 hR0))
        have hA0 := add64_zero_right (Conversion.widen_finite _ hCur.1) hM0
          (by
            rw [numerical_widen_exact _ hCur.1, abs_le]
            constructor <;> linarith [hCur.2.1, hCur.2.2])
        set upd := Conversion.narrow ((Conversion.widen (getB32 bg start)).add
          ((Conversion.widen sc).mul (Conversion.widen
            (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps (getB32 bgRs start)))))
        have hNarF := (narrow_finite_err_of_le _ hA0.1 3 1 (by decide) (by decide)
          (by norm_num) (by
            rw [hA0.2, numerical_widen_exact _ hCur.1, abs_le]
            constructor <;> linarith [hCur.2.1, hCur.2.2])).1
        have hNR := narrow_roundNearestEven _ hA0.1 hNarF
        rw [hA0.2, numerical_widen_exact _ hCur.1, roundNearestEven_exact32 _ hCur.1] at hNR
        have hUpdN : numerical32 upd =
            numerical32 (getB32 bg start) := Rat.cast_injective hNR
        have hCl := AcornVerif.Intent.CsluImplementation.clampParam32_exact w .gateBias upd
        have hClEq := hCl.2.2.2.2.2 hNarF (by
          rw [hUpdN]; change numerical32 Acorn.Cslu.defaultBgMin ≤ _
          rw [AcornVerif.Intent.CsluImplementation.Internal.defaultBgMin_val]
          linarith [hCur.2.1]) (by
          rw [hUpdN]; change _ ≤ numerical32 Acorn.Cslu.defaultBgMax
          rw [AcornVerif.Intent.CsluImplementation.Internal.defaultBgMax_val]
          linarith [hCur.2.2])
        refine ih (start + 1) (setB32 arr start
          (Acorn.Cslu.defaultCsluOps.clampParam (Acorn.Cslu.Config.forWire w) .gateBias upd))
          (by omega) (setB32_size_eq arr _ _ ▸ hSz)
          (fun k hk => by
            rw [getB32_setB32_ne arr start k _ (by omega)]; exact hT k (by omega))
          (fun k hk => ?_) j hj
        by_cases hE : k = start
        · subst hE; rw [getB32_setB32_eq arr k _ (by omega)]
          exact ⟨hCl.1, by
            change numerical32 (Acorn.Cslu.clampParam32 _ .gateBias upd) = _
            rw [hClEq, hUpdN]⟩
        · rw [getB32_setB32_ne arr start k _ hE]; exact hD k (by omega)
  unfold Acorn.Cslu.applyParamSliceCosted foldNatCosted
  rw [hAdSc]
  exact hBgKeep 16 0 bg rfl hBgSz (fun _ _ => rfl)
    (fun _ h => absurd h (Nat.not_lt_zero _)) i hi

theorem recLearn_zeroObs (w : WireInterface)
    (cfg : Acorn.Cslu.Config) (hCfg : cfg = Acorn.Cslu.Config.forWire w)
    (rec : Acorn.Cslu.RecState) (jPrev : Array Binary32) (td : Binary32)
    (hBvSz : rec.params.bv.size = 16) (hBgSz : rec.params.bg.size = 16)
    (hWgSz : rec.params.wg.size = 256) (hWvSz : rec.params.wv.size = 256)
    (hVBgSz : rec.traces.vBg.size = 16) (hVBvSz : rec.traces.vBv.size = 16)
    (hVWgSz : rec.traces.vWg.size = 256) (hVWvSz : rec.traces.vWv.size = 256)
    (hBvOdd : ∀ i, i % 2 = 1 → IsZero32 (getB32 rec.params.bv i))
    (hVBgOdd : ∀ i, i % 2 = 1 → IsZero32 (getB32 rec.traces.vBg i))
    (hVBvOdd : ∀ i, i % 2 = 1 → IsZero32 (getB32 rec.traces.vBv i))
    (hVWgZ : ∀ idx, IsZero32 (getB32 rec.traces.vWg idx))
    (hVWvZ : ∀ idx, IsZero32 (getB32 rec.traces.vWv idx))
    (hEWgZ : ∀ idx, IsZero32 (getB32 rec.traces.eWg idx))
    (hEWvZ : ∀ idx, IsZero32 (getB32 rec.traces.eWv idx))
    (hWgZ : ∀ idx, IsZero32 (getB32 rec.params.wg idx))
    (hWvZ : ∀ idx, IsZero32 (getB32 rec.params.wv idx))
    (hJPOdd : ∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 jPrev i))
    (hBvB : ∀ i, i < 16 → (getB32 rec.params.bv i).Finite ∧
      |numerical32 (getB32 rec.params.bv i)| ≤ 3) :
    let rec' := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps cfg rec jPrev td).val
    rec'.params.bv.size = 16 ∧ rec'.params.bg.size = 16 ∧
    rec'.params.wg.size = 256 ∧ rec'.params.wv.size = 256 ∧
    rec'.traces.vBg.size = 16 ∧ rec'.traces.vBv.size = 16 ∧
    rec'.traces.vWg.size = 256 ∧ rec'.traces.vWv.size = 256 ∧
    rec'.traces.eWg = rec.traces.eWg ∧ rec'.traces.eWv = rec.traces.eWv ∧
    (∀ i, i % 2 = 1 → IsZero32 (getB32 rec'.params.bv i)) ∧
    (∀ i, i % 2 = 1 → IsZero32 (getB32 rec'.traces.vBg i)) ∧
    (∀ i, i % 2 = 1 → IsZero32 (getB32 rec'.traces.vBv i)) ∧
    (∀ idx, IsZero32 (getB32 rec'.traces.vWg idx)) ∧
    (∀ idx, IsZero32 (getB32 rec'.traces.vWv idx)) ∧
    (∀ idx, IsZero32 (getB32 rec'.params.wg idx)) ∧
    (∀ idx, IsZero32 (getB32 rec'.params.wv idx)) ∧
    rec'.dyn = rec.dyn ∧
    (∀ i, i < 16 → (getB32 rec'.params.bv i).Finite ∧
      |numerical32 (getB32 rec'.params.bv i) -
        numerical32 (getB32 rec.params.bv i)| ≤ 502 / 10000) ∧
    ((∀ i, i < 16 → IsZero32 (getB32 rec.traces.eBg i) ∧
        IsZero32 (getB32 rec.traces.vBg i) ∧
        (getB32 rec.params.bg i).Finite ∧
        -5 ≤ numerical32 (getB32 rec.params.bg i) ∧
        numerical32 (getB32 rec.params.bg i) ≤ 4) →
      ∀ i, i < 16 → (getB32 rec'.params.bg i).Finite ∧
        numerical32 (getB32 rec'.params.bg i) = numerical32 (getB32 rec.params.bg i)) := by
  dsimp only
  generalize hOutEq : (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps cfg rec jPrev td).val =
    rOut
  unfold Acorn.Cslu.recLearnCosted at hOutEq
  rw [CostedWith.ite_val] at hOutEq
  by_cases hTdZ : (td == .zero) = true
  · rw [ite_eq_left hTdZ, CostedWith.op_val] at hOutEq
    rw [← hOutEq]
    exact ⟨hBvSz, hBgSz, hWgSz, hWvSz, hVBgSz, hVBvSz, hVWgSz, hVWvSz, rfl, rfl,
      hBvOdd, hVBgOdd, hVBvOdd, hVWgZ, hVWvZ, hWgZ, hWvZ, rfl,
      fun i hi => ⟨(hBvB i hi).1, by rw [sub_self, abs_zero]; norm_num⟩,
      fun h i hi => ⟨(h i hi).2.2.1, rfl⟩⟩
  · rw [ite_eq_right hTdZ, costedBind_val, CostedWith.ite_val] at hOutEq
    by_cases hHasJ : (Acorn.Cslu.anyNonZeroCosted jPrev cfg.memUnits).val = true
    · rw [ite_eq_left hHasJ, hCfg, recLearnCoreCosted_val] at hOutEq
      dsimp only at hOutEq
      have hC1 : (Acorn.Cslu.Config.forWire w).memUnits = 16 := rfl
      have hC2 : (Acorn.Cslu.Config.forWire w).sparseFanIn = 16 := rfl
      have hC3 : (Acorn.Cslu.Config.forWire w).etaRec = Acorn.Cslu.defaultEtaRec := rfl
      have hC4 : (Acorn.Cslu.Config.forWire w).gateL2Max = Acorn.Cslu.defaultGateL2Max := rfl
      have hC5 : (Acorn.Cslu.Config.forWire w).valL2Max = Acorn.Cslu.defaultValL2Max := rfl
      have hCapEq : Acorn.Cslu.defaultCsluOps.capScale = Acorn.Cslu.capScale32 := rfl
      rw [hC1, hC2, hC3, hC4, hC5, hCapEq, show (16 * 16 : Nat) = 256 from rfl] at hOutEq
      generalize hBgRes : (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eBg rec.traces.vBg
        PortableTrig.zero64).val = bgRes at hOutEq
      have hBgL := recLearnBiasVec_props w td jPrev rec.traces.eBg rec.traces.vBg
        hJPOdd (fun i _ hO => hVBgOdd i hO) hVBgSz PortableTrig.zero64
      rw [hBgRes] at hBgL
      generalize hBvRes : (Acorn.Cslu.recLearnBiasVecCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eBv rec.traces.vBv
        bgRes.2.2).val = bvRes at hOutEq
      have hBvL := recLearnBiasVec_props w td jPrev rec.traces.eBv rec.traces.vBv
        hJPOdd (fun i _ hO => hVBvOdd i hO) hVBvSz bgRes.2.2
      rw [hBvRes] at hBvL
      generalize hWgRes : (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eWg rec.traces.vWg
        bvRes.2.2).val = wgRes at hOutEq
      have hWgL := recLearnMat_zero w td jPrev rec.traces.eWg rec.traces.vWg
        hEWgZ hVWgZ hVWgSz bvRes.2.2
      rw [hWgRes] at hWgL
      generalize hWvRes : (Acorn.Cslu.recLearnMatCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) td jPrev rec.traces.eWv rec.traces.vWv
        wgRes.2.2).val = wvRes at hOutEq
      have hWvL := recLearnMat_zero w td jPrev rec.traces.eWv rec.traces.vWv
        hEWvZ hVWvZ hVWvSz wgRes.2.2
      rw [hWvRes] at hWvL
      have hEtaPos : (0 : ℚ) < numerical32 Acorn.Cslu.defaultEtaRec := by
        rw [AcornVerif.Intent.CsluImplementation.Internal.defaultEtaRec_val]; norm_num
      generalize hEffEq : Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (Conversion.narrow (wvRes.2.2.div
          (Conversion.widen (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps td)))) = effRec
        at hOutEq
      generalize hScEq : Acorn.Cslu.capScale32 effRec Acorn.Cslu.defaultEtaRec = sc at hOutEq
      have hEffFin : effRec.Finite := by
        rw [← hEffEq]; exact AcornVerif.Intent.R2A2CapImplementation.admit32_finite _
      have hScP := AcornVerif.Intent.CsluImplementation.capScale32_props effRec
        Acorn.Cslu.defaultEtaRec
      rw [hScEq] at hScP
      have hScB : sc.Finite ∧ 0 ≤ numerical32 sc ∧ numerical32 sc ≤ 1 := by
        have hSub := hScP.2.1 hEffFin (by decide) hEtaPos
        refine ⟨hScP.1, ?_, ?_⟩
        · by_cases hLe : numerical32 effRec ≤ numerical32 Acorn.Cslu.defaultEtaRec
          · rw [hSub.1 hLe, AcornVerif.Intent.CsluImplementation.Internal.one32_val]; norm_num
          · push Not at hLe; exact (hSub.2 hLe).1
        · by_cases hLe : numerical32 effRec ≤ numerical32 Acorn.Cslu.defaultEtaRec
          · rw [hSub.1 hLe, AcornVerif.Intent.CsluImplementation.Internal.one32_val]
          · push Not at hLe; exact (hSub.2 hLe).2.1
      have hBvAp := applyParamSlice_step_bound w .valBias sc 16 rec.params.bv bvRes.2.1
        (501 / 10000) 3 hScB.1 hScB.2.1 hScB.2.2 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hBvL.2.2.2 hBvB (by rw [hBvSz])
      have hWgAp := applyParamSlice_zero_rs w .weight sc 256 rec.params.wg wgRes.2.1
        hScB.1 (fun i _ => hWgL.2.2 i) (fun i _ => hWgZ i) (by rw [hWgSz])
      have hWvAp := applyParamSlice_zero_rs w .weight sc 256 rec.params.wv wvRes.2.1
        hScB.1 (fun i _ => hWvL.2.2 i) (fun i _ => hWvZ i) (by rw [hWvSz])
      generalize hWgRawEq : (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) .weight sc 256 rec.params.wg wgRes.2.1).val = wgRaw
        at hOutEq
      generalize hWvRawEq : (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) .weight sc 256 rec.params.wv wvRes.2.1).val = wvRaw
        at hOutEq
      rw [hWgRawEq] at hWgAp; rw [hWvRawEq] at hWvAp
      have hWgZ' : ∀ idx, IsZero32 (getB32 wgRaw idx) := fun idx => by
        by_cases hLt : idx < 256
        · exact hWgAp.2.1 idx hLt
        · rw [hWgAp.2.2 idx (by omega)]; exact hWgZ idx
      have hWvZ' : ∀ idx, IsZero32 (getB32 wvRaw idx) := fun idx => by
        by_cases hLt : idx < 256
        · exact hWvAp.2.1 idx hLt
        · rw [hWvAp.2.2 idx (by omega)]; exact hWvZ idx
      have hL2Wg := l2ProjectMatrix_zero Acorn.Cslu.defaultGateL2Max (Or.inl rfl) wgRaw hWgZ'
      have hL2Wv := l2ProjectMatrix_zero Acorn.Cslu.defaultValL2Max (Or.inr rfl) wvRaw hWvZ'
      rw [hL2Wg, hL2Wv] at hOutEq
      have hBgSz' : (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire w) .gateBias sc 16 rec.params.bg
          bgRes.2.1).val.size = 16 :=
        (applyParamSliceCosted_size_eq Acorn.Cslu.defaultCsluOps (Acorn.Cslu.Config.forWire w)
          .gateBias sc 16 rec.params.bg bgRes.2.1).trans hBgSz
      have hBgKeepFn :
          (∀ i, i < 16 → IsZero32 (getB32 rec.traces.eBg i) ∧
            IsZero32 (getB32 rec.traces.vBg i) ∧
            (getB32 rec.params.bg i).Finite ∧
            -5 ≤ numerical32 (getB32 rec.params.bg i) ∧
            numerical32 (getB32 rec.params.bg i) ≤ 4) →
          ∀ i, i < 16 →
            (getB32 (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps
              (Acorn.Cslu.Config.forWire w) .gateBias sc 16 rec.params.bg bgRes.2.1).val i).Finite ∧
            numerical32 (getB32 (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps
              (Acorn.Cslu.Config.forWire w) .gateBias sc 16 rec.params.bg bgRes.2.1).val i) =
              numerical32 (getB32 rec.params.bg i) :=
        fun hBgZ => applyParamSlice_gateBias_zero_keep w sc rec.params.bg bgRes.2.1 hBgSz hScB.1
          (fun j hj => (hBgL.2.2.1 j hj (hBgZ j hj).1 (hBgZ j hj).2.1).2)
          (fun j hj => (hBgZ j hj).2.2)
      rw [← hOutEq]
      exact ⟨hBvAp.1.trans hBvSz, hBgSz',
        hWgAp.1.trans hWgSz, hWvAp.1.trans hWvSz,
        hBgL.1, hBvL.1, hWgL.1, hWvL.1, rfl, rfl,
        fun i hOdd => by
          by_cases hLt : i < 16
          · exact (hBvAp.2.1 i hLt).2.2.2 (hBvL.2.1 i hLt hOdd).2 (hBvOdd i hOdd)
          · rw [hBvAp.2.2 i (by omega)]; exact hBvOdd i hOdd,
        fun i hOdd => by
          by_cases hLt : i < 16
          · exact (hBgL.2.1 i hLt hOdd).1
          · unfold getB32; rw [dite_eq_right (by rw [hBgL.1]; omega)]; exact isZero32_zero,
        fun i hOdd => by
          by_cases hLt : i < 16
          · exact (hBvL.2.1 i hLt hOdd).1
          · unfold getB32; rw [dite_eq_right (by rw [hBvL.1]; omega)]; exact isZero32_zero,
        hWgL.2.1, hWvL.2.1, hWgZ', hWvZ', rfl,
        fun i hi => ⟨(hBvAp.2.1 i hi).1, (hBvAp.2.1 i hi).2.1.trans (by norm_num)⟩,
        hBgKeepFn⟩
    · rw [ite_eq_right hHasJ, CostedWith.op_val] at hOutEq
      rw [← hOutEq]
      exact ⟨hBvSz, hBgSz, hWgSz, hWvSz, hVBgSz, hVBvSz, hVWgSz, hVWvSz, rfl, rfl,
        hBvOdd, hVBgOdd, hVBvOdd, hVWgZ, hVWvZ, hWgZ, hWvZ, rfl,
        fun i hi => ⟨(hBvB i hi).1, by rw [sub_self, abs_zero]; norm_num⟩,
        fun h i hi => ⟨(h i hi).2.2.1, rfl⟩⟩

end AcornVerif.V2.CsluBridge
