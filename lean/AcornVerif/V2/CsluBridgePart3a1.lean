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
      generalize hBgNewEq : (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) .gateBias sc 16 rec.params.bg bgRes.2.1).val = bgNew
        at hOutEq hBgSz' hBgKeepFn
      generalize hBvNewEq : (Acorn.Cslu.applyParamSliceCosted Acorn.Cslu.defaultCsluOps
        (Acorn.Cslu.Config.forWire w) .valBias sc 16 rec.params.bv bvRes.2.1).val = bvNew
        at hOutEq hBvAp
      clear hBgNewEq hBvNewEq hWgRawEq hWvRawEq hScEq hEffEq hBgRes hBvRes hWgRes hWvRes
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


theorem csluStep_zeroObs_mem_eq (w : WireInterface) (s : Acorn.Cslu.CsluState w)
    (p : PolyPercept w.iface)
    (hInv : CsluZeroObsInv w s)
    (hStepLt : s.stepCount < 127)
    (hTok : p.obs.tokens = [])
    (hMask : ∀ i : Fin w.iface.maxScalars, p.obs.scalarMask.get i = false) :
    let res := Acorn.Cslu.csluStep w s p
    let obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
      s.cfg.baseCfg p.obs).val
    let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obs).val
    let fwdB := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdRec.2.2).val
    let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s
      obs fwdB.1 fwdRec.2.2).val
    let act := (selectActionRawCosted defaultR2A2CapOps s.cfg.baseCfg qVals p.available
      s.actRng).val.1
    let rn := applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
      s.cfg.baseCfg s.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward)
    (∀ j, getB32 obs j = .zero) ∧
    (s.prev = none →
      res.2.memHead = s.memHead ∧
      res.2.mem.params = s.mem.params ∧
      res.2.mem.traces.vBg = s.mem.traces.vBg ∧
      res.2.mem.traces.vBv = s.mem.traces.vBv ∧
      res.2.mem.traces.eBg =
        (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem
          obs fwdRec.1 fwdRec.2.1 fwdRec.2.2).val.traces.eBg ∧
      res.2.mem.traces.eBv =
        (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem
          obs fwdRec.1 fwdRec.2.1 fwdRec.2.2).val.traces.eBv) ∧
    (∀ pr, s.prev = some pr →
      let td := (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (rn.2.add ((s.cfg.baseCfg.gamma.mul (getB32 qVals act.val)).sub pr.base.qVal))).project
        Acorn.Cslu.defaultTdClip
      let jPrev := (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps s.cfg
        s.memHead.wMem s.head.wNl s.cross.gateWMem pr.base.pPre pr.base.qPre
        pr.base.action.val).val
      let recL := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem jPrev td).val
      let recA := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps s.cfg recL
        obs fwdRec.1 fwdRec.2.1 fwdRec.2.2).val
      res.2.memHead =
        (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps s.cfg s.head s.memHead
          pr td).val.2 ∧
      res.2.mem.params = recL.params ∧
      res.2.mem.traces.vBg = recL.traces.vBg ∧
      res.2.mem.traces.vBv = recL.traces.vBv ∧
      res.2.mem.traces.eBg = recA.traces.eBg ∧
      res.2.mem.traces.eBv = recA.traces.eBv ∧
      recL.traces.eBg = s.mem.traces.eBg ∧
      recL.traces.eBv = s.mem.traces.eBv ∧
      recL.dyn = s.mem.dyn) := by
  dsimp only
  have hCfg : s.cfg = Acorn.Cslu.Config.forWire w := hInv.cfg_eq
  rw [← Acorn.Cslu.csluStepCosted_val, Acorn.Cslu.csluStepCosted_eq,
    Acorn.Cslu.csluStepCostedWith_eq]
  simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val, CostedWith.pure_val,
    firstLegalCosted_val]
  set obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
    s.cfg.baseCfg p.obs).val
  have hObs : ∀ j, getB32 obs j = .zero := by
    have hEqOps : encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
        s.cfg.baseCfg p.obs = encodeObsCosted defaultR2A2CapOps s.cfg.baseCfg p.obs := rfl
    rw [show obs = (encodeObsCosted defaultR2A2CapOps s.cfg.baseCfg p.obs).val from
      congrArg CostedWith.val hEqOps]
    exact encodeObs_allZero s.cfg.baseCfg p.obs hTok hMask
  set fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obs).val
  set fwdB := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdRec.2.2).val
  set qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps
    s obs fwdB.1 fwdRec.2.2).val
  set sel := (selectActionRawCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
    s.cfg.baseCfg qVals p.available s.actRng).val
  have hLeg : p.available.allowed[sel.1] = true :=
    selectActionRaw_legal w s.cfg.baseCfg qVals p.available s.actRng
  have hCore : (Acorn.Cslu.stepCoreCsluCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps w s p.obs p.available
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward)).val =
      (Acorn.Cslu.stepCoreUpdateCsluCosted Acorn.Cslu.defaultCsluOps
        Acorn.Cslu.defaultProposerOps w s obs fwdRec.1 fwdRec.2.1 fwdRec.2.2 fwdB.1 fwdB.2.1
        fwdB.2.2 sel.1 (getB32 qVals sel.1.val) sel.2
        (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward)).val := by
    unfold Acorn.Cslu.stepCoreCsluCosted
    simp only [costedBind_val, CostedWith.ite_val, CostedWith.pure_val, firstLegalCosted_val]
    rw [ite_eq_left hLeg]
  rw [hCore]
  have hPostEq : ∀ (st2 : Acorn.Cslu.CsluState w),
      st2.cfg = Acorn.Cslu.Config.forWire w → st2.stepCount = s.stepCount →
      st2.gtAccrualP0 = .zero → st2.gtAccrualP1 = .zero →
      let out := (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps
        Acorn.Cslu.defaultProposerOps w st2 obs fwdRec.1 fwdRec.2.1 fwdRec.2.2 fwdB.1 fwdB.2.1
        fwdB.2.2 sel.1 (getB32 qVals sel.1.val)).val.2
      let recA := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.mem
        obs fwdRec.1 fwdRec.2.1 fwdRec.2.2).val
      out.cfg = Acorn.Cslu.Config.forWire w ∧
      out.memHead = st2.memHead ∧
      out.mem.params = st2.mem.params ∧
      out.mem.traces.vBg = st2.mem.traces.vBg ∧
      out.mem.traces.vBv = st2.mem.traces.vBv ∧
      out.mem.traces.eBg = recA.traces.eBg ∧
      out.mem.traces.eBv = recA.traces.eBv := by
    intro st2 h2Cfg h2Step h2P0 h2P1
    unfold Acorn.Cslu.stepCorePostLearnCosted
    simp only [costedBind_val, CostedWith.op_val]
    set rec3 := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.mem
      obs fwdRec.1 fwdRec.2.1 fwdRec.2.2).val
    have hAdvP : rec3.params = st2.mem.params ∧ rec3.traces.vBg = st2.mem.traces.vBg ∧
        rec3.traces.vBv = st2.mem.traces.vBv := by
      unfold rec3 Acorn.Cslu.recAdvanceTracesCosted
      rw [costedBind_val, CostedWith.op_val]
      exact ⟨rfl, rfl, rfl⟩
    set st3 : Acorn.Cslu.CsluState w :=
      { st2 with
        mem := rec3
        prop := (Acorn.Cslu.proposerAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.prop
          obs (Acorn.Cslu.pickGBcastCosted st2.cfg rec3.dyn.recUtil fwdRec.1).val).val
        stats := (Acorn.Cslu.updateBankUtilitiesCsluCosted st2.cfg w.iface.maxActions.word.toNat
          st2.head.wNl fwdB.1 rec3.dyn.hCur st2.stats).val
        stepCount := st2.stepCount + 1 }
    have hNotGe : ¬ st3.cfg.baseCfg.maturity ≤ st3.stepCount := by
      change ¬ st2.cfg.baseCfg.maturity ≤ st2.stepCount + 1
      rw [h2Cfg, h2Step]; change ¬ 400 ≤ s.stepCount + 1; omega
    have hGt0 : (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st3 0
        (st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false).val = (st3, .zero, none) := by
      unfold Acorn.Cslu.runBankGtPoolCosted; dsimp only
      rw [ite_eq_right hNotGe, show st3.gtAccrualP0 = .zero from h2P0,
        show Acorn.Cslu.admitNonneg32 .zero = .zero by decide,
        CostedWith.ite_val, ite_eq_left (by decide : Binary32.zero.less Binary32.one = true),
        CostedWith.op_val]
    rw [hGt0]; dsimp only
    have hGt1 : (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps
        { st3 with gtAccrualP0 := .zero }
        (st3.cfg.baseCfg.bankSize / 2) (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2)
        st3.gtAccrualP1 true).val = ({ st3 with gtAccrualP0 := .zero }, .zero, none) := by
      unfold Acorn.Cslu.runBankGtPoolCosted; dsimp only
      rw [ite_eq_right hNotGe, show st3.gtAccrualP1 = .zero from h2P1,
        show Acorn.Cslu.admitNonneg32 .zero = .zero by decide,
        CostedWith.ite_val, ite_eq_left (by decide : Binary32.zero.less Binary32.one = true),
        CostedWith.op_val]
    rw [hGt1]; dsimp only
    set st5 : Acorn.Cslu.CsluState w := { st3 with gtAccrualP0 := .zero, gtAccrualP1 := .zero }
    have hSlotEq : (Acorn.Cslu.recSlotAndCrossGtStepCosted Acorn.Cslu.defaultProposerOps st5).val =
        { st5 with mem := { st5.mem with wiring :=
          (Acorn.Cslu.updateSlotUtilitiesCosted st5.cfg st5.mem st5.prop.traces.x2Ema).val } } := by
      unfold Acorn.Cslu.recSlotAndCrossGtStepCosted; dsimp only
      have hMod : decide (st5.stepCount % 128 = 0) = false := by
        apply decide_eq_false; change (st2.stepCount + 1) % 128 ≠ 0; rw [h2Step]; omega
      rw [costedBind_val, CostedWith.ite_val, ite_eq_right (by rw [hMod]; decide),
        CostedWith.op_val]
    rw [hSlotEq]; dsimp only
    set st6 : Acorn.Cslu.CsluState w :=
      { st5 with mem := { st5.mem with wiring :=
        (Acorn.Cslu.updateSlotUtilitiesCosted st5.cfg st5.mem st5.prop.traces.x2Ema).val } }
    have hRecUnitEq : (Acorn.Cslu.recUnitGtStepCosted Acorn.Cslu.defaultCsluOps st6).val =
        { st6 with mem := { st6.mem with dyn :=
          (Acorn.Cslu.updateRecUnitStatsCosted st6.cfg w.iface.maxActions.word.toNat
            st6.mem st6.memHead.wMem st6.head.wNl st6.cross.gateWMem).val } } := by
      unfold Acorn.Cslu.recUnitGtStepCosted; dsimp only
      have hNo : decide (6000 ≤ st6.stepCount ∧ st6.stepCount % 2500 = 0) = false := by
        apply decide_eq_false; change ¬ (6000 ≤ st2.stepCount + 1 ∧ _); rw [h2Step]; omega
      rw [costedBind_val, CostedWith.ite_val, ite_eq_right (by rw [hNo]; decide), CostedWith.op_val]
    rw [hRecUnitEq]; dsimp only
    exact ⟨h2Cfg, rfl, hAdvP.1, hAdvP.2.1, hAdvP.2.2, rfl, rfl⟩
  have hRecLKeep : ∀ (cfg : Acorn.Cslu.Config) (rec : Acorn.Cslu.RecState)
      (jp : Array Binary32) (td : Binary32),
      let rL := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps cfg rec jp td).val
      rL.traces.eBg = rec.traces.eBg ∧ rL.traces.eBv = rec.traces.eBv ∧ rL.dyn = rec.dyn := by
    intro cfg rec jp td
    unfold Acorn.Cslu.recLearnCosted
    rw [CostedWith.ite_val]; split
    · rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl⟩
    · rw [costedBind_val, CostedWith.ite_val]; split
      · unfold Acorn.Cslu.recLearnCoreCosted
        simp only [costedBind_val, CostedWith.op_val, and_self]
      · rw [CostedWith.op_val]; exact ⟨rfl, rfl, rfl⟩
  refine ⟨hObs, ?_, ?_⟩
  · intro hNone
    unfold Acorn.Cslu.stepCoreUpdateCsluCosted
    rw [hNone, costedBind_val, CostedWith.pure_val]
    have hP := hPostEq { s with actRng := sel.2, prev := none } hCfg rfl
      hInv.gtP0_zero hInv.gtP1_zero
    exact ⟨hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2⟩
  · intro pr hSome
    unfold Acorn.Cslu.stepCoreUpdateCsluCosted
    rw [hSome, costedBind_val, costedBind_val, CostedWith.op_val]
    set rn := applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
      s.cfg.baseCfg s.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward)
    set st1 : Acorn.Cslu.CsluState w :=
      { s with actRng := sel.2, sigmaR := rn.1, prev := some pr }
    set st2 := (Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps st1 pr rn.2 (getB32 qVals sel.1.val)).val
    have hSt2F : st2.cfg = Acorn.Cslu.Config.forWire w ∧ st2.stepCount = s.stepCount ∧
        st2.gtAccrualP0 = .zero ∧ st2.gtAccrualP1 = .zero := by
      unfold st2 Acorn.Cslu.learnFromPrevCsluCosted; simp only [costedBind_val, CostedWith.op_val]
      exact ⟨hCfg, rfl, hInv.gtP0_zero, hInv.gtP1_zero⟩
    have hP := hPostEq st2 hSt2F.1 hSt2F.2.1 hSt2F.2.2.1 hSt2F.2.2.2
    have hSt2Mem : st2.memHead =
          (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps s.cfg s.head s.memHead
            pr ((Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
              (rn.2.add ((s.cfg.baseCfg.gamma.mul (getB32 qVals sel.1.val)).sub
                pr.base.qVal))).project Acorn.Cslu.defaultTdClip)).val.2 ∧
        st2.mem = (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem
          (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps s.cfg s.memHead.wMem
            s.head.wNl s.cross.gateWMem pr.base.pPre pr.base.qPre pr.base.action.val).val
          ((Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
            (rn.2.add ((s.cfg.baseCfg.gamma.mul (getB32 qVals sel.1.val)).sub
              pr.base.qVal))).project Acorn.Cslu.defaultTdClip)).val ∧
        st2.cfg = s.cfg := by
      unfold st2 Acorn.Cslu.learnFromPrevCsluCosted; simp only [costedBind_val, CostedWith.op_val]
      exact ⟨rfl, rfl, rfl⟩
    have hSel1 : sel.1 = (selectActionRawCosted defaultR2A2CapOps s.cfg.baseCfg qVals
        p.available s.actRng).val.1 := rfl
    refine ⟨hP.2.1.trans (hSel1 ▸ hSt2Mem.1),
      by rw [hP.2.2.1, hSt2Mem.2.1, hSel1],
      by rw [hP.2.2.2.1, hSt2Mem.2.1, hSel1],
      by rw [hP.2.2.2.2.1, hSt2Mem.2.1, hSel1],
      by rw [hP.2.2.2.2.2.1, hSt2Mem.2.1, hSt2Mem.2.2, hSel1],
      by rw [hP.2.2.2.2.2.2, hSt2Mem.2.1, hSt2Mem.2.2, hSel1],
      (hRecLKeep _ _ _ _).1, (hRecLKeep _ _ _ _).2.1, (hRecLKeep _ _ _ _).2.2⟩

theorem csluStep_zeroObs_postLearn (w : WireInterface) (s st2 : Acorn.Cslu.CsluState w)
    (obs : Array Binary32)
    (fwdRec fwdB : Array Binary32 × Array Binary32 × Array Binary32)
    (qVals : Array Binary32) (sel : Fin w.iface.maxActions.word.toNat × Rng.Xoshiro256)
    (hStepLt : s.stepCount < 127)
    (hObs : ∀ j, getB32 obs j = .zero)
    (hGUnit : ∀ i, i < 16 → (getB32 fwdRec.1 i).Finite ∧
      0 ≤ numerical32 (getB32 fwdRec.1 i) ∧ numerical32 (getB32 fwdRec.1 i) ≤ 1)
    (hRecF : ∀ i, (getB32 fwdRec.2.2 i).Finite)
    (hRecOdd : ∀ i, i % 2 = 1 → IsZero32 (getB32 fwdRec.2.2 i))
    (hB : (∀ i, IsZero32 (getB32 fwdB.1 i)) ∧ (∀ i, IsZero32 (getB32 fwdB.2.1 i)) ∧
      (∀ i, IsZero32 (getB32 fwdB.2.2 i)))
    (hRng : sel.2 = Rng.advance 2 s.actRng)
    (h2Cfg : st2.cfg = Acorn.Cslu.Config.forWire w)
    (h2Step : st2.stepCount = s.stepCount)
    (h2P0 : st2.gtAccrualP0 = .zero) (h2P1 : st2.gtAccrualP1 = .zero)
    (h2Rng : st2.actRng = sel.2)
    (h2Inv : CsluZeroObsInv w st2) :
    let out := (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps w st2 obs fwdRec.1 fwdRec.2.1 fwdRec.2.2 fwdB.1 fwdB.2.1
      fwdB.2.2 sel.1 (getB32 qVals sel.1.val)).val.2
    out.cfg = Acorn.Cslu.Config.forWire w ∧
    out.actRng = Rng.advance 2 s.actRng ∧
    out.stepCount = s.stepCount + 1 ∧
    out.sigmaR = st2.sigmaR ∧
    out.head = st2.head ∧
    out.memHead = st2.memHead ∧
    out.sparse = st2.sparse ∧
    out.cross = st2.cross ∧
    out.mem.params = st2.mem.params ∧
    out.mem.traces.vBg = st2.mem.traces.vBg ∧
    out.mem.dyn.hCur = fwdRec.2.2 ∧
    (∃ pr', out.prev = some pr' ∧ pr'.base.action = sel.1 ∧
      pr'.base.qVal = getB32 qVals sel.1.val ∧ pr'.prevH = fwdRec.2.2) ∧
    ((∀ i, i < 16 → IsZero32 (getB32 fwdRec.2.1 i) ∧ IsZero32 (getB32 st2.mem.dyn.hCur i) ∧
        IsZero32 (getB32 st2.mem.traces.eBg i)) →
      ∀ i, i < 16 → IsZero32 (getB32 out.mem.traces.eBg i)) ∧
    CsluZeroObsInv w out := by
  unfold Acorn.Cslu.stepCorePostLearnCosted
  simp only [costedBind_val, CostedWith.op_val]
  have hAdv := recAdvanceTraces_zeroObs st2.cfg st2.mem obs fwdRec.1 fwdRec.2.1 fwdRec.2.2
    (by rw [h2Cfg]; rfl) (by rw [h2Cfg]; rfl) hObs hGUnit h2Inv.eWg_zero h2Inv.eWv_zero
  set rec3 := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.mem
    obs fwdRec.1 fwdRec.2.1 fwdRec.2.2).val
  set st3 : Acorn.Cslu.CsluState w :=
    { st2 with
      mem := rec3
      prop := (Acorn.Cslu.proposerAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.prop
        obs (Acorn.Cslu.pickGBcastCosted st2.cfg rec3.dyn.recUtil fwdRec.1).val).val
      stats := (Acorn.Cslu.updateBankUtilitiesCsluCosted st2.cfg w.iface.maxActions.word.toNat
        st2.head.wNl fwdB.1 rec3.dyn.hCur st2.stats).val
      stepCount := st2.stepCount + 1 }
  have hGt0 : (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st3 0
      (st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false).val = (st3, .zero, none) := by
    unfold Acorn.Cslu.runBankGtPoolCosted; dsimp only
    have hNotGe : ¬ st3.cfg.baseCfg.maturity ≤ st3.stepCount := by
      change ¬ st2.cfg.baseCfg.maturity ≤ st2.stepCount + 1
      rw [h2Cfg, h2Step]; change ¬ 400 ≤ s.stepCount + 1; omega
    rw [ite_eq_right hNotGe, show st3.gtAccrualP0 = .zero from h2P0,
      show Acorn.Cslu.admitNonneg32 .zero = .zero by decide,
      CostedWith.ite_val, ite_eq_left (by decide : Binary32.zero.less Binary32.one = true),
      CostedWith.op_val]
  rw [hGt0]; dsimp only
  have hGt1 : (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps
      { st3 with gtAccrualP0 := .zero }
      (st3.cfg.baseCfg.bankSize / 2) (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2)
      st3.gtAccrualP1 true).val = ({ st3 with gtAccrualP0 := .zero }, .zero, none) := by
    unfold Acorn.Cslu.runBankGtPoolCosted; dsimp only
    have hNotGe : ¬ st3.cfg.baseCfg.maturity ≤ st3.stepCount := by
      change ¬ st2.cfg.baseCfg.maturity ≤ st2.stepCount + 1
      rw [h2Cfg, h2Step]; change ¬ 400 ≤ s.stepCount + 1; omega
    rw [ite_eq_right hNotGe, show st3.gtAccrualP1 = .zero from h2P1,
      show Acorn.Cslu.admitNonneg32 .zero = .zero by decide,
      CostedWith.ite_val, ite_eq_left (by decide : Binary32.zero.less Binary32.one = true),
      CostedWith.op_val]
  rw [hGt1]; dsimp only
  set st5 : Acorn.Cslu.CsluState w := { st3 with gtAccrualP0 := .zero, gtAccrualP1 := .zero }
  have hSlotEq : (Acorn.Cslu.recSlotAndCrossGtStepCosted Acorn.Cslu.defaultProposerOps st5).val =
      { st5 with mem := { st5.mem with wiring :=
        (Acorn.Cslu.updateSlotUtilitiesCosted st5.cfg st5.mem st5.prop.traces.x2Ema).val } } := by
    unfold Acorn.Cslu.recSlotAndCrossGtStepCosted; dsimp only
    have hMod : decide (st5.stepCount % 128 = 0) = false := by
      apply decide_eq_false; change (st2.stepCount + 1) % 128 ≠ 0; rw [h2Step]; omega
    rw [costedBind_val, CostedWith.ite_val, ite_eq_right (by rw [hMod]; decide),
      CostedWith.op_val]
  rw [hSlotEq]; dsimp only
  set st6 : Acorn.Cslu.CsluState w :=
    { st5 with mem := { st5.mem with wiring :=
      (Acorn.Cslu.updateSlotUtilitiesCosted st5.cfg st5.mem st5.prop.traces.x2Ema).val } }
  have hRecUnitEq : (Acorn.Cslu.recUnitGtStepCosted Acorn.Cslu.defaultCsluOps st6).val =
      { st6 with mem := { st6.mem with dyn :=
        (Acorn.Cslu.updateRecUnitStatsCosted st6.cfg w.iface.maxActions.word.toNat
          st6.mem st6.memHead.wMem st6.head.wNl st6.cross.gateWMem).val } } := by
    unfold Acorn.Cslu.recUnitGtStepCosted; dsimp only
    have hNo : decide (6000 ≤ st6.stepCount ∧ st6.stepCount % 2500 = 0) = false := by
      apply decide_eq_false; change ¬ (6000 ≤ st2.stepCount + 1 ∧ _); rw [h2Step]; omega
    rw [costedBind_val, CostedWith.ite_val, ite_eq_right (by rw [hNo]; decide), CostedWith.op_val]
  rw [hRecUnitEq]; dsimp only
  have hDynHCur : (Acorn.Cslu.updateRecUnitStatsCosted st6.cfg w.iface.maxActions.word.toNat
      st6.mem st6.memHead.wMem st6.head.wNl st6.cross.gateWMem).val.hCur = fwdRec.2.2 := by
    unfold Acorn.Cslu.updateRecUnitStatsCosted; simp only [costedBind_val, CostedWith.op_val]
    exact hAdv.2.2.2.2.2.1
  refine ⟨h2Cfg, h2Rng.trans hRng, by change st2.stepCount + 1 = s.stepCount + 1; rw [h2Step],
    rfl, rfl, rfl, rfl, rfl, hAdv.1, hAdv.2.1, hDynHCur,
    ⟨_, rfl, rfl, rfl, hDynHCur⟩, hAdv.2.2.2.2.2.2.2.2, ?_⟩
  exact
    { cfg_eq := h2Cfg
      gtP0_zero := rfl
      gtP1_zero := rfl
      valB_zero := h2Inv.valB_zero
      gateB_zero := h2Inv.gateB_zero
      vSp_zero := h2Inv.vSp_zero
      wLin_zero := h2Inv.wLin_zero
      wNl_pool0_zero := h2Inv.wNl_pool0_zero
      wNl_finite := h2Inv.wNl_finite
      wNl_bound := h2Inv.wNl_bound
      wBias_size := h2Inv.wBias_size
      betaBias_size := h2Inv.betaBias_size
      hBias_size := h2Inv.hBias_size
      vBias_size := h2Inv.vBias_size
      betaLin_size := h2Inv.betaLin_size
      betaNl_size := h2Inv.betaNl_size
      betaMem_size := h2Inv.betaMem_size
      wMem_size := h2Inv.wMem_size
      wMem_finite := h2Inv.wMem_finite
      wMem_bound := h2Inv.wMem_bound
      gateWMem_finite := h2Inv.gateWMem_finite
      gateWMem_even_zero := h2Inv.gateWMem_even_zero
      wMem_odd_zero := h2Inv.wMem_odd_zero
      bv_size := by change rec3.params.bv.size = 16; rw [hAdv.1]; exact h2Inv.bv_size
      bg_size := by change rec3.params.bg.size = 16; rw [hAdv.1]; exact h2Inv.bg_size
      wg_size := by change rec3.params.wg.size = 256; rw [hAdv.1]; exact h2Inv.wg_size
      wv_size := by change rec3.params.wv.size = 256; rw [hAdv.1]; exact h2Inv.wv_size
      vBg_size := by change rec3.traces.vBg.size = 16; rw [hAdv.2.1]; exact h2Inv.vBg_size
      vBv_size := by change rec3.traces.vBv.size = 16; rw [hAdv.2.2.1]; exact h2Inv.vBv_size
      vWg_size := by change rec3.traces.vWg.size = 256; rw [hAdv.2.2.2.1]; exact h2Inv.vWg_size
      vWv_size := by change rec3.traces.vWv.size = 256; rw [hAdv.2.2.2.2.1]; exact h2Inv.vWv_size
      bv_odd_zero := fun i hO => by
        change IsZero32 (getB32 rec3.params.bv i); rw [hAdv.1]; exact h2Inv.bv_odd_zero i hO
      hCur_odd_zero := fun i hO => by
        rw [hDynHCur]; exact hRecOdd i hO
      hCur_finite := fun i => by
        rw [hDynHCur]; exact hRecF i
      vBg_odd_zero := fun i hO => by
        change IsZero32 (getB32 rec3.traces.vBg i); rw [hAdv.2.1]; exact h2Inv.vBg_odd_zero i hO
      vBv_odd_zero := fun i hO => by
        change IsZero32 (getB32 rec3.traces.vBv i); rw [hAdv.2.2.1]; exact h2Inv.vBv_odd_zero i hO
      vWg_zero := fun idx => by
        change IsZero32 (getB32 rec3.traces.vWg idx); rw [hAdv.2.2.2.1]; exact h2Inv.vWg_zero idx
      vWv_zero := fun idx => by
        change IsZero32 (getB32 rec3.traces.vWv idx)
        rw [hAdv.2.2.2.2.1]; exact h2Inv.vWv_zero idx
      eWg_zero := hAdv.2.2.2.2.2.2.1
      eWv_zero := hAdv.2.2.2.2.2.2.2.1
      wg_zero := fun idx => by
        change IsZero32 (getB32 rec3.params.wg idx); rw [hAdv.1]; exact h2Inv.wg_zero idx
      wv_zero := fun idx => by
        change IsZero32 (getB32 rec3.params.wv idx); rw [hAdv.1]; exact h2Inv.wv_zero idx
      prev_inv := fun pr' hEq => by
        cases Option.some.inj hEq
        refine ⟨fun i => by rw [hObs i]; exact isZero32_zero, hB.1, hB.2.1, hB.2.2,
          fun i => by rw [hDynHCur]; exact hRecF i,
          fun i hO => by rw [hDynHCur]; exact hRecOdd i hO⟩ }

end AcornVerif.V2.CsluBridge
