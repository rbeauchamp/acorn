module

public import AcornVerif.V2.CsluBridgePart3a1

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

theorem csluStep_zeroObs_inv (w : WireInterface) (s : Acorn.Cslu.CsluState w)
    (p : PolyPercept w.iface)
    (hInv : CsluZeroObsInv w s)
    (hStepLt : s.stepCount < 127)
    (hTok : p.obs.tokens = [])
    (hMask : ∀ i : Fin w.iface.maxScalars, p.obs.scalarMask.get i = false)
    (_hBiasB : ∀ a : Fin w.iface.maxActions.word.toNat,
      (getB32 s.head.wBias a.val).Finite ∧ |numerical32 (getB32 s.head.wBias a.val)| ≤ 512)
    (hBvB : ∀ i, i < 16 → (getB32 s.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s.mem.params.bv i)| ≤ 3) :
    let res := Acorn.Cslu.csluStep w s p
    let obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
      s.cfg.baseCfg p.obs).val
    let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obs).val
    let fwdB := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdRec.2.2).val
    let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s
      obs fwdB.1 fwdRec.2.2).val
    let act := (selectActionRawCosted defaultR2A2CapOps s.cfg.baseCfg qVals p.available
      s.actRng).val.1
    res.1 = act ∧
    CsluZeroObsInv w res.2 ∧
    res.2.actRng = Rng.advance 2 s.actRng ∧
    res.2.stepCount = s.stepCount + 1 ∧
    res.2.mem.dyn.hCur = fwdRec.2.2 ∧
    (∃ pr', res.2.prev = some pr' ∧ pr'.base.action = act ∧
      pr'.base.qVal = getB32 qVals act.val ∧ pr'.prevH = fwdRec.2.2) ∧
    (s.prev = none →
      res.2.sigmaR = s.sigmaR ∧ res.2.head = s.head ∧ res.2.memHead = s.memHead ∧
      res.2.mem.params = s.mem.params ∧
      res.2.mem.traces.vBg = s.mem.traces.vBg ∧
      ((∀ i, i < 16 → IsZero32 (getB32 fwdRec.2.1 i) ∧ IsZero32 (getB32 s.mem.dyn.hCur i) ∧
          IsZero32 (getB32 s.mem.traces.eBg i)) →
        ∀ i, i < 16 → IsZero32 (getB32 res.2.mem.traces.eBg i))) ∧
    (∀ pr, s.prev = some pr →
      let upd := r2a2BiasScalarStep s.sigmaR (getB32 s.head.wBias pr.base.action.val)
        (getB32 s.head.betaBias pr.base.action.val) (getB32 s.head.hBias pr.base.action.val)
        (getB32 s.head.vBias pr.base.action.val) p.reward (getB32 qVals act.val) pr.base.qVal
      res.2.sigmaR = upd.1 ∧
      getB32 res.2.head.wBias pr.base.action.val = upd.2.1 ∧
      getB32 res.2.head.betaBias pr.base.action.val = upd.2.2.1 ∧
      getB32 res.2.head.hBias pr.base.action.val = upd.2.2.2.1 ∧
      getB32 res.2.head.vBias pr.base.action.val = upd.2.2.2.2 ∧
      (∀ a : Fin w.iface.maxActions.word.toNat, a ≠ pr.base.action →
        getB32 res.2.head.wBias a.val = getB32 s.head.wBias a.val ∧
        getB32 res.2.head.betaBias a.val = getB32 s.head.betaBias a.val ∧
        getB32 res.2.head.hBias a.val = getB32 s.head.hBias a.val ∧
        getB32 res.2.head.vBias a.val = getB32 s.head.vBias a.val) ∧
      ((∀ i, i < 16 → IsZero32 (getB32 pr.prevH i)) →
        ∀ idx, (getB32 res.2.memHead.wMem idx).Finite ∧
          numerical32 (getB32 res.2.memHead.wMem idx) =
            numerical32 (getB32 s.memHead.wMem idx)) ∧
      (∀ i, i < 16 → (getB32 res.2.mem.params.bv i).Finite ∧
        |numerical32 (getB32 res.2.mem.params.bv i) -
          numerical32 (getB32 s.mem.params.bv i)| ≤ 502 / 10000) ∧
      ((∀ i, i < 16 → IsZero32 (getB32 s.mem.traces.eBg i) ∧
          IsZero32 (getB32 s.mem.traces.vBg i) ∧
          (getB32 s.mem.params.bg i).Finite ∧
          -5 ≤ numerical32 (getB32 s.mem.params.bg i) ∧
          numerical32 (getB32 s.mem.params.bg i) ≤ 4) →
        ∀ i, i < 16 → (getB32 res.2.mem.params.bg i).Finite ∧
          numerical32 (getB32 res.2.mem.params.bg i) =
            numerical32 (getB32 s.mem.params.bg i))) := by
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
  have hRec := recForward_zeroObs s.cfg s.mem obs (by rw [hCfg]; rfl) hObs
    hInv.bv_odd_zero hInv.hCur_odd_zero
  set fwdB := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdRec.2.2).val
  have hB := forwardBankCslu_zeroObs s obs fwdRec.2.2 hInv hObs hRec.2.1 hRec.2.2
  set qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps
    s obs fwdB.1 fwdRec.2.2).val
  set sel := (selectActionRawCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
    s.cfg.baseCfg qVals p.available s.actRng).val
  have hSelEq : sel = (selectActionRawCosted defaultR2A2CapOps s.cfg.baseCfg qVals p.available
      s.actRng).val := rfl
  have hLeg : p.available.allowed[sel.1] = true :=
    selectActionRaw_legal w s.cfg.baseCfg qVals p.available s.actRng
  have hRng : sel.2 = Rng.advance 2 s.actRng :=
    selectActionRaw_rng w s.cfg.baseCfg qVals p.available s.actRng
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
  have hActOuter : p.available.allowed[(Acorn.Cslu.stepCoreUpdateCsluCosted
      Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps w s obs fwdRec.1 fwdRec.2.1 fwdRec.2.2 fwdB.1 fwdB.2.1
      fwdB.2.2 sel.1 (getB32 qVals sel.1.val) sel.2
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward)).val.1] = true := by
    unfold Acorn.Cslu.stepCoreUpdateCsluCosted Acorn.Cslu.stepCorePostLearnCosted
    simp only [costedBind_val, CostedWith.op_val]; exact hLeg
  have hActEq : (Acorn.Cslu.stepCoreUpdateCsluCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps w s obs fwdRec.1 fwdRec.2.1 fwdRec.2.2 fwdB.1 fwdB.2.1
      fwdB.2.2 sel.1 (getB32 qVals sel.1.val) sel.2
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward)).val.1 = sel.1 := by
    unfold Acorn.Cslu.stepCoreUpdateCsluCosted Acorn.Cslu.stepCorePostLearnCosted
    simp only [costedBind_val, CostedWith.op_val]
  rw [ite_eq_left hActOuter, hActEq]
  have hGUnit : ∀ i, i < 16 → (getB32 fwdRec.1 i).Finite ∧
      0 ≤ numerical32 (getB32 fwdRec.1 i) ∧ numerical32 (getB32 fwdRec.1 i) ≤ 1 := fun i hi => by
    rw [(hRec.1 i hi).1]
    have hU := AcornVerif.Intent.CsluImplementation.unitAct32_props
      (admit32 (getB32 s.mem.params.bg i))
    exact ⟨hU.1, hU.2.1, hU.2.2.1⟩
  have hPost := fun st2 =>
    csluStep_zeroObs_postLearn w s st2 obs fwdRec fwdB qVals sel hStepLt hObs hGUnit
      hRec.2.1 hRec.2.2 hB hRng
  have hStrip : ∀ (st : Acorn.Cslu.CsluState w), st.cfg = s.cfg →
      ({ st with cfg := s.cfg } : Acorn.Cslu.CsluState w) = st := fun st hc => by
    cases st; simp only at hc; subst hc; rfl
  unfold Acorn.Cslu.stepCoreUpdateCsluCosted
  rw [costedBind_val]
  cases hPrev : s.prev with
  | none =>
    simp only [CostedWith.pure_val]
    have hP := hPost { s with actRng := sel.2, prev := none } hCfg rfl hInv.gtP0_zero
      hInv.gtP1_zero rfl { hInv with prev_inv := fun _ h => by cases h }
    rw [hStrip _ (hP.1.trans hCfg.symm)]
    exact ⟨rfl, hP.2.2.2.2.2.2.2.2.2.2.2.2.2, hP.2.1, hP.2.2.1,
      hP.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.1,
      fun _ => ⟨hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.1,
        hP.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
      fun _ h => by cases h⟩
  | some pr =>
    simp only [costedBind_val, CostedWith.op_val]
    obtain ⟨hPrObs, hPrFeats, hPrP, hPrQ, hPrHF, hPrHOdd⟩ := hInv.prev_inv pr hPrev
    set rn := applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
      s.cfg.baseCfg s.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward)
    set st1 : Acorn.Cslu.CsluState w :=
      { s with actRng := sel.2, sigmaR := rn.1, prev := some pr }
    set st2 := (Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps st1 pr rn.2 (getB32 qVals sel.1.val)).val
    have hTdBnd := b32_project_256_finite_bound
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
        (rn.2.add ((st1.cfg.baseCfg.gamma.mul (getB32 qVals sel.1.val)).sub pr.base.qVal)))
    set td := (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (rn.2.add ((st1.cfg.baseCfg.gamma.mul (getB32 qVals sel.1.val)).sub pr.base.qVal))).project
      Acorn.Cslu.defaultTdClip
    have hTdF : td.Finite := hTdBnd.1
    have hTdB : |numerical32 td| ≤ 256 := hTdBnd.2
    have hPaLt : pr.base.action.val < w.iface.maxActions.word.toNat := pr.base.action.isLt
    have hJP := computeJPrev_odd_zero st1.cfg hCfg st1.memHead.wMem st1.head.wNl st1.cross.gateWMem
      pr.base.pPre pr.base.qPre pr.base.action.val hInv.wNl_finite hInv.wMem_odd_zero
      hInv.gateWMem_finite hPrP
    have hLinB := updateBlockBetas_props w st1.cfg hCfg .linear (Or.inl rfl)
      st1.cfg.baseCfg.obsDim (pr.base.action.val * st1.cfg.baseCfg.obsDim) td pr.base.obs
      st1.head.betaLin st1.head.hLin st1.head.vLin (by
        rw [hInv.betaLin_size, hCfg]
        change pr.base.action.val * 64 + 64 ≤ w.iface.maxActions.word.toNat * 64
        have h1 : (pr.base.action.val + 1) * 64 ≤ w.iface.maxActions.word.toNat * 64 :=
          Nat.mul_le_mul_right 64 (by omega)
        linarith)
    have hNlB := updateBlockBetas_props w st1.cfg hCfg .nonlinear (Or.inr rfl)
      st1.cfg.baseCfg.bankSize (pr.base.action.val * st1.cfg.baseCfg.bankSize) td pr.base.feats
      st1.head.betaNl st1.head.hNl st1.head.vNl (by
        rw [hInv.betaNl_size, hCfg]
        change pr.base.action.val * 64 + 64 ≤ w.iface.maxActions.word.toNat * 64
        have h1 : (pr.base.action.val + 1) * 64 ≤ w.iface.maxActions.word.toNat * 64 :=
          Nat.mul_le_mul_right 64 (by omega)
        linarith)
    have hMem16 : st1.cfg.memUnits = 16 := by change s.cfg.memUnits = 16; rw [hCfg]; rfl
    have hMemB := updateBlockBetas_props w st1.cfg hCfg .linear (Or.inl rfl)
      16 (pr.base.action.val * 16) td pr.prevH
      st1.memHead.betaMem st1.memHead.hMem st1.memHead.vMem (by
        rw [hInv.betaMem_size]
        have h1 : (pr.base.action.val + 1) * 16 ≤ w.iface.maxActions.word.toNat * 16 :=
          Nat.mul_le_mul_right 16 (by omega)
        linarith)
    have hWLinP := updateWeightSlice_isZero_preserves
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps st1.cfg) rfl rfl td _
      st1.cfg.baseCfg.obsDim (pr.base.action.val * st1.cfg.baseCfg.obsDim) pr.base.obs
      st1.head.wLin _ st1.head.hLin hTdF hTdB hLinB.2.1 hLinB.2.2.1 hLinB.2.2.2.1 hLinB.2.2.2.2
      (fun idx => ⟨(hInv.wLin_zero idx).1, by rw [(hInv.wLin_zero idx).2, abs_zero]; norm_num⟩)
      (fun i _ => hPrObs i)
    have hWNlP := updateWeightSlice_isZero_preserves
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps st1.cfg) rfl rfl td _
      st1.cfg.baseCfg.bankSize (pr.base.action.val * st1.cfg.baseCfg.bankSize) pr.base.feats
      st1.head.wNl _ st1.head.hNl hTdF hTdB hNlB.2.1 hNlB.2.2.1 hNlB.2.2.2.1 hNlB.2.2.2.2
      (fun idx => ⟨hInv.wNl_finite idx, hInv.wNl_bound idx⟩)
      (fun i _ => hPrFeats i)
    have hWMemOdd := updateWeightSlice_odd_preserves
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps st1.cfg) rfl rfl td _
      (pr.base.action.val * 16) pr.prevH st1.memHead.wMem _ st1.memHead.hMem
      hTdF hTdB hMemB.2.1 hMemB.2.2.1 hMemB.2.2.2.1 hMemB.2.2.2.2
      (fun i _ hO => hPrHOdd i hO) (Nat.mul_mod_left _ 16)
      (fun idx => ⟨hInv.wMem_finite idx, hInv.wMem_bound idx⟩) hInv.wMem_odd_zero
    have hSpBank := updateBankBackprop_zeroObs w st1.cfg hCfg st1.sparse st1.cross st1.head.wNl
      pr td hTdF hInv.valB_zero hInv.gateB_zero hInv.vSp_zero hInv.gateWMem_finite
      hInv.gateWMem_even_zero hInv.wNl_pool0_zero hPrP hPrQ hPrHF
    have hRecLearn := recLearn_zeroObs w st1.cfg hCfg st1.mem
      (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps st1.cfg st1.memHead.wMem
        st1.head.wNl st1.cross.gateWMem pr.base.pPre pr.base.qPre pr.base.action.val).val td
      hInv.bv_size hInv.bg_size hInv.wg_size hInv.wv_size hInv.vBg_size hInv.vBv_size
      hInv.vWg_size hInv.vWv_size hInv.bv_odd_zero hInv.vBg_odd_zero hInv.vBv_odd_zero
      hInv.vWg_zero hInv.vWv_zero hInv.eWg_zero hInv.eWv_zero hInv.wg_zero hInv.wv_zero hJP hBvB
    have hSt2Inv : CsluZeroObsInv w st2 := by
      have hSt1Cfg : st1.cfg = Acorn.Cslu.Config.forWire w := hCfg
      have hWb : st1.cfg.baseCfg.weightBound = defaultWeightBound := by rw [hSt1Cfg]; rfl
      unfold st2 Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.updateReadoutCsluCosted
      simp only [costedBind_val, CostedWith.op_val]
      rw [hWb, hMem16]
      exact
        { cfg_eq := hCfg
          gtP0_zero := hInv.gtP0_zero
          gtP1_zero := hInv.gtP1_zero
          valB_zero := hSpBank.1
          gateB_zero := hSpBank.2.1
          vSp_zero := hSpBank.2.2.1
          wLin_zero := fun i => ⟨(hWLinP.2 i).1, (hWLinP.2 i).2.trans (hInv.wLin_zero i).2⟩
          wNl_pool0_zero := fun a u hu =>
            ⟨(hWNlP.2 _).1, (hWNlP.2 _).2.trans (hInv.wNl_pool0_zero a u hu).2⟩
          wNl_finite := fun i => (hWNlP.2 i).1
          wNl_bound := fun i => by rw [(hWNlP.2 i).2]; exact hInv.wNl_bound i
          wBias_size := (setB32_size_eq _ _ _).trans hInv.wBias_size
          betaBias_size := (setB32_size_eq _ _ _).trans hInv.betaBias_size
          hBias_size := (setB32_size_eq _ _ _).trans hInv.hBias_size
          vBias_size := (setB32_size_eq _ _ _).trans hInv.vBias_size
          betaLin_size := hLinB.1.trans hInv.betaLin_size
          betaNl_size := hNlB.1.trans hInv.betaNl_size
          betaMem_size := hMemB.1.trans hInv.betaMem_size
          wMem_size := hWMemOdd.1.trans hInv.wMem_size
          wMem_finite := fun i => (hWMemOdd.2.1 i).1
          wMem_bound := fun i => (hWMemOdd.2.1 i).2
          gateWMem_finite := hSpBank.2.2.2.1
          gateWMem_even_zero := hSpBank.2.2.2.2
          wMem_odd_zero := fun a i hi hO => hWMemOdd.2.2 a i hi hO
          bv_size := hRecLearn.1
          bg_size := hRecLearn.2.1
          wg_size := hRecLearn.2.2.1
          wv_size := hRecLearn.2.2.2.1
          vBg_size := hRecLearn.2.2.2.2.1
          vBv_size := hRecLearn.2.2.2.2.2.1
          vWg_size := hRecLearn.2.2.2.2.2.2.1
          vWv_size := hRecLearn.2.2.2.2.2.2.2.1
          bv_odd_zero := hRecLearn.2.2.2.2.2.2.2.2.2.2.1
          hCur_odd_zero := fun i hO => by
            rw [hRecLearn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hInv.hCur_odd_zero i hO
          hCur_finite := fun i => by
            rw [hRecLearn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hInv.hCur_finite i
          vBg_odd_zero := hRecLearn.2.2.2.2.2.2.2.2.2.2.2.1
          vBv_odd_zero := hRecLearn.2.2.2.2.2.2.2.2.2.2.2.2.1
          vWg_zero := hRecLearn.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          vWv_zero := hRecLearn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          eWg_zero := fun idx => by
            rw [hRecLearn.2.2.2.2.2.2.2.2.1]; exact hInv.eWg_zero idx
          eWv_zero := fun idx => by
            rw [hRecLearn.2.2.2.2.2.2.2.2.2.1]; exact hInv.eWv_zero idx
          wg_zero := hRecLearn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          wv_zero := hRecLearn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          prev_inv := fun pr' hE => hInv.prev_inv pr' (hPrev.trans hE) }
    have hSt2Fields : st2.cfg = Acorn.Cslu.Config.forWire w ∧ st2.stepCount = s.stepCount ∧
        st2.gtAccrualP0 = .zero ∧ st2.gtAccrualP1 = .zero ∧ st2.actRng = sel.2 := by
      unfold st2 Acorn.Cslu.learnFromPrevCsluCosted; simp only [costedBind_val, CostedWith.op_val]
      exact ⟨hCfg, rfl, hInv.gtP0_zero, hInv.gtP1_zero, rfl⟩
    have hP := hPost st2 hSt2Fields.1 hSt2Fields.2.1 hSt2Fields.2.2.1 hSt2Fields.2.2.2.1
      hSt2Fields.2.2.2.2 hSt2Inv
    rw [hStrip _ (hP.1.trans hCfg.symm)]
    refine ⟨rfl, hP.2.2.2.2.2.2.2.2.2.2.2.2.2, hP.2.1, hP.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.1,
      hP.2.2.2.2.2.2.2.2.2.2.2.1, (fun h => by cases h), ?_⟩
    · intro pr' hEqPr
      cases Option.some.inj hEqPr
      have hBiasEq :
          let upd := r2a2BiasScalarStep s.sigmaR (getB32 s.head.wBias pr.base.action.val)
            (getB32 s.head.betaBias pr.base.action.val) (getB32 s.head.hBias pr.base.action.val)
            (getB32 s.head.vBias pr.base.action.val) p.reward (getB32 qVals sel.1.val) pr.base.qVal
          st2.sigmaR = upd.1 ∧
          getB32 st2.head.wBias pr.base.action.val = upd.2.1 ∧
          getB32 st2.head.betaBias pr.base.action.val = upd.2.2.1 ∧
          getB32 st2.head.hBias pr.base.action.val = upd.2.2.2.1 ∧
          getB32 st2.head.vBias pr.base.action.val = upd.2.2.2.2 ∧
          (∀ a : Fin w.iface.maxActions.word.toNat, a ≠ pr.base.action →
            getB32 st2.head.wBias a.val = getB32 s.head.wBias a.val ∧
            getB32 st2.head.betaBias a.val = getB32 s.head.betaBias a.val ∧
            getB32 st2.head.hBias a.val = getB32 s.head.hBias a.val ∧
            getB32 st2.head.vBias a.val = getB32 s.head.vBias a.val) := by
        unfold st2 Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.updateReadoutCsluCosted
          r2a2BiasScalarStep
        simp only [costedBind_val, CostedWith.op_val]
        have hBaseCfg : st1.cfg.baseCfg = Config.forWire w := by
          change s.cfg.baseCfg = Config.forWire w; rw [hCfg, csluForWire_baseCfg]
        have hRnEq : rn =
            (let rewAdm := admit32 p.reward
             let ar := abs32 rewAdm
             if ar == .zero then (s.sigmaR, .zero)
             else
               let sigmaR' := maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV
                 s.sigmaR ar
               (sigmaR', maxEmaNorm defaultR2A2CapOps defaultNormMin rewAdm sigmaR')) := by
          unfold rn
          rw [applyRewNorm_r2a2OpsFor_eq, admitCsluOp_default_eq, hCfg, csluForWire_baseCfg]
          unfold applyRewNorm; dsimp only
          rw [cfgForWire_lambdaV, cfgForWire_oneMinusLambdaV, cfgForWire_normMin]
        have hBetaB : ∀ x y, updateBeta32 st1.cfg.baseCfg .bias x y =
            ((admit32 x).add (admit32 y)).saturate defaultBetaMin r2a2BetaBiasMaxConst := by
          intro x y; unfold updateBeta32
          rw [hBaseCfg, cfgForWire_betaMin, Config.betaMaxOf, cfgForWire_betaMaxBias]
        have hCfgB : st1.cfg.baseCfg.gamma = defaultGamma ∧
            st1.cfg.baseCfg.etaBias = defaultEtaBias ∧
            st1.cfg.baseCfg.weightBound = defaultWeightBound ∧
            st1.cfg.baseCfg.lambdaV = defaultLambdaV ∧
            st1.cfg.baseCfg.oneMinusLambdaV = defaultOneMinusLambdaV ∧
            st1.cfg.baseCfg.normMin = defaultNormMin ∧
            st1.cfg.baseCfg.metaStep = defaultMetaStep ∧
            st1.cfg.baseCfg.itoKappa = defaultItoKappa := by
          rw [hBaseCfg]
          exact ⟨cfgForWire_gamma w, cfgForWire_etaBias w, cfgForWire_weightBound w,
            cfgForWire_lambdaV w, cfgForWire_oneMinusLambdaV w, cfgForWire_normMin w,
            cfgForWire_metaStep w, cfgForWire_itoKappa w⟩
        have hPaWB : pr.base.action.val < s.head.wBias.size := by rw [hInv.wBias_size]; exact hPaLt
        have hPaBB : pr.base.action.val < s.head.betaBias.size := by
          rw [hInv.betaBias_size]; exact hPaLt
        have hPaHB : pr.base.action.val < s.head.hBias.size := by rw [hInv.hBias_size]; exact hPaLt
        have hPaVB : pr.base.action.val < s.head.vBias.size := by rw [hInv.vBias_size]; exact hPaLt
        refine ⟨by exact congrArg Prod.fst hRnEq, ?_, ?_, ?_, ?_, fun a hNe => ?_⟩
        · rw [getB32_setB32_eq _ _ _ hPaWB, computeDb_r2a2OpsFor_eq]
          simp only [computeDb, admitCsluOp_default_eq, hBetaB, hCfgB, hRnEq,
            Acorn.Cslu.defaultTdClip]; rfl
        · rw [getB32_setB32_eq _ _ _ hPaBB, computeDb_r2a2OpsFor_eq]
          simp only [computeDb, admitCsluOp_default_eq, hBetaB, hCfgB, hRnEq,
            Acorn.Cslu.defaultTdClip]; rfl
        · rw [getB32_setB32_eq _ _ _ hPaHB, computeDb_r2a2OpsFor_eq]
          simp only [computeDb, admitCsluOp_default_eq, hBetaB, hCfgB, hRnEq,
            Acorn.Cslu.defaultTdClip]; rfl
        · rw [getB32_setB32_eq _ _ _ hPaVB, computeDb_r2a2OpsFor_eq]
          simp only [computeDb, admitCsluOp_default_eq, hCfgB, hRnEq, Acorn.Cslu.defaultTdClip]
          rfl
        · have hVNe : a.val ≠ pr.base.action.val := fun h => hNe (Fin.ext h)
          exact ⟨getB32_setB32_ne _ _ _ _ hVNe, getB32_setB32_ne _ _ _ _ hVNe,
            getB32_setB32_ne _ _ _ _ hVNe, getB32_setB32_ne _ _ _ _ hVNe⟩
      refine ⟨hP.2.2.2.1.trans hBiasEq.1,
        by rw [hP.2.2.2.2.1]; exact hBiasEq.2.1,
        by rw [hP.2.2.2.2.1]; exact hBiasEq.2.2.1,
        by rw [hP.2.2.2.2.1]; exact hBiasEq.2.2.2.1,
        by rw [hP.2.2.2.2.1]; exact hBiasEq.2.2.2.2.1,
        fun a hNe => by rw [hP.2.2.2.2.1]; exact hBiasEq.2.2.2.2.2 a hNe,
        fun hPrevH0 idx => ?_,
        fun i hi => by
          rw [hP.2.2.2.2.2.2.2.2.1]
          unfold st2 Acorn.Cslu.learnFromPrevCsluCosted
          simp only [costedBind_val, CostedWith.op_val]
          exact hRecLearn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi,
        fun hBgZ i hi => by
          rw [hP.2.2.2.2.2.2.2.2.1]
          unfold st2 Acorn.Cslu.learnFromPrevCsluCosted
          simp only [costedBind_val, CostedWith.op_val]
          exact hRecLearn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hBgZ i hi⟩
      rw [hP.2.2.2.2.2.1]
      have hWb : st1.cfg.baseCfg.weightBound = defaultWeightBound := by
        change s.cfg.baseCfg.weightBound = defaultWeightBound; rw [hCfg]; rfl
      unfold st2 Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.updateReadoutCsluCosted
      simp only [costedBind_val, CostedWith.op_val]
      rw [hWb, hMem16]
      have hWMemKeep := updateWeightSlice_isZero_preserves
        (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps st1.cfg) rfl rfl td _
        16 (pr.base.action.val * 16) pr.prevH
        st1.memHead.wMem _ st1.memHead.hMem hTdF hTdB hMemB.2.1 hMemB.2.2.1 hMemB.2.2.2.1
        hMemB.2.2.2.2 (fun i => ⟨hInv.wMem_finite i, hInv.wMem_bound i⟩)
        (fun i hi => hPrevH0 i hi)
      exact hWMemKeep.2 idx

end AcornVerif.V2.CsluBridge
