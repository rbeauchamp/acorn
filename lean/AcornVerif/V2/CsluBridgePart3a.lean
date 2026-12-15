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
  have hPost : ∀ (st2 : Acorn.Cslu.CsluState w),
      st2.cfg = Acorn.Cslu.Config.forWire w →
      st2.stepCount = s.stepCount →
      st2.gtAccrualP0 = .zero → st2.gtAccrualP1 = .zero →
      st2.actRng = sel.2 →
      CsluZeroObsInv w st2 →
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
    intro st2 h2Cfg h2Step h2P0 h2P1 h2Rng h2Inv
    unfold Acorn.Cslu.stepCorePostLearnCosted
    simp only [costedBind_val, CostedWith.op_val]
    have hGUnit : ∀ i, i < 16 → (getB32 fwdRec.1 i).Finite ∧
        0 ≤ numerical32 (getB32 fwdRec.1 i) ∧ numerical32 (getB32 fwdRec.1 i) ≤ 1 := fun i hi => by
      rw [(hRec.1 i hi).1]
      have hU := AcornVerif.Intent.CsluImplementation.unitAct32_props
        (admit32 (getB32 s.mem.params.bg i))
      exact ⟨hU.1, hU.2.1, hU.2.2.1⟩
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
          rw [hDynHCur]; exact hRec.2.2 i hO
        hCur_finite := fun i => by
          rw [hDynHCur]; exact hRec.2.1 i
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
            fun i => by rw [hDynHCur]; exact hRec.2.1 i,
            fun i hO => by rw [hDynHCur]; exact hRec.2.2 i hO⟩ }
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

end AcornVerif.V2.CsluBridge
