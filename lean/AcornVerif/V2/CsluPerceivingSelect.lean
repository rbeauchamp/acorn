module

public import AcornVerif.V2.CsluPerceivingRep

@[expose] public section

namespace AcornVerif.V2.CsluPerceiving

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluZeroObs
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)

private theorem stepCorePostLearn_noGt_perc
    (st2 : Acorn.Cslu.CsluState perceivingProbeWireInterface)
    (obs fwdG fwdV fwdHNext feats pPre qPre : Array Binary32)
    (act : Fin 2) (qAct : Binary32)
    (hCfg : st2.cfg = Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
    (hStepLt : st2.stepCount < 127)
    (hAcc0 : st2.gtAccrualP0 = .zero) (hAcc1 : st2.gtAccrualP1 = .zero) :
    let rec3 := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.mem
      obs fwdG fwdV fwdHNext).val
    let out := (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface st2 obs fwdG fwdV fwdHNext
      feats pPre qPre act qAct).val
    out.1 = act ∧
    out.2.cfg = st2.cfg ∧
    out.2.actRng = st2.actRng ∧
    out.2.stepCount = st2.stepCount + 1 ∧
    out.2.gtAccrualP0 = .zero ∧
    out.2.gtAccrualP1 = .zero ∧
    out.2.sigmaR = st2.sigmaR ∧
    out.2.head = st2.head ∧
    out.2.memHead = st2.memHead ∧
    out.2.sparse = st2.sparse ∧
    out.2.cross = st2.cross ∧
    out.2.mem.params = rec3.params ∧
    out.2.mem.traces = rec3.traces ∧
    out.2.mem.dyn.hCur = fwdHNext ∧
    out.2.prev = some { base := { obs := obs, feats := feats, pPre := pPre,
                                  qPre := qPre, action := act, qVal := qAct },
                        prevH := fwdHNext } := by
  dsimp only
  unfold Acorn.Cslu.stepCorePostLearnCosted
  simp only [costedBind_val, CostedWith.op_val]
  have hRec3HCur : (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.mem
      obs fwdG fwdV fwdHNext).val.dyn.hCur = fwdHNext := by
    unfold Acorn.Cslu.recAdvanceTracesCosted; simp only [costedBind_val, CostedWith.op_val]
  have hGtZero : ∀ (st : Acorn.Cslu.CsluState perceivingProbeWireInterface)
      (uStart count : Nat) (isCross : Bool),
      st.cfg = Acorn.Cslu.Config.forWire perceivingProbeWireInterface →
      st.stepCount < 128 →
      (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st uStart count .zero isCross).val =
        (st, .zero, none) := by
    intro st uStart count isCross hC hLt
    unfold Acorn.Cslu.runBankGtPoolCosted; dsimp only
    have hMat : ¬ (st.cfg.baseCfg.maturity ≤ st.stepCount) := by
      rw [hC, cslu_perc_cfg_base, cfgForWire_maturity]; omega
    rw [ite_eq_right hMat]
    have hAd0 : Acorn.Cslu.admitNonneg32 Binary32.zero = .zero := by decide
    have hLt1 : Binary32.zero.less Binary32.one = true := by decide
    rw [hAd0, CostedWith.ite_val, ite_eq_left hLt1, CostedWith.op_val]
  have hSlotNo : ∀ (st : Acorn.Cslu.CsluState perceivingProbeWireInterface),
      0 < st.stepCount → st.stepCount < 128 →
      let out := (Acorn.Cslu.recSlotAndCrossGtStepCosted Acorn.Cslu.defaultProposerOps st).val
      out.cfg = st.cfg ∧ out.actRng = st.actRng ∧ out.stepCount = st.stepCount ∧
      out.gtAccrualP0 = st.gtAccrualP0 ∧ out.gtAccrualP1 = st.gtAccrualP1 ∧
      out.sigmaR = st.sigmaR ∧ out.head = st.head ∧ out.memHead = st.memHead ∧
      out.sparse = st.sparse ∧ out.cross = st.cross ∧
      out.mem.params = st.mem.params ∧ out.mem.traces = st.mem.traces ∧
      out.mem.dyn = st.mem.dyn ∧ out.prev = st.prev := by
    intro st hPos hLt; dsimp only
    unfold Acorn.Cslu.recSlotAndCrossGtStepCosted; dsimp only
    rw [costedBind_val, CostedWith.ite_val]
    have hNo : decide (st.stepCount % 128 = 0) = false := decide_eq_false (by omega)
    rw [ite_eq_right (by rw [hNo]; exact Bool.false_ne_true), CostedWith.op_val]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hUnitNo : ∀ (st : Acorn.Cslu.CsluState perceivingProbeWireInterface),
      st.stepCount < 128 →
      let out := (Acorn.Cslu.recUnitGtStepCosted Acorn.Cslu.defaultCsluOps st).val
      out.cfg = st.cfg ∧ out.actRng = st.actRng ∧ out.stepCount = st.stepCount ∧
      out.gtAccrualP0 = st.gtAccrualP0 ∧ out.gtAccrualP1 = st.gtAccrualP1 ∧
      out.sigmaR = st.sigmaR ∧ out.head = st.head ∧ out.memHead = st.memHead ∧
      out.sparse = st.sparse ∧ out.cross = st.cross ∧
      out.mem.params = st.mem.params ∧ out.mem.traces = st.mem.traces ∧
      out.mem.dyn.hCur = st.mem.dyn.hCur ∧ out.prev = st.prev := by
    intro st hLt; dsimp only
    unfold Acorn.Cslu.recUnitGtStepCosted; dsimp only
    rw [costedBind_val, CostedWith.ite_val]
    have hNo : decide (6000 ≤ st.stepCount ∧ st.stepCount % 2500 = 0) = false :=
      decide_eq_false (by omega)
    rw [ite_eq_right (by rw [hNo]; exact Bool.false_ne_true), CostedWith.op_val]
    have hH : (Acorn.Cslu.updateRecUnitStatsCosted st.cfg 2 st.mem st.memHead.wMem st.head.wNl
        st.cross.gateWMem).val.hCur = st.mem.dyn.hCur := by
      unfold Acorn.Cslu.updateRecUnitStatsCosted; simp only [costedBind_val, CostedWith.op_val]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hH, rfl⟩
  set rec3 := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.mem
    obs fwdG fwdV fwdHNext).val
  set gBcast := (Acorn.Cslu.pickGBcastCosted st2.cfg rec3.dyn.recUtil fwdG).val
  set prop3 := (Acorn.Cslu.proposerAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.prop
    obs gBcast).val
  set stats3 := (Acorn.Cslu.updateBankUtilitiesCsluCosted st2.cfg 2 st2.head.wNl feats
    rec3.dyn.hCur st2.stats).val
  let st3 : Acorn.Cslu.CsluState perceivingProbeWireInterface :=
    { st2 with mem := rec3, prop := prop3, stats := stats3, stepCount := st2.stepCount + 1 }
  have hG1 : (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st3 0
      (st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false).val = (st3, .zero, none) := by
    have hA0 : st3.gtAccrualP0 = .zero := hAcc0
    rw [hA0]; exact hGtZero st3 _ _ false hCfg (by change st2.stepCount + 1 < 128; omega)
  have hG2 : (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps
      { st3 with gtAccrualP0 := .zero } (st3.cfg.baseCfg.bankSize / 2)
      (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP1 true).val =
      ({ st3 with gtAccrualP0 := .zero }, .zero, none) := by
    have hA1 : st3.gtAccrualP1 = .zero := hAcc1
    have h0 := hGtZero { st3 with gtAccrualP0 := .zero } (st3.cfg.baseCfg.bankSize / 2)
      (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) true hCfg
      (by change st2.stepCount + 1 < 128; omega)
    exact (congrArg (fun x => (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps
      { st3 with gtAccrualP0 := .zero } (st3.cfg.baseCfg.bankSize / 2)
      (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) x true).val) hA1).trans h0
  change let p1 := (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps st3 0
      (st3.cfg.baseCfg.bankSize / 2) st3.gtAccrualP0 false).val
    let p2 := (Acorn.Cslu.runBankGtPoolCosted Acorn.Cslu.defaultCsluOps
      { p1.1 with gtAccrualP0 := p1.2.1 } (st3.cfg.baseCfg.bankSize / 2)
      (st3.cfg.baseCfg.bankSize - st3.cfg.baseCfg.bankSize / 2) p1.1.gtAccrualP1 true).val
    let st6 := (Acorn.Cslu.recSlotAndCrossGtStepCosted Acorn.Cslu.defaultProposerOps
      { p2.1 with gtAccrualP1 := p2.2.1 }).val
    let st7 := (Acorn.Cslu.recUnitGtStepCosted Acorn.Cslu.defaultCsluOps st6).val
    let (f1, p1', q1') := match p1.2.2 with
      | none => (feats, pPre, qPre)
      | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero)
    let (f2, p2', q2') := match p2.2.2 with
      | none => (f1, p1', q1')
      | some u => (setB32 f1 u .zero, setB32 p1' u .zero, setB32 q1' u .zero)
    let nextPrev : Acorn.Cslu.CsluPrevRecord 2 :=
      { base := { obs := obs, feats := f2, pPre := p2', qPre := q2', action := act, qVal := qAct },
        prevH := st7.mem.dyn.hCur }
    act = act ∧ st7.cfg = st2.cfg ∧ st7.actRng = st2.actRng ∧
    st7.stepCount = st2.stepCount + 1 ∧ st7.gtAccrualP0 = .zero ∧ st7.gtAccrualP1 = .zero ∧
    st7.sigmaR = st2.sigmaR ∧ st7.head = st2.head ∧ st7.memHead = st2.memHead ∧
    st7.sparse = st2.sparse ∧ st7.cross = st2.cross ∧
    st7.mem.params = rec3.params ∧ st7.mem.traces = rec3.traces ∧
    st7.mem.dyn.hCur = fwdHNext ∧
    some nextPrev = some { base := { obs := obs, feats := feats, pPre := pPre,
                                     qPre := qPre, action := act, qVal := qAct },
                           prevH := fwdHNext }
  dsimp only
  rw [hG1]; dsimp only; rw [hG2]; dsimp only
  have hS6 := hSlotNo { st3 with gtAccrualP0 := .zero, gtAccrualP1 := .zero }
    (by change 0 < st2.stepCount + 1; omega) (by change st2.stepCount + 1 < 128; omega)
  have hS7 := hUnitNo _ (hS6.2.2.1.trans_lt (by change st2.stepCount + 1 < 128; omega))
  have hCurEq : (Acorn.Cslu.recUnitGtStepCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.recSlotAndCrossGtStepCosted Acorn.Cslu.defaultProposerOps
        { st3 with gtAccrualP0 := .zero, gtAccrualP1 := .zero }).val).val.mem.dyn.hCur =
      fwdHNext :=
    hS7.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [hS6.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hRec3HCur)
  exact ⟨rfl, hS7.1.trans hS6.1, hS7.2.1.trans hS6.2.1, hS7.2.2.1.trans hS6.2.2.1,
    hS7.2.2.2.1.trans hS6.2.2.2.1, hS7.2.2.2.2.1.trans hS6.2.2.2.2.1,
    hS7.2.2.2.2.2.1.trans hS6.2.2.2.2.2.1, hS7.2.2.2.2.2.2.1.trans hS6.2.2.2.2.2.2.1,
    hS7.2.2.2.2.2.2.2.1.trans hS6.2.2.2.2.2.2.2.1,
    hS7.2.2.2.2.2.2.2.2.1.trans hS6.2.2.2.2.2.2.2.2.1,
    hS7.2.2.2.2.2.2.2.2.2.1.trans hS6.2.2.2.2.2.2.2.2.2.1,
    hS7.2.2.2.2.2.2.2.2.2.2.1.trans hS6.2.2.2.2.2.2.2.2.2.2.1,
    hS7.2.2.2.2.2.2.2.2.2.2.2.1.trans hS6.2.2.2.2.2.2.2.2.2.2.2.1,
    hCurEq, by rw [hCurEq]⟩

theorem cslu_step_noGt_perc
    (s : Acorn.Cslu.CsluState perceivingProbeWireInterface)
    (p : PolyPercept perceivingProbeWireInterface.iface)
    (hCfg : s.cfg = Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
    (hStepLt : s.stepCount < 127)
    (hAcc0 : s.gtAccrualP0 = .zero) (hAcc1 : s.gtAccrualP1 = .zero) :
    let rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg
    let obs := (encodeObsCosted rOps s.cfg.baseCfg p.obs).val
    let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obs).val
    let fwdBank := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdRec.2.2).val
    let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdBank.1
      fwdRec.2.2).val
    let sel := (@selectActionRawCosted perceivingProbeWireInterface rOps s.cfg.baseCfg qVals
      p.available s.actRng).val
    let act := if p.available.allowed[sel.1] = true then sel.1 else p.available.firstLegal
    let qAct := getB32 qVals act.val
    let rew := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward
    let st2 := match s.prev with
      | none => { s with actRng := sel.2 }
      | some pr =>
        let rn := applyRewNorm rOps s.cfg.baseCfg s.sigmaR rew
        (Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultProposerOps
          { s with actRng := sel.2, sigmaR := rn.1 } pr rn.2 qAct).val
    let rec3 := (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.mem
      obs fwdRec.1 fwdRec.2.1 fwdRec.2.2).val
    let res := Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface s p
    res.1 = act ∧
    res.2.cfg = s.cfg ∧
    res.2.actRng = sel.2 ∧
    res.2.stepCount = s.stepCount + 1 ∧
    res.2.gtAccrualP0 = .zero ∧
    res.2.gtAccrualP1 = .zero ∧
    res.2.sigmaR = st2.sigmaR ∧
    res.2.head = st2.head ∧
    res.2.memHead = st2.memHead ∧
    res.2.sparse = st2.sparse ∧
    res.2.cross = st2.cross ∧
    res.2.mem.params = rec3.params ∧
    res.2.mem.traces = rec3.traces ∧
    res.2.mem.dyn.hCur = fwdRec.2.2 ∧
    res.2.prev = some { base := { obs := obs, feats := fwdBank.1, pPre := fwdBank.2.1,
                                  qPre := fwdBank.2.2, action := act, qVal := qAct },
                        prevH := fwdRec.2.2 } := by
  dsimp only
  let rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg
  let obs := (encodeObsCosted rOps s.cfg.baseCfg p.obs).val
  let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obs).val
  let fwdBank := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdRec.2.2).val
  let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdBank.1
    fwdRec.2.2).val
  let sel := (@selectActionRawCosted perceivingProbeWireInterface rOps s.cfg.baseCfg qVals
    p.available s.actRng).val
  let act := if p.available.allowed[sel.1] = true then sel.1 else p.available.firstLegal
  let qAct := getB32 qVals act.val
  let rew := Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward
  let st2 : Acorn.Cslu.CsluState perceivingProbeWireInterface := match s.prev with
    | none => { s with actRng := sel.2 }
    | some pr =>
      let rn := applyRewNorm rOps s.cfg.baseCfg s.sigmaR rew
      (Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.defaultCsluOps Acorn.Cslu.defaultProposerOps
        { s with actRng := sel.2, sigmaR := rn.1 } pr rn.2 qAct).val
  have hActLeg : p.available.allowed[act] = true := by
    dsimp only [act]; split
    · assumption
    · exact p.available.firstLegal_allowed
  have hSt2F : st2.cfg = s.cfg ∧ st2.actRng = sel.2 ∧ st2.stepCount = s.stepCount ∧
      st2.gtAccrualP0 = .zero ∧ st2.gtAccrualP1 = .zero := by
    dsimp only [st2]
    cases s.prev with
    | none => exact ⟨rfl, rfl, rfl, hAcc0, hAcc1⟩
    | some pr =>
      unfold Acorn.Cslu.learnFromPrevCsluCosted
      simp only [costedBind_val, CostedWith.op_val]
      exact ⟨trivial, trivial, trivial, hAcc0, hAcc1⟩
  have hCore : (Acorn.Cslu.stepCoreCsluCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface s p.obs p.available rew).val =
      (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps
        Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface st2 obs fwdRec.1 fwdRec.2.1
        fwdRec.2.2 fwdBank.1 fwdBank.2.1 fwdBank.2.2 act qAct).val := by
    unfold Acorn.Cslu.stepCoreCsluCosted Acorn.Cslu.stepCoreUpdateCsluCosted
    simp only [costedBind_val, CostedWith.ite_val, CostedWith.pure_val, firstLegalCosted_val]
    cases hPrev : s.prev with
    | none =>
      dsimp only [st2]; simp only [hPrev, CostedWith.pure_val]; rfl
    | some pr =>
      dsimp only [st2]; simp only [hPrev, costedBind_val, CostedWith.op_val]; rfl
  have hPost := stepCorePostLearn_noGt_perc st2 obs fwdRec.1 fwdRec.2.1 fwdRec.2.2
    fwdBank.1 fwdBank.2.1 fwdBank.2.2 act qAct
    (hSt2F.1.trans hCfg) (by rw [hSt2F.2.2.1]; exact hStepLt) hSt2F.2.2.2.1 hSt2F.2.2.2.2
  have hStep : Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface s p =
      (act, { (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps
        Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface st2 obs fwdRec.1 fwdRec.2.1
        fwdRec.2.2 fwdBank.1 fwdBank.2.1 fwdBank.2.2 act qAct).val.2 with cfg := s.cfg }) := by
    rw [Acorn.Cslu.csluWireFactory_step_eq, ← Acorn.Cslu.csluStepCosted_val,
      Acorn.Cslu.csluStepCosted_eq, Acorn.Cslu.csluStepCostedWith_eq]
    simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val, CostedWith.pure_val,
      firstLegalCosted_val]
    cases hSC : (Acorn.Cslu.stepCoreCsluCosted Acorn.Cslu.defaultCsluOps
        Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface s p.obs p.available rew).val with
    | mk aOut sOut =>
      have hEqP : (aOut, sOut) =
          (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps
            Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface st2 obs fwdRec.1 fwdRec.2.1
            fwdRec.2.2 fwdBank.1 fwdBank.2.1 fwdBank.2.2 act qAct).val := hSC.symm.trans hCore
      have hAOut : aOut = act := (congrArg Prod.fst hEqP).trans hPost.1
      have hSOut : sOut = (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps
          Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface st2 obs fwdRec.1 fwdRec.2.1
          fwdRec.2.2 fwdBank.1 fwdBank.2.1 fwdBank.2.2 act qAct).val.2 :=
        congrArg Prod.snd hEqP
      subst hAOut; subst hSOut
      dsimp only
      rw [ite_eq_left hActLeg]
  rw [hStep]
  exact ⟨rfl, rfl, hPost.2.2.1.trans hSt2F.2.1, by rw [hPost.2.2.2.1, hSt2F.2.2.1],
    hPost.2.2.2.2.1, hPost.2.2.2.2.2.1, hPost.2.2.2.2.2.2.1, hPost.2.2.2.2.2.2.2.1,
    hPost.2.2.2.2.2.2.2.2.1, hPost.2.2.2.2.2.2.2.2.2.1, hPost.2.2.2.2.2.2.2.2.2.2.1,
    hPost.2.2.2.2.2.2.2.2.2.2.2.1, hPost.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hPost.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hPost.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem cslu_step_noGt_perc_some
    (s : Acorn.Cslu.CsluState perceivingProbeWireInterface)
    (p : PolyPercept perceivingProbeWireInterface.iface)
    (hCfg : s.cfg = Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
    (hStepLt : s.stepCount < 127)
    (hAcc0 : s.gtAccrualP0 = .zero) (hAcc1 : s.gtAccrualP1 = .zero)
    (obs : Array Binary32)
    (fwdRec : Array Binary32 × Array Binary32 × Array Binary32)
    (fwdBank : Array Binary32 × Array Binary32 × Array Binary32)
    (qVals : Array Binary32)
    (sel : Fin perceivingProbeWireInterface.iface.maxActions.word.toNat × Rng.Xoshiro256)
    (act : Fin perceivingProbeWireInterface.iface.maxActions.word.toNat)
    (pr : Acorn.Cslu.CsluPrevRecord perceivingProbeWireInterface.iface.maxActions.word.toNat)
    (rn : Binary32 × Binary32)
    (st2 : Acorn.Cslu.CsluState perceivingProbeWireInterface)
    (rec3 : Acorn.Cslu.RecState)
    (hObs : obs = (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
      s.cfg.baseCfg p.obs).val)
    (hFwdRec : fwdRec = (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obs).val)
    (hFwdBank : fwdBank = (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obs
      fwdRec.2.2).val)
    (hQVals : qVals = (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s obs
      fwdBank.1 fwdRec.2.2).val)
    (hSel : sel = (@selectActionRawCosted perceivingProbeWireInterface
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg) s.cfg.baseCfg qVals
      p.available s.actRng).val)
    (hAct : (if p.available.allowed[sel.1] = true then sel.1 else p.available.firstLegal) = act)
    (hPr : s.prev = some pr)
    (hRn : applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
      s.cfg.baseCfg s.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward) = rn)
    (hSt2 : st2 = (Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps { s with actRng := sel.2, sigmaR := rn.1 } pr rn.2
      (getB32 qVals act.val)).val)
    (hRec3 : rec3 = (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps st2.cfg st2.mem
      obs fwdRec.1 fwdRec.2.1 fwdRec.2.2).val) :
    let res := Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface s p
    res.1 = act ∧
    res.2.cfg = s.cfg ∧
    res.2.actRng = sel.2 ∧
    res.2.stepCount = s.stepCount + 1 ∧
    res.2.gtAccrualP0 = .zero ∧
    res.2.gtAccrualP1 = .zero ∧
    res.2.sigmaR = st2.sigmaR ∧
    res.2.head = st2.head ∧
    res.2.memHead = st2.memHead ∧
    res.2.sparse = st2.sparse ∧
    res.2.cross = st2.cross ∧
    res.2.mem.params = rec3.params ∧
    res.2.mem.traces = rec3.traces ∧
    res.2.mem.dyn.hCur = fwdRec.2.2 ∧
    res.2.prev = some { base := { obs := obs, feats := fwdBank.1, pPre := fwdBank.2.1,
                                  qPre := fwdBank.2.2, action := act,
                                  qVal := getB32 qVals act.val },
                        prevH := fwdRec.2.2 } := by
  dsimp only
  have hActLeg : p.available.allowed[act] = true := by
    have hLeg0 :
        p.available.allowed[if p.available.allowed[sel.1] = true then sel.1
          else p.available.firstLegal] = true := by
      split
      · assumption
      · exact p.available.firstLegal_allowed
    exact hAct ▸ hLeg0
  have hSt2F : st2.cfg = s.cfg ∧ st2.actRng = sel.2 ∧ st2.stepCount = s.stepCount ∧
      st2.gtAccrualP0 = .zero ∧ st2.gtAccrualP1 = .zero := by
    rw [hSt2]; unfold Acorn.Cslu.learnFromPrevCsluCosted
    simp only [costedBind_val, CostedWith.op_val]
    exact ⟨trivial, trivial, trivial, hAcc0, hAcc1⟩
  have hCore : (Acorn.Cslu.stepCoreCsluCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface s p.obs p.available
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward)).val =
      (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps
        Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface st2 obs fwdRec.1 fwdRec.2.1
        fwdRec.2.2 fwdBank.1 fwdBank.2.1 fwdBank.2.2 act (getB32 qVals act.val)).val := by
    unfold Acorn.Cslu.stepCoreCsluCosted Acorn.Cslu.stepCoreUpdateCsluCosted
    simp only [costedBind_val, CostedWith.ite_val, CostedWith.pure_val, firstLegalCosted_val]
    rw [← hObs, ← hFwdRec, ← hFwdBank, ← hQVals, ← hSel, hAct, hPr]
    simp only [costedBind_val, CostedWith.op_val]
    rw [hRn, ← hPr, ← hSt2]
  have hPost := stepCorePostLearn_noGt_perc st2 obs fwdRec.1 fwdRec.2.1 fwdRec.2.2
    fwdBank.1 fwdBank.2.1 fwdBank.2.2 act (getB32 qVals act.val)
    (hSt2F.1.trans hCfg) (by rw [hSt2F.2.2.1]; exact hStepLt) hSt2F.2.2.2.1 hSt2F.2.2.2.2
  have hStep : Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface s p =
      (act, { (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps
        Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface st2 obs fwdRec.1 fwdRec.2.1
        fwdRec.2.2 fwdBank.1 fwdBank.2.1 fwdBank.2.2 act (getB32 qVals act.val)).val.2
        with cfg := s.cfg }) := by
    rw [Acorn.Cslu.csluWireFactory_step_eq, ← Acorn.Cslu.csluStepCosted_val,
      Acorn.Cslu.csluStepCosted_eq, Acorn.Cslu.csluStepCostedWith_eq]
    simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val, CostedWith.pure_val,
      firstLegalCosted_val]
    cases hSC : (Acorn.Cslu.stepCoreCsluCosted Acorn.Cslu.defaultCsluOps
        Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface s p.obs p.available
        (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward)).val with
    | mk aOut sOut =>
      have hEqP := hSC.symm.trans hCore
      have hAOut : aOut = act := (congrArg Prod.fst hEqP).trans hPost.1
      have hSOut := congrArg Prod.snd hEqP
      subst hAOut; subst hSOut
      dsimp only; rw [ite_eq_left hActLeg]
  rw [hStep]
  exact ⟨rfl, rfl, hPost.2.2.1.trans hSt2F.2.1, by rw [hPost.2.2.2.1, hSt2F.2.2.1],
    hPost.2.2.2.2.1, hPost.2.2.2.2.2.1, hPost.2.2.2.2.2.2.1, hPost.2.2.2.2.2.2.2.1,
    hPost.2.2.2.2.2.2.2.2.1, hPost.2.2.2.2.2.2.2.2.2.1, hPost.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hRec3]; exact hPost.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hRec3]; exact hPost.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hPost.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hPost.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem cslu_step_noGt_perc_none
    (s : Acorn.Cslu.CsluState perceivingProbeWireInterface)
    (p : PolyPercept perceivingProbeWireInterface.iface)
    (hCfg : s.cfg = Acorn.Cslu.Config.forWire perceivingProbeWireInterface)
    (hStepLt : s.stepCount < 127)
    (hAcc0 : s.gtAccrualP0 = .zero) (hAcc1 : s.gtAccrualP1 = .zero)
    (obs : Array Binary32)
    (fwdRec : Array Binary32 × Array Binary32 × Array Binary32)
    (fwdBank : Array Binary32 × Array Binary32 × Array Binary32)
    (qVals : Array Binary32)
    (sel : Fin perceivingProbeWireInterface.iface.maxActions.word.toNat × Rng.Xoshiro256)
    (act : Fin perceivingProbeWireInterface.iface.maxActions.word.toNat)
    (rec3 : Acorn.Cslu.RecState)
    (hObs : obs = (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
      s.cfg.baseCfg p.obs).val)
    (hFwdRec : fwdRec = (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obs).val)
    (hFwdBank : fwdBank =
      (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdRec.2.2).val)
    (hQVals : qVals = (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s obs
      fwdBank.1 fwdRec.2.2).val)
    (hSel : sel = (@selectActionRawCosted perceivingProbeWireInterface
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg) s.cfg.baseCfg qVals
      p.available s.actRng).val)
    (hAct : (if p.available.allowed[sel.1] = true then sel.1 else p.available.firstLegal) = act)
    (hPr : s.prev = none)
    (hRec3 : rec3 = (Acorn.Cslu.recAdvanceTracesCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem
      obs fwdRec.1 fwdRec.2.1 fwdRec.2.2).val) :
    let res := Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface s p
    res.1 = act ∧
    res.2.cfg = s.cfg ∧
    res.2.actRng = sel.2 ∧
    res.2.stepCount = s.stepCount + 1 ∧
    res.2.gtAccrualP0 = .zero ∧
    res.2.gtAccrualP1 = .zero ∧
    res.2.sigmaR = s.sigmaR ∧
    res.2.head = s.head ∧
    res.2.memHead = s.memHead ∧
    res.2.sparse = s.sparse ∧
    res.2.cross = s.cross ∧
    res.2.mem.params = rec3.params ∧
    res.2.mem.traces = rec3.traces ∧
    res.2.mem.dyn.hCur = fwdRec.2.2 ∧
    res.2.prev = some { base := { obs := obs, feats := fwdBank.1, pPre := fwdBank.2.1,
                                  qPre := fwdBank.2.2, action := act,
                                  qVal := getB32 qVals act.val },
                        prevH := fwdRec.2.2 } := by
  dsimp only
  have hActLeg : p.available.allowed[act] = true := by
    have hLeg0 :
        p.available.allowed[if p.available.allowed[sel.1] = true then sel.1
          else p.available.firstLegal] = true := by
      split
      · assumption
      · exact p.available.firstLegal_allowed
    exact hAct ▸ hLeg0
  have hCore : (Acorn.Cslu.stepCoreCsluCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface s p.obs p.available
      (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward)).val =
      (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps
        Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface
        { s with actRng := sel.2 } obs fwdRec.1 fwdRec.2.1
        fwdRec.2.2 fwdBank.1 fwdBank.2.1 fwdBank.2.2 act (getB32 qVals act.val)).val := by
    unfold Acorn.Cslu.stepCoreCsluCosted Acorn.Cslu.stepCoreUpdateCsluCosted
    simp only [costedBind_val, CostedWith.ite_val, CostedWith.pure_val, firstLegalCosted_val]
    rw [← hObs, ← hFwdRec, ← hFwdBank, ← hQVals, ← hSel, hAct, hPr]
    simp only [CostedWith.pure_val]
  have hPost := stepCorePostLearn_noGt_perc { s with actRng := sel.2 } obs fwdRec.1 fwdRec.2.1
    fwdRec.2.2 fwdBank.1 fwdBank.2.1 fwdBank.2.2 act (getB32 qVals act.val)
    hCfg hStepLt hAcc0 hAcc1
  have hStep : Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface s p =
      (act, { (Acorn.Cslu.stepCorePostLearnCosted Acorn.Cslu.defaultCsluOps
        Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface
        { s with actRng := sel.2 } obs fwdRec.1 fwdRec.2.1
        fwdRec.2.2 fwdBank.1 fwdBank.2.1 fwdBank.2.2 act (getB32 qVals act.val)).val.2
        with cfg := s.cfg }) := by
    rw [Acorn.Cslu.csluWireFactory_step_eq, ← Acorn.Cslu.csluStepCosted_val,
      Acorn.Cslu.csluStepCosted_eq, Acorn.Cslu.csluStepCostedWith_eq]
    simp only [costedBind_val, CostedWith.op_val, CostedWith.ite_val, CostedWith.pure_val,
      firstLegalCosted_val]
    cases hSC : (Acorn.Cslu.stepCoreCsluCosted Acorn.Cslu.defaultCsluOps
        Acorn.Cslu.defaultProposerOps perceivingProbeWireInterface s p.obs p.available
        (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward)).val with
    | mk aOut sOut =>
      have hEqP := hSC.symm.trans hCore
      have hAOut : aOut = act := (congrArg Prod.fst hEqP).trans hPost.1
      have hSOut := congrArg Prod.snd hEqP
      subst hAOut; subst hSOut
      dsimp only; rw [ite_eq_left hActLeg]
  rw [hStep]
  exact ⟨rfl, rfl, hPost.2.2.1, hPost.2.2.2.1,
    hPost.2.2.2.2.1, hPost.2.2.2.2.2.1, hPost.2.2.2.2.2.2.1, hPost.2.2.2.2.2.2.2.1,
    hPost.2.2.2.2.2.2.2.2.1, hPost.2.2.2.2.2.2.2.2.2.1, hPost.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hRec3]; exact hPost.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [hRec3]; exact hPost.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hPost.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hPost.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem learnFromPrevCslu_fields
    {w : WireInterface} (s : Acorn.Cslu.CsluState w)
    (pr : Acorn.Cslu.CsluPrevRecord w.iface.maxActions.word.toNat)
    (rNorm qNext td : Binary32)
    (jPrev : Array Binary32)
    (ro : ReadoutParams × Acorn.Cslu.MemReadout)
    (bk : SparseParams × Acorn.Cslu.CrossExtra)
    (rec1 : Acorn.Cslu.RecState)
    (hTd : (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (rNorm.add ((s.cfg.baseCfg.gamma.mul qNext).sub pr.base.qVal))).project
      Acorn.Cslu.defaultTdClip = td)
    (hRo : (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps s.cfg
      s.head s.memHead pr td).val = ro)
    (hBk : (Acorn.Cslu.updateBankBackpropCosted Acorn.Cslu.defaultCsluOps s.cfg
      s.sparse s.cross s.head.wNl pr td).val = bk)
    (hJp : (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps s.cfg
      s.memHead.wMem s.head.wNl s.cross.gateWMem pr.base.pPre pr.base.qPre
      pr.base.action.val).val = jPrev)
    (hRec : (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps s.cfg
      s.mem jPrev td).val = rec1) :
    let st := (Acorn.Cslu.learnFromPrevCsluCosted Acorn.Cslu.defaultCsluOps
      Acorn.Cslu.defaultProposerOps s pr rNorm qNext).val
    st.cfg = s.cfg ∧ st.sigmaR = s.sigmaR ∧ st.head = ro.1 ∧ st.memHead = ro.2 ∧
    st.sparse = bk.1 ∧ st.cross = bk.2 ∧ st.mem = rec1 := by
  dsimp only
  unfold Acorn.Cslu.learnFromPrevCsluCosted
  simp only [costedBind_val, CostedWith.op_val]
  rw [hTd, hRo, hBk, hJp, hRec]
  exact ⟨trivial, trivial, rfl, rfl, rfl, rfl, rfl⟩

theorem selectTie_of_gap (qWin qLose : Binary32)
    (hWF : qWin.Finite) (hLF : qLose.Finite)
    (hWB : |numerical32 qWin| ≤ 1) (hLB : |numerical32 qLose| ≤ 1)
    (hGap : 2 / 10000 ≤ numerical32 qWin - numerical32 qLose) :
    qLose.less qWin = true ∧
    qWin.less qLose = false ∧
    qWin.less qWin = false ∧
    selectTieOp defaultR2A2CapOps (Config.forWire perceivingProbeWireInterface) qWin qWin = true ∧
    selectTieOp defaultR2A2CapOps
      (Config.forWire perceivingProbeWireInterface) qLose qWin = false := by
  have hFinBits : ∀ x : Binary32, x.Finite → isFiniteBits32 x.bits = true := fun x hx => by
    have hEq := admitOp_eq_self x hx
    unfold admitOp defaultR2A2CapOps admitWord32 at hEq
    dsimp only at hEq
    by_cases h : isFiniteBits32 x.bits = true
    · exact h
    · rw [ite_eq_right h] at hEq
      have h0 : x.bits = 0 := congrArg Binary32.bits hEq.symm
      rw [h0] at h; exact absurd (by decide : isFiniteBits32 0 = true) h
  have hDiffSelf : qWin.sub qWin = .zero ∨ qWin.sub qWin = ⟨0x80000000⟩ := by
    have hS := b32_sub_rel qWin qWin hWF hWF (by rw [sub_self, abs_zero]; norm_num)
    have hR := binary32_sub_roundNearestEven qWin qWin hWF hWF hS.1
    rw [sub_self, roundNearestEven_zero] at hR
    have hN0 : numerical32 (qWin.sub qWin) = 0 := by simpa using hR
    exact zero_or_negZero_of_numerical_eq_zero _ hS.1 hN0
  have hSubWL := b32_sub_rel qWin qLose hWF hLF (by
    have := abs_sub (numerical32 qWin) (numerical32 qLose); linarith)
  have hDiffGe : 1 / 10000 ≤ numerical32 (qWin.sub qLose) := by
    have := neg_le_abs (numerical32 (qWin.sub qLose) - (numerical32 qWin - numerical32 qLose))
    linarith [hSubWL.2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [numerical32_less qLose qWin hLF hWF]; exact decide_eq_true (by linarith)
  · rw [numerical32_less qWin qLose hWF hLF]; exact decide_eq_false (by linarith)
  · rw [numerical32_less qWin qWin hWF hWF]; exact decide_eq_false (lt_irrefl _)
  · unfold selectTieOp defaultR2A2CapOps selectTie32
    dsimp (config := { zetaHave := true }) only
    rw [hFinBits qWin hWF, cfgForWire_tieWindow]
    rcases hDiffSelf with hD | hD <;> rw [hD] <;> decide
  · unfold selectTieOp defaultR2A2CapOps selectTie32
    dsimp (config := { zetaHave := true }) only
    rw [hFinBits qLose hLF, hFinBits qWin hWF, hFinBits _ hSubWL.1, cfgForWire_tieWindow]
    have hGt : defaultTieWindow.less (qWin.sub qLose) = true := by
      rw [numerical32_less defaultTieWindow _ defaultTieWindow_fin hSubWL.1, defaultTieWindow_num]
      exact decide_eq_true (by linarith)
    simp [hGt]


end AcornVerif.V2.CsluPerceiving
