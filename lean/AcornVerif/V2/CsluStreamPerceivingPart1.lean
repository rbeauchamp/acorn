module

public import AcornVerif.V2.CsluBridgePart3b
public import AcornVerif.V2.CsluPerceivingDynPart1a
public import AcornVerif.V2.CsluZeroObsPart3

@[expose] public section

namespace AcornVerif.V2.CsluStreamPerceiving

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.PortableErrorBase
open AcornVerif.Intent.CsluImplementation (unitAct32_props csluStep32_props
  capScale32_props)
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite admit32_finite)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving

abbrev percW : WireInterface := perceivingProbeWireInterface

def percPercept (obs : StructuredObs 0 4)
    (mask : ActionMask perceivingProbeInterface.maxActions) (r : Binary32) :
    PolyPercept percW.iface :=
  perceivingProbePercept obs mask r


theorem percEmptyObs_empty (mask : ActionMask perceivingProbeInterface.maxActions)
    (rew : Binary32) :
    (perceivingProbePercept perceivingEmptyObs mask rew).obs.tokens = [] ∧
      ∀ j : Fin perceivingProbeWireInterface.iface.maxScalars,
        (perceivingProbePercept perceivingEmptyObs mask rew).obs.scalarMask.get j = false :=
  ⟨rfl, fun j => by
    change (Vector.replicate 4 false)[j.val]'j.isLt = false
    exact Vector.getElem_replicate j.isLt⟩


theorem perc_zeroObs_zero_fwd_qVals (s : Acorn.Cslu.CsluState percW)
    (p : PolyPercept percW.iface) (hInv : CsluZeroObsInv percW s)
    (hTok : p.obs.tokens = [])
    (hMask : ∀ j : Fin percW.iface.maxScalars, p.obs.scalarMask.get j = false)
    (hWB : ∀ a : Fin 2, getB32 s.head.wBias a.val = .zero)
    (hBv : ∀ i, i < 16 → getB32 s.mem.params.bv i = .zero)
    (hHCur : ∀ i, i < 16 → IsZero32 (getB32 s.mem.dyn.hCur i)) :
    let obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
      s.cfg.baseCfg p.obs).val
    let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obs).val
    let fwdB := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdRec.2.2).val
    let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s
      obs fwdB.1 fwdRec.2.2).val
    (∀ i, i < 16 → IsZero32 (getB32 fwdRec.2.2 i)) ∧
    (∀ a : Fin 2, IsZero32 (getB32 qVals a.val)) := by
  dsimp only
  have hObs : ∀ j, getB32 (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
      s.cfg.baseCfg p.obs).val j = .zero :=
    encodeObs_allZero s.cfg.baseCfg p.obs hTok hMask
  have hRec := recForward_zeroObs s.cfg s.mem _ (by rw [hInv.cfg_eq]; rfl) hObs
    hInv.bv_odd_zero hInv.hCur_odd_zero
  have hFwdH : ∀ i, i < 16 → IsZero32 (getB32 (Acorn.Cslu.recForwardCosted
      Acorn.Cslu.defaultCsluOps s.cfg s.mem _).val.2.2 i) := fun i hi => by
    rw [(hRec.1 i hi).2.2, hBv i hi]
    have hV0 : Acorn.Cslu.unitAct32 .value (admit32 .zero) = .zero := by decide
    rw [hV0]
    have hG := unitAct32_props (admit32 (getB32 s.mem.params.bg i))
    have hH0 := hHCur i hi
    unfold Acorn.Cslu.csluStep32; dsimp only
    rw [admit32_of_finite _ hH0.1, admit32_of_finite _ hG.1, show admit32 .zero = .zero by decide]
    have hOmF := (binary64_sub_finite_error PortableTrig.one64 (Conversion.widen _)
      one64_finite (Conversion.widen_finite _ hG.1) (by
        rw [one64_val, numerical_widen_exact _ hG.1, abs_le]
        constructor <;> linarith [hG.2.1, hG.2.2.1])).1
    have hM1 := mul64_zero_right hOmF (widen_of_isZero32 hH0)
    have hM2 := mul64_zero_right (Conversion.widen_finite _ hG.1) (widen_of_isZero32 isZero32_zero)
    have hA := add64_zero_right hM1.1 hM2 (by rw [hM1.2, abs_zero]; norm_num)
    exact narrow_of_isZero64 ⟨hA.1, hA.2.trans hM1.2⟩
  refine ⟨hFwdH, fun a => ?_⟩
  set obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
    s.cfg.baseCfg p.obs).val
  set fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obs).val
  set fwdB := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdRec.2.2).val
  have hFB := forwardBankCslu_zeroObs s obs fwdRec.2.2 hInv hObs hRec.2.1 hRec.2.2
  have hBiasB : ∀ b : Fin 2, (getB32 s.head.wBias b.val).Finite ∧
      |numerical32 (getB32 s.head.wBias b.val)| ≤ 512 := fun b => by
    rw [hWB b]; exact ⟨zero32_finite, by rw [zero32_val, abs_zero]; norm_num⟩
  have hEv := evalQValuesCslu_zeroObs s obs fwdB.1 fwdRec.2.2 hInv
    (fun j => by rw [hObs j]; exact isZero32_zero) hFB.1 hBiasB a
  rw [hEv.1]
  have hDot := dotWide_preserves_of_zero_xs s.memHead.wMem fwdRec.2.2 s.cfg.memUnits
    (a.val * s.cfg.memUnits) _ hEv.2.1
    (by rw [hEv.2.2, hWB a, zero32_val, abs_zero]; norm_num)
    (fun i _ => hInv.wMem_finite _)
    (fun i hi => hFwdH i (by rw [hInv.cfg_eq] at hi; exact hi))
  exact narrow_of_isZero64 ⟨hDot.1, hDot.2.trans (hEv.2.2.trans (by rw [hWB a]; decide))⟩

private theorem perc_zeroTd_eq (q1 q2 : Binary32)
    (h1 : IsZero32 q1) (h2 : IsZero32 q2) :
    (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      (Binary32.zero.add ((defaultGamma.mul q1).sub q2))).project Acorn.Cslu.defaultTdClip =
      .zero := by
  rcases isZero32_cases h1 with rfl | rfl <;> rcases isZero32_cases h2 with rfl | rfl <;> decide

private theorem perc_zeroBiasStep_eq (q1 q2 : Binary32)
    (h1 : IsZero32 q1) (h2 : IsZero32 q2) :
    r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero .zero q1 q2 =
      (.zero, .zero, r2a2BetaBiasInitConst, .zero, .zero) := by
  rcases isZero32_cases h1 with rfl | rfl <;> rcases isZero32_cases h2 with rfl | rfl <;>
    decide +kernel

set_option maxRecDepth 16384 in
theorem perc_rewBiasStep_eq (hit : Bool) (q1 q2 : Binary32)
    (h1 : IsZero32 q1) (h2 : IsZero32 q2) :
    let rew := if hit then Binary32.one else Binary32.one.negate
    let upd := r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero rew q1 q2
    upd.1 = Binary32.one ∧
    upd.2.1 = (if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const) ∧
    upd.2.2.1 = r2a2BetaBiasInitConst := by
  dsimp only
  have hStepZ : r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero
      (if hit then Binary32.one else Binary32.one.negate) q1 q2 =
      r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero
      (if hit then Binary32.one else Binary32.one.negate) .zero .zero := by
    have hSub : (defaultGamma.mul q1).sub q2 = .zero ∨
        (defaultGamma.mul q1).sub q2 = ⟨0x80000000⟩ := by
      rcases isZero32_cases h1 with rfl | rfl <;> rcases isZero32_cases h2 with rfl | rfl <;>
        decide
    have hRn : ∀ (r : Binary32), (r = Binary32.one ∨ r = Binary32.one.negate) →
        ∀ z, (z = .zero ∨ z = ⟨0x80000000⟩) →
        (maxEmaNorm defaultR2A2CapOps defaultNormMin (admit32 r)
          (maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV .zero
            (abs32 (admit32 r)))).add z =
        (maxEmaNorm defaultR2A2CapOps defaultNormMin (admit32 r)
          (maxEmaUpdate defaultR2A2CapOps defaultLambdaV defaultOneMinusLambdaV .zero
            (abs32 (admit32 r)))).add ((defaultGamma.mul .zero).sub .zero) := by
      intro r hr z hz; rcases hr with rfl | rfl <;> rcases hz with rfl | rfl <;> decide
    unfold r2a2BiasScalarStep
    cases hit <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [show (abs32 (admit32 Binary32.one.negate) == .zero) = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hRn Binary32.one.negate (Or.inr rfl) _ hSub]
    · rw [show (abs32 (admit32 Binary32.one) == .zero) = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hRn Binary32.one (Or.inl rfl) _ hSub]
  rw [hStepZ]
  cases hit
  · refine ⟨by decide +kernel, r2a2BiasScalarStep_neg1, by decide +kernel⟩
  · refine ⟨by decide +kernel, r2a2BiasScalarStep_pos1, by decide +kernel⟩

structure PercZeroState (wMem0 : Array Binary32) (bMax : ℚ)
    (s : Acorn.Cslu.CsluState percW) : Prop where
  inv : CsluZeroObsInv percW s
  sig : s.sigmaR = .zero
  wBias : ∀ a : Fin 2, getB32 s.head.wBias a.val = .zero
  bBias : ∀ a : Fin 2, getB32 s.head.betaBias a.val = r2a2BetaBiasInitConst
  hBias : ∀ a : Fin 2, getB32 s.head.hBias a.val = .zero
  vBias : ∀ a : Fin 2, getB32 s.head.vBias a.val = .zero
  bv : ∀ i, i < 16 → getB32 s.mem.params.bv i = .zero
  bg : ∀ i, i < 16 → getB32 s.mem.params.bg i = Acorn.Cslu.initBgForUnit i
  hCur : ∀ i, i < 16 → IsZero32 (getB32 s.mem.dyn.hCur i)
  wMem : ∀ idx, numerical32 (getB32 s.memHead.wMem idx) = numerical32 (getB32 wMem0 idx)
  bMem : ∀ a : Fin 2, ∀ i, i < 16 →
    (getB32 s.memHead.betaMem (a.val * 16 + i)).Finite ∧
    -16 ≤ numerical32 (getB32 s.memHead.betaMem (a.val * 16 + i)) ∧
    numerical32 (getB32 s.memHead.betaMem (a.val * 16 + i)) ≤ bMax
  prevZ : ∀ pr, s.prev = some pr →
    IsZero32 pr.base.qVal ∧ ∀ i, i < 16 → IsZero32 (getB32 pr.prevH i)

theorem perc_zero_step (wMem0 : Array Binary32) (bMax : ℚ) (hbMax : bMax ≤ -411 / 100)
    (hWMem0 : ∀ idx, |numerical32 (getB32 wMem0 idx)| ≤ 1)
    (s : Acorn.Cslu.CsluState percW) (hS : PercZeroState wMem0 bMax s)
    (hCnt : s.stepCount < 10) (mask : ActionMask perceivingProbeInterface.maxActions) :
    let p := percPercept perceivingEmptyObs mask .zero
    let res := Acorn.Cslu.csluWireFactory.step percW s p
    PercZeroState wMem0 (bMax + 11 / 100) res.2 ∧
    res.2.stepCount = s.stepCount + 1 ∧
    res.2.actRng = Rng.advance 2 s.actRng ∧
    ∃ pr', res.2.prev = some pr' ∧ pr'.base.action = res.1 ∧
      IsZero32 pr'.base.qVal ∧ ∀ i, i < 16 → IsZero32 (getB32 pr'.prevH i) := by
  dsimp only
  let p := percPercept perceivingEmptyObs mask .zero
  have hEmpty := percEmptyObs_empty mask .zero
  have hStep := csluStep_zeroObs_inv percW s p hS.inv (by omega) hEmpty.1 hEmpty.2
    (fun a => by rw [hS.wBias a]; exact ⟨zero32_finite, by rw [zero32_val, abs_zero]; norm_num⟩)
    (fun i hi => by rw [hS.bv i hi]; exact ⟨zero32_finite, by rw [zero32_val, abs_zero]; norm_num⟩)
  have hMem := csluStep_zeroObs_mem_eq percW s p hS.inv (by omega) hEmpty.1 hEmpty.2
  have hFQ := perc_zeroObs_zero_fwd_qVals s p hS.inv hEmpty.1 hEmpty.2 hS.wBias hS.bv hS.hCur
  have hEq : Acorn.Cslu.csluWireFactory.step percW s p = Acorn.Cslu.csluStep percW s p :=
    Acorn.Cslu.csluWireFactory_step_eq percW s p
  rw [← hEq] at hStep hMem
  obtain ⟨pr', hPr', hPrA, hPrQ, hPrH⟩ := hStep.2.2.2.2.2.1
  have hPrQ0 : IsZero32 pr'.base.qVal := by rw [hPrQ]; exact hFQ.2 _
  have hPrH0 : ∀ i, i < 16 → IsZero32 (getB32 pr'.prevH i) := fun i hi => by
    rw [hPrH]; exact hFQ.1 i hi
  have hHCur' : ∀ i, i < 16 →
      IsZero32 (getB32 (Acorn.Cslu.csluWireFactory.step percW s p).2.mem.dyn.hCur i) :=
    fun i hi => by rw [hStep.2.2.2.2.1]; exact hFQ.1 i hi
  have hPrevZ' : ∀ pr, (Acorn.Cslu.csluWireFactory.step percW s p).2.prev = some pr →
      IsZero32 pr.base.qVal ∧ ∀ i, i < 16 → IsZero32 (getB32 pr.prevH i) := by
    intro pr hP; rw [hPr'] at hP; injection hP with hP; subst hP; exact ⟨hPrQ0, hPrH0⟩
  cases hPr : s.prev with
  | none =>
    have hN := hStep.2.2.2.2.2.2.1 hPr
    refine ⟨{
      inv := hStep.2.1
      sig := hN.1.trans hS.sig
      wBias := fun a => by rw [hN.2.1]; exact hS.wBias a
      bBias := fun a => by rw [hN.2.1]; exact hS.bBias a
      hBias := fun a => by rw [hN.2.1]; exact hS.hBias a
      vBias := fun a => by rw [hN.2.1]; exact hS.vBias a
      bv := fun i hi => by rw [hN.2.2.2.1]; exact hS.bv i hi
      bg := fun i hi => by rw [hN.2.2.2.1]; exact hS.bg i hi
      hCur := hHCur'
      wMem := fun idx => by rw [hN.2.2.1]; exact hS.wMem idx
      bMem := fun a i hi => by
        rw [hN.2.2.1]; have hB := hS.bMem a i hi; exact ⟨hB.1, hB.2.1, by linarith [hB.2.2]⟩
      prevZ := hPrevZ' },
      hStep.2.2.2.1, hStep.2.2.1, ⟨pr', hPr', hPrA.trans hStep.1.symm, hPrQ0, hPrH0⟩⟩
  | some pr =>
    have hU := hStep.2.2.2.2.2.2.2 pr hPr
    have hM := hMem.2.2 pr hPr
    have hPZ := hS.prevZ pr hPr
    set obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
      s.cfg.baseCfg p.obs).val
    set fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obs).val
    set fwdB := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdRec.2.2).val
    set qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s
      obs fwdB.1 fwdRec.2.2).val
    set act := (selectActionRawCosted (w := percW) defaultR2A2CapOps s.cfg.baseCfg qVals
      p.available s.actRng).val.1
    have hBS := perc_zeroBiasStep_eq (getB32 qVals act.val) pr.base.qVal (hFQ.2 act) hPZ.1
    have hRn0 : applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
        s.cfg.baseCfg s.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward) =
        (.zero, .zero) := by
      have hPRew : p.reward = .zero := rfl
      rw [hS.inv.cfg_eq, hS.sig, hPRew, admitCsluOp_default, admit32_of_finite _ zero32_finite]
      unfold applyRewNorm; dsimp only; rw [ite_eq_left (by decide)]
    have hG : s.cfg.baseCfg.gamma = defaultGamma := by rw [hS.inv.cfg_eq]; rfl
    set td0 := (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
      ((applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg) s.cfg.baseCfg
        s.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p.reward)).2.add
        ((s.cfg.baseCfg.gamma.mul (getB32 qVals act.val)).sub pr.base.qVal))).project
      Acorn.Cslu.defaultTdClip
    have hTd0 : td0 = .zero := by
      dsimp only [td0]; rw [hRn0, hG]
      exact perc_zeroTd_eq (getB32 qVals act.val) pr.base.qVal (hFQ.2 act) hPZ.1
    set jPrev0 := (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps s.cfg
      s.memHead.wMem s.head.wNl s.cross.gateWMem pr.base.pPre pr.base.qPre pr.base.action.val).val
    have hRecL : (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem
        jPrev0 td0).val = s.mem := by
      rw [hTd0]; unfold Acorn.Cslu.recLearnCosted
      rw [CostedWith.ite_val, ite_eq_left (by decide), CostedWith.op_val]
    have hUpdM := updateMemHead_zeroObs_detail percW s.head s.memHead pr .zero
      hS.inv.betaMem_size hS.inv.wMem_size zero32_finite
      (by rw [zero32_val, abs_zero]; norm_num)
      (fun i hi => ⟨(hPZ.2 i hi).1, by rw [(hPZ.2 i hi).2, abs_zero]; norm_num⟩)
      (fun i hi _ => hPZ.2 i hi)
      (fun i hi => ⟨(hS.bMem pr.base.action i hi).1, (hS.bMem pr.base.action i hi).2.1,
        (hS.bMem pr.base.action i hi).2.2.trans hbMax⟩)
      (fun i hi => ⟨hS.inv.wMem_finite _, by rw [hS.wMem]; exact hWMem0 _⟩)
    refine ⟨{
      inv := hStep.2.1
      sig := by
        rw [hU.1, hS.sig, hS.wBias pr.base.action, hS.bBias pr.base.action,
          hS.hBias pr.base.action, hS.vBias pr.base.action]
        exact congrArg Prod.fst hBS
      wBias := fun a => by
        by_cases hA : a = pr.base.action
        · subst hA
          rw [hU.2.1, hS.sig, hS.wBias pr.base.action, hS.bBias pr.base.action,
            hS.hBias pr.base.action, hS.vBias pr.base.action]
          exact congrArg (fun x => x.2.1) hBS
        · rw [(hU.2.2.2.2.2.1 a hA).1]; exact hS.wBias a
      bBias := fun a => by
        by_cases hA : a = pr.base.action
        · subst hA
          rw [hU.2.2.1, hS.sig, hS.wBias pr.base.action, hS.bBias pr.base.action,
            hS.hBias pr.base.action, hS.vBias pr.base.action]
          exact congrArg (fun x => x.2.2.1) hBS
        · rw [(hU.2.2.2.2.2.1 a hA).2.1]; exact hS.bBias a
      hBias := fun a => by
        by_cases hA : a = pr.base.action
        · subst hA
          rw [hU.2.2.2.1, hS.sig, hS.wBias pr.base.action, hS.bBias pr.base.action,
            hS.hBias pr.base.action, hS.vBias pr.base.action]
          exact congrArg (fun x => x.2.2.2.1) hBS
        · rw [(hU.2.2.2.2.2.1 a hA).2.2.1]; exact hS.hBias a
      vBias := fun a => by
        by_cases hA : a = pr.base.action
        · subst hA
          rw [hU.2.2.2.2.1, hS.sig, hS.wBias pr.base.action, hS.bBias pr.base.action,
            hS.hBias pr.base.action, hS.vBias pr.base.action]
          exact congrArg (fun x => x.2.2.2.2) hBS
        · rw [(hU.2.2.2.2.2.1 a hA).2.2.2]; exact hS.vBias a
      bv := fun i hi => by rw [hM.2.1, hRecL]; exact hS.bv i hi
      bg := fun i hi => by rw [hM.2.1, hRecL]; exact hS.bg i hi
      hCur := hHCur'
      wMem := fun idx => (hU.2.2.2.2.2.2.1 hPZ.2 idx).2.trans (hS.wMem idx)
      bMem := fun a i hi => by
        have hMH : (Acorn.Cslu.csluWireFactory.step percW s p).2.memHead =
            (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
              (Acorn.Cslu.Config.forWire percW) s.head s.memHead pr .zero).val.2 := by
          have h1 := hM.1; rw [hTd0, hS.inv.cfg_eq] at h1; exact h1
        rw [hMH]
        by_cases hA : a = pr.base.action
        · subst hA; have h1 := hUpdM.2 i hi
          exact ⟨h1.1, h1.2.1, h1.2.2.1.trans (by linarith [(hS.bMem pr.base.action i hi).2.2])⟩
        · rw [(hUpdM.1 a hA i hi).2]
          have hB := hS.bMem a i hi; exact ⟨hB.1, hB.2.1, by linarith [hB.2.2]⟩
      prevZ := hPrevZ' },
      hStep.2.2.2.1, hStep.2.2.1, ⟨pr', hPr', hPrA.trans hStep.1.symm, hPrQ0, hPrH0⟩⟩

end AcornVerif.V2.CsluStreamPerceiving
