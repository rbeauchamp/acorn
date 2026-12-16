module

public import AcornVerif.V2.CsluBridgePart3b
public import AcornVerif.V2.CsluZeroObsInit
public import AcornVerif.V2.CsluZeroObsPart1b1
public import AcornVerif.V2.CsluZeroObsPart3
public import AcornVerif.V2.CsluZeroObsAdv
public import AcornVerif.V2.CsluZeroObs
public import AcornVerif.V2.CsluRegimeShiftPart2
public import AcornVerif.V2.CsluRegimeShiftPart5b
public import AcornVerif.V2.CsluRegimeShiftPart6b
public import AcornVerif.V2.CsluPerceivingDyn
public import AcornVerif.V2.CsluPerceivingDynPart2a
public import AcornVerif.V2.CsluPerceivingDynPart3a
public import AcornVerif.V2.CsluPerceivingDynPart5
public import AcornVerif.V2.CsluPerceivingInv
public import AcornVerif.V2.CsluPerceivingSelectPart1b
public import AcornVerif.V2.CsluPerceivingSelectPart2a
public import AcornVerif.V2.CsluPerceivingSelectPart2b
public import AcornVerif.V2.CsluPerceivingSelect
public import AcornVerif.V2.CsluPerceivingStepsPart3
public import AcornVerif.V2.CsluPerceivingStepsPart6
public import AcornVerif.V2.CsluPerceivingSteps
public import AcornVerif.V2.CsluPerceivingStep4
public import AcornVerif.V2.CsluPerceiving
public import AcornVerif.V2.CsluStreamPerceiving
public import AcornVerif.V2.CsluStreamRegimeShift

@[expose] public section

namespace AcornVerif.V2.CsluFoundation

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap Acorn.Cslu
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.CurrentArithmetic AcornVerif.V2.AgentV2Frame2
open AcornVerif.V2.CsluBridge AcornVerif.V2.CsluZeroObs AcornVerif.V2.CsluRegimeShift

def CsluZeroObsFoundationCertified : Prop :=
  (csluDefaultProbeSeedDist.failProb
    (fun s => seedExploresAt2Or7 csluSeedToRng s = true) ≤ 1 / 4) ∧
  (∀ (w : WireInterface) (hAct2 : w.iface.maxActions.word.toNat = 2) (seed : UInt64),
    InitWMem2 w hAct2 (Acorn.Cslu.csluWireFactory.init w seed).memHead.wMem) ∧
  (∀ (w : WireInterface) (vOld ag : Binary32),
    vOld.Finite → 1 / 1000000 ≤ numerical32 vOld → numerical32 vOld ≤ 1024 →
    ag.Finite → 0 ≤ numerical32 ag → numerical32 ag ≤ 1024 →
    (97 : ℚ) / 100 * numerical32 vOld ≤
      numerical32 (Acorn.Cslu.slotScaleUpdate32 (Acorn.Cslu.Config.forWire w) vOld ag)) ∧
  (∀ (w : WireInterface) (seed : UInt64) (p0 p1 : PolyPercept w.iface) (hit : Bool),
    p0.obs.tokens = [] →
    (∀ i : Fin w.iface.maxScalars, p0.obs.scalarMask.get i = false) →
    p1.obs.tokens = [] →
    (∀ i : Fin w.iface.maxScalars, p1.obs.scalarMask.get i = false) →
    p1.reward = (if hit then Binary32.one else Binary32.one.negate) →
    let r0 := Acorn.Cslu.csluWireFactory.init w seed
    let step0 := Acorn.Cslu.csluWireFactory.step w r0 p0
    let step1 := Acorn.Cslu.csluWireFactory.step w step0.2 p1
    getB32 step1.2.head.wBias step0.1.val =
      (if hit then r2a2BiasPos1Const else r2a2BiasNeg1Const)) ∧
  (∀ (s : ℚ) (hPrev g v : Binary32) (H V : ℚ),
    (s = 1 ∨ s = -1) → hPrev.Finite → g.Finite → v.Finite →
    |numerical32 hPrev| ≤ 1 → 0 ≤ numerical32 g → numerical32 g ≤ 1 →
    |numerical32 v| ≤ 1 → s * numerical32 hPrev ≤ H → s * numerical32 v ≤ V →
    s * numerical32 (Acorn.Cslu.csluStep32 hPrev g v) ≤
      (1 - numerical32 g) * H + numerical32 g * V + 1 / 1000000) ∧
  (∀ (w : WireInterface) (hd : Acorn.R2A2Cap.ReadoutParams) (mh : Acorn.Cslu.MemReadout)
      (pr : Acorn.Cslu.CsluPrevRecord w.iface.maxActions.word.toNat) (td : Binary32),
    mh.betaMem.size = w.iface.maxActions.word.toNat * 16 →
    mh.wMem.size = w.iface.maxActions.word.toNat * 16 →
    td.Finite → |numerical32 td| ≤ 2 →
    (∀ i, i < 16 → (getB32 pr.prevH i).Finite ∧ |numerical32 (getB32 pr.prevH i)| ≤ 1 / 2) →
    (∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 pr.prevH i)) →
    (∀ i, i < 16 →
      (getB32 mh.betaMem (pr.base.action.val * 16 + i)).Finite ∧
      -16 ≤ numerical32 (getB32 mh.betaMem (pr.base.action.val * 16 + i)) ∧
      numerical32 (getB32 mh.betaMem (pr.base.action.val * 16 + i)) ≤ -411 / 100) →
    (∀ i, i < 16 →
      (getB32 mh.wMem (pr.base.action.val * 16 + i)).Finite ∧
      |numerical32 (getB32 mh.wMem (pr.base.action.val * 16 + i))| ≤ 1) →
    let mh' := (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) hd mh pr td).val.2
    ∀ i, i < 16 →
      (getB32 mh'.wMem (pr.base.action.val * 16 + i)).Finite ∧
      |numerical32 (getB32 mh'.wMem (pr.base.action.val * 16 + i)) -
        numerical32 (getB32 mh.wMem (pr.base.action.val * 16 + i))| ≤
        (2 / 100) * |numerical32 td| * |numerical32 (getB32 pr.prevH i)| + 1 / 100000) ∧
  (∀ (w : WireInterface) (gp v : Binary32) (c : ℚ),
    gp.Finite → |numerical32 gp| ≤ 1 → v.Finite →
    0 ≤ numerical32 v → numerical32 v ≤ 1024 →
    0 ≤ c → c ≤ 1 → |numerical32 gp| ≤ c * (numerical32 v + 9 / 100000) →
    |numerical32 (Acorn.Cslu.slotNormStep32 (Acorn.Cslu.Config.forWire w) gp v)| ≤
      (501 / 10000) * c + 2 / 100000) ∧
  (∀ (w : WireInterface) (rec : Acorn.Cslu.RecState) (jPrev : Array Binary32) (td : Binary32),
    rec.params.bg.size = 16 → rec.traces.vBg.size = 16 →
    (∀ j, j < 16 → j % 2 = 1 → IsZero32 (getB32 jPrev j)) →
    (∀ j, j < 16 → j % 2 = 0 →
      (getB32 jPrev j).Finite ∧ |numerical32 (getB32 jPrev j)| ≤ 1 / 10) →
    (∀ j, j < 16 → j % 2 = 0 →
      (getB32 rec.traces.eBg j).Finite ∧ |numerical32 (getB32 rec.traces.eBg j)| ≤ 2) →
    (∀ j, j < 16 →
      (getB32 rec.params.bg j).Finite ∧ -6 ≤ numerical32 (getB32 rec.params.bg j) ∧
      numerical32 (getB32 rec.params.bg j) ≤ 4) →
    ∀ i, i < 16 → i % 2 = 1 → IsZero32 (getB32 rec.traces.vBg i) →
    numerical32 (getB32 (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire w) rec jPrev td).val.params.bg i) =
      numerical32 (getB32 rec.params.bg i))

theorem csluWireFactory_zeroObs_foundation_certified : CsluZeroObsFoundationCertified :=
  ⟨defaultProbeSeedDist_v2_failProb27_le,
   fun w hAct2 seed => csluInit_wMem_act2 w hAct2 seed,
   fun w vOld ag hv hvLo hvHi ha ha0 haHi =>
     slotScaleUpdate32_ge_decay w vOld ag hv hvLo hvHi ha ha0 haHi,
   fun w seed p0 p1 hit hT0 hM0 hT1 hM1 hR1 =>
     (cslu_probe2_sep w seed p0 p1 hit hT0 hM0 hT1 hM1 hR1).2.2.2.1,
   fun s hPrev g v _ _ hs hh hg hv hhB hg0 hg1 hvB hSH hSV =>
     csluStep32_signed_upper s hs hPrev g v hh hg hv hhB hg0 hg1 hvB hSH hSV,
   fun w hd mh pr td hBM hWM hTdF hTdB hPH hPO hBMB hWMB i hi =>
     let h := (updateMemHead_zeroObs_detail w hd mh pr td hBM hWM hTdF hTdB hPH hPO hBMB hWMB).2
       i hi
     ⟨h.2.2.2.1, h.2.2.2.2⟩,
   fun w => (slotNormStep32_cancel_and_small w).2,
   fun w rec jPrev td hBgSz hVBgSz hJPOdd hJPB hEBgB hBgB i hi hOdd hvBgOdd =>
     recLearn_zeroObs_odd_bg_eq w rec jPrev td hBgSz hVBgSz hJPOdd hJPB hEBgB hBgB i hi hOdd
       hvBgOdd⟩

theorem csluWireFactory_regimeShift_trajectory (seed : UInt64) (hit1 same : Bool)
    (hNo2 : seedExploresAt 2 csluSeedToRng seed = false) :
    let pAll0 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
    let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
    let r1 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s0 pAll0
    let a0 : Fin 2 := r1.1
    let rew1 : Binary32 := if hit1 then Binary32.one else Binary32.one.negate
    let p1 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 (otherFin2 a0)) rew1
    let r2 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r1.2 p1
    let r3 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r2.2 pAll0
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let rew3 : Binary32 := if same then Binary32.one else Binary32.one.negate
    let p3 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 a2) rew3
    let p5 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 a2) Binary32.zero
    let r4 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r3.2 p3
    let r5 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r4.2 p3
    let r6 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r5.2 p5
    let r7 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r6.2 p5
    let target : Fin 2 := if hit1 == same then a0 else otherFin2 a0
    r2.1 = otherFin2 a0 ∧
    r3.1 = a2 ∧
    r4.1 = a2 ∧
    r5.1 = a2 ∧
    r6.1 = a2 ∧
    (seedExploresAt 6 csluSeedToRng seed = false →
      (Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r6.2 pAll0).1 = target) ∧
    (seedExploresAt 7 csluSeedToRng seed = false →
      r7.1 = a2 ∧
      (Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r7.2 pAll0).1 = target) := by
  dsimp only
  obtain ⟨hA1, hA2, pr3, hSt3⟩ := cslu_rs_step_0_to_3 seed hNo2 hit1
  obtain ⟨hA4, hA5, hA6, pr6, hSt6⟩ := cslu_rs_step_3_to_6 hSt3 same
  exact ⟨hA1, hA2, hA4, hA5, hA6,
    fun hNo6 => cslu_rs_step6_all_select hSt6 hNo6,
    fun hNo7 => cslu_rs_step6_pad_and_step7_select hSt6 hNo7⟩

def CsluRegimeShiftFoundationCertified : Prop :=
  CsluZeroObsFoundationCertified ∧
  (∀ (seed : UInt64) (hit1 same : Bool),
    seedExploresAt 2 csluSeedToRng seed = false →
    seedExploresAt 7 csluSeedToRng seed = false →
    let pAll0 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
    let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
    let r1 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s0 pAll0
    let a0 : Fin 2 := r1.1
    let rew1 : Binary32 := if hit1 then Binary32.one else Binary32.one.negate
    let p1 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 (otherFin2 a0)) rew1
    let r2 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r1.2 p1
    let r3 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r2.2 pAll0
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let rew3 : Binary32 := if same then Binary32.one else Binary32.one.negate
    let p3 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 a2) rew3
    let p5 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 a2) Binary32.zero
    let r4 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r3.2 p3
    let r5 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r4.2 p3
    let r6 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r5.2 p5
    let r7 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r6.2 p5
    let target : Fin 2 := if hit1 == same then a0 else otherFin2 a0
    (Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r7.2 pAll0).1 = target)

theorem csluWireFactory_regimeShift_foundation_certified : CsluRegimeShiftFoundationCertified :=
  ⟨csluWireFactory_zeroObs_foundation_certified,
   fun seed hit1 same hNo2 hNo7 =>
     ((csluWireFactory_regimeShift_trajectory seed hit1 same hNo2).2.2.2.2.2.2 hNo7).2⟩

def CsluPerceivingCoreFoundationCertified : Prop :=
  CsluRegimeShiftFoundationCertified ∧
  (∀ (hPrev g v : Binary32),
    hPrev.Finite → g.Finite → v.Finite →
    |numerical32 hPrev| ≤ 1 / 2 → 0 ≤ numerical32 g → numerical32 g ≤ 3 / 4 →
    |numerical32 v| ≤ 1 / 2 →
    let out := Acorn.Cslu.csluStep32 hPrev g v
    out.Finite ∧
    |numerical32 out - ((1 - numerical32 g) * numerical32 hPrev +
      numerical32 g * numerical32 v)| ≤ 1 / 1000000) ∧
  (∀ (rec : Acorn.Cslu.RecState) (obs : Array Binary32),
    (∀ j, getB32 obs j = .zero) →
    (∀ i, i < 16 → (getB32 rec.params.bg i).Finite ∧ |numerical32 (getB32 rec.params.bg i)| ≤ 8) →
    (∀ i, i < 16 → (getB32 rec.params.bv i).Finite ∧ |numerical32 (getB32 rec.params.bv i)| ≤ 4) →
    let out := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire AgentV2PerceivingFrame2Worlds.perceivingProbeWireInterface)
      rec obs).val
    ∀ i, i < 16 →
      let g := Acorn.Cslu.unitAct32 .gate (getB32 rec.params.bg i)
      let v := Acorn.Cslu.unitAct32 .value (getB32 rec.params.bv i)
      getB32 out.1 i = g ∧ getB32 out.2.1 i = v ∧
      getB32 out.2.2 i = Acorn.Cslu.csluStep32 (getB32 rec.dyn.hCur i) g v) ∧
  (∀ (seed : UInt64) (a0 pa : Fin 2) (cPos : Bool)
      (wMem oldWNl gateWMem prevP prevQ : Array Binary32),
    (∀ i, i < 16 → getB32 wMem (pa.val * 16 + i) =
      getB32 (CsluPerceiving.percInit seed).memHead.wMem (pa.val * 16 + i)) →
    (∀ u, 32 ≤ u → u < 64 →
      getB32 oldWNl (pa.val * 64 + u) =
        getB32 (CsluPerceiving.percInit seed).head.wNl (pa.val * 64 + u)) →
    (∀ pu i, pu < 32 → i < 16 →
      (getB32 gateWMem (pu * 16 + i)).Finite ∧
      numerical32 (getB32 gateWMem (pu * 16 + i)) = CsluPerceiving.percGW0 seed pu i) →
    (∀ pu, pu < 32 →
      getB32 prevP (32 + pu) =
        if pu = 6 ∨ pu = 19 then
          (if cPos then CsluPerceiving.cPos32 else CsluPerceiving.cNeg32)
        else if pu = 9 ∨ pu = 22 then CsluPerceiving.cPos32 else .zero) →
    (∀ pu, pu < 32 → getB32 prevQ (32 + pu) = .zero) →
    let jp := (Acorn.Cslu.computeJPrevCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire AgentV2PerceivingFrame2Worlds.perceivingProbeWireInterface)
      wMem oldWNl gateWMem prevP prevQ pa.val).val
    ∀ i, i < 16 →
      (getB32 jp i).Finite ∧
      (i % 2 = 0 →
        numerical32 (getB32 jp i) = numerical32 (getB32 wMem (pa.val * 16 + i))) ∧
      (i % 2 = 1 →
        let sA : ℚ := if pa = a0 then 1 else -1
        |numerical32 (getB32 jp i) -
          sA * (CsluPerceiving.cSign cPos * CsluPerceiving.percOddC seed a0 i +
            CsluPerceiving.percOddM seed a0 i)| ≤ 2 / 100000)) ∧
  (∀ (hd : Acorn.R2A2Cap.ReadoutParams) (mh : Acorn.Cslu.MemReadout)
      (pr : Acorn.Cslu.CsluPrevRecord 2) (td : Binary32),
    mh.betaMem.size = 32 → mh.wMem.size = 32 →
    td.Finite → |numerical32 td| ≤ 2 →
    (∀ i, i < 16 →
      (getB32 pr.prevH i).Finite ∧ |numerical32 (getB32 pr.prevH i)| ≤ 1 / 10) →
    (∀ i, i < 16 →
      (getB32 mh.betaMem (pr.base.action.val * 16 + i)).Finite ∧
      -16 ≤ numerical32 (getB32 mh.betaMem (pr.base.action.val * 16 + i)) ∧
      numerical32 (getB32 mh.betaMem (pr.base.action.val * 16 + i)) ≤ -411 / 100) →
    (∀ i, i < 16 →
      (getB32 mh.wMem (pr.base.action.val * 16 + i)).Finite ∧
      |numerical32 (getB32 mh.wMem (pr.base.action.val * 16 + i))| ≤ 1) →
    let mh' := (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire AgentV2PerceivingFrame2Worlds.perceivingProbeWireInterface)
      hd mh pr td).val.2
    ∀ i, i < 16 →
      (getB32 mh'.wMem (pr.base.action.val * 16 + i)).Finite ∧
      |numerical32 (getB32 mh'.wMem (pr.base.action.val * 16 + i)) -
        numerical32 (getB32 mh.wMem (pr.base.action.val * 16 + i))| ≤
        (2 / 100) * |numerical32 td| * |numerical32 (getB32 pr.prevH i)| + 1 / 100000) ∧
  (∀ (rec : Acorn.Cslu.RecState) (jPrev : Array Binary32) (td : Binary32) (BBg BBv BWv : Nat → ℚ),
    (rec.params.bg.size = 16 ∧ rec.params.bv.size = 16 ∧
      rec.params.wg.size = 256 ∧ rec.params.wv.size = 256 ∧
      rec.traces.vBg.size = 16 ∧ rec.traces.vBv.size = 16 ∧
      rec.traces.vWg.size = 256 ∧ rec.traces.vWv.size = 256) →
    td.Finite → 9 / 10 ≤ |numerical32 td| → |numerical32 td| ≤ 2 →
    (∀ idx, getB32 rec.params.wg idx = .zero) →
    (∀ idx, IsZero32 (getB32 rec.traces.eWg idx)) →
    (∀ idx, IsZero32 (getB32 rec.traces.vWg idx)) →
    (∀ i, i < 16 → (getB32 rec.params.bg i).Finite ∧
      |numerical32 (getB32 rec.params.bg i) -
        numerical32 (Acorn.Cslu.initBgForUnit i)| ≤ 1 / 2) →
    (∀ i, i < 16 →
      (getB32 rec.params.bv i).Finite ∧ |numerical32 (getB32 rec.params.bv i)| ≤ 1 / 2) →
    (∀ u k, u < 16 → k < 16 → (getB32 rec.params.wv (u * 16 + k)).Finite ∧
      |numerical32 (getB32 rec.params.wv (u * 16 + k))| ≤ 1 / 2 ∧
      (CsluPerceiving.percSlotKind u k = 0 → getB32 rec.params.wv (u * 16 + k) = .zero)) →
    (∀ i, i < 16 → (getB32 jPrev i).Finite ∧ |numerical32 (getB32 jPrev i)| ≤ 1 / 5) →
    (∀ i, i < 16 → (getB32 rec.traces.eBg i).Finite ∧
      |numerical32 (getB32 rec.traces.eBg i)| ≤ 4 ∧
      (getB32 rec.traces.vBg i).Finite ∧ 0 ≤ numerical32 (getB32 rec.traces.vBg i) ∧
      numerical32 (getB32 rec.traces.vBg i) ≤ 1024 ∧
      |numerical32 (getB32 jPrev i)| * |numerical32 (getB32 rec.traces.eBg i)| ≤ BBg i) →
    (∀ i, i < 16 → (getB32 rec.traces.eBv i).Finite ∧
      |numerical32 (getB32 rec.traces.eBv i)| ≤ 4 ∧
      (getB32 rec.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 rec.traces.vBv i) ∧
      numerical32 (getB32 rec.traces.vBv i) ≤ 1024 ∧
      |numerical32 (getB32 jPrev i)| * |numerical32 (getB32 rec.traces.eBv i)| ≤ BBv i) →
    (∀ u k, u < 16 → k < 16 →
      let idx := u * 16 + k
      (getB32 rec.traces.eWv idx).Finite ∧ |numerical32 (getB32 rec.traces.eWv idx)| ≤ 4 ∧
      (getB32 rec.traces.vWv idx).Finite ∧ 0 ≤ numerical32 (getB32 rec.traces.vWv idx) ∧
      numerical32 (getB32 rec.traces.vWv idx) ≤ 1024 ∧
      (CsluPerceiving.percSlotKind u k = 0 → IsZero32 (getB32 rec.traces.eWv idx)) ∧
      (CsluPerceiving.percSlotKind u k ≠ 0 →
        |numerical32 (getB32 jPrev u)| * |numerical32 (getB32 rec.traces.eWv idx)| ≤ BWv u)) →
    (∀ i, i < 16 → 0 ≤ BBg i ∧ 0 ≤ BBv i ∧ 0 ≤ BWv i) →
    ((∑ i ∈ Finset.range 16, BBg i) + (∑ i ∈ Finset.range 16, BBv i) +
      2 * (∑ i ∈ Finset.range 16, BWv i) ≤ 14 / 10) →
    let cfg :=
      Acorn.Cslu.Config.forWire AgentV2PerceivingFrame2Worlds.perceivingProbeWireInterface
    let out := (Acorn.Cslu.recLearnCosted Acorn.Cslu.defaultCsluOps cfg rec jPrev td).val
    (∀ idx, getB32 out.params.wg idx = .zero) ∧
    (∀ i, i < 16 →
      (getB32 out.params.bg i).Finite ∧
      |numerical32 (getB32 out.params.bg i) - numerical32 (getB32 rec.params.bg i)| ≤
        502 / 10000)) ∧
  (∀ (s : Acorn.Cslu.CsluState AgentV2PerceivingFrame2Worlds.perceivingProbeWireInterface)
      (obs feats hNext : Array Binary32) (a : Fin 2),
    s.cfg =
      Acorn.Cslu.Config.forWire AgentV2PerceivingFrame2Worlds.perceivingProbeWireInterface →
    getB32 s.head.wBias a.val = .zero →
    (∀ i, i < 64 → getB32 s.head.wLin (a.val * 64 + i) = .zero) →
    (∀ u, u < 32 → getB32 s.head.wNl (a.val * 64 + u) = .zero) →
    (∀ u, 32 ≤ u → u < 64 → (getB32 s.head.wNl (a.val * 64 + u)).Finite) →
    (∀ u, 32 ≤ u → u < 64 → getB32 feats u = .zero ∨ getB32 feats u = ⟨0x80000000⟩) →
    (∀ i, i < 16 → getB32 hNext i = .zero) →
    let q := getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s obs feats
      hNext).val a.val
    q.Finite ∧ numerical32 q = 0) ∧
  (∀ (td wOut pPre vSpOld : Binary32),
    td.Finite → |numerical32 td| ≤ 101 / 100 →
    wOut.Finite → |numerical32 wOut| ≤ 1 / 10 →
    (pPre = CsluPerceiving.cPos32 ∨ pPre = CsluPerceiving.cNeg32) →
    vSpOld.Finite → 0 ≤ numerical32 vSpOld → numerical32 vSpOld ≤ 1 →
    let cfg :=
      Acorn.Cslu.Config.forWire AgentV2PerceivingFrame2Worlds.perceivingProbeWireInterface
    let res := Acorn.Cslu.bankUnitSteps Acorn.Cslu.defaultCsluOps cfg td wOut pPre .zero
      CsluPerceiving.spLrConst vSpOld true
    (res.1 = .zero ∨ res.1 = ⟨0x80000000⟩) ∧
    res.2.1.Finite ∧ |numerical32 res.2.1| ≤ 95 / 10000) ∧
  (∀ (sp : SparseParams) (cross : Acorn.Cslu.CrossExtra) (oldWNl : Array Binary32)
      (pr : Acorn.Cslu.CsluPrevRecord 2) (td : Binary32) (bOld : ℚ),
    0 ≤ bOld → bOld ≤ 96 / 10000 → td.Finite → |numerical32 td| ≤ 1 →
    (∀ u, u < 64 → (getB32 oldWNl (pr.base.action.val * 64 + u)).Finite ∧
      |numerical32 (getB32 oldWNl (pr.base.action.val * 64 + u))| ≤ 1) →
    (∀ i, getB32 pr.base.obs i = .zero) →
    (∀ i, i < 16 → (getB32 pr.prevH i).Finite) →
    (∀ u, u < 64 → (getB32 pr.base.pPre u).Finite ∧
      (u < 32 → u % 2 = 0 → getB32 pr.base.pPre u = .zero) ∧
      (32 ≤ u → getB32 pr.base.pPre u = .zero)) →
    (∀ u, u < 64 → (getB32 pr.base.qPre u).Finite ∧
      (u < 32 → u % 2 = 0 → getB32 pr.base.qPre u = .zero)) →
    (sp.valW.size = 512 ∧ sp.valB.size = 64 ∧ sp.gateW.size = 512 ∧
      sp.gateB.size = 64 ∧ sp.vSp.size = 64 ∧ cross.gateWMem.size = 512) →
    (∀ k, (getB32 sp.valW k).Finite ∧
      (k < 256 → |numerical32 (getB32 sp.valW k)| ≤ 1 / 4) ∧
      (256 ≤ k → |numerical32 (getB32 sp.valW k)| ≤ 2) ∧
      (∀ u, 32 ≤ u → u < 64 → getB32 sp.valW (u * 8) = Binary32.one)) →
    (∀ k, (getB32 sp.gateW k).Finite ∧ |numerical32 (getB32 sp.gateW k)| ≤ 1 / 4) →
    (∀ u, u < 64 → (getB32 sp.valB u).Finite ∧
      (u < 32 → u % 2 = 0 → getB32 sp.valB u = .zero) ∧
      (u < 32 → |numerical32 (getB32 sp.valB u)| ≤ bOld) ∧
      (32 ≤ u → getB32 sp.valB u = .zero)) →
    (∀ u, u < 64 → (getB32 sp.gateB u).Finite ∧
      (u < 32 → u % 2 = 0 → getB32 sp.gateB u = .zero) ∧
      (u < 32 → |numerical32 (getB32 sp.gateB u)| ≤ bOld) ∧
      (32 ≤ u → |numerical32 (getB32 sp.gateB u)| ≤ 1 / 10)) →
    (∀ u, u < 64 → (getB32 sp.vSp u).Finite ∧ 0 ≤ numerical32 (getB32 sp.vSp u) ∧
      numerical32 (getB32 sp.vSp u) ≤ 1024) →
    (∀ k, (getB32 cross.gateWMem k).Finite ∧ |numerical32 (getB32 cross.gateWMem k)| ≤ 1) →
    let cfg :=
      Acorn.Cslu.Config.forWire AgentV2PerceivingFrame2Worlds.perceivingProbeWireInterface
    let res := (Acorn.Cslu.updateBankBackpropCosted Acorn.Cslu.defaultCsluOps cfg sp cross oldWNl
      pr td).val
    (∀ k, (getB32 res.2.gateWMem k).Finite ∧
      numerical32 (getB32 res.2.gateWMem k) = numerical32 (getB32 cross.gateWMem k)) ∧
    (∀ u, 32 ≤ u → u < 64 →
      numerical32 (getB32 res.1.gateB u) = numerical32 (getB32 sp.gateB u))) ∧
  (∀ (qWin qLose : Binary32),
    qWin.Finite → qLose.Finite → |numerical32 qWin| ≤ 1 → |numerical32 qLose| ≤ 1 →
    2 / 10000 ≤ numerical32 qWin - numerical32 qLose →
    qLose.less qWin = true ∧
    qWin.less qLose = false ∧
    qWin.less qWin = false ∧
    selectTieOp defaultR2A2CapOps
      (Acorn.R2A2Cap.Config.forWire AgentV2PerceivingFrame2Worlds.perceivingProbeWireInterface)
      qWin qWin = true ∧
    selectTieOp defaultR2A2CapOps
      (Acorn.R2A2Cap.Config.forWire AgentV2PerceivingFrame2Worlds.perceivingProbeWireInterface)
      qLose qWin = false)

theorem csluWireFactory_perceiving_core_foundation_certified :
    CsluPerceivingCoreFoundationCertified :=
  ⟨csluWireFactory_regimeShift_foundation_certified,
   fun hPrev g v hh hg hv hhB hg0 hg1 hvB =>
     CsluPerceiving.csluStep32_small_approx hPrev g v hh hg hv hhB hg0 hg1 hvB,
   fun rec obs hObs hBg hBv =>
     CsluPerceiving.recForward_perc_zeroObs rec obs hObs hBg hBv,
   fun seed a0 pa cPos wMem oldWNl gateWMem prevP prevQ hWM hWNl hGW hPP hPQ =>
     CsluPerceiving.computeJPrev_perc_t12 seed a0 pa cPos wMem oldWNl gateWMem prevP prevQ
       hWM hWNl hGW hPP hPQ,
   fun hd mh pr td hBM hWM hTdF hTdB hPH hBMB hWMB i hi =>
     let h :=
       (CsluPerceiving.updateMemHead_perc_detail hd mh pr td hBM hWM hTdF hTdB hPH hBMB hWMB).2.2.2
         i hi
     ⟨h.2.2.2.1, h.2.2.2.2.1⟩,
   fun rec jPrev td BBg BBv BWv hSz hTdF hTdLo hTdHi hWgZ hEWgZ hVWgZ hBgB hBvB hWvB hJ
       hEBg hEBv hEWv hBNN hSum =>
     let h := CsluPerceiving.recLearn_perc_detail rec jPrev td BBg BBv BWv hSz hTdF hTdLo hTdHi
       hWgZ hEWgZ hVWgZ hBgB hBvB hWvB hJ hEBg hEBv hEWv hBNN hSum
     ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
       fun i hi =>
         let hi' := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi
         ⟨hi'.1, hi'.2.1⟩⟩,
   fun s obs feats hNext a hCfg hWB hWLin hWNlP0 hWNlP1 hFeatsP1 hHNext =>
     CsluPerceiving.evalQValuesCslu_zero_exact s obs feats hNext a hCfg hWB hWLin hWNlP0 hWNlP1
       hFeatsP1 hHNext,
   fun td wOut pPre vSpOld hTdF hTdB hWF hWB hP hVF hV0 hVHi =>
     let h := CsluPerceiving.bankUnitSteps_pool1_active_qZero td wOut pPre vSpOld hTdF hTdB
       hWF hWB hP hVF hV0 hVHi
     ⟨h.1, h.2.1, h.2.2.1⟩,
   fun sp cross oldWNl pr td bOld hb0 hbHi hTdF hTdB hWNl hObs hH hP hQ hSz hVW hGW hVB hGB
       hVSp hGWM =>
     let h := CsluPerceiving.updateBankBackpropCslu_zeroObs_detail sp cross oldWNl pr td bOld hb0
       hbHi hTdF hTdB hWNl hObs hH hP hQ hSz hVW hGW hVB hGB hVSp hGWM
     ⟨h.2.2.2.2.2.2.2.2.2.2.1, fun u hLo hHi =>
       (h.2.2.2.2.2.2.2.2.2.2.2.2.1 u hHi).2.2.2 hLo⟩,
   fun qWin qLose hWF hLF hWB hLB hGap =>
     CsluPerceiving.selectTie_of_gap qWin qLose hWF hLF hWB hLB hGap⟩

def CsluPerceivingSteps01FoundationCertified : Prop :=
  CsluPerceivingCoreFoundationCertified ∧
  (∀ (seed : UInt64) (rPos : Bool),
    let w := AgentV2PerceivingFrame2Worlds.perceivingProbeWireInterface
    let p0 := AgentV2PerceivingFrame2Worlds.perceivingProbePercept
      AgentV2PerceivingFrame2Worlds.perceivingPlusObs
      (ActionMask.all AgentV2PerceivingFrame2Worlds.perceivingProbeInterface.maxActions)
      Binary32.zero
    let r1 := Acorn.Cslu.csluWireFactory.step w (Acorn.Cslu.csluWireFactory.init w seed) p0
    let rew := if rPos then Binary32.one else AgentV2PerceivingFrame2Worlds.perceivingNegOne32
    let p1 := AgentV2PerceivingFrame2Worlds.perceivingProbePercept
      AgentV2PerceivingFrame2Worlds.perceivingMinusObs (singletonMask2 (otherFin2 r1.1)) rew
    let r2 := Acorn.Cslu.csluWireFactory.step w r1.2 p1
    CsluPerceiving.PercInv1 seed r1.1 r1.2 ∧
    r2.1 = otherFin2 r1.1 ∧
    CsluPerceiving.PercInv2 seed r1.1 rPos r2.2)

theorem csluWireFactory_perceiving_steps01_foundation_certified :
    CsluPerceivingSteps01FoundationCertified :=
  ⟨csluWireFactory_perceiving_core_foundation_certified,
   fun seed rPos =>
     let h1 := CsluPerceivingSteps.perc_step0 seed
     let h2 := CsluPerceivingSteps.perc_step1 seed _ rPos _ h1
     ⟨h1, h2.1, h2.2⟩⟩

def CsluPerceivingSteps02FoundationCertified : Prop :=
  CsluPerceivingSteps01FoundationCertified ∧
  (∀ (seed : UInt64) (rPos : Bool),
    let w := AgentV2PerceivingFrame2Worlds.perceivingProbeWireInterface
    let p0 := AgentV2PerceivingFrame2Worlds.perceivingProbePercept
      AgentV2PerceivingFrame2Worlds.perceivingPlusObs
      (ActionMask.all AgentV2PerceivingFrame2Worlds.perceivingProbeInterface.maxActions)
      Binary32.zero
    let r1 := Acorn.Cslu.csluWireFactory.step w (Acorn.Cslu.csluWireFactory.init w seed) p0
    let rew := if rPos then Binary32.one else AgentV2PerceivingFrame2Worlds.perceivingNegOne32
    let p1 := AgentV2PerceivingFrame2Worlds.perceivingProbePercept
      AgentV2PerceivingFrame2Worlds.perceivingMinusObs (singletonMask2 (otherFin2 r1.1)) rew
    let r2 := Acorn.Cslu.csluWireFactory.step w r1.2 p1
    let p2 := AgentV2PerceivingFrame2Worlds.perceivingProbePercept
      AgentV2PerceivingFrame2Worlds.perceivingEmptyObs (singletonMask2 (otherFin2 r1.1)) rew
    let r3 := Acorn.Cslu.csluWireFactory.step w r2.2 p2
    r3.1 = otherFin2 r1.1 ∧
    CsluPerceiving.PercInv3 seed r1.1 rPos r3.2)

theorem csluWireFactory_perceiving_steps02_foundation_certified :
    CsluPerceivingSteps02FoundationCertified :=
  ⟨csluWireFactory_perceiving_steps01_foundation_certified,
   fun seed rPos =>
     let h1 := CsluPerceivingSteps.perc_step0 seed
     let h2 := CsluPerceivingSteps.perc_step1 seed _ rPos _ h1
     CsluPerceivingSteps.perc_step2 seed _ rPos _ h2.2⟩

def CsluPerceivingSteps04FoundationCertified : Prop :=
  CsluPerceivingSteps02FoundationCertified ∧
  (∀ (seed : UInt64) (rPos : Bool),
    let w := AgentV2PerceivingFrame2Worlds.perceivingProbeWireInterface
    let p0 := AgentV2PerceivingFrame2Worlds.perceivingProbePercept
      AgentV2PerceivingFrame2Worlds.perceivingPlusObs
      (ActionMask.all AgentV2PerceivingFrame2Worlds.perceivingProbeInterface.maxActions)
      Binary32.zero
    let r1 := Acorn.Cslu.csluWireFactory.step w (Acorn.Cslu.csluWireFactory.init w seed) p0
    let rew := if rPos then Binary32.one else AgentV2PerceivingFrame2Worlds.perceivingNegOne32
    let p1 := AgentV2PerceivingFrame2Worlds.perceivingProbePercept
      AgentV2PerceivingFrame2Worlds.perceivingMinusObs (singletonMask2 (otherFin2 r1.1)) rew
    let r2 := Acorn.Cslu.csluWireFactory.step w r1.2 p1
    let p2 := AgentV2PerceivingFrame2Worlds.perceivingProbePercept
      AgentV2PerceivingFrame2Worlds.perceivingEmptyObs (singletonMask2 (otherFin2 r1.1)) rew
    let r3 := Acorn.Cslu.csluWireFactory.step w r2.2 p2
    let p3 := AgentV2PerceivingFrame2Worlds.perceivingProbePercept
      AgentV2PerceivingFrame2Worlds.perceivingEmptyObs (singletonMask2 r1.1) Binary32.zero
    let r4 := Acorn.Cslu.csluWireFactory.step w r3.2 p3
    let p4 := AgentV2PerceivingFrame2Worlds.perceivingProbePercept
      AgentV2PerceivingFrame2Worlds.perceivingEmptyObs (singletonMask2 (otherFin2 r1.1))
      Binary32.zero
    let r5 := Acorn.Cslu.csluWireFactory.step w r4.2 p4
    r4.1 = r1.1 ∧
    CsluPerceiving.PercInv4 seed r1.1 rPos r4.2 ∧
    r5.1 = otherFin2 r1.1 ∧
    CsluPerceiving.PercInv5 seed r1.1 rPos r5.2)

theorem csluWireFactory_perceiving_steps04_foundation_certified :
    CsluPerceivingSteps04FoundationCertified :=
  ⟨csluWireFactory_perceiving_steps02_foundation_certified,
   fun seed rPos =>
     let h1 := CsluPerceivingSteps.perc_step0 seed
     let h2 := CsluPerceivingSteps.perc_step1 seed _ rPos _ h1
     let h3 := CsluPerceivingSteps.perc_step2 seed _ rPos _ h2.2
     let h4 := CsluPerceivingSteps.perc_step3 seed _ rPos _ h3.2
     let h5 := CsluPerceivingStep4.perc_step4 seed _ rPos _ h4.2
     ⟨h4.1, h4.2, h5.1, h5.2⟩⟩

def CsluPerceivingFoundationCertified : Prop :=
  CsluPerceivingSteps04FoundationCertified ∧
  (csluDefaultProbeSeedDist.failProb
    (fun s => seedExploresAt 5 csluSeedToRng s = true) ≤ 1 / 4) ∧
  (∀ (seed : UInt64),
    seedExploresAt 5 csluSeedToRng seed = false →
    ∀ (idx : Fin 2 × Bool)
      (π : ActionPerm
        AgentV2PerceivingFrame2Worlds.perceivingProbeInterface.maxActions.word.toNat)
      (σ : PolyObsRelabel AgentV2PerceivingFrame2Worlds.perceivingProbeInterface),
      (π.invFun (PolyKernel.actionAt
        (permutePolyWorld π (relabelPolyWorld σ
          (AgentV2PerceivingFrame2Worlds.perceivingProbeWorld idx)))
        (wireFactoryPolyAgent Acorn.Cslu.csluWireFactory
          AgentV2PerceivingFrame2Worlds.perceivingProbeWireInterface seed)
        AgentV2PerceivingFrame2Worlds.perceivingProbeStart 5)).val =
        (AgentV2PerceivingFrame2Worlds.perceivingGoalAction idx).val)

theorem csluWireFactory_perceiving_foundation_certified :
    CsluPerceivingFoundationCertified :=
  ⟨csluWireFactory_perceiving_steps04_foundation_certified,
   CsluPerceiving.csluDefaultProbeSeedDist_failProb5_le,
   fun seed hNoExp idx π σ =>
     CsluPerceiving.csluWireFactory_perceiving_joint_solves seed hNoExp idx π σ⟩

def CsluStreamFoundationCertified : Prop :=
  CsluPerceivingFoundationCertified ∧
  (∀ t2 : Fin 2,
    let w := CsluStreamPerceiving.percW
    let maskAll := ActionMask.all AgentV2PerceivingFrame2Worlds.perceivingProbeInterface.maxActions
    let pE := CsluStreamPerceiving.percPercept
      AgentV2PerceivingFrame2Worlds.perceivingEmptyObs maskAll Binary32.zero
    let r0 := Acorn.Cslu.csluWireFactory.init w 0
    let s0 := Acorn.Cslu.csluWireFactory.step w r0 pE
    let s1 := Acorn.Cslu.csluWireFactory.step w s0.2 pE
    let s2 := Acorn.Cslu.csluWireFactory.step w s1.2 pE
    let a2 := s2.1
    let rew3 := if a2 == t2 then Binary32.one else Binary32.one.negate
    let p3 := CsluStreamPerceiving.percPercept
      AgentV2PerceivingFrame2Worlds.perceivingEmptyObs (singletonMask2 a2) rew3
    let s3 := Acorn.Cslu.csluWireFactory.step w s2.2 p3
    let s4 := Acorn.Cslu.csluWireFactory.step w s3.2 pE
    let p5 := CsluStreamPerceiving.percPercept
      AgentV2PerceivingFrame2Worlds.perceivingEmptyObs (singletonMask2 t2) Binary32.one
    let s5 := Acorn.Cslu.csluWireFactory.step w s4.2 p5
    s4.1 = t2 ∧ (Acorn.Cslu.csluWireFactory.step w s5.2 pE).1 = t2) ∧
  (∀ t1 t2 : Fin 2,
    let w := CsluStreamRegimeShift.rsW
    let maskAll := ActionMask.all binaryProbeInterface.maxActions
    let pAll0 := CsluStreamRegimeShift.rsPercept maskAll Binary32.zero
    let s0 := Acorn.Cslu.csluWireFactory.init w 0
    let r1 := Acorn.Cslu.csluWireFactory.step w s0 pAll0
    let a0 := r1.1
    let hit1 : Bool := a0 == t1
    let rew1 := if hit1 then Binary32.one else Binary32.one.negate
    let p1 := CsluStreamRegimeShift.rsPercept (singletonMask2 (otherFin2 a0)) rew1
    let r2 := Acorn.Cslu.csluWireFactory.step w r1.2 p1
    let r3 := Acorn.Cslu.csluWireFactory.step w r2.2 pAll0
    let same : Bool := t1 == t2
    let rew3 := if same then Binary32.one else Binary32.one.negate
    let p3 := CsluStreamRegimeShift.rsPercept (singletonMask2 t1) rew3
    let p5 := CsluStreamRegimeShift.rsPercept (singletonMask2 t1) Binary32.zero
    let r4 := Acorn.Cslu.csluWireFactory.step w r3.2 p3
    let r5 := Acorn.Cslu.csluWireFactory.step w r4.2 p3
    let r6 := Acorn.Cslu.csluWireFactory.step w r5.2 p5
    let r7 := Acorn.Cslu.csluWireFactory.step w r6.2 pAll0
    let p7 := CsluStreamRegimeShift.rsPercept (singletonMask2 t2) Binary32.one
    let r8 := Acorn.Cslu.csluWireFactory.step w r7.2 p7
    let p8 := CsluStreamRegimeShift.rsPercept (singletonMask2 t2) Binary32.zero
    let r9 := Acorn.Cslu.csluWireFactory.step w r8.2 p8
    r3.1 = t1 ∧ r7.1 = t2 ∧ (Acorn.Cslu.csluWireFactory.step w r9.2 pAll0).1 = t2)

theorem csluWireFactory_stream_foundation_certified :
    CsluStreamFoundationCertified :=
  ⟨csluWireFactory_perceiving_foundation_certified,
   CsluStreamPerceiving.csluWireFactory_percStream_inr_steps,
   CsluStreamRegimeShift.csluWireFactory_rsStream_inr_steps⟩

end AcornVerif.V2.CsluFoundation
