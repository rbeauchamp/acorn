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

@[expose] public section

namespace AcornVerif.V2.CsluFoundation

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap Acorn.Cslu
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

end AcornVerif.V2.CsluFoundation
