module

public import AcornVerif.V2.CsluBridgePart3b
public import AcornVerif.V2.CsluZeroObsInit
public import AcornVerif.V2.CsluZeroObsPart1b1
public import AcornVerif.V2.CsluZeroObsPart2
public import AcornVerif.V2.CsluZeroObsPart3
public import AcornVerif.V2.CsluZeroObsAdv
public import AcornVerif.V2.CsluZeroObs

@[expose] public section

namespace AcornVerif.V2.CsluFoundation

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap Acorn.Cslu
open AcornVerif.CurrentArithmetic AcornVerif.V2.AgentV2Frame2
open AcornVerif.V2.CsluBridge AcornVerif.V2.CsluZeroObs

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

end AcornVerif.V2.CsluFoundation
