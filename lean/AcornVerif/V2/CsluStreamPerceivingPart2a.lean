module

public import AcornVerif.V2.CsluStreamPerceivingPart2a1
public import AcornVerif.V2.CsluStreamCore
public import AcornVerif.V2.CsluZeroObsPart2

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
open AcornVerif.V2.CsluStream

theorem perc_inr_step3 (wMem0 : Array Binary32) (a2 : Fin 2) (hit : Bool)
    (r3 : Acorn.Cslu.CsluState percW)
    (pr3 : Acorn.Cslu.CsluPrevRecord percW.iface.maxActions.word.toNat)
    (hWMem0B : ∀ idx, |numerical32 (getB32 wMem0 idx)| ≤ 885 / 10000)
    (hZ3 : PercZeroState wMem0 (-48 / 10 + 11 / 100 + 11 / 100 + 11 / 100) r3)
    (hCnt3 : r3.stepCount = 3) (hRng3 : r3.actRng = Rng.advance 6 (csluSeedToRng 0))
    (hPr3 : r3.prev = some pr3) (hPr3A : pr3.base.action = a2)
    (hPr3Q0 : IsZero32 pr3.base.qVal) (hPr3H0 : ∀ i, i < 16 → IsZero32 (getB32 pr3.prevH i)) :
    let rew3 : Binary32 := if hit then Binary32.one else Binary32.one.negate
    let p3 := percPercept perceivingEmptyObs (singletonMask2 a2) rew3
    let out := Acorn.Cslu.csluWireFactory.step percW r3 p3
    ∃ pr4, PercInrSt4 wMem0 a2 hit out.2 pr4 := by
  dsimp only
  let rew3 : Binary32 := if hit then Binary32.one else Binary32.one.negate
  let p3 : PolyPercept percW.iface := percPercept perceivingEmptyObs (singletonMask2 a2) rew3
  obtain ⟨a3, r4, hOut3⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState percW),
      Acorn.Cslu.csluWireFactory.step percW r3 p3 = (a, r) := ⟨_, _, rfl⟩
  rw [hOut3]; dsimp only
  have hEmpty3 := percEmptyObs_empty (singletonMask2 a2) rew3
  have hS3Step := csluStep_zeroObs_inv percW r3 p3 hZ3.inv (by rw [hCnt3]; decide)
    hEmpty3.1 hEmpty3.2
    (fun a => by rw [hZ3.wBias a]; exact ⟨zero32_finite, by rw [zero32_val, abs_zero]; norm_num⟩)
    (fun i hi => by rw [hZ3.bv i hi]; exact ⟨zero32_finite, by rw [zero32_val, abs_zero]; norm_num⟩)
  have hS3Mem := csluStep_zeroObs_mem_eq percW r3 p3 hZ3.inv (by rw [hCnt3]; decide)
    hEmpty3.1 hEmpty3.2
  have hFQ3 := perc_zeroObs_zero_fwd_qVals r3 p3 hZ3.inv hEmpty3.1 hEmpty3.2
    hZ3.wBias hZ3.bv hZ3.hCur
  rw [← Acorn.Cslu.csluWireFactory_step_eq, hOut3] at hS3Step hS3Mem
  dsimp only at hS3Step hS3Mem
  have hSel3 : a3 = a2 := hS3Step.1.trans (selectActionRaw_singleton percW r3.cfg.baseCfg _
    (singletonMask2 a2) a2 (fun x => perc_singleton_allowed a2 x) r3.actRng)
  obtain ⟨pr4, hPr4, hPr4A, hPr4Q, hPr4H⟩ := hS3Step.2.2.2.2.2.1
  have hU3 := hS3Step.2.2.2.2.2.2.2 pr3 hPr3
  have hM3 := hS3Mem.2.2 pr3 hPr3
  set obs3 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps r3.cfg)
    r3.cfg.baseCfg p3.obs).val
  set fwdRec3 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps r3.cfg r3.mem obs3).val
  set fwdB3 := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps r3 obs3 fwdRec3.2.2).val
  set qVals3 := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps r3
    obs3 fwdB3.1 fwdRec3.2.2).val
  set act3 := (selectActionRawCosted (w := percW) defaultR2A2CapOps r3.cfg.baseCfg qVals3
    p3.available r3.actRng).val.1
  have hRB3 := perc_rewBiasStep_eq hit (getB32 qVals3 act3.val) pr3.base.qVal (hFQ3.2 act3) hPr3Q0
  have hOth3 := hU3.2.2.2.2.2.1 (otherFin2 a2) (by rw [hPr3A]; exact otherFin2_ne a2)
  refine ⟨pr4, {
    inv := hS3Step.2.1
    cnt := by rw [hS3Step.2.2.2.1, hCnt3]
    rng := by rw [hS3Step.2.2.1, hRng3, ← Rng.advance_add]
    sig := by
      rw [hU3.1, hZ3.sig, hPr3A, hZ3.wBias, hZ3.bBias, hZ3.hBias, hZ3.vBias]; exact hRB3.1
    prev := hPr4
    prA := hPr4A.trans (hS3Step.1.symm.trans hSel3)
    prQ0 := by rw [hPr4Q]; exact hFQ3.2 act3
    prH0 := fun i hi => by rw [hPr4H]; exact hFQ3.1 i hi
    hCur0 := fun i hi => by rw [hS3Step.2.2.2.2.1]; exact hFQ3.1 i hi
    wBiasA2 := by
      rw [← hPr3A, hU3.2.1, hZ3.sig, hPr3A, hZ3.wBias, hZ3.bBias, hZ3.hBias, hZ3.vBias]
      exact hRB3.2.1
    bBiasA2 := by
      rw [← hPr3A, hU3.2.2.1, hZ3.sig, hPr3A, hZ3.wBias, hZ3.bBias, hZ3.hBias, hZ3.vBias]
      exact hRB3.2.2
    wBiasO := hOth3.1.trans (hZ3.wBias _)
    bBiasO := hOth3.2.1.trans (hZ3.bBias _)
    hBiasO := hOth3.2.2.1.trans (hZ3.hBias _)
    vBiasO := hOth3.2.2.2.trans (hZ3.vBias _)
    wMem := fun idx => (hU3.2.2.2.2.2.2.1 hPr3H0 idx).2.trans (hZ3.wMem idx)
    bv := fun i hi => by
      have h1 := hU3.2.2.2.2.2.2.2.1 i hi
      rw [hZ3.bv i hi, zero32_val, sub_zero] at h1; exact h1
    bg := fun i hi => by
      have hP4 := hM3.2.1; rw [hZ3.inv.cfg_eq] at hP4; rw [hP4]
      exact cslu_recLearn_bg_step_abs percW r3.mem _ _ hZ3.inv.bg_size (b := 0) (by norm_num)
        (by norm_num) (fun j hj => by
          rw [hZ3.bg j hj, sub_self, abs_zero]
          exact ⟨(initBgForUnit_finite_bounds j hj).1, le_refl _⟩) i hi
    bMem := by
      have hTd3B : (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
          ((applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps r3.cfg) r3.cfg.baseCfg
            r3.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p3.reward)).2.add
            ((r3.cfg.baseCfg.gamma.mul (getB32 qVals3 act3.val)).sub pr3.base.qVal))).project
          Acorn.Cslu.defaultTdClip = rew3 := by
        have hG : r3.cfg.baseCfg.gamma = defaultGamma := by rw [hZ3.inv.cfg_eq]; rfl
        have hRn : applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps r3.cfg)
            r3.cfg.baseCfg r3.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p3.reward) =
            (Binary32.one, rew3) := by
          rw [hZ3.inv.cfg_eq, hZ3.sig]
          refine applyRewNorm_from_zero percW rew3 ?_
          cases hit <;> simp [rew3]
        rw [hRn, hG]
        rcases isZero32_cases (hFQ3.2 act3) with h1 | h1 <;>
          rcases isZero32_cases hPr3Q0 with h2 | h2 <;>
          rw [h1, h2] <;>
          (cases hit <;> dsimp only [rew3] <;> decide)
      have hUpdM := updateMemHead_zeroObs_detail percW r3.head r3.memHead pr3 rew3
        hZ3.inv.betaMem_size hZ3.inv.wMem_size (by cases hit <;> decide)
        (by cases hit <;> simp only [rew3, Bool.false_eq_true, ↓reduceIte, one32_val, negOne32_val,
          abs_neg, abs_one] <;> norm_num)
        (fun i hi => ⟨(hPr3H0 i hi).1, by rw [(hPr3H0 i hi).2, abs_zero]; norm_num⟩)
        (fun i hi _ => hPr3H0 i hi)
        (fun i hi => ⟨(hZ3.bMem pr3.base.action i hi).1, (hZ3.bMem pr3.base.action i hi).2.1,
          by linarith [(hZ3.bMem pr3.base.action i hi).2.2]⟩)
        (fun i hi => ⟨hZ3.inv.wMem_finite _,
          by rw [hZ3.wMem]; exact (hWMem0B _).trans (by norm_num)⟩)
      intro a i hi
      have hMH : r4.memHead = (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire percW) r3.head r3.memHead pr3 rew3).val.2 := by
        have h1 := hM3.1
        change r4.memHead = (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps r3.cfg
          r3.head r3.memHead pr3 _).val.2 at h1
        rw [hTd3B, hZ3.inv.cfg_eq] at h1; exact h1
      rw [hMH]
      by_cases hA : a = pr3.base.action
      · subst hA; have h1 := hUpdM.2 i hi
        exact ⟨h1.1, h1.2.1, h1.2.2.1.trans (by linarith [(hZ3.bMem pr3.base.action i hi).2.2])⟩
      · have hEq := (hUpdM.1 a hA i hi).2
        change getB32 _ (a.val * 16 + i) = getB32 r3.memHead.betaMem (a.val * 16 + i) at hEq
        rw [hEq]
        have h1 := hZ3.bMem a i hi; exact ⟨h1.1, h1.2.1, by linarith [h1.2.2]⟩ }⟩

structure PercInrSt5 (wMem0 : Array Binary32) (a2 t2 : Fin 2) (hit : Bool)
    (r5 : Acorn.Cslu.CsluState percW)
    (pr5 : Acorn.Cslu.CsluPrevRecord percW.iface.maxActions.word.toNat) : Prop where
  inv : CsluZeroObsInv percW r5
  cnt : r5.stepCount = 5
  rng : r5.actRng = Rng.advance 10 (csluSeedToRng 0)
  sig : r5.sigmaR = Binary32.one
  prev : r5.prev = some pr5
  prA : pr5.base.action = t2
  prPrevH : pr5.prevH = r5.mem.dyn.hCur
  prQErr : pr5.base.qVal.Finite ∧
    |numerical32 pr5.base.qVal - (if hit then (1 / 16 : ℚ) else 0)| ≤ 6 / 1000
  hCur : ∀ i, i < 16 → i % 2 = 0 → (getB32 r5.mem.dyn.hCur i).Finite ∧
    |numerical32 (getB32 r5.mem.dyn.hCur i)| ≤ (55 / 1000) * initGateUpper i + 2 / 100000
  wBiasA2 : (getB32 r5.head.wBias a2.val).Finite ∧
    (hit = true → 64 / 1000 ≤ numerical32 (getB32 r5.head.wBias a2.val) ∧
      numerical32 (getB32 r5.head.wBias a2.val) ≤ 72 / 1000) ∧
    (hit = false → -(64 / 1000) ≤ numerical32 (getB32 r5.head.wBias a2.val) ∧
      numerical32 (getB32 r5.head.wBias a2.val) ≤ -(61 / 1000))
  bBiasA2 : (getB32 r5.head.betaBias a2.val).Finite ∧
    numerical32 r2a2BetaBiasInitConst - 91 / 1000 ≤ numerical32 (getB32 r5.head.betaBias a2.val) ∧
    numerical32 (getB32 r5.head.betaBias a2.val) ≤ numerical32 r2a2BetaBiasMaxConst
  wBiasO : getB32 r5.head.wBias (otherFin2 a2).val = .zero
  bBiasO : getB32 r5.head.betaBias (otherFin2 a2).val = r2a2BetaBiasInitConst
  wMem : ∀ idx, numerical32 (getB32 r5.memHead.wMem idx) = numerical32 (getB32 wMem0 idx)
  bv : ∀ i, i < 16 → (getB32 r5.mem.params.bv i).Finite ∧
    |numerical32 (getB32 r5.mem.params.bv i)| ≤ 1004 / 10000
  bg : ∀ i, i < 16 → (getB32 r5.mem.params.bg i).Finite ∧
    |numerical32 (getB32 r5.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
      1004 / 10000
  bMem : ∀ a : Fin 2, ∀ i, i < 16 →
    (getB32 r5.memHead.betaMem (a.val * 16 + i)).Finite ∧
    -16 ≤ numerical32 (getB32 r5.memHead.betaMem (a.val * 16 + i)) ∧
    numerical32 (getB32 r5.memHead.betaMem (a.val * 16 + i)) ≤ -425 / 100

theorem perc_inr_step4 (wMem0 : Array Binary32) (a2 t2 : Fin 2) (hit : Bool)
    (hHit : hit = (a2 == t2))
    (r4 : Acorn.Cslu.CsluState percW)
    (pr4 : Acorn.Cslu.CsluPrevRecord percW.iface.maxActions.word.toNat)
    (hWMem0B : ∀ idx, |numerical32 (getB32 wMem0 idx)| ≤ 885 / 10000)
    (hSt4 : PercInrSt4 wMem0 a2 hit r4 pr4) :
    let pE := percPercept perceivingEmptyObs
      (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero
    let out := Acorn.Cslu.csluWireFactory.step percW r4 pE
    out.1 = t2 ∧ ∃ pr5, PercInrSt5 wMem0 a2 t2 hit out.2 pr5 := by
  dsimp only
  let maskAll := ActionMask.all perceivingProbeInterface.maxActions
  let pE : PolyPercept percW.iface := percPercept perceivingEmptyObs maskAll Binary32.zero
  obtain ⟨a4, r5, hOut4⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState percW),
      Acorn.Cslu.csluWireFactory.step percW r4 pE = (a, r) := ⟨_, _, rfl⟩
  rw [hOut4]; dsimp only
  have hPos1V : numerical32 r2a2BiasPos1Const = 1 / 16 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num
  have hNeg1V : numerical32 r2a2BiasNeg1Const = -(1 / 16) := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -(1 / 16); norm_num
  have hWB4A2V : (getB32 r4.head.wBias a2.val).Finite ∧
      numerical32 (getB32 r4.head.wBias a2.val) = if hit then 1 / 16 else -(1 / 16) := by
    rw [hSt4.wBiasA2]
    rcases Bool.eq_false_or_eq_true hit with hH | hH
    · rw [hH]; simp only [↓reduceIte]; exact ⟨by decide, hPos1V⟩
    · rw [hH]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨by decide, hNeg1V⟩
  have hWB4All : ∀ a : Fin 2, (getB32 r4.head.wBias a.val).Finite ∧
      |numerical32 (getB32 r4.head.wBias a.val)| ≤ 1 := fun a => by
    rcases fin2_eq_or_eq_other a2 a with rfl | rfl
    · refine ⟨hWB4A2V.1, ?_⟩; rw [hWB4A2V.2]; cases hit <;> norm_num
    · rw [hSt4.wBiasO]; exact ⟨zero32_finite, by rw [zero32_val, abs_zero]; norm_num⟩
  have hT2Hit : (if hit then a2 else otherFin2 a2) = t2 := by
    rw [hHit]
    rcases cslu_fin2_cases a2 with rfl | rfl <;> rcases cslu_fin2_cases t2 with rfl | rfl <;> rfl
  have hWB4T2 : numerical32 (getB32 r4.head.wBias t2.val) = if hit then 1 / 16 else 0 := by
    rcases Bool.eq_false_or_eq_true hit with hH | hH
    · have hE : t2 = a2 := by rw [← hT2Hit, hH]; rfl
      rw [hE, hWB4A2V.2, hH]; rfl
    · have hE : t2 = otherFin2 a2 := by rw [← hT2Hit, hH]; rfl
      rw [hE, hSt4.wBiasO, zero32_val, hH]; rfl
  have hEmptyE := percEmptyObs_empty maskAll .zero
  have hS4Step := csluStep_zeroObs_inv percW r4 pE hSt4.inv (by rw [hSt4.cnt]; decide)
    hEmptyE.1 hEmptyE.2 (fun a => ⟨(hWB4All a).1, (hWB4All a).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hSt4.bv i hi).1, (hSt4.bv i hi).2.trans (by norm_num)⟩)
  have hS4Mem := csluStep_zeroObs_mem_eq percW r4 pE hSt4.inv (by rw [hSt4.cnt]; decide)
    hEmptyE.1 hEmptyE.2
  have hFQ4 := perc_zeroObs_fwd_q_bound r4 pE hSt4.inv hEmptyE.1 hEmptyE.2
    (dBg := 502 / 10000) (gScale := 106 / 100) (bBv := 502 / 10000)
    (hScale := 0) (hConst := 0) (wMax := 885 / 10000)
    (by norm_num) (by norm_num) perc_exp_502 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i hi _ => hSt4.bg i hi) (fun i hi _ => hSt4.bv i hi)
    (fun i hi _ => ⟨(hSt4.hCur0 i hi).1, by rw [(hSt4.hCur0 i hi).2, abs_zero]; norm_num⟩)
    (fun a => ⟨(hWB4All a).1, (hWB4All a).2.trans (by norm_num)⟩)
    (fun idx => by rw [hSt4.wMem]; exact hWMem0B idx)
  rw [← Acorn.Cslu.csluWireFactory_step_eq, hOut4] at hS4Step hS4Mem
  dsimp only at hS4Step hS4Mem
  have hQ4Err : ∀ a : Fin 2, |numerical32 (getB32 _ a.val) -
      numerical32 (getB32 r4.head.wBias a.val)| ≤ 6 / 1000 := fun a =>
    (hFQ4.2 a).2.trans (by norm_num)
  have hNoExp4 := noExp_of_seedExploresAt_cslu r4 hSt4.inv.cfg_eq hSt4.rng csluSeed0_noExplore4
  have hA4Eq : a4 = t2 := by
    rw [hS4Step.1, ← hT2Hit]
    refine select_unique_arm_cslu percW rfl (if hit then a2 else otherFin2 a2) r4 _
      hSt4.inv.cfg_eq hNoExp4 (fun a => (hFQ4.2 a).1) (fun a hNe => ?_)
    have hO := (fin2_eq_or_eq_other (if hit then a2 else otherFin2 a2) a).resolve_left hNe
    subst hO
    have h1 := abs_le.mp (hQ4Err a2); have h2 := abs_le.mp (hQ4Err (otherFin2 a2))
    rw [hWB4A2V.2] at h1; rw [hSt4.wBiasO, zero32_val] at h2
    rcases Bool.eq_false_or_eq_true hit with hH | hH
    · rw [hH] at h1 ⊢; simp only [↓reduceIte] at h1 ⊢
      exact ⟨by linarith, by rw [abs_le]; constructor <;> linarith,
        by rw [abs_le]; constructor <;> linarith⟩
    · rw [hH] at h1 ⊢; simp only [Bool.false_eq_true, ↓reduceIte, otherFin2_other] at h1 ⊢
      exact ⟨by linarith, by rw [abs_le]; constructor <;> linarith,
        by rw [abs_le]; constructor <;> linarith⟩
  obtain ⟨pr5, hPr5, hPr5A, hPr5Q, hPr5H⟩ := hS4Step.2.2.2.2.2.1
  have hSel4Eq : (selectActionRawCosted (w := percW) defaultR2A2CapOps r4.cfg.baseCfg _
      pE.available r4.actRng).val.1 = t2 := hS4Step.1.symm.trans hA4Eq
  have hPr5QErr : pr5.base.qVal.Finite ∧
      |numerical32 pr5.base.qVal - (if hit then (1 / 16 : ℚ) else 0)| ≤ 6 / 1000 := by
    rw [hPr5Q, hSel4Eq, ← hWB4T2]; exact ⟨(hFQ4.2 t2).1, hQ4Err t2⟩
  have hU4 := hS4Step.2.2.2.2.2.2.2 pr4 hSt4.prev
  have hM4L := hS4Mem.2.2 pr4 hSt4.prev
  have hBias4B := r2a2BiasScalarStep_from_one_bounds percW
    (getB32 r4.head.wBias a2.val) (getB32 r4.head.betaBias a2.val)
    (getB32 r4.head.hBias a2.val) (getB32 r4.head.vBias a2.val) .zero
    pr5.base.qVal pr4.base.qVal (hWB4All a2).1 ((hWB4All a2).2.trans (by norm_num))
    (by rw [hSt4.bBiasA2]; decide) (by rw [hSt4.bBiasA2, cslu_bBias_init_val]; norm_num)
    (by rw [hSt4.bBiasA2]; exact cslu_bBias_max_bounds.1) (Or.inl rfl)
    hPr5QErr.1 (by
      have h1 := abs_le.mp hPr5QErr.2
      rcases Bool.eq_false_or_eq_true hit with hH | hH
      · rw [hH] at h1; simp only [↓reduceIte] at h1
        rw [abs_le]; constructor <;> linarith
      · rw [hH] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
        rw [abs_le]; constructor <;> linarith)
    hSt4.prQ0.1 (by rw [hSt4.prQ0.2, abs_zero]; norm_num)
    (dLo := 0) (dHi := 0) (by norm_num) (by norm_num)
    (by rw [hSt4.bBiasA2]; linarith) (by rw [hSt4.bBiasA2]; linarith)
  have hOth4 := hU4.2.2.2.2.2.1 (otherFin2 a2) (by rw [hSt4.prA]; exact otherFin2_ne a2)
  have hWB5A2Eq : getB32 r5.head.wBias a2.val =
      (r2a2BiasScalarStep Binary32.one (getB32 r4.head.wBias a2.val)
        (getB32 r4.head.betaBias a2.val) (getB32 r4.head.hBias a2.val)
        (getB32 r4.head.vBias a2.val) .zero pr5.base.qVal pr4.base.qVal).2.1 := by
    rw [← hSt4.prA, hU4.2.1, hSt4.sig, hSt4.prA, ← hPr5Q]; rfl
  have hBB5A2Eq : getB32 r5.head.betaBias a2.val =
      (r2a2BiasScalarStep Binary32.one (getB32 r4.head.wBias a2.val)
        (getB32 r4.head.betaBias a2.val) (getB32 r4.head.hBias a2.val)
        (getB32 r4.head.vBias a2.val) .zero pr5.base.qVal pr4.base.qVal).2.2.1 := by
    rw [← hSt4.prA, hU4.2.2.1, hSt4.sig, hSt4.prA, ← hPr5Q]; rfl
  refine ⟨hA4Eq, pr5, {
    inv := hS4Step.2.1
    cnt := by rw [hS4Step.2.2.2.1, hSt4.cnt]
    rng := by rw [hS4Step.2.2.1, hSt4.rng, ← Rng.advance_add]
    sig := by rw [hU4.1, hSt4.sig, hSt4.prA, ← hPr5Q]; exact hBias4B.1
    prev := hPr5
    prA := hPr5A.trans hSel4Eq
    prPrevH := hPr5H.trans hS4Step.2.2.2.2.1.symm
    prQErr := hPr5QErr
    hCur := fun i hi hEv => by
      rw [hS4Step.2.2.2.2.1]
      have h1 := hFQ4.1 i hi hEv
      have hIU : 0 ≤ initGateUpper i := by
        linarith [(g0Val_bounds i hi hEv).1, (g0Val_bounds i hi hEv).2.1]
      exact ⟨h1.1, by nlinarith only [h1.2, hIU]⟩
    wBiasA2 := by
      rw [hWB5A2Eq]
      obtain ⟨eff, hEffLo, _, hEffHi, hWErr⟩ := hBias4B.2.2.2.2.2.2.2.2.2.2
      have hTdE := abs_le.mp hBias4B.2.2.1
      have hWE := abs_le.mp hWErr
      have hPQ := abs_le.mp hPr5QErr.2
      rw [zero32_val, hSt4.prQ0.2, zero_add, sub_zero] at hTdE
      have hEL : (56 / 1000 : ℚ) ≤ eff := by
        have : (56 / 1000 : ℚ) ≤ min ((1 / 16 : ℚ) * (1 + (0 - 91 / 1000) / 4) ^ 4 - 1 / 100000)
            (799 / 10000) := by norm_num
        linarith
      have hEH : eff ≤ 801 / 10000 := le_trans hEffHi (min_le_left _ _)
      refine ⟨hBias4B.2.2.2.1, fun hH => ?_, fun hH => ?_⟩
      · rw [hH] at hPQ; simp only [↓reduceIte] at hPQ
        rw [hWB4A2V.2, hH] at hWE; simp only [↓reduceIte] at hWE
        constructor <;> nlinarith
      · rw [hH] at hPQ; simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hPQ
        rw [hWB4A2V.2, hH] at hWE; simp only [Bool.false_eq_true, ↓reduceIte] at hWE
        constructor <;> nlinarith
    bBiasA2 := by
      rw [hBB5A2Eq]
      have hStep := hBias4B.2.2.2.2.2.2.2.2.2.1
        (by rw [hSt4.bBiasA2, cslu_bBias_init_val]; norm_num)
      have hBI : numerical32 (getB32 r4.head.betaBias a2.val) =
          numerical32 r2a2BetaBiasInitConst := congrArg numerical32 hSt4.bBiasA2
      exact ⟨hBias4B.2.2.2.2.1, by linarith [hStep.1, hBI], hBias4B.2.2.2.2.2.2.2.1⟩
    wBiasO := hOth4.1.trans hSt4.wBiasO
    bBiasO := hOth4.2.1.trans hSt4.bBiasO
    wMem := fun idx => (hU4.2.2.2.2.2.2.1 hSt4.prH0 idx).2.trans (hSt4.wMem idx)
    bv := fun i hi => by
      have h1 := hU4.2.2.2.2.2.2.2.1 i hi; have h0 := hSt4.bv i hi
      have hA1 := abs_le.mp h1.2; have hA0 := abs_le.mp h0.2
      exact ⟨h1.1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    bg := fun i hi => by
      have hP5 := hM4L.2.1; rw [hSt4.inv.cfg_eq] at hP5; rw [hP5]
      exact cslu_recLearn_bg_step_abs percW r4.mem _ _ hSt4.inv.bg_size (b := 502 / 10000)
        (by norm_num) (by norm_num) hSt4.bg i hi
    bMem := by
      have hRn4 : applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps r4.cfg)
          r4.cfg.baseCfg r4.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps pE.reward) =
          (Binary32.one, .zero) := by
        rw [hSt4.inv.cfg_eq, hSt4.sig]; exact applyRewNorm_from_one percW .zero (Or.inl rfl)
      have hG4 : r4.cfg.baseCfg.gamma = defaultGamma := by rw [hSt4.inv.cfg_eq]; rfl
      set td4 := (admit32 (Binary32.zero.add ((defaultGamma.mul pr5.base.qVal).sub
        pr4.base.qVal))).project ⟨0x43800000⟩
      have hTd4B : td4.Finite ∧ |numerical32 td4| ≤ 2 := by
        refine ⟨hBias4B.2.1, ?_⟩
        have h1 := abs_le.mp hBias4B.2.2.1; have h2 := abs_le.mp hPr5QErr.2
        rw [zero32_val, hSt4.prQ0.2] at h1
        rcases Bool.eq_false_or_eq_true hit with hH | hH
        · rw [hH] at h2; simp only [↓reduceIte] at h2
          rw [abs_le]; constructor <;> linarith
        · rw [hH] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
          rw [abs_le]; constructor <;> linarith
      have hUpdM := updateMemHead_zeroObs_detail percW r4.head r4.memHead pr4 td4
        hSt4.inv.betaMem_size hSt4.inv.wMem_size hTd4B.1 hTd4B.2
        (fun i hi => ⟨(hSt4.prH0 i hi).1, by rw [(hSt4.prH0 i hi).2, abs_zero]; norm_num⟩)
        (fun i hi _ => hSt4.prH0 i hi)
        (fun i hi => ⟨(hSt4.bMem pr4.base.action i hi).1, (hSt4.bMem pr4.base.action i hi).2.1,
          by linarith [(hSt4.bMem pr4.base.action i hi).2.2]⟩)
        (fun i hi => ⟨hSt4.inv.wMem_finite _,
          by rw [hSt4.wMem]; exact (hWMem0B _).trans (by norm_num)⟩)
      intro a i hi
      have hMH : r5.memHead = (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire percW) r4.head r4.memHead pr4 td4).val.2 := by
        have h1 := hM4L.1
        rw [hRn4, hG4, ← hPr5Q, hSt4.inv.cfg_eq] at h1; exact h1
      rw [hMH]
      by_cases hA : a = pr4.base.action
      · subst hA; have h1 := hUpdM.2 i hi
        exact ⟨h1.1, h1.2.1, h1.2.2.1.trans (by linarith [(hSt4.bMem pr4.base.action i hi).2.2])⟩
      · have hEq := (hUpdM.1 a hA i hi).2
        change getB32 _ (a.val * 16 + i) = getB32 r4.memHead.betaMem (a.val * 16 + i) at hEq
        rw [hEq]
        have h1 := hSt4.bMem a i hi; exact ⟨h1.1, h1.2.1, by linarith [h1.2.2]⟩ }⟩

end AcornVerif.V2.CsluStreamPerceiving
