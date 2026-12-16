module

public import AcornVerif.V2.CsluStreamPerceivingPart2b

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

theorem perc_inr_step5_6 (wMem0 : Array Binary32) (a2 t2 : Fin 2) (hit : Bool)
    (hHit : hit = (a2 == t2))
    (r5 : Acorn.Cslu.CsluState percW)
    (pr5 : Acorn.Cslu.CsluPrevRecord percW.iface.maxActions.word.toNat)
    (hWMem0B : ∀ idx, |numerical32 (getB32 wMem0 idx)| ≤ 885 / 10000)
    (hSt5 : PercInrSt5 wMem0 a2 t2 hit r5 pr5) :
    let p5 := percPercept perceivingEmptyObs (singletonMask2 t2) Binary32.one
    let pE := percPercept perceivingEmptyObs
      (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero
    let r6 := (Acorn.Cslu.csluWireFactory.step percW r5 p5).2
    (Acorn.Cslu.csluWireFactory.step percW r6 pE).1 = t2 := by
  dsimp only
  let maskAll := ActionMask.all perceivingProbeInterface.maxActions
  let p5 : PolyPercept percW.iface :=
    percPercept perceivingEmptyObs (singletonMask2 t2) Binary32.one
  let pE : PolyPercept percW.iface := percPercept perceivingEmptyObs maskAll Binary32.zero
  obtain ⟨a5, r6, hOut5⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState percW),
      Acorn.Cslu.csluWireFactory.step percW r5 p5 = (a, r) := ⟨_, _, rfl⟩
  rw [hOut5]; dsimp only
  have hT2Hit : (if hit then a2 else otherFin2 a2) = t2 := by
    rw [hHit]
    rcases cslu_fin2_cases a2 with rfl | rfl <;> rcases cslu_fin2_cases t2 with rfl | rfl <;> rfl
  have hWB5All : ∀ a : Fin 2, (getB32 r5.head.wBias a.val).Finite ∧
      |numerical32 (getB32 r5.head.wBias a.val)| ≤ 1 := fun a => by
    rcases fin2_eq_or_eq_other a2 a with rfl | rfl
    · refine ⟨hSt5.wBiasA2.1, ?_⟩
      rcases Bool.eq_false_or_eq_true hit with hH | hH
      · have h1 := hSt5.wBiasA2.2.1 hH; rw [abs_le]; constructor <;> linarith
      · have h1 := hSt5.wBiasA2.2.2 hH; rw [abs_le]; constructor <;> linarith
    · rw [hSt5.wBiasO]; exact ⟨zero32_finite, by rw [zero32_val, abs_zero]; norm_num⟩
  have hEmpty5 := percEmptyObs_empty (singletonMask2 t2) Binary32.one
  have hS5Step := csluStep_zeroObs_inv percW r5 p5 hSt5.inv (by rw [hSt5.cnt]; decide)
    hEmpty5.1 hEmpty5.2 (fun a => ⟨(hWB5All a).1, (hWB5All a).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hSt5.bv i hi).1, (hSt5.bv i hi).2.trans (by norm_num)⟩)
  have hS5Mem := csluStep_zeroObs_mem_eq percW r5 p5 hSt5.inv (by rw [hSt5.cnt]; decide)
    hEmpty5.1 hEmpty5.2
  have hFQ5 := perc_zeroObs_fwd_q_bound r5 p5 hSt5.inv hEmpty5.1 hEmpty5.2
    (dBg := 1004 / 10000) (gScale := 112 / 100) (bBv := 1004 / 10000)
    (hScale := 55 / 1000) (hConst := 2 / 100000) (wMax := 885 / 10000)
    (by norm_num) (by norm_num) perc_exp_1004
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun i hi _ => hSt5.bg i hi) (fun i hi _ => hSt5.bv i hi) hSt5.hCur
    (fun a => ⟨(hWB5All a).1, (hWB5All a).2.trans (by norm_num)⟩)
    (fun idx => by rw [hSt5.wMem]; exact hWMem0B idx)
  rw [← Acorn.Cslu.csluWireFactory_step_eq, hOut5] at hS5Step hS5Mem
  dsimp only at hS5Step hS5Mem
  set obs5 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps r5.cfg)
    r5.cfg.baseCfg p5.obs).val
  set fwdRec5 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps r5.cfg r5.mem obs5).val
  set fwdB5 := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps r5 obs5 fwdRec5.2.2).val
  set qVals5 := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps r5
    obs5 fwdB5.1 fwdRec5.2.2).val
  have hSel5 : (selectActionRawCosted (w := percW) defaultR2A2CapOps r5.cfg.baseCfg qVals5
      p5.available r5.actRng).val.1 = t2 :=
    selectActionRaw_singleton percW r5.cfg.baseCfg qVals5 (singletonMask2 t2) t2
      (fun x => perc_singleton_allowed t2 x) r5.actRng
  have hCnt6 : r6.stepCount = 6 := by rw [hS5Step.2.2.2.1, hSt5.cnt]
  have hRng6 : r6.actRng = Rng.advance 12 (csluSeedToRng 0) := by
    rw [hS5Step.2.2.1, hSt5.rng, ← Rng.advance_add]
  have hHCur6 : ∀ i, i < 16 → i % 2 = 0 → (getB32 r6.mem.dyn.hCur i).Finite ∧
      |numerical32 (getB32 r6.mem.dyn.hCur i)| ≤ (170 / 1000) * initGateUpper i + 4 / 100000 := by
    intro i hi hEv; rw [hS5Step.2.2.2.2.1]
    have h1 := hFQ5.1 i hi hEv
    have hIU : 0 ≤ initGateUpper i := by
      linarith [(g0Val_bounds i hi hEv).1, (g0Val_bounds i hi hEv).2.1]
    exact ⟨h1.1, by nlinarith only [h1.2, hIU]⟩
  have hU5 := hS5Step.2.2.2.2.2.2.2 pr5 hSt5.prev
  have hM5L := hS5Mem.2.2 pr5 hSt5.prev
  have hBv6 : ∀ i, i < 16 → (getB32 r6.mem.params.bv i).Finite ∧
      |numerical32 (getB32 r6.mem.params.bv i)| ≤ 1506 / 10000 := fun i hi => by
    have h1 := hU5.2.2.2.2.2.2.2.1 i hi; have h0 := hSt5.bv i hi
    have hA1 := abs_le.mp h1.2; have hA0 := abs_le.mp h0.2
    exact ⟨h1.1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hBg6 : ∀ i, i < 16 → (getB32 r6.mem.params.bg i).Finite ∧
      |numerical32 (getB32 r6.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
        1506 / 10000 := fun i hi => by
    have hP6 := hM5L.2.1; rw [hSt5.inv.cfg_eq] at hP6; rw [hP6]
    exact cslu_recLearn_bg_step_abs percW r5.mem _ _ hSt5.inv.bg_size (b := 1004 / 10000)
      (by norm_num) (by norm_num) hSt5.bg i hi
  set q5T2 := getB32 qVals5 t2.val
  have hQ5T2Err : q5T2.Finite ∧
      |numerical32 q5T2 - numerical32 (getB32 r5.head.wBias t2.val)| ≤ 18 / 1000 :=
    ⟨(hFQ5.2 t2).1, (hFQ5.2 t2).2.trans (by norm_num)⟩
  obtain ⟨hTd5Bounds, hUpdB, hGapB⟩ :=
    perc_inr_step5_bias wMem0 a2 t2 hit r5 pr5 hSt5 hT2Hit hWB5All q5T2 hQ5T2Err
  have hWB6Gap : (∀ a : Fin 2, (getB32 r6.head.wBias a.val).Finite ∧
      |numerical32 (getB32 r6.head.wBias a.val)| ≤ 10) ∧
      110 / 1000 ≤ numerical32 (getB32 r6.head.wBias t2.val) -
        numerical32 (getB32 r6.head.wBias (otherFin2 t2).val) := by
    have hWB6T2Eq : getB32 r6.head.wBias t2.val =
        (r2a2BiasScalarStep Binary32.one (getB32 r5.head.wBias t2.val)
          (getB32 r5.head.betaBias t2.val) (getB32 r5.head.hBias t2.val)
          (getB32 r5.head.vBias t2.val) Binary32.one q5T2 pr5.base.qVal).2.1 := by
      have h1 := hU5.2.1
      rw [hSt5.sig, hSt5.prA, hSel5] at h1; exact h1
    have hOth5 := hU5.2.2.2.2.2.1 (otherFin2 t2) (by rw [hSt5.prA]; exact otherFin2_ne t2)
    refine ⟨fun a => ?_, by rw [hWB6T2Eq, hOth5.1]; exact hGapB⟩
    rcases fin2_eq_or_eq_other t2 a with hE | hE
    · rw [hE, hWB6T2Eq]; exact hUpdB
    · rw [hE, hOth5.1]
      exact ⟨(hWB5All (otherFin2 t2)).1, (hWB5All (otherFin2 t2)).2.trans (by norm_num)⟩
  have hWMem6B : ∀ idx, |numerical32 (getB32 r6.memHead.wMem idx)| ≤ 90 / 1000 := by
    have hRn5 : applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps r5.cfg)
        r5.cfg.baseCfg r5.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p5.reward) =
        (Binary32.one, Binary32.one) := by
      rw [hSt5.inv.cfg_eq, hSt5.sig]
      exact applyRewNorm_from_one percW Binary32.one (Or.inr (Or.inl rfl))
    have hG5 : r5.cfg.baseCfg.gamma = defaultGamma := by rw [hSt5.inv.cfg_eq]; rfl
    set td5 := (admit32 (Binary32.one.add
      ((defaultGamma.mul q5T2).sub pr5.base.qVal))).project ⟨0x43800000⟩
    have hTd5Abs : |numerical32 td5| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [hTd5Bounds.2.1, hTd5Bounds.2.2]
    have hPr5HLim : ∀ i, i < 16 → (getB32 pr5.prevH i).Finite ∧
        |numerical32 (getB32 pr5.prevH i)| ≤ 28 / 1000 := fun i hi => by
      rw [hSt5.prPrevH]
      by_cases hEv : i % 2 = 0
      · have h1 := hSt5.hCur i hi hEv
        have hIU : initGateUpper i ≤ 1 / 2 := by
          unfold initGateUpper
          rcases (by omega : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨ i / 2 = 4 ∨
            i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7) with h | h | h | h | h | h | h | h <;>
            rw [h] <;> norm_num
        exact ⟨h1.1, by nlinarith only [h1.2, hIU]⟩
      · have hZ := hSt5.inv.hCur_odd_zero i (by omega)
        exact ⟨hZ.1, by rw [hZ.2, abs_zero]; norm_num⟩
    have hUpdM := updateMemHead_zeroObs_detail percW r5.head r5.memHead pr5 td5
      hSt5.inv.betaMem_size hSt5.inv.wMem_size hTd5Bounds.1 hTd5Abs
      (fun i hi => ⟨(hPr5HLim i hi).1, (hPr5HLim i hi).2.trans (by norm_num)⟩)
      (fun i _ hOdd => by rw [hSt5.prPrevH]; exact hSt5.inv.hCur_odd_zero i hOdd)
      (fun i hi => ⟨(hSt5.bMem pr5.base.action i hi).1, (hSt5.bMem pr5.base.action i hi).2.1,
        by linarith [(hSt5.bMem pr5.base.action i hi).2.2]⟩)
      (fun i hi => ⟨hSt5.inv.wMem_finite _,
        by rw [hSt5.wMem]; exact (hWMem0B _).trans (by norm_num)⟩)
    intro idx
    by_cases hLt : idx < 32
    · have hMH : r6.memHead = (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire percW) r5.head r5.memHead pr5 td5).val.2 := by
        have h1 := hM5L.1
        rw [hRn5, hG5, hSel5, hSt5.inv.cfg_eq] at h1; exact h1
      rw [hMH]
      let a : Fin 2 := ⟨idx / 16, by omega⟩
      have hMod : idx % 16 < 16 := Nat.mod_lt _ (by decide)
      have hIdx : idx = a.val * 16 + idx % 16 := by dsimp only [a]; omega
      rw [hIdx]
      by_cases hA : a = pr5.base.action
      · rw [hA]
        have h1 := (hUpdM.2 (idx % 16) hMod).2.2.2.2
        have h0 := hWMem0B (pr5.base.action.val * 16 + idx % 16)
        rw [hSt5.wMem] at h1
        have hP := (hPr5HLim (idx % 16) hMod).2
        have hA1 := abs_le.mp h1; have hA0 := abs_le.mp h0
        have hTd11 : |numerical32 td5| ≤ 11 / 10 := by
          rw [abs_le]; constructor <;> linarith [hTd5Bounds.2.1, hTd5Bounds.2.2]
        rw [abs_le]; constructor <;> nlinarith only [hA1.1, hA1.2, hA0.1, hA0.2, hP, hTd11,
          abs_nonneg (numerical32 td5), abs_nonneg (numerical32 (getB32 pr5.prevH (idx % 16)))]
      · rw [(hUpdM.1 a hA (idx % 16) hMod).1, hSt5.wMem]
        exact (hWMem0B _).trans (by norm_num)
    · unfold getB32
      have hSz : r6.memHead.wMem.size = 32 := hS5Step.2.1.wMem_size
      rw [dite_eq_right (by omega), zero32_val, abs_zero]; norm_num
  have hEmptyE := percEmptyObs_empty maskAll .zero
  have hS6Step := csluStep_zeroObs_inv percW r6 pE hS5Step.2.1 (by rw [hCnt6]; decide)
    hEmptyE.1 hEmptyE.2 (fun a => ⟨(hWB6Gap.1 a).1, (hWB6Gap.1 a).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hBv6 i hi).1, (hBv6 i hi).2.trans (by norm_num)⟩)
  have hFQ6 := perc_zeroObs_fwd_q_bound r6 pE hS5Step.2.1 hEmptyE.1 hEmptyE.2
    (dBg := 1506 / 10000) (gScale := 118 / 100) (bBv := 1506 / 10000)
    (hScale := 170 / 1000) (hConst := 4 / 100000) (wMax := 90 / 1000)
    (by norm_num) (by norm_num) perc_exp_1506
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (fun i hi _ => hBg6 i hi) (fun i hi _ => hBv6 i hi) hHCur6
    hWB6Gap.1 hWMem6B
  have hNoExp6 := noExp_of_seedExploresAt_cslu r6 hS5Step.2.1.cfg_eq hRng6 csluSeed0_noExplore6
  rw [Acorn.Cslu.csluWireFactory_step_eq, hS6Step.1]
  refine select_unique_arm_cslu percW rfl t2 r6 _ hS5Step.2.1.cfg_eq hNoExp6
    (fun a => (hFQ6.2 a).1) (fun a hNe => ?_)
  have hO := (fin2_eq_or_eq_other t2 a).resolve_left hNe
  subst hO
  have h1 := abs_le.mp ((hFQ6.2 t2).2.trans (by norm_num : _ ≤ (36 / 1000 : ℚ)))
  have h2 := abs_le.mp ((hFQ6.2 (otherFin2 t2)).2.trans (by norm_num : _ ≤ (36 / 1000 : ℚ)))
  have h3 := abs_le.mp (hWB6Gap.1 t2).2
  have h4 := abs_le.mp (hWB6Gap.1 (otherFin2 t2)).2
  exact ⟨by linarith [h1.1, h2.2, hWB6Gap.2],
    by rw [abs_le]; constructor <;> linarith,
    by rw [abs_le]; constructor <;> linarith⟩

end AcornVerif.V2.CsluStreamPerceiving
