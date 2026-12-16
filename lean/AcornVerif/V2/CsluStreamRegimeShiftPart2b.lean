module

public import AcornVerif.V2.CsluZeroObsPart3
public import AcornVerif.V2.CsluStreamRegimeShiftPart2a
public import AcornVerif.V2.CsluStreamRegimeShiftPart2b1
public import AcornVerif.V2.CsluRegimeShiftPart5

@[expose] public section

namespace AcornVerif.V2.CsluStreamRegimeShift

open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open Float.Model (Format)
open AcornVerif.Intent.R2A2CapImplementation
  (admit32_of_finite admit32_finite updateBeta32_and_stepSize32_bounds)
open AcornVerif.Intent.R2A2CapImplementation.Internal
  (saturate32_exact ulp32_le_m23 forWire_betaMin forWire_betaMaxBias
    forWire_betaMaxOf_bias forWire_etaOf_bias defaultBetaMin_val etaBias_ln_spec)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.CsluRegimeShift
open AcornVerif.V2.CsluStream

theorem rs_stream_step6 {a0 : Fin 2} {hit1 same : Bool}
    {s6 : Acorn.Cslu.CsluState rsW} {pr6 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt6 : RsCsluState6 0 a0 hit1 same s6 pr6) :
    let pAll0 := rsPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let t2 : Fin 2 := if same then a2 else otherFin2 a2
    let out := Acorn.Cslu.csluWireFactory.step rsW s6 pAll0
    out.1 = t2 ∧ ∃ pr7, RsStreamSt7 a0 hit1 same out.2 pr7 := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init rsW 0
  let wMem0 := s0.memHead.wMem
  have hInitW := csluInit_wMem_act2 rsW rfl 0
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  let t2 : Fin 2 := if same then a2 else otherFin2 a2
  let pAll0 : PolyPercept rsW.iface :=
    rsPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
  have hT2Eq : (if hit1 == same then a0 else otherFin2 a0) = t2 := by
    dsimp only [t2, a2]; cases hit1 <;> cases same <;> simp [otherFin2_other]
  obtain ⟨a6, s7, hOut6⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s6 pAll0 = (a, r) := ⟨_, _, rfl⟩
  rw [hOut6]; dsimp only
  have hAct6 : a6 = t2 := by
    have h1 := cslu_rs_step6_all_select hSt6 csluSeed0_noExplore6_rs
    dsimp only at h1; rw [hT2Eq] at h1; exact (congrArg Prod.fst hOut6).symm.trans h1
  have hEmpty := binaryProbePercept_empty_obs pAll0
  have hBias6All : ∀ a : Fin 2, (getB32 s6.head.wBias a.val).Finite ∧
      |numerical32 (getB32 s6.head.wBias a.val)| ≤ 1 := fun a => by
    rcases fin2_eq_or_eq_other a2 a with rfl | rfl
    · refine ⟨hSt6.wBiasA2F, ?_⟩
      cases hS : same <;> cases hH : hit1
      · have h1 := hSt6.wBiasA2B.2.2.2 hS hH; rw [abs_le]; constructor <;> linarith
      · have h1 := hSt6.wBiasA2B.2.2.1 hS hH; rw [abs_le]; constructor <;> linarith
      · have h1 := hSt6.wBiasA2B.2.1 hS hH; rw [abs_le]; constructor <;> linarith
      · have h1 := hSt6.wBiasA2B.1 hS hH; rw [abs_le]; constructor <;> linarith
    · refine ⟨hSt6.wBiasOthF, ?_⟩
      cases hH : hit1
      · have h1 := abs_le.mp (hSt6.wBiasOthB.2 hH); rw [abs_le]; constructor <;> linarith
      · have h1 := hSt6.wBiasOthB.1 hH; rw [abs_le]; constructor <;> linarith
  have hS6Step := csluStep_zeroObs_inv rsW s6 pAll0 hSt6.inv (by rw [hSt6.stepCnt]; decide)
    hEmpty.1 hEmpty.2 (fun a => ⟨(hBias6All a).1, (hBias6All a).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hSt6.bv i hi).1, (hSt6.bv i hi).2.trans (by norm_num)⟩)
  have hS6Mem := csluStep_zeroObs_mem_eq rsW s6 pAll0 hSt6.inv (by rw [hSt6.stepCnt]; decide)
    hEmpty.1 hEmpty.2
  rw [← Acorn.Cslu.csluWireFactory_step_eq, hOut6] at hS6Step hS6Mem
  dsimp only at hS6Step hS6Mem
  set obs6 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s6.cfg)
    s6.cfg.baseCfg pAll0.obs).val
  have hObs6 : ∀ j, getB32 obs6 j = .zero :=
    encodeObs_allZero s6.cfg.baseCfg pAll0.obs hEmpty.1 hEmpty.2
  set fwd6 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s6.cfg s6.mem obs6).val
  set fwdB6 := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s6 obs6 fwd6.2.2).val
  set qVals6 := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s6
    obs6 fwdB6.1 fwd6.2.2).val
  have hSel6 : (selectActionRawCosted (w := rsW) defaultR2A2CapOps s6.cfg.baseCfg qVals6
      pAll0.available s6.actRng).val.1 = t2 := hS6Step.1.symm.trans hAct6
  have hFwd6Abs : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 fwd6.2.2 i).Finite ∧ |numerical32 (getB32 fwd6.2.2 i)| ≤ rsH7Abs i := fun i hi hEv =>
    rs_fwd_abs_step s6 obs6 hSt6.inv hObs6 (by norm_num) (by norm_num) rs_exp_2008 (by norm_num)
      (rs_table_step_check i hi).1.1 i hi hEv (hSt6.bg i hi) (hSt6.bv i hi)
      ⟨(hSt6.hCur i hi hEv).1, le_min (hSt6.hCur i hi hEv).2.1 (hSt6.hCur i hi hEv).2.2,
        (hSt6.hCur i hi hEv).2.2.trans (by norm_num)⟩ (rs_table_step_check i hi).1.2
  have hWMem0Ev : ∀ a : Fin 2, ∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 wMem0 (a.val * 16 + i))| ≤ 885 / 10000 := fun a i hi hEv => by
    have hW := hInitW i hi hEv
    rcases cslu_fin2_cases a with rfl | rfl
    · simpa using hW.2.2.1
    · simpa using hW.2.2.2.1
  have hWMem6Ev : ∀ a : Fin 2, ∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 s6.memHead.wMem (a.val * 16 + i))| ≤
        if a = a2 then 927 / 10000 else 885 / 10000 := fun a i hi hEv => by
    have h0 := hWMem0Ev a i hi hEv
    by_cases hA : a = a2
    · rw [ite_eq_left hA, hA]
      have hD := abs_le.mp (hSt6.wMemA2 i hi hEv)
      have hIU := (rs_hAbs_le_half i hi).2.2.2.2
      have h0' := abs_le.mp (hWMem0Ev a2 i hi hEv)
      rw [abs_le]; constructor <;> linarith
    · rw [ite_eq_right hA]
      have hO : a = otherFin2 a2 := (fin2_eq_or_eq_other a2 a).resolve_left hA
      rw [hO, hSt6.wMemOth i hi]; exact hWMem0Ev (otherFin2 a2) i hi hEv
  have hWMem6All1 : ∀ idx, |numerical32 (getB32 s6.memHead.wMem idx)| ≤ 1 / 10 := fun idx => by
    by_cases hLt : idx < 32
    · by_cases hE : (idx % 16) % 2 = 0
      · let a : Fin 2 := ⟨idx / 16, by omega⟩
        rw [show idx = a.val * 16 + idx % 16 by dsimp only [a]; omega]
        have h1 := hWMem6Ev a (idx % 16) (by omega) hE
        by_cases hA : a = a2
        · rw [ite_eq_left hA] at h1; linarith
        · rw [ite_eq_right hA] at h1; linarith
      · rw [show idx = (idx / 16) * 16 + idx % 16 by omega,
            (hSt6.inv.wMem_odd_zero (idx / 16) (idx % 16) (by omega) (by omega)).2, abs_zero]
        norm_num
    · unfold getB32; have hSz : s6.memHead.wMem.size = 32 := hSt6.inv.wMem_size
      rw [dite_eq_right (by omega), zero32_val, abs_zero]; norm_num
  have hQ6A2 := rs_evalQ_err s6 pAll0 hSt6.inv
    (fun a => ⟨(hBias6All a).1, (hBias6All a).2.trans (by norm_num)⟩)
    (fun i hi hEv => ⟨(hFwd6Abs i hi hEv).1,
      (hFwd6Abs i hi hEv).2.trans ((rs_hAbs_le_half i hi).1.trans (by norm_num))⟩)
    rsH7Abs (fun i hi hEv => (hFwd6Abs i hi hEv).2) a2 (wMax := 927 / 10000) (by norm_num)
    (fun idx => (hWMem6All1 idx).trans (by norm_num))
    (fun i hi hEv => by have h1 := hWMem6Ev a2 i hi hEv; rwa [ite_eq_left rfl] at h1) hEmpty
  have hQ6Oth := rs_evalQ_err s6 pAll0 hSt6.inv
    (fun a => ⟨(hBias6All a).1, (hBias6All a).2.trans (by norm_num)⟩)
    (fun i hi hEv => ⟨(hFwd6Abs i hi hEv).1,
      (hFwd6Abs i hi hEv).2.trans ((rs_hAbs_le_half i hi).1.trans (by norm_num))⟩)
    rsH7Abs (fun i hi hEv => (hFwd6Abs i hi hEv).2) (otherFin2 a2)
    (wMax := 885 / 10000) (by norm_num)
    (fun idx => (hWMem6All1 idx).trans (by norm_num))
    (fun i hi hEv => by
      have h1 := hWMem6Ev (otherFin2 a2) i hi hEv
      rwa [ite_eq_right (otherFin2_ne a2)] at h1) hEmpty
  rw [sum_rsH7Abs] at hQ6A2 hQ6Oth
  set q6T2 := getB32 qVals6 t2.val
  have hQ6T2B : q6T2.Finite ∧
      |numerical32 q6T2 - numerical32 (getB32 s6.head.wBias t2.val)| ≤
        if same then 67 / 1000 else 64 / 1000 := by
    dsimp only [q6T2, t2]
    cases same
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hQ6Oth.1, hQ6Oth.2.trans (by norm_num)⟩
    · simp only [↓reduceIte]
      exact ⟨hQ6A2.1, hQ6A2.2.trans (by norm_num)⟩
  obtain ⟨pr7, hPr7, hPr7A, hPr7Q, hPr7H⟩ := hS6Step.2.2.2.2.2.1
  have hLearn6 := hS6Step.2.2.2.2.2.2.2 pr6 hSt6.prev
  have hMem6L := hS6Mem.2.2 pr6 hSt6.prev
  obtain ⟨hSig6, hTd6F, hTd6Abs, hPrQSame, hWB7A2B, hWBT2Same, hGapSame, hGapDiff, hBB7A2B⟩ :=
    rs_stream_step6_bias hSt6 hBias6All hWMem0Ev q6T2 hQ6T2B
  have hRn6 : applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s6.cfg)
      s6.cfg.baseCfg s6.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps pAll0.reward) =
      (Binary32.one, .zero) := by
    rw [hSt6.inv.cfg_eq, hSt6.sigmaR]; exact applyRewNorm_from_one rsW .zero (Or.inl rfl)
  have hG6 : s6.cfg.baseCfg.gamma = defaultGamma := by rw [hSt6.inv.cfg_eq]; rfl
  set td6 := (admit32 (Binary32.zero.add ((defaultGamma.mul q6T2).sub pr6.base.qVal))).project
    ⟨0x43800000⟩
  have hWB7A2Eq : getB32 s7.head.wBias a2.val =
      (r2a2BiasScalarStep Binary32.one (getB32 s6.head.wBias a2.val)
        (getB32 s6.head.betaBias a2.val) (getB32 s6.head.hBias a2.val)
        (getB32 s6.head.vBias a2.val) .zero q6T2 pr6.base.qVal).2.1 := by
    have h1 := hLearn6.2.1
    have hPA : (pr6.base.action : Fin rsW.iface.maxActions.word.toNat) = a2 := hSt6.prAct
    rw [hSt6.sigmaR, hPA, hSel6] at h1; exact h1
  have hBB7A2Eq : getB32 s7.head.betaBias a2.val =
      (r2a2BiasScalarStep Binary32.one (getB32 s6.head.wBias a2.val)
        (getB32 s6.head.betaBias a2.val) (getB32 s6.head.hBias a2.val)
        (getB32 s6.head.vBias a2.val) .zero q6T2 pr6.base.qVal).2.2.1 := by
    have h1 := hLearn6.2.2.1
    have hPA : (pr6.base.action : Fin rsW.iface.maxActions.word.toNat) = a2 := hSt6.prAct
    rw [hSt6.sigmaR, hPA, hSel6] at h1; exact h1
  have hOth6 := hLearn6.2.2.2.2.2.1 (otherFin2 a2) (by rw [hSt6.prAct]; exact otherFin2_ne a2)
  let pr6W : Acorn.Cslu.CsluPrevRecord rsW.iface.maxActions.word.toNat := pr6
  have hMH6Eq : s7.memHead = (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire rsW) s6.head s6.memHead pr6W td6).val.2 := by
    have h1 := hMem6L.1
    rw [hRn6, hG6, hSel6, hSt6.inv.cfg_eq] at h1; exact h1
  have hUpdM6 := updateMemHead_zeroObs_detail_of rsW s6.head s6.memHead pr6W td6
    (bLim := -425 / 100) (by norm_num) hSt6.inv.betaMem_size hSt6.inv.wMem_size hTd6F
    (hTd6Abs.trans (by norm_num))
    (fun i hi => by
      rw [show pr6W.prevH = s6.mem.dyn.hCur from hSt6.prPrevH]
      by_cases hEv : i % 2 = 0
      · exact ⟨(hSt6.hCur i hi hEv).1, (hSt6.hCur i hi hEv).2.2.trans (by norm_num)⟩
      · exact ⟨(hSt6.inv.hCur_odd_zero i (by omega)).1,
          by rw [(hSt6.inv.hCur_odd_zero i (by omega)).2, abs_zero]; norm_num⟩)
    (fun i _ hOdd => by
      rw [show pr6W.prevH = s6.mem.dyn.hCur from hSt6.prPrevH]
      exact hSt6.inv.hCur_odd_zero i hOdd)
    (fun i hi => hSt6.betaMem pr6W.base.action i hi)
    (fun i hi => ⟨hSt6.inv.wMem_finite _, (hWMem6All1 _).trans (by norm_num)⟩)
  refine ⟨hAct6, pr7, {
    inv := hS6Step.2.1
    stepCnt := by rw [hS6Step.2.2.2.1, hSt6.stepCnt]
    rng := by rw [hS6Step.2.2.1, hSt6.rng, ← Rng.advance_add]
    sigmaR := by
      have h1 := hLearn6.1
      have hPA : (pr6.base.action : Fin rsW.iface.maxActions.word.toNat) = a2 := hSt6.prAct
      rw [hSt6.sigmaR, hPA, hSel6] at h1; exact h1.trans hSig6
    prev := hPr7
    prAct := hPr7A.trans hSel6
    prPrevH := hPr7H.trans hS6Step.2.2.2.2.1.symm
    prQF := by rw [hPr7Q, hSel6]; exact hQ6T2B.1
    prQErr := by
      rw [hPr7Q, hSel6]
      cases hS : same
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hQ := hQ6T2B.2; simp only [hS, Bool.false_eq_true, ↓reduceIte] at hQ
        have hT2O : t2 = otherFin2 a2 := by dsimp only [t2]; rw [hS]; rfl
        have hQEq : q6T2 = getB32 qVals6 (otherFin2 a2).val := by dsimp only [q6T2]; rw [hT2O]
        rw [hT2O, hOth6.1, ← hQEq]; rw [hT2O] at hQ; exact hQ
      · simp only [↓reduceIte]
        have hT2A : t2 = a2 := by dsimp only [t2]; rw [hS]; rfl
        have hQEq : q6T2 = getB32 qVals6 a2.val := by dsimp only [q6T2]; rw [hT2A]
        rw [hT2A, hWB7A2Eq, ← hQEq]; exact hPrQSame hS
    wBiasAll := fun a => by
      rcases fin2_eq_or_eq_other a2 a with rfl | rfl
      · rw [hWB7A2Eq]; exact hWB7A2B
      · rw [hOth6.1]; exact hBias6All (otherFin2 a2)
    wBiasT2B := ⟨fun hS => by rw [hWB7A2Eq]; exact hWBT2Same hS,
      fun _ => by
        rw [hOth6.1]; cases hH : hit1
        · have h1 := abs_le.mp (hSt6.wBiasOthB.2 hH); rw [abs_le]; constructor <;> linarith
        · have h1 := hSt6.wBiasOthB.1 hH; rw [abs_le]; constructor <;> linarith⟩
    wBiasGap := ⟨fun hS => by rw [hWB7A2Eq, hOth6.1]; exact hGapSame hS,
      fun hS => by rw [hWB7A2Eq, hOth6.1]; exact hGapDiff hS⟩
    bBiasT2 := by
      cases hS : same
      · dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [a2] at hOth6; rw [hOth6.2.1]
        exact ⟨hSt6.bBiasOthF, by rw [hSt6.bBiasOthV]; linarith [cslu_bBias_init_bounds.1],
          fun _ => hSt6.bBiasOthV, by rw [hSt6.bBiasOthV]; exact cslu_bBias_max_bounds.1⟩
      · dsimp only; simp only [↓reduceIte]
        dsimp only [a2] at hBB7A2Eq; rw [hBB7A2Eq]
        exact ⟨hBB7A2B.1, hBB7A2B.2.1, fun h => absurd h (by decide), hBB7A2B.2.2⟩
    wMemOth := fun i hi => by
      rw [hMH6Eq]
      have hEq := (hUpdM6.1 (otherFin2 a2)
        (by rw [show pr6W.base.action = a2 from hSt6.prAct]; exact otherFin2_ne a2) i hi).1
      dsimp only [a2] at hEq
      rw [hEq]; exact hSt6.wMemOth i hi
    wMemA2 := fun i hi hEv => by
      rw [hMH6Eq]
      have h1 := (hUpdM6.2 i hi).2.2.2.2
      rw [show pr6W.base.action = (if hit1 then a0 else otherFin2 a0) from hSt6.prAct,
        show pr6W.prevH = s6.mem.dyn.hCur from hSt6.prPrevH] at h1
      have hD6 := abs_le.mp (hSt6.wMemA2 i hi hEv)
      have hA1 := abs_le.mp h1
      have hHC := (hSt6.hCur i hi hEv).2.1
      have hT := hTd6Abs
      rw [abs_le]
      constructor <;> nlinarith only [hA1.1, hA1.2, hD6.1, hD6.2, hHC, hT,
        abs_nonneg (numerical32 td6), abs_nonneg (numerical32 (getB32 s6.mem.dyn.hCur i))]
    betaMem := fun a i hi => by
      rw [hMH6Eq]
      by_cases hA : a = a2
      · rw [ite_eq_left hA, hA]
        have h1 := hUpdM6.2 i hi
        have hPA : pr6W.base.action = a2 := hSt6.prAct
        rw [hPA] at h1
        have hOld := hSt6.betaMem a2 i hi
        exact ⟨h1.1, h1.2.1, h1.2.2.1.trans (by linarith [hOld.2.2])⟩
      · rw [ite_eq_right hA]
        have hNe : (a : Fin rsW.iface.maxActions.word.toNat) ≠ pr6W.base.action := by
          rw [show pr6W.base.action = a2 from hSt6.prAct]; exact hA
        have hEq := (hUpdM6.1 a hNe i hi).2
        rw [hEq]; exact hSt6.betaMem a i hi
    bg := fun i hi => by
      have hP7 := hMem6L.2.1; rw [hSt6.inv.cfg_eq] at hP7; rw [hP7]
      exact cslu_recLearn_bg_step_abs rsW s6.mem _ _ hSt6.inv.bg_size (b := 2008 / 10000)
        (by norm_num) (by norm_num) hSt6.bg i hi
    bv := fun i hi => by
      have h1 := hLearn6.2.2.2.2.2.2.2.1 i hi; have h0 := hSt6.bv i hi
      have hA1 := abs_le.mp h1.2; have hA0 := abs_le.mp h0.2
      exact ⟨h1.1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    hCur := fun i hi hEv => by rw [hS6Step.2.2.2.2.1]; exact hFwd6Abs i hi hEv
    traces := rs_stream_step6_traces hSt6 obs6 fwd6 td6 hObs6 rfl hWMem6All1 hTd6F hTd6Abs
      (by
        have h1 := hMem6L.2.2.2.1; have h2 := hMem6L.2.2.2.2.1; have h3 := hMem6L.2.2.2.2.2.1
        have h4 := hMem6L.2.2.2.2.2.2.1; have h5 := hMem6L.2.2.2.2.2.2.2.1
        have h6 := hMem6L.2.2.2.2.2.2.2.2
        rw [hRn6, hG6, hSel6, hSt6.inv.cfg_eq] at h1 h2 h3 h4 h5 h6
        exact ⟨h1, h2, h3, h4, h5, h6⟩)
    bigW0 := rs_stream_step6_bigW0 hSt6 obs6 hObs6 hS6Step.2.2.2.2.1 hLearn6.2.2.2.2.2.2.2.1 }⟩

end AcornVerif.V2.CsluStreamRegimeShift
