module

public import AcornVerif.V2.CsluZeroObsPart3
public import AcornVerif.V2.CsluStreamRegimeShiftPart1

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

theorem rs_stream_step8 {a0 : Fin 2} {hit1 same : Bool}
    {s8 : Acorn.Cslu.CsluState rsW}
    {pr8 : Acorn.Cslu.CsluPrevRecord rsW.iface.maxActions.word.toNat}
    (hSt8 : RsStreamSt8 a0 hit1 same s8 pr8) :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let t2 : Fin 2 := if same then a2 else otherFin2 a2
    let p8 := rsPercept (singletonMask2 t2) Binary32.zero
    let out := Acorn.Cslu.csluWireFactory.step rsW s8 p8
    out.1 = t2 ∧ RsStreamSt9 a0 hit1 same out.2 := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init rsW 0
  let wMem0 := s0.memHead.wMem
  have hInitW := csluInit_wMem_act2 rsW rfl 0
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  let t2 : Fin 2 := if same then a2 else otherFin2 a2
  let p8 : PolyPercept rsW.iface := rsPercept (singletonMask2 t2) Binary32.zero
  obtain ⟨a8, s9, hOut8⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s8 p8 = (a, r) := ⟨_, _, rfl⟩
  rw [hOut8]; dsimp only
  have hEmpty := binaryProbePercept_empty_obs p8
  have hS8Step := csluStep_zeroObs_inv rsW s8 p8 hSt8.inv (by rw [hSt8.stepCnt]; decide)
    hEmpty.1 hEmpty.2 (fun a => ⟨(hSt8.wBiasAll a).1, (hSt8.wBiasAll a).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hSt8.bv i hi).1, (hSt8.bv i hi).2.trans (by norm_num)⟩)
  have hS8Mem := csluStep_zeroObs_mem_eq rsW s8 p8 hSt8.inv (by rw [hSt8.stepCnt]; decide)
    hEmpty.1 hEmpty.2
  rw [← Acorn.Cslu.csluWireFactory_step_eq, hOut8] at hS8Step hS8Mem
  dsimp only at hS8Step hS8Mem
  set obs8 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s8.cfg)
    s8.cfg.baseCfg p8.obs).val
  have hObs8 : ∀ j, getB32 obs8 j = .zero :=
    encodeObs_allZero s8.cfg.baseCfg p8.obs hEmpty.1 hEmpty.2
  set fwd8 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s8.cfg s8.mem obs8).val
  set fwdB8 := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s8 obs8 fwd8.2.2).val
  set qVals8 := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s8
    obs8 fwdB8.1 fwd8.2.2).val
  have hSel8 : (selectActionRawCosted (w := rsW) defaultR2A2CapOps s8.cfg.baseCfg qVals8
      p8.available s8.actRng).val.1 = t2 :=
    selectActionRaw_singleton rsW s8.cfg.baseCfg qVals8 (singletonMask2 t2) t2
      (fun x => rs_singleton_allowed t2 x) s8.actRng
  have hAct8 : a8 = t2 := hS8Step.1.trans hSel8
  have hFwd8Abs : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 fwd8.2.2 i).Finite ∧ |numerical32 (getB32 fwd8.2.2 i)| ≤ rsH9Abs i := fun i hi hEv =>
    rs_fwd_abs_step s8 obs8 hSt8.inv hObs8 (by norm_num) (by norm_num) rs_exp_3012 (by norm_num)
      (rs_table_step_check i hi).2.2.1.1 i hi hEv (hSt8.bg i hi) (hSt8.bv i hi)
      ⟨(hSt8.hCur i hi hEv).1, (hSt8.hCur i hi hEv).2,
        (hSt8.hCur i hi hEv).2.trans ((rs_hAbs_le_half i hi).2.1.trans (by norm_num))⟩
      (rs_table_step_check i hi).2.2.1.2
  have hWMem0Ev : ∀ a : Fin 2, ∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 wMem0 (a.val * 16 + i))| ≤ 885 / 10000 := fun a i hi hEv => by
    have hW := hInitW i hi hEv
    rcases cslu_fin2_cases a with rfl | rfl
    · simpa using hW.2.2.1
    · simpa using hW.2.2.2.1
  have hWMem8T2 : ∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 s8.memHead.wMem (t2.val * 16 + i))| ≤
        if same then 101 / 1000 else 95 / 1000 := fun i hi hEv => by
    have hH7 := (rs_hAbs_le_half i hi).1
    have hH723 : rsH7Abs i ≤ 2336 / 10000 := by
      have hC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨
          i / 2 = 4 ∨ i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
      unfold rsH7Abs; rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
    have hIU := (rs_hAbs_le_half i hi).2.2.2.2
    have hD := hSt8.wMemDiff i hi hEv
    dsimp only [t2]; cases hS : same
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 := abs_le.mp (hD.2 hS).2; have h0 := abs_le.mp (hWMem0Ev (otherFin2 a2) i hi hEv)
      rw [abs_le]; constructor <;> linarith
    · simp only [↓reduceIte]
      have h1 := abs_le.mp (hD.1 hS).2; have h0 := abs_le.mp (hWMem0Ev a2 i hi hEv)
      rw [abs_le]; constructor <;> linarith
  have hWMem8All : ∀ idx, |numerical32 (getB32 s8.memHead.wMem idx)| ≤ 1 := fun idx => by
    by_cases hLt : idx < 32
    · by_cases hE : (idx % 16) % 2 = 0
      · let a : Fin 2 := ⟨idx / 16, by omega⟩
        rw [show idx = a.val * 16 + idx % 16 by dsimp only [a]; omega]
        have hH7 := (rs_hAbs_le_half (idx % 16) (by omega)).1
        have hIU := (rs_hAbs_le_half (idx % 16) (by omega)).2.2.2.2
        have hD := hSt8.wMemDiff (idx % 16) (by omega) hE
        have h0 := abs_le.mp (hWMem0Ev a (idx % 16) (by omega) hE)
        rcases fin2_eq_or_eq_other a2 a with hA | hA
        · rw [hA] at h0 ⊢; cases hS : same
          · have h1 := abs_le.mp (hD.2 hS).1; rw [abs_le]; constructor <;> linarith
          · have h1 := abs_le.mp (hD.1 hS).2; rw [abs_le]; constructor <;> linarith
        · rw [hA] at h0 ⊢; cases hS : same
          · have h1 := abs_le.mp (hD.2 hS).2; rw [abs_le]; constructor <;> linarith
          · rw [(hD.1 hS).1]; rw [abs_le]; constructor <;> linarith
      · rw [show idx = (idx / 16) * 16 + idx % 16 by omega,
            (hSt8.inv.wMem_odd_zero (idx / 16) (idx % 16) (by omega) (by omega)).2, abs_zero]
        norm_num
    · unfold getB32; have hSz : s8.memHead.wMem.size = 32 := hSt8.inv.wMem_size
      rw [dite_eq_right (by omega), zero32_val, abs_zero]; norm_num
  have hQ8T2Raw := rs_evalQ_err s8 p8 hSt8.inv
    (fun a => ⟨(hSt8.wBiasAll a).1, (hSt8.wBiasAll a).2.trans (by norm_num)⟩)
    (fun i hi hEv => ⟨(hFwd8Abs i hi hEv).1,
      (hFwd8Abs i hi hEv).2.trans ((rs_hAbs_le_half i hi).2.2.1.trans (by norm_num))⟩)
    rsH9Abs (fun i hi hEv => (hFwd8Abs i hi hEv).2) t2
    (wMax := if same then 101 / 1000 else 95 / 1000) (by cases same <;> norm_num)
    hWMem8All hWMem8T2 hEmpty
  rw [sum_rsH9Abs] at hQ8T2Raw
  set q8T2 := getB32 qVals8 t2.val
  have hQ8T2B : q8T2.Finite ∧
      |numerical32 q8T2 - numerical32 (getB32 s8.head.wBias t2.val)| ≤
        if same then 113 / 1000 else 107 / 1000 := by
    refine ⟨hQ8T2Raw.1, ?_⟩
    cases same <;> simp only [Bool.false_eq_true, ↓reduceIte] at hQ8T2Raw ⊢ <;>
      exact hQ8T2Raw.2.trans (by norm_num)
  have hLearn8 := hS8Step.2.2.2.2.2.2.2 pr8 hSt8.prev
  have hMem8L := hS8Mem.2.2 pr8 hSt8.prev
  have hBias8B := rs_bias_step_basic
    (getB32 s8.head.wBias t2.val) (getB32 s8.head.betaBias t2.val)
    (getB32 s8.head.hBias t2.val) (getB32 s8.head.vBias t2.val) .zero q8T2 pr8.base.qVal
    (hSt8.wBiasAll t2).1 ((hSt8.wBiasAll t2).2.trans (by norm_num))
    (Or.inl rfl) hQ8T2B.1 (by
      have h1 := abs_le.mp hQ8T2B.2; have h2 := abs_le.mp (hSt8.wBiasAll t2).2
      cases same <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 <;>
        (rw [abs_le]; constructor <;> linarith))
    hSt8.prQF (by
      have h2 := abs_le.mp (hSt8.wBiasAll t2).2
      dsimp only [t2] at h2
      cases hS : same
      · have h1 := hSt8.prQDiff.2 hS; simp only [hS, Bool.false_eq_true, ↓reduceIte] at h1 h2
        rw [abs_le]; constructor <;> linarith
      · have h1 := hSt8.prQDiff.1 hS; simp only [hS, ↓reduceIte] at h1 h2
        rw [abs_le]; constructor <;> linarith)
  have hRn8 : applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s8.cfg)
      s8.cfg.baseCfg s8.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p8.reward) =
      (Binary32.one, .zero) := by
    rw [hSt8.inv.cfg_eq, hSt8.sigmaR]; exact applyRewNorm_from_one rsW .zero (Or.inl rfl)
  have hG8 : s8.cfg.baseCfg.gamma = defaultGamma := by rw [hSt8.inv.cfg_eq]; rfl
  set td8 := (admit32 (Binary32.zero.add ((defaultGamma.mul q8T2).sub pr8.base.qVal))).project
    ⟨0x43800000⟩
  have hTd8Bnd :
      (same = true → -(22 / 100) ≤ numerical32 td8 ∧ numerical32 td8 ≤ 30 / 100) ∧
      (same = false → -(15 / 100) ≤ numerical32 td8 ∧ numerical32 td8 ≤ 30 / 100) := by
    have hE := abs_le.mp hBias8B.2.2.1; rw [zero32_val, zero_add] at hE
    have hQ8 := abs_le.mp hQ8T2B.2
    refine ⟨fun hS => ?_, fun hS => ?_⟩
    · simp only [hS, ↓reduceIte] at hQ8
      have hP := hSt8.prQDiff.1 hS; have hW := hSt8.wBiasT2B.1 hS
      simp only [hS, ↓reduceIte] at hP
      have hT2A : t2 = a2 := by dsimp only [t2]; rw [hS]; rfl
      rw [hT2A] at hQ8; dsimp only [a2] at hQ8; constructor <;> linarith
    · simp only [hS, Bool.false_eq_true, ↓reduceIte] at hQ8
      have hP := hSt8.prQDiff.2 hS; have hW := hSt8.wBiasT2B.2 hS
      simp only [hS, Bool.false_eq_true, ↓reduceIte] at hP
      have hT2O : t2 = otherFin2 a2 := by dsimp only [t2]; rw [hS]; rfl
      rw [hT2O] at hQ8; dsimp only [a2] at hQ8; constructor <;> linarith
  have hTd8Abs : |numerical32 td8| ≤ 30 / 100 := by
    cases hS : same
    · have h1 := hTd8Bnd.2 hS; rw [abs_le]; constructor <;> linarith
    · have h1 := hTd8Bnd.1 hS; rw [abs_le]; constructor <;> linarith
  have hWB9T2Eq : getB32 s9.head.wBias t2.val =
      (r2a2BiasScalarStep Binary32.one (getB32 s8.head.wBias t2.val)
        (getB32 s8.head.betaBias t2.val) (getB32 s8.head.hBias t2.val)
        (getB32 s8.head.vBias t2.val) .zero q8T2 pr8.base.qVal).2.1 := by
    have h1 := hLearn8.2.1; rw [hSt8.sigmaR, hSt8.prAct, hSel8] at h1; exact h1
  have hOth8 := hLearn8.2.2.2.2.2.1 (otherFin2 t2) (by rw [hSt8.prAct]; exact otherFin2_ne t2)
  obtain ⟨eff8, hEL8, hEU8, hWE8⟩ := hBias8B.2.2.2.2.2.2.2
  have hWE8A := abs_le.mp hWE8
  have hMH8Eq : s9.memHead = (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire rsW) s8.head s8.memHead pr8 td8).val.2 := by
    have h1 := hMem8L.1; rw [hRn8, hG8, hSel8, hSt8.inv.cfg_eq] at h1; exact h1
  have hUpdM8 := updateMemHead_zeroObs_detail_of rsW s8.head s8.memHead pr8 td8
    (bLim := -403 / 100) (by norm_num) hSt8.inv.betaMem_size hSt8.inv.wMem_size hBias8B.2.1
    (hTd8Abs.trans (by norm_num))
    (fun i hi => by
      rw [hSt8.prPrevH]
      by_cases hEv : i % 2 = 0
      · exact ⟨(hSt8.hCur i hi hEv).1, (hSt8.hCur i hi hEv).2.trans (rs_hAbs_le_half i hi).2.1⟩
      · exact ⟨(hSt8.inv.hCur_odd_zero i (by omega)).1,
          by rw [(hSt8.inv.hCur_odd_zero i (by omega)).2, abs_zero]; norm_num⟩)
    (fun i _ hOdd => by rw [hSt8.prPrevH]; exact hSt8.inv.hCur_odd_zero i hOdd)
    (fun i hi => by rw [hSt8.prAct]; exact hSt8.betaMemT2 i hi)
    (fun i hi => ⟨hSt8.inv.wMem_finite _, hWMem8All _⟩)
  refine ⟨hAct8, {
    inv := hS8Step.2.1
    stepCnt := by rw [hS8Step.2.2.2.1, hSt8.stepCnt]
    rng := by rw [hS8Step.2.2.1, hSt8.rng, ← Rng.advance_add]
    wBiasAll := fun a => by
      rcases fin2_eq_or_eq_other t2 a with rfl | rfl
      · rw [hWB9T2Eq]; refine ⟨hBias8B.2.2.2.1, ?_⟩
        have hW := abs_le.mp (hSt8.wBiasAll t2).2; have hT := abs_le.mp hTd8Abs
        rw [abs_le]; constructor <;> nlinarith only [hWE8A.1, hWE8A.2, hW.1, hW.2, hT.1, hT.2,
          hEL8, hEU8]
      · rw [hOth8.1]; exact ⟨(hSt8.wBiasAll (otherFin2 t2)).1,
          (hSt8.wBiasAll (otherFin2 t2)).2.trans (by norm_num)⟩
    wBiasGap := ⟨fun hS => by
      have hT2A : t2 = a2 := by dsimp only [t2]; rw [hS]; rfl
      have hG := hSt8.wBiasGap.1 hS; have hT := hTd8Bnd.1 hS
      rw [hT2A] at hWB9T2Eq hOth8 hWE8A
      rw [hWB9T2Eq, hOth8.1]; dsimp only [a2] at hWE8A ⊢
      nlinarith only [hWE8A.1, hT.1, hEL8, hEU8, hG],
      fun hS => by
        have hT2O : t2 = otherFin2 a2 := by dsimp only [t2]; rw [hS]; rfl
        have hG := hSt8.wBiasGap.2 hS; have hT := hTd8Bnd.2 hS
        rw [hT2O, otherFin2_other] at hOth8; rw [hT2O] at hWB9T2Eq hWE8A
        rw [hWB9T2Eq, hOth8.1]; dsimp only [a2] at hWE8A ⊢
        nlinarith only [hWE8A.1, hT.1, hEL8, hEU8, hG]⟩
    wMemDriftSum := fun i hi hEv => by
      rw [hMH8Eq]
      have h1 := (hUpdM8.2 i hi).2.2.2.2; rw [hSt8.prAct, hSt8.prPrevH] at h1
      have hA1 := abs_le.mp h1; have hHC := (hSt8.hCur i hi hEv).2
      have hD8 := hSt8.wMemDiff i hi hEv
      cases hS : same
      · have hEqA := (hUpdM8.1 a2
          (by rw [hSt8.prAct, hS]; exact (otherFin2_ne a2).symm) i hi).1
        change getB32 _ (a2.val * 16 + i) = _ at hEqA
        rw [hEqA]; rw [hS] at hA1; simp only [Bool.false_eq_true, ↓reduceIte] at hA1
        have hDA := (hD8.2 hS).1; have hDO := abs_le.mp (hD8.2 hS).2
        set mh8 := (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
          (Acorn.Cslu.Config.forWire rsW) s8.head s8.memHead pr8 td8).val.2
        have hDO' : |numerical32 (getB32 mh8.wMem ((otherFin2 a2).val * 16 + i)) -
            numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + i))| ≤
            (24 / 1000) * rsH7Abs i + (6 / 1000) * rsH8Abs i + 2 / 100000 := by
          rw [abs_le]
          constructor <;> nlinarith only [hA1.1, hA1.2, hDO.1, hDO.2, hHC, hTd8Abs,
            abs_nonneg (numerical32 td8), abs_nonneg (numerical32 (getB32 s8.mem.dyn.hCur i))]
        linarith only [hDA, hDO']
      · have hEqO := (hUpdM8.1 (otherFin2 a2)
          (by rw [hSt8.prAct, hS]; exact otherFin2_ne a2) i hi).1
        change getB32 _ ((otherFin2 a2).val * 16 + i) = _ at hEqO
        rw [hEqO, (hD8.1 hS).1, sub_self, abs_zero, add_zero]
        rw [hS] at hA1; simp only [↓reduceIte] at hA1
        have hDA := abs_le.mp (hD8.1 hS).2
        rw [abs_le]
        constructor <;> nlinarith only [hA1.1, hA1.2, hDA.1, hDA.2, hHC, hTd8Abs,
          abs_nonneg (numerical32 td8), abs_nonneg (numerical32 (getB32 s8.mem.dyn.hCur i))]
    bg := fun i hi => by
      have hP9 := hMem8L.2.1; rw [hSt8.inv.cfg_eq] at hP9; rw [hP9]
      exact cslu_recLearn_bg_step_abs rsW s8.mem _ _ hSt8.inv.bg_size (b := 3012 / 10000)
        (by norm_num) (by norm_num) hSt8.bg i hi
    bv := fun i hi => by
      have h1 := hLearn8.2.2.2.2.2.2.2.1 i hi; have h0 := hSt8.bv i hi
      have hA1 := abs_le.mp h1.2; have hA0 := abs_le.mp h0.2
      exact ⟨h1.1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    hCur := fun i hi hEv => by rw [hS8Step.2.2.2.2.1]; exact hFwd8Abs i hi hEv
    bigW0 := fun i hi hEv hWBig => by
      obtain ⟨hB8T, hB8F⟩ := hSt8.bigW0 i hi hEv hWBig
      have hBvD := abs_le.mp (hLearn8.2.2.2.2.2.2.2.1 i hi).2
      have hSC := s0Sign_cases a0 hit1 wMem0 i
      refine ⟨fun hS => ⟨?_, ?_⟩, fun hS => ⟨?_, ?_⟩⟩
      · rw [hS8Step.2.2.2.2.1]
        have hNegSC : -(s0Sign a0 hit1 wMem0 i) = 1 ∨ -(s0Sign a0 hit1 wMem0 i) = -1 := by
          rcases hSC with h | h <;> [exact Or.inr (by rw [h]); exact Or.inl (by rw [h]; norm_num)]
        exact (rs_fwd_signed_step s8 obs8 hSt8.inv hObs8 hNegSC (by norm_num) (by norm_num)
          rs_exp_3012 (by norm_num) (rs_signed_table_step_check i hi).2.2.2.2.2.1.1 i hi hEv
          (hSt8.bg i hi) (hSt8.bv i hi).1 (hB8T hS).2
          ⟨(hSt8.hCur i hi hEv).1, (hSt8.hCur i hi hEv).2.trans
            ((rs_hAbs_le_half i hi).2.1.trans (by norm_num))⟩
          (hB8T hS).1 (rs_signed_table_step_check i hi).2.2.2.2.2.1.2).2
      · rcases hSC with h | h <;> (have hP := (hB8T hS).2; rw [h] at hP ⊢; linarith)
      · rw [hS8Step.2.2.2.2.1]
        exact (rs_fwd_signed_step s8 obs8 hSt8.inv hObs8 hSC (by norm_num) (by norm_num)
          rs_exp_3012 (by norm_num) (rs_signed_table_step_check i hi).2.1.1 i hi hEv
          (hSt8.bg i hi) (hSt8.bv i hi).1 (hB8F hS).2
          ⟨(hSt8.hCur i hi hEv).1, (hSt8.hCur i hi hEv).2.trans
            ((rs_hAbs_le_half i hi).2.1.trans (by norm_num))⟩
          (hB8F hS).1 (rs_signed_table_step_check i hi).2.1.2).2
      · rcases hSC with h | h <;> (have hP := (hB8F hS).2; rw [h] at hP ⊢; linarith) }⟩

end AcornVerif.V2.CsluStreamRegimeShift
