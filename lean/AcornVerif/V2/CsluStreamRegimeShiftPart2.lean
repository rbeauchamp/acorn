module

public import AcornVerif.V2.CsluZeroObsPart3
public import AcornVerif.V2.CsluStreamRegimeShiftPart2a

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

theorem rs_stream_step7 {a0 : Fin 2} {hit1 same : Bool}
    {s7 : Acorn.Cslu.CsluState rsW}
    {pr7 : Acorn.Cslu.CsluPrevRecord rsW.iface.maxActions.word.toNat}
    (hSt7 : RsStreamSt7 a0 hit1 same s7 pr7) :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let t2 : Fin 2 := if same then a2 else otherFin2 a2
    let p7 := rsPercept (singletonMask2 t2) Binary32.one
    let out := Acorn.Cslu.csluWireFactory.step rsW s7 p7
    out.1 = t2 ∧ ∃ pr8, RsStreamSt8 a0 hit1 same out.2 pr8 := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init rsW 0
  let wMem0 := s0.memHead.wMem
  have hInitW := csluInit_wMem_act2 rsW rfl 0
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  let t2 : Fin 2 := if same then a2 else otherFin2 a2
  let p7 : PolyPercept rsW.iface := rsPercept (singletonMask2 t2) Binary32.one
  obtain ⟨a7, s8, hOut7⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s7 p7 = (a, r) := ⟨_, _, rfl⟩
  rw [hOut7]; dsimp only
  have hEmpty := binaryProbePercept_empty_obs p7
  have hS7Step := csluStep_zeroObs_inv rsW s7 p7 hSt7.inv (by rw [hSt7.stepCnt]; decide)
    hEmpty.1 hEmpty.2 (fun a => ⟨(hSt7.wBiasAll a).1, (hSt7.wBiasAll a).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hSt7.bv i hi).1, (hSt7.bv i hi).2.trans (by norm_num)⟩)
  have hS7Mem := csluStep_zeroObs_mem_eq rsW s7 p7 hSt7.inv (by rw [hSt7.stepCnt]; decide)
    hEmpty.1 hEmpty.2
  rw [← Acorn.Cslu.csluWireFactory_step_eq, hOut7] at hS7Step hS7Mem
  dsimp only at hS7Step hS7Mem
  set obs7 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s7.cfg)
    s7.cfg.baseCfg p7.obs).val
  have hObs7 : ∀ j, getB32 obs7 j = .zero :=
    encodeObs_allZero s7.cfg.baseCfg p7.obs hEmpty.1 hEmpty.2
  set fwd7 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s7.cfg s7.mem obs7).val
  set fwdB7 := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s7 obs7 fwd7.2.2).val
  set qVals7 := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s7
    obs7 fwdB7.1 fwd7.2.2).val
  have hSel7 : (selectActionRawCosted (w := rsW) defaultR2A2CapOps s7.cfg.baseCfg qVals7
      p7.available s7.actRng).val.1 = t2 :=
    selectActionRaw_singleton rsW s7.cfg.baseCfg qVals7 (singletonMask2 t2) t2
      (fun x => rs_singleton_allowed t2 x) s7.actRng
  have hAct7 : a7 = t2 := hS7Step.1.trans hSel7
  have hFwd7Abs : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 fwd7.2.2 i).Finite ∧ |numerical32 (getB32 fwd7.2.2 i)| ≤ rsH8Abs i := fun i hi hEv =>
    rs_fwd_abs_step s7 obs7 hSt7.inv hObs7 (by norm_num) (by norm_num) rs_exp_2510 (by norm_num)
      (rs_table_step_check i hi).2.1.1 i hi hEv (hSt7.bg i hi) (hSt7.bv i hi)
      ⟨(hSt7.hCur i hi hEv).1, (hSt7.hCur i hi hEv).2,
        (hSt7.hCur i hi hEv).2.trans ((rs_hAbs_le_half i hi).1.trans (by norm_num))⟩
      (rs_table_step_check i hi).2.1.2
  have hWMem0Ev : ∀ a : Fin 2, ∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 wMem0 (a.val * 16 + i))| ≤ 885 / 10000 := fun a i hi hEv => by
    have hW := hInitW i hi hEv
    rcases cslu_fin2_cases a with rfl | rfl
    · simpa using hW.2.2.1
    · simpa using hW.2.2.2.1
  have hWMem7Ev : ∀ a : Fin 2, ∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 s7.memHead.wMem (a.val * 16 + i))| ≤
        if a = a2 then 953 / 10000 else 885 / 10000 := fun a i hi hEv => by
    by_cases hA : a = a2
    · rw [ite_eq_left hA, hA]
      have hD := abs_le.mp (hSt7.wMemA2 i hi hEv)
      have hIU := (rs_hAbs_le_half i hi).2.2.2.2
      have h0 := abs_le.mp (hWMem0Ev a2 i hi hEv)
      rw [abs_le]; constructor <;> linarith
    · rw [ite_eq_right hA]
      have hO : a = otherFin2 a2 := (fin2_eq_or_eq_other a2 a).resolve_left hA
      rw [hO, hSt7.wMemOth i hi]; exact hWMem0Ev (otherFin2 a2) i hi hEv
  have hWMem7All : ∀ idx, |numerical32 (getB32 s7.memHead.wMem idx)| ≤ 1 / 10 := fun idx => by
    by_cases hLt : idx < 32
    · by_cases hE : (idx % 16) % 2 = 0
      · let a : Fin 2 := ⟨idx / 16, by omega⟩
        rw [show idx = a.val * 16 + idx % 16 by dsimp only [a]; omega]
        have h1 := hWMem7Ev a (idx % 16) (by omega) hE
        by_cases hA : a = a2
        · rw [ite_eq_left hA] at h1; linarith
        · rw [ite_eq_right hA] at h1; linarith
      · rw [show idx = (idx / 16) * 16 + idx % 16 by omega,
            (hSt7.inv.wMem_odd_zero (idx / 16) (idx % 16) (by omega) (by omega)).2, abs_zero]
        norm_num
    · unfold getB32; have hSz : s7.memHead.wMem.size = 32 := hSt7.inv.wMem_size
      rw [dite_eq_right (by omega), zero32_val, abs_zero]; norm_num
  have hQ7T2Raw := rs_evalQ_err s7 p7 hSt7.inv
    (fun a => ⟨(hSt7.wBiasAll a).1, (hSt7.wBiasAll a).2.trans (by norm_num)⟩)
    (fun i hi hEv => ⟨(hFwd7Abs i hi hEv).1,
      (hFwd7Abs i hi hEv).2.trans ((rs_hAbs_le_half i hi).2.1.trans (by norm_num))⟩)
    rsH8Abs (fun i hi hEv => (hFwd7Abs i hi hEv).2) t2
    (wMax := if same then 953 / 10000 else 885 / 10000) (by cases same <;> norm_num)
    (fun idx => (hWMem7All idx).trans (by norm_num))
    (fun i hi hEv => by
      dsimp only [t2]; cases same
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 := hWMem7Ev (otherFin2 a2) i hi hEv; rwa [ite_eq_right (otherFin2_ne a2)] at h1
      · simp only [↓reduceIte]
        have h1 := hWMem7Ev a2 i hi hEv; rwa [ite_eq_left rfl] at h1) hEmpty
  rw [sum_rsH8Abs] at hQ7T2Raw
  set q7T2 := getB32 qVals7 t2.val
  have hQ7T2B : q7T2.Finite ∧
      |numerical32 q7T2 - numerical32 (getB32 s7.head.wBias t2.val)| ≤
        if same then 87 / 1000 else 81 / 1000 := by
    refine ⟨hQ7T2Raw.1, ?_⟩
    cases same <;> simp only [Bool.false_eq_true, ↓reduceIte] at hQ7T2Raw ⊢ <;>
      exact hQ7T2Raw.2.trans (by norm_num)
  obtain ⟨pr8, hPr8, hPr8A, hPr8Q, hPr8H⟩ := hS7Step.2.2.2.2.2.1
  have hLearn7 := hS7Step.2.2.2.2.2.2.2 pr7 hSt7.prev
  have hMem7L := hS7Mem.2.2 pr7 hSt7.prev
  have hQ7Abs : |numerical32 q7T2| ≤ 10 := by
    have h1 := abs_le.mp hQ7T2B.2; have h2 := abs_le.mp (hSt7.wBiasAll t2).2
    cases same <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 <;>
      (rw [abs_le]; constructor <;> linarith)
  have hPr7Abs : |numerical32 pr7.base.qVal| ≤ 10 := by
    have h1 := abs_le.mp hSt7.prQErr; have h2 := abs_le.mp (hSt7.wBiasAll t2).2
    dsimp only [t2] at h2
    cases same <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 <;>
      (rw [abs_le]; constructor <;> linarith)
  have hBias7B :
      let upd := r2a2BiasScalarStep Binary32.one (getB32 s7.head.wBias t2.val)
        (getB32 s7.head.betaBias t2.val) (getB32 s7.head.hBias t2.val)
        (getB32 s7.head.vBias t2.val) Binary32.one q7T2 pr7.base.qVal
      let td := (admit32 (Binary32.one.add ((defaultGamma.mul q7T2).sub pr7.base.qVal))).project
        ⟨0x43800000⟩
      upd.1 = Binary32.one ∧ td.Finite ∧
      |numerical32 td - (numerical32 Binary32.one + (15938355 / 16777216) * numerical32 q7T2 -
        numerical32 pr7.base.qVal)| ≤ 1 / 100000 ∧
      upd.2.1.Finite ∧ upd.2.2.1.Finite ∧
      -16 ≤ numerical32 upd.2.2.1 ∧
      numerical32 upd.2.2.1 ≤ numerical32 r2a2BetaBiasMaxConst ∧
      ∃ eff7 : ℚ, (if same then (0 : ℚ) else 569 / 10000) ≤ eff7 ∧ eff7 ≤ 801 / 10000 ∧
        |numerical32 upd.2.1 - (numerical32 (getB32 s7.head.wBias t2.val) +
          eff7 * numerical32 td)| ≤ 1 / 100000 := by
    cases hS : same
    · have hB := r2a2BiasScalarStep_from_one_bounds rsW
        (getB32 s7.head.wBias t2.val) (getB32 s7.head.betaBias t2.val)
        (getB32 s7.head.hBias t2.val) (getB32 s7.head.vBias t2.val) Binary32.one q7T2 pr7.base.qVal
        (hSt7.wBiasAll t2).1 ((hSt7.wBiasAll t2).2.trans (by norm_num))
        hSt7.bBiasT2.1 hSt7.bBiasT2.2.1 hSt7.bBiasT2.2.2.2
        (Or.inr (Or.inl rfl)) hQ7T2B.1 hQ7Abs hSt7.prQF hPr7Abs
        (dLo := 0) (dHi := 0) (by norm_num) (by norm_num)
        (by rw [add_zero]; linarith [hSt7.bBiasT2.2.2.1 hS])
        (by rw [add_zero]; linarith [hSt7.bBiasT2.2.2.1 hS])
      obtain ⟨eff7, hEL, _, hEU, hWE⟩ := hB.2.2.2.2.2.2.2.2.2.2
      refine ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.2.1,
        hB.2.2.2.2.2.2.2.1, eff7, ?_, hEU.trans (min_le_left _ _), hWE⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      have : (569 / 10000 : ℚ) ≤ min ((1 / 16 : ℚ) * (1 + (0 - 91 / 1000) / 4) ^ 4 - 1 / 100000)
          (799 / 10000) := by norm_num
      linarith
    · exact rs_bias_step_basic (getB32 s7.head.wBias t2.val) (getB32 s7.head.betaBias t2.val)
        (getB32 s7.head.hBias t2.val) (getB32 s7.head.vBias t2.val) Binary32.one q7T2 pr7.base.qVal
        (hSt7.wBiasAll t2).1 ((hSt7.wBiasAll t2).2.trans (by norm_num))
        (Or.inr (Or.inl rfl)) hQ7T2B.1 hQ7Abs hSt7.prQF hPr7Abs
  have hRn7 : applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s7.cfg)
      s7.cfg.baseCfg s7.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p7.reward) =
      (Binary32.one, Binary32.one) := by
    rw [hSt7.inv.cfg_eq, hSt7.sigmaR]
    exact applyRewNorm_from_one rsW Binary32.one (Or.inr (Or.inl rfl))
  have hG7 : s7.cfg.baseCfg.gamma = defaultGamma := by rw [hSt7.inv.cfg_eq]; rfl
  set td7 := (admit32 (Binary32.one.add ((defaultGamma.mul q7T2).sub pr7.base.qVal))).project
    ⟨0x43800000⟩
  have hTd7Bnd : (if same then 80 / 100 else 85 / 100) ≤ numerical32 td7 ∧
      numerical32 td7 ≤ 12 / 10 := by
    have hE := abs_le.mp hBias7B.2.2.1; rw [one32_val] at hE
    have hQ7 := abs_le.mp hQ7T2B.2; have hP7 := abs_le.mp hSt7.prQErr
    cases hS : same
    · simp only [hS, Bool.false_eq_true, ↓reduceIte] at hQ7 hP7 ⊢
      have hT2O : t2 = otherFin2 a2 := by dsimp only [t2]; rw [hS]; rfl
      have hWT := abs_le.mp (hSt7.wBiasT2B.2 hS)
      rw [hT2O] at hQ7; dsimp only [a2] at hQ7; constructor <;> linarith
    · simp only [hS, ↓reduceIte] at hQ7 hP7 ⊢
      have hT2A : t2 = a2 := by dsimp only [t2]; rw [hS]; rfl
      have hWT := hSt7.wBiasT2B.1 hS
      rw [hT2A] at hQ7; dsimp only [a2] at hQ7; constructor <;> linarith
  have hTd7Pos : 0 ≤ numerical32 td7 := by
    cases same <;> simp only [Bool.false_eq_true, ↓reduceIte] at hTd7Bnd <;> linarith
  have hTd7Abs : |numerical32 td7| ≤ 12 / 10 := by
    rw [abs_le]; constructor <;> linarith [hTd7Pos, hTd7Bnd.2]
  have hWB8T2Eq : getB32 s8.head.wBias t2.val =
      (r2a2BiasScalarStep Binary32.one (getB32 s7.head.wBias t2.val)
        (getB32 s7.head.betaBias t2.val) (getB32 s7.head.hBias t2.val)
        (getB32 s7.head.vBias t2.val) Binary32.one q7T2 pr7.base.qVal).2.1 := by
    have h1 := hLearn7.2.1
    rw [hSt7.sigmaR, hSt7.prAct, hSel7] at h1; exact h1
  have hBB8T2Eq : getB32 s8.head.betaBias t2.val =
      (r2a2BiasScalarStep Binary32.one (getB32 s7.head.wBias t2.val)
        (getB32 s7.head.betaBias t2.val) (getB32 s7.head.hBias t2.val)
        (getB32 s7.head.vBias t2.val) Binary32.one q7T2 pr7.base.qVal).2.2.1 := by
    have h1 := hLearn7.2.2.1
    rw [hSt7.sigmaR, hSt7.prAct, hSel7] at h1; exact h1
  have hOth7 := hLearn7.2.2.2.2.2.1 (otherFin2 t2) (by rw [hSt7.prAct]; exact otherFin2_ne t2)
  obtain ⟨eff7, hEL7, hEU7, hWE7⟩ := hBias7B.2.2.2.2.2.2.2
  have hWE7A := abs_le.mp hWE7
  have hDeltaW7 : (if same then -(1 / 100000 : ℚ) else 48 / 1000) ≤
        numerical32 (getB32 s8.head.wBias t2.val) - numerical32 (getB32 s7.head.wBias t2.val) ∧
      numerical32 (getB32 s8.head.wBias t2.val) - numerical32 (getB32 s7.head.wBias t2.val) ≤
        97 / 1000 := by
    rw [hWB8T2Eq]
    cases hS : same <;> simp only [hS, Bool.false_eq_true, ↓reduceIte] at hEL7 hTd7Bnd ⊢ <;>
      (constructor <;> nlinarith only [hWE7A.1, hWE7A.2, hEL7, hEU7, hTd7Bnd.1, hTd7Bnd.2])
  have hMH7Eq : s8.memHead = (Acorn.Cslu.updateReadoutCsluCosted Acorn.Cslu.defaultCsluOps
      (Acorn.Cslu.Config.forWire rsW) s7.head s7.memHead pr7 td7).val.2 := by
    have h1 := hMem7L.1
    rw [hRn7, hG7, hSel7, hSt7.inv.cfg_eq] at h1; exact h1
  have hUpdM7 := updateMemHead_zeroObs_detail_of rsW s7.head s7.memHead pr7 td7
    (bLim := -414 / 100) (by norm_num) hSt7.inv.betaMem_size hSt7.inv.wMem_size hBias7B.2.1
    (hTd7Abs.trans (by norm_num))
    (fun i hi => by
      rw [hSt7.prPrevH]
      by_cases hEv : i % 2 = 0
      · exact ⟨(hSt7.hCur i hi hEv).1, (hSt7.hCur i hi hEv).2.trans (rs_hAbs_le_half i hi).1⟩
      · exact ⟨(hSt7.inv.hCur_odd_zero i (by omega)).1,
          by rw [(hSt7.inv.hCur_odd_zero i (by omega)).2, abs_zero]; norm_num⟩)
    (fun i _ hOdd => by rw [hSt7.prPrevH]; exact hSt7.inv.hCur_odd_zero i hOdd)
    (fun i hi => by
      have h1 := hSt7.betaMem pr7.base.action i hi
      refine ⟨h1.1, h1.2.1, h1.2.2.trans ?_⟩
      have hLe : ∀ (p : Prop) (d : Decidable p),
          (@ite _ p d (-414 / 100 : ℚ) (-425 / 100)) ≤ -414 / 100 :=
        fun p d => by cases d with | isTrue h => simp [h] | isFalse h => simp [h]; norm_num
      exact hLe _ _)
    (fun i hi => ⟨hSt7.inv.wMem_finite _, (hWMem7All _).trans (by norm_num)⟩)
  refine ⟨hAct7, pr8, {
    inv := hS7Step.2.1
    stepCnt := by rw [hS7Step.2.2.2.1, hSt7.stepCnt]
    rng := by rw [hS7Step.2.2.1, hSt7.rng, ← Rng.advance_add]
    sigmaR := by
      have h1 := hLearn7.1; rw [hSt7.sigmaR, hSt7.prAct, hSel7] at h1; exact h1.trans hBias7B.1
    prev := hPr8
    prAct := hPr8A.trans hSel7
    prPrevH := hPr8H.trans hS7Step.2.2.2.2.1.symm
    prQF := by rw [hPr8Q, hSel7]; exact hQ7T2B.1
    prQDiff := by
      rw [hPr8Q, hSel7]
      have hQ := abs_le.mp hQ7T2B.2
      refine ⟨fun hS => ?_, fun hS => ?_⟩
      · simp only [hS, ↓reduceIte] at hQ hDeltaW7; constructor <;> linarith only [hQ.1, hQ.2,
          hDeltaW7.1, hDeltaW7.2]
      · simp only [hS, Bool.false_eq_true, ↓reduceIte] at hQ hDeltaW7
        constructor <;> linarith only [hQ.1, hQ.2, hDeltaW7.1, hDeltaW7.2]
    wBiasAll := fun a => by
      rcases fin2_eq_or_eq_other t2 a with rfl | rfl
      · refine ⟨by rw [hWB8T2Eq]; exact hBias7B.2.2.2.1, ?_⟩
        cases hS : same
        · have hWT := abs_le.mp (hSt7.wBiasT2B.2 hS)
          have hT2O : t2 = otherFin2 a2 := by dsimp only [t2]; rw [hS]; rfl
          simp only [hS, Bool.false_eq_true, ↓reduceIte] at hDeltaW7
          rw [hT2O] at hDeltaW7 ⊢; dsimp only [a2] at hDeltaW7 ⊢
          rw [abs_le]; constructor <;> linarith only [hWT.1, hWT.2, hDeltaW7.1, hDeltaW7.2]
        · have hWT := hSt7.wBiasT2B.1 hS
          have hT2A : t2 = a2 := by dsimp only [t2]; rw [hS]; rfl
          simp only [hS, ↓reduceIte] at hDeltaW7
          rw [hT2A] at hDeltaW7 ⊢; dsimp only [a2] at hDeltaW7 ⊢
          rw [abs_le]; constructor <;> linarith only [hWT.1, hWT.2, hDeltaW7.1, hDeltaW7.2]
      · rw [hOth7.1]; exact hSt7.wBiasAll (otherFin2 t2)
    wBiasT2B := ⟨fun hS => by
      have hT2A : t2 = a2 := by dsimp only [t2]; rw [hS]; rfl
      have hW7 := hSt7.wBiasT2B.1 hS
      simp only [hS, ↓reduceIte] at hDeltaW7; rw [hT2A] at hDeltaW7; dsimp only [a2] at hDeltaW7
      constructor <;> linarith only [hW7.1, hW7.2, hDeltaW7.1, hDeltaW7.2],
      fun hS => by
        have hT2O : t2 = otherFin2 a2 := by dsimp only [t2]; rw [hS]; rfl
        have hW7 := abs_le.mp (hSt7.wBiasT2B.2 hS)
        simp only [hS, Bool.false_eq_true, ↓reduceIte] at hDeltaW7
        rw [hT2O] at hDeltaW7; dsimp only [a2] at hDeltaW7
        constructor <;> linarith only [hW7.1, hW7.2, hDeltaW7.1, hDeltaW7.2]⟩
    wBiasGap := ⟨fun hS => by
      have hT2A : t2 = a2 := by dsimp only [t2]; rw [hS]; rfl
      have hG := hSt7.wBiasGap.1 hS
      simp only [hS, ↓reduceIte] at hDeltaW7; rw [hT2A] at hDeltaW7 hOth7
      rw [hOth7.1]; dsimp only [a2] at hDeltaW7 ⊢; linarith only [hG, hDeltaW7.1],
      fun hS => by
        have hT2O : t2 = otherFin2 a2 := by dsimp only [t2]; rw [hS]; rfl
        have hG := hSt7.wBiasGap.2 hS
        simp only [hS, Bool.false_eq_true, ↓reduceIte] at hDeltaW7
        rw [hT2O, otherFin2_other] at hOth7; rw [hT2O] at hDeltaW7
        rw [hOth7.1]; dsimp only [a2] at hDeltaW7 ⊢; linarith only [hG, hDeltaW7.1]⟩
    bBiasT2 := by
      dsimp only; rw [hBB8T2Eq]
      exact ⟨hBias7B.2.2.2.2.1, hBias7B.2.2.2.2.2.1, hBias7B.2.2.2.2.2.2.1⟩
    wMemDiff := fun i hi hEv => by
      rw [hMH7Eq]
      have h1 := (hUpdM7.2 i hi).2.2.2.2
      rw [hSt7.prAct, hSt7.prPrevH] at h1
      have hA1 := abs_le.mp h1; have hHC := (hSt7.hCur i hi hEv).2
      refine ⟨fun hS => ?_, fun hS => ?_⟩
      · have hEqO := (hUpdM7.1 (otherFin2 a2)
          (by rw [hSt7.prAct, hS]; exact otherFin2_ne a2) i hi).1
        change getB32 _ ((otherFin2 a2).val * 16 + i) = _ at hEqO
        refine ⟨by rw [hEqO]; exact hSt7.wMemOth i hi, ?_⟩
        rw [hS] at hA1; simp only [↓reduceIte] at hA1
        have hD7 := abs_le.mp (hSt7.wMemA2 i hi hEv)
        rw [abs_le]
        constructor <;> nlinarith only [hA1.1, hA1.2, hD7.1, hD7.2, hHC, hTd7Abs,
          abs_nonneg (numerical32 td7), abs_nonneg (numerical32 (getB32 s7.mem.dyn.hCur i))]
      · have hEqA := (hUpdM7.1 a2
          (by rw [hSt7.prAct, hS]; exact (otherFin2_ne a2).symm) i hi).1
        change getB32 _ (a2.val * 16 + i) = _ at hEqA
        refine ⟨by rw [hEqA]; exact hSt7.wMemA2 i hi hEv, ?_⟩
        rw [hS] at hA1; simp only [Bool.false_eq_true, ↓reduceIte] at hA1
        rw [hSt7.wMemOth i hi] at hA1
        rw [abs_le]
        constructor <;> nlinarith only [hA1.1, hA1.2, hHC, hTd7Abs,
          abs_nonneg (numerical32 td7), abs_nonneg (numerical32 (getB32 s7.mem.dyn.hCur i))]
    betaMemT2 := fun i hi => by
      rw [hMH7Eq]
      have h1 := hUpdM7.2 i hi; rw [hSt7.prAct] at h1
      have hOld := hSt7.betaMem t2 i hi
      refine ⟨h1.1, h1.2.1, h1.2.2.1.trans ?_⟩
      have hLe : numerical32 (getB32 s7.memHead.betaMem (t2.val * 16 + i)) ≤ -414 / 100 :=
        hOld.2.2.trans (by
          change (if t2 = a2 then (-414 / 100 : ℚ) else -425 / 100) ≤ -414 / 100
          split_ifs <;> norm_num)
      linarith only [hLe]
    bg := fun i hi => by
      have hP8 := hMem7L.2.1; rw [hSt7.inv.cfg_eq] at hP8; rw [hP8]
      exact cslu_recLearn_bg_step_abs rsW s7.mem _ _ hSt7.inv.bg_size (b := 2510 / 10000)
        (by norm_num) (by norm_num) hSt7.bg i hi
    bv := fun i hi => by
      have h1 := hLearn7.2.2.2.2.2.2.2.1 i hi; have h0 := hSt7.bv i hi
      have hA1 := abs_le.mp h1.2; have hA0 := abs_le.mp h0.2
      exact ⟨h1.1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    hCur := fun i hi hEv => by rw [hS7Step.2.2.2.2.1]; exact hFwd7Abs i hi hEv
    bigW0 := rs_stream_step7_bigW0 hSt7 obs7 td7 hObs7 hWMem7All hBias7B.2.1 hTd7Pos hTd7Abs
      hS7Step.2.2.2.2.1 hLearn7.2.2.2.2.2.2.2.1 (by
        have h1 := hMem7L.2.1; rw [hRn7, hG7, hSel7, hSt7.inv.cfg_eq] at h1; exact h1) }⟩

end AcornVerif.V2.CsluStreamRegimeShift
