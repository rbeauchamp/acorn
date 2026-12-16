module

public import AcornVerif.V2.CsluRegimeShiftDefs
public import AcornVerif.V2.CsluStreamRegimeShiftPart1a
public import AcornVerif.V2.CsluStreamRegimeShiftPart1b
public import AcornVerif.V2.CsluZeroObsPart1a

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

theorem rs_fwd_signed_step (s : Acorn.Cslu.CsluState rsW) (obs : Array Binary32)
    (hInv : CsluZeroObsInv rsW s) (hObs : ∀ j, getB32 obs j = .zero)
    {dBg gScale s0 sBvHi hPrevB hNextB : ℚ} (hs0 : s0 = 1 ∨ s0 = -1)
    (hgScale1 : 1 ≤ gScale) (hgScaleHi : gScale ≤ 2)
    (hExp : Real.exp (dBg : ℝ) ≤ (gScale : ℝ))
    (hsBv0 : 0 ≤ sBvHi) (hLeV : hPrevB ≤ sBvHi + 1 / 1000000)
    (i : Nat) (hi : i < 16) (hEv : i % 2 = 0)
    (hBg : (getB32 s.mem.params.bg i).Finite ∧
      |numerical32 (getB32 s.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤ dBg)
    (hBvF : (getB32 s.mem.params.bv i).Finite)
    (hSBv : s0 * numerical32 (getB32 s.mem.params.bv i) ≤ sBvHi)
    (hH : (getB32 s.mem.dyn.hCur i).Finite ∧ |numerical32 (getB32 s.mem.dyn.hCur i)| ≤ 1)
    (hSH : s0 * numerical32 (getB32 s.mem.dyn.hCur i) ≤ hPrevB)
    (hStepEq : hPrevB + min 1 (gScale * initGateUpper i + 1 / 100000) *
        (sBvHi + 1 / 1000000 - hPrevB) + 1 / 1000000 ≤ hNextB) :
    let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obs).val
    (getB32 fwdRec.2.2 i).Finite ∧ s0 * numerical32 (getB32 fwdRec.2.2 i) ≤ hNextB := by
  dsimp only
  have hRec := recForward_zeroObs s.cfg s.mem obs (by rw [hInv.cfg_eq]; rfl) hObs
    hInv.bv_odd_zero hInv.hCur_odd_zero
  have hR := hRec.1 i hi
  rw [admit32_of_finite _ hBg.1, admit32_of_finite _ hBvF] at hR
  have hG := sigmoid_shift_bounds i hi (getB32 s.mem.params.bg i) hBg.1 hgScale1
    (hgScaleHi.trans (by norm_num)) hExp hBg.2
  rw [admit32_of_finite _ hBg.1] at hG
  have hGP := unitAct32_props (getB32 s.mem.params.bg i)
  have hG0 := g0Val_bounds i hi hEv
  have hV := unitAct32_props (getB32 s.mem.params.bv i)
  have hSV := unitAct32_value_sign_upper s0 hs0 (getB32 s.mem.params.bv i) hBvF hsBv0 hSBv
  have hVAbs : |numerical32 (Acorn.Cslu.unitAct32 .value (getB32 s.mem.params.bv i))| ≤ 1 := by
    rw [abs_le]; exact ⟨hV.2.2.2.2.1, hV.2.2.2.2.2.1⟩
  have hStF := (csluStep32_props (getB32 s.mem.dyn.hCur i)
    (Acorn.Cslu.unitAct32 .gate (getB32 s.mem.params.bg i))
    (Acorn.Cslu.unitAct32 .value (getB32 s.mem.params.bv i))).1
  have hSU := csluStep32_signed_upper s0 hs0 (getB32 s.mem.dyn.hCur i)
    (Acorn.Cslu.unitAct32 .gate (getB32 s.mem.params.bg i))
    (Acorn.Cslu.unitAct32 .value (getB32 s.mem.params.bv i))
    hH.1 hGP.1 hV.2.2.2.1 hH.2 hGP.2.1 hGP.2.2.1 hVAbs hSH hSV
  have hGLe : numerical32 (Acorn.Cslu.unitAct32 .gate (getB32 s.mem.params.bg i)) ≤
      min 1 (gScale * initGateUpper i + 1 / 100000) :=
    le_min hGP.2.2.1 (by nlinarith [hG.2, hG0.2.1, hgScale1])
  rw [hR.2.2]
  refine ⟨hStF, ?_⟩
  have hMul := mul_le_mul_of_nonneg_right hGLe (show 0 ≤ sBvHi + 1 / 1000000 - hPrevB by linarith)
  linarith

theorem rs_fwd_abs_step (s : Acorn.Cslu.CsluState rsW) (obs : Array Binary32)
    (hInv : CsluZeroObsInv rsW s) (hObs : ∀ j, getB32 obs j = .zero)
    {dBg gScale bBv hPrevB hNextB : ℚ}
    (hgScale1 : 1 ≤ gScale) (hgScaleHi : gScale ≤ 2)
    (hExp : Real.exp (dBg : ℝ) ≤ (gScale : ℝ))
    (hbBv0 : 0 ≤ bBv) (hLeV : hPrevB ≤ bBv + 1 / 1000000)
    (i : Nat) (hi : i < 16) (hEv : i % 2 = 0)
    (hBg : (getB32 s.mem.params.bg i).Finite ∧
      |numerical32 (getB32 s.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤ dBg)
    (hBv : (getB32 s.mem.params.bv i).Finite ∧ |numerical32 (getB32 s.mem.params.bv i)| ≤ bBv)
    (hH : (getB32 s.mem.dyn.hCur i).Finite ∧ |numerical32 (getB32 s.mem.dyn.hCur i)| ≤ hPrevB ∧
      |numerical32 (getB32 s.mem.dyn.hCur i)| ≤ 1)
    (hStepEq : hPrevB + min 1 (gScale * initGateUpper i + 1 / 100000) *
        (bBv + 1 / 1000000 - hPrevB) + 1 / 1000000 ≤ hNextB) :
    let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obs).val
    (getB32 fwdRec.2.2 i).Finite ∧ |numerical32 (getB32 fwdRec.2.2 i)| ≤ hNextB := by
  have hP := rs_fwd_signed_step s obs hInv hObs (s0 := 1) (Or.inl rfl) hgScale1 hgScaleHi hExp
    hbBv0 hLeV i hi hEv hBg hBv.1 (by rw [one_mul]; exact (abs_le.mp hBv.2).2)
    ⟨hH.1, hH.2.2⟩ (by rw [one_mul]; exact (abs_le.mp hH.2.1).2) hStepEq
  have hN := rs_fwd_signed_step s obs hInv hObs (s0 := -1) (Or.inr rfl) hgScale1 hgScaleHi hExp
    hbBv0 hLeV i hi hEv hBg hBv.1 (by rw [neg_one_mul]; linarith [(abs_le.mp hBv.2).1])
    ⟨hH.1, hH.2.2⟩ (by rw [neg_one_mul]; linarith [(abs_le.mp hH.2.1).1]) hStepEq
  refine ⟨hP.1, abs_le.mpr ⟨by linarith [hN.2], by linarith [hP.2]⟩⟩

theorem rs_evalQ_err (s : Acorn.Cslu.CsluState rsW) (p : PolyPercept rsW.iface)
    (hInv : CsluZeroObsInv rsW s) (hBnd : ∀ a : Fin 2, (getB32 s.head.wBias a.val).Finite ∧
      |numerical32 (getB32 s.head.wBias a.val)| ≤ 10)
    (hFwdB : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem
        (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
          s.cfg.baseCfg p.obs).val).val.2.2 i).Finite ∧
      |numerical32 (getB32 (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem
        (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
          s.cfg.baseCfg p.obs).val).val.2.2 i)| ≤ 1)
    (hF : Nat → ℚ) (hFLe : ∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem
        (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
          s.cfg.baseCfg p.obs).val).val.2.2 i)| ≤ hF i)
    (a : Fin 2) {wMax : ℚ} (hw0 : 0 ≤ wMax)
    (hWMAll : ∀ idx, |numerical32 (getB32 s.memHead.wMem idx)| ≤ 1)
    (hWM : ∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 s.memHead.wMem (a.val * 16 + i))| ≤ wMax)
    (hEmpty : p.obs.tokens = [] ∧
      ∀ j : Fin rsW.iface.maxScalars, p.obs.scalarMask.get j = false) :
    let obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
      s.cfg.baseCfg p.obs).val
    let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obs).val
    let fwdB := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdRec.2.2).val
    let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s
      obs fwdB.1 fwdRec.2.2).val
    (getB32 qVals a.val).Finite ∧
    |numerical32 (getB32 qVals a.val) - numerical32 (getB32 s.head.wBias a.val)| ≤
      wMax * (∑ k ∈ Finset.range 8, hF (2 * k)) + 1 / 10000 := by
  dsimp only
  set obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s.cfg)
    s.cfg.baseCfg p.obs).val
  have hObs : ∀ j, getB32 obs j = .zero :=
    encodeObs_allZero s.cfg.baseCfg p.obs hEmpty.1 hEmpty.2
  set fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s.cfg s.mem obs).val
  have hRec := recForward_zeroObs s.cfg s.mem obs (by rw [hInv.cfg_eq]; rfl) hObs
    hInv.bv_odd_zero hInv.hCur_odd_zero
  set fwdB := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s obs fwdRec.2.2).val
  have hFB := forwardBankCslu_zeroObs s obs fwdRec.2.2 hInv hObs hRec.2.1 hRec.2.2
  have hQ := evalQValuesCslu_zeroObs2_approx s obs fwdB.1 fwdRec.2.2 hInv
    (fun j => by rw [hObs j]; exact isZero32_zero) hFB.1 hBnd hWMAll
    (fun i hi => by
      by_cases hEv : i % 2 = 0
      · exact hFwdB i hi hEv
      · exact ⟨(hRec.2.2 i (by omega)).1, by rw [(hRec.2.2 i (by omega)).2, abs_zero]; norm_num⟩)
    (fun i _ hO => hRec.2.2 i hO) a
  refine ⟨hQ.1, ?_⟩
  have hSum : |∑ k ∈ Finset.range 8,
      numerical32 (getB32 s.memHead.wMem (a.val * 16 + 2 * k)) *
        numerical32 (getB32 fwdRec.2.2 (2 * k))| ≤
      wMax * (∑ k ∈ Finset.range 8, hF (2 * k)) := by
    calc |∑ k ∈ Finset.range 8, _|
        ≤ ∑ k ∈ Finset.range 8,
            |numerical32 (getB32 s.memHead.wMem (a.val * 16 + 2 * k)) *
              numerical32 (getB32 fwdRec.2.2 (2 * k))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range 8, wMax * hF (2 * k) :=
          Finset.sum_le_sum fun k hk => by
            have hk8 := Finset.mem_range.mp hk
            rw [abs_mul]
            exact mul_le_mul (hWM (2 * k) (by omega) (by omega))
              (hFLe (2 * k) (by omega) (by omega)) (abs_nonneg _) hw0
      _ = wMax * (∑ k ∈ Finset.range 8, hF (2 * k)) := by rw [← Finset.mul_sum]
  have h1 := abs_le.mp hQ.2; have h2 := abs_le.mp hSum
  rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]

theorem rs_table_step_check (i : Nat) (hi : i < 16) :
    (rsH6Abs i ≤ 2510 / 10000 + 1 / 1000000 ∧
      rsH6Abs i + min 1 ((124 / 100) * initGateUpper i + 1 / 100000) *
        (2510 / 10000 + 1 / 1000000 - rsH6Abs i) + 1 / 1000000 ≤ rsH7Abs i) ∧
    (rsH7Abs i ≤ 3012 / 10000 + 1 / 1000000 ∧
      rsH7Abs i + min 1 ((130 / 100) * initGateUpper i + 1 / 100000) *
        (3012 / 10000 + 1 / 1000000 - rsH7Abs i) + 1 / 1000000 ≤ rsH8Abs i) ∧
    (rsH8Abs i ≤ 3514 / 10000 + 1 / 1000000 ∧
      rsH8Abs i + min 1 ((137 / 100) * initGateUpper i + 1 / 100000) *
        (3514 / 10000 + 1 / 1000000 - rsH8Abs i) + 1 / 1000000 ≤ rsH9Abs i) ∧
    (rsH9Abs i ≤ 4016 / 10000 + 1 / 1000000 ∧
      rsH9Abs i + min 1 ((144 / 100) * initGateUpper i + 1 / 100000) *
        (4016 / 10000 + 1 / 1000000 - rsH9Abs i) + 1 / 1000000 ≤ rsF9Abs i) := by
  have hC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨
      i / 2 = 4 ∨ i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
  unfold rsH6Abs rsH7Abs rsH8Abs rsH9Abs rsF9Abs initGateUpper
  rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem rs_signed_table_step_check (i : Nat) (hi : i < 16) :
    (rsH6Upper i ≤ 522 / 10000 + 1 / 1000000 ∧
      rsH6Upper i + min 1 ((130 / 100) * initGateUpper i + 1 / 100000) *
        (522 / 10000 + 1 / 1000000 - rsH6Upper i) + 1 / 1000000 ≤ rsH8Neg i) ∧
    (rsH8Neg i ≤ 522 / 10000 + 1 / 1000000 ∧
      rsH8Neg i + min 1 ((137 / 100) * initGateUpper i + 1 / 100000) *
        (522 / 10000 + 1 / 1000000 - rsH8Neg i) + 1 / 1000000 ≤ rsH9Neg i) ∧
    (rsH9Neg i ≤ 1024 / 10000 + 1 / 1000000 ∧
      rsH9Neg i + min 1 ((144 / 100) * initGateUpper i + 1 / 100000) *
        (1024 / 10000 + 1 / 1000000 - rsH9Neg i) + 1 / 1000000 ≤ rsF9Neg i) ∧
    ((84 / 10000 : ℚ) + min 1 ((124 / 100) * initGateUpper i + 1 / 100000) *
        (59 / 1000 + 1 / 1000000 - 84 / 10000) + 1 / 1000000 ≤ rsH7Pos i) ∧
    (rsH7Pos i ≤ 1092 / 10000 + 1 / 1000000 ∧
      rsH7Pos i + min 1 ((130 / 100) * initGateUpper i + 1 / 100000) *
        (1092 / 10000 + 1 / 1000000 - rsH7Pos i) + 1 / 1000000 ≤ rsH8Pos i) ∧
    (rsH8Pos i ≤ 1594 / 10000 + 1 / 1000000 ∧
      rsH8Pos i + min 1 ((137 / 100) * initGateUpper i + 1 / 100000) *
        (1594 / 10000 + 1 / 1000000 - rsH8Pos i) + 1 / 1000000 ≤ rsH9Pos i) ∧
    (rsH9Pos i ≤ 2096 / 10000 + 1 / 1000000 ∧
      rsH9Pos i + min 1 ((144 / 100) * initGateUpper i + 1 / 100000) *
        (2096 / 10000 + 1 / 1000000 - rsH9Pos i) + 1 / 1000000 ≤ rsF9Pos i) := by
  have hC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨
      i / 2 = 4 ∨ i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
  unfold rsH6Upper rsH8Neg rsH9Neg rsF9Neg rsH7Pos rsH8Pos rsH9Pos rsF9Pos initGateUpper
  rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem rs_smallW0_dom (i : Nat) (hi : i < 16) :
    (2 / 100) * rsF9Abs i ≤ (177 / 1000) * rsF9Neg i ∧
    (2 / 100) * rsF9Abs i ≤ (177 / 1000) * rsF9Pos i := by
  have hC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨
      i / 2 = 4 ∨ i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
  unfold rsF9Abs rsF9Neg rsF9Pos
  rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

theorem rs_hAbs_le_half (i : Nat) (hi : i < 16) :
    rsH7Abs i ≤ 1 / 2 ∧ rsH8Abs i ≤ 1 / 2 ∧ rsH9Abs i ≤ 1 / 2 ∧ rsF9Abs i ≤ 1 / 2 ∧
    initGateUpper i ≤ 1 / 2 := by
  have hC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨
      i / 2 = 4 ∨ i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
  unfold rsH7Abs rsH8Abs rsH9Abs rsF9Abs initGateUpper
  rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num

structure RsStreamSt7 (a0 : Fin 2) (hit1 same : Bool)
    (s7 : Acorn.Cslu.CsluState rsW)
    (pr7 : Acorn.Cslu.CsluPrevRecord rsW.iface.maxActions.word.toNat) : Prop where
  inv : CsluZeroObsInv rsW s7
  stepCnt : s7.stepCount = 7
  rng : s7.actRng = Rng.advance 14 (csluSeedToRng 0)
  sigmaR : s7.sigmaR = Binary32.one
  prev : s7.prev = some pr7
  prAct :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    pr7.base.action = if same then a2 else otherFin2 a2
  prPrevH : pr7.prevH = s7.mem.dyn.hCur
  prQF : pr7.base.qVal.Finite
  prQErr :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let t2 : Fin 2 := if same then a2 else otherFin2 a2
    |numerical32 pr7.base.qVal - numerical32 (getB32 s7.head.wBias t2.val)| ≤
      if same then 96 / 1000 else 64 / 1000
  wBiasAll : ∀ a : Fin 2, (getB32 s7.head.wBias a.val).Finite ∧
    |numerical32 (getB32 s7.head.wBias a.val)| ≤ 1
  wBiasT2B :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    (same = true → 86 / 1000 ≤ numerical32 (getB32 s7.head.wBias a2.val) ∧
      numerical32 (getB32 s7.head.wBias a2.val) ≤ 30 / 100) ∧
    (same = false → |numerical32 (getB32 s7.head.wBias (otherFin2 a2).val)| ≤ 63 / 1000)
  wBiasGap :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    (same = true → 145 / 1000 ≤ numerical32 (getB32 s7.head.wBias a2.val) -
      numerical32 (getB32 s7.head.wBias (otherFin2 a2).val)) ∧
    (same = false → 32 / 1000 ≤ numerical32 (getB32 s7.head.wBias (otherFin2 a2).val) -
      numerical32 (getB32 s7.head.wBias a2.val))
  bBiasT2 :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let t2 : Fin 2 := if same then a2 else otherFin2 a2
    (getB32 s7.head.betaBias t2.val).Finite ∧
    -16 ≤ numerical32 (getB32 s7.head.betaBias t2.val) ∧
    (same = false → numerical32 (getB32 s7.head.betaBias t2.val) =
      numerical32 r2a2BetaBiasInitConst) ∧
    numerical32 (getB32 s7.head.betaBias t2.val) ≤ numerical32 r2a2BetaBiasMaxConst
  wMemOth :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let wMem0 := (Acorn.Cslu.csluWireFactory.init rsW 0).memHead.wMem
    ∀ i, i < 16 →
      numerical32 (getB32 s7.memHead.wMem ((otherFin2 a2).val * 16 + i)) =
        numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + i))
  wMemA2 :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let wMem0 := (Acorn.Cslu.csluWireFactory.init rsW 0).memHead.wMem
    ∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 s7.memHead.wMem (a2.val * 16 + i)) -
        numerical32 (getB32 wMem0 (a2.val * 16 + i))| ≤
        (134 / 10000) * initGateUpper i + 4 / 100000
  betaMem :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    ∀ a : Fin 2, ∀ i, i < 16 →
      (getB32 s7.memHead.betaMem (a.val * 16 + i)).Finite ∧
      -16 ≤ numerical32 (getB32 s7.memHead.betaMem (a.val * 16 + i)) ∧
      numerical32 (getB32 s7.memHead.betaMem (a.val * 16 + i)) ≤
        if a = a2 then -414 / 100 else -425 / 100
  bg : ∀ i, i < 16 → (getB32 s7.mem.params.bg i).Finite ∧
    |numerical32 (getB32 s7.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
      2510 / 10000
  bv : ∀ i, i < 16 → (getB32 s7.mem.params.bv i).Finite ∧
    |numerical32 (getB32 s7.mem.params.bv i)| ≤ 3012 / 10000
  hCur : ∀ i, i < 16 → i % 2 = 0 → (getB32 s7.mem.dyn.hCur i).Finite ∧
    |numerical32 (getB32 s7.mem.dyn.hCur i)| ≤ rsH7Abs i
  traces : same = false → ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s7.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s7.mem.traces.eBg i)| ≤ 2 ∧
    (getB32 s7.mem.traces.eBv i).Finite ∧ 0 ≤ numerical32 (getB32 s7.mem.traces.eBv i) ∧
    numerical32 (getB32 s7.mem.traces.eBv i) ≤ 4 ∧
    (getB32 s7.mem.traces.vBv i).Finite ∧ 0 ≤ numerical32 (getB32 s7.mem.traces.vBv i) ∧
    numerical32 (getB32 s7.mem.traces.vBv i) ≤ 1024
  bigW0 :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init rsW 0).memHead.wMem
    ∀ i, i < 16 → i % 2 = 0 →
      1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
      (same = true →
        -(s0Sign a0 hit1 wMem0 i) * numerical32 (getB32 s7.mem.dyn.hCur i) ≤ rsH7Pos i ∧
        -(s0Sign a0 hit1 wMem0 i) * numerical32 (getB32 s7.mem.params.bv i) ≤ 1092 / 10000) ∧
      (same = false →
        s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s7.mem.dyn.hCur i) ≤ rsH6Upper i ∧
        s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s7.mem.params.bv i) ≤ 522 / 10000)


structure RsStreamSt8 (a0 : Fin 2) (hit1 same : Bool)
    (s8 : Acorn.Cslu.CsluState rsW)
    (pr8 : Acorn.Cslu.CsluPrevRecord rsW.iface.maxActions.word.toNat) : Prop where
  inv : CsluZeroObsInv rsW s8
  stepCnt : s8.stepCount = 8
  rng : s8.actRng = Rng.advance 16 (csluSeedToRng 0)
  sigmaR : s8.sigmaR = Binary32.one
  prev : s8.prev = some pr8
  prAct :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    pr8.base.action = if same then a2 else otherFin2 a2
  prPrevH : pr8.prevH = s8.mem.dyn.hCur
  prQF : pr8.base.qVal.Finite
  prQDiff :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let t2 : Fin 2 := if same then a2 else otherFin2 a2
    (same = true →
      -(88 / 1000) ≤ numerical32 (getB32 s8.head.wBias t2.val) - numerical32 pr8.base.qVal ∧
      numerical32 (getB32 s8.head.wBias t2.val) - numerical32 pr8.base.qVal ≤ 184 / 1000) ∧
    (same = false →
      -(33 / 1000) ≤ numerical32 (getB32 s8.head.wBias t2.val) - numerical32 pr8.base.qVal ∧
      numerical32 (getB32 s8.head.wBias t2.val) - numerical32 pr8.base.qVal ≤ 178 / 1000)
  wBiasAll : ∀ a : Fin 2, (getB32 s8.head.wBias a.val).Finite ∧
    |numerical32 (getB32 s8.head.wBias a.val)| ≤ 1
  wBiasT2B :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    (same = true → 0 ≤ numerical32 (getB32 s8.head.wBias a2.val) ∧
      numerical32 (getB32 s8.head.wBias a2.val) ≤ 40 / 100) ∧
    (same = false → -(63 / 1000) ≤ numerical32 (getB32 s8.head.wBias (otherFin2 a2).val) ∧
      numerical32 (getB32 s8.head.wBias (otherFin2 a2).val) ≤ 160 / 1000)
  wBiasGap :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    (same = true → 144 / 1000 ≤ numerical32 (getB32 s8.head.wBias a2.val) -
      numerical32 (getB32 s8.head.wBias (otherFin2 a2).val)) ∧
    (same = false → 80 / 1000 ≤ numerical32 (getB32 s8.head.wBias (otherFin2 a2).val) -
      numerical32 (getB32 s8.head.wBias a2.val))
  bBiasT2 :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let t2 : Fin 2 := if same then a2 else otherFin2 a2
    (getB32 s8.head.betaBias t2.val).Finite ∧
    -16 ≤ numerical32 (getB32 s8.head.betaBias t2.val) ∧
    numerical32 (getB32 s8.head.betaBias t2.val) ≤ numerical32 r2a2BetaBiasMaxConst
  wMemDiff :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let wMem0 := (Acorn.Cslu.csluWireFactory.init rsW 0).memHead.wMem
    ∀ i, i < 16 → i % 2 = 0 →
      (same = true →
        numerical32 (getB32 s8.memHead.wMem ((otherFin2 a2).val * 16 + i)) =
          numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + i)) ∧
        |numerical32 (getB32 s8.memHead.wMem (a2.val * 16 + i)) -
          numerical32 (getB32 wMem0 (a2.val * 16 + i))| ≤
          (134 / 10000) * initGateUpper i + (24 / 1000) * rsH7Abs i + 5 / 100000) ∧
      (same = false →
        |numerical32 (getB32 s8.memHead.wMem (a2.val * 16 + i)) -
          numerical32 (getB32 wMem0 (a2.val * 16 + i))| ≤
          (134 / 10000) * initGateUpper i + 4 / 100000 ∧
        |numerical32 (getB32 s8.memHead.wMem ((otherFin2 a2).val * 16 + i)) -
          numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + i))| ≤
          (24 / 1000) * rsH7Abs i + 1 / 100000)
  betaMemT2 :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let t2 : Fin 2 := if same then a2 else otherFin2 a2
    ∀ i, i < 16 →
      (getB32 s8.memHead.betaMem (t2.val * 16 + i)).Finite ∧
      -16 ≤ numerical32 (getB32 s8.memHead.betaMem (t2.val * 16 + i)) ∧
      numerical32 (getB32 s8.memHead.betaMem (t2.val * 16 + i)) ≤ -403 / 100
  bg : ∀ i, i < 16 → (getB32 s8.mem.params.bg i).Finite ∧
    |numerical32 (getB32 s8.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
      3012 / 10000
  bv : ∀ i, i < 16 → (getB32 s8.mem.params.bv i).Finite ∧
    |numerical32 (getB32 s8.mem.params.bv i)| ≤ 3514 / 10000
  hCur : ∀ i, i < 16 → i % 2 = 0 → (getB32 s8.mem.dyn.hCur i).Finite ∧
    |numerical32 (getB32 s8.mem.dyn.hCur i)| ≤ rsH8Abs i
  bigW0 :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init rsW 0).memHead.wMem
    ∀ i, i < 16 → i % 2 = 0 →
      1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
      (same = true →
        -(s0Sign a0 hit1 wMem0 i) * numerical32 (getB32 s8.mem.dyn.hCur i) ≤ rsH8Pos i ∧
        -(s0Sign a0 hit1 wMem0 i) * numerical32 (getB32 s8.mem.params.bv i) ≤ 1594 / 10000) ∧
      (same = false →
        s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s8.mem.dyn.hCur i) ≤ rsH8Neg i ∧
        s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s8.mem.params.bv i) ≤ 522 / 10000)


structure RsStreamSt9 (a0 : Fin 2) (hit1 same : Bool)
    (s9 : Acorn.Cslu.CsluState rsW) : Prop where
  inv : CsluZeroObsInv rsW s9
  stepCnt : s9.stepCount = 9
  rng : s9.actRng = Rng.advance 18 (csluSeedToRng 0)
  wBiasAll : ∀ a : Fin 2, (getB32 s9.head.wBias a.val).Finite ∧
    |numerical32 (getB32 s9.head.wBias a.val)| ≤ 2
  wBiasGap :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    (same = true → 126 / 1000 ≤ numerical32 (getB32 s9.head.wBias a2.val) -
      numerical32 (getB32 s9.head.wBias (otherFin2 a2).val)) ∧
    (same = false → 675 / 10000 ≤ numerical32 (getB32 s9.head.wBias (otherFin2 a2).val) -
      numerical32 (getB32 s9.head.wBias a2.val))
  wMemDriftSum :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let wMem0 := (Acorn.Cslu.csluWireFactory.init rsW 0).memHead.wMem
    ∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 s9.memHead.wMem (a2.val * 16 + i)) -
        numerical32 (getB32 wMem0 (a2.val * 16 + i))| +
      |numerical32 (getB32 s9.memHead.wMem ((otherFin2 a2).val * 16 + i)) -
        numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + i))| ≤
        (134 / 10000) * initGateUpper i + (24 / 1000) * rsH7Abs i +
          (6 / 1000) * rsH8Abs i + 6 / 100000
  bg : ∀ i, i < 16 → (getB32 s9.mem.params.bg i).Finite ∧
    |numerical32 (getB32 s9.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
      3514 / 10000
  bv : ∀ i, i < 16 → (getB32 s9.mem.params.bv i).Finite ∧
    |numerical32 (getB32 s9.mem.params.bv i)| ≤ 4016 / 10000
  hCur : ∀ i, i < 16 → i % 2 = 0 → (getB32 s9.mem.dyn.hCur i).Finite ∧
    |numerical32 (getB32 s9.mem.dyn.hCur i)| ≤ rsH9Abs i
  bigW0 :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init rsW 0).memHead.wMem
    ∀ i, i < 16 → i % 2 = 0 →
      1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
      (same = true →
        -(s0Sign a0 hit1 wMem0 i) * numerical32 (getB32 s9.mem.dyn.hCur i) ≤ rsH9Pos i ∧
        -(s0Sign a0 hit1 wMem0 i) * numerical32 (getB32 s9.mem.params.bv i) ≤ 2096 / 10000) ∧
      (same = false →
        s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s9.mem.dyn.hCur i) ≤ rsH9Neg i ∧
        s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s9.mem.params.bv i) ≤ 1024 / 10000)

end AcornVerif.V2.CsluStreamRegimeShift
