module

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

theorem rs_stream_step9_select {a0 : Fin 2} {hit1 same : Bool}
    {s9 : Acorn.Cslu.CsluState rsW} (hSt9 : RsStreamSt9 a0 hit1 same s9) :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let t2 : Fin 2 := if same then a2 else otherFin2 a2
    let pAll0 := rsPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
    (Acorn.Cslu.csluWireFactory.step rsW s9 pAll0).1 = t2 := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init rsW 0
  let wMem0 := s0.memHead.wMem
  have hInitW := csluInit_wMem_act2 rsW rfl 0
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  let t2 : Fin 2 := if same then a2 else otherFin2 a2
  let pAll0 : PolyPercept rsW.iface :=
    rsPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
  have hEmpty := binaryProbePercept_empty_obs pAll0
  have hS9 := csluStep_zeroObs_inv rsW s9 pAll0 hSt9.inv (by rw [hSt9.stepCnt]; decide)
    hEmpty.1 hEmpty.2 (fun a => ⟨(hSt9.wBiasAll a).1, (hSt9.wBiasAll a).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hSt9.bv i hi).1, (hSt9.bv i hi).2.trans (by norm_num)⟩)
  set obs9 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s9.cfg)
    s9.cfg.baseCfg pAll0.obs).val
  have hObs9 : ∀ j, getB32 obs9 j = .zero :=
    encodeObs_allZero s9.cfg.baseCfg pAll0.obs hEmpty.1 hEmpty.2
  set fwd9 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s9.cfg s9.mem obs9).val
  have hRec9 := recForward_zeroObs s9.cfg s9.mem obs9 (by rw [hSt9.inv.cfg_eq]; rfl) hObs9
    hSt9.inv.bv_odd_zero hSt9.inv.hCur_odd_zero
  set fwdB9 := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s9 obs9 fwd9.2.2).val
  have hFB9 := forwardBankCslu_zeroObs s9 obs9 fwd9.2.2 hSt9.inv hObs9 hRec9.2.1 hRec9.2.2
  have hFwd9Abs : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 fwd9.2.2 i).Finite ∧ |numerical32 (getB32 fwd9.2.2 i)| ≤ rsF9Abs i := fun i hi hEv =>
    rs_fwd_abs_step s9 obs9 hSt9.inv hObs9 (by norm_num) (by norm_num) rs_exp_3514 (by norm_num)
      (rs_table_step_check i hi).2.2.2.1 i hi hEv (hSt9.bg i hi) (hSt9.bv i hi)
      ⟨(hSt9.hCur i hi hEv).1, (hSt9.hCur i hi hEv).2,
        (hSt9.hCur i hi hEv).2.trans ((rs_hAbs_le_half i hi).2.2.1.trans (by norm_num))⟩
      (rs_table_step_check i hi).2.2.2.2
  have hWMem9All : ∀ idx, |numerical32 (getB32 s9.memHead.wMem idx)| ≤ 1 := fun idx => by
    by_cases hLt : idx < 32
    · by_cases hE : (idx % 16) % 2 = 0
      · let a : Fin 2 := ⟨idx / 16, by omega⟩
        rw [show idx = a.val * 16 + idx % 16 by dsimp only [a]; omega]
        have hH := rs_hAbs_le_half (idx % 16) (by omega)
        have hD := hSt9.wMemDriftSum (idx % 16) (by omega) hE
        have hW0 := hInitW (idx % 16) (by omega) hE
        have hW0A : |numerical32 (getB32 wMem0 (a.val * 16 + idx % 16))| ≤ 885 / 10000 := by
          rcases cslu_fin2_cases a with hA0 | hA1
          · rw [hA0]; simpa using hW0.2.2.1
          · rw [hA1]; simpa using hW0.2.2.2.1
        have hDA : |numerical32 (getB32 s9.memHead.wMem (a.val * 16 + idx % 16)) -
            numerical32 (getB32 wMem0 (a.val * 16 + idx % 16))| ≤ 1 / 10 := by
          rcases fin2_eq_or_eq_other a2 a with hE | hE
          · rw [hE]; linarith [abs_nonneg (numerical32 (getB32 s9.memHead.wMem
              ((otherFin2 a2).val * 16 + idx % 16)) -
              numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + idx % 16)))]
          · rw [hE]; linarith [abs_nonneg (numerical32 (getB32 s9.memHead.wMem
              (a2.val * 16 + idx % 16)) -
              numerical32 (getB32 wMem0 (a2.val * 16 + idx % 16)))]
        have h1 := abs_le.mp hDA; have h2 := abs_le.mp hW0A
        rw [abs_le]; constructor <;> linarith
      · rw [show idx = (idx / 16) * 16 + idx % 16 by omega,
            (hSt9.inv.wMem_odd_zero (idx / 16) (idx % 16) (by omega) (by omega)).2, abs_zero]
        norm_num
    · unfold getB32; have hSz : s9.memHead.wMem.size = 32 := hSt9.inv.wMem_size
      rw [dite_eq_right (by omega), zero32_val, abs_zero]; norm_num
  have hQ9 : ∀ a : Fin 2, (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s9
      obs9 fwdB9.1 fwd9.2.2).val a.val).Finite ∧
      |numerical32 (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s9
        obs9 fwdB9.1 fwd9.2.2).val a.val) -
      (numerical32 (getB32 s9.head.wBias a.val) +
        ∑ k ∈ Finset.range 8,
          numerical32 (getB32 s9.memHead.wMem (a.val * 16 + 2 * k)) *
            numerical32 (getB32 fwd9.2.2 (2 * k)))| ≤ 1 / 10000 := fun a =>
    evalQValuesCslu_zeroObs2_approx s9 obs9 fwdB9.1 fwd9.2.2 hSt9.inv
      (fun j => by rw [hObs9 j]; exact isZero32_zero) hFB9.1
      (fun b => ⟨(hSt9.wBiasAll b).1, (hSt9.wBiasAll b).2.trans (by norm_num)⟩) hWMem9All
      (fun i hi => by
        by_cases hEv : i % 2 = 0
        · exact ⟨(hFwd9Abs i hi hEv).1,
            (hFwd9Abs i hi hEv).2.trans ((rs_hAbs_le_half i hi).2.2.2.1.trans (by norm_num))⟩
        · exact ⟨(hRec9.2.2 i (by omega)).1,
            by rw [(hRec9.2.2 i (by omega)).2, abs_zero]; norm_num⟩)
      (fun i _ hO => hRec9.2.2 i hO) a
  have hQ9Abs : ∀ a : Fin 2, |numerical32 (getB32 (Acorn.Cslu.evalQValuesCsluCosted
      Acorn.Cslu.defaultCsluOps s9 obs9 fwdB9.1 fwd9.2.2).val a.val)| ≤ 11 := fun a => by
    have h1 := abs_le.mp (hQ9 a).2; have hW := abs_le.mp (hSt9.wBiasAll a).2
    have hSum : |∑ k ∈ Finset.range 8,
        numerical32 (getB32 s9.memHead.wMem (a.val * 16 + 2 * k)) *
          numerical32 (getB32 fwd9.2.2 (2 * k))| ≤ 8 := by
      calc |∑ k ∈ Finset.range 8, _|
          ≤ ∑ k ∈ Finset.range 8,
              |numerical32 (getB32 s9.memHead.wMem (a.val * 16 + 2 * k)) *
                numerical32 (getB32 fwd9.2.2 (2 * k))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.range 8, (1 : ℚ) := Finset.sum_le_sum fun k hk => by
            have hk8 := Finset.mem_range.mp hk; rw [abs_mul]
            have hM := hWMem9All (a.val * 16 + 2 * k)
            have hF : |numerical32 (getB32 fwd9.2.2 (2 * k))| ≤ 1 :=
              (hFwd9Abs (2 * k) (by omega) (by omega)).2.trans
                ((rs_hAbs_le_half (2 * k) (by omega)).2.2.2.1.trans (by norm_num))
            nlinarith [abs_nonneg (numerical32 (getB32 s9.memHead.wMem (a.val * 16 + 2 * k))),
              abs_nonneg (numerical32 (getB32 fwd9.2.2 (2 * k)))]
        _ = 8 := by simp
    have hS' := abs_le.mp hSum; rw [abs_le]; constructor <;> linarith
  have hMemAdv : ∑ k ∈ Finset.range 8,
      (numerical32 (getB32 s9.memHead.wMem ((otherFin2 t2).val * 16 + 2 * k)) -
        numerical32 (getB32 s9.memHead.wMem (t2.val * 16 + 2 * k))) *
      numerical32 (getB32 fwd9.2.2 (2 * k)) ≤
      (if same then (177 / 1000) * (5943 / 10000) else (177 / 1000) * (577 / 2000)) +
        116 / 10000 := by
    have hTerm : ∀ k, k < 8 →
        (numerical32 (getB32 s9.memHead.wMem ((otherFin2 t2).val * 16 + 2 * k)) -
          numerical32 (getB32 s9.memHead.wMem (t2.val * 16 + 2 * k))) *
        numerical32 (getB32 fwd9.2.2 (2 * k)) ≤
        (177 / 1000) * (if same then rsF9Pos (2 * k) else rsF9Neg (2 * k)) +
          ((134 / 10000) * initGateUpper (2 * k) + (24 / 1000) * rsH7Abs (2 * k) +
            (6 / 1000) * rsH8Abs (2 * k) + 7 / 100000) * rsF9Abs (2 * k) := by
      intro k hk
      set i := 2 * k
      have hi : i < 16 := by omega
      have hEv : i % 2 = 0 := by omega
      set f9v := numerical32 (getB32 fwd9.2.2 i)
      have hF9A : |f9v| ≤ rsF9Abs i := (hFwd9Abs i hi hEv).2
      have hDriftPart :
          ((numerical32 (getB32 s9.memHead.wMem ((otherFin2 t2).val * 16 + i)) -
            numerical32 (getB32 wMem0 ((otherFin2 t2).val * 16 + i))) -
           (numerical32 (getB32 s9.memHead.wMem (t2.val * 16 + i)) -
            numerical32 (getB32 wMem0 (t2.val * 16 + i)))) * f9v ≤
          ((134 / 10000) * initGateUpper i + (24 / 1000) * rsH7Abs i +
            (6 / 1000) * rsH8Abs i + 6 / 100000) * rsF9Abs i := by
        have hD := hSt9.wMemDriftSum i hi hEv
        have hSwap :
            |numerical32 (getB32 s9.memHead.wMem ((otherFin2 t2).val * 16 + i)) -
              numerical32 (getB32 wMem0 ((otherFin2 t2).val * 16 + i))| +
            |numerical32 (getB32 s9.memHead.wMem (t2.val * 16 + i)) -
              numerical32 (getB32 wMem0 (t2.val * 16 + i))| ≤
            (134 / 10000) * initGateUpper i + (24 / 1000) * rsH7Abs i +
              (6 / 1000) * rsH8Abs i + 6 / 100000 := by
          dsimp only [t2]; cases same
          · simp only [Bool.false_eq_true, ↓reduceIte, otherFin2_other]; exact hD
          · simp only [↓reduceIte]; linarith
        have hAbsSub :
            |(numerical32 (getB32 s9.memHead.wMem ((otherFin2 t2).val * 16 + i)) -
              numerical32 (getB32 wMem0 ((otherFin2 t2).val * 16 + i))) -
             (numerical32 (getB32 s9.memHead.wMem (t2.val * 16 + i)) -
              numerical32 (getB32 wMem0 (t2.val * 16 + i)))| ≤
            (134 / 10000) * initGateUpper i + (24 / 1000) * rsH7Abs i +
              (6 / 1000) * rsH8Abs i + 6 / 100000 :=
          (abs_sub _ _).trans hSwap
        have hMul := mul_le_mul hAbsSub hF9A (abs_nonneg _)
          ((abs_nonneg _).trans hAbsSub)
        rw [← abs_mul] at hMul
        exact (le_abs_self _).trans hMul
      have hW0S := s0Sign_wMem0 a0 hit1 wMem0 hInitW i hi hEv
      set w0Ideal : ℚ := (if same then -(2 : ℚ) else 2) *
        |numerical32 (getB32 wMem0 (a0.val * 16 + i))| * s0Sign a0 hit1 wMem0 i
      have hW0Err : |(numerical32 (getB32 wMem0 ((otherFin2 t2).val * 16 + i)) -
          numerical32 (getB32 wMem0 (t2.val * 16 + i))) - w0Ideal| ≤ 1 / 100000 := by
        have hSum := abs_le.mp hW0S.2.2.2.2.1
        have hSW := hW0S.2.2.2.2.2.1
        have hSC := s0Sign_cases a0 hit1 wMem0 i
        dsimp only [w0Ideal, t2, a2]
        cases hH : hit1 <;> cases hS : same <;>
          simp only [hH, Bool.false_eq_true, ↓reduceIte, otherFin2_other] at hSW hSC ⊢ <;>
          (rcases hSC with h | h <;> rw [h] at hSW ⊢ <;>
            (rw [abs_le]; constructor <;> linarith))
      have hW0ErrPart : ((numerical32 (getB32 wMem0 ((otherFin2 t2).val * 16 + i)) -
          numerical32 (getB32 wMem0 (t2.val * 16 + i))) - w0Ideal) * f9v ≤
          (1 / 100000) * rsF9Abs i := by
        have hMul := mul_le_mul hW0Err hF9A (abs_nonneg _) (by norm_num)
        rw [← abs_mul] at hMul; exact (le_abs_self _).trans hMul
      have hW0Part : w0Ideal * f9v ≤
          (177 / 1000) * (if same then rsF9Pos i else rsF9Neg i) := by
        by_cases hBig : 1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))|
        · obtain ⟨hB9T, hB9F⟩ := hSt9.bigW0 i hi hEv hBig
          have hSC := s0Sign_cases a0 hit1 wMem0 i
          dsimp only [w0Ideal]
          have hW0B : |numerical32 (getB32 wMem0 (a0.val * 16 + i))| ≤ 885 / 10000 := hW0S.2.2.1
          cases hS : same
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hF9S := (rs_fwd_signed_step s9 obs9 hSt9.inv hObs9 hSC (by norm_num) (by norm_num)
              rs_exp_3514 (by norm_num) (rs_signed_table_step_check i hi).2.2.1.1 i hi hEv
              (hSt9.bg i hi) (hSt9.bv i hi).1 (hB9F hS).2
              ⟨(hSt9.hCur i hi hEv).1, (hSt9.hCur i hi hEv).2.trans
                ((rs_hAbs_le_half i hi).2.2.1.trans (by norm_num))⟩
              (hB9F hS).1 (rs_signed_table_step_check i hi).2.2.1.2).2
            have hPos : 0 ≤ rsF9Neg i := by
              have hC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨
                  i / 2 = 4 ∨ i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
              unfold rsF9Neg; rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
            nlinarith [hF9S, hW0B, abs_nonneg (numerical32 (getB32 wMem0 (a0.val * 16 + i))), hPos]
          · simp only [↓reduceIte]
            have hNegSC : -(s0Sign a0 hit1 wMem0 i) = 1 ∨ -(s0Sign a0 hit1 wMem0 i) = -1 := by
              rcases hSC with h | h <;>
                [exact Or.inr (by rw [h]); exact Or.inl (by rw [h]; norm_num)]
            have hF9S := (rs_fwd_signed_step s9 obs9 hSt9.inv hObs9 hNegSC (by norm_num)
              (by norm_num) rs_exp_3514 (by norm_num)
              (rs_signed_table_step_check i hi).2.2.2.2.2.2.1 i hi hEv
              (hSt9.bg i hi) (hSt9.bv i hi).1 (hB9T hS).2
              ⟨(hSt9.hCur i hi hEv).1, (hSt9.hCur i hi hEv).2.trans
                ((rs_hAbs_le_half i hi).2.2.1.trans (by norm_num))⟩
              (hB9T hS).1 (rs_signed_table_step_check i hi).2.2.2.2.2.2.2).2
            have hPos : 0 ≤ rsF9Pos i := by
              have hC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨
                  i / 2 = 4 ∨ i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
              unfold rsF9Pos; rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
            nlinarith [hF9S, hW0B, abs_nonneg (numerical32 (getB32 wMem0 (a0.val * 16 + i))), hPos]
        · push Not at hBig
          dsimp only [w0Ideal]
          have hSC := s0Sign_cases a0 hit1 wMem0 i
          have hDom := rs_smallW0_dom i hi
          have hF9 := abs_le.mp hF9A
          cases same <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            (rcases hSC with h | h <;> rw [h] <;>
              nlinarith [hBig, hF9.1, hF9.2, hDom.1, hDom.2,
                abs_nonneg (numerical32 (getB32 wMem0 (a0.val * 16 + i)))])
      have hSplit : (numerical32 (getB32 s9.memHead.wMem ((otherFin2 t2).val * 16 + i)) -
          numerical32 (getB32 s9.memHead.wMem (t2.val * 16 + i))) * f9v =
          w0Ideal * f9v +
          ((numerical32 (getB32 wMem0 ((otherFin2 t2).val * 16 + i)) -
            numerical32 (getB32 wMem0 (t2.val * 16 + i))) - w0Ideal) * f9v +
          ((numerical32 (getB32 s9.memHead.wMem ((otherFin2 t2).val * 16 + i)) -
            numerical32 (getB32 wMem0 ((otherFin2 t2).val * 16 + i))) -
           (numerical32 (getB32 s9.memHead.wMem (t2.val * 16 + i)) -
            numerical32 (getB32 wMem0 (t2.val * 16 + i)))) * f9v := by ring
      linarith
    calc ∑ k ∈ Finset.range 8, _
        ≤ ∑ k ∈ Finset.range 8,
            ((177 / 1000) * (if same then rsF9Pos (2 * k) else rsF9Neg (2 * k)) +
              ((134 / 10000) * initGateUpper (2 * k) + (24 / 1000) * rsH7Abs (2 * k) +
                (6 / 1000) * rsH8Abs (2 * k) + 7 / 100000) * rsF9Abs (2 * k)) :=
          Finset.sum_le_sum fun k hk => hTerm k (Finset.mem_range.mp hk)
      _ = (177 / 1000) * (∑ k ∈ Finset.range 8,
              (if same then rsF9Pos (2 * k) else rsF9Neg (2 * k))) +
            ∑ k ∈ Finset.range 8,
              ((134 / 10000) * initGateUpper (2 * k) + (24 / 1000) * rsH7Abs (2 * k) +
                (6 / 1000) * rsH8Abs (2 * k) + 7 / 100000) * rsF9Abs (2 * k) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (if same then (177 / 1000) * (5943 / 10000) else (177 / 1000) * (577 / 2000)) +
            116 / 10000 := by
          cases same
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [sum_rsF9Neg]; linarith [sum_rsDrift]
          · simp only [↓reduceIte]; rw [sum_rsF9Pos]; linarith [sum_rsDrift]
  have hNoExp9 := noExp_of_seedExploresAt_cslu s9 hSt9.inv.cfg_eq hSt9.rng csluSeed0_noExplore9_rs
  rw [Acorn.Cslu.csluWireFactory_step_eq, hS9.1]
  refine select_unique_arm_cslu rsW rfl t2 s9 _ hSt9.inv.cfg_eq hNoExp9
    (fun a => (hQ9 a).1) (fun a hNe => ?_)
  have hO := (fin2_eq_or_eq_other t2 a).resolve_left hNe
  subst hO
  have h1 := abs_le.mp (hQ9 t2).2; have h2 := abs_le.mp (hQ9 (otherFin2 t2)).2
  have hSumSub : ∑ k ∈ Finset.range 8,
        (numerical32 (getB32 s9.memHead.wMem ((otherFin2 t2).val * 16 + 2 * k)) -
          numerical32 (getB32 s9.memHead.wMem (t2.val * 16 + 2 * k))) *
        numerical32 (getB32 fwd9.2.2 (2 * k)) =
      (∑ k ∈ Finset.range 8,
        numerical32 (getB32 s9.memHead.wMem ((otherFin2 t2).val * 16 + 2 * k)) *
          numerical32 (getB32 fwd9.2.2 (2 * k))) -
      (∑ k ∈ Finset.range 8,
        numerical32 (getB32 s9.memHead.wMem (t2.val * 16 + 2 * k)) *
          numerical32 (getB32 fwd9.2.2 (2 * k))) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hSumSub] at hMemAdv
  refine ⟨?_, (hQ9Abs t2).trans (by norm_num), (hQ9Abs (otherFin2 t2)).trans (by norm_num)⟩
  change 1 / 1000 ≤
    numerical32 (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s9 obs9
      fwdB9.1 fwd9.2.2).val t2.val) -
    numerical32 (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s9 obs9
      fwdB9.1 fwd9.2.2).val (otherFin2 t2).val)
  cases hS : same
  · have hG := hSt9.wBiasGap.2 hS
    have hT2O : t2 = otherFin2 a2 := by dsimp only [t2]; rw [hS]; rfl
    simp only [hS, Bool.false_eq_true, ↓reduceIte] at hMemAdv
    rw [hT2O] at h1 h2 hMemAdv ⊢; rw [otherFin2_other] at h2 hMemAdv ⊢
    dsimp only [a2] at h1 h2 hMemAdv ⊢
    linarith only [hG, h1.1, h2.2, hMemAdv]
  · have hG := hSt9.wBiasGap.1 hS
    have hT2A : t2 = a2 := by dsimp only [t2]; rw [hS]; rfl
    simp only [hS, ↓reduceIte] at hMemAdv
    rw [hT2A] at h1 h2 hMemAdv ⊢
    dsimp only [a2] at h1 h2 hMemAdv ⊢
    linarith only [hG, h1.1, h2.2, hMemAdv]

end AcornVerif.V2.CsluStreamRegimeShift
