module

public import AcornVerif.V2.CsluZeroObsPart2
public import AcornVerif.V2.CsluRegimeShiftPart1
public import AcornVerif.V2.CsluRegimeShiftPart2a

@[expose] public section

namespace AcornVerif.V2.CsluRegimeShift

open Acorn Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap Acorn.Cslu
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs

private theorem cslu_rs_step2 {seed : UInt64} {a0 : Fin 2} {hit1 : Bool}
    {s2 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr2 : Acorn.Cslu.CsluPrevRecord 2}
    (hNo2 : seedExploresAt 2 csluSeedToRng seed = false)
    (hSt2 : RsCsluState2 seed a0 hit1 s2 pr2) :
    let pAll0 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
    let r3 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s2 pAll0
    r3.1 = (if hit1 then a0 else otherFin2 a0) ∧
    ∃ pr3, RsCsluState3 seed a0 hit1 r3.2 pr3 := by
  dsimp only
  let pAll0 : PolyPercept binaryProbeWireInterface.iface :=
    csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  have hF0 := csluInit_fields binaryProbeWireInterface seed
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  have hInv0 : CsluZeroObsInv binaryProbeWireInterface s0 := hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hInv2 := hSt2.inv
  have hCnt2 := hSt2.stepCnt
  have hRng2 := hSt2.rng
  have hSig2 := hSt2.sigmaR
  have hPr2Eq := hSt2.prev
  have hPr2A := hSt2.prAct
  have hPr2Q0 := hSt2.prQ0
  have hPr2H := hSt2.prPrevH
  have hWBias2A0 := hSt2.wBiasA0
  have hWBias2A1 := hSt2.wBiasA1
  have hBBias2A0 := hSt2.bBiasA0
  have hBBias2A1 := hSt2.bBiasA1
  have hHBias2A1 := hSt2.hBiasA1
  have hWMem2Eq := hSt2.wMemEq
  have hBMem2 := hSt2.betaMem
  have hBg2Eq := hSt2.bgEq
  have hBv2B := hSt2.bvB
  have hBv2Sign := hSt2.bvSign
  have hHCur2Z := hSt2.hCurZ
  have hEBgSz2 := hSt2.eBgSz
  have hEBvSz2 := hSt2.eBvSz
  have hEBg2 := hSt2.eBg
  have hEBv2 := hSt2.eBv
  have hVBv2 := hSt2.vBv
  have hBig1 := hSt2.big1
  generalize hR3Def : Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s2 pAll0 = r3
  have hR3Eq : r3 = Acorn.Cslu.csluStep binaryProbeWireInterface s2 pAll0 :=
    hR3Def.symm.trans (csluWireFactory_step_eq binaryProbeWireInterface s2 pAll0)
  set s3 := r3.2
  have hBias2All : ∀ a : Fin 2, (getB32 s2.head.wBias a.val).Finite ∧
      |numerical32 (getB32 s2.head.wBias a.val)| ≤ 10 := fun a => by
    rcases fin2_eq_or_eq_other a0 a with rfl | rfl
    · refine ⟨hWBias2A0.1, ?_⟩
      have h1 := abs_le.mp hWBias2A0.2
      cases hit1 <;> (simp only [Bool.false_eq_true,
        ↓reduceIte] at h1; rw [abs_le]; constructor <;> linarith only [h1.1, h1.2])
    · rw [hWBias2A1]; exact ⟨zero32_finite, by rw [zero32_val, abs_zero]; norm_num⟩
  have hS2Step := csluStep_zeroObs_inv binaryProbeWireInterface s2 pAll0 hInv2
    (by rw [hCnt2]; decide) (binaryProbePercept_empty_obs pAll0).1
    (binaryProbePercept_empty_obs pAll0).2
    (fun a => ⟨(hBias2All a).1, (hBias2All a).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hBv2B i hi).1, (hBv2B i hi).2.trans (by norm_num)⟩)
  have hS2Mem := csluStep_zeroObs_mem_eq binaryProbeWireInterface s2 pAll0 hInv2
    (by rw [hCnt2]; decide) (binaryProbePercept_empty_obs pAll0).1
    (binaryProbePercept_empty_obs pAll0).2
  rw [← hR3Eq] at hS2Step hS2Mem
  have hRec2 := recForward_zeroObs s2.cfg s2.mem _ (by rw [hInv2.cfg_eq]; rfl) hS2Mem.1
    hInv2.bv_odd_zero hInv2.hCur_odd_zero
  set obs2 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s2.cfg)
    s2.cfg.baseCfg pAll0.obs).val
  set fwd2 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s2.cfg s2.mem obs2).val
  have hFwd2 : ∀ i, i < 16 → i % 2 = 0 →
      (getB32 fwd2.1 i).Finite ∧
      numerical32 (getB32 fwd2.1 i) = g0Val i ∧
      (getB32 fwd2.2.1 i).Finite ∧
      |numerical32 (getB32 fwd2.2.1 i)| ≤ 505 / 10000 ∧
      -(1 / 1000000) ≤ s0Sign a0 hit1 s0.memHead.wMem i * numerical32 (getB32 fwd2.2.1 i) ∧
      (getB32 fwd2.2.2 i).Finite ∧
      |numerical32 (getB32 fwd2.2.2 i)| ≤ (51 / 1000) * initGateUpper i ∧
      -(1 / 100000) ≤ s0Sign a0 hit1 s0.memHead.wMem i * numerical32 (getB32 fwd2.2.2 i) := by
    intro i hi hEv
    obtain ⟨hg, hv, hh⟩ := hRec2.1 i hi
    have hBg2i := hBg2Eq i hi
    have hGEq : numerical32 (getB32 fwd2.1 i) = g0Val i := by
      rw [hg, admit32_of_finite _ hBg2i.1]
      have hG0F := (initBgForUnit_finite_bounds i hi).1
      have h1 := unitAct32_props (getB32 s2.mem.params.bg i)
      have h2 := unitAct32_props (Acorn.Cslu.initBgForUnit i)
      have hEqBg : getB32 s2.mem.params.bg i = Acorn.Cslu.initBgForUnit i ∨
          (getB32 s2.mem.params.bg i = ⟨0x80000000⟩ ∧ Acorn.Cslu.initBgForUnit i = .zero) := by
        have hBits : numerical32 (getB32 s2.mem.params.bg i) =
            numerical32 (Acorn.Cslu.initBgForUnit i) := hBg2i.2
        by_cases hZ : numerical32 (Acorn.Cslu.initBgForUnit i) = 0
        · have hA := zero_or_negZero_of_numerical_eq_zero _ hBg2i.1 (hBits.trans hZ)
          have hB := zero_or_negZero_of_numerical_eq_zero _ hG0F hZ
          have hNoNZ : Acorn.Cslu.initBgForUnit i ≠ ⟨0x80000000⟩ := by
            have hC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨ i / 2 = 4 ∨
                i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
            unfold Acorn.Cslu.initBgForUnit
            rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
          have hB0 : Acorn.Cslu.initBgForUnit i = .zero := hB.resolve_right hNoNZ
          rcases hA with h | h
          · left; exact h.trans hB0.symm
          · right; exact ⟨h, hB0⟩
        · left
          have hNe : ¬ (getB32 s2.mem.params.bg i).less (Acorn.Cslu.initBgForUnit i) = true ∧
              ¬ (Acorn.Cslu.initBgForUnit i).less (getB32 s2.mem.params.bg i) = true := by
            rw [numerical32_less _ _ hBg2i.1 hG0F, numerical32_less _ _ hG0F hBg2i.1, hBits]
            simp
          exact eq_of_numerical32_eq_ne_zero _ _ hBg2i.1 hG0F hBits hZ
      rcases hEqBg with hE | ⟨hE1, hE2⟩
      · rw [hE]; rfl
      · rw [hE1]; unfold g0Val; rw [hE2]
        exact congrArg numerical32 unitAct32_gate_negZero_eq_zero
    have hGF : (getB32 fwd2.1 i).Finite := by rw [hg]; exact (unitAct32_props _).1
    have hVF : (getB32 fwd2.2.1 i).Finite := by rw [hv]; exact (unitAct32_props _).2.2.2.1
    have hVPos : |numerical32 (getB32 fwd2.2.1 i)| ≤ 505 / 10000 := by
      rw [hv, admit32_of_finite _ (hBv2B i hi).1]
      have hUp := unitAct32_value_sign_upper 1 (Or.inl rfl) (getB32 s2.mem.params.bv i)
        (hBv2B i hi).1 (B := 502 / 10000) (by norm_num)
        (by rw [one_mul]; exact (abs_le.mp (hBv2B i hi).2).2)
      have hDn := unitAct32_value_sign_upper (-1) (Or.inr rfl) (getB32 s2.mem.params.bv i)
        (hBv2B i hi).1 (B := 502 / 10000) (by norm_num)
        (by linarith only [(abs_le.mp (hBv2B i hi).2).1])
      rw [abs_le]; constructor <;> linarith only [hUp, hDn]
    have hVSgn : -(1 / 1000000) ≤
        s0Sign a0 hit1 s0.memHead.wMem i * numerical32 (getB32 fwd2.2.1 i) := by
      rw [hv, admit32_of_finite _ (hBv2B i hi).1]
      have hNeg := unitAct32_value_sign_upper (-s0Sign a0 hit1 s0.memHead.wMem i)
        (by rcases s0Sign_cases a0 hit1 s0.memHead.wMem i with h | h <;> rw [h] <;> simp)
        (getB32 s2.mem.params.bv i) (hBv2B i hi).1 (B := 0) le_rfl
        (by linarith only [hBv2Sign i hi hEv])
      linarith only [hNeg]
    have hHF : (getB32 fwd2.2.2 i).Finite := hRec2.2.1 i
    have hStep2 := (csluStep32_props (getB32 s2.mem.dyn.hCur i) (getB32 fwd2.1 i)
      (getB32 fwd2.2.1 i)).2.1 (hHCur2Z i hi).1 hGF hVF
      (by rw [(hHCur2Z i hi).2]; norm_num) (by rw [(hHCur2Z i hi).2]; norm_num)
      (by rw [hGEq]; linarith only [(g0Val_bounds i hi hEv).1])
      (by rw [hGEq]; linarith only [(g0Val_bounds i hi hEv).2.2])
      (by linarith only [(abs_le.mp hVPos).1]) (by linarith only [(abs_le.mp hVPos).2])
    have hH2E := abs_le.mp hStep2.2.2
    rw [← hg, ← hv] at hh
    rw [← hh, (hHCur2Z i hi).2, Rat.cast_zero, mul_zero, zero_add, hGEq] at hH2E
    have hG0 := g0Val_bounds i hi hEv
    have hHAbs : |numerical32 (getB32 fwd2.2.2 i)| ≤ (51 / 1000) * initGateUpper i := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have hV' := abs_le.mp (cast_abs_le_real hVPos); push_cast at hV'
      have hG1 : ((7 / 1000 : ℚ) : ℝ) ≤ (g0Val i : ℝ) := Rat.cast_le.mpr hG0.1
      push_cast at hG1
      have hG2 : (g0Val i : ℝ) ≤ (initGateUpper i : ℝ) := Rat.cast_le.mpr hG0.2.1
      rw [abs_le]; constructor <;> nlinarith only [hH2E.1, hH2E.2, hV'.1, hV'.2, hG1, hG2]
    have hHSgn : -(1 / 100000) ≤
        s0Sign a0 hit1 s0.memHead.wMem i * numerical32 (getB32 fwd2.2.2 i) := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have hG1 : ((0 : ℚ) : ℝ) ≤ (g0Val i : ℝ) :=
        Rat.cast_le.mpr (by linarith only [hG0.1] : (0 : ℚ) ≤ g0Val i)
      push_cast at hG1
      have hG2 : (g0Val i : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hG0.2.2
      push_cast at hG2
      have hVS : ((-(1 / 1000000) : ℚ) : ℝ) ≤
          ((s0Sign a0 hit1 s0.memHead.wMem i * numerical32 (getB32 fwd2.2.1 i) : ℚ) : ℝ) :=
        Rat.cast_le.mpr hVSgn
      push_cast at hVS
      rcases s0Sign_cases a0 hit1 s0.memHead.wMem i with hS | hS <;>
        (rw [hS] at hVS ⊢; push_cast at hVS ⊢; nlinarith only [hH2E.1, hH2E.2, hG1, hG2, hVS])
    exact ⟨hGF, hGEq, hVF, hVPos, hVSgn, hHF, hHAbs, hHSgn⟩
  have hQ2B : ∀ a : Fin 2, (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s2
      obs2 (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2 fwd2.2.2).val.1
      fwd2.2.2).val a.val).Finite ∧
      |numerical32 (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2 fwd2.2.2).val.1
        fwd2.2.2).val a.val) - numerical32 (getB32 s2.head.wBias a.val)| ≤ 53 / 10000 := fun
          a => by
    have hQ := cslu_rs_q_abs_le hInv2
      (fun j => by rw [hS2Mem.1 j]; exact isZero32_zero)
      (forwardBankCslu_zeroObs s2 obs2 fwd2.2.2 hInv2 hS2Mem.1 hRec2.2.1 hRec2.2.2).1
      hBias2All (M := 885 / 10000) (H := 51 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
      (fun idx => by
        rw [hWMem2Eq idx]
        by_cases hLt : idx < 32
        · by_cases hEv : (idx % 16) % 2 = 0
          · have hIdx : idx = (idx / 16) * 16 + (idx % 16) := by omega
            have hA : idx / 16 = 0 ∨ idx / 16 = 1 := by omega
            have hI := hInitW (idx % 16) (by omega) hEv
            rcases hA with h0 | h1
            · rw [show idx = idx % 16 by omega]; exact hI.2.2.1
            · rw [show idx = 16 + idx % 16 by omega]; exact hI.2.2.2.1
          · have hZ := hInv0.wMem_odd_zero (idx / 16) (idx % 16) (by omega) (by omega)
            rw [show idx = (idx / 16) * 16 + (idx % 16) by omega, hZ.2, abs_zero]; norm_num
        · unfold getB32
          rw [dite_eq_right (by rw [hInv0.wMem_size]; exact hLt), zero32_val, abs_zero]
          norm_num)
      (fun i hi => by
        by_cases hEv : i % 2 = 0
        · exact ⟨(hFwd2 i hi hEv).2.2.2.2.2.1,
            (hFwd2 i hi hEv).2.2.2.2.2.2.1.trans (by
              have hG := initGateUpper_le_half i hi; linarith only [hG])⟩
        · exact ⟨(hRec2.2.2 i (by omega)).1, by
            rw [(hRec2.2.2 i (by omega)).2, abs_zero]; norm_num⟩)
      (fun i _ hO => hRec2.2.2 i hO)
      (fun i hi hEv => (hFwd2 i hi hEv).2.2.2.2.2.2.1) a
    exact ⟨hQ.1, hQ.2.trans (by norm_num)⟩
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  have hNoExp2 := noExp_of_seedExploresAt_cslu s2 hInv2.cfg_eq hRng2 hNo2
  have hAct2 : r3.1 = a2 := by
    refine hS2Step.1.trans (select_unique_arm_cslu binaryProbeWireInterface rfl a2 s2 _
      hInv2.cfg_eq hNoExp2 (fun a => (hQ2B a).1) (fun a hNe => ?_))
    have hEqO : a = otherFin2 a2 := (fin2_eq_or_eq_other a2 a).resolve_left hNe
    subst hEqO
    have hQA0 := abs_le.mp (hQ2B a0).2; have hQA1 := abs_le.mp (hQ2B (otherFin2 a0)).2
    have hWA0 := abs_le.mp hWBias2A0.2
    rw [hWBias2A1, zero32_val, sub_zero] at hQA1
    cases hH : hit1 <;> simp only [a2, hH, Bool.false_eq_true, ↓reduceIte,
      otherFin2_other] at hWA0 ⊢
    · exact ⟨by linarith only [hQA0.2, hQA1.1, hWA0.2],
        by rw [abs_le]; constructor <;> linarith only [hQA1.1, hQA1.2],
        by rw [abs_le]; constructor <;> linarith only [hQA0.1, hQA0.2, hWA0.1, hWA0.2]⟩
    · exact ⟨by linarith only [hQA0.1, hQA1.2, hWA0.1],
        by rw [abs_le]; constructor <;> linarith only [hQA0.1, hQA0.2, hWA0.1, hWA0.2],
        by rw [abs_le]; constructor <;> linarith only [hQA1.1, hQA1.2]⟩
  have hSel2 : (selectActionRawCosted defaultR2A2CapOps s2.cfg.baseCfg _ pAll0.available
      s2.actRng).val.1 = a2 := hS2Step.1.symm.trans hAct2
  have hS2Learn := hS2Step.2.2.2.2.2.2.2 pr2 hPr2Eq
  have hBias2B := r2a2BiasScalarStep_from_one_bounds binaryProbeWireInterface
    .zero r2a2BetaBiasInitConst .zero (getB32 s2.head.vBias (otherFin2 a0).val) .zero
    (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2
      (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2 fwd2.2.2).val.1
      fwd2.2.2).val a2.val)
    pr2.base.qVal zero32_finite (by rw [zero32_val, abs_zero]; norm_num)
    (by decide) (by rw [bBias_init_val]; norm_num) bBias_init_le_max (Or.inl rfl)
    (hQ2B a2).1 (by
      have h1 := abs_le.mp (hQ2B a2).2
      have hW2 : |numerical32 (getB32 s2.head.wBias a2.val)| ≤ 1 := by
        cases hH : hit1 <;> simp only [a2, hH, Bool.false_eq_true, ↓reduceIte]
        · rw [hWBias2A1, zero32_val, abs_zero]; norm_num
        · have hA := abs_le.mp hWBias2A0.2
          simp only [hH, ↓reduceIte] at hA; rw [abs_le]; constructor <;> linarith only [hA.1, hA.2]
      have h2 := abs_le.mp hW2
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2])
    hPr2Q0.1 (by rw [hPr2Q0.2, abs_zero]; norm_num)
    (dLo := 0) (dHi := 0) (by norm_num) (by norm_num) (by linarith only []) (by linarith only [])
  have hB2Eq : r2a2BiasScalarStep s2.sigmaR (getB32 s2.head.wBias pr2.base.action.val)
      (getB32 s2.head.betaBias pr2.base.action.val) (getB32 s2.head.hBias pr2.base.action.val)
      (getB32 s2.head.vBias pr2.base.action.val) pAll0.reward
      (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2 fwd2.2.2).val.1
        fwd2.2.2).val
        (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps s2.cfg.baseCfg
          (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2
            (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2 fwd2.2.2).val.1
            fwd2.2.2).val pAll0.available s2.actRng).val.1.val)
      pr2.base.qVal =
      r2a2BiasScalarStep Binary32.one .zero r2a2BetaBiasInitConst .zero
        (getB32 s2.head.vBias (otherFin2 a0).val) .zero
        (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2
          (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2 fwd2.2.2).val.1
          fwd2.2.2).val a2.val) pr2.base.qVal := by
    rw [hSig2, hPr2A, hWBias2A1, hBBias2A1, hHBias2A1, hSel2]; rfl
  set td2 := (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
    ((applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s2.cfg) s2.cfg.baseCfg
        s2.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps pAll0.reward)).2.add
      ((s2.cfg.baseCfg.gamma.mul (getB32 (Acorn.Cslu.evalQValuesCsluCosted
          Acorn.Cslu.defaultCsluOps s2 obs2
          (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2 fwd2.2.2).val.1
          fwd2.2.2).val
          (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps s2.cfg.baseCfg
            (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2
              (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2 fwd2.2.2).val.1
              fwd2.2.2).val pAll0.available s2.actRng).val.1.val)).sub pr2.base.qVal))).project
    Acorn.Cslu.defaultTdClip
  have hS2MemL := csluStep_zeroObs_mem_cfg s2 pAll0 hInv2 (by rw [hCnt2]; decide)
    (binaryProbePercept_empty_obs pAll0).1 (binaryProbePercept_empty_obs pAll0).2 pr2 hPr2Eq
    s3 obs2 fwd2 td2 (congrArg Prod.snd hR3Def) rfl rfl rfl
  have hTd2Val : td2 = (admit32 (Binary32.zero.add ((defaultGamma.mul
      (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s2 obs2 fwd2.2.2).val.1
        fwd2.2.2).val a2.val)).sub pr2.base.qVal))).project ⟨0x43800000⟩ := by
    have hRn2 : applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s2.cfg)
        s2.cfg.baseCfg s2.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps pAll0.reward) =
        (Binary32.one, .zero) := by
      rw [hInv2.cfg_eq, hSig2]
      exact applyRewNorm_from_one binaryProbeWireInterface .zero (Or.inl rfl)
    have hG2 : s2.cfg.baseCfg.gamma = defaultGamma := by rw [hInv2.cfg_eq]; rfl
    dsimp only [td2]; rw [hRn2, hG2, hSel2]; rfl
  have hTd2F : td2.Finite := by rw [hTd2Val]; exact hBias2B.2.1
  have hTd2Bnd : (hit1 = true → 54 / 1000 ≤ numerical32 td2 ∧ numerical32 td2 ≤ 65 / 1000) ∧
      (hit1 = false → |numerical32 td2| ≤ 52 / 10000) := by
    have h1 := abs_le.mp hBias2B.2.2.1
    rw [← hTd2Val, zero32_val, zero_add, hPr2Q0.2, sub_zero] at h1
    have hQA0 := abs_le.mp (hQ2B a0).2; have hQA1 := abs_le.mp (hQ2B (otherFin2 a0)).2
    have hWA0 := abs_le.mp hWBias2A0.2
    rw [hWBias2A1, zero32_val, sub_zero] at hQA1
    constructor
    · intro hH; subst hH
      simp only [a2, ↓reduceIte] at h1 hWA0
      constructor <;> linarith only [h1.1, h1.2, hQA0.1, hQA0.2, hWA0.1, hWA0.2]
    · intro hH; subst hH
      simp only [a2, Bool.false_eq_true, ↓reduceIte] at h1
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, hQA1.1, hQA1.2]
  have hTd2Abs : |numerical32 td2| ≤ 2 := by
    cases hH : hit1
    · exact (hTd2Bnd.2 hH).trans (by norm_num)
    · have h1 := hTd2Bnd.1 hH; rw [abs_le]; constructor <;> linarith only [h1.1, h1.2]
  have hOth2 := hS2Learn.2.2.2.2.2.1 a0 (by rw [hPr2A]; exact (otherFin2_ne a0).symm)
  have hWBias3A1 : (getB32 s3.head.wBias (otherFin2 a0).val).Finite ∧
      (hit1 = true → 33 / 10000 ≤ numerical32 (getB32 s3.head.wBias (otherFin2 a0).val) ∧
        numerical32 (getB32 s3.head.wBias (otherFin2 a0).val) ≤ 45 / 10000) ∧
      (hit1 = false → |numerical32 (getB32 s3.head.wBias (otherFin2 a0).val)| ≤ 4 / 10000) := by
    rw [← hPr2A, hS2Learn.2.1, hB2Eq]
    obtain ⟨effA, _, hEff0, _, hWE⟩ := hBias2B.2.2.2.2.2.2.2.2.2.2
    have hE0 := hEff0 rfl (by rw [bBias_init_val]; norm_num)
    simp only [zero_div, add_zero, sub_zero, inv_one, one_pow, mul_one] at hE0
    rw [zero32_val, zero_add, ← hTd2Val] at hWE
    have h1 := abs_le.mp hWE
    refine ⟨hBias2B.2.2.2.1, fun hH => ?_, fun hH => ?_⟩
    · have hT := hTd2Bnd.1 hH
      constructor <;> nlinarith only [hE0.1, hE0.2, h1.1, h1.2, hT.1, hT.2]
    · have hT := abs_le.mp (hTd2Bnd.2 hH)
      rw [abs_le]; constructor <;> nlinarith only [hE0.1, hE0.2, h1.1, h1.2, hT.1, hT.2]
  have hBBias3A1 : (getB32 s3.head.betaBias (otherFin2 a0).val).Finite ∧
      numerical32 (getB32 s3.head.betaBias (otherFin2 a0).val) =
        numerical32 r2a2BetaBiasInitConst := by
    rw [← hPr2A, hS2Learn.2.2.1, hB2Eq]
    exact ⟨hBias2B.2.2.2.2.1, hBias2B.2.2.2.2.2.2.2.2.1 rfl (by rw [bBias_init_val]; norm_num)⟩
  have hWMem3Eq : ∀ idx, numerical32 (getB32 s3.memHead.wMem idx) =
      numerical32 (getB32 s0.memHead.wMem idx) := fun idx => by
    have h1 := hS2Learn.2.2.2.2.2.2.1 (fun i hi => by
      rw [hPr2H]
      exact hHCur2Z i hi) idx
    exact h1.2.trans (hWMem2Eq idx)
  obtain ⟨hBMem3, hBg3, hBv3, hEBg3, hEBv3, hEBgSz3, hEBvSz3, hVBv3, hBig3⟩ :=
    cslu_rs_step2_mem hSt2 hS2Mem.1 hTd2F hTd2Bnd hS2MemL hS2Learn.2.2.2.2.2.2.2.1 hFwd2
  obtain ⟨pr3, hPr3Eq, hPr3Act, hPr3Q, hPr3H⟩ := hS2Step.2.2.2.2.2.1
  refine ⟨hAct2, pr3,
    { inv := hS2Step.2.1
      stepCnt := by rw [hS2Step.2.2.2.1, hCnt2]
      rng := by rw [hS2Step.2.2.1, hRng2, ← Rng.advance_add]
      sigmaR := by rw [hS2Learn.1, hB2Eq]; exact hBias2B.1
      prev := hPr3Eq
      prAct := hPr3Act.trans hSel2
      prPrevH := hPr3H.trans hS2Step.2.2.2.2.1.symm
      wBiasA0F := by rw [hOth2.1]; exact hWBias2A0.1
      wBiasA0V := by rw [hOth2.1]; exact hWBias2A0.2
      wBiasA1F := hWBias3A1.1
      wBiasA1V := hWBias3A1.2
      bBiasA0F := by rw [hOth2.2.1]; exact hBBias2A0.1
      bBiasA0V := by rw [hOth2.2.1]; exact hBBias2A0.2
      bBiasA1F := hBBias3A1.1
      bBiasA1V := hBBias3A1.2
      prQValF := by rw [hPr3Q, hSel2]; exact (hQ2B a2).1
      prQValV := by
        rw [hPr3Q, hSel2]
        have hQ := abs_le.mp (hQ2B a2).2
        cases hH : hit1 <;> simp only [a2, hH, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
        · have hW3 := abs_le.mp (hWBias3A1.2.2 hH)
          rw [hWBias2A1, zero32_val, sub_zero] at hQ
          rw [abs_le]; constructor <;> linarith only [hQ.1, hQ.2, hW3.1, hW3.2]
        · rw [hOth2.1]; rw [abs_le]; constructor <;> linarith only [hQ.1, hQ.2]
      wMemEq := hWMem3Eq
      betaMem := hBMem3
      bg := hBg3
      bv := hBv3
      hCur := fun i hi hEv => by
        rw [hS2Step.2.2.2.2.1]
        exact ⟨(hFwd2 i hi hEv).2.2.2.2.2.1, (hFwd2 i hi hEv).2.2.2.2.2.2.1,
          (hFwd2 i hi hEv).2.2.2.2.2.2.2⟩
      eBg := hEBg3
      eBgSz := hEBgSz3
      eBvSz := hEBvSz3
      eBv := hEBv3
      vBv := hVBv3
      bigW0 := hBig3 }⟩

theorem cslu_rs_step_0_to_3 (seed : UInt64)
    (hNo2 : seedExploresAt 2 csluSeedToRng seed = false) (hit1 : Bool) :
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
    r2.1 = otherFin2 a0 ∧
    r3.1 = (if hit1 then a0 else otherFin2 a0) ∧
    ∃ pr3, RsCsluState3 seed a0 hit1 r3.2 pr3 := by
  obtain ⟨hA1, pr2, hSt2⟩ := cslu_rs_step_0_to_2 seed hit1
  obtain ⟨hA2, pr3, hSt3⟩ := cslu_rs_step2 hNo2 hSt2
  exact ⟨hA1, hA2, pr3, hSt3⟩


end AcornVerif.V2.CsluRegimeShift
