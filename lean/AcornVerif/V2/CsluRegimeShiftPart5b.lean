module

public import AcornVerif.V2.CsluRegimeShiftPart3
public import AcornVerif.V2.CsluRegimeShiftPart4
public import AcornVerif.V2.CsluRegimeShiftPart5a1
public import AcornVerif.V2.CsluRegimeShiftPart5a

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

theorem cslu_rs_step5 {seed : UInt64} {a0 : Fin 2} {hit1 same : Bool}
    {s5 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr5 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt5 : RsCsluState5 seed a0 hit1 same s5 pr5) :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let p5 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 a2) Binary32.zero
    let r6 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s5 p5
    r6.1 = a2 ∧ ∃ pr6, RsCsluState6 seed a0 hit1 same r6.2 pr6 := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  have hF0 := csluInit_fields binaryProbeWireInterface seed
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  let p5 : PolyPercept binaryProbeWireInterface.iface :=
    csluRegimeShiftPercept (singletonMask2 a2) Binary32.zero
  generalize hR6Def : Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s5 p5 = r6
  have hR6Eq : r6 = Acorn.Cslu.csluStep binaryProbeWireInterface s5 p5 :=
    hR6Def.symm.trans (csluWireFactory_step_eq binaryProbeWireInterface s5 p5)
  set s6 := r6.2
  have hBias5All : ∀ a : Fin 2, (getB32 s5.head.wBias a.val).Finite ∧
      |numerical32 (getB32 s5.head.wBias a.val)| ≤ 10 := fun a => by
    rcases fin2_eq_or_eq_other a2 a with rfl | rfl
    · refine ⟨hSt5.wBiasA2F, ?_⟩
      cases hS : same <;> cases hH : hit1
      · have h1 := hSt5.wBiasA2B.2.2.2 hS hH; rw [abs_le]; constructor <;> linarith
      · have h1 := hSt5.wBiasA2B.2.2.1 hS hH; rw [abs_le]; constructor <;> linarith
      · have h1 := hSt5.wBiasA2B.2.1 hS hH; rw [abs_le]; constructor <;> linarith
      · have h1 := hSt5.wBiasA2B.1 hS hH; rw [abs_le]; constructor <;> linarith
    · refine ⟨hSt5.wBiasOthF, ?_⟩
      cases hH : hit1
      · have h1 := abs_le.mp (hSt5.wBiasOthB.2 hH); rw [abs_le]; constructor <;> linarith
      · have h1 := hSt5.wBiasOthB.1 hH; rw [abs_le]; constructor <;> linarith
  have hS5Step := csluStep_zeroObs_inv binaryProbeWireInterface s5 p5 hSt5.inv
    (by rw [hSt5.stepCnt]; decide) (binaryProbePercept_empty_obs p5).1
    (binaryProbePercept_empty_obs p5).2
    (fun a => ⟨(hBias5All a).1, (hBias5All a).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hSt5.bv i hi).1, (hSt5.bv i hi).2.trans (by norm_num)⟩)
  have hS5Mem := csluStep_zeroObs_mem_eq binaryProbeWireInterface s5 p5 hSt5.inv
    (by rw [hSt5.stepCnt]; decide) (binaryProbePercept_empty_obs p5).1
    (binaryProbePercept_empty_obs p5).2
  rw [← hR6Eq] at hS5Step hS5Mem
  have hAct5 : r6.1 = a2 :=
    hS5Step.1.trans (select_singleton2_bin s5.cfg.baseCfg _ a2 s5.actRng)
  have hSel5 : (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps
      s5.cfg.baseCfg _ p5.available s5.actRng).val.1 = a2 := hS5Step.1.symm.trans hAct5
  have hRec5 := recForward_zeroObs s5.cfg s5.mem _ (by rw [hSt5.inv.cfg_eq]; rfl) hS5Mem.1
    hSt5.inv.bv_odd_zero hSt5.inv.hCur_odd_zero
  set obs5 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s5.cfg)
    s5.cfg.baseCfg p5.obs).val
  set fwd5 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s5.cfg s5.mem obs5).val
  have hFwd5 := cslu_rs_step5_fwd hSt5 obs5 hS5Mem.1
  dsimp only at hFwd5
  have hWMem5B : ∀ idx, |numerical32 (getB32 s5.memHead.wMem idx)| ≤ 915 / 10000 := fun idx => by
    by_cases hLt : idx < 32
    · by_cases hEv : (idx % 16) % 2 = 0
      · let aIdx : Fin 2 := ⟨idx / 16, by omega⟩
        rw [show idx = aIdx.val * 16 + (idx % 16) by dsimp only [aIdx]; omega]
        have hW0 := hInitW (idx % 16) (by omega) hEv
        have hW0B : |numerical32 (getB32 wMem0 (aIdx.val * 16 + (idx % 16)))| ≤ 885 / 10000 := by
          have hC : aIdx.val = 0 ∨ aIdx.val = 1 := by omega
          rcases hC with h0 | h1 <;> [rw [h0]; rw [h1]]
          · simpa using hW0.2.2.1
          · simpa using hW0.2.2.2.1
        rcases fin2_eq_or_eq_other a2 aIdx with hA | hA
        · rw [hA] at hW0B ⊢
          have hD := abs_le.mp (hSt5.wMemA2 (idx % 16) (by omega) hEv)
          have hIU : initGateUpper (idx % 16) ≤ 1 / 2 := by
            have hC : (idx % 16) / 2 = 0 ∨ (idx % 16) / 2 = 1 ∨ (idx % 16) / 2 = 2 ∨
                (idx % 16) / 2 = 3 ∨ (idx % 16) / 2 = 4 ∨ (idx % 16) / 2 = 5 ∨
                (idx % 16) / 2 = 6 ∨ (idx % 16) / 2 = 7 := by omega
            unfold initGateUpper
            rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
          have hB0 := abs_le.mp hW0B; rw [abs_le]; constructor <;> linarith
        · rw [hA] at hW0B ⊢; rw [hSt5.wMemOth (idx % 16) (by omega)]; exact hW0B.trans (by norm_num)
      · have hZ := hSt5.inv.wMem_odd_zero (idx / 16) (idx % 16) (by omega) (by omega)
        rw [show idx = (idx / 16) * 16 + (idx % 16) by omega, hZ.2, abs_zero]; norm_num
    · unfold getB32
      rw [dite_eq_right (by rw [hSt5.inv.wMem_size]; exact hLt), zero32_val, abs_zero]
      norm_num
  have hQ5Eval := evalQValuesCslu_zeroObs2_approx s5 obs5
    (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5 fwd5.2.2).val.1
    fwd5.2.2 hSt5.inv
    (fun j => by dsimp only [obs5]; rw [hS5Mem.1 j]; exact isZero32_zero)
    (forwardBankCslu_zeroObs s5 obs5 fwd5.2.2 hSt5.inv hS5Mem.1 hRec5.2.1 hRec5.2.2).1
    hBias5All (fun idx => (hWMem5B idx).trans (by norm_num))
    (fun i hi => by
      by_cases hEv : i % 2 = 0
      · exact ⟨(hFwd5 i hi hEv).2.2.2.2.2.2.2.1,
        (hFwd5 i hi hEv).2.2.2.2.2.2.2.2.2.1.trans (by norm_num)⟩
      · have hZ : IsZero32 (getB32 fwd5.2.2 i) := hRec5.2.2 i (by omega)
        exact ⟨hZ.1, by rw [hZ.2, abs_zero]; norm_num⟩)
    (fun i _ hO => hRec5.2.2 i hO) a2
  have hQ5MemAbs : |∑ k ∈ Finset.range 8,
      numerical32 (getB32 s5.memHead.wMem (a2.val * 16 + 2 * k)) *
        numerical32 (getB32 fwd5.2.2 (2 * k))| ≤ 60 / 1000 := by
    calc |∑ k ∈ Finset.range 8, _|
        ≤ ∑ k ∈ Finset.range 8,
            |numerical32 (getB32 s5.memHead.wMem (a2.val * 16 + 2 * k)) *
              numerical32 (getB32 fwd5.2.2 (2 * k))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range 8, (915 / 10000) * ((570 / 1000) * initGateUpper (2 * k)) :=
          Finset.sum_le_sum fun k hk => by
            have hk8 := Finset.mem_range.mp hk; rw [abs_mul]
            exact mul_le_mul (hWMem5B _) (hFwd5 (2 * k) (by omega) (by omega)).2.2.2.2.2.2.2.2.1
              (abs_nonneg _) (by norm_num)
      _ = (915 / 10000) * (570 / 1000) * (145 / 128) := by
          have : ∀ k, (915 / 10000 : ℚ) * ((570 / 1000) * initGateUpper (2 * k)) =
              ((915 / 10000) * (570 / 1000)) * initGateUpper (2 * k) := fun _ => by ring
          simp_rw [this, ← Finset.mul_sum, sum_initGateUpper]
      _ ≤ 60 / 1000 := by norm_num
  have hS5Learn := hS5Step.2.2.2.2.2.2.2 pr5 hSt5.prev
  have hBias5B := r2a2BiasScalarStep_from_one_bounds binaryProbeWireInterface
    (getB32 s5.head.wBias a2.val) (getB32 s5.head.betaBias a2.val)
    (getB32 s5.head.hBias a2.val) (getB32 s5.head.vBias a2.val) .zero
    (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5
      (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5 fwd5.2.2).val.1
      fwd5.2.2).val a2.val)
    pr5.base.qVal (hBias5All a2).1 (hBias5All a2).2
    hSt5.bBiasA2F (by linarith [hSt5.bBiasA2B.1, bBias_init_val])
    (by
      have hM : (-253 / 100 : ℚ) ≤ numerical32 r2a2BetaBiasMaxConst := by
        have h1 : (⟨0xc021eb85⟩ : Binary32).less r2a2BetaBiasMaxConst = true := by decide
        have hF : (⟨0xc021eb85⟩ : Binary32).Finite := by decide
        have hV : (-253 / 100 : ℚ) ≤ numerical32 ⟨0xc021eb85⟩ := by
          change (-253 / 100 : ℚ) ≤ (-1 : ℚ) * 10611589 * (2 : ℚ) ^ (-22 : Int); norm_num
        rw [numerical32_less _ _ hF (by decide), decide_eq_true_eq] at h1; linarith
      linarith [hSt5.bBiasA2B.2, bBias_init_val, hM])
    (Or.inl rfl) hQ5Eval.1 (by
      have h1 := abs_le.mp hQ5Eval.2; have h2 := abs_le.mp hQ5MemAbs
      have h3 : |numerical32 (getB32 s5.head.wBias a2.val)| ≤ 1 := by
        cases hS : same <;> cases hH : hit1
        · have hB := hSt5.wBiasA2B.2.2.2 hS hH; rw [abs_le]; constructor <;> linarith
        · have hB := hSt5.wBiasA2B.2.2.1 hS hH; rw [abs_le]; constructor <;> linarith
        · have hB := hSt5.wBiasA2B.2.1 hS hH; rw [abs_le]; constructor <;> linarith
        · have hB := hSt5.wBiasA2B.1 hS hH; rw [abs_le]; constructor <;> linarith
      have h3' := abs_le.mp h3
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3'.1, h3'.2])
    hSt5.prQValF (hSt5.prQValAbs.trans (by norm_num))
    (dLo := -(182 / 1000)) (dHi := 182 / 1000) (by norm_num) (by norm_num)
    (by linarith [hSt5.bBiasA2B.1]) (by linarith [hSt5.bBiasA2B.2])
  set td5 := (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
    ((applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s5.cfg) s5.cfg.baseCfg
        s5.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p5.reward)).2.add
      ((s5.cfg.baseCfg.gamma.mul (getB32 (Acorn.Cslu.evalQValuesCsluCosted
          Acorn.Cslu.defaultCsluOps s5 obs5
          (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5 fwd5.2.2).val.1
          fwd5.2.2).val
          (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps s5.cfg.baseCfg
            (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5
              (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5 fwd5.2.2).val.1
              fwd5.2.2).val p5.available s5.actRng).val.1.val)).sub pr5.base.qVal))).project
    Acorn.Cslu.defaultTdClip
  have hS5MemL := csluStep_zeroObs_mem_cfg s5 p5 hSt5.inv (by rw [hSt5.stepCnt]; decide)
    (binaryProbePercept_empty_obs p5).1 (binaryProbePercept_empty_obs p5).2 pr5 hSt5.prev
    s6 obs5 fwd5 td5 (congrArg Prod.snd hR6Def) rfl rfl rfl
  have hTd5Val : td5 = (admit32 (Binary32.zero.add ((defaultGamma.mul
      (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5 fwd5.2.2).val.1
        fwd5.2.2).val a2.val)).sub pr5.base.qVal))).project ⟨0x43800000⟩ := by
    have hRn5 : applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s5.cfg)
        s5.cfg.baseCfg s5.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p5.reward) =
        (Binary32.one, .zero) := by
      rw [hSt5.inv.cfg_eq, hSt5.sigmaR]
      exact applyRewNorm_from_one binaryProbeWireInterface .zero (Or.inl rfl)
    have hActIdx : (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps s5.cfg.baseCfg
        (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5
          (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5 fwd5.2.2).val.1
          fwd5.2.2).val p5.available s5.actRng).val.1.val = a2.val := congrArg Fin.val hSel5
    have hG5 : s5.cfg.baseCfg.gamma = defaultGamma := by rw [hSt5.inv.cfg_eq]; rfl
    dsimp only [td5]; rw [hRn5, hActIdx, hG5]; rfl
  have hTd5F : td5.Finite := by rw [hTd5Val]; exact hBias5B.2.1
  have hTd5Bnd : (same = true → -(58 / 1000) ≤ numerical32 td5 ∧ numerical32 td5 ≤ 5 / 10) ∧
      (same = false → -(5 / 10) ≤ numerical32 td5 ∧ numerical32 td5 ≤ -(29 / 1000)) := by
    set q5v := numerical32 (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s5
      obs5 (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5 fwd5.2.2).val.1
      fwd5.2.2).val a2.val)
    set m5v := ∑ k ∈ Finset.range 8,
      numerical32 (getB32 s5.memHead.wMem (a2.val * 16 + 2 * k)) *
        numerical32 (getB32 fwd5.2.2 (2 * k))
    set w5v := numerical32 (getB32 s5.head.wBias a2.val)
    set t5v := numerical32 td5
    set p5v := numerical32 pr5.base.qVal
    have h1 : -(1 / 100000) ≤ t5v - (15938355 / 16777216 * q5v - p5v) ∧
        t5v - (15938355 / 16777216 * q5v - p5v) ≤ 1 / 100000 := by
      have h := abs_le.mp hBias5B.2.2.1; rwa [← hTd5Val, zero32_val, zero_add] at h
    have hQE : -(1 / 10000) ≤ q5v - (w5v + m5v) ∧ q5v - (w5v + m5v) ≤ 1 / 10000 :=
      abs_le.mp hQ5Eval.2
    have hQA : -(60 / 1000) ≤ m5v ∧ m5v ≤ 60 / 1000 := abs_le.mp hQ5MemAbs
    have hPrA : -(2 / 10) ≤ p5v ∧ p5v ≤ 2 / 10 := abs_le.mp hSt5.prQValAbs
    constructor
    · intro hS
      have hPr : p5v ≤ w5v - 16 / 1000 := hSt5.prQDiff.1 hS
      have hWB : 104 / 1000 ≤ w5v ∧ w5v ≤ 225 / 1000 := by
        cases hH : hit1
        · have := hSt5.wBiasA2B.2.1 hS hH; dsimp only [w5v, a2]
          simp only [hH, Bool.false_eq_true, ↓reduceIte] at this ⊢; constructor <;> linarith
        · have := hSt5.wBiasA2B.1 hS hH; dsimp only [w5v, a2]
          simp only [hH, ↓reduceIte] at this ⊢; constructor <;> linarith
      constructor <;> linarith only [h1.1, h1.2, hQE.1, hQE.2, hQA.1, hQA.2,
        hPrA.1, hPrA.2, hPr, hWB.1, hWB.2]
    · intro hS
      subst hS
      set m0v := ∑ k ∈ Finset.range 8,
        numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
          numerical32 (getB32 s5.mem.dyn.hCur (2 * k))
      have hPr : w5v + 52 / 1000 + m0v - 15 / 10000 ≤ p5v := hSt5.prQDiff.2 rfl
      have hSumDiff : m5v - m0v ≤ 7 / 1000 := cslu_rs_step5_sumDiff hSt5 fwd5.2.2 (fun i hi hEv =>
        ⟨(hFwd5 i hi hEv).2.2.2.2.2.2.2.2.2.1,
         (hFwd5 i hi hEv).2.2.2.2.2.2.2.2.2.2.1,
         fun hBig => ((hFwd5 i hi hEv).2.2.2.2.2.2.2.2.2.2.2 hBig).2 rfl |>.1⟩)
      have hWB : -(160 / 1000) ≤ w5v ∧ w5v ≤ -(46 / 1000) := by
        rcases Bool.eq_false_or_eq_true hit1 with hH | hH
        · have := hSt5.wBiasA2B.2.2.1 rfl hH; constructor <;> linarith
        · have := hSt5.wBiasA2B.2.2.2 rfl hH; constructor <;> linarith
      constructor
      · linarith only [h1.1, hQE.1, hQA.1, hPrA.2, hWB.1]
      · linarith only [h1.2, hQE.2, hQA.1, hPr, hSumDiff, hWB.1, hWB.2]
  have hTd5Abs : |numerical32 td5| ≤ 5 / 10 := by
    cases hS : same
    · have h1 := hTd5Bnd.2 hS; rw [abs_le]; constructor <;> linarith
    · have h1 := hTd5Bnd.1 hS; rw [abs_le]; constructor <;> linarith
  have hB5Eq : r2a2BiasScalarStep s5.sigmaR (getB32 s5.head.wBias pr5.base.action.val)
      (getB32 s5.head.betaBias pr5.base.action.val) (getB32 s5.head.hBias pr5.base.action.val)
      (getB32 s5.head.vBias pr5.base.action.val) p5.reward
      (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5 fwd5.2.2).val.1
        fwd5.2.2).val
        (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps s5.cfg.baseCfg
          (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5
            (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5 fwd5.2.2).val.1
            fwd5.2.2).val p5.available s5.actRng).val.1.val)
      pr5.base.qVal =
      r2a2BiasScalarStep Binary32.one (getB32 s5.head.wBias a2.val) (getB32 s5.head.betaBias a2.val)
        (getB32 s5.head.hBias a2.val) (getB32 s5.head.vBias a2.val) .zero
        (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5
          (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s5 obs5 fwd5.2.2).val.1
          fwd5.2.2).val a2.val) pr5.base.qVal := by
    rw [hSt5.sigmaR, hSt5.prAct, hSel5]; rfl
  obtain ⟨effA5, hEL5, _, hEU5, hWE5⟩ := hBias5B.2.2.2.2.2.2.2.2.2.2
  rw [← hTd5Val] at hWE5
  have hEL5C : (46 / 1000 : ℚ) ≤ effA5 := by
    have hC : (46 / 1000 : ℚ) ≤ min ((1 / 16 : ℚ) * (1 + (-(182 / 1000) - 91 / 1000) / 4) ^ 4 -
        1 / 100000) (799 / 10000) := by norm_num
    exact hC.trans hEL5
  have hEU5C : effA5 ≤ 801 / 10000 := hEU5.trans (min_le_left _ _)
  have hWBias6A2 :
      let wA2 := numerical32 (getB32 s6.head.wBias a2.val)
      (same = true → hit1 = true → 162 / 1000 ≤ wA2 ∧ wA2 ≤ 266 / 1000) ∧
      (same = true → hit1 = false → 99 / 1000 ≤ wA2 ∧ wA2 ≤ 204 / 1000) ∧
      (same = false → hit1 = true → -(137 / 1000) ≤ wA2 ∧ wA2 ≤ -(47 / 1000)) ∧
      (same = false → hit1 = false → -(201 / 1000) ≤ wA2 ∧ wA2 ≤ -(109 / 1000)) := by
    dsimp only [a2]; rw [← hSt5.prAct, hS5Learn.2.1, hB5Eq]
    exact rs_wbias6_arith same hit1 _ _ _ _ hWE5 hEL5C hEU5C hTd5Bnd.1 hTd5Bnd.2
      hSt5.wBiasA2B.1 hSt5.wBiasA2B.2.1 hSt5.wBiasA2B.2.2.1 hSt5.wBiasA2B.2.2.2
  have hOth5 := hS5Learn.2.2.2.2.2.1 (otherFin2 a2) (by rw [hSt5.prAct]; exact otherFin2_ne a2)
  obtain ⟨hWMem6Oth, hWMem6A2, hBMem6, hBg6, hBv6, hEBg6, hEBv6, hVBv6, hBig6⟩ :=
    cslu_rs_step5_mem hSt5 hS5Mem.1 hTd5F hTd5Bnd hS5MemL hS5Step.2.2.2.2.1
      hS5Learn.2.2.2.2.2.2.2.1 (fun i hi => (hRec5.1 i hi).2.1) hWMem5B hFwd5
  obtain ⟨pr6, hPr6Eq, hPr6Act, hPr6Q, hPr6H⟩ := hS5Step.2.2.2.2.2.1
  refine ⟨hAct5, pr6,
    { inv := hS5Step.2.1
      stepCnt := by rw [hS5Step.2.2.2.1, hSt5.stepCnt]
      rng := by rw [hS5Step.2.2.1, hSt5.rng, ← Rng.advance_add]
      sigmaR := by rw [hS5Learn.1, hB5Eq]; exact hBias5B.1
      prev := hPr6Eq
      prAct := hPr6Act.trans hSel5
      prPrevH := hPr6H.trans hS5Step.2.2.2.2.1.symm
      wBiasA2F := by rw [← hSt5.prAct, hS5Learn.2.1, hB5Eq]; exact hBias5B.2.2.2.1
      wBiasA2B := hWBias6A2
      wBiasOthF := by rw [hOth5.1]; exact hSt5.wBiasOthF
      wBiasOthB := by dsimp only; rw [hOth5.1]; exact hSt5.wBiasOthB
      bBiasA2F := by rw [← hSt5.prAct, hS5Learn.2.2.1, hB5Eq]; exact hBias5B.2.2.2.2.1
      bBiasA2B := by
        rw [← hSt5.prAct, hS5Learn.2.2.1, hB5Eq]
        have h1 := hBias5B.2.2.2.2.2.2.2.2.2.1 (by linarith [hSt5.bBiasA2B.2, bBias_init_val])
        exact ⟨by linarith [h1.1, hSt5.bBiasA2B.1], hBias5B.2.2.2.2.2.2.2.1⟩
      bBiasOthF := by rw [hOth5.2.1]; exact hSt5.bBiasOthF
      bBiasOthV := by rw [hOth5.2.1]; exact hSt5.bBiasOthV
      prQValF := by rw [hPr6Q, hSel5]; exact hQ5Eval.1
      prQDiff := by
        dsimp only; rw [hPr6Q, hSel5, ← hSt5.prAct, hS5Learn.2.1, hB5Eq, hS5Step.2.2.2.2.1,
          hSt5.prAct]
        have h1 := abs_le.mp hQ5Eval.2; have hW := abs_le.mp hWE5; have hQA := abs_le.mp hQ5MemAbs
        constructor
        · intro hS; have hT := hTd5Bnd.1 hS
          have hWB5 : 104 / 1000 ≤ numerical32 (getB32 s5.head.wBias a2.val) := by
            cases hH : hit1
            · exact (hSt5.wBiasA2B.2.1 hS hH).1
            · linarith [(hSt5.wBiasA2B.1 hS hH).1]
          exact ⟨by linarith [h1.1, hQA.1, hWB5], by nlinarith [hEU5C, hT.1, h1.2, hW.1, hQA.2]⟩
        · intro hS; have hT := hTd5Bnd.2 hS
          have hDiffSum : |∑ k ∈ Finset.range 8,
              (numerical32 (getB32 s5.memHead.wMem (a2.val * 16 + 2 * k)) -
               numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                numerical32 (getB32 fwd5.2.2 (2 * k))| ≤ 12 / 10000 := by
            calc |∑ k ∈ Finset.range 8, _|
                ≤ ∑ k ∈ Finset.range 8,
                    |(numerical32 (getB32 s5.memHead.wMem (a2.val * 16 + 2 * k)) -
                      numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                        numerical32 (getB32 fwd5.2.2 (2 * k))| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ k ∈ Finset.range 8,
                    ((49 / 10000) * initGateUpper (2 * k) + 2 / 100000) * (205 / 1000) :=
                  Finset.sum_le_sum fun k hk => by
                    have hk8 := Finset.mem_range.mp hk; rw [abs_mul]
                    exact mul_le_mul (hSt5.wMemA2 (2 * k) (by omega) (by omega))
                      (hFwd5 (2 * k) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.1 (abs_nonneg _) (by
                        have hIU : 0 ≤ initGateUpper (2 * k) := by
                          linarith [(g0Val_bounds (2 * k) (by omega) (by omega)).1,
                            (g0Val_bounds (2 * k) (by omega) (by omega)).2.1]
                        linarith)
              _ = (49 / 10000) * (205 / 1000) * (145 / 128) + 8 * ((2 / 100000) * (205 / 1000)) :=
                by
                  have hSp : ∀ k, ((49 / 10000 : ℚ) * initGateUpper (2 * k) + 2 / 100000) *
                    (205 / 1000) =
                      ((49 / 10000) * (205 / 1000)) * initGateUpper (2 * k) +
                      (2 / 100000) * (205 / 1000) := fun _ => by ring
                  simp_rw [hSp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_initGateUpper,
                    Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
              _ ≤ 12 / 10000 := by norm_num
          have hSubEq : (∑ k ∈ Finset.range 8,
                numerical32 (getB32 s5.memHead.wMem (a2.val * 16 + 2 * k)) *
                  numerical32 (getB32 fwd5.2.2 (2 * k))) -
              (∑ k ∈ Finset.range 8,
                numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                  numerical32 (getB32 fwd5.2.2 (2 * k))) =
              ∑ k ∈ Finset.range 8,
                (numerical32 (getB32 s5.memHead.wMem (a2.val * 16 + 2 * k)) -
                 numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                  numerical32 (getB32 fwd5.2.2 (2 * k)) := by
            rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _; ring
          have hD := abs_le.mp hDiffSum
          have hWB5 : |numerical32 (getB32 s5.head.wBias a2.val)| ≤ 160 / 1000 := by
            cases hH : hit1
            · have := hSt5.wBiasA2B.2.2.2 hS hH; rw [abs_le]; constructor <;> linarith
            · have := hSt5.wBiasA2B.2.2.1 hS hH; rw [abs_le]; constructor <;> linarith
          have hWB5' := abs_le.mp hWB5
          refine ⟨by nlinarith [hEL5C, hT.2, h1.1, hW.2, hD.1, hSubEq],
            by rw [abs_le]; constructor <;> linarith⟩
      wMemOth := hWMem6Oth
      wMemA2 := hWMem6A2
      betaMem := hBMem6
      bg := hBg6
      bv := hBv6
      hCur := fun i hi hEv => by
        rw [hS5Step.2.2.2.2.1]
        exact ⟨(hFwd5 i hi hEv).2.2.2.2.2.2.2.1, (hFwd5 i hi hEv).2.2.2.2.2.2.2.2.1,
          (hFwd5 i hi hEv).2.2.2.2.2.2.2.2.2.1⟩
      eBgSz := by
        rw [hS5MemL.2.2.2.2.1]
        exact (recAdvance_eSizes _ _ _ _ _).1.trans
          (by rw [hS5MemL.2.2.2.2.2.2.1]; exact hSt5.eBgSz)
      eBvSz := by
        rw [hS5MemL.2.2.2.2.2.1]
        exact (recAdvance_eSizes _ _ _ _ _).2.trans
          (by rw [hS5MemL.2.2.2.2.2.2.2.1]; exact hSt5.eBvSz)
      eBg := hEBg6
      eBv := hEBv6
      vBv := hVBv6
      bigW0 := hBig6 }⟩

theorem cslu_rs_step_3_to_6 {seed : UInt64} {a0 : Fin 2} {hit1 : Bool}
    {s3 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr3 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt3 : RsCsluState3 seed a0 hit1 s3 pr3) (same : Bool) :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let rew3 : Binary32 := if same then Binary32.one else Binary32.one.negate
    let p3 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 a2) rew3
    let p5 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 a2) Binary32.zero
    let r4 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s3 p3
    let r5 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r4.2 p3
    let r6 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r5.2 p5
    r4.1 = a2 ∧ r5.1 = a2 ∧ r6.1 = a2 ∧ ∃ pr6, RsCsluState6 seed a0 hit1 same r6.2 pr6 := by
  obtain ⟨hA4, pr4, hSt4⟩ := cslu_rs_step3 hSt3 same
  obtain ⟨hA5, pr5, hSt5⟩ := cslu_rs_step4 hSt4
  obtain ⟨hA6, pr6, hSt6⟩ := cslu_rs_step5 hSt5
  exact ⟨hA4, hA5, hA6, pr6, hSt6⟩


end AcornVerif.V2.CsluRegimeShift
