module

public import AcornVerif.V2.CsluRegimeShiftPart3a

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

theorem cslu_rs_step3 {seed : UInt64} {a0 : Fin 2} {hit1 : Bool}
    {s3 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr3 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt3 : RsCsluState3 seed a0 hit1 s3 pr3) (same : Bool) :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let rew3 : Binary32 := if same then Binary32.one else Binary32.one.negate
    let p3 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 a2) rew3
    let r4 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s3 p3
    r4.1 = a2 ∧ ∃ pr4, RsCsluState4 seed a0 hit1 same r4.2 pr4 := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  have hF0 := csluInit_fields binaryProbeWireInterface seed
  have hInv0 := hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  let rew3 : Binary32 := if same then Binary32.one else Binary32.one.negate
  have hRew3 : rew3 = .zero ∨ rew3 = Binary32.one ∨ rew3 = Binary32.one.negate := by
    cases same <;> simp [rew3]
  let p3 : PolyPercept binaryProbeWireInterface.iface :=
    csluRegimeShiftPercept (singletonMask2 a2) rew3
  generalize hR4Def : Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s3 p3 = r4
  have hR4Eq : r4 = Acorn.Cslu.csluStep binaryProbeWireInterface s3 p3 :=
    hR4Def.symm.trans (csluWireFactory_step_eq binaryProbeWireInterface s3 p3)
  set s4 := r4.2
  have hBias3All : ∀ a : Fin 2, (getB32 s3.head.wBias a.val).Finite ∧
      |numerical32 (getB32 s3.head.wBias a.val)| ≤ 10 := fun a => by
    rcases fin2_eq_or_eq_other a0 a with rfl | rfl
    · refine ⟨hSt3.wBiasA0F, ?_⟩
      have h1 := abs_le.mp hSt3.wBiasA0V
      cases hit1 <;> (simp only [Bool.false_eq_true,
        ↓reduceIte] at h1; rw [abs_le]; constructor <;> linarith)
    · refine ⟨hSt3.wBiasA1F, ?_⟩
      cases hH : hit1
      · exact (hSt3.wBiasA1V.2 hH).trans (by norm_num)
      · have h1 := hSt3.wBiasA1V.1 hH; rw [abs_le]; constructor <;> linarith
  have hS3Step := csluStep_zeroObs_inv binaryProbeWireInterface s3 p3 hSt3.inv
    (by rw [hSt3.stepCnt]; decide) (binaryProbePercept_empty_obs p3).1
    (binaryProbePercept_empty_obs p3).2
    (fun a => ⟨(hBias3All a).1, (hBias3All a).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hSt3.bv i hi).1, (hSt3.bv i hi).2.trans (by norm_num)⟩)
  have hS3Mem := csluStep_zeroObs_mem_eq binaryProbeWireInterface s3 p3 hSt3.inv
    (by rw [hSt3.stepCnt]; decide) (binaryProbePercept_empty_obs p3).1
    (binaryProbePercept_empty_obs p3).2
  rw [← hR4Eq] at hS3Step hS3Mem
  have hAct3 : r4.1 = a2 :=
    hS3Step.1.trans (select_singleton2_bin s3.cfg.baseCfg _ a2 s3.actRng)
  have hSel3 : (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps
      s3.cfg.baseCfg _ p3.available s3.actRng).val.1 = a2 := hS3Step.1.symm.trans hAct3
  have hRec3 := recForward_zeroObs s3.cfg s3.mem _ (by rw [hSt3.inv.cfg_eq]; rfl) hS3Mem.1
    hSt3.inv.bv_odd_zero hSt3.inv.hCur_odd_zero
  set obs3 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s3.cfg)
    s3.cfg.baseCfg p3.obs).val
  set fwd3 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s3.cfg s3.mem obs3).val
  have hFwd3 := cslu_rs_step3_fwd hSt3 obs3 hS3Mem.1
  dsimp only at hFwd3
  have hQ3Eval := evalQValuesCslu_zeroObs2_approx s3 obs3
    (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3 fwd3.2.2).val.1
    fwd3.2.2 hSt3.inv
    (fun j => by dsimp only [obs3]; rw [hS3Mem.1 j]; exact isZero32_zero)
    (forwardBankCslu_zeroObs s3 obs3 fwd3.2.2 hSt3.inv hS3Mem.1 hRec3.2.1 hRec3.2.2).1
    hBias3All
    (fun idx => by
      rw [hSt3.wMemEq idx]; exact (hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 idx).2.trans (by norm_num))
    (fun i hi => by
      by_cases hEv : i % 2 = 0
      · exact ⟨(hFwd3 i hi hEv).2.2.2.2.2.2.1,
        (hFwd3 i hi hEv).2.2.2.2.2.2.2.2.1.trans (by norm_num)⟩
      · have hZ : IsZero32 (getB32 fwd3.2.2 i) := hRec3.2.2 i (by omega)
        exact ⟨hZ.1, by rw [hZ.2, abs_zero]; norm_num⟩)
    (fun i _ hO => hRec3.2.2 i hO) a2
  have hQ3MemB : -(89 / 10000) ≤
      ∑ k ∈ Finset.range 8,
        numerical32 (getB32 s3.memHead.wMem (a2.val * 16 + 2 * k)) *
          numerical32 (getB32 fwd3.2.2 (2 * k)) ∧
      ∑ k ∈ Finset.range 8,
        numerical32 (getB32 s3.memHead.wMem (a2.val * 16 + 2 * k)) *
          numerical32 (getB32 fwd3.2.2 (2 * k)) ≤ 165 / 10000 := by
    constructor
    · have hSum : ∑ k ∈ Finset.range 8,
          (-(885 / 10000) * (82 / 10000) - (1 / 100 + 1 / 100000) * ((160 / 1000) *
            initGateUpper (2 * k))) ≤
          ∑ k ∈ Finset.range 8,
            numerical32 (getB32 s3.memHead.wMem (a2.val * 16 + 2 * k)) *
              numerical32 (getB32 fwd3.2.2 (2 * k)) := Finset.sum_le_sum fun k hk => by
        have hk8 := Finset.mem_range.mp hk
        have hW := s0Sign_wMem0 a0 hit1 wMem0 hInitW (2 * k) (by omega) (by omega)
        have hF := hFwd3 (2 * k) (by omega) (by omega)
        rw [hSt3.wMemEq]
        by_cases hBig : 1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))|
        · have hHLo := hF.2.2.2.2.2.2.2.2.2 hBig
          have hWLo := hW.2.2.2.2.2.2.1; have hWHi := hW.2.2.2.2.2.2.2.1
          have hS2 : s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k) = 1 := by
            rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with h | h <;> rw [h] <;> norm_num
          have hProd : numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
              numerical32 (getB32 fwd3.2.2 (2 * k)) =
              (s0Sign a0 hit1 wMem0 (2 * k) * numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
              (s0Sign a0 hit1 wMem0 (2 * k) * numerical32 (getB32 fwd3.2.2 (2 * k))) := by
            calc numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                  numerical32 (getB32 fwd3.2.2 (2 * k))
                = (s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k)) *
                  (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                   numerical32 (getB32 fwd3.2.2 (2 * k))) := by rw [hS2, one_mul]
              _ = _ := by ring
          rw [show (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem =
              wMem0 from rfl, hProd]
          have hWA2 : s0Sign a0 hit1 wMem0 (2 * k) *
              numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) ≤ 885 / 10000 := by
            have hB : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))| ≤ 885 / 10000 := by
              cases hit1 <;> simp only [a2, Bool.false_eq_true, ↓reduceIte]
              · exact hW.2.2.2.1
              · exact hW.2.2.1
            rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with hSC | hSC <;>
              (rw [hSC]; have hB' := abs_le.mp hB; simp only [one_mul, neg_mul]
               linarith only [hB'.1, hB'.2])
          have hGPos : 0 ≤ initGateUpper (2 * k) := by
            linarith only [(g0Val_bounds (2 * k) (by omega) (by omega)).1,
              (g0Val_bounds (2 * k) (by omega) (by omega)).2.1]
          dsimp only [a2] at hWLo hWA2 ⊢
          nlinarith only [hW.2.2.1, hWLo, hWA2, hHLo, hBig, hGPos]
        · have hWLe : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))| ≤
              1 / 100 + 1 / 100000 := by
            have h1 := hW.2.2.2.2.2.2.1; have h2 := hW.2.2.2.2.2.2.2.1
            have hLt : |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))| < 1 / 100 :=
              lt_of_not_ge hBig
            have hAbsNn : 0 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))| := abs_nonneg _
            dsimp only [a2] at h1 h2 ⊢
            rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with hS | hS <;>
              (rw [hS] at h1 h2; simp only [one_mul, neg_mul] at h1 h2
               rw [abs_le]; constructor <;> linarith only [h1, h2, hLt, hAbsNn])
          have hP : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
              numerical32 (getB32 fwd3.2.2 (2 * k))| ≤
              (1 / 100 + 1 / 100000) * ((160 / 1000) * initGateUpper (2 * k)) := by
            rw [abs_mul]; exact mul_le_mul hWLe hF.2.2.2.2.2.2.2.1 (abs_nonneg _) (by norm_num)
          rw [show (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem =
              wMem0 from rfl]
          linarith only [(abs_le.mp hP).1]
      have hCalc : ∑ k ∈ Finset.range 8,
          (-(885 / 10000 : ℚ) * (82 / 10000) - (1 / 100 + 1 / 100000) * ((160 / 1000) *
            initGateUpper (2 * k))) =
          8 * (-(885 / 10000) * (82 / 10000)) -
            (1 / 100 + 1 / 100000) * (160 / 1000) * (145 / 128) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have : ∀ k, (1 / 100 + 1 / 100000 : ℚ) * ((160 / 1000) * initGateUpper (2 * k)) =
            ((1 / 100 + 1 / 100000) * (160 / 1000)) * initGateUpper (2 * k) := fun _ => by ring
        simp_rw [this, ← Finset.mul_sum, sum_initGateUpper]
        ring
      linarith
    · have hSum : ∑ k ∈ Finset.range 8,
          numerical32 (getB32 s3.memHead.wMem (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 fwd3.2.2 (2 * k)) ≤
          ∑ k ∈ Finset.range 8, (885 / 10000) * ((160 / 1000) * initGateUpper (2 * k)) :=
        Finset.sum_le_sum fun k hk => by
          have hk8 := Finset.mem_range.mp hk
          have hW := s0Sign_wMem0 a0 hit1 wMem0 hInitW (2 * k) (by omega) (by omega)
          have hF := hFwd3 (2 * k) (by omega) (by omega)
          rw [hSt3.wMemEq]
          have hWA2 : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))| ≤ 885 / 10000 := by
            cases hit1 <;> simp only [a2, Bool.false_eq_true, ↓reduceIte]
            · exact hW.2.2.2.1
            · exact hW.2.2.1
          have hP : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
              numerical32 (getB32 fwd3.2.2 (2 * k))| ≤
              (885 / 10000) * ((160 / 1000) * initGateUpper (2 * k)) := by
            rw [abs_mul]; exact mul_le_mul hWA2 hF.2.2.2.2.2.2.2.1 (abs_nonneg _) (by norm_num)
          exact (abs_le.mp hP).2
      have hCalc : ∑ k ∈ Finset.range 8, (885 / 10000 : ℚ) * ((160 / 1000) * initGateUpper (2 *
        k)) =
          (885 / 10000) * (160 / 1000) * (145 / 128) := by
        have : ∀ k, (885 / 10000 : ℚ) * ((160 / 1000) * initGateUpper (2 * k)) =
            ((885 / 10000) * (160 / 1000)) * initGateUpper (2 * k) := fun _ => by ring
        simp_rw [this, ← Finset.mul_sum, sum_initGateUpper]
      linarith
  have hQ3ValB : numerical32 (getB32 s3.head.wBias a2.val) - 9 / 1000 ≤
      numerical32 (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3 fwd3.2.2).val.1
        fwd3.2.2).val a2.val) ∧
      numerical32 (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3 fwd3.2.2).val.1
        fwd3.2.2).val a2.val) ≤ numerical32 (getB32 s3.head.wBias a2.val) + 17 / 1000 := by
    have h1 := abs_le.mp hQ3Eval.2; constructor <;> linarith [hQ3MemB.1, hQ3MemB.2]
  have hS3Learn := hS3Step.2.2.2.2.2.2.2 pr3 hSt3.prev
  have hBB3A2 : (getB32 s3.head.betaBias a2.val).Finite ∧
      numerical32 (getB32 s3.head.betaBias a2.val) = numerical32 r2a2BetaBiasInitConst := by
    cases hit1 <;> simp only [a2, Bool.false_eq_true, ↓reduceIte]
    · exact ⟨hSt3.bBiasA1F, hSt3.bBiasA1V⟩
    · exact ⟨hSt3.bBiasA0F, hSt3.bBiasA0V⟩
  have hBias3B := r2a2BiasScalarStep_from_one_bounds binaryProbeWireInterface
    (getB32 s3.head.wBias a2.val) (getB32 s3.head.betaBias a2.val)
    (getB32 s3.head.hBias a2.val) (getB32 s3.head.vBias a2.val) rew3
    (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3
      (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3 fwd3.2.2).val.1
      fwd3.2.2).val a2.val)
    pr3.base.qVal (hBias3All a2).1 (hBias3All a2).2
    hBB3A2.1 (by rw [hBB3A2.2, bBias_init_val]; norm_num)
    (by rw [hBB3A2.2]; exact bBias_init_le_max)
    hRew3 hQ3Eval.1 (by
      have hW3 : |numerical32 (getB32 s3.head.wBias a2.val)| ≤ 1 := by
        cases hH : hit1
        · simp only [a2, hH, Bool.false_eq_true, ↓reduceIte]
          exact (hSt3.wBiasA1V.2 hH).trans (by norm_num)
        · simp only [a2, hH, ↓reduceIte]
          have h1 := abs_le.mp hSt3.wBiasA0V; simp only [hH, ↓reduceIte] at h1
          rw [abs_le]; constructor <;> linarith
      have hW3' := abs_le.mp hW3
      rw [abs_le]; constructor <;> linarith only [hQ3ValB.1, hQ3ValB.2, hW3'.1, hW3'.2])
    hSt3.prQValF (by
      have hW3 : |numerical32 (getB32 s3.head.wBias a2.val)| ≤ 1 := by
        cases hH : hit1
        · simp only [a2, hH, Bool.false_eq_true, ↓reduceIte]
          exact (hSt3.wBiasA1V.2 hH).trans (by norm_num)
        · simp only [a2, hH, ↓reduceIte]
          have h1 := abs_le.mp hSt3.wBiasA0V; simp only [hH, ↓reduceIte] at h1
          rw [abs_le]; constructor <;> linarith
      have hP := abs_le.mp hSt3.prQValV; have hW3' := abs_le.mp hW3
      dsimp only [a2] at hW3'
      rw [abs_le]; constructor <;> linarith only [hP.1, hP.2, hW3'.1, hW3'.2])
    (dLo := 0) (dHi := 0) (by norm_num) (by norm_num)
    (by rw [hBB3A2.2]; linarith) (by rw [hBB3A2.2]; linarith)
  set td3 := (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
    ((applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s3.cfg) s3.cfg.baseCfg
        s3.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p3.reward)).2.add
      ((s3.cfg.baseCfg.gamma.mul (getB32 (Acorn.Cslu.evalQValuesCsluCosted
          Acorn.Cslu.defaultCsluOps s3 obs3
          (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3 fwd3.2.2).val.1
          fwd3.2.2).val
          (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps s3.cfg.baseCfg
            (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3
              (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3 fwd3.2.2).val.1
              fwd3.2.2).val p3.available s3.actRng).val.1.val)).sub pr3.base.qVal))).project
    Acorn.Cslu.defaultTdClip
  have hS3MemL := csluStep_zeroObs_mem_cfg s3 p3 hSt3.inv (by rw [hSt3.stepCnt]; decide)
    (binaryProbePercept_empty_obs p3).1 (binaryProbePercept_empty_obs p3).2 pr3 hSt3.prev
    s4 obs3 fwd3 td3 (congrArg Prod.snd hR4Def) rfl rfl rfl
  have hTd3Val : td3 = (admit32 (rew3.add ((defaultGamma.mul
      (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3 fwd3.2.2).val.1
        fwd3.2.2).val a2.val)).sub pr3.base.qVal))).project ⟨0x43800000⟩ := by
    have hRn3 : applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s3.cfg)
        s3.cfg.baseCfg s3.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p3.reward) =
        (Binary32.one, rew3) := by
      rw [hSt3.inv.cfg_eq, hSt3.sigmaR]
      exact applyRewNorm_from_one binaryProbeWireInterface rew3 hRew3
    have hActIdx : (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps s3.cfg.baseCfg
        (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3
          (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3 fwd3.2.2).val.1
          fwd3.2.2).val p3.available s3.actRng).val.1.val = a2.val := congrArg Fin.val hSel3
    have hG3 : s3.cfg.baseCfg.gamma = defaultGamma := by rw [hSt3.inv.cfg_eq]; rfl
    dsimp only [td3]; rw [hRn3, hActIdx, hG3]; rfl
  have hTd3F : td3.Finite := by rw [hTd3Val]; exact hBias3B.2.1
  have hTd3Bnd : (same = true → 97 / 100 ≤ numerical32 td3 ∧ numerical32 td3 ≤ 103 / 100) ∧
      (same = false → -(103 / 100) ≤ numerical32 td3 ∧ numerical32 td3 ≤ -(975 / 1000)) := by
    have h1 := abs_le.mp hBias3B.2.2.1; rw [← hTd3Val] at h1
    have hPr := abs_le.mp hSt3.prQValV
    have hWB3 : -(4 / 10000) ≤ numerical32 (getB32 s3.head.wBias a2.val) ∧
        numerical32 (getB32 s3.head.wBias a2.val) ≤ 63 / 1000 := by
      cases hH : hit1
      · simp only [a2, hH, Bool.false_eq_true, ↓reduceIte]
        have hA := abs_le.mp (hSt3.wBiasA1V.2 hH); constructor <;> linarith
      · simp only [a2, hH, ↓reduceIte]; have hA := abs_le.mp hSt3.wBiasA0V
        simp only [hH, ↓reduceIte] at hA; constructor <;> linarith
    constructor
    · intro hS; subst hS
      have hR3T : rew3 = Binary32.one := rfl
      rw [hR3T, one32_val] at h1
      constructor <;> linarith [hQ3ValB.1, hQ3ValB.2, hWB3.1, hWB3.2]
    · intro hS; subst hS
      have hR3F : rew3 = Binary32.one.negate := rfl
      rw [hR3F, negOne32_val] at h1
      constructor <;> linarith [hQ3ValB.1, hQ3ValB.2, hWB3.1, hWB3.2]
  have hTd3Abs : |numerical32 td3| ≤ 103 / 100 := by
    cases hS : same
    · have h1 := hTd3Bnd.2 hS; rw [abs_le]; constructor <;> linarith
    · have h1 := hTd3Bnd.1 hS; rw [abs_le]; constructor <;> linarith
  have hB3Eq : r2a2BiasScalarStep s3.sigmaR (getB32 s3.head.wBias pr3.base.action.val)
      (getB32 s3.head.betaBias pr3.base.action.val) (getB32 s3.head.hBias pr3.base.action.val)
      (getB32 s3.head.vBias pr3.base.action.val) p3.reward
      (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3 fwd3.2.2).val.1
        fwd3.2.2).val
        (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps s3.cfg.baseCfg
          (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3
            (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3 fwd3.2.2).val.1
            fwd3.2.2).val p3.available s3.actRng).val.1.val)
      pr3.base.qVal =
      r2a2BiasScalarStep Binary32.one (getB32 s3.head.wBias a2.val) (getB32 s3.head.betaBias a2.val)
        (getB32 s3.head.hBias a2.val) (getB32 s3.head.vBias a2.val) rew3
        (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3
          (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s3 obs3 fwd3.2.2).val.1
          fwd3.2.2).val a2.val) pr3.base.qVal := by
    rw [hSt3.sigmaR, hSt3.prAct, hSel3]; rfl
  have hWBias4A2 :
      let wA2 := numerical32 (getB32 s4.head.wBias a2.val)
      (same = true → hit1 = true → 117 / 1000 ≤ wA2 ∧ wA2 ≤ 134 / 1000) ∧
      (same = true → hit1 = false → 54 / 1000 ≤ wA2 ∧ wA2 ≤ 72 / 1000) ∧
      (same = false → hit1 = true → -(9 / 1000) ≤ wA2 ∧ wA2 ≤ 71 / 10000) ∧
      (same = false → hit1 = false → -(72 / 1000) ≤ wA2 ∧ wA2 ≤ -(550 / 10000)) := by
    dsimp only [a2]; rw [← hSt3.prAct, hS3Learn.2.1, hB3Eq]
    obtain ⟨effA, hELo, _, hEHi, hWE⟩ := hBias3B.2.2.2.2.2.2.2.2.2.2
    rw [← hTd3Val] at hWE
    have hEL : (569 / 10000 : ℚ) ≤ effA := by
      have hC : (569 / 10000 : ℚ) ≤ min ((1 / 16 : ℚ) * (1 + (0 - 91 / 1000) / 4) ^ 4 - 1 / 100000)
          (799 / 10000) := by norm_num
      exact hC.trans hELo
    have hEU : effA ≤ 686 / 10000 := by
      have hC : min (801 / 10000 : ℚ) ((1 / 16 : ℚ) * ((1 - (0 + 91 / 1000) / 4)⁻¹) ^ 4 +
        1 / 100000) ≤
          686 / 10000 := by norm_num
      exact hEHi.trans hC
    have h1 := abs_le.mp hWE
    refine ⟨fun hS hH => ?_, fun hS hH => ?_, fun hS hH => ?_, fun hS hH => ?_⟩
    · have hT := hTd3Bnd.1 hS; have hW := abs_le.mp hSt3.wBiasA0V
      simp only [a2, hH, ↓reduceIte] at hW h1 ⊢
      constructor <;> nlinarith only [h1.1, h1.2, hT.1, hT.2, hW.1, hW.2, hEL, hEU]
    · have hT := hTd3Bnd.1 hS; have hW := abs_le.mp (hSt3.wBiasA1V.2 hH)
      simp only [a2, hH, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      constructor <;> nlinarith only [h1.1, h1.2, hT.1, hT.2, hW.1, hW.2, hEL, hEU]
    · have hT := hTd3Bnd.2 hS; have hW := abs_le.mp hSt3.wBiasA0V
      simp only [a2, hH, ↓reduceIte] at hW h1 ⊢
      constructor <;> nlinarith only [h1.1, h1.2, hT.1, hT.2, hW.1, hW.2, hEL, hEU]
    · have hT := hTd3Bnd.2 hS; have hW := abs_le.mp (hSt3.wBiasA1V.2 hH)
      simp only [a2, hH, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      constructor <;> nlinarith only [h1.1, h1.2, hT.1, hT.2, hW.1, hW.2, hEL, hEU]
  have hOth3 := hS3Learn.2.2.2.2.2.1 (otherFin2 a2) (by rw [hSt3.prAct]; exact otherFin2_ne a2)
  obtain ⟨hWMem4Oth, hWMem4A2, hBMem4, hBg4, hBv4, hEBg4, hEBv4, hEBgSz4, hEBvSz4, hVBv4, hBig4⟩ :=
    cslu_rs_step3_mem hSt3 hS3Mem.1 hTd3F hTd3Bnd hS3MemL hS3Step.2.2.2.2.1
      hS3Learn.2.2.2.2.2.2.2.1 hFwd3
  obtain ⟨pr4, hPr4Eq, hPr4Act, hPr4Q, hPr4H⟩ := hS3Step.2.2.2.2.2.1
  refine ⟨hAct3, pr4,
    { inv := hS3Step.2.1
      stepCnt := by rw [hS3Step.2.2.2.1, hSt3.stepCnt]
      rng := by rw [hS3Step.2.2.1, hSt3.rng, ← Rng.advance_add]
      sigmaR := by rw [hS3Learn.1, hB3Eq]; exact hBias3B.1
      prev := hPr4Eq
      prAct := hPr4Act.trans hSel3
      prPrevH := hPr4H.trans hS3Step.2.2.2.2.1.symm
      wBiasA2F := by rw [← hSt3.prAct, hS3Learn.2.1, hB3Eq]; exact hBias3B.2.2.2.1
      wBiasA2B := hWBias4A2
      wBiasOthF := by
        rw [hOth3.1]; cases hit1 <;> simp only [a2, Bool.false_eq_true, ↓reduceIte, otherFin2_other]
        · exact hSt3.wBiasA0F
        · exact hSt3.wBiasA1F
      wBiasOthB := by
        dsimp only; rw [hOth3.1]
        constructor
        · intro hH; simp only [a2, hH, ↓reduceIte]; exact hSt3.wBiasA1V.1 hH
        · intro hH; simp only [a2, hH, Bool.false_eq_true, ↓reduceIte, otherFin2_other]
          have h1 := hSt3.wBiasA0V
          simp only [hH, Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] at h1
          exact h1
      bBiasA2F := by rw [← hSt3.prAct, hS3Learn.2.2.1, hB3Eq]; exact hBias3B.2.2.2.2.1
      bBiasA2B := by
        rw [← hSt3.prAct, hS3Learn.2.2.1, hB3Eq]
        have h1 := hBias3B.2.2.2.2.2.2.2.2.2.1 (by rw [hBB3A2.2, bBias_init_val]; norm_num)
        rwa [hBB3A2.2] at h1
      bBiasOthF := by
        rw [hOth3.2.1]
        cases hit1 <;> simp only [a2, Bool.false_eq_true, ↓reduceIte, otherFin2_other]
        · exact hSt3.bBiasA0F
        · exact hSt3.bBiasA1F
      bBiasOthV := by
        rw [hOth3.2.1]
        cases hit1 <;> simp only [a2, Bool.false_eq_true, ↓reduceIte, otherFin2_other]
        · exact hSt3.bBiasA0V
        · exact hSt3.bBiasA1V
      prQValF := by rw [hPr4Q, hSel3]; exact hQ3Eval.1
      prQValB := by
        rw [hPr4Q, hSel3]
        constructor
        · intro hH; have hW := abs_le.mp hSt3.wBiasA0V
          simp only [a2, hH, ↓reduceIte] at hW hQ3ValB ⊢; constructor <;> linarith
        · intro hH; have hW := abs_le.mp (hSt3.wBiasA1V.2 hH)
          simp only [a2, hH, Bool.false_eq_true, ↓reduceIte] at hQ3ValB ⊢; constructor <;> linarith
      wMemOth := hWMem4Oth
      wMemA2 := hWMem4A2
      betaMem := hBMem4
      bg := hBg4
      bv := hBv4
      hCur := fun i hi hEv => by
        rw [hS3Step.2.2.2.2.1]
        exact ⟨(hFwd3 i hi hEv).2.2.2.2.2.2.1, (hFwd3 i hi hEv).2.2.2.2.2.2.2.1,
          (hFwd3 i hi hEv).2.2.2.2.2.2.2.2.1⟩
      eBg := hEBg4
      eBv := hEBv4
      eBgSz := hEBgSz4
      eBvSz := hEBvSz4
      vBv := hVBv4
      bigW0 := hBig4 }⟩


end AcornVerif.V2.CsluRegimeShift
