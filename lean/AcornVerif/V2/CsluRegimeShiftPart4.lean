module

public import AcornVerif.V2.CsluRegimeShiftPart4a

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

theorem cslu_rs_step4 {seed : UInt64} {a0 : Fin 2} {hit1 same : Bool}
    {s4 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr4 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt4 : RsCsluState4 seed a0 hit1 same s4 pr4) :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let rew4 : Binary32 := if same then Binary32.one else Binary32.one.negate
    let p4 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 a2) rew4
    let r5 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s4 p4
    r5.1 = a2 ∧ ∃ pr5, RsCsluState5 seed a0 hit1 same r5.2 pr5 := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  have hF0 := csluInit_fields binaryProbeWireInterface seed
  have hInv0 := hF0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  let rew4 : Binary32 := if same then Binary32.one else Binary32.one.negate
  have hRew4 : rew4 = .zero ∨ rew4 = Binary32.one ∨ rew4 = Binary32.one.negate := by
    cases same <;> simp [rew4]
  let p4 : PolyPercept binaryProbeWireInterface.iface :=
    csluRegimeShiftPercept (singletonMask2 a2) rew4
  generalize hR5Def : Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s4 p4 = r5
  have hR5Eq : r5 = Acorn.Cslu.csluStep binaryProbeWireInterface s4 p4 :=
    hR5Def.symm.trans (csluWireFactory_step_eq binaryProbeWireInterface s4 p4)
  set s5 := r5.2
  have hBias4All : ∀ a : Fin 2, (getB32 s4.head.wBias a.val).Finite ∧
      |numerical32 (getB32 s4.head.wBias a.val)| ≤ 10 := fun a => by
    rcases fin2_eq_or_eq_other a2 a with rfl | rfl
    · refine ⟨hSt4.wBiasA2F, ?_⟩
      cases hS : same <;> cases hH : hit1
      · have h1 := hSt4.wBiasA2B.2.2.2 hS hH; rw [abs_le]; constructor <;> linarith
      · have h1 := hSt4.wBiasA2B.2.2.1 hS hH; rw [abs_le]; constructor <;> linarith
      · have h1 := hSt4.wBiasA2B.2.1 hS hH; rw [abs_le]; constructor <;> linarith
      · have h1 := hSt4.wBiasA2B.1 hS hH; rw [abs_le]; constructor <;> linarith
    · refine ⟨hSt4.wBiasOthF, ?_⟩
      cases hH : hit1
      · have h1 := abs_le.mp (hSt4.wBiasOthB.2 hH); rw [abs_le]; constructor <;> linarith
      · have h1 := hSt4.wBiasOthB.1 hH; rw [abs_le]; constructor <;> linarith
  have hS4Step := csluStep_zeroObs_inv binaryProbeWireInterface s4 p4 hSt4.inv
    (by rw [hSt4.stepCnt]; decide) (binaryProbePercept_empty_obs p4).1
    (binaryProbePercept_empty_obs p4).2
    (fun a => ⟨(hBias4All a).1, (hBias4All a).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hSt4.bv i hi).1, (hSt4.bv i hi).2.trans (by norm_num)⟩)
  have hS4Mem := csluStep_zeroObs_mem_eq binaryProbeWireInterface s4 p4 hSt4.inv
    (by rw [hSt4.stepCnt]; decide) (binaryProbePercept_empty_obs p4).1
    (binaryProbePercept_empty_obs p4).2
  rw [← hR5Eq] at hS4Step hS4Mem
  have hAct4 : r5.1 = a2 :=
    hS4Step.1.trans (select_singleton2_bin s4.cfg.baseCfg _ a2 s4.actRng)
  have hSel4 : (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps
      s4.cfg.baseCfg _ p4.available s4.actRng).val.1 = a2 := hS4Step.1.symm.trans hAct4
  have hRec4 := recForward_zeroObs s4.cfg s4.mem _ (by rw [hSt4.inv.cfg_eq]; rfl) hS4Mem.1
    hSt4.inv.bv_odd_zero hSt4.inv.hCur_odd_zero
  set obs4 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s4.cfg)
    s4.cfg.baseCfg p4.obs).val
  set fwd4 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s4.cfg s4.mem obs4).val
  have hFwd4 := cslu_rs_step4_fwd hSt4 obs4 hS4Mem.1
  dsimp only at hFwd4
  have hWMem4B : ∀ idx, |numerical32 (getB32 s4.memHead.wMem idx)| ≤ 892 / 10000 := fun idx => by
    by_cases hLt : idx < 32
    · by_cases hEv : (idx % 16) % 2 = 0
      · have hIdx : idx = (idx / 16) * 16 + (idx % 16) := by omega
        let aIdx : Fin 2 := ⟨idx / 16, by omega⟩
        have hEqA : idx = aIdx.val * 16 + (idx % 16) := hIdx
        rw [hEqA]
        have hW0 := hInitW (idx % 16) (by omega) hEv
        have hW0B : |numerical32 (getB32 wMem0 (aIdx.val * 16 + (idx % 16)))| ≤ 885 / 10000 := by
          have hC : aIdx.val = 0 ∨ aIdx.val = 1 := by omega
          rcases hC with h0 | h1
          · rw [h0]; simpa using hW0.2.2.1
          · rw [h1]; simpa using hW0.2.2.2.1
        rcases fin2_eq_or_eq_other a2 aIdx with hA | hA
        · rw [hA] at hW0B ⊢
          have hD := abs_le.mp (hSt4.wMemA2 (idx % 16) (by omega) hEv)
          have hIU : initGateUpper (idx % 16) ≤ 1 / 2 := by
            have hC : (idx % 16) / 2 = 0 ∨ (idx % 16) / 2 = 1 ∨ (idx % 16) / 2 = 2 ∨
                (idx % 16) / 2 = 3 ∨ (idx % 16) / 2 = 4 ∨ (idx % 16) / 2 = 5 ∨
                (idx % 16) / 2 = 6 ∨ (idx % 16) / 2 = 7 := by omega
            unfold initGateUpper
            rcases hC with h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
          have hB0 := abs_le.mp hW0B; rw [abs_le]; constructor <;> linarith
        · rw [hA] at hW0B ⊢; rw [hSt4.wMemOth (idx % 16) (by omega)]; exact hW0B.trans (by norm_num)
      · have hZ := hSt4.inv.wMem_odd_zero (idx / 16) (idx % 16) (by omega) (by omega)
        rw [show idx = (idx / 16) * 16 + (idx % 16) by omega, hZ.2, abs_zero]; norm_num
    · unfold getB32
      rw [dite_eq_right (by rw [hSt4.inv.wMem_size]; exact hLt), zero32_val, abs_zero]
      norm_num
  have hQ4Eval := evalQValuesCslu_zeroObs2_approx s4 obs4
    (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4 fwd4.2.2).val.1
    fwd4.2.2 hSt4.inv
    (fun j => by dsimp only [obs4]; rw [hS4Mem.1 j]; exact isZero32_zero)
    (forwardBankCslu_zeroObs s4 obs4 fwd4.2.2 hSt4.inv hS4Mem.1 hRec4.2.1 hRec4.2.2).1
    hBias4All (fun idx => (hWMem4B idx).trans (by norm_num))
    (fun i hi => by
      by_cases hEv : i % 2 = 0
      · exact ⟨(hFwd4 i hi hEv).2.2.2.2.2.2.2.1,
        (hFwd4 i hi hEv).2.2.2.2.2.2.2.2.2.1.trans (by norm_num)⟩
      · have hZ : IsZero32 (getB32 fwd4.2.2 i) := hRec4.2.2 i (by omega)
        exact ⟨hZ.1, by rw [hZ.2, abs_zero]; norm_num⟩)
    (fun i _ hO => hRec4.2.2 i hO) a2
  have hQ4MemAbs : |∑ k ∈ Finset.range 8,
      numerical32 (getB32 s4.memHead.wMem (a2.val * 16 + 2 * k)) *
        numerical32 (getB32 fwd4.2.2 (2 * k))| ≤ 34 / 1000 := by
    calc |∑ k ∈ Finset.range 8, _|
        ≤ ∑ k ∈ Finset.range 8,
            |numerical32 (getB32 s4.memHead.wMem (a2.val * 16 + 2 * k)) *
              numerical32 (getB32 fwd4.2.2 (2 * k))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range 8, (892 / 10000) * ((330 / 1000) * initGateUpper (2 * k)) :=
          Finset.sum_le_sum fun k hk => by
            have hk8 := Finset.mem_range.mp hk
            rw [abs_mul]
            exact mul_le_mul (hWMem4B _) (hFwd4 (2 * k) (by omega) (by omega)).2.2.2.2.2.2.2.2.1
              (abs_nonneg _) (by norm_num)
      _ = (892 / 10000) * (330 / 1000) * (145 / 128) := by
          have : ∀ k, (892 / 10000 : ℚ) * ((330 / 1000) * initGateUpper (2 * k)) =
              ((892 / 10000) * (330 / 1000)) * initGateUpper (2 * k) := fun _ => by ring
          simp_rw [this, ← Finset.mul_sum, sum_initGateUpper]
      _ ≤ 34 / 1000 := by norm_num
  have hQ4MemHiSF : same = false →
      ∑ k ∈ Finset.range 8,
        numerical32 (getB32 s4.memHead.wMem (a2.val * 16 + 2 * k)) *
          numerical32 (getB32 fwd4.2.2 (2 * k)) ≤ 21 / 1000 := by
    intro hSF
    calc ∑ k ∈ Finset.range 8,
          numerical32 (getB32 s4.memHead.wMem (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 fwd4.2.2 (2 * k))
        ≤ ∑ k ∈ Finset.range 8,
            ((885 / 10000) * ((160 / 1000) * initGateUpper (2 * k) + 22 / 10000) +
             ((11 / 10000) * initGateUpper (2 * k) + 1 / 100000) * (155 / 1000)) :=
          Finset.sum_le_sum fun k hk => by
            have hk8 := Finset.mem_range.mp hk
            have hW := s0Sign_wMem0 a0 hit1 wMem0 hInitW (2 * k) (by omega) (by omega)
            have hF := hFwd4 (2 * k) (by omega) (by omega)
            have hDW := abs_le.mp (hSt4.wMemA2 (2 * k) (by omega) (by omega))
            have hDiffP : |(numerical32 (getB32 s4.memHead.wMem (a2.val * 16 + 2 * k)) -
                numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                numerical32 (getB32 fwd4.2.2 (2 * k))| ≤
                ((11 / 10000) * initGateUpper (2 * k) + 1 / 100000) * (155 / 1000) := by
              rw [abs_mul]
              exact mul_le_mul (hSt4.wMemA2 (2 * k) (by omega) (by omega)) hF.2.2.2.2.2.2.2.2.2.1
                (abs_nonneg _) (by
                  have hIU : 0 ≤ initGateUpper (2 * k) := by
                    linarith [(g0Val_bounds (2 * k) (by omega) (by omega)).1,
                      (g0Val_bounds (2 * k) (by omega) (by omega)).2.1]
                  linarith)
            have hBaseP : numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                numerical32 (getB32 fwd4.2.2 (2 * k)) ≤
                (885 / 10000) * ((160 / 1000) * initGateUpper (2 * k) + 22 / 10000) := by
              by_cases hBig : 1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))|
              · have hHHi := (hF.2.2.2.2.2.2.2.2.2.2 hBig).2 hSF
                have hS2 : s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k) = 1 := by
                  rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with h | h <;> rw [h] <;> norm_num
                have hProd : numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                    numerical32 (getB32 fwd4.2.2 (2 * k)) =
                    (s0Sign a0 hit1 wMem0 (2 * k) * numerical32 (getB32 wMem0 (a2.val * 16 + 2 *
                      k))) *
                    (s0Sign a0 hit1 wMem0 (2 * k) * numerical32 (getB32 fwd4.2.2 (2 * k))) := by
                  calc numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                        numerical32 (getB32 fwd4.2.2 (2 * k))
                      = (s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k)) *
                        (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                         numerical32 (getB32 fwd4.2.2 (2 * k))) := by rw [hS2, one_mul]
                    _ = _ := by ring
                rw [hProd]
                have hWLo := hW.2.2.2.2.2.2.1
                have hWA2 : s0Sign a0 hit1 wMem0 (2 * k) * numerical32 (getB32 wMem0 (a2.val * 16 +
                  2 * k)) ≤
                    885 / 10000 := by
                  have hB : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))| ≤ 885 / 10000 := by
                    cases hit1 <;> simp only [a2, Bool.false_eq_true, ↓reduceIte]
                    · exact hW.2.2.2.1
                    · exact hW.2.2.1
                  rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with hS | hS <;>
                    (rw [hS]; have hB' := abs_le.mp hB; simp only [one_mul, neg_mul]
                     linarith only [hB'.1, hB'.2])
                have hG0 := g0Val_bounds (2 * k) (by omega) (by omega)
                have hSub1 : (1 - (g0Val (2 * k) / (112 / 100) - 1 / 100000)) *
                    ((160 / 1000) * initGateUpper (2 * k)) + 22 / 10000 ≤
                    (160 / 1000) * initGateUpper (2 * k) + 22 / 10000 := by
                  nlinarith only [hG0.1, hG0.2.1]
                have hIU : 0 ≤ initGateUpper (2 * k) := by
                  linarith only [hG0.1, hG0.2.1]
                dsimp only [a2] at hWLo hWA2 ⊢
                nlinarith only [hHHi.2, hSub1, hWLo, hWA2, hBig, hIU]
              · have hWLe : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))| ≤
                    1 / 100 + 1 / 100000 := by
                  have h1 := hW.2.2.2.2.2.2.1; have h2 := hW.2.2.2.2.2.2.2.1
                  have hLt : |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))| < 1 / 100 :=
                    lt_of_not_ge hBig
                  have hAbsNn : 0 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))| :=
                    abs_nonneg _
                  dsimp only [a2] at h1 h2 ⊢
                  rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with hS | hS <;>
                    (rw [hS] at h1 h2; simp only [one_mul, neg_mul] at h1 h2
                     rw [abs_le]; constructor <;> linarith only [h1, h2, hLt, hAbsNn])
                have hP : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                    numerical32 (getB32 fwd4.2.2 (2 * k))| ≤
                    (1 / 100 + 1 / 100000) * ((330 / 1000) * initGateUpper (2 * k)) := by
                  rw [abs_mul]
                  exact mul_le_mul hWLe hF.2.2.2.2.2.2.2.2.1 (abs_nonneg _) (by norm_num)
                have hIU : 0 ≤ initGateUpper (2 * k) := by
                  linarith only [(g0Val_bounds (2 * k) (by omega) (by omega)).1,
                    (g0Val_bounds (2 * k) (by omega) (by omega)).2.1]
                linarith only [(abs_le.mp hP).2, hIU]
            linarith only [(abs_le.mp hDiffP).2, hBaseP]
      _ = (885 / 10000) * (160 / 1000) * (145 / 128) + 8 * ((885 / 10000) * (22 / 10000)) +
          (11 / 10000) * (155 / 1000) * (145 / 128) + 8 * ((1 / 100000) * (155 / 1000)) := by
          have hSplit : ∀ k, (885 / 10000 : ℚ) * ((160 / 1000) * initGateUpper (2 * k) +
            22 / 10000) +
              ((11 / 10000) * initGateUpper (2 * k) + 1 / 100000) * (155 / 1000) =
              ((885 / 10000) * (160 / 1000) + (11 / 10000) * (155 / 1000)) * initGateUpper (2 * k) +
              ((885 / 10000) * (22 / 10000) + (1 / 100000) * (155 / 1000)) := fun _ => by ring
          simp_rw [hSplit, Finset.sum_add_distrib, ← Finset.mul_sum, sum_initGateUpper,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ 21 / 1000 := by norm_num
  have hS4Learn := hS4Step.2.2.2.2.2.2.2 pr4 hSt4.prev
  have hBias4B := r2a2BiasScalarStep_from_one_bounds binaryProbeWireInterface
    (getB32 s4.head.wBias a2.val) (getB32 s4.head.betaBias a2.val)
    (getB32 s4.head.hBias a2.val) (getB32 s4.head.vBias a2.val) rew4
    (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4
      (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4 fwd4.2.2).val.1
      fwd4.2.2).val a2.val)
    pr4.base.qVal (hBias4All a2).1 (hBias4All a2).2
    hSt4.bBiasA2F (by linarith [hSt4.bBiasA2B.1, bBias_init_val])
    (by
      have hM : (-253 / 100 : ℚ) ≤ numerical32 r2a2BetaBiasMaxConst := by
        have h1 : (⟨0xc021eb85⟩ : Binary32).less r2a2BetaBiasMaxConst = true := by decide
        have hF : (⟨0xc021eb85⟩ : Binary32).Finite := by decide
        have hV : (-253 / 100 : ℚ) ≤ numerical32 ⟨0xc021eb85⟩ := by
          change (-253 / 100 : ℚ) ≤ (-1 : ℚ) * 10611589 * (2 : ℚ) ^ (-22 : Int); norm_num
        rw [numerical32_less _ _ hF (by decide), decide_eq_true_eq] at h1; linarith
      linarith [hSt4.bBiasA2B.2, bBias_init_val, hM])
    hRew4 hQ4Eval.1 (by
      have h1 := abs_le.mp hQ4Eval.2; have h2 := abs_le.mp hQ4MemAbs
      have h3 : |numerical32 (getB32 s4.head.wBias a2.val)| ≤ 1 := by
        cases hS : same <;> cases hH : hit1
        · have hB := hSt4.wBiasA2B.2.2.2 hS hH; rw [abs_le]; constructor <;> linarith
        · have hB := hSt4.wBiasA2B.2.2.1 hS hH; rw [abs_le]; constructor <;> linarith
        · have hB := hSt4.wBiasA2B.2.1 hS hH; rw [abs_le]; constructor <;> linarith
        · have hB := hSt4.wBiasA2B.1 hS hH; rw [abs_le]; constructor <;> linarith
      have h3' := abs_le.mp h3
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3'.1, h3'.2])
    hSt4.prQValF (by
      cases hH : hit1
      · have h1 := hSt4.prQValB.2 hH; rw [abs_le]; constructor <;> linarith
      · have h1 := hSt4.prQValB.1 hH; rw [abs_le]; constructor <;> linarith)
    (dLo := -(91 / 1000)) (dHi := 91 / 1000) (by norm_num) (by norm_num)
    (by linarith [hSt4.bBiasA2B.1]) (by linarith [hSt4.bBiasA2B.2])
  set td4 := (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps
    ((applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s4.cfg) s4.cfg.baseCfg
        s4.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p4.reward)).2.add
      ((s4.cfg.baseCfg.gamma.mul (getB32 (Acorn.Cslu.evalQValuesCsluCosted
          Acorn.Cslu.defaultCsluOps s4 obs4
          (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4 fwd4.2.2).val.1
          fwd4.2.2).val
          (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps s4.cfg.baseCfg
            (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4
              (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4 fwd4.2.2).val.1
              fwd4.2.2).val p4.available s4.actRng).val.1.val)).sub pr4.base.qVal))).project
    Acorn.Cslu.defaultTdClip
  have hS4MemL := csluStep_zeroObs_mem_cfg s4 p4 hSt4.inv (by rw [hSt4.stepCnt]; decide)
    (binaryProbePercept_empty_obs p4).1 (binaryProbePercept_empty_obs p4).2 pr4 hSt4.prev
    s5 obs4 fwd4 td4 (congrArg Prod.snd hR5Def) rfl rfl rfl
  have hTd4Val : td4 = (admit32 (rew4.add ((defaultGamma.mul
      (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4 fwd4.2.2).val.1
        fwd4.2.2).val a2.val)).sub pr4.base.qVal))).project ⟨0x43800000⟩ := by
    have hRn4 : applyRewNorm (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s4.cfg)
        s4.cfg.baseCfg s4.sigmaR (Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps p4.reward) =
        (Binary32.one, rew4) := by
      rw [hSt4.inv.cfg_eq, hSt4.sigmaR]
      exact applyRewNorm_from_one binaryProbeWireInterface rew4 hRew4
    have hActIdx : (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps s4.cfg.baseCfg
        (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4
          (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4 fwd4.2.2).val.1
          fwd4.2.2).val p4.available s4.actRng).val.1.val = a2.val := congrArg Fin.val hSel4
    have hG4 : s4.cfg.baseCfg.gamma = defaultGamma := by rw [hSt4.inv.cfg_eq]; rfl
    dsimp only [td4]; rw [hRn4, hActIdx, hG4]; rfl
  have hTd4F : td4.Finite := by rw [hTd4Val]; exact hBias4B.2.1
  have hTd4All := rs_td4_arith same hit1 _ _ _ _ _ _
      (by have h := hBias4B.2.2.1; rwa [← hTd4Val] at h)
      hQ4Eval.2 hQ4MemAbs
      (fun hS => by subst hS; exact one32_val)
      (fun hS => by subst hS; exact negOne32_val)
      hQ4MemHiSF hSt4.wBiasA2B.1 hSt4.wBiasA2B.2.1 hSt4.wBiasA2B.2.2.1 hSt4.wBiasA2B.2.2.2
      hSt4.prQValB.1 hSt4.prQValB.2
  have hTd4Bnd : (same = true → 98 / 100 ≤ numerical32 td4 ∧ numerical32 td4 ≤ 116 / 100) ∧
      (same = false → -(113 / 100) ≤ numerical32 td4 ∧ numerical32 td4 ≤ -(10225 / 10000)) :=
    ⟨hTd4All.1, hTd4All.2.1⟩
  have hTd4Abs : |numerical32 td4| ≤ 116 / 100 := by
    cases hS : same
    · have h1 := hTd4Bnd.2 hS; rw [abs_le]; constructor <;> linarith
    · have h1 := hTd4Bnd.1 hS; rw [abs_le]; constructor <;> linarith
  have hB4Eq : r2a2BiasScalarStep s4.sigmaR (getB32 s4.head.wBias pr4.base.action.val)
      (getB32 s4.head.betaBias pr4.base.action.val) (getB32 s4.head.hBias pr4.base.action.val)
      (getB32 s4.head.vBias pr4.base.action.val) p4.reward
      (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4
        (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4 fwd4.2.2).val.1
        fwd4.2.2).val
        (@selectActionRawCosted binaryProbeWireInterface defaultR2A2CapOps s4.cfg.baseCfg
          (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4
            (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4 fwd4.2.2).val.1
            fwd4.2.2).val p4.available s4.actRng).val.1.val)
      pr4.base.qVal =
      r2a2BiasScalarStep Binary32.one (getB32 s4.head.wBias a2.val) (getB32 s4.head.betaBias a2.val)
        (getB32 s4.head.hBias a2.val) (getB32 s4.head.vBias a2.val) rew4
        (getB32 (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4
          (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s4 obs4 fwd4.2.2).val.1
          fwd4.2.2).val a2.val) pr4.base.qVal := by
    rw [hSt4.sigmaR, hSt4.prAct, hSel4]; rfl
  obtain ⟨effA4, hEL4, _, hEU4, hWE4⟩ := hBias4B.2.2.2.2.2.2.2.2.2.2
  rw [← hTd4Val] at hWE4
  have hEL4C : (5186 / 100000 : ℚ) ≤ effA4 := by
    have hC : (5186 / 100000 : ℚ) ≤ min ((1 / 16 : ℚ) * (1 + (-(91 / 1000) - 91 / 1000) / 4) ^ 4 -
        1 / 100000) (799 / 10000) := by norm_num
    exact hC.trans hEL4
  have hEU4C : effA4 ≤ 754 / 10000 := by
    have hC : min (801 / 10000 : ℚ)
        ((1 / 16 : ℚ) * ((1 - (91 / 1000 + 91 / 1000) / 4)⁻¹) ^ 4 + 1 / 100000) ≤ 754 / 10000 := by
      norm_num
    exact hEU4.trans hC
  have hWBias5A2 :
      let wA2 := numerical32 (getB32 s5.head.wBias a2.val)
      (same = true → hit1 = true → 167 / 1000 ≤ wA2 ∧ wA2 ≤ 225 / 1000) ∧
      (same = true → hit1 = false → 104 / 1000 ≤ wA2 ∧ wA2 ≤ 163 / 1000) ∧
      (same = false → hit1 = true → -(96 / 1000) ≤ wA2 ∧ wA2 ≤ -(46 / 1000)) ∧
      (same = false → hit1 = false → -(160 / 1000) ≤ wA2 ∧ wA2 ≤ -(108 / 1000)) := by
    dsimp only [a2]; rw [← hSt4.prAct, hS4Learn.2.1, hB4Eq]
    exact rs_wbias5_arith same hit1 _ _ _ _ hWE4 hEL4C hEU4C hTd4Bnd.1 hTd4Bnd.2
      hTd4All.2.2.1 hTd4All.2.2.2
      hSt4.wBiasA2B.1 hSt4.wBiasA2B.2.1 hSt4.wBiasA2B.2.2.1 hSt4.wBiasA2B.2.2.2
  have hOth4 := hS4Learn.2.2.2.2.2.1 (otherFin2 a2) (by rw [hSt4.prAct]; exact otherFin2_ne a2)
  obtain ⟨hWMem5Oth, hWMem5A2, hBMem5, hBg5, hBv5, hEBg5, hEBv5, hEBgSz5, hEBvSz5, hVBv5, hBig5⟩ :=
    cslu_rs_step4_mem hSt4 hS4Mem.1 hTd4F hTd4Bnd hS4MemL hS4Step.2.2.2.2.1
      hS4Learn.2.2.2.2.2.2.2.1 (fun i hi => (hRec4.1 i hi).2.1) hWMem4B hFwd4
  obtain ⟨pr5, hPr5Eq, hPr5Act, hPr5Q, hPr5H⟩ := hS4Step.2.2.2.2.2.1
  refine ⟨hAct4, pr5,
    { inv := hS4Step.2.1
      stepCnt := by rw [hS4Step.2.2.2.1, hSt4.stepCnt]
      rng := by rw [hS4Step.2.2.1, hSt4.rng, ← Rng.advance_add]
      sigmaR := by rw [hS4Learn.1, hB4Eq]; exact hBias4B.1
      prev := hPr5Eq
      prAct := hPr5Act.trans hSel4
      prPrevH := hPr5H.trans hS4Step.2.2.2.2.1.symm
      wBiasA2F := by rw [← hSt4.prAct, hS4Learn.2.1, hB4Eq]; exact hBias4B.2.2.2.1
      wBiasA2B := hWBias5A2
      wBiasOthF := by rw [hOth4.1]; exact hSt4.wBiasOthF
      wBiasOthB := by dsimp only; rw [hOth4.1]; exact hSt4.wBiasOthB
      bBiasA2F := by rw [← hSt4.prAct, hS4Learn.2.2.1, hB4Eq]; exact hBias4B.2.2.2.2.1
      bBiasA2B := by
        rw [← hSt4.prAct, hS4Learn.2.2.1, hB4Eq]
        have h1 := hBias4B.2.2.2.2.2.2.2.2.2.1 (by linarith [hSt4.bBiasA2B.2, bBias_init_val])
        constructor <;> linarith [h1.1, h1.2, hSt4.bBiasA2B.1, hSt4.bBiasA2B.2]
      bBiasOthF := by rw [hOth4.2.1]; exact hSt4.bBiasOthF
      bBiasOthV := by rw [hOth4.2.1]; exact hSt4.bBiasOthV
      prQValF := by rw [hPr5Q, hSel4]; exact hQ4Eval.1
      prQValAbs := by
        rw [hPr5Q, hSel4]
        have h1 := abs_le.mp hQ4Eval.2; have h2 := abs_le.mp hQ4MemAbs
        have hW : |numerical32 (getB32 s4.head.wBias a2.val)| ≤ 134 / 1000 := by
          cases hS : same <;> cases hH : hit1
          · have := hSt4.wBiasA2B.2.2.2 hS hH; rw [abs_le]; constructor <;> linarith
          · have := hSt4.wBiasA2B.2.2.1 hS hH; rw [abs_le]; constructor <;> linarith
          · have := hSt4.wBiasA2B.2.1 hS hH; rw [abs_le]; constructor <;> linarith
          · have := hSt4.wBiasA2B.1 hS hH; rw [abs_le]; constructor <;> linarith
        have hW' := abs_le.mp hW; rw [abs_le]; constructor <;> linarith
      prQDiff := by
        dsimp only; rw [hPr5Q, hSel4, ← hSt4.prAct, hS4Learn.2.1, hB4Eq, hS4Step.2.2.2.2.1,
          hSt4.prAct]
        have h1 := abs_le.mp hQ4Eval.2; have hW := abs_le.mp hWE4
        constructor
        · intro hS; have hT := hTd4Bnd.1 hS; have hQA := abs_le.mp hQ4MemAbs
          nlinarith [hEL4C, hT.1, h1.2, hW.1, hQA.2]
        · intro hS; have hT := hTd4Bnd.2 hS
          have hD := abs_le.mp (cslu_rs_step4_diffSum s4.memHead.wMem wMem0 fwd4.2.2 hSt4.wMemA2
            (fun i hi hEv => (hFwd4 i hi hEv).2.2.2.2.2.2.2.2.2.1))
          nlinarith [hEL4C, hT.2, h1.1, hW.2, hD.1]
      wMemOth := hWMem5Oth
      wMemA2 := hWMem5A2
      betaMem := hBMem5
      bg := hBg5
      bv := hBv5
      hCur := fun i hi hEv => by
        rw [hS4Step.2.2.2.2.1]
        exact ⟨(hFwd4 i hi hEv).2.2.2.2.2.2.2.1, (hFwd4 i hi hEv).2.2.2.2.2.2.2.2.1,
          (hFwd4 i hi hEv).2.2.2.2.2.2.2.2.2.1⟩
      eBg := hEBg5
      eBv := hEBv5
      eBgSz := hEBgSz5
      eBvSz := hEBvSz5
      vBv := hVBv5
      bigW0 := hBig5 }⟩


end AcornVerif.V2.CsluRegimeShift
