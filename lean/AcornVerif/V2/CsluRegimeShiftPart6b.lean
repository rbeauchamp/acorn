module

public import AcornVerif.V2.CsluRegimeShiftPart6
public import AcornVerif.V2.CsluRegimeShiftPart6b1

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

theorem cslu_rs_step6_pad_and_step7_select {seed : UInt64} {a0 : Fin 2} {hit1 same : Bool}
    {s6 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr6 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt6 : RsCsluState6 seed a0 hit1 same s6 pr6)
    (hNo7 : seedExploresAt 7 csluSeedToRng seed = false) :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let p6 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (singletonMask2 a2) Binary32.zero
    let pAll0 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
    let r7 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s6 p6
    let target : Fin 2 := if hit1 == same then a0 else otherFin2 a0
    r7.1 = a2 ∧
    (Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r7.2 pAll0).1 = target := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  let target : Fin 2 := if hit1 == same then a0 else otherFin2 a0
  let p6 : PolyPercept binaryProbeWireInterface.iface :=
    csluRegimeShiftPercept (singletonMask2 a2) Binary32.zero
  let pAll0 : PolyPercept binaryProbeWireInterface.iface :=
    csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
  obtain ⟨hAct6, hSt7⟩ := cslu_rs_step6_pad hSt6
  set s7 := (Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s6 p6).2
  have hS7Step := csluStep_zeroObs_inv binaryProbeWireInterface s7 pAll0 hSt7.inv
    (by rw [hSt7.stepCnt]; decide) (binaryProbePercept_empty_obs pAll0).1
    (binaryProbePercept_empty_obs pAll0).2
    (fun a => ⟨(hSt7.wBiasAll a).1, (hSt7.wBiasAll a).2.trans (by norm_num)⟩)
    (fun i hi => ⟨(hSt7.bv i hi).1, (hSt7.bv i hi).2.trans (by norm_num)⟩)
  set obs7 := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s7.cfg)
    s7.cfg.baseCfg pAll0.obs).val
  set fwd7 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s7.cfg s7.mem obs7).val
  obtain ⟨hFwd7, hQ7Eval, hQ7Abs⟩ := cslu_rs_step7_fwd_eval hSt7
  have hNoExp7 := noExp_of_seedExploresAt_cslu s7 hSt7.inv.cfg_eq hSt7.rng hNo7
  refine ⟨hAct6, ?_⟩
  rw [show (Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s7 pAll0).1 =
    (Acorn.Cslu.csluStep binaryProbeWireInterface s7 pAll0).1 from
      congrArg Prod.fst (csluWireFactory_step_eq binaryProbeWireInterface s7 pAll0), hS7Step.1]
  refine select_unique_arm_cslu binaryProbeWireInterface rfl target s7 _ hSt7.inv.cfg_eq hNoExp7
    (fun a => (hQ7Eval a).1) (fun a hNe => ?_)
  have hEqO : a = otherFin2 target := (fin2_eq_or_eq_other target a).resolve_left hNe
  subst hEqO
  refine ⟨?_, hQ7Abs target, hQ7Abs (otherFin2 target)⟩
  have hTargetEq : target = if same then a2 else otherFin2 a2 := by
    cases hit1 <;> cases same <;> simp [target, a2, otherFin2_other]
  rw [hTargetEq]
  cases hS : same
  · simp only [Bool.false_eq_true, ↓reduceIte, otherFin2_other]
    have hQA := abs_le.mp (hQ7Eval a2).2; have hQO := abs_le.mp (hQ7Eval (otherFin2 a2)).2
    have hWB := hSt7.wBiasGap.2 hS
    have hMemAdv : (∑ k ∈ Finset.range 8,
          numerical32 (getB32 s7.memHead.wMem (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 fwd7.2.2 (2 * k))) -
        (∑ k ∈ Finset.range 8,
          numerical32 (getB32 s7.memHead.wMem ((otherFin2 a2).val * 16 + 2 * k)) *
            numerical32 (getB32 fwd7.2.2 (2 * k))) ≤ 37 / 1000 := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ k ∈ Finset.range 8, _
          ≤ ∑ k ∈ Finset.range 8,
              ((1771 / 10000) * rsH7Upper (2 * k) +
               ((162 / 10000) * initGateUpper (2 * k) + 4 / 100000) * (306 / 1000)) :=
            Finset.sum_le_sum fun k hk => by
              have hk8 := Finset.mem_range.mp hk
              have hW := s0Sign_wMem0 a0 hit1 wMem0 hInitW (2 * k) (by omega) (by omega)
              have hF := hFwd7 (2 * k) (by omega) (by omega)
              have hDW := hSt7.wMemA2 (2 * k) (by omega) (by omega)
              rw [hSt7.wMemOth (2 * k) (by omega)]
              have hId : numerical32 (getB32 s7.memHead.wMem (a2.val * 16 + 2 * k)) *
                  numerical32 (getB32 fwd7.2.2 (2 * k)) -
                  numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k)) *
                  numerical32 (getB32 fwd7.2.2 (2 * k)) =
                  (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) -
                   numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k))) *
                    numerical32 (getB32 fwd7.2.2 (2 * k)) +
                  (numerical32 (getB32 s7.memHead.wMem (a2.val * 16 + 2 * k)) -
                   numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                    numerical32 (getB32 fwd7.2.2 (2 * k)) := by ring
              rw [hId]
              have hP2 : |(numerical32 (getB32 s7.memHead.wMem (a2.val * 16 + 2 * k)) -
                  numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                  numerical32 (getB32 fwd7.2.2 (2 * k))| ≤
                  ((162 / 10000) * initGateUpper (2 * k) + 4 / 100000) * (306 / 1000) := by
                rw [abs_mul]; exact mul_le_mul hDW hF.2.2.1 (abs_nonneg _) (by
                  have hIU : 0 ≤ initGateUpper (2 * k) := by
                    linarith [(g0Val_bounds (2 * k) (by omega) (by omega)).1,
                      (g0Val_bounds (2 * k) (by omega) (by omega)).2.1]
                  linarith)
              have hP1 : (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) -
                  numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k))) *
                  numerical32 (getB32 fwd7.2.2 (2 * k)) ≤
                  (1771 / 10000) * rsH7Upper (2 * k) := by
                by_cases hBig : 1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))|
                · have hH7 := (hF.2.2.2 hBig).2 hS
                  have hS2 : s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k) = 1 := by
                    rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with h | h <;> rw [h] <;> norm_num
                  have hProd : (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) -
                      numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k))) *
                      numerical32 (getB32 fwd7.2.2 (2 * k)) =
                      (s0Sign a0 hit1 wMem0 (2 * k) * (numerical32 (getB32 wMem0 (a2.val * 16 + 2 *
                        k)) -
                       numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k)))) *
                      (s0Sign a0 hit1 wMem0 (2 * k) * numerical32 (getB32 fwd7.2.2 (2 * k))) := by
                    calc _ = (s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k)) *
                          ((numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) -
                            numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k))) *
                           numerical32 (getB32 fwd7.2.2 (2 * k))) := by rw [hS2, one_mul]
                      _ = _ := by ring
                  rw [hProd]
                  have hPos7 : 0 ≤ rsH7Upper (2 * k) := by
                    have hC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
                      omega
                    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                      (unfold rsH7Upper; norm_num)
                  have hDLo : 0 ≤ s0Sign a0 hit1 wMem0 (2 * k) *
                      (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) -
                       numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k))) := by
                    have h1 := hW.2.2.2.2.2.2.1; have h4 := hW.2.2.2.2.2.2.2.2.2
                    rw [mul_sub]; dsimp only [a2]; linarith only [hBig, h1, h4]
                  have hDHi : s0Sign a0 hit1 wMem0 (2 * k) *
                      (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) -
                       numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k))) ≤
                         1771 / 10000 := by
                    have h2 := hW.2.2.2.2.2.2.2.1; have h3 := hW.2.2.2.2.2.2.2.2.1
                    rw [mul_sub]; dsimp only [a2]; linarith only [hW.2.2.1, h2, h3]
                  nlinarith only [hDLo, hDHi, hH7, hPos7]
                · have hDA : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) -
                      numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k))| ≤ 201 / 10000 :=
                        by
                    have hLt : |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))| < 1 / 100 :=
                      lt_of_not_ge hBig
                    have hAbsNn := abs_nonneg (numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k)))
                    rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with hSC | hSC <;>
                      (have h1 := hW.2.2.2.2.2.2.1; have h2 := hW.2.2.2.2.2.2.2.1
                       have h3 := hW.2.2.2.2.2.2.2.2.1; have h4 := hW.2.2.2.2.2.2.2.2.2
                       rw [hSC] at h1 h2 h3 h4; simp only [one_mul, neg_mul] at h1 h2 h3 h4
                       dsimp only [a2] at h1 h2 h3 h4 ⊢
                       rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4, hLt, hAbsNn])
                  have hHMin : |numerical32 (getB32 fwd7.2.2 (2 * k))| ≤
                      min (306 / 1000) ((1300 / 1000) * initGateUpper (2 * k)) :=
                    le_min hF.2.2.1 hF.2.1
                  have hP := mul_le_mul hDA hHMin (abs_nonneg _) (by norm_num)
                  rw [← abs_mul] at hP
                  exact (abs_le.mp hP).2.trans (rsSmallH7_le_big k hk8)
              linarith [(abs_le.mp hP2).2, hP1]
        _ = (1771 / 10000) * (174 / 1000) +
            (162 / 10000) * (306 / 1000) * (145 / 128) + 8 * ((4 / 100000) * (306 / 1000)) := by
            have hSp : ∀ k, (1771 / 10000 : ℚ) * rsH7Upper (2 * k) +
                ((162 / 10000) * initGateUpper (2 * k) + 4 / 100000) * (306 / 1000) =
                ((1771 / 10000) * rsH7Upper (2 * k) +
                 ((162 / 10000) * (306 / 1000)) * initGateUpper (2 * k)) +
                (4 / 100000) * (306 / 1000) := fun _ => by ring
            simp_rw [hSp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_rsH7Upper,
              sum_initGateUpper,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ 37 / 1000 := by norm_num
    dsimp only [obs7, fwd7, a2] at hQA hQO hMemAdv hWB ⊢
    linarith only [hQA.1, hQA.2, hQO.1, hQO.2, hWB, hMemAdv]
  · simp only [↓reduceIte]
    have hQA := abs_le.mp (hQ7Eval a2).2; have hQO := abs_le.mp (hQ7Eval (otherFin2 a2)).2
    have hWB := hSt7.wBiasGap.1 hS
    have hMemAdv : (∑ k ∈ Finset.range 8,
          numerical32 (getB32 s7.memHead.wMem ((otherFin2 a2).val * 16 + 2 * k)) *
            numerical32 (getB32 fwd7.2.2 (2 * k))) -
        (∑ k ∈ Finset.range 8,
          numerical32 (getB32 s7.memHead.wMem (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 fwd7.2.2 (2 * k))) ≤ 95 / 1000 := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ k ∈ Finset.range 8, _
          ≤ ∑ k ∈ Finset.range 8,
              ((1771 / 10000) * (84 / 10000 + (170 / 1000) * ((130 / 100) * initGateUpper (2 * k) +
                1 / 100000)) +
               (201 / 10000) * ((1300 / 1000) * initGateUpper (2 * k)) +
               ((162 / 10000) * initGateUpper (2 * k) + 4 / 100000) * (306 / 1000)) :=
            Finset.sum_le_sum fun k hk => by
              have hk8 := Finset.mem_range.mp hk
              have hW := s0Sign_wMem0 a0 hit1 wMem0 hInitW (2 * k) (by omega) (by omega)
              have hF := hFwd7 (2 * k) (by omega) (by omega)
              have hDW := hSt7.wMemA2 (2 * k) (by omega) (by omega)
              rw [hSt7.wMemOth (2 * k) (by omega)]
              have hId : numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k)) *
                  numerical32 (getB32 fwd7.2.2 (2 * k)) -
                  numerical32 (getB32 s7.memHead.wMem (a2.val * 16 + 2 * k)) *
                  numerical32 (getB32 fwd7.2.2 (2 * k)) =
                  (numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k)) -
                   numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                    numerical32 (getB32 fwd7.2.2 (2 * k)) -
                  (numerical32 (getB32 s7.memHead.wMem (a2.val * 16 + 2 * k)) -
                   numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                    numerical32 (getB32 fwd7.2.2 (2 * k)) := by ring
              rw [hId]
              have hIU : 0 ≤ initGateUpper (2 * k) := by
                linarith [(g0Val_bounds (2 * k) (by omega) (by omega)).1,
                  (g0Val_bounds (2 * k) (by omega) (by omega)).2.1]
              have hP2 : |(numerical32 (getB32 s7.memHead.wMem (a2.val * 16 + 2 * k)) -
                  numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                  numerical32 (getB32 fwd7.2.2 (2 * k))| ≤
                  ((162 / 10000) * initGateUpper (2 * k) + 4 / 100000) * (306 / 1000) := by
                rw [abs_mul]; exact mul_le_mul hDW hF.2.2.1 (abs_nonneg _) (by linarith)
              have hP1 : (numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k)) -
                  numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                  numerical32 (getB32 fwd7.2.2 (2 * k)) ≤
                  (1771 / 10000) * (84 / 10000 + (170 / 1000) * ((130 / 100) * initGateUpper (2 *
                    k) + 1 / 100000)) +
                  (201 / 10000) * ((1300 / 1000) * initGateUpper (2 * k)) := by
                by_cases hBig : 1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))|
                · have hH7Lo := (hF.2.2.2 hBig).1 hS
                  have hS2 : s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k) = 1 := by
                    rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with h | h <;> rw [h] <;> norm_num
                  have hProd : (numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k)) -
                      numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                      numerical32 (getB32 fwd7.2.2 (2 * k)) =
                      (s0Sign a0 hit1 wMem0 (2 * k) * (numerical32 (getB32 wMem0 (a2.val * 16 + 2 *
                        k)) -
                       numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k)))) *
                      (-(s0Sign a0 hit1 wMem0 (2 * k) * numerical32 (getB32 fwd7.2.2 (2 * k)))) :=
                        by
                    calc _ = (s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k)) *
                          ((numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k)) -
                            numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                           numerical32 (getB32 fwd7.2.2 (2 * k))) := by rw [hS2, one_mul]
                      _ = _ := by ring
                  rw [hProd]
                  have hDLo : 0 ≤ s0Sign a0 hit1 wMem0 (2 * k) *
                      (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) -
                       numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k))) := by
                    have h1 := hW.2.2.2.2.2.2.1; have h4 := hW.2.2.2.2.2.2.2.2.2
                    rw [mul_sub]; dsimp only [a2]; linarith only [hBig, h1, h4]
                  have hDHi : s0Sign a0 hit1 wMem0 (2 * k) *
                      (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) -
                       numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k))) ≤
                         1771 / 10000 := by
                    have h2 := hW.2.2.2.2.2.2.2.1; have h3 := hW.2.2.2.2.2.2.2.2.1
                    rw [mul_sub]; dsimp only [a2]; linarith only [hW.2.2.1, h2, h3]
                  nlinarith only [hDLo, hDHi, hH7Lo, hIU]
                · have hDA : |numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k)) -
                      numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))| ≤ 201 / 10000 := by
                    have hLt : |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))| < 1 / 100 :=
                      lt_of_not_ge hBig
                    have hAbsNn := abs_nonneg (numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k)))
                    rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with hSC | hSC <;>
                      (have h1 := hW.2.2.2.2.2.2.1; have h2 := hW.2.2.2.2.2.2.2.1
                       have h3 := hW.2.2.2.2.2.2.2.2.1; have h4 := hW.2.2.2.2.2.2.2.2.2
                       rw [hSC] at h1 h2 h3 h4; simp only [one_mul, neg_mul] at h1 h2 h3 h4
                       dsimp only [a2] at h1 h2 h3 h4 ⊢
                       rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4, hLt, hAbsNn])
                  have hP := mul_le_mul hDA hF.2.1 (abs_nonneg _) (by norm_num)
                  rw [← abs_mul] at hP; nlinarith only [(abs_le.mp hP).2, hIU]
              linarith only [(abs_le.mp hP2).1, hP1]
        _ = 8 * ((1771 / 10000) * (84 / 10000 + (170 / 1000) * (1 / 100000)) + (4 / 100000) *
          (306 / 1000)) +
            ((1771 / 10000) * (170 / 1000) * (130 / 100) + (201 / 10000) * (1300 / 1000) +
             (162 / 10000) * (306 / 1000)) * (145 / 128) := by
            have hSp : ∀ k, (1771 / 10000 : ℚ) * (84 / 10000 + (170 / 1000) * ((130 / 100) *
              initGateUpper (2 * k) + 1 / 100000)) +
                (201 / 10000) * ((1300 / 1000) * initGateUpper (2 * k)) +
                ((162 / 10000) * initGateUpper (2 * k) + 4 / 100000) * (306 / 1000) =
                ((1771 / 10000) * (84 / 10000 + (170 / 1000) * (1 / 100000)) + (4 / 100000) *
                  (306 / 1000)) +
                ((1771 / 10000) * (170 / 1000) * (130 / 100) + (201 / 10000) * (1300 / 1000) +
                 (162 / 10000) * (306 / 1000)) * initGateUpper (2 * k) := fun _ => by ring
            simp_rw [hSp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, ← Finset.mul_sum, sum_initGateUpper]; norm_num
        _ ≤ 95 / 1000 := by norm_num
    dsimp only [obs7, fwd7, a2] at hQA hQO hMemAdv hWB ⊢
    linarith only [hQA.1, hQA.2, hQO.1, hQO.2, hWB, hMemAdv]


end AcornVerif.V2.CsluRegimeShift
