module

public import AcornVerif.V2.CsluRegimeShiftPart5c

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

theorem cslu_rs_step6_fwd {seed : UInt64} {a0 : Fin 2} {hit1 same : Bool}
    {s6 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr6 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt6 : RsCsluState6 seed a0 hit1 same s6 pr6) (p6 : PolyPercept binaryProbeInterface)
    (hTok : p6.obs.tokens = [])
    (hMask : ∀ i : Fin binaryProbeInterface.maxScalars, p6.obs.scalarMask.get i = false) :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    let target : Fin 2 := if hit1 == same then a0 else otherFin2 a0
    let obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s6.cfg)
      s6.cfg.baseCfg p6.obs).val
    let fwd6 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s6.cfg s6.mem obs).val
    let fwdB := (Acorn.Cslu.forwardBankCsluCosted Acorn.Cslu.defaultCsluOps s6 obs fwd6.2.2).val
    let qVals := (Acorn.Cslu.evalQValuesCsluCosted Acorn.Cslu.defaultCsluOps s6 obs fwdB.1
      fwd6.2.2).val
    (∀ i, i < 16 → i % 2 = 0 →
      (getB32 fwd6.2.2 i).Finite ∧
      |numerical32 (getB32 fwd6.2.2 i)| ≤ (890 / 1000) * initGateUpper i ∧
      |numerical32 (getB32 fwd6.2.2 i)| ≤ 256 / 1000 ∧
      |numerical32 (getB32 fwd6.2.2 i) - numerical32 (getB32 s6.mem.dyn.hCur i)| ≤
        (58 / 100) * initGateUpper i + 1 / 100000 ∧
      (1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
        (same = true → -(84 / 10000) - (60 / 1000) * ((124 / 100) * initGateUpper i + 1 / 100000) ≤
          s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd6.2.2 i)) ∧
        (same = false →
          s0Sign a0 hit1 wMem0 i * (numerical32 (getB32 fwd6.2.2 i) -
            numerical32 (getB32 s6.mem.dyn.hCur i)) ≤ (14 / 1000) * initGateUpper i + 1 / 100000 ∧
          s0Sign a0 hit1 wMem0 i * numerical32 (getB32 fwd6.2.2 i) ≤ rsH6Upper i))) ∧
    (∀ a : Fin 2, (getB32 qVals a.val).Finite ∧ |numerical32 (getB32 qVals a.val)| ≤ 4 / 10) ∧
    (1 / 1000 ≤ numerical32 (getB32 qVals target.val) -
        numerical32 (getB32 qVals (otherFin2 target).val)) ∧
    (same = true →
      numerical32 (getB32 qVals a2.val) ≥ numerical32 (getB32 s6.head.wBias a2.val) - 96 / 1000) ∧
    (same = false →
      numerical32 (getB32 qVals a2.val) - numerical32 pr6.base.qVal ≤ 15 / 1000) := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  let target : Fin 2 := if hit1 == same then a0 else otherFin2 a0
  set obs := (encodeObsCosted (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps s6.cfg)
    s6.cfg.baseCfg p6.obs).val
  set fwd6 := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps s6.cfg s6.mem obs).val
  obtain ⟨hFwd6, hWMem6B, hQ6Eval, hQ6MemAbs⟩ := cslu_rs_step6_fwd_eval hSt6 p6 hTok hMask
  have hTargetEq : (if hit1 == same then a0 else otherFin2 a0) =
      if same then a2 else otherFin2 a2 := by
    cases hit1 <;> cases same <;> simp [a2, otherFin2_other]
  refine ⟨hFwd6, fun a => ⟨(hQ6Eval a).1, ?_⟩, ?_, ?_, ?_⟩
  · have h1 := abs_le.mp (hQ6Eval a).2; have h2 := abs_le.mp (hQ6MemAbs a)
    have hWB : |numerical32 (getB32 s6.head.wBias a.val)| ≤ 3 / 10 := by
      rcases fin2_eq_or_eq_other a2 a with rfl | rfl
      · cases hS : same <;> cases hH : hit1
        · have := hSt6.wBiasA2B.2.2.2 hS hH; rw [abs_le]; constructor <;> linarith
        · have := hSt6.wBiasA2B.2.2.1 hS hH; rw [abs_le]; constructor <;> linarith
        · have := hSt6.wBiasA2B.2.1 hS hH; rw [abs_le]; constructor <;> linarith
        · have := hSt6.wBiasA2B.1 hS hH; rw [abs_le]; constructor <;> linarith
      · cases hH : hit1
        · have := abs_le.mp (hSt6.wBiasOthB.2 hH); rw [abs_le]; constructor <;> linarith
        · have := hSt6.wBiasOthB.1 hH; rw [abs_le]; constructor <;> linarith
    have hWB' := abs_le.mp hWB; rw [abs_le]; constructor <;> linarith
  · rw [hTargetEq]
    cases hS : same
    · simp only [Bool.false_eq_true, ↓reduceIte, otherFin2_other]
      have hQA := abs_le.mp (hQ6Eval a2).2; have hQO := abs_le.mp (hQ6Eval (otherFin2 a2)).2
      have hWB : 464 / 10000 ≤ numerical32 (getB32 s6.head.wBias (otherFin2 a2).val) -
          numerical32 (getB32 s6.head.wBias a2.val) := by
        cases hH : hit1
        · have h1 := hSt6.wBiasA2B.2.2.2 hS hH; have h2 := abs_le.mp (hSt6.wBiasOthB.2 hH); linarith
        · have h1 := hSt6.wBiasA2B.2.2.1 hS hH; have h2 := hSt6.wBiasOthB.1 hH; linarith
      have hMemAdv : (∑ k ∈ Finset.range 8,
            numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + 2 * k)) *
              numerical32 (getB32 fwd6.2.2 (2 * k))) -
          (∑ k ∈ Finset.range 8,
            numerical32 (getB32 s6.memHead.wMem ((otherFin2 a2).val * 16 + 2 * k)) *
              numerical32 (getB32 fwd6.2.2 (2 * k))) ≤ 38 / 1000 := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ k ∈ Finset.range 8, _
            ≤ ∑ k ∈ Finset.range 8,
                ((1771 / 10000) * rsH6Upper (2 * k) + 2 / 1000 +
                 ((82 / 10000) * initGateUpper (2 * k) + 3 / 100000) * (256 / 1000)) :=
              Finset.sum_le_sum fun k hk => by
                have hk8 := Finset.mem_range.mp hk
                have hW := s0Sign_wMem0 a0 hit1 wMem0 hInitW (2 * k) (by omega) (by omega)
                have hF := hFwd6 (2 * k) (by omega) (by omega)
                have hDW := hSt6.wMemA2 (2 * k) (by omega) (by omega)
                rw [hSt6.wMemOth (2 * k) (by omega)]
                have hId : numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + 2 * k)) *
                    numerical32 (getB32 fwd6.2.2 (2 * k)) -
                    numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k)) *
                    numerical32 (getB32 fwd6.2.2 (2 * k)) =
                    (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) -
                     numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k))) *
                      numerical32 (getB32 fwd6.2.2 (2 * k)) +
                    (numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + 2 * k)) -
                     numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                      numerical32 (getB32 fwd6.2.2 (2 * k)) := by ring
                rw [hId]
                have hP2 : |(numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + 2 * k)) -
                    numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                    numerical32 (getB32 fwd6.2.2 (2 * k))| ≤
                    ((82 / 10000) * initGateUpper (2 * k) + 3 / 100000) * (256 / 1000) := by
                  rw [abs_mul]; exact mul_le_mul hDW hF.2.2.1 (abs_nonneg _) (by
                    have hIU : 0 ≤ initGateUpper (2 * k) := by
                      linarith [(g0Val_bounds (2 * k) (by omega) (by omega)).1,
                        (g0Val_bounds (2 * k) (by omega) (by omega)).2.1]
                    linarith)
                have hP1 : (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) -
                    numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k))) *
                    numerical32 (getB32 fwd6.2.2 (2 * k)) ≤
                    (1771 / 10000) * rsH6Upper (2 * k) + 2 / 1000 := by
                  have hDiff0 : s0Sign a0 hit1 wMem0 (2 * k) *
                      (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) -
                       numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k))) ≤
                      2 * |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))| + 2 / 100000 := by
                    have h2 := hW.2.2.2.2.2.2.2.1; have h3 := hW.2.2.2.2.2.2.2.2.1
                    rw [mul_sub]; dsimp only [a2]; linarith only [h2, h3]
                  by_cases hBig : 1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))|
                  · have hH6 := ((hF.2.2.2.2 hBig).2 hS).2
                    have hS2 : s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k) = 1 := by
                      rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with h | h <;> rw [h] <;> norm_num
                    have hProd : (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) -
                        numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k))) *
                        numerical32 (getB32 fwd6.2.2 (2 * k)) =
                        (s0Sign a0 hit1 wMem0 (2 * k) * (numerical32 (getB32 wMem0 (a2.val * 16 +
                          2 * k)) -
                         numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k)))) *
                        (s0Sign a0 hit1 wMem0 (2 * k) * numerical32 (getB32 fwd6.2.2 (2 * k))) := by
                      calc _ = (s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k)) *
                            ((numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) -
                              numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k))) *
                             numerical32 (getB32 fwd6.2.2 (2 * k))) := by rw [hS2, one_mul]
                        _ = _ := by ring
                    rw [hProd]
                    have hPos6 : 0 ≤ rsH6Upper (2 * k) := by
                      have hC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
                        omega
                      rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                        (unfold rsH6Upper; norm_num)
                    have hDLo : 0 ≤ s0Sign a0 hit1 wMem0 (2 * k) *
                        (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) -
                         numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k))) := by
                      have h1 := hW.2.2.2.2.2.2.1; have h4 := hW.2.2.2.2.2.2.2.2.2
                      rw [mul_sub]; dsimp only [a2]; linarith only [hBig, h1, h4]
                    nlinarith only [hDiff0, hW.2.2.1, hH6, hPos6, hDLo]
                  · have hDA : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) -
                        numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k))| ≤
                          201 / 10000 := by
                      have hLt : |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))| < 1 / 100 :=
                        lt_of_not_ge hBig
                      have hAbsNn := abs_nonneg (numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k)))
                      rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with hSC | hSC <;>
                        (have h1 := hW.2.2.2.2.2.2.1; have h2 := hW.2.2.2.2.2.2.2.1
                         have h3 := hW.2.2.2.2.2.2.2.2.1; have h4 := hW.2.2.2.2.2.2.2.2.2
                         rw [hSC] at h1 h2 h3 h4; simp only [one_mul, neg_mul] at h1 h2 h3 h4
                         dsimp only [a2] at h1 h2 h3 h4 ⊢
                         rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4, hLt, hAbsNn])
                    have hHMin : |numerical32 (getB32 fwd6.2.2 (2 * k))| ≤
                        min (256 / 1000) ((890 / 1000) * initGateUpper (2 * k)) :=
                      le_min hF.2.2.1 hF.2.1
                    have hP := mul_le_mul hDA hHMin (abs_nonneg _) (by norm_num)
                    rw [← abs_mul] at hP
                    exact (abs_le.mp hP).2.trans (rsSmallH6_le_big k hk8)
                linarith [(abs_le.mp hP2).2, hP1]
          _ = (1771 / 10000) * (107 / 1000) + 8 * (2 / 1000) +
              (82 / 10000) * (256 / 1000) * (145 / 128) + 8 * ((3 / 100000) * (256 / 1000)) := by
              have hSp : ∀ k, (1771 / 10000 : ℚ) * rsH6Upper (2 * k) + 2 / 1000 +
                  ((82 / 10000) * initGateUpper (2 * k) + 3 / 100000) * (256 / 1000) =
                  ((1771 / 10000) * rsH6Upper (2 * k) +
                   ((82 / 10000) * (256 / 1000)) * initGateUpper (2 * k)) +
                  (2 / 1000 + (3 / 100000) * (256 / 1000)) := fun _ => by ring
              simp_rw [hSp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_rsH6Upper,
                sum_initGateUpper,
                Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ 38 / 1000 := by norm_num
      linarith
    · simp only [↓reduceIte]
      have hQA := abs_le.mp (hQ6Eval a2).2; have hQO := abs_le.mp (hQ6Eval (otherFin2 a2)).2
      have hWB : 157 / 1000 ≤ numerical32 (getB32 s6.head.wBias a2.val) -
          numerical32 (getB32 s6.head.wBias (otherFin2 a2).val) := by
        cases hH : hit1
        · have h1 := hSt6.wBiasA2B.2.1 hS hH; have h2 := abs_le.mp (hSt6.wBiasOthB.2 hH); linarith
        · have h1 := hSt6.wBiasA2B.1 hS hH; have h2 := hSt6.wBiasOthB.1 hH; linarith
      have hMemAdv : (∑ k ∈ Finset.range 8,
            numerical32 (getB32 s6.memHead.wMem ((otherFin2 a2).val * 16 + 2 * k)) *
              numerical32 (getB32 fwd6.2.2 (2 * k))) -
          (∑ k ∈ Finset.range 8,
            numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + 2 * k)) *
              numerical32 (getB32 fwd6.2.2 (2 * k))) ≤ 50 / 1000 := by
        rw [← Finset.sum_sub_distrib]
        calc ∑ k ∈ Finset.range 8, _
            ≤ ∑ k ∈ Finset.range 8,
                ((1771 / 10000) * (84 / 10000 + (60 / 1000) * ((124 / 100) * initGateUpper (2 * k) +
                  1 / 100000)) +
                 (201 / 10000) * ((890 / 1000) * initGateUpper (2 * k)) +
                 ((82 / 10000) * initGateUpper (2 * k) + 3 / 100000) * (256 / 1000)) :=
              Finset.sum_le_sum fun k hk => by
                have hk8 := Finset.mem_range.mp hk
                have hW := s0Sign_wMem0 a0 hit1 wMem0 hInitW (2 * k) (by omega) (by omega)
                have hF := hFwd6 (2 * k) (by omega) (by omega)
                have hDW := hSt6.wMemA2 (2 * k) (by omega) (by omega)
                rw [hSt6.wMemOth (2 * k) (by omega)]
                have hId : numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k)) *
                    numerical32 (getB32 fwd6.2.2 (2 * k)) -
                    numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + 2 * k)) *
                    numerical32 (getB32 fwd6.2.2 (2 * k)) =
                    (numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k)) -
                     numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                      numerical32 (getB32 fwd6.2.2 (2 * k)) -
                    (numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + 2 * k)) -
                     numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                      numerical32 (getB32 fwd6.2.2 (2 * k)) := by ring
                rw [hId]
                have hP2 : |(numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + 2 * k)) -
                    numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                    numerical32 (getB32 fwd6.2.2 (2 * k))| ≤
                    ((82 / 10000) * initGateUpper (2 * k) + 3 / 100000) * (256 / 1000) := by
                  rw [abs_mul]; exact mul_le_mul hDW hF.2.2.1 (abs_nonneg _) (by
                    have hIU : 0 ≤ initGateUpper (2 * k) := by
                      linarith [(g0Val_bounds (2 * k) (by omega) (by omega)).1,
                        (g0Val_bounds (2 * k) (by omega) (by omega)).2.1]
                    linarith)
                have hIU : 0 ≤ initGateUpper (2 * k) := by
                  linarith [(g0Val_bounds (2 * k) (by omega) (by omega)).1,
                    (g0Val_bounds (2 * k) (by omega) (by omega)).2.1]
                have hP1 : (numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k)) -
                    numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                    numerical32 (getB32 fwd6.2.2 (2 * k)) ≤
                    (1771 / 10000) * (84 / 10000 + (60 / 1000) * ((124 / 100) * initGateUpper (2 *
                      k) + 1 / 100000)) +
                    (201 / 10000) * ((890 / 1000) * initGateUpper (2 * k)) := by
                  by_cases hBig : 1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))|
                  · have hH6Lo := (hF.2.2.2.2 hBig).1 hS
                    have hS2 : s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k) = 1 := by
                      rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with h | h <;> rw [h] <;> norm_num
                    have hProd : (numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k)) -
                        numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                        numerical32 (getB32 fwd6.2.2 (2 * k)) =
                        (s0Sign a0 hit1 wMem0 (2 * k) * (numerical32 (getB32 wMem0 (a2.val * 16 +
                          2 * k)) -
                         numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k)))) *
                        (-(s0Sign a0 hit1 wMem0 (2 * k) * numerical32 (getB32 fwd6.2.2 (2 * k)))) :=
                          by
                      calc _ = (s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k)) *
                            ((numerical32 (getB32 wMem0 ((otherFin2 a2).val * 16 + 2 * k)) -
                              numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                             numerical32 (getB32 fwd6.2.2 (2 * k))) := by rw [hS2, one_mul]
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
                    nlinarith only [hDLo, hDHi, hH6Lo, hIU]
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
                    rw [← abs_mul] at hP
                    nlinarith only [(abs_le.mp hP).2, hIU]
                linarith [(abs_le.mp hP2).1, hP1]
          _ = 8 * ((1771 / 10000) * (84 / 10000 + (60 / 1000) * (1 / 100000)) + (3 / 100000) *
            (256 / 1000)) +
              ((1771 / 10000) * (60 / 1000) * (124 / 100) + (201 / 10000) * (890 / 1000) +
               (82 / 10000) * (256 / 1000)) * (145 / 128) := by
              have hSp : ∀ k, (1771 / 10000 : ℚ) * (84 / 10000 + (60 / 1000) * ((124 / 100) *
                initGateUpper (2 * k) + 1 / 100000)) +
                  (201 / 10000) * ((890 / 1000) * initGateUpper (2 * k)) +
                  ((82 / 10000) * initGateUpper (2 * k) + 3 / 100000) * (256 / 1000) =
                  ((1771 / 10000) * (84 / 10000 + (60 / 1000) * (1 / 100000)) + (3 / 100000) *
                    (256 / 1000)) +
                  ((1771 / 10000) * (60 / 1000) * (124 / 100) + (201 / 10000) * (890 / 1000) +
                   (82 / 10000) * (256 / 1000)) * initGateUpper (2 * k) := fun _ => by ring
              simp_rw [hSp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
                nsmul_eq_mul, ← Finset.mul_sum, sum_initGateUpper]; norm_num
          _ ≤ 50 / 1000 := by norm_num
      linarith
  · intro _
    have hQA := abs_le.mp (hQ6Eval a2).2; have hQM := abs_le.mp (hQ6MemAbs a2)
    linarith
  · intro hSF
    subst hSF
    have hQA := abs_le.mp (hQ6Eval a2).2
    have hPr := (hSt6.prQDiff.2 rfl).1
    have hSumDiff := cslu_rs_step6_sumDiff hSt6 fwd6.2.2 (fun i hi hEv =>
      ⟨(hFwd6 i hi hEv).2.2.1, (hFwd6 i hi hEv).2.2.2.1,
        fun hBig => (((hFwd6 i hi hEv).2.2.2.2 hBig).2 rfl).1⟩)
    dsimp only [a2] at hQA hPr hSumDiff ⊢
    linarith only [hQA.2, hPr, hSumDiff]

theorem cslu_rs_step6_all_select {seed : UInt64} {a0 : Fin 2} {hit1 same : Bool}
    {s6 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr6 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt6 : RsCsluState6 seed a0 hit1 same s6 pr6)
    (hNo6 : seedExploresAt 6 csluSeedToRng seed = false) :
    let pAll0 : PolyPercept binaryProbeWireInterface.iface :=
      csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
    let target : Fin 2 := if hit1 == same then a0 else otherFin2 a0
    (Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s6 pAll0).1 = target := by
  dsimp only
  let pAll0 : PolyPercept binaryProbeWireInterface.iface :=
    csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  let target : Fin 2 := if hit1 == same then a0 else otherFin2 a0
  have hBias6All : ∀ a : Fin 2, (getB32 s6.head.wBias a.val).Finite ∧
      |numerical32 (getB32 s6.head.wBias a.val)| ≤ 512 := fun a => by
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
  have hS6 := csluStep_zeroObs_inv binaryProbeWireInterface s6 pAll0 hSt6.inv
    (by rw [hSt6.stepCnt]; decide) (binaryProbePercept_empty_obs pAll0).1
    (binaryProbePercept_empty_obs pAll0).2 hBias6All
    (fun i hi => ⟨(hSt6.bv i hi).1, (hSt6.bv i hi).2.trans (by norm_num)⟩)
  have hF6 := cslu_rs_step6_fwd hSt6 pAll0 (binaryProbePercept_empty_obs pAll0).1
    (binaryProbePercept_empty_obs pAll0).2
  have hNoExp6 := noExp_of_seedExploresAt_cslu s6 hSt6.inv.cfg_eq hSt6.rng hNo6
  rw [show (Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s6 pAll0).1 =
    (Acorn.Cslu.csluStep binaryProbeWireInterface s6 pAll0).1 from
      congrArg Prod.fst (csluWireFactory_step_eq binaryProbeWireInterface s6 pAll0), hS6.1]
  refine select_unique_arm_cslu binaryProbeWireInterface rfl target s6 _ hSt6.inv.cfg_eq hNoExp6
    (fun a => (hF6.2.1 a).1) (fun a hNe => ?_)
  have hEqO : a = otherFin2 target := (fin2_eq_or_eq_other target a).resolve_left hNe
  subst hEqO
  exact ⟨hF6.2.2.1, (hF6.2.1 target).2.trans (by norm_num),
    (hF6.2.1 (otherFin2 target)).2.trans (by norm_num)⟩


end AcornVerif.V2.CsluRegimeShift
