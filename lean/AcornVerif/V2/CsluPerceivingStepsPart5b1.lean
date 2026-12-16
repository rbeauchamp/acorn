module

public import AcornVerif.V2.CsluPerceivingStepsPart4a
public import AcornVerif.V2.CsluPerceivingDynPart2a

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingSteps

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving
open AcornVerif.V2.CsluZeroObs

theorem perc_step2_rec_fwd (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s2 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h2 : PercInv2 seed a0 rPos s2)
    (obs2 : Array Binary32) (hObs2 : ∀ i, getB32 obs2 i = .zero) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s2.mem obs2).val
    ∀ i, i < 16 →
      getB32 fwdRec.1 i = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) ∧
      (getB32 fwdRec.2.1 i).Finite ∧ |numerical32 (getB32 fwdRec.2.1 i)| ≤ 5025 / 100000 ∧
      (getB32 fwdRec.2.2 i).Finite ∧
      |numerical32 (getB32 fwdRec.2.2 i)| ≤ g0Val i * (503 / 10000) ∧
      (i % 2 = 0 →
        -(1 / 10000) * (|percW0 seed a0 i| * g0Val i) - 2 / 1000000 ≤
          rSign rPos * percW0 seed a0 i * numerical32 (getB32 fwdRec.2.2 i) ∧
        (2 / 10000 ≤ |percW0 seed a0 i| * g0Val i →
          (31 / 1000) * |percW0 seed a0 i| * g0Val i ≤
            rSign rPos * percW0 seed a0 i * numerical32 (getB32 fwdRec.2.2 i))) ∧
      (i % 2 = 1 →
        let j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i;
        -(1 / 10000) * (|j1| * g0Val i) - 2 / 1000000 ≤
          rSign rPos * j1 * numerical32 (getB32 fwdRec.2.2 i)) := by
  dsimp only
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  have hFwdR := recForward_perc_zeroObs s2.mem obs2 hObs2
    (fun i hi => by
      have hB := h2.bg_eq i hi
      have hIB := initBgForUnit_finite_bounds i hi
      refine ⟨hB.1, ?_⟩; rw [hB.2, abs_le]
      constructor <;> linarith only [hIB.2.1, hIB.2.2])
    (fun i hi => ⟨(h2.bv_props i hi).1, (h2.bv_props i hi).2.1.trans (by norm_num)⟩)
  dsimp only at hFwdR
  set fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s2.mem obs2).val
  have hRecProps : ∀ i, i < 16 →
      getB32 fwdRec.1 i = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) ∧
      (getB32 fwdRec.2.1 i).Finite ∧ |numerical32 (getB32 fwdRec.2.1 i)| ≤ 5025 / 100000 ∧
      (getB32 fwdRec.2.2 i).Finite ∧
      |numerical32 (getB32 fwdRec.2.2 i)| ≤ g0Val i * (503 / 10000) ∧
      (i % 2 = 0 →
        -(1 / 10000) * (|percW0 seed a0 i| * g0Val i) - 2 / 1000000 ≤
          rSign rPos * percW0 seed a0 i * numerical32 (getB32 fwdRec.2.2 i) ∧
        (2 / 10000 ≤ |percW0 seed a0 i| * g0Val i →
          (31 / 1000) * |percW0 seed a0 i| * g0Val i ≤
            rSign rPos * percW0 seed a0 i * numerical32 (getB32 fwdRec.2.2 i))) ∧
      (i % 2 = 1 →
        let j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i;
        -(1 / 10000) * (|j1| * g0Val i) - 2 / 1000000 ≤
          rSign rPos * j1 * numerical32 (getB32 fwdRec.2.2 i)) := by
    intro i hi
    have hFi := hFwdR i hi
    have hGEq : Acorn.Cslu.unitAct32 .gate (getB32 s2.mem.params.bg i) =
        Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) :=
      unitAct32_gate_eq_initBg i hi _ (h2.bg_eq i hi).1 (h2.bg_eq i hi).2
    have hG0 := g0Val_all_bounds i hi
    have hG0Hi : g0Val i ≤ 1 / 2 := hG0.2.2
    have hGF := unitAct32_gate_init_fin i hi
    have hBV := h2.bv_props i hi
    have hVP := unitAct32_value_small_props (getB32 s2.mem.params.bv i) hBV.1
      (hBV.2.1.trans (by norm_num))
    have hVB : |numerical32 (getB32 fwdRec.2.1 i)| ≤ 5025 / 100000 := by
      rw [hFi.2.1]; linarith only [hVP.2.1, hBV.2.1]
    have hHSt := csluStep32_zero_hPrev_approx
      (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i))
      (Acorn.Cslu.unitAct32 .value (getB32 s2.mem.params.bv i))
      hGF hVP.1 (by change 0 ≤ g0Val i; linarith only [hG0.1])
      (by change g0Val i ≤ 1 / 2; exact hG0Hi)
      (by linarith only [hVP.2.1, hBV.2.1])
    have hHEq : getB32 fwdRec.2.2 i =
        Acorn.Cslu.csluStep32 .zero (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i))
          (Acorn.Cslu.unitAct32 .value (getB32 s2.mem.params.bv i)) := by
      rw [hFi.2.2, h2.hCur_zero i, hGEq]
    have hHErr : |numerical32 (getB32 fwdRec.2.2 i) -
        g0Val i * numerical32 (getB32 fwdRec.2.1 i)| ≤ 2 / 100000000 := by
      rw [hHEq, hFi.2.1]; exact hHSt.2
    have hHB : |numerical32 (getB32 fwdRec.2.2 i)| ≤ g0Val i * (503 / 10000) := by
      have h1 := abs_sub_abs_le_abs_sub (numerical32 (getB32 fwdRec.2.2 i))
        (g0Val i * numerical32 (getB32 fwdRec.2.1 i))
      have hG0NN : 0 ≤ g0Val i := by linarith only [hG0.1]
      have hAbsG : |g0Val i * numerical32 (getB32 fwdRec.2.1 i)| =
          g0Val i * |numerical32 (getB32 fwdRec.2.1 i)| := by
        rw [abs_mul, abs_of_nonneg hG0NN]
      rw [hAbsG] at h1
      have h2' := mul_le_mul_of_nonneg_left hVB hG0NN
      linarith only [h1, hHErr, h2', hG0.1]
    refine ⟨hFi.1.trans hGEq, by rw [hFi.2.1]; exact hVP.1, hVB,
      by rw [hHEq]; exact hHSt.1, hHB, fun hEv => ?_, fun hOdd => ?_⟩
    · set w0 : ℚ := percW0 seed a0 i
      set gp1 : ℚ := rSign rPos * w0 * g0Val i
      set A : ℚ := |w0| * g0Val i
      have hG0NN : 0 ≤ g0Val i := by linarith only [hG0.1]
      have hANN : 0 ≤ A := mul_nonneg (abs_nonneg w0) hG0NN
      have hD1 : 0 < A + 1 / 10000 := by linarith only [hANN]
      have hAGp1 : |gp1| = A := by
        dsimp only [gp1, A]
        rw [abs_mul, abs_mul, rSign_abs, one_mul, abs_of_nonneg hG0NN]
      have hBvA := hBV.2.2.1
      simp only [hEv, ↓reduceIte] at hBvA
      change (|gp1| + 1 / 10000) * |numerical32 (getB32 s2.mem.params.bv i) -
          (1 / 20) * gp1 / (|gp1| + 1 / 10000)| ≤
          (92 / 100000) * (|gp1| + 1 / 10000) + 2 / 10000000 at hBvA
      rw [hAGp1] at hBvA
      have hDiv : |numerical32 (getB32 s2.mem.params.bv i) - (1 / 20) * gp1 / (A + 1 / 10000)| ≤
          92 / 100000 + (2 / 10000000) / (A + 1 / 10000) := by
        have hEq : (A + 1 / 10000) * (92 / 100000 + (2 / 10000000) / (A + 1 / 10000)) =
            (92 / 100000) * (A + 1 / 10000) + 2 / 10000000 := by field_simp [hD1.ne']
        nlinarith only [hBvA, hEq, hD1]
      have hMul := mul_le_mul_of_nonneg_left hDiv hANN
      rw [← hAGp1, ← abs_mul] at hMul
      have hLo := (abs_le.mp hMul).1; rw [hAGp1, mul_add] at hLo
      have hSq : gp1 * ((1 / 20) * gp1 / (A + 1 / 10000)) = (1 / 20) * A ^ 2 / (A + 1 / 10000) := by
        have hS : gp1 * gp1 = A ^ 2 := by rw [← hAGp1, ← sq, sq_abs]
        rw [show gp1 * ((1 / 20) * gp1 / (A + 1 / 10000)) = (1 / 20) * (gp1 * gp1) / (A + 1 / 10000)
          by ring, hS]
      rw [mul_sub, hSq] at hLo
      have hFrac : A * ((2 / 10000000) / (A + 1 / 10000)) ≤ 2 / 10000000 := by
        rw [← mul_div_assoc, div_le_iff₀ hD1]; linarith only [hANN]
      have hGpBv : (1 / 20) * A ^ 2 / (A + 1 / 10000) - (92 / 100000) * A - 2 / 10000000 ≤
          gp1 * numerical32 (getB32 s2.mem.params.bv i) := by linarith only [hLo, hFrac]
      have hW0B := percW0_abs_le seed a0 i hi
      have hHE : |rSign rPos * w0 * (numerical32 (getB32 fwdRec.2.2 i) -
          g0Val i * numerical32 (getB32 fwdRec.2.1 i))| ≤ 2 / 1000000000 := by
        rw [abs_mul, abs_mul, rSign_abs, one_mul]
        exact (mul_le_mul hW0B hHErr (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hHE' := (abs_le.mp hHE).1
      constructor
      · have hQuad : -(1 / 10000000) ≤ (1 / 20) * A ^ 2 / (A + 1 / 10000) - (92 / 100000) * A := by
          have hEq : (1 / 20) * A ^ 2 / (A + 1 / 10000) - (92 / 100000) * A + 1 / 10000000 =
              ((4908 / 100000) * A ^ 2 + (8 / 1000000000) * A + 1 / 100000000000) /
              (A + 1 / 10000) := by field_simp [hD1.ne']; ring
          have hQ := div_nonneg (show 0 ≤ (4908 / 100000) * A ^ 2 + (8 / 1000000000) * A +
            1 / 100000000000 by nlinarith only [hANN, sq_nonneg A]) hD1.le
          rw [← hEq] at hQ; linarith only [hQ]
        have hVLo := hVP.2.2.2 gp1 (3 / 10000000) (by norm_num)
          (by linarith only [hGpBv, hQuad])
        rw [hAGp1, ← hFi.2.1] at hVLo
        linarith only [hVLo, hHE', hANN,
          show rSign rPos * w0 * numerical32 (getB32 fwdRec.2.2 i) =
            gp1 * numerical32 (getB32 fwdRec.2.1 i) +
            rSign rPos * w0 * (numerical32 (getB32 fwdRec.2.2 i) -
              g0Val i * numerical32 (getB32 fwdRec.2.1 i)) by dsimp only [gp1]; ring]
      · intro hLarge
        have hTerm : (333 / 10000) * A ≤ (1 / 20) * A ^ 2 / (A + 1 / 10000) := by
          rw [le_div_iff₀ hD1]; nlinarith only [hLarge, hANN]
        have hVErr : |numerical32 (getB32 fwdRec.2.1 i) -
            numerical32 (getB32 s2.mem.params.bv i)| ≤ 7 / 100000 := by
          rw [hFi.2.1]
          have hC3 : |numerical32 (getB32 s2.mem.params.bv i)| ^ 3 ≤ (502 / 10000 : ℚ) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) hBV.2.1 3
          linarith only [hVP.2.2.1, hC3]
        have hGV : |gp1 * (numerical32 (getB32 fwdRec.2.1 i) -
            numerical32 (getB32 s2.mem.params.bv i))| ≤ (7 / 100000) * A := by
          rw [abs_mul, hAGp1, mul_comm]; exact mul_le_mul_of_nonneg_right hVErr hANN
        have hGV' := (abs_le.mp hGV).1
        have hEq : rSign rPos * w0 * numerical32 (getB32 fwdRec.2.2 i) =
            gp1 * numerical32 (getB32 s2.mem.params.bv i) +
            gp1 * (numerical32 (getB32 fwdRec.2.1 i) -
              numerical32 (getB32 s2.mem.params.bv i)) +
            rSign rPos * w0 * (numerical32 (getB32 fwdRec.2.2 i) -
              g0Val i * numerical32 (getB32 fwdRec.2.1 i)) := by dsimp only [gp1]; ring
        linarith only [hGpBv, hTerm, hGV', hHE', hLarge, hEq,
          show (31 / 1000) * |w0| * g0Val i = (31 / 1000) * A by dsimp only [A]; ring]
    · set j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i
      set gp1 : ℚ := rSign rPos * j1 * g0Val i
      set A : ℚ := |j1| * g0Val i
      have hG0NN : 0 ≤ g0Val i := by linarith only [hG0.1]
      have hANN : 0 ≤ A := mul_nonneg (abs_nonneg j1) hG0NN
      have hD1 : 0 < A + 1 / 10000 := by linarith only [hANN]
      have hAGp1 : |gp1| = A := by
        dsimp only [gp1, A]
        rw [abs_mul, abs_mul, rSign_abs, one_mul, abs_of_nonneg hG0NN]
      have hBvA := hBV.2.2.1
      have hNotEv : ¬ (i % 2 = 0) := by omega
      simp only [hNotEv, ↓reduceIte] at hBvA
      change (|gp1| + 1 / 10000) * |numerical32 (getB32 s2.mem.params.bv i) -
          (1 / 20) * gp1 / (|gp1| + 1 / 10000)| ≤
          (92 / 100000) * (|gp1| + 1 / 10000) + 12 / 10000000 at hBvA
      rw [hAGp1] at hBvA
      have hDiv : |numerical32 (getB32 s2.mem.params.bv i) - (1 / 20) * gp1 / (A + 1 / 10000)| ≤
          92 / 100000 + (12 / 10000000) / (A + 1 / 10000) := by
        have hEq : (A + 1 / 10000) * (92 / 100000 + (12 / 10000000) / (A + 1 / 10000)) =
            (92 / 100000) * (A + 1 / 10000) + 12 / 10000000 := by field_simp [hD1.ne']
        nlinarith only [hBvA, hEq, hD1]
      have hMul := mul_le_mul_of_nonneg_left hDiv hANN
      rw [← hAGp1, ← abs_mul] at hMul
      have hLo := (abs_le.mp hMul).1; rw [hAGp1, mul_add] at hLo
      have hSq : gp1 * ((1 / 20) * gp1 / (A + 1 / 10000)) = (1 / 20) * A ^ 2 / (A + 1 / 10000) := by
        have hS : gp1 * gp1 = A ^ 2 := by rw [← hAGp1, ← sq, sq_abs]
        rw [show gp1 * ((1 / 20) * gp1 / (A + 1 / 10000)) = (1 / 20) * (gp1 * gp1) / (A + 1 / 10000)
          by ring, hS]
      rw [mul_sub, hSq] at hLo
      have hFrac : A * ((12 / 10000000) / (A + 1 / 10000)) ≤ 12 / 10000000 := by
        rw [← mul_div_assoc, div_le_iff₀ hD1]; linarith only [hANN]
      have hQuad : -(1 / 10000000) ≤ (1 / 20) * A ^ 2 / (A + 1 / 10000) - (92 / 100000) * A := by
        have hEq : (1 / 20) * A ^ 2 / (A + 1 / 10000) - (92 / 100000) * A + 1 / 10000000 =
            ((4908 / 100000) * A ^ 2 + (8 / 1000000000) * A + 1 / 100000000000) /
            (A + 1 / 10000) := by field_simp [hD1.ne']; ring
        have hQ := div_nonneg (show 0 ≤ (4908 / 100000) * A ^ 2 + (8 / 1000000000) * A +
          1 / 100000000000 by nlinarith only [hANN, sq_nonneg A]) hD1.le
        rw [← hEq] at hQ; linarith only [hQ]
      have hVLo := hVP.2.2.2 gp1 (13 / 10000000) (by norm_num)
        (by linarith only [hLo, hFrac, hQuad])
      rw [hAGp1, ← hFi.2.1] at hVLo
      have hJ1B : |j1| ≤ 566 / 10000 := by
        have hc := abs_le.mp (percOddC_abs_le seed a0 i hi)
        have hm := abs_le.mp (percOddM_abs_le seed a0 i hi)
        rw [abs_le]; constructor <;> linarith only [hc.1, hc.2, hm.1, hm.2]
      have hHE : |rSign rPos * j1 * (numerical32 (getB32 fwdRec.2.2 i) -
          g0Val i * numerical32 (getB32 fwdRec.2.1 i))| ≤ 2 / 1000000000 := by
        rw [abs_mul, abs_mul, rSign_abs, one_mul]
        exact (mul_le_mul hJ1B hHErr (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hHE' := (abs_le.mp hHE).1
      linarith only [hVLo, hHE', hANN,
        show rSign rPos * j1 * numerical32 (getB32 fwdRec.2.2 i) =
          gp1 * numerical32 (getB32 fwdRec.2.1 i) +
          rSign rPos * j1 * (numerical32 (getB32 fwdRec.2.2 i) -
            g0Val i * numerical32 (getB32 fwdRec.2.1 i)) by dsimp only [gp1]; ring]
  exact hRecProps

end AcornVerif.V2.CsluPerceivingSteps
