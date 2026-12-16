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

theorem perc_step3_rec_fwd (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s3 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h3 : PercInv3 seed a0 rPos s3)
    (obs3 : Array Binary32) (hObs3 : ∀ i, getB32 obs3 i = .zero) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s3.mem obs3).val
    ∀ i, i < 16 →
      getB32 fwdRec.1 i = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) ∧
      (getB32 fwdRec.2.1 i).Finite ∧ |numerical32 (getB32 fwdRec.2.1 i)| ≤ 102 / 1000 ∧
      (getB32 fwdRec.2.2 i).Finite ∧
      |numerical32 (getB32 fwdRec.2.2 i)| ≤
        g0Val i * (1 - g0Val i) * (503 / 10000) + g0Val i * (102 / 1000) + 1 / 100000 ∧
      (i % 2 = 0 →
        |percW0 seed a0 i| * |numerical32 (getB32 fwdRec.2.2 i)| ≤
          |percW0 seed a0 i| * g0Val i * (1 - g0Val i) * (503 / 10000) +
            |percW0 seed a0 i| * g0Val i * (15 / 10000) + 8 / 1000000 ∧
        -(15 / 10000) * (|percW0 seed a0 i| * g0Val i) - 9 / 1000000 ≤
          rSign rPos * percW0 seed a0 i * numerical32 (getB32 fwdRec.2.2 i) ∧
        (2 / 10000 ≤ |percW0 seed a0 i| * g0Val i →
          (27 / 1000) * |percW0 seed a0 i| * g0Val i * (1 - g0Val i) - 9 / 1000000 ≤
            rSign rPos * percW0 seed a0 i * numerical32 (getB32 fwdRec.2.2 i))) ∧
      (i % 2 = 1 →
        let j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i
        let j2 : ℚ := percOddC seed a0 i - percOddM seed a0 i;
        -(20 / 10000) * (|j1| * g0Val i) - 9 / 1000000 ≤
          rSign rPos * j1 * numerical32 (getB32 fwdRec.2.2 i) ∧
        (|j2| ≤ 283 / 10000 →
          -(283 / 10000) * (503 / 10000) * g0Val i * (1 - g0Val i) -
            (55 / 100000) * g0Val i - 9 / 1000000 ≤
            rSign rPos * j2 * numerical32 (getB32 fwdRec.2.2 i)) ∧
        (283 / 10000 < |j2| →
          -|j2| * (503 / 10000) * g0Val i * (1 - g0Val i) -
            (14 / 10000) * (|j2| * g0Val i) - 9 / 1000000 ≤
            rSign rPos * j2 * numerical32 (getB32 fwdRec.2.2 i))) := by
  dsimp only
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  have hRecFwd := recForward_perc_zeroObs s3.mem obs3 hObs3
    (fun i hi => ⟨(h3.bg_eq i hi).1, by
      rw [(h3.bg_eq i hi).2]
      have hB := initBgForUnit_finite_bounds i hi
      rw [abs_le]; constructor <;> linarith only [hB.2.1, hB.2.2]⟩)
    (fun i hi => by
      by_cases hEv : i % 2 = 0
      · exact ⟨(h3.bv_even i hi hEv).1, (h3.bv_even i hi hEv).2.1.trans (by norm_num)⟩
      · have hOdd : i % 2 = 1 := by omega
        exact ⟨(h3.bv_odd i hi hOdd).1, (h3.bv_odd i hi hOdd).2.1.trans (by norm_num)⟩)
  set fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s3.mem obs3).val
  have hRecProps : ∀ i, i < 16 →
      getB32 fwdRec.1 i = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) ∧
      (getB32 fwdRec.2.1 i).Finite ∧ |numerical32 (getB32 fwdRec.2.1 i)| ≤ 102 / 1000 ∧
      (getB32 fwdRec.2.2 i).Finite ∧
      |numerical32 (getB32 fwdRec.2.2 i)| ≤
        g0Val i * (1 - g0Val i) * (503 / 10000) + g0Val i * (102 / 1000) + 1 / 100000 ∧
      (i % 2 = 0 →
        |percW0 seed a0 i| * |numerical32 (getB32 fwdRec.2.2 i)| ≤
          |percW0 seed a0 i| * g0Val i * (1 - g0Val i) * (503 / 10000) +
            |percW0 seed a0 i| * g0Val i * (15 / 10000) + 8 / 1000000 ∧
        -(15 / 10000) * (|percW0 seed a0 i| * g0Val i) - 9 / 1000000 ≤
          rSign rPos * percW0 seed a0 i * numerical32 (getB32 fwdRec.2.2 i) ∧
        (2 / 10000 ≤ |percW0 seed a0 i| * g0Val i →
          (27 / 1000) * |percW0 seed a0 i| * g0Val i * (1 - g0Val i) - 9 / 1000000 ≤
            rSign rPos * percW0 seed a0 i * numerical32 (getB32 fwdRec.2.2 i))) ∧
      (i % 2 = 1 →
        let j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i
        let j2 : ℚ := percOddC seed a0 i - percOddM seed a0 i;
        -(20 / 10000) * (|j1| * g0Val i) - 9 / 1000000 ≤
          rSign rPos * j1 * numerical32 (getB32 fwdRec.2.2 i) ∧
        (|j2| ≤ 283 / 10000 →
          -(283 / 10000) * (503 / 10000) * g0Val i * (1 - g0Val i) -
            (55 / 100000) * g0Val i - 9 / 1000000 ≤
            rSign rPos * j2 * numerical32 (getB32 fwdRec.2.2 i)) ∧
        (283 / 10000 < |j2| →
          -|j2| * (503 / 10000) * g0Val i * (1 - g0Val i) -
            (14 / 10000) * (|j2| * g0Val i) - 9 / 1000000 ≤
            rSign rPos * j2 * numerical32 (getB32 fwdRec.2.2 i))) := by
    intro i hi
    have hF := hRecFwd i hi
    have hG := g0Val_all_bounds i hi
    have hGU : g0Val i ≤ 1 / 2 := hG.2.2
    have hG0NN : 0 ≤ g0Val i := by linarith only [hG.1]
    have hOmNN : 0 ≤ 1 - g0Val i := by linarith only [hGU]
    have hGeq : getB32 fwdRec.1 i = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) :=
      hF.1.trans (unitAct32_gate_eq_initBg i hi _ (h3.bg_eq i hi).1 (h3.bg_eq i hi).2)
    have hGFin : (getB32 fwdRec.1 i).Finite := by rw [hGeq]; exact unitAct32_gate_init_fin i hi
    have hGVal : numerical32 (getB32 fwdRec.1 i) = g0Val i := by rw [hGeq]; rfl
    have hBvFB : (getB32 s3.mem.params.bv i).Finite ∧
        |numerical32 (getB32 s3.mem.params.bv i)| ≤ 101 / 1000 := by
      by_cases hEv : i % 2 = 0
      · exact ⟨(h3.bv_even i hi hEv).1, (h3.bv_even i hi hEv).2.1⟩
      · exact ⟨(h3.bv_odd i hi (by omega)).1, (h3.bv_odd i hi (by omega)).2.1⟩
    have hVProps := unitAct32_value_small_props (getB32 s3.mem.params.bv i) hBvFB.1
      (hBvFB.2.trans (by norm_num))
    have hVFin : (getB32 fwdRec.2.1 i).Finite := by rw [hF.2.1]; exact hVProps.1
    have hVAbs : |numerical32 (getB32 fwdRec.2.1 i)| ≤ 102 / 1000 := by
      rw [hF.2.1]; linarith only [hVProps.2.1, hBvFB.2]
    have hOldH := h3.hCur_props i hi
    have hOldHB : |numerical32 (getB32 s3.mem.dyn.hCur i)| ≤ 1 / 2 := by
      linarith only [hOldH.2.1, hGU]
    have hStep := csluStep32_small_approx (getB32 s3.mem.dyn.hCur i) (getB32 fwdRec.1 i)
      (getB32 fwdRec.2.1 i) hOldH.1 hGFin hVFin hOldHB
      (by rw [hGVal]; exact hG0NN) (by rw [hGVal]; exact hGU.trans (by norm_num))
      (hVAbs.trans (by norm_num))
    have hHEq : getB32 fwdRec.2.2 i = Acorn.Cslu.csluStep32 (getB32 s3.mem.dyn.hCur i)
        (getB32 fwdRec.1 i) (getB32 fwdRec.2.1 i) := by rw [hF.2.2, hF.1, hF.2.1]
    have hHFin : (getB32 fwdRec.2.2 i).Finite := by rw [hHEq]; exact hStep.1
    have hHErr : |numerical32 (getB32 fwdRec.2.2 i) -
        ((1 - g0Val i) * numerical32 (getB32 s3.mem.dyn.hCur i) +
          g0Val i * numerical32 (getB32 fwdRec.2.1 i))| ≤ 1 / 1000000 := by
      rw [hHEq, ← hGVal]; exact hStep.2
    have hHAbs : |numerical32 (getB32 fwdRec.2.2 i)| ≤
        g0Val i * (1 - g0Val i) * (503 / 10000) + g0Val i * (102 / 1000) + 1 / 100000 := by
      have h1 := abs_sub_abs_le_abs_sub (numerical32 (getB32 fwdRec.2.2 i))
        ((1 - g0Val i) * numerical32 (getB32 s3.mem.dyn.hCur i) +
          g0Val i * numerical32 (getB32 fwdRec.2.1 i))
      have h2 := abs_add_le ((1 - g0Val i) * numerical32 (getB32 s3.mem.dyn.hCur i))
        (g0Val i * numerical32 (getB32 fwdRec.2.1 i))
      rw [abs_mul, abs_of_nonneg hOmNN, abs_mul, abs_of_nonneg hG0NN] at h2
      have h3' := mul_le_mul_of_nonneg_left hOldH.2.1 hOmNN
      have h4' := mul_le_mul_of_nonneg_left hVAbs hG0NN
      linarith only [h1, hHErr, h2, h3', h4']
    refine ⟨hGeq, hVFin, hVAbs, hHFin, hHAbs, fun hEv => ?_, fun hOdd => ?_⟩
    · set w0 := percW0 seed a0 i
      have hW0B : |w0| ≤ 885 / 10000 := percW0_abs_le seed a0 i hi
      have hW0NN : 0 ≤ |w0| := abs_nonneg w0
      have hBvE := h3.bv_even i hi hEv
      have hVWG : |w0| * g0Val i * |numerical32 (getB32 fwdRec.2.1 i)| ≤
          (14003 / 10000000) * (|w0| * g0Val i) + 6 / 1000000 := by
        rw [hF.2.1]
        have hM := mul_le_mul_of_nonneg_left hVProps.2.1 (mul_nonneg hW0NN hG0NN)
        have hWG0 : 0 ≤ |w0| * g0Val i := mul_nonneg hW0NN hG0NN
        linarith only [hM, hBvE.2.2.1, hWG0]
      have hW0E : |w0| * |numerical32 (getB32 fwdRec.2.2 i) -
          ((1 - g0Val i) * numerical32 (getB32 s3.mem.dyn.hCur i) +
            g0Val i * numerical32 (getB32 fwdRec.2.1 i))| ≤ 1 / 1000000 := by
        exact (mul_le_mul hW0B hHErr (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hEven1 : |w0| * |numerical32 (getB32 fwdRec.2.2 i)| ≤
          |w0| * g0Val i * (1 - g0Val i) * (503 / 10000) +
            |w0| * g0Val i * (15 / 10000) + 8 / 1000000 := by
        have h1 := abs_sub_abs_le_abs_sub (numerical32 (getB32 fwdRec.2.2 i))
          ((1 - g0Val i) * numerical32 (getB32 s3.mem.dyn.hCur i) +
            g0Val i * numerical32 (getB32 fwdRec.2.1 i))
        have h2 := abs_add_le ((1 - g0Val i) * numerical32 (getB32 s3.mem.dyn.hCur i))
          (g0Val i * numerical32 (getB32 fwdRec.2.1 i))
        rw [abs_mul, abs_of_nonneg hOmNN, abs_mul, abs_of_nonneg hG0NN] at h2
        have hM1 := mul_le_mul_of_nonneg_left (le_trans h1 (le_trans hHErr (le_rfl))) hW0NN
        have hM2 := mul_le_mul_of_nonneg_left h2 hW0NN
        have hM3 := mul_le_mul_of_nonneg_left hOldH.2.1 (mul_nonneg hW0NN hOmNN)
        have hW0HE : |w0| * (1 / 1000000) ≤ 1 / 1000000 := by nlinarith only [hW0B]
        have hWG0 : 0 ≤ |w0| * g0Val i := mul_nonneg hW0NN hG0NN
        linarith only [hM1, hM2, hM3, hVWG, hW0HE, hWG0]
      have hSWV : -(14003 / 10000000) * (|w0| * g0Val i) - 6 / 1000000 ≤
          rSign rPos * w0 * (g0Val i * numerical32 (getB32 fwdRec.2.1 i)) := by
        have hA : |rSign rPos * w0 * (g0Val i * numerical32 (getB32 fwdRec.2.1 i))| =
            |w0| * g0Val i * |numerical32 (getB32 fwdRec.2.1 i)| := by
          rw [abs_mul, abs_mul, abs_mul, rSign_abs, one_mul, abs_of_nonneg hG0NN]; ring
        have hB := (abs_le.mp (hA.symm ▸ hVWG)).1
        linarith only [hB]
      have hSErr : |rSign rPos * w0 * (numerical32 (getB32 fwdRec.2.2 i) -
          ((1 - g0Val i) * numerical32 (getB32 s3.mem.dyn.hCur i) +
            g0Val i * numerical32 (getB32 fwdRec.2.1 i)))| ≤ 1 / 1000000 := by
        rw [abs_mul, abs_mul, rSign_abs, one_mul]; exact hW0E
      have hSE := (abs_le.mp hSErr).1
      have hSId : rSign rPos * w0 * numerical32 (getB32 fwdRec.2.2 i) =
          (1 - g0Val i) * (rSign rPos * w0 * numerical32 (getB32 s3.mem.dyn.hCur i)) +
          rSign rPos * w0 * (g0Val i * numerical32 (getB32 fwdRec.2.1 i)) +
          rSign rPos * w0 * (numerical32 (getB32 fwdRec.2.2 i) -
            ((1 - g0Val i) * numerical32 (getB32 s3.mem.dyn.hCur i) +
              g0Val i * numerical32 (getB32 fwdRec.2.1 i))) := by ring
      have hOldE := hOldH.2.2.1 hEv
      have hEven2 : -(15 / 10000) * (|w0| * g0Val i) - 9 / 1000000 ≤
          rSign rPos * w0 * numerical32 (getB32 fwdRec.2.2 i) := by
        have hOmOld := mul_le_mul_of_nonneg_left hOldE.1 hOmNN
        have hWG0 : 0 ≤ |w0| * g0Val i := mul_nonneg hW0NN hG0NN
        have hGWG : 0 ≤ g0Val i * (|w0| * g0Val i) := mul_nonneg hG0NN hWG0
        nlinarith only [hSId, hOmOld, hSWV, hSE, hG.1, hGU, hWG0, hGWG]
      refine ⟨hEven1, hEven2, fun hBig => ?_⟩
      have hOmBig := mul_le_mul_of_nonneg_left (hOldE.2 hBig) hOmNN
      have hWG0 : 0 ≤ |w0| * g0Val i := mul_nonneg hW0NN hG0NN
      nlinarith only [hSId, hOmBig, hSWV, hSE, hGU, hWG0]
    · set j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i
      set j2 : ℚ := percOddC seed a0 i - percOddM seed a0 i
      have hJ1B : |j1| ≤ 16 / 100 := by
        have h1 := abs_add_le (percOddC seed a0 i) (percOddM seed a0 i)
        linarith only [h1, percOddC_abs_le seed a0 i hi, percOddM_abs_le seed a0 i hi]
      have hJ2B : |j2| ≤ 16 / 100 := by
        have h1 := abs_sub (percOddC seed a0 i) (percOddM seed a0 i)
        linarith only [h1, percOddC_abs_le seed a0 i hi, percOddM_abs_le seed a0 i hi]
      have hBvO := h3.bv_odd i hi hOdd
      have hOldO := hOldH.2.2.2 hOdd
      have hJ1Step : -(20 / 10000) * (|j1| * g0Val i) - 9 / 1000000 ≤
          rSign rPos * j1 * numerical32 (getB32 fwdRec.2.2 i) := by
        have hLNN : 0 ≤ (14 / 10000) * (|j1| * g0Val i) + 6 / 1000000 := by
          have := mul_nonneg (abs_nonneg j1) hG0NN; linarith only [this]
        have hVLo := hVProps.2.2.2 (rSign rPos * j1 * g0Val i)
          ((14 / 10000) * (|j1| * g0Val i) + 6 / 1000000) hLNN (by
            have h := hBvO.2.2.1; linarith only [h])
        rw [← hF.2.1] at hVLo
        have hAbsC : |rSign rPos * j1 * g0Val i| ≤ 1 / 10 := by
          rw [abs_mul, abs_mul, rSign_abs, one_mul, abs_of_nonneg hG0NN]
          nlinarith only [hJ1B, hGU, hG0NN, abs_nonneg j1]
        have hErr1 : |rSign rPos * j1 * (numerical32 (getB32 fwdRec.2.2 i) -
            ((1 - g0Val i) * numerical32 (getB32 s3.mem.dyn.hCur i) +
              g0Val i * numerical32 (getB32 fwdRec.2.1 i)))| ≤ 2 / 10000000 := by
          rw [abs_mul, abs_mul, rSign_abs, one_mul]
          exact (mul_le_mul hJ1B hHErr (abs_nonneg _) (by norm_num)).trans (by norm_num)
        have hE1 := (abs_le.mp hErr1).1
        have hOmO := mul_le_mul_of_nonneg_left hOldO hOmNN
        have hJG0 : 0 ≤ |j1| * g0Val i := mul_nonneg (abs_nonneg j1) hG0NN
        have hId : rSign rPos * j1 * numerical32 (getB32 fwdRec.2.2 i) =
            (1 - g0Val i) * (rSign rPos * j1 * numerical32 (getB32 s3.mem.dyn.hCur i)) +
            rSign rPos * j1 * g0Val i * numerical32 (getB32 fwdRec.2.1 i) +
            rSign rPos * j1 * (numerical32 (getB32 fwdRec.2.2 i) -
              ((1 - g0Val i) * numerical32 (getB32 s3.mem.dyn.hCur i) +
                g0Val i * numerical32 (getB32 fwdRec.2.1 i))) := by ring
        nlinarith only [hId, hOmO, hVLo, hAbsC, hE1, hJG0, hG.1, hGU]
      have hErr2 : |rSign rPos * j2 * (numerical32 (getB32 fwdRec.2.2 i) -
          ((1 - g0Val i) * numerical32 (getB32 s3.mem.dyn.hCur i) +
            g0Val i * numerical32 (getB32 fwdRec.2.1 i)))| ≤ 1 / 1000000 := by
        rw [abs_mul, abs_mul, rSign_abs, one_mul]
        exact (mul_le_mul hJ2B hHErr (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hE2 := (abs_le.mp hErr2).1
      have hOldJ2 : -(|j2| * g0Val i * (503 / 10000)) ≤
          rSign rPos * j2 * numerical32 (getB32 s3.mem.dyn.hCur i) := by
        have hA : |rSign rPos * j2 * numerical32 (getB32 s3.mem.dyn.hCur i)| ≤
            |j2| * (g0Val i * (503 / 10000)) := by
          rw [abs_mul, abs_mul, rSign_abs, one_mul]
          exact mul_le_mul_of_nonneg_left hOldH.2.1 (abs_nonneg j2)
        have hB := (abs_le.mp hA).1; linarith only [hB]
      have hOmJ2 := mul_le_mul_of_nonneg_left hOldJ2 hOmNN
      have hAbsC2 : |rSign rPos * j2 * g0Val i| ≤ 1 / 10 := by
        rw [abs_mul, abs_mul, rSign_abs, one_mul, abs_of_nonneg hG0NN]
        nlinarith only [hJ2B, hGU, hG0NN, abs_nonneg j2]
      have hId2 : rSign rPos * j2 * numerical32 (getB32 fwdRec.2.2 i) =
          (1 - g0Val i) * (rSign rPos * j2 * numerical32 (getB32 s3.mem.dyn.hCur i)) +
          rSign rPos * j2 * g0Val i * numerical32 (getB32 fwdRec.2.1 i) +
          rSign rPos * j2 * (numerical32 (getB32 fwdRec.2.2 i) -
            ((1 - g0Val i) * numerical32 (getB32 s3.mem.dyn.hCur i) +
              g0Val i * numerical32 (getB32 fwdRec.2.1 i))) := by ring
      refine ⟨hJ1Step, fun hSm => ?_, fun hLg => ?_⟩
      · have hLNN : 0 ≤ (55 / 100000) * g0Val i + 6 / 1000000 := by linarith only [hG0NN]
        have hVLo := hVProps.2.2.2 (rSign rPos * j2 * g0Val i)
          ((55 / 100000) * g0Val i + 6 / 1000000) hLNN (by
            have h := hBvO.2.2.2.1 hSm; linarith only [h])
        rw [← hF.2.1] at hVLo
        have hG1G : 0 ≤ g0Val i * (1 - g0Val i) := mul_nonneg hG0NN hOmNN
        nlinarith only [hId2, hOmJ2, hVLo, hAbsC2, hE2, hSm, hG1G]
      · have hLNN : 0 ≤ (14 / 10000) * (|j2| * g0Val i) + 6 / 1000000 := by
          have := mul_nonneg (abs_nonneg j2) hG0NN; linarith only [this]
        have hVLo := hVProps.2.2.2 (rSign rPos * j2 * g0Val i)
          ((14 / 10000) * (|j2| * g0Val i) + 6 / 1000000) hLNN (by
            have h := hBvO.2.2.2.2.1 hLg; linarith only [h])
        rw [← hF.2.1] at hVLo
        linarith only [hId2, hOmJ2, hVLo, hAbsC2, hE2]
  exact hRecProps

end AcornVerif.V2.CsluPerceivingSteps
