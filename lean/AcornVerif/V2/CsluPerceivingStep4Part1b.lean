module

public import AcornVerif.V2.CsluPerceivingStep4Part1a1
public import AcornVerif.V2.CsluPerceivingStepsPart4a
public import AcornVerif.V2.CsluPerceivingDynPart2a

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingStep4

open Acorn Acorn.Features Acorn.Poly Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving
open AcornVerif.V2.CsluPerceivingSteps

theorem perc_step4_rec_fwd (seed : UInt64) (a0 : Fin 2) (rPos : Bool)
    (s4 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h4 : PercInv4 seed a0 rPos s4)
    (obs4 : Array Binary32) (hObs4 : ∀ i, getB32 obs4 i = .zero) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s4.mem obs4).val
    ∀ i, i < 16 → (getB32 fwdRec.2.2 i).Finite ∧
      |numerical32 (getB32 fwdRec.2.2 i)| ≤
        g0Val i * (1 - g0Val i) ^ 2 * (52 / 1000) +
          g0Val i * (2 - g0Val i) * (115 / 1000) + 2 / 100000 ∧
      (i % 2 = 0 →
        |percW0 seed a0 i| * |numerical32 (getB32 fwdRec.2.2 i)| ≤
          |percW0 seed a0 i| * g0Val i * (1 - g0Val i) ^ 2 * (52 / 1000) +
            |percW0 seed a0 i| * g0Val i * (1 - g0Val i) * (20 / 10000) +
            |percW0 seed a0 i| * g0Val i * (85 / 10000) + 20 / 1000000 ∧
        -(18 / 10000) * (|percW0 seed a0 i| * g0Val i) - 17 / 1000000 ≤
          rSign rPos * percW0 seed a0 i * numerical32 (getB32 fwdRec.2.2 i)) ∧
      (i % 2 = 1 →
        let j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i
        let j2 : ℚ := percOddC seed a0 i - percOddM seed a0 i;
        |numerical32 (getB32 fwdRec.2.2 i)| ≤
          g0Val i * (1 - g0Val i) ^ 2 * (503 / 10000) +
            g0Val i * (2 - g0Val i) * (102 / 1000) + 2 / 100000 ∧
        -(20 / 10000) * (|j1| * g0Val i * (1 - g0Val i)) -
          (14 / 10000) * (|j1| * g0Val i) - (1 - g0Val i) * (9 / 1000000) - 7 / 1000000 ≤
          rSign rPos * j1 * numerical32 (getB32 fwdRec.2.2 i) ∧
        (|j2| ≤ 283 / 10000 →
          -(283 / 10000) * (503 / 10000) * g0Val i * (1 - g0Val i) ^ 2 -
            (55 / 100000) * g0Val i * (2 - g0Val i) - 16 / 1000000 ≤
            rSign rPos * j2 * numerical32 (getB32 fwdRec.2.2 i)) ∧
        (283 / 10000 < |j2| →
          -|j2| * (503 / 10000) * g0Val i * (1 - g0Val i) ^ 2 -
            (14 / 10000) * (|j2| * g0Val i * (2 - g0Val i)) - 16 / 1000000 ≤
            rSign rPos * j2 * numerical32 (getB32 fwdRec.2.2 i))) := by
  dsimp only
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  have hBgB : ∀ i, i < 16 → (getB32 s4.mem.params.bg i).Finite ∧
      |numerical32 (getB32 s4.mem.params.bg i)| ≤ 8 := fun i hi => by
    refine ⟨(h4.bg_props i hi).1, ?_⟩
    have hInit : |numerical32 (Acorn.Cslu.initBgForUnit i)| ≤ 6 := by
      have hIB := initBgForUnit_finite_bounds i hi
      rw [abs_le]; constructor <;> linarith only [hIB.2.1, hIB.2.2]
    have h1 := abs_le.mp (h4.bg_props i hi).2.1; have h2 := abs_le.mp hInit
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have hBvB : ∀ i, i < 16 → (getB32 s4.mem.params.bv i).Finite ∧
      |numerical32 (getB32 s4.mem.params.bv i)| ≤ 4 := fun i hi => by
    by_cases hEv : i % 2 = 0
    · exact ⟨(h4.bv_even i hi hEv).1, (h4.bv_even i hi hEv).2.1.trans (by norm_num)⟩
    · exact ⟨(h4.bv_odd i hi (by omega)).1, (h4.bv_odd i hi (by omega)).2.1.trans (by norm_num)⟩
  have hRec := recForward_perc_zeroObs s4.mem obs4 hObs4 hBgB hBvB
  set fwdRec := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s4.mem obs4).val
  intro i hi
  have hF := hRec i hi; dsimp only at hF
  have hG := g0Val_all_bounds i hi
  have hGU : g0Val i ≤ 1 / 2 := hG.2.2
  have hGNN : 0 ≤ g0Val i := by linarith only [hG.1]
  have h1mNN : 0 ≤ 1 - g0Val i := by linarith only [hGU]
  have hGs := unitAct32_gate_shift_bounds i hi (getB32 s4.mem.params.bg i)
    (h4.bg_props i hi).1 (3 / 100) (Or.inl rfl) (h4.bg_props i hi).2.1
  simp only [↓reduceIte] at hGs
  set g4 := Acorn.Cslu.unitAct32 .gate (getB32 s4.mem.params.bg i)
  set v4 := Acorn.Cslu.unitAct32 .value (getB32 s4.mem.params.bv i)
  have hBvS : |numerical32 (getB32 s4.mem.params.bv i)| ≤ 11 / 100 := by
    by_cases hEv : i % 2 = 0
    · exact (h4.bv_even i hi hEv).2.1
    · exact (h4.bv_odd i hi (by omega)).2.1.trans (by norm_num)
  have hV := unitAct32_value_small_props (getB32 s4.mem.params.bv i) (hBvB i hi).1
    (hBvS.trans (by norm_num))
  have hH3 := h4.hCur_props i hi
  have hH3Le : |numerical32 (getB32 s4.mem.dyn.hCur i)| ≤ 1 / 2 := by
    have hQuad : g0Val i * (1 - g0Val i) ≤ 1 / 4 := by
      nlinarith only [sq_nonneg (g0Val i - 1 / 2)]
    linarith only [hH3.2.1, hQuad, hGU]
  have hStep := csluStep32_small_approx (getB32 s4.mem.dyn.hCur i) g4 v4
    hH3.1 hGs.1 hV.1 hH3Le (by nlinarith only [hGs.2.1, hG.1])
    (by nlinarith only [hGs.2.2.1, hGU]) (by linarith only [hV.2.1, hBvS])
  have hErr := abs_le.mp hStep.2
  have h1mG4NN : 0 ≤ 1 - numerical32 g4 := by nlinarith only [hGs.2.2.1, hGU]
  have hG4NN : 0 ≤ numerical32 g4 := by nlinarith only [hGs.2.1, hG.1]
  rw [hF.2.2]
  refine ⟨hStep.1, ?_, fun hEv => ?_, fun hOdd => ?_⟩
  · have hTri : |numerical32 (Acorn.Cslu.csluStep32 (getB32 s4.mem.dyn.hCur i) g4 v4)| ≤
        (1 - numerical32 g4) * |numerical32 (getB32 s4.mem.dyn.hCur i)| +
        numerical32 g4 * |numerical32 v4| + 1 / 1000000 := by
      have hA := abs_add_le ((1 - numerical32 g4) * numerical32 (getB32 s4.mem.dyn.hCur i))
        (numerical32 g4 * numerical32 v4)
      rw [abs_mul, abs_mul, abs_of_nonneg h1mG4NN, abs_of_nonneg hG4NN] at hA
      have hB := abs_sub_abs_le_abs_sub
        (numerical32 (Acorn.Cslu.csluStep32 (getB32 s4.mem.dyn.hCur i) g4 v4))
        ((1 - numerical32 g4) * numerical32 (getB32 s4.mem.dyn.hCur i) +
          numerical32 g4 * numerical32 v4)
      linarith only [hA, hB, hStep.2]
    have hM1 : (1 - numerical32 g4) * |numerical32 (getB32 s4.mem.dyn.hCur i)| ≤
        (1032 / 1000) * (1 - g0Val i) *
          (g0Val i * (1 - g0Val i) * (503 / 10000) + g0Val i * (102 / 1000) + 1 / 100000) :=
      mul_le_mul hGs.2.2.2 hH3.2.1 (abs_nonneg _) (by linarith only [h1mNN])
    have hM2 : numerical32 g4 * |numerical32 v4| ≤
        (1032 / 1000) * g0Val i * (11 / 100 + 1 / 4000000) :=
      mul_le_mul hGs.2.2.1 (by linarith only [hV.2.1, hBvS]) (abs_nonneg _)
        (by linarith only [hGNN])
    have hG1Sq : 0 ≤ g0Val i * (1 - g0Val i) ^ 2 := mul_nonneg hGNN (sq_nonneg _)
    have hG1G : 0 ≤ g0Val i * (1 - g0Val i) := mul_nonneg hGNN h1mNN
    nlinarith only [hTri, hM1, hM2, hG1Sq, hG1G, hGNN, h1mNN]
  · have hE3 := hH3.2.2.1 hEv
    have hBV := h4.bv_even i hi hEv
    have hW0B := percW0_abs_le seed a0 i hi
    have hW0NN : 0 ≤ |percW0 seed a0 i| := abs_nonneg _
    have hW0G0NN : 0 ≤ |percW0 seed a0 i| * g0Val i := mul_nonneg hW0NN hGNN
    have hW0G1NN : 0 ≤ |percW0 seed a0 i| * g0Val i * (1 - g0Val i) := mul_nonneg hW0G0NN h1mNN
    have hW0G2NN : 0 ≤ |percW0 seed a0 i| * g0Val i * (1 - g0Val i) ^ 2 :=
      mul_nonneg hW0G0NN (sq_nonneg _)
    have hVG4 : |percW0 seed a0 i| * (numerical32 g4 * |numerical32 v4|) ≤
        (827 / 100000) * (|percW0 seed a0 i| * g0Val i) + 62 / 10000000 := by
      have hP1 : |percW0 seed a0 i| * (numerical32 g4 * |numerical32 v4|) ≤
          (1032 / 1000) * (|percW0 seed a0 i| * g0Val i *
            (|numerical32 (getB32 s4.mem.params.bv i)| + 1 / 4000000)) := by
        have h1 : numerical32 g4 * |numerical32 v4| ≤
            ((1032 / 1000) * g0Val i) *
              (|numerical32 (getB32 s4.mem.params.bv i)| + 1 / 4000000) :=
          mul_le_mul hGs.2.2.1 hV.2.1 (abs_nonneg _) (by linarith only [hGNN])
        have h2 := mul_le_mul_of_nonneg_left h1 hW0NN
        linarith only [h2]
      nlinarith only [hP1, hBV.2.2.1, hW0B, hGNN, hGU, hW0G0NN]
    constructor
    · have hTri : |percW0 seed a0 i| *
          |numerical32 (Acorn.Cslu.csluStep32 (getB32 s4.mem.dyn.hCur i) g4 v4)| ≤
          (1 - numerical32 g4) *
            (|percW0 seed a0 i| * |numerical32 (getB32 s4.mem.dyn.hCur i)|) +
          |percW0 seed a0 i| * (numerical32 g4 * |numerical32 v4|) +
          |percW0 seed a0 i| * (1 / 1000000) := by
        have hA := abs_add_le ((1 - numerical32 g4) * numerical32 (getB32 s4.mem.dyn.hCur i))
          (numerical32 g4 * numerical32 v4)
        rw [abs_mul, abs_mul, abs_of_nonneg h1mG4NN, abs_of_nonneg hG4NN] at hA
        have hB := abs_sub_abs_le_abs_sub
          (numerical32 (Acorn.Cslu.csluStep32 (getB32 s4.mem.dyn.hCur i) g4 v4))
          ((1 - numerical32 g4) * numerical32 (getB32 s4.mem.dyn.hCur i) +
            numerical32 g4 * numerical32 v4)
        have hRaw : |numerical32 (Acorn.Cslu.csluStep32 (getB32 s4.mem.dyn.hCur i) g4 v4)| ≤
            (1 - numerical32 g4) * |numerical32 (getB32 s4.mem.dyn.hCur i)| +
              numerical32 g4 * |numerical32 v4| + 1 / 1000000 := by
          linarith only [hA, hB, hStep.2]
        have hM := mul_le_mul_of_nonneg_left hRaw hW0NN
        rw [mul_add, mul_add] at hM
        have hAssoc : |percW0 seed a0 i| *
            ((1 - numerical32 g4) * |numerical32 (getB32 s4.mem.dyn.hCur i)|) =
            (1 - numerical32 g4) *
            (|percW0 seed a0 i| * |numerical32 (getB32 s4.mem.dyn.hCur i)|) := by ring
        linarith only [hM, hAssoc]
      have hM1 : (1 - numerical32 g4) *
          (|percW0 seed a0 i| * |numerical32 (getB32 s4.mem.dyn.hCur i)|) ≤
          (1032 / 1000) * (1 - g0Val i) *
            (|percW0 seed a0 i| * g0Val i * (1 - g0Val i) * (503 / 10000) +
              |percW0 seed a0 i| * g0Val i * (15 / 10000) + 8 / 1000000) :=
        mul_le_mul hGs.2.2.2 hE3.1 (mul_nonneg hW0NN (abs_nonneg _)) (by linarith only [h1mNN])
      nlinarith only [hTri, hM1, hVG4, hW0B, hW0G0NN, hW0G1NN, hW0G2NN, hGNN, hGU, h1mNN]
    · have hStepW : (1 - numerical32 g4) *
          (rSign rPos * percW0 seed a0 i * numerical32 (getB32 s4.mem.dyn.hCur i)) +
          numerical32 g4 * (rSign rPos * percW0 seed a0 i * numerical32 v4) -
          |percW0 seed a0 i| * (1 / 1000000) ≤
          rSign rPos * percW0 seed a0 i *
            numerical32 (Acorn.Cslu.csluStep32 (getB32 s4.mem.dyn.hCur i) g4 v4) := by
        have hD : |rSign rPos * percW0 seed a0 i *
            (numerical32 (Acorn.Cslu.csluStep32 (getB32 s4.mem.dyn.hCur i) g4 v4) -
              ((1 - numerical32 g4) * numerical32 (getB32 s4.mem.dyn.hCur i) +
                numerical32 g4 * numerical32 v4))| ≤ |percW0 seed a0 i| * (1 / 1000000) := by
          rw [abs_mul, abs_mul, rSign_abs, one_mul]
          exact mul_le_mul_of_nonneg_left hStep.2 hW0NN
        linarith only [(abs_le.mp hD).1]
      have hVLo : -((827 / 100000) * (|percW0 seed a0 i| * g0Val i) + 62 / 10000000) ≤
          numerical32 g4 * (rSign rPos * percW0 seed a0 i * numerical32 v4) := by
        have hAbs : |numerical32 g4 * (rSign rPos * percW0 seed a0 i * numerical32 v4)| =
            |percW0 seed a0 i| * (numerical32 g4 * |numerical32 v4|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hG4NN, rSign_abs, one_mul]; ring
        linarith only [(abs_le.mp (hAbs ▸ hVG4)).1]
      by_cases hBig : 2 / 10000 ≤ |percW0 seed a0 i| * g0Val i
      · have hPos := hE3.2.2 hBig
        have h1m : (1 - numerical32 g4) *
            ((27 / 1000) * |percW0 seed a0 i| * g0Val i * (1 - g0Val i) - 9 / 1000000) ≤
            (1 - numerical32 g4) *
              (rSign rPos * percW0 seed a0 i * numerical32 (getB32 s4.mem.dyn.hCur i)) :=
          mul_le_mul_of_nonneg_left hPos h1mG4NN
        have hC1 : (1 - (1032 / 1000) * g0Val i) * (1 - g0Val i) * (27 / 1000) ≥ 65 / 10000 := by
          nlinarith only [hG.1, hGU]
        have hC2 : (1 - (1032 / 1000) * g0Val i) *
            ((27 / 1000) * |percW0 seed a0 i| * g0Val i * (1 - g0Val i)) ≤
            (1 - numerical32 g4) *
              ((27 / 1000) * |percW0 seed a0 i| * g0Val i * (1 - g0Val i)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hGs.2.2.1])
            (by nlinarith only [hW0G1NN])
        have hC3 : (65 / 10000) * (|percW0 seed a0 i| * g0Val i) ≤
            (1 - (1032 / 1000) * g0Val i) *
              ((27 / 1000) * |percW0 seed a0 i| * g0Val i * (1 - g0Val i)) := by
          nlinarith only [hC1, hW0G0NN]
        nlinarith only [hStepW, hVLo, h1m, hC2, hC3, hG4NN, hW0B, hW0G0NN]
      · push Not at hBig
        have h1m : (1 - numerical32 g4) *
            (-(15 / 10000) * (|percW0 seed a0 i| * g0Val i) - 9 / 1000000) ≤
            (1 - numerical32 g4) *
              (rSign rPos * percW0 seed a0 i * numerical32 (getB32 s4.mem.dyn.hCur i)) :=
          mul_le_mul_of_nonneg_left hE3.2.1 h1mG4NN
        nlinarith only [hStepW, hVLo, h1m, hBig, hG4NN, h1mG4NN, hW0B, hW0G0NN]
  · have hGEq : g4 = Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) :=
      unitAct32_gate_eq_initBg i hi _ (h4.bg_props i hi).1 ((h4.bg_props i hi).2.2 hOdd)
    have hGVal : numerical32 g4 = g0Val i := by rw [hGEq]; rfl
    have hO3 := hH3.2.2.2 hOdd; dsimp only at hO3
    have hBV := h4.bv_odd i hi hOdd; dsimp only at hBV
    set j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i
    set j2 : ℚ := percOddC seed a0 i - percOddM seed a0 i
    have hJ1B : |j1| ≤ 566 / 10000 :=
      (abs_add_le _ _).trans (by
        linarith only [percOddC_abs_le seed a0 i hi, percOddM_abs_le seed a0 i hi])
    have hJ2B : |j2| ≤ 566 / 10000 := by
      have h := abs_sub_le (percOddC seed a0 i) 0 (percOddM seed a0 i)
      rw [sub_zero, zero_sub, abs_neg] at h
      linarith only [h, percOddC_abs_le seed a0 i hi, percOddM_abs_le seed a0 i hi]
    rw [hGVal] at hStep hErr h1mG4NN hG4NN
    refine ⟨?_, ?_, fun hJ2S => ?_, fun hJ2L => ?_⟩
    · have hTri : |numerical32 (Acorn.Cslu.csluStep32 (getB32 s4.mem.dyn.hCur i) g4 v4)| ≤
          (1 - g0Val i) * |numerical32 (getB32 s4.mem.dyn.hCur i)| +
          g0Val i * |numerical32 v4| + 1 / 1000000 := by
        have hA := abs_add_le ((1 - g0Val i) * numerical32 (getB32 s4.mem.dyn.hCur i))
          (g0Val i * numerical32 v4)
        rw [abs_mul, abs_mul, abs_of_nonneg h1mNN, abs_of_nonneg hGNN] at hA
        have hB := abs_sub_abs_le_abs_sub
          (numerical32 (Acorn.Cslu.csluStep32 (getB32 s4.mem.dyn.hCur i) g4 v4))
          ((1 - g0Val i) * numerical32 (getB32 s4.mem.dyn.hCur i) + g0Val i * numerical32 v4)
        linarith only [hA, hB, hStep.2]
      have hM1 := mul_le_mul_of_nonneg_left hH3.2.1 h1mNN
      have hM2 := mul_le_mul_of_nonneg_left (show |numerical32 v4| ≤ 101 / 1000 + 1 / 4000000 by
        linarith only [hV.2.1, hBV.2.1]) hGNN
      nlinarith only [hTri, hM1, hM2, hGNN, h1mNN]
    · have hStepJ : (1 - g0Val i) * (rSign rPos * j1 * numerical32 (getB32 s4.mem.dyn.hCur i)) +
          rSign rPos * j1 * g0Val i * numerical32 v4 - |j1| * (1 / 1000000) ≤
          rSign rPos * j1 *
            numerical32 (Acorn.Cslu.csluStep32 (getB32 s4.mem.dyn.hCur i) g4 v4) := by
        have hD : |rSign rPos * j1 *
            (numerical32 (Acorn.Cslu.csluStep32 (getB32 s4.mem.dyn.hCur i) g4 v4) -
              ((1 - g0Val i) * numerical32 (getB32 s4.mem.dyn.hCur i) +
                g0Val i * numerical32 v4))| ≤ |j1| * (1 / 1000000) := by
          rw [abs_mul, abs_mul, rSign_abs, one_mul]
          exact mul_le_mul_of_nonneg_left hStep.2 (abs_nonneg _)
        linarith only [(abs_le.mp hD).1]
      have hM1 := mul_le_mul_of_nonneg_left hO3.1 h1mNN
      have hL1 : 0 ≤ (14 / 10000) * (|j1| * g0Val i) + 6 / 1000000 := by
        nlinarith only [abs_nonneg j1, hGNN]
      have hV1 := hV.2.2.2 (rSign rPos * j1 * g0Val i)
        ((14 / 10000) * (|j1| * g0Val i) + 6 / 1000000) hL1 (by linarith only [hBV.2.2.1])
      have hAbsC : |rSign rPos * j1 * g0Val i| = |j1| * g0Val i := by
        rw [abs_mul, abs_mul, rSign_abs, one_mul, abs_of_nonneg hGNN]
      rw [hAbsC] at hV1
      nlinarith only [hStepJ, hM1, hV1, hJ1B, hGU, hGNN]
    · have hStepJ : (1 - g0Val i) * (rSign rPos * j2 * numerical32 (getB32 s4.mem.dyn.hCur i)) +
          rSign rPos * j2 * g0Val i * numerical32 v4 - |j2| * (1 / 1000000) ≤
          rSign rPos * j2 *
            numerical32 (Acorn.Cslu.csluStep32 (getB32 s4.mem.dyn.hCur i) g4 v4) := by
        have hD : |rSign rPos * j2 *
            (numerical32 (Acorn.Cslu.csluStep32 (getB32 s4.mem.dyn.hCur i) g4 v4) -
              ((1 - g0Val i) * numerical32 (getB32 s4.mem.dyn.hCur i) +
                g0Val i * numerical32 v4))| ≤ |j2| * (1 / 1000000) := by
          rw [abs_mul, abs_mul, rSign_abs, one_mul]
          exact mul_le_mul_of_nonneg_left hStep.2 (abs_nonneg _)
        linarith only [(abs_le.mp hD).1]
      have hM1 := mul_le_mul_of_nonneg_left (hO3.2.1 hJ2S) h1mNN
      have hL1 : 0 ≤ (55 / 100000) * g0Val i + 6 / 1000000 := by linarith only [hGNN]
      have hV1 := hV.2.2.2 (rSign rPos * j2 * g0Val i)
        ((55 / 100000) * g0Val i + 6 / 1000000) hL1 (by linarith only [hBV.2.2.2.1 hJ2S])
      have hAbsC : |rSign rPos * j2 * g0Val i| = |j2| * g0Val i := by
        rw [abs_mul, abs_mul, rSign_abs, one_mul, abs_of_nonneg hGNN]
      rw [hAbsC] at hV1
      nlinarith only [hStepJ, hM1, hV1, hJ2B, hGU, hGNN, h1mNN]
    · have hStepJ : (1 - g0Val i) * (rSign rPos * j2 * numerical32 (getB32 s4.mem.dyn.hCur i)) +
          rSign rPos * j2 * g0Val i * numerical32 v4 - |j2| * (1 / 1000000) ≤
          rSign rPos * j2 *
            numerical32 (Acorn.Cslu.csluStep32 (getB32 s4.mem.dyn.hCur i) g4 v4) := by
        have hD : |rSign rPos * j2 *
            (numerical32 (Acorn.Cslu.csluStep32 (getB32 s4.mem.dyn.hCur i) g4 v4) -
              ((1 - g0Val i) * numerical32 (getB32 s4.mem.dyn.hCur i) +
                g0Val i * numerical32 v4))| ≤ |j2| * (1 / 1000000) := by
          rw [abs_mul, abs_mul, rSign_abs, one_mul]
          exact mul_le_mul_of_nonneg_left hStep.2 (abs_nonneg _)
        linarith only [(abs_le.mp hD).1]
      have hM1 := mul_le_mul_of_nonneg_left (hO3.2.2 hJ2L) h1mNN
      have hL1 : 0 ≤ (14 / 10000) * (|j2| * g0Val i) + 6 / 1000000 := by
        nlinarith only [abs_nonneg j2, hGNN]
      have hV1 := hV.2.2.2 (rSign rPos * j2 * g0Val i)
        ((14 / 10000) * (|j2| * g0Val i) + 6 / 1000000) hL1
        (by linarith only [hBV.2.2.2.2.1 hJ2L])
      have hAbsC : |rSign rPos * j2 * g0Val i| = |j2| * g0Val i := by
        rw [abs_mul, abs_mul, rSign_abs, one_mul, abs_of_nonneg hGNN]
      rw [hAbsC] at hV1
      nlinarith only [hStepJ, hM1, hV1, hJ2B, hGU, hGNN, h1mNN]


end AcornVerif.V2.CsluPerceivingStep4
