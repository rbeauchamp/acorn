module

public import AcornVerif.V2.CsluPerceivingStep5FwdPart2
public import AcornVerif.V2.CsluPerceivingStep5FwdPart3

@[expose] public section

namespace AcornVerif.V2.CsluPerceivingStep5

open Acorn Acorn.Features Acorn.Poly Acorn.Wire
open Acorn.R2A2Cap
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite)
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving
open AcornVerif.V2.CsluPerceivingSteps
open AcornVerif.V2.CsluPerceivingStep4

private theorem perc_step5_rec_fwd_even (seed : UInt64) (a0 : Fin 2) (rPos cPos : Bool)
    (s5 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h5 : PercInv5 seed a0 rPos s5)
    (obs5 : Array Binary32)
    (hObs5 : ∀ i, getB32 obs5 i =
      if 32 ≤ i ∧ i < 36 then (if cPos then cPos32 else cNeg32)
      else if 48 ≤ i ∧ i < 52 then cPos32 else .zero) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let h5Arr := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s5.mem obs5).val.2.2
    ∀ k, k < 8 →
      let i := 2 * k
      let g0 := g0Val i
      let w0 := percW0 seed a0 i
      let h4C : ℚ := (1065 / 1000) * (1 - g0) *
        ((1 - g0) ^ 2 * (52 / 1000) + (1 - g0) * (20 / 10000) + 85 / 10000)
      let h4K : ℚ := (1065 / 1000) * (1 - g0) * (20 / 1000000)
      if cPos then
        if i = 0 ∨ i = 8 then
          -(1 - (935 / 1000) * g0) * (17 / 1000000) - 11 / 1000000 - g0 * (35 / 1000000) ≤
            rSign rPos * w0 * numerical32 (getB32 h5Arr i)
        else if i = 4 ∨ i = 12 then
          -((1 - (935 / 1000) * g0) * (18 / 10000) + 215 / 10000) * (|w0| * g0) -
            (1 - (935 / 1000) * g0) * (17 / 1000000) - 26 / 1000000 ≤
            rSign rPos * w0 * numerical32 (getB32 h5Arr i)
        else
          -(1 - (935 / 1000) * g0) * (17 / 1000000) - 20 / 1000000 - g0 * (18 / 1000000) ≤
            rSign rPos * w0 * numerical32 (getB32 h5Arr i)
      else
        if i = 0 then
          -h4K - 14 / 1000000 - g0 * (35 / 1000000) ≤
            -(rSign rPos * w0 * numerical32 (getB32 h5Arr i))
        else if i = 8 then
          -(h4C - 239 / 10000) * (|w0| * g0) - h4K - 15 / 1000000 - g0 * (35 / 1000000) ≤
            -(rSign rPos * w0 * numerical32 (getB32 h5Arr i))
        else if i = 4 ∨ i = 12 then
          -(h4C + 215 / 10000) * (|w0| * g0) - h4K - 26 / 1000000 ≤
            -(rSign rPos * w0 * numerical32 (getB32 h5Arr i))
        else
          -(h4C - 20 / 10000) * (|w0| * g0) - h4K - 25 / 1000000 - g0 * (18 / 1000000) ≤
            -(rSign rPos * w0 * numerical32 (getB32 h5Arr i)) := by
  dsimp only
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  set h5Arr := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s5.mem obs5).val.2.2
  intro k hk
  set i := 2 * k
  have hi : i < 16 := by omega
  have hEv : i % 2 = 0 := by omega
  have hG := g0Val_all_bounds i hi
  have hGU : g0Val i ≤ 1 / 2 := hG.2.2
  have hGNN : 0 ≤ g0Val i := by linarith only [hG.1]
  have h1mNN : 0 ≤ 1 - g0Val i := by linarith only [hGU]
  have hGs := unitAct32_gate_shift_bounds i hi (getB32 s5.mem.params.bg i)
    (h5.bg_props i hi).1 (6 / 100) (Or.inr rfl) (h5.bg_props i hi).2.1
  have hNe3 : (6 / 100 : ℚ) ≠ 3 / 100 := by norm_num
  simp only [hNe3, ↓reduceIte] at hGs
  set g5 := Acorn.Cslu.unitAct32 .gate (getB32 s5.mem.params.bg i)
  have h1mG5NN : 0 ≤ 1 - numerical32 g5 := by nlinarith only [hGs.2.2.1, hGU]
  have hW0B := percW0_abs_le seed a0 i hi
  have hW0NN : 0 ≤ |percW0 seed a0 i| := abs_nonneg _
  have hWGNN : 0 ≤ |percW0 seed a0 i| * g0Val i := mul_nonneg hW0NN hGNN
  have hH4 := h5.hCur_props i hi
  obtain ⟨v5, hStepW, hV5Core⟩ :=
    perc_step5_rec_fwd_even_v5 seed a0 rPos cPos s5 h5 obs5 hObs5 k hk
  have hE4 := hH4.2.2.1 hEv
  cases cPos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [cSign] at hStepW hV5Core
    simp only [Bool.false_eq_true, ↓reduceIte] at hStepW hV5Core
    have hH4Neg : -((1065 / 1000) * (1 - g0Val i) *
          ((1 - g0Val i) ^ 2 * (52 / 1000) + (1 - g0Val i) * (20 / 10000) + 85 / 10000) *
            (|percW0 seed a0 i| * g0Val i) +
          (1065 / 1000) * (1 - g0Val i) * (20 / 1000000)) ≤
        (1 - numerical32 g5) *
          (rSign rPos * (-1) * percW0 seed a0 i * numerical32 (getB32 s5.mem.dyn.hCur i)) := by
      have hA : |rSign rPos * (-1) * percW0 seed a0 i * numerical32 (getB32 s5.mem.dyn.hCur i)| =
          |percW0 seed a0 i| * |numerical32 (getB32 s5.mem.dyn.hCur i)| := by
        rw [abs_mul, abs_mul, abs_mul, rSign_abs, abs_neg, abs_one, one_mul, one_mul]
      have hB1 := (abs_le.mp (hA.symm ▸ hE4.1)).1
      have hM1 := mul_le_mul_of_nonneg_left hB1 h1mG5NN
      have hM2 := mul_le_mul_of_nonneg_right hGs.2.2.2
        (show 0 ≤ |percW0 seed a0 i| * g0Val i * (1 - g0Val i) ^ 2 * (52 / 1000) +
            |percW0 seed a0 i| * g0Val i * (1 - g0Val i) * (20 / 10000) +
            |percW0 seed a0 i| * g0Val i * (85 / 10000) + 20 / 1000000 by
          nlinarith only [hWGNN, h1mNN, sq_nonneg (1 - g0Val i)])
      linarith only [hM1, hM2]
    have hGoalEq : -(rSign rPos * percW0 seed a0 i * numerical32 (getB32 h5Arr i)) =
        rSign rPos * (-1) * percW0 seed a0 i * numerical32 (getB32 h5Arr i) := by ring
    rw [hGoalEq]
    split_ifs with hI0 hI8 hI412
    · have hG0Half : g0Val i = 1 / 2 := by rw [hI0]; exact g0Val_pair_tight 0 (by decide)
      have hCLe : (1065 / 1000) * (1 - g0Val i) *
          ((1 - g0Val i) ^ 2 * (52 / 1000) + (1 - g0Val i) * (20 / 10000) + 85 / 10000) ≤
          120 / 10000 := by rw [hG0Half]; norm_num
      by_cases hBig : 2 / 10000 ≤ |percW0 seed a0 i| * g0Val i
      · have h1 := (hV5Core.1 (Or.inl hI0)).1 hBig
        nlinarith only [hStepW, hH4Neg, h1, hCLe, hWGNN, hW0B, hGNN]
      · push Not at hBig
        have h1 := (hV5Core.1 (Or.inl hI0)).2 hBig
        nlinarith only [hStepW, hH4Neg, h1, hCLe, hBig, hWGNN, hW0B, hGNN]
    · by_cases hBig : 2 / 10000 ≤ |percW0 seed a0 i| * g0Val i
      · have h1 := (hV5Core.1 (Or.inr hI8)).1 hBig
        linarith only [hStepW, hH4Neg, h1, hW0B, hGNN]
      · push Not at hBig
        have h1 := (hV5Core.1 (Or.inr hI8)).2 hBig
        have hCGe : 239 / 10000 ≤ (1065 / 1000) * (1 - g0Val i) *
            ((1 - g0Val i) ^ 2 * (52 / 1000) + (1 - g0Val i) * (20 / 10000) + 85 / 10000) := by
          have hG8 : g0Val i ≤ 5 / 100 := by
            rw [hI8]
            exact (g0Val_pair_tight 4 (by decide)).2.trans (by norm_num)
          nlinarith only [hG8, hGNN]
        nlinarith only [hStepW, hH4Neg, h1, hCGe, hBig, hWGNN, hW0B, hGNN]
    · have h1 := hV5Core.2.1 hI412
      linarith only [hStepW, hH4Neg, h1, hW0B]
    · have hN08 : ¬ (i = 0 ∨ i = 8) := fun h => h.elim hI0 hI8
      by_cases hBig : 2 / 10000 ≤ |percW0 seed a0 i| * g0Val i
      · have h1 := (hV5Core.2.2 hN08 hI412).1 hBig
        linarith only [hStepW, hH4Neg, h1, hW0B, hGNN]
      · push Not at hBig
        have h1 := (hV5Core.2.2 hN08 hI412).2 hBig
        have hCGe : 20 / 10000 ≤ (1065 / 1000) * (1 - g0Val i) *
            ((1 - g0Val i) ^ 2 * (52 / 1000) + (1 - g0Val i) * (20 / 10000) + 85 / 10000) := by
          nlinarith only [hGNN, hGU, sq_nonneg (1 - g0Val i)]
        nlinarith only [hStepW, hH4Neg, h1, hCGe, hBig, hWGNN, hW0B, hGNN]
  · simp only [↓reduceIte]
    dsimp only [cSign] at hStepW hV5Core
    simp only [↓reduceIte, mul_one] at hStepW hV5Core
    have hH4Lo : -((1 - (935 / 1000) * g0Val i) *
          ((18 / 10000) * (|percW0 seed a0 i| * g0Val i) + 17 / 1000000)) ≤
        (1 - numerical32 g5) *
          (rSign rPos * percW0 seed a0 i * numerical32 (getB32 s5.mem.dyn.hCur i)) := by
      have hM1 := mul_le_mul_of_nonneg_left hE4.2 h1mG5NN
      have h1mLe : 1 - numerical32 g5 ≤ 1 - (935 / 1000) * g0Val i := by linarith only [hGs.2.1]
      have hM2 := mul_le_mul_of_nonneg_right h1mLe
        (show 0 ≤ (18 / 10000) * (|percW0 seed a0 i| * g0Val i) + 17 / 1000000 by
          linarith only [hWGNN])
      linarith only [hM1, hM2]
    have h1mLB : 1 - (935 / 1000) * g0Val i ≤ 1 := by linarith only [hGNN]
    have h1mW : (1 - (935 / 1000) * g0Val i) * ((18 / 10000) * (|percW0 seed a0 i| * g0Val i)) ≤
        (18 / 10000) * (|percW0 seed a0 i| * g0Val i) :=
      mul_le_of_le_one_left (by linarith only [hWGNN]) h1mLB
    split_ifs with h08 h412
    · by_cases hBig : 2 / 10000 ≤ |percW0 seed a0 i| * g0Val i
      · have h1 := (hV5Core.1 h08).1 hBig
        linarith only [hStepW, hH4Lo, h1, h1mW, hWGNN, hW0B, hGNN]
      · push Not at hBig
        have h1 := (hV5Core.1 h08).2 hBig
        linarith only [hStepW, hH4Lo, h1, h1mW, hBig, hWGNN, hW0B, hGNN]
    · have h1 := hV5Core.2.1 h412
      linarith only [hStepW, hH4Lo, h1, hW0B]
    · by_cases hBig : 2 / 10000 ≤ |percW0 seed a0 i| * g0Val i
      · have h1 := (hV5Core.2.2 h08 h412).1 hBig
        linarith only [hStepW, hH4Lo, h1, h1mW, hWGNN, hW0B, hGNN]
      · push Not at hBig
        have h1 := (hV5Core.2.2 h08 h412).2 hBig
        linarith only [hStepW, hH4Lo, h1, h1mW, hBig, hWGNN, hW0B, hGNN]


theorem perc_step5_rec_fwd (seed : UInt64) (a0 : Fin 2) (rPos cPos : Bool)
    (s5 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h5 : PercInv5 seed a0 rPos s5)
    (obs5 : Array Binary32)
    (hObs5 : ∀ i, getB32 obs5 i =
      if 32 ≤ i ∧ i < 36 then (if cPos then cPos32 else cNeg32)
      else if 48 ≤ i ∧ i < 52 then cPos32 else .zero) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let h5Arr := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s5.mem obs5).val.2.2
    (∀ i, i < 16 → (getB32 h5Arr i).Finite ∧ |numerical32 (getB32 h5Arr i)| ≤ 1 / 2) ∧
    (∑ i ∈ Finset.range 16, |numerical32 (getB32 h5Arr i)| ≤ 1) ∧
    (∑ k ∈ Finset.range 8, |numerical32 (getB32 h5Arr (2 * k + 1))| ≤ 398 / 1000) ∧
    (∀ k, k < 8 →
      let i := 2 * k
      let g0 := g0Val i
      let w0 := percW0 seed a0 i
      let h4C : ℚ := (1065 / 1000) * (1 - g0) *
        ((1 - g0) ^ 2 * (52 / 1000) + (1 - g0) * (20 / 10000) + 85 / 10000)
      let h4K : ℚ := (1065 / 1000) * (1 - g0) * (20 / 1000000)
      if cPos then
        if i = 0 ∨ i = 8 then
          -(1 - (935 / 1000) * g0) * (17 / 1000000) - 11 / 1000000 - g0 * (35 / 1000000) ≤
            rSign rPos * w0 * numerical32 (getB32 h5Arr i)
        else if i = 4 ∨ i = 12 then
          -((1 - (935 / 1000) * g0) * (18 / 10000) + 215 / 10000) * (|w0| * g0) -
            (1 - (935 / 1000) * g0) * (17 / 1000000) - 26 / 1000000 ≤
            rSign rPos * w0 * numerical32 (getB32 h5Arr i)
        else
          -(1 - (935 / 1000) * g0) * (17 / 1000000) - 20 / 1000000 - g0 * (18 / 1000000) ≤
            rSign rPos * w0 * numerical32 (getB32 h5Arr i)
      else
        if i = 0 then
          -h4K - 14 / 1000000 - g0 * (35 / 1000000) ≤
            -(rSign rPos * w0 * numerical32 (getB32 h5Arr i))
        else if i = 8 then
          -(h4C - 239 / 10000) * (|w0| * g0) - h4K - 15 / 1000000 - g0 * (35 / 1000000) ≤
            -(rSign rPos * w0 * numerical32 (getB32 h5Arr i))
        else if i = 4 ∨ i = 12 then
          -(h4C + 215 / 10000) * (|w0| * g0) - h4K - 26 / 1000000 ≤
            -(rSign rPos * w0 * numerical32 (getB32 h5Arr i))
        else
          -(h4C - 20 / 10000) * (|w0| * g0) - h4K - 25 / 1000000 - g0 * (18 / 1000000) ≤
            -(rSign rPos * w0 * numerical32 (getB32 h5Arr i))) ∧
    (∀ k, k < 8 →
      let i := 2 * k + 1
      let g0 := g0Val i
      let j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i
      let j2 : ℚ := percOddC seed a0 i - percOddM seed a0 i
      if cPos then
        -(20 / 10000) * (|j1| * g0 * (1 - g0) ^ 2) - (14 / 10000) * (|j1| * g0 * (1 - g0)) -
          (339 / 100000) * (|j1| * g0) - (1 - g0) ^ 2 * (9 / 1000000) - (1 - g0) * (7 / 1000000) -
          126 / 10000000 ≤ rSign rPos * j1 * numerical32 (getB32 h5Arr i)
      else
        (|j2| ≤ 283 / 10000 →
          -(283 / 10000) * (503 / 10000) * g0 * (1 - g0) ^ 3 -
            (55 / 100000) * g0 * (1 - g0) * (2 - g0) - (55 / 100000) * g0 -
            (10 / 10000) * (283 / 10000) * (762 / 1000) * g0 -
            (1 - g0) * (16 / 1000000) - 9 / 1000000 ≤
            rSign rPos * j2 * numerical32 (getB32 h5Arr i)) ∧
        (283 / 10000 < |j2| →
          -|j2| * (503 / 10000) * g0 * (1 - g0) ^ 3 -
            (14 / 10000) * (|j2| * g0 * (1 - g0) * (2 - g0)) - (14 / 10000) * (|j2| * g0) -
            (10 / 10000) * (|j2| * (762 / 1000) * g0) -
            (1 - g0) * (16 / 1000000) - 9 / 1000000 ≤
            rSign rPos * j2 * numerical32 (getB32 h5Arr i))) := by
  have hA := perc_step5_rec_fwd_abs seed a0 rPos cPos s5 h5 obs5 hObs5
  exact ⟨hA.1, hA.2.1, hA.2.2,
    perc_step5_rec_fwd_even seed a0 rPos cPos s5 h5 obs5 hObs5,
    perc_step5_rec_fwd_odd seed a0 rPos cPos s5 h5 obs5 hObs5⟩

end AcornVerif.V2.CsluPerceivingStep5
