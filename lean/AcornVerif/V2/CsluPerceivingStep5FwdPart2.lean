module

public import AcornVerif.V2.CsluPerceivingStep5FwdPart2a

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

theorem perc_step5_rec_fwd_odd (seed : UInt64) (a0 : Fin 2) (rPos cPos : Bool)
    (s5 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h5 : PercInv5 seed a0 rPos s5)
    (obs5 : Array Binary32)
    (hObs5 : ∀ i, getB32 obs5 i =
      if 32 ≤ i ∧ i < 36 then (if cPos then cPos32 else cNeg32)
      else if 48 ≤ i ∧ i < 52 then cPos32 else .zero) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let h5Arr := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s5.mem obs5).val.2.2
    ∀ k, k < 8 →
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
            rSign rPos * j2 * numerical32 (getB32 h5Arr i)) := by
  dsimp only
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  obtain ⟨hFwd, hObsSlot⟩ := perc_step5_rec_fwd_setup seed a0 rPos cPos s5 h5 obs5 hObs5
  set h5Arr := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s5.mem obs5).val.2.2
  intro k hk
  set i := 2 * k + 1
  have hi : i < 16 := by omega
  have hOdd : i % 2 = 1 := by omega
  obtain ⟨zv, hZvF, hZvE, hH5Eq⟩ := hFwd i hi
  have hG := g0Val_all_bounds i hi
  have hGU : g0Val i ≤ 1 / 2 := hG.2.2
  have hGNN : 0 ≤ g0Val i := by linarith only [hG.1]
  have h1mNN : 0 ≤ 1 - g0Val i := by linarith only [hGU]
  have hC := cPos32_bounds_p
  have hGEq : Acorn.Cslu.unitAct32 .gate (getB32 s5.mem.params.bg i) =
      Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i) :=
    unitAct32_gate_eq_initBg i hi _ (h5.bg_props i hi).1 ((h5.bg_props i hi).2.2 hOdd)
  set g5 := Acorn.Cslu.unitAct32 .gate (getB32 s5.mem.params.bg i)
  set v5 := Acorn.Cslu.unitAct32 .value zv
  have hGVal : numerical32 g5 = g0Val i := by rw [hGEq]; rfl
  have hGF : g5.Finite := by rw [hGEq]; exact unitAct32_gate_init_fin i hi
  obtain ⟨⟨k1, hk1, hK1⟩, ⟨k2, hk2, hK2⟩⟩ := percSlotKind_odd_exists i hi hOdd
  have hWO := h5.wv_odd i k1 k2 hi hk1 hk2 hOdd hK1 hK2; dsimp only at hWO
  have hBV := h5.bv_odd i hi hOdd; dsimp only at hBV
  have hH4 := h5.hCur_props i hi
  have hO4 := hH4.2.2.2 hOdd; dsimp only at hO4
  have hSlotEq : (∑ m ∈ Finset.range 16, numerical32 (getB32 s5.mem.params.wv (i * 16 + m)) *
      numerical32 (getB32 obs5 (Acorn.Cslu.slotChannel 64 8 i m))) =
      numerical32 cPos32 *
        (cSign cPos * numerical32 (getB32 s5.mem.params.wv (i * 16 + k1)) +
          numerical32 (getB32 s5.mem.params.wv (i * 16 + k2))) := by
    have hNe12 : k1 ≠ k2 := fun h => by rw [h] at hK1; omega
    have hSub : {k1, k2} ⊆ Finset.range 16 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr ‹_›
    rw [← Finset.sum_subset hSub]
    · rw [Finset.sum_pair hNe12, hObsSlot i k1, hObsSlot i k2, ite_eq_left hK1,
        ite_eq_right (by omega), ite_eq_left hK2]; ring
    · intro m hm hNot
      have hm16 : m < 16 := Finset.mem_range.mp hm
      have hN1 : percSlotKind i m ≠ 1 := fun h => by
        have hEq := percSlotKind_odd_unique i m k1 hi hm16 hk1 hOdd (by omega) (h.trans hK1.symm)
        exact hNot (hEq ▸ Finset.mem_insert_self _ _)
      have hN2 : percSlotKind i m ≠ 2 := fun h =>
        hNot (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
          (percSlotKind_odd_unique i m k2 hi hm16 hk2 hOdd (by omega) (h.trans hK2.symm))))
      rw [hObsSlot i m, ite_eq_right hN1, ite_eq_right hN2, mul_zero]
  rw [hSlotEq] at hZvE
  have hV := unitAct32_value_sign_props zv hZvF
  have hZvSmall : |numerical32 zv| ≤ 4 / 10 := by
    have h1 := abs_le.mp hZvE; have h2 := abs_le.mp hBV.2.1
    have h3 : |numerical32 cPos32 *
        (cSign cPos * numerical32 (getB32 s5.mem.params.wv (i * 16 + k1)) +
          numerical32 (getB32 s5.mem.params.wv (i * 16 + k2)))| ≤ 20 / 100 := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hC.1])]
      have hW : |cSign cPos * numerical32 (getB32 s5.mem.params.wv (i * 16 + k1)) +
          numerical32 (getB32 s5.mem.params.wv (i * 16 + k2))| ≤ 156 / 1000 := by
        cases cPos
        · simp only [cSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
          exact hWO.2.2.2.2.2.1.trans (by norm_num)
        · simp only [cSign, ↓reduceIte, one_mul]; exact hWO.2.2.2.2.1
      have hWN : 0 ≤ |cSign cPos * numerical32 (getB32 s5.mem.params.wv (i * 16 + k1)) +
          numerical32 (getB32 s5.mem.params.wv (i * 16 + k2))| := abs_nonneg _
      nlinarith only [hW, hC.2, hWN]
    have h3' := abs_le.mp h3; rw [abs_le]; constructor <;> linarith
  have hH4Le : |numerical32 (getB32 s5.mem.dyn.hCur i)| ≤ 1 / 2 := by
    have h1 : g0Val i * (1 - g0Val i) ^ 2 ≤ 1 / 4 := by
      have hA : g0Val i * (1 - g0Val i) ≤ 1 / 4 := by nlinarith only [sq_nonneg (g0Val i - 1 / 2)]
      nlinarith only [hA, hGNN, hGU]
    have h2 : g0Val i * (2 - g0Val i) ≤ 1 := by nlinarith only [hGNN, hGU]
    linarith only [hH4.2.1, h1, h2]
  have hStep := csluStep32_small_approx (getB32 s5.mem.dyn.hCur i) g5 v5
    hH4.1 hGF hV.1 hH4Le (by rw [hGVal]; linarith only [hG.1])
    (by rw [hGVal]; linarith only [hGU]) (by linarith only [hV.2.1, hZvSmall])
  rw [hGVal] at hStep
  set j1 : ℚ := percOddC seed a0 i + percOddM seed a0 i
  set j2 : ℚ := percOddC seed a0 i - percOddM seed a0 i
  have hJ1B : |j1| ≤ 566 / 10000 :=
    (abs_add_le _ _).trans (by
      linarith only [percOddC_abs_le seed a0 i hi, percOddM_abs_le seed a0 i hi])
  have hJ2B : |j2| ≤ 566 / 10000 := by
    have h := abs_sub_le (percOddC seed a0 i) 0 (percOddM seed a0 i)
    rw [sub_zero, zero_sub, abs_neg] at h
    linarith only [h, percOddC_abs_le seed a0 i hi, percOddM_abs_le seed a0 i hi]
  cases cPos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [cSign] at hZvE; simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hZvE
    have hStepJ : (1 - g0Val i) * (rSign rPos * j2 * numerical32 (getB32 s5.mem.dyn.hCur i)) +
        rSign rPos * j2 * g0Val i * numerical32 v5 - |j2| * (1 / 1000000) ≤
        rSign rPos * j2 * numerical32 (getB32 h5Arr i) := by
      rw [hH5Eq]
      have hD : |rSign rPos * j2 *
          (numerical32 (Acorn.Cslu.csluStep32 (getB32 s5.mem.dyn.hCur i) g5 v5) -
            ((1 - g0Val i) * numerical32 (getB32 s5.mem.dyn.hCur i) +
              g0Val i * numerical32 v5))| ≤ |j2| * (1 / 1000000) := by
        rw [abs_mul, abs_mul, rSign_abs, one_mul]
        exact mul_le_mul_of_nonneg_left hStep.2 (abs_nonneg _)
      linarith only [(abs_le.mp hD).1]
    have hZvJ2 : -(|j2| * g0Val i * (1 / 100000)) ≤ rSign rPos * j2 * g0Val i *
        (numerical32 zv - (numerical32 (getB32 s5.mem.params.bv i) +
          numerical32 cPos32 * (-numerical32 (getB32 s5.mem.params.wv (i * 16 + k1)) +
            numerical32 (getB32 s5.mem.params.wv (i * 16 + k2))))) := by
      have hA : |rSign rPos * j2 * g0Val i *
          (numerical32 zv - (numerical32 (getB32 s5.mem.params.bv i) +
            numerical32 cPos32 * (-numerical32 (getB32 s5.mem.params.wv (i * 16 + k1)) +
              numerical32 (getB32 s5.mem.params.wv (i * 16 + k2)))))| ≤
          |j2| * g0Val i * (1 / 100000) := by
        rw [abs_mul, abs_mul, abs_mul, rSign_abs, one_mul, abs_of_nonneg hGNN]
        exact mul_le_mul_of_nonneg_left hZvE (mul_nonneg (abs_nonneg _) hGNN)
      linarith only [(abs_le.mp hA).1]
    have hAbsC : |rSign rPos * j2 * g0Val i| = |j2| * g0Val i := by
      rw [abs_mul, abs_mul, rSign_abs, one_mul, abs_of_nonneg hGNN]
    constructor
    · intro hJ2S
      have hM1 := mul_le_mul_of_nonneg_left (hO4.2.2.1 hJ2S) h1mNN
      have hW2 := hWO.2.2.2.2.2.2.2
      have hL : 0 ≤ (55 / 100000) * g0Val i +
          (10 / 10000) * (283 / 10000) * (762 / 1000) * g0Val i + 85 / 10000000 := by
        linarith only [hGNN]
      have hIn : -((55 / 100000) * g0Val i +
            (10 / 10000) * (283 / 10000) * (762 / 1000) * g0Val i + 85 / 10000000) ≤
          rSign rPos * j2 * g0Val i * numerical32 zv := by
        have hC1 : |j2| * g0Val i * numerical32 cPos32 ≤
            (283 / 10000) * (762 / 1000) * g0Val i := by
          have h1 := mul_le_mul hJ2S hC.2 (by linarith only [hC.1]) (by norm_num)
          have h2 := mul_le_mul_of_nonneg_right h1 hGNN; linarith only [h2]
        have h1 := hBV.2.2.2.1 hJ2S
        have hSplit : rSign rPos * j2 * g0Val i * numerical32 zv =
            rSign rPos * j2 * g0Val i * numerical32 (getB32 s5.mem.params.bv i) +
            rSign rPos * j2 * g0Val i * numerical32 cPos32 *
              (-numerical32 (getB32 s5.mem.params.wv (i * 16 + k1)) +
                numerical32 (getB32 s5.mem.params.wv (i * 16 + k2))) +
            rSign rPos * j2 * g0Val i *
              (numerical32 zv - (numerical32 (getB32 s5.mem.params.bv i) +
                numerical32 cPos32 * (-numerical32 (getB32 s5.mem.params.wv (i * 16 + k1)) +
                  numerical32 (getB32 s5.mem.params.wv (i * 16 + k2))))) := by ring
        rw [hSplit]; nlinarith only [h1, hW2, hZvJ2, hC1, hJ2S, hGU, hGNN]
      have hV2 := hV.2.2 (rSign rPos * j2 * g0Val i) _ hL hIn
      rw [hAbsC] at hV2
      nlinarith only [hStepJ, hM1, hV2, hJ2S, hGU, hGNN]
    · intro hJ2L
      have hM1 := mul_le_mul_of_nonneg_left (hO4.2.2.2 hJ2L) h1mNN
      have hW2 := hWO.2.2.2.2.2.2.2
      have hL : 0 ≤ (14 / 10000) * (|j2| * g0Val i) +
          (10 / 10000) * (|j2| * (762 / 1000) * g0Val i) + 85 / 10000000 := by
        nlinarith only [abs_nonneg j2, hGNN]
      have hIn : -((14 / 10000) * (|j2| * g0Val i) +
            (10 / 10000) * (|j2| * (762 / 1000) * g0Val i) + 85 / 10000000) ≤
          rSign rPos * j2 * g0Val i * numerical32 zv := by
        have hC1 : |j2| * g0Val i * numerical32 cPos32 ≤ |j2| * (762 / 1000) * g0Val i := by
          have h1 := mul_le_mul_of_nonneg_left hC.2 (mul_nonneg (abs_nonneg j2) hGNN)
          linarith only [h1]
        have h1 := hBV.2.2.2.2 hJ2L
        have hSplit : rSign rPos * j2 * g0Val i * numerical32 zv =
            rSign rPos * j2 * g0Val i * numerical32 (getB32 s5.mem.params.bv i) +
            rSign rPos * j2 * g0Val i * numerical32 cPos32 *
              (-numerical32 (getB32 s5.mem.params.wv (i * 16 + k1)) +
                numerical32 (getB32 s5.mem.params.wv (i * 16 + k2))) +
            rSign rPos * j2 * g0Val i *
              (numerical32 zv - (numerical32 (getB32 s5.mem.params.bv i) +
                numerical32 cPos32 * (-numerical32 (getB32 s5.mem.params.wv (i * 16 + k1)) +
                  numerical32 (getB32 s5.mem.params.wv (i * 16 + k2))))) := by ring
        rw [hSplit]; nlinarith only [h1, hW2, hZvJ2, hC1, hJ2B, hGU, hGNN]
      have hV2 := hV.2.2 (rSign rPos * j2 * g0Val i) _ hL hIn
      rw [hAbsC] at hV2
      nlinarith only [hStepJ, hM1, hV2, hJ2B, hGU, hGNN]
  · simp only [↓reduceIte]
    dsimp only [cSign] at hZvE; simp only [↓reduceIte, one_mul] at hZvE
    have hStepJ : (1 - g0Val i) * (rSign rPos * j1 * numerical32 (getB32 s5.mem.dyn.hCur i)) +
        rSign rPos * j1 * g0Val i * numerical32 v5 - |j1| * (1 / 1000000) ≤
        rSign rPos * j1 * numerical32 (getB32 h5Arr i) := by
      rw [hH5Eq]
      have hD : |rSign rPos * j1 *
          (numerical32 (Acorn.Cslu.csluStep32 (getB32 s5.mem.dyn.hCur i) g5 v5) -
            ((1 - g0Val i) * numerical32 (getB32 s5.mem.dyn.hCur i) +
              g0Val i * numerical32 v5))| ≤ |j1| * (1 / 1000000) := by
        rw [abs_mul, abs_mul, rSign_abs, one_mul]
        exact mul_le_mul_of_nonneg_left hStep.2 (abs_nonneg _)
      linarith only [(abs_le.mp hD).1]
    have hM1 := mul_le_mul_of_nonneg_left hO4.2.1 h1mNN
    have hZvJ1 : -(|j1| * g0Val i * (1 / 100000)) ≤ rSign rPos * j1 * g0Val i *
        (numerical32 zv - (numerical32 (getB32 s5.mem.params.bv i) +
          numerical32 cPos32 * (numerical32 (getB32 s5.mem.params.wv (i * 16 + k1)) +
            numerical32 (getB32 s5.mem.params.wv (i * 16 + k2))))) := by
      have hA : |rSign rPos * j1 * g0Val i *
          (numerical32 zv - (numerical32 (getB32 s5.mem.params.bv i) +
            numerical32 cPos32 * (numerical32 (getB32 s5.mem.params.wv (i * 16 + k1)) +
              numerical32 (getB32 s5.mem.params.wv (i * 16 + k2)))))| ≤
          |j1| * g0Val i * (1 / 100000) := by
        rw [abs_mul, abs_mul, abs_mul, rSign_abs, one_mul, abs_of_nonneg hGNN]
        exact mul_le_mul_of_nonneg_left hZvE (mul_nonneg (abs_nonneg _) hGNN)
      linarith only [(abs_le.mp hA).1]
    have hL : 0 ≤ (339 / 100000) * (|j1| * g0Val i) + 121 / 10000000 := by
      nlinarith only [abs_nonneg j1, hGNN]
    have hIn : -((339 / 100000) * (|j1| * g0Val i) + 121 / 10000000) ≤
        rSign rPos * j1 * g0Val i * numerical32 zv := by
      have hC1 : |j1| * g0Val i * numerical32 cPos32 ≤ |j1| * g0Val i * (762 / 1000) :=
        mul_le_mul_of_nonneg_left hC.2 (mul_nonneg (abs_nonneg j1) hGNN)
      have hSplit : rSign rPos * j1 * g0Val i * numerical32 zv =
          rSign rPos * j1 * g0Val i * numerical32 (getB32 s5.mem.params.bv i) +
          rSign rPos * j1 * g0Val i * numerical32 cPos32 *
            (numerical32 (getB32 s5.mem.params.wv (i * 16 + k1)) +
              numerical32 (getB32 s5.mem.params.wv (i * 16 + k2))) +
          rSign rPos * j1 * g0Val i *
            (numerical32 zv - (numerical32 (getB32 s5.mem.params.bv i) +
              numerical32 cPos32 * (numerical32 (getB32 s5.mem.params.wv (i * 16 + k1)) +
                numerical32 (getB32 s5.mem.params.wv (i * 16 + k2))))) := by ring
      rw [hSplit]; nlinarith only [hBV.2.2.1, hWO.2.2.2.2.2.2.1, hZvJ1, hC1, hJ1B, hGU, hGNN]
    have hV1 := hV.2.2 (rSign rPos * j1 * g0Val i) _ hL hIn
    have hAbsC : |rSign rPos * j1 * g0Val i| = |j1| * g0Val i := by
      rw [abs_mul, abs_mul, rSign_abs, one_mul, abs_of_nonneg hGNN]
    rw [hAbsC] at hV1
    nlinarith only [hStepJ, hM1, hV1, hJ1B, hGU, hGNN]

end AcornVerif.V2.CsluPerceivingStep5
