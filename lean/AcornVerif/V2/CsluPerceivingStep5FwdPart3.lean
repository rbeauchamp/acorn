module

public import AcornVerif.V2.CsluPerceivingStep5FwdPart1a
public import AcornVerif.V2.CsluPerceivingStep5FwdPart2a1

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
open AcornVerif.V2.CsluPerceivingStep4

theorem perc_step5_rec_fwd_even_v5 (seed : UInt64) (a0 : Fin 2) (rPos cPos : Bool)
    (s5 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h5 : PercInv5 seed a0 rPos s5)
    (obs5 : Array Binary32)
    (hObs5 : ∀ i, getB32 obs5 i =
      if 32 ≤ i ∧ i < 36 then (if cPos then cPos32 else cNeg32)
      else if 48 ≤ i ∧ i < 52 then cPos32 else .zero)
    (k : Nat) (hk : k < 8) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let h5Arr := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s5.mem obs5).val.2.2
    let i := 2 * k
    let g5 := Acorn.Cslu.unitAct32 .gate (getB32 s5.mem.params.bg i)
    ∃ v5 : Binary32,
      ((1 - numerical32 g5) *
        (rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 (getB32 s5.mem.dyn.hCur i)) +
        rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 v5 -
        |percW0 seed a0 i| * (1 / 1000000) ≤
        rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 (getB32 h5Arr i)) ∧
      (i = 0 ∨ i = 8 →
        (2 / 10000 ≤ |percW0 seed a0 i| * g0Val i →
          (239 / 10000) * (|percW0 seed a0 i| * g0Val i) - 7 / 1000000 ≤
            rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 v5) ∧
        (|percW0 seed a0 i| * g0Val i < 2 / 10000 →
          -(10 / 1000000) - g0Val i * (35 / 1000000) ≤
            rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 v5)) ∧
      (i = 4 ∨ i = 12 →
        -(215 / 10000) * (|percW0 seed a0 i| * g0Val i) - 25 / 1000000 ≤
          rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 v5) ∧
      (¬ (i = 0 ∨ i = 8) → ¬ (i = 4 ∨ i = 12) →
        (2 / 10000 ≤ |percW0 seed a0 i| * g0Val i →
          (20 / 10000) * (|percW0 seed a0 i| * g0Val i) - 17 / 1000000 ≤
            rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 v5) ∧
        (|percW0 seed a0 i| * g0Val i < 2 / 10000 →
          -(19 / 1000000) - g0Val i * (18 / 1000000) ≤
            rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 v5)) := by
  dsimp only
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  obtain ⟨hFwd, hObsSlot⟩ := perc_step5_rec_fwd_setup seed a0 rPos cPos s5 h5 obs5 hObs5
  set h5Arr := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s5.mem obs5).val.2.2
  set i := 2 * k
  have hi : i < 16 := by omega
  have hEv : i % 2 = 0 := by omega
  obtain ⟨zv, hZvF, hZvE, hH5Eq⟩ := hFwd i hi
  have hG := g0Val_all_bounds i hi
  have hGU : g0Val i ≤ 1 / 2 := hG.2.2
  have hGNN : 0 ≤ g0Val i := by linarith only [hG.1]
  have h1mNN : 0 ≤ 1 - g0Val i := by linarith only [hGU]
  have hC := cPos32_bounds_p
  have hGs := unitAct32_gate_shift_bounds i hi (getB32 s5.mem.params.bg i)
    (h5.bg_props i hi).1 (6 / 100) (Or.inr rfl) (h5.bg_props i hi).2.1
  have hNe3 : (6 / 100 : ℚ) ≠ 3 / 100 := by norm_num
  simp only [hNe3, ↓reduceIte] at hGs
  set g5 := Acorn.Cslu.unitAct32 .gate (getB32 s5.mem.params.bg i)
  set v5 := Acorn.Cslu.unitAct32 .value zv
  have h1mG5NN : 0 ≤ 1 - numerical32 g5 := by nlinarith only [hGs.2.2.1, hGU]
  have hG5NN : 0 ≤ numerical32 g5 := by nlinarith only [hGs.2.1, hG.1]
  have hW0B := percW0_abs_le seed a0 i hi
  have hW0NN : 0 ≤ |percW0 seed a0 i| := abs_nonneg _
  have hWGNN : 0 ≤ |percW0 seed a0 i| * g0Val i := mul_nonneg hW0NN hGNN
  have hBvE := h5.bv_even i hi hEv
  have hCounts := percSlotKind_even_counts i hi hEv
  have hZvAbs : |numerical32 zv| ≤ 1 / 3 := by
    have hSum : |∑ m ∈ Finset.range 16, numerical32 (getB32 s5.mem.params.wv (i * 16 + m)) *
        numerical32 (getB32 obs5 (Acorn.Cslu.slotChannel 64 8 i m))| ≤ 20 / 100 := by
      calc |∑ m ∈ Finset.range 16, _|
          ≤ ∑ m ∈ Finset.range 16, |numerical32 (getB32 s5.mem.params.wv (i * 16 + m)) *
              numerical32 (getB32 obs5 (Acorn.Cslu.slotChannel 64 8 i m))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.range 16,
              (if percSlotKind i m ≠ 0 then (13 / 100) * (762 / 1000) else 0) :=
            Finset.sum_le_sum fun m hm => by
              have hm16 : m < 16 := Finset.mem_range.mp hm
              by_cases h0 : percSlotKind i m = 0
              · rw [ite_eq_right (not_not.mpr h0), h5.wv_inactive i m hi hm16 h0,
                  b32_zero_num, zero_mul, abs_zero]
              · rw [ite_eq_left h0, abs_mul, hObsSlot i m]
                have hX : |if percSlotKind i m = 1 then cSign cPos * numerical32 cPos32
                    else if percSlotKind i m = 2 then numerical32 cPos32 else 0| ≤ 762 / 1000 := by
                  split
                  · rw [abs_mul, cSign_abs, one_mul, abs_of_nonneg (by linarith only [hC.1])]
                    exact hC.2
                  · split
                    · rw [abs_of_nonneg (by linarith only [hC.1])]; exact hC.2
                    · rw [abs_zero]; norm_num
                exact mul_le_mul (h5.wv_even i m hi hm16 hEv).2.1 hX (abs_nonneg _) (by norm_num)
        _ = ((Finset.range 16).filter fun m => percSlotKind i m ≠ 0).card *
              ((13 / 100) * (762 / 1000)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 20 / 100 := by rw [percSlotKind_active_count i hi]; norm_num
    have h1 := abs_le.mp hZvE; have h2 := abs_le.mp hBvE.2.1; have h3 := abs_le.mp hSum
    rw [abs_le]; constructor <;> linarith
  have hV := unitAct32_value_gain_props zv hZvF hZvAbs
  have hH4 := h5.hCur_props i hi
  have hH4Le : |numerical32 (getB32 s5.mem.dyn.hCur i)| ≤ 1 / 2 := by
    have h1 : g0Val i * (1 - g0Val i) ^ 2 ≤ 1 / 4 := by
      have hA : g0Val i * (1 - g0Val i) ≤ 1 / 4 := by nlinarith only [sq_nonneg (g0Val i - 1 / 2)]
      nlinarith only [hA, hGNN, hGU]
    have h2 : g0Val i * (2 - g0Val i) ≤ 1 := by nlinarith only [hGNN, hGU]
    linarith only [hH4.2.1, h1, h2]
  have hStep := csluStep32_small_approx (getB32 s5.mem.dyn.hCur i) g5 v5
    hH4.1 hGs.1 hV.1 hH4Le (by nlinarith only [hGs.2.1, hG.1])
    (by nlinarith only [hGs.2.2.1, hGU]) (by linarith only [hV.2.1, hZvAbs])
  have hStepW : (1 - numerical32 g5) *
      (rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 (getB32 s5.mem.dyn.hCur i)) +
      rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 v5 -
      |percW0 seed a0 i| * (1 / 1000000) ≤
      rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 (getB32 h5Arr i) := by
    rw [hH5Eq]
    have hD : |rSign rPos * cSign cPos * percW0 seed a0 i *
        (numerical32 (Acorn.Cslu.csluStep32 (getB32 s5.mem.dyn.hCur i) g5 v5) -
          ((1 - numerical32 g5) * numerical32 (getB32 s5.mem.dyn.hCur i) +
            numerical32 g5 * numerical32 v5))| ≤ |percW0 seed a0 i| * (1 / 1000000) := by
      rw [abs_mul, abs_mul, abs_mul, rSign_abs, cSign_abs, one_mul, one_mul]
      exact mul_le_mul_of_nonneg_left hStep.2 hW0NN
    linarith only [(abs_le.mp hD).1]
  have hBvTerm : -(1065 / 1000) * ((95 / 10000) * (|percW0 seed a0 i| * g0Val i) + 6 / 1000000) ≤
      rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 *
        numerical32 (getB32 s5.mem.params.bv i) := by
    have hA : |rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 *
        numerical32 (getB32 s5.mem.params.bv i)| ≤
        (1065 / 1000) * ((95 / 10000) * (|percW0 seed a0 i| * g0Val i) + 6 / 1000000) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, rSign_abs, cSign_abs, one_mul, one_mul,
        abs_of_nonneg hG5NN]
      have hM := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hGs.2.2.1
          (abs_nonneg (numerical32 (getB32 s5.mem.params.bv i)))) hW0NN
      have hEq : |percW0 seed a0 i| * ((1065 / 1000) * g0Val i *
          |numerical32 (getB32 s5.mem.params.bv i)|) =
          (1065 / 1000) * (|percW0 seed a0 i| * g0Val i *
            |numerical32 (getB32 s5.mem.params.bv i)|) := by ring
      nlinarith only [hM, hEq, hBvE.2.2]
    linarith only [(abs_le.mp hA).1]
  have hSlotDecomp : rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 *
      (∑ m ∈ Finset.range 16, numerical32 (getB32 s5.mem.params.wv (i * 16 + m)) *
        numerical32 (getB32 obs5 (Acorn.Cslu.slotChannel 64 8 i m))) =
      (∑ m ∈ (Finset.range 16).filter (fun m => percSlotKind i m = 1),
        numerical32 g5 * numerical32 cPos32 *
          (rSign rPos * percW0 seed a0 i * numerical32 (getB32 s5.mem.params.wv (i * 16 + m)))) +
      (∑ m ∈ (Finset.range 16).filter (fun m => percSlotKind i m = 2),
        rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 *
          numerical32 (getB32 s5.mem.params.wv (i * 16 + m)) * numerical32 cPos32) := by
    rw [Finset.mul_sum]
    have hDisj : Disjoint ((Finset.range 16).filter fun m => percSlotKind i m = 1)
        ((Finset.range 16).filter fun m => percSlotKind i m = 2) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hSub : (Finset.range 16).filter (fun m => percSlotKind i m = 1) ∪
        (Finset.range 16).filter (fun m => percSlotKind i m = 2) ⊆ Finset.range 16 :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.sum_subset hSub (fun m hm hNot => by
      have hN1 : percSlotKind i m ≠ 1 := fun h =>
        hNot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h⟩))
      have hN2 : percSlotKind i m ≠ 2 := fun h =>
        hNot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, h⟩))
      rw [hObsSlot i m, ite_eq_right hN1, ite_eq_right hN2, mul_zero, mul_zero])]
    rw [Finset.sum_union hDisj]
    congr 1
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hK1 := (Finset.mem_filter.mp hm).2
      rw [hObsSlot i m, ite_eq_left hK1]
      have hCS := cSign_sq cPos
      linear_combination (rSign rPos * percW0 seed a0 i * numerical32 g5 *
        numerical32 (getB32 s5.mem.params.wv (i * 16 + m)) * numerical32 cPos32) * hCS
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hK2 := (Finset.mem_filter.mp hm).2
      rw [hObsSlot i m, ite_eq_right (by omega), ite_eq_left hK2]; ring
  have hK2Sum : ∀ m ∈ (Finset.range 16).filter (fun m => percSlotKind i m = 2),
      -(1065 / 1000) * (762 / 1000) *
        ((67 / 10000) * (|percW0 seed a0 i| * g0Val i) + 8 / 1000000) ≤
      rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 *
        numerical32 (getB32 s5.mem.params.wv (i * 16 + m)) * numerical32 cPos32 := by
    intro m hm
    have hm16 : m < 16 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    have hK2 : percSlotKind i m = 2 := (Finset.mem_filter.mp hm).2
    have hW2 := (h5.wv_even i m hi hm16 hEv).2.2.2 hK2
    have hA : |rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 *
        numerical32 (getB32 s5.mem.params.wv (i * 16 + m)) * numerical32 cPos32| ≤
        (1065 / 1000) * (762 / 1000) *
          ((67 / 10000) * (|percW0 seed a0 i| * g0Val i) + 8 / 1000000) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, rSign_abs, cSign_abs, one_mul, one_mul,
        abs_of_nonneg hG5NN, abs_of_nonneg (show 0 ≤ numerical32 cPos32 by linarith only [hC.1])]
      have hM1 : |percW0 seed a0 i| * numerical32 g5 *
          |numerical32 (getB32 s5.mem.params.wv (i * 16 + m))| ≤
          (1065 / 1000) * ((67 / 10000) * (|percW0 seed a0 i| * g0Val i) + 8 / 1000000) := by
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hGs.2.2.1 hW0NN)
          (abs_nonneg (numerical32 (getB32 s5.mem.params.wv (i * 16 + m))))
        have hEq : |percW0 seed a0 i| * ((1065 / 1000) * g0Val i) *
            |numerical32 (getB32 s5.mem.params.wv (i * 16 + m))| =
            (1065 / 1000) * (|percW0 seed a0 i| * g0Val i *
              |numerical32 (getB32 s5.mem.params.wv (i * 16 + m))|) := by ring
        rw [hEq] at h1
        linarith only [h1, hW2]
      have hM2 := mul_le_mul hM1 hC.2 (by linarith only [hC.1]) (by nlinarith only [hWGNN])
      linarith only [hM2]
    linarith only [(abs_le.mp hA).1]
  have hK2Tot : -(((Finset.range 16).filter (fun m => percSlotKind i m = 2)).card : ℚ) *
        ((1065 / 1000) * (762 / 1000) *
          ((67 / 10000) * (|percW0 seed a0 i| * g0Val i) + 8 / 1000000)) ≤
      ∑ m ∈ (Finset.range 16).filter (fun m => percSlotKind i m = 2),
        rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 *
          numerical32 (getB32 s5.mem.params.wv (i * 16 + m)) * numerical32 cPos32 := by
    calc _ = ∑ _ ∈ (Finset.range 16).filter (fun m => percSlotKind i m = 2),
            (-(1065 / 1000) * (762 / 1000) *
              ((67 / 10000) * (|percW0 seed a0 i| * g0Val i) + 8 / 1000000)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum hK2Sum
  have hK1Big : 2 / 10000 ≤ |percW0 seed a0 i| * g0Val i →
      (((Finset.range 16).filter (fun m => percSlotKind i m = 1)).card : ℚ) *
        ((935 / 1000) * (761 / 1000) * (25 / 1000) * (|percW0 seed a0 i| * g0Val i)) ≤
      ∑ m ∈ (Finset.range 16).filter (fun m => percSlotKind i m = 1),
        numerical32 g5 * numerical32 cPos32 *
          (rSign rPos * percW0 seed a0 i * numerical32 (getB32 s5.mem.params.wv (i * 16 + m))) := by
    intro hBig
    calc _ = ∑ _ ∈ (Finset.range 16).filter (fun m => percSlotKind i m = 1),
            ((935 / 1000) * (761 / 1000) * (25 / 1000) * (|percW0 seed a0 i| * g0Val i)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun m hm => by
          have hm16 : m < 16 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
          have hK1 : percSlotKind i m = 1 := (Finset.mem_filter.mp hm).2
          have hW1 := ((h5.wv_even i m hi hm16 hEv).2.2.1 hK1).2 hBig
          have hG5C : (935 / 1000) * g0Val i * (761 / 1000) ≤
              numerical32 g5 * numerical32 cPos32 :=
            mul_le_mul (by linarith only [hGs.2.1]) hC.1 (by norm_num) hG5NN
          have hM := mul_le_mul hG5C hW1 (by linarith only [hW0NN])
            (mul_nonneg hG5NN (by linarith only [hC.1]))
          linarith only [hM]
  have hK1Small : -(((Finset.range 16).filter (fun m => percSlotKind i m = 1)).card : ℚ) *
        ((1065 / 1000) * (762 / 1000) *
          ((16 / 10000) * (|percW0 seed a0 i| * g0Val i) + (2 / 100000) * g0Val i)) ≤
      ∑ m ∈ (Finset.range 16).filter (fun m => percSlotKind i m = 1),
        numerical32 g5 * numerical32 cPos32 *
          (rSign rPos * percW0 seed a0 i * numerical32 (getB32 s5.mem.params.wv (i * 16 + m))) := by
    calc _ = ∑ _ ∈ (Finset.range 16).filter (fun m => percSlotKind i m = 1),
            (-(1065 / 1000) * (762 / 1000) *
              ((16 / 10000) * (|percW0 seed a0 i| * g0Val i) + (2 / 100000) * g0Val i)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun m hm => by
          have hm16 : m < 16 := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
          have hK1 : percSlotKind i m = 1 := (Finset.mem_filter.mp hm).2
          have hW1 := ((h5.wv_even i m hi hm16 hEv).2.2.1 hK1).1
          have hGC : numerical32 g5 * numerical32 cPos32 ≤
              (1065 / 1000) * (762 / 1000) * g0Val i := by
            have h1 := mul_le_mul hGs.2.2.1 hC.2 (by linarith only [hC.1]) (by linarith only [hGNN])
            linarith only [h1]
          have hM1 := mul_le_mul_of_nonneg_left hW1 (mul_nonneg hG5NN (by linarith only [hC.1]))
          have hM2 := mul_le_mul_of_nonneg_right hGC
            (show 0 ≤ (16 / 10000) * |percW0 seed a0 i| + 2 / 100000 by linarith only [hW0NN])
          linarith only [hM1, hM2]
  have hZvC : |rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5| ≤
      |percW0 seed a0 i| * ((1065 / 1000) * g0Val i) := by
    rw [abs_mul, abs_mul, abs_mul, rSign_abs, cSign_abs, one_mul, one_mul, abs_of_nonneg hG5NN]
    exact mul_le_mul_of_nonneg_left hGs.2.2.1 hW0NN
  have hZvErr : -(1065 / 1000) * (1 / 100000) * (|percW0 seed a0 i| * g0Val i) ≤
      rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 *
        (numerical32 zv - (numerical32 (getB32 s5.mem.params.bv i) +
          ∑ m ∈ Finset.range 16, numerical32 (getB32 s5.mem.params.wv (i * 16 + m)) *
            numerical32 (getB32 obs5 (Acorn.Cslu.slotChannel 64 8 i m)))) := by
    have hA : |rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 *
        (numerical32 zv - (numerical32 (getB32 s5.mem.params.bv i) +
          ∑ m ∈ Finset.range 16, numerical32 (getB32 s5.mem.params.wv (i * 16 + m)) *
            numerical32 (getB32 obs5 (Acorn.Cslu.slotChannel 64 8 i m))))| ≤
        (1065 / 1000) * (1 / 100000) * (|percW0 seed a0 i| * g0Val i) := by
      rw [abs_mul]
      have hM := mul_le_mul hZvC hZvE (abs_nonneg _) (by nlinarith only [hWGNN])
      linarith only [hM]
    linarith only [(abs_le.mp hA).1]
  have hApplyV : ∀ B L : ℚ, 0 ≤ B → 0 ≤ L →
      B - L ≤ rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 zv →
      (94 / 100) * B - L - 1 / 10000000 ≤
        rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 v5 := by
    intro B L hB hL hIn
    have h1 := hV.2.2 (rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5) B L hB hL hIn
    change (94 / 100) * B - L -
        |rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5| / 4000000 ≤
        rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 v5 at h1
    have hCB : |rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5| ≤ 1 / 10 := by
      nlinarith only [hZvC, hW0B, hGU, hW0NN, hGNN]
    linarith only [h1, hCB]
  have hV5Core :
      (i = 0 ∨ i = 8 →
        (2 / 10000 ≤ |percW0 seed a0 i| * g0Val i →
          (239 / 10000) * (|percW0 seed a0 i| * g0Val i) - 7 / 1000000 ≤
            rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 v5) ∧
        (|percW0 seed a0 i| * g0Val i < 2 / 10000 →
          -(10 / 1000000) - g0Val i * (35 / 1000000) ≤
            rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 v5)) ∧
      (i = 4 ∨ i = 12 →
        -(215 / 10000) * (|percW0 seed a0 i| * g0Val i) - 25 / 1000000 ≤
          rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 v5) ∧
      (¬ (i = 0 ∨ i = 8) → ¬ (i = 4 ∨ i = 12) →
        (2 / 10000 ≤ |percW0 seed a0 i| * g0Val i →
          (20 / 10000) * (|percW0 seed a0 i| * g0Val i) - 17 / 1000000 ≤
            rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 v5) ∧
        (|percW0 seed a0 i| * g0Val i < 2 / 10000 →
          -(19 / 1000000) - g0Val i * (18 / 1000000) ≤
            rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 v5)) := by
    have hZvSplit : rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 zv =
        rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 *
          numerical32 (getB32 s5.mem.params.bv i) +
        rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 *
          (∑ m ∈ Finset.range 16, numerical32 (getB32 s5.mem.params.wv (i * 16 + m)) *
            numerical32 (getB32 obs5 (Acorn.Cslu.slotChannel 64 8 i m))) +
        rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 *
          (numerical32 zv - (numerical32 (getB32 s5.mem.params.bv i) +
            ∑ m ∈ Finset.range 16, numerical32 (getB32 s5.mem.params.wv (i * 16 + m)) *
              numerical32 (getB32 obs5 (Acorn.Cslu.slotChannel 64 8 i m)))) := by ring
    refine ⟨fun h08 => ⟨fun hBig => ?_, fun hSm => ?_⟩, fun h412 => ?_,
      fun hN08 hN412 => ⟨fun hBig => ?_, fun hSm => ?_⟩⟩
    · have hC1 := hCounts.1; have hC2 := hCounts.2
      rw [ite_eq_left h08] at hC1 hC2
      have h1 := hK1Big hBig; rw [hC1] at h1; rw [hC2] at hK2Tot
      have hIn : (2544 / 100000) * (|percW0 seed a0 i| * g0Val i) - 65 / 10000000 ≤
          rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 zv := by
        rw [hZvSplit, hSlotDecomp]; push_cast at h1 hK2Tot
        linarith only [hBvTerm, h1, hK2Tot, hZvErr, hWGNN]
      have hRes := hApplyV ((2544 / 100000) * (|percW0 seed a0 i| * g0Val i)) (65 / 10000000)
        (by linarith only [hWGNN]) (by norm_num) hIn
      linarith only [hRes, hWGNN]
    · have hC1 := hCounts.1; have hC2 := hCounts.2
      rw [ite_eq_left h08] at hC1 hC2; rw [hC1] at hK1Small; rw [hC2] at hK2Tot
      have hIn : (0 : ℚ) - (95 / 10000000 + g0Val i * (35 / 1000000)) ≤
          rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 zv := by
        rw [hZvSplit, hSlotDecomp]; push_cast at hK1Small hK2Tot
        linarith only [hBvTerm, hK1Small, hK2Tot, hZvErr, hSm, hGNN, hWGNN]
      have hRes := hApplyV 0 (95 / 10000000 + g0Val i * (35 / 1000000)) le_rfl
        (by linarith only [hGNN]) hIn
      linarith only [hRes]
    · have hC1 := hCounts.1; have hC2 := hCounts.2
      have hN08 : ¬ (i = 0 ∨ i = 8) := by rcases h412 with h | h <;> omega
      rw [ite_eq_right hN08, ite_eq_left h412] at hC1 hC2
      rw [hC1] at hK1Small; rw [hC2] at hK2Tot
      have hIn : (0 : ℚ) - ((215 / 10000) * (|percW0 seed a0 i| * g0Val i) + 24 / 1000000) ≤
          rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 zv := by
        rw [hZvSplit, hSlotDecomp]; push_cast at hK1Small hK2Tot
        linarith only [hBvTerm, hK1Small, hK2Tot, hZvErr, hWGNN]
      have hRes := hApplyV 0 ((215 / 10000) * (|percW0 seed a0 i| * g0Val i) + 24 / 1000000)
        le_rfl (by linarith only [hWGNN]) hIn
      linarith only [hRes]
    · have hC1 := hCounts.1; have hC2 := hCounts.2
      rw [ite_eq_right hN08, ite_eq_right hN412] at hC1 hC2
      have h1 := hK1Big hBig; rw [hC1] at h1; rw [hC2] at hK2Tot
      have hIn : (22 / 10000) * (|percW0 seed a0 i| * g0Val i) - 165 / 10000000 ≤
          rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 zv := by
        rw [hZvSplit, hSlotDecomp]; push_cast at h1 hK2Tot
        linarith only [hBvTerm, h1, hK2Tot, hZvErr, hWGNN]
      have hRes := hApplyV ((22 / 10000) * (|percW0 seed a0 i| * g0Val i)) (165 / 10000000)
        (by linarith only [hWGNN]) (by norm_num) hIn
      linarith only [hRes, hWGNN]
    · have hC1 := hCounts.1; have hC2 := hCounts.2
      rw [ite_eq_right hN08, ite_eq_right hN412] at hC1 hC2
      rw [hC1] at hK1Small; rw [hC2] at hK2Tot
      have hIn : (0 : ℚ) - (185 / 10000000 + g0Val i * (18 / 1000000)) ≤
          rSign rPos * cSign cPos * percW0 seed a0 i * numerical32 g5 * numerical32 zv := by
        rw [hZvSplit, hSlotDecomp]; push_cast at hK1Small hK2Tot
        linarith only [hBvTerm, hK1Small, hK2Tot, hZvErr, hSm, hGNN, hWGNN]
      have hRes := hApplyV 0 (185 / 10000000 + g0Val i * (18 / 1000000)) le_rfl
        (by linarith only [hGNN]) hIn
      linarith only [hRes]
  exact ⟨v5, hStepW, hV5Core⟩

end AcornVerif.V2.CsluPerceivingStep5
