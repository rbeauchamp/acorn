module

public import AcornVerif.V2.CsluPerceivingStep5FwdPart2a1
public import AcornVerif.V2.CsluPerceivingStep4Part1a
public import AcornVerif.V2.CsluPerceivingStepsPart4a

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

theorem perc_step5_rec_fwd_abs (seed : UInt64) (a0 : Fin 2) (rPos cPos : Bool)
    (s5 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h5 : PercInv5 seed a0 rPos s5)
    (obs5 : Array Binary32)
    (hObs5 : ∀ i, getB32 obs5 i =
      if 32 ≤ i ∧ i < 36 then (if cPos then cPos32 else cNeg32)
      else if 48 ≤ i ∧ i < 52 then cPos32 else .zero) :
    let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
    let h5Arr := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s5.mem obs5).val.2.2
    (∀ i, i < 16 → (getB32 h5Arr i).Finite ∧ |numerical32 (getB32 h5Arr i)| ≤ 1 / 2) ∧
    (∑ i ∈ Finset.range 16, |numerical32 (getB32 h5Arr i)| ≤ 1) ∧
    (∑ k ∈ Finset.range 8, |numerical32 (getB32 h5Arr (2 * k + 1))| ≤ 398 / 1000) := by
  dsimp only
  let cfg := Acorn.Cslu.Config.forWire perceivingProbeWireInterface
  obtain ⟨hFwd, hObsSlot⟩ := perc_step5_rec_fwd_setup seed a0 rPos cPos s5 h5 obs5 hObs5
  set h5Arr := (Acorn.Cslu.recForwardCosted Acorn.Cslu.defaultCsluOps cfg s5.mem obs5).val.2.2
  have hEach : ∀ i, i < 16 → (getB32 h5Arr i).Finite ∧
      |numerical32 (getB32 h5Arr i)| ≤
        g0Val i * (1 - g0Val i) ^ 3 * (56 / 1000) +
        g0Val i * (1 - g0Val i) * (2 - g0Val i) * (123 / 1000) +
        g0Val i * (35 / 100) + 4 / 100000 := by
    intro i hi
    obtain ⟨zv, hZvF, hZvE, hH5Eq⟩ := hFwd i hi
    have hG := g0Val_all_bounds i hi
    have hGU : g0Val i ≤ 1 / 2 := hG.2.2
    have hGNN : 0 ≤ g0Val i := by linarith only [hG.1]
    have h1mNN : 0 ≤ 1 - g0Val i := by linarith only [hGU]
    have hGs := unitAct32_gate_shift_bounds i hi (getB32 s5.mem.params.bg i)
      (h5.bg_props i hi).1 (6 / 100) (Or.inr rfl) (h5.bg_props i hi).2.1
    have hNe3 : (6 / 100 : ℚ) ≠ 3 / 100 := by norm_num
    simp only [hNe3, ↓reduceIte] at hGs
    set g5 := Acorn.Cslu.unitAct32 .gate (getB32 s5.mem.params.bg i)
    set v5 := Acorn.Cslu.unitAct32 .value zv
    have hSumB : |∑ k ∈ Finset.range 16,
        numerical32 (getB32 s5.mem.params.wv (i * 16 + k)) *
          numerical32 (getB32 obs5 (Acorn.Cslu.slotChannel 64 8 i k))| ≤ 20 / 100 := by
      calc |∑ k ∈ Finset.range 16, _|
          ≤ ∑ k ∈ Finset.range 16, |numerical32 (getB32 s5.mem.params.wv (i * 16 + k)) *
              numerical32 (getB32 obs5 (Acorn.Cslu.slotChannel 64 8 i k))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range 16,
              (if percSlotKind i k ≠ 0 then (13 / 100) * (762 / 1000) else 0) :=
            Finset.sum_le_sum fun k hk => by
              have hk16 : k < 16 := Finset.mem_range.mp hk
              by_cases h0 : percSlotKind i k = 0
              · rw [ite_eq_right (not_not.mpr h0), h5.wv_inactive i k hi hk16 h0,
                  b32_zero_num, zero_mul, abs_zero]
              · rw [ite_eq_left h0, abs_mul, hObsSlot i k]
                have hW : |numerical32 (getB32 s5.mem.params.wv (i * 16 + k))| ≤ 13 / 100 := by
                  by_cases hEv : i % 2 = 0
                  · exact (h5.wv_even i k hi hk16 hEv).2.1
                  · obtain ⟨⟨k1, hk1, hK1⟩, ⟨k2, hk2, hK2⟩⟩ :=
                      percSlotKind_odd_exists i hi (by omega)
                    have hO := h5.wv_odd i k1 k2 hi hk1 hk2 (by omega) hK1 hK2; dsimp only at hO
                    by_cases h1 : percSlotKind i k = 1
                    · rw [percSlotKind_odd_unique i k k1 hi hk16 hk1 (by omega) h0
                        (h1.trans hK1.symm)]
                      exact hO.2.1.trans (by norm_num)
                    · have h2 : percSlotKind i k = 2 := by
                        unfold percSlotKind at h0 h1 ⊢; dsimp only at h0 h1 ⊢
                        split_ifs at h0 h1 ⊢ <;> omega
                      rw [percSlotKind_odd_unique i k k2 hi hk16 hk2 (by omega) h0
                        (h2.trans hK2.symm)]
                      exact hO.2.2.2.1.trans (by norm_num)
                have hX : |if percSlotKind i k = 1 then cSign cPos * numerical32 cPos32
                    else if percSlotKind i k = 2 then numerical32 cPos32 else 0| ≤ 762 / 1000 := by
                  have hC := cPos32_bounds_p
                  split
                  · rw [abs_mul, cSign_abs, one_mul, abs_of_nonneg (by linarith only [hC.1])]
                    exact hC.2
                  · split
                    · rw [abs_of_nonneg (by linarith only [hC.1])]; exact hC.2
                    · rw [abs_zero]; norm_num
                exact mul_le_mul hW hX (abs_nonneg _) (by norm_num)
        _ = ((Finset.range 16).filter fun k => percSlotKind i k ≠ 0).card *
              ((13 / 100) * (762 / 1000)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 20 / 100 := by rw [percSlotKind_active_count i hi]; norm_num
    have hBvS : |numerical32 (getB32 s5.mem.params.bv i)| ≤ 12 / 100 := by
      by_cases hEv : i % 2 = 0
      · exact (h5.bv_even i hi hEv).2.1
      · exact (h5.bv_odd i hi (by omega)).2.1.trans (by norm_num)
    have hZvB : |numerical32 zv| ≤ 321 / 1000 := by
      have h1 := abs_le.mp hZvE; have h2 := abs_le.mp hBvS; have h3 := abs_le.mp hSumB
      rw [abs_le]; constructor <;> linarith
    have hV := unitAct32_value_sign_props zv hZvF
    have hH4 := h5.hCur_props i hi
    have hH4Le : |numerical32 (getB32 s5.mem.dyn.hCur i)| ≤ 1 / 2 := by
      have h1 : g0Val i * (1 - g0Val i) ^ 2 ≤ 1 / 4 := by
        have hA : g0Val i * (1 - g0Val i) ≤ 1 / 4 := by nlinarith only [sq_nonneg (g0Val i - 1 / 2)]
        nlinarith only [hA, hGNN, hGU]
      have h2 : g0Val i * (2 - g0Val i) ≤ 1 := by nlinarith only [hGNN, hGU]
      linarith only [hH4.2.1, h1, h2]
    have hStep := csluStep32_small_approx (getB32 s5.mem.dyn.hCur i) g5 v5
      hH4.1 hGs.1 hV.1 hH4Le (by nlinarith only [hGs.2.1, hG.1])
      (by nlinarith only [hGs.2.2.1, hGU]) (by linarith only [hV.2.1, hZvB])
    rw [hH5Eq]
    refine ⟨hStep.1, ?_⟩
    have h1mG5NN : 0 ≤ 1 - numerical32 g5 := by nlinarith only [hGs.2.2.1, hGU]
    have hG5NN : 0 ≤ numerical32 g5 := by nlinarith only [hGs.2.1, hG.1]
    have hTri : |numerical32 (Acorn.Cslu.csluStep32 (getB32 s5.mem.dyn.hCur i) g5 v5)| ≤
        (1 - numerical32 g5) * |numerical32 (getB32 s5.mem.dyn.hCur i)| +
        numerical32 g5 * |numerical32 v5| + 1 / 1000000 := by
      have hA := abs_add_le ((1 - numerical32 g5) * numerical32 (getB32 s5.mem.dyn.hCur i))
        (numerical32 g5 * numerical32 v5)
      rw [abs_mul, abs_mul, abs_of_nonneg h1mG5NN, abs_of_nonneg hG5NN] at hA
      have hB := abs_sub_abs_le_abs_sub
        (numerical32 (Acorn.Cslu.csluStep32 (getB32 s5.mem.dyn.hCur i) g5 v5))
        ((1 - numerical32 g5) * numerical32 (getB32 s5.mem.dyn.hCur i) +
          numerical32 g5 * numerical32 v5)
      linarith only [hA, hB, hStep.2]
    have hM1 : (1 - numerical32 g5) * |numerical32 (getB32 s5.mem.dyn.hCur i)| ≤
        (1065 / 1000) * (1 - g0Val i) *
          (g0Val i * (1 - g0Val i) ^ 2 * (52 / 1000) +
            g0Val i * (2 - g0Val i) * (115 / 1000) + 2 / 100000) :=
      mul_le_mul hGs.2.2.2 hH4.2.1 (abs_nonneg _) (by linarith only [h1mNN])
    have hM2 : numerical32 g5 * |numerical32 v5| ≤
        (1065 / 1000) * g0Val i * (321 / 1000 + 1 / 4000000) :=
      mul_le_mul hGs.2.2.1 (by linarith only [hV.2.1, hZvB]) (abs_nonneg _)
        (by linarith only [hGNN])
    have hP1 : 0 ≤ g0Val i * (1 - g0Val i) ^ 3 := mul_nonneg hGNN (pow_nonneg h1mNN 3)
    have hP2 : 0 ≤ g0Val i * (1 - g0Val i) * (2 - g0Val i) :=
      mul_nonneg (mul_nonneg hGNN h1mNN) (by linarith only [hGU])
    nlinarith only [hTri, hM1, hM2, hP1, hP2, hGNN, h1mNN]
  have hEachOdd : ∀ k, k < 8 →
      |numerical32 (getB32 h5Arr (2 * k + 1))| ≤
        g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 3 * (503 / 10000) +
        g0Val (2 * k) * (1 - g0Val (2 * k)) * (2 - g0Val (2 * k)) * (102 / 1000) +
        g0Val (2 * k) * (220 / 1000) + 21 / 1000000 := by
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
    have hZvSmall : |numerical32 zv| ≤ 2199 / 10000 := by
      have h1 := abs_le.mp hZvE; have h2 := abs_le.mp hBV.2.1
      have hW : |cSign cPos * numerical32 (getB32 s5.mem.params.wv (i * 16 + k1)) +
          numerical32 (getB32 s5.mem.params.wv (i * 16 + k2))| ≤ 156 / 1000 := by
        cases cPos
        · simp only [cSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
          exact hWO.2.2.2.2.2.1.trans (by norm_num)
        · simp only [cSign, ↓reduceIte, one_mul]; exact hWO.2.2.2.2.1
      have h3 : |numerical32 cPos32 *
          (cSign cPos * numerical32 (getB32 s5.mem.params.wv (i * 16 + k1)) +
            numerical32 (getB32 s5.mem.params.wv (i * 16 + k2)))| ≤ 11888 / 100000 := by
        rw [abs_mul, abs_of_nonneg (by linarith only [hC.1])]
        exact (mul_le_mul hC.2 hW (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have h3' := abs_le.mp h3; rw [abs_le]; constructor <;> linarith
    have hH4Le : |numerical32 (getB32 s5.mem.dyn.hCur i)| ≤ 1 / 2 := by
      have hA : g0Val i * (1 - g0Val i) ≤ 1 / 4 := by nlinarith only [sq_nonneg (g0Val i - 1 / 2)]
      have h1 : g0Val i * (1 - g0Val i) ^ 2 ≤ 1 / 4 := by nlinarith only [hA, hGNN, hGU]
      have h2 : g0Val i * (2 - g0Val i) ≤ 1 := by nlinarith only [hGNN, hGU]
      linarith only [hH4.2.1, h1, h2]
    have hStep := csluStep32_small_approx (getB32 s5.mem.dyn.hCur i) g5 v5
      hH4.1 hGF hV.1 hH4Le (by rw [hGVal]; linarith only [hG.1])
      (by rw [hGVal]; linarith only [hGU]) (by linarith only [hV.2.1, hZvSmall])
    rw [hH5Eq]; rw [hGVal] at hStep
    have hTri : |numerical32 (Acorn.Cslu.csluStep32 (getB32 s5.mem.dyn.hCur i) g5 v5)| ≤
        (1 - g0Val i) * |numerical32 (getB32 s5.mem.dyn.hCur i)| +
        g0Val i * |numerical32 v5| + 1 / 1000000 := by
      have hA := abs_add_le ((1 - g0Val i) * numerical32 (getB32 s5.mem.dyn.hCur i))
        (g0Val i * numerical32 v5)
      rw [abs_mul, abs_mul, abs_of_nonneg h1mNN, abs_of_nonneg hGNN] at hA
      have hB := abs_sub_abs_le_abs_sub
        (numerical32 (Acorn.Cslu.csluStep32 (getB32 s5.mem.dyn.hCur i) g5 v5))
        ((1 - g0Val i) * numerical32 (getB32 s5.mem.dyn.hCur i) + g0Val i * numerical32 v5)
      linarith only [hA, hB, hStep.2]
    have hM1 := mul_le_mul_of_nonneg_left hO4.1 h1mNN
    have hM2 : g0Val i * |numerical32 v5| ≤ g0Val i * (220 / 1000) :=
      mul_le_mul_of_nonneg_left (by linarith only [hV.2.1, hZvSmall]) hGNN
    have hEqG : g0Val i = g0Val (2 * k) := by
      rw [g0Val_eq_pair i, show i / 2 = k by omega]
    rw [hEqG] at hTri hM1 hM2 hGNN h1mNN
    nlinarith only [hTri, hM1, hM2, hGNN, h1mNN]
  have hSumOdd : ∑ k ∈ Finset.range 8, |numerical32 (getB32 h5Arr (2 * k + 1))| ≤ 398 / 1000 := by
    calc ∑ k ∈ Finset.range 8, |numerical32 (getB32 h5Arr (2 * k + 1))|
        ≤ ∑ k ∈ Finset.range 8, (g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 3 * (503 / 10000) +
            g0Val (2 * k) * (1 - g0Val (2 * k)) * (2 - g0Val (2 * k)) * (102 / 1000) +
            g0Val (2 * k) * (220 / 1000) + 21 / 1000000) :=
          Finset.sum_le_sum fun k hk => hEachOdd k (Finset.mem_range.mp hk)
      _ = (503 / 10000) * (∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 3) +
          (102 / 1000) * (∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 2) +
          (102 / 1000) * (∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k))) +
          (220 / 1000) * (∑ k ∈ Finset.range 8, g0Val (2 * k)) + 8 * (21 / 1000000) := by
          have h8 : 8 * (21 / 1000000 : ℚ) = ∑ _ ∈ Finset.range 8, (21 / 1000000 : ℚ) := by simp
          rw [h8, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 398 / 1000 := by
          linarith only [sum_g0Val_even_mul_one_sub_cb_le, sum_g0Val_even_mul_one_sub_sq_le,
            sum_g0Val_even_mul_one_sub_tight_le, sum_g0Val_even_tight_le]
  have hSum16 : ∑ i ∈ Finset.range 16, |numerical32 (getB32 h5Arr i)| ≤ 1 := by
    have hPair : ∑ k ∈ Finset.range 8, |numerical32 (getB32 h5Arr (2 * k))| ≤ 6 / 10 := by
      calc ∑ k ∈ Finset.range 8, |numerical32 (getB32 h5Arr (2 * k))|
          ≤ ∑ k ∈ Finset.range 8, (g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 3 * (56 / 1000) +
              g0Val (2 * k) * (1 - g0Val (2 * k)) * (2 - g0Val (2 * k)) * (123 / 1000) +
              g0Val (2 * k) * (35 / 100) + 4 / 100000) :=
            Finset.sum_le_sum fun k hk =>
              (hEach (2 * k) (by have := Finset.mem_range.mp hk; omega)).2
        _ = (56 / 1000) * (∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 3) +
            (123 / 1000) * (∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k)) ^ 2) +
            (123 / 1000) * (∑ k ∈ Finset.range 8, g0Val (2 * k) * (1 - g0Val (2 * k))) +
            (35 / 100) * (∑ k ∈ Finset.range 8, g0Val (2 * k)) + 8 * (4 / 100000) := by
            have h8 : 8 * (4 / 100000 : ℚ) = ∑ _ ∈ Finset.range 8, (4 / 100000 : ℚ) := by simp
            rw [h8, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ ≤ 6 / 10 := by
            linarith only [sum_g0Val_even_mul_one_sub_cb_le, sum_g0Val_even_mul_one_sub_sq_le,
              sum_g0Val_even_mul_one_sub_tight_le, sum_g0Val_even_tight_le]
    have hSplit : ∀ n, ∑ i ∈ Finset.range (2 * n), |numerical32 (getB32 h5Arr i)| =
        (∑ k ∈ Finset.range n, |numerical32 (getB32 h5Arr (2 * k))|) +
        (∑ k ∈ Finset.range n, |numerical32 (getB32 h5Arr (2 * k + 1))|) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]; ring
    rw [show (16 : Nat) = 2 * 8 by rfl, hSplit 8]
    linarith only [hPair, hSumOdd]
  refine ⟨fun i hi => ⟨(hEach i hi).1, ?_⟩, hSum16, hSumOdd⟩
  · have hG := g0Val_all_bounds i hi
    have hGNN : 0 ≤ g0Val i := by linarith only [hG.1]
    have hA : g0Val i * (1 - g0Val i) ≤ 1 / 4 := by nlinarith only [sq_nonneg (g0Val i - 1 / 2)]
    have h1 : g0Val i * (1 - g0Val i) ^ 3 ≤ 1 / 4 := by
      have hSq : (1 - g0Val i) ^ 2 ≤ 1 := by nlinarith only [hGNN, hG.2.2]
      nlinarith only [hA, hGNN, hG.2.2, hSq]
    have h2 : g0Val i * (1 - g0Val i) * (2 - g0Val i) ≤ 1 := by nlinarith only [hA, hGNN, hG.2.2]
    linarith only [(hEach i hi).2, h1, h2, hG.2.2]

end AcornVerif.V2.CsluPerceivingStep5
