module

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
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact)
open AcornVerif.PolyKernel AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceiving
open AcornVerif.V2.CsluPerceivingSteps
open AcornVerif.V2.CsluPerceivingStep4

theorem perc_step5_mem_gap (seed : UInt64) (a0 : Fin 2) (rPos cPos : Bool)
    (s5 : Acorn.Cslu.CsluState perceivingProbeWireInterface) (h5 : PercInv5 seed a0 rPos s5)
    (h5Arr : Array Binary32)
    (hSum16 : ∑ i ∈ Finset.range 16, |numerical32 (getB32 h5Arr i)| ≤ 1)
    (hEven : ∀ k, k < 8 →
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
            -(rSign rPos * w0 * numerical32 (getB32 h5Arr i))) :
    let a1 := otherFin2 a0
    (if cPos then -(142 / 100000) else -(561 / 100000)) ≤ rSign rPos * cSign cPos *
      ∑ i ∈ Finset.range 16,
        (numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)) -
          numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i))) *
          numerical32 (getB32 h5Arr i) := by
  dsimp only
  let a1 := otherFin2 a0
  have hI := cslu_init_perc_props seed
  have hDiffW : ∀ i, i < 16 →
      |numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)) -
        numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i)) - 2 * percW0 seed a0 i| ≤
        13 / 100000 := fun i hi => by
    have h0 := (h5.wMem_a0 i hi).2
    have h1 := (h5.wMem_a1 i hi).2
    have hOC := (percW0_other_close seed a0 i hi).2.2
    have hId : numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)) -
          numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i)) - 2 * percW0 seed a0 i =
        (numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)) - percW0 seed a0 i) -
        (numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i)) - percW0 seed a1 i) -
        (percW0 seed a0 i + percW0 seed a1 i) := by ring
    rw [hId]
    have hT1 := abs_sub_le ((numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)) -
      percW0 seed a0 i) - (numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i)) -
      percW0 seed a1 i)) 0 (percW0 seed a0 i + percW0 seed a1 i)
    have hT2 := abs_sub_le (numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)) -
      percW0 seed a0 i) 0 (numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i)) -
      percW0 seed a1 i)
    rw [sub_zero, zero_sub, abs_neg] at hT1 hT2
    linarith only [hT1, hT2, h0, h1, hOC]
  have hDelta : -(13 / 100000) ≤ rSign rPos * cSign cPos *
      ∑ i ∈ Finset.range 16,
        (numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)) -
          numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i)) - 2 * percW0 seed a0 i) *
          numerical32 (getB32 h5Arr i) := by
    have hA : |rSign rPos * cSign cPos * ∑ i ∈ Finset.range 16,
        (numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)) -
          numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i)) - 2 * percW0 seed a0 i) *
          numerical32 (getB32 h5Arr i)| ≤ 13 / 100000 := by
      rw [abs_mul, abs_mul, rSign_abs, cSign_abs, one_mul, one_mul]
      calc |∑ i ∈ Finset.range 16, _|
          ≤ ∑ i ∈ Finset.range 16,
              |(numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)) -
                numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i)) - 2 * percW0 seed a0 i) *
                numerical32 (getB32 h5Arr i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range 16, (13 / 100000) * |numerical32 (getB32 h5Arr i)| :=
            Finset.sum_le_sum fun i hi => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hDiffW i (Finset.mem_range.mp hi))
                (abs_nonneg _)
        _ = (13 / 100000) * ∑ i ∈ Finset.range 16, |numerical32 (getB32 h5Arr i)| := by
            rw [← Finset.mul_sum]
        _ ≤ 13 / 100000 := by linarith only [hSum16]
    linarith only [(abs_le.mp hA).1]
  have hMainEq : (∑ i ∈ Finset.range 16,
      (numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)) -
        numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i))) *
        numerical32 (getB32 h5Arr i)) =
      (∑ i ∈ Finset.range 16,
        (numerical32 (getB32 s5.memHead.wMem (a0.val * 16 + i)) -
          numerical32 (getB32 s5.memHead.wMem (a1.val * 16 + i)) - 2 * percW0 seed a0 i) *
          numerical32 (getB32 h5Arr i)) +
      2 * ∑ k ∈ Finset.range 8, percW0 seed a0 (2 * k) * numerical32 (getB32 h5Arr (2 * k)) := by
    have hEven16 : ∑ i ∈ Finset.range 16, percW0 seed a0 i * numerical32 (getB32 h5Arr i) =
        ∑ k ∈ Finset.range 8, percW0 seed a0 (2 * k) * numerical32 (getB32 h5Arr (2 * k)) := by
      have hRec : ∀ n, n ≤ 8 →
          ∑ i ∈ Finset.range (2 * n), percW0 seed a0 i * numerical32 (getB32 h5Arr i) =
          ∑ k ∈ Finset.range n, percW0 seed a0 (2 * k) * numerical32 (getB32 h5Arr (2 * k)) := by
        intro n; induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hn
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ]
          have hZ : percW0 seed a0 (2 * n + 1) = 0 := by
            unfold percW0; rw [hI.wMemOdd a0 (2 * n + 1) (by omega) (by omega), b32_zero_num]
          rw [hZ, zero_mul, add_zero]
      exact hRec 8 le_rfl
    rw [← hEven16, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hMain : (if cPos then -(129 / 100000) else -(548 / 100000)) ≤
      2 * ∑ k ∈ Finset.range 8,
        rSign rPos * cSign cPos * percW0 seed a0 (2 * k) * numerical32 (getB32 h5Arr (2 * k)) := by
    cases cPos
    · simp only [Bool.false_eq_true, ↓reduceIte, cSign]
      have hKBound : ∀ k, k < 8 →
          -(match k with
            | 0 => (45 / 1000000 : ℚ) | 1 => 708 / 1000000 | 2 => 925 / 1000000
            | 3 => 434 / 1000000 | 4 => 185 / 1000000 | 5 => 187 / 1000000
            | 6 => 162 / 1000000 | _ => 92 / 1000000) ≤
          rSign rPos * (-1) * percW0 seed a0 (2 * k) * numerical32 (getB32 h5Arr (2 * k)) := by
        intro k hk
        have hP := hEven k hk; simp only [Bool.false_eq_true, ↓reduceIte] at hP
        have hW := percW0_abs_le seed a0 (2 * k) (by omega)
        have hEq : rSign rPos * (-1) * percW0 seed a0 (2 * k) *
            numerical32 (getB32 h5Arr (2 * k)) =
            -(rSign rPos * percW0 seed a0 (2 * k) * numerical32 (getB32 h5Arr (2 * k))) := by ring
        rw [hEq]
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hGK : g0Val 0 = 1 / 2 := g0Val_pair_tight 0 (by decide)
          change -(45 / 1000000 : ℚ) ≤ _; norm_num at hP ⊢; rw [hGK] at hP; linarith only [hP]
        · have hGK : 275 / 1000 ≤ g0Val 2 ∧ g0Val 2 ≤ 277 / 1000 :=
            g0Val_pair_tight 1 (by decide)
          change -(708 / 1000000 : ℚ) ≤ _; norm_num at hP hW ⊢
          have hC : (1065 / 1000) * (1 - g0Val 2) *
              ((1 - g0Val 2) ^ 2 * (52 / 1000) + (1 - g0Val 2) * (20 / 10000) + 85 / 10000) -
              20 / 10000 ≤ 270 / 10000 := by
            nlinarith only [hGK.1, hGK.2, sq_nonneg (1 - g0Val 2)]
          have hWG : |percW0 seed a0 2| * g0Val 2 ≤ (177 / 2000) * (277 / 1000) :=
            mul_le_mul hW hGK.2 (by linarith only [hGK.1]) (by norm_num)
          have hWG0 : 0 ≤ |percW0 seed a0 2| * g0Val 2 :=
            mul_nonneg (abs_nonneg _) (by linarith only [hGK.1])
          nlinarith only [hP, hC, hWG, hWG0, hGK.1, hGK.2]
        · have hGK : 152 / 1000 ≤ g0Val 4 ∧ g0Val 4 ≤ 153 / 1000 :=
            g0Val_pair_tight 2 (by decide)
          change -(925 / 1000000 : ℚ) ≤ _; norm_num at hP hW ⊢
          have hC : (1065 / 1000) * (1 - g0Val 4) *
              ((1 - g0Val 4) ^ 2 * (52 / 1000) + (1 - g0Val 4) * (20 / 10000) + 85 / 10000) +
              215 / 10000 ≤ 650 / 10000 := by
            nlinarith only [hGK.1, hGK.2, sq_nonneg (1 - g0Val 4)]
          have hWG : |percW0 seed a0 4| * g0Val 4 ≤ (177 / 2000) * (153 / 1000) :=
            mul_le_mul hW hGK.2 (by linarith only [hGK.1]) (by norm_num)
          have hWG0 : 0 ≤ |percW0 seed a0 4| * g0Val 4 :=
            mul_nonneg (abs_nonneg _) (by linarith only [hGK.1])
          nlinarith only [hP, hC, hWG, hWG0, hGK.1, hGK.2]
        · have hGK : 84 / 1000 ≤ g0Val 6 ∧ g0Val 6 ≤ 85 / 1000 := by
            have h := g0Val_pair_tight 3 (by decide)
            exact ⟨h.1, h.2.trans (by norm_num)⟩
          change -(434 / 1000000 : ℚ) ≤ _; norm_num at hP hW ⊢
          have hC : (1065 / 1000) * (1 - g0Val 6) *
              ((1 - g0Val 6) ^ 2 * (52 / 1000) + (1 - g0Val 6) * (20 / 10000) + 85 / 10000) -
              20 / 10000 ≤ 515 / 10000 := by
            nlinarith only [hGK.1, hGK.2, sq_nonneg (1 - g0Val 6)]
          have hWG : |percW0 seed a0 6| * g0Val 6 ≤ (177 / 2000) * (85 / 1000) :=
            mul_le_mul hW hGK.2 (by linarith only [hGK.1]) (by norm_num)
          have hWG0 : 0 ≤ |percW0 seed a0 6| * g0Val 6 :=
            mul_nonneg (abs_nonneg _) (by linarith only [hGK.1])
          nlinarith only [hP, hC, hWG, hWG0, hGK.1, hGK.2]
        · have hGK : 46 / 1000 ≤ g0Val 8 ∧ g0Val 8 ≤ 47 / 1000 :=
            g0Val_pair_tight 4 (by decide)
          change -(185 / 1000000 : ℚ) ≤ _; norm_num at hP hW ⊢
          have hC : (1065 / 1000) * (1 - g0Val 8) *
              ((1 - g0Val 8) ^ 2 * (52 / 1000) + (1 - g0Val 8) * (20 / 10000) + 85 / 10000) -
              239 / 10000 ≤ 355 / 10000 := by
            nlinarith only [hGK.1, hGK.2, sq_nonneg (1 - g0Val 8)]
          have hWG : |percW0 seed a0 8| * g0Val 8 ≤ (177 / 2000) * (47 / 1000) :=
            mul_le_mul hW hGK.2 (by linarith only [hGK.1]) (by norm_num)
          have hWG0 : 0 ≤ |percW0 seed a0 8| * g0Val 8 :=
            mul_nonneg (abs_nonneg _) (by linarith only [hGK.1])
          nlinarith only [hP, hC, hWG, hWG0, hGK.1, hGK.2]
        · have hGK : 25 / 1000 ≤ g0Val 10 ∧ g0Val 10 ≤ 26 / 1000 :=
            g0Val_pair_tight 5 (by decide)
          change -(187 / 1000000 : ℚ) ≤ _; norm_num at hP hW ⊢
          have hC : (1065 / 1000) * (1 - g0Val 10) *
              ((1 - g0Val 10) ^ 2 * (52 / 1000) + (1 - g0Val 10) * (20 / 10000) + 85 / 10000) -
              20 / 10000 ≤ 610 / 10000 := by
            nlinarith only [hGK.1, hGK.2, sq_nonneg (1 - g0Val 10)]
          have hWG : |percW0 seed a0 10| * g0Val 10 ≤ (177 / 2000) * (26 / 1000) :=
            mul_le_mul hW hGK.2 (by linarith only [hGK.1]) (by norm_num)
          have hWG0 : 0 ≤ |percW0 seed a0 10| * g0Val 10 :=
            mul_nonneg (abs_nonneg _) (by linarith only [hGK.1])
          nlinarith only [hP, hC, hWG, hWG0, hGK.1, hGK.2]
        · have hGK : 14 / 1000 ≤ g0Val 12 ∧ g0Val 12 ≤ 15 / 1000 :=
            g0Val_pair_tight 6 (by decide)
          change -(162 / 1000000 : ℚ) ≤ _; norm_num at hP hW ⊢
          have hC : (1065 / 1000) * (1 - g0Val 12) *
              ((1 - g0Val 12) ^ 2 * (52 / 1000) + (1 - g0Val 12) * (20 / 10000) + 85 / 10000) +
              215 / 10000 ≤ 865 / 10000 := by
            nlinarith only [hGK.1, hGK.2, sq_nonneg (1 - g0Val 12)]
          have hWG : |percW0 seed a0 12| * g0Val 12 ≤ (177 / 2000) * (15 / 1000) :=
            mul_le_mul hW hGK.2 (by linarith only [hGK.1]) (by norm_num)
          have hWG0 : 0 ≤ |percW0 seed a0 12| * g0Val 12 :=
            mul_nonneg (abs_nonneg _) (by linarith only [hGK.1])
          nlinarith only [hP, hC, hWG, hWG0, hGK.1, hGK.2]
        · have hGK : 7 / 1000 ≤ g0Val 14 ∧ g0Val 14 ≤ 8 / 1000 :=
            g0Val_pair_tight 7 (by decide)
          change -(92 / 1000000 : ℚ) ≤ _; norm_num at hP hW ⊢
          have hC : (1065 / 1000) * (1 - g0Val 14) *
              ((1 - g0Val 14) ^ 2 * (52 / 1000) + (1 - g0Val 14) * (20 / 10000) + 85 / 10000) -
              20 / 10000 ≤ 640 / 10000 := by
            nlinarith only [hGK.1, hGK.2, sq_nonneg (1 - g0Val 14)]
          have hWG : |percW0 seed a0 14| * g0Val 14 ≤ (177 / 2000) * (8 / 1000) :=
            mul_le_mul hW hGK.2 (by linarith only [hGK.1]) (by norm_num)
          have hWG0 : 0 ≤ |percW0 seed a0 14| * g0Val 14 :=
            mul_nonneg (abs_nonneg _) (by linarith only [hGK.1])
          nlinarith only [hP, hC, hWG, hWG0, hGK.1, hGK.2]
      have hS := Finset.sum_le_sum fun k hk => hKBound k (Finset.mem_range.mp hk)
      have hNum : ∑ k ∈ Finset.range 8, -(match k with
          | 0 => (45 / 1000000 : ℚ) | 1 => 708 / 1000000 | 2 => 925 / 1000000
          | 3 => 434 / 1000000 | 4 => 185 / 1000000 | 5 => 187 / 1000000
          | 6 => 162 / 1000000 | _ => 92 / 1000000) =
          -(2738 / 1000000) := by simp [Finset.sum_range_succ]; norm_num
      rw [hNum] at hS; linarith only [hS]
    · simp only [↓reduceIte, cSign, mul_one]
      have hKBound : ∀ k, k < 8 →
          -(match k with
            | 0 => (376 / 10000000 : ℚ) | 1 => 377 / 10000000 | 2 => 3527 / 10000000
            | 3 => 372 / 10000000 | 4 => 290 / 10000000 | 5 => 371 / 10000000
            | 6 => 737 / 10000000 | _ => 371 / 10000000) ≤
          rSign rPos * percW0 seed a0 (2 * k) * numerical32 (getB32 h5Arr (2 * k)) := by
        intro k hk
        have hP := hEven k hk; simp only [↓reduceIte] at hP
        have hW := percW0_abs_le seed a0 (2 * k) (by omega)
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hGK : g0Val 0 = 1 / 2 := g0Val_pair_tight 0 (by decide)
          change -(376 / 10000000 : ℚ) ≤ _; norm_num at hP ⊢; rw [hGK] at hP; linarith only [hP]
        · have hGK : 275 / 1000 ≤ g0Val 2 ∧ g0Val 2 ≤ 277 / 1000 :=
            g0Val_pair_tight 1 (by decide)
          change -(377 / 10000000 : ℚ) ≤ _; norm_num at hP ⊢; linarith only [hP, hGK.1, hGK.2]
        · have hGK : 152 / 1000 ≤ g0Val 4 ∧ g0Val 4 ≤ 153 / 1000 :=
            g0Val_pair_tight 2 (by decide)
          change -(3527 / 10000000 : ℚ) ≤ _; norm_num at hP hW ⊢
          have hWG : |percW0 seed a0 4| * g0Val 4 ≤ (177 / 2000) * (153 / 1000) :=
            mul_le_mul hW hGK.2 (by linarith only [hGK.1]) (by norm_num)
          have hWG0 : 0 ≤ |percW0 seed a0 4| * g0Val 4 :=
            mul_nonneg (abs_nonneg _) (by linarith only [hGK.1])
          nlinarith only [hP, hWG, hWG0, hGK.1, hGK.2]
        · have hGK : 84 / 1000 ≤ g0Val 6 ∧ g0Val 6 ≤ 85 / 1000 := by
            have h := g0Val_pair_tight 3 (by decide)
            exact ⟨h.1, h.2.trans (by norm_num)⟩
          change -(372 / 10000000 : ℚ) ≤ _; norm_num at hP ⊢; linarith only [hP, hGK.1, hGK.2]
        · have hGK : 46 / 1000 ≤ g0Val 8 ∧ g0Val 8 ≤ 47 / 1000 :=
            g0Val_pair_tight 4 (by decide)
          change -(290 / 10000000 : ℚ) ≤ _; norm_num at hP ⊢; linarith only [hP, hGK.1, hGK.2]
        · have hGK : 25 / 1000 ≤ g0Val 10 ∧ g0Val 10 ≤ 26 / 1000 :=
            g0Val_pair_tight 5 (by decide)
          change -(371 / 10000000 : ℚ) ≤ _; norm_num at hP ⊢; linarith only [hP, hGK.1, hGK.2]
        · have hGK : 14 / 1000 ≤ g0Val 12 ∧ g0Val 12 ≤ 15 / 1000 :=
            g0Val_pair_tight 6 (by decide)
          change -(737 / 10000000 : ℚ) ≤ _; norm_num at hP hW ⊢
          have hWG : |percW0 seed a0 12| * g0Val 12 ≤ (177 / 2000) * (15 / 1000) :=
            mul_le_mul hW hGK.2 (by linarith only [hGK.1]) (by norm_num)
          have hWG0 : 0 ≤ |percW0 seed a0 12| * g0Val 12 :=
            mul_nonneg (abs_nonneg _) (by linarith only [hGK.1])
          nlinarith only [hP, hWG, hWG0, hGK.1, hGK.2]
        · have hGK : 7 / 1000 ≤ g0Val 14 ∧ g0Val 14 ≤ 8 / 1000 :=
            g0Val_pair_tight 7 (by decide)
          change -(371 / 10000000 : ℚ) ≤ _; norm_num at hP ⊢; linarith only [hP, hGK.1, hGK.2]
      have hS := Finset.sum_le_sum fun k hk => hKBound k (Finset.mem_range.mp hk)
      have hNum : ∑ k ∈ Finset.range 8, -(match k with
          | 0 => (376 / 10000000 : ℚ) | 1 => 377 / 10000000 | 2 => 3527 / 10000000
          | 3 => 372 / 10000000 | 4 => 290 / 10000000 | 5 => 371 / 10000000
          | 6 => 737 / 10000000 | _ => 371 / 10000000) =
          -(6421 / 10000000) := by simp [Finset.sum_range_succ]; norm_num
      rw [hNum] at hS
      linarith only [hS]
  rw [hMainEq, mul_add]
  have hRew : rSign rPos * cSign cPos *
      (2 * ∑ k ∈ Finset.range 8, percW0 seed a0 (2 * k) * numerical32 (getB32 h5Arr (2 * k))) =
      2 * ∑ k ∈ Finset.range 8,
        rSign rPos * cSign cPos * percW0 seed a0 (2 * k) * numerical32 (getB32 h5Arr (2 * k)) := by
    rw [← mul_assoc, mul_comm (rSign rPos * cSign cPos) 2, mul_assoc, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hRew]
  cases cPos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hMain ⊢ <;>
    linarith only [hDelta, hMain]

end AcornVerif.V2.CsluPerceivingStep5
