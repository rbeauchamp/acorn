module

public import AcornVerif.V2.CsluPerceivingStep4Part1a1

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

theorem sparseUnit32_pool0_close (u : Nat) (p5 q5 p0 q0 : Binary32)
    (hp5F : p5.Finite) (hq5F : q5.Finite) (hp0F : p0.Finite) (hq0F : q0.Finite)
    (hP0B : |numerical32 p0| ≤ 4 / 10) (hQ0B : |numerical32 q0| ≤ 4 / 10)
    (hPDiffEv : u % 2 = 0 → |numerical32 p5 - numerical32 p0| ≤ 4 / 100000)
    (hQDiffEv : u % 2 = 0 → |numerical32 q5 - numerical32 q0| ≤ 4 / 100000)
    (hP5D : |numerical32 p5 - numerical32 p0| ≤ 193 / 10000)
    (hQ5D : |numerical32 q5 - numerical32 q0| ≤ 193 / 10000) :
    |numerical32 (sparseUnit32 (unitKindOf u) p5 q5) -
      numerical32 (sparseUnit32 (unitKindOf u) p0 q0)| ≤
      if u % 2 = 0 then 1 / 10000 else 15 / 1000 := by
  have hT5 := tanh_error_one_ulp p5 hp5F
  have hT0 := tanh_error_one_ulp p0 hp0F
  have hT5B := tanh_bounds p5 hp5F
  have hT0B := tanh_bounds p0 hp0F
  have hT5Err : |(numerical32 (Portable.tanh p5) : ℝ) - realTanh (numerical32 p5 : ℝ)| ≤
      1 / 4000000 :=
    (hT5.2.trans (ulp32_le_one_p (abs_le.mpr
      ⟨by exact_mod_cast hT5B.1, by exact_mod_cast hT5B.2⟩))).trans
      (by norm_num)
  have hT0Err : |(numerical32 (Portable.tanh p0) : ℝ) - realTanh (numerical32 p0 : ℝ)| ≤
      1 / 4000000 :=
    (hT0.2.trans (ulp32_le_one_p (abs_le.mpr
      ⟨by exact_mod_cast hT0B.1, by exact_mod_cast hT0B.2⟩))).trans
      (by norm_num)
  have hTanhDiff : |numerical32 (Portable.tanh p5) - numerical32 (Portable.tanh p0)| ≤
      |numerical32 p5 - numerical32 p0| + 1 / 1000000 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have hL := realTanh_lipschitz (numerical32 p0 : ℝ) (numerical32 p5 : ℝ)
    have h1 := abs_le.mp hT5Err; have h2 := abs_le.mp hT0Err; have h3 := abs_le.mp hL
    rw [abs_le]; constructor <;> linarith
  have hT0Abs : |numerical32 (Portable.tanh p0)| ≤ 41 / 100 := by
    apply (Rat.cast_le (K := ℝ)).mp; push_cast
    have h1 := abs_sub_abs_le_abs_sub (numerical32 (Portable.tanh p0) : ℝ)
      (realTanh (numerical32 p0 : ℝ))
    have h2 := realTanh_abs_le (numerical32 p0 : ℝ)
    have h3 : |(numerical32 p0 : ℝ)| ≤ 4 / 10 := by simpa using cast_abs_le_real hP0B
    linarith only [h1, h2, h3, hT0Err]
  have hT5Abs : |numerical32 (Portable.tanh p5)| ≤ 1 :=
    abs_le.mpr ⟨hT5B.1, hT5B.2⟩
  unfold sparseUnit32 unitKindOf; dsimp only
  simp only [admit32_of_finite _ hp5F, admit32_of_finite _ hq5F,
    admit32_of_finite _ hp0F, admit32_of_finite _ hq0F]
  by_cases hEv : u % 2 = 0
  · simp only [hEv, beq_self_eq_true, ↓reduceIte]
    have hPDiff := hPDiffEv hEv
    have hQDiff := hQDiffEv hEv
    have hTQ5 := tanh_error_one_ulp q5 hq5F
    have hTQ0 := tanh_error_one_ulp q0 hq0F
    have hTQ5B := tanh_bounds q5 hq5F
    have hTQ0B := tanh_bounds q0 hq0F
    have hTQ5Err : |(numerical32 (Portable.tanh q5) : ℝ) -
        realTanh (numerical32 q5 : ℝ)| ≤ 1 / 4000000 :=
      (hTQ5.2.trans (ulp32_le_one_p (abs_le.mpr
        ⟨by exact_mod_cast hTQ5B.1, by exact_mod_cast hTQ5B.2⟩))).trans (by norm_num)
    have hTQ0Err : |(numerical32 (Portable.tanh q0) : ℝ) -
        realTanh (numerical32 q0 : ℝ)| ≤ 1 / 4000000 :=
      (hTQ0.2.trans (ulp32_le_one_p (abs_le.mpr
        ⟨by exact_mod_cast hTQ0B.1, by exact_mod_cast hTQ0B.2⟩))).trans (by norm_num)
    have hTQDiff : |numerical32 (Portable.tanh q5) -
        numerical32 (Portable.tanh q0)| ≤
        |numerical32 q5 - numerical32 q0| + 1 / 1000000 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have hL := realTanh_lipschitz (numerical32 q0 : ℝ) (numerical32 q5 : ℝ)
      have h1 := abs_le.mp hTQ5Err; have h2 := abs_le.mp hTQ0Err; have h3 := abs_le.mp hL
      rw [abs_le]; constructor <;> linarith
    have hQ5B : |numerical32 q5| ≤ 41 / 100 := by
      have h1 := abs_le.mp hQDiff; have h2 := abs_le.mp hQ0B
      rw [abs_le]; constructor <;> linarith
    have hTQ5Abs : |numerical32 (Portable.tanh q5)| ≤ 42 / 100 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have h1 := abs_sub_abs_le_abs_sub (numerical32 (Portable.tanh q5) : ℝ)
        (realTanh (numerical32 q5 : ℝ))
      have h2 := realTanh_abs_le (numerical32 q5 : ℝ)
      have h3 : |(numerical32 q5 : ℝ)| ≤ 41 / 100 := by simpa using cast_abs_le_real hQ5B
      linarith only [h1, h2, h3, hTQ5Err]
    have hTQ0Abs : |numerical32 (Portable.tanh q0)| ≤ 41 / 100 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have h1 := abs_sub_abs_le_abs_sub (numerical32 (Portable.tanh q0) : ℝ)
        (realTanh (numerical32 q0 : ℝ))
      have h2 := realTanh_abs_le (numerical32 q0 : ℝ)
      have h3 : |(numerical32 q0 : ℝ)| ≤ 4 / 10 := by simpa using cast_abs_le_real hQ0B
      linarith only [h1, h2, h3, hTQ0Err]
    have hM5 := b32_mul_rel (Portable.tanh p5) (Portable.tanh q5) hT5.1 hTQ5.1 (by
      rw [abs_mul]; nlinarith [hT5Abs, hTQ5Abs, abs_nonneg (numerical32 (Portable.tanh p5))])
    have hM0 := b32_mul_rel (Portable.tanh p0) (Portable.tanh q0) hT0.1 hTQ0.1 (by
      rw [abs_mul]; nlinarith [hT0Abs, hTQ0Abs, abs_nonneg (numerical32 (Portable.tanh p0))])
    rw [admit32_of_finite _ hM5.1, admit32_of_finite _ hM0.1]
    have hProd : |numerical32 (Portable.tanh p5) * numerical32 (Portable.tanh q5) -
        numerical32 (Portable.tanh p0) * numerical32 (Portable.tanh q0)| ≤
        6 / 100000 := by
      have hId : numerical32 (Portable.tanh p5) * numerical32 (Portable.tanh q5) -
            numerical32 (Portable.tanh p0) * numerical32 (Portable.tanh q0) =
          (numerical32 (Portable.tanh p5) - numerical32 (Portable.tanh p0)) *
            numerical32 (Portable.tanh q5) +
          numerical32 (Portable.tanh p0) *
            (numerical32 (Portable.tanh q5) - numerical32 (Portable.tanh q0)) := by
        ring
      rw [hId]
      have h1 := abs_add_le
        ((numerical32 (Portable.tanh p5) - numerical32 (Portable.tanh p0)) *
          numerical32 (Portable.tanh q5))
        (numerical32 (Portable.tanh p0) *
          (numerical32 (Portable.tanh q5) - numerical32 (Portable.tanh q0)))
      rw [abs_mul, abs_mul] at h1
      have hTD1 : |numerical32 (Portable.tanh p5) - numerical32 (Portable.tanh p0)| ≤
          41 / 1000000 := by linarith only [hTanhDiff, hPDiff]
      have hTD2 : |numerical32 (Portable.tanh q5) - numerical32 (Portable.tanh q0)| ≤
          41 / 1000000 := by linarith only [hTQDiff, hQDiff]
      have hP1 := mul_le_mul hTD1 hTQ5Abs (abs_nonneg _) (by norm_num)
      have hP2 := mul_le_mul hT0Abs hTD2 (abs_nonneg _) (by norm_num)
      linarith only [h1, hP1, hP2]
    have h1 := abs_le.mp hM5.2; have h2 := abs_le.mp hM0.2; have h3 := abs_le.mp hProd
    rw [abs_le]; constructor <;> linarith
  · have hNeB : (u % 2 == 0) = false := beq_false_of_ne hEv
    simp only [hEv, hNeB, Bool.false_eq_true, ↓reduceIte]
    have hS5 := sigmoid_error_one_ulp q5 hq5F
    have hS0 := sigmoid_error_one_ulp q0 hq0F
    have hS5B := sigmoid_bounds q5 hq5F
    have hS0B := sigmoid_bounds q0 hq0F
    have hS5Err : |(numerical32 (Portable.sigmoid q5) : ℝ) -
        realSigmoid (numerical32 q5 : ℝ)| ≤ 1 / 4000000 :=
      (hS5.2.trans (ulp32_le_one_p (abs_le.mpr
        ⟨by linarith only [(Rat.cast_nonneg (K := ℝ)).mpr hS5B.1],
          by exact_mod_cast hS5B.2⟩))).trans (by norm_num)
    have hS0Err : |(numerical32 (Portable.sigmoid q0) : ℝ) -
        realSigmoid (numerical32 q0 : ℝ)| ≤ 1 / 4000000 :=
      (hS0.2.trans (ulp32_le_one_p (abs_le.mpr
        ⟨by linarith only [(Rat.cast_nonneg (K := ℝ)).mpr hS0B.1],
          by exact_mod_cast hS0B.2⟩))).trans (by norm_num)
    have hRS0Hi : realSigmoid (numerical32 q0 : ℝ) ≤ 605 / 1000 := by
      have hQ0R : |(numerical32 q0 : ℝ)| ≤ 4 / 10 := by simpa using cast_abs_le_real hQ0B
      have hU : realSigmoid (numerical32 q0 : ℝ) ≤ realSigmoid (4 / 10 : ℝ) :=
        realSigmoid_strictMono.monotone (abs_le.mp hQ0R).2
      have hE1 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
        linarith only [Real.add_one_le_exp (-(1 / 10 : ℝ))]
      have hE4 : (6561 / 10000 : ℝ) ≤ Real.exp (-(4 / 10 : ℝ)) := by
        have hPow : (Real.exp (-(1 / 10 : ℝ))) ^ 4 = Real.exp (-(4 / 10 : ℝ)) := by
          rw [← Real.exp_natCast_mul]; congr 1; norm_num
        rw [← hPow]
        have hP : ((9 / 10 : ℝ) ^ 4) ≤ (Real.exp (-(1 / 10 : ℝ))) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) hE1 4
        linarith only [hP, show (9 / 10 : ℝ) ^ 4 = 6561 / 10000 by norm_num]
      have hSig4 : realSigmoid (4 / 10 : ℝ) ≤ 605 / 1000 := by
        rw [realSigmoid_eq_div, div_le_iff₀ (by positivity)]; linarith only [hE4]
      linarith only [hU, hSig4]
    have hSigDiff : |numerical32 (Portable.sigmoid q5) -
        numerical32 (Portable.sigmoid q0)| ≤ 52 / 10000 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have hSigLip : ∀ u v : ℝ, u ≤ v → v - u ≤ 2 / 100 →
          realSigmoid v - realSigmoid u ≤ (26 / 100) * (v - u) := by
        intro u v huv hdv
        rw [realSigmoid_eq_div, realSigmoid_eq_div]
        have hDu : 0 < 1 + Real.exp (-u) := by positivity
        have hDv : 0 < 1 + Real.exp (-v) := by positivity
        have hEq : 1 / (1 + Real.exp (-v)) - 1 / (1 + Real.exp (-u)) =
            (Real.exp (-u) - Real.exp (-v)) / ((1 + Real.exp (-u)) * (1 + Real.exp (-v))) := by
          field_simp [hDu.ne', hDv.ne']; ring
        rw [hEq, div_le_iff₀ (mul_pos hDu hDv)]
        have hRel : Real.exp (-v) = Real.exp (-u) * Real.exp (-(v - u)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hExpD : 1 - (v - u) ≤ Real.exp (-(v - u)) := by
          linarith only [Real.add_one_le_exp (-(v - u))]
        have hNum : Real.exp (-u) - Real.exp (-v) ≤ Real.exp (-u) * (v - u) := by
          rw [hRel]; nlinarith only [hExpD, Real.exp_pos (-u)]
        have hVGe : (98 / 100) * (1 + Real.exp (-u)) ≤ 1 + Real.exp (-v) := by
          rw [hRel]; nlinarith only [hExpD, hdv, Real.exp_pos (-u)]
        have hSq : 4 * Real.exp (-u) ≤ (1 + Real.exp (-u)) ^ 2 := by
          nlinarith only [sq_nonneg (1 - Real.exp (-u))]
        have hDen : (98 / 100) * (4 * Real.exp (-u)) ≤
            (1 + Real.exp (-u)) * (1 + Real.exp (-v)) := by
          nlinarith only [hVGe, hSq, hDu]
        nlinarith only [hNum, hDen, huv, Real.exp_pos (-u)]
      have hQ5DR : |(numerical32 q5 : ℝ) - (numerical32 q0 : ℝ)| ≤ 193 / 10000 := by
        simpa using cast_abs_le_real hQ5D
      have hSh : |realSigmoid (numerical32 q5 : ℝ) -
          realSigmoid (numerical32 q0 : ℝ)| ≤ (26 / 100) * (193 / 10000) := by
        rcases le_total (numerical32 q0 : ℝ) (numerical32 q5 : ℝ) with hLe | hLe
        · rw [abs_of_nonneg (sub_nonneg.mpr (realSigmoid_strictMono.monotone hLe))]
          have hd : (numerical32 q5 : ℝ) - (numerical32 q0 : ℝ) ≤ 193 / 10000 :=
            (abs_le.mp hQ5DR).2
          exact (hSigLip _ _ hLe (by linarith)).trans (by linarith)
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (realSigmoid_strictMono.monotone hLe))]
          have hd : (numerical32 q0 : ℝ) - (numerical32 q5 : ℝ) ≤ 193 / 10000 := by
            linarith only [(abs_le.mp hQ5DR).1]
          exact (hSigLip _ _ hLe (by linarith)).trans (by linarith)
      have h1 := abs_le.mp hS5Err; have h2 := abs_le.mp hS0Err; have h3 := abs_le.mp hSh
      rw [abs_le]; constructor <;> linarith
    have hS5Abs : |numerical32 (Portable.sigmoid q5)| ≤ 615 / 1000 := by
      apply (Rat.cast_le (K := ℝ)).mp; push_cast
      have h1 := abs_le.mp hS0Err
      have h2 := (Rat.cast_le (K := ℝ)).mpr hSigDiff; push_cast at h2
      have h2' := abs_le.mp h2
      have hNN : (0 : ℝ) ≤ (numerical32 (Portable.sigmoid q5) : ℝ) := by exact_mod_cast hS5B.1
      rw [abs_of_nonneg hNN]; linarith only [h1.2, h2'.2, hRS0Hi]
    have hM5 := b32_mul_rel (Portable.tanh p5) (Portable.sigmoid q5) hT5.1 hS5.1 (by
      rw [abs_mul]; nlinarith [hT5Abs, hS5Abs, abs_nonneg (numerical32 (Portable.tanh p5))])
    have hM0 := b32_mul_rel (Portable.tanh p0) (Portable.sigmoid q0) hT0.1 hS0.1 (by
      rw [abs_mul]
      have hS0A : |numerical32 (Portable.sigmoid q0)| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [hS0B.1], hS0B.2⟩
      nlinarith [hT0Abs, hS0A, abs_nonneg (numerical32 (Portable.tanh p0))])
    rw [admit32_of_finite _ hM5.1, admit32_of_finite _ hM0.1]
    have hProd : |numerical32 (Portable.tanh p5) * numerical32 (Portable.sigmoid q5) -
        numerical32 (Portable.tanh p0) * numerical32 (Portable.sigmoid q0)| ≤
        145 / 10000 := by
      have hId : numerical32 (Portable.tanh p5) * numerical32 (Portable.sigmoid q5) -
            numerical32 (Portable.tanh p0) * numerical32 (Portable.sigmoid q0) =
          (numerical32 (Portable.tanh p5) - numerical32 (Portable.tanh p0)) *
            numerical32 (Portable.sigmoid q5) +
          numerical32 (Portable.tanh p0) *
            (numerical32 (Portable.sigmoid q5) -
              numerical32 (Portable.sigmoid q0)) := by
        ring
      rw [hId]
      have h1 := abs_add_le
        ((numerical32 (Portable.tanh p5) - numerical32 (Portable.tanh p0)) *
          numerical32 (Portable.sigmoid q5))
        (numerical32 (Portable.tanh p0) *
          (numerical32 (Portable.sigmoid q5) - numerical32 (Portable.sigmoid q0)))
      rw [abs_mul, abs_mul] at h1
      have hTD1 : |numerical32 (Portable.tanh p5) - numerical32 (Portable.tanh p0)| ≤
          194 / 10000 := by linarith only [hTanhDiff, hP5D]
      have hP1 := mul_le_mul hTD1 hS5Abs (abs_nonneg _) (by norm_num)
      have hP2 := mul_le_mul hT0Abs hSigDiff (abs_nonneg _) (by norm_num)
      linarith only [h1, hP1, hP2]
    have h1 := abs_le.mp hM5.2; have h2 := abs_le.mp hM0.2; have h3 := abs_le.mp hProd
    rw [abs_le]; constructor <;> linarith

end AcornVerif.V2.CsluPerceivingStep5
