module

public import AcornVerif.V2.AgentV2PerceivingFrame2Dyn

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Rtu

open Acorn Acorn.Poly Acorn.Wire
open Acorn.CompactTrunk Acorn.DiagonalRtu Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentDivision AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError AcornVerif.PortableExpError
open AcornVerif.V2.DiagonalRtu
open AcornVerif.V2.AgentV2SensitivityFloat
open AcornVerif.V2.AgentV2PerceivingFrame2Dyn
open Float.Model (Format)

private theorem q_cast_le {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) :=
  (Rat.cast_le (K := ℝ)).mpr h

private theorem rtu_mulB (a : Binary64) (x : Binary32) (ha : a.Finite) (hx : x.Finite)
    (haB : |numerical64 a| ≤ 1) (hxB : |numerical32 x| ≤ 2) :
    (a.mul (Conversion.widen x)).Finite ∧
    |numerical64 (a.mul (Conversion.widen x)) - numerical64 a * numerical32 x| ≤
      1 / 137438953472 ∧
    |numerical64 (a.mul (Conversion.widen x))| ≤ 3 := by
  have hP : |numerical64 a * numerical32 x| ≤ 2 := by
    rw [abs_mul]
    have := mul_le_mul haB hxB (abs_nonneg _) zero_le_one
    linarith only [this]
  have hM := binary64_mul_finite_error a (Conversion.widen x) ha (Conversion.widen_finite _ hx)
    (by rw [numerical_widen_exact _ hx]; linarith only [hP])
  have hE := hM.2; rw [numerical_widen_exact _ hx] at hE
  exact ⟨hM.1, hE, le_trans (q_abs_le_of_sub hE hP) (by norm_num)⟩

private theorem rtu_linStep_err (dyn : UnitDynamics) (u1 u2 : Binary64)
    (hgF : dyn.g.Finite) (hgB : |numerical64 dyn.g| ≤ 1)
    (hpF : dyn.phi.Finite) (hpB : |numerical64 dyn.phi| ≤ 1)
    (hgu1F : (dyn.gamma.mul u1).Finite) (hw1Le : |numerical64 (dyn.gamma.mul u1)| ≤ 1)
    (hgu2F : (dyn.gamma.mul u2).Finite) (hw2Le : |numerical64 (dyn.gamma.mul u2)| ≤ 1)
    (h1 h2 : Acorn.DiagonalRtu.Finite32)
    (hh1 : |numerical32 h1.value| ≤ 2) (hh2 : |numerical32 h2.value| ≤ 2) :
    let p1 := linearPre1 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u1
    let p2 := linearPre2 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u2
    let n1 := Acorn.DiagonalRtu.Finite32.orFallback h1 (Conversion.narrow p1)
    let n2 := Acorn.DiagonalRtu.Finite32.orFallback h2 (Conversion.narrow p2)
    |numerical32 n1.value - (numerical64 dyn.g * numerical32 h1.value -
        numerical64 dyn.phi * numerical32 h2.value + numerical64 (dyn.gamma.mul u1))| ≤
      1 / 1000000 ∧
    |numerical32 n2.value - (numerical64 dyn.g * numerical32 h2.value +
        numerical64 dyn.phi * numerical32 h1.value + numerical64 (dyn.gamma.mul u2))| ≤
      1 / 1000000 := by
  have m11 := rtu_mulB dyn.g h1.value hgF h1.finite hgB hh1
  have m12 := rtu_mulB dyn.phi h2.value hpF h2.finite hpB hh2
  have s1Pre : |numerical64 (dyn.g.mul (Conversion.widen h1.value)) -
      numerical64 (dyn.phi.mul (Conversion.widen h2.value))| ≤ 6 := by
    have hA := abs_le.mp m11.2.2; have hB := abs_le.mp m12.2.2
    exact abs_le.mpr ⟨by linarith only [hA.1, hB.2], by linarith only [hA.2, hB.1]⟩
  have s1 := binary64_sub_finite_error _ _ m11.1 m12.1 (by linarith only [s1Pre])
  have s1B : |numerical64 ((dyn.g.mul (Conversion.widen h1.value)).sub
      (dyn.phi.mul (Conversion.widen h2.value)))| ≤ 7 := by
    have h2 := q_abs_le_of_sub s1.2 s1Pre; linarith only [h2]
  have a1Pre : |numerical64 ((dyn.g.mul (Conversion.widen h1.value)).sub
      (dyn.phi.mul (Conversion.widen h2.value))) + numerical64 (dyn.gamma.mul u1)| ≤ 8 := by
    have hA := abs_le.mp s1B; have hB := abs_le.mp hw1Le
    exact abs_le.mpr ⟨by linarith only [hA.1, hB.1], by linarith only [hA.2, hB.2]⟩
  have a1 := binary64_add_finite_error _ _ s1.1 hgu1F (by linarith only [a1Pre])
  have a1B : |numerical64 (((dyn.g.mul (Conversion.widen h1.value)).sub
      (dyn.phi.mul (Conversion.widen h2.value))).add (dyn.gamma.mul u1))| ≤ 9 := by
    have h2 := q_abs_le_of_sub a1.2 a1Pre; linarith only [h2]
  have n1 := narrow_error_of_abs_le _ a1.1 (by linarith only [a1B])
  have hFb1 : (Acorn.DiagonalRtu.Finite32.orFallback h1 (Conversion.narrow
      (linearPre1 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u1))).value =
      Conversion.narrow
        (linearPre1 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u1) := by
    unfold Acorn.DiagonalRtu.Finite32.orFallback linearPre1
    simp only [n1.1, ↓reduceDIte]
  have m21 := rtu_mulB dyn.g h2.value hgF h2.finite hgB hh2
  have m22 := rtu_mulB dyn.phi h1.value hpF h1.finite hpB hh1
  have s2Pre : |numerical64 (dyn.g.mul (Conversion.widen h2.value)) +
      numerical64 (dyn.phi.mul (Conversion.widen h1.value))| ≤ 6 := by
    have hA := abs_le.mp m21.2.2; have hB := abs_le.mp m22.2.2
    exact abs_le.mpr ⟨by linarith only [hA.1, hB.1], by linarith only [hA.2, hB.2]⟩
  have s2 := binary64_add_finite_error _ _ m21.1 m22.1 (by linarith only [s2Pre])
  have s2B : |numerical64 ((dyn.g.mul (Conversion.widen h2.value)).add
      (dyn.phi.mul (Conversion.widen h1.value)))| ≤ 7 := by
    have h2 := q_abs_le_of_sub s2.2 s2Pre; linarith only [h2]
  have a2Pre : |numerical64 ((dyn.g.mul (Conversion.widen h2.value)).add
      (dyn.phi.mul (Conversion.widen h1.value))) + numerical64 (dyn.gamma.mul u2)| ≤ 8 := by
    have hA := abs_le.mp s2B; have hB := abs_le.mp hw2Le
    exact abs_le.mpr ⟨by linarith only [hA.1, hB.1], by linarith only [hA.2, hB.2]⟩
  have a2 := binary64_add_finite_error _ _ s2.1 hgu2F (by linarith only [a2Pre])
  have a2B : |numerical64 (((dyn.g.mul (Conversion.widen h2.value)).add
      (dyn.phi.mul (Conversion.widen h1.value))).add (dyn.gamma.mul u2))| ≤ 9 := by
    have h2 := q_abs_le_of_sub a2.2 a2Pre; linarith only [h2]
  have n2 := narrow_error_of_abs_le _ a2.1 (by linarith only [a2B])
  have hFb2 : (Acorn.DiagonalRtu.Finite32.orFallback h2 (Conversion.narrow
      (linearPre2 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u2))).value =
      Conversion.narrow
        (linearPre2 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u2) := by
    unfold Acorn.DiagonalRtu.Finite32.orFallback linearPre2
    simp only [n2.1, ↓reduceDIte]
  dsimp only; rw [hFb1, hFb2]; unfold linearPre1 linearPre2
  constructor
  · have hE1 := abs_le.mp n1.2; have hE2 := abs_le.mp a1.2; have hE3 := abs_le.mp s1.2
    have hE4 := abs_le.mp m11.2.1; have hE5 := abs_le.mp m12.2.1
    exact abs_le.mpr ⟨by linarith only [hE1.1, hE2.1, hE3.1, hE4.1, hE5.2],
      by linarith only [hE1.2, hE2.2, hE3.2, hE4.2, hE5.1]⟩
  · have hE1 := abs_le.mp n2.2; have hE2 := abs_le.mp a2.2; have hE3 := abs_le.mp s2.2
    have hE4 := abs_le.mp m21.2.1; have hE5 := abs_le.mp m22.2.1
    exact abs_le.mpr ⟨by linarith only [hE1.1, hE2.1, hE3.1, hE4.1, hE5.1],
      by linarith only [hE1.2, hE2.2, hE3.2, hE4.2, hE5.2]⟩

private theorem rtu_tanhNarrow_err (h : Acorn.DiagonalRtu.Finite32) :
    let o := Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen h.value))
    o.Finite ∧
      |(numerical32 o : ℝ) - realTanh (numerical32 h.value : ℝ)| ≤ 1 / 1000000 := by
  have hW := Conversion.widen_finite h.value h.finite
  have hWN := numerical_widen_exact h.value h.finite
  obtain ⟨hyF, hyLo, hyHi, hyErr⟩ :=
    tanhWide64_finite_bounds_and_error (Conversion.widen h.value) hW
  have hN := narrow_error_of_abs_le _ hyF (le_trans (abs_le.mpr ⟨hyLo, hyHi⟩) (by norm_num))
  have hNR : |(numerical32 (Conversion.narrow
      (PortableTrig.tanhWide64 (Conversion.widen h.value))) : ℝ) -
      (numerical64 (PortableTrig.tanhWide64 (Conversion.widen h.value)) : ℝ)| ≤
      96 / 100000000 := by
    have h := Rat.cast_le (K := ℝ).mpr hN.2
    rw [Rat.cast_abs, Rat.cast_sub] at h
    exact le_trans h (by norm_num)
  rw [hWN] at hyErr
  have hTri := abs_add_le
    ((numerical32 (Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen h.value))) : ℝ) -
      (numerical64 (PortableTrig.tanhWide64 (Conversion.widen h.value)) : ℝ))
    ((numerical64 (PortableTrig.tanhWide64 (Conversion.widen h.value)) : ℝ) -
      realTanh (numerical32 h.value : ℝ))
  rw [sub_add_sub_cancel] at hTri
  exact ⟨hN.1, le_trans hTri (by linarith only [hNR, hyErr])⟩

private theorem rtu_core_bounds (cAbs A B wAbs x1 x3 y2 y4 : ℚ)
    (hcLo : (110 / 1000 : ℚ) ≤ cAbs) (hcHi : cAbs ≤ 321 / 1000)
    (hALo : (2799 / 1000 : ℚ) ≤ A) (hAHi : A ≤ 2838 / 1000)
    (hBHi : B ≤ 389 / 1000)
    (hwLo : (1 / 2 : ℚ) * cAbs - 1 / 1000000000 ≤ wAbs)
    (hwHi : wAbs ≤ cAbs + 1 / 1000000000)
    (hX1 : (499 / 1000 : ℚ) * cAbs ≤ x1) (hX1Hi : x1 ≤ (10001 / 10000 : ℚ) * cAbs)
    (hX1W : |x1 - wAbs| ≤ 1 / 1000000)
    (hX3Lo : A * wAbs - B * (cAbs + 1 / 1000000000) - 6 / 1000000 ≤ x3)
    (hX3Hi : x3 ≤ A * wAbs + B * (cAbs + 1 / 1000000000) + 6 / 1000000)
    (hy2 : |(y2 : ℝ) - realTanh (x1 : ℝ)| ≤ 1 / 1000000)
    (hy4 : |(y4 : ℝ) - realTanh (x3 : ℝ)| ≤ 1 / 1000000) :
    (480 / 1000 : ℚ) * cAbs ≤ y2 ∧ y2 ≤ (1001 / 1000 : ℚ) * cAbs ∧
    (962 / 1000 : ℚ) * wAbs ≤ y2 ∧ 0 ≤ y2 ∧ 0 ≤ y4 ∧
    (184 / 100 : ℚ) * y2 ≤ y4 ∧ y4 ≤ (33 / 10 : ℚ) * cAbs := by
  have hx1Pos : (0 : ℝ) ≤ (x1 : ℝ) := by
    have h := q_cast_le (by linarith only [hX1, hcLo] : (0 : ℚ) ≤ x1); push_cast at h; exact h
  have hx1HiR : (x1 : ℝ) ≤ 322 / 1000 := by
    have h := q_cast_le (by linarith only [hX1Hi, hcHi] : x1 ≤ 322 / 1000)
    push_cast at h; exact h
  have hT2Lo : (x1 : ℝ) - (x1 : ℝ) ^ 3 / 3 ≤ realTanh (x1 : ℝ) :=
    realTanh_ge_sub_cube hx1Pos
  have hT2Hi : realTanh (x1 : ℝ) ≤ (x1 : ℝ) := realTanh_le_self hx1Pos
  have hT2Lo965 : (965 / 1000 : ℝ) * (x1 : ℝ) ≤ realTanh (x1 : ℝ) := by
    have hSq : (x1 : ℝ) ^ 2 ≤ (322 / 1000 : ℝ) ^ 2 := by nlinarith only [hx1Pos, hx1HiR]
    nlinarith only [hT2Lo, hSq, hx1Pos]
  have hy2Lo962 : (962 / 1000 : ℚ) * wAbs ≤ y2 := Rat.cast_le (K := ℝ).mp (by
    have h1 := q_cast_le (by linarith only [hX1, hcLo] : (499 / 1000 : ℚ) * (110 / 1000) ≤ x1)
    have hW := q_cast_le (by linarith only [(abs_le.mp hX1W).1] : wAbs - 1 / 1000000 ≤ x1)
    push_cast at h1 hW ⊢; linarith only [(abs_le.mp hy2).1, hT2Lo965, h1, hW])
  have hy2Lo : (480 / 1000 : ℚ) * cAbs ≤ y2 := by linarith only [hy2Lo962, hwLo, hcLo]
  have hy2Hi : y2 ≤ (1001 / 1000 : ℚ) * cAbs := Rat.cast_le (K := ℝ).mp (by
    have h1 := q_cast_le hX1Hi; have h2 := q_cast_le hcLo
    push_cast at h1 h2 ⊢; linarith only [(abs_le.mp hy2).2, hT2Hi, h1, h2])
  have hx3Pos : (0 : ℝ) ≤ (x3 : ℝ) := by
    have h := q_cast_le (by nlinarith only [hX3Lo, hALo, hBHi, hwLo, hcLo] : (0 : ℚ) ≤ x3)
    push_cast at h; exact h
  have hT4Hi : realTanh (x3 : ℝ) ≤ (x3 : ℝ) := realTanh_le_self hx3Pos
  have hy4Hi : y4 ≤ (33 / 10 : ℚ) * cAbs := Rat.cast_le (K := ℝ).mp (by
    have h3 := q_cast_le
      (by nlinarith only [hX3Hi, hALo, hAHi, hBHi, hwLo, hwHi, hcLo] :
        x3 ≤ (325 / 100 : ℚ) * cAbs)
    have hcR := q_cast_le hcLo
    push_cast at h3 hcR ⊢; linarith only [(abs_le.mp hy4).2, hT4Hi, h3, hcR])
  have hy2LeW : (y2 : ℝ) ≤ (wAbs : ℝ) + 2 / 1000000 := by
    have hx1W := q_cast_le (by linarith only [(abs_le.mp hX1W).2] : x1 ≤ wAbs + 1 / 1000000)
    push_cast at hx1W; linarith only [(abs_le.mp hy2).2, hT2Hi, hx1W]
  have hwR : (54 / 1000 : ℝ) ≤ (wAbs : ℝ) := by
    have h := q_cast_le (by linarith only [hwLo, hcLo] : (54 / 1000 : ℚ) ≤ wAbs)
    push_cast at h; exact h
  have hy4Ge : (184 / 100 : ℚ) * y2 ≤ y4 := by
    by_cases hSplit : wAbs ≤ (75 / 100 : ℚ) * cAbs
    · have hvLe : (201 / 100 : ℚ) * wAbs ≤ x3 := by
        nlinarith only [hX3Lo, hALo, hBHi, hwLo, hcLo]
      have hvHi : (201 / 100 : ℚ) * wAbs ≤ 49 / 100 := by nlinarith only [hSplit, hcHi]
      have hvPosR : (0 : ℝ) ≤ ((201 / 100 : ℚ) * wAbs : ℚ) := by
        have h := q_cast_le (by linarith only [hwLo, hcLo] : (0 : ℚ) ≤ (201 / 100 : ℚ) * wAbs)
        push_cast at h ⊢; exact h
      have hTv := realTanh_ge_sub_cube hvPosR
      have hTMono := realTanh_mono (q_cast_le hvLe)
      have h1 : (((201 / 100 : ℚ) * wAbs : ℚ) : ℝ) ≤ 49 / 100 := by
        have h := q_cast_le hvHi
        rw [show ((49 / 100 : ℚ) : ℝ) = 49 / 100 by norm_num] at h; exact h
      have hSq : (((201 / 100 : ℚ) * wAbs : ℚ) : ℝ) ^ 2 ≤ (49 / 100 : ℝ) ^ 2 := by
        nlinarith only [hvPosR, h1]
      have hTGe : (919 / 1000 : ℝ) * (((201 / 100 : ℚ) * wAbs : ℚ) : ℝ) ≤
          realTanh (x3 : ℝ) := by
        nlinarith only [hTv, hTMono, hSq, hvPosR]
      exact Rat.cast_le (K := ℝ).mp (by
        push_cast at hTGe ⊢; linarith only [(abs_le.mp hy4).1, hTGe, hy2LeW, hwR])
    · have hBig : (75 / 100 : ℚ) * cAbs ≤ wAbs := le_of_not_ge hSplit
      have hvLe : (227 / 100 : ℚ) * wAbs ≤ x3 := by
        nlinarith only [hX3Lo, hALo, hBHi, hBig, hcLo]
      have hvHi : (227 / 100 : ℚ) * wAbs ≤ 73 / 100 := by nlinarith only [hwHi, hcHi]
      have hvPosR : (0 : ℝ) ≤ ((227 / 100 : ℚ) * wAbs : ℚ) := by
        have h := q_cast_le (by linarith only [hwLo, hcLo] : (0 : ℚ) ≤ (227 / 100 : ℚ) * wAbs)
        push_cast at h ⊢; exact h
      have hTv := realTanh_ge_sub_cube hvPosR
      have hTMono := realTanh_mono (q_cast_le hvLe)
      have h1 : (((227 / 100 : ℚ) * wAbs : ℚ) : ℝ) ≤ 73 / 100 := by
        have h := q_cast_le hvHi
        rw [show ((73 / 100 : ℚ) : ℝ) = 73 / 100 by norm_num] at h; exact h
      have hSq : (((227 / 100 : ℚ) * wAbs : ℚ) : ℝ) ^ 2 ≤ (73 / 100 : ℝ) ^ 2 := by
        nlinarith only [hvPosR, h1]
      have hTGe : (822 / 1000 : ℝ) * (((227 / 100 : ℚ) * wAbs : ℚ) : ℝ) ≤
          realTanh (x3 : ℝ) := by
        nlinarith only [hTv, hTMono, hSq, hvPosR]
      exact Rat.cast_le (K := ℝ).mp (by
        push_cast at hTGe ⊢; linarith only [(abs_le.mp hy4).1, hTGe, hy2LeW, hwR])
  exact ⟨hy2Lo, hy2Hi, hy2Lo962, by linarith only [hy2Lo, hcLo],
    by linarith only [hy4Ge, hy2Lo, hcLo], hy4Ge, hy4Hi⟩

private theorem rtu_out_bounds (cAbs A B w wOther : ℚ) (h1 h3 : Acorn.DiagonalRtu.Finite32)
    (sgnB : ℚ) (hSgn : sgnB = 1 ∨ sgnB = -1)
    (hcLo : (110 / 1000 : ℚ) ≤ cAbs) (hcHi : cAbs ≤ 321 / 1000)
    (hALo : (2799 / 1000 : ℚ) ≤ A) (hAHi : A ≤ 2838 / 1000)
    (hBLo : (356 / 1000 : ℚ) ≤ B) (hBHi : B ≤ 389 / 1000)
    (hwLo : (1 / 2 : ℚ) * cAbs - 1 / 1000000000 ≤ |w|)
    (hwHi : |w| ≤ cAbs + 1 / 1000000000) (hwOLe : |wOther| ≤ cAbs + 1 / 1000000000)
    (hh1E : |numerical32 h1.value - w| ≤ 1 / 1000000)
    (hh3E : |numerical32 h3.value - (A * w + sgnB * B * wOther)| ≤ 6 / 1000000) :
    let o2 := Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen h1.value))
    let o4 := Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen h3.value))
    (480 / 1000 : ℚ) * cAbs ≤ |numerical32 o2| ∧
    |numerical32 o2| ≤ (1001 / 1000 : ℚ) * cAbs ∧
    (962 / 1000 : ℚ) * |w| ≤ |numerical32 o2| ∧
    0 ≤ numerical32 o2 * numerical32 o4 ∧
    (184 / 100 : ℚ) * |numerical32 o2| ≤ |numerical32 o4| ∧
    |numerical32 o4| ≤ (33 / 10 : ℚ) * cAbs := by
  dsimp only
  set o2 := Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen h1.value))
  set o4 := Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen h3.value))
  have hT2 := rtu_tanhNarrow_err h1; have hT4 := rtu_tanhNarrow_err h3
  have hSgnAbs : |sgnB * B * wOther| ≤ B * (cAbs + 1 / 1000000000) := by
    rcases hSgn with rfl | rfl <;>
      simp only [one_mul, neg_mul, abs_neg, abs_mul,
        abs_of_nonneg (by linarith only [hBLo] : (0 : ℚ) ≤ B)]
    · exact mul_le_mul_of_nonneg_left hwOLe (by linarith only [hBLo])
    · exact mul_le_mul_of_nonneg_left hwOLe (by linarith only [hBLo])
  have hh1Lo : (499 / 1000 : ℚ) * cAbs ≤ |numerical32 h1.value| := by
    have h := q_abs_ge_of_sub hh1E hwLo; linarith only [h, hcLo]
  have hh1Hi : |numerical32 h1.value| ≤ (10001 / 10000 : ℚ) * cAbs := by
    have h := q_abs_le_of_sub hh1E hwHi; linarith only [h, hcLo]
  rcases le_or_gt 0 w with hwNN | hwNeg
  · have hwAbs : |w| = w := abs_of_nonneg hwNN
    have hh1Pos : 0 ≤ numerical32 h1.value := by
      have h := (abs_le.mp hh1E).1; linarith only [h, hwLo, hwAbs, hcLo]
    have hh3Lo : A * |w| - B * (cAbs + 1 / 1000000000) - 6 / 1000000 ≤ numerical32 h3.value := by
      have h := (abs_le.mp hh3E).1; have hb := (abs_le.mp hSgnAbs).1
      rw [hwAbs]; linarith only [h, hb]
    have hh3Hi : numerical32 h3.value ≤ A * |w| + B * (cAbs + 1 / 1000000000) + 6 / 1000000 := by
      have h := (abs_le.mp hh3E).2; have hb := (abs_le.mp hSgnAbs).2
      rw [hwAbs]; linarith only [h, hb]
    have hC := rtu_core_bounds cAbs A B |w| (numerical32 h1.value) (numerical32 h3.value)
      (numerical32 o2) (numerical32 o4) hcLo hcHi hALo hAHi hBHi hwLo hwHi
      (by rwa [abs_of_nonneg hh1Pos] at hh1Lo) (by rwa [abs_of_nonneg hh1Pos] at hh1Hi)
      (by rw [hwAbs]; exact hh1E) hh3Lo hh3Hi hT2.2 hT4.2
    rw [abs_of_nonneg hC.2.2.2.1, abs_of_nonneg hC.2.2.2.2.1]
    exact ⟨hC.1, hC.2.1, hC.2.2.1, mul_nonneg hC.2.2.2.1 hC.2.2.2.2.1,
      hC.2.2.2.2.2.1, hC.2.2.2.2.2.2⟩
  · have hwAbs : |w| = -w := abs_of_neg hwNeg
    have hh1Neg : numerical32 h1.value ≤ 0 := by
      have h := (abs_le.mp hh1E).2; linarith only [h, hwLo, hwAbs, hcLo]
    have hh3Lo : A * |w| - B * (cAbs + 1 / 1000000000) - 6 / 1000000 ≤ -numerical32 h3.value := by
      have h := (abs_le.mp hh3E).2; have hb := (abs_le.mp hSgnAbs).2
      rw [hwAbs]; linarith only [h, hb]
    have hh3Hi : -numerical32 h3.value ≤ A * |w| + B * (cAbs + 1 / 1000000000) + 6 / 1000000 := by
      have h := (abs_le.mp hh3E).1; have hb := (abs_le.mp hSgnAbs).1
      rw [hwAbs]; linarith only [h, hb]
    have hT2' : |((-numerical32 o2 : ℚ) : ℝ) -
        realTanh ((-numerical32 h1.value : ℚ) : ℝ)| ≤ 1 / 1000000 := by
      push_cast
      rw [realTanh_odd, show -(numerical32 o2 : ℝ) - -realTanh (numerical32 h1.value : ℝ) =
        -((numerical32 o2 : ℝ) - realTanh (numerical32 h1.value : ℝ)) by ring, abs_neg]
      exact hT2.2
    have hT4' : |((-numerical32 o4 : ℚ) : ℝ) -
        realTanh ((-numerical32 h3.value : ℚ) : ℝ)| ≤ 1 / 1000000 := by
      push_cast
      rw [realTanh_odd, show -(numerical32 o4 : ℝ) - -realTanh (numerical32 h3.value : ℝ) =
        -((numerical32 o4 : ℝ) - realTanh (numerical32 h3.value : ℝ)) by ring, abs_neg]
      exact hT4.2
    have hC := rtu_core_bounds cAbs A B |w| (-numerical32 h1.value) (-numerical32 h3.value)
      (-numerical32 o2) (-numerical32 o4) hcLo hcHi hALo hAHi hBHi hwLo hwHi
      (by rwa [abs_of_nonpos hh1Neg] at hh1Lo) (by rwa [abs_of_nonpos hh1Neg] at hh1Hi)
      (by rw [hwAbs, show -numerical32 h1.value - -w = -(numerical32 h1.value - w) by ring, abs_neg]
          exact hh1E)
      hh3Lo hh3Hi hT2' hT4'
    have ho2NP : numerical32 o2 ≤ 0 := by linarith only [hC.2.2.2.1]
    have ho4NP : numerical32 o4 ≤ 0 := by linarith only [hC.2.2.2.2.1]
    rw [abs_of_nonpos ho2NP, abs_of_nonpos ho4NP]
    exact ⟨hC.1, hC.2.1, hC.2.2.1, mul_nonneg_of_nonpos_of_nonpos ho2NP ho4NP,
      hC.2.2.2.2.2.1, hC.2.2.2.2.2.2⟩

private theorem rtu_gamma_u_bounds {d : Nat} (dyn : UnitDynamics)
    (hGamF : dyn.gamma.Finite) (hGamLo : (300 / 1000 : ℚ) ≤ numerical64 dyn.gamma)
    (hGamHi : numerical64 dyn.gamma ≤ 320 / 1000)
    (obs32 : Vector Binary32 d) (b : Fin d)
    (hObsB : (obs32.get b).Finite ∧ (3 / 8 : ℚ) - 1 / 10000 ≤ |numerical32 (obs32.get b)| ∧
      |numerical32 (obs32.get b)| ≤ 1)
    (row : Vector Acorn.DiagonalRtu.Finite32 d)
    (hwB : (1 / 2 : ℚ) ≤ |numerical32 (row.get b).value| ∧
      |numerical32 (row.get b).value| ≤ 1)
    (hDot : let prod := (Conversion.widen (row.get b).value).mul (Conversion.widen (obs32.get b))
      (Acorn.DiagonalRtu.dotProduct64 row obs32).Finite ∧ prod.Finite ∧
      numerical64 (Acorn.DiagonalRtu.dotProduct64 row obs32) = numerical64 prod) :
    let cAbs : ℚ := numerical64 dyn.gamma * |numerical32 (obs32.get b)|
    let gu := dyn.gamma.mul (Acorn.DiagonalRtu.dotProduct64 row obs32)
    gu.Finite ∧ (1 / 2 : ℚ) * cAbs - 1 / 1000000000 ≤ |numerical64 gu| ∧
      |numerical64 gu| ≤ cAbs + 1 / 1000000000 := by
  dsimp only at hDot ⊢
  set cAbs : ℚ := numerical64 dyn.gamma * |numerical32 (obs32.get b)|
  have hRowObsLe : |numerical32 (row.get b).value * numerical32 (obs32.get b)| ≤ 1 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul hwB.2 hObsB.2.2 (abs_nonneg _) zero_le_one) (by rw [mul_one])
  have hProd := binary64_mul_finite_error _ _ (Conversion.widen_finite _ (row.get b).finite)
    (Conversion.widen_finite _ hObsB.1) (by
      rw [numerical_widen_exact _ (row.get b).finite, numerical_widen_exact _ hObsB.1]
      exact le_trans hRowObsLe (by norm_num))
  have huErr : |numerical64 (Acorn.DiagonalRtu.dotProduct64 row obs32) -
      numerical32 (row.get b).value * numerical32 (obs32.get b)| ≤ 1 / 137438953472 := by
    rw [hDot.2.2]
    simpa only [numerical_widen_exact _ (row.get b).finite,
      numerical_widen_exact _ hObsB.1] using hProd.2
  have huLo : (1 / 2 : ℚ) * |numerical32 (obs32.get b)| - 1 / 137438953472 ≤
      |numerical64 (Acorn.DiagonalRtu.dotProduct64 row obs32)| :=
    q_abs_ge_of_sub huErr
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hwB.1 (abs_nonneg _))
  have huHi : |numerical64 (Acorn.DiagonalRtu.dotProduct64 row obs32)| ≤
      |numerical32 (obs32.get b)| + 1 / 137438953472 :=
    q_abs_le_of_sub huErr
      (by rw [abs_mul]
          exact le_trans (mul_le_mul_of_nonneg_right hwB.2 (abs_nonneg _)) (by rw [one_mul]))
  have hGamPos : 0 < numerical64 dyn.gamma := lt_of_lt_of_le (by norm_num) hGamLo
  have hGamNN : 0 ≤ numerical64 dyn.gamma := le_of_lt hGamPos
  have hGamULe : |numerical64 dyn.gamma *
      numerical64 (Acorn.DiagonalRtu.dotProduct64 row obs32)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hGamPos]
    have huHi2 : |numerical64 (Acorn.DiagonalRtu.dotProduct64 row obs32)| ≤ 2 := by
      linarith only [huHi, hObsB.2.2]
    have hM := mul_le_mul hGamHi huHi2 (abs_nonneg _) (by norm_num)
    linarith only [hM]
  have hGM := binary64_mul_finite_error dyn.gamma _ hGamF hDot.1 (by linarith only [hGamULe])
  refine ⟨hGM.1, ?_, ?_⟩
  · have hM := mul_le_mul_of_nonneg_left huLo hGamNN
    have h1 : (1 / 2 : ℚ) * cAbs - 1 / 10000000000 ≤
        |numerical64 dyn.gamma * numerical64 (Acorn.DiagonalRtu.dotProduct64 row obs32)| := by
      rw [abs_mul, abs_of_pos hGamPos]
      have hS : numerical64 dyn.gamma * (1 / 137438953472 : ℚ) ≤ 1 / 10000000000 := by
        linarith only [hGamHi]
      have hc : cAbs = numerical64 dyn.gamma * |numerical32 (obs32.get b)| := rfl
      linarith only [hM, hS, hc]
    have h2 := q_abs_ge_of_sub hGM.2 h1; linarith only [h2]
  · have hM := mul_le_mul_of_nonneg_left huHi hGamNN
    have h1 : |numerical64 dyn.gamma * numerical64 (Acorn.DiagonalRtu.dotProduct64 row obs32)| ≤
        cAbs + 1 / 10000000000 := by
      rw [abs_mul, abs_of_pos hGamPos]
      have hS : numerical64 dyn.gamma * (1 / 137438953472 : ℚ) ≤ 1 / 10000000000 := by
        linarith only [hGamHi]
      have hc : cAbs = numerical64 dyn.gamma * |numerical32 (obs32.get b)| := rfl
      linarith only [hM, hS, hc]
    have h2 := q_abs_le_of_sub hGM.2 h1; linarith only [h2]

theorem rtu_3step_unit {d : Nat} (obs32 : Vector Binary32 d) (b : Fin d)
    (hObsB : (obs32.get b).Finite ∧
      (3 / 8 : ℚ) - 1 / 10000 ≤ |numerical32 (obs32.get b)| ∧
      |numerical32 (obs32.get b)| ≤ 1)
    (hObsZ : ∀ j : Fin d, j ≠ b → obs32.get j = Binary32.zero)
    (h1_0 h2_0 : Acorn.DiagonalRtu.Finite32)
    (hh1_0 : h1_0.value = Binary32.zero ∨ h1_0.value = Binary32.zero.negate)
    (hh2_0 : h2_0.value = Binary32.zero ∨ h2_0.value = Binary32.zero.negate)
    (row1 row2 : Vector Acorn.DiagonalRtu.Finite32 d)
    (hRow1 : ∃ w : UInt64, row1.get b = v2NonZeroRtuWeight w)
    (hRow2 : ∃ w : UInt64, row2.get b = v2NonZeroRtuWeight w) :
    let dyn := UnitDynamics.compute NuLogParam.default ThetaLogParam.default
    let cAbs : ℚ := numerical64 dyn.gamma * |numerical32 (obs32.get b)|
    let u1 := Acorn.DiagonalRtu.dotProduct64 row1 obs32
    let u2 := Acorn.DiagonalRtu.dotProduct64 row2 obs32
    let stepPair := fun (h1 h2 : Acorn.DiagonalRtu.Finite32) =>
      let p1 := linearPre1 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u1
      let p2 := linearPre2 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u2
      let n1 := Acorn.DiagonalRtu.Finite32.orFallback h1 (Conversion.narrow p1)
      let n2 := Acorn.DiagonalRtu.Finite32.orFallback h2 (Conversion.narrow p2)
      let o1 := Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen n1.value))
      let o2 := Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen n2.value))
      ((n1, n2), (o1, o2))
    let r1 := stepPair h1_0 h2_0
    let r2 := stepPair r1.1.1 r1.1.2
    let r3 := stepPair r2.1.1 r2.1.2
    let o1_2 := r1.2.1; let o2_2 := r1.2.2
    let o1_4 := r3.2.1; let o2_4 := r3.2.2
    o1_2.Finite ∧ o2_2.Finite ∧ o1_4.Finite ∧ o2_4.Finite ∧
    (480 / 1000 : ℚ) * cAbs ≤ |numerical32 o1_2| ∧
    |numerical32 o1_2| ≤ (1001 / 1000 : ℚ) * cAbs ∧
    (480 / 1000 : ℚ) * cAbs ≤ |numerical32 o2_2| ∧
    |numerical32 o2_2| ≤ (1001 / 1000 : ℚ) * cAbs ∧
    (110 / 1000 : ℚ) ≤ cAbs ∧ cAbs ≤ 321 / 1000 ∧
    0 ≤ numerical32 o1_2 * numerical32 o1_4 ∧
    0 ≤ numerical32 o2_2 * numerical32 o2_4 ∧
    (184 / 100 : ℚ) * |numerical32 o1_2| ≤ |numerical32 o1_4| ∧
    (184 / 100 : ℚ) * |numerical32 o2_2| ≤ |numerical32 o2_4| ∧
    |numerical32 o1_4| ≤ (33 / 10 : ℚ) * cAbs ∧
    |numerical32 o2_4| ≤ (33 / 10 : ℚ) * cAbs ∧
    numerical32 o1_4 ^ 2 + numerical32 o2_4 ^ 2 ≤
      (905 / 100 : ℚ) * (numerical32 o1_2 ^ 2 + numerical32 o2_2 ^ 2) := by
  have hDyn := defaultRtuDyn_tight_bounds
  set dyn := UnitDynamics.compute NuLogParam.default ThetaLogParam.default
  set cAbs : ℚ := numerical64 dyn.gamma * |numerical32 (obs32.get b)|
  have hcLo : (110 / 1000 : ℚ) ≤ cAbs := by
    have hM := mul_le_mul hDyn.2.2.2.2.2.2.2.1 hObsB.2.1 (by norm_num)
      (by linarith only [hDyn.2.2.2.2.2.2.2.1])
    linarith only [hM]
  have hcHi : cAbs ≤ 321 / 1000 := by
    have hM := mul_le_mul hDyn.2.2.2.2.2.2.2.2 hObsB.2.2 (abs_nonneg _) (by norm_num)
    linarith only [hM]
  rcases hRow1 with ⟨w1s, hw1s⟩; rcases hRow2 with ⟨w2s, hw2s⟩
  have hw1B := v2NonZeroRtuWeight_bounds w1s; rw [← hw1s] at hw1B
  have hw2B := v2NonZeroRtuWeight_bounds w2s; rw [← hw2s] at hw2B
  have hDot1 := dotProduct64_single_nonzero row1 obs32 b ⟨hObsB.1, hObsB.2.2⟩ hw1B.2 hObsZ
  have hDot2 := dotProduct64_single_nonzero row2 obs32 b ⟨hObsB.1, hObsB.2.2⟩ hw2B.2 hObsZ
  set u1 := Acorn.DiagonalRtu.dotProduct64 row1 obs32
  set u2 := Acorn.DiagonalRtu.dotProduct64 row2 obs32
  have hGU1 := rtu_gamma_u_bounds dyn hDyn.2.2.2.2.2.2.1 hDyn.2.2.2.2.2.2.2.1
    hDyn.2.2.2.2.2.2.2.2 obs32 b hObsB row1 hw1B hDot1
  have hGU2 := rtu_gamma_u_bounds dyn hDyn.2.2.2.2.2.2.1 hDyn.2.2.2.2.2.2.2.1
    hDyn.2.2.2.2.2.2.2.2 obs32 b hObsB row2 hw2B hDot2
  dsimp only at hGU1 hGU2
  set w1 : ℚ := numerical64 (dyn.gamma.mul u1)
  set w2 : ℚ := numerical64 (dyn.gamma.mul u2)
  have hgB : |numerical64 dyn.g| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hDyn.2.1], by linarith only [hDyn.2.2.1]⟩
  have hpB : |numerical64 dyn.phi| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hDyn.2.2.2.2.1], by linarith only [hDyn.2.2.2.2.2.1]⟩
  have hw1Le : |w1| ≤ 1 := le_trans hGU1.2.2 (by linarith only [hcHi])
  have hw2Le : |w2| ≤ 1 := le_trans hGU2.2.2 (by linarith only [hcHi])
  have hLinStep := rtu_linStep_err dyn u1 u2 hDyn.1 hgB hDyn.2.2.2.1 hpB hGU1.1 hw1Le hGU2.1 hw2Le
  have h0_1 : numerical32 h1_0.value = 0 := by rcases hh1_0 with h | h <;> rw [h] <;> decide
  have h0_2 : numerical32 h2_0.value = 0 := by rcases hh2_0 with h | h <;> rw [h] <;> decide
  set stepPair := fun (h1 h2 : Acorn.DiagonalRtu.Finite32) =>
    let p1 := linearPre1 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u1
    let p2 := linearPre2 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u2
    let n1 := Acorn.DiagonalRtu.Finite32.orFallback h1 (Conversion.narrow p1)
    let n2 := Acorn.DiagonalRtu.Finite32.orFallback h2 (Conversion.narrow p2)
    let o1 := Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen n1.value))
    let o2 := Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen n2.value))
    ((n1, n2), (o1, o2))
  set r1 := stepPair h1_0 h2_0
  set r2 := stepPair r1.1.1 r1.1.2
  set r3 := stepPair r2.1.1 r2.1.2
  have hS1 := hLinStep h1_0 h2_0
    (by rw [h0_1, abs_zero]; norm_num) (by rw [h0_2, abs_zero]; norm_num)
  simp only [h0_1, h0_2, mul_zero, sub_self, zero_add, add_zero] at hS1
  have h1_1Le : |numerical32 r1.1.1.value| ≤ 2 := by
    have h := q_abs_le_of_sub hS1.1 hGU1.2.2; linarith only [h, hcHi]
  have h2_1Le : |numerical32 r1.1.2.value| ≤ 2 := by
    have h := q_abs_le_of_sub hS1.2 hGU2.2.2; linarith only [h, hcHi]
  have hS2 := hLinStep r1.1.1 r1.1.2 h1_1Le h2_1Le
  set gQ : ℚ := numerical64 dyn.g
  set phiQ : ℚ := numerical64 dyn.phi
  have hgLo : (938 / 1000 : ℚ) ≤ gQ := hDyn.2.1
  have hgHi : gQ ≤ 950 / 1000 := hDyn.2.2.1
  have hpLo : (124 / 1000 : ℚ) ≤ phiQ := hDyn.2.2.2.2.1
  have hpHi : phiQ ≤ 134 / 1000 := hDyn.2.2.2.2.2.1
  have hLinProp : ∀ (x y a b c d e1 e2 e3 : ℚ),
      |x - a| ≤ e1 → |y - b| ≤ e2 → |c - (gQ * x + d * y + e3)| ≤ 1 / 1000000 →
      |d| ≤ 134 / 1000 →
      |c - (gQ * a + d * b + e3)| ≤ 950 / 1000 * e1 + 134 / 1000 * e2 + 1 / 1000000 :=
    fun x y a b c d e1 e2 e3 h1 h2 h3 hd => by
      have hDiff : c - (gQ * a + d * b + e3) =
          (c - (gQ * x + d * y + e3)) + gQ * (x - a) + d * (y - b) := by ring
      rw [hDiff]
      have t1 := abs_add_le ((c - (gQ * x + d * y + e3)) + gQ * (x - a)) (d * (y - b))
      have t2 := abs_add_le (c - (gQ * x + d * y + e3)) (gQ * (x - a))
      rw [abs_mul] at t1
      rw [abs_mul, abs_of_nonneg (by linarith only [hgLo] : 0 ≤ gQ)] at t2
      have m1 := mul_le_mul hgHi h1 (abs_nonneg _) (by norm_num)
      have m2 := mul_le_mul hd h2 (abs_nonneg _) (by norm_num)
      linarith only [t1, t2, h3, m1, m2]
  have h1_2Err : |numerical32 r2.1.1.value - ((1 + gQ) * w1 - phiQ * w2)| ≤ 3 / 1000000 := by
    have h := hLinProp (numerical32 r1.1.1.value) (numerical32 r1.1.2.value) w1 w2
      (numerical32 r2.1.1.value) (-phiQ) (1 / 1000000) (1 / 1000000) w1 hS1.1 hS1.2
      (by simpa only [neg_mul, ← sub_eq_add_neg] using hS2.1)
      (by rw [abs_neg, abs_of_nonneg (by linarith only [hpLo])]; exact hpHi)
    have hId : gQ * w1 + -phiQ * w2 + w1 = (1 + gQ) * w1 - phiQ * w2 := by ring
    rw [hId] at h; linarith only [h]
  have h2_2Err : |numerical32 r2.1.2.value - ((1 + gQ) * w2 + phiQ * w1)| ≤ 3 / 1000000 := by
    have h := hLinProp (numerical32 r1.1.2.value) (numerical32 r1.1.1.value) w2 w1
      (numerical32 r2.1.2.value) phiQ (1 / 1000000) (1 / 1000000) w2 hS1.2 hS1.1 hS2.2
      (by rw [abs_of_nonneg (by linarith only [hpLo])]; exact hpHi)
    have hId : gQ * w2 + phiQ * w1 + w2 = (1 + gQ) * w2 + phiQ * w1 := by ring
    rw [hId] at h; linarith only [h]
  have hwAbsLe : |w1| ≤ 33 / 100 ∧ |w2| ≤ 33 / 100 :=
    ⟨le_trans hGU1.2.2 (by linarith only [hcHi]), le_trans hGU2.2.2 (by linarith only [hcHi])⟩
  have h1_2Le : |numerical32 r2.1.1.value| ≤ 2 := by
    have hA : |(1 + gQ) * w1 - phiQ * w2| ≤ 1 := by
      have t := abs_sub ((1 + gQ) * w1) (phiQ * w2)
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hgLo] : 0 ≤ 1 + gQ),
        abs_of_nonneg (by linarith only [hpLo] : 0 ≤ phiQ)] at t
      have m1 := mul_le_mul (by linarith only [hgHi] : 1 + gQ ≤ 2) hwAbsLe.1 (abs_nonneg _)
        (by norm_num)
      have m2 := mul_le_mul hpHi hwAbsLe.2 (abs_nonneg _) (by norm_num)
      linarith only [t, m1, m2]
    have h := q_abs_le_of_sub h1_2Err hA; linarith only [h]
  have h2_2Le : |numerical32 r2.1.2.value| ≤ 2 := by
    have hA : |(1 + gQ) * w2 + phiQ * w1| ≤ 1 := by
      have t := abs_add_le ((1 + gQ) * w2) (phiQ * w1)
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hgLo] : 0 ≤ 1 + gQ),
        abs_of_nonneg (by linarith only [hpLo] : 0 ≤ phiQ)] at t
      have m1 := mul_le_mul (by linarith only [hgHi] : 1 + gQ ≤ 2) hwAbsLe.2 (abs_nonneg _)
        (by norm_num)
      have m2 := mul_le_mul hpHi hwAbsLe.1 (abs_nonneg _) (by norm_num)
      linarith only [t, m1, m2]
    have h := q_abs_le_of_sub h2_2Err hA; linarith only [h]
  have hS3 := hLinStep r2.1.1 r2.1.2 h1_2Le h2_2Le
  set A : ℚ := 1 + gQ + gQ ^ 2 - phiQ ^ 2
  set B : ℚ := phiQ + 2 * gQ * phiQ
  have hALo : (2799 / 1000 : ℚ) ≤ A := by
    dsimp only [A]; nlinarith only [hgLo, hgHi, hpLo, hpHi]
  have hAHi : A ≤ 2838 / 1000 := by dsimp only [A]; nlinarith only [hgLo, hgHi, hpLo, hpHi]
  have hBLo : (356 / 1000 : ℚ) ≤ B := by dsimp only [B]; nlinarith only [hgLo, hgHi, hpLo, hpHi]
  have hBHi : B ≤ 389 / 1000 := by dsimp only [B]; nlinarith only [hgLo, hgHi, hpLo, hpHi]
  have h1_3Err : |numerical32 r3.1.1.value - (A * w1 - B * w2)| ≤ 6 / 1000000 := by
    have h := hLinProp (numerical32 r2.1.1.value) (numerical32 r2.1.2.value)
      ((1 + gQ) * w1 - phiQ * w2) ((1 + gQ) * w2 + phiQ * w1)
      (numerical32 r3.1.1.value) (-phiQ) (3 / 1000000) (3 / 1000000) w1 h1_2Err h2_2Err
      (by simpa only [neg_mul, ← sub_eq_add_neg] using hS3.1)
      (by rw [abs_neg, abs_of_nonneg (by linarith only [hpLo])]; exact hpHi)
    have hId : gQ * ((1 + gQ) * w1 - phiQ * w2) + -phiQ * ((1 + gQ) * w2 + phiQ * w1) + w1 =
        A * w1 - B * w2 := by dsimp only [A, B]; ring
    rw [hId] at h; linarith only [h]
  have h2_3Err : |numerical32 r3.1.2.value - (A * w2 + B * w1)| ≤ 6 / 1000000 := by
    have h := hLinProp (numerical32 r2.1.2.value) (numerical32 r2.1.1.value)
      ((1 + gQ) * w2 + phiQ * w1) ((1 + gQ) * w1 - phiQ * w2)
      (numerical32 r3.1.2.value) phiQ (3 / 1000000) (3 / 1000000) w2 h2_2Err h1_2Err hS3.2
      (by rw [abs_of_nonneg (by linarith only [hpLo])]; exact hpHi)
    have hId : gQ * ((1 + gQ) * w2 + phiQ * w1) + phiQ * ((1 + gQ) * w1 - phiQ * w2) + w2 =
        A * w2 + B * w1 := by dsimp only [A, B]; ring
    rw [hId] at h; linarith only [h]
  have hT1_2 := rtu_tanhNarrow_err r1.1.1
  have hT2_2 := rtu_tanhNarrow_err r1.1.2
  have hT1_4 := rtu_tanhNarrow_err r3.1.1
  have hT2_4 := rtu_tanhNarrow_err r3.1.2
  have hO1 := rtu_out_bounds cAbs A B w1 w2 r1.1.1 r3.1.1 (-1) (Or.inr rfl)
    hcLo hcHi hALo hAHi hBLo hBHi hGU1.2.1 hGU1.2.2 hGU2.2.2 hS1.1
    (by simpa only [neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg] using h1_3Err)
  have hO2 := rtu_out_bounds cAbs A B w2 w1 r1.1.2 r3.1.2 1 (Or.inl rfl)
    hcLo hcHi hALo hAHi hBLo hBHi hGU2.2.1 hGU2.2.2 hGU1.2.2 hS1.2
    (by simpa only [one_mul] using h2_3Err)
  dsimp only at hO1 hO2
  have hRotSq : numerical32 r3.2.1 ^ 2 + numerical32 r3.2.2 ^ 2 ≤
      (905 / 100 : ℚ) * (numerical32 r1.2.1 ^ 2 + numerical32 r1.2.2 ^ 2) := by
    have hO1LeH : |numerical32 r3.2.1| ≤ |numerical32 r3.1.1.value| + 1 / 1000000 :=
      Rat.cast_le (K := ℝ).mp (by
        have hL := AgentV2PerceivingFrame2Dyn.realTanh_one_lipschitz_zero
          (numerical32 r3.1.1.value : ℝ)
        have hA := r_abs_le_of_sub hT1_4.2 hL
        push_cast; linarith only [hA])
    have hO2LeH : |numerical32 r3.2.2| ≤ |numerical32 r3.1.2.value| + 1 / 1000000 :=
      Rat.cast_le (K := ℝ).mp (by
        have hL := AgentV2PerceivingFrame2Dyn.realTanh_one_lipschitz_zero
          (numerical32 r3.1.2.value : ℝ)
        have hA := r_abs_le_of_sub hT2_4.2 hL
        push_cast; linarith only [hA])
    have hH1Sq : numerical32 r3.2.1 ^ 2 ≤ (A * w1 - B * w2) ^ 2 + 1 / 10000 := by
      have hB : |A * w1 - B * w2| ≤ 11 / 10 := by
        have t := abs_sub (A * w1) (B * w2)
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hALo] : 0 ≤ A),
          abs_of_nonneg (by linarith only [hBLo] : 0 ≤ B)] at t
        have m1 := mul_le_mul hAHi hwAbsLe.1 (abs_nonneg _) (by norm_num)
        have m2 := mul_le_mul hBHi hwAbsLe.2 (abs_nonneg _) (by norm_num)
        linarith only [t, m1, m2]
      have hAbs : |numerical32 r3.2.1| ≤ |A * w1 - B * w2| + 7 / 1000000 := by
        have h1 := q_abs_le_of_sub h1_3Err (le_refl |A * w1 - B * w2|)
        linarith only [hO1LeH, h1]
      have hSq : |numerical32 r3.2.1| ^ 2 ≤ (|A * w1 - B * w2| + 7 / 1000000) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hAbs 2
      rw [sq_abs] at hSq
      nlinarith only [hSq, hB, sq_abs (A * w1 - B * w2)]
    have hH2Sq : numerical32 r3.2.2 ^ 2 ≤ (A * w2 + B * w1) ^ 2 + 1 / 10000 := by
      have hB : |A * w2 + B * w1| ≤ 11 / 10 := by
        have t := abs_add_le (A * w2) (B * w1)
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hALo] : 0 ≤ A),
          abs_of_nonneg (by linarith only [hBLo] : 0 ≤ B)] at t
        have m1 := mul_le_mul hAHi hwAbsLe.2 (abs_nonneg _) (by norm_num)
        have m2 := mul_le_mul hBHi hwAbsLe.1 (abs_nonneg _) (by norm_num)
        linarith only [t, m1, m2]
      have hAbs : |numerical32 r3.2.2| ≤ |A * w2 + B * w1| + 7 / 1000000 := by
        have h1 := q_abs_le_of_sub h2_3Err (le_refl |A * w2 + B * w1|)
        linarith only [hO2LeH, h1]
      have hSq : |numerical32 r3.2.2| ^ 2 ≤ (|A * w2 + B * w1| + 7 / 1000000) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hAbs 2
      rw [sq_abs] at hSq
      nlinarith only [hSq, hB, sq_abs (A * w2 + B * w1)]
    have hRotId : (A * w1 - B * w2) ^ 2 + (A * w2 + B * w1) ^ 2 =
        (A ^ 2 + B ^ 2) * (w1 ^ 2 + w2 ^ 2) := by ring
    have hAB2 : A ^ 2 + B ^ 2 ≤ 821 / 100 := by nlinarith only [hALo, hAHi, hBLo, hBHi]
    have hwSqLo : (1 / 200 : ℚ) ≤ w1 ^ 2 + w2 ^ 2 := by
      have h1 : (54 / 1000 : ℚ) ≤ |w1| := by linarith only [hGU1.2.1, hcLo]
      have h2 : (54 / 1000 : ℚ) ≤ |w2| := by linarith only [hGU2.2.1, hcLo]
      have hs1 := pow_le_pow_left₀ (by norm_num) h1 2
      have hs2 := pow_le_pow_left₀ (by norm_num) h2 2
      rw [sq_abs] at hs1 hs2; linarith only [hs1, hs2]
    have hO2Sq1 : (962 / 1000 : ℚ) ^ 2 * w1 ^ 2 ≤ numerical32 r1.2.1 ^ 2 := by
      have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _)) hO1.2.2.1 2
      rw [mul_pow, sq_abs, sq_abs] at h; exact h
    have hO2Sq2 : (962 / 1000 : ℚ) ^ 2 * w2 ^ 2 ≤ numerical32 r1.2.2 ^ 2 := by
      have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _)) hO2.2.2.1 2
      rw [mul_pow, sq_abs, sq_abs] at h; exact h
    nlinarith only [hH1Sq, hH2Sq, hRotId, hAB2, hwSqLo, hO2Sq1, hO2Sq2]
  exact ⟨hT1_2.1, hT2_2.1, hT1_4.1, hT2_4.1, hO1.1, hO1.2.1, hO2.1, hO2.2.1, hcLo, hcHi,
    hO1.2.2.2.1, hO2.2.2.2.1, hO1.2.2.2.2.1, hO2.2.2.2.2.1, hO1.2.2.2.2.2, hO2.2.2.2.2.2, hRotSq⟩

end AcornVerif.V2.AgentV2PerceivingFrame2Rtu
