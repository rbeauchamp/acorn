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

private theorem q_cast_1e6 : ((1 / 1000000 : ℚ) : ℝ) = 1 / 1000000 := by norm_num

private theorem q_le_of_rtanh_lo {x y lo mid : ℚ}
    (hy : |(y : ℝ) - realTanh (x : ℝ)| ≤ 1 / 1000000)
    (hT : (mid : ℝ) ≤ realTanh (x : ℝ))
    (hQ : lo + 1 / 1000000 ≤ mid) : lo ≤ y := by
  have h1 : (lo : ℝ) + (1 / 1000000 : ℝ) ≤ (mid : ℝ) := by
    simpa only [Rat.cast_add, q_cast_1e6] using q_cast_le hQ
  have h3 : -(1 / 1000000 : ℝ) + realTanh (x : ℝ) ≤ (y : ℝ) :=
    le_sub_iff_add_le.mp (abs_le.mp hy).1
  rw [add_comm, ← sub_eq_add_neg] at h3
  exact (Rat.cast_le (K := ℝ)).mp (le_trans (le_sub_iff_add_le.mpr (le_trans h1 hT)) h3)

private theorem q_le_of_rtanh_hi {x y hi : ℚ} (hxNN : 0 ≤ x)
    (hy : |(y : ℝ) - realTanh (x : ℝ)| ≤ 1 / 1000000)
    (hQ : x + 1 / 1000000 ≤ hi) : y ≤ hi := by
  have h1 : (x : ℝ) + (1 / 1000000 : ℝ) ≤ (hi : ℝ) := by
    simpa only [Rat.cast_add, q_cast_1e6] using q_cast_le hQ
  have hxPos : (0 : ℝ) ≤ (x : ℝ) := by simpa only [Rat.cast_zero] using q_cast_le hxNN
  have h2 : (y : ℝ) ≤ realTanh (x : ℝ) + (1 / 1000000 : ℝ) :=
    sub_le_iff_le_add'.mp (abs_le.mp hy).2
  exact (Rat.cast_le (K := ℝ)).mp
    (le_trans h2 (le_trans (add_le_add (realTanh_le_self hxPos) le_rfl) h1))

private theorem rtanh_neg_err {x y : ℚ}
    (h : |(y : ℝ) - realTanh (x : ℝ)| ≤ 1 / 1000000) :
    |((-y : ℚ) : ℝ) - realTanh ((-x : ℚ) : ℝ)| ≤ 1 / 1000000 := by
  have hEq : -(y : ℝ) - -realTanh (x : ℝ) = -((y : ℝ) - realTanh (x : ℝ)) := by ring
  rw [Rat.cast_neg, Rat.cast_neg, realTanh_odd, hEq, abs_neg]
  exact h

private theorem q_abs_le_of_rtanh_err {h o : ℚ}
    (hT : |(o : ℝ) - realTanh (h : ℝ)| ≤ 1 / 1000000) : |o| ≤ |h| + 1 / 1000000 :=
  (Rat.cast_le (K := ℝ)).mp (by
    rw [Rat.cast_abs, Rat.cast_add, Rat.cast_abs, q_cast_1e6]
    exact r_abs_le_of_sub hT (AgentV2PerceivingFrame2Dyn.realTanh_one_lipschitz_zero _))

private theorem b32_zero_or_neg_num {x : Binary32}
    (hx : x = Binary32.zero ∨ x = Binary32.zero.negate) : numerical32 x = 0 := by
  rcases hx with rfl | rfl <;> decide

private theorem rtu_mulB (a : Binary64) (x : Binary32) (ha : a.Finite) (hx : x.Finite)
    (haB : |numerical64 a| ≤ 1) (hxB : |numerical32 x| ≤ 2) :
    (a.mul (Conversion.widen x)).Finite ∧
    |numerical64 (a.mul (Conversion.widen x)) - numerical64 a * numerical32 x| ≤
      1 / 10000000000 ∧
    |numerical64 (a.mul (Conversion.widen x))| ≤ 3 := by
  have hP : |numerical64 a * numerical32 x| ≤ 2 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul haB hxB (abs_nonneg _) zero_le_one) (by norm_num)
  have hM := binary64_mul_finite_error a (Conversion.widen x) ha (Conversion.widen_finite _ hx)
    (by rw [numerical_widen_exact _ hx]; exact le_trans hP (by norm_num))
  have hE : |numerical64 (a.mul (Conversion.widen x)) - numerical64 a * numerical32 x| ≤
      1 / 10000000000 := by
    have h0 := hM.2; rw [numerical_widen_exact _ hx] at h0
    exact le_trans h0 (by norm_num)
  exact ⟨hM.1, hE, le_trans (q_abs_le_of_sub hE hP) (by norm_num)⟩

private theorem rtu_add_narrow_err (fb : Acorn.DiagonalRtu.Finite32) (s w : Binary64) (exS : ℚ)
    (hsF : s.Finite) (hsB : |numerical64 s| ≤ 7) (hsE : |numerical64 s - exS| ≤ 3 / 10000000000)
    (hwF : w.Finite) (hwB : |numerical64 w| ≤ 1) :
    |numerical32 (Acorn.DiagonalRtu.Finite32.orFallback fb (Conversion.narrow (s.add w))).value -
      (exS + numerical64 w)| ≤ 1 / 1000000 := by
  have hPre : |numerical64 s + numerical64 w| ≤ 8 :=
    le_trans (abs_add_le _ _) (le_trans (add_le_add hsB hwB) (by norm_num))
  have hA := binary64_add_finite_error s w hsF hwF (le_trans hPre (by norm_num))
  have hAE : |numerical64 (s.add w) - (numerical64 s + numerical64 w)| ≤ 1 / 10000000000 :=
    le_trans hA.2 (by norm_num)
  have hAB : |numerical64 (s.add w)| ≤ 9 := le_trans (q_abs_le_of_sub hAE hPre) (by norm_num)
  have hN := narrow_error_of_abs_le (s.add w) hA.1 (le_trans hAB (by norm_num))
  have hFb : (Acorn.DiagonalRtu.Finite32.orFallback fb (Conversion.narrow (s.add w))).value =
      Conversion.narrow (s.add w) := by
    unfold Acorn.DiagonalRtu.Finite32.orFallback; simp only [hN.1, ↓reduceDIte]
  rw [hFb]
  have h12 := abs_add_le (numerical32 (Conversion.narrow (s.add w)) - numerical64 (s.add w))
    (numerical64 (s.add w) - (numerical64 s + numerical64 w))
  rw [sub_add_sub_cancel] at h12
  have h123 := abs_add_le
    (numerical32 (Conversion.narrow (s.add w)) - (numerical64 s + numerical64 w))
    (numerical64 s - exS)
  have hCancel : (numerical32 (Conversion.narrow (s.add w)) - (numerical64 s + numerical64 w)) +
      (numerical64 s - exS) =
      numerical32 (Conversion.narrow (s.add w)) - (exS + numerical64 w) := by ring
  rw [hCancel] at h123
  exact le_trans h123 (le_trans (add_le_add (le_trans h12 (add_le_add hN.2 hAE)) hsE)
    (by norm_num))

private theorem q_err3_sub {s a b x y e : ℚ}
    (hs : |s - (a - b)| ≤ e) (ha : |a - x| ≤ e) (hb : |b - y| ≤ e) :
    |s - (x - y)| ≤ 3 * e := by
  have hId : s - (x - y) = (s - (a - b)) + (a - x) - (b - y) := by ring
  rw [hId]
  have h1 := le_trans (abs_sub _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add hs ha)) hb)
  have h3 : e + e + e = 3 * e := by ring
  rwa [h3] at h1

private theorem q_err3_add {s a b x y e : ℚ}
    (hs : |s - (a + b)| ≤ e) (ha : |a - x| ≤ e) (hb : |b - y| ≤ e) :
    |s - (x + y)| ≤ 3 * e := by
  have hId : s - (x + y) = (s - (a + b)) + (a - x) + (b - y) := by ring
  rw [hId]
  have h1 := le_trans (abs_add_le _ _)
    (add_le_add (le_trans (abs_add_le _ _) (add_le_add hs ha)) hb)
  have h3 : e + e + e = 3 * e := by ring
  rwa [h3] at h1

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
  have hEps10 : (1 / 137438953472 : ℚ) ≤ 1 / 10000000000 := by norm_num
  have m11 := rtu_mulB dyn.g h1.value hgF h1.finite hgB hh1
  have m12 := rtu_mulB dyn.phi h2.value hpF h2.finite hpB hh2
  have s1Pre : |numerical64 (dyn.g.mul (Conversion.widen h1.value)) -
      numerical64 (dyn.phi.mul (Conversion.widen h2.value))| ≤ 6 :=
    le_trans (abs_sub _ _) (le_trans (add_le_add m11.2.2 m12.2.2) (by norm_num))
  have s1 := binary64_sub_finite_error _ _ m11.1 m12.1 (le_trans s1Pre (by norm_num))
  have s1E := le_trans s1.2 hEps10
  have s1B : |numerical64 ((dyn.g.mul (Conversion.widen h1.value)).sub
      (dyn.phi.mul (Conversion.widen h2.value)))| ≤ 7 :=
    le_trans (q_abs_le_of_sub s1E s1Pre) (by norm_num)
  have s1Tot : |numerical64 ((dyn.g.mul (Conversion.widen h1.value)).sub
        (dyn.phi.mul (Conversion.widen h2.value))) -
      (numerical64 dyn.g * numerical32 h1.value - numerical64 dyn.phi * numerical32 h2.value)| ≤
      3 / 10000000000 :=
    le_trans (q_err3_sub s1E m11.2.1 m12.2.1) (by norm_num)
  have m21 := rtu_mulB dyn.g h2.value hgF h2.finite hgB hh2
  have m22 := rtu_mulB dyn.phi h1.value hpF h1.finite hpB hh1
  have s2Pre : |numerical64 (dyn.g.mul (Conversion.widen h2.value)) +
      numerical64 (dyn.phi.mul (Conversion.widen h1.value))| ≤ 6 :=
    le_trans (abs_add_le _ _) (le_trans (add_le_add m21.2.2 m22.2.2) (by norm_num))
  have s2 := binary64_add_finite_error _ _ m21.1 m22.1 (le_trans s2Pre (by norm_num))
  have s2E := le_trans s2.2 hEps10
  have s2B : |numerical64 ((dyn.g.mul (Conversion.widen h2.value)).add
      (dyn.phi.mul (Conversion.widen h1.value)))| ≤ 7 :=
    le_trans (q_abs_le_of_sub s2E s2Pre) (by norm_num)
  have s2Tot : |numerical64 ((dyn.g.mul (Conversion.widen h2.value)).add
        (dyn.phi.mul (Conversion.widen h1.value))) -
      (numerical64 dyn.g * numerical32 h2.value + numerical64 dyn.phi * numerical32 h1.value)| ≤
      3 / 10000000000 :=
    le_trans (q_err3_add s2E m21.2.1 m22.2.1) (by norm_num)
  exact ⟨rtu_add_narrow_err h1 _ (dyn.gamma.mul u1) _ s1.1 s1B s1Tot hgu1F hw1Le,
    rtu_add_narrow_err h2 _ (dyn.gamma.mul u2) _ s2.1 s2B s2Tot hgu2F hw2Le⟩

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
  exact ⟨hN.1, le_trans hTri (le_trans (add_le_add hNR hyErr) (by norm_num))⟩

private theorem realTanh_lin_lower {x v k b : ℚ}
    (hv0 : 0 ≤ v) (hvx : v ≤ x) (hvb : v ≤ b) (hk : k ≤ 1 - b ^ 2 / 3) :
    ((k * v : ℚ) : ℝ) ≤ realTanh (x : ℝ) := by
  have hv0R : (0 : ℝ) ≤ (v : ℝ) := by simpa only [Rat.cast_zero] using q_cast_le hv0
  have hvbR : (v : ℝ) ≤ (b : ℝ) := q_cast_le hvb
  have hSq : (v : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := pow_le_pow_left₀ hv0R hvbR 2
  have hCu : (v : ℝ) ^ 3 ≤ (b : ℝ) ^ 2 * (v : ℝ) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right hSq hv0R
  have hT := realTanh_ge_sub_cube hv0R
  have hM := realTanh_mono (q_cast_le hvx)
  have hK : (k : ℝ) ≤ 1 - (b : ℝ) ^ 2 / 3 := by
    have h := q_cast_le hk
    simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using h
  have hKM := mul_le_mul_of_nonneg_right hK hv0R
  have hEq : (1 - (b : ℝ) ^ 2 / 3) * (v : ℝ) = (v : ℝ) - (b : ℝ) ^ 2 * (v : ℝ) / 3 := by ring
  rw [hEq] at hKM
  rw [Rat.cast_mul]
  exact le_trans hKM
    (le_trans (sub_le_sub_left (div_le_div_of_nonneg_right hCu (by norm_num)) _) (le_trans hT hM))

private theorem q_c_lin_le {c k1 k2 d : ℚ}
    (hk : 0 ≤ k2 - k1) (hcLo : (110 / 1000 : ℚ) ≤ c) (hd : d ≤ (k2 - k1) * (110 / 1000)) :
    k1 * c + d ≤ k2 * c := by
  have h1 := le_trans hd (mul_le_mul_of_nonneg_left hcLo hk)
  have h2 : k1 * c + (k2 - k1) * c = k2 * c := by ring
  exact le_trans (add_le_add le_rfl h1) (le_of_eq h2)

private theorem q_c_lin_ge {c k1 k2 d : ℚ}
    (hk : 0 ≤ k2 - k1) (hcLo : (110 / 1000 : ℚ) ≤ c) (hd : d ≤ (k2 - k1) * (110 / 1000)) :
    k1 * c ≤ k2 * c - d := by
  have h := q_c_lin_le hk hcLo hd
  exact le_sub_iff_add_le.mpr h

private theorem q_lin_shift_le {w x k1 k2 e d : ℚ}
    (hk1 : 0 ≤ k1) (hk : 0 ≤ k2 - k1) (hwx : w ≤ x + e) (hxLo : (1 / 20 : ℚ) ≤ x)
    (hd : k1 * e + d ≤ (k2 - k1) * (1 / 20)) :
    k1 * w + d ≤ k2 * x := by
  have h1 : k1 * w + d ≤ k1 * x + (k1 * e + d) := by
    have h := mul_le_mul_of_nonneg_left hwx hk1
    rw [mul_add] at h
    have hEq : k1 * x + k1 * e + d = k1 * x + (k1 * e + d) := add_assoc _ _ _
    exact le_trans (add_le_add h le_rfl) (le_of_eq hEq)
  have h2 : k1 * x + (k1 * e + d) ≤ k2 * x := by
    have h3 := le_trans hd (mul_le_mul_of_nonneg_left hxLo hk)
    have h4 : k1 * x + (k2 - k1) * x = k2 * x := by ring
    exact le_trans (add_le_add le_rfl h3) (le_of_eq h4)
  exact le_trans h1 h2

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
  have hcNN : (0 : ℚ) ≤ cAbs := le_trans (by norm_num) hcLo
  have hwLo0 : (1 / 20 : ℚ) ≤ wAbs :=
    le_trans (by norm_num)
      (le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hcLo (by norm_num)) _) hwLo)
  have hwNN : 0 ≤ wAbs := le_trans (by norm_num) hwLo0
  have hcPlusNN : 0 ≤ cAbs + 1 / 1000000000 := add_nonneg hcNN (by norm_num)
  have hAWLo : (2799 / 1000 : ℚ) * wAbs ≤ A * wAbs := mul_le_mul_of_nonneg_right hALo hwNN
  have hAWHi : A * wAbs ≤ (2838 / 1000 : ℚ) * wAbs := mul_le_mul_of_nonneg_right hAHi hwNN
  have hBCHi : B * (cAbs + 1 / 1000000000) ≤ (389 / 1000 : ℚ) * (cAbs + 1 / 1000000000) :=
    mul_le_mul_of_nonneg_right hBHi hcPlusNN
  have hx1Lo0 : (1 / 20 : ℚ) ≤ x1 :=
    le_trans (by norm_num) (le_trans (mul_le_mul_of_nonneg_left hcLo (by norm_num)) hX1)
  have hx1NN : 0 ≤ x1 := le_trans (by norm_num) hx1Lo0
  have hT2Lo965 : (((965 / 1000 : ℚ) * x1 : ℚ) : ℝ) ≤ realTanh (x1 : ℝ) :=
    realTanh_lin_lower (b := 322 / 1000) hx1NN le_rfl
      (le_trans hX1Hi (le_trans (mul_le_mul_of_nonneg_left hcHi (by norm_num)) (by norm_num)))
      (by norm_num)
  have hWLeX1 : wAbs ≤ x1 + 1 / 1000000 :=
    neg_add_le_iff_le_add'.mp (le_sub_iff_add_le.mp (abs_le.mp hX1W).1)
  have hy2Lo962 : (962 / 1000 : ℚ) * wAbs ≤ y2 :=
    q_le_of_rtanh_lo hy2 hT2Lo965
      (q_lin_shift_le (by norm_num) (by norm_num) hWLeX1 hx1Lo0 (by norm_num))
  have hy2Lo : (480 / 1000 : ℚ) * cAbs ≤ y2 := by
    have h1 := mul_le_mul_of_nonneg_left hwLo (by norm_num : (0 : ℚ) ≤ 962 / 1000)
    rw [mul_sub, ← mul_assoc] at h1
    exact le_trans (q_c_lin_ge (by norm_num) hcLo (by norm_num)) (le_trans h1 hy2Lo962)
  have hy2Hi : y2 ≤ (1001 / 1000 : ℚ) * cAbs :=
    q_le_of_rtanh_hi hx1NN hy2
      (le_trans (add_le_add hX1Hi le_rfl) (q_c_lin_le (by norm_num) hcLo (by norm_num)))
  have hX3CoreLo : (2799 / 1000 : ℚ) * wAbs - (389 / 1000) * cAbs - 7 / 1000000 ≤ x3 := by
    have h1 := le_trans (sub_le_sub_right (sub_le_sub hAWLo hBCHi) _) hX3Lo
    have h2 : (2799 / 1000 : ℚ) * wAbs - (389 / 1000) * cAbs - 7 / 1000000 ≤
        (2799 / 1000) * wAbs - (389 / 1000) * (cAbs + 1 / 1000000000) - 6 / 1000000 := by
      have hEq : (2799 / 1000 : ℚ) * wAbs - (389 / 1000) * (cAbs + 1 / 1000000000) - 6 / 1000000 =
          (2799 / 1000) * wAbs - (389 / 1000) * cAbs -
            ((389 / 1000) * (1 / 1000000000) + 6 / 1000000) := by ring
      rw [hEq]; exact sub_le_sub_left (by norm_num) _
    exact le_trans h2 h1
  have hX3CoreHi : x3 ≤ (3227 / 1000 : ℚ) * cAbs + 7 / 1000000 := by
    have h1 := le_trans hX3Hi (add_le_add (add_le_add
      (le_trans hAWHi (mul_le_mul_of_nonneg_left hwHi (by norm_num))) hBCHi) le_rfl)
    have h2 : (2838 / 1000 : ℚ) * (cAbs + 1 / 1000000000) +
        (389 / 1000) * (cAbs + 1 / 1000000000) + 6 / 1000000 ≤
        (3227 / 1000) * cAbs + 7 / 1000000 := by
      have hEq : (2838 / 1000 : ℚ) * (cAbs + 1 / 1000000000) +
          (389 / 1000) * (cAbs + 1 / 1000000000) + 6 / 1000000 =
          (3227 / 1000) * cAbs + ((3227 / 1000) * (1 / 1000000000) + 6 / 1000000) := by ring
      rw [hEq]; exact add_le_add le_rfl (by norm_num)
    exact le_trans h1 h2
  have hx3NN : 0 ≤ x3 := by
    have h1 := mul_le_mul_of_nonneg_left hwLo (by norm_num : (0 : ℚ) ≤ 2799 / 1000)
    rw [mul_sub, ← mul_assoc] at h1
    have h2 : (0 : ℚ) ≤ (2799 / 1000) * (1 / 2) * cAbs - (389 / 1000) * cAbs -
        ((2799 / 1000) * (1 / 1000000000) + 7 / 1000000) := by
      have hId : (2799 / 1000 : ℚ) * (1 / 2) * cAbs - (389 / 1000) * cAbs =
          (2021 / 2000) * cAbs := by ring
      rw [hId]
      exact sub_nonneg.mpr (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hcLo (by norm_num)))
    have h3 : (2799 / 1000 : ℚ) * (1 / 2) * cAbs - (389 / 1000) * cAbs -
        ((2799 / 1000) * (1 / 1000000000) + 7 / 1000000) ≤
        (2799 / 1000) * wAbs - (389 / 1000) * cAbs - 7 / 1000000 := by
      have hEq : (2799 / 1000 : ℚ) * (1 / 2) * cAbs - (389 / 1000) * cAbs -
          ((2799 / 1000) * (1 / 1000000000) + 7 / 1000000) =
          ((2799 / 1000) * (1 / 2) * cAbs - (2799 / 1000) * (1 / 1000000000)) -
          (389 / 1000) * cAbs - 7 / 1000000 := by ring
      rw [hEq]; exact sub_le_sub_right (sub_le_sub_right h1 _) _
    exact le_trans h2 (le_trans h3 hX3CoreLo)
  have hy4Hi : y4 ≤ (33 / 10 : ℚ) * cAbs :=
    q_le_of_rtanh_hi hx3NN hy4 (le_trans (add_le_add hX3CoreHi le_rfl)
      (by rw [add_assoc]; exact q_c_lin_le (by norm_num) hcLo (by norm_num)))
  have hy2LeW : y2 ≤ wAbs + 2 / 1000000 :=
    q_le_of_rtanh_hi hx1NN hy2
      (le_trans (add_le_add (sub_le_iff_le_add'.mp (abs_le.mp hX1W).2) le_rfl)
        (by rw [add_assoc]; exact add_le_add le_rfl (by norm_num)))
  have hy4Ge : (184 / 100 : ℚ) * y2 ≤ y4 := by
    by_cases hSplit : wAbs ≤ (75 / 100 : ℚ) * cAbs
    · have hcLe2W : cAbs ≤ 2 * wAbs + 2 / 1000000000 := by
        have h := mul_le_mul_of_nonneg_left hwLo (by norm_num : (0 : ℚ) ≤ 2)
        rw [mul_sub, ← mul_assoc] at h
        have h1 : (2 : ℚ) * (1 / 2) * cAbs - 2 * (1 / 1000000000) = cAbs - 2 / 1000000000 := by ring
        rw [h1] at h; exact sub_le_iff_le_add.mp h
      have hvLe : (201 / 100 : ℚ) * wAbs ≤ x3 := by
        have h1 := mul_le_mul_of_nonneg_left hcLe2W (by norm_num : (0 : ℚ) ≤ 389 / 1000)
        have h2 := le_trans (sub_le_sub_right (sub_le_sub_left h1 _) _) hX3CoreLo
        have h3 : (2799 / 1000 : ℚ) * wAbs - (389 / 1000) * (2 * wAbs + 2 / 1000000000) -
            7 / 1000000 =
            (2021 / 1000) * wAbs - ((389 / 1000) * (2 / 1000000000) + 7 / 1000000) := by
          ring
        rw [h3] at h2
        have h4 : (201 / 100 : ℚ) * wAbs ≤ (2021 / 1000) * wAbs -
            ((389 / 1000) * (2 / 1000000000) + 7 / 1000000) := by
          have hDiff : (11 / 1000 : ℚ) * (1 / 20) ≤ (2021 / 1000 - 201 / 100) * wAbs :=
            mul_le_mul (by norm_num) hwLo0 (by norm_num) (by norm_num)
          have hEq : (201 / 100 : ℚ) * wAbs + (2021 / 1000 - 201 / 100) * wAbs =
              (2021 / 1000) * wAbs := by ring
          exact le_sub_iff_add_le.mpr (le_trans (add_le_add le_rfl
            (le_trans (by norm_num) hDiff)) (le_of_eq hEq))
        exact le_trans h4 h2
      have hTGe := realTanh_lin_lower (mul_nonneg (by norm_num) hwNN) hvLe
        (le_trans (mul_le_mul_of_nonneg_left (le_trans hSplit
          (mul_le_mul_of_nonneg_left hcHi (by norm_num))) (by norm_num)) (by norm_num))
        (by norm_num : (919 / 1000 : ℚ) ≤ 1 - (49 / 100) ^ 2 / 3)
      have hQ : (184 / 100 : ℚ) * y2 + 1 / 1000000 ≤ (919 / 1000) * ((201 / 100) * wAbs) := by
        rw [← mul_assoc]
        exact q_lin_shift_le (by norm_num) (by norm_num) hy2LeW hwLo0 (by norm_num)
      exact q_le_of_rtanh_lo hy4 hTGe hQ
    · have hBig : (75 / 100 : ℚ) * cAbs ≤ wAbs := le_of_not_ge hSplit
      have hcLe43W : cAbs ≤ (4 / 3 : ℚ) * wAbs := by
        have h := mul_le_mul_of_nonneg_left hBig (by norm_num : (0 : ℚ) ≤ 4 / 3)
        rw [← mul_assoc] at h
        simpa only [show (4 / 3 : ℚ) * (75 / 100) = 1 by norm_num, one_mul] using h
      have hvLe : (227 / 100 : ℚ) * wAbs ≤ x3 := by
        have h1 := mul_le_mul_of_nonneg_left hcLe43W (by norm_num : (0 : ℚ) ≤ 389 / 1000)
        have h2 := le_trans (sub_le_sub_right (sub_le_sub_left h1 _) _) hX3CoreLo
        have h3 : (2799 / 1000 : ℚ) * wAbs - (389 / 1000) * ((4 / 3) * wAbs) - 7 / 1000000 =
            (6841 / 3000) * wAbs - 7 / 1000000 := by ring
        rw [h3] at h2
        have h4 : (227 / 100 : ℚ) * wAbs ≤ (6841 / 3000) * wAbs - 7 / 1000000 := by
          have hDiff : (31 / 3000 : ℚ) * (1 / 20) ≤ (6841 / 3000 - 227 / 100) * wAbs :=
            mul_le_mul (by norm_num) hwLo0 (by norm_num) (by norm_num)
          have hEq : (227 / 100 : ℚ) * wAbs + (6841 / 3000 - 227 / 100) * wAbs =
              (6841 / 3000) * wAbs := by ring
          exact le_sub_iff_add_le.mpr (le_trans (add_le_add le_rfl
            (le_trans (by norm_num) hDiff)) (le_of_eq hEq))
        exact le_trans h4 h2
      have hTGe := realTanh_lin_lower (mul_nonneg (by norm_num) hwNN) hvLe
        (le_trans (mul_le_mul_of_nonneg_left (le_trans hwHi (add_le_add hcHi le_rfl))
          (by norm_num)) (by norm_num))
        (by norm_num : (822 / 1000 : ℚ) ≤ 1 - (73 / 100) ^ 2 / 3)
      have hQ : (184 / 100 : ℚ) * y2 + 1 / 1000000 ≤ (822 / 1000) * ((227 / 100) * wAbs) := by
        rw [← mul_assoc]
        exact q_lin_shift_le (by norm_num) (by norm_num) hy2LeW hwLo0 (by norm_num)
      exact q_le_of_rtanh_lo hy4 hTGe hQ
  have hy2NN : 0 ≤ y2 := le_trans (mul_nonneg (by norm_num) hcNN) hy2Lo
  exact ⟨hy2Lo, hy2Hi, hy2Lo962, hy2NN,
    le_trans (mul_nonneg (by norm_num) hy2NN) hy4Ge, hy4Ge, hy4Hi⟩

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
  have hB0 : (0 : ℚ) ≤ B := le_trans (by norm_num) hBLo
  have hSgnAbs : |sgnB * B * wOther| ≤ B * (cAbs + 1 / 1000000000) := by
    rcases hSgn with rfl | rfl <;>
      simp only [one_mul, neg_mul, abs_neg, abs_mul, abs_of_nonneg hB0]
    · exact mul_le_mul_of_nonneg_left hwOLe hB0
    · exact mul_le_mul_of_nonneg_left hwOLe hB0
  have hh1Lo : (499 / 1000 : ℚ) * cAbs ≤ |numerical32 h1.value| := by
    have h := q_abs_ge_of_sub hh1E hwLo; rw [sub_sub] at h
    exact le_trans (q_c_lin_ge (by norm_num) hcLo (by norm_num)) h
  have hh1Hi : |numerical32 h1.value| ≤ (10001 / 10000 : ℚ) * cAbs := by
    have h := q_abs_le_of_sub hh1E hwHi; rw [add_assoc, ← one_mul cAbs] at h
    exact le_trans h (q_c_lin_le (by norm_num) hcLo (by norm_num))
  have hwGe2 : (1 / 1000000 : ℚ) ≤ |w| :=
    le_trans (by norm_num) (le_trans (sub_le_sub_right
      (mul_le_mul_of_nonneg_left hcLo (by norm_num)) _) hwLo)
  rcases le_or_gt 0 w with hwNN | hwNeg
  · have hwAbs : |w| = w := abs_of_nonneg hwNN
    have hh1Pos : 0 ≤ numerical32 h1.value := by
      have h1 : w - 1 / 1000000 ≤ numerical32 h1.value := by
        rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hh1E).1
      rw [hwAbs] at hwGe2; exact le_trans (sub_nonneg.mpr hwGe2) h1
    have hh3Lo : A * |w| - B * (cAbs + 1 / 1000000000) - 6 / 1000000 ≤ numerical32 h3.value := by
      have h1 : A * w + sgnB * B * wOther - 6 / 1000000 ≤ numerical32 h3.value := by
        rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hh3E).1
      rw [hwAbs]
      have h2 := sub_le_sub_right (add_le_add (le_refl (A * w)) (abs_le.mp hSgnAbs).1) (6 / 1000000)
      rw [← sub_eq_add_neg] at h2; exact le_trans h2 h1
    have hh3Hi : numerical32 h3.value ≤ A * |w| + B * (cAbs + 1 / 1000000000) + 6 / 1000000 := by
      rw [hwAbs]
      exact le_trans (sub_le_iff_le_add'.mp (abs_le.mp hh3E).2)
        (add_le_add (add_le_add le_rfl (abs_le.mp hSgnAbs).2) le_rfl)
    have hC := rtu_core_bounds cAbs A B |w| (numerical32 h1.value) (numerical32 h3.value)
      (numerical32 o2) (numerical32 o4) hcLo hcHi hALo hAHi hBHi hwLo hwHi
      (by rwa [abs_of_nonneg hh1Pos] at hh1Lo) (by rwa [abs_of_nonneg hh1Pos] at hh1Hi)
      (by rw [hwAbs]; exact hh1E) hh3Lo hh3Hi hT2.2 hT4.2
    rw [abs_of_nonneg hC.2.2.2.1, abs_of_nonneg hC.2.2.2.2.1]
    exact ⟨hC.1, hC.2.1, hC.2.2.1, mul_nonneg hC.2.2.2.1 hC.2.2.2.2.1,
      hC.2.2.2.2.2.1, hC.2.2.2.2.2.2⟩
  · have hwAbs : |w| = -w := abs_of_neg hwNeg
    have hh1Neg : numerical32 h1.value ≤ 0 := by
      have h1 := sub_le_iff_le_add'.mp (abs_le.mp hh1E).2
      rw [hwAbs] at hwGe2
      exact le_trans h1 (by
        have h := add_le_add (le_refl w) hwGe2; rw [add_neg_cancel] at h; exact h)
    have hh3Lo : A * |w| - B * (cAbs + 1 / 1000000000) - 6 / 1000000 ≤ -numerical32 h3.value := by
      have h1 := neg_le_neg (sub_le_iff_le_add'.mp (abs_le.mp hh3E).2)
      rw [neg_add, neg_add, ← mul_neg, ← hwAbs, ← sub_eq_add_neg, ← sub_eq_add_neg] at h1
      have h2 := sub_le_sub_right (sub_le_sub_left (abs_le.mp hSgnAbs).2 (A * |w|)) (6 / 1000000)
      exact le_trans h2 h1
    have hh3Hi : -numerical32 h3.value ≤ A * |w| + B * (cAbs + 1 / 1000000000) + 6 / 1000000 := by
      have h1 : A * w + sgnB * B * wOther - 6 / 1000000 ≤ numerical32 h3.value := by
        rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hh3E).1
      have h2 := neg_le_neg h1
      rw [neg_sub, sub_eq_add_neg, neg_add, ← mul_neg, ← hwAbs, add_comm (6 / 1000000)] at h2
      have h3 : -(sgnB * B * wOther) ≤ B * (cAbs + 1 / 1000000000) :=
        neg_le.mp (abs_le.mp hSgnAbs).1
      exact le_trans h2 (add_le_add (add_le_add le_rfl h3) le_rfl)
    have hT2' := rtanh_neg_err hT2.2
    have hT4' := rtanh_neg_err hT4.2
    have hC := rtu_core_bounds cAbs A B |w| (-numerical32 h1.value) (-numerical32 h3.value)
      (-numerical32 o2) (-numerical32 o4) hcLo hcHi hALo hAHi hBHi hwLo hwHi
      (by rwa [abs_of_nonpos hh1Neg] at hh1Lo) (by rwa [abs_of_nonpos hh1Neg] at hh1Hi)
      (by rw [hwAbs, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]; exact hh1E)
      hh3Lo hh3Hi hT2' hT4'
    have ho2NP : numerical32 o2 ≤ 0 := neg_nonneg.mp hC.2.2.2.1
    have ho4NP : numerical32 o4 ≤ 0 := neg_nonneg.mp hC.2.2.2.2.1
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
    have huHi2 : |numerical64 (Acorn.DiagonalRtu.dotProduct64 row obs32)| ≤ 2 :=
      le_trans huHi (le_trans (add_le_add hObsB.2.2 le_rfl) (by norm_num))
    exact le_trans (mul_le_mul hGamHi huHi2 (abs_nonneg _) (by norm_num)) (by norm_num)
  have hGM := binary64_mul_finite_error dyn.gamma _ hGamF hDot.1 (le_trans hGamULe (by norm_num))
  have hS : numerical64 dyn.gamma * (1 / 137438953472 : ℚ) ≤ 1 / 10000000000 :=
    le_trans (mul_le_mul_of_nonneg_right hGamHi (by norm_num)) (by norm_num)
  refine ⟨hGM.1, ?_, ?_⟩
  · have hM := mul_le_mul_of_nonneg_left huLo hGamNN
    rw [mul_sub, ← mul_assoc, mul_comm (numerical64 dyn.gamma) (1 / 2 : ℚ), mul_assoc] at hM
    have h1 : (1 / 2 : ℚ) * cAbs - 1 / 10000000000 ≤
        |numerical64 dyn.gamma * numerical64 (Acorn.DiagonalRtu.dotProduct64 row obs32)| := by
      rw [abs_mul, abs_of_pos hGamPos]; exact le_trans (sub_le_sub_left hS _) hM
    have h2 := q_abs_ge_of_sub hGM.2 h1; rw [sub_sub] at h2
    exact le_trans (sub_le_sub_left (by norm_num) _) h2
  · have hM := mul_le_mul_of_nonneg_left huHi hGamNN
    rw [mul_add] at hM
    have h1 : |numerical64 dyn.gamma * numerical64 (Acorn.DiagonalRtu.dotProduct64 row obs32)| ≤
        cAbs + 1 / 10000000000 := by
      rw [abs_mul, abs_of_pos hGamPos]; exact le_trans hM (add_le_add le_rfl hS)
    have h2 := q_abs_le_of_sub hGM.2 h1; rw [add_assoc] at h2
    exact le_trans h2 (add_le_add le_rfl (by norm_num))

private theorem rtu_AB_bounds (g phi : ℚ)
    (hgLo : (938 / 1000 : ℚ) ≤ g) (hgHi : g ≤ 950 / 1000)
    (hpLo : (124 / 1000 : ℚ) ≤ phi) (hpHi : phi ≤ 134 / 1000) :
    let A : ℚ := 1 + g + g ^ 2 - phi ^ 2
    let B : ℚ := phi + 2 * g * phi
    (2799 / 1000 : ℚ) ≤ A ∧ A ≤ 2838 / 1000 ∧
    (356 / 1000 : ℚ) ≤ B ∧ B ≤ 389 / 1000 ∧
    A ^ 2 + B ^ 2 ≤ 821 / 100 := by
  have hg0 : (0 : ℚ) ≤ g := le_trans (by norm_num) hgLo
  have hp0 : (0 : ℚ) ≤ phi := le_trans (by norm_num) hpLo
  have hgSqLo : (938 / 1000 : ℚ) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (by norm_num) hgLo 2
  have hgSqHi : g ^ 2 ≤ (950 / 1000 : ℚ) ^ 2 := pow_le_pow_left₀ hg0 hgHi 2
  have hpSqLo : (124 / 1000 : ℚ) ^ 2 ≤ phi ^ 2 := pow_le_pow_left₀ (by norm_num) hpLo 2
  have hpSqHi : phi ^ 2 ≤ (134 / 1000 : ℚ) ^ 2 := pow_le_pow_left₀ hp0 hpHi 2
  have hgpLo : (938 / 1000 : ℚ) * (124 / 1000) ≤ g * phi :=
    mul_le_mul hgLo hpLo (by norm_num) hg0
  have hgpHi : g * phi ≤ (950 / 1000 : ℚ) * (134 / 1000) :=
    mul_le_mul hgHi hpHi hp0 (by norm_num)
  have hALo : (2799 / 1000 : ℚ) ≤ 1 + g + g ^ 2 - phi ^ 2 :=
    le_trans (by norm_num) (sub_le_sub (add_le_add (add_le_add le_rfl hgLo) hgSqLo) hpSqHi)
  have hAHi : 1 + g + g ^ 2 - phi ^ 2 ≤ 2838 / 1000 :=
    le_trans (sub_le_sub (add_le_add (add_le_add le_rfl hgHi) hgSqHi) hpSqLo) (by norm_num)
  have hBLo : (356 / 1000 : ℚ) ≤ phi + 2 * g * phi := by
    rw [mul_assoc]
    exact le_trans (by norm_num) (add_le_add hpLo (mul_le_mul_of_nonneg_left hgpLo (by norm_num)))
  have hBHi : phi + 2 * g * phi ≤ 389 / 1000 := by
    rw [mul_assoc]
    exact le_trans (add_le_add hpHi (mul_le_mul_of_nonneg_left hgpHi (by norm_num))) (by norm_num)
  have hASq := pow_le_pow_left₀ (le_trans (by norm_num) hALo) hAHi 2
  have hBSq := pow_le_pow_left₀ (le_trans (by norm_num) hBLo) hBHi 2
  exact ⟨hALo, hAHi, hBLo, hBHi, le_trans (add_le_add hASq hBSq) (by norm_num)⟩

private theorem rtu_linProp (gQ x y a b c d e1 e2 e3 : ℚ)
    (hgLo : (938 / 1000 : ℚ) ≤ gQ) (hgHi : gQ ≤ 950 / 1000)
    (h1 : |x - a| ≤ e1) (h2 : |y - b| ≤ e2)
    (h3 : |c - (gQ * x + d * y + e3)| ≤ 1 / 1000000) (hd : |d| ≤ 134 / 1000) :
    |c - (gQ * a + d * b + e3)| ≤ 950 / 1000 * e1 + 134 / 1000 * e2 + 1 / 1000000 := by
  have hDiff : c - (gQ * a + d * b + e3) =
      (c - (gQ * x + d * y + e3)) + gQ * (x - a) + d * (y - b) := by ring
  rw [hDiff]
  have t1 := abs_add_le ((c - (gQ * x + d * y + e3)) + gQ * (x - a)) (d * (y - b))
  have t2 := abs_add_le (c - (gQ * x + d * y + e3)) (gQ * (x - a))
  rw [abs_mul] at t1
  rw [abs_mul, abs_of_nonneg (le_trans (by norm_num) hgLo)] at t2
  have m1 := mul_le_mul hgHi h1 (abs_nonneg _) (by norm_num)
  have m2 := mul_le_mul hd h2 (abs_nonneg _) (by norm_num)
  have hSum := le_trans t1 (add_le_add (le_trans t2 (add_le_add h3 m1)) m2)
  have hRe : (1 / 1000000 : ℚ) + 950 / 1000 * e1 + 134 / 1000 * e2 =
      950 / 1000 * e1 + 134 / 1000 * e2 + 1 / 1000000 := by ring
  rwa [hRe] at hSum

private theorem rtu_sq_of_approx (o u : ℚ) (hU : |u| ≤ 11 / 10)
    (hAbs : |o| ≤ |u| + 7 / 1000000) : o ^ 2 ≤ u ^ 2 + 1 / 10000 := by
  have hSq : |o| ^ 2 ≤ (|u| + 7 / 1000000) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
  rw [sq_abs] at hSq
  have hExp : (|u| + 7 / 1000000) ^ 2 =
      u ^ 2 + ((14 / 1000000) * |u| + 49 / 1000000000000) := by
    rw [add_sq, sq_abs]; ring
  rw [hExp] at hSq
  exact le_trans hSq (add_le_add le_rfl (le_trans
    (add_le_add (mul_le_mul_of_nonneg_left hU (by norm_num)) le_rfl) (by norm_num)))

private theorem rtu_rotSq_bound (A B w1 w2 h31 h32 o1_2 o2_2 o1_4 o2_4 : ℚ)
    (hALo : (2799 / 1000 : ℚ) ≤ A) (hAHi : A ≤ 2838 / 1000)
    (hBLo : (356 / 1000 : ℚ) ≤ B) (hBHi : B ≤ 389 / 1000)
    (hAB2 : A ^ 2 + B ^ 2 ≤ 821 / 100)
    (hw1Lo : (54 / 1000 : ℚ) ≤ |w1|) (hw2Lo : (54 / 1000 : ℚ) ≤ |w2|)
    (hw1Hi : |w1| ≤ 33 / 100) (hw2Hi : |w2| ≤ 33 / 100)
    (h1_3Err : |h31 - (A * w1 - B * w2)| ≤ 6 / 1000000)
    (h2_3Err : |h32 - (A * w2 + B * w1)| ≤ 6 / 1000000)
    (hT1_4 : |(o1_4 : ℝ) - realTanh (h31 : ℝ)| ≤ 1 / 1000000)
    (hT2_4 : |(o2_4 : ℝ) - realTanh (h32 : ℝ)| ≤ 1 / 1000000)
    (hO1Lo : (962 / 1000 : ℚ) * |w1| ≤ |o1_2|)
    (hO2Lo : (962 / 1000 : ℚ) * |w2| ≤ |o2_2|) :
    o1_4 ^ 2 + o2_4 ^ 2 ≤ (905 / 100 : ℚ) * (o1_2 ^ 2 + o2_2 ^ 2) := by
  have hO1LeH := q_abs_le_of_rtanh_err hT1_4
  have hO2LeH := q_abs_le_of_rtanh_err hT2_4
  have hA0 : 0 ≤ A := le_trans (by norm_num) hALo
  have hB0 : 0 ≤ B := le_trans (by norm_num) hBLo
  have hB1 : |A * w1 - B * w2| ≤ 11 / 10 := by
    have t := abs_sub (A * w1) (B * w2)
    rw [abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_nonneg hB0] at t
    exact le_trans t (le_trans (add_le_add (mul_le_mul hAHi hw1Hi (abs_nonneg _) (by norm_num))
      (mul_le_mul hBHi hw2Hi (abs_nonneg _) (by norm_num))) (by norm_num))
  have hB2 : |A * w2 + B * w1| ≤ 11 / 10 := by
    have t := abs_add_le (A * w2) (B * w1)
    rw [abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_nonneg hB0] at t
    exact le_trans t (le_trans (add_le_add (mul_le_mul hAHi hw2Hi (abs_nonneg _) (by norm_num))
      (mul_le_mul hBHi hw1Hi (abs_nonneg _) (by norm_num))) (by norm_num))
  have hH1Sq : o1_4 ^ 2 ≤ (A * w1 - B * w2) ^ 2 + 1 / 10000 :=
    rtu_sq_of_approx o1_4 (A * w1 - B * w2) hB1
      (le_trans hO1LeH (le_trans (add_le_add (q_abs_le_of_sub h1_3Err (le_refl _)) le_rfl)
        (by rw [add_assoc]; exact add_le_add le_rfl (by norm_num))))
  have hH2Sq : o2_4 ^ 2 ≤ (A * w2 + B * w1) ^ 2 + 1 / 10000 :=
    rtu_sq_of_approx o2_4 (A * w2 + B * w1) hB2
      (le_trans hO2LeH (le_trans (add_le_add (q_abs_le_of_sub h2_3Err (le_refl _)) le_rfl)
        (by rw [add_assoc]; exact add_le_add le_rfl (by norm_num))))
  have hRotId : (A * w1 - B * w2) ^ 2 + (A * w2 + B * w1) ^ 2 =
      (A ^ 2 + B ^ 2) * (w1 ^ 2 + w2 ^ 2) := by ring
  have hwSqLo : (1 / 200 : ℚ) ≤ w1 ^ 2 + w2 ^ 2 := by
    have hs1 := pow_le_pow_left₀ (by norm_num) hw1Lo 2
    have hs2 := pow_le_pow_left₀ (by norm_num) hw2Lo 2
    rw [sq_abs] at hs1 hs2
    exact le_trans (by norm_num) (add_le_add hs1 hs2)
  have hProd : (A ^ 2 + B ^ 2) * (w1 ^ 2 + w2 ^ 2) ≤ (821 / 100 : ℚ) * (w1 ^ 2 + w2 ^ 2) :=
    mul_le_mul_of_nonneg_right hAB2 (add_nonneg (sq_nonneg w1) (sq_nonneg w2))
  have hO2Sq1 : (962 / 1000 : ℚ) ^ 2 * w1 ^ 2 ≤ o1_2 ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _)) hO1Lo 2
    rw [mul_pow, sq_abs, sq_abs] at h; exact h
  have hO2Sq2 : (962 / 1000 : ℚ) ^ 2 * w2 ^ 2 ≤ o2_2 ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _)) hO2Lo 2
    rw [mul_pow, sq_abs, sq_abs] at h; exact h
  have hO2Sum : (962 / 1000 : ℚ) ^ 2 * (w1 ^ 2 + w2 ^ 2) ≤ o1_2 ^ 2 + o2_2 ^ 2 := by
    rw [mul_add]; exact add_le_add hO2Sq1 hO2Sq2
  have hSum4 : o1_4 ^ 2 + o2_4 ^ 2 ≤ (821 / 100 : ℚ) * (w1 ^ 2 + w2 ^ 2) + 2 / 10000 := by
    have h := add_le_add hH1Sq hH2Sq
    have hRe : ((A * w1 - B * w2) ^ 2 + 1 / 10000) + ((A * w2 + B * w1) ^ 2 + 1 / 10000) =
        ((A * w1 - B * w2) ^ 2 + (A * w2 + B * w1) ^ 2) + 2 / 10000 := by ring
    rw [hRe, hRotId] at h
    exact le_trans h (add_le_add hProd le_rfl)
  have h2e4 : (2 / 10000 : ℚ) ≤ (4 / 100) * (w1 ^ 2 + w2 ^ 2) :=
    le_trans (by norm_num) (mul_le_mul_of_nonneg_left hwSqLo (by norm_num))
  have h825 : o1_4 ^ 2 + o2_4 ^ 2 ≤ (825 / 100 : ℚ) * (w1 ^ 2 + w2 ^ 2) := by
    have h := le_trans hSum4 (add_le_add le_rfl h2e4)
    have hEq : (821 / 100 : ℚ) * (w1 ^ 2 + w2 ^ 2) + (4 / 100) * (w1 ^ 2 + w2 ^ 2) =
        (825 / 100) * (w1 ^ 2 + w2 ^ 2) := by ring
    rwa [hEq] at h
  have hCoef : (825 / 100 : ℚ) * (w1 ^ 2 + w2 ^ 2) ≤
      (905 / 100) * ((962 / 1000) ^ 2 * (w1 ^ 2 + w2 ^ 2)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (le_trans (by norm_num) hwSqLo)
  exact le_trans h825 (le_trans hCoef (mul_le_mul_of_nonneg_left hO2Sum (by norm_num)))

private theorem rtu_step2_abs_le (gQ phiQ w1 w2 h : ℚ)
    (hgLo : (938 / 1000 : ℚ) ≤ gQ) (hgHi : gQ ≤ 950 / 1000)
    (hpLo : (124 / 1000 : ℚ) ≤ phiQ) (hpHi : phiQ ≤ 134 / 1000)
    (hw1 : |w1| ≤ 33 / 100) (hw2 : |w2| ≤ 33 / 100)
    (hErr : |h - ((1 + gQ) * w1 + phiQ * w2)| ≤ 3 / 1000000 ∨
      |h - ((1 + gQ) * w1 - phiQ * w2)| ≤ 3 / 1000000) : |h| ≤ 2 := by
  have m1 := mul_le_mul (le_trans (add_le_add le_rfl hgHi) (by norm_num) : 1 + gQ ≤ 2)
    hw1 (abs_nonneg _) (by norm_num)
  have m2 := mul_le_mul hpHi hw2 (abs_nonneg _) (by norm_num)
  have h01 : 0 ≤ 1 + gQ := add_nonneg zero_le_one (le_trans (by norm_num) hgLo)
  have h0p : 0 ≤ phiQ := le_trans (by norm_num) hpLo
  have hSum1 : (1 + gQ) * |w1| + phiQ * |w2| ≤ 1 := le_trans (add_le_add m1 m2) (by norm_num)
  rcases hErr with hE | hE
  · have hA : |(1 + gQ) * w1 + phiQ * w2| ≤ 1 := by
      have t := abs_add_le ((1 + gQ) * w1) (phiQ * w2)
      rw [abs_mul, abs_mul, abs_of_nonneg h01, abs_of_nonneg h0p] at t
      exact le_trans t hSum1
    exact le_trans (q_abs_le_of_sub hE hA) (by norm_num)
  · have hA : |(1 + gQ) * w1 - phiQ * w2| ≤ 1 := by
      have t := abs_sub ((1 + gQ) * w1) (phiQ * w2)
      rw [abs_mul, abs_mul, abs_of_nonneg h01, abs_of_nonneg h0p] at t
      exact le_trans t hSum1
    exact le_trans (q_abs_le_of_sub hE hA) (by norm_num)

private theorem rtu_step2_sub_err {gQ phiQ x y w1 w2 z : ℚ}
    (hgLo : (938 / 1000 : ℚ) ≤ gQ) (hgHi : gQ ≤ 950 / 1000) (hPhi : |-phiQ| ≤ 134 / 1000)
    (hx : |x - w1| ≤ 1 / 1000000) (hy : |y - w2| ≤ 1 / 1000000)
    (hz : |z - (gQ * x - phiQ * y + w1)| ≤ 1 / 1000000) :
    |z - ((1 + gQ) * w1 - phiQ * w2)| ≤ 3 / 1000000 := by
  have h := rtu_linProp gQ x y w1 w2 z (-phiQ) (1 / 1000000) (1 / 1000000) w1 hgLo hgHi hx hy
    (by simpa only [neg_mul, ← sub_eq_add_neg] using hz) hPhi
  have hId : gQ * w1 + -phiQ * w2 + w1 = (1 + gQ) * w1 - phiQ * w2 := by ring
  rw [hId] at h; exact le_trans h (by norm_num)

private theorem rtu_step2_add_err {gQ phiQ x y w1 w2 z : ℚ}
    (hgLo : (938 / 1000 : ℚ) ≤ gQ) (hgHi : gQ ≤ 950 / 1000) (hPhi : |phiQ| ≤ 134 / 1000)
    (hx : |x - w2| ≤ 1 / 1000000) (hy : |y - w1| ≤ 1 / 1000000)
    (hz : |z - (gQ * x + phiQ * y + w2)| ≤ 1 / 1000000) :
    |z - ((1 + gQ) * w2 + phiQ * w1)| ≤ 3 / 1000000 := by
  have h := rtu_linProp gQ x y w2 w1 z phiQ (1 / 1000000) (1 / 1000000) w2 hgLo hgHi hx hy hz hPhi
  have hId : gQ * w2 + phiQ * w1 + w2 = (1 + gQ) * w2 + phiQ * w1 := by ring
  rw [hId] at h; exact le_trans h (by norm_num)

private theorem rtu_step3_sub_err {gQ phiQ x y w1 w2 z : ℚ}
    (hgLo : (938 / 1000 : ℚ) ≤ gQ) (hgHi : gQ ≤ 950 / 1000) (hPhi : |-phiQ| ≤ 134 / 1000)
    (hx : |x - ((1 + gQ) * w1 - phiQ * w2)| ≤ 3 / 1000000)
    (hy : |y - ((1 + gQ) * w2 + phiQ * w1)| ≤ 3 / 1000000)
    (hz : |z - (gQ * x - phiQ * y + w1)| ≤ 1 / 1000000) :
    |z - ((1 + gQ + gQ ^ 2 - phiQ ^ 2) * w1 - (phiQ + 2 * gQ * phiQ) * w2)| ≤ 6 / 1000000 := by
  have h := rtu_linProp gQ x y ((1 + gQ) * w1 - phiQ * w2) ((1 + gQ) * w2 + phiQ * w1) z (-phiQ)
    (3 / 1000000) (3 / 1000000) w1 hgLo hgHi hx hy
    (by simpa only [neg_mul, ← sub_eq_add_neg] using hz) hPhi
  have hId : gQ * ((1 + gQ) * w1 - phiQ * w2) + -phiQ * ((1 + gQ) * w2 + phiQ * w1) + w1 =
      (1 + gQ + gQ ^ 2 - phiQ ^ 2) * w1 - (phiQ + 2 * gQ * phiQ) * w2 := by ring
  rw [hId] at h; exact le_trans h (by norm_num)

private theorem rtu_step3_add_err {gQ phiQ x y w1 w2 z : ℚ}
    (hgLo : (938 / 1000 : ℚ) ≤ gQ) (hgHi : gQ ≤ 950 / 1000) (hPhi : |phiQ| ≤ 134 / 1000)
    (hx : |x - ((1 + gQ) * w2 + phiQ * w1)| ≤ 3 / 1000000)
    (hy : |y - ((1 + gQ) * w1 - phiQ * w2)| ≤ 3 / 1000000)
    (hz : |z - (gQ * x + phiQ * y + w2)| ≤ 1 / 1000000) :
    |z - ((1 + gQ + gQ ^ 2 - phiQ ^ 2) * w2 + (phiQ + 2 * gQ * phiQ) * w1)| ≤ 6 / 1000000 := by
  have h := rtu_linProp gQ x y ((1 + gQ) * w2 + phiQ * w1) ((1 + gQ) * w1 - phiQ * w2) z phiQ
    (3 / 1000000) (3 / 1000000) w2 hgLo hgHi hx hy hz hPhi
  have hId : gQ * ((1 + gQ) * w2 + phiQ * w1) + phiQ * ((1 + gQ) * w1 - phiQ * w2) + w2 =
      (1 + gQ + gQ ^ 2 - phiQ ^ 2) * w2 + (phiQ + 2 * gQ * phiQ) * w1 := by ring
  rw [hId] at h; exact le_trans h (by norm_num)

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
  have hcLo : (110 / 1000 : ℚ) ≤ cAbs :=
    le_trans (by norm_num) (mul_le_mul hDyn.2.2.2.2.2.2.2.1 hObsB.2.1 (by norm_num)
      (le_trans (by norm_num) hDyn.2.2.2.2.2.2.2.1))
  have hcHi : cAbs ≤ 321 / 1000 :=
    le_trans (mul_le_mul hDyn.2.2.2.2.2.2.2.2 hObsB.2.2 (abs_nonneg _) (by norm_num)) (by norm_num)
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
    abs_le.mpr ⟨le_trans (by norm_num) hDyn.2.1, le_trans hDyn.2.2.1 (by norm_num)⟩
  have hpB : |numerical64 dyn.phi| ≤ 1 :=
    abs_le.mpr ⟨le_trans (by norm_num) hDyn.2.2.2.2.1, le_trans hDyn.2.2.2.2.2.1 (by norm_num)⟩
  have hcPlusLe : cAbs + 1 / 1000000000 ≤ 33 / 100 :=
    le_trans (add_le_add hcHi le_rfl) (by norm_num)
  have hwAbsLe : |w1| ≤ 33 / 100 ∧ |w2| ≤ 33 / 100 :=
    ⟨le_trans hGU1.2.2 hcPlusLe, le_trans hGU2.2.2 hcPlusLe⟩
  have hw1Le : |w1| ≤ 1 := le_trans hwAbsLe.1 (by norm_num)
  have hw2Le : |w2| ≤ 1 := le_trans hwAbsLe.2 (by norm_num)
  have hLinStep := rtu_linStep_err dyn u1 u2 hDyn.1 hgB hDyn.2.2.2.1 hpB hGU1.1 hw1Le hGU2.1 hw2Le
  have h0_1 : numerical32 h1_0.value = 0 := b32_zero_or_neg_num hh1_0
  have h0_2 : numerical32 h2_0.value = 0 := b32_zero_or_neg_num hh2_0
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
  have h1_1Le : |numerical32 r1.1.1.value| ≤ 2 :=
    le_trans (q_abs_le_of_sub hS1.1 hwAbsLe.1) (by norm_num)
  have h2_1Le : |numerical32 r1.1.2.value| ≤ 2 :=
    le_trans (q_abs_le_of_sub hS1.2 hwAbsLe.2) (by norm_num)
  have hS2 := hLinStep r1.1.1 r1.1.2 h1_1Le h2_1Le
  set gQ : ℚ := numerical64 dyn.g
  set phiQ : ℚ := numerical64 dyn.phi
  have hgLo : (938 / 1000 : ℚ) ≤ gQ := hDyn.2.1
  have hgHi : gQ ≤ 950 / 1000 := hDyn.2.2.1
  have hpLo : (124 / 1000 : ℚ) ≤ phiQ := hDyn.2.2.2.2.1
  have hpHi : phiQ ≤ 134 / 1000 := hDyn.2.2.2.2.2.1
  have hPhiAbs : |phiQ| ≤ 134 / 1000 := by
    rw [abs_of_nonneg (le_trans (by norm_num) hpLo)]; exact hpHi
  have hNegPhiAbs : |-phiQ| ≤ 134 / 1000 := by rw [abs_neg]; exact hPhiAbs
  have h1_2Err := rtu_step2_sub_err hgLo hgHi hNegPhiAbs hS1.1 hS1.2 hS2.1
  have h2_2Err := rtu_step2_add_err hgLo hgHi hPhiAbs hS1.2 hS1.1 hS2.2
  have h1_2Le : |numerical32 r2.1.1.value| ≤ 2 :=
    rtu_step2_abs_le gQ phiQ w1 w2 (numerical32 r2.1.1.value) hgLo hgHi hpLo hpHi
      hwAbsLe.1 hwAbsLe.2 (Or.inr h1_2Err)
  have h2_2Le : |numerical32 r2.1.2.value| ≤ 2 :=
    rtu_step2_abs_le gQ phiQ w2 w1 (numerical32 r2.1.2.value) hgLo hgHi hpLo hpHi
      hwAbsLe.2 hwAbsLe.1 (Or.inl h2_2Err)
  have hS3 := hLinStep r2.1.1 r2.1.2 h1_2Le h2_2Le
  have hAB := rtu_AB_bounds gQ phiQ hgLo hgHi hpLo hpHi
  set A : ℚ := 1 + gQ + gQ ^ 2 - phiQ ^ 2
  set B : ℚ := phiQ + 2 * gQ * phiQ
  have hALo : (2799 / 1000 : ℚ) ≤ A := hAB.1
  have hAHi : A ≤ 2838 / 1000 := hAB.2.1
  have hBLo : (356 / 1000 : ℚ) ≤ B := hAB.2.2.1
  have hBHi : B ≤ 389 / 1000 := hAB.2.2.2.1
  have h1_3Err : |numerical32 r3.1.1.value - (A * w1 - B * w2)| ≤ 6 / 1000000 :=
    rtu_step3_sub_err hgLo hgHi hNegPhiAbs h1_2Err h2_2Err hS3.1
  have h2_3Err : |numerical32 r3.1.2.value - (A * w2 + B * w1)| ≤ 6 / 1000000 :=
    rtu_step3_add_err hgLo hgHi hPhiAbs h2_2Err h1_2Err hS3.2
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
  have hcHalfLo : (54 / 1000 : ℚ) ≤ (1 / 2 : ℚ) * cAbs - 1 / 1000000000 :=
    le_trans (by norm_num) (sub_le_sub_right (mul_le_mul_of_nonneg_left hcLo (by norm_num)) _)
  have hRotSq : numerical32 r3.2.1 ^ 2 + numerical32 r3.2.2 ^ 2 ≤
      (905 / 100 : ℚ) * (numerical32 r1.2.1 ^ 2 + numerical32 r1.2.2 ^ 2) :=
    rtu_rotSq_bound A B w1 w2 (numerical32 r3.1.1.value) (numerical32 r3.1.2.value)
      (numerical32 r1.2.1) (numerical32 r1.2.2) (numerical32 r3.2.1) (numerical32 r3.2.2)
      hALo hAHi hBLo hBHi hAB.2.2.2.2 (le_trans hcHalfLo hGU1.2.1) (le_trans hcHalfLo hGU2.2.1)
      hwAbsLe.1 hwAbsLe.2 h1_3Err h2_3Err hT1_4.2 hT2_4.2 hO1.2.2.1 hO2.2.2.1
  exact ⟨hT1_2.1, hT2_2.1, hT1_4.1, hT2_4.1, hO1.1, hO1.2.1, hO2.1, hO2.2.1, hcLo, hcHi,
    hO1.2.2.2.1, hO2.2.2.2.1, hO1.2.2.2.2.1, hO2.2.2.2.2.1, hO1.2.2.2.2.2, hO2.2.2.2.2.2, hRotSq⟩

end AcornVerif.V2.AgentV2PerceivingFrame2Rtu
