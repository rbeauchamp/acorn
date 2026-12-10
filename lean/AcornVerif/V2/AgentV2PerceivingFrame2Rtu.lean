module

public import AcornVerif.V2.AgentV2PerceivingFrame2Dyn

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Rtu

open Acorn Acorn.Wire Acorn.DiagonalRtu Acorn.V2.Agent AcornVerif.CurrentFloat
  AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.CurrentOperations
  AcornVerif.CurrentRounding AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
  AcornVerif.V2.DiagonalRtu AcornVerif.V2.AgentV2SensitivityFloat
  AcornVerif.V2.AgentV2PerceivingFrame2Dyn

private theorem qle {a b c : ℚ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := le_trans h1 h2
private theorem qadd {a b c d : ℚ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := add_le_add h1 h2
private theorem qaddL {a b : ℚ} (h : a ≤ b) (c : ℚ) : c + a ≤ c + b := add_le_add_right h c
private theorem qaddR {a b : ℚ} (h : a ≤ b) (c : ℚ) : a + c ≤ b + c := add_le_add_left h c
private theorem qsub {a b c d : ℚ} (h1 : a ≤ b) (h2 : c ≤ d) : a - d ≤ b - c := sub_le_sub h1 h2
private theorem qsubL {a b : ℚ} (h : a ≤ b) (c : ℚ) : c - b ≤ c - a := sub_le_sub_left h c
private theorem qsubR {a b : ℚ} (h : a ≤ b) (c : ℚ) : a - c ≤ b - c := sub_le_sub_right h c
private theorem qmull {a b c : ℚ} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  mul_le_mul_of_nonneg_left h hc
private theorem qmulr {a b c : ℚ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc
private theorem qmul {a b c d : ℚ} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d := mul_le_mul h1 h2 hc hb
private theorem qsq {a b : ℚ} (ha : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 :=
  pow_le_pow_left₀ ha h 2
private theorem qabsAdd (a b : ℚ) : |a + b| ≤ |a| + |b| := abs_add_le a b
private theorem qabsSub (a b : ℚ) : |a - b| ≤ |a| + |b| := abs_sub a b
private theorem qabsNN (a : ℚ) : 0 ≤ |a| := abs_nonneg a
private theorem qmulNN {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := mul_nonneg ha hb
private theorem kM :
    (((1 / 137438953472 : ℚ) ≤ 1 / 10000000000 ∧ (2 : ℚ) ≤ 65536) ∧
      ((2 : ℚ) + 1 / 10000000000 ≤ 3 ∧ (7 : ℚ) + 1 ≤ 8)) ∧
    (((8 : ℚ) ≤ 65536 ∧ (8 : ℚ) + 1 / 10000000000 ≤ 9) ∧
      ((9 : ℚ) ≤ 12 ∧ (1 / 1048576 : ℚ) + 1 / 10000000000 + 3 / 10000000000 ≤ 1 / 1000000)) := by
  decide +kernel

private theorem kM2 :
    (((3 : ℚ) + 3 ≤ 6 ∧ (6 : ℚ) ≤ 65536) ∧
      ((6 : ℚ) + 1 / 10000000000 ≤ 7 ∧ 3 * (1 / 10000000000 : ℚ) ≤ 3 / 10000000000)) ∧
    (((1 : ℚ) ≤ 12 ∧ (1 / 1048576 : ℚ) ≤ 96 / 100000000) ∧
      ((96 / 100000000 : ℚ) + 3 / 100000000 ≤ 1 / 1000000 ∧ (1 : ℚ) + (1 + 1) = 3)) := by
  decide +kernel

private theorem kG :
    ((((0 : ℚ) < 3749 / 10000 ∧ (0 : ℚ) ≤ 1 / 1000000) ∧
      ((0 : ℚ) ≤ 1 / 1000000000 ∧ (0 : ℚ) < 3 / 10)) ∧
     (((0 : ℚ) ≤ 1 / 2 ∧ (0 : ℚ) ≤ 3 / 4) ∧ ((77 / 100 : ℚ) ≤ 1 ∧ (1 : ℚ) ≤ 65536))) ∧
    ((((77 / 100 : ℚ) + 1 / 137438953472 ≤ 1 ∧ (0 : ℚ) ≤ 1 / 137438953472) ∧
      ((1 : ℚ) * (1 / 137438953472) ≤ 1 / 10000000000 ∧
        (1 / 10000000000 : ℚ) + 1 / 137438953472 ≤ 1 / 1000000000)) ∧
     (((0 : ℚ) ≤ 92 / 100 ∧ (0 : ℚ) ≤ 13 / 100) ∧
      ((0 : ℚ) ≤ 14 / 1000000 ∧
        (14 / 1000000 : ℚ) * (15 / 10) + 49 / 1000000000000 ≤ 1 / 10000))) := by
  decide +kernel

private theorem kS :
    ((((2 : ℚ) * (7 / 1000000) = 14 / 1000000 ∧
        (7 / 1000000 : ℚ) ^ 2 = 49 / 1000000000000) ∧
      ((6 / 1000000 : ℚ) + 1 / 1000000 ≤ 7 / 1000000 ∧
        (1 / 10000 : ℚ) + 1 / 10000 = 2 / 10000)) ∧
     (((1 : ℚ) + 92 / 100 ≤ 192 / 100 ∧ (0 : ℚ) ≤ 192 / 100) ∧
      ((192 / 100 : ℚ) * (78 / 100) + (13 / 100) * (78 / 100) ≤ 17 / 10 ∧
        (17 / 10 : ℚ) + 3 / 1000000 ≤ 2))) ∧
    ((((92 / 100 : ℚ) * (1 / 1000000) + (13 / 100) * (1 / 1000000) + 1 / 1000000 ≤ 3 / 1000000 ∧
        (92 / 100 : ℚ) * (3 / 1000000) + (13 / 100) * (3 / 1000000) + 1 / 1000000 ≤ 6 / 1000000) ∧
      ((-1 : ℚ) ≤ 0 ∧ (92 / 100 : ℚ) ≤ 1)) ∧
     (((13 / 100 : ℚ) ≤ 1 ∧ (78 / 100 : ℚ) ≤ 1) ∧
      ((78 / 100 : ℚ) + 1 / 1000000 ≤ 2 ∧ (0 : ℚ) ≤ 1 / 1000000000 + 1 / 1000000))) := by
  decide +kernel

private theorem kC :
    ((2 : ℚ) * (1 / 2) = 1 ∧ (2 : ℚ) * (1 / 1000000000) = 2 / 1000000000) ∧
    (((4 / 3 : ℚ) * (3 / 4) = 1 ∧ (0 : ℚ) ≤ 4 / 3) ∧ ((0 : ℚ) ≤ 6 / 1000000 ∧ (0 : ℚ) ≤ 2)) := by
  decide +kernel

private theorem q_cast_le {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) :=
  (Rat.cast_le (K := ℝ)).mpr h

private theorem q_cast_1e6 : ((1 / 1000000 : ℚ) : ℝ) = 1 / 1000000 := by
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]

private theorem q_le_of_rtanh_lo {x y lo mid : ℚ}
    (hy : |(y : ℝ) - realTanh (x : ℝ)| ≤ 1 / 1000000)
    (hT : (mid : ℝ) ≤ realTanh (x : ℝ))
    (hQ : lo + 1 / 1000000 ≤ mid) : lo ≤ y := by
  have h1 : (lo : ℝ) + (1 / 1000000 : ℝ) ≤ (mid : ℝ) := by
    have h := q_cast_le hQ; rw [Rat.cast_add, q_cast_1e6] at h; exact h
  have h3 : -(1 / 1000000 : ℝ) + realTanh (x : ℝ) ≤ (y : ℝ) :=
    le_sub_iff_add_le.mp (abs_le.mp hy).1
  rw [add_comm, ← sub_eq_add_neg] at h3
  exact (Rat.cast_le (K := ℝ)).mp (le_trans (le_sub_iff_add_le.mpr (le_trans h1 hT)) h3)

private theorem q_le_of_rtanh_hi {x y hi : ℚ} (hxNN : 0 ≤ x)
    (hy : |(y : ℝ) - realTanh (x : ℝ)| ≤ 1 / 1000000)
    (hQ : x + 1 / 1000000 ≤ hi) : y ≤ hi := by
  have h1 : (x : ℝ) + (1 / 1000000 : ℝ) ≤ (hi : ℝ) := by
    have h := q_cast_le hQ; rw [Rat.cast_add, q_cast_1e6] at h; exact h
  have hxPos : (0 : ℝ) ≤ (x : ℝ) := by have h := q_cast_le hxNN; rw [Rat.cast_zero] at h; exact h
  have h2 : (y : ℝ) ≤ realTanh (x : ℝ) + (1 / 1000000 : ℝ) :=
    sub_le_iff_le_add'.mp (abs_le.mp hy).2
  exact (Rat.cast_le (K := ℝ)).mp
    (le_trans h2 (le_trans (add_le_add_left (realTanh_le_self hxPos) _) h1))

private theorem rtanh_neg_err {x y : ℚ}
    (h : |(y : ℝ) - realTanh (x : ℝ)| ≤ 1 / 1000000) :
    |((-y : ℚ) : ℝ) - realTanh ((-x : ℚ) : ℝ)| ≤ 1 / 1000000 := by
  rw [Rat.cast_neg, Rat.cast_neg, realTanh_odd, sub_neg_eq_add, add_comm, ← sub_eq_add_neg,
    ← neg_sub, abs_neg]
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
    exact qle (qmul haB hxB (qabsNN _) zero_le_one) (le_of_eq (one_mul 2))
  have hM := binary64_mul_finite_error a (Conversion.widen x) ha (Conversion.widen_finite _ hx)
    (by rw [numerical_widen_exact _ hx]; exact qle hP kM.1.1.2)
  have hE : |numerical64 (a.mul (Conversion.widen x)) - numerical64 a * numerical32 x| ≤
      1 / 10000000000 := by
    have h0 := hM.2; rw [numerical_widen_exact _ hx] at h0
    exact qle h0 kM.1.1.1
  exact ⟨hM.1, hE, qle (q_abs_le_of_sub hE hP) kM.1.2.1⟩

private theorem rtu_add_narrow_err (fb : Acorn.DiagonalRtu.Finite32) (s w : Binary64) (exS : ℚ)
    (hsF : s.Finite) (hsB : |numerical64 s| ≤ 7) (hsE : |numerical64 s - exS| ≤ 3 / 10000000000)
    (hwF : w.Finite) (hwB : |numerical64 w| ≤ 1) :
    |numerical32 (Acorn.DiagonalRtu.Finite32.orFallback fb (Conversion.narrow (s.add w))).value -
      (exS + numerical64 w)| ≤ 1 / 1000000 := by
  have hPre : |numerical64 s + numerical64 w| ≤ 8 :=
    qle (qabsAdd _ _) (qle (qadd hsB hwB) kM.1.2.2)
  have hA := binary64_add_finite_error s w hsF hwF (qle hPre kM.2.1.1)
  have hAE : |numerical64 (s.add w) - (numerical64 s + numerical64 w)| ≤ 1 / 10000000000 :=
    qle hA.2 kM.1.1.1
  have hAB : |numerical64 (s.add w)| ≤ 9 := qle (q_abs_le_of_sub hAE hPre) kM.2.1.2
  have hN := narrow_error_of_abs_le (s.add w) hA.1 (qle hAB kM.2.2.1)
  have hFb : (Acorn.DiagonalRtu.Finite32.orFallback fb (Conversion.narrow (s.add w))).value =
      Conversion.narrow (s.add w) := by
    unfold Acorn.DiagonalRtu.Finite32.orFallback; simp only [hN.1, ↓reduceDIte]
  rw [hFb]
  have h12 := qabsAdd (numerical32 (Conversion.narrow (s.add w)) - numerical64 (s.add w))
    (numerical64 (s.add w) - (numerical64 s + numerical64 w))
  rw [sub_add_sub_cancel] at h12
  have h123 := qabsAdd
    (numerical32 (Conversion.narrow (s.add w)) - (numerical64 s + numerical64 w))
    (numerical64 s - exS)
  have hCancel : (numerical32 (Conversion.narrow (s.add w)) - (numerical64 s + numerical64 w)) +
      (numerical64 s - exS) =
      numerical32 (Conversion.narrow (s.add w)) - (exS + numerical64 w) := by
    rw [add_comm (numerical64 s), ← sub_sub, sub_add_sub_cancel, sub_sub, add_comm (numerical64 w)]
  rw [hCancel] at h123
  exact qle h123 (qle (qadd (qle h12 (qadd hN.2 hAE)) hsE) kM.2.2.2)

private theorem q_three_mul_eq (e : ℚ) : e + (e + e) = 3 * e := by
  have h : (1 : ℚ) * e + ((1 : ℚ) * e + (1 : ℚ) * e) = (1 + (1 + 1)) * e := by
    rw [← add_mul, ← add_mul]
  rw [one_mul, kM2.2.2.2] at h; exact h

private theorem q_err3_sub {s a b x y e : ℚ}
    (hs : |s - (a - b)| ≤ e) (ha : |a - x| ≤ e) (hb : |b - y| ≤ e) :
    |s - (x - y)| ≤ 3 * e := by
  have hTri := qabsAdd (s - (a - b)) ((a - b) - (x - y))
  rw [sub_add_sub_cancel, sub_sub_sub_comm] at hTri
  have h1 := qle hTri (qadd hs (qle (qabsSub _ _) (qadd ha hb)))
  rwa [q_three_mul_eq] at h1

private theorem q_err3_add {s a b x y e : ℚ}
    (hs : |s - (a + b)| ≤ e) (ha : |a - x| ≤ e) (hb : |b - y| ≤ e) :
    |s - (x + y)| ≤ 3 * e := by
  have hTri := qabsAdd (s - (a + b)) ((a + b) - (x + y))
  rw [sub_add_sub_cancel, add_sub_add_comm] at hTri
  have h1 := qle hTri (qadd hs (qle (qabsAdd _ _) (qadd ha hb)))
  rwa [q_three_mul_eq] at h1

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
  intro p1 p2 n1 n2
  have m11 := rtu_mulB dyn.g h1.value hgF h1.finite hgB hh1
  have m12 := rtu_mulB dyn.phi h2.value hpF h2.finite hpB hh2
  have s1Pre : |numerical64 (dyn.g.mul (Conversion.widen h1.value)) -
      numerical64 (dyn.phi.mul (Conversion.widen h2.value))| ≤ 6 :=
    qle (qabsSub _ _) (qle (qadd m11.2.2 m12.2.2) kM2.1.1.1)
  have s1 := binary64_sub_finite_error _ _ m11.1 m12.1 (qle s1Pre kM2.1.1.2)
  have s1E := qle s1.2 kM.1.1.1
  have s1B : |numerical64 ((dyn.g.mul (Conversion.widen h1.value)).sub
      (dyn.phi.mul (Conversion.widen h2.value)))| ≤ 7 :=
    qle (q_abs_le_of_sub s1E s1Pre) kM2.1.2.1
  have s1Tot : |numerical64 ((dyn.g.mul (Conversion.widen h1.value)).sub
        (dyn.phi.mul (Conversion.widen h2.value))) -
      (numerical64 dyn.g * numerical32 h1.value - numerical64 dyn.phi * numerical32 h2.value)| ≤
      3 / 10000000000 :=
    qle (q_err3_sub s1E m11.2.1 m12.2.1) kM2.1.2.2
  have m21 := rtu_mulB dyn.g h2.value hgF h2.finite hgB hh2
  have m22 := rtu_mulB dyn.phi h1.value hpF h1.finite hpB hh1
  have s2Pre : |numerical64 (dyn.g.mul (Conversion.widen h2.value)) +
      numerical64 (dyn.phi.mul (Conversion.widen h1.value))| ≤ 6 :=
    qle (qabsAdd _ _) (qle (qadd m21.2.2 m22.2.2) kM2.1.1.1)
  have s2 := binary64_add_finite_error _ _ m21.1 m22.1 (qle s2Pre kM2.1.1.2)
  have s2E := qle s2.2 kM.1.1.1
  have s2B : |numerical64 ((dyn.g.mul (Conversion.widen h2.value)).add
      (dyn.phi.mul (Conversion.widen h1.value)))| ≤ 7 :=
    qle (q_abs_le_of_sub s2E s2Pre) kM2.1.2.1
  have s2Tot : |numerical64 ((dyn.g.mul (Conversion.widen h2.value)).add
        (dyn.phi.mul (Conversion.widen h1.value))) -
      (numerical64 dyn.g * numerical32 h2.value + numerical64 dyn.phi * numerical32 h1.value)| ≤
      3 / 10000000000 :=
    qle (q_err3_add s2E m21.2.1 m22.2.1) kM2.1.2.2
  exact ⟨rtu_add_narrow_err h1 _ (dyn.gamma.mul u1) _ s1.1 s1B s1Tot hgu1F hw1Le,
    rtu_add_narrow_err h2 _ (dyn.gamma.mul u2) _ s2.1 s2B s2Tot hgu2F hw2Le⟩

private theorem rtu_tanhNarrow_err (h : Acorn.DiagonalRtu.Finite32) :
    let o := Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen h.value))
    o.Finite ∧
      |(numerical32 o : ℝ) - realTanh (numerical32 h.value : ℝ)| ≤ 1 / 1000000 := by
  intro o
  have hW := Conversion.widen_finite h.value h.finite
  have hWN := numerical_widen_exact h.value h.finite
  obtain ⟨hyF, hyLo, hyHi, hyErr⟩ :=
    tanhWide64_finite_bounds_and_error (Conversion.widen h.value) hW
  have hN := narrow_error_of_abs_le _ hyF (qle (abs_le.mpr ⟨hyLo, hyHi⟩) kM2.2.1.1)
  have hNR : |(numerical32 o : ℝ) -
      (numerical64 (PortableTrig.tanhWide64 (Conversion.widen h.value)) : ℝ)| ≤
      96 / 100000000 := by
    have h := q_cast_le (qle hN.2 kM2.2.1.2)
    rwa [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at h
  rw [hWN] at hyErr
  have hTri := abs_add_le
    ((numerical32 o : ℝ) -
      (numerical64 (PortableTrig.tanhWide64 (Conversion.widen h.value)) : ℝ))
    ((numerical64 (PortableTrig.tanhWide64 (Conversion.widen h.value)) : ℝ) -
      realTanh (numerical32 h.value : ℝ))
  rw [sub_add_sub_cancel] at hTri
  have hSum : (96 / 100000000 : ℝ) + 3 / 100000000 ≤ 1 / 1000000 := by
    have h := q_cast_le kM2.2.2.1
    rwa [Rat.cast_add, Rat.cast_div, Rat.cast_div, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_ofNat, Rat.cast_ofNat] at h
  exact ⟨hN.1, le_trans hTri (le_trans (add_le_add hNR hyErr) hSum)⟩

private theorem realTanh_lin_lower_of_cert {x v k b tLo : ℚ}
    (hv0 : 0 ≤ v) (hvx : v ≤ x) (hvb : v ≤ b) (hbPos : 0 < b)
    (hkb : k * b ≤ tLo) (hTLo : (tLo : ℝ) ≤ realTanh (b : ℝ)) :
    ((k * v : ℚ) : ℝ) ≤ realTanh (x : ℝ) := by
  have hv0R : (0 : ℝ) ≤ (v : ℝ) := by simpa only [Rat.cast_zero] using q_cast_le hv0
  have hbPosR : (0 : ℝ) < (b : ℝ) := Rat.cast_pos.mpr hbPos
  have hM := realTanh_mono (q_cast_le hvx)
  rcases eq_or_lt_of_le hv0 with rfl | hvPos
  · rw [mul_zero, Rat.cast_zero]
    exact le_trans (realTanh_nonneg le_rfl) (le_trans (realTanh_mono hv0R) hM)
  · have hvPosR : (0 : ℝ) < (v : ℝ) := Rat.cast_pos.mpr hvPos
    have hc1 : (1 : ℝ) ≤ (b : ℝ) / (v : ℝ) := (one_le_div hvPosR).mpr (q_cast_le hvb)
    have hMul := realTanh_mul_le hc1 hv0R
    rw [div_mul_cancel₀ _ (ne_of_gt hvPosR)] at hMul
    have hKB : (k : ℝ) * (b : ℝ) ≤ (b : ℝ) / (v : ℝ) * realTanh (v : ℝ) :=
      le_trans (by simpa only [Rat.cast_mul] using q_cast_le hkb) (le_trans hTLo hMul)
    have hScaled : (k : ℝ) * (v : ℝ) * (b : ℝ) ≤ realTanh (v : ℝ) * (b : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hKB hv0R
      rw [mul_right_comm (k : ℝ) (b : ℝ) (v : ℝ),
        mul_right_comm ((b : ℝ) / (v : ℝ)) (realTanh (v : ℝ)) (v : ℝ),
        div_mul_cancel₀ _ (ne_of_gt hvPosR), mul_comm (b : ℝ)] at h1
      exact h1
    rw [Rat.cast_mul]
    exact le_trans (le_of_mul_le_mul_right hScaled hbPosR) hM

private theorem realTanh_lin_upper_of_cert {x y obsAbs gEff xMin tHi hi : ℚ}
    (hObsLo : (3749 / 10000 : ℚ) ≤ obsAbs)
    (hxLe : x ≤ gEff * obsAbs) (hgEffNN : 0 ≤ gEff)
    (hxMin : gEff * (3749 / 10000) ≤ xMin)
    (hTHi : realTanh (xMin : ℝ) ≤ (tHi : ℝ))
    (hHiChk : tHi + 1 / 1000000 ≤ hi * (3749 / 10000))
    (hy : |(y : ℝ) - realTanh (x : ℝ)| ≤ 1 / 1000000) :
    y ≤ hi * obsAbs := by
  have hObsLoPos : (0 : ℝ) < ((3749 / 10000 : ℚ) : ℝ) := Rat.cast_pos.mpr kG.1.1.1.1
  have hObsR : ((3749 / 10000 : ℚ) : ℝ) ≤ (obsAbs : ℝ) := q_cast_le hObsLo
  have hc1 : (1 : ℝ) ≤ (obsAbs : ℝ) / ((3749 / 10000 : ℚ) : ℝ) :=
    (one_le_div hObsLoPos).mpr hObsR
  have hBaseNN : (0 : ℝ) ≤ (gEff : ℝ) * ((3749 / 10000 : ℚ) : ℝ) :=
    mul_nonneg (by simpa only [Rat.cast_zero] using q_cast_le hgEffNN) (le_of_lt hObsLoPos)
  have hEq : (obsAbs : ℝ) / ((3749 / 10000 : ℚ) : ℝ) *
      ((gEff : ℝ) * ((3749 / 10000 : ℚ) : ℝ)) = (gEff : ℝ) * (obsAbs : ℝ) := by
    rw [mul_comm (gEff : ℝ), ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hObsLoPos), mul_comm]
  have hT1 : realTanh (x : ℝ) ≤ realTanh ((gEff : ℝ) * (obsAbs : ℝ)) :=
    realTanh_mono (by simpa only [Rat.cast_mul] using q_cast_le hxLe)
  have hT2 : realTanh ((gEff : ℝ) * (obsAbs : ℝ)) ≤
      (obsAbs : ℝ) / ((3749 / 10000 : ℚ) : ℝ) * realTanh (xMin : ℝ) := by
    rw [← hEq]
    exact le_trans (realTanh_mul_le hc1 hBaseNN)
      (mul_le_mul_of_nonneg_left
        (realTanh_mono (by simpa only [Rat.cast_mul] using q_cast_le hxMin))
        (le_trans zero_le_one hc1))
  have hT3 : realTanh (x : ℝ) ≤ (obsAbs : ℝ) / ((3749 / 10000 : ℚ) : ℝ) * (tHi : ℝ) :=
    le_trans (le_trans hT1 hT2) (mul_le_mul_of_nonneg_left hTHi (le_trans zero_le_one hc1))
  have hY : (y : ℝ) ≤ realTanh (x : ℝ) + 1 / 1000000 :=
    sub_le_iff_le_add'.mp (abs_le.mp hy).2
  have hEpsScale : (1 / 1000000 : ℝ) ≤
      (obsAbs : ℝ) / ((3749 / 10000 : ℚ) : ℝ) * (1 / 1000000 : ℝ) := by
    have hE6NN : (0 : ℝ) ≤ 1 / 1000000 := by
      have h := q_cast_le kG.1.1.1.2; rwa [Rat.cast_zero, q_cast_1e6] at h
    have h := mul_le_mul_of_nonneg_right hc1 hE6NN
    rwa [one_mul] at h
  have hSum : (y : ℝ) ≤
      (obsAbs : ℝ) / ((3749 / 10000 : ℚ) : ℝ) * ((tHi : ℝ) + 1 / 1000000) := by
    rw [mul_add]
    exact le_trans hY (add_le_add hT3 hEpsScale)
  have hChkR : (tHi : ℝ) + 1 / 1000000 ≤ (hi : ℝ) * ((3749 / 10000 : ℚ) : ℝ) := by
    have h := q_cast_le hHiChk
    rwa [Rat.cast_add, Rat.cast_mul, q_cast_1e6] at h
  have hFin : (y : ℝ) ≤ (hi : ℝ) * (obsAbs : ℝ) := by
    have hM := mul_le_mul_of_nonneg_left hChkR (le_trans zero_le_one hc1)
    have hEq2 : (obsAbs : ℝ) / ((3749 / 10000 : ℚ) : ℝ) *
        ((hi : ℝ) * ((3749 / 10000 : ℚ) : ℝ)) = (hi : ℝ) * (obsAbs : ℝ) := by
      rw [mul_comm (hi : ℝ), ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hObsLoPos), mul_comm]
    exact le_trans hSum (hEq2 ▸ hM)
  exact (Rat.cast_le (K := ℝ)).mp (by rwa [Rat.cast_mul])

private theorem realTanh_ratio_lower_of_cert {x1 x3 c xMax tCLo tXHi rat : ℚ}
    (hx1NN : 0 ≤ x1) (hx1Le : x1 ≤ xMax) (hc1 : 1 ≤ c) (hx3Ge : c * x1 ≤ x3)
    (htCLo : (tCLo : ℝ) ≤ realTanh (((c * xMax : ℚ) : ℝ)))
    (htXHi : realTanh (xMax : ℝ) ≤ (tXHi : ℝ)) (htXHiPos : 0 < tXHi)
    (hRat : rat * tXHi ≤ tCLo) :
    (rat : ℝ) * realTanh (x1 : ℝ) ≤ realTanh (x3 : ℝ) := by
  have hx1R : (0 : ℝ) ≤ (x1 : ℝ) := by simpa only [Rat.cast_zero] using q_cast_le hx1NN
  have hc1R : (1 : ℝ) ≤ (c : ℝ) := by simpa only [Rat.cast_one] using q_cast_le hc1
  have hAnti := realTanh_ratio_antitone hc1R hx1R (q_cast_le hx1Le)
  have hT1NN : 0 ≤ realTanh (x1 : ℝ) := realTanh_nonneg hx1R
  have hTxMaxPos : 0 < (tXHi : ℝ) := Rat.cast_pos.mpr htXHiPos
  have hCxNN : (0 : ℝ) ≤ (c : ℝ) * (x1 : ℝ) := mul_nonneg (le_trans zero_le_one hc1R) hx1R
  have hTCxNN : 0 ≤ realTanh ((c : ℝ) * (x1 : ℝ)) := realTanh_nonneg hCxNN
  have h1 : (rat : ℝ) * (tXHi : ℝ) * realTanh (x1 : ℝ) ≤
      realTanh ((c : ℝ) * (x1 : ℝ)) * (tXHi : ℝ) := by
    have hA : (rat : ℝ) * (tXHi : ℝ) ≤ realTanh ((c : ℝ) * (xMax : ℝ)) := by
      have h := q_cast_le hRat; rw [Rat.cast_mul] at h
      rw [Rat.cast_mul] at htCLo
      exact le_trans h htCLo
    exact le_trans (mul_le_mul_of_nonneg_right hA hT1NN)
      (le_trans hAnti (mul_le_mul_of_nonneg_left htXHi hTCxNN))
  have h2 : (rat : ℝ) * realTanh (x1 : ℝ) ≤ realTanh ((c : ℝ) * (x1 : ℝ)) := by
    rw [mul_right_comm (rat : ℝ) (tXHi : ℝ) (realTanh (x1 : ℝ))] at h1
    exact le_of_mul_le_mul_right h1 hTxMaxPos
  exact le_trans h2 (realTanh_mono (by simpa only [Rat.cast_mul] using q_cast_le hx3Ge))

structure RtuUnitSpec where
  aLo : ℚ
  aHi : ℚ
  bLo : ℚ
  bHi : ℚ
  ab2Hi : ℚ
  cLo : ℚ
  cHi : ℚ
  wMin : ℚ
  x1Min : ℚ
  xMax : ℚ
  pXMax : ℚ
  tXMaxLo : ℚ
  kLo : ℚ
  kwLo : ℚ
  xLoMax : ℚ
  pXLoMax : ℚ
  tXLoMaxLo : ℚ
  kLo2 : ℚ
  lo2 : ℚ
  gamEff : ℚ
  xHiMin : ℚ
  q1Hi : ℚ
  q4Hi : ℚ
  q8Hi : ℚ
  tXHiMinHi : ℚ
  hi2 : ℚ
  gam4Eff : ℚ
  x4Min : ℚ
  q1X4 : ℚ
  q4X4 : ℚ
  q8X4 : ℚ
  tX4MinHi : ℚ
  hi4 : ℚ
  c1 : ℚ
  x1Max1 : ℚ
  pC1 : ℚ
  tC1Lo : ℚ
  q1X1 : ℚ
  q4X1 : ℚ
  q8X1 : ℚ
  tX1Hi : ℚ
  rat1 : ℚ
  c2 : ℚ
  x1Max2 : ℚ
  pC2 : ℚ
  tC2Lo : ℚ
  q1X2 : ℚ
  q4X2 : ℚ
  q8X2 : ℚ
  tX2Hi : ℚ
  rat2 : ℚ
  ratMin : ℚ
  y2Min : ℚ
  mr : ℚ
  wSqLo : ℚ
  epsRot : ℚ
  rot : ℚ

def v2RtuUnitSpec : Fin 8 → RtuUnitSpec
  | ⟨0, _⟩ =>
      ⟨10111 / 10000, 2529 / 2500, 7 / 5000, 17 / 10000, 128 / 125,
       937 / 2500, 77 / 100, 1873 / 10000, 117 / 625, 7701 / 10000,
       10787 / 5000, 3231 / 5000, 8391 / 10000, 8389 / 10000,
       77 / 200, 146953 / 100000, 3669 / 10000, 9529 / 10000, 4763 / 10000,
       10001 / 10000, 3 / 8, 4771 / 5000, 829 / 1000, 17181 / 25000,
       717 / 2000, 9563 / 10000, 5067 / 5000, 19 / 50,
       95361 / 100000, 16539 / 20000, 2137 / 3125, 907 / 2500, 121 / 125,
       403 / 400, 361 / 625, 178887 / 100000, 2619 / 5000,
       46517 / 50000, 37457 / 50000, 56121 / 100000, 521 / 1000, 10053 / 10000,
       10087 / 10000, 7701 / 10000, 10859 / 5000, 6501 / 10000,
       45411 / 50000, 68039 / 100000, 46293 / 100000, 6471 / 10000, 5023 / 5000,
       5023 / 5000, 357 / 2000, 251 / 250, 701 / 10000, 3 / 1000, 73 / 50⟩
  | ⟨1, _⟩ =>
      ⟨2673 / 2500, 107 / 100, 49 / 5000, 21 / 2000, 573 / 500,
       187 / 500, 1921 / 2500, 1869 / 10000, 467 / 2500, 1537 / 2000,
       215397 / 100000, 6453 / 10000, 2099 / 2500, 4197 / 5000,
       1921 / 5000, 36709 / 25000, 3663 / 10000, 4767 / 5000, 951 / 2000,
       499 / 500, 1871 / 5000, 9543 / 10000, 16587 / 20000, 34391 / 50000,
       3577 / 10000, 4771 / 5000, 10783 / 10000, 4043 / 10000,
       95071 / 100000, 40847 / 50000, 66739 / 100000, 3837 / 10000, 128 / 125,
       131 / 125, 1441 / 2500, 1143 / 625, 1349 / 2500,
       11631 / 12500, 74959 / 100000, 14047 / 25000, 5201 / 10000, 5187 / 5000,
       211 / 200, 1537 / 2000, 112313 / 50000, 6691 / 10000,
       2271 / 2500, 68093 / 100000, 23183 / 50000, 3231 / 5000, 5177 / 5000,
       5177 / 5000, 891 / 5000, 207 / 200, 349 / 5000, 3 / 1000, 41 / 25⟩
  | ⟨2, _⟩ =>
      ⟨2451 / 2000, 1227 / 1000, 351 / 10000, 23 / 625, 1507 / 1000,
       1839 / 5000, 7557 / 10000, 919 / 5000, 1837 / 10000, 3779 / 5000,
       26587 / 12500, 6379 / 10000, 211 / 250, 4219 / 5000,
       3779 / 10000, 72957 / 50000, 451 / 1250, 9547 / 10000, 1171 / 2500,
       1963 / 2000, 46 / 125, 5969 / 6250, 10399 / 12500, 69209 / 100000,
       3523 / 10000, 4699 / 5000, 3101 / 2500, 4651 / 10000,
       94351 / 100000, 79247 / 100000, 157 / 250, 543 / 1250, 1159 / 1000,
       11517 / 10000, 1417 / 2500, 191977 / 100000, 5731 / 10000,
       2329 / 2500, 75321 / 100000, 14183 / 25000, 5131 / 10000, 11169 / 10000,
       11763 / 10000, 3779 / 5000, 242739 / 100000, 3549 / 5000,
       11373 / 12500, 34263 / 50000, 23479 / 50000, 6387 / 10000, 11113 / 10000,
       11113 / 10000, 439 / 2500, 1111 / 1000, 27 / 400, 3 / 1000, 213 / 100⟩
  | ⟨3, _⟩ =>
      ⟨3369 / 2500, 2699 / 2000, 569 / 10000, 297 / 5000, 73 / 40,
       1801 / 5000, 37 / 50, 9 / 50, 1799 / 10000, 7401 / 10000,
       209403 / 100000, 1257 / 2000, 2123 / 2500, 849 / 1000,
       37 / 100, 144767 / 100000, 3539 / 10000, 2391 / 2500, 2297 / 5000,
       9611 / 10000, 901 / 2500, 47797 / 50000, 41753 / 50000, 17433 / 25000,
       3457 / 10000, 4611 / 5000, 677 / 500, 5077 / 10000,
       1877 / 2000, 77577 / 100000, 60181 / 100000, 4683 / 10000, 5 / 4,
       6143 / 5000, 5551 / 10000, 197643 / 100000, 5923 / 10000,
       5831 / 6250, 37881 / 50000, 28699 / 50000, 1261 / 2500, 5871 / 5000,
       6341 / 5000, 7401 / 10000, 127461 / 50000, 1833 / 2500,
       91163 / 100000, 69067 / 100000, 23851 / 50000, 6293 / 10000, 11651 / 10000,
       11651 / 10000, 861 / 5000, 291 / 250, 81 / 1250, 1 / 250, 127 / 50⟩
  | ⟨4, _⟩ =>
      ⟨73 / 40, 18297 / 10000, 301 / 2000, 1569 / 10000, 3373 / 1000,
       1571 / 5000, 6457 / 10000, 157 / 1000, 1569 / 10000, 3229 / 5000,
       95323 / 50000, 1421 / 2500, 8801 / 10000, 8799 / 10000,
       3227 / 10000, 69041 / 50000, 3119 / 10000, 1933 / 2000, 81 / 200,
       4193 / 5000, 393 / 1250, 48073 / 50000, 21363 / 25000, 3651 / 5000,
       609 / 2000, 8123 / 10000, 8329 / 5000, 3123 / 5000,
       92489 / 100000, 36587 / 50000, 6693 / 12500, 693 / 1250, 1479 / 1000,
       1511 / 1000, 4843 / 10000, 103839 / 50000, 1247 / 2000,
       753 / 800, 78491 / 100000, 7701 / 12500, 2249 / 5000, 13861 / 10000,
       4039 / 2500, 3229 / 5000, 35329 / 12500, 3887 / 5000,
       23061 / 25000, 36201 / 50000, 2621 / 5000, 5689 / 10000, 854 / 625,
       854 / 625, 759 / 5000, 683 / 500, 123 / 2500, 1 / 200, 437 / 100⟩
  | ⟨5, _⟩ =>
      ⟨429 / 200, 10761 / 5000, 109 / 500, 2271 / 10000, 1171 / 250,
       169 / 625, 5559 / 10000, 1351 / 10000, 27 / 200, 139 / 250,
       174319 / 100000, 5047 / 10000, 9077 / 10000, 363 / 400,
       1389 / 5000, 6601 / 5000, 677 / 2500, 2437 / 2500, 879 / 2500,
       361 / 500, 2707 / 10000, 3021 / 3125, 87337 / 100000, 76277 / 100000,
       661 / 2500, 7053 / 10000, 17177 / 10000, 161 / 250,
       18453 / 20000, 18117 / 25000, 13129 / 25000, 5677 / 10000, 303 / 200,
       8453 / 5000, 417 / 1000, 25277 / 12500, 607 / 1000,
       2373 / 2500, 10147 / 12500, 13179 / 20000, 789 / 2000, 7693 / 5000,
       921 / 500, 139 / 250, 277347 / 100000, 7699 / 10000,
       18657 / 20000, 37863 / 50000, 1792 / 3125, 5051 / 10000, 7621 / 5000,
       7621 / 5000, 659 / 5000, 381 / 250, 73 / 2000, 3 / 500, 57 / 10⟩
  | ⟨6, _⟩ =>
      ⟨4813 / 2000, 24147 / 10000, 1373 / 5000, 1431 / 5000, 5913 / 1000,
       281 / 1250, 4623 / 10000, 1123 / 10000, 561 / 5000, 289 / 625,
       9923 / 6250, 4319 / 10000, 467 / 500, 4669 / 5000,
       2309 / 10000, 31493 / 25000, 567 / 2500, 4911 / 5000, 589 / 2000,
       1501 / 2500, 2251 / 10000, 3889 / 4000, 89353 / 100000, 79839 / 100000,
       443 / 2000, 5909 / 10000, 8107 / 5000, 6079 / 10000,
       46341 / 50000, 73787 / 100000, 10889 / 20000, 1357 / 2500, 181 / 125,
       18339 / 10000, 867 / 2500, 188793 / 100000, 2809 / 5000,
       95757 / 100000, 84077 / 100000, 70689 / 100000, 3337 / 10000, 3367 / 2000,
       20247 / 10000, 289 / 625, 10173 / 4000, 7321 / 10000,
       94383 / 100000, 15871 / 20000, 15743 / 25000, 2161 / 5000, 8469 / 5000,
       3367 / 2000, 69 / 625, 1683 / 1000, 63 / 2500, 1 / 125, 34 / 5⟩
  | ⟨7, _⟩ =>
      ⟨1704 / 625, 1711 / 625, 691 / 2000, 3601 / 10000, 61 / 8,
       91 / 625, 1501 / 5000, 727 / 10000, 363 / 5000, 3003 / 10000,
       8439 / 6250, 583 / 2000, 4853 / 5000, 1213 / 1250,
       187 / 1250, 14517 / 12500, 371 / 2500, 9919 / 10000, 963 / 5000,
       3899 / 10000, 731 / 5000, 98189 / 100000, 1859 / 2000, 86397 / 100000,
       363 / 2500, 1937 / 5000, 3019 / 2500, 283 / 625,
       94497 / 100000, 79739 / 100000, 63583 / 100000, 4243 / 10000, 283 / 250,
       20059 / 10000, 563 / 2500, 31417 / 20000, 529 / 1250,
       12153 / 12500, 89349 / 100000, 9979 / 12500, 277 / 1250, 19097 / 10000,
       22459 / 10000, 3003 / 10000, 196163 / 100000, 2937 / 5000,
       19263 / 20000, 43027 / 50000, 18513 / 25000, 2917 / 10000, 20137 / 10000,
       19097 / 10000, 361 / 5000, 1909 / 1000, 21 / 2000, 1 / 50, 203 / 25⟩

private abbrev tanhLoP (u p1 lo : ℚ) : Prop :=
  (0 ≤ u ∧ 1 ≤ p1) ∧
  (p1 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 ∧ 1 + lo ≤ p1 ^ 2 * (1 - lo))

private abbrev tanhHiP (u q1 q4 q8 hi : ℚ) : Prop :=
  ((0 ≤ u ∧ 0 ≤ q1) ∧ (0 ≤ q4 ∧ 0 ≤ q8)) ∧
  ((q1 ≤ 1 - u / 8 + (u / 8) ^ 2 / 2 - (u / 8) ^ 3 / 6 ∧ q4 ≤ q1 ^ 4) ∧
   (q8 ≤ q4 ^ 2 ∧ 1 - q8 ^ 2 ≤ hi * (1 + q8 ^ 2)))

private theorem tanhLoP_sound {u p1 lo : ℚ} (h : tanhLoP u p1 lo) :
    (lo : ℝ) ≤ realTanh (u : ℝ) :=
  realTanh_val_ge_cert h.1.1 h.1.2 h.2.1 h.2.2

private theorem tanhHiP_sound {u q1 q4 q8 hi : ℚ} (h : tanhHiP u q1 q4 q8 hi) :
    realTanh (u : ℝ) ≤ (hi : ℝ) :=
  realTanh_val_le_cert h.1.1.1 h.1.1.2 h.1.2.1 h.1.2.2 h.2.1.1 h.2.1.2 h.2.2.1 h.2.2.2

private abbrev rtuSpec1 (c : UnitDynCert) (sp : RtuUnitSpec) : Prop :=
  (((0 ≤ c.gLo ∧ c.gHi ≤ 92 / 100) ∧ (0 ≤ c.phiLo ∧ c.phiHi ≤ 13 / 100)) ∧
   ((3 / 10 ≤ c.gamLo ∧ c.gamHi ≤ 1) ∧
    (sp.aLo ≤ 1 + c.gLo + c.gLo ^ 2 - c.phiHi ^ 2 ∧
     1 + c.gHi + c.gHi ^ 2 - c.phiLo ^ 2 ≤ sp.aHi))) ∧
  (((0 ≤ sp.aLo ∧ sp.bLo ≤ c.phiLo + 2 * c.gLo * c.phiLo) ∧
    (c.phiHi + 2 * c.gHi * c.phiHi ≤ sp.bHi ∧ 0 ≤ sp.bLo)) ∧
   ((sp.aHi ^ 2 + sp.bHi ^ 2 ≤ sp.ab2Hi ∧ sp.cLo ≤ c.gamLo * (3749 / 10000)) ∧
    (c.gamHi * (77 / 100) ≤ sp.cHi ∧ sp.cHi + 1 / 1000000000 ≤ 78 / 100)))

private abbrev rtuSpec2 (c : UnitDynCert) (sp : RtuUnitSpec) : Prop :=
  (((0 < sp.wMin ∧ sp.wMin ≤ (1 / 2) * sp.cLo - 1 / 1000000000) ∧
    (0 < sp.x1Min ∧ sp.x1Min + 1 / 1000000 ≤ sp.wMin)) ∧
   ((sp.cHi + 1 / 1000000000 + 1 / 1000000 ≤ sp.xMax ∧ 0 < sp.xMax) ∧
    (sp.kLo * sp.xMax ≤ sp.tXMaxLo ∧ 0 ≤ sp.kLo))) ∧
  (((0 < sp.kwLo ∧ sp.kwLo ≤ sp.kLo) ∧
    (sp.kLo * (1 / 1000000) + 1 / 1000000 ≤ (sp.kLo - sp.kwLo) * sp.wMin ∧
     (1 / 2) * c.gamLo * (77 / 100) ≤ sp.xLoMax)) ∧
   ((0 < sp.xLoMax ∧ sp.kLo2 * sp.xLoMax ≤ sp.tXLoMaxLo) ∧
    (0 ≤ sp.kLo2 ∧
     sp.lo2 * (3749 / 10000) + sp.kLo2 * (1 / 1000000000 + 1 / 1000000) + 1 / 1000000 ≤
       sp.kLo2 * ((1 / 2) * c.gamLo) * (3749 / 10000))))

private abbrev rtuSpec3 (c : UnitDynCert) (sp : RtuUnitSpec) : Prop :=
  (((0 < sp.lo2 ∧
     c.gamHi * (3749 / 10000) + 1 / 1000000000 + 1 / 1000000 ≤ sp.gamEff * (3749 / 10000)) ∧
    (0 ≤ sp.gamEff ∧ sp.gamEff * (3749 / 10000) ≤ sp.xHiMin)) ∧
   ((sp.tXHiMinHi + 1 / 1000000 ≤ sp.hi2 * (3749 / 10000) ∧
     (sp.aHi + sp.bHi) * (sp.cHi + 1 / 1000000000) ≤ 15 / 10) ∧
    ((sp.aHi + sp.bHi) * c.gamHi * (3749 / 10000) + (sp.aHi + sp.bHi) * (1 / 1000000000) +
       6 / 1000000 ≤ sp.gam4Eff * (3749 / 10000) ∧
     0 ≤ sp.gam4Eff))) ∧
  (((sp.gam4Eff * (3749 / 10000) ≤ sp.x4Min ∧
     sp.tX4MinHi + 1 / 1000000 ≤ sp.hi4 * (3749 / 10000)) ∧
    (1 ≤ sp.c1 ∧ sp.c1 ≤ sp.aLo - 2 * sp.bHi)) ∧
   (((sp.aLo - 2 * sp.bHi) * (1 / 1000000) + sp.bHi * (2 / 1000000000) +
       sp.bHi * (1 / 1000000000) + 6 / 1000000 ≤ (sp.aLo - 2 * sp.bHi - sp.c1) * sp.x1Min ∧
     (3 / 4) * sp.cHi + 1 / 1000000 ≤ sp.x1Max1) ∧
    (sp.rat1 * sp.tX1Hi ≤ sp.tC1Lo ∧ 0 < sp.tX1Hi)))

private abbrev rtuSpec4 (sp : RtuUnitSpec) : Prop :=
  ((((1 ≤ sp.c2 ∧ sp.c2 ≤ sp.aLo - (4 / 3) * sp.bHi) ∧
     ((sp.aLo - (4 / 3) * sp.bHi) * (1 / 1000000) + sp.bHi * (1 / 1000000000) + 6 / 1000000 ≤
        (sp.aLo - (4 / 3) * sp.bHi - sp.c2) * sp.x1Min ∧
      sp.cHi + 1 / 1000000000 + 1 / 1000000 ≤ sp.x1Max2)) ∧
    ((sp.rat2 * sp.tX2Hi ≤ sp.tC2Lo ∧ 0 < sp.tX2Hi) ∧
     (sp.ratMin ≤ sp.rat1 ∧ sp.ratMin ≤ sp.rat2))) ∧
   (((0 ≤ sp.ratMin ∧ sp.y2Min ≤ sp.lo2 * (3749 / 10000)) ∧
     (0 < sp.y2Min ∧ 0 < sp.mr)) ∧
    ((sp.mr ≤ sp.ratMin ∧
      (sp.ratMin + 1) * (1 / 1000000) ≤ (sp.ratMin - sp.mr) * sp.y2Min) ∧
     (0 < sp.wSqLo ∧ sp.wSqLo ≤ 2 * sp.wMin ^ 2)))) ∧
  (2 / 10000 ≤ sp.epsRot * sp.wSqLo ∧ (0 ≤ sp.epsRot ∧ sp.ab2Hi + sp.epsRot ≤ sp.rot * sp.kwLo ^ 2))

private abbrev rtuSpecT (sp : RtuUnitSpec) : Prop :=
  ((tanhLoP sp.xMax sp.pXMax sp.tXMaxLo ∧ tanhLoP sp.xLoMax sp.pXLoMax sp.tXLoMaxLo) ∧
   (tanhHiP sp.xHiMin sp.q1Hi sp.q4Hi sp.q8Hi sp.tXHiMinHi ∧
    tanhHiP sp.x4Min sp.q1X4 sp.q4X4 sp.q8X4 sp.tX4MinHi)) ∧
  ((tanhLoP (sp.c1 * sp.x1Max1) sp.pC1 sp.tC1Lo ∧
    tanhHiP sp.x1Max1 sp.q1X1 sp.q4X1 sp.q8X1 sp.tX1Hi) ∧
   (tanhLoP (sp.c2 * sp.x1Max2) sp.pC2 sp.tC2Lo ∧
    tanhHiP sp.x1Max2 sp.q1X2 sp.q4X2 sp.q8X2 sp.tX2Hi))

private theorem v2RtuSpec1_ok : ∀ u : Fin 8, rtuSpec1 (v2UnitDynCert u) (v2RtuUnitSpec u) := by
  decide +kernel

private theorem v2RtuSpec2_ok : ∀ u : Fin 8, rtuSpec2 (v2UnitDynCert u) (v2RtuUnitSpec u) := by
  decide +kernel

private theorem v2RtuSpec3_ok : ∀ u : Fin 8, rtuSpec3 (v2UnitDynCert u) (v2RtuUnitSpec u) := by
  decide +kernel

private theorem v2RtuSpec4_ok : ∀ u : Fin 8, rtuSpec4 (v2RtuUnitSpec u) := by
  decide +kernel

private theorem v2RtuSpecT_ok : ∀ u : Fin 8, rtuSpecT (v2RtuUnitSpec u) := by
  decide +kernel

private theorem q_scale_add_le {a b x0 x e : ℚ}
    (hx0Pos : 0 < x0) (hx : x0 ≤ x) (he : 0 ≤ e)
    (hChk : a * x0 + e ≤ b * x0) : a * x + e ≤ b * x := by
  have hDiff : 0 ≤ b - a :=
    nonneg_of_mul_nonneg_left
      (by rw [sub_mul, sub_nonneg]; exact qle (le_add_of_nonneg_right he) hChk) hx0Pos
  have hM : b * x0 - a * x0 ≤ b * x - a * x := by
    rw [← sub_mul, ← sub_mul]; exact qmull hx hDiff
  exact le_sub_iff_add_le'.mp (qle (le_sub_iff_add_le'.mpr hChk) hM)

private theorem q_lin_margin {a b x0 x e : ℚ}
    (hx : x0 ≤ x) (hab : b ≤ a) (hChk : e ≤ (a - b) * x0) :
    b * x + e ≤ a * x := by
  have h1 : e ≤ a * x - b * x := by
    rw [← sub_mul]; exact qle hChk (qmull hx (sub_nonneg.mpr hab))
  exact le_sub_iff_add_le'.mp h1

private theorem q_x3_ratio_step {aLo bHi cCoef x1Min x1 wAbs cAbs x3 k errC : ℚ}
    (hBHiNN : 0 ≤ bHi) (hcGe1 : 1 ≤ cCoef) (hcLe : cCoef ≤ aLo - k * bHi)
    (hx1MinLe : x1Min ≤ x1) (hx1LeW : x1 ≤ wAbs + 1 / 1000000)
    (hcLeW : cAbs ≤ k * wAbs + errC)
    (hCore : aLo * wAbs - bHi * (cAbs + 1 / 1000000000) - 6 / 1000000 ≤ x3)
    (hErrChk : (aLo - k * bHi) * (1 / 1000000) + bHi * errC +
      bHi * (1 / 1000000000) + 6 / 1000000 ≤ (aLo - k * bHi - cCoef) * x1Min) :
    cCoef * x1 ≤ x3 := by
  have h1 : bHi * (cAbs + 1 / 1000000000) ≤
      bHi * (k * wAbs) + bHi * errC + bHi * (1 / 1000000000) := by
    have h := qmull (qaddR hcLeW (1 / 1000000000)) hBHiNN
    rw [mul_add bHi (k * wAbs + errC), mul_add bHi (k * wAbs)] at h
    exact h
  have h2 : (aLo - k * bHi) * wAbs -
      (bHi * errC + bHi * (1 / 1000000000) + 6 / 1000000) ≤ x3 := by
    have hSub := qsubR (qsubL h1 (aLo * wAbs)) (6 / 1000000)
    have hEq : aLo * wAbs - (bHi * (k * wAbs) + bHi * errC + bHi * (1 / 1000000000)) -
        6 / 1000000 =
        (aLo - k * bHi) * wAbs - (bHi * errC + bHi * (1 / 1000000000) + 6 / 1000000) := by
      rw [sub_mul, ← mul_assoc bHi k wAbs, mul_comm bHi k, sub_add_eq_sub_sub, sub_add_eq_sub_sub,
        sub_sub, sub_sub, add_assoc]
    exact qle (hEq ▸ hSub) hCore
  have hPos : 0 ≤ aLo - k * bHi := qle (qle zero_le_one hcGe1) hcLe
  have h3 : (aLo - k * bHi) * x1 - (aLo - k * bHi) * (1 / 1000000) ≤
      (aLo - k * bHi) * wAbs := by
    have h := qmull (sub_le_iff_le_add.mpr hx1LeW) hPos
    rwa [mul_sub] at h
  have h4 := q_lin_margin hx1MinLe hcLe hErrChk
  have hComb : cCoef * x1 ≤ (aLo - k * bHi) * wAbs -
      (bHi * errC + bHi * (1 / 1000000000) + 6 / 1000000) := by
    refine le_sub_iff_add_le.mpr ?_
    have hStep : cCoef * x1 + (bHi * errC + bHi * (1 / 1000000000) + 6 / 1000000) +
        (aLo - k * bHi) * (1 / 1000000) ≤ (aLo - k * bHi) * x1 := by
      have hEq : cCoef * x1 + (bHi * errC + bHi * (1 / 1000000000) + 6 / 1000000) +
          (aLo - k * bHi) * (1 / 1000000) =
          cCoef * x1 + ((aLo - k * bHi) * (1 / 1000000) + bHi * errC +
            bHi * (1 / 1000000000) + 6 / 1000000) := by
        rw [add_assoc (cCoef * x1),
          add_comm (bHi * errC + bHi * (1 / 1000000000) + 6 / 1000000),
          ← add_assoc ((aLo - k * bHi) * _), ← add_assoc ((aLo - k * bHi) * _)]
      exact hEq ▸ h4
    exact qle (le_sub_iff_add_le.mpr hStep) h3
  exact qle hComb h2

private theorem rtu_core_bounds_spec (c : UnitDynCert) (sp : RtuUnitSpec)
    (h1 : rtuSpec1 c sp) (h2 : rtuSpec2 c sp) (h3 : rtuSpec3 c sp)
    (h4 : rtuSpec4 sp) (qT : rtuSpecT sp)
    (obsAbs cAbs A B wAbs x1 x3 y2 y4 : ℚ)
    (hObsLo : (3749 / 10000 : ℚ) ≤ obsAbs) (hObsHi : obsAbs ≤ 77 / 100)
    (hcGamLo : c.gamLo * obsAbs ≤ cAbs) (hcGamHi : cAbs ≤ c.gamHi * obsAbs)
    (hALo : sp.aLo ≤ A) (hAHi : A ≤ sp.aHi) (hBLo : sp.bLo ≤ B) (hBHi : B ≤ sp.bHi)
    (hwLo : (1 / 2 : ℚ) * cAbs - 1 / 1000000000 ≤ wAbs)
    (hwHi : wAbs ≤ cAbs + 1 / 1000000000)
    (hX1W : |x1 - wAbs| ≤ 1 / 1000000)
    (hX3Lo : A * wAbs - B * (cAbs + 1 / 1000000000) - 6 / 1000000 ≤ x3)
    (hX3Hi : x3 ≤ A * wAbs + B * (cAbs + 1 / 1000000000) + 6 / 1000000)
    (hy2 : |(y2 : ℝ) - realTanh (x1 : ℝ)| ≤ 1 / 1000000)
    (hy4 : |(y4 : ℝ) - realTanh (x3 : ℝ)| ≤ 1 / 1000000) :
    sp.lo2 * obsAbs ≤ y2 ∧ y2 ≤ sp.hi2 * obsAbs ∧
    sp.kwLo * wAbs ≤ y2 ∧ 0 ≤ y2 ∧ 0 ≤ y4 ∧
    sp.mr * y2 ≤ y4 ∧ y4 ≤ sp.hi4 * obsAbs := by
  have q1 := h1.1; have q2 := h1.2; have q3 := h2.1; have q4 := h2.2
  have q5 := h3.1; have q6 := h3.2; have q7 := h4.1.1; have q8 := h4.1.2
  have hObsPos : (0 : ℚ) < obsAbs := lt_of_lt_of_le kG.1.1.1.1 hObsLo
  have hObsNN : 0 ≤ obsAbs := le_of_lt hObsPos
  have hGamLoNN : 0 ≤ c.gamLo := qle (le_of_lt kG.1.1.2.2) q1.2.1.1
  have hGamHiNN : 0 ≤ c.gamHi :=
    nonneg_of_mul_nonneg_left (qle (qmulNN hGamLoNN hObsNN) (qle hcGamLo hcGamHi)) hObsPos
  have hBHiNN : 0 ≤ sp.bHi := qle q2.1.2.2 (qle hBLo hBHi)
  have hcLo : sp.cLo ≤ cAbs := qle q2.2.1.2 (qle (qmull hObsLo hGamLoNN) hcGamLo)
  have hcHi : cAbs ≤ sp.cHi := qle hcGamHi (qle (qmull hObsHi hGamHiNN) q2.2.2.1)
  have hcNN : 0 ≤ cAbs := qle (qmulNN hGamLoNN hObsNN) hcGamLo
  have hwMinLe : sp.wMin ≤ wAbs :=
    qle q3.1.1.2 (qle (qsubR (qmull hcLo kG.1.2.1.1) _) hwLo)
  have hwNN : 0 ≤ wAbs := qle (le_of_lt q3.1.1.1) hwMinLe
  have hx1MinLe : sp.x1Min ≤ x1 := by
    have h1 : wAbs - 1 / 1000000 ≤ x1 := by
      rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hX1W).1
    exact qle (le_sub_iff_add_le.mpr (qle q3.1.2.2 hwMinLe)) h1
  have hx1NN : 0 ≤ x1 := qle (le_of_lt q3.1.2.1) hx1MinLe
  have hWLeX1 : wAbs ≤ x1 + 1 / 1000000 :=
    neg_add_le_iff_le_add'.mp (le_sub_iff_add_le.mp (abs_le.mp hX1W).1)
  have hx1LeW : x1 ≤ wAbs + 1 / 1000000 := sub_le_iff_le_add'.mp (abs_le.mp hX1W).2
  have hx1LeMax : x1 ≤ sp.xMax :=
    qle hx1LeW (qle (qaddR (qle hwHi (qaddR hcHi _)) _) q3.2.1.1)
  have hT2LoK : ((sp.kLo * x1 : ℚ) : ℝ) ≤ realTanh (x1 : ℝ) :=
    realTanh_lin_lower_of_cert hx1NN le_rfl hx1LeMax q3.2.1.2 q3.2.2.1
      (tanhLoP_sound qT.1.1.1)
  have hy2LoW : sp.kwLo * wAbs ≤ y2 := by
    refine q_le_of_rtanh_lo hy2 hT2LoK ?_
    have h1 : sp.kLo * wAbs ≤ sp.kLo * x1 + sp.kLo * (1 / 1000000) := by
      have h := qmull hWLeX1 q3.2.2.2; rwa [mul_add] at h
    have h2 := q_lin_margin hwMinLe q4.1.1.2 q4.1.2.1
    have h3 : sp.kwLo * wAbs + 1 / 1000000 + sp.kLo * (1 / 1000000) ≤
        sp.kLo * x1 + sp.kLo * (1 / 1000000) := by
      rw [add_right_comm, add_assoc]; exact qle h2 h1
    exact le_of_add_le_add_right h3
  have hy2LoObs : sp.lo2 * obsAbs ≤ y2 := by
    let v : ℚ := (1 / 2) * c.gamLo * obsAbs - (1 / 1000000000 + 1 / 1000000)
    have hvLeX1 : v ≤ x1 := by
      have h1 : (1 / 2 : ℚ) * c.gamLo * obsAbs - 1 / 1000000000 ≤ wAbs := by
        have h := qmull hcGamLo kG.1.2.1.1; rw [← mul_assoc] at h
        exact qle (qsubR h _) hwLo
      have h2 : wAbs - 1 / 1000000 ≤ x1 := by
        rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hX1W).1
      dsimp only [v]; rw [← sub_sub]; exact qle (qsubR h1 _) h2
    have hPosTerm : (0 : ℚ) ≤ sp.kLo2 * (1 / 1000000000 + 1 / 1000000) + 1 / 1000000 :=
      add_nonneg (mul_nonneg q4.2.2.1 kS.2.2.2.2) kG.1.1.1.2
    have h1 : sp.lo2 * obsAbs + (sp.kLo2 * (1 / 1000000000 + 1 / 1000000) + 1 / 1000000) ≤
        sp.kLo2 * ((1 / 2) * c.gamLo) * obsAbs := by
      have hChk : sp.lo2 * (3749 / 10000) +
          (sp.kLo2 * (1 / 1000000000 + 1 / 1000000) + 1 / 1000000) ≤
          sp.kLo2 * ((1 / 2) * c.gamLo) * (3749 / 10000) := by rw [← add_assoc]; exact q4.2.2.2
      exact q_scale_add_le kG.1.1.1.1 hObsLo hPosTerm hChk
    have h1V : sp.lo2 * obsAbs + 1 / 1000000 ≤ sp.kLo2 * v := by
      dsimp only [v]
      rw [mul_sub, ← mul_assoc, le_sub_iff_add_le, add_right_comm, add_assoc]; exact h1
    have hvNN : 0 ≤ v := by
      have hv0 : 0 < sp.kLo2 * v :=
        lt_of_lt_of_le (add_pos_of_pos_of_nonneg (mul_pos q5.1.1.1 hObsPos) kG.1.1.1.2) h1V
      by_cases hk2 : sp.kLo2 = 0
      · rw [hk2, zero_mul] at hv0; exact absurd hv0 (lt_irrefl 0)
      · exact nonneg_of_mul_nonneg_right (le_of_lt hv0) (lt_of_le_of_ne q4.2.2.1 (Ne.symm hk2))
    have hvLeMax : v ≤ sp.xLoMax := by
      have h1' : (1 / 2 : ℚ) * c.gamLo * obsAbs ≤ (1 / 2) * c.gamLo * (77 / 100) :=
        qmull hObsHi (qmulNN kG.1.2.1.1 hGamLoNN)
      exact qle (sub_le_self _ kS.2.2.2.2) (qle h1' q4.1.2.2)
    exact q_le_of_rtanh_lo hy2
      (realTanh_lin_lower_of_cert hvNN hvLeX1 hvLeMax q4.2.1.1 q4.2.1.2
        (tanhLoP_sound qT.1.1.2)) h1V
  have hy2HiObs : y2 ≤ sp.hi2 * obsAbs := by
    have hx1LeEff : x1 ≤ sp.gamEff * obsAbs := by
      have h1 : x1 ≤ c.gamHi * obsAbs + (1 / 1000000000 + 1 / 1000000) := by
        rw [← add_assoc]; exact qle hx1LeW (qaddR (qle hwHi (qaddR hcGamHi _)) _)
      have hChk : c.gamHi * (3749 / 10000) + (1 / 1000000000 + 1 / 1000000) ≤
          sp.gamEff * (3749 / 10000) := by rw [← add_assoc]; exact q5.1.1.2
      exact qle h1 (q_scale_add_le kG.1.1.1.1 hObsLo kS.2.2.2.2 hChk)
    exact realTanh_lin_upper_of_cert hObsLo hx1LeEff q5.1.2.1 q5.1.2.2
      (tanhHiP_sound qT.1.2.1) q5.2.1.1 hy2
  have hcPlusNN : 0 ≤ cAbs + 1 / 1000000000 := add_nonneg hcNN kG.1.1.2.1
  have hAWLo : sp.aLo * wAbs ≤ A * wAbs := qmulr hALo hwNN
  have hAWHi : A * wAbs ≤ sp.aHi * wAbs := qmulr hAHi hwNN
  have hBCHi : B * (cAbs + 1 / 1000000000) ≤ sp.bHi * (cAbs + 1 / 1000000000) :=
    qmulr hBHi hcPlusNN
  have hX3CoreLo : sp.aLo * wAbs - sp.bHi * (cAbs + 1 / 1000000000) - 6 / 1000000 ≤ x3 :=
    qle (qsubR (qsub hAWLo hBCHi) _) hX3Lo
  have hX3CoreHi : x3 ≤ (sp.aHi + sp.bHi) * (cAbs + 1 / 1000000000) + 6 / 1000000 := by
    have h1 := qle hX3Hi
      (qaddR (qadd (qle hAWHi (qmull hwHi (qle q2.1.1.1 (qle hALo hAHi)))) hBCHi) _)
    rwa [← add_mul] at h1
  have hTanhRatio : (sp.ratMin : ℝ) * realTanh (x1 : ℝ) ≤ realTanh (x3 : ℝ) := by
    have hx1R0 : (0 : ℝ) ≤ (x1 : ℝ) := Rat.cast_nonneg.mpr hx1NN
    have hTx1NN : 0 ≤ realTanh (x1 : ℝ) := realTanh_nonneg hx1R0
    by_cases hSplit : wAbs ≤ (3 / 4 : ℚ) * cAbs
    · have hcLe2W : cAbs ≤ 2 * wAbs + 2 / 1000000000 := by
        have h := qmull (sub_le_iff_le_add.mp hwLo) kC.2.2.2
        rwa [← mul_assoc, kC.1.1, one_mul, mul_add, kC.1.2] at h
      have hx3Ge :=
        q_x3_ratio_step hBHiNN q6.1.2.1 q6.1.2.2 hx1MinLe hx1LeW hcLe2W hX3CoreLo q6.2.1.1
      have hx1Le1 : x1 ≤ sp.x1Max1 :=
        qle hx1LeW (qle (qaddR (qle hSplit (qmull hcHi kG.1.2.1.2)) _) q6.2.1.2)
      exact le_trans (mul_le_mul_of_nonneg_right (q_cast_le q7.2.2.1) hTx1NN)
        (realTanh_ratio_lower_of_cert hx1NN hx1Le1 q6.1.2.1 hx3Ge
          (tanhLoP_sound qT.2.1.1) (tanhHiP_sound qT.2.1.2) q6.2.2.2 q6.2.2.1)
    · have hcLe43W : cAbs ≤ (4 / 3 : ℚ) * wAbs + 0 := by
        have h := qmull (le_of_not_ge hSplit) kC.2.1.2
        rwa [← mul_assoc, kC.2.1.1, one_mul, ← add_zero ((4 / 3 : ℚ) * wAbs)] at h
      have hx3Ge := q_x3_ratio_step hBHiNN q7.1.1.1 q7.1.1.2 hx1MinLe hx1LeW hcLe43W hX3CoreLo
        (by rw [mul_zero, add_zero]; exact q7.1.2.1)
      have hx1Le2 : x1 ≤ sp.x1Max2 :=
        qle hx1LeW (qle (qaddR (qle hwHi (qaddR hcHi _)) _) q7.1.2.2)
      exact le_trans (mul_le_mul_of_nonneg_right (q_cast_le q7.2.2.2) hTx1NN)
        (realTanh_ratio_lower_of_cert hx1NN hx1Le2 q7.1.1.1 hx3Ge
          (tanhLoP_sound qT.2.2.1) (tanhHiP_sound qT.2.2.2) q7.2.1.2 q7.2.1.1)
  have hy4HiObs : y4 ≤ sp.hi4 * obsAbs := by
    have hx3LeEff : x3 ≤ sp.gam4Eff * obsAbs := by
      have hABNN : 0 ≤ sp.aHi + sp.bHi := add_nonneg (qle q2.1.1.1 (qle hALo hAHi)) hBHiNN
      have h1 : x3 ≤ (sp.aHi + sp.bHi) * c.gamHi * obsAbs +
          ((sp.aHi + sp.bHi) * (1 / 1000000000) + 6 / 1000000) := by
        have hM : (sp.aHi + sp.bHi) * cAbs ≤ (sp.aHi + sp.bHi) * c.gamHi * obsAbs := by
          rw [mul_assoc]; exact qmull hcGamHi hABNN
        rw [mul_add, add_assoc] at hX3CoreHi; exact qle hX3CoreHi (qaddR hM _)
      have hPosTerm : (0 : ℚ) ≤ (sp.aHi + sp.bHi) * (1 / 1000000000) + 6 / 1000000 :=
        add_nonneg (mul_nonneg hABNN kG.1.1.2.1) kC.2.2.1
      have hChk : (sp.aHi + sp.bHi) * c.gamHi * (3749 / 10000) +
          ((sp.aHi + sp.bHi) * (1 / 1000000000) + 6 / 1000000) ≤
          sp.gam4Eff * (3749 / 10000) := by rw [← add_assoc]; exact q5.2.2.1
      exact qle h1 (q_scale_add_le kG.1.1.1.1 hObsLo hPosTerm hChk)
    exact realTanh_lin_upper_of_cert hObsLo hx3LeEff q5.2.2.2 q6.1.1.1
      (tanhHiP_sound qT.1.2.2) q6.1.1.2 hy4
  have hy2MinLe : sp.y2Min ≤ y2 :=
    qle q8.1.1.2 (qle (qmull hObsLo (le_of_lt q5.1.1.1)) hy2LoObs)
  have hy2NN : 0 ≤ y2 := qle (le_of_lt q8.1.2.1) hy2MinLe
  have hy4Ge : sp.mr * y2 ≤ y4 := by
    have hY2Sub : (y2 : ℝ) - 1 / 1000000 ≤ realTanh (x1 : ℝ) :=
      sub_le_comm.mp (abs_le.mp hy2).2
    have hY4Sub : realTanh (x3 : ℝ) - 1 / 1000000 ≤ (y4 : ℝ) := by
      rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hy4).1
    have hR : (sp.ratMin : ℝ) * ((y2 : ℝ) - 1 / 1000000) - 1 / 1000000 ≤ (y4 : ℝ) :=
      le_trans (sub_le_sub_right (le_trans (mul_le_mul_of_nonneg_left hY2Sub
        (Rat.cast_nonneg.mpr q8.1.1.1)) hTanhRatio) _) hY4Sub
    have hQ : sp.mr * y2 ≤ sp.ratMin * (y2 - 1 / 1000000) - 1 / 1000000 := by
      have hM := q_lin_margin hy2MinLe q8.2.1.1 q8.2.1.2
      rw [mul_sub, sub_sub, ← add_one_mul]; exact le_sub_iff_add_le.mpr hM
    exact (Rat.cast_le (K := ℝ)).mp (by
      have hQR := q_cast_le hQ
      rw [Rat.cast_mul, Rat.cast_sub, Rat.cast_mul, Rat.cast_sub, q_cast_1e6] at hQR
      rw [Rat.cast_mul]; exact le_trans hQR hR)
  exact ⟨hy2LoObs, hy2HiObs, hy2LoW, hy2NN, qmulNN (le_of_lt q8.1.2.2) hy2NN |>.trans hy4Ge,
    hy4Ge, hy4HiObs⟩

private theorem rtu_out_bounds_spec (c : UnitDynCert) (sp : RtuUnitSpec)
    (h1 : rtuSpec1 c sp) (h2 : rtuSpec2 c sp) (h3 : rtuSpec3 c sp)
    (h4 : rtuSpec4 sp) (qT : rtuSpecT sp)
    (obsAbs cAbs A B w wOther : ℚ) (hf1 hf3 : Acorn.DiagonalRtu.Finite32)
    (sgnB : ℚ) (hSgn : sgnB = 1 ∨ sgnB = -1)
    (hObsLo : (3749 / 10000 : ℚ) ≤ obsAbs) (hObsHi : obsAbs ≤ 77 / 100)
    (hcGamLo : c.gamLo * obsAbs ≤ cAbs) (hcGamHi : cAbs ≤ c.gamHi * obsAbs)
    (hALo : sp.aLo ≤ A) (hAHi : A ≤ sp.aHi)
    (hBLo : sp.bLo ≤ B) (hBHi : B ≤ sp.bHi)
    (hwLo : (1 / 2 : ℚ) * cAbs - 1 / 1000000000 ≤ |w|)
    (hwHi : |w| ≤ cAbs + 1 / 1000000000) (hwOLe : |wOther| ≤ cAbs + 1 / 1000000000)
    (hh1E : |numerical32 hf1.value - w| ≤ 1 / 1000000)
    (hh3E : |numerical32 hf3.value - (A * w + sgnB * B * wOther)| ≤ 6 / 1000000) :
    let o2 := Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen hf1.value))
    let o4 := Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen hf3.value))
    sp.lo2 * obsAbs ≤ |numerical32 o2| ∧
    |numerical32 o2| ≤ sp.hi2 * obsAbs ∧
    sp.kwLo * |w| ≤ |numerical32 o2| ∧
    0 ≤ numerical32 o2 * numerical32 o4 ∧
    sp.mr * |numerical32 o2| ≤ |numerical32 o4| ∧
    |numerical32 o4| ≤ sp.hi4 * obsAbs := by
  intro o2 o4
  have hT2 := rtu_tanhNarrow_err hf1; have hT4 := rtu_tanhNarrow_err hf3
  have hB0 : (0 : ℚ) ≤ B := qle h1.2.1.2.2 hBLo
  have hSgnAbs : |sgnB * B * wOther| ≤ B * (cAbs + 1 / 1000000000) := by
    rcases hSgn with rfl | rfl
    · rw [one_mul, abs_mul, abs_of_nonneg hB0]; exact qmull hwOLe hB0
    · rw [neg_mul, one_mul, neg_mul, abs_neg, abs_mul, abs_of_nonneg hB0]; exact qmull hwOLe hB0
  rcases le_or_gt 0 w with hwNN | hwNeg
  · have hwAbs : |w| = w := abs_of_nonneg hwNN
    have hh3Lo : A * |w| - B * (cAbs + 1 / 1000000000) - 6 / 1000000 ≤ numerical32 hf3.value := by
      have ha : A * w + sgnB * B * wOther - 6 / 1000000 ≤ numerical32 hf3.value := by
        rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hh3E).1
      rw [hwAbs]
      have hb := qsubR (qaddL (abs_le.mp hSgnAbs).1 (A * w)) (6 / 1000000)
      rw [← sub_eq_add_neg] at hb; exact qle hb ha
    have hh3Hi : numerical32 hf3.value ≤ A * |w| + B * (cAbs + 1 / 1000000000) + 6 / 1000000 := by
      rw [hwAbs]
      exact qle (sub_le_iff_le_add'.mp (abs_le.mp hh3E).2)
        (qaddR (qaddL (abs_le.mp hSgnAbs).2 _) _)
    have hC := rtu_core_bounds_spec c sp h1 h2 h3 h4 qT obsAbs cAbs A B |w|
      (numerical32 hf1.value) (numerical32 hf3.value) (numerical32 o2) (numerical32 o4)
      hObsLo hObsHi hcGamLo hcGamHi hALo hAHi hBLo hBHi hwLo hwHi
      (by rw [hwAbs]; exact hh1E) hh3Lo hh3Hi hT2.2 hT4.2
    rw [abs_of_nonneg hC.2.2.2.1, abs_of_nonneg hC.2.2.2.2.1]
    exact ⟨hC.1, hC.2.1, hC.2.2.1, qmulNN hC.2.2.2.1 hC.2.2.2.2.1,
      hC.2.2.2.2.2.1, hC.2.2.2.2.2.2⟩
  · have hwAbs : |w| = -w := abs_of_neg hwNeg
    have hh3Lo : A * |w| - B * (cAbs + 1 / 1000000000) - 6 / 1000000 ≤ -numerical32 hf3.value := by
      have ha := neg_le_neg (sub_le_iff_le_add'.mp (abs_le.mp hh3E).2)
      rw [neg_add, neg_add, ← mul_neg, ← hwAbs, ← sub_eq_add_neg, ← sub_eq_add_neg] at ha
      exact qle (qsubR (qsubL (abs_le.mp hSgnAbs).2 (A * |w|)) (6 / 1000000)) ha
    have hh3Hi : -numerical32 hf3.value ≤ A * |w| + B * (cAbs + 1 / 1000000000) + 6 / 1000000 := by
      have ha : A * w + sgnB * B * wOther - 6 / 1000000 ≤ numerical32 hf3.value := by
        rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hh3E).1
      have hb := neg_le_neg ha
      rw [neg_sub, sub_eq_add_neg, neg_add, ← mul_neg, ← hwAbs, add_comm (6 / 1000000)] at hb
      have hc : -(sgnB * B * wOther) ≤ B * (cAbs + 1 / 1000000000) :=
        neg_le.mp (abs_le.mp hSgnAbs).1
      exact qle hb (qaddR (qaddL hc _) _)
    have hC := rtu_core_bounds_spec c sp h1 h2 h3 h4 qT obsAbs cAbs A B |w|
      (-numerical32 hf1.value) (-numerical32 hf3.value) (-numerical32 o2) (-numerical32 o4)
      hObsLo hObsHi hcGamLo hcGamHi hALo hAHi hBLo hBHi hwLo hwHi
      (by rw [hwAbs, sub_neg_eq_add, neg_add_eq_sub, abs_sub_comm]; exact hh1E)
      hh3Lo hh3Hi (rtanh_neg_err hT2.2) (rtanh_neg_err hT4.2)
    have ho2NP : numerical32 o2 ≤ 0 := neg_nonneg.mp hC.2.2.2.1
    have ho4NP : numerical32 o4 ≤ 0 := neg_nonneg.mp hC.2.2.2.2.1
    rw [abs_of_nonpos ho2NP, abs_of_nonpos ho4NP]
    exact ⟨hC.1, hC.2.1, hC.2.2.1, mul_nonneg_of_nonpos_of_nonpos ho2NP ho4NP,
      hC.2.2.2.2.2.1, hC.2.2.2.2.2.2⟩

private theorem rtu_gamma_u_bounds_gen {d : Nat} (dyn : UnitDynamics)
    (hGamF : dyn.gamma.Finite) (hGamLo : (3 / 10 : ℚ) ≤ numerical64 dyn.gamma)
    (hGamHi : numerical64 dyn.gamma ≤ 1)
    (obs32 : Vector Binary32 d) (b : Fin d)
    (hObsB : (obs32.get b).Finite ∧ (3749 / 10000 : ℚ) ≤ |numerical32 (obs32.get b)| ∧
      |numerical32 (obs32.get b)| ≤ 77 / 100)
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
  intro cAbs gu
  dsimp only at hDot
  have hRowObsLe : |numerical32 (row.get b).value * numerical32 (obs32.get b)| ≤ 1 := by
    rw [abs_mul]
    exact qle (qmul hwB.2 (qle hObsB.2.2 kG.1.2.2.1) (qabsNN _) zero_le_one) (by rw [mul_one])
  have hProd := binary64_mul_finite_error _ _ (Conversion.widen_finite _ (row.get b).finite)
    (Conversion.widen_finite _ hObsB.1) (by
      rw [numerical_widen_exact _ (row.get b).finite, numerical_widen_exact _ hObsB.1]
      exact qle hRowObsLe kG.1.2.2.2)
  have huErr : |numerical64 (Acorn.DiagonalRtu.dotProduct64 row obs32) -
      numerical32 (row.get b).value * numerical32 (obs32.get b)| ≤ 1 / 137438953472 := by
    have h := hProd.2
    rw [numerical_widen_exact _ (row.get b).finite, numerical_widen_exact _ hObsB.1] at h
    rw [hDot.2.2]; exact h
  have huLo : (1 / 2 : ℚ) * |numerical32 (obs32.get b)| - 1 / 137438953472 ≤
      |numerical64 (Acorn.DiagonalRtu.dotProduct64 row obs32)| :=
    q_abs_ge_of_sub huErr (by rw [abs_mul]; exact qmulr hwB.1 (qabsNN _))
  have huHi : |numerical64 (Acorn.DiagonalRtu.dotProduct64 row obs32)| ≤
      |numerical32 (obs32.get b)| + 1 / 137438953472 :=
    q_abs_le_of_sub huErr
      (by rw [abs_mul]; exact qle (qmulr hwB.2 (qabsNN _)) (by rw [one_mul]))
  have hGamPos : 0 < numerical64 dyn.gamma := lt_of_lt_of_le kG.1.1.2.2 hGamLo
  have hGamNN : 0 ≤ numerical64 dyn.gamma := le_of_lt hGamPos
  have hGamULe : |numerical64 dyn.gamma *
      numerical64 (Acorn.DiagonalRtu.dotProduct64 row obs32)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hGamPos]
    have huHi1 : |numerical64 (Acorn.DiagonalRtu.dotProduct64 row obs32)| ≤ 1 :=
      qle huHi (qle (qaddR hObsB.2.2 _) kG.2.1.1.1)
    exact qle (qmul hGamHi huHi1 (qabsNN _) zero_le_one) (by rw [mul_one])
  have hGM := binary64_mul_finite_error dyn.gamma _ hGamF hDot.1 (qle hGamULe kG.1.2.2.2)
  have hS : numerical64 dyn.gamma * (1 / 137438953472 : ℚ) ≤ 1 / 10000000000 :=
    qle (qmulr hGamHi kG.2.1.1.2) kG.2.1.2.1
  refine ⟨hGM.1, ?_, ?_⟩
  · have hM := qmull huLo hGamNN
    rw [mul_sub, ← mul_assoc, mul_comm (numerical64 dyn.gamma) (1 / 2 : ℚ), mul_assoc] at hM
    have h1 : (1 / 2 : ℚ) * cAbs - 1 / 10000000000 ≤
        |numerical64 dyn.gamma * numerical64 (Acorn.DiagonalRtu.dotProduct64 row obs32)| := by
      rw [abs_mul, abs_of_pos hGamPos]; exact qle (qsubL hS _) hM
    have h2 := q_abs_ge_of_sub hGM.2 h1; rw [sub_sub] at h2
    exact qle (qsubL kG.2.1.2.2 _) h2
  · have hM := qmull huHi hGamNN
    rw [mul_add] at hM
    have h1 : |numerical64 dyn.gamma * numerical64 (Acorn.DiagonalRtu.dotProduct64 row obs32)| ≤
        cAbs + 1 / 10000000000 := by
      rw [abs_mul, abs_of_pos hGamPos]; exact qle hM (qaddL hS _)
    have h2 := q_abs_le_of_sub hGM.2 h1; rw [add_assoc] at h2
    exact qle h2 (qaddL kG.2.1.2.2 _)

private theorem rtu_AB_bounds_spec (c : UnitDynCert) (sp : RtuUnitSpec)
    (h1 : rtuSpec1 c sp) (g phi : ℚ)
    (hgLo : c.gLo ≤ g) (hgHi : g ≤ c.gHi)
    (hpLo : c.phiLo ≤ phi) (hpHi : phi ≤ c.phiHi) :
    let A : ℚ := 1 + g + g ^ 2 - phi ^ 2
    let B : ℚ := phi + 2 * g * phi
    sp.aLo ≤ A ∧ A ≤ sp.aHi ∧ sp.bLo ≤ B ∧ B ≤ sp.bHi ∧ A ^ 2 + B ^ 2 ≤ sp.ab2Hi := by
  intro A B
  have q1 := h1.1; have q2 := h1.2
  have hg0 : 0 ≤ g := qle q1.1.1.1 hgLo
  have hp0 : 0 ≤ phi := qle q1.1.2.1 hpLo
  have hgpLo : c.gLo * c.phiLo ≤ g * phi := qmul hgLo hpLo q1.1.2.1 hg0
  have hgpHi : g * phi ≤ c.gHi * c.phiHi := qmul hgHi hpHi hp0 (qle hg0 hgHi)
  have hALo : sp.aLo ≤ A :=
    qle q1.2.2.1 (qsub (qadd (qaddL hgLo 1) (qsq q1.1.1.1 hgLo)) (qsq hp0 hpHi))
  have hAHi : A ≤ sp.aHi :=
    qle (qsub (qadd (qaddL hgHi 1) (qsq hg0 hgHi)) (qsq q1.1.2.1 hpLo)) q1.2.2.2
  have hBLo : sp.bLo ≤ B := by
    change sp.bLo ≤ phi + 2 * g * phi; rw [mul_assoc]
    have hC := q2.1.1.2; rw [mul_assoc] at hC
    exact qle hC (qadd hpLo (qmull hgpLo kC.2.2.2))
  have hBHi : B ≤ sp.bHi := by
    change phi + 2 * g * phi ≤ sp.bHi; rw [mul_assoc]
    have hC := q2.1.2.1; rw [mul_assoc] at hC
    exact qle (qadd hpHi (qmull hgpHi kC.2.2.2)) hC
  exact ⟨hALo, hAHi, hBLo, hBHi,
    qle (qadd (qsq (qle q2.1.1.1 hALo) hAHi) (qsq (qle q2.1.2.2 hBLo) hBHi)) q2.2.1.1⟩

private theorem rtu_linProp_gen (gQ x y a b c d e1 e2 e3 : ℚ)
    (hgLo : (0 : ℚ) ≤ gQ) (hgHi : gQ ≤ 92 / 100)
    (h1 : |x - a| ≤ e1) (h2 : |y - b| ≤ e2)
    (h3 : |c - (gQ * x + d * y + e3)| ≤ 1 / 1000000) (hd : |d| ≤ 13 / 100) :
    |c - (gQ * a + d * b + e3)| ≤ 92 / 100 * e1 + 13 / 100 * e2 + 1 / 1000000 := by
  have hDiff : c - (gQ * a + d * b + e3) =
      (c - (gQ * x + d * y + e3)) + gQ * (x - a) + d * (y - b) := by
    have h1 : gQ * (x - a) + d * (y - b) =
        (gQ * x + d * y + e3) - (gQ * a + d * b + e3) := by
      rw [add_sub_add_right_eq_sub, add_sub_add_comm, mul_sub, mul_sub]
    rw [add_assoc (c - (gQ * x + d * y + e3)), h1, sub_add_sub_cancel]
  rw [hDiff]
  have t1 := qabsAdd ((c - (gQ * x + d * y + e3)) + gQ * (x - a)) (d * (y - b))
  have t2 := qabsAdd (c - (gQ * x + d * y + e3)) (gQ * (x - a))
  rw [abs_mul] at t1
  rw [abs_mul, abs_of_nonneg hgLo] at t2
  have hSum := qle t1 (qadd (qle t2 (qadd h3 (qmul hgHi h1 (qabsNN _) kG.2.2.1.1)))
    (qmul hd h2 (qabsNN _) kG.2.2.1.2))
  rw [add_assoc (1 / 1000000 : ℚ), add_comm (1 / 1000000 : ℚ)] at hSum
  exact hSum

private theorem rtu_sq_of_approx (o u : ℚ) (hU : |u| ≤ 15 / 10)
    (hAbs : |o| ≤ |u| + 7 / 1000000) : o ^ 2 ≤ u ^ 2 + 1 / 10000 := by
  have hSq : |o| ^ 2 ≤ (|u| + 7 / 1000000) ^ 2 := qsq (qabsNN _) hAbs
  rw [sq_abs] at hSq
  have hExp : (|u| + 7 / 1000000) ^ 2 =
      u ^ 2 + ((14 / 1000000) * |u| + 49 / 1000000000000) := by
    rw [add_sq, sq_abs, add_assoc, mul_right_comm 2 |u| (7 / 1000000), kS.1.1.1.1, kS.1.1.1.2]
  rw [hExp] at hSq
  exact qle hSq (qaddL (qle (qaddR (qmull hU kG.2.2.2.1) _) kG.2.2.2.2) _)

private theorem rtu_rotSq_bound_spec (c : UnitDynCert) (sp : RtuUnitSpec)
    (h1 : rtuSpec1 c sp) (h2 : rtuSpec2 c sp) (h3 : rtuSpec3 c sp) (h4 : rtuSpec4 sp)
    (A B w1 w2 h31 h32 o1_2 o2_2 o1_4 o2_4 : ℚ)
    (hALo : sp.aLo ≤ A) (hAHi : A ≤ sp.aHi)
    (hBLo : sp.bLo ≤ B) (hBHi : B ≤ sp.bHi)
    (hAB2 : A ^ 2 + B ^ 2 ≤ sp.ab2Hi)
    (hw1Lo : sp.wMin ≤ |w1|) (hw2Lo : sp.wMin ≤ |w2|)
    (hw1Hi : |w1| ≤ sp.cHi + 1 / 1000000000) (hw2Hi : |w2| ≤ sp.cHi + 1 / 1000000000)
    (h1_3Err : |h31 - (A * w1 - B * w2)| ≤ 6 / 1000000)
    (h2_3Err : |h32 - (A * w2 + B * w1)| ≤ 6 / 1000000)
    (hT1_4 : |(o1_4 : ℝ) - realTanh (h31 : ℝ)| ≤ 1 / 1000000)
    (hT2_4 : |(o2_4 : ℝ) - realTanh (h32 : ℝ)| ≤ 1 / 1000000)
    (hO1Lo : sp.kwLo * |w1| ≤ |o1_2|) (hO2Lo : sp.kwLo * |w2| ≤ |o2_2|) :
    o1_4 ^ 2 + o2_4 ^ 2 ≤ sp.rot * (o1_2 ^ 2 + o2_2 ^ 2) := by
  have q2 := h1.2; have q8 := h4.1.2; have q9 := h4.2
  have hA0 : 0 ≤ A := qle q2.1.1.1 hALo
  have hB0 : 0 ≤ B := qle q2.1.2.2 hBLo
  have hwMinNN : 0 ≤ sp.wMin := le_of_lt h2.1.1.1.1
  have hkwPos : 0 < sp.kwLo := h2.2.1.1.1
  have hkwNN : 0 ≤ sp.kwLo := le_of_lt hkwPos
  have hU15 := h3.1.2.1.2
  have hB1 : |A * w1 - B * w2| ≤ 15 / 10 := by
    have t := qabsSub (A * w1) (B * w2)
    rw [abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_nonneg hB0] at t
    exact qle t (qle (qadd (qmul hAHi hw1Hi (qabsNN _) (qle hA0 hAHi))
      (qmul hBHi hw2Hi (qabsNN _) (qle hB0 hBHi))) (add_mul sp.aHi sp.bHi _ ▸ hU15))
  have hB2 : |A * w2 + B * w1| ≤ 15 / 10 := by
    have t := qabsAdd (A * w2) (B * w1)
    rw [abs_mul, abs_mul, abs_of_nonneg hA0, abs_of_nonneg hB0] at t
    exact qle t (qle (qadd (qmul hAHi hw2Hi (qabsNN _) (qle hA0 hAHi))
      (qmul hBHi hw1Hi (qabsNN _) (qle hB0 hBHi))) (add_mul sp.aHi sp.bHi _ ▸ hU15))
  have hH1Sq : o1_4 ^ 2 ≤ (A * w1 - B * w2) ^ 2 + 1 / 10000 :=
    rtu_sq_of_approx o1_4 (A * w1 - B * w2) hB1
      (qle (q_abs_le_of_rtanh_err hT1_4) (qle (qaddR (q_abs_le_of_sub h1_3Err le_rfl) _)
        (by rw [add_assoc]; exact qaddL kS.1.1.2.1 _)))
  have hH2Sq : o2_4 ^ 2 ≤ (A * w2 + B * w1) ^ 2 + 1 / 10000 :=
    rtu_sq_of_approx o2_4 (A * w2 + B * w1) hB2
      (qle (q_abs_le_of_rtanh_err hT2_4) (qle (qaddR (q_abs_le_of_sub h2_3Err le_rfl) _)
        (by rw [add_assoc]; exact qaddL kS.1.1.2.1 _)))
  have hRotId : (A * w1 - B * w2) ^ 2 + (A * w2 + B * w1) ^ 2 =
      (A ^ 2 + B ^ 2) * (w1 ^ 2 + w2 ^ 2) := by
    have hCross : 2 * (A * w1) * (B * w2) = 2 * (A * w2) * (B * w1) := by
      rw [mul_assoc 2, mul_assoc 2, mul_mul_mul_comm A w1 B w2,
        mul_mul_mul_comm A w2 B w1, mul_comm w2 w1]
    rw [sub_sq, add_sq, hCross, add_add_add_comm, sub_add_add_cancel,
      mul_pow, mul_pow, mul_pow, mul_pow, ← mul_add, ← mul_add, add_comm (w2 ^ 2), ← add_mul]
  have hwSqLo : sp.wSqLo ≤ w1 ^ 2 + w2 ^ 2 := by
    have hs1 := qsq hwMinNN hw1Lo; have hs2 := qsq hwMinNN hw2Lo
    rw [sq_abs] at hs1 hs2
    exact qle q8.2.2.2 (two_mul (sp.wMin ^ 2) ▸ qadd hs1 hs2)
  have hO2Sum : sp.kwLo ^ 2 * (w1 ^ 2 + w2 ^ 2) ≤ o1_2 ^ 2 + o2_2 ^ 2 := by
    have h1 := qsq (qmulNN hkwNN (qabsNN _)) hO1Lo
    have h2 := qsq (qmulNN hkwNN (qabsNN _)) hO2Lo
    rw [mul_pow, sq_abs, sq_abs] at h1 h2; rw [mul_add]; exact qadd h1 h2
  have hSum4 : o1_4 ^ 2 + o2_4 ^ 2 ≤ sp.ab2Hi * (w1 ^ 2 + w2 ^ 2) + 2 / 10000 := by
    have h := qadd hH1Sq hH2Sq
    rw [add_add_add_comm, hRotId, kS.1.1.2.2] at h
    exact qle h (qaddR (qmulr hAB2 (add_nonneg (sq_nonneg w1) (sq_nonneg w2))) _)
  have hTot : o1_4 ^ 2 + o2_4 ^ 2 ≤ (sp.ab2Hi + sp.epsRot) * (w1 ^ 2 + w2 ^ 2) := by
    rw [add_mul]; exact qle hSum4 (qaddL (qle q9.1 (qmull hwSqLo q9.2.1)) _)
  have hRotNN : 0 ≤ sp.rot :=
    nonneg_of_mul_nonneg_left
      (qle (add_nonneg (qle (add_nonneg (sq_nonneg A) (sq_nonneg B)) hAB2) q9.2.1) q9.2.2)
      (pow_pos hkwPos 2)
  have hCoef : (sp.ab2Hi + sp.epsRot) * (w1 ^ 2 + w2 ^ 2) ≤
      sp.rot * (sp.kwLo ^ 2 * (w1 ^ 2 + w2 ^ 2)) := by
    rw [← mul_assoc]; exact qmulr q9.2.2 (qle (le_of_lt q8.2.2.1) hwSqLo)
  exact qle hTot (qle hCoef (qmull hO2Sum hRotNN))

private theorem rtu_step2_abs_le_gen (gQ phiQ w1 w2 h : ℚ)
    (hgLo : (0 : ℚ) ≤ gQ) (hgHi : gQ ≤ 92 / 100)
    (hpLo : (0 : ℚ) ≤ phiQ) (hpHi : phiQ ≤ 13 / 100)
    (hw1 : |w1| ≤ 78 / 100) (hw2 : |w2| ≤ 78 / 100)
    (hErr : |h - ((1 + gQ) * w1 + phiQ * w2)| ≤ 3 / 1000000 ∨
      |h - ((1 + gQ) * w1 - phiQ * w2)| ≤ 3 / 1000000) : |h| ≤ 2 := by
  have m1 := qmul (qle (qaddL hgHi 1) kS.1.2.1.1 : 1 + gQ ≤ 192 / 100) hw1 (qabsNN _) kS.1.2.1.2
  have m2 := qmul hpHi hw2 (qabsNN _) kG.2.2.1.2
  have h01 : 0 ≤ 1 + gQ := add_nonneg zero_le_one hgLo
  have hSum1 : (1 + gQ) * |w1| + phiQ * |w2| ≤ 17 / 10 := qle (qadd m1 m2) kS.1.2.2.1
  rcases hErr with hE | hE
  · have hA : |(1 + gQ) * w1 + phiQ * w2| ≤ 17 / 10 := by
      have t := qabsAdd ((1 + gQ) * w1) (phiQ * w2)
      rw [abs_mul, abs_mul, abs_of_nonneg h01, abs_of_nonneg hpLo] at t; exact qle t hSum1
    exact qle (q_abs_le_of_sub hE hA) kS.1.2.2.2
  · have hA : |(1 + gQ) * w1 - phiQ * w2| ≤ 17 / 10 := by
      have t := qabsSub ((1 + gQ) * w1) (phiQ * w2)
      rw [abs_mul, abs_mul, abs_of_nonneg h01, abs_of_nonneg hpLo] at t; exact qle t hSum1
    exact qle (q_abs_le_of_sub hE hA) kS.1.2.2.2

private theorem rtu_step2_sub_err_gen {gQ phiQ x y w1 w2 z : ℚ}
    (hgLo : (0 : ℚ) ≤ gQ) (hgHi : gQ ≤ 92 / 100) (hPhi : |-phiQ| ≤ 13 / 100)
    (hx : |x - w1| ≤ 1 / 1000000) (hy : |y - w2| ≤ 1 / 1000000)
    (hz : |z - (gQ * x - phiQ * y + w1)| ≤ 1 / 1000000) :
    |z - ((1 + gQ) * w1 - phiQ * w2)| ≤ 3 / 1000000 := by
  have h := rtu_linProp_gen gQ x y w1 w2 z (-phiQ) (1 / 1000000) (1 / 1000000) w1 hgLo hgHi hx hy
    (by rw [neg_mul, ← sub_eq_add_neg]; exact hz) hPhi
  have hId : gQ * w1 + -phiQ * w2 + w1 = (1 + gQ) * w1 - phiQ * w2 := by
    rw [add_right_comm, add_comm (gQ * w1), ← one_add_mul, neg_mul, ← sub_eq_add_neg]
  rw [hId] at h; exact qle h kS.2.1.1.1

private theorem rtu_step2_add_err_gen {gQ phiQ x y w1 w2 z : ℚ}
    (hgLo : (0 : ℚ) ≤ gQ) (hgHi : gQ ≤ 92 / 100) (hPhi : |phiQ| ≤ 13 / 100)
    (hx : |x - w2| ≤ 1 / 1000000) (hy : |y - w1| ≤ 1 / 1000000)
    (hz : |z - (gQ * x + phiQ * y + w2)| ≤ 1 / 1000000) :
    |z - ((1 + gQ) * w2 + phiQ * w1)| ≤ 3 / 1000000 := by
  have h := rtu_linProp_gen gQ x y w2 w1 z phiQ (1 / 1000000) (1 / 1000000) w2 hgLo hgHi hx hy
    hz hPhi
  have hId : gQ * w2 + phiQ * w1 + w2 = (1 + gQ) * w2 + phiQ * w1 := by
    rw [add_right_comm, add_comm (gQ * w2), ← one_add_mul]
  rw [hId] at h; exact qle h kS.2.1.1.1

private theorem rtu_step3_id (g p x y : ℚ) :
    g * ((1 + g) * x + p * y) + p * ((1 + g) * y - p * x) + x =
      (1 + g + g ^ 2 - p ^ 2) * x + (p + 2 * g * p) * y := by
  rw [mul_add, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    mul_add g 1 g, mul_one, ← sq, mul_add p 1 g, mul_one, ← sq,
    sub_eq_add_neg ((p + p * g) * y), add_comm ((p + p * g) * y), add_add_add_comm,
    add_right_comm _ (g * p * y + (p + p * g) * y) x, add_right_comm ((g + g ^ 2) * x) _ x,
    add_comm ((g + g ^ 2) * x) x, ← one_add_mul, ← add_assoc 1 g (g ^ 2), ← neg_mul, ← add_mul,
    ← sub_eq_add_neg, add_comm (g * p * y), ← add_mul, mul_comm p g,
    add_assoc p (g * p) (g * p), ← two_mul, mul_assoc]

private theorem rtu_step3_sub_err_gen {gQ phiQ x y w1 w2 z : ℚ}
    (hgLo : (0 : ℚ) ≤ gQ) (hgHi : gQ ≤ 92 / 100) (hPhi : |-phiQ| ≤ 13 / 100)
    (hx : |x - ((1 + gQ) * w1 - phiQ * w2)| ≤ 3 / 1000000)
    (hy : |y - ((1 + gQ) * w2 + phiQ * w1)| ≤ 3 / 1000000)
    (hz : |z - (gQ * x - phiQ * y + w1)| ≤ 1 / 1000000) :
    |z - ((1 + gQ + gQ ^ 2 - phiQ ^ 2) * w1 - (phiQ + 2 * gQ * phiQ) * w2)| ≤ 6 / 1000000 := by
  have h := rtu_linProp_gen gQ x y ((1 + gQ) * w1 - phiQ * w2) ((1 + gQ) * w2 + phiQ * w1) z
    (-phiQ) (3 / 1000000) (3 / 1000000) w1 hgLo hgHi hx hy
    (by rw [neg_mul, ← sub_eq_add_neg]; exact hz) hPhi
  have hId : gQ * ((1 + gQ) * w1 - phiQ * w2) + -phiQ * ((1 + gQ) * w2 + phiQ * w1) + w1 =
      (1 + gQ + gQ ^ 2 - phiQ ^ 2) * w1 - (phiQ + 2 * gQ * phiQ) * w2 := by
    have h0 := rtu_step3_id gQ (-phiQ) w1 w2
    rw [neg_mul phiQ w2, ← sub_eq_add_neg ((1 + gQ) * w1), neg_mul phiQ w1, sub_neg_eq_add,
      neg_sq, mul_neg, ← neg_add, neg_mul (phiQ + 2 * gQ * phiQ) w2, ← sub_eq_add_neg] at h0
    exact h0
  rw [hId] at h; exact qle h kS.2.1.1.2

private theorem rtu_step3_add_err_gen {gQ phiQ x y w1 w2 z : ℚ}
    (hgLo : (0 : ℚ) ≤ gQ) (hgHi : gQ ≤ 92 / 100) (hPhi : |phiQ| ≤ 13 / 100)
    (hx : |x - ((1 + gQ) * w2 + phiQ * w1)| ≤ 3 / 1000000)
    (hy : |y - ((1 + gQ) * w1 - phiQ * w2)| ≤ 3 / 1000000)
    (hz : |z - (gQ * x + phiQ * y + w2)| ≤ 1 / 1000000) :
    |z - ((1 + gQ + gQ ^ 2 - phiQ ^ 2) * w2 + (phiQ + 2 * gQ * phiQ) * w1)| ≤ 6 / 1000000 := by
  have h := rtu_linProp_gen gQ x y ((1 + gQ) * w2 + phiQ * w1) ((1 + gQ) * w1 - phiQ * w2) z
    phiQ (3 / 1000000) (3 / 1000000) w2 hgLo hgHi hx hy hz hPhi
  rw [rtu_step3_id gQ phiQ w2 w1] at h; exact qle h kS.2.1.1.2

theorem rtu_3step_unit_v2 {d : Nat} (u : Fin 8) (obs32 : Vector Binary32 d) (b : Fin d)
    (hObsB : (obs32.get b).Finite ∧
      (3749 / 10000 : ℚ) ≤ |numerical32 (obs32.get b)| ∧
      |numerical32 (obs32.get b)| ≤ 77 / 100)
    (hObsZ : ∀ j : Fin d, j ≠ b → obs32.get j = Binary32.zero)
    (h1_0 h2_0 : Acorn.DiagonalRtu.Finite32)
    (hh1_0 : h1_0.value = Binary32.zero ∨ h1_0.value = Binary32.zero.negate)
    (hh2_0 : h2_0.value = Binary32.zero ∨ h2_0.value = Binary32.zero.negate)
    (row1 row2 : Vector Acorn.DiagonalRtu.Finite32 d)
    (hRow1 : ∃ w : UInt64, row1.get b = v2NonZeroRtuWeight w)
    (hRow2 : ∃ w : UInt64, row2.get b = v2NonZeroRtuWeight w) :
    let dyn := UnitDynamics.compute (v2InitialNuLog u.val) ThetaLogParam.default
    let obsAbs : ℚ := |numerical32 (obs32.get b)|
    let sp := v2RtuUnitSpec u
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
    sp.lo2 * obsAbs ≤ |numerical32 o1_2| ∧ |numerical32 o1_2| ≤ sp.hi2 * obsAbs ∧
    sp.lo2 * obsAbs ≤ |numerical32 o2_2| ∧ |numerical32 o2_2| ≤ sp.hi2 * obsAbs ∧
    0 ≤ numerical32 o1_2 * numerical32 o1_4 ∧ 0 ≤ numerical32 o2_2 * numerical32 o2_4 ∧
    sp.mr * |numerical32 o1_2| ≤ |numerical32 o1_4| ∧
    sp.mr * |numerical32 o2_2| ≤ |numerical32 o2_4| ∧
    |numerical32 o1_4| ≤ sp.hi4 * obsAbs ∧ |numerical32 o2_4| ≤ sp.hi4 * obsAbs ∧
    numerical32 o1_4 ^ 2 + numerical32 o2_4 ^ 2 ≤
      sp.rot * (numerical32 o1_2 ^ 2 + numerical32 o2_2 ^ 2) := by
  intro dyn obsAbs sp u1 u2 stepPair r1 r2 r3 o1_2 o2_2 o1_4 o2_4
  let c := v2UnitDynCert u
  have h1 := v2RtuSpec1_ok u; have h2 := v2RtuSpec2_ok u; have h3 := v2RtuSpec3_ok u
  have h4 := v2RtuSpec4_ok u; have qT := v2RtuSpecT_ok u
  have q1 := h1.1; have q2 := h1.2
  obtain ⟨hgF, hgLo, hgHi, hpF, hpLo, hpHi, hGamF, hGamLo, hGamHi⟩ :=
    v2InitialRtuDyn_tight_bounds u
  let cAbs : ℚ := numerical64 dyn.gamma * obsAbs
  have hObsNN : 0 ≤ obsAbs := qabsNN _
  have hcGamLo : c.gamLo * obsAbs ≤ cAbs := qmulr hGamLo hObsNN
  have hcGamHi : cAbs ≤ c.gamHi * obsAbs := qmulr hGamHi hObsNN
  have hGamLo3 : (3 / 10 : ℚ) ≤ numerical64 dyn.gamma := qle q1.2.1.1 hGamLo
  have hGamHi1 : numerical64 dyn.gamma ≤ 1 := qle hGamHi q1.2.1.2
  have hcLo : sp.cLo ≤ cAbs :=
    qle q2.2.1.2 (qle (qmull hObsB.2.1 (qle (le_of_lt kG.1.1.2.2) q1.2.1.1)) hcGamLo)
  have hcHi : cAbs ≤ sp.cHi :=
    qle hcGamHi (qle (qmull hObsB.2.2
      (qle (le_of_lt kG.1.1.2.2) (qle q1.2.1.1 (qle hGamLo hGamHi)))) q2.2.2.1)
  rcases hRow1 with ⟨w1s, hw1s⟩; rcases hRow2 with ⟨w2s, hw2s⟩
  have hw1B := v2NonZeroRtuWeight_bounds w1s; rw [← hw1s] at hw1B
  have hw2B := v2NonZeroRtuWeight_bounds w2s; rw [← hw2s] at hw2B
  have hDot1 := dotProduct64_single_nonzero row1 obs32 b
    ⟨hObsB.1, qle hObsB.2.2 kG.1.2.2.1⟩ hw1B.2 hObsZ
  have hDot2 := dotProduct64_single_nonzero row2 obs32 b
    ⟨hObsB.1, qle hObsB.2.2 kG.1.2.2.1⟩ hw2B.2 hObsZ
  have hGU1 := rtu_gamma_u_bounds_gen dyn hGamF hGamLo3 hGamHi1 obs32 b hObsB row1 hw1B hDot1
  have hGU2 := rtu_gamma_u_bounds_gen dyn hGamF hGamLo3 hGamHi1 obs32 b hObsB row2 hw2B hDot2
  let w1 : ℚ := numerical64 (dyn.gamma.mul u1)
  let w2 : ℚ := numerical64 (dyn.gamma.mul u2)
  have hg0 : (0 : ℚ) ≤ numerical64 dyn.g := qle q1.1.1.1 hgLo
  have hg92 : numerical64 dyn.g ≤ 92 / 100 := qle hgHi q1.1.1.2
  have hp0 : (0 : ℚ) ≤ numerical64 dyn.phi := qle q1.1.2.1 hpLo
  have hp13 : numerical64 dyn.phi ≤ 13 / 100 := qle hpHi q1.1.2.2
  have hgB : |numerical64 dyn.g| ≤ 1 := abs_le.mpr ⟨qle kS.2.1.2.1 hg0, qle hg92 kS.2.1.2.2⟩
  have hpB : |numerical64 dyn.phi| ≤ 1 := abs_le.mpr ⟨qle kS.2.1.2.1 hp0, qle hp13 kS.2.2.1.1⟩
  have hw1AbsLe : |w1| ≤ sp.cHi + 1 / 1000000000 := qle hGU1.2.2 (qaddR hcHi _)
  have hw2AbsLe : |w2| ≤ sp.cHi + 1 / 1000000000 := qle hGU2.2.2 (qaddR hcHi _)
  have hLinStep := rtu_linStep_err dyn u1 u2 hgF hgB hpF hpB hGU1.1
    (qle hw1AbsLe (qle q2.2.2.2 kS.2.2.1.2)) hGU2.1 (qle hw2AbsLe (qle q2.2.2.2 kS.2.2.1.2))
  have h0_1 : numerical32 h1_0.value = 0 := b32_zero_or_neg_num hh1_0
  have h0_2v : numerical32 h2_0.value = 0 := b32_zero_or_neg_num hh2_0
  have hS1 := hLinStep h1_0 h2_0 (by rw [h0_1, abs_zero]; exact kC.2.2.2)
    (by rw [h0_2v, abs_zero]; exact kC.2.2.2)
  rw [h0_1, h0_2v, mul_zero, mul_zero, sub_self, zero_add, add_zero, zero_add] at hS1
  have h1_1Le : |numerical32 r1.1.1.value| ≤ 2 :=
    qle (q_abs_le_of_sub hS1.1 (qle hw1AbsLe q2.2.2.2)) kS.2.2.2.1
  have h2_1Le : |numerical32 r1.1.2.value| ≤ 2 :=
    qle (q_abs_le_of_sub hS1.2 (qle hw2AbsLe q2.2.2.2)) kS.2.2.2.1
  have hS2 := hLinStep r1.1.1 r1.1.2 h1_1Le h2_1Le
  let gQ : ℚ := numerical64 dyn.g
  let phiQ : ℚ := numerical64 dyn.phi
  have hPhiAbs : |phiQ| ≤ 13 / 100 := by rw [abs_of_nonneg hp0]; exact hp13
  have hNegPhiAbs : |-phiQ| ≤ 13 / 100 := by rw [abs_neg]; exact hPhiAbs
  have h1_2Err := rtu_step2_sub_err_gen hg0 hg92 hNegPhiAbs hS1.1 hS1.2 hS2.1
  have h2_2Err := rtu_step2_add_err_gen hg0 hg92 hPhiAbs hS1.2 hS1.1 hS2.2
  have h1_2Le : |numerical32 r2.1.1.value| ≤ 2 :=
    rtu_step2_abs_le_gen gQ phiQ w1 w2 (numerical32 r2.1.1.value) hg0 hg92 hp0 hp13
      (qle hw1AbsLe q2.2.2.2) (qle hw2AbsLe q2.2.2.2) (Or.inr h1_2Err)
  have h2_2Le : |numerical32 r2.1.2.value| ≤ 2 :=
    rtu_step2_abs_le_gen gQ phiQ w2 w1 (numerical32 r2.1.2.value) hg0 hg92 hp0 hp13
      (qle hw2AbsLe q2.2.2.2) (qle hw1AbsLe q2.2.2.2) (Or.inl h2_2Err)
  have hS3 := hLinStep r2.1.1 r2.1.2 h1_2Le h2_2Le
  have hAB := rtu_AB_bounds_spec c sp h1 gQ phiQ hgLo hgHi hpLo hpHi
  let A : ℚ := 1 + gQ + gQ ^ 2 - phiQ ^ 2
  let B : ℚ := phiQ + 2 * gQ * phiQ
  have h1_3Err : |numerical32 r3.1.1.value - (A * w1 - B * w2)| ≤ 6 / 1000000 :=
    rtu_step3_sub_err_gen hg0 hg92 hNegPhiAbs h1_2Err h2_2Err hS3.1
  have h2_3Err : |numerical32 r3.1.2.value - (A * w2 + B * w1)| ≤ 6 / 1000000 :=
    rtu_step3_add_err_gen hg0 hg92 hPhiAbs h2_2Err h1_2Err hS3.2
  have hT1_2 := rtu_tanhNarrow_err r1.1.1; have hT2_2 := rtu_tanhNarrow_err r1.1.2
  have hT1_4 := rtu_tanhNarrow_err r3.1.1; have hT2_4 := rtu_tanhNarrow_err r3.1.2
  have hO1 := rtu_out_bounds_spec c sp h1 h2 h3 h4 qT obsAbs cAbs A B w1 w2 r1.1.1 r3.1.1
    (-1) (Or.inr rfl) hObsB.2.1 hObsB.2.2 hcGamLo hcGamHi
    hAB.1 hAB.2.1 hAB.2.2.1 hAB.2.2.2.1 hGU1.2.1 hGU1.2.2 hGU2.2.2 hS1.1
    (by rw [neg_one_mul, neg_mul, ← sub_eq_add_neg]; exact h1_3Err)
  have hO2 := rtu_out_bounds_spec c sp h1 h2 h3 h4 qT obsAbs cAbs A B w2 w1 r1.1.2 r3.1.2
    1 (Or.inl rfl) hObsB.2.1 hObsB.2.2 hcGamLo hcGamHi
    hAB.1 hAB.2.1 hAB.2.2.1 hAB.2.2.2.1 hGU2.2.1 hGU2.2.2 hGU1.2.2 hS1.2
    (by rw [one_mul]; exact h2_3Err)
  have hwMinLe : sp.wMin ≤ (1 / 2 : ℚ) * cAbs - 1 / 1000000000 :=
    qle h2.1.1.1.2 (qsubR (qmull hcLo kG.1.2.1.1) _)
  have hRotSq : numerical32 o1_4 ^ 2 + numerical32 o2_4 ^ 2 ≤
      sp.rot * (numerical32 o1_2 ^ 2 + numerical32 o2_2 ^ 2) :=
    rtu_rotSq_bound_spec c sp h1 h2 h3 h4 A B w1 w2 (numerical32 r3.1.1.value)
      (numerical32 r3.1.2.value) (numerical32 o1_2) (numerical32 o2_2)
      (numerical32 o1_4) (numerical32 o2_4)
      hAB.1 hAB.2.1 hAB.2.2.1 hAB.2.2.2.1 hAB.2.2.2.2
      (qle hwMinLe hGU1.2.1) (qle hwMinLe hGU2.2.1) hw1AbsLe hw2AbsLe
      h1_3Err h2_3Err hT1_4.2 hT2_4.2 hO1.2.2.1 hO2.2.2.1
  exact ⟨hT1_2.1, hT2_2.1, hT1_4.1, hT2_4.1, hO1.1, hO1.2.1, hO2.1, hO2.2.1,
    hO1.2.2.2.1, hO2.2.2.2.1, hO1.2.2.2.2.1, hO2.2.2.2.2.1,
    hO1.2.2.2.2.2, hO2.2.2.2.2.2, hRotSq⟩

end AcornVerif.V2.AgentV2PerceivingFrame2Rtu
