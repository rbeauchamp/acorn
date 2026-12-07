module

public import AcornPrimitives.RealSwiftTd
public import AcornContractsVerif.CurrentRounding
public import AcornVerif.CurrentPortable
public import AcornVerif.PortableErrorBase
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open Acorn Acorn.RealSwiftTd Float.Model.UnpackedFloat AcornVerif.CurrentFloat
  AcornVerif.CurrentPower AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
  AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
  AcornVerif.CurrentPortable AcornVerif.PortableErrorBase
open Float.Model (Format UnpackedFloat)

namespace AcornVerif.V2.RealSwiftTd

theorem binary32_zero_finite : Binary32.zero.Finite := by decide
theorem binary32_one_finite : Binary32.one.Finite := by decide
theorem binary32_zero_numerical : numerical32 Binary32.zero = 0 := rfl
theorem binary32_one_numerical : numerical32 Binary32.one = 1 := by
  change (1 : ℚ) * (2 : ℚ) ^ (23 : Nat) * (2 : ℚ) ^ (-23 : Int) = 1
  rw [one_mul, ← zpow_natCast, ← zpow_add₀ two_ne_zero]; rfl
theorem binary64_zero_finite : (Binary64.ofUInt64 0).Finite := by decide
theorem binary64_zero_numerical : numerical64 (Binary64.ofUInt64 0) = 0 := by
  rw [numerical64_ofUInt64 0 (by decide)]; rfl

theorem unitInterval_contains_iff (x : Binary32) :
    Acorn.Poly.unitInterval.Contains x ↔ x.Finite ∧ 0 ≤ numerical32 x ∧ numerical32 x ≤ 1 := by
  constructor
  · rintro ⟨hFin, hLo, hHi⟩
    have h0 := (numerical32_order .zero x binary32_zero_finite hFin).mpr hLo
    have h1 := (numerical32_order x .one hFin binary32_one_finite).mpr hHi
    rw [binary32_zero_numerical] at h0; rw [binary32_one_numerical] at h1
    exact ⟨hFin, h0, h1⟩
  · rintro ⟨hFin, h0, h1⟩
    exact ⟨hFin,
      (numerical32_order .zero x binary32_zero_finite hFin).mp (by rwa [binary32_zero_numerical]),
      (numerical32_order x .one hFin binary32_one_finite).mp (by rwa [binary32_one_numerical])⟩
theorem roundNearestEven_binary32_one : roundNearestEven Format.binary32 1 = 1 := by
  have h := roundNearestEven_exact32 .one binary32_one_finite
  rwa [binary32_one_numerical, Rat.cast_one] at h
private theorem abs_of_sub_le {a b m e : ℚ} (hErr : |a - b| ≤ e) (hB : |b| ≤ m) :
    |a| ≤ m + e :=
  le_trans (sub_le_iff_le_add'.mp (le_trans (abs_sub_abs_le_abs_sub a b) hErr))
    (add_le_add hB le_rfl)
private theorem local32_fits_unit (value : UnpackedFloat) (exactValue : ℚ)
    (normal : ModelNormalized Format.binary32 value) (bound : |exactValue| ≤ 4)
    (error : |unpackedValue value - exactValue| ≤ 1) : ModelFits Format.binary32 value := by
  apply model_fits_of_value_bound Format.binary32 value
    (model_normalized_finite _ _ normal) 3 (by decide)
  have hTri := abs_add_le (unpackedValue value - exactValue) exactValue
  rw [sub_add_cancel] at hTri
  exact le_trans hTri (le_trans (add_le_add error bound) (by norm_num))
private theorem op32_decoded_local (opM : UnpackedFloat → UnpackedFloat → UnpackedFloat)
    (left right : Binary32) (hl : left.Finite) (hr : right.Finite)
    (normal : ModelNormalized Format.binary32 (opM (decoded32 left) (decoded32 right)))
    (fits : ModelFits Format.binary32 (opM (decoded32 left) (decoded32 right))) :
    unpack Format.binary32 (pack Format.binary32
      (opM (Float32.Model.ofBits left.bits).unpack (Float32.Model.ofBits right.bits).unpack)) =
      opM (decoded32 left) (decoded32 right) := by
  rw [model_ofBits32_decoded left hl, model_ofBits32_decoded right hr]
  exact model_unpack_pack_normalized _ _ normal fits
private theorem unitInterval_of_roundNearestEven32 (res : Binary32) (r : ℝ)
    (hFin : res.Finite) (h0 : 0 ≤ r) (h1 : r ≤ 1)
    (hRound : ((numerical32 res : ℚ) : ℝ) = roundNearestEven Format.binary32 r) :
    Acorn.Poly.unitInterval.Contains res := by
  have hGe0 : (0 : ℝ) ≤ ((numerical32 res : ℚ) : ℝ) := by
    rw [hRound, ← roundNearestEven_zero Format.binary32]
    exact roundNearestEven_mono Format.binary32 h0
  have hLe1 : ((numerical32 res : ℚ) : ℝ) ≤ 1 := by
    rw [hRound, ← roundNearestEven_binary32_one]
    exact roundNearestEven_mono Format.binary32 h1
  exact (unitInterval_contains_iff res).mpr
    ⟨hFin, Rat.cast_nonneg.mp hGe0,
      Rat.cast_le (K := ℝ).mp (by rwa [Rat.cast_one])⟩
theorem mul32_unit_exact (x y : Binary32)
    (hx : Acorn.Poly.unitInterval.Contains x) (hy : Acorn.Poly.unitInterval.Contains y) :
    Acorn.Poly.unitInterval.Contains (x.mul y) ∧
      ((numerical32 (x.mul y) : ℚ) : ℝ) =
        roundNearestEven Format.binary32 ((numerical32 x : ℝ) * (numerical32 y : ℝ)) := by
  obtain ⟨hxFin, hx0, hx1⟩ := (unitInterval_contains_iff x).mp hx
  obtain ⟨hyFin, hy0, hy1⟩ := (unitInterval_contains_iff y).mp hy
  have hProd0 : 0 ≤ numerical32 x * numerical32 y := mul_nonneg hx0 hy0
  have hProd1 : numerical32 x * numerical32 y ≤ 1 :=
    le_trans (mul_le_of_le_one_left hy0 hx1) hy1
  have hProdAbs : |numerical32 x * numerical32 y| ≤ 4 := by
    rw [abs_of_nonneg hProd0]; exact le_trans hProd1 (by decide)
  have hln := (model_unpack_format Format.binary32 (by decide) x.bits.toBitVec
    ((model_decoded32_finite x).mpr hxFin)).1
  have hrn := (model_unpack_format Format.binary32 (by decide) y.bits.toBitVec
    ((model_decoded32_finite y).mpr hyFin)).1
  have hOp := model_mul_dyadic_local Format.binary32 (decoded32 x) (decoded32 y) hln hrn 2
    (by change |numerical32 x * numerical32 y| ≤ (2 : ℚ) ^ (2 : Int); exact hProdAbs)
  have hErr : |unpackedValue (UnpackedFloat.mul Format.binary32 (decoded32 x) (decoded32 y)) -
      numerical32 x * numerical32 y| ≤ 1 :=
    le_trans hOp.2 (by
      rw [show max (2 + 1 - (Format.binary32.mantissaBits : Int))
        Format.binary32.minExponent = -21 by decide]
      exact (div_le_one zero_lt_two).mpr
        (le_trans (zpow_le_one_of_nonpos₀ one_le_two (by decide)) one_le_two))
  have hDec : decoded32 (x.mul y) =
      UnpackedFloat.mul Format.binary32 (decoded32 x) (decoded32 y) :=
    op32_decoded_local (UnpackedFloat.mul Format.binary32) x y hxFin hyFin hOp.1
      (local32_fits_unit _ _ hOp.1 hProdAbs hErr)
  have hMulFin : (x.mul y).Finite := (model_decoded32_finite _).mp (by
    rw [hDec]; exact model_normalized_finite _ _ hOp.1)
  have hRound := binary32_mul_roundNearestEven x y hxFin hyFin hMulFin
  have hProd0R : (0 : ℝ) ≤ (numerical32 x : ℝ) * (numerical32 y : ℝ) := by
    rw [← Rat.cast_mul]; exact Rat.cast_nonneg.mpr hProd0
  have hProd1R : (numerical32 x : ℝ) * (numerical32 y : ℝ) ≤ 1 := by
    rw [← Rat.cast_mul, ← Rat.cast_one]; exact Rat.cast_le.mpr hProd1
  exact ⟨unitInterval_of_roundNearestEven32 _ _ hMulFin hProd0R hProd1R hRound, hRound⟩
theorem div32_unit_exact (pi mu : Binary32)
    (hPi : Acorn.Poly.unitInterval.Contains pi)
    (hMuFin : mu.Finite) (hMuPos : 0 < numerical32 mu) (hLe : numerical32 pi ≤ numerical32 mu) :
    Acorn.Poly.unitInterval.Contains (pi.div mu) ∧
      ((numerical32 (pi.div mu) : ℚ) : ℝ) =
        roundNearestEven Format.binary32 ((numerical32 pi : ℝ) / (numerical32 mu : ℝ)) := by
  obtain ⟨hPiFin, hPi0, _⟩ := (unitInterval_contains_iff pi).mp hPi
  have hDiv0 : 0 ≤ numerical32 pi / numerical32 mu := div_nonneg hPi0 hMuPos.le
  have hDiv1 : numerical32 pi / numerical32 mu ≤ 1 := (div_le_one hMuPos).mpr hLe
  have hDivAbs : |numerical32 pi / numerical32 mu| ≤ 1 := by rw [abs_of_nonneg hDiv0]; exact hDiv1
  have hln := (model_unpack_format Format.binary32 (by decide) pi.bits.toBitVec
    ((model_decoded32_finite pi).mpr hPiFin)).1
  have hrn := (model_unpack_format Format.binary32 (by decide) mu.bits.toBitVec
    ((model_decoded32_finite mu).mpr hMuFin)).1
  have hOp := model_div_dyadic_local Format.binary32 (decoded32 pi) (decoded32 mu) hln hrn
    (ne_of_gt hMuPos) 0
    (by change |numerical32 pi / numerical32 mu| ≤ (2 : ℚ) ^ (0 : Int); exact hDivAbs)
  have hErr : |unpackedValue (UnpackedFloat.div Format.binary32 (decoded32 pi) (decoded32 mu)) -
      numerical32 pi / numerical32 mu| ≤ 1 :=
    le_trans hOp.2 (by
      rw [show max (0 + 1 - (Format.binary32.mantissaBits : Int))
        Format.binary32.minExponent = -23 by decide, ← zpow_one_add₀ two_ne_zero]
      exact zpow_le_one_of_nonpos₀ one_le_two (by decide))
  have hDec : decoded32 (pi.div mu) =
      UnpackedFloat.div Format.binary32 (decoded32 pi) (decoded32 mu) :=
    op32_decoded_local (UnpackedFloat.div Format.binary32) pi mu hPiFin hMuFin hOp.1
      (local32_fits_unit _ _ hOp.1 (le_trans hDivAbs (by decide)) hErr)
  have hDivFin : (pi.div mu).Finite := (model_decoded32_finite _).mp (by
    rw [hDec]; exact model_normalized_finite _ _ hOp.1)
  have hRound := binary32_div_roundNearestEven pi mu hPiFin hMuFin (ne_of_gt hMuPos) hDivFin
  have hDiv0R : (0 : ℝ) ≤ (numerical32 pi : ℝ) / (numerical32 mu : ℝ) := by
    rw [← Rat.cast_div]; exact Rat.cast_nonneg.mpr hDiv0
  have hDiv1R : (numerical32 pi : ℝ) / (numerical32 mu : ℝ) ≤ 1 := by
    rw [← Rat.cast_div, ← Rat.cast_one]; exact Rat.cast_le.mpr hDiv1
  exact ⟨unitInterval_of_roundNearestEven32 _ _ hDivFin hDiv0R hDiv1R hRound, hRound⟩
theorem unitInterval_zero : Acorn.Poly.unitInterval.Contains Binary32.zero := by decide
theorem unitInterval_one : Acorn.Poly.unitInterval.Contains Binary32.one := by decide
theorem retraceRatio_contains (pi mu : Binary32) :
    Acorn.Poly.unitInterval.Contains (retraceRatio pi mu) := by
  unfold retraceRatio
  split
  · exact unitInterval_zero
  · split
    · exact unitInterval_one
    · exact Acorn.Poly.unitInterval.saturate_contains _
theorem retraceCoeff_contains (lambda pi mu : Binary32) :
    Acorn.Poly.unitInterval.Contains (retraceCoeff lambda pi mu) := by
  unfold retraceCoeff; dsimp only; split
  · exact unitInterval_zero
  · exact Acorn.Poly.unitInterval.saturate_contains _
theorem retraceCoeff_finite_bounds (lambda pi mu : Binary32) :
    (retraceCoeff lambda pi mu).Finite ∧ 0 ≤ numerical32 (retraceCoeff lambda pi mu) ∧
      numerical32 (retraceCoeff lambda pi mu) ≤ 1 :=
  (unitInterval_contains_iff _).mp (retraceCoeff_contains lambda pi mu)
theorem treeBackupCoeff_contains (lambda pi : Binary32) :
    Acorn.Poly.unitInterval.Contains (treeBackupCoeff lambda pi) :=
  Acorn.Poly.unitInterval.saturate_contains _
theorem treeBackupCoeff_finite_bounds (lambda pi : Binary32) :
    (treeBackupCoeff lambda pi).Finite ∧ 0 ≤ numerical32 (treeBackupCoeff lambda pi) ∧
      numerical32 (treeBackupCoeff lambda pi) ≤ 1 :=
  (unitInterval_contains_iff _).mp (treeBackupCoeff_contains lambda pi)
theorem traceCoeff_contains (mode : TraceMode) (lambda pi mu : Binary32) :
    Acorn.Poly.unitInterval.Contains (traceCoeff mode lambda pi mu) := by
  cases mode with
  | onPolicy => exact Acorn.Poly.unitInterval.saturate_contains _
  | treeBackup => exact treeBackupCoeff_contains lambda pi
  | retrace => exact retraceCoeff_contains lambda pi mu
theorem retraceCoeff_guard_nonpos_mu (lambda pi mu : Binary32)
    (h : Binary32.zero.less mu = false) : retraceCoeff lambda pi mu = .zero := by
  have hRatio : retraceRatio pi mu = .zero := by
    unfold retraceRatio
    simp only [h, Bool.not_false, Bool.or_true, ↓reduceIte]
  unfold retraceCoeff; dsimp only; rw [hRatio]; rfl
theorem retraceCoeff_guard_zero_mu (lambda pi : Binary32) :
    retraceCoeff lambda pi .zero = .zero := retraceCoeff_guard_nonpos_mu lambda pi .zero (by decide)
theorem retraceCoeff_guard_nonpos_numerical (lambda pi mu : Binary32)
    (hFin : mu.Finite) (hLe : numerical32 mu ≤ 0) : retraceCoeff lambda pi mu = .zero := by
  apply retraceCoeff_guard_nonpos_mu
  rw [numerical32_less .zero mu binary32_zero_finite hFin, binary32_zero_numerical]
  exact decide_eq_false (not_lt.mpr hLe)
private theorem binary32_zero_magnitudeEq_of_numerical (x : Binary32)
    (hFin : x.Finite) (h0 : numerical32 x = 0) : x.magnitudeEq 0 = true := by
  have hMagLe : x.magnitude ≤ Binary32.zero.magnitude :=
    (numerical32_magnitude_order x .zero hFin binary32_zero_finite).mp
      (by rw [h0, binary32_zero_numerical])
  rw [Binary32.magnitudeEq_exact]; simp only [UInt32.toNat_zero, beq_iff_eq]
  have hZ : Binary32.zero.magnitude = 0 := by decide
  omega
theorem retraceCoeff_zero_targetProb (lambda pi mu : Binary32)
    (hPiFin : pi.Finite) (hPiLe : numerical32 pi ≤ 0) : retraceCoeff lambda pi mu = .zero := by
  have hRatioZ : (retraceRatio pi mu).magnitudeEq 0 = true := by
    unfold retraceRatio
    by_cases hG : (!decide pi.Finite || !decide mu.Finite || pi.less .zero ||
        !Binary32.zero.less mu) = true
    · rw [ite_eq_left hG]; decide
    · have hGF := Bool.eq_false_iff.mpr hG
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hGF
      obtain ⟨⟨⟨_, hMuFin⟩, hPiNotNeg⟩, hMuPosB⟩ := hGF
      rw [numerical32_less pi .zero hPiFin binary32_zero_finite, binary32_zero_numerical,
        decide_eq_false_iff_not, not_lt] at hPiNotNeg
      rw [numerical32_less .zero mu binary32_zero_finite hMuFin, binary32_zero_numerical,
        decide_eq_true_eq] at hMuPosB
      have hPi0 : numerical32 pi = 0 := le_antisymm hPiLe hPiNotNeg
      have hPiLtMu : pi.less mu = true := by
        rw [numerical32_less pi mu hPiFin hMuFin, hPi0]; exact decide_eq_true hMuPosB
      rw [ite_eq_right hG, show (!pi.less mu) = false by rw [hPiLtMu]; rfl]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hPiC : Acorn.Poly.unitInterval.Contains pi :=
        (unitInterval_contains_iff pi).mpr ⟨hPiFin, hPiNotNeg, le_trans hPiLe zero_le_one⟩
      obtain ⟨hDivC, hDivEq⟩ :=
        div32_unit_exact pi mu hPiC hMuFin hMuPosB (le_trans hPiLe hMuPosB.le)
      rw [Acorn.Poly.unitInterval.saturate_identity _ hDivC]
      have hDiv0R : ((numerical32 (pi.div mu) : ℚ) : ℝ) = 0 := by
        rw [hDivEq, hPi0, Rat.cast_zero, zero_div, roundNearestEven_zero]
      exact binary32_zero_magnitudeEq_of_numerical _ hDivC.1 (Rat.cast_eq_zero.mp hDiv0R)
  unfold retraceCoeff; dsimp only; rw [hRatioZ]; rfl
theorem currentStepWeight_contains (mode : TraceMode) (pi mu : Binary32) :
    Acorn.Poly.unitInterval.Contains (currentStepWeight mode pi mu) := by
  cases mode with
  | onPolicy => exact unitInterval_one
  | treeBackup => exact treeBackupCoeff_contains .one pi
  | retrace => exact retraceCoeff_contains .one pi mu
theorem currentStepWeight_zero_targetProb (mode : TraceMode) (hOff : mode ≠ .onPolicy)
    (mu : Binary32) : currentStepWeight mode .zero mu = .zero := by
  cases mode with
  | onPolicy => exact False.elim (hOff rfl)
  | treeBackup => change treeBackupCoeff .one .zero = .zero; decide
  | retrace =>
    exact retraceCoeff_zero_targetProb .one .zero mu binary32_zero_finite
      (by rw [binary32_zero_numerical])
private theorem binary32_pos_magnitudeEq_zero_false (x : Binary32)
    (hFin : x.Finite) (hPos : 0 < numerical32 x) : x.magnitudeEq 0 = false := by
  rw [Binary32.magnitudeEq_exact]
  simp only [UInt32.toNat_zero, beq_eq_false_iff_ne]
  intro hMag0
  have hKey0 : x.key = 0 := by rw [Binary32.key_eq_negative, hMag0]; split <;> rfl
  have hLe0 := (numerical32_order x .zero hFin binary32_zero_finite).mpr (by rw [hKey0]; decide)
  rw [binary32_zero_numerical] at hLe0
  exact not_lt.mpr hLe0 hPos
theorem retraceCoeff_le_lambda (lambda pi mu : Binary32)
    (hLam : Acorn.Poly.unitInterval.Contains lambda) :
    numerical32 (retraceCoeff lambda pi mu) ≤ numerical32 lambda := by
  obtain ⟨hLamFin, hLam0, _⟩ := (unitInterval_contains_iff lambda).mp hLam
  unfold retraceCoeff; dsimp only
  split
  · rw [binary32_zero_numerical]; exact hLam0
  · have hRatio := retraceRatio_contains pi mu
    obtain ⟨hMulC, hMulEq⟩ := mul32_unit_exact lambda (retraceRatio pi mu) hLam hRatio
    rw [Acorn.Poly.unitInterval.saturate_identity lambda hLam,
      Acorn.Poly.unitInterval.saturate_identity _ hMulC]
    have hProdLe : (numerical32 lambda : ℝ) * (numerical32 (retraceRatio pi mu) : ℝ) ≤
        (numerical32 lambda : ℝ) :=
      mul_le_of_le_one_right (Rat.cast_nonneg.mpr hLam0)
        (by
          rw [← Rat.cast_one]
          exact Rat.cast_le.mpr ((unitInterval_contains_iff _).mp hRatio).2.2)
    have hMono : ((numerical32 (lambda.mul (retraceRatio pi mu)) : ℚ) : ℝ) ≤
        (numerical32 lambda : ℝ) := by
      rw [hMulEq]
      exact (roundNearestEven_mono Format.binary32 hProdLe).trans_eq
        (roundNearestEven_exact32 lambda hLamFin)
    exact Rat.cast_le.mp hMono
theorem retraceCoeff_onPolicy (lambda pi : Binary32)
    (hLam : Acorn.Poly.unitInterval.Contains lambda)
    (hPiFin : pi.Finite) (hPiPos : 0 < numerical32 pi) :
    numerical32 (retraceCoeff lambda pi pi) = numerical32 lambda := by
  obtain ⟨hLamFin, _, _⟩ := (unitInterval_contains_iff lambda).mp hLam
  have hNotNeg : pi.less .zero = false := by
    rw [numerical32_less pi .zero hPiFin binary32_zero_finite, binary32_zero_numerical]
    exact decide_eq_false (not_lt.mpr hPiPos.le)
  have hPos : Binary32.zero.less pi = true := by
    rw [numerical32_less .zero pi binary32_zero_finite hPiFin, binary32_zero_numerical]
    exact decide_eq_true hPiPos
  have hNotLt : pi.less pi = false := by
    rw [numerical32_less pi pi hPiFin hPiFin]; exact decide_eq_false (lt_irrefl _)
  have hRatio : retraceRatio pi pi = .one := by
    unfold retraceRatio
    simp only [hPiFin, decide_true, Bool.not_true, hNotNeg, hPos, hNotLt, Bool.or_self,
      Bool.false_eq_true, Bool.not_false, ↓reduceIte]
  unfold retraceCoeff; dsimp only; rw [hRatio]
  have hMagNe : Binary32.one.magnitudeEq 0 = false := by decide
  rw [hMagNe]; simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hMulC, hMulEq⟩ := mul32_unit_exact lambda .one hLam unitInterval_one
  rw [Acorn.Poly.unitInterval.saturate_identity lambda hLam,
    Acorn.Poly.unitInterval.saturate_identity _ hMulC]
  have hEqR : ((numerical32 (lambda.mul .one) : ℚ) : ℝ) = (numerical32 lambda : ℝ) := by
    rw [hMulEq, binary32_one_numerical, Rat.cast_one, mul_one,
      roundNearestEven_exact32 lambda hLamFin]
  exact Rat.cast_inj.mp hEqR
theorem retraceCoeff_ge_treeBackupCoeff (lambda pi mu : Binary32)
    (hLam : Acorn.Poly.unitInterval.Contains lambda)
    (hPi : Acorn.Poly.unitInterval.Contains pi)
    (hMuFin : mu.Finite) (hMuPos : 0 < numerical32 mu) (hMuLe : numerical32 mu ≤ 1) :
    numerical32 (treeBackupCoeff lambda pi) ≤ numerical32 (retraceCoeff lambda pi mu) := by
  obtain ⟨_, hLam0, _⟩ := (unitInterval_contains_iff lambda).mp hLam
  obtain ⟨hPiFin, hPi0, hPi1⟩ := (unitInterval_contains_iff pi).mp hPi
  obtain ⟨hTbMulC, hTbMulEq⟩ := mul32_unit_exact lambda pi hLam hPi
  have hTbEq : treeBackupCoeff lambda pi = lambda.mul pi := by
    unfold treeBackupCoeff; dsimp only
    rw [Acorn.Poly.unitInterval.saturate_identity lambda hLam,
      Acorn.Poly.unitInterval.saturate_identity pi hPi,
      Acorn.Poly.unitInterval.saturate_identity _ hTbMulC]
  rw [hTbEq]
  by_cases hPiZero : numerical32 pi = 0
  · have hTbZero : ((numerical32 (lambda.mul pi) : ℚ) : ℝ) = 0 := by
      rw [hTbMulEq, hPiZero, Rat.cast_zero, mul_zero, roundNearestEven_zero]
    rw [Rat.cast_eq_zero.mp hTbZero]
    exact (retraceCoeff_finite_bounds lambda pi mu).2.1
  · have hPiPos : 0 < numerical32 pi := lt_of_le_of_ne hPi0 (Ne.symm hPiZero)
    have hPiNotNeg : pi.less .zero = false := by
      rw [numerical32_less pi .zero hPiFin binary32_zero_finite, binary32_zero_numerical]
      exact decide_eq_false (not_lt.mpr hPi0)
    have hMuGt0 : Binary32.zero.less mu = true := by
      rw [numerical32_less .zero mu binary32_zero_finite hMuFin, binary32_zero_numerical]
      exact decide_eq_true hMuPos
    have hRatioGePi : numerical32 pi ≤ numerical32 (retraceRatio pi mu) := by
      unfold retraceRatio
      simp only [hPiFin, hMuFin, decide_true, Bool.not_true, hPiNotNeg, hMuGt0, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte]
      by_cases hPiLtMu : numerical32 pi < numerical32 mu
      · have hLessT : pi.less mu = true := by
          rw [numerical32_less pi mu hPiFin hMuFin]; exact decide_eq_true hPiLtMu
        simp only [hLessT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hDivC, hDivEq⟩ := div32_unit_exact pi mu hPi hMuFin hMuPos hPiLtMu.le
        rw [Acorn.Poly.unitInterval.saturate_identity _ hDivC]
        have hExactGe : (numerical32 pi : ℝ) ≤ (numerical32 pi : ℝ) / (numerical32 mu : ℝ) := by
          rw [le_div_iff₀ (Rat.cast_pos.mpr hMuPos)]
          exact mul_le_of_le_one_right (Rat.cast_nonneg.mpr hPi0)
            (by rw [← Rat.cast_one]; exact Rat.cast_le.mpr hMuLe)
        have hRoundGe : (numerical32 pi : ℝ) ≤ ((numerical32 (pi.div mu) : ℚ) : ℝ) := by
          rw [hDivEq]
          exact (roundNearestEven_exact32 pi hPiFin).symm.trans_le
            (roundNearestEven_mono Format.binary32 hExactGe)
        exact Rat.cast_le.mp hRoundGe
      · have hLessF : pi.less mu = false := by
          rw [numerical32_less pi mu hPiFin hMuFin]; exact decide_eq_false hPiLtMu
        simp only [hLessF, Bool.not_false, ↓reduceIte, binary32_one_numerical]
        exact hPi1
    have hRatioC := retraceRatio_contains pi mu
    have hRatioNz := binary32_pos_magnitudeEq_zero_false _
      ((unitInterval_contains_iff _).mp hRatioC).1 (lt_of_lt_of_le hPiPos hRatioGePi)
    obtain ⟨hRetMulC, hRetMulEq⟩ := mul32_unit_exact lambda (retraceRatio pi mu) hLam hRatioC
    have hRetEq : retraceCoeff lambda pi mu = lambda.mul (retraceRatio pi mu) := by
      unfold retraceCoeff; dsimp only; rw [hRatioNz]
      simp only [Bool.false_eq_true, ↓reduceIte,
        Acorn.Poly.unitInterval.saturate_identity lambda hLam]
      exact Acorn.Poly.unitInterval.saturate_identity _ hRetMulC
    rw [hRetEq]
    have hProdLe : (numerical32 lambda : ℝ) * (numerical32 pi : ℝ) ≤
        (numerical32 lambda : ℝ) * (numerical32 (retraceRatio pi mu) : ℝ) :=
      mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hRatioGePi) (Rat.cast_nonneg.mpr hLam0)
    have hMono : ((numerical32 (lambda.mul pi) : ℚ) : ℝ) ≤
        ((numerical32 (lambda.mul (retraceRatio pi mu)) : ℚ) : ℝ) := by
      rw [hTbMulEq, hRetMulEq]; exact roundNearestEven_mono Format.binary32 hProdLe
    exact Rat.cast_le.mp hMono
theorem retraceCoeff_key_ge_treeBackupCoeff_key (lambda pi mu : Binary32)
    (hLam : Acorn.Poly.unitInterval.Contains lambda)
    (hPi : Acorn.Poly.unitInterval.Contains pi)
    (hMuFin : mu.Finite) (hMuPos : 0 < numerical32 mu) (hMuLe : numerical32 mu ≤ 1) :
    (treeBackupCoeff lambda pi).key ≤ (retraceCoeff lambda pi mu).key :=
  (numerical32_order _ _ (treeBackupCoeff_finite_bounds lambda pi).1
    (retraceCoeff_finite_bounds lambda pi mu).1).mp
    (retraceCoeff_ge_treeBackupCoeff lambda pi mu hLam hPi hMuFin hMuPos hMuLe)
noncomputable def retraceCoeffReal (lam pi mu : ℝ) : ℝ :=
  if mu ≤ 0 then 0 else lam * min 1 (pi / mu)
def treeBackupCoeffReal (lam pi : ℝ) : ℝ := lam * pi
theorem retraceCoeffReal_safe_bounds {lam pi mu : ℝ}
    (hLam0 : 0 ≤ lam) (hLam1 : lam ≤ 1) (hPi0 : 0 ≤ pi) (hMuPos : 0 < mu) :
    0 ≤ retraceCoeffReal lam pi mu ∧ retraceCoeffReal lam pi mu ≤ lam ∧
      retraceCoeffReal lam pi mu ≤ 1 ∧ retraceCoeffReal lam pi mu ≤ pi / mu := by
  unfold retraceCoeffReal; simp only [not_le.mpr hMuPos, ↓reduceIte]
  have hMin0 : 0 ≤ min 1 (pi / mu) := le_min zero_le_one (div_nonneg hPi0 hMuPos.le)
  have hMin1 : min 1 (pi / mu) ≤ 1 := min_le_left _ _
  have hMinR : min 1 (pi / mu) ≤ pi / mu := min_le_right _ _
  exact ⟨mul_nonneg hLam0 hMin0, mul_le_of_le_one_right hLam0 hMin1,
    le_trans (mul_le_of_le_one_left hMin0 hLam1) hMin1,
    le_trans (mul_le_of_le_one_left hMin0 hLam1) hMinR⟩
theorem retraceCoeffReal_ge_treeBackupCoeffReal {lam pi mu : ℝ}
    (hLam0 : 0 ≤ lam) (hPi0 : 0 ≤ pi) (hPi1 : pi ≤ 1) (hMuPos : 0 < mu) (hMuLe : mu ≤ 1) :
    treeBackupCoeffReal lam pi ≤ retraceCoeffReal lam pi mu := by
  unfold treeBackupCoeffReal retraceCoeffReal; simp only [not_le.mpr hMuPos, ↓reduceIte]
  exact mul_le_mul_of_nonneg_left
    (le_min hPi1 ((le_div_iff₀ hMuPos).mpr (mul_le_of_le_one_right hPi0 hMuLe))) hLam0
theorem retraceCoeffReal_gt_treeBackupCoeffReal {lam pi mu : ℝ}
    (hLamPos : 0 < lam) (hPiPos : 0 < pi) (hPiLt1 : pi < 1) (hMuPos : 0 < mu) (hMuLt1 : mu < 1) :
    treeBackupCoeffReal lam pi < retraceCoeffReal lam pi mu := by
  unfold treeBackupCoeffReal retraceCoeffReal; simp only [not_le.mpr hMuPos, ↓reduceIte]
  have hPiMu : pi * mu < pi := by simpa only [mul_one] using mul_lt_mul_of_pos_left hMuLt1 hPiPos
  exact mul_lt_mul_of_pos_left (lt_min hPiLt1 ((lt_div_iff₀ hMuPos).mpr hPiMu)) hLamPos
def munosTraceReal (gammas coeffs features : Nat → ℝ) : Nat → ℝ
  | 0 => features 0
  | t + 1 => gammas (t + 1) * coeffs (t + 1) * munosTraceReal gammas coeffs features t +
      features (t + 1)
theorem munosTraceReal_eq_weightedSum (gammas coeffs features : Nat → ℝ) :
    ∀ t : Nat,
      munosTraceReal gammas coeffs features t =
        ∑ j ∈ Finset.range (t + 1),
          (∏ i ∈ Finset.Icc (j + 1) t, (gammas i * coeffs i)) * features j
  | 0 => by
    rw [munosTraceReal, Finset.range_one, Finset.sum_singleton,
      Finset.Icc_eq_empty (by decide), Finset.prod_empty, one_mul]
  | t + 1 => by
    rw [munosTraceReal, munosTraceReal_eq_weightedSum gammas coeffs features t, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    have hLeft :
        ∑ j ∈ Finset.range (t + 1),
          gammas (t + 1) * coeffs (t + 1) *
            ((∏ i ∈ Finset.Icc (j + 1) t, gammas i * coeffs i) * features j) =
        ∑ j ∈ Finset.range (t + 1),
          (∏ i ∈ Finset.Icc (j + 1) (t + 1), gammas i * coeffs i) * features j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hLe : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hIcc : Finset.Icc (j + 1) (t + 1) = insert (t + 1) (Finset.Icc (j + 1) t) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hNotMem : t + 1 ∉ Finset.Icc (j + 1) t := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.prod_insert hNotMem, ← mul_assoc]
    have hEmpty : Finset.Icc (t + 2) (t + 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hLeft, hEmpty, Finset.prod_empty, one_mul]
private theorem narrow_finite_of_abs_le_65536 (y : Binary64) (hFin : y.Finite)
    (hBound : |numerical64 y| ≤ 65536) : (Conversion.narrow y).Finite := by
  apply narrow_finite_of_abs_lt y hFin
  have hR : |(numerical64 y : ℝ)| ≤ (2 : ℝ) ^ (16 : Int) := by
    rw [← Rat.cast_abs]
    exact le_trans (Rat.cast_le.mpr hBound)
      (by
        rw [show (65536 : ℚ) = ((2 ^ 16 : Nat) : ℚ) from rfl, Rat.cast_natCast,
          Nat.cast_pow, Nat.cast_ofNat, zpow_ofNat])
  have h127 : (2 : ℝ) ^ (16 : Int) < (2 : ℝ) ^ (127 : Int) :=
    (zpow_lt_zpow_iff_right₀ one_lt_two).mpr (by decide : (16 : Int) < 127)
  have hC : (1 : ℝ) ≤ 2 - (2 : ℝ) ^ (-24 : Int) :=
    le_sub_iff_add_le.mpr (le_trans (add_le_add le_rfl
      (zpow_le_one_of_nonpos₀ one_le_two (by decide : (-24 : Int) ≤ 0)))
      (le_of_eq one_add_one_eq_two))
  exact lt_of_le_of_lt hR (lt_of_lt_of_le h127
    (by
      have h := mul_le_mul_of_nonneg_right hC (zpow_nonneg zero_le_two (127 : Int))
      rwa [one_mul] at h))
private theorem decoded64_eq_zero_of_numerical (z : Binary64)
    (hzFin : z.Finite) (hz0 : numerical64 z = 0) :
    ∃ s, decoded64 z = .zero s := by
  have hln : ModelNormalized Format.binary64 (decoded64 z) :=
    (model_unpack_format Format.binary64 (by decide) z.bits.toBitVec
      ((model_decoded64_finite z).mpr hzFin)).1
  cases hD : decoded64 z with
  | notANumber => rw [hD] at hln; contradiction
  | infinity s => rw [hD] at hln; contradiction
  | zero s => exact ⟨s, rfl⟩
  | finite s m e hp =>
    exfalso
    have hVal := hz0
    unfold numerical64 at hVal; rw [hD] at hVal
    cases s <;> simp only [unpackedValue, signCoefficient, mul_eq_zero,
      neg_eq_zero, one_ne_zero, false_or, Nat.cast_eq_zero] at hVal <;>
    · rcases hVal with h0 | h0
      · omega
      · exact absurd h0 (by positivity)
private theorem narrow_add_zero_widen (z : Binary64) (feature : Binary32)
    (hzFin : z.Finite) (hz0 : numerical64 z = 0) (hFeat : feature.Finite) :
    numerical32 (Conversion.narrow (z.add (Conversion.widen feature))) =
      numerical32 feature := by
  have hWF := Conversion.widen_finite feature hFeat
  obtain ⟨sz, hZeroDec⟩ := decoded64_eq_zero_of_numerical z hzFin hz0
  have hrFmt := model_unpack_format Format.binary64 (by decide)
    (Conversion.widen feature).bits.toBitVec ((model_decoded64_finite _).mpr hWF)
  have hAddProps :
      ModelNormalized Format.binary64
        (UnpackedFloat.add Format.binary64 (decoded64 z) (decoded64 (Conversion.widen feature))) ∧
      ModelFits Format.binary64
        (UnpackedFloat.add Format.binary64 (decoded64 z) (decoded64 (Conversion.widen feature))) ∧
      (UnpackedFloat.add Format.binary64
        (decoded64 z) (decoded64 (Conversion.widen feature))).isFinite = true := by
    rw [hZeroDec]
    have hrn : ModelNormalized Format.binary64 (decoded64 (Conversion.widen feature)) := hrFmt.1
    have hrFits : ModelFits Format.binary64 (decoded64 (Conversion.widen feature)) := hrFmt.2
    cases hDF : decoded64 (Conversion.widen feature) with
    | notANumber => rw [hDF] at hrn; contradiction
    | infinity _ => rw [hDF] at hrn; contradiction
    | zero sf => cases sz <;> cases sf <;> exact ⟨True.intro, True.intro, rfl⟩
    | finite _ _ _ _ =>
      rw [hDF] at hrn hrFits
      cases sz <;> exact ⟨hrn, hrFits, rfl⟩
  have hAddDec : decoded64 (z.add (Conversion.widen feature)) =
      UnpackedFloat.add Format.binary64 (decoded64 z) (decoded64 (Conversion.widen feature)) :=
    model_add64_decoded z (Conversion.widen feature) hzFin hWF hAddProps.1 hAddProps.2.1
  have hAddFin : (z.add (Conversion.widen feature)).Finite :=
    (model_decoded64_finite _).mp (hAddDec ▸ hAddProps.2.2)
  have hAddVal : ((numerical64 (z.add (Conversion.widen feature)) : ℚ) : ℝ) =
      (numerical32 feature : ℝ) := by
    have hR := binary64_add_roundNearestEven z (Conversion.widen feature) hzFin hWF hAddFin
    rw [hz0, numerical_widen_exact feature hFeat, Rat.cast_zero, zero_add] at hR
    have hEx := roundNearestEven_exact64 (Conversion.widen feature) hWF
    rw [numerical_widen_exact feature hFeat] at hEx
    rw [hR, hEx]
  have hNarrowFin : (Conversion.narrow (z.add (Conversion.widen feature))).Finite := by
    have hM : feature.magnitude ≤ 0x7f7fffff := by unfold Binary32.Finite at hFeat; omega
    have hOrd := (numerical32_magnitude_order feature ⟨0x7f7fffff⟩ hFeat (by decide)).mpr hM
    have hMaxNum : numerical32 ⟨0x7f7fffff⟩ = ((2 ^ 24 - 1 : Nat) : ℚ) * (2 : ℚ) ^ (104 : Int) := by
      change (1 : ℚ) * ((2 ^ 24 - 1 : Nat) : ℚ) * (2 : ℚ) ^ (104 : Int) = _
      rw [one_mul]
    have hAbs32 : |numerical32 feature| ≤ ((2 ^ 24 - 1 : Nat) : ℚ) * (2 : ℚ) ^ (104 : Int) := by
      have hPosMax : (0 : ℚ) ≤ ((2 ^ 24 - 1 : Nat) : ℚ) * (2 : ℚ) ^ (104 : Int) :=
        mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg zero_le_two _)
      rw [hMaxNum, abs_of_nonneg hPosMax] at hOrd
      exact hOrd
    apply narrow_finite_of_abs_lt _ hAddFin
    rw [hAddVal]
    have hR : |(numerical32 feature : ℝ)| ≤ ((2 ^ 24 - 1 : Nat) : ℝ) * (2 : ℝ) ^ (104 : Int) := by
      rw [← Rat.cast_abs]
      have hC := Rat.cast_le (K := ℝ).mpr hAbs32
      rwa [Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat] at hC
    have hEq : ((2 ^ 24 - 1 : Nat) : ℝ) * (2 : ℝ) ^ (104 : Int) =
        (2 - (2 : ℝ) ^ (-23 : Int)) * (2 : ℝ) ^ (127 : Int) := by
      have h127 : (2 : ℝ) ^ (127 : Int) = (2 : ℝ) ^ (23 : Int) * (2 : ℝ) ^ (104 : Int) := by
        rw [← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; rfl
      rw [h127, ← mul_assoc]
      congr 1
      have h24 : (2 : ℝ) * (2 : ℝ) ^ (23 : Int) = (2 : ℝ) ^ (24 : Int) := by
        rw [← zpow_one_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; rfl
      have h0 : (2 : ℝ) ^ (-23 : Int) * (2 : ℝ) ^ (23 : Int) = 1 := by
        rw [← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; exact zpow_zero 2
      rw [sub_mul, h24, h0, zpow_ofNat, Nat.cast_sub (Nat.le_of_ble_eq_true rfl), Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one]
    have hStrict : (2 - (2 : ℝ) ^ (-23 : Int)) * (2 : ℝ) ^ (127 : Int) <
        (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) :=
      mul_lt_mul_of_pos_right (sub_lt_sub_left
        ((zpow_lt_zpow_iff_right₀ one_lt_two).mpr (by decide : (-24 : Int) < -23)) 2)
        (zpow_pos zero_lt_two _)
    exact lt_of_le_of_lt (hEq ▸ hR) hStrict
  have hNR := narrow_roundNearestEven _ hAddFin hNarrowFin
  rw [hAddVal, roundNearestEven_exact32 feature hFeat] at hNR
  exact Rat.cast_inj.mp hNR
private theorem mul64_zero_right (x : Binary64) (hx : x.Finite) :
    (x.mul (Binary64.ofUInt64 0)).Finite ∧ numerical64 (x.mul (Binary64.ofUInt64 0)) = 0 := by
  have hM := binary64_mul_finite_error x (Binary64.ofUInt64 0) hx binary64_zero_finite (by
    rw [binary64_zero_numerical, mul_zero, abs_zero]; exact Nat.cast_nonneg 65536)
  have hR := binary64_mul_roundNearestEven x (Binary64.ofUInt64 0) hx binary64_zero_finite hM.1
  rw [binary64_zero_numerical, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hR
  exact ⟨hM.1, Rat.cast_eq_zero.mp hR⟩
theorem traceStepElement_initial (gamma coeff feature : Binary32) (hFeat : feature.Finite) :
    numerical32 (traceStepElement gamma coeff .zero feature) = numerical32 feature := by
  unfold traceStepElement
  let g := Acorn.Poly.unitInterval.saturate gamma
  let c := Acorn.Poly.unitInterval.saturate coeff
  obtain ⟨hGFin, hG0, hG1⟩ := (unitInterval_contains_iff g).mp
    (Acorn.Poly.unitInterval.saturate_contains gamma)
  obtain ⟨hCFin, hC0, hC1⟩ := (unitInterval_contains_iff c).mp
    (Acorn.Poly.unitInterval.saturate_contains coeff)
  have hMulGC := binary64_mul_finite_error (Conversion.widen g) (Conversion.widen c)
    (Conversion.widen_finite g hGFin) (Conversion.widen_finite c hCFin) (by
      rw [numerical_widen_exact g hGFin, numerical_widen_exact c hCFin,
        abs_of_nonneg (mul_nonneg hG0 hC0)]
      exact le_trans (le_trans (mul_le_of_le_one_left hC0 hG1) hC1)
        (Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl)))
  have hW0 : Conversion.widen Binary32.zero = Binary64.ofUInt64 0 := by decide
  rw [hW0]
  have hZ := mul64_zero_right ((Conversion.widen g).mul (Conversion.widen c)) hMulGC.1
  exact narrow_add_zero_widen _ feature hZ.1 hZ.2 hFeat
theorem traceStepElement_zeroCoeff (gamma prevTrace feature : Binary32)
    (hPrev : prevTrace.Finite) (hFeat : feature.Finite) :
    numerical32 (traceStepElement gamma .zero prevTrace feature) = numerical32 feature := by
  unfold traceStepElement
  rw [Acorn.Poly.unitInterval.saturate_identity .zero unitInterval_zero]
  let g := Acorn.Poly.unitInterval.saturate gamma
  have hGFin := ((unitInterval_contains_iff g).mp
    (Acorn.Poly.unitInterval.saturate_contains gamma)).1
  have hW0 : Conversion.widen Binary32.zero = Binary64.ofUInt64 0 := by decide
  rw [hW0]
  have hGC0 := mul64_zero_right (Conversion.widen g) (Conversion.widen_finite g hGFin)
  have hWP := Conversion.widen_finite prevTrace hPrev
  have hProd := binary64_mul_finite_error _ (Conversion.widen prevTrace) hGC0.1 hWP (by
    rw [hGC0.2, zero_mul, abs_zero]; exact Nat.cast_nonneg 65536)
  have hProd0 : numerical64 (((Conversion.widen g).mul (Binary64.ofUInt64 0)).mul
      (Conversion.widen prevTrace)) = 0 := by
    have hR := binary64_mul_roundNearestEven _ (Conversion.widen prevTrace) hGC0.1 hWP hProd.1
    rw [hGC0.2, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
    exact Rat.cast_eq_zero.mp hR
  exact narrow_add_zero_widen _ feature hProd.1 hProd0 hFeat
theorem traceStepElement_finite (gamma coeff prevTrace feature : Binary32)
    (hPrev : prevTrace.Finite) (hFeat : feature.Finite)
    (hBound : |numerical32 prevTrace| + |numerical32 feature| ≤ 32768) :
    (traceStepElement gamma coeff prevTrace feature).Finite := by
  unfold traceStepElement
  let g := Acorn.Poly.unitInterval.saturate gamma
  let c := Acorn.Poly.unitInterval.saturate coeff
  obtain ⟨hGFin, hG0, hG1⟩ := (unitInterval_contains_iff g).mp
    (Acorn.Poly.unitInterval.saturate_contains gamma)
  obtain ⟨hCFin, hC0, hC1⟩ := (unitInterval_contains_iff c).mp
    (Acorn.Poly.unitInterval.saturate_contains coeff)
  let gc := (Conversion.widen g).mul (Conversion.widen c)
  have hProdGC := binary64_mul_finite_error (Conversion.widen g) (Conversion.widen c)
    (Conversion.widen_finite g hGFin) (Conversion.widen_finite c hCFin) (by
      rw [numerical_widen_exact g hGFin, numerical_widen_exact c hCFin,
        abs_of_nonneg (mul_nonneg hG0 hC0)]
      exact le_trans (le_trans (mul_le_of_le_one_left hC0 hG1) hC1)
        (Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl)))
  have hGCBound : |numerical64 gc| ≤ 1 + 1 / 137438953472 := by
    have h1 := hProdGC.2
    rw [numerical_widen_exact g hGFin, numerical_widen_exact c hCFin] at h1
    exact abs_of_sub_le h1 (by
      rw [abs_of_nonneg (mul_nonneg hG0 hC0)]
      exact le_trans (mul_le_of_le_one_left hC0 hG1) hC1)
  have hPrevAbs : |numerical32 prevTrace| ≤ 32768 :=
    le_trans (le_add_of_nonneg_right (abs_nonneg (numerical32 feature))) hBound
  let dec := gc.mul (Conversion.widen prevTrace)
  have hDecMul := binary64_mul_finite_error gc (Conversion.widen prevTrace)
    hProdGC.1 (Conversion.widen_finite prevTrace hPrev) (by
      rw [abs_mul, numerical_widen_exact prevTrace hPrev]
      exact le_trans
        (mul_le_mul hGCBound hPrevAbs (abs_nonneg _) (le_trans (abs_nonneg _) hGCBound))
        (by norm_num))
  have hDecAbs : |numerical64 dec| ≤ |numerical32 prevTrace| + 1 := by
    have h1 := hDecMul.2; rw [numerical_widen_exact prevTrace hPrev] at h1
    have hM := abs_of_sub_le h1 (le_refl _)
    rw [abs_mul] at hM
    have hMul := mul_le_mul_of_nonneg_right hGCBound (abs_nonneg (numerical32 prevTrace))
    rw [add_mul, one_mul] at hMul
    refine le_trans hM (le_trans (add_le_add hMul le_rfl) ?_)
    rw [add_assoc]
    exact add_le_add le_rfl (le_trans
      (add_le_add (mul_le_mul_of_nonneg_left hPrevAbs (by norm_num)) le_rfl) (by norm_num))
  let res := dec.add (Conversion.widen feature)
  have hAdd := binary64_add_finite_error dec (Conversion.widen feature)
    hDecMul.1 (Conversion.widen_finite feature hFeat) (by
      rw [numerical_widen_exact feature hFeat]
      refine le_trans (abs_add_le _ _) (le_trans (add_le_add hDecAbs le_rfl) ?_)
      rw [add_right_comm]
      exact le_trans (add_le_add hBound le_rfl) (by norm_num))
  apply narrow_finite_of_abs_le_65536 res hAdd.1
  have hErr := hAdd.2; rw [numerical_widen_exact feature hFeat] at hErr
  have hS := abs_of_sub_le hErr (abs_add_le (numerical64 dec) (numerical32 feature))
  refine le_trans hS (le_trans (add_le_add (add_le_add hDecAbs le_rfl) le_rfl) ?_)
  rw [add_right_comm |numerical32 prevTrace|]
  exact le_trans (add_le_add (add_le_add hBound le_rfl) le_rfl) (by norm_num)
theorem streamingTraceStep_finite {dim : Nat} (gamma coeff : Binary32)
    (prevTrace features : Vector Binary32 dim)
    (hPrev : ∀ idx : Fin dim, (prevTrace.get idx).Finite)
    (hFeat : ∀ idx : Fin dim, (features.get idx).Finite)
    (hBound : ∀ idx : Fin dim,
      |numerical32 (prevTrace.get idx)| + |numerical32 (features.get idx)| ≤ 32768) :
    ∀ idx : Fin dim, ((streamingTraceStep gamma coeff prevTrace features).get idx).Finite := by
  intro idx; rw [streamingTraceStep_get]
  exact traceStepElement_finite gamma coeff (prevTrace.get idx) (features.get idx)
    (hPrev idx) (hFeat idx) (hBound idx)
theorem slot_alpha_unit {cfg : RealSwiftTdConfig} (slot : Slot cfg) :
    slot.alpha.Finite ∧ 0 ≤ numerical32 slot.alpha ∧ numerical32 slot.alpha ≤ 1 := by
  have hBetaFin : slot.beta.value.Finite := slot.beta.legal.1
  have hBetaLe0 : numerical32 slot.beta.value ≤ 0 := by
    have h := (numerical32_order slot.beta.value .zero hBetaFin binary32_zero_finite).mpr
      (le_trans slot.beta.legal.2.2 cfg.betaUpperNonpos)
    rwa [binary32_zero_numerical] at h
  have hWord : (Portable.exp slot.beta.value).bits.toNat ≤ 0x3f800000 :=
    exp_nonpositive_unit slot.beta.value hBetaFin hBetaLe0
  rw [slot.alphaEq]
  let a := Portable.exp slot.beta.value
  have hFin : a.Finite :=
    Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt hWord (by decide))
  have hSign : a.bits &&& 0x80000000 = 0 := by
    apply UInt32.toNat.inj
    rw [word32_sign_exact,
      Nat.div_eq_of_lt (Nat.lt_of_le_of_lt hWord (by decide)), Nat.zero_mul]; rfl
  have hMag : a.magnitude ≤ 0x3f800000 := le_trans Nat.and_le_left hWord
  have hKey : a.key = (a.magnitude : Int) := by
    simp only [Binary32.key_eq_negative, Binary32.negative, hSign, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
  have hLo := (numerical32_order .zero a binary32_zero_finite hFin).mpr
    (by rw [hKey]; exact Int.natCast_nonneg a.magnitude)
  have hHi := (numerical32_order a .one hFin binary32_one_finite).mpr
    (by rw [hKey]; exact Int.ofNat_le.mpr hMag)
  rw [binary32_zero_numerical] at hLo; rw [binary32_one_numerical] at hHi
  exact ⟨hFin, hLo, hHi⟩
private theorem list_map_sum_abs_le {α : Type} (f : α → ℚ) (B : ℚ) (xs : List α)
    (h : ∀ x ∈ xs, |f x| ≤ B) : |(xs.map f).sum| ≤ (xs.length : ℚ) * B := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, abs_zero, List.length_nil, Nat.cast_zero,
      zero_mul, le_refl]
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul, add_comm ((rest.length : ℚ) * B) B]
    exact le_trans (abs_add_le (f x) (rest.map f).sum)
      (add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))))
private theorem list_map_sub_sum_abs_le {α : Type} (f g : α → ℚ) (B : ℚ) (xs : List α)
    (h : ∀ x ∈ xs, |f x - g x| ≤ B) :
    |(xs.map f).sum - (xs.map g).sum| ≤ (xs.length : ℚ) * B := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, sub_self, abs_zero, List.length_nil,
      Nat.cast_zero, zero_mul, le_refl]
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_sub_add_comm, add_mul, one_mul, add_comm ((rest.length : ℚ) * B) B]
    exact le_trans (abs_add_le (f x - g x) ((rest.map f).sum - (rest.map g).sum))
      (add_le_add (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))))
private theorem foldl_add64_finite_error {α : Type} (term : α → Binary64) (M : ℚ) (hM0 : 0 ≤ M)
    (items : List α)
    (hTerms : ∀ x ∈ items, (term x).Finite ∧ |numerical64 (term x)| ≤ M)
    (acc : Binary64) (hAccFin : acc.Finite) (exactAcc errAcc : ℚ)
    (hAccErr : |numerical64 acc - exactAcc| ≤ errAcc)
    (hHeadroom : |exactAcc| + errAcc + (items.length : ℚ) * (M + 1 / 137438953472) ≤ 65536) :
    (items.foldl (fun a x => a.add (term x)) acc).Finite ∧
      |numerical64 (items.foldl (fun a x => a.add (term x)) acc) -
        (exactAcc + (items.map fun x => numerical64 (term x)).sum)| ≤
        errAcc + (items.length : ℚ) * (1 / 137438953472) := by
  induction items generalizing acc exactAcc errAcc with
  | nil =>
    simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero, List.length_nil,
      Nat.cast_zero, zero_mul]
    exact ⟨hAccFin, hAccErr⟩
  | cons head tail ih =>
    have hHead := hTerms head List.mem_cons_self
    have hTail : ∀ x ∈ tail, (term x).Finite ∧ |numerical64 (term x)| ≤ M :=
      fun x hx => hTerms x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hHeadroom
    have hAccAbs : |numerical64 acc| ≤ |exactAcc| + errAcc := abs_of_sub_le hAccErr (le_refl _)
    have hSumBound : |numerical64 acc + numerical64 (term head)| ≤ 65536 := by
      have hTailNonneg : (0 : ℚ) ≤ (tail.length : ℚ) * (M + 1 / 137438953472) :=
        mul_nonneg (Nat.cast_nonneg _) (add_nonneg hM0 (by norm_num))
      refine le_trans (abs_add_le _ _) (le_trans (add_le_add hAccAbs hHead.2) ?_)
      have h1 : |exactAcc| + errAcc + M ≤
          |exactAcc| + errAcc + ((tail.length : ℚ) * (M + 1 / 137438953472) +
            (M + 1 / 137438953472)) :=
        add_le_add le_rfl (le_trans (le_add_of_nonneg_right (by norm_num))
          (le_add_of_nonneg_left hTailNonneg))
      exact le_trans h1 hHeadroom
    have hStep := binary64_add_finite_error acc (term head) hAccFin hHead.1 hSumBound
    have hNextErr : |numerical64 (acc.add (term head)) - (exactAcc + numerical64 (term head))| ≤
        errAcc + 1 / 137438953472 := by
      have hSplit : numerical64 (acc.add (term head)) - (exactAcc + numerical64 (term head)) =
          (numerical64 (acc.add (term head)) - (numerical64 acc + numerical64 (term head))) +
          (numerical64 acc - exactAcc) := by
        rw [add_comm exactAcc, sub_add_eq_sub_sub, add_comm (numerical64 acc),
          sub_add_eq_sub_sub, sub_add_sub_cancel]
      rw [hSplit, add_comm errAcc]
      exact le_trans (abs_add_le _ _) (add_le_add hStep.2 hAccErr)
    have hNextHeadroom :
        |exactAcc + numerical64 (term head)| + (errAcc + 1 / 137438953472) +
          (tail.length : ℚ) * (M + 1 / 137438953472) ≤ 65536 := by
      refine le_trans (add_le_add (add_le_add (le_trans (abs_add_le _ _)
        (add_le_add le_rfl hHead.2)) le_rfl) le_rfl) ?_
      have hEq : |exactAcc| + M + (errAcc + 1 / 137438953472) +
          (tail.length : ℚ) * (M + 1 / 137438953472) =
          |exactAcc| + errAcc +
            ((tail.length : ℚ) * (M + 1 / 137438953472) + (M + 1 / 137438953472)) := by
        rw [← add_assoc (|exactAcc| + M), add_right_comm |exactAcc| M errAcc,
          add_assoc (|exactAcc| + errAcc), add_assoc (|exactAcc| + errAcc),
          add_comm (M + 1 / 137438953472 : ℚ)]
      exact hEq ▸ hHeadroom
    have hRes := ih hTail (acc.add (term head)) hStep.1 (exactAcc + numerical64 (term head))
      (errAcc + 1 / 137438953472) hNextErr hNextHeadroom
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one]
    refine ⟨hRes.1, ?_⟩
    rw [← add_assoc exactAcc, add_mul, one_mul, add_comm ((tail.length : ℚ) * _), ← add_assoc]
    exact hRes.2
theorem dotProduct64_finite_error {dim : Nat} (left right : Vector Binary32 dim) (L R : ℚ)
    (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hLeft : ∀ i : Fin dim, (left.get i).Finite ∧ |numerical32 (left.get i)| ≤ L)
    (hRight : ∀ i : Fin dim, (right.get i).Finite ∧ |numerical32 (right.get i)| ≤ R)
    (hTermLe : L * R ≤ 65536)
    (hHeadroom : (dim : ℚ) * (L * R + 1 / 68719476736) ≤ 65536) :
    (dotProduct64 left right).Finite ∧
      |numerical64 (dotProduct64 left right) -
        ((List.finRange dim).map fun i => numerical32 (left.get i) * numerical32 (right.get i)).sum|
        ≤ (dim : ℚ) * (1 / 68719476736) ∧
      |numerical64 (dotProduct64 left right)| ≤ (dim : ℚ) * (L * R + 1 / 68719476736) := by
  let term : Fin dim → Binary64 := fun i =>
    (Conversion.widen (left.get i)).mul (Conversion.widen (right.get i))
  have hTerms : ∀ i ∈ List.finRange dim,
      (term i).Finite ∧
        |numerical64 (term i) - numerical32 (left.get i) * numerical32 (right.get i)| ≤
          1 / 137438953472 ∧
        |numerical64 (term i)| ≤ L * R + 1 / 137438953472 := by
    intro i _
    have hLF := (hLeft i).1; have hRF := (hRight i).1
    have hProdBound : |numerical32 (left.get i) * numerical32 (right.get i)| ≤ L * R := by
      rw [abs_mul]; exact mul_le_mul (hLeft i).2 (hRight i).2 (abs_nonneg _) hL0
    have hMul := binary64_mul_finite_error
      (Conversion.widen (left.get i)) (Conversion.widen (right.get i))
      (Conversion.widen_finite _ hLF) (Conversion.widen_finite _ hRF) (by
        rw [numerical_widen_exact _ hLF, numerical_widen_exact _ hRF]
        exact le_trans hProdBound hTermLe)
    have hErr : |numerical64 (term i) - numerical32 (left.get i) * numerical32 (right.get i)| ≤
        1 / 137438953472 := by
      simpa only [term, numerical_widen_exact _ hLF, numerical_widen_exact _ hRF] using hMul.2
    exact ⟨hMul.1, hErr, abs_of_sub_le hErr hProdBound⟩
  have hFold := foldl_add64_finite_error term (L * R + 1 / 137438953472)
    (add_nonneg (mul_nonneg hL0 hR0) (by norm_num))
    (List.finRange dim) (fun i hi => ⟨(hTerms i hi).1, (hTerms i hi).2.2⟩)
    (Binary64.ofUInt64 0) binary64_zero_finite 0 0
    (by rw [binary64_zero_numerical, sub_self, abs_zero])
    (by
      simp only [abs_zero, zero_add, List.length_finRange]
      rwa [add_assoc, show (1 / 137438953472 : ℚ) + 1 / 137438953472 = 1 / 68719476736 by norm_num])
  rw [dotProduct64_def]
  let foldVal := (List.finRange dim).foldl (fun acc idx => acc.add (term idx)) (Binary64.ofUInt64 0)
  have hSumErr := list_map_sub_sum_abs_le (fun i => numerical64 (term i))
    (fun i => numerical32 (left.get i) * numerical32 (right.get i))
    (1 / 137438953472) (List.finRange dim) (fun i hi => (hTerms i hi).2.1)
  have hExactSumBound := list_map_sum_abs_le
    (fun i => numerical32 (left.get i) * numerical32 (right.get i))
    (L * R) (List.finRange dim) (fun i _ => by
      rw [abs_mul]; exact mul_le_mul (hLeft i).2 (hRight i).2 (abs_nonneg _) hL0)
  simp only [List.length_finRange, zero_add] at hFold hSumErr hExactSumBound
  have hTotalErr :
      |numerical64 foldVal -
        ((List.finRange dim).map fun i => numerical32 (left.get i) * numerical32 (right.get i)).sum|
        ≤ (dim : ℚ) * (1 / 68719476736) := by
    have hSplit :
        numerical64 foldVal -
          ((List.finRange dim).map fun i =>
            numerical32 (left.get i) * numerical32 (right.get i)).sum =
        (numerical64 foldVal - ((List.finRange dim).map fun i => numerical64 (term i)).sum) +
        (((List.finRange dim).map fun i => numerical64 (term i)).sum -
          ((List.finRange dim).map fun i =>
            numerical32 (left.get i) * numerical32 (right.get i)).sum) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [hSplit]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add hFold.2 hSumErr) ?_)
    rw [← mul_add, show (1 / 137438953472 : ℚ) + 1 / 137438953472 = 1 / 68719476736 by norm_num]
  have hAbsBound : |numerical64 foldVal| ≤ (dim : ℚ) * (L * R + 1 / 68719476736) := by
    rw [mul_add]; exact abs_of_sub_le hTotalErr hExactSumBound
  exact ⟨hFold.1, hTotalErr, hAbsBound⟩
theorem dotProduct32_finite {dim : Nat} (left right : Vector Binary32 dim) (L R : ℚ)
    (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hLeft : ∀ i : Fin dim, (left.get i).Finite ∧ |numerical32 (left.get i)| ≤ L)
    (hRight : ∀ i : Fin dim, (right.get i).Finite ∧ |numerical32 (right.get i)| ≤ R)
    (hTermLe : L * R ≤ 65536)
    (hHeadroom : (dim : ℚ) * (L * R + 1 / 68719476736) ≤ 65536) :
    (dotProduct32 left right).Finite ∧ ¬(dotProduct32 left right).IsNaN ∧
      |numerical32 (dotProduct32 left right)| ≤ (dim : ℚ) * (L * R + 1 / 68719476736) + 1 := by
  obtain ⟨hFin64, _, hAbs64⟩ := dotProduct64_finite_error left right L R hL0 hR0 hLeft hRight
    hTermLe hHeadroom
  rw [dotProduct32_def]
  let d := dotProduct64 left right
  have hFin32 : (Conversion.narrow d).Finite :=
    narrow_finite_of_abs_le_65536 d hFin64 (le_trans hAbs64 hHeadroom)
  have hNotNaN : ¬(Conversion.narrow d).IsNaN := by
    rw [← Binary32.isNaN_iff, Binary32.finite_not_nan _ hFin32]; exact Bool.noConfusion
  have hNR := narrow_roundNearestEven d hFin64 hFin32
  have hErrR : |((numerical32 (Conversion.narrow d) : ℚ) : ℝ) - (numerical64 d : ℝ)| ≤ 1 := by
    rw [hNR]
    have hErr := roundNearestEven_half_ulp Format.binary32 (numerical64 d : ℝ)
    have hAbsR : |(numerical64 d : ℝ)| ≤ (2 : ℝ) ^ (16 : Int) := by
      rw [← Rat.cast_abs]
      exact le_trans (Rat.cast_le.mpr (le_trans hAbs64 hHeadroom))
        (by
          rw [show (65536 : ℚ) = ((2 ^ 16 : Nat) : ℚ) from rfl, Rat.cast_natCast,
            Nat.cast_pow, Nat.cast_ofNat, zpow_ofNat])
    have hU := ulp_mono Format.binary32 (abs_nonneg _) hAbsR
    rw [ulp_abs, ulp_zpow] at hU
    have hU2 : ulp Format.binary32 (numerical64 d : ℝ) ≤ 2 :=
      le_trans hU (zpow_le_zpow_right₀ one_le_two (by decide : (-7 : Int) ≤ 1) |>.trans_eq
        (zpow_one 2))
    exact le_trans hErr ((div_le_div_of_nonneg_right hU2 zero_le_two).trans_eq
      (div_self two_ne_zero))
  have hErrQ : |numerical32 (Conversion.narrow d) - numerical64 d| ≤ 1 :=
    (Rat.cast_le (K := ℝ)).mp (by rw [Rat.cast_abs, Rat.cast_sub, Rat.cast_one]; exact hErrR)
  exact ⟨hFin32, hNotNaN, abs_of_sub_le hErrQ hAbs64⟩
theorem tdError_finite (reward gamma nextValue prevValue : Binary32)
    (hRew : reward.Finite) (hNext : nextValue.Finite) (hPrev : prevValue.Finite)
    (hBound : |numerical32 reward| + |numerical32 nextValue| + |numerical32 prevValue| ≤ 32768) :
    (tdError reward gamma nextValue prevValue).Finite ∧
      ¬(tdError reward gamma nextValue prevValue).IsNaN := by
  unfold tdError
  let g := Acorn.Poly.unitInterval.saturate gamma
  obtain ⟨hGFin, hG0, hG1⟩ := (unitInterval_contains_iff g).mp
    (Acorn.Poly.unitInterval.saturate_contains gamma)
  have hNAbs : |numerical32 nextValue| ≤ 32768 :=
    le_trans (le_add_of_nonneg_left (abs_nonneg (numerical32 reward)))
      (le_trans (le_add_of_nonneg_right (abs_nonneg (numerical32 prevValue))) hBound)
  let gn := (Conversion.widen g).mul (Conversion.widen nextValue)
  have hGN := binary64_mul_finite_error (Conversion.widen g) (Conversion.widen nextValue)
    (Conversion.widen_finite g hGFin) (Conversion.widen_finite nextValue hNext) (by
      rw [numerical_widen_exact g hGFin, numerical_widen_exact nextValue hNext, abs_mul,
        abs_of_nonneg hG0]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg (numerical32 nextValue)) hG1)
        (le_trans hNAbs (Nat.cast_le.mpr (Nat.le_of_ble_eq_true rfl))))
  have hGNAbs : |numerical64 gn| ≤ |numerical32 nextValue| + 1 / 137438953472 := by
    have h1 := hGN.2
    rw [numerical_widen_exact g hGFin, numerical_widen_exact nextValue hNext] at h1
    have hM := abs_of_sub_le h1 (le_refl _)
    rw [abs_mul, abs_of_nonneg hG0] at hM
    exact le_trans hM
      (add_le_add (mul_le_of_le_one_left (abs_nonneg (numerical32 nextValue)) hG1) le_rfl)
  let rgn := (Conversion.widen reward).add gn
  have hRGN := binary64_add_finite_error (Conversion.widen reward) gn
    (Conversion.widen_finite reward hRew) hGN.1 (by
      rw [numerical_widen_exact reward hRew]
      refine le_trans (abs_add_le _ _) (le_trans (add_le_add le_rfl hGNAbs) ?_)
      rw [← add_assoc]
      exact le_trans (add_le_add (le_trans
        (le_add_of_nonneg_right (abs_nonneg (numerical32 prevValue))) hBound) le_rfl)
        (by norm_num))
  have hRGNAbs : |numerical64 rgn| ≤
      |numerical32 reward| + |numerical32 nextValue| + 1 / 68719476736 := by
    have h1 := hRGN.2; rw [numerical_widen_exact reward hRew] at h1
    refine le_trans (abs_of_sub_le h1 (abs_add_le (numerical32 reward) (numerical64 gn))) ?_
    refine le_trans (add_le_add (add_le_add le_rfl hGNAbs) le_rfl) ?_
    rw [← add_assoc, add_assoc (|numerical32 reward| + |numerical32 nextValue|),
      show (1 / 137438953472 : ℚ) + 1 / 137438953472 = 1 / 68719476736 by norm_num]
  let diff := rgn.sub (Conversion.widen prevValue)
  have hSub := binary64_sub_finite_error rgn (Conversion.widen prevValue)
    hRGN.1 (Conversion.widen_finite prevValue hPrev) (by
      rw [numerical_widen_exact prevValue hPrev]
      refine le_trans (abs_sub _ _) (le_trans (add_le_add hRGNAbs le_rfl) ?_)
      rw [add_right_comm]
      exact le_trans (add_le_add hBound le_rfl) (by norm_num))
  have hFin32 : (Conversion.narrow diff).Finite := by
    apply narrow_finite_of_abs_le_65536 diff hSub.1
    have hErr := hSub.2; rw [numerical_widen_exact prevValue hPrev] at hErr
    refine le_trans (abs_of_sub_le hErr (abs_sub (numerical64 rgn) (numerical32 prevValue))) ?_
    refine le_trans (add_le_add (add_le_add hRGNAbs le_rfl) le_rfl) ?_
    rw [add_right_comm (|numerical32 reward| + |numerical32 nextValue|)]
    exact le_trans (add_le_add (add_le_add hBound le_rfl) le_rfl) (by norm_num)
  refine ⟨hFin32, ?_⟩
  rw [← Binary32.isNaN_iff, Binary32.finite_not_nan _ hFin32]; exact Bool.noConfusion
def SlotAllFinite {cfg : RealSwiftTdConfig} (slot : Slot cfg) : Prop :=
  slot.weight.value.Finite ∧ slot.beta.value.Finite ∧ slot.alpha.Finite ∧
  slot.z.value.Finite ∧ slot.zDelta.value.Finite ∧ slot.zBar.value.Finite ∧
  slot.p.value.Finite ∧ slot.h.value.Finite ∧ slot.hOld.value.Finite ∧
  slot.hTemp.value.Finite ∧ slot.deltaWeight.value.Finite
theorem slot_allFinite {cfg : RealSwiftTdConfig} (slot : Slot cfg) : SlotAllFinite slot :=
  ⟨slot.weight.legal.1, slot.beta.legal.1, (slot_alpha_unit slot).1, slot.z.legal.1,
    slot.zDelta.legal.1, slot.zBar.legal.1, slot.p.legal.1, slot.h.legal.1, slot.hOld.legal.1,
    slot.hTemp.legal.1, slot.deltaWeight.legal.1⟩
def RealSwiftTdAllFinite {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) : Prop :=
  (∀ idx : Fin dim, SlotAllFinite (state.slots.get idx)) ∧
    state.vOld.value.Finite ∧ state.vDelta.value.Finite
theorem realSwiftTd_allFinite {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) : RealSwiftTdAllFinite state :=
  ⟨fun idx => slot_allFinite (state.slots.get idx), state.vOld.legal.1, state.vDelta.legal.1⟩
theorem symmetric32_abs_le (domain : Symmetric32) (x : Bounded32 domain.range) :
    |numerical32 x.value| ≤ |numerical32 domain.range.upper| := by
  have hMagEq : domain.range.lower.magnitude = domain.range.upper.magnitude := by
    rw [domain.symmetric]; unfold Binary32.magnitude Binary32.negate
    have hMask : (domain.range.upper.bits ^^^ 0x80000000) &&& 0x7fffffff =
        domain.range.upper.bits &&& 0x7fffffff := by
      apply UInt32.toNat.inj
      change ((domain.range.upper.bits.toNat ^^^ 2 ^ 31) &&& (2 ^ 31 - 1)) =
        (domain.range.upper.bits.toNat &&& (2 ^ 31 - 1))
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
    rw [hMask]
  have hMagLe : x.value.magnitude ≤ domain.range.upper.magnitude := by
    have hLo := x.legal.2.1; have hHi := x.legal.2.2
    rw [Binary32.key_eq_negative, Binary32.key_eq_negative] at hLo hHi
    cases hX : x.value.negative
    · rw [hX] at hHi
      cases hU : domain.range.upper.negative
      · rw [hU] at hHi; exact Int.ofNat_le.mp hHi
      · rw [hU] at hHi
        have h0 : (x.value.magnitude : Int) ≤ 0 :=
          le_trans hHi (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _))
        exact (Nat.eq_zero_of_le_zero (Int.ofNat_le.mp h0)) ▸ Nat.zero_le _
    · rw [hX] at hLo
      have hNegLe : -(domain.range.upper.magnitude : Int) ≤ -(x.value.magnitude : Int) := by
        rw [← hMagEq]
        cases hL : domain.range.lower.negative
        · rw [hL] at hLo
          exact le_trans (le_trans (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _))
            (Int.natCast_nonneg _)) hLo
        · rw [hL] at hLo; exact hLo
      exact Int.ofNat_le.mp (Int.le_of_neg_le_neg hNegLe)
  exact (numerical32_magnitude_order x.value domain.range.upper x.legal.1
    domain.range.upperFinite).mpr hMagLe
theorem realSwiftTd_predict_finite {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) (features : Vector Binary32 dim) (F : ℚ) (hF0 : 0 ≤ F)
    (hFeat : ∀ idx : Fin dim, (features.get idx).Finite ∧ |numerical32 (features.get idx)| ≤ F)
    (hTermLe : |numerical32 cfg.weightBound.range.upper| * F ≤ 65536)
    (hHeadroom :
      (dim : ℚ) * (|numerical32 cfg.weightBound.range.upper| * F + 1 / 68719476736) ≤ 65536) :
    (state.predict features).Finite ∧ ¬(state.predict features).IsNaN ∧
      |numerical32 (state.predict features)| ≤
        (dim : ℚ) * (|numerical32 cfg.weightBound.range.upper| * F + 1 / 68719476736) + 1 := by
  rw [RealSwiftTdState.predict_eq_dotProduct32]
  apply dotProduct32_finite (state.slots.map fun s => s.weight.value) features
    |numerical32 cfg.weightBound.range.upper| F (abs_nonneg _) hF0 _ hFeat hTermLe hHeadroom
  intro i
  have hGet : (state.slots.map fun s => s.weight.value).get i =
      (state.slots.get i).weight.value := by
    change (state.slots.map fun s => s.weight.value)[i.val]'i.isLt = _; rw [Vector.getElem_map]; rfl
  rw [hGet]; exact ⟨(state.slots.get i).weight.legal.1, symmetric32_abs_le cfg.weightBound _⟩
theorem realSwiftTd_step_finite_nanFree {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) (features : Vector Binary32 dim)
    (reward gamma targetProb behaviorProb : Binary32) (mode : TraceMode)
    (F R : ℚ) (hF0 : 0 ≤ F)
    (hFeat : ∀ idx : Fin dim, (features.get idx).Finite ∧ |numerical32 (features.get idx)| ≤ F)
    (hRew : reward.Finite ∧ |numerical32 reward| ≤ R)
    (hTermLe : |numerical32 cfg.weightBound.range.upper| * F ≤ 65536)
    (hHeadroom :
      (dim : ℚ) * (|numerical32 cfg.weightBound.range.upper| * F + 1 / 68719476736) ≤ 65536)
    (hTdBound :
      R + ((dim : ℚ) * (|numerical32 cfg.weightBound.range.upper| * F + 1 / 68719476736) + 1) +
        |numerical32 cfg.valueBound.range.upper| ≤ 32768) :
    let res := state.step features reward gamma targetProb behaviorProb mode
    res.2.value.Finite ∧ ¬res.2.value.IsNaN ∧
    res.2.tdError.Finite ∧ ¬res.2.tdError.IsNaN ∧
    res.2.traceCoeff.Finite ∧ ¬res.2.traceCoeff.IsNaN ∧
    0 ≤ numerical32 res.2.traceCoeff ∧ numerical32 res.2.traceCoeff ≤ 1 ∧
    RealSwiftTdAllFinite res.1 := by
  simp only [RealSwiftTdState.step, RealSwiftTdState.stepCosted, CostedWith.bind_val,
    CostedWith.op_val]
  have hPred := realSwiftTd_predict_finite state features F hF0 hFeat hTermLe hHeadroom
  have hTd := tdError_finite reward gamma (state.predict features) state.vOld.value
    hRew.1 hPred.1 state.vOld.legal.1
    (le_trans (add_le_add (add_le_add hRew.2 hPred.2.2)
      (symmetric32_abs_le cfg.valueBound state.vOld)) hTdBound)
  have hCoeff := (unitInterval_contains_iff _).mp
    (traceCoeff_contains mode cfg.lambda.value targetProb behaviorProb)
  have hCoeffNotNaN : ¬(traceCoeff mode cfg.lambda.value targetProb behaviorProb).IsNaN := by
    rw [← Binary32.isNaN_iff, Binary32.finite_not_nan _ hCoeff.1]; exact Bool.noConfusion
  exact ⟨hPred.1, hPred.2.1, hTd.1, hTd.2, hCoeff.1, hCoeffNotNaN, hCoeff.2.1, hCoeff.2.2,
    realSwiftTd_allFinite _⟩

private theorem secondLoopSlot_weight_deltaWeight (cfg : RealSwiftTdConfig) (overshoot : Bool)
    (scale oneSubT : Binary32) (slot : Slot cfg) (phi : Binary32) :
    (secondLoopSlot cfg overshoot scale oneSubT slot phi).weight = slot.weight ∧
      (secondLoopSlot cfg overshoot scale oneSubT slot phi).deltaWeight = slot.deltaWeight := by
  unfold secondLoopSlot; split <;> exact ⟨rfl, rfl⟩

private theorem secondLoopCosted_slot_wd {cfg : RealSwiftTdConfig} {dim : Nat}
    (st : RealSwiftTdState cfg dim) (features : Vector Binary32 dim) (idx : Fin dim) :
    ((st.secondLoopCosted features).val.1.slots.get idx).weight = (st.slots.get idx).weight ∧
    ((st.secondLoopCosted features).val.1.slots.get idx).deltaWeight =
      (st.slots.get idx).deltaWeight := by
  unfold RealSwiftTdState.secondLoopCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.mapFinIdx_val]
  have hAt : ∀ f : (i : Nat) → Slot cfg → i < dim → Slot cfg,
      (st.slots.mapFinIdx f).get idx = f idx.val (st.slots.get idx) idx.isLt := by
    intro f; change (st.slots.mapFinIdx f)[idx.val]'idx.isLt = _
    rw [Vector.getElem_mapFinIdx]; rfl
  rw [hAt]; exact secondLoopSlot_weight_deltaWeight cfg _ _ _ _ _
private theorem firstLoopCosted_slot_wd {cfg : RealSwiftTdConfig} {dim : Nat}
    (st : RealSwiftTdState cfg dim) (delta vDelta decay stepWeight : Binary32)
    (hZ : stepWeight.magnitudeEq 0 = true) (idx : Fin dim) :
    ((st.firstLoopCosted delta vDelta decay stepWeight).val.slots.get idx).weight =
      (st.slots.get idx).weight ∧
    ((st.firstLoopCosted delta vDelta decay stepWeight).val.slots.get idx).deltaWeight.value =
      .zero := by
  unfold RealSwiftTdState.firstLoopCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.pure_val, CostedWith.mapVector_val]
  have hAt : ∀ f : Slot cfg → Slot cfg, (st.slots.map f).get idx = f (st.slots.get idx) := by
    intro f; change (st.slots.map f)[idx.val]'idx.isLt = _; rw [Vector.getElem_map]; rfl
  rw [hAt]; unfold firstLoopSlot; rw [hZ]; exact ⟨rfl, rfl⟩
theorem realSwiftTd_step_offpolicy_current_weighted {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) (features : Vector Binary32 dim)
    (reward gamma targetProb behaviorProb : Binary32) (mode : TraceMode)
    (hZeroWeight : (currentStepWeight mode targetProb behaviorProb).magnitudeEq 0 = true)
    (idx : Fin dim) :
    let res := (state.stepCosted features reward gamma targetProb behaviorProb mode).val
    (res.1.slots.get idx).weight = (state.slots.get idx).weight ∧
      ((res.1.slots.get idx).deltaWeight).value = .zero := by
  unfold RealSwiftTdState.stepCosted; simp only [CostedWith.bind_val, CostedWith.op_val]
  refine ⟨?_, ?_⟩
  · exact (secondLoopCosted_slot_wd _ features idx).1.trans
      (firstLoopCosted_slot_wd state _ _ _ _ hZeroWeight idx).1
  · exact (congrArg Bounded32.value (secondLoopCosted_slot_wd _ features idx).2).trans
      (firstLoopCosted_slot_wd state _ _ _ _ hZeroWeight idx).2

theorem realSwiftTd_step_zeroTargetProb_noWeightUpdate {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) (features : Vector Binary32 dim)
    (reward gamma behaviorProb : Binary32) (mode : TraceMode) (hOff : mode ≠ .onPolicy)
    (idx : Fin dim) :
    let res := (state.stepCosted features reward gamma .zero behaviorProb mode).val
    (res.1.slots.get idx).weight = (state.slots.get idx).weight ∧
      ((res.1.slots.get idx).deltaWeight).value = .zero :=
  realSwiftTd_step_offpolicy_current_weighted state features reward gamma .zero behaviorProb mode
    (by rw [currentStepWeight_zero_targetProb mode hOff behaviorProb]; decide) idx

theorem legalActions_mem_iff {maxActions : Word.Count} (mask : Acorn.Poly.ActionMask maxActions)
    (a : Fin maxActions.word.toNat) : a ∈ legalActions mask ↔ mask.allowed[a]'a.isLt = true := by
  rw [legalActions_def]; simp only [List.mem_filter, List.mem_finRange, true_and]
theorem legalActions_nonempty {maxActions : Word.Count} (mask : Acorn.Poly.ActionMask maxActions) :
    legalActions mask ≠ [] := by
  obtain ⟨a, ha⟩ := mask.nonempty; intro hE
  have hM := (legalActions_mem_iff mask a).mpr ha; rw [hE] at hM; exact List.not_mem_nil hM
theorem firstOfLegal_allowed {maxActions : Word.Count} (mask : Acorn.Poly.ActionMask maxActions) :
    mask.allowed[firstOfLegal (legalActions mask)]'(firstOfLegal (legalActions mask)).isLt =
      true := by
  have hM : firstOfLegal (legalActions mask) ∈ legalActions mask := by
    cases h : legalActions mask with
    | nil => exact False.elim (legalActions_nonempty mask h)
    | cons _ _ => exact List.mem_cons_self
  exact (legalActions_mem_iff mask _).mp hM
theorem maskedCandidates_subset_legal {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat) (mask : Acorn.Poly.ActionMask maxActions)
    (legal : List (Fin maxActions.word.toNat))
    (hL : ∀ a ∈ legal, mask.allowed[a]'a.isLt = true) :
    ∀ a ∈ (maskedCandidatesCosted values legal).val, mask.allowed[a]'a.isLt = true := by
  intro a ha; unfold maskedCandidatesCosted at ha
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.filter_val] at ha
  split at ha
  · exact hL a ha
  · exact hL a (List.mem_filter.mp ha).1
theorem maskedCandidates_nonempty {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat) (mask : Acorn.Poly.ActionMask maxActions) :
    maskedCandidates values mask ≠ [] := by
  unfold maskedCandidates maskedCandidatesCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.filter_val]; split
  · exact legalActions_nonempty mask
  · rename_i hNE; intro hN; rw [hN] at hNE; exact hNE rfl
private theorem foldl_pad_fst {maxActions : Word.Count} (spare : List Nat)
    (chosen : Fin maxActions.word.toNat × Rng.Xoshiro256) :
    (spare.foldl (fun drawn _ => (drawn.1, (drawn.2.nextBelow maxActions).2)) chosen).1 =
      chosen.1 := by
  induction spare generalizing chosen with | nil => rfl | cons _ _ ih => exact ih _
theorem selectMaskedAction_legal {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat) (mask : Acorn.Poly.ActionMask maxActions)
    (behaviorEpsilon targetEpsilon : Bounded32 Acorn.Poly.unitInterval) (rng : Rng.Xoshiro256) :
    mask.allowed[(selectMaskedAction values mask behaviorEpsilon targetEpsilon rng).1.action]'
      (selectMaskedAction values mask behaviorEpsilon targetEpsilon rng).1.action.isLt =
      true := by
  let pool : List (Fin maxActions.word.toNat) :=
    if rng.nextF64.1.less (Conversion.widen behaviorEpsilon.value) = true then legalActions mask
    else (maskedCandidatesCosted values (legalActions mask)).val
  have hAct : (selectMaskedAction values mask behaviorEpsilon targetEpsilon rng).1.action =
      (reservoir pool 0 (firstOfLegal (legalActions mask)) rng.nextF64.2).1 := by
    unfold selectMaskedAction selectMaskedActionCosted reservoir
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.length_val, CostedWith.range_val,
      CostedWith.foldl_val]; exact foldl_pad_fst _ _
  have hCongr : ∀ x y : Fin maxActions.word.toNat,
      x = y → mask.allowed[x]'x.isLt = mask.allowed[y]'y.isLt := by
    rintro x _ rfl; rfl
  rw [hCongr _ _ hAct]
  rcases reservoir_support pool 0 (firstOfLegal (legalActions mask)) rng.nextF64.2 with
    hFirst | hMem
  · rw [hCongr _ _ hFirst]; exact firstOfLegal_allowed mask
  · by_cases hExp : rng.nextF64.1.less (Conversion.widen behaviorEpsilon.value) = true
    · have hPool : pool = legalActions mask := by simp only [pool, hExp, ↓reduceIte]
      exact (legalActions_mem_iff mask _).mp (hPool ▸ hMem)
    · have hPool : pool = (maskedCandidatesCosted values (legalActions mask)).val := by
        simp only [pool, Bool.eq_false_iff.mpr hExp, Bool.false_eq_true, ↓reduceIte]
      exact maskedCandidates_subset_legal values mask (legalActions mask)
        (fun a ha => (legalActions_mem_iff mask a).mp ha) _ (hPool ▸ hMem)
theorem realSwiftSarsa_selectAction_legal {cfg : RealSwiftSarsaConfig} {dim : Nat}
    {maxActions : Word.Count} (state : RealSwiftSarsaState cfg dim maxActions)
    (features : Vector Binary32 dim) (mask : Acorn.Poly.ActionMask maxActions)
    (rng : Rng.Xoshiro256) :
    mask.allowed[(state.selectAction features mask rng).1.action]'
      (state.selectAction features mask rng).1.action.isLt = true := by
  unfold RealSwiftSarsaState.selectAction RealSwiftSarsaState.selectActionCosted
  simp only [CostedWith.bind_val]
  exact selectMaskedAction_legal _ mask state.epsilon cfg.targetEpsilon rng
theorem realSwiftSarsa_selectAction_polyLegal {cfg : RealSwiftSarsaConfig} {dim : Nat}
    {iface : Acorn.Poly.PolyInterface} (state : RealSwiftSarsaState cfg dim iface.maxActions)
    (features : Vector Binary32 dim) (mask : Acorn.Poly.ActionMask iface.maxActions)
    (rng : Rng.Xoshiro256) :
    Acorn.Poly.PolyAction.Legal mask (state.selectAction features mask rng).1.action :=
  realSwiftSarsa_selectAction_legal state features mask rng
theorem realSwiftSarsaSeam_preservesLegality (cfg : RealSwiftSarsaConfig) (dim : Nat)
    (maxActions : Word.Count) : (realSwiftSarsaSeam cfg dim maxActions).PreservesLegality :=
  fun state features mask rng => realSwiftSarsa_selectAction_legal state features mask rng
theorem selectMaskedAction_probs_bounded {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat) (mask : Acorn.Poly.ActionMask maxActions)
    (behaviorEpsilon targetEpsilon : Bounded32 Acorn.Poly.unitInterval) (rng : Rng.Xoshiro256) :
    let sel := (selectMaskedAction values mask behaviorEpsilon targetEpsilon rng).1
    Acorn.Poly.unitInterval.Contains sel.behaviorProb.value ∧
      Acorn.Poly.unitInterval.Contains sel.targetProb.value :=
  ⟨(selectMaskedAction values mask behaviorEpsilon targetEpsilon rng).1.behaviorProb.legal,
    (selectMaskedAction values mask behaviorEpsilon targetEpsilon rng).1.targetProb.legal⟩

private theorem foldl_extremum_spec {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat)
    (hFin : ∀ a : Fin maxActions.word.toNat, (values.get a).Finite)
    (better : Binary32 → Binary32 → Bool) (ord : Int → Int → Prop)
    (hRefl : ∀ x, ord x x) (hTrans : ∀ x y z, ord x y → ord y z → ord x z)
    (hBetter : ∀ cur cand, cur.Finite → cand.Finite → better cur cand = true →
      ord cand.key cur.key)
    (items : List (Fin maxActions.word.toNat)) (init : Binary32) (hInit : init.Finite) :
    let res := items.foldl (fun acc a =>
      if acc.isNaN || better acc (values.get a) then values.get a else acc) init
    res.Finite ∧ ord res.key init.key ∧ (res = init ∨ ∃ a ∈ items, res = values.get a) := by
  induction items generalizing init with
  | nil => exact ⟨hInit, hRefl _, Or.inl rfl⟩
  | cons a rest ih =>
    simp only [List.foldl_cons, Binary32.finite_not_nan init hInit, Bool.false_or]
    have haFin := hFin a
    by_cases hB : better init (values.get a) = true
    · simp only [hB, ↓reduceIte]
      obtain ⟨hRF, hRO, hRMem⟩ := ih (values.get a) haFin
      refine ⟨hRF, hTrans _ _ _ hRO (hBetter init (values.get a) hInit haFin hB), ?_⟩
      rcases hRMem with hEq | ⟨b, hb, hEq⟩
      · exact Or.inr ⟨a, List.mem_cons_self, hEq⟩
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hEq⟩
    · simp only [Bool.eq_false_iff.mpr hB, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hRF, hRO, hRMem⟩ := ih init hInit
      refine ⟨hRF, hRO, ?_⟩
      rcases hRMem with hEq | ⟨b, hb, hEq⟩
      · exact Or.inl hEq
      · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hEq⟩

private theorem interval32_saturate_abs_le (range : Interval32) (x : Binary32) (B : ℚ)
    (hLo : -B ≤ numerical32 range.lower) (hHi : numerical32 range.upper ≤ B) :
    (range.saturate x).Finite ∧ |numerical32 (range.saturate x)| ≤ B := by
  have hSat := range.saturate_contains x
  have hLoQ := (numerical32_order range.lower _ range.lowerFinite hSat.1).mpr hSat.2.1
  have hHiQ := (numerical32_order _ range.upper hSat.1 range.upperFinite).mpr hSat.2.2
  exact ⟨hSat.1, abs_le.mpr ⟨le_trans hLo hLoQ, le_trans hHiQ hHi⟩⟩

theorem maskedExpectedValue_finite_bounded {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask maxActions)
    (targetEpsilon : Bounded32 Acorn.Poly.unitInterval) (B : ℚ)
    (hVals : ∀ a : Fin maxActions.word.toNat,
      (values.get a).Finite ∧ |numerical32 (values.get a)| ≤ B) :
    (maskedExpectedValue values mask targetEpsilon).Finite ∧
      |numerical32 (maskedExpectedValue values mask targetEpsilon)| ≤ B := by
  unfold maskedExpectedValue maskedExpectedValueCosted maskedBestCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.foldl_val, CostedWith.length_val]
  have hAllFin : ∀ a : Fin maxActions.word.toNat, (values.get a).Finite := fun a => (hVals a).1
  let legal := (legalActionsCosted mask).val
  let first := firstOfLegal legal
  have hMin := foldl_extremum_spec values hAllFin (fun lo v => v.less lo) (· ≤ ·)
    Int.le_refl (fun _ _ _ => le_trans)
    (fun cur cand hC hA hLt => by
      rw [Binary32.less_finite _ _ hA hC, decide_eq_true_eq] at hLt; exact hLt.le)
    legal (values.get first) (hAllFin first)
  have hMax := foldl_extremum_spec values hAllFin (fun best v => best.less v) (· ≥ ·)
    Int.le_refl (fun _ _ _ h1 h2 => le_trans h2 h1)
    (fun cur cand hC hA hLt => by
      rw [Binary32.less_finite _ _ hC hA, decide_eq_true_eq] at hLt; exact hLt.le)
    legal (values.get first) (hAllFin first)
  dsimp only [legal, first] at hMin hMax
  simp only [Binary32.finite_not_nan _ hMin.1, Binary32.finite_not_nan _ hMax.1,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  let loVal := legal.foldl (fun lo a =>
    if lo.isNaN || (values.get a).less lo then values.get a else lo) (values.get first)
  let hiVal := legal.foldl (fun best a =>
    if best.isNaN || best.less (values.get a) then values.get a else best) (values.get first)
  let range : Interval32 :=
    { lower := loVal, upper := hiVal, lowerFinite := hMin.1, upperFinite := hMax.1,
      ordered := le_trans hMin.2.1 hMax.2.1 }
  have hMinGe : -B ≤ numerical32 range.lower := by
    dsimp only [range, loVal, legal, first]
    rcases hMin.2.2 with hEq | ⟨a, _, hEq⟩
    · rw [hEq]; exact neg_le_of_abs_le (hVals first).2
    · rw [hEq]; exact neg_le_of_abs_le (hVals a).2
  have hMaxLe : numerical32 range.upper ≤ B := by
    dsimp only [range, hiVal, legal, first]
    rcases hMax.2.2 with hEq | ⟨a, _, hEq⟩
    · rw [hEq]; exact le_of_abs_le (hVals first).2
    · rw [hEq]; exact le_of_abs_le (hVals a).2
  exact interval32_saturate_abs_le range _ B hMinGe hMaxLe

def RealSwiftSarsaAllFinite {cfg : RealSwiftSarsaConfig} {dim : Nat}
    {maxActions : Word.Count} (state : RealSwiftSarsaState cfg dim maxActions) : Prop :=
  (∀ a : Fin maxActions.word.toNat, RealSwiftTdAllFinite (state.heads.get a)) ∧
    state.vOld.value.Finite ∧ state.vDelta.value.Finite ∧ state.epsilon.value.Finite

theorem realSwiftSarsa_allFinite {cfg : RealSwiftSarsaConfig} {dim : Nat}
    {maxActions : Word.Count} (state : RealSwiftSarsaState cfg dim maxActions) :
    RealSwiftSarsaAllFinite state :=
  ⟨fun a => realSwiftTd_allFinite (state.heads.get a), state.vOld.legal.1, state.vDelta.legal.1,
    state.epsilon.legal.1⟩

theorem realSwiftSarsa_step_finite_nanFree {cfg : RealSwiftSarsaConfig} {dim : Nat}
    {maxActions : Word.Count} (state : RealSwiftSarsaState cfg dim maxActions)
    (input : ControlStepInput dim maxActions) (F R : ℚ) (hF0 : 0 ≤ F)
    (hFeat : ∀ idx : Fin dim,
      (input.features.get idx).Finite ∧ |numerical32 (input.features.get idx)| ≤ F)
    (hRew : input.reward.Finite ∧ |numerical32 input.reward| ≤ R)
    (hTermLe : |numerical32 cfg.td.weightBound.range.upper| * F ≤ 65536)
    (hHeadroom :
      (dim : ℚ) * (|numerical32 cfg.td.weightBound.range.upper| * F + 1 / 68719476736) ≤ 65536)
    (hTdBound :
      R + ((dim : ℚ) * (|numerical32 cfg.td.weightBound.range.upper| * F + 1 / 68719476736) + 1) +
        |numerical32 cfg.td.valueBound.range.upper| ≤ 32768) :
    let res := state.step input
    (∀ a : Fin maxActions.word.toNat,
      (res.2.values.get a).Finite ∧ ¬(res.2.values.get a).IsNaN) ∧
    res.2.tdError.Finite ∧ ¬res.2.tdError.IsNaN ∧
    res.2.traceCoeff.Finite ∧ ¬res.2.traceCoeff.IsNaN ∧
    0 ≤ numerical32 res.2.traceCoeff ∧ numerical32 res.2.traceCoeff ≤ 1 ∧
    RealSwiftSarsaAllFinite res.1 := by
  simp only [RealSwiftSarsaState.step, RealSwiftSarsaState.stepCosted,
    RealSwiftSarsaState.predictAllCosted, CostedWith.bind_val, CostedWith.op_val,
    CostedWith.mapVector_val]
  let vals : Vector Binary32 maxActions.word.toNat :=
    state.heads.map fun head => (head.predictCosted input.features).val
  let B : ℚ :=
    (dim : ℚ) * (|numerical32 cfg.td.weightBound.range.upper| * F + 1 / 68719476736) + 1
  have hVals : ∀ a : Fin maxActions.word.toNat,
      (vals.get a).Finite ∧ ¬(vals.get a).IsNaN ∧ |numerical32 (vals.get a)| ≤ B := by
    intro a
    have hGet : vals.get a = (state.heads.get a).predict input.features := by
      change (state.heads.map fun head => (head.predictCosted input.features).val)[a.val]'a.isLt = _
      rw [Vector.getElem_map]; rfl
    rw [hGet]
    exact realSwiftTd_predict_finite (state.heads.get a) input.features F hF0 hFeat
      hTermLe hHeadroom
  let boot := (sarsaBootstrapCosted cfg.traceMode cfg.targetEpsilon
    vals input.mask input.action).val
  have hBoot : boot.Finite ∧ |numerical32 boot| ≤ B := by
    dsimp only [boot]
    cases cfg.traceMode with
    | onPolicy =>
      simp only [sarsaBootstrapCosted, CostedWith.op_val]
      exact ⟨(hVals input.action).1, (hVals input.action).2.2⟩
    | treeBackup | retrace =>
      exact maskedExpectedValue_finite_bounded vals input.mask cfg.targetEpsilon B
        (fun a => ⟨(hVals a).1, (hVals a).2.2⟩)
  have hTd := tdError_finite input.reward input.gamma boot
    state.vOld.value hRew.1 hBoot.1 state.vOld.legal.1
    (le_trans (add_le_add (add_le_add hRew.2 hBoot.2)
      (symmetric32_abs_le cfg.td.valueBound state.vOld)) hTdBound)
  have hCoeff := (unitInterval_contains_iff _).mp
    (traceCoeff_contains cfg.traceMode cfg.td.lambda.value input.targetProb input.behaviorProb)
  have hCoeffNotNaN :
      ¬(traceCoeff cfg.traceMode cfg.td.lambda.value input.targetProb input.behaviorProb).IsNaN :=
    by rw [← Binary32.isNaN_iff, Binary32.finite_not_nan _ hCoeff.1]; exact Bool.noConfusion
  exact ⟨fun a => ⟨(hVals a).1, (hVals a).2.1⟩, hTd.1, hTd.2, hCoeff.1, hCoeffNotNaN,
    hCoeff.2.1, hCoeff.2.2, realSwiftSarsa_allFinite _⟩

def EnvelopeExactBundle {α : Type} (spec : Checkpoint.EnvelopeSpec)
    (payload : Checkpoint.Format α) (envFmt : Checkpoint.Format α) : Prop :=
  payload.Exact ∧ envFmt.Exact ∧
    (∀ x : α, Checkpoint.decodeEnvelopeExact spec payload
      (Checkpoint.encodeEnvelope spec payload x) = .ok x) ∧
    (∀ bytes x, Checkpoint.decodeEnvelopeExact spec payload bytes = .ok x →
      bytes = Checkpoint.encodeEnvelope spec payload x)
theorem realSwiftTd_checkpoint_exact (cfg : RealSwiftTdConfig) (dim : Nat)
    (fits : realSwiftTdMaxBytes dim < 2 ^ 32) :
    EnvelopeExactBundle (realSwiftTdEnvelopeSpec dim fits)
      (realSwiftTdFormat cfg dim) (realSwiftTdEnvelopeFormat cfg dim fits) := by
  let hBe := realSwiftTdFormat_boundedExact cfg dim
  have hFits : hBe.bounds.maxBytes ≤ (realSwiftTdEnvelopeSpec dim fits).maxPayloadBytes :=
    Nat.le_of_eq (realSwiftTdFormat_maxBytes cfg dim)
  exact ⟨hBe.exact, (realSwiftTdEnvelopeFormat_boundedExact cfg dim fits).exact,
    fun s => Checkpoint.decodeEnvelopeExact_roundtrip _ hBe hFits s,
    fun b s h => Checkpoint.decodeEnvelopeExact_canonical _ hBe hFits b s h⟩
theorem realSwiftSarsa_checkpoint_exact (cfg : RealSwiftSarsaConfig) (dim : Nat)
    (maxActions : Word.Count) (fits : realSwiftSarsaMaxBytes dim maxActions.word.toNat < 2 ^ 32) :
    EnvelopeExactBundle (realSwiftSarsaEnvelopeSpec dim maxActions fits)
      (realSwiftSarsaFormat cfg dim maxActions)
      (realSwiftSarsaEnvelopeFormat cfg dim maxActions fits) := by
  let hBe := realSwiftSarsaFormat_boundedExact cfg dim maxActions
  have hFits : hBe.bounds.maxBytes ≤
      (realSwiftSarsaEnvelopeSpec dim maxActions fits).maxPayloadBytes :=
    Nat.le_of_eq (realSwiftSarsaFormat_maxBytes cfg dim maxActions)
  exact ⟨hBe.exact, (realSwiftSarsaEnvelopeFormat_boundedExact cfg dim maxActions fits).exact,
    fun s => Checkpoint.decodeEnvelopeExact_roundtrip _ hBe hFits s,
    fun b s h => Checkpoint.decodeEnvelopeExact_canonical _ hBe hFits b s h⟩
def maskedExpectedWork (κ : CostsOf RealTdSite) (actions : Nat) : Nat :=
  Library.finRange.control (κ CostSite.visit) actions +
    Library.filter.work (κ CostSite.visit) actions (κ .read) + κ .read +
    Library.foldl.work (κ CostSite.visit) actions (κ .compare) +
    (κ .read + Library.foldl.work (κ CostSite.visit) actions (κ .compare)) +
    (κ .read + Library.foldl.work (κ CostSite.visit) actions (κ .compare) +
      κ .policyOp + Library.filter.work (κ CostSite.visit) actions (κ .compare) + κ .policyOp) +
    Library.length.control (κ CostSite.visit) actions +
    Library.length.control (κ CostSite.visit) actions +
    Library.foldl.work (κ CostSite.visit) actions (κ .dotTerm) +
    Library.foldl.work (κ CostSite.visit) actions (κ .dotTerm) + κ .policyOp
def realSwiftSarsaStepWork (κ : CostsOf RealTdSite) (dim actions : Nat) : Nat :=
  Library.vectorMap.work (κ CostSite.visit) actions (dotReduceWork κ dim) +
    max (κ .read) (maskedExpectedWork κ actions) + κ .scalarOp + κ .traceCoeff + κ .scalarOp +
    Library.vectorMap.work (κ CostSite.visit) actions (firstLoopWork κ dim) +
    secondLoopWork κ dim + κ .scalarOp
private theorem maskedBestCosted_within {maxActions : Word.Count} (κ : CostsOf RealTdSite)
    (values : Vector Binary32 maxActions.word.toNat) (legal : List (Fin maxActions.word.toNat))
    (hLen : legal.length ≤ maxActions.word.toNat) :
    (maskedBestCosted values legal).Within κ
      (κ .read + Library.foldl.work (κ CostSite.visit) maxActions.word.toNat (κ .compare)) := by
  unfold maskedBestCosted
  refine CostedWith.bind_within_all (CostedWith.op_within .read _ κ) fun _ =>
    (CostedWith.foldl_within (κ := κ) (bound := κ .compare)
      (fun _ _ _ => CostedWith.op_within .compare _ κ)).mono
      (Library.work_mono .foldl hLen (Nat.le_refl _))
private theorem maskedCandidatesCosted_within {maxActions : Word.Count} (κ : CostsOf RealTdSite)
    (values : Vector Binary32 maxActions.word.toNat) (legal : List (Fin maxActions.word.toNat))
    (hLen : legal.length ≤ maxActions.word.toNat) :
    (maskedCandidatesCosted values legal).Within κ
      (κ .read + Library.foldl.work (κ CostSite.visit) maxActions.word.toNat (κ .compare) +
        κ .policyOp + Library.filter.work (κ CostSite.visit) maxActions.word.toNat (κ .compare) +
        κ .policyOp) := by
  unfold maskedCandidatesCosted
  refine (CostedWith.bind_within_all (maskedBestCosted_within κ values legal hLen) fun _ =>
    CostedWith.bind_within_all (CostedWith.op_within .policyOp _ κ) fun _ =>
    CostedWith.bind_within_all
      ((CostedWith.filter_within (κ := κ) (bound := κ .compare) (items := legal)
        (fun _ _ => CostedWith.op_within .compare _ κ)).mono
        (Library.work_mono .filter hLen (Nat.le_refl _))) fun _ =>
    CostedWith.op_within .policyOp _ κ).mono (by omega)
private theorem legalActionsCosted_within {maxActions : Word.Count} (κ : CostsOf RealTdSite)
    (mask : Acorn.Poly.ActionMask maxActions) :
    (legalActionsCosted mask).Within κ
      (Library.finRange.control (κ CostSite.visit) maxActions.word.toNat +
        Library.filter.work (κ CostSite.visit) maxActions.word.toNat (κ .read)) := by
  unfold legalActionsCosted
  refine CostedWith.bind_within (CostedWith.finRange_within maxActions.word.toNat κ) ?_
  have hF := CostedWith.filter_within (κ := κ) (bound := κ .read)
    (items := List.finRange maxActions.word.toNat)
    (test := fun a => CostedWith.op .read (mask.allowed[a]'a.isLt))
    (fun _ _ => CostedWith.op_within .read _ κ)
  simpa only [CostedWith.finRange_val, List.length_finRange] using hF
private theorem legalActions_length_le {maxActions : Word.Count}
    (mask : Acorn.Poly.ActionMask maxActions) :
    (legalActionsCosted mask).val.length ≤ maxActions.word.toNat := by
  change (legalActions mask).length ≤ maxActions.word.toNat; rw [legalActions_def]
  simpa only [List.length_finRange] using
    List.length_filter_le (fun a => mask.allowed[a]'a.isLt) (List.finRange maxActions.word.toNat)
private theorem maskedCandidates_length_le {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat) (legal : List (Fin maxActions.word.toNat))
    (hLen : legal.length ≤ maxActions.word.toNat) :
    (maskedCandidatesCosted values legal).val.length ≤ maxActions.word.toNat := by
  unfold maskedCandidatesCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.filter_val]; split
  · exact hLen
  · exact Nat.le_trans (List.length_filter_le _ legal) hLen
theorem maskedExpectedValueCosted_within {maxActions : Word.Count} (κ : CostsOf RealTdSite)
    (values : Vector Binary32 maxActions.word.toNat) (mask : Acorn.Poly.ActionMask maxActions)
    (targetEpsilon : Bounded32 Acorn.Poly.unitInterval) :
    (maskedExpectedValueCosted values mask targetEpsilon).Within κ
      (maskedExpectedWork κ maxActions.word.toNat) := by
  unfold maskedExpectedValueCosted maskedExpectedWork
  have hL := legalActions_length_le mask
  have hC := maskedCandidates_length_le values (legalActionsCosted mask).val hL
  refine (CostedWith.bind_within (legalActionsCosted_within κ mask) <|
    CostedWith.bind_within_all (CostedWith.op_within .read _ κ) fun _ =>
    CostedWith.bind_within_all ((CostedWith.foldl_within (κ := κ) (bound := κ .compare)
      (fun _ _ _ => CostedWith.op_within .compare _ κ)).mono
      (Library.work_mono .foldl hL (Nat.le_refl _))) fun _ =>
    CostedWith.bind_within_all (maskedBestCosted_within κ values _ hL) fun _ =>
    CostedWith.bind_within (maskedCandidatesCosted_within κ values _ hL) <|
    CostedWith.bind_within_all
      ((CostedWith.length_within _ κ).mono (Library.control_mono .length hL)) fun _ =>
    CostedWith.bind_within_all
      ((CostedWith.length_within _ κ).mono (Library.control_mono .length hC)) fun _ =>
    CostedWith.bind_within_all ((CostedWith.foldl_within (κ := κ) (bound := κ .dotTerm)
      (fun _ _ _ => CostedWith.op_within .dotTerm _ κ)).mono
      (Library.work_mono .foldl hL (Nat.le_refl _))) fun _ =>
    CostedWith.bind_within_all ((CostedWith.foldl_within (κ := κ) (bound := κ .dotTerm)
      (fun _ _ _ => CostedWith.op_within .dotTerm _ κ)).mono
      (Library.work_mono .foldl hC (Nat.le_refl _))) fun _ =>
    CostedWith.op_within .policyOp _ κ).mono (by omega)
private theorem reservoirCosted_within {actions : Nat} (κ : CostsOf RealTdSite)
    (pending : List (Fin actions)) (seen : UInt64) (pick : Fin actions) (rng : Rng.Xoshiro256) :
    (reservoirCosted pending seen pick rng).Within κ
      (pending.length * (κ .visit + κ .rngDraw) + κ .visit) := by
  induction pending generalizing seen pick rng with
  | nil =>
    simpa only [reservoirCosted, List.length_nil, Nat.zero_mul, Nat.zero_add] using
      CostedWith.op_within .visit (pick, rng) κ
  | cons a rest ih =>
    unfold reservoirCosted
    have hSub := ih (seen + 1)
      (if (rng.nextBelow (Word.Count.ofWord (seen + 1))).1.val == 0 then a else pick)
      (rng.nextBelow (Word.Count.ofWord (seen + 1))).2
    refine (CostedWith.charge_within (CostedWith.charge_within hSub)).mono ?_
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
def selectMaskedActionWork (κ : CostsOf RealTdSite) (actions : Nat) : Nat :=
  Library.finRange.control (κ CostSite.visit) actions +
    Library.filter.work (κ CostSite.visit) actions (κ .read) +
    (κ .read + Library.foldl.work (κ CostSite.visit) actions (κ .compare) +
      κ .policyOp + Library.filter.work (κ CostSite.visit) actions (κ .compare) + κ .policyOp) +
    Library.length.control (κ CostSite.visit) actions +
    Library.length.control (κ CostSite.visit) actions +
    κ .rngDraw + (actions * (κ .visit + κ .rngDraw) + κ .visit) +
    Library.length.control (κ CostSite.visit) actions +
    Library.range.control (κ CostSite.visit) actions +
    Library.foldl.work (κ CostSite.visit) actions (κ .rngDraw) +
    Library.foldl.work (κ CostSite.visit) actions (κ .compare) + κ .policyOp
def selectActionWork (κ : CostsOf RealTdSite) (dim actions : Nat) : Nat :=
  Library.vectorMap.work (κ CostSite.visit) actions (dotReduceWork κ dim) +
    selectMaskedActionWork κ actions
theorem selectMaskedActionCosted_within {maxActions : Word.Count} (κ : CostsOf RealTdSite)
    (values : Vector Binary32 maxActions.word.toNat) (mask : Acorn.Poly.ActionMask maxActions)
    (behaviorEpsilon targetEpsilon : Bounded32 Acorn.Poly.unitInterval) (rng : Rng.Xoshiro256) :
    (selectMaskedActionCosted values mask behaviorEpsilon targetEpsilon rng).Within κ
      (selectMaskedActionWork κ maxActions.word.toNat) := by
  unfold selectMaskedActionCosted selectMaskedActionWork
  have hL := legalActions_length_le mask
  have hC := maskedCandidates_length_le values (legalActionsCosted mask).val hL
  refine (CostedWith.bind_within (legalActionsCosted_within κ mask) <|
    CostedWith.bind_within (maskedCandidatesCosted_within κ values _ hL) <|
    CostedWith.bind_within
      ((CostedWith.length_within _ κ).mono (Library.control_mono .length hL)) <|
    CostedWith.bind_within
      ((CostedWith.length_within _ κ).mono (Library.control_mono .length hC)) <|
    CostedWith.bind_within_all
      (b := (maxActions.word.toNat * (κ .visit + κ .rngDraw) + κ .visit) +
        Library.length.control (κ CostSite.visit) maxActions.word.toNat +
        Library.range.control (κ CostSite.visit) maxActions.word.toNat +
        Library.foldl.work (κ CostSite.visit) maxActions.word.toNat (κ .rngDraw) +
        Library.foldl.work (κ CostSite.visit) maxActions.word.toNat (κ .compare) + κ .policyOp)
      (CostedWith.op_within .rngDraw rng.nextF64 κ) fun branch => ?_).mono (by omega)
  let pool : List (Fin maxActions.word.toNat) :=
    if branch.1.less (Conversion.widen behaviorEpsilon.value) then (legalActionsCosted mask).val
    else (maskedCandidatesCosted values (legalActionsCosted mask).val).val
  have hP : pool.length ≤ maxActions.word.toNat := by dsimp only [pool]; split <;> assumption
  have hSpare : (CostedWith.range (σ := RealTdSite) (maxActions.word.toNat - (CostedWith.length
      (σ := RealTdSite) pool).val)).val.length ≤ maxActions.word.toNat := by
    rw [CostedWith.range_val, List.length_range]; exact Nat.sub_le _ _
  refine (CostedWith.bind_within_all
    ((reservoirCosted_within κ pool 0 _ branch.2).mono
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hP) _)) fun _ =>
    CostedWith.bind_within
      ((CostedWith.length_within pool κ).mono (Library.control_mono .length hP)) <|
    CostedWith.bind_within
      ((CostedWith.range_within _ κ).mono (Library.control_mono .range (Nat.sub_le _ _))) <|
    CostedWith.bind_within_all ((CostedWith.foldl_within (κ := κ) (bound := κ .rngDraw)
      (fun _ _ _ => CostedWith.op_within .rngDraw _ κ)).mono
      (Library.work_mono .foldl hSpare (Nat.le_refl _))) fun _ =>
    CostedWith.bind_within_all ((CostedWith.foldl_within (κ := κ) (bound := κ .compare)
      (fun _ _ _ => CostedWith.op_within .compare _ κ)).mono
      (Library.work_mono .foldl hC (Nat.le_refl _))) fun _ =>
    CostedWith.op_within .policyOp _ κ).mono (by omega)
theorem realSwiftSarsa_selectActionCosted_within {cfg : RealSwiftSarsaConfig} {dim : Nat}
    {maxActions : Word.Count} (κ : CostsOf RealTdSite)
    (state : RealSwiftSarsaState cfg dim maxActions) (features : Vector Binary32 dim)
    (mask : Acorn.Poly.ActionMask maxActions) (rng : Rng.Xoshiro256) :
    (state.selectActionCosted features mask rng).Within κ
      (selectActionWork κ dim maxActions.word.toNat) := by
  unfold RealSwiftSarsaState.selectActionCosted RealSwiftSarsaState.predictAllCosted
    selectActionWork
  have hPred := CostedWith.mapVector_within (κ := κ) (bound := dotReduceWork κ dim)
    (items := state.heads) (operation := fun head => head.predictCosted features)
    (fun head _ => head.predictCosted_within κ features)
  exact CostedWith.bind_within_all hPred fun values =>
    selectMaskedActionCosted_within κ values mask state.epsilon cfg.targetEpsilon rng
theorem realSwiftSarsa_stepCosted_within {cfg : RealSwiftSarsaConfig} {dim : Nat}
    {maxActions : Word.Count} (κ : CostsOf RealTdSite)
    (state : RealSwiftSarsaState cfg dim maxActions) (input : ControlStepInput dim maxActions) :
    (state.stepCosted input).Within κ (realSwiftSarsaStepWork κ dim maxActions.word.toNat) := by
  unfold RealSwiftSarsaState.stepCosted RealSwiftSarsaState.predictAllCosted realSwiftSarsaStepWork
  have hPred := CostedWith.mapVector_within (κ := κ) (bound := dotReduceWork κ dim)
    (items := state.heads) (operation := fun head => head.predictCosted input.features)
    (fun head _ => head.predictCosted_within κ input.features)
  have hBoot : ∀ values : Vector Binary32 maxActions.word.toNat,
      (sarsaBootstrapCosted cfg.traceMode cfg.targetEpsilon values input.mask input.action).Within κ
        (max (κ .read) (maskedExpectedWork κ maxActions.word.toNat)) := by
    intro values; unfold sarsaBootstrapCosted
    cases cfg.traceMode with
    | onPolicy => exact (CostedWith.op_within .read _ κ).mono (Nat.le_max_left _ _)
    | treeBackup | retrace =>
      exact (maskedExpectedValueCosted_within κ values input.mask cfg.targetEpsilon).mono
        (Nat.le_max_right _ _)
  refine (CostedWith.bind_within_all hPred fun values =>
    CostedWith.bind_within_all (hBoot values) fun _ =>
    CostedWith.bind_within_all (CostedWith.op_within .scalarOp _ κ) fun _ =>
    CostedWith.bind_within_all (CostedWith.op_within .traceCoeff _ κ) fun _ =>
    CostedWith.bind_within_all (CostedWith.op_within .scalarOp _ κ) fun _ =>
    CostedWith.bind_within_all (CostedWith.mapVector_within (κ := κ) (bound := firstLoopWork κ dim)
      (fun head _ => head.firstLoopCosted_within κ _ _ _ _)) fun credited =>
    CostedWith.bind_within_all
      ((credited.get input.action).secondLoopCosted_within κ input.features) fun _ =>
    CostedWith.op_within .scalarOp _ κ).mono (by omega)
theorem realSwiftSarsa_stepCosted_unit_linear {cfg : RealSwiftSarsaConfig} {dim : Nat}
    {maxActions : Word.Count} (state : RealSwiftSarsaState cfg dim maxActions)
    (input : ControlStepInput dim maxActions) :
    (state.stepCosted input).Within (fun _ => 1)
      (5 * maxActions.word.toNat * dim + 25 * maxActions.word.toNat + 11 * dim + 35) := by
  refine (realSwiftSarsa_stepCosted_within (fun _ => 1) state input).mono ?_
  generalize maxActions.word.toNat = a
  have hMax : max 1 (maskedExpectedWork (fun _ => 1) a) = maskedExpectedWork (fun _ => 1) a := by
    simp only [maskedExpectedWork, Library.work, Library.control, Library.passes]; omega
  rw [realSwiftSarsaStepWork, hMax]
  simp only [maskedExpectedWork, dotReduceWork, firstLoopWork, secondLoopWork,
    Library.work, Library.control, Library.passes, Nat.mul_add,
    Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
  omega

def RealSwiftTdSlice1Certified : Prop :=
  (∀ lambda pi mu : Binary32, (retraceCoeff lambda pi mu).Finite ∧
    0 ≤ numerical32 (retraceCoeff lambda pi mu) ∧ numerical32 (retraceCoeff lambda pi mu) ≤ 1) ∧
  (∀ lambda pi : Binary32, (treeBackupCoeff lambda pi).Finite ∧
    0 ≤ numerical32 (treeBackupCoeff lambda pi) ∧ numerical32 (treeBackupCoeff lambda pi) ≤ 1) ∧
  (∀ lambda pi mu : Binary32, Acorn.Poly.unitInterval.Contains lambda →
    Acorn.Poly.unitInterval.Contains pi → mu.Finite → 0 < numerical32 mu → numerical32 mu ≤ 1 →
    numerical32 (treeBackupCoeff lambda pi) ≤ numerical32 (retraceCoeff lambda pi mu)) ∧
  (∀ (cfg : RealSwiftSarsaConfig) (dim : Nat) (maxActions : Word.Count),
    (realSwiftSarsaSeam cfg dim maxActions).PreservesLegality) ∧
  (∀ (cfg : RealSwiftTdConfig) (dim : Nat) (fits : realSwiftTdMaxBytes dim < 2 ^ 32),
    (realSwiftTdEnvelopeFormat cfg dim fits).Exact) ∧
  (∀ (cfg : RealSwiftSarsaConfig) (dim : Nat) (maxActions : Word.Count)
      (fits : realSwiftSarsaMaxBytes dim maxActions.word.toNat < 2 ^ 32),
    (realSwiftSarsaEnvelopeFormat cfg dim maxActions fits).Exact)

theorem realSwiftTd_slice1_certified : RealSwiftTdSlice1Certified :=
  ⟨retraceCoeff_finite_bounds, treeBackupCoeff_finite_bounds, retraceCoeff_ge_treeBackupCoeff,
   realSwiftSarsaSeam_preservesLegality,
   fun cfg dim fits => (realSwiftTd_checkpoint_exact cfg dim fits).2.1,
   fun cfg dim maxActions fits => (realSwiftSarsa_checkpoint_exact cfg dim maxActions fits).2.1⟩

end AcornVerif.V2.RealSwiftTd
