module

public import AcornVerif.V2.CsluBridgePart1a

@[expose] public section

namespace AcornVerif.V2.CsluZeroObs

open Acorn Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap Acorn.Cslu
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite stepSize32_exp_error
  updateBeta32_and_stepSize32_bounds computeDb_default_ito_bounded forWire_betaMax_eq_ln_eta
  abs32_finite_and_val maxEmaNorm_props maxEmaUpdate_props)
open AcornVerif.Intent.R2A2CapImplementation.Internal (saturate32_exact ulp32_le_m24 ulp32_le_m23
  defaultBetaMin_val defaultEtaBias_val etaBias_ln_spec etaLin_ln_spec
  forWire_betaMin forWire_betaMaxLin forWire_betaMaxBias forWire_betaMaxOf_bias
  forWire_betaMaxOf_linear forWire_etaOf_bias)
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge

theorem admitCsluOp_default (x : Binary32) :
    Acorn.Cslu.admitCsluOp Acorn.Cslu.defaultCsluOps x = admit32 x := rfl

theorem eq_of_numerical32_eq_ne_zero (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hEq : numerical32 a = numerical32 b) (hNz : numerical32 b ≠ 0) : a = b := by
  have hFa := numerical32_fieldUnits a ha
  have hFb := numerical32_fieldUnits b hb
  have hSgnA : |signCoefficient (Float.Model.UnpackedFloat.Sign.ofBitVec
      (Float.Model.UnpackedFloat.unpackSign (spec := Format.binary32) a.bits.toBitVec))| = 1 := by
    cases Float.Model.UnpackedFloat.Sign.ofBitVec
      (Float.Model.UnpackedFloat.unpackSign (spec := Format.binary32) a.bits.toBitVec) <;>
      simp [signCoefficient]
  have hSgnB : |signCoefficient (Float.Model.UnpackedFloat.Sign.ofBitVec
      (Float.Model.UnpackedFloat.unpackSign (spec := Format.binary32) b.bits.toBitVec))| = 1 := by
    cases Float.Model.UnpackedFloat.Sign.ofBitVec
      (Float.Model.UnpackedFloat.unpackSign (spec := Format.binary32) b.bits.toBitVec) <;>
      simp [signCoefficient]
  have hAbsEq : |numerical32 a| = |numerical32 b| := congrArg abs hEq
  rw [hFa, hFb, abs_mul, abs_mul, abs_mul, abs_mul, hSgnA, hSgnB, one_mul, one_mul,
    abs_of_nonneg (show (0 : ℚ) ≤ (fieldUnits 23 a.magnitude : ℚ) from Nat.cast_nonneg _),
    abs_of_nonneg (show (0 : ℚ) ≤ (fieldUnits 23 b.magnitude : ℚ) from Nat.cast_nonneg _),
    abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ (-149 : Int))] at hAbsEq
  have hFuQ : (fieldUnits 23 a.magnitude : ℚ) = (fieldUnits 23 b.magnitude : ℚ) :=
    mul_right_cancel₀ (by positivity : (2 : ℚ) ^ (-149 : Int) ≠ 0) hAbsEq
  have hFuN : fieldUnits 23 a.magnitude = fieldUnits 23 b.magnitude := Nat.cast_injective hFuQ
  have hMag : a.magnitude = b.magnitude :=
    le_antisymm ((fieldUnits_order 23 _ _).mp (le_of_eq hFuN))
      ((fieldUnits_order 23 _ _).mp (le_of_eq hFuN.symm))
  have hFuNz : (fieldUnits 23 b.magnitude : ℚ) ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul] at hFb; exact hNz hFb
  have hSgnEq : signCoefficient (Float.Model.UnpackedFloat.Sign.ofBitVec
      (Float.Model.UnpackedFloat.unpackSign (spec := Format.binary32) a.bits.toBitVec)) =
      signCoefficient (Float.Model.UnpackedFloat.Sign.ofBitVec
        (Float.Model.UnpackedFloat.unpackSign (spec := Format.binary32) b.bits.toBitVec)) := by
    rw [hFa, hFb, hMag] at hEq
    exact mul_right_cancel₀ hFuNz
      (mul_right_cancel₀ (by positivity : (2 : ℚ) ^ (-149 : Int) ≠ 0) hEq)
  have hBitSign : a.bits.toNat / 2 ^ 31 = b.bits.toNat / 2 ^ 31 := by
    have hUa : (Float.Model.UnpackedFloat.unpackSign (spec := Format.binary32)
        a.bits.toBitVec).toNat = a.bits.toNat / 2 ^ 31 := by
      unfold Float.Model.UnpackedFloat.unpackSign
      change (a.bits.toNat >>> 31) % 2 = a.bits.toNat / 2 ^ 31
      rw [Nat.shiftRight_eq_div_pow]
      have hLt : a.bits.toNat < 2 ^ 32 := a.bits.toBitVec.isLt
      omega
    have hUb : (Float.Model.UnpackedFloat.unpackSign (spec := Format.binary32)
        b.bits.toBitVec).toNat = b.bits.toNat / 2 ^ 31 := by
      unfold Float.Model.UnpackedFloat.unpackSign
      change (b.bits.toNat >>> 31) % 2 = b.bits.toNat / 2 ^ 31
      rw [Nat.shiftRight_eq_div_pow]
      have hLt : b.bits.toNat < 2 ^ 32 := b.bits.toBitVec.isLt
      omega
    have hBv : Float.Model.UnpackedFloat.unpackSign (spec := Format.binary32) a.bits.toBitVec =
        Float.Model.UnpackedFloat.unpackSign (spec := Format.binary32) b.bits.toBitVec := by
      generalize hxa : Float.Model.UnpackedFloat.unpackSign (spec := Format.binary32)
        a.bits.toBitVec = sa at hSgnEq ⊢
      generalize hxb : Float.Model.UnpackedFloat.unpackSign (spec := Format.binary32)
        b.bits.toBitVec = sb at hSgnEq ⊢
      have hsa : sa.toNat = 0 ∨ sa.toNat = 1 := by have := sa.isLt; omega
      have hsb : sb.toNat = 0 ∨ sb.toNat = 1 := by have := sb.isLt; omega
      rcases hsa with ha0 | ha1 <;> rcases hsb with hb0 | hb1
      · exact BitVec.eq_of_toNat_eq (ha0.trans hb0.symm)
      · have hA : sa = 0#1 := BitVec.eq_of_toNat_eq ha0
        have hB : sb = 1#1 := BitVec.eq_of_toNat_eq hb1
        rw [hA, hB] at hSgnEq
        exfalso; revert hSgnEq; decide
      · have hA : sa = 1#1 := BitVec.eq_of_toNat_eq ha1
        have hB : sb = 0#1 := BitVec.eq_of_toNat_eq hb0
        rw [hA, hB] at hSgnEq
        exfalso; revert hSgnEq; decide
      · exact BitVec.eq_of_toNat_eq (ha1.trans hb1.symm)
    rw [← hUa, ← hUb, hBv]
  have hMagNat : a.bits.toNat % 2 ^ 31 = b.bits.toNat % 2 ^ 31 := by
    have h1 : a.magnitude = a.bits.toNat % 2 ^ 31 := by
      change (a.bits &&& 0x7fffffff).toNat = a.bits.toNat % 2 ^ 31
      change a.bits.toNat &&& (2 ^ 31 - 1) = a.bits.toNat % 2 ^ 31
      exact Nat.and_two_pow_sub_one_eq_mod a.bits.toNat 31
    have h2 : b.magnitude = b.bits.toNat % 2 ^ 31 := by
      change (b.bits &&& 0x7fffffff).toNat = b.bits.toNat % 2 ^ 31
      change b.bits.toNat &&& (2 ^ 31 - 1) = b.bits.toNat % 2 ^ 31
      exact Nat.and_two_pow_sub_one_eq_mod b.bits.toNat 31
    rw [← h1, ← h2, hMag]
  have hBitsNat : a.bits.toNat = b.bits.toNat := by
    have hDa := Nat.div_add_mod a.bits.toNat (2 ^ 31)
    have hDb := Nat.div_add_mod b.bits.toNat (2 ^ 31)
    omega
  cases a with
  | mk ba =>
    cases b with
    | mk bb =>
      congr 1; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      exact hBitsNat

theorem saturate32_val (lo hi raw : Binary32) (hlo : lo.Finite) (hhi : hi.Finite)
    (hord : numerical32 lo ≤ numerical32 hi) (hraw : raw.Finite) :
    numerical32 (raw.saturate lo hi) =
      max (numerical32 lo) (min (numerical32 hi) (numerical32 raw)) := by
  have hS := saturate32_exact lo hi raw hlo hhi hord
  rcases lt_or_ge (numerical32 raw) (numerical32 lo) with hLt | hGe
  · rw [hS.2.2.2.2.2.1 hraw hLt, min_eq_right (le_trans hLt.le hord), max_eq_left hLt.le]
  · rcases lt_or_ge (numerical32 hi) (numerical32 raw) with hGt | hLe
    · rw [hS.2.2.2.2.2.2.1 hraw hGt, min_eq_left hGt.le, max_eq_right hord]
    · rw [hS.2.2.2.2.2.2.2 hraw hGe hLe, min_eq_right hLe, max_eq_right hGe]

theorem b32_sub_finite (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hBound : |numerical32 a - numerical32 b| ≤ 512) : (a.sub b).Finite := by
  have ln := (canonical32 a ha).2.1
  have rn := (canonical32 b hb).2.1
  have hOp := AcornVerif.CurrentOperations.model_sub_dyadic_local
    Format.binary32 (decoded32 a) (decoded32 b) ln rn 9 (by
      have h9 : (2 : ℚ) ^ (9 : Int) = 512 := by norm_num
      rw [h9]; exact hBound)
  have hErr : |unpackedValue
      (Float.Model.UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b)) -
      (numerical32 a - numerical32 b)| ≤ 1 := by
    have hR : (2 : ℚ) ^ (max ((9 : Int) + 1 - Format.binary32.mantissaBits)
        Format.binary32.minExponent) / 2 ≤ 1 := by
      norm_num [Format.mantissaBits, Format.minExponent]
    exact hOp.2.trans hR
  have hFits : ModelFits Format.binary32
      (Float.Model.UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b)) := by
    apply model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hOp.1) 10
      (by decide)
    have hTri := abs_add_le
      (unpackedValue
        (Float.Model.UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b)) -
        (numerical32 a - numerical32 b)) (numerical32 a - numerical32 b)
    rw [sub_add_cancel] at hTri
    have h10 : (2 : ℚ) ^ (10 : Int) = 1024 := by norm_num
    rw [h10]; linarith only [hTri, hErr, hBound]
  have hDec : decoded32 (a.sub b) =
      Float.Model.UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b) := by
    change Float.Model.UnpackedFloat.unpack Format.binary32
      (Float.Model.UnpackedFloat.pack Format.binary32
        (Float.Model.UnpackedFloat.sub Format.binary32
          (Float32.Model.ofBits a.bits).unpack (Float32.Model.ofBits b.bits).unpack)) = _
    rw [model_ofBits32_decoded a ha, model_ofBits32_decoded b hb]
    exact model_unpack_pack_normalized Format.binary32 _ hOp.1 hFits
  exact (model_decoded32_finite _).mp (by rw [hDec]; exact model_normalized_finite _ _ hOp.1)

theorem b32_div_finite (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hbNz : numerical32 b ≠ 0) (hBound : |numerical32 a / numerical32 b| ≤ 512) :
    (a.div b).Finite := by
  have ln := (canonical32 a ha).2.1
  have rn := (canonical32 b hb).2.1
  have hOp := AcornVerif.CurrentDivision.model_div_dyadic_local
    Format.binary32 (decoded32 a) (decoded32 b) ln rn hbNz 9 (by
      have h9 : (2 : ℚ) ^ (9 : Int) = 512 := by norm_num
      rw [h9]; exact hBound)
  have hErr : |unpackedValue
      (Float.Model.UnpackedFloat.div Format.binary32 (decoded32 a) (decoded32 b)) -
      numerical32 a / numerical32 b| ≤ 1 := by
    have hR : 2 * (2 : ℚ) ^ (max ((9 : Int) + 1 - Format.binary32.mantissaBits)
        Format.binary32.minExponent) ≤ 1 := by
      norm_num [Format.mantissaBits, Format.minExponent]
    exact hOp.2.trans hR
  have hFits : ModelFits Format.binary32
      (Float.Model.UnpackedFloat.div Format.binary32 (decoded32 a) (decoded32 b)) := by
    apply model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hOp.1) 10
      (by decide)
    have hTri := abs_add_le
      (unpackedValue
        (Float.Model.UnpackedFloat.div Format.binary32 (decoded32 a) (decoded32 b)) -
        numerical32 a / numerical32 b) (numerical32 a / numerical32 b)
    rw [sub_add_cancel] at hTri
    have h10 : (2 : ℚ) ^ (10 : Int) = 1024 := by norm_num
    rw [h10]; linarith only [hTri, hErr, hBound]
  have hDec : decoded32 (a.div b) =
      Float.Model.UnpackedFloat.div Format.binary32 (decoded32 a) (decoded32 b) := by
    change Float.Model.UnpackedFloat.unpack Format.binary32
      (Float.Model.UnpackedFloat.pack Format.binary32
        (Float.Model.UnpackedFloat.div Format.binary32
          (Float32.Model.ofBits a.bits).unpack (Float32.Model.ofBits b.bits).unpack)) = _
    rw [model_ofBits32_decoded a ha, model_ofBits32_decoded b hb]
    exact model_unpack_pack_normalized Format.binary32 _ hOp.1 hFits
  exact (model_decoded32_finite _).mp (by rw [hDec]; exact model_normalized_finite _ _ hOp.1)

theorem narrow_eq_of_val {y : Binary64} {x : Binary32} (hy : y.Finite) (hx : x.Finite)
    (hB : |numerical32 x| ≤ 512) (hEq : numerical64 y = numerical32 x) :
    (Conversion.narrow y).Finite ∧ numerical32 (Conversion.narrow y) = numerical32 x := by
  have hN := narrow_finite_and_error y hy (B := 512) (by norm_num) (by
    rw [hEq]; exact cast_abs_le_real hB)
  refine ⟨hN.1, ?_⟩
  have hR := narrow_roundNearestEven y hy hN.1
  rw [hEq, roundNearestEven_exact32 x hx] at hR
  exact Rat.cast_injective hR

theorem exp_shift_bounds {y : ℝ} (hLo : -4 / 5 ≤ y) (hHi : y ≤ 4 / 5) :
    (1 + y / 4) ^ 4 ≤ Real.exp y ∧ Real.exp y ≤ ((1 - y / 4)⁻¹) ^ 4 := by
  have h1 : 0 < 1 + y / 4 := by linarith
  have h2 : 0 < 1 - y / 4 := by linarith
  have hLe1 : 1 + y / 4 ≤ Real.exp (y / 4) := by linarith [Real.add_one_le_exp (y / 4)]
  have hLe2 : 1 - y / 4 ≤ Real.exp (-(y / 4)) := by linarith [Real.add_one_le_exp (-(y / 4))]
  have hExp4 : (Real.exp (y / 4)) ^ 4 = Real.exp y := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hExpN4 : (Real.exp (-(y / 4))) ^ 4 = (Real.exp y)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  constructor
  · rw [← hExp4]
    exact pow_le_pow_left₀ h1.le hLe1 4
  · have hInv : Real.exp (y / 4) ≤ (1 - y / 4)⁻¹ := by
      rw [Real.exp_neg] at hLe2
      exact (le_inv_comm₀ h2 (Real.exp_pos _)).mp hLe2
    rw [← hExp4]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hInv 4

def g0Val (i : Nat) : ℚ :=
  numerical32 (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i))

def g0Lower32 : Binary32 := ⟨0x3be56042⟩

set_option maxRecDepth 16384 in
theorem initBgForUnit_gate_ge_aux (k : Nat) (hk : k < 8) :
    g0Lower32.less (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit (2 * k))) = true := by
  have hkC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hkC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem g0Lower32_spec : g0Lower32.Finite ∧ (7 : ℚ) / 1000 ≤ numerical32 g0Lower32 := by
  refine ⟨by decide, ?_⟩
  change (7 : ℚ) / 1000 ≤ (1 : ℚ) * 15032386 * (2 : ℚ) ^ (-31 : Int)
  norm_num

theorem g0Val_bounds (i : Nat) (hi : i < 16) (hEv : i % 2 = 0) :
    7 / 1000 ≤ g0Val i ∧ g0Val i ≤ initGateUpper i ∧ g0Val i ≤ 1 / 2 := by
  have hK : i = 2 * (i / 2) := by omega
  have hKlt : i / 2 < 8 := by omega
  rw [hK]
  have hLe := initBgForUnit_gate_le (i / 2) hKlt
  have hF := (unitAct32_props (Acorn.Cslu.initBgForUnit (2 * (i / 2)))).1
  have hGt := initBgForUnit_gate_ge_aux (i / 2) hKlt
  rw [numerical32_less _ _ g0Lower32_spec.1 hF, decide_eq_true_eq] at hGt
  have hUpHalf : initGateUpper (2 * (i / 2)) ≤ 1 / 2 := by
    have hkC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨ i / 2 = 4 ∨
        i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
    rcases hkC with h | h | h | h | h | h | h | h <;>
      (unfold initGateUpper; rw [Nat.mul_div_cancel_left _ (by decide), h]; norm_num)
  exact ⟨le_trans g0Lower32_spec.2 (le_of_lt hGt), hLe, hLe.trans hUpHalf⟩

theorem initBgForUnit_finite_bounds (i : Nat) (hi : i < 16) :
    (Acorn.Cslu.initBgForUnit i).Finite ∧
    -5 ≤ numerical32 (Acorn.Cslu.initBgForUnit i) ∧
    numerical32 (Acorn.Cslu.initBgForUnit i) ≤ 0 := by
  have hC : i / 2 = 0 ∨ i / 2 = 1 ∨ i / 2 = 2 ∨ i / 2 = 3 ∨ i / 2 = 4 ∨
      i / 2 = 5 ∨ i / 2 = 6 ∨ i / 2 = 7 := by omega
  unfold Acorn.Cslu.initBgForUnit
  rcases hC with h | h | h | h | h | h | h | h <;> rw [h]
  · exact ⟨by decide,
      by change (-5 : ℚ) ≤ 0; norm_num, by change (0 : ℚ) ≤ 0; norm_num⟩
  · refine ⟨by decide, ?_, ?_⟩
    · change (-5 : ℚ) ≤ (-1 : ℚ) * 16177909 * (2 : ℚ) ^ (-24 : Int); norm_num
    · change (-1 : ℚ) * 16177909 * (2 : ℚ) ^ (-24 : Int) ≤ 0; norm_num
  · refine ⟨by decide, ?_, ?_⟩
    · change (-5 : ℚ) ≤ (-1 : ℚ) * 14395527 * (2 : ℚ) ^ (-23 : Int); norm_num
    · change (-1 : ℚ) * 14395527 * (2 : ℚ) ^ (-23 : Int) ≤ 0; norm_num
  · refine ⟨by decide, ?_, ?_⟩
    · change (-5 : ℚ) ≤ (-1 : ℚ) * 10014560 * (2 : ℚ) ^ (-22 : Int); norm_num
    · change (-1 : ℚ) * 10014560 * (2 : ℚ) ^ (-22 : Int) ≤ 0; norm_num
  · refine ⟨by decide, ?_, ?_⟩
    · change (-5 : ℚ) ≤ (-1 : ℚ) * 12675613 * (2 : ℚ) ^ (-22 : Int); norm_num
    · change (-1 : ℚ) * 12675613 * (2 : ℚ) ^ (-22 : Int) ≤ 0; norm_num
  · refine ⟨by decide, ?_, ?_⟩
    · change (-5 : ℚ) ≤ (-1 : ℚ) * 15258073 * (2 : ℚ) ^ (-22 : Int); norm_num
    · change (-1 : ℚ) * 15258073 * (2 : ℚ) ^ (-22 : Int) ≤ 0; norm_num
  · refine ⟨by decide, ?_, ?_⟩
    · change (-5 : ℚ) ≤ (-1 : ℚ) * 8899581 * (2 : ℚ) ^ (-21 : Int); norm_num
    · change (-1 : ℚ) * 8899581 * (2 : ℚ) ^ (-21 : Int) ≤ 0; norm_num
  · refine ⟨by decide, ?_, ?_⟩
    · change (-5 : ℚ) ≤ (-1 : ℚ) * 10158997 * (2 : ℚ) ^ (-21 : Int); norm_num
    · change (-1 : ℚ) * 10158997 * (2 : ℚ) ^ (-21 : Int) ≤ 0; norm_num

theorem sigmoid_shift_bounds (i : Nat) (hi : i < 16) (bg : Binary32) (hBgF : bg.Finite)
    {d s : ℚ} (hs1 : 1 ≤ s) (hs10 : s ≤ 10) (hExp : Real.exp (d : ℝ) ≤ (s : ℝ))
    (hDiff : |numerical32 bg - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤ d) :
    g0Val i / s - 1 / 100000 ≤ numerical32 (Acorn.Cslu.unitAct32 .gate (admit32 bg)) ∧
    numerical32 (Acorn.Cslu.unitAct32 .gate (admit32 bg)) ≤ s * g0Val i + 1 / 100000 := by
  rw [admit32_of_finite bg hBgF]
  have hBg0F := (initBgForUnit_finite_bounds i hi).1
  have hU1 := (unitAct32_props bg).2.2.2.2.2.2.2.1 hBgF
  have hU0 := (unitAct32_props (Acorn.Cslu.initBgForUnit i)).2.2.2.2.2.2.2.1 hBg0F
  set x : ℝ := (numerical32 (Acorn.Cslu.initBgForUnit i) : ℝ)
  set x' : ℝ := (numerical32 bg : ℝ)
  have hDiffR : |x' - x| ≤ (d : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hDiff; simpa only [Rat.cast_abs, Rat.cast_sub] using this
  have hAbs := abs_le.mp hDiffR
  have hS1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hS10 : (s : ℝ) ≤ 10 := by exact_mod_cast hs10
  have hSPos : (0 : ℝ) < (s : ℝ) := by linarith
  have hD0 : 0 < 1 + Real.exp (-x) := by positivity
  have hD1 : 0 < 1 + Real.exp (-x') := by positivity
  have hDen1 : 1 + Real.exp (-x) ≤ (s : ℝ) * (1 + Real.exp (-x')) := by
    have hE1 : Real.exp (-x) = Real.exp (x' - x) * Real.exp (-x') := by
      rw [← Real.exp_add]; ring_nf
    have hE2 : Real.exp (x' - x) ≤ (s : ℝ) := (Real.exp_le_exp.mpr hAbs.2).trans hExp
    have hE3 : Real.exp (-x) ≤ (s : ℝ) * Real.exp (-x') := by
      rw [hE1]; exact mul_le_mul_of_nonneg_right hE2 (Real.exp_pos _).le
    nlinarith
  have hDen2 : 1 + Real.exp (-x') ≤ (s : ℝ) * (1 + Real.exp (-x)) := by
    have hE1 : Real.exp (-x') = Real.exp (x - x') * Real.exp (-x) := by
      rw [← Real.exp_add]; ring_nf
    have hE2 : Real.exp (x - x') ≤ (s : ℝ) := (Real.exp_le_exp.mpr (by linarith)).trans hExp
    have hE3 : Real.exp (-x') ≤ (s : ℝ) * Real.exp (-x) := by
      rw [hE1]; exact mul_le_mul_of_nonneg_right hE2 (Real.exp_pos _).le
    nlinarith
  have hSigUp : realSigmoid x' ≤ (s : ℝ) * realSigmoid x := by
    unfold realSigmoid
    have hDiv : (1 + Real.exp (-x)) / (s : ℝ) ≤ 1 + Real.exp (-x') :=
      (div_le_iff₀ hSPos).mpr (by linarith)
    have hInv := inv_anti₀ (by positivity) hDiv
    rw [inv_div, div_eq_mul_inv] at hInv
    exact hInv
  have hSigLo : realSigmoid x / (s : ℝ) ≤ realSigmoid x' := by
    unfold realSigmoid
    rw [div_eq_mul_inv, ← mul_inv]
    rw [inv_le_inv₀ (by positivity) hD1]
    linarith
  have hE1 := abs_le.mp hU1
  have hE0 := abs_le.mp hU0
  norm_num at hE1 hE0
  have hG0Eq : (g0Val i : ℝ) = (numerical32 (Acorn.Cslu.unitAct32 .gate
      (Acorn.Cslu.initBgForUnit i)) : ℝ) := rfl
  constructor
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast
    rw [hG0Eq]
    have h2 : (numerical32 (Acorn.Cslu.unitAct32 .gate (Acorn.Cslu.initBgForUnit i)) : ℝ) /
        (s : ℝ) ≤ (realSigmoid x + 1 / 8388608) / (s : ℝ) :=
      div_le_div_of_nonneg_right (by linarith [hE0.2]) hSPos.le
    have h3 : (1 / 8388608 : ℝ) / (s : ℝ) ≤ 1 / 8388608 :=
      div_le_self (by norm_num) hS1
    rw [add_div] at h2
    linarith [hE1.1, hSigLo, h2, h3]
  · apply (Rat.cast_le (K := ℝ)).mp; push_cast
    rw [hG0Eq]
    have h2 : (s : ℝ) * realSigmoid x ≤
        (s : ℝ) * ((numerical32 (Acorn.Cslu.unitAct32 .gate
          (Acorn.Cslu.initBgForUnit i)) : ℝ) + 1 / 8388608) :=
      mul_le_mul_of_nonneg_left (by linarith [hE0.1]) hSPos.le
    have hSm : (s : ℝ) * (1 / 8388608) ≤ 1 / 200000 := by nlinarith
    linarith [hE1.2, hSigUp, h2, hSm]

theorem realTanh_mono {x y : ℝ} (h : x ≤ y) : realTanh x ≤ realTanh y := by
  unfold realTanh
  have hP1 : 0 < Real.exp x + Real.exp (-x) := by positivity
  have hP2 : 0 < Real.exp y + Real.exp (-y) := by positivity
  rw [div_le_div_iff₀ hP1 hP2]
  have hE : Real.exp (x - y) ≤ Real.exp (y - x) := Real.exp_le_exp.mpr (by linarith)
  have hId1 : (Real.exp x - Real.exp (-x)) * (Real.exp y + Real.exp (-y)) =
      Real.exp (x + y) - Real.exp (-(x + y)) + Real.exp (x - y) - Real.exp (y - x) := by
    have e1 : Real.exp x * Real.exp y = Real.exp (x + y) := (Real.exp_add x y).symm
    have e2 : Real.exp (-x) * Real.exp (-y) = Real.exp (-(x + y)) := by
      rw [← Real.exp_add]; ring_nf
    have e3 : Real.exp x * Real.exp (-y) = Real.exp (x - y) := by
      rw [← Real.exp_add]; ring_nf
    have e4 : Real.exp (-x) * Real.exp y = Real.exp (y - x) := by
      rw [← Real.exp_add]; ring_nf
    linarith [e1, e2, e3, e4]
  have hId2 : (Real.exp y - Real.exp (-y)) * (Real.exp x + Real.exp (-x)) =
      Real.exp (x + y) - Real.exp (-(x + y)) + Real.exp (y - x) - Real.exp (x - y) := by
    have e1 : Real.exp y * Real.exp x = Real.exp (x + y) := by rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-y) * Real.exp (-x) = Real.exp (-(x + y)) := by
      rw [← Real.exp_add]; ring_nf
    have e3 : Real.exp y * Real.exp (-x) = Real.exp (y - x) := by
      rw [← Real.exp_add]; ring_nf
    have e4 : Real.exp (-y) * Real.exp x = Real.exp (x - y) := by
      rw [← Real.exp_add]; ring_nf
    linarith [e1, e2, e3, e4]
  linarith

theorem unitAct32_value_mono {x y : Binary32} (hx : x.Finite) (hy : y.Finite)
    (hle : numerical32 x ≤ numerical32 y) :
    numerical32 (Acorn.Cslu.unitAct32 .value x) ≤
      numerical32 (Acorn.Cslu.unitAct32 .value y) + 1 / 1000000 := by
  have hxE := abs_le.mp ((unitAct32_props x).2.2.2.2.2.2.2.2 hx)
  have hyE := abs_le.mp ((unitAct32_props y).2.2.2.2.2.2.2.2 hy)
  norm_num at hxE hyE
  have hM := realTanh_mono ((Rat.cast_le (K := ℝ)).mpr hle)
  apply (Rat.cast_le (K := ℝ)).mp; push_cast
  linarith [hxE.2, hyE.1, hM]

theorem unitAct32_value_sign_upper (s : ℚ) (hs : s = 1 ∨ s = -1)
    (x : Binary32) (hx : x.Finite) {B : ℚ} (hB0 : 0 ≤ B) (hSB : s * numerical32 x ≤ B) :
    s * numerical32 (Acorn.Cslu.unitAct32 .value x) ≤ B + 1 / 1000000 := by
  have hE := abs_le.mp ((unitAct32_props x).2.2.2.2.2.2.2.2 hx)
  norm_num at hE
  have hTanhLe : ∀ u : ℝ, 0 ≤ u → realTanh u ≤ u := fun u hu => by
    have hDiff : ∀ t : ℝ, HasDerivAt (fun y => y - realTanh y)
        (1 - 4 / (Real.exp t + Real.exp (-t)) ^ 2) t := fun t => by
      have hE1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
      have hE2 : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-t)) t := by
        have hC := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        rw [mul_neg_one] at hC; exact hC
      have hDenPos : 0 < Real.exp t + Real.exp (-t) := by positivity
      have hDiv := (hE1.sub hE2).div (hE1.add hE2) (ne_of_gt hDenPos)
      dsimp only [Pi.sub_apply, Pi.add_apply] at hDiv
      have hEqFn : realTanh = fun y => (Real.exp y - Real.exp (-y)) /
          (Real.exp y + Real.exp (-y)) := funext fun _ => rfl
      have hSimp : ((Real.exp t - -Real.exp (-t)) * (Real.exp t + Real.exp (-t)) -
          (Real.exp t - Real.exp (-t)) * (Real.exp t + -Real.exp (-t))) /
          (Real.exp t + Real.exp (-t)) ^ 2 = 4 / (Real.exp t + Real.exp (-t)) ^ 2 := by
        have hMul : Real.exp t * Real.exp (-t) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        congr 1; linear_combination 4 * hMul
      rw [hSimp] at hDiv
      exact (hasDerivAt_id t).sub (hEqFn ▸ hDiv)
    have hMono : Monotone (fun y : ℝ => y - realTanh y) := by
      refine monotone_of_deriv_nonneg (fun t => (hDiff t).differentiableAt) (fun t => ?_)
      rw [(hDiff t).deriv]
      have hMul : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hSq : 4 ≤ (Real.exp t + Real.exp (-t)) ^ 2 := by
        nlinarith [sq_nonneg (Real.exp t - Real.exp (-t)), hMul]
      have hPos : 0 < (Real.exp t + Real.exp (-t)) ^ 2 := by linarith
      have hLe : 4 / (Real.exp t + Real.exp (-t)) ^ 2 ≤ 1 := (div_le_one hPos).mpr hSq
      linarith
    have h0 := hMono hu
    dsimp only at h0
    have hRT0 : realTanh 0 = 0 := by unfold realTanh; simp
    rw [hRT0, sub_zero] at h0
    linarith
  have hTanhOdd : ∀ u : ℝ, realTanh (-u) = -realTanh u := fun u => by
    unfold realTanh; rw [neg_neg]; ring
  have hSR : (s : ℝ) * realTanh (numerical32 x : ℝ) ≤ (B : ℝ) := by
    rcases hs with rfl | rfl
    · simp only [Rat.cast_one, one_mul] at hSB ⊢
      by_cases hx0 : (0 : ℝ) ≤ (numerical32 x : ℝ)
      · exact (hTanhLe _ hx0).trans (by exact_mod_cast hSB)
      · have hNeg : realTanh (numerical32 x : ℝ) ≤ 0 := by
          have := realTanh_mono (le_of_lt (lt_of_not_ge hx0))
          have hT0 : realTanh 0 = 0 := by unfold realTanh; simp
          linarith
        exact hNeg.trans (by exact_mod_cast hB0)
    · simp only [Rat.cast_neg, Rat.cast_one, neg_mul, one_mul] at hSB ⊢
      rw [← hTanhOdd]
      by_cases hx0 : (0 : ℝ) ≤ -(numerical32 x : ℝ)
      · exact (hTanhLe _ hx0).trans (by
          have := (Rat.cast_le (K := ℝ)).mpr hSB; push_cast at this; linarith)
      · have hNeg : realTanh (-(numerical32 x : ℝ)) ≤ 0 := by
          have := realTanh_mono (le_of_lt (lt_of_not_ge hx0))
          have hT0 : realTanh 0 = 0 := by unfold realTanh; simp
          linarith
        exact hNeg.trans (by exact_mod_cast hB0)
  apply (Rat.cast_le (K := ℝ)).mp; push_cast
  rcases hs with rfl | rfl <;> (push_cast at hSR ⊢; linarith [hE.1, hE.2, hSR])

theorem rtrlTrace32_small_props (ePrev g dLoc : Binary32)
    (he : ePrev.Finite) (hg : g.Finite) (hd : dLoc.Finite)
    (heB : |numerical32 ePrev| ≤ 4) (hg0 : 0 ≤ numerical32 g) (hg1 : numerical32 g ≤ 1)
    (hdB : |numerical32 dLoc| ≤ 4) :
    (Acorn.Cslu.rtrlTrace32 ePrev g dLoc).Finite ∧
    |(numerical32 (Acorn.Cslu.rtrlTrace32 ePrev g dLoc) : ℝ) -
      ((1 - (numerical32 g : ℝ)) * (numerical32 ePrev : ℝ) + (numerical32 dLoc : ℝ))| ≤
      1 / 100000 ∧
    (0 ≤ numerical32 ePrev → 0 ≤ numerical32 dLoc →
      0 ≤ numerical32 (Acorn.Cslu.rtrlTrace32 ePrev g dLoc)) := by
  have hF := (rtrlTrace32_props ePrev g dLoc).1
  unfold Acorn.Cslu.rtrlTrace32 at hF ⊢; dsimp only at hF ⊢
  rw [admit32_of_finite ePrev he, admit32_of_finite g hg, admit32_of_finite dLoc hd] at hF ⊢
  set e64 := Conversion.widen ePrev
  set g64 := Conversion.widen g
  set d64 := Conversion.widen dLoc
  have he64F := Conversion.widen_finite ePrev he
  have hg64F := Conversion.widen_finite g hg
  have hd64F := Conversion.widen_finite dLoc hd
  have he64V := numerical_widen_exact ePrev he
  have hg64V := numerical_widen_exact g hg
  have hd64V := numerical_widen_exact dLoc hd
  have hOm := binary64_sub_finite_error PortableTrig.one64 g64 one64_finite hg64F
    (by rw [one64_val, hg64V, abs_le]; constructor <;> linarith)
  set om := PortableTrig.one64.sub g64
  have hOmB := abs_le.mp hOm.2; rw [one64_val, hg64V] at hOmB
  have hOmNonneg : 0 ≤ numerical64 om := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero,
      binary64_sub_roundNearestEven PortableTrig.one64 g64 one64_finite hg64F hOm.1]
    exact roundNearestEven_nonneg Format.binary64 (by
      rw [one64_val, hg64V]; push_cast
      have hG1R := (Rat.cast_le (K := ℝ)).mpr hg1; norm_num at hG1R; linarith)
  have hOmAbs : |numerical64 om| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hM := binary64_mul_finite_error om e64 hOm.1 he64F
    (by rw [abs_mul, he64V]
        nlinarith [abs_nonneg (numerical64 om), abs_nonneg (numerical32 ePrev)])
  set prod := om.mul e64
  have hMB := abs_le.mp hM.2; rw [he64V] at hMB
  have hProdAbs : |numerical64 prod| ≤ 10 := by
    have h1 := abs_le.mp heB
    have h2 : |numerical64 om * numerical32 ePrev| ≤ 8 := by
      rw [abs_mul]; nlinarith [abs_nonneg (numerical64 om), abs_nonneg (numerical32 ePrev)]
    have h2' := abs_le.mp h2
    rw [abs_le]; constructor <;> linarith
  have hA := binary64_add_finite_error prod d64 hM.1 hd64F
    (by rw [hd64V]; have := abs_le.mp hProdAbs; have := abs_le.mp hdB
        rw [abs_le]; constructor <;> linarith)
  set sum64 := prod.add d64
  have hAB := abs_le.mp hA.2; rw [hd64V] at hAB
  have hSumAbs : |numerical64 sum64| ≤ 16 := by
    have := abs_le.mp hProdAbs; have := abs_le.mp hdB
    rw [abs_le]; constructor <;> linarith
  have hN := narrow_finite_and_error sum64 hA.1 (B := 16) (by norm_num) (cast_abs_le_real hSumAbs)
  rw [admit32_of_finite _ hN.1]
  have hUlp : ulp Format.binary32 (numerical64 sum64 : ℝ) ≤ (2 : ℝ) ^ (-19 : Int) := by
    have hB16 : |(numerical64 sum64 : ℝ)| ≤ (2 : ℝ) ^ (4 : Int) := by
      have h1 := cast_abs_le_real hSumAbs; norm_num at h1 ⊢; exact h1
    exact ulp32_le_of_abs_le_zpow (k := 4) (by norm_num) hB16
  refine ⟨hN.1, ?_, ?_⟩
  · have hErrN : |(numerical32 (Conversion.narrow sum64) : ℝ) - (numerical64 sum64 : ℝ)| ≤
        1 / 1000000 := by
      have h1 := hN.2
      norm_num at hUlp
      linarith
    have hOmR : |(numerical64 om : ℝ) - (1 - (numerical32 g : ℝ))| ≤ 1 / 100000000000 := by
      have h1 : |numerical64 om - (1 - numerical32 g)| ≤ 1 / 100000000000 := by
        rw [one64_val, hg64V] at hOm; exact hOm.2.trans (by norm_num)
      simpa using cast_abs_le_real h1
    have hMR : |(numerical64 prod : ℝ) - (numerical64 om : ℝ) * (numerical32 ePrev : ℝ)| ≤
        1 / 100000000000 := by
      have h1 : |numerical64 prod - numerical64 om * numerical32 ePrev| ≤ 1 / 100000000000 := by
        rw [he64V] at hM; exact hM.2.trans (by norm_num)
      simpa using cast_abs_le_real h1
    have hAR : |(numerical64 sum64 : ℝ) -
        ((numerical64 prod : ℝ) + (numerical32 dLoc : ℝ))| ≤
        1 / 100000000000 := by
      have h1 : |numerical64 sum64 - (numerical64 prod + numerical32 dLoc)| ≤
          1 / 100000000000 := by
        rw [hd64V] at hA; exact hA.2.trans (by norm_num)
      simpa using cast_abs_le_real h1
    have hDiffE : |((numerical64 om : ℝ) - (1 - (numerical32 g : ℝ))) *
        (numerical32 ePrev : ℝ)| ≤ 4 / 100000000000 := by
      rw [abs_mul]; have h2 := cast_abs_le_real heB; push_cast at h2
      nlinarith [abs_nonneg ((numerical64 om : ℝ) - (1 - (numerical32 g : ℝ)))]
    have hId : (numerical64 om : ℝ) * (numerical32 ePrev : ℝ) -
        (1 - (numerical32 g : ℝ)) * (numerical32 ePrev : ℝ) =
        ((numerical64 om : ℝ) - (1 - (numerical32 g : ℝ))) *
          (numerical32 ePrev : ℝ) := by ring
    have h1 := abs_le.mp hErrN; have h2 := abs_le.mp hMR; have h3 := abs_le.mp hAR
    have h4 := abs_le.mp hDiffE
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, hId]
  · intro he0 hd0
    have hProd0 : 0 ≤ numerical64 prod := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, binary64_mul_roundNearestEven om e64 hOm.1 he64F hM.1]
      exact roundNearestEven_nonneg Format.binary64 (mul_nonneg (by exact_mod_cast hOmNonneg)
        (by rw [he64V]; exact_mod_cast he0))
    have hSum0 : 0 ≤ numerical64 sum64 := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [Rat.cast_zero, binary64_add_roundNearestEven prod d64 hM.1 hd64F hA.1]
      exact roundNearestEven_nonneg Format.binary64 (add_nonneg (by exact_mod_cast hProd0)
        (by rw [hd64V]; exact_mod_cast hd0))
    apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_zero, narrow_roundNearestEven sum64 hA.1 hN.1]
    exact roundNearestEven_nonneg Format.binary32 (by exact_mod_cast hSum0)

end AcornVerif.V2.CsluZeroObs
