module

public import AcornAgentV2.Step
public import AcornVerif.V2.AgentV2Core
public import AcornVerif.V2.AgentV2Frame2
public import AcornVerif.Intent.Frame2Implementation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace AcornVerif.V2.AgentV2Frame2Float

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire
open Acorn.RealSwiftTd Acorn.CompactTrunk
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.CompactTrunk
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2
open AcornVerif.Intent.Frame2Implementation
open Float.Model (Format)

abbrev probeCfg : AgentConfig := AgentConfig.forWire binaryProbeWireInterface

abbrev probeZeroLatent : LatentVec probeCfg.latentDim :=
  Vector.replicate probeCfg.latentDim zeroLatent

def hitSign (hit : Bool) : ℚ := if hit then 1 else -1

theorem vec_get_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

theorem vec_get_map {α β : Type} {n : Nat} (f : α → β) (v : Vector α n) (i : Fin n) :
    (v.map f).get i = f (v.get i) := Vector.getElem_map f i.isLt

theorem narrow_finite_of_abs_le (y : Binary64) (hy : y.Finite) (hB : |numerical64 y| ≤ 1000) :
    (Conversion.narrow y).Finite :=
  narrow_finite_of_abs_lt y hy <|
    calc |(numerical64 y : ℝ)| ≤ (1000 : ℝ) := by exact_mod_cast hB
      _ < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Nat) := by norm_num

theorem b32_eq_zero_or_negZero (x : Binary32) (hF : x.Finite) (h0 : numerical32 x = 0) :
    x = Binary32.zero ∨ x = Binary32.zero.negate := by
  have hZ : Binary32.zero.Finite := by decide
  have hZ0 : numerical32 Binary32.zero = 0 := binary32_zero_numerical
  have hLe : x.key ≤ Binary32.zero.key :=
    (numerical32_order x .zero hF hZ).mp (by rw [h0, hZ0])
  have hGe : Binary32.zero.key ≤ x.key :=
    (numerical32_order .zero x hZ hF).mp (by rw [h0, hZ0])
  have hK : x.key = 0 := by
    have hZK : Binary32.zero.key = 0 := by decide
    omega
  rw [Binary32.key_eq_negative] at hK
  have hMag : x.magnitude = 0 := by
    cases hNeg : x.negative <;> simp only [hNeg, ↓reduceIte, Bool.false_eq_true] at hK <;> omega
  unfold Binary32.magnitude at hMag
  have hAnd : x.bits.toNat &&& (0x7fffffff : UInt32).toNat = 0 := by
    simpa [UInt32.toNat_and] using hMag
  have hMod : x.bits.toNat % 2 ^ 31 = 0 := by
    have hMask : (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 := by decide
    rw [hMask, Nat.and_two_pow_sub_one_eq_mod] at hAnd
    exact hAnd
  have hLt := x.bits.toNat_lt
  have hCases : x.bits.toNat = 0 ∨ x.bits.toNat = 2 ^ 31 := by omega
  rcases hCases with hC | hC
  · left; cases x; congr; exact UInt32.toNat_inj.mp hC
  · right; cases x; congr; exact UInt32.toNat_inj.mp (hC.trans (by decide))

theorem b64_eq_zero_or_negZero (x : Binary64) (hF : x.Finite) (h0 : numerical64 x = 0) :
    x = binary64Zero ∨ x = binary64Zero.negate := by
  have hU : (Conversion.magnitudeUnits64 x : ℚ) * (2 : ℚ) ^ (-1074 : Int) = 0 := by
    have hNum := numerical64_units x hF
    rw [h0] at hNum
    cases hSg : Float.Model.UnpackedFloat.Sign.ofBitVec
        (Float.Model.UnpackedFloat.unpackSign (spec := Format.binary64) x.bits.toBitVec) <;>
      simp only [hSg, signCoefficient] at hNum <;> linarith
  have hPow : (0 : ℚ) < (2 : ℚ) ^ (-1074 : Int) := zpow_pos (by norm_num) _
  have hMag0 : Conversion.magnitudeUnits64 x = 0 := by
    have hQ : (Conversion.magnitudeUnits64 x : ℚ) = 0 := by nlinarith
    exact_mod_cast hQ
  rw [Conversion.fields64_units] at hMag0
  dsimp only at hMag0
  have hExp0 : ((x.bits >>> 52) &&& 0x7ff).toNat = 0 := by
    by_contra hNe
    rw [ite_eq_right hNe] at hMag0
    have hPos : 0 < (2 ^ 52 + (x.bits &&& 0xfffffffffffff).toNat) *
        2 ^ (((x.bits >>> 52) &&& 0x7ff).toNat - 1) :=
      Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    omega
  rw [ite_eq_left hExp0] at hMag0
  have hFrac0 : (x.bits &&& 0xfffffffffffff).toNat = 0 := hMag0
  have hFracMod : x.bits.toNat % 2 ^ 52 = 0 := by
    have hM : (0xfffffffffffff : UInt64).toNat = 2 ^ 52 - 1 := by decide
    rw [UInt64.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod] at hFrac0
    exact hFrac0
  have hExpMod : (x.bits.toNat / 2 ^ 52) % 2 ^ 11 = 0 := by
    have hM : (0x7ff : UInt64).toNat = 2 ^ 11 - 1 := by decide
    have hS : (52 : UInt64).toNat % 64 = 52 := by decide
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hS, Nat.shiftRight_eq_div_pow, hM,
      Nat.and_two_pow_sub_one_eq_mod] at hExp0
    exact hExp0
  have hLt := x.bits.toNat_lt
  have hCases : x.bits.toNat = 0 ∨ x.bits.toNat = 2 ^ 63 := by omega
  rcases hCases with hC | hC
  · left; cases x; congr; exact UInt64.toNat_inj.mp hC
  · right; cases x; congr; exact UInt64.toNat_inj.mp (hC.trans (by decide))

theorem b64_zero_fin : binary64Zero.Finite := by decide
theorem b64_zero_num : numerical64 binary64Zero = 0 := by decide
theorem b64_one_fin : binary64One.Finite := by decide
theorem b64_one_num : numerical64 binary64One = 1 := by
  change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1; norm_num
theorem b64_half_fin : half64.Finite := by decide
theorem b64_half_num : numerical64 half64 = 1 / 2 := by
  change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-53 : Int) = 1 / 2; norm_num
theorem weightRange_bounds :
    numerical32 weightRange.lower = -16 ∧ numerical32 weightRange.upper = 16 := by
  constructor
  · change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = -16; norm_num
  · change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = 16; norm_num
theorem rewardRange_bounds :
    numerical32 rewardRange.lower = -64 ∧ numerical32 rewardRange.upper = 64 := by
  constructor
  · change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = -64; norm_num
  · change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = 64; norm_num
theorem valueRange_bounds :
    numerical32 valueRange.lower = -64 ∧ numerical32 valueRange.upper = 64 :=
  rewardRange_bounds
theorem unitSigned_bounds :
    numerical32 unitSigned.lower = -1 ∧ numerical32 unitSigned.upper = 1 := by
  constructor
  · change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num
  · exact binary32_one_numerical

theorem modelWeight_abs_le (w : ModelWeight) : |numerical32 w.value| ≤ 16 := by
  rcases weightRange_bounds with ⟨hBL, hBU⟩
  have hLo := (numerical32_order _ _ weightRange.lowerFinite w.legal.1).mpr w.legal.2.1
  have hHi := (numerical32_order _ _ w.legal.1 weightRange.upperFinite).mpr w.legal.2.2
  rw [abs_le]; constructor <;> linarith

theorem valueScalar_abs_le (v : ValueScalar) : |numerical32 v.value| ≤ 64 := by
  rcases rewardRange_bounds with ⟨hBL, hBU⟩
  have hLo := (numerical32_order _ _ rewardRange.lowerFinite v.legal.1).mpr v.legal.2.1
  have hHi := (numerical32_order _ _ v.legal.1 rewardRange.upperFinite).mpr v.legal.2.2
  rw [abs_le]; constructor <;> linarith

theorem strictDiscount_bounds (g : StrictDiscount) :
    0 ≤ numerical32 g.value ∧ numerical32 g.value ≤ 1 := by
  have hLo := (numerical32_order _ _ strictDiscountRange.lowerFinite g.legal.1).mpr g.legal.2.1
  have hHi := (numerical32_order _ _ g.legal.1 strictDiscountRange.upperFinite).mpr g.legal.2.2
  have hZ : numerical32 strictDiscountRange.lower = 0 := binary32_zero_numerical
  have hU : numerical32 strictDiscountRange.upper = 1023 / 1024 := by
    change (1 : ℚ) * 16760832 * (2 : ℚ) ^ (-24 : Int) = 1023 / 1024; norm_num
  constructor <;> linarith

theorem unitProb_bounds (p : UnitProb) :
    0 ≤ numerical32 p.value ∧ numerical32 p.value ≤ 1 := by
  have hLo := (numerical32_order _ _ unitInterval.lowerFinite p.legal.1).mpr p.legal.2.1
  have hHi := (numerical32_order _ _ p.legal.1 unitInterval.upperFinite).mpr p.legal.2.2
  have hZ : numerical32 unitInterval.lower = 0 := binary32_zero_numerical
  have hU : numerical32 unitInterval.upper = 1 := binary32_one_numerical
  constructor <;> linarith

theorem b64_mul_zero_r (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical64 y = 0) : (x.mul y).Finite ∧ numerical64 (x.mul y) = 0 := by
  have hF := (binary64_mul_finite_error x y hx hy (by rw [hy0]; norm_num)).1
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hR
  exact ⟨hF, by exact_mod_cast hR⟩

theorem b64_mul_zero_l (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) : (x.mul y).Finite ∧ numerical64 (x.mul y) = 0 := by
  have hF := (binary64_mul_finite_error x y hx hy (by rw [hx0]; norm_num)).1
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
  exact ⟨hF, by exact_mod_cast hR⟩

theorem b64_add_zero_l (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) (hyB : |numerical64 y| ≤ 1000) :
    (x.add y).Finite ∧ numerical64 (x.add y) = numerical64 y := by
  have hF := (binary64_add_finite_error x y hx hy (by rw [hx0, zero_add]; linarith)).1
  have hR := binary64_add_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_add, roundNearestEven_exact64 y hy] at hR
  exact ⟨hF, by exact_mod_cast hR⟩

theorem b64_add_zero_r (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical64 y = 0) (hxB : |numerical64 x| ≤ 1000) :
    (x.add y).Finite ∧ numerical64 (x.add y) = numerical64 x := by
  have hF := (binary64_add_finite_error x y hx hy (by rw [hy0, add_zero]; linarith)).1
  have hR := binary64_add_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, add_zero, roundNearestEven_exact64 x hx] at hR
  exact ⟨hF, by exact_mod_cast hR⟩

theorem b64_mul_one_l (y : Binary64) (hy : y.Finite) (hyB : |numerical64 y| ≤ 1000) :
    (binary64One.mul y).Finite ∧ numerical64 (binary64One.mul y) = numerical64 y := by
  have hF := (binary64_mul_finite_error binary64One y b64_one_fin hy
    (by rw [b64_one_num, one_mul]; linarith)).1
  have hR := binary64_mul_roundNearestEven binary64One y b64_one_fin hy hF
  rw [b64_one_num, Rat.cast_one, one_mul, roundNearestEven_exact64 y hy] at hR
  exact ⟨hF, by exact_mod_cast hR⟩

theorem narrow_zero_of_num64 (y : Binary64) (hy : y.Finite) (hy0 : numerical64 y = 0) :
    (Conversion.narrow y).Finite ∧ numerical32 (Conversion.narrow y) = 0 := by
  have hF := narrow_finite_of_abs_lt y hy (by rw [hy0]; norm_num)
  have hR := narrow_roundNearestEven y hy hF
  rw [hy0, Rat.cast_zero, roundNearestEven_zero] at hR
  exact ⟨hF, by exact_mod_cast hR⟩

theorem narrow_widen_num32 (x : Binary32) (hx : x.Finite) (hB : |numerical32 x| ≤ 1000) :
    (Conversion.narrow (Conversion.widen x)).Finite ∧
      numerical32 (Conversion.narrow (Conversion.widen x)) = numerical32 x := by
  have hwF := Conversion.widen_finite x hx
  have hwN := numerical_widen_exact x hx
  have hF := narrow_finite_of_abs_le _ hwF (by rw [hwN]; exact hB)
  have hR := narrow_roundNearestEven _ hwF hF
  rw [hwN, roundNearestEven_exact32 x hx] at hR
  exact ⟨hF, by exact_mod_cast hR⟩

theorem tanh_zero_of_num32 (x : Binary32) (hx : x.Finite) (h0 : numerical32 x = 0) :
    (Portable.tanh x).Finite ∧ numerical32 (Portable.tanh x) = 0 := by
  rcases b32_eq_zero_or_negZero x hx h0 with rfl | rfl
  · exact ⟨by decide, by change numerical32 Binary32.zero = 0; exact binary32_zero_numerical⟩
  · have hEq : Portable.tanh Binary32.zero.negate = Binary32.zero := by decide
    rw [hEq]
    exact ⟨by decide, binary32_zero_numerical⟩

theorem project_eq_of_contains (range : Interval32) (x : Binary32) (hC : range.Contains x) :
    (Bounded32.project range x).value = x :=
  range.saturate_identity x hC

theorem project_zero_of_num (range : Interval32) (hLo : numerical32 range.lower ≤ 0)
    (hHi : 0 ≤ numerical32 range.upper) (x : Binary32) (hx : x.Finite) (h0 : numerical32 x = 0) :
    numerical32 (Bounded32.project range x).value = 0 := by
  have hC : range.Contains x :=
    ⟨hx, (numerical32_order _ _ range.lowerFinite hx).mp (by rw [h0]; exact hLo),
      (numerical32_order _ _ hx range.upperFinite).mp (by rw [h0]; exact hHi)⟩
  rw [project_eq_of_contains range x hC, h0]

theorem project_sign_pres (range : Interval32) (hLo : numerical32 range.lower ≤ 0)
    (hHi : 0 ≤ numerical32 range.upper) (hit : Bool) (x : Binary32) (hx : x.Finite)
    (hS : 0 ≤ hitSign hit * numerical32 x) :
    0 ≤ hitSign hit * numerical32 (Bounded32.project range x).value := by
  have hNN : x.isNaN = false := Binary32.finite_not_nan x hx
  change 0 ≤ hitSign hit * numerical32 (range.saturate x)
  rw [Interval32.saturate, Binary32.saturate_eq_less, hNN, Bool.false_or]
  by_cases hL : x.less range.lower = true
  · simp only [hL, ↓reduceIte]
    have hLt : numerical32 x < numerical32 range.lower :=
      of_decide_eq_true ((numerical32_less x range.lower hx range.lowerFinite).symm.trans hL)
    cases hit <;>
      simp only [hitSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at hS ⊢ <;>
      linarith
  · rw [Bool.eq_false_iff.mpr hL]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hU : range.upper.less x = true
    · simp only [hU, ↓reduceIte]
      have hGt : numerical32 range.upper < numerical32 x :=
        of_decide_eq_true ((numerical32_less range.upper x range.upperFinite hx).symm.trans hU)
      cases hit <;>
        simp only [hitSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at hS ⊢ <;>
        linarith
    · rw [Bool.eq_false_iff.mpr hU]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hS

theorem b64_sign_pres_narrow (hit : Bool) (y : Binary64) (hy : y.Finite)
    (hB : |numerical64 y| ≤ 1000) (hS : 0 ≤ hitSign hit * numerical64 y) :
    (Conversion.narrow y).Finite ∧ 0 ≤ hitSign hit * numerical32 (Conversion.narrow y) := by
  have hF := narrow_finite_of_abs_le y hy hB
  have hR := narrow_roundNearestEven y hy hF
  refine ⟨hF, ?_⟩
  cases hit
  · simp only [hitSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hS ⊢
    have hLeR : (numerical64 y : ℝ) ≤ 0 := by exact_mod_cast (by linarith : numerical64 y ≤ 0)
    have hMono := roundNearestEven_mono Format.binary32 hLeR
    rw [← hR, roundNearestEven_zero] at hMono
    have hQ : numerical32 (Conversion.narrow y) ≤ 0 := by exact_mod_cast hMono
    linarith
  · simp only [hitSign, ↓reduceIte, one_mul] at hS ⊢
    have hGeR : (0 : ℝ) ≤ (numerical64 y : ℝ) := by exact_mod_cast hS
    have hMono := roundNearestEven_mono Format.binary32 hGeR
    rw [← hR, roundNearestEven_zero] at hMono
    exact_mod_cast hMono

theorem b64_add_sign_pres (hit : Bool) (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical64 x + numerical64 y| ≤ 1000)
    (hSx : 0 ≤ hitSign hit * numerical64 x) (hSy : 0 ≤ hitSign hit * numerical64 y) :
    (x.add y).Finite ∧ 0 ≤ hitSign hit * numerical64 (x.add y) := by
  have hF := (binary64_add_finite_error x y hx hy (by linarith)).1
  have hR := binary64_add_roundNearestEven x y hx hy hF
  refine ⟨hF, ?_⟩
  cases hit
  · simp only [hitSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hSx hSy ⊢
    have hLeR : (numerical64 x : ℝ) + (numerical64 y : ℝ) ≤ 0 := by
      exact_mod_cast (by linarith : numerical64 x + numerical64 y ≤ 0)
    have hMono := roundNearestEven_mono Format.binary64 hLeR
    rw [← hR, roundNearestEven_zero] at hMono
    have hQ : numerical64 (x.add y) ≤ 0 := by exact_mod_cast hMono
    linarith
  · simp only [hitSign, ↓reduceIte, one_mul] at hSx hSy ⊢
    have hGeR : (0 : ℝ) ≤ (numerical64 x : ℝ) + (numerical64 y : ℝ) := by
      exact_mod_cast (by linarith : 0 ≤ numerical64 x + numerical64 y)
    have hMono := roundNearestEven_mono Format.binary64 hGeR
    rw [← hR, roundNearestEven_zero] at hMono
    exact_mod_cast hMono

theorem b64_mul_nonneg_sign_pres (hit : Bool) (c x : Binary64) (hc : c.Finite) (hx : x.Finite)
    (hc0 : 0 ≤ numerical64 c) (hB : |numerical64 c * numerical64 x| ≤ 1000)
    (hSx : 0 ≤ hitSign hit * numerical64 x) :
    (c.mul x).Finite ∧ 0 ≤ hitSign hit * numerical64 (c.mul x) := by
  have hF := (binary64_mul_finite_error c x hc hx (by linarith)).1
  have hR := binary64_mul_roundNearestEven c x hc hx hF
  refine ⟨hF, ?_⟩
  cases hit
  · simp only [hitSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hSx ⊢
    have hProd : numerical64 c * numerical64 x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc0 (by linarith)
    have hMono := roundNearestEven_mono Format.binary64
      (show (numerical64 c : ℝ) * (numerical64 x : ℝ) ≤ 0 by exact_mod_cast hProd)
    rw [← hR, roundNearestEven_zero] at hMono
    have hQ : numerical64 (c.mul x) ≤ 0 := by exact_mod_cast hMono
    linarith
  · simp only [hitSign, ↓reduceIte, one_mul] at hSx ⊢
    have hProd : 0 ≤ numerical64 c * numerical64 x := mul_nonneg hc0 hSx
    have hMono := roundNearestEven_mono Format.binary64
      (show (0 : ℝ) ≤ (numerical64 c : ℝ) * (numerical64 x : ℝ) by exact_mod_cast hProd)
    rw [← hR, roundNearestEven_zero] at hMono
    exact_mod_cast hMono

theorem blended64_halfSum_zero (qSarsa qPlan : Binary32) (hSF : qSarsa.Finite) (hPF : qPlan.Finite)
    (hS0 : numerical32 qSarsa = 0) (hP0 : numerical32 qPlan = 0) :
    let res := Conversion.narrow
      (half64.mul ((Conversion.widen qSarsa).add (Conversion.widen qPlan)))
    res.Finite ∧ numerical32 res = 0 := by
  have hWS := Conversion.widen_finite qSarsa hSF
  have hWP := Conversion.widen_finite qPlan hPF
  have hWS0 : numerical64 (Conversion.widen qSarsa) = 0 := by rw [numerical_widen_exact _ hSF, hS0]
  have hWP0 : numerical64 (Conversion.widen qPlan) = 0 := by rw [numerical_widen_exact _ hPF, hP0]
  have hAdd := b64_add_zero_l _ _ hWS hWP hWS0 (by rw [hWP0, abs_zero]; norm_num)
  have hMul := b64_mul_zero_r half64 _ b64_half_fin hAdd.1 (hAdd.2.trans hWP0)
  exact narrow_zero_of_num64 _ hMul.1 hMul.2

theorem blended64_halfSum_sign_gap (qSarsa qPlan : Binary32) (hit : Bool)
    (hSF : qSarsa.Finite) (hPF : qPlan.Finite)
    (hSAbs : |numerical32 qSarsa| ≤ 1) (hPAbs : |numerical32 qPlan| ≤ 16)
    (hSGap : (1 : ℚ) / 65536 ≤ hitSign hit * numerical32 qSarsa)
    (hPSign : 0 ≤ hitSign hit * numerical32 qPlan) :
    let res := Conversion.narrow
      (half64.mul ((Conversion.widen qSarsa).add (Conversion.widen qPlan)))
    res.Finite ∧ |numerical32 res| ≤ 16 ∧ (1 : ℚ) / 200000 ≤ hitSign hit * numerical32 res := by
  have hWSF := Conversion.widen_finite qSarsa hSF
  have hWPF := Conversion.widen_finite qPlan hPF
  have hWSN := numerical_widen_exact qSarsa hSF
  have hWPN := numerical_widen_exact qPlan hPF
  set sum64 := (Conversion.widen qSarsa).add (Conversion.widen qPlan)
  have hSumAbs : |numerical64 (Conversion.widen qSarsa) +
      numerical64 (Conversion.widen qPlan)| ≤ 17 := by
    rw [hWSN, hWPN]; linarith [abs_add_le (numerical32 qSarsa) (numerical32 qPlan)]
  have hAdd := binary64_add_finite_error _ _ hWSF hWPF (by linarith)
  have hAddErr : |numerical64 sum64 - (numerical32 qSarsa + numerical32 qPlan)| ≤
      1 / 10000000 := by
    have hE := hAdd.2; rw [hWSN, hWPN] at hE; linarith
  have hSumB : |numerical64 sum64| ≤ 18 := by
    have hTri := abs_sub_abs_le_abs_sub (numerical64 sum64)
      (numerical32 qSarsa + numerical32 qPlan)
    linarith [abs_add_le (numerical32 qSarsa) (numerical32 qPlan)]
  have hMul := binary64_mul_finite_error half64 sum64 b64_half_fin hAdd.1
    (by rw [b64_half_num, abs_mul]; norm_num; linarith)
  set prod := half64.mul sum64
  have hProdErr : |numerical64 prod - (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan)| ≤
      1 / 1000000 := by
    have hE := hMul.2; rw [b64_half_num] at hE
    have hTri := abs_add_le
      (numerical64 prod - (1 / 2 : ℚ) * numerical64 sum64)
      ((1 / 2 : ℚ) * (numerical64 sum64 - (numerical32 qSarsa + numerical32 qPlan)))
    rw [abs_mul, show |(1 / 2 : ℚ)| = 1 / 2 by norm_num] at hTri
    have hId : numerical64 prod - (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan) =
        (numerical64 prod - (1 / 2 : ℚ) * numerical64 sum64) +
        (1 / 2 : ℚ) * (numerical64 sum64 - (numerical32 qSarsa + numerical32 qPlan)) := by ring
    rw [hId]; linarith
  have hProdAbs : |numerical64 prod| ≤ 10 := by
    have hTri := abs_sub_abs_le_abs_sub (numerical64 prod)
      ((1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan))
    have hHalf : |(1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan)| ≤ 9 := by
      rw [abs_mul]; norm_num; linarith [abs_add_le (numerical32 qSarsa) (numerical32 qPlan)]
    linarith
  have hNarF : (Conversion.narrow prod).Finite :=
    narrow_finite_of_abs_le prod hMul.1 (by linarith)
  have hNarR := narrow_roundNearestEven prod hMul.1 hNarF
  have hUlp : ulp Format.binary32 (numerical64 prod : ℝ) ≤ (2 : ℝ) ^ (-19 : Int) := by
    rw [← ulp_abs]
    have hZ := ulp_zpow Format.binary32 4
    have hExp : Format.binary32.targetExponent (4 + 1) = -19 := by decide
    have h16 : |(numerical64 prod : ℝ)| ≤ (2 : ℝ) ^ (4 : Int) := by
      rw [show (2 : ℝ) ^ (4 : Int) = 16 by norm_num]
      exact_mod_cast (by linarith : |numerical64 prod| ≤ 16)
    exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) h16) (by rw [hZ, hExp])
  have hNarErrR : |(numerical32 (Conversion.narrow prod) : ℝ) - (numerical64 prod : ℝ)| ≤
      1 / 1000000 := by
    rw [hNarR]
    exact le_trans (roundNearestEven_half_ulp Format.binary32 (numerical64 prod : ℝ))
      (le_trans (div_le_div_of_nonneg_right hUlp (by norm_num)) (by norm_num))
  have hNarErr : |numerical32 (Conversion.narrow prod) - numerical64 prod| ≤ 1 / 1000000 := by
    refine Rat.cast_le (K := ℝ).mp ?_
    push_cast
    exact hNarErrR
  have hTotalErr : |numerical32 (Conversion.narrow prod) -
      (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan)| ≤ 2 / 1000000 := by
    have hId : numerical32 (Conversion.narrow prod) -
        (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan) =
        (numerical32 (Conversion.narrow prod) - numerical64 prod) +
        (numerical64 prod - (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan)) := by ring
    rw [hId]; linarith [abs_add_le (numerical32 (Conversion.narrow prod) - numerical64 prod)
      (numerical64 prod - (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan))]
  refine ⟨hNarF, ?_, ?_⟩
  · have hTri := abs_sub_abs_le_abs_sub (numerical32 (Conversion.narrow prod)) (numerical64 prod)
    linarith
  · have hA := abs_le.mp hTotalErr
    cases hit <;> simp only [hitSign, Bool.false_eq_true, ↓reduceIte] at hSGap hPSign ⊢ <;> linarith

theorem dotProductWide_zeroLatent {d : Nat} (w : Vector ModelWeight d)
    (z : LatentVec d) (hz : ∀ i : Fin d, numerical32 (z.get i).value = 0) :
    (dotProductWideCosted w z).val.Finite ∧ numerical64 (dotProductWideCosted w z).val = 0 := by
  rw [dotProductWideCosted_val_eq]
  have hFold : ∀ (items : List (Fin d)) (acc : Binary64), acc.Finite → numerical64 acc = 0 →
      let res := items.foldl (fun a idx => a.add ((Conversion.widen (w.get idx).value).mul
        (Conversion.widen (z.get idx).value))) acc
      res.Finite ∧ numerical64 res = 0 := by
    intro items
    induction items with
    | nil => intro acc hF h0; exact ⟨hF, h0⟩
    | cons idx rest ih =>
      intro acc hF h0
      rw [List.foldl_cons]
      have hW := Conversion.widen_finite _ (w.get idx).legal.1
      have hZ := Conversion.widen_finite _ (z.get idx).legal.1
      have hZ0 : numerical64 (Conversion.widen (z.get idx).value) = 0 := by
        rw [numerical_widen_exact _ (z.get idx).legal.1, hz idx]
      have hM := b64_mul_zero_r _ _ hW hZ hZ0
      have hA := b64_add_zero_l acc _ hF hM.1 h0 (by rw [hM.2, abs_zero]; norm_num)
      exact ih _ hA.1 (hA.2.trans hM.2)
  exact hFold (List.finRange d) binary64Zero b64_zero_fin b64_zero_num

theorem affineWide_zeroLatent {d : Nat} (w : Vector ModelWeight d) (b : ModelWeight)
    (z : LatentVec d) (hz : ∀ i : Fin d, numerical32 (z.get i).value = 0) :
    (affineWideCosted w b z).val.Finite ∧
      numerical64 (affineWideCosted w b z).val = numerical32 b.value := by
  rw [affineWideCosted_val_eq]
  have hD := dotProductWide_zeroLatent w z hz
  have hWB := Conversion.widen_finite b.value b.legal.1
  have hWN := numerical_widen_exact b.value b.legal.1
  have hB16 := modelWeight_abs_le b
  have hA := b64_add_zero_l _ _ hD.1 hWB hD.2 (by rw [hWN]; linarith)
  exact ⟨hA.1, hA.2.trans hWN⟩

theorem linearHead_eval_zeroLatent {d : Nat} (head : LinearHead d)
    (z : LatentVec d) (hz : ∀ i : Fin d, numerical32 (z.get i).value = 0) :
    numerical32 (head.eval z).value = numerical32 head.bias.value := by
  rw [LinearHead.eval_eq]
  set aff := (affineWideCosted head.weights head.bias z).val
  have hAff := affineWide_zeroLatent head.weights head.bias z hz
  have hB16 := modelWeight_abs_le head.bias
  have hNarF := narrow_finite_of_abs_le aff hAff.1 (by rw [hAff.2]; linarith)
  have hNarR := narrow_roundNearestEven aff hAff.1 hNarF
  rw [hAff.2, roundNearestEven_exact32 head.bias.value head.bias.legal.1] at hNarR
  have hNarN : numerical32 (Conversion.narrow aff) = numerical32 head.bias.value := by
    exact_mod_cast hNarR
  rcases rewardRange_bounds with ⟨hRL, hRU⟩
  have hC : valueRange.Contains (Conversion.narrow aff) :=
    ⟨hNarF,
      (numerical32_order _ _ rewardRange.lowerFinite hNarF).mp
        (by rw [hRL, hNarN]; linarith [(abs_le.mp hB16).1]),
      (numerical32_order _ _ hNarF rewardRange.upperFinite).mp
        (by rw [hRU, hNarN]; linarith [(abs_le.mp hB16).2])⟩
  rw [project_eq_of_contains valueRange _ hC, hNarN]

theorem defaultPlannerStepSize_bounds :
    0 < numerical32 defaultPlannerStepSize.value ∧
      numerical32 defaultPlannerStepSize.value ≤ 1 / 2 := by
  have hN : numerical32 defaultPlannerStepSize.value = (10737418 : ℚ) * (2 : ℚ) ^ (-30 : Int) := by
    change (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-30 : Int) = _; ring
  rw [hN]; constructor <;> norm_num

theorem updateBias64_zero_of_zero (stepSize : UnitProb) (err64 : Binary64) (b : ModelWeight)
    (hE : err64.Finite) (hE0 : numerical64 err64 = 0) (hB0 : numerical32 b.value = 0) :
    numerical32 (updateBias64 stepSize err64 b).value = 0 := by
  rw [updateBias64_eq]
  have hS := Conversion.widen_finite stepSize.value stepSize.legal.1
  have hWB := Conversion.widen_finite b.value b.legal.1
  have hWB0 : numerical64 (Conversion.widen b.value) = 0 := by
    rw [numerical_widen_exact _ b.legal.1, hB0]
  have hM := b64_mul_zero_r _ _ hS hE hE0
  have hA := b64_add_zero_l _ _ hWB hM.1 hWB0 (by rw [hM.2, abs_zero]; norm_num)
  have hN := narrow_zero_of_num64 _ hA.1 (hA.2.trans hM.2)
  rcases weightRange_bounds with ⟨hWL, hWU⟩
  exact project_zero_of_num weightRange (by linarith) (by linarith) _ hN.1 hN.2

theorem updateBias64_from_zero_sign (hit : Bool) (err64 : Binary64) (b : ModelWeight)
    (hEF : err64.Finite) (hEB : |numerical64 err64| ≤ 128)
    (hES : 0 ≤ hitSign hit * numerical64 err64) (hB0 : numerical32 b.value = 0) :
    0 ≤ hitSign hit * numerical32 (updateBias64 defaultPlannerStepSize err64 b).value := by
  rw [updateBias64_eq]
  have hSt := defaultPlannerStepSize_bounds
  have hWS := Conversion.widen_finite defaultPlannerStepSize.value defaultPlannerStepSize.legal.1
  have hWSN := numerical_widen_exact defaultPlannerStepSize.value defaultPlannerStepSize.legal.1
  have hWB := Conversion.widen_finite b.value b.legal.1
  have hWB0 : numerical64 (Conversion.widen b.value) = 0 := by
    rw [numerical_widen_exact _ b.legal.1, hB0]
  have hMulB : |numerical64 (Conversion.widen defaultPlannerStepSize.value) *
      numerical64 err64| ≤ 100 := by
    rw [hWSN, abs_mul, abs_of_pos hSt.1]; nlinarith
  have hM := b64_mul_nonneg_sign_pres hit _ err64 hWS hEF (by rw [hWSN]; linarith) (by linarith) hES
  have hMErr := binary64_mul_finite_error _ err64 hWS hEF (by linarith)
  have hMAbs : |numerical64 ((Conversion.widen defaultPlannerStepSize.value).mul err64)| ≤ 120 := by
    have hTri := abs_sub_abs_le_abs_sub
      (numerical64 ((Conversion.widen defaultPlannerStepSize.value).mul err64))
      (numerical64 (Conversion.widen defaultPlannerStepSize.value) * numerical64 err64)
    linarith [hMErr.2]
  have hA := b64_add_zero_l _ _ hWB hM.1 hWB0 (by linarith)
  have hNar := b64_sign_pres_narrow hit _ hA.1 (by rw [hA.2]; linarith) (by rw [hA.2]; exact hM.2)
  rcases weightRange_bounds with ⟨hWL, hWU⟩
  exact project_sign_pres weightRange (by linarith) (by linarith) hit _ hNar.1 hNar.2

theorem updateBias64_sign_pres (hit : Bool) (b : ModelWeight) (pred target : Binary32)
    (hPF : pred.Finite) (hTF : target.Finite) (hPB : numerical32 pred = numerical32 b.value)
    (hTAbs : |numerical32 target| ≤ 64)
    (hBS : 0 ≤ hitSign hit * numerical32 b.value) (hTS : 0 ≤ hitSign hit * numerical32 target) :
    0 ≤ hitSign hit * numerical32 (updateBias64 defaultPlannerStepSize
      ((Conversion.widen target).sub (Conversion.widen pred)) b).value := by
  rw [updateBias64_eq]
  have hSt := defaultPlannerStepSize_bounds
  have hB16 := modelWeight_abs_le b
  have hWT := Conversion.widen_finite target hTF
  have hWP := Conversion.widen_finite pred hPF
  have hWTN := numerical_widen_exact target hTF
  have hWPN := numerical_widen_exact pred hPF
  have hDiffAbs : |numerical64 (Conversion.widen target) -
      numerical64 (Conversion.widen pred)| ≤ 80 := by
    rw [hWTN, hWPN, hPB]; linarith [abs_sub (numerical32 target) (numerical32 b.value)]
  have hSub := binary64_sub_finite_error _ _ hWT hWP (by linarith)
  set err64 := (Conversion.widen target).sub (Conversion.widen pred)
  have hSubR := binary64_sub_roundNearestEven _ _ hWT hWP hSub.1
  have hErrAbs : |numerical64 err64| ≤ 81 := by
    have hTri := abs_sub_abs_le_abs_sub (numerical64 err64)
      (numerical64 (Conversion.widen target) - numerical64 (Conversion.widen pred))
    linarith [hSub.2]
  have hWS := Conversion.widen_finite defaultPlannerStepSize.value defaultPlannerStepSize.legal.1
  have hWSN := numerical_widen_exact defaultPlannerStepSize.value defaultPlannerStepSize.legal.1
  have hMulB : |numerical64 (Conversion.widen defaultPlannerStepSize.value) *
      numerical64 err64| ≤ 50 := by
    rw [hWSN, abs_mul, abs_of_pos hSt.1]; nlinarith
  have hMul := binary64_mul_finite_error _ err64 hWS hSub.1 (by linarith)
  set delta64 := (Conversion.widen defaultPlannerStepSize.value).mul err64
  have hMulR := binary64_mul_roundNearestEven _ err64 hWS hSub.1 hMul.1
  have hDeltaAbs : |numerical64 delta64| ≤ 51 := by
    have hTri := abs_sub_abs_le_abs_sub (numerical64 delta64)
      (numerical64 (Conversion.widen defaultPlannerStepSize.value) * numerical64 err64)
    linarith [hMul.2]
  have hWB := Conversion.widen_finite b.value b.legal.1
  have hWBN := numerical_widen_exact b.value b.legal.1
  have hAddB : |numerical64 (Conversion.widen b.value) + numerical64 delta64| ≤ 70 := by
    rw [hWBN]; linarith [abs_add_le (numerical32 b.value) (numerical64 delta64)]
  have hAdd := binary64_add_finite_error _ delta64 hWB hMul.1 (by linarith)
  set next64 := (Conversion.widen b.value).add delta64
  have hAddR := binary64_add_roundNearestEven _ delta64 hWB hMul.1 hAdd.1
  have hNextAbs : |numerical64 next64| ≤ 72 := by
    have hTri := abs_sub_abs_le_abs_sub (numerical64 next64)
      (numerical64 (Conversion.widen b.value) + numerical64 delta64)
    linarith [hAdd.2]
  have hNegExact : roundNearestEven Format.binary64 (-numerical32 b.value : ℝ) =
      -numerical32 b.value := by
    have hNeg := roundNearestEven_neg Format.binary64 (numerical32 b.value : ℝ)
    rw [hNeg, ← hWBN, roundNearestEven_exact64 _ hWB, hWBN]
  have hNextSign : 0 ≤ hitSign hit * numerical64 next64 := by
    cases hit
    · simp only [hitSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hBS hTS ⊢
      have hErrLe : numerical64 err64 ≤ -numerical32 b.value := by
        have hLeR : (numerical64 (Conversion.widen target) : ℝ) -
            (numerical64 (Conversion.widen pred) : ℝ) ≤ (-numerical32 b.value : ℝ) := by
          rw [hWTN, hWPN, hPB]
          exact_mod_cast
            (by linarith : numerical32 target - numerical32 b.value ≤ -numerical32 b.value)
        have hMono := roundNearestEven_mono Format.binary64 hLeR
        rw [← hSubR, hNegExact] at hMono
        exact_mod_cast hMono
      have hMulLe : (numerical64 (Conversion.widen defaultPlannerStepSize.value) : ℝ) *
          (numerical64 err64 : ℝ) ≤ (-(1 / 2 : ℚ) * numerical32 b.value : ℝ) := by
        rw [hWSN]
        have h1 : (numerical32 defaultPlannerStepSize.value : ℝ) * (numerical64 err64 : ℝ) ≤
            (numerical32 defaultPlannerStepSize.value : ℝ) * (-numerical32 b.value : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hErrLe) (by exact_mod_cast (le_of_lt hSt.1))
        have hSt2R : (numerical32 defaultPlannerStepSize.value : ℝ) ≤ (1 / 2 : ℝ) := by
          have h := Rat.cast_le (K := ℝ).mpr hSt.2; push_cast at h; exact h
        have h2 : (numerical32 defaultPlannerStepSize.value : ℝ) * (-numerical32 b.value : ℝ) ≤
            (1 / 2 : ℝ) * (-numerical32 b.value : ℝ) :=
          mul_le_mul_of_nonneg_right hSt2R
            (by exact_mod_cast (by linarith : 0 ≤ -numerical32 b.value))
        linarith
      have hDeltaLe : numerical64 delta64 ≤ -numerical32 b.value := by
        have hHalfLe : (-(1 / 2 : ℚ) * numerical32 b.value : ℝ) ≤ (-numerical32 b.value : ℝ) := by
          exact_mod_cast
            (by linarith : -(1 / 2 : ℚ) * numerical32 b.value ≤ -numerical32 b.value)
        have hMono := roundNearestEven_mono Format.binary64 (le_trans hMulLe hHalfLe)
        rw [← hMulR, hNegExact] at hMono
        exact_mod_cast hMono
      have hAddLe : (numerical64 (Conversion.widen b.value) : ℝ) +
          (numerical64 delta64 : ℝ) ≤ 0 := by
        rw [hWBN]; exact_mod_cast (by linarith : numerical32 b.value + numerical64 delta64 ≤ 0)
      have hMono := roundNearestEven_mono Format.binary64 hAddLe
      rw [← hAddR, roundNearestEven_zero] at hMono
      have hQ : numerical64 next64 ≤ 0 := by exact_mod_cast hMono
      linarith
    · simp only [hitSign, ↓reduceIte, one_mul] at hBS hTS ⊢
      have hErrGe : -numerical32 b.value ≤ numerical64 err64 := by
        have hGeR : (-numerical32 b.value : ℝ) ≤ (numerical64 (Conversion.widen target) : ℝ) -
            (numerical64 (Conversion.widen pred) : ℝ) := by
          rw [hWTN, hWPN, hPB]
          exact_mod_cast
            (by linarith : -numerical32 b.value ≤ numerical32 target - numerical32 b.value)
        have hMono := roundNearestEven_mono Format.binary64 hGeR
        rw [← hSubR, hNegExact] at hMono
        exact_mod_cast hMono
      have hMulGe : (-(1 / 2 : ℚ) * numerical32 b.value : ℝ) ≤
          (numerical64 (Conversion.widen defaultPlannerStepSize.value) : ℝ) *
            (numerical64 err64 : ℝ) := by
        rw [hWSN]
        have h1 : (numerical32 defaultPlannerStepSize.value : ℝ) * (-numerical32 b.value : ℝ) ≤
            (numerical32 defaultPlannerStepSize.value : ℝ) * (numerical64 err64 : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hErrGe) (by exact_mod_cast (le_of_lt hSt.1))
        have hSt2R : (-(1 / 2 : ℝ)) ≤ -(numerical32 defaultPlannerStepSize.value : ℝ) := by
          have h := Rat.cast_le (K := ℝ).mpr hSt.2; push_cast at h; linarith
        have h2 : (-(1 / 2 : ℝ)) * (numerical32 b.value : ℝ) ≤
            (-(numerical32 defaultPlannerStepSize.value : ℝ)) * (numerical32 b.value : ℝ) :=
          mul_le_mul_of_nonneg_right hSt2R (by exact_mod_cast hBS)
        linarith
      have hDeltaGe : -numerical32 b.value ≤ numerical64 delta64 := by
        have hHalfGe : (-numerical32 b.value : ℝ) ≤ (-(1 / 2 : ℚ) * numerical32 b.value : ℝ) := by
          exact_mod_cast
            (by linarith : -numerical32 b.value ≤ -(1 / 2 : ℚ) * numerical32 b.value)
        have hMono := roundNearestEven_mono Format.binary64 (le_trans hHalfGe hMulGe)
        rw [← hMulR, hNegExact] at hMono
        exact_mod_cast hMono
      have hAddGe : (0 : ℝ) ≤ (numerical64 (Conversion.widen b.value) : ℝ) +
          (numerical64 delta64 : ℝ) := by
        rw [hWBN]; exact_mod_cast (by linarith : 0 ≤ numerical32 b.value + numerical64 delta64)
      have hMono := roundNearestEven_mono Format.binary64 hAddGe
      rw [← hAddR, roundNearestEven_zero] at hMono
      exact_mod_cast hMono
  have hNar := b64_sign_pres_narrow hit next64 hAdd.1 (by linarith) hNextSign
  rcases weightRange_bounds with ⟨hWL, hWU⟩
  exact project_sign_pres weightRange (by linarith) (by linarith) hit _ hNar.1 hNar.2

theorem weightedScalar_oneHot (opt : Fin probeCfg.optionCount) (z : LatentVec probeCfg.latentDim)
    (read : Fin 2 → Binary32) (hFin : ∀ a : Fin 2, (read a).Finite)
    (hB : ∀ a : Fin 2, |numerical32 (read a)| ≤ 100) :
    let pol : Vector UnitProb 2 := v2OptionPolicy probeCfg opt z
    let pSum := (policySumCosted pol).val
    let ws := (weightedScalarCosted pol pSum read).val
    ws.Finite ∧ numerical64 ws = numerical32 (read ⟨opt.val % 2, Nat.mod_lt _ (by decide)⟩) := by
  intro pol pSum ws
  have hFin2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl
  have hPol0 : pol.get ⟨0, by decide⟩ = if 0 = opt.val % 2 then oneUnit else zeroUnit := by
    change (Vector.ofFn (fun a : Fin 2 =>
      if a.val = opt.val % 2 then oneUnit else zeroUnit))[0] = _
    rw [Vector.getElem_ofFn]
  have hPol1 : pol.get ⟨1, by decide⟩ = if 1 = opt.val % 2 then oneUnit else zeroUnit := by
    change (Vector.ofFn (fun a : Fin 2 =>
      if a.val = opt.val % 2 then oneUnit else zeroUnit))[1] = _
    rw [Vector.getElem_ofFn]
  have hSumEq : pSum = binary64One := by
    dsimp only [pSum]
    unfold policySumCosted
    rw [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.finRange_val, CostedWith.foldl_val,
      hFin2, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    simp only [CostedWith.op_val, hPol0, hPol1]
    have hMod : opt.val % 2 = 0 ∨ opt.val % 2 = 1 := by omega
    rcases hMod with h0 | h1
    · simp only [h0]; decide
    · simp only [h1]; decide
  have hNotLess : binary64One.less pSum = false := by rw [hSumEq]; decide
  have hWsEq : ws = (binary64Zero.add ((Conversion.widen (pol.get ⟨0, by decide⟩).value).mul
        (Conversion.widen (read ⟨0, by decide⟩)))).add
      ((Conversion.widen (pol.get ⟨1, by decide⟩).value).mul
        (Conversion.widen (read ⟨1, by decide⟩))) := by
    dsimp only [ws]
    unfold weightedScalarCosted
    simp only [CostedWith.bind_val, CostedWith.finRange_val, CostedWith.foldl_val,
      CostedWith.op_val, hNotLess, Bool.false_eq_true, ↓reduceIte, hFin2, List.foldl_cons,
      List.foldl_nil]
  rw [hWsEq, hPol0, hPol1]
  have hMod : opt.val % 2 = 0 ∨ opt.val % 2 = 1 := by omega
  rcases hMod with h0 | h1
  · simp only [h0, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
    have hW1 : Conversion.widen oneUnit.value = binary64One := by decide
    have hW0 : Conversion.widen zeroUnit.value = binary64Zero := by decide
    rw [hW1, hW0]
    have hR0F := Conversion.widen_finite _ (hFin ⟨0, by decide⟩)
    have hR0N := numerical_widen_exact _ (hFin ⟨0, by decide⟩)
    have hR1F := Conversion.widen_finite _ (hFin ⟨1, by decide⟩)
    have hM0 := b64_mul_one_l _ hR0F (by rw [hR0N]; linarith [hB ⟨0, by decide⟩])
    have hA0 := b64_add_zero_l binary64Zero _ b64_zero_fin hM0.1 b64_zero_num
      (by rw [hM0.2, hR0N]; linarith [hB ⟨0, by decide⟩])
    have hM1 := b64_mul_zero_l binary64Zero _ b64_zero_fin hR1F b64_zero_num
    have hA1 := b64_add_zero_r _ _ hA0.1 hM1.1 hM1.2
      (by rw [hA0.2, hM0.2, hR0N]; linarith [hB ⟨0, by decide⟩])
    exact ⟨hA1.1, by rw [hA1.2, hA0.2, hM0.2, hR0N]⟩
  · simp only [h1, ↓reduceIte, show (0 : Nat) ≠ 1 by decide]
    have hW1 : Conversion.widen oneUnit.value = binary64One := by decide
    have hW0 : Conversion.widen zeroUnit.value = binary64Zero := by decide
    rw [hW1, hW0]
    have hR0F := Conversion.widen_finite _ (hFin ⟨0, by decide⟩)
    have hR1F := Conversion.widen_finite _ (hFin ⟨1, by decide⟩)
    have hR1N := numerical_widen_exact _ (hFin ⟨1, by decide⟩)
    have hM0 := b64_mul_zero_l binary64Zero _ b64_zero_fin hR0F b64_zero_num
    have hA0 := b64_add_zero_l binary64Zero _ b64_zero_fin hM0.1 b64_zero_num
      (by rw [hM0.2, abs_zero]; norm_num)
    have hM1 := b64_mul_one_l _ hR1F (by rw [hR1N]; linarith [hB ⟨1, by decide⟩])
    have hA1 := b64_add_zero_l _ _ hA0.1 hM1.1 (hA0.2.trans hM0.2)
      (by rw [hM1.2, hR1N]; linarith [hB ⟨1, by decide⟩])
    exact ⟨hA1.1, by rw [hA1.2, hM1.2, hR1N]⟩

def ZeroLatentVec {d : Nat} (z : LatentVec d) : Prop :=
  ∀ i : Fin d, numerical32 (z.get i).value = 0

theorem probeZeroLatent_zero : ZeroLatentVec probeZeroLatent := fun i => by
  change numerical32 ((Vector.replicate probeCfg.latentDim zeroLatent)[i.val]'i.isLt).value = 0
  rw [Vector.getElem_replicate i.isLt]
  exact binary32_zero_numerical

theorem discountedCoordRange_zero_bounds (gt : StrictDiscount) :
    numerical32 (discountedCoordRange gt).lower ≤ 0 ∧
      0 ≤ numerical32 (discountedCoordRange gt).upper := by
  have hGB := strictDiscount_bounds gt
  have hNegF := binary32_negate_finite gt.value gt.legal.1
  have hK : gt.value.negate.key ≤ Binary32.zero.key := by
    rw [binary32_negate_key]
    have h0 := gt.legal.2.1
    change (0 : Int) ≤ gt.value.key at h0
    change -gt.value.key ≤ 0
    omega
  have hOrd := (numerical32_order gt.value.negate .zero hNegF (by decide)).mpr hK
  rw [binary32_zero_numerical] at hOrd
  exact ⟨hOrd, hGB.1⟩

theorem clampExpectedCoord_zero (gt : StrictDiscount)
    (x : Binary64) (hF : x.Finite) (h0 : numerical64 x = 0) :
    numerical32 (clampExpectedCoord gt x).value = 0 := by
  unfold clampExpectedCoord discountedCoordToLatent
  have hNar := narrow_zero_of_num64 x hF h0
  have hB := discountedCoordRange_zero_bounds gt
  exact project_zero_of_num (discountedCoordRange gt) hB.1 hB.2 _ hNar.1 hNar.2

theorem predictOutcomeCoord_zero (gt : StrictDiscount) (diag bias : ModelWeight)
    (zCoord : LatentScalar) (hB0 : numerical32 bias.value = 0)
    (hZ0 : numerical32 zCoord.value = 0) :
    numerical32 (predictOutcomeCoord gt diag bias zCoord).value = 0 := by
  unfold predictOutcomeCoord discountedCoordToLatent
  let pre64 :=
    ((Conversion.widen diag.value).mul (Conversion.widen zCoord.value)).add
      (Conversion.widen bias.value)
  let tanh32 := Portable.tanh (Conversion.narrow pre64)
  let scaled64 := (Conversion.widen gt.value).mul (Conversion.widen tanh32)
  have hWD := Conversion.widen_finite diag.value diag.legal.1
  have hWZ := Conversion.widen_finite zCoord.value zCoord.legal.1
  have hWZ0 : numerical64 (Conversion.widen zCoord.value) = 0 := by
    rw [numerical_widen_exact _ zCoord.legal.1, hZ0]
  have hM := b64_mul_zero_r _ _ hWD hWZ hWZ0
  have hWB := Conversion.widen_finite bias.value bias.legal.1
  have hWB0 : numerical64 (Conversion.widen bias.value) = 0 := by
    rw [numerical_widen_exact _ bias.legal.1, hB0]
  have hA : pre64.Finite ∧ numerical64 pre64 = numerical64 (Conversion.widen bias.value) :=
    b64_add_zero_l _ _ hM.1 hWB hM.2 (by rw [hWB0, abs_zero]; norm_num)
  have hPre := narrow_zero_of_num64 pre64 hA.1 (hA.2.trans hWB0)
  have hTanh : tanh32.Finite ∧ numerical32 tanh32 = 0 :=
    tanh_zero_of_num32 _ hPre.1 hPre.2
  have hWG := Conversion.widen_finite gt.value gt.legal.1
  have hWT := Conversion.widen_finite tanh32 hTanh.1
  have hWT0 : numerical64 (Conversion.widen tanh32) = 0 := by
    rw [numerical_widen_exact tanh32 hTanh.1, hTanh.2]
  have hSc : scaled64.Finite ∧ numerical64 scaled64 = 0 :=
    b64_mul_zero_r _ _ hWG hWT hWT0
  have hN := narrow_zero_of_num64 scaled64 hSc.1 hSc.2
  have hB := discountedCoordRange_zero_bounds gt
  exact project_zero_of_num (discountedCoordRange gt) hB.1 hB.2 _ hN.1 hN.2

theorem smdpOptionSlice_predict_zero {d : Nat} (sl : SmdpOptionSlice d)
    (g : StrictDiscount) (z : LatentVec d) (hz : ZeroLatentVec z)
    (hRB : numerical32 sl.rewardBias.value = 0)
    (hOB : ∀ i : Fin d, numerical32 (sl.outcomeBias.get i).value = 0) :
    let pred := (sl.predictCosted g z).val
    numerical32 pred.reward.value = 0 ∧ ZeroLatentVec pred.discountedLatent := by
  have hAff := affineWide_zeroLatent sl.rewardWeights sl.rewardBias z hz
  have hNar := narrow_zero_of_num64 _ hAff.1 (hAff.2.trans hRB)
  rcases rewardRange_bounds with ⟨hRL, hRU⟩
  refine ⟨?_, ?_⟩
  · simp only [SmdpOptionSlice.predictCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, CostedWith.attach_val]
    exact project_zero_of_num rewardRange (by linarith) (by linarith) _ hNar.1 hNar.2
  · intro i
    simp only [SmdpOptionSlice.predictCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, CostedWith.attach_val, CostedWith.ofFn_val]
    change numerical32 ((Vector.ofFn fun idx : Fin d =>
      predictOutcomeCoord _ (sl.outcomeDiag.get idx) (sl.outcomeBias.get idx)
        (z.get idx))[i.val]'i.isLt).value = 0
    rw [Vector.getElem_ofFn]
    exact predictOutcomeCoord_zero _ _ _ _ (hOB i) (hz i)

theorem smdpOptionSlice_predict_signed {d : Nat} (sl : SmdpOptionSlice d)
    (g : StrictDiscount) (z : LatentVec d) (hz : ZeroLatentVec z) (hit : Bool)
    (hRB : 0 ≤ hitSign hit * numerical32 sl.rewardBias.value)
    (hOB : ∀ i : Fin d, numerical32 (sl.outcomeBias.get i).value = 0) :
    let pred := (sl.predictCosted g z).val
    0 ≤ hitSign hit * numerical32 pred.reward.value ∧ ZeroLatentVec pred.discountedLatent := by
  have hAff := affineWide_zeroLatent sl.rewardWeights sl.rewardBias z hz
  have hB16 := modelWeight_abs_le sl.rewardBias
  have hNar := b64_sign_pres_narrow hit _ hAff.1
    (by rw [hAff.2]; linarith) (by rw [hAff.2]; exact hRB)
  rcases rewardRange_bounds with ⟨hRL, hRU⟩
  refine ⟨?_, ?_⟩
  · simp only [SmdpOptionSlice.predictCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, CostedWith.attach_val]
    exact project_sign_pres rewardRange (by linarith) (by linarith) hit _ hNar.1 hNar.2
  · intro i
    simp only [SmdpOptionSlice.predictCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, CostedWith.attach_val, CostedWith.ofFn_val]
    change numerical32 ((Vector.ofFn fun idx : Fin d =>
      predictOutcomeCoord _ (sl.outcomeDiag.get idx) (sl.outcomeBias.get idx)
        (z.get idx))[i.val]'i.isLt).value = 0
    rw [Vector.getElem_ofFn]
    exact predictOutcomeCoord_zero _ _ _ _ (hOB i) (hz i)

theorem smdpOptionModel_expectedPredict_signed (m : SmdpOptionModel probeCfg.latentDim 2)
    (opt : Fin probeCfg.optionCount) (z : LatentVec probeCfg.latentDim) (hz : ZeroLatentVec z)
    (hit : Bool)
    (hRB : ∀ a : Fin 2, 0 ≤ hitSign hit * numerical32 (m.slices.get a).rewardBias.value)
    (hOB : ∀ (a : Fin 2) (i : Fin probeCfg.latentDim),
      numerical32 ((m.slices.get a).outcomeBias.get i).value = 0) :
    let pred := (m.expectedPredictCosted z (v2OptionPolicy probeCfg opt z)).val
    0 ≤ hitSign hit * numerical32 pred.reward.value ∧ ZeroLatentVec pred.discountedLatent := by
  let preds := (CostedWith.mapVector (fun sl => sl.predictCosted m.gamma z) m.slices).val
  have hPredGet : ∀ a : Fin 2, preds.get a = ((m.slices.get a).predictCosted m.gamma z).val := by
    intro a
    dsimp only [preds]
    rw [CostedWith.mapVector_val, vec_get_map]
  have hSl : ∀ a : Fin 2, 0 ≤ hitSign hit * numerical32 (preds.get a).reward.value ∧
      ZeroLatentVec (preds.get a).discountedLatent := fun a => by
    rw [hPredGet a]
    exact smdpOptionSlice_predict_signed (m.slices.get a) m.gamma z hz hit (hRB a) (hOB a)
  let pol := v2OptionPolicy probeCfg opt z
  let pSum := (policySumCosted pol).val
  let idx : Fin 2 := ⟨opt.val % 2, Nat.mod_lt _ (by decide)⟩
  have hRewWs := weightedScalar_oneHot opt z (fun a => (preds.get a).reward.value)
    (fun a => (preds.get a).reward.legal.1)
    (fun a => le_trans (valueScalar_abs_le (preds.get a).reward) (by norm_num))
  have hRewNar := b64_sign_pres_narrow hit _ hRewWs.1
    (by rw [hRewWs.2]; linarith [valueScalar_abs_le (preds.get idx).reward])
    (by rw [hRewWs.2]; exact (hSl idx).1)
  rcases rewardRange_bounds with ⟨hRL, hRU⟩
  refine ⟨?_, ?_⟩
  · simp only [SmdpOptionModel.expectedPredictCosted, CostedWith.bind_val, CostedWith.op_val]
    exact project_sign_pres rewardRange (by linarith) (by linarith) hit _ hRewNar.1 hRewNar.2
  · intro i
    simp only [SmdpOptionModel.expectedPredictCosted, expectedOutcomeVecCosted,
      CostedWith.bind_val, CostedWith.op_val, CostedWith.attach_val, CostedWith.ofFn_val]
    rw [vec_get_ofFn]
    have hLatWs := weightedScalar_oneHot opt z
      (fun a => ((preds.get a).discountedLatent.get i).value)
      (fun a => ((preds.get a).discountedLatent.get i).legal.1)
      (fun a => by rw [(hSl a).2 i, abs_zero]; norm_num)
    exact clampExpectedCoord_zero _ _ hLatWs.1 (hLatWs.2.trans ((hSl idx).2 i))

theorem smdpOptionModel_expectedPredict_zero (m : SmdpOptionModel probeCfg.latentDim 2)
    (opt : Fin probeCfg.optionCount) (z : LatentVec probeCfg.latentDim) (hz : ZeroLatentVec z)
    (hRB : ∀ a : Fin 2, numerical32 (m.slices.get a).rewardBias.value = 0)
    (hOB : ∀ (a : Fin 2) (i : Fin probeCfg.latentDim),
      numerical32 ((m.slices.get a).outcomeBias.get i).value = 0) :
    let pred := (m.expectedPredictCosted z (v2OptionPolicy probeCfg opt z)).val
    numerical32 pred.reward.value = 0 ∧ ZeroLatentVec pred.discountedLatent := by
  have hP := smdpOptionModel_expectedPredict_signed m opt z hz true
    (fun a => by rw [hRB a, mul_zero]) hOB
  have hN := smdpOptionModel_expectedPredict_signed m opt z hz false
    (fun a => by rw [hRB a, mul_zero]) hOB
  simp only [hitSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at hP hN
  exact ⟨by linarith [hP.1, hN.1], hP.2⟩

theorem transitionSlice_predict_signed {d : Nat} (sl : TransitionSlice d)
    (z : LatentVec d) (hz : ZeroLatentVec z) (hit : Bool)
    (hB : ∀ i : Fin d, numerical32 (sl.bias.get i).value = 0)
    (hRB : 0 ≤ hitSign hit * numerical32 sl.rewardBias.value) :
    let pred := (sl.predictCosted z).val
    ZeroLatentVec pred.nextLatent ∧ 0 ≤ hitSign hit * numerical32 pred.reward.value := by
  have hP := sl.predictCosted_val_eq z
  dsimp only at hP
  have hC := dotProductWide_zeroLatent sl.rankIn z hz
  have hAff := affineWide_zeroLatent sl.rewardWeights sl.rewardBias z hz
  have hB16 := modelWeight_abs_le sl.rewardBias
  have hRNar := b64_sign_pres_narrow hit _ hAff.1
    (by rw [hAff.2]; linarith) (by rw [hAff.2]; exact hRB)
  rcases rewardRange_bounds with ⟨hRL, hRU⟩
  rcases unitSigned_bounds with ⟨hUL, hUU⟩
  refine ⟨?_, ?_⟩
  · intro i
    rw [hP.1, vec_get_ofFn]
    have hD := b64_mul_zero_r _ _ (Conversion.widen_finite _ (sl.diagWeights.get i).legal.1)
      (Conversion.widen_finite _ (z.get i).legal.1)
      (by rw [numerical_widen_exact _ (z.get i).legal.1, hz i])
    have hR := b64_mul_zero_l _ _ hC.1 (Conversion.widen_finite _ (sl.rankOut.get i).legal.1) hC.2
    have hDR := b64_add_zero_l _ _ hD.1 hR.1 hD.2 (by rw [hR.2, abs_zero]; norm_num)
    have hWB := Conversion.widen_finite _ (sl.bias.get i).legal.1
    have hWB0 : numerical64 (Conversion.widen (sl.bias.get i).value) = 0 := by
      rw [numerical_widen_exact _ (sl.bias.get i).legal.1, hB i]
    have hAll := b64_add_zero_l _ _ hDR.1 hWB (hDR.2.trans hR.2)
      (by rw [hWB0, abs_zero]; norm_num)
    have hNar := narrow_zero_of_num64 _ hAll.1 (hAll.2.trans hWB0)
    have hTanh := tanh_zero_of_num32 _ hNar.1 hNar.2
    exact project_zero_of_num unitSigned (by linarith) (by linarith) _ hTanh.1 hTanh.2
  · rw [hP.2]
    exact project_sign_pres rewardRange (by linarith) (by linarith) hit _ hRNar.1 hRNar.2

theorem transitionSlice_predict_zero {d : Nat} (sl : TransitionSlice d)
    (z : LatentVec d) (hz : ZeroLatentVec z)
    (hB : ∀ i : Fin d, numerical32 (sl.bias.get i).value = 0)
    (hRB : numerical32 sl.rewardBias.value = 0) :
    let pred := (sl.predictCosted z).val
    ZeroLatentVec pred.nextLatent ∧ numerical32 pred.reward.value = 0 := by
  have hP := transitionSlice_predict_signed sl z hz true hB (by rw [hRB, mul_zero])
  have hN := transitionSlice_predict_signed sl z hz false hB (by rw [hRB, mul_zero])
  simp only [hitSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at hP hN
  exact ⟨hP.1, by linarith [hP.2, hN.2]⟩

theorem bellmanTarget_sign_pres (g : StrictDiscount) (r : ModelReward) (v : ValueScalar)
    (hit : Bool) (hR : 0 ≤ hitSign hit * numerical32 r.value)
    (hV : 0 ≤ hitSign hit * numerical32 v.value) :
    0 ≤ hitSign hit * numerical32 (bellmanTarget g r v).value := by
  unfold bellmanTarget
  have hGB := strictDiscount_bounds g
  have hRB := valueScalar_abs_le r
  have hVB := valueScalar_abs_le v
  have hWG := Conversion.widen_finite g.value g.legal.1
  have hWGN := numerical_widen_exact g.value g.legal.1
  have hWV := Conversion.widen_finite v.value v.legal.1
  have hWVN := numerical_widen_exact v.value v.legal.1
  have hWR := Conversion.widen_finite r.value r.legal.1
  have hWRN := numerical_widen_exact r.value r.legal.1
  have hMulB : |numerical64 (Conversion.widen g.value) *
      numerical64 (Conversion.widen v.value)| ≤ 64 := by
    rw [hWGN, hWVN, abs_mul, abs_of_nonneg hGB.1]; nlinarith
  have hMul := b64_mul_nonneg_sign_pres hit _ _ hWG hWV (by rw [hWGN]; exact hGB.1) (by linarith)
    (by rw [hWVN]; exact hV)
  have hMulErr := binary64_mul_finite_error _ _ hWG hWV (by linarith)
  have hMulAbs : |numerical64 ((Conversion.widen g.value).mul
      (Conversion.widen v.value))| ≤ 65 := by
    have hTri := abs_sub_abs_le_abs_sub
      (numerical64 ((Conversion.widen g.value).mul (Conversion.widen v.value)))
      (numerical64 (Conversion.widen g.value) * numerical64 (Conversion.widen v.value))
    linarith [hMulErr.2]
  have hAddB : |numerical64 (Conversion.widen r.value) +
      numerical64 ((Conversion.widen g.value).mul (Conversion.widen v.value))| ≤ 130 := by
    rw [hWRN]; linarith [abs_add_le (numerical32 r.value)
      (numerical64 ((Conversion.widen g.value).mul (Conversion.widen v.value)))]
  have hAdd := b64_add_sign_pres hit _ _ hWR hMul.1 (by linarith) (by rw [hWRN]; exact hR) hMul.2
  have hAddErr := binary64_add_finite_error _ _ hWR hMul.1 (by linarith)
  have hAddAbs : |numerical64 ((Conversion.widen r.value).add
      ((Conversion.widen g.value).mul (Conversion.widen v.value)))| ≤ 132 := by
    have hTri := abs_sub_abs_le_abs_sub
      (numerical64 ((Conversion.widen r.value).add
        ((Conversion.widen g.value).mul (Conversion.widen v.value))))
      (numerical64 (Conversion.widen r.value) +
        numerical64 ((Conversion.widen g.value).mul (Conversion.widen v.value)))
    linarith [hAddErr.2]
  have hNar := b64_sign_pres_narrow hit _ hAdd.1 (by linarith) hAdd.2
  rcases valueRange_bounds with ⟨hVL, hVU⟩
  exact project_sign_pres valueRange (by linarith) (by linarith) hit _ hNar.1 hNar.2

theorem smdpBellmanTarget_sign_pres {d : Nat} {g : StrictDiscount}
    (head : LinearHead d) (pred : SmdpOptionPrediction d g) (hit : Bool)
    (hLat : ZeroLatentVec pred.discountedLatent)
    (hR : 0 ≤ hitSign hit * numerical32 pred.reward.value)
    (hB : 0 ≤ hitSign hit * numerical32 head.bias.value) :
    0 ≤ hitSign hit * numerical32 (smdpBellmanTargetCosted head pred).val.value := by
  simp only [smdpBellmanTargetCosted, CostedWith.bind_val,
    CostedWith.mapSite_val, CostedWith.op_val]
  have hDot := dotProductWide_zeroLatent head.weights pred.discountedLatent hLat
  have hWR := Conversion.widen_finite pred.reward.value pred.reward.legal.1
  have hWRN := numerical_widen_exact pred.reward.value pred.reward.legal.1
  have hRB := valueScalar_abs_le pred.reward
  have hRD := b64_add_zero_r _ _ hWR hDot.1 hDot.2 (by rw [hWRN]; linarith)
  have hGt : 0 ≤ numerical32 pred.gammaTau.value ∧ numerical32 pred.gammaTau.value ≤ 1 :=
    strictDiscount_bounds (OptionDiscount.toStrictDiscount pred.gammaTau)
  have hWGt := Conversion.widen_finite pred.gammaTau.value pred.gammaTau.legal.1
  have hWGtN := numerical_widen_exact pred.gammaTau.value pred.gammaTau.legal.1
  have hWB := Conversion.widen_finite head.bias.value head.bias.legal.1
  have hWBN := numerical_widen_exact head.bias.value head.bias.legal.1
  have hB16 := modelWeight_abs_le head.bias
  have hBTB : |numerical64 (Conversion.widen head.bias.value) *
      numerical64 (Conversion.widen pred.gammaTau.value)| ≤ 16 := by
    rw [hWBN, hWGtN, abs_mul, abs_of_nonneg hGt.1]; nlinarith
  have hBTF := (binary64_mul_finite_error _ _ hWB hWGt (by linarith)).1
  have hBTR := binary64_mul_roundNearestEven _ _ hWB hWGt hBTF
  have hBTSign : 0 ≤ hitSign hit *
      numerical64 ((Conversion.widen head.bias.value).mul
        (Conversion.widen pred.gammaTau.value)) := by
    cases hit
    · simp only [hitSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hB ⊢
      have hProd : numerical64 (Conversion.widen head.bias.value) *
          numerical64 (Conversion.widen pred.gammaTau.value) ≤ 0 := by
        rw [hWBN, hWGtN]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hGt.1
      have hMono := roundNearestEven_mono Format.binary64
        (show (numerical64 (Conversion.widen head.bias.value) : ℝ) *
          (numerical64 (Conversion.widen pred.gammaTau.value) : ℝ) ≤ 0 by exact_mod_cast hProd)
      rw [← hBTR, roundNearestEven_zero] at hMono
      have hQ : numerical64 ((Conversion.widen head.bias.value).mul
          (Conversion.widen pred.gammaTau.value)) ≤ 0 := by exact_mod_cast hMono
      linarith
    · simp only [hitSign, ↓reduceIte, one_mul] at hB ⊢
      have hProd : 0 ≤ numerical64 (Conversion.widen head.bias.value) *
          numerical64 (Conversion.widen pred.gammaTau.value) := by
        rw [hWBN, hWGtN]; exact mul_nonneg hB hGt.1
      have hMono := roundNearestEven_mono Format.binary64
        (show (0 : ℝ) ≤ (numerical64 (Conversion.widen head.bias.value) : ℝ) *
          (numerical64 (Conversion.widen pred.gammaTau.value) : ℝ) by exact_mod_cast hProd)
      rw [← hBTR, roundNearestEven_zero] at hMono
      exact_mod_cast hMono
  have hBTErr := binary64_mul_finite_error _ _ hWB hWGt (by linarith)
  have hBTAbs : |numerical64 ((Conversion.widen head.bias.value).mul
      (Conversion.widen pred.gammaTau.value))| ≤ 17 := by
    have hTri := abs_sub_abs_le_abs_sub
      (numerical64 ((Conversion.widen head.bias.value).mul (Conversion.widen pred.gammaTau.value)))
      (numerical64 (Conversion.widen head.bias.value) *
        numerical64 (Conversion.widen pred.gammaTau.value))
    linarith [hBTErr.2]
  have hTotB : |numerical64 ((Conversion.widen pred.reward.value).add
      (dotProductWideCosted head.weights pred.discountedLatent).val) +
      numerical64 ((Conversion.widen head.bias.value).mul
        (Conversion.widen pred.gammaTau.value))| ≤ 85 := by
    rw [hRD.2, hWRN]; linarith [abs_add_le (numerical32 pred.reward.value)
      (numerical64 ((Conversion.widen head.bias.value).mul
        (Conversion.widen pred.gammaTau.value)))]
  have hTot := b64_add_sign_pres hit _ _ hRD.1 hBTF (by linarith)
    (by rw [hRD.2, hWRN]; exact hR) hBTSign
  have hTotErr := binary64_add_finite_error _ _ hRD.1 hBTF (by linarith)
  have hTotAbs : |numerical64 (((Conversion.widen pred.reward.value).add
      (dotProductWideCosted head.weights pred.discountedLatent).val).add
      ((Conversion.widen head.bias.value).mul (Conversion.widen pred.gammaTau.value)))| ≤ 87 := by
    have hTri := abs_sub_abs_le_abs_sub
      (numerical64 (((Conversion.widen pred.reward.value).add
        (dotProductWideCosted head.weights pred.discountedLatent).val).add
        ((Conversion.widen head.bias.value).mul (Conversion.widen pred.gammaTau.value))))
      (numerical64 ((Conversion.widen pred.reward.value).add
        (dotProductWideCosted head.weights pred.discountedLatent).val) +
        numerical64 ((Conversion.widen head.bias.value).mul
          (Conversion.widen pred.gammaTau.value)))
    linarith [hTotErr.2]
  have hNar := b64_sign_pres_narrow hit _ hTot.1 (by linarith) hTot.2
  rcases valueRange_bounds with ⟨hVL, hVU⟩
  exact project_sign_pres valueRange (by linarith) (by linarith) hit _ hNar.1 hNar.2

theorem maxValueScalar_sign_pres (a b : ValueScalar) (hit : Bool)
    (ha : 0 ≤ hitSign hit * numerical32 a.value) (hb : 0 ≤ hitSign hit * numerical32 b.value) :
    0 ≤ hitSign hit * numerical32 (maxValueScalar a b).value := by
  unfold maxValueScalar
  split
  · exact hb
  · exact ha

end AcornVerif.V2.AgentV2Frame2Float
