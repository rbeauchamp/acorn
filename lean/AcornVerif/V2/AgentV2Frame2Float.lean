module

public import AcornAgentV2.Step
public import AcornVerif.PortableErrorBase
public import AcornVerif.V2.RealSwiftTd
public import AcornVerif.V2.AgentV2Frame2

@[expose] public section

namespace AcornVerif.V2.AgentV2Frame2Float

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire
open Acorn.RealSwiftTd Acorn.CompactTrunk
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2Frame2
open Float.Model (Format)

abbrev probeCfg : AgentConfig := AgentConfig.forWire binaryProbeWireInterface

abbrev probeZeroLatent : LatentVec probeCfg.latentDim :=
  Vector.replicate probeCfg.latentDim zeroLatent

def hitSign (hit : Bool) : ℚ := if hit then 1 else -1

theorem vec_get_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

theorem vec_get_map {α β : Type} {n : Nat} (f : α → β) (v : Vector α n) (i : Fin n) :
    (v.map f).get i = f (v.get i) := Vector.getElem_map f i.isLt

private theorem narrow_lim_1000 :
    (1000 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Nat) := by
  have h1 : (1000 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (10 : Nat) := by
    have hq := Rat.cast_lt (K := ℝ).mpr
      (by decide +kernel : (1000 : ℚ) < (2 - (2 : ℚ) ^ (-24 : Int)) * (2 : ℚ) ^ (10 : Nat))
    rwa [Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_zpow, Rat.cast_ofNat,
      Rat.cast_ofNat] at hq
  have hPos : (0 : ℝ) ≤ 2 - (2 : ℝ) ^ (-24 : Int) := by
    have hq := Rat.cast_le (K := ℝ).mpr
      (by decide +kernel : (0 : ℚ) ≤ 2 - (2 : ℚ) ^ (-24 : Int))
    rwa [Rat.cast_zero, Rat.cast_sub, Rat.cast_zpow, Rat.cast_ofNat] at hq
  have hPow : (2 : ℝ) ^ (10 : Nat) ≤ (2 : ℝ) ^ (127 : Nat) :=
    pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (by decide)
  exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hPow hPos)

private theorem ulp_bin32_pow4_le :
    ulp Format.binary32 ((2 : ℝ) ^ (4 : Int)) ≤ (2 : ℝ) ^ (-19 : Int) := by
  rw [ulp_zpow]
  have hExp : Format.binary32.targetExponent (4 + 1) = -19 := by decide
  rw [hExp]

private theorem q_abs_le_of_sub {x y c e : ℚ} (h : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e := by
  have ht := abs_add_le (x - y) y
  rw [sub_add_cancel] at ht
  exact ht.trans ((add_le_add h hy).trans (add_comm e c).le)

private theorem r_abs_le_of_q {q c : ℚ} (h : |q| ≤ c) : |(q : ℝ)| ≤ (c : ℝ) := by
  rw [← Rat.cast_abs]; exact (Rat.cast_le (K := ℝ)).mpr h

private theorem f2f_consts :
    Conversion.widen oneUnit.value = binary64One ∧
    Conversion.widen zeroUnit.value = binary64Zero ∧
    Portable.tanh Binary32.zero.negate = Binary32.zero ∧
    Binary32.zero.Finite ∧
    (1000 : ℚ) ≤ 65536 ∧
    (0 : ℚ) ≤ 1 / 2 ∧
    (binary64Zero.add (Conversion.widen oneUnit.value)).add
      (Conversion.widen zeroUnit.value) = binary64One ∧
    (binary64Zero.add (Conversion.widen zeroUnit.value)).add
      (Conversion.widen oneUnit.value) = binary64One ∧
    binary64One.less binary64One = false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem narrow_finite_of_abs_le (y : Binary64) (hy : y.Finite) (hB : |numerical64 y| ≤ 1000) :
    (Conversion.narrow y).Finite := by
  have hBR : |(numerical64 y : ℝ)| ≤ (1000 : ℝ) := by
    have h := r_abs_le_of_q hB
    rwa [Rat.cast_ofNat] at h
  exact narrow_finite_of_abs_lt y hy (lt_of_le_of_lt hBR narrow_lim_1000)

theorem b32_eq_zero_or_negZero (x : Binary32) (hF : x.Finite) (h0 : numerical32 x = 0) :
    x = Binary32.zero ∨ x = Binary32.zero.negate := by
  have hZ0 : numerical32 Binary32.zero = 0 := binary32_zero_numerical
  have hLe : x.key ≤ Binary32.zero.key :=
    (numerical32_order x .zero hF f2f_consts.2.2.2.1).mp (by rw [h0, hZ0])
  have hGe : Binary32.zero.key ≤ x.key :=
    (numerical32_order .zero x f2f_consts.2.2.2.1 hF).mp (by rw [h0, hZ0])
  have hK : x.key = 0 :=
    (Int.le_antisymm hLe hGe).trans (show Binary32.zero.key = 0 from rfl)
  rw [Binary32.key_eq_negative] at hK
  have hMag : x.magnitude = 0 := by
    cases hNeg : x.negative
    · rw [hNeg, ite_eq_right Bool.false_ne_true] at hK; exact Int.ofNat.inj hK
    · rw [hNeg, ite_eq_left rfl] at hK; exact Int.ofNat.inj (Int.neg_eq_zero.mp hK)
  unfold Binary32.magnitude at hMag
  have hAnd : x.bits.toNat &&& (0x7fffffff : UInt32).toNat = 0 := by
    rw [← UInt32.toNat_and]; exact hMag
  have hMod : x.bits.toNat % 2 ^ 31 = 0 := by
    have hMask : (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 := rfl
    rw [hMask, Nat.and_two_pow_sub_one_eq_mod] at hAnd
    exact hAnd
  have hDivLt : x.bits.toNat / 2 ^ 31 < 2 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 31)).mpr
    exact x.bits.toNat_lt
  have hEq := (Nat.div_add_mod x.bits.toNat (2 ^ 31)).symm
  rw [hMod, Nat.add_zero] at hEq
  cases hq : x.bits.toNat / 2 ^ 31 with
  | zero =>
    left; cases x; congr; apply UInt32.toNat_inj.mp; rw [hEq, hq, Nat.mul_zero]; rfl
  | succ q =>
    cases q with
    | zero =>
      right; cases x; congr; apply UInt32.toNat_inj.mp
      rw [hEq, hq, Nat.mul_one]; rfl
    | succ q' =>
      exact absurd (hq ▸ hDivLt) (Nat.not_lt.mpr (Nat.le_add_left 2 q'))

theorem b64_eq_zero_or_negZero (x : Binary64) (hF : x.Finite) (h0 : numerical64 x = 0) :
    x = binary64Zero ∨ x = binary64Zero.negate := by
  have hU : (Conversion.magnitudeUnits64 x : ℚ) * (2 : ℚ) ^ (-1074 : Int) = 0 := by
    have hNum := numerical64_units x hF
    rw [h0] at hNum
    cases hSg : Float.Model.UnpackedFloat.Sign.ofBitVec
        (Float.Model.UnpackedFloat.unpackSign (spec := Format.binary64) x.bits.toBitVec) <;>
      simp only [hSg, signCoefficient, one_mul, neg_one_mul] at hNum
    · rw [neg_mul] at hNum; exact neg_eq_zero.mp hNum.symm
    · exact hNum.symm
  have hPow : (0 : ℚ) < (2 : ℚ) ^ (-1074 : Int) := zpow_pos zero_lt_two _
  have hMag0 : Conversion.magnitudeUnits64 x = 0 :=
    Nat.cast_eq_zero.mp ((mul_eq_zero.mp hU).resolve_right (ne_of_gt hPow))
  rw [Conversion.fields64_units] at hMag0
  dsimp only at hMag0
  have hExp0 : ((x.bits >>> 52) &&& 0x7ff).toNat = 0 := by
    by_contra hNe
    rw [ite_eq_right hNe] at hMag0
    have hPos : 0 < (2 ^ 52 + (x.bits &&& 0xfffffffffffff).toNat) *
        2 ^ (((x.bits >>> 52) &&& 0x7ff).toNat - 1) :=
      Nat.mul_pos (Nat.add_pos_left (Nat.two_pow_pos 52) _) (Nat.two_pow_pos _)
    exact Nat.ne_of_gt hPos hMag0
  rw [ite_eq_left hExp0] at hMag0
  have hFrac0 : (x.bits &&& 0xfffffffffffff).toNat = 0 := hMag0
  have hFracMod : x.bits.toNat % 2 ^ 52 = 0 := by
    have hM : (0xfffffffffffff : UInt64).toNat = 2 ^ 52 - 1 := rfl
    rw [UInt64.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod] at hFrac0
    exact hFrac0
  have hExpMod : (x.bits.toNat / 2 ^ 52) % 2 ^ 11 = 0 := by
    have hM : (0x7ff : UInt64).toNat = 2 ^ 11 - 1 := rfl
    have hS : (52 : UInt64).toNat % 64 = 52 := rfl
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hS, Nat.shiftRight_eq_div_pow, hM,
      Nat.and_two_pow_sub_one_eq_mod] at hExp0
    exact hExp0
  have hMod63 : x.bits.toNat % 2 ^ 63 = 0 := by
    rw [show (2 : Nat) ^ 63 = 2 ^ 52 * 2 ^ 11 from rfl, Nat.mod_mul, hFracMod, hExpMod,
      Nat.mul_zero]
  have hDivLt : x.bits.toNat / 2 ^ 63 < 2 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 63)).mpr x.bits.toNat_lt
  have hEq := (Nat.div_add_mod x.bits.toNat (2 ^ 63)).symm
  rw [hMod63, Nat.add_zero] at hEq
  cases hq : x.bits.toNat / 2 ^ 63 with
  | zero =>
    left; cases x; congr; apply UInt64.toNat_inj.mp; rw [hEq, hq, Nat.mul_zero]; rfl
  | succ q =>
    cases q with
    | zero =>
      right; cases x; congr; apply UInt64.toNat_inj.mp
      rw [hEq, hq, Nat.mul_one]; rfl
    | succ q' =>
      exact absurd (hq ▸ hDivLt) (Nat.not_lt.mpr (Nat.le_add_left 2 q'))

theorem b64_zero_fin : binary64Zero.Finite := by decide +kernel
theorem b64_zero_num : numerical64 binary64Zero = 0 := by decide +kernel
theorem b64_one_fin : binary64One.Finite := by decide +kernel
theorem b64_one_num : numerical64 binary64One = 1 := by
  change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1; decide +kernel
theorem b64_half_fin : half64.Finite := by decide +kernel
theorem b64_half_num : numerical64 half64 = 1 / 2 := by
  change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-53 : Int) = 1 / 2; decide +kernel
theorem weightRange_bounds :
    numerical32 weightRange.lower = -16 ∧ numerical32 weightRange.upper = 16 := by
  constructor
  · change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = -16; decide +kernel
  · change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = 16; decide +kernel
theorem rewardRange_bounds :
    numerical32 rewardRange.lower = -64 ∧ numerical32 rewardRange.upper = 64 := by
  constructor
  · change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = -64; decide +kernel
  · change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = 64; decide +kernel
theorem valueRange_bounds :
    numerical32 valueRange.lower = -64 ∧ numerical32 valueRange.upper = 64 :=
  rewardRange_bounds
theorem unitSigned_bounds :
    numerical32 unitSigned.lower = -1 ∧ numerical32 unitSigned.upper = 1 := by
  constructor
  · change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; decide +kernel
  · exact binary32_one_numerical

private theorem f2f_range_bounds :
    numerical32 weightRange.lower ≤ 0 ∧
    0 ≤ numerical32 weightRange.upper ∧
    numerical32 rewardRange.lower ≤ 0 ∧
    0 ≤ numerical32 rewardRange.upper ∧
    numerical32 unitSigned.lower ≤ 0 ∧
    0 ≤ numerical32 unitSigned.upper := by
  rw [weightRange_bounds.1, weightRange_bounds.2, rewardRange_bounds.1, rewardRange_bounds.2,
    unitSigned_bounds.1, unitSigned_bounds.2]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, zero_le_one⟩

theorem modelWeight_abs_le (w : ModelWeight) : |numerical32 w.value| ≤ 16 := by
  rcases weightRange_bounds with ⟨hBL, hBU⟩
  have hLo := (numerical32_order _ _ weightRange.lowerFinite w.legal.1).mpr w.legal.2.1
  have hHi := (numerical32_order _ _ w.legal.1 weightRange.upperFinite).mpr w.legal.2.2
  rw [hBL] at hLo; rw [hBU] at hHi
  exact abs_le.mpr ⟨hLo, hHi⟩

theorem valueScalar_abs_le (v : ValueScalar) : |numerical32 v.value| ≤ 64 := by
  rcases rewardRange_bounds with ⟨hBL, hBU⟩
  have hLo := (numerical32_order _ _ rewardRange.lowerFinite v.legal.1).mpr v.legal.2.1
  have hHi := (numerical32_order _ _ v.legal.1 rewardRange.upperFinite).mpr v.legal.2.2
  rw [hBL] at hLo; rw [hBU] at hHi
  exact abs_le.mpr ⟨hLo, hHi⟩

theorem strictDiscount_bounds (g : StrictDiscount) :
    0 ≤ numerical32 g.value ∧ numerical32 g.value ≤ 1 := by
  have hLo := (numerical32_order _ _ strictDiscountRange.lowerFinite g.legal.1).mpr g.legal.2.1
  have hHi := (numerical32_order _ _ g.legal.1 strictDiscountRange.upperFinite).mpr g.legal.2.2
  have hZ : numerical32 strictDiscountRange.lower = 0 := binary32_zero_numerical
  have hU : numerical32 strictDiscountRange.upper = 1023 / 1024 := by
    change (1 : ℚ) * 16760832 * (2 : ℚ) ^ (-24 : Int) = 1023 / 1024; decide +kernel
  rw [hZ] at hLo; rw [hU] at hHi
  exact ⟨hLo, hHi.trans (by decide +kernel)⟩

theorem unitProb_bounds (p : UnitProb) :
    0 ≤ numerical32 p.value ∧ numerical32 p.value ≤ 1 := by
  have hLo := (numerical32_order _ _ unitInterval.lowerFinite p.legal.1).mpr p.legal.2.1
  have hHi := (numerical32_order _ _ p.legal.1 unitInterval.upperFinite).mpr p.legal.2.2
  rw [show numerical32 unitInterval.lower = 0 from binary32_zero_numerical] at hLo
  rw [show numerical32 unitInterval.upper = 1 from binary32_one_numerical] at hHi
  exact ⟨hLo, hHi⟩

theorem b64_mul_zero_r (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical64 y = 0) : (x.mul y).Finite ∧ numerical64 (x.mul y) = 0 := by
  have hF :=
    (binary64_mul_finite_error x y hx hy (by rw [hy0, mul_zero, abs_zero]; decide +kernel)).1
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩

theorem b64_mul_zero_l (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) : (x.mul y).Finite ∧ numerical64 (x.mul y) = 0 := by
  have hF :=
    (binary64_mul_finite_error x y hx hy (by rw [hx0, zero_mul, abs_zero]; decide +kernel)).1
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩

theorem b64_add_zero_l (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) (hyB : |numerical64 y| ≤ 1000) :
    (x.add y).Finite ∧ numerical64 (x.add y) = numerical64 y := by
  have hF := (binary64_add_finite_error x y hx hy
    (by rw [hx0, zero_add]; exact hyB.trans f2f_consts.2.2.2.2.1)).1
  have hR := binary64_add_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_add, roundNearestEven_exact64 y hy] at hR
  exact ⟨hF, Rat.cast_inj.mp hR⟩

theorem b64_add_zero_r (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical64 y = 0) (hxB : |numerical64 x| ≤ 1000) :
    (x.add y).Finite ∧ numerical64 (x.add y) = numerical64 x := by
  have hF := (binary64_add_finite_error x y hx hy
    (by rw [hy0, add_zero]; exact hxB.trans f2f_consts.2.2.2.2.1)).1
  have hR := binary64_add_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, add_zero, roundNearestEven_exact64 x hx] at hR
  exact ⟨hF, Rat.cast_inj.mp hR⟩

theorem b64_mul_one_l (y : Binary64) (hy : y.Finite) (hyB : |numerical64 y| ≤ 1000) :
    (binary64One.mul y).Finite ∧ numerical64 (binary64One.mul y) = numerical64 y := by
  have hF := (binary64_mul_finite_error binary64One y b64_one_fin hy
    (by rw [b64_one_num, one_mul]; exact hyB.trans f2f_consts.2.2.2.2.1)).1
  have hR := binary64_mul_roundNearestEven binary64One y b64_one_fin hy hF
  rw [b64_one_num, Rat.cast_one, one_mul, roundNearestEven_exact64 y hy] at hR
  exact ⟨hF, Rat.cast_inj.mp hR⟩

theorem narrow_zero_of_num64 (y : Binary64) (hy : y.Finite) (hy0 : numerical64 y = 0) :
    (Conversion.narrow y).Finite ∧ numerical32 (Conversion.narrow y) = 0 := by
  have hF := narrow_finite_of_abs_le y hy (by rw [hy0, abs_zero]; decide +kernel)
  have hR := narrow_roundNearestEven y hy hF
  rw [hy0, Rat.cast_zero, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩

theorem narrow_widen_num32 (x : Binary32) (hx : x.Finite) (hB : |numerical32 x| ≤ 1000) :
    (Conversion.narrow (Conversion.widen x)).Finite ∧
      numerical32 (Conversion.narrow (Conversion.widen x)) = numerical32 x := by
  have hwF := Conversion.widen_finite x hx
  have hwN := numerical_widen_exact x hx
  have hF := narrow_finite_of_abs_le _ hwF (by rw [hwN]; exact hB)
  have hR := narrow_roundNearestEven _ hwF hF
  rw [hwN, roundNearestEven_exact32 x hx] at hR
  exact ⟨hF, Rat.cast_inj.mp hR⟩

theorem tanh_zero_of_num32 (x : Binary32) (hx : x.Finite) (h0 : numerical32 x = 0) :
    (Portable.tanh x).Finite ∧ numerical32 (Portable.tanh x) = 0 := by
  rcases b32_eq_zero_or_negZero x hx h0 with rfl | rfl
  · exact ⟨f2f_consts.2.2.2.1,
      by change numerical32 Binary32.zero = 0; exact binary32_zero_numerical⟩
  · rw [f2f_consts.2.2.1]; exact ⟨f2f_consts.2.2.2.1, binary32_zero_numerical⟩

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
    cases hit
    · simp only [hitSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
      exact neg_nonneg.mpr hLo
    · simp only [hitSign, ↓reduceIte, one_mul] at hS ⊢
      exact absurd (lt_of_le_of_lt hS (lt_of_lt_of_le hLt hLo)) (lt_irrefl 0)
  · rw [Bool.eq_false_iff.mpr hL]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hU : range.upper.less x = true
    · simp only [hU, ↓reduceIte]
      have hGt : numerical32 range.upper < numerical32 x :=
        of_decide_eq_true ((numerical32_less range.upper x range.upperFinite hx).symm.trans hU)
      cases hit
      · simp only [hitSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hS ⊢
        exact absurd (lt_of_le_of_lt hHi (lt_of_lt_of_le hGt (neg_nonneg.mp hS))) (lt_irrefl 0)
      · simp only [hitSign, ↓reduceIte, one_mul]
        exact hHi
    · rw [Bool.eq_false_iff.mpr hU]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hS

private theorem round_nonpos_of_q {spec : Format} {q res : ℚ}
    (hR : (res : ℝ) = roundNearestEven spec (q : ℝ)) (hq : q ≤ 0) : res ≤ 0 := by
  have hMono := roundNearestEven_mono spec ((Rat.cast_nonpos (K := ℝ)).mpr hq)
  rw [← hR, roundNearestEven_zero] at hMono
  exact (Rat.cast_nonpos (K := ℝ)).mp hMono

private theorem round_nonneg_of_q {spec : Format} {q res : ℚ}
    (hR : (res : ℝ) = roundNearestEven spec (q : ℝ)) (hq : 0 ≤ q) : 0 ≤ res := by
  have hMono := roundNearestEven_mono spec ((Rat.cast_nonneg (K := ℝ)).mpr hq)
  rw [← hR, roundNearestEven_zero] at hMono
  exact (Rat.cast_nonneg (K := ℝ)).mp hMono

theorem b64_sign_pres_narrow (hit : Bool) (y : Binary64) (hy : y.Finite)
    (hB : |numerical64 y| ≤ 1000) (hS : 0 ≤ hitSign hit * numerical64 y) :
    (Conversion.narrow y).Finite ∧ 0 ≤ hitSign hit * numerical32 (Conversion.narrow y) := by
  have hF := narrow_finite_of_abs_le y hy hB
  have hR := narrow_roundNearestEven y hy hF
  refine ⟨hF, ?_⟩
  cases hit
  · simp only [hitSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hS ⊢
    exact neg_nonneg.mpr (round_nonpos_of_q hR (neg_nonneg.mp hS))
  · simp only [hitSign, ↓reduceIte, one_mul] at hS ⊢
    exact round_nonneg_of_q hR hS

theorem b64_add_sign_pres (hit : Bool) (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical64 x + numerical64 y| ≤ 1000)
    (hSx : 0 ≤ hitSign hit * numerical64 x) (hSy : 0 ≤ hitSign hit * numerical64 y) :
    (x.add y).Finite ∧ 0 ≤ hitSign hit * numerical64 (x.add y) := by
  have hF := (binary64_add_finite_error x y hx hy (hB.trans f2f_consts.2.2.2.2.1)).1
  have hR := binary64_add_roundNearestEven x y hx hy hF
  rw [← Rat.cast_add] at hR
  refine ⟨hF, ?_⟩
  cases hit
  · simp only [hitSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hSx hSy ⊢
    exact neg_nonneg.mpr
      (round_nonpos_of_q hR (add_nonpos (neg_nonneg.mp hSx) (neg_nonneg.mp hSy)))
  · simp only [hitSign, ↓reduceIte, one_mul] at hSx hSy ⊢
    exact round_nonneg_of_q hR (add_nonneg hSx hSy)

theorem b64_mul_nonneg_sign_pres (hit : Bool) (c x : Binary64) (hc : c.Finite) (hx : x.Finite)
    (hc0 : 0 ≤ numerical64 c) (hB : |numerical64 c * numerical64 x| ≤ 1000)
    (hSx : 0 ≤ hitSign hit * numerical64 x) :
    (c.mul x).Finite ∧ 0 ≤ hitSign hit * numerical64 (c.mul x) := by
  have hF := (binary64_mul_finite_error c x hc hx (hB.trans f2f_consts.2.2.2.2.1)).1
  have hR := binary64_mul_roundNearestEven c x hc hx hF
  rw [← Rat.cast_mul] at hR
  refine ⟨hF, ?_⟩
  cases hit
  · simp only [hitSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hSx ⊢
    exact neg_nonneg.mpr
      (round_nonpos_of_q hR (mul_nonpos_of_nonneg_of_nonpos hc0 (neg_nonneg.mp hSx)))
  · simp only [hitSign, ↓reduceIte, one_mul] at hSx ⊢
    exact round_nonneg_of_q hR (mul_nonneg hc0 hSx)

theorem blended64_halfSum_zero (qSarsa qPlan : Binary32) (hSF : qSarsa.Finite) (hPF : qPlan.Finite)
    (hS0 : numerical32 qSarsa = 0) (hP0 : numerical32 qPlan = 0) :
    let res := Conversion.narrow
      (half64.mul ((Conversion.widen qSarsa).add (Conversion.widen qPlan)))
    res.Finite ∧ numerical32 res = 0 := by
  have hWS := Conversion.widen_finite qSarsa hSF
  have hWP := Conversion.widen_finite qPlan hPF
  have hWS0 : numerical64 (Conversion.widen qSarsa) = 0 := by rw [numerical_widen_exact _ hSF, hS0]
  have hWP0 : numerical64 (Conversion.widen qPlan) = 0 := by rw [numerical_widen_exact _ hPF, hP0]
  have hAdd := b64_add_zero_l _ _ hWS hWP hWS0 (by rw [hWP0, abs_zero]; decide +kernel)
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
  let sum64 := (Conversion.widen qSarsa).add (Conversion.widen qPlan)
  have hExactSumAbs : |numerical32 qSarsa + numerical32 qPlan| ≤ 17 :=
    (abs_add_le (numerical32 qSarsa) (numerical32 qPlan)).trans
      ((add_le_add hSAbs hPAbs).trans (by decide +kernel))
  have hSumAbs : |numerical64 (Conversion.widen qSarsa) +
      numerical64 (Conversion.widen qPlan)| ≤ 17 := by
    rw [hWSN, hWPN]; exact hExactSumAbs
  have hAdd := binary64_add_finite_error _ _ hWSF hWPF (hSumAbs.trans (by decide +kernel))
  have hAddErr : |numerical64 sum64 - (numerical32 qSarsa + numerical32 qPlan)| ≤
      1 / 10000000 := by
    have hE := hAdd.2; rw [hWSN, hWPN] at hE; exact hE.trans (by decide +kernel)
  have hSumB : |numerical64 sum64| ≤ 18 :=
    (q_abs_le_of_sub hAddErr hExactSumAbs).trans (by decide +kernel)
  have hMul := binary64_mul_finite_error half64 sum64 b64_half_fin hAdd.1 (by
    rw [b64_half_num, abs_mul, abs_of_nonneg f2f_consts.2.2.2.2.2.1]
    exact (mul_le_mul_of_nonneg_left hSumB f2f_consts.2.2.2.2.2.1).trans (by decide +kernel))
  let prod := half64.mul sum64
  have hProdErr : |numerical64 prod - (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan)| ≤
      1 / 1000000 := by
    have hE := hMul.2; rw [b64_half_num] at hE
    have hTri := abs_add_le
      (numerical64 prod - (1 / 2 : ℚ) * numerical64 sum64)
      ((1 / 2 : ℚ) * (numerical64 sum64 - (numerical32 qSarsa + numerical32 qPlan)))
    rw [abs_mul, abs_of_nonneg f2f_consts.2.2.2.2.2.1] at hTri
    have hId : numerical64 prod - (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan) =
        (numerical64 prod - (1 / 2 : ℚ) * numerical64 sum64) +
        (1 / 2 : ℚ) * (numerical64 sum64 - (numerical32 qSarsa + numerical32 qPlan)) := by
      rw [mul_sub, sub_add_sub_cancel]
    rw [hId]
    exact hTri.trans
      ((add_le_add hE (mul_le_mul_of_nonneg_left hAddErr f2f_consts.2.2.2.2.2.1)).trans
        (by decide +kernel))
  have hHalfExact : |(1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan)| ≤ 9 := by
    rw [abs_mul, abs_of_nonneg f2f_consts.2.2.2.2.2.1]
    exact (mul_le_mul_of_nonneg_left hExactSumAbs f2f_consts.2.2.2.2.2.1).trans (by decide +kernel)
  have hProdAbs : |numerical64 prod| ≤ 10 :=
    (q_abs_le_of_sub hProdErr hHalfExact).trans (by decide +kernel)
  have hNarF : (Conversion.narrow prod).Finite :=
    narrow_finite_of_abs_le prod hMul.1 (hProdAbs.trans (by decide +kernel))
  have hNarR := narrow_roundNearestEven prod hMul.1 hNarF
  have hUlp : ulp Format.binary32 (numerical64 prod : ℝ) ≤ (2 : ℝ) ^ (-19 : Int) := by
    rw [← ulp_abs]
    have h16 : |(numerical64 prod : ℝ)| ≤ (2 : ℝ) ^ (4 : Int) := by
      have hP16 : |numerical64 prod| ≤ (2 : ℚ) ^ (4 : Int) := hProdAbs.trans (by decide +kernel)
      have hR := r_abs_le_of_q hP16
      rwa [Rat.cast_zpow, Rat.cast_ofNat] at hR
    exact (ulp_mono Format.binary32 (abs_nonneg _) h16).trans ulp_bin32_pow4_le
  have hNarErrR : |(numerical32 (Conversion.narrow prod) : ℝ) - (numerical64 prod : ℝ)| ≤
      ((1 / 1000000 : ℚ) : ℝ) := by
    rw [hNarR]
    have hB : (2 : ℝ) ^ (-19 : Int) / 2 ≤ ((1 / 1000000 : ℚ) : ℝ) := by
      have hq := Rat.cast_le (K := ℝ).mpr
        (by decide +kernel : (2 : ℚ) ^ (-19 : Int) / 2 ≤ 1 / 1000000)
      rwa [Rat.cast_div, Rat.cast_zpow, Rat.cast_ofNat] at hq
    exact (roundNearestEven_half_ulp Format.binary32 (numerical64 prod : ℝ)).trans
      ((div_le_div_of_nonneg_right hUlp zero_le_two).trans hB)
  rw [← Rat.cast_sub, ← Rat.cast_abs] at hNarErrR
  have hNarErr : |numerical32 (Conversion.narrow prod) - numerical64 prod| ≤ 1 / 1000000 :=
    (Rat.cast_le (K := ℝ)).mp hNarErrR
  have hTotalErr : |numerical32 (Conversion.narrow prod) -
      (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan)| ≤ 2 / 1000000 := by
    have hId : numerical32 (Conversion.narrow prod) -
        (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan) =
        (numerical32 (Conversion.narrow prod) - numerical64 prod) +
        (numerical64 prod - (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan)) := by
      rw [sub_add_sub_cancel]
    have hTri := abs_add_le (numerical32 (Conversion.narrow prod) - numerical64 prod)
      (numerical64 prod - (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan))
    rw [hId]
    exact hTri.trans ((add_le_add hNarErr hProdErr).trans (by decide +kernel))
  refine ⟨hNarF, ?_, ?_⟩
  · exact (q_abs_le_of_sub hNarErr hProdAbs).trans (by decide +kernel)
  · have hA := abs_le.mp hTotalErr
    have hSumGap : (1 : ℚ) / 65536 ≤ hitSign hit * (numerical32 qSarsa + numerical32 qPlan) := by
      rw [mul_add]
      exact (add_le_add hSGap hPSign).trans' (by rw [add_zero])
    have hHalfGap : (1 : ℚ) / 131072 ≤
        (1 / 2 : ℚ) * (hitSign hit * (numerical32 qSarsa + numerical32 qPlan)) :=
      (by decide +kernel : (1 : ℚ) / 131072 ≤ (1 / 2) * (1 / 65536)).trans
        (mul_le_mul_of_nonneg_left hSumGap f2f_consts.2.2.2.2.2.1)
    cases hit
    · simp only [hitSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hHalfGap ⊢
      have h1 : numerical32 (Conversion.narrow prod) ≤
          (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan) + 2 / 1000000 :=
        sub_le_iff_le_add'.mp hA.2
      have h2 := neg_le_neg h1
      rw [neg_add, ← mul_neg] at h2
      exact ((by decide +kernel : (1 : ℚ) / 200000 ≤ 1 / 131072 + -(2 / 1000000)).trans
        (add_le_add hHalfGap le_rfl)).trans h2
    · simp only [hitSign, ↓reduceIte, one_mul] at hHalfGap ⊢
      have h1 : (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan) - 2 / 1000000 ≤
          numerical32 (Conversion.narrow prod) := by
        rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp hA.1
      exact ((by decide +kernel : (1 : ℚ) / 200000 ≤ 1 / 131072 - 2 / 1000000).trans
        (sub_le_sub_right hHalfGap _)).trans h1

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
      have hA := b64_add_zero_l acc _ hF hM.1 h0 (by rw [hM.2, abs_zero]; decide +kernel)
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
  have hA := b64_add_zero_l _ _ hD.1 hWB hD.2
    (by rw [hWN]; exact hB16.trans (by decide +kernel))
  exact ⟨hA.1, hA.2.trans hWN⟩

theorem linearHead_eval_zeroLatent {d : Nat} (head : LinearHead d)
    (z : LatentVec d) (hz : ∀ i : Fin d, numerical32 (z.get i).value = 0) :
    numerical32 (head.eval z).value = numerical32 head.bias.value := by
  rw [LinearHead.eval_eq]
  let aff := (affineWideCosted head.weights head.bias z).val
  have hAff := affineWide_zeroLatent head.weights head.bias z hz
  have hB16 := modelWeight_abs_le head.bias
  have hNarF := narrow_finite_of_abs_le aff hAff.1
    (by rw [hAff.2]; exact hB16.trans (by decide +kernel))
  have hNarR := narrow_roundNearestEven aff hAff.1 hNarF
  rw [hAff.2, roundNearestEven_exact32 head.bias.value head.bias.legal.1] at hNarR
  have hNarN : numerical32 (Conversion.narrow aff) = numerical32 head.bias.value :=
    Rat.cast_inj.mp hNarR
  rcases rewardRange_bounds with ⟨hRL, hRU⟩
  have hB16p := abs_le.mp hB16
  have hC : valueRange.Contains (Conversion.narrow aff) :=
    ⟨hNarF,
      (numerical32_order _ _ rewardRange.lowerFinite hNarF).mp
        (by rw [hRL, hNarN]; exact (by decide +kernel : (-64 : ℚ) ≤ -16).trans hB16p.1),
      (numerical32_order _ _ hNarF rewardRange.upperFinite).mp
        (by rw [hRU, hNarN]; exact hB16p.2.trans (by decide +kernel))⟩
  rw [project_eq_of_contains valueRange _ hC, hNarN]

theorem defaultPlannerStepSize_bounds :
    0 < numerical32 defaultPlannerStepSize.value ∧
      numerical32 defaultPlannerStepSize.value ≤ 1 / 2 := by
  have hN : numerical32 defaultPlannerStepSize.value = (10737418 : ℚ) * (2 : ℚ) ^ (-30 : Int) := by
    change (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-30 : Int) = _; rw [one_mul]
  rw [hN]; exact ⟨by decide +kernel, by decide +kernel⟩

theorem updateBias64_zero_of_zero (stepSize : UnitProb) (err64 : Binary64) (b : ModelWeight)
    (hE : err64.Finite) (hE0 : numerical64 err64 = 0) (hB0 : numerical32 b.value = 0) :
    numerical32 (updateBias64 stepSize err64 b).value = 0 := by
  rw [updateBias64_eq]
  have hS := Conversion.widen_finite stepSize.value stepSize.legal.1
  have hWB := Conversion.widen_finite b.value b.legal.1
  have hWB0 : numerical64 (Conversion.widen b.value) = 0 := by
    rw [numerical_widen_exact _ b.legal.1, hB0]
  have hM := b64_mul_zero_r _ _ hS hE hE0
  have hA := b64_add_zero_l _ _ hWB hM.1 hWB0 (by rw [hM.2, abs_zero]; decide +kernel)
  have hN := narrow_zero_of_num64 _ hA.1 (hA.2.trans hM.2)
  exact project_zero_of_num weightRange f2f_range_bounds.1 f2f_range_bounds.2.1 _ hN.1 hN.2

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
    rw [hWSN, abs_mul, abs_of_pos hSt.1]
    exact (mul_le_mul hSt.2 hEB (abs_nonneg _) f2f_consts.2.2.2.2.2.1).trans (by decide +kernel)
  have hM := b64_mul_nonneg_sign_pres hit _ err64 hWS hEF
    (by rw [hWSN]; exact hSt.1.le) (hMulB.trans (by decide +kernel)) hES
  have hMErr := binary64_mul_finite_error _ err64 hWS hEF (hMulB.trans (by decide +kernel))
  have hMAbs : |numerical64 ((Conversion.widen defaultPlannerStepSize.value).mul err64)| ≤ 120 :=
    (q_abs_le_of_sub hMErr.2 hMulB).trans (by decide +kernel)
  have hA := b64_add_zero_l _ _ hWB hM.1 hWB0 (hMAbs.trans (by decide +kernel))
  have hNar := b64_sign_pres_narrow hit _ hA.1
    (by rw [hA.2]; exact hMAbs.trans (by decide +kernel)) (by rw [hA.2]; exact hM.2)
  exact project_sign_pres weightRange f2f_range_bounds.1 f2f_range_bounds.2.1 hit _
    hNar.1 hNar.2

private theorem round64_le_exact {x y r : ℚ}
    (hR : (r : ℝ) = roundNearestEven Format.binary64 (x : ℝ))
    (hEx : roundNearestEven Format.binary64 (y : ℝ) = (y : ℝ)) (hle : x ≤ y) : r ≤ y := by
  have hM := roundNearestEven_mono Format.binary64 ((Rat.cast_le (K := ℝ)).mpr hle)
  rw [← hR, hEx] at hM; exact (Rat.cast_le (K := ℝ)).mp hM

private theorem round64_ge_exact {x y r : ℚ}
    (hR : (r : ℝ) = roundNearestEven Format.binary64 (x : ℝ))
    (hEx : roundNearestEven Format.binary64 (y : ℝ) = (y : ℝ)) (hle : y ≤ x) : y ≤ r := by
  have hM := roundNearestEven_mono Format.binary64 ((Rat.cast_le (K := ℝ)).mpr hle)
  rw [← hR, hEx] at hM; exact (Rat.cast_le (K := ℝ)).mp hM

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
    rw [hWTN, hWPN, hPB]
    exact (abs_sub (numerical32 target) (numerical32 b.value)).trans
      ((add_le_add hTAbs hB16).trans (by decide +kernel))
  have hSub := binary64_sub_finite_error _ _ hWT hWP (hDiffAbs.trans (by decide +kernel))
  let err64 := (Conversion.widen target).sub (Conversion.widen pred)
  have hSubR := binary64_sub_roundNearestEven _ _ hWT hWP hSub.1
  rw [← Rat.cast_sub] at hSubR
  have hErrAbs : |numerical64 err64| ≤ 81 :=
    (q_abs_le_of_sub hSub.2 hDiffAbs).trans (by decide +kernel)
  have hWS := Conversion.widen_finite defaultPlannerStepSize.value defaultPlannerStepSize.legal.1
  have hWSN := numerical_widen_exact defaultPlannerStepSize.value defaultPlannerStepSize.legal.1
  have hMulB : |numerical64 (Conversion.widen defaultPlannerStepSize.value) *
      numerical64 err64| ≤ 50 := by
    rw [hWSN, abs_mul, abs_of_pos hSt.1]
    exact (mul_le_mul hSt.2 hErrAbs (abs_nonneg _) f2f_consts.2.2.2.2.2.1).trans (by decide +kernel)
  have hMul := binary64_mul_finite_error _ err64 hWS hSub.1 (hMulB.trans (by decide +kernel))
  let delta64 := (Conversion.widen defaultPlannerStepSize.value).mul err64
  have hMulR := binary64_mul_roundNearestEven _ err64 hWS hSub.1 hMul.1
  rw [← Rat.cast_mul] at hMulR
  have hDeltaAbs : |numerical64 delta64| ≤ 51 :=
    (q_abs_le_of_sub hMul.2 hMulB).trans (by decide +kernel)
  have hWB := Conversion.widen_finite b.value b.legal.1
  have hWBN := numerical_widen_exact b.value b.legal.1
  have hAddB : |numerical64 (Conversion.widen b.value) + numerical64 delta64| ≤ 70 := by
    rw [hWBN]
    exact (abs_add_le (numerical32 b.value) (numerical64 delta64)).trans
      ((add_le_add hB16 hDeltaAbs).trans (by decide +kernel))
  have hAdd := binary64_add_finite_error _ delta64 hWB hMul.1 (hAddB.trans (by decide +kernel))
  let next64 := (Conversion.widen b.value).add delta64
  have hAddR := binary64_add_roundNearestEven _ delta64 hWB hMul.1 hAdd.1
  rw [← Rat.cast_add] at hAddR
  have hNextAbs : |numerical64 next64| ≤ 72 :=
    (q_abs_le_of_sub hAdd.2 hAddB).trans (by decide +kernel)
  have hNegExact : roundNearestEven Format.binary64 ((-numerical32 b.value : ℚ) : ℝ) =
      ((-numerical32 b.value : ℚ) : ℝ) := by
    rw [Rat.cast_neg, roundNearestEven_neg, ← hWBN, roundNearestEven_exact64 _ hWB, hWBN]
  have hStLe1 : numerical32 defaultPlannerStepSize.value ≤ 1 := hSt.2.trans (by decide +kernel)
  have hNextSign : 0 ≤ hitSign hit * numerical64 next64 := by
    cases hit
    · simp only [hitSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hBS hTS ⊢
      have hErrLe : numerical64 err64 ≤ -numerical32 b.value :=
        round64_le_exact hSubR hNegExact (by
          rw [hWTN, hWPN, hPB, ← zero_sub (numerical32 b.value)]
          exact sub_le_sub_right (neg_nonneg.mp hTS) _)
      have hMulLe : numerical64 (Conversion.widen defaultPlannerStepSize.value) *
          numerical64 err64 ≤ -numerical32 b.value := by
        rw [hWSN]
        have h1 := mul_le_mul_of_nonneg_left hErrLe hSt.1.le
        have h2 := mul_le_mul_of_nonneg_right hStLe1 hBS
        rw [one_mul] at h2; exact h1.trans h2
      have hDeltaLe : numerical64 delta64 ≤ -numerical32 b.value :=
        round64_le_exact hMulR hNegExact hMulLe
      exact neg_nonneg.mpr (round_nonpos_of_q hAddR (by
        rw [hWBN]
        exact (add_le_add le_rfl hDeltaLe).trans (add_neg_cancel _).le))
    · simp only [hitSign, ↓reduceIte, one_mul] at hBS hTS ⊢
      have hErrGe : -numerical32 b.value ≤ numerical64 err64 :=
        round64_ge_exact hSubR hNegExact (by
          rw [hWTN, hWPN, hPB, ← zero_sub (numerical32 b.value)]
          exact sub_le_sub_right hTS _)
      have hMulGe : -numerical32 b.value ≤
          numerical64 (Conversion.widen defaultPlannerStepSize.value) * numerical64 err64 := by
        rw [hWSN]
        have h1 := mul_le_mul_of_nonneg_left hErrGe hSt.1.le
        have h2 := mul_le_mul_of_nonneg_right (neg_le_neg hStLe1) hBS
        rw [neg_mul, one_mul, neg_mul, ← mul_neg] at h2; exact h2.trans h1
      have hDeltaGe : -numerical32 b.value ≤ numerical64 delta64 :=
        round64_ge_exact hMulR hNegExact hMulGe
      exact round_nonneg_of_q hAddR (by
        rw [hWBN]
        exact (add_neg_cancel (numerical32 b.value)).symm.le.trans (add_le_add le_rfl hDeltaGe))
  have hNar := b64_sign_pres_narrow hit next64 hAdd.1 (hNextAbs.trans (by decide +kernel)) hNextSign
  exact project_sign_pres weightRange f2f_range_bounds.1 f2f_range_bounds.2.1 hit _
    hNar.1 hNar.2

theorem weightedScalar_oneHot (mask : ActionMask probeCfg.maxActions)
    (opt : Fin probeCfg.optionCount) (z : LatentVec probeCfg.latentDim)
    (read : Fin 2 → Binary32) (hFin : ∀ a : Fin 2, (read a).Finite)
    (hB : ∀ a : Fin 2, |numerical32 (read a)| ≤ 100) :
    let pol : Vector UnitProb 2 := v2OptionPolicy probeCfg mask opt z
    let pSum := (policySumCosted pol).val
    let ws := (weightedScalarCosted pol pSum read).val
    ws.Finite ∧
      numerical64 ws = numerical32 (read (v2OptionTargetAction probeCfg mask opt)) := by
  intro pol pSum ws
  let tgt : Fin 2 := v2OptionTargetAction probeCfg mask opt
  have hFin2 : List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] := rfl
  have hPol0 : pol.get ⟨0, by decide⟩ = if 0 = tgt.val then oneUnit else zeroUnit :=
    vec_get_ofFn (fun a : Fin 2 =>
      if a.val = tgt.val then oneUnit else zeroUnit) ⟨0, by decide⟩
  have hPol1 : pol.get ⟨1, by decide⟩ = if 1 = tgt.val then oneUnit else zeroUnit :=
    vec_get_ofFn (fun a : Fin 2 =>
      if a.val = tgt.val then oneUnit else zeroUnit) ⟨1, by decide⟩
  have hMod : tgt.val = 0 ∨ tgt.val = 1 :=
    match tgt with
    | ⟨0, _⟩ => Or.inl rfl
    | ⟨1, _⟩ => Or.inr rfl
    | ⟨n + 2, hlt⟩ => absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 2 n))
  have hSumEq : pSum = binary64One := by
    dsimp only [pSum]
    unfold policySumCosted
    rw [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.finRange_val, CostedWith.foldl_val,
      hFin2, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    simp only [CostedWith.op_val, hPol0, hPol1]
    rcases hMod with h0 | h1
    · rw [h0, ite_eq_left rfl, ite_eq_right (by decide : (1 : Nat) ≠ 0)]
      exact f2f_consts.2.2.2.2.2.2.1
    · rw [h1, ite_eq_right (by decide : (0 : Nat) ≠ 1), ite_eq_left rfl]
      exact f2f_consts.2.2.2.2.2.2.2.1
  have hNotLess : binary64One.less pSum = false := by
    rw [hSumEq]; exact f2f_consts.2.2.2.2.2.2.2.2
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
  rcases hMod with h0 | h1
  · have hTgt : tgt = ⟨0, by decide⟩ := Fin.ext h0
    rw [h0, ite_eq_left rfl, ite_eq_right (by decide : (1 : Nat) ≠ 0),
      f2f_consts.1, f2f_consts.2.1]
    change _ ∧ _ = numerical32 (read tgt)
    rw [hTgt]
    have hR0F := Conversion.widen_finite _ (hFin ⟨0, by decide⟩)
    have hR0N := numerical_widen_exact _ (hFin ⟨0, by decide⟩)
    have hR0B : |numerical32 (read ⟨0, by decide⟩)| ≤ 1000 :=
      (hB ⟨0, by decide⟩).trans (by decide +kernel)
    have hR1F := Conversion.widen_finite _ (hFin ⟨1, by decide⟩)
    have hM0 := b64_mul_one_l _ hR0F (by rw [hR0N]; exact hR0B)
    have hA0 := b64_add_zero_l binary64Zero _ b64_zero_fin hM0.1 b64_zero_num
      (by rw [hM0.2, hR0N]; exact hR0B)
    have hM1 := b64_mul_zero_l binary64Zero _ b64_zero_fin hR1F b64_zero_num
    have hA1 := b64_add_zero_r _ _ hA0.1 hM1.1 hM1.2
      (by rw [hA0.2, hM0.2, hR0N]; exact hR0B)
    exact ⟨hA1.1, by rw [hA1.2, hA0.2, hM0.2, hR0N]⟩
  · have hTgt : tgt = ⟨1, by decide⟩ := Fin.ext h1
    rw [h1, ite_eq_right (by decide : (0 : Nat) ≠ 1), ite_eq_left rfl,
      f2f_consts.1, f2f_consts.2.1]
    change _ ∧ _ = numerical32 (read tgt)
    rw [hTgt]
    have hR0F := Conversion.widen_finite _ (hFin ⟨0, by decide⟩)
    have hR1F := Conversion.widen_finite _ (hFin ⟨1, by decide⟩)
    have hR1N := numerical_widen_exact _ (hFin ⟨1, by decide⟩)
    have hR1B : |numerical32 (read ⟨1, by decide⟩)| ≤ 1000 :=
      (hB ⟨1, by decide⟩).trans (by decide +kernel)
    have hM0 := b64_mul_zero_l binary64Zero _ b64_zero_fin hR0F b64_zero_num
    have hA0 := b64_add_zero_l binary64Zero _ b64_zero_fin hM0.1 b64_zero_num
      (by rw [hM0.2, abs_zero]; decide +kernel)
    have hM1 := b64_mul_one_l _ hR1F (by rw [hR1N]; exact hR1B)
    have hA1 := b64_add_zero_l _ _ hA0.1 hM1.1 (hA0.2.trans hM0.2)
      (by rw [hM1.2, hR1N]; exact hR1B)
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
    exact Int.neg_nonpos_of_nonneg gt.legal.2.1
  have hOrd := (numerical32_order gt.value.negate .zero hNegF f2f_consts.2.2.2.1).mpr hK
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
    b64_add_zero_l _ _ hM.1 hWB hM.2 (by rw [hWB0, abs_zero]; decide +kernel)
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
  refine ⟨?_, ?_⟩
  · simp only [SmdpOptionSlice.predictCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, CostedWith.attach_val]
    exact project_zero_of_num rewardRange f2f_range_bounds.2.2.1 f2f_range_bounds.2.2.2.1 _
      hNar.1 hNar.2
  · intro i
    simp only [SmdpOptionSlice.predictCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, CostedWith.attach_val, CostedWith.ofFn_val]
    rw [vec_get_ofFn]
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
    (by rw [hAff.2]; exact hB16.trans (by decide +kernel)) (by rw [hAff.2]; exact hRB)
  refine ⟨?_, ?_⟩
  · simp only [SmdpOptionSlice.predictCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, CostedWith.attach_val]
    exact project_sign_pres rewardRange f2f_range_bounds.2.2.1 f2f_range_bounds.2.2.2.1 hit _
      hNar.1 hNar.2
  · intro i
    simp only [SmdpOptionSlice.predictCosted, CostedWith.bind_val, CostedWith.mapSite_val,
      CostedWith.op_val, CostedWith.attach_val, CostedWith.ofFn_val]
    rw [vec_get_ofFn]
    exact predictOutcomeCoord_zero _ _ _ _ (hOB i) (hz i)

theorem smdpOptionModel_expectedPredict_signed (m : SmdpOptionModel probeCfg.latentDim 2)
    (mask : ActionMask probeCfg.maxActions) (opt : Fin probeCfg.optionCount)
    (z : LatentVec probeCfg.latentDim) (hz : ZeroLatentVec z) (hit : Bool)
    (hRB : ∀ a : Fin 2, 0 ≤ hitSign hit * numerical32 (m.slices.get a).rewardBias.value)
    (hOB : ∀ (a : Fin 2) (i : Fin probeCfg.latentDim),
      numerical32 ((m.slices.get a).outcomeBias.get i).value = 0) :
    let pred := (m.expectedPredictCosted z (v2OptionPolicy probeCfg mask opt z)).val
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
  let pol := v2OptionPolicy probeCfg mask opt z
  let pSum := (policySumCosted pol).val
  let idx : Fin 2 := v2OptionTargetAction probeCfg mask opt
  have hRewWs := weightedScalar_oneHot mask opt z (fun a => (preds.get a).reward.value)
    (fun a => (preds.get a).reward.legal.1)
    (fun a => (valueScalar_abs_le (preds.get a).reward).trans (by decide +kernel))
  have hRewNar := b64_sign_pres_narrow hit _ hRewWs.1
    (by rw [hRewWs.2]; exact (valueScalar_abs_le (preds.get idx).reward).trans (by decide +kernel))
    (by rw [hRewWs.2]; exact (hSl idx).1)
  refine ⟨?_, ?_⟩
  · simp only [SmdpOptionModel.expectedPredictCosted, CostedWith.bind_val, CostedWith.op_val]
    exact project_sign_pres rewardRange f2f_range_bounds.2.2.1 f2f_range_bounds.2.2.2.1 hit _
      hRewNar.1 hRewNar.2
  · intro i
    simp only [SmdpOptionModel.expectedPredictCosted, expectedOutcomeVecCosted,
      CostedWith.bind_val, CostedWith.op_val, CostedWith.attach_val, CostedWith.ofFn_val]
    rw [vec_get_ofFn]
    have hLatWs := weightedScalar_oneHot mask opt z
      (fun a => ((preds.get a).discountedLatent.get i).value)
      (fun a => ((preds.get a).discountedLatent.get i).legal.1)
      (fun a => by rw [(hSl a).2 i, abs_zero]; decide +kernel)
    exact clampExpectedCoord_zero _ _ hLatWs.1 (hLatWs.2.trans ((hSl idx).2 i))

theorem smdpOptionModel_expectedPredict_zero (m : SmdpOptionModel probeCfg.latentDim 2)
    (mask : ActionMask probeCfg.maxActions) (opt : Fin probeCfg.optionCount)
    (z : LatentVec probeCfg.latentDim) (hz : ZeroLatentVec z)
    (hRB : ∀ a : Fin 2, numerical32 (m.slices.get a).rewardBias.value = 0)
    (hOB : ∀ (a : Fin 2) (i : Fin probeCfg.latentDim),
      numerical32 ((m.slices.get a).outcomeBias.get i).value = 0) :
    let pred := (m.expectedPredictCosted z (v2OptionPolicy probeCfg mask opt z)).val
    numerical32 pred.reward.value = 0 ∧ ZeroLatentVec pred.discountedLatent := by
  have hP := smdpOptionModel_expectedPredict_signed m mask opt z hz true
    (fun a => by rw [hRB a, mul_zero]) hOB
  have hN := smdpOptionModel_expectedPredict_signed m mask opt z hz false
    (fun a => by rw [hRB a, mul_zero]) hOB
  simp only [hitSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at hP hN
  exact ⟨le_antisymm (neg_nonneg.mp hN.1) hP.1, hP.2⟩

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
    (by rw [hAff.2]; exact hB16.trans (by decide +kernel)) (by rw [hAff.2]; exact hRB)
  refine ⟨?_, ?_⟩
  · intro i
    rw [hP.1, vec_get_ofFn]
    have hD := b64_mul_zero_r _ _ (Conversion.widen_finite _ (sl.diagWeights.get i).legal.1)
      (Conversion.widen_finite _ (z.get i).legal.1)
      (by rw [numerical_widen_exact _ (z.get i).legal.1, hz i])
    have hR := b64_mul_zero_l _ _ hC.1 (Conversion.widen_finite _ (sl.rankOut.get i).legal.1) hC.2
    have hDR := b64_add_zero_l _ _ hD.1 hR.1 hD.2 (by rw [hR.2, abs_zero]; decide +kernel)
    have hWB := Conversion.widen_finite _ (sl.bias.get i).legal.1
    have hWB0 : numerical64 (Conversion.widen (sl.bias.get i).value) = 0 := by
      rw [numerical_widen_exact _ (sl.bias.get i).legal.1, hB i]
    have hAll := b64_add_zero_l _ _ hDR.1 hWB (hDR.2.trans hR.2)
      (by rw [hWB0, abs_zero]; decide +kernel)
    have hNar := narrow_zero_of_num64 _ hAll.1 (hAll.2.trans hWB0)
    have hTanh := tanh_zero_of_num32 _ hNar.1 hNar.2
    exact project_zero_of_num unitSigned f2f_range_bounds.2.2.2.2.1 f2f_range_bounds.2.2.2.2.2 _
      hTanh.1 hTanh.2
  · rw [hP.2]
    exact project_sign_pres rewardRange f2f_range_bounds.2.2.1 f2f_range_bounds.2.2.2.1 hit _
      hRNar.1 hRNar.2

theorem transitionSlice_predict_zero {d : Nat} (sl : TransitionSlice d)
    (z : LatentVec d) (hz : ZeroLatentVec z)
    (hB : ∀ i : Fin d, numerical32 (sl.bias.get i).value = 0)
    (hRB : numerical32 sl.rewardBias.value = 0) :
    let pred := (sl.predictCosted z).val
    ZeroLatentVec pred.nextLatent ∧ numerical32 pred.reward.value = 0 := by
  have hP := transitionSlice_predict_signed sl z hz true hB (by rw [hRB, mul_zero])
  have hN := transitionSlice_predict_signed sl z hz false hB (by rw [hRB, mul_zero])
  simp only [hitSign, ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul] at hP hN
  exact ⟨hP.1, le_antisymm (neg_nonneg.mp hN.2) hP.2⟩

private theorem b64_mul_right_nonneg_sign_pres (hit : Bool) (x c : Binary64)
    (hx : x.Finite) (hc : c.Finite) (hc0 : 0 ≤ numerical64 c)
    (hB : |numerical64 x * numerical64 c| ≤ 1000) (hSx : 0 ≤ hitSign hit * numerical64 x) :
    (x.mul c).Finite ∧ 0 ≤ hitSign hit * numerical64 (x.mul c) := by
  have hF := (binary64_mul_finite_error x c hx hc (hB.trans f2f_consts.2.2.2.2.1)).1
  have hR := binary64_mul_roundNearestEven x c hx hc hF
  rw [← Rat.cast_mul] at hR
  refine ⟨hF, ?_⟩
  cases hit
  · simp only [hitSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hSx ⊢
    exact neg_nonneg.mpr
      (round_nonpos_of_q hR (mul_nonpos_of_nonpos_of_nonneg (neg_nonneg.mp hSx) hc0))
  · simp only [hitSign, ↓reduceIte, one_mul] at hSx ⊢
    exact round_nonneg_of_q hR (mul_nonneg hSx hc0)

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
    rw [hWGN, hWVN, abs_mul, abs_of_nonneg hGB.1]
    have h := mul_le_mul hGB.2 hVB (abs_nonneg _) zero_le_one
    rwa [one_mul] at h
  have hMul := b64_mul_nonneg_sign_pres hit _ _ hWG hWV (by rw [hWGN]; exact hGB.1)
    (hMulB.trans (by decide +kernel)) (by rw [hWVN]; exact hV)
  have hMulErr := binary64_mul_finite_error _ _ hWG hWV (hMulB.trans (by decide +kernel))
  have hMulAbs : |numerical64 ((Conversion.widen g.value).mul
      (Conversion.widen v.value))| ≤ 65 :=
    (q_abs_le_of_sub hMulErr.2 hMulB).trans (by decide +kernel)
  have hAddB : |numerical64 (Conversion.widen r.value) +
      numerical64 ((Conversion.widen g.value).mul (Conversion.widen v.value))| ≤ 130 := by
    rw [hWRN]
    exact (abs_add_le (numerical32 r.value)
      (numerical64 ((Conversion.widen g.value).mul (Conversion.widen v.value)))).trans
      ((add_le_add hRB hMulAbs).trans (by decide +kernel))
  have hAdd := b64_add_sign_pres hit _ _ hWR hMul.1 (hAddB.trans (by decide +kernel))
    (by rw [hWRN]; exact hR) hMul.2
  have hAddErr := binary64_add_finite_error _ _ hWR hMul.1 (hAddB.trans (by decide +kernel))
  have hAddAbs : |numerical64 ((Conversion.widen r.value).add
      ((Conversion.widen g.value).mul (Conversion.widen v.value)))| ≤ 132 :=
    (q_abs_le_of_sub hAddErr.2 hAddB).trans (by decide +kernel)
  have hNar := b64_sign_pres_narrow hit _ hAdd.1 (hAddAbs.trans (by decide +kernel)) hAdd.2
  exact project_sign_pres valueRange f2f_range_bounds.2.2.1 f2f_range_bounds.2.2.2.1 hit _
    hNar.1 hNar.2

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
  have hRD := b64_add_zero_r _ _ hWR hDot.1 hDot.2
    (by rw [hWRN]; exact hRB.trans (by decide +kernel))
  have hGt : 0 ≤ numerical32 pred.gammaTau.value ∧ numerical32 pred.gammaTau.value ≤ 1 :=
    strictDiscount_bounds (OptionDiscount.toStrictDiscount pred.gammaTau)
  have hWGt := Conversion.widen_finite pred.gammaTau.value pred.gammaTau.legal.1
  have hWGtN := numerical_widen_exact pred.gammaTau.value pred.gammaTau.legal.1
  have hWB := Conversion.widen_finite head.bias.value head.bias.legal.1
  have hWBN := numerical_widen_exact head.bias.value head.bias.legal.1
  have hB16 := modelWeight_abs_le head.bias
  have hBTB : |numerical64 (Conversion.widen head.bias.value) *
      numerical64 (Conversion.widen pred.gammaTau.value)| ≤ 16 := by
    rw [hWBN, hWGtN, abs_mul, abs_of_nonneg hGt.1]
    have h := mul_le_mul hB16 hGt.2 hGt.1 (Nat.cast_nonneg 16)
    rwa [mul_one] at h
  have hBT := b64_mul_right_nonneg_sign_pres hit _ _ hWB hWGt (by rw [hWGtN]; exact hGt.1)
    (hBTB.trans (by decide +kernel)) (by rw [hWBN]; exact hB)
  have hBTErr := binary64_mul_finite_error _ _ hWB hWGt (hBTB.trans (by decide +kernel))
  have hBTAbs : |numerical64 ((Conversion.widen head.bias.value).mul
      (Conversion.widen pred.gammaTau.value))| ≤ 17 :=
    (q_abs_le_of_sub hBTErr.2 hBTB).trans (by decide +kernel)
  have hTotB : |numerical64 ((Conversion.widen pred.reward.value).add
      (dotProductWideCosted head.weights pred.discountedLatent).val) +
      numerical64 ((Conversion.widen head.bias.value).mul
        (Conversion.widen pred.gammaTau.value))| ≤ 85 := by
    rw [hRD.2, hWRN]
    exact (abs_add_le (numerical32 pred.reward.value)
      (numerical64 ((Conversion.widen head.bias.value).mul
        (Conversion.widen pred.gammaTau.value)))).trans
      ((add_le_add hRB hBTAbs).trans (by decide +kernel))
  have hTot := b64_add_sign_pres hit _ _ hRD.1 hBT.1 (hTotB.trans (by decide +kernel))
    (by rw [hRD.2, hWRN]; exact hR) hBT.2
  have hTotErr := binary64_add_finite_error _ _ hRD.1 hBT.1 (hTotB.trans (by decide +kernel))
  have hTotAbs : |numerical64 (((Conversion.widen pred.reward.value).add
      (dotProductWideCosted head.weights pred.discountedLatent).val).add
      ((Conversion.widen head.bias.value).mul (Conversion.widen pred.gammaTau.value)))| ≤ 87 :=
    (q_abs_le_of_sub hTotErr.2 hTotB).trans (by decide +kernel)
  have hNar := b64_sign_pres_narrow hit _ hTot.1 (hTotAbs.trans (by decide +kernel)) hTot.2
  exact project_sign_pres valueRange f2f_range_bounds.2.2.1 f2f_range_bounds.2.2.2.1 hit _
    hNar.1 hNar.2

theorem maxValueScalar_sign_pres (a b : ValueScalar) (hit : Bool)
    (ha : 0 ≤ hitSign hit * numerical32 a.value) (hb : 0 ≤ hitSign hit * numerical32 b.value) :
    0 ≤ hitSign hit * numerical32 (maxValueScalar a b).value := by
  unfold maxValueScalar
  split
  · exact hb
  · exact ha

end AcornVerif.V2.AgentV2Frame2Float
