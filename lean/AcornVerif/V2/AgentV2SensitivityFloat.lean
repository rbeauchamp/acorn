module

public import AcornAgentV2.Step
public import AcornContractsVerif.CurrentDivision
public import AcornVerif.V2.RealSwiftTd
import AcornVerif.PortableLnError
import AcornVerif.PortableExpError

@[expose] public section

namespace AcornVerif.V2.AgentV2SensitivityFloat

open Acorn Acorn.Poly Acorn.Wire
open Acorn.CompactTrunk Acorn.DiagonalRtu Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentDivision AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.CurrentExponential AcornVerif.CurrentReduction AcornVerif.CurrentSeries
open AcornVerif.CurrentPortable AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat

private theorem q_abs_ge_of_sub {x y c e : ℚ} (hSub : |x - y| ≤ e) (hy : c ≤ |y|) :
    c - e ≤ |x| := by
  have h1 := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm] at h1
  have h2 := sub_le_iff_le_add.mp (le_trans h1 hSub)
  exact sub_le_iff_le_add.mpr (le_trans hy (by rw [add_comm]; exact h2))

private theorem q_abs_le_of_sub {x y c e : ℚ} (hSub : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e := by
  have h1 := sub_le_iff_le_add.mp (le_trans (abs_sub_abs_le_abs_sub x y) hSub)
  rw [add_comm] at h1; exact h1.trans (add_le_add hy le_rfl)

private theorem q_add_le_of_abs {a b e : ℚ} (h : |a - b| ≤ e) : a ≤ b + e :=
  sub_le_iff_le_add'.mp (abs_le.mp h).2

private theorem q_sub_le_of_abs {a b e : ℚ} (h : |a - b| ≤ e) : b - e ≤ a :=
  sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp h).1)

private theorem q_nn (n : Nat) : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
private theorem q_div_nn (a b : Nat) : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) :=
  div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)
private theorem q_pos (n : Nat) (h : 0 < n) : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr h
private theorem q_div_pos (a b : Nat) (ha : 0 < a) (hb : 0 < b) : (0 : ℚ) < (a : ℚ) / (b : ℚ) :=
  div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
private theorem q_le_nat (a b : Nat) (h : a ≤ b) : (a : ℚ) ≤ (b : ℚ) := Nat.cast_le.mpr h
private theorem q_div_le_nat (a b c : Nat) (hb : 0 < b) (h : a ≤ c * b) :
    (a : ℚ) / (b : ℚ) ≤ (c : ℚ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb), ← Nat.cast_mul]; exact Nat.cast_le.mpr h
private theorem q_div_le_div (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : ℚ) / (b : ℚ) ≤ (c : ℚ) / (d : ℚ) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hd), ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr h
private theorem q_tri2 {a b c e1 e2 : ℚ} (h1 : |a - b| ≤ e1) (h2 : |b - c| ≤ e2) :
    |a - c| ≤ e1 + e2 := by
  have hEq : a - c = (a - b) + (b - c) := by rw [sub_add_sub_cancel]
  rw [hEq]; exact le_trans (abs_add_le _ _) (add_le_add h1 h2)

private theorem q_zero_le_4096 : (0 : ℚ) ≤ 4096 := q_nn 4096
private theorem q_4000_le_4096 : (4000 : ℚ) ≤ 4096 := q_le_nat 4000 4096 (by decide)
private theorem q_zero_le_64 : (0 : ℚ) ≤ 64 := q_nn 64
private theorem q_one_le_64 : (1 : ℚ) ≤ 64 := q_le_nat 1 64 (by decide)
private theorem q_64_le_pow6 : (64 : ℚ) ≤ (2 : ℚ) ^ (6 : Int) := by norm_num
private theorem q_2_le_pow1 : (2 : ℚ) ≤ (2 : ℚ) ^ (1 : Int) := by norm_num
private theorem q_one_le_4096 : (1 : ℚ) ≤ 4096 := q_le_nat 1 4096 (by decide)
private theorem q_zero_le_16th : (0 : ℚ) ≤ 1 / 16 := q_div_nn 1 16

private theorem q_sf_pows :
    ((1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1) ∧
    ((1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-51 : Int) = 2) ∧
    ((-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1) ∧
    ((-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -1 / 16) ∧
    ((1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16) ∧
    ((-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-13 : Int) = -1024) ∧
    ((1 : ℚ) * 8388608 * (2 : ℚ) ^ (-13 : Int) = 1024) ∧
    ((1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) = 1 / 2) ∧
    ((1 : ℚ) * 8388608 * (2 : ℚ) ^ (-33 : Int) = 1 / 1024) ∧
    ((1 : ℚ) * 8388608 * (2 : ℚ) ^ (-36 : Int) = 1 / 8192) ∧
    ((1 : ℚ) * 13421773 * (2 : ℚ) ^ (-27 : Int) = 13421773 / 134217728) ∧
    ((1 : ℚ) * 8388608 * (2 : ℚ) ^ (-25 : Int) = 1 / 4) ∧
    ((1 : ℚ) * 8388608 * (2 : ℚ) ^ (-35 : Int) = 1 / 4096) ∧
    ((-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-35 : Int) = -(1 / 4096)) := by
  norm_num

private theorem q_sf_bounds1 :
    ((1 / 950 : ℚ) ≤ (1 / 900 : ℚ) - 1 / 137438953472 - 1 / 137438953472) ∧
    ((9 / 64 : ℚ) + 1 / 137438953472 + 1 / 137438953472 ≤ 9 / 64 + 1 / 100000000) ∧
    ((0 : ℚ) ≤ 1 / 900 - 1 / 137438953472) ∧
    ((50 : ℚ) + (9 / 64 + 1 / 137438953472) ≤ 65536) ∧
    ((9 / 64 : ℚ) + 1 / 100000000 ≤ 1 / 4) ∧
    ((128 : ℚ) * (1 / 4) ≤ 50) ∧
    ((13 : ℚ) + 1 / 34359738368 ≤ 15) ∧
    ((1 / 1048576 : ℚ) + 1 / 34359738368 ≤ 1 / 500000) ∧
    ((1 / 40 : ℚ) ≤ 1 / 36 - 1 / 500000) ∧
    ((13 : ℚ) + 1 / 500000 ≤ 15) ∧
    ((37 / 10 : ℚ) * (1 / 500000) + 1 / 500000 ≤ (1 / 10) * (1 / 40)) ∧
    ((37 / 10 : ℚ) + 1 / 10 = 38 / 10) ∧
    ((1 / 137438953472 : ℚ) + 1 / 137438953472 ≤ 1 / 50000000000) ∧
    ((15 : ℚ) + 1 / 50000000000 ≤ 20) ∧
    ((128 : ℚ) * 20 ≤ 3000) ∧
    ((25 : ℚ) + 127 * (20 + 1 / 50000000000) ≤ 3000) := by
  norm_num

private theorem q_sf_bounds2 :
    ((127 : ℚ) * (1 / 50000000000) + 1 / 50000000000 ≤ 1 / 1000000) ∧
    ((1 / 8 : ℚ) * (1 + 1 / 137438953472) + 1 / 137438953472 ≤ 1 / 8 + 1 / 10000000) ∧
    ((10 : ℚ) + (1 / 8 + 1 / 10000000) ≤ 65536) ∧
    ((1 / 8 : ℚ) + 1 / 10000000 + 1 / 137438953472 ≤ 1 / 8 + 1 / 1000000) ∧
    ((1 / 8 : ℚ) * (1 / 256 + 1 / 137438953472) + 1 / 137438953472 + 1 / 137438953472 ≤
      1 / 2000) ∧
    ((1 / 8 : ℚ) + 1 / 1000000 ≤ 1 / 4) ∧
    ((17 : ℚ) * (1 / 4) ≤ 10) ∧
    ((1 / 8 : ℚ) + 1 / 1000000 + 17 * (1 / 2000) + 1 / 1048576 ≤ 1 / 2) ∧
    (((1 / 5 : ℚ) - 1 / 1000) * (1 / 2) ≤ 13421773 / 134217728) ∧
    ((1 / 6 : ℚ) ≤ (1 / 5 - 1 / 1000) - 1 / 1048576) ∧
    ((1 / 2 ^ 42 : ℚ) ≤ (1 / 6) * (1 / 2 ^ 39)) ∧
    ((1 / 2 ^ 55 : ℚ) ≤ (1 / 2 ^ 42) * (1 / 5000)) ∧
    ((1 / 4096 : ℚ) ≤ (1 / 256) * (1 / 16)) ∧
    ((-24 : ℚ) ≤ (-34 : ℚ) * (7 / 10) - 1 / 1000) ∧
    ((-226 / 100 : ℚ) + 1 / 1000 ≤ -9 / 4) ∧
    ((64 : ℚ) + 1 ≤ (2 : ℚ) ^ (7 : Int)) := by
  norm_num

private theorem q_sf_misc :
    ((1 / 30 : ℚ) * (1 / 30) = 1 / 900) ∧
    ((3 / 8 : ℚ) * (3 / 8) = 9 / 64) ∧
    ((1 / 16 : ℚ) * (1 / 16) = 1 / 256) ∧
    ((3 / 8 : ℚ) ≤ 13 * (1 / 33)) ∧
    ((1 / 36 : ℚ) * (6 / 5) = 1 / 30) ∧
    ((20 : ℚ) + 1 / 137438953472 ≤ 25) ∧
    ((3000 : ℚ) + 25 ≤ 65536) ∧
    ((20 : ℚ) + 1 / 50000000000 ≤ 25) ∧
    ((1 : ℚ) + 1 / 137438953472 ≤ 2) ∧
    ((1 / 8 : ℚ) * (1 + 1 / 137438953472) ≤ 65536) ∧
    ((0 : ℚ) ≤ 1 / 2 ^ 39) ∧ ((0 : ℚ) ≤ 1 / 2 ^ 42) ∧
    ((0 : ℚ) < 1 / 2 ^ 55) ∧
    ((-32 : ℚ) ≤ (-34 : ℚ) * (7 / 10)) ∧
    ((-32 : ℚ) ≤ (-4 : ℚ) * (7 / 10)) ∧
    ((1 / 5000 : ℚ) ≤ 1 / 4096) := by
  norm_num

private theorem r_sf_consts :
    ((3000 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int)) ∧
    ((1 / 524288 : ℝ) / 2 ≤ ((1 / 1048576 : ℚ) : ℝ)) ∧
    ((1 / 262144 : ℝ) / 2 ≤ ((1 / 500000 : ℚ) : ℝ)) ∧
    ((6931 / 10000 : ℝ) ≤ (6931471805 : ℝ) / 10000000000) ∧
    ((6931471806 : ℝ) / 10000000000 ≤ 7 / 10) ∧
    ((1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (1 / 262144 : ℝ) ≤ 1 / 1000) ∧
    ((226 / 100 : ℝ) - 3 * (6931 / 10000) ≤ 19 / 100) ∧
    ((13421773 / 134217728 : ℝ) ≤ 81 / 800) ∧
    ((-35 : ℝ) * (6931 / 10000) ≤ -24) ∧
    ((-9 / 4 : ℝ) ≤ (-3 : ℝ) * (7 / 10) + -(3 / 20)) ∧
    ((1 / 2 + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-23 : Int) ≤ 1 / 1000000) ∧
    (((1 / 2 ^ 39 : ℚ) : ℝ) ≤ (1 - 1 / 1000000 : ℝ) * (2 : ℝ) ^ (-35 : Int)) ∧
    ((1 + 1 / 1000000 : ℝ) * ((2 : ℝ) ^ (-3 : Int) * (20 / 23)) ≤ 1 / 8) ∧
    ((0 : ℝ) < 81 / 100) ∧ ((81 / 100 : ℝ)⁻¹ = 100 / 81) ∧
    ((23 / 20 : ℝ)⁻¹ = 20 / 23) := by
  norm_num

private theorem narrow_lim_3000 :
    (3000 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := r_sf_consts.1

private theorem narrow_lim_30 :
    (30 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) :=
  lt_trans (Nat.cast_lt.mpr (by decide) : ((30 : Nat) : ℝ) < ((3000 : Nat) : ℝ)) narrow_lim_3000

private theorem narrow_lim_16 :
    (16 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) :=
  lt_trans (Nat.cast_lt.mpr (by decide) : ((16 : Nat) : ℝ) < ((30 : Nat) : ℝ)) narrow_lim_30

private theorem narrow_lim_0 :
    |(0 : ℝ)| < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
  rw [abs_zero]
  have h16 : (0 : ℝ) < (16 : ℝ) := by norm_num
  exact lt_trans h16 narrow_lim_16

private theorem b64_mul_nonneg_num (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hF : (x.mul y).Finite) (hx0 : 0 ≤ numerical64 x) (hy0 : 0 ≤ numerical64 y) :
    0 ≤ numerical64 (x.mul y) := by
  have hR : (0 : ℝ) ≤ (numerical64 (x.mul y) : ℝ) := by
    rw [binary64_mul_roundNearestEven x y hx hy hF, ← roundNearestEven_zero Format.binary64]
    exact roundNearestEven_mono Format.binary64
      (mul_nonneg (Rat.cast_nonneg.mpr hx0) (Rat.cast_nonneg.mpr hy0))
  exact Rat.cast_nonneg.mp hR

private theorem b64_add_nonneg_num (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hF : (x.add y).Finite) (hx0 : 0 ≤ numerical64 x) (hy0 : 0 ≤ numerical64 y) :
    0 ≤ numerical64 (x.add y) := by
  have hR : (0 : ℝ) ≤ (numerical64 (x.add y) : ℝ) := by
    rw [binary64_add_roundNearestEven x y hx hy hF, ← roundNearestEven_zero Format.binary64]
    exact roundNearestEven_mono Format.binary64
      (add_nonneg (Rat.cast_nonneg.mpr hx0) (Rat.cast_nonneg.mpr hy0))
  exact Rat.cast_nonneg.mp hR

private theorem narrow_nonneg_num (x : Binary64) (hx : x.Finite)
    (hF : (Conversion.narrow x).Finite) (hx0 : 0 ≤ numerical64 x) :
    0 ≤ numerical32 (Conversion.narrow x) := by
  have hR : (0 : ℝ) ≤ (numerical32 (Conversion.narrow x) : ℝ) := by
    rw [narrow_roundNearestEven x hx hF, ← roundNearestEven_zero Format.binary32]
    exact roundNearestEven_mono Format.binary32 (Rat.cast_nonneg.mpr hx0)
  exact Rat.cast_nonneg.mp hR

private theorem ulp_bin32_pow4 : ulp Format.binary32 ((2 : ℝ) ^ (4 : Int)) = 1 / 524288 := by
  rw [ulp_zpow]
  norm_num [Format.targetExponent, Format.mantissaBits, Format.minExponent]

private theorem ulp_bin32_pow5 : ulp Format.binary32 ((2 : ℝ) ^ (5 : Int)) = 1 / 262144 := by
  rw [ulp_zpow]
  norm_num [Format.targetExponent, Format.mantissaBits, Format.minExponent]

theorem vec_get_map {α β : Type} {n : Nat} (f : α → β) (v : Vector α n) (i : Fin n) :
    (v.map f).get i = f (v.get i) := Vector.getElem_map f i.isLt

theorem vec_get_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

theorem vec_get_replicate {α : Type} {n : Nat} (a : α) (i : Fin n) :
    (Vector.replicate n a).get i = a := Vector.getElem_replicate i.isLt

theorem vec_get_mapFinIdx {α β : Type} {n : Nat} (v : Vector α n)
    (f : (k : Nat) → α → k < n → β) (i : Fin n) :
    (v.mapFinIdx f).get i = f i.val (v.get i) i.isLt := Vector.getElem_mapFinIdx i.isLt

theorem b64_zero_fin : PortableTrig.zero64.Finite := by decide

theorem b64_zero_num : numerical64 PortableTrig.zero64 = 0 := by decide

theorem compactZero64_fin : CompactTrunk.zero64.Finite := by decide

theorem compactZero64_num : numerical64 CompactTrunk.zero64 = 0 := by
  have hEq : CompactTrunk.zero64 = PortableTrig.zero64 := by decide
  rw [hEq]; exact b64_zero_num

theorem b64OfZero_fin : (Binary64.ofUInt64 0).Finite := by decide

theorem b64OfZero_num : numerical64 (Binary64.ofUInt64 0) = 0 := by
  have hEq : Binary64.ofUInt64 0 = PortableTrig.zero64 := by decide
  rw [hEq]; exact b64_zero_num

theorem b64_one_fin : PortableTrig.one64.Finite := by decide

theorem b64_one_num : numerical64 PortableTrig.one64 = 1 := q_sf_pows.1

theorem b64_two_fin : PortableTrig.two64.Finite := by decide

theorem b64_two_num : numerical64 PortableTrig.two64 = 2 := q_sf_pows.2.1

theorem widenZeroWeight_fin :
    (Conversion.widen CompactTrunk.zeroWeight.value).Finite :=
  Conversion.widen_finite _ (by decide)

theorem widenZeroWeight_num :
    numerical64 (Conversion.widen CompactTrunk.zeroWeight.value) = 0 := by
  rw [numerical_widen_exact _ (by decide)]; exact binary32_zero_numerical

theorem unitSigned_lower_num : numerical32 unitSigned.lower = -1 := q_sf_pows.2.2.1

theorem unitSigned_upper_num : numerical32 unitSigned.upper = 1 :=
  binary32_one_numerical

theorem unitSigned_contains_of_bounds (x : Binary32) (hF : x.Finite)
    (hLo : (-1 : ℚ) ≤ numerical32 x) (hHi : numerical32 x ≤ 1) :
    unitSigned.Contains x :=
  ⟨hF,
    (numerical32_order _ _ unitSigned.lowerFinite hF).mp (by rw [unitSigned_lower_num]; exact hLo),
    (numerical32_order _ _ hF unitSigned.upperFinite).mp
      (by rw [unitSigned_upper_num]; exact hHi)⟩

theorem roundNearestEven_binary32_negOne : roundNearestEven Format.binary32 (-1 : ℝ) = -1 := by
  have hR := roundNearestEven_exact32 unitSigned.lower unitSigned.lowerFinite
  rw [unitSigned_lower_num] at hR
  simpa only [Rat.cast_neg, Rat.cast_one] using hR

theorem controlLatentRange_lower_num : numerical32 controlLatentRange.lower = -1 / 16 :=
  q_sf_pows.2.2.2.1

theorem controlLatentRange_upper_num : numerical32 controlLatentRange.upper = 1 / 16 :=
  q_sf_pows.2.2.2.2.1

theorem controlLatentScale32_fin : controlLatentScale32.Finite := by decide

theorem controlLatentScale32_num : numerical32 controlLatentScale32 = 1 / 16 :=
  controlLatentRange_upper_num

theorem controlLatentRange_abs_le (x : Binary32) (hC : controlLatentRange.Contains x) :
    |numerical32 x| ≤ 1 / 16 := by
  have h1 := (numerical32_order _ _ controlLatentRange.lowerFinite hC.1).mpr hC.2.1
  have h2 := (numerical32_order _ _ hC.1 controlLatentRange.upperFinite).mpr hC.2.2
  rw [controlLatentRange_lower_num] at h1
  rw [controlLatentRange_upper_num] at h2
  exact abs_le.mpr ⟨by rw [← neg_div]; exact h1, h2⟩

theorem traceBound_lower_num :
    numerical32 defaultControlConfig.traceBound.range.lower = -1024 :=
  q_sf_pows.2.2.2.2.2.1

theorem traceBound_upper_num :
    numerical32 defaultControlConfig.traceBound.range.upper = 1024 :=
  q_sf_pows.2.2.2.2.2.2.1

theorem valueBound_lower_num :
    numerical32 defaultControlConfig.valueBound.range.lower = -1024 :=
  traceBound_lower_num

theorem valueBound_upper_num :
    numerical32 defaultControlConfig.valueBound.range.upper = 1024 :=
  traceBound_upper_num

abbrev emptyObs (maxTokens maxScalars : Nat) : StructuredObs maxTokens maxScalars where
  tokens := []
  tokensBounded := Nat.zero_le _
  scalars := Vector.replicate maxScalars ⟨Binary32.zero, by decide⟩
  scalarMask := Vector.replicate maxScalars false

abbrev singleTokenObs {maxTokens maxScalars : Nat} (hTok : 0 < maxTokens)
    (word : Features.SensorWord) : StructuredObs maxTokens maxScalars where
  tokens := [word]
  tokensBounded := hTok
  scalars := Vector.replicate maxScalars ⟨Binary32.zero, by decide⟩
  scalarMask := Vector.replicate maxScalars false

abbrev singleScalarObs {maxTokens maxScalars : Nat} (idx : Fin maxScalars) (val : UnitScalar) :
    StructuredObs maxTokens maxScalars where
  tokens := []
  tokensBounded := Nat.zero_le _
  scalars := (Vector.replicate maxScalars ⟨Binary32.zero, by decide⟩).set idx.val val idx.isLt
  scalarMask := (Vector.replicate maxScalars false).set idx.val true idx.isLt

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

theorem b64_mul_zero_l (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) : (x.mul y).Finite ∧ numerical64 (x.mul y) = 0 := by
  have hF := (binary64_mul_finite_error x y hx hy
    (by rw [hx0, zero_mul, abs_zero]; exact q_zero_le_4096)).1
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩

theorem b64_mul_zero_r (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical64 y = 0) : (x.mul y).Finite ∧ numerical64 (x.mul y) = 0 := by
  have hF := (binary64_mul_finite_error x y hx hy
    (by rw [hy0, mul_zero, abs_zero]; exact q_zero_le_4096)).1
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩

theorem b64_add_zero_l (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) (hyB : |numerical64 y| ≤ 4000) :
    (x.add y).Finite ∧ numerical64 (x.add y) = numerical64 y := by
  have hF := (binary64_add_finite_error x y hx hy
    (by rw [hx0, zero_add]; exact le_trans hyB q_4000_le_4096)).1
  have hR := binary64_add_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_add, roundNearestEven_exact64 y hy] at hR
  exact ⟨hF, Rat.cast_inj.mp hR⟩

theorem b64_add_zero_r (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical64 y = 0) (hxB : |numerical64 x| ≤ 4000) :
    (x.add y).Finite ∧ numerical64 (x.add y) = numerical64 x := by
  have hF := (binary64_add_finite_error x y hx hy
    (by rw [hy0, add_zero]; exact le_trans hxB q_4000_le_4096)).1
  have hR := binary64_add_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, add_zero, roundNearestEven_exact64 x hx] at hR
  exact ⟨hF, Rat.cast_inj.mp hR⟩

theorem b64_sub_zero_zero (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) (hy0 : numerical64 y = 0) :
    (x.sub y).Finite ∧ numerical64 (x.sub y) = 0 := by
  have hF := (binary64_sub_finite_error x y hx hy
    (by rw [hx0, hy0, sub_self, abs_zero]; exact q_zero_le_4096)).1
  have hR := binary64_sub_roundNearestEven x y hx hy hF
  rw [hx0, hy0, Rat.cast_zero, sub_self, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩

theorem b64_div_zero_l (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) (hyNe : numerical64 y ≠ 0) :
    (x.div y).Finite ∧ numerical64 (x.div y) = 0 := by
  have hF := (binary64_div_finite_error x y hx hy hyNe
    (by rw [hx0, zero_div, abs_zero]; exact q_zero_le_4096)).1
  have hR := binary64_div_roundNearestEven x y hx hy hyNe hF
  rw [hx0, Rat.cast_zero, zero_div, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩

theorem narrow_zero_of_num64 (y : Binary64) (hy : y.Finite) (hy0 : numerical64 y = 0) :
    (Conversion.narrow y).Finite ∧ numerical32 (Conversion.narrow y) = 0 := by
  have hF := narrow_finite_of_abs_lt y hy (by rw [hy0, Rat.cast_zero]; exact narrow_lim_0)
  have hR := narrow_roundNearestEven y hy hF
  rw [hy0, Rat.cast_zero, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩

theorem narrow_error_of_abs_le (y : Binary64) (hy : y.Finite) (hB : |numerical64 y| ≤ 16) :
    (Conversion.narrow y).Finite ∧
      |numerical32 (Conversion.narrow y) - numerical64 y| ≤ 1 / 1048576 := by
  have hBR16 : |(numerical64 y : ℝ)| ≤ (16 : ℝ) := by
    rw [← Rat.cast_abs]; exact Rat.cast_le.mpr hB
  have hBR : |(numerical64 y : ℝ)| ≤ (2 : ℝ) ^ (4 : Int) := by
    rw [show (2 : ℝ) ^ (4 : Int) = 16 by norm_num]; exact hBR16
  have hF : (Conversion.narrow y).Finite :=
    narrow_finite_of_abs_lt y hy (lt_of_le_of_lt hBR16 narrow_lim_16)
  have hR := narrow_roundNearestEven y hy hF
  have hHalf := roundNearestEven_half_ulp Format.binary32 (numerical64 y : ℝ)
  have hU := ulp_mono Format.binary32 (abs_nonneg _) hBR
  rw [ulp_abs, ulp_bin32_pow4] at hU
  have hErrR : |((numerical32 (Conversion.narrow y) - numerical64 y : ℚ) : ℝ)| ≤
      ((1 / 1048576 : ℚ) : ℝ) := by
    rw [Rat.cast_sub, hR]
    exact le_trans hHalf (le_trans (div_le_div_of_nonneg_right hU zero_le_two) r_sf_consts.2.1)
  exact ⟨hF, Rat.cast_le.mp (by rw [← Rat.cast_abs] at hErrR; exact hErrR)⟩

theorem narrow_error_of_abs_le_30 (x : Binary64) (hF : x.Finite)
    (hB : |numerical64 x| ≤ 30) :
    (Conversion.narrow x).Finite ∧
      |numerical32 (Conversion.narrow x) - numerical64 x| ≤ 1 / 500000 := by
  have hBR30 : |(numerical64 x : ℝ)| ≤ (30 : ℝ) := by
    rw [← Rat.cast_abs]; exact Rat.cast_le.mpr hB
  have hNF : (Conversion.narrow x).Finite :=
    narrow_finite_of_abs_lt x hF (lt_of_le_of_lt hBR30 narrow_lim_30)
  have hNR := narrow_roundNearestEven x hF hNF
  have h30 : (30 : ℝ) ≤ (2 : ℝ) ^ (5 : Int) := by norm_num
  have hUlp := ulp_mono Format.binary32 (abs_nonneg _) (le_trans hBR30 h30)
  rw [ulp_abs, ulp_bin32_pow5] at hUlp
  have hHalf := roundNearestEven_half_ulp Format.binary32 (numerical64 x : ℝ)
  have hErrR : |((numerical32 (Conversion.narrow x) - numerical64 x : ℚ) : ℝ)| ≤
      ((1 / 500000 : ℚ) : ℝ) := by
    rw [Rat.cast_sub, hNR]
    exact le_trans hHalf
      (le_trans (div_le_div_of_nonneg_right hUlp zero_le_two) r_sf_consts.2.2.1)
  exact ⟨hNF, Rat.cast_le.mp (by rw [← Rat.cast_abs] at hErrR; exact hErrR)⟩

theorem b64_finite_not_nan (x : Binary64) (h : x.Finite) : x.isNaN = false := by
  change decide (x.magnitude > 0x7ff0000000000000) = false
  rw [decide_eq_false_iff_not]
  exact Nat.not_lt_of_ge (Nat.le_of_lt h)

theorem foldl_scalar_allFalse {maxScalars : Nat} (scalarBuckets : Nat)
    (hPos : 0 < scalarBuckets) (scalars : Vector UnitScalar maxScalars)
    (items : List (Fin maxScalars))
    (acc : Vector Binary64 scalarBuckets × Vector Binary64 scalarBuckets) :
    items.foldl
      (fun a idx =>
        if (Vector.replicate maxScalars false).get idx = true then
          let b : Fin scalarBuckets := ⟨idx.val % scalarBuckets, Nat.mod_lt _ hPos⟩
          let valSum := (a.1.get b).add (Conversion.widen (scalars.get idx).value)
          let maskSum := (a.2.get b).add PortableTrig.one64
          (a.1.set b.val valSum b.isLt, a.2.set b.val maskSum b.isLt)
        else a) acc = acc := by
  induction items generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    rw [List.foldl_cons]
    have hF : (Vector.replicate maxScalars false).get x = false := by
      change (Vector.replicate maxScalars false)[x.val]'x.isLt = false
      exact Vector.getElem_replicate x.isLt
    rw [hF]
    exact ih acc

theorem narrowTanh64_zero_eq :
    narrowTanh64 PortableTrig.zero64 = zeroLatent := by decide

theorem encodeObs_empty_zero {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (i : Fin cfg.obsDim) :
    (encodeObs cfg (emptyObs maxTokens maxScalars)).get i = zeroLatent := by
  have hSc : accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos
      (emptyObs maxTokens maxScalars).scalars (emptyObs maxTokens maxScalars).scalarMask =
      (Vector.replicate cfg.scalarBuckets PortableTrig.zero64,
        Vector.replicate cfg.scalarBuckets PortableTrig.zero64) := by
    unfold accumScalarsVal emptyObs
    exact foldl_scalar_allFalse cfg.scalarBuckets cfg.scalarBucketsPos _ _ _
  have hTok : accumTokensVal cfg.tokenBuckets cfg.tokenBucketsPos
      (emptyObs maxTokens maxScalars).tokens =
      Vector.replicate cfg.tokenBuckets PortableTrig.zero64 := rfl
  by_cases hT : i.val < cfg.tokenBuckets
  · have hEq : i = ⟨i.val, by unfold AgentConfig.obsDim; omega⟩ := rfl
    have h1 := encodeObs_get_token cfg (emptyObs maxTokens maxScalars) ⟨i.val, hT⟩
    rw [hTok] at h1
    have hRep : (Vector.replicate cfg.tokenBuckets PortableTrig.zero64).get ⟨i.val, hT⟩ =
        PortableTrig.zero64 := Vector.getElem_replicate hT
    rw [hRep, narrowTanh64_zero_eq] at h1
    exact h1
  · by_cases hV : i.val < cfg.tokenBuckets + cfg.scalarBuckets
    · have hj : i.val - cfg.tokenBuckets < cfg.scalarBuckets := by omega
      have h1 := encodeObs_get_scalarVal cfg (emptyObs maxTokens maxScalars)
        ⟨i.val - cfg.tokenBuckets, hj⟩
      have hIdx : (⟨cfg.tokenBuckets + (i.val - cfg.tokenBuckets),
          by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = i := by
        ext; dsimp only; omega
      rw [hIdx, hSc] at h1
      have hRep : (Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get
          ⟨i.val - cfg.tokenBuckets, hj⟩ = PortableTrig.zero64 := Vector.getElem_replicate hj
      rw [hRep, narrowTanh64_zero_eq] at h1
      exact h1
    · have hLt := i.isLt; unfold AgentConfig.obsDim at hLt
      have hj : i.val - (cfg.tokenBuckets + cfg.scalarBuckets) < cfg.scalarBuckets := by omega
      have h1 := encodeObs_get_scalarMask cfg (emptyObs maxTokens maxScalars)
        ⟨i.val - (cfg.tokenBuckets + cfg.scalarBuckets), hj⟩
      have hIdx : (⟨cfg.tokenBuckets + cfg.scalarBuckets +
          (i.val - (cfg.tokenBuckets + cfg.scalarBuckets)),
          by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = i := by
        ext; dsimp only; omega
      rw [hIdx, hSc] at h1
      have hRep : (Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get
          ⟨i.val - (cfg.tokenBuckets + cfg.scalarBuckets), hj⟩ = PortableTrig.zero64 :=
        Vector.getElem_replicate hj
      rw [hRep, narrowTanh64_zero_eq] at h1
      exact h1

theorem dotProduct64_zero_rhs {d : Nat} (row : Vector Acorn.DiagonalRtu.Finite32 d)
    (x : Vector Binary32 d) (hx : ∀ j : Fin d, (x.get j).Finite ∧ numerical32 (x.get j) = 0) :
    (Acorn.DiagonalRtu.dotProduct64 row x).Finite ∧
      numerical64 (Acorn.DiagonalRtu.dotProduct64 row x) = 0 := by
  rw [Acorn.DiagonalRtu.dotProduct64_def]
  have hFold : ∀ (items : List (Fin d)) (acc : Binary64), acc.Finite → numerical64 acc = 0 →
      let out := items.foldl
        (fun a j => a.add ((Conversion.widen (row.get j).value).mul (Conversion.widen (x.get j))))
        acc
      out.Finite ∧ numerical64 out = 0 := by
    intro items; induction items with
    | nil => intro acc hF h0; exact ⟨hF, h0⟩
    | cons j rest ih =>
      intro acc hF h0
      rw [List.foldl_cons]
      have hM := b64_mul_zero_r _ _ (Conversion.widen_finite _ (row.get j).finite)
        (Conversion.widen_finite _ (hx j).1)
        (by rw [numerical_widen_exact _ (hx j).1, (hx j).2])
      have hA := b64_add_zero_l _ _ hF hM.1 h0 (by rw [hM.2, abs_zero]; exact q_nn 4000)
      exact ih _ hA.1 (hA.2.trans hM.2)
  exact hFold (List.finRange d) PortableTrig.zero64 b64_zero_fin b64_zero_num

theorem dot64_zero_rhs {d : Nat} (w : Vector Weight32 d) (x : Vector Binary32 d)
    (hx : ∀ j : Fin d, (x[j]'j.isLt).Finite ∧ numerical32 (x[j]'j.isLt) = 0) :
    (dot64 w x).Finite ∧ numerical64 (dot64 w x) = 0 := by
  unfold dot64
  have hFold : ∀ (items : List (Fin d)) (acc : Binary64), acc.Finite → numerical64 acc = 0 →
      (items.foldl (fun a j => dot64Step a (w.get j) (x.get j)) acc).Finite ∧
      numerical64 (items.foldl (fun a j => dot64Step a (w.get j) (x.get j)) acc) = 0 := by
    intro items; induction items with
    | nil => intro acc hF h0; exact ⟨hF, h0⟩
    | cons j rest ih =>
      intro acc hF h0
      rw [List.foldl_cons]
      unfold dot64Step
      by_cases hMag : (w.get j).value.magnitudeEq 0 = true
      · simp only [hMag, ↓reduceIte]; exact ih acc hF h0
      · simp only [Bool.eq_false_iff.mpr hMag, Bool.false_eq_true, ↓reduceIte]
        have hM := b64_mul_zero_r _ _ (Conversion.widen_finite _ (w.get j).legal.1)
          (Conversion.widen_finite _ (hx j).1)
          (by rw [numerical_widen_exact _ (hx j).1]; exact (hx j).2)
        have hA := b64_add_zero_l _ _ hF hM.1 h0 (by rw [hM.2, abs_zero]; exact q_nn 4000)
        exact ih _ hA.1 (hA.2.trans hM.2)
  exact hFold (List.finRange d) CompactTrunk.zero64 b64_zero_fin b64_zero_num

theorem signedBandWord32_abs_bounds (baseBits : UInt32) (word : UInt64)
    (hBase : baseBits.toNat + 0x7fff80 < 0x7f800000) :
    let w := signedBandWord32 baseBits word
    w.Finite ∧
      numerical32 ⟨baseBits⟩ ≤ |numerical32 w| ∧
      |numerical32 w| ≤ numerical32 ⟨baseBits + 0x7fff80⟩ := by
  have hM := signedBandWord32_magnitude baseBits word (by omega)
  set w := signedBandWord32 baseBits word
  have hWFin : w.Finite := by unfold Binary32.Finite; omega
  set a : Binary32 := ⟨w.bits &&& 0x7fffffff⟩
  have hIdem : (w.bits &&& 0x7fffffff) &&& 0x7fffffff = w.bits &&& 0x7fffffff := by
    apply UInt32.eq_of_toBitVec_eq; ext i; simp [BitVec.getElem_and]
  have hAFin : a.Finite := by
    unfold Binary32.Finite Binary32.magnitude
    change ((w.bits &&& 0x7fffffff) &&& 0x7fffffff).toNat < 0x7f800000
    rw [hIdem]; exact hWFin
  have hAMag : a.magnitude = w.magnitude := by
    unfold Binary32.magnitude
    change ((w.bits &&& 0x7fffffff) &&& 0x7fffffff).toNat = (w.bits &&& 0x7fffffff).toNat
    rw [hIdem]
  have hANeg : a.negative = false := by
    unfold Binary32.negative
    have hZ : (w.bits &&& 0x7fffffff) &&& (0x80000000 : UInt32) = 0 := by
      rw [UInt32.and_assoc, show (0x7fffffff : UInt32) &&& 0x80000000 = 0 by decide,
        UInt32.and_zero]
    change ((w.bits &&& 0x7fffffff) &&& 0x80000000 != 0) = false
    rw [hZ]; rfl
  have hAVal : numerical32 a = |numerical32 w| := by
    have hANonneg : 0 ≤ numerical32 a := by
      have hKey0 : Binary32.zero.key ≤ a.key := by
        have hZ : Binary32.zero.key = 0 := by decide
        rw [hZ, Binary32.key_eq_negative, hANeg]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Int.natCast_nonneg _
      have hO := (numerical32_order .zero a (by decide) hAFin).mpr hKey0
      rwa [binary32_zero_numerical] at hO
    have hAbsEq : |numerical32 a| = |numerical32 w| := by
      rw [numerical32_fieldUnits a hAFin, numerical32_fieldUnits w hWFin, hAMag]
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have hS : ∀ s : Sign, |signCoefficient s| = 1 := fun s => by
        cases s <;> norm_num [signCoefficient]
      rw [hS, hS]
    rw [← abs_of_nonneg hANonneg, hAbsEq]
  have hMask31 : (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 := by decide
  have hC32 : (0x7fff80 : UInt32).toNat = 0x7fff80 := by decide
  have hAdd32 : (baseBits + 0x7fff80).toNat = baseBits.toNat + 0x7fff80 := by
    rw [UInt32.toNat_add, hC32]; exact Nat.mod_eq_of_lt (by omega)
  have hLoFin : (⟨baseBits⟩ : Binary32).Finite := by
    unfold Binary32.Finite Binary32.magnitude; dsimp only
    rw [UInt32.toNat_and, hMask31, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  have hHiFin : (⟨baseBits + 0x7fff80⟩ : Binary32).Finite := by
    unfold Binary32.Finite Binary32.magnitude; dsimp only
    rw [UInt32.toNat_and, hAdd32, hMask31, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hNonnegKey : ∀ u : UInt32, u.toNat < 2 ^ 31 → (⟨u⟩ : Binary32).key = u.toNat := by
    intro u hu
    rw [Binary32.key_eq_negative]
    have hNeg : (⟨u⟩ : Binary32).negative = false := by
      have hNot : ¬ (⟨u⟩ : Binary32).Negative := by
        unfold Binary32.Negative; dsimp only; omega
      exact Bool.eq_false_iff.mpr (fun h => hNot ((Binary32.negative_iff ⟨u⟩).mp h))
    rw [hNeg]; simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Binary32.magnitude; dsimp only
    rw [UInt32.toNat_and, hMask31, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hu]
  have hLoKey : (⟨baseBits⟩ : Binary32).key = baseBits.toNat := hNonnegKey baseBits (by omega)
  have hHiKey : (⟨baseBits + 0x7fff80⟩ : Binary32).key = baseBits.toNat + 0x7fff80 := by
    rw [hNonnegKey (baseBits + 0x7fff80) (by rw [hAdd32]; omega), hAdd32]; push_cast; rfl
  have hAKey : a.key = w.magnitude := by
    rw [Binary32.key_eq_negative, hANeg, hAMag]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨hWFin, ?_, ?_⟩
  · rw [← hAVal]; exact (numerical32_order ⟨baseBits⟩ a hLoFin hAFin).mpr (by omega)
  · rw [← hAVal]
    exact (numerical32_order a ⟨baseBits + 0x7fff80⟩ hAFin hHiFin).mpr (by omega)

private theorem rtuWeightBase_num : numerical32 ⟨rtuWeightBaseBits⟩ = 1 / 2 :=
  q_sf_pows.2.2.2.2.2.2.2.1

private theorem rtuWeightMax_le : numerical32 ⟨rtuWeightBaseBits + 0x7fff80⟩ ≤ 1 := by
  have h := (numerical32_order ⟨rtuWeightBaseBits + 0x7fff80⟩ Binary32.one
    (by decide) binary32_one_finite).mpr (by decide)
  rwa [binary32_one_numerical] at h

theorem v2NonZeroRtuWeight_bounds (w : UInt64) :
    (1 / 2 : ℚ) ≤ |numerical32 (v2NonZeroRtuWeight w).value| ∧
      |numerical32 (v2NonZeroRtuWeight w).value| ≤ 1 := by
  have h := signedBandWord32_abs_bounds rtuWeightBaseBits w (by decide)
  exact ⟨by dsimp only [v2NonZeroRtuWeight]; rw [← rtuWeightBase_num]; exact h.2.1,
    by dsimp only [v2NonZeroRtuWeight]; exact le_trans h.2.2 rtuWeightMax_le⟩

theorem v2DiagTrunkWeight_abs (w : UInt64) :
    |numerical32 (v2DiagTrunkWeight w).value| = 1 := by
  unfold v2DiagTrunkWeight
  cases ((w &&& 1) == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [show Binary32.one.negate = unitSigned.lower by decide, unitSigned_lower_num, abs_neg,
      abs_one]
  · rw [binary32_one_numerical, abs_one]

private theorem trunkOffDiagInMax_le :
    numerical32 ⟨trunkOffDiagInBaseBits + 0x7fff80⟩ ≤ 1 / 1024 := by
  have hHi := (numerical32_order ⟨trunkOffDiagInBaseBits + 0x7fff80⟩ ⟨0x3a800000⟩
    (by decide) (by decide)).mpr (by decide)
  rwa [show numerical32 ⟨0x3a800000⟩ = 1 / 1024 from q_sf_pows.2.2.2.2.2.2.2.2.1] at hHi

theorem v2OffDiagInWeight_abs (w : UInt64) :
    |numerical32 (v2OffDiagInWeight w).value| ≤ 1 / 1024 :=
  le_trans (signedBandWord32_abs_bounds trunkOffDiagInBaseBits w (by decide)).2.2
    trunkOffDiagInMax_le

private theorem trunkOffDiagOutMax_le :
    numerical32 ⟨trunkOffDiagOutBaseBits + 0x7fff80⟩ ≤ 1 / 8192 := by
  have hHi := (numerical32_order ⟨trunkOffDiagOutBaseBits + 0x7fff80⟩ ⟨0x39000000⟩
    (by decide) (by decide)).mpr (by decide)
  rwa [show numerical32 ⟨0x39000000⟩ = 1 / 8192 from q_sf_pows.2.2.2.2.2.2.2.2.2.1] at hHi

theorem v2OffDiagOutWeight_abs (w : UInt64) :
    |numerical32 (v2OffDiagOutWeight w).value| ≤ 1 / 8192 :=
  le_trans (signedBandWord32_abs_bounds trunkOffDiagOutBaseBits w (by decide)).2.2
    trunkOffDiagOutMax_le

theorem u64_or_shift_mask (a b : UInt64) :
    (((a ||| b) >>> 52) &&& (0x7ff : UInt64)) =
      ((a >>> 52) &&& (0x7ff : UInt64)) ||| ((b >>> 52) &&& (0x7ff : UInt64)) := by
  apply UInt64.eq_of_toBitVec_eq; ext i
  simp [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_ushiftRight,
    Bool.and_or_distrib_right]

theorem u64_and_or_distrib (a b mask : UInt64) :
    ((a ||| b) &&& mask) = (a &&& mask) ||| (b &&& mask) := by
  apply UInt64.eq_of_toBitVec_eq; ext i
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or,
    Bool.and_or_distrib_right]

private theorem q_pow2_52_1021 :
    (2 : ℚ) ^ (52 : Nat) * ((2 : ℚ) ^ (1021 : Nat) * (2 : ℚ) ^ (-1074 : Int)) = 1 / 2 ∧
    (2 : ℚ) ^ (53 : Nat) * ((2 : ℚ) ^ (1021 : Nat) * (2 : ℚ) ^ (-1074 : Int)) = 1 := by
  have h2 : (2 : ℚ) ≠ 0 := by decide
  refine ⟨?_, ?_⟩
  · rw [← zpow_natCast (2 : ℚ) 52, ← zpow_natCast (2 : ℚ) 1021, ← zpow_add₀ h2, ← zpow_add₀ h2]
    norm_num
  · rw [← zpow_natCast (2 : ℚ) 53, ← zpow_natCast (2 : ℚ) 1021, ← zpow_add₀ h2, ← zpow_add₀ h2]
    norm_num

theorem tokenContribution64_bounds (word : Features.SensorWord) :
    let c := tokenContribution64 word
    c.Finite ∧ (1 / 2 : ℚ) ≤ |numerical64 c| ∧ |numerical64 c| ≤ 1 := by
  dsimp only; set c := tokenContribution64 word
  have hBit : tokenHash word &&& (1 : UInt64) = 0 ∨ tokenHash word &&& (1 : UInt64) = 1 := by
    have hLt : (tokenHash word &&& (1 : UInt64)).toNat < 2 := by
      rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    rcases (by omega : (tokenHash word &&& (1 : UInt64)).toNat = 0 ∨
        (tokenHash word &&& (1 : UInt64)).toNat = 1) with hZ | hO
    · exact Or.inl (UInt64.toNat_inj.mp hZ)
    · exact Or.inr (UInt64.toNat_inj.mp hO)
  have hLvl52 : (((tokenHash word >>> 1) &&& (0xff : UInt64)) <<< 44).toNat < 2 ^ 52 := by
    have hK : ((tokenHash word >>> 1) &&& (0xff : UInt64)).toNat ≤ 255 := by
      rw [UInt64.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
    rw [UInt64.toNat_shiftLeft, show (44 : UInt64).toNat % 64 = 44 by decide,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hExp : ((c.bits >>> 52) &&& 0x7ff).toNat = 1022 := by
    dsimp only [c, tokenContribution64]
    rw [u64_or_shift_mask, u64_or_shift_mask]
    have hS : ((((tokenHash word &&& (1 : UInt64)) <<< 63) >>> 52) &&& (0x7ff : UInt64)) = 0 := by
      rcases hBit with hC | hC <;> rw [hC] <;> decide
    have hZ : (((tokenHash word >>> 1) &&& (0xff : UInt64)) <<< 44) >>> 52 = 0 :=
      UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_shiftRight, show (52 : UInt64).toNat % 64 = 52 by decide,
          Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hLvl52)
    rw [hS, hZ]; decide
  have hFin : c.Finite := by
    unfold Binary64.Finite Binary64.magnitude
    have hS0 : (((tokenHash word &&& (1 : UInt64)) <<< 63) &&& (0x7fffffffffffffff : UInt64)) = 0 :=
      by rcases hBit with hC | hC <;> rw [hC] <;> decide
    have hB : c.bits &&& (0x7fffffffffffffff : UInt64) =
        (0x3fe0000000000000 : UInt64) |||
          ((((tokenHash word >>> 1) &&& (0xff : UInt64)) <<< 44) &&&
            (0x7fffffffffffffff : UInt64)) := by
      dsimp only [c, tokenContribution64]; rw [u64_and_or_distrib, u64_and_or_distrib, hS0,
        show (0x3fe0000000000000 : UInt64) &&& (0x7fffffffffffffff : UInt64) =
          0x3fe0000000000000 by decide, UInt64.zero_or]
    have hLvl : ((((tokenHash word >>> 1) &&& (0xff : UInt64)) <<< 44) &&&
        (0x7fffffffffffffff : UInt64)).toNat < 2 ^ 62 := by
      rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
    rw [hB, UInt64.toNat_or]
    have := Nat.or_lt_two_pow (n := 62)
      (show (0x3fe0000000000000 : UInt64).toNat < 2 ^ 62 by decide) hLvl
    omega
  have hAbs : |numerical64 c| =
      (Conversion.magnitudeUnits64 c : ℚ) * (2 : ℚ) ^ (-1074 : Int) := by
    have hMagNN : |(Conversion.magnitudeUnits64 c : ℚ)| = (Conversion.magnitudeUnits64 c : ℚ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [numerical64_units c hFin, abs_mul, abs_mul,
      abs_of_pos (zpow_pos (zero_lt_two (α := ℚ)) (-1074 : Int)), hMagNN]
    cases UnpackedFloat.Sign.ofBitVec
      (UnpackedFloat.unpackSign (spec := Format.binary64) c.bits.toBitVec)
    · rw [signCoefficient, abs_neg, abs_one, one_mul]
    · rw [signCoefficient, abs_one, one_mul]
  have hU : Conversion.magnitudeUnits64 c =
      (2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat) * 2 ^ 1021 := by
    rw [Conversion.fields64_units]; dsimp only
    rw [ite_eq_right (by omega : ((c.bits >>> 52) &&& 0x7ff).toNat ≠ 0)]
    exact congrArg (fun k => (2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat) * 2 ^ k) (by omega)
  have hFr := Conversion.fraction64_bound c.bits
  have hPowPos : (0 : ℚ) < (2 : ℚ) ^ (1021 : Nat) * (2 : ℚ) ^ (-1074 : Int) :=
    mul_pos (pow_pos zero_lt_two 1021) (zpow_pos zero_lt_two (-1074 : Int))
  refine ⟨hFin, ?_, ?_⟩
  · rw [hAbs, hU, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← q_pow2_52_1021.1]
    have hCast : ((2 ^ 52 : Nat) : ℚ) ≤ ((2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat : Nat) : ℚ) :=
      Nat.cast_le.mpr (Nat.le_add_right _ _)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hCast
    exact mul_le_mul_of_nonneg_right hCast (le_of_lt hPowPos)
  · rw [hAbs, hU, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← q_pow2_52_1021.2]
    have hCast : ((2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat : Nat) : ℚ) ≤ ((2 ^ 53 : Nat) : ℚ) :=
      Nat.cast_le.mpr (by omega)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hCast
    exact mul_le_mul_of_nonneg_right hCast (le_of_lt hPowPos)

theorem dotProduct64_single_nonzero {d : Nat} (row : Vector Acorn.DiagonalRtu.Finite32 d)
    (x : Vector Binary32 d) (b : Fin d)
    (hxB : (x.get b).Finite ∧ |numerical32 (x.get b)| ≤ 1)
    (hRowB : |numerical32 (row.get b).value| ≤ 1)
    (hxZ : ∀ j : Fin d, j ≠ b → x.get j = Binary32.zero) :
    let prod := (Conversion.widen (row.get b).value).mul (Conversion.widen (x.get b))
    (Acorn.DiagonalRtu.dotProduct64 row x).Finite ∧ prod.Finite ∧
      numerical64 (Acorn.DiagonalRtu.dotProduct64 row x) = numerical64 prod := by
  let term : Fin d → Binary64 := fun j =>
    (Conversion.widen (row.get j).value).mul (Conversion.widen (x.get j))
  have hProdF : (term b).Finite ∧ |numerical64 (term b)| ≤ 2 := by
    have hW1 := Conversion.widen_finite _ (row.get b).finite
    have hW2 := Conversion.widen_finite _ hxB.1
    have hProdLe : |numerical32 (row.get b).value * numerical32 (x.get b)| ≤ 1 := by
      rw [abs_mul]
      exact le_trans (mul_le_mul hRowB hxB.2 (abs_nonneg _) zero_le_one) (by rw [mul_one])
    have hM := binary64_mul_finite_error _ _ hW1 hW2 (by
      rw [numerical_widen_exact _ (row.get b).finite, numerical_widen_exact _ hxB.1]
      exact le_trans hProdLe q_one_le_4096)
    have hM2 := hM.2
    rw [numerical_widen_exact _ (row.get b).finite, numerical_widen_exact _ hxB.1] at hM2
    exact ⟨hM.1, le_trans (q_abs_le_of_sub hM2 hProdLe) q_sf_misc.2.2.2.2.2.2.2.2.1⟩
  have hWZeroF : (Conversion.widen Binary32.zero).Finite :=
    Conversion.widen_finite _ binary32_zero_finite
  have hWZeroN : numerical64 (Conversion.widen Binary32.zero) = 0 := by
    rw [numerical_widen_exact _ binary32_zero_finite]; exact binary32_zero_numerical
  have hZeroTerm : ∀ j : Fin d, j ≠ b → (term j).Finite ∧ numerical64 (term j) = 0 :=
    fun j hNe => by
    have hxj := hxZ j hNe
    exact b64_mul_zero_r _ _ (Conversion.widen_finite _ (row.get j).finite)
      (by rw [hxj]; exact hWZeroF) (by rw [hxj]; exact hWZeroN)
  have hFoldNotMem : ∀ (items : List (Fin d)) (acc : Binary64),
      b ∉ items → acc.Finite → |numerical64 acc| ≤ 1000 →
      (items.foldl (fun a j => a.add (term j)) acc).Finite ∧
        numerical64 (items.foldl (fun a j => a.add (term j)) acc) = numerical64 acc := by
    intro items; induction items with
    | nil => intro acc _ hF _; exact ⟨hF, rfl⟩
    | cons j rest ih =>
      intro acc hNM hF hB
      rw [List.foldl_cons]
      have hNe : j ≠ b := fun h => hNM (h ▸ List.mem_cons_self)
      have hTj := hZeroTerm j hNe
      have hA := b64_add_zero_r acc (term j) hF hTj.1 hTj.2
        (le_trans hB (q_le_nat 1000 4000 (by decide)))
      have hRec := ih _ (fun hm => hNM (List.mem_cons_of_mem j hm)) hA.1 (by rw [hA.2]; exact hB)
      exact ⟨hRec.1, hRec.2.trans hA.2⟩
  have hFoldMem : ∀ (items : List (Fin d)) (acc : Binary64),
      items.Nodup → b ∈ items → acc.Finite → numerical64 acc = 0 →
      (items.foldl (fun a j => a.add (term j)) acc).Finite ∧
        numerical64 (items.foldl (fun a j => a.add (term j)) acc) = numerical64 (term b) := by
    intro items; induction items with
    | nil => intro _ _ hMem; cases hMem
    | cons j rest ih =>
      intro acc hNd hMem hF h0
      rw [List.nodup_cons] at hNd
      rw [List.foldl_cons]
      by_cases hEq : j = b
      · subst hEq
        have hA := b64_add_zero_l acc (term j) hF hProdF.1 h0
          (le_trans hProdF.2 (q_le_nat 2 4000 (by decide)))
        have hRec := hFoldNotMem rest _ hNd.1 hA.1
          (by rw [hA.2]; exact le_trans hProdF.2 (q_le_nat 2 1000 (by decide)))
        exact ⟨hRec.1, hRec.2.trans hA.2⟩
      · have hTj := hZeroTerm j hEq
        have hA := b64_add_zero_r acc (term j) hF hTj.1 hTj.2
          (by rw [h0, abs_zero]; exact q_nn 4000)
        have hmRest : b ∈ rest := by
          rcases List.mem_cons.mp hMem with rfl | hm
          · exact absurd rfl hEq
          · exact hm
        exact ih _ hNd.2 hmRest hA.1 (hA.2.trans h0)
  rw [Acorn.DiagonalRtu.dotProduct64_def]
  have hRes := hFoldMem (List.finRange d) PortableTrig.zero64
    (List.nodup_finRange d) (List.mem_finRange b) b64_zero_fin b64_zero_num
  exact ⟨hRes.1, hProdF.1, hRes.2⟩

theorem rmsSumSq64_bounds {d : Nat} (hdLe : d ≤ 128) (x : Vector Binary32 d)
    (hx : ∀ j : Fin d,
      (x[j]'j.isLt).Finite ∧ (1 / 30 : ℚ) ≤ |numerical32 (x[j]'j.isLt)| ∧
        |numerical32 (x[j]'j.isLt)| ≤ 3 / 8) :
    (rmsSumSq64 x).Finite ∧ (d : ℚ) * (1 / 950) ≤ numerical64 (rmsSumSq64 x) ∧
      numerical64 (rmsSumSq64 x) ≤ (d : ℚ) * (9 / 64 + 1 / 100000000) := by
  have hFold : ∀ (items : List (Fin d)) (acc : Binary64),
      acc.Finite → 0 ≤ numerical64 acc →
      numerical64 acc + (items.length : ℚ) * (1 / 4) ≤ 50 →
      let out := items.foldl (fun a i => rmsSumSq64Step a (x.get i)) acc
      out.Finite ∧
        numerical64 acc + (items.length : ℚ) * (1 / 950) ≤ numerical64 out ∧
        numerical64 out ≤ numerical64 acc + (items.length : ℚ) * (9 / 64 + 1 / 100000000) := by
    intro items; induction items with
    | nil =>
      intro acc hF _ _
      exact ⟨hF, by simp only [List.foldl_nil, List.length_nil, Nat.cast_zero, zero_mul, add_zero,
        le_refl], by simp only [List.foldl_nil, List.length_nil, Nat.cast_zero, zero_mul, add_zero,
        le_refl]⟩
    | cons i rest ih =>
      intro acc hF h0 h50
      rw [List.foldl_cons]
      have hxi : (x.get i).Finite ∧ (1 / 30 : ℚ) ≤ |numerical32 (x.get i)| ∧
          |numerical32 (x.get i)| ≤ 3 / 8 := hx i
      have hAcc50 : numerical64 acc ≤ 50 :=
        le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (q_div_nn 1 4))) h50
      have hW := Conversion.widen_finite _ hxi.1
      have hWN := numerical_widen_exact _ hxi.1
      have hSqValLo : (1 / 900 : ℚ) ≤ numerical32 (x.get i) * numerical32 (x.get i) := by
        have hS := mul_le_mul hxi.2.1 hxi.2.1 (q_div_nn 1 30) (abs_nonneg _)
        rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _), q_sf_misc.1] at hS
        exact hS
      have hSqValHi : numerical32 (x.get i) * numerical32 (x.get i) ≤ 9 / 64 := by
        have hS := mul_le_mul hxi.2.2 hxi.2.2 (abs_nonneg _) (q_div_nn 3 8)
        rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _), q_sf_misc.2.1] at hS
        exact hS
      have hSq := binary64_mul_finite_error _ _ hW hW (by
        rw [hWN, abs_of_nonneg (mul_self_nonneg _)]
        exact le_trans hSqValHi (q_div_le_nat 9 64 65536 (by decide) (by decide)))
      have hSqE := hSq.2; rw [hWN] at hSqE
      have hSqLo : (1 / 900 : ℚ) - 1 / 137438953472 ≤
          numerical64 ((Conversion.widen (x.get i)).mul (Conversion.widen (x.get i))) :=
        le_trans (sub_le_sub_right hSqValLo _) (q_sub_le_of_abs hSqE)
      have hSqHi : numerical64 ((Conversion.widen (x.get i)).mul (Conversion.widen (x.get i))) ≤
          9 / 64 + 1 / 137438953472 :=
        le_trans (q_add_le_of_abs hSqE) (add_le_add hSqValHi le_rfl)
      have hSqNN : 0 ≤
          numerical64 ((Conversion.widen (x.get i)).mul (Conversion.widen (x.get i))) :=
        le_trans q_sf_bounds1.2.2.1 hSqLo
      have hA := binary64_add_finite_error acc _ hF hSq.1 (by
        rw [abs_of_nonneg (add_nonneg h0 hSqNN)]
        exact le_trans (add_le_add hAcc50 hSqHi) q_sf_bounds1.2.2.2.1)
      have hALo : numerical64 acc + 1 / 950 ≤ numerical64 (rmsSumSq64Step acc (x.get i)) := by
        have h1 := le_trans (sub_le_sub_right (add_le_add le_rfl hSqLo) _) (q_sub_le_of_abs hA.2)
        rw [add_sub_assoc] at h1
        exact le_trans (add_le_add le_rfl q_sf_bounds1.1) h1
      have hAHi : numerical64 (rmsSumSq64Step acc (x.get i)) ≤
          numerical64 acc + (9 / 64 + 1 / 100000000) := by
        have h1 := le_trans (q_add_le_of_abs hA.2) (add_le_add (add_le_add le_rfl hSqHi) le_rfl)
        rw [add_assoc] at h1
        exact le_trans h1 (add_le_add le_rfl q_sf_bounds1.2.1)
      have hAF : (rmsSumSq64Step acc (x.get i)).Finite := hA.1
      have hLen : ((i :: rest).length : ℚ) = (rest.length : ℚ) + 1 := by
        rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      have hRec := ih (rmsSumSq64Step acc (x.get i)) hAF
        (le_trans (add_nonneg h0 (q_div_nn 1 950)) hALo) (by
          rw [hLen, add_mul, one_mul, ← add_assoc] at h50
          have h1 := add_le_add (le_trans hAHi (add_le_add le_rfl q_sf_bounds1.2.2.2.2.1))
            (le_refl ((rest.length : ℚ) * (1 / 4)))
          rw [add_right_comm] at h1
          exact le_trans h1 h50)
      refine ⟨hRec.1, ?_, ?_⟩
      · rw [hLen, add_mul, one_mul, ← add_assoc, add_right_comm]
        exact le_trans (add_le_add hALo le_rfl) hRec.2.1
      · rw [hLen, add_mul, one_mul, ← add_assoc, add_right_comm]
        exact le_trans hRec.2.2 (add_le_add hAHi le_rfl)
  have hdQ : (d : ℚ) ≤ 128 := Nat.cast_le.mpr hdLe
  have h0 := hFold (List.finRange d) CompactTrunk.zero64 compactZero64_fin
    (by rw [compactZero64_num])
    (by
      rw [List.length_finRange, compactZero64_num, zero_add]
      exact le_trans (mul_le_mul_of_nonneg_right hdQ (q_div_nn 1 4))
        q_sf_bounds1.2.2.2.2.2.1)
  rw [List.length_finRange, compactZero64_num, zero_add, zero_add] at h0
  exact h0

theorem rmsNorm_from_denom_bounds {d : Nat} (hdPos : 0 < d) (eps : RmsEps32)
    (x : Vector Binary32 d) (denom : Binary64) (hDenEq : rmsDenom64 x hdPos eps = denom)
    (hDenF : denom.Finite) (hDenLo : (1 / 33 : ℚ) ≤ numerical64 denom)
    (hDenHi : numerical64 denom ≤ 6 / 5)
    (hx : ∀ j : Fin d,
      (x[j]'j.isLt).Finite ∧ (1 / 30 : ℚ) ≤ |numerical32 (x[j]'j.isLt)| ∧
        |numerical32 (x[j]'j.isLt)| ≤ 3 / 8)
    (hRatio : ∀ j : Fin d,
      |numerical32 (x[j]'j.isLt)| ≤ (37 / 10 : ℚ) * |numerical32 (x.get ⟨0, hdPos⟩)|) :
    let xN := rmsNorm x hdPos eps
    (∀ j : Fin d, (xN[j]'j.isLt).Finite ∧ |numerical32 (xN[j]'j.isLt)| ≤ 15) ∧
    (1 / 40 : ℚ) ≤ |numerical32 (xN.get ⟨0, hdPos⟩)| ∧
    (∀ j : Fin d,
      |numerical32 (xN[j]'j.isLt)| ≤ (38 / 10 : ℚ) * |numerical32 (xN.get ⟨0, hdPos⟩)|) := by
  have hDenPos : 0 < numerical64 denom :=
    lt_of_lt_of_le (q_div_pos 1 33 (by decide) (by decide)) hDenLo
  have hCoord : ∀ j : Fin d,
      ((rmsNorm x hdPos eps).get j).Finite ∧
      |numerical32 ((rmsNorm x hdPos eps).get j) - numerical32 (x.get j) / numerical64 denom| ≤
        1 / 500000 := fun j => by
    have hxj : (x.get j).Finite ∧ (1 / 30 : ℚ) ≤ |numerical32 (x.get j)| ∧
        |numerical32 (x.get j)| ≤ 3 / 8 := hx j
    have hGet : (rmsNorm x hdPos eps).get j =
        Conversion.narrow ((Conversion.widen (x.get j)).div denom) := by
      unfold rmsNorm
      rw [vec_get_ofFn, hDenEq]; rfl
    rw [hGet]
    have hWj := Conversion.widen_finite _ hxj.1
    have hWNj := numerical_widen_exact _ hxj.1
    have hQ : |numerical32 (x.get j)| / numerical64 denom ≤ 13 := by
      rw [div_le_iff₀ hDenPos]
      exact le_trans hxj.2.2
        (le_trans q_sf_misc.2.2.2.1 (mul_le_mul_of_nonneg_left hDenLo (q_nn 13)))
    have hDiv := binary64_div_finite_error (Conversion.widen (x.get j)) denom hWj hDenF
      (ne_of_gt hDenPos) (by
        rw [hWNj, abs_div, abs_of_pos hDenPos]
        exact le_trans hQ (q_le_nat 13 4096 (by decide)))
    have hDiv2 := hDiv.2; rw [hWNj] at hDiv2
    have hDivB : |numerical64 ((Conversion.widen (x.get j)).div denom)| ≤ 15 := by
      have h1 := q_abs_le_of_sub hDiv2
        (show |numerical32 (x.get j) / numerical64 denom| ≤ 13 by
          rw [abs_div, abs_of_pos hDenPos]; exact hQ)
      exact le_trans h1 q_sf_bounds1.2.2.2.2.2.2.1
    have hN := narrow_error_of_abs_le _ hDiv.1 (le_trans hDivB (q_le_nat 15 16 (by decide)))
    exact ⟨hN.1, le_trans (q_tri2 hN.2 hDiv2) q_sf_bounds1.2.2.2.2.2.2.2.1⟩
  have h0Lo : (1 / 40 : ℚ) ≤ |numerical32 ((rmsNorm x hdPos eps).get ⟨0, hdPos⟩)| := by
    have hC0 := (hCoord ⟨0, hdPos⟩).2
    have hQ : (1 / 36 : ℚ) ≤ |numerical32 (x.get ⟨0, hdPos⟩)| / numerical64 denom := by
      rw [le_div_iff₀ hDenPos]
      have h0 : (1 / 30 : ℚ) ≤ |numerical32 (x.get ⟨0, hdPos⟩)| := (hx ⟨0, hdPos⟩).2.1
      exact le_trans (mul_le_mul_of_nonneg_left hDenHi (q_div_nn 1 36))
        (by rw [q_sf_misc.2.2.2.2.1]; exact h0)
    have h1 := q_abs_ge_of_sub hC0
      (show (1 / 36 : ℚ) ≤ |numerical32 (x.get ⟨0, hdPos⟩) / numerical64 denom| by
        rw [abs_div, abs_of_pos hDenPos]; exact hQ)
    exact le_trans q_sf_bounds1.2.2.2.2.2.2.2.2.1 h1
  refine ⟨fun j => ⟨(hCoord j).1, ?_⟩, h0Lo, fun j => ?_⟩
  · have hxj : |numerical32 (x.get j)| ≤ 3 / 8 := (hx j).2.2
    have hQ : |numerical32 (x.get j)| / numerical64 denom ≤ 13 := by
      rw [div_le_iff₀ hDenPos]
      exact le_trans hxj (le_trans q_sf_misc.2.2.2.1 (mul_le_mul_of_nonneg_left hDenLo (q_nn 13)))
    have h1 := q_abs_le_of_sub (hCoord j).2
      (show |numerical32 (x.get j) / numerical64 denom| ≤ 13 by
        rw [abs_div, abs_of_pos hDenPos]; exact hQ)
    exact le_trans h1 q_sf_bounds1.2.2.2.2.2.2.2.2.2.1
  · have hC0 := (hCoord ⟨0, hdPos⟩).2
    have hCj := (hCoord j).2
    have hTj : |numerical32 ((rmsNorm x hdPos eps).get j)| ≤
        |numerical32 (x.get j)| / numerical64 denom + 1 / 500000 := by
      have h1 := sub_le_iff_le_add.mp (le_trans (abs_sub_abs_le_abs_sub
        (numerical32 ((rmsNorm x hdPos eps).get j))
        (numerical32 (x.get j) / numerical64 denom)) hCj)
      rw [abs_div, abs_of_pos hDenPos, add_comm] at h1; exact h1
    have hT0 : |numerical32 (x.get ⟨0, hdPos⟩)| / numerical64 denom ≤
        |numerical32 ((rmsNorm x hdPos eps).get ⟨0, hdPos⟩)| + 1 / 500000 := by
      have h1 := abs_sub_abs_le_abs_sub (numerical32 (x.get ⟨0, hdPos⟩) / numerical64 denom)
        (numerical32 ((rmsNorm x hdPos eps).get ⟨0, hdPos⟩))
      rw [abs_sub_comm] at h1
      have h2 := sub_le_iff_le_add.mp (le_trans h1 hC0)
      rw [abs_div, abs_of_pos hDenPos, add_comm] at h2; exact h2
    have hDivR : |numerical32 (x.get j)| / numerical64 denom ≤
        (37 / 10 : ℚ) * (|numerical32 (x.get ⟨0, hdPos⟩)| / numerical64 denom) := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hDenPos]
      exact hRatio j
    change |numerical32 ((rmsNorm x hdPos eps).get j)| ≤ _
    have hStep1 : |numerical32 ((rmsNorm x hdPos eps).get j)| ≤
        (37 / 10 : ℚ) * |numerical32 ((rmsNorm x hdPos eps).get ⟨0, hdPos⟩)| +
          ((37 / 10 : ℚ) * (1 / 500000) + 1 / 500000) := by
      have h1 := le_trans hTj (add_le_add (le_trans hDivR
        (mul_le_mul_of_nonneg_left hT0 (q_div_nn 37 10))) le_rfl)
      rwa [mul_add, add_assoc] at h1
    have hStep2 : (37 / 10 : ℚ) * (1 / 500000) + 1 / 500000 ≤
        (1 / 10 : ℚ) * |numerical32 ((rmsNorm x hdPos eps).get ⟨0, hdPos⟩)| :=
      le_trans q_sf_bounds1.2.2.2.2.2.2.2.2.2.2.1 (mul_le_mul_of_nonneg_left h0Lo (q_div_nn 1 10))
    have hStep3 := le_trans hStep1 (add_le_add le_rfl hStep2)
    rwa [← add_mul, q_sf_bounds1.2.2.2.2.2.2.2.2.2.2.2.1] at hStep3

theorem dot64Step_approx (acc : Binary64) (w : Weight32) (x : Binary32)
    (hAF : acc.Finite) (hAB : |numerical64 acc| ≤ 3000)
    (hWLe : |numerical32 w.value| ≤ 1) (hxF : x.Finite) (hxLe : |numerical32 x| ≤ 20) :
    (dot64Step acc w x).Finite ∧
      |numerical64 (dot64Step acc w x) -
        (numerical64 acc + numerical32 w.value * numerical32 x)| ≤ 1 / 50000000000 := by
  unfold dot64Step
  by_cases hM0 : w.value.magnitudeEq 0 = true
  · simp only [hM0, ↓reduceIte]
    have hW0z : numerical32 w.value = 0 := by
      rw [Binary32.magnitudeEq_exact, beq_iff_eq] at hM0
      have hZ : (0 : UInt32).toNat = 0 := rfl
      rw [numerical32_fieldUnits _ w.legal.1, hM0, hZ, fieldUnits_zero]
      simp only [Nat.cast_zero, mul_zero, zero_mul]
    rw [hW0z, zero_mul, add_zero, sub_self, abs_zero]
    exact ⟨hAF, q_div_nn 1 50000000000⟩
  · simp only [Bool.eq_false_iff.mpr hM0, Bool.false_eq_true, ↓reduceIte]
    have hWW := Conversion.widen_finite _ w.legal.1
    have hWX := Conversion.widen_finite _ hxF
    have hWWN := numerical_widen_exact _ w.legal.1
    have hWXN := numerical_widen_exact _ hxF
    have hProdMag : |numerical32 w.value * numerical32 x| ≤ 20 := by
      rw [abs_mul]
      exact le_trans (mul_le_mul hWLe hxLe (abs_nonneg _) zero_le_one) (by rw [one_mul])
    have hMul := binary64_mul_finite_error _ _ hWW hWX (by
      rw [hWWN, hWXN]; exact le_trans hProdMag (q_le_nat 20 4096 (by decide)))
    set prod := (Conversion.widen w.value).mul (Conversion.widen x)
    have hMul2 : |numerical64 prod - numerical32 w.value * numerical32 x| ≤ 1 / 137438953472 := by
      have h2 := hMul.2; rwa [hWWN, hWXN] at h2
    have hProdB : |numerical64 prod| ≤ 25 :=
      le_trans (q_abs_le_of_sub hMul2 hProdMag) q_sf_misc.2.2.2.2.2.1
    have hAdd := binary64_add_finite_error acc prod hAF hMul.1
      (le_trans (abs_add_le _ _) (le_trans (add_le_add hAB hProdB) q_sf_misc.2.2.2.2.2.2.1))
    have hMid : |(numerical64 acc + numerical64 prod) -
        (numerical64 acc + numerical32 w.value * numerical32 x)| ≤ 1 / 137438953472 := by
      rw [add_sub_add_left_eq_sub]; exact hMul2
    exact ⟨hAdd.1, le_trans (q_tri2 hAdd.2 hMid) q_sf_bounds1.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem dot64_bounded_of_le {d : Nat} (hdLe : d ≤ 128)
    (w : Vector Weight32 d) (x : Vector Binary32 d)
    (hWLe : ∀ j : Fin d, |numerical32 (w[j]'j.isLt).value| ≤ 1)
    (hxF : ∀ j : Fin d, (x[j]'j.isLt).Finite ∧ |numerical32 (x[j]'j.isLt)| ≤ 15) :
    (dot64 w x).Finite ∧ |numerical64 (dot64 w x)| ≤ 3000 := by
  have hFold : ∀ (items : List (Fin d)) (acc : Binary64),
      acc.Finite → |numerical64 acc| + (items.length : ℚ) * 20 ≤ 3000 →
      (items.foldl (fun a j => dot64Step a (w.get j) (x.get j)) acc).Finite ∧
      |numerical64 (items.foldl (fun a j => dot64Step a (w.get j) (x.get j)) acc)| ≤
        |numerical64 acc| + (items.length : ℚ) * 20 := by
    intro items; induction items with
    | nil =>
      intro acc hF _
      exact ⟨hF, by simp only [List.foldl_nil, List.length_nil, Nat.cast_zero, zero_mul, add_zero,
        le_refl]⟩
    | cons j rest ih =>
      intro acc hF hB
      rw [List.foldl_cons]
      have hxj : (x.get j).Finite ∧ |numerical32 (x.get j)| ≤ 15 := hxF j
      have hAccB : |numerical64 acc| ≤ 3000 :=
        le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (q_nn 20))) hB
      have hSt := dot64Step_approx acc (w.get j) (x.get j) hF hAccB (hWLe j) hxj.1
        (le_trans hxj.2 (q_le_nat 15 20 (by decide)))
      have hTerm : |numerical32 (w.get j).value * numerical32 (x.get j)| ≤ 15 := by
        rw [abs_mul]
        exact le_trans (mul_le_mul (hWLe j) hxj.2 (abs_nonneg _) zero_le_one) (by rw [one_mul])
      have hStepB :
          |numerical64 (dot64Step acc (w.get j) (x.get j))| ≤ |numerical64 acc| + 20 := by
        have hSum : |numerical64 acc + numerical32 (w.get j).value * numerical32 (x.get j)| ≤
            |numerical64 acc| + 15 :=
          le_trans (abs_add_le _ _) (add_le_add le_rfl hTerm)
        have h1 := q_abs_le_of_sub hSt.2 hSum
        rw [add_assoc] at h1
        exact le_trans h1 (add_le_add le_rfl q_sf_bounds1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      have hLen : ((j :: rest).length : ℚ) = (rest.length : ℚ) + 1 := by
        rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      have hRec := ih _ hSt.1 (by
        rw [hLen, add_mul, one_mul, ← add_assoc] at hB
        have h1 := add_le_add hStepB (le_refl ((rest.length : ℚ) * 20))
        rw [add_right_comm] at h1
        exact le_trans h1 hB)
      refine ⟨hRec.1, ?_⟩
      rw [hLen, add_mul, one_mul, ← add_assoc, add_right_comm]
      exact le_trans hRec.2 (add_le_add hStepB le_rfl)
  have hdQ : (d : ℚ) ≤ 128 := Nat.cast_le.mpr hdLe
  have hD20 : (d : ℚ) * 20 ≤ 3000 :=
    le_trans (mul_le_mul_of_nonneg_right hdQ (q_nn 20))
      q_sf_bounds1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0 := hFold (List.finRange d) CompactTrunk.zero64 compactZero64_fin (by
    rw [List.length_finRange, compactZero64_num, abs_zero, zero_add]; exact hD20)
  rw [List.length_finRange, compactZero64_num, abs_zero, zero_add] at h0
  exact ⟨h0.1, le_trans h0.2 hD20⟩

theorem rat_step_bounds {a b c r e : ℚ}
    (hE : |b - (a + c)| ≤ e) (hC : |c| ≤ r) (hC20 : |c| ≤ 20) :
    |b - a| ≤ r + e ∧ |b| ≤ |a| + (20 + e) := by
  have h1 := abs_add_le (b - (a + c)) c
  have hEq : b - (a + c) + c = b - a := by rw [sub_add_eq_sub_sub, sub_add_cancel]
  rw [hEq] at h1
  have h2 := abs_add_le (b - (a + c)) (a + c)
  rw [sub_add_cancel] at h2
  have h3 := abs_add_le a c
  refine ⟨by rw [add_comm]; exact le_trans h1 (add_le_add hE hC), ?_⟩
  have h4 := le_trans h2 (add_le_add hE (le_trans h3 (add_le_add le_rfl hC20)))
  rwa [add_comm e (|a| + 20), add_assoc] at h4

theorem dot64_foldl_tail_diff {d : Nat} (hdPos : 0 < d)
    (w : Vector Weight32 d) (x : Vector Binary32 d) (offMax xMax ratio : ℚ)
    (hxMaxLe : xMax ≤ 20) (hOffLe : offMax ≤ 1)
    (hWOff : ∀ j : Fin d, j ≠ ⟨0, hdPos⟩ → |numerical32 (w[j]'j.isLt).value| ≤ offMax)
    (hxF : ∀ j : Fin d, (x[j]'j.isLt).Finite ∧ |numerical32 (x[j]'j.isLt)| ≤ xMax)
    (hDom : ∀ j : Fin d, j ≠ ⟨0, hdPos⟩ →
      |numerical32 (w[j]'j.isLt).value| * |numerical32 (x[j]'j.isLt)| ≤ ratio)
    (items : List (Fin d)) (acc : Binary64)
    (hNe : ∀ j ∈ items, j ≠ ⟨0, hdPos⟩)
    (hF : acc.Finite)
    (hB : |numerical64 acc| + (items.length : ℚ) * (20 + 1 / 50000000000) ≤ 3000) :
    (items.foldl (fun a j => dot64Step a (w[j]'j.isLt) (x[j]'j.isLt)) acc).Finite ∧
      |numerical64 (items.foldl (fun a j => dot64Step a (w[j]'j.isLt) (x[j]'j.isLt)) acc) -
        numerical64 acc| ≤ (items.length : ℚ) * (ratio + 1 / 50000000000) := by
  change (items.foldl (fun a j => dot64Step a (w.get j) (x.get j)) acc).Finite ∧
    |numerical64 (items.foldl (fun a j => dot64Step a (w.get j) (x.get j)) acc) -
      numerical64 acc| ≤ (items.length : ℚ) * (ratio + 1 / 50000000000)
  induction items generalizing acc with
  | nil =>
    exact ⟨hF, by simp only [List.foldl_nil, sub_self, abs_zero, List.length_nil, Nat.cast_zero,
      zero_mul, le_refl]⟩
  | cons j rest ih =>
    rw [List.foldl_cons]
    have hjNe := hNe j List.mem_cons_self
    have hxj := hxF j
    have hwj : |numerical32 (w.get j).value| ≤ 1 := le_trans (hWOff j hjNe) hOffLe
    have hxLe20 : |numerical32 (x.get j)| ≤ 20 := le_trans hxj.2 hxMaxLe
    have hLen : ((j :: rest).length : ℚ) = (rest.length : ℚ) + 1 := by
      rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    have hAccB : |numerical64 acc| ≤ 3000 :=
      le_trans (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (q_nn 20) (q_div_nn 1 50000000000)))) hB
    have hSt := dot64Step_approx acc (w.get j) (x.get j) hF hAccB hwj hxj.1 hxLe20
    have hTermLe : |numerical32 (w.get j).value * numerical32 (x.get j)| ≤ 20 := by
      rw [abs_mul]
      exact le_trans (mul_le_mul hwj hxLe20 (abs_nonneg _) zero_le_one) (by rw [one_mul])
    have hStepB := rat_step_bounds (r := ratio) hSt.2
      (by rw [abs_mul]; exact hDom j hjNe) hTermLe
    have hRec := ih (dot64Step acc (w.get j) (x.get j))
      (fun k hk => hNe k (List.mem_cons_of_mem j hk)) hSt.1 (by
        rw [hLen, add_mul, one_mul, ← add_assoc] at hB
        have h1 := add_le_add hStepB.2 (le_refl ((rest.length : ℚ) * (20 + 1 / 50000000000)))
        rw [add_right_comm] at h1
        exact le_trans h1 hB)
    refine ⟨hRec.1, ?_⟩
    rw [hLen, add_mul, one_mul]
    exact le_trans (q_tri2 hRec.2 hStepB.1) le_rfl

theorem dot64_diag_dom_row0 {d : Nat} (hdPos : 0 < d) (hdLe : d ≤ 128)
    (w : Vector Weight32 d) (x : Vector Binary32 d) (offMax xMax ratio : ℚ)
    (hxMaxLe : xMax ≤ 20) (hOffLe : offMax ≤ 1)
    (hW0 : |numerical32 (w.get ⟨0, hdPos⟩).value| = 1)
    (hWOff : ∀ j : Fin d, j ≠ ⟨0, hdPos⟩ → |numerical32 (w[j]'j.isLt).value| ≤ offMax)
    (hxF : ∀ j : Fin d, (x[j]'j.isLt).Finite ∧ |numerical32 (x[j]'j.isLt)| ≤ xMax)
    (hDom : ∀ j : Fin d, j ≠ ⟨0, hdPos⟩ →
      |numerical32 (w[j]'j.isLt).value| * |numerical32 (x[j]'j.isLt)| ≤ ratio) :
    (dot64 w x).Finite ∧
      |numerical32 (x.get ⟨0, hdPos⟩)| - ((d - 1 : Nat) : ℚ) * ratio - 1 / 1000000 ≤
        |numerical64 (dot64 w x)| ∧
      |numerical64 (dot64 w x)| ≤
        |numerical32 (x.get ⟨0, hdPos⟩)| + ((d - 1 : Nat) : ℚ) * ratio + 1 / 1000000 := by
  have hFinRange : List.finRange d = ⟨0, hdPos⟩ :: (List.finRange d).tail := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdPos) with ⟨m, rfl⟩
    rw [List.finRange_succ]; rfl
  have hTailLen : (List.finRange d).tail.length = d - 1 := by
    rw [List.length_tail, List.length_finRange]
  have hTailNo0 : ∀ j ∈ (List.finRange d).tail, j ≠ ⟨0, hdPos⟩ := by
    intro j hj
    have hNd := List.nodup_finRange d
    rw [hFinRange, List.nodup_cons] at hNd
    intro hEq; exact hNd.1 (hEq ▸ hj)
  let z0 : Fin d := ⟨0, hdPos⟩
  have hxz0 : (x.get z0).Finite ∧ |numerical32 (x.get z0)| ≤ xMax := hxF z0
  have hFirst := dot64Step_approx CompactTrunk.zero64 (w.get z0) (x.get z0) compactZero64_fin
    (by rw [compactZero64_num, abs_zero]; exact q_nn 3000) (le_of_eq hW0) hxz0.1
    (le_trans hxz0.2 hxMaxLe)
  rw [compactZero64_num, zero_add] at hFirst
  set acc0 := dot64Step CompactTrunk.zero64 (w.get z0) (x.get z0)
  have hProdZ0 : |numerical32 (w.get z0).value * numerical32 (x.get z0)| =
      |numerical32 (x.get z0)| := by rw [abs_mul, hW0, one_mul]
  have hAcc0B : |numerical64 acc0| ≤ 25 := by
    have h1 := q_abs_le_of_sub hFirst.2
      (show |numerical32 (w.get z0).value * numerical32 (x.get z0)| ≤ 20 by
        rw [hProdZ0]; exact le_trans hxz0.2 hxMaxLe)
    exact le_trans h1 q_sf_misc.2.2.2.2.2.2.2.1
  have hdQ : ((d - 1 : Nat) : ℚ) ≤ 127 := by
    have hNat : d - 1 ≤ 127 := by omega
    exact Nat.cast_le.mpr hNat
  have hTail := dot64_foldl_tail_diff hdPos w x offMax xMax ratio hxMaxLe hOffLe hWOff hxF hDom
    (List.finRange d).tail acc0 hTailNo0 hFirst.1 (by
      rw [hTailLen]
      exact le_trans (add_le_add hAcc0B (mul_le_mul_of_nonneg_right hdQ
        (add_nonneg (q_nn 20) (q_div_nn 1 50000000000))))
        q_sf_bounds1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  rw [hTailLen] at hTail
  have hDiffTotal :
      |numerical64 ((List.finRange d).tail.foldl (fun a j => dot64Step a (w.get j) (x.get j)) acc0)
        - numerical32 (w.get z0).value * numerical32 (x.get z0)| ≤
      ((d - 1 : Nat) : ℚ) * ratio + 1 / 1000000 := by
    have hTail2 :
        |numerical64 ((List.finRange d).tail.foldl
          (fun a j => dot64Step a (w.get j) (x.get j)) acc0) - numerical64 acc0| ≤
        ((d - 1 : Nat) : ℚ) * (ratio + 1 / 50000000000) := hTail.2
    have hT := q_tri2 hTail2 hFirst.2
    rw [mul_add, add_assoc] at hT
    have hErr : ((d - 1 : Nat) : ℚ) * (1 / 50000000000) + 1 / 50000000000 ≤ 1 / 1000000 :=
      le_trans (add_le_add (mul_le_mul_of_nonneg_right hdQ (q_div_nn 1 50000000000)) le_rfl)
        q_sf_bounds2.1
    exact le_trans hT (add_le_add le_rfl hErr)
  unfold dot64
  rw [hFinRange, List.foldl_cons]
  have hLo := q_abs_ge_of_sub hDiffTotal (le_of_eq hProdZ0.symm)
  have hHi := q_abs_le_of_sub hDiffTotal (le_of_eq hProdZ0)
  rw [sub_add_eq_sub_sub] at hLo
  rw [← add_assoc] at hHi
  exact ⟨hTail.1, hLo, hHi⟩

private theorem op32_err_bound6 :
    (2 : ℚ) ^ (max ((6 : Int) + 1 - Format.binary32.mantissaBits)
      Format.binary32.minExponent) / 2 ≤ 1 := by
  norm_num [Format.mantissaBits, Format.minExponent]

private theorem op32_err_bound1 :
    2 * (2 : ℚ) ^ (max ((1 : Int) + 1 - Format.binary32.mantissaBits)
      Format.binary32.minExponent) = 1 / 2097152 := by
  norm_num [Format.mantissaBits, Format.minExponent]

theorem op32_finite_and_val_of_dyadic
    (opM : UnpackedFloat → UnpackedFloat → UnpackedFloat)
    (left right res : Binary32) (hl : left.Finite) (hr : right.Finite) (exactVal : ℚ)
    (hBound : |exactVal| ≤ 64)
    (hOp : ModelNormalized Format.binary32 (opM (decoded32 left) (decoded32 right)) ∧
      |unpackedValue (opM (decoded32 left) (decoded32 right)) - exactVal| ≤ 1)
    (hDecEq : decoded32 res = unpack Format.binary32 (pack Format.binary32
      (opM (Float32.Model.ofBits left.bits).unpack (Float32.Model.ofBits right.bits).unpack))) :
    res.Finite ∧ numerical32 res = unpackedValue (opM (decoded32 left) (decoded32 right)) := by
  have hFits : ModelFits Format.binary32 (opM (decoded32 left) (decoded32 right)) :=
    model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hOp.1) 7 (by decide)
      (le_trans (q_abs_le_of_sub hOp.2 hBound) q_sf_bounds2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have hDec : unpack Format.binary32 (pack Format.binary32
      (opM (Float32.Model.ofBits left.bits).unpack (Float32.Model.ofBits right.bits).unpack)) =
      opM (decoded32 left) (decoded32 right) := by
    rw [model_ofBits32_decoded left hl, model_ofBits32_decoded right hr]
    exact model_unpack_pack_normalized _ _ hOp.1 hFits
  have hEq : decoded32 res = opM (decoded32 left) (decoded32 right) := hDecEq.trans hDec
  exact ⟨(model_decoded32_finite res).mp (by rw [hEq]; exact model_normalized_finite _ _ hOp.1),
    by unfold numerical32; rw [hEq]⟩

theorem b32_decoded_norm (x : Binary32) (hx : x.Finite) :
    ModelNormalized Format.binary32 (decoded32 x) :=
  (model_unpack_format Format.binary32 (by decide) x.bits.toBitVec
    ((model_decoded32_finite x).mpr hx)).1

theorem b32_mul_finite_of_abs_le (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x * numerical32 y| ≤ 64) : (x.mul y).Finite := by
  have hOp := model_mul_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) 6
    (le_trans hB q_64_le_pow6)
  exact (op32_finite_and_val_of_dyadic (UnpackedFloat.mul Format.binary32) x y (x.mul y) hx hy _ hB
    ⟨hOp.1, le_trans hOp.2 op32_err_bound6⟩ rfl).1

theorem b32_add_finite_of_abs_le (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x + numerical32 y| ≤ 64) : (x.add y).Finite := by
  have hOp := model_add_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) 6
    (le_trans hB q_64_le_pow6)
  exact (op32_finite_and_val_of_dyadic (UnpackedFloat.add Format.binary32) x y (x.add y) hx hy _ hB
    ⟨hOp.1, le_trans hOp.2 op32_err_bound6⟩ rfl).1

theorem b32_div_finite_error_small (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hyNe : numerical32 y ≠ 0) (hB : |numerical32 x / numerical32 y| ≤ 2) :
    (x.div y).Finite ∧
      |numerical32 (x.div y) - numerical32 x / numerical32 y| ≤ 1 / 1048576 := by
  have hOp := model_div_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) hyNe 1
    (le_trans hB q_2_le_pow1)
  have hErr : |unpackedValue (UnpackedFloat.div Format.binary32 (decoded32 x) (decoded32 y)) -
      numerical32 x / numerical32 y| ≤ 1 / 2097152 := by
    simpa only [numerical32, op32_err_bound1] using hOp.2
  have hRes := op32_finite_and_val_of_dyadic (UnpackedFloat.div Format.binary32) x y (x.div y)
    hx hy (numerical32 x / numerical32 y) (le_trans hB (q_le_nat 2 64 (by decide)))
    ⟨hOp.1, le_trans hErr (q_div_le_nat 1 2097152 1 (by decide) (by decide))⟩ rfl
  exact ⟨hRes.1, by
    rw [hRes.2]
    exact le_trans hErr (q_div_le_div 1 2097152 1 1048576 (by decide) (by decide) (by decide))⟩

theorem b32_mul_abs_ge_exact (x y cPos cNeg : Binary32)
    (hx : x.Finite) (hy : y.Finite) (hF : (x.mul y).Finite)
    (hcP : cPos.Finite) (hcN : cNeg.Finite)
    (hNeg : numerical32 cNeg = -numerical32 cPos)
    (hGe : numerical32 cPos ≤ |numerical32 x * numerical32 y|) :
    numerical32 cPos ≤ |numerical32 (x.mul y)| := by
  have hR := binary32_mul_roundNearestEven x y hx hy hF
  by_cases hSign : 0 ≤ numerical32 x * numerical32 y
  · rw [abs_of_nonneg hSign] at hGe
    have hM := roundNearestEven_mono Format.binary32
      (show (numerical32 cPos : ℝ) ≤ (numerical32 x : ℝ) * (numerical32 y : ℝ) from by
        rw [← Rat.cast_mul]; exact Rat.cast_le.mpr hGe)
    rw [roundNearestEven_exact32 cPos hcP, ← hR] at hM
    exact le_trans (Rat.cast_le.mp hM) (le_abs_self _)
  · rw [abs_of_neg (lt_of_not_ge hSign)] at hGe
    have hLe : numerical32 x * numerical32 y ≤ numerical32 cNeg := by
      rw [hNeg]; exact le_neg.mp hGe
    have hM := roundNearestEven_mono Format.binary32
      (show (numerical32 x : ℝ) * (numerical32 y : ℝ) ≤ (numerical32 cNeg : ℝ) from by
        rw [← Rat.cast_mul]; exact Rat.cast_le.mpr hLe)
    rw [roundNearestEven_exact32 cNeg hcN, ← hR] at hM
    have hQ : numerical32 (x.mul y) ≤ -numerical32 cPos := by
      rw [← hNeg]; exact Rat.cast_le.mp hM
    exact le_trans (le_neg.mp hQ) (neg_le_abs _)

theorem b32_mul_abs_le_exact (x y cPos cNeg : Binary32)
    (hx : x.Finite) (hy : y.Finite) (hF : (x.mul y).Finite)
    (hcP : cPos.Finite) (hcN : cNeg.Finite)
    (hNeg : numerical32 cNeg = -numerical32 cPos)
    (hLe : |numerical32 x * numerical32 y| ≤ numerical32 cPos) :
    |numerical32 (x.mul y)| ≤ numerical32 cPos := by
  have hR := binary32_mul_roundNearestEven x y hx hy hF
  have hB := abs_le.mp hLe
  have hLo := roundNearestEven_mono Format.binary32
    (show (numerical32 cNeg : ℝ) ≤ (numerical32 x : ℝ) * (numerical32 y : ℝ) from by
      rw [← Rat.cast_mul]; exact Rat.cast_le.mpr (by rw [hNeg]; exact hB.1))
  have hHi := roundNearestEven_mono Format.binary32
    (show (numerical32 x : ℝ) * (numerical32 y : ℝ) ≤ (numerical32 cPos : ℝ) from by
      rw [← Rat.cast_mul]; exact Rat.cast_le.mpr hB.2)
  rw [roundNearestEven_exact32 cNeg hcN, ← hR] at hLo
  rw [roundNearestEven_exact32 cPos hcP, ← hR] at hHi
  exact abs_le.mpr ⟨by rw [← hNeg]; exact Rat.cast_le.mp hLo, Rat.cast_le.mp hHi⟩

private theorem nw32_pow2_bounds (w : UInt32) (eLo eHi : Int)
    (hLo : 1 ≤ w.toNat / 2 ^ 23) (hHi : w.toNat / 2 ^ 23 ≤ 254)
    (heLo : ((w.toNat / 2 ^ 23 : Nat) : Int) - 127 = eLo)
    (heHi : ((w.toNat / 2 ^ 23 : Nat) : Int) - 126 = eHi) :
    (⟨w⟩ : Binary32).Finite ∧
      (2 : ℚ) ^ eLo ≤ numerical32 ⟨w⟩ ∧ numerical32 ⟨w⟩ ≤ (2 : ℚ) ^ eHi := by
  have h := normal_pos_word32_numerical w hLo hHi
  have hPos : (0 : ℚ) ≤ (2 : ℚ) ^ (((w.toNat / 2 ^ 23 : Nat) : Int) - 150) :=
    le_of_lt (zpow_pos zero_lt_two _)
  have hModLt : w.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
  have hMLo : ((2 : ℚ) ^ (23 : Int)) ≤ ((2 ^ 23 + w.toNat % 2 ^ 23 : Nat) : ℚ) := by
    rw [show (2 : ℚ) ^ (23 : Int) = ((2 ^ 23 : Nat) : ℚ) by norm_num]
    exact Nat.cast_le.mpr (Nat.le_add_right _ _)
  have hMHi : ((2 ^ 23 + w.toNat % 2 ^ 23 : Nat) : ℚ) ≤ (2 : ℚ) ^ (24 : Int) := by
    rw [show (2 : ℚ) ^ (24 : Int) = ((2 ^ 24 : Nat) : ℚ) by norm_num]
    exact Nat.cast_le.mpr (by omega)
  refine ⟨h.1, ?_, ?_⟩
  · rw [h.2, ← heLo]
    have h1 := mul_le_mul_of_nonneg_right hMLo hPos
    rw [← zpow_add₀ (by decide : (2 : ℚ) ≠ 0)] at h1
    have hE : (23 : Int) + (((w.toNat / 2 ^ 23 : Nat) : Int) - 150) =
        ((w.toNat / 2 ^ 23 : Nat) : Int) - 127 := by omega
    rwa [hE] at h1
  · rw [h.2, ← heHi]
    have h2 := mul_le_mul_of_nonneg_right hMHi hPos
    rw [← zpow_add₀ (by decide : (2 : ℚ) ≠ 0)] at h2
    have hE : (24 : Int) + (((w.toNat / 2 ^ 23 : Nat) : Int) - 150) =
        ((w.toNat / 2 ^ 23 : Nat) : Int) - 126 := by omega
    rwa [hE] at h2

private theorem ln_err_of_pow2 (x : Binary32) (hx : x.Finite) (lo : Int)
    (hLo : (2 : ℚ) ^ lo ≤ numerical32 x) (hHi1 : numerical32 x ≤ 1)
    (hLo0 : lo ≤ 0) (hLoB : (-32 : ℚ) ≤ (lo : ℚ) * (7 / 10)) :
    |(numerical32 (Portable.ln x) : ℝ) - Real.log (numerical32 x : ℝ)| ≤ 1 / 1000 ∧
      (lo : ℚ) * (7 / 10) - 1 / 1000 ≤ numerical32 (Portable.ln x) := by
  have hxPos : 0 < numerical32 x := lt_of_lt_of_le (zpow_pos zero_lt_two lo) hLo
  have hLn := AcornVerif.PortableLnError.ln_error x hx hxPos
  have hLoR : (2 : ℝ) ^ lo ≤ (numerical32 x : ℝ) := by
    simpa only [Rat.cast_zpow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hLo
  have hHiR : (numerical32 x : ℝ) ≤ 1 := by
    simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hHi1
  have hLogLo : (lo : ℝ) * Real.log 2 ≤ Real.log (numerical32 x : ℝ) := by
    rw [← Real.log_zpow]; exact Real.log_le_log (zpow_pos zero_lt_two lo) hLoR
  have hLogNonpos : Real.log (numerical32 x : ℝ) ≤ 0 := by
    rw [← Real.log_one]; exact Real.log_le_log (Rat.cast_pos.mpr hxPos) hHiR
  have hL2 := AcornVerif.PortableExpError.log2_bounds
  have hL2Hi : Real.log 2 ≤ 7 / 10 := le_trans (le_of_lt hL2.2) r_sf_consts.2.2.2.2.1
  have hLogGe : (lo : ℝ) * (7 / 10) ≤ Real.log (numerical32 x : ℝ) :=
    le_trans (mul_le_mul_of_nonpos_left hL2Hi (Int.cast_nonpos.mpr hLo0)) hLogLo
  have hLoBR : (-32 : ℝ) ≤ (lo : ℝ) * (7 / 10) := by
    simpa only [Rat.cast_neg, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_intCast, Rat.cast_div]
      using (Rat.cast_le (K := ℝ)).mpr hLoB
  have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : Int) := by norm_num
  have hLogAbs : |Real.log (numerical32 x : ℝ)| ≤ (2 : ℝ) ^ (5 : Int) := by
    rw [← h32]
    exact abs_le.mpr ⟨le_trans hLoBR hLogGe, le_trans hLogNonpos (Nat.cast_nonneg 32)⟩
  have hUlp : ulp Format.binary32 (Real.log (numerical32 x : ℝ)) ≤ 1 / 262144 := by
    rw [← ulp_bin32_pow5, ← ulp_abs]
    exact ulp_mono Format.binary32 (abs_nonneg _) hLogAbs
  have hErr : |(numerical32 (Portable.ln x) : ℝ) - Real.log (numerical32 x : ℝ)| ≤ 1 / 1000 :=
    le_trans hLn.2.1 (le_trans (mul_le_mul_of_nonneg_left hUlp
      (add_nonneg (by norm_num) (zpow_nonneg zero_le_two _))) r_sf_consts.2.2.2.2.2.1)
  have hLoLnR : ((lo : ℚ) * (7 / 10) - 1 / 1000 : ℝ) ≤ (numerical32 (Portable.ln x) : ℝ) := by
    have h1 := sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp hErr).1)
    have h2 : ((lo : ℚ) * (7 / 10) - 1 / 1000 : ℝ) ≤ Real.log (numerical32 x : ℝ) - 1 / 1000 := by
      simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, Rat.cast_div, Rat.cast_ofNat,
        Rat.cast_one] using sub_le_sub_right hLogGe (1 / 1000 : ℝ)
    exact le_trans h2 h1
  exact ⟨hErr, (Rat.cast_le (K := ℝ)).mp (by
    simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, Rat.cast_div, Rat.cast_ofNat,
      Rat.cast_one] using hLoLnR)⟩

private theorem defaultEta_num :
    numerical32 defaultControlConfig.eta = 13421773 / 134217728 :=
  q_sf_pows.2.2.2.2.2.2.2.2.2.2.1

private theorem betaRange_lower_ge :
    (-24 : ℚ) ≤ numerical32 defaultControlConfig.betaRange.lower := by
  have hEq : defaultControlConfig.betaRange.lower =
      Portable.ln ⟨Acorn.Constants.etaMin1e10Bits⟩ := by dsimp only [defaultControlConfig]
  rw [hEq]
  have hW := nw32_pow2_bounds Acorn.Constants.etaMin1e10Bits (-34) (-33)
    (by decide) (by decide) (by decide) (by decide)
  have hHi1 : numerical32 ⟨Acorn.Constants.etaMin1e10Bits⟩ ≤ 1 :=
    le_trans hW.2.2 (by rw [← zpow_zero (2 : ℚ)]; exact zpow_le_zpow_right₀ one_le_two (by decide))
  have hLn := ln_err_of_pow2 ⟨Acorn.Constants.etaMin1e10Bits⟩ hW.1 (-34) hW.2.1 hHi1
    (by decide) q_sf_misc.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact le_trans q_sf_bounds2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hLn.2

private theorem betaRange_upper_le :
    numerical32 defaultControlConfig.betaRange.upper ≤ -9 / 4 := by
  have hEq : defaultControlConfig.betaRange.upper =
      Portable.ln ⟨Acorn.Constants.eta01Bits⟩ := by dsimp only [defaultControlConfig]
  rw [hEq]
  have hW := nw32_pow2_bounds Acorn.Constants.eta01Bits (-4) (-3)
    (by decide) (by decide) (by decide) (by decide)
  have hHi1 : numerical32 ⟨Acorn.Constants.eta01Bits⟩ ≤ 1 :=
    le_trans hW.2.2 (by rw [← zpow_zero (2 : ℚ)]; exact zpow_le_zpow_right₀ one_le_two (by decide))
  have hLn := ln_err_of_pow2 ⟨Acorn.Constants.eta01Bits⟩ hW.1 (-4) hW.2.1 hHi1
    (by decide) q_sf_misc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hL2 := AcornVerif.PortableExpError.log2_bounds
  have hL2Lo : (6931 / 10000 : ℝ) ≤ Real.log 2 := le_trans r_sf_consts.2.2.2.1 (le_of_lt hL2.1)
  have hTLe : (226 / 100 : ℝ) - 3 * Real.log 2 ≤ 19 / 100 :=
    le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hL2Lo (Nat.cast_nonneg 3)) _)
      r_sf_consts.2.2.2.2.2.2.1
  have hExp19 : Real.exp (19 / 100 : ℝ) ≤ 100 / 81 := by
    have h1 := Real.add_one_le_exp (-(19 / 100 : ℝ))
    have h81 : -(19 / 100 : ℝ) + 1 = 81 / 100 := by norm_num
    rw [h81, Real.exp_neg] at h1
    rw [← r_sf_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact (le_inv_comm₀ r_sf_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Real.exp_pos _)).mp h1
  have hExp226 : Real.exp (226 / 100 : ℝ) ≤ 800 / 81 := by
    have hSplit : (226 / 100 : ℝ) = ((3 : Int) : ℝ) * Real.log 2 +
        ((226 / 100 : ℝ) - 3 * Real.log 2) := by
      rw [Int.cast_ofNat, add_sub_cancel]
    rw [hSplit, Real.exp_add, AcornVerif.PortableExpError.exp_zpow_log2 3]
    have h8 : (2 : ℝ) ^ (3 : Int) = 8 := by norm_num
    rw [h8]
    have h1 := mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr hTLe) hExp19)
      (by norm_num : (0 : ℝ) ≤ 8)
    have h800 : (8 : ℝ) * (100 / 81) = 800 / 81 := by norm_num
    rwa [h800] at h1
  have hInv : (81 / 800 : ℝ) ≤ Real.exp (-(226 / 100 : ℝ)) := by
    rw [Real.exp_neg]
    have hEq81 : (81 / 800 : ℝ) = (800 / 81 : ℝ)⁻¹ := by norm_num
    rw [hEq81]
    exact (inv_le_inv₀ (by norm_num) (Real.exp_pos _)).mpr hExp226
  have hEtaR : (numerical32 ⟨Acorn.Constants.eta01Bits⟩ : ℝ) ≤ Real.exp (-(226 / 100 : ℝ)) := by
    have hEtaEq : numerical32 ⟨Acorn.Constants.eta01Bits⟩ = 13421773 / 134217728 := defaultEta_num
    rw [hEtaEq]
    have hCast : ((13421773 / 134217728 : ℚ) : ℝ) = 13421773 / 134217728 := by
      rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
    rw [hCast]
    exact le_trans r_sf_consts.2.2.2.2.2.2.2.1 hInv
  have hLogLe : Real.log (numerical32 ⟨Acorn.Constants.eta01Bits⟩ : ℝ) ≤ -(226 / 100 : ℝ) := by
    have hxPos : (0 : ℝ) < (numerical32 ⟨Acorn.Constants.eta01Bits⟩ : ℝ) :=
      Rat.cast_pos.mpr (lt_of_lt_of_le (zpow_pos zero_lt_two (-4 : Int)) hW.2.1)
    have h1 := Real.log_le_log hxPos hEtaR
    rwa [Real.log_exp] at h1
  have hLnHiR : (numerical32 (Portable.ln ⟨Acorn.Constants.eta01Bits⟩) : ℝ) ≤
      ((-226 / 100 + 1 / 1000 : ℚ) : ℝ) := by
    have h1 := sub_le_iff_le_add.mp (abs_le.mp hLn.1).2
    rw [add_comm] at h1
    have h2 := le_trans h1 (add_le_add hLogLe le_rfl)
    have hCast : ((-226 / 100 + 1 / 1000 : ℚ) : ℝ) = -(226 / 100 : ℝ) + 1 / 1000 := by
      rw [Rat.cast_add, Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_ofNat,
        Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, neg_div]
    rwa [hCast]
  exact le_trans ((Rat.cast_le (K := ℝ)).mp hLnHiR)
    q_sf_bounds2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem ulp32_le_of_ge_pow35 {y : ℝ} (hy : (2 : ℝ) ^ (-35 : Int) ≤ y) :
    ulp Format.binary32 y ≤ y * (2 : ℝ) ^ (-23 : Int) := by
  have hyPos : 0 < y := lt_of_lt_of_le (zpow_pos zero_lt_two (-35 : Int)) hy
  have hyNe : y ≠ 0 := ne_of_gt hyPos
  have hBin := binade_spec y hyNe
  rw [abs_of_pos hyPos] at hBin
  have hGe : (-35 : Int) ≤ binade y := by
    have hLt : (-35 : Int) < binade y + 1 :=
      (zpow_lt_zpow_iff_right₀ (one_lt_two (α := ℝ))).mp (lt_of_le_of_lt hy hBin.2)
    omega
  have hCexp : cexp Format.binary32 y = binade y + (-23 : Int) := by
    simp only [cexp, hyNe, ↓reduceIte, Format.targetExponent, Format.mantissaBits,
      Format.minExponent]
    change max (binade y + 1 - (23 + 1)) (-149) = binade y + -23
    omega
  rw [ulp, hCexp, zpow_add₀ (two_ne_zero (α := ℝ))]
  exact mul_le_mul_of_nonneg_right hBin.1 (zpow_nonneg zero_le_two _)

theorem defaultAlpha_range_bounds (b : Bounded32 defaultControlConfig.betaRange) :
    (Portable.exp b.value).Finite ∧
      (1 / 2 ^ 39 : ℚ) ≤ numerical32 (Portable.exp b.value) ∧
      numerical32 (Portable.exp b.value) ≤ 1 / 8 := by
  have hLoV : (-24 : ℚ) ≤ numerical32 b.value :=
    le_trans betaRange_lower_ge
      ((numerical32_order _ _ defaultControlConfig.betaRange.lowerFinite b.legal.1).mpr b.legal.2.1)
  have hHiV : numerical32 b.value ≤ -9 / 4 :=
    le_trans
      ((numerical32_order _ _ b.legal.1 defaultControlConfig.betaRange.upperFinite).mpr b.legal.2.2)
      betaRange_upper_le
  have hNonpos : numerical32 b.value ≤ 0 :=
    le_trans hHiV (by rw [neg_div]; exact neg_nonpos.mpr (q_div_nn 9 4))
  have hExp := AcornVerif.PortableExpError.exp_admitted_error b.value b.legal.1 hNonpos
  have hLoR : (-24 : ℝ) ≤ (numerical32 b.value : ℝ) := by
    simpa only [Rat.cast_neg, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hLoV
  have hHiR : (numerical32 b.value : ℝ) ≤ -9 / 4 := by
    simpa only [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hHiV
  have hL2 := AcornVerif.PortableExpError.log2_bounds
  have hL2Lo : (6931 / 10000 : ℝ) ≤ Real.log 2 := le_trans r_sf_consts.2.2.2.1 (le_of_lt hL2.1)
  have hL2Hi : Real.log 2 ≤ 7 / 10 := le_trans (le_of_lt hL2.2) r_sf_consts.2.2.2.2.1
  set y : ℝ := Real.exp (numerical32 b.value : ℝ)
  have hyLo : (2 : ℝ) ^ (-35 : Int) ≤ y := by
    rw [← AcornVerif.PortableExpError.exp_zpow_log2 (-35)]
    apply Real.exp_le_exp.mpr
    have hNeg35 : ((-35 : Int) : ℝ) ≤ 0 := by rw [Int.cast_neg, Int.cast_ofNat]; norm_num
    have h1 := mul_le_mul_of_nonpos_left hL2Lo hNeg35
    rw [Int.cast_neg, Int.cast_ofNat] at h1 ⊢
    exact le_trans h1 (le_trans r_sf_consts.2.2.2.2.2.2.2.2.1 hLoR)
  have hyHi : y ≤ (2 : ℝ) ^ (-3 : Int) * (20 / 23 : ℝ) := by
    have hExpNeg : Real.exp (-(3 / 20 : ℝ)) ≤ 20 / 23 := by
      have h1 := Real.add_one_le_exp (3 / 20 : ℝ)
      have h23 : (3 / 20 : ℝ) + 1 = 23 / 20 := by norm_num
      rw [h23] at h1
      rw [Real.exp_neg, ← r_sf_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
      exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr h1
    have hXLe : (numerical32 b.value : ℝ) ≤ ((-3 : Int) : ℝ) * Real.log 2 + -(3 / 20 : ℝ) := by
      have hNeg3 : ((-3 : Int) : ℝ) ≤ 0 := by rw [Int.cast_neg, Int.cast_ofNat]; norm_num
      have h1 := mul_le_mul_of_nonpos_left hL2Hi hNeg3
      rw [Int.cast_neg, Int.cast_ofNat] at h1 ⊢
      exact le_trans hHiR (le_trans r_sf_consts.2.2.2.2.2.2.2.2.2.1 (add_le_add h1 le_rfl))
    have h2 := Real.exp_le_exp.mpr hXLe
    rw [Real.exp_add, AcornVerif.PortableExpError.exp_zpow_log2 (-3)] at h2
    exact le_trans h2 (mul_le_mul_of_nonneg_left hExpNeg (zpow_nonneg zero_le_two _))
  have hUlp := ulp32_le_of_ge_pow35 hyLo
  have hRel : |(numerical32 (Portable.exp b.value) : ℝ) - y| ≤ (1 / 1000000 : ℝ) * y := by
    have h1 := le_trans hExp.2.1 (mul_le_mul_of_nonneg_left hUlp
      (add_nonneg (by norm_num) (zpow_nonneg zero_le_two _)))
    rw [mul_comm y, ← mul_assoc] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right
      r_sf_consts.2.2.2.2.2.2.2.2.2.2.1 (le_of_lt (Real.exp_pos _)))
  have hAbs := abs_le.mp hRel
  refine ⟨hExp.1, (Rat.cast_le (K := ℝ)).mp ?_, (Rat.cast_le (K := ℝ)).mp ?_⟩
  · have h1 := sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp hAbs.1)
    have h2 : (1 - 1 / 1000000 : ℝ) * y = y - (1 / 1000000 : ℝ) * y := by rw [sub_mul, one_mul]
    rw [← h2] at h1
    exact le_trans r_sf_consts.2.2.2.2.2.2.2.2.2.2.2.1
      (le_trans (mul_le_mul_of_nonneg_left hyLo (by norm_num)) h1)
  · have h1 := sub_le_iff_le_add.mp hAbs.2
    rw [add_comm] at h1
    have h2 : y + (1 / 1000000 : ℝ) * y = (1 + 1 / 1000000 : ℝ) * y := by
      rw [add_mul, one_mul]
    rw [h2] at h1
    have hCast : ((1 / 8 : ℚ) : ℝ) = 1 / 8 := by rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    rw [hCast]
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hyHi (by norm_num))
      r_sf_consts.2.2.2.2.2.2.2.2.2.2.2.2.1)

theorem wire_firstLoopSlot_initial (delta decay : Binary32) (hDecF : decay.Finite) :
    let sl := firstLoopSlot defaultControlConfig delta .zero decay .one
      (Slot.initial defaultControlConfig)
    numerical32 sl.z.value = 0 ∧
      (sl.alpha.Finite ∧ (1 / 2 ^ 39 : ℚ) ≤ numerical32 sl.alpha ∧
        numerical32 sl.alpha ≤ 1 / 8) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · unfold firstLoopSlot
    have hOne0 : Binary32.one.magnitudeEq 0 = false := by decide
    simp only [hOne0, Bool.false_eq_true, ↓reduceIte]
    have hZ : (Slot.initial defaultControlConfig).z.value = Binary32.zero := rfl
    have hMZ : (Binary32.zero.mul decay).Finite ∧ numerical32 (Binary32.zero.mul decay) = 0 := by
      have hF := b32_mul_finite_of_abs_le .zero decay binary32_zero_finite hDecF
        (by rw [binary32_zero_numerical, zero_mul, abs_zero]; exact q_zero_le_64)
      have hR := binary32_mul_roundNearestEven .zero decay binary32_zero_finite hDecF hF
      rw [binary32_zero_numerical, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
      exact ⟨hF, Rat.cast_eq_zero.mp hR⟩
    have hC : defaultControlConfig.traceBound.range.Contains (Binary32.zero.mul decay) :=
      ⟨hMZ.1,
        (numerical32_order _ _ defaultControlConfig.traceBound.range.lowerFinite hMZ.1).mp
          (by rw [traceBound_lower_num, hMZ.2]; exact neg_nonpos.mpr (q_nn 1024)),
        (numerical32_order _ _ hMZ.1 defaultControlConfig.traceBound.range.upperFinite).mp
          (by rw [traceBound_upper_num, hMZ.2]; exact q_nn 1024)⟩
    rw [hZ, Bounded32.projectSymmetric]
    change numerical32 ((Binary32.zero.mul decay).project
      defaultControlConfig.traceBound.range.upper) = 0
    rw [defaultControlConfig.traceBound.symmetric_project_identity _ hC]
    exact hMZ.2
  · set sl := firstLoopSlot defaultControlConfig delta .zero decay .one
      (Slot.initial defaultControlConfig)
    rw [sl.alphaEq]
    exact defaultAlpha_range_bounds sl.beta

private theorem b32_c42_fin : (⟨0x2a800000⟩ : Binary32).Finite := by decide
private theorem b32_c42_num : numerical32 (⟨0x2a800000⟩ : Binary32) = 1 / 2 ^ 42 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-65 : Int) = 1 / 2 ^ 42
  rw [one_mul, show (8388608 : ℚ) = (2 : ℚ) ^ (23 : Int) by norm_num,
    ← zpow_add₀ (by decide : (2 : ℚ) ≠ 0), show (23 : Int) + -65 = -(42 : Int) by decide,
    zpow_neg, one_div]; rfl

private theorem b32_c4_fin : (⟨0x3e800000⟩ : Binary32).Finite := by decide
private theorem b32_c4_num : numerical32 (⟨0x3e800000⟩ : Binary32) = 1 / 4 :=
  q_sf_pows.2.2.2.2.2.2.2.2.2.2.2.1

private theorem b32_c55p_fin : (⟨0x24000000⟩ : Binary32).Finite := by decide
private theorem b32_c55p_num : numerical32 (⟨0x24000000⟩ : Binary32) = 1 / 2 ^ 55 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-78 : Int) = 1 / 2 ^ 55
  rw [one_mul, show (8388608 : ℚ) = (2 : ℚ) ^ (23 : Int) by norm_num,
    ← zpow_add₀ (by decide : (2 : ℚ) ≠ 0), show (23 : Int) + -78 = -(55 : Int) by decide,
    zpow_neg, one_div]; rfl

private theorem b32_c55n_fin : (⟨0xa4000000⟩ : Binary32).Finite := by decide
private theorem b32_c55n_num : numerical32 (⟨0xa4000000⟩ : Binary32) = -(1 / 2 ^ 55) := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-78 : Int) = -(1 / 2 ^ 55)
  rw [neg_one_mul, neg_mul, show (8388608 : ℚ) = (2 : ℚ) ^ (23 : Int) by norm_num,
    ← zpow_add₀ (by decide : (2 : ℚ) ≠ 0), show (23 : Int) + -78 = -(55 : Int) by decide,
    zpow_neg, one_div]; rfl

private theorem b32_c4096p_fin : (⟨0x39800000⟩ : Binary32).Finite := by decide
private theorem b32_c4096p_num : numerical32 (⟨0x39800000⟩ : Binary32) = 1 / 4096 :=
  q_sf_pows.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem b32_c4096n_fin : (⟨0xb9800000⟩ : Binary32).Finite := by decide
private theorem b32_c4096n_num : numerical32 (⟨0xb9800000⟩ : Binary32) = -(1 / 4096) :=
  q_sf_pows.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem defaultEta_div_self_sat :
    Acorn.Poly.unitInterval.saturate (defaultControlConfig.eta.div defaultControlConfig.eta) =
    Binary32.one := by decide

theorem wireStep_control_slot0_trace {w : WireInterface} (seed : UInt64)
    (phi : Vector Binary32 (AgentConfig.forWire w).controlDim)
    (hPhiLat : ∀ j : Fin (AgentConfig.forWire w).latentDim,
      controlLatentRange.Contains (phi.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
    (hPhiBias : phi.get ⟨(AgentConfig.forWire w).latentDim,
      Nat.lt_succ_self _⟩ = Binary32.one)
    (mask : ActionMask w.iface.maxActions) (a0 : Fin w.iface.maxActions.word.toNat)
    (reward targetProb behaviorProb : Binary32) :
    let cfg := AgentConfig.forWire w
    let ctrl1 := ((State.initial cfg seed).control.step
      ⟨phi, mask, a0, reward, cfg.sarsaCfg.td.gamma.value, targetProb, behaviorProb⟩).1
    (∀ a : Fin w.iface.maxActions.word.toNat, a ≠ a0 →
      numerical32 ((ctrl1.heads.get a).slots.get ⟨0, cfg.controlDimPos⟩).z.value = 0) ∧
    (phi.get ⟨0, cfg.controlDimPos⟩ = Binary32.zero →
      numerical32 ((ctrl1.heads.get a0).slots.get ⟨0, cfg.controlDimPos⟩).z.value = 0) ∧
    ((1 / 5000 : ℚ) ≤ |numerical32 (phi.get ⟨0, cfg.controlDimPos⟩)| →
      0 < |numerical32 ((ctrl1.heads.get a0).slots.get ⟨0, cfg.controlDimPos⟩).z.value|) := by
  let cfg := AgentConfig.forWire w
  have hPhiAll :
      ∀ i : Fin cfg.controlDim, (phi.get i).Finite ∧ |numerical32 (phi.get i)| ≤ 1 := by
    intro i
    by_cases hi : i.val < cfg.latentDim
    · have hC := hPhiLat ⟨i.val, hi⟩
      exact ⟨hC.1, le_trans (controlLatentRange_abs_le _ hC)
        (q_div_le_nat 1 16 1 (by decide) (by decide))⟩
    · have hEq : i = ⟨cfg.latentDim, Nat.lt_succ_self _⟩ := by
        ext; dsimp only; have hLt := i.isLt; change i.val < cfg.latentDim + 1 at hLt; omega
      rw [hEq, hPhiBias]
      exact ⟨binary32_one_finite, by rw [binary32_one_numerical, abs_one]⟩
  let s0 := (State.initial cfg seed).control
  let decay := (Acorn.Poly.unitInterval.saturate cfg.sarsaCfg.td.gamma.value).mul
    (traceCoeff cfg.sarsaCfg.traceMode cfg.sarsaCfg.td.lambda.value targetProb behaviorProb)
  have hDecF : decay.Finite :=
    (mul32_unit_exact _ _ (Acorn.Poly.unitInterval.saturate_contains _)
      (traceCoeff_contains _ _ _ _)).1.1
  set delta := tdError reward cfg.sarsaCfg.td.gamma.value
    (sarsaBootstrapCosted cfg.sarsaCfg.traceMode cfg.sarsaCfg.targetEpsilon
      (s0.predictAllCosted phi).val mask a0).val s0.vOld.value
  let credited := (CostedWith.mapVector
    (fun head => head.firstLoopCosted delta s0.vDelta.value decay .one) s0.heads).val
  have hCredSlotAll : ∀ (a : Fin w.iface.maxActions.word.toNat) (i : Fin cfg.controlDim),
      let sl := (credited.get a).slots.get i
      numerical32 sl.z.value = 0 ∧
      (sl.alpha.Finite ∧ (1 / 2 ^ 39 : ℚ) ≤ numerical32 sl.alpha ∧
        numerical32 sl.alpha ≤ 1 / 8) := fun a i => by
    have hG : (credited.get a).slots.get i =
        firstLoopSlot defaultControlConfig delta .zero decay .one
          (Slot.initial defaultControlConfig) := by
      have hM : credited.get a =
          ((s0.heads.get ⟨a.val, a.isLt⟩).firstLoopCosted delta
            s0.vDelta.value decay .one).val := by
        let a' : Fin cfg.maxActions.word.toNat := ⟨a.val, a.isLt⟩
        change credited.get a' =
          ((s0.heads.get a').firstLoopCosted delta s0.vDelta.value decay .one).val
        unfold credited; rw [CostedWith.mapVector_val, vec_get_map]
      rw [hM]
      have hS0 : s0 =
          RealSwiftSarsaState.initial defaultSarsaConfig cfg.controlDim cfg.maxActions :=
        State.initial_control cfg seed
      have hH : s0.heads.get ⟨a.val, a.isLt⟩ =
          RealSwiftTdState.initial defaultControlConfig cfg.controlDim := by
        rw [hS0]; exact Vector.getElem_replicate a.isLt
      have hV : s0.vDelta.value = Binary32.zero := by rw [hS0]; rfl
      rw [hH, hV]
      unfold RealSwiftTdState.firstLoopCosted
      simp only [CostedWith.bind_val, CostedWith.pure_val, CostedWith.mapVector_val,
        CostedWith.op_val]
      rw [vec_get_map]
      unfold RealSwiftTdState.initial; dsimp only
      change firstLoopSlot defaultControlConfig delta Binary32.zero decay Binary32.one
        ((Vector.replicate cfg.controlDim (Slot.initial defaultControlConfig)).get i) = _
      rw [vec_get_replicate]
    dsimp only; rw [hG]; exact wire_firstLoopSlot_initial delta decay hDecF
  have hCredSlot := hCredSlotAll a0
  set ha0 := credited.get a0
  have hTau : (ha0.rateSumCosted phi).val.Finite ∧
      0 ≤ numerical32 (ha0.rateSumCosted phi).val ∧
      numerical32 (ha0.rateSumCosted phi).val ≤ 1 / 2 := by
    unfold RealSwiftTdState.rateSumCosted dotReduce32Costed dotReduce64Costed
    simp only [CostedWith.bind_val, CostedWith.finRange_val,
      CostedWith.foldl_val, CostedWith.op_val]
    let biasIdx : Fin cfg.controlDim := ⟨cfg.latentDim, Nat.lt_succ_self _⟩
    have hFold : ∀ (items : List (Fin cfg.controlDim)) (acc : Binary64),
        acc.Finite → 0 ≤ numerical64 acc →
        numerical64 acc + (items.length : ℚ) * (1 / 4) ≤ 10 →
        items.Nodup →
        let out := items.foldl (fun s idx =>
          s.add ((Conversion.widen (ha0.slots.get idx).alpha).mul
            ((Conversion.widen (phi.get idx)).mul (Conversion.widen (phi.get idx))))) acc
        out.Finite ∧ 0 ≤ numerical64 out ∧
          numerical64 out ≤ numerical64 acc +
            (if biasIdx ∈ items then 1 / 8 + 1 / 1000000 else 0) +
            (items.length : ℚ) * (1 / 2000) := by
      intro items; induction items with
      | nil =>
        intro acc hF h0 _ _
        exact ⟨hF, h0, by simp only [List.foldl_nil, List.not_mem_nil, ↓reduceIte, add_zero,
          List.length_nil, Nat.cast_zero, zero_mul, le_refl]⟩
      | cons idx rest ih =>
        intro acc hF h0 hBud hNd
        rw [List.nodup_cons] at hNd; rw [List.foldl_cons]
        have hW := Conversion.widen_finite _ (hPhiAll idx).1
        have hWN := numerical_widen_exact _ (hPhiAll idx).1
        have hSqProdLe : numerical32 (phi.get idx) * numerical32 (phi.get idx) ≤ 1 := by
          have hS := mul_le_mul (hPhiAll idx).2 (hPhiAll idx).2 (abs_nonneg _) zero_le_one
          rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _), one_mul] at hS; exact hS
        have hSq := binary64_mul_finite_error _ _ hW hW (by
          rw [hWN, abs_of_nonneg (mul_self_nonneg _)]; exact le_trans hSqProdLe q_one_le_4096)
        set sq := (Conversion.widen (phi.get idx)).mul (Conversion.widen (phi.get idx))
        have hSqNN : 0 ≤ numerical64 sq := by
          have hR : (0 : ℝ) ≤ (numerical64 sq : ℝ) := by
            rw [binary64_mul_roundNearestEven _ _ hW hW hSq.1,
              ← roundNearestEven_zero Format.binary64]
            exact roundNearestEven_mono Format.binary64 (mul_self_nonneg _)
          exact Rat.cast_nonneg.mp hR
        have hSqE := hSq.2; rw [hWN] at hSqE
        have hSqHi : numerical64 sq ≤ 1 + 1 / 137438953472 :=
          le_trans (q_add_le_of_abs hSqE) (add_le_add hSqProdLe le_rfl)
        have hAl := (hCredSlot idx).2
        have hAlNN : 0 ≤ numerical32 (ha0.slots.get idx).alpha :=
          le_trans q_sf_misc.2.2.2.2.2.2.2.2.2.2.1 hAl.2.1
        have hWAl := Conversion.widen_finite _ hAl.1
        have hWNAl := numerical_widen_exact _ hAl.1
        have hAlSqLe : numerical32 (ha0.slots.get idx).alpha * numerical64 sq ≤
            (1 / 8 : ℚ) * (1 + 1 / 137438953472) :=
          mul_le_mul hAl.2.2 hSqHi hSqNN (q_div_nn 1 8)
        have hTerm := binary64_mul_finite_error _ sq hWAl hSq.1 (by
          rw [hWNAl, abs_of_nonneg (mul_nonneg hAlNN hSqNN)]
          exact le_trans hAlSqLe q_sf_misc.2.2.2.2.2.2.2.2.2.1)
        set term := (Conversion.widen (ha0.slots.get idx).alpha).mul sq
        have hTermNN : 0 ≤ numerical64 term :=
          b64_mul_nonneg_num _ sq hWAl hSq.1 hTerm.1 (by rw [hWNAl]; exact hAlNN) hSqNN
        have hTermE := hTerm.2; rw [hWNAl] at hTermE
        have hTermHi : numerical64 term ≤ 1 / 8 + 1 / 10000000 :=
          le_trans (q_add_le_of_abs hTermE) (le_trans (add_le_add hAlSqLe le_rfl) q_sf_bounds2.2.1)
        have hAccLe10 : numerical64 acc ≤ 10 :=
          le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (q_div_nn 1 4))) hBud
        have hA := binary64_add_finite_error acc term hF hTerm.1 (by
          rw [abs_of_nonneg (add_nonneg h0 hTermNN)]
          exact le_trans (add_le_add hAccLe10 hTermHi) q_sf_bounds2.2.2.1)
        have hANN : 0 ≤ numerical64 (acc.add term) :=
          b64_add_nonneg_num acc term hF hTerm.1 hA.1 h0 hTermNN
        have hAE := q_add_le_of_abs hA.2
        have hStepHi : numerical64 (acc.add term) ≤
            numerical64 acc + (if idx = biasIdx then 1 / 8 + 1 / 1000000 else 1 / 2000) := by
          by_cases hBias : idx = biasIdx
          · simp only [hBias, ↓reduceIte]
            have h1 := le_trans hAE (add_le_add (add_le_add le_rfl hTermHi) le_rfl)
            rw [add_assoc] at h1
            exact le_trans h1 (add_le_add le_rfl q_sf_bounds2.2.2.2.1)
          · simp only [hBias, ↓reduceIte]
            have hLt : idx.val < cfg.latentDim := by
              have h := idx.isLt; unfold AgentConfig.controlDim at h
              have hNe : idx.val ≠ cfg.latentDim := fun he => hBias (Fin.ext he)
              omega
            have hAbs16 : |numerical32 (phi.get idx)| ≤ 1 / 16 :=
              controlLatentRange_abs_le _ (hPhiLat ⟨idx.val, hLt⟩)
            have hSqSProd : numerical32 (phi.get idx) * numerical32 (phi.get idx) ≤ 1 / 256 := by
              have hS := mul_le_mul hAbs16 hAbs16 (abs_nonneg _) q_zero_le_16th
              rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _), q_sf_misc.2.2.1] at hS
              exact hS
            have hSqS : numerical64 sq ≤ 1 / 256 + 1 / 137438953472 :=
              le_trans (q_add_le_of_abs hSqE) (add_le_add hSqSProd le_rfl)
            have hM := mul_le_mul hAl.2.2 hSqS hSqNN (q_div_nn 1 8)
            have hTermS : numerical64 term ≤ (1 / 8 : ℚ) * (1 / 256 + 1 / 137438953472) +
                1 / 137438953472 := le_trans (q_add_le_of_abs hTermE) (add_le_add hM le_rfl)
            have h1 := le_trans hAE (add_le_add (add_le_add le_rfl hTermS) le_rfl)
            rw [add_assoc] at h1
            exact le_trans h1 (add_le_add le_rfl q_sf_bounds2.2.2.2.2.1)
        have hLen : ((idx :: rest).length : ℚ) = (rest.length : ℚ) + 1 := by
          rw [List.length_cons, Nat.cast_add, Nat.cast_one]
        have hStepQuarter : numerical64 (acc.add term) ≤ numerical64 acc + 1 / 4 := by
          by_cases hBias : idx = biasIdx
          · simp only [hBias, ↓reduceIte] at hStepHi
            exact le_trans hStepHi (add_le_add le_rfl q_sf_bounds2.2.2.2.2.2.1)
          · simp only [hBias, ↓reduceIte] at hStepHi
            exact le_trans hStepHi (add_le_add le_rfl
              (q_div_le_div 1 2000 1 4 (by decide) (by decide) (by decide)))
        have hBudNext : numerical64 (acc.add term) + (rest.length : ℚ) * (1 / 4) ≤ 10 := by
          rw [hLen, add_mul, one_mul, ← add_assoc] at hBud
          have h1 := add_le_add hStepQuarter (le_refl ((rest.length : ℚ) * (1 / 4)))
          rw [add_right_comm] at h1
          exact le_trans h1 hBud
        have hRec := ih _ hA.1 hANN hBudNext hNd.2
        refine ⟨hRec.1, hRec.2.1, ?_⟩
        rw [hLen, add_mul, one_mul]
        simp only [List.mem_cons]
        by_cases hBias : idx = biasIdx
        · subst hBias
          simp only [true_or, ↓reduceIte, hNd.1, add_zero] at hStepHi hRec ⊢
          have h1 := le_trans hRec.2.2 (add_le_add hStepHi le_rfl)
          exact le_trans h1 (add_le_add le_rfl (le_add_of_nonneg_right (q_div_nn 1 2000)))
        · have hNe : biasIdx ≠ idx := Ne.symm hBias
          simp only [hBias, hNe, false_or, ↓reduceIte] at hStepHi hRec ⊢
          have h1 := le_trans hRec.2.2 (add_le_add (add_le_add hStepHi le_rfl) le_rfl)
          rw [add_right_comm (numerical64 acc) (1 / 2000 : ℚ), add_assoc,
            add_comm (1 / 2000 : ℚ)] at h1
          exact h1
    have h17 : (cfg.controlDim : ℚ) = 17 := by
      change ((17 : Nat) : ℚ) = 17; exact Nat.cast_ofNat
    let tau64 := (List.finRange cfg.controlDim).foldl (fun s idx =>
      s.add ((Conversion.widen (ha0.slots.get idx).alpha).mul
        ((Conversion.widen (phi.get idx)).mul (Conversion.widen (phi.get idx)))))
      (Binary64.ofUInt64 0)
    have h0 := hFold (List.finRange cfg.controlDim) (Binary64.ofUInt64 0) b64OfZero_fin
      (by rw [b64OfZero_num])
      (by rw [b64OfZero_num, List.length_finRange, h17, zero_add]; exact q_sf_bounds2.2.2.2.2.2.2.1)
      (List.nodup_finRange _)
    rw [List.length_finRange, b64OfZero_num, zero_add, h17] at h0
    simp only [List.mem_finRange, ↓reduceIte] at h0
    have hTauHalf : (1 / 8 : ℚ) + 1 / 1000000 + 17 * (1 / 2000) ≤ 1 / 2 :=
      le_trans (le_add_of_nonneg_right (q_div_nn 1 1048576)) q_sf_bounds2.2.2.2.2.2.2.2.1
    have hNF := narrow_error_of_abs_le tau64 h0.1 (by
      rw [abs_of_nonneg h0.2.1]
      exact le_trans h0.2.2 (le_trans hTauHalf (q_div_le_nat 1 2 16 (by decide) (by decide))))
    have hNN : 0 ≤ numerical32 (Conversion.narrow tau64) :=
      narrow_nonneg_num tau64 h0.1 hNF.1 h0.2.1
    exact ⟨hNF.1, hNN, le_trans (q_add_le_of_abs hNF.2)
      (le_trans (add_le_add h0.2.2 le_rfl) q_sf_bounds2.2.2.2.2.2.2.2.1)⟩
  have hTDot : (ha0.traceDotCosted phi).val.Finite ∧
      numerical32 (ha0.traceDotCosted phi).val = 0 := by
    unfold RealSwiftTdState.traceDotCosted dotReduce32Costed dotReduce64Costed
    simp only [CostedWith.bind_val, CostedWith.finRange_val,
      CostedWith.foldl_val, CostedWith.op_val]
    have hFold : ∀ (items : List (Fin cfg.controlDim)) (acc : Binary64),
        acc.Finite → numerical64 acc = 0 →
        (items.foldl (fun s idx => s.add
          ((Conversion.widen (ha0.slots.get idx).z.value).mul
            (Conversion.widen (phi.get idx)))) acc).Finite ∧
        numerical64 (items.foldl (fun s idx => s.add
          ((Conversion.widen (ha0.slots.get idx).z.value).mul
            (Conversion.widen (phi.get idx)))) acc) = 0 := by
      intro items; induction items with
      | nil => intro acc hF h0; exact ⟨hF, h0⟩
      | cons idx rest ih =>
        intro acc hF h0; rw [List.foldl_cons]
        have hM := b64_mul_zero_l _ _ (Conversion.widen_finite _ (ha0.slots.get idx).z.legal.1)
          (Conversion.widen_finite _ (hPhiAll idx).1)
          (by rw [numerical_widen_exact _ (ha0.slots.get idx).z.legal.1, (hCredSlot idx).1])
        have hA := b64_add_zero_l _ _ hF hM.1 h0 (by rw [hM.2, abs_zero]; exact q_nn 4000)
        exact ih _ hA.1 (hA.2.trans hM.2)
    have h64 := hFold (List.finRange cfg.controlDim) (Binary64.ofUInt64 0)
      b64OfZero_fin b64OfZero_num
    exact narrow_zero_of_num64 _ h64.1 h64.2
  have hOneSubT : Binary32.one.sub (defaultControlConfig.valueBound.range.saturate
      (ha0.traceDotCosted phi).val) = Binary32.one := by
    have hC : defaultControlConfig.valueBound.range.Contains (ha0.traceDotCosted phi).val :=
      ⟨hTDot.1,
        (numerical32_order _ _ defaultControlConfig.valueBound.range.lowerFinite hTDot.1).mp
          (by rw [valueBound_lower_num, hTDot.2]; exact neg_nonpos.mpr (q_nn 1024)),
        (numerical32_order _ _ hTDot.1 defaultControlConfig.valueBound.range.upperFinite).mp
          (by rw [valueBound_upper_num, hTDot.2]; exact q_nn 1024)⟩
    rw [defaultControlConfig.valueBound.range.saturate_identity _ hC]
    rcases b32_eq_zero_or_negZero _ hTDot.1 hTDot.2 with h0 | h0 <;> rw [h0] <;> decide
  set tau := (ha0.rateSumCosted phi).val
  have hTauNotNeg : tau.less Binary32.zero = false := by
    rw [numerical32_less tau .zero hTau.1 binary32_zero_finite, decide_eq_false_iff_not,
      binary32_zero_numerical]
    exact not_lt.mpr hTau.2.1
  have hScaleBounds : let denom :=
        if defaultControlConfig.eta.less tau then tau else defaultControlConfig.eta
      let scale := unitInterval.saturate (defaultControlConfig.eta.div denom)
      scale.Finite ∧ (1 / 6 : ℚ) ≤ numerical32 scale ∧ numerical32 scale ≤ 1 := by
    dsimp only
    by_cases hGt : defaultControlConfig.eta.less tau = true
    · simp only [hGt, ↓reduceIte]
      have hEtaF : defaultControlConfig.eta.Finite := defaultControlConfig.etaFinite
      have hEtaV : numerical32 defaultControlConfig.eta = 13421773 / 134217728 := defaultEta_num
      have hTauPos : 13421773 / 134217728 < numerical32 tau := by
        have h := of_decide_eq_true ((numerical32_less _ _ hEtaF hTau.1).symm.trans hGt)
        rwa [hEtaV] at h
      have hTauGt0 : 0 < numerical32 tau :=
        lt_trans (q_div_pos 13421773 134217728 (by decide) (by decide)) hTauPos
      have hRatioLo : (1 / 5 : ℚ) - 1 / 1000 ≤
          numerical32 defaultControlConfig.eta / numerical32 tau := by
        rw [le_div_iff₀ hTauGt0, hEtaV]
        exact le_trans (mul_le_mul_of_nonneg_left hTau.2.2
          (sub_nonneg.mpr (q_div_le_div 1 1000 1 5 (by decide) (by decide) (by decide))))
          q_sf_bounds2.2.2.2.2.2.2.2.2.1
      have hRatioHi : numerical32 defaultControlConfig.eta / numerical32 tau ≤ 1 := by
        rw [div_le_iff₀ hTauGt0, one_mul, hEtaV]; exact le_of_lt hTauPos
      have hDiv := b32_div_finite_error_small defaultControlConfig.eta tau hEtaF hTau.1
        (ne_of_gt hTauGt0)
        (by rw [abs_of_nonneg (div_nonneg (by rw [hEtaV]; exact q_div_nn 13421773 134217728)
              (le_of_lt hTauGt0))]
            exact le_trans hRatioHi (q_le_nat 1 2 (by decide)))
      have hSatC := Acorn.Poly.unitInterval.saturate_contains (defaultControlConfig.eta.div tau)
      have hSatHi :
          numerical32
            (Acorn.Poly.unitInterval.saturate (defaultControlConfig.eta.div tau)) ≤ 1 := by
        have h1 := (numerical32_order _ Acorn.Poly.unitInterval.upper hSatC.1
          Acorn.Poly.unitInterval.upperFinite).mpr hSatC.2.2
        rw [show numerical32 Acorn.Poly.unitInterval.upper = 1 from binary32_one_numerical] at h1
        exact h1
      have hSatLo : (1 / 6 : ℚ) ≤
          numerical32 (Acorn.Poly.unitInterval.saturate (defaultControlConfig.eta.div tau)) := by
        have hDVLo : (1 / 6 : ℚ) ≤ numerical32 (defaultControlConfig.eta.div tau) :=
          le_trans q_sf_bounds2.2.2.2.2.2.2.2.2.2.1
            (le_trans (sub_le_sub_right hRatioLo _) (q_sub_le_of_abs hDiv.2))
        by_cases hOver1 : numerical32 (defaultControlConfig.eta.div tau) ≤ 1
        · have hCont : Acorn.Poly.unitInterval.Contains (defaultControlConfig.eta.div tau) :=
            ⟨hDiv.1, (numerical32_order _ _ Acorn.Poly.unitInterval.lowerFinite hDiv.1).mp (by
                rw [show numerical32 Acorn.Poly.unitInterval.lower = 0 from binary32_zero_numerical]
                exact le_trans (q_div_nn 1 6) hDVLo),
              (numerical32_order _ _ hDiv.1 Acorn.Poly.unitInterval.upperFinite).mp (by
                rw [show numerical32 Acorn.Poly.unitInterval.upper = 1 from binary32_one_numerical]
                exact hOver1)⟩
          rw [Acorn.Poly.unitInterval.saturate_identity _ hCont]; exact hDVLo
        · have hGt1 :
              Acorn.Poly.unitInterval.upper.less (defaultControlConfig.eta.div tau) = true := by
            rw [numerical32_less _ _ Acorn.Poly.unitInterval.upperFinite hDiv.1, decide_eq_true_eq,
              show numerical32 Acorn.Poly.unitInterval.upper = 1 from binary32_one_numerical]
            exact lt_of_not_ge hOver1
          have hNotLo :
              (defaultControlConfig.eta.div tau).less Acorn.Poly.unitInterval.lower = false := by
            rw [numerical32_less _ _ hDiv.1 Acorn.Poly.unitInterval.lowerFinite,
              decide_eq_false_iff_not,
              show numerical32 Acorn.Poly.unitInterval.lower = 0 from binary32_zero_numerical]
            exact not_lt.mpr (le_trans (q_div_nn 1 6) hDVLo)
          have hNN : (defaultControlConfig.eta.div tau).isNaN = false :=
            Binary32.finite_not_nan _ hDiv.1
          have hEq1 :
              Acorn.Poly.unitInterval.saturate (defaultControlConfig.eta.div tau) =
                Binary32.one := by
            unfold Interval32.saturate
            rw [Binary32.saturate_eq_less, hNN, Bool.false_or, hNotLo, hGt1]
            rfl
          rw [hEq1, binary32_one_numerical]
          exact q_div_le_nat 1 6 1 (by decide) (by decide)
      exact ⟨hSatC.1, hSatLo, hSatHi⟩
    · simp only [Bool.eq_false_iff.mpr hGt, Bool.false_eq_true, ↓reduceIte]
      rw [defaultEta_div_self_sat]
      exact ⟨binary32_one_finite,
        by rw [binary32_one_numerical]; exact q_div_le_nat 1 6 1 (by decide) (by decide),
        by rw [binary32_one_numerical]⟩
  have hOtherZero : ∀ a : Fin w.iface.maxActions.word.toNat, a ≠ a0 →
      let ctrl1 := (s0.step
        ⟨phi, mask, a0, reward, cfg.sarsaCfg.td.gamma.value, targetProb, behaviorProb⟩).1
      numerical32 ((ctrl1.heads.get a).slots.get ⟨0, cfg.controlDimPos⟩).z.value = 0 := by
    intro a hNe
    dsimp only
    unfold RealSwiftSarsaState.step RealSwiftSarsaState.stepCosted
    simp only [CostedWith.bind_val, CostedWith.op_val]
    have hNeVal : a0.val ≠ a.val := fun h => hNe (Fin.ext h.symm)
    have hSet : ((credited.set a0.val ((ha0.secondLoopCosted phi).val.1) a0.isLt).get a) =
        credited.get a := Vector.getElem_set_ne a0.isLt a.isLt hNeVal
    change numerical32
      ((((credited.set a0.val ((ha0.secondLoopCosted phi).val.1) a0.isLt).get a).slots.get
        ⟨0, cfg.controlDimPos⟩).z.value) = 0
    rw [hSet]
    exact (hCredSlotAll a ⟨0, cfg.controlDimPos⟩).1
  have hZ0Eq : let ctrl1 := (s0.step
        ⟨phi, mask, a0, reward, cfg.sarsaCfg.td.gamma.value, targetProb, behaviorProb⟩).1
      let denom := if defaultControlConfig.eta.less tau then tau else defaultControlConfig.eta
      let scale := unitInterval.saturate (defaultControlConfig.eta.div denom)
      ((ctrl1.heads.get a0).slots.get ⟨0, cfg.controlDimPos⟩).z.value =
        (secondLoopSlot defaultControlConfig
          (!decide tau.Finite || tau.less .zero || defaultControlConfig.eta.less tau)
          scale Binary32.one (ha0.slots.get ⟨0, cfg.controlDimPos⟩)
          (phi.get ⟨0, cfg.controlDimPos⟩)).z.value := by
    dsimp only
    unfold RealSwiftSarsaState.step RealSwiftSarsaState.stepCosted
    simp only [CostedWith.bind_val, CostedWith.op_val]
    have hSet : ((credited.set a0.val ((ha0.secondLoopCosted phi).val.1) a0.isLt).get a0) =
        (ha0.secondLoopCosted phi).val.1 := Vector.getElem_set_self a0.isLt
    change (((credited.set a0.val ((ha0.secondLoopCosted phi).val.1) a0.isLt).get a0).slots.get
      ⟨0, cfg.controlDimPos⟩).z.value = _
    rw [hSet]
    unfold RealSwiftTdState.secondLoopCosted
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.mapFinIdx_val]
    rw [vec_get_mapFinIdx]
    change (secondLoopSlot defaultControlConfig
      (!decide tau.Finite || tau.less Binary32.zero || defaultControlConfig.eta.less tau)
      (if (!decide tau.Finite || tau.less Binary32.zero) = true then Binary32.zero
       else Acorn.Poly.unitInterval.saturate (defaultControlConfig.eta.div
         (if defaultControlConfig.eta.less tau = true then tau else defaultControlConfig.eta)))
      (Binary32.one.sub (defaultControlConfig.valueBound.range.saturate
        (ha0.traceDotCosted phi).val))
      (ha0.slots.get ⟨0, cfg.controlDimPos⟩) (phi.get ⟨0, cfg.controlDimPos⟩)).z.value = _
    rw [hOneSubT]
    simp only [decide_eq_true hTau.1, hTauNotNeg, Bool.not_true, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte]
  refine ⟨hOtherZero, ?_, ?_⟩
  · rw [hZ0Eq]
    intro hPhi0
    unfold secondLoopSlot
    rw [hPhi0]
    have hZ : (b32IsZero Binary32.zero || !decide Binary32.zero.Finite) = true := by decide
    simp only [hZ, ↓reduceIte]
    exact (hCredSlot ⟨0, cfg.controlDimPos⟩).1
  · rw [hZ0Eq]
    set denom := if defaultControlConfig.eta.less tau then tau else defaultControlConfig.eta
    set scale := Acorn.Poly.unitInterval.saturate (defaultControlConfig.eta.div denom)
    intro hPhiGe
    unfold secondLoopSlot
    have hPhiF : (phi.get ⟨0, cfg.controlDimPos⟩).Finite :=
      (hPhiAll ⟨0, cfg.controlDimPos⟩).1
    have hNotZ : b32IsZero (phi.get ⟨0, cfg.controlDimPos⟩) = false := by
      change (phi.get ⟨0, cfg.controlDimPos⟩).magnitudeEq 0 = false
      rw [Binary32.magnitudeEq_exact, beq_eq_false_iff_ne]
      intro hMag0
      have h0 : numerical32 (phi.get ⟨0, cfg.controlDimPos⟩) = 0 := by
        have hZ : (0 : UInt32).toNat = 0 := rfl
        rw [numerical32_fieldUnits _ hPhiF, hMag0, hZ, fieldUnits_zero]
        simp only [Nat.cast_zero, mul_zero, zero_mul]
      rw [h0, abs_zero] at hPhiGe
      exact not_lt_of_ge hPhiGe (q_div_pos 1 5000 (by decide) (by decide))
    simp only [hNotZ, decide_eq_true hPhiF, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte]
    have hAl := (hCredSlot ⟨0, cfg.controlDimPos⟩).2
    have hScNN : 0 ≤ numerical32 scale := le_trans (q_div_nn 1 6) hScaleBounds.2.1
    have hAlNN : 0 ≤ numerical32 (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha :=
      le_trans q_sf_misc.2.2.2.2.2.2.2.2.2.2.1 hAl.2.1
    have hScAlHi :
        numerical32 scale * numerical32 (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha ≤
          1 / 8 :=
      le_trans (mul_le_mul hScaleBounds.2.2 hAl.2.2 hAlNN zero_le_one) (by rw [one_mul])
    have hSAF : (scale.mul (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha).Finite :=
      b32_mul_finite_of_abs_le scale (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha
        hScaleBounds.1 hAl.1
        (by rw [abs_of_nonneg (mul_nonneg hScNN hAlNN)]
            exact le_trans hScAlHi (q_div_le_nat 1 8 64 (by decide) (by decide)))
    have hSALo : (1 / 2 ^ 42 : ℚ) ≤
        numerical32 (scale.mul (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha) := by
      have hR := binary32_mul_roundNearestEven scale _ hScaleBounds.1 hAl.1 hSAF
      have hP : (1 / 2 ^ 42 : ℚ) ≤
          numerical32 scale * numerical32 (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha :=
        le_trans q_sf_bounds2.2.2.2.2.2.2.2.2.2.2.1
          (mul_le_mul hScaleBounds.2.1 hAl.2.1 q_sf_misc.2.2.2.2.2.2.2.2.2.2.1 hScNN)
      have hM := roundNearestEven_mono Format.binary32
        (show (numerical32 (⟨0x2a800000⟩ : Binary32) : ℝ) ≤
            (numerical32 scale : ℝ) *
              (numerical32 (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha : ℝ) from by
          rw [b32_c42_num, ← Rat.cast_mul]; exact Rat.cast_le.mpr hP)
      rw [roundNearestEven_exact32 ⟨0x2a800000⟩ b32_c42_fin, b32_c42_num, ← hR] at hM
      exact Rat.cast_le.mp hM
    have hSAHi :
        numerical32 (scale.mul (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha) ≤ 1 / 4 := by
      have hR := binary32_mul_roundNearestEven scale _ hScaleBounds.1 hAl.1 hSAF
      have hP :
          numerical32 scale * numerical32 (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha ≤
            1 / 4 :=
        le_trans hScAlHi (q_div_le_div 1 8 1 4 (by decide) (by decide) (by decide))
      have hM := roundNearestEven_mono Format.binary32
        (show (numerical32 scale : ℝ) *
              (numerical32 (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha : ℝ) ≤
            (numerical32 (⟨0x3e800000⟩ : Binary32) : ℝ) from by
          rw [b32_c4_num, ← Rat.cast_mul]; exact Rat.cast_le.mpr hP)
      rw [roundNearestEven_exact32 ⟨0x3e800000⟩ b32_c4_fin, b32_c4_num, ← hR] at hM
      exact Rat.cast_le.mp hM
    set sa := scale.mul (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha
    have hSANN : 0 ≤ numerical32 sa := le_trans q_sf_misc.2.2.2.2.2.2.2.2.2.2.2.1 hSALo
    have hSaPhiHi : |numerical32 sa * numerical32 (phi.get ⟨0, cfg.controlDimPos⟩)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hSANN]
      have h1 := mul_le_mul hSAHi (hPhiAll ⟨0, cfg.controlDimPos⟩).2 (abs_nonneg _) (q_div_nn 1 4)
      rw [mul_one] at h1
      exact le_trans h1 (q_div_le_nat 1 4 1 (by decide) (by decide))
    have hZdF : (sa.mul (phi.get ⟨0, cfg.controlDimPos⟩)).Finite :=
      b32_mul_finite_of_abs_le sa (phi.get ⟨0, cfg.controlDimPos⟩) hSAF hPhiF
        (le_trans hSaPhiHi q_one_le_64)
    set zd := sa.mul (phi.get ⟨0, cfg.controlDimPos⟩)
    have hZdPos : (1 / 2 ^ 55 : ℚ) ≤ |numerical32 zd| := by
      have hP : numerical32 (⟨0x24000000⟩ : Binary32) ≤
          |numerical32 sa * numerical32 (phi.get ⟨0, cfg.controlDimPos⟩)| := by
        rw [b32_c55p_num, abs_mul, abs_of_nonneg hSANN]
        exact le_trans q_sf_bounds2.2.2.2.2.2.2.2.2.2.2.2.1
          (mul_le_mul hSALo hPhiGe (q_div_nn 1 5000) hSANN)
      have hB := b32_mul_abs_ge_exact sa (phi.get ⟨0, cfg.controlDimPos⟩)
        ⟨0x24000000⟩ ⟨0xa4000000⟩ hSAF hPhiF hZdF b32_c55p_fin b32_c55n_fin
        (by rw [b32_c55p_num, b32_c55n_num]) hP
      rwa [b32_c55p_num] at hB
    have hZdLe : |numerical32 zd| ≤ 1 := by
      have hB := b32_mul_abs_le_exact sa (phi.get ⟨0, cfg.controlDimPos⟩)
        Binary32.one unitSigned.lower hSAF hPhiF hZdF binary32_one_finite unitSigned.lowerFinite
        (by rw [unitSigned_lower_num, binary32_one_numerical])
        (by rw [binary32_one_numerical]; exact hSaPhiHi)
      rwa [binary32_one_numerical] at hB
    have hZdOne : (zd.mul Binary32.one).Finite ∧
        numerical32 (zd.mul Binary32.one) = numerical32 zd := by
      have hF := b32_mul_finite_of_abs_le zd .one hZdF binary32_one_finite
        (by rw [binary32_one_numerical, mul_one]; exact le_trans hZdLe q_one_le_64)
      have hR := binary32_mul_roundNearestEven zd .one hZdF binary32_one_finite hF
      rw [binary32_one_numerical, Rat.cast_one, mul_one, roundNearestEven_exact32 zd hZdF] at hR
      exact ⟨hF, Rat.cast_inj.mp hR⟩
    have hAddZ :
        ((ha0.slots.get ⟨0, cfg.controlDimPos⟩).z.value.add (zd.mul Binary32.one)).Finite ∧
        numerical32 ((ha0.slots.get ⟨0, cfg.controlDimPos⟩).z.value.add (zd.mul Binary32.one)) =
          numerical32 zd := by
      have hZF := (ha0.slots.get ⟨0, cfg.controlDimPos⟩).z.legal.1
      have hZ0 := (hCredSlot ⟨0, cfg.controlDimPos⟩).1
      have hF := b32_add_finite_of_abs_le _ _ hZF hZdOne.1
        (by rw [hZ0, hZdOne.2, zero_add]; exact le_trans hZdLe q_one_le_64)
      have hR := binary32_add_roundNearestEven _ _ hZF hZdOne.1 hF
      rw [hZ0, Rat.cast_zero, zero_add, roundNearestEven_exact32 _ hZdOne.1] at hR
      exact ⟨hF, (Rat.cast_inj.mp hR).trans hZdOne.2⟩
    have hCont : defaultControlConfig.traceBound.range.Contains
        ((ha0.slots.get ⟨0, cfg.controlDimPos⟩).z.value.add (zd.mul Binary32.one)) := by
      have hB := abs_le.mp hZdLe
      exact ⟨hAddZ.1,
        (numerical32_order _ _ defaultControlConfig.traceBound.range.lowerFinite hAddZ.1).mp
          (by rw [traceBound_lower_num, hAddZ.2]
              exact le_trans (neg_le_neg (q_le_nat 1 1024 (by decide))) hB.1),
        (numerical32_order _ _ hAddZ.1 defaultControlConfig.traceBound.range.upperFinite).mp
          (by rw [traceBound_upper_num, hAddZ.2]
              exact le_trans hB.2 (q_le_nat 1 1024 (by decide)))⟩
    rw [Bounded32.projectSymmetric]
    change 0 < |numerical32
      ((((ha0.slots.get ⟨0, cfg.controlDimPos⟩).z.value.add (zd.mul Binary32.one)).project
        defaultControlConfig.traceBound.range.upper))|
    rw [defaultControlConfig.traceBound.symmetric_project_identity _ hCont, hAddZ.2]
    exact lt_of_lt_of_le q_sf_misc.2.2.2.2.2.2.2.2.2.2.2.2.1 hZdPos

theorem controlFeature0_token_lower (cfg : AgentConfig)
    (zLatent : Vector UnitScalar cfg.latentDim)
    (hz0Lo : (1 / 256 : ℚ) ≤ |numerical32 (zLatent.get ⟨0, cfg.latentDimPos⟩).value|) :
    (1 / 5000 : ℚ) ≤
      |numerical32 ((buildControlFeatures cfg zLatent).get ⟨0, cfg.controlDimPos⟩)| := by
  have hEq : (buildControlFeatures cfg zLatent).get ⟨0, cfg.controlDimPos⟩ =
      (Bounded32.project controlLatentRange
        ((zLatent.get ⟨0, cfg.latentDimPos⟩).value.mul controlLatentScale32)).value := by
    change (Vector.ofFn (controlFeatureEntry cfg zLatent))[0]'cfg.controlDimPos = _
    rw [Vector.getElem_ofFn]
    simp only [controlFeatureEntry, cfg.latentDimPos, ↓reduceDIte]
  rw [hEq]
  set z0 := (zLatent.get ⟨0, cfg.latentDimPos⟩).value
  have hz0F : z0.Finite := (zLatent.get ⟨0, cfg.latentDimPos⟩).legal.1
  have hz0B : |numerical32 z0| ≤ 1 := by
    have hC := (zLatent.get ⟨0, cfg.latentDimPos⟩).legal
    have h1 := (numerical32_order _ _ unitSigned.lowerFinite hC.1).mpr hC.2.1
    have h2 := (numerical32_order _ _ hC.1 unitSigned.upperFinite).mpr hC.2.2
    rw [unitSigned_lower_num] at h1
    rw [unitSigned_upper_num] at h2
    exact abs_le.mpr ⟨h1, h2⟩
  have hProdHi : |numerical32 z0 * numerical32 controlLatentScale32| ≤ 1 / 16 := by
    rw [abs_mul, controlLatentScale32_num, abs_of_nonneg q_zero_le_16th]
    exact le_trans (mul_le_mul_of_nonneg_right hz0B q_zero_le_16th) (by rw [one_mul])
  have hMF : (z0.mul controlLatentScale32).Finite :=
    b32_mul_finite_of_abs_le z0 controlLatentScale32 hz0F controlLatentScale32_fin
      (le_trans hProdHi (q_div_le_nat 1 16 64 (by decide) (by decide)))
  have hMLo : (1 / 5000 : ℚ) ≤ |numerical32 (z0.mul controlLatentScale32)| := by
    have hP : numerical32 (⟨0x39800000⟩ : Binary32) ≤
        |numerical32 z0 * numerical32 controlLatentScale32| := by
      rw [b32_c4096p_num, abs_mul, controlLatentScale32_num, abs_of_nonneg q_zero_le_16th]
      exact le_trans q_sf_bounds2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (mul_le_mul_of_nonneg_right hz0Lo q_zero_le_16th)
    have hB := b32_mul_abs_ge_exact z0 controlLatentScale32
      ⟨0x39800000⟩ ⟨0xb9800000⟩ hz0F controlLatentScale32_fin hMF b32_c4096p_fin b32_c4096n_fin
      (by rw [b32_c4096p_num, b32_c4096n_num]) hP
    rw [b32_c4096p_num] at hB
    exact le_trans q_sf_misc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hB
  have hMHi : |numerical32 (z0.mul controlLatentScale32)| ≤ 1 / 16 := by
    have hB := b32_mul_abs_le_exact z0 controlLatentScale32
      controlLatentRange.upper controlLatentRange.lower hz0F controlLatentScale32_fin hMF
      controlLatentRange.upperFinite controlLatentRange.lowerFinite
      (by rw [controlLatentRange_lower_num, controlLatentRange_upper_num, neg_div])
      (by rw [controlLatentRange_upper_num]; exact hProdHi)
    rwa [controlLatentRange_upper_num] at hB
  have hCont : controlLatentRange.Contains (z0.mul controlLatentScale32) := by
    have hB := abs_le.mp hMHi
    exact ⟨hMF,
      (numerical32_order _ _ controlLatentRange.lowerFinite hMF).mp
        (by rw [controlLatentRange_lower_num, neg_div]; exact hB.1),
      (numerical32_order _ _ hMF controlLatentRange.upperFinite).mp
        (by rw [controlLatentRange_upper_num]; exact hB.2)⟩
  unfold Bounded32.project; dsimp only
  rw [controlLatentRange.saturate_identity _ hCont]; exact hMLo

theorem step_exists_projection {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    let fwd := (encodeAndForwardCosted cfg state obs).val
    let out := Acorn.V2.Agent.step cfg state obs reward mask signals
    ∃ (sel : Acorn.RealSwiftTd.ActionSelection cfg.maxActions × Acorn.Rng.Xoshiro256)
      (tgt : Acorn.V2.LatentActionModel.UnitProb),
      fwd.controlFeats.get ⟨cfg.latentDim, by unfold AgentConfig.controlDim; omega⟩ =
        Binary32.one ∧
      (∀ j : Fin cfg.latentDim,
        controlLatentRange.Contains
          (fwd.controlFeats.get ⟨j.val, by unfold AgentConfig.controlDim; omega⟩)) ∧
      out.2.1.control = (state.control.step
        { features := fwd.controlFeats
          mask := mask
          action := sel.1.action
          reward := reward
          gamma := cfg.sarsaCfg.td.gamma.value
          targetProb := tgt.value
          behaviorProb := sel.1.behaviorProb.value }).1 ∧
      out.2.1.prevStep =
        some ⟨fwd.rtuFeatsFinite, fwd.zLatent, sel.1.action, sel.1.behaviorProb, tgt,
          v2OptionTargetProbs cfg mask sel.1.action⟩ := by
  have h := step_uniform_projection_of cfg state obs reward mask signals
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
  exact ⟨_, _, h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩

theorem control_ne_of_projections (w : WireInterface) (seed : UInt64)
    (mask : ActionMask w.iface.maxActions) (reward : Binary32)
    (ctrlTok ctrlEmpty : Acorn.RealSwiftTd.RealSwiftSarsaState
      (AgentConfig.forWire w).sarsaCfg (AgentConfig.forWire w).controlDim
      (AgentConfig.forWire w).maxActions)
    (featsTok featsEmpty : Vector Binary32 (AgentConfig.forWire w).controlDim)
    (aTok aEmpty : Fin w.iface.maxActions.word.toNat)
    (tpTok bpTok tpEmpty bpEmpty : Binary32)
    (hTokBias : featsTok.get ⟨(AgentConfig.forWire w).latentDim,
      by unfold AgentConfig.controlDim; omega⟩ = Binary32.one)
    (hTokLat : ∀ j : Fin (AgentConfig.forWire w).latentDim,
      controlLatentRange.Contains
        (featsTok.get ⟨j.val, by unfold AgentConfig.controlDim; omega⟩))
    (hEmptyBias : featsEmpty.get ⟨(AgentConfig.forWire w).latentDim,
      by unfold AgentConfig.controlDim; omega⟩ = Binary32.one)
    (hEmptyLat : ∀ j : Fin (AgentConfig.forWire w).latentDim,
      controlLatentRange.Contains
        (featsEmpty.get ⟨j.val, by unfold AgentConfig.controlDim; omega⟩))
    (hCtrlTok : ctrlTok = ((State.initial (AgentConfig.forWire w) seed).control.step
      { features := featsTok
        mask := mask
        action := aTok
        reward := reward
        gamma := (AgentConfig.forWire w).sarsaCfg.td.gamma.value
        targetProb := tpTok
        behaviorProb := bpTok }).1)
    (hCtrlEmpty : ctrlEmpty = ((State.initial (AgentConfig.forWire w) seed).control.step
      { features := featsEmpty
        mask := mask
        action := aEmpty
        reward := reward
        gamma := (AgentConfig.forWire w).sarsaCfg.td.gamma.value
        targetProb := tpEmpty
        behaviorProb := bpEmpty }).1)
    (hPhiTok0 : (1 / 5000 : ℚ) ≤
      |numerical32 (featsTok.get ⟨0, (AgentConfig.forWire w).controlDimPos⟩)|)
    (hPhiEmpty0 :
      featsEmpty.get ⟨0, (AgentConfig.forWire w).controlDimPos⟩ = Binary32.zero) :
    ctrlTok ≠ ctrlEmpty := by
  intro hCtrlEq
  let cfg := AgentConfig.forWire w
  have hTrTok := wireStep_control_slot0_trace (w := w) seed featsTok
    hTokLat hTokBias mask aTok reward tpTok bpTok
  have hTrEmpty := wireStep_control_slot0_trace (w := w) seed featsEmpty
    hEmptyLat hEmptyBias mask aEmpty reward tpEmpty bpEmpty
  let aTok' : Fin cfg.maxActions.word.toNat := ⟨aTok.val, aTok.isLt⟩
  have hZTokPos : 0 < |numerical32
      (((ctrlTok.heads.get aTok').slots.get ⟨0, cfg.controlDimPos⟩).z.value)| := by
    rw [hCtrlTok]; exact hTrTok.2.2 hPhiTok0
  have hZEmpty0 : numerical32
      (((ctrlEmpty.heads.get aTok').slots.get ⟨0, cfg.controlDimPos⟩).z.value) = 0 := by
    rw [hCtrlEmpty]
    by_cases hSameA : aTok = aEmpty
    · subst hSameA; exact hTrEmpty.2.1 hPhiEmpty0
    · exact hTrEmpty.1 aTok (fun hEq => hSameA hEq)
  have hSame : ((ctrlTok.heads.get aTok').slots.get ⟨0, cfg.controlDimPos⟩).z.value =
      ((ctrlEmpty.heads.get aTok').slots.get ⟨0, cfg.controlDimPos⟩).z.value := by
    rw [hCtrlEq]
  rw [hSame, hZEmpty0, abs_zero] at hZTokPos
  exact lt_irrefl 0 hZTokPos

end AcornVerif.V2.AgentV2SensitivityFloat
