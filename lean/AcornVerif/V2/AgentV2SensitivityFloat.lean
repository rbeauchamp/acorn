module

public import AcornAgentV2.Step
public import AcornContractsVerif.CurrentDivision
public import AcornVerif.V2.RealSwiftTd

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
  linarith only [h1, hSub, hy]

private theorem q_abs_le_of_sub {x y c e : ℚ} (hSub : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e := by
  have h1 := abs_sub_abs_le_abs_sub x y
  linarith only [h1, hSub, hy]

private theorem q_add_le_of_abs {a b e : ℚ} (h : |a - b| ≤ e) : a ≤ b + e :=
  sub_le_iff_le_add'.mp (abs_le.mp h).2

private theorem q_sub_le_of_abs {a b e : ℚ} (h : |a - b| ≤ e) : b - e ≤ a := by
  have h1 := (abs_le.mp h).1
  linarith only [h1]

private theorem q_zero_le_4096 : (0 : ℚ) ≤ 4096 := by norm_num

private theorem q_4000_le_4096 : (4000 : ℚ) ≤ 4096 := by norm_num

private theorem q_zero_le_64 : (0 : ℚ) ≤ 64 := by norm_num

private theorem q_one_le_64 : (1 : ℚ) ≤ 64 := by norm_num

private theorem q_64_le_pow6 : (64 : ℚ) ≤ (2 : ℚ) ^ (6 : Int) := by norm_num

private theorem q_2_le_pow1 : (2 : ℚ) ≤ (2 : ℚ) ^ (1 : Int) := by norm_num

private theorem q_one_le_4096 : (1 : ℚ) ≤ 4096 := by norm_num

private theorem q_zero_le_16th : (0 : ℚ) ≤ 1 / 16 := by norm_num

private theorem narrow_lim_3000 :
    (3000 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by norm_num

private theorem narrow_lim_30 :
    (30 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) :=
  lt_trans (by norm_num) narrow_lim_3000

private theorem narrow_lim_16 :
    (16 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) :=
  lt_trans (by norm_num) narrow_lim_30

private theorem narrow_lim_0 :
    |(0 : ℝ)| < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
  rw [abs_zero]; exact lt_trans (by norm_num) narrow_lim_16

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

theorem b64_one_num : numerical64 PortableTrig.one64 = 1 := by
  change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1; norm_num

theorem b64_two_fin : PortableTrig.two64.Finite := by decide

theorem b64_two_num : numerical64 PortableTrig.two64 = 2 := by
  change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-51 : Int) = 2; norm_num

theorem widenZeroWeight_fin :
    (Conversion.widen CompactTrunk.zeroWeight.value).Finite :=
  Conversion.widen_finite _ (by decide)

theorem widenZeroWeight_num :
    numerical64 (Conversion.widen CompactTrunk.zeroWeight.value) = 0 := by
  rw [numerical_widen_exact _ (by decide)]; exact binary32_zero_numerical

theorem unitSigned_lower_num : numerical32 unitSigned.lower = -1 := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num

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
  simpa using hR

theorem controlLatentRange_lower_num : numerical32 controlLatentRange.lower = -1 / 16 := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -1 / 16; norm_num

theorem controlLatentRange_upper_num : numerical32 controlLatentRange.upper = 1 / 16 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num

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
    numerical32 defaultControlConfig.traceBound.range.lower = -1024 := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-13 : Int) = -1024; norm_num

theorem traceBound_upper_num :
    numerical32 defaultControlConfig.traceBound.range.upper = 1024 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-13 : Int) = 1024; norm_num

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
  have hBR : |(numerical64 y : ℝ)| ≤ (2 : ℝ) ^ (4 : Int) :=
    le_trans hBR16 (by norm_num)
  have hF : (Conversion.narrow y).Finite :=
    narrow_finite_of_abs_lt y hy (lt_of_le_of_lt hBR16 narrow_lim_16)
  have hR := narrow_roundNearestEven y hy hF
  have hHalf := roundNearestEven_half_ulp Format.binary32 (numerical64 y : ℝ)
  have hU := ulp_mono Format.binary32 (abs_nonneg _) hBR
  rw [ulp_abs, ulp_bin32_pow4] at hU
  have hErrR : |((numerical32 (Conversion.narrow y) - numerical64 y : ℚ) : ℝ)| ≤
      ((1 / 1048576 : ℚ) : ℝ) := by
    rw [Rat.cast_sub, hR]
    exact le_trans hHalf (by linarith only [hU])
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
  have hUlp := ulp_mono Format.binary32 (abs_nonneg _)
    (le_trans hBR30 (by norm_num : (30 : ℝ) ≤ (2 : ℝ) ^ (5 : Int)))
  rw [ulp_abs, ulp_bin32_pow5] at hUlp
  have hHalf := roundNearestEven_half_ulp Format.binary32 (numerical64 x : ℝ)
  have hErrR : |((numerical32 (Conversion.narrow x) - numerical64 x : ℚ) : ℝ)| ≤
      ((1 / 500000 : ℚ) : ℝ) := by
    rw [Rat.cast_sub, hNR]
    exact le_trans hHalf (by linarith only [hUlp])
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
      have hA := b64_add_zero_l _ _ hF hM.1 h0 (by rw [hM.2]; norm_num)
      exact ih _ hA.1 (hA.2.trans hM.2)
  exact hFold (List.finRange d) PortableTrig.zero64 b64_zero_fin b64_zero_num

theorem dot64_zero_rhs {d : Nat} (w : Vector Weight32 d) (x : Vector Binary32 d)
    (hx : ∀ j : Fin d, (x[j]).Finite ∧ numerical32 x[j] = 0) :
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
        have hA := b64_add_zero_l _ _ hF hM.1 h0
          (by rw [hM.2, abs_zero]; exact le_trans q_zero_le_64 (by norm_num))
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

private theorem rtuWeightBase_num : numerical32 ⟨rtuWeightBaseBits⟩ = 1 / 2 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) = 1 / 2; norm_num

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
  · rw [show Binary32.one.negate = unitSigned.lower by decide, unitSigned_lower_num]; norm_num
  · rw [binary32_one_numerical]; norm_num

private theorem trunkOffDiagInMax_le :
    numerical32 ⟨trunkOffDiagInBaseBits + 0x7fff80⟩ ≤ 1 / 1024 := by
  have hHi := (numerical32_order ⟨trunkOffDiagInBaseBits + 0x7fff80⟩ ⟨0x3a800000⟩
    (by decide) (by decide)).mpr (by decide)
  have hV : numerical32 ⟨0x3a800000⟩ = 1 / 1024 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-33 : Int) = 1 / 1024; norm_num
  rwa [hV] at hHi

theorem v2OffDiagInWeight_abs (w : UInt64) :
    |numerical32 (v2OffDiagInWeight w).value| ≤ 1 / 1024 :=
  le_trans (signedBandWord32_abs_bounds trunkOffDiagInBaseBits w (by decide)).2.2
    trunkOffDiagInMax_le

private theorem trunkOffDiagOutMax_le :
    numerical32 ⟨trunkOffDiagOutBaseBits + 0x7fff80⟩ ≤ 1 / 8192 := by
  have hHi := (numerical32_order ⟨trunkOffDiagOutBaseBits + 0x7fff80⟩ ⟨0x39000000⟩
    (by decide) (by decide)).mpr (by decide)
  have hV : numerical32 ⟨0x39000000⟩ = 1 / 8192 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-36 : Int) = 1 / 8192; norm_num
  rwa [hV] at hHi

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
  simp [BitVec.getElem_and, BitVec.getElem_or, Bool.and_or_distrib_right]

theorem tokenContribution64_bounds (word : Features.SensorWord) :
    let c := tokenContribution64 word
    c.Finite ∧ (1 / 2 : ℚ) ≤ |numerical64 c| ∧ |numerical64 c| ≤ 1 := by
  dsimp only; set c := tokenContribution64 word
  have hExp : ((c.bits >>> 52) &&& 0x7ff).toNat = 1022 := by
    dsimp only [c, tokenContribution64]; generalize tokenHash word = h
    rw [u64_or_shift_mask, u64_or_shift_mask]
    have hS : ((((h &&& (1 : UInt64)) <<< 63) >>> 52) &&& (0x7ff : UInt64)) = 0 := by
      have hLt : (h &&& (1 : UInt64)).toNat < 2 := by
        rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have h01 : h &&& (1 : UInt64) = 0 ∨ h &&& (1 : UInt64) = 1 := by
        rcases (by omega : (h &&& (1 : UInt64)).toNat = 0 ∨ (h &&& (1 : UInt64)).toNat = 1) with
          hZ | hO
        · left; exact UInt64.toNat_inj.mp hZ
        · right; exact UInt64.toNat_inj.mp hO
      rcases h01 with hC | hC <;> rw [hC] <;> decide
    have hL : (((((h >>> 1) &&& (0xff : UInt64)) <<< 44) >>> 52) &&& (0x7ff : UInt64)) = 0 := by
      have hK : ((h >>> 1) &&& (0xff : UInt64)).toNat ≤ 255 := by
        rw [UInt64.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
      have hB : (((h >>> 1) &&& (0xff : UInt64)) <<< 44).toNat < 2 ^ 52 := by
        rw [UInt64.toNat_shiftLeft, show (44 : UInt64).toNat % 64 = 44 by decide,
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
      have hZ : (((h >>> 1) &&& (0xff : UInt64)) <<< 44) >>> 52 = 0 := UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_shiftRight, show (52 : UInt64).toNat % 64 = 52 by decide,
          Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hB)
      rw [hZ]; decide
    rw [hS, hL]; decide
  have hFin : c.Finite := by
    unfold Binary64.Finite Binary64.magnitude
    have hB : c.bits &&& (0x7fffffffffffffff : UInt64) =
        (0x3fe0000000000000 : UInt64) |||
          ((((tokenHash word >>> 1) &&& (0xff : UInt64)) <<< 44) &&&
            (0x7fffffffffffffff : UInt64)) := by
      dsimp only [c, tokenContribution64]; rw [u64_and_or_distrib, u64_and_or_distrib]
      have hS0 :
          (((tokenHash word &&& (1 : UInt64)) <<< 63) &&& (0x7fffffffffffffff : UInt64)) = 0 := by
        have hLt : (tokenHash word &&& (1 : UInt64)).toNat < 2 := by
          rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        have h01 : tokenHash word &&& (1 : UInt64) = 0 ∨ tokenHash word &&& (1 : UInt64) = 1 := by
          rcases (by omega : (tokenHash word &&& (1 : UInt64)).toNat = 0 ∨
              (tokenHash word &&& (1 : UInt64)).toNat = 1) with hZ | hO
          · left; exact UInt64.toNat_inj.mp hZ
          · right; exact UInt64.toNat_inj.mp hO
        rcases h01 with hC | hC <;> rw [hC] <;> decide
      rw [hS0, show (0x3fe0000000000000 : UInt64) &&& (0x7fffffffffffffff : UInt64) =
        0x3fe0000000000000 by decide, UInt64.zero_or]
    have hLvl : ((((tokenHash word >>> 1) &&& (0xff : UInt64)) <<< 44) &&&
        (0x7fffffffffffffff : UInt64)).toNat < 2 ^ 62 := by
      have hK : ((tokenHash word >>> 1) &&& (0xff : UInt64)).toNat ≤ 255 := by
        rw [UInt64.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
      have hL : (((tokenHash word >>> 1) &&& (0xff : UInt64)) <<< 44).toNat < 2 ^ 52 := by
        rw [UInt64.toNat_shiftLeft, show (44 : UInt64).toNat % 64 = 44 by decide,
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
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
      abs_of_pos (zpow_pos (by norm_num : (0 : ℚ) < 2) (-1074 : Int)), hMagNN]
    cases UnpackedFloat.Sign.ofBitVec
      (UnpackedFloat.unpackSign (spec := Format.binary64) c.bits.toBitVec) <;>
      simp [signCoefficient]
  have hU : Conversion.magnitudeUnits64 c =
      (2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat) * 2 ^ 1021 := by
    rw [Conversion.fields64_units]; dsimp only
    rw [ite_eq_right (by omega : ((c.bits >>> 52) &&& 0x7ff).toNat ≠ 0)]
    exact congrArg (fun k => (2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat) * 2 ^ k) (by omega)
  have hFr := Conversion.fraction64_bound c.bits
  have hPowPos : (0 : ℚ) < (2 : ℚ) ^ (1021 : Nat) * (2 : ℚ) ^ (-1074 : Int) :=
    mul_pos (pow_pos (by norm_num) 1021) (zpow_pos (by norm_num) (-1074 : Int))
  have hLoP :
      (2 : ℚ) ^ (52 : Nat) * ((2 : ℚ) ^ (1021 : Nat) * (2 : ℚ) ^ (-1074 : Int)) = 1 / 2 := by
    rw [← zpow_natCast (2 : ℚ) 52, ← zpow_natCast (2 : ℚ) 1021,
      ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    norm_num
  have hHiP :
      (2 : ℚ) ^ (53 : Nat) * ((2 : ℚ) ^ (1021 : Nat) * (2 : ℚ) ^ (-1074 : Int)) = 1 := by
    rw [← zpow_natCast (2 : ℚ) 53, ← zpow_natCast (2 : ℚ) 1021,
      ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
      ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    norm_num
  refine ⟨hFin, ?_, ?_⟩
  · rw [hAbs, hU, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← hLoP]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_add_right (2 ^ 52) (c.bits &&& 0xfffffffffffff).toNat)
      (le_of_lt hPowPos)
  · rw [hAbs, hU, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← hHiP]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : 2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat ≤ 2 ^ 53))
      (le_of_lt hPowPos)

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
    exact ⟨hM.1, le_trans (q_abs_le_of_sub hM2 hProdLe) (by norm_num)⟩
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
      have hA := b64_add_zero_r acc (term j) hF hTj.1 hTj.2 (le_trans hB (by norm_num))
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
        have hA := b64_add_zero_l acc (term j) hF hProdF.1 h0 (le_trans hProdF.2 (by norm_num))
        have hRec := hFoldNotMem rest _ hNd.1 hA.1
          (by rw [hA.2]; exact le_trans hProdF.2 (by norm_num))
        exact ⟨hRec.1, hRec.2.trans hA.2⟩
      · have hTj := hZeroTerm j hEq
        have hA := b64_add_zero_r acc (term j) hF hTj.1 hTj.2 (by rw [h0, abs_zero]; norm_num)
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
      (x[j]).Finite ∧ (1 / 30 : ℚ) ≤ |numerical32 x[j]| ∧ |numerical32 x[j]| ≤ 3 / 8) :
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
      have hAcc50 : numerical64 acc ≤ 50 := by
        have hNN : (0 : ℚ) ≤ ((i :: rest).length : ℚ) * (1 / 4) :=
          mul_nonneg (Nat.cast_nonneg _) (by norm_num)
        linarith only [h50, hNN]
      have hW := Conversion.widen_finite _ hxi.1
      have hWN := numerical_widen_exact _ hxi.1
      have hSqValLo : (1 / 900 : ℚ) ≤ numerical32 (x.get i) * numerical32 (x.get i) := by
        have hS := mul_le_mul hxi.2.1 hxi.2.1 (by norm_num) (abs_nonneg _)
        rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)] at hS
        exact le_trans (by norm_num) hS
      have hSqValHi : numerical32 (x.get i) * numerical32 (x.get i) ≤ 9 / 64 := by
        have hS := mul_le_mul hxi.2.2 hxi.2.2 (abs_nonneg _) (by norm_num)
        rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)] at hS
        exact le_trans hS (by norm_num)
      have hSq := binary64_mul_finite_error _ _ hW hW (by
        rw [hWN, abs_of_nonneg (mul_self_nonneg _)]
        exact le_trans hSqValHi (by norm_num))
      have hSqE := hSq.2; rw [hWN] at hSqE
      have hSqLo : (1 / 900 : ℚ) - 1 / 137438953472 ≤
          numerical64 ((Conversion.widen (x.get i)).mul (Conversion.widen (x.get i))) :=
        le_trans (sub_le_sub_right hSqValLo _) (q_sub_le_of_abs hSqE)
      have hSqHi : numerical64 ((Conversion.widen (x.get i)).mul (Conversion.widen (x.get i))) ≤
          9 / 64 + 1 / 137438953472 :=
        le_trans (q_add_le_of_abs hSqE) (add_le_add hSqValHi le_rfl)
      have hSqNN : 0 ≤
          numerical64 ((Conversion.widen (x.get i)).mul (Conversion.widen (x.get i))) :=
        le_trans (by norm_num) hSqLo
      have hA := binary64_add_finite_error acc _ hF hSq.1 (by
        rw [abs_of_nonneg (add_nonneg h0 hSqNN)]
        linarith only [hAcc50, hSqHi])
      have hALo : numerical64 acc + 1 / 950 ≤ numerical64 (rmsSumSq64Step acc (x.get i)) := by
        have h1 := q_sub_le_of_abs hA.2
        unfold rmsSumSq64Step
        linarith only [h1, hSqLo]
      have hAHi : numerical64 (rmsSumSq64Step acc (x.get i)) ≤
          numerical64 acc + (9 / 64 + 1 / 100000000) := by
        have h1 := q_add_le_of_abs hA.2
        unfold rmsSumSq64Step
        linarith only [h1, hSqHi]
      have hAF : (rmsSumSq64Step acc (x.get i)).Finite := hA.1
      have hLen : ((i :: rest).length : ℚ) = (rest.length : ℚ) + 1 := by
        rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      have hRec := ih (rmsSumSq64Step acc (x.get i)) hAF (by linarith only [h0, hALo]) (by
        rw [hLen] at h50; linarith only [h50, hAHi])
      refine ⟨hRec.1, ?_, ?_⟩
      · rw [hLen]; linarith only [hALo, hRec.2.1]
      · rw [hLen]; linarith only [hAHi, hRec.2.2]
  have hdQ : (d : ℚ) ≤ 128 := Nat.cast_le.mpr hdLe
  have h0 := hFold (List.finRange d) CompactTrunk.zero64 compactZero64_fin
    (by rw [compactZero64_num])
    (by rw [List.length_finRange, compactZero64_num, zero_add]; linarith only [hdQ])
  rw [List.length_finRange, compactZero64_num, zero_add, zero_add] at h0
  exact h0

theorem rmsNorm_from_denom_bounds {d : Nat} (hdPos : 0 < d) (eps : RmsEps32)
    (x : Vector Binary32 d) (denom : Binary64) (hDenEq : rmsDenom64 x hdPos eps = denom)
    (hDenF : denom.Finite) (hDenLo : (1 / 33 : ℚ) ≤ numerical64 denom)
    (hDenHi : numerical64 denom ≤ 6 / 5)
    (hx : ∀ j : Fin d,
      (x[j]).Finite ∧ (1 / 30 : ℚ) ≤ |numerical32 x[j]| ∧ |numerical32 x[j]| ≤ 3 / 8)
    (hRatio : ∀ j : Fin d,
      |numerical32 x[j]| ≤ (37 / 10 : ℚ) * |numerical32 (x.get ⟨0, hdPos⟩)|) :
    let xN := rmsNorm x hdPos eps
    (∀ j : Fin d, (xN[j]).Finite ∧ |numerical32 xN[j]| ≤ 15) ∧
    (1 / 40 : ℚ) ≤ |numerical32 (xN.get ⟨0, hdPos⟩)| ∧
    (∀ j : Fin d,
      |numerical32 xN[j]| ≤ (38 / 10 : ℚ) * |numerical32 (xN.get ⟨0, hdPos⟩)|) := by
  have hDenPos : 0 < numerical64 denom := lt_of_lt_of_le (by norm_num) hDenLo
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
      rw [div_le_iff₀ hDenPos]; linarith only [hxj.2.2, hDenLo]
    have hDiv := binary64_div_finite_error (Conversion.widen (x.get j)) denom hWj hDenF
      (ne_of_gt hDenPos) (by
        rw [hWNj, abs_div, abs_of_pos hDenPos]
        exact le_trans hQ (by norm_num))
    have hDiv2 := hDiv.2; rw [hWNj] at hDiv2
    have hDivB : |numerical64 ((Conversion.widen (x.get j)).div denom)| ≤ 15 := by
      have h1 := q_abs_le_of_sub hDiv2
        (show |numerical32 (x.get j) / numerical64 denom| ≤ 13 by
          rw [abs_div, abs_of_pos hDenPos]; exact hQ)
      exact le_trans h1 (by norm_num)
    have hN := narrow_error_of_abs_le _ hDiv.1 (le_trans hDivB (by norm_num))
    have hTri := abs_add_le
      (numerical32 (Conversion.narrow ((Conversion.widen (x.get j)).div denom)) -
        numerical64 ((Conversion.widen (x.get j)).div denom))
      (numerical64 ((Conversion.widen (x.get j)).div denom) -
        numerical32 (x.get j) / numerical64 denom)
    rw [sub_add_sub_cancel] at hTri
    exact ⟨hN.1, le_trans hTri (le_trans (add_le_add hN.2 hDiv2) (by norm_num))⟩
  have h0Lo : (1 / 40 : ℚ) ≤ |numerical32 ((rmsNorm x hdPos eps).get ⟨0, hdPos⟩)| := by
    have hC0 := (hCoord ⟨0, hdPos⟩).2
    have hQ : (1 / 36 : ℚ) ≤ |numerical32 (x.get ⟨0, hdPos⟩)| / numerical64 denom := by
      rw [le_div_iff₀ hDenPos]
      have h0 : (1 / 30 : ℚ) ≤ |numerical32 (x.get ⟨0, hdPos⟩)| := (hx ⟨0, hdPos⟩).2.1
      linarith only [h0, hDenHi]
    have h1 := q_abs_ge_of_sub hC0
      (show (1 / 36 : ℚ) ≤ |numerical32 (x.get ⟨0, hdPos⟩) / numerical64 denom| by
        rw [abs_div, abs_of_pos hDenPos]; exact hQ)
    exact le_trans (by norm_num) h1
  refine ⟨fun j => ⟨(hCoord j).1, ?_⟩, h0Lo, fun j => ?_⟩
  · have hxj : |numerical32 (x.get j)| ≤ 3 / 8 := (hx j).2.2
    have hQ : |numerical32 (x.get j)| / numerical64 denom ≤ 13 := by
      rw [div_le_iff₀ hDenPos]; linarith only [hxj, hDenLo]
    have h1 := q_abs_le_of_sub (hCoord j).2
      (show |numerical32 (x.get j) / numerical64 denom| ≤ 13 by
        rw [abs_div, abs_of_pos hDenPos]; exact hQ)
    exact le_trans h1 (by norm_num)
  · have hC0 := (hCoord ⟨0, hdPos⟩).2
    have hCj := (hCoord j).2
    have hTj := abs_sub_abs_le_abs_sub (numerical32 ((rmsNorm x hdPos eps).get j))
      (numerical32 (x.get j) / numerical64 denom)
    have hT0 := abs_sub_abs_le_abs_sub (numerical32 (x.get ⟨0, hdPos⟩) / numerical64 denom)
      (numerical32 ((rmsNorm x hdPos eps).get ⟨0, hdPos⟩))
    rw [abs_div, abs_of_pos hDenPos] at hTj
    rw [abs_sub_comm, abs_div, abs_of_pos hDenPos] at hT0
    have hDivR : |numerical32 (x.get j)| / numerical64 denom ≤
        (37 / 10 : ℚ) * (|numerical32 (x.get ⟨0, hdPos⟩)| / numerical64 denom) := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hDenPos]
      exact hRatio j
    change |numerical32 ((rmsNorm x hdPos eps).get j)| ≤ _
    linarith only [hC0, hCj, hTj, hT0, hDivR, h0Lo]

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
    rw [hW0z, zero_mul, add_zero, sub_self, abs_zero]; exact ⟨hAF, by norm_num⟩
  · simp only [Bool.eq_false_iff.mpr hM0, Bool.false_eq_true, ↓reduceIte]
    have hWW := Conversion.widen_finite _ w.legal.1
    have hWX := Conversion.widen_finite _ hxF
    have hWWN := numerical_widen_exact _ w.legal.1
    have hWXN := numerical_widen_exact _ hxF
    have hProdMag : |numerical32 w.value * numerical32 x| ≤ 20 := by
      rw [abs_mul]
      exact le_trans (mul_le_mul hWLe hxLe (abs_nonneg _) zero_le_one) (by rw [one_mul])
    have hMul := binary64_mul_finite_error _ _ hWW hWX (by
      rw [hWWN, hWXN]; exact le_trans hProdMag (by norm_num))
    set prod := (Conversion.widen w.value).mul (Conversion.widen x)
    have hMul2 : |numerical64 prod - numerical32 w.value * numerical32 x| ≤ 1 / 137438953472 := by
      have h2 := hMul.2; rwa [hWWN, hWXN] at h2
    have hProdB : |numerical64 prod| ≤ 25 :=
      le_trans (q_abs_le_of_sub hMul2 hProdMag) (by norm_num)
    have hAdd := binary64_add_finite_error acc prod hAF hMul.1
      (le_trans (abs_add_le _ _) (le_trans (add_le_add hAB hProdB) (by norm_num)))
    have hTri := abs_add_le
      (numerical64 (acc.add prod) - (numerical64 acc + numerical64 prod))
      (numerical64 prod - numerical32 w.value * numerical32 x)
    have hEq :
        (numerical64 (acc.add prod) - (numerical64 acc + numerical64 prod)) +
        (numerical64 prod - numerical32 w.value * numerical32 x) =
        numerical64 (acc.add prod) - (numerical64 acc + numerical32 w.value * numerical32 x) := by
      ring
    rw [hEq] at hTri
    exact ⟨hAdd.1, le_trans hTri (le_trans (add_le_add hAdd.2 hMul2) (by norm_num))⟩

theorem dot64_bounded_of_le {d : Nat} (hdLe : d ≤ 128)
    (w : Vector Weight32 d) (x : Vector Binary32 d)
    (hWLe : ∀ j : Fin d, |numerical32 (w[j]).value| ≤ 1)
    (hxF : ∀ j : Fin d, (x[j]).Finite ∧ |numerical32 x[j]| ≤ 15) :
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
      have hAccB : |numerical64 acc| ≤ 3000 := by
        have hNN : (0 : ℚ) ≤ ((j :: rest).length : ℚ) * 20 :=
          mul_nonneg (Nat.cast_nonneg _) (by norm_num)
        linarith only [hB, hNN]
      have hSt := dot64Step_approx acc (w.get j) (x.get j) hF hAccB (hWLe j) hxj.1
        (le_trans hxj.2 (by norm_num))
      have hTerm : |numerical32 (w.get j).value * numerical32 (x.get j)| ≤ 15 := by
        rw [abs_mul]
        exact le_trans (mul_le_mul (hWLe j) hxj.2 (abs_nonneg _) zero_le_one) (by rw [one_mul])
      have hStepB :
          |numerical64 (dot64Step acc (w.get j) (x.get j))| ≤ |numerical64 acc| + 20 := by
        have hSum : |numerical64 acc + numerical32 (w.get j).value * numerical32 (x.get j)| ≤
            |numerical64 acc| + 15 :=
          le_trans (abs_add_le _ _) (add_le_add le_rfl hTerm)
        have h1 := q_abs_le_of_sub hSt.2 hSum
        linarith only [h1]
      have hLen : ((j :: rest).length : ℚ) = (rest.length : ℚ) + 1 := by
        rw [List.length_cons, Nat.cast_add, Nat.cast_one]
      have hRec := ih _ hSt.1 (by rw [hLen] at hB; linarith only [hB, hStepB])
      exact ⟨hRec.1, by rw [hLen]; linarith only [hRec.2, hStepB]⟩
  have hdQ : (d : ℚ) ≤ 128 := Nat.cast_le.mpr hdLe
  have h0 := hFold (List.finRange d) CompactTrunk.zero64 compactZero64_fin (by
    rw [List.length_finRange, compactZero64_num, abs_zero, zero_add]; linarith only [hdQ])
  rw [List.length_finRange, compactZero64_num, abs_zero, zero_add] at h0
  exact ⟨h0.1, by
    change |numerical64 ((List.finRange d).foldl
      (fun a j => dot64Step a (w.get j) (x.get j)) CompactTrunk.zero64)| ≤ 3000
    linarith only [h0.2, hdQ]⟩

theorem rat_step_bounds {a b c r e : ℚ}
    (hE : |b - (a + c)| ≤ e) (hC : |c| ≤ r) (hC20 : |c| ≤ 20) :
    |b - a| ≤ r + e ∧ |b| ≤ |a| + (20 + e) := by
  have h1 := abs_add_le (b - (a + c)) c
  rw [show b - (a + c) + c = b - a by ring] at h1
  have h2 := abs_add_le (b - (a + c)) (a + c)
  rw [sub_add_cancel] at h2
  have h3 := abs_add_le a c
  exact ⟨by linarith only [h1, hE, hC], by linarith only [h2, h3, hE, hC20]⟩

theorem dot64_foldl_tail_diff {d : Nat} (hdPos : 0 < d)
    (w : Vector Weight32 d) (x : Vector Binary32 d) (offMax xMax ratio : ℚ)
    (hxMaxLe : xMax ≤ 20) (hOffLe : offMax ≤ 1)
    (hWOff : ∀ j : Fin d, j ≠ ⟨0, hdPos⟩ → |numerical32 (w[j]).value| ≤ offMax)
    (hxF : ∀ j : Fin d, (x[j]).Finite ∧ |numerical32 x[j]| ≤ xMax)
    (hDom : ∀ j : Fin d, j ≠ ⟨0, hdPos⟩ →
      |numerical32 (w[j]).value| * |numerical32 x[j]| ≤ ratio)
    (items : List (Fin d)) (acc : Binary64)
    (hNe : ∀ j ∈ items, j ≠ ⟨0, hdPos⟩)
    (hF : acc.Finite)
    (hB : |numerical64 acc| + (items.length : ℚ) * (20 + 1 / 50000000000) ≤ 3000) :
    (items.foldl (fun a j => dot64Step a w[j] x[j]) acc).Finite ∧
      |numerical64 (items.foldl (fun a j => dot64Step a w[j] x[j]) acc) - numerical64 acc| ≤
        (items.length : ℚ) * (ratio + 1 / 50000000000) := by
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
    have hAccB : |numerical64 acc| ≤ 3000 := by
      have hNN : (0 : ℚ) ≤ ((j :: rest).length : ℚ) * (20 + 1 / 50000000000) :=
        mul_nonneg (Nat.cast_nonneg _) (by norm_num)
      linarith only [hB, hNN]
    have hSt := dot64Step_approx acc (w.get j) (x.get j) hF hAccB hwj hxj.1 hxLe20
    have hTermLe : |numerical32 (w.get j).value * numerical32 (x.get j)| ≤ 20 := by
      rw [abs_mul]
      exact le_trans (mul_le_mul hwj hxLe20 (abs_nonneg _) zero_le_one) (by rw [one_mul])
    have hStepB := rat_step_bounds (r := ratio) hSt.2
      (by rw [abs_mul]; exact hDom j hjNe) hTermLe
    have hRec := ih (dot64Step acc (w.get j) (x.get j))
      (fun k hk => hNe k (List.mem_cons_of_mem j hk)) hSt.1
      (by rw [hLen] at hB; linarith only [hB, hStepB.2])
    refine ⟨hRec.1, ?_⟩
    have hTri := abs_add_le
      (numerical64 (rest.foldl (fun a k => dot64Step a (w.get k) (x.get k))
        (dot64Step acc (w.get j) (x.get j))) -
        numerical64 (dot64Step acc (w.get j) (x.get j)))
      (numerical64 (dot64Step acc (w.get j) (x.get j)) - numerical64 acc)
    rw [sub_add_sub_cancel] at hTri
    rw [hLen]; linarith only [hTri, hRec.2, hStepB.1]

theorem dot64_diag_dom_row0 {d : Nat} (hdPos : 0 < d) (hdLe : d ≤ 128)
    (w : Vector Weight32 d) (x : Vector Binary32 d) (offMax xMax ratio : ℚ)
    (hxMaxLe : xMax ≤ 20) (hOffLe : offMax ≤ 1)
    (hW0 : |numerical32 (w.get ⟨0, hdPos⟩).value| = 1)
    (hWOff : ∀ j : Fin d, j ≠ ⟨0, hdPos⟩ → |numerical32 (w[j]).value| ≤ offMax)
    (hxF : ∀ j : Fin d, (x[j]).Finite ∧ |numerical32 x[j]| ≤ xMax)
    (hDom : ∀ j : Fin d, j ≠ ⟨0, hdPos⟩ →
      |numerical32 (w[j]).value| * |numerical32 x[j]| ≤ ratio) :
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
    (by rw [compactZero64_num, abs_zero]; norm_num) (le_of_eq hW0) hxz0.1 (le_trans hxz0.2 hxMaxLe)
  rw [compactZero64_num, zero_add] at hFirst
  set acc0 := dot64Step CompactTrunk.zero64 (w.get z0) (x.get z0)
  have hProdZ0 : |numerical32 (w.get z0).value * numerical32 (x.get z0)| =
      |numerical32 (x.get z0)| := by rw [abs_mul, hW0, one_mul]
  have hAcc0B : |numerical64 acc0| ≤ 25 := by
    have h1 := q_abs_le_of_sub hFirst.2
      (show |numerical32 (w.get z0).value * numerical32 (x.get z0)| ≤ 20 by
        rw [hProdZ0]; exact le_trans hxz0.2 hxMaxLe)
    exact le_trans h1 (by norm_num)
  have hdQ : ((d - 1 : Nat) : ℚ) ≤ 127 := by
    have hNat : d - 1 ≤ 127 := by omega
    exact_mod_cast hNat
  have hTail := dot64_foldl_tail_diff hdPos w x offMax xMax ratio hxMaxLe hOffLe hWOff hxF hDom
    (List.finRange d).tail acc0 hTailNo0 hFirst.1
    (by rw [hTailLen]; linarith only [hAcc0B, hdQ])
  rw [hTailLen] at hTail
  have hDiffTotal :
      |numerical64 ((List.finRange d).tail.foldl (fun a j => dot64Step a (w.get j) (x.get j)) acc0)
        - numerical32 (w.get z0).value * numerical32 (x.get z0)| ≤
      ((d - 1 : Nat) : ℚ) * ratio + 1 / 1000000 := by
    have hT := abs_add_le
      (numerical64 ((List.finRange d).tail.foldl
        (fun a j => dot64Step a (w.get j) (x.get j)) acc0) - numerical64 acc0)
      (numerical64 acc0 - numerical32 (w.get z0).value * numerical32 (x.get z0))
    rw [sub_add_sub_cancel] at hT
    have hTail2 :
        |numerical64 ((List.finRange d).tail.foldl
          (fun a j => dot64Step a (w.get j) (x.get j)) acc0) - numerical64 acc0| ≤
        ((d - 1 : Nat) : ℚ) * (ratio + 1 / 50000000000) := hTail.2
    have hErr : ((d - 1 : Nat) : ℚ) * (1 / 50000000000) ≤ 127 / 50000000000 := by
      linarith only [hdQ]
    linarith only [hT, hTail2, hFirst.2, hErr]
  unfold dot64
  rw [hFinRange, List.foldl_cons]
  have hLo := q_abs_ge_of_sub hDiffTotal (le_of_eq hProdZ0.symm)
  have hHi := q_abs_le_of_sub hDiffTotal (le_of_eq hProdZ0)
  refine ⟨hTail.1, ?_, ?_⟩
  · change |numerical32 (x.get z0)| - _ - _ ≤
      |numerical64 ((List.finRange d).tail.foldl
        (fun a j => dot64Step a (w.get j) (x.get j)) acc0)|
    linarith only [hLo]
  · change |numerical64 ((List.finRange d).tail.foldl
        (fun a j => dot64Step a (w.get j) (x.get j)) acc0)| ≤
      |numerical32 (x.get z0)| + _ + _
    linarith only [hHi]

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
      (le_trans (q_abs_le_of_sub hOp.2 hBound) (by norm_num))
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
    hx hy (numerical32 x / numerical32 y) (le_trans hB (by norm_num))
    ⟨hOp.1, le_trans hErr (by norm_num)⟩ rfl
  exact ⟨hRes.1, by rw [hRes.2]; exact le_trans hErr (by norm_num)⟩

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

set_option maxRecDepth 8192 in
private theorem betaRange_lower_ge :
    (-24 : ℚ) ≤ numerical32 defaultControlConfig.betaRange.lower := by
  have h1 := (numerical32_order ⟨0xc1c00000⟩ defaultControlConfig.betaRange.lower
    (by decide) defaultControlConfig.betaRange.lowerFinite).mpr (by decide)
  have h2 : numerical32 ⟨0xc1c00000⟩ = -24 := by
    change (-1 : ℚ) * 12582912 * (2 : ℚ) ^ (-19 : Int) = -24; norm_num
  rwa [h2] at h1

set_option maxRecDepth 8192 in
private theorem betaRange_upper_le :
    numerical32 defaultControlConfig.betaRange.upper ≤ -9 / 4 := by
  have h1 := (numerical32_order defaultControlConfig.betaRange.upper ⟨0xc0100000⟩
    defaultControlConfig.betaRange.upperFinite (by decide)).mpr (by decide)
  have h2 : numerical32 ⟨0xc0100000⟩ = -9 / 4 := by
    change (-1 : ℚ) * 9437184 * (2 : ℚ) ^ (-22 : Int) = -9 / 4; norm_num
  rwa [h2] at h1

private theorem expOverflow_fin : (Binary32.mk Acorn.Constants.expOverflowBits).Finite := by decide

private theorem expOverflow_num :
    numerical32 (Binary32.mk Acorn.Constants.expOverflowBits) = 89 := by
  change (1 : ℚ) * 11665408 * (2 : ℚ) ^ (-17 : Int) = 89; norm_num

private theorem expUnderflow_fin : (Binary32.mk Acorn.Constants.expUnderflowBits).Finite := by
  decide

private theorem expUnderflow_num :
    numerical32 (Binary32.mk Acorn.Constants.expUnderflowBits) = -104 := by
  change (-1 : ℚ) * 13631488 * (2 : ℚ) ^ (-17 : Int) = -104; norm_num

private theorem b64_negHalf_fin : (Binary64.mk 0xbfe0000000000000).Finite := by decide

private theorem b64_negHalf_num : numerical64 ⟨0xbfe0000000000000⟩ = -(1 / 2 : ℚ) := by
  change (-1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-53 : Int) = -(1 / 2 : ℚ); norm_num

private theorem b64_exp36_num : numerical64 ⟨0x3db0000000000000⟩ = 1 / 2 ^ 36 := by
  change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-88 : Int) = 1 / 2 ^ 36; norm_num

private theorem b64_eighth_num : numerical64 ⟨0x3fc0000000000000⟩ = 1 / 8 := by
  change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-55 : Int) = 1 / 8; norm_num

private theorem b32_exp36_num : numerical32 (⟨0x2d800000⟩ : Binary32) = 1 / 2 ^ 36 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-59 : Int) = 1 / 2 ^ 36; norm_num

private theorem b32_eighth_num : numerical32 (⟨0x3e000000⟩ : Binary32) = 1 / 8 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-26 : Int) = 1 / 8; norm_num

private theorem neg3_ln2Hi_err :
    ((Conversion.ofInt (-3)).mul Portable.ln2Hi).Finite ∧
      |numerical64 ((Conversion.ofInt (-3)).mul Portable.ln2Hi) -
        (-3 : ℚ) * (2977044471 / 4294967296)| ≤ 1 / 137438953472 := by
  have hScF : (Conversion.ofInt (-3)).Finite := ofInt_finite (-3) (by decide)
  have hScV : numerical64 (Conversion.ofInt (-3)) = -3 := numerical64_ofInt (-3) (by decide)
  have hHP := binary64_mul_finite_error _ Portable.ln2Hi hScF reduction_constants.2.1 (by
    rw [hScV, ln2Hi_value]; norm_num)
  exact ⟨hHP.1, by have h := hHP.2; rwa [hScV, ln2Hi_value] at h⟩

private theorem neg3_ln2Lo_err :
    ((Conversion.ofInt (-3)).mul Portable.ln2Lo).Finite ∧
      |numerical64 ((Conversion.ofInt (-3)).mul Portable.ln2Lo)| ≤ 1 / 100000000 := by
  have hScF : (Conversion.ofInt (-3)).Finite := ofInt_finite (-3) (by decide)
  have hScV : numerical64 (Conversion.ofInt (-3)) = -3 := numerical64_ofInt (-3) (by decide)
  have hLoLo : 0 ≤ numerical64 Portable.ln2Lo := reduction_constants.2.2.2.2.2.2.2.1
  have hLoHi : numerical64 Portable.ln2Lo ≤ 1 / 1000000000 :=
    reduction_constants.2.2.2.2.2.2.2.2.1
  have hB : |(-3 : ℚ) * numerical64 Portable.ln2Lo| ≤ 3 / 1000000000 := by
    rw [abs_mul, abs_of_neg (by norm_num : (-3 : ℚ) < 0), abs_of_nonneg hLoLo]
    linarith only [hLoHi]
  have hLP := binary64_mul_finite_error _ Portable.ln2Lo hScF reduction_constants.2.2.1 (by
    rw [hScV]; exact le_trans hB (by norm_num))
  have hE := hLP.2; rw [hScV] at hE
  exact ⟨hLP.1, le_trans (q_abs_le_of_sub hE hB) (by norm_num)⟩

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
  have hSat : Portable.expSaturation b.value = none := by
    have hEnds := expSaturation_ends b.value
    cases hS : Portable.expSaturation b.value with
    | none => rfl
    | some result =>
      rw [hS] at hEnds
      have hNN : b.value.isNaN = false := Binary32.finite_not_nan b.value b.legal.1
      simp only [hNN, Bool.false_eq_true, ↓reduceIte] at hEnds
      have hLtHi : b.value.less ⟨Acorn.Constants.expOverflowBits⟩ = true := by
        rw [numerical32_less _ _ b.legal.1 expOverflow_fin, decide_eq_true_eq, expOverflow_num]
        linarith only [hHiV]
      have hGtLo : (Binary32.mk Acorn.Constants.expUnderflowBits).less b.value = true := by
        rw [numerical32_less _ _ expUnderflow_fin b.legal.1, decide_eq_true_eq, expUnderflow_num]
        linarith only [hLoV]
      simp only [hLtHi, hGtLo, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEnds
      exact False.elim hEnds.1
  set wide := Conversion.widen b.value
  have hWideF : wide.Finite := Conversion.widen_finite b.value b.legal.1
  have hWideN : numerical64 wide = numerical32 b.value := numerical_widen_exact b.value b.legal.1
  set reduced := Portable.expReduce wide
  have hRed := exp_admitted_reduction b.value hSat
  set poly := Portable.expSeries reduced.2
  have hSer := expSeries_contract reduced.2 hRed.2.2.2.1 (le_trans hRed.2.2.2.2.1 (by norm_num))
  have hWords := exp_polynomial_words poly hSer.1 hSer.2.1 hSer.2.2.1
  have hExpEq : Portable.exp b.value = Portable.expScale poly reduced.1 := by
    simp only [Portable.exp_eq_spec, hSat]; rfl
  have hWideNeg : wide.less ⟨0⟩ = true := by
    rw [numerical64_less wide ⟨0⟩ hWideF b64_zero_fin, decide_eq_true_eq, hWideN,
      show numerical64 (⟨0⟩ : Binary64) = 0 from b64_zero_num]
    linarith only [hHiV]
  have hLogV : numerical64 Portable.log2e = 3248660424278399 / 2251799813685248 := log2e_value
  have hProd := binary64_mul_finite_error wide Portable.log2e hWideF reduction_constants.1 (by
    rw [hWideN, hLogV, abs_le]; constructor <;> linarith only [hLoV, hHiV])
  set prod := wide.mul Portable.log2e
  have hP := abs_le.mp hProd.2; rw [hWideN, hLogV] at hP
  have hSel := binary64_add_finite_error prod ⟨0xbfe0000000000000⟩ hProd.1 b64_negHalf_fin (by
    rw [b64_negHalf_num, abs_le]; constructor <;> linarith only [hLoV, hHiV, hP.1, hP.2])
  set sel := prod.add ⟨0xbfe0000000000000⟩
  have hSelB :
      -(356 / 10 : ℚ) ≤ numerical64 sel ∧ numerical64 sel ≤ -(373 / 100 : ℚ) := by
    have hS := abs_le.mp hSel.2; rw [b64_negHalf_num] at hS
    exact ⟨by linarith only [hLoV, hP.1, hS.1], by linarith only [hHiV, hP.2, hS.2]⟩
  have hKDef : reduced.1 = Conversion.toI32 sel := by
    simp only [reduced, Portable.expReduce, Portable.expReduceWord, Portable.expExponent,
      hWideNeg, ↓reduceIte, sel, prod]
    rfl
  have hTrunc := numerical64_trunc_toward_zero sel hSel.1
  have hCast := numerical64_toI32_trunc sel hSel.1
    (abs_le.mpr ⟨by linarith only [hSelB.1], by linarith only [hSelB.2]⟩)
  rw [← hCast, ← hKDef] at hTrunc
  have hSelNeg : numerical64 sel < 0 := lt_of_le_of_lt hSelB.2 (by norm_num)
  simp only [hSelNeg, ↓reduceIte] at hTrunc
  have hKLo : (-35 : Int) ≤ reduced.1 := by
    have hi : (-36 : Int) < reduced.1 := Int.cast_lt (R := ℚ).mp
      (by rw [Int.cast_neg, Int.cast_ofNat]; linarith only [hSelB.1, hTrunc.2])
    omega
  have hKHi : reduced.1 ≤ -3 := by
    have hi : reduced.1 < (-2 : Int) := Int.cast_lt (R := ℚ).mp
      (by rw [Int.cast_neg, Int.cast_ofNat]; linarith only [hSelB.2, hTrunc.1])
    omega
  have hK3Rem : reduced.1 = -3 → numerical64 reduced.2 ≤ 0 := fun hK3 => by
    have hRemEq : reduced.2 =
        (wide.sub ((Conversion.ofInt (-3)).mul Portable.ln2Hi)).sub
          ((Conversion.ofInt (-3)).mul Portable.ln2Lo) := by
      have h1 : reduced.2 =
          (wide.sub ((Conversion.ofInt (Conversion.toI32 sel)).mul Portable.ln2Hi)).sub
            ((Conversion.ofInt (Conversion.toI32 sel)).mul Portable.ln2Lo) := by
        simp only [reduced, Portable.expReduce, Portable.expReduceWord, Portable.expExponent,
          Portable.expRemainder, Conversion.ofI32Word_eq, hWideNeg, ↓reduceIte, sel, prod]
        rfl
      rw [h1, ← hKDef, hK3]
    have hHP := neg3_ln2Hi_err
    have h1 := abs_le.mp hHP.2
    have hInt := binary64_sub_finite_error wide _ hWideF hHP.1 (by
      rw [hWideN, abs_le]; constructor <;> linarith only [hLoV, hHiV, h1.1, h1.2])
    have h2 := abs_le.mp hInt.2; rw [hWideN] at h2
    have hLP := neg3_ln2Lo_err
    have h3 := abs_le.mp hLP.2
    have hRem := binary64_sub_finite_error _ _ hInt.1 hLP.1 (by
      rw [abs_le]; constructor <;> linarith only [hLoV, hHiV, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2])
    have h4 := abs_le.mp hRem.2
    rw [hRemEq]; linarith only [hHiV, h1.1, h2.2, h3.1, h4.2]
  set wideRes := poly.mul (Portable.powerOfTwo reduced.1)
  have hWord : wideRes.bits.toNat =
      ((((poly.bits >>> 52) &&& 0x7ff : UInt64).toNat : Int) + reduced.1).toNat * 2 ^ 52 +
        ((poly.bits &&& 0xfffffffffffff : UInt64).toNat) :=
    expScale_wide_word poly reduced.1 hWords.1 hWords.2.1 (by omega) (by omega)
  have hPolyDecomp := Conversion.fields64_decomposition poly
  have hPolyFrac := Conversion.fraction64_bound poly.bits
  have hPolyMag : poly.magnitude = poly.bits.toNat := by
    change poly.bits.toNat &&& (2 ^ 63 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hPolyMag] at hPolyDecomp
  have hEv : 1022 ≤ ((poly.bits >>> 52) &&& 0x7ff : UInt64).toNat ∧
      ((poly.bits >>> 52) &&& 0x7ff : UInt64).toNat ≤ 1023 := by omega
  have hWLoBits : 0x3db0000000000000 ≤ wideRes.bits.toNat := by omega
  have hWHiBits : wideRes.bits.toNat ≤ 0x3fc0000000000000 := by
    by_cases hEq3 : reduced.1 = -3
    · have hPolyLe1 := hWords.2.2 (hSer.2.2.2 (hK3Rem hEq3))
      omega
    · omega
  have hWRFin : wideRes.Finite := by
    change wideRes.bits.toNat &&& (2 ^ 63 - 1) < 0x7ff0000000000000
    exact Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
  have hWRKey : wideRes.key = (wideRes.bits.toNat : Int) :=
    AcornVerif.CurrentIntervals.binary64_key_nonnegative_word wideRes (by omega)
  have hWRLo : (1 / 2 ^ 36 : ℚ) ≤ numerical64 wideRes := by
    have hOrd := (numerical64_order ⟨0x3db0000000000000⟩ wideRes (by decide) hWRFin).mpr (by
      have hK : (Binary64.mk 0x3db0000000000000).key = (0x3db0000000000000 : Int) := by decide
      omega)
    rwa [b64_exp36_num] at hOrd
  have hWRHi : numerical64 wideRes ≤ 1 / 8 := by
    have hOrd := (numerical64_order wideRes ⟨0x3fc0000000000000⟩ hWRFin (by decide)).mpr (by
      have hK : (Binary64.mk 0x3fc0000000000000).key = (0x3fc0000000000000 : Int) := by decide
      omega)
    rwa [b64_eighth_num] at hOrd
  have hExpFin : (Portable.expScale poly reduced.1).Finite :=
    expScale_finite poly reduced.1 hWords.1 hWords.2.1 (by omega) (by omega)
  have hNarR := narrow_roundNearestEven wideRes hWRFin hExpFin
  have hMLo := roundNearestEven_mono Format.binary32
    (by rw [b32_exp36_num]; exact Rat.cast_le.mpr hWRLo :
      (numerical32 (⟨0x2d800000⟩ : Binary32) : ℝ) ≤ (numerical64 wideRes : ℝ))
  rw [roundNearestEven_exact32 ⟨0x2d800000⟩ (by decide), b32_exp36_num, ← hNarR] at hMLo
  have hMHi := roundNearestEven_mono Format.binary32
    (by rw [b32_eighth_num]; exact Rat.cast_le.mpr hWRHi :
      (numerical64 wideRes : ℝ) ≤ (numerical32 (⟨0x3e000000⟩ : Binary32) : ℝ))
  rw [roundNearestEven_exact32 ⟨0x3e000000⟩ (by decide), b32_eighth_num, ← hNarR] at hMHi
  have hQLo : (1 / 2 ^ 36 : ℚ) ≤ numerical32 (Conversion.narrow wideRes) := Rat.cast_le.mp hMLo
  have hQHi : numerical32 (Conversion.narrow wideRes) ≤ 1 / 8 := Rat.cast_le.mp hMHi
  rw [hExpEq]
  exact ⟨hExpFin, le_trans (by norm_num) hQLo, hQHi⟩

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
          (by rw [traceBound_lower_num, hMZ.2]; norm_num),
        (numerical32_order _ _ hMZ.1 defaultControlConfig.traceBound.range.upperFinite).mp
          (by rw [traceBound_upper_num, hMZ.2]; norm_num)⟩
    rw [hZ, Bounded32.projectSymmetric]
    change numerical32 ((Binary32.zero.mul decay).project
      defaultControlConfig.traceBound.range.upper) = 0
    rw [defaultControlConfig.traceBound.symmetric_project_identity _ hC]
    exact hMZ.2
  · set sl := firstLoopSlot defaultControlConfig delta .zero decay .one
      (Slot.initial defaultControlConfig)
    rw [sl.alphaEq]
    exact defaultAlpha_range_bounds sl.beta

private theorem defaultEta_num :
    numerical32 defaultControlConfig.eta = 13421773 / 134217728 := by
  change (1 : ℚ) * 13421773 * (2 : ℚ) ^ (-27 : Int) = 13421773 / 134217728; norm_num

private theorem b32_c42_num : numerical32 (⟨0x2a800000⟩ : Binary32) = 1 / 2 ^ 42 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-65 : Int) = 1 / 2 ^ 42; norm_num

private theorem b32_c4_num : numerical32 (⟨0x3e800000⟩ : Binary32) = 1 / 4 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-25 : Int) = 1 / 4; norm_num

private theorem b32_c55p_num : numerical32 (⟨0x24000000⟩ : Binary32) = 1 / 2 ^ 55 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-78 : Int) = 1 / 2 ^ 55; norm_num

private theorem b32_c55n_num : numerical32 (⟨0xa4000000⟩ : Binary32) = -(1 / 2 ^ 55) := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-78 : Int) = -(1 / 2 ^ 55); norm_num

private theorem b32_c4096p_num : numerical32 (⟨0x39800000⟩ : Binary32) = 1 / 4096 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-35 : Int) = 1 / 4096; norm_num

private theorem b32_c4096n_num : numerical32 (⟨0xb9800000⟩ : Binary32) = -(1 / 4096) := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-35 : Int) = -(1 / 4096); norm_num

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
      exact ⟨hC.1, le_trans (controlLatentRange_abs_le _ hC) (by norm_num)⟩
    · have hEq : i = ⟨cfg.latentDim, Nat.lt_succ_self _⟩ := by
        ext; dsimp only; have hLt := i.isLt; change i.val < cfg.latentDim + 1 at hLt; omega
      rw [hEq, hPhiBias]
      exact ⟨binary32_one_finite, by rw [binary32_one_numerical]; norm_num⟩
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
          le_trans (by norm_num) hAl.2.1
        have hWAl := Conversion.widen_finite _ hAl.1
        have hWNAl := numerical_widen_exact _ hAl.1
        have hAlSqLe : numerical32 (ha0.slots.get idx).alpha * numerical64 sq ≤
            (1 / 8 : ℚ) * (1 + 1 / 137438953472) :=
          mul_le_mul hAl.2.2 hSqHi hSqNN (by norm_num)
        have hTerm := binary64_mul_finite_error _ sq hWAl hSq.1 (by
          rw [hWNAl, abs_of_nonneg (mul_nonneg hAlNN hSqNN)]
          exact le_trans hAlSqLe (by norm_num))
        set term := (Conversion.widen (ha0.slots.get idx).alpha).mul sq
        have hTermNN : 0 ≤ numerical64 term :=
          b64_mul_nonneg_num _ sq hWAl hSq.1 hTerm.1 (by rw [hWNAl]; exact hAlNN) hSqNN
        have hTermE := hTerm.2; rw [hWNAl] at hTermE
        have hTermHi : numerical64 term ≤ 1 / 8 + 1 / 10000000 :=
          le_trans (q_add_le_of_abs hTermE) (le_trans (add_le_add hAlSqLe le_rfl) (by norm_num))
        have hAccLe10 : numerical64 acc ≤ 10 := by
          have hNN : (0 : ℚ) ≤ ((idx :: rest).length : ℚ) * (1 / 4) :=
            mul_nonneg (Nat.cast_nonneg _) (by norm_num)
          linarith only [hBud, hNN]
        have hA := binary64_add_finite_error acc term hF hTerm.1 (by
          rw [abs_of_nonneg (add_nonneg h0 hTermNN)]
          linarith only [hAccLe10, hTermHi])
        have hANN : 0 ≤ numerical64 (acc.add term) :=
          b64_add_nonneg_num acc term hF hTerm.1 hA.1 h0 hTermNN
        have hAE := q_add_le_of_abs hA.2
        have hStepHi : numerical64 (acc.add term) ≤
            numerical64 acc + (if idx = biasIdx then 1 / 8 + 1 / 1000000 else 1 / 2000) := by
          by_cases hBias : idx = biasIdx
          · simp only [hBias, ↓reduceIte]; linarith only [hAE, hTermHi]
          · simp only [hBias, ↓reduceIte]
            have hLt : idx.val < cfg.latentDim := by
              have h := idx.isLt; unfold AgentConfig.controlDim at h
              have hNe : idx.val ≠ cfg.latentDim := fun he => hBias (Fin.ext he)
              omega
            have hAbs16 : |numerical32 (phi.get idx)| ≤ 1 / 16 :=
              controlLatentRange_abs_le _ (hPhiLat ⟨idx.val, hLt⟩)
            have hSqSProd : numerical32 (phi.get idx) * numerical32 (phi.get idx) ≤ 1 / 256 := by
              have hS := mul_le_mul hAbs16 hAbs16 (abs_nonneg _) q_zero_le_16th
              rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)] at hS
              exact le_trans hS (by norm_num)
            have hSqS : numerical64 sq ≤ 1 / 256 + 1 / 137438953472 :=
              le_trans (q_add_le_of_abs hSqE) (add_le_add hSqSProd le_rfl)
            have hM := mul_le_mul hAl.2.2 hSqS hSqNN (by norm_num)
            have hTermS : numerical64 term ≤ (1 / 8 : ℚ) * (1 / 256 + 1 / 137438953472) +
                1 / 137438953472 := le_trans (q_add_le_of_abs hTermE) (add_le_add hM le_rfl)
            linarith only [hAE, hTermS]
        have hLen : ((idx :: rest).length : ℚ) = (rest.length : ℚ) + 1 := by
          rw [List.length_cons, Nat.cast_add, Nat.cast_one]
        have hBudNext : numerical64 (acc.add term) + (rest.length : ℚ) * (1 / 4) ≤ 10 := by
          rw [hLen] at hBud
          by_cases hBias : idx = biasIdx <;> simp only [hBias, ↓reduceIte] at hStepHi <;>
            linarith only [hBud, hStepHi]
        have hRec := ih _ hA.1 hANN hBudNext hNd.2
        refine ⟨hRec.1, hRec.2.1, ?_⟩
        rw [hLen]
        simp only [List.mem_cons]
        by_cases hBias : idx = biasIdx
        · subst hBias
          simp only [true_or, ↓reduceIte, hNd.1] at hStepHi hRec ⊢
          linarith only [hStepHi, hRec.2.2]
        · have hNe : biasIdx ≠ idx := Ne.symm hBias
          simp only [hBias, hNe, false_or, ↓reduceIte] at hStepHi hRec ⊢
          linarith only [hStepHi, hRec.2.2]
    have h17 : (cfg.controlDim : ℚ) = 17 := by
      dsimp only [cfg, AgentConfig.forWire, AgentConfig.default, AgentConfig.controlDim]; norm_num
    let tau64 := (List.finRange cfg.controlDim).foldl (fun s idx =>
      s.add ((Conversion.widen (ha0.slots.get idx).alpha).mul
        ((Conversion.widen (phi.get idx)).mul (Conversion.widen (phi.get idx)))))
      (Binary64.ofUInt64 0)
    have h0 := hFold (List.finRange cfg.controlDim) (Binary64.ofUInt64 0) b64OfZero_fin
      (by rw [b64OfZero_num]) (by rw [b64OfZero_num, List.length_finRange, h17]; norm_num)
      (List.nodup_finRange _)
    rw [List.length_finRange, b64OfZero_num, zero_add, h17] at h0
    simp only [List.mem_finRange, ↓reduceIte] at h0
    have hNF := narrow_error_of_abs_le tau64 h0.1 (by
      rw [abs_of_nonneg h0.2.1]; exact le_trans h0.2.2 (by norm_num))
    have hNN : 0 ≤ numerical32 (Conversion.narrow tau64) :=
      narrow_nonneg_num tau64 h0.1 hNF.1 h0.2.1
    exact ⟨hNF.1, hNN, le_trans (q_add_le_of_abs hNF.2) (le_trans (add_le_add h0.2.2 le_rfl)
      (by norm_num))⟩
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
        have hA := b64_add_zero_l _ _ hF hM.1 h0
          (by rw [hM.2, abs_zero]; exact le_trans q_zero_le_64 (by norm_num))
        exact ih _ hA.1 (hA.2.trans hM.2)
    have h64 := hFold (List.finRange cfg.controlDim) (Binary64.ofUInt64 0)
      b64OfZero_fin b64OfZero_num
    exact narrow_zero_of_num64 _ h64.1 h64.2
  have hOneSubT : Binary32.one.sub (defaultControlConfig.valueBound.range.saturate
      (ha0.traceDotCosted phi).val) = Binary32.one := by
    have hC : defaultControlConfig.valueBound.range.Contains (ha0.traceDotCosted phi).val :=
      ⟨hTDot.1,
        (numerical32_order _ _ defaultControlConfig.valueBound.range.lowerFinite hTDot.1).mp
          (by rw [valueBound_lower_num, hTDot.2]; norm_num),
        (numerical32_order _ _ hTDot.1 defaultControlConfig.valueBound.range.upperFinite).mp
          (by rw [valueBound_upper_num, hTDot.2]; norm_num)⟩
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
      have hTauGt0 : 0 < numerical32 tau := lt_trans (by norm_num) hTauPos
      have hRatioLo : (1 / 5 : ℚ) - 1 / 1000 ≤
          numerical32 defaultControlConfig.eta / numerical32 tau := by
        rw [le_div_iff₀ hTauGt0, hEtaV]; linarith only [hTau.2.2]
      have hRatioHi : numerical32 defaultControlConfig.eta / numerical32 tau ≤ 1 := by
        rw [div_le_iff₀ hTauGt0, one_mul, hEtaV]; exact le_of_lt hTauPos
      have hDiv := b32_div_finite_error_small defaultControlConfig.eta tau hEtaF hTau.1
        (ne_of_gt hTauGt0)
        (by rw [abs_of_nonneg (div_nonneg (by rw [hEtaV]; norm_num) (le_of_lt hTauGt0))]
            exact le_trans hRatioHi (by norm_num))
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
          le_trans (by norm_num) (le_trans (sub_le_sub_right hRatioLo _) (q_sub_le_of_abs hDiv.2))
        by_cases hOver1 : numerical32 (defaultControlConfig.eta.div tau) ≤ 1
        · have hCont : Acorn.Poly.unitInterval.Contains (defaultControlConfig.eta.div tau) :=
            ⟨hDiv.1, (numerical32_order _ _ Acorn.Poly.unitInterval.lowerFinite hDiv.1).mp (by
                rw [show numerical32 Acorn.Poly.unitInterval.lower = 0 from binary32_zero_numerical]
                exact le_trans (by norm_num) hDVLo),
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
            exact not_lt.mpr (le_trans (by norm_num) hDVLo)
          have hNN : (defaultControlConfig.eta.div tau).isNaN = false :=
            Binary32.finite_not_nan _ hDiv.1
          have hEq1 :
              Acorn.Poly.unitInterval.saturate (defaultControlConfig.eta.div tau) =
                Binary32.one := by
            unfold Interval32.saturate
            rw [Binary32.saturate_eq_less, hNN, Bool.false_or, hNotLo, hGt1]
            rfl
          rw [hEq1, binary32_one_numerical]; norm_num
      exact ⟨hSatC.1, hSatLo, hSatHi⟩
    · simp only [Bool.eq_false_iff.mpr hGt, Bool.false_eq_true, ↓reduceIte]
      rw [defaultEta_div_self_sat]
      exact ⟨binary32_one_finite, by rw [binary32_one_numerical]; norm_num,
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
        rw [numerical32_fieldUnits _ hPhiF, hMag0, hZ, fieldUnits_zero]; simp
      rw [h0, abs_zero] at hPhiGe; norm_num at hPhiGe
    simp only [hNotZ, decide_eq_true hPhiF, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte]
    have hAl := (hCredSlot ⟨0, cfg.controlDimPos⟩).2
    have hScNN : 0 ≤ numerical32 scale := le_trans (by norm_num) hScaleBounds.2.1
    have hAlNN : 0 ≤ numerical32 (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha :=
      le_trans (by norm_num) hAl.2.1
    have hScAlHi :
        numerical32 scale * numerical32 (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha ≤
          1 / 8 :=
      le_trans (mul_le_mul hScaleBounds.2.2 hAl.2.2 hAlNN zero_le_one) (by rw [one_mul])
    have hSAF : (scale.mul (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha).Finite :=
      b32_mul_finite_of_abs_le scale (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha
        hScaleBounds.1 hAl.1
        (by rw [abs_of_nonneg (mul_nonneg hScNN hAlNN)]; exact le_trans hScAlHi (by norm_num))
    have hSALo : (1 / 2 ^ 42 : ℚ) ≤
        numerical32 (scale.mul (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha) := by
      have hR := binary32_mul_roundNearestEven scale _ hScaleBounds.1 hAl.1 hSAF
      have hP : (1 / 2 ^ 42 : ℚ) ≤
          numerical32 scale * numerical32 (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha :=
        le_trans (by norm_num) (mul_le_mul hScaleBounds.2.1 hAl.2.1 (by norm_num) hScNN)
      have hM := roundNearestEven_mono Format.binary32
        (show (numerical32 (⟨0x2a800000⟩ : Binary32) : ℝ) ≤
            (numerical32 scale : ℝ) *
              (numerical32 (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha : ℝ) from by
          rw [b32_c42_num, ← Rat.cast_mul]; exact Rat.cast_le.mpr hP)
      rw [roundNearestEven_exact32 ⟨0x2a800000⟩ (by decide), b32_c42_num, ← hR] at hM
      exact Rat.cast_le.mp hM
    have hSAHi :
        numerical32 (scale.mul (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha) ≤ 1 / 4 := by
      have hR := binary32_mul_roundNearestEven scale _ hScaleBounds.1 hAl.1 hSAF
      have hP :
          numerical32 scale * numerical32 (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha ≤
            1 / 4 :=
        le_trans hScAlHi (by norm_num)
      have hM := roundNearestEven_mono Format.binary32
        (show (numerical32 scale : ℝ) *
              (numerical32 (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha : ℝ) ≤
            (numerical32 (⟨0x3e800000⟩ : Binary32) : ℝ) from by
          rw [b32_c4_num, ← Rat.cast_mul]; exact Rat.cast_le.mpr hP)
      rw [roundNearestEven_exact32 ⟨0x3e800000⟩ (by decide), b32_c4_num, ← hR] at hM
      exact Rat.cast_le.mp hM
    set sa := scale.mul (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha
    have hSANN : 0 ≤ numerical32 sa := le_trans (by norm_num) hSALo
    have hSaPhiHi : |numerical32 sa * numerical32 (phi.get ⟨0, cfg.controlDimPos⟩)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hSANN]
      exact le_trans (mul_le_mul hSAHi (hPhiAll ⟨0, cfg.controlDimPos⟩).2 (abs_nonneg _)
        (by norm_num)) (by norm_num)
    have hZdF : (sa.mul (phi.get ⟨0, cfg.controlDimPos⟩)).Finite :=
      b32_mul_finite_of_abs_le sa (phi.get ⟨0, cfg.controlDimPos⟩) hSAF hPhiF
        (le_trans hSaPhiHi q_one_le_64)
    set zd := sa.mul (phi.get ⟨0, cfg.controlDimPos⟩)
    have hZdPos : (1 / 2 ^ 55 : ℚ) ≤ |numerical32 zd| := by
      have hP : numerical32 (⟨0x24000000⟩ : Binary32) ≤
          |numerical32 sa * numerical32 (phi.get ⟨0, cfg.controlDimPos⟩)| := by
        rw [b32_c55p_num, abs_mul, abs_of_nonneg hSANN]
        exact le_trans (by norm_num) (mul_le_mul hSALo hPhiGe (by norm_num) hSANN)
      have hB := b32_mul_abs_ge_exact sa (phi.get ⟨0, cfg.controlDimPos⟩)
        ⟨0x24000000⟩ ⟨0xa4000000⟩ hSAF hPhiF hZdF (by decide) (by decide)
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
          (by rw [traceBound_lower_num, hAddZ.2]; exact le_trans (by norm_num) hB.1),
        (numerical32_order _ _ hAddZ.1 defaultControlConfig.traceBound.range.upperFinite).mp
          (by rw [traceBound_upper_num, hAddZ.2]; exact le_trans hB.2 (by norm_num))⟩
    rw [Bounded32.projectSymmetric]
    change 0 < |numerical32
      ((((ha0.slots.get ⟨0, cfg.controlDimPos⟩).z.value.add (zd.mul Binary32.one)).project
        defaultControlConfig.traceBound.range.upper))|
    rw [defaultControlConfig.traceBound.symmetric_project_identity _ hCont, hAddZ.2]
    exact lt_of_lt_of_le (by norm_num) hZdPos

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
      (le_trans hProdHi (by norm_num))
  have hMLo : (1 / 5000 : ℚ) ≤ |numerical32 (z0.mul controlLatentScale32)| := by
    have hP : numerical32 (⟨0x39800000⟩ : Binary32) ≤
        |numerical32 z0 * numerical32 controlLatentScale32| := by
      rw [b32_c4096p_num, abs_mul, controlLatentScale32_num, abs_of_nonneg q_zero_le_16th]
      exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right hz0Lo q_zero_le_16th)
    have hB := b32_mul_abs_ge_exact z0 controlLatentScale32
      ⟨0x39800000⟩ ⟨0xb9800000⟩ hz0F controlLatentScale32_fin hMF (by decide) (by decide)
      (by rw [b32_c4096p_num, b32_c4096n_num]) hP
    rw [b32_c4096p_num] at hB
    exact le_trans (by norm_num) hB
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
