module

public import AcornAgentV2.Step
public import AcornVerif.PortableActivationError
public import AcornVerif.PortableErrorBase
public import AcornVerif.V2.RealSwiftTd

@[expose] public section

namespace AcornVerif.V2.AgentV2SensitivityFloat

open Acorn Acorn.Poly Acorn.Wire Acorn.DiagonalRtu
open Acorn.V2.LatentActionModel Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableActivationError AcornVerif.PortableErrorBase AcornVerif.V2.RealSwiftTd
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat

private theorem qtr {a b c : ℚ} : a ≤ b → b ≤ c → a ≤ c := le_trans
private theorem qel {a b c : ℚ} : a = b → b ≤ c → a ≤ c := le_of_eq_of_le
private theorem qle {a b c : ℚ} : a ≤ b → b = c → a ≤ c := le_of_le_of_eq
private theorem qadd {a b c d : ℚ} : a ≤ b → c ≤ d → a + c ≤ b + d := add_le_add
private theorem qmul_r {a b c : ℚ} : a ≤ b → 0 ≤ c → a * c ≤ b * c := mul_le_mul_of_nonneg_right
private theorem qmul_nn {a b : ℚ} : 0 ≤ a → 0 ≤ b → 0 ≤ a * b := mul_nonneg
private theorem q0le2 : (0 : ℚ) ≤ 2 := zero_le_two
private theorem q0lt2 : (0 : ℚ) < 2 := two_pos
private theorem qabs_of_nn {a : ℚ} : 0 ≤ a → |a| = a := abs_of_nonneg
private theorem qabs_of_pos {a : ℚ} : 0 < a → |a| = a := abs_of_pos
private theorem qabs_mul (a b : ℚ) : |a * b| = |a| * |b| := abs_mul a b
private theorem qabs_one : |(1 : ℚ)| = 1 := abs_one
private theorem qabs_neg (a : ℚ) : |-a| = |a| := abs_neg a
private theorem qone_mul (a : ℚ) : 1 * a = a := one_mul a
private theorem qzero_add (a : ℚ) : 0 + a = a := zero_add a
private theorem q2_pos (k : Int) : (0 : ℚ) < (2 : ℚ) ^ k := zpow_pos q0lt2 k
private theorem q2_nn (k : Int) : (0 : ℚ) ≤ (2 : ℚ) ^ k := (q2_pos k).le
private theorem rtr {a b c : ℝ} : a ≤ b → b ≤ c → a ≤ c := le_trans
private theorem rel {a b c : ℝ} : a = b → b ≤ c → a ≤ c := le_of_eq_of_le
private theorem rle {a b c : ℝ} : a ≤ b → b = c → a ≤ c := le_of_le_of_eq
private theorem rc_0 : ((0 : ℚ) : ℝ) = 0 := Rat.cast_zero
private theorem rc_inj {a b : ℚ} : (a : ℝ) = (b : ℝ) ↔ a = b := Rat.cast_inj
private theorem rc_eq_zero {a : ℚ} : (a : ℝ) = 0 ↔ a = 0 := Rat.cast_eq_zero
private theorem q_abs_le_of_sub {x y c e : ℚ} (hSub : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e :=
  qtr (qle (sub_le_iff_le_add.mp (qtr (abs_sub_abs_le_abs_sub x y) hSub)) (add_comm e |y|))
    (qadd hy le_rfl)
private theorem q_nn (n : Nat) : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
private theorem q_le_nat (a b : Nat) (h : Nat.ble a b = true := by rfl) : (a : ℚ) ≤ (b : ℚ) :=
  Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)
private theorem q_abs_zero_le (n : Nat) : |(0 : ℚ)| ≤ (n : ℚ) :=
  qel (abs_zero (α := ℚ)) (q_nn n)
private theorem qabs_mul_le {a b u v : ℚ} (ha : |a| ≤ u) (hb : |b| ≤ v) : |a * b| ≤ u * v :=
  qel (abs_mul a b) (mul_le_mul ha hb (abs_nonneg b) (qtr (abs_nonneg a) ha))
private theorem b64_fin (x : Binary64)
    (h : Nat.ble (x.magnitude + 1) 0x7ff0000000000000 = true := by rfl) : x.Finite :=
  Nat.le_of_ble_eq_true h
private theorem b32_fin (x : Binary32)
    (h : Nat.ble (x.magnitude + 1) 0x7f800000 = true := by rfl) : x.Finite :=
  Nat.le_of_ble_eq_true h
private theorem q_8388608_eq : (8388608 : ℚ) = (2 : ℚ) ^ (23 : Int) := by norm_num
private theorem q_4503599627370496_eq : (4503599627370496 : ℚ) = (2 : ℚ) ^ (52 : Int) := by norm_num
private theorem q_b32_zpow (x : Binary32) (k m : Int)
    (hx : numerical32 x = (1 : ℚ) * 8388608 * (2 : ℚ) ^ k := by rfl)
    (h : 23 + k = m := by rfl) : numerical32 x = (2 : ℚ) ^ m := by
  rw [hx, one_mul, q_8388608_eq, ← zpow_add₀ (two_ne_zero (α := ℚ)), h]
private theorem q_b32_neg_zpow (x : Binary32) (k m : Int)
    (hx : numerical32 x = (-1 : ℚ) * 8388608 * (2 : ℚ) ^ k := by rfl)
    (h : 23 + k = m := by rfl) : numerical32 x = -((2 : ℚ) ^ m) := by
  rw [hx, neg_one_mul, neg_mul, q_8388608_eq, ← zpow_add₀ (two_ne_zero (α := ℚ)), h]
private theorem q_b64_zpow (x : Binary64) (k m : Int)
    (hx : numerical64 x = (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ k := by rfl)
    (h : 52 + k = m := by rfl) : numerical64 x = (2 : ℚ) ^ m := by
  rw [hx, one_mul, q_4503599627370496_eq, ← zpow_add₀ (two_ne_zero (α := ℚ)), h]
private theorem q_half_eq : (2 : ℚ) ^ (-1 : Int) = 1 / 2 := by norm_num
private theorem q_one_add_eps_le_two : (1 : ℚ) + 1 / 137438953472 ≤ 2 := by norm_num
private theorem q_pow2_52_1021 :
    (2 : ℚ) ^ (52 : Nat) * ((2 : ℚ) ^ (1021 : Nat) * (2 : ℚ) ^ (-1074 : Int)) = 1 / 2 ∧
    (2 : ℚ) ^ (53 : Nat) * ((2 : ℚ) ^ (1021 : Nat) * (2 : ℚ) ^ (-1074 : Int)) = 1 :=
  let h2 : (2 : ℚ) ≠ 0 := two_ne_zero
  ⟨by rw [← zpow_natCast (2 : ℚ) 52, ← zpow_natCast (2 : ℚ) 1021, ← zpow_add₀ h2, ← zpow_add₀ h2]
      exact q_half_eq,
   by rw [← zpow_natCast (2 : ℚ) 53, ← zpow_natCast (2 : ℚ) 1021, ← zpow_add₀ h2, ← zpow_add₀ h2]
      exact zpow_zero (2 : ℚ)⟩
private theorem r_sf_narrow :
    ((1 / 524288 : ℝ) / 2 ≤ ((1 / 1048576 : ℚ) : ℝ)) ∧
    ((2 : ℝ) ^ (4 : Int) = 16) ∧
    ((3000 : ℝ) ≤ (2 : ℝ) ^ (12 : Int)) := by
  norm_num
private theorem r_3000_lt_lim :
    (3000 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
  have h1 : (2 : ℝ) ^ (12 : Int) ≤ (2 : ℝ) ^ (127 : Int) :=
    zpow_le_zpow_right₀ one_le_two (of_decide_eq_true rfl)
  have hLt : (2 : ℝ) ^ (-24 : Int) < (2 : ℝ) ^ (0 : Int) :=
    (zpow_lt_zpow_iff_right₀ one_lt_two).mpr (of_decide_eq_true rfl)
  rw [zpow_zero] at hLt
  have h3 : (1 : ℝ) < 2 - (2 : ℝ) ^ (-24 : Int) :=
    lt_sub_iff_add_lt.mpr (lt_of_lt_of_eq (add_lt_add_right hLt 1) one_add_one_eq_two)
  exact lt_of_le_of_lt (rtr r_sf_narrow.2.2 h1)
    (lt_of_eq_of_lt (one_mul _).symm (mul_lt_mul_of_pos_right h3 (zpow_pos zero_lt_two _)))
private theorem narrow_lim_lt (a : Nat) (h : Nat.ble (a + 1) 3000 = true := by rfl) :
    (a : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) :=
  lt_trans (Nat.cast_lt.mpr (Nat.le_of_ble_eq_true h) : (a : ℝ) < ((3000 : Nat) : ℝ)) r_3000_lt_lim
private theorem ulp_bin32_16 : ulp Format.binary32 ((2 : ℝ) ^ (4 : Int)) = 1 / 524288 := by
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

theorem b64_zero_fin : PortableTrig.zero64.Finite := b64_fin _
theorem b64_zero_num : numerical64 PortableTrig.zero64 = 0 := rfl
theorem b64OfZero_fin : (Binary64.ofUInt64 0).Finite := b64_fin _
theorem b64OfZero_num : numerical64 (Binary64.ofUInt64 0) = 0 := b64_zero_num
theorem b64_one_fin : PortableTrig.one64.Finite := b64_fin _
theorem b64_one_num : numerical64 PortableTrig.one64 = 1 :=
  (q_b64_zpow PortableTrig.one64 (-52) 0).trans (zpow_zero _)
theorem b64_two_fin : PortableTrig.two64.Finite := b64_fin _
theorem b64_two_num : numerical64 PortableTrig.two64 = 2 :=
  (q_b64_zpow PortableTrig.two64 (-51) 1).trans (zpow_one _)
theorem unitSigned_lower_num : numerical32 unitSigned.lower = -1 :=
  (q_b32_neg_zpow unitSigned.lower (-23) 0).trans (congrArg Neg.neg (zpow_zero _))
theorem unitSigned_upper_num : numerical32 unitSigned.upper = 1 := binary32_one_numerical
theorem unitSigned_contains_of_bounds (x : Binary32) (hF : x.Finite)
    (hLo : (-1 : ℚ) ≤ numerical32 x) (hHi : numerical32 x ≤ 1) :
    unitSigned.Contains x :=
  ⟨hF, (numerical32_order _ _ unitSigned.lowerFinite hF).mp (qel unitSigned_lower_num hLo),
    (numerical32_order _ _ hF unitSigned.upperFinite).mp (qle hHi unitSigned_upper_num.symm)⟩
theorem roundNearestEven_binary32_negOne : roundNearestEven Format.binary32 (-1 : ℝ) = -1 := by
  have hR := roundNearestEven_exact32 unitSigned.lower unitSigned.lowerFinite
  rwa [unitSigned_lower_num, Rat.cast_neg, Rat.cast_one] at hR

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
  have hZ : Binary32.zero.Finite := b32_fin _
  have hLe := (numerical32_order x .zero hF hZ).mp (by rw [h0, binary32_zero_numerical])
  have hGe := (numerical32_order .zero x hZ hF).mp (by rw [h0, binary32_zero_numerical])
  have hK : x.key = 0 := Int.le_antisymm hLe hGe
  rw [Binary32.key_eq_negative] at hK
  have hMag : x.magnitude = 0 := by
    cases hNeg : x.negative
    · simp only [hNeg, Bool.false_eq_true, ↓reduceIte] at hK; exact Int.ofNat.inj hK
    · simp only [hNeg, ↓reduceIte] at hK; omega
  have hMod : x.bits.toNat % 2 ^ 31 = 0 := by
    have hA : x.bits.toNat &&& (2 ^ 31 - 1) = 0 := hMag
    rwa [Nat.and_two_pow_sub_one_eq_mod] at hA
  have hLt := x.bits.toNat_lt
  rcases (by omega : x.bits.toNat = 0 ∨ x.bits.toNat = 2 ^ 31) with hC | hC
  · left; cases x; congr; exact UInt32.toNat_inj.mp hC
  · right; cases x; congr; exact UInt32.toNat_inj.mp hC

theorem b32_zero_or_negZero_num (x : Binary32)
    (h : x = Binary32.zero ∨ x = Binary32.zero.negate) :
    x.Finite ∧ numerical32 x = 0 := by
  rcases h with rfl | rfl
  · exact ⟨binary32_zero_finite, binary32_zero_numerical⟩
  · exact ⟨by decide, by decide⟩

theorem b64_mul_zero_l (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) : (x.mul y).Finite ∧ numerical64 (x.mul y) = 0 :=
  let hF := (binary64_mul_finite_error x y hx hy
    (by rw [hx0, zero_mul, abs_zero]; exact q_nn 4096)).1
  ⟨hF, rc_eq_zero.mp (by
    have hR := binary64_mul_roundNearestEven x y hx hy hF
    rwa [hx0, rc_0, zero_mul, roundNearestEven_zero] at hR)⟩

theorem b64_mul_zero_r (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical64 y = 0) : (x.mul y).Finite ∧ numerical64 (x.mul y) = 0 :=
  let hF := (binary64_mul_finite_error x y hx hy
    (by rw [hy0, mul_zero, abs_zero]; exact q_nn 4096)).1
  ⟨hF, rc_eq_zero.mp (by
    have hR := binary64_mul_roundNearestEven x y hx hy hF
    rwa [hy0, rc_0, mul_zero, roundNearestEven_zero] at hR)⟩

theorem b64_add_zero_l (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) (hyB : |numerical64 y| ≤ 4000) :
    (x.add y).Finite ∧ numerical64 (x.add y) = numerical64 y :=
  let hF := (binary64_add_finite_error x y hx hy
    (by rw [hx0, qzero_add]; exact qtr hyB (q_le_nat 4000 4096))).1
  ⟨hF, rc_inj.mp (by
    have hR := binary64_add_roundNearestEven x y hx hy hF
    rwa [hx0, rc_0, zero_add, roundNearestEven_exact64 y hy] at hR)⟩

theorem b64_add_zero_r (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical64 y = 0) (hxB : |numerical64 x| ≤ 4000) :
    (x.add y).Finite ∧ numerical64 (x.add y) = numerical64 x :=
  let hF := (binary64_add_finite_error x y hx hy
    (by rw [hy0, add_zero]; exact qtr hxB (q_le_nat 4000 4096))).1
  ⟨hF, rc_inj.mp (by
    have hR := binary64_add_roundNearestEven x y hx hy hF
    rwa [hy0, rc_0, add_zero, roundNearestEven_exact64 x hx] at hR)⟩

theorem b64_sub_zero_zero (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) (hy0 : numerical64 y = 0) :
    (x.sub y).Finite ∧ numerical64 (x.sub y) = 0 :=
  let hF := (binary64_sub_finite_error x y hx hy
    (by rw [hx0, hy0, sub_self, abs_zero]; exact q_nn 4096)).1
  ⟨hF, rc_eq_zero.mp (by
    have hR := binary64_sub_roundNearestEven x y hx hy hF
    rwa [hx0, hy0, rc_0, sub_self, roundNearestEven_zero] at hR)⟩

theorem narrow_zero_of_num64 (y : Binary64) (hy : y.Finite) (hy0 : numerical64 y = 0) :
    (Conversion.narrow y).Finite ∧ numerical32 (Conversion.narrow y) = 0 :=
  let hF := narrow_finite_of_abs_lt y hy (by
    rw [hy0, rc_0, abs_zero]; exact lt_of_eq_of_lt Nat.cast_zero.symm (narrow_lim_lt 0))
  ⟨hF, rc_eq_zero.mp (by
    have hR := narrow_roundNearestEven y hy hF
    rwa [hy0, rc_0, roundNearestEven_zero] at hR)⟩

theorem narrow_error_of_abs_le (y : Binary64) (hy : y.Finite) (hB : |numerical64 y| ≤ 16) :
    (Conversion.narrow y).Finite ∧
      |numerical32 (Conversion.narrow y) - numerical64 y| ≤ 1 / 1048576 :=
  let hBR16 : |(numerical64 y : ℝ)| ≤ (16 : ℝ) :=
    rel (Rat.cast_abs (K := ℝ) (numerical64 y)).symm
      (rle ((Rat.cast_le (K := ℝ)).mpr hB) (Rat.cast_ofNat (α := ℝ) 16))
  let hF : (Conversion.narrow y).Finite :=
    narrow_finite_of_abs_lt y hy
      (lt_of_le_of_lt hBR16 (lt_of_eq_of_lt (Nat.cast_ofNat (R := ℝ) (n := 16)).symm
        (narrow_lim_lt 16)))
  let hU : ulp Format.binary32 (numerical64 y : ℝ) ≤ 1 / 524288 :=
    rel (ulp_abs Format.binary32 _).symm (rle (ulp_mono Format.binary32 (abs_nonneg _)
      (rle hBR16 r_sf_narrow.2.1.symm)) ulp_bin32_16)
  ⟨hF, (Rat.cast_le (K := ℝ)).mp (by
    rw [Rat.cast_abs, Rat.cast_sub, narrow_roundNearestEven y hy hF]
    exact rtr (roundNearestEven_half_ulp Format.binary32 (numerical64 y : ℝ))
      (rtr (div_le_div_of_nonneg_right hU zero_le_two) r_sf_narrow.1))⟩

theorem b64_finite_not_nan (x : Binary64) (h : x.Finite) : x.isNaN = false :=
  decide_eq_false (Nat.not_lt_of_ge (Nat.le_of_lt h))

private theorem bit63_zero_of_mod_zero {b : Nat}
    (h1 : b % 2 ^ 52 = 0) (h2 : (b / 2 ^ 52) % 2 ^ 11 = 0) : b % 2 ^ 63 = 0 := by omega

theorem tanhWide64_zero_of_num64 (x : Binary64) (hx : x.Finite) (h0 : numerical64 x = 0) :
    (PortableTrig.tanhWide64 x).Finite ∧ numerical64 (PortableTrig.tanhWide64 x) = 0 := by
  unfold PortableTrig.tanhWide64
  have hNN : x.isNaN = false := b64_finite_not_nan x hx
  have hMag0 : PortableTrig.isZero64 x = true := by
    have hU : (Conversion.magnitudeUnits64 x : ℚ) * (2 : ℚ) ^ (-1074 : Int) = 0 := by
      have hNum := numerical64_units x hx
      rw [h0] at hNum
      cases hSg : UnpackedFloat.Sign.ofBitVec
          (UnpackedFloat.unpackSign (spec := Format.binary64) x.bits.toBitVec)
      · rw [hSg, signCoefficient, mul_assoc, neg_one_mul] at hNum; exact neg_eq_zero.mp hNum.symm
      · rw [hSg, signCoefficient, mul_assoc, one_mul] at hNum; exact hNum.symm
    have hPow : (0 : ℚ) < (2 : ℚ) ^ (-1074 : Int) := zpow_pos zero_lt_two _
    have hMag : Conversion.magnitudeUnits64 x = 0 :=
      Nat.cast_eq_zero.mp ((mul_eq_zero.mp hU).resolve_right (ne_of_gt hPow))
    rw [Conversion.fields64_units] at hMag; dsimp only at hMag
    have hExp0 : ((x.bits >>> 52) &&& 0x7ff).toNat = 0 := by
      by_contra hNe
      rw [ite_eq_right hNe] at hMag
      have hPos : 0 < (2 ^ 52 + (x.bits &&& 0xfffffffffffff).toNat) *
          2 ^ (((x.bits >>> 52) &&& 0x7ff).toNat - 1) :=
        Nat.mul_pos (Nat.add_pos_left (Nat.two_pow_pos 52) _) (Nat.two_pow_pos _)
      exact Nat.ne_of_gt hPos hMag
    rw [ite_eq_left hExp0] at hMag
    have hFracMod : x.bits.toNat % 2 ^ 52 = 0 := by
      have hM : (0xfffffffffffff : UInt64).toNat = 2 ^ 52 - 1 := rfl
      rw [UInt64.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod] at hMag
      exact hMag
    have hExpMod : (x.bits.toNat / 2 ^ 52) % 2 ^ 11 = 0 := by
      have hM : (0x7ff : UInt64).toNat = 2 ^ 11 - 1 := rfl
      have hS : (52 : UInt64).toNat % 64 = 52 := rfl
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hS, Nat.shiftRight_eq_div_pow, hM,
        Nat.and_two_pow_sub_one_eq_mod] at hExp0
      exact hExp0
    have hM63 : (0x7fffffffffffffff : UInt64).toNat = 2 ^ 63 - 1 := rfl
    have hAnd : (x.bits &&& (0x7fffffffffffffff : UInt64)).toNat = 0 := by
      rw [UInt64.toNat_and, hM63, Nat.and_two_pow_sub_one_eq_mod]
      exact bit63_zero_of_mod_zero hFracMod hExpMod
    unfold PortableTrig.isZero64
    exact beq_iff_eq.mpr (UInt64.toNat_inj.mp hAnd)
  simp only [hNN, hMag0, Bool.false_eq_true, ↓reduceIte]
  exact ⟨b64_zero_fin, b64_zero_num⟩

private theorem exp_negOne_le_four_ninths : Real.exp (-(1 : ℝ)) ≤ 4 / 9 := by
  have hExpHalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ)
    rwa [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h
  have hExpOne : (9 / 4 : ℝ) ≤ Real.exp (1 : ℝ) := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    exact le_trans (by norm_num) (mul_le_mul hExpHalf hExpHalf (by norm_num)
      (le_of_lt (Real.exp_pos _)))
  rw [Real.exp_neg, ← inv_div]
  exact inv_anti₀ (by norm_num) hExpOne

theorem realTanh_abs_ge_three_eighths (r : ℝ) (hr : 1 / 2 ≤ |r|) :
    3 / 8 ≤ |realTanh r| := by
  have hPos : ∀ u : ℝ, 1 / 2 ≤ u → 3 / 8 ≤ realTanh u := fun u hu => by
    rw [realTanh_eq_neg_exp]
    have h2u : (1 : ℝ) ≤ 2 * u := by
      have h := mul_le_mul_of_nonneg_left hu zero_le_two
      rwa [mul_one_div_cancel two_ne_zero] at h
    have hE := le_trans (Real.exp_le_exp.mpr (neg_le_neg h2u)) exp_negOne_le_four_ninths
    have hD : (0 : ℝ) < 1 + Real.exp (-(2 * u)) := add_pos zero_lt_one (Real.exp_pos _)
    rw [le_div_iff₀ hD]
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hE) (by norm_num))
      (le_trans (by norm_num) (sub_le_sub_left hE 1))
  rcases le_or_gt 0 r with hNN | hNeg
  · rw [abs_of_nonneg hNN] at hr
    have hT := hPos r hr
    rwa [abs_of_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 3 / 8) hT)]
  · rw [abs_of_neg hNeg] at hr
    have hT := hPos (-r) hr
    rw [realTanh_odd] at hT
    rw [abs_of_neg (neg_pos.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 8) hT))]
    exact hT

theorem realTanh_lower_ratio (u : ℝ) (hu : 0 ≤ u) :
    u / (1 + u) ≤ realTanh u := by
  rw [realTanh_eq_neg_exp]
  have hExp : 1 + 2 * u ≤ Real.exp (2 * u) := by
    rw [add_comm]; exact Real.add_one_le_exp (2 * u)
  have h12u : (0 : ℝ) < 1 + 2 * u :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg zero_le_two hu)
  have hNeg : Real.exp (-(2 * u)) ≤ 1 / (1 + 2 * u) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ h12u hExp
  have hDen : (0 : ℝ) < 1 + Real.exp (-(2 * u)) := add_pos zero_lt_one (Real.exp_pos _)
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one hu) hDen]
  have hMul : Real.exp (-(2 * u)) * (1 + 2 * u) ≤ 1 := (le_div_iff₀ h12u).mp hNeg
  let e := Real.exp (-(2 * u))
  have hEq : (1 - e) * (1 + u) - u * (1 + e) = 1 - e * (1 + 2 * u) := by
    rw [sub_mul, one_mul, mul_add, mul_one, mul_add, mul_one, mul_add, mul_one,
      two_mul, mul_add, mul_comm u e, sub_sub, add_left_comm (e + e * u) u,
      add_assoc e (e * u), ← sub_sub, add_sub_cancel_right]
  exact sub_nonneg.mp (hEq ▸ sub_nonneg.mpr hMul)

theorem realTanh_abs_eq (r : ℝ) : |realTanh r| = realTanh |r| := by
  rcases le_or_gt (0 : ℝ) r with hNN | hNeg
  · rw [abs_of_nonneg hNN, abs_of_nonneg]
    exact le_trans (div_nonneg hNN (add_nonneg zero_le_one hNN)) (realTanh_lower_ratio _ hNN)
  · rw [abs_of_neg hNeg]
    have hNN : 0 ≤ -r := neg_nonneg.mpr (le_of_lt hNeg)
    have hPos : 0 ≤ realTanh (-r) :=
      le_trans (div_nonneg hNN (add_nonneg zero_le_one hNN)) (realTanh_lower_ratio (-r) hNN)
    rw [realTanh_odd] at hPos
    rw [abs_of_nonpos (neg_nonneg.mp hPos), realTanh_odd]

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
    rw [List.foldl_cons, vec_get_replicate]; exact ih acc

theorem narrowTanh64_zero_eq :
    narrowTanh64 PortableTrig.zero64 = zeroLatent := of_decide_eq_true rfl

theorem encodeObs_empty_zero {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (i : Fin cfg.obsDim) :
    (encodeObs cfg (emptyObs maxTokens maxScalars)).get i = zeroLatent := by
  have hSc : accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos
      (emptyObs maxTokens maxScalars).scalars (emptyObs maxTokens maxScalars).scalarMask =
      (Vector.replicate cfg.scalarBuckets PortableTrig.zero64,
        Vector.replicate cfg.scalarBuckets PortableTrig.zero64) :=
    foldl_scalar_allFalse cfg.scalarBuckets cfg.scalarBucketsPos _ _ _
  by_cases hT : i.val < cfg.tokenBuckets
  · have h1 := encodeObs_get_token cfg (emptyObs maxTokens maxScalars) ⟨i.val, hT⟩
    change (encodeObs cfg (emptyObs maxTokens maxScalars)).get i = _ at h1
    exact h1.trans
      ((congrArg narrowTanh64 (Vector.getElem_replicate hT)).trans narrowTanh64_zero_eq)
  · by_cases hV : i.val < cfg.tokenBuckets + cfg.scalarBuckets
    · have hj : i.val - cfg.tokenBuckets < cfg.scalarBuckets := by omega
      have h1 := encodeObs_get_scalarVal cfg (emptyObs maxTokens maxScalars)
        ⟨i.val - cfg.tokenBuckets, hj⟩
      have hIdx : (⟨cfg.tokenBuckets + (i.val - cfg.tokenBuckets),
          by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = i :=
        Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hT))
      rw [hIdx, hSc, vec_get_replicate, narrowTanh64_zero_eq] at h1; exact h1
    · have hLt := i.isLt; unfold AgentConfig.obsDim at hLt
      have hj : i.val - (cfg.tokenBuckets + cfg.scalarBuckets) < cfg.scalarBuckets := by omega
      have h1 := encodeObs_get_scalarMask cfg (emptyObs maxTokens maxScalars)
        ⟨i.val - (cfg.tokenBuckets + cfg.scalarBuckets), hj⟩
      have hIdx : (⟨cfg.tokenBuckets + cfg.scalarBuckets +
          (i.val - (cfg.tokenBuckets + cfg.scalarBuckets)),
          by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = i :=
        Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hV))
      rw [hIdx, hSc, vec_get_replicate, narrowTanh64_zero_eq] at h1; exact h1

theorem dotProduct64_zero_rhs {d : Nat} (row : Vector Acorn.DiagonalRtu.Finite32 d)
    (x : Vector Binary32 d) (hx : ∀ j : Fin d, (x.get j).Finite ∧ numerical32 (x.get j) = 0) :
    (Acorn.DiagonalRtu.dotProduct64 row x).Finite ∧
      numerical64 (Acorn.DiagonalRtu.dotProduct64 row x) = 0 := by
  rw [Acorn.DiagonalRtu.dotProduct64_def]
  have hFold : ∀ (items : List (Fin d)) (acc : Binary64), acc.Finite → numerical64 acc = 0 →
      let out := items.foldl
        (fun a j => a.add ((Conversion.widen (row.get j).value).mul (Conversion.widen (x.get j))))
        acc
      out.Finite ∧ numerical64 out = 0 := fun items => by
    induction items with
    | nil => exact fun acc hF h0 => ⟨hF, h0⟩
    | cons j rest ih =>
      intro acc hF h0; rw [List.foldl_cons]
      have hM := b64_mul_zero_r _ _ (Conversion.widen_finite _ (row.get j).finite)
        (Conversion.widen_finite _ (hx j).1)
        ((numerical_widen_exact _ (hx j).1).trans (hx j).2)
      have hA := b64_add_zero_l _ _ hF hM.1 h0 (qel (congrArg _ hM.2) (q_abs_zero_le 4000))
      exact ih _ hA.1 (hA.2.trans hM.2)
  exact hFold (List.finRange d) PortableTrig.zero64 b64_zero_fin b64_zero_num

private theorem u32_nonneg_key (u : UInt32) (hu : u.toNat < 2 ^ 31) :
    (⟨u⟩ : Binary32).key = u.toNat := by
  rw [Binary32.key_eq_negative]
  have hNeg : (⟨u⟩ : Binary32).negative = false :=
    Bool.eq_false_iff.mpr fun h => (Nat.not_le.mpr hu) ((Binary32.negative_iff ⟨u⟩).mp h)
  rw [hNeg]; change ((u.toNat &&& (2 ^ 31 - 1) : Nat) : Int) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hu]

private theorem u32_fin_of_lt (u : UInt32) (hu : u.toNat < 0x7f800000) :
    (⟨u⟩ : Binary32).Finite := by
  change u.toNat &&& (2 ^ 31 - 1) < 0x7f800000
  rw [Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_eq_of_lt (Nat.lt_trans hu (Nat.le_of_ble_eq_true rfl))]
  exact hu

theorem signedBandWord32_abs_bounds (baseBits : UInt32) (word : UInt64)
    (hBase : baseBits.toNat + 0x7fff80 < 0x7f800000) :
    let w := signedBandWord32 baseBits word
    w.Finite ∧
      numerical32 ⟨baseBits⟩ ≤ |numerical32 w| ∧
      |numerical32 w| ≤ numerical32 ⟨baseBits + 0x7fff80⟩ := by
  have hM := signedBandWord32_magnitude baseBits word
    (Nat.lt_trans hBase (Nat.le_of_ble_eq_true rfl))
  let w := signedBandWord32 baseBits word
  have hWFin : w.Finite := Nat.lt_of_le_of_lt hM.2 hBase
  let a : Binary32 := ⟨w.bits &&& 0x7fffffff⟩
  have hIdem : (w.bits &&& 0x7fffffff) &&& 0x7fffffff = w.bits &&& 0x7fffffff := by
    rw [UInt32.and_assoc]; rfl
  have hAMag : a.magnitude = w.magnitude := congrArg UInt32.toNat hIdem
  have hAFin : a.Finite := lt_of_eq_of_lt hAMag hWFin
  have hANeg : a.negative = false := by
    change ((w.bits &&& 0x7fffffff) &&& 0x80000000 != 0) = false
    rw [UInt32.and_assoc, show (0x7fffffff : UInt32) &&& 0x80000000 = 0 from rfl,
      UInt32.and_zero]; rfl
  have hAKey : a.key = w.magnitude := by
    rw [Binary32.key_eq_negative, hANeg, hAMag]; rfl
  have hAVal : numerical32 a = |numerical32 w| := by
    have hANonneg : 0 ≤ numerical32 a :=
      qel binary32_zero_numerical.symm
        ((numerical32_order .zero a (b32_fin _) hAFin).mpr
          (le_of_le_of_eq (Int.natCast_nonneg _) hAKey.symm))
    have hAbsEq : |numerical32 a| = |numerical32 w| := by
      rw [numerical32_fieldUnits a hAFin, numerical32_fieldUnits w hWFin, hAMag,
        abs_mul, abs_mul, abs_mul, abs_mul]
      have hS : ∀ s : Sign, |signCoefficient s| = 1 := fun s => by
        cases s
        · exact (abs_neg (1 : ℚ)).trans abs_one
        · exact abs_one
      rw [hS, hS]
    exact (abs_of_nonneg hANonneg).symm.trans hAbsEq
  have hAdd32 : (baseBits + 0x7fff80).toNat = baseBits.toNat + 0x7fff80 :=
    (UInt32.toNat_add _ _).trans (Nat.mod_eq_of_lt (Nat.lt_trans hBase (Nat.le_of_ble_eq_true rfl)))
  have hBaseLt : baseBits.toNat < 0x7f800000 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hBase
  have hLoFin := u32_fin_of_lt baseBits hBaseLt
  have hHiFin := u32_fin_of_lt (baseBits + 0x7fff80) (lt_of_eq_of_lt hAdd32 hBase)
  have hLoKey := u32_nonneg_key baseBits (Nat.lt_trans hBaseLt (Nat.le_of_ble_eq_true rfl))
  have hHiKey : (⟨baseBits + 0x7fff80⟩ : Binary32).key = baseBits.toNat + 0x7fff80 := by
    rw [u32_nonneg_key _ (lt_of_eq_of_lt hAdd32 (Nat.lt_trans hBase (Nat.le_of_ble_eq_true rfl))),
      hAdd32]; rfl
  exact ⟨hWFin,
    qle ((numerical32_order ⟨baseBits⟩ a hLoFin hAFin).mpr
      (le_of_eq_of_le hLoKey (le_of_le_of_eq (Int.ofNat_le.mpr hM.1) hAKey.symm))) hAVal,
    qel hAVal.symm ((numerical32_order a ⟨baseBits + 0x7fff80⟩ hAFin hHiFin).mpr
      (le_of_eq_of_le hAKey (le_of_le_of_eq (Int.ofNat_le.mpr hM.2) hHiKey.symm)))⟩

private theorem rtuWeightMax_le : numerical32 ⟨rtuWeightBaseBits + 0x7fff80⟩ ≤ 1 :=
  qle ((numerical32_order ⟨rtuWeightBaseBits + 0x7fff80⟩ Binary32.one (b32_fin _)
    binary32_one_finite).mpr (of_decide_eq_true (rfl : decide _ = true))) binary32_one_numerical

theorem v2NonZeroRtuWeight_bounds (w : UInt64) :
    (1 / 2 : ℚ) ≤ |numerical32 (v2NonZeroRtuWeight w).value| ∧
      |numerical32 (v2NonZeroRtuWeight w).value| ≤ 1 :=
  let h := signedBandWord32_abs_bounds rtuWeightBaseBits w (Nat.le_of_ble_eq_true rfl)
  ⟨qel ((q_b32_zpow ⟨rtuWeightBaseBits⟩ (-24) (-1)).trans q_half_eq).symm h.2.1,
    qtr h.2.2 rtuWeightMax_le⟩

theorem u64_or_shift_mask (a b : UInt64) :
    (((a ||| b) >>> 52) &&& (0x7ff : UInt64)) =
      ((a >>> 52) &&& (0x7ff : UInt64)) ||| ((b >>> 52) &&& (0x7ff : UInt64)) := by
  apply UInt64.eq_of_toBitVec_eq; ext i
  rw [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_and,
    UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftRight, UInt64.toBitVec_shiftRight,
    UInt64.toBitVec_or]
  change (((a.toBitVec ||| b.toBitVec) >>> 52 &&& (0x7ff : BitVec 64))[i]) =
    (((a.toBitVec >>> 52 &&& (0x7ff : BitVec 64)) |||
      (b.toBitVec >>> 52 &&& (0x7ff : BitVec 64)))[i])
  simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_ushiftRight,
    BitVec.getLsbD_or, Bool.and_or_distrib_right]

theorem u64_and_or_distrib (a b mask : UInt64) :
    ((a ||| b) &&& mask) = (a &&& mask) ||| (b &&& mask) := by
  apply UInt64.eq_of_toBitVec_eq; ext i
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or,
    Bool.and_or_distrib_right]

theorem tokenContribution64_bounds_of_hash (h : UInt64) :
    let signBit := (h &&& 1) <<< 63
    let levelBits := ((h >>> 1) &&& 0xff) <<< 44
    let c : Binary64 := ⟨signBit ||| (0x3fe0000000000000 : UInt64) ||| levelBits⟩
    c.Finite ∧ (1 / 2 : ℚ) ≤ |numerical64 c| ∧ |numerical64 c| ≤ 1 := by
  let c : Binary64 :=
    ⟨((h &&& 1) <<< 63) ||| (0x3fe0000000000000 : UInt64) ||| (((h >>> 1) &&& 0xff) <<< 44)⟩
  have hBit : h &&& (1 : UInt64) = 0 ∨ h &&& (1 : UInt64) = 1 := by
    have hLt : (h &&& (1 : UInt64)).toNat < 2 :=
      Nat.lt_of_le_of_lt (le_of_eq_of_le (UInt64.toNat_and _ _) Nat.and_le_right)
        (Nat.le_of_ble_eq_true rfl)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hLt with hZ | hO
    · exact Or.inl (UInt64.toNat_inj.mp (Nat.lt_one_iff.mp hZ))
    · exact Or.inr (UInt64.toNat_inj.mp hO)
  have hLvl52 : (((h >>> 1) &&& (0xff : UInt64)) <<< 44).toNat < 2 ^ 52 := by
    have hK : ((h >>> 1) &&& (0xff : UInt64)).toNat < 2 ^ 8 :=
      Nat.lt_of_le_of_lt (le_of_eq_of_le (UInt64.toNat_and _ _) Nat.and_le_right)
        (Nat.le_of_ble_eq_true rfl)
    have hM : ((h >>> 1) &&& (0xff : UInt64)).toNat * 2 ^ 44 < 2 ^ 52 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hK (Nat.two_pow_pos 44)) (Nat.le_refl _)
    rw [UInt64.toNat_shiftLeft, show (44 : UInt64).toNat % 64 = 44 from rfl,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (Nat.lt_trans hM (Nat.pow_lt_pow_right
        (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)))]
    exact hM
  have hExp : ((c.bits >>> 52) &&& (0x7ff : UInt64)).toNat = 1022 := by
    change (((((h &&& (1 : UInt64)) <<< 63 ||| (0x3fe0000000000000 : UInt64)) |||
      (((h >>> 1) &&& (0xff : UInt64)) <<< 44)) >>> 52) &&& (0x7ff : UInt64)).toNat =
      1022
    rw [u64_or_shift_mask, u64_or_shift_mask]
    have hS : ((((h &&& (1 : UInt64)) <<< 63) >>> 52) &&& (0x7ff : UInt64)) = 0 := by
      rcases hBit with hC | hC <;> rw [hC] <;> rfl
    have hZ : (((h >>> 1) &&& (0xff : UInt64)) <<< 44) >>> 52 = 0 :=
      UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_shiftRight, show (52 : UInt64).toNat % 64 = 52 from rfl,
          Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hLvl52)
    rw [hS, hZ]; rfl
  have hFin : c.Finite := by
    unfold Binary64.Finite Binary64.magnitude
    have hS0 : (((h &&& (1 : UInt64)) <<< 63) &&& (0x7fffffffffffffff : UInt64)) = 0 :=
      by rcases hBit with hC | hC <;> rw [hC] <;> rfl
    have hB : c.bits &&& (0x7fffffffffffffff : UInt64) =
        (0x3fe0000000000000 : UInt64) |||
          ((((h >>> 1) &&& (0xff : UInt64)) <<< 44) &&&
            (0x7fffffffffffffff : UInt64)) := by
      change ((((h &&& (1 : UInt64)) <<< 63 ||| (0x3fe0000000000000 : UInt64)) |||
        (((h >>> 1) &&& (0xff : UInt64)) <<< 44)) &&& (0x7fffffffffffffff : UInt64)) =
        _
      rw [u64_and_or_distrib, u64_and_or_distrib, hS0,
        show (0x3fe0000000000000 : UInt64) &&& (0x7fffffffffffffff : UInt64) =
          0x3fe0000000000000 from rfl, UInt64.zero_or]
    have hLvl : ((((h >>> 1) &&& (0xff : UInt64)) <<< 44) &&&
        (0x7fffffffffffffff : UInt64)).toNat < 2 ^ 62 := by
      rw [UInt64.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_left
        (Nat.lt_trans hLvl52 (Nat.pow_lt_pow_right (Nat.le_of_ble_eq_true rfl)
          (Nat.le_of_ble_eq_true rfl)))
    rw [hB, UInt64.toNat_or]
    exact Nat.lt_trans (Nat.or_lt_two_pow (n := 62) (Nat.le_of_ble_eq_true rfl) hLvl)
      (Nat.le_of_ble_eq_true rfl)
  have hAbs : |numerical64 c| =
      (Conversion.magnitudeUnits64 c : ℚ) * (2 : ℚ) ^ (-1074 : Int) := by
    rw [numerical64_units c hFin, qabs_mul, qabs_mul, qabs_of_pos (q2_pos (-1074)),
      qabs_of_nn (a := (Conversion.magnitudeUnits64 c : ℚ)) (Nat.cast_nonneg _)]
    cases UnpackedFloat.Sign.ofBitVec
      (UnpackedFloat.unpackSign (spec := Format.binary64) c.bits.toBitVec)
    · rw [signCoefficient, qabs_neg, qabs_one, qone_mul]
    · rw [signCoefficient, qabs_one, qone_mul]
  have hU : Conversion.magnitudeUnits64 c =
      (2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat) * 2 ^ 1021 := by
    have hSub : ((c.bits >>> 52) &&& (0x7ff : UInt64)).toNat - 1 = 1021 :=
      congrArg (· - 1) hExp
    rw [Conversion.fields64_units]; dsimp only
    rw [ite_eq_right (ne_of_eq_of_ne hExp (Nat.succ_ne_zero 1021))]
    exact congrArg (fun k => (2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat) * 2 ^ k) hSub
  have hFr := Conversion.fraction64_bound c.bits
  have hPowPos : (0 : ℚ) ≤ (2 : ℚ) ^ (1021 : Nat) * (2 : ℚ) ^ (-1074 : Int) :=
    qmul_nn (pow_nonneg q0le2 _) (q2_nn _)
  refine ⟨hFin, ?_, ?_⟩
  · rw [hAbs, hU, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← q_pow2_52_1021.1]
    have hCast : ((2 ^ 52 : Nat) : ℚ) ≤ ((2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat : Nat) : ℚ) :=
      Nat.cast_le.mpr (Nat.le_add_right _ _)
    rw [Nat.cast_pow, Nat.cast_ofNat] at hCast
    exact qmul_r hCast hPowPos
  · rw [hAbs, hU, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← q_pow2_52_1021.2]
    have hCast : ((2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat : Nat) : ℚ) ≤ ((2 ^ 53 : Nat) : ℚ) :=
      Nat.cast_le.mpr (Nat.le_of_lt (Nat.add_lt_add_left hFr (2 ^ 52)))
    rw [Nat.cast_pow, Nat.cast_ofNat] at hCast
    exact qmul_r hCast hPowPos

theorem tokenContribution64_bounds (word : Features.SensorWord) :
    let c := tokenContribution64 word
    c.Finite ∧ (1 / 2 : ℚ) ≤ |numerical64 c| ∧ |numerical64 c| ≤ 1 :=
  tokenContribution64_bounds_of_hash (tokenHash word)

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
    have hProdLe : |numerical32 (row.get b).value * numerical32 (x.get b)| ≤ 1 :=
      le_of_le_of_eq (qabs_mul_le hRowB hxB.2) (mul_one (1 : ℚ))
    have hM := binary64_mul_finite_error _ _ hW1 hW2 (by
      rw [numerical_widen_exact _ (row.get b).finite, numerical_widen_exact _ hxB.1]
      exact qtr hProdLe (q_le_nat 1 4096))
    have hM2 := hM.2
    rw [numerical_widen_exact _ (row.get b).finite, numerical_widen_exact _ hxB.1] at hM2
    exact ⟨hM.1, qtr (q_abs_le_of_sub hM2 hProdLe) q_one_add_eps_le_two⟩
  have hWZeroF : (Conversion.widen Binary32.zero).Finite :=
    Conversion.widen_finite _ binary32_zero_finite
  have hWZeroN : numerical64 (Conversion.widen Binary32.zero) = 0 :=
    (numerical_widen_exact _ binary32_zero_finite).trans binary32_zero_numerical
  let hZeroTerm (j : Fin d) (hNe : j ≠ b) : (term j).Finite ∧ numerical64 (term j) = 0 :=
    let hxj := hxZ j hNe
    b64_mul_zero_r _ _ (Conversion.widen_finite _ (row.get j).finite)
      (by rw [hxj]; exact hWZeroF) (by rw [hxj]; exact hWZeroN)
  have hFoldNotMem : ∀ (items : List (Fin d)) (acc : Binary64),
      b ∉ items → acc.Finite → |numerical64 acc| ≤ 1000 →
      (items.foldl (fun a j => a.add (term j)) acc).Finite ∧
        numerical64 (items.foldl (fun a j => a.add (term j)) acc) = numerical64 acc :=
    fun items => by
    induction items with
    | nil => exact fun acc _ hF _ => ⟨hF, rfl⟩
    | cons j rest ih =>
      intro acc hNM hF hB; rw [List.foldl_cons]
      have hTj := hZeroTerm j (fun h => hNM (by subst h; exact List.mem_cons_self))
      have hA := b64_add_zero_r acc (term j) hF hTj.1 hTj.2 (qtr hB (q_le_nat 1000 4000))
      have hRec := ih _ (fun hm => hNM (List.mem_cons_of_mem j hm)) hA.1
        (qel (congrArg (fun t : ℚ => |t|) hA.2) hB)
      exact ⟨hRec.1, hRec.2.trans hA.2⟩
  have hFoldMem : ∀ (items : List (Fin d)) (acc : Binary64),
      items.Nodup → b ∈ items → acc.Finite → numerical64 acc = 0 →
      (items.foldl (fun a j => a.add (term j)) acc).Finite ∧
        numerical64 (items.foldl (fun a j => a.add (term j)) acc) = numerical64 (term b) :=
    fun items => by
    induction items with
    | nil => intro _ _ hMem; cases hMem
    | cons j rest ih =>
      intro acc hNd hMem hF h0; rw [List.nodup_cons] at hNd; rw [List.foldl_cons]
      by_cases hEq : j = b
      · subst hEq
        have hA := b64_add_zero_l acc (term j) hF hProdF.1 h0 (qtr hProdF.2 (q_le_nat 2 4000))
        have hRec := hFoldNotMem rest _ hNd.1 hA.1
          (qel (congrArg (fun t : ℚ => |t|) hA.2) (qtr hProdF.2 (q_le_nat 2 1000)))
        exact ⟨hRec.1, hRec.2.trans hA.2⟩
      · have hTj := hZeroTerm j hEq
        have hA := b64_add_zero_r acc (term j) hF hTj.1 hTj.2
          (qel (congrArg (fun t : ℚ => |t|) h0) (q_abs_zero_le 4000))
        exact ih _ hNd.2 ((List.mem_cons.mp hMem).resolve_left (Ne.symm hEq)) hA.1 (hA.2.trans h0)
  rw [Acorn.DiagonalRtu.dotProduct64_def]
  have hRes := hFoldMem (List.finRange d) PortableTrig.zero64
    (List.nodup_finRange d) (List.mem_finRange b) b64_zero_fin b64_zero_num
  exact ⟨hRes.1, hProdF.1, hRes.2⟩

end AcornVerif.V2.AgentV2SensitivityFloat
