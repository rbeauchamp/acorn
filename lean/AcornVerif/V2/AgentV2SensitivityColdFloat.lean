module

public import AcornAgentV2.Select
public import AcornVerif.V2.RealSwiftTd
public import AcornVerif.V2.SmdpOptionPlanner
public import AcornVerif.V2.AgentV2SensitivityFloat

@[expose] public section

namespace AcornVerif.V2.AgentV2SensitivityColdFloat

open Acorn Acorn.Poly Acorn.Wire
open Acorn.V2.Agent Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd

private theorem q_nn (n : Nat) : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n

private theorem q_div_nn (a b : Nat) : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) :=
  div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)

private theorem q_pos (n : Nat) (h : Nat.ble 1 n = true) : (0 : ℚ) < (n : ℚ) :=
  Nat.cast_pos.mpr (Nat.le_of_ble_eq_true h)

private theorem q_le_nat (a b : Nat) (h : Nat.ble a b = true) : (a : ℚ) ≤ (b : ℚ) :=
  Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_div_le_nat (a b c : Nat) (hb : Nat.ble 1 b = true)
    (h : Nat.ble a (c * b) = true) : (a : ℚ) / (b : ℚ) ≤ (c : ℚ) := by
  rw [div_le_iff₀ (q_pos b hb), ← Nat.cast_mul]; exact q_le_nat _ _ h

private theorem q_div_le_div (a b c d : Nat) (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : Nat.ble (a * d) (c * b) = true) : (a : ℚ) / (b : ℚ) ≤ (c : ℚ) / (d : ℚ) := by
  rw [div_le_div_iff₀ (q_pos b hb) (q_pos d hd), ← Nat.cast_mul, ← Nat.cast_mul]
  exact q_le_nat _ _ h

private theorem q_abs_le_of_sub {x y c e : ℚ} (h : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e := by
  have h1 := sub_le_iff_le_add'.mp (le_trans (abs_sub_abs_le_abs_sub x y) h)
  exact h1.trans (add_le_add hy le_rfl)

private theorem q_add_le_of_abs {a b e : ℚ} (h : |a - b| ≤ e) : a ≤ b + e :=
  sub_le_iff_le_add'.mp (abs_le.mp h).2

private theorem q_sub_ge_of_abs {a b e : ℚ} (h : |a - b| ≤ e) : b - e ≤ a :=
  sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp h).1)

private theorem q_tri2 {a b c e1 e2 : ℚ} (h1 : |a - b| ≤ e1) (h2 : |b - c| ≤ e2) :
    |a - c| ≤ e1 + e2 := by
  have hEq : a - c = (a - b) + (b - c) := by rw [sub_add_sub_cancel]
  rw [hEq]; exact le_trans (abs_add_le _ _) (add_le_add h1 h2)

private theorem q_tri3 {a b c d e1 e2 e3 : ℚ}
    (h1 : |a - b| ≤ e1) (h2 : |b - c| ≤ e2) (h3 : |c - d| ≤ e3) :
    |a - d| ≤ e1 + e2 + e3 :=
  q_tri2 (q_tri2 h1 h2) h3

private theorem b64Zero_fin : binary64Zero.Finite :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)
private theorem b64Zero_num : numerical64 binary64Zero = 0 := rfl
private theorem b64Zero_key : binary64Zero.key = 0 := rfl
private theorem b64One_fin : binary64One.Finite :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)
private theorem b64One_num : numerical64 binary64One = 1 := by
  change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1; norm_num
private theorem b64Add00 : binary64Zero.add binary64Zero = binary64Zero := rfl
private theorem b64Add0N0 : binary64Zero.add ⟨0x8000000000000000⟩ = binary64Zero := rfl
private theorem b64Widen0 : Conversion.widen Binary32.zero = binary64Zero := rfl
private theorem b64Widen1 : Conversion.widen Binary32.one = binary64One := rfl
private theorem b64Narrow0 :
    (Conversion.narrow binary64Zero).Finite ∧ numerical32 (Conversion.narrow binary64Zero) = 0 :=
  ⟨Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl), rfl⟩
private theorem b64NarrowN0 :
    (Conversion.narrow ⟨0x8000000000000000⟩).Finite ∧
      numerical32 (Conversion.narrow ⟨0x8000000000000000⟩) = 0 :=
  ⟨Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl), rfl⟩
private theorem b32Zero_key : Binary32.zero.key = 0 := rfl
private theorem b32Tanh0 : Portable.tanh Binary32.zero = Binary32.zero := rfl
private theorem b32TanhN0 : Portable.tanh Binary32.zero.negate = Binary32.zero := rfl
private theorem b64Cont_eq : binary64One.sub (Conversion.widen defaultOptionTermProb.value) =
    ⟨0x3fe8000000000000⟩ := rfl
private theorem b64Cont_fin : (⟨0x3fe8000000000000⟩ : Binary64).Finite :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)
private theorem b64Cont_num : numerical64 (⟨0x3fe8000000000000⟩ : Binary64) = 3 / 4 := by
  change (1 : ℚ) * 6755399441055744 * (2 : ℚ) ^ (-53 : Int) = 3 / 4; norm_num
private theorem weightLo_num : numerical32 weightRange.lower = -16 := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = -16; norm_num
private theorem weightHi_num : numerical32 weightRange.upper = 16 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = 16; norm_num
private theorem valueLo_num : numerical32 valueRange.lower = -64 := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = -64; norm_num
private theorem valueHi_num : numerical32 valueRange.upper = 64 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = 64; norm_num
private theorem rewardLo_num : numerical32 rewardRange.lower = -64 := valueLo_num
private theorem rewardHi_num : numerical32 rewardRange.upper = 64 := valueHi_num
private theorem r_lim_4 : (4 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Nat) := by
  norm_num
private theorem r_lim_16 : (16 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Nat) := by
  norm_num

theorem b64_zero_or_negZero (x : Binary64) (hF : x.Finite) (h0 : numerical64 x = 0) :
    x = binary64Zero ∨ x = ⟨0x8000000000000000⟩ := by
  have hLe := (numerical64_order x binary64Zero hF b64Zero_fin).mp (by rw [h0, b64Zero_num])
  have hGe := (numerical64_order binary64Zero x b64Zero_fin hF).mp (by rw [h0, b64Zero_num])
  have hK : x.key = 0 := by rw [b64Zero_key] at hLe hGe; omega
  unfold Binary64.key at hK
  have hMag : x.magnitude = 0 := by split at hK <;> omega
  unfold Binary64.magnitude at hMag
  have hM : (0x7fffffffffffffff : UInt64).toNat = 2 ^ 63 - 1 := rfl
  rw [UInt64.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod] at hMag
  have hLt := x.bits.toNat_lt
  have hCases : x.bits.toNat = 0 ∨ x.bits.toNat = 2 ^ 63 := by omega
  rcases hCases with hC | hC
  · left; cases x; congr; exact UInt64.toNat_inj.mp hC
  · right; cases x; congr; exact UInt64.toNat_inj.mp hC

theorem b32_zero_or_negZero (x : Binary32) (hF : x.Finite) (h0 : numerical32 x = 0) :
    x = Binary32.zero ∨ x = Binary32.zero.negate := by
  have hLe := (numerical32_order x .zero hF binary32_zero_finite).mp
    (by rw [h0, binary32_zero_numerical])
  have hGe := (numerical32_order .zero x binary32_zero_finite hF).mp
    (by rw [h0, binary32_zero_numerical])
  have hK : x.key = 0 := by rw [b32Zero_key] at hLe hGe; omega
  rw [Binary32.key_eq_negative] at hK
  have hMag : x.magnitude = 0 := by
    cases hN : x.negative <;> simp only [hN, ↓reduceIte, Bool.false_eq_true] at hK <;> omega
  unfold Binary32.magnitude at hMag
  have hM : (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 := rfl
  rw [UInt32.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod] at hMag
  have hLt := x.bits.toNat_lt
  have hCases : x.bits.toNat = 0 ∨ x.bits.toNat = 2 ^ 31 := by omega
  rcases hCases with hC | hC
  · left; cases x; congr; exact UInt32.toNat_inj.mp hC
  · right; cases x; congr; exact UInt32.toNat_inj.mp hC

theorem b64_mul_zero_l (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) : (x.mul y).Finite ∧ numerical64 (x.mul y) = 0 := by
  have hF := (binary64_mul_finite_error x y hx hy
    (by rw [hx0, zero_mul, abs_zero]; exact q_nn 16777216)).1
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
  exact ⟨hF, (Rat.cast_eq_zero (α := ℝ)).mp hR⟩

theorem b64_mul_zero_r (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical64 y = 0) : (x.mul y).Finite ∧ numerical64 (x.mul y) = 0 := by
  have hF := (binary64_mul_finite_error x y hx hy
    (by rw [hy0, mul_zero, abs_zero]; exact q_nn 16777216)).1
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hR
  exact ⟨hF, (Rat.cast_eq_zero (α := ℝ)).mp hR⟩

theorem b64_add_zero_zero (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) (hy0 : numerical64 y = 0) :
    (x.add y).Finite ∧ numerical64 (x.add y) = 0 := by
  have hF := (binary64_add_finite_error x y hx hy
    (by rw [hx0, hy0, add_zero, abs_zero]; exact q_nn 16777216)).1
  have hR := binary64_add_roundNearestEven x y hx hy hF
  rw [hx0, hy0, Rat.cast_zero, add_zero, roundNearestEven_zero] at hR
  exact ⟨hF, (Rat.cast_eq_zero (α := ℝ)).mp hR⟩

theorem b32_mul_zero_l (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical32 x = 0) : (x.mul y).Finite ∧ numerical32 (x.mul y) = 0 := by
  have hF := AcornVerif.V2.AgentV2SensitivityFloat.b32_mul_finite_of_abs_le x y hx hy
    (by rw [hx0, zero_mul, abs_zero]; exact q_nn 64)
  have hR := binary32_mul_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
  exact ⟨hF, (Rat.cast_eq_zero (α := ℝ)).mp hR⟩

theorem b32_mul_zero_r (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical32 y = 0) : (x.mul y).Finite ∧ numerical32 (x.mul y) = 0 := by
  have hF := AcornVerif.V2.AgentV2SensitivityFloat.b32_mul_finite_of_abs_le x y hx hy
    (by rw [hy0, mul_zero, abs_zero]; exact q_nn 64)
  have hR := binary32_mul_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hR
  exact ⟨hF, (Rat.cast_eq_zero (α := ℝ)).mp hR⟩

theorem b32_add_zero_zero (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical32 x = 0) (hy0 : numerical32 y = 0) :
    (x.add y).Finite ∧ numerical32 (x.add y) = 0 := by
  rcases b32_zero_or_negZero x hx hx0 with rfl | rfl <;>
    rcases b32_zero_or_negZero y hy hy0 with rfl | rfl <;>
    exact ⟨Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl), rfl⟩

theorem b32_sub_zero_zero (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical32 x = 0) (hy0 : numerical32 y = 0) :
    (x.sub y).Finite ∧ numerical32 (x.sub y) = 0 := by
  rcases b32_zero_or_negZero x hx hx0 with rfl | rfl <;>
    rcases b32_zero_or_negZero y hy hy0 with rfl | rfl <;>
    exact ⟨Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl), rfl⟩

private theorem b64_add_zero_exact_l (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) (hyB : |numerical64 y| ≤ 16) :
    (x.add y).Finite ∧ numerical64 (x.add y) = numerical64 y := by
  have hF := (binary64_add_finite_error x y hx hy
    (by rw [hx0, zero_add]; exact le_trans hyB (q_le_nat 16 16777216 rfl))).1
  have hR := binary64_add_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_add, roundNearestEven_exact64 y hy] at hR
  exact ⟨hF, (Rat.cast_inj (α := ℝ)).mp hR⟩

private theorem b64_add_zero_exact_r (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical64 y = 0) (hxB : |numerical64 x| ≤ 16) :
    (x.add y).Finite ∧ numerical64 (x.add y) = numerical64 x := by
  have hF := (binary64_add_finite_error x y hx hy
    (by rw [hy0, add_zero]; exact le_trans hxB (q_le_nat 16 16777216 rfl))).1
  have hR := binary64_add_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, add_zero, roundNearestEven_exact64 x hx] at hR
  exact ⟨hF, (Rat.cast_inj (α := ℝ)).mp hR⟩

private theorem b64_mul_one_exact_l (y : Binary64) (hy : y.Finite) (hyB : |numerical64 y| ≤ 16) :
    (binary64One.mul y).Finite ∧ numerical64 (binary64One.mul y) = numerical64 y := by
  have hF := (binary64_mul_finite_error binary64One y b64One_fin hy
    (by rw [b64One_num, one_mul]; exact le_trans hyB (q_le_nat 16 16777216 rfl))).1
  have hR := binary64_mul_roundNearestEven binary64One y b64One_fin hy hF
  rw [b64One_num, Rat.cast_one, one_mul, roundNearestEven_exact64 y hy] at hR
  exact ⟨hF, (Rat.cast_inj (α := ℝ)).mp hR⟩

private theorem b64_narrow_zero (x : Binary64) (hx : x.Finite) (h0 : numerical64 x = 0) :
    (Conversion.narrow x).Finite ∧ numerical32 (Conversion.narrow x) = 0 := by
  rcases b64_zero_or_negZero x hx h0 with rfl | rfl
  · exact b64Narrow0
  · exact b64NarrowN0

private theorem b64_tanh_narrow_zero (x : Binary64) (hx : x.Finite) (h0 : numerical64 x = 0) :
    Portable.tanh (Conversion.narrow x) = Binary32.zero := by
  rcases b64_zero_or_negZero x hx h0 with rfl | rfl
  · exact b32Tanh0
  · exact b32TanhN0

private theorem b64_narrow_exact32 (w : Binary64) (x : Binary32) (hw : w.Finite) (hx : x.Finite)
    (hEq : numerical64 w = numerical32 x) (hB : |numerical32 x| ≤ 16) :
    (Conversion.narrow w).Finite ∧ numerical32 (Conversion.narrow w) = numerical32 x := by
  have hNarF : (Conversion.narrow w).Finite := by
    apply narrow_finite_of_abs_lt w hw
    have hR : |(numerical64 w : ℝ)| ≤ 16 := by
      rw [← Rat.cast_abs, hEq]
      exact (Rat.cast_le (K := ℝ)).mpr hB
    exact lt_of_le_of_lt hR r_lim_16
  have hNarR := narrow_roundNearestEven w hw hNarF
  rw [hEq, roundNearestEven_exact32 x hx] at hNarR
  exact ⟨hNarF, (Rat.cast_inj (α := ℝ)).mp hNarR⟩

private theorem project_in_range_eq (range : Interval32) (B : ℚ)
    (hLoR : numerical32 range.lower ≤ -B) (hHiR : B ≤ numerical32 range.upper)
    (x : Binary32) (hx : x.Finite) (hB : |numerical32 x| ≤ B) :
    numerical32 (Bounded32.project range x).value = numerical32 x := by
  have hAbs := abs_le.mp hB
  change numerical32 (range.saturate x) = numerical32 x
  rw [Interval32.saturate, Binary32.saturate_eq_less, Binary32.finite_not_nan x hx, Bool.false_or]
  have hNotL : x.less range.lower = false := by
    rw [numerical32_less x range.lower hx range.lowerFinite, decide_eq_false_iff_not]
    exact not_lt.mpr (le_trans hLoR hAbs.1)
  have hNotU : range.upper.less x = false := by
    rw [numerical32_less range.upper x range.upperFinite hx, decide_eq_false_iff_not]
    exact not_lt.mpr (le_trans hAbs.2 hHiR)
  rw [hNotL, hNotU, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]

private theorem modelWeight_abs_le_16 (b : ModelWeight) : |numerical32 b.value| ≤ 16 := by
  have hLo := (numerical32_order _ _ weightRange.lowerFinite b.legal.1).mpr b.legal.2.1
  have hHi := (numerical32_order _ _ b.legal.1 weightRange.upperFinite).mpr b.legal.2.2
  rw [weightLo_num] at hLo; rw [weightHi_num] at hHi
  exact abs_le.mpr ⟨hLo, hHi⟩

private theorem foldl_add_zero64 {α : Type} (f : α → Binary64)
    (hf : ∀ a, (f a).Finite ∧ numerical64 (f a) = 0) (items : List α) :
    items.foldl (fun acc a => acc.add (f a)) binary64Zero = binary64Zero := by
  induction items with
  | nil => rfl
  | cons idx rest ih =>
    rw [List.foldl_cons]
    rcases b64_zero_or_negZero _ (hf idx).1 (hf idx).2 with hEq | hEq
    · rw [hEq, b64Add00]; exact ih
    · rw [hEq, b64Add0N0]; exact ih

theorem dotProductWide_anyWeights_zeroLatent {d : Nat} (w : Vector ModelWeight d) :
    (dotProductWideCosted w (Vector.replicate d zeroLatent)).val = binary64Zero := by
  rw [dotProductWideCosted_val_eq]
  exact foldl_add_zero64 _ (fun idx => by
    have hZ : (Vector.replicate d zeroLatent).get idx = zeroLatent :=
      Vector.getElem_replicate idx.isLt
    rw [hZ, show Conversion.widen zeroLatent.value = binary64Zero from b64Widen0]
    exact b64_mul_zero_r (Conversion.widen (w.get idx).value) binary64Zero
      (Conversion.widen_finite _ (w.get idx).legal.1) b64Zero_fin b64Zero_num) (List.finRange d)

theorem dotProductWide_anyWeights_zeroCoords {d : Nat} (w : Vector ModelWeight d) (z : LatentVec d)
    (hZ0 : ∀ i : Fin d, numerical32 (z.get i).value = 0) :
    (dotProductWideCosted w z).val = binary64Zero := by
  rw [dotProductWideCosted_val_eq]
  exact foldl_add_zero64 _ (fun idx =>
    b64_mul_zero_r (Conversion.widen (w.get idx).value) (Conversion.widen (z.get idx).value)
      (Conversion.widen_finite _ (w.get idx).legal.1)
      (Conversion.widen_finite _ (z.get idx).legal.1)
      (by rw [numerical_widen_exact _ (z.get idx).legal.1]; exact hZ0 idx)) (List.finRange d)

theorem dotProductWide_zeroWeights_anyLatent {d : Nat} (w : Vector ModelWeight d)
    (hW0 : ∀ i : Fin d, numerical32 (w.get i).value = 0) (z : LatentVec d) :
    (dotProductWideCosted w z).val = binary64Zero := by
  rw [dotProductWideCosted_val_eq]
  exact foldl_add_zero64 _ (fun idx =>
    b64_mul_zero_l (Conversion.widen (w.get idx).value) (Conversion.widen (z.get idx).value)
      (Conversion.widen_finite _ (w.get idx).legal.1)
      (Conversion.widen_finite _ (z.get idx).legal.1)
      (by rw [numerical_widen_exact _ (w.get idx).legal.1]; exact hW0 idx)) (List.finRange d)

theorem linearHead_eval_zero_eq {d : Nat} (head : LinearHead d) :
    (head.eval (Vector.replicate d zeroLatent)).value =
      (Bounded32.project valueRange
        (Conversion.narrow (binary64Zero.add (Conversion.widen head.bias.value)))).value := by
  rw [LinearHead.eval_eq, affineWideCosted_val_eq, dotProductWide_anyWeights_zeroLatent]

theorem initialLinearHead16_eval_zero :
    ((LinearHead.initial 16).eval (Vector.replicate 16 zeroLatent)).value = Binary32.zero := by
  rw [linearHead_eval_zero_eq, LinearHead.initial_bias]; rfl

theorem linearHead_eval_zero_num {d : Nat} (head : LinearHead d) :
    numerical32 (head.eval (Vector.replicate d zeroLatent)).value =
      numerical32 head.bias.value := by
  rw [linearHead_eval_zero_eq]
  have hB16 := modelWeight_abs_le_16 head.bias
  have hWF := Conversion.widen_finite head.bias.value head.bias.legal.1
  have hWN := numerical_widen_exact head.bias.value head.bias.legal.1
  have hAdd := b64_add_zero_exact_l binary64Zero (Conversion.widen head.bias.value)
    b64Zero_fin hWF b64Zero_num (by rw [hWN]; exact hB16)
  have hNar := b64_narrow_exact32 _ head.bias.value hAdd.1 head.bias.legal.1
    (hAdd.2.trans hWN) hB16
  rw [project_in_range_eq valueRange 16
    (by rw [valueLo_num]; exact neg_le_neg (q_le_nat 16 64 rfl))
    (by rw [valueHi_num]; exact q_le_nat 16 64 rfl)
    _ hNar.1 (by rw [hNar.2]; exact hB16)]
  exact hNar.2

theorem narrow_add_zero_bias_project_num (b : ModelWeight) :
    numerical32 (Bounded32.project valueRange
      (Conversion.narrow (binary64Zero.add (Conversion.widen b.value)))).value =
      numerical32 b.value := by
  have hEv := linearHead_eval_zero_num (d := 1) ⟨Vector.replicate 1 zeroWeight, b⟩
  rwa [linearHead_eval_zero_eq] at hEv

theorem linearHead_eval_zeroCoords_num {d : Nat} (head : LinearHead d) (z : LatentVec d)
    (hZ0 : ∀ i : Fin d, numerical32 (z.get i).value = 0) :
    numerical32 (head.eval z).value = numerical32 head.bias.value := by
  rw [LinearHead.eval_eq, affineWideCosted_val_eq,
    dotProductWide_anyWeights_zeroCoords head.weights z hZ0]
  exact narrow_add_zero_bias_project_num head.bias

theorem transitionSlice_predict_zero_nextLatent_num {d : Nat} (slice : TransitionSlice d)
    (hB0 : ∀ j : Fin d, numerical32 (slice.bias.get j).value = 0) (j : Fin d) :
    numerical32 ((slice.predictCosted (Vector.replicate d zeroLatent)).val.nextLatent.get j).value =
      0 := by
  rw [(TransitionSlice.predictCosted_val_eq slice (Vector.replicate d zeroLatent)).1,
    AgentV2SensitivityFloat.vec_get_ofFn, dotProductWide_anyWeights_zeroLatent]
  have hZj : ((Vector.replicate d zeroLatent).get j).value = Binary32.zero := by
    rw [AgentV2SensitivityFloat.vec_get_replicate]; rfl
  rw [hZj]
  have hD0 := b64_mul_zero_r (Conversion.widen (slice.diagWeights.get j).value)
    (Conversion.widen Binary32.zero) (Conversion.widen_finite _ (slice.diagWeights.get j).legal.1)
    (b64Widen0 ▸ b64Zero_fin) (b64Widen0 ▸ b64Zero_num)
  have hR0 := b64_mul_zero_l binary64Zero (Conversion.widen (slice.rankOut.get j).value)
    b64Zero_fin (Conversion.widen_finite _ (slice.rankOut.get j).legal.1) b64Zero_num
  have hAdd1 := b64_add_zero_zero _ _ hD0.1 hR0.1 hD0.2 hR0.2
  have hPre64 := b64_add_zero_zero _ (Conversion.widen (slice.bias.get j).value)
    hAdd1.1 (Conversion.widen_finite _ (slice.bias.get j).legal.1) hAdd1.2
    (by rw [numerical_widen_exact _ (slice.bias.get j).legal.1]; exact hB0 j)
  dsimp only
  rw [b64_tanh_narrow_zero _ hPre64.1 hPre64.2]
  exact rfl

theorem transitionSlice_update_zero_bias_num {d : Nat} (slice : TransitionSlice d)
    (hB0 : ∀ j : Fin d, numerical32 (slice.bias.get j).value = 0) (rew : ModelReward) (j : Fin d) :
    numerical32 ((slice.updateCosted defaultPlannerStepSize
      (Vector.replicate d zeroLatent) (Vector.replicate d zeroLatent) rew).val.bias.get j).value =
      0 := by
  rw [(TransitionSlice.updateCosted_bias_eq slice defaultPlannerStepSize
    (Vector.replicate d zeroLatent) (Vector.replicate d zeroLatent) rew).1,
    AgentV2SensitivityFloat.vec_get_ofFn, updateBias64_eq]
  have hZj : ((Vector.replicate d zeroLatent).get j).value = Binary32.zero := by
    rw [AgentV2SensitivityFloat.vec_get_replicate]; rfl
  rw [hZj]
  let nextj := ((slice.predictCosted (Vector.replicate d zeroLatent)).val.nextLatent.get j)
  have hP0 : numerical32 nextj.value = 0 := transitionSlice_predict_zero_nextLatent_num slice hB0 j
  rcases b32_zero_or_negZero _ nextj.legal.1 hP0 with hP | hP <;>
    rcases b32_zero_or_negZero _ (slice.bias.get j).legal.1 (hB0 j) with hB | hB <;>
    rw [hP, hB] <;> rfl

theorem project_discountedCoordRange_zero_num (bound : StrictDiscount) (x : Binary32)
    (hx : x.Finite) (hx0 : numerical32 x = 0) :
    numerical32 (Bounded32.project (discountedCoordRange bound) x).value = 0 := by
  have hXKey : x.key = 0 := by
    rcases b32_zero_or_negZero x hx hx0 with rfl | rfl <;> rfl
  have hNonneg : (0 : Int) ≤ bound.value.key := bound.legal.2.1
  change numerical32 ((discountedCoordRange bound).saturate x) = 0
  rw [Interval32.saturate, Binary32.saturate_eq_less, Binary32.finite_not_nan x hx, Bool.false_or]
  have hNotL : x.less (discountedCoordRange bound).lower = false := by
    rw [Binary32.less_finite x _ hx (discountedCoordRange bound).lowerFinite, hXKey]
    change decide ((0 : Int) < bound.value.negate.key) = false
    rw [binary32_negate_key, decide_eq_false_iff_not]; omega
  have hNotU : (discountedCoordRange bound).upper.less x = false := by
    rw [Binary32.less_finite _ x (discountedCoordRange bound).upperFinite hx, hXKey]
    change decide (bound.value.key < (0 : Int)) = false
    rw [decide_eq_false_iff_not]; omega
  rw [hNotL, hNotU, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]; exact hx0

theorem smdpOptionSlice_predict_zero_outcome_num {d : Nat} (slice : SmdpOptionSlice d)
    (gamma : StrictDiscount)
    (hB0 : ∀ j : Fin d, numerical32 (slice.outcomeBias.get j).value = 0) (j : Fin d) :
    numerical32 ((slice.predictCosted gamma
      (Vector.replicate d zeroLatent)).val.discountedLatent.get j).value = 0 := by
  unfold SmdpOptionSlice.predictCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val,
    CostedWith.attach_val, CostedWith.ofFn_val]
  rw [AgentV2SensitivityFloat.vec_get_ofFn]; unfold predictOutcomeCoord discountedCoordToLatent
  have hZj : ((Vector.replicate d zeroLatent).get j).value = Binary32.zero := by
    rw [AgentV2SensitivityFloat.vec_get_replicate]; rfl
  rw [hZj]
  have hD0 := b64_mul_zero_r (Conversion.widen (slice.outcomeDiag.get j).value)
    (Conversion.widen Binary32.zero) (Conversion.widen_finite _ (slice.outcomeDiag.get j).legal.1)
    (b64Widen0 ▸ b64Zero_fin) (b64Widen0 ▸ b64Zero_num)
  have hPre := b64_add_zero_zero _ (Conversion.widen (slice.outcomeBias.get j).value) hD0.1
    (Conversion.widen_finite _ (slice.outcomeBias.get j).legal.1) hD0.2
    (by rw [numerical_widen_exact _ (slice.outcomeBias.get j).legal.1]; exact hB0 j)
  dsimp only
  rw [b64_tanh_narrow_zero _ hPre.1 hPre.2]
  let gt := (slice.predictGammaTauCosted gamma (Vector.replicate d zeroLatent)).val.toStrictDiscount
  have hSc := b64_mul_zero_r (Conversion.widen gt.value) (Conversion.widen Binary32.zero)
    (Conversion.widen_finite _ gt.legal.1) (b64Widen0 ▸ b64Zero_fin) (b64Widen0 ▸ b64Zero_num)
  have hNar := b64_narrow_zero _ hSc.1 hSc.2
  exact project_discountedCoordRange_zero_num _ _ hNar.1 hNar.2

theorem linearHead_eval_zeroWeights_num {d : Nat} (head : LinearHead d)
    (hW0 : ∀ i : Fin d, numerical32 (head.weights.get i).value = 0) (z : LatentVec d) :
    numerical32 (head.eval z).value = numerical32 head.bias.value := by
  rw [LinearHead.eval_eq, affineWideCosted_val_eq, dotProductWide_zeroWeights_anyLatent _ hW0 z]
  exact narrow_add_zero_bias_project_num head.bias

theorem transitionSlice_predict_zero_reward_num {d : Nat} (slice : TransitionSlice d) :
    numerical32 ((slice.predictCosted (Vector.replicate d zeroLatent)).val.reward.value) =
      numerical32 slice.rewardBias.value := by
  rw [(TransitionSlice.predictCosted_val_eq slice (Vector.replicate d zeroLatent)).2,
    affineWideCosted_val_eq, dotProductWide_anyWeights_zeroLatent]
  exact narrow_add_zero_bias_project_num slice.rewardBias

theorem smdpOptionSlice_predict_zero_reward_num {d : Nat} (slice : SmdpOptionSlice d)
    (gamma : StrictDiscount) :
    numerical32 ((slice.predictCosted gamma (Vector.replicate d zeroLatent)).val.reward.value) =
      numerical32 slice.rewardBias.value := by
  unfold SmdpOptionSlice.predictCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val, CostedWith.attach_val]
  rw [affineWideCosted_val_eq, dotProductWide_anyWeights_zeroLatent]
  exact narrow_add_zero_bias_project_num slice.rewardBias

theorem narrow_abs_err_le_4 (y : Binary64) (hy : y.Finite) (hB : |numerical64 y| ≤ 4) :
    (Conversion.narrow y).Finite ∧
      |numerical32 (Conversion.narrow y) - numerical64 y| ≤ 1 / 4194304 := by
  have hR4 : |(numerical64 y : ℝ)| ≤ 4 := by
    rw [← Rat.cast_abs]; exact (Rat.cast_le (K := ℝ)).mpr hB
  have hNarF : (Conversion.narrow y).Finite :=
    narrow_finite_of_abs_lt y hy (lt_of_le_of_lt hR4 r_lim_4)
  have hNarR := narrow_roundNearestEven y hy hNarF
  have hU : ulp Format.binary32 (numerical64 y : ℝ) ≤ (2 : ℝ) ^ (-21 : Int) := by
    rw [← ulp_abs]
    have h4 : |(numerical64 y : ℝ)| ≤ (2 : ℝ) ^ (2 : Int) :=
      le_trans hR4 (by norm_num)
    have hU4 : ulp Format.binary32 ((2 : ℝ) ^ (2 : Int)) ≤ (2 : ℝ) ^ (-21 : Int) := by
      rw [ulp_zpow]; exact le_rfl
    exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) h4) hU4
  have hErrR : |(numerical32 (Conversion.narrow y) : ℝ) - (numerical64 y : ℝ)| ≤
      ((1 / 4194304 : ℚ) : ℝ) := by
    rw [hNarR]
    exact le_trans (roundNearestEven_half_ulp Format.binary32 (numerical64 y : ℝ))
      (le_trans (div_le_div_of_nonneg_right hU zero_le_two) (by norm_num))
  exact ⟨hNarF, (Rat.cast_le (K := ℝ)).mp (by rw [Rat.cast_abs, Rat.cast_sub]; exact hErrR)⟩

theorem project_in_range_eq_4 (range : Interval32)
    (hLoR : numerical32 range.lower ≤ -4) (hHiR : 4 ≤ numerical32 range.upper)
    (x : Binary32) (hx : x.Finite) (hB : |numerical32 x| ≤ 4) :
    numerical32 (Bounded32.project range x).value = numerical32 x :=
  project_in_range_eq range 4 hLoR hHiR x hx hB

theorem weightRange_bounds :
    numerical32 weightRange.lower ≤ -4 ∧ 4 ≤ numerical32 weightRange.upper :=
  ⟨by rw [weightLo_num]; exact neg_le_neg (q_le_nat 4 16 rfl),
   by rw [weightHi_num]; exact q_le_nat 4 16 rfl⟩

theorem rewardRange_bounds :
    numerical32 rewardRange.lower ≤ -4 ∧ 4 ≤ numerical32 rewardRange.upper :=
  ⟨by rw [rewardLo_num]; exact neg_le_neg (q_le_nat 4 64 rfl),
   by rw [rewardHi_num]; exact q_le_nat 4 64 rfl⟩

theorem traceRange_bounds :
    numerical32 traceRange.lower ≤ -4 ∧ 4 ≤ numerical32 traceRange.upper := rewardRange_bounds

theorem b64_mul_err_8 (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hxb : |numerical64 x| ≤ 8) (hyb : |numerical64 y| ≤ 8) :
    (x.mul y).Finite ∧
      |numerical64 (x.mul y) - numerical64 x * numerical64 y| ≤ 1 / 68719476736 := by
  have h := binary64_mul_finite_error x y hx hy (by
    rw [abs_mul]
    exact le_trans (mul_le_mul hxb hyb (abs_nonneg _) (q_nn 8)) (by norm_num))
  exact ⟨h.1, le_trans h.2 (q_div_le_div 1 137438953472 1 68719476736 rfl rfl rfl)⟩

theorem b64_add_err_8 (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hxb : |numerical64 x| ≤ 8) (hyb : |numerical64 y| ≤ 8) :
    (x.add y).Finite ∧
      |numerical64 (x.add y) - (numerical64 x + numerical64 y)| ≤ 1 / 68719476736 := by
  have h := binary64_add_finite_error x y hx hy
    (le_trans (abs_add_le _ _) (le_trans (add_le_add hxb hyb) (by norm_num)))
  exact ⟨h.1, le_trans h.2 (q_div_le_div 1 137438953472 1 68719476736 rfl rfl rfl)⟩

theorem b64_sub_err_8 (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hxb : |numerical64 x| ≤ 8) (hyb : |numerical64 y| ≤ 8) :
    (x.sub y).Finite ∧
      |numerical64 (x.sub y) - (numerical64 x - numerical64 y)| ≤ 1 / 68719476736 := by
  have h := binary64_sub_finite_error x y hx hy
    (le_trans (abs_sub _ _) (le_trans (add_le_add hxb hyb) (by norm_num)))
  exact ⟨h.1, le_trans h.2 (q_div_le_div 1 137438953472 1 68719476736 rfl rfl rfl)⟩

theorem defaultPlannerStepSize_bounds :
    (9 / 1024 : ℚ) ≤ numerical32 defaultPlannerStepSize.value ∧
      numerical32 defaultPlannerStepSize.value ≤ 11 / 1024 := by
  change (9 / 1024 : ℚ) ≤ (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-30 : Int) ∧
    (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-30 : Int) ≤ 11 / 1024
  norm_num

theorem defaultPlannerGamma_bounds :
    (62 / 64 : ℚ) ≤ numerical32 defaultPlannerGamma.value ∧
      numerical32 defaultPlannerGamma.value ≤ 127 / 128 := by
  change (62 / 64 : ℚ) ≤ (1 : ℚ) * 16646144 * (2 : ℚ) ^ (-24 : Int) ∧
    (1 : ℚ) * 16646144 * (2 : ℚ) ^ (-24 : Int) ≤ 127 / 128
  norm_num

theorem defaultPlannerLambda_bounds :
    (3 / 4 : ℚ) ≤ numerical32 defaultPlannerLambda.value ∧
      numerical32 defaultPlannerLambda.value ≤ 7 / 8 := by
  change (3 / 4 : ℚ) ≤ (1 : ℚ) * 13421773 * (2 : ℚ) ^ (-24 : Int) ∧
    (1 : ℚ) * 13421773 * (2 : ℚ) ^ (-24 : Int) ≤ 7 / 8
  norm_num

private theorem b64_add_mul_narrow_approx (a b c : Binary64) (range : Interval32)
    (haF : a.Finite) (hbF : b.Finite) (hcF : c.Finite)
    (haB : |numerical64 a| ≤ 2) (hbB : |numerical64 b| ≤ 8) (hcB : |numerical64 c| ≤ 8)
    (hProdB : |numerical64 b * numerical64 c| ≤ 1)
    (hLoR : numerical32 range.lower ≤ -4) (hHiR : 4 ≤ numerical32 range.upper) :
    |numerical32 (Bounded32.project range (Conversion.narrow (a.add (b.mul c)))).value -
      (numerical64 a + numerical64 b * numerical64 c)| ≤ 1 / 2097152 := by
  have hMul := b64_mul_err_8 b c hbF hcF hbB hcB
  have hMulAbs : |numerical64 (b.mul c)| ≤ 2 :=
    le_trans (q_abs_le_of_sub hMul.2 hProdB) (by norm_num)
  have hAdd := b64_add_err_8 a (b.mul c) haF hMul.1
    (le_trans haB (q_le_nat 2 8 rfl)) (le_trans hMulAbs (q_le_nat 2 8 rfl))
  have hAddAbs : |numerical64 (a.add (b.mul c))| ≤ 4 :=
    le_trans (q_abs_le_of_sub hAdd.2
      (le_trans (abs_add_le _ _) (add_le_add haB (q_abs_le_of_sub hMul.2 hProdB)))) (by norm_num)
  have hNar := narrow_abs_err_le_4 (a.add (b.mul c)) hAdd.1 hAddAbs
  have hTot : |numerical32 (Conversion.narrow (a.add (b.mul c))) -
      (numerical64 a + numerical64 b * numerical64 c)| ≤ 1 / 2097152 := by
    have hMid : |(numerical64 a + numerical64 (b.mul c)) -
        (numerical64 a + numerical64 b * numerical64 c)| ≤ 1 / 68719476736 := by
      rw [add_sub_add_left_eq_sub]; exact hMul.2
    exact le_trans (q_tri3 hNar.2 hAdd.2 hMid) (by norm_num)
  have hNarAbs : |numerical32 (Conversion.narrow (a.add (b.mul c)))| ≤ 4 :=
    le_trans (q_abs_le_of_sub hTot
      (le_trans (abs_add_le _ _)
        (le_trans (add_le_add haB hProdB) (show (2 : ℚ) + 1 ≤ 3 by norm_num))))
      (by norm_num)
  rw [project_in_range_eq_4 range hLoR hHiR _ hNar.1 hNarAbs]
  exact hTot

theorem updateBias64_approx (err64 : Binary64) (bias : ModelWeight)
    (hErrF : err64.Finite) (hErrB : |numerical64 err64| ≤ 4)
    (hBiasB : |numerical32 bias.value| ≤ 2) :
    |numerical32 (updateBias64 defaultPlannerStepSize err64 bias).value -
      (numerical32 bias.value +
        numerical32 defaultPlannerStepSize.value * numerical64 err64)| ≤ 1 / 2097152 := by
  rw [updateBias64_eq]
  have hAB := defaultPlannerStepSize_bounds
  have hAF := Conversion.widen_finite _ defaultPlannerStepSize.legal.1
  have hAN := numerical_widen_exact _ defaultPlannerStepSize.legal.1
  have hBF := Conversion.widen_finite _ bias.legal.1
  have hBN := numerical_widen_exact _ bias.legal.1
  have hANN : 0 ≤ numerical32 defaultPlannerStepSize.value := le_trans (q_div_nn 9 1024) hAB.1
  have hAAbs : |numerical64 (Conversion.widen defaultPlannerStepSize.value)| ≤ 8 := by
    rw [hAN, abs_of_nonneg hANN]
    exact le_trans hAB.2 (q_div_le_nat 11 1024 8 rfl rfl)
  have hProdB : |numerical64 (Conversion.widen defaultPlannerStepSize.value) *
      numerical64 err64| ≤ 1 := by
    rw [hAN, abs_mul, abs_of_nonneg hANN]
    exact le_trans (mul_le_mul hAB.2 hErrB (abs_nonneg _) (q_div_nn 11 1024)) (by norm_num)
  have h := b64_add_mul_narrow_approx (Conversion.widen bias.value)
    (Conversion.widen defaultPlannerStepSize.value) err64 weightRange
    hBF hAF hErrF (by rw [hBN]; exact hBiasB) hAAbs
    (le_trans hErrB (q_le_nat 4 8 rfl)) hProdB weightRange_bounds.1 weightRange_bounds.2
  rwa [hBN, hAN] at h

theorem updateWeight64_approx (err64 : Binary64) (wt : ModelWeight) (dir : Binary32)
    (hErrF : err64.Finite) (hErrB : |numerical64 err64| ≤ 4)
    (hWtB : |numerical32 wt.value| ≤ 2) (hDirF : dir.Finite)
    (hDir0 : 0 ≤ numerical32 dir) (hDirB : numerical32 dir ≤ 4) :
    |numerical32 (updateWeight64 defaultPlannerStepSize err64 wt dir).value -
      (numerical32 wt.value +
        numerical32 defaultPlannerStepSize.value * numerical64 err64 * numerical32 dir)| ≤
      1 / 2097152 := by
  rw [updateWeight64_eq]
  have hAB := defaultPlannerStepSize_bounds
  have hAF := Conversion.widen_finite _ defaultPlannerStepSize.legal.1
  have hAN := numerical_widen_exact _ defaultPlannerStepSize.legal.1
  have hWF := Conversion.widen_finite _ wt.legal.1
  have hWN := numerical_widen_exact _ wt.legal.1
  have hDF := Conversion.widen_finite _ hDirF
  have hDN := numerical_widen_exact _ hDirF
  have hANN : 0 ≤ numerical32 defaultPlannerStepSize.value := le_trans (q_div_nn 9 1024) hAB.1
  have hAAbs : |numerical64 (Conversion.widen defaultPlannerStepSize.value)| ≤ 8 := by
    rw [hAN, abs_of_nonneg hANN]; exact le_trans hAB.2 (q_div_le_nat 11 1024 8 rfl rfl)
  let m1 := (Conversion.widen defaultPlannerStepSize.value).mul err64
  have hM1 := b64_mul_err_8 _ err64 hAF hErrF hAAbs (le_trans hErrB (q_le_nat 4 8 rfl))
  have hP1B : |numerical32 defaultPlannerStepSize.value * numerical64 err64| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_nonneg hANN]
    exact le_trans (mul_le_mul hAB.2 hErrB (abs_nonneg _) (q_div_nn 11 1024)) (by norm_num)
  have hE1 : |numerical64 m1 - numerical32 defaultPlannerStepSize.value * numerical64 err64| ≤
      1 / 68719476736 := by have h := hM1.2; rwa [hAN] at h
  have hM1Abs : |numerical64 m1| ≤ 1 := le_trans (q_abs_le_of_sub hE1 hP1B) (by norm_num)
  have hDAbs : |numerical64 (Conversion.widen dir)| ≤ 8 := by
    rw [hDN, abs_of_nonneg hDir0]; exact le_trans hDirB (q_le_nat 4 8 rfl)
  let m2 := m1.mul (Conversion.widen dir)
  have hM2 := b64_mul_err_8 m1 (Conversion.widen dir) hM1.1 hDF
    (le_trans hM1Abs (q_le_nat 1 8 rfl)) hDAbs
  have hM2Err : |numerical64 m2 -
      numerical32 defaultPlannerStepSize.value * numerical64 err64 * numerical32 dir| ≤
      5 / 68719476736 := by
    have hE2 : |numerical64 m2 - numerical64 m1 * numerical32 dir| ≤ 1 / 68719476736 := by
      have h := hM2.2; rwa [hDN] at h
    have hMulErr : |numerical64 m1 * numerical32 dir -
        numerical32 defaultPlannerStepSize.value * numerical64 err64 * numerical32 dir| ≤
        4 * (1 / 68719476736) := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hDir0, mul_comm (4 : ℚ)]
      exact mul_le_mul hE1 hDirB hDir0 (q_div_nn 1 68719476736)
    exact le_trans (q_tri2 hE2 hMulErr) (by norm_num)
  have hProdB : |numerical32 defaultPlannerStepSize.value * numerical64 err64 * numerical32 dir| ≤
      1 / 4 := by
    rw [abs_mul, abs_of_nonneg hDir0]
    exact le_trans (mul_le_mul hP1B hDirB hDir0 (q_div_nn 1 16)) (by norm_num)
  have hM2Abs : |numerical64 m2| ≤ 1 := le_trans (q_abs_le_of_sub hM2Err hProdB) (by norm_num)
  let next64 := (Conversion.widen wt.value).add m2
  have hAdd := b64_add_err_8 (Conversion.widen wt.value) m2 hWF hM2.1
    (by rw [hWN]; exact le_trans hWtB (q_le_nat 2 8 rfl)) (le_trans hM2Abs (q_le_nat 1 8 rfl))
  have hEA : |numerical64 next64 - (numerical32 wt.value + numerical64 m2)| ≤ 1 / 68719476736 := by
    have h := hAdd.2; rwa [hWN] at h
  have hNextAbs : |numerical64 next64| ≤ 4 :=
    le_trans (q_abs_le_of_sub hEA
      (le_trans (abs_add_le _ _)
        (le_trans (add_le_add hWtB hM2Abs) (show (2 : ℚ) + 1 ≤ 3 by norm_num)))) (by norm_num)
  have hNar := narrow_abs_err_le_4 next64 hAdd.1 hNextAbs
  have hTot : |numerical32 (Conversion.narrow next64) -
      (numerical32 wt.value +
        numerical32 defaultPlannerStepSize.value * numerical64 err64 * numerical32 dir)| ≤
      1 / 2097152 := by
    have hMid : |(numerical32 wt.value + numerical64 m2) -
        (numerical32 wt.value +
          numerical32 defaultPlannerStepSize.value * numerical64 err64 * numerical32 dir)| ≤
        5 / 68719476736 := by
      rw [add_sub_add_left_eq_sub]; exact hM2Err
    exact le_trans (q_tri3 hNar.2 hEA hMid) (by norm_num)
  have hNarAbs : |numerical32 (Conversion.narrow next64)| ≤ 4 :=
    le_trans (q_abs_le_of_sub hTot
      (le_trans (abs_add_le _ _)
        (le_trans (add_le_add hWtB hProdB) (show (2 : ℚ) + 1 / 4 ≤ 3 by norm_num)))) (by norm_num)
  rw [project_in_range_eq_4 weightRange weightRange_bounds.1 weightRange_bounds.2 _ hNar.1 hNarAbs]
  exact hTot

theorem updateWeight64_zero_of_zero_dir (stepSize : UnitProb) (err64 : Binary64)
    (wt : ModelWeight) (hErrF : err64.Finite) (hErrB : |numerical64 err64| ≤ 128)
    (hWt0 : numerical32 wt.value = 0) :
    numerical32 (updateWeight64 stepSize err64 wt Binary32.zero).value = 0 := by
  rw [updateWeight64_eq]
  have hSF := Conversion.widen_finite _ stepSize.legal.1
  have hS1 : |numerical64 (Conversion.widen stepSize.value)| ≤ 1 := by
    rw [numerical_widen_exact _ stepSize.legal.1]
    have hC := (unitInterval_contains_iff stepSize.value).mp stepSize.legal
    rw [abs_of_nonneg hC.2.1]; exact hC.2.2
  have hM1 := binary64_mul_finite_error _ err64 hSF hErrF (by
    rw [abs_mul]
    have hM := mul_le_mul hS1 hErrB (abs_nonneg _) zero_le_one
    rw [one_mul] at hM; exact le_trans hM (q_le_nat 128 16777216 rfl))
  rw [b64Widen0]
  have hM2 := b64_mul_zero_r _ binary64Zero hM1.1 b64Zero_fin b64Zero_num
  have hW0 : numerical64 (Conversion.widen wt.value) = 0 := by
    rw [numerical_widen_exact _ wt.legal.1, hWt0]
  have hAdd := b64_add_zero_zero _ _ (Conversion.widen_finite _ wt.legal.1) hM2.1 hW0 hM2.2
  rcases b64_zero_or_negZero _ hAdd.1 hAdd.2 with hEq | hEq <;> rw [hEq] <;> rfl

theorem magnitudeEq_zero_false_of_pos (x : Binary32) (hx : x.Finite)
    (hPos : 0 < numerical32 x) : x.magnitudeEq 0 = false := by
  rw [Binary32.magnitudeEq_exact]; simp only [UInt32.toNat_zero, beq_eq_false_iff_ne]
  intro hMag0
  have hK : x.key = 0 := by rw [Binary32.key_eq_negative, hMag0]; split <;> rfl
  have hLe := (numerical32_order x .zero hx binary32_zero_finite).mpr
    (by rw [hK, b32Zero_key])
  rw [binary32_zero_numerical] at hLe; exact not_lt.mpr hLe hPos

theorem weightedScalar_maskOnly0 {actionCount : Nat} (hAct : 0 < actionCount)
    (policyProbs : Vector UnitProb actionCount) (hP0 : policyProbs.get ⟨0, hAct⟩ = oneUnit)
    (hPNe : ∀ a : Fin actionCount, a.val ≠ 0 → policyProbs.get a = zeroUnit)
    (read : Fin actionCount → Binary32) (hRF : ∀ a, (read a).Finite)
    (hB0 : |numerical32 (read ⟨0, hAct⟩)| ≤ 16) :
    let out := (weightedScalarCosted policyProbs binary64One read).val
    out.Finite ∧ numerical64 out = numerical32 (read ⟨0, hAct⟩) := by
  dsimp only
  unfold weightedScalarCosted
  simp only [CostedWith.bind_val, CostedWith.finRange_val,
    CostedWith.foldl_val, CostedWith.op_val]
  have hNL : binary64One.less binary64One = false := rfl
  rw [hNL, ite_eq_right Bool.false_ne_true]
  have hW1 : Conversion.widen oneUnit.value = binary64One := b64Widen1
  have hW0 : Conversion.widen zeroUnit.value = binary64Zero := b64Widen0
  have hF : ∀ (items : List (Fin actionCount)) (acc : Binary64), items.Nodup → acc.Finite →
      ((⟨0, hAct⟩ ∈ items ∧ numerical64 acc = 0) ∨
        (⟨0, hAct⟩ ∉ items ∧ numerical64 acc = numerical32 (read ⟨0, hAct⟩))) →
      let out := items.foldl (fun a idx =>
        a.add ((Conversion.widen (policyProbs.get idx).value).mul (Conversion.widen (read idx))))
        acc
      out.Finite ∧ numerical64 out = numerical32 (read ⟨0, hAct⟩) := by
    intro items; induction items with
    | nil =>
      intro acc _ hAF hSt
      rcases hSt with ⟨hm, _⟩ | ⟨_, hEq⟩
      · exact nomatch hm
      · exact ⟨hAF, hEq⟩
    | cons hd tl ih =>
      intro acc hND hAF hSt; rw [List.foldl_cons]; have hN := List.nodup_cons.mp hND
      by_cases h0 : hd.val = 0
      · have hHd : hd = ⟨0, hAct⟩ := Fin.ext h0; subst hHd
        have hAcc0 : numerical64 acc = 0 := by
          rcases hSt with ⟨_, h0⟩ | ⟨hNot, _⟩
          · exact h0
          · exact absurd List.mem_cons_self hNot
        rw [hP0, hW1]
        have hR0F := Conversion.widen_finite _ (hRF ⟨0, hAct⟩)
        have hR0N := numerical_widen_exact _ (hRF ⟨0, hAct⟩)
        have hM := b64_mul_one_exact_l _ hR0F (by rw [hR0N]; exact hB0)
        have hMN : numerical64 (binary64One.mul (Conversion.widen (read ⟨0, hAct⟩))) =
            numerical32 (read ⟨0, hAct⟩) := hM.2.trans hR0N
        have hA := b64_add_zero_exact_l acc _ hAF hM.1 hAcc0 (by rw [hMN]; exact hB0)
        exact ih _ hN.2 hA.1 (Or.inr ⟨hN.1, hA.2.trans hMN⟩)
      · rw [hPNe hd h0, hW0]
        have hM := b64_mul_zero_l binary64Zero (Conversion.widen (read hd)) b64Zero_fin
          (Conversion.widen_finite _ (hRF hd)) b64Zero_num
        have hAccB : |numerical64 acc| ≤ 16 := by
          rcases hSt with ⟨_, h0⟩ | ⟨_, hEq⟩
          · rw [h0, abs_zero]; exact q_nn 16
          · rw [hEq]; exact hB0
        have hA := b64_add_zero_exact_r acc _ hAF hM.1 hM.2 hAccB
        rcases hSt with ⟨hMem, hAcc0⟩ | ⟨hNot, hEq⟩
        · have hInTl : ⟨0, hAct⟩ ∈ tl :=
            (List.mem_cons.mp hMem).resolve_left (fun h => h0 (congrArg Fin.val h.symm))
          exact ih _ hN.2 hA.1 (Or.inl ⟨hInTl, hA.2.trans hAcc0⟩)
        · exact ih _ hN.2 hA.1
            (Or.inr ⟨fun hm => hNot (List.mem_cons_of_mem _ hm), hA.2.trans hEq⟩)
  exact hF (List.finRange actionCount) binary64Zero (List.nodup_finRange _) b64Zero_fin
    (Or.inl ⟨List.mem_finRange _, b64Zero_num⟩)

theorem policySum_maskOnly0 {actionCount : Nat} (hAct : 0 < actionCount)
    (policyProbs : Vector UnitProb actionCount) (hP0 : policyProbs.get ⟨0, hAct⟩ = oneUnit)
    (hPNe : ∀ a : Fin actionCount, a.val ≠ 0 → policyProbs.get a = zeroUnit) :
    (policySumCosted policyProbs).val = binary64One := by
  have hW1 : Conversion.widen oneUnit.value = binary64One := b64Widen1
  have hW0 : Conversion.widen zeroUnit.value = binary64Zero := b64Widen0
  have hAdd01 : binary64Zero.add binary64One = binary64One := rfl
  have hAdd10 : binary64One.add binary64Zero = binary64One := rfl
  unfold policySumCosted
  rw [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.finRange_val, CostedWith.foldl_val]
  simp only [CostedWith.op_val]
  have hF : ∀ (items : List (Fin actionCount)) (acc : Binary64), items.Nodup →
      ((⟨0, hAct⟩ ∈ items ∧ acc = binary64Zero) ∨ (⟨0, hAct⟩ ∉ items ∧ acc = binary64One)) →
      items.foldl (fun a i => a.add (Conversion.widen (policyProbs.get i).value)) acc =
        binary64One := by
    intro items; induction items with
    | nil =>
      intro acc _ h
      rcases h with ⟨hm, _⟩ | ⟨_, rfl⟩
      · exact nomatch hm
      · rfl
    | cons hd tl ih =>
      intro acc hND hState; rw [List.foldl_cons]; have hN := List.nodup_cons.mp hND
      by_cases h0 : hd.val = 0
      · have hHd : hd = ⟨0, hAct⟩ := Fin.ext h0; subst hHd
        have hAcc0 : acc = binary64Zero := by
          rcases hState with ⟨_, rfl⟩ | ⟨hNot, _⟩
          · rfl
          · exact absurd List.mem_cons_self hNot
        rw [hAcc0, hP0, hW1, hAdd01]; exact ih binary64One hN.2 (Or.inr ⟨hN.1, rfl⟩)
      · rw [hPNe hd h0, hW0]
        rcases hState with ⟨hMem, rfl⟩ | ⟨hNot, rfl⟩
        · rw [b64Add00]
          have hInTl : ⟨0, hAct⟩ ∈ tl :=
            (List.mem_cons.mp hMem).resolve_left (fun h => h0 (congrArg Fin.val h.symm))
          exact ih binary64Zero hN.2 (Or.inl ⟨hInTl, rfl⟩)
        · rw [hAdd10]
          exact ih binary64One hN.2 (Or.inr ⟨fun hm => hNot (List.mem_cons_of_mem _ hm), rfl⟩)
  exact hF (List.finRange actionCount) binary64Zero (List.nodup_finRange _)
    (Or.inl ⟨List.mem_finRange _, rfl⟩)

theorem expectedPredict_maskOnly0_reward {d actionCount : Nat} (hAct : 0 < actionCount)
    (optModel : SmdpOptionModel d actionCount) (policyProbs : Vector UnitProb actionCount)
    (hP0 : policyProbs.get ⟨0, hAct⟩ = oneUnit)
    (hPNe : ∀ a : Fin actionCount, a.val ≠ 0 → policyProbs.get a = zeroUnit) :
    numerical32 ((optModel.expectedPredictCosted
      (Vector.replicate d zeroLatent) policyProbs).val.reward.value) =
      numerical32 (optModel.slices.get ⟨0, hAct⟩).rewardBias.value := by
  have hSum := policySum_maskOnly0 hAct policyProbs hP0 hPNe
  unfold SmdpOptionModel.expectedPredictCosted
  simp only [CostedWith.bind_val, CostedWith.mapVector_val, CostedWith.op_val, hSum]
  let preds := optModel.slices.map fun slice =>
    (slice.predictCosted optModel.gamma (Vector.replicate d zeroLatent)).val
  have hP0Rew : numerical32 (preds.get ⟨0, hAct⟩).reward.value =
      numerical32 (optModel.slices.get ⟨0, hAct⟩).rewardBias.value := by
    have hG : preds.get ⟨0, hAct⟩ =
        ((optModel.slices.get ⟨0, hAct⟩).predictCosted optModel.gamma
          (Vector.replicate d zeroLatent)).val := Vector.getElem_map _ hAct
    rw [hG]; exact smdpOptionSlice_predict_zero_reward_num _ optModel.gamma
  have hRB16 := modelWeight_abs_le_16 (optModel.slices.get ⟨0, hAct⟩).rewardBias
  let w := (weightedScalarCosted policyProbs binary64One fun a => (preds.get a).reward.value).val
  have hRes : w.Finite ∧ numerical64 w = numerical32 (preds.get ⟨0, hAct⟩).reward.value :=
    weightedScalar_maskOnly0 hAct policyProbs hP0 hPNe
      (fun a => (preds.get a).reward.value) (fun a => (preds.get a).reward.legal.1)
      (by rw [hP0Rew]; exact hRB16)
  have hNar := b64_narrow_exact32 w (optModel.slices.get ⟨0, hAct⟩).rewardBias.value
    hRes.1 (optModel.slices.get ⟨0, hAct⟩).rewardBias.legal.1 (hRes.2.trans hP0Rew) hRB16
  rw [project_in_range_eq rewardRange 16
    (by rw [rewardLo_num]; exact neg_le_neg (q_le_nat 16 64 rfl))
    (by rw [rewardHi_num]; exact q_le_nat 16 64 rfl)
    _ hNar.1 (by rw [hNar.2]; exact hRB16)]
  exact hNar.2

theorem bellmanTarget_approx (gamma : StrictDiscount) (rew : ModelReward) (v : ValueScalar)
    (hRB : |numerical32 rew.value| ≤ 1) (hVB : |numerical32 v.value| ≤ 1) :
    |numerical32 (bellmanTarget gamma rew v).value -
      (numerical32 rew.value + numerical32 gamma.value * numerical32 v.value)| ≤ 1 / 2097152 := by
  unfold bellmanTarget
  have hGC := (unitInterval_contains_iff gamma.value).mp (strictDiscountToUnitProb gamma).legal
  have hGF := Conversion.widen_finite _ gamma.legal.1
  have hGN := numerical_widen_exact _ gamma.legal.1
  have hVF := Conversion.widen_finite _ v.legal.1
  have hVN := numerical_widen_exact _ v.legal.1
  have hRF := Conversion.widen_finite _ rew.legal.1
  have hRN := numerical_widen_exact _ rew.legal.1
  have hProdB : |numerical64 (Conversion.widen gamma.value) *
      numerical64 (Conversion.widen v.value)| ≤ 1 := by
    rw [hGN, hVN, abs_mul, abs_of_nonneg hGC.2.1]
    have h := mul_le_mul hGC.2.2 hVB (abs_nonneg _) zero_le_one
    rwa [one_mul] at h
  have h := b64_add_mul_narrow_approx (Conversion.widen rew.value)
    (Conversion.widen gamma.value) (Conversion.widen v.value) valueRange
    hRF hGF hVF (by rw [hRN]; exact le_trans hRB (q_le_nat 1 2 rfl))
    (by rw [hGN, abs_of_nonneg hGC.2.1]; exact le_trans hGC.2.2 (q_le_nat 1 8 rfl))
    (by rw [hVN]; exact le_trans hVB (q_le_nat 1 8 rfl))
    hProdB rewardRange_bounds.1 rewardRange_bounds.2
  rwa [hRN, hGN, hVN] at h

theorem expectedPredict_maskOnly0_zero_outcome_num {d actionCount : Nat} (hAct : 0 < actionCount)
    (optModel : SmdpOptionModel d actionCount) (policyProbs : Vector UnitProb actionCount)
    (hP0 : policyProbs.get ⟨0, hAct⟩ = oneUnit)
    (hPNe : ∀ a : Fin actionCount, a.val ≠ 0 → policyProbs.get a = zeroUnit)
    (hB0 : ∀ j : Fin d, numerical32 ((optModel.slices.get ⟨0, hAct⟩).outcomeBias.get j).value = 0)
    (j : Fin d) :
    numerical32 ((optModel.expectedPredictCosted
      (Vector.replicate d zeroLatent) policyProbs).val.discountedLatent.get j).value = 0 := by
  have hSum := policySum_maskOnly0 hAct policyProbs hP0 hPNe
  unfold SmdpOptionModel.expectedPredictCosted expectedOutcomeVecCosted
  simp only [CostedWith.bind_val, CostedWith.mapVector_val, CostedWith.op_val,
    CostedWith.attach_val, CostedWith.ofFn_val, hSum]
  rw [AgentV2SensitivityFloat.vec_get_ofFn]; unfold clampExpectedCoord discountedCoordToLatent
  let preds := optModel.slices.map fun slice =>
    (slice.predictCosted optModel.gamma (Vector.replicate d zeroLatent)).val
  have hP0Lat : numerical32 ((preds.get ⟨0, hAct⟩).discountedLatent.get j).value = 0 := by
    have hG : preds.get ⟨0, hAct⟩ =
        ((optModel.slices.get ⟨0, hAct⟩).predictCosted optModel.gamma
          (Vector.replicate d zeroLatent)).val := Vector.getElem_map _ hAct
    rw [hG]; exact smdpOptionSlice_predict_zero_outcome_num _ optModel.gamma hB0 j
  have hWS := weightedScalar_maskOnly0 hAct policyProbs hP0 hPNe
    (fun a => ((preds.get a).discountedLatent.get j).value)
    (fun a => ((preds.get a).discountedLatent.get j).legal.1)
    (by rw [hP0Lat, abs_zero]; exact q_nn 16)
  have hNar := b64_narrow_zero _ hWS.1 (hWS.2.trans hP0Lat)
  exact project_discountedCoordRange_zero_num _ _ hNar.1 hNar.2

theorem smdpOutcomeCoordTarget64_zero (nextCoord : LatentScalar)
    (hZ : numerical32 nextCoord.value = 0) :
    let out := smdpOutcomeCoordTarget64 defaultPlannerGamma defaultOptionTermProb
      zeroLatent nextCoord
    out.Finite ∧ numerical64 out = 0 := by
  unfold smdpOutcomeCoordTarget64
  rcases b32_zero_or_negZero _ nextCoord.legal.1 hZ with hN | hN <;> rw [hN] <;>
    exact ⟨Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl), rfl⟩

theorem safeUpdateWeight64_zero_of_zero_err (err64 : Binary64) (wt : ModelWeight)
    (dir : ModelTrace) (hEF : err64.Finite) (hE0 : numerical64 err64 = 0)
    (hW0 : numerical32 wt.value = 0) :
    numerical32 (safeUpdateWeight64 defaultPlannerStepSize err64 wt dir).value = 0 := by
  unfold safeUpdateWeight64
  by_cases hM0 : dir.value.magnitudeEq 0 = true
  · rw [ite_eq_left hM0]; exact hW0
  · rw [ite_eq_right hM0, updateWeight64_eq]
    have hM1 := b64_mul_zero_r (Conversion.widen defaultPlannerStepSize.value) err64
      (Conversion.widen_finite _ defaultPlannerStepSize.legal.1) hEF hE0
    have hM2 := b64_mul_zero_l _ (Conversion.widen dir.value) hM1.1
      (Conversion.widen_finite _ dir.legal.1) hM1.2
    have hA := b64_add_zero_zero (Conversion.widen wt.value) _
      (Conversion.widen_finite _ wt.legal.1) hM2.1
      (by rw [numerical_widen_exact _ wt.legal.1]; exact hW0) hM2.2
    rcases b64_zero_or_negZero _ hA.1 hA.2 with hEq | hEq <;> rw [hEq] <;> rfl

theorem smdpBellmanTarget_zeroCoords_approx {d : Nat} {gamma : StrictDiscount}
    (head : LinearHead d) (pred : SmdpOptionPrediction d gamma)
    (hZ0 : ∀ i : Fin d, numerical32 (pred.discountedLatent.get i).value = 0)
    (hRB : |numerical32 pred.reward.value| ≤ 1) (hBB : |numerical32 head.bias.value| ≤ 1) :
    |numerical32 (smdpBellmanTargetCosted head pred).val.value -
      (numerical32 pred.reward.value +
        numerical32 head.bias.value * numerical32 pred.gammaTau.value)| ≤ 1 / 2097152 := by
  unfold smdpBellmanTargetCosted
  simp only [CostedWith.bind_val, CostedWith.mapSite_val, CostedWith.op_val]
  rw [dotProductWide_anyWeights_zeroCoords head.weights pred.discountedLatent hZ0]
  have hRF := Conversion.widen_finite _ pred.reward.legal.1
  have hRN := numerical_widen_exact _ pred.reward.legal.1
  have hAdd0 := b64_add_zero_exact_r (Conversion.widen pred.reward.value) binary64Zero
    hRF b64Zero_fin b64Zero_num (by rw [hRN]; exact le_trans hRB (q_le_nat 1 16 rfl))
  have hAdd0N : numerical64 ((Conversion.widen pred.reward.value).add binary64Zero) =
      numerical32 pred.reward.value := hAdd0.2.trans hRN
  have hGC := (unitInterval_contains_iff pred.gammaTau.value).mp pred.gammaTau.toUnitProb.legal
  have hBF := Conversion.widen_finite _ head.bias.legal.1
  have hBN := numerical_widen_exact _ head.bias.legal.1
  have hGF := Conversion.widen_finite _ pred.gammaTau.legal.1
  have hGN := numerical_widen_exact _ pred.gammaTau.legal.1
  have hProdB : |numerical64 (Conversion.widen head.bias.value) *
      numerical64 (Conversion.widen pred.gammaTau.value)| ≤ 1 := by
    rw [hBN, hGN, abs_mul, abs_of_nonneg hGC.2.1]
    have h := mul_le_mul hBB hGC.2.2 hGC.2.1 zero_le_one
    rwa [mul_one] at h
  have h := b64_add_mul_narrow_approx ((Conversion.widen pred.reward.value).add binary64Zero)
    (Conversion.widen head.bias.value) (Conversion.widen pred.gammaTau.value) valueRange
    hAdd0.1 hBF hGF (by rw [hAdd0N]; exact le_trans hRB (q_le_nat 1 2 rfl))
    (by rw [hBN]; exact le_trans hBB (q_le_nat 1 8 rfl))
    (by rw [hGN, abs_of_nonneg hGC.2.1]; exact le_trans hGC.2.2 (q_le_nat 1 8 rfl))
    hProdB rewardRange_bounds.1 rewardRange_bounds.2
  rwa [hAdd0N, hBN, hGN] at h

private theorem b64_mul_nonneg (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hF : (x.mul y).Finite) (hx0 : 0 ≤ numerical64 x) (hy0 : 0 ≤ numerical64 y) :
    0 ≤ numerical64 (x.mul y) := by
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  have hNNR : (0 : ℝ) ≤ (numerical64 (x.mul y) : ℝ) := by
    rw [hR, ← roundNearestEven_zero Format.binary64]
    exact roundNearestEven_mono Format.binary64
      (mul_nonneg (Rat.cast_nonneg.mpr hx0) (Rat.cast_nonneg.mpr hy0))
  exact Rat.cast_nonneg.mp hNNR

private theorem defaultGamma_cont64_spec :
    let eg := (Conversion.widen defaultPlannerGamma.value).mul ⟨0x3fe8000000000000⟩
    eg.Finite ∧
      |numerical64 eg - numerical32 defaultPlannerGamma.value * (3 / 4)| ≤ 1 / 68719476736 ∧
      0 ≤ numerical64 eg ∧ numerical64 eg ≤ 7 / 8 := by
  have hGB := defaultPlannerGamma_bounds
  have hGNN : 0 ≤ numerical32 defaultPlannerGamma.value := le_trans (q_div_nn 62 64) hGB.1
  have hGF := Conversion.widen_finite _ defaultPlannerGamma.legal.1
  have hGN := numerical_widen_exact _ defaultPlannerGamma.legal.1
  have hEG := b64_mul_err_8 _ _ hGF b64Cont_fin
    (by rw [hGN, abs_of_nonneg hGNN]; exact le_trans hGB.2 (q_div_le_nat 127 128 8 rfl rfl))
    (by rw [b64Cont_num, abs_of_nonneg (show (0 : ℚ) ≤ 3 / 4 from q_div_nn 3 4)]
        exact q_div_le_nat 3 4 8 rfl rfl)
  have hErr : |numerical64 ((Conversion.widen defaultPlannerGamma.value).mul ⟨0x3fe8000000000000⟩) -
      numerical32 defaultPlannerGamma.value * (3 / 4)| ≤ 1 / 68719476736 := by
    have h := hEG.2; rwa [hGN, b64Cont_num] at h
  have hNN := b64_mul_nonneg _ _ hGF b64Cont_fin hEG.1
    (by rw [hGN]; exact hGNN) (by rw [b64Cont_num]; exact q_div_nn 3 4)
  have hHi : numerical64 ((Conversion.widen defaultPlannerGamma.value).mul ⟨0x3fe8000000000000⟩) ≤
      7 / 8 :=
    le_trans (q_add_le_of_abs hErr)
      (le_trans (add_le_add (mul_le_mul_of_nonneg_right hGB.2 (q_div_nn 3 4)) le_rfl) (by norm_num))
  exact ⟨hEG.1, hErr, hNN, hHi⟩

theorem smdpRewardTarget64_approx (rew nextRew : ModelReward)
    (hRB : |numerical32 rew.value| ≤ 1) (hNB : |numerical32 nextRew.value| ≤ 1) :
    let out := smdpRewardTarget64 defaultPlannerGamma defaultOptionTermProb rew nextRew
    out.Finite ∧ |numerical64 out -
      (numerical32 rew.value +
        numerical32 defaultPlannerGamma.value * (3 / 4) * numerical32 nextRew.value)| ≤
      1 / 1048576 := by
  unfold smdpRewardTarget64
  rw [b64Cont_eq]
  have hEG := defaultGamma_cont64_spec
  let eg64 := (Conversion.widen defaultPlannerGamma.value).mul ⟨0x3fe8000000000000⟩
  have hEGAbs : |numerical64 eg64| ≤ 1 := by
    rw [abs_of_nonneg hEG.2.2.1]; exact le_trans hEG.2.2.2 (q_div_le_nat 7 8 1 rfl rfl)
  have hNF := Conversion.widen_finite _ nextRew.legal.1
  have hNN := numerical_widen_exact _ nextRew.legal.1
  let m64 := eg64.mul (Conversion.widen nextRew.value)
  have hM := b64_mul_err_8 eg64 _ hEG.1 hNF (le_trans hEGAbs (q_le_nat 1 8 rfl))
    (by rw [hNN]; exact le_trans hNB (q_le_nat 1 8 rfl))
  have hMErr : |numerical64 m64 -
      numerical32 defaultPlannerGamma.value * (3 / 4) * numerical32 nextRew.value| ≤
      2 / 68719476736 := by
    have hE2 : |numerical64 m64 - numerical64 eg64 * numerical32 nextRew.value| ≤
        1 / 68719476736 := by have h := hM.2; rwa [hNN] at h
    have hP1 : |numerical64 eg64 * numerical32 nextRew.value -
        numerical32 defaultPlannerGamma.value * (3 / 4) * numerical32 nextRew.value| ≤
        1 / 68719476736 := by
      rw [← sub_mul, abs_mul]
      have h := mul_le_mul hEG.2.1 hNB (abs_nonneg _) (q_div_nn 1 68719476736)
      rwa [mul_one] at h
    exact le_trans (q_tri2 hE2 hP1) (by norm_num)
  have hMAbs : |numerical64 m64| ≤ 2 := by
    have hP : |numerical64 eg64 * numerical32 nextRew.value| ≤ 1 := by
      rw [abs_mul]; have h := mul_le_mul hEGAbs hNB (abs_nonneg _) zero_le_one; rwa [one_mul] at h
    have hE2 : |numerical64 m64 - numerical64 eg64 * numerical32 nextRew.value| ≤
        1 / 68719476736 := by have h := hM.2; rwa [hNN] at h
    exact le_trans (q_abs_le_of_sub hE2 hP) (by norm_num)
  have hRF := Conversion.widen_finite _ rew.legal.1
  have hRN := numerical_widen_exact _ rew.legal.1
  have hAdd := b64_add_err_8 (Conversion.widen rew.value) m64 hRF hM.1
    (by rw [hRN]; exact le_trans hRB (q_le_nat 1 8 rfl)) (le_trans hMAbs (q_le_nat 2 8 rfl))
  have hEA : |numerical64 ((Conversion.widen rew.value).add m64) -
      (numerical32 rew.value + numerical64 m64)| ≤ 1 / 68719476736 := by
    have h := hAdd.2; rwa [hRN] at h
  have hMid : |(numerical32 rew.value + numerical64 m64) -
      (numerical32 rew.value +
        numerical32 defaultPlannerGamma.value * (3 / 4) * numerical32 nextRew.value)| ≤
      2 / 68719476736 := by
    rw [add_sub_add_left_eq_sub]; exact hMErr
  exact ⟨hAdd.1, le_trans (q_tri2 hEA hMid) (by norm_num)⟩

theorem activateBiasTrace_default_bounds (prev : ModelTrace) (tHi : ℚ)
    (hT : tHi ≤ 3) (hLo : 0 ≤ numerical32 prev.value) (hHi : numerical32 prev.value ≤ tHi) :
    let out := activateBiasTrace defaultPlannerLambda prev true
    (1 - 1 / 1024 : ℚ) ≤ numerical32 out.value ∧
      numerical32 out.value ≤ (7 / 8) * tHi + 5 / 4 := by
  unfold activateBiasTrace activateTraceEntry
  have hPos : Binary32.zero.less defaultPlannerLambda.value = true := rfl
  rw [ite_eq_left hPos]
  have hLB := defaultPlannerLambda_bounds
  have hLNN : 0 ≤ numerical32 defaultPlannerLambda.value := le_trans (q_div_nn 3 4) hLB.1
  have hLF := Conversion.widen_finite _ defaultPlannerLambda.legal.1
  have hLN := numerical_widen_exact _ defaultPlannerLambda.legal.1
  have hPF := Conversion.widen_finite _ prev.legal.1
  have hPN := numerical_widen_exact _ prev.legal.1
  let m64 := (Conversion.widen defaultPlannerLambda.value).mul (Conversion.widen prev.value)
  have hM := b64_mul_err_8 _ _ hLF hPF
    (by rw [hLN, abs_of_nonneg hLNN]; exact le_trans hLB.2 (q_div_le_nat 7 8 8 rfl rfl))
    (by rw [hPN, abs_of_nonneg hLo]; exact le_trans (le_trans hHi hT) (q_le_nat 3 8 rfl))
  have hME : |numerical64 m64 -
      numerical32 defaultPlannerLambda.value * numerical32 prev.value| ≤ 1 / 68719476736 := by
    have h := hM.2; rwa [hLN, hPN] at h
  have hMLo : -(1 / 68719476736 : ℚ) ≤ numerical64 m64 :=
    le_trans (by rw [zero_sub]) (le_trans (sub_le_sub_right (mul_nonneg hLNN hLo) _)
      (q_sub_ge_of_abs hME))
  have hMHi : numerical64 m64 ≤ (7 / 8) * tHi + 1 / 68719476736 :=
    le_trans (q_add_le_of_abs hME) (add_le_add (mul_le_mul hLB.2 hHi hLo (q_div_nn 7 8)) le_rfl)
  have hMAbs : |numerical64 m64| ≤ 3 :=
    abs_le.mpr ⟨le_trans (by norm_num) hMLo,
      le_trans hMHi (le_trans (add_le_add (mul_le_mul_of_nonneg_left hT (q_div_nn 7 8)) le_rfl)
        (by norm_num))⟩
  have hO1F : (Conversion.widen oneLatent.value).Finite := b64Widen1 ▸ b64One_fin
  have hO1N : numerical64 (Conversion.widen oneLatent.value) = 1 := b64Widen1 ▸ b64One_num
  let add64 := m64.add (Conversion.widen oneLatent.value)
  have hA := b64_add_err_8 m64 _ hM.1 hO1F (le_trans hMAbs (q_le_nat 3 8 rfl))
    (by rw [hO1N, abs_one]; exact q_le_nat 1 8 rfl)
  have hAE : |numerical64 add64 - (numerical64 m64 + 1)| ≤ 1 / 68719476736 := by
    have h := hA.2; rwa [hO1N] at h
  have hALo : 1 - (1 / 68719476736 + 1 / 68719476736 : ℚ) ≤ numerical64 add64 := by
    have h2 : (1 : ℚ) - 1 / 68719476736 ≤ numerical64 m64 + 1 := by
      rw [sub_eq_add_neg, add_comm]; exact add_le_add hMLo le_rfl
    have h3 := le_trans (sub_le_sub_right h2 _) (q_sub_ge_of_abs hAE)
    rwa [sub_sub] at h3
  have hAHi : numerical64 add64 ≤ (7 / 8) * tHi + (1 + 1 / 68719476736 + 1 / 68719476736) := by
    have h2 : numerical64 m64 + 1 ≤ (7 / 8) * tHi + (1 + 1 / 68719476736) := by
      have h := add_le_add hMHi (le_refl (1 : ℚ))
      rwa [add_assoc, add_comm (1 / 68719476736 : ℚ) 1] at h
    have h3 := le_trans (q_add_le_of_abs hAE) (add_le_add h2 le_rfl)
    rwa [add_assoc] at h3
  have hAAbs : |numerical64 add64| ≤ 4 :=
    abs_le.mpr ⟨le_trans (by norm_num) hALo,
      le_trans hAHi (le_trans (add_le_add (mul_le_mul_of_nonneg_left hT (q_div_nn 7 8)) le_rfl)
        (by norm_num))⟩
  have hNar := narrow_abs_err_le_4 add64 hA.1 hAAbs
  have hNLo : (1 - 1 / 1024 : ℚ) ≤ numerical32 (Conversion.narrow add64) :=
    le_trans (by norm_num) (le_trans (sub_le_sub_right hALo _) (q_sub_ge_of_abs hNar.2))
  have hNHi : numerical32 (Conversion.narrow add64) ≤ (7 / 8) * tHi + 5 / 4 := by
    have h2 := le_trans (q_add_le_of_abs hNar.2) (add_le_add hAHi le_rfl)
    rw [add_assoc] at h2
    exact le_trans h2 (add_le_add le_rfl (by norm_num))
  have hNarAbs : |numerical32 (Conversion.narrow add64)| ≤ 4 :=
    abs_le.mpr ⟨le_trans (by norm_num) hNLo,
      le_trans hNHi (le_trans (add_le_add (mul_le_mul_of_nonneg_left hT (q_div_nn 7 8)) le_rfl)
        (by norm_num))⟩
  dsimp only
  rw [ite_eq_left rfl,
    project_in_range_eq_4 traceRange traceRange_bounds.1 traceRange_bounds.2 _ hNar.1 hNarAbs]
  exact ⟨hNLo, hNHi⟩

theorem updateStateTraceEntry_default_bounds (prev : ModelTrace) (tHi : ℚ)
    (hT : tHi ≤ 3) (hLo : 0 ≤ numerical32 prev.value) (hHi : numerical32 prev.value ≤ tHi) :
    let out := updateStateTraceEntry defaultPlannerGamma defaultPlannerLambda oneUnit prev oneLatent
    (15 / 16 : ℚ) ≤ numerical32 out.value ∧
      numerical32 out.value ≤ (7 / 8) * tHi + 5 / 4 := by
  have hPos : (0 : ℚ) < numerical32 oneUnit.value := by
    rw [show oneUnit.value = Binary32.one from rfl, binary32_one_numerical]; exact zero_lt_one
  have hApprox := AcornVerif.V2.SmdpOptionPlanner.updateStateTraceEntry_pos_approx_rat
    defaultPlannerGamma defaultPlannerLambda oneUnit prev oneLatent hPos
  have hGB := defaultPlannerGamma_bounds
  have hLB := defaultPlannerLambda_bounds
  have hGNN : 0 ≤ numerical32 defaultPlannerGamma.value := le_trans (q_div_nn 62 64) hGB.1
  have hLNN : 0 ≤ numerical32 defaultPlannerLambda.value := le_trans (q_div_nn 3 4) hLB.1
  have hO1 : numerical32 oneUnit.value = 1 := binary32_one_numerical
  have hL1 : numerical32 oneLatent.value = 1 := binary32_one_numerical
  dsimp only at hApprox
  rw [hO1, hL1, mul_one] at hApprox
  have hProd0 : 0 ≤ numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value *
      numerical32 prev.value := mul_nonneg (mul_nonneg hGNN hLNN) hLo
  have hProdHi : numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value *
      numerical32 prev.value ≤ (7 / 8) * tHi := by
    have hGL : numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value ≤
        7 / 8 := by
      have hG1 : numerical32 defaultPlannerGamma.value ≤ 1 :=
        le_trans hGB.2 (q_div_le_nat 127 128 1 rfl rfl)
      have h := mul_le_mul hG1 hLB.2 hLNN zero_le_one
      rwa [one_mul] at h
    exact mul_le_mul hGL hHi hLo (q_div_nn 7 8)
  have hProd3 : numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value *
      numerical32 prev.value + 1 ≤ 64 :=
    le_trans (add_le_add (le_trans hProdHi (mul_le_mul_of_nonneg_left hT (q_div_nn 7 8))) le_rfl)
      (by norm_num)
  rw [min_eq_right hProd3,
    max_eq_right (le_trans (show (-64 : ℚ) ≤ 0 by norm_num)
      (add_nonneg hProd0 zero_le_one))] at hApprox
  refine ⟨?_, ?_⟩
  · exact le_trans (by norm_num)
      (le_trans (sub_le_sub_right (le_add_of_nonneg_left hProd0) _) (q_sub_ge_of_abs hApprox))
  · have h2 := le_trans (q_add_le_of_abs hApprox) (add_le_add (add_le_add hProdHi le_rfl) le_rfl)
    rw [add_assoc] at h2
    exact le_trans h2 (add_le_add le_rfl (by norm_num))

theorem storeTrace_default_bounds (act : ModelTrace) (aHi : ℚ) (hA : aHi ≤ 4)
    (hLo : 0 ≤ numerical32 act.value) (hHi : numerical32 act.value ≤ aHi) :
    let out := storeTraceAfterTermination defaultPlannerGamma defaultOptionTermProb act
    0 ≤ numerical32 out.value ∧ numerical32 out.value ≤ aHi := by
  unfold storeTraceAfterTermination
  have hCond : (Binary32.zero.less defaultPlannerGamma.value &&
      defaultOptionTermProb.value.less .one) = true := rfl
  rw [ite_eq_left hCond, b64Cont_eq]
  have hEG := defaultGamma_cont64_spec
  let eg64 := (Conversion.widen defaultPlannerGamma.value).mul ⟨0x3fe8000000000000⟩
  have hAF := Conversion.widen_finite _ act.legal.1
  have hAN := numerical_widen_exact _ act.legal.1
  let m64 := eg64.mul (Conversion.widen act.value)
  have hM := b64_mul_err_8 eg64 _ hEG.1 hAF
    (by rw [abs_of_nonneg hEG.2.2.1]; exact le_trans hEG.2.2.2 (q_div_le_nat 7 8 8 rfl rfl))
    (by rw [hAN, abs_of_nonneg hLo]; exact le_trans (le_trans hHi hA) (q_le_nat 4 8 rfl))
  have hMNonneg := b64_mul_nonneg eg64 _ hEG.1 hAF hM.1 hEG.2.2.1 (by rw [hAN]; exact hLo)
  have hME : |numerical64 m64 - numerical64 eg64 * numerical32 act.value| ≤ 1 / 68719476736 := by
    have h := hM.2; rwa [hAN] at h
  have hMAbs : |numerical64 m64| ≤ 4 :=
    abs_le.mpr ⟨le_trans (neg_nonpos.mpr (q_nn 4)) hMNonneg,
      le_trans (q_add_le_of_abs hME) (le_trans (add_le_add
        (le_trans (mul_le_mul hEG.2.2.2 hHi hLo (q_div_nn 7 8))
          (mul_le_mul_of_nonneg_left hA (q_div_nn 7 8))) le_rfl) (by norm_num))⟩
  have hNar := narrow_abs_err_le_4 m64 hM.1 hMAbs
  have hNarNonneg : 0 ≤ numerical32 (Conversion.narrow m64) := by
    have hR : (0 : ℝ) ≤ (numerical32 (Conversion.narrow m64) : ℝ) := by
      rw [narrow_roundNearestEven m64 hM.1 hNar.1, ← roundNearestEven_zero Format.binary32]
      exact roundNearestEven_mono Format.binary32 (Rat.cast_nonneg.mpr hMNonneg)
    exact Rat.cast_nonneg.mp hR
  have hMLe : numerical64 m64 ≤ numerical32 act.value := by
    have hQ : numerical64 eg64 * numerical32 act.value ≤ numerical32 act.value :=
      mul_le_of_le_one_left hLo (le_trans hEG.2.2.2 (q_div_le_nat 7 8 1 rfl rfl))
    have hMR2 : (numerical64 m64 : ℝ) ≤ (numerical32 act.value : ℝ) := by
      rw [binary64_mul_roundNearestEven eg64 _ hEG.1 hAF hM.1, hAN, ← Rat.cast_mul]
      have h1 := roundNearestEven_mono Format.binary64 ((Rat.cast_le (K := ℝ)).mpr hQ)
      rwa [← hAN, roundNearestEven_exact64 _ hAF, hAN] at h1
    exact (Rat.cast_le (K := ℝ)).mp hMR2
  have hNarHi : numerical32 (Conversion.narrow m64) ≤ aHi := by
    have hR : (numerical32 (Conversion.narrow m64) : ℝ) ≤ (numerical32 act.value : ℝ) := by
      rw [narrow_roundNearestEven m64 hM.1 hNar.1, ← roundNearestEven_exact32 act.value act.legal.1]
      exact roundNearestEven_mono Format.binary32 (Rat.cast_le.mpr hMLe)
    exact le_trans ((Rat.cast_le (K := ℝ)).mp hR) hHi
  dsimp only
  rw [project_in_range_eq_4 traceRange traceRange_bounds.1 traceRange_bounds.2 _ hNar.1
    (abs_le.mpr ⟨le_trans (neg_nonpos.mpr (q_nn 4)) hNarNonneg, le_trans hNarHi hA⟩)]
  exact ⟨hNarNonneg, hNarHi⟩

theorem tieWindow_lt_bound :
    (0 : ℚ) < numerical32 Acorn.RealSwiftTd.tieWindow ∧
      numerical32 Acorn.RealSwiftTd.tieWindow < 1 / 524288 := by
  change (0 : ℚ) < (1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int) ∧
    (1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int) < 1 / 524288
  norm_num

theorem b32_sub_tieWindow_sep (x : Binary32) (hx : x.Finite)
    (hLo : (1 / 262144 : ℚ) ≤ numerical32 x) (hHi : numerical32 x ≤ 4) :
    Binary32.zero.less x = true ∧
      Acorn.RealSwiftTd.b32LessOrEqual (x.sub Acorn.RealSwiftTd.tieWindow) x = true ∧
      Acorn.RealSwiftTd.b32LessOrEqual (x.sub Acorn.RealSwiftTd.tieWindow)
        Binary32.zero = false := by
  have hTWF : Acorn.RealSwiftTd.tieWindow.Finite := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)
  have hTWB := tieWindow_lt_bound
  have hZeroLt : Binary32.zero.less x = true := by
    rw [numerical32_less .zero x binary32_zero_finite hx, binary32_zero_numerical]
    exact decide_eq_true (lt_of_lt_of_le (div_pos zero_lt_one (q_pos 262144 rfl)) hLo)
  have hSubGe : (1 / 524288 : ℚ) ≤ numerical32 x - numerical32 Acorn.RealSwiftTd.tieWindow := by
    rw [le_sub_iff_add_le]
    exact le_trans (add_le_add le_rfl (le_of_lt hTWB.2)) (le_trans (by norm_num) hLo)
  have hSubF : (x.sub Acorn.RealSwiftTd.tieWindow).Finite := by
    have hB : |numerical32 x - numerical32 Acorn.RealSwiftTd.tieWindow| ≤ 64 :=
      abs_le.mpr ⟨le_trans (neg_nonpos.mpr (q_nn 64)) (le_trans (q_div_nn 1 524288) hSubGe),
        le_trans (sub_le_self _ (le_of_lt hTWB.1)) (le_trans hHi (q_le_nat 4 64 rfl))⟩
    have hOp := model_sub_dyadic_local Format.binary32 (decoded32 x)
      (decoded32 Acorn.RealSwiftTd.tieWindow)
      (AgentV2SensitivityFloat.b32_decoded_norm x hx)
      (AgentV2SensitivityFloat.b32_decoded_norm _ hTWF) 6 (le_trans hB (by norm_num))
    exact (AgentV2SensitivityFloat.op32_finite_and_val_of_dyadic
      (Float.Model.UnpackedFloat.sub Format.binary32) x Acorn.RealSwiftTd.tieWindow
      (x.sub Acorn.RealSwiftTd.tieWindow) hx hTWF _ hB
      ⟨hOp.1, le_trans hOp.2 (by norm_num [Format.mantissaBits, Format.minExponent])⟩ rfl).1
  have hSubR := binary32_sub_roundNearestEven x Acorn.RealSwiftTd.tieWindow hx hTWF hSubF
  have hSubLeX : numerical32 (x.sub Acorn.RealSwiftTd.tieWindow) ≤ numerical32 x := by
    have hR : (numerical32 (x.sub Acorn.RealSwiftTd.tieWindow) : ℝ) ≤ (numerical32 x : ℝ) := by
      rw [hSubR]
      exact le_trans
        (roundNearestEven_mono Format.binary32
          (sub_le_self _ (le_of_lt (Rat.cast_pos.mpr hTWB.1))))
        (le_of_eq (roundNearestEven_exact32 x hx))
    exact (Rat.cast_le (K := ℝ)).mp hR
  have hSubPos : (0 : ℚ) < numerical32 (x.sub Acorn.RealSwiftTd.tieWindow) := by
    have hExact : (⟨0x36000000⟩ : Binary32).Finite :=
      Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)
    have hEN : numerical32 (⟨0x36000000⟩ : Binary32) = 1 / 524288 := by
      change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-42 : Int) = 1 / 524288; norm_num
    have hR : ((1 / 524288 : ℚ) : ℝ) ≤ (numerical32 (x.sub Acorn.RealSwiftTd.tieWindow) : ℝ) := by
      rw [hSubR, ← hEN, ← roundNearestEven_exact32 ⟨0x36000000⟩ hExact, hEN]
      apply roundNearestEven_mono Format.binary32
      rw [← Rat.cast_sub]; exact (Rat.cast_le (K := ℝ)).mpr hSubGe
    exact lt_of_lt_of_le (div_pos zero_lt_one (q_pos 524288 rfl)) ((Rat.cast_le (K := ℝ)).mp hR)
  refine ⟨hZeroLt, ?_, ?_⟩
  · unfold Acorn.RealSwiftTd.b32LessOrEqual
    rw [Binary32.finite_not_nan _ hSubF, Binary32.finite_not_nan x hx, Bool.not_false,
      Bool.true_and, Bool.true_and, numerical32_less x _ hx hSubF,
      decide_eq_false (not_lt.mpr hSubLeX)]; rfl
  · unfold Acorn.RealSwiftTd.b32LessOrEqual
    rw [Binary32.finite_not_nan _ hSubF, Binary32.finite_not_nan .zero binary32_zero_finite,
      Bool.not_false, Bool.true_and, Bool.true_and,
      numerical32_less .zero _ binary32_zero_finite hSubF, binary32_zero_numerical,
      decide_eq_true hSubPos]; rfl

theorem b32_zero_sub_tieWindow_sep (x : Binary32) (hx : x.Finite)
    (hHi : numerical32 x ≤ -(1 / 262144 : ℚ)) :
    x.less Binary32.zero = true ∧
      Acorn.RealSwiftTd.b32LessOrEqual (Binary32.zero.sub Acorn.RealSwiftTd.tieWindow)
        Binary32.zero = true ∧
      Acorn.RealSwiftTd.b32LessOrEqual (Binary32.zero.sub Acorn.RealSwiftTd.tieWindow) x =
        false := by
  have hLt : x.less Binary32.zero = true := by
    rw [numerical32_less x .zero hx binary32_zero_finite, binary32_zero_numerical]
    exact decide_eq_true (lt_of_le_of_lt hHi (neg_lt_zero.mpr
      (div_pos zero_lt_one (q_pos 262144 rfl))))
  have hSelf : Acorn.RealSwiftTd.b32LessOrEqual
      (Binary32.zero.sub Acorn.RealSwiftTd.tieWindow) Binary32.zero = true := rfl
  have hFail : Acorn.RealSwiftTd.b32LessOrEqual
      (Binary32.zero.sub Acorn.RealSwiftTd.tieWindow) x = false := by
    have hZSub : Binary32.zero.sub Acorn.RealSwiftTd.tieWindow =
        Acorn.RealSwiftTd.tieWindow.negate := rfl
    rw [hZSub]
    have hNegF : Acorn.RealSwiftTd.tieWindow.negate.Finite :=
      Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)
    have hNegN : -(1 / 524288 : ℚ) < numerical32 Acorn.RealSwiftTd.tieWindow.negate := by
      have hV : numerical32 Acorn.RealSwiftTd.tieWindow.negate =
          -numerical32 Acorn.RealSwiftTd.tieWindow := by
        change (-1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int) =
          -((1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int))
        rw [one_mul, neg_one_mul, neg_mul]
      rw [hV]; exact neg_lt_neg tieWindow_lt_bound.2
    have hLtNeg : numerical32 x < numerical32 Acorn.RealSwiftTd.tieWindow.negate :=
      lt_of_le_of_lt (le_trans hHi (neg_le_neg (q_div_le_div 1 524288 1 262144 rfl rfl rfl))) hNegN
    unfold Acorn.RealSwiftTd.b32LessOrEqual
    rw [Binary32.finite_not_nan _ hNegF, Binary32.finite_not_nan x hx, Bool.not_false,
      Bool.true_and, Bool.true_and, numerical32_less x _ hx hNegF, decide_eq_true hLtNeg]; rfl
  exact ⟨hLt, hSelf, hFail⟩

private theorem sgn_abs_eq_one {sgn : ℚ} (h : sgn = 1 ∨ sgn = -1) : |sgn| = 1 := by
  rcases h with rfl | rfl
  · exact abs_one
  · exact (abs_neg 1).trans abs_one

theorem step3_bonus_blend_bounds (optVal : ValueScalar) (sgn : ℚ)
    (hSgn : sgn = 1 ∨ sgn = -1) (hLo : (1 / 65536 : ℚ) ≤ sgn * numerical32 optVal.value)
    (hHi : sgn * numerical32 optVal.value ≤ 1) (s0 : Binary32) (hs0F : s0.Finite)
    (hs0N : numerical32 s0 = 0) :
    let bonus := Conversion.narrow (execOptionBonusWeight64.mul (Conversion.widen optVal.value))
    let blend4 := Conversion.narrow ((half64.mul
      ((Conversion.widen s0).add (Conversion.widen Binary32.zero))).add (Conversion.widen bonus))
    blend4.Finite ∧ (1 / 262144 : ℚ) ≤ sgn * numerical32 blend4 ∧ sgn * numerical32 blend4 ≤ 2 := by
  intro bonus blend4
  have hBase0 : half64.mul ((Conversion.widen s0).add (Conversion.widen Binary32.zero)) =
      binary64Zero := by
    rcases b32_zero_or_negZero s0 hs0F hs0N with rfl | rfl <;> rfl
  have hSgnAbs := sgn_abs_eq_one hSgn
  have hOptAbs : |numerical32 optVal.value| ≤ 1 := by
    have hP : |sgn * numerical32 optVal.value| ≤ 1 :=
      abs_le.mpr ⟨le_trans (neg_nonpos.mpr zero_le_one) (le_trans (q_div_nn 1 65536) hLo), hHi⟩
    rwa [abs_mul, hSgnAbs, one_mul] at hP
  have hWF : execOptionBonusWeight64.Finite := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)
  have hWN : numerical64 execOptionBonusWeight64 = 1 / 2 := by
    change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-53 : Int) = 1 / 2; norm_num
  have hOF := Conversion.widen_finite _ optVal.legal.1
  have hON := numerical_widen_exact _ optVal.legal.1
  have hM := b64_mul_err_8 _ _ hWF hOF
    (by rw [hWN, abs_of_nonneg (show (0 : ℚ) ≤ 1 / 2 from q_div_nn 1 2)]
        exact q_div_le_nat 1 2 8 rfl rfl)
    (by rw [hON]; exact le_trans hOptAbs (q_le_nat 1 8 rfl))
  have hME := hM.2; rw [hWN, hON] at hME
  have hMAbs : |numerical64 (execOptionBonusWeight64.mul (Conversion.widen optVal.value))| ≤ 4 := by
    have hHalf : |(1 / 2 : ℚ) * numerical32 optVal.value| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ 1 / 2 from q_div_nn 1 2)]
      have h := mul_le_mul_of_nonneg_left hOptAbs (show (0 : ℚ) ≤ 1 / 2 from q_div_nn 1 2)
      rwa [mul_one] at h
    exact le_trans (q_abs_le_of_sub hME hHalf) (by norm_num)
  have hNar := narrow_abs_err_le_4 _ hM.1 hMAbs
  have hSgnErr : |sgn * numerical32 bonus - (1 / 2) * (sgn * numerical32 optVal.value)| ≤
      1 / 4194304 + 1 / 68719476736 := by
    have hEq : sgn * numerical32 bonus - (1 / 2) * (sgn * numerical32 optVal.value) =
        sgn * (numerical32 bonus - (1 / 2) * numerical32 optVal.value) := by
      rw [mul_sub, mul_left_comm]
    rw [hEq, abs_mul, hSgnAbs, one_mul]; exact q_tri2 hNar.2 hME
  have hBonusB : (1 / 262144 : ℚ) ≤ sgn * numerical32 bonus ∧ sgn * numerical32 bonus ≤ 2 :=
    ⟨le_trans (by norm_num)
      (le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hLo
        (show (0 : ℚ) ≤ 1 / 2 from q_div_nn 1 2)) _) (q_sub_ge_of_abs hSgnErr)),
     le_trans (q_add_le_of_abs hSgnErr)
      (le_trans (add_le_add (mul_le_mul_of_nonneg_left hHi
        (show (0 : ℚ) ≤ 1 / 2 from q_div_nn 1 2)) le_rfl) (by norm_num))⟩
  have hBonusAbs : |numerical32 bonus| ≤ 2 := by
    have hP : |sgn * numerical32 bonus| ≤ 2 :=
      abs_le.mpr ⟨le_trans (neg_nonpos.mpr (q_nn 2)) (le_trans (q_div_nn 1 262144) hBonusB.1),
        hBonusB.2⟩
    rwa [abs_mul, hSgnAbs, one_mul] at hP
  have hAdd := b64_add_zero_exact_l binary64Zero (Conversion.widen bonus) b64Zero_fin
    (Conversion.widen_finite _ hNar.1) b64Zero_num
    (by rw [numerical_widen_exact _ hNar.1]; exact le_trans hBonusAbs (q_le_nat 2 16 rfl))
  have hNarB := b64_narrow_exact32 _ bonus hAdd.1 hNar.1
    (hAdd.2.trans (numerical_widen_exact _ hNar.1)) (le_trans hBonusAbs (q_le_nat 2 16 rfl))
  have hBlendEq : blend4 = Conversion.narrow (binary64Zero.add (Conversion.widen bonus)) := by
    dsimp only [blend4]; rw [hBase0]
  rw [hBlendEq]
  exact ⟨hNarB.1, by rw [hNarB.2]; exact hBonusB.1, by rw [hNarB.2]; exact hBonusB.2⟩

end AcornVerif.V2.AgentV2SensitivityColdFloat
