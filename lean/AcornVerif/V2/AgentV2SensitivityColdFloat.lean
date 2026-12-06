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
private theorem q_pos (n : Nat) (h : 0 < n) : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr h
private theorem q_le_nat (a b : Nat) (h : a ≤ b) : (a : ℚ) ≤ (b : ℚ) := Nat.cast_le.mpr h
private theorem q_div_le_nat (a b c : Nat) (hb : 0 < b) (h : a ≤ c * b) :
    (a : ℚ) / (b : ℚ) ≤ (c : ℚ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb), ← Nat.cast_mul]; exact Nat.cast_le.mpr h
private theorem q_div_le_div (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : ℚ) / (b : ℚ) ≤ (c : ℚ) / (d : ℚ) := by
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hd), ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr h
private theorem q_abs_le_of_sub {x y c e : ℚ} (h : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e := by
  have h1 := sub_le_iff_le_add.mp (le_trans (abs_sub_abs_le_abs_sub x y) h)
  rw [add_comm] at h1; exact h1.trans (add_le_add hy le_rfl)
private theorem q_tri3 {a b c d e1 e2 e3 : ℚ}
    (h1 : |a - b| ≤ e1) (h2 : |b - c| ≤ e2) (h3 : |c - d| ≤ e3) :
    |a - d| ≤ e1 + e2 + e3 := by
  have hEq : a - d = (a - b) + (b - c) + (c - d) := by
    rw [sub_add_sub_cancel, sub_add_sub_cancel]
  rw [hEq]
  exact le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add h1 h2)) h3)
private theorem q_tri2 {a b c e1 e2 : ℚ} (h1 : |a - b| ≤ e1) (h2 : |b - c| ≤ e2) :
    |a - c| ≤ e1 + e2 := by
  have hEq : a - c = (a - b) + (b - c) := by rw [sub_add_sub_cancel]
  rw [hEq]; exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
private theorem q_small :
    ((1 : ℚ) + 1 = 2) ∧
    ((2 : ℚ) + 1 = 3) ∧
    ((3 : ℚ) + 1 = 4) ∧
    ((0 : ℚ) ≤ 1 / 2) ∧
    ((0 : ℚ) ≤ 3 / 4) ∧
    ((1 / 2 : ℚ) + 1 / 2 = 1) ∧
    ((1 / 524288 : ℚ) + 1 / 524288 = 1 / 262144) ∧
    ((2 : ℚ) + (1 + 1 / 68719476736) + 1 / 68719476736 ≤ 4) ∧
    ((1 / 16 : ℚ) + 1 / 68719476736 ≤ 1) ∧
    ((1 / 4 : ℚ) + 5 / 68719476736 ≤ 1) ∧
    ((1 / 2 : ℚ) + 1 / 2 ≤ 2) := by
  norm_num
private theorem b64Zero_fin : binary64Zero.Finite := by decide
private theorem b64Zero_num : numerical64 binary64Zero = 0 := by decide
private theorem b64Zero_key : binary64Zero.key = 0 := by decide
private theorem b64One_fin : binary64One.Finite := by decide
private theorem b64One_num : numerical64 binary64One = 1 := by
  change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1; norm_num
private theorem b64Add00 : binary64Zero.add binary64Zero = binary64Zero := by decide
private theorem b64Add0N0 : binary64Zero.add ⟨0x8000000000000000⟩ = binary64Zero := by decide
private theorem b64Widen0 : Conversion.widen Binary32.zero = binary64Zero := by decide
private theorem b64Widen1 : Conversion.widen Binary32.one = binary64One := by decide
private theorem b64Narrow0 :
    (Conversion.narrow binary64Zero).Finite ∧ numerical32 (Conversion.narrow binary64Zero) = 0 :=
  ⟨by decide, by decide⟩
private theorem b64NarrowN0 :
    (Conversion.narrow ⟨0x8000000000000000⟩).Finite ∧
      numerical32 (Conversion.narrow ⟨0x8000000000000000⟩) = 0 :=
  ⟨by decide, by decide⟩
private theorem b32Zero_key : Binary32.zero.key = 0 := by decide
private theorem b32Tanh0 : Portable.tanh Binary32.zero = Binary32.zero := by decide
private theorem b32TanhN0 : Portable.tanh Binary32.zero.negate = Binary32.zero := by decide
private theorem b64Cont_eq : binary64One.sub (Conversion.widen defaultOptionTermProb.value) =
    ⟨0x3fe8000000000000⟩ := by decide
private theorem b64Cont_fin : (⟨0x3fe8000000000000⟩ : Binary64).Finite := by decide
private theorem b64Cont_num : numerical64 (⟨0x3fe8000000000000⟩ : Binary64) = 3 / 4 := by
  change (1 : ℚ) * 6755399441055744 * (2 : ℚ) ^ (-53 : Int) = 3 / 4; norm_num
private theorem q_cold_consts :
    ((-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = -16) ∧
    ((1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = 16) ∧
    ((-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = -64) ∧
    ((1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = 64) ∧
    ((9 / 1024 : ℚ) ≤ (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-30 : Int)) ∧
    ((1 : ℚ) * 10737418 * (2 : ℚ) ^ (-30 : Int) ≤ 11 / 1024) ∧
    ((62 / 64 : ℚ) ≤ (1 : ℚ) * 16646144 * (2 : ℚ) ^ (-24 : Int)) ∧
    ((1 : ℚ) * 16646144 * (2 : ℚ) ^ (-24 : Int) ≤ 127 / 128) ∧
    ((3 / 4 : ℚ) ≤ (1 : ℚ) * 13421773 * (2 : ℚ) ^ (-24 : Int)) ∧
    ((1 : ℚ) * 13421773 * (2 : ℚ) ^ (-24 : Int) ≤ 7 / 8) ∧
    ((0 : ℚ) < (1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int)) ∧
    ((1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int) < 1 / 524288) ∧
    ((1 : ℚ) * 8388608 * (2 : ℚ) ^ (-42 : Int) = 1 / 524288) ∧
    ((1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-53 : Int) = 1 / 2) ∧
    ((2 : ℚ) ^ max ((6 : Int) + 1 - Format.binary32.mantissaBits)
      Format.binary32.minExponent / 2 ≤ 1) ∧
    ((64 : ℚ) ≤ (2 : ℚ) ^ (6 : Int)) := by
  norm_num [Format.mantissaBits, Format.minExponent]
private theorem q_err_consts :
    ((1 : ℚ) / 4194304 + 1 / 68719476736 + 1 / 68719476736 ≤ 1 / 2097152) ∧
    ((1 : ℚ) / 4194304 + 1 / 68719476736 + 5 / 68719476736 ≤ 1 / 2097152) ∧
    ((1 : ℚ) / 68719476736 + 2 / 68719476736 ≤ 1 / 1048576) ∧
    ((1 : ℚ) / 68719476736 + (1 / 68719476736 + 1 / 4194304) ≤ 1 / 1024) ∧
    ((1 : ℚ) / 68719476736 + (1 / 68719476736 + 1 / 4194304) ≤ 1 / 4) ∧
    ((1 : ℚ) / 68719476736 + 1 / 4194304 ≤ 1 / 262144) ∧
    ((1 : ℚ) / 68719476736 + 1 / 4194304 ≤ 1 / 2) ∧
    ((1 : ℚ) / 68719476736 + 1 / 68719476736 = 2 / 68719476736) ∧
    ((1 : ℚ) / 68719476736 + 4 * (1 / 68719476736) = 5 / 68719476736) ∧
    ((127 : ℚ) / 128 * (3 / 4) + 1 / 68719476736 ≤ 7 / 8) ∧
    ((1 : ℚ) / 1048576 + 1 ≤ 2) ∧
    ((1 : ℚ) / 2097152 + 3 ≤ 4) ∧
    ((11 : ℚ) / 1024 * 4 ≤ 1 / 16) ∧
    ((7 : ℚ) / 8 * 3 + 1 / 68719476736 ≤ 3) ∧
    ((7 : ℚ) / 8 * 4 + 1 / 68719476736 ≤ 4) ∧
    ((1 : ℚ) / 2 * (1 / 65536) - (1 / 68719476736 + 1 / 4194304) ≥ 1 / 262144) ∧
    ((7 / 8 : ℚ) * 3 + 1 + (1 / 68719476736 + 1 / 68719476736) ≤ 4) ∧
    ((1 : ℚ) + 1 / 4 = 5 / 4) ∧
    ((7 / 8 : ℚ) * 3 + 5 / 4 ≤ 4) ∧
    ((15 / 16 : ℚ) ≤ 1 - 1 / 65536) ∧
    ((1 : ℚ) + 1 / 65536 ≤ 5 / 4) := by
  norm_num
private theorem r_cold_consts :
    ((4 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Nat)) ∧
    ((16 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Nat)) ∧
    (((4 : ℚ) : ℝ) = (2 : ℝ) ^ (2 : Int)) ∧
    ((2 : ℝ) ^ (-21 : Int) / 2 = (1 / 4194304 : ℝ)) := by
  norm_num

theorem b64_zero_or_negZero (x : Binary64) (hF : x.Finite) (h0 : numerical64 x = 0) :
    x = binary64Zero ∨ x = ⟨0x8000000000000000⟩ := by
  have hLe := (numerical64_order x binary64Zero hF b64Zero_fin).mp (by rw [h0, b64Zero_num])
  have hGe := (numerical64_order binary64Zero x b64Zero_fin hF).mp (by rw [h0, b64Zero_num])
  have hK : x.key = 0 := by rw [b64Zero_key] at hLe hGe; omega
  unfold Binary64.key at hK
  have hMag : x.magnitude = 0 := by split at hK <;> omega
  unfold Binary64.magnitude at hMag
  have hM : (0x7fffffffffffffff : UInt64).toNat = 2 ^ 63 - 1 := by decide
  rw [UInt64.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod] at hMag
  have hLt := x.bits.toNat_lt
  have hCases : x.bits.toNat = 0 ∨ x.bits.toNat = 2 ^ 63 := by omega
  rcases hCases with hC | hC
  · left; cases x; congr; exact UInt64.toNat_inj.mp (hC.trans (by decide))
  · right; cases x; congr; exact UInt64.toNat_inj.mp (hC.trans (by decide))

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
  have hM : (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 := by decide
  rw [UInt32.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod] at hMag
  have hLt := x.bits.toNat_lt
  have hCases : x.bits.toNat = 0 ∨ x.bits.toNat = 2 ^ 31 := by omega
  rcases hCases with hC | hC
  · left; cases x; congr; exact UInt32.toNat_inj.mp hC
  · right; cases x; congr; exact UInt32.toNat_inj.mp (hC.trans (by decide))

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
    rcases b32_zero_or_negZero y hy hy0 with rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem b32_sub_zero_zero (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical32 x = 0) (hy0 : numerical32 y = 0) :
    (x.sub y).Finite ∧ numerical32 (x.sub y) = 0 := by
  rcases b32_zero_or_negZero x hx hx0 with rfl | rfl <;>
    rcases b32_zero_or_negZero y hy hy0 with rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem dotProductWide_anyWeights_zeroLatent {d : Nat} (w : Vector ModelWeight d) :
    (dotProductWideCosted w (Vector.replicate d zeroLatent)).val = binary64Zero := by
  rw [dotProductWideCosted_val_eq]
  have hFold : ∀ (items : List (Fin d)),
      items.foldl (fun acc idx => acc.add
        ((Conversion.widen (w.get idx).value).mul
          (Conversion.widen ((Vector.replicate d zeroLatent).get idx).value)))
        binary64Zero = binary64Zero := by
    intro items; induction items with
    | nil => rfl
    | cons idx rest ih =>
      rw [List.foldl_cons]
      have hZ : (Vector.replicate d zeroLatent).get idx = zeroLatent :=
        Vector.getElem_replicate idx.isLt
      have hWZ : Conversion.widen zeroLatent.value = binary64Zero := b64Widen0
      rw [hZ, hWZ]
      have hM := b64_mul_zero_r (Conversion.widen (w.get idx).value) binary64Zero
        (Conversion.widen_finite _ (w.get idx).legal.1) b64Zero_fin b64Zero_num
      rcases b64_zero_or_negZero _ hM.1 hM.2 with hEq | hEq
      · rw [hEq, b64Add00]; exact ih
      · rw [hEq, b64Add0N0]; exact ih
  exact hFold (List.finRange d)

theorem dotProductWide_anyWeights_zeroCoords {d : Nat} (w : Vector ModelWeight d) (z : LatentVec d)
    (hZ0 : ∀ i : Fin d, numerical32 (z.get i).value = 0) :
    (dotProductWideCosted w z).val = binary64Zero := by
  rw [dotProductWideCosted_val_eq]
  have hFold : ∀ (items : List (Fin d)),
      items.foldl (fun acc idx => acc.add
        ((Conversion.widen (w.get idx).value).mul (Conversion.widen (z.get idx).value)))
        binary64Zero = binary64Zero := by
    intro items; induction items with
    | nil => rfl
    | cons idx rest ih =>
      rw [List.foldl_cons]
      have hZN : numerical64 (Conversion.widen (z.get idx).value) = 0 := by
        rw [numerical_widen_exact _ (z.get idx).legal.1]; exact hZ0 idx
      have hM := b64_mul_zero_r (Conversion.widen (w.get idx).value) _
        (Conversion.widen_finite _ (w.get idx).legal.1)
        (Conversion.widen_finite _ (z.get idx).legal.1) hZN
      rcases b64_zero_or_negZero _ hM.1 hM.2 with hEq | hEq
      · rw [hEq, b64Add00]; exact ih
      · rw [hEq, b64Add0N0]; exact ih
  exact hFold (List.finRange d)

theorem dotProductWide_zeroWeights_anyLatent {d : Nat} (w : Vector ModelWeight d)
    (hW0 : ∀ i : Fin d, numerical32 (w.get i).value = 0) (z : LatentVec d) :
    (dotProductWideCosted w z).val = binary64Zero := by
  rw [dotProductWideCosted_val_eq]
  have hFold : ∀ (items : List (Fin d)),
      items.foldl (fun acc idx => acc.add
        ((Conversion.widen (w.get idx).value).mul (Conversion.widen (z.get idx).value)))
        binary64Zero = binary64Zero := by
    intro items; induction items with
    | nil => rfl
    | cons idx rest ih =>
      rw [List.foldl_cons]
      have hWN : numerical64 (Conversion.widen (w.get idx).value) = 0 := by
        rw [numerical_widen_exact _ (w.get idx).legal.1]; exact hW0 idx
      have hM := b64_mul_zero_l _ (Conversion.widen (z.get idx).value)
        (Conversion.widen_finite _ (w.get idx).legal.1)
        (Conversion.widen_finite _ (z.get idx).legal.1) hWN
      rcases b64_zero_or_negZero _ hM.1 hM.2 with hEq | hEq
      · rw [hEq, b64Add00]; exact ih
      · rw [hEq, b64Add0N0]; exact ih
  exact hFold (List.finRange d)

theorem linearHead_eval_zero_eq {d : Nat} (head : LinearHead d) :
    (head.eval (Vector.replicate d zeroLatent)).value =
      (Bounded32.project valueRange
        (Conversion.narrow (binary64Zero.add (Conversion.widen head.bias.value)))).value := by
  rw [LinearHead.eval_eq, affineWideCosted_val_eq, dotProductWide_anyWeights_zeroLatent]

theorem initialLinearHead16_eval_zero :
    ((LinearHead.initial 16).eval (Vector.replicate 16 zeroLatent)).value = Binary32.zero := by
  rw [linearHead_eval_zero_eq, LinearHead.initial_bias]; decide

theorem linearHead_eval_zero_num {d : Nat} (head : LinearHead d) :
    numerical32 (head.eval (Vector.replicate d zeroLatent)).value =
      numerical32 head.bias.value := by
  rw [linearHead_eval_zero_eq]
  have hBF := head.bias.legal.1
  have hWLo : numerical32 weightRange.lower = -16 := q_cold_consts.1
  have hWHi : numerical32 weightRange.upper = 16 := q_cold_consts.2.1
  have hBLo : -16 ≤ numerical32 head.bias.value := by
    have h := (numerical32_order _ _ weightRange.lowerFinite hBF).mpr head.bias.legal.2.1
    rwa [hWLo] at h
  have hBHi : numerical32 head.bias.value ≤ 16 := by
    have h := (numerical32_order _ _ hBF weightRange.upperFinite).mpr head.bias.legal.2.2
    rwa [hWHi] at h
  have hWF := Conversion.widen_finite head.bias.value hBF
  have hWN := numerical_widen_exact head.bias.value hBF
  have hAddF := (binary64_add_finite_error binary64Zero (Conversion.widen head.bias.value)
    b64Zero_fin hWF
    (by rw [b64Zero_num, zero_add, hWN]
        exact le_trans (abs_le.mpr ⟨hBLo, hBHi⟩) (q_le_nat 16 16777216 (by decide)))).1
  have hAddR := binary64_add_roundNearestEven binary64Zero (Conversion.widen head.bias.value)
    b64Zero_fin hWF hAddF
  rw [b64Zero_num, Rat.cast_zero, zero_add, roundNearestEven_exact64 _ hWF] at hAddR
  have hAddN : numerical64 (binary64Zero.add (Conversion.widen head.bias.value)) =
      numerical32 head.bias.value :=
    ((Rat.cast_inj (α := ℝ)).mp hAddR).trans hWN
  have hNarF : (Conversion.narrow (binary64Zero.add
      (Conversion.widen head.bias.value))).Finite := by
    apply narrow_finite_of_abs_lt _ hAddF
    have hB : |numerical64 (binary64Zero.add (Conversion.widen head.bias.value))| ≤ 16 := by
      rw [hAddN]; exact abs_le.mpr ⟨hBLo, hBHi⟩
    have hR : |(numerical64 (binary64Zero.add (Conversion.widen head.bias.value)) : ℝ)| ≤ 16 := by
      rw [← Rat.cast_abs]; simpa only [Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hB
    exact lt_of_le_of_lt hR r_cold_consts.2.1
  have hNarR := narrow_roundNearestEven _ hAddF hNarF
  rw [hAddN, roundNearestEven_exact32 head.bias.value hBF] at hNarR
  have hNarN : numerical32 (Conversion.narrow
      (binary64Zero.add (Conversion.widen head.bias.value))) = numerical32 head.bias.value :=
    (Rat.cast_inj (α := ℝ)).mp hNarR
  have hVLo : numerical32 valueRange.lower = -64 := q_cold_consts.2.2.1
  have hVHi : numerical32 valueRange.upper = 64 := q_cold_consts.2.2.2.1
  change numerical32 (valueRange.saturate _) = _
  rw [Interval32.saturate, Binary32.saturate_eq_less, Binary32.finite_not_nan _ hNarF,
    Bool.false_or]
  have hNotL : (Conversion.narrow (binary64Zero.add
      (Conversion.widen head.bias.value))).less valueRange.lower = false := by
    rw [numerical32_less _ _ hNarF valueRange.lowerFinite, hNarN, hVLo, decide_eq_false_iff_not]
    exact not_lt.mpr (le_trans (neg_le_neg (q_le_nat 16 64 (by decide))) hBLo)
  have hNotU : valueRange.upper.less (Conversion.narrow (binary64Zero.add
      (Conversion.widen head.bias.value))) = false := by
    rw [numerical32_less _ _ valueRange.upperFinite hNarF, hNarN, hVHi, decide_eq_false_iff_not]
    exact not_lt.mpr (le_trans hBHi (q_le_nat 16 64 (by decide)))
  rw [hNotL, hNotU]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hNarN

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
  set pre64 := (((Conversion.widen (slice.diagWeights.get j).value).mul
    (Conversion.widen Binary32.zero)).add
    (binary64Zero.mul (Conversion.widen (slice.rankOut.get j).value))).add
    (Conversion.widen (slice.bias.get j).value)
  have hTanh : Portable.tanh (Conversion.narrow pre64) = Binary32.zero := by
    rcases b64_zero_or_negZero pre64 hPre64.1 hPre64.2 with hP | hP <;> rw [hP]
    · rw [show Conversion.narrow binary64Zero = Binary32.zero by decide]; exact b32Tanh0
    · rw [show Conversion.narrow ⟨0x8000000000000000⟩ = Binary32.zero.negate by decide]
      exact b32TanhN0
  dsimp only
  change numerical32 (Bounded32.project Acorn.Poly.unitSigned
    (Portable.tanh (Conversion.narrow pre64))).value = 0
  rw [hTanh]
  have hProj : (Bounded32.project Acorn.Poly.unitSigned Binary32.zero).value = Binary32.zero := by
    decide
  rw [hProj]; exact binary32_zero_numerical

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
  set nextj := ((slice.predictCosted (Vector.replicate d zeroLatent)).val.nextLatent.get j)
  have hP0 : numerical32 nextj.value = 0 := transitionSlice_predict_zero_nextLatent_num slice hB0 j
  set upd := Bounded32.project weightRange (Conversion.narrow
    ((Conversion.widen (slice.bias.get j).value).add
      ((Conversion.widen defaultPlannerStepSize.value).mul
        ((Conversion.widen Binary32.zero).sub (Conversion.widen nextj.value)))))
  have hRes : upd.value = Binary32.zero ∨ upd.value = Binary32.zero.negate := by
    dsimp only [upd]
    rcases b32_zero_or_negZero _ nextj.legal.1 hP0 with hP | hP <;>
    rcases b32_zero_or_negZero _ (slice.bias.get j).legal.1 (hB0 j) with hB | hB <;> rw [hP, hB]
    · left; decide
    · left; decide
    · left; decide
    · left; decide
  rcases hRes with hR | hR <;> rw [hR]
  · exact binary32_zero_numerical
  · decide

theorem project_discountedCoordRange_zero_num (bound : StrictDiscount) (x : Binary32)
    (hx : x.Finite) (hx0 : numerical32 x = 0) :
    numerical32 (Bounded32.project (discountedCoordRange bound) x).value = 0 := by
  have hXKey : x.key = 0 := by
    rcases b32_zero_or_negZero x hx hx0 with rfl | rfl <;> decide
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
  rw [hNotL, hNotU]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hx0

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
  have hTanh : Portable.tanh (Conversion.narrow
      (((Conversion.widen (slice.outcomeDiag.get j).value).mul (Conversion.widen Binary32.zero)).add
        (Conversion.widen (slice.outcomeBias.get j).value))) = Binary32.zero := by
    rcases b64_zero_or_negZero _ hPre.1 hPre.2 with hP | hP <;> rw [hP]
    · rw [show Conversion.narrow binary64Zero = Binary32.zero by decide]; exact b32Tanh0
    · rw [show Conversion.narrow ⟨0x8000000000000000⟩ = Binary32.zero.negate by decide]
      exact b32TanhN0
  dsimp only
  rw [hTanh]
  set gt := (slice.predictGammaTauCosted gamma (Vector.replicate d zeroLatent)).val.toStrictDiscount
  set sc64 := (Conversion.widen gt.value).mul (Conversion.widen Binary32.zero)
  have hSc := b64_mul_zero_r (Conversion.widen gt.value) (Conversion.widen Binary32.zero)
    (Conversion.widen_finite _ gt.legal.1) (b64Widen0 ▸ b64Zero_fin) (b64Widen0 ▸ b64Zero_num)
  have hNar : (Conversion.narrow sc64).Finite ∧ numerical32 (Conversion.narrow sc64) = 0 := by
    rcases b64_zero_or_negZero sc64 hSc.1 hSc.2 with hS | hS <;> rw [hS]
    · exact b64Narrow0
    · exact b64NarrowN0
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
  have hNarF : (Conversion.narrow y).Finite := by
    apply narrow_finite_of_abs_lt y hy
    have hR : |(numerical64 y : ℝ)| ≤ 4 := by
      rw [← Rat.cast_abs]; simpa only [Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hB
    exact lt_of_le_of_lt hR r_cold_consts.1
  have hNarR := narrow_roundNearestEven y hy hNarF
  have hU : ulp Format.binary32 (numerical64 y : ℝ) ≤ (2 : ℝ) ^ (-21 : Int) := by
    rw [← ulp_abs]
    have h4 : |(numerical64 y : ℝ)| ≤ (2 : ℝ) ^ (2 : Int) := by
      rw [← r_cold_consts.2.2.1, ← Rat.cast_abs]; exact (Rat.cast_le (K := ℝ)).mpr hB
    have hU4 : ulp Format.binary32 ((2 : ℝ) ^ (2 : Int)) ≤ (2 : ℝ) ^ (-21 : Int) := by
      rw [ulp_zpow]
      have hExp : Format.binary32.targetExponent (2 + 1) = -21 := by decide
      rw [hExp]
    exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) h4) hU4
  have hErrR : |(numerical32 (Conversion.narrow y) : ℝ) - (numerical64 y : ℝ)| ≤
      (1 / 4194304 : ℝ) := by
    rw [hNarR, ← r_cold_consts.2.2.2]
    exact le_trans (roundNearestEven_half_ulp Format.binary32 (numerical64 y : ℝ))
      (div_le_div_of_nonneg_right hU zero_le_two)
  exact ⟨hNarF, (Rat.cast_le (K := ℝ)).mp (by
    rw [Rat.cast_abs, Rat.cast_sub]; simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      using hErrR)⟩

theorem project_in_range_eq_4 (range : Interval32)
    (hLoR : numerical32 range.lower ≤ -4) (hHiR : 4 ≤ numerical32 range.upper)
    (x : Binary32) (hx : x.Finite) (hB : |numerical32 x| ≤ 4) :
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
  rw [hNotL, hNotU]; simp only [Bool.false_eq_true, ↓reduceIte]

theorem weightRange_bounds :
    numerical32 weightRange.lower ≤ -4 ∧ 4 ≤ numerical32 weightRange.upper :=
  ⟨by change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) ≤ -4
      rw [q_cold_consts.1]; exact neg_le_neg (q_le_nat 4 16 (by decide)),
   by change 4 ≤ (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int)
      rw [q_cold_consts.2.1]; exact q_le_nat 4 16 (by decide)⟩

theorem rewardRange_bounds :
    numerical32 rewardRange.lower ≤ -4 ∧ 4 ≤ numerical32 rewardRange.upper :=
  ⟨by change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) ≤ -4
      rw [q_cold_consts.2.2.1]; exact neg_le_neg (q_le_nat 4 64 (by decide)),
   by change 4 ≤ (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int)
      rw [q_cold_consts.2.2.2.1]; exact q_le_nat 4 64 (by decide)⟩

theorem traceRange_bounds :
    numerical32 traceRange.lower ≤ -4 ∧ 4 ≤ numerical32 traceRange.upper := rewardRange_bounds

theorem b64_mul_err_8 (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hxb : |numerical64 x| ≤ 8) (hyb : |numerical64 y| ≤ 8) :
    (x.mul y).Finite ∧
      |numerical64 (x.mul y) - numerical64 x * numerical64 y| ≤ 1 / 68719476736 := by
  have h := binary64_mul_finite_error x y hx hy (by
    rw [abs_mul]
    have hM := mul_le_mul hxb hyb (abs_nonneg _) (q_nn 8)
    exact le_trans hM (by
      have : (8 : ℚ) * 8 = ((8 * 8 : Nat) : ℚ) := (Nat.cast_mul 8 8).symm
      rw [this]; exact q_le_nat 64 16777216 (by decide)))
  exact ⟨h.1, le_trans h.2 (q_div_le_div 1 137438953472 1 68719476736
    (by decide) (by decide) (by decide))⟩

theorem b64_add_err_8 (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hxb : |numerical64 x| ≤ 8) (hyb : |numerical64 y| ≤ 8) :
    (x.add y).Finite ∧
      |numerical64 (x.add y) - (numerical64 x + numerical64 y)| ≤ 1 / 68719476736 := by
  have h := binary64_add_finite_error x y hx hy (by
    have hA := le_trans (abs_add_le (numerical64 x) (numerical64 y)) (add_le_add hxb hyb)
    have h8 : (8 : ℚ) + 8 = ((16 : Nat) : ℚ) := (Nat.cast_add 8 8).symm
    rw [h8] at hA; exact le_trans hA (q_le_nat 16 16777216 (by decide)))
  exact ⟨h.1, le_trans h.2 (q_div_le_div 1 137438953472 1 68719476736
    (by decide) (by decide) (by decide))⟩

theorem b64_sub_err_8 (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hxb : |numerical64 x| ≤ 8) (hyb : |numerical64 y| ≤ 8) :
    (x.sub y).Finite ∧
      |numerical64 (x.sub y) - (numerical64 x - numerical64 y)| ≤ 1 / 68719476736 := by
  have h := binary64_sub_finite_error x y hx hy (by
    have hA := le_trans (abs_sub (numerical64 x) (numerical64 y)) (add_le_add hxb hyb)
    have h8 : (8 : ℚ) + 8 = ((16 : Nat) : ℚ) := (Nat.cast_add 8 8).symm
    rw [h8] at hA; exact le_trans hA (q_le_nat 16 16777216 (by decide)))
  exact ⟨h.1, le_trans h.2 (q_div_le_div 1 137438953472 1 68719476736
    (by decide) (by decide) (by decide))⟩

theorem defaultPlannerStepSize_bounds :
    (9 / 1024 : ℚ) ≤ numerical32 defaultPlannerStepSize.value ∧
      numerical32 defaultPlannerStepSize.value ≤ 11 / 1024 :=
  ⟨q_cold_consts.2.2.2.2.1, q_cold_consts.2.2.2.2.2.1⟩

theorem defaultPlannerGamma_bounds :
    (62 / 64 : ℚ) ≤ numerical32 defaultPlannerGamma.value ∧
      numerical32 defaultPlannerGamma.value ≤ 127 / 128 :=
  ⟨q_cold_consts.2.2.2.2.2.2.1, q_cold_consts.2.2.2.2.2.2.2.1⟩

theorem defaultPlannerLambda_bounds :
    (3 / 4 : ℚ) ≤ numerical32 defaultPlannerLambda.value ∧
      numerical32 defaultPlannerLambda.value ≤ 7 / 8 :=
  ⟨q_cold_consts.2.2.2.2.2.2.2.2.1, q_cold_consts.2.2.2.2.2.2.2.2.2.1⟩

private theorem b64_add_mul_narrow_approx (a b c : Binary64) (range : Interval32)
    (haF : a.Finite) (hbF : b.Finite) (hcF : c.Finite)
    (haB : |numerical64 a| ≤ 2) (hbB : |numerical64 b| ≤ 8) (hcB : |numerical64 c| ≤ 8)
    (hProdB : |numerical64 b * numerical64 c| ≤ 1)
    (hLoR : numerical32 range.lower ≤ -4) (hHiR : 4 ≤ numerical32 range.upper) :
    |numerical32 (Bounded32.project range (Conversion.narrow (a.add (b.mul c)))).value -
      (numerical64 a + numerical64 b * numerical64 c)| ≤ 1 / 2097152 := by
  have hMul := b64_mul_err_8 b c hbF hcF hbB hcB
  have hMulAbs : |numerical64 (b.mul c)| ≤ 2 := by
    have h1 := q_abs_le_of_sub hMul.2 hProdB
    exact le_trans h1 (le_trans (add_le_add le_rfl (q_div_le_nat 1 68719476736 1
      (by decide) (by decide))) q_small.1.le)
  have hAdd := b64_add_err_8 a (b.mul c) haF hMul.1
    (le_trans haB (q_le_nat 2 8 (by decide))) (le_trans hMulAbs (q_le_nat 2 8 (by decide)))
  have hAddAbs : |numerical64 (a.add (b.mul c))| ≤ 4 := by
    have hSumAbs : |numerical64 a + numerical64 (b.mul c)| ≤ 2 + (1 + 1 / 68719476736) :=
      le_trans (abs_add_le _ _) (add_le_add haB (q_abs_le_of_sub hMul.2 hProdB))
    exact le_trans (q_abs_le_of_sub hAdd.2 hSumAbs) q_small.2.2.2.2.2.2.2.1
  have hNar := narrow_abs_err_le_4 (a.add (b.mul c)) hAdd.1 hAddAbs
  have hTot : |numerical32 (Conversion.narrow (a.add (b.mul c))) -
      (numerical64 a + numerical64 b * numerical64 c)| ≤ 1 / 2097152 := by
    have hMid : |(numerical64 a + numerical64 (b.mul c)) -
        (numerical64 a + numerical64 b * numerical64 c)| ≤ 1 / 68719476736 := by
      rw [add_sub_add_left_eq_sub]; exact hMul.2
    exact le_trans (q_tri3 hNar.2 hAdd.2 hMid) q_err_consts.1
  have hNarAbs : |numerical32 (Conversion.narrow (a.add (b.mul c)))| ≤ 4 := by
    have hExactAbs : |numerical64 a + numerical64 b * numerical64 c| ≤ 3 :=
      le_trans (abs_add_le _ _) (le_trans (add_le_add haB hProdB) q_small.2.1.le)
    have h1 := q_abs_le_of_sub hTot hExactAbs
    rw [add_comm] at h1; exact le_trans h1 q_err_consts.2.2.2.2.2.2.2.2.2.2.2.1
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
    exact le_trans hAB.2 (q_div_le_nat 11 1024 8 (by decide) (by decide))
  have hProdB : |numerical64 (Conversion.widen defaultPlannerStepSize.value) *
      numerical64 err64| ≤ 1 := by
    rw [hAN, abs_mul, abs_of_nonneg hANN]
    exact le_trans (mul_le_mul hAB.2 hErrB (abs_nonneg _) (q_div_nn 11 1024))
      (le_trans q_err_consts.2.2.2.2.2.2.2.2.2.2.2.2.1
        (q_div_le_nat 1 16 1 (by decide) (by decide)))
  have h := b64_add_mul_narrow_approx (Conversion.widen bias.value)
    (Conversion.widen defaultPlannerStepSize.value) err64 weightRange
    hBF hAF hErrF (by rw [hBN]; exact hBiasB) hAAbs
    (le_trans hErrB (q_le_nat 4 8 (by decide))) hProdB weightRange_bounds.1 weightRange_bounds.2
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
    rw [hAN, abs_of_nonneg hANN]
    exact le_trans hAB.2 (q_div_le_nat 11 1024 8 (by decide) (by decide))
  have hM1 := b64_mul_err_8 _ err64 hAF hErrF hAAbs (le_trans hErrB (q_le_nat 4 8 (by decide)))
  have hP1B : |numerical32 defaultPlannerStepSize.value * numerical64 err64| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_nonneg hANN]
    exact le_trans (mul_le_mul hAB.2 hErrB (abs_nonneg _) (q_div_nn 11 1024))
      q_err_consts.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hM1Abs : |numerical64 ((Conversion.widen defaultPlannerStepSize.value).mul err64)| ≤ 1 := by
    have hE := hM1.2; rw [hAN] at hE
    exact le_trans (q_abs_le_of_sub hE hP1B) q_small.2.2.2.2.2.2.2.2.1
  have hDAbs : |numerical64 (Conversion.widen dir)| ≤ 8 := by
    rw [hDN, abs_of_nonneg hDir0]; exact le_trans hDirB (q_le_nat 4 8 (by decide))
  have hM2 := b64_mul_err_8 _ (Conversion.widen dir) hM1.1 hDF
    (le_trans hM1Abs (q_le_nat 1 8 (by decide))) hDAbs
  set m1 := (Conversion.widen defaultPlannerStepSize.value).mul err64
  set m2 := m1.mul (Conversion.widen dir)
  have hM2Err : |numerical64 m2 -
      numerical32 defaultPlannerStepSize.value * numerical64 err64 * numerical32 dir| ≤
      5 / 68719476736 := by
    have hE1 := hM1.2; rw [hAN] at hE1
    have hE2 := hM2.2; rw [hDN] at hE2
    have hMulErr : |numerical64 m1 * numerical32 dir -
        numerical32 defaultPlannerStepSize.value * numerical64 err64 * numerical32 dir| ≤
        4 * (1 / 68719476736) := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hDir0, mul_comm (4 : ℚ)]
      exact mul_le_mul hE1 hDirB hDir0 (q_div_nn 1 68719476736)
    have hT := q_tri2 hE2 hMulErr
    rwa [q_err_consts.2.2.2.2.2.2.2.2.1] at hT
  have hProdB : |numerical32 defaultPlannerStepSize.value * numerical64 err64 * numerical32 dir| ≤
      1 / 4 := by
    rw [abs_mul, abs_of_nonneg hDir0]
    exact le_trans (mul_le_mul hP1B hDirB hDir0 (q_div_nn 1 16))
      (by rw [div_mul_eq_mul_div, one_mul]
          exact q_div_le_div 4 16 1 4 (by decide) (by decide) (by decide))
  have hM2Abs : |numerical64 m2| ≤ 1 :=
    le_trans (q_abs_le_of_sub hM2Err hProdB) q_small.2.2.2.2.2.2.2.2.2.1
  have hAdd := b64_add_err_8 (Conversion.widen wt.value) m2 hWF hM2.1
    (by rw [hWN]; exact le_trans hWtB (q_le_nat 2 8 (by decide)))
    (le_trans hM2Abs (q_le_nat 1 8 (by decide)))
  set next64 := (Conversion.widen wt.value).add m2
  have hNextAbs : |numerical64 next64| ≤ 4 := by
    have hE := hAdd.2; rw [hWN] at hE
    have hSum : |numerical32 wt.value + numerical64 m2| ≤ 3 :=
      le_trans (abs_add_le _ _) (le_trans (add_le_add hWtB hM2Abs) q_small.2.1.le)
    exact le_trans (q_abs_le_of_sub hE hSum)
      (le_trans (add_le_add le_rfl (q_div_le_nat 1 68719476736 1 (by decide) (by decide)))
        q_small.2.2.1.le)
  have hNar := narrow_abs_err_le_4 next64 hAdd.1 hNextAbs
  have hTot : |numerical32 (Conversion.narrow next64) -
      (numerical32 wt.value +
        numerical32 defaultPlannerStepSize.value * numerical64 err64 * numerical32 dir)| ≤
      1 / 2097152 := by
    have hE1 := hAdd.2; rw [hWN] at hE1
    have hMid : |(numerical32 wt.value + numerical64 m2) -
        (numerical32 wt.value +
          numerical32 defaultPlannerStepSize.value * numerical64 err64 * numerical32 dir)| ≤
        5 / 68719476736 := by
      rw [add_sub_add_left_eq_sub]; exact hM2Err
    exact le_trans (q_tri3 hNar.2 hE1 hMid) q_err_consts.2.1
  have hNarAbs : |numerical32 (Conversion.narrow next64)| ≤ 4 := by
    have hSum : |numerical32 wt.value +
        numerical32 defaultPlannerStepSize.value * numerical64 err64 * numerical32 dir| ≤ 3 :=
      le_trans (abs_add_le _ _)
        (le_trans (add_le_add hWtB (le_trans hProdB (q_div_le_nat 1 4 1 (by decide) (by decide))))
          q_small.2.1.le)
    have h1 := q_abs_le_of_sub hTot hSum
    rw [add_comm] at h1; exact le_trans h1 q_err_consts.2.2.2.2.2.2.2.2.2.2.2.1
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
    rw [one_mul] at hM; exact le_trans hM (q_le_nat 128 16777216 (by decide)))
  rw [b64Widen0]
  have hM2 := b64_mul_zero_r _ binary64Zero hM1.1 b64Zero_fin b64Zero_num
  have hW0 : numerical64 (Conversion.widen wt.value) = 0 := by
    rw [numerical_widen_exact _ wt.legal.1, hWt0]
  have hAdd := b64_add_zero_zero _ _ (Conversion.widen_finite _ wt.legal.1) hM2.1 hW0 hM2.2
  rcases b64_zero_or_negZero _ hAdd.1 hAdd.2 with hEq | hEq <;> rw [hEq] <;> decide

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
  have hNL : binary64One.less binary64One = false := by decide
  rw [hNL]; simp only [Bool.false_eq_true, ↓reduceIte]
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
        have hM := binary64_mul_finite_error binary64One _ b64One_fin hR0F
          (by rw [b64One_num, one_mul, hR0N]; exact le_trans hB0 (q_le_nat 16 16777216 (by decide)))
        have hMR := binary64_mul_roundNearestEven binary64One _ b64One_fin hR0F hM.1
        rw [b64One_num, Rat.cast_one, one_mul, roundNearestEven_exact64 _ hR0F] at hMR
        have hMN : numerical64 (binary64One.mul (Conversion.widen (read ⟨0, hAct⟩))) =
            numerical32 (read ⟨0, hAct⟩) := ((Rat.cast_inj (α := ℝ)).mp hMR).trans hR0N
        have hA := binary64_add_finite_error acc _ hAF hM.1
          (by rw [hAcc0, zero_add, hMN]; exact le_trans hB0 (q_le_nat 16 16777216 (by decide)))
        have hAR := binary64_add_roundNearestEven acc _ hAF hM.1 hA.1
        rw [hAcc0, Rat.cast_zero, zero_add, roundNearestEven_exact64 _ hM.1] at hAR
        have hAN : numerical64 (acc.add _) = numerical32 (read ⟨0, hAct⟩) :=
          ((Rat.cast_inj (α := ℝ)).mp hAR).trans hMN
        exact ih _ hN.2 hA.1 (Or.inr ⟨hN.1, hAN⟩)
      · rw [hPNe hd h0, hW0]
        have hM := b64_mul_zero_l binary64Zero (Conversion.widen (read hd)) b64Zero_fin
          (Conversion.widen_finite _ (hRF hd)) b64Zero_num
        have hAccB : |numerical64 acc| ≤ 16 := by
          rcases hSt with ⟨_, h0⟩ | ⟨_, hEq⟩
          · rw [h0, abs_zero]; exact q_nn 16
          · rw [hEq]; exact hB0
        have hA := binary64_add_finite_error acc _ hAF hM.1
          (by rw [hM.2, add_zero]; exact le_trans hAccB (q_le_nat 16 16777216 (by decide)))
        have hAR := binary64_add_roundNearestEven acc _ hAF hM.1 hA.1
        rw [hM.2, Rat.cast_zero, add_zero, roundNearestEven_exact64 acc hAF] at hAR
        have hAN : numerical64 (acc.add _) = numerical64 acc := (Rat.cast_inj (α := ℝ)).mp hAR
        rcases hSt with ⟨hMem, hAcc0⟩ | ⟨hNot, hEq⟩
        · have hInTl : ⟨0, hAct⟩ ∈ tl :=
            (List.mem_cons.mp hMem).resolve_left (fun h => h0 (congrArg Fin.val h.symm))
          exact ih _ hN.2 hA.1 (Or.inl ⟨hInTl, hAN.trans hAcc0⟩)
        · exact ih _ hN.2 hA.1
            (Or.inr ⟨fun hm => hNot (List.mem_cons_of_mem _ hm), hAN.trans hEq⟩)
  exact hF (List.finRange actionCount) binary64Zero (List.nodup_finRange _) b64Zero_fin
    (Or.inl ⟨List.mem_finRange _, b64Zero_num⟩)

theorem policySum_maskOnly0 {actionCount : Nat} (hAct : 0 < actionCount)
    (policyProbs : Vector UnitProb actionCount) (hP0 : policyProbs.get ⟨0, hAct⟩ = oneUnit)
    (hPNe : ∀ a : Fin actionCount, a.val ≠ 0 → policyProbs.get a = zeroUnit) :
    (policySumCosted policyProbs).val = binary64One := by
  have hW1 : Conversion.widen oneUnit.value = binary64One := b64Widen1
  have hW0 : Conversion.widen zeroUnit.value = binary64Zero := b64Widen0
  have hAdd01 : binary64Zero.add binary64One = binary64One := by decide
  have hAdd10 : binary64One.add binary64Zero = binary64One := by decide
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
  set preds := optModel.slices.map fun slice =>
    (slice.predictCosted optModel.gamma (Vector.replicate d zeroLatent)).val
  have hP0Rew : numerical32 (preds.get ⟨0, hAct⟩).reward.value =
      numerical32 (optModel.slices.get ⟨0, hAct⟩).rewardBias.value := by
    have hG : preds.get ⟨0, hAct⟩ =
        ((optModel.slices.get ⟨0, hAct⟩).predictCosted optModel.gamma
          (Vector.replicate d zeroLatent)).val := Vector.getElem_map _ hAct
    rw [hG]; exact smdpOptionSlice_predict_zero_reward_num _ optModel.gamma
  have hRB16 : |numerical32 (optModel.slices.get ⟨0, hAct⟩).rewardBias.value| ≤ 16 := by
    have hBF := (optModel.slices.get ⟨0, hAct⟩).rewardBias.legal.1
    have hLo := (numerical32_order _ _ weightRange.lowerFinite hBF).mpr
      (optModel.slices.get ⟨0, hAct⟩).rewardBias.legal.2.1
    have hHi := (numerical32_order _ _ hBF weightRange.upperFinite).mpr
      (optModel.slices.get ⟨0, hAct⟩).rewardBias.legal.2.2
    rw [show numerical32 weightRange.lower = -16 from q_cold_consts.1] at hLo
    rw [show numerical32 weightRange.upper = 16 from q_cold_consts.2.1] at hHi
    exact abs_le.mpr ⟨hLo, hHi⟩
  set w := (weightedScalarCosted policyProbs binary64One fun a => (preds.get a).reward.value).val
  have hRes : w.Finite ∧ numerical64 w = numerical32 (preds.get ⟨0, hAct⟩).reward.value :=
    weightedScalar_maskOnly0 hAct policyProbs hP0 hPNe
      (fun a => (preds.get a).reward.value) (fun a => (preds.get a).reward.legal.1)
      (by rw [hP0Rew]; exact hRB16)
  have hNarF : (Conversion.narrow w).Finite := by
    apply narrow_finite_of_abs_lt w hRes.1
    have hQ : |numerical64 w| ≤ (16 : ℚ) := by rw [hRes.2, hP0Rew]; exact hRB16
    have hR : |(numerical64 w : ℝ)| ≤ 16 := by
      rw [← Rat.cast_abs]; simpa only [Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hQ
    exact lt_of_le_of_lt hR r_cold_consts.2.1
  have hNarR := narrow_roundNearestEven w hRes.1 hNarF
  rw [hRes.2, hP0Rew,
    roundNearestEven_exact32 _ (optModel.slices.get ⟨0, hAct⟩).rewardBias.legal.1] at hNarR
  have hNarN : numerical32 (Conversion.narrow w) =
      numerical32 (optModel.slices.get ⟨0, hAct⟩).rewardBias.value :=
    (Rat.cast_inj (α := ℝ)).mp hNarR
  change numerical32 (rewardRange.saturate (Conversion.narrow w)) = _
  rw [Interval32.saturate, Binary32.saturate_eq_less,
    Binary32.finite_not_nan _ hNarF, Bool.false_or]
  have hAbs := abs_le.mp hRB16
  have hNL : (Conversion.narrow w).less rewardRange.lower = false := by
    rw [numerical32_less _ _ hNarF rewardRange.lowerFinite, hNarN,
      show numerical32 rewardRange.lower = -64 from q_cold_consts.2.2.1, decide_eq_false_iff_not]
    exact not_lt.mpr (le_trans (neg_le_neg (q_le_nat 16 64 (by decide))) hAbs.1)
  have hNU : rewardRange.upper.less (Conversion.narrow w) = false := by
    rw [numerical32_less _ _ rewardRange.upperFinite hNarF, hNarN,
      show numerical32 rewardRange.upper = 64 from q_cold_consts.2.2.2.1, decide_eq_false_iff_not]
    exact not_lt.mpr (le_trans hAbs.2 (q_le_nat 16 64 (by decide)))
  rw [hNL, hNU]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hNarN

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
    simpa only [one_mul] using mul_le_mul hGC.2.2 hVB (abs_nonneg _) zero_le_one
  have h := b64_add_mul_narrow_approx (Conversion.widen rew.value)
    (Conversion.widen gamma.value) (Conversion.widen v.value) valueRange
    hRF hGF hVF (by rw [hRN]; exact le_trans hRB (q_le_nat 1 2 (by decide)))
    (by rw [hGN, abs_of_nonneg hGC.2.1]; exact le_trans hGC.2.2 (q_le_nat 1 8 (by decide)))
    (by rw [hVN]; exact le_trans hVB (q_le_nat 1 8 (by decide)))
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
  set preds := optModel.slices.map fun slice =>
    (slice.predictCosted optModel.gamma (Vector.replicate d zeroLatent)).val
  have hP0Lat : numerical32 ((preds.get ⟨0, hAct⟩).discountedLatent.get j).value = 0 := by
    have hG : preds.get ⟨0, hAct⟩ =
        ((optModel.slices.get ⟨0, hAct⟩).predictCosted optModel.gamma
          (Vector.replicate d zeroLatent)).val := Vector.getElem_map _ hAct
    rw [hG]; exact smdpOptionSlice_predict_zero_outcome_num _ optModel.gamma hB0 j
  set w := (weightedScalarCosted policyProbs binary64One
    fun a => ((preds.get a).discountedLatent.get j).value).val
  have hWS : w.Finite ∧
      numerical64 w = numerical32 ((preds.get ⟨0, hAct⟩).discountedLatent.get j).value :=
    weightedScalar_maskOnly0 hAct policyProbs hP0 hPNe
      (fun a => ((preds.get a).discountedLatent.get j).value)
      (fun a => ((preds.get a).discountedLatent.get j).legal.1)
      (by rw [hP0Lat, abs_zero]; exact q_nn 16)
  have hNar : (Conversion.narrow w).Finite ∧ numerical32 (Conversion.narrow w) = 0 := by
    rcases b64_zero_or_negZero w hWS.1 (hWS.2.trans hP0Lat) with hW | hW <;> rw [hW]
    · exact b64Narrow0
    · exact b64NarrowN0
  exact project_discountedCoordRange_zero_num _ _ hNar.1 hNar.2

theorem smdpOutcomeCoordTarget64_zero (nextCoord : LatentScalar)
    (hZ : numerical32 nextCoord.value = 0) :
    let out := smdpOutcomeCoordTarget64 defaultPlannerGamma defaultOptionTermProb
      zeroLatent nextCoord
    out.Finite ∧ numerical64 out = 0 := by
  unfold smdpOutcomeCoordTarget64
  rcases b32_zero_or_negZero _ nextCoord.legal.1 hZ with hN | hN <;> rw [hN] <;>
    exact ⟨by decide, by decide⟩

theorem safeUpdateWeight64_zero_of_zero_err (err64 : Binary64) (wt : ModelWeight)
    (dir : ModelTrace) (hEF : err64.Finite) (hE0 : numerical64 err64 = 0)
    (hW0 : numerical32 wt.value = 0) :
    numerical32 (safeUpdateWeight64 defaultPlannerStepSize err64 wt dir).value = 0 := by
  unfold safeUpdateWeight64
  by_cases hM0 : dir.value.magnitudeEq 0 = true
  · rw [hM0]; simp only [↓reduceIte]; exact hW0
  · have hMF : dir.value.magnitudeEq 0 = false := by
      cases h : dir.value.magnitudeEq 0
      · rfl
      · exact absurd h hM0
    rw [hMF]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [updateWeight64_eq]
    have hM1 := b64_mul_zero_r (Conversion.widen defaultPlannerStepSize.value) err64
      (Conversion.widen_finite _ defaultPlannerStepSize.legal.1) hEF hE0
    have hM2 := b64_mul_zero_l _ (Conversion.widen dir.value) hM1.1
      (Conversion.widen_finite _ dir.legal.1) hM1.2
    have hA := b64_add_zero_zero (Conversion.widen wt.value) _
      (Conversion.widen_finite _ wt.legal.1) hM2.1
      (by rw [numerical_widen_exact _ wt.legal.1]; exact hW0) hM2.2
    rcases b64_zero_or_negZero _ hA.1 hA.2 with hEq | hEq <;> rw [hEq] <;> decide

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
  have hAdd0 := b64_add_err_8 (Conversion.widen pred.reward.value) binary64Zero hRF b64Zero_fin
    (by rw [hRN]; exact le_trans hRB (q_le_nat 1 8 (by decide)))
    (by rw [b64Zero_num, abs_zero]; exact q_nn 8)
  have hAdd0R := binary64_add_roundNearestEven _ binary64Zero hRF b64Zero_fin hAdd0.1
  rw [b64Zero_num, Rat.cast_zero, add_zero, roundNearestEven_exact64 _ hRF] at hAdd0R
  have hAdd0N : numerical64 ((Conversion.widen pred.reward.value).add binary64Zero) =
      numerical32 pred.reward.value := ((Rat.cast_inj (α := ℝ)).mp hAdd0R).trans hRN
  have hGC := (unitInterval_contains_iff pred.gammaTau.value).mp pred.gammaTau.toUnitProb.legal
  have hBF := Conversion.widen_finite _ head.bias.legal.1
  have hBN := numerical_widen_exact _ head.bias.legal.1
  have hGF := Conversion.widen_finite _ pred.gammaTau.legal.1
  have hGN := numerical_widen_exact _ pred.gammaTau.legal.1
  have hProdB : |numerical64 (Conversion.widen head.bias.value) *
      numerical64 (Conversion.widen pred.gammaTau.value)| ≤ 1 := by
    rw [hBN, hGN, abs_mul, abs_of_nonneg hGC.2.1]
    simpa only [mul_one] using mul_le_mul hBB hGC.2.2 hGC.2.1 zero_le_one
  have h := b64_add_mul_narrow_approx ((Conversion.widen pred.reward.value).add binary64Zero)
    (Conversion.widen head.bias.value) (Conversion.widen pred.gammaTau.value) valueRange
    hAdd0.1 hBF hGF (by rw [hAdd0N]; exact le_trans hRB (q_le_nat 1 2 (by decide)))
    (by rw [hBN]; exact le_trans hBB (q_le_nat 1 8 (by decide)))
    (by rw [hGN, abs_of_nonneg hGC.2.1]; exact le_trans hGC.2.2 (q_le_nat 1 8 (by decide)))
    hProdB rewardRange_bounds.1 rewardRange_bounds.2
  rwa [hAdd0N, hBN, hGN] at h

theorem smdpRewardTarget64_approx (rew nextRew : ModelReward)
    (hRB : |numerical32 rew.value| ≤ 1) (hNB : |numerical32 nextRew.value| ≤ 1) :
    let out := smdpRewardTarget64 defaultPlannerGamma defaultOptionTermProb rew nextRew
    out.Finite ∧ |numerical64 out -
      (numerical32 rew.value +
        numerical32 defaultPlannerGamma.value * (3 / 4) * numerical32 nextRew.value)| ≤
      1 / 1048576 := by
  unfold smdpRewardTarget64
  rw [b64Cont_eq]
  have hGB := defaultPlannerGamma_bounds
  have hGNN : 0 ≤ numerical32 defaultPlannerGamma.value := le_trans (q_div_nn 62 64) hGB.1
  have hGF := Conversion.widen_finite _ defaultPlannerGamma.legal.1
  have hGN := numerical_widen_exact _ defaultPlannerGamma.legal.1
  have hEG := b64_mul_err_8 _ _ hGF b64Cont_fin
    (by rw [hGN, abs_of_nonneg hGNN]
        exact le_trans hGB.2 (q_div_le_nat 127 128 8 (by decide) (by decide)))
    (by rw [b64Cont_num, abs_of_nonneg q_small.2.2.2.2.1]
        exact q_div_le_nat 3 4 8 (by decide) (by decide))
  set eg64 := (Conversion.widen defaultPlannerGamma.value).mul ⟨0x3fe8000000000000⟩
  have hG34 : numerical32 defaultPlannerGamma.value * (3 / 4) ≤ 127 / 128 * (3 / 4) :=
    mul_le_mul_of_nonneg_right hGB.2 q_small.2.2.2.2.1
  have hEGAbs : |numerical64 eg64| ≤ 1 := by
    have hE := hEG.2; rw [hGN, b64Cont_num] at hE
    have h1 := q_abs_le_of_sub (c := (127 / 128 : ℚ) * (3 / 4)) hE (by
      rw [abs_of_nonneg (mul_nonneg hGNN q_small.2.2.2.2.1)]; exact hG34)
    exact le_trans h1 (le_trans q_err_consts.2.2.2.2.2.2.2.2.2.1
      (q_div_le_nat 7 8 1 (by decide) (by decide)))
  have hNF := Conversion.widen_finite _ nextRew.legal.1
  have hNN := numerical_widen_exact _ nextRew.legal.1
  have hM := b64_mul_err_8 _ _ hEG.1 hNF (le_trans hEGAbs (q_le_nat 1 8 (by decide)))
    (by rw [hNN]; exact le_trans hNB (q_le_nat 1 8 (by decide)))
  set m64 := eg64.mul (Conversion.widen nextRew.value)
  have hMErr : |numerical64 m64 -
      numerical32 defaultPlannerGamma.value * (3 / 4) * numerical32 nextRew.value| ≤
      2 / 68719476736 := by
    have hE1 := hEG.2; rw [hGN, b64Cont_num] at hE1
    have hE2 := hM.2; rw [hNN] at hE2
    have hP1 : |numerical64 eg64 * numerical32 nextRew.value -
        numerical32 defaultPlannerGamma.value * (3 / 4) * numerical32 nextRew.value| ≤
        1 / 68719476736 := by
      rw [← sub_mul, abs_mul]
      simpa only [mul_one] using mul_le_mul hE1 hNB (abs_nonneg _) (q_div_nn 1 68719476736)
    have hT := q_tri2 hE2 hP1
    rwa [q_err_consts.2.2.2.2.2.2.2.1] at hT
  have hMAbs : |numerical64 m64| ≤ 2 := by
    have hP : |numerical32 defaultPlannerGamma.value * (3 / 4) *
        numerical32 nextRew.value| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hGNN q_small.2.2.2.2.1)]
      have hB1 : numerical32 defaultPlannerGamma.value * (3 / 4) ≤ 1 :=
        le_trans hG34 (le_trans (le_add_of_nonneg_right (q_div_nn 1 68719476736))
          (le_trans q_err_consts.2.2.2.2.2.2.2.2.2.1 (q_div_le_nat 7 8 1 (by decide) (by decide))))
      simpa only [one_mul] using mul_le_mul hB1 hNB (abs_nonneg _) zero_le_one
    exact le_trans (q_abs_le_of_sub hMErr hP)
      (le_trans (add_le_add le_rfl (q_div_le_nat 2 68719476736 1 (by decide) (by decide)))
        q_small.1.le)
  have hRF := Conversion.widen_finite _ rew.legal.1
  have hRN := numerical_widen_exact _ rew.legal.1
  have hAdd := b64_add_err_8 (Conversion.widen rew.value) _ hRF hM.1
    (by rw [hRN]; exact le_trans hRB (q_le_nat 1 8 (by decide)))
    (le_trans hMAbs (q_le_nat 2 8 (by decide)))
  refine ⟨hAdd.1, ?_⟩
  have hE1 := hAdd.2; rw [hRN] at hE1
  have hMid : |(numerical32 rew.value + numerical64 m64) -
      (numerical32 rew.value +
        numerical32 defaultPlannerGamma.value * (3 / 4) * numerical32 nextRew.value)| ≤
      2 / 68719476736 := by
    rw [add_sub_add_left_eq_sub]; exact hMErr
  exact le_trans (q_tri2 hE1 hMid) q_err_consts.2.2.1

theorem activateBiasTrace_default_bounds (prev : ModelTrace) (tHi : ℚ)
    (hT : tHi ≤ 3) (hLo : 0 ≤ numerical32 prev.value) (hHi : numerical32 prev.value ≤ tHi) :
    let out := activateBiasTrace defaultPlannerLambda prev true
    (1 - 1 / 1024 : ℚ) ≤ numerical32 out.value ∧
      numerical32 out.value ≤ (7 / 8) * tHi + 5 / 4 := by
  unfold activateBiasTrace activateTraceEntry
  have hPos : Binary32.zero.less defaultPlannerLambda.value = true := by decide
  rw [hPos]; simp only [↓reduceIte]
  have hLB := defaultPlannerLambda_bounds
  have hLNN : 0 ≤ numerical32 defaultPlannerLambda.value := le_trans (q_div_nn 3 4) hLB.1
  have hLF := Conversion.widen_finite _ defaultPlannerLambda.legal.1
  have hLN := numerical_widen_exact _ defaultPlannerLambda.legal.1
  have hPF := Conversion.widen_finite _ prev.legal.1
  have hPN := numerical_widen_exact _ prev.legal.1
  have hM := b64_mul_err_8 _ _ hLF hPF
    (by rw [hLN, abs_of_nonneg hLNN]
        exact le_trans hLB.2 (q_div_le_nat 7 8 8 (by decide) (by decide)))
    (by rw [hPN, abs_of_nonneg hLo]; exact le_trans (le_trans hHi hT) (q_le_nat 3 8 (by decide)))
  have hProdLo : 0 ≤ numerical32 defaultPlannerLambda.value * numerical32 prev.value :=
    mul_nonneg hLNN hLo
  have hProdHi : numerical32 defaultPlannerLambda.value * numerical32 prev.value ≤
      (7 / 8) * tHi := mul_le_mul hLB.2 hHi hLo (q_div_nn 7 8)
  have hME := abs_le.mp hM.2; rw [hLN, hPN] at hME
  set m64 := (Conversion.widen defaultPlannerLambda.value).mul (Conversion.widen prev.value)
  have hMLo : -(1 / 68719476736 : ℚ) ≤ numerical64 m64 := by
    have h1 := sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp hME.1)
    exact le_trans (by rw [zero_sub]) (le_trans (sub_le_sub_right hProdLo _) h1)
  have hMHi : numerical64 m64 ≤ (7 / 8) * tHi + 1 / 68719476736 :=
    le_trans (sub_le_iff_le_add.mp hME.2) (by rw [add_comm]; exact add_le_add hProdHi le_rfl)
  have hMAbs : |numerical64 m64| ≤ 3 :=
    abs_le.mpr ⟨le_trans (neg_le_neg (q_div_le_nat 1 68719476736 3 (by decide) (by decide))) hMLo,
      le_trans hMHi (le_trans (add_le_add (mul_le_mul_of_nonneg_left hT (q_div_nn 7 8)) le_rfl)
        q_err_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩
  have hO1F : (Conversion.widen oneLatent.value).Finite := b64Widen1 ▸ b64One_fin
  have hO1N : numerical64 (Conversion.widen oneLatent.value) = 1 := b64Widen1 ▸ b64One_num
  have hA := b64_add_err_8 _ _ hM.1 hO1F (le_trans hMAbs (q_le_nat 3 8 (by decide)))
    (by rw [hO1N, abs_one]; exact q_le_nat 1 8 (by decide))
  set add64 := m64.add (Conversion.widen oneLatent.value)
  have hAE := abs_le.mp hA.2; rw [hO1N] at hAE
  have hALo : 1 - (1 / 68719476736 + 1 / 68719476736 : ℚ) ≤ numerical64 add64 := by
    have h1 := sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp hAE.1)
    have h2 : (1 : ℚ) - 1 / 68719476736 ≤ numerical64 m64 + 1 := by
      rw [sub_eq_add_neg, add_comm]; exact add_le_add hMLo le_rfl
    have h3 := le_trans (sub_le_sub_right h2 _) h1
    rwa [sub_sub] at h3
  have hAHi : numerical64 add64 ≤ (7 / 8) * tHi + 1 + (1 / 68719476736 + 1 / 68719476736) := by
    have h1 := sub_le_iff_le_add.mp hAE.2
    rw [add_comm] at h1
    have h2 : numerical64 m64 + 1 ≤ (7 / 8) * tHi + 1 + 1 / 68719476736 := by
      have := add_le_add hMHi (le_refl (1 : ℚ))
      rwa [add_right_comm] at this
    have h3 := le_trans h1 (add_le_add h2 le_rfl)
    rwa [add_assoc] at h3
  have hAAbs : |numerical64 add64| ≤ 4 := by
    refine abs_le.mpr ⟨le_trans ?_ hALo, le_trans hAHi ?_⟩
    · exact le_trans (neg_nonpos.mpr (q_nn 4)) (sub_nonneg.mpr
        (by rw [q_err_consts.2.2.2.2.2.2.2.1]
            exact q_div_le_nat 2 68719476736 1 (by decide) (by decide)))
    · have h1 := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hT (q_div_nn 7 8))
        (le_refl (1 : ℚ))) (le_refl (1 / 68719476736 + 1 / 68719476736 : ℚ))
      exact le_trans h1 q_err_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNar := narrow_abs_err_le_4 add64 hA.1 hAAbs
  have hNE := abs_le.mp hNar.2
  have hNLo : (1 - 1 / 1024 : ℚ) ≤ numerical32 (Conversion.narrow add64) := by
    have h1 := sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp hNE.1)
    have h2 := le_trans (sub_le_sub_right hALo _) h1
    rw [sub_sub, add_assoc] at h2
    exact le_trans (sub_le_sub_left q_err_consts.2.2.2.1 1) h2
  have hNHi : numerical32 (Conversion.narrow add64) ≤ (7 / 8) * tHi + 5 / 4 := by
    have h1 := sub_le_iff_le_add.mp hNE.2
    rw [add_comm] at h1
    have h2 := le_trans h1 (add_le_add hAHi le_rfl)
    rw [add_assoc ((7 / 8) * tHi + 1), add_assoc ((7 / 8) * tHi),
      add_assoc (1 / 68719476736 : ℚ)] at h2
    have h3 : (1 : ℚ) + (1 / 68719476736 + (1 / 68719476736 + 1 / 4194304)) ≤ 5 / 4 := by
      rw [← q_err_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact add_le_add le_rfl q_err_consts.2.2.2.2.1
    exact le_trans h2 (add_le_add le_rfl h3)
  have hNarAbs : |numerical32 (Conversion.narrow add64)| ≤ 4 :=
    abs_le.mpr ⟨le_trans (neg_nonpos.mpr (q_nn 4)) (le_trans (sub_nonneg.mpr
      (q_div_le_nat 1 1024 1 (by decide) (by decide))) hNLo),
      le_trans hNHi (le_trans (add_le_add (mul_le_mul_of_nonneg_left hT (q_div_nn 7 8)) le_rfl)
        q_err_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩
  rw [project_in_range_eq_4 traceRange traceRange_bounds.1 traceRange_bounds.2 _ hNar.1 hNarAbs]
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
  have hO1 : numerical32 oneUnit.value = 1 := by
    rw [show oneUnit.value = Binary32.one from rfl, binary32_one_numerical]
  have hL1 : numerical32 oneLatent.value = 1 := by
    rw [show oneLatent.value = Binary32.one from rfl, binary32_one_numerical]
  dsimp only at hApprox
  rw [hO1, hL1, mul_one] at hApprox
  have hProd0 : 0 ≤ numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value *
      numerical32 prev.value := mul_nonneg (mul_nonneg hGNN hLNN) hLo
  have hProdHi : numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value *
      numerical32 prev.value ≤ (7 / 8) * tHi := by
    have hGL : numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value ≤
        7 / 8 := by
      have hG1 : numerical32 defaultPlannerGamma.value ≤ 1 :=
        le_trans hGB.2 (q_div_le_nat 127 128 1 (by decide) (by decide))
      simpa only [one_mul] using mul_le_mul hG1 hLB.2 hLNN zero_le_one
    exact mul_le_mul hGL hHi hLo (q_div_nn 7 8)
  have hProd3 : numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value *
      numerical32 prev.value + 1 ≤ 64 := by
    have h1 := le_trans hProdHi (mul_le_mul_of_nonneg_left hT (q_div_nn 7 8))
    have h2 : (7 / 8 : ℚ) * 3 ≤ 3 :=
      mul_le_of_le_one_left (q_nn 3) (q_div_le_nat 7 8 1 (by decide) (by decide))
    exact le_trans (add_le_add (le_trans h1 h2) le_rfl)
      (le_trans q_small.2.2.1.le (q_le_nat 4 64 (by decide)))
  have hMin : min (64 : ℚ)
      (numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value *
        numerical32 prev.value + 1) =
      numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value *
        numerical32 prev.value + 1 := min_eq_right hProd3
  have hMax : max (-64 : ℚ)
      (numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value *
        numerical32 prev.value + 1) =
      numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value *
        numerical32 prev.value + 1 :=
    max_eq_right (le_trans (neg_nonpos.mpr (q_nn 64)) (add_nonneg hProd0 zero_le_one))
  rw [hMin, hMax] at hApprox
  have hA := abs_le.mp hApprox
  refine ⟨?_, ?_⟩
  · have h1 := sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp hA.1)
    exact le_trans q_err_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (le_trans (sub_le_sub_right (le_add_of_nonneg_left hProd0) _) h1)
  · have h1 := sub_le_iff_le_add.mp hA.2
    rw [add_comm] at h1
    have h2 := le_trans h1 (add_le_add (add_le_add hProdHi le_rfl) le_rfl)
    rw [add_assoc] at h2
    exact le_trans h2 (add_le_add le_rfl q_err_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

theorem storeTrace_default_bounds (act : ModelTrace) (aHi : ℚ) (hA : aHi ≤ 4)
    (hLo : 0 ≤ numerical32 act.value) (hHi : numerical32 act.value ≤ aHi) :
    let out := storeTraceAfterTermination defaultPlannerGamma defaultOptionTermProb act
    0 ≤ numerical32 out.value ∧ numerical32 out.value ≤ aHi := by
  unfold storeTraceAfterTermination
  have hCond : (Binary32.zero.less defaultPlannerGamma.value &&
      defaultOptionTermProb.value.less .one) = true := by decide
  rw [hCond]; simp only [↓reduceIte]
  rw [b64Cont_eq]
  have hGB := defaultPlannerGamma_bounds
  have hGNN : 0 ≤ numerical32 defaultPlannerGamma.value := le_trans (q_div_nn 62 64) hGB.1
  have hGF := Conversion.widen_finite _ defaultPlannerGamma.legal.1
  have hGN := numerical_widen_exact _ defaultPlannerGamma.legal.1
  have hEG := b64_mul_err_8 _ _ hGF b64Cont_fin
    (by rw [hGN, abs_of_nonneg hGNN]
        exact le_trans hGB.2 (q_div_le_nat 127 128 8 (by decide) (by decide)))
    (by rw [b64Cont_num, abs_of_nonneg q_small.2.2.2.2.1]
        exact q_div_le_nat 3 4 8 (by decide) (by decide))
  set eg64 := (Conversion.widen defaultPlannerGamma.value).mul ⟨0x3fe8000000000000⟩
  have hEGLo : 0 ≤ numerical64 eg64 := by
    have hR := binary64_mul_roundNearestEven _ _ hGF b64Cont_fin hEG.1
    have hNNR : (0 : ℝ) ≤ (numerical64 eg64 : ℝ) := by
      rw [hR, ← roundNearestEven_zero Format.binary64]
      apply roundNearestEven_mono Format.binary64
      rw [hGN, b64Cont_num]
      exact mul_nonneg (Rat.cast_nonneg.mpr hGNN) (Rat.cast_nonneg.mpr (q_div_nn 3 4))
    exact Rat.cast_nonneg.mp hNNR
  have hEGHi : numerical64 eg64 ≤ 7 / 8 := by
    have hE := (abs_le.mp hEG.2).2; rw [hGN, b64Cont_num] at hE
    have h1 := sub_le_iff_le_add.mp hE
    rw [add_comm] at h1
    exact le_trans h1 (le_trans (add_le_add (mul_le_mul_of_nonneg_right hGB.2 (q_div_nn 3 4))
      le_rfl) q_err_consts.2.2.2.2.2.2.2.2.2.1)
  have hAF := Conversion.widen_finite _ act.legal.1
  have hAN := numerical_widen_exact _ act.legal.1
  have hM := b64_mul_err_8 _ _ hEG.1 hAF
    (by rw [abs_of_nonneg hEGLo]; exact le_trans hEGHi (q_div_le_nat 7 8 8 (by decide) (by decide)))
    (by rw [hAN, abs_of_nonneg hLo]; exact le_trans (le_trans hHi hA) (q_le_nat 4 8 (by decide)))
  set m64 := eg64.mul (Conversion.widen act.value)
  have hProdHi : numerical64 eg64 * numerical32 act.value ≤ (7 / 8) * aHi :=
    mul_le_mul hEGHi hHi hLo (q_div_nn 7 8)
  have hMR := binary64_mul_roundNearestEven _ _ hEG.1 hAF hM.1
  have hMNonneg : 0 ≤ numerical64 m64 := by
    have hR : (0 : ℝ) ≤ (numerical64 m64 : ℝ) := by
      rw [hMR, ← roundNearestEven_zero Format.binary64]
      apply roundNearestEven_mono Format.binary64
      rw [hAN]; exact mul_nonneg (Rat.cast_nonneg.mpr hEGLo) (Rat.cast_nonneg.mpr hLo)
    exact Rat.cast_nonneg.mp hR
  have hME := abs_le.mp hM.2; rw [hAN] at hME
  have hMAbs : |numerical64 m64| ≤ 4 := by
    refine abs_le.mpr ⟨le_trans (neg_nonpos.mpr (q_nn 4)) hMNonneg, ?_⟩
    have h1 := sub_le_iff_le_add.mp hME.2; rw [add_comm] at h1
    exact le_trans h1 (le_trans (add_le_add (le_trans hProdHi
      (mul_le_mul_of_nonneg_left hA (q_div_nn 7 8))) le_rfl)
      q_err_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hNar := narrow_abs_err_le_4 m64 hM.1 hMAbs
  have hNarNonneg : 0 ≤ numerical32 (Conversion.narrow m64) := by
    have hR : (0 : ℝ) ≤ (numerical32 (Conversion.narrow m64) : ℝ) := by
      rw [narrow_roundNearestEven m64 hM.1 hNar.1, ← roundNearestEven_zero Format.binary32]
      exact roundNearestEven_mono Format.binary32 (Rat.cast_nonneg.mpr hMNonneg)
    exact Rat.cast_nonneg.mp hR
  have hMLe : numerical64 m64 ≤ numerical32 act.value := by
    have hMR2 : (numerical64 m64 : ℝ) ≤ (numerical32 act.value : ℝ) := by
      have hQ : numerical64 eg64 * numerical32 act.value ≤ numerical32 act.value :=
        mul_le_of_le_one_left hLo (le_trans hEGHi (q_div_le_nat 7 8 1 (by decide) (by decide)))
      calc (numerical64 m64 : ℝ)
          = roundNearestEven Format.binary64
              ((numerical64 eg64 : ℝ) * (numerical64 (Conversion.widen act.value) : ℝ)) := hMR
        _ = roundNearestEven Format.binary64
              ((numerical64 eg64 : ℝ) * (numerical32 act.value : ℝ)) := by rw [hAN]
        _ ≤ roundNearestEven Format.binary64 (numerical32 act.value : ℝ) :=
            roundNearestEven_mono Format.binary64 (by
              rw [← Rat.cast_mul]; exact (Rat.cast_le (K := ℝ)).mpr hQ)
        _ = (numerical32 act.value : ℝ) := by
            rw [← hAN]; exact roundNearestEven_exact64 _ hAF
    exact (Rat.cast_le (K := ℝ)).mp hMR2
  have hNarHi : numerical32 (Conversion.narrow m64) ≤ aHi := by
    have hR : (numerical32 (Conversion.narrow m64) : ℝ) ≤ (aHi : ℝ) := by
      rw [narrow_roundNearestEven m64 hM.1 hNar.1]
      have hNLe : roundNearestEven Format.binary32 (numerical64 m64 : ℝ) ≤
          (numerical32 act.value : ℝ) := by
        rw [← roundNearestEven_exact32 act.value act.legal.1]
        exact roundNearestEven_mono Format.binary32 (Rat.cast_le.mpr hMLe)
      exact le_trans hNLe (Rat.cast_le.mpr hHi)
    exact (Rat.cast_le (K := ℝ)).mp hR
  rw [project_in_range_eq_4 traceRange traceRange_bounds.1 traceRange_bounds.2 _ hNar.1
    (abs_le.mpr ⟨le_trans (neg_nonpos.mpr (q_nn 4)) hNarNonneg, le_trans hNarHi hA⟩)]
  exact ⟨hNarNonneg, hNarHi⟩

theorem tieWindow_lt_bound :
    (0 : ℚ) < numerical32 Acorn.RealSwiftTd.tieWindow ∧
      numerical32 Acorn.RealSwiftTd.tieWindow < 1 / 524288 :=
  ⟨q_cold_consts.2.2.2.2.2.2.2.2.2.2.1, q_cold_consts.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem b32_sub_tieWindow_sep (x : Binary32) (hx : x.Finite)
    (hLo : (1 / 262144 : ℚ) ≤ numerical32 x) (hHi : numerical32 x ≤ 4) :
    Binary32.zero.less x = true ∧
      Acorn.RealSwiftTd.b32LessOrEqual (x.sub Acorn.RealSwiftTd.tieWindow) x = true ∧
      Acorn.RealSwiftTd.b32LessOrEqual (x.sub Acorn.RealSwiftTd.tieWindow)
        Binary32.zero = false := by
  have hTWF : Acorn.RealSwiftTd.tieWindow.Finite := by decide
  have hTWB := tieWindow_lt_bound
  have hZeroLt : Binary32.zero.less x = true := by
    rw [numerical32_less .zero x binary32_zero_finite hx, binary32_zero_numerical]
    exact decide_eq_true (lt_of_lt_of_le (div_pos zero_lt_one (q_pos 262144 (by decide))) hLo)
  have hSubGe : (1 / 524288 : ℚ) ≤ numerical32 x - numerical32 Acorn.RealSwiftTd.tieWindow := by
    rw [le_sub_iff_add_le]
    exact le_trans (add_le_add le_rfl (le_of_lt hTWB.2))
      (q_small.2.2.2.2.2.2.1.le.trans hLo)
  have hSubF : (x.sub Acorn.RealSwiftTd.tieWindow).Finite := by
    have hB : |numerical32 x - numerical32 Acorn.RealSwiftTd.tieWindow| ≤ 64 :=
      abs_le.mpr ⟨le_trans (neg_nonpos.mpr (q_nn 64)) (le_trans (q_div_nn 1 524288) hSubGe),
        le_trans (sub_le_self _ (le_of_lt hTWB.1)) (le_trans hHi (q_le_nat 4 64 (by decide)))⟩
    have hOp := model_sub_dyadic_local Format.binary32 (decoded32 x)
      (decoded32 Acorn.RealSwiftTd.tieWindow)
      (AgentV2SensitivityFloat.b32_decoded_norm x hx)
      (AgentV2SensitivityFloat.b32_decoded_norm _ hTWF) 6
      (le_trans hB q_cold_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    exact (AgentV2SensitivityFloat.op32_finite_and_val_of_dyadic
      (Float.Model.UnpackedFloat.sub Format.binary32) x Acorn.RealSwiftTd.tieWindow
      (x.sub Acorn.RealSwiftTd.tieWindow) hx hTWF _ hB
      ⟨hOp.1, le_trans hOp.2 q_cold_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ rfl).1
  have hSubR := binary32_sub_roundNearestEven x Acorn.RealSwiftTd.tieWindow hx hTWF hSubF
  have hSubLeX : numerical32 (x.sub Acorn.RealSwiftTd.tieWindow) ≤ numerical32 x := by
    have hR : (numerical32 (x.sub Acorn.RealSwiftTd.tieWindow) : ℝ) ≤ (numerical32 x : ℝ) := by
      have hP : (0 : ℝ) < (numerical32 Acorn.RealSwiftTd.tieWindow : ℝ) :=
        Rat.cast_pos.mpr hTWB.1
      calc (numerical32 (x.sub Acorn.RealSwiftTd.tieWindow) : ℝ)
          = roundNearestEven Format.binary32
              ((numerical32 x : ℝ) - (numerical32 Acorn.RealSwiftTd.tieWindow : ℝ)) := hSubR
        _ ≤ roundNearestEven Format.binary32 (numerical32 x : ℝ) :=
            roundNearestEven_mono Format.binary32 (sub_le_self _ (le_of_lt hP))
        _ = (numerical32 x : ℝ) := roundNearestEven_exact32 x hx
    exact (Rat.cast_le (K := ℝ)).mp hR
  have hSubPos : (0 : ℚ) < numerical32 (x.sub Acorn.RealSwiftTd.tieWindow) := by
    have hR : ((1 / 524288 : ℚ) : ℝ) ≤ (numerical32 (x.sub Acorn.RealSwiftTd.tieWindow) : ℝ) := by
      have hExact : (⟨0x36000000⟩ : Binary32).Finite := by decide
      have hEN : numerical32 (⟨0x36000000⟩ : Binary32) = 1 / 524288 :=
        q_cold_consts.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hSubR, ← hEN, ← roundNearestEven_exact32 ⟨0x36000000⟩ hExact, hEN]
      apply roundNearestEven_mono Format.binary32
      rw [← Rat.cast_sub]; exact (Rat.cast_le (K := ℝ)).mpr hSubGe
    exact lt_of_lt_of_le (div_pos zero_lt_one (q_pos 524288 (by decide)))
      ((Rat.cast_le (K := ℝ)).mp hR)
  refine ⟨hZeroLt, ?_, ?_⟩
  · unfold Acorn.RealSwiftTd.b32LessOrEqual
    rw [Binary32.finite_not_nan _ hSubF, Binary32.finite_not_nan x hx]
    simp only [Bool.not_false, Bool.true_and]
    rw [numerical32_less x _ hx hSubF, decide_eq_false (not_lt.mpr hSubLeX)]; rfl
  · unfold Acorn.RealSwiftTd.b32LessOrEqual
    rw [Binary32.finite_not_nan _ hSubF, Binary32.finite_not_nan .zero binary32_zero_finite]
    simp only [Bool.not_false, Bool.true_and]
    rw [numerical32_less .zero _ binary32_zero_finite hSubF, binary32_zero_numerical,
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
      (div_pos zero_lt_one (q_pos 262144 (by decide)))))
  have hSelf : Acorn.RealSwiftTd.b32LessOrEqual
      (Binary32.zero.sub Acorn.RealSwiftTd.tieWindow) Binary32.zero = true := by decide
  have hFail : Acorn.RealSwiftTd.b32LessOrEqual
      (Binary32.zero.sub Acorn.RealSwiftTd.tieWindow) x = false := by
    have hZSub : Binary32.zero.sub Acorn.RealSwiftTd.tieWindow =
        Acorn.RealSwiftTd.tieWindow.negate := by decide
    rw [hZSub]
    have hNegF : Acorn.RealSwiftTd.tieWindow.negate.Finite := by decide
    have hNegN : -(1 / 524288 : ℚ) < numerical32 Acorn.RealSwiftTd.tieWindow.negate := by
      have hV : numerical32 Acorn.RealSwiftTd.tieWindow.negate =
          -numerical32 Acorn.RealSwiftTd.tieWindow := by
        change (-1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int) =
          -((1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int))
        rw [one_mul, neg_one_mul, neg_mul]
      rw [hV]; exact neg_lt_neg tieWindow_lt_bound.2
    have hLtNeg : numerical32 x < numerical32 Acorn.RealSwiftTd.tieWindow.negate :=
      lt_of_le_of_lt (le_trans hHi (neg_le_neg
        (q_div_le_div 1 524288 1 262144 (by decide) (by decide) (by decide)))) hNegN
    unfold Acorn.RealSwiftTd.b32LessOrEqual
    rw [Binary32.finite_not_nan _ hNegF, Binary32.finite_not_nan x hx]
    simp only [Bool.not_false, Bool.true_and]
    rw [numerical32_less x _ hx hNegF, decide_eq_true hLtNeg]; rfl
  exact ⟨hLt, hSelf, hFail⟩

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
    rcases b32_zero_or_negZero s0 hs0F hs0N with rfl | rfl <;> decide
  have hOptAbs : |numerical32 optVal.value| ≤ 1 := by
    have hSgnAbs : |sgn| = 1 := by
      rcases hSgn with rfl | rfl <;> [exact abs_one; exact (abs_neg 1).trans abs_one]
    have hP : |sgn * numerical32 optVal.value| ≤ 1 :=
      abs_le.mpr ⟨le_trans (neg_nonpos.mpr zero_le_one) (le_trans (q_div_nn 1 65536) hLo), hHi⟩
    rwa [abs_mul, hSgnAbs, one_mul] at hP
  have hWF : execOptionBonusWeight64.Finite := by decide
  have hWN : numerical64 execOptionBonusWeight64 = 1 / 2 :=
    q_cold_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hOF := Conversion.widen_finite _ optVal.legal.1
  have hON := numerical_widen_exact _ optVal.legal.1
  have hM := b64_mul_err_8 _ _ hWF hOF
    (by rw [hWN, abs_of_nonneg q_small.2.2.2.1]
        exact q_div_le_nat 1 2 8 (by decide) (by decide))
    (by rw [hON]; exact le_trans hOptAbs (q_le_nat 1 8 (by decide)))
  have hME := hM.2; rw [hWN, hON] at hME
  have hMAbs : |numerical64 (execOptionBonusWeight64.mul (Conversion.widen optVal.value))| ≤ 4 := by
    have hHalf : |(1 / 2 : ℚ) * numerical32 optVal.value| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg q_small.2.2.2.1]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hOptAbs q_small.2.2.2.1
    exact le_trans (q_abs_le_of_sub hME hHalf)
      (le_trans (add_le_add (q_div_le_nat 1 2 1 (by decide) (by decide))
        (q_div_le_nat 1 68719476736 1 (by decide) (by decide)))
        (le_trans q_small.1.le (q_le_nat 2 4 (by decide))))
  have hNar := narrow_abs_err_le_4 _ hM.1 hMAbs
  have hTotErr : |numerical32 bonus - (1 / 2) * numerical32 optVal.value| ≤
      1 / 68719476736 + 1 / 4194304 := by
    rw [add_comm]; exact q_tri2 hNar.2 hME
  have hSgnErr : |sgn * numerical32 bonus - (1 / 2) * (sgn * numerical32 optVal.value)| ≤
      1 / 68719476736 + 1 / 4194304 := by
    have hEq : sgn * numerical32 bonus - (1 / 2) * (sgn * numerical32 optVal.value) =
        sgn * (numerical32 bonus - (1 / 2) * numerical32 optVal.value) := by
      rw [mul_sub, mul_left_comm]
    rw [hEq, abs_mul]
    have hSgnAbs : |sgn| = 1 := by
      rcases hSgn with rfl | rfl <;> [exact abs_one; exact (abs_neg 1).trans abs_one]
    rw [hSgnAbs, one_mul]; exact hTotErr
  have hSE := abs_le.mp hSgnErr
  have hBonusB : (1 / 262144 : ℚ) ≤ sgn * numerical32 bonus ∧ sgn * numerical32 bonus ≤ 2 := by
    refine ⟨?_, ?_⟩
    · have h1 := sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp hSE.1)
      exact le_trans q_err_consts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hLo q_small.2.2.2.1) _) h1)
    · have h1 := sub_le_iff_le_add.mp hSE.2; rw [add_comm] at h1
      have h2 := le_trans h1 (add_le_add
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hHi q_small.2.2.2.1)
        q_err_consts.2.2.2.2.2.2.1)
      exact le_trans h2 q_small.2.2.2.2.2.2.2.2.2.2
  have hBonusAbs : |numerical32 bonus| ≤ 2 := by
    have hSgnAbs : |sgn| = 1 := by
      rcases hSgn with rfl | rfl <;> [exact abs_one; exact (abs_neg 1).trans abs_one]
    have hP : |sgn * numerical32 bonus| ≤ 2 :=
      abs_le.mpr ⟨le_trans (neg_nonpos.mpr (q_nn 2)) (le_trans (q_div_nn 1 262144) hBonusB.1),
        hBonusB.2⟩
    rwa [abs_mul, hSgnAbs, one_mul] at hP
  have hAddF := b64_add_err_8 binary64Zero (Conversion.widen bonus) b64Zero_fin
    (Conversion.widen_finite _ hNar.1) (by rw [b64Zero_num, abs_zero]; exact q_nn 8)
    (by rw [numerical_widen_exact _ hNar.1]; exact le_trans hBonusAbs (q_le_nat 2 8 (by decide)))
  have hAddR := binary64_add_roundNearestEven binary64Zero (Conversion.widen bonus) b64Zero_fin
    (Conversion.widen_finite _ hNar.1) hAddF.1
  rw [b64Zero_num, Rat.cast_zero, zero_add,
    roundNearestEven_exact64 _ (Conversion.widen_finite _ hNar.1)] at hAddR
  have hAddN : numerical64 (binary64Zero.add (Conversion.widen bonus)) = numerical32 bonus :=
    ((Rat.cast_inj (α := ℝ)).mp hAddR).trans (numerical_widen_exact _ hNar.1)
  have hBlendEq : blend4 = Conversion.narrow (binary64Zero.add (Conversion.widen bonus)) := by
    dsimp only [blend4]; rw [hBase0]
  have hBF : blend4.Finite := by
    rw [hBlendEq]
    exact (narrow_abs_err_le_4 _ hAddF.1
      (by rw [hAddN]; exact le_trans hBonusAbs (q_le_nat 2 4 (by decide)))).1
  have hBR := narrow_roundNearestEven _ hAddF.1 (hBlendEq ▸ hBF)
  rw [hAddN, roundNearestEven_exact32 bonus hNar.1] at hBR
  have hBN : numerical32 blend4 = numerical32 bonus := by
    rw [hBlendEq]; exact (Rat.cast_inj (α := ℝ)).mp hBR
  exact ⟨hBF, by rw [hBN]; exact hBonusB.1, by rw [hBN]; exact hBonusB.2⟩

end AcornVerif.V2.AgentV2SensitivityColdFloat
