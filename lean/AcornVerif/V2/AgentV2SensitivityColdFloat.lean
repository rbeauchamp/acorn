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

theorem b64_zero_or_negZero (x : Binary64) (hF : x.Finite) (h0 : numerical64 x = 0) :
    x = binary64Zero ∨ x = ⟨0x8000000000000000⟩ := by
  have hZ0 : binary64Zero.Finite := by decide
  have hZN : numerical64 binary64Zero = 0 := by decide
  have hLe := (numerical64_order x binary64Zero hF hZ0).mp (by rw [h0, hZN])
  have hGe := (numerical64_order binary64Zero x hZ0 hF).mp (by rw [h0, hZN])
  have hZK : binary64Zero.key = 0 := by decide
  have hK : x.key = 0 := by omega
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
  have hZ : Binary32.zero.Finite := by decide
  have hLe := (numerical32_order x .zero hF hZ).mp (by rw [h0, binary32_zero_numerical])
  have hGe := (numerical32_order .zero x hZ hF).mp (by rw [h0, binary32_zero_numerical])
  have hZK : Binary32.zero.key = 0 := by decide
  have hK : x.key = 0 := by omega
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
  have hF := (binary64_mul_finite_error x y hx hy (by rw [hx0, zero_mul, abs_zero]; norm_num)).1
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
  exact ⟨hF, (Rat.cast_eq_zero (α := ℝ)).mp hR⟩

theorem b64_mul_zero_r (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical64 y = 0) : (x.mul y).Finite ∧ numerical64 (x.mul y) = 0 := by
  have hF := (binary64_mul_finite_error x y hx hy (by rw [hy0, mul_zero, abs_zero]; norm_num)).1
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hR
  exact ⟨hF, (Rat.cast_eq_zero (α := ℝ)).mp hR⟩

theorem b64_add_zero_zero (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) (hy0 : numerical64 y = 0) :
    (x.add y).Finite ∧ numerical64 (x.add y) = 0 := by
  rcases b64_zero_or_negZero x hx hx0 with rfl | rfl <;>
    rcases b64_zero_or_negZero y hy hy0 with rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem b32_mul_zero_l (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical32 x = 0) : (x.mul y).Finite ∧ numerical32 (x.mul y) = 0 := by
  have hF := AcornVerif.V2.AgentV2SensitivityFloat.b32_mul_finite_of_abs_le x y hx hy
    (by rw [hx0, zero_mul, abs_zero]; norm_num)
  have hR := binary32_mul_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
  exact ⟨hF, (Rat.cast_eq_zero (α := ℝ)).mp hR⟩

theorem b32_mul_zero_r (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical32 y = 0) : (x.mul y).Finite ∧ numerical32 (x.mul y) = 0 := by
  have hF := AcornVerif.V2.AgentV2SensitivityFloat.b32_mul_finite_of_abs_le x y hx hy
    (by rw [hy0, mul_zero, abs_zero]; norm_num)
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
  have hW0 : Conversion.widen zeroLatent.value = binary64Zero := by decide
  have hZ0 : binary64Zero.Finite := by decide
  have hZN : numerical64 binary64Zero = 0 := by decide
  have hAdd0 : binary64Zero.add binary64Zero = binary64Zero := by decide
  have hAddN0 : binary64Zero.add ⟨0x8000000000000000⟩ = binary64Zero := by decide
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
      rw [hZ, hW0]
      have hM := b64_mul_zero_r (Conversion.widen (w.get idx).value) binary64Zero
        (Conversion.widen_finite _ (w.get idx).legal.1) hZ0 hZN
      rcases b64_zero_or_negZero _ hM.1 hM.2 with hEq | hEq
      · rw [hEq, hAdd0]; exact ih
      · rw [hEq, hAddN0]; exact ih
  exact hFold (List.finRange d)

theorem dotProductWide_anyWeights_zeroCoords {d : Nat} (w : Vector ModelWeight d) (z : LatentVec d)
    (hZ0 : ∀ i : Fin d, numerical32 (z.get i).value = 0) :
    (dotProductWideCosted w z).val = binary64Zero := by
  rw [dotProductWideCosted_val_eq]
  have hAdd0 : binary64Zero.add binary64Zero = binary64Zero := by decide
  have hAddN0 : binary64Zero.add ⟨0x8000000000000000⟩ = binary64Zero := by decide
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
      · rw [hEq, hAdd0]; exact ih
      · rw [hEq, hAddN0]; exact ih
  exact hFold (List.finRange d)

theorem dotProductWide_zeroWeights_anyLatent {d : Nat} (w : Vector ModelWeight d)
    (hW0 : ∀ i : Fin d, numerical32 (w.get i).value = 0) (z : LatentVec d) :
    (dotProductWideCosted w z).val = binary64Zero := by
  rw [dotProductWideCosted_val_eq]
  have hAdd0 : binary64Zero.add binary64Zero = binary64Zero := by decide
  have hAddN0 : binary64Zero.add ⟨0x8000000000000000⟩ = binary64Zero := by decide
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
      · rw [hEq, hAdd0]; exact ih
      · rw [hEq, hAddN0]; exact ih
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
  have hWLo : numerical32 weightRange.lower = -16 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = -16; norm_num
  have hWHi : numerical32 weightRange.upper = 16 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = 16; norm_num
  have hBLo : -16 ≤ numerical32 head.bias.value := by
    have h := (numerical32_order _ _ weightRange.lowerFinite hBF).mpr head.bias.legal.2.1
    rwa [hWLo] at h
  have hBHi : numerical32 head.bias.value ≤ 16 := by
    have h := (numerical32_order _ _ hBF weightRange.upperFinite).mpr head.bias.legal.2.2
    rwa [hWHi] at h
  have hWF := Conversion.widen_finite head.bias.value hBF
  have hWN := numerical_widen_exact head.bias.value hBF
  have hZF : binary64Zero.Finite := by decide
  have hZN : numerical64 binary64Zero = 0 := by decide
  have hAddF := (binary64_add_finite_error binary64Zero (Conversion.widen head.bias.value) hZF hWF
    (by rw [hZN, zero_add, hWN]; exact le_trans (abs_le.mpr ⟨hBLo, hBHi⟩) (by norm_num))).1
  have hAddR := binary64_add_roundNearestEven binary64Zero (Conversion.widen head.bias.value)
    hZF hWF hAddF
  rw [hZN, Rat.cast_zero, zero_add, roundNearestEven_exact64 _ hWF] at hAddR
  have hAddN : numerical64 (binary64Zero.add (Conversion.widen head.bias.value)) =
      numerical32 head.bias.value :=
    ((Rat.cast_inj (α := ℝ)).mp hAddR).trans hWN
  have hNarF : (Conversion.narrow (binary64Zero.add
      (Conversion.widen head.bias.value))).Finite := by
    apply narrow_finite_of_abs_lt _ hAddF
    have hB : |numerical64 (binary64Zero.add (Conversion.widen head.bias.value))| ≤ 16 := by
      rw [hAddN]; exact abs_le.mpr ⟨hBLo, hBHi⟩
    have hR : |(numerical64 (binary64Zero.add (Conversion.widen head.bias.value)) : ℝ)| ≤ 16 := by
      rw [← Rat.cast_abs]; exact_mod_cast hB
    have hLim : (16 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Nat) := by norm_num
    exact lt_of_le_of_lt hR hLim
  have hNarR := narrow_roundNearestEven _ hAddF hNarF
  rw [hAddN, roundNearestEven_exact32 head.bias.value hBF] at hNarR
  have hNarN : numerical32 (Conversion.narrow
      (binary64Zero.add (Conversion.widen head.bias.value))) = numerical32 head.bias.value :=
    (Rat.cast_inj (α := ℝ)).mp hNarR
  have hVLo : numerical32 valueRange.lower = -64 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = -64; norm_num
  have hVHi : numerical32 valueRange.upper = 64 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = 64; norm_num
  change numerical32 (valueRange.saturate _) = _
  rw [Interval32.saturate, Binary32.saturate_eq_less, Binary32.finite_not_nan _ hNarF,
    Bool.false_or]
  have hNotL : (Conversion.narrow (binary64Zero.add
      (Conversion.widen head.bias.value))).less valueRange.lower = false := by
    rw [numerical32_less _ _ hNarF valueRange.lowerFinite, hNarN, hVLo, decide_eq_false_iff_not]
    linarith only [hBLo]
  have hNotU : valueRange.upper.less (Conversion.narrow (binary64Zero.add
      (Conversion.widen head.bias.value))) = false := by
    rw [numerical32_less _ _ valueRange.upperFinite hNarF, hNarN, hVHi, decide_eq_false_iff_not]
    linarith only [hBHi]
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
    (by decide) (by decide)
  have hR0 := b64_mul_zero_l binary64Zero (Conversion.widen (slice.rankOut.get j).value)
    (by decide) (Conversion.widen_finite _ (slice.rankOut.get j).legal.1) (by decide)
  have hAdd1 := b64_add_zero_zero _ _ hD0.1 hR0.1 hD0.2 hR0.2
  have hBZ := b32_zero_or_negZero _ (slice.bias.get j).legal.1 (hB0 j)
  set pre64 := (((Conversion.widen (slice.diagWeights.get j).value).mul
    (Conversion.widen Binary32.zero)).add
    (binary64Zero.mul (Conversion.widen (slice.rankOut.get j).value))).add
    (Conversion.widen (slice.bias.get j).value)
  have hPre : Conversion.narrow pre64 = Binary32.zero ∨
      Conversion.narrow pre64 = Binary32.zero.negate := by
    dsimp only [pre64]
    rcases b64_zero_or_negZero _ hAdd1.1 hAdd1.2 with hA | hA <;>
      rcases hBZ with hB | hB <;> rw [hA, hB]
    · left; decide
    · left; decide
    · left; decide
    · right; decide
  have hTanh : Portable.tanh (Conversion.narrow pre64) = Binary32.zero := by
    rcases hPre with hP | hP <;> rw [hP] <;> decide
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
    (by decide) (by decide)
  have hPre := b64_add_zero_zero _ (Conversion.widen (slice.outcomeBias.get j).value) hD0.1
    (Conversion.widen_finite _ (slice.outcomeBias.get j).legal.1) hD0.2
    (by rw [numerical_widen_exact _ (slice.outcomeBias.get j).legal.1]; exact hB0 j)
  have hTanh : Portable.tanh (Conversion.narrow
      (((Conversion.widen (slice.outcomeDiag.get j).value).mul (Conversion.widen Binary32.zero)).add
        (Conversion.widen (slice.outcomeBias.get j).value))) = Binary32.zero := by
    rcases b64_zero_or_negZero _ hPre.1 hPre.2 with hP | hP <;> rw [hP]
    · have hN : Conversion.narrow binary64Zero = Binary32.zero := by decide
      rw [hN]; decide
    · have hN : Conversion.narrow ⟨0x8000000000000000⟩ = Binary32.zero.negate := by decide
      rw [hN]; decide
  dsimp only
  rw [hTanh]
  set gt := (slice.predictGammaTauCosted gamma (Vector.replicate d zeroLatent)).val.toStrictDiscount
  set sc64 := (Conversion.widen gt.value).mul (Conversion.widen Binary32.zero)
  have hSc := b64_mul_zero_r (Conversion.widen gt.value) (Conversion.widen Binary32.zero)
    (Conversion.widen_finite _ gt.legal.1) (by decide) (by decide)
  have hNar : (Conversion.narrow sc64).Finite ∧ numerical32 (Conversion.narrow sc64) = 0 := by
    rcases b64_zero_or_negZero sc64 hSc.1 hSc.2 with hS | hS <;> rw [hS] <;>
      exact ⟨by decide, by decide⟩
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
    have hR : |(numerical64 y : ℝ)| ≤ 4 := by rw [← Rat.cast_abs]; exact_mod_cast hB
    have hLim : (4 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Nat) := by norm_num
    exact lt_of_le_of_lt hR hLim
  have hNarR := narrow_roundNearestEven y hy hNarF
  have hU : ulp Format.binary32 (numerical64 y : ℝ) ≤ (2 : ℝ) ^ (-21 : Int) := by
    rw [← ulp_abs]
    have h4 : |(numerical64 y : ℝ)| ≤ (2 : ℝ) ^ (2 : Int) := by
      have hC : ((4 : ℚ) : ℝ) = (2 : ℝ) ^ (2 : Int) := by norm_num
      rw [← hC, ← Rat.cast_abs]; exact (Rat.cast_le (K := ℝ)).mpr hB
    have hU4 : ulp Format.binary32 ((2 : ℝ) ^ (2 : Int)) ≤ (2 : ℝ) ^ (-21 : Int) := by
      rw [ulp_zpow]
      have hExp : Format.binary32.targetExponent (2 + 1) = -21 := by decide
      rw [hExp]
    exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) h4) hU4
  have hErrR : |(numerical32 (Conversion.narrow y) : ℝ) - (numerical64 y : ℝ)| ≤
      (1 / 4194304 : ℝ) := by
    rw [hNarR]
    have hH := le_trans (roundNearestEven_half_ulp Format.binary32 (numerical64 y : ℝ))
      (div_le_div_of_nonneg_right hU (by norm_num))
    have hEq : (2 : ℝ) ^ (-21 : Int) / 2 = (1 / 4194304 : ℝ) := by norm_num
    linarith only [hH, hEq]
  exact ⟨hNarF, (Rat.cast_le (K := ℝ)).mp (by
    rw [Rat.cast_abs, Rat.cast_sub]; push_cast; exact hErrR)⟩

theorem project_in_range_eq_4 (range : Interval32)
    (hLoR : numerical32 range.lower ≤ -4) (hHiR : 4 ≤ numerical32 range.upper)
    (x : Binary32) (hx : x.Finite) (hB : |numerical32 x| ≤ 4) :
    numerical32 (Bounded32.project range x).value = numerical32 x := by
  have hAbs := abs_le.mp hB
  change numerical32 (range.saturate x) = numerical32 x
  rw [Interval32.saturate, Binary32.saturate_eq_less, Binary32.finite_not_nan x hx, Bool.false_or]
  have hNotL : x.less range.lower = false := by
    rw [numerical32_less x range.lower hx range.lowerFinite, decide_eq_false_iff_not]
    linarith only [hAbs.1, hLoR]
  have hNotU : range.upper.less x = false := by
    rw [numerical32_less range.upper x range.upperFinite hx, decide_eq_false_iff_not]
    linarith only [hAbs.2, hHiR]
  rw [hNotL, hNotU]; simp only [Bool.false_eq_true, ↓reduceIte]

theorem weightRange_bounds :
    numerical32 weightRange.lower ≤ -4 ∧ 4 ≤ numerical32 weightRange.upper := by
  have hL : numerical32 weightRange.lower = -16 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = -16; norm_num
  have hU : numerical32 weightRange.upper = 16 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = 16; norm_num
  exact ⟨by linarith only [hL], by linarith only [hU]⟩

theorem rewardRange_bounds :
    numerical32 rewardRange.lower ≤ -4 ∧ 4 ≤ numerical32 rewardRange.upper := by
  have hL : numerical32 rewardRange.lower = -64 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = -64; norm_num
  have hU : numerical32 rewardRange.upper = 64 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = 64; norm_num
  exact ⟨by linarith only [hL], by linarith only [hU]⟩

theorem traceRange_bounds :
    numerical32 traceRange.lower ≤ -4 ∧ 4 ≤ numerical32 traceRange.upper := rewardRange_bounds

theorem b64_mul_err_8 (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hxb : |numerical64 x| ≤ 8) (hyb : |numerical64 y| ≤ 8) :
    (x.mul y).Finite ∧
      |numerical64 (x.mul y) - numerical64 x * numerical64 y| ≤ 1 / 68719476736 := by
  have h := binary64_mul_finite_error x y hx hy (by
    rw [abs_mul]
    have hM := mul_le_mul hxb hyb (abs_nonneg _) (by norm_num)
    linarith only [hM])
  exact ⟨h.1, le_trans h.2 (by norm_num)⟩

theorem b64_add_err_8 (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hxb : |numerical64 x| ≤ 8) (hyb : |numerical64 y| ≤ 8) :
    (x.add y).Finite ∧
      |numerical64 (x.add y) - (numerical64 x + numerical64 y)| ≤ 1 / 68719476736 := by
  have h := binary64_add_finite_error x y hx hy (by
    have hT := abs_add_le (numerical64 x) (numerical64 y)
    linarith only [hT, hxb, hyb])
  exact ⟨h.1, le_trans h.2 (by norm_num)⟩

theorem b64_sub_err_8 (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hxb : |numerical64 x| ≤ 8) (hyb : |numerical64 y| ≤ 8) :
    (x.sub y).Finite ∧
      |numerical64 (x.sub y) - (numerical64 x - numerical64 y)| ≤ 1 / 68719476736 := by
  have h := binary64_sub_finite_error x y hx hy (by
    have hT := abs_sub (numerical64 x) (numerical64 y)
    linarith only [hT, hxb, hyb])
  exact ⟨h.1, le_trans h.2 (by norm_num)⟩

theorem defaultPlannerStepSize_bounds :
    (9 / 1024 : ℚ) ≤ numerical32 defaultPlannerStepSize.value ∧
      numerical32 defaultPlannerStepSize.value ≤ 11 / 1024 := by
  have hV : numerical32 defaultPlannerStepSize.value =
      (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-30 : Int) := rfl
  rw [hV]; constructor <;> norm_num

theorem defaultPlannerGamma_bounds :
    (62 / 64 : ℚ) ≤ numerical32 defaultPlannerGamma.value ∧
      numerical32 defaultPlannerGamma.value ≤ 127 / 128 := by
  have hV : numerical32 defaultPlannerGamma.value =
      (1 : ℚ) * 16646144 * (2 : ℚ) ^ (-24 : Int) := rfl
  rw [hV]; constructor <;> norm_num

theorem defaultPlannerLambda_bounds :
    (3 / 4 : ℚ) ≤ numerical32 defaultPlannerLambda.value ∧
      numerical32 defaultPlannerLambda.value ≤ 7 / 8 := by
  have hV : numerical32 defaultPlannerLambda.value =
      (1 : ℚ) * 13421773 * (2 : ℚ) ^ (-24 : Int) := rfl
  rw [hV]; constructor <;> norm_num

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
  have hAAbs : |numerical64 (Conversion.widen defaultPlannerStepSize.value)| ≤ 8 := by
    rw [hAN, abs_of_nonneg (by linarith only [hAB.1])]; linarith only [hAB.2]
  have hMul := b64_mul_err_8 _ err64 hAF hErrF hAAbs (le_trans hErrB (by norm_num))
  have hProdB : |numerical32 defaultPlannerStepSize.value * numerical64 err64| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hAB.1])]
    have hM := mul_le_mul hAB.2 hErrB (abs_nonneg _) (by norm_num); linarith only [hM]
  have hMulAbs : |numerical64 ((Conversion.widen defaultPlannerStepSize.value).mul err64)| ≤
      3 / 2 := by
    have hT := abs_sub_abs_le_abs_sub
      (numerical64 ((Conversion.widen defaultPlannerStepSize.value).mul err64))
      (numerical32 defaultPlannerStepSize.value * numerical64 err64)
    have hE := hMul.2; rw [hAN] at hE; linarith only [hT, hE, hProdB]
  have hAdd := b64_add_err_8 (Conversion.widen bias.value) _ hBF hMul.1
    (by rw [hBN]; linarith only [hBiasB]) (le_trans hMulAbs (by norm_num))
  set add64 := (Conversion.widen bias.value).add
    ((Conversion.widen defaultPlannerStepSize.value).mul err64)
  have hNextAbs : |numerical64 add64| ≤ 4 := by
    have hT := abs_sub_abs_le_abs_sub (numerical64 add64)
      (numerical32 bias.value +
        numerical64 ((Conversion.widen defaultPlannerStepSize.value).mul err64))
    have hA := abs_add_le (numerical32 bias.value)
      (numerical64 ((Conversion.widen defaultPlannerStepSize.value).mul err64))
    have hE := hAdd.2; rw [hBN] at hE; linarith only [hT, hA, hE, hBiasB, hMulAbs]
  have hNar := narrow_abs_err_le_4 add64 hAdd.1 hNextAbs
  have hE1 := abs_le.mp hAdd.2; have hE2 := abs_le.mp hMul.2; have hE3 := abs_le.mp hNar.2
  rw [hBN] at hE1; rw [hAN] at hE2
  have hTot : |numerical32 (Conversion.narrow add64) -
      (numerical32 bias.value +
        numerical32 defaultPlannerStepSize.value * numerical64 err64)| ≤ 1 / 2097152 := by
    rw [abs_le]; constructor <;> linarith only [hE1.1, hE1.2, hE2.1, hE2.2, hE3.1, hE3.2]
  have hNarAbs : |numerical32 (Conversion.narrow add64)| ≤ 4 := by
    have hA := abs_add_le (numerical32 bias.value)
      (numerical32 defaultPlannerStepSize.value * numerical64 err64)
    have hT := abs_sub_abs_le_abs_sub (numerical32 (Conversion.narrow add64))
      (numerical32 bias.value + numerical32 defaultPlannerStepSize.value * numerical64 err64)
    linarith only [hT, hTot, hA, hBiasB, hProdB]
  rw [project_in_range_eq_4 weightRange weightRange_bounds.1 weightRange_bounds.2 _ hNar.1 hNarAbs]
  exact hTot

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
  have hAAbs : |numerical64 (Conversion.widen defaultPlannerStepSize.value)| ≤ 8 := by
    rw [hAN, abs_of_nonneg (by linarith only [hAB.1])]; linarith only [hAB.2]
  have hM1 := b64_mul_err_8 _ err64 hAF hErrF hAAbs (le_trans hErrB (by norm_num))
  have hP1B : |numerical32 defaultPlannerStepSize.value * numerical64 err64| ≤ 1 / 16 := by
    rw [abs_mul, abs_of_nonneg (by linarith only [hAB.1])]
    have hM := mul_le_mul hAB.2 hErrB (abs_nonneg _) (by norm_num); linarith only [hM]
  have hM1Abs : |numerical64 ((Conversion.widen defaultPlannerStepSize.value).mul err64)| ≤ 1 := by
    have hT := abs_sub_abs_le_abs_sub
      (numerical64 ((Conversion.widen defaultPlannerStepSize.value).mul err64))
      (numerical32 defaultPlannerStepSize.value * numerical64 err64)
    have hE := hM1.2; rw [hAN] at hE; linarith only [hT, hE, hP1B]
  have hDAbs : |numerical64 (Conversion.widen dir)| ≤ 8 := by
    rw [hDN, abs_of_nonneg hDir0]; linarith only [hDirB]
  have hM2 := b64_mul_err_8 _ (Conversion.widen dir) hM1.1 hDF
    (le_trans hM1Abs (by norm_num)) hDAbs
  have hM2Err : |numerical64 (((Conversion.widen defaultPlannerStepSize.value).mul err64).mul
      (Conversion.widen dir)) -
      numerical32 defaultPlannerStepSize.value * numerical64 err64 * numerical32 dir| ≤
      5 / 68719476736 := by
    have hE1 := abs_le.mp hM1.2; have hE2 := abs_le.mp hM2.2
    rw [hAN] at hE1; rw [hDN] at hE2
    have hD1 := mul_le_mul_of_nonneg_right hE1.1 hDir0
    have hD2 := mul_le_mul_of_nonneg_right hE1.2 hDir0
    rw [abs_le]; constructor <;> nlinarith only [hE2.1, hE2.2, hD1, hD2, hDir0, hDirB]
  have hProdB : |numerical32 defaultPlannerStepSize.value * numerical64 err64 * numerical32 dir| ≤
      1 / 4 := by
    rw [abs_mul, abs_of_nonneg hDir0]
    have hM := mul_le_mul hP1B hDirB hDir0 (by norm_num); linarith only [hM]
  have hM2Abs : |numerical64 (((Conversion.widen defaultPlannerStepSize.value).mul err64).mul
      (Conversion.widen dir))| ≤ 1 := by
    have hT := abs_sub_abs_le_abs_sub
      (numerical64 (((Conversion.widen defaultPlannerStepSize.value).mul err64).mul
        (Conversion.widen dir)))
      (numerical32 defaultPlannerStepSize.value * numerical64 err64 * numerical32 dir)
    linarith only [hT, hM2Err, hProdB]
  have hAdd := b64_add_err_8 (Conversion.widen wt.value) _ hWF hM2.1
    (by rw [hWN]; linarith only [hWtB]) (le_trans hM2Abs (by norm_num))
  have hNextAbs : |numerical64 ((Conversion.widen wt.value).add
      (((Conversion.widen defaultPlannerStepSize.value).mul err64).mul (Conversion.widen dir)))| ≤
      4 := by
    have hT := abs_sub_abs_le_abs_sub
      (numerical64 ((Conversion.widen wt.value).add
        (((Conversion.widen defaultPlannerStepSize.value).mul err64).mul (Conversion.widen dir))))
      (numerical32 wt.value +
        numerical64 (((Conversion.widen defaultPlannerStepSize.value).mul err64).mul
          (Conversion.widen dir)))
    have hA := abs_add_le (numerical32 wt.value)
      (numerical64 (((Conversion.widen defaultPlannerStepSize.value).mul err64).mul
        (Conversion.widen dir)))
    have hE := hAdd.2; rw [hWN] at hE; linarith only [hT, hA, hE, hWtB, hM2Abs]
  set next64 := (Conversion.widen wt.value).add
    (((Conversion.widen defaultPlannerStepSize.value).mul err64).mul (Conversion.widen dir))
  have hNar := narrow_abs_err_le_4 next64 hAdd.1 hNextAbs
  have hTot : |numerical32 (Conversion.narrow next64) -
      (numerical32 wt.value +
        numerical32 defaultPlannerStepSize.value * numerical64 err64 * numerical32 dir)| ≤
      1 / 2097152 := by
    have hE1 := abs_le.mp hAdd.2; have hE2 := abs_le.mp hM2Err; have hE3 := abs_le.mp hNar.2
    rw [hWN] at hE1
    rw [abs_le]; constructor <;> linarith only [hE1.1, hE1.2, hE2.1, hE2.2, hE3.1, hE3.2]
  have hNarAbs : |numerical32 (Conversion.narrow next64)| ≤ 4 := by
    have hT := abs_sub_abs_le_abs_sub (numerical32 (Conversion.narrow next64))
      (numerical32 wt.value +
        numerical32 defaultPlannerStepSize.value * numerical64 err64 * numerical32 dir)
    have hA := abs_add_le (numerical32 wt.value)
      (numerical32 defaultPlannerStepSize.value * numerical64 err64 * numerical32 dir)
    linarith only [hT, hTot, hA, hWtB, hProdB]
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
    rw [abs_mul]; have hM := mul_le_mul hS1 hErrB (abs_nonneg _) (by norm_num); linarith only [hM])
  have hZ0 : Conversion.widen Binary32.zero = binary64Zero := by decide
  rw [hZ0]
  have hM2 := b64_mul_zero_r _ binary64Zero hM1.1 (by decide) (by decide)
  have hW0 : numerical64 (Conversion.widen wt.value) = 0 := by
    rw [numerical_widen_exact _ wt.legal.1, hWt0]
  have hAdd := b64_add_zero_zero _ _ (Conversion.widen_finite _ wt.legal.1) hM2.1 hW0 hM2.2
  rcases b64_zero_or_negZero _ hAdd.1 hAdd.2 with hEq | hEq
  · rw [hEq]; decide
  · rw [hEq]; decide

theorem magnitudeEq_zero_false_of_pos (x : Binary32) (hx : x.Finite)
    (hPos : 0 < numerical32 x) : x.magnitudeEq 0 = false := by
  rw [Binary32.magnitudeEq_exact]; simp only [UInt32.toNat_zero, beq_eq_false_iff_ne]
  intro hMag0
  have hK : x.key = 0 := by rw [Binary32.key_eq_negative, hMag0]; split <;> rfl
  have hLe := (numerical32_order x .zero hx (by decide)).mpr (by rw [hK]; decide)
  rw [binary32_zero_numerical] at hLe; linarith only [hPos, hLe]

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
  have hW1 : Conversion.widen oneUnit.value = binary64One := by decide
  have hW0 : Conversion.widen zeroUnit.value = binary64Zero := by decide
  have hZ0F : binary64Zero.Finite := by decide
  have hZ0N : numerical64 binary64Zero = 0 := by decide
  have hOneF : binary64One.Finite := by decide
  have hOneN : numerical64 binary64One = 1 := by
    change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1; norm_num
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
        have hM := binary64_mul_finite_error binary64One _ hOneF hR0F
          (by rw [hOneN, one_mul, hR0N]; exact le_trans hB0 (by norm_num))
        have hMR := binary64_mul_roundNearestEven binary64One _ hOneF hR0F hM.1
        rw [hOneN, Rat.cast_one, one_mul, roundNearestEven_exact64 _ hR0F] at hMR
        have hMN : numerical64 (binary64One.mul (Conversion.widen (read ⟨0, hAct⟩))) =
            numerical32 (read ⟨0, hAct⟩) := ((Rat.cast_inj (α := ℝ)).mp hMR).trans hR0N
        have hA := binary64_add_finite_error acc _ hAF hM.1
          (by rw [hAcc0, zero_add, hMN]; exact le_trans hB0 (by norm_num))
        have hAR := binary64_add_roundNearestEven acc _ hAF hM.1 hA.1
        rw [hAcc0, Rat.cast_zero, zero_add, roundNearestEven_exact64 _ hM.1] at hAR
        have hAN : numerical64 (acc.add _) = numerical32 (read ⟨0, hAct⟩) :=
          ((Rat.cast_inj (α := ℝ)).mp hAR).trans hMN
        exact ih _ hN.2 hA.1 (Or.inr ⟨hN.1, hAN⟩)
      · rw [hPNe hd h0, hW0]
        have hM := b64_mul_zero_l binary64Zero (Conversion.widen (read hd)) hZ0F
          (Conversion.widen_finite _ (hRF hd)) hZ0N
        have hAccB : |numerical64 acc| ≤ 16 := by
          rcases hSt with ⟨_, h0⟩ | ⟨_, hEq⟩
          · rw [h0, abs_zero]; norm_num
          · rw [hEq]; exact hB0
        have hA := binary64_add_finite_error acc _ hAF hM.1
          (by rw [hM.2, add_zero]; exact le_trans hAccB (by norm_num))
        have hAR := binary64_add_roundNearestEven acc _ hAF hM.1 hA.1
        rw [hM.2, Rat.cast_zero, add_zero, roundNearestEven_exact64 acc hAF] at hAR
        have hAN : numerical64 (acc.add _) = numerical64 acc := (Rat.cast_inj (α := ℝ)).mp hAR
        rcases hSt with ⟨hMem, hAcc0⟩ | ⟨hNot, hEq⟩
        · have hInTl : ⟨0, hAct⟩ ∈ tl :=
            (List.mem_cons.mp hMem).resolve_left (fun h => h0 (congrArg Fin.val h.symm))
          exact ih _ hN.2 hA.1 (Or.inl ⟨hInTl, hAN.trans hAcc0⟩)
        · exact ih _ hN.2 hA.1
            (Or.inr ⟨fun hm => hNot (List.mem_cons_of_mem _ hm), hAN.trans hEq⟩)
  exact hF (List.finRange actionCount) binary64Zero (List.nodup_finRange _) hZ0F
    (Or.inl ⟨List.mem_finRange _, hZ0N⟩)

theorem policySum_maskOnly0 {actionCount : Nat} (hAct : 0 < actionCount)
    (policyProbs : Vector UnitProb actionCount) (hP0 : policyProbs.get ⟨0, hAct⟩ = oneUnit)
    (hPNe : ∀ a : Fin actionCount, a.val ≠ 0 → policyProbs.get a = zeroUnit) :
    (policySumCosted policyProbs).val = binary64One := by
  have hW1 : Conversion.widen oneUnit.value = binary64One := by decide
  have hW0 : Conversion.widen zeroUnit.value = binary64Zero := by decide
  have hAdd01 : binary64Zero.add binary64One = binary64One := by decide
  have hAdd10 : binary64One.add binary64Zero = binary64One := by decide
  have hAdd00 : binary64Zero.add binary64Zero = binary64Zero := by decide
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
        · rw [hAdd00]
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
    have hWL : numerical32 weightRange.lower = -16 := by
      change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = -16; norm_num
    have hWU : numerical32 weightRange.upper = 16 := by
      change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = 16; norm_num
    exact abs_le.mpr ⟨by linarith only [hLo, hWL], by linarith only [hHi, hWU]⟩
  set w := (weightedScalarCosted policyProbs binary64One fun a => (preds.get a).reward.value).val
  have hRes : w.Finite ∧ numerical64 w = numerical32 (preds.get ⟨0, hAct⟩).reward.value :=
    weightedScalar_maskOnly0 hAct policyProbs hP0 hPNe
      (fun a => (preds.get a).reward.value) (fun a => (preds.get a).reward.legal.1)
      (by rw [hP0Rew]; exact hRB16)
  have hNarF : (Conversion.narrow w).Finite := by
    apply narrow_finite_of_abs_lt w hRes.1
    have hR : |(numerical64 w : ℝ)| ≤ 16 := by
      rw [← Rat.cast_abs]; exact_mod_cast (by rw [hRes.2, hP0Rew]; exact hRB16)
    have hLim : (16 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Nat) := by norm_num
    exact lt_of_le_of_lt hR hLim
  have hNarR := narrow_roundNearestEven w hRes.1 hNarF
  rw [hRes.2, hP0Rew,
    roundNearestEven_exact32 _ (optModel.slices.get ⟨0, hAct⟩).rewardBias.legal.1] at hNarR
  have hNarN : numerical32 (Conversion.narrow w) =
      numerical32 (optModel.slices.get ⟨0, hAct⟩).rewardBias.value :=
    (Rat.cast_inj (α := ℝ)).mp hNarR
  change numerical32 (rewardRange.saturate (Conversion.narrow w)) = _
  rw [Interval32.saturate, Binary32.saturate_eq_less,
    Binary32.finite_not_nan _ hNarF, Bool.false_or]
  have hRL : numerical32 rewardRange.lower = -64 := by
    change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = -64; norm_num
  have hRU : numerical32 rewardRange.upper = 64 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-17 : Int) = 64; norm_num
  have hAbs := abs_le.mp hRB16
  have hNL : (Conversion.narrow w).less rewardRange.lower = false := by
    rw [numerical32_less _ _ hNarF rewardRange.lowerFinite, hNarN, hRL, decide_eq_false_iff_not]
    linarith only [hAbs.1]
  have hNU : rewardRange.upper.less (Conversion.narrow w) = false := by
    rw [numerical32_less _ _ rewardRange.upperFinite hNarF, hNarN, hRU, decide_eq_false_iff_not]
    linarith only [hAbs.2]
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
  have hGAbs : |numerical64 (Conversion.widen gamma.value)| ≤ 8 := by
    rw [hGN, abs_of_nonneg hGC.2.1]; linarith only [hGC.2.2]
  have hM := b64_mul_err_8 _ _ hGF hVF hGAbs (by rw [hVN]; linarith only [hVB])
  have hProdB : |numerical32 gamma.value * numerical32 v.value| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hGC.2.1]
    have hM2 := mul_le_mul hGC.2.2 hVB (abs_nonneg _) (by norm_num); linarith only [hM2]
  have hMAbs : |numerical64 ((Conversion.widen gamma.value).mul (Conversion.widen v.value))| ≤
      2 := by
    have hT := abs_sub_abs_le_abs_sub
      (numerical64 ((Conversion.widen gamma.value).mul (Conversion.widen v.value)))
      (numerical32 gamma.value * numerical32 v.value)
    have hE := hM.2; rw [hGN, hVN] at hE; linarith only [hT, hE, hProdB]
  have hAdd := b64_add_err_8 (Conversion.widen rew.value) _ hRF hM.1
    (by rw [hRN]; linarith only [hRB]) (le_trans hMAbs (by norm_num))
  have hSumB : |numerical32 rew.value + numerical32 gamma.value * numerical32 v.value| ≤ 2 := by
    have hA := abs_add_le (numerical32 rew.value) (numerical32 gamma.value * numerical32 v.value)
    linarith only [hA, hRB, hProdB]
  set add64 := (Conversion.widen rew.value).add
    ((Conversion.widen gamma.value).mul (Conversion.widen v.value))
  have hAddAbs : |numerical64 add64| ≤ 4 := by
    have hT := abs_sub_abs_le_abs_sub (numerical64 add64)
      (numerical32 rew.value +
        numerical64 ((Conversion.widen gamma.value).mul (Conversion.widen v.value)))
    have hA := abs_add_le (numerical32 rew.value)
      (numerical64 ((Conversion.widen gamma.value).mul (Conversion.widen v.value)))
    have hE := hAdd.2; rw [hRN] at hE; linarith only [hT, hA, hE, hRB, hMAbs]
  have hNar := narrow_abs_err_le_4 add64 hAdd.1 hAddAbs
  have hErr : |numerical32 (Conversion.narrow add64) -
      (numerical32 rew.value + numerical32 gamma.value * numerical32 v.value)| ≤ 1 / 2097152 := by
    have hE1 := abs_le.mp hAdd.2; have hE2 := abs_le.mp hM.2; have hE3 := abs_le.mp hNar.2
    rw [hRN] at hE1; rw [hGN, hVN] at hE2
    rw [abs_le]; constructor <;> linarith only [hE1.1, hE1.2, hE2.1, hE2.2, hE3.1, hE3.2]
  have hNarAbs : |numerical32 (Conversion.narrow add64)| ≤ 4 := by
    have hT := abs_sub_abs_le_abs_sub (numerical32 (Conversion.narrow add64))
      (numerical32 rew.value + numerical32 gamma.value * numerical32 v.value)
    linarith only [hT, hErr, hSumB]
  rw [project_in_range_eq_4 valueRange rewardRange_bounds.1 rewardRange_bounds.2 _ hNar.1 hNarAbs]
  exact hErr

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
      (by rw [hP0Lat, abs_zero]; norm_num)
  have hNar : (Conversion.narrow w).Finite ∧ numerical32 (Conversion.narrow w) = 0 := by
    rcases b64_zero_or_negZero w hWS.1 (hWS.2.trans hP0Lat) with hW | hW <;> rw [hW] <;>
      exact ⟨by decide, by decide⟩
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
      (by decide) hEF hE0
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
  have hZF : binary64Zero.Finite := by decide
  have hZN : numerical64 binary64Zero = 0 := by decide
  have hAdd0 := b64_add_err_8 (Conversion.widen pred.reward.value) binary64Zero hRF hZF
    (by rw [hRN]; linarith only [hRB]) (by rw [hZN, abs_zero]; norm_num)
  have hAdd0R := binary64_add_roundNearestEven _ binary64Zero hRF hZF hAdd0.1
  rw [hZN, Rat.cast_zero, add_zero, roundNearestEven_exact64 _ hRF] at hAdd0R
  have hAdd0N : numerical64 ((Conversion.widen pred.reward.value).add binary64Zero) =
      numerical32 pred.reward.value := ((Rat.cast_inj (α := ℝ)).mp hAdd0R).trans hRN
  have hGC := (unitInterval_contains_iff pred.gammaTau.value).mp pred.gammaTau.toUnitProb.legal
  have hBF := Conversion.widen_finite _ head.bias.legal.1
  have hBN := numerical_widen_exact _ head.bias.legal.1
  have hGF := Conversion.widen_finite _ pred.gammaTau.legal.1
  have hGN := numerical_widen_exact _ pred.gammaTau.legal.1
  have hM := b64_mul_err_8 _ _ hBF hGF (by rw [hBN]; linarith only [hBB])
    (by rw [hGN, abs_of_nonneg hGC.2.1]; linarith only [hGC.2.2])
  have hProdB : |numerical32 head.bias.value * numerical32 pred.gammaTau.value| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hGC.2.1]
    have hMm := mul_le_mul hBB hGC.2.2 hGC.2.1 (by norm_num); linarith only [hMm]
  have hMAbs : |numerical64 ((Conversion.widen head.bias.value).mul
      (Conversion.widen pred.gammaTau.value))| ≤ 2 := by
    have hT := abs_sub_abs_le_abs_sub
      (numerical64 ((Conversion.widen head.bias.value).mul
        (Conversion.widen pred.gammaTau.value)))
      (numerical32 head.bias.value * numerical32 pred.gammaTau.value)
    have hE := hM.2; rw [hBN, hGN] at hE; linarith only [hT, hE, hProdB]
  have hTot := b64_add_err_8 _ _ hAdd0.1 hM.1
    (by rw [hAdd0N]; linarith only [hRB]) (le_trans hMAbs (by norm_num))
  set tot64 := ((Conversion.widen pred.reward.value).add binary64Zero).add
    ((Conversion.widen head.bias.value).mul (Conversion.widen pred.gammaTau.value))
  have hTotAbs : |numerical64 tot64| ≤ 4 := by
    have hT := abs_sub_abs_le_abs_sub (numerical64 tot64)
      (numerical32 pred.reward.value +
        numerical64 ((Conversion.widen head.bias.value).mul
          (Conversion.widen pred.gammaTau.value)))
    have hA := abs_add_le (numerical32 pred.reward.value)
      (numerical64 ((Conversion.widen head.bias.value).mul
        (Conversion.widen pred.gammaTau.value)))
    have hE := hTot.2; rw [hAdd0N] at hE; linarith only [hT, hA, hE, hRB, hMAbs]
  have hNar := narrow_abs_err_le_4 tot64 hTot.1 hTotAbs
  have hErr : |numerical32 (Conversion.narrow tot64) -
      (numerical32 pred.reward.value +
        numerical32 head.bias.value * numerical32 pred.gammaTau.value)| ≤ 1 / 2097152 := by
    have hE1 := abs_le.mp hTot.2; have hE2 := abs_le.mp hM.2; have hE3 := abs_le.mp hNar.2
    rw [hAdd0N] at hE1; rw [hBN, hGN] at hE2
    rw [abs_le]; constructor <;> linarith only [hE1.1, hE1.2, hE2.1, hE2.2, hE3.1, hE3.2]
  have hNarAbs : |numerical32 (Conversion.narrow tot64)| ≤ 4 := by
    have hT := abs_sub_abs_le_abs_sub (numerical32 (Conversion.narrow tot64))
      (numerical32 pred.reward.value +
        numerical32 head.bias.value * numerical32 pred.gammaTau.value)
    have hA := abs_add_le (numerical32 pred.reward.value)
      (numerical32 head.bias.value * numerical32 pred.gammaTau.value)
    linarith only [hT, hErr, hA, hRB, hProdB]
  rw [project_in_range_eq_4 valueRange rewardRange_bounds.1 rewardRange_bounds.2 _ hNar.1 hNarAbs]
  exact hErr

theorem smdpRewardTarget64_approx (rew nextRew : ModelReward)
    (hRB : |numerical32 rew.value| ≤ 1) (hNB : |numerical32 nextRew.value| ≤ 1) :
    let out := smdpRewardTarget64 defaultPlannerGamma defaultOptionTermProb rew nextRew
    out.Finite ∧ |numerical64 out -
      (numerical32 rew.value +
        numerical32 defaultPlannerGamma.value * (3 / 4) * numerical32 nextRew.value)| ≤
      1 / 1048576 := by
  unfold smdpRewardTarget64
  have hContEq : binary64One.sub (Conversion.widen defaultOptionTermProb.value) =
      ⟨0x3fe8000000000000⟩ := by decide
  have hContF : (⟨0x3fe8000000000000⟩ : Binary64).Finite := by decide
  have hContN : numerical64 (⟨0x3fe8000000000000⟩ : Binary64) = 3 / 4 := by
    change (1 : ℚ) * 6755399441055744 * (2 : ℚ) ^ (-53 : Int) = 3 / 4; norm_num
  rw [hContEq]
  have hGB := defaultPlannerGamma_bounds
  have hGF := Conversion.widen_finite _ defaultPlannerGamma.legal.1
  have hGN := numerical_widen_exact _ defaultPlannerGamma.legal.1
  have hEG := b64_mul_err_8 _ _ hGF hContF
    (by rw [hGN, abs_of_nonneg (by linarith only [hGB.1])]; linarith only [hGB.2])
    (by rw [hContN]; norm_num)
  set eg64 := (Conversion.widen defaultPlannerGamma.value).mul ⟨0x3fe8000000000000⟩
  have hEGAbs : |numerical64 eg64| ≤ 1 := by
    have hT := abs_sub_abs_le_abs_sub (numerical64 eg64)
      (numerical32 defaultPlannerGamma.value * (3 / 4))
    have hE := hEG.2; rw [hGN, hContN] at hE
    have hPos : 0 ≤ numerical32 defaultPlannerGamma.value * (3 / 4) := by linarith only [hGB.1]
    rw [abs_of_nonneg hPos] at hT; linarith only [hT, hE, hGB.2]
  have hNF := Conversion.widen_finite _ nextRew.legal.1
  have hNN := numerical_widen_exact _ nextRew.legal.1
  have hM := b64_mul_err_8 _ _ hEG.1 hNF (le_trans hEGAbs (by norm_num))
    (by rw [hNN]; linarith only [hNB])
  set m64 := eg64.mul (Conversion.widen nextRew.value)
  have hMErr : |numerical64 m64 -
      numerical32 defaultPlannerGamma.value * (3 / 4) * numerical32 nextRew.value| ≤
      2 / 68719476736 := by
    have hE1 := abs_le.mp hEG.2; have hE2 := abs_le.mp hM.2
    rw [hGN, hContN] at hE1; rw [hNN] at hE2
    have hP1 : |(numerical64 eg64 - numerical32 defaultPlannerGamma.value * (3 / 4)) *
        numerical32 nextRew.value| ≤ 1 / 68719476736 := by
      rw [abs_mul]
      have hB1 : |numerical64 eg64 - numerical32 defaultPlannerGamma.value * (3 / 4)| ≤
          1 / 68719476736 := by rw [abs_le]; exact hE1
      have hMm := mul_le_mul hB1 hNB (abs_nonneg _) (by norm_num); linarith only [hMm]
    have hP2 := abs_le.mp hP1
    rw [abs_le]; constructor <;> linarith only [hE2.1, hE2.2, hP2.1, hP2.2]
  have hMAbs : |numerical64 m64| ≤ 2 := by
    have hT := abs_sub_abs_le_abs_sub (numerical64 m64)
      (numerical32 defaultPlannerGamma.value * (3 / 4) * numerical32 nextRew.value)
    have hP : |numerical32 defaultPlannerGamma.value * (3 / 4) *
        numerical32 nextRew.value| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hGB.1])]
      have hMm := mul_le_mul (by linarith only [hGB.2] :
        numerical32 defaultPlannerGamma.value * (3 / 4) ≤ 1) hNB (abs_nonneg _) (by norm_num)
      linarith only [hMm]
    linarith only [hT, hMErr, hP]
  have hRF := Conversion.widen_finite _ rew.legal.1
  have hRN := numerical_widen_exact _ rew.legal.1
  have hAdd := b64_add_err_8 (Conversion.widen rew.value) _ hRF hM.1
    (by rw [hRN]; linarith only [hRB]) (le_trans hMAbs (by norm_num))
  refine ⟨hAdd.1, ?_⟩
  have hE1 := abs_le.mp hAdd.2; have hE2 := abs_le.mp hMErr; rw [hRN] at hE1
  rw [abs_le]; constructor <;> linarith only [hE1.1, hE1.2, hE2.1, hE2.2]

theorem activateBiasTrace_default_bounds (prev : ModelTrace) (tHi : ℚ)
    (hT : tHi ≤ 3) (hLo : 0 ≤ numerical32 prev.value) (hHi : numerical32 prev.value ≤ tHi) :
    let out := activateBiasTrace defaultPlannerLambda prev true
    (1 - 1 / 1024 : ℚ) ≤ numerical32 out.value ∧
      numerical32 out.value ≤ (7 / 8) * tHi + 5 / 4 := by
  unfold activateBiasTrace activateTraceEntry
  have hPos : Binary32.zero.less defaultPlannerLambda.value = true := by decide
  rw [hPos]; simp only [↓reduceIte]
  have hLB := defaultPlannerLambda_bounds
  have hLF := Conversion.widen_finite _ defaultPlannerLambda.legal.1
  have hLN := numerical_widen_exact _ defaultPlannerLambda.legal.1
  have hPF := Conversion.widen_finite _ prev.legal.1
  have hPN := numerical_widen_exact _ prev.legal.1
  have hM := b64_mul_err_8 _ _ hLF hPF
    (by rw [hLN, abs_of_nonneg (by linarith only [hLB.1])]; linarith only [hLB.2])
    (by rw [hPN, abs_of_nonneg hLo]; linarith only [hHi, hT])
  have hProdLo : 0 ≤ numerical32 defaultPlannerLambda.value * numerical32 prev.value :=
    mul_nonneg (by linarith only [hLB.1]) hLo
  have hProdHi : numerical32 defaultPlannerLambda.value * numerical32 prev.value ≤
      (7 / 8) * tHi := by
    have hMm := mul_le_mul hLB.2 hHi hLo (by norm_num); linarith only [hMm]
  have hME := abs_le.mp hM.2; rw [hLN, hPN] at hME
  have hMAbs : |numerical64 ((Conversion.widen defaultPlannerLambda.value).mul
      (Conversion.widen prev.value))| ≤ 3 :=
    abs_le.mpr ⟨by linarith only [hME.1, hProdLo], by linarith only [hME.2, hProdHi, hT]⟩
  have hO1F : (Conversion.widen oneLatent.value).Finite := by decide
  have hO1N : numerical64 (Conversion.widen oneLatent.value) = 1 := by
    change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-52 : Int) = 1; norm_num
  have hA := b64_add_err_8 _ _ hM.1 hO1F (le_trans hMAbs (by norm_num)) (by rw [hO1N]; norm_num)
  set add64 := ((Conversion.widen defaultPlannerLambda.value).mul (Conversion.widen prev.value)).add
    (Conversion.widen oneLatent.value)
  have hAE := abs_le.mp hA.2; rw [hO1N] at hAE
  have hAAbs : |numerical64 add64| ≤ 4 :=
    abs_le.mpr ⟨by linarith only [hAE.1, hME.1, hProdLo],
      by linarith only [hAE.2, hME.2, hProdHi, hT]⟩
  have hNar := narrow_abs_err_le_4 add64 hA.1 hAAbs
  have hNE := abs_le.mp hNar.2
  have hNarB : (1 - 1 / 1024 : ℚ) ≤ numerical32 (Conversion.narrow add64) ∧
      numerical32 (Conversion.narrow add64) ≤ (7 / 8) * tHi + 5 / 4 :=
    ⟨by linarith only [hNE.1, hAE.1, hME.1, hProdLo],
     by linarith only [hNE.2, hAE.2, hME.2, hProdHi]⟩
  have hNarAbs : |numerical32 (Conversion.narrow add64)| ≤ 4 :=
    abs_le.mpr ⟨by linarith only [hNarB.1], by linarith only [hNarB.2, hT]⟩
  rw [project_in_range_eq_4 traceRange traceRange_bounds.1 traceRange_bounds.2 _ hNar.1 hNarAbs]
  exact hNarB

theorem updateStateTraceEntry_default_bounds (prev : ModelTrace) (tHi : ℚ)
    (hT : tHi ≤ 3) (hLo : 0 ≤ numerical32 prev.value) (hHi : numerical32 prev.value ≤ tHi) :
    let out := updateStateTraceEntry defaultPlannerGamma defaultPlannerLambda oneUnit prev oneLatent
    (15 / 16 : ℚ) ≤ numerical32 out.value ∧
      numerical32 out.value ≤ (7 / 8) * tHi + 5 / 4 := by
  have hPos : (0 : ℚ) < numerical32 oneUnit.value := by
    rw [show oneUnit.value = Binary32.one from rfl, binary32_one_numerical]; norm_num
  have hApprox := AcornVerif.V2.SmdpOptionPlanner.updateStateTraceEntry_pos_approx_rat
    defaultPlannerGamma defaultPlannerLambda oneUnit prev oneLatent hPos
  have hGB := defaultPlannerGamma_bounds
  have hLB := defaultPlannerLambda_bounds
  have hO1 : numerical32 oneUnit.value = 1 := by
    rw [show oneUnit.value = Binary32.one from rfl, binary32_one_numerical]
  have hL1 : numerical32 oneLatent.value = 1 := by
    rw [show oneLatent.value = Binary32.one from rfl, binary32_one_numerical]
  dsimp only at hApprox
  rw [hO1, hL1, mul_one] at hApprox
  have hProd0 : 0 ≤ numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value *
      numerical32 prev.value :=
    mul_nonneg (mul_nonneg (by linarith only [hGB.1]) (by linarith only [hLB.1])) hLo
  have hProdHi : numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value *
      numerical32 prev.value ≤ (7 / 8) * tHi := by
    have hGL : numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value ≤
        7 / 8 := by
      have hM := mul_le_mul (by linarith only [hGB.2] :
        numerical32 defaultPlannerGamma.value ≤ 1) hLB.2 (by linarith only [hLB.1]) (by norm_num)
      linarith only [hM]
    have hM2 := mul_le_mul hGL hHi hLo (by norm_num); linarith only [hM2]
  have hMin : min (64 : ℚ)
      (numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value *
        numerical32 prev.value + 1) =
      numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value *
        numerical32 prev.value + 1 := min_eq_right (by linarith only [hProdHi, hT])
  have hMax : max (-64 : ℚ)
      (numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value *
        numerical32 prev.value + 1) =
      numerical32 defaultPlannerGamma.value * numerical32 defaultPlannerLambda.value *
        numerical32 prev.value + 1 := max_eq_right (by linarith only [hProd0])
  rw [hMin, hMax] at hApprox
  have hA := abs_le.mp hApprox
  exact ⟨by linarith only [hA.1, hProd0], by linarith only [hA.2, hProdHi]⟩

theorem storeTrace_default_bounds (act : ModelTrace) (aHi : ℚ) (hA : aHi ≤ 4)
    (hLo : 0 ≤ numerical32 act.value) (hHi : numerical32 act.value ≤ aHi) :
    let out := storeTraceAfterTermination defaultPlannerGamma defaultOptionTermProb act
    0 ≤ numerical32 out.value ∧ numerical32 out.value ≤ aHi := by
  unfold storeTraceAfterTermination
  have hCond : (Binary32.zero.less defaultPlannerGamma.value &&
      defaultOptionTermProb.value.less .one) = true := by decide
  rw [hCond]; simp only [↓reduceIte]
  have hContEq : binary64One.sub (Conversion.widen defaultOptionTermProb.value) =
      ⟨0x3fe8000000000000⟩ := by decide
  have hContF : (⟨0x3fe8000000000000⟩ : Binary64).Finite := by decide
  have hContN : numerical64 (⟨0x3fe8000000000000⟩ : Binary64) = 3 / 4 := by
    change (1 : ℚ) * 6755399441055744 * (2 : ℚ) ^ (-53 : Int) = 3 / 4; norm_num
  rw [hContEq]
  have hGB := defaultPlannerGamma_bounds
  have hGF := Conversion.widen_finite _ defaultPlannerGamma.legal.1
  have hGN := numerical_widen_exact _ defaultPlannerGamma.legal.1
  have hEG := b64_mul_err_8 _ _ hGF hContF
    (by rw [hGN, abs_of_nonneg (by linarith only [hGB.1])]; linarith only [hGB.2])
    (by rw [hContN]; norm_num)
  have hEGE := abs_le.mp hEG.2; rw [hGN, hContN] at hEGE
  have hEGLo : 0 ≤ numerical64 ((Conversion.widen defaultPlannerGamma.value).mul
      ⟨0x3fe8000000000000⟩) := by linarith only [hEGE.1, hGB.1]
  have hEGHi : numerical64 ((Conversion.widen defaultPlannerGamma.value).mul
      ⟨0x3fe8000000000000⟩) ≤ 7 / 8 := by linarith only [hEGE.2, hGB.2]
  have hAF := Conversion.widen_finite _ act.legal.1
  have hAN := numerical_widen_exact _ act.legal.1
  have hM := b64_mul_err_8 _ _ hEG.1 hAF
    (by rw [abs_of_nonneg hEGLo]; linarith only [hEGHi])
    (by rw [hAN, abs_of_nonneg hLo]; linarith only [hHi, hA])
  set eg64 := (Conversion.widen defaultPlannerGamma.value).mul ⟨0x3fe8000000000000⟩
  set m64 := eg64.mul (Conversion.widen act.value)
  have hProdHi : numerical64 eg64 * numerical32 act.value ≤ (7 / 8) * aHi := by
    have hMm := mul_le_mul hEGHi hHi hLo (by norm_num); linarith only [hMm]
  have hMR := binary64_mul_roundNearestEven _ _ hEG.1 hAF hM.1
  have hMNonneg : 0 ≤ numerical64 m64 := by
    have hR : (0 : ℝ) ≤ (numerical64 m64 : ℝ) := by
      rw [hMR, ← roundNearestEven_zero Format.binary64]
      apply roundNearestEven_mono Format.binary64
      rw [hAN]; exact mul_nonneg (Rat.cast_nonneg.mpr hEGLo) (Rat.cast_nonneg.mpr hLo)
    exact Rat.cast_nonneg.mp hR
  have hME := abs_le.mp hM.2; rw [hAN] at hME
  have hMAbs : |numerical64 m64| ≤ 4 :=
    abs_le.mpr ⟨by linarith only [hMNonneg], by linarith only [hME.2, hProdHi, hA]⟩
  have hNar := narrow_abs_err_le_4 m64 hM.1 hMAbs
  have hNarNonneg : 0 ≤ numerical32 (Conversion.narrow m64) := by
    have hR : (0 : ℝ) ≤ (numerical32 (Conversion.narrow m64) : ℝ) := by
      rw [narrow_roundNearestEven m64 hM.1 hNar.1, ← roundNearestEven_zero Format.binary32]
      exact roundNearestEven_mono Format.binary32 (Rat.cast_nonneg.mpr hMNonneg)
    exact Rat.cast_nonneg.mp hR
  have hMLe : numerical64 m64 ≤ numerical32 act.value := by
    have hMR2 : (numerical64 m64 : ℝ) ≤ (numerical32 act.value : ℝ) := by
      have hQ : numerical64 eg64 * numerical32 act.value ≤ numerical32 act.value := by
        nlinarith only [hEGHi, hLo]
      calc (numerical64 m64 : ℝ)
          = roundNearestEven Format.binary64
              ((numerical64 eg64 : ℝ) * (numerical64 (Conversion.widen act.value) : ℝ)) := hMR
        _ = roundNearestEven Format.binary64
              ((numerical64 eg64 : ℝ) * (numerical32 act.value : ℝ)) := by rw [hAN]
        _ ≤ roundNearestEven Format.binary64 (numerical32 act.value : ℝ) :=
            roundNearestEven_mono Format.binary64 (by exact_mod_cast hQ)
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
    (abs_le.mpr ⟨by linarith only [hNarNonneg], by linarith only [hNarHi, hA]⟩)]
  exact ⟨hNarNonneg, hNarHi⟩

theorem tieWindow_lt_bound :
    (0 : ℚ) < numerical32 Acorn.RealSwiftTd.tieWindow ∧
      numerical32 Acorn.RealSwiftTd.tieWindow < 1 / 524288 := by
  have hV : numerical32 Acorn.RealSwiftTd.tieWindow =
      (1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int) := rfl
  rw [hV]; constructor <;> norm_num

theorem b32_sub_tieWindow_sep (x : Binary32) (hx : x.Finite)
    (hLo : (1 / 262144 : ℚ) ≤ numerical32 x) (hHi : numerical32 x ≤ 4) :
    Binary32.zero.less x = true ∧
      Acorn.RealSwiftTd.b32LessOrEqual (x.sub Acorn.RealSwiftTd.tieWindow) x = true ∧
      Acorn.RealSwiftTd.b32LessOrEqual (x.sub Acorn.RealSwiftTd.tieWindow)
        Binary32.zero = false := by
  have hTWF : Acorn.RealSwiftTd.tieWindow.Finite := by decide
  have hTWB := tieWindow_lt_bound
  have hZeroLt : Binary32.zero.less x = true := by
    rw [numerical32_less .zero x (by decide) hx, binary32_zero_numerical]
    exact decide_eq_true (by linarith only [hLo])
  have hSubF : (x.sub Acorn.RealSwiftTd.tieWindow).Finite := by
    have hB : |numerical32 x - numerical32 Acorn.RealSwiftTd.tieWindow| ≤ 64 :=
      abs_le.mpr ⟨by linarith only [hLo, hTWB.2], by linarith only [hHi, hTWB.1]⟩
    have hOp := model_sub_dyadic_local Format.binary32 (decoded32 x)
      (decoded32 Acorn.RealSwiftTd.tieWindow)
      (AgentV2SensitivityFloat.b32_decoded_norm x hx)
      (AgentV2SensitivityFloat.b32_decoded_norm _ hTWF) 6 (le_trans hB (by norm_num))
    have hErr6 : (2 : ℚ) ^ (max ((6 : Int) + 1 - Format.binary32.mantissaBits)
        Format.binary32.minExponent) / 2 ≤ 1 := by
      norm_num [Format.mantissaBits, Format.minExponent]
    exact (AgentV2SensitivityFloat.op32_finite_and_val_of_dyadic
      (Float.Model.UnpackedFloat.sub Format.binary32) x Acorn.RealSwiftTd.tieWindow
      (x.sub Acorn.RealSwiftTd.tieWindow) hx hTWF _ hB ⟨hOp.1, le_trans hOp.2 hErr6⟩ rfl).1
  have hSubR := binary32_sub_roundNearestEven x Acorn.RealSwiftTd.tieWindow hx hTWF hSubF
  have hSubLeX : numerical32 (x.sub Acorn.RealSwiftTd.tieWindow) ≤ numerical32 x := by
    have hR : (numerical32 (x.sub Acorn.RealSwiftTd.tieWindow) : ℝ) ≤ (numerical32 x : ℝ) := by
      have hP : (0 : ℝ) < (numerical32 Acorn.RealSwiftTd.tieWindow : ℝ) :=
        Rat.cast_pos.mpr hTWB.1
      calc (numerical32 (x.sub Acorn.RealSwiftTd.tieWindow) : ℝ)
          = roundNearestEven Format.binary32
              ((numerical32 x : ℝ) - (numerical32 Acorn.RealSwiftTd.tieWindow : ℝ)) := hSubR
        _ ≤ roundNearestEven Format.binary32 (numerical32 x : ℝ) :=
            roundNearestEven_mono Format.binary32 (by linarith only [hP])
        _ = (numerical32 x : ℝ) := roundNearestEven_exact32 x hx
    exact (Rat.cast_le (K := ℝ)).mp hR
  have hSubPos : (0 : ℚ) < numerical32 (x.sub Acorn.RealSwiftTd.tieWindow) := by
    have hR : ((1 / 524288 : ℚ) : ℝ) ≤ (numerical32 (x.sub Acorn.RealSwiftTd.tieWindow) : ℝ) := by
      have hExact : (⟨0x36000000⟩ : Binary32).Finite := by decide
      have hEN : numerical32 (⟨0x36000000⟩ : Binary32) = 1 / 524288 := by
        change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-42 : Int) = 1 / 524288; norm_num
      rw [hSubR, ← hEN, ← roundNearestEven_exact32 ⟨0x36000000⟩ hExact, hEN]
      apply roundNearestEven_mono Format.binary32
      have hQ : (1 / 524288 : ℚ) ≤ numerical32 x - numerical32 Acorn.RealSwiftTd.tieWindow := by
        linarith only [hLo, hTWB.2]
      exact_mod_cast hQ
    have hQ : (1 / 524288 : ℚ) ≤ numerical32 (x.sub Acorn.RealSwiftTd.tieWindow) :=
      (Rat.cast_le (K := ℝ)).mp hR
    linarith only [hQ]
  refine ⟨hZeroLt, ?_, ?_⟩
  · unfold Acorn.RealSwiftTd.b32LessOrEqual
    rw [Binary32.finite_not_nan _ hSubF, Binary32.finite_not_nan x hx]
    simp only [Bool.not_false, Bool.true_and]
    rw [numerical32_less x _ hx hSubF, decide_eq_false (not_lt.mpr hSubLeX)]; rfl
  · unfold Acorn.RealSwiftTd.b32LessOrEqual
    rw [Binary32.finite_not_nan _ hSubF, Binary32.finite_not_nan .zero (by decide)]
    simp only [Bool.not_false, Bool.true_and]
    rw [numerical32_less .zero _ (by decide) hSubF, binary32_zero_numerical,
      decide_eq_true hSubPos]; rfl

theorem b32_zero_sub_tieWindow_sep (x : Binary32) (hx : x.Finite)
    (hHi : numerical32 x ≤ -(1 / 262144 : ℚ)) :
    x.less Binary32.zero = true ∧
      Acorn.RealSwiftTd.b32LessOrEqual (Binary32.zero.sub Acorn.RealSwiftTd.tieWindow)
        Binary32.zero = true ∧
      Acorn.RealSwiftTd.b32LessOrEqual (Binary32.zero.sub Acorn.RealSwiftTd.tieWindow) x =
        false := by
  have hLt : x.less Binary32.zero = true := by
    rw [numerical32_less x .zero hx (by decide), binary32_zero_numerical]
    exact decide_eq_true (by linarith only [hHi])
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
          (-1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int) := rfl
      rw [hV]; norm_num
    unfold Acorn.RealSwiftTd.b32LessOrEqual
    rw [Binary32.finite_not_nan _ hNegF, Binary32.finite_not_nan x hx]
    simp only [Bool.not_false, Bool.true_and]
    rw [numerical32_less x _ hx hNegF, decide_eq_true (by linarith only [hHi, hNegN])]; rfl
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
    rcases hSgn with rfl | rfl
    · exact abs_le.mpr ⟨by linarith only [hLo], by linarith only [hHi]⟩
    · exact abs_le.mpr ⟨by linarith only [hHi], by linarith only [hLo]⟩
  have hWF : execOptionBonusWeight64.Finite := by decide
  have hWN : numerical64 execOptionBonusWeight64 = 1 / 2 := by
    change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-53 : Int) = 1 / 2; norm_num
  have hOF := Conversion.widen_finite _ optVal.legal.1
  have hON := numerical_widen_exact _ optVal.legal.1
  have hM := b64_mul_err_8 _ _ hWF hOF (by rw [hWN]; norm_num)
    (by rw [hON]; linarith only [hOptAbs])
  have hME := abs_le.mp hM.2; rw [hWN, hON] at hME
  have hMAbs : |numerical64 (execOptionBonusWeight64.mul (Conversion.widen optVal.value))| ≤ 4 := by
    have hA := abs_le.mp hOptAbs
    exact abs_le.mpr ⟨by linarith only [hME.1, hA.1], by linarith only [hME.2, hA.2]⟩
  have hNar := narrow_abs_err_le_4 _ hM.1 hMAbs
  have hNE := abs_le.mp hNar.2
  have hBonusB : (1 / 262144 : ℚ) ≤ sgn * numerical32 bonus ∧ sgn * numerical32 bonus ≤ 2 := by
    rcases hSgn with rfl | rfl
    · exact ⟨by linarith only [hLo, hME.1, hNE.1], by linarith only [hHi, hME.2, hNE.2]⟩
    · exact ⟨by linarith only [hLo, hME.2, hNE.2], by linarith only [hHi, hME.1, hNE.1]⟩
  have hBonusAbs : |numerical32 bonus| ≤ 2 := by
    rcases hSgn with rfl | rfl
    · exact abs_le.mpr ⟨by linarith only [hBonusB.1], by linarith only [hBonusB.2]⟩
    · exact abs_le.mpr ⟨by linarith only [hBonusB.2], by linarith only [hBonusB.1]⟩
  have hZ0N : numerical64 binary64Zero = 0 := by decide
  have hAddF := b64_add_err_8 binary64Zero (Conversion.widen bonus) (by decide)
    (Conversion.widen_finite _ hNar.1) (by rw [hZ0N, abs_zero]; norm_num)
    (by rw [numerical_widen_exact _ hNar.1]; linarith only [hBonusAbs])
  have hAddR := binary64_add_roundNearestEven binary64Zero (Conversion.widen bonus) (by decide)
    (Conversion.widen_finite _ hNar.1) hAddF.1
  rw [hZ0N, Rat.cast_zero, zero_add,
    roundNearestEven_exact64 _ (Conversion.widen_finite _ hNar.1)] at hAddR
  have hAddN : numerical64 (binary64Zero.add (Conversion.widen bonus)) = numerical32 bonus :=
    ((Rat.cast_inj (α := ℝ)).mp hAddR).trans (numerical_widen_exact _ hNar.1)
  have hBlendEq : blend4 = Conversion.narrow (binary64Zero.add (Conversion.widen bonus)) := by
    dsimp only [blend4]; rw [hBase0]
  have hBF : blend4.Finite := by
    rw [hBlendEq]
    exact (narrow_abs_err_le_4 _ hAddF.1 (by rw [hAddN]; linarith only [hBonusAbs])).1
  have hBR := narrow_roundNearestEven _ hAddF.1 (hBlendEq ▸ hBF)
  rw [hAddN, roundNearestEven_exact32 bonus hNar.1] at hBR
  have hBN : numerical32 blend4 = numerical32 bonus := by
    rw [hBlendEq]; exact (Rat.cast_inj (α := ℝ)).mp hBR
  exact ⟨hBF, by rw [hBN]; exact hBonusB.1, by rw [hBN]; exact hBonusB.2⟩

end AcornVerif.V2.AgentV2SensitivityColdFloat
