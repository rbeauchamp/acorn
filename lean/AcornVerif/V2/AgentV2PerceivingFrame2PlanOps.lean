module

public import AcornVerif.V2.AgentV2PerceivingFrame2PlanAux

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2PlanOps

open Acorn Acorn.Poly Acorn.Wire
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd
open AcornVerif.V2.AgentV2Frame2Float AcornVerif.V2.AgentV2PerceivingFrame2PlanAux
open Float.Model (Format)

private theorem foldl_add64_approx {α : Type} (term : α → Binary64) (exact : α → ℚ)
    (M : ℚ) (hMNN : 0 ≤ M)
    (hT : ∀ x, (term x).Finite ∧ |numerical64 (term x) - exact x| ≤ 1 / 1000000000 ∧
      |exact x| ≤ M) :
    ∀ (xs : List α) (acc : Binary64), acc.Finite →
      |numerical64 acc| + (xs.length : ℚ) * (M + 1 / 100000000) ≤ 200 →
      let res := xs.foldl (fun a i => a.add (term i)) acc
      res.Finite ∧
        |numerical64 res - (numerical64 acc + (xs.map exact).sum)| ≤
          (xs.length : ℚ) * (1 / 100000000)
  | [], acc, hF, _ => by
    simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero, sub_self, abs_zero,
      List.length_nil, Nat.cast_zero, zero_mul]
    exact ⟨hF, le_rfl⟩
  | x :: rest, acc, hF, hRoom => by
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hRoom ⊢
    have hX := hT x
    have hXAbs : |numerical64 (term x)| ≤ M + 1 / 1000000000 :=
      plan_q_abs_le_of_sub hX.2.1 hX.2.2
    have hRestNN : (0 : ℚ) ≤ (rest.length : ℚ) * (M + 1 / 100000000) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith only [hMNN])
    have hSumB : |numerical64 acc + numerical64 (term x)| ≤ 200 := by
      have h1 := abs_add_le (numerical64 acc) (numerical64 (term x))
      linarith only [h1, hXAbs, hRoom, hRestNN]
    have hA := binary64_add_finite_error acc (term x) hF hX.1 (le_trans hSumB (by norm_num))
    have hErrStep : |numerical64 (acc.add (term x)) - (numerical64 acc + exact x)| ≤
        1 / 100000000 := by
      have hId : numerical64 (acc.add (term x)) - (numerical64 acc + exact x) =
          (numerical64 (acc.add (term x)) - (numerical64 acc + numerical64 (term x))) +
          (numerical64 (term x) - exact x) := by ring
      rw [hId]
      have hTri := abs_add_le
        (numerical64 (acc.add (term x)) - (numerical64 acc + numerical64 (term x)))
        (numerical64 (term x) - exact x)
      have hAE : |numerical64 (acc.add (term x)) - (numerical64 acc + numerical64 (term x))| ≤
          1 / 1000000000 := le_trans hA.2 (by norm_num)
      linarith only [hTri, hAE, hX.2.1]
    have hAccEx : |numerical64 acc + exact x| ≤ |numerical64 acc| + M :=
      le_trans (abs_add_le (numerical64 acc) (exact x)) (by linarith only [hX.2.2])
    have hAcc' : |numerical64 (acc.add (term x))| ≤ |numerical64 acc| + M + 1 / 100000000 := by
      have h1 := plan_q_abs_le_of_sub hErrStep hAccEx; linarith only [h1]
    have ih := foldl_add64_approx term exact M hMNN hT rest (acc.add (term x)) hA.1
      (by linarith only [hRoom, hAcc'])
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    refine ⟨ih.1, ?_⟩
    have hId : numerical64 (rest.foldl (fun a i => a.add (term i)) (acc.add (term x))) -
        (numerical64 acc + (exact x + (rest.map exact).sum)) =
        (numerical64 (rest.foldl (fun a i => a.add (term i)) (acc.add (term x))) -
          (numerical64 (acc.add (term x)) + (rest.map exact).sum)) +
        (numerical64 (acc.add (term x)) - (numerical64 acc + exact x)) := by ring
    rw [hId]
    have hTri := abs_add_le
      (numerical64 (rest.foldl (fun a i => a.add (term i)) (acc.add (term x))) -
        (numerical64 (acc.add (term x)) + (rest.map exact).sum))
      (numerical64 (acc.add (term x)) - (numerical64 acc + exact x))
    linarith only [hTri, ih.2, hErrStep]

theorem dotProductWide16_approx (w : Vector ModelWeight 16) (z : LatentVec 16)
    (W : ℚ) (hWNN : 0 ≤ W) (hWLe : W ≤ 10)
    (hW : ∀ i : Fin 16, |numerical32 (w.get i).value| ≤ W) :
    (dotProductWideCosted w z).val.Finite ∧
      |numerical64 (dotProductWideCosted w z).val -
        ((List.finRange 16).map fun i =>
          numerical32 (w.get i).value * numerical32 (z.get i).value).sum| ≤ 1 / 1000000 := by
  rw [dotProductWideCosted_val_eq]
  have hF := foldl_add64_approx
    (fun idx : Fin 16 =>
      (Conversion.widen (w.get idx).value).mul (Conversion.widen (z.get idx).value))
    (fun idx : Fin 16 => numerical32 (w.get idx).value * numerical32 (z.get idx).value)
    W hWNN
    (fun idx => by
      have hWF := Conversion.widen_finite _ (w.get idx).legal.1
      have hZF := Conversion.widen_finite _ (z.get idx).legal.1
      have hWN := numerical_widen_exact _ (w.get idx).legal.1
      have hZN := numerical_widen_exact _ (z.get idx).legal.1
      have hZ1 := latentScalar_abs_le (z.get idx)
      have hP : |numerical32 (w.get idx).value * numerical32 (z.get idx).value| ≤ W := by
        rw [abs_mul]; simpa only [mul_one] using mul_le_mul (hW idx) hZ1 (abs_nonneg _) hWNN
      have hM := binary64_mul_finite_error _ _ hWF hZF
        (by rw [hWN, hZN]; exact le_trans hP (by linarith only [hWLe]))
      have hE := hM.2; rw [hWN, hZN] at hE
      exact ⟨hM.1, le_trans hE (by norm_num), hP⟩)
    (List.finRange 16) binary64Zero b64_zero_fin
    (by rw [b64_zero_num, abs_zero, zero_add, List.length_finRange]; norm_num; linarith only [hWLe])
  rw [b64_zero_num, zero_add, List.length_finRange] at hF
  exact ⟨hF.1, le_trans hF.2 (by norm_num)⟩

theorem dotProductWide16_zeroWeights (w : Vector ModelWeight 16) (z : LatentVec 16)
    (hw : ∀ i : Fin 16, numerical32 (w.get i).value = 0) :
    (dotProductWideCosted w z).val.Finite ∧ numerical64 (dotProductWideCosted w z).val = 0 := by
  rw [dotProductWideCosted_val_eq]
  have hFold : ∀ (items : List (Fin 16)) (acc : Binary64), acc.Finite → numerical64 acc = 0 →
      let res := items.foldl (fun a idx => a.add ((Conversion.widen (w.get idx).value).mul
        (Conversion.widen (z.get idx).value))) acc
      res.Finite ∧ numerical64 res = 0 := by
    intro items; induction items with
    | nil => intro acc hF h0; exact ⟨hF, h0⟩
    | cons idx rest ih =>
      intro acc hF h0; rw [List.foldl_cons]
      have hWF := Conversion.widen_finite _ (w.get idx).legal.1
      have hZF := Conversion.widen_finite _ (z.get idx).legal.1
      have hW0 : numerical64 (Conversion.widen (w.get idx).value) = 0 := by
        rw [numerical_widen_exact _ (w.get idx).legal.1, hw idx]
      have hM := b64_mul_zero_l _ _ hWF hZF hW0
      have hA := b64_add_zero_l acc _ hF hM.1 h0 (by rw [hM.2, abs_zero]; norm_num)
      exact ih _ hA.1 (hA.2.trans hM.2)
  exact hFold (List.finRange 16) binary64Zero b64_zero_fin b64_zero_num

theorem linearHead_eval16_zeroWeights (head : LinearHead 16) (z : LatentVec 16)
    (hw : ∀ i : Fin 16, numerical32 (head.weights.get i).value = 0) :
    numerical32 (head.eval z).value = numerical32 head.bias.value := by
  rw [LinearHead.eval_eq, affineWideCosted_val_eq]
  have hD := dotProductWide16_zeroWeights head.weights z hw
  have hWB := Conversion.widen_finite head.bias.value head.bias.legal.1
  have hWN := numerical_widen_exact head.bias.value head.bias.legal.1
  have hB16 := modelWeight_abs_le head.bias
  have hA := b64_add_zero_l _ _ hD.1 hWB hD.2 (by rw [hWN]; exact le_trans hB16 (by norm_num))
  have hNarF := narrow_finite_of_abs_le _ hA.1
    (by rw [hA.2, hWN]; exact le_trans hB16 (by norm_num))
  have hNarR := narrow_roundNearestEven _ hA.1 hNarF
  rw [hA.2, hWN, roundNearestEven_exact32 head.bias.value head.bias.legal.1] at hNarR
  have hNarN : numerical32 (Conversion.narrow _) = numerical32 head.bias.value :=
    Rat.cast_inj.mp hNarR
  rw [project_eq_of_abs_le_range valueRange 64
    (by rw [valueRange_bounds.1]) (by rw [valueRange_bounds.2]) _ hNarF
    (by rw [hNarN]; exact le_trans hB16 (by norm_num)), hNarN]

theorem linearHead_eval16_approx (head : LinearHead 16) (z : LatentVec 16)
    (W B : ℚ) (hWNN : 0 ≤ W) (hWLe : W ≤ 3) (hBLe : B ≤ 15)
    (hW : ∀ i : Fin 16, |numerical32 (head.weights.get i).value| ≤ W)
    (hB : |numerical32 head.bias.value| ≤ B) :
    |numerical32 (head.eval z).value -
      (((List.finRange 16).map fun i =>
        numerical32 (head.weights.get i).value * numerical32 (z.get i).value).sum +
        numerical32 head.bias.value)| ≤ 1 / 50000 := by
  rw [LinearHead.eval_eq, affineWideCosted_val_eq]
  have hD := dotProductWide16_approx head.weights z W hWNN (by linarith only [hWLe]) hW
  set s := ((List.finRange 16).map fun i =>
    numerical32 (head.weights.get i).value * numerical32 (z.get i).value).sum
  have hSAbs : |s| ≤ 16 * W := by
    have hL : ∀ xs : List (Fin 16),
        |(xs.map fun i =>
          numerical32 (head.weights.get i).value * numerical32 (z.get i).value).sum| ≤
          (xs.length : ℚ) * W := by
      intro xs; induction xs with
      | nil => simp
      | cons i rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hP : |numerical32 (head.weights.get i).value * numerical32 (z.get i).value| ≤ W := by
          rw [abs_mul]
          simpa only [mul_one] using mul_le_mul (hW i) (latentScalar_abs_le (z.get i))
            (abs_nonneg _) hWNN
        have hTri := abs_add_le
          (numerical32 (head.weights.get i).value * numerical32 (z.get i).value)
          (rest.map fun i =>
            numerical32 (head.weights.get i).value * numerical32 (z.get i).value).sum
        linarith only [hTri, hP, ih]
    have h16 := hL (List.finRange 16)
    rw [List.length_finRange] at h16; exact_mod_cast h16
  have hDAbs : |numerical64 (dotProductWideCosted head.weights z).val| ≤ 16 * W + 1 / 1000000 :=
    plan_q_abs_le_of_sub hD.2 hSAbs
  have hWB := Conversion.widen_finite head.bias.value head.bias.legal.1
  have hWBN := numerical_widen_exact head.bias.value head.bias.legal.1
  have hAddB : |numerical64 (dotProductWideCosted head.weights z).val +
      numerical64 (Conversion.widen head.bias.value)| ≤ 64 := by
    rw [hWBN]
    exact le_trans (abs_add_le _ _) (by linarith only [hDAbs, hB, hWLe, hBLe])
  have hA := binary64_add_finite_error _ _ hD.1 hWB (le_trans hAddB (by norm_num))
  set aff := (dotProductWideCosted head.weights z).val.add (Conversion.widen head.bias.value)
  have hAffErr : |numerical64 aff - (s + numerical32 head.bias.value)| ≤ 2 / 1000000 := by
    have hId : numerical64 aff - (s + numerical32 head.bias.value) =
        (numerical64 aff - (numerical64 (dotProductWideCosted head.weights z).val +
          numerical64 (Conversion.widen head.bias.value))) +
        (numerical64 (dotProductWideCosted head.weights z).val - s) := by
      rw [hWBN]; ring
    rw [hId]
    have hTri := abs_add_le
      (numerical64 aff - (numerical64 (dotProductWideCosted head.weights z).val +
        numerical64 (Conversion.widen head.bias.value)))
      (numerical64 (dotProductWideCosted head.weights z).val - s)
    have hAE : |numerical64 aff - (numerical64 (dotProductWideCosted head.weights z).val +
        numerical64 (Conversion.widen head.bias.value))| ≤ 1 / 1000000 :=
      le_trans hA.2 (by norm_num)
    linarith only [hTri, hAE, hD.2]
  have hAffAbs : |numerical64 aff| ≤ 63 + 1 / 2 := by
    have hExact : |s + numerical32 head.bias.value| ≤ 16 * W + B :=
      le_trans (abs_add_le s (numerical32 head.bias.value)) (by linarith only [hSAbs, hB])
    exact le_trans (plan_q_abs_le_of_sub hAffErr hExact) (by linarith only [hWLe, hBLe])
  have hNar := b64_narrow_err_64 aff hA.1 (le_trans hAffAbs (by norm_num))
  have hNarAbs : |numerical32 (Conversion.narrow aff)| ≤ 64 :=
    le_trans (plan_q_abs_le_of_sub hNar.2 hAffAbs) (by norm_num)
  rw [project_eq_of_abs_le_range valueRange 64
    (by rw [valueRange_bounds.1]) (by rw [valueRange_bounds.2]) _ hNar.1 hNarAbs]
  have hId : numerical32 (Conversion.narrow aff) - (s + numerical32 head.bias.value) =
      (numerical32 (Conversion.narrow aff) - numerical64 aff) +
      (numerical64 aff - (s + numerical32 head.bias.value)) := by ring
  rw [hId]
  have hTri := abs_add_le (numerical32 (Conversion.narrow aff) - numerical64 aff)
    (numerical64 aff - (s + numerical32 head.bias.value))
  linarith only [hTri, hNar.2, hAffErr]

theorem bellmanTarget_approx (r : ModelReward) (v : ValueScalar)
    (hRB : |numerical32 r.value| ≤ 40) (hVB : |numerical32 v.value| ≤ 20) :
    |numerical32 (bellmanTarget defaultPlannerGamma r v).value -
      (numerical32 r.value + (127 / 128) * numerical32 v.value)| ≤ 1 / 50000 := by
  unfold bellmanTarget
  have hWG := Conversion.widen_finite _ defaultPlannerGamma.legal.1
  have hWGN := (numerical_widen_exact _ defaultPlannerGamma.legal.1).trans defaultPlannerGamma_num
  have hWV := Conversion.widen_finite v.value v.legal.1
  have hWVN := numerical_widen_exact v.value v.legal.1
  have hWR := Conversion.widen_finite r.value r.legal.1
  have hWRN := numerical_widen_exact r.value r.legal.1
  have hMulB : |numerical64 (Conversion.widen defaultPlannerGamma.value) *
      numerical64 (Conversion.widen v.value)| ≤ 20 := by
    rw [hWGN, hWVN, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 127 / 128)]
    linarith only [hVB]
  have hMul := binary64_mul_finite_error _ _ hWG hWV (le_trans hMulB (by norm_num))
  set gv := (Conversion.widen defaultPlannerGamma.value).mul (Conversion.widen v.value)
  have hGvAbs : |numerical64 gv| ≤ 21 :=
    le_trans (plan_q_abs_le_of_sub hMul.2 hMulB) (by norm_num)
  have hAddB : |numerical64 (Conversion.widen r.value) + numerical64 gv| ≤ 62 := by
    rw [hWRN]; exact le_trans (abs_add_le _ _) (by linarith only [hRB, hGvAbs])
  have hAdd := binary64_add_finite_error _ gv hWR hMul.1 (le_trans hAddB (by norm_num))
  set tot := (Conversion.widen r.value).add gv
  have hTotErr : |numerical64 tot - (numerical32 r.value + (127 / 128) * numerical32 v.value)| ≤
      1 / 1000000 := by
    have hId : numerical64 tot - (numerical32 r.value + (127 / 128) * numerical32 v.value) =
        (numerical64 tot - (numerical64 (Conversion.widen r.value) + numerical64 gv)) +
        (numerical64 gv - numerical64 (Conversion.widen defaultPlannerGamma.value) *
          numerical64 (Conversion.widen v.value)) := by
      rw [hWRN, hWGN, hWVN]; ring
    rw [hId]
    have hTri := abs_add_le
      (numerical64 tot - (numerical64 (Conversion.widen r.value) + numerical64 gv))
      (numerical64 gv - numerical64 (Conversion.widen defaultPlannerGamma.value) *
        numerical64 (Conversion.widen v.value))
    linarith only [hTri, hAdd.2, hMul.2]
  have hTotAbs : |numerical64 tot| ≤ 63 :=
    le_trans (plan_q_abs_le_of_sub hAdd.2 hAddB) (by norm_num)
  have hNar := b64_narrow_err_64 tot hAdd.1 (le_trans hTotAbs (by norm_num))
  have hNarAbs : |numerical32 (Conversion.narrow tot)| ≤ 64 :=
    le_trans (plan_q_abs_le_of_sub hNar.2 hTotAbs) (by norm_num)
  rw [project_eq_of_abs_le_range valueRange 64
    (by rw [valueRange_bounds.1]) (by rw [valueRange_bounds.2]) _ hNar.1 hNarAbs]
  have hId : numerical32 (Conversion.narrow tot) -
      (numerical32 r.value + (127 / 128) * numerical32 v.value) =
      (numerical32 (Conversion.narrow tot) - numerical64 tot) +
      (numerical64 tot - (numerical32 r.value + (127 / 128) * numerical32 v.value)) := by ring
  rw [hId]
  have hTri := abs_add_le (numerical32 (Conversion.narrow tot) - numerical64 tot)
    (numerical64 tot - (numerical32 r.value + (127 / 128) * numerical32 v.value))
  linarith only [hTri, hNar.2, hTotErr]

theorem smdpBellmanTarget_abs_le {g : StrictDiscount}
    (head : LinearHead 16) (pred : SmdpOptionPrediction 16 g)
    (R W B : ℚ) (hWNN : 0 ≤ W) (hTot : R + 16 * W + B ≤ 60)
    (hR : |numerical32 pred.reward.value| ≤ R)
    (hW : ∀ i : Fin 16, |numerical32 (head.weights.get i).value| ≤ W)
    (hB : |numerical32 head.bias.value| ≤ B) :
    |numerical32 (smdpBellmanTargetCosted head pred).val.value| ≤
      R + 16 * W + B + 1 / 20000 := by
  simp only [smdpBellmanTargetCosted, CostedWith.bind_val,
    CostedWith.mapSite_val, CostedWith.op_val]
  have hRNN : 0 ≤ R := le_trans (abs_nonneg _) hR
  have hBNN : 0 ≤ B := le_trans (abs_nonneg _) hB
  have hWLe : W ≤ 10 := by linarith only [hTot, hRNN, hBNN]
  have hD := dotProductWide16_approx head.weights pred.discountedLatent W hWNN hWLe hW
  have hSAbs : |((List.finRange 16).map fun i =>
      numerical32 (head.weights.get i).value *
        numerical32 (pred.discountedLatent.get i).value).sum| ≤ 16 * W := by
    have hL : ∀ xs : List (Fin 16),
        |(xs.map fun i => numerical32 (head.weights.get i).value *
          numerical32 (pred.discountedLatent.get i).value).sum| ≤ (xs.length : ℚ) * W := by
      intro xs; induction xs with
      | nil => simp
      | cons i rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hP : |numerical32 (head.weights.get i).value *
            numerical32 (pred.discountedLatent.get i).value| ≤ W := by
          rw [abs_mul]
          simpa only [mul_one] using mul_le_mul (hW i)
            (latentScalar_abs_le (pred.discountedLatent.get i)) (abs_nonneg _) hWNN
        have hTri := abs_add_le
          (numerical32 (head.weights.get i).value * numerical32 (pred.discountedLatent.get i).value)
          (rest.map fun i => numerical32 (head.weights.get i).value *
            numerical32 (pred.discountedLatent.get i).value).sum
        linarith only [hTri, hP, ih]
    have h16 := hL (List.finRange 16); rw [List.length_finRange] at h16; exact_mod_cast h16
  have hDAbs : |numerical64 (dotProductWideCosted head.weights pred.discountedLatent).val| ≤
      16 * W + 1 / 1000000 := plan_q_abs_le_of_sub hD.2 hSAbs
  have hWR := Conversion.widen_finite pred.reward.value pred.reward.legal.1
  have hWRN := numerical_widen_exact pred.reward.value pred.reward.legal.1
  have hRDB : |numerical64 (Conversion.widen pred.reward.value) +
      numerical64 (dotProductWideCosted head.weights pred.discountedLatent).val| ≤
      R + 16 * W + 1 / 1000000 := by
    rw [hWRN]; exact le_trans (abs_add_le _ _) (by linarith only [hR, hDAbs])
  have hRD := binary64_add_finite_error _ _ hWR hD.1 (by linarith only [hRDB, hTot, hBNN])
  set rd := (Conversion.widen pred.reward.value).add
    (dotProductWideCosted head.weights pred.discountedLatent).val
  have hRDAbs : |numerical64 rd| ≤ R + 16 * W + 2 / 1000000 := by
    have h1 := plan_q_abs_le_of_sub hRD.2 hRDB; linarith only [h1]
  have hGt : 0 ≤ numerical32 pred.gammaTau.value ∧ numerical32 pred.gammaTau.value ≤ 1 :=
    strictDiscount_bounds (OptionDiscount.toStrictDiscount pred.gammaTau)
  have hWB := Conversion.widen_finite head.bias.value head.bias.legal.1
  have hWBN := numerical_widen_exact head.bias.value head.bias.legal.1
  have hWGt := Conversion.widen_finite pred.gammaTau.value pred.gammaTau.legal.1
  have hWGtN := numerical_widen_exact pred.gammaTau.value pred.gammaTau.legal.1
  have hBTB : |numerical64 (Conversion.widen head.bias.value) *
      numerical64 (Conversion.widen pred.gammaTau.value)| ≤ B := by
    rw [hWBN, hWGtN, abs_mul, abs_of_nonneg hGt.1]
    simpa only [mul_one] using mul_le_mul hB hGt.2 hGt.1 hBNN
  have hBT := binary64_mul_finite_error _ _ hWB hWGt
    (le_trans hBTB (by linarith only [hTot, hRNN, hWNN]))
  set bt := (Conversion.widen head.bias.value).mul (Conversion.widen pred.gammaTau.value)
  have hBTAbs : |numerical64 bt| ≤ B + 1 / 1000000 :=
    le_trans (plan_q_abs_le_of_sub hBT.2 hBTB) (by norm_num)
  have hTotB : |numerical64 rd + numerical64 bt| ≤ R + 16 * W + B + 3 / 1000000 :=
    le_trans (abs_add_le _ _) (by linarith only [hRDAbs, hBTAbs])
  have hTotAdd := binary64_add_finite_error rd bt hRD.1 hBT.1 (by linarith only [hTotB, hTot])
  set tot := rd.add bt
  have hTotAbs : |numerical64 tot| ≤ R + 16 * W + B + 4 / 1000000 := by
    have h1 := plan_q_abs_le_of_sub hTotAdd.2 hTotB; linarith only [h1]
  have hNar := b64_narrow_err_64 tot hTotAdd.1 (by linarith only [hTotAbs, hTot])
  have hNarAbs : |numerical32 (Conversion.narrow tot)| ≤ R + 16 * W + B + 1 / 20000 := by
    have h1 := plan_q_abs_le_of_sub hNar.2 hTotAbs; linarith only [h1]
  exact project_abs_le_of_zero_in valueRange (by rw [valueRange_bounds.1]; norm_num)
    (by rw [valueRange_bounds.2]; norm_num) _ hNar.1 _ hNarAbs

theorem maxValueScalar_abs_le (a b : ValueScalar) (M : ℚ)
    (ha : |numerical32 a.value| ≤ M) (hb : |numerical32 b.value| ≤ M) :
    |numerical32 (maxValueScalar a b).value| ≤ M := by
  unfold maxValueScalar; split <;> assumption

theorem updateActionTraceEntry_zero_of_zero (gamma : StrictDiscount) (tc : UnitProb)
    (prev : ModelTrace) (feat : LatentScalar) (isTaken : Bool)
    (hP : numerical32 prev.value = 0)
    (hF : isTaken = false ∨ numerical32 feat.value = 0) :
    numerical32 (updateActionTraceEntry gamma tc prev feat isTaken).value = 0 := by
  unfold updateActionTraceEntry
  split
  · have hGB := strictDiscount_bounds gamma
    have hTC := AcornVerif.V2.AgentV2Frame2Float.unitProb_bounds tc
    have hWG := Conversion.widen_finite _ gamma.legal.1
    have hWTC := Conversion.widen_finite _ tc.legal.1
    have hDecF := (binary64_mul_finite_error _ _ hWG hWTC (by
      rw [numerical_widen_exact _ gamma.legal.1, numerical_widen_exact _ tc.legal.1, abs_mul,
        abs_of_nonneg hGB.1, abs_of_nonneg hTC.1]
      exact le_trans (mul_le_mul hGB.2 hTC.2 hTC.1 zero_le_one) (by norm_num))).1
    have hWP := Conversion.widen_finite _ prev.legal.1
    have hWP0 : numerical64 (Conversion.widen prev.value) = 0 := by
      rw [numerical_widen_exact _ prev.legal.1, hP]
    have hDecP := b64_mul_zero_r _ _ hDecF hWP hWP0
    cases isTaken
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hN := narrow_zero_of_num64 _ hDecP.1 hDecP.2
      exact project_zero_of_num traceRange (by rw [traceRange_bounds.1]; norm_num)
        (by rw [traceRange_bounds.2]; norm_num) _ hN.1 hN.2
    · simp only [↓reduceIte]
      have hF0 : numerical32 feat.value = 0 := hF.resolve_left (by decide)
      have hWF := Conversion.widen_finite _ feat.legal.1
      have hWF0 : numerical64 (Conversion.widen feat.value) = 0 := by
        rw [numerical_widen_exact _ feat.legal.1, hF0]
      have hA := b64_add_zero_l _ _ hDecP.1 hWF hDecP.2 (by rw [hWF0, abs_zero]; norm_num)
      have hN := narrow_zero_of_num64 _ hA.1 (hA.2.trans hWF0)
      exact project_zero_of_num traceRange (by rw [traceRange_bounds.1]; norm_num)
        (by rw [traceRange_bounds.2]; norm_num) _ hN.1 hN.2
  · cases isTaken
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact binary32_zero_numerical
    · simp only [↓reduceIte]
      have hF0 : numerical32 feat.value = 0 := hF.resolve_left (by decide)
      exact project_zero_of_num traceRange (by rw [traceRange_bounds.1]; norm_num)
        (by rw [traceRange_bounds.2]; norm_num) _ feat.legal.1 hF0

theorem updateActionTraceEntry_from_zero_taken (gamma : StrictDiscount) (tc : UnitProb)
    (prev : ModelTrace) (feat : LatentScalar) (hP : numerical32 prev.value = 0) :
    numerical32 (updateActionTraceEntry gamma tc prev feat true).value =
      numerical32 feat.value := by
  unfold updateActionTraceEntry; simp only [↓reduceIte]
  have hF1 := latentScalar_abs_le feat
  split
  · have hGB := strictDiscount_bounds gamma
    have hTC := AcornVerif.V2.AgentV2Frame2Float.unitProb_bounds tc
    have hWG := Conversion.widen_finite _ gamma.legal.1
    have hWTC := Conversion.widen_finite _ tc.legal.1
    have hDecF := (binary64_mul_finite_error _ _ hWG hWTC (by
      rw [numerical_widen_exact _ gamma.legal.1, numerical_widen_exact _ tc.legal.1, abs_mul,
        abs_of_nonneg hGB.1, abs_of_nonneg hTC.1]
      exact le_trans (mul_le_mul hGB.2 hTC.2 hTC.1 zero_le_one) (by norm_num))).1
    have hWP := Conversion.widen_finite _ prev.legal.1
    have hWP0 : numerical64 (Conversion.widen prev.value) = 0 := by
      rw [numerical_widen_exact _ prev.legal.1, hP]
    have hDecP := b64_mul_zero_r _ _ hDecF hWP hWP0
    have hWF := Conversion.widen_finite _ feat.legal.1
    have hWFN := numerical_widen_exact _ feat.legal.1
    have hA := b64_add_zero_l _ _ hDecP.1 hWF hDecP.2
      (by rw [hWFN]; exact le_trans hF1 (by norm_num))
    have hNarF := narrow_finite_of_abs_le _ hA.1
      (by rw [hA.2, hWFN]; exact le_trans hF1 (by norm_num))
    have hNarR := narrow_roundNearestEven _ hA.1 hNarF
    rw [hA.2, hWFN, roundNearestEven_exact32 feat.value feat.legal.1] at hNarR
    have hNarN : numerical32 (Conversion.narrow _) = numerical32 feat.value := Rat.cast_inj.mp hNarR
    rw [project_eq_of_abs_le_range traceRange 64
      (by rw [traceRange_bounds.1]) (by rw [traceRange_bounds.2]) _ hNarF
      (by rw [hNarN]; exact le_trans hF1 (by norm_num)), hNarN]
  · rw [project_eq_of_abs_le_range traceRange 64
      (by rw [traceRange_bounds.1]) (by rw [traceRange_bounds.2]) _ feat.legal.1
      (le_trans hF1 (by norm_num))]

theorem updateActionTraceEntry_approx (tc : UnitProb) (prev : ModelTrace) (feat : LatentScalar)
    (isTaken : Bool) (hPB : |numerical32 prev.value| ≤ 10) :
    |numerical32 (updateActionTraceEntry defaultPlannerGamma tc prev feat isTaken).value -
      ((127 / 128) * numerical32 tc.value * numerical32 prev.value +
        if isTaken then numerical32 feat.value else 0)| ≤ 1 / 50000 := by
  unfold updateActionTraceEntry
  have hTC := AcornVerif.V2.AgentV2Frame2Float.unitProb_bounds tc
  have hF1 := latentScalar_abs_le feat
  by_cases hPos : (Binary32.zero.less defaultPlannerGamma.value &&
      Binary32.zero.less tc.value) = true
  · simp only [hPos, ↓reduceIte]
    have hWG := Conversion.widen_finite _ defaultPlannerGamma.legal.1
    have hWGN := (numerical_widen_exact _ defaultPlannerGamma.legal.1).trans defaultPlannerGamma_num
    have hWTC := Conversion.widen_finite _ tc.legal.1
    have hWTCN := numerical_widen_exact _ tc.legal.1
    have hWP := Conversion.widen_finite _ prev.legal.1
    have hWPN := numerical_widen_exact _ prev.legal.1
    have hDecB : |numerical64 (Conversion.widen defaultPlannerGamma.value) *
        numerical64 (Conversion.widen tc.value)| ≤ 1 := by
      rw [hWGN, hWTCN, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 127 / 128),
        abs_of_nonneg hTC.1]
      linarith only [hTC.2]
    have hDec := binary64_mul_finite_error _ _ hWG hWTC (le_trans hDecB (by norm_num))
    set dec := (Conversion.widen defaultPlannerGamma.value).mul (Conversion.widen tc.value)
    have hDecAbs : |numerical64 dec| ≤ 2 :=
      le_trans (plan_q_abs_le_of_sub hDec.2 hDecB) (by norm_num)
    have hMul := binary64_mul_finite_error dec _ hDec.1 hWP (by
      rw [hWPN, abs_mul]
      exact le_trans (mul_le_mul hDecAbs hPB (abs_nonneg _) (by norm_num)) (by norm_num))
    set dp := dec.mul (Conversion.widen prev.value)
    have hDpErr : |numerical64 dp - (127 / 128) * numerical32 tc.value * numerical32 prev.value| ≤
        1 / 1000000 := by
      have hId : numerical64 dp - (127 / 128) * numerical32 tc.value * numerical32 prev.value =
          (numerical64 dp - numerical64 dec * numerical64 (Conversion.widen prev.value)) +
          (numerical64 dec - numerical64 (Conversion.widen defaultPlannerGamma.value) *
            numerical64 (Conversion.widen tc.value)) * numerical32 prev.value := by
        rw [hWPN, hWGN, hWTCN]; ring
      rw [hId]
      have hTri := abs_add_le
        (numerical64 dp - numerical64 dec * numerical64 (Conversion.widen prev.value))
        ((numerical64 dec - numerical64 (Conversion.widen defaultPlannerGamma.value) *
          numerical64 (Conversion.widen tc.value)) * numerical32 prev.value)
      have hP : |(numerical64 dec - numerical64 (Conversion.widen defaultPlannerGamma.value) *
          numerical64 (Conversion.widen tc.value)) * numerical32 prev.value| ≤
          10 / 137438953472 := by
        rw [abs_mul]
        exact le_trans (mul_le_mul hDec.2 hPB (abs_nonneg _) (by norm_num)) (by norm_num)
      linarith only [hTri, hMul.2, hP]
    have hExP : |(127 / 128) * numerical32 tc.value * numerical32 prev.value| ≤ 10 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 127 / 128),
        abs_of_nonneg hTC.1]
      have h1 : (127 / 128) * numerical32 tc.value ≤ 1 := by linarith only [hTC.2]
      have h2 := mul_le_mul h1 hPB (abs_nonneg _) zero_le_one; linarith only [h2]
    have hDpAbs : |numerical64 dp| ≤ 11 :=
      le_trans (plan_q_abs_le_of_sub hDpErr hExP) (by norm_num)
    cases isTaken
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have hNar := b64_narrow_err_64 dp hMul.1 (le_trans hDpAbs (by norm_num))
      have hNarAbs : |numerical32 (Conversion.narrow dp)| ≤ 64 :=
        le_trans (plan_q_abs_le_of_sub hNar.2 hDpAbs) (by norm_num)
      rw [project_eq_of_abs_le_range traceRange 64
        (by rw [traceRange_bounds.1]) (by rw [traceRange_bounds.2]) _ hNar.1 hNarAbs]
      have hId : numerical32 (Conversion.narrow dp) -
          (127 / 128) * numerical32 tc.value * numerical32 prev.value =
          (numerical32 (Conversion.narrow dp) - numerical64 dp) +
          (numerical64 dp - (127 / 128) * numerical32 tc.value * numerical32 prev.value) := by ring
      rw [hId]
      have hTri := abs_add_le (numerical32 (Conversion.narrow dp) - numerical64 dp)
        (numerical64 dp - (127 / 128) * numerical32 tc.value * numerical32 prev.value)
      linarith only [hTri, hNar.2, hDpErr]
    · simp only [↓reduceIte]
      have hWF := Conversion.widen_finite _ feat.legal.1
      have hWFN := numerical_widen_exact _ feat.legal.1
      have hAdd := binary64_add_finite_error dp _ hMul.1 hWF (by
        rw [hWFN]; exact le_trans (abs_add_le _ _) (by linarith only [hDpAbs, hF1]))
      set tot := dp.add (Conversion.widen feat.value)
      have hTotErr : |numerical64 tot -
          ((127 / 128) * numerical32 tc.value * numerical32 prev.value +
            numerical32 feat.value)| ≤ 2 / 1000000 := by
        have hId : numerical64 tot -
            ((127 / 128) * numerical32 tc.value * numerical32 prev.value +
              numerical32 feat.value) =
            (numerical64 tot - (numerical64 dp + numerical64 (Conversion.widen feat.value))) +
            (numerical64 dp - (127 / 128) * numerical32 tc.value * numerical32 prev.value) := by
          rw [hWFN]; ring
        rw [hId]
        have hTri := abs_add_le
          (numerical64 tot - (numerical64 dp + numerical64 (Conversion.widen feat.value)))
          (numerical64 dp - (127 / 128) * numerical32 tc.value * numerical32 prev.value)
        linarith only [hTri, hAdd.2, hDpErr]
      have hTotEx : |(127 / 128) * numerical32 tc.value * numerical32 prev.value +
          numerical32 feat.value| ≤ 11 :=
        le_trans (abs_add_le _ _) (by linarith only [hExP, hF1])
      have hTotAbs : |numerical64 tot| ≤ 13 :=
        le_trans (plan_q_abs_le_of_sub hTotErr hTotEx) (by norm_num)
      have hNar := b64_narrow_err_64 tot hAdd.1 (le_trans hTotAbs (by norm_num))
      have hNarAbs : |numerical32 (Conversion.narrow tot)| ≤ 64 :=
        le_trans (plan_q_abs_le_of_sub hNar.2 hTotAbs) (by norm_num)
      rw [project_eq_of_abs_le_range traceRange 64
        (by rw [traceRange_bounds.1]) (by rw [traceRange_bounds.2]) _ hNar.1 hNarAbs]
      have hId : numerical32 (Conversion.narrow tot) -
          ((127 / 128) * numerical32 tc.value * numerical32 prev.value +
            numerical32 feat.value) =
          (numerical32 (Conversion.narrow tot) - numerical64 tot) +
          (numerical64 tot -
            ((127 / 128) * numerical32 tc.value * numerical32 prev.value +
              numerical32 feat.value)) := by
        ring
      rw [hId]
      have hTri := abs_add_le (numerical32 (Conversion.narrow tot) - numerical64 tot)
        (numerical64 tot -
          ((127 / 128) * numerical32 tc.value * numerical32 prev.value + numerical32 feat.value))
      linarith only [hTri, hNar.2, hTotErr]
  · have hFalse := Bool.eq_false_iff.mpr hPos
    simp only [hFalse, Bool.false_eq_true, ↓reduceIte]
    have hGPos : Binary32.zero.less defaultPlannerGamma.value = true := by decide
    rw [hGPos, Bool.true_and] at hFalse
    have hTC0 : numerical32 tc.value = 0 := by
      have hNL :=
        (numerical32_less .zero tc.value binary32_zero_finite tc.legal.1).symm.trans hFalse
      rw [binary32_zero_numerical] at hNL
      have hLe : numerical32 tc.value ≤ 0 := not_lt.mp (of_decide_eq_false hNL)
      exact le_antisymm hLe hTC.1
    rw [hTC0, mul_zero, zero_mul, zero_add]
    cases isTaken
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change |numerical32 Binary32.zero - 0| ≤ _; rw [binary32_zero_numerical]; norm_num
    · simp only [↓reduceIte]
      rw [project_eq_of_abs_le_range traceRange 64
        (by rw [traceRange_bounds.1]) (by rw [traceRange_bounds.2]) _ feat.legal.1
        (le_trans hF1 (by norm_num)), sub_self, abs_zero]; norm_num

theorem updateStateTraceEntry_zero_of_zero (gamma : StrictDiscount) (tc rho : UnitProb)
    (prev : ModelTrace) (feat : LatentScalar)
    (hP : numerical32 prev.value = 0) (hF : numerical32 feat.value = 0) :
    numerical32 (updateStateTraceEntry gamma tc rho prev feat).value = 0 := by
  unfold updateStateTraceEntry
  split
  · have hGB := strictDiscount_bounds gamma
    have hTC := AcornVerif.V2.AgentV2Frame2Float.unitProb_bounds tc
    have hDecF := (binary64_mul_finite_error _ _ (Conversion.widen_finite _ gamma.legal.1)
      (Conversion.widen_finite _ tc.legal.1) (by
        rw [numerical_widen_exact _ gamma.legal.1, numerical_widen_exact _ tc.legal.1, abs_mul,
          abs_of_nonneg hGB.1, abs_of_nonneg hTC.1]
        exact le_trans (mul_le_mul hGB.2 hTC.2 hTC.1 zero_le_one) (by norm_num))).1
    have hDP := b64_mul_zero_r _ _ hDecF (Conversion.widen_finite _ prev.legal.1)
      (by rw [numerical_widen_exact _ prev.legal.1, hP])
    have hCF := b64_mul_zero_r _ _ (Conversion.widen_finite _ rho.legal.1)
      (Conversion.widen_finite _ feat.legal.1) (by rw [numerical_widen_exact _ feat.legal.1, hF])
    have hA := b64_add_zero_l _ _ hDP.1 hCF.1 hDP.2 (by rw [hCF.2, abs_zero]; norm_num)
    have hN := narrow_zero_of_num64 _ hA.1 (hA.2.trans hCF.2)
    exact project_zero_of_num traceRange (by rw [traceRange_bounds.1]; norm_num)
      (by rw [traceRange_bounds.2]; norm_num) _ hN.1 hN.2
  · exact binary32_zero_numerical

theorem updateStateTraceEntry_abs_le (tc rho : UnitProb) (prev : ModelTrace) (feat : LatentScalar)
    (P : ℚ) (hPB : |numerical32 prev.value| ≤ P) (hPLe : P ≤ 10) :
    |numerical32 (updateStateTraceEntry defaultPlannerGamma tc rho prev feat).value| ≤
      P + 1 + 1 / 50000 := by
  have hPNN : 0 ≤ P := le_trans (abs_nonneg _) hPB
  unfold updateStateTraceEntry
  split
  · have hTC := AcornVerif.V2.AgentV2Frame2Float.unitProb_bounds tc
    have hRho := AcornVerif.V2.AgentV2Frame2Float.unitProb_bounds rho
    have hF1 := latentScalar_abs_le feat
    have hWG := Conversion.widen_finite _ defaultPlannerGamma.legal.1
    have hWGN := (numerical_widen_exact _ defaultPlannerGamma.legal.1).trans defaultPlannerGamma_num
    have hWTC := Conversion.widen_finite _ tc.legal.1
    have hWTCN := numerical_widen_exact _ tc.legal.1
    have hDecB : |numerical64 (Conversion.widen defaultPlannerGamma.value) *
        numerical64 (Conversion.widen tc.value)| ≤ 1 := by
      rw [hWGN, hWTCN, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 127 / 128),
        abs_of_nonneg hTC.1]
      linarith only [hTC.2]
    have hDec := binary64_mul_finite_error _ _ hWG hWTC (le_trans hDecB (by norm_num))
    set dec := (Conversion.widen defaultPlannerGamma.value).mul (Conversion.widen tc.value)
    have hDecAbs : |numerical64 dec| ≤ 1 + 1 / 100000000 :=
      le_trans (plan_q_abs_le_of_sub hDec.2 hDecB) (by norm_num)
    have hWP := Conversion.widen_finite _ prev.legal.1
    have hWPN := numerical_widen_exact _ prev.legal.1
    have hDPB : |numerical64 dec * numerical64 (Conversion.widen prev.value)| ≤
        P + 1 / 10000000 := by
      rw [hWPN, abs_mul]
      have h1 := mul_le_mul hDecAbs hPB (abs_nonneg _) (by norm_num)
      linarith only [h1, hPLe]
    have hDP := binary64_mul_finite_error dec _ hDec.1 hWP (by linarith only [hDPB, hPLe])
    have hDPAbs : |numerical64 (dec.mul (Conversion.widen prev.value))| ≤ P + 2 / 10000000 := by
      have h1 := plan_q_abs_le_of_sub hDP.2 hDPB; linarith only [h1]
    have hWR := Conversion.widen_finite _ rho.legal.1
    have hWRN := numerical_widen_exact _ rho.legal.1
    have hWF := Conversion.widen_finite _ feat.legal.1
    have hWFN := numerical_widen_exact _ feat.legal.1
    have hCB : |numerical64 (Conversion.widen rho.value) *
        numerical64 (Conversion.widen feat.value)| ≤ 1 := by
      rw [hWRN, hWFN, abs_mul, abs_of_nonneg hRho.1]
      simpa only [mul_one] using mul_le_mul hRho.2 hF1 (abs_nonneg _) zero_le_one
    have hCur := binary64_mul_finite_error _ _ hWR hWF (le_trans hCB (by norm_num))
    have hCurAbs : |numerical64 ((Conversion.widen rho.value).mul
        (Conversion.widen feat.value))| ≤ 1 + 1 / 10000000 :=
      le_trans (plan_q_abs_le_of_sub hCur.2 hCB) (by norm_num)
    have hSumB : |numerical64 (dec.mul (Conversion.widen prev.value)) +
        numerical64 ((Conversion.widen rho.value).mul (Conversion.widen feat.value))| ≤
        P + 1 + 3 / 10000000 :=
      le_trans (abs_add_le _ _) (by linarith only [hDPAbs, hCurAbs])
    have hAdd := binary64_add_finite_error _ _ hDP.1 hCur.1 (by linarith only [hSumB, hPLe])
    set tot := (dec.mul (Conversion.widen prev.value)).add
      ((Conversion.widen rho.value).mul (Conversion.widen feat.value))
    have hTotAbs : |numerical64 tot| ≤ P + 1 + 4 / 10000000 := by
      have h1 := plan_q_abs_le_of_sub hAdd.2 hSumB; linarith only [h1]
    have hNar := b64_narrow_err_64 tot hAdd.1 (by linarith only [hTotAbs, hPLe])
    have hNarAbs : |numerical32 (Conversion.narrow tot)| ≤ P + 1 + 1 / 50000 := by
      have h1 := plan_q_abs_le_of_sub hNar.2 hTotAbs; linarith only [h1]
    exact project_abs_le_of_zero_in traceRange (by rw [traceRange_bounds.1]; norm_num)
      (by rw [traceRange_bounds.2]; norm_num) _ hNar.1 _ hNarAbs
  · change |numerical32 Binary32.zero| ≤ _; rw [binary32_zero_numerical, abs_zero]
    linarith only [hPNN]

end AcornVerif.V2.AgentV2PerceivingFrame2PlanOps
