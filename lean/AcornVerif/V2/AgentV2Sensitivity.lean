module

public import AcornVerif.V2.AgentV2SensitivityFloat
public import AcornVerif.V2.DiagonalRtu
public import AcornVerif.CsluEquiv
public import AcornVerif.PortableExpError

@[expose] public section

namespace AcornVerif.V2.AgentV2Sensitivity

open Acorn Acorn.Poly Acorn.Wire Acorn.DiagonalRtu Acorn.R2A2Cap
  Acorn.V2.LatentActionModel Acorn.V2.Agent
  AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
  AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
  AcornVerif.V2.DiagonalRtu AcornVerif.V2.RealSwiftTd
  AcornVerif.PortableActivationError AcornVerif.PortableExpError
  AcornVerif.V2.AgentV2SensitivityFloat
open Float.Model (Format)

abbrev emptyObs (maxTokens maxScalars : Nat) : StructuredObs maxTokens maxScalars :=
  AgentV2SensitivityFloat.emptyObs maxTokens maxScalars

abbrev singleTokenObs {maxTokens maxScalars : Nat} (hTok : 0 < maxTokens)
    (word : Features.SensorWord) : StructuredObs maxTokens maxScalars :=
  AgentV2SensitivityFloat.singleTokenObs (maxScalars := maxScalars) hTok word

abbrev singleScalarObs {maxTokens maxScalars : Nat} (idx : Fin maxScalars) (val : UnitScalar) :
    StructuredObs maxTokens maxScalars :=
  AgentV2SensitivityFloat.singleScalarObs (maxTokens := maxTokens) idx val

theorem encodeObs_empty_zero {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (i : Fin cfg.obsDim) :
    (encodeObs cfg (emptyObs maxTokens maxScalars)).get i = zeroLatent :=
  AgentV2SensitivityFloat.encodeObs_empty_zero cfg i

private theorem b64_zero_abs_le_4000 : |(0 : ℚ)| ≤ 4000 := by norm_num

private theorem linearPre1_zero_of_zero (dyn : UnitDynamics)
    (hDyn : dyn.g.Finite ∧ dyn.phi.Finite ∧ dyn.gamma.Finite)
    (h1 h2 : Binary32) (hH1 : h1.Finite ∧ numerical32 h1 = 0)
    (hH2 : h2.Finite ∧ numerical32 h2 = 0)
    (u : Binary64) (hU : u.Finite ∧ numerical64 u = 0) :
    (linearPre1 dyn (Conversion.widen h1) (Conversion.widen h2) u).Finite ∧
      numerical64 (linearPre1 dyn (Conversion.widen h1) (Conversion.widen h2) u) = 0 := by
  unfold linearPre1
  have m1 := b64_mul_zero_r _ _ hDyn.1 (Conversion.widen_finite _ hH1.1)
    (by rw [numerical_widen_exact _ hH1.1, hH1.2])
  have m2 := b64_mul_zero_r _ _ hDyn.2.1 (Conversion.widen_finite _ hH2.1)
    (by rw [numerical_widen_exact _ hH2.1, hH2.2])
  have s1 := b64_sub_zero_zero _ _ m1.1 m2.1 m1.2 m2.2
  have m3 := b64_mul_zero_r _ _ hDyn.2.2 hU.1 hU.2
  have a1 := b64_add_zero_l _ _ s1.1 m3.1 s1.2 (by rw [m3.2]; exact b64_zero_abs_le_4000)
  exact ⟨a1.1, a1.2.trans m3.2⟩

private theorem linearPre2_zero_of_zero (dyn : UnitDynamics)
    (hDyn : dyn.g.Finite ∧ dyn.phi.Finite ∧ dyn.gamma.Finite)
    (h1 h2 : Binary32) (hH1 : h1.Finite ∧ numerical32 h1 = 0)
    (hH2 : h2.Finite ∧ numerical32 h2 = 0)
    (u : Binary64) (hU : u.Finite ∧ numerical64 u = 0) :
    (linearPre2 dyn (Conversion.widen h1) (Conversion.widen h2) u).Finite ∧
      numerical64 (linearPre2 dyn (Conversion.widen h1) (Conversion.widen h2) u) = 0 := by
  unfold linearPre2
  have m1 := b64_mul_zero_r _ _ hDyn.1 (Conversion.widen_finite _ hH2.1)
    (by rw [numerical_widen_exact _ hH2.1, hH2.2])
  have m2 := b64_mul_zero_r _ _ hDyn.2.1 (Conversion.widen_finite _ hH1.1)
    (by rw [numerical_widen_exact _ hH1.1, hH1.2])
  have s1 := b64_add_zero_l _ _ m1.1 m2.1 m1.2 (by rw [m2.2]; exact b64_zero_abs_le_4000)
  have m3 := b64_mul_zero_r _ _ hDyn.2.2 hU.1 hU.2
  have a1 := b64_add_zero_l _ _ s1.1 m3.1 (s1.2.trans m2.2)
    (by rw [m3.2]; exact b64_zero_abs_le_4000)
  exact ⟨a1.1, a1.2.trans m3.2⟩

theorem rtu_linearStep_zero_of_zero {units inputDim : Nat}
    (params : Acorn.DiagonalRtu.Params units inputDim)
    (hDynFin : ∀ u : Fin units,
      let dyn := UnitDynamics.compute (params.nuLog.get u) (params.thetaLog.get u)
      dyn.g.Finite ∧ dyn.phi.Finite ∧ dyn.gamma.Finite)
    (rtu : Acorn.DiagonalRtu.LinearState units inputDim) (hRtu : RtuZeroHidden rtu)
    (x : Vector Binary32 inputDim)
    (hx : ∀ j : Fin inputDim, (x.get j).Finite ∧ numerical32 (x.get j) = 0) :
    let res := (Acorn.DiagonalRtu.linearStepCosted .tanh params rtu x).val
    RtuZeroHidden res.2 ∧
      (∀ u : Fin units, (res.1.out1.get u).Finite ∧ numerical32 (res.1.out1.get u) = 0) ∧
      (∀ u : Fin units, (res.1.out2.get u).Finite ∧ numerical32 (res.1.out2.get u) = 0) := by
  have hUnit : ∀ u : Fin units,
      let r := (Acorn.DiagonalRtu.linearUnitStepCosted .tanh params rtu x u).val
      ((r.h1.value = Binary32.zero ∨ r.h1.value = Binary32.zero.negate) ∧
        (r.h2.value = Binary32.zero ∨ r.h2.value = Binary32.zero.negate)) ∧
      (r.out1.Finite ∧ numerical32 r.out1 = 0) ∧
      (r.out2.Finite ∧ numerical32 r.out2 = 0) := fun u => by
    let dyn := UnitDynamics.compute (params.nuLog.get u) (params.thetaLog.get u)
    have hPre1 := linearPre1_zero_of_zero dyn (hDynFin u) (rtu.h1.get u).value (rtu.h2.get u).value
      (b32_zero_or_negZero_num _ (hRtu.1 u)) (b32_zero_or_negZero_num _ (hRtu.2 u))
      (Acorn.DiagonalRtu.dotProduct64 (params.wx1.get u) x)
      (dotProduct64_zero_rhs (params.wx1.get u) x hx)
    have hPre2 := linearPre2_zero_of_zero dyn (hDynFin u) (rtu.h1.get u).value (rtu.h2.get u).value
      (b32_zero_or_negZero_num _ (hRtu.1 u)) (b32_zero_or_negZero_num _ (hRtu.2 u))
      (Acorn.DiagonalRtu.dotProduct64 (params.wx2.get u) x)
      (dotProduct64_zero_rhs (params.wx2.get u) x hx)
    have hN1 := narrow_zero_of_num64 _ hPre1.1 hPre1.2
    have hN2 := narrow_zero_of_num64 _ hPre2.1 hPre2.2
    have hFb1 : (Acorn.DiagonalRtu.Finite32.orFallback (rtu.h1.get u)
        (Conversion.narrow (linearPre1 dyn (Conversion.widen (rtu.h1.get u).value)
          (Conversion.widen (rtu.h2.get u).value)
          (Acorn.DiagonalRtu.dotProduct64 (params.wx1.get u) x)))).value =
        Conversion.narrow (linearPre1 dyn (Conversion.widen (rtu.h1.get u).value)
          (Conversion.widen (rtu.h2.get u).value)
          (Acorn.DiagonalRtu.dotProduct64 (params.wx1.get u) x)) := by
      unfold Acorn.DiagonalRtu.Finite32.orFallback
      exact congrArg Acorn.DiagonalRtu.Finite32.value (dite_eq_left hN1.1)
    have hFb2 : (Acorn.DiagonalRtu.Finite32.orFallback (rtu.h2.get u)
        (Conversion.narrow (linearPre2 dyn (Conversion.widen (rtu.h1.get u).value)
          (Conversion.widen (rtu.h2.get u).value)
          (Acorn.DiagonalRtu.dotProduct64 (params.wx2.get u) x)))).value =
        Conversion.narrow (linearPre2 dyn (Conversion.widen (rtu.h1.get u).value)
          (Conversion.widen (rtu.h2.get u).value)
          (Acorn.DiagonalRtu.dotProduct64 (params.wx2.get u) x)) := by
      unfold Acorn.DiagonalRtu.Finite32.orFallback
      exact congrArg Acorn.DiagonalRtu.Finite32.value (dite_eq_left hN2.1)
    have hT1 := tanhWide64_zero_of_num64 _ (Conversion.widen_finite _ hN1.1)
      (by rw [numerical_widen_exact _ hN1.1, hN1.2])
    have hT2 := tanhWide64_zero_of_num64 _ (Conversion.widen_finite _ hN2.1)
      (by rw [numerical_widen_exact _ hN2.1, hN2.2])
    have hO1 := narrow_zero_of_num64 _ hT1.1 hT1.2
    have hO2 := narrow_zero_of_num64 _ hT2.1 hT2.2
    simp only [Acorn.DiagonalRtu.linearUnitStepCosted, PostActivation.eval64,
      CostedWith.bind_val, CostedWith.op_val, CostedWith.pure_val]
    have hDot1 : (Acorn.DiagonalRtu.dotProduct64Costed (params.wx1.get u) x).val =
        Acorn.DiagonalRtu.dotProduct64 (params.wx1.get u) x := rfl
    have hDot2 : (Acorn.DiagonalRtu.dotProduct64Costed (params.wx2.get u) x).val =
        Acorn.DiagonalRtu.dotProduct64 (params.wx2.get u) x := rfl
    change ((_ = _ ∨ _ = _) ∧ (_ = _ ∨ _ = _)) ∧ _ ∧ _
    rw [hDot1, hDot2]
    dsimp only [dyn] at hFb1 hFb2 hN1 hN2 hO1 hO2
    rw [hFb1, hFb2]
    exact ⟨⟨b32_eq_zero_or_negZero _ hN1.1 hN1.2,
      b32_eq_zero_or_negZero _ hN2.1 hN2.2⟩, hO1, hO2⟩
  simp only [Acorn.DiagonalRtu.linearStepCosted, CostedWith.bind_val, CostedWith.ofFn_val,
    CostedWith.mapVector_val, CostedWith.op_val, CostedWith.pure_val]
  refine ⟨⟨fun u => ?_, fun u => ?_⟩, fun u => ?_, fun u => ?_⟩
  · rw [vec_get_map, vec_get_ofFn]; exact (hUnit u).1.1
  · rw [vec_get_map, vec_get_ofFn]; exact (hUnit u).1.2
  · rw [vec_get_map, vec_get_ofFn]; exact (hUnit u).2.1
  · rw [vec_get_map, vec_get_ofFn]; exact (hUnit u).2.2

theorem encodeAndRtuLatent_zeroLatent_of_emptyObs {maxTokens maxScalars : Nat}
    (cfg : AgentConfig) (state : State cfg) (hRtu : RtuZeroHidden state.rtuState)
    (obs : StructuredObs maxTokens maxScalars) (hObs : obs = emptyObs maxTokens maxScalars) :
    let fwd := (encodeAndRtuLatentCosted cfg state obs).val
    (∀ i : Fin cfg.latentDim,
      (fwd.zLatent.get i).value = Binary32.zero ∨
        (fwd.zLatent.get i).value = Binary32.zero.negate) ∧
      RtuZeroHidden fwd.nextRtuState := by
  subst hObs
  have hObsZ : ∀ j : Fin cfg.obsDim,
      ((unitScalarVecToBinary32 (encodeObs cfg (emptyObs maxTokens maxScalars))).get j).Finite ∧
        numerical32 ((unitScalarVecToBinary32
          (encodeObs cfg (emptyObs maxTokens maxScalars))).get j) = 0 := fun j => by
    unfold unitScalarVecToBinary32
    have hG : (Vector.ofFn fun i : Fin cfg.obsDim =>
        ((encodeObs cfg (emptyObs maxTokens maxScalars)).get i).value).get j = Binary32.zero := by
      rw [vec_get_ofFn, encodeObs_empty_zero]; rfl
    rw [hG]; exact ⟨binary32_zero_finite, binary32_zero_numerical⟩
  have hDynFin : ∀ u : Fin cfg.rtuUnits,
      let dyn := UnitDynamics.compute (state.rtuParams.nuLog.get u) (state.rtuParams.thetaLog.get u)
      dyn.g.Finite ∧ dyn.phi.Finite ∧ dyn.gamma.Finite := fun u =>
    let h := unitDynamics_finite_and_contractive
      (state.rtuParams.nuLog.get u) (state.rtuParams.thetaLog.get u)
    ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩
  have hRtuStep := rtu_linearStep_zero_of_zero state.rtuParams hDynFin state.rtuState hRtu _ hObsZ
  have hNextRtu : RtuZeroHidden
      (encodeAndRtuLatentCosted cfg state (emptyObs maxTokens maxScalars)).val.nextRtuState := by
    rw [encodeAndRtuLatent_nextRtuState_eq]
    exact hRtuStep.1
  refine ⟨fun i => ?_, hNextRtu⟩
  rw [encodeAndRtuLatent_zLatent_get]
  dsimp only
  split
  · rename_i hj
    have hO := hRtuStep.2.1 ⟨i.val, hj⟩
    rcases b32_eq_zero_or_negZero _ hO.1 hO.2 with hEq | hEq
    · rw [hEq]; left; decide
    · rw [hEq]; right; decide
  · rename_i hj
    have hLt : i.val - cfg.rtuUnits < cfg.rtuUnits := by
      have h := i.isLt; unfold AgentConfig.latentDim AgentConfig.rtuFeatureDim at h; omega
    have hO := hRtuStep.2.2 ⟨i.val - cfg.rtuUnits, hLt⟩
    rcases b32_eq_zero_or_negZero _ hO.1 hO.2 with hEq | hEq
    · rw [hEq]; left; decide
    · rw [hEq]; right; decide

private theorem q_abs_ge_of_sub {x y c e : ℚ} (hSub : |x - y| ≤ e) (hy : c ≤ |y|) :
    c - e ≤ |x| :=
  (sub_le_sub_right hy e).trans
    (sub_le_comm.mp ((abs_sub_abs_le_abs_sub y x).trans (by rw [abs_sub_comm]; exact hSub)))

private theorem q_abs_le_of_sub {x y c e : ℚ} (hSub : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e :=
  (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub x y).trans hSub)).trans (add_le_add_left hy e)

private theorem r_abs_ge_of_sub {x y c e : ℝ} (hSub : |x - y| ≤ e) (hy : c ≤ |y|) :
    c - e ≤ |x| :=
  (sub_le_sub_right hy e).trans
    (sub_le_comm.mp ((abs_sub_abs_le_abs_sub y x).trans (by rw [abs_sub_comm]; exact hSub)))

private theorem r_abs_le_of_sub {x y c e : ℝ} (hSub : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e :=
  (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub x y).trans hSub)).trans (add_le_add_left hy e)

private theorem r_of_q {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Rat.cast_le.mpr h

private theorem exp_one_lo_hi :
    ((271 / 100 : ℚ) : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ ((2719 / 1000 : ℚ) : ℝ) :=
  ⟨le_trans (by norm_num) (le_of_lt Real.exp_one_gt_d9),
    le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)⟩

private theorem exp_neg52_and_32_bounds :
    ((8 / 100 : ℚ) : ℝ) ≤ Real.exp ((-(5 / 2) : ℚ) : ℝ) ∧
    ((4 : ℚ) : ℝ) ≤ Real.exp ((3 / 2 : ℚ) : ℝ) ∧
    Real.exp ((3 / 2 : ℚ) : ℝ) ≤ ((5 : ℚ) : ℝ) := by
  have h1 := exp_one_lo_hi
  have hSq52 : Real.exp ((5 / 2 : ℚ) : ℝ) ^ 2 ≤ ((125 / 10 : ℚ) : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have hE5 : Real.exp ((2 : Nat) * ((5 / 2 : ℚ) : ℝ)) = Real.exp 1 ^ 5 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hE5]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h1.2 5).trans (by norm_num)
  have h52Hi : Real.exp ((5 / 2 : ℚ) : ℝ) ≤ ((125 / 10 : ℚ) : ℝ) :=
    le_of_sq_le_sq hSq52 (by norm_num)
  have hNeg52 : ((8 / 100 : ℚ) : ℝ) ≤ Real.exp ((-(5 / 2) : ℚ) : ℝ) := by
    rw [Rat.cast_neg, Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left h52Hi (by norm_num)).trans (by norm_num)
  have hSq32Lo : ((4 : ℚ) : ℝ) ^ 2 ≤ Real.exp ((3 / 2 : ℚ) : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have hE3 : Real.exp ((2 : Nat) * ((3 / 2 : ℚ) : ℝ)) = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hE3]
    exact (by norm_num : ((4 : ℚ) : ℝ) ^ 2 ≤ ((271 / 100 : ℚ) : ℝ) ^ 3).trans
      (pow_le_pow_left₀ (by norm_num) h1.1 3)
  have hSq32Hi : Real.exp ((3 / 2 : ℚ) : ℝ) ^ 2 ≤ ((5 : ℚ) : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have hE3 : Real.exp ((2 : Nat) * ((3 / 2 : ℚ) : ℝ)) = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hE3]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h1.2 3).trans (by norm_num)
  exact ⟨hNeg52, le_of_sq_le_sq hSq32Lo (Real.exp_pos _).le, le_of_sq_le_sq hSq32Hi (by norm_num)⟩

private theorem realTanh_le_765_of_abs_le_one {r : ℝ} (hAbsLe : |r| ≤ 1) :
    |realTanh r| ≤ ((765 / 1000 : ℚ) : ℝ) := by
  rw [realTanh_abs_eq, realTanh_eq_neg_exp]
  have hE2Hi : Real.exp (2 * |r|) ≤ ((74 / 10 : ℚ) : ℝ) := by
    have hM := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hAbsLe zero_le_two)
    rw [mul_one] at hM
    have hSq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hSq] at hM
    exact hM.trans ((pow_le_pow_left₀ (Real.exp_pos _).le exp_one_lo_hi.2 2).trans (by norm_num))
  have hENeg : ((135 / 1000 : ℚ) : ℝ) ≤ Real.exp (-(2 * |r|)) := by
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hE2Hi (by norm_num)).trans (by norm_num)
  have hDen : (0 : ℝ) < 1 + Real.exp (-(2 * |r|)) := add_pos zero_lt_one (Real.exp_pos _)
  rw [div_le_iff₀ hDen, mul_add, mul_one, sub_le_iff_le_add, add_assoc, ← add_one_mul]
  exact (by norm_num : (1 : ℝ) ≤ ((765 / 1000 : ℚ) : ℝ) +
    (((765 / 1000 : ℚ) : ℝ) + 1) * ((135 / 1000 : ℚ) : ℝ)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hENeg (by norm_num)) _)

private theorem realTanh_abs_le_abs (r : ℝ) : |realTanh r| ≤ |r| := by
  rw [realTanh_abs_eq]
  have hPos : (0 : ℝ) ≤ |r| := abs_nonneg r
  rw [realTanh_eq_neg_exp]
  have hDen : (0 : ℝ) < 1 + Real.exp (-(2 * |r|)) := add_pos zero_lt_one (Real.exp_pos _)
  rw [div_le_iff₀ hDen, mul_add, mul_one]
  have hMono : MonotoneOn (fun x : ℝ => x * (1 + Real.exp (-(2 * x))) - (1 - Real.exp (-(2 * x))))
      (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · fun_prop
    · intro x hx
      have hArg : HasDerivAt (fun y : ℝ => -(2 * y)) (-2) x := by
        have h1 := ((hasDerivAt_id' x).const_mul (2 : ℝ)).neg
        rw [mul_one] at h1
        exact h1
      have hExp : HasDerivAt (fun y : ℝ => Real.exp (-(2 * y)))
          (Real.exp (-(2 * x)) * -2) x := hArg.exp
      have hD : HasDerivAt
          (fun y : ℝ => y * (1 + Real.exp (-(2 * y))) - (1 - Real.exp (-(2 * y))))
          ((1 * (1 + Real.exp (-(2 * x))) + x * (Real.exp (-(2 * x)) * -2)) -
            (-(Real.exp (-(2 * x)) * -2))) x :=
        ((hasDerivAt_id' x).mul (hExp.const_add 1)).sub (hExp.const_sub 1)
      rw [hD.deriv]
      rw [interior_Ici] at hx
      have hKey : (1 : ℝ) - (1 + 2 * x) * Real.exp (-(2 * x)) ≥ 0 := by
        have hP : 1 + 2 * x ≤ Real.exp (2 * x) := by
          rw [add_comm]; exact Real.add_one_le_exp (2 * x)
        have hM := mul_le_mul_of_nonneg_right hP (Real.exp_pos (-(2 * x))).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hM
        linarith
      linarith
  have h0 := hMono (le_refl (0 : ℝ)) hPos hPos
  dsimp only at h0
  rw [mul_zero, neg_zero, Real.exp_zero, zero_mul, sub_self, sub_zero] at h0
  linarith

private theorem v2InitialNuLog0_spec :
    Portable.expSaturation (v2InitialNuLog 0).value = none ∧
    numerical32 (v2InitialNuLog 0).value = 3 / 2 := by
  refine ⟨by decide, ?_⟩
  have h : numerical32 (⟨0x3fc00000⟩ : Binary32) = (1 : ℚ) * 12582912 * (2 : ℚ) ^ (-23 : Int) :=
    rfl
  change numerical32 (⟨0x3fc00000⟩ : Binary32) = 3 / 2
  rw [h]; norm_num

private theorem v2InitialRtuDyn0_gamma_bounds :
    let dyn := UnitDynamics.compute (v2InitialNuLog 0) ThetaLogParam.default
    dyn.gamma.Finite ∧ (37 / 100 : ℚ) ≤ numerical64 dyn.gamma ∧
      numerical64 dyn.gamma ≤ 1001 / 1000 := by
  obtain ⟨hSat, hVal⟩ := v2InitialNuLog0_spec
  have hExpW := exp_admitted_wide_rel_error (v2InitialNuLog 0).value hSat
  have hNuEq := Portable.expWide_eq_spec (v2InitialNuLog 0).value
  dsimp only at hExpW
  rw [← hNuEq] at hExpW
  let nu := Portable.expWide (v2InitialNuLog 0).value
  obtain ⟨_, hE32Lo, hE32Hi⟩ := exp_neg52_and_32_bounds
  have hExpLo : ((8 / 100 : ℚ) : ℝ) ≤ Real.exp (numerical32 (v2InitialNuLog 0).value : ℝ) := by
    rw [hVal]; exact (by norm_num : ((8 / 100 : ℚ) : ℝ) ≤ ((4 : ℚ) : ℝ)).trans hE32Lo
  have hExpHi : Real.exp (numerical32 (v2InitialNuLog 0).value : ℝ) ≤ ((5 : ℚ) : ℝ) := by
    rw [hVal]; exact hE32Hi
  have hEps41 : (2 : ℝ) ^ (-41 : Int) * Real.exp (numerical32 (v2InitialNuLog 0).value : ℝ) ≤
      ((1 / 1000000000 : ℚ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hExpHi (by norm_num)).trans (by norm_num)
  have hNuErrB := abs_le.mp (hExpW.2.2.trans hEps41)
  have hNuLo : (799 / 10000 : ℚ) ≤ numerical64 nu := Rat.cast_le (K := ℝ).mp
    ((r_of_q (by norm_num : (799 / 10000 : ℚ) ≤ 8 / 100 - 1 / 1000000000)).trans
      (by
        rw [Rat.cast_sub]
        exact (sub_le_sub_right hExpLo _).trans
          (sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp hNuErrB.1))))
  have hNuHi : numerical64 nu ≤ 6 := Rat.cast_le (K := ℝ).mp
    ((sub_le_iff_le_add'.mp hNuErrB.2).trans
      ((add_le_add_left hExpHi _).trans (by norm_num)))
  have h2Nu := binary64_mul_finite_error PortableTrig.two64 nu b64_two_fin hExpW.1 (by
    rw [b64_two_num, abs_of_nonneg (mul_nonneg zero_le_two
      ((by norm_num : (0 : ℚ) ≤ 799 / 10000).trans hNuLo))]
    exact (mul_le_mul_of_nonneg_left hNuHi zero_le_two).trans (by norm_num))
  let twoNu := PortableTrig.two64.mul nu
  have h2NuB := abs_le.mp h2Nu.2; rw [b64_two_num] at h2NuB
  have h2NuLo : (159 / 1000 : ℚ) ≤ numerical64 twoNu := by
    have hM : (1598 / 10000 : ℚ) ≤ 2 * numerical64 nu :=
      (by norm_num : (1598 / 10000 : ℚ) ≤ 2 * (799 / 10000)).trans
        (mul_le_mul_of_nonneg_left hNuLo zero_le_two)
    exact (by norm_num : (159 / 1000 : ℚ) ≤ 1598 / 10000 - 1 / 137438953472).trans
      ((sub_le_sub_right hM _).trans
        (sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp h2NuB.1)))
  have hS := expm1NegWide_error twoNu h2Nu.1 ((by norm_num : (0 : ℚ) ≤ 159 / 1000).trans h2NuLo)
  let s := PortableTrig.expm1NegWide twoNu
  have hSB : -((1 / 100000000 : ℚ) : ℝ) ≤ (numerical64 s : ℝ) -
      (1 - Real.exp (-(numerical64 twoNu : ℝ))) ∧
      (numerical64 s : ℝ) - (1 - Real.exp (-(numerical64 twoNu : ℝ))) ≤
      ((1 / 100000000 : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    exact abs_le.mp hS.2.2.2
  have hLoT : ((159 / 1000 : ℚ) : ℝ) ≤ (numerical64 twoNu : ℝ) := r_of_q h2NuLo
  have hSLoR : ((140 / 1000 : ℚ) : ℝ) ≤ (numerical64 s : ℝ) := by
    have hHalf : ((10795 / 10000 : ℚ) : ℝ) ≤ Real.exp ((numerical64 twoNu : ℝ) / 2) := by
      have hA := Real.add_one_le_exp ((numerical64 twoNu : ℝ) / 2)
      have h1 : ((10795 / 10000 : ℚ) : ℝ) ≤ (numerical64 twoNu : ℝ) / 2 + 1 := by
        have hD := div_le_div_of_nonneg_right hLoT zero_le_two
        linarith [show ((10795 / 10000 : ℚ) : ℝ) = ((159 / 1000 : ℚ) : ℝ) / 2 + 1 by norm_num]
      exact h1.trans hA
    have hP : ((11653 / 10000 : ℚ) : ℝ) ≤ Real.exp (numerical64 twoNu : ℝ) := by
      have hSq := pow_le_pow_left₀ (by norm_num) hHalf 2
      rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero] at hSq
      exact (by norm_num : ((11653 / 10000 : ℚ) : ℝ) ≤ ((10795 / 10000 : ℚ) : ℝ) ^ 2).trans hSq
    have hE : Real.exp (-(numerical64 twoNu : ℝ)) ≤ ((10000 / 11653 : ℚ) : ℝ) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      exact (by norm_num : (1 : ℝ) ≤ ((10000 / 11653 : ℚ) : ℝ) * ((11653 / 10000 : ℚ) : ℝ)).trans
        (mul_le_mul_of_nonneg_left hP (by norm_num))
    have h1mE : ((141 / 1000 : ℚ) : ℝ) ≤ 1 - Real.exp (-(numerical64 twoNu : ℝ)) := by
      have h := sub_le_sub_left hE 1
      have hC : ((141 / 1000 : ℚ) : ℝ) ≤ 1 - ((10000 / 11653 : ℚ) : ℝ) := by norm_num
      exact hC.trans h
    exact (r_of_q (by norm_num : (140 / 1000 : ℚ) ≤ 141 / 1000 - 1 / 100000000)).trans
      (by
        rw [Rat.cast_sub]
        exact (sub_le_sub_right h1mE _).trans
          (sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp hSB.1)))
  have hSHiR : (numerical64 s : ℝ) ≤ ((1001 / 1000 : ℚ) : ℝ) :=
    (r_of_q hS.2.2.1).trans (by norm_num)
  have hG := sqrtWide_normal_error s hS.1
    (le_trans (by norm_num) hSLoR)
    (hSHiR.trans (by norm_num))
  have hSqrtLo : ((374 / 1000 : ℚ) : ℝ) ≤ Real.sqrt (numerical64 s : ℝ) := by
    have h2 := Real.sqrt_le_sqrt
      ((by norm_num : ((374 / 1000 : ℚ) : ℝ) ^ 2 ≤ ((140 / 1000 : ℚ) : ℝ)).trans hSLoR)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ ((374 / 1000 : ℚ) : ℝ))] at h2
  have hSqrtHi : Real.sqrt (numerical64 s : ℝ) ≤ ((10005 / 10000 : ℚ) : ℝ) := by
    have h2 := Real.sqrt_le_sqrt
      (hSHiR.trans (by norm_num : ((1001 / 1000 : ℚ) : ℝ) ≤ ((10005 / 10000 : ℚ) : ℝ) ^ 2))
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ ((10005 / 10000 : ℚ) : ℝ))] at h2
  have hGEps : (2 : ℝ) ^ (-33 : Int) * Real.sqrt (numerical64 s : ℝ) ≤
      ((1 / 1000000000 : ℚ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hSqrtHi (by norm_num)).trans (by norm_num)
  have hGErrB := abs_le.mp (hG.2.2.trans hGEps)
  have hGLo : (37 / 100 : ℚ) ≤ numerical64 (PortableTrig.sqrtWide s) := Rat.cast_le (K := ℝ).mp
    ((r_of_q (by norm_num : (37 / 100 : ℚ) ≤ 374 / 1000 - 1 / 1000000000)).trans
      (by
        rw [Rat.cast_sub]
        exact (sub_le_sub_right hSqrtLo _).trans
          (sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp hGErrB.1))))
  have hGHi : numerical64 (PortableTrig.sqrtWide s) ≤ 1001 / 1000 := Rat.cast_le (K := ℝ).mp
    ((sub_le_iff_le_add'.mp hGErrB.2).trans ((add_le_add_left hSqrtHi _).trans (by norm_num)))
  dsimp only
  unfold UnitDynamics.compute
  dsimp only
  exact ⟨hG.1, hGLo, hGHi⟩

private theorem encodeObs_singleToken_entries {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (hTok : 0 < maxTokens) (word : Features.SensorWord) :
    let b : Fin cfg.obsDim :=
      ⟨(tokenBucket cfg.tokenBuckets cfg.tokenBucketsPos word).val,
        by unfold AgentConfig.obsDim; omega⟩
    let v := encodeObs cfg (singleTokenObs (maxScalars := maxScalars) hTok word)
    ((3 / 8 : ℚ) - 1 / 10000 ≤ |numerical32 (v.get b).value| ∧
      |numerical32 (v.get b).value| ≤ 77 / 100) ∧
    (∀ j : Fin cfg.obsDim, j ≠ b → v.get j = zeroLatent) := by
  let bt := tokenBucket cfg.tokenBuckets cfg.tokenBucketsPos word
  let b : Fin cfg.obsDim := ⟨bt.val, by unfold AgentConfig.obsDim; omega⟩
  have hSc : accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos
      (singleTokenObs (maxScalars := maxScalars) hTok word).scalars
      (singleTokenObs (maxScalars := maxScalars) hTok word).scalarMask =
      (Vector.replicate cfg.scalarBuckets PortableTrig.zero64,
        Vector.replicate cfg.scalarBuckets PortableTrig.zero64) := by
    unfold accumScalarsVal singleTokenObs
    exact foldl_scalar_allFalse cfg.scalarBuckets cfg.scalarBucketsPos _ _ _
  have hTokAcc : accumTokensVal cfg.tokenBuckets cfg.tokenBucketsPos
      (singleTokenObs (maxScalars := maxScalars) hTok word).tokens =
      (Vector.replicate cfg.tokenBuckets PortableTrig.zero64).set bt.val
        (PortableTrig.zero64.add (Acorn.V2.Agent.tokenContribution64 word)) bt.isLt := by
    unfold accumTokensVal singleTokenObs
    simp only [List.foldl_cons, List.foldl_nil]
    have hRep : (Vector.replicate cfg.tokenBuckets PortableTrig.zero64).get bt =
        PortableTrig.zero64 := Vector.getElem_replicate bt.isLt
    change (Vector.replicate cfg.tokenBuckets PortableTrig.zero64).set bt.val
      (((Vector.replicate cfg.tokenBuckets PortableTrig.zero64).get bt).add
        (Acorn.V2.Agent.tokenContribution64 word)) bt.isLt = _
    rw [hRep]
  constructor
  · have hGet : (encodeObs cfg (singleTokenObs (maxScalars := maxScalars) hTok word)).get b =
        Acorn.V2.Agent.narrowTanh64
          (PortableTrig.zero64.add (Acorn.V2.Agent.tokenContribution64 word)) := by
      have h1 := encodeObs_get_token cfg (singleTokenObs (maxScalars := maxScalars) hTok word) bt
      rw [h1, hTokAcc]
      exact congrArg Acorn.V2.Agent.narrowTanh64 (Vector.getElem_set_self bt.isLt)
    rw [hGet]
    obtain ⟨hcF, hcLo, hcHi⟩ := tokenContribution64_bounds word
    have hAdd := b64_add_zero_l _ _ b64_zero_fin hcF b64_zero_num (hcHi.trans (by norm_num))
    let x := PortableTrig.zero64.add (Acorn.V2.Agent.tokenContribution64 word)
    obtain ⟨hyF, hyLo, hyHi, hyErr⟩ := tanhWide64_finite_bounds_and_error x hAdd.1
    let y := PortableTrig.tanhWide64 x
    have hTanhLo : ((3 / 8 : ℚ) : ℝ) ≤ |realTanh (numerical64 x : ℝ)| := by
      rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
      apply realTanh_abs_ge_three_eighths
      rw [hAdd.2, ← Rat.cast_abs]
      have hCast := Rat.cast_le (K := ℝ).mpr hcLo
      rwa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hCast
    have hyErrQ : |(numerical64 y : ℝ) - realTanh (numerical64 x : ℝ)| ≤
        ((3 / 100000000 : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]; exact hyErr
    have hyAbsR : ((3 / 8 - 3 / 100000000 : ℚ) : ℝ) ≤ |(numerical64 y : ℝ)| := by
      rw [Rat.cast_sub]; exact r_abs_ge_of_sub hyErrQ hTanhLo
    have hyBd : |numerical64 y| ≤ 1 := abs_le.mpr ⟨hyLo, hyHi⟩
    have hN := narrow_error_of_abs_le y hyF (hyBd.trans (by norm_num))
    have hNR := narrow_roundNearestEven y hyF hN.1
    have hNLo : (-1 : ℚ) ≤ numerical32 (Conversion.narrow y) := Rat.cast_le (K := ℝ).mp (by
      rw [hNR, Rat.cast_neg, Rat.cast_one, ← roundNearestEven_binary32_negOne]
      exact roundNearestEven_mono Format.binary32
        (by have h := Rat.cast_le (K := ℝ).mpr hyLo; rwa [Rat.cast_neg, Rat.cast_one] at h))
    have hNHi : numerical32 (Conversion.narrow y) ≤ 1 := Rat.cast_le (K := ℝ).mp (by
      rw [hNR, Rat.cast_one, ← roundNearestEven_binary32_one]
      exact roundNearestEven_mono Format.binary32
        (by have h := Rat.cast_le (K := ℝ).mpr hyHi; rwa [Rat.cast_one] at h))
    have hCont : unitSigned.Contains (Conversion.narrow y) :=
      unitSigned_contains_of_bounds (Conversion.narrow y) hN.1 hNLo hNHi
    have hProj : (Acorn.V2.Agent.narrowTanh64 x).value = Conversion.narrow y := by
      unfold Acorn.V2.Agent.narrowTanh64; exact unitSigned.saturate_identity _ hCont
    rw [hProj]
    have hAbsQ : (3 / 8 : ℚ) - 3 / 100000000 ≤ |numerical64 y| :=
      Rat.cast_le (K := ℝ).mp (by rw [Rat.cast_abs]; exact hyAbsR)
    have hLo := q_abs_ge_of_sub hN.2 hAbsQ
    have hxLe1R : |(numerical64 x : ℝ)| ≤ 1 := by
      rw [hAdd.2, ← Rat.cast_abs]; simpa only [Rat.cast_one] using r_of_q hcHi
    have hyAbsHiR := r_abs_le_of_sub hyErrQ (realTanh_le_765_of_abs_le_one hxLe1R)
    have hyAbsHiQ : |numerical64 y| ≤ 766 / 1000 := Rat.cast_le (K := ℝ).mp (by
      rw [Rat.cast_abs]; exact hyAbsHiR.trans (by norm_num))
    exact ⟨(by norm_num : (3 / 8 : ℚ) - 1 / 10000 ≤
        3 / 8 - 3 / 100000000 - 1 / 1048576).trans hLo,
      (q_abs_le_of_sub hN.2 hyAbsHiQ).trans (by norm_num)⟩
  · intro j hNe
    by_cases hT : j.val < cfg.tokenBuckets
    · have h1 := encodeObs_get_token cfg
        (singleTokenObs (maxScalars := maxScalars) hTok word) ⟨j.val, hT⟩
      have hIdx : (⟨j.val, by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = j := rfl
      rw [hIdx, hTokAcc] at h1
      have hNeVal : j.val ≠ bt.val := fun h => hNe (Fin.ext h)
      have hGet : ((Vector.replicate cfg.tokenBuckets PortableTrig.zero64).set bt.val
          (PortableTrig.zero64.add (Acorn.V2.Agent.tokenContribution64 word)) bt.isLt).get
            ⟨j.val, hT⟩ = PortableTrig.zero64 := by
        change ((Vector.replicate cfg.tokenBuckets PortableTrig.zero64).set bt.val
          _ bt.isLt)[j.val]'hT = _
        rw [Vector.getElem_set_ne bt.isLt hT (Ne.symm hNeVal), Vector.getElem_replicate hT]
      rw [hGet, narrowTanh64_zero_eq] at h1
      exact h1
    · have hGeT : cfg.tokenBuckets ≤ j.val := Nat.le_of_not_lt hT
      by_cases hV : j.val < cfg.tokenBuckets + cfg.scalarBuckets
      · have hj : j.val - cfg.tokenBuckets < cfg.scalarBuckets :=
          Nat.sub_lt_left_of_lt_add hGeT hV
        have h1 := encodeObs_get_scalarVal cfg (singleTokenObs (maxScalars := maxScalars) hTok word)
          ⟨j.val - cfg.tokenBuckets, hj⟩
        have hIdx : (⟨cfg.tokenBuckets + (j.val - cfg.tokenBuckets),
            by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = j :=
          Fin.ext (Nat.add_sub_of_le hGeT)
        rw [hIdx, hSc] at h1
        have hRep : (Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get
            ⟨j.val - cfg.tokenBuckets, hj⟩ = PortableTrig.zero64 := Vector.getElem_replicate hj
        rw [hRep, narrowTanh64_zero_eq] at h1
        exact h1
      · have hGeV : cfg.tokenBuckets + cfg.scalarBuckets ≤ j.val := Nat.le_of_not_lt hV
        have hLt : j.val < cfg.tokenBuckets + cfg.scalarBuckets + cfg.scalarBuckets := by
          have h : j.val < cfg.tokenBuckets + 2 * cfg.scalarBuckets := j.isLt
          rw [Nat.two_mul, ← Nat.add_assoc] at h
          exact h
        have hj : j.val - (cfg.tokenBuckets + cfg.scalarBuckets) < cfg.scalarBuckets :=
          Nat.sub_lt_left_of_lt_add hGeV hLt
        have h1 := encodeObs_get_scalarMask cfg
          (singleTokenObs (maxScalars := maxScalars) hTok word)
          ⟨j.val - (cfg.tokenBuckets + cfg.scalarBuckets), hj⟩
        have hIdx : (⟨cfg.tokenBuckets + cfg.scalarBuckets +
            (j.val - (cfg.tokenBuckets + cfg.scalarBuckets)),
            by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = j :=
          Fin.ext (Nat.add_sub_of_le hGeV)
        rw [hIdx, hSc] at h1
        have hRep : (Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get
            ⟨j.val - (cfg.tokenBuckets + cfg.scalarBuckets), hj⟩ = PortableTrig.zero64 :=
          Vector.getElem_replicate hj
        rw [hRep, narrowTanh64_zero_eq] at h1
        exact h1

private theorem rtuUnit0_singleToken_bounds {d : Nat} (obs32 : Vector Binary32 d) (b : Fin d)
    (hObsB : (obs32.get b).Finite ∧
      (3 / 8 : ℚ) - 1 / 10000 ≤ |numerical32 (obs32.get b)| ∧
      |numerical32 (obs32.get b)| ≤ 77 / 100)
    (hObsZ : ∀ j : Fin d, j ≠ b → obs32.get j = Binary32.zero)
    (h1 h2 : Acorn.DiagonalRtu.Finite32)
    (hh1 : h1.value = Binary32.zero ∨ h1.value = Binary32.zero.negate)
    (hh2 : h2.value = Binary32.zero ∨ h2.value = Binary32.zero.negate)
    (row : Vector Acorn.DiagonalRtu.Finite32 d)
    (hRow : ∃ w : UInt64, row.get b = v2NonZeroRtuWeight w) :
    let dyn := UnitDynamics.compute (v2InitialNuLog 0) ThetaLogParam.default
    let u := Acorn.DiagonalRtu.dotProduct64 row obs32
    let pre := linearPre1 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u
    let hNext := Acorn.DiagonalRtu.Finite32.orFallback h1 (Conversion.narrow pre)
    let out := Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen hNext.value))
    out.Finite ∧ (1 / 16 : ℚ) ≤ |numerical32 out| ∧ |numerical32 out| ≤ 4 / 5 := by
  intro dyn u pre hNext out
  have hDynB := v2InitialRtuDyn0_gamma_bounds
  have hDynAll := unitDynamics_finite_and_contractive (v2InitialNuLog 0) ThetaLogParam.default
  have hGamPos : 0 < numerical64 dyn.gamma := lt_of_lt_of_le (by norm_num) hDynB.2.1
  have hGamNN : 0 ≤ numerical64 dyn.gamma := le_of_lt hGamPos
  let obsAbs : ℚ := |numerical32 (obs32.get b)|
  have hObs37 : (3749 / 10000 : ℚ) ≤ obsAbs :=
    (by norm_num : (3749 / 10000 : ℚ) ≤ 3 / 8 - 1 / 10000).trans hObsB.2.1
  have hObsLe1 : obsAbs ≤ 1 := hObsB.2.2.trans (by norm_num)
  let cAbs : ℚ := numerical64 dyn.gamma * obsAbs
  have hcAbsLo : (138 / 1000 : ℚ) ≤ cAbs :=
    (by norm_num : (138 / 1000 : ℚ) ≤ (37 / 100) * (3749 / 10000)).trans
      (mul_le_mul hDynB.2.1 hObs37 (by norm_num) hGamNN)
  have hcAbsLeObs : cAbs ≤ (1001 / 1000 : ℚ) * obsAbs :=
    mul_le_mul_of_nonneg_right hDynB.2.2 (abs_nonneg _)
  have hcAbsHi : cAbs ≤ 775 / 1000 :=
    hcAbsLeObs.trans ((mul_le_mul_of_nonneg_left hObsB.2.2 (by norm_num)).trans (by norm_num))
  rcases hRow with ⟨w, hw⟩
  have hwB := v2NonZeroRtuWeight_bounds w
  rw [← hw] at hwB
  have hDot := dotProduct64_single_nonzero row obs32 b ⟨hObsB.1, hObsLe1⟩ hwB.2 hObsZ
  have hRowObsLe : |numerical32 (row.get b).value * numerical32 (obs32.get b)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hwB.2 hObsLe1 (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  have hProd := binary64_mul_finite_error _ _ (Conversion.widen_finite _ (row.get b).finite)
    (Conversion.widen_finite _ hObsB.1) (by
      rw [numerical_widen_exact _ (row.get b).finite, numerical_widen_exact _ hObsB.1]
      exact hRowObsLe.trans (by norm_num))
  have huErr : |numerical64 u - numerical32 (row.get b).value * numerical32 (obs32.get b)| ≤
      1 / 137438953472 := by
    have h := hProd.2
    rw [numerical_widen_exact _ (row.get b).finite, numerical_widen_exact _ hObsB.1] at h
    rw [hDot.2.2]; exact h
  have huAbsLo : (1 / 2 : ℚ) * obsAbs - 1 / 137438953472 ≤ |numerical64 u| :=
    q_abs_ge_of_sub huErr
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hwB.1 (abs_nonneg _))
  have huAbsHi : |numerical64 u| ≤ obsAbs + 1 / 137438953472 :=
    q_abs_le_of_sub huErr (by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hwB.2 (abs_nonneg _)).trans_eq (one_mul _))
  have huLe2 : |numerical64 u| ≤ 2 :=
    huAbsHi.trans ((add_le_add_left hObsLe1 _).trans (by norm_num))
  have hGamULe : |numerical64 dyn.gamma * numerical64 u| ≤ 3 := by
    rw [abs_mul, abs_of_pos hGamPos]
    exact (mul_le_mul hDynB.2.2 huLe2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hGMul := binary64_mul_finite_error dyn.gamma u hDynB.1 hDot.1 (hGamULe.trans (by norm_num))
  have hPreEq : pre.Finite ∧ numerical64 pre = numerical64 (dyn.gamma.mul u) := by
    have h1F : (Conversion.widen h1.value).Finite := Conversion.widen_finite _ h1.finite
    have h2F : (Conversion.widen h2.value).Finite := Conversion.widen_finite _ h2.finite
    have h1Z : numerical64 (Conversion.widen h1.value) = 0 := by
      rw [numerical_widen_exact _ h1.finite]; exact (b32_zero_or_negZero_num _ hh1).2
    have h2Z : numerical64 (Conversion.widen h2.value) = 0 := by
      rw [numerical_widen_exact _ h2.finite]; exact (b32_zero_or_negZero_num _ hh2).2
    have m1 := b64_mul_zero_r dyn.g (Conversion.widen h1.value) hDynAll.2.2.2.2.2.1 h1F h1Z
    have m2 := b64_mul_zero_r dyn.phi (Conversion.widen h2.value) hDynAll.2.2.2.2.2.2.1 h2F h2Z
    have m3B : |numerical64 (dyn.gamma.mul u)| ≤ 4000 :=
      (q_abs_le_of_sub hGMul.2 hGamULe).trans (by norm_num)
    unfold pre linearPre1
    have s1 := b64_sub_zero_zero _ _ m1.1 m2.1 m1.2 m2.2
    exact b64_add_zero_l _ _ s1.1 hGMul.1 s1.2 m3B
  have hGSmall : numerical64 dyn.gamma * (1 / 137438953472 : ℚ) ≤ 1 / 10000000000 :=
    (mul_le_mul_of_nonneg_right hDynB.2.2 (by norm_num)).trans (by norm_num)
  have hPreLo : (1 / 2 : ℚ) * cAbs - 1 / 1000000000 ≤ |numerical64 pre| := by
    have hM := mul_le_mul_of_nonneg_left huAbsLo hGamNN
    rw [mul_sub, mul_left_comm (numerical64 dyn.gamma) (1 / 2)] at hM
    have h1 : (1 / 2 : ℚ) * cAbs - 1 / 10000000000 ≤
        |numerical64 dyn.gamma * numerical64 u| := by
      rw [abs_mul, abs_of_pos hGamPos]
      exact (sub_le_sub_left hGSmall _).trans hM
    rw [hPreEq.2]
    have h2 := q_abs_ge_of_sub hGMul.2 h1
    rw [sub_sub] at h2
    exact (sub_le_sub_left (by norm_num) _).trans h2
  have hPreHi : |numerical64 pre| ≤ cAbs + 1 / 1000000000 := by
    have hM := mul_le_mul_of_nonneg_left huAbsHi hGamNN
    rw [mul_add] at hM
    have h1 : |numerical64 dyn.gamma * numerical64 u| ≤ cAbs + 1 / 10000000000 := by
      rw [abs_mul, abs_of_pos hGamPos]
      exact hM.trans (add_le_add_right hGSmall _)
    rw [hPreEq.2]
    have h2 := q_abs_le_of_sub hGMul.2 h1
    rw [add_assoc] at h2
    exact h2.trans (add_le_add_right (by norm_num) _)
  have hPreLe16 : |numerical64 pre| ≤ 16 :=
    hPreHi.trans ((add_le_add_left hcAbsHi _).trans (by norm_num))
  have hNH := narrow_error_of_abs_le pre hPreEq.1 hPreLe16
  have hFb : hNext.value = Conversion.narrow pre := by
    change (Acorn.DiagonalRtu.Finite32.orFallback _ _).value = _
    unfold Acorn.DiagonalRtu.Finite32.orFallback; simp only [hNH.1, ↓reduceDIte]
  let h32 := Conversion.narrow pre
  have hhLo : (1 / 2 : ℚ) * cAbs - 1 / 500000 ≤ |numerical32 h32| := by
    have h1 := q_abs_ge_of_sub hNH.2 hPreLo
    rw [sub_sub] at h1
    exact (sub_le_sub_left (by norm_num) _).trans h1
  have hhHi : |numerical32 h32| ≤ cAbs + 1 / 500000 := by
    have h1 := q_abs_le_of_sub hNH.2 hPreHi
    rw [add_assoc] at h1
    exact h1.trans (add_le_add_right (by norm_num) _)
  have hWFin := Conversion.widen_finite h32 hNH.1
  have hWVal := numerical_widen_exact h32 hNH.1
  obtain ⟨hyF, hyLo, hyHi, hyErr⟩ :=
    tanhWide64_finite_bounds_and_error (Conversion.widen h32) hWFin
  let y := PortableTrig.tanhWide64 (Conversion.widen h32)
  have hyE : |(numerical64 y : ℝ) - realTanh (numerical32 h32 : ℝ)| ≤
      ((3 / 100000000 : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, ← hWVal]; exact hyErr
  have hyAbsHi : |numerical64 y| ≤ (1001 / 1000 : ℚ) * obsAbs + 1 / 100000 := by
    have h1 := r_abs_le_of_sub hyE (realTanh_abs_le_abs (numerical32 h32 : ℝ))
    have hHiR : |(numerical32 h32 : ℝ)| ≤ (((1001 / 1000 : ℚ) * obsAbs + 1 / 500000 : ℚ) : ℝ) := by
      rw [← Rat.cast_abs]; exact r_of_q (hhHi.trans (add_le_add_left hcAbsLeObs _))
    have h2 := h1.trans (add_le_add_left hHiR _)
    rw [Rat.cast_add, add_assoc, ← Rat.cast_add] at h2
    exact Rat.cast_le (K := ℝ).mp (by
      rw [Rat.cast_add, Rat.cast_abs]
      exact h2.trans (add_le_add_right (r_of_q (by norm_num :
        (1 / 500000 : ℚ) + 3 / 100000000 ≤ 1 / 100000)) _))
  have hOutN := narrow_error_of_abs_le y hyF ((abs_le.mpr ⟨hyLo, hyHi⟩).trans (by norm_num))
  have hOutHi : |numerical32 (Conversion.narrow y)| ≤ (1001 / 1000 : ℚ) * obsAbs + 1 / 50000 := by
    have h1 := q_abs_le_of_sub hOutN.2 hyAbsHi
    rw [add_assoc] at h1
    exact h1.trans (add_le_add_right (by norm_num) _)
  have hOut116 : (1 / 16 : ℚ) ≤ |numerical32 (Conversion.narrow y)| := by
    have hRaw : (689 / 10000 : ℚ) ≤ |numerical32 h32| := by
      have h1 : (69 / 1000 : ℚ) ≤ (1 / 2 : ℚ) * cAbs :=
        (by norm_num : (69 / 1000 : ℚ) ≤ (1 / 2) * (138 / 1000)).trans
          (mul_le_mul_of_nonneg_left hcAbsLo (by norm_num))
      exact (by norm_num : (689 / 10000 : ℚ) ≤ 69 / 1000 - 1 / 500000).trans
        ((sub_le_sub_right h1 _).trans hhLo)
    have hRat : ((64 / 1000 : ℚ) : ℝ) ≤ |realTanh (numerical32 h32 : ℝ)| := by
      rw [realTanh_abs_eq]
      have hGe : ((689 / 10000 : ℚ) : ℝ) ≤ |(numerical32 h32 : ℝ)| := by
        rw [← Rat.cast_abs]; exact r_of_q hRaw
      have hMono : ((689 / 10000 : ℚ) : ℝ) / (1 + ((689 / 10000 : ℚ) : ℝ)) ≤
          |(numerical32 h32 : ℝ)| / (1 + |(numerical32 h32 : ℝ)|) := by
        rw [div_le_div_iff₀ (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _))]
        linarith
      exact ((by norm_num : ((64 / 1000 : ℚ) : ℝ) ≤
        ((689 / 10000 : ℚ) : ℝ) / (1 + ((689 / 10000 : ℚ) : ℝ))).trans hMono).trans
        (realTanh_lower_ratio _ (abs_nonneg _))
    have hyLo16 : (63 / 1000 : ℚ) ≤ |numerical64 y| := Rat.cast_le (K := ℝ).mp (by
      rw [Rat.cast_abs]
      exact (by norm_num : ((63 / 1000 : ℚ) : ℝ) ≤ ((64 / 1000 : ℚ) : ℝ) -
        ((3 / 100000000 : ℚ) : ℝ)).trans (r_abs_ge_of_sub hyE hRat))
    exact (by norm_num : (1 / 16 : ℚ) ≤ 63 / 1000 - 1 / 1048576).trans
      (q_abs_ge_of_sub hOutN.2 hyLo16)
  have hOut45 : |numerical32 (Conversion.narrow y)| ≤ 4 / 5 := by
    have hM : (1001 / 1000 : ℚ) * obsAbs ≤ 78 / 100 :=
      (mul_le_mul_of_nonneg_left hObsB.2.2 (by norm_num)).trans (by norm_num)
    exact hOutHi.trans ((add_le_add hM le_rfl).trans (by norm_num))
  have hOutEq : out = Conversion.narrow y := by
    change Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen hNext.value)) = _
    rw [hFb]
  rw [hOutEq]
  exact ⟨hOutN.1, hOut116, hOut45⟩

theorem encodeAndRtuLatent_token_sensitive {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (seed : UInt64) (hTok : 0 < maxTokens) (word : Features.SensorWord) :
    let fwdTok := (encodeAndRtuLatentCosted cfg (State.initial cfg seed)
      (singleTokenObs (maxScalars := maxScalars) hTok word)).val
    let fwdEmpty := (encodeAndRtuLatentCosted cfg (State.initial cfg seed)
      (emptyObs maxTokens maxScalars)).val
    (1 / 16 : ℚ) ≤ |numerical32 (fwdTok.zLatent.get ⟨0, cfg.latentDimPos⟩).value| ∧
      fwdTok.zLatent ≠ fwdEmpty.zLatent := by
  let s0 := State.initial cfg seed
  let obsTok := singleTokenObs (maxScalars := maxScalars) hTok word
  let bt := tokenBucket cfg.tokenBuckets cfg.tokenBucketsPos word
  let b : Fin cfg.obsDim := ⟨bt.val, by unfold AgentConfig.obsDim; omega⟩
  have hObsE := encodeObs_singleToken_entries (maxScalars := maxScalars) cfg hTok word
  dsimp only at hObsE
  let obs32 := unitScalarVecToBinary32 (encodeObs cfg obsTok)
  have hObsB : (obs32.get b).Finite ∧
      (3 / 8 : ℚ) - 1 / 10000 ≤ |numerical32 (obs32.get b)| ∧
      |numerical32 (obs32.get b)| ≤ 77 / 100 := by
    have hG : obs32.get b = ((encodeObs cfg obsTok).get b).value := by
      unfold obs32 unitScalarVecToBinary32; rw [vec_get_ofFn]
    rw [hG]
    exact ⟨((encodeObs cfg obsTok).get b).legal.1, hObsE.1.1, hObsE.1.2⟩
  have hObsZ : ∀ j : Fin cfg.obsDim, j ≠ b → obs32.get j = Binary32.zero := fun j hNe => by
    have hG : obs32.get j = ((encodeObs cfg obsTok).get j).value := by
      unfold obs32 unitScalarVecToBinary32; rw [vec_get_ofFn]
    rw [hG, hObsE.2 j hNe]; rfl
  let u0 : Fin cfg.rtuUnits := ⟨0, cfg.rtuUnitsPos⟩
  have hOut1 :
      (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams s0.rtuState obs32).val.1.out1.get u0 =
      (Acorn.DiagonalRtu.linearUnitStepCosted .tanh s0.rtuParams s0.rtuState obs32
        u0).val.out1 := by
    simp only [Acorn.DiagonalRtu.linearStepCosted, CostedWith.bind_val,
      CostedWith.ofFn_val, CostedWith.mapVector_val, CostedWith.op_val, CostedWith.pure_val]
    rw [vec_get_map, vec_get_ofFn]
  have hUnit0 := rtuUnit0_singleToken_bounds obs32 b hObsB hObsZ
    (s0.rtuState.h1.get u0) (s0.rtuState.h2.get u0)
    ((State.initial_rtuZeroHidden cfg seed).1 u0) ((State.initial_rtuZeroHidden cfg seed).2 u0)
    (s0.rtuParams.wx1.get u0) (State.initial_rtuParams_wx1_entry cfg seed u0 b)
  have hOutEq :
      (Acorn.DiagonalRtu.linearUnitStepCosted .tanh s0.rtuParams s0.rtuState obs32 u0).val.out1 =
      let dyn := UnitDynamics.compute (v2InitialNuLog 0) ThetaLogParam.default
      let u := Acorn.DiagonalRtu.dotProduct64 (s0.rtuParams.wx1.get u0) obs32
      let pre := linearPre1 dyn (Conversion.widen (s0.rtuState.h1.get u0).value)
        (Conversion.widen (s0.rtuState.h2.get u0).value) u
      let hNext := Acorn.DiagonalRtu.Finite32.orFallback (s0.rtuState.h1.get u0)
        (Conversion.narrow pre)
      Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen hNext.value)) := by
    simp only [Acorn.DiagonalRtu.linearUnitStepCosted, PostActivation.eval64,
      CostedWith.bind_val, CostedWith.op_val, CostedWith.pure_val]
    rw [State.initial_rtuParams_nuLog cfg seed u0, State.initial_rtuParams_thetaLog cfg seed u0]
    rfl
  have hRawB :
      let raw := (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams s0.rtuState
        obs32).val.1.out1.get u0
      raw.Finite ∧ (1 / 16 : ℚ) ≤ |numerical32 raw| ∧ |numerical32 raw| ≤ 4 / 5 := by
    dsimp only; rw [hOut1, hOutEq]; exact hUnit0
  have hZ0Eq :
      ((encodeAndRtuLatentCosted cfg s0 obsTok).val.zLatent.get ⟨0, cfg.latentDimPos⟩).value =
      (Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams s0.rtuState
        obs32).val.1.out1.get u0 := by
    rw [encodeAndRtuLatent_zLatent_get]
    dsimp only
    simp only [cfg.rtuUnitsPos, ↓reduceDIte]
    have hCont : unitSigned.Contains
        ((Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams s0.rtuState
          obs32).val.1.out1.get u0) := by
      have hAbs := abs_le.mp (hRawB.2.2.trans (by norm_num : (4 / 5 : ℚ) ≤ 1))
      exact unitSigned_contains_of_bounds _ hRawB.1 hAbs.1 hAbs.2
    exact unitSigned.saturate_identity _ hCont
  have hZ0Ge : (1 / 16 : ℚ) ≤
      |numerical32 ((encodeAndRtuLatentCosted cfg s0 obsTok).val.zLatent.get
        ⟨0, cfg.latentDimPos⟩).value| := by
    rw [hZ0Eq]; exact hRawB.2.1
  have hEmpty := encodeAndRtuLatent_zeroLatent_of_emptyObs cfg s0
    (State.initial_rtuZeroHidden cfg seed) (emptyObs maxTokens maxScalars) rfl
  refine ⟨hZ0Ge, fun hEq => ?_⟩
  have h0 := congrArg (fun v : LatentVec cfg.latentDim =>
    (v.get ⟨0, cfg.latentDimPos⟩).value) hEq
  have hEmpty0 := hEmpty.1 ⟨0, cfg.latentDimPos⟩
  rw [← h0] at hEmpty0
  have hNum0 := (b32_zero_or_negZero_num _ hEmpty0).2
  rw [hNum0, abs_zero] at hZ0Ge
  exact not_lt_of_ge hZ0Ge (by norm_num)

private theorem r2a2_foldNat_push_getElem {α : Type} (f : Nat → α) :
    ∀ (rem i : Nat) (acc : Array α) (hSz : acc.size = i),
      ∃ hOut : (foldNatRec rem i acc fun a k => a.push (f k)).size = i + rem,
        (∀ j : Nat, (hj : j < i) →
          (foldNatRec rem i acc fun a k => a.push (f k))[j]'(by omega) = acc[j]'(hSz ▸ hj)) ∧
        (∀ j : Nat, (hj1 : i ≤ j) → (hj2 : j < i + rem) →
          (foldNatRec rem i acc fun a k => a.push (f k))[j]'(by omega) = f j)
  | 0, i, acc, hSz =>
    ⟨by simpa only [foldNatRec, Nat.add_zero] using hSz, fun _ _ => rfl, fun _ _ _ => by omega⟩
  | rem + 1, i, acc, hSz => by
    have hPushSz : (acc.push (f i)).size = i + 1 := by rw [Array.size_push, hSz]
    obtain ⟨hRecSz, hRecPre, hRecPost⟩ :=
      r2a2_foldNat_push_getElem f rem (i + 1) (acc.push (f i)) hPushSz
    refine ⟨by unfold foldNatRec; dsimp only; rw [hRecSz]; omega,
      fun j hj => ?_, fun j hj1 hj2 => ?_⟩
    · unfold foldNatRec; dsimp only
      have h1 := hRecPre j (by omega)
      have hPush : (acc.push (f i))[j]'(by rw [Array.size_push]; omega) = acc[j]'(hSz ▸ hj) :=
        Array.getElem_push_lt (hSz ▸ hj)
      exact h1.trans hPush
    · unfold foldNatRec; dsimp only
      by_cases hEq : j = i
      · subst hEq
        have h1 := hRecPre j (by omega)
        have hPush : (acc.push (f j))[j]'(by rw [Array.size_push, hSz]; omega) = f j := by
          simpa only [hSz] using Array.getElem_push_eq (xs := acc) (x := f j)
        exact h1.trans hPush
      · exact hRecPost j (by omega) (by omega)

private theorem r2a2_encodeObs_tok_getB32 {maxTokens maxScalars : Nat}
    (cfg : Acorn.R2A2Cap.Config) (obs : StructuredObs maxTokens maxScalars)
    (b : Nat) (hb : b < cfg.obsDim) (hbTok : b < max 1 cfg.tokenBuckets) :
    let arr := (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps cfg obs).val
    let tokInit := Array.replicate (max 1 cfg.tokenBuckets) PortableTrig.zero64
    let tokAcc := obs.tokens.foldl (fun (acc : Array Binary64) word =>
      let bi := (Acorn.R2A2Cap.tokenHash word).toNat % max 1 cfg.tokenBuckets
      if h : bi < acc.size then
        acc.set bi ((acc[bi]'h).add (Acorn.R2A2Cap.tokenContribution64 word)) h
      else acc) tokInit
    ∃ hTokSz : b < tokAcc.size,
      Acorn.R2A2Cap.getB32 arr b = admit32 (Acorn.R2A2Cap.narrowTanh64 (tokAcc[b]'hTokSz)) := by
  have hRep : ∀ (m : Nat) (v : Binary64),
      (Acorn.R2A2Cap.replicateArrayCosted m v).val = Array.replicate m v := fun m v => by
    unfold Acorn.R2A2Cap.replicateArrayCosted
    simp only [costedBind_val, CostedWith.replicate_val, CostedWith.pure_val]
    rfl
  have hTokSz :
      ∀ (ws : List Features.SensorWord) (acc : Array Binary64),
        acc.size = max 1 cfg.tokenBuckets →
        (ws.foldl (fun (a : Array Binary64) word =>
          let bi := (Acorn.R2A2Cap.tokenHash word).toNat % max 1 cfg.tokenBuckets
          if h : bi < a.size then
            a.set bi ((a[bi]'h).add (Acorn.R2A2Cap.tokenContribution64 word)) h
          else a) acc).size = max 1 cfg.tokenBuckets := by
    intro ws
    induction ws with
    | nil => intro acc h; exact h
    | cons w rest ih =>
      intro acc h
      rw [List.foldl_cons]
      apply ih
      dsimp only
      split
      · rw [Array.size_set]; exact h
      · exact h
  let tokInit := Array.replicate (max 1 cfg.tokenBuckets) PortableTrig.zero64
  let tokAcc := obs.tokens.foldl (fun (acc : Array Binary64) word =>
    let bi := (Acorn.R2A2Cap.tokenHash word).toNat % max 1 cfg.tokenBuckets
    if h : bi < acc.size then
      acc.set bi ((acc[bi]'h).add (Acorn.R2A2Cap.tokenContribution64 word)) h
    else acc) tokInit
  have hTSz : tokAcc.size = max 1 cfg.tokenBuckets :=
    hTokSz obs.tokens tokInit Array.size_replicate
  have hBTokAcc : b < tokAcc.size := hTSz.symm ▸ hbTok
  refine ⟨hBTokAcc, ?_⟩
  let scalPair := (foldNatCosted maxScalars
    (Array.replicate (max 1 cfg.scalarBuckets) PortableTrig.zero64,
     Array.replicate (max 1 cfg.scalarBuckets) PortableTrig.zero64)
    (fun acc i =>
      CostedWith.op .encodeScalar
        (if hI : i < maxScalars then
          let idx_1 : Fin maxScalars := ⟨i, hI⟩
          if obs.scalarMask.get idx_1 = true then
            let b_1 := i % max 1 cfg.scalarBuckets
            let vArr := if h : b_1 < acc.1.size then
              acc.1.set b_1 ((acc.1[b_1]'h).add (Conversion.widen (obs.scalars.get idx_1).value)) h
            else acc.1
            let mArr := if h : b_1 < acc.2.size then
              acc.2.set b_1 ((acc.2[b_1]'h).add PortableTrig.one64) h
            else acc.2
            (vArr, mArr)
          else acc
        else acc))).val
  let elemFn : Nat → Binary32 := fun idx =>
    let raw64 :=
      if hTok : idx < tokAcc.size then tokAcc[idx]'hTok
      else if hVal : idx - tokAcc.size < scalPair.1.size then
        scalPair.1[idx - tokAcc.size]'hVal
      else
        let mIdx := idx - (tokAcc.size + scalPair.1.size)
        if hM : mIdx < scalPair.2.size then scalPair.2[mIdx]'hM else PortableTrig.zero64
    admitOp defaultR2A2CapOps (Acorn.R2A2Cap.narrowTanh64 raw64)
  have hArrEq :
      (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps cfg obs).val =
      foldNatRec cfg.obsDim 0 (Array.mkEmpty cfg.obsDim) fun a k => a.push (elemFn k) := by
    unfold Acorn.R2A2Cap.encodeObsCosted
    simp only [costedBind_val, CostedWith.foldl_val, CostedWith.op_val, hRep]
    rw [foldNatCosted_val]
    simp only [CostedWith.op_val]
    rfl
  rw [hArrEq]
  obtain ⟨hPushSz, _, hPushPost⟩ := r2a2_foldNat_push_getElem elemFn cfg.obsDim 0
    (Array.mkEmpty cfg.obsDim) rfl
  have hbPush : b < (foldNatRec cfg.obsDim 0 (Array.mkEmpty cfg.obsDim) fun a k =>
      a.push (elemFn k)).size := by rw [hPushSz, Nat.zero_add]; exact hb
  unfold Acorn.R2A2Cap.getB32
  rw [dite_eq_left hbPush, hPushPost b (Nat.zero_le b) (by omega)]
  simp only [elemFn, hBTokAcc, ↓reduceDIte]
  rfl

private theorem cslu_step_prev_obs (w : WireInterface) (state : Acorn.Cslu.WireState w)
    (percept : PolyPercept w.iface) :
    (Acorn.Cslu.csluStep w state percept).2.prev.map (·.base.obs) =
      some (Acorn.R2A2Cap.encodeObsCosted
        (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps state.cfg)
        state.cfg.baseCfg percept.obs).val := by
  rw [← Acorn.Cslu.csluStepCosted_val, Acorn.Cslu.csluStepCosted_eq,
    Acorn.Cslu.csluStepCostedWith_eq]
  unfold Acorn.Cslu.stepCoreCsluCosted Acorn.Cslu.stepCoreUpdateCsluCosted
    Acorn.Cslu.stepCorePostLearnCosted
  simp only [costedBind_val, CostedWith.op_val, Option.map_some]

private theorem r2a2OpsFor_default_encodeObs_eq {maxTokens maxScalars : Nat}
    (cfg : Acorn.Cslu.Config) (obs : StructuredObs maxTokens maxScalars) :
    (Acorn.R2A2Cap.encodeObsCosted
      (Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cfg) cfg.baseCfg obs).val =
    (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps cfg.baseCfg obs).val := by
  unfold Acorn.R2A2Cap.encodeObsCosted Acorn.R2A2Cap.admitOp
    Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps defaultR2A2CapOps
  simp only [costedBind_val, CostedWith.foldl_val, CostedWith.op_val, foldNatCosted_val]

private theorem configForWire_obsDim (w : WireInterface) :
    (Acorn.Cslu.Config.forWire w).baseCfg.obsDim = 64 := rfl

private theorem configForWire_tokenBuckets (w : WireInterface) :
    (Acorn.Cslu.Config.forWire w).baseCfg.tokenBuckets = 32 := rfl

private theorem isFiniteBits32_of_finite (x : Binary32) (hFin : x.Finite) :
    isFiniteBits32 x.bits = true := by
  have hlt := x.bits.toNat_lt
  have hmag : x.magnitude = x.bits.toNat % 2 ^ 31 := by
    unfold Binary32.magnitude
    rw [UInt32.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 31
  have hexp : ((x.bits >>> 23) &&& 0xff).toNat = (x.bits.toNat / 2 ^ 23) % 256 := by
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight]
    change (x.bits.toNat >>> 23) &&& 255 = _
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have h255 : (0xff : UInt32).toNat = 255 := rfl
  unfold Binary32.Finite at hFin
  unfold isFiniteBits32
  rw [bne_iff_ne, ne_eq, ← UInt32.toNat_inj, hexp, h255]
  omega

private theorem admit32_eq_of_finite (x : Binary32) (hFin : x.Finite) :
    admit32 x = x := by
  unfold admit32 admitWord32
  rw [ite_eq_left (isFiniteBits32_of_finite x hFin)]

private theorem r2a2_encodeObs_singleToken_ne_empty (c : Acorn.R2A2Cap.Config)
    (hcObs : c.obsDim = 64) (hcTok : c.tokenBuckets = 32)
    {maxTokens maxScalars : Nat} (hTok : 0 < maxTokens) (word : Features.SensorWord) :
    (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps c
      (singleTokenObs (maxScalars := maxScalars) hTok word)).val ≠
    (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps c (emptyObs maxTokens maxScalars)).val := by
  intro hObsArrEq
  let obsEmpty := emptyObs maxTokens maxScalars
  let obsTok := singleTokenObs (maxScalars := maxScalars) hTok word
  let m := max 1 c.tokenBuckets
  let b := (Acorn.R2A2Cap.tokenHash word).toNat % m
  have hm32 : m = 32 := by omega
  have hbTok : b < m := Nat.mod_lt _ (by omega)
  have hbObs : b < c.obsDim := by omega
  obtain ⟨hTokSzT, hEqT⟩ := r2a2_encodeObs_tok_getB32 c obsTok b hbObs hbTok
  obtain ⟨hTokSzE, hEqE⟩ := r2a2_encodeObs_tok_getB32 c obsEmpty b hbObs hbTok
  have hElemEq :
      Acorn.R2A2Cap.getB32
        (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps c obsTok).val b =
      Acorn.R2A2Cap.getB32
        (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps c obsEmpty).val b :=
    congrArg (fun arr => Acorn.R2A2Cap.getB32 arr b) hObsArrEq
  rw [hEqT, hEqE] at hElemEq
  have hTokVal :
      (obsTok.tokens.foldl (fun (acc : Array Binary64) w0 =>
        let bi := (Acorn.R2A2Cap.tokenHash w0).toNat % m
        if h : bi < acc.size then
          acc.set bi ((acc[bi]'h).add (Acorn.R2A2Cap.tokenContribution64 w0)) h
        else acc) (Array.replicate m PortableTrig.zero64))[b]'hTokSzT =
      PortableTrig.zero64.add (Acorn.R2A2Cap.tokenContribution64 word) := by
    have hBsz : b < (Array.replicate m PortableTrig.zero64).size := by
      rw [Array.size_replicate]; exact hbTok
    have hFoldEq :
        obsTok.tokens.foldl (fun (acc : Array Binary64) w0 =>
          let bi := (Acorn.R2A2Cap.tokenHash w0).toNat % m
          if h : bi < acc.size then
            acc.set bi ((acc[bi]'h).add (Acorn.R2A2Cap.tokenContribution64 w0)) h
          else acc) (Array.replicate m PortableTrig.zero64) =
        (Array.replicate m PortableTrig.zero64).set b
          (((Array.replicate m PortableTrig.zero64)[b]'hBsz).add
            (Acorn.R2A2Cap.tokenContribution64 word)) hBsz := by
      have hList : obsTok.tokens = [word] := rfl
      rw [hList, List.foldl_cons, List.foldl_nil]
      exact dite_eq_left hBsz
    have hIdxEq : ∀ (a1 a2 : Array Binary64) (h1 : b < a1.size) (h2 : b < a2.size),
        a1 = a2 → a1[b]'h1 = a2[b]'h2 := by rintro a _ h1 h2 rfl; rfl
    have hSetSz : b < ((Array.replicate m PortableTrig.zero64).set b
        (((Array.replicate m PortableTrig.zero64)[b]'hBsz).add
          (Acorn.R2A2Cap.tokenContribution64 word)) hBsz).size := by
      rw [Array.size_set]; exact hBsz
    rw [hIdxEq _ _ hTokSzT hSetSz hFoldEq, Array.getElem_set_self, Array.getElem_replicate]
  have hEmptyVal :
      (obsEmpty.tokens.foldl (fun (acc : Array Binary64) w0 =>
        let bi := (Acorn.R2A2Cap.tokenHash w0).toNat % m
        if h : bi < acc.size then
          acc.set bi ((acc[bi]'h).add (Acorn.R2A2Cap.tokenContribution64 w0)) h
        else acc) (Array.replicate m PortableTrig.zero64))[b]'hTokSzE =
      PortableTrig.zero64 := by
    have hIdxEq : ∀ (a1 a2 : Array Binary64) (h1 : b < a1.size) (h2 : b < a2.size),
        a1 = a2 → a1[b]'h1 = a2[b]'h2 := by rintro a _ h1 h2 rfl; rfl
    have hBsz : b < (Array.replicate m PortableTrig.zero64).size := by
      rw [Array.size_replicate]; exact hbTok
    rw [hIdxEq _ _ hTokSzE hBsz rfl, Array.getElem_replicate]
  rw [hTokVal, hEmptyVal] at hElemEq
  have hZeroRhs : admit32 (Acorn.R2A2Cap.narrowTanh64 PortableTrig.zero64) = Binary32.zero := by
    have hNT : Acorn.R2A2Cap.narrowTanh64 PortableTrig.zero64 = Binary32.zero :=
      congrArg Bounded32.value narrowTanh64_zero_eq
    rw [hNT]; decide
  rw [hZeroRhs] at hElemEq
  have hFin : (Acorn.R2A2Cap.narrowTanh64
      (PortableTrig.zero64.add (Acorn.R2A2Cap.tokenContribution64 word))).Finite :=
    (Bounded32.project Acorn.Poly.unitSigned _).legal.1
  rw [admit32_eq_of_finite _ hFin] at hElemEq
  obtain ⟨hcF, hcLo, hcHi⟩ := tokenContribution64_bounds_of_hash (Acorn.R2A2Cap.tokenHash word)
  have hAdd := b64_add_zero_l _ _ b64_zero_fin hcF b64_zero_num (hcHi.trans (by norm_num))
  let x := PortableTrig.zero64.add (Acorn.R2A2Cap.tokenContribution64 word)
  obtain ⟨hyF, hyLo, hyHi, hyErr⟩ := tanhWide64_finite_bounds_and_error x hAdd.1
  let y := PortableTrig.tanhWide64 x
  have hTanhLo : ((3 / 8 : ℚ) : ℝ) ≤ |realTanh (numerical64 x : ℝ)| := by
    rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
    apply realTanh_abs_ge_three_eighths
    have hxNum : numerical64 x = numerical64 (Acorn.R2A2Cap.tokenContribution64 word) := hAdd.2
    rw [hxNum, ← Rat.cast_abs]
    have hCast := Rat.cast_le (K := ℝ).mpr hcLo
    rwa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hCast
  have hyErrQ : |(numerical64 y : ℝ) - realTanh (numerical64 x : ℝ)| ≤
      ((3 / 100000000 : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]; exact hyErr
  have hyAbsR : ((3 / 8 - 3 / 100000000 : ℚ) : ℝ) ≤ |(numerical64 y : ℝ)| := by
    rw [Rat.cast_sub]; exact r_abs_ge_of_sub hyErrQ hTanhLo
  have hN := narrow_error_of_abs_le y hyF ((abs_le.mpr ⟨hyLo, hyHi⟩).trans (by norm_num))
  have hNR := narrow_roundNearestEven y hyF hN.1
  have hNLo : (-1 : ℚ) ≤ numerical32 (Conversion.narrow y) := Rat.cast_le (K := ℝ).mp (by
    rw [hNR, Rat.cast_neg, Rat.cast_one, ← roundNearestEven_binary32_negOne]
    exact roundNearestEven_mono Format.binary32
      (by have h := Rat.cast_le (K := ℝ).mpr hyLo; rwa [Rat.cast_neg, Rat.cast_one] at h))
  have hNHi : numerical32 (Conversion.narrow y) ≤ 1 := Rat.cast_le (K := ℝ).mp (by
    rw [hNR, Rat.cast_one, ← roundNearestEven_binary32_one]
    exact roundNearestEven_mono Format.binary32
      (by have h := Rat.cast_le (K := ℝ).mpr hyHi; rwa [Rat.cast_one] at h))
  have hCont : unitSigned.Contains (Conversion.narrow y) :=
    unitSigned_contains_of_bounds (Conversion.narrow y) hN.1 hNLo hNHi
  have hProj : Acorn.R2A2Cap.narrowTanh64 x = Conversion.narrow y :=
    unitSigned.saturate_identity _ hCont
  have hAbsQ : (3 / 8 : ℚ) - 3 / 100000000 ≤ |numerical64 y| :=
    Rat.cast_le (K := ℝ).mp (by rw [Rat.cast_abs]; exact hyAbsR)
  have hLo := q_abs_ge_of_sub hN.2 hAbsQ
  rw [hProj] at hElemEq
  rw [hElemEq, binary32_zero_numerical, abs_zero] at hLo
  exact not_lt_of_ge hLo (by norm_num)

private theorem cslu_token_sensitive_of_state (w : WireInterface) (hTok : 0 < w.iface.maxTokens)
    (s : Acorn.V2.Agent.WireState w) (word : Features.SensorWord) (reward : Binary32)
    (mask : ActionMask w.iface.maxActions) (signals : Vector Binary32 w.iface.signalCount) :
    let pEmpty : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, mask, reward, signals⟩
    let pTok : PolyPercept w.iface :=
      ⟨singleTokenObs (maxScalars := w.iface.maxScalars) hTok word, mask, reward, signals⟩
    (v2WireFactory.step w s pTok).2.cslu ≠ (v2WireFactory.step w s pEmpty).2.cslu := by
  intro pEmpty pTok hCsluEq
  let cfg := AgentConfig.forWire w
  let obsEmpty := emptyObs w.iface.maxTokens w.iface.maxScalars
  let obsTok := singleTokenObs (maxScalars := w.iface.maxScalars) hTok word
  have hStepEmpty : v2WireFactory.step w s pEmpty =
      let r := Acorn.V2.Agent.step cfg s obsEmpty reward mask signals; (r.1, r.2.1) :=
    (v2WireFactory_step_eq w s pEmpty).trans (v2WireStep_eq_step w s pEmpty)
  have hStepTok : v2WireFactory.step w s pTok =
      let r := Acorn.V2.Agent.step cfg s obsTok reward mask signals; (r.1, r.2.1) :=
    (v2WireFactory_step_eq w s pTok).trans (v2WireStep_eq_step w s pTok)
  have hRawTok := (step_cslu_eq cfg s obsTok reward mask signals).2
  have hRawEmpty := (step_cslu_eq cfg s obsEmpty reward mask signals).2
  have hWf0 : Acorn.Cslu.WellFormedState w (s.cslu.toState w) := s.cslu.toState_wellFormed w
  have hWfTok := Acorn.Cslu.csluStep_preserves_wellFormed w (s.cslu.toState w) pTok hWf0
  have hWfEmpty := Acorn.Cslu.csluStep_preserves_wellFormed w (s.cslu.toState w) pEmpty hWf0
  have hOfTok := Acorn.Cslu.CsluSnapshot.ofState_ofWellFormed w _ hWfTok
  have hOfEmpty := Acorn.Cslu.CsluSnapshot.ofState_ofWellFormed w _ hWfEmpty
  have hSnapTok : (v2WireFactory.step w s pTok).2.cslu =
      Acorn.Cslu.CsluSnapshot.ofWellFormed w
        (Acorn.Cslu.csluStep w (s.cslu.toState w) pTok).2 hWfTok := by
    rw [hStepTok]; dsimp only; rw [hRawTok]
    change (Acorn.Cslu.CsluSnapshot.ofState w
      (Acorn.Cslu.csluStep w (s.cslu.toState w) pTok).2).getD s.cslu = _
    rw [hOfTok]; rfl
  have hSnapEmpty : (v2WireFactory.step w s pEmpty).2.cslu =
      Acorn.Cslu.CsluSnapshot.ofWellFormed w
        (Acorn.Cslu.csluStep w (s.cslu.toState w) pEmpty).2 hWfEmpty := by
    rw [hStepEmpty]; dsimp only; rw [hRawEmpty]
    change (Acorn.Cslu.CsluSnapshot.ofState w
      (Acorn.Cslu.csluStep w (s.cslu.toState w) pEmpty).2).getD s.cslu = _
    rw [hOfEmpty]; rfl
  have hEqTok := Acorn.Cslu.CsluSnapshot.toState_ofWellFormed_equiv w _ hWfTok
  have hEqEmpty := Acorn.Cslu.CsluSnapshot.toState_ofWellFormed_equiv w _ hWfEmpty
  have hPrevEq : (Acorn.Cslu.csluStep w (s.cslu.toState w) pTok).2.prev =
      (Acorn.Cslu.csluStep w (s.cslu.toState w) pEmpty).2.prev := by
    have h1 := hEqTok.prevEq
    have h2 := hEqEmpty.prevEq
    have hSnapEq : Acorn.Cslu.CsluSnapshot.ofWellFormed w _ hWfTok =
        Acorn.Cslu.CsluSnapshot.ofWellFormed w _ hWfEmpty := by
      rw [← hSnapTok, ← hSnapEmpty, hCsluEq]
    rw [← h1, hSnapEq, h2]
  have hObsArrEq :
      (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps
        (Acorn.Cslu.Config.forWire w).baseCfg obsTok).val =
      (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps
        (Acorn.Cslu.Config.forWire w).baseCfg obsEmpty).val := by
    have h1 := cslu_step_prev_obs w (s.cslu.toState w) pTok
    have h2 := cslu_step_prev_obs w (s.cslu.toState w) pEmpty
    have hCfgEq : (s.cslu.toState w).cfg = Acorn.Cslu.Config.forWire w := hWf0.cfgEq
    rw [hCfgEq, r2a2OpsFor_default_encodeObs_eq] at h1 h2
    have hMap := congrArg (Option.map (·.base.obs)) hPrevEq
    rw [h1, h2] at hMap
    exact Option.some.inj hMap
  exact r2a2_encodeObs_singleToken_ne_empty (Acorn.Cslu.Config.forWire w).baseCfg
    (configForWire_obsDim w) (configForWire_tokenBuckets w) hTok word hObsArrEq

private theorem wireStep_prevLatent_eq_of_state (w : WireInterface)
    (s : Acorn.V2.Agent.WireState w) (p : PolyPercept w.iface) :
    (v2WireFactory.step w s p).2.prevStep.map (·.latent) =
      some (encodeAndRtuLatentCosted (AgentConfig.forWire w) s p.obs).val.zLatent := by
  have hStep : v2WireFactory.step w s p =
      let r := Acorn.V2.Agent.step (AgentConfig.forWire w) s p.obs p.reward p.available p.signals
      (r.1, r.2.1) :=
    (v2WireFactory_step_eq w s p).trans (v2WireStep_eq_step w s p)
  rw [hStep]
  dsimp only
  rw [step_prevStep_eq (AgentConfig.forWire w) s p.obs p.reward p.available p.signals]
  rfl

theorem wireStep_token_sensitive (w : WireInterface) (hTok : 0 < w.iface.maxTokens)
    (seed : UInt64) (word : Features.SensorWord) (reward : Binary32)
    (mask : ActionMask w.iface.maxActions) (signals : Vector Binary32 w.iface.signalCount) :
    let s0 := v2WireFactory.init w seed
    let pEmpty : PolyPercept w.iface :=
      ⟨emptyObs w.iface.maxTokens w.iface.maxScalars, mask, reward, signals⟩
    let pTok : PolyPercept w.iface :=
      ⟨singleTokenObs (maxScalars := w.iface.maxScalars) hTok word, mask, reward, signals⟩
    let outEmpty := v2WireFactory.step w s0 pEmpty
    let outTok := v2WireFactory.step w s0 pTok
    outTok.2.prevStep.map (·.latent) ≠ outEmpty.2.prevStep.map (·.latent) ∧
      outTok.2.cslu ≠ outEmpty.2.cslu := by
  dsimp only
  constructor
  · intro hEq
    rw [wireStep_prevLatent_eq_of_state, wireStep_prevLatent_eq_of_state] at hEq
    have hZ := Option.some.inj hEq
    rw [v2WireFactory_init_eq w seed] at hZ
    exact (encodeAndRtuLatent_token_sensitive (maxScalars := w.iface.maxScalars)
      (AgentConfig.forWire w) seed hTok word).2 hZ
  · exact cslu_token_sensitive_of_state w hTok (v2WireFactory.init w seed) word reward mask signals

end AcornVerif.V2.AgentV2Sensitivity
