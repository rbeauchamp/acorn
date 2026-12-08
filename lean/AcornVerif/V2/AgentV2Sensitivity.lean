module

public import AcornVerif.V2.AgentV2SensitivityFloat
public import AcornVerif.V2.AgentV2SensitivityTrunk
public import AcornVerif.V2.DiagonalRtu
public import AcornVerif.PortableExpError

@[expose] public section

namespace AcornVerif.V2.AgentV2Sensitivity

open Acorn Acorn.Poly Acorn.Wire Acorn.CompactTrunk Acorn.DiagonalRtu Acorn.RealSwiftTd
  Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner Acorn.V2.Agent
  AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
  AcornVerif.CurrentDivision AcornVerif.CurrentOperations AcornVerif.CurrentRounding
  AcornVerif.PortableErrorBase AcornVerif.V2.CompactTrunk AcornVerif.V2.DiagonalRtu
  AcornVerif.V2.RealSwiftTd AcornVerif.PortableActivationError AcornVerif.PortableExpError
  AcornVerif.V2.AgentV2SensitivityFloat AcornVerif.V2.AgentV2SensitivityTrunk
  Float.Model.UnpackedFloat
open Float.Model (Format UnpackedFloat)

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

theorem encodeAndForward_zeroLatent_of_emptyObs {maxTokens maxScalars : Nat}
    (cfg : AgentConfig) (hAct : cfg.trunkCfg.activation = .tanh)
    (state : State cfg) (hRtu : RtuZeroHidden state.rtuState)
    (hZero : TrunkZeroBias state.trunk)
    (obs : StructuredObs maxTokens maxScalars) (hObs : obs = emptyObs maxTokens maxScalars) :
    let fwd := (encodeAndForwardCosted cfg state obs).val
    fwd.zLatent = Vector.replicate cfg.latentDim zeroLatent ∧
      fwd.controlFeats = zeroBiasFeatures cfg ∧
      RtuZeroHidden fwd.nextRtuState :=
  AgentV2SensitivityTrunk.encodeAndForward_zeroLatent_of_emptyObs cfg hAct state
    (fun u =>
      let h := unitDynamics_finite_and_contractive
        (state.rtuParams.nuLog.get u) (state.rtuParams.thetaLog.get u)
      ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩)
    hRtu hZero obs hObs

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
  have hE : 1 - 2 * |r| ≤ Real.exp (-(2 * |r|)) := by
    rw [sub_eq_add_neg, add_comm]; exact Real.add_one_le_exp _
  have hSub : (1 : ℝ) - Real.exp (-(2 * |r|)) ≤ 2 * |r| := by
    have := sub_le_sub_left hE 1; rwa [sub_sub_cancel] at this
  have hE1 : Real.exp (-(2 * |r|)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; exact neg_nonpos.mpr (mul_nonneg zero_le_two hPos)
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
      have hxNN : 0 ≤ x := le_of_lt hx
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

private theorem b32_zero_or_negZero_num (x : Binary32)
    (h : x = Binary32.zero ∨ x = Binary32.zero.negate) : numerical32 x = 0 := by
  rcases h with rfl | rfl
  · exact binary32_zero_numerical
  · decide

private theorem v2InitialNuLog_spec (u : Nat) :
    Portable.expSaturation (v2InitialNuLog u).value = none ∧
    (-(5 / 2 : ℚ) ≤ numerical32 (v2InitialNuLog u).value ∧
      numerical32 (v2InitialNuLog u).value ≤ 3 / 2) ∧
    (u = 0 → numerical32 (v2InitialNuLog u).value = 3 / 2) := by
  have hMod : u % 8 = 0 ∨ u % 8 = 1 ∨ u % 8 = 2 ∨ u % 8 = 3 ∨
      u % 8 = 4 ∨ u % 8 = 5 ∨ u % 8 = 6 ∨ u % 8 = 7 := by omega
  rcases hMod with h | h | h | h | h | h | h | h
  · refine ⟨by unfold v2InitialNuLog; rw [h]; decide, ?_, fun _ => ?_⟩
    · have hV : numerical32 (v2InitialNuLog u).value = 3 / 2 := by
        unfold v2InitialNuLog; rw [h]; decide +kernel
      rw [hV]; norm_num
    · unfold v2InitialNuLog; rw [h]; decide +kernel
  · refine ⟨by unfold v2InitialNuLog; rw [h]; decide, ?_, fun hu => by omega⟩
    have hV : numerical32 (v2InitialNuLog u).value = 1 := by
      unfold v2InitialNuLog; rw [h]; decide +kernel
    rw [hV]; norm_num
  · refine ⟨by unfold v2InitialNuLog; rw [h]; decide, ?_, fun hu => by omega⟩
    have hV : numerical32 (v2InitialNuLog u).value = 1 / 2 := by
      unfold v2InitialNuLog; rw [h]; decide +kernel
    rw [hV]; norm_num
  · refine ⟨by unfold v2InitialNuLog; rw [h]; decide, ?_, fun hu => by omega⟩
    have hV : numerical32 (v2InitialNuLog u).value = 1 / 4 := by
      unfold v2InitialNuLog; rw [h]; decide +kernel
    rw [hV]; norm_num
  · refine ⟨by unfold v2InitialNuLog; rw [h]; decide, ?_, fun hu => by omega⟩
    have hV : numerical32 (v2InitialNuLog u).value = -(1 / 2) := by
      unfold v2InitialNuLog; rw [h]; decide +kernel
    rw [hV]; norm_num
  · refine ⟨by unfold v2InitialNuLog; rw [h]; decide, ?_, fun hu => by omega⟩
    have hV : numerical32 (v2InitialNuLog u).value = -1 := by
      unfold v2InitialNuLog; rw [h]; decide +kernel
    rw [hV]; norm_num
  · refine ⟨by unfold v2InitialNuLog; rw [h]; decide, ?_, fun hu => by omega⟩
    have hV : numerical32 (v2InitialNuLog u).value = -(3 / 2) := by
      unfold v2InitialNuLog; rw [h]; decide +kernel
    rw [hV]; norm_num
  · refine ⟨by unfold v2InitialNuLog; rw [h]; decide, ?_, fun hu => by omega⟩
    have hV : numerical32 (v2InitialNuLog u).value = -(5 / 2) := by
      unfold v2InitialNuLog; rw [h]; decide +kernel
    rw [hV]; norm_num

private theorem v2InitialRtuDyn_gamma_bounds (u : Nat) :
    let dyn := UnitDynamics.compute (v2InitialNuLog u) ThetaLogParam.default
    dyn.gamma.Finite ∧ (37 / 100 : ℚ) ≤ numerical64 dyn.gamma ∧
      numerical64 dyn.gamma ≤ 1001 / 1000 ∧
      (u = 0 → (99 / 100 : ℚ) ≤ numerical64 dyn.gamma) := by
  obtain ⟨hSat, ⟨hValLo, hValHi⟩, hVal0⟩ := v2InitialNuLog_spec u
  have hExpW := exp_admitted_wide_rel_error (v2InitialNuLog u).value hSat
  have hNuEq := Portable.expWide_eq_spec (v2InitialNuLog u).value
  dsimp only at hExpW
  rw [← hNuEq] at hExpW
  let nu := Portable.expWide (v2InitialNuLog u).value
  obtain ⟨hE52, hE32Lo, hE32Hi⟩ := exp_neg52_and_32_bounds
  have hExpLo : ((8 / 100 : ℚ) : ℝ) ≤ Real.exp (numerical32 (v2InitialNuLog u).value : ℝ) :=
    hE52.trans (Real.exp_le_exp.mpr (r_of_q hValLo))
  have hExpHi : Real.exp (numerical32 (v2InitialNuLog u).value : ℝ) ≤ ((5 : ℚ) : ℝ) :=
    (Real.exp_le_exp.mpr (r_of_q hValHi)).trans hE32Hi
  have hEps41 : (2 : ℝ) ^ (-41 : Int) * Real.exp (numerical32 (v2InitialNuLog u).value : ℝ) ≤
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
  refine ⟨hG.1, hGLo, hGHi, fun hu0 => ?_⟩
  have hExp0 : ((4 : ℚ) : ℝ) ≤ Real.exp (numerical32 (v2InitialNuLog u).value : ℝ) := by
    rw [hVal0 hu0]; exact hE32Lo
  have hNu0 : (399 / 100 : ℚ) ≤ numerical64 nu := Rat.cast_le (K := ℝ).mp
    ((r_of_q (by norm_num : (399 / 100 : ℚ) ≤ 4 - 1 / 1000000000)).trans
      (by
        rw [Rat.cast_sub]
        exact (sub_le_sub_right hExp0 _).trans
          (sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp hNuErrB.1))))
  have h2Nu0 : (79 / 10 : ℚ) ≤ numerical64 twoNu := by
    have hM : (798 / 100 : ℚ) ≤ 2 * numerical64 nu :=
      (by norm_num : (798 / 100 : ℚ) ≤ 2 * (399 / 100)).trans
        (mul_le_mul_of_nonneg_left hNu0 zero_le_two)
    exact (by norm_num : (79 / 10 : ℚ) ≤ 798 / 100 - 1 / 137438953472).trans
      ((sub_le_sub_right hM _).trans
        (sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp h2NuB.1)))
  have hS0R : ((99 / 100 : ℚ) : ℝ) ≤ (numerical64 s : ℝ) := by
    have hP : ((200 : ℚ) : ℝ) ≤ Real.exp (numerical64 twoNu : ℝ) := by
      have hGe7 : (7 : ℝ) ≤ (numerical64 twoNu : ℝ) :=
        (by norm_num : (7 : ℝ) ≤ ((79 / 10 : ℚ) : ℝ)).trans (r_of_q h2Nu0)
      have hE7 : Real.exp 1 ^ 7 ≤ Real.exp (numerical64 twoNu : ℝ) := by
        rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one]; exact Real.exp_le_exp.mpr hGe7
      exact (by norm_num : ((200 : ℚ) : ℝ) ≤ ((271 / 100 : ℚ) : ℝ) ^ 7).trans
        ((pow_le_pow_left₀ (by norm_num) exp_one_lo_hi.1 7).trans hE7)
    have hE : Real.exp (-(numerical64 twoNu : ℝ)) ≤ ((1 / 200 : ℚ) : ℝ) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      exact (by norm_num : (1 : ℝ) ≤ ((1 / 200 : ℚ) : ℝ) * ((200 : ℚ) : ℝ)).trans
        (mul_le_mul_of_nonneg_left hP (by norm_num))
    have h1mE : ((199 / 200 : ℚ) : ℝ) ≤ 1 - Real.exp (-(numerical64 twoNu : ℝ)) := by
      have h := sub_le_sub_left hE 1
      have hC : ((199 / 200 : ℚ) : ℝ) ≤ 1 - ((1 / 200 : ℚ) : ℝ) := by norm_num
      exact hC.trans h
    exact (r_of_q (by norm_num : (99 / 100 : ℚ) ≤ 199 / 200 - 1 / 100000000)).trans
      (by
        rw [Rat.cast_sub]
        exact (sub_le_sub_right h1mE _).trans
          (sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp hSB.1)))
  have hSqrt0 : ((994 / 1000 : ℚ) : ℝ) ≤ Real.sqrt (numerical64 s : ℝ) := by
    have h2 := Real.sqrt_le_sqrt
      ((by norm_num : ((994 / 1000 : ℚ) : ℝ) ^ 2 ≤ ((99 / 100 : ℚ) : ℝ)).trans hS0R)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ ((994 / 1000 : ℚ) : ℝ))] at h2
  exact Rat.cast_le (K := ℝ).mp
    ((r_of_q (by norm_num : (99 / 100 : ℚ) ≤ 994 / 1000 - 1 / 1000000000)).trans
      (by
        rw [Rat.cast_sub]
        exact (sub_le_sub_right hSqrt0 _).trans
          (sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp hGErrB.1))))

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
        (PortableTrig.zero64.add (tokenContribution64 word)) bt.isLt := by
    unfold accumTokensVal singleTokenObs
    simp only [List.foldl_cons, List.foldl_nil]
    have hRep : (Vector.replicate cfg.tokenBuckets PortableTrig.zero64).get bt =
        PortableTrig.zero64 := Vector.getElem_replicate bt.isLt
    change (Vector.replicate cfg.tokenBuckets PortableTrig.zero64).set bt.val
      (((Vector.replicate cfg.tokenBuckets PortableTrig.zero64).get bt).add
        (tokenContribution64 word)) bt.isLt = _
    rw [hRep]
  constructor
  · have hGet : (encodeObs cfg (singleTokenObs (maxScalars := maxScalars) hTok word)).get b =
        narrowTanh64 (PortableTrig.zero64.add (tokenContribution64 word)) := by
      have h1 := encodeObs_get_token cfg (singleTokenObs (maxScalars := maxScalars) hTok word) bt
      rw [h1, hTokAcc]
      exact congrArg narrowTanh64 (Vector.getElem_set_self bt.isLt)
    rw [hGet]
    obtain ⟨hcF, hcLo, hcHi⟩ := tokenContribution64_bounds word
    have hAdd := b64_add_zero_l _ _ b64_zero_fin hcF b64_zero_num (hcHi.trans (by norm_num))
    let x := PortableTrig.zero64.add (tokenContribution64 word)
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
    have hProj : (narrowTanh64 x).value = Conversion.narrow y := by
      unfold narrowTanh64; exact unitSigned.saturate_identity _ hCont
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
          (PortableTrig.zero64.add (tokenContribution64 word)) bt.isLt).get ⟨j.val, hT⟩ =
          PortableTrig.zero64 := by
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

private theorem rtuUnit_singleToken_bounds {d : Nat} (uIdx : Nat) (obs32 : Vector Binary32 d)
    (b : Fin d)
    (hObsB : (obs32.get b).Finite ∧
      (3 / 8 : ℚ) - 1 / 10000 ≤ |numerical32 (obs32.get b)| ∧
      |numerical32 (obs32.get b)| ≤ 77 / 100)
    (hObsZ : ∀ j : Fin d, j ≠ b → obs32.get j = Binary32.zero)
    (isSecond : Bool) (h1 h2 : Acorn.DiagonalRtu.Finite32)
    (hh1 : h1.value = Binary32.zero ∨ h1.value = Binary32.zero.negate)
    (hh2 : h2.value = Binary32.zero ∨ h2.value = Binary32.zero.negate)
    (row : Vector Acorn.DiagonalRtu.Finite32 d)
    (hRow : ∃ w : UInt64, row.get b = v2NonZeroRtuWeight w) :
    let dyn := UnitDynamics.compute (v2InitialNuLog uIdx) ThetaLogParam.default
    let obsAbs : ℚ := |numerical32 (obs32.get b)|
    let u := Acorn.DiagonalRtu.dotProduct64 row obs32
    let pre := if isSecond then
        linearPre2 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u
      else
        linearPre1 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u
    let hNext := Acorn.DiagonalRtu.Finite32.orFallback (if isSecond then h2 else h1)
      (Conversion.narrow pre)
    let out := Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen hNext.value))
    out.Finite ∧
      (uIdx = 0 → (277 / 1000 : ℚ) * obsAbs - 1 / 50000 ≤ |numerical32 out|) ∧
      |numerical32 out| ≤ (1001 / 1000 : ℚ) * obsAbs + 1 / 50000 ∧
      (1 / 16 : ℚ) ≤ |numerical32 out| ∧ |numerical32 out| ≤ 4 / 5 := by
  intro dyn obsAbs u pre hNext out
  have hDynB := v2InitialRtuDyn_gamma_bounds uIdx
  have hDynAll := unitDynamics_finite_and_contractive (v2InitialNuLog uIdx) ThetaLogParam.default
  have hGamPos : 0 < numerical64 dyn.gamma := lt_of_lt_of_le (by norm_num) hDynB.2.1
  have hGamNN : 0 ≤ numerical64 dyn.gamma := le_of_lt hGamPos
  have hObs37 : (3749 / 10000 : ℚ) ≤ obsAbs :=
    (by norm_num : (3749 / 10000 : ℚ) ≤ 3 / 8 - 1 / 10000).trans hObsB.2.1
  have hObsLe1 : obsAbs ≤ 1 := hObsB.2.2.trans (by norm_num)
  let cAbs : ℚ := numerical64 dyn.gamma * obsAbs
  have hcAbsLo : (138 / 1000 : ℚ) ≤ cAbs :=
    (by norm_num : (138 / 1000 : ℚ) ≤ (37 / 100) * (3749 / 10000)).trans
      (mul_le_mul hDynB.2.1 hObs37 (by norm_num) hGamNN)
  have hcAbsLeObs : cAbs ≤ (1001 / 1000 : ℚ) * obsAbs :=
    mul_le_mul_of_nonneg_right hDynB.2.2.1 (abs_nonneg _)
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
    exact (mul_le_mul hDynB.2.2.1 huLe2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hGMul := binary64_mul_finite_error dyn.gamma u hDynB.1 hDot.1 (hGamULe.trans (by norm_num))
  have hPreEq : pre.Finite ∧ numerical64 pre = numerical64 (dyn.gamma.mul u) := by
    have h1F : (Conversion.widen h1.value).Finite := Conversion.widen_finite _ h1.finite
    have h2F : (Conversion.widen h2.value).Finite := Conversion.widen_finite _ h2.finite
    have h1Z : numerical64 (Conversion.widen h1.value) = 0 := by
      rw [numerical_widen_exact _ h1.finite]; exact b32_zero_or_negZero_num _ hh1
    have h2Z : numerical64 (Conversion.widen h2.value) = 0 := by
      rw [numerical_widen_exact _ h2.finite]; exact b32_zero_or_negZero_num _ hh2
    have m1 := b64_mul_zero_r dyn.g (Conversion.widen h1.value) hDynAll.2.2.2.2.2.1 h1F h1Z
    have m2 := b64_mul_zero_r dyn.phi (Conversion.widen h2.value) hDynAll.2.2.2.2.2.2.1 h2F h2Z
    have m3B : |numerical64 (dyn.gamma.mul u)| ≤ 4000 :=
      (q_abs_le_of_sub hGMul.2 hGamULe).trans (by norm_num)
    cases isSecond
    · change (linearPre1 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u).Finite ∧
        _
      unfold linearPre1
      have s1 := b64_sub_zero_zero _ _ m1.1 m2.1 m1.2 m2.2
      exact b64_add_zero_l _ _ s1.1 hGMul.1 s1.2 m3B
    · change (linearPre2 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u).Finite ∧
        _
      unfold linearPre2
      have m1' := b64_mul_zero_r dyn.g (Conversion.widen h2.value) hDynAll.2.2.2.2.2.1 h2F h2Z
      have m2' := b64_mul_zero_r dyn.phi (Conversion.widen h1.value) hDynAll.2.2.2.2.2.2.1 h1F h1Z
      have s2 := b64_add_zero_l _ _ m1'.1 m2'.1 m1'.2 (by rw [m2'.2, abs_zero]; norm_num)
      exact b64_add_zero_l _ _ s2.1 hGMul.1 (s2.2.trans m2'.2) m3B
  have hGSmall : numerical64 dyn.gamma * (1 / 137438953472 : ℚ) ≤ 1 / 10000000000 :=
    (mul_le_mul_of_nonneg_right hDynB.2.2.1 (by norm_num)).trans (by norm_num)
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
  have hhHi78 : |numerical32 h32| ≤ 78 / 100 :=
    hhHi.trans ((add_le_add_left hcAbsHi _).trans (by norm_num))
  have hAbsLeR : |(numerical32 h32 : ℝ)| ≤ ((78 / 100 : ℚ) : ℝ) := by
    rw [← Rat.cast_abs]; exact r_of_q hhHi78
  have hWFin := Conversion.widen_finite h32 hNH.1
  have hWVal := numerical_widen_exact h32 hNH.1
  obtain ⟨hyF, hyLo, hyHi, hyErr⟩ :=
    tanhWide64_finite_bounds_and_error (Conversion.widen h32) hWFin
  let y := PortableTrig.tanhWide64 (Conversion.widen h32)
  have hyE : |(numerical64 y : ℝ) - realTanh (numerical32 h32 : ℝ)| ≤
      ((3 / 100000000 : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat, ← hWVal]; exact hyErr
  have hRealLo : ((56 / 100 : ℚ) : ℝ) * |(numerical32 h32 : ℝ)| ≤
      |realTanh (numerical32 h32 : ℝ)| := by
    rw [realTanh_abs_eq]
    have hR := realTanh_lower_ratio |(numerical32 h32 : ℝ)| (abs_nonneg _)
    have hDiv : ((56 / 100 : ℚ) : ℝ) * |(numerical32 h32 : ℝ)| ≤
        |(numerical32 h32 : ℝ)| / (1 + |(numerical32 h32 : ℝ)|) := by
      rw [le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _))]
      have h1p : 1 + |(numerical32 h32 : ℝ)| ≤ ((178 / 100 : ℚ) : ℝ) :=
        (add_le_add_right hAbsLeR 1).trans (by norm_num)
      have hM : ((56 / 100 : ℚ) : ℝ) * (1 + |(numerical32 h32 : ℝ)|) ≤ 1 :=
        (mul_le_mul_of_nonneg_left h1p (by norm_num)).trans (by norm_num)
      rw [mul_right_comm]
      exact (mul_le_mul_of_nonneg_right hM (abs_nonneg _)).trans_eq (one_mul _)
    exact hDiv.trans hR
  have hyAbsLo : (56 / 100 : ℚ) * ((1 / 2 : ℚ) * cAbs) - 1 / 100000 ≤ |numerical64 y| := by
    have h1 := r_abs_ge_of_sub hyE hRealLo
    have hLoR : (((1 / 2 : ℚ) * cAbs - 1 / 500000 : ℚ) : ℝ) ≤
        |(numerical32 h32 : ℝ)| := by
      rw [← Rat.cast_abs]; exact r_of_q hhLo
    have hM := mul_le_mul_of_nonneg_left hLoR (by norm_num : (0 : ℝ) ≤ ((56 / 100 : ℚ) : ℝ))
    rw [Rat.cast_sub, mul_sub] at hM
    have h2 := (sub_le_sub_right hM _).trans h1
    rw [sub_sub, ← Rat.cast_mul, ← Rat.cast_mul, ← Rat.cast_add] at h2
    exact Rat.cast_le (K := ℝ).mp (by
      rw [Rat.cast_sub, Rat.cast_abs]
      exact (sub_le_sub_left (r_of_q (by norm_num :
        (56 / 100 : ℚ) * (1 / 500000) + 3 / 100000000 ≤ 1 / 100000)) _).trans h2)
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
  have hOutLo : (56 / 100 : ℚ) * ((1 / 2 : ℚ) * cAbs) - 1 / 50000 ≤
      |numerical32 (Conversion.narrow y)| := by
    have h1 := q_abs_ge_of_sub hOutN.2 hyAbsLo
    rw [sub_sub] at h1
    exact (sub_le_sub_left (by norm_num) _).trans h1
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
  refine ⟨hOutN.1, fun hu0 => ?_, hOutHi, hOut116, hOut45⟩
  have hG0 := hDynB.2.2.2 hu0
  have hC0 : (99 / 100 : ℚ) * obsAbs ≤ cAbs :=
    mul_le_mul_of_nonneg_right hG0 (abs_nonneg _)
  have h1 : (277 / 1000 : ℚ) * obsAbs ≤ (56 / 100 : ℚ) * ((1 / 2 : ℚ) * cAbs) := by
    have hM := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hC0 (by norm_num : (0 : ℚ) ≤ 1 / 2))
      (by norm_num : (0 : ℚ) ≤ 56 / 100)
    rw [← mul_assoc, ← mul_assoc] at hM
    exact (mul_le_mul_of_nonneg_right
      (by norm_num : (277 / 1000 : ℚ) ≤ (56 / 100) * (1 / 2) * (99 / 100)) (abs_nonneg _)).trans hM
  exact (sub_le_sub_right h1 _).trans hOutLo

private theorem q_rtu_ratio {obsAbs v0 vj : ℚ} (hObsLo : 3749 / 10000 ≤ obsAbs)
    (h0 : (277 / 1000 : ℚ) * obsAbs - 1 / 50000 ≤ v0)
    (hj : vj ≤ (1001 / 1000 : ℚ) * obsAbs + 1 / 50000) :
    vj ≤ (37 / 10 : ℚ) * v0 := by
  have hM := mul_le_mul_of_nonneg_left h0 (by norm_num : (0 : ℚ) ≤ 37 / 10)
  rw [mul_sub, ← mul_assoc] at hM
  have hGap : (1001 / 1000 : ℚ) * obsAbs + 1 / 50000 ≤
      (37 / 10 : ℚ) * (277 / 1000) * obsAbs - (37 / 10) * (1 / 50000) := by
    rw [le_sub_iff_add_le, add_assoc]
    have hDiff : (1 / 50000 : ℚ) + (37 / 10) * (1 / 50000) ≤ (239 / 10000 : ℚ) * obsAbs :=
      (by norm_num : (1 / 50000 : ℚ) + (37 / 10) * (1 / 50000) ≤
        (239 / 10000) * (3749 / 10000)).trans
        (mul_le_mul_of_nonneg_left hObsLo (by norm_num))
    have hSum : (1001 / 1000 : ℚ) * obsAbs + (239 / 10000 : ℚ) * obsAbs =
        (37 / 10 : ℚ) * (277 / 1000) * obsAbs := by
      ring
    exact (add_le_add_right hDiff _).trans_eq hSum
  exact (hj.trans hGap).trans hM

private theorem rtuFeats_singleToken_bounds {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (seed : UInt64) (hTok : 0 < maxTokens) (word : Features.SensorWord) :
    let feats := (encodeAndRtuCosted cfg (State.initial cfg seed)
      (singleTokenObs (maxScalars := maxScalars) hTok word)).val.1
    (∀ j : Fin cfg.rtuFeatureDim,
      (feats[j]'j.isLt).Finite ∧ (1 / 16 : ℚ) ≤ |numerical32 (feats[j]'j.isLt)| ∧
        |numerical32 (feats[j]'j.isLt)| ≤ 4 / 5) ∧
    (∀ j : Fin cfg.rtuFeatureDim,
      |numerical32 (feats[j]'j.isLt)| ≤
        (37 / 10 : ℚ) * |numerical32 (feats.get ⟨0, cfg.rtuFeatureDimPos⟩)|) := by
  let s0 := State.initial cfg seed
  let obs := singleTokenObs (maxScalars := maxScalars) hTok word
  let bt := tokenBucket cfg.tokenBuckets cfg.tokenBucketsPos word
  let b : Fin cfg.obsDim := ⟨bt.val, by unfold AgentConfig.obsDim; omega⟩
  have hObsE := encodeObs_singleToken_entries (maxScalars := maxScalars) cfg hTok word
  dsimp only at hObsE
  let obs32 := unitScalarVecToBinary32 (encodeObs cfg obs)
  have hObsB : (obs32.get b).Finite ∧
      (3 / 8 : ℚ) - 1 / 10000 ≤ |numerical32 (obs32.get b)| ∧
      |numerical32 (obs32.get b)| ≤ 77 / 100 := by
    have hG : obs32.get b = ((encodeObs cfg obs).get b).value := by
      unfold obs32 unitScalarVecToBinary32; rw [vec_get_ofFn]
    rw [hG]
    exact ⟨((encodeObs cfg obs).get b).legal.1, hObsE.1.1, hObsE.1.2⟩
  have hObsZ : ∀ j : Fin cfg.obsDim, j ≠ b → obs32.get j = Binary32.zero := fun j hNe => by
    have hG : obs32.get j = ((encodeObs cfg obs).get j).value := by
      unfold obs32 unitScalarVecToBinary32; rw [vec_get_ofFn]
    rw [hG, hObsE.2 j hNe]; rfl
  let obsAbs : ℚ := |numerical32 (obs32.get b)|
  have hObsLo : (3749 / 10000 : ℚ) ≤ obsAbs :=
    (by norm_num : (3749 / 10000 : ℚ) ≤ 3 / 8 - 1 / 10000).trans hObsB.2.1
  have hEach : ∀ j : Fin cfg.rtuFeatureDim,
      let v := ((encodeAndRtuCosted cfg s0 obs).val.1).get j
      v.Finite ∧
        (j.val = 0 → (277 / 1000 : ℚ) * obsAbs - 1 / 50000 ≤ |numerical32 v|) ∧
        |numerical32 v| ≤ (1001 / 1000 : ℚ) * obsAbs + 1 / 50000 ∧
        (1 / 16 : ℚ) ≤ |numerical32 v| ∧ |numerical32 v| ≤ 4 / 5 := fun j => by
    have hG := encodeAndRtu_feats_get cfg s0 obs j
    dsimp only
    rw [hG]; dsimp only
    split
    · rename_i hj
      let u : Fin cfg.rtuUnits := ⟨j.val, hj⟩
      have hOut1 :
          ((Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams s0.rtuState
            obs32).val.1.out1[j.val]'hj) =
          (Acorn.DiagonalRtu.linearUnitStepCosted .tanh s0.rtuParams s0.rtuState
            obs32 u).val.out1 := by
        change ((Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams s0.rtuState
          obs32).val.1.out1.get u) = _
        simp only [Acorn.DiagonalRtu.linearStepCosted, CostedWith.bind_val,
          CostedWith.ofFn_val, CostedWith.mapVector_val, CostedWith.op_val, CostedWith.pure_val]
        rw [vec_get_map, vec_get_ofFn]
      rw [hOut1]
      simp only [Acorn.DiagonalRtu.linearUnitStepCosted, PostActivation.eval64,
        CostedWith.bind_val, CostedWith.op_val, CostedWith.pure_val]
      rw [State.initial_rtuParams_nuLog cfg seed u, State.initial_rtuParams_thetaLog cfg seed u]
      have hDot1 : (Acorn.DiagonalRtu.dotProduct64Costed (s0.rtuParams.wx1.get u) obs32).val =
          Acorn.DiagonalRtu.dotProduct64 (s0.rtuParams.wx1.get u) obs32 := rfl
      rw [hDot1]
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        rtuUnit_singleToken_bounds u.val obs32 b hObsB hObsZ false
          (s0.rtuState.h1.get u) (s0.rtuState.h2.get u)
          ((State.initial_rtuZeroHidden cfg seed).1 u) ((State.initial_rtuZeroHidden cfg seed).2 u)
          (s0.rtuParams.wx1.get u) (State.initial_rtuParams_wx1_entry cfg seed u b)
    · rename_i hj
      have hLt : j.val - cfg.rtuUnits < cfg.rtuUnits :=
        Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) (Nat.two_mul cfg.rtuUnits ▸ j.isLt)
      let u : Fin cfg.rtuUnits := ⟨j.val - cfg.rtuUnits, hLt⟩
      have hOut2 :
          ((Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams s0.rtuState
            obs32).val.1.out2[j.val - cfg.rtuUnits]'hLt) =
          (Acorn.DiagonalRtu.linearUnitStepCosted .tanh s0.rtuParams s0.rtuState
            obs32 u).val.out2 := by
        change ((Acorn.DiagonalRtu.linearStepCosted .tanh s0.rtuParams s0.rtuState
          obs32).val.1.out2.get u) = _
        simp only [Acorn.DiagonalRtu.linearStepCosted, CostedWith.bind_val,
          CostedWith.ofFn_val, CostedWith.mapVector_val, CostedWith.op_val, CostedWith.pure_val]
        rw [vec_get_map, vec_get_ofFn]
      rw [hOut2]
      simp only [Acorn.DiagonalRtu.linearUnitStepCosted, PostActivation.eval64,
        CostedWith.bind_val, CostedWith.op_val, CostedWith.pure_val]
      rw [State.initial_rtuParams_nuLog cfg seed u, State.initial_rtuParams_thetaLog cfg seed u]
      have hDot2 : (Acorn.DiagonalRtu.dotProduct64Costed (s0.rtuParams.wx2.get u) obs32).val =
          Acorn.DiagonalRtu.dotProduct64 (s0.rtuParams.wx2.get u) obs32 := rfl
      rw [hDot2]
      have hB := rtuUnit_singleToken_bounds u.val obs32 b hObsB hObsZ true
        (s0.rtuState.h1.get u) (s0.rtuState.h2.get u)
        ((State.initial_rtuZeroHidden cfg seed).1 u) ((State.initial_rtuZeroHidden cfg seed).2 u)
        (s0.rtuParams.wx2.get u) (State.initial_rtuParams_wx2_entry cfg seed u b)
      simp only [↓reduceIte] at hB
      have hNe0 : j.val ≠ 0 := by
        have hPos := cfg.rtuUnitsPos
        omega
      exact ⟨hB.1, fun h0 => absurd h0 hNe0, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2⟩
  refine ⟨fun j => ⟨(hEach j).1, (hEach j).2.2.2.1, (hEach j).2.2.2.2⟩, fun j => ?_⟩
  exact q_rtu_ratio hObsLo ((hEach ⟨0, cfg.rtuFeatureDimPos⟩).2.1 rfl) (hEach j).2.2.1

theorem encodeAndForward_token_sensitive {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (hAct : cfg.trunkCfg.activation = .tanh) (seed : UInt64)
    (hTok : 0 < maxTokens) (word : Features.SensorWord) :
    let fwdTok := (encodeAndForwardCosted cfg (State.initial cfg seed)
      (singleTokenObs (maxScalars := maxScalars) hTok word)).val
    let fwdEmpty := (encodeAndForwardCosted cfg (State.initial cfg seed)
      (emptyObs maxTokens maxScalars)).val
    (1 / 256 : ℚ) ≤ |numerical32 (fwdTok.zLatent.get ⟨0, cfg.latentDimPos⟩).value| ∧
      fwdTok.zLatent ≠ fwdEmpty.zLatent := by
  let s0 := State.initial cfg seed
  let obsTok := singleTokenObs (maxScalars := maxScalars) hTok word
  have hRtu := rtuFeats_singleToken_bounds (maxScalars := maxScalars) cfg seed hTok word
  have hZ0Ge : (1 / 256 : ℚ) ≤
      |numerical32 ((encodeAndForwardCosted cfg s0 obsTok).val.zLatent.get
        ⟨0, cfg.latentDimPos⟩).value| := by
    rw [encodeAndForward_zLatent_get cfg s0 obsTok ⟨0, cfg.latentDimPos⟩]
    exact initial_trunk_forward_sensitive cfg hAct seed
      (encodeAndRtuCosted cfg s0 obsTok).val.1 hRtu.1 hRtu.2
  have hEmpty := encodeAndForward_zeroLatent_of_emptyObs cfg hAct s0
    (State.initial_rtuZeroHidden cfg seed) (State.initial_trunkZeroBias cfg seed)
    (emptyObs maxTokens maxScalars) rfl
  refine ⟨hZ0Ge, fun hEq => ?_⟩
  have h0 :=
    congrArg (fun v : LatentVec cfg.latentDim => (v.get ⟨0, cfg.latentDimPos⟩).value) hEq
  rw [hEmpty.1] at h0
  have hRep : ((Vector.replicate cfg.latentDim zeroLatent).get ⟨0, cfg.latentDimPos⟩).value =
      Binary32.zero := by
    change ((Vector.replicate cfg.latentDim zeroLatent)[0]'cfg.latentDimPos).value = _
    rw [Vector.getElem_replicate cfg.latentDimPos]; rfl
  rw [hRep] at h0
  rw [h0, binary32_zero_numerical, abs_zero] at hZ0Ge
  exact not_lt_of_ge hZ0Ge (by norm_num)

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
      outTok.2.control ≠ outEmpty.2.control := by
  let cfg := AgentConfig.forWire w
  let s0 := State.initial cfg seed
  let obsEmpty := emptyObs w.iface.maxTokens w.iface.maxScalars
  let obsTok := singleTokenObs (maxScalars := w.iface.maxScalars) hTok word
  let pEmpty : PolyPercept w.iface := ⟨obsEmpty, mask, reward, signals⟩
  let pTok : PolyPercept w.iface := ⟨obsTok, mask, reward, signals⟩
  have hSens := encodeAndForward_token_sensitive (maxScalars := w.iface.maxScalars)
    cfg rfl seed hTok word
  have hEmptyFwd := encodeAndForward_zeroLatent_of_emptyObs cfg rfl s0
    (State.initial_rtuZeroHidden cfg seed) (State.initial_trunkZeroBias cfg seed) obsEmpty rfl
  rcases step_exists_projection cfg s0 obsTok reward mask signals with
    ⟨selTok, tgtTok, hTokBias, hTokLat, hTokCtrl, hTokPrev⟩
  rcases step_exists_projection cfg s0 obsEmpty reward mask signals with
    ⟨selEmpty, tgtEmpty, hEmptyBias, hEmptyLat, hEmptyCtrl, hEmptyPrev⟩
  have hStepEmpty : v2WireFactory.step w s0 pEmpty =
      let r := Acorn.V2.Agent.step cfg s0 obsEmpty reward mask signals; (r.1, r.2.1) :=
    (v2WireFactory_step_eq w s0 pEmpty).trans (v2WireStep_eq_step w s0 pEmpty)
  have hStepTok : v2WireFactory.step w s0 pTok =
      let r := Acorn.V2.Agent.step cfg s0 obsTok reward mask signals; (r.1, r.2.1) :=
    (v2WireFactory_step_eq w s0 pTok).trans (v2WireStep_eq_step w s0 pTok)
  have hInit : v2WireFactory.init w seed = s0 := v2WireFactory_init_eq w seed
  dsimp only
  rw [hInit]
  constructor
  · intro hEq
    rw [hStepTok, hStepEmpty] at hEq
    dsimp only at hEq
    rw [hTokPrev, hEmptyPrev] at hEq
    simp only [Option.map_some] at hEq
    exact hSens.2 (Option.some.inj hEq)
  · have hPhiEmpty0 :
        (encodeAndForwardCosted cfg s0 obsEmpty).val.controlFeats.get ⟨0, cfg.controlDimPos⟩ =
        Binary32.zero := by
      rw [hEmptyFwd.2.1]
      exact zeroBiasFeatures_latent_zero cfg ⟨0, cfg.latentDimPos⟩
    have hPhiTok0 : (1 / 5000 : ℚ) ≤
        |numerical32 ((encodeAndForwardCosted cfg s0 obsTok).val.controlFeats.get
          ⟨0, cfg.controlDimPos⟩)| := by
      rw [encodeAndForward_controlFeats_eq cfg s0 obsTok]
      exact controlFeature0_token_lower cfg _ hSens.1
    exact control_ne_of_projections w seed mask reward _ _ _ _
      selTok.1.action selEmpty.1.action
      tgtTok.value selTok.1.behaviorProb.value
      tgtEmpty.value selEmpty.1.behaviorProb.value
      hTokBias hTokLat hEmptyBias hEmptyLat
      ((congrArg (fun x => x.2.control) hStepTok).trans hTokCtrl)
      ((congrArg (fun x => x.2.control) hStepEmpty).trans hEmptyCtrl)
      hPhiTok0 hPhiEmpty0

end AcornVerif.V2.AgentV2Sensitivity
