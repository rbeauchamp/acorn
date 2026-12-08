module

public import AcornVerif.V2.AgentV2SensitivityFloat
public import AcornVerif.V2.CompactTrunk
public import AcornVerif.PortableActivationError

@[expose] public section

namespace AcornVerif.V2.AgentV2SensitivityTrunk

open Acorn Acorn.Poly Acorn.Wire
open Acorn.CompactTrunk Acorn.DiagonalRtu Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentDivision AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableActivationError
open AcornVerif.V2.CompactTrunk AcornVerif.V2.RealSwiftTd
open AcornVerif.V2.AgentV2SensitivityFloat
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat

private theorem q_pos (n : Nat) (h : Nat.ble 1 n = true) : (0 : ℚ) < (n : ℚ) :=
  Nat.cast_pos.mpr (Nat.le_of_ble_eq_true h)

private theorem q_nat_le (a b : Nat) (h : Nat.ble a b = true) : (a : ℚ) ≤ (b : ℚ) :=
  Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_nat_lt (a b : Nat) (h : Nat.ble (a + 1) b = true) : (a : ℚ) < (b : ℚ) :=
  Nat.cast_lt.mpr (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h))

private theorem q_div_nn (a b : Nat) : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) :=
  div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)

private theorem q_div_le_div (a b c d : Nat) (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : Nat.ble (a * d) (c * b) = true) : (a : ℚ) / (b : ℚ) ≤ (c : ℚ) / (d : ℚ) := by
  rw [div_le_div_iff₀ (q_pos b hb) (q_pos d hd), ← Nat.cast_mul, ← Nat.cast_mul]
  exact q_nat_le _ _ h

private theorem q_div_le_nat (a b c : Nat) (hb : Nat.ble 1 b = true)
    (h : Nat.ble a (c * b) = true) : (a : ℚ) / (b : ℚ) ≤ (c : ℚ) := by
  rw [div_le_iff₀ (q_pos b hb), ← Nat.cast_mul]
  exact q_nat_le _ _ h

private theorem q_div_add_div_le (a b c d e f : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true) (hf : Nat.ble 1 f = true)
    (h : Nat.ble ((a * d + b * c) * f) (e * (b * d)) = true) :
    (a : ℚ) / (b : ℚ) + (c : ℚ) / (d : ℚ) ≤ (e : ℚ) / (f : ℚ) := by
  have hb0 := q_pos b hb
  have hd0 := q_pos d hd
  rw [div_add_div _ _ hb0.ne' hd0.ne', div_le_div_iff₀ (mul_pos hb0 hd0) (q_pos f hf),
    ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul,
    ← Nat.cast_mul, ← Nat.cast_mul]
  exact q_nat_le _ _ h

private theorem q_div_sub_div_ge (a b c d e f : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true) (hf : Nat.ble 1 f = true)
    (h : Nat.ble ((e * d + f * c) * b) (a * (f * d)) = true) :
    (e : ℚ) / (f : ℚ) ≤ (a : ℚ) / (b : ℚ) - (c : ℚ) / (d : ℚ) := by
  refine le_sub_iff_add_le.mpr ?_
  exact q_div_add_div_le e f c d a b hf hd hb h

private theorem r_div_nn (a b : Nat) : (0 : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)

private theorem r_div_pos (a b : Nat) (ha : Nat.ble 1 a = true) (hb : Nat.ble 1 b = true) :
    (0 : ℝ) < (a : ℝ) / (b : ℝ) :=
  div_pos (Nat.cast_pos.mpr (Nat.le_of_ble_eq_true ha))
    (Nat.cast_pos.mpr (Nat.le_of_ble_eq_true hb))

private theorem q_div_add_div_le_nat (a b c d n : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : Nat.ble (a * d + b * c) (n * (b * d)) = true) :
    (a : ℚ) / (b : ℚ) + (c : ℚ) / (d : ℚ) ≤ (n : ℚ) := by
  have hb0 := q_pos b hb
  have hd0 := q_pos d hd
  rw [div_add_div _ _ hb0.ne' hd0.ne', div_le_iff₀ (mul_pos hb0 hd0),
    ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul]
  exact q_nat_le _ _ h

private theorem q_one_add_div (a b c : Nat) (hb : Nat.ble 1 b = true) (h : b + a = c) :
    (1 : ℚ) + (a : ℚ) / (b : ℚ) = (c : ℚ) / (b : ℚ) := by
  have hb0 := (q_pos b hb).ne'
  rw [← div_self hb0, ← add_div, ← Nat.cast_add, h]

private theorem q_abs_ge_of_sub {x y c e : ℚ} (hSub : |x - y| ≤ e) (hy : c ≤ |y|) :
    c - e ≤ |x| := by
  have h1 := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm] at h1
  exact sub_le_iff_le_add'.mpr (le_trans hy (sub_le_iff_le_add.mp (le_trans h1 hSub)))

private theorem q_add_le_of_abs {a b e : ℚ} (h : |a - b| ≤ e) : a ≤ b + e :=
  sub_le_iff_le_add'.mp (abs_le.mp h).2

private theorem q_sub_le_of_abs {a b e : ℚ} (h : |a - b| ≤ e) : b - e ≤ a :=
  sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp h).1)

private theorem b32_zero_abs_le_4000 :
    |numerical64 (Conversion.widen CompactTrunk.zeroWeight.value)| ≤ 4000 := by
  rw [widenZeroWeight_num, abs_zero]; exact Nat.cast_nonneg 4000

private theorem b64_zero_abs_le_4000 : |(0 : ℚ)| ≤ 4000 := by
  rw [abs_zero]; exact Nat.cast_nonneg 4000

private theorem b32_zero_or_negZero_num (x : Binary32)
    (h : x = Binary32.zero ∨ x = Binary32.zero.negate) : x.Finite ∧ numerical32 x = 0 := by
  rcases h with rfl | rfl
  · exact ⟨binary32_zero_finite, binary32_zero_numerical⟩
  · exact ⟨Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl), rfl⟩

private theorem narrow_lim_3000 :
    (3000 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by
  norm_num

private theorem rmsEpsRange_lower_nonneg : (0 : ℚ) ≤ numerical32 rmsEpsRange.lower := by
  change (0 : ℚ) ≤ (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-57 : Int); norm_num

private theorem rmsScaleThreshold64_fin : rmsScaleThreshold64.Finite :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

private theorem rmsScaleThreshold64_ge_100 : (100 : ℚ) ≤ numerical64 rmsScaleThreshold64 := by
  change (100 : ℚ) ≤ (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (68 : Int); norm_num

private theorem b32_15_4096_fin : (⟨0x3b700000⟩ : Binary32).Finite :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

private theorem b32_74_fin : (⟨0x3fe00000⟩ : Binary32).Finite :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

private theorem b32_15_4096_num : numerical32 ⟨0x3b700000⟩ = 15 / 4096 := by
  change (1 : ℚ) * 15728640 * (2 : ℚ) ^ (-32 : Int) = 15 / 4096; norm_num

private theorem b32_74_num : numerical32 ⟨0x3fe00000⟩ = 7 / 4 := by
  change (1 : ℚ) * 14680064 * (2 : ℚ) ^ (-23 : Int) = 7 / 4; norm_num

private theorem b32_sqrt_15_4096_ge :
    (1 / 17 : ℚ) ≤ numerical32 (Portable.sqrt ⟨0x3b700000⟩) := by
  have hSE := sqrt_error ⟨0x3b700000⟩ b32_15_4096_fin (by rw [b32_15_4096_num]; norm_num)
  have hSqrtLo : (6 / 100 : ℝ) ≤ Real.sqrt (numerical32 ⟨0x3b700000⟩ : ℝ) := by
    rw [b32_15_4096_num, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
    have h := Real.sqrt_le_sqrt (show (6 / 100 : ℝ) ^ 2 ≤ (15 / 4096 : ℝ) by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hSqrtHi : Real.sqrt (numerical32 ⟨0x3b700000⟩ : ℝ) ≤ (2 : ℝ) ^ (-4 : Int) := by
    rw [b32_15_4096_num, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
    have h := Real.sqrt_le_sqrt (show (15 / 4096 : ℝ) ≤ ((2 : ℝ) ^ (-4 : Int)) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hUlp := ulp_mono Format.binary32 (Real.sqrt_nonneg _) hSqrtHi
  rw [ulp_zpow] at hUlp
  change ulp Format.binary32 (Real.sqrt (numerical32 ⟨0x3b700000⟩ : ℝ)) ≤ (2 : ℝ) ^ (-27 : Int)
    at hUlp
  have hErr := le_trans hSE.2.2 (div_le_div_of_nonneg_right hUlp zero_le_two)
  have hLoR : ((1 / 17 : ℚ) : ℝ) ≤ (numerical32 (Portable.sqrt ⟨0x3b700000⟩) : ℝ) :=
    le_trans (by norm_num)
      (le_trans (sub_le_sub_right hSqrtLo _)
        (sub_le_iff_le_add.mpr (neg_le_sub_iff_le_add.mp (abs_le.mp hErr).1)))
  exact Rat.cast_le.mp hLoR

private theorem b32_sqrt_74_le : numerical32 (Portable.sqrt ⟨0x3fe00000⟩) ≤ 7 / 5 := by
  have hSE := sqrt_error ⟨0x3fe00000⟩ b32_74_fin (by rw [b32_74_num]; norm_num)
  have hSqrtHi : Real.sqrt (numerical32 ⟨0x3fe00000⟩ : ℝ) ≤ 135 / 100 := by
    rw [b32_74_num, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat]
    have h := Real.sqrt_le_sqrt (show (7 / 4 : ℝ) ≤ (135 / 100 : ℝ) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hUlp := ulp_mono Format.binary32 (Real.sqrt_nonneg _)
    (le_trans hSqrtHi (show (135 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : Int) by norm_num))
  rw [ulp_zpow] at hUlp
  change ulp Format.binary32 (Real.sqrt (numerical32 ⟨0x3fe00000⟩ : ℝ)) ≤ (2 : ℝ) ^ (-22 : Int)
    at hUlp
  have h2 := le_trans hSE.2.2 (div_le_div_of_nonneg_right hUlp zero_le_two)
  have hHiR : (numerical32 (Portable.sqrt ⟨0x3fe00000⟩) : ℝ) ≤ ((7 / 5 : ℚ) : ℝ) :=
    le_trans (sub_le_iff_le_add'.mp (abs_le.mp h2).2)
      (le_trans (add_le_add hSqrtHi le_rfl) (by norm_num))
  exact Rat.cast_le.mp hHiR

private theorem tanh_err_const :
    ((1 / 2 : ℝ) + (2 : ℝ) ^ (-14 : Int)) * (2 : ℝ) ^ (-23 : Int) ≤ 1 / 1000000 := by
  norm_num

private theorem tanh_err_coeff_nn : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-14 : Int) := by
  norm_num

private theorem bit63_zero_of_mod_zero {b : Nat}
    (h1 : b % 2 ^ 52 = 0) (h2 : (b / 2 ^ 52) % 2 ^ 11 = 0) : b % 2 ^ 63 = 0 := by omega

theorem tanh_eq_zero_of_num32 (x : Binary32) (hx : x.Finite) (h0 : numerical32 x = 0) :
    Portable.tanh x = Binary32.zero := by
  rcases b32_eq_zero_or_negZero x hx h0 with rfl | rfl <;> rfl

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

theorem trunk_forwardWithCache_zero_of_zero {shape : CompactTrunk.Shape}
    (config : CompactTrunk.Config) (hAct : config.activation = .tanh)
    (trunk : TrunkState shape) (hZero : TrunkZeroBias trunk)
    (x : Vector Binary32 shape.inputDim)
    (hx : ∀ j : Fin shape.inputDim, (x[j]'j.isLt).Finite ∧ numerical32 (x[j]'j.isLt) = 0) :
    ∀ k : Fin shape.outputDim,
      ((forwardWithCache config trunk x).output[k]'k.isLt).Finite ∧
        numerical32 ((forwardWithCache config trunk x).output[k]'k.isLt) = 0 := by
  rcases hZero with ⟨hBH, hBO, _, _⟩
  have hDenom := rmsDenom64_finite_and_pos shape.inputPos shape.inputBound x
    (fun j => (hx j).1) config.rmsEps
  have hNorm : ∀ j : Fin shape.inputDim,
      ((rmsNorm x shape.inputPos config.rmsEps).get j).Finite ∧
        numerical32 ((rmsNorm x shape.inputPos config.rmsEps).get j) = 0 := fun j => by
    have hxj : (x.get j).Finite ∧ numerical32 (x.get j) = 0 := hx j
    have hG : (rmsNorm x shape.inputPos config.rmsEps).get j =
        Conversion.narrow ((Conversion.widen (x.get j)).div
          (rmsDenom64 x shape.inputPos config.rmsEps)) := by
      unfold rmsNorm; rw [vec_get_ofFn]; rfl
    rw [hG]
    have hDiv := b64_div_zero_l _ _ (Conversion.widen_finite _ hxj.1) hDenom.1
      (by rw [numerical_widen_exact _ hxj.1, hxj.2]) (ne_of_gt hDenom.2.2.1)
    exact narrow_zero_of_num64 _ hDiv.1 hDiv.2
  have hHid : ∀ i : Fin shape.hiddenDim,
      ((forwardWithCache config trunk x).hidden.get i).Finite ∧
        numerical32 ((forwardWithCache config trunk x).hidden.get i) = 0 := fun i => by
    have hG : (forwardWithCache config trunk x).hidden.get i =
        Portable.tanh (Conversion.narrow
          ((dot64 (trunk.wIn.get i) (rmsNorm x shape.inputPos config.rmsEps)).add
            (Conversion.widen CompactTrunk.zeroWeight.value))) := by
      unfold forwardWithCache; dsimp only
      rw [vec_get_ofFn, hBH, hAct]
      change Activation.apply Activation.tanh (Conversion.narrow
        ((dot64 (trunk.wIn.get i) (rmsNorm x shape.inputPos config.rmsEps)).add
          (Conversion.widen
            ((Vector.replicate shape.hiddenDim CompactTrunk.zeroWeight).get i).value))) = _
      rw [vec_get_replicate]; rfl
    rw [hG]
    have hD := dot64_zero_rhs (trunk.wIn.get i) _ hNorm
    have hA := b64_add_zero_l _ (Conversion.widen CompactTrunk.zeroWeight.value)
      hD.1 widenZeroWeight_fin hD.2 b32_zero_abs_le_4000
    have hN := narrow_zero_of_num64 _ hA.1 (hA.2.trans widenZeroWeight_num)
    rw [tanh_eq_zero_of_num32 _ hN.1 hN.2]
    exact ⟨binary32_zero_finite, binary32_zero_numerical⟩
  intro k
  have hG : (forwardWithCache config trunk x).output.get k =
      Conversion.narrow
        ((dot64 (trunk.wOut.get k) (forwardWithCache config trunk x).hidden).add
          (Conversion.widen CompactTrunk.zeroWeight.value)) := by
    unfold forwardWithCache; dsimp only
    rw [vec_get_ofFn, hBO]
    change Conversion.narrow
      ((dot64 (trunk.wOut.get k) (forwardWithCache config trunk x).hidden).add
        (Conversion.widen
          ((Vector.replicate shape.outputDim CompactTrunk.zeroWeight).get k).value)) = _
    rw [vec_get_replicate]; rfl
  change ((forwardWithCache config trunk x).output.get k).Finite ∧
    numerical32 ((forwardWithCache config trunk x).output.get k) = 0
  rw [hG]
  have hD := dot64_zero_rhs (trunk.wOut.get k) _ hHid
  have hA := b64_add_zero_l _ (Conversion.widen CompactTrunk.zeroWeight.value)
    hD.1 widenZeroWeight_fin hD.2 b32_zero_abs_le_4000
  exact narrow_zero_of_num64 _ hA.1 (hA.2.trans widenZeroWeight_num)

theorem encodeAndForward_zeroLatent_of_emptyObs {maxTokens maxScalars : Nat}
    (cfg : AgentConfig) (hAct : cfg.trunkCfg.activation = .tanh)
    (state : State cfg)
    (hDynFin : ∀ u : Fin cfg.rtuUnits,
      let dyn := UnitDynamics.compute (state.rtuParams.nuLog.get u) (state.rtuParams.thetaLog.get u)
      dyn.g.Finite ∧ dyn.phi.Finite ∧ dyn.gamma.Finite)
    (hRtu : RtuZeroHidden state.rtuState)
    (hZero : TrunkZeroBias state.trunk)
    (obs : StructuredObs maxTokens maxScalars) (hObs : obs = emptyObs maxTokens maxScalars) :
    let fwd := (encodeAndForwardCosted cfg state obs).val
    fwd.zLatent = Vector.replicate cfg.latentDim zeroLatent ∧
      fwd.controlFeats = zeroBiasFeatures cfg ∧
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
  have hRtuStep := rtu_linearStep_zero_of_zero state.rtuParams hDynFin state.rtuState hRtu _ hObsZ
  have hRtuFeats : ∀ j : Fin cfg.trunkShape.inputDim,
      (((encodeAndRtuCosted cfg state (emptyObs maxTokens maxScalars)).val.1).get j).Finite ∧
        numerical32
          (((encodeAndRtuCosted cfg state (emptyObs maxTokens maxScalars)).val.1).get j) = 0 :=
    fun j => by
    have hG := encodeAndRtu_feats_get cfg state (emptyObs maxTokens maxScalars) j
    rw [hG]; dsimp only
    split
    · rename_i hj
      exact hRtuStep.2.1 ⟨j.val, hj⟩
    · rename_i hj
      have hLt : j.val - cfg.rtuUnits < cfg.rtuUnits := by
        have h := j.isLt; change j.val < 2 * cfg.rtuUnits at h; omega
      exact hRtuStep.2.2 ⟨j.val - cfg.rtuUnits, hLt⟩
  have hOutZ := trunk_forwardWithCache_zero_of_zero cfg.trunkCfg hAct state.trunk hZero _ hRtuFeats
  have hZ : (encodeAndForwardCosted cfg state (emptyObs maxTokens maxScalars)).val.zLatent =
      Vector.replicate cfg.latentDim zeroLatent := by
    ext k hk
    have hG := encodeAndForward_zLatent_get cfg state (emptyObs maxTokens maxScalars) ⟨k, hk⟩
    change (encodeAndForwardCosted cfg state (emptyObs maxTokens maxScalars)).val.zLatent.get
        ⟨k, hk⟩ = (Vector.replicate cfg.latentDim zeroLatent)[k]'hk
    rw [hG, Vector.getElem_replicate hk]
    have hK :
        ((forwardWithCache cfg.trunkCfg state.trunk
          (encodeAndRtuCosted cfg state (emptyObs maxTokens maxScalars)).val.1).output.get
            ⟨k, hk⟩).Finite ∧
        numerical32 ((forwardWithCache cfg.trunkCfg state.trunk
          (encodeAndRtuCosted cfg state (emptyObs maxTokens maxScalars)).val.1).output.get
            ⟨k, hk⟩) = 0 := hOutZ ⟨k, hk⟩
    have hTk := tanh_eq_zero_of_num32 _ hK.1 hK.2
    exact (congrArg (Bounded32.project unitSigned) hTk).trans
      (by decide : Bounded32.project unitSigned Binary32.zero = zeroLatent)
  have hNextRtu : RtuZeroHidden
      (encodeAndForwardCosted cfg state (emptyObs maxTokens maxScalars)).val.nextRtuState := by
    rw [encodeAndForward_nextRtuState_eq, encodeAndRtu_nextRtuState_eq]
    exact hRtuStep.1
  refine ⟨hZ, ?_, hNextRtu⟩
  rw [encodeAndForward_controlFeats_eq, hZ]; rfl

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

private theorem real_tanh_upper_poly (u : ℝ) :
    ((13 / 5 : ℝ) * u + (1 - u)) * (1 - u / 2) ^ 2 - 1 =
      u * (6 / 10 - 27 / 20 * u + 2 / 5 * u ^ 2) := by
  ring

theorem realTanh_upper_ratio (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 4 / 10) :
    realTanh u ≤ (13 / 10 : ℝ) * u := by
  unfold realTanh
  have hPos : (0 : ℝ) < Real.exp u + Real.exp (-u) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hLo : 1 - u ≤ Real.exp (-u) := by
    rw [sub_eq_add_neg, add_comm]; exact Real.add_one_le_exp (-u)
  have hHalfLo : 1 - u / 2 ≤ Real.exp (-(u / 2)) := by
    rw [sub_eq_add_neg, add_comm]; exact Real.add_one_le_exp (-(u / 2))
  have hHalfPos : (0 : ℝ) < 1 - u / 2 :=
    lt_of_lt_of_le (by norm_num)
      (sub_le_sub_left (div_le_div_of_nonneg_right hu1 zero_le_two) 1)
  have hHalfUp : Real.exp (u / 2) ≤ 1 / (1 - u / 2) := by
    have hE : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [le_div_iff₀ hHalfPos]
    have hM := mul_le_mul_of_nonneg_left hHalfLo (le_of_lt (Real.exp_pos (u / 2)))
    rwa [hE] at hM
  have hUp : Real.exp u ≤ 1 / (1 - u / 2) ^ 2 := by
    have hEq : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
      rw [← Real.exp_add, add_halves]
    rw [hEq, show (1 : ℝ) / (1 - u / 2) ^ 2 = (1 / (1 - u / 2)) * (1 / (1 - u / 2)) by
        rw [div_mul_div_comm, one_mul, sq]]
    exact mul_le_mul hHalfUp hHalfUp (le_of_lt (Real.exp_pos _))
      (div_nonneg zero_le_one (le_of_lt hHalfPos))
  have hSum : (2 : ℝ) ≤ Real.exp u + Real.exp (-u) := by
    have h1 := add_le_add (Real.add_one_le_exp u) (Real.add_one_le_exp (-u))
    rwa [show u + 1 + (-u + 1) = (2 : ℝ) by ring] at h1
  have hNum : 1 / (1 - u / 2) ^ 2 - (1 - u) ≤ (13 / 5 : ℝ) * u := by
    rw [sub_le_iff_le_add, div_le_iff₀ (sq_pos_of_pos hHalfPos)]
    have hPoly : (0 : ℝ) ≤ u * (6 / 10 - 27 / 20 * u + 2 / 5 * u ^ 2) :=
      mul_nonneg hu0 (add_nonneg
        (sub_nonneg.mpr (le_trans (mul_le_mul_of_nonneg_left hu1 (by norm_num)) (by norm_num)))
        (mul_nonneg (by norm_num) (sq_nonneg u)))
    exact sub_nonneg.mp (real_tanh_upper_poly u ▸ hPoly)
  have hDiff : Real.exp u - Real.exp (-u) ≤ (13 / 5 : ℝ) * u :=
    le_trans (sub_le_sub hUp hLo) hNum
  rw [div_le_iff₀ hPos]
  have hM := mul_le_mul_of_nonneg_left hSum (mul_nonneg (show (0 : ℝ) ≤ 13 / 10 by norm_num) hu0)
  rw [show (13 / 10 : ℝ) * u * 2 = (13 / 5 : ℝ) * u by ring] at hM
  exact le_trans hDiff hM

private theorem exp_negOne_le_four_ninths : Real.exp (-(1 : ℝ)) ≤ 4 / 9 := by
  have hExpHalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have h := Real.add_one_le_exp (1 / 2 : ℝ); rwa [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h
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
    rwa [abs_of_nonneg (le_trans (r_div_nn 3 8) hT)]
  · rw [abs_of_neg hNeg] at hr
    have hT := hPos (-r) hr
    rw [realTanh_odd] at hT
    rw [abs_of_neg (neg_pos.mp (lt_of_lt_of_le (r_div_pos 3 8 rfl rfl) hT))]
    exact hT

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

theorem rmsNorm_singleToken_bounds {d : Nat} (hdPos : 0 < d) (hdLe : d ≤ 128)
    (eps : RmsEps32) (x : Vector Binary32 d)
    (hx : ∀ j : Fin d,
      (x[j]'j.isLt).Finite ∧ (1 / 16 : ℚ) ≤ |numerical32 (x[j]'j.isLt)| ∧
        |numerical32 (x[j]'j.isLt)| ≤ 4 / 5)
    (hRatio : ∀ j : Fin d,
      |numerical32 (x[j]'j.isLt)| ≤ (37 / 10 : ℚ) * |numerical32 (x.get ⟨0, hdPos⟩)|) :
    let xN := rmsNorm x hdPos eps
    (∀ j : Fin d, (xN[j]'j.isLt).Finite ∧ |numerical32 (xN[j]'j.isLt)| ≤ 15) ∧
    (1 / 40 : ℚ) ≤ |numerical32 (xN.get ⟨0, hdPos⟩)| ∧
    (∀ j : Fin d,
      |numerical32 (xN[j]'j.isLt)| ≤
        (38 / 10 : ℚ) * |numerical32 (xN.get ⟨0, hdPos⟩)|) := by
  have hdBound : d ≤ CompactTrunk.maxDim := Nat.le_trans hdLe (Nat.le_of_ble_eq_true rfl)
  have hDenom := rmsDenom64_finite_and_pos hdPos hdBound x (fun j => (hx j).1) eps
  have hSumB := rmsSumSq64_bounds hdLe x hx
  have hdPosQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hdPos
  have hSumNN : 0 ≤ numerical64 (rmsSumSq64 x) :=
    le_trans (mul_nonneg (le_of_lt hdPosQ) (q_div_nn 1 260)) hSumB.2.1
  have hDimEq : (Binary64.ofUInt64 d.toUInt64).Finite ∧
      numerical64 (Binary64.ofUInt64 d.toUInt64) = (d : ℚ) := by
    have hdEq : d.toUInt64.toNat = d := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat_of_lt'
        (Nat.lt_of_le_of_lt hdLe (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)))]
    have hdLt : d.toUInt64.toNat < 2 ^ 53 := by
      rw [hdEq]; exact Nat.lt_of_le_of_lt hdLe (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
    have hFin : (Binary64.ofUInt64 d.toUInt64).Finite := by
      unfold Binary64.Finite Binary64.magnitude
      rw [UInt64.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_left (ofUInt64_word_bound d.toUInt64 hdLt)
    exact ⟨hFin, by rw [numerical64_ofUInt64 d.toUInt64 hdLt, hdEq]⟩
  have hDivHi : numerical64 (rmsSumSq64 x) / (d : ℚ) ≤ 16 / 25 + 1 / 100000000 := by
    rw [div_le_iff₀ hdPosQ, mul_comm]; exact hSumB.2.2
  have hDivHi65 : (16 / 25 : ℚ) + 1 / 100000000 ≤ 65 / 100 :=
    q_div_add_div_le 16 25 1 100000000 65 100 rfl rfl rfl rfl
  have hMean := binary64_div_finite_error (rmsSumSq64 x) (Binary64.ofUInt64 d.toUInt64)
    hSumB.1 hDimEq.1 (by rw [hDimEq.2]; exact ne_of_gt hdPosQ) (by
      rw [hDimEq.2, abs_of_nonneg (div_nonneg hSumNN (le_of_lt hdPosQ))]
      exact le_trans (le_trans hDivHi hDivHi65) (q_div_le_nat 65 100 65536 rfl rfl))
  have hMeanE := hMean.2; rw [hDimEq.2] at hMeanE
  have hMeanHi : numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 d.toUInt64)) ≤ 7 / 10 :=
    le_trans (q_add_le_of_abs hMeanE)
      (le_trans (add_le_add (le_trans hDivHi hDivHi65) le_rfl)
        (q_div_add_div_le 65 100 1 34359738368 7 10 rfl rfl rfl rfl))
  have hMeanNN : 0 ≤ numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 d.toUInt64)) := by
    have hM := roundNearestEven_mono Format.binary64
      (show (0 : ℝ) ≤ (numerical64 (rmsSumSq64 x) : ℝ) /
          (numerical64 (Binary64.ofUInt64 d.toUInt64) : ℝ) by
        rw [← Rat.cast_div]; exact Rat.cast_nonneg.mpr (div_nonneg hSumNN
          (by rw [hDimEq.2]; exact le_of_lt hdPosQ)))
    rw [← binary64_div_roundNearestEven _ _ hSumB.1 hDimEq.1
      (by rw [hDimEq.2]; exact ne_of_gt hdPosQ) hMean.1, roundNearestEven_zero] at hM
    exact Rat.cast_nonneg.mp hM
  have hEpsHi : numerical32 eps.value ≤ 1 := by
    have h := (numerical32_order eps.value rmsEpsRange.upper eps.legal.1
      rmsEpsRange.upperFinite).mpr eps.legal.2.2
    simpa only [rmsEpsRange, binary32_one_numerical] using h
  have hEpsLo : 0 ≤ numerical32 eps.value :=
    le_trans rmsEpsRange_lower_nonneg
      ((numerical32_order rmsEpsRange.lower eps.value rmsEpsRange.lowerFinite eps.legal.1).mpr
        eps.legal.2.1)
  have hMeanEps17 : (7 / 10 : ℚ) + 1 = 17 / 10 := by
    rw [add_comm]; exact q_one_add_div 7 10 17 rfl rfl
  let rad := rmsMeanSqPlusEps64 x hdPos eps
  have hRadAdd := binary64_add_finite_error _ (Conversion.widen eps.value)
    hMean.1 (Conversion.widen_finite _ eps.legal.1) (by
      rw [numerical_widen_exact _ eps.legal.1, abs_of_nonneg (add_nonneg hMeanNN hEpsLo)]
      exact le_trans (add_le_add hMeanHi hEpsHi)
        (by rw [hMeanEps17]; exact q_div_le_nat 17 10 65536 rfl rfl))
  have hRadE := hRadAdd.2; rw [numerical_widen_exact _ eps.legal.1] at hRadE
  have hRadHi : numerical64 rad ≤ 17 / 10 + 1 / 100000 := by
    have h1 := q_add_le_of_abs hRadE
    change numerical64 ((rmsSumSq64 x).div _ |>.add (Conversion.widen eps.value)) ≤ _
    exact le_trans h1
      (le_trans (add_le_add (add_le_add hMeanHi hEpsHi) le_rfl) (by
        rw [hMeanEps17]
        exact add_le_add le_rfl (q_div_le_div 1 137438953472 1 100000 rfl rfl rfl)))
  have hRadNN : 0 ≤ numerical64 rad := by
    change 0 ≤ numerical64 ((rmsSumSq64 x).div _ |>.add (Conversion.widen eps.value))
    have hM := roundNearestEven_mono Format.binary64 (show (0 : ℝ) ≤
      (numerical64 ((rmsSumSq64 x).div _) : ℝ) +
        (numerical64 (Conversion.widen eps.value) : ℝ) by
        rw [numerical_widen_exact _ eps.legal.1, ← Rat.cast_add]
        exact Rat.cast_nonneg.mpr (add_nonneg hMeanNN hEpsLo))
    rw [← binary64_add_roundNearestEven _ _ hMean.1 (Conversion.widen_finite _ eps.legal.1)
      hRadAdd.1, roundNearestEven_zero] at hM
    exact Rat.cast_nonneg.mp hM
  have hRadLo : (1 / 270 : ℚ) ≤ numerical64 rad := by
    have hDivLo : (1 / 260 : ℚ) ≤ numerical64 (rmsSumSq64 x) / (d : ℚ) := by
      rw [le_div_iff₀ hdPosQ, mul_comm]; exact hSumB.2.1
    have hML : (1 / 265 : ℚ) ≤
        numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 d.toUInt64)) :=
      le_trans (q_div_sub_div_ge 1 260 1 34359738368 1 265 rfl rfl rfl rfl)
        (le_trans (sub_le_sub_right hDivLo _) (q_sub_le_of_abs hMeanE))
    have h1 := q_sub_le_of_abs hRadE
    change (1 / 270 : ℚ) ≤
      numerical64 ((rmsSumSq64 x).div _ |>.add (Conversion.widen eps.value))
    exact le_trans (q_div_sub_div_ge 1 265 1 137438953472 1 270 rfl rfl rfl rfl)
      (le_trans (sub_le_sub_right (by
        have h := add_le_add hML hEpsLo; rw [add_zero] at h; exact h) _) h1)
  have hRadHiLe2 : (17 / 10 : ℚ) + 1 / 100000 ≤ 2 :=
    q_div_add_div_le_nat 17 10 1 100000 2 rfl rfl rfl
  have hSmall : rad.less rmsScaleThreshold64 = true := by
    rw [numerical64_less rad rmsScaleThreshold64 hRadAdd.1 rmsScaleThreshold64_fin,
      decide_eq_true_eq]
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_trans hRadHi hRadHiLe2) (q_nat_lt 2 100 rfl))
      rmsScaleThreshold64_ge_100
  have hDenomEq :
      rmsDenom64 x hdPos eps = Conversion.widen (Portable.sqrt (Conversion.narrow rad)) := by
    unfold rmsDenom64 rmsDenomOfRad64; rw [hSmall]; rfl
  have hNRad := narrow_error_of_abs_le rad hRadAdd.1
    (by rw [abs_of_nonneg hRadNN]; exact le_trans (le_trans hRadHi hRadHiLe2) (q_nat_le 2 16 rfl))
  have hNRadLo : (15 / 4096 : ℚ) ≤ numerical32 (Conversion.narrow rad) :=
    le_trans (q_div_sub_div_ge 1 270 1 1048576 15 4096 rfl rfl rfl rfl)
      (le_trans (sub_le_sub_right hRadLo _) (q_sub_le_of_abs hNRad.2))
  have hNRadHi : numerical32 (Conversion.narrow rad) ≤ 7 / 4 :=
    le_trans (q_add_le_of_abs hNRad.2)
      (le_trans (add_le_add hRadHi le_rfl)
        (by
          rw [add_assoc]
          exact le_trans
            (add_le_add le_rfl (q_div_add_div_le 1 100000 1 1048576 2 100000 rfl rfl rfl rfl))
            (q_div_add_div_le 17 10 2 100000 7 4 rfl rfl rfl rfl)))
  have hNRadNN : 0 ≤ numerical32 (Conversion.narrow rad) := le_trans (q_div_nn 15 4096) hNRadLo
  have hSqF := sqrt_finite (Conversion.narrow rad) hNRad.1 hNRadNN
  have hSqLo : (1 / 17 : ℚ) ≤ numerical32 (Portable.sqrt (Conversion.narrow rad)) :=
    le_trans b32_sqrt_15_4096_ge
      (sqrt_mono ⟨0x3b700000⟩ (Conversion.narrow rad) b32_15_4096_fin hNRad.1
        (by rw [b32_15_4096_num]; exact q_div_nn 15 4096) (by rw [b32_15_4096_num]; exact hNRadLo))
  have hSqHi : numerical32 (Portable.sqrt (Conversion.narrow rad)) ≤ 7 / 5 :=
    le_trans
      (sqrt_mono (Conversion.narrow rad) ⟨0x3fe00000⟩ hNRad.1 b32_74_fin hNRadNN
        (by rw [b32_74_num]; exact hNRadHi))
      b32_sqrt_74_le
  have hDenLo : (1 / 17 : ℚ) ≤ numerical64 (rmsDenom64 x hdPos eps) := by
    rw [hDenomEq, numerical_widen_exact _ hSqF]; exact hSqLo
  have hDenHi : numerical64 (rmsDenom64 x hdPos eps) ≤ 7 / 5 := by
    rw [hDenomEq, numerical_widen_exact _ hSqF]; exact hSqHi
  exact rmsNorm_from_denom_bounds hdPos eps x (rmsDenom64 x hdPos eps) rfl
    hDenom.1 hDenLo hDenHi hx hRatio

theorem portableTanh_abs_ge_of_ge {x : Binary32} (hx : x.Finite) {c : ℚ}
    (hc0 : 0 ≤ c) (hGe : c ≤ |numerical32 x|) :
    c / (1 + c) - 1 / 1000000 ≤ |numerical32 (Portable.tanh x)| := by
  have hT := tanh_error x hx
  have hReal : (c : ℝ) / (1 + (c : ℝ)) ≤ |realTanh (numerical32 x : ℝ)| := by
    rw [realTanh_abs_eq]
    have hGeR : (c : ℝ) ≤ |(numerical32 x : ℝ)| := by
      rw [← Rat.cast_abs]; exact Rat.cast_le.mpr hGe
    have hL := realTanh_lower_ratio |(numerical32 x : ℝ)| (abs_nonneg _)
    have hMono : (c : ℝ) / (1 + (c : ℝ)) ≤
        |(numerical32 x : ℝ)| / (1 + |(numerical32 x : ℝ)|) := by
      have hc0R : (0 : ℝ) ≤ (c : ℝ) := Rat.cast_nonneg.mpr hc0
      rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one hc0R)
        (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)),
        mul_add, mul_one, mul_add, mul_one, mul_comm (c : ℝ)]
      exact add_le_add hGeR le_rfl
    exact le_trans hMono hL
  have hUlp : ulp Format.binary32 (realTanh (numerical32 x : ℝ)) ≤ (2 : ℝ) ^ (-23 : Int) := by
    rw [← ulp_abs]
    have hB : |realTanh (numerical32 x : ℝ)| ≤ 1 := by
      rw [abs_le]
      have hE : (0 : ℝ) < Real.exp (numerical32 x : ℝ) := Real.exp_pos _
      have hEN : (0 : ℝ) < Real.exp (-(numerical32 x : ℝ)) := Real.exp_pos _
      have hSumPos :
          (0 : ℝ) < Real.exp (numerical32 x : ℝ) + Real.exp (-(numerical32 x : ℝ)) :=
        add_pos hE hEN
      unfold realTanh; constructor
      · rw [le_div_iff₀ hSumPos, neg_one_mul, neg_add, sub_eq_add_neg]
        exact add_le_add (le_trans (neg_nonpos.mpr hE.le) hE.le) le_rfl
      · rw [div_le_iff₀ hSumPos, one_mul, sub_eq_add_neg]
        exact add_le_add le_rfl (le_trans (neg_nonpos.mpr hEN.le) hEN.le)
    have hz := ulp_zpow Format.binary32 0
    rw [zpow_zero] at hz
    exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) hB) (le_of_eq hz)
  have hTri := abs_sub_abs_le_abs_sub (realTanh (numerical32 x : ℝ))
    (numerical32 (Portable.tanh x) : ℝ)
  rw [abs_sub_comm] at hTri
  have hErrLe : |(numerical32 (Portable.tanh x) : ℝ) - realTanh (numerical32 x : ℝ)| ≤
      1 / 1000000 :=
    le_trans hT.2.2.2.1 (le_trans (mul_le_mul_of_nonneg_left hUlp tanh_err_coeff_nn) tanh_err_const)
  have hR : ((c / (1 + c) - 1 / 1000000 : ℚ) : ℝ) ≤
      ((|numerical32 (Portable.tanh x)| : ℚ) : ℝ) := by
    rw [Rat.cast_sub, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat, Rat.cast_abs]
    exact sub_le_iff_le_add'.mpr (le_trans hReal (sub_le_iff_le_add.mp (le_trans hTri hErrLe)))
  exact Rat.cast_le.mp hR

theorem initial_trunk_hidden_all_bounded (cfg : AgentConfig)
    (hAct : cfg.trunkCfg.activation = .tanh) (seed : UInt64)
    (x xN : Vector Binary32 cfg.trunkShape.inputDim)
    (hxNEq : rmsNorm x cfg.trunkShape.inputPos cfg.trunkCfg.rmsEps = xN)
    (hNorm : ∀ j : Fin cfg.trunkShape.inputDim,
      (xN[j]'j.isLt).Finite ∧ |numerical32 (xN[j]'j.isLt)| ≤ 15) :
    ∀ i : Fin cfg.trunkShape.hiddenDim,
      ((forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden[i]'i.isLt).Finite ∧
      |numerical32
        ((forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden[i]'i.isLt)| ≤
        1 := fun i => by
  have hBi0 : (State.initial cfg seed).trunk.bHidden.get i = CompactTrunk.zeroWeight := by
    rw [(State.initial_trunkZeroBias cfg seed).1, vec_get_replicate]
  have hEq : (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden.get i =
      Portable.tanh (Conversion.narrow
        ((dot64 ((State.initial cfg seed).trunk.wIn.get i) xN).add
          (Conversion.widen CompactTrunk.zeroWeight.value))) := by
    unfold forwardWithCache; dsimp only
    rw [vec_get_ofFn, hAct, hxNEq]
    change Activation.apply Activation.tanh (Conversion.narrow
      ((dot64 ((State.initial cfg seed).trunk.wIn.get i) xN).add
        (Conversion.widen ((State.initial cfg seed).trunk.bHidden.get i).value))) = _
    rw [hBi0]; rfl
  have hPreFin : (Conversion.narrow ((dot64 ((State.initial cfg seed).trunk.wIn.get i) xN).add
      (Conversion.widen CompactTrunk.zeroWeight.value))).Finite := by
    have hInLe : cfg.trunkShape.inputDim ≤ 128 := cfg.rtuFeatureDimBound
    have hDotF := dot64_bounded_of_le hInLe
      ((State.initial cfg seed).trunk.wIn.get i) xN (fun j => by
        obtain ⟨w, hw⟩ := State.initial_trunk_wIn_entry cfg seed i j
        have hw' : ((State.initial cfg seed).trunk.wIn.get i).get j =
            if (i.val == j.val) = true then v2DiagTrunkWeight w else v2OffDiagInWeight w := hw
        change |numerical32 (((State.initial cfg seed).trunk.wIn.get i).get j).value| ≤ 1
        rw [hw']; split
        · exact le_of_eq (v2DiagTrunkWeight_abs w)
        · exact le_trans (v2OffDiagInWeight_abs w) (q_div_le_nat 1 1024 1 rfl rfl)) hNorm
    have hA := b64_add_zero_r (dot64 ((State.initial cfg seed).trunk.wIn.get i) xN)
      (Conversion.widen CompactTrunk.zeroWeight.value) hDotF.1
      widenZeroWeight_fin widenZeroWeight_num (le_trans hDotF.2 (q_nat_le 3000 4000 rfl))
    exact narrow_finite_of_abs_lt _ hA.1 (by
      rw [← Rat.cast_abs, hA.2]
      exact lt_of_le_of_lt (Rat.cast_le.mpr hDotF.2) narrow_lim_3000)
  change ((forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden.get i).Finite ∧
    |numerical32
      ((forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden.get i)| ≤ 1
  rw [hEq]
  exact ⟨tanh_finite _ hPreFin, abs_le.mpr (tanh_bounds _ hPreFin)⟩

private theorem q_hid0_hi_const :
    (15 : ℚ) + 127 * ((1 / 1024 : ℚ) * ((38 / 10 : ℚ) * 15)) + 1 / 1000000 ≤ 30 := by
  norm_num

private theorem q_hid0_lo_const :
    (1 / 78 : ℚ) ≤ (1 - 127 * (1 / 1024 : ℚ) * (38 / 10)) * (1 / 40) - 1 / 1000000 := by
  norm_num

private theorem q_hid0_coeff_nn : (0 : ℚ) ≤ 1 - 127 * (1 / 1024 : ℚ) * (38 / 10) := by
  norm_num

theorem initial_trunk_hidden0_lower (cfg : AgentConfig)
    (hAct : cfg.trunkCfg.activation = .tanh) (seed : UInt64)
    (x xN : Vector Binary32 cfg.trunkShape.inputDim)
    (hxNEq : rmsNorm x cfg.trunkShape.inputPos cfg.trunkCfg.rmsEps = xN)
    (hNorm : (∀ j : Fin cfg.trunkShape.inputDim,
        (xN[j]'j.isLt).Finite ∧ |numerical32 (xN[j]'j.isLt)| ≤ 15) ∧
      (1 / 40 : ℚ) ≤ |numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩)| ∧
      (∀ j : Fin cfg.trunkShape.inputDim,
        |numerical32 (xN[j]'j.isLt)| ≤
          (38 / 10 : ℚ) * |numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩)|)) :
    (1 / 82 : ℚ) ≤
      |numerical32 ((forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden.get
        ⟨0, cfg.trunkShape.hiddenPos⟩)| := by
  let in0 : Fin cfg.trunkShape.inputDim := ⟨0, cfg.trunkShape.inputPos⟩
  let hid0 : Fin cfg.trunkShape.hiddenDim := ⟨0, cfg.trunkShape.hiddenPos⟩
  let wRow := (State.initial cfg seed).trunk.wIn.get hid0
  have hWIn0 : |numerical32 (wRow.get in0).value| = 1 := by
    obtain ⟨w, hw⟩ := State.initial_trunk_wIn_entry cfg seed hid0 in0
    have hw' : wRow.get in0 =
        if (hid0.val == in0.val) = true then v2DiagTrunkWeight w else v2OffDiagInWeight w := hw
    have hEqV : (hid0.val == in0.val) = true := rfl
    rw [hw', ite_eq_left hEqV]; exact v2DiagTrunkWeight_abs w
  have hWInOff : ∀ j : Fin cfg.trunkShape.inputDim, j ≠ in0 →
      |numerical32 (wRow.get j).value| ≤ 1 / 1024 := fun j hNe => by
    obtain ⟨w, hw⟩ := State.initial_trunk_wIn_entry cfg seed hid0 j
    have hw' : wRow.get j =
        if (hid0.val == j.val) = true then v2DiagTrunkWeight w else v2OffDiagInWeight w := hw
    have hNeV : (hid0.val == j.val) = false :=
      beq_eq_false_iff_ne.mpr (fun h => hNe (Fin.ext h.symm))
    rw [hw', ite_eq_right (by rw [hNeV]; exact Bool.false_ne_true)]; exact v2OffDiagInWeight_abs w
  have hInLe : cfg.trunkShape.inputDim ≤ 128 := cfg.rtuFeatureDimBound
  have hDotIn := dot64_diag_dom_row0 cfg.trunkShape.inputPos hInLe
    wRow xN (1 / 1024) 15
    ((1 / 1024 : ℚ) * ((38 / 10 : ℚ) * |numerical32 (xN.get in0)|))
    (q_nat_le 15 20 rfl) (q_div_le_nat 1 1024 1 rfl rfl) hWIn0 hWInOff hNorm.1 (fun j hNe =>
      mul_le_mul (hWInOff j hNe) (hNorm.2.2 j) (abs_nonneg _) (q_div_nn 1 1024))
  have hB0 : (State.initial cfg seed).trunk.bHidden.get hid0 = CompactTrunk.zeroWeight := by
    rw [(State.initial_trunkZeroBias cfg seed).1, vec_get_replicate]
  have hdQ : ((cfg.trunkShape.inputDim - 1 : Nat) : ℚ) ≤ 127 :=
    Nat.cast_le.mpr (Nat.sub_le_of_le_add hInLe)
  have hx0Le : |numerical32 (xN.get in0)| ≤ 15 := (hNorm.1 in0).2
  have hx0Ge : (1 / 40 : ℚ) ≤ |numerical32 (xN.get in0)| := hNorm.2.1
  have hTermNN : (0 : ℚ) ≤ (1 / 1024 : ℚ) * ((38 / 10 : ℚ) * |numerical32 (xN.get in0)|) :=
    mul_nonneg (q_div_nn 1 1024) (mul_nonneg (q_div_nn 38 10) (abs_nonneg _))
  have hDotHi : |numerical64 (dot64 wRow xN)| ≤ 30 := by
    have hR := mul_le_mul hdQ
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hx0Le (q_div_nn 38 10))
        (q_div_nn 1 1024))
      hTermNN (Nat.cast_nonneg 127)
    exact le_trans hDotIn.2.2 (le_trans (add_le_add (add_le_add hx0Le hR) le_rfl) q_hid0_hi_const)
  have hDotLo : (1 / 78 : ℚ) ≤ |numerical64 (dot64 wRow xN)| := by
    have hR := mul_le_mul_of_nonneg_right hdQ hTermNN
    have hEq : |numerical32 (xN.get in0)| -
        127 * ((1 / 1024 : ℚ) * ((38 / 10 : ℚ) * |numerical32 (xN.get in0)|)) =
        (1 - 127 * (1 / 1024 : ℚ) * (38 / 10)) * |numerical32 (xN.get in0)| := by
      rw [sub_mul, one_mul, mul_assoc, mul_assoc]
    have h1 := le_trans (sub_le_sub_right (sub_le_sub_left hR _) _) hDotIn.2.1
    rw [hEq] at h1
    exact le_trans q_hid0_lo_const
      (le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hx0Ge q_hid0_coeff_nn) _) h1)
  have hAdd := b64_add_zero_r (dot64 wRow xN)
    (Conversion.widen CompactTrunk.zeroWeight.value) hDotIn.1
    widenZeroWeight_fin widenZeroWeight_num (le_trans hDotHi (q_nat_le 30 4000 rfl))
  have hN := narrow_error_of_abs_le_30 _ hAdd.1 (by rw [hAdd.2]; exact hDotHi)
  have hPreLo : (1 / 80 : ℚ) ≤ |numerical32 (Conversion.narrow
      ((dot64 wRow xN).add (Conversion.widen CompactTrunk.zeroWeight.value)))| := by
    have h1 := q_abs_ge_of_sub hN.2 (show (1 / 78 : ℚ) ≤ _ by rw [hAdd.2]; exact hDotLo)
    exact le_trans (q_div_sub_div_ge 1 78 1 500000 1 80 rfl rfl rfl rfl) h1
  have hEq : (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden.get hid0 =
      Portable.tanh (Conversion.narrow ((dot64 wRow xN).add
        (Conversion.widen CompactTrunk.zeroWeight.value))) := by
    unfold forwardWithCache; dsimp only
    rw [vec_get_ofFn, hAct, hxNEq]
    change Activation.apply Activation.tanh (Conversion.narrow ((dot64 wRow xN).add
      (Conversion.widen ((State.initial cfg seed).trunk.bHidden.get hid0).value))) = _
    rw [hB0]; rfl
  rw [hEq]
  have hTanhLo : (1 / 82 : ℚ) ≤ (1 / 80 : ℚ) / (1 + 1 / 80) - 1 / 1000000 := by
    rw [show (1 : ℚ) + 1 / 80 = 81 / 80 from q_one_add_div 1 80 81 rfl rfl,
      div_div_div_cancel_right₀ (show (80 : ℚ) ≠ 0 from (q_pos 80 rfl).ne')]
    exact q_div_sub_div_ge 1 81 1 1000000 1 82 rfl rfl rfl rfl
  exact le_trans hTanhLo (portableTanh_abs_ge_of_ge hN.1 (q_div_nn 1 80) hPreLo)

theorem initial_trunk_output0_lower (cfg : AgentConfig) (seed : UInt64)
    (x : Vector Binary32 cfg.trunkShape.inputDim)
    (hidden : Vector Binary32 cfg.trunkShape.hiddenDim)
    (hHidEq : (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden = hidden)
    (hHid0 : (1 / 82 : ℚ) ≤ |numerical32 (hidden.get ⟨0, cfg.trunkShape.hiddenPos⟩)|)
    (hHidB : ∀ i : Fin cfg.trunkShape.hiddenDim,
      (hidden[i]'i.isLt).Finite ∧ |numerical32 (hidden[i]'i.isLt)| ≤ 1) :
    ((forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).output.get
      ⟨0, cfg.trunkShape.outputPos⟩).Finite ∧
      (1 / 250 : ℚ) ≤
        |numerical32 ((forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).output.get
          ⟨0, cfg.trunkShape.outputPos⟩)| := by
  let hid0 : Fin cfg.trunkShape.hiddenDim := ⟨0, cfg.trunkShape.hiddenPos⟩
  let out0 : Fin cfg.trunkShape.outputDim := ⟨0, cfg.trunkShape.outputPos⟩
  let wRow := (State.initial cfg seed).trunk.wOut.get out0
  have hWOut0 : |numerical32 (wRow.get hid0).value| = 1 := by
    obtain ⟨w, hw⟩ := State.initial_trunk_wOut_entry cfg seed out0 hid0
    have hw' : wRow.get hid0 =
        if (out0.val == hid0.val) = true then v2DiagTrunkWeight w else v2OffDiagOutWeight w := hw
    have hEqV : (out0.val == hid0.val) = true := rfl
    rw [hw', ite_eq_left hEqV]; exact v2DiagTrunkWeight_abs w
  have hWOutOff : ∀ i : Fin cfg.trunkShape.hiddenDim, i ≠ hid0 →
      |numerical32 (wRow.get i).value| ≤ 1 / 8192 := fun i hNe => by
    obtain ⟨w, hw⟩ := State.initial_trunk_wOut_entry cfg seed out0 i
    have hw' : wRow.get i =
        if (out0.val == i.val) = true then v2DiagTrunkWeight w else v2OffDiagOutWeight w := hw
    have hNeV : (out0.val == i.val) = false :=
      beq_eq_false_iff_ne.mpr (fun h => hNe (Fin.ext h.symm))
    rw [hw', ite_eq_right (by rw [hNeV]; exact Bool.false_ne_true)]; exact v2OffDiagOutWeight_abs w
  have hHidLe64 : cfg.trunkShape.hiddenDim ≤ 64 := cfg.trunkHiddenBound
  have hDotOut := dot64_diag_dom_row0 cfg.trunkShape.hiddenPos
    (Nat.le_trans hHidLe64 (Nat.le_of_ble_eq_true rfl))
    wRow hidden (1 / 8192) 1 (1 / 8192)
    (q_nat_le 1 20 rfl) (q_div_le_nat 1 8192 1 rfl rfl) hWOut0 hWOutOff hHidB (fun i hNe =>
      le_trans (mul_le_mul (hWOutOff i hNe) (hHidB i).2 (abs_nonneg _) (q_div_nn 1 8192))
        (by rw [mul_one]))
  have hB0 : (State.initial cfg seed).trunk.bOut.get out0 = CompactTrunk.zeroWeight := by
    rw [(State.initial_trunkZeroBias cfg seed).2.1, vec_get_replicate]
  have hEq : (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).output.get out0 =
      Conversion.narrow ((dot64 wRow hidden).add
        (Conversion.widen CompactTrunk.zeroWeight.value)) := by
    unfold forwardWithCache; dsimp only
    rw [vec_get_ofFn]
    change Conversion.narrow ((dot64 wRow
      (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden).add
      (Conversion.widen ((State.initial cfg seed).trunk.bOut.get out0).value)) = _
    rw [hHidEq, hB0]
  rw [hEq]
  have hdQ : ((cfg.trunkShape.hiddenDim - 1 : Nat) : ℚ) ≤ 63 :=
    Nat.cast_le.mpr (Nat.sub_le_of_le_add hHidLe64)
  have h1 : ((cfg.trunkShape.hiddenDim - 1 : Nat) : ℚ) * (1 / 8192) ≤ 63 * (1 / 8192) :=
    mul_le_mul_of_nonneg_right hdQ (q_div_nn 1 8192)
  have hLo64 : (1 / 240 : ℚ) ≤ |numerical64 (dot64 wRow hidden)| := by
    have hC1 : (1 / 230 : ℚ) ≤ 1 / 82 - 63 * (1 / 8192) := by
      rw [mul_one_div]
      exact q_div_sub_div_ge 1 82 63 8192 1 230 rfl rfl rfl rfl
    have hC2 : (1 / 240 : ℚ) ≤ 1 / 230 - 1 / 1000000 :=
      q_div_sub_div_ge 1 230 1 1000000 1 240 rfl rfl rfl rfl
    exact le_trans hC2
      (le_trans (sub_le_sub_right (le_trans hC1 (sub_le_sub hHid0 h1)) _) hDotOut.2.1)
  have hH0 : |numerical32 (hidden.get hid0)| ≤ 1 := (hHidB hid0).2
  have hHi64 : |numerical64 (dot64 wRow hidden)| ≤ 2 := by
    have hC : (1 : ℚ) + 63 * (1 / 8192) + 1 / 1000000 ≤ 2 := by
      rw [mul_one_div, add_assoc]
      have hSub : (63 / 8192 : ℚ) + 1 / 1000000 ≤ 1 :=
        q_div_add_div_le_nat 63 8192 1 1000000 1 rfl rfl rfl
      have h2 := add_le_add (le_refl (1 : ℚ)) hSub
      rwa [one_add_one_eq_two] at h2
    exact le_trans hDotOut.2.2 (le_trans (add_le_add (add_le_add hH0 h1) le_rfl) hC)
  have hAdd := b64_add_zero_r (dot64 wRow hidden)
    (Conversion.widen CompactTrunk.zeroWeight.value) hDotOut.1
    widenZeroWeight_fin widenZeroWeight_num (le_trans hHi64 (q_nat_le 2 4000 rfl))
  have hN := narrow_error_of_abs_le _ hAdd.1
    (by rw [hAdd.2]; exact le_trans hHi64 (q_nat_le 2 16 rfl))
  have hLo32 := q_abs_ge_of_sub hN.2 (show (1 / 240 : ℚ) ≤ _ by rw [hAdd.2]; exact hLo64)
  exact ⟨hN.1, le_trans (q_div_sub_div_ge 1 240 1 1048576 1 250 rfl rfl rfl rfl) hLo32⟩

theorem initial_trunk_forward_sensitive (cfg : AgentConfig)
    (hAct : cfg.trunkCfg.activation = .tanh) (seed : UInt64)
    (x : Vector Binary32 cfg.trunkShape.inputDim)
    (hx : ∀ j : Fin cfg.trunkShape.inputDim,
      (x[j]'j.isLt).Finite ∧ (1 / 16 : ℚ) ≤ |numerical32 (x[j]'j.isLt)| ∧
        |numerical32 (x[j]'j.isLt)| ≤ 4 / 5)
    (hRatio : ∀ j : Fin cfg.trunkShape.inputDim,
      |numerical32 (x[j]'j.isLt)| ≤
        (37 / 10 : ℚ) * |numerical32 (x.get ⟨0, cfg.trunkShape.inputPos⟩)|) :
    let out0 := (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).output.get
      ⟨0, cfg.trunkShape.outputPos⟩
    (1 / 256 : ℚ) ≤
      |numerical32 (Bounded32.project unitSigned (Portable.tanh out0)).value| := by
  have hNorm := rmsNorm_singleToken_bounds cfg.trunkShape.inputPos cfg.rtuFeatureDimBound
    cfg.trunkCfg.rmsEps x hx hRatio
  have hHid0 := initial_trunk_hidden0_lower cfg hAct seed x _ rfl hNorm
  have hHidB := initial_trunk_hidden_all_bounded cfg hAct seed x _ rfl hNorm.1
  have hOut0 := initial_trunk_output0_lower cfg seed x _ rfl hHid0 hHidB
  let out0 := (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).output.get
    ⟨0, cfg.trunkShape.outputPos⟩
  have hTF := tanh_finite out0 hOut0.1
  have hTB := tanh_bounds out0 hOut0.1
  have hCont : unitSigned.Contains (Portable.tanh out0) :=
    unitSigned_contains_of_bounds (Portable.tanh out0) hTF hTB.1 hTB.2
  dsimp only
  change (1 / 256 : ℚ) ≤ |numerical32 (unitSigned.saturate (Portable.tanh out0))|
  rw [unitSigned.saturate_identity _ hCont]
  have hC : (1 / 256 : ℚ) ≤ (1 / 250 : ℚ) / (1 + 1 / 250) - 1 / 1000000 := by
    rw [show (1 : ℚ) + 1 / 250 = 251 / 250 from q_one_add_div 1 250 251 rfl rfl,
      div_div_div_cancel_right₀ (show (250 : ℚ) ≠ 0 from (q_pos 250 rfl).ne')]
    exact q_div_sub_div_ge 1 251 1 1000000 1 256 rfl rfl rfl rfl
  exact le_trans hC (portableTanh_abs_ge_of_ge hOut0.1 (q_div_nn 1 250) hOut0.2)

end AcornVerif.V2.AgentV2SensitivityTrunk
