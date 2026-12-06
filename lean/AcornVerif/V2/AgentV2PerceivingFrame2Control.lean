module

public import AcornVerif.PortableExpError
public import AcornVerif.V2.AgentV2Frame2
public import AcornVerif.V2.AgentV2SensitivityFloat

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Control

open Acorn Acorn.Poly Acorn.Wire
open Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentDivision AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2Frame2
open AcornVerif.V2.AgentV2SensitivityFloat
open Float.Model (Format UnpackedFloat)

theorem q_abs_le_of_sub {x y c e : ℚ} (hSub : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e :=
  le_trans (sub_le_iff_le_add'.mp (le_trans (abs_sub_abs_le_abs_sub x y) hSub))
    (add_le_add hy le_rfl)

theorem b32_sub_finite_of_abs_le (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x - numerical32 y| ≤ 64) : (x.sub y).Finite := by
  have hOp := model_sub_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) 6
    (le_trans hB (by norm_num))
  have hErr : |unpackedValue (UnpackedFloat.sub Format.binary32 (decoded32 x) (decoded32 y)) -
      (numerical32 x - numerical32 y)| ≤ 1 / 65536 := by
    have h2 := hOp.2
    change |unpackedValue (UnpackedFloat.sub Format.binary32 (decoded32 x) (decoded32 y)) -
      (numerical32 x - numerical32 y)| ≤ _ at h2
    exact le_trans h2 (by norm_num [Format.mantissaBits, Format.minExponent])
  exact (op32_finite_and_val_of_dyadic (UnpackedFloat.sub Format.binary32) x y (x.sub y) hx hy _ hB
    ⟨hOp.1, le_trans hErr (by norm_num)⟩ rfl).1

theorem b32_mul_finite_of_abs_le_4096 (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x * numerical32 y| ≤ 4096) : (x.mul y).Finite := by
  have hOp := model_mul_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) 12
    (le_trans hB (by norm_num))
  have hErr : |unpackedValue (UnpackedFloat.mul Format.binary32 (decoded32 x) (decoded32 y)) -
      numerical32 x * numerical32 y| ≤ 1 := by
    have h2 := hOp.2
    change |unpackedValue (UnpackedFloat.mul Format.binary32 (decoded32 x) (decoded32 y)) -
      numerical32 x * numerical32 y| ≤ _ at h2
    exact le_trans h2 (by norm_num [Format.mantissaBits, Format.minExponent])
  have hFits : ModelFits Format.binary32
      (UnpackedFloat.mul Format.binary32 (decoded32 x) (decoded32 y)) :=
    model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hOp.1) 13 (by decide)
      (le_trans (q_abs_le_of_sub hErr hB) (by norm_num))
  have hDec : UnpackedFloat.unpack Format.binary32 (UnpackedFloat.pack Format.binary32
      (UnpackedFloat.mul Format.binary32 (Float32.Model.ofBits x.bits).unpack
        (Float32.Model.ofBits y.bits).unpack)) =
      UnpackedFloat.mul Format.binary32 (decoded32 x) (decoded32 y) := by
    rw [model_ofBits32_decoded x hx, model_ofBits32_decoded y hy]
    exact model_unpack_pack_normalized _ _ hOp.1 hFits
  exact (model_decoded32_finite (x.mul y)).mp (by
    change (UnpackedFloat.unpack Format.binary32 (UnpackedFloat.pack Format.binary32
      (UnpackedFloat.mul Format.binary32 (Float32.Model.ofBits x.bits).unpack
        (Float32.Model.ofBits y.bits).unpack))).isFinite = true
    rw [hDec]; exact model_normalized_finite _ _ hOp.1)

theorem b32_div_finite_error_64 (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hyNe : numerical32 y ≠ 0) (hB : |numerical32 x / numerical32 y| ≤ 64) :
    (x.div y).Finite ∧ |numerical32 (x.div y) - numerical32 x / numerical32 y| ≤ 1 / 10000 := by
  have hOp := model_div_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) hyNe 6
    (le_trans hB (by norm_num))
  have hErr : |unpackedValue (UnpackedFloat.div Format.binary32 (decoded32 x) (decoded32 y)) -
      numerical32 x / numerical32 y| ≤ 1 / 65536 := by
    have h2 := hOp.2
    change |unpackedValue (UnpackedFloat.div Format.binary32 (decoded32 x) (decoded32 y)) -
      numerical32 x / numerical32 y| ≤ _ at h2
    exact le_trans h2 (by norm_num [Format.mantissaBits, Format.minExponent])
  have hRes := op32_finite_and_val_of_dyadic (UnpackedFloat.div Format.binary32) x y (x.div y)
    hx hy (numerical32 x / numerical32 y) hB ⟨hOp.1, le_trans hErr (by norm_num)⟩ rfl
  exact ⟨hRes.1, by rw [hRes.2]; exact le_trans hErr (by norm_num)⟩

theorem b32_div_finite_error_128 (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hyNe : numerical32 y ≠ 0) (hB : |numerical32 x / numerical32 y| ≤ 128) :
    (x.div y).Finite ∧ |numerical32 (x.div y) - numerical32 x / numerical32 y| ≤ 1 / 1000 := by
  have hOp := model_div_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) hyNe 7
    (le_trans hB (by norm_num))
  have hErr : |unpackedValue (UnpackedFloat.div Format.binary32 (decoded32 x) (decoded32 y)) -
      numerical32 x / numerical32 y| ≤ 1 / 32768 := by
    have h2 := hOp.2
    change |unpackedValue (UnpackedFloat.div Format.binary32 (decoded32 x) (decoded32 y)) -
      numerical32 x / numerical32 y| ≤ _ at h2
    exact le_trans h2 (by norm_num [Format.mantissaBits, Format.minExponent])
  have hFits : ModelFits Format.binary32
      (UnpackedFloat.div Format.binary32 (decoded32 x) (decoded32 y)) :=
    model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hOp.1) 8 (by decide)
      (le_trans (q_abs_le_of_sub hErr hB) (by norm_num))
  have hDec : UnpackedFloat.unpack Format.binary32 (UnpackedFloat.pack Format.binary32
      (UnpackedFloat.div Format.binary32 (Float32.Model.ofBits x.bits).unpack
        (Float32.Model.ofBits y.bits).unpack)) =
      UnpackedFloat.div Format.binary32 (decoded32 x) (decoded32 y) := by
    rw [model_ofBits32_decoded x hx, model_ofBits32_decoded y hy]
    exact model_unpack_pack_normalized _ _ hOp.1 hFits
  have hFin : (x.div y).Finite := (model_decoded32_finite (x.div y)).mp (by
    change (UnpackedFloat.unpack Format.binary32 (UnpackedFloat.pack Format.binary32
      (UnpackedFloat.div Format.binary32 (Float32.Model.ofBits x.bits).unpack
        (Float32.Model.ofBits y.bits).unpack))).isFinite = true
    rw [hDec]; exact model_normalized_finite _ _ hOp.1)
  have hVal : numerical32 (x.div y) =
      unpackedValue (UnpackedFloat.div Format.binary32 (decoded32 x) (decoded32 y)) := by
    unfold numerical32
    change unpackedValue (UnpackedFloat.unpack Format.binary32 (UnpackedFloat.pack Format.binary32
      (UnpackedFloat.div Format.binary32 (Float32.Model.ofBits x.bits).unpack
        (Float32.Model.ofBits y.bits).unpack))) = _
    rw [hDec]
  exact ⟨hFin, by rw [hVal]; exact le_trans hErr (by norm_num)⟩

private theorem q_le_to_r {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) :=
  (Rat.cast_le (K := ℝ)).mpr h

private theorem beta_alpha_bounds_core (b : Binary32) (hbF : b.Finite)
    (nLo nHi : Int) (tExp : Int) (lo hi : ℚ)
    (hbLe : numerical32 b ≤ 0)
    (hLoR : (nLo : ℝ) * Real.log 2 ≤ (numerical32 b : ℝ))
    (hHiR : (numerical32 b : ℝ) ≤ (nHi : ℝ) * Real.log 2)
    (hTExp : Format.binary32.targetExponent (nHi + 1) = tExp)
    (hLoChk : (lo : ℝ) + (2 : ℝ) ^ tExp ≤ (2 : ℝ) ^ nLo)
    (hHiChk : (2 : ℝ) ^ nHi + (2 : ℝ) ^ tExp ≤ (hi : ℝ)) :
    (Portable.exp b).Finite ∧
      lo ≤ numerical32 (Portable.exp b) ∧
      numerical32 (Portable.exp b) ≤ hi := by
  have hExp := exp_admitted_error b hbF hbLe
  have hERLo : (2 : ℝ) ^ nLo ≤ Real.exp (numerical32 b : ℝ) := by
    rw [← exp_zpow_log2 nLo]; exact Real.exp_le_exp.mpr hLoR
  have hERHi : Real.exp (numerical32 b : ℝ) ≤ (2 : ℝ) ^ nHi := by
    rw [← exp_zpow_log2 nHi]; exact Real.exp_le_exp.mpr hHiR
  have hUlp : ulp Format.binary32 (Real.exp (numerical32 b : ℝ)) ≤ (2 : ℝ) ^ tExp := by
    have hZ := ulp_zpow Format.binary32 nHi
    have hZ2 : ulp Format.binary32 ((2 : ℝ) ^ nHi) = (2 : ℝ) ^ tExp := by rw [hZ, hTExp]
    exact le_trans (ulp_mono Format.binary32 (le_of_lt (Real.exp_pos _)) hERHi) (le_of_eq hZ2)
  have hErr : |(numerical32 (Portable.exp b) : ℝ) - Real.exp (numerical32 b : ℝ)| ≤
      (2 : ℝ) ^ tExp := by
    have hC : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) ≤ 1 := by norm_num
    have hZ0 : (0 : ℝ) ≤ (2 : ℝ) ^ tExp := zpow_nonneg (by norm_num) tExp
    have hM := mul_le_mul_of_nonneg_right hC hZ0
    rw [one_mul] at hM
    exact le_trans hExp.2.1 (le_trans (mul_le_mul_of_nonneg_left hUlp (by norm_num)) hM)
  refine ⟨hExp.1, (Rat.cast_le (K := ℝ)).mp ?_, (Rat.cast_le (K := ℝ)).mp ?_⟩
  · have h1 : Real.exp (numerical32 b : ℝ) - (2 : ℝ) ^ tExp ≤
        (numerical32 (Portable.exp b) : ℝ) := by
      rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hErr).1
    exact le_trans (le_sub_iff_add_le.mpr (le_trans hLoChk hERLo)) h1
  · exact le_trans (sub_le_iff_le_add'.mp (abs_le.mp hErr).2)
      (le_trans (add_le_add hERHi le_rfl) hHiChk)

theorem beta_interval_alpha_bounds (b : Binary32) (hbF : b.Finite)
    (hbLo : -(83 / 8 : ℚ) ≤ numerical32 b) (hbHi : numerical32 b ≤ -(39 / 4 : ℚ)) :
    (Portable.exp b).Finite ∧
      (1 / 35000 : ℚ) ≤ numerical32 (Portable.exp b) ∧
      numerical32 (Portable.exp b) ≤ 1 / 15000 := by
  have hLog := log2_bounds
  have hLoR := q_le_to_r hbLo
  have hHiR := q_le_to_r hbHi
  rw [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at hLoR hHiR
  exact beta_alpha_bounds_core b hbF (-15) (-14) (-37) (1 / 35000) (1 / 15000)
    (le_trans hbHi (by norm_num))
    (le_trans (mul_le_mul_of_nonpos_left (le_of_lt hLog.1) (by norm_num))
      (le_trans (by norm_num) hLoR))
    (le_trans hHiR (le_trans (by norm_num)
      (mul_le_mul_of_nonpos_left (le_of_lt hLog.2) (by norm_num))))
    (by decide) (by norm_num) (by norm_num)

theorem beta_wide_alpha_bounds (b : Binary32) (hbF : b.Finite)
    (hbLo : -(87 / 8 : ℚ) ≤ numerical32 b) (hbHi : numerical32 b ≤ -(73 / 8 : ℚ)) :
    (Portable.exp b).Finite ∧
      (1 / 66000 : ℚ) ≤ numerical32 (Portable.exp b) ∧
      numerical32 (Portable.exp b) ≤ 1 / 8000 := by
  have hLog := log2_bounds
  have hLoR := q_le_to_r hbLo
  have hHiR := q_le_to_r hbHi
  rw [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofNat] at hLoR hHiR
  exact beta_alpha_bounds_core b hbF (-16) (-13) (-36) (1 / 66000) (1 / 8000)
    (le_trans hbHi (by norm_num))
    (le_trans (mul_le_mul_of_nonpos_left (le_of_lt hLog.1) (by norm_num))
      (le_trans (by norm_num) hLoR))
    (le_trans hHiR (le_trans (by norm_num)
      (mul_le_mul_of_nonpos_left (le_of_lt hLog.2) (by norm_num))))
    (by decide) (by norm_num) (by norm_num)

set_option maxRecDepth 8192 in
private theorem defaultBeta_decide_facts :
    let c := defaultControlConfig
    c.betaInitial.value = ⟨0xc11e74af⟩ ∧
    c.betaRange.lower.key ≤ (⟨0xc12e0000⟩ : Binary32).key ∧
    (⟨0xc1120000⟩ : Binary32).key ≤ c.betaRange.upper.key :=
  ⟨rfl, by decide, by decide⟩

theorem defaultBetaInit_interval :
    -(100 / 10 : ℚ) ≤ numerical32 defaultControlConfig.betaInitial.value ∧
      numerical32 defaultControlConfig.betaInitial.value ≤ -(99 / 10 : ℚ) := by
  rw [defaultBeta_decide_facts.1]
  have hLo : (⟨0xc1200000⟩ : Binary32).Finite ∧ numerical32 ⟨0xc1200000⟩ = -10 :=
    ⟨by decide, by change (-1 : ℚ) * 10485760 * (2 : ℚ) ^ (-20 : Int) = -10; norm_num⟩
  have hHi : (⟨0xc11e6667⟩ : Binary32).Finite ∧
      numerical32 ⟨0xc11e6667⟩ ≤ -(99 / 10 : ℚ) :=
    ⟨by decide, by change (-1 : ℚ) * 10380903 * (2 : ℚ) ^ (-20 : Int) ≤ -(99 / 10 : ℚ)
                   norm_num⟩
  have hL := (numerical32_order ⟨0xc1200000⟩ ⟨0xc11e74af⟩ hLo.1 (by decide)).mpr (by decide)
  have hU := (numerical32_order ⟨0xc11e74af⟩ ⟨0xc11e6667⟩ (by decide) hHi.1).mpr (by decide)
  rw [hLo.2] at hL; exact ⟨le_trans (by norm_num) hL, le_trans hU hHi.2⟩

theorem defaultAlpha_interval :
    defaultControlConfig.betaInitialAlpha.Finite ∧
      (1 / 35000 : ℚ) ≤ numerical32 defaultControlConfig.betaInitialAlpha ∧
      numerical32 defaultControlConfig.betaInitialAlpha ≤ 1 / 15000 := by
  rw [defaultControlConfig.betaInitialAlpha_eq]
  have hB := defaultBetaInit_interval
  exact beta_interval_alpha_bounds defaultControlConfig.betaInitial.value
    defaultControlConfig.betaInitial.legal.1
    (le_trans (by norm_num) hB.1) (le_trans hB.2 (by norm_num))

theorem defaultBetaRange_contains_wide (b : Binary32) (hbF : b.Finite)
    (hbLo : -(87 / 8 : ℚ) ≤ numerical32 b) (hbHi : numerical32 b ≤ -(73 / 8 : ℚ)) :
    defaultControlConfig.betaRange.Contains b := by
  have hLoW : (⟨0xc12e0000⟩ : Binary32).Finite ∧
      numerical32 ⟨0xc12e0000⟩ = -(87 / 8 : ℚ) :=
    ⟨by decide, by change (-1 : ℚ) * 11403264 * (2 : ℚ) ^ (-20 : Int) = -(87 / 8 : ℚ)
                   norm_num⟩
  have hHiW : (⟨0xc1120000⟩ : Binary32).Finite ∧
      numerical32 ⟨0xc1120000⟩ = -(73 / 8 : ℚ) :=
    ⟨by decide, by change (-1 : ℚ) * 9568256 * (2 : ℚ) ^ (-20 : Int) = -(73 / 8 : ℚ)
                   norm_num⟩
  have h1 := (numerical32_order ⟨0xc12e0000⟩ b hLoW.1 hbF).mp (by rw [hLoW.2]; exact hbLo)
  have h2 := (numerical32_order b ⟨0xc1120000⟩ hbF hHiW.1).mp (by rw [hHiW.2]; exact hbHi)
  exact ⟨hbF, le_trans defaultBeta_decide_facts.2.1 h1, le_trans h2 defaultBeta_decide_facts.2.2⟩

theorem defaultMetaStep_bounds :
    defaultControlConfig.metaStep.value.Finite ∧
      0 < numerical32 defaultControlConfig.metaStep.value ∧
      numerical32 defaultControlConfig.metaStep.value ≤ 11 / 10000 := by
  have hEq : defaultControlConfig.metaStep.value = ⟨0x3a83126f⟩ := by decide
  have h := normal_pos_word32_numerical 0x3a83126f (by decide) (by decide)
  rw [hEq]; exact ⟨h.1, by rw [h.2]; norm_num, by rw [h.2]; norm_num⟩

theorem defaultEta_bounds :
    defaultControlConfig.eta.Finite ∧
      (9 / 100 : ℚ) ≤ numerical32 defaultControlConfig.eta ∧
      numerical32 defaultControlConfig.eta ≤ 11 / 100 := by
  have h := normal_pos_word32_numerical Acorn.Constants.eta01Bits (by decide) (by decide)
  refine ⟨h.1, ?_, ?_⟩
  · change (9 / 100 : ℚ) ≤ numerical32 ⟨Acorn.Constants.eta01Bits⟩
    rw [h.2]; norm_num [Acorn.Constants.eta01Bits]
  · change numerical32 ⟨Acorn.Constants.eta01Bits⟩ ≤ 11 / 100
    rw [h.2]; norm_num [Acorn.Constants.eta01Bits]

private theorem symmetric32_contains_of_abs_le (domain : Symmetric32) (x : Binary32)
    (hx : x.Finite) (hLe : |numerical32 x| ≤ numerical32 domain.range.upper) :
    domain.range.Contains x := by
  have hUpperNN := le_trans (abs_nonneg _) hLe
  have hMagEq : domain.range.lower.magnitude = domain.range.upper.magnitude := by
    rw [domain.symmetric]; unfold Binary32.magnitude Binary32.negate
    have hMask : (domain.range.upper.bits ^^^ 0x80000000) &&& 0x7fffffff =
        domain.range.upper.bits &&& 0x7fffffff := by
      apply UInt32.toNat.inj
      change ((domain.range.upper.bits.toNat ^^^ 2 ^ 31) &&& (2 ^ 31 - 1)) =
        (domain.range.upper.bits.toNat &&& (2 ^ 31 - 1))
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
    rw [hMask]
  have hMagLe := (numerical32_magnitude_order x domain.range.upper hx domain.range.upperFinite).mp
    (by rwa [abs_of_nonneg hUpperNN])
  have hZKey : Binary32.zero.key = 0 := by decide
  have hZeroLo := domain.zeroLegal.2.1; have hZeroHi := domain.zeroLegal.2.2
  rw [hZKey] at hZeroLo hZeroHi
  refine ⟨hx, ?_, ?_⟩
  · rw [Binary32.key_eq_negative domain.range.lower] at hZeroLo ⊢
    rw [Binary32.key_eq_negative x, hMagEq]
    cases hL : domain.range.lower.negative <;> cases hX : x.negative <;>
      simp only [hL, Bool.false_eq_true, ↓reduceIte] at hZeroLo ⊢ <;> omega
  · rw [Binary32.key_eq_negative domain.range.upper] at hZeroHi ⊢
    rw [Binary32.key_eq_negative x]
    cases hU : domain.range.upper.negative <;> cases hX : x.negative <;>
      simp only [hU, Bool.false_eq_true, ↓reduceIte] at hZeroHi ⊢ <;> omega

theorem projSym_id (domain : Symmetric32) (x : Binary32) (hx : x.Finite)
    (hLe : |numerical32 x| ≤ numerical32 domain.range.upper) :
    (Bounded32.projectSymmetric domain x).value = x :=
  domain.symmetric_project_identity x (symmetric32_contains_of_abs_le domain x hx hLe)

set_option maxRecDepth 8192 in
theorem weight100_upper :
    numerical32 defaultControlConfig.weightBound.range.upper = 100 :=
  (normal_pos_word32_numerical 0x42c80000 (by decide) (by decide)).2.trans (by norm_num)

set_option maxRecDepth 8192 in
theorem trace1024_upper :
    numerical32 defaultControlConfig.traceBound.range.upper = 1024 :=
  (normal_pos_word32_numerical 0x44800000 (by decide) (by decide)).2.trans (by norm_num)

set_option maxRecDepth 8192 in
theorem value1024_upper :
    numerical32 defaultControlConfig.valueBound.range.upper = 1024 :=
  (normal_pos_word32_numerical 0x44800000 (by decide) (by decide)).2.trans (by norm_num)

private theorem b32_mul_zero_r (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical32 y = 0) : (x.mul y).Finite ∧ numerical32 (x.mul y) = 0 := by
  have hF := b32_mul_finite_of_abs_le x y hx hy (by rw [hy0, mul_zero, abs_zero]; norm_num)
  have hR := binary32_mul_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩

private theorem b32_mul_zero_l (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical32 x = 0) : (x.mul y).Finite ∧ numerical32 (x.mul y) = 0 := by
  have hF := b32_mul_finite_of_abs_le x y hx hy (by rw [hx0, zero_mul, abs_zero]; norm_num)
  have hR := binary32_mul_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_eq_zero.mp hR⟩

private theorem b32_add_zero_l (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical32 x = 0) (hyB : |numerical32 y| ≤ 64) :
    (x.add y).Finite ∧ numerical32 (x.add y) = numerical32 y := by
  have hF := b32_add_finite_of_abs_le x y hx hy (by rw [hx0, zero_add]; exact hyB)
  have hR := binary32_add_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_add, roundNearestEven_exact32 y hy] at hR
  exact ⟨hF, Rat.cast_inj.mp hR⟩

private theorem b32_sub_zero_r (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical32 y = 0) (hxB : |numerical32 x| ≤ 64) :
    (x.sub y).Finite ∧ numerical32 (x.sub y) = numerical32 x := by
  have hF := b32_sub_finite_of_abs_le x y hx hy (by rw [hy0, sub_zero]; exact hxB)
  have hR := binary32_sub_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, sub_zero, roundNearestEven_exact32 x hx] at hR
  exact ⟨hF, Rat.cast_inj.mp hR⟩

theorem b32_mul_bound (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x * numerical32 y| ≤ 64) :
    (x.mul y).Finite ∧
      |numerical32 (x.mul y) - numerical32 x * numerical32 y| ≤
        |numerical32 x * numerical32 y| / 16777216 + 1 / 2 ^ 150 := by
  have hF := b32_mul_finite_of_abs_le x y hx hy hB
  exact ⟨hF, binary32_mul_relative x y hx hy hF⟩

theorem b32_add_bound (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x + numerical32 y| ≤ 64) :
    (x.add y).Finite ∧
      |numerical32 (x.add y) - (numerical32 x + numerical32 y)| ≤
        |numerical32 x + numerical32 y| / 16777216 + 1 / 2 ^ 150 := by
  have hF := b32_add_finite_of_abs_le x y hx hy hB
  exact ⟨hF, binary32_add_relative x y hx hy hF⟩

theorem b32_sub_bound (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x - numerical32 y| ≤ 64) :
    (x.sub y).Finite ∧
      |numerical32 (x.sub y) - (numerical32 x - numerical32 y)| ≤
        |numerical32 x - numerical32 y| / 16777216 + 1 / 2 ^ 150 := by
  have hF := b32_sub_finite_of_abs_le x y hx hy hB
  exact ⟨hF, binary32_sub_relative x y hx hy hF⟩

private theorem b32_eq_of_num_nonzero (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hEq : numerical32 x = numerical32 y) (hNe : numerical32 x ≠ 0) : x = y := by
  have hKey : x.key = y.key := le_antisymm
    ((numerical32_order x y hx hy).mp (le_of_eq hEq))
    ((numerical32_order y x hy hx).mp (le_of_eq hEq.symm))
  have hxMagNe : x.magnitude ≠ 0 := fun hMag0 => by
    have hK0 : x.key = 0 := by rw [Binary32.key_eq_negative, hMag0]; split <;> rfl
    have hGe := (numerical32_order .zero x binary32_zero_finite hx).mpr (by rw [hK0]; decide)
    have hLe := (numerical32_order x .zero hx binary32_zero_finite).mpr (by rw [hK0]; decide)
    rw [binary32_zero_numerical] at hGe hLe; exact hNe (le_antisymm hLe hGe)
  have hSM : x.negative = y.negative ∧ x.magnitude = y.magnitude := by
    rw [Binary32.key_eq_negative, Binary32.key_eq_negative] at hKey
    cases hNx : x.negative <;> cases hNy : y.negative <;>
      simp only [hNx, hNy, Bool.false_eq_true, ↓reduceIte] at hKey <;> [exact ⟨rfl, by omega⟩;
      omega; omega; exact ⟨rfl, by omega⟩]
  have hMod : ∀ u : Binary32, u.bits.toNat % 2 ^ 31 = u.magnitude := fun u => by
    change u.bits.toNat % 2 ^ 31 = u.bits.toNat &&& (2 ^ 31 - 1)
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have hDiv : ∀ u : Binary32, u.bits.toNat / 2 ^ 31 = if u.negative then 1 else 0 := fun u => by
    have hS := word32_sign_exact u.bits; have hb := u.bits.toNat_lt
    by_cases hZ : u.bits &&& 0x80000000 = 0
    · have hN := congrArg UInt32.toNat hZ; rw [hS] at hN
      change (u.bits.toNat / 2 ^ 31) * 2 ^ 31 = 0 at hN
      simp only [Binary32.negative, hZ, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; omega
    · have hN : ((u.bits &&& 0x80000000 : UInt32).toNat) ≠ 0 :=
        fun h0 => hZ (UInt32.toNat.inj h0)
      rw [hS] at hN
      simp only [Binary32.negative, bne_iff_ne, ne_eq, hZ, not_false_eq_true, ↓reduceIte]; omega
  cases x with | mk xb => cases y with | mk yb =>
  congr 1; apply UInt32.toNat.inj
  have hEqD : xb.toNat / 2 ^ 31 = yb.toNat / 2 ^ 31 := by rw [hDiv ⟨xb⟩, hDiv ⟨yb⟩, hSM.1]
  have hEqM : xb.toNat % 2 ^ 31 = yb.toNat % 2 ^ 31 := by rw [hMod ⟨xb⟩, hMod ⟨yb⟩, hSM.2]
  omega

theorem narrow_error_of_abs_le_64 (x : Binary64) (hx : x.Finite)
    (hB : |numerical64 x| ≤ 64) :
    (Conversion.narrow x).Finite ∧ |numerical32 (Conversion.narrow x) - numerical64 x| ≤
      1 / 50000 := by
  have hR : |(numerical64 x : ℝ)| ≤ (2 : ℝ) ^ (6 : Int) := by
    have h := q_le_to_r hB; rw [Rat.cast_abs] at h; push_cast at h; norm_num; exact h
  have hF : (Conversion.narrow x).Finite := narrow_finite_of_abs_lt x hx (by
    exact lt_of_le_of_lt hR (by norm_num))
  have hNR := narrow_roundNearestEven x hx hF
  have hU : ulp Format.binary32 (numerical64 x : ℝ) ≤ (2 : ℝ) ^ (-17 : Int) := by
    rw [← ulp_abs]
    have hZ := ulp_zpow Format.binary32 6
    have hE : Format.binary32.targetExponent (6 + 1) = -17 := by decide
    exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) hR) (le_of_eq (by rw [hZ, hE]))
  have hErrR : |(numerical32 (Conversion.narrow x) : ℝ) - (numerical64 x : ℝ)| ≤
      ((1 / 50000 : ℚ) : ℝ) := by
    rw [hNR]
    exact le_trans (roundNearestEven_half_ulp Format.binary32 _)
      (le_trans (div_le_div_of_nonneg_right hU (by norm_num)) (by norm_num))
  rw [← Rat.cast_sub, ← Rat.cast_abs] at hErrR
  exact ⟨hF, (Rat.cast_le (K := ℝ)).mp hErrR⟩

theorem tdError_bounded (r gamma boot vOld : Binary32) (R B V : ℚ)
    (hr : r.Finite) (hR : |numerical32 r| ≤ R) (hRLe : R ≤ 40)
    (hBoot : boot.Finite) (hB : |numerical32 boot| ≤ B) (hBLe : B ≤ 1)
    (hvOld : vOld.Finite) (hV : |numerical32 vOld| ≤ V) (hVLe : V ≤ 1) :
    (tdError r gamma boot vOld).Finite ∧
      |numerical32 (tdError r gamma boot vOld)| ≤ R + B + V + 1 / 10000 := by
  unfold tdError
  have hGC := Acorn.Poly.unitInterval.saturate_contains gamma
  have hG0 : 0 ≤ numerical32 (Acorn.Poly.unitInterval.saturate gamma) := by
    have h := (numerical32_order .zero _ binary32_zero_finite hGC.1).mpr hGC.2.1
    rwa [binary32_zero_numerical] at h
  have hG1 : numerical32 (Acorn.Poly.unitInterval.saturate gamma) ≤ 1 := by
    have h := (numerical32_order _ .one hGC.1 binary32_one_finite).mpr hGC.2.2
    rwa [binary32_one_numerical] at h
  have hEps9 : (1 / 137438953472 : ℚ) ≤ 1 / 1000000000 := by norm_num
  have hProd : |numerical64 (Conversion.widen (Acorn.Poly.unitInterval.saturate gamma)) *
      numerical64 (Conversion.widen boot)| ≤ B := by
    rw [numerical_widen_exact _ hGC.1, numerical_widen_exact _ hBoot, abs_mul, abs_of_nonneg hG0]
    simpa only [one_mul] using mul_le_mul hG1 hB (abs_nonneg _) zero_le_one
  set gn := (Conversion.widen (Acorn.Poly.unitInterval.saturate gamma)).mul (Conversion.widen boot)
  have hM := binary64_mul_finite_error _ _ (Conversion.widen_finite _ hGC.1)
    (Conversion.widen_finite _ hBoot) (le_trans hProd (le_trans hBLe (by norm_num)))
  have hMB : |numerical64 gn| ≤ B + 1 / 1000000 :=
    le_trans (q_abs_le_of_sub (le_trans hM.2 hEps9) hProd) (add_le_add le_rfl (by norm_num))
  have hAddAbs : |numerical64 (Conversion.widen r) + numerical64 gn| ≤ R + B + 1 / 1000000 := by
    rw [numerical_widen_exact r hr, add_assoc]
    exact le_trans (abs_add_le _ _) (add_le_add hR hMB)
  set rgn := (Conversion.widen r).add gn
  have hA := binary64_add_finite_error (Conversion.widen r) gn (Conversion.widen_finite r hr) hM.1
    (le_trans hAddAbs (le_trans (add_le_add (add_le_add hRLe hBLe) le_rfl) (by norm_num)))
  have hAB : |numerical64 rgn| ≤ R + B + 1 / 100000 :=
    le_trans (q_abs_le_of_sub (le_trans hA.2 hEps9) hAddAbs)
      (by rw [add_assoc]; exact add_le_add le_rfl (by norm_num))
  have hSubAbs : |numerical64 rgn - numerical64 (Conversion.widen vOld)| ≤
      R + B + V + 1 / 100000 := by
    rw [numerical_widen_exact vOld hvOld]
    have h := le_trans (abs_sub (numerical64 rgn) (numerical32 vOld)) (add_le_add hAB hV)
    rwa [add_right_comm] at h
  set diff64 := rgn.sub (Conversion.widen vOld)
  have hS := binary64_sub_finite_error rgn (Conversion.widen vOld) hA.1
    (Conversion.widen_finite vOld hvOld)
    (le_trans hSubAbs (le_trans (add_le_add (add_le_add (add_le_add hRLe hBLe) hVLe) le_rfl)
      (by norm_num)))
  have hSB : |numerical64 diff64| ≤ R + B + V + 1 / 50000 :=
    le_trans (q_abs_le_of_sub (le_trans hS.2 hEps9) hSubAbs)
      (by rw [add_assoc]; exact add_le_add le_rfl (by norm_num))
  have hN := narrow_error_of_abs_le_64 diff64 hS.1
    (le_trans hSB (le_trans (add_le_add (add_le_add (add_le_add hRLe hBLe) hVLe) le_rfl)
      (by norm_num)))
  exact ⟨hN.1, le_trans (q_abs_le_of_sub hN.2 hSB)
    (by rw [add_assoc]; exact add_le_add le_rfl (by norm_num))⟩

def ZeroSlot (sl : Slot defaultControlConfig) : Prop :=
  numerical32 sl.weight.value = 0 ∧
  sl.beta = defaultControlConfig.betaInitial ∧
  sl.alpha = defaultControlConfig.betaInitialAlpha ∧
  numerical32 sl.z.value = 0 ∧
  numerical32 sl.zDelta.value = 0 ∧
  numerical32 sl.zBar.value = 0 ∧
  numerical32 sl.p.value = 0 ∧
  numerical32 sl.h.value = 0 ∧
  numerical32 sl.hOld.value = 0 ∧
  numerical32 sl.hTemp.value = 0 ∧
  numerical32 sl.deltaWeight.value = 0

private theorem slot_initial_zeroSlot_gen (cfg : RealSwiftTdConfig) :
    numerical32 (Slot.initial cfg).weight.value = 0 ∧
    (Slot.initial cfg).beta = cfg.betaInitial ∧
    (Slot.initial cfg).alpha = cfg.betaInitialAlpha ∧
    numerical32 (Slot.initial cfg).z.value = 0 ∧
    numerical32 (Slot.initial cfg).zDelta.value = 0 ∧
    numerical32 (Slot.initial cfg).zBar.value = 0 ∧
    numerical32 (Slot.initial cfg).p.value = 0 ∧
    numerical32 (Slot.initial cfg).h.value = 0 ∧
    numerical32 (Slot.initial cfg).hOld.value = 0 ∧
    numerical32 (Slot.initial cfg).hTemp.value = 0 ∧
    numerical32 (Slot.initial cfg).deltaWeight.value = 0 :=
  ⟨binary32_zero_numerical, rfl, rfl, binary32_zero_numerical, binary32_zero_numerical,
    binary32_zero_numerical, binary32_zero_numerical, binary32_zero_numerical,
    binary32_zero_numerical, binary32_zero_numerical, binary32_zero_numerical⟩

theorem slot_initial_zeroSlot : ZeroSlot (Slot.initial defaultControlConfig) :=
  slot_initial_zeroSlot_gen defaultControlConfig

private theorem project_self_eq {r : Interval32} (b : Bounded32 r) :
    Bounded32.project r b.value = b := by
  have hV : (Bounded32.project r b.value).value = b.value := r.saturate_identity b.value b.legal
  cases h1 : Bounded32.project r b.value with
  | mk v1 l1 => cases b with | mk v2 l2 => rw [h1] at hV; dsimp only at hV; subst hV; rfl

private theorem alphaAfter_self {r : Interval32} (b : Bounded32 r) (a : Binary32) :
    alphaAfter b a b = a := by
  unfold alphaAfter; simp

theorem firstLoopSlot_preserves_zeroSlot (delta vDelta decay : Binary32)
    (hDF : delta.Finite) (hDB : |numerical32 delta| ≤ 40)
    (hVF : vDelta.Finite) (hVB : |numerical32 vDelta| ≤ 4)
    (hDecF : decay.Finite)
    (sl : Slot defaultControlConfig) (hZ : ZeroSlot sl) :
    ZeroSlot (firstLoopSlot defaultControlConfig delta vDelta decay .one sl) := by
  rcases hZ with ⟨hW, hB, hA, hZ0, hZD, hZB, hP, hH, hHO, hHT, hDW⟩
  unfold firstLoopSlot
  have hMag : (Binary32.one).magnitudeEq 0 = false := by decide
  have hUnit : b32NumericallyEqual .one .one = true := by decide
  simp only [hMag, hUnit, Bool.false_eq_true, ↓reduceIte]
  have hDZ := b32_mul_zero_r delta sl.z.value hDF sl.z.legal.1 hZ0
  have hZV := b32_mul_zero_l sl.zDelta.value vDelta sl.zDelta.legal.1 hVF hZD
  have hRawDw := b32_sub_zero_r _ _ hDZ.1 hZV.1 hZV.2 (by rw [hDZ.2, abs_zero]; norm_num)
  have hDw0 : numerical32 ((delta.mul sl.z.value).sub (sl.zDelta.value.mul vDelta)) = 0 :=
    hRawDw.2.trans hDZ.2
  have hRawW := b32_add_zero_l sl.weight.value _ sl.weight.legal.1 hRawDw.1 hW
    (by rw [hDw0, abs_zero]; norm_num)
  have hRawW0 : numerical32 (sl.weight.value.add _) = 0 := hRawW.2.trans hDw0
  have hNW := projSym_id defaultControlConfig.weightBound _ hRawW.1
    (by rw [hRawW0, abs_zero, weight100_upper]; norm_num)
  have hNotClip : (!(b32NumericallyEqual
      (Bounded32.projectSymmetric defaultControlConfig.weightBound
        (sl.weight.value.add ((delta.mul sl.z.value).sub (sl.zDelta.value.mul vDelta)))).value
      (sl.weight.value.add ((delta.mul sl.z.value).sub (sl.zDelta.value.mul vDelta))))) =
      false := by
    rw [hNW]; unfold b32NumericallyEqual; rw [Binary32.finite_not_nan _ hRawW.1]; simp
  simp only [hNotClip, Bool.false_eq_true, ↓reduceIte]
  have hAl := defaultAlpha_interval
  have hAlPos : 0 < numerical32 defaultControlConfig.betaInitialAlpha :=
    lt_of_lt_of_le (by norm_num) hAl.2.1
  have hPosAl : Binary32.zero.less sl.alpha = true := by
    rw [hA, numerical32_less .zero _ binary32_zero_finite hAl.1, binary32_zero_numerical,
      decide_eq_true_eq]
    exact hAlPos
  have hSrD : (defaultControlConfig.metaStep.value.div sl.alpha).Finite ∧
      |numerical32 (defaultControlConfig.metaStep.value.div sl.alpha)| ≤ 45 := by
    rw [hA]
    have hM := defaultMetaStep_bounds
    have hQ : |numerical32 defaultControlConfig.metaStep.value /
        numerical32 defaultControlConfig.betaInitialAlpha| ≤ 40 := by
      rw [abs_div, abs_of_pos hM.2.1, abs_of_pos hAlPos, div_le_iff₀ hAlPos]
      exact le_trans hM.2.2 (le_trans (by norm_num : (11 / 10000 : ℚ) ≤ 40 * (1 / 35000))
        (mul_le_mul_of_nonneg_left hAl.2.1 (by norm_num)))
    have hD := b32_div_finite_error_64 _ _ hM.1 hAl.1 (ne_of_gt hAlPos)
      (le_trans hQ (by norm_num))
    exact ⟨hD.1, le_trans (q_abs_le_of_sub hD.2 hQ) (by norm_num)⟩
  have hDV44 : |numerical32 delta - numerical32 vDelta| ≤ 44 :=
    le_trans (abs_sub _ _) (le_trans (add_le_add hDB hVB) (by norm_num))
  have hMetaF := b32_sub_finite_of_abs_le delta vDelta hDF hVF (le_trans hDV44 (by norm_num))
  have hMetaB : |numerical32 (delta.sub vDelta)| ≤ 45 := by
    have hE := binary32_sub_relative delta vDelta hDF hVF hMetaF
    have hE1 : |numerical32 (delta.sub vDelta) - (numerical32 delta - numerical32 vDelta)| ≤
        44 / 16777216 + 1 / 1000000 :=
      le_trans hE (add_le_add (div_le_div_of_nonneg_right hDV44 (by norm_num)) (by norm_num))
    exact le_trans (q_abs_le_of_sub hE1 hDV44) (by norm_num)
  have hSrMulF : ((if Binary32.zero.less sl.alpha then
      defaultControlConfig.metaStep.value.div sl.alpha else .zero).mul
      (delta.sub vDelta)).Finite := by
    rw [hPosAl]; simp only [↓reduceIte]
    exact b32_mul_finite_of_abs_le_4096 _ _ hSrD.1 hMetaF (by
      rw [abs_mul]
      exact le_trans (mul_le_mul hSrD.2 hMetaB (abs_nonneg _) (by norm_num)) (by norm_num))
  let betaStepTerm := ((if Binary32.zero.less sl.alpha then
      defaultControlConfig.metaStep.value.div sl.alpha else .zero).mul
    (delta.sub vDelta)).mul sl.p.value
  have hRM := b32_mul_zero_r _ sl.p.value hSrMulF sl.p.legal.1 hP
  have hStepB : sl.beta.value.add betaStepTerm = sl.beta.value := by
    have hBI := defaultBetaInit_interval
    have hAB := binary32_add_zero_right sl.beta.value betaStepTerm sl.beta.legal.1 hRM.1 hRM.2
      (by rw [hB]
          exact abs_le.mpr ⟨le_trans (by norm_num) hBI.1, le_trans hBI.2 (by norm_num)⟩)
    have hNe : numerical32 sl.beta.value ≠ 0 := by
      rw [hB]; exact ne_of_lt (lt_of_le_of_lt hBI.2 (by norm_num))
    exact b32_eq_of_num_nonzero _ _ hAB.1 sl.beta.legal.1 hAB.2 (by rw [hAB.2]; exact hNe)
  have hNextB : Bounded32.project defaultControlConfig.betaRange (sl.beta.value.add betaStepTerm) =
      defaultControlConfig.betaInitial := by
    rw [hStepB, hB]; exact project_self_eq defaultControlConfig.betaInitial
  have hNextA : alphaAfter sl.beta sl.alpha
      (Bounded32.project defaultControlConfig.betaRange (sl.beta.value.add betaStepTerm)) =
      defaultControlConfig.betaInitialAlpha := by
    rw [hNextB, hB, hA]; exact alphaAfter_self _ _
  have hDZB := b32_mul_zero_r delta sl.zBar.value hDF sl.zBar.legal.1 hZB
  have hHTAdd := b32_add_zero_l sl.hTemp.value _ sl.hTemp.legal.1 hDZB.1 hHT
    (by rw [hDZB.2, abs_zero]; norm_num)
  have hNextH := b32_sub_zero_r _ _ hHTAdd.1 hZV.1 hZV.2
    (by rw [hHTAdd.2, hDZB.2, abs_zero]; norm_num)
  have hNextH0 : numerical32 ((sl.hTemp.value.add (delta.mul sl.zBar.value)).sub
      (sl.zDelta.value.mul vDelta)) = 0 := hNextH.2.trans (hHTAdd.2.trans hDZB.2)
  have hNZ := b32_mul_zero_l sl.z.value decay sl.z.legal.1 hDecF hZ0
  have hNZB := b32_mul_zero_l sl.zBar.value decay sl.zBar.legal.1 hDecF hZB
  have hNP := b32_mul_zero_l sl.p.value decay sl.p.legal.1 hDecF hP
  refine ⟨by rw [hNW]; exact hRawW0, hNextB, hNextA,
    by rw [projSym_id _ _ hNZ.1 (by rw [hNZ.2, abs_zero, trace1024_upper]; norm_num)]
       exact hNZ.2,
    binary32_zero_numerical,
    by rw [projSym_id _ _ hNZB.1 (by rw [hNZB.2, abs_zero, trace1024_upper]; norm_num)]
       exact hNZB.2,
    by rw [projSym_id _ _ hNP.1 (by rw [hNP.2, abs_zero, trace1024_upper]; norm_num)]
       exact hNP.2,
    by rw [projSym_id _ _ hNextH.1 (by rw [hNextH0, abs_zero, trace1024_upper]; norm_num)]
       exact hNextH0,
    by rw [projSym_id _ _ sl.h.legal.1 (by rw [hH, abs_zero, trace1024_upper]; norm_num)]
       exact hH,
    by rw [projSym_id _ _ hNextH.1 (by rw [hNextH0, abs_zero, trace1024_upper]; norm_num)]
       exact hNextH0,
    by rw [projSym_id _ _ hRawDw.1 (by rw [hDw0, abs_zero, trace1024_upper]; norm_num)]
       exact hDw0⟩

theorem secondLoopSlot_preserves_weight (ov : Bool) (scale oneSubT : Binary32)
    (sl : Slot defaultControlConfig) (phi : Binary32) :
    (secondLoopSlot defaultControlConfig ov scale oneSubT sl phi).weight = sl.weight := by
  unfold secondLoopSlot; split <;> rfl

def BoundedSlot (W Z H P βLo βHi ALo AHi : ℚ) (sl : Slot defaultControlConfig) : Prop :=
  |numerical32 sl.weight.value| ≤ W ∧
  |numerical32 sl.z.value| ≤ Z ∧
  |numerical32 sl.zDelta.value| ≤ Z ∧
  |numerical32 sl.zBar.value| ≤ Z ∧
  |numerical32 sl.h.value| ≤ H ∧
  |numerical32 sl.hOld.value| ≤ H ∧
  |numerical32 sl.hTemp.value| ≤ H ∧
  |numerical32 sl.p.value| ≤ P ∧
  |numerical32 sl.deltaWeight.value| ≤ W ∧
  βLo ≤ numerical32 sl.beta.value ∧
  numerical32 sl.beta.value ≤ βHi ∧
  ALo ≤ numerical32 sl.alpha ∧
  numerical32 sl.alpha ≤ AHi

theorem zeroSlot_boundedSlot {W Z H P βLo βHi ALo AHi : ℚ}
    (hW : 0 ≤ W) (hZ : 0 ≤ Z) (hH : 0 ≤ H) (hP : 0 ≤ P)
    (hBLo : βLo ≤ -(100 / 10 : ℚ)) (hBHi : -(99 / 10 : ℚ) ≤ βHi)
    (hALo : ALo ≤ 1 / 35000) (hAHi : 1 / 15000 ≤ AHi)
    {sl : Slot defaultControlConfig} (hZero : ZeroSlot sl) :
    BoundedSlot W Z H P βLo βHi ALo AHi sl := by
  rcases hZero with ⟨hw, hb, ha, hz, hzd, hzb, hp, hh, hho, hht, hdw⟩
  have hBI := defaultBetaInit_interval
  have hAI := defaultAlpha_interval
  refine ⟨by rw [hw, abs_zero]; exact hW, by rw [hz, abs_zero]; exact hZ,
    by rw [hzd, abs_zero]; exact hZ, by rw [hzb, abs_zero]; exact hZ,
    by rw [hh, abs_zero]; exact hH, by rw [hho, abs_zero]; exact hH,
    by rw [hht, abs_zero]; exact hH, by rw [hp, abs_zero]; exact hP,
    by rw [hdw, abs_zero]; exact hW, by rw [hb]; exact le_trans hBLo hBI.1,
    by rw [hb]; exact le_trans hBI.2 hBHi, by rw [ha]; exact le_trans hALo hAI.2.1,
    by rw [ha]; exact le_trans hAI.2.2 hAHi⟩

end AcornVerif.V2.AgentV2PerceivingFrame2Control
