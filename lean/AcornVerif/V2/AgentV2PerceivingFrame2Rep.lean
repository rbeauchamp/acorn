module

public import AcornVerif.V2.AgentV2Frame2Bridge
public import AcornVerif.V2.AgentV2PerceivingFrame2Worlds
import AcornVerif.PortableActivationError

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Rep

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Acorn.V2.Agent
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Bridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds

abbrev percCfg : AgentConfig := AgentConfig.forWire perceivingProbeWireInterface

def cPos32 : Binary32 := ⟨0x3f42f7d6⟩
def cNeg32 : Binary32 := ⟨0xbf42f7d6⟩
def wStepP : Binary32 := ⟨0x3ac2f7d6⟩
def wStepM : Binary32 := ⟨0xbac2f7d6⟩
def spLrConst : Binary32 := ⟨0x3c19999a⟩
def s3pWBias : Binary32 := ⟨0x3d8834e9⟩
def s3mWBias : Binary32 := ⟨0xbd8834e9⟩

theorem perc_q_bounds :
    (0 : ℚ) < 1 / 4 ∧ (1 / 4 : ℚ) < 1 / 2 := by
  norm_num

theorem b32_zero_fin : Binary32.zero.Finite := by decide
theorem b32_zero_num : numerical32 Binary32.zero = 0 := by decide
theorem b32_one_fin : Binary32.one.Finite := by decide
theorem b32_one_num : numerical32 Binary32.one = 1 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = 1; norm_num
theorem b32_negOne_fin : perceivingNegOne32.Finite := by decide
theorem b32_negOne_num : numerical32 perceivingNegOne32 = -1 := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num
theorem cPos32_fin : cPos32.Finite := by decide
theorem cNeg32_fin : cNeg32.Finite := by decide
theorem wStepP_fin : wStepP.Finite := by decide
theorem wStepM_fin : wStepM.Finite := by decide
theorem spLrConst_fin : spLrConst.Finite := by decide
theorem s3pWBias_fin : s3pWBias.Finite := by decide
theorem s3mWBias_fin : s3mWBias.Finite := by decide

theorem cPos32_num : numerical32 cPos32 = 12777430 / 16777216 := by
  change (1 : ℚ) * 12777430 * (2 : ℚ) ^ (-24 : Int) = 12777430 / 16777216; norm_num
theorem cNeg32_num : numerical32 cNeg32 = -(12777430 / 16777216) := by
  change (-1 : ℚ) * 12777430 * (2 : ℚ) ^ (-24 : Int) = -(12777430 / 16777216); norm_num
theorem wStepP_num : numerical32 wStepP = 12777430 / 8589934592 := by
  change (1 : ℚ) * 12777430 * (2 : ℚ) ^ (-33 : Int) = 12777430 / 8589934592; norm_num
theorem wStepM_num : numerical32 wStepM = -(12777430 / 8589934592) := by
  change (-1 : ℚ) * 12777430 * (2 : ℚ) ^ (-33 : Int) = -(12777430 / 8589934592); norm_num
theorem spLrConst_num : numerical32 spLrConst = 10066330 / 1073741824 := by
  change (1 : ℚ) * 10066330 * (2 : ℚ) ^ (-30 : Int) = 10066330 / 1073741824; norm_num
theorem r2a2BiasPos1_fin : r2a2BiasPos1Const.Finite := by decide
theorem r2a2BiasNeg1_fin : r2a2BiasNeg1Const.Finite := by decide
theorem r2a2BiasPos1_num : numerical32 r2a2BiasPos1Const = 1 / 16 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num
theorem r2a2BiasNeg1_num : numerical32 r2a2BiasNeg1Const = -(1 / 16) := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -(1 / 16); norm_num
theorem s3pWBias_num : numerical32 s3pWBias = 8926441 / 134217728 := by
  change (1 : ℚ) * 8926441 * (2 : ℚ) ^ (-27 : Int) = 8926441 / 134217728; norm_num
theorem s3mWBias_num : numerical32 s3mWBias = -(8926441 / 134217728) := by
  change (-1 : ℚ) * 8926441 * (2 : ℚ) ^ (-27 : Int) = -(8926441 / 134217728); norm_num
theorem defaultGamma_fin : defaultGamma.Finite := by decide
theorem defaultGamma_num : numerical32 defaultGamma = 15938355 / 16777216 := by
  change (1 : ℚ) * 15938355 * (2 : ℚ) ^ (-24 : Int) = 15938355 / 16777216; norm_num
private theorem defaultEtaBias_fin : defaultEtaBias.Finite := by decide
private theorem defaultEtaBias_num : numerical32 defaultEtaBias = 10737418 / 134217728 := by
  change (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-27 : Int) = 10737418 / 134217728; norm_num
theorem defaultMetaStep_fin : defaultMetaStep.Finite := by decide
theorem defaultMetaStep_num : numerical32 defaultMetaStep = 10737418 / 134217728 := by
  change (1 : ℚ) * 10737418 * (2 : ℚ) ^ (-27 : Int) = 10737418 / 134217728; norm_num
theorem defaultItoKappa_fin : defaultItoKappa.Finite := by decide
theorem defaultItoKappa_num : numerical32 defaultItoKappa = 1 / 2 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) = 1 / 2; norm_num
theorem r2a2BetaBiasInit_fin : r2a2BetaBiasInitConst.Finite := by decide
theorem r2a2BetaBiasInit_num : numerical32 r2a2BetaBiasInitConst = -(11629080 / 4194304) := by
  change (-1 : ℚ) * 11629080 * (2 : ℚ) ^ (-22 : Int) = -(11629080 / 4194304); norm_num
theorem r2a2BetaBiasMax_fin : r2a2BetaBiasMaxConst.Finite := by decide
theorem r2a2BetaBiasMax_num : numerical32 r2a2BetaBiasMaxConst = -(10593674 / 4194304) := by
  change (-1 : ℚ) * 10593674 * (2 : ℚ) ^ (-22 : Int) = -(10593674 / 4194304); norm_num
theorem r2a2BetaMin_fin : defaultBetaMin.Finite := by decide
theorem r2a2BetaMin_num : numerical32 defaultBetaMin = -16 := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = -16; norm_num
theorem r2a2AlphaLinInit_fin : r2a2AlphaLinInitConst.Finite := by decide
theorem r2a2AlphaLinInit_num : numerical32 r2a2AlphaLinInitConst = 1 / 512 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-32 : Int) = 1 / 512; norm_num
theorem defaultTieWindow_fin : defaultTieWindow.Finite := by decide
theorem defaultTieWindow_num : numerical32 defaultTieWindow = 8796093 / 8796093022208 := by
  change (1 : ℚ) * 8796093 * (2 : ℚ) ^ (-43 : Int) = 8796093 / 8796093022208; norm_num
theorem defaultEtaLin_fin : defaultEtaLin.Finite := by decide
theorem defaultEtaLin_num : numerical32 defaultEtaLin = 10066330 / 67108864 := by
  change (1 : ℚ) * 10066330 * (2 : ℚ) ^ (-26 : Int) = 10066330 / 67108864; norm_num

set_option maxRecDepth 16384 in
private theorem cPos32_eq_narrow :
    admitOp defaultR2A2CapOps
      (Acorn.R2A2Cap.narrowTanh64
        (PortableTrig.zero64.add (Conversion.widen Binary32.one))) = cPos32 := by
  unfold admitOp defaultR2A2CapOps Acorn.R2A2Cap.narrowTanh64; decide

set_option maxRecDepth 16384 in
private theorem cPos32_eq_narrow_one64 :
    admitOp defaultR2A2CapOps
      (Acorn.R2A2Cap.narrowTanh64 (PortableTrig.zero64.add PortableTrig.one64)) = cPos32 := by
  unfold admitOp defaultR2A2CapOps Acorn.R2A2Cap.narrowTanh64; decide

set_option maxRecDepth 16384 in
private theorem cNeg32_eq_narrow :
    admitOp defaultR2A2CapOps
      (Acorn.R2A2Cap.narrowTanh64
        (PortableTrig.zero64.add (Conversion.widen perceivingNegOne32))) = cNeg32 := by
  unfold admitOp defaultR2A2CapOps Acorn.R2A2Cap.narrowTanh64; decide

set_option maxRecDepth 16384 in
private theorem narrowTanh_zero_eq :
    admitOp defaultR2A2CapOps (Acorn.R2A2Cap.narrowTanh64 PortableTrig.zero64) = .zero := by
  unfold admitOp defaultR2A2CapOps Acorn.R2A2Cap.narrowTanh64; decide

theorem spLrConst_eq :
    admitOp defaultR2A2CapOps (defaultEtaSparse.div (Binary32.ofUInt64 16)) = spLrConst := by
  unfold admitOp defaultR2A2CapOps; decide

theorem wStep_pos_eq :
    (Binary32.zero.add ((r2a2AlphaLinInitConst.mul Binary32.one).mul cPos32)).saturate
      defaultWeightBound.negate defaultWeightBound = wStepP := by decide

theorem wStep_neg_pos_eq :
    (Binary32.zero.add ((r2a2AlphaLinInitConst.mul perceivingNegOne32).mul cPos32)).saturate
      defaultWeightBound.negate defaultWeightBound = wStepM := by decide

theorem wStep_pos_neg_eq :
    (Binary32.zero.add ((r2a2AlphaLinInitConst.mul Binary32.one).mul cNeg32)).saturate
      defaultWeightBound.negate defaultWeightBound = wStepM := by decide

theorem wStep_neg_neg_eq :
    (Binary32.zero.add ((r2a2AlphaLinInitConst.mul perceivingNegOne32).mul cNeg32)).saturate
      defaultWeightBound.negate defaultWeightBound = wStepP := by decide

set_option maxRecDepth 16384 in
theorem perc_biasStep1_pos :
    r2a2BiasScalarStep .zero .zero r2a2BetaBiasInitConst .zero .zero Binary32.one .zero .zero =
      (Binary32.one, r2a2BiasPos1Const, r2a2BetaBiasInitConst, r2a2BiasPos1Const, .zero) := by
  decide

theorem admitOp_eq_self (x : Binary32) (hx : x.Finite) :
    admitOp defaultR2A2CapOps x = x := by
  unfold admitOp defaultR2A2CapOps admitWord32
  have hFin : isFiniteBits32 x.bits = true := by
    have hlt := x.bits.toNat_lt
    have hmag : x.magnitude = x.bits.toNat % 2 ^ 31 := by
      unfold Binary32.magnitude; rw [UInt32.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 31
    have hexp : ((x.bits >>> 23) &&& 0xff).toNat = (x.bits.toNat / 2 ^ 23) % 256 := by
      rw [UInt32.toNat_and, UInt32.toNat_shiftRight]
      change (x.bits.toNat >>> 23) &&& 255 = _
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.and_two_pow_sub_one_eq_mod _ 8
    have h255 : (0xff : UInt32).toNat = 255 := rfl
    unfold Binary32.Finite at hx
    unfold isFiniteBits32
    rw [bne_iff_ne, ne_eq, ← UInt32.toNat_inj, hexp, h255]
    omega
  dsimp only; rw [ite_eq_left hFin]

theorem b32_add_rel (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hB : |numerical32 a + numerical32 b| ≤ 2) :
    (a.add b).Finite ∧
      |numerical32 (a.add b) - (numerical32 a + numerical32 b)| ≤ 1 / 4000000 := by
  have hF := (binary32_rounded_add a b ha hb (hB.trans (by norm_num))).1
  have hR := binary32_add_relative a b ha hb hF
  refine ⟨hF, hR.trans ?_⟩
  have hP : (1 : ℚ) / 2 ^ 150 ≤ 1 / 16777216 := by norm_num
  linarith

theorem b32_sub_rel (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hB : |numerical32 a - numerical32 b| ≤ 2) :
    (a.sub b).Finite ∧
      |numerical32 (a.sub b) - (numerical32 a - numerical32 b)| ≤ 1 / 4000000 := by
  have hNx : ModelNormalized Format.binary32 (decoded32 a) :=
    (model_unpack_format Format.binary32 (by decide) a.bits.toBitVec
      ((model_decoded32_finite a).mpr ha)).1
  have hNy : ModelNormalized Format.binary32 (decoded32 b) :=
    (model_unpack_format Format.binary32 (by decide) b.bits.toBitVec
      ((model_decoded32_finite b).mpr hb)).1
  have hOp := model_sub_dyadic_local Format.binary32 (decoded32 a) (decoded32 b) hNx hNy 2
    (hB.trans (by norm_num))
  have hErrLe : (2 : ℚ) ^ max ((2 : Int) + 1 - Format.binary32.mantissaBits)
      Format.binary32.minExponent / 2 ≤ 1 := by
    have hM : Format.binary32.mantissaBits = 24 := rfl
    have hE : Format.binary32.minExponent = -149 := rfl
    rw [hM, hE]; norm_num
  have hErr : |unpackedValue (Float.Model.UnpackedFloat.sub Format.binary32
      (decoded32 a) (decoded32 b)) - (numerical32 a - numerical32 b)| ≤ 1 :=
    hOp.2.trans hErrLe
  have hValB : |unpackedValue (Float.Model.UnpackedFloat.sub Format.binary32
      (decoded32 a) (decoded32 b))| ≤ (2 : ℚ) ^ (3 : Int) := by
    have hTri := abs_sub_abs_le_abs_sub
      (unpackedValue (Float.Model.UnpackedFloat.sub Format.binary32
        (decoded32 a) (decoded32 b)))
      (numerical32 a - numerical32 b)
    linarith [show (3 : ℚ) ≤ (2 : ℚ) ^ (3 : Int) by norm_num]
  have hFits : ModelFits Format.binary32
      (Float.Model.UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b)) :=
    model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hOp.1) 3
      (by decide) hValB
  have hDec := model_unpack_pack_normalized Format.binary32 _ hOp.1 hFits
  have hDec' : decoded32 (a.sub b) =
      Float.Model.UnpackedFloat.sub Format.binary32 (decoded32 a) (decoded32 b) := by
    change Float.Model.UnpackedFloat.unpack Format.binary32
      (Float.Model.UnpackedFloat.pack Format.binary32
        (Float.Model.UnpackedFloat.sub Format.binary32
          (Float32.Model.ofBits a.bits).unpack (Float32.Model.ofBits b.bits).unpack)) = _
    rw [model_ofBits32_decoded a ha, model_ofBits32_decoded b hb]
    exact hDec
  have hF : (a.sub b).Finite := (model_decoded32_finite (a.sub b)).mp
    (hDec' ▸ model_normalized_finite _ _ hOp.1)
  have hR := binary32_sub_relative a b ha hb hF
  refine ⟨hF, hR.trans ?_⟩
  have hP : (1 : ℚ) / 2 ^ 150 ≤ 1 / 16777216 := by norm_num
  linarith

theorem b32_mul_rel (a b : Binary32) (ha : a.Finite) (hb : b.Finite)
    (hB : |numerical32 a * numerical32 b| ≤ 2) :
    (a.mul b).Finite ∧
      |numerical32 (a.mul b) - numerical32 a * numerical32 b| ≤ 1 / 4000000 := by
  have hF := (binary32_rounded_mul a b ha hb (hB.trans (by norm_num))).1
  have hR := binary32_mul_relative a b ha hb hF
  refine ⟨hF, hR.trans ?_⟩
  have hP : (1 : ℚ) / 2 ^ 150 ≤ 1 / 16777216 := by norm_num
  linarith

theorem b32_mul_signedZero_eq (x z : Binary32) (hx : x.Finite)
    (hz : z = .zero ∨ z = ⟨0x80000000⟩) :
    x.mul z = .zero ∨ x.mul z = ⟨0x80000000⟩ := by
  have hzF : z.Finite := by rcases hz with rfl | rfl <;> decide
  have hzN : numerical32 z = 0 := by rcases hz with rfl | rfl <;> decide
  have hAbs : |numerical32 x * numerical32 z| ≤ 512 := by
    rw [hzN, mul_zero, abs_zero]; norm_num
  have hF := (binary32_rounded_mul x z hx hzF hAbs).1
  have hR := binary32_mul_roundNearestEven x z hx hzF hF
  rw [hzN, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hR
  have hNum0 : numerical32 (x.mul z) = 0 := by simpa using hR
  have hMag0 : (x.mul z).magnitude = 0 := by
    by_contra hNe
    have hK := le_antisymm
      ((numerical32_order (x.mul z) .zero hF b32_zero_fin).mp
        (le_of_eq (hNum0.trans b32_zero_num.symm)))
      ((numerical32_order .zero (x.mul z) b32_zero_fin hF).mp
        (le_of_eq (b32_zero_num.trans hNum0.symm)))
    rw [Binary32.key_eq_negative] at hK
    cases hN : (x.mul z).negative <;> rw [hN] at hK
    · rw [ite_eq_right Bool.false_ne_true] at hK; exact hNe (Int.ofNat.inj (hK.trans rfl))
    · rw [ite_eq_left rfl] at hK; change _ = (0 : Int) at hK; omega
  have hMod : (x.mul z).bits.toNat % 2 ^ 31 = 0 := by
    have hM : (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 := by decide
    have hA : ((x.mul z).bits &&& 0x7fffffff).toNat = 0 := hMag0
    rw [UInt32.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod] at hA; exact hA
  have hLt := (x.mul z).bits.toNat_lt
  have hCases : (x.mul z).bits.toNat = 0 ∨ (x.mul z).bits.toNat = 2 ^ 31 := by omega
  rcases hCases with h0 | h1
  · left; cases hE : x.mul z with
    | mk b => rw [hE] at h0; exact congrArg Binary32.mk (UInt32.toNat_inj.mp h0)
  · right; cases hE : x.mul z with
    | mk b => rw [hE] at h1; exact congrArg Binary32.mk (UInt32.toNat_inj.mp (h1.trans (by decide)))

theorem b32_add_signedZero_exact (x z : Binary32) (hx : x.Finite)
    (hxNe : numerical32 x ≠ 0) (hxB : |numerical32 x| ≤ 1024)
    (hz : z = .zero ∨ z = ⟨0x80000000⟩) :
    x.add z = x := by
  have hA := b32_add_signedZero_num x z hx hxB hz
  have hKeyEq : (x.add z).key = x.key := le_antisymm
    ((numerical32_order _ _ hA.1 hx).mp (le_of_eq hA.2))
    ((numerical32_order _ _ hx hA.1).mp (le_of_eq hA.2.symm))
  have hMagNe : x.magnitude ≠ 0 := fun hM => by
    have hK0 : x.key = 0 := by rw [Binary32.key_eq_negative, hM]; cases x.negative <;> rfl
    have hN0 : numerical32 x = 0 := le_antisymm
      (((numerical32_order x .zero hx b32_zero_fin).mpr (le_of_eq hK0)).trans
        (le_of_eq b32_zero_num))
      ((le_of_eq b32_zero_num.symm).trans
        ((numerical32_order .zero x b32_zero_fin hx).mpr (le_of_eq hK0.symm)))
    exact hxNe hN0
  have hNegMag : (x.add z).negative = x.negative ∧ (x.add z).magnitude = x.magnitude := by
    rw [Binary32.key_eq_negative, Binary32.key_eq_negative] at hKeyEq
    cases h1 : (x.add z).negative <;> cases h2 : x.negative <;> rw [h1, h2] at hKeyEq
    · exact ⟨rfl, Int.ofNat.inj hKeyEq⟩
    · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at hKeyEq; omega
    · exfalso; simp only [Bool.false_eq_true, ↓reduceIte] at hKeyEq; omega
    · exact ⟨rfl, by simp only [↓reduceIte] at hKeyEq; omega⟩
  cases hE1 : x.add z with | mk b1 =>
  cases hE2 : x with | mk b2 =>
  have hN1 : (Binary32.mk b1).negative = (Binary32.mk b2).negative := hE1 ▸ hE2 ▸ hNegMag.1
  have hM1 : (Binary32.mk b1).magnitude = (Binary32.mk b2).magnitude := hE1 ▸ hE2 ▸ hNegMag.2
  have hDiv : b1.toNat / 2 ^ 31 = b2.toNat / 2 ^ 31 := by
    have hLt1 := b1.toNat_lt; have hLt2 := b2.toNat_lt
    have hIff : (2 ^ 31 ≤ b1.toNat) ↔ (2 ^ 31 ≤ b2.toNat) := by
      change (Binary32.mk b1).Negative ↔ (Binary32.mk b2).Negative
      rw [← Binary32.negative_iff, ← Binary32.negative_iff, hN1]
    omega
  have hMod : b1.toNat % 2 ^ 31 = b2.toNat % 2 ^ 31 := by
    have hMask : (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 := by decide
    have h1 : (b1 &&& 0x7fffffff).toNat = b1.toNat % 2 ^ 31 := by
      rw [UInt32.toNat_and, hMask]; exact Nat.and_two_pow_sub_one_eq_mod _ 31
    have h2 : (b2 &&& 0x7fffffff).toNat = b2.toNat % 2 ^ 31 := by
      rw [UInt32.toNat_and, hMask]; exact Nat.and_two_pow_sub_one_eq_mod _ 31
    exact h1.symm.trans (hM1.trans h2)
  exact congrArg Binary32.mk (UInt32.toNat_inj.mp (by omega))

private theorem b32_saturate_unit_bounds (x : Binary32) (hx : x.Finite) :
    let y := x.saturate Binary32.one.negate Binary32.one
    y.Finite ∧ |numerical32 y| ≤ 1 := by
  dsimp only
  have hLoF : Binary32.one.negate.Finite := by decide
  have hLoN : numerical32 Binary32.one.negate = -1 := by
    rw [← perceivingNegOne32_eq]; exact b32_negOne_num
  have hNotNaN : x.isNaN = false := Binary32.finite_not_nan x hx
  rw [Binary32.saturate_eq_less, hNotNaN]
  simp only [Bool.false_or]
  by_cases hLo : x.less Binary32.one.negate = true
  · rw [ite_eq_left hLo]; exact ⟨hLoF, by rw [hLoN]; norm_num⟩
  · rw [ite_eq_right hLo]
    by_cases hHi : Binary32.one.less x = true
    · rw [ite_eq_left hHi]; exact ⟨b32_one_fin, by rw [b32_one_num]; norm_num⟩
    · rw [ite_eq_right hHi]
      have hGe : -1 ≤ numerical32 x := by
        rw [numerical32_less x _ hx hLoF, hLoN] at hLo
        exact not_lt.mp (of_decide_eq_false (Bool.eq_false_iff.mpr hLo))
      have hLe : numerical32 x ≤ 1 := by
        rw [numerical32_less _ x b32_one_fin hx, b32_one_num] at hHi
        exact not_lt.mp (of_decide_eq_false (Bool.eq_false_iff.mpr hHi))
      exact ⟨hx, abs_le.mpr ⟨hGe, hLe⟩⟩

theorem maxEmaNorm_bounds (g vNew : Binary32) :
    let u := maxEmaNorm defaultR2A2CapOps defaultNormMin g vNew
    u.Finite ∧ |numerical32 u| ≤ 1 := by
  dsimp only; unfold maxEmaNorm
  by_cases h : vNew.less defaultNormMin = true
  · rw [ite_eq_left h]; exact ⟨b32_zero_fin, by rw [b32_zero_num, abs_zero]; norm_num⟩
  · rw [ite_eq_right h]
    exact b32_saturate_unit_bounds _ (admitOp_finite _)

private theorem realTanh_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : realTanh x ≤ x := by
  have hDiff : ∀ t : ℝ, HasDerivAt (fun y => y - realTanh y)
      (1 - 4 / (Real.exp t + Real.exp (-t)) ^ 2) t := fun t => by
    have hE1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have hE2 : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-t)) t := by
      have hC := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      rw [mul_neg_one] at hC
      exact hC
    have hDenPos : 0 < Real.exp t + Real.exp (-t) := add_pos (Real.exp_pos t) (Real.exp_pos (-t))
    have hDiv := (hE1.sub hE2).div (hE1.add hE2) (ne_of_gt hDenPos)
    dsimp only [Pi.sub_apply, Pi.add_apply] at hDiv
    have hEqFn : realTanh = fun y => (Real.exp y - Real.exp (-y)) / (Real.exp y + Real.exp (-y)) :=
      funext fun y => rfl
    have hSimp : ((Real.exp t - -Real.exp (-t)) * (Real.exp t + Real.exp (-t)) -
        (Real.exp t - Real.exp (-t)) * (Real.exp t + -Real.exp (-t))) /
        (Real.exp t + Real.exp (-t)) ^ 2 = 4 / (Real.exp t + Real.exp (-t)) ^ 2 := by
      have hMul : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      congr 1; linear_combination 4 * hMul
    rw [hSimp] at hDiv
    exact (hasDerivAt_id t).sub (hEqFn ▸ hDiv)
  have hMono : Monotone (fun y : ℝ => y - realTanh y) := by
    refine monotone_of_deriv_nonneg (fun t => (hDiff t).differentiableAt) (fun t => ?_)
    rw [(hDiff t).deriv]
    have hMul : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hSq : 4 ≤ (Real.exp t + Real.exp (-t)) ^ 2 := by
      nlinarith [sq_nonneg (Real.exp t - Real.exp (-t)), hMul]
    have hPos : 0 < (Real.exp t + Real.exp (-t)) ^ 2 := by linarith
    have hLe : 4 / (Real.exp t + Real.exp (-t)) ^ 2 ≤ 1 := (div_le_one hPos).mpr hSq
    linarith
  have h0 := hMono hx
  dsimp only at h0
  have hRT0 : realTanh 0 = 0 := by unfold realTanh; simp
  rw [hRT0, sub_zero] at h0
  linarith

private theorem realTanh_abs_le (x : ℝ) : |realTanh x| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (realTanh_nonneg_of_nonneg hx), abs_of_nonneg hx]
    exact realTanh_le_self_of_nonneg hx
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    have h1 := realTanh_le_self_of_nonneg hnx
    rw [realTanh_odd] at h1
    have hNeg : realTanh x ≤ 0 := by
      have := realTanh_nonneg_of_nonneg hnx; rw [realTanh_odd] at this; linarith
    rw [abs_of_nonpos hNeg, abs_of_nonpos hx]
    linarith

private theorem realSigmoid_le_half_add_quarter (x : ℝ) :
    realSigmoid x ≤ 1 / 2 + |x| / 4 := by
  have hPosCase : ∀ t : ℝ, 0 ≤ t → realSigmoid t ≤ 1 / 2 + t / 4 := by
    intro t ht
    have hDiff : ∀ u : ℝ, HasDerivAt (fun y => 1 / 2 + y / 4 - realSigmoid y)
        (1 / 4 - Real.exp (-u) / (1 + Real.exp (-u)) ^ 2) u := fun u => by
      have hE : HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-u)) u := by
        have hC := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
        rw [mul_neg_one] at hC
        exact hC
      have hDenPos : 0 < 1 + Real.exp (-u) := add_pos zero_lt_one (Real.exp_pos (-u))
      have hS := (hasDerivAt_const u (1 : ℝ)).div ((hasDerivAt_const u (1 : ℝ)).add hE)
        (ne_of_gt hDenPos)
      dsimp only [Pi.add_apply] at hS
      have hEqFn : realSigmoid = fun y => 1 / (1 + Real.exp (-y)) := funext realSigmoid_eq_div
      have hSimp : (0 * (1 + Real.exp (-u)) - 1 * (0 + -Real.exp (-u))) /
          (1 + Real.exp (-u)) ^ 2 = Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 := by ring
      rw [hSimp] at hS
      have hLin : HasDerivAt (fun y : ℝ => 1 / 2 + y / 4) (1 / 4) u := by
        have hL := (hasDerivAt_const u (1 / 2 : ℝ)).add ((hasDerivAt_id u).div_const 4)
        rw [zero_add] at hL; exact hL
      exact hLin.sub (hEqFn ▸ hS)
    have hMono : Monotone (fun y : ℝ => 1 / 2 + y / 4 - realSigmoid y) := by
      refine monotone_of_deriv_nonneg (fun u => (hDiff u).differentiableAt) (fun u => ?_)
      rw [(hDiff u).deriv]
      have hSq : 4 * Real.exp (-u) ≤ (1 + Real.exp (-u)) ^ 2 := by
        nlinarith [sq_nonneg (1 - Real.exp (-u))]
      have hPos : 0 < (1 + Real.exp (-u)) ^ 2 :=
        sq_pos_of_pos (add_pos zero_lt_one (Real.exp_pos _))
      have hLe : Real.exp (-u) / (1 + Real.exp (-u)) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hPos (by norm_num : (0 : ℝ) < 4)]; linarith
      linarith
    have h0 := hMono ht
    dsimp only at h0
    have hSig0 : realSigmoid 0 = 1 / 2 := by
      rw [realSigmoid_eq_div, neg_zero, Real.exp_zero]; norm_num
    rw [hSig0] at h0; linarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact hPosCase x hx
  · have hSigLe : realSigmoid x ≤ 1 / 2 := by
      have hSig0 : realSigmoid 0 = 1 / 2 := by
        rw [realSigmoid_eq_div, neg_zero, Real.exp_zero]; norm_num
      rw [← hSig0]; exact realSigmoid_strictMono.monotone hx
    have hAbsNn : 0 ≤ |x| / 4 := div_nonneg (abs_nonneg x) (by norm_num)
    linarith

private theorem ulp32_le_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) :
    ulp Format.binary32 y ≤ (2 : ℝ) ^ (-23 : Int) := by
  rw [← ulp_abs]
  have h1 := ulp_mono Format.binary32 (abs_nonneg y)
    (hy.trans (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ (0 : Int)))
  rw [ulp_zpow] at h1
  have hTgt : Format.binary32.targetExponent (0 + 1) = -23 := by decide
  rw [hTgt] at h1; exact h1

private theorem portable_tanh_abs_bound (x : Binary32) (hx : x.Finite) :
    (Portable.tanh x).Finite ∧
      |numerical32 (Portable.tanh x)| ≤ |numerical32 x| + 1 / 4000000 := by
  have hE := tanh_error_one_ulp x hx
  have hB := tanh_bounds x hx
  have hAbs1 : |(numerical32 (Portable.tanh x) : ℝ)| ≤ 1 := by
    rw [abs_le]; exact ⟨by exact_mod_cast hB.1, by exact_mod_cast hB.2⟩
  have hUlp := ulp32_le_of_abs_le_one hAbs1
  have hTanh := realTanh_abs_le (numerical32 x : ℝ)
  have hTri : |(numerical32 (Portable.tanh x) : ℝ)| ≤
      |realTanh (numerical32 x : ℝ)| +
        |(numerical32 (Portable.tanh x) : ℝ) - realTanh (numerical32 x : ℝ)| := by
    have := abs_sub_abs_le_abs_sub (numerical32 (Portable.tanh x) : ℝ)
      (realTanh (numerical32 x : ℝ))
    linarith
  have hPow : (2 : ℝ) ^ (-23 : Int) ≤ 1 / 4000000 := by norm_num
  have hErrQ : |(numerical32 (Portable.tanh x) : ℝ) - realTanh (numerical32 x : ℝ)| ≤
      1 / 4000000 := (hE.2.trans hUlp).trans hPow
  have hReal : |(numerical32 (Portable.tanh x) : ℝ)| ≤
      |(numerical32 x : ℝ)| + 1 / 4000000 := by
    linarith
  refine ⟨hE.1, Rat.cast_le (K := ℝ).mp ?_⟩
  simpa only [Rat.cast_abs, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hReal

private theorem portable_sigmoid_abs_bound (x : Binary32) (hx : x.Finite) :
    (Portable.sigmoid x).Finite ∧
      0 ≤ numerical32 (Portable.sigmoid x) ∧
      numerical32 (Portable.sigmoid x) ≤ 1 / 2 + |numerical32 x| / 4 + 1 / 4000000 := by
  have hE := sigmoid_error_one_ulp x hx
  have hB := sigmoid_bounds x hx
  have hSigNn : (0 : ℝ) ≤ numerical32 (Portable.sigmoid x) := by exact_mod_cast hB.1
  have hAbs1 : |(numerical32 (Portable.sigmoid x) : ℝ)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith, by exact_mod_cast hB.2⟩
  have hUlp := ulp32_le_of_abs_le_one hAbs1
  have hSig := realSigmoid_le_half_add_quarter (numerical32 x : ℝ)
  have hPow : (2 : ℝ) ^ (-23 : Int) ≤ 1 / 4000000 := by norm_num
  have hErrQ : |(numerical32 (Portable.sigmoid x) : ℝ) - realSigmoid (numerical32 x : ℝ)| ≤
      1 / 4000000 := (hE.2.trans hUlp).trans hPow
  have hReal : (numerical32 (Portable.sigmoid x) : ℝ) ≤
      1 / 2 + |(numerical32 x : ℝ)| / 4 + 1 / 4000000 := by
    have hDiff := le_abs_self
      ((numerical32 (Portable.sigmoid x) : ℝ) - realSigmoid (numerical32 x : ℝ))
    linarith
  refine ⟨hE.1, hB.1, Rat.cast_le (K := ℝ).mp ?_⟩
  simpa only [Rat.cast_abs, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hReal

theorem perc_exp_le_etaBias (b : Binary32) (hbF : b.Finite)
    (hbLo : -(3 : ℚ) ≤ numerical32 b) (hbHi : numerical32 b ≤ -(268 / 100)) :
    let a := stepSize32 b
    a.Finite ∧ 0 ≤ numerical32 a ∧ numerical32 a ≤ 8 / 100 ∧
      defaultEtaBias.less a = false := by
  dsimp only; unfold stepSize32
  have hAdmit : ∀ x : Binary32, admit32 x = admitOp defaultR2A2CapOps x := fun _ => rfl
  rw [hAdmit, hAdmit, admitOp_eq_self b hbF]
  have hKeyLt : b.key ≤ 0x42b17217 := by
    have hO : (⟨0x42b17217⟩ : Binary32).Finite := by decide
    have hON : numerical32 (⟨0x42b17217⟩ : Binary32) = 11629079 / 131072 := by
      change (1 : ℚ) * 11629079 * (2 : ℚ) ^ (-17 : Int) = 11629079 / 131072; norm_num
    exact (numerical32_order b ⟨0x42b17217⟩ hbF hO).mp (hbHi.trans (by rw [hON]; norm_num))
  have hE := exp_error b hbF hKeyLt
  rw [admitOp_eq_self _ hE.1]
  have hExpPos : 0 < Real.exp (numerical32 b : ℝ) := Real.exp_pos _
  have hPow13 : (13 : ℝ) < Real.exp (268 / 100 : ℝ) := by
    have h1 : (1 + 67 / 800 : ℝ) ≤ Real.exp (67 / 800) := by
      have := Real.add_one_le_exp (67 / 800 : ℝ); linarith
    have h32 : (1 + 67 / 800 : ℝ) ^ 32 ≤ (Real.exp (67 / 800)) ^ 32 :=
      pow_le_pow_left₀ (by norm_num) h1 32
    have hMul : (Real.exp (67 / 800 : ℝ)) ^ 32 = Real.exp (268 / 100 : ℝ) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have hNum : (13 : ℝ) < (1 + 67 / 800 : ℝ) ^ 32 := by norm_num
    linarith
  have hExpLe : Real.exp (numerical32 b : ℝ) ≤ 1 / 13 := by
    have hBReal : (numerical32 b : ℝ) ≤ -(268 / 100) := by
      have hC := Rat.cast_le (K := ℝ).mpr hbHi
      simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] using hC
    have h1 := Real.exp_le_exp.mpr hBReal
    rw [Real.exp_neg] at h1
    have hInv : (Real.exp (268 / 100 : ℝ))⁻¹ ≤ 1 / 13 := by
      rw [one_div]; exact inv_anti₀ (by norm_num : (0 : ℝ) < 13) (le_of_lt hPow13)
    exact h1.trans hInv
  have hExpGe : (1 / 64 : ℝ) ≤ Real.exp (numerical32 b : ℝ) := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
      have := Real.add_one_le_exp (-(1 / 2) : ℝ); linarith
    have h6 : (1 / 2 : ℝ) ^ 6 ≤ (Real.exp (-(1 / 2))) ^ 6 :=
      pow_le_pow_left₀ (by norm_num) h1 6
    have hMul : (Real.exp (-(1 / 2) : ℝ)) ^ 6 = Real.exp (-3) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    have hBReal : (-3 : ℝ) ≤ numerical32 b := by
      have hC := Rat.cast_le (K := ℝ).mpr hbLo
      simpa only [Rat.cast_neg, Rat.cast_ofNat] using hC
    have hMono := Real.exp_le_exp.mpr hBReal
    have hNum : (1 / 64 : ℝ) = (1 / 2 : ℝ) ^ 6 := by norm_num
    linarith
  have hUlpExp : ulp Format.binary32 (Real.exp (numerical32 b : ℝ)) ≤ (2 : ℝ) ^ (-23 : Int) :=
    ulp32_le_of_abs_le_one (by rw [abs_of_pos hExpPos]; linarith)
  have hErrLe : |(numerical32 (Portable.exp b) : ℝ) - Real.exp (numerical32 b : ℝ)| ≤
      (2 : ℝ) ^ (-23 : Int) := by
    have hHalf : (1 / 2 + (2 : ℝ) ^ (-15 : Int)) ≤ 1 := by norm_num
    have hU := hE.2.1
    nlinarith [ulp_pos Format.binary32 (Real.exp (numerical32 b : ℝ))]
  have hP : (2 : ℝ) ^ (-23 : Int) ≤ 1 / 1000 := by norm_num
  have hErrQ :
      |(numerical32 (Portable.exp b) : ℝ) - Real.exp (numerical32 b : ℝ)| ≤ 1 / 1000 :=
    hErrLe.trans hP
  have hHiReal : (numerical32 (Portable.exp b) : ℝ) ≤ 79 / 1000 := by
    have := le_abs_self ((numerical32 (Portable.exp b) : ℝ) - Real.exp (numerical32 b : ℝ))
    linarith
  have hLoReal : (0 : ℝ) ≤ numerical32 (Portable.exp b) := by
    have := neg_le_abs ((numerical32 (Portable.exp b) : ℝ) - Real.exp (numerical32 b : ℝ))
    linarith
  have hHiQ : numerical32 (Portable.exp b) ≤ 79 / 1000 :=
    Rat.cast_le (K := ℝ).mp (by simpa only [Rat.cast_div, Rat.cast_ofNat] using hHiReal)
  have hLoQ : 0 ≤ numerical32 (Portable.exp b) :=
    Rat.cast_le (K := ℝ).mp (by simpa only [Rat.cast_zero] using hLoReal)
  have hNotLt : defaultEtaBias.less (Portable.exp b) = false := by
    rw [numerical32_less defaultEtaBias _ defaultEtaBias_fin hE.1, defaultEtaBias_num]
    exact decide_eq_false (not_lt.mpr (hHiQ.trans (by norm_num)))
  exact ⟨hE.1, hLoQ, hHiQ.trans (by norm_num), hNotLt⟩

def percSupport (i : Nat) : Bool :=
  (32 ≤ i && i < 36) || (48 ≤ i && i < 52)

def percPCnt (u : Nat) : Nat :=
  ((List.range 8).filter fun k => percSupport ((u * 17 + k * 5) % 64)).length

def percQCnt (u : Nat) : Nat :=
  ((List.range 8).filter fun k => percSupport ((u * 17 + (8 + k) * 5) % 64)).length

def percB0 (u : Nat) : ℚ :=
  if u % 2 = 0 then ((percPCnt u : ℚ) / 5) * ((percQCnt u : ℚ) / 5)
  else ((percPCnt u : ℚ) / 5) * (1 / 2 + (percQCnt u : ℚ) / 20)

def percB5 (u : Nat) : ℚ :=
  if u % 2 = 0 then ((percPCnt u : ℚ) / 5) * ((percQCnt u : ℚ) / 5)
  else ((percPCnt u : ℚ) / 5 + 1 / 50) * (1 / 2 + (percQCnt u : ℚ) / 20 + 1 / 200)

private def percB0Num (u : Nat) : Nat :=
  if u % 2 = 0 then 4 * percPCnt u * percQCnt u
  else percPCnt u * (10 + percQCnt u)

private def percB5Num (u : Nat) : Nat :=
  if u % 2 = 0 then 400 * percPCnt u * percQCnt u
  else (10 * percPCnt u + 1) * (101 + 10 * percQCnt u)

private theorem percB0_eq_num (u : Nat) : percB0 u = (percB0Num u : ℚ) / 100 := by
  unfold percB0 percB0Num; split <;> push_cast <;> ring

private theorem percB5_eq_num (u : Nat) : percB5 u = (percB5Num u : ℚ) / 10000 := by
  unfold percB5 percB5Num; split <;> push_cast <;> ring

theorem percB0_nonneg (u : Nat) : 0 ≤ percB0 u := by
  unfold percB0; split <;> positivity

theorem percB5_nonneg (u : Nat) : 0 ≤ percB5 u := by
  unfold percB5; split <;> positivity

private theorem perc_counts_le_two :
    (List.range 64).all (fun u => decide (percPCnt u ≤ 2 ∧ percQCnt u ≤ 2)) = true := by
  decide

private theorem percPCnt_le_two {u : Nat} (hu : u < 64) : percPCnt u ≤ 2 := by
  have h := List.all_eq_true.mp perc_counts_le_two u (List.mem_range.mpr hu)
  exact (of_decide_eq_true h).1

private theorem percQCnt_le_two {u : Nat} (hu : u < 64) : percQCnt u ≤ 2 := by
  have h := List.all_eq_true.mp perc_counts_le_two u (List.mem_range.mpr hu)
  exact (of_decide_eq_true h).2

theorem percB0_le_one {u : Nat} (hu : u < 64) : percB0 u ≤ 1 := by
  have hp : (percPCnt u : ℚ) ≤ 2 := Nat.cast_le.mpr (percPCnt_le_two hu)
  have hq : (percQCnt u : ℚ) ≤ 2 := Nat.cast_le.mpr (percQCnt_le_two hu)
  have hp0 : (0 : ℚ) ≤ percPCnt u := Nat.cast_nonneg _
  have hq0 : (0 : ℚ) ≤ percQCnt u := Nat.cast_nonneg _
  unfold percB0; split <;> nlinarith

theorem percB5_le_one {u : Nat} (hu : u < 64) : percB5 u ≤ 1 := by
  have hp : (percPCnt u : ℚ) ≤ 2 := Nat.cast_le.mpr (percPCnt_le_two hu)
  have hq : (percQCnt u : ℚ) ≤ 2 := Nat.cast_le.mpr (percQCnt_le_two hu)
  have hp0 : (0 : ℚ) ≤ percPCnt u := Nat.cast_nonneg _
  have hq0 : (0 : ℚ) ≤ percQCnt u := Nat.cast_nonneg _
  unfold percB5; split <;> nlinarith

theorem percB0_pos_ge {u : Nat} (hNe : percB0 u ≠ 0) :
    (1 / 25 : ℚ) ≤ percB0 u := by
  unfold percB0 at hNe ⊢
  by_cases hEv : u % 2 = 0
  · rw [ite_eq_left hEv] at hNe ⊢
    have hpPos : 1 ≤ percPCnt u := by
      by_contra h0; push Not at h0
      have hp0 : percPCnt u = 0 := by omega
      rw [hp0] at hNe; simp at hNe
    have hqPos : 1 ≤ percQCnt u := by
      by_contra h0; push Not at h0
      have hq0 : percQCnt u = 0 := by omega
      rw [hq0] at hNe; simp at hNe
    have hpQ : (1 : ℚ) ≤ percPCnt u := Nat.cast_le.mpr hpPos
    have hqQ : (1 : ℚ) ≤ percQCnt u := Nat.cast_le.mpr hqPos
    nlinarith
  · rw [ite_eq_right hEv] at hNe ⊢
    have hpPos : 1 ≤ percPCnt u := by
      by_contra h0; push Not at h0
      have hp0 : percPCnt u = 0 := by omega
      rw [hp0] at hNe; simp at hNe
    have hpQ : (1 : ℚ) ≤ percPCnt u := Nat.cast_le.mpr hpPos
    have hq0 : (0 : ℚ) ≤ percQCnt u := Nat.cast_nonneg _
    nlinarith

private theorem foldl_nat_div_eq (f : Nat → Nat) (d : ℚ) :
    ∀ (xs : List Nat) (accN : Nat) (accQ : ℚ),
      accQ = (accN : ℚ) / d →
      xs.foldl (fun a u => a + (f u : ℚ) / d) accQ =
        ((xs.foldl (fun a u => a + f u) accN : Nat) : ℚ) / d := by
  intro xs
  induction xs with
  | nil => intro accN accQ h; exact h
  | cons x xs ih =>
    intro accN accQ h
    simp only [List.foldl_cons]
    exact ih (accN + f x) (accQ + (f x : ℚ) / d) (by rw [h, Nat.cast_add]; ring)

private theorem perc_sumProdNum_le :
    (List.range 64).foldl (fun acc u => acc + percB0Num u * percB5Num u) 0 ≤ 650000 := by
  decide

private theorem perc_b0Num_sum_le :
    (List.range 64).foldl (fun acc u => acc + percB0Num u) 0 ≤ 2000 := by
  decide

theorem perc_sumProd_le :
    (List.range 64).foldl (fun acc u => acc + percB0 u * percB5 u) 0 ≤ 65 / 100 := by
  have hEq : (List.range 64).foldl (fun acc u => acc + percB0 u * percB5 u) 0 =
      (List.range 64).foldl (fun acc u => acc + ((percB0Num u * percB5Num u : Nat) : ℚ) / 1000000)
        0 := by
    congr 1; funext acc u
    rw [percB0_eq_num, percB5_eq_num, Nat.cast_mul]; ring
  rw [hEq, foldl_nat_div_eq (fun u => percB0Num u * percB5Num u) 1000000 _ 0 0 (by norm_num)]
  have hQ :
      (((List.range 64).foldl (fun acc u => acc + percB0Num u * percB5Num u) 0 : Nat) : ℚ) ≤
      650000 := Nat.cast_le.mpr perc_sumProdNum_le
  linarith

theorem perc_b0_sum_le :
    (List.range 64).foldl (fun acc u => acc + percB0 u) 0 ≤ 20 := by
  have hEq : (List.range 64).foldl (fun acc u => acc + percB0 u) 0 =
      (List.range 64).foldl (fun acc u => acc + (percB0Num u : ℚ) / 100) 0 := by
    congr 1; funext acc u; rw [percB0_eq_num]
  rw [hEq, foldl_nat_div_eq percB0Num 100 _ 0 0 (by norm_num)]
  have hQ : (((List.range 64).foldl (fun acc u => acc + percB0Num u) 0 : Nat) : ℚ) ≤
      2000 := Nat.cast_le.mpr perc_b0Num_sum_le
  linarith

theorem encodeObs_perc (signPos : Bool) :
    let obs := if signPos then perceivingPlusObs else perceivingMinusObs
    let enc := (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps
      (Config.forWire perceivingProbeWireInterface) obs).val
    ∀ i, getB32 enc i =
      if 32 ≤ i ∧ i < 36 then (if signPos then cPos32 else cNeg32)
      else if 48 ≤ i ∧ i < 52 then cPos32
      else .zero := by
  dsimp only
  let obs := if signPos then perceivingPlusObs else perceivingMinusObs
  let vScal : Binary32 := if signPos then Binary32.one else perceivingNegOne32
  have hTok : obs.tokens = [] := by cases signPos <;> rfl
  have hMask : ∀ j : Fin 4, obs.scalarMask.get j = true := fun j => by
    cases signPos <;> simp [obs, perceivingPlusObs, perceivingMinusObs, Vector.get]
  have hVal : ∀ j : Fin 4, (obs.scalars.get j).value = vScal := fun j => by
    cases signPos <;> simp [obs, vScal, perceivingPlusObs, perceivingMinusObs, Vector.get]
  have hRep : ∀ m (v : Binary64), (replicateArrayCosted m v).val = Array.replicate m v :=
    fun m v => by
      unfold replicateArrayCosted
      simp only [costedBind_val, CostedWith.replicate_val, CostedWith.pure_val]; rfl
  let wVal : Binary64 := PortableTrig.zero64.add (Conversion.widen vScal)
  let wOne : Binary64 := PortableTrig.zero64.add PortableTrig.one64
  have hScalStep : ∀ (rem i : Nat) (acc : Array Binary64 × Array Binary64),
      i + rem = 4 → acc.1.size = 16 → acc.2.size = 16 →
      (∀ k, k < 16 → (h : k < acc.1.size) →
        acc.1[k]'h = if k < i then wVal else PortableTrig.zero64) →
      (∀ k, k < 16 → (h : k < acc.2.size) →
        acc.2[k]'h = if k < i then wOne else PortableTrig.zero64) →
      let res := foldNatRec rem i acc (fun a j =>
        if hI : j < 4 then
          let idx : Fin 4 := ⟨j, hI⟩
          if obs.scalarMask.get idx = true then
            let b := j % 16
            let vArr := if h : b < a.1.size then
              a.1.set b ((a.1[b]'h).add (Conversion.widen (obs.scalars.get idx).value)) h
            else a.1
            let mArr := if h : b < a.2.size then
              a.2.set b ((a.2[b]'h).add PortableTrig.one64) h
            else a.2
            (vArr, mArr)
          else a
        else a)
      res.1.size = 16 ∧ res.2.size = 16 ∧
      (∀ k, k < 16 → (h : k < res.1.size) →
        res.1[k]'h = if k < 4 then wVal else PortableTrig.zero64) ∧
      (∀ k, k < 16 → (h : k < res.2.size) →
        res.2[k]'h = if k < 4 then wOne else PortableTrig.zero64) := by
    intro rem
    induction rem with
    | zero =>
      intro i acc hSum hS1 hS2 hA1 hA2
      have hi4 : i = 4 := by omega
      subst hi4; exact ⟨hS1, hS2, hA1, hA2⟩
    | succ rem ih =>
      intro i acc hSum hS1 hS2 hA1 hA2
      unfold foldNatRec; dsimp only
      have hi4 : i < 4 := by omega
      have hMod : i % 16 = i := Nat.mod_eq_of_lt (by omega)
      rw [dite_eq_left hi4, ite_eq_left (hMask ⟨i, hi4⟩), hVal ⟨i, hi4⟩]
      simp only [hMod]
      have hI1 : i < acc.1.size := by omega
      have hI2 : i < acc.2.size := by omega
      simp only [hI1, hI2, ↓reduceDIte]
      have hCur1 : acc.1[i]'hI1 = PortableTrig.zero64 := by
        have := hA1 i (by omega) hI1; simpa only [lt_irrefl, ↓reduceIte] using this
      have hCur2 : acc.2[i]'hI2 = PortableTrig.zero64 := by
        have := hA2 i (by omega) hI2; simpa only [lt_irrefl, ↓reduceIte] using this
      refine ih (i + 1) _ (by omega) (by rw [Array.size_set]; exact hS1)
        (by rw [Array.size_set]; exact hS2) (fun k hk hK1 => ?_) (fun k hk hK2 => ?_)
      · by_cases hEq : k = i
        · subst hEq; rw [Array.getElem_set_self, hCur1, ite_eq_left (by omega)]
        · have hK1' : k < acc.1.size := by rw [Array.size_set] at hK1; exact hK1
          rw [Array.getElem_set_ne hI1 hK1' (Ne.symm hEq), hA1 k hk hK1']
          by_cases hLt : k < i
          · rw [ite_eq_left hLt, ite_eq_left (by omega)]
          · rw [ite_eq_right hLt, ite_eq_right (by omega)]
      · by_cases hEq : k = i
        · subst hEq; rw [Array.getElem_set_self, hCur2, ite_eq_left (by omega)]
        · have hK2' : k < acc.2.size := by rw [Array.size_set] at hK2; exact hK2
          rw [Array.getElem_set_ne hI2 hK2' (Ne.symm hEq), hA2 k hk hK2']
          by_cases hLt : k < i
          · rw [ite_eq_left hLt, ite_eq_left (by omega)]
          · rw [ite_eq_right hLt, ite_eq_right (by omega)]
  have hScal := hScalStep 4 0
    (Array.replicate 16 PortableTrig.zero64, Array.replicate 16 PortableTrig.zero64)
    rfl (by simp) (by simp)
    (fun k _ _ => by simp only [Array.getElem_replicate, Nat.not_lt_zero, ↓reduceIte])
    (fun k _ _ => by simp only [Array.getElem_replicate, Nat.not_lt_zero, ↓reduceIte])
  have hNW : admitOp defaultR2A2CapOps (Acorn.R2A2Cap.narrowTanh64 wVal) =
      if signPos then cPos32 else cNeg32 := by
    cases signPos <;> dsimp only [wVal, vScal]
    · exact cNeg32_eq_narrow
    · exact cPos32_eq_narrow
  have hPushFn : ∀ (f : Nat → Binary32) (rem i : Nat) (acc : Array Binary32),
      i + rem = 64 → acc.size = i →
      (∀ k, k < i → getB32 acc k = f k) →
      ∀ k, getB32 (foldNatRec rem i acc fun out j => out.push (f j)) k =
        if k < 64 then f k else .zero := by
    intro f rem
    induction rem with
    | zero =>
      intro i acc hSum hSz hPre k
      have hi64 : i = 64 := by omega
      subst hi64
      unfold foldNatRec
      by_cases hk : k < 64
      · rw [ite_eq_left hk]; exact hPre k hk
      · rw [ite_eq_right hk]; unfold getB32; rw [dite_eq_right (by omega)]
    | succ rem ih =>
      intro i acc hSum hSz hPre k
      unfold foldNatRec; dsimp only
      refine ih (i + 1) (acc.push (f i)) (by omega) (by rw [Array.size_push, hSz])
        (fun j hj => ?_) k
      unfold getB32
      have hPSz : j < (acc.push (f i)).size := by rw [Array.size_push, hSz]; omega
      rw [dite_eq_left hPSz]
      by_cases hLt : j < i
      · rw [Array.getElem_push_lt (by omega)]
        have hp := hPre j hLt; unfold getB32 at hp; rwa [dite_eq_left (by omega)] at hp
      · have hEq : j = i := by omega
        subst hEq; simp only [Array.getElem_push, hSz, lt_irrefl, ↓reduceDIte]
  intro i
  change getB32 (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps
    (Config.forWire perceivingProbeWireInterface) obs).val i = _
  unfold Acorn.R2A2Cap.encodeObsCosted
  have hMax32 : max 1 32 = 32 := rfl
  have hMax16 : max 1 16 = 16 := rfl
  simp only [costedBind_val, CostedWith.foldl_val, CostedWith.op_val, hRep, hTok, List.foldl_nil,
    cfgForWire_tokenBuckets, cfgForWire_scalarBuckets, cfgForWire_obsDim, hMax32, hMax16]
  rw [foldNatCosted_val, foldNatCosted_val]; unfold foldNat
  simp only [CostedWith.op_val]
  set sp := foldNatRec 4 0
    (Array.replicate 16 PortableTrig.zero64, Array.replicate 16 PortableTrig.zero64)
    (fun a j =>
      if hI : j < 4 then
        let idx : Fin 4 := ⟨j, hI⟩
        if obs.scalarMask.get idx = true then
          let b := j % 16
          let vArr := if h : b < a.1.size then
            a.1.set b ((a.1[b]'h).add (Conversion.widen (obs.scalars.get idx).value)) h
          else a.1
          let mArr := if h : b < a.2.size then
            a.2.set b ((a.2[b]'h).add PortableTrig.one64) h
          else a.2
          (vArr, mArr)
        else a
      else a)
  have hSp1 : sp.1.size = 16 := hScal.1
  have hSp2 : sp.2.size = 16 := hScal.2.1
  have hEntry : ∀ j, j < 64 →
      admitOp defaultR2A2CapOps (Acorn.R2A2Cap.narrowTanh64
        (if hTok : j < (Array.replicate 32 PortableTrig.zero64).size then
          (Array.replicate 32 PortableTrig.zero64)[j]'hTok
         else if hVal : j - (Array.replicate 32 PortableTrig.zero64).size < sp.1.size then
          sp.1[j - (Array.replicate 32 PortableTrig.zero64).size]'hVal
         else
          let mIdx := j - ((Array.replicate 32 PortableTrig.zero64).size + sp.1.size)
          if hM : mIdx < sp.2.size then sp.2[mIdx]'hM else PortableTrig.zero64)) =
      (if 32 ≤ j ∧ j < 36 then (if signPos then cPos32 else cNeg32)
       else if 48 ≤ j ∧ j < 52 then cPos32 else .zero) := by
    intro j hj
    have hSz32 : (Array.replicate 32 PortableTrig.zero64).size = 32 := by simp
    by_cases h1 : j < 32
    · have h1' : j < (Array.replicate 32 PortableTrig.zero64).size := by omega
      rw [dite_eq_left h1', Array.getElem_replicate, narrowTanh_zero_eq,
        ite_eq_right (by omega), ite_eq_right (by omega)]
    · have h1' : ¬ j < (Array.replicate 32 PortableTrig.zero64).size := by omega
      rw [dite_eq_right h1']
      by_cases h2 : j < 48
      · have h2' : j - (Array.replicate 32 PortableTrig.zero64).size < sp.1.size := by
          rw [hSz32, hSp1]; omega
        rw [dite_eq_left h2']
        have hGet : sp.1[j - 32]'(by rw [hSp1]; omega) =
            if j - 32 < 4 then wVal else PortableTrig.zero64 :=
          hScal.2.2.1 (j - 32) (by omega) (by rw [hSp1]; omega)
        have hIdxEq : j - (Array.replicate 32 PortableTrig.zero64).size = j - 32 := by rw [hSz32]
        simp only [hIdxEq]
        rw [hGet]
        by_cases h3 : j < 36
        · rw [ite_eq_left (by omega : j - 32 < 4), hNW,
            ite_eq_left (by omega : 32 ≤ j ∧ j < 36)]
        · rw [ite_eq_right (by omega : ¬ j - 32 < 4), narrowTanh_zero_eq,
            ite_eq_right (by omega : ¬ (32 ≤ j ∧ j < 36)),
            ite_eq_right (by omega : ¬ (48 ≤ j ∧ j < 52))]
      · have h2' : ¬ j - (Array.replicate 32 PortableTrig.zero64).size < sp.1.size := by
          rw [hSz32, hSp1]; omega
        rw [dite_eq_right h2']
        have h3' : j - ((Array.replicate 32 PortableTrig.zero64).size + sp.1.size) < sp.2.size := by
          rw [hSz32, hSp1, hSp2]; omega
        rw [dite_eq_left h3']
        have hGet : sp.2[j - 48]'(by rw [hSp2]; omega) =
            if j - 48 < 4 then wOne else PortableTrig.zero64 :=
          hScal.2.2.2 (j - 48) (by omega) (by rw [hSp2]; omega)
        have hIdxEq : j - ((Array.replicate 32 PortableTrig.zero64).size + sp.1.size) = j - 48 := by
          rw [hSz32, hSp1]
        simp only [hIdxEq]
        rw [hGet]
        by_cases h4 : j < 52
        · rw [ite_eq_left (by omega), cPos32_eq_narrow_one64, ite_eq_right (by omega),
            ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega), narrowTanh_zero_eq, ite_eq_right (by omega),
            ite_eq_right (by omega)]
  have hRes := hPushFn (fun j => admitOp defaultR2A2CapOps (Acorn.R2A2Cap.narrowTanh64
    (if hTok : j < (Array.replicate 32 PortableTrig.zero64).size then
      (Array.replicate 32 PortableTrig.zero64)[j]'hTok
     else if hVal : j - (Array.replicate 32 PortableTrig.zero64).size < sp.1.size then
      sp.1[j - (Array.replicate 32 PortableTrig.zero64).size]'hVal
     else
      let mIdx := j - ((Array.replicate 32 PortableTrig.zero64).size + sp.1.size)
      if hM : mIdx < sp.2.size then sp.2[mIdx]'hM else PortableTrig.zero64)))
    64 0 (Array.mkEmpty 64) rfl rfl (fun _ hk => absurd hk (Nat.not_lt_zero _)) i
  rw [hRes]
  by_cases hi : i < 64
  · rw [ite_eq_left hi]; exact hEntry i hi
  · rw [ite_eq_right hi, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem percObs_support_bounds (signPos : Bool) (i : Nat) :
    let enc := (Acorn.R2A2Cap.encodeObsCosted defaultR2A2CapOps
      (Config.forWire perceivingProbeWireInterface)
      (if signPos then perceivingPlusObs else perceivingMinusObs)).val
    (getB32 enc i).Finite ∧
      (percSupport i = false → getB32 enc i = .zero) ∧
      |numerical32 (getB32 enc i)| ≤ 77 / 100 := by
  dsimp only
  rw [encodeObs_perc signPos i]
  by_cases h1 : 32 ≤ i ∧ i < 36
  · rw [ite_eq_left h1]
    have hSup : percSupport i = true := by unfold percSupport; simp [h1.1, h1.2]
    refine ⟨by cases signPos <;> [exact cNeg32_fin; exact cPos32_fin],
      fun hF => by rw [hSup] at hF; exact Bool.noConfusion hF, ?_⟩
    cases signPos
    · simp only [Bool.false_eq_true, ↓reduceIte, cNeg32_num]; norm_num
    · simp only [↓reduceIte, cPos32_num]; norm_num
  · rw [ite_eq_right h1]
    by_cases h2 : 48 ≤ i ∧ i < 52
    · rw [ite_eq_left h2]
      have hSup : percSupport i = true := by unfold percSupport; simp [h2.1, h2.2]
      refine ⟨cPos32_fin, fun hF => by rw [hSup] at hF; exact Bool.noConfusion hF, ?_⟩
      rw [cPos32_num]; norm_num
    · rw [ite_eq_right h2]
      exact ⟨b32_zero_fin, fun _ => rfl, by rw [b32_zero_num, abs_zero]; norm_num⟩

private theorem foldFanInHalf_perc_bound (ws obs : Array Binary32) (u kOff : Nat)
    (hWs : ∀ k, (getB32 ws k).Finite ∧ |numerical32 (getB32 ws k)| ≤ 1 / 4)
    (hObs : ∀ i, (getB32 obs i).Finite ∧ (percSupport i = false → getB32 obs i = .zero) ∧
      |numerical32 (getB32 obs i)| ≤ 77 / 100)
    (bLim : ℚ) (_ : 0 ≤ bLim) (hbLimHi : bLim ≤ 1 / 50) :
    ∀ rem k (acc : Binary32) (curHits : Nat), k + rem = 8 → curHits ≤ 2 →
      acc.Finite → |numerical32 acc| ≤ (curHits : ℚ) * (193 / 1000) + bLim →
      (curHits = 0 → bLim = 0 → acc = .zero) →
      let row := (List.range rem).map fun j => (u * 17 + (kOff + k + j) * 5) % 64
      let addHits := ((List.range rem).filter fun j =>
        percSupport ((u * 17 + (kOff + k + j) * 5) % 64)).length
      curHits + addHits ≤ 2 →
      let res := (foldFanInHalfRecCosted 64 u kOff rem k row acc (fun s j idx =>
        CostedWith.op .sparseForward
          (admitOp defaultR2A2CapOps
            (s.add ((getB32 ws (u * 8 + j)).mul (getB32 obs idx)))))).val
      res.1.Finite ∧
      |numerical32 res.1| ≤ ((curHits + addHits : Nat) : ℚ) * (193 / 1000) + bLim ∧
      (curHits + addHits = 0 → bLim = 0 → res.1 = .zero) := by
  intro rem
  induction rem with
  | zero =>
    intro k acc curHits _ _ hAF hAB hAZ
    dsimp only
    intro _
    unfold foldFanInHalfRecCosted
    simp only [CostedWith.op_val, List.range_zero, List.filter_nil, List.length_nil, Nat.add_zero]
    exact ⟨hAF, hAB, hAZ⟩
  | succ rem ih =>
    intro k acc curHits hSum hCurLe hAF hAB hAZ
    dsimp only
    intro hTotLe
    let idx0 := (u * 17 + (kOff + k) * 5) % 64
    have hRowCons : (List.range (rem + 1)).map (fun j => (u * 17 + (kOff + k + j) * 5) % 64) =
        idx0 :: (List.range rem).map (fun j => (u * 17 + (kOff + (k + 1) + j) * 5) % 64) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg (List.cons idx0) ?_
      apply List.map_congr_left; intro j _; simp only [Function.comp_apply]; congr 2; omega
    have hFilterSplit :
        ((List.range (rem + 1)).filter fun j =>
          percSupport ((u * 17 + (kOff + k + j) * 5) % 64)).length =
        (if percSupport idx0 then 1 else 0) +
        ((List.range rem).filter fun j =>
          percSupport ((u * 17 + (kOff + (k + 1) + j) * 5) % 64)).length := by
      rw [List.range_succ_eq_map, List.filter_cons]
      have hMapF : List.filter (fun j => percSupport ((u * 17 + (kOff + k + j) * 5) % 64))
          (List.map (· + 1) (List.range rem)) =
          List.map (· + 1) (List.filter (fun j =>
            percSupport ((u * 17 + (kOff + (k + 1) + j) * 5) % 64)) (List.range rem)) := by
        rw [List.filter_map]
        congr 1; apply List.filter_congr; intro j _; simp only [Function.comp_apply]; congr 3; omega
      by_cases hS : percSupport idx0 = true
      · rw [Nat.add_zero, ite_eq_left hS, hMapF, List.length_cons, List.length_map,
          ite_eq_left hS]; omega
      · have hSf : percSupport idx0 = false := Bool.eq_false_iff.mpr hS
        rw [Nat.add_zero, ite_eq_right (by rw [hSf]; exact Bool.false_ne_true), hMapF,
          List.length_map, ite_eq_right (by rw [hSf]; exact Bool.false_ne_true), Nat.zero_add]
    rw [hRowCons]
    unfold foldFanInHalfRecCosted
    dsimp only
    rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
    set nextAcc := admitOp defaultR2A2CapOps
      (acc.add ((getB32 ws (u * 8 + k)).mul (getB32 obs idx0)))
    by_cases hSup : percSupport idx0 = true
    · have hHit1 : (if percSupport idx0 then 1 else 0) = 1 := ite_eq_left hSup
      have hTot' : curHits + 1 + ((List.range rem).filter fun j =>
          percSupport ((u * 17 + (kOff + (k + 1) + j) * 5) % 64)).length ≤ 2 := by
        rw [hFilterSplit, hHit1] at hTotLe; omega
      have hW := hWs (u * 8 + k)
      have hO := hObs idx0
      have hProdAbs : |numerical32 (getB32 ws (u * 8 + k)) * numerical32 (getB32 obs idx0)| ≤
          1925 / 10000 := by
        rw [abs_mul]; nlinarith [hW.2, hO.2.2, abs_nonneg (numerical32 (getB32 ws (u * 8 + k))),
          abs_nonneg (numerical32 (getB32 obs idx0))]
      have hMul := b32_mul_rel _ _ hW.1 hO.1 (hProdAbs.trans (by norm_num))
      have hMulB : |numerical32 ((getB32 ws (u * 8 + k)).mul (getB32 obs idx0))| ≤
          1925 / 10000 + 1 / 4000000 := by
        have := abs_sub_abs_le_abs_sub
          (numerical32 ((getB32 ws (u * 8 + k)).mul (getB32 obs idx0)))
          (numerical32 (getB32 ws (u * 8 + k)) * numerical32 (getB32 obs idx0))
        linarith [hMul.2]
      have hSumAbs : |numerical32 acc +
          numerical32 ((getB32 ws (u * 8 + k)).mul (getB32 obs idx0))| ≤ 2 := by
        have hC : (curHits : ℚ) ≤ 2 := Nat.cast_le.mpr hCurLe
        have := abs_add_le (numerical32 acc)
          (numerical32 ((getB32 ws (u * 8 + k)).mul (getB32 obs idx0)))
        linarith
      have hAdd := b32_add_rel _ _ hAF hMul.1 hSumAbs
      have hNextF : nextAcc.Finite := by
        dsimp only [nextAcc]; rw [admitOp_eq_self _ hAdd.1]; exact hAdd.1
      have hNextB : |numerical32 nextAcc| ≤
          ((curHits + 1 : Nat) : ℚ) * (193 / 1000) + bLim := by
        dsimp only [nextAcc]; rw [admitOp_eq_self _ hAdd.1]
        have h1 := abs_sub_abs_le_abs_sub
          (numerical32 (acc.add ((getB32 ws (u * 8 + k)).mul (getB32 obs idx0))))
          (numerical32 acc + numerical32 ((getB32 ws (u * 8 + k)).mul (getB32 obs idx0)))
        have h2 := abs_add_le (numerical32 acc)
          (numerical32 ((getB32 ws (u * 8 + k)).mul (getB32 obs idx0)))
        push_cast; linarith [hAdd.2]
      have hRec := ih (k + 1) nextAcc (curHits + 1) (by omega) (by omega) hNextF hNextB
        (fun h0 => by omega) hTot'
      have hCntEq : curHits + 1 + ((List.range rem).filter fun j =>
          percSupport ((u * 17 + (kOff + (k + 1) + j) * 5) % 64)).length =
          curHits + ((List.range (rem + 1)).filter fun j =>
            percSupport ((u * 17 + (kOff + k + j) * 5) % 64)).length := by
        rw [hFilterSplit, hHit1]; omega
      rw [hCntEq] at hRec
      exact hRec
    · have hSf : percSupport idx0 = false := Bool.eq_false_iff.mpr hSup
      have hHit0 : (if percSupport idx0 then 1 else 0) = 0 := ite_eq_right hSup
      have hTot' : curHits + ((List.range rem).filter fun j =>
          percSupport ((u * 17 + (kOff + (k + 1) + j) * 5) % 64)).length ≤ 2 := by
        rw [hFilterSplit, hHit0] at hTotLe; omega
      have hObsZ : getB32 obs idx0 = .zero := (hObs idx0).2.1 hSf
      have hSZ := b32_mul_signedZero_eq (getB32 ws (u * 8 + k)) (getB32 obs idx0)
        (hWs (u * 8 + k)).1 (Or.inl hObsZ)
      have hAdd := b32_add_signedZero_num acc _ hAF (by
        have hC : (curHits : ℚ) ≤ 2 := Nat.cast_le.mpr hCurLe; linarith) hSZ
      have hNextF : nextAcc.Finite := by
        dsimp only [nextAcc]; rw [admitOp_eq_self _ hAdd.1]; exact hAdd.1
      have hNextB : |numerical32 nextAcc| ≤ (curHits : ℚ) * (193 / 1000) + bLim := by
        dsimp only [nextAcc]; rw [admitOp_eq_self _ hAdd.1, hAdd.2]; exact hAB
      have hNextZ : curHits = 0 → bLim = 0 → nextAcc = .zero := fun hc hb => by
        dsimp only [nextAcc]
        rw [hAZ hc hb, b32_zero_add_signedZero _ hSZ]
        unfold admitOp defaultR2A2CapOps; decide
      have hRec := ih (k + 1) nextAcc curHits (by omega) hCurLe hNextF hNextB hNextZ hTot'
      have hCntEq : curHits + ((List.range rem).filter fun j =>
          percSupport ((u * 17 + (kOff + (k + 1) + j) * 5) % 64)).length =
          curHits + ((List.range (rem + 1)).filter fun j =>
            percSupport ((u * 17 + (kOff + k + j) * 5) % 64)).length := by
        rw [hFilterSplit, hHit0]; omega
      rw [hCntEq] at hRec
      exact hRec

theorem forwardBank_perc_bound
    (state : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface)
    (obs : Array Binary32) (bLim : ℚ)
    (hCfg : state.cfg = Config.forWire perceivingProbeWireInterface)
    (hValW : ∀ k, (getB32 state.sparse.valW k).Finite ∧
      |numerical32 (getB32 state.sparse.valW k)| ≤ 1 / 4)
    (hGateW : ∀ k, (getB32 state.sparse.gateW k).Finite ∧
      |numerical32 (getB32 state.sparse.gateW k)| ≤ 1 / 4)
    (hBLimCase : bLim = 0 ∨ bLim = 192 / 10000)
    (hValB : ∀ u, (getB32 state.sparse.valB u).Finite ∧
      (u % 2 = 0 → getB32 state.sparse.valB u = .zero) ∧
      (bLim = 0 → getB32 state.sparse.valB u = .zero) ∧
      |numerical32 (getB32 state.sparse.valB u)| ≤ bLim)
    (hGateB : ∀ u, (getB32 state.sparse.gateB u).Finite ∧
      (u % 2 = 0 → getB32 state.sparse.gateB u = .zero) ∧
      (bLim = 0 → getB32 state.sparse.gateB u = .zero) ∧
      |numerical32 (getB32 state.sparse.gateB u)| ≤ bLim)
    (hObs : ∀ i, (getB32 obs i).Finite ∧ (percSupport i = false → getB32 obs i = .zero) ∧
      |numerical32 (getB32 obs i)| ≤ 77 / 100) :
    let feats := (forwardBankCosted defaultR2A2CapOps state obs).val.1
    ∀ u, u < 64 → (getB32 feats u).Finite ∧
      |numerical32 (getB32 feats u)| ≤ (if bLim = 0 then percB0 u else percB5 u) := by
  have hb0 : 0 ≤ bLim := by rcases hBLimCase with rfl | rfl <;> norm_num
  have hbHi : bLim ≤ 1 / 50 := by rcases hBLimCase with rfl | rfl <;> norm_num
  have hHalfAppend : ∀ (u kOff : Nat) (xs ys : List Nat) (acc : Binary32)
      (f : Binary32 → Nat → Nat → CostedWith R2A2CapSite Binary32),
      xs.length = 8 →
      (foldFanInHalfRecCosted 64 u kOff 8 0 (xs ++ ys) acc f).val =
        ((foldFanInHalfRecCosted 64 u kOff 8 0 xs acc f).val.1, ys) := by
    have hGen : ∀ (u kOff rem k : Nat) (xs ys : List Nat) (acc : Binary32)
        (f : Binary32 → Nat → Nat → CostedWith R2A2CapSite Binary32),
        xs.length = rem →
        (foldFanInHalfRecCosted 64 u kOff rem k (xs ++ ys) acc f).val =
          ((foldFanInHalfRecCosted 64 u kOff rem k xs acc f).val.1, ys) := by
      intro u kOff rem
      induction rem with
      | zero =>
        intro k xs ys acc _ hL
        cases xs with
        | nil => unfold foldFanInHalfRecCosted; simp [CostedWith.op_val]
        | cons _ _ => simp at hL
      | succ rem ih =>
        intro k xs ys acc f hL
        cases xs with
        | nil => simp at hL
        | cons x xs' =>
          unfold foldFanInHalfRecCosted; dsimp only
          rw [CostedWith.charge_val, costedBind_val, CostedWith.charge_val, costedBind_val]
          exact ih (k + 1) xs' ys (f acc k x).val f (Nat.succ.inj hL)
    exact fun u kOff xs ys acc f hL => hGen u kOff 8 0 xs ys acc f hL
  have hUnitBound : ∀ u (hu : u < 64),
      let row := fanInRow 64 16 u
      let pRes := (foldFanInHalfRecCosted 64 u 0 8 0 row (getB32 state.sparse.valB u)
        (fun s j idx => CostedWith.op .sparseForward
          (admitOp defaultR2A2CapOps
            (s.add ((getB32 state.sparse.valW (u * 8 + j)).mul (getB32 obs idx)))))).val
      let qRes := (foldFanInHalfRecCosted 64 u 8 8 0 pRes.2 (getB32 state.sparse.gateB u)
        (fun s j idx => CostedWith.op .sparseForward
          (admitOp defaultR2A2CapOps
            (s.add ((getB32 state.sparse.gateW (u * 8 + j)).mul (getB32 obs idx)))))).val
      let act := sparseUnitOp defaultR2A2CapOps (unitKindOf u) pRes.1 qRes.1
      act.Finite ∧
      |numerical32 act| ≤ (if bLim = 0 then percB0 u else percB5 u) := by
    intro u hu
    let pRow := (List.range 8).map fun j => (u * 17 + (0 + 0 + j) * 5) % 64
    let qRow := (List.range 8).map fun j => (u * 17 + (8 + 0 + j) * 5) % 64
    have hRowEq : fanInRow 64 16 u = pRow ++ qRow := by
      unfold fanInRow; dsimp only [pRow, qRow]
      have hR16 : List.range 16 = List.range 8 ++ (List.range 8).map (· + 8) := by decide
      rw [hR16, List.map_append, List.map_map]
      refine congrArg₂ List.append ?_ ?_
      · apply List.map_congr_left; intro j _; simp
      · apply List.map_congr_left; intro j _; simp only [Function.comp_apply]; congr 2; ring
    let pStep := fun (s : Binary32) (j idx : Nat) => CostedWith.op R2A2CapSite.sparseForward
      (admitOp defaultR2A2CapOps
        (s.add ((getB32 state.sparse.valW (u * 8 + j)).mul (getB32 obs idx))))
    let qStep := fun (s : Binary32) (j idx : Nat) => CostedWith.op R2A2CapSite.sparseForward
      (admitOp defaultR2A2CapOps
        (s.add ((getB32 state.sparse.gateW (u * 8 + j)).mul (getB32 obs idx))))
    have hPApp := hHalfAppend u 0 pRow qRow (getB32 state.sparse.valB u) pStep (by simp [pRow])
    dsimp only
    rw [hRowEq, hPApp]
    dsimp only
    let uLim : ℚ := if u % 2 = 0 then 0 else bLim
    have huLim0 : 0 ≤ uLim := by dsimp only [uLim]; split <;> [exact le_rfl; exact hb0]
    have huLimHi : uLim ≤ 1 / 50 := by dsimp only [uLim]; split <;> [norm_num; exact hbHi]
    have hP := foldFanInHalf_perc_bound state.sparse.valW obs u 0 hValW hObs uLim huLim0 huLimHi
      8 0 (getB32 state.sparse.valB u) 0 rfl (by omega) (hValB u).1
      (by simp only [Nat.cast_zero, zero_mul, zero_add]; dsimp only [uLim]; split
          · rw [(hValB u).2.1 ‹_›, b32_zero_num, abs_zero]
          · exact (hValB u).2.2.2)
      (fun _ hz => by
        dsimp only [uLim] at hz
        by_cases hEv : u % 2 = 0
        · exact (hValB u).2.1 hEv
        · rw [ite_eq_right hEv] at hz; exact (hValB u).2.2.1 hz)
      (by simpa [percPCnt] using percPCnt_le_two hu)
    have hQ := foldFanInHalf_perc_bound state.sparse.gateW obs u 8 hGateW hObs uLim huLim0 huLimHi
      8 0 (getB32 state.sparse.gateB u) 0 rfl (by omega) (hGateB u).1
      (by simp only [Nat.cast_zero, zero_mul, zero_add]; dsimp only [uLim]; split
          · rw [(hGateB u).2.1 ‹_›, b32_zero_num, abs_zero]
          · exact (hGateB u).2.2.2)
      (fun _ hz => by
        dsimp only [uLim] at hz
        by_cases hEv : u % 2 = 0
        · exact (hGateB u).2.1 hEv
        · rw [ite_eq_right hEv] at hz; exact (hGateB u).2.2.1 hz)
      (by simpa [percQCnt] using percQCnt_le_two hu)
    set pVal := (foldFanInHalfRecCosted 64 u 0 8 0 pRow (getB32 state.sparse.valB u) pStep).val.1
    set qVal := (foldFanInHalfRecCosted 64 u 8 8 0 qRow (getB32 state.sparse.gateB u) qStep).val.1
    have hPCntEq : ((List.range 8).filter fun j =>
        percSupport ((u * 17 + (0 + 0 + j) * 5) % 64)).length = percPCnt u := by
      unfold percPCnt; simp only [Nat.zero_add]
    have hQCntEq : ((List.range 8).filter fun j =>
        percSupport ((u * 17 + (8 + 0 + j) * 5) % 64)).length = percQCnt u := by
      unfold percQCnt; simp only [Nat.add_zero]
    have hPF : pVal.Finite := hP.1
    have hPB : |numerical32 pVal| ≤ (percPCnt u : ℚ) * (193 / 1000) + uLim := by
      have h := hP.2.1; rw [hPCntEq, Nat.zero_add (percPCnt u)] at h; exact h
    have hPZ : percPCnt u = 0 → uLim = 0 → pVal = .zero := by
      have h := hP.2.2; rw [hPCntEq, Nat.zero_add (percPCnt u)] at h; exact h
    have hQF : qVal.Finite := hQ.1
    have hQB : |numerical32 qVal| ≤ (percQCnt u : ℚ) * (193 / 1000) + uLim := by
      have h := hQ.2.1; rw [hQCntEq, Nat.zero_add (percQCnt u)] at h; exact h
    have hQZ : percQCnt u = 0 → uLim = 0 → qVal = .zero := by
      have h := hQ.2.2; rw [hQCntEq, Nat.zero_add (percQCnt u)] at h; exact h
    have hpLe2 : (percPCnt u : ℚ) ≤ 2 := Nat.cast_le.mpr (percPCnt_le_two hu)
    have hqLe2 : (percQCnt u : ℚ) ≤ 2 := Nat.cast_le.mpr (percQCnt_le_two hu)
    have hpNn : (0 : ℚ) ≤ percPCnt u := Nat.cast_nonneg _
    have hqNn : (0 : ℚ) ≤ percQCnt u := Nat.cast_nonneg _
    unfold sparseUnitOp defaultR2A2CapOps sparseUnit32 unitKindOf
    dsimp only
    have hAdmit : ∀ x : Binary32, admit32 x = admitOp defaultR2A2CapOps x := fun _ => rfl
    simp only [hAdmit]
    rw [admitOp_eq_self pVal hPF, admitOp_eq_self qVal hQF]
    by_cases hEv : u % 2 = 0
    · have hBeq : (u % 2 == 0) = true := by simp [hEv]
      rw [ite_eq_left hBeq]
      dsimp only
      have huLimZ : uLim = 0 := ite_eq_left hEv
      have hTP := portable_tanh_abs_bound pVal hPF
      have hTQ := portable_tanh_abs_bound qVal hQF
      have hProd : |numerical32 (Portable.tanh pVal) * numerical32 (Portable.tanh qVal)| ≤ 2 := by
        rw [abs_mul]
        have hP1 := tanh_bounds pVal hPF; have hQ1 := tanh_bounds qVal hQF
        have hPA : |numerical32 (Portable.tanh pVal)| ≤ 1 := abs_le.mpr hP1
        have hQA : |numerical32 (Portable.tanh qVal)| ≤ 1 := abs_le.mpr hQ1
        nlinarith [abs_nonneg (numerical32 (Portable.tanh pVal)),
          abs_nonneg (numerical32 (Portable.tanh qVal))]
      have hMul := b32_mul_rel _ _ hTP.1 hTQ.1 hProd
      rw [admitOp_eq_self _ hMul.1]
      refine ⟨hMul.1, ?_⟩
      have hB5Eq : (if bLim = 0 then percB0 u else percB5 u) =
          ((percPCnt u : ℚ) / 5) * ((percQCnt u : ℚ) / 5) := by
        unfold percB0 percB5; rw [ite_eq_left hEv, ite_eq_left hEv, ite_self]
      rw [hB5Eq]
      by_cases hp0 : percPCnt u = 0
      · have hPV0 : pVal = .zero := hPZ hp0 huLimZ
        have hM0 : ((Portable.tanh pVal).mul (Portable.tanh qVal)) = .zero ∨
            ((Portable.tanh pVal).mul (Portable.tanh qVal)) = ⟨0x80000000⟩ := by
          rw [hPV0, tanh_zero]; exact b32_signedZero_mul .zero _ (Or.inl rfl) hTQ.1
        have hN0 : numerical32 ((Portable.tanh pVal).mul (Portable.tanh qVal)) = 0 := by
          rcases hM0 with h | h <;> rw [h] <;> decide
        rw [hN0, abs_zero, hp0]; norm_num
      · by_cases hq0 : percQCnt u = 0
        · have hQV0 : qVal = .zero := hQZ hq0 huLimZ
          have hM0 : ((Portable.tanh pVal).mul (Portable.tanh qVal)) = .zero ∨
              ((Portable.tanh pVal).mul (Portable.tanh qVal)) = ⟨0x80000000⟩ := by
            rw [hQV0, tanh_zero]; exact b32_mul_signedZero_eq _ .zero hTP.1 (Or.inl rfl)
          have hN0 : numerical32 ((Portable.tanh pVal).mul (Portable.tanh qVal)) = 0 := by
            rcases hM0 with h | h <;> rw [h] <;> decide
          rw [hN0, abs_zero, hq0]; norm_num
        · have hp1 : (1 : ℚ) ≤ percPCnt u := by
            have : (1 : Nat) ≤ percPCnt u := by omega
            exact_mod_cast this
          have hq1 : (1 : ℚ) ≤ percQCnt u := by
            have : (1 : Nat) ≤ percQCnt u := by omega
            exact_mod_cast this
          have hTPB : |numerical32 (Portable.tanh pVal)| ≤ (percPCnt u : ℚ) * (194 / 1000) := by
            rw [huLimZ, add_zero] at hPB; linarith [hTP.2]
          have hTQB : |numerical32 (Portable.tanh qVal)| ≤ (percQCnt u : ℚ) * (194 / 1000) := by
            rw [huLimZ, add_zero] at hQB; linarith [hTQ.2]
          have hTri := abs_sub_abs_le_abs_sub
            (numerical32 ((Portable.tanh pVal).mul (Portable.tanh qVal)))
            (numerical32 (Portable.tanh pVal) * numerical32 (Portable.tanh qVal))
          rw [abs_mul] at hTri
          have hMulB : |numerical32 (Portable.tanh pVal)| * |numerical32 (Portable.tanh qVal)| ≤
              ((percPCnt u : ℚ) * (194 / 1000)) * ((percQCnt u : ℚ) * (194 / 1000)) :=
            mul_le_mul hTPB hTQB (abs_nonneg _) (by positivity)
          nlinarith [hMul.2]
    · have hBeq : (u % 2 == 0) = false := by simp [hEv]
      rw [ite_eq_right (by rw [hBeq]; exact Bool.false_ne_true)]
      dsimp only
      have huLimEq : uLim = bLim := ite_eq_right hEv
      have hTP := portable_tanh_abs_bound pVal hPF
      have hSQ := portable_sigmoid_abs_bound qVal hQF
      have hProd :
          |numerical32 (Portable.tanh pVal) * numerical32 (Portable.sigmoid qVal)| ≤ 2 := by
        rw [abs_mul]
        have hP1 := tanh_bounds pVal hPF; have hQ1 := sigmoid_bounds qVal hQF
        have hPA : |numerical32 (Portable.tanh pVal)| ≤ 1 := abs_le.mpr hP1
        have hQA : |numerical32 (Portable.sigmoid qVal)| ≤ 1 := by
          rw [abs_of_nonneg hQ1.1]; exact hQ1.2
        nlinarith [abs_nonneg (numerical32 (Portable.tanh pVal)),
          abs_nonneg (numerical32 (Portable.sigmoid qVal))]
      have hMul := b32_mul_rel _ _ hTP.1 hSQ.1 hProd
      rw [admitOp_eq_self _ hMul.1]
      refine ⟨hMul.1, ?_⟩
      have hTri := abs_sub_abs_le_abs_sub
        (numerical32 ((Portable.tanh pVal).mul (Portable.sigmoid qVal)))
        (numerical32 (Portable.tanh pVal) * numerical32 (Portable.sigmoid qVal))
      rw [abs_mul, abs_of_nonneg hSQ.2.1] at hTri
      rcases hBLimCase with rfl | rfl
      · rw [ite_eq_left rfl]; unfold percB0; rw [ite_eq_right hEv]
        by_cases hp0 : percPCnt u = 0
        · have hPV0 : pVal = .zero := hPZ hp0 huLimEq
          have hM0 : ((Portable.tanh pVal).mul (Portable.sigmoid qVal)) = .zero ∨
              ((Portable.tanh pVal).mul (Portable.sigmoid qVal)) = ⟨0x80000000⟩ := by
            rw [hPV0, tanh_zero]; exact b32_signedZero_mul .zero _ (Or.inl rfl) hSQ.1
          have hN0 : numerical32 ((Portable.tanh pVal).mul (Portable.sigmoid qVal)) = 0 := by
            rcases hM0 with h | h <;> rw [h] <;> decide
          rw [hN0, abs_zero, hp0]; norm_num
        · have hp1 : (1 : ℚ) ≤ percPCnt u := by
            have : (1 : Nat) ≤ percPCnt u := by omega
            exact_mod_cast this
          have hTPB : |numerical32 (Portable.tanh pVal)| ≤ (percPCnt u : ℚ) * (194 / 1000) := by
            rw [huLimEq, add_zero] at hPB; linarith [hTP.2]
          have hSQB : numerical32 (Portable.sigmoid qVal) ≤
              1 / 2 + (percQCnt u : ℚ) * (193 / 4000) + 1 / 4000000 := by
            rw [huLimEq, add_zero] at hQB; linarith [hSQ.2.2]
          have hMulB : |numerical32 (Portable.tanh pVal)| * numerical32 (Portable.sigmoid qVal) ≤
              ((percPCnt u : ℚ) * (194 / 1000)) *
                (1 / 2 + (percQCnt u : ℚ) * (193 / 4000) + 1 / 4000000) :=
            mul_le_mul hTPB hSQB hSQ.2.1 (by positivity)
          nlinarith [hMul.2]
      · rw [ite_eq_right (by norm_num)]; unfold percB5; rw [ite_eq_right hEv]
        have hTPB : |numerical32 (Portable.tanh pVal)| ≤
            (percPCnt u : ℚ) * (193 / 1000) + 193 / 10000 := by
          rw [huLimEq] at hPB; linarith [hTP.2]
        have hSQB : numerical32 (Portable.sigmoid qVal) ≤
            1 / 2 + (percQCnt u : ℚ) * (193 / 4000) + 193 / 40000 := by
          rw [huLimEq] at hQB; linarith [hSQ.2.2]
        have hMulB : |numerical32 (Portable.tanh pVal)| * numerical32 (Portable.sigmoid qVal) ≤
            ((percPCnt u : ℚ) * (193 / 1000) + 193 / 10000) *
              (1 / 2 + (percQCnt u : ℚ) * (193 / 4000) + 193 / 40000) :=
          mul_le_mul hTPB hSQB hSQ.2.1 (by positivity)
        nlinarith [hMul.2]
  have hRows : ∀ rem u (acc : Array Binary32 × Array Binary32 × Array Binary32),
      u + rem = 64 → acc.1.size = u →
      (∀ k, k < u → (getB32 acc.1 k).Finite ∧
        |numerical32 (getB32 acc.1 k)| ≤ (if bLim = 0 then percB0 k else percB5 k)) →
      let rows := (List.range rem).map fun j => fanInRow 64 16 (u + j)
      let out := (foldRowsRecCosted rem u rows acc fun a k row =>
        let base := k * 8
        let dotStep (ws : Array Binary32) := fun s j idx =>
          CostedWith.op .sparseForward
            (admitOp defaultR2A2CapOps (s.add ((getB32 ws (base + j)).mul (getB32 obs idx))))
        CostedWith.bind
          (foldFanInHalfRecCosted 64 k 0 8 0 row (getB32 state.sparse.valB k)
            (dotStep state.sparse.valW))
          fun (pSum, qRow) =>
            CostedWith.bind
              (foldFanInHalfRecCosted 64 k 8 8 0 qRow (getB32 state.sparse.gateB k)
                (dotStep state.sparse.gateW))
              fun (qSum, _) =>
                let act := sparseUnitOp defaultR2A2CapOps (unitKindOf k) pSum qSum
                CostedWith.op .sparseForward
                  (a.1.push act, a.2.1.push pSum, a.2.2.push qSum)).val
      ∀ k, k < 64 → (getB32 out.1 k).Finite ∧
        |numerical32 (getB32 out.1 k)| ≤ (if bLim = 0 then percB0 k else percB5 k) := by
    intro rem
    induction rem with
    | zero =>
      intro u acc hSum _ hPre
      dsimp only
      intro k hk
      have hu64 : u = 64 := by omega
      subst hu64; unfold foldRowsRecCosted; rw [CostedWith.op_val]; exact hPre k hk
    | succ rem ih =>
      intro u acc hSum hSz hPre
      dsimp only
      intro k hk
      have hRC : (List.range (rem + 1)).map (fun j => fanInRow 64 16 (u + j)) =
          fanInRow 64 16 u :: (List.range rem).map (fun j => fanInRow 64 16 (u + 1 + j)) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg (List.cons (fanInRow 64 16 u)) ?_
        apply List.map_congr_left; intro j _; simp only [Function.comp_apply]; congr 1; omega
      rw [hRC]
      unfold foldRowsRecCosted; dsimp only
      rw [CostedWith.charge_val, costedBind_val]
      simp only [costedBind_val, CostedWith.op_val]
      have hU := hUnitBound u (by omega)
      refine ih (u + 1) _ (by omega) (by rw [Array.size_push, hSz]) (fun j hj => ?_) k hk
      unfold getB32
      rw [dite_eq_left (by rw [Array.size_push, hSz]; omega)]
      by_cases hLt : j < u
      · rw [Array.getElem_push_lt (by omega)]
        have hp := hPre j hLt; unfold getB32 at hp; rwa [dite_eq_left (by omega)] at hp
      · have hEq : j = u := by omega
        subst hEq; simp only [Array.getElem_push, hSz, lt_irrefl, ↓reduceDIte]; exact hU
  have hBuildEq : (Config.forWire perceivingProbeWireInterface).fanInIndices =
      (List.range 64).map (fun j => fanInRow 64 16 (0 + j)) := by
    unfold Config.forWire buildFanInIndices; dsimp only
    apply List.map_congr_left; intro j _; simp
  dsimp only
  intro u hu
  unfold forwardBankCosted
  dsimp (config := { zetaHave := true }) only
  rw [hCfg, cfgForWire_bankSize, cfgForWire_fanIn, cfgForWire_obsDim, hBuildEq]
  exact hRows 64 0 (Array.mkEmpty 64, Array.mkEmpty 64, Array.mkEmpty 64) rfl rfl
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) u hu

theorem forwardBank_empty_t4_bound
    (state : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface)
    (obs : Array Binary32)
    (hCfg : state.cfg = Config.forWire perceivingProbeWireInterface)
    (hObs : ∀ i, getB32 obs i = .zero)
    (hValW : ∀ k, (getB32 state.sparse.valW k).Finite)
    (hGateW : ∀ k, (getB32 state.sparse.gateW k).Finite)
    (hValB : ∀ u, (getB32 state.sparse.valB u).Finite ∧
      (u % 2 = 0 → getB32 state.sparse.valB u = .zero) ∧
      |numerical32 (getB32 state.sparse.valB u)| ≤ 96 / 10000)
    (hGateB : ∀ u, (getB32 state.sparse.gateB u).Finite ∧
      (u % 2 = 0 → getB32 state.sparse.gateB u = .zero) ∧
      |numerical32 (getB32 state.sparse.gateB u)| ≤ 96 / 10000) :
    let feats := (forwardBankCosted defaultR2A2CapOps state obs).val.1
    ∀ u, u < 64 → (getB32 feats u).Finite ∧
      (u % 2 = 0 → getB32 feats u = .zero) ∧
      |numerical32 (getB32 feats u)| ≤ 1 / 180 := by
  have hHalfPres : ∀ (ws : Array Binary32) (hFin : ∀ k, (getB32 ws k).Finite)
      (u kOff rem k : Nat) (row : List Nat) (acc : Binary32),
      acc.Finite → |numerical32 acc| ≤ 96 / 10000 →
      let r := (foldFanInHalfRecCosted 64 u kOff rem k row acc (fun s j idx =>
        CostedWith.op .sparseForward
          (admitOp defaultR2A2CapOps (s.add ((getB32 ws (u * 8 + j)).mul (getB32 obs idx)))))).val.1
      r.Finite ∧ numerical32 r = numerical32 acc ∧ (acc = .zero → r = .zero) := by
    intro ws hFin u kOff rem
    induction rem with
    | zero =>
      intro _ _ acc hF _; unfold foldFanInHalfRecCosted; rw [CostedWith.op_val]
      exact ⟨hF, rfl, fun h => h⟩
    | succ rem ih =>
      intro k row acc hF hB
      unfold foldFanInHalfRecCosted; dsimp only
      rw [CostedWith.charge_val, costedBind_val, CostedWith.op_val]
      cases row with
      | nil =>
        dsimp only
        set idx := (u * 17 + (kOff + k) * 5) % max 1 64
        have hSZ := b32_mul_signedZero_eq (getB32 ws (u * 8 + k)) (getB32 obs idx)
          (hFin _) (Or.inl (hObs idx))
        have hAdd := b32_add_signedZero_num acc _ hF (hB.trans (by norm_num)) hSZ
        have hNextEq : admitOp defaultR2A2CapOps
            (acc.add ((getB32 ws (u * 8 + k)).mul (getB32 obs idx))) =
            acc.add ((getB32 ws (u * 8 + k)).mul (getB32 obs idx)) := admitOp_eq_self _ hAdd.1
        have hRec := ih (k + 1) []
          (admitOp defaultR2A2CapOps (acc.add ((getB32 ws (u * 8 + k)).mul (getB32 obs idx))))
          (by rw [hNextEq]; exact hAdd.1) (by rw [hNextEq, hAdd.2]; exact hB)
        refine ⟨hRec.1, hRec.2.1.trans (by rw [hNextEq, hAdd.2]), fun hZ => hRec.2.2 (by
          rw [hZ, b32_zero_add_signedZero _ hSZ]; unfold admitOp defaultR2A2CapOps; decide)⟩
      | cons idx rest =>
        dsimp only
        have hSZ := b32_mul_signedZero_eq (getB32 ws (u * 8 + k)) (getB32 obs idx)
          (hFin _) (Or.inl (hObs idx))
        have hAdd := b32_add_signedZero_num acc _ hF (hB.trans (by norm_num)) hSZ
        have hNextEq : admitOp defaultR2A2CapOps
            (acc.add ((getB32 ws (u * 8 + k)).mul (getB32 obs idx))) =
            acc.add ((getB32 ws (u * 8 + k)).mul (getB32 obs idx)) := admitOp_eq_self _ hAdd.1
        have hRec := ih (k + 1) rest
          (admitOp defaultR2A2CapOps (acc.add ((getB32 ws (u * 8 + k)).mul (getB32 obs idx))))
          (by rw [hNextEq]; exact hAdd.1) (by rw [hNextEq, hAdd.2]; exact hB)
        refine ⟨hRec.1, hRec.2.1.trans (by rw [hNextEq, hAdd.2]), fun hZ => hRec.2.2 (by
          rw [hZ, b32_zero_add_signedZero _ hSZ]; unfold admitOp defaultR2A2CapOps; decide)⟩
  have hRows : ∀ rem u rows (acc : Array Binary32 × Array Binary32 × Array Binary32),
      u + rem = 64 → acc.1.size = u →
      (∀ k, k < u → (getB32 acc.1 k).Finite ∧
        (k % 2 = 0 → getB32 acc.1 k = .zero) ∧ |numerical32 (getB32 acc.1 k)| ≤ 1 / 180) →
      let out := (foldRowsRecCosted rem u rows acc fun a k row =>
        let base := k * 8
        let dotStep (ws : Array Binary32) := fun s j idx =>
          CostedWith.op .sparseForward
            (admitOp defaultR2A2CapOps (s.add ((getB32 ws (base + j)).mul (getB32 obs idx))))
        CostedWith.bind
          (foldFanInHalfRecCosted 64 k 0 8 0 row (getB32 state.sparse.valB k)
            (dotStep state.sparse.valW))
          fun (pSum, qRow) =>
            CostedWith.bind
              (foldFanInHalfRecCosted 64 k 8 8 0 qRow (getB32 state.sparse.gateB k)
                (dotStep state.sparse.gateW))
              fun (qSum, _) =>
                let act := sparseUnitOp defaultR2A2CapOps (unitKindOf k) pSum qSum
                CostedWith.op .sparseForward
                  (a.1.push act, a.2.1.push pSum, a.2.2.push qSum)).val
      ∀ k, k < 64 → (getB32 out.1 k).Finite ∧
        (k % 2 = 0 → getB32 out.1 k = .zero) ∧ |numerical32 (getB32 out.1 k)| ≤ 1 / 180 := by
    intro rem
    induction rem with
    | zero =>
      intro u _ acc hSum _ hPre
      dsimp only
      intro k hk
      have hu64 : u = 64 := by omega
      subst hu64; unfold foldRowsRecCosted; rw [CostedWith.op_val]; exact hPre k hk
    | succ rem ih =>
      intro u rows acc hSum hSz hPre
      dsimp only
      intro k hk
      unfold foldRowsRecCosted; dsimp only
      rw [CostedWith.charge_val, costedBind_val]
      simp only [costedBind_val, CostedWith.op_val]
      let rr := match rows with | r :: rs => (r, rs) | [] => ([], [])
      set pPair := (foldFanInHalfRecCosted 64 u 0 8 0 rr.1 (getB32 state.sparse.valB u)
        fun s j idx => CostedWith.op R2A2CapSite.sparseForward
          (admitOp defaultR2A2CapOps
            (s.add ((getB32 state.sparse.valW (u * 8 + j)).mul (getB32 obs idx))))).val
      set qPair := (foldFanInHalfRecCosted 64 u 8 8 0 pPair.2 (getB32 state.sparse.gateB u)
        fun s j idx => CostedWith.op R2A2CapSite.sparseForward
          (admitOp defaultR2A2CapOps
            (s.add ((getB32 state.sparse.gateW (u * 8 + j)).mul (getB32 obs idx))))).val
      have hP := hHalfPres state.sparse.valW hValW u 0 8 0 rr.1
        (getB32 state.sparse.valB u) (hValB u).1 (hValB u).2.2
      have hQ := hHalfPres state.sparse.gateW hGateW u 8 8 0 pPair.2
        (getB32 state.sparse.gateB u) (hGateB u).1 (hGateB u).2.2
      set pSum := pPair.1
      set qSum := qPair.1
      have hActProps : (sparseUnitOp defaultR2A2CapOps (unitKindOf u) pSum qSum).Finite ∧
          (u % 2 = 0 → sparseUnitOp defaultR2A2CapOps (unitKindOf u) pSum qSum = .zero) ∧
          |numerical32 (sparseUnitOp defaultR2A2CapOps (unitKindOf u) pSum qSum)| ≤ 1 / 180 := by
        unfold sparseUnitOp defaultR2A2CapOps sparseUnit32 unitKindOf
        dsimp only
        have hAdmit : ∀ x : Binary32, admit32 x = admitOp defaultR2A2CapOps x := fun _ => rfl
        simp only [hAdmit]
        rw [admitOp_eq_self pSum hP.1, admitOp_eq_self qSum hQ.1]
        by_cases hEv : u % 2 = 0
        · have hBeq : (u % 2 == 0) = true := by simp [hEv]
          rw [ite_eq_left hBeq]
          have hPZ : pSum = .zero := hP.2.2 ((hValB u).2.1 hEv)
          have hQZ : qSum = .zero := hQ.2.2 ((hGateB u).2.1 hEv)
          rw [hPZ, hQZ, tanh_zero]
          have hAd : admitOp defaultR2A2CapOps (Binary32.zero.mul Binary32.zero) = .zero := by
            unfold admitOp defaultR2A2CapOps; decide
          rw [hAd]
          exact ⟨b32_zero_fin, fun _ => rfl, by rw [b32_zero_num, abs_zero]; norm_num⟩
        · have hBeq : (u % 2 == 0) = false := by simp [hEv]
          rw [ite_eq_right (by rw [hBeq]; exact Bool.false_ne_true)]
          have hTP := portable_tanh_abs_bound pSum hP.1
          have hSQ := portable_sigmoid_abs_bound qSum hQ.1
          have hTPB : |numerical32 (Portable.tanh pSum)| ≤ 97 / 10000 := by
            rw [hP.2.1] at hTP; linarith [hTP.2, (hValB u).2.2]
          have hSQB : numerical32 (Portable.sigmoid qSum) ≤ 51 / 100 := by
            rw [hQ.2.1] at hSQ; linarith [hSQ.2.2, (hGateB u).2.2]
          have hProd : |numerical32 (Portable.tanh pSum) * numerical32 (Portable.sigmoid qSum)| ≤
              (97 / 10000) * (51 / 100) := by
            rw [abs_mul, abs_of_nonneg hSQ.2.1]
            exact mul_le_mul hTPB hSQB hSQ.2.1 (by norm_num)
          have hMul := b32_mul_rel _ _ hTP.1 hSQ.1 (hProd.trans (by norm_num))
          rw [admitOp_eq_self _ hMul.1]
          refine ⟨hMul.1, fun h => absurd h hEv, ?_⟩
          have hTri := abs_sub_abs_le_abs_sub
            (numerical32 ((Portable.tanh pSum).mul (Portable.sigmoid qSum)))
            (numerical32 (Portable.tanh pSum) * numerical32 (Portable.sigmoid qSum))
          linarith [hMul.2]
      refine ih (u + 1) rr.2 _ (by omega) (by rw [Array.size_push, hSz]) (fun j hj => ?_) k hk
      unfold getB32
      rw [dite_eq_left (by rw [Array.size_push, hSz]; omega)]
      by_cases hLt : j < u
      · rw [Array.getElem_push_lt (by omega)]
        have hp := hPre j hLt; unfold getB32 at hp; rwa [dite_eq_left (by omega)] at hp
      · have hEq : j = u := by omega
        subst hEq; simp only [Array.getElem_push, hSz, lt_irrefl, ↓reduceDIte]; exact hActProps
  dsimp only
  intro u hu
  unfold forwardBankCosted
  dsimp (config := { zetaHave := true }) only
  rw [hCfg, cfgForWire_bankSize, cfgForWire_fanIn, cfgForWire_obsDim]
  exact hRows 64 0 (Config.forWire perceivingProbeWireInterface).fanInIndices
    (Array.mkEmpty 64, Array.mkEmpty 64, Array.mkEmpty 64) rfl rfl
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) u hu


end AcornVerif.V2.AgentV2PerceivingFrame2Rep
