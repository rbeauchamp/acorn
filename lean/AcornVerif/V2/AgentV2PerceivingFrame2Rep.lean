module

public import AcornVerif.V2.AgentV2Frame2Float
public import AcornVerif.V2.AgentV2SensitivityFloat
public import AcornVerif.V2.CompactTrunk
public import AcornVerif.V2.DiagonalRtu

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Rep

open Acorn Acorn.Poly Acorn.Wire
open Acorn.CompactTrunk Acorn.DiagonalRtu Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentDivision AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase
open AcornVerif.V2.CompactTrunk AcornVerif.V2.DiagonalRtu
open AcornVerif.V2.AgentV2Frame2Float (probeCfg)
open AcornVerif.V2.AgentV2SensitivityFloat
open Float.Model (Format)

def TrunkWeightsAndZeroTraces {shape : CompactTrunk.Shape}
    (init trunk : TrunkState shape) (maxAge : Nat) : Prop :=
  trunk.wIn = init.wIn ∧
  trunk.bHidden = Vector.replicate shape.hiddenDim CompactTrunk.zeroWeight ∧
  trunk.wOut = init.wOut ∧
  trunk.bOut = Vector.replicate shape.outputDim CompactTrunk.zeroWeight ∧
  trunk.eIn = Vector.replicate shape.hiddenDim
    (Vector.replicate shape.inputDim CompactTrunk.zeroWeight) ∧
  trunk.eBias = Vector.replicate shape.hiddenDim CompactTrunk.zeroWeight ∧
  trunk.eOut = Vector.replicate shape.outputDim
    (Vector.replicate shape.hiddenDim CompactTrunk.zeroWeight) ∧
  trunk.eOutBias = Vector.replicate shape.outputDim CompactTrunk.zeroWeight ∧
  trunk.replacementAcc = CompactTrunk.zeroUnitRate ∧
  (∀ i : Fin shape.hiddenDim, (trunk.age.get i).toNat ≤ maxAge)

def RtuParamsNonZero {units inputDim : Nat}
    (params : Acorn.DiagonalRtu.Params units inputDim) : Prop :=
  (∀ i : Fin units, numerical32 (params.nuLog.get i).value ≠ 0 ∧
    |numerical32 (params.nuLog.get i).value| ≤ 100) ∧
  (∀ i : Fin units, numerical32 (params.thetaLog.get i).value ≠ 0 ∧
    |numerical32 (params.thetaLog.get i).value| ≤ 100) ∧
  (∀ (i : Fin units) (j : Fin inputDim),
    numerical32 ((params.wx1.get i).get j).value ≠ 0 ∧
    |numerical32 ((params.wx1.get i).get j).value| ≤ 100) ∧
  (∀ (i : Fin units) (j : Fin inputDim),
    numerical32 ((params.wx2.get i).get j).value ≠ 0 ∧
    |numerical32 ((params.wx2.get i).get j).value| ≤ 100)

def TrunkWeightsNonZero {shape : CompactTrunk.Shape} (trunk : TrunkState shape) : Prop :=
  (∀ (i : Fin shape.hiddenDim) (j : Fin shape.inputDim),
    numerical32 ((trunk.wIn.get i).get j).value ≠ 0 ∧
    |numerical32 ((trunk.wIn.get i).get j).value| ≤ 100) ∧
  (∀ (k : Fin shape.outputDim) (i : Fin shape.hiddenDim),
    numerical32 ((trunk.wOut.get k).get i).value ≠ 0 ∧
    |numerical32 ((trunk.wOut.get k).get i).value| ≤ 100)

theorem trunkWeightsAndZeroTraces_initial (cfg : AgentConfig) (seed : UInt64) :
    TrunkWeightsAndZeroTraces (State.initial cfg seed).trunk (State.initial cfg seed).trunk 0 := by
  have hZB := State.initial_trunkZeroBias cfg seed
  have hZT := State.initial_trunk_zeroTraces_and_age cfg seed
  refine ⟨rfl, hZB.1, rfl, hZB.2.1, hZT.1, hZB.2.2.1, hZT.2.1, hZB.2.2.2,
    hZT.2.2.2, fun i => ?_⟩
  change ((State.initial cfg seed).trunk.age[i.val]'i.isLt).toNat ≤ 0
  rw [hZT.2.2.1, Vector.getElem_replicate i.isLt]
  exact le_rfl

theorem trunkWeightsAndZeroTraces_zeroBias {shape : CompactTrunk.Shape}
    {init trunk : TrunkState shape} {maxAge : Nat}
    (h : TrunkWeightsAndZeroTraces init trunk maxAge) : TrunkZeroBias trunk :=
  ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

private theorem b32_abs_ge_of_ne_zero_signedBand (baseBits : UInt32) (word : UInt64)
    (hBase : baseBits.toNat + 0x7fff80 < 0x7f800000) (hPos : 0 < baseBits.toNat) :
    numerical32 (signedBandWord32 baseBits word) ≠ 0 := by
  have hM := signedBandWord32_magnitude baseBits word (by omega)
  have hF := signedBandWord32_finite baseBits word hBase
  intro h0
  rcases b32_eq_zero_or_negZero _ hF h0 with hZ | hZ
  · rw [hZ] at hM; have hZM : Binary32.zero.magnitude = 0 := by decide
    omega
  · rw [hZ] at hM; have hZM : Binary32.zero.negate.magnitude = 0 := by decide
    omega

theorem initial_rtuParamsNonZero (cfg : AgentConfig) (seed : UInt64) :
    RtuParamsNonZero (State.initial cfg seed).rtuParams := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [State.initial_rtuParams_nuLog cfg seed i]
    have hMod : i.val % 8 = 0 ∨ i.val % 8 = 1 ∨ i.val % 8 = 2 ∨ i.val % 8 = 3 ∨
        i.val % 8 = 4 ∨ i.val % 8 = 5 ∨ i.val % 8 = 6 ∨ i.val % 8 = 7 := by omega
    rcases hMod with h | h | h | h | h | h | h | h
    · have hV : numerical32 (v2InitialNuLog i.val).value = 3 / 2 := by
        unfold v2InitialNuLog; rw [h]; decide +kernel
      rw [hV]; norm_num
    · have hV : numerical32 (v2InitialNuLog i.val).value = 1 := by
        unfold v2InitialNuLog; rw [h]; decide +kernel
      rw [hV]; norm_num
    · have hV : numerical32 (v2InitialNuLog i.val).value = 1 / 2 := by
        unfold v2InitialNuLog; rw [h]; decide +kernel
      rw [hV]; norm_num
    · have hV : numerical32 (v2InitialNuLog i.val).value = 1 / 4 := by
        unfold v2InitialNuLog; rw [h]; decide +kernel
      rw [hV]; norm_num
    · have hV : numerical32 (v2InitialNuLog i.val).value = -(1 / 2) := by
        unfold v2InitialNuLog; rw [h]; decide +kernel
      rw [hV]; norm_num
    · have hV : numerical32 (v2InitialNuLog i.val).value = -1 := by
        unfold v2InitialNuLog; rw [h]; decide +kernel
      rw [hV]; norm_num
    · have hV : numerical32 (v2InitialNuLog i.val).value = -(3 / 2) := by
        unfold v2InitialNuLog; rw [h]; decide +kernel
      rw [hV]; norm_num
    · have hV : numerical32 (v2InitialNuLog i.val).value = -(5 / 2) := by
        unfold v2InitialNuLog; rw [h]; decide +kernel
      rw [hV]; norm_num
  · rw [State.initial_rtuParams_thetaLog cfg seed i]
    have hV : numerical32 ThetaLogParam.default.value = -2 := by
      change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-22 : Int) = -2; norm_num
    rw [hV]; norm_num
  · obtain ⟨w, hw⟩ := State.initial_rtuParams_wx1_entry cfg seed i j
    rw [hw]
    have hB := v2NonZeroRtuWeight_bounds w
    exact ⟨fun h0 => by rw [h0, abs_zero] at hB; norm_num at hB, le_trans hB.2 (by norm_num)⟩
  · obtain ⟨w, hw⟩ := State.initial_rtuParams_wx2_entry cfg seed i j
    rw [hw]
    have hB := v2NonZeroRtuWeight_bounds w
    exact ⟨fun h0 => by rw [h0, abs_zero] at hB; norm_num at hB, le_trans hB.2 (by norm_num)⟩

theorem initial_trunkWeightsNonZero (cfg : AgentConfig) (seed : UInt64) :
    TrunkWeightsNonZero (State.initial cfg seed).trunk := by
  refine ⟨fun i j => ?_, fun k i => ?_⟩
  · obtain ⟨w, hw⟩ := State.initial_trunk_wIn_entry cfg seed i j
    have hw' : (((State.initial cfg seed).trunk.wIn.get i).get j) =
        if (i.val == j.val) = true then v2DiagTrunkWeight w else v2OffDiagInWeight w := hw
    rw [hw']
    split
    · have hA := v2DiagTrunkWeight_abs w
      exact ⟨fun h0 => by rw [h0, abs_zero] at hA; norm_num at hA,
        le_trans (le_of_eq hA) (by norm_num)⟩
    · exact ⟨b32_abs_ge_of_ne_zero_signedBand trunkOffDiagInBaseBits w (by decide) (by decide),
        le_trans (v2OffDiagInWeight_abs w) (by norm_num)⟩
  · obtain ⟨w, hw⟩ := State.initial_trunk_wOut_entry cfg seed k i
    have hw' : (((State.initial cfg seed).trunk.wOut.get k).get i) =
        if (k.val == i.val) = true then v2DiagTrunkWeight w else v2OffDiagOutWeight w := hw
    rw [hw']
    split
    · have hA := v2DiagTrunkWeight_abs w
      exact ⟨fun h0 => by rw [h0, abs_zero] at hA; norm_num at hA,
        le_trans (le_of_eq hA) (by norm_num)⟩
    · exact ⟨b32_abs_ge_of_ne_zero_signedBand trunkOffDiagOutBaseBits w (by decide) (by decide),
        le_trans (v2OffDiagOutWeight_abs w) (by norm_num)⟩

private theorem b64_eq_zero_or_negZero (x : Binary64) (hF : x.Finite) (h0 : numerical64 x = 0) :
    x = PortableTrig.zero64 ∨ x = PortableTrig.zero64.negate := by
  have hZ0 : PortableTrig.zero64.Finite := by decide
  have hZN : numerical64 PortableTrig.zero64 = 0 := by decide
  have hLe := (numerical64_order x PortableTrig.zero64 hF hZ0).mp (by rw [h0, hZN])
  have hGe := (numerical64_order PortableTrig.zero64 x hZ0 hF).mp (by rw [h0, hZN])
  have hZK : PortableTrig.zero64.key = 0 := by decide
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

private theorem b32_eq_of_num_nonzero (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hEq : numerical32 x = numerical32 y) (hNe : numerical32 x ≠ 0) : x = y := by
  have hKey : x.key = y.key := le_antisymm
    ((numerical32_order x y hx hy).mp (le_of_eq hEq))
    ((numerical32_order y x hy hx).mp (le_of_eq hEq.symm))
  have hxMagNe : x.magnitude ≠ 0 := fun hMag0 => by
    have hK0 : x.key = 0 := by rw [Binary32.key_eq_negative, hMag0]; split <;> rfl
    have hZF : Binary32.zero.Finite := by decide
    have hZN : numerical32 Binary32.zero = 0 := by decide
    have hGe := (numerical32_order .zero x hZF hx).mpr (by rw [hK0]; decide)
    have hLe := (numerical32_order x .zero hx hZF).mpr (by rw [hK0]; decide)
    rw [hZN] at hGe hLe; exact hNe (le_antisymm hLe hGe)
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

private theorem narrow_widen_eq_of_nonzero (x : Binary32) (hx : x.Finite)
    (hNe : numerical32 x ≠ 0) (hB : |numerical32 x| ≤ 100) (z : Binary64) (hz : z.Finite)
    (hz0 : numerical64 z = 0) :
    Conversion.narrow ((Conversion.widen x).add z) = x ∧
      Conversion.narrow ((Conversion.widen x).sub z) = x := by
  have hWF := Conversion.widen_finite x hx
  have hWN := numerical_widen_exact x hx
  have hAdd := b64_add_zero_r (Conversion.widen x) z hWF hz hz0
    (by rw [hWN]; exact le_trans hB (by norm_num))
  have hSubF := (binary64_sub_finite_error (Conversion.widen x) z hWF hz
    (by rw [hWN, hz0, sub_zero]; exact le_trans hB (by norm_num))).1
  have hSubR := binary64_sub_roundNearestEven (Conversion.widen x) z hWF hz hSubF
  rw [hz0, Rat.cast_zero, sub_zero, roundNearestEven_exact64 _ hWF] at hSubR
  have hSubN : numerical64 ((Conversion.widen x).sub z) = numerical32 x :=
    (Rat.cast_inj (α := ℝ).mp hSubR).trans hWN
  have hLim : (100 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by norm_num
  have hNarAddF : (Conversion.narrow ((Conversion.widen x).add z)).Finite :=
    narrow_finite_of_abs_lt _ hAdd.1 (by
      rw [hAdd.2, hWN, ← Rat.cast_abs]
      exact lt_of_le_of_lt (by exact_mod_cast hB) hLim)
  have hNarAddR := narrow_roundNearestEven _ hAdd.1 hNarAddF
  rw [hAdd.2, hWN, roundNearestEven_exact32 x hx] at hNarAddR
  have hNarSubF : (Conversion.narrow ((Conversion.widen x).sub z)).Finite :=
    narrow_finite_of_abs_lt _ hSubF (by
      rw [hSubN, ← Rat.cast_abs]
      exact lt_of_le_of_lt (by exact_mod_cast hB) hLim)
  have hNarSubR := narrow_roundNearestEven _ hSubF hNarSubF
  rw [hSubN, roundNearestEven_exact32 x hx] at hNarSubR
  exact ⟨b32_eq_of_num_nonzero _ x hNarAddF hx (Rat.cast_inj (α := ℝ).mp hNarAddR)
      (by rwa [Rat.cast_inj (α := ℝ).mp hNarAddR]),
    b32_eq_of_num_nonzero _ x hNarSubF hx (Rat.cast_inj (α := ℝ).mp hNarSubR)
      (by rwa [Rat.cast_inj (α := ℝ).mp hNarSubR])⟩

theorem prevControlOutputGrad_zero_of_zeroWeights (cfg : AgentConfig)
    (control : RealSwiftSarsaState cfg.sarsaCfg cfg.controlDim cfg.maxActions)
    (prev : PrevStep cfg)
    (hW : ∀ k : Fin cfg.latentDim,
      let w := ((control.heads.get prev.action).slots.get
        ⟨k.val, by unfold AgentConfig.controlDim; omega⟩).weight.value
      w.Finite ∧ numerical32 w = 0)
    (k : Fin cfg.latentDim) :
    ((prevControlOutputGradCosted cfg control prev).val.get k).Finite ∧
      numerical32 ((prevControlOutputGradCosted cfg control prev).val.get k) = 0 := by
  rw [prevControlOutputGrad_get_eq]
  dsimp only
  let slotIdx : Fin cfg.controlDim := ⟨k.val, by unfold AgentConfig.controlDim; omega⟩
  have hWk := hW k
  have hW64F := Conversion.widen_finite _ hWk.1
  have hW640 : numerical64 (Conversion.widen
      (((control.heads.get prev.action).slots.get slotIdx).weight.value)) = 0 := by
    rw [numerical_widen_exact _ hWk.1]; exact hWk.2
  have hScF : (Conversion.widen controlLatentScale32).Finite :=
    Conversion.widen_finite _ controlLatentScale32_fin
  have hM1 := b64_mul_zero_l _ _ hW64F hScF hW640
  have hZF := Conversion.widen_finite _ (prev.latent.get k).legal.1
  have hZB : |numerical32 (prev.latent.get k).value| ≤ 1 := by
    have hLo := (numerical32_order _ _ unitSigned.lowerFinite (prev.latent.get k).legal.1).mpr
      (prev.latent.get k).legal.2.1
    have hHi := (numerical32_order _ _ (prev.latent.get k).legal.1 unitSigned.upperFinite).mpr
      (prev.latent.get k).legal.2.2
    rw [unitSigned_lower_num] at hLo; rw [unitSigned_upper_num] at hHi
    exact abs_le.mpr ⟨hLo, hHi⟩
  have hZSq := binary64_mul_finite_error _ _ hZF hZF (by
    rw [numerical_widen_exact _ (prev.latent.get k).legal.1, abs_mul]
    exact le_trans (mul_le_mul hZB hZB (abs_nonneg _) zero_le_one) (by norm_num))
  have hZSqB : |numerical64 ((Conversion.widen (prev.latent.get k).value).mul
      (Conversion.widen (prev.latent.get k).value))| ≤ 2 := by
    have hT := abs_sub_abs_le_abs_sub
      (numerical64 ((Conversion.widen (prev.latent.get k).value).mul
        (Conversion.widen (prev.latent.get k).value)))
      (numerical32 (prev.latent.get k).value * numerical32 (prev.latent.get k).value)
    have h2 := hZSq.2; rw [numerical_widen_exact _ (prev.latent.get k).legal.1] at h2
    rw [abs_mul] at hT
    exact le_trans (sub_le_iff_le_add.mp (le_trans hT h2))
      (le_trans (add_le_add le_rfl (mul_le_mul hZB hZB (abs_nonneg _) zero_le_one)) (by norm_num))
  have hSechF := (binary64_sub_finite_error PortableTrig.one64 _ b64_one_fin hZSq.1 (by
    rw [b64_one_num]
    have hT := abs_sub (1 : ℚ) (numerical64 ((Conversion.widen (prev.latent.get k).value).mul
      (Conversion.widen (prev.latent.get k).value)))
    rw [abs_one] at hT
    exact le_trans hT (le_trans (add_le_add le_rfl hZSqB) (by norm_num)))).1
  have hM2 := b64_mul_zero_l _ _ hM1.1 hSechF hM1.2
  exact narrow_zero_of_num64 _ hM2.1 hM2.2

private theorem updateTraceWord_zero_of_zero (decay64 : Binary64)
    (hDecZero : decay64.mul (Conversion.widen CompactTrunk.zeroWeight.value) = PortableTrig.zero64)
    (grad64 : Binary64) (hGF : grad64.Finite) (hG0 : numerical64 grad64 = 0) :
    CompactTrunk.updateTraceWord decay64 CompactTrunk.zeroWeight grad64 =
      CompactTrunk.zeroWeight := by
  unfold CompactTrunk.updateTraceWord
  dsimp only
  rw [hDecZero]
  rcases b64_eq_zero_or_negZero grad64 hGF hG0 with hZ | hZ <;> rw [hZ] <;> decide

private theorem updateWeightWord_of_zeroTrace (signedScale64 : Binary64)
    (hSc : signedScale64.Finite) (w : Weight32)
    (hW : w = CompactTrunk.zeroWeight ∨
      (numerical32 w.value ≠ 0 ∧ |numerical32 w.value| ≤ 100)) :
    CompactTrunk.updateWeightWord signedScale64 w CompactTrunk.zeroWeight = w := by
  unfold CompactTrunk.updateWeightWord
  dsimp only
  have hM := b64_mul_zero_r signedScale64 (Conversion.widen CompactTrunk.zeroWeight.value) hSc
    widenZeroWeight_fin widenZeroWeight_num
  rcases hW with rfl | ⟨hNe, hB⟩
  · rcases b64_eq_zero_or_negZero _ hM.1 hM.2 with hZ | hZ <;> rw [hZ] <;> decide
  · have hEq := (narrow_widen_eq_of_nonzero w.value w.legal.1 hNe hB _ hM.1 hM.2).1
    rw [hEq]
    unfold Bounded32.projectSymmetric
    cases w with
    | mk val legal =>
      simp only [Bounded32.mk.injEq]
      exact weightDomain.symmetric_project_identity val legal

private theorem tanhDeriv_finite_local (h : Binary32) (hF : h.Finite) (hB : |numerical32 h| ≤ 1) :
    (CompactTrunk.Activation.tanh.derivativeOfOutput h).Finite := by
  unfold CompactTrunk.Activation.derivativeOfOutput
  have hWF := Conversion.widen_finite h hF
  have hWN := numerical_widen_exact h hF
  have hSq := binary64_mul_finite_error _ _ hWF hWF (by
    rw [hWN, abs_mul]
    exact le_trans (mul_le_mul hB hB (abs_nonneg _) zero_le_one) (by norm_num))
  have hSqB : |numerical64 ((Conversion.widen h).mul (Conversion.widen h))| ≤ 2 := by
    have hT := abs_sub_abs_le_abs_sub
      (numerical64 ((Conversion.widen h).mul (Conversion.widen h)))
      (numerical32 h * numerical32 h)
    have h2 := hSq.2; rw [hWN] at h2; rw [abs_mul] at hT
    exact le_trans (sub_le_iff_le_add.mp (le_trans hT h2))
      (le_trans (add_le_add le_rfl (mul_le_mul hB hB (abs_nonneg _) zero_le_one)) (by norm_num))
  have hOneF : CompactTrunk.one64.Finite := by decide
  have hOneN : numerical64 CompactTrunk.one64 = 1 := by
    have hE : CompactTrunk.one64 = PortableTrig.one64 := by decide
    rw [hE]; exact b64_one_num
  have hSub := binary64_sub_finite_error _ _ hOneF hSq.1 (by
    rw [hOneN]
    have hT := abs_sub (1 : ℚ) (numerical64 ((Conversion.widen h).mul (Conversion.widen h)))
    rw [abs_one] at hT
    exact le_trans hT (le_trans (add_le_add le_rfl hSqB) (by norm_num)))
  have hSubB : |numerical64 (CompactTrunk.one64.sub
      ((Conversion.widen h).mul (Conversion.widen h)))| ≤ 4 := by
    have hT := abs_sub_abs_le_abs_sub
      (numerical64 (CompactTrunk.one64.sub ((Conversion.widen h).mul (Conversion.widen h))))
      (numerical64 CompactTrunk.one64 - numerical64 ((Conversion.widen h).mul (Conversion.widen h)))
    have hT2 := abs_sub (1 : ℚ) (numerical64 ((Conversion.widen h).mul (Conversion.widen h)))
    have hSub2 := hSub.2; rw [hOneN] at hT hSub2; rw [abs_one] at hT2
    exact le_trans (sub_le_iff_le_add.mp (le_trans hT hSub2))
      (le_trans (add_le_add le_rfl (le_trans hT2 (add_le_add le_rfl hSqB))) (by norm_num))
  exact narrow_finite_of_abs_lt _ hSub.1 (by
    rw [← Rat.cast_abs]
    exact lt_of_le_of_lt (by exact_mod_cast hSubB)
      (by norm_num : (4 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int)))

private theorem b64_fold_zero {α : Type} (items : List α) (term : α → Binary64)
    (hT : ∀ x, (term x).Finite ∧ numerical64 (term x) = 0)
    (init : Binary64) (hIF : init.Finite) (hI0 : numerical64 init = 0) :
    (items.foldl (fun acc x => acc.add (term x)) init).Finite ∧
      numerical64 (items.foldl (fun acc x => acc.add (term x)) init) = 0 := by
  induction items generalizing init with
  | nil => exact ⟨hIF, hI0⟩
  | cons hd tl ih =>
    rw [List.foldl_cons]
    have hA := b64_add_zero_l init (term hd) hIF (hT hd).1 hI0
      (by rw [(hT hd).2, abs_zero]; norm_num)
    exact ih _ hA.1 (hA.2.trans (hT hd).2)

private theorem satIncU64_lt {x : UInt64} (hx : x.toNat ≤ 90) :
    (CompactTrunk.satIncU64 x).toNat = x.toNat + 1 := by
  unfold CompactTrunk.satIncU64
  have hNe : (x == 18446744073709551615) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro hEq
    have hN := congrArg UInt64.toNat hEq
    have hMax : (18446744073709551615 : UInt64).toNat = 2 ^ 64 - 1 := by decide
    omega
  rw [hNe]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [UInt64.toNat_add]
  have h1 : (1 : UInt64).toNat = 1 := by decide
  rw [h1, Nat.mod_eq_of_lt (by omega)]

private theorem acc64_zero_less_one (rate : UnitRate32) :
    let acc64 := (Conversion.widen CompactTrunk.zeroUnitRate.value).add
      ((Conversion.widen rate.value).mul (Binary64.ofUInt64 (0 : Nat).toUInt64))
    acc64.less CompactTrunk.one64 = true ∧
      Bounded32.project unitRange (Conversion.narrow acc64) = CompactTrunk.zeroUnitRate := by
  dsimp only
  have hRF := Conversion.widen_finite rate.value rate.legal.1
  have hM := b64_mul_zero_r (Conversion.widen rate.value) (Binary64.ofUInt64 (0 : Nat).toUInt64)
    hRF (by decide) (by decide)
  rcases b64_eq_zero_or_negZero _ hM.1 hM.2 with hZ | hZ <;> rw [hZ] <;>
    exact ⟨by decide, by decide⟩

private theorem trunk_dPre_zero {shape : CompactTrunk.Shape} (config : CompactTrunk.Config)
    (hAct : config.activation = .tanh) (trunk : TrunkState shape)
    (hidden : Vector Binary32 shape.hiddenDim)
    (hHid : ∀ i : Fin shape.hiddenDim, (hidden.get i).Finite ∧ |numerical32 (hidden.get i)| ≤ 1)
    (outputGrad : Vector Binary32 shape.outputDim)
    (hGrad : ∀ k : Fin shape.outputDim,
      (outputGrad.get k).Finite ∧ numerical32 (outputGrad.get k) = 0)
    (i : Fin shape.hiddenDim) :
    let dp := ((List.finRange shape.outputDim).foldl
      (fun (acc : Binary64) (k : Fin shape.outputDim) =>
        acc.add ((Conversion.widen (outputGrad.get k)).mul
          (Conversion.widen ((trunk.wOut.get k).get i).value)))
      CompactTrunk.zero64).mul
      (Conversion.widen (config.activation.derivativeOfOutput (hidden.get i)))
    dp.Finite ∧ numerical64 dp = 0 := by
  dsimp only
  have hFold := b64_fold_zero (List.finRange shape.outputDim)
    (fun k => (Conversion.widen (outputGrad.get k)).mul
      (Conversion.widen ((trunk.wOut.get k).get i).value))
    (fun k => b64_mul_zero_l _ _ (Conversion.widen_finite _ (hGrad k).1)
      (Conversion.widen_finite _ ((trunk.wOut.get k).get i).legal.1)
      (by rw [numerical_widen_exact _ (hGrad k).1]; exact (hGrad k).2))
    CompactTrunk.zero64 compactZero64_fin compactZero64_num
  have hDF : (Conversion.widen (config.activation.derivativeOfOutput (hidden.get i))).Finite := by
    rw [hAct]
    exact Conversion.widen_finite _ (tanhDeriv_finite_local _ (hHid i).1 (hHid i).2)
  exact b64_mul_zero_l _ _ hFold.1 hDF hFold.2

private theorem trunk_eligCount_zero {n : Nat} (thresh : UInt64) (hThresh : thresh.toNat = 100)
    (ages : Vector UInt64 n) (maxAge : Nat) (hAge : maxAge ≤ 90)
    (hAgeB : ∀ i : Fin n, (ages.get i).toNat ≤ maxAge) :
    (List.finRange n).foldl (fun (count : Nat) (i : Fin n) =>
      if thresh ≤ satIncU64 (ages.get i) then count + 1 else count) 0 = 0 := by
  have hGen : ∀ (xs : List (Fin n)) (acc : Nat),
      xs.foldl (fun (count : Nat) (i : Fin n) =>
        if thresh ≤ satIncU64 (ages.get i) then count + 1 else count) acc = acc := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons hd tl ih =>
      intro acc
      rw [List.foldl_cons]
      have hNotLe : ¬ (thresh ≤ satIncU64 (ages.get hd)) := by
        intro hLe
        have hN : thresh.toNat ≤ (satIncU64 (ages.get hd)).toNat := hLe
        have hBi : (ages.get hd).toNat ≤ maxAge := hAgeB hd
        have hInc := satIncU64_lt (le_trans hBi hAge)
        omega
      simp only [hNotLe, ↓reduceIte]
      exact ih acc
  exact hGen (List.finRange n) 0

theorem compactTrunk_step_preserves_weights_of_zeroGrad {shape : CompactTrunk.Shape}
    (config : CompactTrunk.Config) (hAct : config.activation = .tanh)
    (hThresh : config.maturityThreshold.toNat = 100)
    (hDecZero : (Conversion.widen config.traceDecay.value).mul
      (Conversion.widen CompactTrunk.zeroWeight.value) = PortableTrig.zero64)
    (init trunk : TrunkState shape) (maxAge : Nat) (hAge : maxAge ≤ 90)
    (hInv : TrunkWeightsAndZeroTraces init trunk maxAge)
    (hNZ : TrunkWeightsNonZero init)
    (x : Vector Binary32 shape.inputDim) (hx : ∀ j : Fin shape.inputDim, (x[j]).Finite)
    (outputGrad : Vector Binary32 shape.outputDim)
    (hGrad : ∀ k : Fin shape.outputDim, (outputGrad[k]).Finite ∧ numerical32 outputGrad[k] = 0)
    (tdError : Binary32) :
    TrunkWeightsAndZeroTraces init (CompactTrunk.step config trunk x outputGrad tdError).2
      (maxAge + 1) := by
  rcases hInv with ⟨hWIn, hBH, hWOut, hBO, hEIn, hEB, hEOut, hEOB, hAcc, hAgeB⟩
  have hGrad' : ∀ k : Fin shape.outputDim,
      (outputGrad.get k).Finite ∧ numerical32 (outputGrad.get k) = 0 := hGrad
  have hFwd := compactTrunk_forwardWithCache_finite config trunk x hx
  let cache := forwardWithCache config trunk x
  have hT1 : ∀ k : Fin shape.outputDim,
      updateTraceWord (Conversion.widen config.traceDecay.value) CompactTrunk.zeroWeight
        (Conversion.widen (outputGrad.get k)) = CompactTrunk.zeroWeight := fun k =>
    updateTraceWord_zero_of_zero _ hDecZero _ (Conversion.widen_finite _ (hGrad' k).1)
      (by rw [numerical_widen_exact _ (hGrad' k).1]; exact (hGrad' k).2)
  have hT2 : ∀ (k : Fin shape.outputDim) (i : Fin shape.hiddenDim),
      updateTraceWord (Conversion.widen config.traceDecay.value) CompactTrunk.zeroWeight
        ((Conversion.widen (outputGrad.get k)).mul (Conversion.widen (cache.hidden.get i))) =
      CompactTrunk.zeroWeight := fun k i => by
    have hM := b64_mul_zero_l _ _ (Conversion.widen_finite _ (hGrad' k).1)
      (Conversion.widen_finite _ (hFwd.2.1 i).1)
      (by rw [numerical_widen_exact _ (hGrad' k).1]; exact (hGrad' k).2)
    exact updateTraceWord_zero_of_zero _ hDecZero _ hM.1 hM.2
  have hdPre0 := fun i =>
    trunk_dPre_zero config hAct trunk cache.hidden hFwd.2.1 outputGrad hGrad' i
  have hT3 : ∀ i : Fin shape.hiddenDim,
      updateTraceWord (Conversion.widen config.traceDecay.value) CompactTrunk.zeroWeight _ =
      CompactTrunk.zeroWeight := fun i =>
    updateTraceWord_zero_of_zero _ hDecZero _ (hdPre0 i).1 (hdPre0 i).2
  have hT4 : ∀ (i : Fin shape.hiddenDim) (j : Fin shape.inputDim),
      updateTraceWord (Conversion.widen config.traceDecay.value) CompactTrunk.zeroWeight
        (Binary64.mul _ (Conversion.widen (cache.xNorm.get j))) =
      CompactTrunk.zeroWeight := fun i j => by
    have hM := b64_mul_zero_l _ _ (hdPre0 i).1 (Conversion.widen_finite _ (hFwd.1 j)) (hdPre0 i).2
    exact updateTraceWord_zero_of_zero _ hDecZero _ hM.1 hM.2
  have hTr := tracesL1_finite_and_nonneg trunk.eIn trunk.eBias trunk.eOut trunk.eOutBias
  have hScF := obgdSignedScale64_finite (alpha := config.stepSize) (kappa := config.obgdKappa)
    (delta := tdError) (traceL1 := tracesL1 trunk.eIn trunk.eBias trunk.eOut trunk.eOutBias)
    hTr.1 hTr.2.1 hTr.2.2
  have hW : ∀ w : Weight32,
      (w = CompactTrunk.zeroWeight ∨
        (∃ (i : Fin shape.hiddenDim) (j : Fin shape.inputDim), w = (trunk.wIn.get i).get j) ∨
        (∃ (k : Fin shape.outputDim) (i : Fin shape.hiddenDim), w = (trunk.wOut.get k).get i)) →
      CompactTrunk.updateWeightWord
        (obgdSignedScale64 config.stepSize config.obgdKappa tdError
          (tracesL1 trunk.eIn trunk.eBias trunk.eOut trunk.eOutBias))
        w CompactTrunk.zeroWeight = w := by
    intro w hw
    rcases hw with rfl | ⟨i, j, rfl⟩ | ⟨k, i, rfl⟩
    · exact updateWeightWord_of_zeroTrace _ hScF CompactTrunk.zeroWeight (Or.inl rfl)
    · rw [hWIn]
      exact updateWeightWord_of_zeroTrace _ hScF ((init.wIn.get i).get j) (Or.inr (hNZ.1 i j))
    · rw [hWOut]
      exact updateWeightWord_of_zeroTrace _ hScF ((init.wOut.get k).get i) (Or.inr (hNZ.2 k i))
  have hElig0 := trunk_eligCount_zero config.maturityThreshold hThresh trunk.age maxAge hAge hAgeB
  have hAccZ := acc64_zero_less_one config.replacementRate
  dsimp only at hAccZ
  have hRes := CompactTrunk.step_preserves_weights_and_traces_of config trunk x outputGrad tdError
    hBH hBO hEIn hEB hEOut hEOB hAcc hT1 hT2 hT3 hT4 hW hElig0 hAccZ.1
  dsimp only at hRes
  refine ⟨hRes.1.trans hWIn, hRes.2.1.trans hBH, hRes.2.2.1.trans hWOut, hRes.2.2.2.1.trans hBO,
    hRes.2.2.2.2.1.trans hEIn, hRes.2.2.2.2.2.1.trans hEB, hRes.2.2.2.2.2.2.1.trans hEOut,
    hRes.2.2.2.2.2.2.2.1.trans hEOB, hRes.2.2.2.2.2.2.2.2.1.trans hAccZ.2, fun i => ?_⟩
  have hAi : ((CompactTrunk.step config trunk x outputGrad tdError).2.age.get i) =
      satIncU64 (trunk.age.get i) := hRes.2.2.2.2.2.2.2.2.2 i
  have hBi : (trunk.age.get i).toNat ≤ maxAge := hAgeB i
  have hInc := satIncU64_lt (le_trans hBi hAge)
  rw [hAi]
  omega

private theorem rmsBackwardEntry_zero (denom64 meanDot negDelta64 dXNormJ : Binary64)
    (xNormJ : Binary32) (hDenF : denom64.Finite) (hDenPos : 0 < numerical64 denom64)
    (hMeanF : meanDot.Finite) (hMean0 : numerical64 meanDot = 0)
    (hNegF : negDelta64.Finite) (hDXF : dXNormJ.Finite) (hDX0 : numerical64 dXNormJ = 0)
    (hXF : xNormJ.Finite) :
    (rmsBackwardEntry denom64 meanDot negDelta64 dXNormJ xNormJ).Finite ∧
      numerical32 (rmsBackwardEntry denom64 meanDot negDelta64 dXNormJ xNormJ) = 0 := by
  unfold rmsBackwardEntry
  have hM := b64_mul_zero_l meanDot (Conversion.widen xNormJ) hMeanF
    (Conversion.widen_finite _ hXF) hMean0
  have hSub := b64_sub_zero_zero dXNormJ _ hDXF hM.1 hDX0 hM.2
  have hDiv := b64_div_zero_l _ denom64 hSub.1 hDenF hSub.2 (ne_of_gt hDenPos)
  have hSc := b64_mul_zero_r negDelta64 _ hNegF hDiv.1 hDiv.2
  have hNar := narrow_zero_of_num64 _ hSc.1 hSc.2
  simp only [decide_eq_true hNar.1, ↓reduceIte]
  exact hNar

private theorem trunkInputGrad_zero_of_zeroGrad (cfg : AgentConfig)
    (hAct : cfg.trunkCfg.activation = .tanh)
    (trunk : TrunkState cfg.trunkShape)
    (prevRtu32 : Vector Binary32 cfg.rtuFeatureDim)
    (hPrev : ∀ j : Fin cfg.rtuFeatureDim, (prevRtu32.get j).Finite)
    (outputGrad : Vector Binary32 cfg.latentDim)
    (hGrad : ∀ k : Fin cfg.latentDim,
      (outputGrad.get k).Finite ∧ numerical32 (outputGrad.get k) = 0)
    (tdError : Binary32) :
    let dy := (trunkInputGradCosted cfg trunk prevRtu32 outputGrad tdError).val
    (∀ u : Fin cfg.rtuUnits, (dy.1.get u).Finite ∧ numerical32 (dy.1.get u) = 0) ∧
    (∀ u : Fin cfg.rtuUnits, (dy.2.get u).Finite ∧ numerical32 (dy.2.get u) = 0) := by
  have hFwd := compactTrunk_forwardWithCache_finite cfg.trunkCfg trunk prevRtu32 hPrev
  let cache := forwardWithCache cfg.trunkCfg trunk prevRtu32
  let dPre : Vector Binary64 cfg.trunkHidden := Vector.ofFn fun i : Fin cfg.trunkHidden =>
    ((List.finRange cfg.latentDim).foldl (fun acc k =>
      acc.add ((Conversion.widen (outputGrad.get k)).mul
        (Conversion.widen ((trunk.wOut.get k).get i).value)))
      PortableTrig.zero64).mul
      (Conversion.widen (cfg.trunkCfg.activation.derivativeOfOutput (cache.hidden.get i)))
  have hdPre : ∀ i : Fin cfg.trunkHidden,
      (dPre.get i).Finite ∧ numerical64 (dPre.get i) = 0 := fun i => by
    dsimp only [dPre]
    rw [vec_get_ofFn]
    have hFold := b64_fold_zero (List.finRange cfg.latentDim)
      (fun k => (Conversion.widen (outputGrad.get k)).mul
        (Conversion.widen ((trunk.wOut.get k).get i).value))
      (fun k => b64_mul_zero_l _ _ (Conversion.widen_finite _ (hGrad k).1)
        (Conversion.widen_finite _ ((trunk.wOut.get k).get i).legal.1)
        (by rw [numerical_widen_exact _ (hGrad k).1]; exact (hGrad k).2))
      PortableTrig.zero64 b64_zero_fin b64_zero_num
    have hDF : (Conversion.widen (cfg.trunkCfg.activation.derivativeOfOutput
        (cache.hidden.get i))).Finite := by
      rw [hAct]
      exact Conversion.widen_finite _ (tanhDeriv_finite_local _ (hFwd.2.1 i).1 (hFwd.2.1 i).2)
    exact b64_mul_zero_l _ _ hFold.1 hDF hFold.2
  let dXNorm : Vector Binary64 cfg.rtuFeatureDim := Vector.ofFn fun j : Fin cfg.rtuFeatureDim =>
    (List.finRange cfg.trunkHidden).foldl (fun acc i =>
      acc.add ((dPre.get i).mul (Conversion.widen ((trunk.wIn.get i).get j).value)))
      PortableTrig.zero64
  have hdXNorm : ∀ j : Fin cfg.rtuFeatureDim,
      (dXNorm.get j).Finite ∧ numerical64 (dXNorm.get j) = 0 := fun j => by
    dsimp only [dXNorm]
    rw [vec_get_ofFn]
    exact b64_fold_zero (List.finRange cfg.trunkHidden)
      (fun i => (dPre.get i).mul (Conversion.widen ((trunk.wIn.get i).get j).value))
      (fun i => b64_mul_zero_l _ _ (hdPre i).1
        (Conversion.widen_finite _ ((trunk.wIn.get i).get j).legal.1) (hdPre i).2)
      PortableTrig.zero64 b64_zero_fin b64_zero_num
  let dotNorm : Binary64 := (List.finRange cfg.rtuFeatureDim).foldl (fun acc j =>
    acc.add ((dXNorm.get j).mul (Conversion.widen (cache.xNorm.get j)))) PortableTrig.zero64
  have hDotNorm : dotNorm.Finite ∧ numerical64 dotNorm = 0 :=
    b64_fold_zero (List.finRange cfg.rtuFeatureDim)
      (fun j => (dXNorm.get j).mul (Conversion.widen (cache.xNorm.get j)))
      (fun j => b64_mul_zero_l _ _ (hdXNorm j).1
        (Conversion.widen_finite _ (hFwd.1 j)) (hdXNorm j).2)
      PortableTrig.zero64 b64_zero_fin b64_zero_num
  have hU64 : UInt64.size = 2 ^ 64 := rfl
  have hDimLt : cfg.rtuFeatureDim.toUInt64.toNat < 2 ^ 53 := by
    have hB := cfg.rtuFeatureDimBound
    rw [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' (by omega)]; omega
  have hDimEq : cfg.rtuFeatureDim.toUInt64.toNat = cfg.rtuFeatureDim := by
    have hB := cfg.rtuFeatureDimBound
    rw [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' (by omega)]
  have hDimF : (Binary64.ofUInt64 cfg.rtuFeatureDim.toUInt64).Finite := by
    unfold Binary64.Finite Binary64.magnitude
    rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_left (ofUInt64_word_bound _ hDimLt)
  have hDimNe : numerical64 (Binary64.ofUInt64 cfg.rtuFeatureDim.toUInt64) ≠ 0 := by
    rw [numerical64_ofUInt64 _ hDimLt, hDimEq]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt cfg.rtuFeatureDimPos)
  have hMean := b64_div_zero_l _ _ hDotNorm.1 hDimF hDotNorm.2 hDimNe
  have hDenom := rmsDenom64_finite_and_pos cfg.rtuFeatureDimPos
    (Nat.le_trans cfg.rtuFeatureDimBound (by decide)) prevRtu32 hPrev cfg.trunkCfg.rmsEps
  have hNegF : (if decide tdError.Finite then Conversion.widen tdError.negate else
      PortableTrig.zero64).Finite := by
    split
    · rename_i hTd
      exact Conversion.widen_finite _ (binary32_negate_finite tdError (of_decide_eq_true hTd))
    · exact b64_zero_fin
  have hEq := trunkInputGrad_val_eq cfg trunk prevRtu32 outputGrad tdError
  dsimp only at hEq
  refine ⟨fun u => ?_, fun u => ?_⟩
  · let j1 : Fin cfg.rtuFeatureDim := ⟨u.val, by unfold AgentConfig.rtuFeatureDim; omega⟩
    let j1' : Fin cfg.trunkShape.inputDim :=
      ⟨u.val, by unfold AgentConfig.trunkShape AgentConfig.rtuFeatureDim; dsimp only; omega⟩
    rw [hEq.1 u]
    exact rmsBackwardEntry_zero _ _ _ _ _ hDenom.1 hDenom.2.2.1 hMean.1 hMean.2 hNegF
      (hdXNorm j1).1 (hdXNorm j1).2 (hFwd.1 j1')
  · let j2 : Fin cfg.rtuFeatureDim :=
      ⟨cfg.rtuUnits + u.val, by unfold AgentConfig.rtuFeatureDim; omega⟩
    let j2' : Fin cfg.trunkShape.inputDim :=
      ⟨cfg.rtuUnits + u.val, by
        unfold AgentConfig.trunkShape AgentConfig.rtuFeatureDim; dsimp only; omega⟩
    rw [hEq.2 u]
    exact rmsBackwardEntry_zero _ _ _ _ _ hDenom.1 hDenom.2.2.1 hMean.1 hMean.2 hNegF
      (hdXNorm j2).1 (hdXNorm j2).2 (hFwd.1 j2')

private theorem linearBackward_zero_of_zeroDy {units inputDim : Nat}
    (params : Acorn.DiagonalRtu.Params units inputDim)
    (rtuState : Acorn.DiagonalRtu.LinearState units inputDim)
    (dy1 dy2 : Vector Binary32 units)
    (hDy1 : ∀ u : Fin units, (dy1.get u).Finite ∧ numerical32 (dy1.get u) = 0)
    (hDy2 : ∀ u : Fin units, (dy2.get u).Finite ∧ numerical32 (dy2.get u) = 0) :
    let g := (Acorn.DiagonalRtu.linearBackwardCosted .tanh params rtuState dy1 dy2).val.1
    (∀ u : Fin units, (g.dNuLog.get u).Finite ∧ numerical32 (g.dNuLog.get u) = 0) ∧
    (∀ u : Fin units, (g.dThetaLog.get u).Finite ∧ numerical32 (g.dThetaLog.get u) = 0) ∧
    (∀ (u : Fin units) (j : Fin inputDim),
      ((g.dWx1.get u).get j).Finite ∧ numerical32 ((g.dWx1.get u).get j) = 0) ∧
    (∀ (u : Fin units) (j : Fin inputDim),
      ((g.dWx2.get u).get j).Finite ∧ numerical32 ((g.dWx2.get u).get j) = 0) := by
  have hDerivF : ∀ x : Binary32, x.Finite →
      (PostActivation.tanh.deriv64 (Conversion.widen x)).Finite := fun x hx => by
    unfold PostActivation.deriv64
    have hT := tanhWide64_finite_bounds_and_error (Conversion.widen x)
      (Conversion.widen_finite x hx)
    have hSq := binary64_mul_finite_error _ _ hT.1 hT.1 (by
      have hB : |numerical64 (PortableTrig.tanhWide64 (Conversion.widen x))| ≤ 1 :=
        abs_le.mpr ⟨hT.2.1, hT.2.2.1⟩
      rw [abs_mul]
      exact le_trans (mul_le_mul hB hB (abs_nonneg _) zero_le_one) (by norm_num))
    have hSqB : |numerical64 ((PortableTrig.tanhWide64 (Conversion.widen x)).mul
        (PortableTrig.tanhWide64 (Conversion.widen x)))| ≤ 2 := by
      have hB : |numerical64 (PortableTrig.tanhWide64 (Conversion.widen x))| ≤ 1 :=
        abs_le.mpr ⟨hT.2.1, hT.2.2.1⟩
      have hT2 := abs_sub_abs_le_abs_sub
        (numerical64 ((PortableTrig.tanhWide64 (Conversion.widen x)).mul
          (PortableTrig.tanhWide64 (Conversion.widen x))))
        (numerical64 (PortableTrig.tanhWide64 (Conversion.widen x)) *
          numerical64 (PortableTrig.tanhWide64 (Conversion.widen x)))
      rw [abs_mul] at hT2
      exact le_trans (sub_le_iff_le_add.mp (le_trans hT2 hSq.2))
        (le_trans (add_le_add le_rfl (mul_le_mul hB hB (abs_nonneg _) zero_le_one)) (by norm_num))
    exact (binary64_sub_finite_error PortableTrig.one64 _ b64_one_fin hSq.1 (by
      rw [b64_one_num]
      have hT2 := abs_sub (1 : ℚ) (numerical64 ((PortableTrig.tanhWide64 (Conversion.widen x)).mul
        (PortableTrig.tanhWide64 (Conversion.widen x))))
      rw [abs_one] at hT2
      exact le_trans hT2 (le_trans (add_le_add le_rfl hSqB) (by norm_num)))).1
  have hD1 : ∀ u : Fin units,
      let d1 := (Conversion.widen (dy1.get u)).mul
        (PostActivation.tanh.deriv64 (Conversion.widen (rtuState.h1.get u).value))
      d1.Finite ∧ numerical64 d1 = 0 := fun u =>
    b64_mul_zero_l _ _ (Conversion.widen_finite _ (hDy1 u).1)
      (hDerivF _ (rtuState.h1.get u).finite)
      (by rw [numerical_widen_exact _ (hDy1 u).1]; exact (hDy1 u).2)
  have hD2 : ∀ u : Fin units,
      let d2 := (Conversion.widen (dy2.get u)).mul
        (PostActivation.tanh.deriv64 (Conversion.widen (rtuState.h2.get u).value))
      d2.Finite ∧ numerical64 d2 = 0 := fun u =>
    b64_mul_zero_l _ _ (Conversion.widen_finite _ (hDy2 u).1)
      (hDerivF _ (rtuState.h2.get u).finite)
      (by rw [numerical_widen_exact _ (hDy2 u).1]; exact (hDy2 u).2)
  have hPairAdd : ∀ (a b : Binary64) (x y : Binary32),
      a.Finite → numerical64 a = 0 → b.Finite → numerical64 b = 0 →
      x.Finite → y.Finite →
      let res := Conversion.narrow ((a.mul (Conversion.widen x)).add (b.mul (Conversion.widen y)))
      res.Finite ∧ numerical32 res = 0 := fun a b x y haF ha0 hbF hb0 hxF hyF => by
    have m1 := b64_mul_zero_l a (Conversion.widen x) haF (Conversion.widen_finite x hxF) ha0
    have m2 := b64_mul_zero_l b (Conversion.widen y) hbF (Conversion.widen_finite y hyF) hb0
    have s := b64_add_zero_l _ _ m1.1 m2.1 m1.2 (by rw [m2.2, abs_zero]; norm_num)
    exact narrow_zero_of_num64 _ s.1 (s.2.trans m2.2)
  have hPairSub : ∀ (a b : Binary64) (x y : Binary32),
      a.Finite → numerical64 a = 0 → b.Finite → numerical64 b = 0 →
      x.Finite → y.Finite →
      let res := Conversion.narrow ((a.mul (Conversion.widen x)).sub (b.mul (Conversion.widen y)))
      res.Finite ∧ numerical32 res = 0 := fun a b x y haF ha0 hbF hb0 hxF hyF => by
    have m1 := b64_mul_zero_l a (Conversion.widen x) haF (Conversion.widen_finite x hxF) ha0
    have m2 := b64_mul_zero_l b (Conversion.widen y) hbF (Conversion.widen_finite y hyF) hb0
    have s := b64_sub_zero_zero _ _ m1.1 m2.1 m1.2 m2.2
    exact narrow_zero_of_num64 _ s.1 s.2
  unfold Acorn.DiagonalRtu.linearBackwardCosted
  simp only [CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.op_val, CostedWith.pure_val]
  refine ⟨fun u => ?_, fun u => ?_, fun u j => ?_, fun u j => ?_⟩
  · rw [vec_get_ofFn, vec_get_ofFn, vec_get_ofFn]
    exact hPairAdd _ _ _ _ (hD1 u).1 (hD1 u).2 (hD2 u).1 (hD2 u).2
      (rtuState.dNu1.get u).finite (rtuState.dNu2.get u).finite
  · rw [vec_get_ofFn, vec_get_ofFn, vec_get_ofFn]
    exact hPairAdd _ _ _ _ (hD1 u).1 (hD1 u).2 (hD2 u).1 (hD2 u).2
      (rtuState.dTheta1.get u).finite (rtuState.dTheta2.get u).finite
  · rw [vec_get_ofFn, vec_get_ofFn, vec_get_ofFn, vec_get_ofFn]
    exact hPairAdd _ _ _ _ (hD1 u).1 (hD1 u).2 (hD2 u).1 (hD2 u).2
      ((rtuState.dWxDiag.get u).get j).finite ((rtuState.dWxCross.get u).get j).finite
  · rw [vec_get_ofFn, vec_get_ofFn, vec_get_ofFn, vec_get_ofFn]
    exact hPairSub _ _ _ _ (hD2 u).1 (hD2 u).2 (hD1 u).1 (hD1 u).2
      ((rtuState.dWxDiag.get u).get j).finite ((rtuState.dWxCross.get u).get j).finite

private theorem safeSubStep32_unchanged_of_zeroGrad (current grad stepSize : Binary32)
    (hCF : current.Finite) (hCNe : numerical32 current ≠ 0) (hCB : |numerical32 current| ≤ 100)
    (hGF : grad.Finite) (hG0 : numerical32 grad = 0) :
    Acorn.DiagonalRtu.safeSubStep32 current grad stepSize = current := by
  unfold Acorn.DiagonalRtu.safeSubStep32
  by_cases hSF : stepSize.Finite
  · simp only [hGF, hSF, decide_true, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    have hM := b64_mul_zero_r (Conversion.widen stepSize) (Conversion.widen grad)
      (Conversion.widen_finite _ hSF) (Conversion.widen_finite _ hGF)
      (by rw [numerical_widen_exact _ hGF, hG0])
    have hEq := (narrow_widen_eq_of_nonzero current hCF hCNe hCB _ hM.1 hM.2).2
    rw [hEq, decide_eq_true hCF]; rfl
  · simp only [hSF, decide_false, Bool.not_false, Bool.or_true, ↓reduceIte]

private theorem safeBoundedSubStep32_unchanged_of_zeroGrad {range : Interval32}
    (current : Bounded32 range) (grad stepSize : Binary32)
    (hCNe : numerical32 current.value ≠ 0) (hCB : |numerical32 current.value| ≤ 100)
    (hGF : grad.Finite) (hG0 : numerical32 grad = 0) :
    Acorn.DiagonalRtu.safeBoundedSubStep32 current grad stepSize = current := by
  unfold Acorn.DiagonalRtu.safeBoundedSubStep32
  by_cases hSF : stepSize.Finite
  · simp only [hGF, hSF, decide_true, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte]
    have hM := b64_mul_zero_r (Conversion.widen stepSize) (Conversion.widen grad)
      (Conversion.widen_finite _ hSF) (Conversion.widen_finite _ hGF)
      (by rw [numerical_widen_exact _ hGF, hG0])
    have hEq := (narrow_widen_eq_of_nonzero current.value current.legal.1 hCNe hCB _ hM.1 hM.2).2
    rw [hEq, decide_eq_true current.legal.1]
    simp only [↓reduceIte]
    unfold Bounded32.project
    cases current with
    | mk val legal =>
      simp only [Bounded32.mk.injEq]
      exact range.saturate_identity val legal
  · simp only [hSF, decide_false, Bool.not_false, Bool.or_true, ↓reduceIte]

private theorem applyParamUpdate_unchanged_of_zeroGrad {units inputDim : Nat}
    (params : Acorn.DiagonalRtu.Params units inputDim)
    (grad : Acorn.DiagonalRtu.ParamGrad units inputDim) (stepSize : Binary32)
    (hRtuNZ : RtuParamsNonZero params)
    (hG : (∀ u : Fin units,
        (grad.dNuLog.get u).Finite ∧ numerical32 (grad.dNuLog.get u) = 0) ∧
      (∀ u : Fin units,
        (grad.dThetaLog.get u).Finite ∧ numerical32 (grad.dThetaLog.get u) = 0) ∧
      (∀ (u : Fin units) (j : Fin inputDim),
        ((grad.dWx1.get u).get j).Finite ∧ numerical32 ((grad.dWx1.get u).get j) = 0) ∧
      (∀ (u : Fin units) (j : Fin inputDim),
        ((grad.dWx2.get u).get j).Finite ∧ numerical32 ((grad.dWx2.get u).get j) = 0)) :
    Acorn.DiagonalRtu.applyParamUpdate params grad stepSize = params := by
  unfold Acorn.DiagonalRtu.applyParamUpdate
  cases params with
  | mk nuLog thetaLog wx1 wx2 =>
    congr 1
    · ext i hi
      simp only [Vector.getElem_ofFn]
      exact safeBoundedSubStep32_unchanged_of_zeroGrad (nuLog.get ⟨i, hi⟩) _ stepSize
        (hRtuNZ.1 ⟨i, hi⟩).1 (hRtuNZ.1 ⟨i, hi⟩).2 (hG.1 ⟨i, hi⟩).1 (hG.1 ⟨i, hi⟩).2
    · ext i hi
      simp only [Vector.getElem_ofFn]
      exact safeBoundedSubStep32_unchanged_of_zeroGrad (thetaLog.get ⟨i, hi⟩) _ stepSize
        (hRtuNZ.2.1 ⟨i, hi⟩).1 (hRtuNZ.2.1 ⟨i, hi⟩).2
        (hG.2.1 ⟨i, hi⟩).1 (hG.2.1 ⟨i, hi⟩).2
    · ext i hi j hj
      simp only [Vector.getElem_ofFn]
      have hNZ := hRtuNZ.2.2.1 ⟨i, hi⟩ ⟨j, hj⟩
      have hGj := hG.2.2.1 ⟨i, hi⟩ ⟨j, hj⟩
      have hEq := safeSubStep32_unchanged_of_zeroGrad ((wx1.get ⟨i, hi⟩).get ⟨j, hj⟩).value
        ((grad.dWx1.get ⟨i, hi⟩).get ⟨j, hj⟩) stepSize
        ((wx1.get ⟨i, hi⟩).get ⟨j, hj⟩).finite hNZ.1 hNZ.2 hGj.1 hGj.2
      change (⟨safeSubStep32 ((wx1.get ⟨i, hi⟩).get ⟨j, hj⟩).value
        ((grad.dWx1.get ⟨i, hi⟩).get ⟨j, hj⟩) stepSize, _⟩ : Finite32) =
        (wx1.get ⟨i, hi⟩).get ⟨j, hj⟩
      cases hElem : (wx1.get ⟨i, hi⟩).get ⟨j, hj⟩ with
      | mk val fin =>
        rw [hElem] at hEq
        simp only [Finite32.mk.injEq]
        exact hEq
    · ext i hi j hj
      simp only [Vector.getElem_ofFn]
      have hNZ := hRtuNZ.2.2.2 ⟨i, hi⟩ ⟨j, hj⟩
      have hGj := hG.2.2.2 ⟨i, hi⟩ ⟨j, hj⟩
      have hEq := safeSubStep32_unchanged_of_zeroGrad ((wx2.get ⟨i, hi⟩).get ⟨j, hj⟩).value
        ((grad.dWx2.get ⟨i, hi⟩).get ⟨j, hj⟩) stepSize
        ((wx2.get ⟨i, hi⟩).get ⟨j, hj⟩).finite hNZ.1 hNZ.2 hGj.1 hGj.2
      change (⟨safeSubStep32 ((wx2.get ⟨i, hi⟩).get ⟨j, hj⟩).value
        ((grad.dWx2.get ⟨i, hi⟩).get ⟨j, hj⟩) stepSize, _⟩ : Finite32) =
        (wx2.get ⟨i, hi⟩).get ⟨j, hj⟩
      cases hElem : (wx2.get ⟨i, hi⟩).get ⟨j, hj⟩ with
      | mk val fin =>
        rw [hElem] at hEq
        simp only [Finite32.mk.injEq]
        exact hEq

theorem updateTrunkAndRtu_preserves_of_zeroWeights (cfg : AgentConfig)
    (hAct : cfg.trunkCfg.activation = .tanh)
    (hThresh : cfg.trunkCfg.maturityThreshold.toNat = 100)
    (hDecZero : (Conversion.widen cfg.trunkCfg.traceDecay.value).mul
      (Conversion.widen CompactTrunk.zeroWeight.value) = PortableTrig.zero64)
    (initTrunk : TrunkState cfg.trunkShape) (maxAge : Nat) (hAge : maxAge ≤ 90)
    (state : State cfg) (prev : PrevStep cfg) (tdError : Binary32)
    (hTrunkInv : TrunkWeightsAndZeroTraces initTrunk state.trunk maxAge)
    (hTrunkNZ : TrunkWeightsNonZero initTrunk)
    (hRtuNZ : RtuParamsNonZero state.rtuParams)
    (hW : ∀ k : Fin cfg.latentDim,
      let w := ((state.control.heads.get prev.action).slots.get
        ⟨k.val, by unfold AgentConfig.controlDim; omega⟩).weight.value
      w.Finite ∧ numerical32 w = 0) :
    let res := (updateTrunkAndRtuCosted cfg state prev tdError).val
    res.1 = state.rtuParams ∧ TrunkWeightsAndZeroTraces initTrunk res.2 (maxAge + 1) := by
  have hGrad : ∀ k : Fin cfg.latentDim,
      ((prevControlOutputGradCosted cfg state.control prev).val.get k).Finite ∧
      numerical32 ((prevControlOutputGradCosted cfg state.control prev).val.get k) = 0 :=
    prevControlOutputGrad_zero_of_zeroWeights cfg state.control prev hW
  have hPrevF : ∀ j : Fin cfg.rtuFeatureDim,
      ((finiteRtuFeatsToBinary32 prev.rtuFeats).get j).Finite := fun j => by
    unfold finiteRtuFeatsToBinary32; rw [vec_get_ofFn]; exact (prev.rtuFeats.get j).finite
  have hTrunkOut : TrunkWeightsAndZeroTraces initTrunk
      (updateTrunkAndRtuCosted cfg state prev tdError).val.2 (maxAge + 1) := by
    rw [updateTrunkAndRtu_trunk_eq]
    exact compactTrunk_step_preserves_weights_of_zeroGrad cfg.trunkCfg hAct hThresh hDecZero
      initTrunk state.trunk maxAge hAge hTrunkInv hTrunkNZ
      (finiteRtuFeatsToBinary32 prev.rtuFeats) hPrevF
      (prevControlOutputGradCosted cfg state.control prev).val hGrad tdError
  have hDy := trunkInputGrad_zero_of_zeroGrad cfg hAct state.trunk
    (finiteRtuFeatsToBinary32 prev.rtuFeats) hPrevF
    (prevControlOutputGradCosted cfg state.control prev).val hGrad tdError
  have hBack := linearBackward_zero_of_zeroDy state.rtuParams state.rtuState _ _ hDy.1 hDy.2
  have hRtuOut : (updateTrunkAndRtuCosted cfg state prev tdError).val.1 = state.rtuParams := by
    rw [updateTrunkAndRtu_rtu_eq]
    exact applyParamUpdate_unchanged_of_zeroGrad state.rtuParams _ _ hRtuNZ hBack
  exact ⟨hRtuOut, hTrunkOut⟩

theorem probeCfg_trunk_decZero :
    (Conversion.widen probeCfg.trunkCfg.traceDecay.value).mul
      (Conversion.widen Acorn.CompactTrunk.zeroWeight.value) = PortableTrig.zero64 := by
  decide

theorem updateTrunkAndRtu_preserves_probeCfg (seed : UInt64) (maxAge : Nat) (hAge : maxAge ≤ 90)
    (state : State probeCfg) (prev : PrevStep probeCfg) (tdError : Binary32)
    (hRP : state.rtuParams = (State.initial probeCfg seed).rtuParams)
    (hTrunkInv : TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk state.trunk maxAge)
    (hW : ∀ k : Fin 16,
      let w := ((state.control.heads.get prev.action).slots.get
        ⟨k.val, by change k.val < 17; omega⟩).weight.value
      w.Finite ∧ numerical32 w = 0) :
    let res := (updateTrunkAndRtuCosted probeCfg state prev tdError).val
    res.1 = (State.initial probeCfg seed).rtuParams ∧
      TrunkWeightsAndZeroTraces (State.initial probeCfg seed).trunk res.2 (maxAge + 1) := by
  have hRes := updateTrunkAndRtu_preserves_of_zeroWeights probeCfg rfl (by decide)
    probeCfg_trunk_decZero (State.initial probeCfg seed).trunk maxAge hAge state prev tdError
    hTrunkInv (initial_trunkWeightsNonZero probeCfg seed)
    (hRP.symm ▸ initial_rtuParamsNonZero probeCfg seed) hW
  exact ⟨hRes.1.trans hRP, hRes.2⟩

end AcornVerif.V2.AgentV2PerceivingFrame2Rep
