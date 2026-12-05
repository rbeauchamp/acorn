module

public import AcornAgentV2.Step
public import AcornContractsVerif.CurrentDivision
public import AcornVerif.V2.CompactTrunk
public import AcornVerif.V2.DiagonalRtu
public import AcornVerif.V2.RealSwiftTd
public import AcornVerif.PortableActivationError
public import AcornVerif.PortableExpError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

namespace AcornVerif.V2.AgentV2Sensitivity

open Acorn Acorn.Poly Acorn.Wire
open Acorn.CompactTrunk Acorn.DiagonalRtu Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentDivision AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase
open AcornVerif.V2.CompactTrunk AcornVerif.V2.DiagonalRtu AcornVerif.V2.RealSwiftTd
open AcornVerif.PortableActivationError AcornVerif.PortableExpError
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat

private theorem vec_get_map {α β : Type} {n : Nat} (f : α → β) (v : Vector α n) (i : Fin n) :
    (v.map f).get i = f (v.get i) := by simp [Vector.get]

private theorem vec_get_ofFn {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := Vector.getElem_ofFn i.isLt

private theorem vec_get_replicate {α : Type} {n : Nat} (a : α) (i : Fin n) :
    (Vector.replicate n a).get i = a := Vector.getElem_replicate i.isLt

private theorem vec_get_mapFinIdx {α β : Type} {n : Nat} (v : Vector α n)
    (f : (k : Nat) → α → k < n → β) (i : Fin n) :
    (v.mapFinIdx f).get i = f i.val (v.get i) i.isLt := Vector.getElem_mapFinIdx i.isLt

private theorem b64_zero_fin : PortableTrig.zero64.Finite := by decide

private theorem b64_zero_num : numerical64 PortableTrig.zero64 = 0 := by decide

private theorem compactZero64_fin : CompactTrunk.zero64.Finite := by decide

private theorem compactZero64_num : numerical64 CompactTrunk.zero64 = 0 := by
  have hEq : CompactTrunk.zero64 = PortableTrig.zero64 := by decide
  rw [hEq]; exact b64_zero_num

private theorem b64OfZero_fin : (Binary64.ofUInt64 0).Finite := by decide

private theorem b64OfZero_num : numerical64 (Binary64.ofUInt64 0) = 0 := by
  have hEq : Binary64.ofUInt64 0 = PortableTrig.zero64 := by decide
  rw [hEq]; exact b64_zero_num

private theorem widenZeroWeight_fin :
    (Conversion.widen CompactTrunk.zeroWeight.value).Finite :=
  Conversion.widen_finite _ (by decide)

private theorem widenZeroWeight_num :
    numerical64 (Conversion.widen CompactTrunk.zeroWeight.value) = 0 := by
  rw [numerical_widen_exact _ (by decide)]; exact binary32_zero_numerical

def emptyObs (maxTokens maxScalars : Nat) : StructuredObs maxTokens maxScalars where
  tokens := []
  tokensBounded := Nat.zero_le _
  scalars := Vector.replicate maxScalars ⟨Binary32.zero, by decide⟩
  scalarMask := Vector.replicate maxScalars false

def singleTokenObs {maxTokens maxScalars : Nat} (hTok : 0 < maxTokens)
    (word : Features.SensorWord) : StructuredObs maxTokens maxScalars where
  tokens := [word]
  tokensBounded := hTok
  scalars := Vector.replicate maxScalars ⟨Binary32.zero, by decide⟩
  scalarMask := Vector.replicate maxScalars false

def singleScalarObs {maxTokens maxScalars : Nat} (idx : Fin maxScalars) (val : UnitScalar) :
    StructuredObs maxTokens maxScalars where
  tokens := []
  tokensBounded := Nat.zero_le _
  scalars := (Vector.replicate maxScalars ⟨Binary32.zero, by decide⟩).set idx.val val idx.isLt
  scalarMask := (Vector.replicate maxScalars false).set idx.val true idx.isLt

private theorem b32_eq_zero_or_negZero (x : Binary32) (hF : x.Finite) (h0 : numerical32 x = 0) :
    x = Binary32.zero ∨ x = Binary32.zero.negate := by
  have hZ : Binary32.zero.Finite := by decide
  have hZ0 : numerical32 Binary32.zero = 0 := binary32_zero_numerical
  have hLe : x.key ≤ Binary32.zero.key :=
    (numerical32_order x .zero hF hZ).mp (by rw [h0, hZ0])
  have hGe : Binary32.zero.key ≤ x.key :=
    (numerical32_order .zero x hZ hF).mp (by rw [h0, hZ0])
  have hK : x.key = 0 := by
    have hZK : Binary32.zero.key = 0 := by decide
    omega
  rw [Binary32.key_eq_negative] at hK
  have hMag : x.magnitude = 0 := by
    cases hNeg : x.negative <;> simp only [hNeg, ↓reduceIte, Bool.false_eq_true] at hK <;> omega
  unfold Binary32.magnitude at hMag
  have hAnd : x.bits.toNat &&& (0x7fffffff : UInt32).toNat = 0 := by
    simpa [UInt32.toNat_and] using hMag
  have hMod : x.bits.toNat % 2 ^ 31 = 0 := by
    have hMask : (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 := by decide
    rw [hMask, Nat.and_two_pow_sub_one_eq_mod] at hAnd
    exact hAnd
  have hLt := x.bits.toNat_lt
  have hCases : x.bits.toNat = 0 ∨ x.bits.toNat = 2 ^ 31 := by omega
  rcases hCases with hC | hC
  · left; cases x; congr; exact UInt32.toNat_inj.mp hC
  · right; cases x; congr; exact UInt32.toNat_inj.mp (hC.trans (by decide))

private theorem b64_mul_zero_l (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) : (x.mul y).Finite ∧ numerical64 (x.mul y) = 0 := by
  have hF := (binary64_mul_finite_error x y hx hy (by rw [hx0]; norm_num)).1
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
  exact ⟨hF, by exact_mod_cast hR⟩

private theorem b64_mul_zero_r (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical64 y = 0) : (x.mul y).Finite ∧ numerical64 (x.mul y) = 0 := by
  have hF := (binary64_mul_finite_error x y hx hy (by rw [hy0]; norm_num)).1
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hR
  exact ⟨hF, by exact_mod_cast hR⟩

private theorem b64_add_zero_l (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) (hyB : |numerical64 y| ≤ 4000) :
    (x.add y).Finite ∧ numerical64 (x.add y) = numerical64 y := by
  have hF := (binary64_add_finite_error x y hx hy (by rw [hx0, zero_add]; linarith)).1
  have hR := binary64_add_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_add, roundNearestEven_exact64 y hy] at hR
  exact ⟨hF, by exact_mod_cast hR⟩

private theorem b64_add_zero_r (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical64 y = 0) (hxB : |numerical64 x| ≤ 4000) :
    (x.add y).Finite ∧ numerical64 (x.add y) = numerical64 x := by
  have hF := (binary64_add_finite_error x y hx hy (by rw [hy0, add_zero]; linarith)).1
  have hR := binary64_add_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, add_zero, roundNearestEven_exact64 x hx] at hR
  exact ⟨hF, by exact_mod_cast hR⟩

private theorem b64_sub_zero_zero (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) (hy0 : numerical64 y = 0) :
    (x.sub y).Finite ∧ numerical64 (x.sub y) = 0 := by
  have hF := (binary64_sub_finite_error x y hx hy (by rw [hx0, hy0]; norm_num)).1
  have hR := binary64_sub_roundNearestEven x y hx hy hF
  rw [hx0, hy0, Rat.cast_zero, sub_self, roundNearestEven_zero] at hR
  exact ⟨hF, by exact_mod_cast hR⟩

private theorem b64_div_zero_l (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) (hyNe : numerical64 y ≠ 0) :
    (x.div y).Finite ∧ numerical64 (x.div y) = 0 := by
  have hF := (binary64_div_finite_error x y hx hy hyNe (by rw [hx0, zero_div]; norm_num)).1
  have hR := binary64_div_roundNearestEven x y hx hy hyNe hF
  rw [hx0, Rat.cast_zero, zero_div, roundNearestEven_zero] at hR
  exact ⟨hF, by exact_mod_cast hR⟩

private theorem narrow_zero_of_num64 (y : Binary64) (hy : y.Finite) (hy0 : numerical64 y = 0) :
    (Conversion.narrow y).Finite ∧ numerical32 (Conversion.narrow y) = 0 := by
  have hF := narrow_finite_of_abs_lt y hy (by rw [hy0]; norm_num)
  have hR := narrow_roundNearestEven y hy hF
  rw [hy0, Rat.cast_zero, roundNearestEven_zero] at hR
  exact ⟨hF, by exact_mod_cast hR⟩

private theorem narrow_error_of_abs_le (y : Binary64) (hy : y.Finite) (hB : |numerical64 y| ≤ 16) :
    (Conversion.narrow y).Finite ∧
      |numerical32 (Conversion.narrow y) - numerical64 y| ≤ 1 / 1048576 := by
  have hBR : |(numerical64 y : ℝ)| ≤ (2 : ℝ) ^ (4 : Int) := by
    have h1 : |(numerical64 y : ℝ)| ≤ 16 := by exact_mod_cast hB
    norm_num; exact h1
  have hF : (Conversion.narrow y).Finite :=
    narrow_finite_of_abs_lt y hy (lt_of_le_of_lt hBR (by norm_num))
  have hR := narrow_roundNearestEven y hy hF
  have hHalf := roundNearestEven_half_ulp Format.binary32 (numerical64 y : ℝ)
  have hU := ulp_mono Format.binary32 (abs_nonneg _) hBR
  rw [ulp_abs, ulp_zpow] at hU
  norm_num [Format.targetExponent, Format.mantissaBits, Format.minExponent] at hU
  have hErrR : |((numerical32 (Conversion.narrow y) : ℚ) : ℝ) - (numerical64 y : ℝ)| ≤
      1 / 1048576 := by rw [hR]; linarith
  exact ⟨hF, (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hErrR)⟩

private theorem b64_finite_not_nan (x : Binary64) (h : x.Finite) : x.isNaN = false := by
  change decide (x.magnitude > 0x7ff0000000000000) = false
  rw [decide_eq_false_iff_not]
  exact Nat.not_lt_of_ge (Nat.le_of_lt h)

private theorem tanh_eq_zero_of_num32 (x : Binary32) (hx : x.Finite) (h0 : numerical32 x = 0) :
    Portable.tanh x = Binary32.zero := by
  rcases b32_eq_zero_or_negZero x hx h0 with rfl | rfl <;> decide

private theorem tanhWide64_zero_of_num64 (x : Binary64) (hx : x.Finite) (h0 : numerical64 x = 0) :
    (PortableTrig.tanhWide64 x).Finite ∧ numerical64 (PortableTrig.tanhWide64 x) = 0 := by
  unfold PortableTrig.tanhWide64
  have hNN : x.isNaN = false := b64_finite_not_nan x hx
  have hMag0 : PortableTrig.isZero64 x = true := by
    have hU : (Conversion.magnitudeUnits64 x : ℚ) * (2 : ℚ) ^ (-1074 : Int) = 0 := by
      have hNum := numerical64_units x hx
      rw [h0] at hNum
      cases hSg : UnpackedFloat.Sign.ofBitVec
          (UnpackedFloat.unpackSign (spec := Format.binary64) x.bits.toBitVec) <;>
        simp only [hSg, signCoefficient] at hNum <;> linarith
    have hPow : (0 : ℚ) < (2 : ℚ) ^ (-1074 : Int) := zpow_pos (by norm_num) _
    have hMag : Conversion.magnitudeUnits64 x = 0 := by
      have hQ : (Conversion.magnitudeUnits64 x : ℚ) = 0 := by nlinarith
      exact_mod_cast hQ
    rw [Conversion.fields64_units] at hMag; dsimp only at hMag
    have hExp0 : ((x.bits >>> 52) &&& 0x7ff).toNat = 0 := by
      by_contra hNe
      rw [ite_eq_right hNe] at hMag
      have hPos : 0 < (2 ^ 52 + (x.bits &&& 0xfffffffffffff).toNat) *
          2 ^ (((x.bits >>> 52) &&& 0x7ff).toNat - 1) :=
        Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      omega
    rw [ite_eq_left hExp0] at hMag
    have hFracMod : x.bits.toNat % 2 ^ 52 = 0 := by
      have hM : (0xfffffffffffff : UInt64).toNat = 2 ^ 52 - 1 := by decide
      rw [UInt64.toNat_and, hM, Nat.and_two_pow_sub_one_eq_mod] at hMag
      exact hMag
    have hExpMod : (x.bits.toNat / 2 ^ 52) % 2 ^ 11 = 0 := by
      have hM : (0x7ff : UInt64).toNat = 2 ^ 11 - 1 := by decide
      have hS : (52 : UInt64).toNat % 64 = 52 := by decide
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hS, Nat.shiftRight_eq_div_pow, hM,
        Nat.and_two_pow_sub_one_eq_mod] at hExp0
      exact hExp0
    have hLt := x.bits.toNat_lt
    have hM63 : (0x7fffffffffffffff : UInt64).toNat = 2 ^ 63 - 1 := by decide
    have hAnd : (x.bits &&& (0x7fffffffffffffff : UInt64)).toNat = 0 := by
      rw [UInt64.toNat_and, hM63, Nat.and_two_pow_sub_one_eq_mod]; omega
    unfold PortableTrig.isZero64
    exact beq_iff_eq.mpr (UInt64.toNat_inj.mp hAnd)
  simp only [hNN, hMag0, Bool.false_eq_true, ↓reduceIte]
  exact ⟨b64_zero_fin, b64_zero_num⟩

private theorem foldl_scalar_allFalse {maxScalars : Nat} (scalarBuckets : Nat)
    (hPos : 0 < scalarBuckets) (scalars : Vector UnitScalar maxScalars)
    (items : List (Fin maxScalars))
    (acc : Vector Binary64 scalarBuckets × Vector Binary64 scalarBuckets) :
    items.foldl
      (fun a idx =>
        if (Vector.replicate maxScalars false).get idx = true then
          let b : Fin scalarBuckets := ⟨idx.val % scalarBuckets, Nat.mod_lt _ hPos⟩
          let valSum := (a.1.get b).add (Conversion.widen (scalars.get idx).value)
          let maskSum := (a.2.get b).add PortableTrig.one64
          (a.1.set b.val valSum b.isLt, a.2.set b.val maskSum b.isLt)
        else a) acc = acc := by
  induction items generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    rw [List.foldl_cons]
    have hF : (Vector.replicate maxScalars false).get x = false := by
      change (Vector.replicate maxScalars false)[x.val]'x.isLt = false
      exact Vector.getElem_replicate x.isLt
    rw [hF]
    exact ih acc

private theorem narrowTanh64_zero_eq :
    narrowTanh64 PortableTrig.zero64 = zeroLatent := by decide

theorem encodeObs_empty_zero {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (i : Fin cfg.obsDim) :
    (encodeObs cfg (emptyObs maxTokens maxScalars)).get i = zeroLatent := by
  have hSc : accumScalarsVal cfg.scalarBuckets cfg.scalarBucketsPos
      (emptyObs maxTokens maxScalars).scalars (emptyObs maxTokens maxScalars).scalarMask =
      (Vector.replicate cfg.scalarBuckets PortableTrig.zero64,
        Vector.replicate cfg.scalarBuckets PortableTrig.zero64) := by
    unfold accumScalarsVal emptyObs
    exact foldl_scalar_allFalse cfg.scalarBuckets cfg.scalarBucketsPos _ _ _
  have hTok : accumTokensVal cfg.tokenBuckets cfg.tokenBucketsPos
      (emptyObs maxTokens maxScalars).tokens =
      Vector.replicate cfg.tokenBuckets PortableTrig.zero64 := rfl
  by_cases hT : i.val < cfg.tokenBuckets
  · have hEq : i = ⟨i.val, by unfold AgentConfig.obsDim; omega⟩ := rfl
    have h1 := encodeObs_get_token cfg (emptyObs maxTokens maxScalars) ⟨i.val, hT⟩
    rw [hTok] at h1
    have hRep : (Vector.replicate cfg.tokenBuckets PortableTrig.zero64).get ⟨i.val, hT⟩ =
        PortableTrig.zero64 := Vector.getElem_replicate hT
    rw [hRep, narrowTanh64_zero_eq] at h1
    exact h1
  · by_cases hV : i.val < cfg.tokenBuckets + cfg.scalarBuckets
    · have hj : i.val - cfg.tokenBuckets < cfg.scalarBuckets := by omega
      have h1 := encodeObs_get_scalarVal cfg (emptyObs maxTokens maxScalars)
        ⟨i.val - cfg.tokenBuckets, hj⟩
      have hIdx : (⟨cfg.tokenBuckets + (i.val - cfg.tokenBuckets),
          by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = i := by
        ext; dsimp only; omega
      rw [hIdx, hSc] at h1
      have hRep : (Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get
          ⟨i.val - cfg.tokenBuckets, hj⟩ = PortableTrig.zero64 := Vector.getElem_replicate hj
      rw [hRep, narrowTanh64_zero_eq] at h1
      exact h1
    · have hLt := i.isLt; unfold AgentConfig.obsDim at hLt
      have hj : i.val - (cfg.tokenBuckets + cfg.scalarBuckets) < cfg.scalarBuckets := by omega
      have h1 := encodeObs_get_scalarMask cfg (emptyObs maxTokens maxScalars)
        ⟨i.val - (cfg.tokenBuckets + cfg.scalarBuckets), hj⟩
      have hIdx : (⟨cfg.tokenBuckets + cfg.scalarBuckets +
          (i.val - (cfg.tokenBuckets + cfg.scalarBuckets)),
          by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = i := by
        ext; dsimp only; omega
      rw [hIdx, hSc] at h1
      have hRep : (Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get
          ⟨i.val - (cfg.tokenBuckets + cfg.scalarBuckets), hj⟩ = PortableTrig.zero64 :=
        Vector.getElem_replicate hj
      rw [hRep, narrowTanh64_zero_eq] at h1
      exact h1

private theorem dotProduct64_zero_rhs {d : Nat} (row : Vector Acorn.DiagonalRtu.Finite32 d)
    (x : Vector Binary32 d) (hx : ∀ j : Fin d, (x.get j).Finite ∧ numerical32 (x.get j) = 0) :
    (Acorn.DiagonalRtu.dotProduct64 row x).Finite ∧
      numerical64 (Acorn.DiagonalRtu.dotProduct64 row x) = 0 := by
  rw [Acorn.DiagonalRtu.dotProduct64_def]
  have hFold : ∀ (items : List (Fin d)) (acc : Binary64), acc.Finite → numerical64 acc = 0 →
      let out := items.foldl
        (fun a j => a.add ((Conversion.widen (row.get j).value).mul (Conversion.widen (x.get j))))
        acc
      out.Finite ∧ numerical64 out = 0 := by
    intro items; induction items with
    | nil => intro acc hF h0; exact ⟨hF, h0⟩
    | cons j rest ih =>
      intro acc hF h0
      rw [List.foldl_cons]
      have hM := b64_mul_zero_r _ _ (Conversion.widen_finite _ (row.get j).finite)
        (Conversion.widen_finite _ (hx j).1)
        (by rw [numerical_widen_exact _ (hx j).1, (hx j).2])
      have hA := b64_add_zero_l _ _ hF hM.1 h0 (by rw [hM.2]; norm_num)
      exact ih _ hA.1 (hA.2.trans hM.2)
  exact hFold (List.finRange d) PortableTrig.zero64 b64_zero_fin b64_zero_num

private theorem linearStep_zero_pres {units inputDim : Nat}
    (params : Acorn.DiagonalRtu.Params units inputDim)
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
    have hDyn := unitDynamics_finite_and_contractive (params.nuLog.get u) (params.thetaLog.get u)
    set dyn := UnitDynamics.compute (params.nuLog.get u) (params.thetaLog.get u)
    have hU1 := dotProduct64_zero_rhs (params.wx1.get u) x hx
    have hU2 := dotProduct64_zero_rhs (params.wx2.get u) x hx
    have hH1 : (rtu.h1.get u).value.Finite ∧ numerical32 (rtu.h1.get u).value = 0 := by
      rcases hRtu.1 u with h | h <;> rw [h] <;>
        exact ⟨by decide, by decide⟩
    have hH2 : (rtu.h2.get u).value.Finite ∧ numerical32 (rtu.h2.get u).value = 0 := by
      rcases hRtu.2 u with h | h <;> rw [h] <;>
        exact ⟨by decide, by decide⟩
    have hPre1 : (linearPre1 dyn (Conversion.widen (rtu.h1.get u).value)
        (Conversion.widen (rtu.h2.get u).value)
        (Acorn.DiagonalRtu.dotProduct64 (params.wx1.get u) x)).Finite ∧
        numerical64 (linearPre1 dyn (Conversion.widen (rtu.h1.get u).value)
          (Conversion.widen (rtu.h2.get u).value)
          (Acorn.DiagonalRtu.dotProduct64 (params.wx1.get u) x)) = 0 := by
      unfold linearPre1
      have m1 := b64_mul_zero_r _ _ hDyn.2.2.2.2.2.1 (Conversion.widen_finite _ hH1.1)
        (by rw [numerical_widen_exact _ hH1.1, hH1.2])
      have m2 := b64_mul_zero_r _ _ hDyn.2.2.2.2.2.2.1 (Conversion.widen_finite _ hH2.1)
        (by rw [numerical_widen_exact _ hH2.1, hH2.2])
      have s1 := b64_sub_zero_zero _ _ m1.1 m2.1 m1.2 m2.2
      have m3 := b64_mul_zero_r _ _ hDyn.2.2.2.2.2.2.2.2.1 hU1.1 hU1.2
      have a1 := b64_add_zero_l _ _ s1.1 m3.1 s1.2 (by rw [m3.2]; norm_num)
      exact ⟨a1.1, a1.2.trans m3.2⟩
    have hPre2 : (linearPre2 dyn (Conversion.widen (rtu.h1.get u).value)
        (Conversion.widen (rtu.h2.get u).value)
        (Acorn.DiagonalRtu.dotProduct64 (params.wx2.get u) x)).Finite ∧
        numerical64 (linearPre2 dyn (Conversion.widen (rtu.h1.get u).value)
          (Conversion.widen (rtu.h2.get u).value)
          (Acorn.DiagonalRtu.dotProduct64 (params.wx2.get u) x)) = 0 := by
      unfold linearPre2
      have m1 := b64_mul_zero_r _ _ hDyn.2.2.2.2.2.1 (Conversion.widen_finite _ hH2.1)
        (by rw [numerical_widen_exact _ hH2.1, hH2.2])
      have m2 := b64_mul_zero_r _ _ hDyn.2.2.2.2.2.2.1 (Conversion.widen_finite _ hH1.1)
        (by rw [numerical_widen_exact _ hH1.1, hH1.2])
      have s1 := b64_add_zero_l _ _ m1.1 m2.1 m1.2 (by rw [m2.2]; norm_num)
      have m3 := b64_mul_zero_r _ _ hDyn.2.2.2.2.2.2.2.2.1 hU2.1 hU2.2
      have a1 := b64_add_zero_l _ _ s1.1 m3.1 (s1.2.trans m2.2) (by rw [m3.2]; norm_num)
      exact ⟨a1.1, a1.2.trans m3.2⟩
    have hN1 := narrow_zero_of_num64 _ hPre1.1 hPre1.2
    have hN2 := narrow_zero_of_num64 _ hPre2.1 hPre2.2
    have hFb1 : (Acorn.DiagonalRtu.Finite32.orFallback (rtu.h1.get u)
        (Conversion.narrow (linearPre1 dyn (Conversion.widen (rtu.h1.get u).value)
          (Conversion.widen (rtu.h2.get u).value)
          (Acorn.DiagonalRtu.dotProduct64 (params.wx1.get u) x)))).value =
        Conversion.narrow (linearPre1 dyn (Conversion.widen (rtu.h1.get u).value)
          (Conversion.widen (rtu.h2.get u).value)
          (Acorn.DiagonalRtu.dotProduct64 (params.wx1.get u) x)) := by
      unfold Acorn.DiagonalRtu.Finite32.orFallback; simp only [hN1.1, ↓reduceDIte]
    have hFb2 : (Acorn.DiagonalRtu.Finite32.orFallback (rtu.h2.get u)
        (Conversion.narrow (linearPre2 dyn (Conversion.widen (rtu.h1.get u).value)
          (Conversion.widen (rtu.h2.get u).value)
          (Acorn.DiagonalRtu.dotProduct64 (params.wx2.get u) x)))).value =
        Conversion.narrow (linearPre2 dyn (Conversion.widen (rtu.h1.get u).value)
          (Conversion.widen (rtu.h2.get u).value)
          (Acorn.DiagonalRtu.dotProduct64 (params.wx2.get u) x)) := by
      unfold Acorn.DiagonalRtu.Finite32.orFallback; simp only [hN2.1, ↓reduceDIte]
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
    exact ⟨⟨b32_eq_zero_or_negZero _ hN1.1 hN1.2, b32_eq_zero_or_negZero _ hN2.1 hN2.2⟩, hO1, hO2⟩
  simp only [Acorn.DiagonalRtu.linearStepCosted, CostedWith.bind_val, CostedWith.ofFn_val,
    CostedWith.mapVector_val, CostedWith.op_val, CostedWith.pure_val]
  refine ⟨⟨fun u => ?_, fun u => ?_⟩, fun u => ?_, fun u => ?_⟩
  · rw [vec_get_map, vec_get_ofFn]; exact (hUnit u).1.1
  · rw [vec_get_map, vec_get_ofFn]; exact (hUnit u).1.2
  · rw [vec_get_map, vec_get_ofFn]; exact (hUnit u).2.1
  · rw [vec_get_map, vec_get_ofFn]; exact (hUnit u).2.2

private theorem dot64_zero_rhs {d : Nat} (w : Vector Weight32 d) (x : Vector Binary32 d)
    (hx : ∀ j : Fin d, (x[j]).Finite ∧ numerical32 x[j] = 0) :
    (dot64 w x).Finite ∧ numerical64 (dot64 w x) = 0 := by
  unfold dot64
  have hFold : ∀ (items : List (Fin d)) (acc : Binary64), acc.Finite → numerical64 acc = 0 →
      (items.foldl (fun a j => dot64Step a w[j] x[j]) acc).Finite ∧
      numerical64 (items.foldl (fun a j => dot64Step a w[j] x[j]) acc) = 0 := by
    intro items; induction items with
    | nil => intro acc hF h0; exact ⟨hF, h0⟩
    | cons j rest ih =>
      intro acc hF h0
      rw [List.foldl_cons]
      unfold dot64Step
      by_cases hMag : (w[j]).value.magnitudeEq 0 = true
      · simp only [hMag, ↓reduceIte]; exact ih acc hF h0
      · simp only [Bool.eq_false_iff.mpr hMag, Bool.false_eq_true, ↓reduceIte]
        have hM := b64_mul_zero_r _ _ (Conversion.widen_finite _ (w[j]).legal.1)
          (Conversion.widen_finite _ (hx j).1)
          (by rw [numerical_widen_exact _ (hx j).1, (hx j).2])
        have hA := b64_add_zero_l _ _ hF hM.1 h0 (by rw [hM.2]; norm_num)
        exact ih _ hA.1 (hA.2.trans hM.2)
  exact hFold (List.finRange d) CompactTrunk.zero64 b64_zero_fin b64_zero_num

private theorem forwardWithCache_zero_input {shape : CompactTrunk.Shape}
    (config : CompactTrunk.Config) (hAct : config.activation = .tanh)
    (trunk : TrunkState shape) (hZero : TrunkZeroBias trunk)
    (x : Vector Binary32 shape.inputDim)
    (hx : ∀ j : Fin shape.inputDim, (x[j]).Finite ∧ numerical32 x[j] = 0) :
    ∀ k : Fin shape.outputDim,
      ((forwardWithCache config trunk x).output[k]).Finite ∧
        numerical32 ((forwardWithCache config trunk x).output[k]) = 0 := by
  rcases hZero with ⟨hBH, hBO, _, _⟩
  have hDenom := rmsDenom64_finite_and_pos shape.inputPos shape.inputBound x
    (fun j => (hx j).1) config.rmsEps
  have hNorm : ∀ j : Fin shape.inputDim,
      ((rmsNorm x shape.inputPos config.rmsEps)[j]).Finite ∧
        numerical32 ((rmsNorm x shape.inputPos config.rmsEps)[j]) = 0 := fun j => by
    unfold rmsNorm
    rw [Fin.getElem_fin, Vector.getElem_ofFn]
    have hDiv := b64_div_zero_l _ _ (Conversion.widen_finite _ (hx j).1) hDenom.1
      (by rw [numerical_widen_exact _ (hx j).1, (hx j).2]) (ne_of_gt hDenom.2.2.1)
    exact narrow_zero_of_num64 _ hDiv.1 hDiv.2
  have hHid : ∀ i : Fin shape.hiddenDim,
      ((forwardWithCache config trunk x).hidden[i]).Finite ∧
        numerical32 ((forwardWithCache config trunk x).hidden[i]) = 0 := fun i => by
    unfold forwardWithCache; dsimp only
    rw [Fin.getElem_fin, Vector.getElem_ofFn, hBH, hAct]
    have hB : (Vector.replicate shape.hiddenDim CompactTrunk.zeroWeight)[i] =
        CompactTrunk.zeroWeight := Vector.getElem_replicate i.isLt
    have hD := dot64_zero_rhs trunk.wIn[i] _ hNorm
    have hA := b64_add_zero_l _ (Conversion.widen CompactTrunk.zeroWeight.value)
      hD.1 (by decide) hD.2 (by decide)
    have hN := narrow_zero_of_num64 _ hA.1 (hA.2.trans (by decide))
    have hEta : (⟨i.val, i.isLt⟩ : Fin shape.hiddenDim) = i := Fin.eta i i.isLt
    simp only [hEta, hB, Activation.apply]
    rw [tanh_eq_zero_of_num32 _ hN.1 hN.2]
    exact ⟨by decide, binary32_zero_numerical⟩
  intro k
  unfold forwardWithCache; dsimp only
  rw [Fin.getElem_fin, Vector.getElem_ofFn, hBO]
  have hB : (Vector.replicate shape.outputDim CompactTrunk.zeroWeight)[k] =
      CompactTrunk.zeroWeight := Vector.getElem_replicate k.isLt
  rw [hB]
  have hD := dot64_zero_rhs trunk.wOut[k] _ (fun i => by
    have hi := hHid i
    simpa only [forwardWithCache] using hi)
  have hA := b64_add_zero_l _ (Conversion.widen CompactTrunk.zeroWeight.value)
    hD.1 (by decide) hD.2 (by decide)
  exact narrow_zero_of_num64 _ hA.1 (hA.2.trans (by decide))

theorem encodeAndForward_zeroLatent_of_emptyObs {maxTokens maxScalars : Nat}
    (cfg : AgentConfig) (hAct : cfg.trunkCfg.activation = .tanh)
    (state : State cfg) (hRtu : RtuZeroHidden state.rtuState)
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
      change (Vector.ofFn _)[j.val]'j.isLt = _
      rw [Vector.getElem_ofFn, encodeObs_empty_zero]; rfl
    rw [hG]; exact ⟨by decide, binary32_zero_numerical⟩
  have hRtuStep := linearStep_zero_pres state.rtuParams state.rtuState hRtu _ hObsZ
  have hRtuFeats : ∀ j : Fin cfg.trunkShape.inputDim,
      (((encodeAndRtuCosted cfg state (emptyObs maxTokens maxScalars)).val.1)[j]).Finite ∧
        numerical32 (((encodeAndRtuCosted cfg state (emptyObs maxTokens maxScalars)).val.1)[j]) =
          0 := fun j => by
    have hG := encodeAndRtu_feats_get cfg state (emptyObs maxTokens maxScalars) j
    change ((encodeAndRtuCosted cfg state (emptyObs maxTokens maxScalars)).val.1.get j).Finite ∧
      numerical32
        ((encodeAndRtuCosted cfg state (emptyObs maxTokens maxScalars)).val.1.get j) = 0
    rw [hG]; dsimp only
    split
    · rename_i hj
      simpa [Vector.get] using hRtuStep.2.1 ⟨j.val, hj⟩
    · rename_i hj
      have hLt : j.val - cfg.rtuUnits < cfg.rtuUnits := by
        have h := j.isLt; change j.val < 2 * cfg.rtuUnits at h; omega
      simpa [Vector.get] using hRtuStep.2.2 ⟨j.val - cfg.rtuUnits, hLt⟩
  have hOutZ := forwardWithCache_zero_input cfg.trunkCfg hAct state.trunk hZero _ hRtuFeats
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

private theorem realTanh_lower_ratio (u : ℝ) (hu : 0 ≤ u) :
    u / (1 + u) ≤ realTanh u := by
  rw [realTanh_eq_neg_exp]
  have hExp : 1 + 2 * u ≤ Real.exp (2 * u) := by
    linarith [Real.add_one_le_exp (2 * u)]
  have hPos : (0 : ℝ) < Real.exp (2 * u) := Real.exp_pos _
  have hNeg : Real.exp (-(2 * u)) ≤ 1 / (1 + 2 * u) := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hPos (by linarith)]
    linarith
  have hDen : (0 : ℝ) < 1 + Real.exp (-(2 * u)) := by linarith [Real.exp_pos (-(2 * u))]
  rw [div_le_div_iff₀ (by linarith) hDen]
  have hMul : Real.exp (-(2 * u)) * (1 + 2 * u) ≤ 1 :=
    (le_div_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * u)).mp hNeg
  nlinarith

private theorem realTanh_upper_ratio (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 4 / 10) :
    realTanh u ≤ (13 / 10 : ℝ) * u := by
  unfold realTanh
  have hPos : (0 : ℝ) < Real.exp u + Real.exp (-u) := by
    linarith [Real.exp_pos u, Real.exp_pos (-u)]
  have hLo : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hHalfLo : 1 - u / 2 ≤ Real.exp (-(u / 2)) := by
    linarith [Real.add_one_le_exp (-(u / 2))]
  have hHalfUp : Real.exp (u / 2) ≤ 1 / (1 - u / 2) := by
    have hE : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by rw [← Real.exp_add]; simp
    rw [le_div_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (u / 2)]
  have hUp : Real.exp u ≤ 1 / (1 - u / 2) ^ 2 := by
    have hEq : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
      rw [← Real.exp_add]; ring_nf
    have hHalfPos : (0 : ℝ) < 1 - u / 2 := by linarith
    rw [hEq, show (1 : ℝ) / (1 - u / 2) ^ 2 = (1 / (1 - u / 2)) * (1 / (1 - u / 2)) by
      rw [div_mul_div_comm, one_mul, sq]]
    exact mul_le_mul hHalfUp hHalfUp (le_of_lt (Real.exp_pos _)) (by positivity)
  have hSum : (2 : ℝ) ≤ Real.exp u + Real.exp (-u) := by
    linarith [Real.add_one_le_exp u, Real.add_one_le_exp (-u)]
  have hDiff : Real.exp u - Real.exp (-u) ≤ 1 / (1 - u / 2) ^ 2 - (1 - u) := by linarith
  have hNum : 1 / (1 - u / 2) ^ 2 - (1 - u) ≤ (13 / 5 : ℝ) * u := by
    have hHalfPos : (0 : ℝ) < 1 - u / 2 := by linarith
    have h1 : (0 : ℝ) < (1 - u / 2) ^ 2 := sq_pos_of_pos hHalfPos
    rw [sub_le_iff_le_add, div_le_iff₀ h1]
    have hPoly : (0 : ℝ) ≤ u * (6 / 10 - 27 / 20 * u + 2 / 5 * u ^ 2) :=
      mul_nonneg hu0 (by nlinarith [sq_nonneg u])
    nlinarith
  rw [div_le_iff₀ hPos]
  nlinarith

private theorem realTanh_abs_ge_three_eighths (r : ℝ) (hr : 1 / 2 ≤ |r|) :
    3 / 8 ≤ |realTanh r| := by
  have hExpHalf : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hExpOne : (9 / 4 : ℝ) ≤ Real.exp (1 : ℝ) := by
    have hEq : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [hEq]; nlinarith
  have hNegOne : Real.exp (-(1 : ℝ)) ≤ 4 / 9 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hPos : ∀ u : ℝ, 1 / 2 ≤ u → 3 / 8 ≤ realTanh u := fun u hu => by
    rw [realTanh_eq_neg_exp]
    have hE := le_trans (Real.exp_le_exp.mpr (by linarith : -(2 * u) ≤ -1)) hNegOne
    have hD : (0 : ℝ) < 1 + Real.exp (-(2 * u)) := by linarith [Real.exp_pos (-(2 * u))]
    rw [le_div_iff₀ hD]; linarith
  rcases le_or_gt 0 r with hNN | hNeg
  · rw [abs_of_nonneg hNN] at hr
    have hT := hPos r hr
    rwa [abs_of_nonneg (by linarith)]
  · rw [abs_of_neg hNeg] at hr
    have hT := hPos (-r) hr
    rw [realTanh_odd] at hT
    rw [abs_of_neg (by linarith)]; linarith

private theorem signedBandWord32_abs_bounds (baseBits : UInt32) (word : UInt64)
    (hBase : baseBits.toNat + 0x7fff80 < 0x7f800000) :
    let w := signedBandWord32 baseBits word
    w.Finite ∧
      numerical32 ⟨baseBits⟩ ≤ |numerical32 w| ∧
      |numerical32 w| ≤ numerical32 ⟨baseBits + 0x7fff80⟩ := by
  have hM := signedBandWord32_magnitude baseBits word (by omega)
  set w := signedBandWord32 baseBits word
  have hWFin : w.Finite := by unfold Binary32.Finite; omega
  set a : Binary32 := ⟨w.bits &&& 0x7fffffff⟩
  have hIdem : (w.bits &&& 0x7fffffff) &&& 0x7fffffff = w.bits &&& 0x7fffffff := by
    apply UInt32.eq_of_toBitVec_eq; ext i; simp [BitVec.getElem_and]
  have hAFin : a.Finite := by
    unfold Binary32.Finite Binary32.magnitude
    change ((w.bits &&& 0x7fffffff) &&& 0x7fffffff).toNat < 0x7f800000
    rw [hIdem]; exact hWFin
  have hAMag : a.magnitude = w.magnitude := by
    unfold Binary32.magnitude
    change ((w.bits &&& 0x7fffffff) &&& 0x7fffffff).toNat = (w.bits &&& 0x7fffffff).toNat
    rw [hIdem]
  have hANeg : a.negative = false := by
    unfold Binary32.negative
    have hZ : (w.bits &&& 0x7fffffff) &&& (0x80000000 : UInt32) = 0 := by
      rw [UInt32.and_assoc, show (0x7fffffff : UInt32) &&& 0x80000000 = 0 by decide,
        UInt32.and_zero]
    change ((w.bits &&& 0x7fffffff) &&& 0x80000000 != 0) = false
    rw [hZ]; rfl
  have hAVal : numerical32 a = |numerical32 w| := by
    have hANonneg : 0 ≤ numerical32 a := by
      have hKey0 : Binary32.zero.key ≤ a.key := by
        have hZ : Binary32.zero.key = 0 := by decide
        rw [hZ, Binary32.key_eq_negative, hANeg]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Int.natCast_nonneg _
      have hO := (numerical32_order .zero a (by decide) hAFin).mpr hKey0
      rwa [binary32_zero_numerical] at hO
    have hAbsEq : |numerical32 a| = |numerical32 w| := by
      rw [numerical32_fieldUnits a hAFin, numerical32_fieldUnits w hWFin, hAMag]
      rw [abs_mul, abs_mul, abs_mul, abs_mul]
      have hS : ∀ s : Sign, |signCoefficient s| = 1 := fun s => by
        cases s <;> norm_num [signCoefficient]
      rw [hS, hS]
    rw [← abs_of_nonneg hANonneg, hAbsEq]
  have hMask31 : (0x7fffffff : UInt32).toNat = 2 ^ 31 - 1 := by decide
  have hC32 : (0x7fff80 : UInt32).toNat = 0x7fff80 := by decide
  have hAdd32 : (baseBits + 0x7fff80).toNat = baseBits.toNat + 0x7fff80 := by
    rw [UInt32.toNat_add, hC32]; exact Nat.mod_eq_of_lt (by omega)
  have hLoFin : (⟨baseBits⟩ : Binary32).Finite := by
    unfold Binary32.Finite Binary32.magnitude; dsimp only
    rw [UInt32.toNat_and, hMask31, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    omega
  have hHiFin : (⟨baseBits + 0x7fff80⟩ : Binary32).Finite := by
    unfold Binary32.Finite Binary32.magnitude; dsimp only
    rw [UInt32.toNat_and, hAdd32, hMask31, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hNonnegKey : ∀ u : UInt32, u.toNat < 2 ^ 31 → (⟨u⟩ : Binary32).key = u.toNat := by
    intro u hu
    rw [Binary32.key_eq_negative]
    have hNeg : (⟨u⟩ : Binary32).negative = false := by
      have hNot : ¬ (⟨u⟩ : Binary32).Negative := by
        unfold Binary32.Negative; dsimp only; omega
      exact Bool.eq_false_iff.mpr (fun h => hNot ((Binary32.negative_iff ⟨u⟩).mp h))
    rw [hNeg]; simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Binary32.magnitude; dsimp only
    rw [UInt32.toNat_and, hMask31, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hu]
  have hLoKey : (⟨baseBits⟩ : Binary32).key = baseBits.toNat := hNonnegKey baseBits (by omega)
  have hHiKey : (⟨baseBits + 0x7fff80⟩ : Binary32).key = baseBits.toNat + 0x7fff80 := by
    rw [hNonnegKey (baseBits + 0x7fff80) (by rw [hAdd32]; omega), hAdd32]; push_cast; rfl
  have hAKey : a.key = w.magnitude := by
    rw [Binary32.key_eq_negative, hANeg, hAMag]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨hWFin, ?_, ?_⟩
  · rw [← hAVal]; exact (numerical32_order ⟨baseBits⟩ a hLoFin hAFin).mpr (by omega)
  · rw [← hAVal]; exact (numerical32_order a ⟨baseBits + 0x7fff80⟩ hAFin hHiFin).mpr (by omega)

private theorem v2NonZeroRtuWeight_bounds (w : UInt64) :
    (1 / 2 : ℚ) ≤ |numerical32 (v2NonZeroRtuWeight w).value| ∧
      |numerical32 (v2NonZeroRtuWeight w).value| ≤ 1 := by
  have h := signedBandWord32_abs_bounds rtuWeightBaseBits w (by decide)
  dsimp only at h
  have hLo : numerical32 ⟨rtuWeightBaseBits⟩ = 1 / 2 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-24 : Int) = 1 / 2; norm_num
  have hHi : numerical32 ⟨rtuWeightBaseBits + 0x7fff80⟩ ≤ 1 := by
    have hKey : (⟨rtuWeightBaseBits + 0x7fff80⟩ : Binary32).key ≤ Binary32.one.key := by decide
    have := (numerical32_order _ Binary32.one (by decide) (by decide)).mpr hKey
    rwa [binary32_one_numerical] at this
  exact ⟨by dsimp only [v2NonZeroRtuWeight]; linarith [h.2.1],
    by dsimp only [v2NonZeroRtuWeight]; linarith [h.2.2]⟩

private theorem v2DiagTrunkWeight_abs (w : UInt64) :
    |numerical32 (v2DiagTrunkWeight w).value| = 1 := by
  unfold v2DiagTrunkWeight
  cases ((w &&& 1) == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · change |(-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int)| = 1; norm_num
  · change |(1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int)| = 1; norm_num

private theorem v2OffDiagInWeight_abs (w : UInt64) :
    |numerical32 (v2OffDiagInWeight w).value| ≤ 1 / 1024 := by
  have h := signedBandWord32_abs_bounds trunkOffDiagInBaseBits w (by decide)
  dsimp only at h
  have hKey : (⟨trunkOffDiagInBaseBits + 0x7fff80⟩ : Binary32).key ≤
      (⟨0x3a800000⟩ : Binary32).key := by decide
  have hHi := (numerical32_order _ ⟨0x3a800000⟩ (by decide) (by decide)).mpr hKey
  have hV : numerical32 ⟨0x3a800000⟩ = 1 / 1024 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-33 : Int) = 1 / 1024; norm_num
  dsimp only [v2OffDiagInWeight]; linarith [h.2.2]

private theorem v2OffDiagOutWeight_abs (w : UInt64) :
    |numerical32 (v2OffDiagOutWeight w).value| ≤ 1 / 8192 := by
  have h := signedBandWord32_abs_bounds trunkOffDiagOutBaseBits w (by decide)
  dsimp only at h
  have hKey : (⟨trunkOffDiagOutBaseBits + 0x7fff80⟩ : Binary32).key ≤
      (⟨0x39000000⟩ : Binary32).key := by decide
  have hHi := (numerical32_order _ ⟨0x39000000⟩ (by decide) (by decide)).mpr hKey
  have hV : numerical32 ⟨0x39000000⟩ = 1 / 8192 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-36 : Int) = 1 / 8192; norm_num
  dsimp only [v2OffDiagOutWeight]; linarith [h.2.2]

private theorem defaultRtuDyn_gamma_bounds :
    let dyn := UnitDynamics.compute NuLogParam.default ThetaLogParam.default
    dyn.gamma.Finite ∧ (1 / 4 : ℚ) ≤ numerical64 dyn.gamma ∧
      numerical64 dyn.gamma ≤ 3 / 8 := by
  have hSat : Portable.expSaturation NuLogParam.default.value = none := by decide
  have hExpW := exp_admitted_wide_rel_error NuLogParam.default.value hSat
  have hNuEq : Portable.expWide NuLogParam.default.value =
      (Portable.expSeries (Portable.expReduce (Conversion.widen NuLogParam.default.value)).2).mul
        (Portable.powerOfTwo (Portable.expReduce (Conversion.widen NuLogParam.default.value)).1) :=
    Portable.expWide_eq_spec NuLogParam.default.value
  dsimp only at hExpW
  rw [← hNuEq] at hExpW
  set nu := Portable.expWide NuLogParam.default.value
  have hNuVal : numerical32 NuLogParam.default.value = -3 := by
    change (-1 : ℚ) * 12582912 * (2 : ℚ) ^ (-22 : Int) = -3; norm_num
  have hExp3Lo : (1 / 25 : ℝ) ≤ Real.exp (-3 : ℝ) := by
    have h18 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
      have h1 : 1 - (1 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
      have hE : Real.exp (1 / 8 : ℝ) * Real.exp (-(1 / 8 : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (1 / 8 : ℝ)]
    have h3Tight : Real.exp (3 : ℝ) ≤ 25 := by
      have hEq6 : Real.exp (3 / 4 : ℝ) = (Real.exp (1 / 8 : ℝ)) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h6 : Real.exp (3 / 4 : ℝ) ≤ 223 / 100 := by
        rw [hEq6]
        have hP := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h18 6
        linarith [show (8 / 7 : ℝ) ^ 6 ≤ 223 / 100 by norm_num]
      have hEq3 : Real.exp (3 : ℝ) = (Real.exp (3 / 4 : ℝ)) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hEq3]
      have hP := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h6 4
      linarith [show (223 / 100 : ℝ) ^ 4 ≤ 25 by norm_num]
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]; linarith
  have hExp3Hi : Real.exp (-3 : ℝ) ≤ 1 / 16 := by
    have h18 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
    have h3Lo : (16 : ℝ) ≤ Real.exp (3 : ℝ) := by
      have hEq6 : Real.exp (3 / 4 : ℝ) = (Real.exp (1 / 8 : ℝ)) ^ 6 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h6 : (202 / 100 : ℝ) ≤ Real.exp (3 / 4 : ℝ) := by
        rw [hEq6]
        have hP := pow_le_pow_left₀ (by norm_num) h18 6
        linarith [show (202 / 100 : ℝ) ≤ (9 / 8 : ℝ) ^ 6 by norm_num]
      have hEq3 : Real.exp (3 : ℝ) = (Real.exp (3 / 4 : ℝ)) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hEq3]
      have hP := pow_le_pow_left₀ (by norm_num) h6 4
      linarith [show (16 : ℝ) ≤ (202 / 100 : ℝ) ^ 4 by norm_num]
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]; linarith
  have hNuErr := hExpW.2.2
  rw [hNuVal] at hNuErr; push_cast at hNuErr; norm_num at hNuErr
  have hNuLo : (39 / 1000 : ℚ) ≤ numerical64 nu := by
    have hR : ((39 / 1000 : ℚ) : ℝ) ≤ (numerical64 nu : ℝ) := by
      push_cast; linarith [(abs_le.mp hNuErr).1, hExp3Lo, hExp3Hi]
    exact_mod_cast hR
  have hNuHi : numerical64 nu ≤ 63 / 1000 := by
    have hR : (numerical64 nu : ℝ) ≤ ((63 / 1000 : ℚ) : ℝ) := by
      push_cast; linarith [(abs_le.mp hNuErr).2, hExp3Hi, Real.exp_pos (-3 : ℝ)]
    exact_mod_cast hR
  have hTwoF : PortableTrig.two64.Finite := by decide
  have hTwoV : numerical64 PortableTrig.two64 = 2 := by
    change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (-51 : Int) = 2; norm_num
  have h2Nu := binary64_mul_finite_error PortableTrig.two64 nu hTwoF hExpW.1 (by
    rw [hTwoV, abs_of_nonneg (by linarith)]; linarith)
  set twoNu := PortableTrig.two64.mul nu
  have h2NuLo : (77 / 1000 : ℚ) ≤ numerical64 twoNu := by
    have h1 := (abs_le.mp h2Nu.2).1; rw [hTwoV] at h1; linarith
  have h2NuHi : numerical64 twoNu ≤ 127 / 1000 := by
    have h1 := (abs_le.mp h2Nu.2).2; rw [hTwoV] at h1; linarith
  have hS := expm1NegWide_error twoNu h2Nu.1 (by linarith)
  set s := PortableTrig.expm1NegWide twoNu
  have hSLoR : (7 / 100 : ℝ) ≤ (numerical64 s : ℝ) := by
    have h1 := (abs_le.mp hS.2.2.2).1
    have hLoT : (77 / 1000 : ℝ) ≤ (numerical64 twoNu : ℝ) := by
      have h : ((77 / 1000 : ℚ) : ℝ) ≤ (numerical64 twoNu : ℝ) := by exact_mod_cast h2NuLo
      push_cast at h; exact h
    have hE : Real.exp (-(numerical64 twoNu : ℝ)) ≤ 1 / (1 + (numerical64 twoNu : ℝ)) := by
      have hP : 1 + (numerical64 twoNu : ℝ) ≤ Real.exp (numerical64 twoNu : ℝ) := by
        linarith [Real.add_one_le_exp (numerical64 twoNu : ℝ)]
      have hPos : (0 : ℝ) < Real.exp (numerical64 twoNu : ℝ) := Real.exp_pos _
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hPos (by linarith)]
      linarith
    have hFrac : 1 / (1 + (numerical64 twoNu : ℝ)) ≤ 1000 / 1077 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hSHiR : (numerical64 s : ℝ) ≤ 13 / 100 := by
    have h1 := (abs_le.mp hS.2.2.2).2
    have hE : 1 - (numerical64 twoNu : ℝ) ≤ Real.exp (-(numerical64 twoNu : ℝ)) := by
      linarith [Real.add_one_le_exp (-(numerical64 twoNu : ℝ))]
    have hHiT : (numerical64 twoNu : ℝ) ≤ 127 / 1000 := by
      have h : (numerical64 twoNu : ℝ) ≤ ((127 / 1000 : ℚ) : ℝ) := by exact_mod_cast h2NuHi
      push_cast at h; exact h
    linarith
  have hG := sqrtWide_normal_error s hS.1
    (le_trans (by norm_num) hSLoR) (le_trans hSHiR (by norm_num))
  have hSqrtLo : (26 / 100 : ℝ) ≤ Real.sqrt (numerical64 s : ℝ) := by
    have h1 : (26 / 100 : ℝ) ^ 2 ≤ (numerical64 s : ℝ) := by nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have hSqrtHi : Real.sqrt (numerical64 s : ℝ) ≤ 37 / 100 := by
    have h1 : (numerical64 s : ℝ) ≤ (37 / 100 : ℝ) ^ 2 := by nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num)] at h2
  have hGErr := hG.2.2
  norm_num at hGErr
  have hGLo : ((1 / 4 : ℚ) : ℝ) ≤ (numerical64 (PortableTrig.sqrtWide s) : ℝ) := by
    push_cast; linarith [(abs_le.mp hGErr).1, hSqrtLo, hSqrtHi]
  have hGHi : (numerical64 (PortableTrig.sqrtWide s) : ℝ) ≤ ((3 / 8 : ℚ) : ℝ) := by
    push_cast; linarith [(abs_le.mp hGErr).2, hSqrtHi, Real.sqrt_nonneg (numerical64 s : ℝ)]
  dsimp only
  unfold UnitDynamics.compute
  dsimp only
  exact ⟨hG.1, by exact_mod_cast hGLo, by exact_mod_cast hGHi⟩

private theorem u64_or_shift_mask (a b : UInt64) :
    (((a ||| b) >>> 52) &&& (0x7ff : UInt64)) =
      ((a >>> 52) &&& (0x7ff : UInt64)) ||| ((b >>> 52) &&& (0x7ff : UInt64)) := by
  apply UInt64.eq_of_toBitVec_eq; ext i
  simp [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_ushiftRight,
    Bool.and_or_distrib_right]

private theorem u64_and_or_distrib (a b mask : UInt64) :
    ((a ||| b) &&& mask) = (a &&& mask) ||| (b &&& mask) := by
  apply UInt64.eq_of_toBitVec_eq; ext i
  simp [BitVec.getElem_and, BitVec.getElem_or, Bool.and_or_distrib_right]

private theorem tokenContribution64_bounds (word : Features.SensorWord) :
    let c := tokenContribution64 word
    c.Finite ∧ (1 / 2 : ℚ) ≤ |numerical64 c| ∧ |numerical64 c| ≤ 1 := by
  dsimp only; set c := tokenContribution64 word
  have hExp : ((c.bits >>> 52) &&& 0x7ff).toNat = 1022 := by
    dsimp only [c, tokenContribution64]; generalize tokenHash word = h
    rw [u64_or_shift_mask, u64_or_shift_mask]
    have hS : ((((h &&& (1 : UInt64)) <<< 63) >>> 52) &&& (0x7ff : UInt64)) = 0 := by
      have hLt : (h &&& (1 : UInt64)).toNat < 2 := by
        rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have h01 : h &&& (1 : UInt64) = 0 ∨ h &&& (1 : UInt64) = 1 := by
        rcases (by omega : (h &&& (1 : UInt64)).toNat = 0 ∨ (h &&& (1 : UInt64)).toNat = 1) with
          hZ | hO
        · left; exact UInt64.toNat_inj.mp hZ
        · right; exact UInt64.toNat_inj.mp hO
      rcases h01 with hC | hC <;> rw [hC] <;> decide
    have hL : (((((h >>> 1) &&& (0xff : UInt64)) <<< 44) >>> 52) &&& (0x7ff : UInt64)) = 0 := by
      have hK : ((h >>> 1) &&& (0xff : UInt64)).toNat ≤ 255 := by
        rw [UInt64.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
      have hB : (((h >>> 1) &&& (0xff : UInt64)) <<< 44).toNat < 2 ^ 52 := by
        rw [UInt64.toNat_shiftLeft, show (44 : UInt64).toNat % 64 = 44 by decide,
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
      have hZ : (((h >>> 1) &&& (0xff : UInt64)) <<< 44) >>> 52 = 0 := UInt64.toNat_inj.mp (by
        rw [UInt64.toNat_shiftRight, show (52 : UInt64).toNat % 64 = 52 by decide,
          Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hB)
      rw [hZ]; decide
    rw [hS, hL]; decide
  have hFin : c.Finite := by
    unfold Binary64.Finite Binary64.magnitude
    have hB : c.bits &&& (0x7fffffffffffffff : UInt64) =
        (0x3fe0000000000000 : UInt64) |||
          ((((tokenHash word >>> 1) &&& (0xff : UInt64)) <<< 44) &&&
            (0x7fffffffffffffff : UInt64)) := by
      dsimp only [c, tokenContribution64]; rw [u64_and_or_distrib, u64_and_or_distrib]
      have hS0 :
          (((tokenHash word &&& (1 : UInt64)) <<< 63) &&& (0x7fffffffffffffff : UInt64)) = 0 := by
        have hLt : (tokenHash word &&& (1 : UInt64)).toNat < 2 := by
          rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
        have h01 : tokenHash word &&& (1 : UInt64) = 0 ∨ tokenHash word &&& (1 : UInt64) = 1 := by
          rcases (by omega : (tokenHash word &&& (1 : UInt64)).toNat = 0 ∨
              (tokenHash word &&& (1 : UInt64)).toNat = 1) with hZ | hO
          · left; exact UInt64.toNat_inj.mp hZ
          · right; exact UInt64.toNat_inj.mp hO
        rcases h01 with hC | hC <;> rw [hC] <;> decide
      rw [hS0, show (0x3fe0000000000000 : UInt64) &&& (0x7fffffffffffffff : UInt64) =
        0x3fe0000000000000 by decide, UInt64.zero_or]
    have hLvl : ((((tokenHash word >>> 1) &&& (0xff : UInt64)) <<< 44) &&&
        (0x7fffffffffffffff : UInt64)).toNat < 2 ^ 62 := by
      have hK : ((tokenHash word >>> 1) &&& (0xff : UInt64)).toNat ≤ 255 := by
        rw [UInt64.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
      have hL : (((tokenHash word >>> 1) &&& (0xff : UInt64)) <<< 44).toNat < 2 ^ 52 := by
        rw [UInt64.toNat_shiftLeft, show (44 : UInt64).toNat % 64 = 44 by decide,
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
      rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left (by omega)
    rw [hB, UInt64.toNat_or]
    have := Nat.or_lt_two_pow (n := 62)
      (show (0x3fe0000000000000 : UInt64).toNat < 2 ^ 62 by decide) hLvl
    omega
  have hAbs : |numerical64 c| =
      (Conversion.magnitudeUnits64 c : ℚ) * (2 : ℚ) ^ (-1074 : Int) := by
    have hMagNN : |(Conversion.magnitudeUnits64 c : ℚ)| = (Conversion.magnitudeUnits64 c : ℚ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [numerical64_units c hFin, abs_mul, abs_mul,
      abs_of_pos (zpow_pos (by norm_num : (0 : ℚ) < 2) (-1074 : Int)), hMagNN]
    cases UnpackedFloat.Sign.ofBitVec
      (UnpackedFloat.unpackSign (spec := Format.binary64) c.bits.toBitVec) <;>
      simp [signCoefficient]
  have hU : Conversion.magnitudeUnits64 c =
      (2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat) * 2 ^ 1021 := by
    rw [Conversion.fields64_units]; dsimp only
    rw [ite_eq_right (by omega : ((c.bits >>> 52) &&& 0x7ff).toNat ≠ 0)]
    exact congrArg (fun k => (2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat) * 2 ^ k) (by omega)
  have hFr := Conversion.fraction64_bound c.bits
  have hPowPos : (0 : ℚ) < (2 : ℚ) ^ (1021 : Nat) * (2 : ℚ) ^ (-1074 : Int) :=
    mul_pos (pow_pos (by norm_num) 1021) (zpow_pos (by norm_num) (-1074 : Int))
  have hLoP :
      (2 : ℚ) ^ (52 : Nat) * ((2 : ℚ) ^ (1021 : Nat) * (2 : ℚ) ^ (-1074 : Int)) = 1 / 2 := by
    rw [← zpow_natCast (2 : ℚ) 52, ← zpow_natCast (2 : ℚ) 1021,
      ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; norm_num
  have hHiP : (2 : ℚ) ^ (53 : Nat) * ((2 : ℚ) ^ (1021 : Nat) * (2 : ℚ) ^ (-1074 : Int)) = 1 := by
    rw [← zpow_natCast (2 : ℚ) 53, ← zpow_natCast (2 : ℚ) 1021,
      ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; norm_num
  refine ⟨hFin, ?_, ?_⟩
  · rw [hAbs, hU, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← hLoP]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_add_right (2 ^ 52) (c.bits &&& 0xfffffffffffff).toNat)
      (le_of_lt hPowPos)
  · rw [hAbs, hU, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← hHiP]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : 2 ^ 52 + (c.bits &&& 0xfffffffffffff).toNat ≤ 2 ^ 53))
      (le_of_lt hPowPos)

private theorem encodeObs_singleToken_entries {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (hTok : 0 < maxTokens) (word : Features.SensorWord) :
    let b : Fin cfg.obsDim :=
      ⟨(tokenBucket cfg.tokenBuckets cfg.tokenBucketsPos word).val,
        by unfold AgentConfig.obsDim; omega⟩
    let v := encodeObs cfg (singleTokenObs (maxScalars := maxScalars) hTok word)
    ((3 / 8 : ℚ) - 1 / 10000 ≤ |numerical32 (v.get b).value| ∧
      |numerical32 (v.get b).value| ≤ 1) ∧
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
    have hAdd := b64_add_zero_l _ _ b64_zero_fin hcF b64_zero_num (by linarith)
    set x := PortableTrig.zero64.add (tokenContribution64 word)
    obtain ⟨hyF, hyLo, hyHi, hyErr⟩ := tanhWide64_finite_bounds_and_error x hAdd.1
    set y := PortableTrig.tanhWide64 x
    have hTanhLo : (3 / 8 : ℝ) ≤ |realTanh (numerical64 x : ℝ)| := by
      apply realTanh_abs_ge_three_eighths
      rw [hAdd.2]
      have hCast : ((1 / 2 : ℚ) : ℝ) ≤ (|numerical64 (tokenContribution64 word)| : ℝ) := by
        exact_mod_cast hcLo
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_abs] using hCast
    have hyAbsR : (3 / 8 : ℝ) - 3 / 100000000 ≤ |(numerical64 y : ℝ)| := by
      have hTri := abs_sub_abs_le_abs_sub (realTanh (numerical64 x : ℝ)) (numerical64 y : ℝ)
      rw [abs_sub_comm] at hTri; linarith
    have hyBd : |numerical64 y| ≤ 1 := abs_le.mpr ⟨hyLo, hyHi⟩
    have hN := narrow_error_of_abs_le y hyF (by linarith)
    have hNR := narrow_roundNearestEven y hyF hN.1
    have hNegOneR : roundNearestEven Format.binary32 (-1 : ℝ) = -1 := by
      have hF : (Binary32.mk 0xbf800000).Finite := by decide
      have hV : numerical32 (Binary32.mk 0xbf800000) = -1 := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num
      simpa [hV] using roundNearestEven_exact32 (Binary32.mk 0xbf800000) hF
    have hNLo : (-1 : ℚ) ≤ numerical32 (Conversion.narrow y) := by
      have : (-1 : ℝ) ≤ (numerical32 (Conversion.narrow y) : ℝ) := by
        rw [hNR, ← hNegOneR]; exact roundNearestEven_mono Format.binary32 (by exact_mod_cast hyLo)
      exact_mod_cast this
    have hNHi : numerical32 (Conversion.narrow y) ≤ 1 := by
      have : (numerical32 (Conversion.narrow y) : ℝ) ≤ 1 := by
        rw [hNR, ← roundNearestEven_binary32_one]
        exact roundNearestEven_mono Format.binary32 (by exact_mod_cast hyHi)
      exact_mod_cast this
    have hCont : unitSigned.Contains (Conversion.narrow y) := by
      have hLoF : unitSigned.lower.Finite := by decide
      have hHiF : unitSigned.upper.Finite := by decide
      have hLoV : numerical32 unitSigned.lower = -1 := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num
      have hHiV : numerical32 unitSigned.upper = 1 := binary32_one_numerical
      exact ⟨hN.1, (numerical32_order _ _ hLoF hN.1).mp (by linarith),
        (numerical32_order _ _ hN.1 hHiF).mp (by linarith)⟩
    have hProj : (narrowTanh64 x).value = Conversion.narrow y := by
      unfold narrowTanh64; exact unitSigned.saturate_identity _ hCont
    rw [hProj]
    have hErrQ : |numerical32 (Conversion.narrow y) - numerical64 y| ≤ 1 / 1048576 := hN.2
    have hAbsQ : (3 / 8 : ℚ) - 3 / 100000000 ≤ |numerical64 y| := by
      have : ((3 / 8 - 3 / 100000000 : ℚ) : ℝ) ≤ (|numerical64 y| : ℝ) := by
        push_cast; exact hyAbsR
      exact_mod_cast this
    have hTri := abs_sub_abs_le_abs_sub (numerical64 y) (numerical32 (Conversion.narrow y))
    rw [abs_sub_comm] at hTri
    exact ⟨by linarith, abs_le.mpr ⟨hNLo, hNHi⟩⟩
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
    · by_cases hV : j.val < cfg.tokenBuckets + cfg.scalarBuckets
      · have hj : j.val - cfg.tokenBuckets < cfg.scalarBuckets := by omega
        have h1 := encodeObs_get_scalarVal cfg (singleTokenObs (maxScalars := maxScalars) hTok word)
          ⟨j.val - cfg.tokenBuckets, hj⟩
        have hIdx : (⟨cfg.tokenBuckets + (j.val - cfg.tokenBuckets),
            by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = j := by
          ext; dsimp only; omega
        rw [hIdx, hSc] at h1
        have hRep : (Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get
            ⟨j.val - cfg.tokenBuckets, hj⟩ = PortableTrig.zero64 := Vector.getElem_replicate hj
        rw [hRep, narrowTanh64_zero_eq] at h1
        exact h1
      · have hLt := j.isLt; unfold AgentConfig.obsDim at hLt
        have hj : j.val - (cfg.tokenBuckets + cfg.scalarBuckets) < cfg.scalarBuckets := by omega
        have h1 := encodeObs_get_scalarMask cfg
          (singleTokenObs (maxScalars := maxScalars) hTok word)
          ⟨j.val - (cfg.tokenBuckets + cfg.scalarBuckets), hj⟩
        have hIdx : (⟨cfg.tokenBuckets + cfg.scalarBuckets +
            (j.val - (cfg.tokenBuckets + cfg.scalarBuckets)),
            by unfold AgentConfig.obsDim; omega⟩ : Fin cfg.obsDim) = j := by
          ext; dsimp only; omega
        rw [hIdx, hSc] at h1
        have hRep : (Vector.replicate cfg.scalarBuckets PortableTrig.zero64).get
            ⟨j.val - (cfg.tokenBuckets + cfg.scalarBuckets), hj⟩ = PortableTrig.zero64 :=
          Vector.getElem_replicate hj
        rw [hRep, narrowTanh64_zero_eq] at h1
        exact h1

private theorem dotProduct64_single_nonzero {d : Nat} (row : Vector Acorn.DiagonalRtu.Finite32 d)
    (x : Vector Binary32 d) (b : Fin d)
    (hxB : (x.get b).Finite ∧ |numerical32 (x.get b)| ≤ 1)
    (hRowB : |numerical32 (row.get b).value| ≤ 1)
    (hxZ : ∀ j : Fin d, j ≠ b → x.get j = Binary32.zero) :
    let prod := (Conversion.widen (row.get b).value).mul (Conversion.widen (x.get b))
    (Acorn.DiagonalRtu.dotProduct64 row x).Finite ∧ prod.Finite ∧
      numerical64 (Acorn.DiagonalRtu.dotProduct64 row x) = numerical64 prod := by
  let term : Fin d → Binary64 := fun j =>
    (Conversion.widen (row.get j).value).mul (Conversion.widen (x.get j))
  have hProdF : (term b).Finite ∧ |numerical64 (term b)| ≤ 2 := by
    have hW1 := Conversion.widen_finite _ (row.get b).finite
    have hW2 := Conversion.widen_finite _ hxB.1
    have hM := binary64_mul_finite_error _ _ hW1 hW2 (by
      rw [numerical_widen_exact _ (row.get b).finite, numerical_widen_exact _ hxB.1, abs_mul]
      nlinarith [abs_nonneg (numerical32 (row.get b).value), abs_nonneg (numerical32 (x.get b))])
    have hTri := abs_sub_abs_le_abs_sub (numerical64 (term b))
      (numerical64 (Conversion.widen (row.get b).value) * numerical64 (Conversion.widen (x.get b)))
    rw [numerical_widen_exact _ (row.get b).finite, numerical_widen_exact _ hxB.1] at hTri
    have hProdLe : |numerical32 (row.get b).value * numerical32 (x.get b)| ≤ 1 := by
      rw [abs_mul]
      nlinarith [abs_nonneg (numerical32 (row.get b).value), abs_nonneg (numerical32 (x.get b))]
    have hM2 := hM.2
    rw [numerical_widen_exact _ (row.get b).finite, numerical_widen_exact _ hxB.1] at hM2
    exact ⟨hM.1, by linarith⟩
  have hZeroTerm : ∀ j : Fin d, j ≠ b → (term j).Finite ∧ numerical64 (term j) = 0 :=
    fun j hNe => by
    have hxj := hxZ j hNe
    exact b64_mul_zero_r _ _ (Conversion.widen_finite _ (row.get j).finite)
      (by rw [hxj]; decide) (by rw [hxj]; decide)
  have hFoldNotMem : ∀ (items : List (Fin d)) (acc : Binary64),
      b ∉ items → acc.Finite → |numerical64 acc| ≤ 1000 →
      (items.foldl (fun a j => a.add (term j)) acc).Finite ∧
        numerical64 (items.foldl (fun a j => a.add (term j)) acc) = numerical64 acc := by
    intro items; induction items with
    | nil => intro acc _ hF _; exact ⟨hF, rfl⟩
    | cons j rest ih =>
      intro acc hNM hF hB
      rw [List.foldl_cons]
      have hNe : j ≠ b := fun h => hNM (h ▸ List.mem_cons_self)
      have hTj := hZeroTerm j hNe
      have hA := b64_add_zero_r acc (term j) hF hTj.1 hTj.2 (by linarith)
      have hRec := ih _ (fun hm => hNM (List.mem_cons_of_mem j hm)) hA.1 (by rw [hA.2]; exact hB)
      exact ⟨hRec.1, hRec.2.trans hA.2⟩
  have hFoldMem : ∀ (items : List (Fin d)) (acc : Binary64),
      items.Nodup → b ∈ items → acc.Finite → numerical64 acc = 0 →
      (items.foldl (fun a j => a.add (term j)) acc).Finite ∧
        numerical64 (items.foldl (fun a j => a.add (term j)) acc) = numerical64 (term b) := by
    intro items; induction items with
    | nil => intro _ _ hMem; cases hMem
    | cons j rest ih =>
      intro acc hNd hMem hF h0
      rw [List.nodup_cons] at hNd
      rw [List.foldl_cons]
      by_cases hEq : j = b
      · subst hEq
        have hA := b64_add_zero_l acc (term j) hF hProdF.1 h0 (by linarith [hProdF.2])
        have hRec := hFoldNotMem rest _ hNd.1 hA.1 (by rw [hA.2]; linarith [hProdF.2])
        exact ⟨hRec.1, hRec.2.trans hA.2⟩
      · have hTj := hZeroTerm j hEq
        have hA := b64_add_zero_r acc (term j) hF hTj.1 hTj.2 (by rw [h0]; norm_num)
        have hmRest : b ∈ rest := by
          rcases List.mem_cons.mp hMem with rfl | hm
          · exact absurd rfl hEq
          · exact hm
        exact ih _ hNd.2 hmRest hA.1 (hA.2.trans h0)
  rw [Acorn.DiagonalRtu.dotProduct64_def]
  have hRes := hFoldMem (List.finRange d) PortableTrig.zero64
    (List.nodup_finRange d) (List.mem_finRange b) b64_zero_fin b64_zero_num
  exact ⟨hRes.1, hProdF.1, hRes.2⟩

private theorem realTanh_abs_eq (r : ℝ) : |realTanh r| = realTanh |r| := by
  rcases le_or_gt (0 : ℝ) r with hNN | hNeg
  · rw [abs_of_nonneg hNN, abs_of_nonneg]
    have := realTanh_lower_ratio _ hNN
    linarith [div_nonneg hNN (by linarith : (0 : ℝ) ≤ 1 + r)]
  · rw [abs_of_neg hNeg]
    have hT := realTanh_lower_ratio (-r) (by linarith)
    have hPos : 0 ≤ realTanh (-r) := le_trans (div_nonneg (by linarith) (by linarith)) hT
    rw [realTanh_odd] at hPos
    rw [abs_of_nonpos (by linarith), realTanh_odd]

private theorem rtuUnit_singleToken_bounds {d : Nat} (obs32 : Vector Binary32 d) (b : Fin d)
    (hObsB : (obs32.get b).Finite ∧
      (3 / 8 : ℚ) - 1 / 10000 ≤ |numerical32 (obs32.get b)| ∧ |numerical32 (obs32.get b)| ≤ 1)
    (hObsZ : ∀ j : Fin d, j ≠ b → obs32.get j = Binary32.zero)
    (isSecond : Bool) (h1 h2 : Acorn.DiagonalRtu.Finite32)
    (hh1 : h1.value = Binary32.zero ∨ h1.value = Binary32.zero.negate)
    (hh2 : h2.value = Binary32.zero ∨ h2.value = Binary32.zero.negate)
    (row : Vector Acorn.DiagonalRtu.Finite32 d)
    (hRow : ∃ w : UInt64, row.get b = v2NonZeroRtuWeight w) :
    let dyn := UnitDynamics.compute NuLogParam.default ThetaLogParam.default
    let cAbs : ℚ := numerical64 dyn.gamma * |numerical32 (obs32.get b)|
    let u := Acorn.DiagonalRtu.dotProduct64 row obs32
    let pre := if isSecond then
        linearPre2 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u
      else
        linearPre1 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u
    let hNext := Acorn.DiagonalRtu.Finite32.orFallback (if isSecond then h2 else h1)
      (Conversion.narrow pre)
    let out := Conversion.narrow (PortableTrig.tanhWide64 (Conversion.widen hNext.value))
    out.Finite ∧
      (72 / 100 : ℚ) * ((1 / 2 : ℚ) * cAbs) - 1 / 50000 ≤ |numerical32 out| ∧
      |numerical32 out| ≤ (13 / 10 : ℚ) * cAbs + 1 / 50000 ∧
      (1 / 30 : ℚ) ≤ |numerical32 out| ∧ |numerical32 out| ≤ 3 / 8 := by
  have hDynB := defaultRtuDyn_gamma_bounds
  set dyn := UnitDynamics.compute NuLogParam.default ThetaLogParam.default
  have hDynAll := unitDynamics_finite_and_contractive NuLogParam.default ThetaLogParam.default
  set cAbs : ℚ := numerical64 dyn.gamma * |numerical32 (obs32.get b)|
  have hcAbsLo : (3 / 32 : ℚ) - 1 / 10000 ≤ cAbs := by
    have h1 := mul_le_mul hDynB.2.1 hObsB.2.1 (by norm_num) (by linarith [hDynB.2.1])
    linarith
  have hcAbsHi : cAbs ≤ 3 / 8 := by
    have h1 := mul_le_mul hDynB.2.2 hObsB.2.2 (abs_nonneg _) (by norm_num)
    linarith
  rcases hRow with ⟨w, hw⟩
  have hwB := v2NonZeroRtuWeight_bounds w
  rw [← hw] at hwB
  have hDot := dotProduct64_single_nonzero row obs32 b ⟨hObsB.1, hObsB.2.2⟩ hwB.2 hObsZ
  set u := Acorn.DiagonalRtu.dotProduct64 row obs32
  have hProd := binary64_mul_finite_error _ _ (Conversion.widen_finite _ (row.get b).finite)
    (Conversion.widen_finite _ hObsB.1) (by
      rw [numerical_widen_exact _ (row.get b).finite, numerical_widen_exact _ hObsB.1, abs_mul]
      have hM := mul_le_mul hwB.2 hObsB.2.2 (abs_nonneg _) (by norm_num)
      linarith)
  have huErr : |numerical64 u - numerical32 (row.get b).value * numerical32 (obs32.get b)| ≤
      1 / 137438953472 := by
    rw [hDot.2.2]
    simpa only [numerical_widen_exact _ (row.get b).finite, numerical_widen_exact _ hObsB.1]
      using hProd.2
  have huAbsLo : (1 / 2 : ℚ) * |numerical32 (obs32.get b)| - 1 / 137438953472 ≤
      |numerical64 u| := by
    have hTri := abs_sub_abs_le_abs_sub
      (numerical32 (row.get b).value * numerical32 (obs32.get b)) (numerical64 u)
    rw [abs_sub_comm, abs_mul] at hTri
    have hM := mul_le_mul_of_nonneg_right hwB.1 (abs_nonneg (numerical32 (obs32.get b)))
    linarith
  have huAbsHi : |numerical64 u| ≤ |numerical32 (obs32.get b)| + 1 / 137438953472 := by
    have hTri := abs_sub_abs_le_abs_sub (numerical64 u)
      (numerical32 (row.get b).value * numerical32 (obs32.get b))
    rw [abs_mul] at hTri
    have hM := mul_le_mul_of_nonneg_right hwB.2 (abs_nonneg (numerical32 (obs32.get b)))
    linarith
  have hGamPos : 0 < numerical64 dyn.gamma := by linarith [hDynB.2.1]
  have hGMul := binary64_mul_finite_error dyn.gamma u hDynB.1 hDot.1 (by
    rw [abs_mul, abs_of_pos hGamPos]
    have hM := mul_le_mul hDynB.2.2 (by linarith [huAbsHi, hObsB.2.2] : |numerical64 u| ≤ 2)
      (abs_nonneg _) (by norm_num)
    linarith)
  have hPreEq :
      let pre := if isSecond then
          linearPre2 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u
        else
          linearPre1 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u
      pre.Finite ∧ numerical64 pre = numerical64 (dyn.gamma.mul u) := by
    have h1F : (Conversion.widen h1.value).Finite := Conversion.widen_finite _ h1.finite
    have h2F : (Conversion.widen h2.value).Finite := Conversion.widen_finite _ h2.finite
    have h1Z : numerical64 (Conversion.widen h1.value) = 0 := by
      rw [numerical_widen_exact _ h1.finite]; rcases hh1 with h | h <;> rw [h] <;> decide
    have h2Z : numerical64 (Conversion.widen h2.value) = 0 := by
      rw [numerical_widen_exact _ h2.finite]; rcases hh2 with h | h <;> rw [h] <;> decide
    have m1 := b64_mul_zero_r dyn.g (Conversion.widen h1.value) hDynAll.2.2.2.2.2.1 h1F h1Z
    have m2 := b64_mul_zero_r dyn.phi (Conversion.widen h2.value) hDynAll.2.2.2.2.2.2.1 h2F h2Z
    have m3B : |numerical64 (dyn.gamma.mul u)| ≤ 10 := by
      have hT := abs_sub_abs_le_abs_sub (numerical64 (dyn.gamma.mul u))
        (numerical64 dyn.gamma * numerical64 u)
      rw [abs_mul, abs_of_pos hGamPos] at hT
      have hM := mul_le_mul hDynB.2.2 (by linarith [huAbsHi, hObsB.2.2] : |numerical64 u| ≤ 2)
        (abs_nonneg _) (by norm_num)
      linarith [hGMul.2]
    cases isSecond
    · simp only [Bool.false_eq_true, ↓reduceIte, linearPre1]
      have s1 := b64_sub_zero_zero _ _ m1.1 m2.1 m1.2 m2.2
      exact b64_add_zero_l _ _ s1.1 hGMul.1 s1.2 (by linarith)
    · simp only [↓reduceIte, linearPre2]
      have m1' := b64_mul_zero_r dyn.g (Conversion.widen h2.value) hDynAll.2.2.2.2.2.1 h2F h2Z
      have m2' := b64_mul_zero_r dyn.phi (Conversion.widen h1.value) hDynAll.2.2.2.2.2.2.1 h1F h1Z
      have s2 := b64_add_zero_l _ _ m1'.1 m2'.1 m1'.2 (by rw [m2'.2, abs_zero]; norm_num)
      exact b64_add_zero_l _ _ s2.1 hGMul.1 (s2.2.trans m2'.2) (by linarith)
  set pre := if isSecond then
      linearPre2 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u
    else
      linearPre1 dyn (Conversion.widen h1.value) (Conversion.widen h2.value) u
  have hPreLo : (1 / 2 : ℚ) * cAbs - 1 / 1000000000 ≤ |numerical64 pre| := by
    have hT := abs_sub_abs_le_abs_sub (numerical64 dyn.gamma * numerical64 u)
      (numerical64 (dyn.gamma.mul u))
    rw [abs_sub_comm, abs_mul, abs_of_pos hGamPos] at hT
    have h1 : (1 / 2 : ℚ) * cAbs - 1 / 10000000000 ≤ numerical64 dyn.gamma * |numerical64 u| := by
      have hM := mul_le_mul_of_nonneg_left huAbsLo (le_of_lt hGamPos)
      have hG : numerical64 dyn.gamma * (1 / 137438953472 : ℚ) ≤ 1 / 10000000000 := by
        linarith [hDynB.2.2]
      have hc : cAbs = numerical64 dyn.gamma * |numerical32 (obs32.get b)| := rfl
      linarith
    rw [hPreEq.2]; linarith [hGMul.2]
  have hPreHi : |numerical64 pre| ≤ cAbs + 1 / 1000000000 := by
    have hT := abs_sub_abs_le_abs_sub (numerical64 (dyn.gamma.mul u))
      (numerical64 dyn.gamma * numerical64 u)
    rw [abs_mul, abs_of_pos hGamPos] at hT
    have h1 : numerical64 dyn.gamma * |numerical64 u| ≤ cAbs + 1 / 10000000000 := by
      have hM := mul_le_mul_of_nonneg_left huAbsHi (le_of_lt hGamPos)
      have hG : numerical64 dyn.gamma * (1 / 137438953472 : ℚ) ≤ 1 / 10000000000 := by
        linarith [hDynB.2.2]
      have hc : cAbs = numerical64 dyn.gamma * |numerical32 (obs32.get b)| := rfl
      linarith
    rw [hPreEq.2]; linarith [hGMul.2]
  have hNH := narrow_error_of_abs_le pre hPreEq.1 (by linarith)
  have hFb : (Acorn.DiagonalRtu.Finite32.orFallback (if isSecond then h2 else h1)
      (Conversion.narrow pre)).value = Conversion.narrow pre := by
    unfold Acorn.DiagonalRtu.Finite32.orFallback; simp only [hNH.1, ↓reduceDIte]
  set h32 := Conversion.narrow pre
  have hhLo : (1 / 2 : ℚ) * cAbs - 1 / 500000 ≤ |numerical32 h32| := by
    have hT := abs_sub_abs_le_abs_sub (numerical64 pre) (numerical32 h32)
    rw [abs_sub_comm] at hT; linarith [hNH.2]
  have hhHi : |numerical32 h32| ≤ cAbs + 1 / 500000 := by
    have hT := abs_sub_abs_le_abs_sub (numerical32 h32) (numerical64 pre)
    linarith [hNH.2]
  have hhHi38 : |numerical32 h32| ≤ 3 / 8 + 1 / 500000 := by linarith
  have hWFin := Conversion.widen_finite h32 hNH.1
  have hWVal := numerical_widen_exact h32 hNH.1
  obtain ⟨hyF, hyLo, hyHi, hyErr⟩ := tanhWide64_finite_bounds_and_error (Conversion.widen h32) hWFin
  set y := PortableTrig.tanhWide64 (Conversion.widen h32)
  have hyE : |(numerical64 y : ℝ) - realTanh (numerical32 h32 : ℝ)| ≤ 3 / 100000000 := by
    simpa only [hWVal] using hyErr
  have hRealLo : (72 / 100 : ℝ) * |(numerical32 h32 : ℝ)| ≤
      |realTanh (numerical32 h32 : ℝ)| := by
    rw [realTanh_abs_eq]
    have hR := realTanh_lower_ratio |(numerical32 h32 : ℝ)| (abs_nonneg _)
    have hAbsLe : |(numerical32 h32 : ℝ)| ≤ 3 / 8 + 1 / 500000 := by
      have h : ((|numerical32 h32| : ℚ) : ℝ) ≤ ((3 / 8 + 1 / 500000 : ℚ) : ℝ) := by
        exact_mod_cast hhHi38
      push_cast at h; exact h
    have hDiv : (72 / 100 : ℝ) * |(numerical32 h32 : ℝ)| ≤
        |(numerical32 h32 : ℝ)| / (1 + |(numerical32 h32 : ℝ)|) := by
      rw [le_div_iff₀ (by linarith [abs_nonneg (numerical32 h32 : ℝ)])]
      have hM : (72 / 100 : ℝ) * (1 + |(numerical32 h32 : ℝ)|) ≤ 1 := by linarith
      have hM2 := mul_le_mul_of_nonneg_right hM (abs_nonneg (numerical32 h32 : ℝ))
      linarith
    linarith
  have hRealHi : |realTanh (numerical32 h32 : ℝ)| ≤ (13 / 10 : ℝ) * |(numerical32 h32 : ℝ)| := by
    rw [realTanh_abs_eq]
    have hAbsLe : |(numerical32 h32 : ℝ)| ≤ 4 / 10 := by
      have h : ((|numerical32 h32| : ℚ) : ℝ) ≤ ((4 / 10 : ℚ) : ℝ) := by
        exact_mod_cast (by linarith : |numerical32 h32| ≤ 4 / 10)
      push_cast at h; exact h
    exact realTanh_upper_ratio _ (abs_nonneg _) hAbsLe
  have hyAbsLo : (72 / 100 : ℚ) * ((1 / 2 : ℚ) * cAbs) - 1 / 100000 ≤ |numerical64 y| := by
    have hT := abs_sub_abs_le_abs_sub (realTanh (numerical32 h32 : ℝ)) (numerical64 y : ℝ)
    rw [abs_sub_comm] at hT
    have hR : ((72 / 100 * (1 / 2 * cAbs) - 1 / 100000 : ℚ) : ℝ) ≤ (|numerical64 y| : ℝ) := by
      push_cast
      have hLoR : ((1 / 2 * cAbs - 1 / 500000 : ℚ) : ℝ) ≤ ((|numerical32 h32| : ℚ) : ℝ) := by
        exact_mod_cast hhLo
      push_cast at hLoR
      linarith
    exact_mod_cast hR
  have hyAbsHi : |numerical64 y| ≤ (13 / 10 : ℚ) * cAbs + 1 / 100000 := by
    have hT := abs_sub_abs_le_abs_sub (numerical64 y : ℝ) (realTanh (numerical32 h32 : ℝ))
    have hR : (|numerical64 y| : ℝ) ≤ ((13 / 10 * cAbs + 1 / 100000 : ℚ) : ℝ) := by
      push_cast
      have hHiR : ((|numerical32 h32| : ℚ) : ℝ) ≤ ((cAbs + 1 / 500000 : ℚ) : ℝ) := by
        exact_mod_cast hhHi
      push_cast at hHiR
      linarith
    exact_mod_cast hR
  have hOutN := narrow_error_of_abs_le y hyF (by linarith [abs_le.mpr ⟨hyLo, hyHi⟩])
  have hOutLo : (72 / 100 : ℚ) * ((1 / 2 : ℚ) * cAbs) - 1 / 50000 ≤
      |numerical32 (Conversion.narrow y)| := by
    have hT := abs_sub_abs_le_abs_sub (numerical64 y) (numerical32 (Conversion.narrow y))
    rw [abs_sub_comm] at hT; linarith [hOutN.2]
  have hOutHi : |numerical32 (Conversion.narrow y)| ≤ (13 / 10 : ℚ) * cAbs + 1 / 50000 := by
    have hT := abs_sub_abs_le_abs_sub (numerical32 (Conversion.narrow y)) (numerical64 y)
    linarith [hOutN.2]
  have hOut38 : |numerical32 (Conversion.narrow y)| ≤ 3 / 8 := by
    have hRealLe : |realTanh (numerical32 h32 : ℝ)| ≤ 3 / 8 - 1 / 400 := by
      rw [realTanh_abs_eq, realTanh_eq_neg_exp]
      have hAbsLe : |(numerical32 h32 : ℝ)| ≤ 3 / 8 + 1 / 500000 := by
        have h : ((|numerical32 h32| : ℚ) : ℝ) ≤ ((3 / 8 + 1 / 500000 : ℚ) : ℝ) := by
          exact_mod_cast hhHi38
        push_cast at h; exact h
      have hHalf : (20 / 21 : ℝ) ≤ Real.exp (-|(numerical32 h32 : ℝ)| / 8) := by
        linarith [Real.add_one_le_exp (-|(numerical32 h32 : ℝ)| / 8)]
      have hPow4 : (8227 / 10000 : ℝ) ≤ Real.exp (-|(numerical32 h32 : ℝ)| / 2) := by
        have hEq4 : Real.exp (-|(numerical32 h32 : ℝ)| / 2) =
            (Real.exp (-|(numerical32 h32 : ℝ)| / 8)) ^ 4 := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [hEq4]
        have hP := pow_le_pow_left₀ (by norm_num) hHalf 4
        linarith [show (8227 / 10000 : ℝ) ≤ (20 / 21 : ℝ) ^ 4 by norm_num]
      have hPow8 : (6768 / 10000 : ℝ) ≤ Real.exp (-|(numerical32 h32 : ℝ)|) := by
        have hEq2 : Real.exp (-|(numerical32 h32 : ℝ)|) =
            (Real.exp (-|(numerical32 h32 : ℝ)| / 2)) ^ 2 := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [hEq2]
        have hP := pow_le_pow_left₀ (by norm_num) hPow4 2
        linarith [show (6768 / 10000 : ℝ) ≤ (8227 / 10000 : ℝ) ^ 2 by norm_num]
      have hPow16 : (458 / 1000 : ℝ) ≤ Real.exp (-(2 * |(numerical32 h32 : ℝ)|)) := by
        have hEq2 : Real.exp (-(2 * |(numerical32 h32 : ℝ)|)) =
            (Real.exp (-|(numerical32 h32 : ℝ)|)) ^ 2 := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [hEq2]
        have hP := pow_le_pow_left₀ (by norm_num) hPow8 2
        linarith [show (458 / 1000 : ℝ) ≤ (6768 / 10000 : ℝ) ^ 2 by norm_num]
      have hDen : (0 : ℝ) < 1 + Real.exp (-(2 * |(numerical32 h32 : ℝ)|)) := by
        linarith [Real.exp_pos (-(2 * |(numerical32 h32 : ℝ)|))]
      rw [div_le_iff₀ hDen]
      linarith
    have hyAbs38 : |numerical64 y| ≤ 3 / 8 - 1 / 600 := by
      have hT := abs_sub_abs_le_abs_sub (numerical64 y : ℝ) (realTanh (numerical32 h32 : ℝ))
      have hR : (|numerical64 y| : ℝ) ≤ ((3 / 8 - 1 / 600 : ℚ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hR
    have hT := abs_sub_abs_le_abs_sub (numerical32 (Conversion.narrow y)) (numerical64 y)
    linarith [hOutN.2]
  dsimp only; rw [hFb]
  exact ⟨hOutN.1, hOutLo, hOutHi, by linarith, hOut38⟩

private theorem rtuFeats_singleToken_bounds {maxTokens maxScalars : Nat} (cfg : AgentConfig)
    (seed : UInt64) (hTok : 0 < maxTokens) (word : Features.SensorWord) :
    let feats := (encodeAndRtuCosted cfg (State.initial cfg seed)
      (singleTokenObs (maxScalars := maxScalars) hTok word)).val.1
    (∀ j : Fin cfg.rtuFeatureDim,
      (feats[j]).Finite ∧ (1 / 30 : ℚ) ≤ |numerical32 feats[j]| ∧
        |numerical32 feats[j]| ≤ 3 / 8) ∧
    (∀ j : Fin cfg.rtuFeatureDim,
      |numerical32 feats[j]| ≤
        (37 / 10 : ℚ) * |numerical32 (feats.get ⟨0, cfg.rtuFeatureDimPos⟩)|) := by
  let s0 := State.initial cfg seed
  let obs := singleTokenObs (maxScalars := maxScalars) hTok word
  let bt := tokenBucket cfg.tokenBuckets cfg.tokenBucketsPos word
  let b : Fin cfg.obsDim := ⟨bt.val, by unfold AgentConfig.obsDim; omega⟩
  have hObsE := encodeObs_singleToken_entries (maxScalars := maxScalars) cfg hTok word
  dsimp only at hObsE
  let obs32 := unitScalarVecToBinary32 (encodeObs cfg obs)
  have hObsB : (obs32.get b).Finite ∧
      (3 / 8 : ℚ) - 1 / 10000 ≤ |numerical32 (obs32.get b)| ∧ |numerical32 (obs32.get b)| ≤ 1 := by
    have hG : obs32.get b = ((encodeObs cfg obs).get b).value := by
      unfold obs32 unitScalarVecToBinary32
      change (Vector.ofFn _)[b.val]'b.isLt = _; rw [Vector.getElem_ofFn]
    rw [hG]
    exact ⟨((encodeObs cfg obs).get b).legal.1, hObsE.1.1, hObsE.1.2⟩
  have hObsZ : ∀ j : Fin cfg.obsDim, j ≠ b → obs32.get j = Binary32.zero := fun j hNe => by
    have hG : obs32.get j = ((encodeObs cfg obs).get j).value := by
      unfold obs32 unitScalarVecToBinary32
      change (Vector.ofFn _)[j.val]'j.isLt = _; rw [Vector.getElem_ofFn]
    rw [hG, hObsE.2 j hNe]; rfl
  have hDynB := defaultRtuDyn_gamma_bounds
  set dyn := UnitDynamics.compute NuLogParam.default ThetaLogParam.default
  set cAbs : ℚ := numerical64 dyn.gamma * |numerical32 (obs32.get b)|
  have hcAbsLo : (3 / 32 : ℚ) - 1 / 10000 ≤ cAbs := by
    have h1 := mul_le_mul hDynB.2.1 hObsB.2.1 (by norm_num) (by linarith [hDynB.2.1])
    linarith
  have hOneOut := fun isSecond h1 h2 hh1 hh2 row hRow =>
    rtuUnit_singleToken_bounds obs32 b hObsB hObsZ isSecond h1 h2 hh1 hh2 row hRow
  have hEach : ∀ j : Fin cfg.rtuFeatureDim,
      let v := ((encodeAndRtuCosted cfg s0 obs).val.1).get j
      v.Finite ∧
        (72 / 100 : ℚ) * ((1 / 2 : ℚ) * cAbs) - 1 / 50000 ≤ |numerical32 v| ∧
        |numerical32 v| ≤ (13 / 10 : ℚ) * cAbs + 1 / 50000 ∧
        (1 / 30 : ℚ) ≤ |numerical32 v| ∧ |numerical32 v| ≤ 3 / 8 := fun j => by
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
      have hNu : s0.rtuParams.nuLog.get u = NuLogParam.default :=
        State.initial_rtuParams_nuLog cfg seed u
      have hTh : s0.rtuParams.thetaLog.get u = ThetaLogParam.default :=
        State.initial_rtuParams_thetaLog cfg seed u
      have hDot1 : (Acorn.DiagonalRtu.dotProduct64Costed (s0.rtuParams.wx1.get u) obs32).val =
          Acorn.DiagonalRtu.dotProduct64 (s0.rtuParams.wx1.get u) obs32 := rfl
      rw [hNu, hTh, hDot1]
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        hOneOut false (s0.rtuState.h1.get u) (s0.rtuState.h2.get u)
          ((State.initial_rtuZeroHidden cfg seed).1 u) ((State.initial_rtuZeroHidden cfg seed).2 u)
          (s0.rtuParams.wx1.get u) (State.initial_rtuParams_wx1_entry cfg seed u b)
    · rename_i hj
      have hLt : j.val - cfg.rtuUnits < cfg.rtuUnits := by
        have h := j.isLt; unfold AgentConfig.rtuFeatureDim at h; omega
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
      have hNu : s0.rtuParams.nuLog.get u = NuLogParam.default :=
        State.initial_rtuParams_nuLog cfg seed u
      have hTh : s0.rtuParams.thetaLog.get u = ThetaLogParam.default :=
        State.initial_rtuParams_thetaLog cfg seed u
      have hDot2 : (Acorn.DiagonalRtu.dotProduct64Costed (s0.rtuParams.wx2.get u) obs32).val =
          Acorn.DiagonalRtu.dotProduct64 (s0.rtuParams.wx2.get u) obs32 := rfl
      rw [hNu, hTh, hDot2]
      simpa only [↓reduceIte] using
        hOneOut true (s0.rtuState.h1.get u) (s0.rtuState.h2.get u)
          ((State.initial_rtuZeroHidden cfg seed).1 u) ((State.initial_rtuZeroHidden cfg seed).2 u)
          (s0.rtuParams.wx2.get u) (State.initial_rtuParams_wx2_entry cfg seed u b)
  refine ⟨fun j => ⟨(hEach j).1, (hEach j).2.2.2.1, (hEach j).2.2.2.2⟩, fun j => ?_⟩
  have h0 := hEach ⟨0, cfg.rtuFeatureDimPos⟩
  have hj := hEach j
  change |numerical32 (((encodeAndRtuCosted cfg s0 obs).val.1).get j)| ≤ _
  linarith [h0.2.1, hj.2.2.1, hcAbsLo]

private theorem rmsSumSq64_bounds {d : Nat} (hdLe : d ≤ 128) (x : Vector Binary32 d)
    (hx : ∀ j : Fin d,
      (x[j]).Finite ∧ (1 / 30 : ℚ) ≤ |numerical32 x[j]| ∧ |numerical32 x[j]| ≤ 3 / 8) :
    (rmsSumSq64 x).Finite ∧ (d : ℚ) * (1 / 950) ≤ numerical64 (rmsSumSq64 x) ∧
      numerical64 (rmsSumSq64 x) ≤ (d : ℚ) * (9 / 64 + 1 / 100000000) := by
  have hFold : ∀ (items : List (Fin d)) (acc : Binary64),
      acc.Finite → 0 ≤ numerical64 acc → numerical64 acc + (items.length : ℚ) * (1 / 4) ≤ 50 →
      let out := items.foldl (fun a i => rmsSumSq64Step a x[i]) acc
      out.Finite ∧
        numerical64 acc + (items.length : ℚ) * (1 / 950) ≤ numerical64 out ∧
        numerical64 out ≤ numerical64 acc + (items.length : ℚ) * (9 / 64 + 1 / 100000000) := by
    intro items; induction items with
    | nil => intro acc hF _ _; exact ⟨hF, by simp, by simp⟩
    | cons i rest ih =>
      intro acc hF h0 h50
      rw [List.foldl_cons]
      have hAcc50 : numerical64 acc ≤ 50 := by
        have : (0 : ℚ) ≤ ((i :: rest).length : ℚ) * (1 / 4) := by positivity
        linarith
      have hW := Conversion.widen_finite _ (hx i).1
      have hWN := numerical_widen_exact _ (hx i).1
      have hSq := binary64_mul_finite_error _ _ hW hW (by
        rw [hWN, abs_mul]
        have hM := mul_le_mul (hx i).2.2 (hx i).2.2 (abs_nonneg _) (by norm_num)
        linarith)
      have hSqLo : (1 / 900 : ℚ) - 1 / 137438953472 ≤
          numerical64 ((Conversion.widen x[i]).mul (Conversion.widen x[i])) := by
        have hT := (abs_le.mp hSq.2).1; rw [hWN] at hT
        have hS := mul_le_mul (hx i).2.1 (hx i).2.1 (by norm_num) (abs_nonneg _)
        rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)] at hS; linarith
      have hSqHi : numerical64 ((Conversion.widen x[i]).mul (Conversion.widen x[i])) ≤
          9 / 64 + 1 / 137438953472 := by
        have hT := (abs_le.mp hSq.2).2; rw [hWN] at hT
        have hS := mul_le_mul (hx i).2.2 (hx i).2.2 (abs_nonneg _) (by norm_num)
        rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)] at hS; linarith
      have hA := binary64_add_finite_error acc _ hF hSq.1 (by
        rw [abs_of_nonneg (by linarith)]; linarith)
      have hALo : numerical64 acc + 1 / 950 ≤ numerical64 (rmsSumSq64Step acc x[i]) := by
        unfold rmsSumSq64Step; linarith [(abs_le.mp hA.2).1]
      have hAHi : numerical64 (rmsSumSq64Step acc x[i]) ≤
          numerical64 acc + (9 / 64 + 1 / 100000000) := by
        unfold rmsSumSq64Step; linarith [(abs_le.mp hA.2).2]
      have hAF : (rmsSumSq64Step acc x[i]).Finite := by unfold rmsSumSq64Step; exact hA.1
      have hRec := ih (rmsSumSq64Step acc x[i]) hAF (by linarith) (by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at h50
        linarith)
      refine ⟨hRec.1, ?_, ?_⟩ <;>
        (simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith [hRec.2.1, hRec.2.2])
  have h0 := hFold (List.finRange d) CompactTrunk.zero64 compactZero64_fin
    (by rw [compactZero64_num])
    (by
      rw [List.length_finRange, compactZero64_num, zero_add]
      have hdQ : (d : ℚ) ≤ 128 := by exact_mod_cast hdLe
      linarith)
  rw [List.length_finRange, compactZero64_num, zero_add, zero_add] at h0
  exact h0

private theorem rmsNorm_from_denom_bounds {d : Nat} (hdPos : 0 < d) (eps : RmsEps32)
    (x : Vector Binary32 d) (denom : Binary64) (hDenEq : rmsDenom64 x hdPos eps = denom)
    (hDenF : denom.Finite) (hDenLo : (1 / 33 : ℚ) ≤ numerical64 denom)
    (hDenHi : numerical64 denom ≤ 6 / 5)
    (hx : ∀ j : Fin d,
      (x[j]).Finite ∧ (1 / 30 : ℚ) ≤ |numerical32 x[j]| ∧ |numerical32 x[j]| ≤ 3 / 8)
    (hRatio : ∀ j : Fin d,
      |numerical32 x[j]| ≤ (37 / 10 : ℚ) * |numerical32 (x.get ⟨0, hdPos⟩)|) :
    let xN := rmsNorm x hdPos eps
    (∀ j : Fin d, (xN[j]).Finite ∧ |numerical32 xN[j]| ≤ 15) ∧
    (1 / 40 : ℚ) ≤ |numerical32 (xN.get ⟨0, hdPos⟩)| ∧
    (∀ j : Fin d, |numerical32 xN[j]| ≤ (38 / 10 : ℚ) * |numerical32 (xN.get ⟨0, hdPos⟩)|) := by
  have hDenPos : 0 < numerical64 denom := by linarith
  have hCoord : ∀ j : Fin d,
      ((rmsNorm x hdPos eps)[j]).Finite ∧
      |numerical32 ((rmsNorm x hdPos eps)[j]) - numerical32 x[j] / numerical64 denom| ≤
        1 / 500000 := fun j => by
    unfold rmsNorm
    rw [Fin.getElem_fin, Vector.getElem_ofFn, hDenEq]
    have hWj := Conversion.widen_finite _ (hx j).1
    have hWNj := numerical_widen_exact _ (hx j).1
    have hDiv := binary64_div_finite_error (Conversion.widen x[j]) denom hWj hDenF
      (by linarith) (by
        rw [hWNj, abs_div, abs_of_pos hDenPos, div_le_iff₀ hDenPos]
        linarith [(hx j).2.2])
    have hDivB : |numerical64 ((Conversion.widen x[j]).div denom)| ≤ 15 := by
      have hT := abs_sub_abs_le_abs_sub (numerical64 ((Conversion.widen x[j]).div denom))
        (numerical64 (Conversion.widen x[j]) / numerical64 denom)
      rw [hWNj, abs_div, abs_of_pos hDenPos] at hT
      have hQ : |numerical32 x[j]| / numerical64 denom ≤ 13 := by
        rw [div_le_iff₀ hDenPos]; linarith [(hx j).2.2]
      have hD2 := hDiv.2; rw [hWNj] at hD2
      linarith
    have hN := narrow_error_of_abs_le _ hDiv.1 (by linarith)
    have hTri := abs_add_le
      (numerical32 (Conversion.narrow ((Conversion.widen x[j]).div denom)) -
        numerical64 ((Conversion.widen x[j]).div denom))
      (numerical64 ((Conversion.widen x[j]).div denom) - numerical32 x[j] / numerical64 denom)
    rw [sub_add_sub_cancel] at hTri
    have hDiv2 := hDiv.2; rw [hWNj] at hDiv2
    exact ⟨hN.1, by linarith [hN.2]⟩
  have h0Lo : (1 / 40 : ℚ) ≤ |numerical32 ((rmsNorm x hdPos eps).get ⟨0, hdPos⟩)| := by
    have hC0 : |numerical32 ((rmsNorm x hdPos eps).get ⟨0, hdPos⟩) -
        numerical32 (x.get ⟨0, hdPos⟩) / numerical64 denom| ≤ 1 / 500000 := (hCoord ⟨0, hdPos⟩).2
    have hQ : (1 / 36 : ℚ) ≤ |numerical32 (x.get ⟨0, hdPos⟩)| / numerical64 denom := by
      rw [le_div_iff₀ hDenPos]
      have h0 := (hx ⟨0, hdPos⟩).2.1
      change (1 / 30 : ℚ) ≤ |numerical32 (x.get ⟨0, hdPos⟩)| at h0
      linarith
    have hT := abs_sub_abs_le_abs_sub (numerical32 (x.get ⟨0, hdPos⟩) / numerical64 denom)
      (numerical32 ((rmsNorm x hdPos eps).get ⟨0, hdPos⟩))
    rw [abs_sub_comm, abs_div, abs_of_pos hDenPos] at hT
    linarith
  refine ⟨fun j => ⟨(hCoord j).1, ?_⟩, h0Lo, fun j => ?_⟩
  · have hCj := hCoord j
    have hT := abs_sub_abs_le_abs_sub (numerical32 ((rmsNorm x hdPos eps)[j]))
      (numerical32 x[j] / numerical64 denom)
    rw [abs_div, abs_of_pos hDenPos] at hT
    have hQ : |numerical32 x[j]| / numerical64 denom ≤ 13 := by
      rw [div_le_iff₀ hDenPos]; linarith [(hx j).2.2]
    linarith [hCj.2]
  · have hC0 : |numerical32 ((rmsNorm x hdPos eps).get ⟨0, hdPos⟩) -
        numerical32 (x.get ⟨0, hdPos⟩) / numerical64 denom| ≤ 1 / 500000 := (hCoord ⟨0, hdPos⟩).2
    have hCj := hCoord j
    have hTj := abs_sub_abs_le_abs_sub (numerical32 ((rmsNorm x hdPos eps)[j]))
      (numerical32 x[j] / numerical64 denom)
    have hT0 := abs_sub_abs_le_abs_sub (numerical32 (x.get ⟨0, hdPos⟩) / numerical64 denom)
      (numerical32 ((rmsNorm x hdPos eps).get ⟨0, hdPos⟩))
    rw [abs_div, abs_of_pos hDenPos] at hTj
    rw [abs_sub_comm, abs_div, abs_of_pos hDenPos] at hT0
    have hDivR : |numerical32 x[j]| / numerical64 denom ≤
        (37 / 10 : ℚ) * (|numerical32 (x.get ⟨0, hdPos⟩)| / numerical64 denom) := by
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hDenPos]
      exact hRatio j
    linarith [hCj.2]

private theorem rmsNorm_singleToken_bounds {d : Nat} (hdPos : 0 < d) (hdLe : d ≤ 128)
    (eps : RmsEps32) (x : Vector Binary32 d)
    (hx : ∀ j : Fin d,
      (x[j]).Finite ∧ (1 / 30 : ℚ) ≤ |numerical32 x[j]| ∧ |numerical32 x[j]| ≤ 3 / 8)
    (hRatio : ∀ j : Fin d,
      |numerical32 x[j]| ≤ (37 / 10 : ℚ) * |numerical32 (x.get ⟨0, hdPos⟩)|) :
    let xN := rmsNorm x hdPos eps
    (∀ j : Fin d, (xN[j]).Finite ∧ |numerical32 xN[j]| ≤ 15) ∧
    (1 / 40 : ℚ) ≤ |numerical32 (xN.get ⟨0, hdPos⟩)| ∧
    (∀ j : Fin d, |numerical32 xN[j]| ≤ (38 / 10 : ℚ) * |numerical32 (xN.get ⟨0, hdPos⟩)|) := by
  have hdBound : d ≤ CompactTrunk.maxDim := Nat.le_trans hdLe (by decide)
  have hDenom := rmsDenom64_finite_and_pos hdPos hdBound x (fun j => (hx j).1) eps
  have hSumB := rmsSumSq64_bounds hdLe x hx
  have hdPosQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hdPos
  have hSumNN : 0 ≤ numerical64 (rmsSumSq64 x) := by
    have : (0 : ℚ) ≤ (d : ℚ) * (1 / 950) := by positivity
    linarith [hSumB.2.1]
  have hDimEq : (Binary64.ofUInt64 d.toUInt64).Finite ∧
      numerical64 (Binary64.ofUInt64 d.toUInt64) = (d : ℚ) := by
    have hU64 : UInt64.size = 2 ^ 64 := rfl
    have hdEq : d.toUInt64.toNat = d := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' (by omega)]
    have hdLt : d.toUInt64.toNat < 2 ^ 53 := by omega
    have hFin : (Binary64.ofUInt64 d.toUInt64).Finite := by
      unfold Binary64.Finite Binary64.magnitude
      rw [UInt64.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_left (ofUInt64_word_bound d.toUInt64 hdLt)
    exact ⟨hFin, by rw [numerical64_ofUInt64 d.toUInt64 hdLt, hdEq]⟩
  have hMean := binary64_div_finite_error (rmsSumSq64 x) (Binary64.ofUInt64 d.toUInt64)
    hSumB.1 hDimEq.1 (by rw [hDimEq.2]; exact ne_of_gt hdPosQ) (by
      rw [hDimEq.2, abs_of_nonneg (div_nonneg hSumNN (le_of_lt hdPosQ)), div_le_iff₀ hdPosQ]
      linarith [hSumB.2.2])
  have hMeanHi : numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 d.toUInt64)) ≤ 1 / 5 := by
    have h1 := (abs_le.mp hMean.2).2
    rw [hDimEq.2] at h1
    have hDiv : numerical64 (rmsSumSq64 x) / (d : ℚ) ≤ 9 / 64 + 1 / 100000000 := by
      rw [div_le_iff₀ hdPosQ]; linarith [hSumB.2.2]
    linarith
  have hMeanNN : 0 ≤ numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 d.toUInt64)) := by
    have hM := roundNearestEven_mono Format.binary64
      (show (0 : ℝ) ≤ (numerical64 (rmsSumSq64 x) : ℝ) /
          (numerical64 (Binary64.ofUInt64 d.toUInt64) : ℝ) by
        exact_mod_cast div_nonneg hSumNN (by rw [hDimEq.2]; exact le_of_lt hdPosQ))
    rw [← binary64_div_roundNearestEven _ _ hSumB.1 hDimEq.1
      (by rw [hDimEq.2]; exact ne_of_gt hdPosQ) hMean.1, roundNearestEven_zero] at hM
    exact_mod_cast hM
  have hEpsHi : numerical32 eps.value ≤ 1 := by
    have := (numerical32_order eps.value rmsEpsRange.upper eps.legal.1 rmsEpsRange.upperFinite).mpr
      eps.legal.2.2
    simpa [rmsEpsRange, binary32_one_numerical] using this
  have hEpsLo : 0 ≤ numerical32 eps.value := by
    have hL := (numerical32_order rmsEpsRange.lower eps.value
      rmsEpsRange.lowerFinite eps.legal.1).mpr eps.legal.2.1
    have hLv : (0 : ℚ) ≤ numerical32 rmsEpsRange.lower := by
      change (0 : ℚ) ≤ (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-57 : Int); norm_num
    linarith
  set rad := rmsMeanSqPlusEps64 x hdPos eps
  have hRadAdd := binary64_add_finite_error _ (Conversion.widen eps.value)
    hMean.1 (Conversion.widen_finite _ eps.legal.1) (by
      rw [numerical_widen_exact _ eps.legal.1, abs_of_nonneg (by linarith)]; linarith)
  have hRadHi : numerical64 rad ≤ 6 / 5 + 1 / 100000 := by
    have h1 := (abs_le.mp hRadAdd.2).2
    rw [numerical_widen_exact _ eps.legal.1] at h1
    change numerical64 ((rmsSumSq64 x).div _ |>.add (Conversion.widen eps.value)) ≤ _
    linarith
  have hRadNN : 0 ≤ numerical64 rad := by
    change 0 ≤ numerical64 ((rmsSumSq64 x).div _ |>.add (Conversion.widen eps.value))
    have hM := roundNearestEven_mono Format.binary64 (show (0 : ℝ) ≤
      (numerical64 ((rmsSumSq64 x).div _) : ℝ) + (numerical64 (Conversion.widen eps.value) : ℝ) by
        rw [numerical_widen_exact _ eps.legal.1]; exact_mod_cast (by linarith))
    rw [← binary64_add_roundNearestEven _ _ hMean.1 (Conversion.widen_finite _ eps.legal.1)
      hRadAdd.1, roundNearestEven_zero] at hM
    exact_mod_cast hM
  have hRadLo : (1 / 1000 : ℚ) ≤ numerical64 rad := by
    have hML : (1 / 950 : ℚ) - 1 / 34359738368 ≤
        numerical64 ((rmsSumSq64 x).div (Binary64.ofUInt64 d.toUInt64)) := by
      have hT := (abs_le.mp hMean.2).1; rw [hDimEq.2] at hT
      have hDiv : (1 / 950 : ℚ) ≤ numerical64 (rmsSumSq64 x) / (d : ℚ) := by
        rw [le_div_iff₀ hdPosQ]; linarith [hSumB.2.1]
      linarith
    have hT := (abs_le.mp hRadAdd.2).1; rw [numerical_widen_exact _ eps.legal.1] at hT
    change (1 / 1000 : ℚ) ≤ numerical64 ((rmsSumSq64 x).div _ |>.add (Conversion.widen eps.value))
    linarith
  have hSmall : rad.less rmsScaleThreshold64 = true := by
    have hThF : rmsScaleThreshold64.Finite := by decide
    have hThV : numerical64 rmsScaleThreshold64 = (2 : ℚ) ^ (120 : Int) := by
      change (1 : ℚ) * 4503599627370496 * (2 : ℚ) ^ (68 : Int) = (2 : ℚ) ^ (120 : Int); norm_num
    rw [numerical64_less rad rmsScaleThreshold64 hRadAdd.1 hThF, decide_eq_true_eq, hThV]
    linarith [show (2 : ℚ) ^ (120 : Int) ≥ 100 by norm_num]
  have hDenomEq :
      rmsDenom64 x hdPos eps = Conversion.widen (Portable.sqrt (Conversion.narrow rad)) := by
    unfold rmsDenom64 rmsDenomOfRad64; rw [hSmall]; rfl
  have hNRad := narrow_error_of_abs_le rad hRadAdd.1 (by rw [abs_of_nonneg hRadNN]; linarith)
  have hNRadLo : (1 / 1024 : ℚ) ≤ numerical32 (Conversion.narrow rad) := by
    linarith [(abs_le.mp hNRad.2).1]
  have hNRadHi : numerical32 (Conversion.narrow rad) ≤ 5 / 4 := by
    linarith [(abs_le.mp hNRad.2).2]
  have hSqF := sqrt_finite (Conversion.narrow rad) hNRad.1 (by linarith)
  have hSqLo : (1 / 33 : ℚ) ≤ numerical32 (Portable.sqrt (Conversion.narrow rad)) := by
    have h1 := sqrt_mono ⟨0x3a800000⟩ (Conversion.narrow rad) (by decide) hNRad.1
      (by change (0 : ℚ) ≤ (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-33 : Int); norm_num)
      (by change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-33 : Int) ≤ _; norm_num; exact hNRadLo)
    have hSE := sqrt_error ⟨0x3a800000⟩ (by decide)
      (by change (0 : ℚ) ≤ (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-33 : Int); norm_num)
    have h1024 : numerical32 ⟨0x3a800000⟩ = 1 / 1024 := by
      change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-33 : Int) = 1 / 1024; norm_num
    have hSqrt32 : Real.sqrt (numerical32 ⟨0x3a800000⟩ : ℝ) = 1 / 32 := by
      have hSq : (1 / 1024 : ℝ) = (1 / 32 : ℝ) ^ 2 := by norm_num
      rw [h1024]; push_cast; rw [hSq, Real.sqrt_sq (by norm_num)]
    have hUlp := ulp_zpow Format.binary32 (-5)
    have hUlpV : ulp Format.binary32 (1 / 32 : ℝ) = (2 : ℝ) ^ (-28 : Int) := by
      simpa [show (2 : ℝ) ^ (-5 : Int) = 1 / 32 by norm_num,
        Format.targetExponent, Format.mantissaBits, Format.minExponent] using hUlp
    have hErr := hSE.2.2
    rw [hSqrt32, hUlpV] at hErr
    have hLoR : ((1 / 33 : ℚ) : ℝ) ≤ (numerical32 (Portable.sqrt ⟨0x3a800000⟩) : ℝ) := by
      push_cast
      linarith [(abs_le.mp hErr).1, show (2 : ℝ) ^ (-28 : Int) / 2 ≤ 1 / 1000000 by norm_num]
    have hLoQ : (1 / 33 : ℚ) ≤ numerical32 (Portable.sqrt ⟨0x3a800000⟩) := by exact_mod_cast hLoR
    linarith
  have hSqHi : numerical32 (Portable.sqrt (Conversion.narrow rad)) ≤ 6 / 5 := by
    have h1 := sqrt_mono (Conversion.narrow rad) ⟨0x3fa00000⟩ hNRad.1 (by decide) (by linarith)
      (by change _ ≤ (1 : ℚ) * 10485760 * (2 : ℚ) ^ (-23 : Int); norm_num; exact hNRadHi)
    have hSE := sqrt_error ⟨0x3fa00000⟩ (by decide)
      (by change (0 : ℚ) ≤ (1 : ℚ) * 10485760 * (2 : ℚ) ^ (-23 : Int); norm_num)
    have h54 : numerical32 ⟨0x3fa00000⟩ = 5 / 4 := by
      change (1 : ℚ) * 10485760 * (2 : ℚ) ^ (-23 : Int) = 5 / 4; norm_num
    have hSqrtHi : Real.sqrt (numerical32 ⟨0x3fa00000⟩ : ℝ) ≤ 115 / 100 := by
      rw [h54]; push_cast
      have hSq : (5 / 4 : ℝ) ≤ (115 / 100 : ℝ) ^ 2 := by norm_num
      have := Real.sqrt_le_sqrt hSq
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hUlp := ulp_mono Format.binary32 (Real.sqrt_nonneg _)
      (le_trans hSqrtHi (by norm_num : (115 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : Int)))
    rw [ulp_zpow] at hUlp
    norm_num [Format.targetExponent, Format.mantissaBits, Format.minExponent] at hUlp
    have hErr := hSE.2.2
    have hHiR : (numerical32 (Portable.sqrt ⟨0x3fa00000⟩) : ℝ) ≤ ((6 / 5 : ℚ) : ℝ) := by
      push_cast
      have h2 := le_trans hErr (div_le_div_of_nonneg_right hUlp (by norm_num))
      linarith [(abs_le.mp h2).2, show (2 : ℝ) ^ (-22 : Int) / 2 ≤ 1 / 100000 by norm_num]
    have hHiQ : numerical32 (Portable.sqrt ⟨0x3fa00000⟩) ≤ 6 / 5 := by exact_mod_cast hHiR
    linarith
  have hDenLo : (1 / 33 : ℚ) ≤ numerical64 (rmsDenom64 x hdPos eps) := by
    rw [hDenomEq, numerical_widen_exact _ hSqF]; exact hSqLo
  have hDenHi : numerical64 (rmsDenom64 x hdPos eps) ≤ 6 / 5 := by
    rw [hDenomEq, numerical_widen_exact _ hSqF]; exact hSqHi
  exact rmsNorm_from_denom_bounds hdPos eps x (rmsDenom64 x hdPos eps) rfl
    hDenom.1 hDenLo hDenHi hx hRatio

private theorem dot64Step_approx (acc : Binary64) (w : Weight32) (x : Binary32)
    (hAF : acc.Finite) (hAB : |numerical64 acc| ≤ 3000)
    (hWLe : |numerical32 w.value| ≤ 1) (hxF : x.Finite) (hxLe : |numerical32 x| ≤ 20) :
    (dot64Step acc w x).Finite ∧
      |numerical64 (dot64Step acc w x) -
        (numerical64 acc + numerical32 w.value * numerical32 x)| ≤ 1 / 50000000000 := by
  unfold dot64Step
  by_cases hM0 : w.value.magnitudeEq 0 = true
  · simp only [hM0, ↓reduceIte]
    have hW0z : numerical32 w.value = 0 := by
      rw [Binary32.magnitudeEq_exact, beq_iff_eq] at hM0
      have hZ : (0 : UInt32).toNat = 0 := rfl
      rw [numerical32_fieldUnits _ w.legal.1, hM0, hZ, fieldUnits_zero]; simp
    rw [hW0z, zero_mul, add_zero, sub_self, abs_zero]; exact ⟨hAF, by norm_num⟩
  · simp only [Bool.eq_false_iff.mpr hM0, Bool.false_eq_true, ↓reduceIte]
    have hWW := Conversion.widen_finite _ w.legal.1
    have hWX := Conversion.widen_finite _ hxF
    have hWWN := numerical_widen_exact _ w.legal.1
    have hWXN := numerical_widen_exact _ hxF
    have hProdMag : |numerical32 w.value| * |numerical32 x| ≤ 20 := by
      have hM := mul_le_mul hWLe hxLe (abs_nonneg _) (by norm_num); linarith
    have hMul := binary64_mul_finite_error _ _ hWW hWX (by
      rw [hWWN, hWXN, abs_mul]; linarith)
    set prod := (Conversion.widen w.value).mul (Conversion.widen x)
    have hMul2 : |numerical64 prod - numerical32 w.value * numerical32 x| ≤ 1 / 137438953472 := by
      have h2 := hMul.2; rwa [hWWN, hWXN] at h2
    have hProdB : |numerical64 prod| ≤ 25 := by
      have hT := abs_sub_abs_le_abs_sub (numerical64 prod) (numerical32 w.value * numerical32 x)
      rw [abs_mul] at hT; linarith
    have hAdd := binary64_add_finite_error acc prod hAF hMul.1 (by
      have hT := abs_add_le (numerical64 acc) (numerical64 prod); linarith)
    have hTri := abs_add_le
      (numerical64 (acc.add prod) - (numerical64 acc + numerical64 prod))
      (numerical64 prod - numerical32 w.value * numerical32 x)
    have hEq :
        (numerical64 (acc.add prod) - (numerical64 acc + numerical64 prod)) +
        (numerical64 prod - numerical32 w.value * numerical32 x) =
        numerical64 (acc.add prod) - (numerical64 acc + numerical32 w.value * numerical32 x) := by
      ring
    rw [hEq] at hTri
    exact ⟨hAdd.1, by linarith [hAdd.2, hMul2]⟩

private theorem dot64_bounded_of_le {d : Nat} (hdLe : d ≤ 128)
    (w : Vector Weight32 d) (x : Vector Binary32 d)
    (hWLe : ∀ j : Fin d, |numerical32 (w[j]).value| ≤ 1)
    (hxF : ∀ j : Fin d, (x[j]).Finite ∧ |numerical32 x[j]| ≤ 15) :
    (dot64 w x).Finite ∧ |numerical64 (dot64 w x)| ≤ 3000 := by
  have hFold : ∀ (items : List (Fin d)) (acc : Binary64),
      acc.Finite → |numerical64 acc| + (items.length : ℚ) * 20 ≤ 3000 →
      (items.foldl (fun a j => dot64Step a w[j] x[j]) acc).Finite ∧
      |numerical64 (items.foldl (fun a j => dot64Step a w[j] x[j]) acc)| ≤
        |numerical64 acc| + (items.length : ℚ) * 20 := by
    intro items; induction items with
    | nil => intro acc hF _; exact ⟨hF, by simp⟩
    | cons j rest ih =>
      intro acc hF hB
      rw [List.foldl_cons]
      have hAccB : |numerical64 acc| ≤ 3000 := by
        have hNN : (0 : ℚ) ≤ ((j :: rest).length : ℚ) * 20 := by positivity
        linarith
      have hSt := dot64Step_approx acc w[j] x[j] hF hAccB (hWLe j) (hxF j).1
        (by linarith [(hxF j).2])
      have hTerm : |numerical32 (w[j]).value * numerical32 x[j]| ≤ 15 := by
        rw [abs_mul]
        have hM := mul_le_mul (hWLe j) (hxF j).2 (abs_nonneg _) (by norm_num); linarith
      have hStepB : |numerical64 (dot64Step acc w[j] x[j])| ≤ |numerical64 acc| + 20 := by
        have hT := abs_sub_abs_le_abs_sub (numerical64 (dot64Step acc w[j] x[j]))
          (numerical64 acc + numerical32 (w[j]).value * numerical32 x[j])
        have hT2 := abs_add_le (numerical64 acc) (numerical32 (w[j]).value * numerical32 x[j])
        linarith [hSt.2]
      have hRec := ih _ hSt.1 (by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hB; linarith)
      exact ⟨hRec.1, by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith [hRec.2]⟩
  have h0 := hFold (List.finRange d) CompactTrunk.zero64 compactZero64_fin (by
    rw [List.length_finRange, compactZero64_num, abs_zero]
    have hdQ : (d : ℚ) ≤ 128 := by exact_mod_cast hdLe
    linarith)
  rw [List.length_finRange, compactZero64_num, abs_zero, zero_add] at h0
  have hdQ : (d : ℚ) ≤ 128 := by exact_mod_cast hdLe
  exact ⟨h0.1, by change |numerical64 (List.foldl _ _ _)| ≤ 3000; linarith [h0.2]⟩

private theorem rat_step_bounds {a b c r e : ℚ}
    (hE : |b - (a + c)| ≤ e) (hC : |c| ≤ r) (hC20 : |c| ≤ 20) :
    |b - a| ≤ r + e ∧ |b| ≤ |a| + (20 + e) := by
  have h1 := abs_add_le (b - (a + c)) c
  rw [show b - (a + c) + c = b - a by ring] at h1
  have h2 := abs_add_le (b - (a + c)) (a + c)
  rw [sub_add_cancel] at h2
  have h3 := abs_add_le a c
  exact ⟨by linarith, by linarith⟩

private theorem dot64_foldl_tail_diff {d : Nat} (hdPos : 0 < d)
    (w : Vector Weight32 d) (x : Vector Binary32 d) (offMax xMax ratio : ℚ)
    (hxMaxLe : xMax ≤ 20) (hOffLe : offMax ≤ 1)
    (hWOff : ∀ j : Fin d, j ≠ ⟨0, hdPos⟩ → |numerical32 (w[j]).value| ≤ offMax)
    (hxF : ∀ j : Fin d, (x[j]).Finite ∧ |numerical32 x[j]| ≤ xMax)
    (hDom : ∀ j : Fin d, j ≠ ⟨0, hdPos⟩ →
      |numerical32 (w[j]).value| * |numerical32 x[j]| ≤ ratio)
    (items : List (Fin d)) (acc : Binary64)
    (hNe : ∀ j ∈ items, j ≠ ⟨0, hdPos⟩)
    (hF : acc.Finite)
    (hB : |numerical64 acc| + (items.length : ℚ) * (20 + 1 / 50000000000) ≤ 3000) :
    (items.foldl (fun a j => dot64Step a w[j] x[j]) acc).Finite ∧
      |numerical64 (items.foldl (fun a j => dot64Step a w[j] x[j]) acc) - numerical64 acc| ≤
        (items.length : ℚ) * (ratio + 1 / 50000000000) := by
  induction items generalizing acc with
  | nil => exact ⟨hF, by simp⟩
  | cons j rest ih =>
    rw [List.foldl_cons]
    have hjNe := hNe j List.mem_cons_self
    have hLen : (j :: rest).length = rest.length + 1 := List.length_cons
    have hAccB : |numerical64 acc| ≤ 3000 := by
      have hNN : (0 : ℚ) ≤ ((j :: rest).length : ℚ) * (20 + 1 / 50000000000) := by positivity
      linarith
    have hSt := dot64Step_approx acc w[j] x[j] hF hAccB
      (le_trans (hWOff j hjNe) hOffLe) (hxF j).1 (le_trans (hxF j).2 hxMaxLe)
    have hTermLe : |numerical32 (w[j]).value * numerical32 x[j]| ≤ 20 := by
      rw [abs_mul]
      have hM := mul_le_mul (le_trans (hWOff j hjNe) hOffLe) (le_trans (hxF j).2 hxMaxLe)
        (abs_nonneg _) (by norm_num)
      linarith
    have hStepB := rat_step_bounds (r := ratio) hSt.2 (by rw [abs_mul]; exact hDom j hjNe) hTermLe
    have hStepDiff := hStepB.1
    have hStepAbs := hStepB.2
    have hRec := ih (dot64Step acc w[j] x[j])
      (fun k hk => hNe k (List.mem_cons_of_mem j hk)) hSt.1 (by
        rw [hLen, Nat.cast_add, Nat.cast_one] at hB; linarith)
    refine ⟨hRec.1, ?_⟩
    have hTri := abs_add_le
      (numerical64 (rest.foldl (fun a k => dot64Step a w[k] x[k]) (dot64Step acc w[j] x[j])) -
        numerical64 (dot64Step acc w[j] x[j]))
      (numerical64 (dot64Step acc w[j] x[j]) - numerical64 acc)
    rw [sub_add_sub_cancel] at hTri
    rw [hLen, Nat.cast_add, Nat.cast_one]; linarith [hRec.2]

private theorem dot64_diag_dom_row0 {d : Nat} (hdPos : 0 < d) (hdLe : d ≤ 128)
    (w : Vector Weight32 d) (x : Vector Binary32 d) (offMax xMax ratio : ℚ)
    (hxMaxLe : xMax ≤ 20) (hOffLe : offMax ≤ 1)
    (hW0 : |numerical32 (w.get ⟨0, hdPos⟩).value| = 1)
    (hWOff : ∀ j : Fin d, j ≠ ⟨0, hdPos⟩ → |numerical32 (w[j]).value| ≤ offMax)
    (hxF : ∀ j : Fin d, (x[j]).Finite ∧ |numerical32 x[j]| ≤ xMax)
    (hDom : ∀ j : Fin d, j ≠ ⟨0, hdPos⟩ →
      |numerical32 (w[j]).value| * |numerical32 x[j]| ≤ ratio) :
    (dot64 w x).Finite ∧
      |numerical32 (x.get ⟨0, hdPos⟩)| - ((d - 1 : Nat) : ℚ) * ratio - 1 / 1000000 ≤
        |numerical64 (dot64 w x)| ∧
      |numerical64 (dot64 w x)| ≤
        |numerical32 (x.get ⟨0, hdPos⟩)| + ((d - 1 : Nat) : ℚ) * ratio + 1 / 1000000 := by
  have hStep : ∀ (acc : Binary64) (j : Fin d), acc.Finite → |numerical64 acc| ≤ 3000 →
      (dot64Step acc w[j] x[j]).Finite ∧
      |numerical64 (dot64Step acc w[j] x[j]) -
        (numerical64 acc + numerical32 (w[j]).value * numerical32 x[j])| ≤ 1 / 50000000000 := by
    intro acc j hAF hAB
    have hWLe1 : |numerical32 (w[j]).value| ≤ 1 := by
      by_cases hj : j = ⟨0, hdPos⟩
      · rw [hj]; exact le_of_eq hW0
      · linarith [hWOff j hj]
    exact dot64Step_approx acc w[j] x[j] hAF hAB hWLe1 (hxF j).1 (by linarith [(hxF j).2])
  have hFinRange : List.finRange d = ⟨0, hdPos⟩ :: (List.finRange d).tail := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdPos) with ⟨m, rfl⟩
    rw [List.finRange_succ]; rfl
  have hTailLen : (List.finRange d).tail.length = d - 1 := by
    rw [List.length_tail, List.length_finRange]
  have hTailNo0 : ∀ j ∈ (List.finRange d).tail, j ≠ ⟨0, hdPos⟩ := by
    intro j hj
    have hNd := List.nodup_finRange d
    rw [hFinRange, List.nodup_cons] at hNd
    intro hEq; exact hNd.1 (hEq ▸ hj)
  let z0 : Fin d := ⟨0, hdPos⟩
  have hFirst := hStep CompactTrunk.zero64 z0 compactZero64_fin
    (by rw [compactZero64_num]; norm_num)
  rw [compactZero64_num, zero_add] at hFirst
  set acc0 := dot64Step CompactTrunk.zero64 w[z0] x[z0]
  have hAcc0B : |numerical64 acc0| ≤ 25 := by
    have hT := abs_sub_abs_le_abs_sub (numerical64 acc0)
      (numerical32 (w[z0]).value * numerical32 x[z0])
    rw [abs_mul, show |numerical32 (w[z0]).value| = 1 from hW0, one_mul] at hT
    linarith [hFirst.2, (hxF z0).2]
  unfold dot64
  rw [hFinRange, List.foldl_cons]
  have hTail := dot64_foldl_tail_diff hdPos w x offMax xMax ratio hxMaxLe hOffLe hWOff hxF hDom
    (List.finRange d).tail acc0 hTailNo0 hFirst.1 (by
      rw [hTailLen]
      have hdQ : ((d - 1 : Nat) : ℚ) ≤ 127 := by exact_mod_cast (by omega : d - 1 ≤ 127)
      linarith)
  rw [hTailLen] at hTail
  have hdQ : ((d - 1 : Nat) : ℚ) ≤ 127 := by exact_mod_cast (by omega : d - 1 ≤ 127)
  have hDiffTotal :
      |numerical64 ((List.finRange d).tail.foldl (fun a j => dot64Step a w[j] x[j]) acc0) -
      numerical32 (w[z0]).value * numerical32 x[z0]| ≤
      ((d - 1 : Nat) : ℚ) * ratio + 1 / 1000000 := by
    have hT := abs_add_le
      (numerical64 ((List.finRange d).tail.foldl (fun a j => dot64Step a w[j] x[j]) acc0) -
        numerical64 acc0)
      (numerical64 acc0 - numerical32 (w[z0]).value * numerical32 x[z0])
    rw [sub_add_sub_cancel] at hT
    nlinarith [hTail.2, hFirst.2]
  have hT1 := abs_sub_abs_le_abs_sub
    (numerical32 (w[z0]).value * numerical32 x[z0])
    (numerical64 ((List.finRange d).tail.foldl (fun a j => dot64Step a w[j] x[j]) acc0))
  have hT2 := abs_sub_abs_le_abs_sub
    (numerical64 ((List.finRange d).tail.foldl (fun a j => dot64Step a w[j] x[j]) acc0))
    (numerical32 (w[z0]).value * numerical32 x[z0])
  rw [abs_sub_comm] at hT1
  rw [abs_mul, show |numerical32 (w[z0]).value| = 1 from hW0, one_mul] at hT1 hT2
  refine ⟨hTail.1, ?_, ?_⟩
  · change |numerical32 x[z0]| - _ - _ ≤ _; linarith
  · change _ ≤ |numerical32 x[z0]| + _ + _; linarith

private theorem portableTanh_abs_ge_of_ge {x : Binary32} (hx : x.Finite) {c : ℚ}
    (hc0 : 0 ≤ c) (hGe : c ≤ |numerical32 x|) :
    c / (1 + c) - 1 / 1000000 ≤ |numerical32 (Portable.tanh x)| := by
  have hT := tanh_error x hx
  have hReal : (c : ℝ) / (1 + (c : ℝ)) ≤ |realTanh (numerical32 x : ℝ)| := by
    have hEq : |realTanh (numerical32 x : ℝ)| = realTanh |(numerical32 x : ℝ)| := by
      rcases le_or_gt (0 : ℝ) (numerical32 x : ℝ) with hNN | hNeg
      · rw [abs_of_nonneg hNN, abs_of_nonneg]
        have := realTanh_lower_ratio _ hNN
        linarith [div_nonneg hNN (by linarith : (0 : ℝ) ≤ 1 + (numerical32 x : ℝ))]
      · rw [abs_of_neg hNeg]
        have hL := realTanh_lower_ratio (-(numerical32 x : ℝ)) (by linarith)
        have hPos : 0 ≤ realTanh (-(numerical32 x : ℝ)) :=
          le_trans (div_nonneg (by linarith) (by linarith)) hL
        rw [realTanh_odd] at hPos
        rw [abs_of_nonpos (by linarith), realTanh_odd]
    rw [hEq]
    have hGeR : (c : ℝ) ≤ |(numerical32 x : ℝ)| := by exact_mod_cast hGe
    have hL := realTanh_lower_ratio |(numerical32 x : ℝ)| (abs_nonneg _)
    have hMono : (c : ℝ) / (1 + (c : ℝ)) ≤ |(numerical32 x : ℝ)| / (1 + |(numerical32 x : ℝ)|) := by
      have hc0R : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc0
      rw [div_le_div_iff₀ (by linarith) (by linarith [abs_nonneg (numerical32 x : ℝ)])]
      nlinarith
    linarith
  have hUlp : ulp Format.binary32 (realTanh (numerical32 x : ℝ)) ≤ (2 : ℝ) ^ (-23 : Int) := by
    rw [← ulp_abs]
    have hB : |realTanh (numerical32 x : ℝ)| ≤ 1 := by
      rw [abs_le]
      have hE : (0 : ℝ) < Real.exp (numerical32 x : ℝ) := Real.exp_pos _
      have hEN : (0 : ℝ) < Real.exp (-(numerical32 x : ℝ)) := Real.exp_pos _
      unfold realTanh; constructor
      · rw [le_div_iff₀ (by linarith)]; linarith
      · rw [div_le_iff₀ (by linarith)]; linarith
    have hz := ulp_zpow Format.binary32 0
    rw [zpow_zero] at hz
    exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) hB) (le_of_eq hz)
  have hTri := abs_sub_abs_le_abs_sub (realTanh (numerical32 x : ℝ))
    (numerical32 (Portable.tanh x) : ℝ)
  rw [abs_sub_comm] at hTri
  have hErrLe : |(numerical32 (Portable.tanh x) : ℝ) - realTanh (numerical32 x : ℝ)| ≤
      1 / 1000000 := by
    have h1 := hT.2.2.2.1
    have h2 : ((1 / 2 : ℝ) + (2 : ℝ) ^ (-14 : Int)) * (2 : ℝ) ^ (-23 : Int) ≤ 1 / 1000000 := by
      norm_num
    have hC : (0 : ℝ) ≤ 1 / 2 + (2 : ℝ) ^ (-14 : Int) := by positivity
    exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hUlp hC) h2)
  have hR : ((c / (1 + c) - 1 / 1000000 : ℚ) : ℝ) ≤ (|numerical32 (Portable.tanh x)| : ℝ) := by
    push_cast; linarith
  exact_mod_cast hR

private theorem initial_trunk_hidden_all_bounded (cfg : AgentConfig)
    (hAct : cfg.trunkCfg.activation = .tanh) (seed : UInt64)
    (x xN : Vector Binary32 cfg.trunkShape.inputDim)
    (hxNEq : rmsNorm x cfg.trunkShape.inputPos cfg.trunkCfg.rmsEps = xN)
    (hNorm : ∀ j : Fin cfg.trunkShape.inputDim, (xN[j]).Finite ∧ |numerical32 xN[j]| ≤ 15) :
    ∀ i : Fin cfg.trunkShape.hiddenDim,
      ((forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden[i]).Finite ∧
      |numerical32 (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden[i]| ≤
        1 := fun i => by
  have hEq : (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden[i] =
      Portable.tanh (Conversion.narrow
        ((dot64 (State.initial cfg seed).trunk.wIn[i] xN).add
          (Conversion.widen ((State.initial cfg seed).trunk.bHidden[i]).value))) := by
    unfold forwardWithCache; dsimp only
    change (Vector.ofFn _).get i = _
    rw [vec_get_ofFn, hAct, hxNEq]
    simp only [Activation.apply]
  have hBi0 : (State.initial cfg seed).trunk.bHidden[i] = CompactTrunk.zeroWeight := by
    have hEqB := (State.initial_trunkZeroBias cfg seed).1
    change (State.initial cfg seed).trunk.bHidden.get i = CompactTrunk.zeroWeight
    rw [hEqB, vec_get_replicate]
  have hPreFin : (Conversion.narrow ((dot64 (State.initial cfg seed).trunk.wIn[i] xN).add
      (Conversion.widen CompactTrunk.zeroWeight.value))).Finite := by
    have hInLe : cfg.trunkShape.inputDim ≤ 128 := cfg.rtuFeatureDimBound
    have hDotF := dot64_bounded_of_le hInLe
      (State.initial cfg seed).trunk.wIn[i] xN (fun j => by
        obtain ⟨w, hw⟩ := State.initial_trunk_wIn_entry cfg seed i j
        rw [hw]; split
        · rw [v2DiagTrunkWeight_abs]
        · linarith [v2OffDiagInWeight_abs w]) hNorm
    have hA := b64_add_zero_r (dot64 (State.initial cfg seed).trunk.wIn[i] xN)
      (Conversion.widen CompactTrunk.zeroWeight.value) hDotF.1
      widenZeroWeight_fin widenZeroWeight_num (by linarith [hDotF.2])
    exact narrow_finite_of_abs_lt _ hA.1 (by
      have hR : ((|numerical64 ((dot64 (State.initial cfg seed).trunk.wIn[i] xN).add
          (Conversion.widen CompactTrunk.zeroWeight.value))| : ℚ) : ℝ) ≤ ((3000 : ℚ) : ℝ) := by
        rw [hA.2]; exact_mod_cast hDotF.2
      push_cast at hR
      have hLim : (3000 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by norm_num
      linarith)
  rw [hEq, hBi0]
  exact ⟨tanh_finite _ hPreFin, abs_le.mpr (tanh_bounds _ hPreFin)⟩

private theorem narrow_error_of_abs_le_30 (x : Binary64) (hF : x.Finite)
    (hB : |numerical64 x| ≤ 30) :
    (Conversion.narrow x).Finite ∧
      |numerical32 (Conversion.narrow x) - numerical64 x| ≤ 1 / 500000 := by
  have hNF : (Conversion.narrow x).Finite :=
    narrow_finite_of_abs_lt x hF (by
      have hR : ((|numerical64 x| : ℚ) : ℝ) ≤ ((30 : ℚ) : ℝ) := by exact_mod_cast hB
      push_cast at hR
      have hLim : (30 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by norm_num
      linarith)
  have hNR := narrow_roundNearestEven x hF hNF
  have hUlp := ulp_mono Format.binary32 (abs_nonneg _)
    (show |(numerical64 x : ℝ)| ≤ (2 : ℝ) ^ (5 : Int) by
      have hR : ((|numerical64 x| : ℚ) : ℝ) ≤ ((30 : ℚ) : ℝ) := by exact_mod_cast hB
      push_cast at hR; norm_num; linarith)
  rw [ulp_abs, ulp_zpow] at hUlp
  norm_num [Format.targetExponent, Format.mantissaBits, Format.minExponent] at hUlp
  have hErrR : |((numerical32 (Conversion.narrow x) : ℚ) : ℝ) - (numerical64 x : ℝ)| ≤
      1 / 500000 := by
    rw [hNR]; linarith [roundNearestEven_half_ulp Format.binary32 (numerical64 x : ℝ)]
  exact ⟨hNF, (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hErrR)⟩

private theorem initial_trunk_hidden0_lower (cfg : AgentConfig)
    (hAct : cfg.trunkCfg.activation = .tanh) (seed : UInt64)
    (x xN : Vector Binary32 cfg.trunkShape.inputDim)
    (hxNEq : rmsNorm x cfg.trunkShape.inputPos cfg.trunkCfg.rmsEps = xN)
    (hNorm : (∀ j : Fin cfg.trunkShape.inputDim, (xN[j]).Finite ∧ |numerical32 xN[j]| ≤ 15) ∧
      (1 / 40 : ℚ) ≤ |numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩)| ∧
      (∀ j : Fin cfg.trunkShape.inputDim,
        |numerical32 xN[j]| ≤
          (38 / 10 : ℚ) * |numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩)|)) :
    (1 / 82 : ℚ) ≤
      |numerical32 ((forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden.get
        ⟨0, cfg.trunkShape.hiddenPos⟩)| := by
  let in0 : Fin cfg.trunkShape.inputDim := ⟨0, cfg.trunkShape.inputPos⟩
  let hid0 : Fin cfg.trunkShape.hiddenDim := ⟨0, cfg.trunkShape.hiddenPos⟩
  have hWIn0 : |numerical32 (((State.initial cfg seed).trunk.wIn[hid0]).get in0).value| = 1 := by
    obtain ⟨w, hw⟩ := State.initial_trunk_wIn_entry cfg seed hid0 in0
    change |numerical32 (((State.initial cfg seed).trunk.wIn[hid0])[in0]).value| = 1
    have hEqV : (hid0.val == in0.val) = true := rfl
    rw [hw, hEqV]; simp only [↓reduceIte]; exact v2DiagTrunkWeight_abs w
  have hWInOff : ∀ j : Fin cfg.trunkShape.inputDim, j ≠ in0 →
      |numerical32 (((State.initial cfg seed).trunk.wIn[hid0])[j]).value| ≤ 1 / 1024 :=
    fun j hNe => by
      obtain ⟨w, hw⟩ := State.initial_trunk_wIn_entry cfg seed hid0 j
      have hNeV : (hid0.val == j.val) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hNe (Fin.ext h.symm))
      rw [hw]; simp only [hNeV, Bool.false_eq_true, ↓reduceIte]; exact v2OffDiagInWeight_abs w
  have hInLe : cfg.trunkShape.inputDim ≤ 128 := cfg.rtuFeatureDimBound
  have hDotIn := dot64_diag_dom_row0 cfg.trunkShape.inputPos hInLe
    (State.initial cfg seed).trunk.wIn[hid0] xN (1 / 1024) 15
    ((1 / 1024 : ℚ) * ((38 / 10 : ℚ) * |numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩)|))
    (by norm_num) (by norm_num) hWIn0 hWInOff hNorm.1 (fun j hNe =>
      mul_le_mul (hWInOff j hNe) (hNorm.2.2 j) (abs_nonneg _) (by norm_num))
  have hB0 : (State.initial cfg seed).trunk.bHidden[hid0] = CompactTrunk.zeroWeight := by
    have hEq := (State.initial_trunkZeroBias cfg seed).1
    change ((State.initial cfg seed).trunk.bHidden.get hid0) = CompactTrunk.zeroWeight
    rw [hEq, vec_get_replicate]
  have hdQ : ((cfg.trunkShape.inputDim - 1 : Nat) : ℚ) ≤ 127 := by
    exact_mod_cast (by omega : cfg.trunkShape.inputDim - 1 ≤ 127)
  have hx0Le : |numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩)| ≤ 15 := (hNorm.1 in0).2
  have hx0Ge : (1 / 40 : ℚ) ≤ |numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩)| := hNorm.2.1
  have hDotHi : |numerical64 (dot64 (State.initial cfg seed).trunk.wIn[hid0] xN)| ≤ 30 := by
    have hR : ((cfg.trunkShape.inputDim - 1 : Nat) : ℚ) *
        ((1 / 1024 : ℚ) * ((38 / 10 : ℚ) * |numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩)|)) ≤
        127 * ((1 / 1024 : ℚ) * ((38 / 10 : ℚ) * 15)) :=
      mul_le_mul hdQ (by linarith [abs_nonneg (numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩))])
        (by positivity) (by norm_num)
    linarith [hDotIn.2.2]
  have hDotLo :
      (1 / 78 : ℚ) ≤ |numerical64 (dot64 (State.initial cfg seed).trunk.wIn[hid0] xN)| := by
    have hR : ((cfg.trunkShape.inputDim - 1 : Nat) : ℚ) *
        ((1 / 1024 : ℚ) * ((38 / 10 : ℚ) * |numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩)|)) ≤
        127 * ((1 / 1024 : ℚ) * ((38 / 10 : ℚ) *
          |numerical32 (xN.get ⟨0, cfg.trunkShape.inputPos⟩)|)) :=
      mul_le_mul_of_nonneg_right hdQ (by positivity)
    linarith [hDotIn.2.1]
  have hAdd := b64_add_zero_r (dot64 (State.initial cfg seed).trunk.wIn[hid0] xN)
    (Conversion.widen CompactTrunk.zeroWeight.value) hDotIn.1
    widenZeroWeight_fin widenZeroWeight_num (by linarith)
  have hN := narrow_error_of_abs_le_30 _ hAdd.1 (by rw [hAdd.2]; exact hDotHi)
  have hS64Lo : (1 / 78 : ℚ) ≤ |numerical64 ((dot64 (State.initial cfg seed).trunk.wIn[hid0] xN).add
      (Conversion.widen CompactTrunk.zeroWeight.value))| := by
    rw [hAdd.2]; exact hDotLo
  have hPreLo : (1 / 80 : ℚ) ≤ |numerical32 (Conversion.narrow
      ((dot64 (State.initial cfg seed).trunk.wIn[hid0] xN).add
        (Conversion.widen CompactTrunk.zeroWeight.value)))| := by
    have hT := abs_sub_abs_le_abs_sub
      (numerical64 ((dot64 (State.initial cfg seed).trunk.wIn[hid0] xN).add
        (Conversion.widen CompactTrunk.zeroWeight.value)))
      (numerical32 (Conversion.narrow ((dot64 (State.initial cfg seed).trunk.wIn[hid0] xN).add
        (Conversion.widen CompactTrunk.zeroWeight.value))))
    rw [abs_sub_comm] at hT
    linarith [hN.2]
  have hEq : (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden.get hid0 =
      Portable.tanh (Conversion.narrow ((dot64 (State.initial cfg seed).trunk.wIn[hid0] xN).add
        (Conversion.widen CompactTrunk.zeroWeight.value))) := by
    unfold forwardWithCache; dsimp only
    rw [vec_get_ofFn, hAct, hxNEq, hB0]
    simp only [Activation.apply]
  rw [hEq]
  have hT := portableTanh_abs_ge_of_ge hN.1 (by norm_num) hPreLo
  linarith

private theorem initial_trunk_output0_lower (cfg : AgentConfig) (seed : UInt64)
    (x : Vector Binary32 cfg.trunkShape.inputDim)
    (hidden : Vector Binary32 cfg.trunkShape.hiddenDim)
    (hHidEq : (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).hidden = hidden)
    (hHid0 : (1 / 82 : ℚ) ≤ |numerical32 (hidden.get ⟨0, cfg.trunkShape.hiddenPos⟩)|)
    (hHidB : ∀ i : Fin cfg.trunkShape.hiddenDim, (hidden[i]).Finite ∧ |numerical32 hidden[i]| ≤ 1) :
    ((forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).output.get
      ⟨0, cfg.trunkShape.outputPos⟩).Finite ∧
      (1 / 250 : ℚ) ≤
        |numerical32 ((forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).output.get
          ⟨0, cfg.trunkShape.outputPos⟩)| := by
  let hid0 : Fin cfg.trunkShape.hiddenDim := ⟨0, cfg.trunkShape.hiddenPos⟩
  let out0 : Fin cfg.trunkShape.outputDim := ⟨0, cfg.trunkShape.outputPos⟩
  have hWOut0 : |numerical32 (((State.initial cfg seed).trunk.wOut[out0]).get hid0).value| = 1 := by
    obtain ⟨w, hw⟩ := State.initial_trunk_wOut_entry cfg seed out0 hid0
    change |numerical32 (((State.initial cfg seed).trunk.wOut[out0])[hid0]).value| = 1
    have hEqV : (out0.val == hid0.val) = true := rfl
    rw [hw, hEqV]; simp only [↓reduceIte]; exact v2DiagTrunkWeight_abs w
  have hWOutOff : ∀ i : Fin cfg.trunkShape.hiddenDim, i ≠ hid0 →
      |numerical32 (((State.initial cfg seed).trunk.wOut[out0])[i]).value| ≤ 1 / 8192 :=
    fun i hNe => by
      obtain ⟨w, hw⟩ := State.initial_trunk_wOut_entry cfg seed out0 i
      have hNeV : (out0.val == i.val) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hNe (Fin.ext h.symm))
      rw [hw]; simp only [hNeV, Bool.false_eq_true, ↓reduceIte]; exact v2OffDiagOutWeight_abs w
  have hHidLe64 : cfg.trunkShape.hiddenDim ≤ 64 := by
    have h := cfg.trunkHiddenBound
    have hMax : maxTrunkHidden = 64 := rfl
    change cfg.trunkShape.hiddenDim ≤ maxTrunkHidden at h
    omega
  have hDotOut := dot64_diag_dom_row0 cfg.trunkShape.hiddenPos (Nat.le_trans hHidLe64 (by decide))
    (State.initial cfg seed).trunk.wOut[out0] hidden (1 / 8192) 1 (1 / 8192)
    (by norm_num) (by norm_num) hWOut0 hWOutOff hHidB (fun i hNe => by
      have hM := mul_le_mul (hWOutOff i hNe) (hHidB i).2 (abs_nonneg _) (by norm_num)
      linarith)
  have hEq : (forwardWithCache cfg.trunkCfg (State.initial cfg seed).trunk x).output.get out0 =
      Conversion.narrow ((dot64 (State.initial cfg seed).trunk.wOut[out0] hidden).add
        (Conversion.widen ((State.initial cfg seed).trunk.bOut[out0]).value)) := by
    unfold forwardWithCache; dsimp only
    rw [vec_get_ofFn]
    have hHE : (Vector.ofFn fun i : Fin cfg.trunkShape.hiddenDim =>
        cfg.trunkCfg.activation.apply (Conversion.narrow
          ((dot64 (State.initial cfg seed).trunk.wIn[i]
            (rmsNorm x cfg.trunkShape.inputPos cfg.trunkCfg.rmsEps)).add
          (Conversion.widen ((State.initial cfg seed).trunk.bHidden[i]).value)))) = hidden := hHidEq
    rw [hHE]
  rw [hEq]
  have hB0 : (State.initial cfg seed).trunk.bOut[out0] = CompactTrunk.zeroWeight := by
    have hEqB := (State.initial_trunkZeroBias cfg seed).2.1
    change (State.initial cfg seed).trunk.bOut.get out0 = CompactTrunk.zeroWeight
    rw [hEqB, vec_get_replicate]
  rw [hB0]
  have hdQ : ((cfg.trunkShape.hiddenDim - 1 : Nat) : ℚ) ≤ 63 := by
    exact_mod_cast (by omega : cfg.trunkShape.hiddenDim - 1 ≤ 63)
  have h1 : ((cfg.trunkShape.hiddenDim - 1 : Nat) : ℚ) * (1 / 8192) ≤ 63 / 8192 := by linarith
  have hLo64 :
      (1 / 240 : ℚ) ≤ |numerical64 (dot64 (State.initial cfg seed).trunk.wOut[out0] hidden)| := by
    linarith [hDotOut.2.1]
  have hHi64 : |numerical64 (dot64 (State.initial cfg seed).trunk.wOut[out0] hidden)| ≤ 2 := by
    have hH0 : |numerical32 (hidden.get ⟨0, cfg.trunkShape.hiddenPos⟩)| ≤ 1 := (hHidB hid0).2
    linarith [hDotOut.2.2]
  have hAdd := b64_add_zero_r (dot64 (State.initial cfg seed).trunk.wOut[out0] hidden)
    (Conversion.widen CompactTrunk.zeroWeight.value) hDotOut.1
    widenZeroWeight_fin widenZeroWeight_num (by linarith)
  have hN := narrow_error_of_abs_le _ hAdd.1 (by rw [hAdd.2]; linarith)
  have hAddLo : (1 / 240 : ℚ) ≤
      |numerical64 ((dot64 (State.initial cfg seed).trunk.wOut[out0] hidden).add
        (Conversion.widen CompactTrunk.zeroWeight.value))| := by
    rw [hAdd.2]; exact hLo64
  have hT := abs_sub_abs_le_abs_sub
    (numerical64 ((dot64 (State.initial cfg seed).trunk.wOut[out0] hidden).add
      (Conversion.widen CompactTrunk.zeroWeight.value)))
    (numerical32 (Conversion.narrow ((dot64 (State.initial cfg seed).trunk.wOut[out0] hidden).add
      (Conversion.widen CompactTrunk.zeroWeight.value))))
  rw [abs_sub_comm] at hT
  exact ⟨hN.1, by linarith [hN.2]⟩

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
  let x : Vector Binary32 cfg.trunkShape.inputDim := (encodeAndRtuCosted cfg s0 obsTok).val.1
  have hNorm := rmsNorm_singleToken_bounds cfg.trunkShape.inputPos cfg.rtuFeatureDimBound
    cfg.trunkCfg.rmsEps x hRtu.1 hRtu.2
  have hHid0 := initial_trunk_hidden0_lower cfg hAct seed x _ rfl hNorm
  have hHidB := initial_trunk_hidden_all_bounded cfg hAct seed x _ rfl hNorm.1
  have hOut0 := initial_trunk_output0_lower cfg seed x _ rfl hHid0 hHidB
  have hZ0Eq :
      ((encodeAndForwardCosted cfg s0 obsTok).val.zLatent.get ⟨0, cfg.latentDimPos⟩).value =
      Portable.tanh ((forwardWithCache cfg.trunkCfg s0.trunk x).output.get
        ⟨0, cfg.trunkShape.outputPos⟩) := by
    rw [encodeAndForward_zLatent_get cfg s0 obsTok ⟨0, cfg.latentDimPos⟩]
    have hTF := tanh_finite _ hOut0.1
    have hTB := tanh_bounds _ hOut0.1
    have hLoF : unitSigned.lower.Finite := by decide
    have hHiF : unitSigned.upper.Finite := by decide
    have hLoV : numerical32 unitSigned.lower = -1 := by
      change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num
    have hHiV : numerical32 unitSigned.upper = 1 := binary32_one_numerical
    have hCont : unitSigned.Contains
        (Portable.tanh ((forwardWithCache cfg.trunkCfg s0.trunk x).output.get
          ⟨0, cfg.trunkShape.outputPos⟩)) :=
      ⟨hTF, (numerical32_order _ _ hLoF hTF).mp (by linarith [hTB.1]),
        (numerical32_order _ _ hTF hHiF).mp (by linarith [hTB.2])⟩
    exact unitSigned.saturate_identity _ hCont
  have hZ0Ge : (1 / 256 : ℚ) ≤
      |numerical32
        ((encodeAndForwardCosted cfg s0 obsTok).val.zLatent.get ⟨0, cfg.latentDimPos⟩).value| := by
    rw [hZ0Eq]
    have hT := portableTanh_abs_ge_of_ge hOut0.1 (by norm_num) hOut0.2
    linarith
  have hEmpty := encodeAndForward_zeroLatent_of_emptyObs cfg hAct s0
    (State.initial_rtuZeroHidden cfg seed) (State.initial_trunkZeroBias cfg seed)
    (emptyObs maxTokens maxScalars) rfl
  refine ⟨hZ0Ge, fun hEq => ?_⟩
  have h0 := congrArg (fun v : LatentVec cfg.latentDim => (v.get ⟨0, cfg.latentDimPos⟩).value) hEq
  rw [hEmpty.1] at h0
  have hRep : ((Vector.replicate cfg.latentDim zeroLatent).get ⟨0, cfg.latentDimPos⟩).value =
      Binary32.zero := by
    change ((Vector.replicate cfg.latentDim zeroLatent)[0]'cfg.latentDimPos).value = _
    rw [Vector.getElem_replicate cfg.latentDimPos]; rfl
  rw [hRep] at h0
  rw [h0, binary32_zero_numerical, abs_zero] at hZ0Ge
  norm_num at hZ0Ge

private theorem op32_finite_and_val_of_dyadic
    (opM : UnpackedFloat → UnpackedFloat → UnpackedFloat)
    (left right res : Binary32) (hl : left.Finite) (hr : right.Finite) (exactVal : ℚ)
    (hBound : |exactVal| ≤ 64)
    (hOp : ModelNormalized Format.binary32 (opM (decoded32 left) (decoded32 right)) ∧
      |unpackedValue (opM (decoded32 left) (decoded32 right)) - exactVal| ≤ 1)
    (hDecEq : decoded32 res = unpack Format.binary32 (pack Format.binary32
      (opM (Float32.Model.ofBits left.bits).unpack (Float32.Model.ofBits right.bits).unpack))) :
    res.Finite ∧ numerical32 res = unpackedValue (opM (decoded32 left) (decoded32 right)) := by
  have hFits : ModelFits Format.binary32 (opM (decoded32 left) (decoded32 right)) :=
    model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hOp.1) 7 (by decide)
      (by have hT := abs_add_le (unpackedValue (opM (decoded32 left) (decoded32 right)) - exactVal)
            exactVal; rw [sub_add_cancel] at hT; norm_num; linarith [hOp.2])
  have hDec : unpack Format.binary32 (pack Format.binary32
      (opM (Float32.Model.ofBits left.bits).unpack (Float32.Model.ofBits right.bits).unpack)) =
      opM (decoded32 left) (decoded32 right) := by
    rw [model_ofBits32_decoded left hl, model_ofBits32_decoded right hr]
    exact model_unpack_pack_normalized _ _ hOp.1 hFits
  have hEq : decoded32 res = opM (decoded32 left) (decoded32 right) := hDecEq.trans hDec
  exact ⟨(model_decoded32_finite res).mp (by rw [hEq]; exact model_normalized_finite _ _ hOp.1),
    by unfold numerical32; rw [hEq]⟩

private theorem b32_decoded_norm (x : Binary32) (hx : x.Finite) :
    ModelNormalized Format.binary32 (decoded32 x) :=
  (model_unpack_format Format.binary32 (by decide) x.bits.toBitVec
    ((model_decoded32_finite x).mpr hx)).1

private theorem b32_mul_finite_of_abs_le (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x * numerical32 y| ≤ 64) : (x.mul y).Finite := by
  have hOp := model_mul_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) 6
    (by norm_num [numerical32] at hB ⊢; exact hB)
  exact (op32_finite_and_val_of_dyadic (UnpackedFloat.mul Format.binary32) x y (x.mul y) hx hy _ hB
    ⟨hOp.1, le_trans hOp.2 (by norm_num [Format.mantissaBits, Format.minExponent])⟩ rfl).1

private theorem b32_add_finite_of_abs_le (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x + numerical32 y| ≤ 64) : (x.add y).Finite := by
  have hOp := model_add_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) 6
    (by norm_num [numerical32] at hB ⊢; exact hB)
  exact (op32_finite_and_val_of_dyadic (UnpackedFloat.add Format.binary32) x y (x.add y) hx hy _ hB
    ⟨hOp.1, le_trans hOp.2 (by norm_num [Format.mantissaBits, Format.minExponent])⟩ rfl).1

private theorem b32_div_finite_error_small (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hyNe : numerical32 y ≠ 0) (hB : |numerical32 x / numerical32 y| ≤ 2) :
    (x.div y).Finite ∧
      |numerical32 (x.div y) - numerical32 x / numerical32 y| ≤ 1 / 1048576 := by
  have hOp := model_div_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) hyNe 1
    (by norm_num [numerical32] at hB ⊢; exact hB)
  have hR : 2 * (2 : ℚ) ^ (max ((1 : Int) + 1 - Format.binary32.mantissaBits)
      Format.binary32.minExponent) = 1 / 2097152 := by
    norm_num [Format.mantissaBits, Format.minExponent]
  have hErr : |unpackedValue (UnpackedFloat.div Format.binary32 (decoded32 x) (decoded32 y)) -
      numerical32 x / numerical32 y| ≤ 1 / 2097152 := by
    simpa only [numerical32, hR] using hOp.2
  have hRes := op32_finite_and_val_of_dyadic (UnpackedFloat.div Format.binary32) x y (x.div y)
    hx hy (numerical32 x / numerical32 y) (by linarith) ⟨hOp.1, by linarith [hErr]⟩ rfl
  exact ⟨hRes.1, by rw [hRes.2]; linarith [hErr]⟩

private theorem b32_mul_abs_ge_exact (x y cPos cNeg : Binary32)
    (hx : x.Finite) (hy : y.Finite) (hF : (x.mul y).Finite)
    (hcP : cPos.Finite) (hcN : cNeg.Finite)
    (hNeg : numerical32 cNeg = -numerical32 cPos)
    (hGe : numerical32 cPos ≤ |numerical32 x * numerical32 y|) :
    numerical32 cPos ≤ |numerical32 (x.mul y)| := by
  have hR := binary32_mul_roundNearestEven x y hx hy hF
  by_cases hSign : 0 ≤ numerical32 x * numerical32 y
  · rw [abs_of_nonneg hSign] at hGe
    have hM := roundNearestEven_mono Format.binary32
      (show (numerical32 cPos : ℝ) ≤ (numerical32 x : ℝ) * (numerical32 y : ℝ) by
        exact_mod_cast hGe)
    rw [roundNearestEven_exact32 cPos hcP, ← hR] at hM
    have hQ : numerical32 cPos ≤ numerical32 (x.mul y) := by exact_mod_cast hM
    exact le_trans hQ (le_abs_self _)
  · rw [abs_of_neg (lt_of_not_ge hSign)] at hGe
    have hLe : numerical32 x * numerical32 y ≤ numerical32 cNeg := by linarith
    have hM := roundNearestEven_mono Format.binary32
      (show (numerical32 x : ℝ) * (numerical32 y : ℝ) ≤ (numerical32 cNeg : ℝ) by
        exact_mod_cast hLe)
    rw [roundNearestEven_exact32 cNeg hcN, ← hR] at hM
    have hQ : numerical32 (x.mul y) ≤ numerical32 cNeg := by exact_mod_cast hM
    have hNegAbs := neg_le_abs (numerical32 (x.mul y))
    linarith

private theorem b32_mul_abs_le_exact (x y cPos cNeg : Binary32)
    (hx : x.Finite) (hy : y.Finite) (hF : (x.mul y).Finite)
    (hcP : cPos.Finite) (hcN : cNeg.Finite)
    (hNeg : numerical32 cNeg = -numerical32 cPos)
    (hLe : |numerical32 x * numerical32 y| ≤ numerical32 cPos) :
    |numerical32 (x.mul y)| ≤ numerical32 cPos := by
  have hR := binary32_mul_roundNearestEven x y hx hy hF
  have hB := abs_le.mp hLe
  have hLo := roundNearestEven_mono Format.binary32
    (show (numerical32 cNeg : ℝ) ≤ (numerical32 x : ℝ) * (numerical32 y : ℝ) by
      rw [hNeg]; exact_mod_cast hB.1)
  have hHi := roundNearestEven_mono Format.binary32
    (show (numerical32 x : ℝ) * (numerical32 y : ℝ) ≤ (numerical32 cPos : ℝ) by
      exact_mod_cast hB.2)
  rw [roundNearestEven_exact32 cNeg hcN, ← hR] at hLo
  rw [roundNearestEven_exact32 cPos hcP, ← hR] at hHi
  have hLoQ : -numerical32 cPos ≤ numerical32 (x.mul y) := by
    rw [← hNeg]; exact_mod_cast hLo
  have hHiQ : numerical32 (x.mul y) ≤ numerical32 cPos := by exact_mod_cast hHi
  exact abs_le.mpr ⟨hLoQ, hHiQ⟩

private theorem ulp_binary32_le_of_normal {x : ℝ} (hLo : (2 : ℝ) ^ (-126 : Int) ≤ x) :
    ulp Format.binary32 x ≤ (2 : ℝ) ^ (-23 : Int) * x := by
  have hxPos : 0 < x := lt_of_lt_of_le (zpow_pos (by norm_num) _) hLo
  have hBGe : (-126 : Int) ≤ binade x := by
    simpa only [binade_zpow] using binade_mono (zpow_pos (by norm_num) (-126 : Int)) hLo
  have hCexp : cexp Format.binary32 x = binade x - 23 := by
    simp only [cexp, ne_of_gt hxPos, ↓reduceIte, Format.targetExponent,
      Format.mantissaBits, Format.minExponent]
    omega
  rw [ulp, hCexp, show binade x - 23 = (-23 : Int) + binade x by omega,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hSpec := (binade_spec x (ne_of_gt hxPos)).1
  rw [abs_of_pos hxPos] at hSpec
  exact mul_le_mul_of_nonneg_left hSpec (le_of_lt (zpow_pos (by norm_num) _))

set_option maxRecDepth 8192 in
private theorem defaultAlpha_range_bounds (b : Bounded32 defaultControlConfig.betaRange) :
    (Portable.exp b.value).Finite ∧
      (1 / 2 ^ 39 : ℚ) ≤ numerical32 (Portable.exp b.value) ∧
      numerical32 (Portable.exp b.value) ≤ 1 / 8 := by
  have hLo : numerical32 defaultControlConfig.betaRange.lower ≤ numerical32 b.value :=
    (numerical32_order _ _ defaultControlConfig.betaRange.lowerFinite b.legal.1).mpr b.legal.2.1
  have hHi : numerical32 b.value ≤ numerical32 defaultControlConfig.betaRange.upper :=
    (numerical32_order _ _ b.legal.1 defaultControlConfig.betaRange.upperFinite).mpr b.legal.2.2
  have hLoK : (⟨0xc1c00000⟩ : Binary32).key ≤ defaultControlConfig.betaRange.lower.key := by decide
  have hHiK : defaultControlConfig.betaRange.upper.key ≤ (⟨0xc0100000⟩ : Binary32).key := by decide
  have hLoV : (-24 : ℚ) ≤ numerical32 b.value := by
    have h1 := (numerical32_order ⟨0xc1c00000⟩ defaultControlConfig.betaRange.lower
      (by decide) defaultControlConfig.betaRange.lowerFinite).mpr hLoK
    have h2 : numerical32 ⟨0xc1c00000⟩ = -24 := by
      change (-1 : ℚ) * 12582912 * (2 : ℚ) ^ (-19 : Int) = -24; norm_num
    linarith
  have hHiV : numerical32 b.value ≤ -9 / 4 := by
    have h1 := (numerical32_order defaultControlConfig.betaRange.upper ⟨0xc0100000⟩
      defaultControlConfig.betaRange.upperFinite (by decide)).mpr hHiK
    have h2 : numerical32 ⟨0xc0100000⟩ = -9 / 4 := by
      change (-1 : ℚ) * 9437184 * (2 : ℚ) ^ (-22 : Int) = -9 / 4; norm_num
    linarith
  have hExp := exp_admitted_error b.value b.legal.1 (by linarith)
  have hRealLo : (1 / 2 ^ 39 : ℝ) + (2 : ℝ) ^ (-40 : Int) ≤ Real.exp (numerical32 b.value : ℝ) := by
    have hE1 : Real.exp (-24 : ℝ) ≤ Real.exp (numerical32 b.value : ℝ) :=
      Real.exp_le_exp.mpr (by exact_mod_cast hLoV)
    have hE2 : (1 / 2 ^ 39 : ℝ) + (2 : ℝ) ^ (-40 : Int) ≤ Real.exp (-24 : ℝ) := by
      have hUp : Real.exp (1 : ℝ) ≤ 3 := by
        have h18 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
          have h1 : 1 - (1 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
            linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
          have hE : Real.exp (1 / 8 : ℝ) * Real.exp (-(1 / 8 : ℝ)) = 1 := by
            rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos (1 / 8 : ℝ)]
        have hEq : Real.exp (1 : ℝ) = (Real.exp (1 / 8 : ℝ)) ^ 8 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hEq]
        have hP := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h18 8
        linarith [show (8 / 7 : ℝ) ^ 8 ≤ 3 by norm_num]
      have h24 : Real.exp (24 : ℝ) ≤ (3 : ℝ) ^ 24 := by
        have hEq : Real.exp (24 : ℝ) = (Real.exp (1 : ℝ)) ^ 24 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hEq]; exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hUp 24
      rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
      have hNum : ((1 / 2 ^ 39 : ℝ) + (2 : ℝ) ^ (-40 : Int)) * (3 : ℝ) ^ 24 ≤ 1 := by norm_num
      nlinarith
    linarith
  have hRealHi : Real.exp (numerical32 b.value : ℝ) ≤ 10 / 82 := by
    have hHiR0 : (numerical32 b.value : ℝ) ≤ -9 / 4 := by
      have h : (numerical32 b.value : ℝ) ≤ ((-9 / 4 : ℚ) : ℝ) := by exact_mod_cast hHiV
      push_cast at h; exact h
    have hE1 : Real.exp (numerical32 b.value : ℝ) ≤ Real.exp (-9 / 4 : ℝ) :=
      Real.exp_le_exp.mpr hHiR0
    have hE2 : Real.exp (-9 / 4 : ℝ) ≤ 10 / 82 := by
      have h18 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
      have h6 : (202 / 100 : ℝ) ≤ Real.exp (3 / 4 : ℝ) := by
        have hEq : Real.exp (3 / 4 : ℝ) = (Real.exp (1 / 8 : ℝ)) ^ 6 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hEq]
        have hP := pow_le_pow_left₀ (by norm_num) h18 6
        linarith [show (202 / 100 : ℝ) ≤ (9 / 8 : ℝ) ^ 6 by norm_num]
      have h94 : (82 / 10 : ℝ) ≤ Real.exp (9 / 4 : ℝ) := by
        have hEq : Real.exp (9 / 4 : ℝ) = (Real.exp (3 / 4 : ℝ)) ^ 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hEq]
        have hP := pow_le_pow_left₀ (by norm_num) h6 3
        linarith [show (82 / 10 : ℝ) ≤ (202 / 100 : ℝ) ^ 3 by norm_num]
      rw [show (-9 / 4 : ℝ) = -(9 / 4 : ℝ) by ring, Real.exp_neg, inv_eq_one_div,
        div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith
  have hUlpLe : ulp Format.binary32 (Real.exp (numerical32 b.value : ℝ)) ≤
      (2 : ℝ) ^ (-23 : Int) * Real.exp (numerical32 b.value : ℝ) :=
    ulp_binary32_le_of_normal (le_trans (by norm_num) hRealLo)
  have hErr := hExp.2.1
  have hSmall : ((1 / 2 : ℝ) + (2 : ℝ) ^ (-15 : Int)) *
      ulp Format.binary32 (Real.exp (numerical32 b.value : ℝ)) ≤
      (1 / 1000000 : ℝ) * Real.exp (numerical32 b.value : ℝ) := by
    have hM := mul_le_mul_of_nonneg_left hUlpLe
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) + (2 : ℝ) ^ (-15 : Int))
    calc _ ≤ ((1 / 2 : ℝ) + (2 : ℝ) ^ (-15 : Int)) *
          ((2 : ℝ) ^ (-23 : Int) * Real.exp (numerical32 b.value : ℝ)) := hM
      _ = (((1 / 2 : ℝ) + (2 : ℝ) ^ (-15 : Int)) * (2 : ℝ) ^ (-23 : Int)) *
          Real.exp (numerical32 b.value : ℝ) := by ring
      _ ≤ (1 / 1000000 : ℝ) * Real.exp (numerical32 b.value : ℝ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt (Real.exp_pos _))
  have hLoR : ((1 / 2 ^ 39 : ℚ) : ℝ) ≤ (numerical32 (Portable.exp b.value) : ℝ) := by
    push_cast
    have h1 := (abs_le.mp hErr).1
    have hStep : (1 / 2 ^ 39 : ℝ) ≤
        (1 - 1 / 1000000 : ℝ) * ((1 / 2 ^ 39 : ℝ) + (2 : ℝ) ^ (-40 : Int)) := by norm_num
    linarith
  have hHiR : (numerical32 (Portable.exp b.value) : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) := by
    push_cast
    have h1 := (abs_le.mp hErr).2
    linarith
  exact ⟨hExp.1, by exact_mod_cast hLoR, by exact_mod_cast hHiR⟩

private theorem wire_firstLoopSlot_initial (delta decay : Binary32) (hDecF : decay.Finite) :
    let sl := firstLoopSlot defaultControlConfig delta .zero decay .one
      (Slot.initial defaultControlConfig)
    numerical32 sl.z.value = 0 ∧
      (sl.alpha.Finite ∧ (1 / 2 ^ 39 : ℚ) ≤ numerical32 sl.alpha ∧
        numerical32 sl.alpha ≤ 1 / 8) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · unfold firstLoopSlot
    have hOne0 : Binary32.one.magnitudeEq 0 = false := by decide
    simp only [hOne0, Bool.false_eq_true, ↓reduceIte]
    have hZ : (Slot.initial defaultControlConfig).z.value = Binary32.zero := rfl
    have hMZ : (Binary32.zero.mul decay).Finite ∧ numerical32 (Binary32.zero.mul decay) = 0 := by
      have hF := b32_mul_finite_of_abs_le .zero decay (by decide) hDecF
        (by rw [binary32_zero_numerical, zero_mul, abs_zero]; norm_num)
      have hR := binary32_mul_roundNearestEven .zero decay (by decide) hDecF hF
      rw [binary32_zero_numerical, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR
      exact ⟨hF, by exact_mod_cast hR⟩
    have hC : defaultControlConfig.traceBound.range.Contains (Binary32.zero.mul decay) := by
      have hLoV : numerical32 defaultControlConfig.traceBound.range.lower = -1024 := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-13 : Int) = -1024; norm_num
      have hHiV : numerical32 defaultControlConfig.traceBound.range.upper = 1024 := by
        change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-13 : Int) = 1024; norm_num
      exact ⟨hMZ.1,
        (numerical32_order _ _ defaultControlConfig.traceBound.range.lowerFinite hMZ.1).mp
          (by rw [hLoV, hMZ.2]; norm_num),
        (numerical32_order _ _ hMZ.1 defaultControlConfig.traceBound.range.upperFinite).mp
          (by rw [hHiV, hMZ.2]; norm_num)⟩
    rw [hZ, Bounded32.projectSymmetric]
    change numerical32 ((Binary32.zero.mul decay).project
      defaultControlConfig.traceBound.range.upper) = 0
    rw [defaultControlConfig.traceBound.symmetric_project_identity _ hC]
    exact hMZ.2
  · set sl := firstLoopSlot defaultControlConfig delta .zero decay .one
      (Slot.initial defaultControlConfig)
    rw [sl.alphaEq]
    exact defaultAlpha_range_bounds sl.beta

private theorem wireStep_control_slot0_trace {w : WireInterface} (seed : UInt64)
    (phi : Vector Binary32 (AgentConfig.forWire w).controlDim)
    (hPhiLat : ∀ j : Fin (AgentConfig.forWire w).latentDim,
      controlLatentRange.Contains (phi.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
    (hPhiBias : phi.get ⟨(AgentConfig.forWire w).latentDim,
      Nat.lt_succ_self _⟩ = Binary32.one)
    (mask : ActionMask w.iface.maxActions) (a0 : Fin w.iface.maxActions.word.toNat)
    (reward targetProb behaviorProb : Binary32) :
    let cfg := AgentConfig.forWire w
    let ctrl1 := ((State.initial cfg seed).control.step
      ⟨phi, mask, a0, reward, cfg.sarsaCfg.td.gamma.value, targetProb, behaviorProb⟩).1
    (∀ a : Fin w.iface.maxActions.word.toNat, a ≠ a0 →
      numerical32 ((ctrl1.heads.get a).slots.get ⟨0, cfg.controlDimPos⟩).z.value = 0) ∧
    (phi.get ⟨0, cfg.controlDimPos⟩ = Binary32.zero →
      numerical32 ((ctrl1.heads.get a0).slots.get ⟨0, cfg.controlDimPos⟩).z.value = 0) ∧
    ((1 / 5000 : ℚ) ≤ |numerical32 (phi.get ⟨0, cfg.controlDimPos⟩)| →
      0 < |numerical32 ((ctrl1.heads.get a0).slots.get ⟨0, cfg.controlDimPos⟩).z.value|) := by
  let cfg := AgentConfig.forWire w
  have hPhiAll : ∀ i : Fin cfg.controlDim, (phi.get i).Finite ∧ |numerical32 (phi.get i)| ≤ 1 := by
    intro i
    by_cases hi : i.val < cfg.latentDim
    · have hC := hPhiLat ⟨i.val, hi⟩
      have hLo : numerical32 controlLatentRange.lower = -1 / 16 := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -1 / 16; norm_num
      have hHi : numerical32 controlLatentRange.upper = 1 / 16 := by
        change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num
      have h1 := (numerical32_order _ _ controlLatentRange.lowerFinite hC.1).mpr hC.2.1
      have h2 := (numerical32_order _ _ hC.1 controlLatentRange.upperFinite).mpr hC.2.2
      exact ⟨hC.1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · have hEq : i = ⟨cfg.latentDim, Nat.lt_succ_self _⟩ := by
        ext; dsimp only; have hLt := i.isLt; change i.val < cfg.latentDim + 1 at hLt; omega
      rw [hEq, hPhiBias]
      exact ⟨binary32_one_finite, by rw [binary32_one_numerical]; norm_num⟩
  let s0 := (State.initial cfg seed).control
  let decay := (Acorn.Poly.unitInterval.saturate cfg.sarsaCfg.td.gamma.value).mul
    (traceCoeff cfg.sarsaCfg.traceMode cfg.sarsaCfg.td.lambda.value targetProb behaviorProb)
  have hDecF : decay.Finite :=
    (mul32_unit_exact _ _ (Acorn.Poly.unitInterval.saturate_contains _)
      (traceCoeff_contains _ _ _ _)).1.1
  set delta := tdError reward cfg.sarsaCfg.td.gamma.value
    (sarsaBootstrapCosted cfg.sarsaCfg.traceMode cfg.sarsaCfg.targetEpsilon
      (s0.predictAllCosted phi).val mask a0).val s0.vOld.value
  let credited := (CostedWith.mapVector
    (fun head => head.firstLoopCosted delta s0.vDelta.value decay .one) s0.heads).val
  have hCredSlotAll : ∀ (a : Fin w.iface.maxActions.word.toNat) (i : Fin cfg.controlDim),
      let sl := (credited.get a).slots.get i
      numerical32 sl.z.value = 0 ∧
      (sl.alpha.Finite ∧ (1 / 2 ^ 39 : ℚ) ≤ numerical32 sl.alpha ∧
        numerical32 sl.alpha ≤ 1 / 8) := fun a i => by
    have hG : (credited.get a).slots.get i =
        firstLoopSlot defaultControlConfig delta .zero decay .one
          (Slot.initial defaultControlConfig) := by
      have hM : credited.get a =
          ((s0.heads[a.val]'a.isLt).firstLoopCosted delta s0.vDelta.value decay .one).val := by
        let a' : Fin cfg.maxActions.word.toNat := ⟨a.val, a.isLt⟩
        change credited.get a' =
          ((s0.heads.get a').firstLoopCosted delta s0.vDelta.value decay .one).val
        unfold credited; rw [CostedWith.mapVector_val, vec_get_map]
      rw [hM]
      have hS0 : s0 =
          RealSwiftSarsaState.initial defaultSarsaConfig cfg.controlDim cfg.maxActions :=
        State.initial_control cfg seed
      have hH : s0.heads[a.val]'a.isLt =
          RealSwiftTdState.initial defaultControlConfig cfg.controlDim := by
        rw [hS0]; exact Vector.getElem_replicate a.isLt
      have hV : s0.vDelta.value = Binary32.zero := by rw [hS0]; rfl
      rw [hH, hV]
      unfold RealSwiftTdState.firstLoopCosted
      simp only [CostedWith.bind_val, CostedWith.pure_val, CostedWith.mapVector_val,
        CostedWith.op_val]
      rw [vec_get_map]
      unfold RealSwiftTdState.initial; dsimp only
      change firstLoopSlot defaultControlConfig delta Binary32.zero decay Binary32.one
        ((Vector.replicate cfg.controlDim (Slot.initial defaultControlConfig)).get i) = _
      rw [vec_get_replicate]
    dsimp only; rw [hG]; exact wire_firstLoopSlot_initial delta decay hDecF
  have hCredSlot := hCredSlotAll a0
  set ha0 := credited.get a0
  have hTau : (ha0.rateSumCosted phi).val.Finite ∧
      0 ≤ numerical32 (ha0.rateSumCosted phi).val ∧
      numerical32 (ha0.rateSumCosted phi).val ≤ 1 / 2 := by
    unfold RealSwiftTdState.rateSumCosted dotReduce32Costed dotReduce64Costed
    simp only [CostedWith.bind_val, CostedWith.finRange_val,
      CostedWith.foldl_val, CostedWith.op_val]
    have hFold : ∀ (items : List (Fin cfg.controlDim)) (acc : Binary64),
        acc.Finite → 0 ≤ numerical64 acc →
        numerical64 acc + (items.length : ℚ) * (1 / 4) ≤ 10 →
        let out := items.foldl (fun s idx =>
          s.add ((Conversion.widen (ha0.slots.get idx).alpha).mul
            ((Conversion.widen (phi.get idx)).mul (Conversion.widen (phi.get idx))))) acc
        out.Finite ∧ 0 ≤ numerical64 out ∧
          numerical64 out ≤ numerical64 acc + (items.length : ℚ) * (1 / 8 + 1 / 1000000) := by
      intro items; induction items with
      | nil => intro acc hF h0 _; exact ⟨hF, h0, by simp⟩
      | cons idx rest ih =>
        intro acc hF h0 hBud
        rw [List.foldl_cons]
        have hW := Conversion.widen_finite _ (hPhiAll idx).1
        have hWN := numerical_widen_exact _ (hPhiAll idx).1
        have hSq := binary64_mul_finite_error _ _ hW hW (by
          rw [hWN, abs_mul]; nlinarith [(hPhiAll idx).2, abs_nonneg (numerical32 (phi.get idx))])
        set sq := (Conversion.widen (phi.get idx)).mul (Conversion.widen (phi.get idx))
        have hSqNN : 0 ≤ numerical64 sq := by
          have hR : (0 : ℝ) ≤ (numerical64 sq : ℝ) := by
            rw [binary64_mul_roundNearestEven _ _ hW hW hSq.1]
            have hM := roundNearestEven_mono Format.binary64
              (mul_self_nonneg (numerical64 (Conversion.widen (phi.get idx)) : ℝ))
            rw [roundNearestEven_zero] at hM; exact hM
          exact_mod_cast hR
        have hSqHi : numerical64 sq ≤ 1 + 1 / 137438953472 := by
          have hT := (abs_le.mp hSq.2).2; rw [hWN] at hT
          have hS := mul_le_mul (hPhiAll idx).2 (hPhiAll idx).2 (abs_nonneg _) (by norm_num)
          rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)] at hS; linarith
        have hAl := (hCredSlot idx).2
        have hWAl := Conversion.widen_finite _ hAl.1
        have hWNAl := numerical_widen_exact _ hAl.1
        have hTerm := binary64_mul_finite_error _ sq hWAl hSq.1 (by
          rw [hWNAl, abs_of_nonneg (mul_nonneg (by linarith [hAl.2.1]) hSqNN)]
          nlinarith [hAl.2.2])
        set term := (Conversion.widen (ha0.slots.get idx).alpha).mul sq
        have hTermNN : 0 ≤ numerical64 term := by
          have hR : (0 : ℝ) ≤ (numerical64 term : ℝ) := by
            rw [binary64_mul_roundNearestEven _ _ hWAl hSq.1 hTerm.1]
            have hM := roundNearestEven_mono Format.binary64
              (mul_nonneg
                (show (0 : ℝ) ≤ (numerical64 (Conversion.widen (ha0.slots.get idx).alpha) : ℝ) by
                  rw [hWNAl]; exact_mod_cast (by linarith [hAl.2.1] : (0 : ℚ) ≤ _))
                (show (0 : ℝ) ≤ (numerical64 sq : ℝ) by exact_mod_cast hSqNN))
            rw [roundNearestEven_zero] at hM; exact hM
          exact_mod_cast hR
        have hTermHi : numerical64 term ≤ 1 / 8 + 1 / 10000000 := by
          have hT := (abs_le.mp hTerm.2).2; rw [hWNAl] at hT; nlinarith [hAl.2.2]
        have hAccLe10 : numerical64 acc ≤ 10 := by
          have hNN : (0 : ℚ) ≤ ((idx :: rest).length : ℚ) * (1 / 4) := by positivity
          linarith
        have hA := binary64_add_finite_error acc term hF hTerm.1 (by
          rw [abs_of_nonneg (by linarith)]; linarith)
        have hANN : 0 ≤ numerical64 (acc.add term) := by
          have hR : (0 : ℝ) ≤ (numerical64 (acc.add term) : ℝ) := by
            rw [binary64_add_roundNearestEven _ _ hF hTerm.1 hA.1]
            have hM := roundNearestEven_mono Format.binary64
              (show (0 : ℝ) ≤ (numerical64 acc : ℝ) + (numerical64 term : ℝ) by
                exact_mod_cast (by linarith : (0 : ℚ) ≤ numerical64 acc + numerical64 term))
            rw [roundNearestEven_zero] at hM; exact hM
          exact_mod_cast hR
        have hAHi : numerical64 (acc.add term) ≤ numerical64 acc + (1 / 8 + 1 / 1000000) := by
          linarith [(abs_le.mp hA.2).2]
        have hBudNext : numerical64 (acc.add term) + (rest.length : ℚ) * (1 / 4) ≤ 10 := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hBud
          linarith
        have hRec := ih _ hA.1 hANN hBudNext
        refine ⟨hRec.1, hRec.2.1, ?_⟩
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith [hRec.2.2]
    have h17 : (cfg.controlDim : ℚ) = 17 := by
      dsimp only [cfg, AgentConfig.forWire, AgentConfig.default, AgentConfig.controlDim]
      norm_num
    let tau64 := (List.finRange cfg.controlDim).foldl (fun s idx =>
      s.add ((Conversion.widen (ha0.slots.get idx).alpha).mul
        ((Conversion.widen (phi.get idx)).mul (Conversion.widen (phi.get idx)))))
      (Binary64.ofUInt64 0)
    have h0 := hFold (List.finRange cfg.controlDim) (Binary64.ofUInt64 0) b64OfZero_fin
      (by rw [b64OfZero_num]) (by rw [b64OfZero_num, List.length_finRange, h17]; norm_num)
    rw [List.length_finRange, b64OfZero_num, zero_add] at h0
    have hNF := narrow_error_of_abs_le tau64 h0.1 (by
      rw [abs_of_nonneg h0.2.1, h17] at *; linarith [h0.2.2])
    have hNN : 0 ≤ numerical32 (Conversion.narrow tau64) := by
      have hR : (0 : ℝ) ≤ (numerical32 (Conversion.narrow tau64) : ℝ) := by
        rw [narrow_roundNearestEven tau64 h0.1 hNF.1]
        have hM := roundNearestEven_mono Format.binary32
          (by exact_mod_cast h0.2.1 : (0 : ℝ) ≤ (numerical64 tau64 : ℝ))
        rw [roundNearestEven_zero] at hM; exact hM
      exact_mod_cast hR
    refine ⟨hNF.1, hNN, ?_⟩
    have hSmallSum : numerical64 tau64 ≤ 1 / 4 := by
      let biasIdx : Fin cfg.controlDim := ⟨cfg.latentDim, Nat.lt_succ_self _⟩
      have hFoldTight : ∀ (items : List (Fin cfg.controlDim)) (acc : Binary64),
          acc.Finite → 0 ≤ numerical64 acc →
          numerical64 acc + (items.length : ℚ) * (1 / 4) ≤ 10 →
          items.Nodup →
          let out := items.foldl (fun s idx =>
            s.add ((Conversion.widen (ha0.slots.get idx).alpha).mul
              ((Conversion.widen (phi.get idx)).mul (Conversion.widen (phi.get idx))))) acc
          numerical64 out ≤ numerical64 acc +
            (if biasIdx ∈ items then 1 / 8 + 1 / 1000000 else 0) +
            (items.length : ℚ) * (1 / 2000) := by
        intro items; induction items with
        | nil => intro acc _ _ _ _; simp
        | cons idx rest ih =>
          intro acc hF h0 hBud hNd
          rw [List.nodup_cons] at hNd; rw [List.foldl_cons]
          have hW := Conversion.widen_finite _ (hPhiAll idx).1
          have hWN := numerical_widen_exact _ (hPhiAll idx).1
          have hSq := binary64_mul_finite_error _ _ hW hW (by
            rw [hWN, abs_mul]; nlinarith [(hPhiAll idx).2, abs_nonneg (numerical32 (phi.get idx))])
          set sq := (Conversion.widen (phi.get idx)).mul (Conversion.widen (phi.get idx))
          have hSqNN : 0 ≤ numerical64 sq := by
            have hR : (0 : ℝ) ≤ (numerical64 sq : ℝ) := by
              rw [binary64_mul_roundNearestEven _ _ hW hW hSq.1]
              have hM := roundNearestEven_mono Format.binary64
                (mul_self_nonneg (numerical64 (Conversion.widen (phi.get idx)) : ℝ))
              rw [roundNearestEven_zero] at hM; exact hM
            exact_mod_cast hR
          have hAl := (hCredSlot idx).2
          have hWAl := Conversion.widen_finite _ hAl.1
          have hWNAl := numerical_widen_exact _ hAl.1
          have hSqHi : numerical64 sq ≤ 1 + 1 / 137438953472 := by
            have hT := (abs_le.mp hSq.2).2; rw [hWN] at hT
            have hS := mul_le_mul (hPhiAll idx).2 (hPhiAll idx).2 (abs_nonneg _) (by norm_num)
            rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)] at hS; linarith
          have hTerm := binary64_mul_finite_error _ sq hWAl hSq.1 (by
            rw [hWNAl, abs_of_nonneg (mul_nonneg (by linarith [hAl.2.1]) hSqNN)]
            nlinarith [hAl.2.2])
          set term := (Conversion.widen (ha0.slots.get idx).alpha).mul sq
          have hTermNN : 0 ≤ numerical64 term := by
            have hR : (0 : ℝ) ≤ (numerical64 term : ℝ) := by
              rw [binary64_mul_roundNearestEven _ _ hWAl hSq.1 hTerm.1]
              have hM := roundNearestEven_mono Format.binary64
                (mul_nonneg
                  (show (0 : ℝ) ≤ (numerical64 (Conversion.widen (ha0.slots.get idx).alpha) : ℝ) by
                    rw [hWNAl]; exact_mod_cast (by linarith [hAl.2.1] : (0 : ℚ) ≤ _))
                  (show (0 : ℝ) ≤ (numerical64 sq : ℝ) by exact_mod_cast hSqNN))
              rw [roundNearestEven_zero] at hM; exact hM
            exact_mod_cast hR
          have hAccLe10 : numerical64 acc ≤ 10 := by
            have hNN : (0 : ℚ) ≤ ((idx :: rest).length : ℚ) * (1 / 4) := by positivity
            linarith
          have hA := binary64_add_finite_error acc term hF hTerm.1 (by
            have hT := (abs_le.mp hTerm.2).2; rw [hWNAl] at hT
            rw [abs_of_nonneg (by linarith)]; nlinarith [hAl.2.2])
          have hANN : 0 ≤ numerical64 (acc.add term) := by
            have hR : (0 : ℝ) ≤ (numerical64 (acc.add term) : ℝ) := by
              rw [binary64_add_roundNearestEven _ _ hF hTerm.1 hA.1]
              have hM := roundNearestEven_mono Format.binary64
                (show (0 : ℝ) ≤ (numerical64 acc : ℝ) + (numerical64 term : ℝ) by
                  exact_mod_cast (by linarith : (0 : ℚ) ≤ numerical64 acc + numerical64 term))
              rw [roundNearestEven_zero] at hM; exact hM
            exact_mod_cast hR
          have hStepHi : numerical64 (acc.add term) ≤
              numerical64 acc + (if idx = biasIdx then 1 / 8 + 1 / 1000000 else 1 / 2000) := by
            by_cases hBias : idx = biasIdx
            · simp only [hBias, ↓reduceIte]
              have hT := (abs_le.mp hTerm.2).2; rw [hWNAl] at hT
              have hM := mul_le_mul hAl.2.2 hSqHi hSqNN (by norm_num)
              linarith [(abs_le.mp hA.2).2]
            · simp only [hBias, ↓reduceIte]
              have hLt : idx.val < cfg.latentDim := by
                have h := idx.isLt; unfold AgentConfig.controlDim at h
                have hNe : idx.val ≠ cfg.latentDim := fun he => hBias (Fin.ext he)
                omega
              have hC := hPhiLat ⟨idx.val, hLt⟩
              have hLoV : numerical32 controlLatentRange.lower = -1 / 16 := by
                change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -1 / 16; norm_num
              have hHiV : numerical32 controlLatentRange.upper = 1 / 16 := by
                change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num
              have h1 := (numerical32_order _ _ controlLatentRange.lowerFinite hC.1).mpr hC.2.1
              have h2 := (numerical32_order _ _ hC.1 controlLatentRange.upperFinite).mpr hC.2.2
              have hAbs16 : |numerical32 (phi.get idx)| ≤ 1 / 16 :=
                abs_le.mpr ⟨by linarith, by linarith⟩
              have hSqS : numerical64 sq ≤ 1 / 256 + 1 / 137438953472 := by
                have hT := (abs_le.mp hSq.2).2; rw [hWN] at hT
                have hS := mul_le_mul hAbs16 hAbs16 (abs_nonneg _) (by norm_num)
                rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)] at hS; linarith
              have hT := (abs_le.mp hTerm.2).2; rw [hWNAl] at hT
              have hM := mul_le_mul hAl.2.2 hSqS hSqNN (by norm_num)
              linarith [(abs_le.mp hA.2).2]
          have hBudNext : numerical64 (acc.add term) + (rest.length : ℚ) * (1 / 4) ≤ 10 := by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hBud
            by_cases hBias : idx = biasIdx <;> simp only [hBias, ↓reduceIte] at hStepHi <;> linarith
          have hRec := ih _ hA.1 hANN hBudNext hNd.2
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.mem_cons]
          by_cases hBias : idx = biasIdx
          · subst hBias
            simp only [true_or, ↓reduceIte, hNd.1] at hStepHi hRec ⊢; linarith
          · have hNe : biasIdx ≠ idx := Ne.symm hBias
            simp only [hBias, hNe, false_or, ↓reduceIte] at hStepHi hRec ⊢; linarith
      have hT := hFoldTight (List.finRange cfg.controlDim) (Binary64.ofUInt64 0) b64OfZero_fin
        (by rw [b64OfZero_num]) (by rw [b64OfZero_num, List.length_finRange, h17]; norm_num)
        (List.nodup_finRange _)
      rw [List.length_finRange, b64OfZero_num, zero_add, h17] at hT
      simp only [List.mem_finRange, ↓reduceIte] at hT; linarith
    linarith [(abs_le.mp hNF.2).2]
  have hTDot : (ha0.traceDotCosted phi).val.Finite ∧
      numerical32 (ha0.traceDotCosted phi).val = 0 := by
    unfold RealSwiftTdState.traceDotCosted dotReduce32Costed dotReduce64Costed
    simp only [CostedWith.bind_val, CostedWith.finRange_val,
      CostedWith.foldl_val, CostedWith.op_val]
    have hFold : ∀ (items : List (Fin cfg.controlDim)) (acc : Binary64),
        acc.Finite → numerical64 acc = 0 →
        (items.foldl (fun s idx => s.add
          ((Conversion.widen (ha0.slots.get idx).z.value).mul
            (Conversion.widen (phi.get idx)))) acc).Finite ∧
        numerical64 (items.foldl (fun s idx => s.add
          ((Conversion.widen (ha0.slots.get idx).z.value).mul
            (Conversion.widen (phi.get idx)))) acc) = 0 := by
      intro items; induction items with
      | nil => intro acc hF h0; exact ⟨hF, h0⟩
      | cons idx rest ih =>
        intro acc hF h0; rw [List.foldl_cons]
        have hM := b64_mul_zero_l _ _ (Conversion.widen_finite _ (ha0.slots.get idx).z.legal.1)
          (Conversion.widen_finite _ (hPhiAll idx).1)
          (by rw [numerical_widen_exact _ (ha0.slots.get idx).z.legal.1, (hCredSlot idx).1])
        have hA := b64_add_zero_l _ _ hF hM.1 h0 (by rw [hM.2]; norm_num)
        exact ih _ hA.1 (hA.2.trans hM.2)
    have h64 := hFold (List.finRange cfg.controlDim) (Binary64.ofUInt64 0)
      b64OfZero_fin b64OfZero_num
    exact narrow_zero_of_num64 _ h64.1 h64.2
  have hOneSubT : Binary32.one.sub (defaultControlConfig.valueBound.range.saturate
      (ha0.traceDotCosted phi).val) = Binary32.one := by
    have hC : defaultControlConfig.valueBound.range.Contains (ha0.traceDotCosted phi).val := by
      have hLoV : numerical32 defaultControlConfig.valueBound.range.lower = -1024 := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-13 : Int) = -1024; norm_num
      have hHiV : numerical32 defaultControlConfig.valueBound.range.upper = 1024 := by
        change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-13 : Int) = 1024; norm_num
      exact ⟨hTDot.1,
        (numerical32_order _ _ defaultControlConfig.valueBound.range.lowerFinite hTDot.1).mp
          (by rw [hLoV, hTDot.2]; norm_num),
        (numerical32_order _ _ hTDot.1 defaultControlConfig.valueBound.range.upperFinite).mp
          (by rw [hHiV, hTDot.2]; norm_num)⟩
    rw [defaultControlConfig.valueBound.range.saturate_identity _ hC]
    rcases b32_eq_zero_or_negZero _ hTDot.1 hTDot.2 with h0 | h0 <;> rw [h0] <;> decide
  set tau := (ha0.rateSumCosted phi).val
  have hTauNotNeg : tau.less Binary32.zero = false := by
    rw [numerical32_less tau .zero hTau.1 (by decide), decide_eq_false_iff_not,
      binary32_zero_numerical]
    linarith [hTau.2.1]
  have hScaleBounds : let denom :=
        if defaultControlConfig.eta.less tau then tau else defaultControlConfig.eta
      let scale := unitInterval.saturate (defaultControlConfig.eta.div denom)
      scale.Finite ∧ (1 / 6 : ℚ) ≤ numerical32 scale ∧ numerical32 scale ≤ 1 := by
    dsimp only
    by_cases hGt : defaultControlConfig.eta.less tau = true
    · simp only [hGt, ↓reduceIte]
      have hEtaF : defaultControlConfig.eta.Finite := defaultControlConfig.etaFinite
      have hEtaV : numerical32 defaultControlConfig.eta = 13421773 / 134217728 := by
        change (1 : ℚ) * 13421773 * (2 : ℚ) ^ (-27 : Int) = 13421773 / 134217728; norm_num
      have hTauPos : 13421773 / 134217728 < numerical32 tau := by
        have := of_decide_eq_true ((numerical32_less _ _ hEtaF hTau.1).symm.trans hGt)
        linarith
      have hRatioLo : (1 / 5 : ℚ) - 1 / 1000 ≤
          numerical32 defaultControlConfig.eta / numerical32 tau := by
        rw [le_div_iff₀ (by linarith)]; nlinarith [hTau.2.2]
      have hRatioHi : numerical32 defaultControlConfig.eta / numerical32 tau ≤ 1 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hDiv := b32_div_finite_error_small defaultControlConfig.eta tau hEtaF hTau.1
        (by linarith) (by rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith))]; linarith)
      have hSatC := Acorn.Poly.unitInterval.saturate_contains (defaultControlConfig.eta.div tau)
      have hSatHi :
          numerical32
            (Acorn.Poly.unitInterval.saturate (defaultControlConfig.eta.div tau)) ≤ 1 := by
        have h1 := (numerical32_order _ Acorn.Poly.unitInterval.upper hSatC.1
          Acorn.Poly.unitInterval.upperFinite).mpr hSatC.2.2
        rw [show numerical32 Acorn.Poly.unitInterval.upper = 1 from binary32_one_numerical] at h1
        exact h1
      have hSatLo : (1 / 6 : ℚ) ≤
          numerical32 (Acorn.Poly.unitInterval.saturate (defaultControlConfig.eta.div tau)) := by
        have hDVLo : (1 / 6 : ℚ) ≤ numerical32 (defaultControlConfig.eta.div tau) := by
          linarith [(abs_le.mp hDiv.2).1]
        by_cases hOver1 : numerical32 (defaultControlConfig.eta.div tau) ≤ 1
        · have hCont : Acorn.Poly.unitInterval.Contains (defaultControlConfig.eta.div tau) :=
            ⟨hDiv.1, (numerical32_order _ _ Acorn.Poly.unitInterval.lowerFinite hDiv.1).mp (by
                rw [show numerical32 Acorn.Poly.unitInterval.lower = 0 from binary32_zero_numerical]
                linarith),
              (numerical32_order _ _ hDiv.1 Acorn.Poly.unitInterval.upperFinite).mp (by
                rw [show numerical32 Acorn.Poly.unitInterval.upper = 1 from binary32_one_numerical]
                exact hOver1)⟩
          rw [Acorn.Poly.unitInterval.saturate_identity _ hCont]; exact hDVLo
        · have hGt1 :
              Acorn.Poly.unitInterval.upper.less (defaultControlConfig.eta.div tau) = true := by
            rw [numerical32_less _ _ Acorn.Poly.unitInterval.upperFinite hDiv.1, decide_eq_true_eq]
            rw [show numerical32 Acorn.Poly.unitInterval.upper = 1 from binary32_one_numerical]
            linarith
          have hNotLo :
              (defaultControlConfig.eta.div tau).less Acorn.Poly.unitInterval.lower = false := by
            rw [numerical32_less _ _ hDiv.1 Acorn.Poly.unitInterval.lowerFinite,
              decide_eq_false_iff_not]
            rw [show numerical32 Acorn.Poly.unitInterval.lower = 0 from binary32_zero_numerical]
            linarith
          have hNN : (defaultControlConfig.eta.div tau).isNaN = false :=
            Binary32.finite_not_nan _ hDiv.1
          have hEq1 :
              Acorn.Poly.unitInterval.saturate (defaultControlConfig.eta.div tau) =
                Binary32.one := by
            unfold Interval32.saturate
            rw [Binary32.saturate_eq_less, hNN, Bool.false_or, hNotLo, hGt1]
            rfl
          rw [hEq1, binary32_one_numerical]; norm_num
      exact ⟨hSatC.1, hSatLo, hSatHi⟩
    · simp only [Bool.eq_false_iff.mpr hGt, Bool.false_eq_true, ↓reduceIte]
      have hOne :
          Acorn.Poly.unitInterval.saturate (defaultControlConfig.eta.div defaultControlConfig.eta) =
          Binary32.one := by decide
      rw [hOne]; exact ⟨binary32_one_finite, by rw [binary32_one_numerical]; norm_num,
        by rw [binary32_one_numerical]⟩
  have hOtherZero : ∀ a : Fin w.iface.maxActions.word.toNat, a ≠ a0 →
      let ctrl1 := (s0.step
        ⟨phi, mask, a0, reward, cfg.sarsaCfg.td.gamma.value, targetProb, behaviorProb⟩).1
      numerical32 ((ctrl1.heads.get a).slots.get ⟨0, cfg.controlDimPos⟩).z.value = 0 := by
    intro a hNe
    dsimp only
    unfold RealSwiftSarsaState.step RealSwiftSarsaState.stepCosted
    simp only [CostedWith.bind_val, CostedWith.op_val]
    have hNeVal : a0.val ≠ a.val := fun h => hNe (Fin.ext h.symm)
    have hSet : ((credited.set a0.val ((ha0.secondLoopCosted phi).val.1) a0.isLt).get a) =
        credited.get a := Vector.getElem_set_ne a0.isLt a.isLt hNeVal
    change numerical32
      ((((credited.set a0.val ((ha0.secondLoopCosted phi).val.1) a0.isLt).get a).slots.get
        ⟨0, cfg.controlDimPos⟩).z.value) = 0
    rw [hSet]
    exact (hCredSlotAll a ⟨0, cfg.controlDimPos⟩).1
  have hZ0Eq : let ctrl1 := (s0.step
        ⟨phi, mask, a0, reward, cfg.sarsaCfg.td.gamma.value, targetProb, behaviorProb⟩).1
      let denom := if defaultControlConfig.eta.less tau then tau else defaultControlConfig.eta
      let scale := unitInterval.saturate (defaultControlConfig.eta.div denom)
      ((ctrl1.heads.get a0).slots.get ⟨0, cfg.controlDimPos⟩).z.value =
        (secondLoopSlot defaultControlConfig
          (!decide tau.Finite || tau.less .zero || defaultControlConfig.eta.less tau)
          scale Binary32.one (ha0.slots.get ⟨0, cfg.controlDimPos⟩)
          (phi.get ⟨0, cfg.controlDimPos⟩)).z.value := by
    dsimp only
    unfold RealSwiftSarsaState.step RealSwiftSarsaState.stepCosted
    simp only [CostedWith.bind_val, CostedWith.op_val]
    have hSet : ((credited.set a0.val ((ha0.secondLoopCosted phi).val.1) a0.isLt).get a0) =
        (ha0.secondLoopCosted phi).val.1 := Vector.getElem_set_self a0.isLt
    change (((credited.set a0.val ((ha0.secondLoopCosted phi).val.1) a0.isLt).get a0).slots.get
      ⟨0, cfg.controlDimPos⟩).z.value = _
    rw [hSet]
    unfold RealSwiftTdState.secondLoopCosted
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.mapFinIdx_val]
    rw [vec_get_mapFinIdx]
    change (secondLoopSlot defaultControlConfig
      (!decide tau.Finite || tau.less Binary32.zero || defaultControlConfig.eta.less tau)
      (if (!decide tau.Finite || tau.less Binary32.zero) = true then Binary32.zero
       else Acorn.Poly.unitInterval.saturate (defaultControlConfig.eta.div
         (if defaultControlConfig.eta.less tau = true then tau else defaultControlConfig.eta)))
      (Binary32.one.sub (defaultControlConfig.valueBound.range.saturate
        (ha0.traceDotCosted phi).val))
      (ha0.slots.get ⟨0, cfg.controlDimPos⟩) (phi.get ⟨0, cfg.controlDimPos⟩)).z.value = _
    rw [hOneSubT]
    simp only [decide_eq_true hTau.1, hTauNotNeg, Bool.not_true, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte]
  refine ⟨hOtherZero, ?_, ?_⟩
  · rw [hZ0Eq]
    intro hPhi0
    unfold secondLoopSlot
    rw [hPhi0]
    have hZ : (b32IsZero Binary32.zero || !decide Binary32.zero.Finite) = true := by decide
    simp only [hZ, ↓reduceIte]
    exact (hCredSlot ⟨0, cfg.controlDimPos⟩).1
  · rw [hZ0Eq]
    set denom := if defaultControlConfig.eta.less tau then tau else defaultControlConfig.eta
    set scale := Acorn.Poly.unitInterval.saturate (defaultControlConfig.eta.div denom)
    intro hPhiGe
    unfold secondLoopSlot
    have hPhiF : (phi.get ⟨0, cfg.controlDimPos⟩).Finite := (hPhiAll ⟨0, cfg.controlDimPos⟩).1
    have hNotZ : b32IsZero (phi.get ⟨0, cfg.controlDimPos⟩) = false := by
      change (phi.get ⟨0, cfg.controlDimPos⟩).magnitudeEq 0 = false
      rw [Binary32.magnitudeEq_exact, beq_eq_false_iff_ne]
      intro hMag0
      have h0 : numerical32 (phi.get ⟨0, cfg.controlDimPos⟩) = 0 := by
        have hZ : (0 : UInt32).toNat = 0 := rfl
        rw [numerical32_fieldUnits _ hPhiF, hMag0, hZ, fieldUnits_zero]; simp
      rw [h0, abs_zero] at hPhiGe; norm_num at hPhiGe
    simp only [hNotZ, decide_eq_true hPhiF, Bool.not_true, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte]
    have hAl := (hCredSlot ⟨0, cfg.controlDimPos⟩).2
    have hSAF : (scale.mul (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha).Finite :=
      b32_mul_finite_of_abs_le scale (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha
        hScaleBounds.1 hAl.1 (by
          rw [abs_of_nonneg (mul_nonneg (by linarith [hScaleBounds.2.1]) (by linarith [hAl.2.1]))]
          nlinarith [hScaleBounds.2.2, hAl.2.2])
    have hSALo : (1 / 2 ^ 42 : ℚ) ≤
        numerical32 (scale.mul (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha) := by
      have hC42V : numerical32 (⟨0x2a800000⟩ : Binary32) = 1 / 2 ^ 42 := by
        change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-65 : Int) = 1 / 2 ^ 42; norm_num
      have hR := binary32_mul_roundNearestEven scale _ hScaleBounds.1 hAl.1 hSAF
      have hP : (1 / 2 ^ 42 : ℚ) ≤
          numerical32 scale * numerical32 (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha := by
        have h1 := mul_le_mul hScaleBounds.2.1 hAl.2.1 (by positivity)
          (by linarith [hScaleBounds.2.1])
        linarith
      have hM := roundNearestEven_mono Format.binary32
        (show (numerical32 (⟨0x2a800000⟩ : Binary32) : ℝ) ≤
            (numerical32 scale : ℝ) *
              (numerical32 (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha : ℝ) by
          rw [hC42V]; exact_mod_cast hP)
      rw [roundNearestEven_exact32 ⟨0x2a800000⟩ (by decide), hC42V, ← hR] at hM
      exact_mod_cast hM
    have hSAHi : numerical32 (scale.mul (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha) ≤ 1 / 4 := by
      have hC4V : numerical32 (⟨0x3e800000⟩ : Binary32) = 1 / 4 := by
        change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-25 : Int) = 1 / 4; norm_num
      have hR := binary32_mul_roundNearestEven scale _ hScaleBounds.1 hAl.1 hSAF
      have hP :
          numerical32 scale * numerical32 (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha ≤
            1 / 4 := by
        nlinarith [hScaleBounds.2.2, hAl.2.2, hScaleBounds.2.1, hAl.2.1]
      have hM := roundNearestEven_mono Format.binary32
        (show (numerical32 scale : ℝ) *
              (numerical32 (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha : ℝ) ≤
            (numerical32 (⟨0x3e800000⟩ : Binary32) : ℝ) by
          rw [hC4V]; exact_mod_cast hP)
      rw [roundNearestEven_exact32 ⟨0x3e800000⟩ (by decide), hC4V, ← hR] at hM
      exact_mod_cast hM
    set sa := scale.mul (ha0.slots.get ⟨0, cfg.controlDimPos⟩).alpha
    have hZdF : (sa.mul (phi.get ⟨0, cfg.controlDimPos⟩)).Finite :=
      b32_mul_finite_of_abs_le sa (phi.get ⟨0, cfg.controlDimPos⟩) hSAF hPhiF (by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        nlinarith [(hPhiAll ⟨0, cfg.controlDimPos⟩).2,
          abs_nonneg (numerical32 (phi.get ⟨0, cfg.controlDimPos⟩))])
    set zd := sa.mul (phi.get ⟨0, cfg.controlDimPos⟩)
    have hZdPos : (1 / 2 ^ 55 : ℚ) ≤ |numerical32 zd| := by
      have hCP : numerical32 (⟨0x24000000⟩ : Binary32) = 1 / 2 ^ 55 := by
        change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-78 : Int) = 1 / 2 ^ 55; norm_num
      have hCN : numerical32 (⟨0xa4000000⟩ : Binary32) = -(1 / 2 ^ 55) := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-78 : Int) = -(1 / 2 ^ 55); norm_num
      have hP : numerical32 (⟨0x24000000⟩ : Binary32) ≤
          |numerical32 sa * numerical32 (phi.get ⟨0, cfg.controlDimPos⟩)| := by
        rw [hCP, abs_mul, abs_of_nonneg (by linarith)]
        have h1 := mul_le_mul hSALo hPhiGe (by norm_num) (by linarith)
        linarith
      have hB := b32_mul_abs_ge_exact sa (phi.get ⟨0, cfg.controlDimPos⟩)
        ⟨0x24000000⟩ ⟨0xa4000000⟩ hSAF hPhiF hZdF (by decide) (by decide)
        (by rw [hCP, hCN]) hP
      rw [hCP] at hB; exact hB
    have hZdLe : |numerical32 zd| ≤ 1 := by
      have hLoV : numerical32 unitSigned.lower = -1 := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num
      have hHiV : numerical32 Binary32.one = 1 := binary32_one_numerical
      have hB := b32_mul_abs_le_exact sa (phi.get ⟨0, cfg.controlDimPos⟩)
        Binary32.one unitSigned.lower hSAF hPhiF hZdF binary32_one_finite (by decide)
        (by rw [hLoV, hHiV]) (by
          rw [hHiV, abs_mul, abs_of_nonneg (by linarith)]
          nlinarith [(hPhiAll ⟨0, cfg.controlDimPos⟩).2,
            abs_nonneg (numerical32 (phi.get ⟨0, cfg.controlDimPos⟩))])
      rw [hHiV] at hB; exact hB
    have hZdOne : (zd.mul Binary32.one).Finite ∧
        numerical32 (zd.mul Binary32.one) = numerical32 zd := by
      have hF := b32_mul_finite_of_abs_le zd .one hZdF binary32_one_finite
        (by rw [binary32_one_numerical, mul_one]; linarith)
      have hR := binary32_mul_roundNearestEven zd .one hZdF binary32_one_finite hF
      rw [binary32_one_numerical, Rat.cast_one, mul_one, roundNearestEven_exact32 zd hZdF] at hR
      exact ⟨hF, by exact_mod_cast hR⟩
    have hAddZ : ((ha0.slots.get ⟨0, cfg.controlDimPos⟩).z.value.add (zd.mul Binary32.one)).Finite ∧
        numerical32 ((ha0.slots.get ⟨0, cfg.controlDimPos⟩).z.value.add (zd.mul Binary32.one)) =
          numerical32 zd := by
      have hZF := (ha0.slots.get ⟨0, cfg.controlDimPos⟩).z.legal.1
      have hZ0 := (hCredSlot ⟨0, cfg.controlDimPos⟩).1
      have hF := b32_add_finite_of_abs_le _ _ hZF hZdOne.1
        (by rw [hZ0, hZdOne.2, zero_add]; linarith)
      have hR := binary32_add_roundNearestEven _ _ hZF hZdOne.1 hF
      rw [hZ0, Rat.cast_zero, zero_add, roundNearestEven_exact32 _ hZdOne.1] at hR
      exact ⟨hF, (by exact_mod_cast hR : numerical32 _ = numerical32 (zd.mul Binary32.one)).trans
        hZdOne.2⟩
    have hCont : defaultControlConfig.traceBound.range.Contains
        ((ha0.slots.get ⟨0, cfg.controlDimPos⟩).z.value.add (zd.mul Binary32.one)) := by
      have hLoV : numerical32 defaultControlConfig.traceBound.range.lower = -1024 := by
        change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-13 : Int) = -1024; norm_num
      have hHiV : numerical32 defaultControlConfig.traceBound.range.upper = 1024 := by
        change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-13 : Int) = 1024; norm_num
      have hB := abs_le.mp hZdLe
      exact ⟨hAddZ.1,
        (numerical32_order _ _ defaultControlConfig.traceBound.range.lowerFinite hAddZ.1).mp
          (by rw [hLoV, hAddZ.2]; linarith),
        (numerical32_order _ _ hAddZ.1 defaultControlConfig.traceBound.range.upperFinite).mp
          (by rw [hHiV, hAddZ.2]; linarith)⟩
    rw [Bounded32.projectSymmetric]
    change 0 < |numerical32
      ((((ha0.slots.get ⟨0, cfg.controlDimPos⟩).z.value.add (zd.mul Binary32.one)).project
        defaultControlConfig.traceBound.range.upper))|
    rw [defaultControlConfig.traceBound.symmetric_project_identity _ hCont, hAddZ.2]
    linarith

private theorem controlFeature0_token_lower (cfg : AgentConfig)
    (zLatent : Vector UnitScalar cfg.latentDim)
    (hz0Lo : (1 / 256 : ℚ) ≤ |numerical32 (zLatent.get ⟨0, cfg.latentDimPos⟩).value|) :
    (1 / 5000 : ℚ) ≤
      |numerical32 ((buildControlFeatures cfg zLatent).get ⟨0, cfg.controlDimPos⟩)| := by
  have hEq : (buildControlFeatures cfg zLatent).get ⟨0, cfg.controlDimPos⟩ =
      (Bounded32.project controlLatentRange
        ((zLatent.get ⟨0, cfg.latentDimPos⟩).value.mul controlLatentScale32)).value := by
    change (Vector.ofFn (controlFeatureEntry cfg zLatent))[0]'cfg.controlDimPos = _
    rw [Vector.getElem_ofFn]
    simp only [controlFeatureEntry, cfg.latentDimPos, ↓reduceDIte]
  rw [hEq]
  set z0 := (zLatent.get ⟨0, cfg.latentDimPos⟩).value
  have hz0F : z0.Finite := (zLatent.get ⟨0, cfg.latentDimPos⟩).legal.1
  have hz0B : |numerical32 z0| ≤ 1 := by
    have hC := (zLatent.get ⟨0, cfg.latentDimPos⟩).legal
    have hLoV : numerical32 unitSigned.lower = -1 := by
      change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num
    have h1 := (numerical32_order _ _ unitSigned.lowerFinite hC.1).mpr hC.2.1
    have h2 := (numerical32_order _ _ hC.1 unitSigned.upperFinite).mpr hC.2.2
    have hHiV : numerical32 unitSigned.upper = 1 := binary32_one_numerical
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hScF : controlLatentScale32.Finite := by decide
  have hScV : numerical32 controlLatentScale32 = 1 / 16 := by
    change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num
  have hMF : (z0.mul controlLatentScale32).Finite :=
    b32_mul_finite_of_abs_le z0 controlLatentScale32 hz0F hScF (by
      rw [abs_mul, hScV]; norm_num; linarith)
  have hMLo : (1 / 5000 : ℚ) ≤ |numerical32 (z0.mul controlLatentScale32)| := by
    have hCP : numerical32 (⟨0x39800000⟩ : Binary32) = 1 / 4096 := by
      change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-35 : Int) = 1 / 4096; norm_num
    have hCN : numerical32 (⟨0xb9800000⟩ : Binary32) = -(1 / 4096) := by
      change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-35 : Int) = -(1 / 4096); norm_num
    have hP : numerical32 (⟨0x39800000⟩ : Binary32) ≤
        |numerical32 z0 * numerical32 controlLatentScale32| := by
      rw [hCP, abs_mul, hScV, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 16)]; linarith
    have hB := b32_mul_abs_ge_exact z0 controlLatentScale32
      ⟨0x39800000⟩ ⟨0xb9800000⟩ hz0F hScF hMF (by decide) (by decide)
      (by rw [hCP, hCN]) hP
    rw [hCP] at hB; linarith
  have hMHi : |numerical32 (z0.mul controlLatentScale32)| ≤ 1 / 16 := by
    have hLoV : numerical32 controlLatentRange.lower = -1 / 16 := by
      change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -1 / 16; norm_num
    have hHiV : numerical32 controlLatentRange.upper = 1 / 16 := by
      change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num
    have hB := b32_mul_abs_le_exact z0 controlLatentScale32
      controlLatentRange.upper controlLatentRange.lower hz0F hScF hMF (by decide) (by decide)
      (by rw [hLoV, hHiV]; ring)
      (by rw [hHiV, abs_mul, hScV, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 16)]; linarith)
    rw [hHiV] at hB; exact hB
  have hCont : controlLatentRange.Contains (z0.mul controlLatentScale32) := by
    have hLoV : numerical32 controlLatentRange.lower = -1 / 16 := by
      change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -1 / 16; norm_num
    have hHiV : numerical32 controlLatentRange.upper = 1 / 16 := by
      change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num
    have hB := abs_le.mp hMHi
    exact ⟨hMF, (numerical32_order _ _ controlLatentRange.lowerFinite hMF).mp (by linarith),
      (numerical32_order _ _ hMF controlLatentRange.upperFinite).mp (by linarith)⟩
  unfold Bounded32.project; dsimp only
  rw [controlLatentRange.saturate_identity _ hCont]; exact hMLo

private theorem step_exists_projection {maxTokens maxScalars signalCount : Nat}
    (cfg : AgentConfig) (state : State cfg)
    (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask cfg.maxActions) (signals : Vector Binary32 signalCount) :
    let fwd := (encodeAndForwardCosted cfg state obs).val
    let out := Acorn.V2.Agent.step cfg state obs reward mask signals
    ∃ (sel : Acorn.RealSwiftTd.ActionSelection cfg.maxActions × Acorn.Rng.Xoshiro256)
      (tgt : Acorn.V2.LatentActionModel.UnitProb),
      fwd.controlFeats.get ⟨cfg.latentDim, by unfold AgentConfig.controlDim; omega⟩ =
        Binary32.one ∧
      (∀ j : Fin cfg.latentDim,
        controlLatentRange.Contains
          (fwd.controlFeats.get ⟨j.val, by unfold AgentConfig.controlDim; omega⟩)) ∧
      out.2.1.control = (state.control.step
        { features := fwd.controlFeats
          mask := mask
          action := sel.1.action
          reward := reward
          gamma := cfg.sarsaCfg.td.gamma.value
          targetProb := tgt.value
          behaviorProb := sel.1.behaviorProb.value }).1 ∧
      out.2.1.prevStep =
        some ⟨fwd.rtuFeatsFinite, fwd.zLatent, sel.1.action, sel.1.behaviorProb, tgt,
          v2OptionTargetProbs cfg sel.1.action⟩ := by
  have h := step_uniform_projection_of cfg state obs reward mask signals
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl
  exact ⟨_, _, h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩

private theorem control_ne_of_projections (w : WireInterface) (seed : UInt64)
    (mask : ActionMask w.iface.maxActions) (reward : Binary32)
    (ctrlTok ctrlEmpty : Acorn.RealSwiftTd.RealSwiftSarsaState
      (AgentConfig.forWire w).sarsaCfg (AgentConfig.forWire w).controlDim
      (AgentConfig.forWire w).maxActions)
    (featsTok featsEmpty : Vector Binary32 (AgentConfig.forWire w).controlDim)
    (aTok aEmpty : Fin w.iface.maxActions.word.toNat)
    (tpTok bpTok tpEmpty bpEmpty : Binary32)
    (hTokBias : featsTok.get ⟨(AgentConfig.forWire w).latentDim,
      by unfold AgentConfig.controlDim; omega⟩ = Binary32.one)
    (hTokLat : ∀ j : Fin (AgentConfig.forWire w).latentDim,
      controlLatentRange.Contains
        (featsTok.get ⟨j.val, by unfold AgentConfig.controlDim; omega⟩))
    (hEmptyBias : featsEmpty.get ⟨(AgentConfig.forWire w).latentDim,
      by unfold AgentConfig.controlDim; omega⟩ = Binary32.one)
    (hEmptyLat : ∀ j : Fin (AgentConfig.forWire w).latentDim,
      controlLatentRange.Contains
        (featsEmpty.get ⟨j.val, by unfold AgentConfig.controlDim; omega⟩))
    (hCtrlTok : ctrlTok = ((State.initial (AgentConfig.forWire w) seed).control.step
      { features := featsTok
        mask := mask
        action := aTok
        reward := reward
        gamma := (AgentConfig.forWire w).sarsaCfg.td.gamma.value
        targetProb := tpTok
        behaviorProb := bpTok }).1)
    (hCtrlEmpty : ctrlEmpty = ((State.initial (AgentConfig.forWire w) seed).control.step
      { features := featsEmpty
        mask := mask
        action := aEmpty
        reward := reward
        gamma := (AgentConfig.forWire w).sarsaCfg.td.gamma.value
        targetProb := tpEmpty
        behaviorProb := bpEmpty }).1)
    (hPhiTok0 : (1 / 5000 : ℚ) ≤
      |numerical32 (featsTok.get ⟨0, (AgentConfig.forWire w).controlDimPos⟩)|)
    (hPhiEmpty0 :
      featsEmpty.get ⟨0, (AgentConfig.forWire w).controlDimPos⟩ = Binary32.zero) :
    ctrlTok ≠ ctrlEmpty := by
  intro hCtrlEq
  let cfg := AgentConfig.forWire w
  have hTrTok := wireStep_control_slot0_trace (w := w) seed featsTok
    hTokLat hTokBias mask aTok reward tpTok bpTok
  have hTrEmpty := wireStep_control_slot0_trace (w := w) seed featsEmpty
    hEmptyLat hEmptyBias mask aEmpty reward tpEmpty bpEmpty
  let aTok' : Fin cfg.maxActions.word.toNat := ⟨aTok.val, aTok.isLt⟩
  have hZTokPos : 0 < |numerical32
      (((ctrlTok.heads.get aTok').slots.get ⟨0, cfg.controlDimPos⟩).z.value)| := by
    rw [hCtrlTok]; exact hTrTok.2.2 hPhiTok0
  have hZEmpty0 : numerical32
      (((ctrlEmpty.heads.get aTok').slots.get ⟨0, cfg.controlDimPos⟩).z.value) = 0 := by
    rw [hCtrlEmpty]
    by_cases hSameA : aTok = aEmpty
    · subst hSameA; exact hTrEmpty.2.1 hPhiEmpty0
    · exact hTrEmpty.1 aTok (fun hEq => hSameA hEq)
  have hSame : ((ctrlTok.heads.get aTok').slots.get ⟨0, cfg.controlDimPos⟩).z.value =
      ((ctrlEmpty.heads.get aTok').slots.get ⟨0, cfg.controlDimPos⟩).z.value := by
    rw [hCtrlEq]
  rw [hSame, hZEmpty0, abs_zero] at hZTokPos
  linarith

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
