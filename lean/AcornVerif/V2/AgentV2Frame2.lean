module

public import AcornPrimitives.RealSwiftTd
public import AcornContracts.Wire.Session
public import AcornVerif.V2.RealSwiftTd
public import AcornContractsVerif.Targets.TrackBRung
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace AcornVerif.V2.AgentV2Frame2

open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint Acorn.Wire
open Acorn.RealSwiftTd
open Float.Model (Format UnpackedFloat)
open Float.Model.UnpackedFloat
open AcornVerif.CurrentFloat AcornVerif.CurrentPower AcornVerif.CurrentArithmetic
open AcornVerif.CurrentOrder AcornVerif.CurrentOperations AcornVerif.CurrentDivision
open AcornVerif.CurrentRounding AcornVerif.CurrentPortable AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung

def binaryProbeInterface : PolyInterface := ⟨⟨2, by decide⟩, 0, 0, 0⟩
def binaryProbeWireInterface : WireInterface :=
  ⟨binaryProbeInterface, by decide, by decide, by decide, by decide⟩
def binaryProbePercept (reward : Binary32) : PolyPercept binaryProbeInterface :=
  ⟨⟨[], by decide, #v[], #v[]⟩, ActionMask.all binaryProbeInterface.maxActions, reward, #v[]⟩
def otherFin2 (a : Fin 2) : Fin 2 := ⟨1 - a.val, by omega⟩
theorem otherFin2_ne (a : Fin 2) : otherFin2 a ≠ a := fun h => by
  have hv := congrArg Fin.val h; dsimp only [otherFin2] at hv; omega
theorem otherFin2_other (a : Fin 2) : otherFin2 (otherFin2 a) = a :=
  Fin.ext (by dsimp only [otherFin2]; omega)
theorem fin2_eq_or_eq_other (a b : Fin 2) : b = a ∨ b = otherFin2 a := by
  have ha := a.isLt; have hb := b.isLt
  by_cases h : b.val = a.val
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext (by dsimp only [otherFin2]; omega))
theorem relabelPolyPercept_binaryProbe (σ : PolyObsRelabel binaryProbeInterface)
    (p : PolyPercept binaryProbeInterface) : relabelPolyPercept σ p = p := by
  rcases p with ⟨⟨toks, hToks, scals, mask⟩, avail, rew, sigs⟩
  have hNil : toks = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hToks)
  subst hNil
  simp only [relabelPolyPercept, relabelStructuredObs, relabelTokens, permuteList, List.map_nil]
  congr 1
  · congr 1 <;> (apply Vector.ext; intro i hi; change i < 0 at hi; omega)
  · apply Vector.ext; intro i hi; change i < 0 at hi; omega
def binaryProbeWorld (target : Fin 2) : PolyWorld binaryProbeInterface where
  State := ℕ × Bool
  step s a := if s.1 = 0 then (1, decide (a.val = target.val)) else (s.1 + 1, false)
  percept s :=
    if s.1 = 1 then binaryProbePercept (if s.2 then Binary32.one else Binary32.one.negate)
    else binaryProbePercept Binary32.zero
def binaryProbeClass : PolyWorldClass binaryProbeInterface :=
  ⟨Fin 2, binaryProbeWorld, fun _ => (0, false)⟩
theorem binaryProbeWorld_inj {i₁ i₂ : Fin 2}
    (hw : binaryProbeWorld i₁ = binaryProbeWorld i₂) : i₁ = i₂ := by
  have hStep := eq_of_heq (PolyWorld.mk.inj hw).2.1
  have hEv : decide ((0 : Nat) = i₁.val) = decide ((0 : Nat) = i₂.val) :=
    congrArg Prod.snd (congrFun (congrFun hStep (0, false)) ⟨0, by decide⟩)
  have h1 := i₁.isLt; have h2 := i₂.isLt; apply Fin.ext
  by_cases hi1 : i₁.val = 0
  · rw [hi1, decide_eq_true rfl] at hEv; have hi2 := of_decide_eq_true hEv.symm; omega
  · rw [decide_eq_false (by omega)] at hEv
    have hi2 : 0 ≠ i₂.val := of_decide_eq_false hEv.symm; omega
theorem binaryProbeWorld_state_fst (target : Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface) (agent : PolyAgent binaryProbeInterface) :
    ∀ t : ℕ, (PolyKernel.stateAt
        (permutePolyWorld π (relabelPolyWorld σ (binaryProbeWorld target)))
        agent (0, false) t).1 = t
  | 0 => rfl
  | t + 1 => by
    let w := permutePolyWorld π (relabelPolyWorld σ (binaryProbeWorld target))
    have ih := binaryProbeWorld_state_fst target π σ agent t
    change (if (PolyKernel.stateAt w agent (0, false) t).1 = 0
      then (1, decide ((π.invFun (PolyKernel.actionAt w agent (0, false) t)).val = target.val))
      else ((PolyKernel.stateAt w agent (0, false) t).1 + 1, false)).1 = t + 1
    rw [ih]; cases t <;> rfl
theorem binaryProbeWorld_raw_state_fst (target : Fin 2) (agent : PolyAgent binaryProbeInterface) :
    ∀ t : ℕ, (PolyKernel.stateAt (binaryProbeWorld target) agent (0, false) t).1 = t
  | 0 => rfl
  | t + 1 => by
    let w := binaryProbeWorld target; have ih := binaryProbeWorld_raw_state_fst target agent t
    change (if (PolyKernel.stateAt w agent (0, false) t).1 = 0
      then (1, decide ((PolyKernel.actionAt w agent (0, false) t).val = target.val))
      else ((PolyKernel.stateAt w agent (0, false) t).1 + 1, false)).1 = t + 1
    rw [ih]; cases t <;> rfl
private theorem bounded32_eq_of_val {r : Interval32} {a b : Bounded32 r} (h : a.value = b.value) :
    a = b := by cases a; cases b; cases h; rfl
private theorem vec_get_replicate {α : Type} {n : Nat} (a : α) (i : Fin n) :
    (Vector.replicate n a).get i = a := Vector.getElem_replicate i.isLt
private theorem vec_get_map {α β : Type} {n : Nat} (f : α → β) (v : Vector α n) (i : Fin n) :
    (v.map f).get i = f (v.get i) := Vector.getElem_map f i.isLt
private theorem vec_get_set_self {α : Type} {n : Nat} (v : Vector α n) (a : α) (i : Fin n) :
    (v.set i.val a i.isLt).get i = a := Vector.getElem_set_self i.isLt
private theorem vec_get_set_ne {α : Type} {n : Nat} (v : Vector α n) (a : α) (i j : Fin n)
    (h : j ≠ i) : (v.set i.val a i.isLt).get j = v.get j :=
  Vector.getElem_set_ne (hi := i.isLt) (hj := j.isLt) (fun he => h (Fin.ext he.symm))
private theorem vec_get_mapFinIdx {α β : Type} {n : Nat} (v : Vector α n)
    (f : (k : Nat) → α → k < n → β) (i : Fin n) :
    (v.mapFinIdx f).get i = f i.val (v.get i) i.isLt := Vector.getElem_mapFinIdx i.isLt
private theorem binary32_negOne_finite : Binary32.one.negate.Finite := by decide
private theorem binary32_negOne_numerical : numerical32 Binary32.one.negate = -1 := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num
private theorem binary32_eq_of_numerical_nonzero (x y : Binary32)
    (hx : x.Finite) (hy : y.Finite) (hEq : numerical32 x = numerical32 y)
    (hNe : numerical32 x ≠ 0) : x = y := by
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
      simp [Binary32.negative, hZ]; omega
    · have hN : ((u.bits &&& 0x80000000 : UInt32).toNat) ≠ 0 := fun h0 => hZ (UInt32.toNat.inj h0)
      rw [hS] at hN; simp [Binary32.negative, hZ]; omega
  cases x with | mk xb => cases y with | mk yb =>
  congr 1; apply UInt32.toNat.inj
  have hEqD : xb.toNat / 2 ^ 31 = yb.toNat / 2 ^ 31 := by rw [hDiv ⟨xb⟩, hDiv ⟨yb⟩, hSM.1]
  have hEqM : xb.toNat % 2 ^ 31 = yb.toNat % 2 ^ 31 := by rw [hMod ⟨xb⟩, hMod ⟨yb⟩, hSM.2]
  omega
private theorem op32_finite_of_dyadic (opM : UnpackedFloat → UnpackedFloat → UnpackedFloat)
    (left right res : Binary32) (hl : left.Finite) (hr : right.Finite) (exactVal : ℚ)
    (hBound : |exactVal| ≤ 64)
    (hOp : ModelNormalized Format.binary32 (opM (decoded32 left) (decoded32 right)) ∧
      |unpackedValue (opM (decoded32 left) (decoded32 right)) - exactVal| ≤ 1)
    (hDecEq : decoded32 res = unpack Format.binary32 (pack Format.binary32
      (opM (Float32.Model.ofBits left.bits).unpack (Float32.Model.ofBits right.bits).unpack))) :
    res.Finite := by
  have hFits : ModelFits Format.binary32 (opM (decoded32 left) (decoded32 right)) :=
    model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hOp.1) 7 (by decide)
      (by have hT := abs_add_le (unpackedValue (opM (decoded32 left) (decoded32 right)) - exactVal)
            exactVal; rw [sub_add_cancel] at hT; norm_num; linarith [hOp.2])
  have hDec : unpack Format.binary32 (pack Format.binary32
      (opM (Float32.Model.ofBits left.bits).unpack (Float32.Model.ofBits right.bits).unpack)) =
      opM (decoded32 left) (decoded32 right) := by
    rw [model_ofBits32_decoded left hl, model_ofBits32_decoded right hr]
    exact model_unpack_pack_normalized _ _ hOp.1 hFits
  exact (model_decoded32_finite res).mp (by
    rw [hDecEq, hDec]; exact model_normalized_finite _ _ hOp.1)
private theorem b32_decoded_norm (x : Binary32) (hx : x.Finite) :
    ModelNormalized Format.binary32 (decoded32 x) :=
  (model_unpack_format Format.binary32 (by decide) x.bits.toBitVec
    ((model_decoded32_finite x).mpr hx)).1
private theorem binary32_mul_finite_of_abs_le (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x * numerical32 y| ≤ 64) : (x.mul y).Finite := by
  have hOp := model_mul_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) 6 (by norm_num [numerical32] at hB ⊢; exact hB)
  exact op32_finite_of_dyadic (UnpackedFloat.mul Format.binary32) x y (x.mul y) hx hy _ hB
    ⟨hOp.1, le_trans hOp.2 (by norm_num [Format.mantissaBits, Format.minExponent])⟩ rfl
private theorem binary32_add_finite_of_abs_le (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x + numerical32 y| ≤ 64) : (x.add y).Finite := by
  have hOp := model_add_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) 6 (by norm_num [numerical32] at hB ⊢; exact hB)
  exact op32_finite_of_dyadic (UnpackedFloat.add Format.binary32) x y (x.add y) hx hy _ hB
    ⟨hOp.1, le_trans hOp.2 (by norm_num [Format.mantissaBits, Format.minExponent])⟩ rfl
private theorem binary32_sub_finite_of_abs_le (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x - numerical32 y| ≤ 64) : (x.sub y).Finite := by
  have hOp := model_sub_dyadic_local Format.binary32 (decoded32 x) (decoded32 y)
    (b32_decoded_norm x hx) (b32_decoded_norm y hy) 6 (by norm_num [numerical32] at hB ⊢; exact hB)
  exact op32_finite_of_dyadic (UnpackedFloat.sub Format.binary32) x y (x.sub y) hx hy _ hB
    ⟨hOp.1, le_trans hOp.2 (by norm_num [Format.mantissaBits, Format.minExponent])⟩ rfl
private theorem binary32_mul_zero_right (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical32 y = 0) : (x.mul y).Finite ∧ numerical32 (x.mul y) = 0 := by
  have hF := binary32_mul_finite_of_abs_le x y hx hy (by rw [hy0]; norm_num)
  have hR := binary32_mul_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hR; exact ⟨hF, by exact_mod_cast hR⟩
private theorem binary32_mul_zero_left (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical32 x = 0) : (x.mul y).Finite ∧ numerical32 (x.mul y) = 0 := by
  have hF := binary32_mul_finite_of_abs_le x y hx hy (by rw [hx0]; norm_num)
  have hR := binary32_mul_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR; exact ⟨hF, by exact_mod_cast hR⟩
theorem binary32_add_zero_right (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical32 y = 0) (hxB : |numerical32 x| ≤ 64) :
    (x.add y).Finite ∧ numerical32 (x.add y) = numerical32 x := by
  have hF := binary32_add_finite_of_abs_le x y hx hy (by rw [hy0, add_zero]; exact hxB)
  have hR := binary32_add_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, add_zero, roundNearestEven_exact32 x hx] at hR
  exact ⟨hF, by exact_mod_cast hR⟩
private theorem binary32_add_zero_left (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical32 x = 0) (hyB : |numerical32 y| ≤ 64) :
    (x.add y).Finite ∧ numerical32 (x.add y) = numerical32 y := by
  have hF := binary32_add_finite_of_abs_le x y hx hy (by rw [hx0, zero_add]; exact hyB)
  have hR := binary32_add_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_add, roundNearestEven_exact32 y hy] at hR
  exact ⟨hF, by exact_mod_cast hR⟩
private theorem binary32_sub_zero_right (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical32 y = 0) (hxB : |numerical32 x| ≤ 64) :
    (x.sub y).Finite ∧ numerical32 (x.sub y) = numerical32 x := by
  have hF := binary32_sub_finite_of_abs_le x y hx hy (by rw [hy0, sub_zero]; exact hxB)
  have hR := binary32_sub_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, sub_zero, roundNearestEven_exact32 x hx] at hR
  exact ⟨hF, by exact_mod_cast hR⟩
private theorem binary32_mul_sign_exact (s x : Binary32) (hs : s.Finite) (hx : x.Finite)
    (hsVal : numerical32 s = 1 ∨ numerical32 s = -1) (hxB : |numerical32 x| ≤ 64) :
    (s.mul x).Finite ∧ numerical32 (s.mul x) = numerical32 s * numerical32 x := by
  have hF := binary32_mul_finite_of_abs_le s x hs hx
    (by rcases hsVal with h1 | h1 <;> rw [h1] <;> simpa)
  have hR := binary32_mul_roundNearestEven s x hs hx hF
  rcases hsVal with h1 | h1 <;> rw [h1] at hR ⊢
  · simp only [Rat.cast_one, one_mul, roundNearestEven_exact32 x hx] at hR
    exact ⟨hF, by rw [one_mul]; exact_mod_cast hR⟩
  · simp only [Rat.cast_neg, Rat.cast_one, neg_one_mul, roundNearestEven_neg,
      roundNearestEven_exact32 x hx] at hR
    exact ⟨hF, by rw [neg_one_mul]; exact_mod_cast hR⟩
private theorem binary32_mul_one_right (x : Binary32) (hx : x.Finite) (hxB : |numerical32 x| ≤ 64) :
    (x.mul .one).Finite ∧ numerical32 (x.mul .one) = numerical32 x := by
  have hF := binary32_mul_finite_of_abs_le x .one hx binary32_one_finite
    (by rw [binary32_one_numerical, mul_one]; exact hxB)
  have hR := binary32_mul_roundNearestEven x .one hx binary32_one_finite hF
  rw [binary32_one_numerical, Rat.cast_one, mul_one, roundNearestEven_exact32 x hx] at hR
  exact ⟨hF, by exact_mod_cast hR⟩
private theorem binary64_mul_zero_left (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) : (x.mul y).Finite ∧ numerical64 (x.mul y) = 0 := by
  have hF := (binary64_mul_finite_error x y hx hy (by rw [hx0]; norm_num)).1
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  rw [hx0, Rat.cast_zero, zero_mul, roundNearestEven_zero] at hR; exact ⟨hF, by exact_mod_cast hR⟩
private theorem binary64_mul_zero_right (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hy0 : numerical64 y = 0) : (x.mul y).Finite ∧ numerical64 (x.mul y) = 0 := by
  have hF := (binary64_mul_finite_error x y hx hy (by rw [hy0]; norm_num)).1
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  rw [hy0, Rat.cast_zero, mul_zero, roundNearestEven_zero] at hR; exact ⟨hF, by exact_mod_cast hR⟩
private theorem binary64_add_zero_zero (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) (hy0 : numerical64 y = 0) :
    (x.add y).Finite ∧ numerical64 (x.add y) = 0 := by
  have hF := (binary64_add_finite_error x y hx hy (by rw [hx0, hy0]; norm_num)).1
  have hR := binary64_add_roundNearestEven x y hx hy hF
  rw [hx0, hy0, Rat.cast_zero, add_zero, roundNearestEven_zero] at hR
  exact ⟨hF, by exact_mod_cast hR⟩
private theorem narrow_zero_of_numerical (y : Binary64) (hy : y.Finite) (hy0 : numerical64 y = 0) :
    (Conversion.narrow y).Finite ∧ numerical32 (Conversion.narrow y) = 0 := by
  have hF := narrow_finite_of_abs_lt y hy (by rw [hy0]; norm_num)
  have hR := narrow_roundNearestEven y hy hF
  rw [hy0, Rat.cast_zero, roundNearestEven_zero] at hR; exact ⟨hF, by exact_mod_cast hR⟩
private theorem narrow_error_unit (y : Binary64) (hy : y.Finite) (hB : |numerical64 y| ≤ 1) :
    (Conversion.narrow y).Finite ∧
      |numerical32 (Conversion.narrow y) - numerical64 y| ≤ 1 / 16777216 := by
  have hF : (Conversion.narrow y).Finite := narrow_finite_of_abs_lt y hy (by
    have hR : |(numerical64 y : ℝ)| ≤ 1 := by exact_mod_cast hB
    have hBig : (1 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by norm_num
    linarith)
  have hR := narrow_roundNearestEven y hy hF
  have hHalf := roundNearestEven_half_ulp Format.binary32 (numerical64 y : ℝ)
  have hU := ulp_mono Format.binary32 (abs_nonneg _)
    (by norm_num; exact_mod_cast hB : |(numerical64 y : ℝ)| ≤ (2 : ℝ) ^ (0 : Int))
  rw [ulp_abs, ulp_zpow] at hU
  norm_num [Format.targetExponent, Format.mantissaBits, Format.minExponent] at hU
  have hErrR : |((numerical32 (Conversion.narrow y) : ℚ) : ℝ) - (numerical64 y : ℝ)| ≤
      1 / 16777216 := by rw [hR]; linarith
  exact ⟨hF, (Rat.cast_le (K := ℝ)).mp (by push_cast; exact hErrR)⟩
private theorem dotReduce32_zero_widen {dim : Nat} (lhs rhs : Fin dim → Binary32)
    (hL : ∀ i : Fin dim, (lhs i).Finite ∧ numerical32 (lhs i) = 0)
    (hR : ∀ i : Fin dim, (rhs i).Finite) :
    ((dotReduce32Costed fun i =>
      (Conversion.widen (lhs i)).mul (Conversion.widen (rhs i))).val).Finite
    ∧ numerical32 (dotReduce32Costed fun i =>
        (Conversion.widen (lhs i)).mul (Conversion.widen (rhs i))).val = 0 := by
  let term : Fin dim → Binary64 :=
    fun i => (Conversion.widen (lhs i)).mul (Conversion.widen (rhs i))
  have hZero : ∀ i : Fin dim, (term i).Finite ∧ numerical64 (term i) = 0 := fun i =>
    binary64_mul_zero_left _ _ (Conversion.widen_finite _ (hL i).1)
      (Conversion.widen_finite _ (hR i)) (by rw [numerical_widen_exact _ (hL i).1, (hL i).2])
  have hFold : ∀ (xs : List (Fin dim)) (acc : Binary64), acc.Finite → numerical64 acc = 0 →
      (xs.foldl (fun a idx => a.add (term idx)) acc).Finite ∧
        numerical64 (xs.foldl (fun a idx => a.add (term idx)) acc) = 0 := by
    intro xs; induction xs with
    | nil => intro acc hF h0; exact ⟨hF, h0⟩
    | cons x rest ih =>
      intro acc hF h0
      have hS := binary64_add_zero_zero acc (term x) hF (hZero x).1 h0 (hZero x).2
      exact ih _ hS.1 hS.2
  have h64 := hFold (List.finRange dim) (Binary64.ofUInt64 0) binary64_zero_finite
    binary64_zero_numerical
  simp only [dotReduce32Costed, dotReduce64Costed, CostedWith.bind_val, CostedWith.finRange_val,
    CostedWith.foldl_val, CostedWith.op_val]
  exact narrow_zero_of_numerical _ h64.1 h64.2
private theorem tdError_exact_of_zero_boot_vOld (r gamma boot vOld : Binary32)
    (hr : r.Finite) (hrB : |numerical32 r| ≤ 4) (hBootF : boot.Finite)
    (hBoot0 : numerical32 boot = 0) (hvOldF : vOld.Finite) (hvOld0 : numerical32 vOld = 0) :
    (tdError r gamma boot vOld).Finite ∧
      numerical32 (tdError r gamma boot vOld) = numerical32 r := by
  unfold tdError
  have hGF := (Acorn.Poly.unitInterval.saturate_contains gamma).1
  set gn := (Conversion.widen (Acorn.Poly.unitInterval.saturate gamma)).mul (Conversion.widen boot)
  have hMul := binary64_mul_zero_right _ _ (Conversion.widen_finite _ hGF)
    (Conversion.widen_finite _ hBootF) (by rw [numerical_widen_exact _ hBootF, hBoot0])
  have hWrF := Conversion.widen_finite r hr
  have hAddF := (binary64_add_finite_error _ gn hWrF hMul.1 (by
    rw [numerical_widen_exact r hr, hMul.2, add_zero]; linarith)).1
  have hAddR := binary64_add_roundNearestEven _ gn hWrF hMul.1 hAddF
  rw [hMul.2, Rat.cast_zero, add_zero, roundNearestEven_exact64 _ hWrF] at hAddR
  have hAddN : numerical64 ((Conversion.widen r).add gn) = numerical32 r := by
    rw [show numerical64 ((Conversion.widen r).add gn) = numerical64 (Conversion.widen r) by
      exact_mod_cast hAddR, numerical_widen_exact r hr]
  have hWvF := Conversion.widen_finite vOld hvOldF
  set diff64 := ((Conversion.widen r).add gn).sub (Conversion.widen vOld)
  have hSubF := (binary64_sub_finite_error _ _ hAddF hWvF (by
    rw [hAddN, numerical_widen_exact vOld hvOldF, hvOld0, sub_zero]; linarith)).1
  have hSubR := binary64_sub_roundNearestEven _ _ hAddF hWvF hSubF
  rw [numerical_widen_exact vOld hvOldF, hvOld0, Rat.cast_zero, sub_zero,
    roundNearestEven_exact64 _ hAddF] at hSubR
  have hSubN : numerical64 diff64 = numerical32 r := by
    rw [show numerical64 diff64 = numerical64 ((Conversion.widen r).add gn) by
      exact_mod_cast hSubR, hAddN]
  have hNarF : (Conversion.narrow diff64).Finite := narrow_finite_of_abs_lt diff64 hSubF (by
    rw [hSubN]; have hrR : |(numerical32 r : ℝ)| ≤ 4 := by exact_mod_cast hrB
    have hBig : (4 : ℝ) < (2 - (2 : ℝ) ^ (-24 : Int)) * (2 : ℝ) ^ (127 : Int) := by norm_num
    linarith)
  have hNarR := narrow_roundNearestEven diff64 hSubF hNarF
  rw [hSubN, roundNearestEven_exact32 r hr] at hNarR; exact ⟨hNarF, by exact_mod_cast hNarR⟩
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
private theorem projectSymmetric_eq_of_abs_le (domain : Symmetric32) (x : Binary32)
    (hx : x.Finite) (hLe : |numerical32 x| ≤ numerical32 domain.range.upper) :
    (Bounded32.projectSymmetric domain x).value = x :=
  domain.symmetric_project_identity x (symmetric32_contains_of_abs_le domain x hx hLe)
private theorem projSym_zero_eq (domain : Symmetric32) (x : Binary32)
    (hx : x.Finite) (hx0 : numerical32 x = 0) (hu : 0 ≤ numerical32 domain.range.upper) :
    (Bounded32.projectSymmetric domain x).value = x :=
  projectSymmetric_eq_of_abs_le domain x hx (by rw [hx0, abs_zero]; exact hu)
set_option maxRecDepth 8192 in
private theorem defaultControl_facts :
    defaultControlConfig.betaInitialAlpha.Finite ∧
    (⟨0x38000000⟩ : Binary32).key ≤ defaultControlConfig.betaInitialAlpha.key ∧
    defaultControlConfig.betaInitialAlpha.key ≤ (⟨0x38800000⟩ : Binary32).key ∧
    defaultControlConfig.betaInitial.value.less .zero = true ∧
    (⟨0xc2000000⟩ : Binary32).key ≤ defaultControlConfig.betaInitial.value.key ∧
    defaultControlConfig.betaInitial.value.key ≤ (⟨0x42000000⟩ : Binary32).key ∧
    (if Binary32.zero.less defaultControlConfig.betaInitialAlpha then
      defaultControlConfig.metaStep.value.div defaultControlConfig.betaInitialAlpha
    else .zero).Finite ∧
    Acorn.Poly.unitInterval.saturate (defaultControlConfig.eta.div defaultControlConfig.eta) =
      Binary32.one := by
  decide
private theorem defaultAlpha_bounds :
    defaultControlConfig.betaInitialAlpha.Finite ∧
      (1 : ℚ) / 32768 ≤ numerical32 defaultControlConfig.betaInitialAlpha ∧
      numerical32 defaultControlConfig.betaInitialAlpha ≤ 1 / 16384 := by
  have hC := defaultControl_facts
  have hLoW := normal_pos_word32_numerical 0x38000000 (by decide) (by decide)
  have hHiW := normal_pos_word32_numerical 0x38800000 (by decide) (by decide)
  have hLo := (numerical32_order ⟨0x38000000⟩ _ hLoW.1 hC.1).mpr hC.2.1
  have hHi := (numerical32_order _ ⟨0x38800000⟩ hC.1 hHiW.1).mpr hC.2.2.1
  rw [hLoW.2] at hLo; rw [hHiW.2] at hHi
  exact ⟨hC.1, by norm_num at hLo; exact hLo, by norm_num at hHi; exact hHi⟩
private theorem tieWindow_bounds :
    tieWindow.Finite ∧ 0 < numerical32 tieWindow ∧ numerical32 tieWindow ≤ 2 / 1000000 := by
  have h := normal_pos_word32_numerical Acorn.Constants.tie1e6Bits (by decide) (by decide)
  refine ⟨h.1, ?_, ?_⟩ <;> [change 0 < numerical32 ⟨Acorn.Constants.tie1e6Bits⟩;
    change numerical32 ⟨Acorn.Constants.tie1e6Bits⟩ ≤ 2 / 1000000] <;>
    (rw [h.2]; norm_num [Acorn.Constants.tie1e6Bits])
private theorem defaultEta_bounds :
    defaultControlConfig.eta.Finite ∧
      (9 : ℚ) / 100 ≤ numerical32 defaultControlConfig.eta ∧
      numerical32 defaultControlConfig.eta ≤ 11 / 100 := by
  have h := normal_pos_word32_numerical Acorn.Constants.eta01Bits (by decide) (by decide)
  refine ⟨h.1, ?_, ?_⟩ <;> [change (9 : ℚ) / 100 ≤ numerical32 ⟨Acorn.Constants.eta01Bits⟩;
    change numerical32 ⟨Acorn.Constants.eta01Bits⟩ ≤ 11 / 100] <;>
    (rw [h.2]; norm_num [Acorn.Constants.eta01Bits])
private theorem horizon100_upper_numerical : numerical32 horizon100Bound.range.upper = 100 :=
  (normal_pos_word32_numerical 0x42c80000 (by decide) (by decide)).2.trans (by norm_num)
private theorem trace1024_upper_numerical : numerical32 trace1024Bound.range.upper = 1024 :=
  (normal_pos_word32_numerical 0x44800000 (by decide) (by decide)).2.trans (by norm_num)
private theorem value1024_upper_numerical : numerical32 value1024Bound.range.upper = 1024 :=
  (normal_pos_word32_numerical 0x44800000 (by decide) (by decide)).2.trans (by norm_num)
private theorem defaultBetaInit_nonzero :
    numerical32 defaultControlConfig.betaInitial.value ≠ 0 := by
  have hL := defaultControl_facts.2.2.2.1
  rw [numerical32_less _ .zero defaultControlConfig.betaInitial.legal.1 binary32_zero_finite,
    binary32_zero_numerical] at hL
  exact ne_of_lt (of_decide_eq_true hL)
private theorem defaultBetaInit_abs_le :
    |numerical32 defaultControlConfig.betaInitial.value| ≤ 32 := by
  have hC := defaultControl_facts; have hFin := defaultControlConfig.betaInitial.legal.1
  have hHiW := normal_pos_word32_numerical 0x42000000 (by decide) (by decide)
  have hLoW : (⟨0xc2000000⟩ : Binary32).Finite ∧ numerical32 ⟨0xc2000000⟩ = -32 :=
    ⟨by decide, by change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-18 : Int) = -32; norm_num⟩
  have hLo := (numerical32_order ⟨0xc2000000⟩ _ hLoW.1 hFin).mpr hC.2.2.2.2.1
  have hHi := (numerical32_order _ ⟨0x42000000⟩ hFin hHiW.1).mpr hC.2.2.2.2.2.1
  rw [hLoW.2] at hLo; rw [hHiW.2] at hHi
  exact abs_le.mpr ⟨hLo, by norm_num at hHi; exact hHi⟩
def BiasBoundedFeatures (d : Nat) (B : ℚ) (phi : Vector Binary32 (d + 1)) : Prop :=
  (∀ j : Fin d, (phi.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).Finite ∧
    |numerical32 (phi.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)| ≤ B) ∧
  phi.get ⟨d, Nat.lt_succ_self d⟩ = Binary32.one
theorem BiasBoundedFeatures.allFinite {d : Nat} {B : ℚ} {phi : Vector Binary32 (d + 1)}
    (h : BiasBoundedFeatures d B phi) (i : Fin (d + 1)) : (phi.get i).Finite := by
  have hiLt := i.isLt
  by_cases hi : i.val < d
  · exact (h.1 ⟨i.val, hi⟩).1
  · rw [show i = ⟨d, Nat.lt_succ_self d⟩ from Fin.ext (by dsimp only; omega), h.2]
    exact binary32_one_finite
theorem BiasBoundedFeatures.abs_le_one {d : Nat} {B : ℚ} {phi : Vector Binary32 (d + 1)}
    (h : BiasBoundedFeatures d B phi) (hB1 : B ≤ 1) (i : Fin (d + 1)) :
    |numerical32 (phi.get i)| ≤ 1 := by
  have hiLt := i.isLt
  by_cases hi : i.val < d
  · exact le_trans (h.1 ⟨i.val, hi⟩).2 hB1
  · rw [show i = ⟨d, Nat.lt_succ_self d⟩ from Fin.ext (by dsimp only; omega), h.2,
      binary32_one_numerical]; norm_num
private theorem list_sum_finRange_succ {d : Nat} (f : Fin (d + 1) → ℚ) :
    ((List.finRange (d + 1)).map f).sum =
      ((List.finRange d).map fun j : Fin d => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).sum +
        f ⟨d, Nat.lt_succ_self d⟩ := by
  rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_map,
    List.map_singleton, List.sum_singleton]; rfl
private theorem list_sum_le_of_le {α : Type} (f : α → ℚ) (M : ℚ) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ M) : (xs.map f).sum ≤ (xs.length : ℚ) * M := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), h x List.mem_cons_self]
private theorem list_sum_abs_le {α : Type} (f : α → ℚ) (M : ℚ) (xs : List α)
    (h : ∀ x ∈ xs, |f x| ≤ M) : |(xs.map f).sum| ≤ (xs.length : ℚ) * M := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [abs_add_le (f x) (rest.map f).sum, h x List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
private theorem firstLoopSlot_initial_zeroDelta (delta vDelta decay : Binary32)
    (hDeltaF : delta.Finite) (hDelta0 : numerical32 delta = 0)
    (hvDeltaF : vDelta.Finite) (hvDelta0 : numerical32 vDelta = 0) (hDecayF : decay.Finite) :
    let res := firstLoopSlot defaultControlConfig delta vDelta decay .one
      (Slot.initial defaultControlConfig)
    numerical32 res.weight.value = 0 ∧ res.beta = defaultControlConfig.betaInitial ∧
    res.alpha = defaultControlConfig.betaInitialAlpha ∧ numerical32 res.z.value = 0 ∧
    numerical32 res.zDelta.value = 0 ∧ numerical32 res.deltaWeight.value = 0 := by
  unfold firstLoopSlot
  have hMag : (Binary32.one).magnitudeEq 0 = false := by decide
  have hUnit : b32NumericallyEqual .one .one = true := by decide
  simp only [hMag, hUnit, Bool.false_eq_true, ↓reduceIte, Slot.initial]
  have hDZ := binary32_mul_zero_right delta .zero hDeltaF binary32_zero_finite
    binary32_zero_numerical
  have hZV := binary32_mul_zero_left .zero vDelta binary32_zero_finite hvDeltaF
    binary32_zero_numerical
  set dw := (delta.mul .zero).sub (Binary32.zero.mul vDelta)
  have hDw := binary32_sub_zero_right _ _ hDZ.1 hZV.1 hZV.2 (by rw [hDZ.2]; norm_num)
  have hDw0 : numerical32 dw = 0 := hDw.2.trans hDZ.2
  set rawW := Binary32.zero.add dw
  have hRawW := binary32_add_zero_left .zero dw binary32_zero_finite hDw.1
    binary32_zero_numerical (by rw [hDw0]; norm_num)
  have hRawW0 : numerical32 rawW = 0 := hRawW.2.trans hDw0
  have hNextWVal := projSym_zero_eq defaultControlConfig.weightBound rawW hRawW.1 hRawW0 (by
    change 0 ≤ numerical32 horizon100Bound.range.upper; rw [horizon100_upper_numerical]; norm_num)
  have hNotClip : b32NumericallyEqual
      (Bounded32.projectSymmetric defaultControlConfig.weightBound rawW).value rawW = true := by
    rw [hNextWVal]; unfold b32NumericallyEqual; rw [Binary32.finite_not_nan _ hRawW.1]; simp
  simp only [hNotClip, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hME := binary32_sub_zero_right delta vDelta hDeltaF hvDeltaF hvDelta0
    (by rw [hDelta0]; norm_num)
  have hSrM := binary32_mul_zero_right _ (delta.sub vDelta)
    defaultControl_facts.2.2.2.2.2.2.1 hME.1 (hME.2.trans hDelta0)
  have hSrMP := binary32_mul_zero_right _ .zero hSrM.1 binary32_zero_finite binary32_zero_numerical
  have hStepB := binary32_add_zero_right defaultControlConfig.betaInitial.value _
    defaultControlConfig.betaInitial.legal.1 hSrMP.1 hSrMP.2
    (le_trans defaultBetaInit_abs_le (by norm_num))
  have hStepBEq := binary32_eq_of_numerical_nonzero _ _ hStepB.1
    defaultControlConfig.betaInitial.legal.1 hStepB.2
    (by rw [hStepB.2]; exact defaultBetaInit_nonzero)
  have hNextBeta : Bounded32.project defaultControlConfig.betaRange
      (defaultControlConfig.betaInitial.value.add
        (((if Binary32.zero.less defaultControlConfig.betaInitialAlpha then
            defaultControlConfig.metaStep.value.div defaultControlConfig.betaInitialAlpha
          else .zero).mul (delta.sub vDelta)).mul .zero)) =
      defaultControlConfig.betaInitial :=
    bounded32_eq_of_val (by
      change defaultControlConfig.betaRange.saturate _ = _; rw [hStepBEq]
      exact defaultControlConfig.betaRange.saturate_identity _
        defaultControlConfig.betaInitial.legal)
  have hNextAlpha : alphaAfter defaultControlConfig.betaInitial
      defaultControlConfig.betaInitialAlpha defaultControlConfig.betaInitial =
      defaultControlConfig.betaInitialAlpha := by unfold alphaAfter; simp only [↓reduceIte]
  have hZMul := binary32_mul_zero_left .zero decay binary32_zero_finite hDecayF
    binary32_zero_numerical
  have hTrNN : 0 ≤ numerical32 defaultControlConfig.traceBound.range.upper := by
    change 0 ≤ numerical32 trace1024Bound.range.upper; rw [trace1024_upper_numerical]; norm_num
  have hZVal := projSym_zero_eq defaultControlConfig.traceBound _ hZMul.1 hZMul.2 hTrNN
  have hDwVal := projSym_zero_eq defaultControlConfig.traceBound dw hDw.1 hDw0 hTrNN
  exact ⟨by rw [hNextWVal, hRawW0], hNextBeta, by rw [hNextBeta, hNextAlpha],
    by rw [hZVal, hZMul.2], binary32_zero_numerical, by rw [hDwVal, hDw0]⟩
private theorem b64_mul_nonneg (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hF : (x.mul y).Finite) (hNN : 0 ≤ numerical64 x * numerical64 y) :
    0 ≤ numerical64 (x.mul y) := by
  have hR := binary64_mul_roundNearestEven x y hx hy hF
  have hGR : (0 : ℝ) ≤ ((numerical64 (x.mul y) : ℚ) : ℝ) := by
    rw [hR]; exact roundNearestEven_nonneg Format.binary64 (by exact_mod_cast hNN)
  exact_mod_cast hGR
private theorem foldl_add64_nonneg_le {α : Type} (term : α → Binary64)
    (hT : ∀ x, (term x).Finite ∧ 0 ≤ numerical64 (term x)) :
    ∀ (xs : List α) (acc : Binary64), acc.Finite → 0 ≤ numerical64 acc →
      numerical64 acc + (xs.map fun i => numerical64 (term i)).sum +
        (xs.length : ℚ) * (1 / 137438953472) ≤ 1 →
      (xs.foldl (fun a idx => a.add (term idx)) acc).Finite ∧
      0 ≤ numerical64 (xs.foldl (fun a idx => a.add (term idx)) acc) ∧
      numerical64 (xs.foldl (fun a idx => a.add (term idx)) acc) ≤
        numerical64 acc + (xs.map fun i => numerical64 (term i)).sum +
          (xs.length : ℚ) * (1 / 137438953472)
  | [], acc, hF, h0, _ => by simp only [List.foldl_nil, List.map_nil, List.sum_nil, add_zero,
      List.length_nil, Nat.cast_zero, zero_mul]; exact ⟨hF, h0, le_rfl⟩
  | x :: rest, acc, hF, h0, hRoom => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at hRoom ⊢
    have hDist : ((rest.length : ℚ) + 1) * (1 / 137438953472) =
        (rest.length : ℚ) * (1 / 137438953472) + 1 / 137438953472 := by ring
    have hRestNN : 0 ≤ (rest.map fun i => numerical64 (term i)).sum := by
      clear hRoom hF h0 hDist; induction rest with
      | nil => simp
      | cons z zs ih => simp only [List.map_cons, List.sum_cons]; linarith [(hT z).2, ih]
    have hErrNN : (0 : ℚ) ≤ (rest.length : ℚ) * (1 / 137438953472) := by positivity
    have hx := hT x
    have hS := binary64_add_finite_error acc (term x) hF hx.1
      (by rw [abs_of_nonneg (by linarith [hx.2])]; linarith)
    have hSNN : 0 ≤ numerical64 (acc.add (term x)) := by
      have hR := binary64_add_roundNearestEven acc (term x) hF hx.1 hS.1
      have hGR : (0 : ℝ) ≤ ((numerical64 (acc.add (term x)) : ℚ) : ℝ) := by
        rw [hR]; exact roundNearestEven_nonneg Format.binary64
          (by exact_mod_cast (by linarith : (0 : ℚ) ≤ numerical64 acc + numerical64 (term x)))
      exact_mod_cast hGR
    have hSub := foldl_add64_nonneg_le term hT rest (acc.add (term x)) hS.1 hSNN
      (by linarith [(abs_le.mp hS.2).2, hDist])
    simp only [List.foldl_cons]
    exact ⟨hSub.1, hSub.2.1, by linarith [hSub.2.2, (abs_le.mp hS.2).2, hDist]⟩
private theorem rateSum_small_no_overshoot {d : Nat} {B : ℚ}
    (hd : d ≤ 1024) (_hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hDB : (d : ℚ) * B ^ 2 ≤ 1 / 4)
    (head : RealSwiftTdState defaultControlConfig (d + 1)) (phi : Vector Binary32 (d + 1))
    (hAlpha : ∀ i : Fin (d + 1), (head.slots.get i).alpha = defaultControlConfig.betaInitialAlpha)
    (hPhi : BiasBoundedFeatures d B phi) :
    let tau := (head.rateSumCosted phi).val
    tau.Finite ∧ tau.less .zero = false ∧ defaultControlConfig.eta.less tau = false := by
  have hAlphaB := defaultAlpha_bounds; have hEtaB := defaultEta_bounds
  let term : Fin (d + 1) → Binary64 := fun i =>
    (Conversion.widen (head.slots.get i).alpha).mul
      ((Conversion.widen (phi.get i)).mul (Conversion.widen (phi.get i)))
  have hTermProp : ∀ i : Fin (d + 1), (term i).Finite ∧ 0 ≤ numerical64 (term i) ∧
      numerical64 (term i) ≤
        numerical32 defaultControlConfig.betaInitialAlpha * (numerical32 (phi.get i)) ^ 2 +
          1 / 68719476736 := by
    intro i; have hFi := hPhi.allFinite i; have hAi := hPhi.abs_le_one hB1 i
    have hWF := Conversion.widen_finite _ hFi
    set sq64 := (Conversion.widen (phi.get i)).mul (Conversion.widen (phi.get i))
    have hSq := binary64_mul_finite_error _ _ hWF hWF (by
      rw [numerical_widen_exact _ hFi, abs_mul]; nlinarith [abs_nonneg (numerical32 (phi.get i))])
    have hSqNN := b64_mul_nonneg _ _ hWF hWF hSq.1 (mul_self_nonneg _)
    have hSqLe : numerical64 sq64 ≤ (numerical32 (phi.get i)) ^ 2 + 1 / 137438953472 := by
      have hE := hSq.2; rw [numerical_widen_exact _ hFi, ← sq] at hE; linarith [(abs_le.mp hE).2]
    have hAlFin : (head.slots.get i).alpha.Finite := by rw [hAlpha i]; exact hAlphaB.1
    have hAlF := Conversion.widen_finite _ hAlFin
    have hAlV : numerical64 (Conversion.widen (head.slots.get i).alpha) =
        numerical32 defaultControlConfig.betaInitialAlpha := by
      rw [hAlpha i, numerical_widen_exact _ hAlphaB.1]
    have hSq2 : numerical64 sq64 ≤ 2 := by have := abs_le.mp hAi; nlinarith
    have hProd := binary64_mul_finite_error _ sq64 hAlF hSq.1 (by
      rw [hAlV, abs_mul, abs_of_nonneg (by linarith [hAlphaB.2.1]), abs_of_nonneg hSqNN]
      nlinarith [hAlphaB.2.2])
    have hProdNN := b64_mul_nonneg _ sq64 hAlF hSq.1 hProd.1
      (by rw [hAlV]; exact mul_nonneg (by linarith [hAlphaB.2.1]) hSqNN)
    have hE := hProd.2; rw [hAlV] at hE
    exact ⟨hProd.1, hProdNN, by nlinarith [(abs_le.mp hE).2, hAlphaB.2.1, hAlphaB.2.2, hSqLe]⟩
  have hSumLe : ((List.finRange (d + 1)).map fun i => numerical64 (term i)).sum ≤ 1 / 8192 := by
    rw [list_sum_finRange_succ]
    have hLat := list_sum_le_of_le
      (fun j : Fin d => numerical64 (term ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
      (numerical32 defaultControlConfig.betaInitialAlpha * B ^ 2 + 1 / 68719476736)
      (List.finRange d) (fun j _ => by
        have hT := (hTermProp ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).2.2
        have hSqB : (numerical32 (phi.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) ^ 2 ≤ B ^ 2 := by
          have := abs_le.mp (hPhi.1 j).2; nlinarith
        nlinarith [hAlphaB.2.1])
    rw [List.length_finRange] at hLat
    have hBias := (hTermProp ⟨d, Nat.lt_succ_self d⟩).2.2
    rw [hPhi.2, binary32_one_numerical] at hBias
    have hdQ : (d : ℚ) ≤ 1024 := by exact_mod_cast hd
    have hMul : (d : ℚ) * (numerical32 defaultControlConfig.betaInitialAlpha * B ^ 2) ≤
        numerical32 defaultControlConfig.betaInitialAlpha * (1 / 4) := by
      have : (d : ℚ) * (numerical32 defaultControlConfig.betaInitialAlpha * B ^ 2) =
          numerical32 defaultControlConfig.betaInitialAlpha * ((d : ℚ) * B ^ 2) := by ring
      rw [this]; nlinarith [hAlphaB.2.1, hDB]
    nlinarith [hAlphaB.2.2]
  have hd1Q : ((d + 1 : Nat) : ℚ) ≤ 1025 := by exact_mod_cast (by omega : d + 1 ≤ 1025)
  set fold64 := (List.finRange (d + 1)).foldl (fun a idx => a.add (term idx)) (Binary64.ofUInt64 0)
  have hRes64 := foldl_add64_nonneg_le term (fun i => ⟨(hTermProp i).1, (hTermProp i).2.1⟩)
    (List.finRange (d + 1)) (Binary64.ofUInt64 0) binary64_zero_finite
    (by rw [binary64_zero_numerical]) (by
      rw [binary64_zero_numerical, zero_add, List.length_finRange]; nlinarith)
  rw [binary64_zero_numerical, zero_add, List.length_finRange] at hRes64
  have hTauEq : (head.rateSumCosted phi).val = Conversion.narrow fold64 := by
    simp [RealSwiftTdState.rateSumCosted, dotReduce32Costed, dotReduce64Costed, term, fold64,
      CostedWith.bind_val, CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val]
  rw [hTauEq]
  have hNar := narrow_error_unit fold64 hRes64.1
    (by rw [abs_of_nonneg hRes64.2.1]; nlinarith [hRes64.2.2, hSumLe])
  have hTauNN : 0 ≤ numerical32 (Conversion.narrow fold64) := by
    have hR := narrow_roundNearestEven fold64 hRes64.1 hNar.1
    have hGR : (0 : ℝ) ≤ ((numerical32 (Conversion.narrow fold64) : ℚ) : ℝ) := by
      rw [hR]; exact roundNearestEven_nonneg Format.binary32 (by exact_mod_cast hRes64.2.1)
    exact_mod_cast hGR
  have hTauLt : numerical32 (Conversion.narrow fold64) < numerical32 defaultControlConfig.eta := by
    nlinarith [(abs_le.mp hNar.2).2, hRes64.2.2, hSumLe, hEtaB.2.1]
  refine ⟨hNar.1, ?_, ?_⟩
  · rw [numerical32_less _ .zero hNar.1 binary32_zero_finite, binary32_zero_numerical]
    exact decide_eq_false (not_lt.mpr hTauNN)
  · rw [numerical32_less defaultControlConfig.eta _ hEtaB.1 hNar.1]
    exact decide_eq_false (not_lt.mpr (le_of_lt hTauLt))
def Step0Inv (d : Nat) (B : ℚ) (a0 : Fin 2)
    (s1 : RealSwiftSarsaState defaultSarsaConfig (d + 1) binaryProbeInterface.maxActions) : Prop :=
  numerical32 s1.vOld.value = 0 ∧ numerical32 s1.vDelta.value = 0 ∧
  (∀ i : Fin (d + 1),
    numerical32 ((s1.heads.get (otherFin2 a0)).slots.get i).weight.value = 0 ∧
    numerical32 ((s1.heads.get (otherFin2 a0)).slots.get i).z.value = 0) ∧
  (∀ i : Fin (d + 1), numerical32 ((s1.heads.get a0).slots.get i).weight.value = 0) ∧
  (∀ j : Fin d,
    |numerical32 ((s1.heads.get a0).slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).z.value| ≤
      (1 + 1 / 16777216) * numerical32 defaultControlConfig.betaInitialAlpha * B + 1 / 2 ^ 150) ∧
  numerical32 ((s1.heads.get a0).slots.get ⟨d, Nat.lt_succ_self d⟩).z.value =
    numerical32 defaultControlConfig.betaInitialAlpha
private theorem predictAll_zero_of_zero_weights {d : Nat}
    (st : RealSwiftSarsaState defaultSarsaConfig (d + 1) binaryProbeInterface.maxActions)
    (phi : Vector Binary32 (d + 1)) (hPhi : ∀ i : Fin (d + 1), (phi.get i).Finite)
    (hW : ∀ a i, numerical32 ((st.heads.get a).slots.get i).weight.value = 0) (a : Fin 2) :
    ((st.predictAllCosted phi).val.get a).Finite ∧
      numerical32 ((st.predictAllCosted phi).val.get a) = 0 := by
  have hG : (st.predictAllCosted phi).val.get a = (st.heads.get a).predict phi := by
    unfold RealSwiftSarsaState.predictAllCosted RealSwiftTdState.predict
    simp only [CostedWith.mapVector_val]; exact vec_get_map _ _ a
  rw [hG]; unfold RealSwiftTdState.predict RealSwiftTdState.predictCosted
  exact dotReduce32_zero_widen (fun i => ((st.heads.get a).slots.get i).weight.value)
    (fun i => phi.get i) (fun i => ⟨((st.heads.get a).slots.get i).weight.legal.1, hW a i⟩) hPhi
theorem realSwiftSarsa_step0_holds {d : Nat} {B : ℚ}
    (hd : d ≤ 1024) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hDB : (d : ℚ) * B ^ 2 ≤ 1 / 4)
    (phi0 : Vector Binary32 (d + 1)) (hPhi0 : BiasBoundedFeatures d B phi0)
    (mask : ActionMask binaryProbeInterface.maxActions) (a0 : Fin 2)
    (gamma targetProb behaviorProb : Binary32) :
    Step0Inv d B a0
      ((RealSwiftSarsaState.initial defaultSarsaConfig (d + 1) binaryProbeInterface.maxActions).step
        ⟨phi0, mask, a0, Binary32.zero, gamma, targetProb, behaviorProb⟩).1 := by
  let s0 := RealSwiftSarsaState.initial defaultSarsaConfig (d + 1) binaryProbeInterface.maxActions
  have hAlphaB := defaultAlpha_bounds
  have hInitSlot : ∀ (a : Fin 2) (i : Fin (d + 1)),
      (s0.heads.get a).slots.get i = Slot.initial defaultControlConfig := fun a i => by
    change ((Vector.replicate 2 (RealSwiftTdState.initial defaultControlConfig (d + 1))).get
      a).slots.get i = _; rw [vec_get_replicate]; exact vec_get_replicate _ i
  let vals := (s0.predictAllCosted phi0).val
  have hVals : ∀ a : Fin 2, (vals.get a).Finite ∧ numerical32 (vals.get a) = 0 :=
    predictAll_zero_of_zero_weights s0 phi0 hPhi0.allFinite
      (fun a i => by rw [hInitSlot a i]; exact binary32_zero_numerical)
  have hBoot := maskedExpectedValue_finite_bounded vals mask defaultSarsaConfig.targetEpsilon 0
    (fun a => ⟨(hVals a).1, by rw [(hVals a).2, abs_zero]⟩)
  let delta := tdError Binary32.zero gamma
    (maskedExpectedValue vals mask defaultSarsaConfig.targetEpsilon) Binary32.zero
  have hDelta := tdError_exact_of_zero_boot_vOld Binary32.zero gamma _ Binary32.zero
    binary32_zero_finite (by rw [binary32_zero_numerical]; norm_num)
    hBoot.1 (abs_nonpos_iff.mp hBoot.2) binary32_zero_finite binary32_zero_numerical
  have hDelta0 : numerical32 delta = 0 := hDelta.2.trans binary32_zero_numerical
  let decay := (Acorn.Poly.unitInterval.saturate gamma).mul
    (traceCoeff defaultSarsaConfig.traceMode defaultControlConfig.lambda.value
      targetProb behaviorProb)
  have hDecayF : decay.Finite :=
    (mul32_unit_exact _ _ (Acorn.Poly.unitInterval.saturate_contains gamma)
      (traceCoeff_contains _ _ _ _)).1.1
  let credited := s0.heads.map fun head => (head.firstLoopCosted delta .zero decay .one).val
  have hCredSlot : ∀ (a : Fin 2) (i : Fin (d + 1)),
      let sl := (credited.get a).slots.get i
      numerical32 sl.weight.value = 0 ∧ sl.beta = defaultControlConfig.betaInitial ∧
      sl.alpha = defaultControlConfig.betaInitialAlpha ∧ numerical32 sl.z.value = 0 ∧
      numerical32 sl.zDelta.value = 0 ∧ numerical32 sl.deltaWeight.value = 0 := fun a i => by
    have hS : (credited.get a).slots.get i = firstLoopSlot defaultControlConfig delta .zero decay
        .one ((s0.heads.get a).slots.get i) := by
      rw [vec_get_map _ s0.heads a]; unfold RealSwiftTdState.firstLoopCosted
      simp only [CostedWith.bind_val, CostedWith.pure_val, CostedWith.mapVector_val,
        CostedWith.op_val]; exact vec_get_map _ _ i
    dsimp only; rw [hS, hInitSlot a i]
    exact firstLoopSlot_initial_zeroDelta delta .zero decay hDelta.1 hDelta0
      binary32_zero_finite binary32_zero_numerical hDecayF
  let ha0 : RealSwiftTdState defaultControlConfig (d + 1) := credited.get a0
  have hOver := rateSum_small_no_overshoot hd hB0 hB1 hDB ha0 phi0
    (fun i => (hCredSlot a0 i).2.2.1) hPhi0
  have hTDot :
      (ha0.traceDotCosted phi0).val.Finite ∧ numerical32 (ha0.traceDotCosted phi0).val = 0 :=
    dotReduce32_zero_widen (fun i => (ha0.slots.get i).z.value) (fun i => phi0.get i)
      (fun i => ⟨(ha0.slots.get i).z.legal.1, (hCredSlot a0 i).2.2.2.1⟩) hPhi0.allFinite
  have hVDot :
      (ha0.vDeltaDotCosted phi0).val.Finite ∧ numerical32 (ha0.vDeltaDotCosted phi0).val = 0 :=
    dotReduce32_zero_widen (fun i => (ha0.slots.get i).deltaWeight.value) (fun i => phi0.get i)
      (fun i => ⟨(ha0.slots.get i).deltaWeight.legal.1, (hCredSlot a0 i).2.2.2.2.2⟩) hPhi0.allFinite
  have hValNN : 0 ≤ numerical32 defaultControlConfig.valueBound.range.upper := by
    change 0 ≤ numerical32 value1024Bound.range.upper; rw [value1024_upper_numerical]; norm_num
  have hSatT : defaultControlConfig.valueBound.range.saturate (ha0.traceDotCosted phi0).val =
      (ha0.traceDotCosted phi0).val :=
    defaultControlConfig.valueBound.range.saturate_identity _
      (symmetric32_contains_of_abs_le defaultControlConfig.valueBound _ hTDot.1
        (by rw [hTDot.2, abs_zero]; exact hValNN))
  have hOneSubT : Binary32.one.sub (defaultControlConfig.valueBound.range.saturate
      (ha0.traceDotCosted phi0).val) = Binary32.one := by
    rw [hSatT]
    have hSub := binary32_sub_zero_right .one _ binary32_one_finite hTDot.1 hTDot.2
      (by rw [binary32_one_numerical]; norm_num)
    exact binary32_eq_of_numerical_nonzero _ .one hSub.1 binary32_one_finite hSub.2
      (by rw [hSub.2, binary32_one_numerical]; norm_num)
  have hSecSlot : ∀ i : Fin (d + 1),
      ((ha0.secondLoopCosted phi0).val.1.slots.get i) =
        secondLoopSlot defaultControlConfig false Binary32.one Binary32.one
          (ha0.slots.get i) (phi0.get i) := fun i => by
    unfold RealSwiftTdState.secondLoopCosted
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.mapFinIdx_val]
    have h1 := decide_eq_true hOver.1; have h2 := hOver.2.1; have h3 := hOver.2.2
    have hO : (!decide (ha0.rateSumCosted phi0).val.Finite ||
        (ha0.rateSumCosted phi0).val.less .zero ||
        defaultControlConfig.eta.less (ha0.rateSumCosted phi0).val) = false := by
      rw [h1, h2, h3]; rfl
    have hSc : (if !decide (ha0.rateSumCosted phi0).val.Finite ||
          (ha0.rateSumCosted phi0).val.less .zero then .zero
        else let d0 := if defaultControlConfig.eta.less (ha0.rateSumCosted phi0).val
            then (ha0.rateSumCosted phi0).val else defaultControlConfig.eta
          Acorn.Poly.unitInterval.saturate (defaultControlConfig.eta.div d0)) = Binary32.one := by
      rw [h1, h2, h3]; simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact defaultControl_facts.2.2.2.2.2.2.2
    rw [hO, hSc, hOneSubT]; exact vec_get_mapFinIdx _ _ i
  have hOneAl : Binary32.one.mul defaultControlConfig.betaInitialAlpha =
      defaultControlConfig.betaInitialAlpha := by
    have hM := binary32_mul_sign_exact .one _ binary32_one_finite hAlphaB.1
      (Or.inl binary32_one_numerical)
      (by rw [abs_of_nonneg (by linarith [hAlphaB.2.1])]; linarith [hAlphaB.2.2])
    rw [binary32_one_numerical, one_mul] at hM
    exact binary32_eq_of_numerical_nonzero _ _ hM.1 hAlphaB.1 hM.2
      (by rw [hM.2]; linarith [hAlphaB.2.1])
  have hStepEq : (s0.step ⟨phi0, mask, a0, Binary32.zero, gamma, targetProb, behaviorProb⟩).1 =
      { s0 with
        heads := credited.set a0.val (ha0.secondLoopCosted phi0).val.1 a0.isLt
        vOld := Bounded32.projectSymmetric defaultControlConfig.valueBound (vals.get a0)
        vDelta := Bounded32.projectSymmetric defaultControlConfig.valueBound
          (ha0.secondLoopCosted phi0).val.2 } := by
    simp only [RealSwiftSarsaState.step, RealSwiftSarsaState.stepCosted, sarsaBootstrapCosted,
      CostedWith.bind_val, CostedWith.op_val, CostedWith.mapVector_val]; rfl
  change Step0Inv d B a0
    (s0.step ⟨phi0, mask, a0, Binary32.zero, gamma, targetProb, behaviorProb⟩).1
  rw [hStepEq]
  have hGetO := vec_get_set_ne credited (ha0.secondLoopCosted phi0).val.1 a0 (otherFin2 a0)
    (otherFin2_ne a0)
  have hGetA := vec_get_set_self credited (ha0.secondLoopCosted phi0).val.1 a0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [projSym_zero_eq defaultControlConfig.valueBound _ (hVals a0).1 (hVals a0).2 hValNN,
      (hVals a0).2]
  · dsimp only
    have hS2 : (ha0.secondLoopCosted phi0).val.2 = (ha0.vDeltaDotCosted phi0).val := by
      simp only [RealSwiftTdState.secondLoopCosted, CostedWith.bind_val, CostedWith.op_val]
    rw [hS2, projSym_zero_eq defaultControlConfig.valueBound _ hVDot.1 hVDot.2 hValNN, hVDot.2]
  · intro i; dsimp only; rw [hGetO]
    exact ⟨(hCredSlot (otherFin2 a0) i).1, (hCredSlot (otherFin2 a0) i).2.2.2.1⟩
  · intro i; dsimp only; rw [hGetA]
    change numerical32 ((ha0.secondLoopCosted phi0).val.1.slots.get i).weight.value = 0
    rw [hSecSlot i]; unfold secondLoopSlot; split <;> exact (hCredSlot a0 i).1
  · intro j; let idx : Fin (d + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    dsimp only; rw [hGetA]
    change |numerical32 ((ha0.secondLoopCosted phi0).val.1.slots.get idx).z.value| ≤ _
    rw [hSecSlot idx]; unfold secondLoopSlot
    have hPJ := hPhi0.1 j; have hSl := hCredSlot a0 idx
    by_cases hZ : (b32IsZero (phi0.get idx) || !decide (phi0.get idx).Finite) = true
    · simp only [hZ, ↓reduceIte]
      have hZ0 : numerical32 (ha0.slots.get idx).z.value = 0 := hSl.2.2.2.1
      rw [hZ0, abs_zero]
      nlinarith [hAlphaB.2.1, hB0, show (0 : ℚ) ≤ 1 / 2 ^ 150 by positivity]
    · rw [Bool.eq_false_iff.mpr hZ]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hAlE : (ha0.slots.get idx).alpha = defaultControlConfig.betaInitialAlpha := hSl.2.2.1
      rw [hAlE, hOneAl]
      have hPA : |numerical32 defaultControlConfig.betaInitialAlpha * numerical32 (phi0.get idx)| ≤
          numerical32 defaultControlConfig.betaInitialAlpha * B := by
        rw [abs_mul, abs_of_nonneg (by linarith [hAlphaB.2.1])]
        exact mul_le_mul_of_nonneg_left hPJ.2 (by linarith [hAlphaB.2.1])
      have hZF := binary32_mul_finite_of_abs_le _ _ hAlphaB.1 hPJ.1
        (by nlinarith [hAlphaB.2.1, hAlphaB.2.2, hB0, hB1])
      have hZRel := binary32_mul_relative _ _ hAlphaB.1 hPJ.1 hZF
      have hZAbs : |numerical32 (defaultControlConfig.betaInitialAlpha.mul (phi0.get idx))| ≤
          (1 + 1 / 16777216) * numerical32 defaultControlConfig.betaInitialAlpha * B +
            1 / 2 ^ 150 := by
        have := abs_sub_abs_le_abs_sub
          (numerical32 (defaultControlConfig.betaInitialAlpha.mul (phi0.get idx)))
          (numerical32 defaultControlConfig.betaInitialAlpha * numerical32 (phi0.get idx))
        nlinarith [hZRel, hPA]
      have hZLe : |numerical32 (defaultControlConfig.betaInitialAlpha.mul (phi0.get idx))| ≤ 64 :=
        by nlinarith [hZAbs, hAlphaB.2.2, hB0, hB1]
      have hM1 := binary32_mul_one_right _ hZF hZLe
      have hAdd := binary32_add_zero_left (ha0.slots.get idx).z.value _
        (ha0.slots.get idx).z.legal.1 hM1.1 hSl.2.2.2.1 (by rw [hM1.2]; exact hZLe)
      rw [projectSymmetric_eq_of_abs_le defaultControlConfig.traceBound _ hAdd.1
        (by rw [hAdd.2, hM1.2]; change _ ≤ numerical32 trace1024Bound.range.upper
            rw [trace1024_upper_numerical]; linarith), hAdd.2, hM1.2]
      exact hZAbs
  · let idx : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
    dsimp only; rw [hGetA]
    change numerical32 ((ha0.secondLoopCosted phi0).val.1.slots.get idx).z.value = _
    rw [hSecSlot idx, hPhi0.2]; have hSl := hCredSlot a0 idx
    unfold secondLoopSlot
    have hNZ : (b32IsZero Binary32.one || !decide Binary32.one.Finite) = false := by decide
    simp only [hNZ, Bool.false_eq_true, ↓reduceIte]
    have hAlE : (ha0.slots.get idx).alpha = defaultControlConfig.betaInitialAlpha := hSl.2.2.1
    rw [hAlE, hOneAl]
    have hAlB : |numerical32 defaultControlConfig.betaInitialAlpha| ≤ 64 := by
      rw [abs_of_nonneg (by linarith [hAlphaB.2.1])]; linarith [hAlphaB.2.2]
    have hM1 := binary32_mul_one_right defaultControlConfig.betaInitialAlpha hAlphaB.1 hAlB
    have hM2 := binary32_mul_one_right _ hM1.1 (by rw [hM1.2]; exact hAlB)
    have hAdd := binary32_add_zero_left (ha0.slots.get idx).z.value _
      (ha0.slots.get idx).z.legal.1 hM2.1 hSl.2.2.2.1 (by rw [hM2.2, hM1.2]; exact hAlB)
    rw [projectSymmetric_eq_of_abs_le defaultControlConfig.traceBound _ hAdd.1
      (by rw [hAdd.2, hM2.2, hM1.2]; change _ ≤ numerical32 trace1024Bound.range.upper
          rw [trace1024_upper_numerical]; linarith), hAdd.2, hM2.2, hM1.2]
def Step1Inv (d : Nat) (B : ℚ) (a0 : Fin 2) (hit : Bool)
    (s2 : RealSwiftSarsaState defaultSarsaConfig (d + 1) binaryProbeInterface.maxActions) : Prop :=
  (∀ i : Fin (d + 1), numerical32 ((s2.heads.get (otherFin2 a0)).slots.get i).weight.value = 0) ∧
  (∀ j : Fin d,
    |numerical32 ((s2.heads.get a0).slots.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).weight.value| ≤
      (1 + 1 / 16777216) * numerical32 defaultControlConfig.betaInitialAlpha * B + 1 / 2 ^ 150) ∧
  numerical32 ((s2.heads.get a0).slots.get ⟨d, Nat.lt_succ_self d⟩).weight.value =
    (if hit then (1 : ℚ) else -1) * numerical32 defaultControlConfig.betaInitialAlpha
private theorem firstLoopSlot_weight_of_zeroWeight (delta vDelta decay : Binary32)
    (slot : Slot defaultControlConfig) (hDeltaF : delta.Finite)
    (hDeltaSign : numerical32 delta = 1 ∨ numerical32 delta = -1)
    (hvDeltaF : vDelta.Finite) (hvDelta0 : numerical32 vDelta = 0)
    (hW0 : numerical32 slot.weight.value = 0) (hZLe : |numerical32 slot.z.value| ≤ 1) :
    numerical32 (firstLoopSlot defaultControlConfig delta vDelta decay .one slot).weight.value =
      numerical32 delta * numerical32 slot.z.value := by
  unfold firstLoopSlot
  have hMag : (Binary32.one).magnitudeEq 0 = false := by decide
  have hUnit : b32NumericallyEqual .one .one = true := by decide
  simp only [hMag, hUnit, Bool.false_eq_true, ↓reduceIte]
  have hDZ := binary32_mul_sign_exact delta slot.z.value hDeltaF slot.z.legal.1 hDeltaSign
    (by linarith)
  have hZV := binary32_mul_zero_right slot.zDelta.value vDelta slot.zDelta.legal.1 hvDeltaF hvDelta0
  have hProdLe : |numerical32 delta * numerical32 slot.z.value| ≤ 1 := by
    rcases hDeltaSign with h | h <;> rw [h] <;> simpa
  have hDw := binary32_sub_zero_right _ _ hDZ.1 hZV.1 hZV.2 (by rw [hDZ.2]; linarith)
  have hRawW := binary32_add_zero_left slot.weight.value _ slot.weight.legal.1 hDw.1 hW0
    (by rw [hDw.2, hDZ.2]; linarith)
  rw [projectSymmetric_eq_of_abs_le defaultControlConfig.weightBound _ hRawW.1
    (by rw [hRawW.2, hDw.2, hDZ.2]; change _ ≤ numerical32 horizon100Bound.range.upper
        rw [horizon100_upper_numerical]; linarith), hRawW.2, hDw.2, hDZ.2]
private theorem secondLoopCosted_slot_weight {cfg : RealSwiftTdConfig} {dim : Nat}
    (st : RealSwiftTdState cfg dim) (features : Vector Binary32 dim) (idx : Fin dim) :
    ((st.secondLoopCosted features).val.1.slots.get idx).weight = (st.slots.get idx).weight := by
  unfold RealSwiftTdState.secondLoopCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.mapFinIdx_val]
  rw [vec_get_mapFinIdx]; unfold secondLoopSlot; split <;> rfl
theorem realSwiftSarsa_step1_holds {d : Nat} {B : ℚ}
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (a0 : Fin 2) (hit : Bool)
    (s1 : RealSwiftSarsaState defaultSarsaConfig (d + 1) binaryProbeInterface.maxActions)
    (hS1 : Step0Inv d B a0 s1)
    (phi1 : Vector Binary32 (d + 1)) (hPhi1 : ∀ i : Fin (d + 1), (phi1.get i).Finite)
    (mask : ActionMask binaryProbeInterface.maxActions) (a1 : Fin 2)
    (gamma targetProb behaviorProb : Binary32) :
    Step1Inv d B a0 hit
      (s1.step ⟨phi1, mask, a1, if hit then Binary32.one else Binary32.one.negate,
        gamma, targetProb, behaviorProb⟩).1 := by
  have hAlphaB := defaultAlpha_bounds
  let r1 : Binary32 := if hit then Binary32.one else Binary32.one.negate
  have hr1F : r1.Finite := by
    cases hit <;> [exact binary32_negOne_finite; exact binary32_one_finite]
  have hr1Val : numerical32 r1 = if hit then (1 : ℚ) else -1 := by
    cases hit <;> [exact binary32_negOne_numerical; exact binary32_one_numerical]
  have hr1Sign : numerical32 r1 = 1 ∨ numerical32 r1 = -1 := by rw [hr1Val]; cases hit <;> simp
  have hAllW0 : ∀ (a : Fin 2) (i : Fin (d + 1)),
      numerical32 ((s1.heads.get a).slots.get i).weight.value = 0 := fun a i => by
    rcases fin2_eq_or_eq_other a0 a with rfl | rfl
    · exact hS1.2.2.2.1 i
    · exact (hS1.2.2.1 i).1
  let vals := (s1.predictAllCosted phi1).val
  have hVals := predictAll_zero_of_zero_weights s1 phi1 hPhi1 hAllW0
  have hBoot := maskedExpectedValue_finite_bounded vals mask defaultSarsaConfig.targetEpsilon 0
    (fun a => ⟨(hVals a).1, by rw [(hVals a).2, abs_zero]⟩)
  let delta := tdError r1 gamma
    (maskedExpectedValue vals mask defaultSarsaConfig.targetEpsilon) s1.vOld.value
  have hDelta := tdError_exact_of_zero_boot_vOld r1 gamma _ s1.vOld.value hr1F
    (by rcases hr1Sign with h | h <;> rw [h] <;> norm_num)
    hBoot.1 (abs_nonpos_iff.mp hBoot.2) s1.vOld.legal.1 hS1.1
  have hDeltaSign : numerical32 delta = 1 ∨ numerical32 delta = -1 := by
    change numerical32 (tdError r1 gamma _ s1.vOld.value) = 1 ∨ _; rw [hDelta.2]; exact hr1Sign
  let decay := (Acorn.Poly.unitInterval.saturate gamma).mul
    (traceCoeff defaultSarsaConfig.traceMode defaultControlConfig.lambda.value
      targetProb behaviorProb)
  let credited :=
    s1.heads.map fun head => (head.firstLoopCosted delta s1.vDelta.value decay .one).val
  have hStepHeads :
      (s1.step ⟨phi1, mask, a1, r1, gamma, targetProb, behaviorProb⟩).1.heads =
        credited.set a1.val ((credited.get a1).secondLoopCosted phi1).val.1 a1.isLt := by
    simp only [RealSwiftSarsaState.step, RealSwiftSarsaState.stepCosted, sarsaBootstrapCosted,
      CostedWith.bind_val, CostedWith.op_val, CostedWith.mapVector_val]; rfl
  have hHeadW : ∀ (a : Fin 2) (i : Fin (d + 1)),
      (((s1.step ⟨phi1, mask, a1, r1, gamma, targetProb, behaviorProb⟩).1.heads.get a).slots.get
        i).weight = ((credited.get a).slots.get i).weight := fun a i => by
    rw [hStepHeads]
    by_cases ha : a = a1
    · subst ha; rw [vec_get_set_self credited _ a]; exact secondLoopCosted_slot_weight _ phi1 i
    · rw [vec_get_set_ne credited _ a1 a ha]
  have hCredW : ∀ (a : Fin 2) (i : Fin (d + 1)),
      |numerical32 ((s1.heads.get a).slots.get i).z.value| ≤ 1 →
      numerical32 ((credited.get a).slots.get i).weight.value =
        numerical32 r1 * numerical32 ((s1.heads.get a).slots.get i).z.value := fun a i hZLe => by
    have hS : (credited.get a).slots.get i = firstLoopSlot defaultControlConfig delta
        s1.vDelta.value decay .one ((s1.heads.get a).slots.get i) := by
      rw [vec_get_map _ s1.heads a]; unfold RealSwiftTdState.firstLoopCosted
      simp only [CostedWith.bind_val, CostedWith.pure_val, CostedWith.mapVector_val,
        CostedWith.op_val]; exact vec_get_map _ _ i
    rw [hS, firstLoopSlot_weight_of_zeroWeight delta s1.vDelta.value decay _ hDelta.1 hDeltaSign
      s1.vDelta.legal.1 hS1.2.1 (hAllW0 a i) hZLe, hDelta.2]
  refine ⟨?_, ?_, ?_⟩
  · intro i; rw [hHeadW (otherFin2 a0) i]; have hZ0 := (hS1.2.2.1 i).2
    rw [hCredW (otherFin2 a0) i (by rw [hZ0, abs_zero]; norm_num), hZ0, mul_zero]
  · intro j; let idx : Fin (d + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    rw [hHeadW a0 idx]; have hZB := hS1.2.2.2.2.1 j
    rw [hCredW a0 idx (by nlinarith [hZB, hAlphaB.2.2, hB0, hB1]), abs_mul,
      show |numerical32 r1| = 1 by rcases hr1Sign with h | h <;> rw [h] <;> norm_num, one_mul]
    exact hZB
  · let idx : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
    rw [hHeadW a0 idx]; have hZBias := hS1.2.2.2.2.2
    have hZLe1 : |numerical32 ((s1.heads.get a0).slots.get idx).z.value| ≤ 1 := by
      rw [hZBias, abs_of_nonneg (by linarith [hAlphaB.2.1])]; linarith [hAlphaB.2.2]
    rw [hCredW a0 idx hZLe1, hZBias, hr1Val]
theorem realSwiftSarsa_step2_qBounds {d : Nat} {B : ℚ}
    (hd : d ≤ 1024) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hDB : (d : ℚ) * B ^ 2 ≤ 1 / 4)
    (a0 : Fin 2) (hit : Bool)
    (s2 : RealSwiftSarsaState defaultSarsaConfig (d + 1) binaryProbeInterface.maxActions)
    (hS2 : Step1Inv d B a0 hit s2)
    (phi2 : Vector Binary32 (d + 1)) (hPhi2 : BiasBoundedFeatures d B phi2) :
    let vals := (s2.predictAllCosted phi2).val
    (vals.get (otherFin2 a0)).Finite ∧ numerical32 (vals.get (otherFin2 a0)) = 0 ∧
    (vals.get a0).Finite ∧ |numerical32 (vals.get a0)| ≤ 1 ∧
    (1 : ℚ) / 65536 ≤ (if hit then (1 : ℚ) else -1) * numerical32 (vals.get a0) := by
  have hAlphaB := defaultAlpha_bounds
  let vals := (s2.predictAllCosted phi2).val
  have hValGet : ∀ a : Fin 2, vals.get a = (s2.heads.get a).predict phi2 := fun a => by
    unfold vals RealSwiftSarsaState.predictAllCosted RealSwiftTdState.predict
    simp only [CostedWith.mapVector_val]; exact vec_get_map _ _ a
  have hQOther : ((s2.heads.get (otherFin2 a0)).predict phi2).Finite ∧
      numerical32 ((s2.heads.get (otherFin2 a0)).predict phi2) = 0 := by
    unfold RealSwiftTdState.predict RealSwiftTdState.predictCosted
    exact dotReduce32_zero_widen (fun i => ((s2.heads.get (otherFin2 a0)).slots.get i).weight.value)
      (fun i => phi2.get i)
      (fun i => ⟨((s2.heads.get (otherFin2 a0)).slots.get i).weight.legal.1, hS2.1 i⟩)
      hPhi2.allFinite
  let wVec := (s2.heads.get a0).slots.map fun sl => sl.weight.value
  have hWGet : ∀ i : Fin (d + 1), wVec.get i = ((s2.heads.get a0).slots.get i).weight.value :=
    fun i => vec_get_map _ _ i
  have hdQ : (d : ℚ) ≤ 1024 := by exact_mod_cast hd
  have hd1Q : ((d + 1 : Nat) : ℚ) ≤ 1025 := by exact_mod_cast (by omega : d + 1 ≤ 1025)
  have hAN : 0 ≤ numerical32 defaultControlConfig.betaInitialAlpha := by linarith [hAlphaB.2.1]
  have hBiasAbs : |(if hit then (1 : ℚ) else -1) *
      numerical32 defaultControlConfig.betaInitialAlpha| ≤ 1 / 16384 := by
    cases hit <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, abs_neg,
      abs_of_nonneg hAN] <;> linarith [hAlphaB.2.2]
  have hDot64 := dotProduct64_finite_error wVec phi2 (1 / 1000) 1 (by norm_num) (by norm_num)
    (fun i => by
      rw [hWGet i]; refine ⟨((s2.heads.get a0).slots.get i).weight.legal.1, ?_⟩
      have hiLt := i.isLt
      by_cases hi : i.val < d
      · have hW := hS2.2.1 ⟨i.val, hi⟩; nlinarith [hAlphaB.2.2, hB0, hB1]
      · rw [show i = ⟨d, Nat.lt_succ_self d⟩ from Fin.ext (by dsimp only; omega), hS2.2.2]
        linarith)
    (fun i => ⟨hPhi2.allFinite i, hPhi2.abs_le_one hB1 i⟩) (by norm_num) (by nlinarith)
  set latSum := ((List.finRange d).map fun j : Fin d =>
    numerical32 (wVec.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) *
      numerical32 (phi2.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).sum
  set biasVal := (if hit then (1 : ℚ) else -1) * numerical32 defaultControlConfig.betaInitialAlpha
  have hSumSplit : ((List.finRange (d + 1)).map fun i =>
      numerical32 (wVec.get i) * numerical32 (phi2.get i)).sum = latSum + biasVal := by
    rw [list_sum_finRange_succ, hWGet ⟨d, Nat.lt_succ_self d⟩, hS2.2.2, hPhi2.2,
      binary32_one_numerical, mul_one]
  have hLatBound : |latSum| ≤ (1 / 3) * numerical32 defaultControlConfig.betaInitialAlpha := by
    have hL := list_sum_abs_le
      (fun j : Fin d => numerical32 (wVec.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) *
        numerical32 (phi2.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
      (((1 + 1 / 16777216) * numerical32 defaultControlConfig.betaInitialAlpha * B +
        1 / 2 ^ 150) * B)
      (List.finRange d) (fun j _ => by
        rw [abs_mul, hWGet ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩]
        exact mul_le_mul (hS2.2.1 j) (hPhi2.1 j).2 (abs_nonneg _)
          (by nlinarith [hAlphaB.2.1, hB0]))
    rw [List.length_finRange, show (d : ℚ) * (((1 + 1 / 16777216) *
        numerical32 defaultControlConfig.betaInitialAlpha * B + 1 / 2 ^ 150) * B) =
        (1 + 1 / 16777216) * numerical32 defaultControlConfig.betaInitialAlpha *
          ((d : ℚ) * B ^ 2) + (d : ℚ) * B * (1 / 2 ^ 150) by ring] at hL
    have h1 : (1 + 1 / 16777216) * numerical32 defaultControlConfig.betaInitialAlpha *
        ((d : ℚ) * B ^ 2) ≤ (1 + 1 / 16777216) *
        numerical32 defaultControlConfig.betaInitialAlpha * (1 / 4) := by
      nlinarith [hAlphaB.2.1, hDB]
    have h2 : (d : ℚ) * B * (1 / 2 ^ 150) ≤ 1024 * (1 / 2 ^ 150) := by nlinarith
    linarith [hAlphaB.2.1]
  have hQA0Eq : vals.get a0 = Conversion.narrow (dotProduct64 wVec phi2) := by
    rw [hValGet a0, RealSwiftTdState.predict_eq_dotProduct32, dotProduct32_def]
  have hDot64Abs : |numerical64 (dotProduct64 wVec phi2)| ≤ 1 / 2 := by
    have hErr := hDot64.2.1; rw [hSumSplit] at hErr
    nlinarith [abs_sub_abs_le_abs_sub (numerical64 (dotProduct64 wVec phi2)) (latSum + biasVal),
      hErr, abs_add_le latSum biasVal, hLatBound, hBiasAbs, hAlphaB.2.2]
  have hNar := narrow_error_unit (dotProduct64 wVec phi2) hDot64.1 (by linarith)
  have hTotalErr : |numerical32 (vals.get a0) - (latSum + biasVal)| ≤ 1 / 1000000 := by
    rw [hQA0Eq, show numerical32 (Conversion.narrow (dotProduct64 wVec phi2)) - (latSum + biasVal) =
        (numerical32 (Conversion.narrow (dotProduct64 wVec phi2)) -
          numerical64 (dotProduct64 wVec phi2)) +
        (numerical64 (dotProduct64 wVec phi2) - ((List.finRange (d + 1)).map fun i =>
          numerical32 (wVec.get i) * numerical32 (phi2.get i)).sum) by rw [hSumSplit]; ring]
    linarith [abs_add_le
      (numerical32 (Conversion.narrow (dotProduct64 wVec phi2)) -
        numerical64 (dotProduct64 wVec phi2))
      (numerical64 (dotProduct64 wVec phi2) - ((List.finRange (d + 1)).map fun i =>
        numerical32 (wVec.get i) * numerical32 (phi2.get i)).sum), hNar.2, hDot64.2.1]
  have hQA0Abs : |numerical32 (vals.get a0)| ≤ 1 := by
    rw [hQA0Eq]
    linarith [abs_sub_abs_le_abs_sub (numerical32 (Conversion.narrow (dotProduct64 wVec phi2)))
      (numerical64 (dotProduct64 wVec phi2)), hNar.2, hDot64Abs]
  refine ⟨by rw [hValGet]; exact hQOther.1, by rw [hValGet]; exact hQOther.2,
    by rw [hQA0Eq]; exact hNar.1, hQA0Abs, ?_⟩
  cases hit
  · have hE := (abs_le.mp hTotalErr).2; have hL := (abs_le.mp hLatBound).2
    simp only [biasVal, Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hE ⊢; linarith [hAlphaB.2.1]
  · have hE := (abs_le.mp hTotalErr).1; have hL := (abs_le.mp hLatBound).1
    simp only [biasVal, ↓reduceIte, one_mul] at hE ⊢; linarith [hAlphaB.2.1]
theorem blended32_halfSum_sign_gap (qSarsa qPlan : Binary32) (hit : Bool)
    (hSF : qSarsa.Finite) (hPF : qPlan.Finite)
    (hSAbs : |numerical32 qSarsa| ≤ 1) (hPAbs : |numerical32 qPlan| ≤ 16)
    (hSGap : (1 : ℚ) / 65536 ≤ (if hit then (1 : ℚ) else -1) * numerical32 qSarsa)
    (hPSign : 0 ≤ (if hit then (1 : ℚ) else -1) * numerical32 qPlan) :
    let half : Binary32 := ⟨0x3f000000⟩
    let res := half.mul (qSarsa.add qPlan)
    res.Finite ∧ |numerical32 res| ≤ 16 ∧
      (1 : ℚ) / 200000 ≤ (if hit then (1 : ℚ) else -1) * numerical32 res := by
  have hHalf := normal_pos_word32_numerical 0x3f000000 (by decide) (by decide)
  have hHalfV : numerical32 ⟨0x3f000000⟩ = 1 / 2 := hHalf.2.trans (by norm_num)
  have hSumF := binary32_add_finite_of_abs_le qSarsa qPlan hSF hPF
    (by linarith [abs_add_le (numerical32 qSarsa) (numerical32 qPlan)])
  have hSumRel := binary32_add_relative qSarsa qPlan hSF hPF hSumF
  have hSumSign : (1 : ℚ) / 70000 ≤
      (if hit then (1 : ℚ) else -1) * numerical32 (qSarsa.add qPlan) := by
    have hA := abs_le.mp hSumRel
    cases hit
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hSGap hPSign ⊢
      rw [abs_of_nonpos (by linarith)] at hA; nlinarith
    · simp only [↓reduceIte, one_mul] at hSGap hPSign ⊢
      rw [abs_of_nonneg (by linarith)] at hA; nlinarith
  have hSumAbs : |numerical32 (qSarsa.add qPlan)| ≤ 20 := by
    nlinarith [abs_sub_abs_le_abs_sub (numerical32 (qSarsa.add qPlan))
      (numerical32 qSarsa + numerical32 qPlan), hSumRel,
      abs_add_le (numerical32 qSarsa) (numerical32 qPlan)]
  have hMulF := binary32_mul_finite_of_abs_le ⟨0x3f000000⟩ (qSarsa.add qPlan) hHalf.1 hSumF
    (by rw [hHalfV, abs_mul]; norm_num; linarith)
  have hMulRel := binary32_mul_relative ⟨0x3f000000⟩ (qSarsa.add qPlan) hHalf.1 hSumF hMulF
  rw [hHalfV, abs_mul] at hMulRel; norm_num at hMulRel
  refine ⟨hMulF, ?_, ?_⟩
  · have hTri := abs_sub_abs_le_abs_sub
      (numerical32 ((⟨0x3f000000⟩ : Binary32).mul (qSarsa.add qPlan)))
      ((1 / 2 : ℚ) * numerical32 (qSarsa.add qPlan))
    rw [abs_mul] at hTri; norm_num at hTri; nlinarith
  · have hA := abs_le.mp hMulRel
    cases hit
    · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hSumSign ⊢
      rw [abs_of_nonpos (by linarith)] at hA; nlinarith
    · simp only [↓reduceIte, one_mul] at hSumSign ⊢
      rw [abs_of_nonneg (by linarith)] at hA; nlinarith
private theorem reservoir_singleton {actions : Nat} (a pick : Fin actions) (rng : Rng.Xoshiro256) :
    (reservoir [a] 0 pick rng).1 = a := by
  simp only [reservoir, reservoirCosted, CostedWith.charge_val, CostedWith.op_val]
  have hLt : (rng.nextBelow (Word.Count.ofWord 1)).1.val.toNat < 1 :=
    (rng.nextBelow (Word.Count.ofWord 1)).1.property
  have hEq0 : (rng.nextBelow (Word.Count.ofWord 1)).1.val = 0 :=
    UInt64.toNat.inj (by change (rng.nextBelow (Word.Count.ofWord 1)).1.val.toNat = 0; omega)
  simp [hEq0]
theorem reservoir_rng_advance {actions : Nat} :
    ∀ (pool : List (Fin actions)) (seen : UInt64) (pick : Fin actions) (rng : Rng.Xoshiro256),
      (reservoir pool seen pick rng).2 = Rng.advance pool.length rng
  | [], _, _, _ => by simp [reservoir, reservoirCosted, CostedWith.op_val, Rng.advance]
  | a :: rest, seen, pick, rng => by
    simp only [reservoir, reservoirCosted, CostedWith.charge_val, List.length_cons, Rng.advance]
    change (reservoir rest _ _ _).2 = _; rw [reservoir_rng_advance, Rng.nextBelow_transition]
private theorem pad_rng_advance {maxActions : Word.Count} :
    ∀ (spare : List Nat) (chosen : Fin maxActions.word.toNat × Rng.Xoshiro256),
      (spare.foldl (fun drawn _ => (drawn.1, (drawn.2.nextBelow maxActions).2)) chosen).2 =
        Rng.advance spare.length chosen.2
  | [], _ => rfl
  | _ :: rest, chosen => by
    simp only [List.foldl_cons, List.length_cons, Rng.advance]
    exact (pad_rng_advance rest _).trans (by rw [Rng.nextBelow_transition])
private theorem pad_fst_eq {maxActions : Word.Count} :
    ∀ (spare : List Nat) (chosen : Fin maxActions.word.toNat × Rng.Xoshiro256),
      (spare.foldl (fun drawn _ => (drawn.1, (drawn.2.nextBelow maxActions).2)) chosen).1 =
        chosen.1
  | [], _ => rfl
  | _ :: rest, _ => pad_fst_eq rest _
theorem selectMaskedAction_rng_advance2
    (values : Vector Binary32 binaryProbeInterface.maxActions.word.toNat)
    (mask : ActionMask binaryProbeInterface.maxActions)
    (behaviorEpsilon targetEpsilon : Bounded32 Acorn.Poly.unitInterval) (rng : Rng.Xoshiro256) :
    (selectMaskedAction values mask behaviorEpsilon targetEpsilon rng).2 = Rng.advance 3 rng := by
  unfold selectMaskedAction selectMaskedActionCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.length_val, CostedWith.range_val,
    CostedWith.foldl_val]
  let pool : List (Fin binaryProbeInterface.maxActions.word.toNat) :=
    if rng.nextF64.1.less (Conversion.widen behaviorEpsilon.value) = true then legalActions mask
    else (maskedCandidatesCosted values (legalActions mask)).val
  have hLegalLe : (legalActions mask).length ≤ 2 := by
    rw [legalActions_def]
    exact le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]; decide)
  have hPoolLe : pool.length ≤ 2 := by
    dsimp only [pool]
    by_cases hE : rng.nextF64.1.less (Conversion.widen behaviorEpsilon.value) = true
    · simp only [hE, ↓reduceIte]; exact hLegalLe
    · rw [Bool.eq_false_iff.mpr hE]; simp only [Bool.false_eq_true, ↓reduceIte]
      unfold maskedCandidatesCosted
      simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.filter_val]
      split <;> [exact hLegalLe; exact le_trans (List.length_filter_le _ _) hLegalLe]
  let chosen : Fin binaryProbeInterface.maxActions.word.toNat × Rng.Xoshiro256 :=
    reservoir pool 0 (firstOfLegal (legalActions mask)) rng.nextF64.2
  have hPad := pad_rng_advance (maxActions := binaryProbeInterface.maxActions)
    (List.range (2 - pool.length)) chosen
  change ((List.range (2 - pool.length)).foldl
    (fun drawn _ => (drawn.1, (drawn.2.nextBelow binaryProbeInterface.maxActions).2)) chosen).2 =
    Rng.advance 3 rng
  rw [hPad, List.length_range]; dsimp only [chosen]
  rw [reservoir_rng_advance, Rng.nextF64_transition, ← Rng.advance_add]
  have hStep : Rng.advance (pool.length + (2 - pool.length)) rng.next.2 =
      Rng.advance (1 + (pool.length + (2 - pool.length))) rng :=
    (Rng.advance_add 1 (pool.length + (2 - pool.length)) rng).symm
  rw [hStep]; congr 1; omega
theorem realSwiftSarsa_selectAction_rng_advance2 {cfg : RealSwiftSarsaConfig} {dim : Nat}
    (state : RealSwiftSarsaState cfg dim binaryProbeInterface.maxActions)
    (features : Vector Binary32 dim) (mask : ActionMask binaryProbeInterface.maxActions)
    (rng : Rng.Xoshiro256) :
    (state.selectAction features mask rng).2 = Rng.advance 3 rng := by
  unfold RealSwiftSarsaState.selectAction RealSwiftSarsaState.selectActionCosted
  simp only [CostedWith.bind_val]
  exact selectMaskedAction_rng_advance2 _ mask state.epsilon cfg.targetEpsilon rng
theorem selectMaskedAction_twoArm_sign_picks
    (vals : Vector Binary32 binaryProbeInterface.maxActions.word.toNat)
    (a0 : Fin 2) (hit : Bool) (hOtherF : (vals.get (otherFin2 a0)).Finite)
    (hOther0 : numerical32 (vals.get (otherFin2 a0)) = 0)
    (hA0F : (vals.get a0).Finite) (hA0Abs : |numerical32 (vals.get a0)| ≤ 16)
    (hGap : (1 : ℚ) / 200000 ≤ (if hit then (1 : ℚ) else -1) * numerical32 (vals.get a0))
    (behaviorEpsilon targetEpsilon : Bounded32 Acorn.Poly.unitInterval) (rng : Rng.Xoshiro256)
    (hNoExplore : rng.nextF64.1.less (Conversion.widen behaviorEpsilon.value) = false) :
    (selectMaskedAction vals (ActionMask.all binaryProbeInterface.maxActions)
      behaviorEpsilon targetEpsilon rng).1.action = if hit then a0 else otherFin2 a0 := by
  have hTieB := tieWindow_bounds
  let act0 : Fin binaryProbeInterface.maxActions.word.toNat := ⟨0, by decide⟩
  let act1 : Fin binaryProbeInterface.maxActions.word.toNat := ⟨1, by decide⟩
  have hLegalAll :
      legalActions (ActionMask.all binaryProbeInterface.maxActions) = [act0, act1] := by
    rw [legalActions_def]
    change (List.finRange 2).filter (fun _ => true) = [act0, act1]
    rfl
  have hTieLe : ∀ (hi lo : Binary32), hi.Finite → lo.Finite → |numerical32 hi| ≤ 16 →
      numerical32 lo + 1 / 200000 ≤ numerical32 hi →
      b32LessOrEqual (hi.sub tieWindow) hi = true ∧
      b32LessOrEqual (hi.sub tieWindow) lo = false := by
    intro hi lo hHiF hLoF hHiAbs hG
    have hSubF := binary32_sub_finite_of_abs_le hi tieWindow hHiF hTieB.1
      (by linarith [abs_sub (numerical32 hi) (numerical32 tieWindow),
        abs_of_pos hTieB.2.1, hTieB.2.2])
    have hSubRel := binary32_sub_relative hi tieWindow hHiF hTieB.1 hSubF
    have hSubLeHi : numerical32 (hi.sub tieWindow) ≤ numerical32 hi := by
      have hR := binary32_sub_roundNearestEven hi tieWindow hHiF hTieB.1 hSubF
      have hMono := roundNearestEven_mono Format.binary32 (by
        have : (0 : ℝ) < (numerical32 tieWindow : ℝ) := by exact_mod_cast hTieB.2.1
        linarith : (numerical32 hi : ℝ) - (numerical32 tieWindow : ℝ) ≤ (numerical32 hi : ℝ))
      rw [← hR, roundNearestEven_exact32 hi hHiF] at hMono; exact_mod_cast hMono
    have hLoLtSub : numerical32 lo < numerical32 (hi.sub tieWindow) := by
      have hA := (abs_le.mp hSubRel).1
      have hAbsSub : |numerical32 hi - numerical32 tieWindow| ≤ 17 := by
        linarith [abs_sub (numerical32 hi) (numerical32 tieWindow),
          abs_of_pos hTieB.2.1, hTieB.2.2]
      linarith [hTieB.2.2]
    refine ⟨?_, ?_⟩
    · simp only [b32LessOrEqual, Binary32.finite_not_nan _ hSubF, Binary32.finite_not_nan _ hHiF,
        Bool.not_false, Bool.true_and, numerical32_less hi _ hHiF hSubF,
        decide_eq_false (not_lt.mpr hSubLeHi)]
    · simp only [b32LessOrEqual, Binary32.finite_not_nan _ hSubF, Binary32.finite_not_nan _ hLoF,
        Bool.not_false, Bool.true_and, numerical32_less lo _ hLoF hSubF,
        decide_eq_true hLoLtSub, Bool.not_true]
  let win : Fin 2 := if hit then a0 else otherFin2 a0
  have hWinProps : (vals.get win).Finite ∧ (vals.get (otherFin2 win)).Finite ∧
      |numerical32 (vals.get win)| ≤ 16 ∧
      numerical32 (vals.get (otherFin2 win)) + 1 / 200000 ≤ numerical32 (vals.get win) := by
    cases hit <;> simp only [win, Bool.false_eq_true, ↓reduceIte, otherFin2_other, one_mul,
        neg_one_mul] at hGap ⊢
    · exact ⟨hOtherF, hA0F, by rw [hOther0, abs_zero]; norm_num, by rw [hOther0]; linarith⟩
    · exact ⟨hA0F, hOtherF, hA0Abs, by rw [hOther0]; linarith⟩
  have hCandsEq : (maskedCandidatesCosted vals
      (legalActions (ActionMask.all binaryProbeInterface.maxActions))).val = [win] := by
    rw [hLegalAll]; unfold maskedCandidatesCosted maskedBestCosted firstOfLegal
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.foldl_val, CostedWith.filter_val,
      List.foldl_cons, List.foldl_nil]
    have hWin01 : win = act0 ∨ win = act1 := by
      rcases win with ⟨v, hv⟩; rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
        [exact Or.inl rfl; exact Or.inr rfl]
    have hTie := hTieLe (vals.get win) (vals.get (otherFin2 win)) hWinProps.1 hWinProps.2.1
      hWinProps.2.2.1 hWinProps.2.2.2
    rcases hWin01 with hW | hW
    · have hO : otherFin2 win = act1 := by rw [hW]; rfl
      rw [hO] at hTie hWinProps; rw [hW] at hTie hWinProps
      have hSelf : (vals.get act0).less (vals.get act0) = false := by
        rw [numerical32_less _ _ hWinProps.1 hWinProps.1]; exact decide_eq_false (lt_irrefl _)
      have hNLt : (vals.get act0).less (vals.get act1) = false := by
        rw [numerical32_less _ _ hWinProps.1 hWinProps.2.1]
        exact decide_eq_false (by linarith [hWinProps.2.2.2])
      simp [Binary32.finite_not_nan _ hWinProps.1, hSelf, hNLt, hTie.1, hTie.2, hW]; rfl
    · have hO : otherFin2 win = act0 := by rw [hW]; rfl
      rw [hO] at hTie hWinProps; rw [hW] at hTie hWinProps
      have hSelf : (vals.get act0).less (vals.get act0) = false := by
        rw [numerical32_less _ _ hWinProps.2.1 hWinProps.2.1]; exact decide_eq_false (lt_irrefl _)
      have hLt : (vals.get act0).less (vals.get act1) = true := by
        rw [numerical32_less _ _ hWinProps.2.1 hWinProps.1]
        exact decide_eq_true (by linarith [hWinProps.2.2.2])
      simp [Binary32.finite_not_nan _ hWinProps.2.1, hSelf, hLt, hTie.1, hTie.2, hW]; rfl
  unfold selectMaskedAction selectMaskedActionCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.length_val, CostedWith.range_val,
    CostedWith.foldl_val]
  let pool : List (Fin 2) :=
    if rng.nextF64.1.less (Conversion.widen behaviorEpsilon.value) = true then
      legalActions (ActionMask.all binaryProbeInterface.maxActions)
    else (maskedCandidatesCosted vals
        (legalActions (ActionMask.all binaryProbeInterface.maxActions))).val
  let chosen : Fin binaryProbeInterface.maxActions.word.toNat × Rng.Xoshiro256 :=
    reservoir pool 0
      (firstOfLegal (legalActions (ActionMask.all binaryProbeInterface.maxActions))) rng.nextF64.2
  have hPad := pad_fst_eq (maxActions := binaryProbeInterface.maxActions)
    (List.range (binaryProbeInterface.maxActions.word.toNat - pool.length)) chosen
  change ((List.range (binaryProbeInterface.maxActions.word.toNat - pool.length)).foldl
    (fun drawn _ => (drawn.1, (drawn.2.nextBelow binaryProbeInterface.maxActions).2)) chosen).1 =
    win
  rw [hPad]
  have hPoolEq : pool = [win] := by
    dsimp only [pool]; rw [hNoExplore]; simp only [Bool.false_eq_true, ↓reduceIte, hCandsEq]
  change (reservoir pool 0 _ _).1 = win; rw [hPoolEq]; exact reservoir_singleton _ _ _
def wireFactoryPolyAgent {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64) :
    PolyAgent w.iface where
  Memory := AgentState w
  initial := factory.init w seed
  act m p :=
    let out := factory.step w m p
    (if p.available.allowed[out.1] = true then out.1 else p.available.firstLegal, out.2)
  legal _ p := by dsimp only; split <;> [assumption; exact p.available.firstLegal_allowed]
theorem wireFactoryPolyAgent_act_eq {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64)
    (hLegal : ∀ m p, PolyAction.Legal p.available (factory.step w m p).1)
    (m : AgentState w) (p : PolyPercept w.iface) :
    (wireFactoryPolyAgent factory w seed).act m p = factory.step w m p := by
  simp only [wireFactoryPolyAgent]; split <;> [rfl; exact absurd (hLegal m p) ‹_›]
structure BlendedMaskedControlSeam {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) where
  seedToRng : UInt64 → Rng.Xoshiro256
  rngProj : AgentState binaryProbeWireInterface → Rng.Xoshiro256
  valProj : AgentState binaryProbeWireInterface → PolyPercept binaryProbeInterface →
    Vector Binary32 binaryProbeInterface.maxActions.word.toNat
  epsProj : AgentState binaryProbeWireInterface → Bounded32 Acorn.Poly.unitInterval
  targetEps : Bounded32 Acorn.Poly.unitInterval
  init_rng : ∀ seed, rngProj (factory.init binaryProbeWireInterface seed) = seedToRng seed
  step_legal : ∀ m p, PolyAction.Legal p.available (factory.step binaryProbeWireInterface m p).1
  step_select : ∀ m p,
    let sel := selectMaskedAction (valProj m p) p.available (epsProj m) targetEps (rngProj m)
    (factory.step binaryProbeWireInterface m p).1 = sel.1.action ∧
    rngProj (factory.step binaryProbeWireInterface m p).2 = sel.2
  probe2_separated : ∀ (seed : UInt64) (hit : Bool),
    let m0 := factory.init binaryProbeWireInterface seed
    let step0 := factory.step binaryProbeWireInterface m0 (binaryProbePercept Binary32.zero)
    let p1 := binaryProbePercept (if hit then Binary32.one else Binary32.one.negate)
    let step1 := factory.step binaryProbeWireInterface step0.2 p1
    let vals2 := valProj step1.2 (binaryProbePercept Binary32.zero)
    (vals2.get (otherFin2 step0.1)).Finite ∧ numerical32 (vals2.get (otherFin2 step0.1)) = 0 ∧
    (vals2.get step0.1).Finite ∧ |numerical32 (vals2.get step0.1)| ≤ 16 ∧
    (1 : ℚ) / 200000 ≤ (if hit then (1 : ℚ) else -1) * numerical32 (vals2.get step0.1) ∧
    numerical32 (epsProj step1.2).value ≤ numerical32 defaultSarsaConfig.initialEpsilon.value
structure RealSwiftSarsaV2Seam {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) where
  latentDim : Nat
  latentDimBound : latentDim ≤ 1024
  latentBound : ℚ
  latentBoundNonneg : 0 ≤ latentBound
  latentBoundLeOne : latentBound ≤ 1
  cauchyBudget : (latentDim : ℚ) * latentBound ^ 2 ≤ 1 / 4
  seedToRng : UInt64 → Rng.Xoshiro256
  sarsaProj : AgentState binaryProbeWireInterface →
    RealSwiftSarsaState defaultSarsaConfig (latentDim + 1) binaryProbeInterface.maxActions
  rngProj : AgentState binaryProbeWireInterface → Rng.Xoshiro256
  featProj : AgentState binaryProbeWireInterface → PolyPercept binaryProbeInterface →
    Vector Binary32 (latentDim + 1)
  init_sarsa : ∀ seed, sarsaProj (factory.init binaryProbeWireInterface seed) =
    RealSwiftSarsaState.initial defaultSarsaConfig (latentDim + 1) binaryProbeInterface.maxActions
  init_rng : ∀ seed, rngProj (factory.init binaryProbeWireInterface seed) = seedToRng seed
  step_legal : ∀ m p, PolyAction.Legal p.available (factory.step binaryProbeWireInterface m p).1
  feat_biasBounded : ∀ m p, BiasBoundedFeatures latentDim latentBound (featProj m p)
  step_select : ∀ m p,
    let sel := (sarsaProj m).selectAction (featProj m p) p.available (rngProj m)
    (factory.step binaryProbeWireInterface m p).1 = sel.1.action ∧
    rngProj (factory.step binaryProbeWireInterface m p).2 = sel.2
  step_sarsa : ∀ m p,
    ∃ (gammaVal : Binary32) (nextEps : Bounded32 Acorn.Poly.unitInterval),
      (numerical32 (sarsaProj m).epsilon.value ≤
          numerical32 defaultSarsaConfig.initialEpsilon.value →
        numerical32 nextEps.value ≤ numerical32 defaultSarsaConfig.initialEpsilon.value) ∧
      let sel := ((sarsaProj m).selectAction (featProj m p) p.available (rngProj m)).1
      sarsaProj (factory.step binaryProbeWireInterface m p).2 =
        { ((sarsaProj m).step
            ⟨featProj m p, p.available, sel.action, p.reward, gammaVal,
             sel.targetProb.value, sel.behaviorProb.value⟩).1 with epsilon := nextEps }
def RealSwiftSarsaV2Seam.toBlended {AgentState : WireInterface → Type}
    {factory : PolyWireFactory AgentState} (seam : RealSwiftSarsaV2Seam factory) :
    BlendedMaskedControlSeam factory where
  seedToRng := seam.seedToRng
  rngProj := seam.rngProj
  valProj m p := ((seam.sarsaProj m).predictAllCosted (seam.featProj m p)).val
  epsProj m := (seam.sarsaProj m).epsilon
  targetEps := defaultSarsaConfig.targetEpsilon
  init_rng := seam.init_rng
  step_legal := seam.step_legal
  step_select m p := by
    simpa only [RealSwiftSarsaState.selectAction, RealSwiftSarsaState.selectActionCosted,
      CostedWith.bind_val, selectMaskedAction] using seam.step_select m p
  probe2_separated seed hit := by
    let m0 := factory.init binaryProbeWireInterface seed
    let p0 := binaryProbePercept Binary32.zero
    let step0 := factory.step binaryProbeWireInterface m0 p0
    let p1 := binaryProbePercept (if hit then Binary32.one else Binary32.one.negate)
    let step1 := factory.step binaryProbeWireInterface step0.2 p1
    obtain ⟨g0, eps1, hEps1, hS1⟩ := seam.step_sarsa m0 p0
    have hInitS := seam.init_sarsa seed
    have hA0 := (seam.step_select m0 p0).1
    have hEps0Le : numerical32 (seam.sarsaProj m0).epsilon.value ≤
        numerical32 defaultSarsaConfig.initialEpsilon.value := by rw [hInitS]; exact le_rfl
    let sel0 := ((seam.sarsaProj m0).selectAction (seam.featProj m0 p0) p0.available
      (seam.rngProj m0)).1
    have hStep0 : Step0Inv seam.latentDim seam.latentBound step0.1 (seam.sarsaProj step0.2) := by
      have hRaw := realSwiftSarsa_step0_holds seam.latentDimBound seam.latentBoundNonneg
        seam.latentBoundLeOne seam.cauchyBudget (seam.featProj m0 p0)
        (seam.feat_biasBounded m0 p0) p0.available step0.1 g0
        sel0.targetProb.value sel0.behaviorProb.value
      rw [hS1]; change Step0Inv _ _ _ { ((seam.sarsaProj m0).step
        ⟨seam.featProj m0 p0, p0.available, sel0.action, Binary32.zero, g0,
         sel0.targetProb.value, sel0.behaviorProb.value⟩).1 with epsilon := eps1 }
      rw [hInitS, ← hA0]; exact hRaw
    obtain ⟨g1, eps2, hEps2, hS2⟩ := seam.step_sarsa step0.2 p1
    let sel1 := ((seam.sarsaProj step0.2).selectAction (seam.featProj step0.2 p1) p1.available
      (seam.rngProj step0.2)).1
    have hStep1 :
        Step1Inv seam.latentDim seam.latentBound step0.1 hit (seam.sarsaProj step1.2) := by
      rw [hS2]
      exact realSwiftSarsa_step1_holds seam.latentBoundNonneg seam.latentBoundLeOne
        step0.1 hit (seam.sarsaProj step0.2) hStep0 (seam.featProj step0.2 p1)
        (seam.feat_biasBounded step0.2 p1).allFinite p1.available sel1.action g1
        sel1.targetProb.value sel1.behaviorProb.value
    have hQ := realSwiftSarsa_step2_qBounds seam.latentDimBound seam.latentBoundNonneg
      seam.latentBoundLeOne seam.cauchyBudget step0.1 hit (seam.sarsaProj step1.2) hStep1
      (seam.featProj step1.2 p0) (seam.feat_biasBounded step1.2 p0)
    have hEps1Le : numerical32 (seam.sarsaProj step0.2).epsilon.value ≤
        numerical32 defaultSarsaConfig.initialEpsilon.value := by rw [hS1]; exact hEps1 hEps0Le
    refine ⟨hQ.1, hQ.2.1, hQ.2.2.1, le_trans hQ.2.2.2.1 (by norm_num),
      le_trans (by norm_num) hQ.2.2.2.2, by rw [hS2]; exact hEps2 hEps1Le⟩
def defaultInitialEpsilon32 : Binary32 := ⟨Acorn.Constants.optionEpsilonBits⟩
theorem defaultSarsaConfig_initialEpsilon_eq :
    defaultSarsaConfig.initialEpsilon.value = defaultInitialEpsilon32 := by decide
def seedExploresAt2 (seedToRng : UInt64 → Rng.Xoshiro256) (seed : UInt64) : Bool :=
  (Rng.advance 6 (seedToRng seed)).nextF64.1.less (Conversion.widen defaultInitialEpsilon32)
private theorem b64_less_false_of_widen_le (x : Binary64) (e1 e2 : Binary32)
    (hx : x.Finite) (he1 : e1.Finite) (he2 : e2.Finite) (hLe : numerical32 e1 ≤ numerical32 e2)
    (hFalse : x.less (Conversion.widen e2) = false) : x.less (Conversion.widen e1) = false := by
  have hw1 := Conversion.widen_finite e1 he1; have hw2 := Conversion.widen_finite e2 he2
  rw [numerical64_less x _ hx hw2, numerical_widen_exact e2 he2, decide_eq_false_iff_not,
    not_lt] at hFalse
  rw [numerical64_less x _ hx hw1, numerical_widen_exact e1 he1]
  exact decide_eq_false (not_lt.mpr (le_trans hLe hFalse))
private theorem nextF64_finite (rng : Rng.Xoshiro256) : rng.nextF64.1.Finite :=
  fraction_finite (Rng.Fraction53.ofWord rng.next.1)
theorem BlendedMaskedControlSeam.joint_solves_of_not_explores
    {AgentState : WireInterface → Type} {factory : PolyWireFactory AgentState}
    (seam : BlendedMaskedControlSeam factory) (seed : UInt64)
    (hNoExp : seedExploresAt2 seam.seedToRng seed = false) (target : Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface) :
    let w := permutePolyWorld π (relabelPolyWorld σ (binaryProbeWorld target))
    (π.invFun (PolyKernel.actionAt w (wireFactoryPolyAgent factory binaryProbeWireInterface seed)
      (0, false) 2)).val = target.val := by
  let w := permutePolyWorld π (relabelPolyWorld σ (binaryProbeWorld target))
  let agent : PolyAgent binaryProbeInterface :=
    wireFactoryPolyAgent factory binaryProbeWireInterface seed
  have hActEq := wireFactoryPolyAgent_act_eq factory binaryProbeWireInterface seed seam.step_legal
  have hMask := permuteActionMask_all π
  have hPerRW : ∀ st : ℕ × Bool, w.percept st =
      if st.1 = 1 then binaryProbePercept (if st.2 then Binary32.one else Binary32.one.negate)
      else binaryProbePercept Binary32.zero := fun st => by
    change permutePolyPercept π (relabelPolyPercept σ ((binaryProbeWorld target).percept st)) = _
    rw [relabelPolyPercept_binaryProbe]; unfold binaryProbeWorld; dsimp only
    split
    · cases st.2 <;> simp [permutePolyPercept, binaryProbePercept, hMask]
    · simp [permutePolyPercept, binaryProbePercept, hMask]
  let m0 : agent.Memory := factory.init binaryProbeWireInterface seed
  let p0 := binaryProbePercept Binary32.zero
  let step0 := factory.step binaryProbeWireInterface m0 p0
  let hit : Bool := decide ((π.invFun step0.1).val = target.val)
  let p1 := binaryProbePercept (if hit then Binary32.one else Binary32.one.negate)
  let step1 := factory.step binaryProbeWireInterface step0.2 p1
  let p2 := binaryProbePercept Binary32.zero
  have hp0 : PolyKernel.perceptAt w agent (0, false) 0 = p0 := by
    change w.percept (0, false) = _; rw [hPerRW]; rfl
  have ha0 : PolyKernel.actionAt w agent (0, false) 0 = step0.1 :=
    (congrArg (fun p => (agent.act m0 p).1) hp0).trans (congrArg Prod.fst (hActEq m0 p0))
  have hm1 : PolyKernel.memoryAt w agent (0, false) 1 = step0.2 :=
    (congrArg (fun p => (agent.act m0 p).2) hp0).trans (congrArg Prod.snd (hActEq m0 p0))
  have hp1 : PolyKernel.perceptAt w agent (0, false) 1 = p1 := by
    change w.percept (if (0 : ℕ) = 0 then
      (1, decide ((π.invFun (PolyKernel.actionAt w agent (0, false) 0)).val = target.val))
      else (1, false)) = _
    rw [ha0]; simp only [↓reduceIte, hPerRW]; rfl
  have hm2 : PolyKernel.memoryAt w agent (0, false) 2 = step1.2 :=
    (congrArg (fun x : agent.Memory × PolyPercept binaryProbeInterface => (agent.act x.1 x.2).2)
      (Prod.ext hm1 hp1 :
        (PolyKernel.memoryAt w agent (0, false) 1, PolyKernel.perceptAt w agent (0, false) 1) =
        (step0.2, p1))).trans (congrArg Prod.snd (hActEq step0.2 p1))
  have hp2 : PolyKernel.perceptAt w agent (0, false) 2 = p2 := by
    change w.percept (PolyKernel.stateAt w agent (0, false) 2) = _
    rw [hPerRW (PolyKernel.stateAt w agent (0, false) 2),
      binaryProbeWorld_state_fst target π σ agent 2]; rfl
  have hRng2 : seam.rngProj step1.2 = Rng.advance 6 (seam.seedToRng seed) := by
    rw [(seam.step_select step0.2 p1).2, selectMaskedAction_rng_advance2,
      (seam.step_select m0 p0).2, selectMaskedAction_rng_advance2, seam.init_rng seed,
      ← Rng.advance_add]
  have hSep := seam.probe2_separated seed hit
  have hNoExp2 : (seam.rngProj step1.2).nextF64.1.less
      (Conversion.widen (seam.epsProj step1.2).value) = false := by
    rw [hRng2]
    exact b64_less_false_of_widen_le _ (seam.epsProj step1.2).value
      defaultSarsaConfig.initialEpsilon.value (nextF64_finite _)
      (seam.epsProj step1.2).legal.1 defaultSarsaConfig.initialEpsilon.legal.1 hSep.2.2.2.2.2
      (by rw [defaultSarsaConfig_initialEpsilon_eq]; exact hNoExp)
  have ha2 : PolyKernel.actionAt w agent (0, false) 2 =
      if hit then step0.1 else otherFin2 step0.1 :=
    ((congrArg (fun x : agent.Memory × PolyPercept binaryProbeInterface => (agent.act x.1 x.2).1)
      (Prod.ext hm2 hp2 :
        (PolyKernel.memoryAt w agent (0, false) 2, PolyKernel.perceptAt w agent (0, false) 2) =
        (step1.2, p2))).trans (congrArg Prod.fst (hActEq step1.2 p2))).trans
      ((seam.step_select step1.2 p2).1.trans
        (selectMaskedAction_twoArm_sign_picks (seam.valProj step1.2 p2) step0.1 hit
          hSep.1 hSep.2.1 hSep.2.2.1 hSep.2.2.2.1 hSep.2.2.2.2.1
          (seam.epsProj step1.2) seam.targetEps (seam.rngProj step1.2) hNoExp2))
  change (π.invFun (PolyKernel.actionAt w agent (0, false) 2)).val = target.val; rw [ha2]
  by_cases hHit : hit = true
  · simp only [hHit, ↓reduceIte]; exact of_decide_eq_true hHit
  · have hHitF := Bool.eq_false_iff.mpr hHit
    rw [hHitF]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hNe : (π.invFun step0.1).val ≠ target.val := of_decide_eq_false hHitF
    have hValNe : (π.invFun (otherFin2 step0.1)).val ≠ (π.invFun step0.1).val := fun hv =>
      otherFin2_ne step0.1 ((π.right_inv (otherFin2 step0.1)).symm.trans
        ((congrArg π.toFun (Fin.ext hv)).trans (π.right_inv step0.1)))
    have h1 : (π.invFun (otherFin2 step0.1)).val < 2 := (π.invFun (otherFin2 step0.1)).isLt
    have h2 : (π.invFun step0.1).val < 2 := (π.invFun step0.1).isLt
    have h3 : target.val < 2 := target.isLt; omega
end AcornVerif.V2.AgentV2Frame2
