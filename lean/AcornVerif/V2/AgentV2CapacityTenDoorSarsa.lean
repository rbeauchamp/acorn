module

public import AcornVerif.V2.AgentV2Frame2
public import AcornVerif.V2.AgentV2Frame2Float
public import AcornVerif.V2.AgentV2CapacityMemory

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityTenDoorSarsa

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire
open Acorn.RealSwiftTd
open Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2Core
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Float
open AcornVerif.V2.AgentV2CapacityMemory
open Float.Model (Format)

def tenDoorEmptyObs : StructuredObs 0 0 where
  tokens := []
  tokensBounded := Nat.zero_le 0
  scalars := Vector.replicate 0 ⟨Binary32.zero, by decide⟩
  scalarMask := Vector.replicate 0 false

def tenDoorPolyPercept (reward : Binary32) : PolyPercept tenDoorPolyInterface where
  obs := tenDoorEmptyObs
  available := ActionMask.all tenDoorPolyInterface.maxActions
  reward := reward
  signals := Vector.replicate 0 Binary32.zero

theorem q_nat_le10 (a b : Nat) (h : Nat.ble a b = true) : (a : ℚ) ≤ (b : ℚ) :=
  Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

theorem q_neg_nat_le_zero10 (a : Nat) : -(a : ℚ) ≤ 0 :=
  neg_nonpos.mpr (Nat.cast_nonneg a)

theorem q_hitSign_abs10 (hit : Bool) : |hitSign hit| = 1 := by
  cases hit <;> simp only [hitSign, ↓reduceIte, Bool.false_eq_true, abs_one, abs_neg]

theorem q_hitSign_sq10 (hit : Bool) : hitSign hit * hitSign hit = 1 := by
  cases hit <;> simp only [hitSign, ↓reduceIte, Bool.false_eq_true, mul_one, neg_mul, one_mul,
    neg_neg]

theorem q_zero_of_le_and_neg_le10 {x : ℚ} (h1 : 0 ≤ x) (h2 : 0 ≤ -x) : x = 0 :=
  le_antisymm (neg_nonneg.mp h2) h1

theorem q_nat_add_le10 (a b c : Nat) (h : Nat.ble (a + b) c = true) :
    (a : ℚ) + (b : ℚ) ≤ (c : ℚ) := by
  rw [← Nat.cast_add]; exact q_nat_le10 (a + b) c h

theorem q_div_mul_nat_le_nat10 (a b c d : Nat) (hb : Nat.ble 1 b = true)
    (h : Nat.ble (a * c) (d * b) = true) : ((a : ℚ) / (b : ℚ)) * (c : ℚ) ≤ (d : ℚ) := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr (Nat.le_of_ble_eq_true hb)),
    ← Nat.cast_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

theorem q_abs_le_of_sub_le10 {a b c d : ℚ} (h1 : |a - b| ≤ c) (h2 : |b| ≤ d) :
    |a| ≤ d + c := by
  have hTri := abs_sub_abs_le_abs_sub a b
  exact sub_le_iff_le_add'.mp (hTri.trans h1) |>.trans (add_le_add h2 le_rfl)

theorem q_div_pos10 (a b : Nat) (ha : Nat.ble 1 a = true) (hb : Nat.ble 1 b = true) :
    (0 : ℚ) < (a : ℚ) / (b : ℚ) :=
  div_pos (Nat.cast_pos.mpr (Nat.le_of_ble_eq_true ha))
    (Nat.cast_pos.mpr (Nat.le_of_ble_eq_true hb))

theorem vec_get_replicate10 {α : Type} {n : Nat} (a : α) (i : Fin n) :
    (Vector.replicate n a).get i = a := Vector.getElem_replicate i.isLt

theorem vec_get_set_self10 {α : Type} {n : Nat} (v : Vector α n) (a : α) (i : Fin n) :
    (v.set i.val a i.isLt).get i = a := Vector.getElem_set_self i.isLt

theorem vec_get_set_ne10 {α : Type} {n : Nat} (v : Vector α n) (a : α)
    {i j : Fin n} (h : i.val ≠ j.val) :
    (v.set i.val a i.isLt).get j = v.get j := Vector.getElem_set_ne i.isLt j.isLt h

theorem vec_get_map10 {α β : Type} {n : Nat} (f : α → β) (v : Vector α n) (i : Fin n) :
    (v.map f).get i = f (v.get i) := Vector.getElem_map f i.isLt

theorem vec_get_mapFinIdx10 {α β : Type} {n : Nat} (v : Vector α n)
    (f : (k : Nat) → α → k < n → β) (i : Fin n) :
    (v.mapFinIdx f).get i = f i.val (v.get i) i.isLt := Vector.getElem_mapFinIdx i.isLt

theorem b32_eq_of_num_nonzero10 (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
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

theorem b64_add_zero_zero10 (x y : Binary64) (hx : x.Finite) (hy : y.Finite)
    (hx0 : numerical64 x = 0) (hy0 : numerical64 y = 0) :
    (x.add y).Finite ∧ numerical64 (x.add y) = 0 := by
  have hF := (binary64_add_finite_error x y hx hy
    (by rw [hx0, hy0, add_zero, abs_zero]; exact Nat.cast_nonneg _)).1
  have hR := binary64_add_roundNearestEven x y hx hy hF
  rw [hx0, hy0, Rat.cast_zero, zero_add, roundNearestEven_zero] at hR
  exact ⟨hF, Rat.cast_inj (α := ℝ) |>.mp (hR.trans Rat.cast_zero.symm)⟩

theorem dotReduce32_zero_widen10 {dim : Nat} (lhs rhs : Fin dim → Binary32)
    (hL : ∀ i : Fin dim, (lhs i).Finite ∧ numerical32 (lhs i) = 0)
    (hR : ∀ i : Fin dim, (rhs i).Finite) :
    ((dotReduce32Costed fun i =>
      (Conversion.widen (lhs i)).mul (Conversion.widen (rhs i))).val).Finite ∧
    numerical32 (dotReduce32Costed fun i =>
      (Conversion.widen (lhs i)).mul (Conversion.widen (rhs i))).val = 0 := by
  let term : Fin dim → Binary64 :=
    fun i => (Conversion.widen (lhs i)).mul (Conversion.widen (rhs i))
  have hZero : ∀ i : Fin dim, (term i).Finite ∧ numerical64 (term i) = 0 := fun i =>
    b64_mul_zero_l _ _ (Conversion.widen_finite _ (hL i).1) (Conversion.widen_finite _ (hR i))
      (by rw [numerical_widen_exact _ (hL i).1, (hL i).2])
  have hFold : ∀ (xs : List (Fin dim)) (acc : Binary64), acc.Finite → numerical64 acc = 0 →
      (xs.foldl (fun a idx => a.add (term idx)) acc).Finite ∧
        numerical64 (xs.foldl (fun a idx => a.add (term idx)) acc) = 0 := by
    intro xs; induction xs with
    | nil => intro acc hF h0; exact ⟨hF, h0⟩
    | cons x rest ih =>
      intro acc hF h0
      have hS := b64_add_zero_zero10 acc (term x) hF (hZero x).1 h0 (hZero x).2
      exact ih _ hS.1 hS.2
  have h64 := hFold (List.finRange dim) (Binary64.ofUInt64 0) binary64_zero_finite
    binary64_zero_numerical
  simp only [dotReduce32Costed, dotReduce64Costed, CostedWith.bind_val, CostedWith.finRange_val,
    CostedWith.foldl_val, CostedWith.op_val]
  exact narrow_zero_of_num64 _ h64.1 h64.2

private theorem tdError_exact_zero_boot_vOld10 (r gamma boot vOld : Binary32)
    (hr : r.Finite) (hrB : |numerical32 r| ≤ 4) (hBootF : boot.Finite)
    (hBoot0 : numerical32 boot = 0) (hvOldF : vOld.Finite) (hvOld0 : numerical32 vOld = 0) :
    (tdError r gamma boot vOld).Finite ∧
      numerical32 (tdError r gamma boot vOld) = numerical32 r := by
  unfold tdError
  have hGF := (Acorn.Poly.unitInterval.saturate_contains gamma).1
  set gn := (Conversion.widen (Acorn.Poly.unitInterval.saturate gamma)).mul (Conversion.widen boot)
  have hMul := b64_mul_zero_r _ _ (Conversion.widen_finite _ hGF)
    (Conversion.widen_finite _ hBootF) (by rw [numerical_widen_exact _ hBootF, hBoot0])
  have hWrF := Conversion.widen_finite r hr
  have hAdd := b64_add_zero_r _ gn hWrF hMul.1 hMul.2
    (by rw [numerical_widen_exact r hr]; exact hrB.trans (q_nat_le10 4 1000000 rfl))
  have hAddN : numerical64 ((Conversion.widen r).add gn) = numerical32 r :=
    hAdd.2.trans (numerical_widen_exact r hr)
  have hWvF := Conversion.widen_finite vOld hvOldF
  set diff64 := ((Conversion.widen r).add gn).sub (Conversion.widen vOld)
  have hSubF := (binary64_sub_finite_error _ _ hAdd.1 hWvF (by
    rw [hAddN, numerical_widen_exact vOld hvOldF, hvOld0, sub_zero]
    exact hrB.trans (q_nat_le10 4 1000000 rfl))).1
  have hSubR := binary64_sub_roundNearestEven _ _ hAdd.1 hWvF hSubF
  rw [numerical_widen_exact vOld hvOldF, hvOld0, Rat.cast_zero, sub_zero,
    roundNearestEven_exact64 _ hAdd.1] at hSubR
  have hSubN : numerical64 diff64 = numerical32 r :=
    (Rat.cast_inj (α := ℝ) |>.mp hSubR).trans hAddN
  have hNarF : (Conversion.narrow diff64).Finite :=
    narrow_finite_of_abs_le diff64 hSubF
      (by rw [hSubN]; exact hrB.trans (q_nat_le10 4 1000000 rfl))
  have hNarR := narrow_roundNearestEven diff64 hSubF hNarF
  rw [hSubN, roundNearestEven_exact32 r hr] at hNarR
  exact ⟨hNarF, Rat.cast_inj.mp hNarR⟩

private theorem b64_zero_mul_widen_zero :
    (Conversion.widen Binary32.zero).mul (Conversion.widen Binary32.zero) =
      Binary64.ofUInt64 0 := by decide

private theorem b64_zero_mul_widen_one :
    (Conversion.widen Binary32.zero).mul (Conversion.widen Binary32.one) =
      Binary64.ofUInt64 0 := by decide

private theorem b64_ofUInt64_zero_add :
    (Binary64.ofUInt64 0).add (Binary64.ofUInt64 0) = Binary64.ofUInt64 0 := by decide

private theorem narrow_ofUInt64_zero :
    Conversion.narrow (Binary64.ofUInt64 0) = Binary32.zero := by decide

private theorem dotReduce32_zeroBias_eq_zero10 :
    (dotReduce32Costed fun i : Fin (tenDoorCfg.latentDim + 1) =>
      (Conversion.widen Binary32.zero).mul
        (Conversion.widen ((zeroBiasFeatures tenDoorCfg).get i))).val = Binary32.zero := by
  have hTerm : ∀ i : Fin (tenDoorCfg.latentDim + 1),
      (Conversion.widen Binary32.zero).mul
        (Conversion.widen ((zeroBiasFeatures tenDoorCfg).get i)) =
          Binary64.ofUInt64 0 := fun i => by
    by_cases hi : i.val < tenDoorCfg.latentDim
    · have h0 : (zeroBiasFeatures tenDoorCfg).get i = Binary32.zero :=
        zeroBiasFeatures_latent_zero tenDoorCfg ⟨i.val, hi⟩
      rw [h0]; exact b64_zero_mul_widen_zero
    · have hVal : i.val = tenDoorCfg.latentDim :=
        Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.le_of_not_lt hi)
      have hBias : (zeroBiasFeatures tenDoorCfg).get i = Binary32.one := by
        have hEq : (⟨i.val, i.isLt⟩ : Fin tenDoorCfg.controlDim) =
            ⟨tenDoorCfg.latentDim, Nat.lt_succ_self _⟩ := Fin.ext hVal
        change (zeroBiasFeatures tenDoorCfg).get ⟨i.val, i.isLt⟩ = Binary32.one
        rw [hEq]; exact zeroBiasFeatures_bias_one tenDoorCfg
      rw [hBias]; exact b64_zero_mul_widen_one
  have hFold : ∀ (xs : List (Fin (tenDoorCfg.latentDim + 1))),
      xs.foldl (fun a idx => a.add ((Conversion.widen Binary32.zero).mul
        (Conversion.widen ((zeroBiasFeatures tenDoorCfg).get idx))))
        (Binary64.ofUInt64 0) = Binary64.ofUInt64 0 := by
    intro xs; induction xs with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.foldl_cons, hTerm x, b64_ofUInt64_zero_add]
      exact ih
  simp only [dotReduce32Costed, dotReduce64Costed, CostedWith.bind_val, CostedWith.finRange_val,
    CostedWith.foldl_val, CostedWith.op_val]
  rw [hFold (List.finRange (tenDoorCfg.latentDim + 1))]
  exact narrow_ofUInt64_zero

private theorem tdError_zero_boot_zero10 (gamma boot : Binary32)
    (hBootF : boot.Finite) (hBoot0 : numerical32 boot = 0) :
    tdError Binary32.zero gamma boot Binary32.zero = Binary32.zero := by
  unfold tdError; dsimp only
  have hGF := (Acorn.Poly.unitInterval.saturate_contains gamma).1
  set gn := (Conversion.widen (Acorn.Poly.unitInterval.saturate gamma)).mul (Conversion.widen boot)
  have hMul := b64_mul_zero_r _ _ (Conversion.widen_finite _ hGF)
    (Conversion.widen_finite _ hBootF) (by rw [numerical_widen_exact _ hBootF, hBoot0])
  rcases b64_eq_zero_or_negZero gn hMul.1 hMul.2 with hZ | hZ <;> rw [hZ] <;> decide

private theorem secondLoopCosted_slot_weight10 {cfg : RealSwiftTdConfig} {dim : Nat}
    (st : RealSwiftTdState cfg dim) (features : Vector Binary32 dim) (idx : Fin dim) :
    ((st.secondLoopCosted features).val.1.slots.get idx).weight = (st.slots.get idx).weight := by
  unfold RealSwiftTdState.secondLoopCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.mapFinIdx_val]
  rw [vec_get_mapFinIdx10]; unfold secondLoopSlot; split <;> rfl

private theorem realSwiftTd_predict_eq_of_weights10 {cfg : RealSwiftTdConfig} {dim : Nat}
    (h1 h2 : RealSwiftTdState cfg dim) (phi : Vector Binary32 dim)
    (hW : ∀ i : Fin dim, (h1.slots.get i).weight = (h2.slots.get i).weight) :
    h1.predict phi = h2.predict phi := by
  unfold RealSwiftTdState.predict RealSwiftTdState.predictCosted
  apply congrArg CostedWith.val; apply congrArg dotReduce32Costed
  funext i; rw [hW i]

private theorem td_initial_predict_zeroBias10 :
    (RealSwiftTdState.initial defaultControlConfig (tenDoorCfg.latentDim + 1)).predict
      (zeroBiasFeatures tenDoorCfg) = Binary32.zero := by
  unfold RealSwiftTdState.predict RealSwiftTdState.predictCosted
  have hArg : (fun idx : Fin (tenDoorCfg.latentDim + 1) =>
      (Conversion.widen
        (((RealSwiftTdState.initial defaultControlConfig
          (tenDoorCfg.latentDim + 1)).slots.get idx).weight.value)).mul
      (Conversion.widen ((zeroBiasFeatures tenDoorCfg).get idx))) =
      (fun idx : Fin (tenDoorCfg.latentDim + 1) =>
        (Conversion.widen Binary32.zero).mul
          (Conversion.widen ((zeroBiasFeatures tenDoorCfg).get idx))) := by
    funext idx
    change (Conversion.widen
      (((Vector.replicate (tenDoorCfg.latentDim + 1)
        (Slot.initial defaultControlConfig)).get idx).weight.value)).mul _ = _
    rw [vec_get_replicate10]; rfl
  exact (congrArg (fun f => (dotReduce32Costed f).val) hArg).trans dotReduce32_zeroBias_eq_zero10

theorem realSwiftSarsa_tenDoor_step0_sim (a0 : Fin 10)
    (gamma targetProb behaviorProb : Binary32) :
    let s0_10 := RealSwiftSarsaState.initial defaultSarsaConfig
      (tenDoorCfg.latentDim + 1) tenDoorPolyInterface.maxActions
    let s0_2 := RealSwiftSarsaState.initial defaultSarsaConfig
      (tenDoorCfg.latentDim + 1) binaryProbeInterface.maxActions
    let s1_10 := (s0_10.step ⟨zeroBiasFeatures tenDoorCfg,
      ActionMask.all tenDoorPolyInterface.maxActions, a0, Binary32.zero,
      gamma, targetProb, behaviorProb⟩).1
    let s1_2 := (s0_2.step ⟨zeroBiasFeatures tenDoorCfg,
      ActionMask.all binaryProbeInterface.maxActions, ⟨0, by decide⟩, Binary32.zero,
      gamma, targetProb, behaviorProb⟩).1
    s1_10.vOld = s1_2.vOld ∧ s1_10.vDelta = s1_2.vDelta ∧
      s1_10.heads.get a0 = s1_2.heads.get ⟨0, by decide⟩ ∧
      ∀ b : Fin 10, b ≠ a0 → s1_10.heads.get b = s1_2.heads.get ⟨1, by decide⟩ := by
  intro s0_10 s0_2 s1_10 s1_2
  have hVals10 : (s0_10.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val =
      Vector.replicate tenDoorPolyInterface.maxActions.word.toNat Binary32.zero := by
    apply Vector.ext; intro i hi
    have hG : (s0_10.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val.get ⟨i, hi⟩ =
        (s0_10.heads.get ⟨i, hi⟩).predict (zeroBiasFeatures tenDoorCfg) := by
      unfold RealSwiftSarsaState.predictAllCosted RealSwiftTdState.predict
      simp only [CostedWith.mapVector_val]; exact vec_get_map10 _ _ ⟨i, hi⟩
    change (s0_10.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val.get ⟨i, hi⟩ =
      (Vector.replicate _ Binary32.zero).get ⟨i, hi⟩
    rw [hG, vec_get_replicate10]
    change ((Vector.replicate _ (RealSwiftTdState.initial defaultControlConfig
      (tenDoorCfg.latentDim + 1))).get ⟨i, hi⟩).predict (zeroBiasFeatures tenDoorCfg) = _
    rw [vec_get_replicate10]
    exact td_initial_predict_zeroBias10
  have hVals2 : (s0_2.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val =
      Vector.replicate binaryProbeInterface.maxActions.word.toNat Binary32.zero := by
    apply Vector.ext; intro i hi
    have hG : (s0_2.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val.get ⟨i, hi⟩ =
        (s0_2.heads.get ⟨i, hi⟩).predict (zeroBiasFeatures tenDoorCfg) := by
      unfold RealSwiftSarsaState.predictAllCosted RealSwiftTdState.predict
      simp only [CostedWith.mapVector_val]; exact vec_get_map10 _ _ ⟨i, hi⟩
    change (s0_2.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val.get ⟨i, hi⟩ =
      (Vector.replicate _ Binary32.zero).get ⟨i, hi⟩
    rw [hG, vec_get_replicate10]
    change ((Vector.replicate _ (RealSwiftTdState.initial defaultControlConfig
      (tenDoorCfg.latentDim + 1))).get ⟨i, hi⟩).predict (zeroBiasFeatures tenDoorCfg) = _
    rw [vec_get_replicate10]
    exact td_initial_predict_zeroBias10
  let decay0 := (Acorn.Poly.unitInterval.saturate gamma).mul
    (traceCoeff defaultSarsaConfig.traceMode defaultControlConfig.lambda.value
      targetProb behaviorProb)
  let hInit : RealSwiftTdState defaultSarsaConfig.td (tenDoorCfg.latentDim + 1) :=
    RealSwiftTdState.initial defaultSarsaConfig.td (tenDoorCfg.latentDim + 1)
  let hCred : RealSwiftTdState defaultSarsaConfig.td (tenDoorCfg.latentDim + 1) :=
    (hInit.firstLoopCosted Binary32.zero .zero decay0 .one).val
  have hBoot10 := maskedExpectedValue_finite_bounded
    (s0_10.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val
    (ActionMask.all tenDoorPolyInterface.maxActions) defaultSarsaConfig.targetEpsilon 0
    (fun a => by
      rw [hVals10, vec_get_replicate10]
      exact ⟨binary32_zero_finite, by rw [binary32_zero_numerical, abs_zero]⟩)
  have hD10Eq : tdError Binary32.zero gamma
      (maskedExpectedValueCosted (s0_10.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val
        (ActionMask.all tenDoorPolyInterface.maxActions) defaultSarsaConfig.targetEpsilon).val
      s0_10.vOld.value = Binary32.zero :=
    tdError_zero_boot_zero10 gamma _ hBoot10.1 (abs_nonpos_iff.mp hBoot10.2)
  have hBoot2 := maskedExpectedValue_finite_bounded
    (s0_2.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val
    (ActionMask.all binaryProbeInterface.maxActions) defaultSarsaConfig.targetEpsilon 0
    (fun a => by
      rw [hVals2, vec_get_replicate10]
      exact ⟨binary32_zero_finite, by rw [binary32_zero_numerical, abs_zero]⟩)
  have hD2Eq : tdError Binary32.zero gamma
      (maskedExpectedValueCosted (s0_2.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val
        (ActionMask.all binaryProbeInterface.maxActions) defaultSarsaConfig.targetEpsilon).val
      s0_2.vOld.value = Binary32.zero :=
    tdError_zero_boot_zero10 gamma _ hBoot2.1 (abs_nonpos_iff.mp hBoot2.2)
  have hStep10 : s1_10 =
      { s0_10 with
        heads := (Vector.replicate 10 hCred).set a0.val
          (hCred.secondLoopCosted (zeroBiasFeatures tenDoorCfg)).val.1 a0.isLt
        vOld := Bounded32.projectSymmetric defaultControlConfig.valueBound Binary32.zero
        vDelta := Bounded32.projectSymmetric defaultControlConfig.valueBound
          (hCred.secondLoopCosted (zeroBiasFeatures tenDoorCfg)).val.2 } := by
    let d0 := tdError Binary32.zero gamma
      (maskedExpectedValueCosted (s0_10.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val
        (ActionMask.all tenDoorPolyInterface.maxActions) defaultSarsaConfig.targetEpsilon).val
      s0_10.vOld.value
    let cred := s0_10.heads.map fun h =>
      (h.firstLoopCosted d0 s0_10.vDelta.value decay0 .one).val
    have hRaw : s1_10 =
        { s0_10 with
          heads := cred.set a0.val
            ((cred.get a0).secondLoopCosted (zeroBiasFeatures tenDoorCfg)).val.1 a0.isLt
          vOld := Bounded32.projectSymmetric defaultControlConfig.valueBound
            ((s0_10.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val.get a0)
          vDelta := Bounded32.projectSymmetric defaultControlConfig.valueBound
            ((cred.get a0).secondLoopCosted (zeroBiasFeatures tenDoorCfg)).val.2 } := by
      simp only [s1_10, RealSwiftSarsaState.step, RealSwiftSarsaState.stepCosted,
        sarsaBootstrapCosted, CostedWith.bind_val, CostedWith.op_val, CostedWith.mapVector_val]
      rfl
    have hCred10 : cred = Vector.replicate tenDoorPolyInterface.maxActions.word.toNat hCred := by
      apply Vector.ext; intro i hi
      change (cred.get ⟨i, hi⟩) =
        (Vector.replicate tenDoorPolyInterface.maxActions.word.toNat hCred).get ⟨i, hi⟩
      dsimp only [cred]; rw [vec_get_map10, vec_get_replicate10]
      have hHead0 : s0_10.heads.get ⟨i, hi⟩ = hInit := vec_get_replicate10 hInit ⟨i, hi⟩
      rw [hHead0, show d0 = Binary32.zero from hD10Eq]; rfl
    have hG10 : (Vector.replicate tenDoorPolyInterface.maxActions.word.toNat hCred).get a0 =
        hCred := vec_get_replicate10 hCred a0
    have hZ10 : (Vector.replicate tenDoorPolyInterface.maxActions.word.toNat Binary32.zero).get a0 =
        Binary32.zero := vec_get_replicate10 Binary32.zero a0
    rw [hRaw, hCred10, hVals10, hG10, hZ10]; rfl
  have hStep2 : s1_2 =
      { s0_2 with
        heads := (Vector.replicate 2 hCred).set 0
          (hCred.secondLoopCosted (zeroBiasFeatures tenDoorCfg)).val.1 (by decide)
        vOld := Bounded32.projectSymmetric defaultControlConfig.valueBound Binary32.zero
        vDelta := Bounded32.projectSymmetric defaultControlConfig.valueBound
          (hCred.secondLoopCosted (zeroBiasFeatures tenDoorCfg)).val.2 } := by
    let d0 := tdError Binary32.zero gamma
      (maskedExpectedValueCosted (s0_2.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val
        (ActionMask.all binaryProbeInterface.maxActions) defaultSarsaConfig.targetEpsilon).val
      s0_2.vOld.value
    let cred := s0_2.heads.map fun h =>
      (h.firstLoopCosted d0 s0_2.vDelta.value decay0 .one).val
    have hRaw : s1_2 =
        { s0_2 with
          heads := cred.set 0
            ((cred.get ⟨0, by decide⟩).secondLoopCosted (zeroBiasFeatures tenDoorCfg)).val.1
            (by decide)
          vOld := Bounded32.projectSymmetric defaultControlConfig.valueBound
            ((s0_2.predictAllCosted (zeroBiasFeatures tenDoorCfg)).val.get ⟨0, by decide⟩)
          vDelta := Bounded32.projectSymmetric defaultControlConfig.valueBound
            ((cred.get ⟨0, by decide⟩).secondLoopCosted
              (zeroBiasFeatures tenDoorCfg)).val.2 } := by
      simp only [s1_2, RealSwiftSarsaState.step, RealSwiftSarsaState.stepCosted,
        sarsaBootstrapCosted, CostedWith.bind_val, CostedWith.op_val, CostedWith.mapVector_val]
      rfl
    have hCred2 : cred = Vector.replicate binaryProbeInterface.maxActions.word.toNat hCred := by
      apply Vector.ext; intro i hi
      change (cred.get ⟨i, hi⟩) =
        (Vector.replicate binaryProbeInterface.maxActions.word.toNat hCred).get ⟨i, hi⟩
      dsimp only [cred]; rw [vec_get_map10, vec_get_replicate10]
      have hHead0 : s0_2.heads.get ⟨i, hi⟩ = hInit := vec_get_replicate10 hInit ⟨i, hi⟩
      rw [hHead0, show d0 = Binary32.zero from hD2Eq]; rfl
    have hG2 : (Vector.replicate binaryProbeInterface.maxActions.word.toNat hCred).get
        ⟨0, by decide⟩ = hCred := vec_get_replicate10 hCred ⟨0, by decide⟩
    have hZ2 : (Vector.replicate binaryProbeInterface.maxActions.word.toNat Binary32.zero).get
        ⟨0, by decide⟩ = Binary32.zero := vec_get_replicate10 Binary32.zero ⟨0, by decide⟩
    rw [hRaw, hCred2, hVals2, hG2, hZ2]; rfl
  rw [hStep10, hStep2]
  refine ⟨rfl, rfl, ?_, fun b hb => ?_⟩
  · dsimp only
    exact (vec_get_set_self10 _ _ a0).trans (vec_get_set_self10 _ _ ⟨0, by decide⟩).symm
  · dsimp only
    have hNeA : a0.val ≠ b.val := fun he => hb (Fin.ext he.symm)
    have hL := (vec_get_set_ne10 (Vector.replicate 10 hCred)
      (hCred.secondLoopCosted (zeroBiasFeatures tenDoorCfg)).val.1 hNeA).trans
      (vec_get_replicate10 hCred b)
    have hR := (vec_get_set_ne10 (i := (⟨0, by decide⟩ : Fin 2)) (j := ⟨1, by decide⟩)
      (Vector.replicate 2 hCred)
      (hCred.secondLoopCosted (zeroBiasFeatures tenDoorCfg)).val.1 (by decide)).trans
      (vec_get_replicate10 hCred ⟨1, by decide⟩)
    exact hL.trans hR.symm

theorem realSwiftSarsa_tenDoor_step2_qBounds (a0 a1 : Fin 10) (hit : Bool)
    (gamma0 targetProb0 behaviorProb0 gamma1 targetProb1 behaviorProb1 : Binary32) :
    let phi := zeroBiasFeatures tenDoorCfg
    let s0 := RealSwiftSarsaState.initial defaultSarsaConfig
      (tenDoorCfg.latentDim + 1) tenDoorPolyInterface.maxActions
    let s1 := (s0.step ⟨phi, ActionMask.all tenDoorPolyInterface.maxActions, a0, Binary32.zero,
      gamma0, targetProb0, behaviorProb0⟩).1
    let r1 := if hit then Binary32.one else Binary32.one.negate
    let s2 := (s1.step ⟨phi, ActionMask.all tenDoorPolyInterface.maxActions, a1, r1,
      gamma1, targetProb1, behaviorProb1⟩).1
    let vals := (s2.predictAllCosted phi).val
    (∀ b : Fin 10, b ≠ a0 → (vals.get b).Finite ∧ numerical32 (vals.get b) = 0) ∧
      (vals.get a0).Finite ∧ |numerical32 (vals.get a0)| ≤ 1 ∧
      (1 : ℚ) / 65536 ≤ (if hit then (1 : ℚ) else -1) * numerical32 (vals.get a0) := by
  intro phi s0 s1 r1 s2 vals
  let s0_2 := RealSwiftSarsaState.initial defaultSarsaConfig
    (tenDoorCfg.latentDim + 1) binaryProbeInterface.maxActions
  let s1_2 := (s0_2.step ⟨phi, ActionMask.all binaryProbeInterface.maxActions, ⟨0, by decide⟩,
    Binary32.zero, gamma0, targetProb0, behaviorProb0⟩).1
  let s2_2 := (s1_2.step ⟨phi, ActionMask.all binaryProbeInterface.maxActions, ⟨0, by decide⟩,
    r1, gamma1, targetProb1, behaviorProb1⟩).1
  have hPhiB : BiasBoundedFeatures tenDoorCfg.latentDim 0 phi :=
    ⟨fun j => by
      have h0 : phi.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = Binary32.zero :=
        zeroBiasFeatures_latent_zero tenDoorCfg j
      refine ⟨h0.symm ▸ binary32_zero_finite, ?_⟩
      change |numerical32 (phi.get ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)| ≤ 0
      rw [h0, binary32_zero_numerical, abs_zero],
     zeroBiasFeatures_bias_one tenDoorCfg⟩
  have hSim0 := realSwiftSarsa_tenDoor_step0_sim a0 gamma0 targetProb0 behaviorProb0
  have hInv0_2 : Step0Inv tenDoorCfg.latentDim 0 ⟨0, by decide⟩ s1_2 :=
    realSwiftSarsa_step0_holds (d := tenDoorCfg.latentDim) (B := 0) (by decide) le_rfl zero_le_one
      (by rw [zero_pow (by decide), mul_zero]; exact (q_div_pos10 1 4 rfl rfl).le)
      phi hPhiB (ActionMask.all binaryProbeInterface.maxActions) ⟨0, by decide⟩
      gamma0 targetProb0 behaviorProb0
  have hInv1_2 : Step1Inv tenDoorCfg.latentDim 0 ⟨0, by decide⟩ hit s2_2 :=
    realSwiftSarsa_step1_holds le_rfl zero_le_one ⟨0, by decide⟩ hit s1_2 hInv0_2
      phi hPhiB.allFinite (ActionMask.all binaryProbeInterface.maxActions) ⟨0, by decide⟩
      gamma1 targetProb1 behaviorProb1
  have hQ2 := realSwiftSarsa_step2_qBounds (d := tenDoorCfg.latentDim) (B := 0) (by decide)
    le_rfl zero_le_one
    (by rw [zero_pow (by decide), mul_zero]; exact (q_div_pos10 1 4 rfl rfl).le)
    ⟨0, by decide⟩ hit s2_2 hInv1_2 phi hPhiB
  have hAllW0_10 : ∀ (a : Fin 10) (i : Fin (tenDoorCfg.latentDim + 1)),
      numerical32 ((s1.heads.get a).slots.get i).weight.value = 0 := fun a i => by
    by_cases ha : a = a0
    · subst ha; rw [hSim0.2.2.1]; exact hInv0_2.2.2.2.1 i
    · rw [hSim0.2.2.2 a ha]; exact (hInv0_2.2.2.1 i).1
  have hAllW0_2 : ∀ (a : Fin 2) (i : Fin (tenDoorCfg.latentDim + 1)),
      numerical32 ((s1_2.heads.get a).slots.get i).weight.value = 0 := fun a i => by
    rcases fin2_eq_or_eq_other ⟨0, by decide⟩ a with rfl | rfl
    · exact hInv0_2.2.2.2.1 i
    · exact (hInv0_2.2.2.1 i).1
  have hVals1_10 : ∀ a : Fin 10,
      ((s1.predictAllCosted phi).val.get a).Finite ∧
        numerical32 ((s1.predictAllCosted phi).val.get a) = 0 := fun a => by
    have hG : (s1.predictAllCosted phi).val.get a = (s1.heads.get a).predict phi := by
      unfold RealSwiftSarsaState.predictAllCosted RealSwiftTdState.predict
      simp only [CostedWith.mapVector_val]; exact vec_get_map10 _ _ a
    rw [hG]; unfold RealSwiftTdState.predict RealSwiftTdState.predictCosted
    exact dotReduce32_zero_widen10 (fun i => ((s1.heads.get a).slots.get i).weight.value)
      (fun i => phi.get i)
      (fun i => ⟨((s1.heads.get a).slots.get i).weight.legal.1, hAllW0_10 a i⟩)
      hPhiB.allFinite
  have hVals1_2 : ∀ a : Fin 2,
      ((s1_2.predictAllCosted phi).val.get a).Finite ∧
        numerical32 ((s1_2.predictAllCosted phi).val.get a) = 0 := fun a => by
    have hG : (s1_2.predictAllCosted phi).val.get a = (s1_2.heads.get a).predict phi := by
      unfold RealSwiftSarsaState.predictAllCosted RealSwiftTdState.predict
      simp only [CostedWith.mapVector_val]; exact vec_get_map10 _ _ a
    rw [hG]; unfold RealSwiftTdState.predict RealSwiftTdState.predictCosted
    exact dotReduce32_zero_widen10 (fun i => ((s1_2.heads.get a).slots.get i).weight.value)
      (fun i => phi.get i)
      (fun i => ⟨((s1_2.heads.get a).slots.get i).weight.legal.1, hAllW0_2 a i⟩)
      hPhiB.allFinite
  have hBoot10 := maskedExpectedValue_finite_bounded (s1.predictAllCosted phi).val
    (ActionMask.all tenDoorPolyInterface.maxActions) defaultSarsaConfig.targetEpsilon 0
    (fun a => ⟨(hVals1_10 a).1, by rw [(hVals1_10 a).2, abs_zero]⟩)
  have hBoot2 := maskedExpectedValue_finite_bounded (s1_2.predictAllCosted phi).val
    (ActionMask.all binaryProbeInterface.maxActions) defaultSarsaConfig.targetEpsilon 0
    (fun a => ⟨(hVals1_2 a).1, by rw [(hVals1_2 a).2, abs_zero]⟩)
  have hr1F : r1.Finite := by dsimp only [r1]; cases hit <;> decide
  have hr1Val : numerical32 r1 = hitSign hit := by
    dsimp only [r1]; cases hit
    · change (-1 : ℚ) * ((2 ^ 23 : Nat) : ℚ) * (2 : ℚ) ^ (-23 : Int) = -1
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, mul_assoc, ← zpow_add₀ two_ne_zero]
      exact mul_one (-1)
    · exact binary32_one_numerical
  have hr1B : |numerical32 r1| ≤ 4 := by
    rw [hr1Val, q_hitSign_abs10]; exact q_nat_le10 1 4 rfl
  have hr1Ne : numerical32 r1 ≠ 0 := by
    rw [hr1Val]; cases hit <;> simp [hitSign]
  let delta1_10 := tdError r1 gamma1
    (maskedExpectedValue (s1.predictAllCosted phi).val
      (ActionMask.all tenDoorPolyInterface.maxActions) defaultSarsaConfig.targetEpsilon)
    s1.vOld.value
  let delta1_2 := tdError r1 gamma1
    (maskedExpectedValue (s1_2.predictAllCosted phi).val
      (ActionMask.all binaryProbeInterface.maxActions) defaultSarsaConfig.targetEpsilon)
    s1_2.vOld.value
  have hD10 := tdError_exact_zero_boot_vOld10 r1 gamma1 _ s1.vOld.value hr1F hr1B
    hBoot10.1 (abs_nonpos_iff.mp hBoot10.2) s1.vOld.legal.1 (hSim0.1.symm ▸ hInv0_2.1)
  have hD2 := tdError_exact_zero_boot_vOld10 r1 gamma1 _ s1_2.vOld.value hr1F hr1B
    hBoot2.1 (abs_nonpos_iff.mp hBoot2.2) s1_2.vOld.legal.1 hInv0_2.1
  have hDeltaEq : delta1_10 = delta1_2 :=
    b32_eq_of_num_nonzero10 delta1_10 delta1_2 hD10.1 hD2.1 (hD10.2.trans hD2.2.symm)
      (by exact hD10.2.symm ▸ hr1Ne)
  let decay1 := (Acorn.Poly.unitInterval.saturate gamma1).mul
    (traceCoeff defaultSarsaConfig.traceMode defaultControlConfig.lambda.value
      targetProb1 behaviorProb1)
  have hWeight10 : ∀ (a : Fin tenDoorPolyInterface.maxActions.word.toNat)
      (i : Fin (tenDoorCfg.latentDim + 1)),
      ((s2.heads.get a).slots.get i).weight =
        (((s1.heads.get a).firstLoopCosted delta1_10 s1.vDelta.value decay1 .one).val.slots.get
          i).weight := fun a i => by
    let cred10 := s1.heads.map fun h =>
      (h.firstLoopCosted delta1_10 s1.vDelta.value decay1 .one).val
    have hH : s2.heads =
        cred10.set a1.val ((cred10.get a1).secondLoopCosted phi).val.1 a1.isLt := by
      simp only [s2, RealSwiftSarsaState.step, RealSwiftSarsaState.stepCosted,
        sarsaBootstrapCosted, CostedWith.bind_val, CostedWith.op_val, CostedWith.mapVector_val]
      rfl
    rw [hH]
    by_cases ha : a = a1
    · subst ha
      have hS := vec_get_set_self10 cred10 ((cred10.get a).secondLoopCosted phi).val.1 a
      have hSec := secondLoopCosted_slot_weight10 (cred10.get a)
        (phi : Vector Binary32 (tenDoorCfg.latentDim + 1)) i
      have hMap := vec_get_map10
        (fun h : RealSwiftTdState defaultSarsaConfig.td (tenDoorCfg.latentDim + 1) =>
          (h.firstLoopCosted delta1_10 s1.vDelta.value decay1 .one).val) s1.heads a
      rw [hS, hSec]
      exact congrArg
        (fun h : RealSwiftTdState defaultSarsaConfig.td (tenDoorCfg.latentDim + 1) =>
          (h.slots.get i).weight) hMap
    · have hNe : a1.val ≠ a.val := fun he => ha (Fin.ext he.symm)
      have hS := vec_get_set_ne10 cred10 ((cred10.get a1).secondLoopCosted phi).val.1 hNe
      have hMap := vec_get_map10
        (fun h : RealSwiftTdState defaultSarsaConfig.td (tenDoorCfg.latentDim + 1) =>
          (h.firstLoopCosted delta1_10 s1.vDelta.value decay1 .one).val) s1.heads a
      rw [hS]
      exact congrArg
        (fun h : RealSwiftTdState defaultSarsaConfig.td (tenDoorCfg.latentDim + 1) =>
          (h.slots.get i).weight) hMap
  have hWeight2 : ∀ (a : Fin binaryProbeInterface.maxActions.word.toNat)
      (i : Fin (tenDoorCfg.latentDim + 1)),
      ((s2_2.heads.get a).slots.get i).weight =
        (((s1_2.heads.get a).firstLoopCosted delta1_2 s1_2.vDelta.value decay1 .one).val.slots.get
          i).weight := fun a i => by
    let cred2 := s1_2.heads.map fun h =>
      (h.firstLoopCosted delta1_2 s1_2.vDelta.value decay1 .one).val
    let z0 : Fin binaryProbeInterface.maxActions.word.toNat := ⟨0, by decide⟩
    have hH : s2_2.heads =
        cred2.set z0.val ((cred2.get z0).secondLoopCosted phi).val.1 z0.isLt := by
      simp only [s2_2, RealSwiftSarsaState.step, RealSwiftSarsaState.stepCosted,
        sarsaBootstrapCosted, CostedWith.bind_val, CostedWith.op_val, CostedWith.mapVector_val]
      rfl
    rw [hH]
    by_cases ha : a = z0
    · rw [ha]
      have hS := vec_get_set_self10 cred2 ((cred2.get z0).secondLoopCosted phi).val.1 z0
      have hSec := secondLoopCosted_slot_weight10 (cred2.get z0)
        (phi : Vector Binary32 (tenDoorCfg.latentDim + 1)) i
      have hMap := vec_get_map10
        (fun h : RealSwiftTdState defaultSarsaConfig.td (tenDoorCfg.latentDim + 1) =>
          (h.firstLoopCosted delta1_2 s1_2.vDelta.value decay1 .one).val) s1_2.heads z0
      rw [hS, hSec]
      exact congrArg
        (fun h : RealSwiftTdState defaultSarsaConfig.td (tenDoorCfg.latentDim + 1) =>
          (h.slots.get i).weight) hMap
    · have hNe : z0.val ≠ a.val := fun he => ha (Fin.ext he.symm)
      have hS := vec_get_set_ne10 cred2 ((cred2.get z0).secondLoopCosted phi).val.1 hNe
      have hMap := vec_get_map10
        (fun h : RealSwiftTdState defaultSarsaConfig.td (tenDoorCfg.latentDim + 1) =>
          (h.firstLoopCosted delta1_2 s1_2.vDelta.value decay1 .one).val) s1_2.heads a
      rw [hS]
      exact congrArg
        (fun h : RealSwiftTdState defaultSarsaConfig.td (tenDoorCfg.latentDim + 1) =>
          (h.slots.get i).weight) hMap
  have hPredA0 : vals.get a0 = (s2_2.predictAllCosted phi).val.get ⟨0, by decide⟩ := by
    have hG1 : vals.get a0 = (s2.heads.get a0).predict phi := by
      unfold vals RealSwiftSarsaState.predictAllCosted RealSwiftTdState.predict
      simp only [CostedWith.mapVector_val]; exact vec_get_map10 _ _ a0
    have hG2 : (s2_2.predictAllCosted phi).val.get ⟨0, by decide⟩ =
        (s2_2.heads.get ⟨0, by decide⟩).predict phi := by
      unfold RealSwiftSarsaState.predictAllCosted RealSwiftTdState.predict
      simp only [CostedWith.mapVector_val]; exact vec_get_map10 _ _ ⟨0, by decide⟩
    rw [hG1, hG2]
    apply realSwiftTd_predict_eq_of_weights10
    intro i
    rw [hWeight10 a0 i, hWeight2 ⟨0, by decide⟩ i]
    have hH0 : s1.heads.get a0 = s1_2.heads.get ⟨0, by decide⟩ := hSim0.2.2.1
    rw [hH0, hSim0.2.1, hDeltaEq]
  have hPredB : ∀ b : Fin 10, b ≠ a0 →
      vals.get b =
        (s2_2.predictAllCosted phi).val.get (otherFin2 ⟨0, by decide⟩) := fun b hb => by
    have hG1 : vals.get b = (s2.heads.get b).predict phi := by
      unfold vals RealSwiftSarsaState.predictAllCosted RealSwiftTdState.predict
      simp only [CostedWith.mapVector_val]; exact vec_get_map10 _ _ b
    have hG2 : (s2_2.predictAllCosted phi).val.get (otherFin2 ⟨0, by decide⟩) =
        (s2_2.heads.get ⟨1, by decide⟩).predict phi := by
      unfold RealSwiftSarsaState.predictAllCosted RealSwiftTdState.predict
      simp only [CostedWith.mapVector_val]; exact vec_get_map10 _ _ ⟨1, by decide⟩
    rw [hG1, hG2]
    apply realSwiftTd_predict_eq_of_weights10
    intro i
    rw [hWeight10 b i, hWeight2 ⟨1, by decide⟩ i]
    have hHb : s1.heads.get b = s1_2.heads.get ⟨1, by decide⟩ := hSim0.2.2.2 b hb
    rw [hHb, hSim0.2.1, hDeltaEq]
  refine ⟨fun b hb => ?_, ?_, ?_, ?_⟩
  · rw [hPredB b hb]; exact ⟨hQ2.1, hQ2.2.1⟩
  · rw [hPredA0]; exact hQ2.2.2.1
  · rw [hPredA0]; exact hQ2.2.2.2.1
  · rw [hPredA0]; exact hQ2.2.2.2.2

end AcornVerif.V2.AgentV2CapacityTenDoorSarsa
