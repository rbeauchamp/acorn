module

public import AcornVerif.V2.AgentV2PerceivingFrame2Control

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2SarsaSlots

open Acorn Acorn.Poly Acorn.Wire
open Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2SensitivityFloat
open AcornVerif.V2.AgentV2PerceivingFrame2Control
open Float.Model (Format)

private theorem q_div_nn (a b : Nat) : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) :=
  div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)

private theorem q_150_le_1e6 : (1 : ℚ) / 2 ^ 150 ≤ 1 / 1000000 := by
  norm_num

theorem defaultEta_div_self :
    defaultControlConfig.eta.div defaultControlConfig.eta = Binary32.one := by
  decide

set_option maxRecDepth 8192 in
theorem defaultSarsa_traceMode_eq :
    defaultSarsaConfig.traceMode = .retrace := rfl

theorem sarsa_vec_get_map {α β : Type} {n : Nat} (f : α → β) (v : Vector α n) (i : Fin n) :
    (v.map f).get i = f (v.get i) := Vector.getElem_map f i.isLt

theorem sarsa_vec_get_mapFinIdx {α β : Type} {n : Nat} (v : Vector α n)
    (f : (idx : Nat) → α → idx < n → β) (i : Fin n) :
    (v.mapFinIdx f).get i = f i.val (v.get i) i.isLt := by
  change (v.mapFinIdx f)[i.val]'i.isLt = _; rw [Vector.getElem_mapFinIdx]; rfl

theorem sarsa_vec_get_set_eq {α : Type} {n : Nat} (v : Vector α n) (i j : Fin n) (x : α)
    (h : j.val = i.val) : (v.set i.val x i.isLt).get j = x := by
  have hF : j = i := Fin.ext h
  subst hF; change (v.set j.val x j.isLt)[j.val]'j.isLt = x; exact Vector.getElem_set_self j.isLt

theorem sarsa_vec_get_set_ne {α : Type} {n : Nat} (v : Vector α n) (i j : Fin n) (x : α)
    (h : j.val ≠ i.val) : (v.set i.val x i.isLt).get j = v.get j :=
  Vector.getElem_set_ne i.isLt j.isLt (Ne.symm h)

theorem firstLoopCosted_slot_get {cfg : RealSwiftTdConfig} {dim : Nat}
    (head : RealSwiftTdState cfg dim) (delta vDelta decay sw : Binary32) (idx : Fin dim) :
    ((head.firstLoopCosted delta vDelta decay sw).val.slots.get idx) =
      firstLoopSlot cfg delta vDelta decay sw (head.slots.get idx) := by
  unfold RealSwiftTdState.firstLoopCosted
  simp only [CostedWith.bind_val, CostedWith.mapVector_val,
    CostedWith.pure_val, CostedWith.op_val]
  exact sarsa_vec_get_map _ _ idx

theorem q_le_to_r {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) :=
  (Rat.cast_le (K := ℝ)).mpr h

private theorem unitInterval_bounds {x : Binary32} (hC : Acorn.Poly.unitInterval.Contains x) :
    x.Finite ∧ 0 ≤ numerical32 x ∧ numerical32 x ≤ 1 := by
  have h0 := (numerical32_order .zero x binary32_zero_finite hC.1).mpr hC.2.1
  have h1 := (numerical32_order x .one hC.1 binary32_one_finite).mpr hC.2.2
  rw [binary32_zero_numerical] at h0
  rw [binary32_one_numerical] at h1
  exact ⟨hC.1, h0, h1⟩

private theorem unitInterval_contains_zero : Acorn.Poly.unitInterval.Contains Binary32.zero := by
  decide

theorem traceCoeff_unit_bounds (mode : TraceMode) (lam pi mu : Binary32) :
    Acorn.Poly.unitInterval.Contains (traceCoeff mode lam pi mu) := by
  cases mode with
  | onPolicy => exact Acorn.Poly.unitInterval.saturate_contains lam
  | treeBackup => exact Acorn.Poly.unitInterval.saturate_contains _
  | retrace =>
    change Acorn.Poly.unitInterval.Contains (retraceCoeff lam pi mu)
    unfold retraceCoeff
    by_cases hM : (retraceRatio pi mu).magnitudeEq 0 = true
    · simp only [hM, ↓reduceIte]; exact unitInterval_contains_zero
    · simp only [Bool.eq_false_iff.mpr hM, Bool.false_eq_true, ↓reduceIte]
      exact Acorn.Poly.unitInterval.saturate_contains _

theorem decay_unit_bounds (mode : TraceMode) (gamma lam pi mu : Binary32) :
    let d := (Acorn.Poly.unitInterval.saturate gamma).mul (traceCoeff mode lam pi mu)
    d.Finite ∧ 0 ≤ numerical32 d ∧ numerical32 d ≤ 1 := by
  have hG := unitInterval_bounds (Acorn.Poly.unitInterval.saturate_contains gamma)
  have hC := unitInterval_bounds (traceCoeff_unit_bounds mode lam pi mu)
  have hP0 : 0 ≤ numerical32 (Acorn.Poly.unitInterval.saturate gamma) *
      numerical32 (traceCoeff mode lam pi mu) := mul_nonneg hG.2.1 hC.2.1
  have hP1 : numerical32 (Acorn.Poly.unitInterval.saturate gamma) *
      numerical32 (traceCoeff mode lam pi mu) ≤ 1 :=
    (mul_le_mul hG.2.2 hC.2.2 hC.2.1 zero_le_one).trans (by rw [one_mul])
  have hF := b32_mul_finite_of_abs_le _ _ hG.1 hC.1
    (by rw [abs_of_nonneg hP0]; exact le_trans hP1 (by norm_num))
  have hR := binary32_mul_roundNearestEven _ _ hG.1 hC.1 hF
  refine ⟨hF, Rat.cast_le (K := ℝ).mp ?_, Rat.cast_le (K := ℝ).mp ?_⟩
  · rw [Rat.cast_zero, hR, ← roundNearestEven_zero Format.binary32]
    exact roundNearestEven_mono Format.binary32 (by
      have h := q_le_to_r hP0; rw [Rat.cast_zero, Rat.cast_mul] at h; exact h)
  · rw [hR, ← binary32_one_numerical,
      ← roundNearestEven_exact32 .one binary32_one_finite, binary32_one_numerical]
    exact roundNearestEven_mono Format.binary32 (by
      have h := q_le_to_r hP1; rw [Rat.cast_mul] at h; exact h)

theorem b32IsZero_of_num_zero (x : Binary32) (hx : x.Finite) (h0 : numerical32 x = 0) :
    b32IsZero x = true := by
  have hz : Binary32.zero.key = 0 := rfl
  have hKey : x.key = 0 := le_antisymm
    (by
      have h := (numerical32_order x .zero hx binary32_zero_finite).mp
        (by rw [h0, binary32_zero_numerical])
      omega)
    (by
      have h := (numerical32_order .zero x binary32_zero_finite hx).mp
        (by rw [h0, binary32_zero_numerical])
      omega)
  rw [Binary32.key_eq_negative] at hKey
  have hMag0 : x.magnitude = 0 := by
    cases hN : x.negative <;> simp only [hN, Bool.false_eq_true, ↓reduceIte] at hKey <;> omega
  unfold b32IsZero
  have hEq : x.bits &&& 0x7fffffff = 0 := UInt32.toNat.inj hMag0
  rw [hEq]; rfl

theorem secondLoopSlot_zeroNum_eq (ov : Bool) (scale oneSubT : Binary32)
    (sl : Slot defaultControlConfig) (phi : Binary32)
    (hF : phi.Finite) (h0 : numerical32 phi = 0) :
    secondLoopSlot defaultControlConfig ov scale oneSubT sl phi = sl := by
  unfold secondLoopSlot
  rw [b32IsZero_of_num_zero phi hF h0, Bool.true_or]; rfl

private theorem b32_pos16th_num : numerical32 ⟨0x3d800000⟩ = 1 / 16 := by
  change (1 : ℚ) * ((2 ^ 23 : Nat) : ℚ) * (2 : ℚ) ^ (-27 : Int) =
    (1 : ℚ) / ((2 ^ 4 : Nat) : ℚ)
  rw [one_mul, Nat.cast_pow, Nat.cast_pow, show ((2 : Nat) : ℚ) = 2 from rfl,
    ← zpow_natCast, ← zpow_add₀ two_ne_zero,
    show ((23 : Nat) : Int) + -27 = -((4 : Nat) : Int) from rfl, zpow_neg, zpow_natCast, one_div]

private theorem b32_neg16th_num : numerical32 ⟨0xbd800000⟩ = -(1 / 16 : ℚ) := by
  change (-1 : ℚ) * ((2 ^ 23 : Nat) : ℚ) * (2 : ℚ) ^ (-27 : Int) =
    -((1 : ℚ) / ((2 ^ 4 : Nat) : ℚ))
  rw [neg_one_mul, neg_mul, Nat.cast_pow, Nat.cast_pow, show ((2 : Nat) : ℚ) = 2 from rfl,
    ← zpow_natCast, ← zpow_add₀ two_ne_zero,
    show ((23 : Nat) : Int) + -27 = -((4 : Nat) : Int) from rfl, zpow_neg, zpow_natCast, one_div]

theorem controlLatentRange_bounds {x : Binary32} (hC : controlLatentRange.Contains x) :
    x.Finite ∧ |numerical32 x| ≤ 1 / 16 := by
  have hLoF : (⟨0xbd800000⟩ : Binary32).Finite := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)
  have hHiF : (⟨0x3d800000⟩ : Binary32).Finite := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)
  have h1 := (numerical32_order ⟨0xbd800000⟩ x hLoF hC.1).mpr hC.2.1
  have h2 := (numerical32_order x ⟨0x3d800000⟩ hC.1 hHiF).mpr hC.2.2
  rw [b32_neg16th_num] at h1; rw [b32_pos16th_num] at h2
  exact ⟨hC.1, abs_le.mpr ⟨h1, h2⟩⟩

def FeatsBounded (feats : Vector Binary32 17) : Prop :=
  (∀ j : Fin 16,
    (feats.get ⟨j.val, by omega⟩).Finite ∧
    |numerical32 (feats.get ⟨j.val, by omega⟩)| ≤ 1 / 16) ∧
  feats.get ⟨16, by decide⟩ = Binary32.one

def FeatsZeroLatent (feats : Vector Binary32 17) : Prop :=
  (∀ j : Fin 16,
    (feats.get ⟨j.val, by omega⟩).Finite ∧
    numerical32 (feats.get ⟨j.val, by omega⟩) = 0) ∧
  feats.get ⟨16, by decide⟩ = Binary32.one

theorem featsZeroLatent_bounded {feats : Vector Binary32 17} (hZ : FeatsZeroLatent feats) :
    FeatsBounded feats :=
  ⟨fun j => ⟨(hZ.1 j).1, by rw [(hZ.1 j).2, abs_zero]; exact q_div_nn 1 16⟩, hZ.2⟩

theorem buildControlFeatures_bounded (cfg : AgentConfig) (hDim : cfg.latentDim = 16)
    (zLatent : LatentVec cfg.latentDim) :
    FeatsBounded (Vector.ofFn fun i : Fin 17 =>
      (buildControlFeatures cfg zLatent).get
        ⟨i.val, by unfold AgentConfig.controlDim; omega⟩) := by
  refine ⟨fun j => ?_, ?_⟩
  · have hGet : (Vector.ofFn fun i : Fin 17 =>
        (buildControlFeatures cfg zLatent).get
          ⟨i.val, by unfold AgentConfig.controlDim; omega⟩).get ⟨j.val, by omega⟩ =
        (buildControlFeatures cfg zLatent).get
          ⟨j.val, by unfold AgentConfig.controlDim; omega⟩ := Vector.getElem_ofFn (by omega)
    rw [hGet]
    exact controlLatentRange_bounds
      (buildControlFeatures_latent_bounded cfg zLatent ⟨j.val, by omega⟩)
  · have hGet : (Vector.ofFn fun i : Fin 17 =>
        (buildControlFeatures cfg zLatent).get
          ⟨i.val, by unfold AgentConfig.controlDim; omega⟩).get
        ⟨16, Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)⟩ =
        (buildControlFeatures cfg zLatent).get
          ⟨16, by unfold AgentConfig.controlDim; omega⟩ :=
      Vector.getElem_ofFn (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl))
    rw [hGet]
    have hIdx : (⟨16, by unfold AgentConfig.controlDim; omega⟩ : Fin cfg.controlDim) =
        ⟨cfg.latentDim, by unfold AgentConfig.controlDim; omega⟩ := Fin.ext hDim.symm
    rw [hIdx]; exact buildControlFeatures_bias_one cfg zLatent

private theorem b32_err_le_1e6 {a : ℚ} (h : a ≤ 2) :
    a / 16777216 + 1 / 2 ^ 150 ≤ 1 / 1000000 :=
  le_trans (add_le_add (div_le_div_of_nonneg_right h (by norm_num)) le_rfl) (by norm_num)

private theorem b32_mul_abs (x y : Binary32) (A B : ℚ) (hx : x.Finite) (hy : y.Finite)
    (hA : |numerical32 x| ≤ A) (hB : |numerical32 y| ≤ B) (hAB : A * B ≤ 2) :
    (x.mul y).Finite ∧ |numerical32 (x.mul y)| ≤ A * B + 1 / 1000000 := by
  have hANN := le_trans (abs_nonneg _) hA
  have hP : |numerical32 x * numerical32 y| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul hA hB (abs_nonneg _) hANN
  have h2 : |numerical32 x * numerical32 y| ≤ 2 := le_trans hP hAB
  have hM := b32_mul_bound x y hx hy (le_trans h2 (by norm_num))
  exact ⟨hM.1, le_trans (q_abs_le_of_sub hM.2 hP) (add_le_add le_rfl (b32_err_le_1e6 h2))⟩

private theorem b32_add_abs (x y : Binary32) (A B : ℚ) (hx : x.Finite) (hy : y.Finite)
    (hA : |numerical32 x| ≤ A) (hB : |numerical32 y| ≤ B) (hAB : A + B ≤ 2) :
    (x.add y).Finite ∧ |numerical32 (x.add y)| ≤ A + B + 1 / 1000000 := by
  have hS : |numerical32 x + numerical32 y| ≤ A + B :=
    le_trans (abs_add_le _ _) (add_le_add hA hB)
  have h2 : |numerical32 x + numerical32 y| ≤ 2 := le_trans hS hAB
  have hM := b32_add_bound x y hx hy (le_trans h2 (by norm_num))
  exact ⟨hM.1, le_trans (q_abs_le_of_sub hM.2 hS) (add_le_add le_rfl (b32_err_le_1e6 h2))⟩

theorem b32_sub_abs (x y : Binary32) (A B : ℚ) (hx : x.Finite) (hy : y.Finite)
    (hA : |numerical32 x| ≤ A) (hB : |numerical32 y| ≤ B) (hAB : A + B ≤ 2) :
    (x.sub y).Finite ∧ |numerical32 (x.sub y)| ≤ A + B + 1 / 1000000 := by
  have hS : |numerical32 x - numerical32 y| ≤ A + B :=
    le_trans (abs_sub _ _) (add_le_add hA hB)
  have h2 : |numerical32 x - numerical32 y| ≤ 2 := le_trans hS hAB
  have hM := b32_sub_bound x y hx hy (le_trans h2 (by norm_num))
  exact ⟨hM.1, le_trans (q_abs_le_of_sub hM.2 hS) (add_le_add le_rfl (b32_err_le_1e6 h2))⟩

private theorem b64_zero_finite : (Binary64.ofUInt64 0).Finite :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

private theorem b64_zero_num : numerical64 (Binary64.ofUInt64 0) = 0 := rfl

private theorem foldl_step_eq (S B Sum L : ℚ) :
    (S + B + 1 / 100000000000) + Sum + L / 100000000000 =
      S + (B + Sum) + (L + 1) / 100000000000 := by
  rw [add_div, add_right_comm (S + B), add_assoc (S + B + Sum),
    add_comm (1 / 100000000000 : ℚ), add_assoc S B Sum]

private theorem foldl_add64_bound {α : Type} (xs : List α) (f : α → Binary64) (B : α → ℚ)
    (hNN : ∀ x ∈ xs, 0 ≤ B x)
    (hF : ∀ x ∈ xs, (f x).Finite ∧ |numerical64 (f x)| ≤ B x)
    (init : Binary64) (S : ℚ) (hIF : init.Finite) (hIS : |numerical64 init| ≤ S)
    (hTot : S + (xs.map B).sum + (xs.length : ℚ) / 100000000000 ≤ 50) :
    let res := xs.foldl (fun acc x => acc.add (f x)) init
    res.Finite ∧
      |numerical64 res| ≤ S + (xs.map B).sum + (xs.length : ℚ) / 100000000000 := by
  induction xs generalizing init S with
  | nil =>
    simp only [List.foldl_nil, List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero,
      zero_div, add_zero]
    exact ⟨hIF, hIS⟩
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ] at *
    have hHd := hF hd List.mem_cons_self
    have hTlSumNN : 0 ≤ (tl.map B).sum :=
      List.sum_nonneg fun y hy => by
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact hNN x (List.mem_cons_of_mem hd hx)
    have hLenNN : (0 : ℚ) ≤ tl.length := Nat.cast_nonneg _
    have hTot' : (S + B hd + 1 / 100000000000) + (tl.map B).sum +
        (tl.length : ℚ) / 100000000000 ≤ 50 := by rwa [foldl_step_eq]
    have hAbs : |numerical64 init + numerical64 (f hd)| ≤ S + B hd :=
      le_trans (abs_add_le _ _) (add_le_add hIS hHd.2)
    have hSBLe : S + B hd ≤ 65536 :=
      le_trans (le_add_of_nonneg_right (q_div_nn 1 100000000000))
        (le_trans (le_add_of_nonneg_right hTlSumNN)
          (le_trans (le_add_of_nonneg_right (div_nonneg hLenNN (by norm_num)))
            (le_trans hTot' (by norm_num))))
    have hAdd := binary64_add_finite_error init (f hd) hIF hHd.1 (le_trans hAbs hSBLe)
    have hStepB : |numerical64 (init.add (f hd))| ≤ S + B hd + 1 / 100000000000 :=
      le_trans (q_abs_le_of_sub hAdd.2 hAbs) (add_le_add le_rfl (by norm_num))
    have hRec := ih (fun x hx => hNN x (List.mem_cons_of_mem hd hx))
      (fun x hx => hF x (List.mem_cons_of_mem hd hx))
      (init.add (f hd)) (S + B hd + 1 / 100000000000) hAdd.1 hStepB hTot'
    rw [foldl_step_eq] at hRec
    exact hRec

private theorem foldl_add64_nonneg {α : Type} (xs : List α) (f : α → Binary64) (B : α → ℚ)
    (hNN : ∀ x ∈ xs, 0 ≤ B x)
    (hF : ∀ x ∈ xs, (f x).Finite ∧ 0 ≤ numerical64 (f x) ∧ numerical64 (f x) ≤ B x)
    (init : Binary64) (S : ℚ) (hIF : init.Finite) (hI0 : 0 ≤ numerical64 init)
    (hIS : numerical64 init ≤ S)
    (hTot : S + (xs.map B).sum + (xs.length : ℚ) / 100000000000 ≤ 50) :
    let res := xs.foldl (fun acc x => acc.add (f x)) init
    res.Finite ∧ 0 ≤ numerical64 res := by
  induction xs generalizing init S with
  | nil => exact ⟨hIF, hI0⟩
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ] at *
    have hHd := hF hd List.mem_cons_self
    have hTlSumNN : 0 ≤ (tl.map B).sum :=
      List.sum_nonneg fun y hy => by
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact hNN x (List.mem_cons_of_mem hd hx)
    have hLenNN : (0 : ℚ) ≤ tl.length := Nat.cast_nonneg _
    have hTot' : (S + B hd + 1 / 100000000000) + (tl.map B).sum +
        (tl.length : ℚ) / 100000000000 ≤ 50 := by rwa [foldl_step_eq]
    have hAbs : |numerical64 init + numerical64 (f hd)| ≤ S + B hd := by
      rw [abs_of_nonneg (add_nonneg hI0 hHd.2.1)]; exact add_le_add hIS hHd.2.2
    have hSBLe : S + B hd ≤ 65536 :=
      le_trans (le_add_of_nonneg_right (q_div_nn 1 100000000000))
        (le_trans (le_add_of_nonneg_right hTlSumNN)
          (le_trans (le_add_of_nonneg_right (div_nonneg hLenNN (by norm_num)))
            (le_trans hTot' (by norm_num))))
    have hAdd := binary64_add_finite_error init (f hd) hIF hHd.1 (le_trans hAbs hSBLe)
    have hNext0 : 0 ≤ numerical64 (init.add (f hd)) := by
      have hR := binary64_add_roundNearestEven init (f hd) hIF hHd.1 hAdd.1
      exact Rat.cast_le (K := ℝ).mp (by
        rw [Rat.cast_zero, hR, ← roundNearestEven_zero Format.binary64]
        exact roundNearestEven_mono Format.binary64 (by
          have h := q_le_to_r (add_nonneg hI0 hHd.2.1)
          rw [Rat.cast_zero, Rat.cast_add] at h; exact h))
    have hNextS : numerical64 (init.add (f hd)) ≤ S + B hd + 1 / 100000000000 :=
      le_trans (abs_le.mp (q_abs_le_of_sub hAdd.2 hAbs)).2 (add_le_add le_rfl (by norm_num))
    exact ih (fun x hx => hNN x (List.mem_cons_of_mem hd hx))
      (fun x hx => hF x (List.mem_cons_of_mem hd hx))
      (init.add (f hd)) (S + B hd + 1 / 100000000000) hAdd.1 hNext0 hNextS hTot'

private theorem finRange17_split_sum (Mlat Mbias : ℚ) :
    ((List.finRange 17).map (fun i : Fin 17 => if i.val < 16 then Mlat else Mbias)).sum =
      16 * Mlat + Mbias := by
  have h1 : ((List.finRange 17).map (fun i : Fin 17 => if i.val < 16 then Mlat else Mbias)) =
      List.replicate 16 Mlat ++ [Mbias] := rfl
  rw [h1, List.sum_append, List.sum_replicate, List.sum_singleton, nsmul_eq_mul]
  rfl

theorem dotReduce32_split17_bound (term : Fin 17 → Binary64) (Mlat Mbias : ℚ)
    (hLatNN : 0 ≤ Mlat) (hBiasNN : 0 ≤ Mbias)
    (hLat : ∀ j : Fin 16,
      (term ⟨j.val, by omega⟩).Finite ∧ |numerical64 (term ⟨j.val, by omega⟩)| ≤ Mlat)
    (hBias : (term ⟨16, by decide⟩).Finite ∧
      |numerical64 (term ⟨16, by decide⟩)| ≤ Mbias)
    (hTot : 16 * Mlat + Mbias ≤ 32) :
    (dotReduce32Costed term).val.Finite ∧
      |numerical32 (dotReduce32Costed term).val| ≤ 16 * Mlat + Mbias + 1 / 40000 := by
  unfold dotReduce32Costed dotReduce64Costed
  simp only [CostedWith.bind_val, CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val]
  let B : Fin 17 → ℚ := fun i => if i.val < 16 then Mlat else Mbias
  have hBNN : ∀ i ∈ List.finRange 17, 0 ≤ B i := fun i _ => by
    dsimp only [B]; split <;> assumption
  have hBF : ∀ i ∈ List.finRange 17, (term i).Finite ∧ |numerical64 (term i)| ≤ B i := by
    intro i _; dsimp only [B]
    by_cases hLt : i.val < 16
    · simp only [hLt, ↓reduceIte]; exact hLat ⟨i.val, hLt⟩
    · simp only [hLt, ↓reduceIte]
      have hIsLt := i.isLt
      have h16 : i = ⟨16, Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)⟩ :=
        Fin.ext (show i.val = 16 by omega)
      rw [h16]; exact hBias
  have hSum : ((List.finRange 17).map B).sum = 16 * Mlat + Mbias :=
    finRange17_split_sum Mlat Mbias
  have h32p : (32 : ℚ) + ((17 : Nat) : ℚ) / 100000000000 ≤ 50 := by norm_num
  have h64 := foldl_add64_bound (List.finRange 17) term B hBNN hBF
    (Binary64.ofUInt64 0) 0 b64_zero_finite (by rw [b64_zero_num, abs_zero])
    (by rw [hSum, List.length_finRange, zero_add]; exact le_trans (add_le_add hTot le_rfl) h32p)
  rw [hSum, List.length_finRange, zero_add] at h64
  have hN := narrow_error_of_abs_le_64 _ h64.1
    (le_trans h64.2 (le_trans (le_trans (add_le_add hTot le_rfl) h32p) (by norm_num)))
  exact ⟨hN.1, le_trans (q_abs_le_of_sub hN.2 h64.2) (by
    rw [add_assoc]; exact add_le_add le_rfl (by norm_num))⟩

theorem dotReduce32_split17_nonneg (term : Fin 17 → Binary64) (Mlat Mbias : ℚ)
    (hLatNN : 0 ≤ Mlat) (hBiasNN : 0 ≤ Mbias)
    (hLat : ∀ j : Fin 16,
      (term ⟨j.val, by omega⟩).Finite ∧ 0 ≤ numerical64 (term ⟨j.val, by omega⟩) ∧
      numerical64 (term ⟨j.val, by omega⟩) ≤ Mlat)
    (hBias : (term ⟨16, by decide⟩).Finite ∧ 0 ≤ numerical64 (term ⟨16, by decide⟩) ∧
      numerical64 (term ⟨16, by decide⟩) ≤ Mbias)
    (hTot : 16 * Mlat + Mbias ≤ 32) :
    0 ≤ numerical32 (dotReduce32Costed term).val := by
  have hBnd := dotReduce32_split17_bound term Mlat Mbias hLatNN hBiasNN
    (fun j => ⟨(hLat j).1, by rw [abs_of_nonneg (hLat j).2.1]; exact (hLat j).2.2⟩)
    ⟨hBias.1, by rw [abs_of_nonneg hBias.2.1]; exact hBias.2.2⟩ hTot
  unfold dotReduce32Costed dotReduce64Costed at hBnd ⊢
  simp only [CostedWith.bind_val, CostedWith.finRange_val, CostedWith.foldl_val,
    CostedWith.op_val] at hBnd ⊢
  let B : Fin 17 → ℚ := fun i => if i.val < 16 then Mlat else Mbias
  have hSum : ((List.finRange 17).map B).sum = 16 * Mlat + Mbias :=
    finRange17_split_sum Mlat Mbias
  have h32p : (32 : ℚ) + ((17 : Nat) : ℚ) / 100000000000 ≤ 50 := by norm_num
  have h64 := foldl_add64_nonneg (List.finRange 17) term B
    (fun i _ => by dsimp only [B]; split <;> assumption)
    (fun i _ => by
      dsimp only [B]
      by_cases hLt : i.val < 16
      · simp only [hLt, ↓reduceIte]; exact hLat ⟨i.val, hLt⟩
      · simp only [hLt, ↓reduceIte]
        have hIsLt := i.isLt
        have h16 : i = ⟨16, Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)⟩ :=
          Fin.ext (show i.val = 16 by omega)
        rw [h16]; exact hBias)
    (Binary64.ofUInt64 0) 0 b64_zero_finite (by rw [b64_zero_num]) (by rw [b64_zero_num])
    (by rw [hSum, List.length_finRange, zero_add]; exact le_trans (add_le_add hTot le_rfl) h32p)
  have hR := narrow_roundNearestEven _ h64.1 hBnd.1
  exact Rat.cast_le (K := ℝ).mp (by
    rw [Rat.cast_zero, hR, ← roundNearestEven_zero Format.binary32]
    exact roundNearestEven_mono Format.binary32 (by
      have h := q_le_to_r h64.2; rw [Rat.cast_zero] at h; exact h))

private theorem b32_saturate_bounds (x lo hi : Binary32)
    (hLoF : lo.Finite) (hHiF : hi.Finite) (hOrd : lo.key ≤ hi.key) :
    (x.saturate lo hi).Finite ∧
      numerical32 lo ≤ numerical32 (x.saturate lo hi) ∧
      numerical32 (x.saturate lo hi) ≤ numerical32 hi := by
  have hLe : numerical32 lo ≤ numerical32 hi := (numerical32_order lo hi hLoF hHiF).mpr hOrd
  rw [Binary32.saturate_eq_less]
  by_cases h1 : (x.isNaN || x.less lo) = true
  · simp only [h1, ↓reduceIte]; exact ⟨hLoF, le_refl _, hLe⟩
  · have h1F : (x.isNaN || x.less lo) = false := Bool.eq_false_iff.mpr h1
    simp only [h1F, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : hi.less x = true
    · simp only [h2, ↓reduceIte]; exact ⟨hHiF, hLe, le_refl _⟩
    · have hNotGtHi : hi.less x = false := Bool.eq_false_iff.mpr h2
      simp only [hNotGtHi, Bool.false_eq_true, ↓reduceIte]
      have hNotNaN : x.isNaN = false := (Bool.or_eq_false_iff.mp h1F).1
      have hNotLtLo : x.less lo = false := (Bool.or_eq_false_iff.mp h1F).2
      have hFin : x.Finite := by
        by_contra hNF
        unfold Binary32.Finite at hNF
        have hGe : 0x7f800000 ≤ x.magnitude := Nat.le_of_not_lt hNF
        have hNaNF : x.magnitude ≤ 0x7f800000 := by
          unfold Binary32.isNaN at hNotNaN
          change decide (0x7f800000 < x.magnitude) = false at hNotNaN
          rw [decide_eq_false_iff_not] at hNotNaN; omega
        have hInf : x.magnitude = 0x7f800000 := by omega
        unfold Binary32.less at hNotLtLo hNotGtHi
        rw [hNotNaN, Binary32.finite_not_nan lo hLoF] at hNotLtLo
        rw [hNotNaN, Binary32.finite_not_nan hi hHiF] at hNotGtHi
        simp only [Bool.not_false, Bool.true_and] at hNotLtLo hNotGtHi
        unfold Binary32.Finite Binary32.magnitude at hLoF hHiF hInf
        have hXPos : (x.bits &&& 0x7fffffff != 0) = true := by
          rw [bne_iff_ne, ne_eq, ← UInt32.toNat_inj, UInt32.toNat_zero]; omega
        cases hxN : (x.bits &&& 0x80000000 != 0) with
        | true =>
          rw [hxN] at hNotLtLo; simp only [↓reduceIte] at hNotLtLo
          cases hLoN : (lo.bits &&& 0x80000000 != 0) with
          | true =>
            rw [hLoN] at hNotLtLo
            simp only [↓reduceIte, decide_eq_false_iff_not] at hNotLtLo
            exact hNotLtLo (UInt32.lt_iff_toNat_lt.mpr (by omega))
          | false =>
            rw [hLoN, hXPos] at hNotLtLo
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_or, reduceCtorEq] at hNotLtLo
        | false =>
          rw [hxN] at hNotGtHi
          cases hHiN : (hi.bits &&& 0x80000000 != 0) with
          | true =>
            rw [hHiN, hXPos] at hNotGtHi
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_true, reduceCtorEq] at hNotGtHi
          | false =>
            rw [hHiN] at hNotGtHi
            simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at hNotGtHi
            exact hNotGtHi (UInt32.lt_iff_toNat_lt.mpr (by omega))
      rw [Binary32.less_finite x lo hFin hLoF, decide_eq_false_iff_not] at hNotLtLo
      rw [Binary32.less_finite hi x hHiF hFin, decide_eq_false_iff_not] at hNotGtHi
      exact ⟨hFin, (numerical32_order lo x hLoF hFin).mpr (by omega),
        (numerical32_order x hi hFin hHiF).mpr (by omega)⟩

private theorem foldl_min_bounds {n : Nat} (values : Vector Binary32 n) (items : List (Fin n))
    (init : Binary32) (V : ℚ) (hInitF : init.Finite) (hInitB : |numerical32 init| ≤ V)
    (hAll : ∀ a ∈ items, (values.get a).Finite ∧ |numerical32 (values.get a)| ≤ V) :
    let res := items.foldl (fun lo a =>
      let v := values.get a
      if lo.isNaN || v.less lo then v else lo) init
    res.Finite ∧ |numerical32 res| ≤ V ∧
      res.key ≤ init.key ∧ ∀ a ∈ items, res.key ≤ (values.get a).key := by
  induction items generalizing init with
  | nil => exact ⟨hInitF, hInitB, le_refl _, fun _ h => nomatch h⟩
  | cons hd tl ih =>
    rw [List.foldl_cons]
    have hHd := hAll hd List.mem_cons_self
    have hInitNN := Binary32.finite_not_nan init hInitF
    have hStep :
        let nxt := if init.isNaN || (values.get hd).less init then values.get hd else init
        nxt.Finite ∧ |numerical32 nxt| ≤ V ∧ nxt.key ≤ init.key ∧
          nxt.key ≤ (values.get hd).key := by
      dsimp only; rw [hInitNN, Bool.false_or]
      by_cases hLt : (values.get hd).less init = true
      · simp only [hLt, ↓reduceIte]
        rw [Binary32.less_finite _ _ hHd.1 hInitF, decide_eq_true_iff] at hLt
        exact ⟨hHd.1, hHd.2, le_of_lt hLt, le_refl _⟩
      · have hF : (values.get hd).less init = false := Bool.eq_false_iff.mpr hLt
        simp only [hF, Bool.false_eq_true, ↓reduceIte]
        rw [Binary32.less_finite _ _ hHd.1 hInitF, decide_eq_false_iff_not] at hF
        exact ⟨hInitF, hInitB, le_refl _, by omega⟩
    have hRec := ih _ hStep.1 hStep.2.1 (fun a ha => hAll a (List.mem_cons_of_mem hd ha))
    refine ⟨hRec.1, hRec.2.1, le_trans hRec.2.2.1 hStep.2.2.1, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | hInTl
    · exact le_trans hRec.2.2.1 hStep.2.2.2
    · exact hRec.2.2.2 a hInTl

private theorem foldl_max_bounds {n : Nat} (values : Vector Binary32 n) (items : List (Fin n))
    (init : Binary32) (V : ℚ) (hInitF : init.Finite) (hInitB : |numerical32 init| ≤ V)
    (hAll : ∀ a ∈ items, (values.get a).Finite ∧ |numerical32 (values.get a)| ≤ V) :
    let res := items.foldl (fun best a =>
      let v := values.get a
      if best.isNaN || best.less v then v else best) init
    res.Finite ∧ |numerical32 res| ≤ V ∧
      init.key ≤ res.key ∧ ∀ a ∈ items, (values.get a).key ≤ res.key := by
  induction items generalizing init with
  | nil => exact ⟨hInitF, hInitB, le_refl _, fun _ h => nomatch h⟩
  | cons hd tl ih =>
    rw [List.foldl_cons]
    have hHd := hAll hd List.mem_cons_self
    have hInitNN := Binary32.finite_not_nan init hInitF
    have hStep :
        let nxt := if init.isNaN || init.less (values.get hd) then values.get hd else init
        nxt.Finite ∧ |numerical32 nxt| ≤ V ∧ init.key ≤ nxt.key ∧
          (values.get hd).key ≤ nxt.key := by
      dsimp only; rw [hInitNN, Bool.false_or]
      by_cases hLt : init.less (values.get hd) = true
      · simp only [hLt, ↓reduceIte]
        rw [Binary32.less_finite _ _ hInitF hHd.1, decide_eq_true_iff] at hLt
        exact ⟨hHd.1, hHd.2, le_of_lt hLt, le_refl _⟩
      · have hF : init.less (values.get hd) = false := Bool.eq_false_iff.mpr hLt
        simp only [hF, Bool.false_eq_true, ↓reduceIte]
        rw [Binary32.less_finite _ _ hInitF hHd.1, decide_eq_false_iff_not] at hF
        exact ⟨hInitF, hInitB, le_refl _, by omega⟩
    have hRec := ih _ hStep.1 hStep.2.1 (fun a ha => hAll a (List.mem_cons_of_mem hd ha))
    refine ⟨hRec.1, hRec.2.1, le_trans hStep.2.2.1 hRec.2.2.1, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | hInTl
    · exact le_trans hStep.2.2.2 hRec.2.2.1
    · exact hRec.2.2.2 a hInTl

theorem maskedExpectedValue_bound {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat) (mask : ActionMask maxActions)
    (eps : Bounded32 Acorn.Poly.unitInterval) (V : ℚ)
    (hAll : ∀ a : Fin maxActions.word.toNat,
      (values.get a).Finite ∧ |numerical32 (values.get a)| ≤ V) :
    (maskedExpectedValue values mask eps).Finite ∧
      |numerical32 (maskedExpectedValue values mask eps)| ≤ V := by
  unfold maskedExpectedValue maskedExpectedValueCosted maskedBestCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.foldl_val, CostedWith.length_val]
  let legal := (legalActionsCosted mask).val
  let f0 := firstOfLegal legal
  let lo := legal.foldl (fun lo a =>
    let v := values.get a
    if lo.isNaN || v.less lo then v else lo) (values.get f0)
  let hi := legal.foldl (fun best a =>
    let v := values.get a
    if best.isNaN || best.less v then v else best) (values.get f0)
  have hMin := foldl_min_bounds values legal (values.get f0) V
    (hAll f0).1 (hAll f0).2 (fun a _ => hAll a)
  have hMax := foldl_max_bounds values legal (values.get f0) V
    (hAll f0).1 (hAll f0).2 (fun a _ => hAll a)
  change (if lo.isNaN || hi.isNaN then _ else (Conversion.narrow _).saturate lo hi).Finite ∧ _
  rw [Binary32.finite_not_nan lo hMin.1, Binary32.finite_not_nan hi hMax.1]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  generalize Conversion.narrow _ = narrowed
  have hSat := b32_saturate_bounds narrowed lo hi hMin.1 hMax.1
    (le_trans hMin.2.2.1 hMax.2.2.1)
  have hMinI := abs_le.mp hMin.2.1
  have hMaxI := abs_le.mp hMax.2.1
  exact ⟨hSat.1, abs_le.mpr ⟨le_trans hMinI.1 hSat.2.1, le_trans hSat.2.2 hMaxI.2⟩⟩

private theorem projTrace_id (x : Binary32) (hx : x.Finite) (hLe : |numerical32 x| ≤ 1024) :
    (Bounded32.projectSymmetric defaultControlConfig.traceBound x).value = x :=
  projSym_id defaultControlConfig.traceBound x hx (by rw [trace1024_upper]; exact hLe)

private theorem q_le_of_le_add_nonneg {x a b : ℚ} (h : x ≤ a) (hb : 0 ≤ b) : x ≤ a + b :=
  le_trans h (le_add_of_nonneg_right hb)

private theorem q_add_le_const {a b c d m : ℚ} (ha : a ≤ c) (hb : b ≤ d) (hcd : c + d ≤ m) :
    a + b ≤ m :=
  le_trans (add_le_add ha hb) hcd

private theorem q_add_eps_r {a b e1 e2 e : ℚ} (he : e1 + e2 ≤ e) :
    a + (b + e1) + e2 ≤ a + b + e := by
  rw [add_assoc a (b + e1), add_assoc b e1, add_assoc a b]
  exact add_le_add le_rfl (add_le_add le_rfl he)

private theorem q_add_eps2 {a b c e1 e2 e3 e : ℚ} (h : a + b = c) (he : e1 + e2 + e3 ≤ e) :
    (a + e1) + (b + e2) + e3 ≤ c + e := by
  rw [← h, add_add_add_comm, add_assoc (a + b)]
  exact add_le_add le_rfl he

private theorem q_add_eps_h {h a b c e1 e2 e3 e : ℚ} (heq : a + b = c) (he : e1 + e2 + e3 ≤ e) :
    (h + a + e1) + (b + e2) + e3 ≤ h + c + e := by
  rw [← heq, add_add_add_comm (h + a) e1 b e2, add_assoc h a b, add_assoc (h + (a + b))]
  exact add_le_add le_rfl he

private theorem q_mul_eps {a e1 c e2 e : ℚ} (he : e1 * c + e2 ≤ e) :
    (a + e1) * c + e2 ≤ c * a + e := by
  rw [add_mul, mul_comm a c, add_assoc]; exact add_le_add le_rfl he

private theorem q_75_to_76 {x : ℚ} (hx : 1 / 1000 ≤ x) :
    75 * x + (75 * x / 16777216 + 1 / 1000000) ≤ 76 * x := by
  have h2 : (1 : ℚ) / 1000000 ≤ (1 / 1000) * x :=
    le_trans (by norm_num) (mul_le_mul_of_nonneg_left hx (q_div_nn 1 1000))
  have h3 := add_le_add (le_refl (75 * x + 75 * x / 16777216)) h2
  rw [show 75 * x + (75 * x / 16777216 + 1 / 1000000) =
      75 * x + 75 * x / 16777216 + 1 / 1000000 by ring]
  refine le_trans h3 ?_
  rw [show 75 * x + 75 * x / 16777216 + 1 / 1000 * x =
      (75 + 75 / 16777216 + 1 / 1000) * x by ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (le_trans (q_div_nn 1 1000) hx)

private theorem q_76_to_79 {x : ℚ} (hx : 0 ≤ x) :
    76 * x + (76 * x / 16777216 + 1 / 1000000) ≤ 79 * x + 1 / 200000 := by
  rw [show 76 * x + (76 * x / 16777216 + 1 / 1000000) =
      (76 + 76 / 16777216) * x + 1 / 1000000 by ring]
  exact add_le_add (mul_le_mul_of_nonneg_right (by norm_num) hx) (by norm_num)

private theorem q_zdSub_bound {x : ℚ} (hx : x ≤ 1 / 5000) :
    (x + 1 / 1000000) * (1013 / 1000) + 1 / 1000000 ≤ (101 / 100) * x + 4 / 1000000 := by
  rw [show (x + 1 / 1000000) * (1013 / 1000) + 1 / 1000000 =
      (101 / 100) * x + ((3 / 1000) * x + (1 / 1000000) * (1013 / 1000) + 1 / 1000000) by ring]
  exact add_le_add le_rfl (le_trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx (q_div_nn 3 1000)) le_rfl) le_rfl)
    (by norm_num))

private theorem q_z_sub_zd (z a p : ℚ) :
    z + 101 / 100 * a * p + a * p = z + 201 / 100 * a * p := by
  ring

private theorem b32_mul_abs_one (x y : Binary32) (A : ℚ) (hx : x.Finite) (hy : y.Finite)
    (hA : |numerical32 x| ≤ A) (hB : |numerical32 y| ≤ 1) (hALe : A ≤ 2) :
    (x.mul y).Finite ∧ |numerical32 (x.mul y)| ≤ A + 1 / 1000000 := by
  have hM := b32_mul_abs x y A 1 hx hy hA hB (by rw [mul_one]; exact hALe)
  rw [mul_one] at hM
  exact hM

private theorem projTrace_abs_le (x : Binary32) (hx : x.Finite) {B B' : ℚ}
    (hB : |numerical32 x| ≤ B) (hBB' : B ≤ B') (h1024 : B' ≤ 1024) :
    |numerical32 (Bounded32.projectSymmetric defaultControlConfig.traceBound x).value| ≤ B' := by
  rw [projTrace_id x hx (le_trans (le_trans hB hBB') h1024)]
  exact le_trans hB hBB'

private theorem one_mag_eq_zero : (Binary32.one).magnitudeEq 0 = false := rfl

private theorem one_num_eq_one : b32NumericallyEqual .one .one = true := rfl

theorem firstLoopSlot_weight_only_bound (delta vDelta decay : Binary32) (W Z D V : ℚ)
    (hDF : delta.Finite) (hDB : |numerical32 delta| ≤ D) (hDLe : D ≤ 40)
    (hVF : vDelta.Finite) (hVB : |numerical32 vDelta| ≤ V) (hVLe : V ≤ 1)
    (sl : Slot defaultControlConfig)
    (hW : |numerical32 sl.weight.value| ≤ W) (hWLe : W ≤ 1)
    (hZ : |numerical32 sl.z.value| ≤ Z) (hZD : |numerical32 sl.zDelta.value| ≤ Z)
    (hZLe : Z ≤ 1 / 100) :
    |numerical32 (firstLoopSlot defaultControlConfig delta vDelta decay .one sl).weight.value| ≤
      W + (D + V) * Z + 1 / 50000 := by
  have hVNN := le_trans (abs_nonneg _) hVB
  have hZNN := le_trans (abs_nonneg _) hZ
  have hDZLe : D * Z ≤ 2 / 5 :=
    le_trans (mul_le_mul hDLe hZLe hZNN (Nat.cast_nonneg 40)) (by norm_num)
  have hZVLe : Z * V ≤ 1 / 100 :=
    le_trans (mul_le_mul hZLe hVLe hVNN (q_div_nn 1 100)) (by rw [mul_one])
  have hDVZ : (D + V) * Z = D * Z + Z * V := by rw [add_mul, mul_comm V Z]
  have hDVZLe : (D + V) * Z ≤ 41 / 100 := by
    rw [hDVZ]; exact q_add_le_const hDZLe hZVLe (by norm_num)
  unfold firstLoopSlot
  simp only [one_mag_eq_zero, one_num_eq_one, Bool.false_eq_true, ↓reduceIte]
  have hDZ := b32_mul_abs delta sl.z.value D Z hDF sl.z.legal.1 hDB hZ
    (le_trans hDZLe (by norm_num))
  have hZV := b32_mul_abs sl.zDelta.value vDelta Z V sl.zDelta.legal.1 hVF hZD hVB
    (le_trans hZVLe (by norm_num))
  have hDw := b32_sub_abs _ _ (D * Z + 1 / 1000000) (Z * V + 1 / 1000000) hDZ.1 hZV.1 hDZ.2 hZV.2
    (q_add_le_const (add_le_add hDZLe le_rfl) (add_le_add hZVLe le_rfl) (by norm_num))
  have hDwB : |numerical32 ((delta.mul sl.z.value).sub (sl.zDelta.value.mul vDelta))| ≤
      (D + V) * Z + 3 / 1000000 :=
    le_trans hDw.2 (q_add_eps2 hDVZ.symm (by norm_num))
  have hRawW := b32_add_abs sl.weight.value _ W ((D + V) * Z + 3 / 1000000) sl.weight.legal.1
    hDw.1 hW hDwB (q_add_le_const hWLe (add_le_add hDVZLe le_rfl) (by norm_num))
  have hRawWB : |numerical32 (sl.weight.value.add _)| ≤ W + (D + V) * Z + 1 / 50000 :=
    le_trans hRawW.2 (q_add_eps_r (by norm_num))
  rw [projSym_id defaultControlConfig.weightBound _ hRawW.1 (by
    rw [weight100_upper]
    exact le_trans hRawWB (q_add_le_const (add_le_add hWLe hDVZLe) le_rfl (by norm_num)))]
  exact hRawWB

private theorem firstLoopSlot_beta_step (delta vDelta : Binary32)
    (P βLo βHi ALo D V βLo' βHi' ALo' AHi' : ℚ)
    (hDF : delta.Finite) (hDB : |numerical32 delta| ≤ D) (hDLe : D ≤ 40)
    (hVF : vDelta.Finite) (hVB : |numerical32 vDelta| ≤ V) (hVLe : V ≤ 1)
    (sl : Slot defaultControlConfig)
    (hP : |numerical32 sl.p.value| ≤ P) (hPLe : P ≤ 1 / 20)
    (hBLo : βLo ≤ numerical32 sl.beta.value) (hBHi : numerical32 sl.beta.value ≤ βHi)
    (hALo : ALo ≤ numerical32 sl.alpha) (hALoPos : 1 / 66000 ≤ ALo)
    (hBetaShift :
      βLo' ≤ βLo - (80 * (D + V + 1 / 1000) * P + 1 / 10000) ∧
      βHi + (80 * (D + V + 1 / 1000) * P + 1 / 10000) ≤ βHi')
    (hBetaInWide : -(87 / 8 : ℚ) ≤ βLo' ∧ βHi' ≤ -(73 / 8 : ℚ))
    (hNextAlpha :
      ∀ b : Binary32, b.Finite → βLo' ≤ numerical32 b → numerical32 b ≤ βHi' →
        ALo' ≤ numerical32 (Portable.exp b) ∧ numerical32 (Portable.exp b) ≤ AHi') :
    let sr := if Binary32.zero.less sl.alpha then defaultControlConfig.metaStep.value.div sl.alpha
      else .zero
    let betaTerm := (sr.mul (delta.sub vDelta)).mul sl.p.value
    let nextBeta := Bounded32.project defaultControlConfig.betaRange (sl.beta.value.add betaTerm)
    βLo' ≤ numerical32 nextBeta.value ∧ numerical32 nextBeta.value ≤ βHi' ∧
    ALo' ≤ numerical32 (alphaAfter sl.beta sl.alpha nextBeta) ∧
    numerical32 (alphaAfter sl.beta sl.alpha nextBeta) ≤ AHi' := by
  intro sr betaTerm nextBeta
  have hDNN := le_trans (abs_nonneg _) hDB
  have hVNN := le_trans (abs_nonneg _) hVB
  have hPNN := le_trans (abs_nonneg _) hP
  have hDV1NN : 0 ≤ D + V + 1 / 1000 := add_nonneg (add_nonneg hDNN hVNN) (q_div_nn 1 1000)
  have hDV1Le : D + V + 1 / 1000 ≤ 42 :=
    q_add_le_const (add_le_add hDLe hVLe) le_rfl (by norm_num)
  have hDVPNN : 0 ≤ (D + V + 1 / 1000) * P := mul_nonneg hDV1NN hPNN
  have hDVPLe : (D + V + 1 / 1000) * P ≤ 42 / 20 :=
    le_trans (mul_le_mul hDV1Le hPLe hPNN (Nat.cast_nonneg 42)) (by norm_num)
  have hShiftPos : 0 ≤ 80 * (D + V + 1 / 1000) * P + 1 / 10000 := by
    rw [mul_assoc]; exact add_nonneg (mul_nonneg (Nat.cast_nonneg 80) hDVPNN) (q_div_nn 1 10000)
  have hBLWide : -(87 / 8 : ℚ) ≤ numerical32 sl.beta.value :=
    le_trans (le_trans hBetaInWide.1 hBetaShift.1) (le_trans (sub_le_self _ hShiftPos) hBLo)
  have hBHWide : numerical32 sl.beta.value ≤ -(73 / 8 : ℚ) :=
    le_trans hBHi
      (le_trans (le_add_of_nonneg_right hShiftPos) (le_trans hBetaShift.2 hBetaInWide.2))
  have hAlphaF : sl.alpha.Finite := by
    rw [sl.alphaEq]
    exact (beta_wide_alpha_bounds sl.beta.value sl.beta.legal.1 hBLWide hBHWide).1
  have hAlPos : 0 < numerical32 sl.alpha :=
    lt_of_lt_of_le (by norm_num) (le_trans hALoPos hALo)
  have hPosAl : Binary32.zero.less sl.alpha = true := by
    rw [numerical32_less .zero sl.alpha binary32_zero_finite hAlphaF, binary32_zero_numerical,
      decide_eq_true_iff]
    exact hAlPos
  have hSrB : (defaultControlConfig.metaStep.value.div sl.alpha).Finite ∧
      |numerical32 (defaultControlConfig.metaStep.value.div sl.alpha)| ≤ 75 := by
    have hM := defaultMetaStep_bounds
    have hQ : |numerical32 defaultControlConfig.metaStep.value / numerical32 sl.alpha| ≤ 73 := by
      rw [abs_div, abs_of_pos hM.2.1, abs_of_pos hAlPos, div_le_iff₀ hAlPos]
      exact le_trans hM.2.2 (le_trans (by norm_num : (11 / 10000 : ℚ) ≤ 73 * (1 / 66000))
        (mul_le_mul_of_nonneg_left (le_trans hALoPos hALo) (Nat.cast_nonneg 73)))
    have hD := b32_div_finite_error_128 _ _ hM.1 hAlphaF (ne_of_gt hAlPos)
      (le_trans hQ (by norm_num))
    exact ⟨hD.1, le_trans (q_abs_le_of_sub hD.2 hQ) (by norm_num)⟩
  have hMetaDiff : |numerical32 delta - numerical32 vDelta| ≤ D + V :=
    le_trans (abs_sub _ _) (add_le_add hDB hVB)
  have hMeta := b32_sub_bound delta vDelta hDF hVF
    (le_trans hMetaDiff (q_add_le_const hDLe hVLe (by norm_num)))
  have hMetaB : |numerical32 (delta.sub vDelta)| ≤ D + V + 1 / 1000 := by
    have h1 := q_abs_le_of_sub hMeta.2 hMetaDiff
    have h2 : |numerical32 delta - numerical32 vDelta| / 16777216 ≤ 41 / 16777216 :=
      div_le_div_of_nonneg_right (le_trans hMetaDiff (q_add_le_const hDLe hVLe (by norm_num)))
        (by norm_num)
    exact le_trans h1 (add_le_add le_rfl (q_add_le_const h2 q_150_le_1e6 (by norm_num)))
  have hSrEq : sr = defaultControlConfig.metaStep.value.div sl.alpha := by
    dsimp only [sr]; rw [hPosAl]; rfl
  have hSrF : sr.Finite := by rw [hSrEq]; exact hSrB.1
  have hSrMulP : |numerical32 sr * numerical32 (delta.sub vDelta)| ≤ 75 * (D + V + 1 / 1000) := by
    rw [hSrEq, abs_mul]; exact mul_le_mul hSrB.2 hMetaB (abs_nonneg _) (Nat.cast_nonneg 75)
  have hSrMulF : (sr.mul (delta.sub vDelta)).Finite :=
    b32_mul_finite_of_abs_le_4096 _ _ hSrF hMeta.1
      (le_trans hSrMulP (le_trans (mul_le_mul_of_nonneg_left hDV1Le (Nat.cast_nonneg 75))
        (by norm_num)))
  have hSrMulB : |numerical32 (sr.mul (delta.sub vDelta))| ≤ 76 * (D + V + 1 / 1000) := by
    have hE := binary32_mul_relative _ _ hSrF hMeta.1 hSrMulF
    have h1 := q_abs_le_of_sub hE hSrMulP
    have hDiv : |numerical32 sr * numerical32 (delta.sub vDelta)| / 16777216 ≤
        75 * (D + V + 1 / 1000) / 16777216 :=
      div_le_div_of_nonneg_right hSrMulP (by norm_num)
    exact le_trans h1 (le_trans (add_le_add le_rfl (add_le_add hDiv q_150_le_1e6))
      (q_75_to_76 (le_add_of_nonneg_left (add_nonneg hDNN hVNN))))
  have hBetaStepP : |numerical32 (sr.mul (delta.sub vDelta)) * numerical32 sl.p.value| ≤
      76 * (D + V + 1 / 1000) * P := by
    rw [abs_mul]
    exact mul_le_mul hSrMulB hP (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg 76) hDV1NN)
  have hBetaStepM := b32_mul_finite_of_abs_le_4096 _ sl.p.value hSrMulF sl.p.legal.1
    (le_trans hBetaStepP (by
      rw [mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left hDVPLe (Nat.cast_nonneg 76)) (by norm_num)))
  have hBetaStepB : |numerical32 betaTerm| ≤ 79 * (D + V + 1 / 1000) * P + 1 / 200000 := by
    have hE := binary32_mul_relative _ sl.p.value hSrMulF sl.p.legal.1 hBetaStepM
    have h1 := q_abs_le_of_sub hE hBetaStepP
    have h2 : |numerical32 (sr.mul (delta.sub vDelta)) * numerical32 sl.p.value| / 16777216 ≤
        76 * (D + V + 1 / 1000) * P / 16777216 :=
      div_le_div_of_nonneg_right hBetaStepP (by norm_num)
    rw [mul_assoc (76 : ℚ)] at h1 h2; rw [mul_assoc (79 : ℚ)]
    exact le_trans h1 (le_trans (add_le_add le_rfl (add_le_add h2 q_150_le_1e6))
      (q_76_to_79 hDVPNN))
  have hShiftLe20 : 80 * (D + V + 1 / 1000) * P + 1 / 10000 ≤ 20 := by
    have hLoLeHi : βLo ≤ βHi' :=
      le_trans hBLo (le_trans hBHi (le_trans (le_add_of_nonneg_right hShiftPos) hBetaShift.2))
    have hSLe : 80 * (D + V + 1 / 1000) * P + 1 / 10000 ≤ βLo - βLo' :=
      le_sub_iff_add_le'.mpr (le_sub_iff_add_le.mp hBetaShift.1)
    exact le_trans hSLe (le_trans (sub_le_sub (le_trans hLoLeHi hBetaInWide.2) hBetaInWide.1)
      (by norm_num))
  have hSteppedAdd : |numerical32 sl.beta.value + numerical32 betaTerm| ≤ 64 := by
    have hSLB : |numerical32 sl.beta.value| ≤ 12 :=
      abs_le.mpr ⟨le_trans (by norm_num) hBLWide, le_trans hBHWide (by norm_num)⟩
    have hBTLeS : |numerical32 betaTerm| ≤ 80 * (D + V + 1 / 1000) * P + 1 / 10000 := by
      rw [mul_assoc (79 : ℚ)] at hBetaStepB; rw [mul_assoc (80 : ℚ)]
      exact le_trans hBetaStepB
        (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) hDVPNN) (by norm_num))
    exact le_trans (abs_add_le _ _) (q_add_le_const hSLB (le_trans hBTLeS hShiftLe20) (by norm_num))
  have hStepped := b32_add_bound sl.beta.value betaTerm sl.beta.legal.1 hBetaStepM hSteppedAdd
  have hSteppedErr : |numerical32 (sl.beta.value.add betaTerm) -
      (numerical32 sl.beta.value + numerical32 betaTerm)| ≤ 1 / 200000 := by
    have hDiv : |numerical32 sl.beta.value + numerical32 betaTerm| / 16777216 ≤ 64 / 16777216 :=
      div_le_div_of_nonneg_right hSteppedAdd (by norm_num)
    exact le_trans hStepped.2 (q_add_le_const hDiv q_150_le_1e6 (by norm_num))
  have hAddDiff : |numerical32 (sl.beta.value.add betaTerm) - numerical32 sl.beta.value| ≤
      80 * (D + V + 1 / 1000) * P + 1 / 10000 := by
    have hTri : |numerical32 (sl.beta.value.add betaTerm) - numerical32 sl.beta.value| ≤
        |numerical32 (sl.beta.value.add betaTerm) -
          (numerical32 sl.beta.value + numerical32 betaTerm)| + |numerical32 betaTerm| := by
      have hEq : numerical32 (sl.beta.value.add betaTerm) - numerical32 sl.beta.value =
          (numerical32 (sl.beta.value.add betaTerm) -
            (numerical32 sl.beta.value + numerical32 betaTerm)) + numerical32 betaTerm := by
        rw [sub_add_eq_sub_sub, sub_add_cancel]
      rw [hEq]; exact abs_add_le _ _
    have hSum := le_trans hTri (add_le_add hSteppedErr hBetaStepB)
    rw [mul_assoc (79 : ℚ), add_left_comm (1 / 200000 : ℚ), add_comm (1 / 200000 : ℚ)] at hSum
    rw [mul_assoc (80 : ℚ)]
    exact le_trans hSum
      (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) hDVPNN) (by norm_num))
  have hSteppedLo : βLo' ≤ numerical32 (sl.beta.value.add betaTerm) := by
    have h1 : numerical32 sl.beta.value - (80 * (D + V + 1 / 1000) * P + 1 / 10000) ≤
        numerical32 (sl.beta.value.add betaTerm) := by
      rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hAddDiff).1
    exact le_trans hBetaShift.1 (le_trans (sub_le_sub_right hBLo _) h1)
  have hSteppedHi : numerical32 (sl.beta.value.add betaTerm) ≤ βHi' :=
    le_trans (sub_le_iff_le_add'.mp (abs_le.mp hAddDiff).2)
      (le_trans (add_le_add hBHi le_rfl) hBetaShift.2)
  have hNextBVal : nextBeta.value = sl.beta.value.add betaTerm :=
    defaultControlConfig.betaRange.saturate_identity _
      (defaultBetaRange_contains_wide _ hStepped.1
        (le_trans hBetaInWide.1 hSteppedLo) (le_trans hSteppedHi hBetaInWide.2))
  have hNextABnds : ALo' ≤ numerical32 (alphaAfter sl.beta sl.alpha nextBeta) ∧
      numerical32 (alphaAfter sl.beta sl.alpha nextBeta) ≤ AHi' := by
    rw [alphaAfter_eq sl.beta sl.alpha nextBeta sl.alphaEq, hNextBVal]
    exact hNextAlpha _ hStepped.1 hSteppedLo hSteppedHi
  exact ⟨by rw [hNextBVal]; exact hSteppedLo, by rw [hNextBVal]; exact hSteppedHi,
    hNextABnds.1, hNextABnds.2⟩

theorem firstLoopSlot_bounded (delta vDelta decay : Binary32)
    (W Z H P βLo βHi ALo AHi D V βLo' βHi' ALo' AHi' : ℚ)
    (hDF : delta.Finite) (hDB : |numerical32 delta| ≤ D) (hDLe : D ≤ 40)
    (hVF : vDelta.Finite) (hVB : |numerical32 vDelta| ≤ V) (hVLe : V ≤ 1)
    (hDecF : decay.Finite) (hDec0 : 0 ≤ numerical32 decay) (hDec1 : numerical32 decay ≤ 1)
    (sl : Slot defaultControlConfig)
    (hSl : BoundedSlot W Z H P βLo βHi ALo AHi sl)
    (hWLe : W ≤ 1 / 10) (hZLe : Z ≤ 1 / 100) (hHLe : H ≤ 1 / 2) (hPLe : P ≤ 1 / 20)
    (hALoPos : 1 / 66000 ≤ ALo)
    (hBetaShift :
      βLo' ≤ βLo - (80 * (D + V + 1 / 1000) * P + 1 / 10000) ∧
      βHi + (80 * (D + V + 1 / 1000) * P + 1 / 10000) ≤ βHi')
    (hBetaInWide : -(87 / 8 : ℚ) ≤ βLo' ∧ βHi' ≤ -(73 / 8 : ℚ))
    (hNextAlpha :
      ∀ b : Binary32, b.Finite → βLo' ≤ numerical32 b → numerical32 b ≤ βHi' →
        ALo' ≤ numerical32 (Portable.exp b) ∧ numerical32 (Portable.exp b) ≤ AHi') :
    BoundedSlot
      (W + (D + V) * Z + 5 / 1000000)
      (Z + 1 / 1000000)
      (H + (D + V) * Z + 5 / 1000000)
      (P + 1 / 1000000)
      βLo' βHi' ALo' AHi'
      (firstLoopSlot defaultControlConfig delta vDelta decay .one sl) := by
  rcases hSl with ⟨hW, hZ, hZD, hZB, hH, hHO, hHT, hP, hDW, hBLo, hBHi, hALo, hAHi⟩
  have hDNN := le_trans (abs_nonneg _) hDB
  have hVNN := le_trans (abs_nonneg _) hVB
  have hZNN := le_trans (abs_nonneg _) hZ
  have hWNN := le_trans (abs_nonneg _) hW
  have hDZLe : D * Z ≤ 2 / 5 :=
    le_trans (mul_le_mul hDLe hZLe hZNN (Nat.cast_nonneg 40)) (by norm_num)
  have hZVLe : Z * V ≤ 1 / 100 :=
    le_trans (mul_le_mul hZLe hVLe hVNN (q_div_nn 1 100)) (by rw [mul_one])
  have hDVZ : (D + V) * Z = D * Z + Z * V := by rw [add_mul, mul_comm V Z]
  have hDVZNN : 0 ≤ (D + V) * Z := mul_nonneg (add_nonneg hDNN hVNN) hZNN
  have hDVZLe : (D + V) * Z ≤ 41 / 100 := by
    rw [hDVZ]; exact q_add_le_const hDZLe hZVLe (by norm_num)
  unfold firstLoopSlot
  simp only [one_mag_eq_zero, one_num_eq_one, Bool.false_eq_true, ↓reduceIte]
  have hDZ := b32_mul_abs delta sl.z.value D Z hDF sl.z.legal.1 hDB hZ
    (le_trans hDZLe (by norm_num))
  have hZV := b32_mul_abs sl.zDelta.value vDelta Z V sl.zDelta.legal.1 hVF hZD hVB
    (le_trans hZVLe (by norm_num))
  have hDw := b32_sub_abs _ _ (D * Z + 1 / 1000000) (Z * V + 1 / 1000000) hDZ.1 hZV.1 hDZ.2 hZV.2
    (q_add_le_const (add_le_add hDZLe le_rfl) (add_le_add hZVLe le_rfl) (by norm_num))
  have hDwB : |numerical32 ((delta.mul sl.z.value).sub (sl.zDelta.value.mul vDelta))| ≤
      (D + V) * Z + 3 / 1000000 :=
    le_trans hDw.2 (q_add_eps2 hDVZ.symm (by norm_num))
  have hRawW := b32_add_abs sl.weight.value _ W ((D + V) * Z + 3 / 1000000) sl.weight.legal.1
    hDw.1 hW hDwB (q_add_le_const hWLe (add_le_add hDVZLe le_rfl) (by norm_num))
  have hRawWB : |numerical32 (sl.weight.value.add _)| ≤ W + (D + V) * Z + 5 / 1000000 :=
    le_trans hRawW.2 (q_add_eps_r (by norm_num))
  have hWOutLe : W + (D + V) * Z + 5 / 1000000 ≤ 100 :=
    q_add_le_const (add_le_add hWLe hDVZLe) le_rfl (by norm_num)
  have hNW := projSym_id defaultControlConfig.weightBound _ hRawW.1
    (by rw [weight100_upper]; exact le_trans hRawWB hWOutLe)
  have hNotClip : (!(b32NumericallyEqual
      (Bounded32.projectSymmetric defaultControlConfig.weightBound
        (sl.weight.value.add ((delta.mul sl.z.value).sub (sl.zDelta.value.mul vDelta)))).value
      (sl.weight.value.add ((delta.mul sl.z.value).sub (sl.zDelta.value.mul vDelta))))) =
      false := by
    rw [hNW]; unfold b32NumericallyEqual
    simp only [Binary32.finite_not_nan _ hRawW.1, Bool.not_false, Bool.true_and,
      beq_self_eq_true, Bool.true_or, Bool.not_true]
  simp only [hNotClip, Bool.false_eq_true, ↓reduceIte]
  have hBetaRes := firstLoopSlot_beta_step delta vDelta P βLo βHi ALo D V βLo' βHi' ALo' AHi'
    hDF hDB hDLe hVF hVB hVLe sl hP hPLe hBLo hBHi hALo hALoPos hBetaShift hBetaInWide hNextAlpha
  have hDZB := b32_mul_abs delta sl.zBar.value D Z hDF sl.zBar.legal.1 hDB hZB
    (le_trans hDZLe (by norm_num))
  have hHTAdd := b32_add_abs sl.hTemp.value _ H (D * Z + 1 / 1000000) sl.hTemp.legal.1 hDZB.1
    hHT hDZB.2 (q_add_le_const hHLe (add_le_add hDZLe le_rfl) (by norm_num))
  have hHTAddB : |numerical32 (sl.hTemp.value.add _)| ≤ H + D * Z + 2 / 1000000 :=
    le_trans hHTAdd.2 (q_add_eps_r (by norm_num))
  have hNH := b32_sub_abs _ _ (H + D * Z + 2 / 1000000) (Z * V + 1 / 1000000) hHTAdd.1 hZV.1
    hHTAddB hZV.2
    (q_add_le_const (add_le_add (add_le_add hHLe hDZLe) le_rfl) (add_le_add hZVLe le_rfl)
      (by norm_num))
  have hNHB : |numerical32 ((sl.hTemp.value.add _).sub _)| ≤ H + (D + V) * Z + 5 / 1000000 :=
    le_trans hNH.2 (q_add_eps_h hDVZ.symm (by norm_num))
  have hHOutLe : H + (D + V) * Z + 5 / 1000000 ≤ 1024 :=
    q_add_le_const (add_le_add hHLe hDVZLe) le_rfl (by norm_num)
  have hDecB : |numerical32 decay| ≤ 1 := by rw [abs_of_nonneg hDec0]; exact hDec1
  have hNZ := b32_mul_abs_one sl.z.value decay Z sl.z.legal.1 hDecF hZ hDecB
    (le_trans hZLe (by norm_num))
  have hNZB := b32_mul_abs_one sl.zBar.value decay Z sl.zBar.legal.1 hDecF hZB hDecB
    (le_trans hZLe (by norm_num))
  have hNP := b32_mul_abs_one sl.p.value decay P sl.p.legal.1 hDecF hP hDecB
    (le_trans hPLe (by norm_num))
  have hZOutLe : Z + 1 / 1000000 ≤ 1024 := q_add_le_const hZLe le_rfl (by norm_num)
  have hPOutLe : P + 1 / 1000000 ≤ 1024 := q_add_le_const hPLe le_rfl (by norm_num)
  have hH_le : |numerical32 sl.h.value| ≤ H + (D + V) * Z + 5 / 1000000 :=
    q_le_of_le_add_nonneg (q_le_of_le_add_nonneg hH hDVZNN) (q_div_nn 5 1000000)
  have hDwOut : |numerical32 ((delta.mul sl.z.value).sub (sl.zDelta.value.mul vDelta))| ≤
      W + (D + V) * Z + 5 / 1000000 :=
    le_trans hDwB (add_le_add (le_add_of_nonneg_left hWNN) (by norm_num))
  exact ⟨by rw [hNW]; exact hRawWB,
    projTrace_abs_le _ hNZ.1 hNZ.2 le_rfl hZOutLe,
    by rw [binary32_zero_numerical, abs_zero]; exact add_nonneg hZNN (q_div_nn 1 1000000),
    projTrace_abs_le _ hNZB.1 hNZB.2 le_rfl hZOutLe,
    projTrace_abs_le _ hNH.1 hNHB le_rfl hHOutLe,
    projTrace_abs_le _ sl.h.legal.1 hH_le le_rfl hHOutLe,
    projTrace_abs_le _ hNH.1 hNHB le_rfl hHOutLe,
    projTrace_abs_le _ hNP.1 hNP.2 le_rfl hPOutLe,
    projTrace_abs_le _ hDw.1 hDwOut le_rfl (le_trans hWOutLe (by norm_num)),
    hBetaRes.1, hBetaRes.2.1, hBetaRes.2.2.1, hBetaRes.2.2.2⟩

private theorem secondLoopSlot_h_step (nextZ zd phi : Binary32)
    (Z H AHi Phi : ℚ)
    (hPhiF : phi.Finite) (hPhiB : |numerical32 phi| ≤ Phi) (hPhiLe : Phi ≤ 1)
    (hZLe : Z ≤ 1 / 500) (hHLe : H ≤ 1 / 2) (hAHiLe : AHi ≤ 1 / 5000)
    (hZNN : 0 ≤ Z) (hAHiNN : 0 ≤ AHi)
    (sl : Slot defaultControlConfig)
    (hH : |numerical32 sl.h.value| ≤ H) (hHO : |numerical32 sl.hOld.value| ≤ H)
    (hNZF : nextZ.Finite) (hNZB : |numerical32 nextZ| ≤ Z + (101 / 100) * AHi * Phi + 5 / 1000000)
    (hZdF : zd.Finite) (hZdB : |numerical32 zd| ≤ AHi * Phi + 1 / 1000000) :
    let hNew := (sl.h.value.sub (sl.hOld.value.mul ((nextZ.sub zd).mul phi))).sub
      (sl.h.value.mul (zd.mul phi))
    hNew.Finite ∧ |numerical32 hNew| ≤ H + H * (Z + 3 * AHi) * Phi + 1 / 100000 := by
  intro hNew
  have hPhiNN := le_trans (abs_nonneg _) hPhiB
  have hAPNN : 0 ≤ AHi * Phi := mul_nonneg hAHiNN hPhiNN
  have hAPLe : AHi * Phi ≤ 1 / 5000 :=
    le_trans (mul_le_mul hAHiLe hPhiLe hPhiNN (q_div_nn 1 5000)) (by rw [mul_one])
  have hZPLe : Z * Phi ≤ 1 / 500 :=
    le_trans (mul_le_mul hZLe hPhiLe hPhiNN (q_div_nn 1 500)) (by rw [mul_one])
  have hPhiSq : Phi * Phi ≤ Phi :=
    (mul_le_mul_of_nonneg_left hPhiLe hPhiNN).trans (by rw [mul_one])
  have hAPPhi : AHi * Phi * Phi ≤ AHi * Phi := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hPhiSq hAHiNN
  have hHAPLe : H * (AHi * Phi) ≤ 1 / 10000 :=
    le_trans (mul_le_mul hHLe hAPLe hAPNN (q_div_nn 1 2)) (by norm_num)
  have hZdLe : AHi * Phi + 1 / 1000000 ≤ 1 / 4000 := q_add_le_const hAPLe le_rfl (by norm_num)
  have h101AP : (101 / 100) * AHi * Phi ≤ 101 / 500000 := by
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hAPLe (q_div_nn 101 100)) (by norm_num)
  have hZdPhi := b32_mul_abs zd phi (AHi * Phi + 1 / 1000000) Phi hZdF hPhiF hZdB hPhiB
    (le_trans (mul_le_mul hZdLe hPhiLe hPhiNN (q_div_nn 1 4000)) (by norm_num))
  have hZdPhiB : |numerical32 (zd.mul phi)| ≤ AHi * Phi + 2 / 1000000 := by
    refine le_trans hZdPhi.2 ?_
    rw [add_mul, add_assoc]
    exact add_le_add hAPPhi (le_trans (add_le_add
      (mul_le_of_le_one_right (q_div_nn 1 1000000) hPhiLe) le_rfl) (by norm_num))
  have hZmZd := b32_sub_abs nextZ zd (Z + (101 / 100) * AHi * Phi + 5 / 1000000)
    (AHi * Phi + 1 / 1000000) hNZF hZdF hNZB hZdB
    (q_add_le_const (add_le_add (add_le_add hZLe h101AP) le_rfl) hZdLe (by norm_num))
  have hZmZdB : |numerical32 (nextZ.sub zd)| ≤ Z + (201 / 100) * AHi * Phi + 7 / 1000000 :=
    le_trans hZmZd.2 (q_add_eps2 (q_z_sub_zd Z AHi Phi) (by norm_num))
  have h201AP : (201 / 100) * AHi * Phi ≤ 201 / 500000 := by
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hAPLe (q_div_nn 201 100)) (by norm_num)
  have hZmZdLe : Z + (201 / 100) * AHi * Phi + 7 / 1000000 ≤ 1 / 100 :=
    q_add_le_const (add_le_add hZLe h201AP) le_rfl (by norm_num)
  have hZmZdPhi := b32_mul_abs (nextZ.sub zd) phi
    (Z + (201 / 100) * AHi * Phi + 7 / 1000000) Phi hZmZd.1 hPhiF hZmZdB hPhiB
    (le_trans (mul_le_mul hZmZdLe hPhiLe hPhiNN (q_div_nn 1 100)) (by norm_num))
  have hZmZdPhiB : |numerical32 ((nextZ.sub zd).mul phi)| ≤
      (Z + (201 / 100) * AHi) * Phi + 8 / 1000000 := by
    refine le_trans hZmZdPhi.2 ?_
    rw [add_mul, add_mul, add_mul, mul_assoc (201 / 100 : ℚ) AHi Phi,
      mul_assoc (201 / 100 : ℚ) (AHi * Phi) Phi]
    have h1 : (201 / 100 : ℚ) * (AHi * Phi * Phi) ≤ (201 / 100) * (AHi * Phi) :=
      mul_le_mul_of_nonneg_left hAPPhi (q_div_nn 201 100)
    have h2 : (7 / 1000000 : ℚ) * Phi ≤ 7 / 1000000 :=
      (mul_le_mul_of_nonneg_left hPhiLe
        (show (0 : ℚ) ≤ 7 / 1000000 from q_div_nn 7 1000000)).trans (by rw [mul_one])
    have h3 := add_le_add (add_le_add (add_le_add (le_refl (Z * Phi)) h1) h2)
      (le_refl (1 / 1000000 : ℚ))
    rw [add_assoc (Z * Phi + (201 / 100) * (AHi * Phi))] at h3
    exact le_trans h3 (add_le_add le_rfl (by norm_num))
  have hZmZdPhiNN : 0 ≤ (Z + (201 / 100) * AHi) * Phi + 8 / 1000000 :=
    add_nonneg (mul_nonneg (add_nonneg hZNN (mul_nonneg (q_div_nn 201 100) hAHiNN)) hPhiNN)
      (q_div_nn 8 1000000)
  have hZmZdPhiLe : (Z + (201 / 100) * AHi) * Phi + 8 / 1000000 ≤ 1 / 100 := by
    rw [add_mul, mul_assoc]
    exact q_add_le_const
      (add_le_add hZPLe (mul_le_mul_of_nonneg_left hAPLe (q_div_nn 201 100))) le_rfl (by norm_num)
  have hT1 := b32_mul_abs sl.hOld.value _ H ((Z + (201 / 100) * AHi) * Phi + 8 / 1000000)
    sl.hOld.legal.1 hZmZdPhi.1 hHO hZmZdPhiB
    (le_trans (mul_le_mul hHLe hZmZdPhiLe hZmZdPhiNN (q_div_nn 1 2)) (by norm_num))
  have hT1Le : H * ((Z + (201 / 100) * AHi) * Phi + 8 / 1000000) + 1 / 1000000 ≤ 1 / 100 :=
    q_add_le_const (mul_le_mul hHLe hZmZdPhiLe hZmZdPhiNN (q_div_nn 1 2)) le_rfl (by norm_num)
  have hS1 := b32_sub_abs sl.h.value _ H
    (H * ((Z + (201 / 100) * AHi) * Phi + 8 / 1000000) + 1 / 1000000)
    sl.h.legal.1 hT1.1 hH hT1.2 (q_add_le_const hHLe hT1Le (by norm_num))
  have hAP2Le : AHi * Phi + 2 / 1000000 ≤ 1 / 4000 :=
    q_add_le_const hAPLe le_rfl (by norm_num)
  have hT2 := b32_mul_abs sl.h.value (zd.mul phi) H (AHi * Phi + 2 / 1000000) sl.h.legal.1
    hZdPhi.1 hH hZdPhiB
    (le_trans (mul_le_mul hHLe hAP2Le (add_nonneg hAPNN (q_div_nn 2 1000000)) (q_div_nn 1 2))
      (by norm_num))
  have hT2Le : H * (AHi * Phi + 2 / 1000000) + 1 / 1000000 ≤ 1 / 100 :=
    q_add_le_const (mul_le_mul hHLe hAP2Le (add_nonneg hAPNN (q_div_nn 2 1000000))
      (q_div_nn 1 2)) le_rfl (by norm_num)
  have hS2 := b32_sub_abs (sl.h.value.sub (sl.hOld.value.mul ((nextZ.sub zd).mul phi)))
    (sl.h.value.mul (zd.mul phi))
    (H + (H * ((Z + (201 / 100) * AHi) * Phi + 8 / 1000000) + 1 / 1000000) + 1 / 1000000)
    (H * (AHi * Phi + 2 / 1000000) + 1 / 1000000)
    hS1.1 hT2.1 hS1.2 hT2.2
    (q_add_le_const (add_le_add (add_le_add hHLe hT1Le) le_rfl) hT2Le (by norm_num))
  refine ⟨hS2.1, ?_⟩
  have hRe : H + (H * ((Z + (201 / 100) * AHi) * Phi + 8 / 1000000) + 1 / 1000000) +
      1 / 1000000 + (H * (AHi * Phi + 2 / 1000000) + 1 / 1000000) + 1 / 1000000 =
      H + H * (Z + 3 * AHi) * Phi +
        ((1 / 100) * (H * (AHi * Phi)) + (10 / 1000000) * H + 4 / 1000000) := by
    ring
  have hB := hS2.2
  rw [hRe] at hB
  exact le_trans hB (add_le_add le_rfl (le_trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hHAPLe (q_div_nn 1 100))
      (mul_le_mul_of_nonneg_left hHLe (q_div_nn 10 1000000))) le_rfl) (by norm_num)))

theorem secondLoopSlot_bounded (oneSubT phi : Binary32)
    (W Z H P βLo βHi ALo AHi Phi : ℚ)
    (hOSTF : oneSubT.Finite) (hOSTB : |numerical32 oneSubT| ≤ 101 / 100)
    (hPhiF : phi.Finite) (hPhiB : |numerical32 phi| ≤ Phi) (hPhiLe : Phi ≤ 1)
    (sl : Slot defaultControlConfig)
    (hSl : BoundedSlot W Z H P βLo βHi ALo AHi sl)
    (hZLe : Z ≤ 1 / 500) (hHLe : H ≤ 1 / 2) (hPLe : P ≤ 1 / 20)
    (hBetaInWide : -(87 / 8 : ℚ) ≤ βLo ∧ βHi ≤ -(73 / 8 : ℚ))
    (hALoNN : 0 ≤ ALo) (hAHiLe : AHi ≤ 1 / 5000) :
    BoundedSlot
      W
      (Z + (101 / 100) * AHi * Phi + 5 / 1000000)
      (H + H * (Z + 3 * AHi) * Phi + 1 / 100000)
      (P + H * Phi + 5 / 1000000)
      βLo βHi ALo AHi
      (secondLoopSlot defaultControlConfig false Binary32.one oneSubT sl phi) := by
  rcases hSl with ⟨hW, hZ, hZD, hZB, hH, hHO, hHT, hP, hDW, hBLo, hBHi, hALo, hAHi⟩
  have hZNN := le_trans (abs_nonneg _) hZ
  have hHNN := le_trans (abs_nonneg _) hH
  have hPhiNN := le_trans (abs_nonneg _) hPhiB
  have hAHiNN : 0 ≤ AHi := le_trans hALoNN (le_trans hALo hAHi)
  have hAPNN : 0 ≤ AHi * Phi := mul_nonneg hAHiNN hPhiNN
  have hAPLe : AHi * Phi ≤ 1 / 5000 :=
    le_trans (mul_le_mul hAHiLe hPhiLe hPhiNN (q_div_nn 1 5000)) (by rw [mul_one])
  have hZPLe : Z * Phi ≤ 1 / 500 :=
    le_trans (mul_le_mul hZLe hPhiLe hPhiNN (q_div_nn 1 500)) (by rw [mul_one])
  have hHPNN : 0 ≤ H * Phi := mul_nonneg hHNN hPhiNN
  have hHPLe : H * Phi ≤ 1 / 2 :=
    le_trans (mul_le_mul hHLe hPhiLe hPhiNN (q_div_nn 1 2)) (by rw [mul_one])
  have hHZ : 0 ≤ H * (Z + 3 * AHi) * Phi :=
    mul_nonneg (mul_nonneg hHNN (add_nonneg hZNN (mul_nonneg (Nat.cast_nonneg 3) hAHiNN))) hPhiNN
  have hZOutGrow : 0 ≤ (101 / 100) * AHi * Phi := by
    rw [mul_assoc]; exact mul_nonneg (q_div_nn 101 100) hAPNN
  unfold secondLoopSlot
  by_cases hSkip : (b32IsZero phi || !decide phi.Finite) = true
  · simp only [hSkip, ↓reduceIte]
    exact ⟨hW, q_le_of_le_add_nonneg (q_le_of_le_add_nonneg hZ hZOutGrow) (q_div_nn 5 1000000),
      q_le_of_le_add_nonneg (q_le_of_le_add_nonneg hZD hZOutGrow) (q_div_nn 5 1000000),
      q_le_of_le_add_nonneg (q_le_of_le_add_nonneg hZB hZOutGrow) (q_div_nn 5 1000000),
      q_le_of_le_add_nonneg (q_le_of_le_add_nonneg hH hHZ) (q_div_nn 1 100000),
      q_le_of_le_add_nonneg (q_le_of_le_add_nonneg hHO hHZ) (q_div_nn 1 100000),
      q_le_of_le_add_nonneg (q_le_of_le_add_nonneg hHT hHZ) (q_div_nn 1 100000),
      q_le_of_le_add_nonneg (q_le_of_le_add_nonneg hP hHPNN) (q_div_nn 5 1000000),
      hDW, hBLo, hBHi, hALo, hAHi⟩
  · have hSkipF : (b32IsZero phi || !decide phi.Finite) = false := Bool.eq_false_iff.mpr hSkip
    simp only [hSkipF, Bool.false_eq_true, ↓reduceIte]
    have hAlphaF : sl.alpha.Finite := by
      rw [sl.alphaEq]
      exact (beta_wide_alpha_bounds sl.beta.value sl.beta.legal.1
        (le_trans hBetaInWide.1 hBLo) (le_trans hBHi hBetaInWide.2)).1
    have hOneAl : (Binary32.one.mul sl.alpha).Finite ∧
        |numerical32 (Binary32.one.mul sl.alpha)| ≤ AHi := by
      have hF := b32_mul_finite_of_abs_le .one sl.alpha binary32_one_finite hAlphaF
        (by rw [binary32_one_numerical, one_mul, abs_of_nonneg (le_trans hALoNN hALo)]
            exact le_trans (le_trans hAHi hAHiLe) (by norm_num))
      have hR := binary32_mul_roundNearestEven .one sl.alpha binary32_one_finite hAlphaF hF
      rw [binary32_one_numerical, Rat.cast_one, one_mul, roundNearestEven_exact32 _ hAlphaF] at hR
      have hEq : numerical32 (Binary32.one.mul sl.alpha) = numerical32 sl.alpha :=
        Rat.cast_inj.mp hR
      exact ⟨hF, by rw [hEq, abs_of_nonneg (le_trans hALoNN hALo)]; exact hAHi⟩
    let zd := (Binary32.one.mul sl.alpha).mul phi
    have hZd := b32_mul_abs (Binary32.one.mul sl.alpha) phi AHi Phi hOneAl.1 hPhiF hOneAl.2 hPhiB
      (le_trans hAPLe (by norm_num))
    have hZdLe : AHi * Phi + 1 / 1000000 ≤ 1 / 4000 := q_add_le_const hAPLe le_rfl (by norm_num)
    have hZdOST := b32_mul_abs zd oneSubT (AHi * Phi + 1 / 1000000) (101 / 100) hZd.1 hOSTF
      hZd.2 hOSTB (le_trans (mul_le_mul_of_nonneg_right hZdLe (q_div_nn 101 100)) (by norm_num))
    have h101AP : (101 / 100) * AHi * Phi ≤ 101 / 500000 := by
      rw [mul_assoc]
      exact le_trans (mul_le_mul_of_nonneg_left hAPLe (q_div_nn 101 100)) (by norm_num)
    have hZdOSTB : |numerical32 (zd.mul oneSubT)| ≤ (101 / 100) * AHi * Phi + 3 / 1000000 := by
      rw [mul_assoc (101 / 100 : ℚ) AHi Phi]
      exact le_trans hZdOST.2 (q_mul_eps (by norm_num))
    have hNZ := b32_add_abs sl.z.value (zd.mul oneSubT) Z
      ((101 / 100) * AHi * Phi + 3 / 1000000) sl.z.legal.1 hZdOST.1 hZ hZdOSTB
      (q_add_le_const hZLe (add_le_add h101AP le_rfl) (by norm_num))
    have hNZB_bound : |numerical32 (sl.z.value.add (zd.mul oneSubT))| ≤
        Z + (101 / 100) * AHi * Phi + 5 / 1000000 :=
      le_trans hNZ.2 (q_add_eps_r (by norm_num))
    have hHPhi := b32_mul_abs sl.h.value phi H Phi sl.h.legal.1 hPhiF hH hPhiB
      (le_trans hHPLe (by norm_num))
    have hNP := b32_add_abs sl.p.value (sl.h.value.mul phi) P (H * Phi + 1 / 1000000)
      sl.p.legal.1 hHPhi.1 hP hHPhi.2
      (q_add_le_const hPLe (add_le_add hHPLe le_rfl) (by norm_num))
    have hNPB : |numerical32 (sl.p.value.add (sl.h.value.mul phi))| ≤
        P + H * Phi + 5 / 1000000 :=
      le_trans hNP.2 (q_add_eps_r (by norm_num))
    have hZBPhi := b32_mul_abs sl.zBar.value phi Z Phi sl.zBar.legal.1 hPhiF hZB hPhiB
      (le_trans hZPLe (by norm_num))
    have hSubZB := b32_sub_abs oneSubT (sl.zBar.value.mul phi) (101 / 100) (Z * Phi + 1 / 1000000)
      hOSTF hZBPhi.1 hOSTB hZBPhi.2
      (q_add_le_const le_rfl (add_le_add hZPLe le_rfl) (by norm_num))
    have hSubZBB : |numerical32 (oneSubT.sub (sl.zBar.value.mul phi))| ≤ 1013 / 1000 :=
      le_trans hSubZB.2
        (q_add_le_const (add_le_add le_rfl (add_le_add hZPLe le_rfl)) le_rfl (by norm_num))
    have hZdSub := b32_mul_abs zd (oneSubT.sub (sl.zBar.value.mul phi))
      (AHi * Phi + 1 / 1000000) (1013 / 1000) hZd.1 hSubZB.1 hZd.2 hSubZBB
      (le_trans (mul_le_mul_of_nonneg_right hZdLe (q_div_nn 1013 1000)) (by norm_num))
    have hZdSubB : |numerical32 (zd.mul (oneSubT.sub (sl.zBar.value.mul phi)))| ≤
        (101 / 100) * AHi * Phi + 4 / 1000000 := by
      rw [mul_assoc (101 / 100 : ℚ) AHi Phi]
      exact le_trans hZdSub.2 (q_zdSub_bound hAPLe)
    have hNZB := b32_add_abs sl.zBar.value _ Z ((101 / 100) * AHi * Phi + 4 / 1000000)
      sl.zBar.legal.1 hZdSub.1 hZB hZdSubB
      (q_add_le_const hZLe (add_le_add h101AP le_rfl) (by norm_num))
    have hNZBB : |numerical32 (sl.zBar.value.add _)| ≤
        Z + (101 / 100) * AHi * Phi + 5 / 1000000 :=
      le_trans hNZB.2 (q_add_eps_r (by norm_num))
    have hS2 := secondLoopSlot_h_step (sl.z.value.add (zd.mul oneSubT)) zd phi Z H AHi Phi
      hPhiF hPhiB hPhiLe hZLe hHLe hAHiLe hZNN hAHiNN sl hH hHO hNZ.1 hNZB_bound hZd.1 hZd.2
    have hAlphaId : alphaAfter sl.beta sl.alpha sl.beta = sl.alpha := by
      unfold alphaAfter; simp only [↓reduceIte]
    have hZOutLe : Z + (101 / 100) * AHi * Phi + 5 / 1000000 ≤ 1024 :=
      q_add_le_const (add_le_add hZLe h101AP) le_rfl (by norm_num)
    have hHOutLe : H + H * (Z + 3 * AHi) * Phi + 1 / 100000 ≤ 1024 := by
      have hZA1 : Z + 3 * AHi ≤ 1 :=
        le_trans (add_le_add hZLe (mul_le_mul_of_nonneg_left hAHiLe (Nat.cast_nonneg 3)))
          (by norm_num)
      have hHZA : H * (Z + 3 * AHi) * Phi ≤ 1 / 2 :=
        le_trans (mul_le_mul (le_trans (mul_le_mul hHLe hZA1
          (add_nonneg hZNN (mul_nonneg (Nat.cast_nonneg 3) hAHiNN))
          (show (0 : ℚ) ≤ 1 / 2 from q_div_nn 1 2))
          (by rw [mul_one])) hPhiLe hPhiNN (show (0 : ℚ) ≤ 1 / 2 from q_div_nn 1 2))
          (by rw [mul_one])
      exact q_add_le_const (add_le_add hHLe hHZA) le_rfl (by norm_num)
    have hPOutLe : P + H * Phi + 5 / 1000000 ≤ 1024 :=
      q_add_le_const (add_le_add hPLe hHPLe) le_rfl (by norm_num)
    have hZdOut : |numerical32 zd| ≤ Z + (101 / 100) * AHi * Phi + 5 / 1000000 := by
      refine le_trans hZd.2 (add_le_add ?_ (by norm_num))
      rw [mul_assoc]
      exact le_trans (le_mul_of_one_le_left hAPNN (by norm_num)) (le_add_of_nonneg_left hZNN)
    exact ⟨hW,
      projTrace_abs_le _ hNZ.1 hNZB_bound le_rfl hZOutLe,
      projTrace_abs_le _ hZd.1 hZdOut le_rfl hZOutLe,
      projTrace_abs_le _ hNZB.1 hNZBB le_rfl hZOutLe,
      projTrace_abs_le _ sl.h.legal.1 (q_le_of_le_add_nonneg (q_le_of_le_add_nonneg hH hHZ)
        (q_div_nn 1 100000)) le_rfl hHOutLe,
      q_le_of_le_add_nonneg (q_le_of_le_add_nonneg hHO hHZ) (q_div_nn 1 100000),
      projTrace_abs_le _ hS2.1 hS2.2 le_rfl hHOutLe,
      projTrace_abs_le _ hNP.1 hNPB le_rfl hPOutLe,
      hDW, hBLo, hBHi,
      by dsimp only; rw [hAlphaId]; exact hALo,
      by dsimp only; rw [hAlphaId]; exact hAHi⟩

end AcornVerif.V2.AgentV2PerceivingFrame2SarsaSlots
