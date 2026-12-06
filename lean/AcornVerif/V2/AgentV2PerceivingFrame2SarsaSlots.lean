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
open AcornVerif.V2.AgentV2PerceivingFrame2Dyn
open AcornVerif.V2.AgentV2PerceivingFrame2Control
open Float.Model (Format)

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
  subst hF; change (v.set j.val x j.isLt)[j.val]'j.isLt = x; simp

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

theorem traceCoeff_unit_bounds (mode : TraceMode) (lam pi mu : Binary32) :
    Acorn.Poly.unitInterval.Contains (traceCoeff mode lam pi mu) := by
  cases mode with
  | onPolicy => exact Acorn.Poly.unitInterval.saturate_contains lam
  | treeBackup => exact Acorn.Poly.unitInterval.saturate_contains _
  | retrace =>
    change Acorn.Poly.unitInterval.Contains (retraceCoeff lam pi mu)
    unfold retraceCoeff
    by_cases hM : (retraceRatio pi mu).magnitudeEq 0 = true
    · simp only [hM, ↓reduceIte]
      have hZ : Acorn.Poly.unitInterval.Contains Binary32.zero := by decide
      exact hZ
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
      numerical32 (traceCoeff mode lam pi mu) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hG.2.2 hC.2.2 hC.2.1 zero_le_one
  have hF := b32_mul_finite_of_abs_le _ _ hG.1 hC.1
    (by rw [abs_of_nonneg hP0]; linarith only [hP1])
  have hR := binary32_mul_roundNearestEven _ _ hG.1 hC.1 hF
  refine ⟨hF, Rat.cast_le (K := ℝ).mp ?_, Rat.cast_le (K := ℝ).mp ?_⟩
  · rw [Rat.cast_zero, hR, ← roundNearestEven_zero Format.binary32]
    exact roundNearestEven_mono Format.binary32 (by
      have h := q_le_to_r hP0; push_cast at h ⊢; exact h)
  · rw [hR, ← binary32_one_numerical,
      ← roundNearestEven_exact32 .one binary32_one_finite, binary32_one_numerical]
    exact roundNearestEven_mono Format.binary32 (by
      have h := q_le_to_r hP1; push_cast at h ⊢; exact h)

theorem b32IsZero_of_num_zero (x : Binary32) (hx : x.Finite) (h0 : numerical32 x = 0) :
    b32IsZero x = true := by
  have hKey : x.key = 0 := le_antisymm
    (by
      have h := (numerical32_order x .zero hx binary32_zero_finite).mp
        (by rw [h0, binary32_zero_numerical])
      have hz : Binary32.zero.key = 0 := by decide
      omega)
    (by
      have h := (numerical32_order .zero x binary32_zero_finite hx).mp
        (by rw [h0, binary32_zero_numerical])
      have hz : Binary32.zero.key = 0 := by decide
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

theorem controlLatentRange_bounds {x : Binary32} (hC : controlLatentRange.Contains x) :
    x.Finite ∧ |numerical32 x| ≤ 1 / 16 := by
  have hLoW : (⟨0xbd800000⟩ : Binary32).Finite ∧
      numerical32 ⟨0xbd800000⟩ = -(1 / 16 : ℚ) :=
    ⟨by decide, by
      change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = -(1 / 16 : ℚ); norm_num⟩
  have hHiW : (⟨0x3d800000⟩ : Binary32).Finite ∧ numerical32 ⟨0x3d800000⟩ = 1 / 16 :=
    ⟨by decide, by change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-27 : Int) = 1 / 16; norm_num⟩
  have h1 := (numerical32_order ⟨0xbd800000⟩ x hLoW.1 hC.1).mpr hC.2.1
  have h2 := (numerical32_order x ⟨0x3d800000⟩ hC.1 hHiW.1).mpr hC.2.2
  rw [hLoW.2] at h1; rw [hHiW.2] at h2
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
  ⟨fun j => ⟨(hZ.1 j).1, by rw [(hZ.1 j).2, abs_zero]; norm_num⟩, hZ.2⟩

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
          ⟨i.val, by unfold AgentConfig.controlDim; omega⟩).get ⟨16, by decide⟩ =
        (buildControlFeatures cfg zLatent).get
          ⟨16, by unfold AgentConfig.controlDim; omega⟩ := Vector.getElem_ofFn (by decide)
    rw [hGet]
    have hIdx : (⟨16, by unfold AgentConfig.controlDim; omega⟩ : Fin cfg.controlDim) =
        ⟨cfg.latentDim, by unfold AgentConfig.controlDim; omega⟩ := Fin.ext hDim.symm
    rw [hIdx]; exact buildControlFeatures_bias_one cfg zLatent

private theorem b32_mul_abs (x y : Binary32) (A B : ℚ) (hx : x.Finite) (hy : y.Finite)
    (hA : |numerical32 x| ≤ A) (hB : |numerical32 y| ≤ B) (hAB : A * B ≤ 2) :
    (x.mul y).Finite ∧ |numerical32 (x.mul y)| ≤ A * B + 1 / 1000000 := by
  have hANN := le_trans (abs_nonneg _) hA
  have hP : |numerical32 x * numerical32 y| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul hA hB (abs_nonneg _) hANN
  have hM := b32_mul_bound x y hx hy (le_trans hP (by linarith only [hAB]))
  have h1 := q_abs_le_of_sub hM.2 hP
  have h2 : |numerical32 x * numerical32 y| ≤ 2 := le_trans hP hAB
  exact ⟨hM.1, by linarith only [h1, h2]⟩

private theorem b32_add_abs (x y : Binary32) (A B : ℚ) (hx : x.Finite) (hy : y.Finite)
    (hA : |numerical32 x| ≤ A) (hB : |numerical32 y| ≤ B) (hAB : A + B ≤ 2) :
    (x.add y).Finite ∧ |numerical32 (x.add y)| ≤ A + B + 1 / 1000000 := by
  have hS : |numerical32 x + numerical32 y| ≤ A + B :=
    le_trans (abs_add_le _ _) (add_le_add hA hB)
  have hM := b32_add_bound x y hx hy (le_trans hS (by linarith only [hAB]))
  have h1 := q_abs_le_of_sub hM.2 hS
  have h2 : |numerical32 x + numerical32 y| ≤ 2 := le_trans hS hAB
  exact ⟨hM.1, by linarith only [h1, h2]⟩

theorem b32_sub_abs (x y : Binary32) (A B : ℚ) (hx : x.Finite) (hy : y.Finite)
    (hA : |numerical32 x| ≤ A) (hB : |numerical32 y| ≤ B) (hAB : A + B ≤ 2) :
    (x.sub y).Finite ∧ |numerical32 (x.sub y)| ≤ A + B + 1 / 1000000 := by
  have hS : |numerical32 x - numerical32 y| ≤ A + B := by
    have h1 := abs_sub (numerical32 x) (numerical32 y); linarith only [h1, hA, hB]
  have hM := b32_sub_bound x y hx hy (le_trans hS (by linarith only [hAB]))
  have h1 := q_abs_le_of_sub hM.2 hS
  have h2 : |numerical32 x - numerical32 y| ≤ 2 := le_trans hS hAB
  exact ⟨hM.1, by linarith only [h1, h2]⟩

private theorem b64_zero_finite : (Binary64.ofUInt64 0).Finite := by decide

private theorem b64_zero_num : numerical64 (Binary64.ofUInt64 0) = 0 := by decide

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
    have hAbs : |numerical64 init + numerical64 (f hd)| ≤ S + B hd :=
      le_trans (abs_add_le _ _) (add_le_add hIS hHd.2)
    have hAdd := binary64_add_finite_error init (f hd) hIF hHd.1
      (by linarith only [hAbs, hTot, hTlSumNN, hLenNN])
    have hStepB : |numerical64 (init.add (f hd))| ≤ S + B hd + 1 / 100000000000 := by
      have h1 := q_abs_le_of_sub hAdd.2 hAbs; linarith only [h1]
    have hRec := ih (fun x hx => hNN x (List.mem_cons_of_mem hd hx))
      (fun x hx => hF x (List.mem_cons_of_mem hd hx))
      (init.add (f hd)) (S + B hd + 1 / 100000000000) hAdd.1 hStepB
      (by linarith only [hTot])
    exact ⟨hRec.1, by linarith only [hRec.2]⟩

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
    have hAbs : |numerical64 init + numerical64 (f hd)| ≤ S + B hd := by
      rw [abs_of_nonneg (add_nonneg hI0 hHd.2.1)]; linarith only [hIS, hHd.2.2]
    have hAdd := binary64_add_finite_error init (f hd) hIF hHd.1
      (by linarith only [hAbs, hTot, hTlSumNN, hLenNN])
    have hNext0 : 0 ≤ numerical64 (init.add (f hd)) := by
      have hR := binary64_add_roundNearestEven init (f hd) hIF hHd.1 hAdd.1
      exact Rat.cast_le (K := ℝ).mp (by
        rw [Rat.cast_zero, hR, ← roundNearestEven_zero Format.binary64]
        exact roundNearestEven_mono Format.binary64 (by
          have h := q_le_to_r (add_nonneg hI0 hHd.2.1); push_cast at h ⊢; exact h))
    have hNextS : numerical64 (init.add (f hd)) ≤ S + B hd + 1 / 100000000000 := by
      have h1 := (abs_le.mp (q_abs_le_of_sub hAdd.2 hAbs)).2; linarith only [h1]
    exact ih (fun x hx => hNN x (List.mem_cons_of_mem hd hx))
      (fun x hx => hF x (List.mem_cons_of_mem hd hx))
      (init.add (f hd)) (S + B hd + 1 / 100000000000) hAdd.1 hNext0 hNextS
      (by linarith only [hTot])

private theorem finRange17_split_sum (Mlat Mbias : ℚ) :
    ((List.finRange 17).map (fun i : Fin 17 => if i.val < 16 then Mlat else Mbias)).sum =
      16 * Mlat + Mbias := by
  simp only [List.finRange, List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  norm_num; ring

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
      have h16 : i = ⟨16, by decide⟩ := Fin.ext (show i.val = 16 by omega)
      rw [h16]; exact hBias
  have hSum : ((List.finRange 17).map B).sum = 16 * Mlat + Mbias :=
    finRange17_split_sum Mlat Mbias
  have h64 := foldl_add64_bound (List.finRange 17) term B hBNN hBF
    (Binary64.ofUInt64 0) 0 b64_zero_finite (by rw [b64_zero_num, abs_zero])
    (by rw [hSum, List.length_finRange]; norm_num; linarith only [hTot])
  rw [hSum, List.length_finRange] at h64
  have hN := narrow_error_of_abs_le_64 _ h64.1
    (by norm_num at h64 ⊢; linarith only [h64.2, hTot])
  exact ⟨hN.1, by norm_num at h64; linarith only [q_abs_le_of_sub hN.2 h64.2]⟩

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
  have h64 := foldl_add64_nonneg (List.finRange 17) term B
    (fun i _ => by dsimp only [B]; split <;> assumption)
    (fun i _ => by
      dsimp only [B]
      by_cases hLt : i.val < 16
      · simp only [hLt, ↓reduceIte]; exact hLat ⟨i.val, hLt⟩
      · simp only [hLt, ↓reduceIte]
        have hIsLt := i.isLt
        have h16 : i = ⟨16, by decide⟩ := Fin.ext (show i.val = 16 by omega)
        rw [h16]; exact hBias)
    (Binary64.ofUInt64 0) 0 b64_zero_finite (by rw [b64_zero_num]) (by rw [b64_zero_num])
    (by rw [hSum, List.length_finRange]; norm_num; linarith only [hTot])
  have hR := narrow_roundNearestEven _ h64.1 hBnd.1
  exact Rat.cast_le (K := ℝ).mp (by
    rw [Rat.cast_zero, hR, ← roundNearestEven_zero Format.binary32]
    exact roundNearestEven_mono Format.binary32 (by
      have h := q_le_to_r h64.2; push_cast at h ⊢; exact h))

private theorem b32_saturate_bounds (x lo hi : Binary32)
    (hLoF : lo.Finite) (hHiF : hi.Finite) (hOrd : lo.key ≤ hi.key) :
    (x.saturate lo hi).Finite ∧
      numerical32 lo ≤ numerical32 (x.saturate lo hi) ∧
      numerical32 (x.saturate lo hi) ≤ numerical32 hi := by
  have hLe : numerical32 lo ≤ numerical32 hi := (numerical32_order lo hi hLoF hHiF).mpr hOrd
  rw [Binary32.saturate_eq_less]
  by_cases h1 : x.isNaN || x.less lo
  · simp only [h1, ↓reduceIte]; exact ⟨hLoF, le_refl _, hLe⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : hi.less x
    · simp only [h2, ↓reduceIte]; exact ⟨hHiF, hLe, le_refl _⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      have hNotNaN : x.isNaN = false := by cases hn : x.isNaN <;> simp_all
      have hNotLtLo : x.less lo = false := by cases hl : x.less lo <;> simp_all
      have hNotGtHi : hi.less x = false := by cases hg : hi.less x <;> simp_all
      have hFin : x.Finite := by
        by_contra hNF
        unfold Binary32.Finite at hNF
        have hGe : 0x7f800000 ≤ x.magnitude := Nat.le_of_not_lt hNF
        have hNaNF : x.magnitude ≤ 0x7f800000 := by
          unfold Binary32.isNaN at hNotNaN
          change decide (0x7f800000 < x.magnitude) = false at hNotNaN
          simp only [decide_eq_false_iff_not] at hNotNaN; omega
        have hInf : x.magnitude = 0x7f800000 := by omega
        unfold Binary32.less at hNotLtLo hNotGtHi
        have hLoNN := Binary32.finite_not_nan lo hLoF
        have hHiNN := Binary32.finite_not_nan hi hHiF
        rw [hNotNaN, hLoNN] at hNotLtLo
        rw [hNotNaN, hHiNN] at hNotGtHi
        simp only [Bool.not_false, Bool.true_and] at hNotLtLo hNotGtHi
        unfold Binary32.Finite Binary32.magnitude at hLoF hHiF hInf
        have hXPos : (x.bits &&& 0x7fffffff != 0) = true := by
          simp only [bne_iff_ne, ne_eq, ← UInt32.toNat_inj, UInt32.toNat_zero]; omega
        cases hxN : (x.bits &&& 0x80000000 != 0) with
        | true =>
          rw [hxN] at hNotLtLo; simp only [↓reduceIte] at hNotLtLo
          cases hLoN : (lo.bits &&& 0x80000000 != 0) with
          | true =>
            rw [hLoN] at hNotLtLo
            simp only [↓reduceIte, decide_eq_false_iff_not] at hNotLtLo
            exact hNotLtLo (UInt32.lt_iff_toNat_lt.mpr (by omega))
          | false =>
            rw [hLoN, hXPos] at hNotLtLo; simp at hNotLtLo
        | false =>
          rw [hxN] at hNotGtHi
          cases hHiN : (hi.bits &&& 0x80000000 != 0) with
          | true =>
            rw [hHiN, hXPos] at hNotGtHi; simp at hNotGtHi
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

theorem firstLoopSlot_weight_only_bound (delta vDelta decay : Binary32) (W Z D V : ℚ)
    (hDF : delta.Finite) (hDB : |numerical32 delta| ≤ D) (hDLe : D ≤ 40)
    (hVF : vDelta.Finite) (hVB : |numerical32 vDelta| ≤ V) (hVLe : V ≤ 1)
    (sl : Slot defaultControlConfig)
    (hW : |numerical32 sl.weight.value| ≤ W) (hWLe : W ≤ 1)
    (hZ : |numerical32 sl.z.value| ≤ Z) (hZD : |numerical32 sl.zDelta.value| ≤ Z)
    (hZLe : Z ≤ 1 / 100) :
    |numerical32 (firstLoopSlot defaultControlConfig delta vDelta decay .one sl).weight.value| ≤
      W + (D + V) * Z + 1 / 50000 := by
  have hDNN := le_trans (abs_nonneg _) hDB
  have hVNN := le_trans (abs_nonneg _) hVB
  have hZNN := le_trans (abs_nonneg _) hZ
  unfold firstLoopSlot
  have hMag : (Binary32.one).magnitudeEq 0 = false := by decide
  have hUnit : b32NumericallyEqual .one .one = true := by decide
  simp only [hMag, hUnit, Bool.false_eq_true, ↓reduceIte]
  have hDZ := b32_mul_abs delta sl.z.value D Z hDF sl.z.legal.1 hDB hZ
    (by nlinarith only [hDNN, hDLe, hZNN, hZLe])
  have hZV := b32_mul_abs sl.zDelta.value vDelta Z V sl.zDelta.legal.1 hVF hZD hVB
    (by nlinarith only [hVNN, hVLe, hZNN, hZLe])
  have hDw := b32_sub_abs _ _ (D * Z + 1 / 1000000) (Z * V + 1 / 1000000) hDZ.1 hZV.1 hDZ.2 hZV.2
    (by nlinarith only [hDNN, hDLe, hVNN, hVLe, hZNN, hZLe])
  have hRawW := b32_add_abs sl.weight.value _ W ((D + V) * Z + 3 / 1000000) sl.weight.legal.1
    hDw.1 hW (by linarith only [hDw.2])
    (by nlinarith only [hWLe, hDNN, hDLe, hVNN, hVLe, hZNN, hZLe])
  rw [projSym_id defaultControlConfig.weightBound _ hRawW.1 (by
    rw [weight100_upper]; nlinarith only [hRawW.2, hWLe, hDNN, hDLe, hVNN, hVLe, hZNN, hZLe])]
  linarith only [hRawW.2]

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
  have hHNN := le_trans (abs_nonneg _) hH
  have hPNN := le_trans (abs_nonneg _) hP
  unfold firstLoopSlot
  have hMag : (Binary32.one).magnitudeEq 0 = false := by decide
  have hUnit : b32NumericallyEqual .one .one = true := by decide
  simp only [hMag, hUnit, Bool.false_eq_true, ↓reduceIte]
  have hDZ := b32_mul_abs delta sl.z.value D Z hDF sl.z.legal.1 hDB hZ
    (by nlinarith only [hDNN, hDLe, hZNN, hZLe])
  have hZV := b32_mul_abs sl.zDelta.value vDelta Z V sl.zDelta.legal.1 hVF hZD hVB
    (by nlinarith only [hVNN, hVLe, hZNN, hZLe])
  have hDw := b32_sub_abs _ _ (D * Z + 1 / 1000000) (Z * V + 1 / 1000000) hDZ.1 hZV.1 hDZ.2 hZV.2
    (by nlinarith only [hDNN, hDLe, hVNN, hVLe, hZNN, hZLe])
  have hRawW := b32_add_abs sl.weight.value _ W ((D + V) * Z + 3 / 1000000) sl.weight.legal.1
    hDw.1 hW (by linarith only [hDw.2])
    (by nlinarith only [hWLe, hDNN, hDLe, hVNN, hVLe, hZNN, hZLe])
  have hNW := projSym_id defaultControlConfig.weightBound _ hRawW.1 (by
    rw [weight100_upper]; nlinarith only [hRawW.2, hWLe, hDNN, hDLe, hVNN, hVLe, hZNN, hZLe])
  have hNotClip : (!(b32NumericallyEqual
      (Bounded32.projectSymmetric defaultControlConfig.weightBound
        (sl.weight.value.add ((delta.mul sl.z.value).sub (sl.zDelta.value.mul vDelta)))).value
      (sl.weight.value.add ((delta.mul sl.z.value).sub (sl.zDelta.value.mul vDelta))))) =
      false := by
    rw [hNW]; unfold b32NumericallyEqual; rw [Binary32.finite_not_nan _ hRawW.1]; simp
  simp only [hNotClip, Bool.false_eq_true, ↓reduceIte]
  have hAlphaF : sl.alpha.Finite := by
    rw [sl.alphaEq]
    have hBL : -(87 / 8 : ℚ) ≤ numerical32 sl.beta.value := by
      nlinarith only [hBLo, hBetaShift.1, hBetaInWide.1, hDNN, hVNN, hPNN]
    have hBH : numerical32 sl.beta.value ≤ -(73 / 8 : ℚ) := by
      nlinarith only [hBHi, hBetaShift.2, hBetaInWide.2, hDNN, hVNN, hPNN]
    exact (beta_wide_alpha_bounds sl.beta.value sl.beta.legal.1 hBL hBH).1
  have hPosAl : Binary32.zero.less sl.alpha = true := by
    rw [numerical32_less .zero sl.alpha binary32_zero_finite hAlphaF, binary32_zero_numerical,
      decide_eq_true_iff]
    linarith only [hALo, hALoPos]
  have hSrB : (defaultControlConfig.metaStep.value.div sl.alpha).Finite ∧
      |numerical32 (defaultControlConfig.metaStep.value.div sl.alpha)| ≤ 75 := by
    have hM := defaultMetaStep_bounds
    have hAlPos : 0 < numerical32 sl.alpha := by linarith only [hALo, hALoPos]
    have hQ : |numerical32 defaultControlConfig.metaStep.value / numerical32 sl.alpha| ≤ 73 := by
      rw [abs_div, abs_of_pos hM.2.1, abs_of_pos hAlPos, div_le_iff₀ hAlPos]
      nlinarith only [hM.2.2, hALo, hALoPos]
    have hD := b32_div_finite_error_128 _ _ hM.1 hAlphaF (ne_of_gt hAlPos)
      (le_trans hQ (by norm_num))
    exact ⟨hD.1, by linarith only [q_abs_le_of_sub hD.2 hQ]⟩
  have hMetaDiff : |numerical32 delta - numerical32 vDelta| ≤ D + V := by
    have h1 := abs_sub (numerical32 delta) (numerical32 vDelta); linarith only [h1, hDB, hVB]
  have hMeta := b32_sub_bound delta vDelta hDF hVF
    (le_trans hMetaDiff (by linarith only [hDLe, hVLe]))
  have hMetaB : |numerical32 (delta.sub vDelta)| ≤ D + V + 1 / 1000 := by
    have h1 := q_abs_le_of_sub hMeta.2 hMetaDiff
    have h2 : |numerical32 delta - numerical32 vDelta| ≤ 41 := by
      linarith only [hMetaDiff, hDLe, hVLe]
    have h150 : (1 : ℚ) / 2 ^ 150 ≤ 1 / 1000000 := by norm_num
    linarith only [h1, h2, h150]
  let sr := if Binary32.zero.less sl.alpha then defaultControlConfig.metaStep.value.div sl.alpha
    else .zero
  have hSrEq : sr = defaultControlConfig.metaStep.value.div sl.alpha := by
    dsimp only [sr]; rw [hPosAl]; rfl
  have hSrMulP : |numerical32 sr * numerical32 (delta.sub vDelta)| ≤ 75 * (D + V + 1 / 1000) := by
    rw [hSrEq, abs_mul]; exact mul_le_mul hSrB.2 hMetaB (abs_nonneg _) (by norm_num)
  have hSrMulF : (sr.mul (delta.sub vDelta)).Finite :=
    b32_mul_finite_of_abs_le_4096 _ _ (hSrEq ▸ hSrB.1) hMeta.1
      (le_trans hSrMulP (by nlinarith only [hDLe, hVLe]))
  have hSrMulB : |numerical32 (sr.mul (delta.sub vDelta))| ≤ 76 * (D + V + 1 / 1000) := by
    have hE := binary32_mul_relative _ _ (hSrEq ▸ hSrB.1) hMeta.1 hSrMulF
    have h1 := q_abs_le_of_sub hE hSrMulP
    have h150 : (1 : ℚ) / 2 ^ 150 ≤ 1 / 1000000 := by norm_num
    have hDiv : |numerical32 sr * numerical32 (delta.sub vDelta)| / 16777216 ≤
        75 * (D + V + 1 / 1000) / 16777216 :=
      div_le_div_of_nonneg_right hSrMulP (by norm_num)
    linarith only [h1, hDiv, hDNN, hVNN, h150]
  have hBetaStepP : |numerical32 (sr.mul (delta.sub vDelta)) * numerical32 sl.p.value| ≤
      76 * (D + V + 1 / 1000) * P := by
    rw [abs_mul]; exact mul_le_mul hSrMulB hP (abs_nonneg _) (by nlinarith only [hDNN, hVNN])
  have hBetaStepM := b32_mul_finite_of_abs_le_4096 _ sl.p.value hSrMulF sl.p.legal.1
    (le_trans hBetaStepP (by nlinarith only [hDLe, hVLe, hPLe, hDNN, hVNN, hPNN]))
  let betaTerm := (sr.mul (delta.sub vDelta)).mul sl.p.value
  have hBetaStepB : |numerical32 betaTerm| ≤ 79 * (D + V + 1 / 1000) * P + 1 / 200000 := by
    have hE := binary32_mul_relative _ sl.p.value hSrMulF sl.p.legal.1 hBetaStepM
    have h1 := q_abs_le_of_sub hE hBetaStepP
    have hPos : 0 ≤ (D + V + 1 / 1000) * P := mul_nonneg (by linarith only [hDNN, hVNN]) hPNN
    have h150 : (1 : ℚ) / 2 ^ 150 ≤ 1 / 1000000 := by norm_num
    have hTerm : |numerical32 (sr.mul (delta.sub vDelta)) * numerical32 sl.p.value| / 16777216 ≤
        3 * (D + V + 1 / 1000) * P + 1 / 400000 := by
      have h2 : |numerical32 (sr.mul (delta.sub vDelta)) * numerical32 sl.p.value| / 16777216 ≤
          76 * (D + V + 1 / 1000) * P / 16777216 :=
        div_le_div_of_nonneg_right hBetaStepP (by norm_num)
      linarith only [h2, hPos]
    linarith only [h1, hTerm, h150]
  have hSteppedAdd : |numerical32 sl.beta.value + numerical32 betaTerm| ≤ 64 := by
    have h1 := abs_add_le (numerical32 sl.beta.value) (numerical32 betaTerm)
    have hSLB : |numerical32 sl.beta.value| ≤ 12 := by
      have hBL : -(87 / 8 : ℚ) ≤ numerical32 sl.beta.value := by
        nlinarith only [hBLo, hBetaShift.1, hBetaInWide.1, hDNN, hVNN, hPNN]
      have hBH : numerical32 sl.beta.value ≤ -(73 / 8 : ℚ) := by
        nlinarith only [hBHi, hBetaShift.2, hBetaInWide.2, hDNN, hVNN, hPNN]
      exact abs_le.mpr ⟨by linarith only [hBL], by linarith only [hBH]⟩
    have hBT : |numerical32 betaTerm| ≤ 20 := by
      have hPos : 0 ≤ (D + V + 1 / 1000) * P := mul_nonneg (by linarith only [hDNN, hVNN]) hPNN
      linarith only [hBetaStepB, hBLo, hBHi, hBetaShift.1, hBetaShift.2,
        hBetaInWide.1, hBetaInWide.2, hPos]
    linarith only [h1, hSLB, hBT]
  have hStepped := b32_add_bound sl.beta.value betaTerm sl.beta.legal.1 hBetaStepM hSteppedAdd
  have hSteppedErr : |numerical32 (sl.beta.value.add betaTerm) -
      (numerical32 sl.beta.value + numerical32 betaTerm)| ≤ 1 / 200000 := by
    have h150 : (1 : ℚ) / 2 ^ 150 ≤ 1 / 1000000 := by norm_num
    have hDiv : |numerical32 sl.beta.value + numerical32 betaTerm| / 16777216 ≤ 64 / 16777216 :=
      div_le_div_of_nonneg_right hSteppedAdd (by norm_num)
    linarith only [hStepped.2, hDiv, h150]
  have hSteppedLo : βLo' ≤ numerical32 (sl.beta.value.add betaTerm) := by
    have h1 := (abs_le.mp hSteppedErr).1; have h2 := (abs_le.mp hBetaStepB).1
    have hPos : 0 ≤ (D + V + 1 / 1000) * P := mul_nonneg (by linarith only [hDNN, hVNN]) hPNN
    linarith only [h1, h2, hBLo, hBetaShift.1, hPos]
  have hSteppedHi : numerical32 (sl.beta.value.add betaTerm) ≤ βHi' := by
    have h1 := (abs_le.mp hSteppedErr).2; have h2 := (abs_le.mp hBetaStepB).2
    have hPos : 0 ≤ (D + V + 1 / 1000) * P := mul_nonneg (by linarith only [hDNN, hVNN]) hPNN
    linarith only [h1, h2, hBHi, hBetaShift.2, hPos]
  have hNextBVal : (Bounded32.project defaultControlConfig.betaRange
      (sl.beta.value.add betaTerm)).value = sl.beta.value.add betaTerm :=
    defaultControlConfig.betaRange.saturate_identity _
      (defaultBetaRange_contains_wide _ hStepped.1
        (le_trans hBetaInWide.1 hSteppedLo) (le_trans hSteppedHi hBetaInWide.2))
  have hNextABnds : ALo' ≤ numerical32 (alphaAfter sl.beta sl.alpha
      (Bounded32.project defaultControlConfig.betaRange (sl.beta.value.add betaTerm))) ∧
      numerical32 (alphaAfter sl.beta sl.alpha
        (Bounded32.project defaultControlConfig.betaRange
          (sl.beta.value.add betaTerm))) ≤ AHi' := by
    rw [alphaAfter_eq sl.beta sl.alpha _ sl.alphaEq, hNextBVal]
    exact hNextAlpha _ hStepped.1 hSteppedLo hSteppedHi
  have hDZB := b32_mul_abs delta sl.zBar.value D Z hDF sl.zBar.legal.1 hDB hZB
    (by nlinarith only [hDNN, hDLe, hZNN, hZLe])
  have hHTAdd := b32_add_abs sl.hTemp.value _ H (D * Z + 1 / 1000000) sl.hTemp.legal.1 hDZB.1
    hHT hDZB.2 (by nlinarith only [hHLe, hDNN, hDLe, hZNN, hZLe])
  have hNH := b32_sub_abs _ _ (H + D * Z + 2 / 1000000) (Z * V + 1 / 1000000) hHTAdd.1 hZV.1
    (by linarith only [hHTAdd.2]) hZV.2
    (by nlinarith only [hHLe, hDNN, hDLe, hVNN, hVLe, hZNN, hZLe])
  have hDecB : |numerical32 decay| ≤ 1 := by rw [abs_of_nonneg hDec0]; exact hDec1
  have hNZ := b32_mul_abs sl.z.value decay Z 1 sl.z.legal.1 hDecF hZ hDecB (by linarith only [hZLe])
  have hNZB := b32_mul_abs sl.zBar.value decay Z 1 sl.zBar.legal.1 hDecF hZB hDecB
    (by linarith only [hZLe])
  have hNP := b32_mul_abs sl.p.value decay P 1 sl.p.legal.1 hDecF hP hDecB (by linarith only [hPLe])
  refine ⟨by rw [hNW]; linarith only [hRawW.2],
    by rw [projSym_id _ _ hNZ.1 (by rw [trace1024_upper]; linarith only [hNZ.2, hZLe])]
       linarith only [hNZ.2],
    by rw [binary32_zero_numerical, abs_zero]; linarith only [hZNN],
    by rw [projSym_id _ _ hNZB.1 (by rw [trace1024_upper]; linarith only [hNZB.2, hZLe])]
       linarith only [hNZB.2],
    by rw [projSym_id _ _ hNH.1 (by
         rw [trace1024_upper]
         nlinarith only [hNH.2, hHLe, hDNN, hDLe, hVNN, hVLe, hZNN, hZLe])]
       linarith only [hNH.2],
    by rw [projSym_id _ _ sl.h.legal.1 (by rw [trace1024_upper]; linarith only [hH, hHLe])]
       have : 0 ≤ (D + V) * Z := mul_nonneg (by linarith only [hDNN, hVNN]) hZNN
       linarith only [hH, this],
    by rw [projSym_id _ _ hNH.1 (by
         rw [trace1024_upper]
         nlinarith only [hNH.2, hHLe, hDNN, hDLe, hVNN, hVLe, hZNN, hZLe])]
       linarith only [hNH.2],
    by rw [projSym_id _ _ hNP.1 (by rw [trace1024_upper]; linarith only [hNP.2, hPLe])]
       linarith only [hNP.2],
    by rw [projSym_id _ _ hDw.1 (by
         rw [trace1024_upper]
         nlinarith only [hDw.2, hDNN, hDLe, hVNN, hVLe, hZNN, hZLe])]
       linarith only [hDw.2, hWNN],
    by rw [hNextBVal]; exact hSteppedLo,
    by rw [hNextBVal]; exact hSteppedHi,
    hNextABnds.1, hNextABnds.2⟩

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
  have hAPLe : AHi * Phi ≤ 1 / 5000 := by nlinarith only [hAHiLe, hPhiLe, hAHiNN, hPhiNN]
  have hZPNN : 0 ≤ Z * Phi := mul_nonneg hZNN hPhiNN
  have hZPLe : Z * Phi ≤ 1 / 500 := by nlinarith only [hZLe, hPhiLe, hZNN, hPhiNN]
  have hHPNN : 0 ≤ H * Phi := mul_nonneg hHNN hPhiNN
  have hHPLe : H * Phi ≤ 1 / 2 := by nlinarith only [hHLe, hPhiLe, hHNN, hPhiNN]
  unfold secondLoopSlot
  by_cases hSkip : (b32IsZero phi || !decide phi.Finite) = true
  · simp only [hSkip, ↓reduceIte]
    have hHZ : 0 ≤ H * (Z + 3 * AHi) * Phi :=
      mul_nonneg (mul_nonneg hHNN (by linarith only [hZNN, hAHiNN])) hPhiNN
    refine ⟨hW, by linarith only [hZ, hAPNN], by linarith only [hZD, hAPNN],
      by linarith only [hZB, hAPNN], by linarith only [hH, hHZ],
      by linarith only [hHO, hHZ], by linarith only [hHT, hHZ],
      by linarith only [hP, hHPNN], hDW, hBLo, hBHi, hALo, hAHi⟩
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
            linarith only [hAHi, hAHiLe])
      have hR := binary32_mul_roundNearestEven .one sl.alpha binary32_one_finite hAlphaF hF
      rw [binary32_one_numerical, Rat.cast_one, one_mul, roundNearestEven_exact32 _ hAlphaF] at hR
      have hEq : numerical32 (Binary32.one.mul sl.alpha) = numerical32 sl.alpha :=
        Rat.cast_inj.mp hR
      exact ⟨hF, by rw [hEq, abs_of_nonneg (le_trans hALoNN hALo)]; exact hAHi⟩
    let zd := (Binary32.one.mul sl.alpha).mul phi
    have hZd := b32_mul_abs (Binary32.one.mul sl.alpha) phi AHi Phi hOneAl.1 hPhiF hOneAl.2 hPhiB
      (by linarith only [hAPLe])
    have hZdOST := b32_mul_abs zd oneSubT (AHi * Phi + 1 / 1000000) (101 / 100) hZd.1 hOSTF
      hZd.2 hOSTB (by linarith only [hAPLe])
    have hNZ := b32_add_abs sl.z.value (zd.mul oneSubT) Z
      ((AHi * Phi + 1 / 1000000) * (101 / 100) + 1 / 1000000) sl.z.legal.1 hZdOST.1 hZ hZdOST.2
      (by linarith only [hZLe, hAPLe])
    have hHPhi := b32_mul_abs sl.h.value phi H Phi sl.h.legal.1 hPhiF hH hPhiB
      (by linarith only [hHPLe])
    have hNP := b32_add_abs sl.p.value (sl.h.value.mul phi) P (H * Phi + 1 / 1000000)
      sl.p.legal.1 hHPhi.1 hP hHPhi.2 (by linarith only [hPLe, hHPLe])
    have hZBPhi := b32_mul_abs sl.zBar.value phi Z Phi sl.zBar.legal.1 hPhiF hZB hPhiB
      (by linarith only [hZPLe])
    have hSubZB := b32_sub_abs oneSubT (sl.zBar.value.mul phi) (101 / 100) (Z * Phi + 1 / 1000000)
      hOSTF hZBPhi.1 hOSTB hZBPhi.2 (by linarith only [hZPLe])
    have hZdSub := b32_mul_abs zd (oneSubT.sub (sl.zBar.value.mul phi)) (AHi * Phi + 1 / 1000000)
      (101 / 100 + (Z * Phi + 1 / 1000000) + 1 / 1000000) hZd.1 hSubZB.1 hZd.2 hSubZB.2
      (by nlinarith only [hAPLe, hZPLe, hAPNN, hZPNN])
    have hNZB := b32_add_abs sl.zBar.value _ Z
      ((AHi * Phi + 1 / 1000000) * (101 / 100 + (Z * Phi + 1 / 1000000) + 1 / 1000000) +
        1 / 1000000) sl.zBar.legal.1 hZdSub.1 hZB hZdSub.2
      (by nlinarith only [hZLe, hAPLe, hZPLe, hAPNN, hZPNN])
    let nextZ := sl.z.value.add (zd.mul oneSubT)
    have hZdPhi := b32_mul_abs zd phi (AHi * Phi + 1 / 1000000) Phi hZd.1 hPhiF hZd.2 hPhiB
      (by nlinarith only [hAPLe, hPhiLe, hAPNN, hPhiNN])
    have hZmZd := b32_sub_abs nextZ zd (Z + (101 / 100) * AHi * Phi + 5 / 1000000)
      (AHi * Phi + 1 / 1000000) hNZ.1 hZd.1 (by linarith only [hNZ.2, hAPNN]) hZd.2
      (by linarith only [hZLe, hAPLe])
    have hZmZdPhi := b32_mul_abs (nextZ.sub zd) phi (Z + 201 / 100 * AHi * Phi + 7 / 1000000) Phi
      hZmZd.1 hPhiF (by linarith only [hZmZd.2]) hPhiB
      (by nlinarith only [hZLe, hAPLe, hPhiLe, hZNN, hAPNN, hPhiNN])
    have hZmZdPhiB : |numerical32 ((nextZ.sub zd).mul phi)| ≤
        (Z + 201 / 100 * AHi) * Phi + 8 / 1000000 := by
      have hPhiSq : Phi * Phi ≤ Phi := by nlinarith only [hPhiNN, hPhiLe]
      have hProd : AHi * Phi * Phi ≤ AHi * Phi := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hPhiSq hAHiNN
      linarith only [hZmZdPhi.2, hProd, hPhiLe]
    have hT1 := b32_mul_abs sl.hOld.value _ H ((Z + 201 / 100 * AHi) * Phi + 8 / 1000000)
      sl.hOld.legal.1 hZmZdPhi.1 hHO hZmZdPhiB
      (by nlinarith only [hHLe, hZPLe, hAPLe, hHNN, hZPNN, hAPNN])
    have hS1 := b32_sub_abs sl.h.value _ H
      (H * ((Z + 201 / 100 * AHi) * Phi + 8 / 1000000) + 1 / 1000000)
      sl.h.legal.1 hT1.1 hH hT1.2
      (by nlinarith only [hHLe, hZPLe, hAPLe, hHNN, hZPNN, hAPNN])
    have hZdPhiB : |numerical32 (zd.mul phi)| ≤ AHi * Phi + 2 / 1000000 := by
      have hPhiSq : Phi * Phi ≤ Phi := by nlinarith only [hPhiNN, hPhiLe]
      have hProd : AHi * Phi * Phi ≤ AHi * Phi := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hPhiSq hAHiNN
      linarith only [hZdPhi.2, hProd, hPhiLe]
    have hT2 := b32_mul_abs sl.h.value (zd.mul phi) H (AHi * Phi + 2 / 1000000) sl.h.legal.1
      hZdPhi.1 hH hZdPhiB (by nlinarith only [hHLe, hAPLe, hHNN, hAPNN])
    have hS2 := b32_sub_abs _ _
      (H + (H * ((Z + 201 / 100 * AHi) * Phi + 8 / 1000000) + 1 / 1000000) + 1 / 1000000)
      (H * (AHi * Phi + 2 / 1000000) + 1 / 1000000)
      hS1.1 hT2.1 hS1.2 hT2.2
      (by nlinarith only [hHLe, hZPLe, hAPLe, hHNN, hZPNN, hAPNN])
    have hAlphaId : alphaAfter sl.beta sl.alpha sl.beta = sl.alpha := by
      unfold alphaAfter; simp
    have hHZ : 0 ≤ H * (Z + 3 * AHi) * Phi :=
      mul_nonneg (mul_nonneg hHNN (by linarith only [hZNN, hAHiNN])) hPhiNN
    refine ⟨hW,
      by rw [projSym_id _ _ hNZ.1 (by rw [trace1024_upper]; linarith only [hNZ.2, hZLe, hAPLe])]
         linarith only [hNZ.2, hAPNN],
      by rw [projSym_id _ _ hZd.1 (by rw [trace1024_upper]; linarith only [hZd.2, hAPLe])]
         linarith only [hZd.2, hZNN, hAPNN],
      by rw [projSym_id _ _ hNZB.1 (by
           rw [trace1024_upper]; nlinarith only [hNZB.2, hZLe, hAPLe, hZPLe, hAPNN, hZPNN])]
         nlinarith only [hNZB.2, hZLe, hAPLe, hZPLe, hAPNN, hZPNN],
      by rw [projSym_id _ _ sl.h.legal.1 (by rw [trace1024_upper]; linarith only [hH, hHLe])]
         linarith only [hH, hHZ],
      by linarith only [hHO, hHZ],
      by rw [projSym_id _ _ hS2.1 (by
           rw [trace1024_upper]; nlinarith only [hS2.2, hHLe, hZPLe, hAPLe, hHNN, hZPNN, hAPNN])]
         have hHAP : 0 ≤ H * (AHi * Phi) := mul_nonneg hHNN hAPNN
         have hEq : H * ((Z + 201 / 100 * AHi) * Phi + 8 / 1000000) +
             H * (AHi * Phi + 2 / 1000000) =
             H * (Z + 3 * AHi) * Phi + 1 / 100 * (H * (AHi * Phi)) + 10 / 1000000 * H := by ring
         have hSmall : 1 / 100 * (H * (AHi * Phi)) ≤ 1 / 1000000 := by
           nlinarith only [hHLe, hAPLe, hHNN, hAPNN]
         linarith only [hS2.2, hEq, hSmall, hHLe],
      by rw [projSym_id _ _ hNP.1 (by rw [trace1024_upper]; linarith only [hNP.2, hPLe, hHPLe])]
         linarith only [hNP.2],
      hDW, hBLo, hBHi,
      by change ALo ≤ numerical32 (alphaAfter sl.beta sl.alpha sl.beta)
         rw [hAlphaId]; exact hALo,
      by change numerical32 (alphaAfter sl.beta sl.alpha sl.beta) ≤ AHi
         rw [hAlphaId]; exact hAHi⟩

end AcornVerif.V2.AgentV2PerceivingFrame2SarsaSlots
