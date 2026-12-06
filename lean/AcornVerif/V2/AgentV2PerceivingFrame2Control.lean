module

public import AcornVerif.V2.AgentV2Frame2
public import AcornVerif.V2.AgentV2SensitivityColdCtrl
public import AcornVerif.V2.AgentV2PerceivingFrame2Dyn

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Control

open Acorn Acorn.Poly Acorn.Wire
open Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.Agent
open AcornVerif.NonInterference
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentDivision AcornVerif.CurrentOperations AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2Frame2
open AcornVerif.V2.AgentV2SensitivityFloat AcornVerif.V2.AgentV2SensitivityColdCtrl
open AcornVerif.V2.AgentV2PerceivingFrame2Dyn
open Float.Model (Format UnpackedFloat)

def singletonMask {maxActions : Word.Count} (a : Fin maxActions.word.toNat) :
    ActionMask maxActions where
  allowed := Vector.ofFn fun b : Fin maxActions.word.toNat => b.val == a.val
  nonempty := ⟨a, by simp⟩

theorem singletonMask_allowed {maxActions : Word.Count}
    (a b : Fin maxActions.word.toNat) :
    (singletonMask a).allowed.get b = (b.val == a.val) := by
  unfold singletonMask; exact Vector.getElem_ofFn b.isLt

theorem permuteActionMask_singletonMask {maxActions : Word.Count}
    (π : ActionPerm maxActions.word.toNat) (a : Fin maxActions.word.toNat) :
    permuteActionMask π (singletonMask a) = singletonMask (π.toFun a) := by
  have hAl : (permuteActionMask π (singletonMask a)).allowed =
      (singletonMask (π.toFun a)).allowed := by
    apply Vector.ext
    intro i hi
    simp only [permuteActionMask, singletonMask, Vector.getElem_ofFn]
    change (Vector.ofFn fun b : Fin maxActions.word.toNat => b.val == a.val)[
      (π.invFun ⟨i, hi⟩).val]'(π.invFun ⟨i, hi⟩).isLt = (i == (π.toFun a).val)
    rw [Vector.getElem_ofFn]
    by_cases hE : (π.invFun ⟨i, hi⟩).val = a.val
    · have hFin : π.invFun ⟨i, hi⟩ = a := Fin.ext hE
      have hTo : (⟨i, hi⟩ : Fin maxActions.word.toNat) = π.toFun a := by
        rw [← hFin, π.right_inv]
      have hVal : i = (π.toFun a).val := congrArg Fin.val hTo
      rw [hE, hVal]; simp only [beq_self_eq_true]
    · have hNe : i ≠ (π.toFun a).val := by
        intro hVal
        have hTo : (⟨i, hi⟩ : Fin maxActions.word.toNat) = π.toFun a := Fin.ext hVal
        have hInv : π.invFun ⟨i, hi⟩ = a := by rw [hTo, π.left_inv]
        exact hE (congrArg Fin.val hInv)
      simp only [beq_eq_false_iff_ne.mpr hE, beq_eq_false_iff_ne.mpr hNe]
  cases h1 : permuteActionMask π (singletonMask a) with
  | mk al1 ne1 =>
    cases h2 : singletonMask (π.toFun a) with
    | mk al2 ne2 =>
      rw [h1, h2] at hAl; dsimp only at hAl; subst hAl; rfl

theorem legalActions_singleton {maxActions : Word.Count} (a : Fin maxActions.word.toNat) :
    Acorn.RealSwiftTd.legalActions (singletonMask a) = [a] := by
  rw [Acorn.RealSwiftTd.legalActions_def]
  have hFilt : ∀ (xs : List (Fin maxActions.word.toNat)),
      xs.Nodup → (a ∈ xs → xs.filter (fun b => b.val == a.val) = [a]) ∧
      (a ∉ xs → xs.filter (fun b => b.val == a.val) = []) := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨(fun h => nomatch h), (fun _ => rfl)⟩
    | cons hd tl ih =>
      intro hNd
      obtain ⟨hNotIn, hTlNd⟩ := List.nodup_cons.mp hNd
      have hSub := ih hTlNd
      constructor
      · intro hMem
        rcases List.mem_cons.mp hMem with rfl | hInTl
        · simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, hSub.2 hNotIn]
        · have hNe : hd.val ≠ a.val := fun h => hNotIn (Fin.ext h ▸ hInTl)
          simp only [List.filter_cons, beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true,
            ↓reduceIte, hSub.1 hInTl]
      · intro hNotMem
        have hNe : hd.val ≠ a.val := fun h =>
          hNotMem (Fin.ext h ▸ List.mem_cons_self)
        have hNotTl : a ∉ tl := fun h => hNotMem (List.mem_cons_of_mem hd h)
        simp only [List.filter_cons, beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true,
          ↓reduceIte, hSub.2 hNotTl]
  have hEqFun : (fun b : Fin maxActions.word.toNat => (singletonMask a).allowed[b]) =
      (fun b : Fin maxActions.word.toNat => b.val == a.val) := by
    funext b; exact singletonMask_allowed a b
  rw [hEqFun]
  exact (hFilt (List.finRange maxActions.word.toNat) (List.nodup_finRange _)).1
    (List.mem_finRange a)

private theorem maskedCandidates_singleton {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat) (a : Fin maxActions.word.toNat) :
    (Acorn.RealSwiftTd.maskedCandidatesCosted values [a]).val = [a] := by
  unfold Acorn.RealSwiftTd.maskedCandidatesCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.filter_val,
    List.filter_cons, List.filter_nil]
  split <;> rfl

private theorem foldl_pad_fst {α β γ : Type} (f : β → β) (xs : List γ) (p : α × β) :
    (xs.foldl (fun acc _ => (acc.1, f acc.2)) p).1 = p.1 := by
  induction xs generalizing p with
  | nil => rfl
  | cons _ rest ih => exact ih (p.1, f p.2)

theorem selectMaskedAction_singleton {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat) (a : Fin maxActions.word.toNat)
    (behaviorEps targetEps : Bounded32 Acorn.Poly.unitInterval) (rng : Rng.Xoshiro256) :
    (Acorn.RealSwiftTd.selectMaskedAction values (singletonMask a)
      behaviorEps targetEps rng).1.action = a ∧
    (Acorn.RealSwiftTd.selectMaskedAction values (singletonMask a) behaviorEps targetEps
      rng).1.behaviorProb = Acorn.RealSwiftTd.maskedActionProb behaviorEps 1 1 true true := by
  unfold Acorn.RealSwiftTd.selectMaskedAction Acorn.RealSwiftTd.selectMaskedActionCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.length_val,
    CostedWith.range_val, CostedWith.foldl_val]
  have hLeg : (Acorn.RealSwiftTd.legalActionsCosted (singletonMask a)).val = [a] :=
    legalActions_singleton a
  rw [hLeg, maskedCandidates_singleton values a]
  have hPool : (if (rng.nextF64.1.less (Conversion.widen behaviorEps.value)) = true then [a]
      else [a]) = [a] := by split <;> rfl
  rw [hPool]
  have hRes : (Acorn.RealSwiftTd.reservoirCosted [a] 0
      (Acorn.RealSwiftTd.firstOfLegal [a]) rng.nextF64.2).val.1 = a := by
    have hSup := Acorn.RealSwiftTd.reservoir_support [a] 0 a rng.nextF64.2
    rcases hSup with h1 | h2
    · exact h1
    · exact List.mem_singleton.mp h2
  have hPad : ((List.range (maxActions.word.toNat - [a].length)).foldl
      (fun drawn _ => (drawn.1, (drawn.2.nextBelow maxActions).2))
      (Acorn.RealSwiftTd.reservoirCosted [a] 0 (Acorn.RealSwiftTd.firstOfLegal [a])
        rng.nextF64.2).val).1 = a := by
    rw [foldl_pad_fst (fun r : Rng.Xoshiro256 => (r.nextBelow maxActions).2)]
    exact hRes
  rw [hPad]
  refine ⟨rfl, ?_⟩
  simp only [List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil,
    Bool.false_or, beq_self_eq_true]

theorem sarsaTargetProbRaw_singleton {maxActions : Word.Count}
    (sarsaVals : Vector Binary32 maxActions.word.toNat) (a : Fin maxActions.word.toNat)
    (targetEps : Bounded32 Acorn.Poly.unitInterval) :
    (sarsaTargetProbRawCosted sarsaVals (singletonMask a) targetEps a).val =
      Acorn.RealSwiftTd.maskedActionProb targetEps 1 1 true true := by
  unfold sarsaTargetProbRawCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.length_val, CostedWith.foldl_val]
  have hLeg : (Acorn.RealSwiftTd.legalActionsCosted (singletonMask a)).val = [a] :=
    legalActions_singleton a
  rw [hLeg, maskedCandidates_singleton sarsaVals a]
  have hAl : (singletonMask a).allowed[a] = true := by
    change (singletonMask a).allowed.get a = true
    rw [singletonMask_allowed]; simp
  rw [hAl]
  simp only [List.length_cons, List.length_nil, List.foldl_cons, List.foldl_nil,
    Bool.false_or, beq_self_eq_true]

set_option maxRecDepth 8192 in
theorem maskedActionProb_initialEpsilon_one :
    Acorn.RealSwiftTd.maskedActionProb defaultSarsaConfig.initialEpsilon 1 1 true true =
      Acorn.V2.LatentActionModel.oneUnit := by
  decide

set_option maxRecDepth 8192 in
theorem maskedActionProb_targetEpsilon_one :
    Acorn.RealSwiftTd.maskedActionProb defaultSarsaConfig.targetEpsilon 1 1 true true =
      Acorn.V2.LatentActionModel.oneUnit := by
  decide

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

private theorem tieWindow_bounds :
    tieWindow.Finite ∧ 0 < numerical32 tieWindow ∧ numerical32 tieWindow ≤ 2 / 1000000 := by
  have h := normal_pos_word32_numerical Acorn.Constants.tie1e6Bits (by decide) (by decide)
  refine ⟨h.1, ?_, ?_⟩ <;> [change 0 < numerical32 ⟨Acorn.Constants.tie1e6Bits⟩;
    change numerical32 ⟨Acorn.Constants.tie1e6Bits⟩ ≤ 2 / 1000000] <;>
    (rw [h.2]; norm_num [Acorn.Constants.tie1e6Bits])

theorem selectMaskedAction_twoArm_gap (values : Vector Binary32 2) (aBest : Fin 2)
    (behaviorEps targetEps : Bounded32 Acorn.Poly.unitInterval) (rng : Rng.Xoshiro256)
    (hNoExplore : rng.nextF64.1.less (Conversion.widen behaviorEps.value) = false)
    (hBestF : (values.get aBest).Finite) (hOthF : (values.get (otherFin2 aBest)).Finite)
    (hBestB : |numerical32 (values.get aBest)| ≤ 60)
    (hOthB : |numerical32 (values.get (otherFin2 aBest))| ≤ 60)
    (hGap : numerical32 (values.get (otherFin2 aBest)) + 1 / 100000 ≤
      numerical32 (values.get aBest)) :
    (Acorn.RealSwiftTd.selectMaskedAction (maxActions := ⟨2, by decide⟩) values
      (ActionMask.all ⟨2, by decide⟩) behaviorEps targetEps rng).1.action = aBest := by
  have hTw := tieWindow_bounds
  have hSubB : |numerical32 (values.get aBest) - numerical32 tieWindow| ≤ 64 := by
    have h1 := abs_le.mp hBestB
    exact abs_le.mpr ⟨by linarith only [h1.1, hTw.2.2], by linarith only [h1.2, hTw.2.1]⟩
  have hSubF := b32_sub_finite_of_abs_le (values.get aBest) tieWindow hBestF hTw.1 hSubB
  have hSubErr := binary32_sub_relative (values.get aBest) tieWindow hBestF hTw.1 hSubF
  have hSubLo : numerical32 (values.get aBest) - 1 / 150000 ≤
      numerical32 ((values.get aBest).sub tieWindow) := by
    have hE := (abs_le.mp hSubErr).1
    have h1 : |numerical32 (values.get aBest) - numerical32 tieWindow| / 16777216 ≤
        64 / 16777216 :=
      div_le_div_of_nonneg_right hSubB (by norm_num)
    linarith only [hE, h1, hTw.2.2]
  have hSubLe : numerical32 ((values.get aBest).sub tieWindow) ≤
      numerical32 (values.get aBest) := by
    have hSmall : numerical32 (values.get aBest) - numerical32 tieWindow ≤
        numerical32 (values.get aBest) := by linarith only [hTw.2.1]
    have hR := binary32_sub_roundNearestEven (values.get aBest) tieWindow hBestF hTw.1 hSubF
    exact Rat.cast_le (K := ℝ).mp (by
      rw [hR]
      conv_rhs => rw [← roundNearestEven_exact32 (values.get aBest) hBestF]
      exact roundNearestEven_mono Format.binary32 (by
        have hQ := (Rat.cast_le (K := ℝ)).mpr hSmall; rw [Rat.cast_sub] at hQ; exact hQ))
  have hSelfPass : Acorn.RealSwiftTd.b32LessOrEqual
      ((values.get aBest).sub tieWindow) (values.get aBest) = true := by
    unfold Acorn.RealSwiftTd.b32LessOrEqual
    rw [Binary32.finite_not_nan _ hSubF, Binary32.finite_not_nan _ hBestF,
      numerical32_less _ _ hBestF hSubF, decide_eq_false (not_lt.mpr hSubLe)]
    rfl
  have hMem := selectMaskedAction_mem_filter (maxActions := ⟨2, by decide⟩) values
    (ActionMask.all ⟨2, by decide⟩) behaviorEps targetEps rng hNoExplore
    (values.get aBest) hBestF
    (fun a _ => by
      rcases fin2_eq_or_eq_other aBest a with rfl | rfl
      · exact Or.inl rfl
      · refine Or.inr ⟨hOthF, ?_⟩
        rw [numerical32_less _ _ hOthF hBestF, decide_eq_true_iff]
        linarith only [hGap])
    ⟨aBest, by simp [ActionMask.all], rfl⟩ hSelfPass
  set chosen := (Acorn.RealSwiftTd.selectMaskedAction (maxActions := ⟨2, by decide⟩) values
    (ActionMask.all ⟨2, by decide⟩) behaviorEps targetEps rng).1.action
  rcases fin2_eq_or_eq_other aBest chosen with hEq | hOth
  · exact hEq
  · exfalso
    rw [hOth] at hMem
    unfold Acorn.RealSwiftTd.b32LessOrEqual at hMem
    rw [Binary32.finite_not_nan _ hSubF, Binary32.finite_not_nan _ hOthF,
      numerical32_less _ _ hOthF hSubF] at hMem
    have hLt : numerical32 (values.get (otherFin2 aBest)) <
        numerical32 ((values.get aBest).sub tieWindow) := by linarith only [hGap, hSubLo]
    rw [decide_eq_true hLt] at hMem
    exact Bool.noConfusion hMem

private theorem q_le_to_r {a b : ℚ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) :=
  (Rat.cast_le (K := ℝ)).mpr h

theorem beta_interval_alpha_bounds (b : Binary32) (hbF : b.Finite)
    (hbLo : -(83 / 8 : ℚ) ≤ numerical32 b) (hbHi : numerical32 b ≤ -(39 / 4 : ℚ)) :
    (Portable.exp b).Finite ∧
      (1 / 35000 : ℚ) ≤ numerical32 (Portable.exp b) ∧
      numerical32 (Portable.exp b) ≤ 1 / 15000 := by
  have hExp := exp_admitted_error b hbF (by linarith only [hbHi])
  have hLog := log2_bounds
  have hbLoR : ((-15 : Int) : ℝ) * Real.log 2 ≤ (numerical32 b : ℝ) := by
    have h1 := q_le_to_r hbLo; push_cast at h1 ⊢; linarith only [h1, hLog.1]
  have hbHiR : (numerical32 b : ℝ) ≤ ((-14 : Int) : ℝ) * Real.log 2 := by
    have h1 := q_le_to_r hbHi; push_cast at h1 ⊢; linarith only [h1, hLog.2]
  have hERLo : (2 : ℝ) ^ (-15 : Int) ≤ Real.exp (numerical32 b : ℝ) := by
    rw [← exp_zpow_log2 (-15)]; exact Real.exp_le_exp.mpr hbLoR
  have hERHi : Real.exp (numerical32 b : ℝ) ≤ (2 : ℝ) ^ (-14 : Int) := by
    rw [← exp_zpow_log2 (-14)]; exact Real.exp_le_exp.mpr hbHiR
  have hUlp : ulp Format.binary32 (Real.exp (numerical32 b : ℝ)) ≤ (2 : ℝ) ^ (-37 : Int) := by
    have hZ := ulp_zpow Format.binary32 (-14)
    have hExp : Format.binary32.targetExponent (-14 + 1) = -37 := by decide
    have hZ2 : ulp Format.binary32 ((2 : ℝ) ^ (-14 : Int)) = (2 : ℝ) ^ (-37 : Int) := by
      rw [hZ, hExp]
    exact le_trans (ulp_mono Format.binary32 (le_of_lt (Real.exp_pos _)) hERHi) (le_of_eq hZ2)
  have hErr : |(numerical32 (Portable.exp b) : ℝ) - Real.exp (numerical32 b : ℝ)| ≤
      (2 : ℝ) ^ (-37 : Int) :=
    le_trans hExp.2.1 (le_trans (mul_le_mul_of_nonneg_left hUlp (by norm_num)) (by norm_num))
  refine ⟨hExp.1, Rat.cast_le (K := ℝ).mp ?_, Rat.cast_le (K := ℝ).mp ?_⟩
  · push_cast; norm_num at hERLo hErr; linarith only [(abs_le.mp hErr).1, hERLo]
  · push_cast; norm_num at hERHi hErr; linarith only [(abs_le.mp hErr).2, hERHi]

theorem beta_wide_alpha_bounds (b : Binary32) (hbF : b.Finite)
    (hbLo : -(87 / 8 : ℚ) ≤ numerical32 b) (hbHi : numerical32 b ≤ -(73 / 8 : ℚ)) :
    (Portable.exp b).Finite ∧
      (1 / 66000 : ℚ) ≤ numerical32 (Portable.exp b) ∧
      numerical32 (Portable.exp b) ≤ 1 / 8000 := by
  have hExp := exp_admitted_error b hbF (by linarith only [hbHi])
  have hLog := log2_bounds
  have hbLoR : ((-16 : Int) : ℝ) * Real.log 2 ≤ (numerical32 b : ℝ) := by
    have h1 := q_le_to_r hbLo; push_cast at h1 ⊢; linarith only [h1, hLog.1]
  have hbHiR : (numerical32 b : ℝ) ≤ ((-13 : Int) : ℝ) * Real.log 2 := by
    have h1 := q_le_to_r hbHi; push_cast at h1 ⊢; linarith only [h1, hLog.2]
  have hERLo : (2 : ℝ) ^ (-16 : Int) ≤ Real.exp (numerical32 b : ℝ) := by
    rw [← exp_zpow_log2 (-16)]; exact Real.exp_le_exp.mpr hbLoR
  have hERHi : Real.exp (numerical32 b : ℝ) ≤ (2 : ℝ) ^ (-13 : Int) := by
    rw [← exp_zpow_log2 (-13)]; exact Real.exp_le_exp.mpr hbHiR
  have hUlp : ulp Format.binary32 (Real.exp (numerical32 b : ℝ)) ≤ (2 : ℝ) ^ (-36 : Int) := by
    have hZ := ulp_zpow Format.binary32 (-13)
    have hExp : Format.binary32.targetExponent (-13 + 1) = -36 := by decide
    have hZ2 : ulp Format.binary32 ((2 : ℝ) ^ (-13 : Int)) = (2 : ℝ) ^ (-36 : Int) := by
      rw [hZ, hExp]
    exact le_trans (ulp_mono Format.binary32 (le_of_lt (Real.exp_pos _)) hERHi) (le_of_eq hZ2)
  have hErr : |(numerical32 (Portable.exp b) : ℝ) - Real.exp (numerical32 b : ℝ)| ≤
      (2 : ℝ) ^ (-36 : Int) :=
    le_trans hExp.2.1 (le_trans (mul_le_mul_of_nonneg_left hUlp (by norm_num)) (by norm_num))
  refine ⟨hExp.1, Rat.cast_le (K := ℝ).mp ?_, Rat.cast_le (K := ℝ).mp ?_⟩
  · push_cast; norm_num at hERLo hErr; linarith only [(abs_le.mp hErr).1, hERLo]
  · push_cast; norm_num at hERHi hErr; linarith only [(abs_le.mp hErr).2, hERHi]

set_option maxRecDepth 8192 in
private theorem defaultBetaInit_val_eq :
    defaultControlConfig.betaInitial.value = ⟨0xc11e74af⟩ := by decide

set_option maxRecDepth 8192 in
private theorem defaultBetaInitAlpha_eq :
    defaultControlConfig.betaInitialAlpha = ⟨0x3851b71c⟩ := by
  rw [defaultControlConfig.betaInitialAlpha_eq, defaultBetaInit_val_eq]; decide

theorem defaultBetaInit_interval :
    -(100 / 10 : ℚ) ≤ numerical32 defaultControlConfig.betaInitial.value ∧
      numerical32 defaultControlConfig.betaInitial.value ≤ -(99 / 10 : ℚ) := by
  rw [defaultBetaInit_val_eq]
  have hLo : (⟨0xc1200000⟩ : Binary32).Finite ∧ numerical32 ⟨0xc1200000⟩ = -10 :=
    ⟨by decide, by change (-1 : ℚ) * 10485760 * (2 : ℚ) ^ (-20 : Int) = -10; norm_num⟩
  have hHi : (⟨0xc11e6667⟩ : Binary32).Finite ∧
      numerical32 ⟨0xc11e6667⟩ ≤ -(99 / 10 : ℚ) :=
    ⟨by decide, by change (-1 : ℚ) * 10380903 * (2 : ℚ) ^ (-20 : Int) ≤ -(99 / 10 : ℚ)
                   norm_num⟩
  have hL := (numerical32_order ⟨0xc1200000⟩ ⟨0xc11e74af⟩ hLo.1 (by decide)).mpr (by decide)
  have hU := (numerical32_order ⟨0xc11e74af⟩ ⟨0xc11e6667⟩ (by decide) hHi.1).mpr (by decide)
  rw [hLo.2] at hL; exact ⟨by linarith only [hL], le_trans hU hHi.2⟩

theorem defaultAlpha_interval :
    defaultControlConfig.betaInitialAlpha.Finite ∧
      (1 / 35000 : ℚ) ≤ numerical32 defaultControlConfig.betaInitialAlpha ∧
      numerical32 defaultControlConfig.betaInitialAlpha ≤ 1 / 15000 := by
  rw [defaultControlConfig.betaInitialAlpha_eq]
  have hB := defaultBetaInit_interval
  exact beta_interval_alpha_bounds defaultControlConfig.betaInitial.value
    defaultControlConfig.betaInitial.legal.1 (by linarith only [hB.1]) (by linarith only [hB.2])

set_option maxRecDepth 8192 in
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
  have hLKey : defaultControlConfig.betaRange.lower.key ≤ (⟨0xc12e0000⟩ : Binary32).key := by
    decide
  have hUKey : (⟨0xc1120000⟩ : Binary32).key ≤ defaultControlConfig.betaRange.upper.key := by
    decide
  have h1 := (numerical32_order ⟨0xc12e0000⟩ b hLoW.1 hbF).mp (by rw [hLoW.2]; exact hbLo)
  have h2 := (numerical32_order b ⟨0xc1120000⟩ hbF hHiW.1).mp (by rw [hHiW.2]; exact hbHi)
  exact ⟨hbF, le_trans hLKey h1, le_trans h2 hUKey⟩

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
  set gn := (Conversion.widen (Acorn.Poly.unitInterval.saturate gamma)).mul (Conversion.widen boot)
  have hM := binary64_mul_finite_error _ _ (Conversion.widen_finite _ hGC.1)
    (Conversion.widen_finite _ hBoot) (by
      rw [numerical_widen_exact _ hGC.1, numerical_widen_exact _ hBoot, abs_mul,
        abs_of_nonneg hG0]
      exact le_trans (mul_le_mul hG1 hB (abs_nonneg _) zero_le_one) (by linarith only [hBLe]))
  have hMB : |numerical64 gn| ≤ B + 1 / 1000000 := by
    have hProd : |numerical64 (Conversion.widen (Acorn.Poly.unitInterval.saturate gamma)) *
        numerical64 (Conversion.widen boot)| ≤ B := by
      rw [numerical_widen_exact _ hGC.1, numerical_widen_exact _ hBoot, abs_mul,
        abs_of_nonneg hG0]
      simpa only [one_mul] using mul_le_mul hG1 hB (abs_nonneg _) zero_le_one
    linarith only [q_abs_le_of_sub hM.2 hProd]
  set rgn := (Conversion.widen r).add gn
  have hA := binary64_add_finite_error (Conversion.widen r) gn (Conversion.widen_finite r hr) hM.1
    (by
      rw [numerical_widen_exact r hr]
      have h1 := abs_add_le (numerical32 r) (numerical64 gn)
      linarith only [h1, hR, hRLe, hMB, hBLe])
  have hAB : |numerical64 rgn| ≤ R + B + 1 / 100000 := by
    have h1 := abs_add_le (numerical32 r) (numerical64 gn)
    have h2 : |numerical64 (Conversion.widen r) + numerical64 gn| ≤ R + B + 1 / 1000000 := by
      rw [numerical_widen_exact r hr]; linarith only [h1, hR, hMB]
    linarith only [q_abs_le_of_sub hA.2 h2]
  set diff64 := rgn.sub (Conversion.widen vOld)
  have hS := binary64_sub_finite_error rgn (Conversion.widen vOld) hA.1
    (Conversion.widen_finite vOld hvOld) (by
      rw [numerical_widen_exact vOld hvOld]
      have h1 := abs_sub (numerical64 rgn) (numerical32 vOld)
      linarith only [h1, hAB, hRLe, hBLe, hV, hVLe])
  have hSB : |numerical64 diff64| ≤ R + B + V + 1 / 50000 := by
    have h1 := abs_sub (numerical64 rgn) (numerical32 vOld)
    have h2 : |numerical64 rgn - numerical64 (Conversion.widen vOld)| ≤
        R + B + V + 1 / 100000 := by
      rw [numerical_widen_exact vOld hvOld]; linarith only [h1, hAB, hV]
    linarith only [q_abs_le_of_sub hS.2 h2]
  have hN := narrow_error_of_abs_le_64 diff64 hS.1 (by linarith only [hSB, hRLe, hBLe, hVLe])
  exact ⟨hN.1, by linarith only [q_abs_le_of_sub hN.2 hSB]⟩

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

set_option maxRecDepth 8192 in
theorem slot_initial_zeroSlot : ZeroSlot (Slot.initial defaultControlConfig) := by
  refine ⟨binary32_zero_numerical, rfl, rfl, binary32_zero_numerical, binary32_zero_numerical,
    binary32_zero_numerical, binary32_zero_numerical, binary32_zero_numerical,
    binary32_zero_numerical, binary32_zero_numerical, binary32_zero_numerical⟩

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
  have hPosAl : Binary32.zero.less sl.alpha = true := by
    rw [hA, defaultBetaInitAlpha_eq]; decide
  have hSrD : (defaultControlConfig.metaStep.value.div sl.alpha).Finite ∧
      |numerical32 (defaultControlConfig.metaStep.value.div sl.alpha)| ≤ 45 := by
    rw [hA]
    have hM := defaultMetaStep_bounds; have hAl := defaultAlpha_interval
    have hQ : |numerical32 defaultControlConfig.metaStep.value /
        numerical32 defaultControlConfig.betaInitialAlpha| ≤ 40 := by
      rw [abs_div, abs_of_pos hM.2.1, abs_of_pos (by linarith only [hAl.2.1]),
        div_le_iff₀ (by linarith only [hAl.2.1])]
      linarith only [hM.2.2, hAl.2.1]
    have hD := b32_div_finite_error_64 _ _ hM.1 hAl.1 (by linarith only [hAl.2.1])
      (le_trans hQ (by norm_num))
    exact ⟨hD.1, by linarith only [q_abs_le_of_sub hD.2 hQ]⟩
  have hMetaF := b32_sub_finite_of_abs_le delta vDelta hDF hVF (by
    have h1 := abs_sub (numerical32 delta) (numerical32 vDelta); linarith only [h1, hDB, hVB])
  have hMetaB : |numerical32 (delta.sub vDelta)| ≤ 45 := by
    have h1 := abs_sub (numerical32 delta) (numerical32 vDelta)
    have h2 : |numerical32 delta - numerical32 vDelta| ≤ 44 := by linarith only [h1, hDB, hVB]
    have hE := binary32_sub_relative delta vDelta hDF hVF hMetaF
    linarith only [q_abs_le_of_sub hE h2,
      div_le_div_of_nonneg_right h2 (by norm_num : (0 : ℚ) ≤ 16777216)]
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
      (by rw [hB]; exact abs_le.mpr ⟨by linarith only [hBI.1], by linarith only [hBI.2]⟩)
    have hNe : numerical32 sl.beta.value ≠ 0 := by rw [hB]; linarith only [hBI.2]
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

theorem secondLoopSlot_zeroPhi_eq (ov : Bool) (scale oneSubT : Binary32)
    (sl : Slot defaultControlConfig) :
    secondLoopSlot defaultControlConfig ov scale oneSubT sl Binary32.zero = sl := by
  unfold secondLoopSlot
  have hZ : (b32IsZero Binary32.zero || !decide Binary32.zero.Finite) = true := by decide
  rw [hZ]; rfl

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
    by rw [hdw, abs_zero]; exact hW, by rw [hb]; linarith only [hBLo, hBI.1],
    by rw [hb]; linarith only [hBHi, hBI.2], by rw [ha]; linarith only [hALo, hAI.2.1],
    by rw [ha]; linarith only [hAHi, hAI.2.2]⟩

end AcornVerif.V2.AgentV2PerceivingFrame2Control
