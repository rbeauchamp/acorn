module

public import AcornVerif.Intent.Frame2Implementation
public import AcornVerif.V2.AgentV2Frame2Float

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2Select

open Acorn Acorn.Poly Acorn.Wire Acorn.RealSwiftTd
open Acorn.V2.LatentActionModel Acorn.V2.AmortizedPlanner Acorn.V2.SmdpOptionPlanner
open Acorn.V2.Agent
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.PortableErrorBase
open AcornVerif.NonInterference
open AcornVerif.V2.RealSwiftTd AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Float
open AcornVerif.Intent.Frame2Implementation
open Float.Model (Format)
open Float.Model.UnpackedFloat (unpack pack)

def perceivingProbeInterface : PolyInterface := ⟨⟨2, by decide⟩, 1, 0, 0⟩

def perceivingProbeWireInterface : WireInterface :=
  ⟨perceivingProbeInterface, by decide, by decide, by decide, by decide⟩

theorem perceivingProbeCfg_eq_probeCfg :
    AgentConfig.forWire perceivingProbeWireInterface = probeCfg := rfl

def perceivingCueToken : Features.SensorWord := ⟨0, 0⟩

def singletonMask2 (a : Fin probeCfg.maxActions.word.toNat) : ActionMask probeCfg.maxActions where
  allowed := Vector.ofFn fun b => decide (b = a)
  nonempty := ⟨a, by simp⟩

theorem legalActions_singletonMask2 (a : Fin probeCfg.maxActions.word.toNat) :
    legalActions (singletonMask2 a) = [a] := by
  rw [legalActions_def]
  have h : a = ⟨0, by decide⟩ ∨ a = ⟨1, by decide⟩ := by
    rcases a with ⟨v, hv⟩
    have hv2 : v < 2 := hv
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h with rfl | rfl <;> decide

theorem actionPerm2_inv_other (π : ActionPerm 2) (a : Fin 2) :
    π.invFun (otherFin2 a) = otherFin2 (π.invFun a) := by
  have hNe : π.invFun (otherFin2 a) ≠ π.invFun a := fun h =>
    otherFin2_ne a ((π.right_inv (otherFin2 a)).symm.trans
      ((congrArg π.toFun h).trans (π.right_inv a)))
  rcases fin2_eq_or_eq_other (π.invFun a) (π.invFun (otherFin2 a)) with h | h
  · exact False.elim (hNe h)
  · exact h

theorem permuteActionMask_singleton2 (π : ActionPerm probeCfg.maxActions.word.toNat)
    (a : Fin probeCfg.maxActions.word.toNat) :
    permuteActionMask π (singletonMask2 (π.invFun a)) = singletonMask2 a := by
  cases h : permuteActionMask π (singletonMask2 (π.invFun a)) with
  | mk allowed _ =>
    have hEq : allowed = (singletonMask2 a).allowed := by
      apply Vector.ext; intro i hi
      have hGet := congrArg (fun m => m.allowed[i]'hi) h
      simp only [permuteActionMask, singletonMask2, Vector.getElem_ofFn] at hGet ⊢
      rw [← hGet]
      by_cases hA : (⟨i, hi⟩ : Fin probeCfg.maxActions.word.toNat) = a
      · rw [hA]; simp
      · have hNe : π.invFun ⟨i, hi⟩ ≠ π.invFun a := fun hE =>
          hA ((π.right_inv ⟨i, hi⟩).symm.trans ((congrArg π.toFun hE).trans (π.right_inv a)))
        simp [hA, hNe]
    subst hEq; rfl

theorem permuteActionMask_singleton2_other (π : ActionPerm probeCfg.maxActions.word.toNat)
    (a : Fin probeCfg.maxActions.word.toNat) :
    permuteActionMask π (singletonMask2 (otherFin2 (π.invFun a))) =
      singletonMask2 (otherFin2 a) := by
  rw [← actionPerm2_inv_other π a]
  exact permuteActionMask_singleton2 π (otherFin2 a)

def b32_30 : Binary32 := ⟨0x41f00000⟩
def b32_neg30 : Binary32 := ⟨0xc1f00000⟩
def b32_16 : Binary32 := ⟨0x41800000⟩
def b32_neg16 : Binary32 := ⟨0xc1800000⟩

theorem b32_30_finite : b32_30.Finite := by decide
theorem b32_neg30_finite : b32_neg30.Finite := by decide
theorem b32_16_finite : b32_16.Finite := by decide
theorem b32_neg16_finite : b32_neg16.Finite := by decide
theorem b32_negOne_finite : Binary32.one.negate.Finite := by decide

theorem b32_30_num : numerical32 b32_30 = 30 := by
  change (1 : ℚ) * 15728640 * (2 : ℚ) ^ (-19 : Int) = 30; norm_num

theorem b32_neg30_num : numerical32 b32_neg30 = -30 := by
  change (-1 : ℚ) * 15728640 * (2 : ℚ) ^ (-19 : Int) = -30; norm_num

theorem b32_16_num : numerical32 b32_16 = 16 := by
  change (1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = 16; norm_num

theorem b32_neg16_num : numerical32 b32_neg16 = -16 := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-19 : Int) = -16; norm_num

theorem b32_negOne_num : numerical32 Binary32.one.negate = -1 := by
  change (-1 : ℚ) * 8388608 * (2 : ℚ) ^ (-23 : Int) = -1; norm_num

theorem project_rewardRange_num (x : Binary32) (hx : x.Finite) (hB : |numerical32 x| ≤ 64) :
    numerical32 (Bounded32.project rewardRange x).value = numerical32 x := by
  rcases rewardRange_bounds with ⟨hLo, hHi⟩
  have hA := abs_le.mp hB
  have hCont : rewardRange.Contains x :=
    ⟨hx,
     (numerical32_order _ _ rewardRange.lowerFinite hx).mp (by rw [hLo]; exact hA.1),
     (numerical32_order _ _ hx rewardRange.upperFinite).mp (by rw [hHi]; exact hA.2)⟩
  rw [project_eq_of_contains rewardRange x hCont]

private theorem maskedCandidates_singleton {maxActions : Word.Count}
    (vals : Vector Binary32 maxActions.word.toNat) (a : Fin maxActions.word.toNat) :
    (maskedCandidatesCosted vals [a]).val = [a] := by
  unfold maskedCandidatesCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.filter_val,
    List.filter_cons, List.filter_nil]
  cases b32LessOrEqual ((maskedBestCosted vals [a]).val.sub tieWindow) (vals.get a) <;> rfl

private theorem maskedActionProb_init_singleton :
    maskedActionProb defaultSarsaConfig.initialEpsilon 1 1 true true = oneUnit := by
  have hE : defaultSarsaConfig.initialEpsilon.value = defaultInitialEpsilon32 :=
    defaultSarsaConfig_initialEpsilon_eq
  unfold maskedActionProb oneUnit
  rw [hE]
  decide

private theorem defaultTargetEpsilon_eq :
    defaultSarsaConfig.targetEpsilon.value = ⟨Acorn.Constants.exploreRate1e2Bits⟩ := by decide

private theorem maskedActionProb_tgt_singleton :
    maskedActionProb defaultSarsaConfig.targetEpsilon 1 1 true true = oneUnit := by
  have hE := defaultTargetEpsilon_eq
  unfold maskedActionProb oneUnit
  rw [hE]
  decide

private theorem reservoir_singleton2 (a pick : Fin probeCfg.maxActions.word.toNat)
    (rng : Rng.Xoshiro256) :
    (reservoirCosted [a] 0 pick rng).val.1 = a := by
  simp only [reservoirCosted, CostedWith.charge_val, CostedWith.op_val]
  have hLt : (rng.nextBelow (Word.Count.ofWord 1)).1.val.toNat < 1 :=
    (rng.nextBelow (Word.Count.ofWord 1)).1.property
  have hEq0 : (rng.nextBelow (Word.Count.ofWord 1)).1.val = 0 :=
    UInt64.toNat.inj (by change (rng.nextBelow (Word.Count.ofWord 1)).1.val.toNat = 0; omega)
  simp [hEq0]

private theorem pad_fst_eq2 :
    ∀ (spare : List Nat) (chosen : Fin probeCfg.maxActions.word.toNat × Rng.Xoshiro256),
      (spare.foldl (fun drawn _ =>
        (drawn.1, (drawn.2.nextBelow probeCfg.maxActions).2)) chosen).1 = chosen.1
  | [], _ => rfl
  | _ :: rest, _ => pad_fst_eq2 rest _

theorem selectMaskedAction_singleton2_exact
    (vals sarsaVals : Vector Binary32 probeCfg.maxActions.word.toNat)
    (a : Fin probeCfg.maxActions.word.toNat) (rng : Rng.Xoshiro256) :
    let sel := selectMaskedAction vals (singletonMask2 a)
      defaultSarsaConfig.initialEpsilon defaultSarsaConfig.targetEpsilon rng
    sel.1.action = a ∧
    sel.1.behaviorProb = oneUnit ∧
    sel.1.targetProb = oneUnit ∧
    sel.2 = Rng.advance 3 rng ∧
    (sarsaTargetProbRawCosted sarsaVals (singletonMask2 a)
      defaultSarsaConfig.targetEpsilon a).val = oneUnit := by
  have hLeg : legalActions (singletonMask2 a) = [a] := legalActions_singletonMask2 a
  have hCands : (maskedCandidatesCosted vals [a]).val = [a] := maskedCandidates_singleton vals a
  have hSCands : (maskedCandidatesCosted sarsaVals [a]).val = [a] :=
    maskedCandidates_singleton sarsaVals a
  have hRng : (selectMaskedAction vals (singletonMask2 a)
      defaultSarsaConfig.initialEpsilon defaultSarsaConfig.targetEpsilon rng).2 =
      Rng.advance 3 rng :=
    selectMaskedAction_rng_advance2 vals (singletonMask2 a) _ _ rng
  have hSel :
      let sel := selectMaskedAction vals (singletonMask2 a)
        defaultSarsaConfig.initialEpsilon defaultSarsaConfig.targetEpsilon rng
      sel.1.action = a ∧ sel.1.behaviorProb = oneUnit ∧ sel.1.targetProb = oneUnit := by
    dsimp only
    unfold selectMaskedAction selectMaskedActionCosted
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.length_val,
      CostedWith.range_val, CostedWith.foldl_val]
    have hL : (legalActionsCosted (singletonMask2 a)).val = [a] := hLeg
    rw [hL, hCands]
    simp only [ite_self, List.length_singleton, List.foldl_cons, List.foldl_nil, Bool.false_or]
    rw [pad_fst_eq2, reservoir_singleton2, beq_self_eq_true]
    exact ⟨rfl, maskedActionProb_init_singleton, maskedActionProb_tgt_singleton⟩
  refine ⟨hSel.1, hSel.2.1, hSel.2.2, hRng, ?_⟩
  · unfold sarsaTargetProbRawCosted
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.length_val, CostedWith.foldl_val]
    have hL : (legalActionsCosted (singletonMask2 a)).val = [a] := hLeg
    have hAll : (singletonMask2 a).allowed[a] = true := by
      change (Vector.ofFn fun b => decide (b = a))[a.val]'a.isLt = true
      rw [Vector.getElem_ofFn]; exact decide_eq_true rfl
    rw [hL, hSCands, hAll]
    simp only [List.length_singleton, List.foldl_cons, List.foldl_nil, Bool.false_or,
      beq_self_eq_true]
    exact maskedActionProb_tgt_singleton

private theorem q_abs_le_of_sub_sel {x y c e : ℚ} (h : |x - y| ≤ e) (hy : |y| ≤ c) :
    |x| ≤ c + e :=
  le_trans (sub_le_iff_le_add'.mp (le_trans (abs_sub_abs_le_abs_sub x y) h))
    (add_le_add hy le_rfl)

private theorem tieWindow_bounds_sel :
    tieWindow.Finite ∧ 0 < numerical32 tieWindow ∧ numerical32 tieWindow ≤ 2 / 1000000 := by
  have h := normal_pos_word32_numerical Acorn.Constants.tie1e6Bits (by decide) (by decide)
  refine ⟨h.1, ?_, ?_⟩ <;> [change 0 < numerical32 ⟨Acorn.Constants.tie1e6Bits⟩;
    change numerical32 ⟨Acorn.Constants.tie1e6Bits⟩ ≤ 2 / 1000000] <;>
    (rw [h.2]; norm_num [Acorn.Constants.tie1e6Bits])

private theorem b32_sub_finite_sel (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x - numerical32 y| ≤ 64) : (x.sub y).Finite := by
  have hNx : ModelNormalized Format.binary32 (decoded32 x) :=
    (model_unpack_format Format.binary32 (by decide) x.bits.toBitVec
      ((model_decoded32_finite x).mpr hx)).1
  have hNy : ModelNormalized Format.binary32 (decoded32 y) :=
    (model_unpack_format Format.binary32 (by decide) y.bits.toBitVec
      ((model_decoded32_finite y).mpr hy)).1
  have hOp := model_sub_dyadic_local Format.binary32 (decoded32 x) (decoded32 y) hNx hNy 6 (by
    have h64 : (64 : ℚ) = (2 : ℚ) ^ (6 : Int) := by norm_num
    rw [← h64]; exact hB)
  have hErr : |unpackedValue (Float.Model.UnpackedFloat.sub Format.binary32
      (decoded32 x) (decoded32 y)) - (numerical32 x - numerical32 y)| ≤ 1 :=
    le_trans hOp.2 (by norm_num [Format.mantissaBits, Format.minExponent])
  have hFits : ModelFits Format.binary32
      (Float.Model.UnpackedFloat.sub Format.binary32 (decoded32 x) (decoded32 y)) :=
    model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hOp.1) 7 (by decide)
      (le_trans (q_abs_le_of_sub_sel hErr hB) (by norm_num))
  have hDec : unpack Format.binary32 (pack Format.binary32
      (Float.Model.UnpackedFloat.sub Format.binary32
        (Float32.Model.ofBits x.bits).unpack (Float32.Model.ofBits y.bits).unpack)) =
      Float.Model.UnpackedFloat.sub Format.binary32 (decoded32 x) (decoded32 y) := by
    rw [model_ofBits32_decoded x hx, model_ofBits32_decoded y hy]
    exact model_unpack_pack_normalized _ _ hOp.1 hFits
  exact (model_decoded32_finite (x.sub y)).mp (by
    have hDecEq : decoded32 (x.sub y) = unpack Format.binary32 (pack Format.binary32
        (Float.Model.UnpackedFloat.sub Format.binary32
          (Float32.Model.ofBits x.bits).unpack (Float32.Model.ofBits y.bits).unpack)) := rfl
    rw [hDecEq, hDec]
    exact model_normalized_finite _ _ hOp.1)

theorem selectMaskedAction_twoArm_gap_picks
    (vals : Vector Binary32 probeCfg.maxActions.word.toNat)
    (win : Fin probeCfg.maxActions.word.toNat)
    (hWinF : (vals.get win).Finite) (hOthF : (vals.get (otherFin2 win)).Finite)
    (hWinAbs : |numerical32 (vals.get win)| ≤ 16)
    (hGap : numerical32 (vals.get (otherFin2 win)) + 1 / 200000 ≤ numerical32 (vals.get win))
    (behaviorEpsilon targetEpsilon : Bounded32 Acorn.Poly.unitInterval) (rng : Rng.Xoshiro256)
    (hNoExplore : rng.nextF64.1.less (Conversion.widen behaviorEpsilon.value) = false) :
    (selectMaskedAction vals (ActionMask.all probeCfg.maxActions)
      behaviorEpsilon targetEpsilon rng).1.action = win := by
  have hTieB := tieWindow_bounds_sel
  let act0 : Fin probeCfg.maxActions.word.toNat := ⟨0, by decide⟩
  let act1 : Fin probeCfg.maxActions.word.toNat := ⟨1, by decide⟩
  have hLegalAll : legalActions (ActionMask.all probeCfg.maxActions) = [act0, act1] := by
    rw [legalActions_def]; rfl
  have hTie : b32LessOrEqual ((vals.get win).sub tieWindow) (vals.get win) = true ∧
      b32LessOrEqual ((vals.get win).sub tieWindow) (vals.get (otherFin2 win)) = false := by
    have hAbsSub : |numerical32 (vals.get win) - numerical32 tieWindow| ≤ 17 := by
      have hTieAbs : |numerical32 tieWindow| ≤ 2 / 1000000 := by
        rw [abs_of_pos hTieB.2.1]; exact hTieB.2.2
      exact le_trans (abs_sub _ _) (le_trans (add_le_add hWinAbs hTieAbs) (by norm_num))
    have hSubF := b32_sub_finite_sel (vals.get win) tieWindow hWinF hTieB.1
      (le_trans hAbsSub (by norm_num))
    have hSubRel := binary32_sub_relative (vals.get win) tieWindow hWinF hTieB.1 hSubF
    have hSubLeHi : numerical32 ((vals.get win).sub tieWindow) ≤ numerical32 (vals.get win) := by
      have hR := binary32_sub_roundNearestEven (vals.get win) tieWindow hWinF hTieB.1 hSubF
      have hTiePosR : (0 : ℝ) < (numerical32 tieWindow : ℝ) :=
        (Rat.cast_pos (K := ℝ)).mpr hTieB.2.1
      have hMono := roundNearestEven_mono Format.binary32
        (sub_le_self (numerical32 (vals.get win) : ℝ) (le_of_lt hTiePosR))
      rw [← hR, roundNearestEven_exact32 (vals.get win) hWinF] at hMono
      exact (Rat.cast_le (K := ℝ)).mp hMono
    have hLoLtSub :
        numerical32 (vals.get (otherFin2 win)) < numerical32 ((vals.get win).sub tieWindow) := by
      have hErr2 : |numerical32 ((vals.get win).sub tieWindow) -
          (numerical32 (vals.get win) - numerical32 tieWindow)| ≤ 2 / 1000000 :=
        le_trans hSubRel (le_trans (add_le_add (div_le_div_of_nonneg_right hAbsSub (by norm_num))
          le_rfl) (by norm_num))
      have hSubGe : numerical32 (vals.get win) - 4 / 1000000 ≤
          numerical32 ((vals.get win).sub tieWindow) := by
        have h1 : numerical32 (vals.get win) - numerical32 tieWindow - 2 / 1000000 ≤
            numerical32 ((vals.get win).sub tieWindow) := by
          rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hErr2).1
        have h2 := sub_le_sub_right (sub_le_sub_left hTieB.2.2 (numerical32 (vals.get win)))
          (2 / 1000000)
        have hEq : numerical32 (vals.get win) - 2 / 1000000 - 2 / 1000000 =
            numerical32 (vals.get win) - 4 / 1000000 := by ring
        rw [hEq] at h2
        exact le_trans h2 h1
      have hOthLt : numerical32 (vals.get (otherFin2 win)) <
          numerical32 (vals.get win) - 4 / 1000000 := by
        have h1 : numerical32 (vals.get (otherFin2 win)) + 1 / 1000000 ≤
            numerical32 (vals.get win) - 4 / 1000000 := by
          refine le_sub_iff_add_le.mpr ?_
          rw [add_assoc]
          exact le_trans (add_le_add le_rfl (by norm_num)) hGap
        exact lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num)) h1
      exact lt_of_lt_of_le hOthLt hSubGe
    refine ⟨?_, ?_⟩
    · simp only [b32LessOrEqual, Binary32.finite_not_nan _ hSubF, Binary32.finite_not_nan _ hWinF,
        Bool.not_false, Bool.true_and, numerical32_less (vals.get win) _ hWinF hSubF,
        decide_eq_false (not_lt.mpr hSubLeHi)]
    · simp only [b32LessOrEqual, Binary32.finite_not_nan _ hSubF, Binary32.finite_not_nan _ hOthF,
        Bool.not_false, Bool.true_and, numerical32_less (vals.get (otherFin2 win)) _ hOthF hSubF,
        decide_eq_true hLoLtSub, Bool.not_true]
  have hCandsEq :
      (maskedCandidatesCosted vals (legalActions (ActionMask.all probeCfg.maxActions))).val =
        [win] := by
    rw [hLegalAll]; unfold maskedCandidatesCosted maskedBestCosted firstOfLegal
    simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.foldl_val, CostedWith.filter_val,
      List.foldl_cons, List.foldl_nil]
    have hWin01 : win = act0 ∨ win = act1 := by
      rcases win with ⟨v, hv⟩
      have hv2 : v < 2 := hv
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    rcases hWin01 with hW | hW
    · have hO : otherFin2 win = act1 := by rw [hW]; rfl
      rw [hO] at hTie hOthF hGap; rw [hW] at hTie hWinF hGap
      have hSelf : (vals.get act0).less (vals.get act0) = false := by
        rw [numerical32_less _ _ hWinF hWinF]; exact decide_eq_false (lt_irrefl _)
      have hNLt : (vals.get act0).less (vals.get act1) = false := by
        rw [numerical32_less _ _ hWinF hOthF]
        exact decide_eq_false (not_lt.mpr (le_trans (le_add_of_nonneg_right (by norm_num)) hGap))
      simp only [Binary32.finite_not_nan _ hWinF, hSelf, hNLt, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil, hTie.1, hTie.2, hW]
      rfl
    · have hO : otherFin2 win = act0 := by rw [hW]; rfl
      rw [hO] at hTie hOthF hGap; rw [hW] at hTie hWinF hGap
      have hSelf : (vals.get act0).less (vals.get act0) = false := by
        rw [numerical32_less _ _ hOthF hOthF]; exact decide_eq_false (lt_irrefl _)
      have hLt : (vals.get act0).less (vals.get act1) = true := by
        rw [numerical32_less _ _ hOthF hWinF]
        exact decide_eq_true (lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num)) hGap)
      simp only [Binary32.finite_not_nan _ hOthF, hSelf, hLt, Bool.or_self,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil,
        hTie.1, hTie.2, hW]; rfl
  unfold selectMaskedAction selectMaskedActionCosted
  simp only [CostedWith.bind_val, CostedWith.op_val, CostedWith.length_val,
    CostedWith.range_val, CostedWith.foldl_val]
  let pool : List (Fin probeCfg.maxActions.word.toNat) :=
    if rng.nextF64.1.less (Conversion.widen behaviorEpsilon.value) = true then
      legalActions (ActionMask.all probeCfg.maxActions)
    else (maskedCandidatesCosted vals (legalActions (ActionMask.all probeCfg.maxActions))).val
  have hPoolEq : pool = [win] := by
    dsimp only [pool]; rw [hNoExplore]; simp only [Bool.false_eq_true, ↓reduceIte, hCandsEq]
  rw [pad_fst_eq2]
  change (reservoirCosted pool 0 _ _).val.1 = win; rw [hPoolEq]; exact reservoir_singleton2 _ _ _

private theorem q_halfSum_prod_err {p s x : ℚ}
    (h1 : |p - (1 / 2 : ℚ) * s| ≤ 1 / 137438953472) (h2 : |s - x| ≤ 1 / 10000000) :
    |p - (1 / 2 : ℚ) * x| ≤ 1 / 1000000 := by
  have hId : p - (1 / 2 : ℚ) * x = (p - (1 / 2 : ℚ) * s) + (1 / 2 : ℚ) * (s - x) := by ring
  rw [hId]
  have hTri := abs_add_le (p - (1 / 2 : ℚ) * s) ((1 / 2 : ℚ) * (s - x))
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)] at hTri
  exact le_trans hTri (le_trans (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num)))
    (by norm_num))

private theorem ulp_bin32_pow4_le_sel :
    ulp Format.binary32 ((2 : ℝ) ^ (4 : Int)) ≤ (2 : ℝ) ^ (-19 : Int) := by
  rw [ulp_zpow]
  have hExp : Format.binary32.targetExponent (4 + 1) = -19 := by decide
  rw [hExp]

private theorem b64_narrow_err_4_sel (y : Binary64) (hy : y.Finite) (hB : |numerical64 y| ≤ 4) :
    (Conversion.narrow y).Finite ∧
      |numerical32 (Conversion.narrow y) - numerical64 y| ≤ 1 / 1000000 := by
  have hNarF : (Conversion.narrow y).Finite :=
    narrow_finite_of_abs_le y hy (le_trans hB (by norm_num))
  have hNarR := narrow_roundNearestEven y hy hNarF
  have hUlp : ulp Format.binary32 (numerical64 y : ℝ) ≤ (2 : ℝ) ^ (-19 : Int) := by
    rw [← ulp_abs]
    have h16 : |(numerical64 y : ℝ)| ≤ (2 : ℝ) ^ (4 : Int) := by
      have hR : |(numerical64 y : ℝ)| ≤ ((16 : ℚ) : ℝ) := by
        rw [← Rat.cast_abs]; exact (Rat.cast_le (K := ℝ)).mpr (le_trans hB (by norm_num))
      have hC : ((16 : ℚ) : ℝ) = (2 : ℝ) ^ (4 : Int) := by norm_num
      rwa [hC] at hR
    exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) h16) ulp_bin32_pow4_le_sel
  have hNarErrR : |(numerical32 (Conversion.narrow y) : ℝ) - (numerical64 y : ℝ)| ≤
      ((1 / 1000000 : ℚ) : ℝ) := by
    rw [hNarR]
    exact le_trans (roundNearestEven_half_ulp Format.binary32 (numerical64 y : ℝ))
      (le_trans (div_le_div_of_nonneg_right hUlp (by norm_num)) (by norm_num))
  rw [← Rat.cast_sub, ← Rat.cast_abs] at hNarErrR
  exact ⟨hNarF, (Rat.cast_le (K := ℝ)).mp hNarErrR⟩

private theorem blended64_halfSum_approx (qSarsa qPlan : Binary32)
    (hSF : qSarsa.Finite) (hPF : qPlan.Finite)
    (hSAbs : |numerical32 qSarsa| ≤ 1) (hPAbs : |numerical32 qPlan| ≤ 5) :
    let res := Conversion.narrow
      (half64.mul ((Conversion.widen qSarsa).add (Conversion.widen qPlan)))
    res.Finite ∧ |numerical32 res| ≤ 16 ∧
    |numerical32 res - (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan)| ≤
      2 / 1000000 := by
  have hWSF := Conversion.widen_finite qSarsa hSF
  have hWPF := Conversion.widen_finite qPlan hPF
  have hWSN := numerical_widen_exact qSarsa hSF
  have hWPN := numerical_widen_exact qPlan hPF
  set sum64 := (Conversion.widen qSarsa).add (Conversion.widen qPlan)
  have hExactSumAbs : |numerical32 qSarsa + numerical32 qPlan| ≤ 6 :=
    le_trans (abs_add_le _ _) (le_trans (add_le_add hSAbs hPAbs) (by norm_num))
  have hSumAbs : |numerical64 (Conversion.widen qSarsa) +
      numerical64 (Conversion.widen qPlan)| ≤ 6 := by rw [hWSN, hWPN]; exact hExactSumAbs
  have hAdd := binary64_add_finite_error _ _ hWSF hWPF (le_trans hSumAbs (by norm_num))
  have hAddErr : |numerical64 sum64 - (numerical32 qSarsa + numerical32 qPlan)| ≤
      1 / 10000000 := by
    have hE := hAdd.2; rw [hWSN, hWPN] at hE; exact le_trans hE (by norm_num)
  have hSumB : |numerical64 sum64| ≤ 7 :=
    le_trans (q_abs_le_of_sub_sel hAddErr hExactSumAbs) (by norm_num)
  have hMul := binary64_mul_finite_error half64 sum64 b64_half_fin hAdd.1 (by
    rw [b64_half_num, abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)]
    exact le_trans (mul_le_mul_of_nonneg_left hSumB (by norm_num)) (by norm_num))
  set prod := half64.mul sum64
  have hProdErr : |numerical64 prod - (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan)| ≤
      1 / 1000000 :=
    q_halfSum_prod_err (b64_half_num ▸ hMul.2) hAddErr
  have hHalfExact : |(1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan)| ≤ 3 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)]
    exact le_trans (mul_le_mul_of_nonneg_left hExactSumAbs (by norm_num)) (by norm_num)
  have hProdAbs : |numerical64 prod| ≤ 4 :=
    le_trans (q_abs_le_of_sub_sel hProdErr hHalfExact) (by norm_num)
  have hNar := b64_narrow_err_4_sel prod hMul.1 hProdAbs
  have hTotalErr : |numerical32 (Conversion.narrow prod) -
      (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan)| ≤ 2 / 1000000 := by
    have hTri := abs_add_le (numerical32 (Conversion.narrow prod) - numerical64 prod)
      (numerical64 prod - (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan))
    rw [sub_add_sub_cancel] at hTri
    exact le_trans hTri (le_trans (add_le_add hNar.2 hProdErr) (by norm_num))
  exact ⟨hNar.1, le_trans (q_abs_le_of_sub_sel hNar.2 hProdAbs) (by norm_num), hTotalErr⟩

theorem blended64_halfSum_gap
    (sarsaVals planVals : Vector Binary32 2) (win : Fin 2) (S P G : ℚ)
    (hSLe : S ≤ 1) (hPLe : P ≤ 5) (hGap : 2 * S + 1 / 20000 ≤ G)
    (hSF : ∀ a : Fin 2, (sarsaVals.get a).Finite)
    (hSB : ∀ a : Fin 2, |numerical32 (sarsaVals.get a)| ≤ S)
    (hPF : ∀ a : Fin 2, (planVals.get a).Finite)
    (hPB : ∀ a : Fin 2, |numerical32 (planVals.get a)| ≤ P)
    (hPG : G ≤ numerical32 (planVals.get win) - numerical32 (planVals.get (otherFin2 win))) :
    let blend := (blendActionValuesCosted sarsaVals planVals none).val
    (∀ a : Fin 2, (blend.get a).Finite ∧ |numerical32 (blend.get a)| ≤ 16) ∧
    numerical32 (blend.get (otherFin2 win)) + 1 / 200000 ≤ numerical32 (blend.get win) := by
  intro blend
  have hEach : ∀ a : Fin 2, (blend.get a).Finite ∧ |numerical32 (blend.get a)| ≤ 16 ∧
      |numerical32 (blend.get a) -
        (1 / 2 : ℚ) * (numerical32 (sarsaVals.get a) + numerical32 (planVals.get a))| ≤
        2 / 1000000 := fun a => by
    dsimp only [blend]; rw [blendActionValues_none_get]
    exact blended64_halfSum_approx (sarsaVals.get a) (planVals.get a) (hSF a) (hPF a)
      (le_trans (hSB a) hSLe) (le_trans (hPB a) hPLe)
  refine ⟨fun a => ⟨(hEach a).1, (hEach a).2.1⟩, ?_⟩
  have hW := abs_le.mp (hEach win).2.2
  have hO := abs_le.mp (hEach (otherFin2 win)).2.2
  have hSW := abs_le.mp (hSB win)
  have hSO := abs_le.mp (hSB (otherFin2 win))
  have hWGe : (1 / 2 : ℚ) * (numerical32 (sarsaVals.get win) + numerical32 (planVals.get win)) -
      2 / 1000000 ≤ numerical32 (blend.get win) := by
    rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp hW.1
  have hOLe : numerical32 (blend.get (otherFin2 win)) ≤
      (1 / 2 : ℚ) * (numerical32 (sarsaVals.get (otherFin2 win)) +
        numerical32 (planVals.get (otherFin2 win))) + 2 / 1000000 :=
    sub_le_iff_le_add'.mp hO.2
  have hSumGap : numerical32 (sarsaVals.get (otherFin2 win)) +
      numerical32 (planVals.get (otherFin2 win)) + 1 / 20000 ≤
      numerical32 (sarsaVals.get win) + numerical32 (planVals.get win) := by
    have hSDiff : -(2 * S) ≤ numerical32 (sarsaVals.get win) -
        numerical32 (sarsaVals.get (otherFin2 win)) := by
      have h := sub_le_sub hSW.1 hSO.2
      have h2S : -S - S = -(2 * S) := by ring
      rwa [h2S] at h
    have hTot : (1 / 20000 : ℚ) ≤ (numerical32 (sarsaVals.get win) +
        numerical32 (planVals.get win)) -
        (numerical32 (sarsaVals.get (otherFin2 win)) +
          numerical32 (planVals.get (otherFin2 win))) := by
      have hRe : (numerical32 (sarsaVals.get win) + numerical32 (planVals.get win)) -
          (numerical32 (sarsaVals.get (otherFin2 win)) +
            numerical32 (planVals.get (otherFin2 win))) =
          (numerical32 (sarsaVals.get win) - numerical32 (sarsaVals.get (otherFin2 win))) +
          (numerical32 (planVals.get win) - numerical32 (planVals.get (otherFin2 win))) := by ring
      rw [hRe]
      have hG : (1 / 20000 : ℚ) ≤ -(2 * S) + G := by
        have h := add_le_add (le_refl (-(2 * S))) hGap
        have hEq : -(2 * S) + (2 * S + 1 / 20000) = 1 / 20000 := by ring
        rwa [hEq] at h
      exact le_trans hG (add_le_add hSDiff hPG)
    exact le_sub_iff_add_le'.mp hTot
  have hHalf := mul_le_mul_of_nonneg_left hSumGap (by norm_num : (0 : ℚ) ≤ 1 / 2)
  rw [mul_add] at hHalf
  have hMid : (1 / 2 : ℚ) * (numerical32 (sarsaVals.get (otherFin2 win)) +
      numerical32 (planVals.get (otherFin2 win))) + 2 / 1000000 + 1 / 200000 ≤
      (1 / 2 : ℚ) * (numerical32 (sarsaVals.get win) + numerical32 (planVals.get win)) -
        2 / 1000000 :=
    le_sub_iff_add_le.mpr (by
      rw [add_assoc, add_assoc]
      exact le_trans (add_le_add le_rfl (by norm_num)) hHalf)
  exact le_trans (add_le_add hOLe le_rfl) (le_trans hMid hWGe)

theorem step_track_idle_to_exec {maxTokens maxScalars signalCount : Nat}
    (m : State probeCfg) (hIdle : m.planner.track = .idle)
    (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask probeCfg.maxActions) (signals : Vector Binary32 signalCount) :
    ∃ opt : Fin probeCfg.optionCount,
      (step probeCfg m obs reward mask signals).2.1.planner.track = .executing opt.val := by
  have hTrEq := step_planner_track probeCfg m obs reward mask signals
  obtain ⟨opt, hOptEv⟩ := defaultTrackEvent_idle probeCfg m.planner
    (encodeAndForwardCosted probeCfg m obs).val.zLatent (by decide) hIdle
  refine ⟨opt, ?_⟩
  rw [hTrEq, hIdle, hOptEv]; rfl

theorem step_track_exec_to_idle {maxTokens maxScalars signalCount : Nat}
    (m : State probeCfg) (opt : Fin probeCfg.optionCount)
    (hExec : m.planner.track = .executing opt.val)
    (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask probeCfg.maxActions) (signals : Vector Binary32 signalCount) :
    (step probeCfg m obs reward mask signals).2.1.planner.track = .idle := by
  have hTrEq := step_planner_track probeCfg m obs reward mask signals
  have hEv := defaultTrackEvent_not_idle probeCfg m.planner
    (encodeAndForwardCosted probeCfg m obs).val.zLatent (by decide) (by rw [hExec]; rfl)
  rw [hTrEq, hExec, hEv]
  unfold advanceTrack; split <;> rfl

theorem b64_less_false_of_le (x : Binary64) (e1 e2 : Binary32)
    (hx : x.Finite) (he1 : e1.Finite) (he2 : e2.Finite) (hLe : numerical32 e1 ≤ numerical32 e2)
    (hFalse : x.less (Conversion.widen e2) = false) : x.less (Conversion.widen e1) = false := by
  have hw1 := Conversion.widen_finite e1 he1
  have hw2 := Conversion.widen_finite e2 he2
  rw [numerical64_less x _ hx hw2, numerical_widen_exact e2 he2, decide_eq_false_iff_not,
    not_lt] at hFalse
  rw [numerical64_less x _ hx hw1, numerical_widen_exact e1 he1]
  exact decide_eq_false (not_lt.mpr (le_trans hLe hFalse))

theorem nextF64_finite_sel (rng : Rng.Xoshiro256) : rng.nextF64.1.Finite :=
  fraction_finite (Rng.Fraction53.ofWord rng.next.1)

def seedExploresAt (stepIdx : Nat) (seedToRng : UInt64 → Rng.Xoshiro256) (seed : UInt64) : Bool :=
  (Rng.advance (3 * stepIdx) (seedToRng seed)).nextF64.1.less
    (Conversion.widen defaultInitialEpsilon32)

def seedExploresAt2Or4 (seedToRng : UInt64 → Rng.Xoshiro256) (seed : UInt64) : Bool :=
  seedExploresAt 2 seedToRng seed || seedExploresAt 4 seedToRng seed

def seedExploresAt2Or6 (seedToRng : UInt64 → Rng.Xoshiro256) (seed : UInt64) : Bool :=
  seedExploresAt 2 seedToRng seed || seedExploresAt 6 seedToRng seed

private abbrev eps64BitsSel : Binary64 := ⟨0x3fb99999a0000000⟩

private theorem eps64BitsSel_eq : Conversion.widen defaultInitialEpsilon32 = eps64BitsSel := by
  decide

private def seedExploreTripleSel (seed : UInt64) : Bool × Bool × Bool :=
  let r2 := Rng.advance 6 (v2SeedToRng seed)
  let r4 := Rng.advance 6 r2
  let r6 := Rng.advance 6 r4
  (r2.nextF64.1.less eps64BitsSel, r4.nextF64.1.less eps64BitsSel, r6.nextF64.1.less eps64BitsSel)

private theorem seedExploresAt2Or4_eq_triple (seed : UInt64) :
    seedExploresAt2Or4 v2SeedToRng seed =
      ((seedExploreTripleSel seed).1 || (seedExploreTripleSel seed).2.1) := by
  unfold seedExploresAt2Or4 seedExploresAt seedExploreTripleSel
  dsimp only
  rw [eps64BitsSel_eq, ← Rng.advance_add]

private theorem seedExploresAt2Or6_eq_triple (seed : UInt64) :
    seedExploresAt2Or6 v2SeedToRng seed =
      ((seedExploreTripleSel seed).1 || (seedExploreTripleSel seed).2.2) := by
  unfold seedExploresAt2Or6 seedExploresAt seedExploreTripleSel
  dsimp only
  rw [eps64BitsSel_eq, ← Rng.advance_add, ← Rng.advance_add]

private theorem v2Seed0_triple_eq : seedExploreTripleSel 0 = (false, false, false) := by decide

theorem v2Seed0_noExplore24 : seedExploresAt2Or4 v2SeedToRng 0 = false := by
  rw [seedExploresAt2Or4_eq_triple, v2Seed0_triple_eq]; rfl

theorem v2Seed0_noExplore26 : seedExploresAt2Or6 v2SeedToRng 0 = false := by
  rw [seedExploresAt2Or6_eq_triple, v2Seed0_triple_eq]; rfl

private theorem foldl_pair_counts_eq (p q : UInt64 → Bool) :
    ∀ (xs : List UInt64) (a b : Nat),
      xs.foldl (fun acc s => (acc.1 + if p s then 1 else 0, acc.2 + if q s then 1 else 0)) (a, b) =
        (a + xs.countP p, b + xs.countP q)
  | [], a, b => by simp
  | x :: rest, a, b => by
    simp only [List.foldl_cons, List.countP_cons, foldl_pair_counts_eq p q rest]
    cases p x <;> cases q x <;> simp <;> omega

private def probeSeedCounts24_26 : Nat × Nat :=
  defaultProbeSeedList.foldl (fun acc s =>
    let t := seedExploreTripleSel s
    (acc.1 + if t.1 || t.2.1 then 1 else 0, acc.2 + if t.1 || t.2.2 then 1 else 0)) (0, 0)

private theorem probeSeedCounts24_26_le :
    probeSeedCounts24_26.1 ≤ 2 ∧ probeSeedCounts24_26.2 ≤ 2 := by
  have hOk : (match probeSeedCounts24_26 with | (a, b) => decide (a ≤ 2) && decide (b ≤ 2)) =
      true := by decide
  rcases h : probeSeedCounts24_26 with ⟨a, b⟩
  rw [h] at hOk
  exact ⟨of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hOk).1,
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hOk).2⟩

private theorem defaultProbeSeedList_countP24_le :
    defaultProbeSeedList.countP (seedExploresAt2Or4 v2SeedToRng) ≤ 2 := by
  have hFun : seedExploresAt2Or4 v2SeedToRng =
      fun s => (seedExploreTripleSel s).1 || (seedExploreTripleSel s).2.1 :=
    funext seedExploresAt2Or4_eq_triple
  have hFold := foldl_pair_counts_eq
    (fun s => (seedExploreTripleSel s).1 || (seedExploreTripleSel s).2.1)
    (fun s => (seedExploreTripleSel s).1 || (seedExploreTripleSel s).2.2)
    defaultProbeSeedList 0 0
  have hEq : probeSeedCounts24_26.1 =
      defaultProbeSeedList.countP (seedExploresAt2Or4 v2SeedToRng) := by
    rw [hFun]; exact (congrArg Prod.fst hFold).trans (Nat.zero_add _)
  rw [← hEq]; exact probeSeedCounts24_26_le.1

private theorem defaultProbeSeedList_countP26_le :
    defaultProbeSeedList.countP (seedExploresAt2Or6 v2SeedToRng) ≤ 2 := by
  have hFun : seedExploresAt2Or6 v2SeedToRng =
      fun s => (seedExploreTripleSel s).1 || (seedExploreTripleSel s).2.2 :=
    funext seedExploresAt2Or6_eq_triple
  have hFold := foldl_pair_counts_eq
    (fun s => (seedExploreTripleSel s).1 || (seedExploreTripleSel s).2.1)
    (fun s => (seedExploreTripleSel s).1 || (seedExploreTripleSel s).2.2)
    defaultProbeSeedList 0 0
  have hEq : probeSeedCounts24_26.2 =
      defaultProbeSeedList.countP (seedExploresAt2Or6 v2SeedToRng) := by
    rw [hFun]; exact (congrArg Prod.snd hFold).trans (Nat.zero_add _)
  rw [← hEq]; exact probeSeedCounts24_26_le.2

private theorem probeSeedList_sum_eq_sel (p : UInt64 → Bool) :
    ∀ xs : List UInt64,
      (xs.map fun s => if p s = true then (1 : ℚ) / 10 else 0).sum =
        (xs.countP p : ℚ) * (1 / 10)
  | [] => by simp
  | a :: rest => by
    simp only [List.map_cons, List.sum_cons, List.countP_cons, probeSeedList_sum_eq_sel p rest]
    cases p a <;> simp; ring

theorem defaultProbeSeedDist_pred_failProb_le (p : UInt64 → Bool)
    (hCnt : defaultProbeSeedList.countP p ≤ 2) :
    defaultProbeSeedDist.failProb (fun s => p s = true) ≤ 1 / 4 := by
  have hSupp : defaultProbeSeedSupport = defaultProbeSeedList.toFinset := by decide
  have hNodup : defaultProbeSeedList.Nodup := by decide
  rw [AcornVerif.Frame2.SeedDist.failProb, Finset.sum_filter]
  have hCongr : (∑ a ∈ defaultProbeSeedDist.support,
      @ite ℚ (p a = true) (Classical.propDecidable _) (defaultProbeSeedDist.weight a) 0) =
      ∑ a ∈ defaultProbeSeedSupport, if p a = true then (1 : ℚ) / 10 else 0 :=
    Finset.sum_congr rfl fun s _ => by dsimp only [defaultProbeSeedDist]; split_ifs <;> rfl
  refine le_trans (le_of_eq hCongr) ?_
  rw [hSupp, List.sum_toFinset _ hNodup, probeSeedList_sum_eq_sel]
  have hCntQ : ((defaultProbeSeedList.countP p : Nat) : ℚ) ≤ 2 := by exact_mod_cast hCnt
  exact le_trans (mul_le_mul_of_nonneg_right hCntQ (by norm_num)) (by norm_num)

theorem defaultProbeSeedDist_pred_expect_le (p : UInt64 → Bool)
    (hCnt : defaultProbeSeedList.countP p ≤ 2) :
    defaultProbeSeedDist.expect (fun s => if p s then (1 : ℚ) else 0) ≤ 1 / 4 := by
  have hEq : defaultProbeSeedDist.expect (fun s => if p s then (1 : ℚ) else 0) =
      defaultProbeSeedDist.failProb (fun s => p s = true) := by
    unfold AcornVerif.Frame2.SeedDist.expect AcornVerif.Frame2.SeedDist.failProb
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro s _
    by_cases h : p s = true <;> simp [h]
  rw [hEq]; exact defaultProbeSeedDist_pred_failProb_le p hCnt

theorem defaultProbeSeedDist_v2_failProb24_le :
    defaultProbeSeedDist.failProb (fun s => seedExploresAt2Or4 v2SeedToRng s = true) ≤ 1 / 4 :=
  defaultProbeSeedDist_pred_failProb_le (seedExploresAt2Or4 v2SeedToRng)
    defaultProbeSeedList_countP24_le

theorem defaultProbeSeedDist_v2_expect24_le :
    defaultProbeSeedDist.expect
      (fun s => if seedExploresAt2Or4 v2SeedToRng s then (1 : ℚ) else 0) ≤ 1 / 4 :=
  defaultProbeSeedDist_pred_expect_le (seedExploresAt2Or4 v2SeedToRng)
    defaultProbeSeedList_countP24_le

theorem defaultProbeSeedDist_v2_failProb26_le :
    defaultProbeSeedDist.failProb (fun s => seedExploresAt2Or6 v2SeedToRng s = true) ≤ 1 / 4 :=
  defaultProbeSeedDist_pred_failProb_le (seedExploresAt2Or6 v2SeedToRng)
    defaultProbeSeedList_countP26_le

theorem defaultProbeSeedDist_v2_expect26_le :
    defaultProbeSeedDist.expect
      (fun s => if seedExploresAt2Or6 v2SeedToRng s then (1 : ℚ) else 0) ≤ 1 / 4 :=
  defaultProbeSeedDist_pred_expect_le (seedExploresAt2Or6 v2SeedToRng)
    defaultProbeSeedList_countP26_le

private theorem step_uniform_projection_exists_of {maxTokens maxScalars signalCount : Nat}
    (state : State probeCfg) (obs : StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : ActionMask probeCfg.maxActions)
    (signals : Vector Binary32 signalCount)
    (fwd : ForwardOutput probeCfg)
    (hFwd : fwd = (encodeAndForwardCosted probeCfg state obs).val)
    (hookVals : Option (Vector Binary32 probeCfg.maxActions.word.toNat))
    (hHook : hookVals = (defaultActionBonusCosted probeCfg state.planner fwd.zLatent mask).val)
    (sarsaVals : Vector Binary32 probeCfg.maxActions.word.toNat)
    (hSarsa : sarsaVals = (state.control.predictAllCosted fwd.controlFeats).val)
    (planVals : Vector Binary32 probeCfg.maxActions.word.toNat)
    (hPlan : planVals = (plannerActionValuesCosted probeCfg state.planner fwd.zLatent).val)
    (blendedVals : Vector Binary32 probeCfg.maxActions.word.toNat)
    (hBlend : blendedVals = (blendActionValuesCosted sarsaVals planVals hookVals).val)
    (sel : ActionSelection probeCfg.maxActions × Rng.Xoshiro256)
    (hSel : sel = selectMaskedAction blendedVals mask state.control.epsilon
      probeCfg.sarsaCfg.targetEpsilon state.controlRng.val)
    (tgt : UnitProb)
    (hTgt : tgt = (sarsaTargetProbRawCosted sarsaVals mask
      probeCfg.sarsaCfg.targetEpsilon sel.1.action).val) :
    ∃ (fwd' : ForwardOutput probeCfg)
      (hook' : Option (Vector Binary32 probeCfg.maxActions.word.toNat))
      (sarsa' plan' blend' : Vector Binary32 probeCfg.maxActions.word.toNat)
      (sel' : ActionSelection probeCfg.maxActions × Rng.Xoshiro256)
      (tgt' : UnitProb)
      (inp' : ControlStepInput probeCfg.controlDim probeCfg.maxActions),
      fwd' = (encodeAndForwardCosted probeCfg state obs).val ∧
      hook' = (defaultActionBonusCosted probeCfg state.planner fwd'.zLatent mask).val ∧
      sarsa' = (state.control.predictAllCosted fwd'.controlFeats).val ∧
      plan' = (plannerActionValuesCosted probeCfg state.planner fwd'.zLatent).val ∧
      blend' = (blendActionValuesCosted sarsa' plan' hook').val ∧
      sel' = selectMaskedAction blend' mask state.control.epsilon
        probeCfg.sarsaCfg.targetEpsilon state.controlRng.val ∧
      tgt' = (sarsaTargetProbRawCosted sarsa' mask probeCfg.sarsaCfg.targetEpsilon
        sel'.1.action).val ∧
      inp'.features = fwd'.controlFeats ∧
      inp'.reward = reward ∧
      (step probeCfg state obs reward mask signals).1 = sel'.1.action ∧
      (step probeCfg state obs reward mask signals).2.1.control = (state.control.step inp').1 ∧
      (step probeCfg state obs reward mask signals).2.1.controlRng.val = sel'.2 ∧
      (step probeCfg state obs reward mask signals).2.1.prevStep =
        some ⟨fwd'.rtuFeatsFinite, fwd'.zLatent, sel'.1.action, sel'.1.behaviorProb, tgt',
          v2OptionTargetProbs probeCfg mask sel'.1.action⟩ ∧
      (state.prevStep = none → (step probeCfg state obs reward mask signals).2.1.trunk =
        state.trunk) := by
  have hP := step_uniform_projection_of probeCfg state obs reward mask signals
    fwd hFwd.symm hookVals hHook.symm sarsaVals hSarsa.symm planVals hPlan.symm
    blendedVals hBlend.symm sel hSel.symm tgt hTgt.symm
  exact ⟨fwd, hookVals, sarsaVals, planVals, blendedVals, sel, tgt,
    { features := fwd.controlFeats, mask := mask, action := sel.1.action, reward := reward,
      gamma := probeCfg.sarsaCfg.td.gamma.value, targetProb := tgt.value,
      behaviorProb := sel.1.behaviorProb.value },
    hFwd, hHook, hSarsa, hPlan, hBlend, hSel, hTgt, rfl, rfl,
    hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.2⟩

theorem step_uniform_projection_exists {maxTokens maxScalars signalCount : Nat}
    (state : State probeCfg) (obs : StructuredObs maxTokens maxScalars)
    (reward : Binary32) (mask : ActionMask probeCfg.maxActions)
    (signals : Vector Binary32 signalCount) :
    ∃ (fwd : ForwardOutput probeCfg)
      (hook : Option (Vector Binary32 probeCfg.maxActions.word.toNat))
      (sarsa plan blend : Vector Binary32 probeCfg.maxActions.word.toNat)
      (sel : ActionSelection probeCfg.maxActions × Rng.Xoshiro256)
      (tgt : UnitProb)
      (inp : ControlStepInput probeCfg.controlDim probeCfg.maxActions),
      fwd = (encodeAndForwardCosted probeCfg state obs).val ∧
      hook = (defaultActionBonusCosted probeCfg state.planner fwd.zLatent mask).val ∧
      sarsa = (state.control.predictAllCosted fwd.controlFeats).val ∧
      plan = (plannerActionValuesCosted probeCfg state.planner fwd.zLatent).val ∧
      blend = (blendActionValuesCosted sarsa plan hook).val ∧
      sel = selectMaskedAction blend mask state.control.epsilon
        probeCfg.sarsaCfg.targetEpsilon state.controlRng.val ∧
      tgt = (sarsaTargetProbRawCosted sarsa mask probeCfg.sarsaCfg.targetEpsilon
        sel.1.action).val ∧
      inp.features = fwd.controlFeats ∧
      inp.reward = reward ∧
      (step probeCfg state obs reward mask signals).1 = sel.1.action ∧
      (step probeCfg state obs reward mask signals).2.1.control = (state.control.step inp).1 ∧
      (step probeCfg state obs reward mask signals).2.1.controlRng.val = sel.2 ∧
      (step probeCfg state obs reward mask signals).2.1.prevStep =
        some ⟨fwd.rtuFeatsFinite, fwd.zLatent, sel.1.action, sel.1.behaviorProb, tgt,
          v2OptionTargetProbs probeCfg mask sel.1.action⟩ ∧
      (state.prevStep = none → (step probeCfg state obs reward mask signals).2.1.trunk =
        state.trunk) :=
  step_uniform_projection_exists_of state obs reward mask signals
    _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

theorem step_some_transitions_exists {maxTokens maxScalars signalCount : Nat}
    (state : State probeCfg) (prev : PrevStep probeCfg) (hSome : state.prevStep = some prev)
    (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask probeCfg.maxActions) (signals : Vector Binary32 signalCount) :
    ∃ (tdErr : Binary32) (trEv : TrackEvent probeCfg.plannerConfig.model.optionCount),
      (step probeCfg state obs reward mask signals).2.1.rtuParams =
        (updateTrunkAndRtuCosted probeCfg state prev tdErr).val.1 ∧
      (step probeCfg state obs reward mask signals).2.1.trunk =
        (updateTrunkAndRtuCosted probeCfg state prev tdErr).val.2 ∧
      (step probeCfg state obs reward mask signals).2.1.rtuState =
        (encodeAndForwardCosted probeCfg state obs).val.nextRtuState ∧
      (step probeCfg state obs reward mask signals).2.1.planner =
        (smdpLearnAndPlan state.planner (v2OptionPolicy probeCfg mask)
          { prevLatent := prev.latent
            action := prev.action
            reward := Bounded32.project rewardRange reward
            nextLatent := (encodeAndForwardCosted probeCfg state obs).val.zLatent
            behaviorProb := prev.behaviorProb
            targetProb := prev.targetProb
            optionTargetProbs := prev.optionTargetProbs
            optionTermProbs := v2OptionTermProbs probeCfg
            optionNextPolicies := v2OptionNextPolicies probeCfg mask
              (encodeAndForwardCosted probeCfg state obs).val.zLatent
            gvfTargetProbs := Vector.replicate 4 prev.targetProb
            externalCumulants := (extractExternalCumulantsCosted probeCfg signals).val
            trackEvent := trEv }).1 := by
  have hS := step_some_transitions probeCfg state prev hSome obs reward mask signals
  obtain ⟨trEv, hPl⟩ := hS.2
  have hRP := step_rtuParams_some probeCfg state prev hSome obs reward mask signals
  have hRS := step_rtuState_eq probeCfg state obs reward mask signals
  exact ⟨_, trEv, hRP, hS.1, hRS, hPl⟩

end AcornVerif.V2.AgentV2PerceivingFrame2Select
