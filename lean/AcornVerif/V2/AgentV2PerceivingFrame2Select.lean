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

private theorem q_nat_le (a b : Nat) (h : Nat.ble a b = true) : (a : ℚ) ≤ (b : ℚ) :=
  Nat.cast_le.mpr (Nat.le_of_ble_eq_true h)

private theorem q_nat_pos (a : Nat) (h : Nat.ble 1 a = true) : (0 : ℚ) < (a : ℚ) :=
  Nat.cast_pos.mpr (Nat.le_of_ble_eq_true h)

private theorem q_div_pos (a b : Nat) (ha : Nat.ble 1 a = true) (hb : Nat.ble 1 b = true) :
    (0 : ℚ) < (a : ℚ) / (b : ℚ) :=
  div_pos (q_nat_pos a ha) (q_nat_pos b hb)

private theorem q_div_nonneg (a b : Nat) : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ) :=
  div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)

private theorem q_div_le_div (a b c d : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true)
    (h : Nat.ble (a * d) (c * b) = true) : (a : ℚ) / (b : ℚ) ≤ (c : ℚ) / (d : ℚ) := by
  rw [div_le_div_iff₀ (q_nat_pos b hb) (q_nat_pos d hd), ← Nat.cast_mul, ← Nat.cast_mul]
  exact q_nat_le _ _ h

private theorem q_nat_add_eq (a b c : Nat) (h : a + b = c) : (a : ℚ) + (b : ℚ) = (c : ℚ) := by
  rw [← Nat.cast_add, h]

private theorem q_nat_mul_eq (a b c : Nat) (h : a * b = c) : (a : ℚ) * (b : ℚ) = (c : ℚ) := by
  rw [← Nat.cast_mul, h]

private theorem q_div_add_div_le (a b c d e f : Nat)
    (hb : Nat.ble 1 b = true) (hd : Nat.ble 1 d = true) (hf : Nat.ble 1 f = true)
    (h : Nat.ble ((a * d + b * c) * f) (e * (b * d)) = true) :
    (a : ℚ) / (b : ℚ) + (c : ℚ) / (d : ℚ) ≤ (e : ℚ) / (f : ℚ) := by
  have hb0 := q_nat_pos b hb
  have hd0 := q_nat_pos d hd
  rw [div_add_div _ _ hb0.ne' hd0.ne',
    div_le_div_iff₀ (mul_pos hb0 hd0) (q_nat_pos f hf)]
  rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul,
    ← Nat.cast_mul]
  exact q_nat_le _ _ h

private theorem q_pos_zpow_neg_eq (m n : Nat) (k : Nat) (h : m = n * 2 ^ k) :
    (1 : ℚ) * (m : ℚ) * (2 : ℚ) ^ (-(k : Int)) = (n : ℚ) := by
  rw [one_mul, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    div_eq_iff (pow_ne_zero k two_ne_zero), h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

private theorem q_neg_zpow_neg_eq (m n : Nat) (k : Nat) (h : m = n * 2 ^ k) :
    (-1 : ℚ) * (m : ℚ) * (2 : ℚ) ^ (-(k : Int)) = -(n : ℚ) := by
  rw [neg_one_mul, neg_mul, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    neg_inj, div_eq_iff (pow_ne_zero k two_ne_zero), h, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

def perceivingProbeInterface : PolyInterface := ⟨⟨2, by decide⟩, 1, 0, 0⟩

def perceivingProbeWireInterface : WireInterface :=
  ⟨perceivingProbeInterface, by decide, by decide, by decide, by decide⟩

theorem perceivingProbeCfg_eq_probeCfg :
    AgentConfig.forWire perceivingProbeWireInterface = probeCfg := rfl

def perceivingCueToken : Features.SensorWord := ⟨0, 0⟩

def singletonMask2 (a : Fin probeCfg.maxActions.word.toNat) : ActionMask probeCfg.maxActions where
  allowed := Vector.ofFn fun b => decide (b = a)
  nonempty := ⟨a, by
    change (Vector.ofFn fun b => decide (b = a))[a.val]'a.isLt = true
    rw [Vector.getElem_ofFn]; exact decide_eq_true rfl⟩

theorem legalActions_singletonMask2 (a : Fin probeCfg.maxActions.word.toNat) :
    legalActions (singletonMask2 a) = [a] := by
  rw [legalActions_def]
  rcases a with ⟨v, hv⟩
  have hv2 : v < 2 := hv
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> rfl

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
      let j := π.invFun ⟨i, hi⟩
      change (Vector.ofFn fun b => decide (b = π.invFun a))[j.val]'j.isLt =
        decide (⟨i, hi⟩ = a)
      rw [Vector.getElem_ofFn, Fin.eta]
      by_cases hA : (⟨i, hi⟩ : Fin probeCfg.maxActions.word.toNat) = a
      · rw [decide_eq_true (congrArg π.invFun hA), decide_eq_true hA]
      · have hNe : j ≠ π.invFun a := fun hE =>
          hA ((π.right_inv ⟨i, hi⟩).symm.trans ((congrArg π.toFun hE).trans (π.right_inv a)))
        rw [decide_eq_false hNe, decide_eq_false hA]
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

theorem b32_30_finite : b32_30.Finite := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)
theorem b32_neg30_finite : b32_neg30.Finite := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)
theorem b32_16_finite : b32_16.Finite := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)
theorem b32_neg16_finite : b32_neg16.Finite := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)
theorem b32_negOne_finite : Binary32.one.negate.Finite :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

theorem b32_30_num : numerical32 b32_30 = 30 :=
  q_pos_zpow_neg_eq 15728640 30 19 rfl

theorem b32_neg30_num : numerical32 b32_neg30 = -30 :=
  q_neg_zpow_neg_eq 15728640 30 19 rfl

theorem b32_16_num : numerical32 b32_16 = 16 :=
  q_pos_zpow_neg_eq 8388608 16 19 rfl

theorem b32_neg16_num : numerical32 b32_neg16 = -16 :=
  q_neg_zpow_neg_eq 8388608 16 19 rfl

theorem b32_negOne_num : numerical32 Binary32.one.negate = -1 :=
  q_neg_zpow_neg_eq 8388608 1 23 rfl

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

private theorem maskedActionProb_singleton_of_bits (eps : Bounded32 Acorn.Poly.unitInterval)
    (w : Binary32) (hw : eps.value = w)
    (hval : (Bounded32.project Acorn.Poly.unitInterval
      (Conversion.narrow (((Conversion.widen w).div (Binary64.ofUInt64 1)).add
        (((Binary64.ofUInt64 1).sub (Conversion.widen w)).div
          (Binary64.ofUInt64 1))))).value = Binary32.one) :
    maskedActionProb eps 1 1 true true = oneUnit := by
  have hVal : (maskedActionProb eps 1 1 true true).value = oneUnit.value := by
    unfold maskedActionProb oneUnit
    dsimp only
    rw [hw]
    exact hval
  cases hL : maskedActionProb eps 1 1 true true with
  | mk vL pL =>
    cases hR : oneUnit with
    | mk vR pR =>
      rw [hL, hR] at hVal
      dsimp only at hVal
      subst hVal
      rfl

private theorem maskedActionProb_init_singleton :
    maskedActionProb defaultSarsaConfig.initialEpsilon 1 1 true true = oneUnit :=
  maskedActionProb_singleton_of_bits defaultSarsaConfig.initialEpsilon
    defaultInitialEpsilon32 defaultSarsaConfig_initialEpsilon_eq rfl

private theorem defaultTargetEpsilon_eq :
    defaultSarsaConfig.targetEpsilon.value = ⟨Acorn.Constants.exploreRate1e2Bits⟩ := rfl

private theorem maskedActionProb_tgt_singleton :
    maskedActionProb defaultSarsaConfig.targetEpsilon 1 1 true true = oneUnit :=
  maskedActionProb_singleton_of_bits defaultSarsaConfig.targetEpsilon
    ⟨Acorn.Constants.exploreRate1e2Bits⟩ defaultTargetEpsilon_eq rfl

private theorem reservoir_singleton2 (a pick : Fin probeCfg.maxActions.word.toNat)
    (rng : Rng.Xoshiro256) :
    (reservoirCosted [a] 0 pick rng).val.1 = a := by
  simp only [reservoirCosted, CostedWith.charge_val, CostedWith.op_val]
  have hLt : (rng.nextBelow (Word.Count.ofWord 1)).1.val.toNat < 1 :=
    (rng.nextBelow (Word.Count.ofWord 1)).1.property
  have hEq0 : (rng.nextBelow (Word.Count.ofWord 1)).1.val = 0 :=
    UInt64.toNat.inj (Nat.lt_one_iff.mp hLt)
  change (if ((rng.nextBelow (Word.Count.ofWord 1)).1.val == 0) = true then a else pick) = a
  rw [hEq0]
  rfl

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
  have hFin : tieWindow.Finite := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)
  have hVal : numerical32 tieWindow = ((8796093 : Nat) : ℚ) * (2 : ℚ) ^ (-(43 : Int)) := by
    change (1 : ℚ) * ((8796093 : Nat) : ℚ) * (2 : ℚ) ^ (-(43 : Int)) = _
    rw [one_mul]
  refine ⟨hFin, ?_, ?_⟩
  · rw [hVal]
    exact mul_pos (q_nat_pos 8796093 rfl) (zpow_pos zero_lt_two (-43 : Int))
  · rw [hVal, show -(43 : Int) = -((43 : Nat) : Int) from rfl, zpow_neg, zpow_natCast,
      ← div_eq_mul_inv, show (2 : ℚ) ^ (43 : Nat) = ((2 ^ 43 : Nat) : ℚ) from by
        rw [Nat.cast_pow, Nat.cast_ofNat]]
    exact q_div_le_div 8796093 (2 ^ 43) 2 1000000 rfl rfl rfl

private theorem fmt32_exp_sel : 1 < Format.binary32.exponentBits :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

private theorem fmt32_fits7_sel :
    ((7 : Int) + Format.binary32.exponentBias +
      Format.binary32.mantissaBitsWithoutImplicit).toNat + 1 <
      2 ^ Format.binary32.exponentBits :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)

private theorem q_pow2_6 : (2 : ℚ) ^ (6 : Int) = 64 := by
  change (2 : ℚ) ^ ((6 : Nat) : Int) = ((64 : Nat) : ℚ)
  rw [zpow_natCast, ← Nat.cast_ofNat, ← Nat.cast_pow]; rfl

private theorem q_pow2_7 : (2 : ℚ) ^ (7 : Int) = 128 := by
  change (2 : ℚ) ^ ((7 : Nat) : Int) = ((128 : Nat) : ℚ)
  rw [zpow_natCast, ← Nat.cast_ofNat, ← Nat.cast_pow]; rfl

private theorem q_sub_dyadic_err_le_one :
    (2 : ℚ) ^ (max (6 + 1 - (Format.binary32.mantissaBits : Int))
      Format.binary32.minExponent) / 2 ≤ 1 := by
  change (2 : ℚ) ^ (-((17 : Nat) : Int)) / 2 ≤ 1
  rw [zpow_neg, zpow_natCast, div_le_iff₀ zero_lt_two, one_mul, inv_le_iff_one_le_mul₀
    (pow_pos zero_lt_two 17)]
  exact le_trans one_le_two (le_mul_of_one_le_right zero_le_two (one_le_pow₀ one_le_two))

private theorem b32_sub_finite_sel (x y : Binary32) (hx : x.Finite) (hy : y.Finite)
    (hB : |numerical32 x - numerical32 y| ≤ 64) : (x.sub y).Finite := by
  have hNx : ModelNormalized Format.binary32 (decoded32 x) :=
    (model_unpack_format Format.binary32 fmt32_exp_sel x.bits.toBitVec
      ((model_decoded32_finite x).mpr hx)).1
  have hNy : ModelNormalized Format.binary32 (decoded32 y) :=
    (model_unpack_format Format.binary32 fmt32_exp_sel y.bits.toBitVec
      ((model_decoded32_finite y).mpr hy)).1
  have hOp := model_sub_dyadic_local Format.binary32 (decoded32 x) (decoded32 y) hNx hNy 6
    (by rw [q_pow2_6]; exact hB)
  have hErr : |unpackedValue (Float.Model.UnpackedFloat.sub Format.binary32
      (decoded32 x) (decoded32 y)) - (numerical32 x - numerical32 y)| ≤ 1 :=
    le_trans hOp.2 q_sub_dyadic_err_le_one
  have hFits : ModelFits Format.binary32
      (Float.Model.UnpackedFloat.sub Format.binary32 (decoded32 x) (decoded32 y)) :=
    model_fits_of_value_bound Format.binary32 _ (model_normalized_finite _ _ hOp.1) 7
      fmt32_fits7_sel (by
        rw [q_pow2_7]
        exact le_trans (q_abs_le_of_sub_sel hErr hB)
          (by
            have h65 : (64 : ℚ) + 1 = 65 := q_nat_add_eq 64 1 65 rfl
            rw [h65]; exact q_nat_le 65 128 rfl))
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

private theorem q_sub_tie_err_bound {a : ℚ} (ha : a ≤ 17) :
    a / (16777216 : ℚ) + (1 : ℚ) / (2 : ℚ) ^ (150 : Nat) ≤ 2 / 1000000 := by
  have h1 : a / (16777216 : ℚ) ≤ (17 : ℚ) / (16777216 : ℚ) :=
    div_le_div_of_nonneg_right ha (q_nat_pos 16777216 rfl).le
  have h2 : (1 : ℚ) / (2 : ℚ) ^ (150 : Nat) ≤ (1 : ℚ) / (10000000 : ℚ) := by
    rw [show (2 : ℚ) ^ (150 : Nat) = ((2 ^ 150 : Nat) : ℚ) from by
      rw [Nat.cast_pow, Nat.cast_ofNat]]
    exact q_div_le_div 1 (2 ^ 150) 1 10000000 rfl rfl rfl
  exact le_trans (add_le_add h1 h2)
    (q_div_add_div_le 17 16777216 1 10000000 2 1000000 rfl rfl rfl rfl)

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
  let act0 : Fin probeCfg.maxActions.word.toNat := ⟨0, Nat.zero_lt_two⟩
  let act1 : Fin probeCfg.maxActions.word.toNat := ⟨1, Nat.one_lt_two⟩
  have hLegalAll : legalActions (ActionMask.all probeCfg.maxActions) = [act0, act1] := by
    rw [legalActions_def]; rfl
  have hTie : b32LessOrEqual ((vals.get win).sub tieWindow) (vals.get win) = true ∧
      b32LessOrEqual ((vals.get win).sub tieWindow) (vals.get (otherFin2 win)) = false := by
    have hAbsSub : |numerical32 (vals.get win) - numerical32 tieWindow| ≤ 17 := by
      have hTieAbs : |numerical32 tieWindow| ≤ 2 / 1000000 := by
        rw [abs_of_pos hTieB.2.1]; exact hTieB.2.2
      have h16 : (16 : ℚ) + (2 : ℚ) / 1000000 ≤ 17 := by
        rw [show (16 : ℚ) = (16 : ℚ) / (1 : ℚ) from (div_one _).symm,
          show (17 : ℚ) = (17 : ℚ) / (1 : ℚ) from (div_one _).symm]
        exact q_div_add_div_le 16 1 2 1000000 17 1 rfl rfl rfl rfl
      exact le_trans (abs_sub _ _) (le_trans (add_le_add hWinAbs hTieAbs) h16)
    have hSubF := b32_sub_finite_sel (vals.get win) tieWindow hWinF hTieB.1
      (le_trans hAbsSub (q_nat_le 17 64 rfl))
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
        le_trans hSubRel (q_sub_tie_err_bound hAbsSub)
      have hSubGe : numerical32 (vals.get win) - 4 / 1000000 ≤
          numerical32 ((vals.get win).sub tieWindow) := by
        have h1 : numerical32 (vals.get win) - numerical32 tieWindow - 2 / 1000000 ≤
            numerical32 ((vals.get win).sub tieWindow) := by
          rw [← neg_add_eq_sub]; exact le_sub_iff_add_le.mp (abs_le.mp hErr2).1
        have h2 := sub_le_sub_right (sub_le_sub_left hTieB.2.2 (numerical32 (vals.get win)))
          (2 / 1000000)
        have hEq : numerical32 (vals.get win) - 2 / 1000000 - 2 / 1000000 =
            numerical32 (vals.get win) - 4 / 1000000 := by
          have h4 : (2 : ℚ) + 2 = 4 := q_nat_add_eq 2 2 4 rfl
          rw [sub_sub, ← add_div, h4]
        rw [hEq] at h2
        exact le_trans h2 h1
      have hOthLt : numerical32 (vals.get (otherFin2 win)) <
          numerical32 (vals.get win) - 4 / 1000000 := by
        have h1 : numerical32 (vals.get (otherFin2 win)) + 1 / 1000000 ≤
            numerical32 (vals.get win) - 4 / 1000000 := by
          refine le_sub_iff_add_le.mpr ?_
          rw [add_assoc]
          exact le_trans (add_le_add le_rfl
            (q_div_add_div_le 1 1000000 4 1000000 1 200000 rfl rfl rfl rfl)) hGap
        exact lt_of_lt_of_le (lt_add_of_pos_right _ (q_div_pos 1 1000000 rfl rfl)) h1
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
        exact decide_eq_false (not_lt.mpr
          (le_trans (le_add_of_nonneg_right (q_div_nonneg 1 200000)) hGap))
      simp only [Binary32.finite_not_nan _ hWinF, hSelf, hNLt, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil, hTie.1, hTie.2, hW]
      rfl
    · have hO : otherFin2 win = act0 := by rw [hW]; rfl
      rw [hO] at hTie hOthF hGap; rw [hW] at hTie hWinF hGap
      have hSelf : (vals.get act0).less (vals.get act0) = false := by
        rw [numerical32_less _ _ hOthF hOthF]; exact decide_eq_false (lt_irrefl _)
      have hLt : (vals.get act0).less (vals.get act1) = true := by
        rw [numerical32_less _ _ hOthF hWinF]
        exact decide_eq_true (lt_of_lt_of_le (lt_add_of_pos_right _ (q_div_pos 1 200000 rfl rfl))
          hGap)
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

private theorem q_half_nonneg : (0 : ℚ) ≤ (1 : ℚ) / 2 := q_div_nonneg 1 2

private theorem q_halfSum_prod_err {p s x : ℚ}
    (h1 : |p - (1 / 2 : ℚ) * s| ≤ 1 / 137438953472) (h2 : |s - x| ≤ 1 / 10000000) :
    |p - (1 / 2 : ℚ) * x| ≤ 1 / 1000000 := by
  have hId : p - (1 / 2 : ℚ) * x = (p - (1 / 2 : ℚ) * s) + (1 / 2 : ℚ) * (s - x) := by
    rw [mul_sub, sub_add_sub_cancel]
  rw [hId]
  have hTri := abs_add_le (p - (1 / 2 : ℚ) * s) ((1 / 2 : ℚ) * (s - x))
  rw [abs_mul, abs_of_nonneg q_half_nonneg] at hTri
  have hMul : (1 / 2 : ℚ) * (1 / 10000000 : ℚ) = (1 : ℚ) / 20000000 := by
    have h20 : (2 : ℚ) * 10000000 = 20000000 := q_nat_mul_eq 2 10000000 20000000 rfl
    rw [div_mul_div_comm, one_mul, h20]
  refine le_trans hTri (le_trans (add_le_add h1 (mul_le_mul_of_nonneg_left h2 q_half_nonneg)) ?_)
  rw [hMul]
  exact q_div_add_div_le 1 137438953472 1 20000000 1 1000000 rfl rfl rfl rfl

private theorem ulp_bin32_pow4_le_sel :
    ulp Format.binary32 ((2 : ℝ) ^ (4 : Int)) ≤ (2 : ℝ) ^ (-19 : Int) := by
  rw [ulp_zpow]
  have hExp : Format.binary32.targetExponent (4 + 1) = -19 := rfl
  rw [hExp]

private theorem b64_narrow_err_4_sel (y : Binary64) (hy : y.Finite) (hB : |numerical64 y| ≤ 4) :
    (Conversion.narrow y).Finite ∧
      |numerical32 (Conversion.narrow y) - numerical64 y| ≤ 1 / 1000000 := by
  have hNarF : (Conversion.narrow y).Finite :=
    narrow_finite_of_abs_le y hy (le_trans hB (q_nat_le 4 65536 rfl))
  have hNarR := narrow_roundNearestEven y hy hNarF
  have hUlp : ulp Format.binary32 (numerical64 y : ℝ) ≤ (2 : ℝ) ^ (-19 : Int) := by
    rw [← ulp_abs]
    have h16 : |(numerical64 y : ℝ)| ≤ (2 : ℝ) ^ (4 : Int) := by
      have hR : |(numerical64 y : ℝ)| ≤ ((16 : ℚ) : ℝ) := by
        rw [← Rat.cast_abs]; exact (Rat.cast_le (K := ℝ)).mpr (le_trans hB (q_nat_le 4 16 rfl))
      have hC : ((16 : ℚ) : ℝ) = (2 : ℝ) ^ (4 : Int) := by
        change ((2 ^ 4 : Nat) : ℝ) = (2 : ℝ) ^ ((4 : Nat) : Int)
        rw [zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      rwa [hC] at hR
    exact le_trans (ulp_mono Format.binary32 (abs_nonneg _) h16) ulp_bin32_pow4_le_sel
  have hNarErrR : |(numerical32 (Conversion.narrow y) : ℝ) - (numerical64 y : ℝ)| ≤
      ((1 / 1000000 : ℚ) : ℝ) := by
    rw [hNarR]
    have hBoundQ : (2 : ℚ) ^ (-19 : Int) / 2 ≤ 1 / 1000000 := by
      rw [show (-19 : Int) = -((19 : Nat) : Int) from rfl, zpow_neg, zpow_natCast,
        div_eq_mul_inv, ← mul_inv, ← pow_succ, show (2 : ℚ) ^ (20 : Nat) = ((2 ^ 20 : Nat) : ℚ)
          from by rw [Nat.cast_pow, Nat.cast_ofNat], ← one_div]
      exact q_div_le_div 1 (2 ^ 20) 1 1000000 rfl rfl rfl
    have hBoundR : (2 : ℝ) ^ (-19 : Int) / 2 ≤ ((1 / 1000000 : ℚ) : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hBoundQ
      simpa only [Rat.cast_div, Rat.cast_zpow, Rat.cast_ofNat] using h
    exact le_trans (roundNearestEven_half_ulp Format.binary32 (numerical64 y : ℝ))
      (le_trans (div_le_div_of_nonneg_right hUlp zero_le_two) hBoundR)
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
    le_trans (abs_add_le _ _)
      (le_trans (add_le_add hSAbs hPAbs) (le_of_eq (q_nat_add_eq 1 5 6 rfl)))
  have hSumAbs : |numerical64 (Conversion.widen qSarsa) +
      numerical64 (Conversion.widen qPlan)| ≤ 6 := by rw [hWSN, hWPN]; exact hExactSumAbs
  have hAdd := binary64_add_finite_error _ _ hWSF hWPF (le_trans hSumAbs (q_nat_le 6 65536 rfl))
  have hAddErr : |numerical64 sum64 - (numerical32 qSarsa + numerical32 qPlan)| ≤
      1 / 10000000 := by
    have hE := hAdd.2; rw [hWSN, hWPN] at hE
    exact le_trans hE (q_div_le_div 1 137438953472 1 10000000 rfl rfl rfl)
  have hSumB : |numerical64 sum64| ≤ 7 := by
    refine le_trans (q_abs_le_of_sub_sel hAddErr hExactSumAbs) ?_
    rw [show (6 : ℚ) = (6 : ℚ) / (1 : ℚ) from (div_one _).symm,
      show (7 : ℚ) = (7 : ℚ) / (1 : ℚ) from (div_one _).symm]
    exact q_div_add_div_le 6 1 1 10000000 7 1 rfl rfl rfl rfl
  have hMul := binary64_mul_finite_error half64 sum64 b64_half_fin hAdd.1 (by
    rw [b64_half_num, abs_mul, abs_of_nonneg q_half_nonneg]
    refine le_trans (mul_le_mul_of_nonneg_left hSumB q_half_nonneg) ?_
    rw [one_div_mul_eq_div]
    have h131 : (65536 : ℚ) * 2 = 131072 := q_nat_mul_eq 65536 2 131072 rfl
    exact (div_le_iff₀ zero_lt_two).mpr (h131.symm ▸ q_nat_le 7 131072 rfl))
  set prod := half64.mul sum64
  have hProdErr : |numerical64 prod - (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan)| ≤
      1 / 1000000 :=
    q_halfSum_prod_err (b64_half_num ▸ hMul.2) hAddErr
  have hHalfExact : |(1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan)| ≤ 3 := by
    rw [abs_mul, abs_of_nonneg q_half_nonneg]
    exact le_trans (mul_le_mul_of_nonneg_left hExactSumAbs q_half_nonneg)
      (by
        rw [one_div_mul_eq_div]
        exact (div_le_iff₀ zero_lt_two).mpr (le_of_eq (q_nat_mul_eq 3 2 6 rfl).symm))
  have hProdAbs : |numerical64 prod| ≤ 4 := by
    refine le_trans (q_abs_le_of_sub_sel hProdErr hHalfExact) ?_
    rw [show (3 : ℚ) = (3 : ℚ) / (1 : ℚ) from (div_one _).symm,
      show (4 : ℚ) = (4 : ℚ) / (1 : ℚ) from (div_one _).symm]
    exact q_div_add_div_le 3 1 1 1000000 4 1 rfl rfl rfl rfl
  have hNar := b64_narrow_err_4_sel prod hMul.1 hProdAbs
  have hTotalErr : |numerical32 (Conversion.narrow prod) -
      (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan)| ≤ 2 / 1000000 := by
    have hTri := abs_add_le (numerical32 (Conversion.narrow prod) - numerical64 prod)
      (numerical64 prod - (1 / 2 : ℚ) * (numerical32 qSarsa + numerical32 qPlan))
    rw [sub_add_sub_cancel] at hTri
    exact le_trans hTri (le_trans (add_le_add hNar.2 hProdErr)
      (by
        have h2 : (1 : ℚ) + 1 = 2 := q_nat_add_eq 1 1 2 rfl
        rw [← add_div, h2]))
  refine ⟨hNar.1, ?_, hTotalErr⟩
  refine le_trans (q_abs_le_of_sub_sel hNar.2 hProdAbs) ?_
  rw [show (4 : ℚ) = (4 : ℚ) / (1 : ℚ) from (div_one _).symm,
    show (16 : ℚ) = (16 : ℚ) / (1 : ℚ) from (div_one _).symm]
  exact q_div_add_div_le 4 1 1 1000000 16 1 rfl rfl rfl rfl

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
      have h2S : -S - S = -(2 * S) := by rw [two_mul, neg_add, sub_eq_add_neg]
      rwa [h2S] at h
    have hTot : (1 / 20000 : ℚ) ≤ (numerical32 (sarsaVals.get win) +
        numerical32 (planVals.get win)) -
        (numerical32 (sarsaVals.get (otherFin2 win)) +
          numerical32 (planVals.get (otherFin2 win))) := by
      have hRe : (numerical32 (sarsaVals.get win) + numerical32 (planVals.get win)) -
          (numerical32 (sarsaVals.get (otherFin2 win)) +
            numerical32 (planVals.get (otherFin2 win))) =
          (numerical32 (sarsaVals.get win) - numerical32 (sarsaVals.get (otherFin2 win))) +
          (numerical32 (planVals.get win) - numerical32 (planVals.get (otherFin2 win))) := by
        rw [add_sub_add_comm]
      rw [hRe]
      have hG : (1 / 20000 : ℚ) ≤ -(2 * S) + G := by
        have h := add_le_add (le_refl (-(2 * S))) hGap
        rwa [neg_add_cancel_left] at h
      exact le_trans hG (add_le_add hSDiff hPG)
    exact le_sub_iff_add_le'.mp hTot
  have hHalf := mul_le_mul_of_nonneg_left hSumGap q_half_nonneg
  rw [mul_add] at hHalf
  have hConst : (2 : ℚ) / 1000000 + (1 : ℚ) / 200000 + (2 : ℚ) / 1000000 ≤
      (1 / 2 : ℚ) * (1 / 20000) := by
    have h40 : (2 : ℚ) * 20000 = 40000 := q_nat_mul_eq 2 20000 40000 rfl
    have h4 : (2 : ℚ) + 2 = 4 := q_nat_add_eq 2 2 4 rfl
    rw [div_mul_div_comm, one_mul, h40, add_right_comm, ← add_div, h4]
    exact q_div_add_div_le 4 1000000 1 200000 1 40000 rfl rfl rfl rfl
  have hMid : (1 / 2 : ℚ) * (numerical32 (sarsaVals.get (otherFin2 win)) +
      numerical32 (planVals.get (otherFin2 win))) + 2 / 1000000 + 1 / 200000 ≤
      (1 / 2 : ℚ) * (numerical32 (sarsaVals.get win) + numerical32 (planVals.get win)) -
        2 / 1000000 :=
    le_sub_iff_add_le.mpr (by
      rw [add_assoc, add_assoc, ← add_assoc ((2 : ℚ) / 1000000)]
      exact le_trans (add_le_add le_rfl hConst) hHalf)
  exact le_trans (add_le_add hOLe le_rfl) (le_trans hMid hWGe)

theorem step_track_idle_to_exec {maxTokens maxScalars signalCount : Nat}
    (m : State probeCfg) (hIdle : m.planner.track = .idle)
    (obs : StructuredObs maxTokens maxScalars) (reward : Binary32)
    (mask : ActionMask probeCfg.maxActions) (signals : Vector Binary32 signalCount) :
    ∃ opt : Fin probeCfg.optionCount,
      (step probeCfg m obs reward mask signals).2.1.planner.track = .executing opt.val := by
  have hTrEq := step_planner_track probeCfg m obs reward mask signals
  obtain ⟨opt, hOptEv⟩ := defaultTrackEvent_idle probeCfg m.planner
    (encodeAndForwardCosted probeCfg m obs).val.zLatent
    (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)) hIdle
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
    (encodeAndForwardCosted probeCfg m obs).val.zLatent
    (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)) (by rw [hExec]; rfl)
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

private theorem eps64BitsSel_eq : Conversion.widen defaultInitialEpsilon32 = eps64BitsSel := rfl

private theorem nextF64_numerical_sel (rng : Rng.Xoshiro256) :
    numerical64 rng.nextF64.1 = ((rng.next.1 >>> 11).toNat : ℚ) * (2 : ℚ) ^ (-53 : Int) := by
  have finite := nextF64_finite_sel rng
  have below := CurrentFloat.nextF64_word_lt_one rng
  have unsigned : (rng.nextF64.1.bits &&& 0x8000000000000000 != 0) = false := by
    have mask := CurrentFloat.word64_sign_exact rng.nextF64.1.bits
    have zero : rng.nextF64.1.bits &&& 0x8000000000000000 = 0 := by
      apply UInt64.toNat.inj
      rw [mask, Nat.div_eq_of_lt (by omega)]
      rfl
    simp only [zero, bne_self_eq_false]
  rw [numerical64_units _ finite, model_word64_sign, unsigned, CurrentFloat.nextF64_value_exact]
  simp only [Bool.false_eq_true, ↓reduceIte, signCoefficient, one_mul, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
  rfl

private theorem eps64BitsSel_num :
    numerical64 eps64BitsSel = ((900719938895872 : Nat) : ℚ) * (2 : ℚ) ^ (-53 : Int) := by
  change (1 : ℚ) * ((7205759511166976 : Nat) : ℚ) * (2 : ℚ) ^ (-56 : Int) = _
  rw [one_mul, show (7205759511166976 : Nat) = 900719938895872 * 2 ^ 3 from rfl,
    Nat.cast_mul, Nat.cast_pow, show ((2 : Nat) : ℚ) = 2 from rfl, mul_assoc,
    ← zpow_natCast, ← zpow_add₀ two_ne_zero]
  rfl

private theorem nextF64_less_eps64 (rng : Rng.Xoshiro256) :
    rng.nextF64.1.less eps64BitsSel = Nat.blt rng.next.1.toNat 0x199999a000000000 := by
  have hFin := nextF64_finite_sel rng
  have hEpsF : eps64BitsSel.Finite := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)
  rw [numerical64_less _ _ hFin hEpsF, nextF64_numerical_sel, eps64BitsSel_num,
    Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq,
    mul_lt_mul_iff_left₀ (zpow_pos zero_lt_two (-53 : Int)), Nat.cast_lt,
    UInt64.toNat_shiftRight]
  change (rng.next.1.toNat >>> 11) < 900719938895872 ↔
    rng.next.1.toNat < 900719938895872 * 2 ^ 11
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_iff_lt_mul (Nat.pow_pos Nat.zero_lt_two)

private def seedExploreTripleSel (seed : UInt64) : Bool × Bool × Bool :=
  let r2 := Rng.advance 6 (v2SeedToRng seed)
  let r4 := Rng.advance 6 r2
  let r6 := Rng.advance 6 r4
  (Nat.blt r2.next.1.toNat 0x199999a000000000,
   Nat.blt r4.next.1.toNat 0x199999a000000000,
   Nat.blt r6.next.1.toNat 0x199999a000000000)

private theorem seedExploresAt2Or4_eq_triple (seed : UInt64) :
    seedExploresAt2Or4 v2SeedToRng seed =
      ((seedExploreTripleSel seed).1 || (seedExploreTripleSel seed).2.1) := by
  unfold seedExploresAt2Or4 seedExploresAt seedExploreTripleSel
  dsimp only
  rw [eps64BitsSel_eq, ← Rng.advance_add, nextF64_less_eps64, nextF64_less_eps64]

private theorem seedExploresAt2Or6_eq_triple (seed : UInt64) :
    seedExploresAt2Or6 v2SeedToRng seed =
      ((seedExploreTripleSel seed).1 || (seedExploreTripleSel seed).2.2) := by
  unfold seedExploresAt2Or6 seedExploresAt seedExploreTripleSel
  dsimp only
  rw [eps64BitsSel_eq, ← Rng.advance_add, ← Rng.advance_add, nextF64_less_eps64, nextF64_less_eps64]

private theorem v2Seed0_triple_eq : seedExploreTripleSel 0 = (false, false, false) := rfl

theorem v2Seed0_noExplore24 : seedExploresAt2Or4 v2SeedToRng 0 = false := by
  rw [seedExploresAt2Or4_eq_triple, v2Seed0_triple_eq]; rfl

theorem v2Seed0_noExplore26 : seedExploresAt2Or6 v2SeedToRng 0 = false := by
  rw [seedExploresAt2Or6_eq_triple, v2Seed0_triple_eq]; rfl

private theorem foldl_triple_counts_eq (f : UInt64 → Bool × Bool × Bool) :
    ∀ (xs : List UInt64) (a b : Nat),
      xs.foldl (fun acc s =>
        let t := f s
        (acc.1 + if t.1 || t.2.1 then 1 else 0,
         acc.2 + if t.1 || t.2.2 then 1 else 0)) (a, b) =
        (a + xs.countP (fun s => (f s).1 || (f s).2.1),
         b + xs.countP (fun s => (f s).1 || (f s).2.2))
  | [], a, b => by simp only [List.foldl_nil, List.countP_nil, Nat.add_zero]
  | x :: rest, a, b => by
    simp only [List.foldl_cons, List.countP_cons, foldl_triple_counts_eq f rest]
    cases (f x).1 <;> cases (f x).2.1 <;> cases (f x).2.2 <;>
      simp only [Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] <;>
      exact Prod.ext (by omega) (by omega)

private def probeSeedCounts24_26 : Nat × Nat :=
  defaultProbeSeedList.foldl (fun acc s =>
    let t := seedExploreTripleSel s
    (acc.1 + if t.1 || t.2.1 then 1 else 0,
     acc.2 + if t.1 || t.2.2 then 1 else 0)) (0, 0)

private theorem probeSeedCounts24_26_le :
    probeSeedCounts24_26.1 ≤ 2 ∧ probeSeedCounts24_26.2 ≤ 2 := by
  have hOk : (let p := probeSeedCounts24_26; Nat.ble p.1 2 && Nat.ble p.2 2) = true := rfl
  rcases h : probeSeedCounts24_26 with ⟨a, b⟩
  rw [h] at hOk
  exact ⟨Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ |>.mp hOk).1,
    Nat.le_of_ble_eq_true (Bool.and_eq_true _ _ |>.mp hOk).2⟩

private theorem defaultProbeSeedList_countP24_le :
    defaultProbeSeedList.countP (seedExploresAt2Or4 v2SeedToRng) ≤ 2 := by
  have hFun : seedExploresAt2Or4 v2SeedToRng =
      fun s => (seedExploreTripleSel s).1 || (seedExploreTripleSel s).2.1 :=
    funext seedExploresAt2Or4_eq_triple
  have hFold := foldl_triple_counts_eq seedExploreTripleSel defaultProbeSeedList 0 0
  have hEq : probeSeedCounts24_26.1 =
      defaultProbeSeedList.countP (seedExploresAt2Or4 v2SeedToRng) := by
    rw [hFun]; exact (congrArg Prod.fst hFold).trans (Nat.zero_add _)
  rw [← hEq]; exact probeSeedCounts24_26_le.1

private theorem defaultProbeSeedList_countP26_le :
    defaultProbeSeedList.countP (seedExploresAt2Or6 v2SeedToRng) ≤ 2 := by
  have hFun : seedExploresAt2Or6 v2SeedToRng =
      fun s => (seedExploreTripleSel s).1 || (seedExploreTripleSel s).2.2 :=
    funext seedExploresAt2Or6_eq_triple
  have hFold := foldl_triple_counts_eq seedExploreTripleSel defaultProbeSeedList 0 0
  have hEq : probeSeedCounts24_26.2 =
      defaultProbeSeedList.countP (seedExploresAt2Or6 v2SeedToRng) := by
    rw [hFun]; exact (congrArg Prod.snd hFold).trans (Nat.zero_add _)
  rw [← hEq]; exact probeSeedCounts24_26_le.2

private theorem probeSeedList_sum_eq_sel (p : UInt64 → Bool) :
    ∀ xs : List UInt64,
      (xs.map fun s => if p s = true then (1 : ℚ) / 10 else 0).sum =
        (xs.countP p : ℚ) * (1 / 10)
  | [] => by simp only [List.map_nil, List.sum_nil, List.countP_nil, Nat.cast_zero, zero_mul]
  | a :: rest => by
    simp only [List.map_cons, List.sum_cons, List.countP_cons, probeSeedList_sum_eq_sel p rest]
    cases p a with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, zero_add, Nat.add_zero]
    | true => simp only [↓reduceIte, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

theorem defaultProbeSeedDist_pred_failProb_le (p : UInt64 → Bool)
    (hCnt : defaultProbeSeedList.countP p ≤ 2) :
    defaultProbeSeedDist.failProb (fun s => p s = true) ≤ 1 / 4 := by
  have hSupp : defaultProbeSeedSupport = defaultProbeSeedList.toFinset := by decide
  have hNodup : defaultProbeSeedList.Nodup := by decide
  rw [AcornVerif.Frame2.SeedDist.failProb, Finset.sum_filter]
  have hCongr : (∑ a ∈ defaultProbeSeedDist.support,
      @ite ℚ (p a = true) (Classical.propDecidable _) (defaultProbeSeedDist.weight a) 0) =
      ∑ a ∈ defaultProbeSeedSupport, if p a = true then (1 : ℚ) / 10 else 0 :=
    Finset.sum_congr rfl fun s _ => by
      dsimp only [defaultProbeSeedDist]
      by_cases hp : p s = true
      · simp only [hp]
      · simp only [hp]
  refine le_trans (le_of_eq hCongr) ?_
  rw [hSupp, List.sum_toFinset _ hNodup, probeSeedList_sum_eq_sel]
  have hCntQ : ((defaultProbeSeedList.countP p : Nat) : ℚ) ≤ (2 : ℚ) := Nat.cast_le.mpr hCnt
  refine le_trans (mul_le_mul_of_nonneg_right hCntQ (q_div_nonneg 1 10)) ?_
  rw [mul_one_div]
  exact q_div_le_div 2 10 1 4 rfl rfl rfl

theorem defaultProbeSeedDist_pred_expect_le (p : UInt64 → Bool)
    (hCnt : defaultProbeSeedList.countP p ≤ 2) :
    defaultProbeSeedDist.expect (fun s => if p s then (1 : ℚ) else 0) ≤ 1 / 4 := by
  have hEq : defaultProbeSeedDist.expect (fun s => if p s then (1 : ℚ) else 0) =
      defaultProbeSeedDist.failProb (fun s => p s = true) := by
    unfold AcornVerif.Frame2.SeedDist.expect AcornVerif.Frame2.SeedDist.failProb
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro s _
    dsimp only
    by_cases hp : p s = true
    · simp only [hp, ↓reduceIte, mul_one]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, mul_zero]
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
        state.trunk) := by
  let fwd := (encodeAndForwardCosted probeCfg state obs).val
  let hookVals := (defaultActionBonusCosted probeCfg state.planner fwd.zLatent mask).val
  let sarsaVals := (state.control.predictAllCosted fwd.controlFeats).val
  let planVals := (plannerActionValuesCosted probeCfg state.planner fwd.zLatent).val
  let blendedVals := (blendActionValuesCosted sarsaVals planVals hookVals).val
  let sel := selectMaskedAction blendedVals mask state.control.epsilon
    probeCfg.sarsaCfg.targetEpsilon state.controlRng.val
  let tgt := (sarsaTargetProbRawCosted sarsaVals mask probeCfg.sarsaCfg.targetEpsilon
    sel.1.action).val
  have hP := step_uniform_projection_of probeCfg state obs reward mask signals
    fwd rfl hookVals rfl sarsaVals rfl planVals rfl blendedVals rfl sel rfl tgt rfl
  exact ⟨fwd, hookVals, sarsaVals, planVals, blendedVals, sel, tgt,
    { features := fwd.controlFeats, mask := mask, action := sel.1.action, reward := reward,
      gamma := probeCfg.sarsaCfg.td.gamma.value, targetProb := tgt.value,
      behaviorProb := sel.1.behaviorProb.value },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.2⟩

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
