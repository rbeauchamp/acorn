module

public import AcornRung1Archive.CurrentCreditHorizon
public import AcornVerif.CurrentLearnerArithmetic

@[expose] public section

namespace AcornVerif.CurrentLearnerStep
open Float.Model (Format totalExponent UnpackedFloat)
open Acorn
  AcornVerif.CurrentArithmetic AcornVerif.CurrentBackupBounds AcornVerif.CurrentCreditHorizon
  AcornVerif.CurrentDivision AcornVerif.CurrentLearner AcornVerif.CurrentLearnerArithmetic
  AcornVerif.CurrentPrediction AcornVerif.CurrentPreReward

private abbrev qle {a b c : ℚ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := le_trans h1 h2
private abbrev qlt_le {a b c : ℚ} (h1 : a < b) (h2 : b ≤ c) : a < c := lt_of_lt_of_le h1 h2
private abbrev qle_lt {a b c : ℚ} (h1 : a ≤ b) (h2 : b < c) : a < c := lt_of_le_of_lt h1 h2
private abbrev qadd {a b c d : ℚ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  add_le_add h1 h2
private abbrev qmul_r {a b c : ℚ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc
private abbrev qdiv_r {a b c : ℚ} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c :=
  div_le_div_of_nonneg_right h hc

private theorem q_list_sum_nonneg : ∀ {l : List ℚ}, (∀ x ∈ l, 0 ≤ x) → 0 ≤ l.sum
  | [], _ => le_refl 0
  | x :: _, h => add_nonneg (h x List.mem_cons_self)
      (q_list_sum_nonneg fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem zero_fin_b32 : Binary32.zero.Finite := by decide
private theorem b32_zero_add_pos : Binary32.zero.add ⟨0⟩ = .zero := by decide
private theorem b32_zero_add_neg : Binary32.zero.add ⟨0x80000000⟩ = .zero := by decide
private theorem b32_zero_add_nan :
    (⟨(Float32.Model.pack (UnpackedFloat.add Format.binary32
      (Float32.ofBits Binary32.zero.bits).toModel.unpack .notANumber)).toBits⟩ : Binary32).isNaN =
      true := by
  decide
private theorem b32_exp_width : 1 < Format.binary32.exponentBits := by decide

private theorem zero_add_inert_project (rule : ValueRule) {dw : Binary32} (hdw : Inert32 dw) :
    (Weight.project rule (Binary32.zero.add dw)).value = .zero := by
  rcases hdw with hz | hn
  · rcases isZero_bits dw hz with bits | bits
    · obtain ⟨r⟩ := dw; dsimp only at bits; subst bits
      rw [b32_zero_add_pos, Weight.project_zero]
    · obtain ⟨r⟩ := dw; dsimp only at bits; subst bits
      rw [b32_zero_add_neg, Weight.project_zero]
  · have hm : (Float32.ofBits dw.bits).toModel.unpack = .notANumber := by
      change UnpackedFloat.unpack Format.binary32
        (UnpackedFloat.pack Format.binary32
          (UnpackedFloat.unpack Format.binary32 dw.bits.toBitVec)) = _
      rw [CurrentPreReward.nan_unpack dw hn]; rfl
    have hNaN : (Binary32.zero.add dw).isNaN = true := by
      change (⟨(Float32.Model.pack (UnpackedFloat.add Format.binary32
        (Float32.ofBits Binary32.zero.bits).toModel.unpack
        (Float32.ofBits dw.bits).toModel.unpack)).toBits⟩ : Binary32).isNaN = true
      rw [hm]; exact b32_zero_add_nan
    rw [Weight.project_eq]
    change (Binary32.zero.add dw).project rule.domain.range.upper = .zero
    unfold Binary32.project
    rw [hNaN]; rfl

structure ExactZeroCalm {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) : Prop where
  calm : Calm st
  exactWeights : ∀ idx, (st.weights.get idx).value = .zero

theorem exactZeroCalm_initial {cfg : Acorn.Config} {dim : Dimension} :
    ExactZeroCalm (NumericState.initial cfg dim) where
  calm := Calm.initial
  exactWeights idx := by
    change ((Vector.replicate _ (Weight.project cfg.rule .zero)).get idx).value = .zero
    rw [get_replicate_vec, Weight.project_zero]

private theorem exactZeroCalm_firstLoop {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (hEz : ExactZeroCalm st) (delta vDelta decay : Binary32)
    (hd : Inert32 delta) (hv : Inert32 vDelta) :
    ExactZeroCalm (st.learnFirstLoop cfg delta vDelta decay) := by
  refine ⟨hEz.calm.learnFirstLoop hd hv decay, ?_⟩
  have stepZero : ∀ (n : Nat) (cur : NumericState cfg dim) (work : Array (FeatIdx dim))
      (pos : Nat), work.size - pos = n → ExactZeroCalm cur →
      ∀ idx, ((NumericState.learnFirstLoopGo cfg delta vDelta decay cur work pos).weights.get
        idx).value = .zero := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro cur work pos hn hCur idx
      rw [NumericState.learnFirstLoopGo_def]
      split
      · rename_i hIn
        dsimp only
        let idx0 := work[pos]'hIn
        let elem := cur.firstLoopElement idx0 delta vDelta decay
        have hElemW : ∀ j, (elem.1.weights.get j).value = .zero := by
          intro j
          by_cases hj : idx0 = j
          · subst j
            have hWUpd : (elem.1.weights.get idx0).value =
                (Weight.project cfg.rule ((cur.weights.get idx0).value.add
                  ((delta.mul (cur.transient.z.get idx0).value).sub
                    ((cur.transient.zDelta.get idx0).value.mul vDelta)))).value := by
              dsimp only [elem, NumericState.firstLoopElement]
              rw [get_set_vec]
              simp only [↓reduceIte]
            rw [hWUpd, hCur.exactWeights idx0]
            exact zero_add_inert_project cfg.rule
              ((Inert32.mulLeft hd _).sub (Inert32.mulRight _ hv))
          · exact (first_element_frame cur idx0 j hj delta vDelta decay).1 ▸
              hCur.exactWeights j
        have hElemC : Calm elem.1 := hCur.calm.firstLoopElement idx0 hd hv decay
        have hEz1 : ExactZeroCalm elem.1 := ⟨hElemC, hElemW⟩
        split
        · have hSz : (SwiftTd.swapRemove work pos hIn).size - pos < n := by
            rw [swap_remove_size, ← hn]
            exact Nat.sub_lt_sub_right (Nat.le_sub_one_of_lt hIn)
              (Nat.sub_lt (Nat.zero_lt_of_lt hIn) Nat.one_pos)
          exact ih _ hSz (elem.1.clearFeatureRegisters idx0)
            (SwiftTd.swapRemove work pos hIn) pos rfl
            ⟨hElemC.clearFeatureRegisters idx0, fun j => hElemW j⟩ idx
        · have hNext : work.size - (pos + 1) < n := by
            rw [← hn]
            exact Nat.sub_succ_lt_self work.size pos hIn
          exact ih _ hNext elem.1 work (pos + 1) rfl hEz1 idx
      · exact hCur.exactWeights idx
  intro idx
  rw [NumericState.learnFirstLoop_def]
  exact stepZero st.transient.eligible.size
    { st with transient := { st.transient with eligible := #[] } }
    st.transient.eligible 0 (Nat.sub_zero _)
    ⟨⟨hEz.calm.weights, hEz.calm.deltaWeight, hEz.calm.vOld, hEz.calm.vDelta⟩,
      hEz.exactWeights⟩ idx

theorem exactZeroCalm_step {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (hEz : ExactZeroCalm st)
    (features : SwiftTd.ActiveSet dim) {reward : Binary32} (hr : Inert32 reward) :
    ExactZeroCalm (st.step cfg features reward).1 := by
  refine ⟨hEz.calm.step features hr, ?_⟩
  intro idx
  rw [NumericState.step_def]
  dsimp only
  have hv := hEz.calm.predict features
  have hd : Inert32 ((reward.add (cfg.rule.gamma.mul (st.linearPrediction features))).sub
      st.transient.vOld) := (hr.add (Inert32.mulRight _ hv)).sub hEz.calm.vOld
  rw [second_loop_weights]
  exact (exactZeroCalm_firstLoop st hEz _ _ _ hd hEz.calm.vDelta).exactWeights idx

private theorem q_step_consts :
    (2 : ℚ) ^ (9 : Int) / 2 = 256 ∧ (2 : ℚ) ^ (33 : Int) = 8589934592 ∧
      (256 : ℚ) + 8589934592 < (2 : ℚ) ^ (34 : Int) ∧ (0 : ℚ) ≤ 1 / 2 ∧
      (1 : ℚ) - 1 / 2 = 1 / 2 := by
  norm_num

private theorem strict32_fits (value : UnpackedFloat) (exactValue : ℚ) (limit : Int)
    (normal : ModelNormalized Format.binary32 value) (range : limit ≤ 33)
    (bound : |exactValue| < (2 : ℚ) ^ limit)
    (error : |unpackedValue value - exactValue| ≤ (2 : ℚ) ^ (max (limit - 24) (-149)) / 2) :
    ModelFits Format.binary32 value := by
  have radiusBound : (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 ≤ 256 :=
    qle (qdiv_r (zpow_le_zpow_right₀ (one_le_two : (1 : ℚ) ≤ 2)
      (max_le (Int.sub_le_sub_right range 24) (by decide : (-149 : Int) ≤ 9))) zero_le_two)
      q_step_consts.1.le
  have exactBound : |exactValue| ≤ 8589934592 :=
    qle bound.le
      (qle (zpow_le_zpow_right₀ (one_le_two : (1 : ℚ) ≤ 2) range) q_step_consts.2.1.le)
  apply model_fits_of_value_bound Format.binary32 value
    (model_normalized_finite _ _ normal) 34 (by decide)
  have triangle := abs_add_le (unpackedValue value - exactValue) exactValue
  rw [sub_add_cancel] at triangle
  exact (qle_lt (qle triangle (qadd (qle error radiusBound) exactBound)) q_step_consts.2.2.1).le

private theorem model_mul_dyadic_local_strict (spec : Format) (left right : UnpackedFloat)
    (leftNormal : ModelNormalized spec left) (rightNormal : ModelNormalized spec right)
    (limit : Int) (bound : |unpackedValue left * unpackedValue right| < (2 : ℚ) ^ limit) :
    ModelNormalized spec (UnpackedFloat.mul spec left right) ∧
      |unpackedValue (UnpackedFloat.mul spec left right) -
        unpackedValue left * unpackedValue right| ≤
        (2 : ℚ) ^ (max (limit - spec.mantissaBits) spec.minExponent) / 2 := by
  have epsilon :
      (0 : ℚ) ≤ (2 : ℚ) ^ (max (limit - spec.mantissaBits) spec.minExponent) / 2 :=
    div_nonneg (zpow_nonneg zero_le_two _) zero_le_two
  cases left with
  | notANumber => contradiction
  | infinity sign => contradiction
  | zero sign =>
    cases right with
    | notANumber => contradiction
    | infinity _ => contradiction
    | zero _ =>
      exact ⟨trivial, by
        change |(0 : ℚ) - 0 * 0| ≤ _; rw [zero_mul, sub_self, abs_zero]; exact epsilon⟩
    | finite _ _ _ _ =>
      exact ⟨trivial, by
        change |(0 : ℚ) - 0 * _| ≤ _; rw [zero_mul, sub_self, abs_zero]; exact epsilon⟩
  | finite leftSign lm le lp =>
    cases right with
    | notANumber => contradiction
    | infinity sign => contradiction
    | zero rightSign =>
      exact ⟨trivial, by
        change |(0 : ℚ) - _ * 0| ≤ _; rw [mul_zero, sub_self, abs_zero]; exact epsilon⟩
    | finite rightSign rm re rp =>
      have ready := model_product_exponent_ready spec lm rm le re leftSign rightSign lp rp
        leftNormal rightNormal
      dsimp only [UnpackedFloat.mul]
      rw [← model_round_without_padding spec _ _ _ ready]
      have heq : signCoefficient (leftSign * rightSign) * (lm * rm : Nat) * (2 : ℚ) ^ (le + re) =
          unpackedValue (.finite leftSign lm le lp) *
            unpackedValue (.finite rightSign rm re rp) := by
        rw [model_sign_product_value, zpow_add₀ two_ne_zero, Nat.cast_mul,
          mul_mul_mul_comm (signCoefficient leftSign) (signCoefficient rightSign),
          mul_mul_mul_comm _ _ ((2 : ℚ) ^ le)]
        rfl
      exact ⟨model_round_normalized _ _ _ _,
        heq ▸ model_round_uniform_error_strict spec (leftSign * rightSign) (lm * rm) (le + re)
          limit (heq.symm ▸ bound)⟩

theorem binary32_mul_strict_error (left right : Binary32) (hl : left.Finite) (hr : right.Finite)
    (limit : Int) (range : limit ≤ 33)
    (bound : |numerical32 left * numerical32 right| < (2 : ℚ) ^ limit) :
    (left.mul right).Finite ∧
      |numerical32 (left.mul right) - numerical32 left * numerical32 right| ≤
        (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 := by
  have ln := (model_unpack_format Format.binary32 b32_exp_width left.bits.toBitVec
    ((model_decoded32_finite left).mpr hl)).1
  have rn := (model_unpack_format Format.binary32 b32_exp_width right.bits.toBitVec
    ((model_decoded32_finite right).mpr hr)).1
  have operation := model_mul_dyadic_local_strict Format.binary32 (decoded32 left)
    (decoded32 right) ln rn limit bound
  have hErr : |unpackedValue (UnpackedFloat.mul Format.binary32
      (decoded32 left) (decoded32 right)) - numerical32 left * numerical32 right| ≤
      (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 := operation.2
  have decoded := mul32_decoded left right hl hr operation.1
    (strict32_fits _ _ limit operation.1 range bound hErr)
  exact ⟨(model_decoded32_finite _).mp (decoded.symm ▸ model_normalized_finite _ _ operation.1),
    by unfold numerical32; rw [decoded]; exact hErr⟩

theorem binary32_sub_strict_error (left right : Binary32) (hl : left.Finite) (hr : right.Finite)
    (limit : Int) (range : limit ≤ 33)
    (bound : |numerical32 left - numerical32 right| < (2 : ℚ) ^ limit) :
    (left.sub right).Finite ∧
      |numerical32 (left.sub right) - (numerical32 left - numerical32 right)| ≤
        (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 :=
  binary32_sub_finite_strict_error left right hl hr limit range bound

private def AccMatches (em : UnpackedFloat.ExtendedMantissa) (num den : Nat) : Prop :=
  em.mantissa = num / den ∧
  em.roundBit = decide (den ≤ 2 * (num % den)) ∧
  em.stickyBit = decide (0 < num % den ∧ 2 * (num % den) ≠ den)

private theorem accMatches_init (num den : Nat) (hDen : 0 < den) :
    AccMatches (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy (num / den)
      (UnpackedFloat.accuracyOfFraction (num % den) den)) num den := by
  unfold AccMatches UnpackedFloat.accuracyOfFraction
  by_cases hr : num % den = 0
  · simp only [hr, ite_true, UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy,
      Nat.mul_zero, Nat.lt_irrefl, false_and, decide_false, and_true, true_and]
    exact (decide_eq_false (Nat.not_le.mpr hDen)).symm
  · have hPos : 0 < num % den := Nat.pos_of_ne_zero hr
    simp only [hr, ite_false]
    by_cases hlt : 2 * (num % den) < den
    · rw [Nat.compare_eq_lt.mpr hlt]
      simp only [UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy, true_and]
      exact ⟨(decide_eq_false (Nat.not_le.mpr hlt)).symm,
        (decide_eq_true ⟨hPos, Nat.ne_of_lt hlt⟩).symm⟩
    · by_cases heq : 2 * (num % den) = den
      · rw [Nat.compare_eq_eq.mpr heq]
        simp only [UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy, true_and]
        exact ⟨(decide_eq_true (Nat.le_of_eq heq.symm)).symm,
          (decide_eq_false (fun h => h.2 heq)).symm⟩
      · have hgt : den < 2 * (num % den) := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
        rw [Nat.compare_eq_gt.mpr hgt]
        simp only [UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy, true_and]
        exact ⟨(decide_eq_true (Nat.le_of_lt hgt)).symm, (decide_eq_true ⟨hPos, heq⟩).symm⟩

private theorem accMatches_shiftRightOne {em : UnpackedFloat.ExtendedMantissa} {num den : Nat}
    (hDen : 0 < den) (h : AccMatches em num den) :
    AccMatches em.shiftRightOne num (den * 2) := by
  have hMod : num % (den * 2) = num % den + den * (num / den % 2) := Nat.mod_mul
  have hrLt : num % den < den := Nat.mod_lt num hDen
  refine ⟨?_, ?_, ?_⟩
  · change em.mantissa / 2 = num / (den * 2)
    rw [h.1, Nat.div_div_eq_div_mul]
  · change (em.mantissa % 2 != 0) = decide (den * 2 ≤ 2 * (num % (den * 2)))
    rw [h.1, hMod]
    rcases Nat.mod_two_eq_zero_or_one (num / den) with hb | hb
    · rw [hb, Nat.mul_zero, Nat.add_zero]
      have hLt2 : 2 * (num % den) < den * 2 := by
        rw [Nat.mul_comm den 2]
        exact Nat.mul_lt_mul_of_pos_left hrLt Nat.two_pos
      exact (decide_eq_false (Nat.not_le.mpr hLt2)).symm
    · rw [hb, Nat.mul_one]
      have hGe : den * 2 ≤ 2 * (num % den + den) := by
        rw [Nat.mul_comm den 2]
        exact Nat.mul_le_mul_left 2 (Nat.le_add_left den _)
      exact (decide_eq_true hGe).symm
  · change (em.roundBit || em.stickyBit) =
      decide (0 < num % (den * 2) ∧ 2 * (num % (den * 2)) ≠ den * 2)
    rw [h.2.1, h.2.2, hMod]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    have hPosOfGe : den ≤ 2 * (num % den) → 0 < num % den := fun hGe =>
      Nat.pos_of_ne_zero fun hz => by
        rw [hz, Nat.mul_zero] at hGe
        exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hDen hGe)
    rcases Nat.mod_two_eq_zero_or_one (num / den) with hb | hb
    · rw [hb, Nat.mul_zero, Nat.add_zero]
      have hNe : 2 * (num % den) ≠ den * 2 := Nat.ne_of_lt (by
        rw [Nat.mul_comm den 2]
        exact Nat.mul_lt_mul_of_pos_left hrLt Nat.two_pos)
      constructor
      · rintro (hGe | ⟨hPos, _⟩)
        · exact ⟨hPosOfGe hGe, hNe⟩
        · exact ⟨hPos, hNe⟩
      · rintro ⟨hPos, _⟩
        by_cases hEq : 2 * (num % den) = den
        · exact Or.inl (Nat.le_of_eq hEq.symm)
        · exact Or.inr ⟨hPos, hEq⟩
    · rw [hb, Nat.mul_one]
      have hPos : 0 < num % den + den := Nat.lt_of_lt_of_le hDen (Nat.le_add_left _ _)
      have hGtOfPos : 0 < num % den → 2 * (num % den + den) ≠ den * 2 := fun hP =>
        Nat.ne_of_gt (by
          rw [Nat.mul_comm den 2]
          exact Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_left hP) Nat.two_pos)
      constructor
      · rintro (hGe | ⟨hP, _⟩)
        · exact ⟨hPos, hGtOfPos (hPosOfGe hGe)⟩
        · exact ⟨hPos, hGtOfPos hP⟩
      · rintro ⟨_, hNe⟩
        have hP : 0 < num % den :=
          Nat.pos_of_ne_zero fun hz => hNe (by rw [hz, Nat.zero_add, Nat.mul_comm])
        by_cases hEq : 2 * (num % den) = den
        · exact Or.inl (Nat.le_of_eq hEq.symm)
        · exact Or.inr ⟨hP, hEq⟩

private theorem accMatches_shift (em : UnpackedFloat.ExtendedMantissa) (num den shift : Nat)
    (hDen : 0 < den) (h : AccMatches em num den) :
    AccMatches (em >>> shift) num (den * 2 ^ shift) := by
  induction shift with
  | zero =>
    rw [Nat.pow_zero, Nat.mul_one]
    exact h
  | succ k ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact accMatches_shiftRightOne (Nat.mul_pos hDen (Nat.two_pow_pos k)) ih

private theorem accMatches_rounded_dist {em : UnpackedFloat.ExtendedMantissa} {num den : Nat}
    (hDen : 0 < den) (h : AccMatches em num den) :
    |(em.roundedMantissa : ℚ) - (num : ℚ) / den| ≤ 1 / 2 := by
  have hDenQ : (0 : ℚ) < den := Nat.cast_pos.mpr hDen
  have hDecomp : (num : ℚ) / den = (num / den : Nat) + (num % den : Nat) / (den : ℚ) := by
    have hCast : (num : ℚ) = (num / den : Nat) * (den : ℚ) + (num % den : Nat) := by
      have h1 : ((num / den * den + num % den : Nat) : ℚ) = (num : ℚ) :=
        congrArg Nat.cast (Nat.div_add_mod' num den)
      rw [Nat.cast_add, Nat.cast_mul] at h1
      exact h1.symm
    rw [hCast, add_div, mul_div_cancel_right₀ _ hDenQ.ne']
  have hrLt : num % den < den := Nat.mod_lt num hDen
  have hHalfNonneg : (0 : ℚ) ≤ 1 / 2 := q_step_consts.2.2.2.1
  rw [hDecomp]
  rcases em with ⟨m, r, s⟩
  rcases h with ⟨hm, hr, hs⟩
  dsimp only at hm hr hs
  subst hm
  cases r <;> cases s
  · have h1 := of_decide_eq_false hr.symm
    have h2 := of_decide_eq_false hs.symm
    have hZero : num % den = 0 := by
      by_contra hNz
      exact h2 ⟨Nat.pos_of_ne_zero hNz, Nat.ne_of_lt (Nat.lt_of_not_le h1)⟩
    change |((num / den : Nat) : ℚ) -
      ((num / den : Nat) + (num % den : Nat) / (den : ℚ))| ≤ 1 / 2
    rw [hZero, Nat.cast_zero, zero_div, add_zero, sub_self, abs_zero]
    exact hHalfNonneg
  · have hLt : 2 * (num % den) < den := Nat.lt_of_not_le (of_decide_eq_false hr.symm)
    have hFrac : ((num % den : Nat) : ℚ) / den ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hDenQ zero_lt_two, one_mul, mul_comm]
      have hC : ((2 * (num % den) : Nat) : ℚ) ≤ (den : ℚ) := Nat.cast_le.mpr hLt.le
      rwa [Nat.cast_mul, Nat.cast_ofNat] at hC
    have hNonneg : (0 : ℚ) ≤ ((num % den : Nat) : ℚ) / den :=
      div_nonneg (Nat.cast_nonneg _) hDenQ.le
    change |((num / den : Nat) : ℚ) -
      ((num / den : Nat) + (num % den : Nat) / (den : ℚ))| ≤ 1 / 2
    rw [sub_add_cancel_left, abs_neg, abs_of_nonneg hNonneg]
    exact hFrac
  · have h1 := of_decide_eq_true hr.symm
    have h2 := of_decide_eq_false hs.symm
    have hEq : 2 * (num % den) = den := by
      by_contra hNe
      have hPos : 0 < num % den :=
        Nat.pos_of_ne_zero fun hz => by
          rw [hz, Nat.mul_zero] at h1
          exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hDen h1)
      exact h2 ⟨hPos, hNe⟩
    have hHalf : ((num % den : Nat) : ℚ) / den = 1 / 2 := by
      rw [div_eq_div_iff hDenQ.ne' two_ne_zero, one_mul, mul_comm]
      have hC : ((2 * (num % den) : Nat) : ℚ) = (den : ℚ) := congrArg Nat.cast hEq
      rwa [Nat.cast_mul, Nat.cast_ofNat] at hC
    change |(((num / den + num / den % 2 : Nat) : ℚ)) -
        ((num / den : Nat) + (num % den : Nat) / (den : ℚ))| ≤ 1 / 2
    rw [hHalf]
    rcases Nat.mod_two_eq_zero_or_one (num / den) with hp | hp
    · rw [hp, Nat.add_zero, sub_add_cancel_left, abs_neg, abs_of_nonneg hHalfNonneg]
    · rw [hp, Nat.cast_add, Nat.cast_one, add_sub_add_left_eq_sub, q_step_consts.2.2.2.2,
        abs_of_nonneg hHalfNonneg]
  · have h1 := of_decide_eq_true hr.symm
    have hFrac : (1 : ℚ) / 2 ≤ ((num % den : Nat) : ℚ) / den := by
      rw [div_le_div_iff₀ zero_lt_two hDenQ, one_mul, mul_comm]
      have hC : (den : ℚ) ≤ ((2 * (num % den) : Nat) : ℚ) := Nat.cast_le.mpr h1
      rwa [Nat.cast_mul, Nat.cast_ofNat] at hC
    have hLe1 : ((num % den : Nat) : ℚ) / den ≤ 1 :=
      (div_le_one hDenQ).mpr (Nat.cast_le.mpr hrLt.le)
    change |(((num / den + 1 : Nat) : ℚ)) -
        ((num / den : Nat) + (num % den : Nat) / (den : ℚ))| ≤ 1 / 2
    rw [Nat.cast_add, Nat.cast_one, add_sub_add_left_eq_sub, abs_of_nonneg (sub_nonneg.mpr hLe1)]
    exact sub_le_comm.mp (q_step_consts.2.2.2.2.symm ▸ hFrac)

private theorem model_divCore_strict_error (spec : Format) (sign : UnpackedFloat.Sign)
    (left right : Nat) (leftExponent rightExponent limit : Int)
    (leftPositive : 0 < left) (rightPositive : 0 < right)
    (bound :
      ((left : ℚ) / right) * (2 : ℚ) ^ (leftExponent - rightExponent) < (2 : ℚ) ^ limit) :
    let core := UnpackedFloat.divCore spec left leftExponent right rightExponent
    let result := UnpackedFloat.roundWithAccuracy spec sign core.1 core.2.1 core.2.2
    ModelNormalized spec result ∧
      |unpackedValue result - signCoefficient sign * ((left : ℚ) / right) *
        (2 : ℚ) ^ (leftExponent - rightExponent)| ≤
        (2 : ℚ) ^ (max (limit - spec.mantissaBits) spec.minExponent) / 2 := by
  dsimp only
  let core := UnpackedFloat.divCore spec left leftExponent right rightExponent
  let ratio := ((left : ℚ) / right) * (2 : ℚ) ^ (leftExponent - rightExponent)
  let shift := (spec.targetExponent (totalExponent core.1 core.2.1) - core.2.1).toNat
  let radiusExponent := max (limit - spec.mantissaBits) spec.minExponent
  have bracket := model_divCore_bracket spec left right leftExponent rightExponent rightPositive
  have ready := model_divCore_ready spec left right leftExponent rightExponent
    leftPositive rightPositive
  change (if core.1 = 0 then core.2.1 ≤ spec.minExponent
    else core.2.1 ≤ spec.targetExponent (totalExponent core.1 core.2.1)) at ready
  have normal : ModelNormalized spec
      (UnpackedFloat.roundWithAccuracy spec sign core.1 core.2.1 core.2.2) := by
    by_cases zero : core.1 = 0
    · rw [ite_eq_left zero] at ready
      rw [zero]
      exact model_round_accuracy_zero_normalized spec sign core.2.1 core.2.2 ready
    · rw [ite_eq_right zero] at ready
      exact model_round_accuracy_normalized spec sign core.1 core.2.1 core.2.2
        (Nat.pos_of_ne_zero zero) ready
  have hExpLe : core.2.1 ≤ spec.targetExponent (totalExponent core.1 core.2.1) := by
    by_cases zero : core.1 = 0
    · rw [ite_eq_left zero] at ready
      exact Int.le_trans ready (le_max_right _ _)
    · rw [ite_eq_right zero] at ready
      exact ready
  have targetBound : spec.targetExponent (totalExponent core.1 core.2.1) ≤ radiusExponent := by
    by_cases zero : core.1 = 0
    · rw [ite_eq_left zero] at ready
      have hPrec : (1 : Int) ≤ (spec.mantissaBits : Int) :=
        Int.ofNat_le.mpr (Nat.add_pos_left Nat.one_pos _)
      have hTot : totalExponent core.1 core.2.1 = 1 + core.2.1 := by
        rw [zero, totalExponent, Nat.log2_zero, Nat.cast_zero, zero_add]
      rw [hTot]
      dsimp only [Format.targetExponent, radiusExponent]
      exact max_le
        (Int.le_trans
          (sub_le_iff_le_add.mpr (Int.add_comm core.2.1 1 ▸ Int.add_le_add ready hPrec))
          (le_max_right _ _))
        (le_max_right _ _)
    · have lo := (model_positive_dyadic_window core.1 core.2.1 (Nat.pos_of_ne_zero zero)).1
      have h := (zpow_lt_zpow_iff_right₀ one_lt_two).mp
        (qle_lt (qle lo bracket.2.2.1) bound)
      have hTotLe : totalExponent core.1 core.2.1 ≤ limit :=
        Int.sub_add_cancel (totalExponent core.1 core.2.1) 1 ▸ Int.add_one_le_of_lt h
      dsimp only [Format.targetExponent, radiusExponent]
      exact max_le
        (Int.le_trans (Int.sub_le_sub_right hTotLe _) (le_max_left _ _))
        (le_max_right _ _)
  have outputBound : core.2.1 + shift ≤ radiusExponent := by
    have hEq : core.2.1 + (shift : Int) = spec.targetExponent (totalExponent core.1 core.2.1) := by
      dsimp only [shift]
      rw [Int.toNat_of_nonneg (Int.sub_nonneg.mpr hExpLe), add_sub_cancel]
    exact hEq ▸ targetBound
  refine ⟨normal, ?_⟩
  let shiftAmt := (leftExponent - rightExponent - core.2.1).toNat
  let m := left * 2 ^ shiftAmt
  have hCore1 : core.1 = m / right := by
    dsimp only [core, m, shiftAmt, UnpackedFloat.divCore]
    rw [Nat.shiftLeft_eq]
  have hCoreAcc : core.2.2 = UnpackedFloat.accuracyOfFraction (m % right) right := by
    dsimp only [core, m, shiftAmt, UnpackedFloat.divCore]
    rw [Nat.shiftLeft_eq]
  let first := UnpackedFloat.shiftToTargetExponent spec core.1 core.2.1 core.2.2
  have hMatch : AccMatches first.1 m (right * 2 ^ shift) := by
    change AccMatches (UnpackedFloat.ExtendedMantissa.ofMantissaAndAccuracy core.1 core.2.2 >>>
      shift) m (right * 2 ^ shift)
    rw [hCore1, hCoreAcc]
    exact accMatches_shift _ m right shift rightPositive (accMatches_init m right rightPositive)
  have hDist := accMatches_rounded_dist
    (Nat.mul_pos rightPositive (Nat.two_pow_pos shift)) hMatch
  have hRatio :
      ((m : ℚ) / (right * 2 ^ shift : Nat)) * (2 : ℚ) ^ (core.2.1 + shift) = ratio := by
    have hShifted : (shiftAmt : Int) + core.2.1 = leftExponent - rightExponent := by
      dsimp only [shiftAmt, core]
      rw [Int.toNat_of_nonneg (Int.sub_nonneg.mpr bracket.1), Int.sub_add_cancel]
    have hPow1 : (2 : ℚ) ^ shiftAmt * (2 : ℚ) ^ core.2.1 =
        (2 : ℚ) ^ (leftExponent - rightExponent) := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, hShifted]
    have hPow2 : (2 : ℚ) ^ (core.2.1 + shift) = (2 : ℚ) ^ core.2.1 * (2 : ℚ) ^ shift := by
      rw [zpow_add₀ two_ne_zero, zpow_natCast]
    have hTwoNe : (2 : ℚ) ^ shift ≠ 0 := (pow_pos zero_lt_two shift).ne'
    dsimp only [m, ratio]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      hPow2, div_mul_eq_div_div, mul_comm ((2 : ℚ) ^ core.2.1), ← mul_assoc,
      div_mul_cancel₀ _ hTwoNe, div_mul_eq_mul_div, mul_assoc, hPow1, mul_div_right_comm]
  rw [model_round_accuracy_value]
  change |signCoefficient sign * (first.1.roundedMantissa : ℚ) * (2 : ℚ) ^ (core.2.1 + shift) -
      signCoefficient sign * ((left : ℚ) / right) *
      (2 : ℚ) ^ (leftExponent - rightExponent)| ≤
      (2 : ℚ) ^ radiusExponent / 2
  have hId : signCoefficient sign * ((left : ℚ) / right) *
      (2 : ℚ) ^ (leftExponent - rightExponent) =
      signCoefficient sign * ((m : ℚ) / (right * 2 ^ shift : Nat)) *
      (2 : ℚ) ^ (core.2.1 + shift) := by
    dsimp only [ratio] at hRatio
    rw [mul_assoc, ← hRatio, ← mul_assoc]
  rw [hId, ← sub_mul, ← mul_sub, abs_mul, abs_mul]
  have hSign : |signCoefficient sign| = 1 :=
    match sign with
    | .negative => (abs_neg (1 : ℚ)).trans abs_one
    | .positive => abs_one
  have hPos : (0 : ℚ) < (2 : ℚ) ^ (core.2.1 + shift) := zpow_pos zero_lt_two _
  rw [hSign, one_mul, abs_of_pos hPos]
  exact qle (qmul_r hDist hPos.le)
    ((one_div_mul_eq_div 2 ((2 : ℚ) ^ (core.2.1 + shift))).symm ▸
      qdiv_r (zpow_le_zpow_right₀ one_le_two outputBound) zero_le_two)

private theorem model_div_dyadic_local_strict (spec : Format) (left right : UnpackedFloat)
    (leftNormal : ModelNormalized spec left) (rightNormal : ModelNormalized spec right)
    (nonzero : unpackedValue right ≠ 0) (limit : Int)
    (bound : |unpackedValue left / unpackedValue right| < (2 : ℚ) ^ limit) :
    ModelNormalized spec (UnpackedFloat.div spec left right) ∧
      |unpackedValue (UnpackedFloat.div spec left right) -
        unpackedValue left / unpackedValue right| ≤
        (2 : ℚ) ^ (max (limit - spec.mantissaBits) spec.minExponent) / 2 := by
  have epsilon :
      (0 : ℚ) ≤ (2 : ℚ) ^ (max (limit - spec.mantissaBits) spec.minExponent) / 2 :=
    div_nonneg (zpow_nonneg zero_le_two _) zero_le_two
  cases right with
  | notANumber => contradiction
  | infinity sign => contradiction
  | zero sign => exact False.elim (nonzero rfl)
  | finite rightSign rm re rp =>
    cases left with
    | notANumber => contradiction
    | infinity sign => contradiction
    | zero sign =>
      exact ⟨trivial, by
        change |(0 : ℚ) - 0 / (signCoefficient rightSign * rm * (2 : ℚ) ^ re)| ≤ _
        rw [zero_div, sub_self, abs_zero]; exact epsilon⟩
    | finite leftSign lm le lp =>
      have equality : unpackedValue (.finite leftSign lm le lp) /
          unpackedValue (.finite rightSign rm re rp) =
          signCoefficient (leftSign / rightSign) * ((lm : ℚ) / rm) * (2 : ℚ) ^ (le - re) :=
        model_signed_ratio leftSign rightSign lm rm le re
      have magnitude : |signCoefficient (leftSign / rightSign) * ((lm : ℚ) / rm) *
          (2 : ℚ) ^ (le - re)| = ((lm : ℚ) / rm) * (2 : ℚ) ^ (le - re) := by
        have positive := model_ratio_positive lm rm le re lp rp
        cases (leftSign / rightSign)
        · change |(-1 : ℚ) * _ * _| = _
          rw [neg_mul, one_mul, neg_mul, abs_neg]; exact abs_of_pos positive
        · change |(1 : ℚ) * _ * _| = _
          rw [one_mul]; exact abs_of_pos positive
      have ratioBound : ((lm : ℚ) / rm) * (2 : ℚ) ^ (le - re) < (2 : ℚ) ^ limit :=
        magnitude ▸ equality ▸ bound
      exact equality.symm ▸ model_divCore_strict_error spec (leftSign / rightSign) lm rm le re
        limit lp rp ratioBound

theorem binary32_div_strict_error (left right : Binary32) (hl : left.Finite) (hr : right.Finite)
    (nz : numerical32 right ≠ 0) (limit : Int) (range : limit ≤ 33)
    (bound : |numerical32 left / numerical32 right| < (2 : ℚ) ^ limit) :
    (left.div right).Finite ∧
      |numerical32 (left.div right) - numerical32 left / numerical32 right| ≤
        (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 := by
  have ln := (model_unpack_format Format.binary32 b32_exp_width left.bits.toBitVec
    ((model_decoded32_finite left).mpr hl)).1
  have rn := (model_unpack_format Format.binary32 b32_exp_width right.bits.toBitVec
    ((model_decoded32_finite right).mpr hr)).1
  have operation := model_div_dyadic_local_strict Format.binary32 (decoded32 left)
    (decoded32 right) ln rn nz limit bound
  have hErr : |unpackedValue (UnpackedFloat.div Format.binary32
      (decoded32 left) (decoded32 right)) - numerical32 left / numerical32 right| ≤
      (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 := operation.2
  have decoded := div32_decoded left right hl hr operation.1
    (strict32_fits _ _ limit operation.1 range bound hErr)
  exact ⟨(model_decoded32_finite _).mp (decoded.symm ▸ model_normalized_finite _ _ operation.1),
    by unfold numerical32; rw [decoded]; exact hErr⟩

private theorem sumFrom_error_aux (acc : Binary32) (hAcc : acc.Finite)
    (exactAcc M : ℚ) (used : Nat) (limit : Int) (hLim : limit ≤ 33) (xs : List Binary32)
    (hXs : ∀ x ∈ xs, x.Finite)
    (hErr : |numerical32 acc - exactAcc| ≤
      (used : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2))
    (hPref : ∀ p q, xs = p ++ q → p ≠ [] → |exactAcc + (p.map numerical32).sum| ≤ M)
    (hCap : M + ((used + xs.length : Nat) : ℚ) *
      ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) < (2 : ℚ) ^ limit) :
    (Binary32.sumFrom acc xs).Finite ∧
      |numerical32 (Binary32.sumFrom acc xs) - (exactAcc + (xs.map numerical32).sum)| ≤
        ((used + xs.length : Nat) : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) := by
  let eps := (2 : ℚ) ^ (max (limit - 24) (-149)) / 2
  have hEpsNonneg : 0 ≤ eps := div_nonneg (zpow_nonneg zero_le_two _) zero_le_two
  induction xs generalizing acc exactAcc used with
  | nil =>
    rw [Binary32.sumFrom_def, List.foldl_nil, List.map_nil, List.sum_nil, add_zero,
      List.length_nil, Nat.add_zero]
    exact ⟨hAcc, hErr⟩
  | cons x rest ih =>
    have hX : x.Finite := hXs x List.mem_cons_self
    have hRest : ∀ y ∈ rest, y.Finite := fun y hy => hXs y (List.mem_cons_of_mem x hy)
    have hP1 := hPref [x] rest rfl (List.cons_ne_nil _ _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hP1
    have hLenEq : used + 1 + rest.length = used + (x :: rest).length := by
      rw [List.length_cons, Nat.add_right_comm, Nat.add_assoc]
    have hTriSum : |numerical32 acc + numerical32 x| < (2 : ℚ) ^ limit := by
      have h1 : numerical32 acc + numerical32 x =
          (numerical32 acc - exactAcc) + (exactAcc + numerical32 x) := by
        rw [← add_assoc, sub_add_cancel]
      have h2 : |numerical32 acc + numerical32 x| ≤
          |numerical32 acc - exactAcc| + |exactAcc + numerical32 x| := by
        rw [h1]; exact abs_add_le _ _
      have hMul : (used : ℚ) * eps ≤ ((used + (x :: rest).length : Nat) : ℚ) * eps :=
        qmul_r (Nat.cast_le.mpr (Nat.le_add_right _ _)) hEpsNonneg
      have hSumLe : |numerical32 acc - exactAcc| + |exactAcc + numerical32 x| ≤
          M + ((used + (x :: rest).length : Nat) : ℚ) * eps :=
        add_comm M _ ▸ qadd (qle hErr hMul) hP1
      exact qle_lt (qle h2 hSumLe) hCap
    have hStep := binary32_add_finite_strict_error acc x hAcc hX limit hLim hTriSum
    have hErr' : |numerical32 (acc.add x) - (exactAcc + numerical32 x)| ≤
        ((used + 1 : Nat) : ℚ) * eps := by
      have h1 : numerical32 (acc.add x) - (exactAcc + numerical32 x) =
          (numerical32 (acc.add x) - (numerical32 acc + numerical32 x)) +
          (numerical32 acc - exactAcc) := by
        rw [sub_add_eq_sub_sub (numerical32 (acc.add x)) (numerical32 acc),
          sub_right_comm _ _ (numerical32 x), ← add_sub_assoc, sub_add_cancel,
          ← sub_add_eq_sub_sub, add_comm (numerical32 x)]
      have h2 : |numerical32 (acc.add x) - (exactAcc + numerical32 x)| ≤
          |numerical32 (acc.add x) - (numerical32 acc + numerical32 x)| +
          |numerical32 acc - exactAcc| := h1 ▸ abs_add_le _ _
      have hEq : ((used + 1 : Nat) : ℚ) * eps = eps + (used : ℚ) * eps := by
        rw [Nat.cast_add_one, add_mul, one_mul, add_comm]
      rw [hEq]
      exact qle h2 (qadd hStep.2 hErr)
    have hPref' : ∀ p q, rest = p ++ q → p ≠ [] →
        |(exactAcc + numerical32 x) + (p.map numerical32).sum| ≤ M := fun p q hpq _ => by
      have hp' := hPref (x :: p) q (hpq ▸ rfl) (List.cons_ne_nil _ _)
      rw [List.map_cons, List.sum_cons, ← add_assoc] at hp'
      exact hp'
    have hCap' : M + ((used + 1 + rest.length : Nat) : ℚ) * eps < (2 : ℚ) ^ limit :=
      hLenEq ▸ hCap
    have hIh := ih (acc.add x) hStep.1 (exactAcc + numerical32 x)
      (used + 1) hRest hErr' hPref' hCap'
    rw [Binary32.sumFrom_def, List.foldl_cons, ← Binary32.sumFrom_def,
      List.map_cons, List.sum_cons, ← add_assoc]
    rwa [hLenEq] at hIh

theorem sumFrom_error_bound (xs : List Binary32) (hXs : ∀ x ∈ xs, x.Finite)
    (M : ℚ) (limit : Int) (hLim : limit ≤ 33)
    (hPref : ∀ p q, xs = p ++ q → p ≠ [] → |(p.map numerical32).sum| ≤ M)
    (hCap : M + (xs.length : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) <
      (2 : ℚ) ^ limit) :
    (Binary32.sumFrom .zero xs).Finite ∧
      |numerical32 (Binary32.sumFrom .zero xs) - (xs.map numerical32).sum| ≤
        (xs.length : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) := by
  have hErr0 : |numerical32 Binary32.zero - 0| ≤
      ((0 : Nat) : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) := by
    rw [zero_value, sub_self, abs_zero, Nat.cast_zero, zero_mul]
  have hPref0 : ∀ p q, xs = p ++ q → p ≠ [] → |0 + (p.map numerical32).sum| ≤ M :=
    fun p q hpq hne => (zero_add (p.map numerical32).sum).symm ▸ hPref p q hpq hne
  have hRes := sumFrom_error_aux Binary32.zero zero_fin_b32 0 M 0 limit hLim xs hXs hErr0 hPref0
    ((Nat.zero_add xs.length).symm ▸ hCap)
  rw [zero_add, Nat.zero_add] at hRes
  exact hRes

private theorem nonneg_prefix_bound (xs : List Binary32)
    (hXs : ∀ x ∈ xs, 0 ≤ numerical32 x) (M : ℚ) (hSum : (xs.map numerical32).sum ≤ M) :
    ∀ p q, xs = p ++ q → p ≠ [] → |(p.map numerical32).sum| ≤ M := by
  intro p q hpq _
  have hpN : 0 ≤ (p.map numerical32).sum := q_list_sum_nonneg (fun r hr => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    exact hXs y (hpq ▸ List.mem_append_left _ hy))
  have hqN : 0 ≤ (q.map numerical32).sum := q_list_sum_nonneg (fun r hr => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    exact hXs y (hpq ▸ List.mem_append_right _ hy))
  have hSplit : (xs.map numerical32).sum =
      (p.map numerical32).sum + (q.map numerical32).sum := by
    rw [hpq, List.map_append, List.sum_append]
  rw [abs_of_nonneg hpN]
  exact (le_add_of_nonneg_right hqN).trans (hSplit ▸ hSum)

private theorem sumFrom_nonneg_sign (xs : List Binary32)
    (hXs : ∀ x ∈ xs, x.Finite ∧ 0 ≤ numerical32 x)
    (M : ℚ) (limit : Int) (hLim : limit ≤ 33) (hSum : (xs.map numerical32).sum ≤ M)
    (hCap : M + (xs.length : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) <
      (2 : ℚ) ^ limit) :
    0 ≤ numerical32 (Binary32.sumFrom .zero xs) := by
  have hEpsN : (0 : ℚ) ≤ (2 : ℚ) ^ (max (limit - 24) (-149)) / 2 :=
    div_nonneg (zpow_nonneg zero_le_two _) zero_le_two
  have hPowCap : (2 : ℚ) ^ limit ≤ 8589934592 :=
    (zpow_le_zpow_right₀ one_le_two hLim).trans q_step_consts.2.1.le
  induction xs using List.reverseRecOn with
  | nil =>
    rw [Binary32.sumFrom_def, List.foldl_nil, zero_value]
  | append_singleton init x ih =>
    have hX := hXs x (List.mem_append_right _ List.mem_cons_self)
    have hInitXs : ∀ y ∈ init, y.Finite ∧ 0 ≤ numerical32 y :=
      fun y hy => hXs y (List.mem_append_left _ hy)
    have hSumEq : ((init ++ [x]).map numerical32).sum =
        (init.map numerical32).sum + numerical32 x := by
      rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hInitSum : (init.map numerical32).sum ≤ M :=
      (le_add_of_nonneg_right hX.2).trans (hSumEq ▸ hSum)
    have hLenLt : (init.length : ℚ) ≤ ((init ++ [x]).length : ℚ) := by
      rw [List.length_append, List.length_singleton]
      exact Nat.cast_le.mpr (Nat.le_succ _)
    have hMul := mul_le_mul_of_nonneg_right hLenLt hEpsN
    have hInitCap : M + (init.length : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) <
        (2 : ℚ) ^ limit :=
      lt_of_le_of_lt (add_le_add (le_refl M) hMul) hCap
    have hInitNonneg := ih hInitXs hInitSum hInitCap
    have hInitErr := sumFrom_error_bound init (fun y hy => (hInitXs y hy).1)
      M limit hLim (nonneg_prefix_bound init (fun y hy => (hInitXs y hy).2) M hInitSum) hInitCap
    have hBd : |numerical32 (Binary32.sumFrom .zero init) + numerical32 x| ≤ 8589934592 := by
      rw [abs_of_nonneg (add_nonneg hInitNonneg hX.2)]
      have hUp := sub_le_iff_le_add'.mp (abs_le.mp hInitErr.2).2
      have h1 : numerical32 (Binary32.sumFrom .zero init) + numerical32 x ≤
          ((init.map numerical32).sum + numerical32 x) +
            (init.length : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) := by
        rw [add_right_comm]
        exact add_le_add hUp (le_refl (numerical32 x))
      have h2 := h1.trans (add_le_add (hSumEq ▸ hSum) hMul)
      exact (h2.trans hCap.le).trans hPowCap
    have hFold : Binary32.sumFrom .zero (init ++ [x]) =
        (Binary32.sumFrom .zero init).add x := by
      rw [Binary32.sumFrom_def, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ← Binary32.sumFrom_def]
    rw [hFold]
    exact rounded_nonneg (binary32_rounded_add _ x hInitErr.1 hX.1 hBd).2
      (add_nonneg hInitNonneg hX.2)

theorem sumFrom_nonneg_bound (xs : List Binary32)
    (hXs : ∀ x ∈ xs, x.Finite ∧ 0 ≤ numerical32 x)
    (M : ℚ) (limit : Int) (hLim : limit ≤ 33) (hSum : (xs.map numerical32).sum ≤ M)
    (hCap : M + (xs.length : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) <
      (2 : ℚ) ^ limit) :
    (Binary32.sumFrom .zero xs).Finite ∧ 0 ≤ numerical32 (Binary32.sumFrom .zero xs) ∧
      |numerical32 (Binary32.sumFrom .zero xs) - (xs.map numerical32).sum| ≤
        (xs.length : ℚ) * ((2 : ℚ) ^ (max (limit - 24) (-149)) / 2) := by
  have hErr := sumFrom_error_bound xs (fun x hx => (hXs x hx).1) M limit hLim
    (nonneg_prefix_bound xs (fun x hx => (hXs x hx).2) M hSum) hCap
  exact ⟨hErr.1, sumFrom_nonneg_sign xs hXs M limit hLim hSum hCap, hErr.2⟩

private theorem registers_fields_eq {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} {idx : FeatIdx dim}
    (hEq : registers s1 idx = registers s2 idx) :
    (s1.transient.z.get idx).value = (s2.transient.z.get idx).value ∧
    (s1.transient.zDelta.get idx).value = (s2.transient.zDelta.get idx).value ∧
    (s1.transient.zBar.get idx).value = (s2.transient.zBar.get idx).value ∧
    (s1.transient.lastAlpha.get idx).value = (s2.transient.lastAlpha.get idx).value ∧
    (s1.transient.deltaWeight.get idx).value = (s2.transient.deltaWeight.get idx).value ∧
    (s1.transient.h.get idx).value = (s2.transient.h.get idx).value ∧
    (s1.transient.hOld.get idx).value = (s2.transient.hOld.get idx).value ∧
    (s1.transient.hTemp.get idx).value = (s2.transient.hTemp.get idx).value ∧
    (s1.transient.p.get idx).value = (s2.transient.p.get idx).value := by
  have hL := congrArg Vector.toList hEq
  injection hL with h0 hL
  injection hL with h1 hL
  injection hL with h2 hL
  injection hL with h3 hL
  injection hL with h4 hL
  injection hL with h5 hL
  injection hL with h6 hL
  injection hL with h7 hL
  injection hL with h8 _
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

private theorem ite_bounded_val {r : Interval32} (c : Bool) (a b : Bounded32 r) :
    (if c then a else b).value = if c then a.value else b.value :=
  Bool.recOn c rfl rfl

private theorem weight_eq_of_val {rule : ValueRule} {a b : Weight rule}
    (h : a.value = b.value) : a = b := by
  rcases a with ⟨⟨_, _⟩⟩; rcases b with ⟨⟨_, _⟩⟩; cases h; rfl

private theorem slotOf_eq_iff {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} {idx : FeatIdx dim} :
    slotOf s1 idx = slotOf s2 idx ↔
      s1.weights.get idx = s2.weights.get idx ∧
      (s1.beta.get idx).value = (s2.beta.get idx).value ∧
      registers s1 idx = registers s2 idx :=
  ⟨fun h => ⟨weight_eq_of_val (congrArg Slot.weight h),
      congrArg Slot.beta h, congrArg Slot.regs h⟩,
    fun ⟨hw, hb, hr⟩ => by unfold slotOf; rw [hw, hb, hr]⟩

private theorem firstLoopElement_congr {cfg : Acorn.Config} {dim : Dimension}
    (s1 s2 : NumericState cfg dim) (idx : FeatIdx dim) (delta vDelta decay : Binary32)
    (hRails : s1.rails = s2.rails) (hSlot : slotOf s1 idx = slotOf s2 idx) :
    let r1 := s1.firstLoopElement idx delta vDelta decay
    let r2 := s2.firstLoopElement idx delta vDelta decay
    r1.2 = r2.2 ∧ slotOf r1.1 idx = slotOf r2.1 idx := by
  obtain ⟨hW, hB, hR⟩ := slotOf_eq_iff.mp hSlot
  have hF := registers_fields_eq hR
  have hSt : s1.stepSize idx = s2.stepSize idx := by
    rw [s1.stepSize_eq, s2.stepSize_eq]
    unfold LogStepSize.alpha
    rw [hB]
  have hSet : ∀ {α : Type} (v : Vector α dim.capacity) (x : α),
      (v.set idx.val x idx.isLt).get idx = x := by
    intro α v x
    rw [vector_get, Vector.getElem_set_self]
  refine ⟨?_, slotOf_eq_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · simp only [NumericState.firstLoopElement]
    rw [hF.1, hF.2.2.2.1]
  · simp only [NumericState.firstLoopElement, hSet]
    rw [hW, hF.1, hF.2.1]
  · simp only [NumericState.firstLoopElement, hSet, ite_bounded_val]
    rw [hW, hF.1, hF.2.1, hF.2.2.2.2.2.2.2.2, hB, hSt, hRails]
  · simp only [NumericState.firstLoopElement, registers, hSet, hW, hF.1, hF.2.1, hF.2.2.1,
      hF.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2]

private theorem firstLoop_go_lags {cfg : Acorn.Config} {dim : Dimension}
    (delta vDelta decay : Binary32) (state : NumericState cfg dim)
    (work : Array (FeatIdx dim)) (pos : Nat) :
    let res := NumericState.learnFirstLoopGo cfg delta vDelta decay state work pos
    res.transient.vOld = state.transient.vOld ∧
    res.transient.vDelta = state.transient.vDelta := by
  induction state, work, pos using
      NumericState.learnFirstLoopGo_induct cfg delta vDelta decay with
  | case1 state work pos valid idx0 next equation ih =>
    dsimp only [idx0] at equation ih
    let x := work[pos]'valid
    have hN : next = (state.firstLoopElement x delta vDelta decay).1 :=
      (congrArg Prod.fst equation).symm
    have hVO : (next.clearFeatureRegisters x).transient.vOld = state.transient.vOld := by
      rw [hN]; rfl
    have hVD : (next.clearFeatureRegisters x).transient.vDelta = state.transient.vDelta := by
      rw [hN]; rfl
    dsimp only
    rw [NumericState.learnFirstLoopGo_def, dite_eq_left valid]
    simp only [equation, ite_true]
    exact ⟨ih.1.trans hVO, ih.2.trans hVD⟩
  | case2 state work pos valid idx0 next prune equation noPrune ih =>
    dsimp only [idx0] at equation ih
    have hN : next = (state.firstLoopElement (work[pos]'valid) delta vDelta decay).1 :=
      (congrArg Prod.fst equation).symm
    have hVO : next.transient.vOld = state.transient.vOld := by rw [hN]; rfl
    have hVD : next.transient.vDelta = state.transient.vDelta := by rw [hN]; rfl
    dsimp only
    rw [NumericState.learnFirstLoopGo_def, dite_eq_left valid]
    simp only [equation, ite_eq_right noPrune]
    exact ⟨ih.1.trans hVO, ih.2.trans hVD⟩
  | case3 state work pos finished =>
    rw [NumericState.learnFirstLoopGo_def, dite_eq_right finished]
    exact ⟨rfl, rfl⟩

theorem firstLoop_pointwise {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (hUnique : st.transient.eligible.toList.Nodup)
    (delta vDelta decay : Binary32) :
    let next := st.learnFirstLoop cfg delta vDelta decay
    next.rails = st.rails ∧
    next.transient.vOld = st.transient.vOld ∧
    next.transient.vDelta = st.transient.vDelta ∧
    next.transient.eligible.toList.Nodup ∧
    (∀ idx, idx ∈ next.transient.eligible ↔
      idx ∈ st.transient.eligible ∧ (st.firstLoopElement idx delta vDelta decay).2 = false) ∧
    (∀ idx, idx ∉ st.transient.eligible →
      next.weights.get idx = st.weights.get idx ∧
      (next.beta.get idx).value = (st.beta.get idx).value ∧
      registers next idx = registers st idx) ∧
    (∀ idx, idx ∈ st.transient.eligible →
      let elem := st.firstLoopElement idx delta vDelta decay
      next.weights.get idx = elem.1.weights.get idx ∧
      (next.beta.get idx).value = (elem.1.beta.get idx).value ∧
      registers next idx =
        (if elem.2 then Vector.replicate 9 Binary32.zero else registers elem.1 idx)) := by
  let Pre : FeatIdx dim → Slot → Prop :=
    fun idx s => idx ∈ st.transient.eligible ∧ s = slotOf st idx
  let Post : FeatIdx dim → Slot → Prop :=
    fun idx s => idx ∈ st.transient.eligible ∧
      (st.firstLoopElement idx delta vDelta decay).2 = false ∧
      s = slotOf (st.firstLoopElement idx delta vDelta decay).1 idx
  let Out : FeatIdx dim → Slot → Prop :=
    fun idx s => (idx ∉ st.transient.eligible ∧ s = slotOf st idx) ∨
      (idx ∈ st.transient.eligible ∧ (st.firstLoopElement idx delta vDelta decay).2 = true ∧
        s = slotOf ((st.firstLoopElement idx delta vDelta decay).1.clearFeatureRegisters idx) idx)
  have hVisit : ∀ (current : NumericState cfg dim) (idx : FeatIdx dim),
      current.rails = st.rails → Pre idx (slotOf current idx) →
      ((current.firstLoopElement idx delta vDelta decay).2 = true →
        Out idx (slotOf ((current.firstLoopElement idx delta vDelta decay).1.clearFeatureRegisters
          idx) idx)) ∧
      ((current.firstLoopElement idx delta vDelta decay).2 = false →
        Post idx (slotOf (current.firstLoopElement idx delta vDelta decay).1 idx)) := by
    intro current idx hRails ⟨hMem, hSlot⟩
    have hCg := firstLoopElement_congr current st idx delta vDelta decay hRails hSlot
    refine ⟨fun hPr => Or.inr ⟨hMem, hCg.1.symm.trans hPr, ?_⟩,
      fun hKeep => ⟨hMem, hCg.1.symm.trans hKeep, hCg.2⟩⟩
    obtain ⟨hW, hB, _⟩ := slotOf_eq_iff.mp hCg.2
    apply slotOf_eq_iff.mpr
    refine ⟨?_, ?_, ?_⟩
    · rw [(clear_feature_knowledge _ idx idx).1, (clear_feature_knowledge _ idx idx).1]
      exact hW
    · rw [(clear_feature_knowledge _ idx idx).2, (clear_feature_knowledge _ idx idx).2]
      exact hB
    · rw [clear_feature_self, clear_feature_self]
  have hSlots := first_loop_slots Pre Post Out delta vDelta decay st.rails hVisit st rfl hUnique
    (fun idx hMem => ⟨hMem, rfl⟩) (fun idx hNot => Or.inl ⟨hNot, rfl⟩)
  have hLags : (st.learnFirstLoop cfg delta vDelta decay).transient.vOld = st.transient.vOld ∧
      (st.learnFirstLoop cfg delta vDelta decay).transient.vDelta = st.transient.vDelta := by
    rw [NumericState.learnFirstLoop_def]
    exact firstLoop_go_lags delta vDelta decay
      { st with transient := { st.transient with eligible := #[] } } st.transient.eligible 0
  have hMemIff : ∀ idx, idx ∈ (st.learnFirstLoop cfg delta vDelta decay).transient.eligible ↔
      idx ∈ st.transient.eligible ∧
        (st.firstLoopElement idx delta vDelta decay).2 = false := by
    intro idx
    constructor
    · intro hIn
      have hP := hSlots.2.2.1 idx hIn
      exact ⟨hP.1, hP.2.1⟩
    · rintro ⟨hIn, hKeep⟩
      by_contra hOut
      rcases hSlots.2.2.2 idx hOut with ⟨hNot, _⟩ | ⟨_, hPr, _⟩
      · exact hNot hIn
      · rw [hKeep] at hPr
        contradiction
  refine ⟨hSlots.1, hLags.1, hLags.2, hSlots.2.1, hMemIff, ?_, ?_⟩
  · intro idx hNot
    have hOut : idx ∉ (st.learnFirstLoop cfg delta vDelta decay).transient.eligible :=
      fun hIn => hNot ((hMemIff idx).mp hIn).1
    rcases hSlots.2.2.2 idx hOut with ⟨_, hEq⟩ | ⟨hIn, _⟩
    · exact slotOf_eq_iff.mp hEq
    · exact absurd hIn hNot
  · intro idx hMem
    dsimp only
    cases hPr : (st.firstLoopElement idx delta vDelta decay).2
    · have hIn := (hMemIff idx).mpr ⟨hMem, hPr⟩
      simpa only [Bool.false_eq_true, ite_false] using slotOf_eq_iff.mp (hSlots.2.2.1 idx hIn).2.2
    · have hOut : idx ∉ (st.learnFirstLoop cfg delta vDelta decay).transient.eligible := by
        intro hIn
        have hF := ((hMemIff idx).mp hIn).2
        rw [hPr] at hF
        contradiction
      rcases hSlots.2.2.2 idx hOut with ⟨hNot, _⟩ | ⟨_, _, hEq⟩
      · exact absurd hMem hNot
      · obtain ⟨hW, hB, hR⟩ := slotOf_eq_iff.mp hEq
        rw [(clear_feature_knowledge _ idx idx).1] at hW
        rw [(clear_feature_knowledge _ idx idx).2] at hB
        rw [clear_feature_self] at hR
        simpa only [ite_true] using And.intro hW (And.intro hB hR)

private theorem logStep_project_rails_eq {cfg : Acorn.Config} {r1 r2 : StepSizeRails cfg}
    (hr : r1 = r2) (x : Binary32) :
    (LogStepSize.project r1 x).value = (LogStepSize.project r2 x).value := by
  subst hr; rfl

private theorem secondLoopElement_congr {cfg : Acorn.Config} {dim : Dimension}
    (overshoot : Bool) (e t : Binary32) (s1 s2 : NumericState cfg dim)
    (v1 v2 : Binary32) (idx : FeatIdx dim)
    (hRails : s1.rails = s2.rails) (hSlot : slotOf s1 idx = slotOf s2 idx) :
    slotOf (NumericState.secondLoopElement cfg overshoot e t s1 v1 idx).1 idx =
      slotOf (NumericState.secondLoopElement cfg overshoot e t s2 v2 idx).1 idx := by
  obtain ⟨hW, hB, hR⟩ := slotOf_eq_iff.mp hSlot
  have hF := registers_fields_eq hR
  have hSet : ∀ {α : Type} (v : Vector α dim.capacity) (x : α),
      (v.set idx.val x idx.isLt).get idx = x := by
    intro α v x
    rw [vector_get, Vector.getElem_set_self]
  have hA : (s1.beta.get idx).alpha = (s2.beta.get idx).alpha := by
    unfold LogStepSize.alpha
    rw [hB]
  apply slotOf_eq_iff.mpr
  cases overshoot
  · simp only [NumericState.secondLoopElement, NumericState.secondLoopElementAt, registers, hSet,
      hW, hB, hA, hF.1, hF.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1,
      hF.2.2.2.2.2.2.2.2, Bool.false_eq_true, ite_false, and_self]
  · simp only [NumericState.secondLoopElement, NumericState.secondLoopElementAt,
      NumericState.writeBetaValue, registers, hSet, hW, hB, hA, hRails, hF.1, hF.2.2.1,
      hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1,
      hF.2.2.2.2.2.2.2.2, ite_true]
    exact ⟨trivial, logStep_project_rails_eq hRails _, trivial⟩

private theorem second_fold_lags {cfg : Acorn.Config} {dim : Dimension}
    (overshoot : Bool) (e t : Binary32) (indices : List (FeatIdx dim))
    (s : NumericState cfg dim) (vd : Binary32) :
    let res := (indices.foldl (fun p i =>
      NumericState.secondLoopElement cfg overshoot e t p.1 p.2 i) (s, vd)).1
    res.transient.vOld = s.transient.vOld ∧ res.transient.vDelta = s.transient.vDelta := by
  induction indices generalizing s vd with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    rw [List.foldl_cons]
    have hIh := ih (NumericState.secondLoopElement cfg overshoot e t s vd a).1
      (NumericState.secondLoopElement cfg overshoot e t s vd a).2
    cases overshoot <;> exact hIh

private theorem second_fold_vDelta {cfg : Acorn.Config} {dim : Dimension}
    (overshoot : Bool) (e t : Binary32) (indices : List (FeatIdx dim))
    (s : NumericState cfg dim) (vd : Binary32) :
    (indices.foldl (fun p i =>
      NumericState.secondLoopElement cfg overshoot e t p.1 p.2 i) (s, vd)).2 =
      Binary32.sumFrom vd (indices.map fun idx => (s.transient.deltaWeight.get idx).value) := by
  induction indices generalizing s vd with
  | nil =>
    rw [Binary32.sumFrom_def]
    rfl
  | cons a rest ih =>
    rw [List.foldl_cons, List.map_cons]
    have hDW : ∀ idx : FeatIdx dim,
        ((NumericState.secondLoopElement cfg overshoot e t s vd a).1.transient.deltaWeight.get
          idx).value = (s.transient.deltaWeight.get idx).value := by
      intro idx
      cases overshoot <;> rfl
    have hMap : rest.map (fun idx =>
        ((NumericState.secondLoopElement cfg overshoot e t s vd a).1.transient.deltaWeight.get
          idx).value) = rest.map (fun idx => (s.transient.deltaWeight.get idx).value) :=
      List.map_congr_left (fun idx _ => hDW idx)
    rw [ih, hMap]
    have hV2 : (NumericState.secondLoopElement cfg overshoot e t s vd a).2 =
        vd.add (s.transient.deltaWeight.get a).value := by
      cases overshoot <;> rfl
    rw [hV2]
    simp only [Binary32.sumFrom_def]
    rfl

theorem secondLoop_pointwise {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (features : SwiftTd.ActiveSet dim) (vDelta : Binary32) :
    let rate := Binary32.sumFrom .zero (features.indices.map fun idx => (st.beta.get idx).alpha)
    let overshoot := cfg.eta.less rate
    let e := if overshoot then rate else cfg.eta
    let t := Binary32.sumFrom .zero
      (features.indices.map fun idx => (st.transient.z.get idx).value)
    let out := st.learnSecondLoop cfg features vDelta
    out.2 = Binary32.sumFrom vDelta
      (features.indices.map fun idx => (st.transient.deltaWeight.get idx).value) ∧
    out.1.rails = st.rails ∧
    out.1.transient.vOld = st.transient.vOld ∧
    out.1.transient.vDelta = st.transient.vDelta ∧
    out.1.transient.eligible.toList = st.transient.eligible.toList ++
      features.indices.filter (fun idx => (st.transient.z.get idx).value.isZero) ∧
    (∀ idx, idx ∉ features.indices →
      out.1.weights.get idx = st.weights.get idx ∧
      (out.1.beta.get idx).value = (st.beta.get idx).value ∧
      registers out.1 idx = registers st idx) ∧
    (∀ idx, idx ∈ features.indices →
      let step1 := (NumericState.secondLoopElement cfg overshoot e t st .zero idx).1
      out.1.weights.get idx = step1.weights.get idx ∧
      (out.1.beta.get idx).value = (step1.beta.get idx).value ∧
      registers out.1 idx = registers step1 idx) := by
  dsimp only
  let rate := Binary32.sumFrom .zero (features.indices.map fun idx => (st.beta.get idx).alpha)
  let overshoot := cfg.eta.less rate
  let e := if overshoot then rate else cfg.eta
  let t := Binary32.sumFrom .zero
    (features.indices.map fun idx => (st.transient.z.get idx).value)
  let Pre : FeatIdx dim → Slot → Prop := fun idx s => s = slotOf st idx
  let Post : FeatIdx dim → Slot → Prop :=
    fun idx s => s = slotOf (NumericState.secondLoopElement cfg overshoot e t st .zero idx).1 idx
  have hSlots := second_loop_slots Pre Post (fun _ => True) st.rails st features vDelta
    (fun current vd' idx hRails _ hSlot =>
      ⟨secondLoopElement_congr overshoot e t current st vd' .zero idx hRails hSlot, trivial⟩)
    rfl trivial (fun _ _ => rfl)
  have hLags : (st.learnSecondLoop cfg features vDelta).1.transient.vOld = st.transient.vOld ∧
      (st.learnSecondLoop cfg features vDelta).1.transient.vDelta = st.transient.vDelta := by
    rw [NumericState.learnSecondLoop_eq_sumFrom]
    exact second_fold_lags overshoot e t features.indices st vDelta
  have hVd : (st.learnSecondLoop cfg features vDelta).2 = Binary32.sumFrom vDelta
      (features.indices.map fun idx => (st.transient.deltaWeight.get idx).value) := by
    rw [NumericState.learnSecondLoop_eq_sumFrom]
    exact second_fold_vDelta overshoot e t features.indices st vDelta
  refine ⟨hVd, hSlots.1, hLags.1, hLags.2, second_loop_eligible st features vDelta, ?_, ?_⟩
  · intro idx hAbs
    exact slotOf_eq_iff.mp (hSlots.2.2.2 idx hAbs)
  · intro idx hMem
    exact slotOf_eq_iff.mp (hSlots.2.2.1 idx hMem)

theorem swapRemove_toList_perm {α : Type} (items : Array α) (pos : Nat)
    (h : pos < items.size) :
    (SwiftTd.swapRemove items pos h).toList.Perm (items.toList.eraseIdx pos) := by
  by_cases hLast : pos = items.size - 1
  · have hEq : (SwiftTd.swapRemove items pos h).toList = items.toList.eraseIdx pos := by
      apply List.ext_getElem
      · rw [Array.length_toList, swap_remove_size, List.length_eraseIdx, Array.length_toList,
          ite_eq_left h]
      · intro i hi1 _
        have hiLt : i < items.size - 1 := by
          rwa [Array.length_toList, swap_remove_size] at hi1
        have hLtPos : i < pos := hLast ▸ hiLt
        rw [Array.getElem_toList, swap_remove_get, ite_eq_right (Nat.ne_of_gt hLtPos),
          List.getElem_eraseIdx, dite_eq_left hLtPos]
        rfl
    rw [hEq]
  · have hLt : pos < items.size - 1 := Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt h) hLast
    have hLastLt : items.size - 1 < items.size := Nat.sub_lt (Nat.zero_lt_of_lt h) Nat.one_pos
    let pref := items.toList.take pos
    let mid := (items.toList.drop (pos + 1)).dropLast
    let last := items[items.size - 1]'hLastLt
    have hPrefLen : pref.length = pos := by
      rw [List.length_take, Array.length_toList, Nat.min_eq_left (Nat.le_of_lt h)]
    have hMidLen : mid.length = items.size - 2 - pos := by
      rw [List.length_dropLast, List.length_drop, Array.length_toList,
        Nat.sub_sub, Nat.add_comm pos 2, ← Nat.sub_sub]
    have hPLLen : (pref ++ [last]).length = pos + 1 := by
      rw [List.length_append, List.length_singleton, hPrefLen]
    have hPosLe2 : pos ≤ items.size - 2 :=
      Nat.sub_sub items.size 1 1 ▸ Nat.le_sub_one_of_lt hLt
    have hPMLen : (pref ++ mid).length = items.size - 2 := by
      rw [List.length_append, hPrefLen, hMidLen, Nat.add_sub_cancel' hPosLe2]
    have hSub21 : items.size - 2 + 1 = items.size - 1 := by
      have hPos1 : 1 ≤ items.size - 1 :=
        Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le pos) hLt)
      rw [show items.size - 2 = items.size - 1 - 1 from (Nat.sub_sub items.size 1 1).symm,
        Nat.sub_add_cancel hPos1]
    have hLhs : (SwiftTd.swapRemove items pos h).toList = pref ++ [last] ++ mid := by
      apply List.ext_getElem
      · rw [Array.length_toList, swap_remove_size, List.length_append, hPLLen, hMidLen,
          Nat.add_right_comm, Nat.add_sub_cancel' hPosLe2, hSub21]
      · intro i hi1 _
        have hiLt : i < items.size - 1 := by
          rwa [Array.length_toList, swap_remove_size] at hi1
        rw [Array.getElem_toList, swap_remove_get]
        by_cases h1 : i < pos
        · rw [ite_eq_right (Nat.ne_of_gt h1),
            List.getElem_append_left (hPLLen ▸ Nat.lt_succ_of_lt h1),
            List.getElem_append_left (hPrefLen ▸ h1), List.getElem_take, Array.getElem_toList]
        · by_cases h2 : i = pos
          · subst h2
            rw [ite_eq_left rfl, List.getElem_append_left (hPLLen ▸ Nat.lt_succ_self i),
              List.getElem_append_right (Nat.le_of_eq hPrefLen)]
            simp only [hPrefLen, Nat.sub_self, List.getElem_cons_zero, last]
          · have hGt : pos < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)
            rw [ite_eq_right (Nat.ne_of_lt hGt), List.getElem_append_right (hPLLen ▸ hGt)]
            simp only [mid, List.getElem_dropLast, List.getElem_drop, hPLLen, Array.getElem_toList]
            congr 1
            exact (Nat.add_sub_of_le hGt).symm
    have hRhs : items.toList.eraseIdx pos = pref ++ mid ++ [last] := by
      apply List.ext_getElem
      · rw [List.length_eraseIdx, Array.length_toList, ite_eq_left h, List.length_append,
          List.length_singleton, hPMLen, hSub21]
      · intro i hi1 _
        have hiLt : i < items.size - 1 := by
          rwa [List.length_eraseIdx, Array.length_toList, ite_eq_left h] at hi1
        by_cases h1 : i < pos
        · rw [List.getElem_eraseIdx, dite_eq_left h1,
            List.getElem_append_left (hPMLen ▸ Nat.lt_of_lt_of_le h1 hPosLe2),
            List.getElem_append_left (hPrefLen ▸ h1), List.getElem_take]
        · rw [List.getElem_eraseIdx, dite_eq_right h1]
          have hGe : pos ≤ i := Nat.le_of_not_lt h1
          by_cases h2 : i < items.size - 2
          · rw [List.getElem_append_left (hPMLen ▸ h2),
              List.getElem_append_right (hPrefLen ▸ hGe)]
            simp only [mid, List.getElem_dropLast, List.getElem_drop, hPrefLen]
            congr 1
            rw [Nat.add_comm pos 1, Nat.add_assoc, Nat.add_sub_of_le hGe, Nat.add_comm]
          · have hEqIdx : i = items.size - 2 :=
              Nat.le_antisymm
                (Nat.le_of_lt_succ (by rw [Nat.succ_eq_add_one, hSub21]; exact hiLt))
                (Nat.le_of_not_lt h2)
            rw [List.getElem_append_right (hPMLen ▸ Nat.le_of_not_lt h2)]
            have hiEq : i - (pref ++ mid).length = 0 := by rw [hPMLen, hEqIdx, Nat.sub_self]
            simp only [hiEq, List.getElem_cons_zero, last, Array.getElem_toList]
            congr 1
            rw [hEqIdx, hSub21]
    rw [hLhs, hRhs, List.append_assoc, List.append_assoc]
    exact List.Perm.append_left pref (List.perm_append_comm)

theorem swapRemove_mem_iff {α : Type} (items : Array α) (pos : Nat)
    (h : pos < items.size) (hNd : items.toList.Nodup) (x : α) :
    x ∈ SwiftTd.swapRemove items pos h ↔ x ∈ items ∧ x ≠ items[pos] := by
  constructor
  · intro hMem
    refine ⟨swap_remove_subset items pos h x hMem, ?_⟩
    intro hEq
    subst hEq
    exact swap_remove_absent items pos h hNd hMem
  · rintro ⟨hMem, hNe⟩
    exact swap_remove_preserves_other items pos h x hNe hMem

theorem swapRemove_toList_perm_erase {α : Type} [BEq α] [LawfulBEq α]
    (items : Array α) (pos : Nat) (h : pos < items.size) (hNd : items.toList.Nodup) :
    (SwiftTd.swapRemove items pos h).toList.Perm (items.toList.erase items[pos]) := by
  rw [List.perm_ext_iff_of_nodup (swap_remove_nodup items pos h hNd) (hNd.erase _)]
  intro x
  rw [Array.mem_toList_iff, swapRemove_mem_iff items pos h hNd, hNd.mem_erase_iff,
    Array.mem_toList_iff, and_comm]

theorem firstLoop_eligible_perm {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (hUnique : st.transient.eligible.toList.Nodup)
    (delta vDelta decay : Binary32) :
    (st.learnFirstLoop cfg delta vDelta decay).transient.eligible.toList.Perm
      (st.transient.eligible.toList.filter fun idx =>
        !(st.firstLoopElement idx delta vDelta decay).2) := by
  have hPw := firstLoop_pointwise st hUnique delta vDelta decay
  rw [List.perm_ext_iff_of_nodup hPw.2.2.2.1 (hUnique.filter _)]
  intro idx
  rw [Array.mem_toList_iff, hPw.2.2.2.2.1, List.mem_filter, Array.mem_toList_iff,
    Bool.not_eq_true']

private theorem firstLoopGo_no_prune_eq {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (delta vDelta decay : Binary32)
    (cur : NumericState cfg dim) (work : Array (FeatIdx dim)) (pos : Nat)
    (hRails : cur.rails = st.rails) (hUnique : work.toList.Nodup)
    (hTodo : ∀ i (hi : i < work.size), pos ≤ i →
      slotOf cur (work[i]'hi) = slotOf st (work[i]'hi) ∧
      (st.firstLoopElement (work[i]'hi) delta vDelta decay).2 = false) :
    (NumericState.learnFirstLoopGo cfg delta vDelta decay cur work pos).transient.eligible =
      work := by
  induction cur, work, pos using
      NumericState.learnFirstLoopGo_induct cfg delta vDelta decay with
  | case1 cur work pos valid idx0 next equation ih =>
    dsimp only [idx0] at equation
    let x := work[pos]'valid
    have hAt := hTodo pos valid le_rfl
    have hCg := firstLoopElement_congr cur st x delta vDelta decay hRails hAt.1
    have hPr : (cur.firstLoopElement x delta vDelta decay).2 = true :=
      congrArg Prod.snd equation
    dsimp only at hCg
    rw [hPr] at hCg
    have hFalse := hCg.1.trans hAt.2
    contradiction
  | case2 cur work pos valid idx0 next prune equation noPrune ih =>
    dsimp only [idx0] at equation ih
    let x := work[pos]'valid
    have hN : next = (cur.firstLoopElement x delta vDelta decay).1 :=
      (congrArg Prod.fst equation).symm
    have hNextRails : next.rails = st.rails := by
      rw [hN]
      exact (first_element_rails cur x delta vDelta decay).trans hRails
    rw [NumericState.learnFirstLoopGo_def, dite_eq_left valid]
    simp only [equation, ite_eq_right noPrune]
    refine ih hNextRails hUnique fun i hi hGe => ?_
    have hGt : pos < i := Nat.lt_of_succ_le hGe
    have hNe : x ≠ work[i]'hi := fun hEq =>
      Nat.ne_of_lt hGt ((array_nodup_iff work).mp hUnique pos i valid hi hEq)
    have hAt := hTodo i hi (Nat.le_of_lt hGt)
    refine ⟨?_, hAt.2⟩
    rw [hN, slotOf_first_other cur x (work[i]'hi) hNe delta vDelta decay]
    exact hAt.1
  | case3 cur work pos finished =>
    rw [NumericState.learnFirstLoopGo_def, dite_eq_right finished]

theorem firstLoop_eligible_eq_of_none_pruned {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (hUnique : st.transient.eligible.toList.Nodup)
    (delta vDelta decay : Binary32)
    (hKeep : ∀ idx ∈ st.transient.eligible,
      (st.firstLoopElement idx delta vDelta decay).2 = false) :
    (st.learnFirstLoop cfg delta vDelta decay).transient.eligible = st.transient.eligible := by
  rw [NumericState.learnFirstLoop_def]
  exact firstLoopGo_no_prune_eq st delta vDelta decay
    { st with transient := { st.transient with eligible := #[] } }
    st.transient.eligible 0 rfl hUnique fun i hi _ => ⟨rfl, hKeep _ (Array.getElem_mem hi)⟩

theorem retireIndex_eligible_perm {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (hUnique : st.transient.eligible.toList.Nodup)
    (feature : FeatIdx dim) :
    (st.retireIndex feature).transient.eligible.toList.Perm
      (st.transient.eligible.toList.erase feature) := by
  rw [NumericState.retireIndex_def]
  split
  · rename_i pos found
    obtain ⟨valid, same, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    have hEq : st.transient.eligible[pos]'valid = feature := beq_iff_eq.mp same
    have hPerm := swapRemove_toList_perm_erase st.transient.eligible pos valid hUnique
    rwa [hEq] at hPerm
  · rename_i found
    have hAbs : feature ∉ st.transient.eligible.toList := by
      intro hMem
      have hNo := Array.findIdx?_eq_none_iff.mp found feature (Array.mem_toList_iff.mp hMem)
      rw [beq_self_eq_true] at hNo
      cases hNo
    rw [List.erase_of_not_mem hAbs]
    exact List.Perm.refl _

structure EligibleOrderEquiv {cfg : Acorn.Config} {dim : Dimension}
    (s1 s2 : NumericState cfg dim) : Prop where
  rails : s1.rails = s2.rails
  weights : s1.weights = s2.weights
  beta : ∀ idx, (s1.beta.get idx).value = (s2.beta.get idx).value
  regs : ∀ idx, registers s1 idx = registers s2 idx
  vOld : s1.transient.vOld = s2.transient.vOld
  vDelta : s1.transient.vDelta = s2.transient.vDelta
  eligiblePerm : s1.transient.eligible.toList.Perm s2.transient.eligible.toList

theorem EligibleOrderEquiv.refl {cfg : Acorn.Config} {dim : Dimension}
    (s : NumericState cfg dim) : EligibleOrderEquiv s s where
  rails := rfl
  weights := rfl
  beta _ := rfl
  regs _ := rfl
  vOld := rfl
  vDelta := rfl
  eligiblePerm := List.Perm.refl _

theorem EligibleOrderEquiv.symm {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2) :
    EligibleOrderEquiv s2 s1 where
  rails := h.rails.symm
  weights := h.weights.symm
  beta idx := (h.beta idx).symm
  regs idx := (h.regs idx).symm
  vOld := h.vOld.symm
  vDelta := h.vDelta.symm
  eligiblePerm := h.eligiblePerm.symm

theorem EligibleOrderEquiv.trans {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 s3 : NumericState cfg dim}
    (h12 : EligibleOrderEquiv s1 s2) (h23 : EligibleOrderEquiv s2 s3) :
    EligibleOrderEquiv s1 s3 where
  rails := h12.rails.trans h23.rails
  weights := h12.weights.trans h23.weights
  beta idx := (h12.beta idx).trans (h23.beta idx)
  regs idx := (h12.regs idx).trans (h23.regs idx)
  vOld := h12.vOld.trans h23.vOld
  vDelta := h12.vDelta.trans h23.vDelta
  eligiblePerm := h12.eligiblePerm.trans h23.eligiblePerm

theorem EligibleOrderEquiv.slotOf_eq {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2) (idx : FeatIdx dim) :
    slotOf s1 idx = slotOf s2 idx :=
  slotOf_eq_iff.mpr ⟨by rw [h.weights], h.beta idx, h.regs idx⟩

theorem EligibleOrderEquiv.linearPrediction_eq {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2)
    (features : SwiftTd.ActiveSet dim) :
    s1.linearPrediction features = s2.linearPrediction features := by
  rw [NumericState.linearPrediction_eq_sumFrom, NumericState.linearPrediction_eq_sumFrom,
    h.weights]

theorem EligibleOrderEquiv.predict_eq {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2)
    (features : SwiftTd.ActiveSet dim) :
    s1.predict features = s2.predict features := by
  rw [NumericState.predict_def, NumericState.predict_def]
  exact h.linearPrediction_eq features

theorem EligibleOrderEquiv.coreInv {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2) (hCore : CoreInv s1) :
    CoreInv s2 := by
  refine ⟨fun idx hAbs => ?_, fun idx => ?_⟩
  · rw [← h.regs idx]
    exact hCore.1 idx fun hIn => hAbs
      (Array.mem_toList_iff.mp (h.eligiblePerm.subset (Array.mem_toList_iff.mpr hIn)))
  · rw [← (registers_fields_eq (h.regs idx)).2.2.2.1]
    exact hCore.2 idx

theorem EligibleOrderEquiv.firstLoop {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2)
    (hUnique : s1.transient.eligible.toList.Nodup) (delta vDelta decay : Binary32) :
    EligibleOrderEquiv
      (s1.learnFirstLoop cfg delta vDelta decay)
      (s2.learnFirstLoop cfg delta vDelta decay) := by
  have hUnique2 : s2.transient.eligible.toList.Nodup := h.eligiblePerm.nodup_iff.mp hUnique
  have hPw1 := firstLoop_pointwise s1 hUnique delta vDelta decay
  have hPw2 := firstLoop_pointwise s2 hUnique2 delta vDelta decay
  have hMemIff : ∀ idx, idx ∈ s1.transient.eligible ↔ idx ∈ s2.transient.eligible :=
    fun idx => by
      rw [← Array.mem_toList_iff, ← Array.mem_toList_iff]
      exact h.eligiblePerm.mem_iff
  have hElem : ∀ idx,
      (s1.firstLoopElement idx delta vDelta decay).2 =
        (s2.firstLoopElement idx delta vDelta decay).2 ∧
      slotOf (s1.firstLoopElement idx delta vDelta decay).1 idx =
        slotOf (s2.firstLoopElement idx delta vDelta decay).1 idx :=
    fun idx => firstLoopElement_congr s1 s2 idx delta vDelta decay h.rails (h.slotOf_eq idx)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hPw1.1.trans (h.rails.trans hPw2.1.symm)
  · apply Vector.ext
    intro i hi
    let idx : FeatIdx dim := ⟨i, hi⟩
    change (s1.learnFirstLoop cfg delta vDelta decay).weights.get idx =
      (s2.learnFirstLoop cfg delta vDelta decay).weights.get idx
    by_cases hMem : idx ∈ s1.transient.eligible
    · have hMem2 := (hMemIff idx).mp hMem
      rw [(hPw1.2.2.2.2.2.2 idx hMem).1, (hPw2.2.2.2.2.2.2 idx hMem2).1]
      exact (slotOf_eq_iff.mp (hElem idx).2).1
    · have hMem2 : idx ∉ s2.transient.eligible := fun hm => hMem ((hMemIff idx).mpr hm)
      rw [(hPw1.2.2.2.2.2.1 idx hMem).1, (hPw2.2.2.2.2.2.1 idx hMem2).1, h.weights]
  · intro idx
    by_cases hMem : idx ∈ s1.transient.eligible
    · have hMem2 := (hMemIff idx).mp hMem
      rw [(hPw1.2.2.2.2.2.2 idx hMem).2.1, (hPw2.2.2.2.2.2.2 idx hMem2).2.1]
      exact (slotOf_eq_iff.mp (hElem idx).2).2.1
    · have hMem2 : idx ∉ s2.transient.eligible := fun hm => hMem ((hMemIff idx).mpr hm)
      rw [(hPw1.2.2.2.2.2.1 idx hMem).2.1, (hPw2.2.2.2.2.2.1 idx hMem2).2.1, h.beta idx]
  · intro idx
    by_cases hMem : idx ∈ s1.transient.eligible
    · have hMem2 := (hMemIff idx).mp hMem
      rw [(hPw1.2.2.2.2.2.2 idx hMem).2.2, (hPw2.2.2.2.2.2.2 idx hMem2).2.2,
        (hElem idx).1, (slotOf_eq_iff.mp (hElem idx).2).2.2]
    · have hMem2 : idx ∉ s2.transient.eligible := fun hm => hMem ((hMemIff idx).mpr hm)
      rw [(hPw1.2.2.2.2.2.1 idx hMem).2.2, (hPw2.2.2.2.2.2.1 idx hMem2).2.2, h.regs idx]
  · exact hPw1.2.1.trans (h.vOld.trans hPw2.2.1.symm)
  · exact hPw1.2.2.1.trans (h.vDelta.trans hPw2.2.2.1.symm)
  · have hP1 := firstLoop_eligible_perm s1 hUnique delta vDelta decay
    have hP2 := firstLoop_eligible_perm s2 hUnique2 delta vDelta decay
    have hF : (fun idx => !(s1.firstLoopElement idx delta vDelta decay).2) =
        (fun idx => !(s2.firstLoopElement idx delta vDelta decay).2) := by
      funext idx
      rw [(hElem idx).1]
    rw [hF] at hP1
    exact hP1.trans ((h.eligiblePerm.filter _).trans hP2.symm)

theorem EligibleOrderEquiv.secondLoop {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2)
    (features : SwiftTd.ActiveSet dim) (vDelta : Binary32) :
    EligibleOrderEquiv
        (s1.learnSecondLoop cfg features vDelta).1
        (s2.learnSecondLoop cfg features vDelta).1 ∧
      (s1.learnSecondLoop cfg features vDelta).2 =
        (s2.learnSecondLoop cfg features vDelta).2 := by
  have hPw1 := secondLoop_pointwise s1 features vDelta
  have hPw2 := secondLoop_pointwise s2 features vDelta
  have hRate : Binary32.sumFrom .zero (features.indices.map fun idx => (s1.beta.get idx).alpha) =
      Binary32.sumFrom .zero (features.indices.map fun idx => (s2.beta.get idx).alpha) := by
    congr 1
    apply List.map_congr_left
    intro idx _
    unfold LogStepSize.alpha
    rw [h.beta idx]
  have hT : Binary32.sumFrom .zero
        (features.indices.map fun idx => (s1.transient.z.get idx).value) =
      Binary32.sumFrom .zero
        (features.indices.map fun idx => (s2.transient.z.get idx).value) := by
    congr 1
    apply List.map_congr_left
    intro idx _
    exact (registers_fields_eq (h.regs idx)).1
  have hDW : features.indices.map (fun idx => (s1.transient.deltaWeight.get idx).value) =
      features.indices.map (fun idx => (s2.transient.deltaWeight.get idx).value) :=
    List.map_congr_left fun idx _ => (registers_fields_eq (h.regs idx)).2.2.2.2.1
  have hVd : (s1.learnSecondLoop cfg features vDelta).2 =
      (s2.learnSecondLoop cfg features vDelta).2 := by
    rw [hPw1.1, hPw2.1, hDW]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hVd⟩
  · exact hPw1.2.1.trans (h.rails.trans hPw2.2.1.symm)
  · rw [second_loop_weights, second_loop_weights, h.weights]
  · intro idx
    by_cases hMem : idx ∈ features.indices
    · rw [(hPw1.2.2.2.2.2.2 idx hMem).2.1, (hPw2.2.2.2.2.2.2 idx hMem).2.1, hRate, hT]
      exact (slotOf_eq_iff.mp (secondLoopElement_congr _ _ _ s1 s2 .zero .zero idx
        h.rails (h.slotOf_eq idx))).2.1
    · rw [(hPw1.2.2.2.2.2.1 idx hMem).2.1, (hPw2.2.2.2.2.2.1 idx hMem).2.1, h.beta idx]
  · intro idx
    by_cases hMem : idx ∈ features.indices
    · rw [(hPw1.2.2.2.2.2.2 idx hMem).2.2, (hPw2.2.2.2.2.2.2 idx hMem).2.2, hRate, hT]
      exact (slotOf_eq_iff.mp (secondLoopElement_congr _ _ _ s1 s2 .zero .zero idx
        h.rails (h.slotOf_eq idx))).2.2
    · rw [(hPw1.2.2.2.2.2.1 idx hMem).2.2, (hPw2.2.2.2.2.2.1 idx hMem).2.2, h.regs idx]
  · exact hPw1.2.2.1.trans (h.vOld.trans hPw2.2.2.1.symm)
  · exact hPw1.2.2.2.1.trans (h.vDelta.trans hPw2.2.2.2.1.symm)
  · rw [hPw1.2.2.2.2.1, hPw2.2.2.2.2.1]
    have hFilt : features.indices.filter (fun idx => (s1.transient.z.get idx).value.isZero) =
        features.indices.filter (fun idx => (s2.transient.z.get idx).value.isZero) :=
      List.filter_congr fun idx _ => by rw [(registers_fields_eq (h.regs idx)).1]
    rw [hFilt]
    exact h.eligiblePerm.append_right _

theorem EligibleOrderEquiv.step {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2)
    (hUnique : s1.transient.eligible.toList.Nodup)
    (features : SwiftTd.ActiveSet dim) (reward : Binary32) :
    EligibleOrderEquiv (s1.step cfg features reward).1 (s2.step cfg features reward).1 ∧
      (s1.step cfg features reward).2 = (s2.step cfg features reward).2 := by
  have hv := h.linearPrediction_eq features
  rw [NumericState.step_def, NumericState.step_def]
  dsimp only
  rw [hv, h.vOld, h.vDelta]
  have hFirst := h.firstLoop hUnique
    ((reward.add (cfg.rule.gamma.mul (s2.linearPrediction features))).sub s2.transient.vOld)
    s2.transient.vDelta (cfg.rule.gamma.mul cfg.lambda)
  have hSecond := hFirst.secondLoop features .zero
  refine ⟨⟨hSecond.1.rails, hSecond.1.weights, hSecond.1.beta, hSecond.1.regs, rfl, hSecond.2,
    hSecond.1.eligiblePerm⟩, rfl⟩

theorem EligibleOrderEquiv.retireIndex {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2)
    (hUnique : s1.transient.eligible.toList.Nodup) (feature : FeatIdx dim) :
    EligibleOrderEquiv (s1.retireIndex feature) (s2.retireIndex feature) := by
  have hUnique2 : s2.transient.eligible.toList.Nodup := h.eligiblePerm.nodup_iff.mp hUnique
  have hSelf1 := retire_registers s1 feature
  have hSelf2 := retire_registers s2 feature
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [retire_rails, retire_rails, h.rails]
  · apply Vector.ext
    intro i hi
    let idx : FeatIdx dim := ⟨i, hi⟩
    change (s1.retireIndex feature).weights.get idx = (s2.retireIndex feature).weights.get idx
    by_cases hEq : feature = idx
    · subst hEq
      exact weight_eq_of_val (hSelf1.2.1.trans hSelf2.2.1.symm)
    · exact weight_eq_of_val (by
        rw [retire_weight_other s1 feature idx hEq, retire_weight_other s2 feature idx hEq,
          h.weights])
  · intro idx
    by_cases hEq : feature = idx
    · subst hEq
      rw [hSelf1.2.2.1, hSelf2.2.2.1, h.rails]
    · have hO1 := retire_other s1 feature idx hEq
      have hO2 := retire_other s2 feature idx hEq
      exact (slotOf_eq_iff.mp (hO1.trans ((h.slotOf_eq idx).trans hO2.symm))).2.1
  · intro idx
    by_cases hEq : feature = idx
    · subst hEq
      exact hSelf1.1.trans hSelf2.1.symm
    · have hO1 := retire_other s1 feature idx hEq
      have hO2 := retire_other s2 feature idx hEq
      exact (slotOf_eq_iff.mp (hO1.trans ((h.slotOf_eq idx).trans hO2.symm))).2.2
  · exact hSelf1.2.2.2.1.trans (h.vOld.trans hSelf2.2.2.2.1.symm)
  · exact hSelf1.2.2.2.2.trans (h.vDelta.trans hSelf2.2.2.2.2.symm)
  · exact (retireIndex_eligible_perm s1 hUnique feature).trans
      ((h.eligiblePerm.erase feature).trans (retireIndex_eligible_perm s2 hUnique2 feature).symm)

theorem EligibleOrderEquiv.clearTransient {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2) :
    EligibleOrderEquiv s1.clearTransient s2.clearTransient := by
  rw [NumericState.clearTransient_def, NumericState.clearTransient_def]
  refine ⟨h.rails, h.weights, h.beta, fun idx => ?_, rfl, rfl, List.Perm.refl _⟩
  rfl

theorem EligibleOrderEquiv.releaseEligible {cfg : Acorn.Config} {dim : Dimension}
    {s1 s2 : NumericState cfg dim} (h : EligibleOrderEquiv s1 s2) :
    EligibleOrderEquiv s1.releaseEligible s2.releaseEligible := by
  have hRegs : ∀ idx, registers s1.releaseEligible idx = registers s2.releaseEligible idx := by
    intro idx
    have h1 := clear_fold_registers s1.transient.eligible.toList s1 idx
    have h2 := clear_fold_registers s2.transient.eligible.toList s2 idx
    rw [Array.foldl_toList] at h1 h2
    have hRel1 : registers s1.releaseEligible idx =
        registers (s1.transient.eligible.foldl (fun n i => n.clearFeatureRegisters i) s1) idx := by
      rw [NumericState.releaseEligible_def]; rfl
    have hRel2 : registers s2.releaseEligible idx =
        registers (s2.transient.eligible.foldl (fun n i => n.clearFeatureRegisters i) s2) idx := by
      rw [NumericState.releaseEligible_def]; rfl
    rw [hRel1, hRel2, h1, h2, h.regs idx]
    simp only [h.eligiblePerm.mem_iff]
  have hFoldRails : ∀ (xs : List (FeatIdx dim)) (s : NumericState cfg dim),
      (xs.foldl (fun n i => n.clearFeatureRegisters i) s).rails = s.rails := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons a rest ih =>
      intro s
      rw [List.foldl_cons, ih, clear_rails]
  have hFoldLags : ∀ (xs : List (FeatIdx dim)) (s : NumericState cfg dim),
      (xs.foldl (fun n i => n.clearFeatureRegisters i) s).transient.vOld = s.transient.vOld ∧
      (xs.foldl (fun n i => n.clearFeatureRegisters i) s).transient.vDelta =
        s.transient.vDelta := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons a rest ih =>
      intro s
      rw [List.foldl_cons]
      exact ih (s.clearFeatureRegisters a)
  refine ⟨?_, ?_, ?_, hRegs, ?_, ?_, ?_⟩
  · have h1 := hFoldRails s1.transient.eligible.toList s1
    have h2 := hFoldRails s2.transient.eligible.toList s2
    rw [Array.foldl_toList] at h1 h2
    rw [NumericState.releaseEligible_def, NumericState.releaseEligible_def]
    exact h1.trans (h.rails.trans h2.symm)
  · apply Vector.ext
    intro i hi
    let idx : FeatIdx dim := ⟨i, hi⟩
    change s1.releaseEligible.weights.get idx = s2.releaseEligible.weights.get idx
    rw [(release_knowledge s1 idx).1, (release_knowledge s2 idx).1, h.weights]
  · intro idx
    rw [(release_knowledge s1 idx).2, (release_knowledge s2 idx).2, h.beta idx]
  · have h1 := (hFoldLags s1.transient.eligible.toList s1).1
    have h2 := (hFoldLags s2.transient.eligible.toList s2).1
    rw [Array.foldl_toList] at h1 h2
    rw [NumericState.releaseEligible_def, NumericState.releaseEligible_def]
    exact h1.trans (h.vOld.trans h2.symm)
  · have h1 := (hFoldLags s1.transient.eligible.toList s1).2
    have h2 := (hFoldLags s2.transient.eligible.toList s2).2
    rw [Array.foldl_toList] at h1 h2
    rw [NumericState.releaseEligible_def, NumericState.releaseEligible_def]
    exact h1.trans (h.vDelta.trans h2.symm)
  · rw [NumericState.releaseEligible_def, NumericState.releaseEligible_def]

theorem EligibleOrderEquiv.foldl_step {cfg : Acorn.Config} {dim : Dimension}
    (steps : List (SwiftTd.ActiveSet dim × Binary32)) :
    ∀ {s1 s2 : NumericState cfg dim},
      EligibleOrderEquiv s1 s2 → CoreInv s1 → s1.transient.eligible.toList.Nodup →
      EligibleOrderEquiv
        (steps.foldl (fun s p => (s.step cfg p.1 p.2).1) s1)
        (steps.foldl (fun s p => (s.step cfg p.1 p.2).1) s2) := by
  induction steps with
  | nil => intro _ _ h _ _; exact h
  | cons p rest ih =>
    intro s1 s2 h hCore hUnique
    rw [List.foldl_cons, List.foldl_cons]
    have hStep := h.step hUnique p.1 p.2
    have hCore' : CoreInv (s1.step cfg p.1 p.2).1 := step_core s1 p.1 p.2 hCore
    have hUnique' : (s1.step cfg p.1 p.2).1.transient.eligible.toList.Nodup := by
      rw [NumericState.step_def]
      exact second_loop_unique _ p.1 .zero (first_loop_ready s1 _ _ _ hUnique hCore.2)
    exact ih hStep.1 hCore' hUnique'

structure ControllerOrderEquiv {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    (c1 c2 : Features.Controller cfg dim actions) : Prop where
  vOld : c1.vOld = c2.vOld
  vDelta : c1.vDelta = c2.vDelta
  restart : c1.restartPending = c2.restartPending
  rows : ∀ row, EligibleOrderEquiv (c1.learners.get row).state (c2.learners.get row).state

theorem ControllerOrderEquiv.refl {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    (c : Features.Controller cfg dim actions) : ControllerOrderEquiv c c where
  vOld := rfl
  vDelta := rfl
  restart := rfl
  rows _ := EligibleOrderEquiv.refl _

theorem ControllerOrderEquiv.symm {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    {c1 c2 : Features.Controller cfg dim actions} (h : ControllerOrderEquiv c1 c2) :
    ControllerOrderEquiv c2 c1 where
  vOld := h.vOld.symm
  vDelta := h.vDelta.symm
  restart := h.restart.symm
  rows row := (h.rows row).symm

theorem ControllerOrderEquiv.trans {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    {c1 c2 c3 : Features.Controller cfg dim actions}
    (h12 : ControllerOrderEquiv c1 c2) (h23 : ControllerOrderEquiv c2 c3) :
    ControllerOrderEquiv c1 c3 where
  vOld := h12.vOld.trans h23.vOld
  vDelta := h12.vDelta.trans h23.vDelta
  restart := h12.restart.trans h23.restart
  rows row := (h12.rows row).trans (h23.rows row)

theorem ControllerOrderEquiv.predictAll_eq {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    {c1 c2 : Features.Controller cfg dim actions} (h : ControllerOrderEquiv c1 c2)
    (features : SwiftTd.ActiveSet dim) :
    c1.predictAll features = c2.predictAll features := by
  apply Vector.ext
  intro i hi
  let row : Fin actions := ⟨i, hi⟩
  change (c1.predictAll features).get row = (c2.predictAll features).get row
  rw [Features.Controller.predictAll_def, Features.Controller.predictAll_def,
    get_map_vec, get_map_vec]
  exact (h.rows row).linearPrediction_eq features

theorem ControllerOrderEquiv.snapshot_eq {cfg : Acorn.Config} {dim : Dimension}
    {count : Word.Count}
    {c1 c2 : Features.Controller cfg dim count.word.toNat} (h : ControllerOrderEquiv c1 c2)
    (features : SwiftTd.ActiveSet dim) (epsilon : SwiftTd.ExploreRate) :
    c1.snapshot features epsilon = c2.snapshot features epsilon := by
  rw [Features.Controller.snapshot_def, Features.Controller.snapshot_def,
    h.predictAll_eq features]

theorem ControllerOrderEquiv.creditStep {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    {c1 c2 : Features.Controller cfg dim actions} (h : ControllerOrderEquiv c1 c2)
    (features : SwiftTd.ActiveSet dim) (action : Features.Action actions)
    (lag delta decay : Binary32) :
    ControllerOrderEquiv
      (c1.creditStep features action lag delta decay)
      (c2.creditStep features action lag delta decay) := by
  have hCredit : ∀ row, EligibleOrderEquiv
      ((c1.learners.get row).credit delta c1.vDelta decay c1.restartPending).val.state
      ((c2.learners.get row).credit delta c2.vDelta decay c2.restartPending).val.state := by
    intro row
    rw [credit_state, credit_state, h.vDelta, h.restart]
    have hFirst := (h.rows row).firstLoop (row_unique c1 row) delta c2.vDelta decay
    cases c2.restartPending
    · exact hFirst
    · exact hFirst.clearTransient
  have hSec := (hCredit action).secondLoop features .zero
  have hLags1 := creditStep_lags c1 features action lag delta decay
  have hLags2 := creditStep_lags c2 features action lag delta decay
  refine ⟨hLags1.1.trans hLags2.1.symm, hLags1.2.1.trans (hSec.2.trans hLags2.2.1.symm),
    hLags1.2.2.trans hLags2.2.2.symm, fun row => ?_⟩
  rw [creditStep_row, creditStep_row]
  split
  · rename_i hAct
    subst hAct
    exact hSec.1
  · exact hCredit row

theorem ControllerOrderEquiv.valuesStep {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    {c1 c2 : Features.Controller cfg dim actions} (h : ControllerOrderEquiv c1 c2)
    (features : SwiftTd.ActiveSet dim) (values : Vector Binary32 actions)
    (action : Features.Action actions) (reward bootstrap decay : Binary32) :
    ControllerOrderEquiv
      (c1.valuesStep features values action reward bootstrap decay)
      (c2.valuesStep features values action reward bootstrap decay) := by
  rw [Features.Controller.valuesStep_def, Features.Controller.valuesStep_def, h.vOld]
  exact h.creditStep features action (values.get action) _ decay

theorem ControllerOrderEquiv.step {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    {c1 c2 : Features.Controller cfg dim actions} (h : ControllerOrderEquiv c1 c2)
    (features : SwiftTd.ActiveSet dim) (action : Features.Action actions) (reward : Binary32) :
    ControllerOrderEquiv
        (c1.step features action reward).1 (c2.step features action reward).1 ∧
      (c1.step features action reward).2 = (c2.step features action reward).2 := by
  have hPred := h.predictAll_eq features
  simp only [Features.Controller.step_def, Features.Controller.traceDecay_def]
  rw [hPred]
  exact ⟨h.valuesStep features (c2.predictAll features) action reward cfg.rule.gamma
    (cfg.rule.gamma.mul cfg.lambda), rfl⟩

theorem ControllerOrderEquiv.retire {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    {c1 c2 : Features.Controller cfg dim actions} (h : ControllerOrderEquiv c1 c2)
    (feature : FeatIdx dim) :
    ControllerOrderEquiv (c1.retire feature) (c2.retire feature) := by
  have h1 := retire_row c1 feature
  have h2 := retire_row c2 feature
  refine ⟨?_, ?_, ?_, fun row => ?_⟩
  · rw [Features.Controller.retire_def, Features.Controller.retire_def]; exact h.vOld
  · rw [Features.Controller.retire_def, Features.Controller.retire_def]; exact h.vDelta
  · rw [Features.Controller.retire_def, Features.Controller.retire_def]; exact h.restart
  · rw [(h1 row).1, (h2 row).1]
    exact (h.rows row).retireIndex (row_unique c1 row) feature

theorem ControllerOrderEquiv.foldl_step {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    (steps : List (SwiftTd.ActiveSet dim × Features.Action actions × Binary32)) :
    ∀ {c1 c2 : Features.Controller cfg dim actions},
      ControllerOrderEquiv c1 c2 →
      ControllerOrderEquiv
        (steps.foldl (fun c p => (c.step p.1 p.2.1 p.2.2).1) c1)
        (steps.foldl (fun c p => (c.step p.1 p.2.1 p.2.2).1) c2) := by
  induction steps with
  | nil => intro _ _ h; exact h
  | cons p rest ih =>
    intro c1 c2 h
    rw [List.foldl_cons, List.foldl_cons]
    exact ih (h.step p.1 p.2.1 p.2.2).1

theorem numericStep_pointwise {cfg : Acorn.Config} {dim : Dimension}
    (st : NumericState cfg dim) (hCore : CoreInv st)
    (hUnique : st.transient.eligible.toList.Nodup)
    (features : SwiftTd.ActiveSet dim) (reward : Binary32) :
    let v := st.linearPrediction features
    let delta := (reward.add (cfg.rule.gamma.mul v)).sub st.transient.vOld
    let decay := cfg.rule.gamma.mul cfg.lambda
    let mid := st.learnFirstLoop cfg delta st.transient.vDelta decay
    let rate := Binary32.sumFrom .zero (features.indices.map fun idx => (mid.beta.get idx).alpha)
    let overshoot := cfg.eta.less rate
    let e := if overshoot then rate else cfg.eta
    let t := Binary32.sumFrom .zero
      (features.indices.map fun idx => (mid.transient.z.get idx).value)
    let out := (st.step cfg features reward).1
    out.rails = st.rails ∧
    out.transient.vOld = v ∧
    out.transient.vDelta = Binary32.sumFrom .zero
      (features.indices.map fun idx => (mid.transient.deltaWeight.get idx).value) ∧
    out.transient.eligible.toList.Nodup ∧
    (∀ idx, idx ∈ out.transient.eligible ↔
      (idx ∈ st.transient.eligible ∧
        (st.firstLoopElement idx delta st.transient.vDelta decay).2 = false) ∨
      idx ∈ features.indices) ∧
    (∀ idx, idx ∉ st.transient.eligible → out.weights.get idx = st.weights.get idx) ∧
    (∀ idx, idx ∈ st.transient.eligible →
      out.weights.get idx =
        (st.firstLoopElement idx delta st.transient.vDelta decay).1.weights.get idx) ∧
    (∀ idx, idx ∉ features.indices →
      (out.beta.get idx).value = (mid.beta.get idx).value ∧
      registers out idx = registers mid idx) ∧
    (∀ idx, idx ∈ features.indices →
      let step1 := (NumericState.secondLoopElement cfg overshoot e t mid .zero idx).1
      (out.beta.get idx).value = (step1.beta.get idx).value ∧
      registers out idx = registers step1 idx) := by
  dsimp only
  let v := st.linearPrediction features
  let delta := (reward.add (cfg.rule.gamma.mul v)).sub st.transient.vOld
  let decay := cfg.rule.gamma.mul cfg.lambda
  let mid := st.learnFirstLoop cfg delta st.transient.vDelta decay
  have hFirst := firstLoop_pointwise st hUnique delta st.transient.vDelta decay
  have hSecond := secondLoop_pointwise mid features .zero
  have hMidCore : CoreInv mid := first_loop_core st delta st.transient.vDelta decay hCore
  have hMidReady : Ready mid := first_loop_ready st delta st.transient.vDelta decay hUnique hCore.2
  have hStepDef := NumericState.step_def cfg st features reward
  rw [hStepDef]
  dsimp only
  refine ⟨hSecond.2.1.trans hFirst.1, rfl, hSecond.1,
    second_loop_unique mid features .zero hMidReady, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx
    change idx ∈ (mid.learnSecondLoop cfg features .zero).1.transient.eligible ↔ _
    rw [← Array.mem_toList_iff, hSecond.2.2.2.2.1, List.mem_append, Array.mem_toList_iff,
      List.mem_filter]
    constructor
    · rintro (hIn | ⟨hAct, _⟩)
      · exact Or.inl ((hFirst.2.2.2.2.1 idx).mp hIn)
      · exact Or.inr hAct
    · rintro (hKeep | hAct)
      · exact Or.inl ((hFirst.2.2.2.2.1 idx).mpr hKeep)
      · by_cases hZ : (mid.transient.z.get idx).value.isZero = true
        · exact Or.inr ⟨hAct, hZ⟩
        · left
          by_contra hOut
          have hZero := registers_zero_trace mid idx (hMidCore.1 idx hOut)
          rw [hZero] at hZ
          exact hZ rfl
  · intro idx hOut
    change ((mid.learnSecondLoop cfg features .zero).1.weights.get idx) = st.weights.get idx
    rw [second_loop_weights]
    exact (hFirst.2.2.2.2.2.1 idx hOut).1
  · intro idx hIn
    change ((mid.learnSecondLoop cfg features .zero).1.weights.get idx) = _
    rw [second_loop_weights]
    exact (hFirst.2.2.2.2.2.2 idx hIn).1
  · intro idx hOut
    exact ⟨(hSecond.2.2.2.2.2.1 idx hOut).2.1, (hSecond.2.2.2.2.2.1 idx hOut).2.2⟩
  · intro idx hIn
    exact ⟨(hSecond.2.2.2.2.2.2 idx hIn).2.1, (hSecond.2.2.2.2.2.2 idx hIn).2.2⟩

theorem controllerStep_pointwise {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    (controller : Features.Controller cfg dim actions)
    (hRestart : controller.restartPending = false)
    (features : SwiftTd.ActiveSet dim) (action : Features.Action actions) (reward : Binary32) :
    let v := (controller.predictAll features).get action
    let delta := (reward.add (cfg.rule.gamma.mul v)).sub controller.vOld
    let decay := cfg.rule.gamma.mul cfg.lambda
    let mid : Fin actions → NumericState cfg dim := fun row =>
      (controller.learners.get row).state.learnFirstLoop cfg delta controller.vDelta decay
    let next := (controller.step features action reward).1
    next.vOld = v ∧
    next.restartPending = false ∧
    next.vDelta = Binary32.sumFrom .zero
      (features.indices.map fun idx => ((mid action).transient.deltaWeight.get idx).value) ∧
    (∀ row : Fin actions,
      let st := (controller.learners.get row).state
      let out := (next.learners.get row).state
      out.rails = st.rails ∧
      (∀ idx, idx ∈ out.transient.eligible ↔
        (idx ∈ st.transient.eligible ∧
          (st.firstLoopElement idx delta controller.vDelta decay).2 = false) ∨
        (action = row ∧ idx ∈ features.indices)) ∧
      (∀ idx, idx ∉ st.transient.eligible → out.weights.get idx = st.weights.get idx) ∧
      (∀ idx, idx ∈ st.transient.eligible →
        out.weights.get idx =
          (st.firstLoopElement idx delta controller.vDelta decay).1.weights.get idx)) := by
  dsimp only
  let v := (controller.predictAll features).get action
  let delta := (reward.add (cfg.rule.gamma.mul v)).sub controller.vOld
  let decay := cfg.rule.gamma.mul cfg.lambda
  have hStepEq := step_eq controller features action reward
  have hCredit : ∀ row : Fin actions,
      ((controller.learners.get row).credit delta controller.vDelta decay
        controller.restartPending).val.state =
      (controller.learners.get row).state.learnFirstLoop cfg delta controller.vDelta decay := by
    intro row
    rw [credit_state, hRestart]
    rfl
  have hLags := creditStep_lags controller features action v delta decay
  have hSecAct := secondLoop_pointwise
    ((controller.learners.get action).state.learnFirstLoop cfg delta controller.vDelta decay)
    features .zero
  rw [hStepEq]
  refine ⟨hLags.1, hLags.2.2, ?_, fun row => ?_⟩
  · rw [hLags.2.1, hCredit action]
    exact hSecAct.1
  · rw [creditStep_row, hCredit row]
    let st := (controller.learners.get row).state
    let mid := st.learnFirstLoop cfg delta controller.vDelta decay
    have hUnique : st.transient.eligible.toList.Nodup := row_unique controller row
    have hCore : CoreInv st := (CurrentControl.controller_schedule controller row).1
    have hFirst := firstLoop_pointwise st hUnique delta controller.vDelta decay
    have hMidCore : CoreInv mid := first_loop_core st delta controller.vDelta decay hCore
    split
    · rename_i hAct
      subst hAct
      have hSecond := secondLoop_pointwise mid features .zero
      refine ⟨hSecond.2.1.trans hFirst.1, ?_, ?_, ?_⟩
      · intro idx
        rw [← Array.mem_toList_iff, hSecond.2.2.2.2.1, List.mem_append, Array.mem_toList_iff,
          List.mem_filter]
        constructor
        · rintro (hIn | ⟨hMem, _⟩)
          · exact Or.inl ((hFirst.2.2.2.2.1 idx).mp hIn)
          · exact Or.inr ⟨rfl, hMem⟩
        · rintro (hKeep | ⟨_, hMem⟩)
          · exact Or.inl ((hFirst.2.2.2.2.1 idx).mpr hKeep)
          · by_cases hZ : (mid.transient.z.get idx).value.isZero = true
            · exact Or.inr ⟨hMem, hZ⟩
            · left
              by_contra hOut
              have hZero := registers_zero_trace mid idx (hMidCore.1 idx hOut)
              rw [hZero] at hZ
              exact hZ rfl
      · intro idx hOut
        rw [second_loop_weights]
        exact (hFirst.2.2.2.2.2.1 idx hOut).1
      · intro idx hIn
        rw [second_loop_weights]
        exact (hFirst.2.2.2.2.2.2 idx hIn).1
    · rename_i hNe
      refine ⟨hFirst.1, ?_, ?_, ?_⟩
      · intro idx
        exact ⟨fun h => Or.inl ((hFirst.2.2.2.2.1 idx).mp h),
          fun h => (hFirst.2.2.2.2.1 idx).mpr (h.elim id fun h => absurd h.1 hNe)⟩
      · intro idx hOut
        exact (hFirst.2.2.2.2.2.1 idx hOut).1
      · intro idx hIn
        exact (hFirst.2.2.2.2.2.2 idx hIn).1

theorem controllerStep_row_action {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    (controller : Features.Controller cfg dim actions)
    (hRestart : controller.restartPending = false)
    (features : SwiftTd.ActiveSet dim) (action : Features.Action actions) (reward : Binary32) :
    let v := (controller.predictAll features).get action
    let delta := (reward.add (cfg.rule.gamma.mul v)).sub controller.vOld
    let decay := cfg.rule.gamma.mul cfg.lambda
    let mid := (controller.learners.get action).state.learnFirstLoop
      cfg delta controller.vDelta decay
    (((controller.step features action reward).1.learners.get action).state) =
      (mid.learnSecondLoop cfg features .zero).1 := by
  rw [step_eq, creditStep_row, ite_eq_left rfl, credit_state, hRestart]; rfl

theorem controllerStep_row_other {cfg : Acorn.Config} {dim : Dimension} {actions : Nat}
    (controller : Features.Controller cfg dim actions)
    (hRestart : controller.restartPending = false)
    (features : SwiftTd.ActiveSet dim) (action row : Features.Action actions) (hNe : action ≠ row)
    (reward : Binary32) :
    let v := (controller.predictAll features).get action
    let delta := (reward.add (cfg.rule.gamma.mul v)).sub controller.vOld
    let decay := cfg.rule.gamma.mul cfg.lambda
    (((controller.step features action reward).1.learners.get row).state) =
      (controller.learners.get row).state.learnFirstLoop cfg delta controller.vDelta decay := by
  rw [step_eq, creditStep_row, ite_eq_right hNe, credit_state, hRestart]; rfl

end AcornVerif.CurrentLearnerStep
