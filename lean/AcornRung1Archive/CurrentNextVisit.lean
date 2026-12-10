module

public import AcornRung1Archive.CurrentLearnerStep
public import AcornRung1Archive.CurrentOnePlace

@[expose] public section

namespace AcornVerif.CurrentNextVisit
open Acorn Acorn.Features Acorn.Handcrafted
open AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder AcornVerif.CurrentBackupBounds
open AcornVerif.CurrentLearner AcornVerif.CurrentPreReward AcornVerif.CurrentFeatureConsumers
open AcornVerif.CurrentControl AcornVerif.CurrentCreditHorizon AcornVerif.CurrentFirstCredit
open AcornVerif.CurrentFirstChoice AcornVerif.CurrentExplorer AcornVerif.CurrentTraceCounts
open AcornVerif.CurrentLearnerStep AcornVerif.CurrentFrameSize AcornVerif.CurrentFrameSlots
open AcornVerif.CurrentGridWorld AcornVerif.CurrentConcealedTarget
open AcornVerif.CurrentConcealedTargetRung AcornVerif.CurrentConcealedTargetRungChoice
open AcornVerif.CurrentOnePlace
open SwiftTd (ActiveSet)

section Words

def deltaCap : Binary32 := ⟨0x3dc00000⟩

def firstCap : Binary32 :=
  (freshChain .discounted 1).add (deltaCap.mul (freshChain .discounted 2))

def secondCap : Binary32 :=
  stepWord.add (deltaCap.mul (freshChain .discounted 1))

def thirdCap : Binary32 :=
  deltaCap.mul stepWord

theorem deltaCap_value : numerical32 deltaCap = 3 / 32 := by
  change (1 : ℚ) * 12582912 * (2 : ℚ) ^ (-27 : Int) = 3 / 32
  norm_num

theorem small_deltaCap : Small deltaCap :=
  small_named (by decide)

theorem deltaCap_nonneg : 0 ≤ numerical32 deltaCap := by
  rw [deltaCap_value]
  norm_num

theorem firstCap_word : firstCap = ⟨0x384a76f3⟩ := by
  decide +kernel

theorem firstCap_value :
    numerical32 firstCap = 13268723 * (2 : ℚ) ^ (-38 : Int) := by
  rw [firstCap_word]
  change (1 : ℚ) * 13268723 * (2 : ℚ) ^ (-38 : Int) = _
  ring

theorem small_firstCap : Small firstCap := by
  rw [firstCap_word]
  exact small_named (by decide)

theorem firstCap_nonneg : 0 ≤ numerical32 firstCap := by
  rw [firstCap_value]
  positivity

theorem firstCap_bound : numerical32 firstCap ≤ (2 : ℚ) ^ (-14 : Int) := by
  rw [firstCap_value]
  norm_num

theorem secondCap_word : secondCap = ⟨0x38633ba9⟩ := by
  decide +kernel

theorem secondCap_value :
    numerical32 secondCap = 14891945 * (2 : ℚ) ^ (-38 : Int) := by
  rw [secondCap_word]
  change (1 : ℚ) * 14891945 * (2 : ℚ) ^ (-38 : Int) = _
  ring

theorem small_secondCap : Small secondCap := by
  rw [secondCap_word]
  exact small_named (by decide)

theorem secondCap_nonneg : 0 ≤ numerical32 secondCap := by
  rw [secondCap_value]
  positivity

theorem secondCap_bound : numerical32 secondCap ≤ (2 : ℚ) ^ (-14 : Int) := by
  rw [secondCap_value]
  norm_num

theorem thirdCap_word : thirdCap = ⟨0x369d4955⟩ := by
  decide +kernel

theorem thirdCap_value :
    numerical32 thirdCap = 10307925 * (2 : ℚ) ^ (-41 : Int) := by
  rw [thirdCap_word]
  change (1 : ℚ) * 10307925 * (2 : ℚ) ^ (-41 : Int) = _
  ring

theorem small_thirdCap : Small thirdCap := by
  rw [thirdCap_word]
  exact small_named (by decide)

theorem thirdCap_nonneg : 0 ≤ numerical32 thirdCap := by
  rw [thirdCap_value]
  positivity

theorem thirdCap_bound : numerical32 thirdCap ≤ (2 : ℚ) ^ (-14 : Int) := by
  rw [thirdCap_value]
  norm_num

theorem step_leads_firstCap (copies fewer : Nat) (positive : 1 ≤ copies)
    (order : fewer ≤ copies) : Leads stepWord copies firstCap fewer := by
  have atLeast : (1 : ℚ) ≤ copies := by exact_mod_cast positive
  have ordered : (fewer : ℚ) ≤ copies := by exact_mod_cast order
  have e28 : (2 : ℚ) ^ (-28 : Int) = 1 / 268435456 := by norm_num
  have e38 : (2 : ℚ) ^ (-38 : Int) = 1 / 274877906944 := by norm_num
  have e43 : (2 : ℚ) ^ (-43 : Int) = 1 / 8796093022208 := by norm_num
  unfold Leads
  rw [step_value, firstCap_value, tie_value, e28, e38, e43]
  linarith

theorem step_leads_thirdCap (copies fewer : Nat) (positive : 1 ≤ copies)
    (order : fewer ≤ 10 * copies) : Leads stepWord copies thirdCap fewer := by
  have atLeast : (1 : ℚ) ≤ copies := by exact_mod_cast positive
  have ordered : (fewer : ℚ) ≤ 10 * copies := by exact_mod_cast order
  have e28 : (2 : ℚ) ^ (-28 : Int) = 1 / 268435456 := by norm_num
  have e38 : (2 : ℚ) ^ (-38 : Int) = 1 / 274877906944 := by norm_num
  have e41 : (2 : ℚ) ^ (-41 : Int) = 1 / 2199023255552 := by norm_num
  have e43 : (2 : ℚ) ^ (-43 : Int) = 1 / 8796093022208 := by norm_num
  unfold Leads
  rw [step_value, thirdCap_value, tie_value, e28, e38, e41, e43]
  linarith

theorem repeatSum_fresh1_le_deltaCap (count : Nat) (fits : count ≤ 1999) :
    numerical32 (repeatSum (freshChain .discounted 1) count) ≤ numerical32 deltaCap := by
  have near := (repeatSum_near (freshChain .discounted 1) (fresh_word .discounted 1).1
    (fresh_word .discounted 1).2.1 (fresh_word .discounted 1).2.2 count fits).2
  have bounds := abs_le.mp near
  have counted : (count : ℚ) ≤ 1999 := by exact_mod_cast fits
  have e28 : (2 : ℚ) ^ (-28 : Int) = 1 / 268435456 := by norm_num
  have e38 : (2 : ℚ) ^ (-38 : Int) = 1 / 274877906944 := by norm_num
  rw [fresh_one_value, e38, e28] at bounds
  rw [deltaCap_value]
  linarith

theorem project_small_nonneg {raw : Binary32} (small : Small raw) (nonneg : 0 ≤ numerical32 raw) :
    (Weight.project (Criterion.discounted.config .control).rule raw).value = raw := by
  have contains : (Criterion.discounted.config .control).rule.domain.range.Contains raw := by
    refine ⟨small.1, ?_, ?_⟩
    · have low := key_le (by decide : Binary32.zero.Finite) small.1
        (by rw [zero_value]; exact nonneg)
      have lowerKey : (Criterion.discounted.config .control).rule.domain.range.lower.key ≤
          Binary32.zero.key := by decide +kernel
      omega
    · have high := key_le small.1 (by decide : four.Finite)
        (by rw [four_value]; exact (abs_le.mp small.2).2)
      have upperKey :
          four.key ≤ (Criterion.discounted.config .control).rule.domain.range.upper.key := by
        decide +kernel
      omega
  rw [Weight.project_eq]
  exact (Criterion.discounted.config .control).rule.domain.symmetric_project_identity raw contains

theorem sub_zero_same_val {left right : Binary32} (hl : Small left) (hr : right.isZero = true) :
    numerical32 (left.sub right) = numerical32 left := by
  have diff := sub_small hl (zero_small hr)
  have source := diff.2
  rw [zero_reads hr, sub_zero] at source
  exact rounded_unique source (exact_word hl.1)

theorem zero_add_same_val {left right : Binary32} (hl : left.isZero = true) (hr : Small right) :
    numerical32 (left.add right) = numerical32 right := by
  have sum := add_small (zero_small hl) hr
  have source := sum.2
  rw [zero_reads hl, zero_add] at source
  exact rounded_unique source (exact_word hr.1)

end Words

section Sums

theorem sumFrom_filter_le {α : Type} (upper : Binary32) (smallUpper : Small upper)
    (nonnegUpper : 0 ≤ numerical32 upper)
    (boundUpper : numerical32 upper ≤ (2 : ℚ) ^ (-14 : Int))
    (p : α → Bool) (f : α → Binary32)
    (active : ∀ x, p x = true → Small (f x) ∧ 0 ≤ numerical32 (f x) ∧
      numerical32 (f x) ≤ numerical32 upper)
    (rest : ∀ x, p x = false → (f x).isZero = true) :
    ∀ slots : List α, slots.length ≤ 1999 →
      Small (Binary32.sumFrom .zero (slots.map f)) ∧
        0 ≤ numerical32 (Binary32.sumFrom .zero (slots.map f)) ∧
        numerical32 (Binary32.sumFrom .zero (slots.map f)) ≤
          numerical32 (repeatSum upper (slots.countP p)) := by
  intro slots
  induction slots using List.reverseRecOn with
  | nil =>
    intro _
    simp only [List.map_nil, List.countP_nil, repeatSum_zero, Binary32.sumFrom_def, List.foldl_nil]
    exact ⟨CurrentCreditHorizon.small_zero, le_of_eq zero_value.symm, le_rfl⟩
  | append_singleton slots last ih =>
    intro short
    rw [List.length_append, List.length_singleton] at short
    obtain ⟨prevSmall, prevNonneg, prevLe⟩ := ih (by omega)
    have counted : slots.countP p ≤ 1999 := Nat.le_trans List.countP_le_length (by omega)
    simp only [List.map_append, List.map_cons, List.map_nil, Binary32.sumFrom_append,
      List.countP_append, List.countP_cons, List.countP_nil]
    have hAdd : ∀ acc x : Binary32, acc.sumFrom [x] = acc.add x := fun acc x => by
      rw [Binary32.sumFrom_def]
      rfl
    rw [hAdd]
    cases hp : p last with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have same := add_zero_same _ _ prevSmall.1 (rest last hp)
      have sumFin := (add_small prevSmall (zero_small (rest last hp))).1
      exact ⟨⟨sumFin, by rw [same]; exact prevSmall.2⟩, by rw [same]; exact prevNonneg,
        by rw [same]; exact prevLe⟩
    | true =>
      simp only [↓reduceIte, Nat.zero_add]
      obtain ⟨lastSmall, lastNonneg, lastLe⟩ := active last hp
      have repPrev := repeatSum_small upper smallUpper.1 nonnegUpper boundUpper (slots.countP p)
        counted
      have repNext := repeatSum_small upper smallUpper.1 nonnegUpper boundUpper
        (slots.countP p + 1) (by
          have := List.countP_le_length (p := p) (l := slots)
          omega)
      have sumSmall := add_small prevSmall lastSmall
      have sumNonneg := add_nonneg' prevSmall lastSmall prevNonneg lastNonneg
      have sumLe : numerical32 ((Binary32.sumFrom .zero (slots.map f)).add (f last)) ≤
          numerical32 (repeatSum upper (slots.countP p + 1)) := by
        rw [repeatSum_succ]
        exact add_mono prevSmall lastSmall repPrev smallUpper prevLe lastLe
      exact ⟨small_between sumSmall.1 CurrentCreditHorizon.small_zero repNext
        (by rw [zero_value]; exact sumNonneg) sumLe, sumNonneg, sumLe⟩

theorem sumFrom_filter_ge {α : Type} (lower upper : Binary32) (smallLower : Small lower)
    (nonnegLower : 0 ≤ numerical32 lower)
    (boundLower : numerical32 lower ≤ (2 : ℚ) ^ (-14 : Int))
    (smallUpper : Small upper) (nonnegUpper : 0 ≤ numerical32 upper)
    (boundUpper : numerical32 upper ≤ (2 : ℚ) ^ (-14 : Int))
    (p : α → Bool) (f : α → Binary32)
    (active : ∀ x, p x = true → Small (f x) ∧ numerical32 lower ≤ numerical32 (f x) ∧
      numerical32 (f x) ≤ numerical32 upper)
    (rest : ∀ x, p x = false → (f x).isZero = true) :
    ∀ slots : List α, slots.length ≤ 1999 →
      numerical32 (repeatSum lower (slots.countP p)) ≤
        numerical32 (Binary32.sumFrom .zero (slots.map f)) := by
  intro slots
  induction slots using List.reverseRecOn with
  | nil =>
    intro _
    simp only [List.map_nil, List.countP_nil, repeatSum_zero, Binary32.sumFrom_def, List.foldl_nil]
    exact le_rfl
  | append_singleton slots last ih =>
    intro short
    rw [List.length_append, List.length_singleton] at short
    have prevGe := ih (by omega)
    have prevFacts := sumFrom_filter_le upper smallUpper nonnegUpper boundUpper p f
      (fun x hx => ⟨(active x hx).1, le_trans nonnegLower (active x hx).2.1, (active x hx).2.2⟩)
      rest slots (by omega)
    have counted : slots.countP p ≤ 1999 := Nat.le_trans List.countP_le_length (by omega)
    simp only [List.map_append, List.map_cons, List.map_nil, Binary32.sumFrom_append,
      List.countP_append, List.countP_cons, List.countP_nil]
    have hAdd : ∀ acc x : Binary32, acc.sumFrom [x] = acc.add x := fun acc x => by
      rw [Binary32.sumFrom_def]
      rfl
    rw [hAdd]
    cases hp : p last with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [add_zero_same _ _ prevFacts.1.1 (rest last hp)]
      exact prevGe
    | true =>
      simp only [↓reduceIte, Nat.zero_add]
      obtain ⟨lastSmall, lastGe, _⟩ := active last hp
      have repPrev := repeatSum_small lower smallLower.1 nonnegLower boundLower (slots.countP p)
        counted
      rw [repeatSum_succ]
      exact add_mono repPrev smallLower prevFacts.1 lastSmall prevGe lastGe

theorem margin_candidate_ge {count : Word.Count} (snapshot : PolicySnapshot count)
    (winner : Action count.word.toNat) (lead : Binary32) (copies : Nat) (leadSmall : Small lead)
    (leadNonneg : 0 ≤ numerical32 lead) (leadBound : numerical32 lead ≤ (2 : ℚ) ^ (-14 : Int))
    (fits : copies ≤ 1999) (finite : ∀ action, (snapshot.values.get action).Finite)
    (winnerSmall : Small (snapshot.values.get winner))
    (leads : numerical32 (repeatSum lead copies) ≤ numerical32 (snapshot.values.get winner))
    (trails : ∀ action, action ≠ winner → ∃ (trail : Binary32) (fewer : Nat),
      trail.Finite ∧ 0 ≤ numerical32 trail ∧ numerical32 trail ≤ (2 : ℚ) ^ (-14 : Int) ∧
        fewer ≤ 1999 ∧
        numerical32 (snapshot.values.get action) ≤ numerical32 (repeatSum trail fewer) ∧
        Leads lead copies trail fewer) :
    snapshot.candidates = [winner] ∧ ∀ rng, (snapshot.greedy rng).1 = winner := by
  have repSmall := repeatSum_small lead leadSmall.1 leadNonneg leadBound copies fits
  have subRep := sub_small repSmall small_tie
  have subWin := sub_small winnerSmall small_tie
  have subOrder : numerical32 ((repeatSum lead copies).sub tieWindow) ≤
      numerical32 ((snapshot.values.get winner).sub tieWindow) :=
    sub_mono repSmall small_tie winnerSmall small_tie leads le_rfl
  have subKey : ((repeatSum lead copies).sub tieWindow).key ≤
      ((snapshot.values.get winner).sub tieWindow).key :=
    (numerical32_order _ _ subRep.1 subWin.1).mp subOrder
  apply candidates_of_gap snapshot winner (finite winner)
  intro action other
  obtain ⟨trail, fewer, trailFinite, trailNonneg, trailBound, fitsFewer, below, margin⟩ :=
    trails action other
  have lessFinite := (repeatSum_near trail trailFinite trailNonneg trailBound fewer fitsFewer).1
  have belowKey := (numerical32_order _ _ (finite action) lessFinite).mp below
  have gap := counted_lead lead trail leadSmall.1 trailFinite leadNonneg trailNonneg leadBound
    trailBound copies fewer fits fitsFewer margin
  exact ⟨finite_not_isNaN (finite action), (sub_tie_le _ (finite winner)).1,
    lt_of_lt_of_le (lt_of_le_of_lt belowKey gap) subKey⟩

end Sums

section Explorer

variable {count : Word.Count}

def afterLoneGreedy (count : Word.Count) (rate : SwiftTd.ExploreRate)
    (explorer : Explorer count) : Explorer count :=
  ⟨none, Rng.advance count.word.toNat (beginExploration count rate explorer.rng).2⟩

theorem stepOver_lone_greedy (explorer : Explorer count) (policy : PolicySnapshot count)
    (winner : Action count.word.toNat)
    (unserved : explorer.run.bind ExploratoryRun.serve = none)
    (calm : (beginExploration count policy.epsilon explorer.rng).1 = none)
    (lone : policy.candidates = [winner]) :
    explorer.stepOver policy = (winner, afterLoneGreedy count policy.epsilon explorer) := by
  unfold Explorer.stepOver afterLoneGreedy
  rw [unserved]
  dsimp only
  rw [PolicySnapshot.drawPersistent_def]
  dsimp only
  rw [calm]
  dsimp only
  refine Prod.ext ?_ ?_
  · rw [PolicySnapshot.greedy_action, lone, reservoir_cons]
    dsimp only
    rw [show (0 + 1 : UInt64) = 1 by decide, first_reservoir_draw]
    simp only [beq_self_eq_true, ↓reduceIte, reservoir_nil]
  · change Explorer.mk none
      (policy.greedy (beginExploration count policy.epsilon explorer.rng).2).2 = _
    rw [PolicySnapshot.greedy_rng]

end Explorer

section Controller

variable {dimension : Dimension} {actions : Nat}

private theorem reg_z {cfg : Acorn.Config} {s1 s2 : NumericState cfg dimension}
    {idx : FeatIdx dimension} (h : registers s1 idx = registers s2 idx) :
    (s1.transient.z.get idx).value = (s2.transient.z.get idx).value :=
  congrArg (fun v : Vector Binary32 9 => v[0]) h

private theorem reg_zDelta {cfg : Acorn.Config} {s1 s2 : NumericState cfg dimension}
    {idx : FeatIdx dimension} (h : registers s1 idx = registers s2 idx) :
    (s1.transient.zDelta.get idx).value = (s2.transient.zDelta.get idx).value :=
  congrArg (fun v : Vector Binary32 9 => v[1]) h

private theorem reg_deltaWeight {cfg : Acorn.Config} {s1 s2 : NumericState cfg dimension}
    {idx : FeatIdx dimension} (h : registers s1 idx = registers s2 idx) :
    (s1.transient.deltaWeight.get idx).value = (s2.transient.deltaWeight.get idx).value :=
  congrArg (fun v : Vector Binary32 9 => v[4]) h

private theorem paid_first_loop_fresh {history : List (Laid dimension actions)}
    {controller : Controller (Criterion.discounted.config .control) dimension actions}
    (quiet : CtrlQuiet .discounted controller history) (row : Action actions)
    (frame : ActiveSet dimension) (age : Nat) (near : age ≤ 1)
    (fresh : Fresh .discounted controller row frame age) :
    let next := (controller.learners.get row).state.learnFirstLoop
      (Criterion.discounted.config .control) Binary32.one controller.vDelta
      (decayOf .discounted)
    next.transient.eligible.toList.Nodup ∧
      (∀ slot, slot ∈ next.transient.eligible ↔ slot ∈ frame.indices) ∧
      (∀ slot ∈ frame.indices,
        numerical32 (next.weights.get slot).value =
          numerical32 (freshChain .discounted age) ∧
        (next.transient.z.get slot).value = freshChain .discounted (age + 1) ∧
        (next.transient.zDelta.get slot).value = .zero) ∧
      (∀ slot, slot ∉ frame.indices → (next.weights.get slot).value.isZero = true) := by
  have pt := firstLoop_pointwise (controller.learners.get row).state (row_unique controller row)
    Binary32.one controller.vDelta (decayOf .discounted)
  have keep : ∀ slot ∈ frame.indices,
      ((controller.learners.get row).state.firstLoopElement slot Binary32.one controller.vDelta
        (decayOf .discounted)).2 = false := by
    intro slot held
    have words := (quiet.rows row).slots slot
    have zEq : (slotOf (controller.learners.get row).state slot).z = freshChain .discounted age :=
      (fresh.1 slot held).2
    have above := freshChain_above .discounted (age + 1) (by omega)
    have facts := freshChain_facts .discounted age
    have lowered := mul_le_self facts.1 (small_decay .discounted) facts.2.1
      (decay_le_one .discounted)
    have nonzero : (slotOf (controller.learners.get row).state slot).z.isZero = false := by
      apply Bool.eq_false_iff.mpr
      intro zero
      have zr := zero_reads zero
      rw [zEq] at zr
      have prunePos := prune_nonneg
      change numerical32 pruneWord <
        numerical32 ((freshChain .discounted age).mul (decayOf .discounted)) at above
      linarith
    have threshold := words.reference nonzero
    have pruneEq : ((controller.learners.get row).state.firstLoopElement slot Binary32.one
        controller.vDelta (decayOf .discounted)).2 =
        ((slotOf (controller.learners.get row).state slot).z.mul (decayOf .discounted)).lessOrEqual
          ((slotOf (controller.learners.get row).state slot).lastAlpha.mul
            (Criterion.discounted.config .control).epsilon) := rfl
    rw [pruneEq, threshold, prune_eq, zEq, finite_lessOrEqual _ _
      (mul_small facts.1 (small_decay .discounted)).1 (by decide)]
    simp only [decide_eq_false_iff_not, not_le]
    exact above
  have memIff : ∀ slot,
      slot ∈ ((controller.learners.get row).state.learnFirstLoop
        (Criterion.discounted.config .control) Binary32.one controller.vDelta
        (decayOf .discounted)).transient.eligible ↔ slot ∈ frame.indices := by
    intro slot
    rw [pt.2.2.2.2.1 slot]
    constructor
    · intro ⟨hIn, _⟩
      by_contra hOut
      exact fresh.2 slot hOut hIn
    · intro held
      exact ⟨(fresh.1 slot held).1, keep slot held⟩
  refine ⟨pt.2.2.2.1, memIff, ?_, ?_⟩
  · intro slot held
    have hIn := (fresh.1 slot held).1
    have hKeep := keep slot held
    have upd := pt.2.2.2.2.2.2 slot hIn
    simp only [hKeep, Bool.false_eq_true, ↓reduceIte] at upd
    have words := (quiet.rows row).slots slot
    have zEq : (slotOf (controller.learners.get row).state slot).z = freshChain .discounted age :=
      (fresh.1 slot held).2
    have zs : Small (slotOf (controller.learners.get row).state slot).z :=
      small_between words.zFinite CurrentCreditHorizon.small_zero (small_bound .discounted)
        (by rw [zero_value]; exact words.zLow) words.zHigh
    have hW : numerical32 (((controller.learners.get row).state.learnFirstLoop
        (Criterion.discounted.config .control) Binary32.one controller.vDelta
        (decayOf .discounted)).weights.get slot).value =
        numerical32 (freshChain .discounted age) := by
      rw [upd.1]
      change numerical32 (slotOf ((controller.learners.get row).state.firstLoopElement slot
        Binary32.one controller.vDelta (decayOf .discounted)).1 slot).weight = _
      rw [first_element_weight, reward_weight_reads (Criterion.discounted.config .control).rule rfl
        words.weight zs words.zHigh words.zLow words.zDelta quiet.vDelta, zEq]
    have hZ : (((controller.learners.get row).state.learnFirstLoop
        (Criterion.discounted.config .control) Binary32.one controller.vDelta
        (decayOf .discounted)).transient.z.get slot).value = freshChain .discounted (age + 1) := by
      rw [reg_z upd.2.2]
      simp only [NumericState.firstLoopElement, get_set_vec, ite_true]
      change (slotOf (controller.learners.get row).state slot).z.mul (decayOf .discounted) = _
      rw [zEq]
      rfl
    have hZD : (((controller.learners.get row).state.learnFirstLoop
        (Criterion.discounted.config .control) Binary32.one controller.vDelta
        (decayOf .discounted)).transient.zDelta.get slot).value = .zero := by
      rw [reg_zDelta upd.2.2]
      simp only [NumericState.firstLoopElement, get_set_vec, ite_true]
    exact ⟨hW, hZ, hZD⟩
  · intro slot absent
    have upd := pt.2.2.2.2.2.1 slot (fresh.2 slot absent)
    rw [upd.1]
    exact ((quiet.rows row).slots slot).weight

private theorem paid_empty_first_loop
    {controller : Controller (Criterion.discounted.config .control) dimension actions}
    (row : Action actions)
    (empty : ∀ slot, slot ∉ (controller.learners.get row).state.transient.eligible) :
    let next := (controller.learners.get row).state.learnFirstLoop
      (Criterion.discounted.config .control) Binary32.one controller.vDelta
      (decayOf .discounted)
    (∀ slot, slot ∉ next.transient.eligible) ∧
      (∀ slot, next.weights.get slot = (controller.learners.get row).state.weights.get slot ∧
        (next.beta.get slot).value = ((controller.learners.get row).state.beta.get slot).value ∧
        registers next slot = registers (controller.learners.get row).state slot) := by
  have pt := firstLoop_pointwise (controller.learners.get row).state (row_unique controller row)
    Binary32.one controller.vDelta (decayOf .discounted)
  refine ⟨fun slot hIn => empty slot ((pt.2.2.2.2.1 slot).mp hIn).1,
    fun slot => pt.2.2.2.2.2.1 slot (empty slot)⟩

private theorem secondLoopElement_false_z {cfg : Acorn.Config} (e t : Binary32)
    (state : NumericState cfg dimension) (vDelta : Binary32) (idx : FeatIdx dimension) :
    ((NumericState.secondLoopElement cfg false e t state vDelta idx).1.transient.z.get idx).value =
      (state.transient.z.get idx).value.add
        (((cfg.eta.div e).mul (state.beta.get idx).alpha).mul (Binary32.one.sub t)) := by
  simp only [NumericState.secondLoopElement, NumericState.secondLoopElementAt,
    get_set_vec, ite_true]

private theorem secondLoopElement_false_zDelta {cfg : Acorn.Config} (e t : Binary32)
    (state : NumericState cfg dimension) (vDelta : Binary32) (idx : FeatIdx dimension) :
    ((NumericState.secondLoopElement cfg false e t state vDelta idx).1.transient.zDelta.get
      idx).value = (cfg.eta.div e).mul (state.beta.get idx).alpha := by
  simp only [NumericState.secondLoopElement, NumericState.secondLoopElementAt,
    get_set_vec, ite_true]

private theorem paid_third_second_loop {history : List (Laid dimension actions)}
    {controller : Controller (Criterion.discounted.config .control) dimension actions}
    (quiet : CtrlQuiet .discounted controller history) (row : Action actions)
    (empty : ∀ slot, slot ∉ (controller.learners.get row).state.transient.eligible)
    (features : ActiveSet dimension) (fits : features.indices.length ≤ 1999) :
    let afterFirst := (controller.learners.get row).state.learnFirstLoop
      (Criterion.discounted.config .control) Binary32.one controller.vDelta
      (decayOf .discounted)
    let out := afterFirst.learnSecondLoop (Criterion.discounted.config .control) features .zero
    out.2.isZero = true ∧
      out.1.transient.eligible.toList.Nodup ∧
      (∀ slot, slot ∈ out.1.transient.eligible ↔ slot ∈ features.indices) ∧
      (∀ slot, (out.1.weights.get slot).value.isZero = true) ∧
      (∀ slot ∈ features.indices,
        (out.1.transient.z.get slot).value = stepWord ∧
        (out.1.transient.zDelta.get slot).value.Finite) := by
  dsimp only
  have fl := paid_empty_first_loop row empty
  let afterFirst := (controller.learners.get row).state.learnFirstLoop
    (Criterion.discounted.config .control) Binary32.one controller.vDelta (decayOf .discounted)
  have sp := secondLoop_pointwise afterFirst features .zero
  have hDeltaZero : ∀ slot, (afterFirst.transient.deltaWeight.get slot).value.isZero = true := by
    intro slot
    rw [reg_deltaWeight (fl.2 slot).2.2]
    exact ((quiet.rows row).slots slot).deltaWeight
  have hZZero : ∀ slot, (afterFirst.transient.z.get slot).value = .zero := by
    intro slot
    rw [reg_z (fl.2 slot).2.2]
    exact registers_zero_trace _ slot (row_supported controller row slot (empty slot))
  have hAlphaEq : ∀ slot, (afterFirst.beta.get slot).alpha = stepWord := by
    intro slot
    apply logStep_alpha
    exact (fl.2 slot).2.1.trans ((quiet.rows row).slots slot).beta
  have hVdZero : (afterFirst.learnSecondLoop (Criterion.discounted.config .control) features
      .zero).2.isZero = true := by
    rw [sp.1, Binary32.sumFrom_def]
    apply zeroWord_foldlAdd _ _ (by decide)
    intro value member
    obtain ⟨slot, _, rfl⟩ := List.mem_map.mp member
    exact hDeltaZero slot
  have hEligList : (afterFirst.learnSecondLoop (Criterion.discounted.config .control) features
      .zero).1.transient.eligible.toList = features.indices := by
    rw [sp.2.2.2.2.1]
    have hNil : afterFirst.transient.eligible.toList = [] := by
      cases hL : afterFirst.transient.eligible.toList with
      | nil => rfl
      | cons head _ =>
        exact absurd (Array.mem_toList_iff.mp (hL ▸ List.mem_cons_self)) (fl.1 head)
    rw [hNil, List.nil_append]
    exact List.filter_eq_self.mpr fun slot _ => by rw [hZZero slot]; decide
  have hRate : Binary32.sumFrom .zero
      (features.indices.map fun idx => (afterFirst.beta.get idx).alpha) =
      repeatSum stepWord features.indices.length := by
    have hMap : (features.indices.map fun idx => (afterFirst.beta.get idx).alpha) =
        List.replicate features.indices.length stepWord := by
      rw [List.map_congr_left (fun idx _ => hAlphaEq idx), List.map_const']
    rw [hMap]
    rfl
  have hNoOver : (Criterion.discounted.config .control).eta.less
      (Binary32.sumFrom .zero
        (features.indices.map fun idx => (afterFirst.beta.get idx).alpha)) = false := by
    have rateBound := repeatSum_rate .discounted features.indices.length fits
    have etaFinite : (Criterion.discounted.config .control).eta.Finite := by decide
    rw [hRate, Binary32.less_eq_key]
    have notLt : ¬(Criterion.discounted.config .control).eta.key <
        (repeatSum stepWord features.indices.length).key := by
      intro ltKey
      have ltVal := (numerical32_strict_order _ _ etaFinite rateBound.1.1).mpr ltKey
      linarith [rateBound.2]
    simp [notLt]
  refine ⟨hVdZero, ?_, ?_, ?_, ?_⟩
  · rw [hEligList]
    exact features.nodup
  · intro slot
    rw [← Array.mem_toList_iff, hEligList]
  · intro slot
    rw [second_loop_weights, (fl.2 slot).1]
    exact ((quiet.rows row).slots slot).weight
  · intro slot held
    have upd := sp.2.2.2.2.2.2 slot held
    have hT : (Binary32.sumFrom .zero (features.indices.map fun idx =>
        (afterFirst.transient.z.get idx).value)).isZero = true := by
      rw [Binary32.sumFrom_def]
      apply zeroWord_foldlAdd _ _ (by decide)
      intro value member
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp member
      rw [hZZero idx]
      decide
    have hZ : ((afterFirst.learnSecondLoop (Criterion.discounted.config .control) features
        .zero).1.transient.z.get slot).value = stepWord := by
      rw [reg_z upd.2.2, hNoOver]
      simp only [Bool.false_eq_true, ite_false]
      rw [secondLoopElement_false_z, hZZero slot, hAlphaEq slot, scale_one .discounted,
        one_sub_zero hT]
      decide +kernel
    have hZD : ((afterFirst.learnSecondLoop (Criterion.discounted.config .control) features
        .zero).1.transient.zDelta.get slot).value.Finite := by
      rw [reg_zDelta upd.2.2, hNoOver]
      simp only [Bool.false_eq_true, ite_false]
      rw [secondLoopElement_false_zDelta, hAlphaEq slot, scale_one .discounted]
      exact small_step.1
    exact ⟨hZ, hZD⟩

private theorem weight_after_step_bounds (w z zDelta delta vDelta upper : Binary32)
    (wSmall : Small w) (wNonneg : 0 ≤ numerical32 w) (zSmall : Small z)
    (zNonneg : 0 ≤ numerical32 z) (zdFin : zDelta.Finite) (vdZero : vDelta.isZero = true)
    (dSmall : Small delta) (dNonneg : 0 ≤ numerical32 delta)
    (dLe : numerical32 delta ≤ numerical32 deltaCap) (uSmall : Small upper)
    (sumLe : numerical32 (w.add (deltaCap.mul z)) ≤ numerical32 upper) :
    let nextW := (Weight.project (Criterion.discounted.config .control).rule
      (w.add ((delta.mul z).sub (zDelta.mul vDelta)))).value
    Small nextW ∧ numerical32 w ≤ numerical32 nextW ∧
      numerical32 nextW ≤ numerical32 upper := by
  dsimp only
  have prod := mul_small dSmall zSmall
  have prodNonneg := mul_nonneg' dSmall zSmall dNonneg zNonneg
  have capProd := mul_small small_deltaCap zSmall
  have prodLe : numerical32 (delta.mul z) ≤ numerical32 (deltaCap.mul z) :=
    mul_mono dSmall zSmall small_deltaCap zSmall dNonneg zNonneg dLe le_rfl
  have capProdNonneg := mul_nonneg' small_deltaCap zSmall deltaCap_nonneg zNonneg
  have capProdLeZ : numerical32 (deltaCap.mul z) ≤ numerical32 z := by
    have hCapLeOne : numerical32 deltaCap ≤ 1 := by
      rw [deltaCap_value]
      norm_num
    exact capProd.2.mono (exact_word zSmall.1) (by nlinarith)
  have capProdSmall : Small (deltaCap.mul z) :=
    small_between capProd.1 CurrentCreditHorizon.small_zero zSmall
      (by rw [zero_value]; exact capProdNonneg) capProdLeZ
  have prodSmall : Small (delta.mul z) :=
    small_between prod.1 CurrentCreditHorizon.small_zero capProdSmall
      (by rw [zero_value]; exact prodNonneg) prodLe
  have zeroProd := finite_mul_zero zdFin vdZero
  have diffSame := sub_zero_same_val prodSmall zeroProd
  have diffSmall : Small ((delta.mul z).sub (zDelta.mul vDelta)) :=
    ⟨(sub_small prodSmall (zero_small zeroProd)).1, by rw [diffSame]; exact prodSmall.2⟩
  have rawAdd := add_small wSmall diffSmall
  have rawGe : numerical32 w ≤ numerical32 (w.add ((delta.mul z).sub (zDelta.mul vDelta))) :=
    le_add_right wSmall diffSmall (by rw [diffSame]; exact prodNonneg)
  have rawLe : numerical32 (w.add ((delta.mul z).sub (zDelta.mul vDelta))) ≤
      numerical32 upper := by
    have step := add_mono wSmall diffSmall wSmall capProdSmall le_rfl
      (by rw [diffSame]; exact prodLe)
    exact le_trans step sumLe
  have rawSmall : Small (w.add ((delta.mul z).sub (zDelta.mul vDelta))) :=
    small_between rawAdd.1 CurrentCreditHorizon.small_zero uSmall
      (by rw [zero_value]; exact le_trans wNonneg rawGe) rawLe
  rw [project_small_nonneg rawSmall (le_trans wNonneg rawGe)]
  exact ⟨rawSmall, rawGe, rawLe⟩

theorem post_reward_second_candidate {count : Word.Count}
    {history : List (Laid dimension count.word.toNat)}
    {ctrl2 : Controller (Criterion.discounted.config .control) dimension count.word.toNat}
    (quiet : CtrlQuiet .discounted ctrl2 history)
    (first second third : Action count.word.toNat)
    (thirdFirst : third ≠ first) (thirdSecond : third ≠ second)
    (frame0 frame1 frame2 frame3 frame4 : ActiveSet dimension)
    (fresh0 : Fresh .discounted ctrl2 first frame0 1)
    (fresh1 : Fresh .discounted ctrl2 second frame1 0)
    (emptyRest : ∀ row, row ≠ first → row ≠ second →
      ∀ slot, slot ∉ (ctrl2.learners.get row).state.transient.eligible)
    (fits2 : frame2.indices.length ≤ 1999)
    (fits3 : frame3.indices.length ≤ 1999)
    (fits4 : frame4.indices.length ≤ 1999)
    (sharesMid : 1 ≤ shared frame4 frame1)
    (distinctMid : shared frame4 frame0 ≤ shared frame4 frame1)
    (paidMid : shared frame4 frame2 ≤ 10 * shared frame4 frame1)
    (epsilon : SwiftTd.ExploreRate) :
    let ctrl3 := (ctrl2.step frame2 third .one).1
    let ctrl4 := (ctrl3.step frame3 first .zero).1
    (ctrl4.snapshot frame4 epsilon).candidates = [second] ∧
      ∀ rng, ((ctrl4.snapshot frame4 epsilon).greedy rng).1 = second := by
  dsimp only
  let ctrl3 := (ctrl2.step frame2 third .one).1
  let ctrl4 := (ctrl3.step frame3 first .zero).1
  have hStep2 : ctrl3 = ctrl2.creditStep frame2 third ((ctrl2.predictAll frame2).get third)
      Binary32.one (decayOf .discounted) := by
    have lag := ctrlQuiet_predict quiet frame2 third
    have gamma : (Criterion.discounted.config .control).rule.gamma.Finite := by decide
    change (ctrl2.step frame2 third .one).1 = _
    rw [step_eq, one_add_sub_zeros (finite_mul_zero gamma lag) quiet.vOld]
    rfl
  have hLags3 := creditStep_lags ctrl2 frame2 third ((ctrl2.predictAll frame2).get third)
    Binary32.one (decayOf .discounted)
  have hVOld3 : ctrl3.vOld.isZero = true := by
    rw [hStep2, hLags3.1]
    exact ctrlQuiet_predict quiet frame2 third
  have hRestart3 : ctrl3.restartPending = false := by
    rw [hStep2, hLags3.2.2]
  have hRowFirst3 : (ctrl3.learners.get first).state =
      (ctrl2.learners.get first).state.learnFirstLoop (Criterion.discounted.config .control)
        Binary32.one ctrl2.vDelta (decayOf .discounted) := by
    rw [hStep2, creditStep_row, credit_state, quiet.restart]
    simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff]
    exact fun h => absurd h thirdFirst
  have hRowSecond3 : (ctrl3.learners.get second).state =
      (ctrl2.learners.get second).state.learnFirstLoop (Criterion.discounted.config .control)
        Binary32.one ctrl2.vDelta (decayOf .discounted) := by
    rw [hStep2, creditStep_row, credit_state, quiet.restart]
    simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff]
    exact fun h => absurd h thirdSecond
  have hRowThird3 : (ctrl3.learners.get third).state =
      (((ctrl2.learners.get third).state.learnFirstLoop (Criterion.discounted.config .control)
        Binary32.one ctrl2.vDelta (decayOf .discounted)).learnSecondLoop
        (Criterion.discounted.config .control) frame2 .zero).1 := by
    rw [hStep2, creditStep_row, credit_state, quiet.restart]
    simp only [↓reduceIte, Bool.false_eq_true]
  have hRowOther3 : ∀ row, row ≠ first → row ≠ second → row ≠ third →
      (ctrl3.learners.get row).state =
        (ctrl2.learners.get row).state.learnFirstLoop (Criterion.discounted.config .control)
          Binary32.one ctrl2.vDelta (decayOf .discounted) := by
    intro row _ _ hT
    rw [hStep2, creditStep_row, credit_state, quiet.restart]
    simp only [Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff]
    exact fun h => absurd h.symm hT
  have hFirst3 := paid_first_loop_fresh quiet first frame0 1 le_rfl fresh0
  have hSecond3 := paid_first_loop_fresh quiet second frame1 0 (Nat.zero_le 1) fresh1
  have hThird3 := paid_third_second_loop quiet third (emptyRest third thirdFirst thirdSecond)
    frame2 fits2
  have hVDelta3 : ctrl3.vDelta.isZero = true := by
    rw [hStep2, hLags3.2.1, credit_state, quiet.restart]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hThird3.1
  let v3 := (ctrl3.predictAll frame3).get first
  have hV3Read : numerical32 v3 =
      numerical32 (repeatSum (freshChain .discounted 1) (shared frame3 frame0)) := by
    have rv := reward_values quiet frame2 third frame3 fits3 first
    have ft := fresh_total quiet first frame0 1 fresh0 frame3 fits3
    exact rv.trans ft
  have hShared3Le : shared frame3 frame0 ≤ 1999 := Nat.le_trans (shared_le frame3 frame0) fits3
  have hRep3 := freshSum_small .discounted 1 (shared frame3 frame0) hShared3Le
  have hV3Small : Small v3 := ⟨prediction_finite ctrl3 frame3 first, by
    rw [hV3Read]; exact hRep3.1.2⟩
  have hV3Nonneg : 0 ≤ numerical32 v3 := by
    rw [hV3Read]; exact hRep3.2.1
  have hV3Le : numerical32 v3 ≤ numerical32 deltaCap := by
    rw [hV3Read]; exact repeatSum_fresh1_le_deltaCap (shared frame3 frame0) hShared3Le
  let gamma : Binary32 := (Criterion.discounted.config .control).rule.gamma
  have hGammaSmall : Small gamma := small_named (by decide)
  have hGammaNonneg : 0 ≤ numerical32 gamma := by
    rw [← zero_value]
    exact num_le (by decide) (by decide) (by decide)
  have hGammaLeOne : numerical32 gamma ≤ numerical32 Binary32.one :=
    num_le (by decide) (by decide) (by decide)
  have hProd3 := mul_small hGammaSmall hV3Small
  have hProd3Nonneg := mul_nonneg' hGammaSmall hV3Small hGammaNonneg hV3Nonneg
  have hProd3Le : numerical32 (gamma.mul v3) ≤ numerical32 v3 := by
    have hComm := mul_mono hGammaSmall hV3Small small_one hV3Small hGammaNonneg hV3Nonneg
      hGammaLeOne le_rfl
    have hOne := mul_small small_one hV3Small
    have hOneVal : numerical32 (Binary32.one.mul v3) = numerical32 v3 := by
      have src := hOne.2
      rw [one_value, one_mul] at src
      exact rounded_unique src (exact_word hV3Small.1)
    rw [hOneVal] at hComm
    exact hComm
  have hProd3Small : Small (gamma.mul v3) :=
    small_between hProd3.1 CurrentCreditHorizon.small_zero hV3Small
      (by rw [zero_value]; exact hProd3Nonneg) hProd3Le
  let d3 := (Binary32.zero.add (gamma.mul v3)).sub ctrl3.vOld
  have hAdd3Val : numerical32 (Binary32.zero.add (gamma.mul v3)) = numerical32 (gamma.mul v3) :=
    zero_add_same_val (by decide) hProd3Small
  have hAdd3Small : Small (Binary32.zero.add (gamma.mul v3)) :=
    ⟨(add_small CurrentCreditHorizon.small_zero hProd3Small).1, by
      rw [hAdd3Val]; exact hProd3Small.2⟩
  have hD3Val : numerical32 d3 = numerical32 (gamma.mul v3) := by
    exact (sub_zero_same_val hAdd3Small hVOld3).trans hAdd3Val
  have hD3Small : Small d3 :=
    ⟨(sub_small hAdd3Small (zero_small hVOld3)).1, by rw [hD3Val]; exact hProd3Small.2⟩
  have hD3Nonneg : 0 ≤ numerical32 d3 := by rw [hD3Val]; exact hProd3Nonneg
  have hD3Le : numerical32 d3 ≤ numerical32 deltaCap := by
    rw [hD3Val]; exact le_trans hProd3Le hV3Le
  have hStep3 : ctrl4 = ctrl3.creditStep frame3 first v3 d3 (decayOf .discounted) := by
    change (ctrl3.step frame3 first .zero).1 = _
    rw [step_eq]
    rfl
  have hRow4W : ∀ row slot,
      ((ctrl4.learners.get row).state.weights.get slot).value =
        (((ctrl3.learners.get row).state.learnFirstLoop (Criterion.discounted.config .control)
          d3 ctrl3.vDelta (decayOf .discounted)).weights.get slot).value := by
    intro row slot
    rw [hStep3, creditStep_row, credit_state, hRestart3]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rw [second_loop_weights]
    · rfl
  have hSecondW : ∀ slot,
      (slot ∈ frame1.indices →
        Small ((ctrl4.learners.get second).state.weights.get slot).value ∧
        numerical32 stepWord ≤
          numerical32 ((ctrl4.learners.get second).state.weights.get slot).value ∧
        numerical32 ((ctrl4.learners.get second).state.weights.get slot).value ≤
          numerical32 secondCap) ∧
      (slot ∉ frame1.indices →
        ((ctrl4.learners.get second).state.weights.get slot).value.isZero = true) := by
    intro slot
    have pt := firstLoop_pointwise (ctrl3.learners.get second).state (row_unique ctrl3 second)
      d3 ctrl3.vDelta (decayOf .discounted)
    constructor
    · intro held
      have hIn : slot ∈ (ctrl3.learners.get second).state.transient.eligible := by
        rw [hRowSecond3]
        exact (hSecond3.2.1 slot).mpr held
      have upd := pt.2.2.2.2.2.2 slot hIn
      have hW4 : (((ctrl3.learners.get second).state.firstLoopElement slot d3
          ctrl3.vDelta (decayOf .discounted)).1.weights.get slot).value =
          (Weight.project (Criterion.discounted.config .control).rule
            ((slotOf (ctrl3.learners.get second).state slot).weight.add
              ((d3.mul (slotOf (ctrl3.learners.get second).state slot).z).sub
                ((slotOf (ctrl3.learners.get second).state slot).zDelta.mul
                  ctrl3.vDelta)))).value :=
        first_element_weight (ctrl3.learners.get second).state slot d3 ctrl3.vDelta
          (decayOf .discounted)
      rw [hRow4W second slot, upd.1, hW4]
      have hW3 : numerical32 (slotOf (ctrl3.learners.get second).state slot).weight =
          numerical32 stepWord := by
        change numerical32 ((ctrl3.learners.get second).state.weights.get slot).value = _
        rw [hRowSecond3]
        exact (hSecond3.2.2.1 slot held).1
      have hW3Small : Small (slotOf (ctrl3.learners.get second).state slot).weight :=
        ⟨(weight_legal _).1, by rw [hW3]; exact small_step.2⟩
      have hZ3 : (slotOf (ctrl3.learners.get second).state slot).z = freshChain .discounted 1 := by
        change ((ctrl3.learners.get second).state.transient.z.get slot).value = _
        rw [hRowSecond3]
        exact (hSecond3.2.2.1 slot held).2.1
      have hZD3 : (slotOf (ctrl3.learners.get second).state slot).zDelta = .zero := by
        change ((ctrl3.learners.get second).state.transient.zDelta.get slot).value = _
        rw [hRowSecond3]
        exact (hSecond3.2.2.1 slot held).2.2
      have hAddSame : numerical32 ((slotOf (ctrl3.learners.get second).state slot).weight.add
          (deltaCap.mul (freshChain .discounted 1))) = numerical32 secondCap := by
        have capProd := mul_small small_deltaCap (freshChain_facts .discounted 1).1
        exact add_same_value _ _ _ hW3Small.1 small_step.1 capProd.1 hW3
      have hB := weight_after_step_bounds
        (slotOf (ctrl3.learners.get second).state slot).weight
        (slotOf (ctrl3.learners.get second).state slot).z
        (slotOf (ctrl3.learners.get second).state slot).zDelta d3 ctrl3.vDelta secondCap
        hW3Small (by rw [hW3]; exact step_nonneg)
        (by rw [hZ3]; exact (freshChain_facts .discounted 1).1)
        (by rw [hZ3]; exact (freshChain_facts .discounted 1).2.1)
        (by rw [hZD3]; decide) hVDelta3 hD3Small hD3Nonneg hD3Le small_secondCap
        (by rw [hZ3, hAddSame])
      exact ⟨hB.1, by rw [← hW3]; exact hB.2.1, hB.2.2⟩
    · intro absent
      have hOut : slot ∉ (ctrl3.learners.get second).state.transient.eligible := by
        rw [hRowSecond3]
        intro hIn
        exact absent ((hSecond3.2.1 slot).mp hIn)
      have upd := pt.2.2.2.2.2.1 slot hOut
      rw [hRow4W second slot, upd.1, hRowSecond3]
      exact hSecond3.2.2.2 slot absent
  have hFirstW : ∀ slot,
      (slot ∈ frame0.indices →
        Small ((ctrl4.learners.get first).state.weights.get slot).value ∧
        0 ≤ numerical32 ((ctrl4.learners.get first).state.weights.get slot).value ∧
        numerical32 ((ctrl4.learners.get first).state.weights.get slot).value ≤
          numerical32 firstCap) ∧
      (slot ∉ frame0.indices →
        ((ctrl4.learners.get first).state.weights.get slot).value.isZero = true) := by
    intro slot
    have pt := firstLoop_pointwise (ctrl3.learners.get first).state (row_unique ctrl3 first)
      d3 ctrl3.vDelta (decayOf .discounted)
    constructor
    · intro held
      have hIn : slot ∈ (ctrl3.learners.get first).state.transient.eligible := by
        rw [hRowFirst3]
        exact (hFirst3.2.1 slot).mpr held
      have upd := pt.2.2.2.2.2.2 slot hIn
      have hW4 : (((ctrl3.learners.get first).state.firstLoopElement slot d3
          ctrl3.vDelta (decayOf .discounted)).1.weights.get slot).value =
          (Weight.project (Criterion.discounted.config .control).rule
            ((slotOf (ctrl3.learners.get first).state slot).weight.add
              ((d3.mul (slotOf (ctrl3.learners.get first).state slot).z).sub
                ((slotOf (ctrl3.learners.get first).state slot).zDelta.mul
                  ctrl3.vDelta)))).value :=
        first_element_weight (ctrl3.learners.get first).state slot d3 ctrl3.vDelta
          (decayOf .discounted)
      rw [hRow4W first slot, upd.1, hW4]
      have hW3 : numerical32 (slotOf (ctrl3.learners.get first).state slot).weight =
          numerical32 (freshChain .discounted 1) := by
        change numerical32 ((ctrl3.learners.get first).state.weights.get slot).value = _
        rw [hRowFirst3]
        exact (hFirst3.2.2.1 slot held).1
      have hW3Small : Small (slotOf (ctrl3.learners.get first).state slot).weight :=
        ⟨(weight_legal _).1, by rw [hW3]; exact (freshChain_facts .discounted 1).1.2⟩
      have hW3Nonneg : 0 ≤ numerical32 (slotOf (ctrl3.learners.get first).state slot).weight := by
        rw [hW3]
        exact (freshChain_facts .discounted 1).2.1
      have hZ3 : (slotOf (ctrl3.learners.get first).state slot).z = freshChain .discounted 2 := by
        change ((ctrl3.learners.get first).state.transient.z.get slot).value = _
        rw [hRowFirst3]
        exact (hFirst3.2.2.1 slot held).2.1
      have hZD3 : (slotOf (ctrl3.learners.get first).state slot).zDelta = .zero := by
        change ((ctrl3.learners.get first).state.transient.zDelta.get slot).value = _
        rw [hRowFirst3]
        exact (hFirst3.2.2.1 slot held).2.2
      have hAddSame : numerical32 ((slotOf (ctrl3.learners.get first).state slot).weight.add
          (deltaCap.mul (freshChain .discounted 2))) = numerical32 firstCap := by
        have capProd := mul_small small_deltaCap (freshChain_facts .discounted 2).1
        exact add_same_value _ _ _ hW3Small.1 (freshChain_facts .discounted 1).1.1 capProd.1 hW3
      have hB := weight_after_step_bounds
        (slotOf (ctrl3.learners.get first).state slot).weight
        (slotOf (ctrl3.learners.get first).state slot).z
        (slotOf (ctrl3.learners.get first).state slot).zDelta d3 ctrl3.vDelta firstCap
        hW3Small hW3Nonneg
        (by rw [hZ3]; exact (freshChain_facts .discounted 2).1)
        (by rw [hZ3]; exact (freshChain_facts .discounted 2).2.1)
        (by rw [hZD3]; decide) hVDelta3 hD3Small hD3Nonneg hD3Le small_firstCap
        (by rw [hZ3, hAddSame])
      exact ⟨hB.1, le_trans hW3Nonneg hB.2.1, hB.2.2⟩
    · intro absent
      have hOut : slot ∉ (ctrl3.learners.get first).state.transient.eligible := by
        rw [hRowFirst3]
        intro hIn
        exact absent ((hFirst3.2.1 slot).mp hIn)
      have upd := pt.2.2.2.2.2.1 slot hOut
      rw [hRow4W first slot, upd.1, hRowFirst3]
      exact hFirst3.2.2.2 slot absent
  have hThirdW : ∀ slot,
      (slot ∈ frame2.indices →
        Small ((ctrl4.learners.get third).state.weights.get slot).value ∧
        0 ≤ numerical32 ((ctrl4.learners.get third).state.weights.get slot).value ∧
        numerical32 ((ctrl4.learners.get third).state.weights.get slot).value ≤
          numerical32 thirdCap) ∧
      (slot ∉ frame2.indices →
        ((ctrl4.learners.get third).state.weights.get slot).value.isZero = true) := by
    intro slot
    have pt := firstLoop_pointwise (ctrl3.learners.get third).state (row_unique ctrl3 third)
      d3 ctrl3.vDelta (decayOf .discounted)
    constructor
    · intro held
      have hIn : slot ∈ (ctrl3.learners.get third).state.transient.eligible := by
        rw [hRowThird3]
        exact (hThird3.2.2.1 slot).mpr held
      have upd := pt.2.2.2.2.2.2 slot hIn
      have hW4 : (((ctrl3.learners.get third).state.firstLoopElement slot d3
          ctrl3.vDelta (decayOf .discounted)).1.weights.get slot).value =
          (Weight.project (Criterion.discounted.config .control).rule
            ((slotOf (ctrl3.learners.get third).state slot).weight.add
              ((d3.mul (slotOf (ctrl3.learners.get third).state slot).z).sub
                ((slotOf (ctrl3.learners.get third).state slot).zDelta.mul
                  ctrl3.vDelta)))).value :=
        first_element_weight (ctrl3.learners.get third).state slot d3 ctrl3.vDelta
          (decayOf .discounted)
      rw [hRow4W third slot, upd.1, hW4]
      have hW3Zero : (slotOf (ctrl3.learners.get third).state slot).weight.isZero = true := by
        change ((ctrl3.learners.get third).state.weights.get slot).value.isZero = true
        rw [hRowThird3]
        exact hThird3.2.2.2.1 slot
      have hZ3 : (slotOf (ctrl3.learners.get third).state slot).z = stepWord := by
        change ((ctrl3.learners.get third).state.transient.z.get slot).value = _
        rw [hRowThird3]
        exact (hThird3.2.2.2.2 slot held).1
      have hZD3 : (slotOf (ctrl3.learners.get third).state slot).zDelta.Finite := by
        change ((ctrl3.learners.get third).state.transient.zDelta.get slot).value.Finite
        rw [hRowThird3]
        exact (hThird3.2.2.2.2 slot held).2
      have hAddSame : numerical32 ((slotOf (ctrl3.learners.get third).state slot).weight.add
          (deltaCap.mul stepWord)) = numerical32 thirdCap :=
        zero_add_same_val hW3Zero small_thirdCap
      have hB := weight_after_step_bounds
        (slotOf (ctrl3.learners.get third).state slot).weight
        (slotOf (ctrl3.learners.get third).state slot).z
        (slotOf (ctrl3.learners.get third).state slot).zDelta d3 ctrl3.vDelta thirdCap
        (zero_small hW3Zero) (by rw [zero_reads hW3Zero])
        (by rw [hZ3]; exact small_step) (by rw [hZ3]; exact step_nonneg)
        hZD3 hVDelta3 hD3Small hD3Nonneg hD3Le small_thirdCap (by rw [hZ3, hAddSame])
      exact ⟨hB.1, by rw [zero_reads hW3Zero] at hB; exact hB.2.1, hB.2.2⟩
    · intro absent
      have hOut : slot ∉ (ctrl3.learners.get third).state.transient.eligible := by
        rw [hRowThird3]
        intro hIn
        exact absent ((hThird3.2.2.1 slot).mp hIn)
      have upd := pt.2.2.2.2.2.1 slot hOut
      rw [hRow4W third slot, upd.1, hRowThird3]
      exact hThird3.2.2.2.1 slot
  have hOtherW : ∀ row, row ≠ first → row ≠ second → row ≠ third →
      ∀ slot, ((ctrl4.learners.get row).state.weights.get slot).value.isZero = true := by
    intro row hF hS hT slot
    have pt := firstLoop_pointwise (ctrl3.learners.get row).state (row_unique ctrl3 row)
      d3 ctrl3.vDelta (decayOf .discounted)
    have fl := paid_empty_first_loop row (emptyRest row hF hS)
    have hOut : slot ∉ (ctrl3.learners.get row).state.transient.eligible := by
      rw [hRowOther3 row hF hS hT]
      exact fl.1 slot
    have upd := pt.2.2.2.2.2.1 slot hOut
    rw [hRow4W row slot, upd.1, hRowOther3 row hF hS hT, (fl.2 slot).1]
    exact ((quiet.rows row).slots slot).weight
  have hValEq : ∀ row, (ctrl4.snapshot frame4 epsilon).values.get row =
      Binary32.sumFrom .zero (frame4.indices.map fun slot =>
        ((ctrl4.learners.get row).state.weights.get slot).value) := by
    intro row
    rw [Controller.snapshot_def]
    dsimp only
    rw [Controller.predictAll_def, get_map_vec, NumericState.linearPrediction_eq_sumFrom]
  have hSecondLe := sumFrom_filter_le secondCap small_secondCap secondCap_nonneg secondCap_bound
    (fun slot => decide (slot ∈ frame1.indices))
    (fun slot => ((ctrl4.learners.get second).state.weights.get slot).value)
    (fun slot hs => by
      have held := of_decide_eq_true hs
      exact ⟨(hSecondW slot).1 held |>.1,
        le_trans step_nonneg ((hSecondW slot).1 held).2.1, ((hSecondW slot).1 held).2.2⟩)
    (fun slot hs => (hSecondW slot).2 (of_decide_eq_false hs)) frame4.indices fits4
  have hSecondGe := sumFrom_filter_ge stepWord secondCap small_step step_nonneg step_bound
    small_secondCap secondCap_nonneg secondCap_bound
    (fun slot => decide (slot ∈ frame1.indices))
    (fun slot => ((ctrl4.learners.get second).state.weights.get slot).value)
    (fun slot hs => (hSecondW slot).1 (of_decide_eq_true hs))
    (fun slot hs => (hSecondW slot).2 (of_decide_eq_false hs)) frame4.indices fits4
  refine margin_candidate_ge (ctrl4.snapshot frame4 epsilon) second stepWord (shared frame4 frame1)
    small_step step_nonneg step_bound (Nat.le_trans (shared_le frame4 frame1) fits4)
    (fun row => by
      rw [Controller.snapshot_def]
      exact prediction_finite ctrl4 frame4 row)
    (by rw [hValEq second]; exact hSecondLe.1)
    (by rw [hValEq second]; exact hSecondGe) fun row other => ?_
  by_cases hF : row = first
  · subst row
    have hFirstLe := sumFrom_filter_le firstCap small_firstCap firstCap_nonneg firstCap_bound
      (fun slot => decide (slot ∈ frame0.indices))
      (fun slot => ((ctrl4.learners.get first).state.weights.get slot).value)
      (fun slot hs => (hFirstW slot).1 (of_decide_eq_true hs))
      (fun slot hs => (hFirstW slot).2 (of_decide_eq_false hs)) frame4.indices fits4
    exact ⟨firstCap, shared frame4 frame0, small_firstCap.1, firstCap_nonneg, firstCap_bound,
      Nat.le_trans (shared_le frame4 frame0) fits4,
      by rw [hValEq first]; exact hFirstLe.2.2,
      step_leads_firstCap (shared frame4 frame1) (shared frame4 frame0) sharesMid distinctMid⟩
  · by_cases hT : row = third
    · subst row
      have hThirdLe := sumFrom_filter_le thirdCap small_thirdCap thirdCap_nonneg thirdCap_bound
        (fun slot => decide (slot ∈ frame2.indices))
        (fun slot => ((ctrl4.learners.get third).state.weights.get slot).value)
        (fun slot hs => (hThirdW slot).1 (of_decide_eq_true hs))
        (fun slot hs => (hThirdW slot).2 (of_decide_eq_false hs)) frame4.indices fits4
      exact ⟨thirdCap, shared frame4 frame2, small_thirdCap.1, thirdCap_nonneg, thirdCap_bound,
        Nat.le_trans (shared_le frame4 frame2) fits4,
        by rw [hValEq third]; exact hThirdLe.2.2,
        step_leads_thirdCap (shared frame4 frame1) (shared frame4 frame2) sharesMid paidMid⟩
    · have hZero : ((ctrl4.snapshot frame4 epsilon).values.get row).isZero = true := by
        rw [hValEq row, Binary32.sumFrom_def]
        apply zeroWord_foldlAdd _ _ (by decide)
        intro value member
        obtain ⟨slot, _, rfl⟩ := List.mem_map.mp member
        exact hOtherW row hF other hT slot
      exact ⟨.zero, 0, by decide, le_of_eq zero_value.symm, by rw [zero_value]; positivity,
        Nat.zero_le 1999, by rw [zero_reads hZero, repeatSum_zero, zero_value],
        own_alone 0 (shared frame4 frame1) (by omega) sharesMid⟩

end Controller

section Run

variable {interface : Interface} {profile : FeatureProfile} {config : Features.Config}
  {dimension : Dimension} {planning : PlanningSelection}

theorem lock_keeps (primitive : profile.usesHierarchy = false)
    (perStep : profile.credit = .perStep) (declared : profile.rate = .declared)
    (agent : Agent interface profile config .discounted dimension planning)
    (quiet : Quiet agent.control) (ctrl : CtrlQuiet .discounted (controlOf agent) [])
    (first second : Kernel.Act interface) (shown later paid : Percept interface)
    (apart : first ≠ second)
    (opens : Kernel.actionAt (lock first second shown later paid) (executedAgent agent)
      Lock.start 0 = first)
    (turns : Kernel.actionAt (lock first second shown later paid) (executedAgent agent)
      Lock.start 1 = second)
    (thirdFirst : Kernel.actionAt (lock first second shown later paid) (executedAgent agent)
      Lock.start 2 ≠ first)
    (thirdSecond : Kernel.actionAt (lock first second shown later paid) (executedAgent agent)
      Lock.start 2 ≠ second)
    (young : agent.clock.toNat + 4 ≤ config.tester.maturity)
    (silent : shown.reward = .zero) (still : later.reward = .zero) (pays : paid.reward = .one)
    (fits0 :
      (laidAt agent (lock first second shown later paid) Lock.start 0).features.indices.length
        ≤ 1999)
    (fits1 :
      (laidAt agent (lock first second shown later paid) Lock.start 1).features.indices.length
        ≤ 1999)
    (fits2 :
      (laidAt agent (lock first second shown later paid) Lock.start 2).features.indices.length
        ≤ 1999)
    (fits3 :
      (laidAt agent (lock first second shown later paid) Lock.start 3).features.indices.length
        ≤ 1999)
    (fits4 :
      (laidAt agent (lock first second shown later paid) Lock.start 4).features.indices.length
        ≤ 1999)
    (sharesStart : 1 ≤ shared
      (laidAt agent (lock first second shown later paid) Lock.start 3).features
      (laidAt agent (lock first second shown later paid) Lock.start 0).features)
    (distinctStart :
      shared (laidAt agent (lock first second shown later paid) Lock.start 3).features
        (laidAt agent (lock first second shown later paid) Lock.start 1).features * 100 ≤
      89 * (shared (laidAt agent (lock first second shown later paid) Lock.start 3).features
        (laidAt agent (lock first second shown later paid) Lock.start 0).features - 1))
    (sharesMid : 1 ≤ shared
      (laidAt agent (lock first second shown later paid) Lock.start 4).features
      (laidAt agent (lock first second shown later paid) Lock.start 1).features)
    (distinctMid :
      shared (laidAt agent (lock first second shown later paid) Lock.start 4).features
        (laidAt agent (lock first second shown later paid) Lock.start 0).features ≤
      shared (laidAt agent (lock first second shown later paid) Lock.start 4).features
        (laidAt agent (lock first second shown later paid) Lock.start 1).features)
    (paidMid :
      shared (laidAt agent (lock first second shown later paid) Lock.start 4).features
        (laidAt agent (lock first second shown later paid) Lock.start 2).features ≤
      10 * shared (laidAt agent (lock first second shown later paid) Lock.start 4).features
        (laidAt agent (lock first second shown later paid) Lock.start 1).features)
    (unserved3 : ((explorerOf agent.control).after 3).run.bind ExploratoryRun.serve = none)
    (calm3 : (beginExploration interface.actions declaredRate
      ((explorerOf agent.control).after 3).rng).1 = none)
    (calm4 : (beginExploration interface.actions declaredRate
      (afterLoneGreedy interface.actions declaredRate
        ((explorerOf agent.control).after 3)).rng).1 = none) :
    Kernel.actionAt (lock first second shown later paid) (executedAgent agent) Lock.start 3 =
        first ∧
      Kernel.actionAt (lock first second shown later paid) (executedAgent agent) Lock.start 4 =
        second ∧
      Kernel.perceptAt (lock first second shown later paid) (executedAgent agent) Lock.start 5 =
        paid := by
  let world := lock first second shown later paid
  let exec := executedAgent agent
  obtain ⟨shows, next, ended, back⟩ := lock_visit first second shown later paid exec 0 rfl
  have paidAt : Kernel.perceptAt world exec Lock.start 2 = paid := by
    change world.percept (Kernel.stateAt world exec Lock.start (0 + 1 + 1)) = paid
    rw [ended]
    change world.percept (Lock.done (decide (Kernel.actionAt world exec Lock.start 0 = first) &&
      decide (Kernel.actionAt world exec Lock.start 1 = second))) = paid
    rw [opens, turns, decide_eq_true rfl, decide_eq_true rfl]
    rfl
  have silentBefore : ∀ earlier, earlier < 2 →
      (Kernel.perceptAt world exec Lock.start earlier).reward = .zero := by
    intro earlier before
    obtain rfl | rfl : earlier = 0 ∨ earlier = 1 := by omega
    · rw [shows]; exact silent
    · rw [show (1 : ℕ) = 0 + 1 from rfl, next]; exact still
  have fitsBefore : ∀ earlier, earlier < 2 →
      (laidAt agent world Lock.start earlier).features.indices.length ≤ 1999 := by
    intro earlier before
    obtain rfl | rfl : earlier = 0 ∨ earlier = 1 := by omega
    · exact fits0
    · exact fits1
  have distinctBefore : ∀ one two, one < 2 → two < 2 → one ≠ two →
      Kernel.actionAt world exec Lock.start one ≠ Kernel.actionAt world exec Lock.start two := by
    intro one two h1 h2 hne
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (one = 0 ∧ two = 1) ∨ (one = 1 ∧ two = 0) := by omega
    · exact fun same => apart (opens.symm.trans (same.trans turns))
    · exact fun same => apart (opens.symm.trans (same.symm.trans turns))
  have alone0 : Leads (freshChain .discounted (1 - 0))
      (shared (laidAt agent world Lock.start 3).features
        (laidAt agent world Lock.start 0).features) .zero 0 :=
    own_alone 1 _ (by omega) sharesStart
  have margin0 : ∀ other, other ≤ 1 → other ≠ 0 →
      Leads (freshChain .discounted (1 - 0))
        (shared (laidAt agent world Lock.start 3).features
          (laidAt agent world Lock.start 0).features)
        (freshChain .discounted (1 - other))
        (shared (laidAt agent world Lock.start 3).features
          (laidAt agent world Lock.start other).features) := by
    intro other hle hne
    obtain rfl : other = 1 := by omega
    exact later_leads 1 1 _ _ (by omega) le_rfl le_rfl sharesStart distinctStart
  have act3 : Kernel.actionAt world exec Lock.start 3 = first := by
    have chosen := first_choice_leading primitive perStep declared agent quiet ctrl world
      Lock.start 1 (by omega) (by omega) silentBefore (by rw [paidAt]; exact pays) fitsBefore
      fits3 distinctBefore 0 (by omega) alone0 margin0 unserved3 calm3
    exact chosen.trans opens
  have cand3 : ((controlOf (Kernel.memoryAt world exec Lock.start 3)).snapshot
      (laidAt agent world Lock.start 3).features declaredRate).candidates = [first] := by
    have pc := paid_candidates primitive perStep agent quiet ctrl world Lock.start 2 (by omega)
      silentBefore (by rw [paidAt]; exact pays) fitsBefore
      (laidAt agent world Lock.start 3).features fits3 declaredRate
    have lc := (leading_candidate primitive perStep agent quiet ctrl world Lock.start 1 (by omega)
      (by omega) silentBefore fitsBefore distinctBefore (laidAt agent world Lock.start 3).features
      fits3 0 (by omega) alone0 margin0 declaredRate).1
    rw [pc, lc, opens]
  obtain ⟨rest2, tracked2, -⟩ := quiet_actions primitive declared agent quiet world Lock.start 2
    (fun earlier before => by rw [silentBefore earlier before]; decide)
  have stepped2 := act_explores (Kernel.memoryAt world exec Lock.start 2) primitive declared
    rest2.control (Kernel.perceptAt world exec Lock.start 2)
  have exp3 : explorerOf (Kernel.memoryAt world exec Lock.start 3).control =
      (explorerOf agent.control).after 3 := by
    change explorerOf ((Kernel.memoryAt world exec Lock.start 2).act
      (Kernel.perceptAt world exec Lock.start 2)).1.control = _
    rw [stepped2.2, tracked2]
    rfl
  have exp4 : explorerOf (Kernel.memoryAt world exec Lock.start 4).control =
      afterLoneGreedy interface.actions declaredRate ((explorerOf agent.control).after 3) := by
    have drawn3 := (act_draws (Kernel.memoryAt world exec Lock.start 3) primitive declared
      (Kernel.perceptAt world exec Lock.start 3)).2
    change explorerOf ((Kernel.memoryAt world exec Lock.start 3).act
      (Kernel.perceptAt world exec Lock.start 3)).1.control = _
    rw [drawn3, exp3]
    let snap3 := (controlOf (Kernel.memoryAt world exec Lock.start 3)).snapshot
      (laidAt agent world Lock.start 3).features declaredRate
    have hEps3 : snap3.epsilon = declaredRate := by
      dsimp only [snap3]
      rw [Controller.snapshot_def]
    have lone := stepOver_lone_greedy ((explorerOf agent.control).after 3) snap3 first unserved3
      (by rw [hEps3]; exact calm3) cand3
    have hSnd := congrArg Prod.snd lone
    rw [hEps3] at hSnd
    exact hSnd
  obtain ⟨-, ctrl2Quiet⟩ := loop_quiet primitive perStep agent [] quiet ctrl world Lock.start 2
    (by omega) silentBefore fitsBefore
  rw [List.nil_append] at ctrl2Quiet
  have fresh0 : Fresh .discounted (controlOf (Kernel.memoryAt world exec Lock.start 2)) first
      (laidAt agent world Lock.start 0).features 1 := by
    have lf := loop_fresh primitive perStep agent quiet ctrl world Lock.start 0 1 (by omega)
      (by omega) silentBefore fitsBefore (fun other early hne _ => distinctBefore other 0 early
        (by omega) hne)
    rw [laidAt_row agent world Lock.start 0, opens] at lf
    exact lf
  have fresh1 : Fresh .discounted (controlOf (Kernel.memoryAt world exec Lock.start 2)) second
      (laidAt agent world Lock.start 1).features 0 := by
    have lf := loop_fresh primitive perStep agent quiet ctrl world Lock.start 1 0 (by omega)
      (by omega) silentBefore fitsBefore (fun other early hne _ => distinctBefore other 1 early
        (by omega) hne)
    rw [laidAt_row agent world Lock.start 1, turns] at lf
    exact lf
  have emptyRest : ∀ row, row ≠ first → row ≠ second →
      ∀ slot, slot ∉ ((controlOf (Kernel.memoryAt world exec Lock.start 2)).learners.get
        row).state.transient.eligible := by
    intro row hF hS slot
    exact (ctrlQuiet_dormant ctrl2Quiet row slot (unlaid_window agent world Lock.start 2
      (creditReach .discounted) row slot fun earlier early _ same => by
        obtain rfl | rfl : earlier = 0 ∨ earlier = 1 := by omega
        · exact absurd (opens.symm.trans same).symm hF
        · exact absurd (turns.symm.trans same).symm hS)).1
  have hCtrl3 : controlOf (Kernel.memoryAt world exec Lock.start 3) =
      ((controlOf (Kernel.memoryAt world exec Lock.start 2)).step
        (laidAt agent world Lock.start 2).features
        (Kernel.actionAt world exec Lock.start 2) .one).1 := by
    have lp := loop_paid primitive perStep agent world Lock.start 2 (by omega)
      (by rw [paidAt]; exact pays)
    rw [laidAt_row agent world Lock.start 2] at lp
    exact lp
  obtain ⟨shows3, _, ended2, _⟩ := lock_visit first second shown later paid exec 3 back
  have hCtrl4 : controlOf (Kernel.memoryAt world exec Lock.start 4) =
      ((controlOf (Kernel.memoryAt world exec Lock.start 3)).step
        (laidAt agent world Lock.start 3).features first .zero).1 := by
    have clock3 := loop_clock primitive agent world Lock.start 3
    have ys := young_step primitive perStep (Kernel.memoryAt world exec Lock.start 3)
      (Kernel.perceptAt world exec Lock.start 3) (Nat.lt_of_le_of_lt clock3 (by omega))
    have centred : Criterion.center .discounted (Kernel.perceptAt world exec Lock.start 3).reward 1
        (finishInput ((Kernel.memoryAt world exec Lock.start 3).choose .learnThenAct
          (Kernel.perceptAt world exec Lock.start 3))).average.rate = .zero := by
      rw [Criterion.center_discounted, shows3]
      exact silent
    rw [centred] at ys
    have row3 : ((Kernel.memoryAt world exec Lock.start 3).choose .learnThenAct
        (Kernel.perceptAt world exec Lock.start 3)).decision.action = first := by
      exact (laidAt_row agent world Lock.start 3).trans act3
    rw [row3] at ys
    exact (congrArg controlOf (loop_step agent world Lock.start 3)).trans ys
  have cand4 := post_reward_second_candidate ctrl2Quiet first second
    (Kernel.actionAt world exec Lock.start 2) thirdFirst thirdSecond
    (laidAt agent world Lock.start 0).features (laidAt agent world Lock.start 1).features
    (laidAt agent world Lock.start 2).features (laidAt agent world Lock.start 3).features
    (laidAt agent world Lock.start 4).features fresh0 fresh1 emptyRest fits2 fits3 fits4
    sharesMid distinctMid paidMid declaredRate
  have act4 : Kernel.actionAt world exec Lock.start 4 = second := by
    have drawn4 := (act_draws (Kernel.memoryAt world exec Lock.start 4) primitive declared
      (Kernel.perceptAt world exec Lock.start 4)).1
    change ((Kernel.memoryAt world exec Lock.start 4).act
      (Kernel.perceptAt world exec Lock.start 4)).2.action = second
    rw [drawn4, exp4]
    let snap4 := (controlOf (Kernel.memoryAt world exec Lock.start 4)).snapshot
      (laidAt agent world Lock.start 4).features declaredRate
    have hEps4 : snap4.epsilon = declaredRate := by
      dsimp only [snap4]
      rw [Controller.snapshot_def]
    have greedy4 := Explorer.stepOver_greedy
      (afterLoneGreedy interface.actions declaredRate ((explorerOf agent.control).after 3))
      snap4 rfl (by rw [hEps4]; exact calm4)
    change ((afterLoneGreedy interface.actions declaredRate
      ((explorerOf agent.control).after 3)).stepOver snap4).1 = second
    rw [greedy4]
    dsimp only [snap4]
    rw [hCtrl4, hCtrl3]
    exact cand4.2 _
  refine ⟨act3, act4, ?_⟩
  change world.percept (Kernel.stateAt world exec Lock.start (3 + 1 + 1)) = paid
  rw [ended2]
  change world.percept (Lock.done (decide (Kernel.actionAt world exec Lock.start 3 = first) &&
    decide (Kernel.actionAt world exec Lock.start 4 = second))) = paid
  rw [act3, act4, decide_eq_true rfl, decide_eq_true rfl]
  rfl

end Run

section Rung

private def afterByWord (explorer : Explorer Grid.interface.actions) :
    ℕ → Explorer Grid.interface.actions
  | 0 => explorer
  | time + 1 => (afterByWord explorer time).byWord.2

private theorem after_eq_byWord (explorer : Explorer Grid.interface.actions) (time : ℕ) :
    explorer.after time = afterByWord explorer time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    simp only [Explorer.after, afterByWord, ih, Explorer.step_eq]

theorem lock_calm4 :
    (beginExploration Grid.interface.actions declaredRate
      (afterLoneGreedy Grid.interface.actions declaredRate
        (rungExplorer.after 3)).rng).1 = none := by
  rw [after_eq_byWord]
  decide +kernel

private theorem nodup_length_le :
    ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: rest, ys, nodup, sub => by
    obtain ⟨notMem, restNodup⟩ := List.nodup_cons.mp nodup
    have hx : x ∈ ys := sub x List.mem_cons_self
    have hrest := nodup_length_le rest (ys.erase x) restNodup fun y hy => by
      have hne : y ≠ x := fun h => notMem (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (sub y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hx] at hrest
    have hpos := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

def mergeDedup : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | f + 1, x :: xs, y :: ys =>
    if x < y then x :: mergeDedup f xs (y :: ys)
    else if y < x then y :: mergeDedup f (x :: xs) ys
    else x :: mergeDedup f xs ys

def sortDedupFuel : Nat → List Nat → List Nat
  | 0, xs => xs
  | _, [] => []
  | _, [x] => [x]
  | n + 1, xs =>
    let half := xs.length / 2
    let a := sortDedupFuel n (xs.take half)
    let b := sortDedupFuel n (xs.drop half)
    mergeDedup (a.length + b.length) a b

def strictlyIncreasing : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => decide (x < y) && strictlyIncreasing (y :: rest)

def interCount : Nat → List Nat → List Nat → Nat
  | 0, _, _ => 0
  | _, [], _ => 0
  | _, _, [] => 0
  | f + 1, x :: xs, y :: ys =>
    if x < y then interCount f xs (y :: ys)
    else if y < x then interCount f (x :: xs) ys
    else 1 + interCount f xs ys

theorem mem_mergeDedup : ∀ (f : Nat) (xs ys : List Nat) (z : Nat),
    z ∈ mergeDedup f xs ys ↔ z ∈ xs ∨ z ∈ ys
  | 0, xs, ys, z => List.mem_append
  | _ + 1, [], ys, z => by simp [mergeDedup]
  | _ + 1, x :: xs, [], z => by simp [mergeDedup]
  | f + 1, x :: xs, y :: ys, z => by
    unfold mergeDedup
    split
    · simp only [List.mem_cons, mem_mergeDedup f xs (y :: ys) z]
      tauto
    · split
      · simp only [List.mem_cons, mem_mergeDedup f (x :: xs) ys z]
        tauto
      · rename_i h1 h2
        have hEq : x = y := by omega
        subst hEq
        simp only [List.mem_cons, mem_mergeDedup f xs ys z]
        tauto

theorem mem_sortDedupFuel : ∀ (n : Nat) (xs : List Nat) (z : Nat),
    z ∈ sortDedupFuel n xs ↔ z ∈ xs
  | 0, xs, z => Iff.rfl
  | _ + 1, [], z => Iff.rfl
  | _ + 1, [x], z => Iff.rfl
  | n + 1, a :: b :: rest, z => by
    change z ∈ mergeDedup _ (sortDedupFuel n ((a :: b :: rest).take _))
      (sortDedupFuel n ((a :: b :: rest).drop _)) ↔ _
    rw [mem_mergeDedup, mem_sortDedupFuel n, mem_sortDedupFuel n, ← List.mem_append,
      List.take_append_drop]

private theorem strictlyIncreasing_tail {x : Nat} {xs : List Nat}
    (inc : strictlyIncreasing (x :: xs) = true) : strictlyIncreasing xs = true := by
  cases xs with
  | nil => rfl
  | cons y rest =>
    simp only [strictlyIncreasing, Bool.and_eq_true] at inc
    exact inc.2

private theorem strictlyIncreasing_gt : ∀ (x : Nat) (xs : List Nat),
    strictlyIncreasing (x :: xs) = true → ∀ y ∈ xs, x < y
  | _, [], _, _, hy => nomatch hy
  | x, z :: rest, inc, y, hy => by
    simp only [strictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq] at inc
    rcases List.mem_cons.mp hy with rfl | later
    · exact inc.1
    · exact Nat.lt_trans inc.1 (strictlyIncreasing_gt z rest inc.2 y later)

theorem nodup_of_strictlyIncreasing : ∀ (xs : List Nat),
    strictlyIncreasing xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: rest, inc =>
    List.nodup_cons.mpr ⟨fun hx => Nat.lt_irrefl x (strictlyIncreasing_gt x rest inc x hx),
      nodup_of_strictlyIncreasing rest (strictlyIncreasing_tail inc)⟩

theorem interCount_eq : ∀ (f : Nat) (xs ys : List Nat),
    strictlyIncreasing xs = true → strictlyIncreasing ys = true →
      xs.length + ys.length ≤ f →
      interCount f xs ys = (xs.filter fun x => decide (x ∈ ys)).length
  | 0, xs, ys, _, _, hlen => by
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx
    rfl
  | _ + 1, [], ys, _, _, _ => rfl
  | _ + 1, x :: xs, [], _, _, _ => by
    simp [interCount]
  | f + 1, x :: xs, y :: ys, incX, incY, hlen => by
    unfold interCount
    split
    · rename_i hlt
      have hNotMem : x ∉ y :: ys := by
        intro hm
        rcases List.mem_cons.mp hm with rfl | later
        · omega
        · have := strictlyIncreasing_gt y ys incY x later
          omega
      rw [interCount_eq f xs (y :: ys) (strictlyIncreasing_tail incX) incY
        (by simp only [List.length_cons] at hlen ⊢; omega)]
      simp only [List.filter_cons, decide_eq_false hNotMem, Bool.false_eq_true, ↓reduceIte]
    · split
      · rename_i h1 h2
        have hDrop : ((x :: xs).filter fun z => decide (z ∈ y :: ys)) =
            ((x :: xs).filter fun z => decide (z ∈ ys)) := by
          refine List.filter_congr fun z hz => ?_
          have hzx : x ≤ z := by
            rcases List.mem_cons.mp hz with rfl | later
            · exact le_rfl
            · exact Nat.le_of_lt (strictlyIncreasing_gt x xs incX z later)
          have hzy : z ≠ y := by omega
          simp [List.mem_cons, hzy]
        rw [hDrop, interCount_eq f (x :: xs) ys incX (strictlyIncreasing_tail incY)
          (by simp only [List.length_cons] at hlen ⊢; omega)]
      · rename_i h1 h2
        have hEq : x = y := by omega
        subst hEq
        have hDrop : (xs.filter fun z => decide (z ∈ x :: ys)) =
            (xs.filter fun z => decide (z ∈ ys)) := by
          refine List.filter_congr fun z hz => ?_
          have hzx : x < z := strictlyIncreasing_gt x xs incX z hz
          have hne : z ≠ x := by omega
          simp [List.mem_cons, hne]
        rw [interCount_eq f xs ys (strictlyIncreasing_tail incX) (strictlyIncreasing_tail incY)
          (by simp only [List.length_cons] at hlen ⊢; omega)]
        simp only [List.filter_cons, List.mem_cons_self, decide_true, ↓reduceIte,
          List.length_cons, hDrop]
        omega

private theorem mem_choose_of_tiled {profile : FeatureProfile} {config : Features.Config}
    {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}
    (state : Agent Grid.interface profile config criterion dimension planning)
    (percept : Percept Grid.interface) {slot : FeatIdx dimension}
    (held : slot ∈ tiledFeatures dimension config percept.frame.words) :
    slot ∈ (state.choose .learnThenAct percept).features.indices := by
  rw [choose_frame, (state.advanceClock.frame percept.frame).fresh, encode_membership]
  rw [rawEncode_def, rawEncodeWith_def, tiledFeatures_def, Agent.words_def]
  rw [tiledFeatures_def] at held
  obtain ⟨tiling, inRange, mapped⟩ := List.mem_flatMap.mp held
  obtain ⟨word, inWords, same⟩ := List.mem_map.mp mapped
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨tiling, inRange,
    List.mem_map.mpr ⟨word, List.mem_append_left _ inWords, same⟩⟩)

private theorem mem_choose_cases {profile : FeatureProfile} {config : Features.Config}
    {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}
    (state : Agent Grid.interface profile config criterion dimension planning)
    (percept : Percept Grid.interface) {slot : FeatIdx dimension}
    (held : slot ∈ (state.choose .learnThenAct percept).features.indices) :
    slot ∈ tiledFeatures dimension config percept.frame.words ∨
      slot ∈ tiledFeatures dimension config
        (feedbackWords Grid.interface.feedback Grid.interface.layout
          state.control.runtime.references.demonPredictions.words 0) ∨
      slot ∈ imprintFeatures dimension config
        (state.control.runtime.lifecycle.representation.bank.activations
          percept.frame.symbols) := by
  rw [choose_frame, (state.advanceClock.frame percept.frame).fresh, encode_membership] at held
  rw [rawEncode_def, rawEncodeWith_def, tiledFeatures_def, Agent.words_def,
    Agent.advanceClock, Lifecycle.advance_bank] at held
  rcases List.mem_append.mp held with tiled | imprinted
  · obtain ⟨tiling, inRange, mapped⟩ := List.mem_flatMap.mp tiled
    obtain ⟨word, inWords, same⟩ := List.mem_map.mp mapped
    rcases List.mem_append.mp inWords with own | fed
    · exact Or.inl (by
        rw [tiledFeatures_def]
        exact List.mem_flatMap.mpr ⟨tiling, inRange, List.mem_map.mpr ⟨word, own, same⟩⟩)
    · exact Or.inr (Or.inl (by
        rw [tiledFeatures_def]
        exact List.mem_flatMap.mpr ⟨tiling, inRange, List.mem_map.mpr ⟨word, fed, same⟩⟩))
  · exact Or.inr (Or.inr imprinted)

theorem shared_ge_of_words {profile : FeatureProfile} {config : Features.Config}
    {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}
    (first second : Agent Grid.interface profile config criterion dimension planning)
    (p1 p2 : Percept Grid.interface) (words : List SensorWord)
    (w1 : p1.frame.words = words) (w2 : p2.frame.words = words)
    (s : List Nat) (nodup : s.Nodup)
    (sub : ∀ k ∈ s, k ∈ (tiledFeatures dimension config words).map Fin.val) :
    s.length ≤ shared (first.choose .learnThenAct p1).features
      (second.choose .learnThenAct p2).features := by
  unfold shared
  rw [List.countP_eq_length_filter]
  have hMapLen : ((first.choose .learnThenAct p1).features.indices.filter fun slot =>
      decide (slot ∈ (second.choose .learnThenAct p2).features.indices)).length =
      (((first.choose .learnThenAct p1).features.indices.filter fun slot =>
        decide (slot ∈ (second.choose .learnThenAct p2).features.indices)).map Fin.val).length :=
    (List.length_map _).symm
  rw [hMapLen]
  refine nodup_length_le s _ nodup fun k hk => ?_
  obtain ⟨slot, hSlot, rfl⟩ := List.mem_map.mp (sub k hk)
  refine List.mem_map.mpr ⟨slot, List.mem_filter.mpr ⟨?_, decide_eq_true ?_⟩, rfl⟩
  · exact mem_choose_of_tiled first p1 (w1 ▸ hSlot)
  · exact mem_choose_of_tiled second p2 (w2 ▸ hSlot)

theorem shared_le_of_words {profile : FeatureProfile} {config : Features.Config}
    {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}
    (first second : Agent Grid.interface profile config criterion dimension planning)
    (p1 p2 : Percept Grid.interface) (s1 s2 : List Nat)
    (bank : first.control.runtime.lifecycle.representation.bank =
      second.control.runtime.lifecycle.representation.bank)
    (symbols : p1.frame.symbols = p2.frame.symbols)
    (h1 : ∀ k, k ∈ s1 ↔ k ∈ (tiledFeatures dimension config p1.frame.words).map Fin.val)
    (h2 : ∀ k, k ∈ s2 ↔ k ∈ (tiledFeatures dimension config p2.frame.words).map Fin.val) :
    shared (first.choose .learnThenAct p1).features
        (second.choose .learnThenAct p2).features ≤
      (s1.filter fun k => decide (k ∈ s2)).length +
        config.tilings.toNat * Grid.interface.layout.length +
        config.tilings.toNat * Grid.interface.layout.length +
        config.units.count := by
  unfold shared
  rw [List.countP_eq_length_filter]
  let inter := (first.choose .learnThenAct p1).features.indices.filter fun slot =>
    decide (slot ∈ (second.choose .learnThenAct p2).features.indices)
  have hNodup : (inter.map Fin.val).Nodup :=
    ((first.choose .learnThenAct p1).features.nodup.filter _).map Fin.val_injective
  let fb1 := tiledFeatures dimension config
    (feedbackWords Grid.interface.feedback Grid.interface.layout
      first.control.runtime.references.demonPredictions.words 0)
  let fb2 := tiledFeatures dimension config
    (feedbackWords Grid.interface.feedback Grid.interface.layout
      second.control.runtime.references.demonPredictions.words 0)
  let imp := imprintFeatures dimension config
    (first.control.runtime.lifecycle.representation.bank.activations p1.frame.symbols)
  let cover := (s1.filter fun k => decide (k ∈ s2)) ++
    fb1.map Fin.val ++ fb2.map Fin.val ++ imp.map Fin.val
  have hSub : ∀ k ∈ inter.map Fin.val, k ∈ cover := by
    intro k hk
    obtain ⟨slot, hSlot, rfl⟩ := List.mem_map.mp hk
    obtain ⟨in1, in2⟩ := List.mem_filter.mp hSlot
    have in2' := of_decide_eq_true in2
    rcases mem_choose_cases first p1 in1 with w1 | f1 | i1
    · rcases mem_choose_cases second p2 in2' with w2 | f2 | i2
      · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
        exact List.mem_filter.mpr ⟨(h1 slot.val).mpr (List.mem_map.mpr ⟨slot, w1, rfl⟩),
          decide_eq_true ((h2 slot.val).mpr (List.mem_map.mpr ⟨slot, w2, rfl⟩))⟩
      · exact List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨slot, f2, rfl⟩))
      · rw [← bank, ← symbols] at i2
        exact List.mem_append_right _ (List.mem_map.mpr ⟨slot, i2, rfl⟩)
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨slot, f1, rfl⟩)))
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨slot, i1, rfl⟩)
  have hLen := nodup_length_le (inter.map Fin.val) cover hNodup hSub
  rw [List.length_map] at hLen
  have hFb1 : fb1.length ≤ config.tilings.toNat * Grid.interface.layout.length := by
    dsimp only [fb1]
    rw [tiledFeatures_def, tiled_length, List.length_range]
    exact Nat.mul_le_mul_left _
      ((feedbackWords_length _ _ _ _).le.trans (Nat.min_le_left _ _))
  have hFb2 : fb2.length ≤ config.tilings.toNat * Grid.interface.layout.length := by
    dsimp only [fb2]
    rw [tiledFeatures_def, tiled_length, List.length_range]
    exact Nat.mul_le_mul_left _
      ((feedbackWords_length _ _ _ _).le.trans (Nat.min_le_left _ _))
  have hImp : imp.length ≤ config.units.count := by
    dsimp only [imp]
    rw [imprintFeatures_def]
    simpa [List.length_finRange] using List.length_filterMap_le
      (fun unit : Fin config.units.count =>
        if (first.control.runtime.lifecycle.representation.bank.activations
          p1.frame.symbols)[unit.val] then some (unitFeature dimension config unit) else none)
      (List.finRange config.units.count)
  have hCover : cover.length =
      (s1.filter fun k => decide (k ∈ s2)).length + fb1.length + fb2.length + imp.length := by
    dsimp only [cover]
    simp only [List.length_append, List.length_map]
  change inter.length ≤ _
  omega

private theorem loop_bank_early {profile : FeatureProfile} {config : Features.Config}
    {criterion : Criterion} {dimension : Dimension} {planning : PlanningSelection}
    (primitive : profile.usesHierarchy = false)
    (agent : Agent Grid.interface profile config criterion dimension planning)
    (world : Kernel.World Grid.interface) (start : world.State) :
    ∀ time, agent.clock.toNat + time ≤ config.tester.maturity →
      (Kernel.memoryAt world (executedAgent agent) start
        time).control.runtime.lifecycle.representation.bank =
      agent.control.runtime.lifecycle.representation.bank
  | 0, _ => rfl
  | time + 1, young => by
    have prev := loop_bank_early primitive agent world start time (by omega)
    have clk := loop_clock primitive agent world start time
    have step := young_bank primitive (Kernel.memoryAt world (executedAgent agent) start time)
      (Kernel.perceptAt world (executedAgent agent) start time) (by omega)
    rw [loop_step agent world start time]
    exact step.trans prev

def rawTiledVal (words : List SensorWord) : List Nat :=
  (List.range 8).flatMap fun tiling =>
    words.map fun word =>
      ((Rng.hash3 ((1 : UInt64) ^^^ tiling.toUInt64) word.channel word.value).toUInt32 &&&
        (16383 : UInt32)).toNat

private theorem rawTiledVal_eq (planning : PlanningSelection) (words : List SensorWord) :
    (tiledFeatures (rungConstruction planning).dimension (rungConstruction planning).config
      words).map Fin.val = rawTiledVal words := by
  have hTilings : (rungConstruction planning).config.tilings.toNat = 8 := by
    change Acorn.FeatureConstants.defaultTilings.toUInt64.toNat = 8
    decide
  have hSeed : (rungConstruction planning).config.seed = 1 := rfl
  have hMask :
      ((rungConstruction planning).dimension.capacity - 1).toUInt32 = (16383 : UInt32) := by
    change (Acorn.FeatureConstants.defaultWeightSpace - 1).toUInt32 = 16383
    decide
  have hVal : ∀ (dimension : Dimension) (word : UInt64),
      (FeatIdx.fromHash dimension word).val =
        (word.toUInt32 &&& (dimension.capacity - 1).toUInt32).toNat := fun _ _ => rfl
  rw [tiledFeatures_def, rawTiledVal, hTilings, hSeed, List.map_flatMap]
  refine List.flatMap_congr fun tiling _ => ?_
  rw [List.map_map]
  refine List.map_congr_left fun word _ => ?_
  rw [Function.comp_apply, hVal, hMask]

theorem rung_lock_keeps (planning : PlanningSelection) (shown later paid : Percept Grid.interface)
    (silent : shown.reward = .zero) (still : later.reward = .zero) (pays : paid.reward = .one)
    (small : shown.frame.words.length ≤ 174) (smallLater : later.frame.words.length ≤ 174)
    (smallPaid : paid.frame.words.length ≤ 174)
    (symbols : shown.frame.symbols = later.frame.symbols)
    (s1 s2 : List Nat) (inc1 : strictlyIncreasing s1 = true) (inc2 : strictlyIncreasing s2 = true)
    (h1 : ∀ k, k ∈ s1 ↔ k ∈ rawTiledVal shown.frame.words)
    (h2 : ∀ k, k ∈ s2 ↔ k ∈ rawTiledVal later.frame.words)
    (enough1 : (interCount (s1.length + s2.length) s1 s2 + 688) * 100 ≤ 89 * (s1.length - 1))
    (pos1 : 1 ≤ s1.length)
    (enough2 : interCount (s1.length + s2.length) s1 s2 + 688 ≤ s2.length)
    (enoughPaid : 1999 ≤ 10 * s2.length) :
    Kernel.perceptAt (lock (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid)
        (rungAgent planning) Lock.start 2 = paid ∧
      Kernel.actionAt (lock (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid)
        (rungAgent planning) Lock.start 3 = rungExplorer.actionAt 0 ∧
      Kernel.actionAt (lock (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid)
        (rungAgent planning) Lock.start 4 = rungExplorer.actionAt 1 ∧
      rungExplorer.actionAt 1 ≠ rungExplorer.actionAt 0 ∧
      Kernel.perceptAt (lock (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid)
        (rungAgent planning) Lock.start 5 = paid := by
  dsimp only [rungAgent]
  rw [AgentConstruction.initial_agent]
  let init := Agent.initial Grid.interface (rungConstruction planning).profile
    (rungConstruction planning).config .discounted (rungConstruction planning).dimension planning
  let exec := executedAgent init
  let world := lock (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid
  obtain ⟨shows, next, ended, back⟩ :=
    lock_visit (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid exec 0 rfl
  obtain ⟨shows3, next4, -, -⟩ :=
    lock_visit (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid exec 3 back
  have opens : Kernel.actionAt world exec Lock.start 0 = rungExplorer.actionAt 0 :=
    cold_actions (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start 0
      (fun earlier before => absurd before (Nat.not_lt_zero earlier))
  have turns : Kernel.actionAt world exec Lock.start 1 = rungExplorer.actionAt 1 :=
    cold_actions (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start 1
      (fun earlier before => by
        obtain rfl : earlier = 0 := by omega
        exact (congrArg (fun p : Percept Grid.interface => p.reward.isZero) shows).trans
          ((congrArg Binary32.isZero silent).trans (by decide)))
  have third : Kernel.actionAt world exec Lock.start 2 = rungExplorer.actionAt 2 :=
    cold_actions (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl rfl planning world Lock.start 2
      (fun earlier before => by
        obtain rfl | rfl : earlier = 0 ∨ earlier = 1 := by omega
        · exact (congrArg (fun p : Percept Grid.interface => p.reward.isZero) shows).trans
            ((congrArg Binary32.isZero silent).trans (by decide))
        · exact (congrArg (fun p : Percept Grid.interface => p.reward.isZero)
            (show Kernel.perceptAt world exec Lock.start 1 = later from next)).trans
            ((congrArg Binary32.isZero still).trans (by decide)))
  have paidAt : Kernel.perceptAt world exec Lock.start 2 = paid := by
    change world.percept (Kernel.stateAt world exec Lock.start (0 + 1 + 1)) = paid
    rw [ended]
    change world.percept (Lock.done
      (decide (Kernel.actionAt world exec Lock.start 0 = rungExplorer.actionAt 0) &&
        decide (Kernel.actionAt world exec Lock.start 1 = rungExplorer.actionAt 1))) = paid
    rw [opens, turns, decide_eq_true rfl, decide_eq_true rfl]
    rfl
  have apart : rungExplorer.actionAt 0 ≠ rungExplorer.actionAt 1 :=
    rung_early_distinct 0 1 (by omega) (by omega) (by omega)
  have thirdFirst : Kernel.actionAt world exec Lock.start 2 ≠ rungExplorer.actionAt 0 := by
    rw [third]
    exact rung_early_distinct 2 0 (by omega) (by omega) (by omega)
  have thirdSecond : Kernel.actionAt world exec Lock.start 2 ≠ rungExplorer.actionAt 1 := by
    rw [third]
    exact rung_early_distinct 2 1 (by omega) (by omega) (by omega)
  have fits0 : (laidAt init world Lock.start 0).features.indices.length ≤ 1999 := by
    refine small_fits planning _ _ ?_
    rw [shows]; exact small
  have fits1 : (laidAt init world Lock.start 1).features.indices.length ≤ 1999 := by
    refine small_fits planning _ _ ?_
    rw [show (1 : ℕ) = 0 + 1 from rfl, next]; exact smallLater
  have fits2 : (laidAt init world Lock.start 2).features.indices.length ≤ 1999 := by
    refine small_fits planning _ _ ?_
    rw [paidAt]; exact smallPaid
  have fits3 : (laidAt init world Lock.start 3).features.indices.length ≤ 1999 := by
    refine small_fits planning _ _ ?_
    rw [shows3]; exact small
  have fits4 : (laidAt init world Lock.start 4).features.indices.length ≤ 1999 := by
    refine small_fits planning _ _ ?_
    rw [show (4 : ℕ) = 3 + 1 from rfl, next4]; exact smallLater
  have bankEq : ∀ t ≤ 4,
      (Kernel.memoryAt world exec Lock.start t).control.runtime.lifecycle.representation.bank =
      init.control.runtime.lifecycle.representation.bank := fun t ht =>
    loop_bank_early (profile := (rungConstruction planning).profile)
      (config := (rungConstruction planning).config)
      (dimension := (rungConstruction planning).dimension) rfl init world Lock.start t
      (by change 0 + t ≤ 1000; omega)
  have h1' : ∀ k, k ∈ s1 ↔
      k ∈ (tiledFeatures (rungConstruction planning).dimension (rungConstruction planning).config
        shown.frame.words).map Fin.val := fun k => by
    rw [rawTiledVal_eq planning shown.frame.words]
    exact h1 k
  have h2' : ∀ k, k ∈ s2 ↔
      k ∈ (tiledFeatures (rungConstruction planning).dimension (rungConstruction planning).config
        later.frame.words).map Fin.val := fun k => by
    rw [rawTiledVal_eq planning later.frame.words]
    exact h2 k
  have hInter : interCount (s1.length + s2.length) s1 s2 =
      (s1.filter fun k => decide (k ∈ s2)).length :=
    interCount_eq (s1.length + s2.length) s1 s2 inc1 inc2 le_rfl
  have hInterSym : (s2.filter fun k => decide (k ∈ s1)).length =
      (s1.filter fun k => decide (k ∈ s2)).length := by
    have le1 : (s2.filter fun k => decide (k ∈ s1)).length ≤
        (s1.filter fun k => decide (k ∈ s2)).length :=
      nodup_length_le _ _ ((nodup_of_strictlyIncreasing s2 inc2).filter _) fun k hk => by
        obtain ⟨in2, in1⟩ := List.mem_filter.mp hk
        exact List.mem_filter.mpr ⟨of_decide_eq_true in1, decide_eq_true in2⟩
    have le2 : (s1.filter fun k => decide (k ∈ s2)).length ≤
        (s2.filter fun k => decide (k ∈ s1)).length :=
      nodup_length_le _ _ ((nodup_of_strictlyIncreasing s1 inc1).filter _) fun k hk => by
        obtain ⟨in1, in2⟩ := List.mem_filter.mp hk
        exact List.mem_filter.mpr ⟨of_decide_eq_true in2, decide_eq_true in1⟩
    omega
  have hConst : (rungConstruction planning).config.tilings.toNat * Grid.interface.layout.length +
      (rungConstruction planning).config.tilings.toNat * Grid.interface.layout.length +
      (rungConstruction planning).config.units.count = 688 := by
    change Acorn.FeatureConstants.defaultTilings.toUInt64.toNat * Grid.interface.layout.length +
      Acorn.FeatureConstants.defaultTilings.toUInt64.toNat * Grid.interface.layout.length +
      Acorn.FeatureConstants.defaultImprintUnits = 688
    decide
  have hS30 : s1.length ≤ shared (laidAt init world Lock.start 3).features
      (laidAt init world Lock.start 0).features :=
    shared_ge_of_words _ _ _ _ shown.frame.words (congrArg (fun p => p.frame.words) shows3)
      (congrArg (fun p => p.frame.words) shows) s1 (nodup_of_strictlyIncreasing s1 inc1)
      (fun k hk => (h1' k).mp hk)
  have hS31 : shared (laidAt init world Lock.start 3).features
      (laidAt init world Lock.start 1).features ≤
      interCount (s1.length + s2.length) s1 s2 + 688 := by
    have hLe := shared_le_of_words (Kernel.memoryAt world exec Lock.start 3)
      (Kernel.memoryAt world exec Lock.start 1)
      (Kernel.perceptAt world exec Lock.start 3)
      (Kernel.perceptAt world exec Lock.start 1) s1 s2
      ((bankEq 3 (by omega)).trans (bankEq 1 (by omega)).symm)
      (by
        rw [shows3, show Kernel.perceptAt world exec Lock.start 1 = later from next]
        exact symbols)
      (fun k => by rw [shows3]; exact h1' k)
      (fun k => by
        rw [show Kernel.perceptAt world exec Lock.start 1 = later from next]
        exact h2' k)
    change shared (laidAt init world Lock.start 3).features
      (laidAt init world Lock.start 1).features ≤ _ at hLe
    rw [hInter]
    omega
  have hS41 : s2.length ≤ shared (laidAt init world Lock.start 4).features
      (laidAt init world Lock.start 1).features :=
    shared_ge_of_words _ _ _ _ later.frame.words
      (congrArg (fun p => p.frame.words)
        (show Kernel.perceptAt world exec Lock.start 4 = later from next4))
      (congrArg (fun p => p.frame.words)
        (show Kernel.perceptAt world exec Lock.start 1 = later from next))
      s2 (nodup_of_strictlyIncreasing s2 inc2) (fun k hk => (h2' k).mp hk)
  have hS40 : shared (laidAt init world Lock.start 4).features
      (laidAt init world Lock.start 0).features ≤
      interCount (s1.length + s2.length) s1 s2 + 688 := by
    have hLe := shared_le_of_words (Kernel.memoryAt world exec Lock.start 4)
      (Kernel.memoryAt world exec Lock.start 0)
      (Kernel.perceptAt world exec Lock.start 4)
      (Kernel.perceptAt world exec Lock.start 0) s2 s1
      ((bankEq 4 (by omega)).trans (bankEq 0 (by omega)).symm)
      (by
        rw [show Kernel.perceptAt world exec Lock.start 4 = later from next4, shows]
        exact symbols.symm)
      (fun k => by
        rw [show Kernel.perceptAt world exec Lock.start 4 = later from next4]
        exact h2' k)
      (fun k => by rw [shows]; exact h1' k)
    change shared (laidAt init world Lock.start 4).features
      (laidAt init world Lock.start 0).features ≤ _ at hLe
    rw [hInter, ← hInterSym]
    omega
  have hS42 : shared (laidAt init world Lock.start 4).features
      (laidAt init world Lock.start 2).features ≤ 1999 :=
    Nat.le_trans (shared_le _ _) fits4
  dsimp only [world] at hS30 hS31 hS41 hS40 hS42
  have calm3 := rung_calm 3 (by omega) (by omega)
  have hCtrlQuiet : CtrlQuiet .discounted (controlOf init) [] := by
    simp only [init, controlOf, Handcrafted.Agent.initial, TemporalControl.initial,
      Ensemble.initial_def]
    exact ctrlQuiet_initial
  have kept := lock_keeps (profile := (rungConstruction planning).profile)
    (config := (rungConstruction planning).config)
    (dimension := (rungConstruction planning).dimension) rfl rfl rfl
    init Quiet.initial hCtrlQuiet (rungExplorer.actionAt 0) (rungExplorer.actionAt 1)
    shown later paid apart opens turns thirdFirst thirdSecond
    (by change 0 + 4 ≤ 1000; omega) silent still pays fits0 fits1 fits2 fits3 fits4
    (by omega) (by omega) (by omega) (by omega) (by omega) calm3.1 calm3.2 lock_calm4
  exact ⟨paidAt, kept.1, kept.2.1, fun same => apart same.symm, kept.2.2⟩

def exhibitWords1 : List SensorWord :=
  (List.range 125).map fun i => ⟨0x43, i.toUInt64⟩

def exhibitWords2 : List SensorWord :=
  (List.range 125).map fun i => ⟨0x43, (125 + i).toUInt64⟩

def exhibitSorted1 : List Nat :=
  sortDedupFuel 12 (rawTiledVal exhibitWords1)

def exhibitSorted2 : List Nat :=
  sortDedupFuel 12 (rawTiledVal exhibitWords2)

theorem exhibit_counts :
    strictlyIncreasing exhibitSorted1 = true ∧
      strictlyIncreasing exhibitSorted2 = true ∧
      exhibitSorted1.length = 966 ∧
      exhibitSorted2.length = 973 ∧
      interCount (exhibitSorted1.length + exhibitSorted2.length)
        exhibitSorted1 exhibitSorted2 = 43 := by
  decide +kernel

theorem distinct_places_exist :
    ∃ shown later paid : Percept Grid.interface,
      shown.reward = .zero ∧ later.reward = .zero ∧ paid.reward = .one ∧
        shown ≠ later ∧
        shown.frame.words.length ≤ 174 ∧ later.frame.words.length ≤ 174 ∧
        paid.frame.words.length ≤ 174 ∧
        shown.frame.symbols = later.frame.symbols ∧
        (∀ planning : PlanningSelection,
          Kernel.perceptAt
            (lock (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid)
            (rungAgent planning) Lock.start 2 = paid ∧
          Kernel.actionAt
            (lock (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid)
            (rungAgent planning) Lock.start 3 = rungExplorer.actionAt 0 ∧
          Kernel.actionAt
            (lock (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid)
            (rungAgent planning) Lock.start 4 = rungExplorer.actionAt 1 ∧
          rungExplorer.actionAt 1 ≠ rungExplorer.actionAt 0 ∧
          Kernel.perceptAt
            (lock (rungExplorer.actionAt 0) (rungExplorer.actionAt 1) shown later paid)
            (rungAgent planning) Lock.start 5 = paid) := by
  have clear1 : ∀ word ∈ exhibitWords1, Grid.interface.reserved word.channel = false := by
    intro word member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    change Grid.interface.reserved 0x43 = false
    decide
  have clear2 : ∀ word ∈ exhibitWords2, Grid.interface.reserved word.channel = false := by
    intro word member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    change Grid.interface.reserved 0x43 = false
    decide
  have clearPaid : ∀ word ∈ [(⟨0x43, 0⟩ : SensorWord)],
      Grid.interface.reserved word.channel = false := by
    intro word member
    obtain rfl := List.mem_singleton.mp member
    decide
  let base := ((gridWorld witnessConfig (rungConstruction .none).profile.taskMode).percept
    none).frame
  let shown : Percept Grid.interface :=
    ⟨{ base with
        words := exhibitWords1,
        bounded := by simp only [exhibitWords1, List.length_map, List.length_range]; decide,
        clear := clear1 }, .zero⟩
  let later : Percept Grid.interface :=
    ⟨{ base with
        words := exhibitWords2,
        bounded := by simp only [exhibitWords2, List.length_map, List.length_range]; decide,
        clear := clear2 }, .zero⟩
  let paid : Percept Grid.interface :=
    ⟨{ base with words := [⟨0x43, 0⟩], bounded := by decide, clear := clearPaid }, .one⟩
  have hNe : shown ≠ later := by
    intro same
    have hWords : exhibitWords1 = exhibitWords2 :=
      congrArg (fun p : Percept Grid.interface => p.frame.words) same
    have hHead : exhibitWords1.head? = exhibitWords2.head? := congrArg List.head? hWords
    exact absurd hHead (by decide)
  have hLen1 : shown.frame.words.length ≤ 174 := by
    simp [shown, exhibitWords1]
  have hLen2 : later.frame.words.length ≤ 174 := by
    simp [later, exhibitWords2]
  have hLenPaid : paid.frame.words.length ≤ 174 := by
    simp [paid]
  obtain ⟨inc1, inc2, len1, len2, inter⟩ := exhibit_counts
  refine ⟨shown, later, paid, rfl, rfl, rfl, hNe, hLen1, hLen2, hLenPaid, rfl,
    fun planning => rung_lock_keeps planning shown later paid rfl rfl rfl hLen1 hLen2 hLenPaid
      rfl exhibitSorted1 exhibitSorted2 inc1 inc2
      (fun k => mem_sortDedupFuel 12 (rawTiledVal exhibitWords1) k)
      (fun k => mem_sortDedupFuel 12 (rawTiledVal exhibitWords2) k)
      (by rw [inter, len1]; omega) (by rw [len1]; omega) (by rw [inter, len2]; omega)
      (by rw [len2]; omega)⟩

end Rung

end AcornVerif.CurrentNextVisit
