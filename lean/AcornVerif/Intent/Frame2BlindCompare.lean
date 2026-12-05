module

public import AcornVerif.Intent.Frame2BlindReading
public import AcornVerif.Intent.Frame2BlindCases

@[expose] public section

namespace AcornVerif.Intent.Frame2.Compare

open LeanIntent AcornVerif.Intent.Frame2

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem rat_not_lt_of_ge {a b : Rat} (h : b ≤ a) : ¬ a < b :=
  fun hlt => (Rat.not_le.mpr hlt) h

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun hca => (Rat.not_le.mpr h2) (Rat.le_trans hca h1)

private theorem failProb_sum_ge_one {Seed : Type} (d : SeedDist Seed) (P Q : Seed → Prop)
    (h : ∀ s ∈ d.support, P s ∨ Q s) : 1 ≤ d.failProb P + d.failProb Q := by
  have h1 : d.failProb (fun s => P s ∨ Q s) = 1 := by
    rw [d.failProb_congr (fun s hs => ⟨fun _ => trivial, fun _ => h s hs⟩), d.failProb_true]
  rw [← h1]
  have hle' : ∀ xs : List Seed, (∀ x ∈ xs, x ∈ d.support) →
      (xs.map fun s => @ite _ (P s ∨ Q s) (Classical.propDecidable _) (d.weight s) 0).sum ≤
      (xs.map fun s => @ite _ (P s) (Classical.propDecidable _) (d.weight s) 0).sum +
      (xs.map fun s => @ite _ (Q s) (Classical.propDecidable _) (d.weight s) 0).sum := by
    intro xs hxs
    induction xs with
    | nil => simp [Rat.zero_add]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hre : ∀ a b c e : Rat, (a + b) + (c + e) = (a + c) + (b + e) := fun a b c e => by
        rw [Rat.add_assoc, ← Rat.add_assoc b c e, Rat.add_comm b c, Rat.add_assoc c b e, ← Rat.add_assoc]
      rw [hre]
      refine rat_add_le_add ?_ (ih fun y hy => hxs y (.tail _ hy))
      have hw : 0 ≤ d.weight x := d.nonneg x (hxs x (.head _))
      by_cases hp : P x <;> by_cases hq : Q x
      · simp only [hp, hq, or_self, ↓reduceIte]
        have := Rat.add_le_add_left (c := d.weight x).mpr hw
        rwa [Rat.add_zero] at this
      · simp only [hp, hq, or_false, ↓reduceIte, Rat.add_zero]; exact Rat.le_refl
      · simp only [hp, hq, false_or, ↓reduceIte, Rat.zero_add]; exact Rat.le_refl
      · simp only [hp, hq, or_self, ↓reduceIte, Rat.zero_add]; exact Rat.le_refl
  exact hle' d.support fun _ hx => hx

private theorem memoryAt_succ {I : Interface} (W : World I) (A : Agent I) (s₀ : W.State) (t : Nat) :
    memoryAt W A s₀ (t + 1) = (A.act (memoryAt W A s₀ t) (W.percept (stateAt W A s₀ t))).2 := rfl

private theorem actionAt_eq {I : Interface} (W : World I) (A : Agent I) (s₀ : W.State) (t : Nat) :
    actionAt W A s₀ t = (A.act (memoryAt W A s₀ t) (W.percept (stateAt W A s₀ t))).1 := rfl

private theorem memoryAt_eq_driven {I : Interface} (W : World I) (A : Agent I) (s₀ : W.State) (t : Nat) :
    memoryAt W A s₀ t = driven A (fun k => W.percept (stateAt W A s₀ k)) t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [memoryAt_succ, ih]
    rfl

theorem actionAt_eq_response {I : Interface} (W : World I) (A : Agent I) (s₀ : W.State) (t : Nat) :
    actionAt W A s₀ t = response A (fun k => W.percept (stateAt W A s₀ k)) t := by
  rw [actionAt_eq, memoryAt_eq_driven]
  rfl

theorem blind_meets {w : Evaluation} :
    BlindReading.frame2Blind.Meets w ↔
      BlindReading.CutoffHorizonValid w ∧
      BlindReading.RegimeParamsValid w ∧
      BlindReading.CompositionalConstituentsValid w ∧
      BlindReading.OuterClosedLoop w ∧
      BlindReading.CandidateEnvelopeValid w ∧
      BlindReading.CandidateMeetsTask w ∧
      BlindReading.BeatsExternalAgentRivals w ∧
      BlindReading.BeatsDisjointUnionCovers w ∧
      BlindReading.JointNonInterference w := by
  constructor
  · intro hm
    have hd := hm.1
    have hp := hm.2
    exact ⟨hd _ (.head _),
      hd _ (.tail _ (.head _)),
      hd _ (.tail _ (.tail _ (.head _))),
      hp _ (.head _),
      hp _ (.tail _ (.head _)),
      hp _ (.tail _ (.tail _ (.head _))),
      hp _ (.tail _ (.tail _ (.tail _ (.head _)))),
      hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))),
      hp _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨fun d hd => ?_, fun p hp => ?_⟩
    · simp only [BlindReading.frame2Blind, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
    · simp only [BlindReading.frame2Blind, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h4
      · exact h5
      · exact h6
      · exact h7
      · exact h8
      · exact h9

theorem dom_split_fulfilled_zeroCutoff :
    BlindReading.frame2Blind.Fulfilled zeroCutoff ∧ ¬ frame2.Fulfilled zeroCutoff := by
  refine ⟨fun hDom => ?_, fun hFul => zeroCutoff_fails ⟨(fun _ h => nomatch h), hFul (fun _ h => nomatch h)⟩⟩
  have hCut : BlindReading.CutoffHorizonValid zeroCutoff := hDom _ (.head _)
  exact absurd hCut.1 (Nat.lt_irrefl 0)

theorem outerClosedLoop_iff {w : Evaluation} :
    outerClosedLoop.holds w ↔ BlindReading.OuterClosedLoop w := Iff.rfl

theorem codecWithin_implies_polyCodecWithin {I : Interface} {env : ResourceEnvelope} {A : Agent I}
    (h : CodecWithin env A) : BlindReading.PolyCodecWithin env A := by
  obtain ⟨c, h1, h2, h3, h4, _⟩ := h
  exact ⟨c, h1, h2, h3, h4⟩

theorem candidateWithinEnvelope_implies_blind {w : Evaluation}
    (h : candidateWithinEnvelope.holds w) : BlindReading.CandidateEnvelopeValid w := by
  unfold BlindReading.CandidateEnvelopeValid
  unfold candidateWithinEnvelope at h
  dsimp only at h
  cases hr : w.regime with
  | deterministic task =>
    rw [hr] at h
    intro s
    exact ⟨codecWithin_implies_polyCodecWithin (h s).1, (h s).2⟩
  | highProb slice =>
    rw [hr] at h
    intro s
    exact ⟨codecWithin_implies_polyCodecWithin (h s).1, (h s).2⟩
  | pacHighProb pac =>
    rw [hr] at h
    intro δ hPos hLe s
    exact ⟨codecWithin_implies_polyCodecWithin (h δ hPos hLe s).1, (h δ hPos hLe s).2⟩
  | expectedRegret task =>
    rw [hr] at h
    intro s
    exact ⟨codecWithin_implies_polyCodecWithin (h s).1, (h s).2⟩

private theorem evalTrace_fun_eq_traceOf {w : Evaluation} (hLoop : OuterClosedLoop w)
    (i : w.family.Index) (A : Agent w.iface) :
    w.evalTrace i A = traceOf (w.family.world i) A (w.family.start i) :=
  funext fun t => evalTrace_eq_traceOf hLoop i A t

theorem candidateMeetsTask_implies_blind {w : Evaluation}
    (hLoop : OuterClosedLoop w) (h : candidateMeetsTask.holds w) :
    BlindReading.CandidateMeetsTask w := by
  unfold BlindReading.CandidateMeetsTask
  unfold candidateMeetsTask at h
  dsimp only at h
  cases hr : w.regime with
  | deterministic task =>
    rw [hr] at h
    intro s i
    rw [evalTrace_fun_eq_traceOf hLoop]
    exact h s i
  | highProb slice =>
    rw [hr] at h
    intro i
    rw [slice.dist.failProb_congr (fun s _ => by rw [evalTrace_fun_eq_traceOf hLoop])]
    exact h i
  | pacHighProb pac =>
    rw [hr] at h
    intro δ hPos hLe i
    rw [(pac.slice δ hPos hLe).dist.failProb_congr (fun s _ => by rw [evalTrace_fun_eq_traceOf hLoop])]
    exact h δ hPos hLe i
  | expectedRegret task =>
    rw [hr] at h
    intro i hor hMin _
    rw [task.dist.expect_congr (fun s _ => by rw [evalTrace_fun_eq_traceOf hLoop])]
    exact h i hor hMin

theorem jointNonInterference_implies_blind {w : Evaluation}
    (h : jointNonInterference.holds w) : BlindReading.JointNonInterference w := by
  unfold BlindReading.JointNonInterference
  unfold jointNonInterference at h
  dsimp only at h
  cases hr : w.regime with
  | deterministic task => rw [hr] at h; exact h
  | highProb slice => rw [hr] at h; exact h
  | pacHighProb pac => rw [hr] at h; exact h
  | expectedRegret task =>
    rw [hr] at h
    intro π σ i hor hMin _
    exact h π σ i hor hMin

theorem behaviorallyEq_traceOf {I : Interface} (W : World I) {A B : Agent I}
    (h : BlindReading.BehaviorallyEq A B) (s₀ : W.State) :
    traceOf W A s₀ = traceOf W B s₀ := by
  have hst : ∀ t, stateAt W A s₀ t = stateAt W B s₀ t ∧ actionAt W A s₀ t = actionAt W B s₀ t := by
    intro t
    have hpref : ∀ n, ∀ k ≤ n, stateAt W A s₀ k = stateAt W B s₀ k := by
      intro n
      induction n with
      | zero =>
        intro k hk
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0; rfl
      | succ m ih =>
        intro k hk
        by_cases hkm : k ≤ m
        · exact ih k hkm
        · have hks : k = m + 1 := by omega
          subst hks
          have hstM := ih m (Nat.le_refl m)
          have hactM : actionAt W A s₀ m = actionAt W B s₀ m := by
            rw [actionAt_eq_response, actionAt_eq_response]
            have hrespEq : response B (fun j => W.percept (stateAt W A s₀ j)) m =
                response B (fun j => W.percept (stateAt W B s₀ j)) m := by
              have hdrv : ∀ r, r ≤ m →
                  driven B (fun j => W.percept (stateAt W A s₀ j)) r =
                  driven B (fun j => W.percept (stateAt W B s₀ j)) r := by
                intro r hr
                induction r with
                | zero => rfl
                | succ q ihq =>
                  have hq : q ≤ m := Nat.le_of_succ_le hr
                  have hprev := ihq hq
                  show (B.act (driven B (fun j => W.percept (stateAt W A s₀ j)) q)
                      (W.percept (stateAt W A s₀ q))).2 =
                    (B.act (driven B (fun j => W.percept (stateAt W B s₀ j)) q)
                      (W.percept (stateAt W B s₀ q))).2
                  rw [hprev, ih q hq]
              have hdrvM := hdrv m (Nat.le_refl m)
              show (B.act (driven B (fun j => W.percept (stateAt W A s₀ j)) m)
                  (W.percept (stateAt W A s₀ m))).1 =
                (B.act (driven B (fun j => W.percept (stateAt W B s₀ j)) m)
                  (W.percept (stateAt W B s₀ m))).1
              rw [hdrvM, hstM]
            exact (h (fun j => W.percept (stateAt W A s₀ j)) m).trans hrespEq
          show W.step (stateAt W A s₀ m) (actionAt W A s₀ m) =
            W.step (stateAt W B s₀ m) (actionAt W B s₀ m)
          rw [hstM, hactM]
    refine ⟨hpref t t (Nat.le_refl t), ?_⟩
    rw [actionAt_eq_response, actionAt_eq_response]
    have hdrv : ∀ r, r ≤ t →
        driven B (fun j => W.percept (stateAt W A s₀ j)) r =
        driven B (fun j => W.percept (stateAt W B s₀ j)) r := by
      intro r hr
      induction r with
      | zero => rfl
      | succ q ihq =>
        have hq : q ≤ t := Nat.le_of_succ_le hr
        have hprev := ihq hq
        show (B.act (driven B (fun j => W.percept (stateAt W A s₀ j)) q)
            (W.percept (stateAt W A s₀ q))).2 =
          (B.act (driven B (fun j => W.percept (stateAt W B s₀ j)) q)
            (W.percept (stateAt W B s₀ q))).2
        rw [hprev, hpref t q hq]
    have hdrvT := hdrv t (Nat.le_refl t)
    have hrespEq : response B (fun j => W.percept (stateAt W A s₀ j)) t =
        response B (fun j => W.percept (stateAt W B s₀ j)) t := by
      show (B.act (driven B (fun j => W.percept (stateAt W A s₀ j)) t)
          (W.percept (stateAt W A s₀ t))).1 =
        (B.act (driven B (fun j => W.percept (stateAt W B s₀ j)) t)
          (W.percept (stateAt W B s₀ t))).1
      rw [hdrvT, hpref t t (Nat.le_refl t)]
    exact (h (fun j => W.percept (stateAt W A s₀ j)) t).trans hrespEq
  funext t
  exact Prod.ext (hst t).1 (hst t).2

theorem hasDistinctConstituents_implies_twoDistinct {I : Interface} {family : WorldClass I}
    {horizon : Nat} {C : Constituents I}
    (h : HasDistinctConstituents family horizon C) :
    BlindReading.TwoDistinctConstituents C := by
  obtain ⟨c₁, c₂, hne, i, t, _, hDiff⟩ := h
  refine ⟨c₁, c₂, hne, fun hEq => hDiff ?_⟩
  exact congrFun (behaviorallyEq_traceOf (family.world i) hEq (family.start i)) t

theorem compositionalBaselinesDistinct_implies_blind {w : Evaluation}
    (hReg : regimeWellFormed.holds w) (hDist : compositionalBaselinesDistinct.holds w) :
    BlindReading.CompositionalConstituentsValid w := by
  intro hComp
  unfold compositionalBaselinesDistinct at hDist
  unfold regimeWellFormed at hReg
  dsimp only at hDist hReg
  cases hr : w.regime with
  | deterministic task =>
    rw [hr] at hDist
    exact hasDistinctConstituents_implies_twoDistinct (hDist hComp).1
  | highProb slice =>
    rw [hr] at hDist
    exact hasDistinctConstituents_implies_twoDistinct (hDist hComp).1
  | pacHighProb pac =>
    rw [hr] at hDist hReg
    exact hasDistinctConstituents_implies_twoDistinct (hDist hComp pac.maxFailBound hReg.1 Rat.le_refl).1
  | expectedRegret task =>
    rw [hr] at hDist
    exact hasDistinctConstituents_implies_twoDistinct (hDist hComp).1

theorem compositionalNonDecomposable_implies_blind {w : Evaluation}
    (hLoop : OuterClosedLoop w) (hReg : regimeWellFormed.holds w)
    (hNonDecomp : compositionalNonDecomposable.holds w) :
    BlindReading.BeatsDisjointUnionCovers w := by
  intro hComp
  unfold compositionalNonDecomposable at hNonDecomp
  unfold regimeWellFormed at hReg
  dsimp only at hNonDecomp hReg
  cases hr : w.regime with
  | deterministic task =>
    rw [hr] at hNonDecomp
    intro ⟨assign, hA⟩
    exact hNonDecomp hComp ⟨assign, fun i => by rw [← evalTrace_fun_eq_traceOf hLoop]; exact hA i⟩
  | highProb slice =>
    rw [hr] at hNonDecomp hReg
    intro ⟨assign, hA⟩
    refine hNonDecomp hComp fun i =>
      ⟨Unit, diracUnit, fun _ => w.constituents.agent (assign i), fun _ _ => ⟨assign i, rfl⟩, ?_⟩
    have h0 : diracUnit.failProb (fun _ =>
        ¬ slice.Goal i (traceOf (w.family.world i) (w.constituents.agent (assign i)) (w.family.start i))) = 0 := by
      have hg : slice.Goal i (traceOf (w.family.world i) (w.constituents.agent (assign i)) (w.family.start i)) := by
        rw [← evalTrace_fun_eq_traceOf hLoop]; exact hA i
      rw [diracUnit.failProb_congr (fun _ _ => ⟨fun h => h hg, False.elim⟩), diracUnit.failProb_false]
    rw [h0]
    exact Rat.le_of_lt hReg.1
  | pacHighProb pac =>
    rw [hr] at hNonDecomp hReg
    intro δ hPos hLe ⟨assign, hA⟩
    refine hNonDecomp hComp δ hPos hLe fun i =>
      ⟨Unit, diracUnit, fun _ => w.constituents.agent (assign i), fun _ _ => ⟨assign i, rfl⟩, ?_⟩
    have h0 : diracUnit.failProb (fun _ =>
        ¬ (pac.slice δ hPos hLe).Goal i
          (traceOf (w.family.world i) (w.constituents.agent (assign i)) (w.family.start i))) = 0 := by
      have hg : (pac.slice δ hPos hLe).Goal i
          (traceOf (w.family.world i) (w.constituents.agent (assign i)) (w.family.start i)) := by
        rw [← evalTrace_fun_eq_traceOf hLoop]; exact hA i
      rw [diracUnit.failProb_congr (fun _ _ => ⟨fun h => h hg, False.elim⟩), diracUnit.failProb_false]
    rw [h0]
    rw [(hReg.2.2 δ hPos hLe).1]
    exact Rat.le_of_lt hPos
  | expectedRegret task =>
    rw [hr] at hNonDecomp
    intro ⟨assign, hA⟩
    refine hNonDecomp hComp fun i =>
      ⟨Unit, diracUnit, fun _ => w.constituents.agent (assign i), fun _ _ => ⟨assign i, rfl⟩, ?_⟩
    intro hor hMin hMax
    rw [diracUnit.expect_const]
    rw [← evalTrace_fun_eq_traceOf hLoop]
    exact hA i hor hMin hMax

theorem experienceFree_of_structural {I : Interface} {A : Agent I}
    (h : Frame2.ExperienceFree A) : BlindReading.ExperienceFree A := by
  obtain ⟨nextMem, hNext⟩ := h
  intro ps₁ ps₂ t ht
  have hmem : ∀ n, driven A ps₁ n = driven A ps₂ n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      show (A.act (driven A ps₁ k) (ps₁ k)).2 = (A.act (driven A ps₂ k) (ps₂ k)).2
      rw [hNext, hNext, ih]
  show (A.act (driven A ps₁ t) (ps₁ t)).1 = (A.act (driven A ps₂ t) (ps₂ t)).1
  rw [hmem t, ht]

theorem experienceFree_behavioral_witness {I : Interface} {A : Agent I}
    (h : BlindReading.ExperienceFree A) :
    ∃ B : Agent I, Frame2.ExperienceFree B ∧ BlindReading.BehaviorallyEq A B := by
  let B : Agent I := {
    Memory := Nat
    initial := 0
    act := fun t p => (response A (fun _ => p) t, t + 1)
    legal := fun t p => A.legal (driven A (fun _ => p) t) p
  }
  refine ⟨B, ⟨fun t => t + 1, fun _ _ => rfl⟩, fun ps t => ?_⟩
  have hdrv : ∀ n, driven B ps n = n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      show driven B ps k + 1 = k + 1
      rw [ih]
  have hB : response B ps t = response A (fun _ => ps t) t := by
    show (B.act (driven B ps t) (ps t)).1 = response A (fun _ => ps t) t
    rw [hdrv t]
  rw [hB]
  exact h ps (fun _ => ps t) t rfl

theorem reactive_of_structural {I : Interface} {A : Agent I}
    (h : Frame2.Reactive A) : BlindReading.Reactive A := by
  obtain ⟨policy, hPol⟩ := h
  intro ps₁ ps₂ t₁ t₂ ht
  show (A.act (driven A ps₁ t₁) (ps₁ t₁)).1 = (A.act (driven A ps₂ t₂) (ps₂ t₂)).1
  rw [hPol, hPol, ht]

theorem reactive_behavioral_witness {I : Interface} {A : Agent I}
    (h : BlindReading.Reactive A) :
    ∃ B : Agent I, Frame2.Reactive B ∧ BlindReading.BehaviorallyEq A B := by
  let B : Agent I := {
    Memory := Unit
    initial := ()
    act := fun _ p => (response A (fun _ => p) 0, ())
    legal := fun _ p => A.legal A.initial p
  }
  refine ⟨B, ⟨fun p => response A (fun _ => p) 0, fun _ _ => rfl⟩, fun ps t => ?_⟩
  exact h ps (fun _ => ps t) t 0 rfl

theorem rewardSignalOnly_implies_runsAsRewardOnly {I : Interface} {family : WorldClass I}
    {A : Agent I} (h : BlindReading.RewardSignalOnly A) :
    RunsAsRewardOnly family A := by
  refine ⟨A, fun ps₁ ps₂ t hSame => h ps₁ ps₂ t fun k hk => ?_, fun _ _ => rfl⟩
  have hk' := hSame k hk
  exact ⟨hk'.2.1, hk'.1, hk'.2.2⟩

noncomputable def regretMinEqCutoff : Evaluation :=
  { base with regime := .expectedRegret { regretTask with minHorizon := 1 } }

theorem regretMinEqCutoff_mine : frame2.Meets regretMinEqCutoff := by
  obtain ⟨hLoop, _, hReg, hEnv, _, hBeats, hDist, hNonDecomp, hNonFac, _⟩ :=
    frame2_meets.mp regretBase_meets
  refine frame2_meets.mpr ⟨hLoop, ⟨by decide, by decide, by decide⟩,
    ⟨hReg.1, ?_, hReg.2.2⟩, hEnv, ?_, ?_, hDist, ?_, ?_, ?_⟩
  · intro idx h _ tr₁ tr₂ hEq
    change cueRegret idx h tr₁ = cueRegret idx h tr₂
    by_cases h3 : 3 ≤ h
    · have hIff : cueGoal idx tr₁ ↔ cueGoal idx tr₂ :=
        ⟨cueGoal_wellFormed.1 idx tr₁ tr₂ fun t ht => hEq t (Nat.le_trans ht h3),
         cueGoal_wellFormed.1 idx tr₂ tr₁ fun t ht => (hEq t (Nat.le_trans ht h3)).symm⟩
      unfold cueRegret
      by_cases hg : cueGoal idx tr₁
      · have hg2 := hIff.mp hg
        simp [h3, hg, hg2]
      · have hg2 : ¬ cueGoal idx tr₂ := fun h2 => hg (hIff.mpr h2)
        simp [h3, hg, hg2]
    · unfold cueRegret
      simp [h3]
  · intro i h _
    change diracUnit.expect (fun _ =>
      cueRegret i h (traceOf (cueWorld i) cueLearner (cueClass.start i))) ≤ 0
    have h0 : diracUnit.expect (fun _ =>
        cueRegret i h (traceOf (cueWorld i) cueLearner (cueClass.start i))) = 0 := by
      rw [← diracUnit.expect_const 0]
      exact diracUnit.expect_congr fun _ _ => by unfold cueRegret; simp [cueLearner_meets i]
    rw [h0]
    exact Rat.le_refl
  · intro RivalSeed rivalDist rival hMix hMeets
    exact hBeats RivalSeed rivalDist rival hMix fun i h h3 h3' => hMeets i h (Nat.le_trans (by decide) h3) h3'
  · intro hComp hDecomp
    refine hNonDecomp hComp fun i => ?_
    obtain ⟨RivalSeed, rivalDist, cover, hConst, hLe⟩ := hDecomp i
    exact ⟨RivalSeed, rivalDist, cover, hConst, fun h h3 h3' => hLe h (Nat.le_trans (by decide) h3) h3'⟩
  · intro hComp hFac
    obtain ⟨S, d, split, jointRegret, hA, hB⟩ := hFac
    exact hNonFac hComp ⟨S, d, split, jointRegret,
      fun i h tr h3 h3' => hA i h tr (Nat.le_trans (by decide) h3) h3',
      fun i h h3 h3' => hB i h (Nat.le_trans (by decide) h3) h3'⟩
  · intro (π : Bijection Bool) (σ : Bijection Bool) (i : Bool × Bool) h _
    change diracUnit.expect (fun _ =>
      cueRegret i h (jointTrace π σ (cueWorld i) cueLearner (cueClass.start i))) ≤ 0
    have h0 : diracUnit.expect (fun _ =>
        cueRegret i h (jointTrace π σ (cueWorld i) cueLearner (cueClass.start i))) = 0 := by
      rw [← diracUnit.expect_const 0]
      exact diracUnit.expect_congr fun _ _ => by
        unfold cueRegret
        have hM := cueLearner_jointNonInterfering π σ i
        simp only [hM, not_true_eq_false, and_false, ite_false]
    rw [h0]
    exact Rat.le_refl

theorem regretMinEqCutoff_not_theirs : ¬ BlindReading.frame2Blind.Meets regretMinEqCutoff := by
  intro hm
  have hCut := (blind_meets.mp hm).1
  exact Nat.lt_irrefl 1 hCut.2.1

theorem mine_not_theirs : ∃ w, frame2.Meets w ∧ ¬ BlindReading.frame2Blind.Meets w :=
  ⟨regretMinEqCutoff, regretMinEqCutoff_mine, regretMinEqCutoff_not_theirs⟩

private theorem dropPrefix_append_self {α : Type} :
    ∀ (xs ys : List α), BlindReading.dropPrefix xs.length (xs ++ ys) = ys
  | [], _ => rfl
  | _ :: xs, ys => dropPrefix_append_self xs ys

private theorem pushWindow_zero {α : Type} (buf : List α) (x : α) :
    BlindReading.pushWindow 0 buf x = [] := by
  unfold BlindReading.pushWindow
  have h := dropPrefix_append_self (buf ++ [x]) []
  simpa using h

private theorem pushWindow_one {α : Type} (buf : List α) (x : α) :
    BlindReading.pushWindow 1 buf x = [x] := by
  unfold BlindReading.pushWindow
  dsimp only
  have hlen : (buf ++ [x]).length - 1 = buf.length := by simp
  rw [hlen]
  exact dropPrefix_append_self buf [x]

private theorem frozenAgent_act_lt {I : Interface} (B : Agent I) (freezeAt winLen : Nat)
    (readout : B.Memory → List (Percept I) → Percept I → I.Act)
    (readoutLegal : ∀ m buf p, I.legal p.available (readout m buf p))
    (state : (BlindReading.frozenAgent B freezeAt winLen readout readoutLegal).Memory)
    (p : Percept I) (hlt : state.1 < freezeAt) :
    (BlindReading.frozenAgent B freezeAt winLen readout readoutLegal).act state p =
    ((B.act state.2.1 p).1, (state.1 + 1, (B.act state.2.1 p).2, BlindReading.pushWindow winLen state.2.2 p)) := by
  show (let res := BlindReading.frozenStep B freezeAt winLen readout readoutLegal state p; (res.1.1, res.2)) = _
  unfold BlindReading.frozenStep
  dsimp only
  simp only [hlt, ↓reduceIte]

private theorem frozenAgent_act_ge_step {I : Interface} (B : Agent I) (freezeAt winLen : Nat)
    (readout : B.Memory → List (Percept I) → Percept I → I.Act)
    (readoutLegal : ∀ m buf p, I.legal p.available (readout m buf p))
    (state : (BlindReading.frozenAgent B freezeAt winLen readout readoutLegal).Memory)
    (p : Percept I) (hge : freezeAt ≤ state.1) :
    (BlindReading.frozenAgent B freezeAt winLen readout readoutLegal).act state p =
    (readout state.2.1 state.2.2 p, (state.1 + 1, state.2.1, BlindReading.pushWindow winLen state.2.2 p)) := by
  show (let res := BlindReading.frozenStep B freezeAt winLen readout readoutLegal state p; (res.1.1, res.2)) = _
  unfold BlindReading.frozenStep
  dsimp only
  have hnot : ¬ state.1 < freezeAt := Nat.not_lt.mpr hge
  simp only [hnot, ↓reduceIte]

private theorem frozenAgent_cnt {I : Interface} (B : Agent I) (freezeAt winLen : Nat)
    (readout : B.Memory → List (Percept I) → Percept I → I.Act)
    (readoutLegal : ∀ m buf p, I.legal p.available (readout m buf p))
    (W : World I) (s₀ : W.State) (t : Nat) :
    (memoryAt W (BlindReading.frozenAgent B freezeAt winLen readout readoutLegal) s₀ t).1 = t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [memoryAt_succ]
    by_cases h : n < freezeAt
    · rw [frozenAgent_act_lt B freezeAt winLen readout readoutLegal _ _ (by rwa [ih]), ih]
    · rw [frozenAgent_act_ge_step B freezeAt winLen readout readoutLegal _ _ (by rw [ih]; exact Nat.not_lt.mp h), ih]

private theorem frozenAgent_mem_frozen {I : Interface} (B : Agent I) (freezeAt winLen : Nat)
    (readout : B.Memory → List (Percept I) → Percept I → I.Act)
    (readoutLegal : ∀ m buf p, I.legal p.available (readout m buf p))
    (W : World I) (s₀ : W.State) (t : Nat) (ht : freezeAt ≤ t) :
    (memoryAt W (BlindReading.frozenAgent B freezeAt winLen readout readoutLegal) s₀ t).2.1 =
    (memoryAt W (BlindReading.frozenAgent B freezeAt winLen readout readoutLegal) s₀ freezeAt).2.1 := by
  induction t with
  | zero =>
    have hf0 : freezeAt = 0 := Nat.eq_zero_of_le_zero ht
    subst hf0; rfl
  | succ n ih =>
    by_cases hle : freezeAt ≤ n
    · rw [memoryAt_succ]
      have hcnt := frozenAgent_cnt B freezeAt winLen readout readoutLegal W s₀ n
      rw [frozenAgent_act_ge_step B freezeAt winLen readout readoutLegal _ _ (by rwa [hcnt])]
      exact ih hle
    · have heq : freezeAt = n + 1 := by omega
      subst heq; rfl

private theorem frozenAgent_buf_succ {I : Interface} (B : Agent I) (freezeAt winLen : Nat)
    (readout : B.Memory → List (Percept I) → Percept I → I.Act)
    (readoutLegal : ∀ m buf p, I.legal p.available (readout m buf p))
    (W : World I) (s₀ : W.State) (t : Nat) :
    (memoryAt W (BlindReading.frozenAgent B freezeAt winLen readout readoutLegal) s₀ (t + 1)).2.2 =
    BlindReading.pushWindow winLen
      (memoryAt W (BlindReading.frozenAgent B freezeAt winLen readout readoutLegal) s₀ t).2.2
      (W.percept (stateAt W (BlindReading.frozenAgent B freezeAt winLen readout readoutLegal) s₀ t)) := by
  rw [memoryAt_succ]
  by_cases h : (memoryAt W (BlindReading.frozenAgent B freezeAt winLen readout readoutLegal) s₀ t).1 < freezeAt
  · rw [frozenAgent_act_lt B freezeAt winLen readout readoutLegal _ _ h]
  · rw [frozenAgent_act_ge_step B freezeAt winLen readout readoutLegal _ _ (Nat.not_lt.mp h)]

private theorem frozenAgent_act_ge {I : Interface} (B : Agent I) (freezeAt winLen : Nat)
    (readout : B.Memory → List (Percept I) → Percept I → I.Act)
    (readoutLegal : ∀ m buf p, I.legal p.available (readout m buf p))
    (W : World I) (s₀ : W.State) (t : Nat) (ht : freezeAt ≤ t) :
    actionAt W (BlindReading.frozenAgent B freezeAt winLen readout readoutLegal) s₀ t =
    readout (memoryAt W (BlindReading.frozenAgent B freezeAt winLen readout readoutLegal) s₀ t).2.1
      (memoryAt W (BlindReading.frozenAgent B freezeAt winLen readout readoutLegal) s₀ t).2.2
      (W.percept (stateAt W (BlindReading.frozenAgent B freezeAt winLen readout readoutLegal) s₀ t)) := by
  rw [actionAt_eq]
  have hcnt := frozenAgent_cnt B freezeAt winLen readout readoutLegal W s₀ t
  rw [frozenAgent_act_ge_step B freezeAt winLen readout readoutLegal _ _ (by rwa [hcnt])]

private theorem symWorld_stateAt (key : Bool) (A : Agent Cases.echoIface) :
    ∀ t, 1 ≤ t → stateAt (Cases.symWorld key) A (0, false) t = (t, actionAt (Cases.symWorld key) A (0, false) 0) := by
  intro t ht
  induction t with
  | zero => exact absurd ht (by decide)
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ k =>
      have hprev := ih (Nat.succ_le_succ (Nat.zero_le k))
      show (Cases.symWorld key).step (stateAt (Cases.symWorld key) A (0, false) (k + 1)) _ = _
      rw [hprev]
      rfl

private theorem frozenAgent_symWorld_act6_eq (B : Agent Cases.echoIface) (freezeAt winLen : Nat)
    (readout : B.Memory → List (Percept Cases.echoIface) → Percept Cases.echoIface → Cases.echoIface.Act)
    (readoutLegal : ∀ m buf p, Cases.echoIface.legal p.available (readout m buf p))
    (hFLe : freezeAt ≤ 2) (hWLe : winLen ≤ 1) :
    actionAt (Cases.symWorld true) (BlindReading.frozenAgent B freezeAt winLen readout readoutLegal) (0, false) 6 =
    actionAt (Cases.symWorld false) (BlindReading.frozenAgent B freezeAt winLen readout readoutLegal) (0, false) 6 := by
  let F := BlindReading.frozenAgent B freezeAt winLen readout readoutLegal
  have ha0 : actionAt (Cases.symWorld true) F (0, false) 0 = actionAt (Cases.symWorld false) F (0, false) 0 := rfl
  have hst : ∀ t, 1 ≤ t → stateAt (Cases.symWorld true) F (0, false) t = stateAt (Cases.symWorld false) F (0, false) t := by
    intro t ht
    rw [symWorld_stateAt true F t ht, symWorld_stateAt false F t ht, ha0]
  have hp1 : (Cases.symWorld true).percept (stateAt (Cases.symWorld true) F (0, false) 1) =
      (Cases.symWorld false).percept (stateAt (Cases.symWorld false) F (0, false) 1) := by
    rw [hst 1 (by decide)]; rfl
  have hp5 : (Cases.symWorld true).percept (stateAt (Cases.symWorld true) F (0, false) 5) =
      (Cases.symWorld false).percept (stateAt (Cases.symWorld false) F (0, false) 5) := by
    rw [hst 5 (by decide)]; rfl
  have hp6 : (Cases.symWorld true).percept (stateAt (Cases.symWorld true) F (0, false) 6) =
      (Cases.symWorld false).percept (stateAt (Cases.symWorld false) F (0, false) 6) := by
    rw [hst 6 (by decide)]; rfl
  have hF6 : freezeAt ≤ 6 := Nat.le_trans hFLe (by decide)
  have hmemPre : ∀ k, k ≤ freezeAt →
      (memoryAt (Cases.symWorld true) F (0, false) k).2.1 =
      (memoryAt (Cases.symWorld false) F (0, false) k).2.1 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ n ih =>
      have hnLt : n < freezeAt := Nat.lt_of_succ_le hk
      have hnPrev := ih (Nat.le_of_succ_le hk)
      rw [memoryAt_succ, memoryAt_succ]
      have hc1 := frozenAgent_cnt B freezeAt winLen readout readoutLegal (Cases.symWorld true) (0, false) n
      have hc2 := frozenAgent_cnt B freezeAt winLen readout readoutLegal (Cases.symWorld false) (0, false) n
      rw [frozenAgent_act_lt B freezeAt winLen readout readoutLegal _ _ (by rwa [hc1]),
        frozenAgent_act_lt B freezeAt winLen readout readoutLegal _ _ (by rwa [hc2])]
      have hn2 : n = 0 ∨ n = 1 := by omega
      rcases hn2 with rfl | rfl
      · rw [hnPrev]; rfl
      · rw [hnPrev, hp1]
  have hbuf6 : (memoryAt (Cases.symWorld true) F (0, false) 6).2.2 =
      (memoryAt (Cases.symWorld false) F (0, false) 6).2.2 := by
    rw [frozenAgent_buf_succ B freezeAt winLen readout readoutLegal (Cases.symWorld true) (0, false) 5,
      frozenAgent_buf_succ B freezeAt winLen readout readoutLegal (Cases.symWorld false) (0, false) 5]
    have hw : winLen = 0 ∨ winLen = 1 := by omega
    rcases hw with rfl | rfl
    · rw [pushWindow_zero, pushWindow_zero]
    · rw [pushWindow_one, pushWindow_one, hp5]
  have hmem6 : (memoryAt (Cases.symWorld true) F (0, false) 6).2.1 =
      (memoryAt (Cases.symWorld false) F (0, false) 6).2.1 := by
    rw [frozenAgent_mem_frozen B freezeAt winLen readout readoutLegal (Cases.symWorld true) (0, false) 6 hF6,
      frozenAgent_mem_frozen B freezeAt winLen readout readoutLegal (Cases.symWorld false) (0, false) 6 hF6]
    exact hmemPre freezeAt (Nat.le_refl freezeAt)
  rw [frozenAgent_act_ge B freezeAt winLen readout readoutLegal (Cases.symWorld true) (0, false) 6 hF6,
    frozenAgent_act_ge B freezeAt winLen readout readoutLegal (Cases.symWorld false) (0, false) 6 hF6,
    hmem6, hbuf6, hp6]

def case16SliceWithMemBound (mb : Nat) :
    HighProbSlice Cases.echoIface Cases.symClass
      (Cases.trivialConstituents Cases.echoIface (Cases.symCandAgent false)) :=
  { Cases.case16Slice with envelope := { Cases.echoEnvelope with maxMemoryBytes := mb } }

def case16WithMemBound (mb : Nat) : Evaluation :=
  { Cases.case16 with regime := .highProb (case16SliceWithMemBound mb) }

def case16ZeroMemBound : Evaluation := case16WithMemBound 0

theorem case16WithMemBound_theirs (mb : Nat) :
    BlindReading.frame2Blind.Meets (case16WithMemBound mb) := by
  obtain ⟨hLoop, _, _, _, hCand, _, _, _, _, hNI⟩ := frame2_meets.mp Cases.c16
  have hLoopMb : OuterClosedLoop (case16WithMemBound mb) := hLoop
  refine blind_meets.mpr ⟨⟨(by decide : 0 < 2), (by decide : 2 < 7)⟩,
    ⟨(by decide : (0 : Rat) < Cases.oneQuarter), (by decide : Cases.oneQuarter < 1)⟩,
    fun h => Scope.noConfusion h, hLoopMb, ?_, ?_, ?_, fun h => Scope.noConfusion h, hNI⟩
  · intro s
    refine ⟨⟨{ Cases.echoCodec with memoryBoundBytes := 0 },
      Nat.le_refl 1, (by decide : 1 ≤ 4), (by decide : 1 ≤ 4), Nat.zero_le mb⟩,
      fun _ _ => (by decide : 2 ≤ 4)⟩
  · intro (key : Bool)
    show Cases.boolUniformDist.failProb (fun s =>
      ¬ Cases.symGoal key ((case16WithMemBound mb).evalTrace key (Cases.symCandAgent s))) ≤ Cases.oneQuarter
    rw [Cases.boolUniformDist.failProb_congr
      (Q := fun s => ¬ Cases.symGoal key (traceOf (Cases.symWorld key) (Cases.symCandAgent s) (0, false)))
      fun s _ => by rw [evalTrace_fun_eq_traceOf hLoopMb key (Cases.symCandAgent s)]; exact Iff.rfl]
    exact hCand key
  · intro RivalSeed rivalDist rival hR
    refine Classical.byContradiction fun hNo => ?_
    have hAll : ∀ key : Bool,
        rivalDist.failProb (fun s => ¬ Cases.symGoal key (traceOf (Cases.symWorld key) (rival s) (0, false))) ≤
          Cases.oneQuarter := by
      intro key
      have hnot : ¬ Cases.oneQuarter <
          rivalDist.failProb (fun s => ¬ Cases.symGoal key ((case16WithMemBound mb).evalTrace key (rival s))) :=
        fun hlt => hNo ⟨key, hlt⟩
      have hle := Rat.not_lt.mp hnot
      rwa [rivalDist.failProb_congr
        (Q := fun s => ¬ Cases.symGoal key (traceOf (Cases.symWorld key) (rival s) (0, false)))
        fun s _ => by rw [evalTrace_fun_eq_traceOf hLoopMb key (rival s)]; exact Iff.rfl] at hle
    have hsum := failProb_sum_ge_one rivalDist
      (fun s => ¬ Cases.symGoal true (traceOf (Cases.symWorld true) (rival s) (0, false)))
      (fun s => ¬ Cases.symGoal false (traceOf (Cases.symWorld false) (rival s) (0, false)))
      fun s hs => by
        let R : Agent Cases.echoIface := rival s
        have ha0 : actionAt (Cases.symWorld true) R (0, false) 0 =
            actionAt (Cases.symWorld false) R (0, false) 0 := rfl
        have hst : ∀ t, 1 ≤ t →
            stateAt (Cases.symWorld true) R (0, false) t =
            stateAt (Cases.symWorld false) R (0, false) t := by
          intro t ht
          rw [symWorld_stateAt true R t ht, symWorld_stateAt false R t ht, ha0]
        have hsame : actionAt (Cases.symWorld true) R (0, false) 6 =
            actionAt (Cases.symWorld false) R (0, false) 6 →
            ¬ Cases.symGoal true (traceOf (Cases.symWorld true) R (0, false)) ∨
            ¬ Cases.symGoal false (traceOf (Cases.symWorld false) R (0, false)) := by
          intro hEq
          by_cases hT : Cases.symGoal true (traceOf (Cases.symWorld true) R (0, false))
          · right
            intro hF
            unfold Cases.symGoal traceOf at hT hF
            dsimp only at hT hF
            rw [hEq, hst 6 (by decide)] at hT
            have hcontra := hT.symm.trans hF
            cases (stateAt (Cases.symWorld false) R (0, false) 6).2 <;> simp at hcontra
          · exact .inl hT
        have hp6 : (Cases.symWorld true).percept (stateAt (Cases.symWorld true) R (0, false) 6) =
            (Cases.symWorld false).percept (stateAt (Cases.symWorld false) R (0, false) 6) := by
          rw [hst 6 (by decide)]; rfl
        rcases hR s hs with hBase | ⟨hScope, _⟩
        · rcases hBase with hEF | hRe | ⟨_, hRw⟩ | hFr | ⟨_, _, hPS⟩
          · refine hsame ?_
            rw [actionAt_eq_response, actionAt_eq_response]
            exact hEF _ _ 6 hp6
          · refine hsame ?_
            rw [actionAt_eq_response, actionAt_eq_response]
            exact hRe _ _ 6 6 hp6
          · refine hsame ?_
            rw [actionAt_eq_response, actionAt_eq_response]
            have hNonObs : ∀ st : Nat × Bool,
                BlindReading.SameNonObsPercept ((Cases.symWorld true).percept st)
                  ((Cases.symWorld false).percept st) := fun st => by
              dsimp only [BlindReading.SameNonObsPercept, Cases.symWorld]
              by_cases h0 : st.1 = 0
              · simp [h0]
              · by_cases h3 : st.1 = 3
                · simp [h3]
                · by_cases h6 : st.1 = 6
                  · simp [h6]
                  · simp [h0, h3, h6]
            refine hRw _ _ 6 fun k _ => ?_
            cases k with
            | zero => exact ⟨rfl, rfl, rfl⟩
            | succ j =>
              rw [hst (j + 1) (Nat.succ_le_succ (Nat.zero_le j))]
              exact hNonObs _
          · obtain ⟨B, freezeAt, winLen, readout, readoutLegal, _, hFLe, hWLe, hREq⟩ := hFr
            have hREq' : R = BlindReading.frozenAgent B freezeAt winLen readout readoutLegal := hREq
            refine hsame ?_
            rw [hREq']
            exact frozenAgent_symWorld_act6_eq B freezeAt winLen readout readoutLegal hFLe hWLe
          · have hPS' : R = Cases.repeatRefAgent := hPS
            show ¬ Cases.symGoal true (traceOf (Cases.symWorld true) R (0, false)) ∨
              ¬ Cases.symGoal false (traceOf (Cases.symWorld false) R (0, false))
            rw [hPS']
            right
            show ¬ Cases.symGoal false (traceOf (Cases.symWorld false) Cases.repeatRefAgent (0, false))
            intro hF
            have hrun : actionAt (Cases.symWorld false) Cases.repeatRefAgent (0, false) 6 = false := by decide
            have hst6 : (stateAt (Cases.symWorld false) Cases.repeatRefAgent (0, false) 6).2 = false := by decide
            unfold Cases.symGoal traceOf at hF
            dsimp only at hF
            rw [hrun, hst6] at hF
            exact Bool.noConfusion hF
        · exact Scope.noConfusion hScope
    have hleSum : rivalDist.failProb (fun s => ¬ Cases.symGoal true (traceOf (Cases.symWorld true) (rival s) (0, false))) +
        rivalDist.failProb (fun s => ¬ Cases.symGoal false (traceOf (Cases.symWorld false) (rival s) (0, false))) ≤
        Cases.oneQuarter + Cases.oneQuarter :=
      rat_add_le_add (hAll true) (hAll false)
    have hlt : Cases.oneQuarter + Cases.oneQuarter < 1 := by rw [Rat.add_def]; decide
    exact (Rat.not_le.mpr (rat_lt_of_le_of_lt hleSum hlt)) hsum

theorem case16ZeroMemBound_theirs : BlindReading.frame2Blind.Meets case16ZeroMemBound :=
  case16WithMemBound_theirs 0

theorem case16ZeroMemBound_not_mine : ¬ frame2.Meets case16ZeroMemBound := by
  intro hm
  obtain ⟨c, _, _, _, hMem, hLe⟩ := ((frame2_meets.mp hm).2.2.2.1 false).1
  have h0 : c.maxBytes = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans hLe hMem)
  let m1 : (Cases.symCandAgent false).Memory := (⟨0, by decide⟩, ⟨0, by decide⟩, false, false)
  let m2 : (Cases.symCandAgent false).Memory := (⟨0, by decide⟩, ⟨0, by decide⟩, false, true)
  have he1 : c.encode m1 = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (h0 ▸ c.bounded m1))
  have he2 : c.encode m2 = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (h0 ▸ c.bounded m2))
  have hr1 : c.decode [] = some (m1, []) := by
    have := c.roundtrip m1 []
    rwa [he1, List.nil_append] at this
  have hr2 : c.decode [] = some (m2, []) := by
    have := c.roundtrip m2 []
    rwa [he2, List.nil_append] at this
  have hEq : m1 = m2 := congrArg Prod.fst (Option.some.inj (hr1.symm.trans hr2))
  exact Bool.noConfusion (congrArg (fun x => x.2.2.2) hEq)

theorem theirs_not_mine : ∃ w, BlindReading.frame2Blind.Meets w ∧ ¬ frame2.Meets w :=
  ⟨case16ZeroMemBound, case16ZeroMemBound_theirs, case16ZeroMemBound_not_mine⟩

theorem case4_not_theirs : ¬ BlindReading.frame2Blind.Meets Cases.case4 := by
  intro hm
  have hLoop := (blind_meets.mp hm).2.2.2.1
  have hBeats := (blind_meets.mp hm).2.2.2.2.2.2.1 Cases.oneHalf (by decide) Rat.le_refl
  obtain ⟨i, hlt⟩ := hBeats Bool Cases.boolUniformDist Cases.constEchoAgent fun b _ =>
    .inl (.inr (.inl (reactive_of_structural
      ⟨fun p => ((Cases.constEchoAgent b).act () p).1, fun m _ => by cases m; rfl⟩)))
  let idx : Bool × Bool := i
  have hconst : ∀ b : Bool, actionAt (Cases.echoWorld idx.1 idx.2) (Cases.constEchoAgent b) 0 6 = b := fun b => by
    have hst : ∀ t, stateAt (Cases.echoWorld idx.1 idx.2) (Cases.constEchoAgent b) 0 t = t := by
      intro t; induction t with | zero => rfl | succ n ih => exact congrArg (· + 1) ih
    rw [actionAt_eq, hst 6]; rfl
  have hle : Cases.boolUniformDist.failProb (fun b =>
      ¬ Cases.echoGoal idx (Cases.case4.evalTrace idx (Cases.constEchoAgent b))) ≤ Cases.oneHalf := by
    rw [Cases.boolUniformDist.failProb_congr
      (Q := fun b => ¬ Cases.echoGoal idx (traceOf (Cases.echoWorld idx.1 idx.2) (Cases.constEchoAgent b) 0))
      fun b _ => by rw [evalTrace_fun_eq_traceOf hLoop idx (Cases.constEchoAgent b)]; exact Iff.rfl]
    unfold SeedDist.failProb Cases.boolUniformDist
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero]
    change (@ite _ (¬ (actionAt (Cases.echoWorld idx.1 idx.2) (Cases.constEchoAgent false) 0 6 = Cases.echoTarget idx))
        (Classical.propDecidable _) Cases.oneHalf 0) +
      (@ite _ (¬ (actionAt (Cases.echoWorld idx.1 idx.2) (Cases.constEchoAgent true) 0 6 = Cases.echoTarget idx))
        (Classical.propDecidable _) Cases.oneHalf 0) ≤ Cases.oneHalf
    rw [hconst false, hconst true]
    cases Cases.echoTarget idx
    · simp only [not_true_eq_false, ↓reduceIte, Bool.true_eq_false, not_false_eq_true, Rat.zero_add]
      exact Rat.le_refl
    · simp only [Bool.false_eq_true, not_false_eq_true, ↓reduceIte, not_true_eq_false, Rat.add_zero]
      exact Rat.le_refl
  exact rat_not_lt_of_ge hle hlt

theorem case4_refused_by_both :
    ¬ frame2.Meets Cases.case4 ∧ ¬ BlindReading.frame2Blind.Meets Cases.case4 :=
  ⟨Cases.c4, case4_not_theirs⟩

theorem case15_not_theirs : ¬ BlindReading.frame2Blind.Meets Cases.case15 := by
  intro hm
  have hLoop := (blind_meets.mp hm).2.2.2.1
  have hBeats := (blind_meets.mp hm).2.2.2.2.2.2.1
  obtain ⟨kRaw, hor, hlo, hhi, hlt⟩ := hBeats Bool Cases.boolUniformDist (fun _ => Cases.alwaysHedge15)
    fun _ _ => .inl (.inr (.inl (reactive_of_structural
      ⟨fun p => (Cases.alwaysHedge15.act () p).1, fun m _ => by cases m; rfl⟩)))
  let key : Bool := kRaw
  have h7 : hor = 7 := Nat.le_antisymm hhi hlo
  subst h7
  have hact : actionAt (Cases.case15World key) Cases.alwaysHedge15 0 6 = ⟨1, by decide⟩ := by
    cases key <;> decide
  have hr : Cases.case15Regret key 7 (traceOf (Cases.case15World key) Cases.alwaysHedge15 0) = Cases.oneQuarter := by
    unfold Cases.case15Regret traceOf
    dsimp only
    rw [hact]
    simp
  have hle : Cases.boolUniformDist.expect (fun _ =>
      Cases.case15Regret key 7 (Cases.case15.evalTrace key Cases.alwaysHedge15)) ≤ Cases.oneHalf := by
    rw [Cases.boolUniformDist.expect_congr (g := fun _ => Cases.oneQuarter)
      fun _ _ => by rw [evalTrace_fun_eq_traceOf hLoop key Cases.alwaysHedge15]; exact hr]
    rw [Cases.boolUniformDist.expect_const]
    decide
  exact rat_not_lt_of_ge hle hlt

theorem case15_refused_by_both :
    ¬ frame2.Meets Cases.case15 ∧ ¬ BlindReading.frame2Blind.Meets Cases.case15 :=
  ⟨Cases.c15, case15_not_theirs⟩

theorem case16_theirs : BlindReading.frame2Blind.Meets Cases.case16 :=
  case16WithMemBound_theirs 1

theorem case16_admitted_by_both :
    frame2.Meets Cases.case16 ∧ BlindReading.frame2Blind.Meets Cases.case16 :=
  ⟨Cases.c16, case16_theirs⟩

theorem blindRouterAgent_finite_exists_uncoupledRouter {I : Interface} (C : Constituents I)
    (mode : BlindReading.RouterMode) (route : Nat → Percept I → C.Id)
    {k : Nat} (member : Fin k → C.Id)
    (hInj : ∀ j₁ j₂ : Fin k, member j₁ = member j₂ → j₁ = j₂)
    (hCov : ∀ (t : Nat) (p : Percept I), ∃ j : Fin k, member j = route t p) :
    ∃ R : Agent I,
      IsUncoupledRouter C R ∧
      BlindReading.BehaviorallyEq (BlindReading.routerAgent C mode route) R ∧
      (∀ (W : World I) (s₀ : W.State),
        traceOf W (BlindReading.routerAgent C mode route) s₀ = traceOf W R s₀) := by
  let routeIdx : Nat → Percept I → Fin k := fun t p => Classical.choose (hCov t p)
  have hRouteIdx : ∀ t p, member (routeIdx t p) = route t p :=
    fun t p => Classical.choose_spec (hCov t p)
  let stepGate : Fin k → Nat → Percept I → Bool :=
    match mode with
    | .broadcast => fun _ _ _ => true
    | .selectedOnly => fun j t p => decide (routeIdx t p = j)
  let combine : Nat → Percept I → (Fin k → I.Act) → I.Act :=
    fun t p acts =>
      (BlindReading.chooseLegalAct p (acts (routeIdx t p)) (C.agent (member (routeIdx t p)))).1
  let combineLegal : ∀ t p acts, I.legal p.available (combine t p acts) :=
    fun t p acts =>
      (BlindReading.chooseLegalAct p (acts (routeIdx t p)) (C.agent (member (routeIdx t p)))).2
  let R : Agent I :=
    uncoupledRouterK (fun j => C.agent (member j)) (fun _ => I.Act) (fun _ a => a)
      stepGate combine combineLegal
  have hIsR : IsUncoupledRouter C R :=
    ⟨k, member, fun _ => I.Act, fun _ a => a, stepGate, combine, combineLegal, rfl⟩
  have hBeh : BlindReading.BehaviorallyEq (BlindReading.routerAgent C mode route) R := by
    intro ps t
    let B := BlindReading.routerAgent C mode route
    have hDrv : ∀ n,
        (driven B ps n).1 = n ∧
        (driven R ps n).1 = n ∧
        ∀ j : Fin k, (driven B ps n).2 (member j) = (driven R ps n).2 j := by
      intro n
      induction n with
      | zero => exact ⟨rfl, rfl, fun _ => rfl⟩
      | succ m ih =>
        obtain ⟨hB1, hR1, hM⟩ := ih
        refine ⟨?_, ?_, ?_⟩
        · change (driven B ps m).1 + 1 = m + 1
          rw [hB1]
        · change (driven R ps m).1 + 1 = m + 1
          rw [hR1]
        · intro j
          cases mode with
          | broadcast =>
            change ((C.agent (member j)).act ((driven B ps m).2 (member j)) (ps m)).2 =
              ((C.agent (member j)).act ((driven R ps m).2 j) (ps m)).2
            rw [hM j]
          | selectedOnly =>
            change (@ite _ (member j = route (driven B ps m).1 (ps m)) (Classical.propDecidable _)
                ((C.agent (member j)).act ((driven B ps m).2 (member j)) (ps m)).2
                ((driven B ps m).2 (member j))) =
              (if decide (routeIdx (driven R ps m).1 (ps m) = j) = true then
                ((C.agent (member j)).act ((driven R ps m).2 j) (ps m)).2
              else (driven R ps m).2 j)
            rw [hB1, hR1, hM j, ← hRouteIdx m (ps m)]
            by_cases hEq : routeIdx m (ps m) = j
            · have hMemEq : member j = member (routeIdx m (ps m)) := congrArg member hEq.symm
              simp [hEq, hMemEq]
            · have hMemNe : member j ≠ member (routeIdx m (ps m)) :=
                fun h => hEq (hInj _ _ h).symm
              simp [hEq, hMemNe]
    obtain ⟨hB1, hR1, hM⟩ := hDrv t
    change ((C.agent (route (driven B ps t).1 (ps t))).act
        ((driven B ps t).2 (route (driven B ps t).1 (ps t))) (ps t)).1 =
      (BlindReading.chooseLegalAct (ps t)
        (((C.agent (member (routeIdx (driven R ps t).1 (ps t)))).act
          ((driven R ps t).2 (routeIdx (driven R ps t).1 (ps t))) (ps t)).1)
        (C.agent (member (routeIdx (driven R ps t).1 (ps t))))).1
    rw [hB1, hR1]
    have hLeg : I.legal (ps t).available
        (((C.agent (member (routeIdx t (ps t)))).act
          ((driven R ps t).2 (routeIdx t (ps t))) (ps t)).1) :=
      (C.agent (member (routeIdx t (ps t)))).legal _ _
    have hChoose :
        (BlindReading.chooseLegalAct (ps t)
          (((C.agent (member (routeIdx t (ps t)))).act
            ((driven R ps t).2 (routeIdx t (ps t))) (ps t)).1)
          (C.agent (member (routeIdx t (ps t))))).1 =
        (((C.agent (member (routeIdx t (ps t)))).act
          ((driven R ps t).2 (routeIdx t (ps t))) (ps t)).1) := by
      unfold BlindReading.chooseLegalAct
      simp [hLeg]
    rw [hChoose]
    have hIdxEq : route t (ps t) = member (routeIdx t (ps t)) := (hRouteIdx t (ps t)).symm
    have hStep : ∀ (c : C.Id) (hc : c = member (routeIdx t (ps t))),
        ((C.agent c).act ((driven B ps t).2 c) (ps t)).1 =
        ((C.agent (member (routeIdx t (ps t)))).act ((driven R ps t).2 (routeIdx t (ps t))) (ps t)).1 := by
      intro c hc
      subst hc
      rw [hM (routeIdx t (ps t))]
    exact hStep (route t (ps t)) hIdxEq
  exact ⟨R, hIsR, hBeh, fun W s₀ => behaviorallyEq_traceOf W hBeh s₀⟩

end AcornVerif.Intent.Frame2.Compare
