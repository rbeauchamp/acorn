module

public import AcornVerif.Intent.Frame2

@[expose] public section

namespace AcornVerif.Intent.Frame2

open LeanIntent

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem rat_not_lt_of_ge {a b : Rat} (h : b ≤ a) : ¬ a < b :=
  fun hlt => (Rat.not_le.mpr hlt) h

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  Rat.not_le.mp fun hca => (Rat.not_le.mpr h1) (Rat.le_trans h2 hca)

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  Rat.not_le.mp fun hca => (Rat.not_le.mpr h2) (Rat.le_trans hca h1)

private theorem list_sum_congr {α : Type} {f g : α → Rat} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → (xs.map f).sum = (xs.map g).sum
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    rw [h x (.head _), list_sum_congr (fun y hy => h y (.tail _ hy))]

private theorem list_sum_mono {α : Type} {f g : α → Rat} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => Rat.le_refl
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    exact rat_add_le_add (h x (.head _)) (list_sum_mono (fun y hy => h y (.tail _ hy)))

private theorem list_sum_add {α : Type} (f g : α → Rat) :
    ∀ xs : List α, (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum
  | [] => by simp [Rat.zero_add]
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, list_sum_add f g xs]
    rw [Rat.add_assoc, Rat.add_assoc, Rat.add_comm (g x) _, Rat.add_assoc]
    rw [Rat.add_comm (xs.map g).sum (g x)]

private theorem list_sum_mul_right {α : Type} (f : α → Rat) (c : Rat) :
    ∀ xs : List α, (xs.map fun x => f x * c).sum = (xs.map f).sum * c
  | [] => by simp [Rat.zero_mul]
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, list_sum_mul_right f c xs, Rat.add_mul]

private theorem list_sum_zero {α : Type} :
    ∀ xs : List α, (xs.map fun _ => (0 : Rat)).sum = 0
  | [] => rfl
  | _ :: xs => by simp only [List.map_cons, List.sum_cons, list_sum_zero xs, Rat.zero_add]

theorem SeedDist.support_nonempty {Seed : Type} (d : SeedDist Seed) :
    ∃ s, s ∈ d.support := by
  cases hs : d.support with
  | nil =>
    have h := d.sumOne
    rw [hs] at h
    simp only [List.map_nil, List.sum_nil] at h
    exact absurd h (by decide)
  | cons a _ => exact ⟨a, .head _⟩

theorem SeedDist.failProb_congr {Seed : Type} (d : SeedDist Seed) {P Q : Seed → Prop}
    (h : ∀ s ∈ d.support, P s ↔ Q s) : d.failProb P = d.failProb Q := by
  unfold SeedDist.failProb
  refine list_sum_congr fun s hs => ?_
  by_cases hp : P s
  · have hq : Q s := (h s hs).mp hp
    simp [hp, hq]
  · have hq : ¬ Q s := fun hq => hp ((h s hs).mpr hq)
    simp [hp, hq]

theorem SeedDist.failProb_mono {Seed : Type} (d : SeedDist Seed) {P Q : Seed → Prop}
    (h : ∀ s ∈ d.support, P s → Q s) : d.failProb P ≤ d.failProb Q := by
  unfold SeedDist.failProb
  refine list_sum_mono fun s hs => ?_
  by_cases hp : P s
  · have hq : Q s := h s hs hp
    simp only [hp, hq, ite_true]
    exact Rat.le_refl
  · by_cases hq : Q s
    · simp only [hp, hq, ite_false, ite_true]
      exact d.nonneg s hs
    · simp only [hp, hq, ite_false]
      exact Rat.le_refl

theorem SeedDist.failProb_false {Seed : Type} (d : SeedDist Seed) :
    d.failProb (fun _ => False) = 0 := by
  unfold SeedDist.failProb
  have h : (d.support.map fun s => @ite _ False (Classical.propDecidable _) (d.weight s) 0).sum =
      (d.support.map fun _ => (0 : Rat)).sum :=
    list_sum_congr fun _ _ => by simp
  rw [h, list_sum_zero]

theorem SeedDist.failProb_true {Seed : Type} (d : SeedDist Seed) :
    d.failProb (fun _ => True) = 1 := by
  unfold SeedDist.failProb
  have h : (d.support.map fun s => @ite _ True (Classical.propDecidable _) (d.weight s) 0).sum =
      (d.support.map d.weight).sum :=
    list_sum_congr fun _ _ => by simp
  rw [h, d.sumOne]

theorem SeedDist.expect_congr {Seed : Type} (d : SeedDist Seed) {f g : Seed → Rat}
    (h : ∀ s ∈ d.support, f s = g s) : d.expect f = d.expect g := by
  unfold SeedDist.expect
  refine list_sum_congr fun s hs => ?_
  rw [h s hs]

theorem SeedDist.expect_mono {Seed : Type} (d : SeedDist Seed) {f g : Seed → Rat}
    (h : ∀ s ∈ d.support, f s ≤ g s) : d.expect f ≤ d.expect g := by
  unfold SeedDist.expect
  exact list_sum_mono fun s hs => Rat.mul_le_mul_of_nonneg_left (h s hs) (d.nonneg s hs)

theorem SeedDist.expect_const {Seed : Type} (d : SeedDist Seed) (c : Rat) :
    d.expect (fun _ => c) = c := by
  unfold SeedDist.expect
  rw [list_sum_mul_right, d.sumOne, Rat.one_mul]

theorem SeedDist.expect_add {Seed : Type} (d : SeedDist Seed) (f g : Seed → Rat) :
    d.expect (fun s => f s + g s) = d.expect f + d.expect g := by
  unfold SeedDist.expect
  have h : (d.support.map fun s => d.weight s * (f s + g s)).sum =
      (d.support.map fun s => d.weight s * f s + d.weight s * g s).sum :=
    list_sum_congr fun s _ => Rat.mul_add (d.weight s) (f s) (g s)
  rw [h, list_sum_add]

theorem SeedDist.failProb_union_three {Seed : Type} (d : SeedDist Seed)
    (P Q R : Seed → Prop) (hCover : ∀ s ∈ d.support, P s ∨ Q s ∨ R s) :
    1 ≤ d.failProb P + d.failProb Q + d.failProb R := by
  unfold SeedDist.failProb
  rw [← d.sumOne, ← list_sum_add, ← list_sum_add]
  refine list_sum_mono fun s hs => ?_
  have hw := d.nonneg s hs
  have hzero_le : ∀ (X : Prop), 0 ≤ @ite _ X (Classical.propDecidable _) (d.weight s) 0 := by
    intro X
    by_cases hX : X
    · simp only [hX, ite_true]; exact hw
    · simp only [hX, ite_false]; exact Rat.le_refl
  rcases hCover s hs with hP | hQ | hR
  · simp only [hP, ite_true]
    have h1 :
        d.weight s ≤ d.weight s + @ite _ (Q s) (Classical.propDecidable _) (d.weight s) 0 := by
      have := Rat.add_le_add_left (c := d.weight s).mpr (hzero_le (Q s))
      rwa [Rat.add_zero] at this
    have h2 : d.weight s + @ite _ (Q s) (Classical.propDecidable _) (d.weight s) 0 ≤
        d.weight s + @ite _ (Q s) (Classical.propDecidable _) (d.weight s) 0 +
          @ite _ (R s) (Classical.propDecidable _) (d.weight s) 0 := by
      have := Rat.add_le_add_left
        (c := d.weight s + @ite _ (Q s) (Classical.propDecidable _) (d.weight s) 0).mpr
        (hzero_le (R s))
      rwa [Rat.add_zero] at this
    exact Rat.le_trans h1 h2
  · simp only [hQ, ite_true]
    have h1 :
        d.weight s ≤ @ite _ (P s) (Classical.propDecidable _) (d.weight s) 0 + d.weight s := by
      have := Rat.add_le_add_right (c := d.weight s).mpr (hzero_le (P s))
      rwa [Rat.zero_add] at this
    have h2 : @ite _ (P s) (Classical.propDecidable _) (d.weight s) 0 + d.weight s ≤
        @ite _ (P s) (Classical.propDecidable _) (d.weight s) 0 + d.weight s +
          @ite _ (R s) (Classical.propDecidable _) (d.weight s) 0 := by
      have := Rat.add_le_add_left
        (c := @ite _ (P s) (Classical.propDecidable _) (d.weight s) 0 + d.weight s).mpr
        (hzero_le (R s))
      rwa [Rat.add_zero] at this
    exact Rat.le_trans h1 h2
  · simp only [hR, ite_true]
    have h1 : 0 ≤ @ite _ (P s) (Classical.propDecidable _) (d.weight s) 0 +
        @ite _ (Q s) (Classical.propDecidable _) (d.weight s) 0 := by
      have := rat_add_le_add (hzero_le (P s)) (hzero_le (Q s))
      rwa [Rat.zero_add] at this
    have h2 := Rat.add_le_add_right (c := d.weight s).mpr h1
    rwa [Rat.zero_add] at h2

theorem evalRun_eq_run {w : Evaluation} (h : OuterClosedLoop w)
    (i : w.family.Index) (A : Agent w.iface) :
    ∀ t, w.evalRun i A t = run (w.family.world i) A (w.family.start i) t
  | 0 => rfl
  | t + 1 => by
    simp only [Evaluation.evalRun, run, evalRun_eq_run h i A t]
    exact h i A _ _

theorem evalTrace_eq_traceOf {w : Evaluation} (h : OuterClosedLoop w)
    (i : w.family.Index) (A : Agent w.iface) (t : Nat) :
    w.evalTrace i A t = traceOf (w.family.world i) A (w.family.start i) t := by
  simp only [Evaluation.evalTrace, traceOf, stateAt, actionAt, memoryAt, evalRun_eq_run h i A t]

def runIsOuterClosedLoop : Consequence Evaluation :=
  ⟨"every agent evaluated by the harness follows the exact outer closed-loop run and trace with no \
    memory overwrite", .entailment, fun w =>
    ∀ (i : w.family.Index) (A : Agent w.iface) (t : Nat),
      w.evalRun i A t = run (w.family.world i) A (w.family.start i) t ∧
      w.evalTrace i A t = traceOf (w.family.world i) A (w.family.start i) t⟩

theorem runIsOuterClosedLoop_holds : runIsOuterClosedLoop.HoldsOf frame2 :=
  fun _ hw i A t =>
    have h := (frame2_meets.mp hw).1
    ⟨evalRun_eq_run h i A t, evalTrace_eq_traceOf h i A t⟩

theorem relabelPercept_id {I : Interface} (p : Percept I) :
    relabelPercept I.idRelabel p = p := by
  cases p
  simp [relabelPercept, I.relabelObsId, I.relabelSignalId]

theorem permutePercept_id {I : Interface} (p : Percept I) :
    permutePercept (Bijection.id I.Act) p = p := by
  cases p
  simp [permutePercept, I.permuteMaskId]

theorem relabelWorld_id {I : Interface} (W : World I) :
    relabelWorld I.idRelabel W = W := by
  cases W
  simp only [relabelWorld]
  congr
  funext s
  exact relabelPercept_id _

theorem permuteWorld_id {I : Interface} (W : World I) :
    permuteWorld (Bijection.id I.Act) W = W := by
  cases W
  simp only [permuteWorld, Bijection.id]
  congr
  funext s
  exact permutePercept_id _

private theorem run_permute_relabel_id {I : Interface} (W : World I) (A : Agent I) (s₀ : W.State) :
    ∀ t, run (permuteWorld (Bijection.id I.Act) (relabelWorld I.idRelabel W)) A s₀ t =
      run W A s₀ t
  | 0 => rfl
  | t + 1 => by
    change closedLoopStep (permuteWorld (Bijection.id I.Act) (relabelWorld I.idRelabel W)) A
      (run (permuteWorld (Bijection.id I.Act) (relabelWorld I.idRelabel W)) A s₀ t).1
      (run (permuteWorld (Bijection.id I.Act) (relabelWorld I.idRelabel W)) A s₀ t).2 =
      closedLoopStep W A (run W A s₀ t).1 (run W A s₀ t).2
    rw [run_permute_relabel_id W A s₀ t]
    simp only [closedLoopStep, permuteWorld, relabelWorld, relabelPercept_id, permutePercept_id]
    rfl

theorem jointTrace_id {I : Interface} (W : World I) (A : Agent I) (s₀ : W.State) :
    jointTrace (Bijection.id I.Act) I.idRelabel W A s₀ = traceOf W A s₀ := by
  funext t
  simp only [jointTrace, traceOf, stateAt, actionAt, memoryAt]
  rw [run_permute_relabel_id]
  simp only [permuteWorld, relabelWorld, relabelPercept_id, permutePercept_id]
  rfl

theorem jointNonInterference_implies_candidateMeetsTask {w : Evaluation}
    (h : jointNonInterference.holds w) : candidateMeetsTask.holds w := by
  cases hr : w.regime with
  | deterministic task =>
    simp only [jointNonInterference, candidateMeetsTask, hr] at h ⊢
    intro s i
    have hi := h (Bijection.id w.iface.Act) w.iface.idRelabel s i
    rwa [jointTrace_id] at hi
  | highProb slice =>
    simp only [jointNonInterference, candidateMeetsTask, hr, HighProbSliceJointNonInterfering,
      HighProbSliceMeets] at h ⊢
    intro i
    have hi := h (Bijection.id w.iface.Act) w.iface.idRelabel i
    have hEq : (fun s => ¬ slice.Goal i (jointTrace (Bijection.id w.iface.Act) w.iface.idRelabel
        (w.family.world i) (slice.candidate.agent s) (w.family.start i))) =
      (fun s => ¬ slice.Goal i (traceOf (w.family.world i) (slice.candidate.agent s)
        (w.family.start i))) := funext fun s => by rw [jointTrace_id]
    rwa [hEq] at hi
  | pacHighProb pac =>
    simp only [jointNonInterference, candidateMeetsTask, hr, HighProbSliceJointNonInterfering,
      HighProbSliceMeets] at h ⊢
    intro δ hPos hLe i
    have hi := h δ hPos hLe (Bijection.id w.iface.Act) w.iface.idRelabel i
    have hEq : (fun s => ¬ (pac.slice δ hPos hLe).Goal i
        (jointTrace (Bijection.id w.iface.Act) w.iface.idRelabel
          (w.family.world i) ((pac.slice δ hPos hLe).candidate.agent s) (w.family.start i))) =
      (fun s => ¬ (pac.slice δ hPos hLe).Goal i
        (traceOf (w.family.world i) ((pac.slice δ hPos hLe).candidate.agent s)
          (w.family.start i))) := funext fun s => by rw [jointTrace_id]
    rwa [hEq] at hi
  | expectedRegret task =>
    simp only [jointNonInterference, candidateMeetsTask, hr] at h ⊢
    intro i hH hMin
    have hi := h (Bijection.id w.iface.Act) w.iface.idRelabel i hH hMin
    have hEq : (fun s => task.regret i hH
        (jointTrace (Bijection.id w.iface.Act) w.iface.idRelabel
          (w.family.world i) (task.candidate.agent s) (w.family.start i))) =
      (fun s => task.regret i hH
        (traceOf (w.family.world i) (task.candidate.agent s) (w.family.start i))) :=
      funext fun s => by rw [jointTrace_id]
    rwa [hEq] at hi

theorem codecWithin_zero_subsingleton {I : Interface} {env : ResourceEnvelope} {A : Agent I}
    (hWithin : CodecWithin env A) (hZero : env.maxBytes = 0) :
    ∀ x y : A.Memory, x = y := by
  obtain ⟨c, hBytes, -⟩ := hWithin
  intro x y
  have hx : (c.encode x).length = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_trans (c.bounded x) (hZero ▸ hBytes))
  have hy : (c.encode y).length = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_trans (c.bounded y) (hZero ▸ hBytes))
  have hEnc : c.encode x = c.encode y := by
    rw [List.eq_nil_of_length_eq_zero hx, List.eq_nil_of_length_eq_zero hy]
  have hRx := c.roundtrip x []
  have hRy := c.roundtrip y []
  rw [hEnc] at hRx
  exact congrArg Prod.fst (Option.some.inj (hRx.symm.trans hRy))

theorem codecWithin_zero_experienceFree {I : Interface} {env : ResourceEnvelope} {A : Agent I}
    (hWithin : CodecWithin env A) (hZero : env.maxBytes = 0) :
    ExperienceFree A ∧ Reactive A := by
  have hSub := codecWithin_zero_subsingleton hWithin hZero
  exact ⟨⟨id, fun _ _ => hSub _ _⟩,
    ⟨fun p => (A.act A.initial p).1, fun m p => by rw [hSub m A.initial]⟩⟩

def initialReactive {I : Interface} (A : Agent I) : Agent I where
  Memory := Unit
  initial := ()
  act _ p := ((A.act A.initial p).1, ())
  legal _ p := A.legal A.initial p

theorem initialReactive_experienceFree {I : Interface} (A : Agent I) :
    ExperienceFree (initialReactive A) :=
  ⟨id, fun _ _ => rfl⟩

noncomputable def clockedReplay {I : Interface} (W : World I) (A : Agent I) (s₀ : W.State) :
    Agent I where
  Memory := Nat
  initial := 0
  act t p :=
    let a := actionAt W A s₀ t
    (@ite _ (I.legal p.available a) (Classical.propDecidable _) a (A.act A.initial p).1, t + 1)
  legal t p := by
    dsimp only
    split
    · assumption
    · exact A.legal A.initial p

theorem clockedReplay_experienceFree {I : Interface} (W : World I) (A : Agent I) (s₀ : W.State) :
    ExperienceFree (clockedReplay W A s₀) :=
  ⟨fun (t : Nat) => t + 1, fun _ _ => rfl⟩

theorem clockedReplay_run {I : Interface} (W : World I) (A : Agent I) (s₀ : W.State) :
    ∀ t, run W (clockedReplay W A s₀) s₀ t = (stateAt W A s₀ t, t)
  | 0 => rfl
  | t + 1 => by
    change closedLoopStep W (clockedReplay W A s₀)
      (run W (clockedReplay W A s₀) s₀ t).1 (run W (clockedReplay W A s₀) s₀ t).2 = _
    rw [clockedReplay_run W A s₀ t]
    dsimp only [closedLoopStep, clockedReplay]
    have hLeg : I.legal (W.percept (stateAt W A s₀ t)).available (actionAt W A s₀ t) :=
      A.legal (memoryAt W A s₀ t) (W.percept (stateAt W A s₀ t))
    simp only [hLeg, ite_true]
    rfl

theorem clockedReplay_traceOf {I : Interface} (W : World I) (A : Agent I) (s₀ : W.State) :
    traceOf W (clockedReplay W A s₀) s₀ = traceOf W A s₀ := by
  funext t
  change ((run W (clockedReplay W A s₀) s₀ t).1,
    ((clockedReplay W A s₀).act (run W (clockedReplay W A s₀) s₀ t).2
      (W.percept (run W (clockedReplay W A s₀) s₀ t).1)).1) = _
  rw [clockedReplay_run W A s₀ t]
  dsimp only [clockedReplay]
  have hLeg : I.legal (W.percept (stateAt W A s₀ t)).available (actionAt W A s₀ t) :=
    A.legal (memoryAt W A s₀ t) (W.percept (stateAt W A s₀ t))
  simp only [hLeg, ite_true]
  rfl

theorem meets_nonempty_index {w : Evaluation} (hw : frame2.Meets w) :
    Nonempty w.family.Index := by
  obtain ⟨_, _, hReg, _, _, hBeats, _⟩ := frame2_meets.mp hw
  cases hr : w.regime with
  | deterministic task =>
    simp only [regimeWellFormed, BeatsExternalRivals, beatsExternalRivals, hr] at hReg hBeats
    obtain ⟨s₀⟩ := hReg.1
    obtain ⟨i, _⟩ := hBeats (initialReactive (task.candidate.agent s₀))
      (Or.inl (initialReactive_experienceFree _))
    exact ⟨i⟩
  | highProb slice =>
    simp only [BeatsExternalRivals, beatsExternalRivals, HighProbSliceBeatsRivals, hr] at hBeats
    obtain ⟨s₀, _⟩ := slice.dist.support_nonempty
    exact Classical.byContradiction fun hEmpty =>
      hBeats slice.Seed slice.dist (fun _ => initialReactive (slice.candidate.agent s₀))
        (fun _ _ => Or.inl (initialReactive_experienceFree _)) fun i => False.elim (hEmpty ⟨i⟩)
  | pacHighProb pac =>
    simp only [regimeWellFormed, BeatsExternalRivals, beatsExternalRivals, HighProbSliceBeatsRivals,
      hr] at hReg hBeats
    have hPos : 0 < pac.maxFailBound := hReg.1
    let slice := pac.slice pac.maxFailBound hPos Rat.le_refl
    obtain ⟨s₀, _⟩ := slice.dist.support_nonempty
    exact Classical.byContradiction fun hEmpty =>
      hBeats pac.maxFailBound hPos Rat.le_refl slice.Seed slice.dist
        (fun _ => initialReactive (slice.candidate.agent s₀))
        (fun _ _ => Or.inl (initialReactive_experienceFree _)) fun i => False.elim (hEmpty ⟨i⟩)
  | expectedRegret task =>
    simp only [BeatsExternalRivals, beatsExternalRivals, hr] at hBeats
    obtain ⟨s₀, _⟩ := task.dist.support_nonempty
    exact Classical.byContradiction fun hEmpty =>
      hBeats task.Seed task.dist
        (fun _ => initialReactive (task.candidate.agent s₀))
        (fun _ _ => Or.inl (initialReactive_experienceFree _)) fun i => False.elim (hEmpty ⟨i⟩)

def worldClassHasAtLeastTwoWorlds : Consequence Evaluation :=
  ⟨"every evaluation meeting the record has at least two distinct worlds in its world class",
    .entailment, fun w => ∃ i₁ i₂ : w.family.Index, i₁ ≠ i₂⟩

theorem worldClassHasAtLeastTwoWorlds_holds : worldClassHasAtLeastTwoWorlds.HoldsOf frame2 := by
  intro w hw
  obtain ⟨i₀⟩ := meets_nonempty_index hw
  refine Classical.byContradiction fun hNoTwo => ?_
  have hUnique : ∀ i : w.family.Index, i = i₀ := fun i =>
    Classical.byContradiction fun hNe => hNoTwo ⟨i, i₀, hNe⟩
  obtain ⟨_, _, hReg, _, hMeets, hBeats, _⟩ := frame2_meets.mp hw
  cases hr : w.regime with
  | deterministic task =>
    simp only [regimeWellFormed, candidateMeetsTask, BeatsExternalRivals, beatsExternalRivals,
      hr] at hReg hMeets hBeats
    obtain ⟨s₀⟩ := hReg.1
    obtain ⟨i, hFail⟩ := hBeats
      (clockedReplay (w.family.world i₀) (task.candidate.agent s₀) (w.family.start i₀))
      (Or.inl (clockedReplay_experienceFree _ _ _))
    have hi : i = i₀ := hUnique i
    subst hi
    rw [clockedReplay_traceOf] at hFail
    exact hFail (hMeets s₀ i)
  | highProb slice =>
    simp only [candidateMeetsTask, BeatsExternalRivals, beatsExternalRivals, HighProbSliceMeets,
      HighProbSliceBeatsRivals, hr] at hMeets hBeats
    refine hBeats slice.Seed slice.dist
      (fun s => clockedReplay (w.family.world i₀) (slice.candidate.agent s) (w.family.start i₀))
      (fun _ _ => Or.inl (clockedReplay_experienceFree _ _ _)) fun i => ?_
    have hi : i = i₀ := hUnique i
    subst hi
    have hEq : (fun s => ¬ slice.Goal i (traceOf (w.family.world i)
        (clockedReplay (w.family.world i) (slice.candidate.agent s) (w.family.start i))
        (w.family.start i))) =
      (fun s => ¬ slice.Goal i (traceOf (w.family.world i) (slice.candidate.agent s)
        (w.family.start i))) := funext fun s => by rw [clockedReplay_traceOf]
    rw [hEq]
    exact hMeets i
  | pacHighProb pac =>
    simp only [regimeWellFormed, candidateMeetsTask, BeatsExternalRivals, beatsExternalRivals,
      HighProbSliceMeets, HighProbSliceBeatsRivals, hr] at hReg hMeets hBeats
    have hPos : 0 < pac.maxFailBound := hReg.1
    let slice := pac.slice pac.maxFailBound hPos Rat.le_refl
    refine hBeats pac.maxFailBound hPos Rat.le_refl slice.Seed slice.dist
      (fun s => clockedReplay (w.family.world i₀) (slice.candidate.agent s) (w.family.start i₀))
      (fun _ _ => Or.inl (clockedReplay_experienceFree _ _ _)) fun i => ?_
    have hi : i = i₀ := hUnique i
    subst hi
    have hEq : (fun s => ¬ slice.Goal i (traceOf (w.family.world i)
        (clockedReplay (w.family.world i) (slice.candidate.agent s) (w.family.start i))
        (w.family.start i))) =
      (fun s => ¬ slice.Goal i (traceOf (w.family.world i) (slice.candidate.agent s)
        (w.family.start i))) := funext fun s => by rw [clockedReplay_traceOf]
    rw [hEq]
    exact hMeets pac.maxFailBound hPos Rat.le_refl i
  | expectedRegret task =>
    simp only [candidateMeetsTask, BeatsExternalRivals, beatsExternalRivals, hr] at hMeets hBeats
    refine hBeats task.Seed task.dist
      (fun s => clockedReplay (w.family.world i₀) (task.candidate.agent s) (w.family.start i₀))
      (fun _ _ => Or.inl (clockedReplay_experienceFree _ _ _)) fun i h hMin _ => ?_
    have hi : i = i₀ := hUnique i
    subst hi
    have hEq : (fun s => task.regret i h (traceOf (w.family.world i)
        (clockedReplay (w.family.world i) (task.candidate.agent s) (w.family.start i))
        (w.family.start i))) =
      (fun s => task.regret i h (traceOf (w.family.world i) (task.candidate.agent s)
        (w.family.start i))) := funext fun s => by rw [clockedReplay_traceOf]
    rw [hEq]
    exact hMeets i h hMin

def envelopeRequiresPositiveBytes : Consequence Evaluation :=
  ⟨"every active regime slice requires a strictly positive codec byte budget", .entailment,
    fun w =>
      match w.regime with
      | .deterministic task => 0 < task.envelope.maxBytes
      | .highProb slice => 0 < slice.envelope.maxBytes
      | .pacHighProb pac =>
        ∀ (δ : Rat) (hPos : 0 < δ) (hLe : δ ≤ pac.maxFailBound),
          0 < (pac.slice δ hPos hLe).envelope.maxBytes
      | .expectedRegret task => 0 < task.envelope.maxBytes⟩

theorem envelopeRequiresPositiveBytes_holds : envelopeRequiresPositiveBytes.HoldsOf frame2 := by
  intro w hw
  obtain ⟨_, _, hReg, hEnv, hMeets, hBeats, _⟩ := frame2_meets.mp hw
  cases hr : w.regime with
  | deterministic task =>
    simp only [envelopeRequiresPositiveBytes, regimeWellFormed, candidateWithinEnvelope,
      candidateMeetsTask, BeatsExternalRivals, beatsExternalRivals, hr] at hReg hEnv hMeets hBeats ⊢
    refine Classical.byContradiction fun hNotPos => ?_
    have hZero : task.envelope.maxBytes = 0 := by omega
    obtain ⟨s₀⟩ := hReg.1
    have hFree := (codecWithin_zero_experienceFree (hEnv s₀).1 hZero).1
    obtain ⟨i, hFail⟩ := hBeats (task.candidate.agent s₀) (Or.inl hFree)
    exact hFail (hMeets s₀ i)
  | highProb slice =>
    simp only [envelopeRequiresPositiveBytes, candidateWithinEnvelope, candidateMeetsTask,
      BeatsExternalRivals, beatsExternalRivals, HighProbSliceMeets, HighProbSliceBeatsRivals,
      hr] at hEnv hMeets hBeats ⊢
    refine Classical.byContradiction fun hNotPos => ?_
    have hZero : slice.envelope.maxBytes = 0 := by omega
    exact hBeats slice.Seed slice.dist slice.candidate.agent
      (fun s _ => Or.inl (codecWithin_zero_experienceFree (hEnv s).1 hZero).1) hMeets
  | pacHighProb pac =>
    simp only [envelopeRequiresPositiveBytes, candidateWithinEnvelope, candidateMeetsTask,
      BeatsExternalRivals, beatsExternalRivals, HighProbSliceMeets, HighProbSliceBeatsRivals,
      hr] at hEnv hMeets hBeats ⊢
    intro δ hPos hLe
    refine Classical.byContradiction fun hNotPos => ?_
    have hZero : (pac.slice δ hPos hLe).envelope.maxBytes = 0 := by omega
    exact hBeats δ hPos hLe (pac.slice δ hPos hLe).Seed (pac.slice δ hPos hLe).dist
      (pac.slice δ hPos hLe).candidate.agent
      (fun s _ => Or.inl (codecWithin_zero_experienceFree (hEnv δ hPos hLe s).1 hZero).1)
      (hMeets δ hPos hLe)
  | expectedRegret task =>
    simp only [envelopeRequiresPositiveBytes, candidateWithinEnvelope, candidateMeetsTask,
      BeatsExternalRivals, beatsExternalRivals, hr] at hEnv hMeets hBeats ⊢
    refine Classical.byContradiction fun hNotPos => ?_
    have hZero : task.envelope.maxBytes = 0 := by omega
    exact hBeats task.Seed task.dist task.candidate.agent
      (fun s _ => Or.inl (codecWithin_zero_experienceFree (hEnv s).1 hZero).1)
      (fun i h hMin _ => hMeets i h hMin)

def candidateNotActiveRival : Consequence Evaluation :=
  ⟨"no candidate that meets the record can belong to any active external rival class or rival \
    mixture", .entailment, fun w =>
    match w.regime with
    | .deterministic task =>
      ∀ s, ¬ IsActiveRival w.scope w.family task.envelope task.cutoff task.freezeWindow
        w.requirePerceiving task.publicSolvers w.constituents task.naiveWiring
          (task.candidate.agent s)
    | .highProb slice =>
      ¬ ∀ s ∈ slice.dist.support,
        IsActiveRival w.scope w.family slice.envelope slice.cutoff slice.freezeWindow
          w.requirePerceiving slice.publicSolvers w.constituents slice.naiveWiring
          (slice.candidate.agent s)
    | .pacHighProb pac =>
      ∀ (δ : Rat) (hPos : 0 < δ) (hLe : δ ≤ pac.maxFailBound),
        let slice := pac.slice δ hPos hLe
        ¬ ∀ s ∈ slice.dist.support,
          IsActiveRival w.scope w.family slice.envelope slice.cutoff slice.freezeWindow
            w.requirePerceiving slice.publicSolvers w.constituents slice.naiveWiring
            (slice.candidate.agent s)
    | .expectedRegret task =>
      ¬ ∀ s ∈ task.dist.support,
        IsActiveRival w.scope w.family task.envelope task.cutoff task.freezeWindow
          w.requirePerceiving task.publicSolvers w.constituents task.naiveWiring
          (task.candidate.agent s)⟩

theorem candidateNotActiveRival_holds : candidateNotActiveRival.HoldsOf frame2 := by
  intro w hw
  obtain ⟨_, _, _, _, hMeets, hBeats, _⟩ := frame2_meets.mp hw
  cases hr : w.regime with
  | deterministic task =>
    simp only [candidateNotActiveRival, candidateMeetsTask, BeatsExternalRivals,
      beatsExternalRivals, hr] at hMeets hBeats ⊢
    intro s hRiv
    obtain ⟨i, hFail⟩ := hBeats (task.candidate.agent s) hRiv
    exact hFail (hMeets s i)
  | highProb slice =>
    simp only [candidateNotActiveRival, candidateMeetsTask, BeatsExternalRivals,
      beatsExternalRivals, HighProbSliceMeets, HighProbSliceBeatsRivals, hr] at hMeets hBeats ⊢
    intro hMix
    exact hBeats slice.Seed slice.dist slice.candidate.agent hMix hMeets
  | pacHighProb pac =>
    simp only [candidateNotActiveRival, candidateMeetsTask, BeatsExternalRivals,
      beatsExternalRivals, HighProbSliceMeets, HighProbSliceBeatsRivals, hr] at hMeets hBeats ⊢
    intro δ hPos hLe hMix
    exact hBeats δ hPos hLe (pac.slice δ hPos hLe).Seed (pac.slice δ hPos hLe).dist
      (pac.slice δ hPos hLe).candidate.agent hMix (hMeets δ hPos hLe)
  | expectedRegret task =>
    simp only [candidateNotActiveRival, candidateMeetsTask, BeatsExternalRivals,
      beatsExternalRivals, hr] at hMeets hBeats ⊢
    intro hMix
    exact hBeats task.Seed task.dist task.candidate.agent hMix (fun i h hMin _ => hMeets i h hMin)

def compositionalRequiresDistinctConstituents : Consequence Evaluation :=
  ⟨"every compositional evaluation supplies at least two distinct constituent identifiers",
    .entailment, fun w =>
      w.scope = .compositional → ∃ c₁ c₂ : w.constituents.Id, c₁ ≠ c₂⟩

theorem compositionalRequiresDistinctConstituents_holds :
    compositionalRequiresDistinctConstituents.HoldsOf frame2 := by
  intro w hw hScope
  obtain ⟨_, _, hReg, _, _, _, hComp, _⟩ := frame2_meets.mp hw
  have hC := hComp hScope
  cases hr : w.regime with
  | deterministic task =>
    simp only [hr] at hC
    obtain ⟨c₁, c₂, hNe, _⟩ := hC.1
    exact ⟨c₁, c₂, hNe⟩
  | highProb slice =>
    simp only [hr] at hC
    obtain ⟨c₁, c₂, hNe, _⟩ := hC.1
    exact ⟨c₁, c₂, hNe⟩
  | pacHighProb pac =>
    simp only [regimeWellFormed, hr] at hReg hC
    obtain ⟨c₁, c₂, hNe, _⟩ := (hC pac.maxFailBound hReg.1 Rat.le_refl).1
    exact ⟨c₁, c₂, hNe⟩
  | expectedRegret task =>
    simp only [hr] at hC
    obtain ⟨c₁, c₂, hNe, _⟩ := hC.1
    exact ⟨c₁, c₂, hNe⟩

theorem IsUncoupledRouter.experienceFree {I : Interface} {C : Constituents I} {A : Agent I}
    (hRouter : IsUncoupledRouter C A)
    (hMemInv : ∀ (c : C.Id) (m : (C.agent c).Memory) (p : Percept I),
      ((C.agent c).act m p).2 = m) :
    ExperienceFree A := by
  rcases hRouter with ⟨k, member, ActChan, actProj, stepGate, combine, combineLegal, rfl⟩
  refine ⟨fun st => (st.1 + 1, st.2), fun st p => ?_⟩
  simp only [uncoupledRouterK]
  congr 1
  funext j
  split
  · exact hMemInv (member j) (st.2 j) p
  · rfl

theorem uncoupledRouterK_clocked_experienceFree {I : Interface} {k : Nat}
    (agents : Fin k → Agent I) (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → I.Act → ActChan j)
    (stepGate : Fin k → Nat → Bool)
    (combine : Nat → Percept I → ((j : Fin k) → ActChan j) → I.Act)
    (combineLegal : ∀ step p acts, I.legal p.available (combine step p acts))
    (hAll : ∀ j : Fin k, ExperienceFree (agents j)) :
    ExperienceFree
      (uncoupledRouterK agents ActChan actProj (fun j step _ => stepGate j step)
        combine combineLegal) := by
  let adv : (j : Fin k) → (agents j).Memory → (agents j).Memory :=
    fun j => Classical.choose (hAll j)
  refine ⟨fun st => (st.1 + 1, fun j => if stepGate j st.1 then adv j (st.2 j) else st.2 j),
    fun st p => ?_⟩
  simp only [uncoupledRouterK]
  congr 1
  funext j
  rw [Classical.choose_spec (hAll j) (st.2 j) p]

def ChannelSplit.parallelProduct {I : Interface} {family : WorldClass I} {C : Constituents I}
    {Seed : Type} {inSupport : Seed → Prop}
    (split : ChannelSplit family C Seed inSupport) (s : Seed) : Agent I where
  Memory := (j : Fin split.k) → (split.member j s).Memory
  initial := fun j => (split.member j s).initial
  act m p :=
    (split.combine p.available (fun j => split.actProj j ((split.member j s).act (m j) p).1),
     fun j => ((split.member j s).act (m j) p).2)
  legal _ p := split.combineLegal p.available _

theorem ChannelSplit.parallelProduct_experienceFree {I : Interface} {family : WorldClass I}
    {C : Constituents I} {Seed : Type} {inSupport : Seed → Prop}
    (split : ChannelSplit family C Seed inSupport) (hAll : ∀ c : C.Id, ExperienceFree (C.agent c))
    (s : Seed) (hs : inSupport s) :
    ExperienceFree (split.parallelProduct s) := by
  have hMem : ∀ j, ExperienceFree (split.member j s) := fun j => by
    obtain ⟨c, hc⟩ := split.memberConstituent j s hs
    rw [hc]
    exact hAll c
  let adv : (j : Fin split.k) → (split.member j s).Memory → (split.member j s).Memory :=
    fun j => Classical.choose (hMem j)
  have hAdv : ∀ j m p, ((split.member j s).act m p).2 = adv j m :=
    fun j => Classical.choose_spec (hMem j)
  refine ⟨fun m j => adv j (m j), fun m p => ?_⟩
  funext j
  exact hAdv j (m j) p

private theorem exactReachable_of_constituent {I : Interface} {family : WorldClass I}
    {C : Constituents I} {Seed : Type} {inSupport : Seed → Prop}
    (split : ChannelSplit family C Seed inSupport) (j : Fin split.k) (s : Seed)
    (hs : inSupport s) (i : family.Index) :
    ∀ t, t ≤ split.splitHorizon →
      ExactReachableAct (family.world i) (family.start i) (split.AdmissibleAct i) t
        (stateAt (family.world i) (split.member j s) (family.start i) t)
  | 0, _ => .zero
  | t + 1, ht => by
    have htLt : t < split.splitHorizon := Nat.lt_of_succ_le ht
    have ih := exactReachable_of_constituent split j s hs i t (Nat.le_of_lt htLt)
    exact .succ ih _ ((split.member j s).legal _ _) (split.constituentAdmissible j s hs i t htLt)

theorem ChannelSplit.parallelProduct_valid_and_chanProj {I : Interface} {family : WorldClass I}
    {C : Constituents I} {Seed : Type} {inSupport : Seed → Prop}
    (split : ChannelSplit family C Seed inSupport) (s : Seed) (hs : inSupport s)
    (i : family.Index) :
    ValidTraceWithinAct (family.world i) (family.start i) (split.AdmissibleAct i)
      split.splitHorizon split.includeTerminalAct
      (traceOf (family.world i) (split.parallelProduct s) (family.start i)) ∧
    split.chanProj i (traceOf (family.world i) (split.parallelProduct s) (family.start i)) =
      split.constituentChanProj i s := by
  let W := family.world i
  let s₀ := family.start i
  let P := split.parallelProduct s
  let stP := stateAt W P s₀
  let memP := memoryAt W P s₀
  let actP := actionAt W P s₀
  let stC (j : Fin split.k) := stateAt W (split.member j s) s₀
  let memC (j : Fin split.k) := memoryAt W (split.member j s) s₀
  let actC (j : Fin split.k) := actionAt W (split.member j s) s₀
  have hInv : ∀ t, t ≤ split.splitHorizon →
      ExactReachableAct W s₀ (split.AdmissibleAct i) t (stP t) ∧
      (∀ j, split.stateProj j i (stP t) = split.stateProj j i (stC j t)) ∧
      (t < actSteps split.splitHorizon split.includeTerminalAct →
        ∀ j, split.MemEquiv j s i t (memP t j) (memC j t)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨.zero, fun _ => rfl, fun _ j => split.memEquivInit j s i⟩
    | succ t ih =>
      intro ht
      have htLt : t < split.splitHorizon := Nat.lt_of_succ_le ht
      have htAct : t < actSteps split.splitHorizon split.includeTerminalAct := by
        unfold actSteps
        cases hInc : split.includeTerminalAct
        · simp only [Bool.false_eq_true, ite_false]; omega
        · simp only [ite_true]; omega
      obtain ⟨hReachP, hStateEq, hMemEq⟩ := ih (Nat.le_of_lt htLt)
      have hMemT := hMemEq htAct
      have hActEq : ∀ j,
          split.actProj j ((split.member j s).act (memP t j) (W.percept (stP t))).1 =
            split.actProj j (actC j t) := fun j =>
        (split.channelLocal j s hs i t htAct (memP t j) (memC j t) (stP t) (stC j t)
          hReachP (exactReachable_of_constituent split j s hs i t (Nat.le_of_lt htLt))
          (hMemT j) (hStateEq j)).1
      have hReal := split.jointRealizable s hs i t htAct (stP t) hReachP hStateEq
      have hExActs : ∃ a, I.legal (W.percept (stP t)).available a ∧
          split.AdmissibleAct i t (stP t) a ∧
          ∀ j', split.actProj j' a =
            split.actProj j' ((split.member j' s).act (memP t j') (W.percept (stP t))).1 := by
        obtain ⟨a, haLeg, haAdm, haProj⟩ := hReal
        exact ⟨a, haLeg, haAdm, fun j' => (haProj j').trans (hActEq j').symm⟩
      have hAdmP : split.AdmissibleAct i t (stP t) (actP t) :=
        split.combineAdmissible i t htAct (stP t) hReachP _ hExActs
      have hProjP : ∀ j, split.actProj j (actP t) = split.actProj j (actC j t) := fun j =>
        (split.actProjCombine i t htAct (stP t) hReachP _ hExActs j).trans (hActEq j)
      refine ⟨.succ hReachP (actP t) (P.legal _ _) hAdmP, fun j => ?_, fun htNext j => ?_⟩
      · have hStepP := split.nonInterfering j i t htLt (stP t) hReachP (actP t) (P.legal _ _) hAdmP
        have hReachC := exactReachable_of_constituent split j s hs i t (Nat.le_of_lt htLt)
        have hStepC := split.nonInterfering j i t htLt (stC j t) hReachC (actC j t)
          ((split.member j s).legal _ _) (split.constituentAdmissible j s hs i t htLt)
        change split.stateProj j i (W.step (stP t) (actP t)) =
          split.stateProj j i (W.step (stC j t) (actC j t))
        rw [hStepP, hStepC, hStateEq j, hProjP j]
      · exact (split.channelLocal j s hs i t htAct (memP t j) (memC j t) (stP t) (stC j t)
          hReachP (exactReachable_of_constituent split j s hs i t (Nat.le_of_lt htLt))
          (hMemT j) (hStateEq j)).2 htNext
  have hActStep : ∀ t, t < actSteps split.splitHorizon split.includeTerminalAct →
      split.AdmissibleAct i t (stP t) (actP t) ∧
      ∀ j, split.actProj j (actP t) = split.actProj j (actC j t) := by
    intro t htAct
    have htLe : t ≤ split.splitHorizon := by
      unfold actSteps at htAct
      cases hInc : split.includeTerminalAct
      · simp only [hInc, Bool.false_eq_true, ite_false] at htAct; omega
      · simp only [hInc, ite_true] at htAct; omega
    obtain ⟨hReachP, hStateEq, hMemEq⟩ := hInv t htLe
    have hMemT := hMemEq htAct
    have hActEq : ∀ j,
        split.actProj j ((split.member j s).act (memP t j) (W.percept (stP t))).1 =
          split.actProj j (actC j t) := fun j =>
      (split.channelLocal j s hs i t htAct (memP t j) (memC j t) (stP t) (stC j t)
        hReachP (exactReachable_of_constituent split j s hs i t htLe)
        (hMemT j) (hStateEq j)).1
    have hReal := split.jointRealizable s hs i t htAct (stP t) hReachP hStateEq
    have hExActs : ∃ a, I.legal (W.percept (stP t)).available a ∧
        split.AdmissibleAct i t (stP t) a ∧
        ∀ j', split.actProj j' a =
          split.actProj j' ((split.member j' s).act (memP t j') (W.percept (stP t))).1 := by
      obtain ⟨a, haLeg, haAdm, haProj⟩ := hReal
      exact ⟨a, haLeg, haAdm, fun j' => (haProj j').trans (hActEq j').symm⟩
    exact ⟨split.combineAdmissible i t htAct (stP t) hReachP _ hExActs,
      fun j => (split.actProjCombine i t htAct (stP t) hReachP _ hExActs j).trans (hActEq j)⟩
  refine ⟨⟨rfl, fun t _ => P.legal _ _, fun t ht => (hActStep t ht).1, fun _ _ => rfl⟩, ?_⟩
  funext j
  apply Prod.ext
  · funext t
    exact (hInv t.val (Nat.le_of_lt_succ t.isLt)).2.1 j
  · funext t
    exact (hActStep t.val t.isLt).2 j

theorem DetFactorized.exists_experienceFree_solver {I : Interface} {family : WorldClass I}
    {C : Constituents I} {Goal : (i : family.Index) → (Nat → (family.world i).State × I.Act) → Prop}
    (hFac : DetFactorized family C Goal) (hAll : ∀ c : C.Id, ExperienceFree (C.agent c)) :
    ∃ A : Agent I, ExperienceFree A ∧
      ∀ i, Goal i (traceOf (family.world i) A (family.start i)) := by
  obtain ⟨split, JointGoal, hSound, hJoint⟩ := hFac
  refine ⟨split.parallelProduct (),
    split.parallelProduct_experienceFree hAll () trivial, fun i => ?_⟩
  obtain ⟨hValid, hProj⟩ := split.parallelProduct_valid_and_chanProj () trivial i
  exact hSound i _ hValid (hProj.symm ▸ hJoint i)

theorem HighProbFactorized.exists_experienceFree_mixture {I : Interface} {family : WorldClass I}
    {C : Constituents I} {Goal : (i : family.Index) → (Nat → (family.world i).State × I.Act) → Prop}
    {failBound : Rat} (hFac : HighProbFactorized family C Goal failBound)
    (hAll : ∀ c : C.Id, ExperienceFree (C.agent c)) :
    ∃ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : RivalSeed → Agent I),
      (∀ s ∈ rivalDist.support, ExperienceFree (rival s)) ∧
      ∀ i, rivalDist.failProb (fun s =>
        ¬ Goal i (traceOf (family.world i) (rival s) (family.start i))) ≤ failBound := by
  obtain ⟨RivalSeed, rivalDist, split, JointGoal, hSound, hJoint⟩ := hFac
  refine ⟨RivalSeed, rivalDist, split.parallelProduct,
    fun s hs => split.parallelProduct_experienceFree hAll s hs, fun i => ?_⟩
  refine Rat.le_trans (rivalDist.failProb_mono fun s hs hFail => ?_) (hJoint i)
  intro hJ
  obtain ⟨hValid, hProj⟩ := split.parallelProduct_valid_and_chanProj s hs i
  exact hFail (hSound i _ hValid (hProj.symm ▸ hJ))

theorem RegretFactorized.exists_experienceFree_mixture {I : Interface} {family : WorldClass I}
    {C : Constituents I}
    {regret : (i : family.Index) → (h : Nat) → (Nat → (family.world i).State × I.Act) → Rat}
    {minHorizon maxHorizon : Nat} {bound : Nat → Rat}
    (hFac : RegretFactorized family C regret minHorizon maxHorizon bound)
    (hAll : ∀ c : C.Id, ExperienceFree (C.agent c)) :
    ∃ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : RivalSeed → Agent I),
      (∀ s ∈ rivalDist.support, ExperienceFree (rival s)) ∧
      ∀ i h, minHorizon ≤ h → h ≤ maxHorizon →
        rivalDist.expect (fun s =>
          regret i h (traceOf (family.world i) (rival s) (family.start i))) ≤ bound h := by
  obtain ⟨RivalSeed, rivalDist, split, jointRegret, hSound, hJoint⟩ := hFac
  refine ⟨RivalSeed, rivalDist, split.parallelProduct,
    fun s hs => split.parallelProduct_experienceFree hAll s hs, fun i h hMin hMax => ?_⟩
  refine Rat.le_trans (rivalDist.expect_mono fun s hs => ?_) (hJoint i h hMin hMax)
  obtain ⟨hValid, hProj⟩ := split.parallelProduct_valid_and_chanProj s hs i
  have hLe := hSound i h _ hMin hMax hValid
  rwa [hProj] at hLe

def boolSwap : Bijection Bool where
  toFun b := !b
  invFun b := !b
  leftInv b := by cases b <;> rfl
  rightInv b := by cases b <;> rfl

theorem boolBijection_cases (b : Bijection Bool) :
    (∀ x, b.toFun x = x ∧ b.invFun x = x) ∨
    (∀ x, b.toFun x = !x ∧ b.invFun x = !x) := by
  have hNe : b.toFun false ≠ b.toFun true := fun h => by
    have hInv := congrArg b.invFun h
    rw [b.leftInv, b.leftInv] at hInv
    exact Bool.noConfusion hInv
  cases h0 : b.toFun false with
  | false =>
    cases h1 : b.toFun true with
    | false => exact absurd (h0.trans h1.symm) hNe
    | true =>
      left
      intro x
      cases x
      · have hInv := b.leftInv false
        rw [h0] at hInv
        exact ⟨h0, hInv⟩
      · have hInv := b.leftInv true
        rw [h1] at hInv
        exact ⟨h1, hInv⟩
  | true =>
    cases h1 : b.toFun true with
    | true => exact absurd (h0.trans h1.symm) hNe
    | false =>
      right
      intro x
      cases x
      · have hInv := b.leftInv true
        rw [h1] at hInv
        exact ⟨h0, hInv⟩
      · have hInv := b.leftInv false
        rw [h0] at hInv
        exact ⟨h1, hInv⟩

def boolIface : Interface where
  Obs := Bool
  Mask := Unit
  Act := Bool
  Reward := Bool
  Signal := Unit
  legal _ _ := True
  permuteMask _ _ := ()
  permuteMaskId _ := rfl
  permuteMaskLegal _ _ _ := Iff.rfl
  ObsRelabel := Bijection Bool
  idRelabel := Bijection.id Bool
  invRelabel := Bijection.symm
  relabelObs σ o := σ.toFun o
  relabelSignal _ _ := ()
  relabelObsId _ := rfl
  relabelObsLeft σ o := σ.leftInv o
  relabelObsRight σ o := σ.rightInv o
  relabelSignalId _ := rfl
  relabelSignalLeft _ _ := rfl
  relabelSignalRight _ _ := rfl

def cueWorld (idx : Bool × Bool) : World boolIface where
  State := Fin 4 × Bool
  percept s :=
    match s.1.val with
    | 0 => ⟨false, (), false, ()⟩
    | 1 => ⟨false, (), s.2, ()⟩
    | 2 => ⟨false, (), false, ()⟩
    | _ => ⟨idx.2, (), false, ()⟩
  step s a :=
    let act : Bool := a
    match s.1.val with
    | 0 => (⟨1, by decide⟩, act == idx.1)
    | 1 => (⟨2, by decide⟩, s.2)
    | 2 => (⟨3, by decide⟩, s.2)
    | _ => (⟨3, by decide⟩, s.2)

def cueClass : WorldClass boolIface where
  Index := Bool × Bool
  world := cueWorld
  start _ := (⟨0, by decide⟩, false)

private def probeReward (W : World boolIface) (s₀ : W.State) : Bool :=
  (W.percept (W.step s₀ false)).reward

private def probeObs3 (W : World boolIface) (s₀ : W.State) : Bool :=
  (W.percept (W.step (W.step (W.step s₀ false) false) false)).obs

private theorem probe_eq_of_world_eq {W₁ W₂ : World boolIface} (hw : W₁ = W₂)
    {s₁ : W₁.State} {s₂ : W₂.State} (hs : hw ▸ s₁ = s₂) :
    probeReward W₁ s₁ = probeReward W₂ s₂ ∧ probeObs3 W₁ s₁ = probeObs3 W₂ s₂ := by
  subst hw
  subst hs
  exact ⟨rfl, rfl⟩

theorem cueWorld_inj {i₁ i₂ : Bool × Bool} (hw : cueClass.world i₁ = cueClass.world i₂)
    (hs : hw ▸ cueClass.start i₁ = cueClass.start i₂) : i₁ = i₂ := by
  obtain ⟨a₁, f₁⟩ := i₁
  obtain ⟨a₂, f₂⟩ := i₂
  obtain ⟨hRew, hObs⟩ := probe_eq_of_world_eq hw hs
  simp only [probeReward, probeObs3, cueClass, cueWorld] at hRew hObs
  have ha : a₁ = a₂ := by cases a₁ <;> cases a₂ <;> simp_all
  exact Prod.ext ha hObs

def cueGoal (idx : Bool × Bool) (tr : Nat → (cueWorld idx).State × Bool) : Prop :=
  (tr 2).2 = idx.1 ∧ (tr 3).2 = if idx.2 then !idx.1 else idx.1

theorem cueGoal_wellFormed : GoalWellFormed cueClass 3 cueGoal := by
  refine ⟨fun idx tr₁ tr₂ hEq hG => ?_, fun i₁ i₂ hw hs tr hG => ?_⟩
  · have h2 := hEq 2 (by decide)
    have h3 := hEq 3 (by decide)
    exact ⟨h2 ▸ hG.1, h3 ▸ hG.2⟩
  · have hi : i₁ = i₂ := cueWorld_inj hw hs
    subst hi
    exact hG

def cueLearner : Agent boolIface where
  Memory := Fin 4 × Bool × Bool
  initial := (⟨0, by decide⟩, false, false)
  act m p :=
    let obs : Bool := p.obs
    let rew : Bool := p.reward
    match m.1.val with
    | 0 => (false, (⟨1, by decide⟩, obs, false))
    | 1 => (false, (⟨2, by decide⟩, m.2.1, if rew then false else true))
    | 2 => (m.2.2, (⟨3, by decide⟩, m.2.1, m.2.2))
    | _ => (if obs == m.2.1 then m.2.2 else !m.2.2, (⟨3, by decide⟩, m.2.1, m.2.2))
  legal _ _ := trivial

def cueCodec : MemoryCodec cueLearner.Memory where
  encode m :=
    [UInt8.ofNat (m.1.val * 4 + (if m.2.1 then 2 else 0) + (if m.2.2 then 1 else 0))]
  decode
    | b :: rest =>
      if h : b.toNat < 16 then
        some ((⟨b.toNat / 4, by omega⟩, decide ((b.toNat / 2) % 2 = 1),
          decide (b.toNat % 2 = 1)), rest)
      else none
    | [] => none
  maxBytes := 1
  encodeWork := 1
  decodeWork := 1
  memoryBoundBytes := 1
  roundtrip m rest := by
    obtain ⟨⟨k, hk⟩, r, g⟩ := m
    rw [List.cons_append, List.nil_append]
    dsimp only
    let br : Nat := if r = true then 2 else 0
    let bg : Nat := if g = true then 1 else 0
    have hbr : br = 0 ∨ br = 2 := by
      cases r <;> simp only [br, ↓reduceIte, Bool.false_eq_true, Or.inl, Or.inr]
    have hbg : bg = 0 ∨ bg = 1 := by
      cases g <;> simp only [bg, ↓reduceIte, Bool.false_eq_true, Or.inl, Or.inr]
    have hv : (UInt8.ofNat (k * 4 + br + bg)).toNat = k * 4 + br + bg := by
      rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [dite_eq_left (show (UInt8.ofNat (k * 4 + br + bg)).toNat < 16 by rw [hv]; omega)]
    refine congrArg some (Prod.ext (Prod.ext (Fin.ext ?_) (Prod.ext ?_ ?_)) rfl)
    · dsimp only; rw [hv]; omega
    · dsimp only; rw [hv]
      cases r
      · exact decide_eq_false (by rw [show br = 0 from rfl]; omega)
      · exact decide_eq_true (by rw [show br = 2 from rfl]; omega)
    · dsimp only; rw [hv]
      cases g
      · exact decide_eq_false (by rw [show bg = 0 from rfl]; omega)
      · exact decide_eq_true (by rw [show bg = 1 from rfl]; omega)
  canonical bytes m rest h := by
    cases bytes with
    | nil => cases h
    | cons b bs =>
      dsimp only at h
      split at h
      · rename_i hLt
        have hPair := Option.some.inj h
        have hm := congrArg Prod.fst hPair
        have hbs := congrArg Prod.snd hPair
        subst hm
        subst hbs
        congr 1
        have hVal : b.toNat =
            b.toNat / 4 * 4 + (if decide ((b.toNat / 2) % 2 = 1) = true then 2 else 0) +
              (if decide (b.toNat % 2 = 1) = true then 1 else 0) := by
          have h2 : (b.toNat / 2) % 2 = 0 ∨ (b.toNat / 2) % 2 = 1 :=
            Nat.mod_two_eq_zero_or_one (b.toNat / 2)
          have h1 : b.toNat % 2 = 0 ∨ b.toNat % 2 = 1 :=
            Nat.mod_two_eq_zero_or_one b.toNat
          rcases h2 with h2 | h2 <;> rcases h1 with h1 | h1 <;>
            simp only [h2, h1, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
              Nat.zero_ne_one] <;> omega
        rw [← hVal]
        exact (UInt8.ofNat_toNat).symm
      · cases h
  bounded _ := Nat.le_refl 1

def cueEnvelope : ResourceEnvelope where
  maxBytes := 1
  maxEncodeWork := 4
  maxDecodeWork := 4
  maxMemoryBytes := 4
  maxWorkPerStep := 4

theorem cueLearner_codecWithin : CodecWithin cueEnvelope cueLearner :=
  ⟨cueCodec, by decide, by decide, by decide, by decide, by decide⟩

def constAgent (b : Bool) : Agent boolIface where
  Memory := Unit
  initial := ()
  act _ _ := (b, ())
  legal _ _ := trivial

def unitCodec : MemoryCodec Unit where
  encode _ := []
  decode bs := some ((), bs)
  maxBytes := 0
  encodeWork := 0
  decodeWork := 0
  memoryBoundBytes := 0
  roundtrip _ _ := rfl
  canonical _ _ _ h := by
    cases h
    rfl
  bounded _ := Nat.le_refl 0

theorem constAgent_codecWithin (b : Bool) : CodecWithin cueEnvelope (constAgent b) :=
  ⟨unitCodec, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem constAgent_experienceFree (b : Bool) : ExperienceFree (constAgent b) :=
  ⟨id, fun _ _ => rfl⟩

theorem constAgent_reactive (b : Bool) : Reactive (constAgent b) :=
  ⟨fun _ => b, fun _ _ => rfl⟩

theorem constAgent_runsAsRewardOnly (b : Bool) : RunsAsRewardOnly cueClass (constAgent b) :=
  ⟨constAgent b, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

def cuePublicSolvers : PublicSolvers boolIface where
  Params := Unit
  Admissible _ := True
  solver _ := constAgent false

def cueConstituents : Constituents boolIface where
  Id := Bool
  agent := constAgent

def toggleWiring : NaiveWiring boolIface cueConstituents where
  Params := Unit
  Admissible _ := True
  members _ := [false, true]
  wire _ f :=
    { Memory := Bool × (f false (.head _)).Memory × (f true (.tail _ (.head _))).Memory
      initial := (false, (f false (.head _)).initial, (f true (.tail _ (.head _))).initial)
      act m p :=
        let o0 := (f false (.head _)).act m.2.1 p
        let o1 := (f true (.tail _ (.head _))).act m.2.2 p
        (if m.1 then o1.1 else o0.1, (!m.1, o0.2, o1.2))
      legal _ _ := trivial }

theorem toggleWiring_driven (f : (c : Bool) → c ∈ toggleWiring.members () → Agent boolIface)
    (ps : Nat → Percept boolIface) :
    ∀ t, driven (toggleWiring.wire () f) ps t =
      (decide (t % 2 = 1),
       driven (f false (.head _)) ps t,
       driven (f true (.tail _ (.head _))) ps t)
  | 0 => rfl
  | t + 1 => by
    change ((toggleWiring.wire () f).act (driven (toggleWiring.wire () f) ps t) (ps t)).2 = _
    rw [toggleWiring_driven f ps t]
    dsimp only [toggleWiring, driven]
    have hMod : (!decide (t % 2 = 1)) = decide ((t + 1) % 2 = 1) := by
      by_cases h : t % 2 = 1
      · have h2 : (t + 1) % 2 = 0 := by omega
        simp [h, h2]
      · have h2 : (t + 1) % 2 = 1 := by omega
        simp [h, h2]
    rw [hMod]

theorem toggleWiring_extensional : NaiveWiringExtensional toggleWiring () := by
  intro f g hEq ps t
  unfold response
  rw [toggleWiring_driven f ps t, toggleWiring_driven g ps t]
  dsimp only [toggleWiring]
  split
  · exact hEq true (.tail _ (.head _)) ps t
  · exact hEq false (.head _) ps t

theorem cueConstituents_distinct : HasDistinctConstituents cueClass 3 cueConstituents :=
  ⟨false, true, fun h => Bool.noConfusion h, (false, false), 0, by decide,
    fun h => Bool.noConfusion (congrArg Prod.snd h)⟩

private theorem substConstituent_self {I : Interface} {C : Constituents I}
    (members : List C.Id) (target : C.Id) (alt : Agent I) (hMem : target ∈ members) :
    substConstituent members target alt target hMem = alt := by
  unfold substConstituent
  simp only [ite_true]

private theorem substConstituent_ne {I : Interface} {C : Constituents I}
    (members : List C.Id) {c target : C.Id} (hNe : c ≠ target) (alt : Agent I)
    (hMem : c ∈ members) :
    substConstituent members target alt c hMem = C.agent c := by
  unfold substConstituent
  simp only [hNe, ite_false]

theorem toggleWiring_covers :
    NaiveWiringCoversDistinct cueClass 3 cueEnvelope toggleWiring := by
  refine ⟨(), trivial, toggleWiring_extensional, false, .head _, true, .tail _ (.head _),
    fun h => Bool.noConfusion h,
    ⟨(false, false), 0, by decide, fun h => Bool.noConfusion (congrArg Prod.snd h)⟩, ?_, ?_⟩
  · refine ⟨constAgent true, constAgent_codecWithin true, (false, false), 0, by decide, fun h => ?_⟩
    have hSub : substConstituent (toggleWiring.members ()) false (constAgent true) =
        fun _ _ => constAgent true := by
      funext (c : Bool) hc
      cases c
      · exact substConstituent_self (C := cueConstituents) _ false (constAgent true) hc
      · exact substConstituent_ne (C := cueConstituents) _
          (fun h => Bool.noConfusion h) (constAgent true) hc
    rw [hSub] at h
    have hSnd := congrArg Prod.snd h
    simp [NaiveWiring.wired, toggleWiring, traceOf, stateAt, actionAt, memoryAt, run,
      cueClass, cueConstituents, constAgent] at hSnd
  · refine ⟨constAgent false, constAgent_codecWithin false, (false, false), 1, by decide,
      fun h => ?_⟩
    have hSub : substConstituent (toggleWiring.members ()) true (constAgent false) =
        fun _ _ => constAgent false := by
      funext (c : Bool) hc
      cases c
      · exact substConstituent_ne (C := cueConstituents) _
          (fun h => Bool.noConfusion h) (constAgent false) hc
      · exact substConstituent_self (C := cueConstituents) _ true (constAgent false) hc
    rw [hSub] at h
    have hSnd := congrArg Prod.snd h
    simp [NaiveWiring.wired, toggleWiring, traceOf, stateAt, actionAt, memoryAt, run,
      closedLoopStep, cueClass, cueWorld, cueConstituents, constAgent] at hSnd

theorem toggleWiring_wired_experienceFree : ExperienceFree (toggleWiring.wired ()) :=
  ⟨fun m => (!m.1, (), ()), fun _ _ => rfl⟩

private theorem run_permute_relabel_congr {π₁ π₂ σ₁ σ₂ : Bijection Bool}
    (hπ : ∀ x, π₁.invFun x = π₂.invFun x) (hσ : ∀ x, σ₁.toFun x = σ₂.toFun x)
    (W : World boolIface) (A : Agent boolIface) (s₀ : W.State) :
    ∀ t, run (permuteWorld π₁ (relabelWorld σ₁ W)) A s₀ t =
      run (permuteWorld π₂ (relabelWorld σ₂ W)) A s₀ t
  | 0 => rfl
  | t + 1 => by
    change closedLoopStep (permuteWorld π₁ (relabelWorld σ₁ W)) A
      (run (permuteWorld π₁ (relabelWorld σ₁ W)) A s₀ t).1
      (run (permuteWorld π₁ (relabelWorld σ₁ W)) A s₀ t).2 =
      closedLoopStep (permuteWorld π₂ (relabelWorld σ₂ W)) A
        (run (permuteWorld π₂ (relabelWorld σ₂ W)) A s₀ t).1
        (run (permuteWorld π₂ (relabelWorld σ₂ W)) A s₀ t).2
    rw [run_permute_relabel_congr hπ hσ W A s₀ t]
    dsimp only [closedLoopStep, permuteWorld, relabelWorld, permutePercept, relabelPercept,
      boolIface]
    rw [hσ, hπ]

private theorem jointTrace_congr {π₁ π₂ σ₁ σ₂ : Bijection Bool}
    (hπ : ∀ x, π₁.invFun x = π₂.invFun x) (hσ : ∀ x, σ₁.toFun x = σ₂.toFun x)
    (W : World boolIface) (A : Agent boolIface) (s₀ : W.State) (t : Nat) :
    jointTrace π₁ σ₁ W A s₀ t = jointTrace π₂ σ₂ W A s₀ t := by
  dsimp only [jointTrace, stateAt, actionAt, memoryAt]
  rw [run_permute_relabel_congr hπ hσ W A s₀ t]
  dsimp only [permuteWorld, relabelWorld, permutePercept, relabelPercept, boolIface]
  rw [hσ, hπ]

private theorem cueLearner_joint_concrete (π σ : Bijection Bool) (idx : Bool × Bool)
    (hπ : (∀ x, π.toFun x = x ∧ π.invFun x = x) ∨ (∀ x, π.toFun x = !x ∧ π.invFun x = !x))
    (hσ : (∀ x, σ.toFun x = x ∧ σ.invFun x = x) ∨ (∀ x, σ.toFun x = !x ∧ σ.invFun x = !x)) :
    cueGoal idx (jointTrace π σ (cueWorld idx) cueLearner (cueClass.start idx)) := by
  obtain ⟨arm, flip⟩ := idx
  rcases hπ with hπId | hπSw <;> rcases hσ with hσId | hσSw
  · have hEq : ∀ t,
        jointTrace π σ (cueWorld (arm, flip)) cueLearner (cueClass.start (arm, flip)) t =
        jointTrace (Bijection.id Bool) (Bijection.id Bool) (cueWorld (arm, flip)) cueLearner
          (cueClass.start (arm, flip)) t :=
      fun t => jointTrace_congr (fun x => (hπId x).2) (fun x => (hσId x).1) _ _ _ t
    simp only [cueGoal, hEq]
    cases arm <;> cases flip <;> decide
  · have hEq : ∀ t,
        jointTrace π σ (cueWorld (arm, flip)) cueLearner (cueClass.start (arm, flip)) t =
        jointTrace (Bijection.id Bool) boolSwap (cueWorld (arm, flip)) cueLearner
          (cueClass.start (arm, flip)) t :=
      fun t => jointTrace_congr (fun x => (hπId x).2) (fun x => (hσSw x).1) _ _ _ t
    simp only [cueGoal, hEq]
    cases arm <;> cases flip <;> decide
  · have hEq : ∀ t,
        jointTrace π σ (cueWorld (arm, flip)) cueLearner (cueClass.start (arm, flip)) t =
        jointTrace boolSwap (Bijection.id Bool) (cueWorld (arm, flip)) cueLearner
          (cueClass.start (arm, flip)) t :=
      fun t => jointTrace_congr (fun x => (hπSw x).2) (fun x => (hσId x).1) _ _ _ t
    simp only [cueGoal, hEq]
    cases arm <;> cases flip <;> decide
  · have hEq : ∀ t,
        jointTrace π σ (cueWorld (arm, flip)) cueLearner (cueClass.start (arm, flip)) t =
        jointTrace boolSwap boolSwap (cueWorld (arm, flip)) cueLearner
          (cueClass.start (arm, flip)) t :=
      fun t => jointTrace_congr (fun x => (hπSw x).2) (fun x => (hσSw x).1) _ _ _ t
    simp only [cueGoal, hEq]
    cases arm <;> cases flip <;> decide

theorem cueLearner_jointNonInterfering (π σ : Bijection Bool) (idx : Bool × Bool) :
    cueGoal idx (jointTrace π σ (cueWorld idx) cueLearner (cueClass.start idx)) :=
  cueLearner_joint_concrete π σ idx (boolBijection_cases π) (boolBijection_cases σ)

theorem cueLearner_meets (idx : Bool × Bool) :
    cueGoal idx (traceOf (cueWorld idx) cueLearner (cueClass.start idx)) := by
  have hEq : jointTrace (Bijection.id boolIface.Act) boolIface.idRelabel (cueWorld idx) cueLearner
      (cueClass.start idx) = traceOf (cueWorld idx) cueLearner (cueClass.start idx) :=
    jointTrace_id (cueWorld idx) cueLearner (cueClass.start idx)
  rw [← hEq]
  exact cueLearner_jointNonInterfering (Bijection.id Bool) (Bijection.id Bool) idx

private theorem cueWorld_step_fst_of {idx : Bool × Bool} {s : (cueWorld idx).State} {a : Bool} :
    ((s.1.val = 0 → ((cueWorld idx).step s a).1 = ⟨1, by decide⟩) ∧
     (s.1.val = 1 → ((cueWorld idx).step s a).1 = ⟨2, by decide⟩) ∧
     (s.1.val = 2 → ((cueWorld idx).step s a).1 = ⟨3, by decide⟩)) := by
  rcases s with ⟨⟨v, hv⟩, b⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · dsimp only at h; subst h; rfl
  · dsimp only at h; subst h; rfl
  · dsimp only at h; subst h; rfl

private theorem cueWorld_percept_of {idx : Bool × Bool} {s : (cueWorld idx).State} :
    ((s.1.val = 0 → (cueWorld idx).percept s = ⟨false, (), false, ()⟩) ∧
     (s.1.val = 2 → (cueWorld idx).percept s = ⟨false, (), false, ()⟩) ∧
     (s.1.val = 3 → (cueWorld idx).percept s = ⟨idx.2, (), false, ()⟩)) := by
  rcases s with ⟨⟨v, hv⟩, b⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · dsimp only at h; subst h; rfl
  · dsimp only at h; subst h; rfl
  · dsimp only at h; subst h; rfl

private theorem cueWorld_stateAt_succ (idx : Bool × Bool) (A : Agent boolIface) (t : Nat) :
    stateAt (cueWorld idx) A (cueClass.start idx) (t + 1) =
      (cueWorld idx).step (stateAt (cueWorld idx) A (cueClass.start idx) t)
        (actionAt (cueWorld idx) A (cueClass.start idx) t) := rfl

private theorem cueWorld_state_fst (idx : Bool × Bool) (A : Agent boolIface) :
    (stateAt (cueWorld idx) A (cueClass.start idx) 0).1 = ⟨0, by decide⟩ ∧
    (stateAt (cueWorld idx) A (cueClass.start idx) 1).1 = ⟨1, by decide⟩ ∧
    (stateAt (cueWorld idx) A (cueClass.start idx) 2).1 = ⟨2, by decide⟩ ∧
    (stateAt (cueWorld idx) A (cueClass.start idx) 3).1 = ⟨3, by decide⟩ := by
  have h0 : (stateAt (cueWorld idx) A (cueClass.start idx) 0).1 = ⟨0, by decide⟩ := rfl
  have h1 : (stateAt (cueWorld idx) A (cueClass.start idx) 1).1 = ⟨1, by decide⟩ := by
    rw [cueWorld_stateAt_succ]; exact cueWorld_step_fst_of.1 (congrArg Fin.val h0)
  have h2 : (stateAt (cueWorld idx) A (cueClass.start idx) 2).1 = ⟨2, by decide⟩ := by
    rw [cueWorld_stateAt_succ]; exact cueWorld_step_fst_of.2.1 (congrArg Fin.val h1)
  have h3 : (stateAt (cueWorld idx) A (cueClass.start idx) 3).1 = ⟨3, by decide⟩ := by
    rw [cueWorld_stateAt_succ]; exact cueWorld_step_fst_of.2.2 (congrArg Fin.val h2)
  exact ⟨h0, h1, h2, h3⟩

private theorem cueWorld_percept_zero (idx : Bool × Bool) (A : Agent boolIface) :
    (cueWorld idx).percept (stateAt (cueWorld idx) A (cueClass.start idx) 0) =
      ⟨false, (), false, ()⟩ := rfl

private theorem cueWorld_percept_two (idx : Bool × Bool) (A : Agent boolIface) :
    (cueWorld idx).percept (stateAt (cueWorld idx) A (cueClass.start idx) 2) =
      ⟨false, (), false, ()⟩ :=
  cueWorld_percept_of.2.1 (congrArg Fin.val (cueWorld_state_fst idx A).2.2.1)

private theorem cueWorld_percept_three (idx : Bool × Bool) (A : Agent boolIface) :
    (cueWorld idx).percept (stateAt (cueWorld idx) A (cueClass.start idx) 3) =
      ⟨idx.2, (), false, ()⟩ :=
  cueWorld_percept_of.2.2 (congrArg Fin.val (cueWorld_state_fst idx A).2.2.2)

private theorem experienceFree_fails_pair {A : Agent boolIface} (hFree : ExperienceFree A) :
    ¬ cueGoal (false, false) (traceOf (cueWorld (false, false)) A (cueClass.start (false, false))) ∨
    ¬ cueGoal (true, false)
      (traceOf (cueWorld (true, false)) A (cueClass.start (true, false))) := by
  obtain ⟨adv, hAdv⟩ := hFree
  have hMem : ∀ idx, memoryAt (cueWorld idx) A (cueClass.start idx) 2 = adv (adv A.initial) := by
    intro idx
    simp only [memoryAt, run, closedLoopStep, hAdv]
  have hAct : actionAt (cueWorld (false, false)) A (cueClass.start (false, false)) 2 =
      actionAt (cueWorld (true, false)) A (cueClass.start (true, false)) 2 := by
    simp only [actionAt, hMem, cueWorld_percept_two]
  by_cases hG : cueGoal (false, false)
      (traceOf (cueWorld (false, false)) A (cueClass.start (false, false)))
  · right
    intro hG2
    have h1 : actionAt (cueWorld (false, false)) A (cueClass.start (false, false)) 2 = false := hG.1
    have h2 : actionAt (cueWorld (true, false)) A (cueClass.start (true, false)) 2 = true := hG2.1
    exact Bool.noConfusion (h1.symm.trans (hAct.trans h2))
  · exact Or.inl hG

private theorem reactive_fails_pair {A : Agent boolIface} (hReact : Reactive A) :
    ¬ cueGoal (false, false) (traceOf (cueWorld (false, false)) A (cueClass.start (false, false))) ∨
    ¬ cueGoal (true, false)
      (traceOf (cueWorld (true, false)) A (cueClass.start (true, false))) := by
  obtain ⟨pol, hPol⟩ := hReact
  have hAct : actionAt (cueWorld (false, false)) A (cueClass.start (false, false)) 2 =
      actionAt (cueWorld (true, false)) A (cueClass.start (true, false)) 2 := by
    simp only [actionAt, hPol, cueWorld_percept_two]
  by_cases hG : cueGoal (false, false)
      (traceOf (cueWorld (false, false)) A (cueClass.start (false, false)))
  · right
    intro hG2
    have h1 : actionAt (cueWorld (false, false)) A (cueClass.start (false, false)) 2 = false := hG.1
    have h2 : actionAt (cueWorld (true, false)) A (cueClass.start (true, false)) 2 = true := hG2.1
    exact Bool.noConfusion (h1.symm.trans (hAct.trans h2))
  · exact Or.inl hG

private theorem driven_eq_memoryAt {I : Interface} (W : World I) (A : Agent I) (s₀ : W.State) :
    ∀ t, driven A (fun k => W.percept (stateAt W A s₀ k)) t = memoryAt W A s₀ t
  | 0 => rfl
  | t + 1 => by
    change (A.act (driven A (fun k => W.percept (stateAt W A s₀ k)) t)
      (W.percept (stateAt W A s₀ t))).2 =
      (closedLoopStep W A (run W A s₀ t).1 (run W A s₀ t).2).2
    rw [driven_eq_memoryAt W A s₀ t]
    rfl

private theorem response_eq_actionAt {I : Interface} (W : World I) (A : Agent I) (s₀ : W.State)
    (t : Nat) :
    response A (fun k => W.percept (stateAt W A s₀ k)) t = actionAt W A s₀ t := by
  simp only [response, actionAt, driven_eq_memoryAt]

private theorem traceOf_snd_eq {I : Interface} (W : World I) (A : Agent I) (s₀ : W.State)
    (t : Nat) : (traceOf W A s₀ t).2 = actionAt W A s₀ t := rfl

private theorem cueGoal_act3 {idx : Bool × Bool} {A : Agent boolIface}
    (h : cueGoal idx (traceOf (cueWorld idx) A (cueClass.start idx))) :
    actionAt (cueWorld idx) A (cueClass.start idx) 3 = if idx.2 then !idx.1 else idx.1 :=
  (traceOf_snd_eq (cueWorld idx) A (cueClass.start idx) 3).symm.trans h.2

private theorem traceEq_actionAt {idx : Bool × Bool} {A B : Agent boolIface} {t : Nat}
    (h : traceOf (cueClass.world idx) A (cueClass.start idx) t =
      traceOf (cueClass.world idx) B (cueClass.start idx) t) :
    actionAt (cueWorld idx) A (cueClass.start idx) t =
      actionAt (cueWorld idx) B (cueClass.start idx) t :=
  (traceOf_snd_eq (cueWorld idx) A (cueClass.start idx) t).symm.trans
    ((congrArg Prod.snd h).trans (traceOf_snd_eq (cueWorld idx) B (cueClass.start idx) t))

private theorem rewardOnly_fails_pair {A : Agent boolIface} (hRew : RunsAsRewardOnly cueClass A) :
    ¬ cueGoal (false, false) (traceOf (cueWorld (false, false)) A (cueClass.start (false, false))) ∨
    ¬ cueGoal (false, true)
      (traceOf (cueWorld (false, true)) A (cueClass.start (false, true))) := by
  obtain ⟨shadow, hDriv, hTr⟩ := hRew
  let ps0 := fun k => (cueWorld (false, false)).percept
    (stateAt (cueWorld (false, false)) shadow (cueClass.start (false, false)) k)
  let ps1 := fun k => (cueWorld (false, true)).percept
    (stateAt (cueWorld (false, true)) shadow (cueClass.start (false, true)) k)
  have hAct0 : response shadow ps0 0 = response shadow ps1 0 :=
    hDriv ps0 ps1 0 fun k hk => by
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      exact ⟨rfl, rfl, rfl⟩
  have hA0 : actionAt (cueWorld (false, false)) shadow (cueClass.start (false, false)) 0 =
      actionAt (cueWorld (false, true)) shadow (cueClass.start (false, true)) 0 := by
    have h0 :=
      response_eq_actionAt (cueWorld (false, false)) shadow (cueClass.start (false, false)) 0
    have h1 := response_eq_actionAt (cueWorld (false, true)) shadow (cueClass.start (false, true)) 0
    exact h0.symm.trans (hAct0.trans h1)
  have hSt1 : stateAt (cueWorld (false, false)) shadow (cueClass.start (false, false)) 1 =
      stateAt (cueWorld (false, true)) shadow (cueClass.start (false, true)) 1 := by
    let a0 : Bool := actionAt (cueWorld (false, false)) shadow (cueClass.start (false, false)) 0
    let a1 : Bool := actionAt (cueWorld (false, true)) shadow (cueClass.start (false, true)) 0
    change ((⟨1, by decide⟩ : Fin 4), a0 == false) = ((⟨1, by decide⟩ : Fin 4), a1 == false)
    have hEq : a0 = a1 := hA0
    rw [hEq]
  have hAct3 : response shadow ps0 3 = response shadow ps1 3 := by
    refine hDriv ps0 ps1 3 fun k hk => ?_
    match k with
    | 0 => exact ⟨rfl, rfl, rfl⟩
    | 1 =>
      have hp : ps0 1 = ps1 1 := by
        show (cueWorld (false, false)).percept
            (stateAt (cueWorld (false, false)) shadow (cueClass.start (false, false)) 1) =
          (cueWorld (false, true)).percept
            (stateAt (cueWorld (false, true)) shadow (cueClass.start (false, true)) 1)
        rw [hSt1]
        have hp1 : ∀ b : Bool, (cueWorld (false, false)).percept ((⟨1, by decide⟩ : Fin 4), b) =
            (cueWorld (false, true)).percept ((⟨1, by decide⟩ : Fin 4), b) := fun _ => rfl
        exact hp1 _
      exact ⟨congrArg Percept.reward hp, congrArg Percept.available hp, congrArg Percept.signals hp⟩
    | 2 =>
      have hp0 : ps0 2 = ⟨false, (), false, ()⟩ := cueWorld_percept_two (false, false) shadow
      have hp1 : ps1 2 = ⟨false, (), false, ()⟩ := cueWorld_percept_two (false, true) shadow
      rw [hp0, hp1]
      exact ⟨rfl, rfl, rfl⟩
    | 3 =>
      have hp0 : ps0 3 = ⟨false, (), false, ()⟩ := cueWorld_percept_three (false, false) shadow
      have hp1 : ps1 3 = ⟨true, (), false, ()⟩ := cueWorld_percept_three (false, true) shadow
      rw [hp0, hp1]
      exact ⟨rfl, rfl, rfl⟩
    | k + 4 => omega
  have hA3 : actionAt (cueWorld (false, false)) A (cueClass.start (false, false)) 3 =
      actionAt (cueWorld (false, true)) A (cueClass.start (false, true)) 3 := by
    have hT0 := traceEq_actionAt (hTr (false, false) 3)
    have hT1 := traceEq_actionAt (hTr (false, true) 3)
    have h0 : response shadow ps0 3 =
        actionAt (cueWorld (false, false)) shadow (cueClass.start (false, false)) 3 :=
      response_eq_actionAt (cueWorld (false, false)) shadow (cueClass.start (false, false)) 3
    have h1 : response shadow ps1 3 =
        actionAt (cueWorld (false, true)) shadow (cueClass.start (false, true)) 3 :=
      response_eq_actionAt (cueWorld (false, true)) shadow (cueClass.start (false, true)) 3
    exact hT0.trans (h0.symm.trans (hAct3.trans (h1.trans hT1.symm)))
  by_cases hG : cueGoal (false, false)
      (traceOf (cueWorld (false, false)) A (cueClass.start (false, false)))
  · right
    intro hG2
    exact Bool.noConfusion ((cueGoal_act3 hG).symm.trans (hA3.trans (cueGoal_act3 hG2)))
  · exact Or.inl hG

private theorem frozen_fails_pair {A : Agent boolIface}
    (hFroz : IsExternallyFrozen cueEnvelope 1 1 A) :
    ¬ cueGoal (false, false) (traceOf (cueWorld (false, false)) A (cueClass.start (false, false))) ∨
    ¬ cueGoal (true, false)
      (traceOf (cueWorld (true, false)) A (cueClass.start (true, false))) := by
  obtain ⟨rival, _, cut, hCut, winLen, hWin, postPolicy, postLegal, rfl⟩ := hFroz
  let F := freezeWindowAt cut winLen rival postPolicy postLegal
  have hStep : ∀ (idx : Bool × Bool) (t : Nat),
      memoryAt (cueWorld idx) F (cueClass.start idx) (t + 1) =
        (F.act (memoryAt (cueWorld idx) F (cueClass.start idx) t)
          ((cueWorld idx).percept (stateAt (cueWorld idx) F (cueClass.start idx) t))).2 :=
    fun _ _ => rfl
  have hM1 : memoryAt (cueWorld (false, false)) F (cueClass.start (false, false)) 1 =
      memoryAt (cueWorld (true, false)) F (cueClass.start (true, false)) 1 := by
    rw [hStep (false, false) 0, hStep (true, false) 0,
      cueWorld_percept_zero, cueWorld_percept_zero]
    rfl
  have hFstStep : ∀ (m : F.Memory) (p : Percept boolIface), (F.act m p).2.1 = m.1 + 1 := by
    intro ⟨t, rm, hist⟩ p
    dsimp only [F, freezeWindowAt]
    split <;> rfl
  have hFst1 : (memoryAt (cueWorld (false, false)) F (cueClass.start (false, false)) 1).1 = 1 :=
    hFstStep _ _
  have hFst2 : ∀ idx, (memoryAt (cueWorld idx) F (cueClass.start idx) 2).1 = 2 := fun idx => by
    rw [hStep idx 1, hFstStep, hStep idx 0, hFstStep]
    rfl
  have hWinCases : winLen = 0 ∨ winLen = 1 := by omega
  have hM2_inner : ∀ (m : F.Memory) (p0 p1 : Percept boolIface),
      m.1 = 1 → (F.act m p0).2.1 = 2 ∧ (F.act m p0).2.2.1 = (F.act m p1).2.2.1 ∧
        (winLen = 0 → (F.act m p0).2.2.2 = (F.act m p1).2.2.2) := by
    intro ⟨t, rm, hist⟩ p0 p1 ht
    dsimp only at ht
    subst ht
    dsimp only [F, freezeWindowAt]
    have hNotLt : ¬ (1 < cut) := by omega
    simp only [hNotLt, ite_false]
    refine ⟨trivial, trivial, fun hw => ?_⟩
    subst hw
    exact funext fun i => Fin.elim0 i
  have hM3_of_m2 : ∀ (m0 m1 : F.Memory) (p : Percept boolIface),
      m0.1 = 2 → m1.1 = 2 → m0.2.1 = m1.2.1 →
      (winLen = 0 → m0.2.2 = m1.2.2) →
      (F.act m0 p).2 = (F.act m1 p).2 := by
    intro ⟨t0, rm0, h0⟩ ⟨t1, rm1, h1⟩ p ht0 ht1 hrm hh
    dsimp only at ht0 ht1 hrm hh
    subst ht0; subst ht1; subst hrm
    dsimp only [F, freezeWindowAt]
    have hNotLt : ¬ (2 < cut) := by omega
    simp only [hNotLt, ite_false]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    rcases hWinCases with rfl | rfl
    · exact funext fun i => Fin.elim0 i
    · exact funext fun ⟨k, hk⟩ => by
        match k, hk with | 0, _ => rfl
  have hM2 :
      (memoryAt (cueWorld (false, false)) F (cueClass.start (false, false)) 2).2.1 =
        (memoryAt (cueWorld (true, false)) F (cueClass.start (true, false)) 2).2.1 ∧
      (winLen = 0 →
        (memoryAt (cueWorld (false, false)) F (cueClass.start (false, false)) 2).2.2 =
        (memoryAt (cueWorld (true, false)) F (cueClass.start (true, false)) 2).2.2) := by
    rw [hStep (false, false) 1, hStep (true, false) 1, ← hM1]
    exact ⟨(hM2_inner _ _ _ hFst1).2.1, (hM2_inner _ _ _ hFst1).2.2⟩
  have hMem3 : memoryAt (cueWorld (false, false)) F (cueClass.start (false, false)) 3 =
      memoryAt (cueWorld (true, false)) F (cueClass.start (true, false)) 3 := by
    rw [hStep (false, false) 2, hStep (true, false) 2,
      cueWorld_percept_two, cueWorld_percept_two]
    exact hM3_of_m2 _ _ _ (hFst2 _) (hFst2 _) hM2.1 hM2.2
  have hAct3 : actionAt (cueWorld (false, false)) F (cueClass.start (false, false)) 3 =
      actionAt (cueWorld (true, false)) F (cueClass.start (true, false)) 3 := by
    simp only [actionAt, hMem3, cueWorld_percept_three]
  by_cases hG : cueGoal (false, false)
      (traceOf (cueWorld (false, false)) F (cueClass.start (false, false)))
  · right
    intro hG2
    exact Bool.noConfusion ((cueGoal_act3 hG).symm.trans (hAct3.trans (cueGoal_act3 hG2)))
  · exact Or.inl hG

private theorem activeRival_fails_three (scope : Scope) (reqPerc : Bool) (A : Agent boolIface)
    (hRiv : IsActiveRival scope cueClass cueEnvelope 1 1 reqPerc cuePublicSolvers cueConstituents
      toggleWiring A) :
    ¬ cueGoal (false, false) (traceOf (cueWorld (false, false)) A (cueClass.start (false, false))) ∨
    ¬ cueGoal (true, false) (traceOf (cueWorld (true, false)) A (cueClass.start (true, false))) ∨
    ¬ cueGoal (false, true)
      (traceOf (cueWorld (false, true)) A (cueClass.start (false, true))) := by
  rcases hRiv with hFree | hReact | ⟨_, hRew⟩ | hFroz | ⟨_, _, rfl⟩ | ⟨_, c, rfl⟩ |
      ⟨_, _, _, rfl⟩ | ⟨_, hRouter⟩
  · rcases experienceFree_fails_pair hFree with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · rcases reactive_fails_pair hReact with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · rcases rewardOnly_fails_pair hRew with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)
  · rcases frozen_fails_pair hFroz with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · rcases experienceFree_fails_pair (constAgent_experienceFree false) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · rcases experienceFree_fails_pair (constAgent_experienceFree c) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · rcases experienceFree_fails_pair toggleWiring_wired_experienceFree with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · rcases experienceFree_fails_pair
      (hRouter.experienceFree fun _ ⟨⟩ _ => rfl) with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)

private theorem constituent_fails_falseTrue (c : Bool) :
    ¬ cueGoal (false, true)
      (traceOf (cueWorld (false, true)) (cueConstituents.agent c)
        (cueClass.start (false, true))) := by
  cases c
  · intro h; exact Bool.noConfusion h.2
  · intro h; exact Bool.noConfusion h.1

def baseDetTask : DetTask boolIface cueClass cueConstituents where
  Seed := Unit
  horizon := 3
  cutoff := 1
  freezeWindow := 1
  Goal := cueGoal
  envelope := cueEnvelope
  publicSolvers := cuePublicSolvers
  naiveWiring := toggleWiring
  candidate := ⟨fun _ => cueLearner, fun _ _ _ => 4⟩

def base : Evaluation where
  iface := boolIface
  scope := .compositional
  family := cueClass
  requirePerceiving := true
  constituents := cueConstituents
  harnessStep i A s m := closedLoopStep (cueClass.world i) A s m
  regime := .deterministic baseDetTask

theorem base_meets : frame2.Meets base := by
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl, ⟨by decide, by decide⟩,
    ⟨⟨()⟩, cueGoal_wellFormed⟩, fun _ => ⟨cueLearner_codecWithin, fun _ _ => Nat.le_refl 4⟩,
    fun _ i => cueLearner_meets i, ?_, ?_, ?_, ?_, ?_⟩
  · intro rival hRiv
    rcases activeRival_fails_three .compositional true rival hRiv with h1 | h2 | h3
    · exact ⟨(false, false), h1⟩
    · exact ⟨(true, false), h2⟩
    · exact ⟨(false, true), h3⟩
  · intro _
    exact ⟨cueConstituents_distinct, toggleWiring_covers⟩
  · intro _ ⟨cover, hCov⟩
    exact constituent_fails_falseTrue (cover (false, true)) (hCov (false, true))
  · intro _ hFac
    obtain ⟨A, hFree, hSolves⟩ :=
      hFac.exists_experienceFree_solver fun c => constAgent_experienceFree c
    rcases experienceFree_fails_pair hFree with h1 | h2
    · exact h1 (hSolves (false, false))
    · exact h2 (hSolves (true, false))
  · intro π σ _ i
    exact cueLearner_jointNonInterfering π σ i

def sampleRouter : Agent boolIface :=
  uncoupledRouterK (k := 1) (fun _ => constAgent false) (fun _ => Bool) (fun _ a => a)
    (fun _ _ _ => true) (fun _ _ f => f ⟨0, by decide⟩) (fun _ _ _ => trivial)

theorem frame2_o2 : O2 frame2 := by
  refine (o2_correct _).mpr ⟨⟨base, fun _ h => nomatch h⟩, fun p hp => ?_⟩
  simp only [frame2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨base, fun _ _ _ _ => rfl⟩
  · exact ⟨⟨boolIface, cueEnvelope, cueLearner⟩, cueLearner_codecWithin⟩
  · exact ⟨⟨base, constAgent false⟩, constAgent_experienceFree false⟩
  · exact ⟨⟨base, constAgent false⟩, constAgent_reactive false⟩
  · exact ⟨⟨base, constAgent false⟩, constAgent_runsAsRewardOnly false⟩
  · exact ⟨⟨base, sampleRouter⟩, ⟨1, fun _ => false, fun _ => Bool, fun _ a => a,
      fun _ _ _ => true, fun _ _ f => f ⟨0, by decide⟩, fun _ _ _ => trivial, rfl⟩⟩

theorem frame2_o2Run : O2Run frame2 :=
  (o2Run_correct _).mpr ⟨base, base_meets.1, base_meets.2⟩

def mkDetEval (task : DetTask boolIface cueClass cueConstituents) : Evaluation where
  iface := boolIface
  scope := .compositional
  family := cueClass
  requirePerceiving := true
  constituents := cueConstituents
  harnessStep i A s m := closedLoopStep (cueClass.world i) A s m
  regime := .deterministic task

def hookOverwritesMemory : Evaluation :=
  { base with harnessStep := fun _ A s _ => (s, A.initial) }

def zeroCutoff : Evaluation :=
  mkDetEval { baseDetTask with cutoff := 0 }

def emptySeedEval : Evaluation :=
  mkDetEval { baseDetTask with Seed := Empty, candidate := ⟨Empty.elim, fun s => Empty.elim s⟩ }

def overWorkBudget : Evaluation :=
  mkDetEval
    { baseDetTask with candidate := { baseDetTask.candidate with stepWork := fun _ _ _ => 5 } }

def failingCandidate : Evaluation :=
  mkDetEval { baseDetTask with candidate := ⟨fun _ => constAgent false, fun _ _ _ => 0⟩ }

def trivialGoalEval : Evaluation :=
  mkDetEval { baseDetTask with Goal := fun _ _ => True }

def unitConstituents : Constituents boolIface where
  Id := Unit
  agent _ := constAgent false

def emptyUnitWiring : NaiveWiring boolIface unitConstituents where
  Params := Unit
  Admissible _ := False
  members _ := []
  wire _ _ := constAgent false

def identicalConstituents : Evaluation where
  iface := boolIface
  scope := .compositional
  family := cueClass
  requirePerceiving := true
  constituents := unitConstituents
  harnessStep i A s m := closedLoopStep (cueClass.world i) A s m
  regime := .deterministic
    { Seed := Unit
      horizon := 3
      cutoff := 1
      freezeWindow := 1
      Goal := cueGoal
      envelope := cueEnvelope
      publicSolvers := cuePublicSolvers
      naiveWiring := emptyUnitWiring
      candidate := baseDetTask.candidate }

def disjointUnionEval : Evaluation :=
  mkDetEval { baseDetTask with Goal := fun idx tr => (tr 2).2 = idx.1 }

def singleChannelEval : Evaluation :=
  mkDetEval { baseDetTask with Goal := fun _ tr => (tr 0).2 = false }

def obsBiasedLearner : Agent boolIface where
  Memory := Fin 4 × Bool × Bool
  initial := (⟨0, by decide⟩, false, false)
  act m p :=
    let obs : Bool := p.obs
    let rew : Bool := p.reward
    match m.1.val with
    | 0 => (false, (⟨1, by decide⟩, obs, false))
    | 1 => (false, (⟨2, by decide⟩, m.2.1, if rew then false else true))
    | 2 => (m.2.2, (⟨3, by decide⟩, m.2.1, m.2.2))
    | _ => (if obs then !m.2.2 else m.2.2, (⟨3, by decide⟩, m.2.1, m.2.2))
  legal _ _ := trivial

def obsBiasedEval : Evaluation :=
  mkDetEval { baseDetTask with candidate := ⟨fun _ => obsBiasedLearner, fun _ _ _ => 4⟩ }

theorem singleChannelEval_factorized :
    DetFactorized cueClass cueConstituents (fun _ tr => (tr 0).2 = false) := by
  let split : ChannelSplit cueClass cueConstituents Unit (fun _ => True) :=
    { k := 1
      splitHorizon := 0
      includeTerminalAct := true
      member := fun _ _ => constAgent false
      memberConstituent := fun _ _ _ => ⟨false, rfl⟩
      AdmissibleAct := fun _ _ _ _ => True
      ActChan := fun _ => Bool
      actProj := fun _ a => a
      combine := fun _ acts => acts ⟨0, by decide⟩
      combineLegal := fun _ _ => trivial
      StateChan := fun _ _ => Unit
      stateProj := fun _ _ _ => ()
      stepChan := fun _ _ _ _ => ()
      constituentAdmissible := fun _ _ _ _ _ ht => absurd ht (Nat.not_lt_zero _)
      jointRealizable := fun _ _ _ _ _ _ _ _ => ⟨false, trivial, trivial, fun _ => rfl⟩
      combineAdmissible := fun _ _ _ _ _ _ _ => trivial
      actProjCombine := fun _ _ _ _ _ _ _ j => by
        obtain ⟨jv, hj⟩ := j
        match jv, hj with | 0, _ => rfl
      nonInterfering := fun _ _ _ ht => absurd ht (Nat.not_lt_zero _)
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquivInit := fun _ _ _ => trivial
      channelLocal := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ => trivial⟩ }
  refine ⟨split, fun _ ch => (ch ⟨0, by decide⟩).2 ⟨0, by decide⟩ = false,
    fun _ _ _ hJ => hJ, fun _ => rfl⟩

theorem frame2_o3 : O3 frame2 := by
  refine (o3_correct _).mpr fun p hp => ?_
  simp only [frame2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨hookOverwritesMemory, fun h => ?_⟩
    have h0 := h (false, false) cueLearner (cueClass.start (false, false)) cueLearner.initial
    have hFst := congrArg (fun x => x.1.1.val) h0
    exact absurd hFst (by decide)
  · exact ⟨zeroCutoff, fun h => Nat.lt_irrefl 0 h.1⟩
  · exact ⟨emptySeedEval, fun h => let ⟨e⟩ := h.1; Empty.elim e⟩
  · exact ⟨overWorkBudget, fun h =>
      absurd ((h ()).2 cueLearner.initial ⟨false, (), false, ()⟩) (by decide)⟩
  · exact ⟨failingCandidate, fun h => Bool.noConfusion (h () (true, false)).1⟩
  · exact ⟨trivialGoalEval, fun h =>
      let ⟨_, hFail⟩ := h (constAgent false) (Or.inl (constAgent_experienceFree false))
      hFail trivial⟩
  · exact ⟨identicalConstituents, fun h => by
      obtain ⟨c₁, c₂, hNe, _⟩ := (h rfl).1
      cases c₁
      cases c₂
      exact hNe rfl⟩
  · exact ⟨disjointUnionEval, fun h =>
      h rfl ⟨fun idx => idx.1, fun ⟨arm, _⟩ => by cases arm <;> rfl⟩⟩
  · exact ⟨singleChannelEval, fun h => h rfl singleChannelEval_factorized⟩
  · refine ⟨obsBiasedEval, fun h => ?_⟩
    have hBad := h (Bijection.id Bool) boolSwap () (false, false)
    exact absurd hBad.2 (by decide)

theorem frame2_o4 : O4 frame2 := (o4_correct _).mpr trivial

theorem frame2_o5_widest : O5 frame2 .widest := o5_widest _

def baseHigherWorkBudget : Evaluation :=
  mkDetEval { baseDetTask with envelope := { cueEnvelope with maxWorkPerStep := 5 } }

theorem baseHigherWorkBudget_meets : frame2.Meets baseHigherWorkBudget := by
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl, ⟨by decide, by decide⟩,
    ⟨⟨()⟩, cueGoal_wellFormed⟩, fun _ => ⟨cueLearner_codecWithin, fun _ _ => Nat.le_succ 4⟩,
    fun _ i => cueLearner_meets i, ?_, ?_, ?_, ?_, ?_⟩
  · intro rival hRiv
    rcases activeRival_fails_three .compositional true rival hRiv with h1 | h2 | h3
    · exact ⟨(false, false), h1⟩
    · exact ⟨(true, false), h2⟩
    · exact ⟨(false, true), h3⟩
  · intro _
    exact ⟨cueConstituents_distinct, toggleWiring_covers⟩
  · intro _ ⟨cover, hCov⟩
    exact constituent_fails_falseTrue (cover (false, true)) (hCov (false, true))
  · intro _ hFac
    obtain ⟨A, hFree, hSolves⟩ :=
      hFac.exists_experienceFree_solver fun c => constAgent_experienceFree c
    rcases experienceFree_fails_pair hFree with h1 | h2
    · exact h1 (hSolves (false, false))
    · exact h2 (hSolves (true, false))
  · intro π σ _ i
    exact cueLearner_jointNonInterfering π σ i

theorem frame2_not_o5_eq : ¬ O5 frame2 .eq := by
  refine not_o5_eq base_meets baseHigherWorkBudget_meets fun h => ?_
  have hStep : (match base.regime with | .deterministic t => t.envelope.maxWorkPerStep | _ => 0) =
      (match baseHigherWorkBudget.regime with
        | .deterministic t => t.envelope.maxWorkPerStep | _ => 0) :=
    congrArg
      (fun w => match w.regime with | .deterministic t => t.envelope.maxWorkPerStep | _ => 0) h
  exact absurd hStep (by decide)

theorem frame2_pairs : ∀ c ∈ frame2.props, OPair (Pair.whole frame2 c) (fun _ => True) :=
  fun c hc => (oPair_whole_iff _ _ _).mpr ⟨base, trivial, fun _ => base_meets.2 c hc⟩

def diracUnit : SeedDist Unit where
  support := [()]
  nodup := List.Pairwise.cons (fun _ h => nomatch h) .nil
  weight _ := 1
  nonneg _ _ := by decide
  sumOne := by simp [Rat.add_zero]

def monolithicBase : Evaluation :=
  { base with scope := .monolithicTrackB }

theorem monolithicBase_meets : frame2.Meets monolithicBase := by
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl, ⟨by decide, by decide⟩,
    ⟨⟨()⟩, cueGoal_wellFormed⟩, fun _ => ⟨cueLearner_codecWithin, fun _ _ => Nat.le_refl 4⟩,
    fun _ i => cueLearner_meets i, ?_, fun h => Scope.noConfusion h,
    fun h => Scope.noConfusion h, fun h => Scope.noConfusion h,
    fun π σ _ i => cueLearner_jointNonInterfering π σ i⟩
  intro rival hRiv
  rcases activeRival_fails_three .monolithicTrackB true rival hRiv with h1 | h2 | h3
  · exact ⟨(false, false), h1⟩
  · exact ⟨(true, false), h2⟩
  · exact ⟨(false, true), h3⟩

def nonPerceivingBase : Evaluation :=
  { base with requirePerceiving := false }

theorem nonPerceivingBase_meets : frame2.Meets nonPerceivingBase := by
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl, ⟨by decide, by decide⟩,
    ⟨⟨()⟩, cueGoal_wellFormed⟩, fun _ => ⟨cueLearner_codecWithin, fun _ _ => Nat.le_refl 4⟩,
    fun _ i => cueLearner_meets i, ?_, fun _ => ⟨cueConstituents_distinct, toggleWiring_covers⟩,
    fun _ ⟨cover, hCov⟩ => constituent_fails_falseTrue (cover (false, true)) (hCov (false, true)),
    fun _ hFac => by
      obtain ⟨A, hFree, hSolves⟩ :=
        hFac.exists_experienceFree_solver fun c => constAgent_experienceFree c
      rcases experienceFree_fails_pair hFree with h1 | h2
      · exact h1 (hSolves (false, false))
      · exact h2 (hSolves (true, false)),
    fun π σ _ i => cueLearner_jointNonInterfering π σ i⟩
  intro rival hRiv
  rcases activeRival_fails_three .compositional false rival hRiv with h1 | h2 | h3
  · exact ⟨(false, false), h1⟩
  · exact ⟨(true, false), h2⟩
  · exact ⟨(false, true), h3⟩

def zeroFreezeBase : Evaluation :=
  mkDetEval { baseDetTask with freezeWindow := 0 }

theorem zeroFreezeBase_meets : frame2.Meets zeroFreezeBase := by
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl, ⟨by decide, by decide⟩,
    ⟨⟨()⟩, cueGoal_wellFormed⟩, fun _ => ⟨cueLearner_codecWithin, fun _ _ => Nat.le_refl 4⟩,
    fun _ i => cueLearner_meets i, ?_, fun _ => ⟨cueConstituents_distinct, toggleWiring_covers⟩,
    fun _ ⟨cover, hCov⟩ => constituent_fails_falseTrue (cover (false, true)) (hCov (false, true)),
    fun _ hFac => by
      obtain ⟨A, hFree, hSolves⟩ :=
        hFac.exists_experienceFree_solver fun c => constAgent_experienceFree c
      rcases experienceFree_fails_pair hFree with h1 | h2
      · exact h1 (hSolves (false, false))
      · exact h2 (hSolves (true, false)),
    fun π σ _ i => cueLearner_jointNonInterfering π σ i⟩
  intro rival hRiv
  have hRiv1 : IsActiveRival .compositional cueClass cueEnvelope 1 1 true cuePublicSolvers
      cueConstituents toggleWiring rival := by
    rcases hRiv with h | h | h | ⟨r, hr, cut, hCut, w, hW, pp, pl, hEq⟩ | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨r, hr, cut, hCut, w, Nat.le_trans hW (by decide), pp, pl, hEq⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  rcases activeRival_fails_three .compositional true rival hRiv1 with h1 | h2 | h3
  · exact ⟨(false, false), h1⟩
  · exact ⟨(true, false), h2⟩
  · exact ⟨(false, true), h3⟩

def oneFifth : Rat :=
  { num := 1, den := 5, den_nz := by decide, reduced := by decide }

def cueHighProbSlice (δ : Rat) : HighProbSlice boolIface cueClass cueConstituents where
  Seed := Unit
  dist := diracUnit
  horizon := 3
  cutoff := 1
  freezeWindow := 1
  failBound := δ
  Goal := cueGoal
  envelope := cueEnvelope
  publicSolvers := cuePublicSolvers
  naiveWiring := toggleWiring
  candidate := ⟨fun _ => cueLearner, fun _ _ _ => 4⟩

private theorem cueHighProbSlice_valid (δ : Rat) (hPos : 0 < δ) (hSmall : δ ≤ oneFifth) :
    HighProbSliceMeets (cueHighProbSlice δ) ∧
    HighProbSliceBeatsRivals .compositional cueClass true cueConstituents (cueHighProbSlice δ) ∧
    HighProbSliceNonDecomposable cueClass cueConstituents (cueHighProbSlice δ) ∧
    ¬ HighProbFactorized cueClass cueConstituents cueGoal δ ∧
    HighProbSliceJointNonInterfering cueClass (cueHighProbSlice δ) := by
  have hLtOne : δ < 1 := rat_lt_of_le_of_lt hSmall (by decide)
  have hThree : δ + δ + δ < 1 := by
    have hSum : δ + δ + δ ≤ oneFifth + oneFifth + oneFifth :=
      rat_add_le_add (rat_add_le_add hSmall hSmall) hSmall
    have hThreeFifth : oneFifth + oneFifth + oneFifth < 1 := by
      rw [Rat.add_def, Rat.add_def]
      decide
    exact rat_lt_of_le_of_lt hSum hThreeFifth
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change diracUnit.failProb (fun _ =>
      ¬ cueGoal i (traceOf (cueWorld i) cueLearner (cueClass.start i))) ≤ δ
    have h0 : diracUnit.failProb (fun _ =>
        ¬ cueGoal i (traceOf (cueWorld i) cueLearner (cueClass.start i))) = 0 := by
      rw [← diracUnit.failProb_false]
      exact diracUnit.failProb_congr fun _ _ => ⟨fun h => h (cueLearner_meets i), False.elim⟩
    rw [h0]
    exact Rat.le_of_lt hPos
  · intro RivalSeed rivalDist rival hMix hMeets
    have hSum := rivalDist.failProb_union_three
      (fun s => ¬ cueGoal (false, false)
        (traceOf (cueWorld (false, false)) (rival s) (cueClass.start (false, false))))
      (fun s => ¬ cueGoal (true, false)
        (traceOf (cueWorld (true, false)) (rival s) (cueClass.start (true, false))))
      (fun s => ¬ cueGoal (false, true)
        (traceOf (cueWorld (false, true)) (rival s) (cueClass.start (false, true))))
      (fun s hs => activeRival_fails_three .compositional true (rival s) (hMix s hs))
    have hBound : rivalDist.failProb (fun s => ¬ cueGoal (false, false)
          (traceOf (cueWorld (false, false)) (rival s) (cueClass.start (false, false)))) +
        rivalDist.failProb (fun s => ¬ cueGoal (true, false)
          (traceOf (cueWorld (true, false)) (rival s) (cueClass.start (true, false)))) +
        rivalDist.failProb (fun s => ¬ cueGoal (false, true)
          (traceOf (cueWorld (false, true)) (rival s) (cueClass.start (false, true)))) ≤
        δ + δ + δ :=
      rat_add_le_add (rat_add_le_add (hMeets (false, false)) (hMeets (true, false)))
        (hMeets (false, true))
    exact rat_not_lt_of_ge (Rat.le_trans hSum hBound) hThree
  · intro hDecomp
    obtain ⟨RivalSeed, rivalDist, cover, hConst, hLe⟩ := hDecomp (false, true)
    change rivalDist.failProb (fun s =>
      ¬ cueGoal (false, true)
        (traceOf (cueWorld (false, true)) (cover s) (cueClass.start (false, true)))) ≤ δ at hLe
    have hOne : rivalDist.failProb (fun s =>
        ¬ cueGoal (false, true)
          (traceOf (cueWorld (false, true)) (cover s) (cueClass.start (false, true)))) = 1 := by
      rw [← rivalDist.failProb_true]
      refine rivalDist.failProb_congr fun s hs => ⟨fun _ => trivial, fun _ => ?_⟩
      obtain ⟨c, hc⟩ := hConst s hs
      rw [hc]
      exact constituent_fails_falseTrue c
    rw [hOne] at hLe
    exact rat_not_lt_of_ge hLe hLtOne
  · intro hFac
    obtain ⟨RivalSeed, rivalDist, rival, hFree, hMeets⟩ :=
      hFac.exists_experienceFree_mixture fun c => constAgent_experienceFree c
    have hSum := rivalDist.failProb_union_three
      (fun s => ¬ cueGoal (false, false)
        (traceOf (cueWorld (false, false)) (rival s) (cueClass.start (false, false))))
      (fun s => ¬ cueGoal (true, false)
        (traceOf (cueWorld (true, false)) (rival s) (cueClass.start (true, false))))
      (fun s => ¬ cueGoal (false, true)
        (traceOf (cueWorld (false, true)) (rival s) (cueClass.start (false, true))))
      (fun s hs => activeRival_fails_three .compositional true (rival s) (Or.inl (hFree s hs)))
    have hBound : rivalDist.failProb (fun s => ¬ cueGoal (false, false)
          (traceOf (cueWorld (false, false)) (rival s) (cueClass.start (false, false)))) +
        rivalDist.failProb (fun s => ¬ cueGoal (true, false)
          (traceOf (cueWorld (true, false)) (rival s) (cueClass.start (true, false)))) +
        rivalDist.failProb (fun s => ¬ cueGoal (false, true)
          (traceOf (cueWorld (false, true)) (rival s) (cueClass.start (false, true)))) ≤
        δ + δ + δ :=
      rat_add_le_add (rat_add_le_add (hMeets (false, false)) (hMeets (true, false)))
        (hMeets (false, true))
    exact rat_not_lt_of_ge (Rat.le_trans hSum hBound) hThree
  · intro π σ i
    change diracUnit.failProb (fun _ =>
      ¬ cueGoal i (jointTrace π σ (cueWorld i) cueLearner (cueClass.start i))) ≤ δ
    have h0 : diracUnit.failProb (fun _ =>
        ¬ cueGoal i (jointTrace π σ (cueWorld i) cueLearner (cueClass.start i))) = 0 := by
      rw [← diracUnit.failProb_false]
      exact diracUnit.failProb_congr fun _ _ =>
        ⟨fun h => h (cueLearner_jointNonInterfering π σ i), False.elim⟩
    rw [h0]
    exact Rat.le_of_lt hPos

def highProbBase : Evaluation :=
  { base with regime := .highProb (cueHighProbSlice oneFifth) }

theorem highProbBase_meets : frame2.Meets highProbBase := by
  have h := cueHighProbSlice_valid oneFifth (by decide) Rat.le_refl
  exact frame2_meets.mpr ⟨fun _ _ _ _ => rfl, ⟨by decide, by decide⟩,
    ⟨by decide, by decide, cueGoal_wellFormed⟩,
    fun _ => ⟨cueLearner_codecWithin, fun _ _ => Nat.le_refl 4⟩,
    h.1, h.2.1, fun _ => ⟨cueConstituents_distinct, toggleWiring_covers⟩,
    fun _ => h.2.2.1, fun _ => h.2.2.2.1, h.2.2.2.2⟩

def pacTaskBase : PacTask boolIface cueClass cueConstituents where
  maxFailBound := oneFifth
  slice δ _ _ := cueHighProbSlice δ

def pacBase : Evaluation :=
  { base with regime := .pacHighProb pacTaskBase }

theorem pacBase_meets : frame2.Meets pacBase := by
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl,
    fun _ _ _ => ⟨Nat.zero_lt_one, Nat.lt_succ_of_lt (Nat.lt_succ_self 1)⟩,
    ⟨by decide, by decide, fun _ _ _ => ⟨rfl, cueGoal_wellFormed⟩⟩,
    fun _ _ _ _ => ⟨cueLearner_codecWithin, fun _ _ => Nat.le_refl 4⟩,
    fun δ hPos hLe => (cueHighProbSlice_valid δ hPos hLe).1,
    fun δ hPos hLe => (cueHighProbSlice_valid δ hPos hLe).2.1,
    fun _ _ _ _ => ⟨cueConstituents_distinct, toggleWiring_covers⟩,
    fun _ δ hPos hLe => (cueHighProbSlice_valid δ hPos hLe).2.2.1,
    fun _ δ hPos hLe => (cueHighProbSlice_valid δ hPos hLe).2.2.2.1,
    fun δ hPos hLe => (cueHighProbSlice_valid δ hPos hLe).2.2.2.2⟩

noncomputable def cueRegret (idx : Bool × Bool) (h : Nat)
    (tr : Nat → (cueWorld idx).State × Bool) : Rat :=
  @ite _ (3 ≤ h ∧ ¬ cueGoal idx tr) (Classical.propDecidable _) 1 0

noncomputable def regretTask : RegretTask boolIface cueClass cueConstituents where
  Seed := Unit
  dist := diracUnit
  minHorizon := 3
  maxHorizon := 3
  cutoff := 1
  freezeWindow := 1
  regret := cueRegret
  bound _ := 0
  envelope := cueEnvelope
  publicSolvers := cuePublicSolvers
  naiveWiring := toggleWiring
  candidate := ⟨fun _ => cueLearner, fun _ _ _ => 4⟩

noncomputable def regretBase : Evaluation :=
  { base with regime := .expectedRegret regretTask }

theorem regretBase_meets : frame2.Meets regretBase := by
  have hRegNonneg : ∀ i h tr, 0 ≤ cueRegret i h tr := fun i h tr => by
    unfold cueRegret
    split <;> decide
  have hSumLower : ∀ {RivalSeed : Type} (rivalDist : SeedDist RivalSeed)
      (rival : RivalSeed → Agent boolIface),
      (∀ s ∈ rivalDist.support,
        IsActiveRival .compositional cueClass cueEnvelope 1 1 true cuePublicSolvers
          cueConstituents toggleWiring (rival s)) →
      1 ≤ rivalDist.expect (fun s => cueRegret (false, false) 3
            (traceOf (cueWorld (false, false)) (rival s) (cueClass.start (false, false)))) +
          rivalDist.expect (fun s => cueRegret (true, false) 3
            (traceOf (cueWorld (true, false)) (rival s) (cueClass.start (true, false)))) +
          rivalDist.expect (fun s => cueRegret (false, true) 3
            (traceOf (cueWorld (false, true)) (rival s) (cueClass.start (false, true)))) := by
    intro RivalSeed rivalDist rival hMix
    rw [← rivalDist.expect_add, ← rivalDist.expect_add, ← rivalDist.expect_const 1]
    refine rivalDist.expect_mono fun s hs => ?_
    rcases activeRival_fails_three .compositional true (rival s) (hMix s hs) with h1 | h2 | h3
    · have hc : cueRegret (false, false) 3
          (traceOf (cueWorld (false, false)) (rival s) (cueClass.start (false, false))) = 1 := by
        unfold cueRegret; simp [h1]
      rw [hc]
      have h0 : 0 ≤ cueRegret (true, false) 3
            (traceOf (cueWorld (true, false)) (rival s) (cueClass.start (true, false))) +
          cueRegret (false, true) 3
            (traceOf (cueWorld (false, true)) (rival s) (cueClass.start (false, true))) := by
        have := rat_add_le_add
          (hRegNonneg (true, false) 3
            (traceOf (cueWorld (true, false)) (rival s) (cueClass.start (true, false))))
          (hRegNonneg (false, true) 3
            (traceOf (cueWorld (false, true)) (rival s) (cueClass.start (false, true))))
        rwa [Rat.zero_add] at this
      rw [Rat.add_assoc]
      have := Rat.add_le_add_left (c := (1 : Rat)).mpr h0
      rwa [Rat.add_zero] at this
    · have hc : cueRegret (true, false) 3
          (traceOf (cueWorld (true, false)) (rival s) (cueClass.start (true, false))) = 1 := by
        unfold cueRegret; simp [h2]
      rw [hc]
      have h1' : 1 ≤ cueRegret (false, false) 3
            (traceOf (cueWorld (false, false)) (rival s) (cueClass.start (false, false))) + 1 := by
        have := Rat.add_le_add_right (c := (1 : Rat)).mpr
          (hRegNonneg (false, false) 3
            (traceOf (cueWorld (false, false)) (rival s) (cueClass.start (false, false))))
        rwa [Rat.zero_add] at this
      have h2' := Rat.add_le_add_left
        (c := cueRegret (false, false) 3
          (traceOf (cueWorld (false, false)) (rival s) (cueClass.start (false, false))) + 1).mpr
        (hRegNonneg (false, true) 3
          (traceOf (cueWorld (false, true)) (rival s) (cueClass.start (false, true))))
      rw [Rat.add_zero] at h2'
      exact Rat.le_trans h1' h2'
    · have hc : cueRegret (false, true) 3
          (traceOf (cueWorld (false, true)) (rival s) (cueClass.start (false, true))) = 1 := by
        unfold cueRegret; simp [h3]
      rw [hc]
      have h0 : 0 ≤ cueRegret (false, false) 3
            (traceOf (cueWorld (false, false)) (rival s) (cueClass.start (false, false))) +
          cueRegret (true, false) 3
            (traceOf (cueWorld (true, false)) (rival s) (cueClass.start (true, false))) := by
        have := rat_add_le_add
          (hRegNonneg (false, false) 3
            (traceOf (cueWorld (false, false)) (rival s) (cueClass.start (false, false))))
          (hRegNonneg (true, false) 3
            (traceOf (cueWorld (true, false)) (rival s) (cueClass.start (true, false))))
        rwa [Rat.zero_add] at this
      have := Rat.add_le_add_right (c := (1 : Rat)).mpr h0
      rwa [Rat.zero_add] at this
  refine frame2_meets.mpr ⟨fun _ _ _ _ => rfl, ⟨by decide, by decide, by decide⟩,
    ⟨hRegNonneg, ?_, ?_⟩,
    fun _ => ⟨cueLearner_codecWithin, fun _ _ => Nat.le_refl 4⟩,
    ?_, ?_, fun _ => ⟨cueConstituents_distinct, toggleWiring_covers⟩, ?_, ?_, ?_⟩
  · intro idx h hMin tr₁ tr₂ hEq
    change cueRegret idx h tr₁ = cueRegret idx h tr₂
    have hIff : cueGoal idx tr₁ ↔ cueGoal idx tr₂ :=
      ⟨cueGoal_wellFormed.1 idx tr₁ tr₂ fun t ht => hEq t (Nat.le_trans ht hMin),
       cueGoal_wellFormed.1 idx tr₂ tr₁ fun t ht => (hEq t (Nat.le_trans ht hMin)).symm⟩
    unfold cueRegret
    by_cases hg : cueGoal idx tr₁
    · have hg2 := hIff.mp hg
      simp [hg, hg2]
    · have hg2 : ¬ cueGoal idx tr₂ := fun h2 => hg (hIff.mpr h2)
      simp [hg, hg2]
  · intro i₁ i₂ hw hs _ _
    have hi := cueWorld_inj hw hs
    subst hi
    rfl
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
    have h1 := hSumLower rivalDist rival hMix
    have h2 : rivalDist.expect (fun s => cueRegret (false, false) 3
            (traceOf (cueWorld (false, false)) (rival s) (cueClass.start (false, false)))) +
          rivalDist.expect (fun s => cueRegret (true, false) 3
            (traceOf (cueWorld (true, false)) (rival s) (cueClass.start (true, false)))) +
          rivalDist.expect (fun s => cueRegret (false, true) 3
            (traceOf (cueWorld (false, true)) (rival s) (cueClass.start (false, true)))) ≤ 0 := by
      have hB := rat_add_le_add
        (rat_add_le_add (hMeets (false, false) 3 (by decide) (by decide))
          (hMeets (true, false) 3 (by decide) (by decide)))
        (hMeets (false, true) 3 (by decide) (by decide))
      have hZero : regretTask.bound 3 + regretTask.bound 3 + regretTask.bound 3 = 0 := by
        change (0 : Rat) + 0 + 0 = 0
        simp [Rat.add_zero]
      rwa [hZero] at hB
    exact absurd (Rat.le_trans h1 h2) (by decide)
  · intro _ hDecomp
    obtain ⟨RivalSeed, rivalDist, cover, hConst, hLe⟩ := hDecomp (false, true)
    have h0 := hLe 3 (by decide) (by decide)
    change rivalDist.expect (fun s =>
      cueRegret (false, true) 3
        (traceOf (cueWorld (false, true)) (cover s) (cueClass.start (false, true)))) ≤ 0 at h0
    have h1 : rivalDist.expect (fun s =>
        cueRegret (false, true) 3
          (traceOf (cueWorld (false, true)) (cover s) (cueClass.start (false, true)))) = 1 := by
      rw [← rivalDist.expect_const 1]
      refine rivalDist.expect_congr fun s hs => ?_
      obtain ⟨c, hc⟩ := hConst s hs
      let c' : Bool := c
      have hc' : cover s = cueConstituents.agent c' := hc
      rw [hc']
      unfold cueRegret
      have hF := constituent_fails_falseTrue c'
      simp only [Nat.le_refl, hF, not_false_eq_true, and_self, ite_true]
    rw [h1] at h0
    exact absurd h0 (by decide)
  · intro _ hFac
    obtain ⟨RivalSeed, rivalDist, rival, hFree, hMeets⟩ :=
      hFac.exists_experienceFree_mixture fun c => constAgent_experienceFree c
    have h1 := hSumLower rivalDist rival fun s hs => Or.inl (hFree s hs)
    have h2 : rivalDist.expect (fun s => cueRegret (false, false) 3
            (traceOf (cueWorld (false, false)) (rival s) (cueClass.start (false, false)))) +
          rivalDist.expect (fun s => cueRegret (true, false) 3
            (traceOf (cueWorld (true, false)) (rival s) (cueClass.start (true, false)))) +
          rivalDist.expect (fun s => cueRegret (false, true) 3
            (traceOf (cueWorld (false, true)) (rival s) (cueClass.start (false, true)))) ≤ 0 := by
      have hB := rat_add_le_add
        (rat_add_le_add (hMeets (false, false) 3 (by decide) (by decide))
          (hMeets (true, false) 3 (by decide) (by decide)))
        (hMeets (false, true) 3 (by decide) (by decide))
      have hZero : regretTask.bound 3 + regretTask.bound 3 + regretTask.bound 3 = 0 := by
        change (0 : Rat) + 0 + 0 = 0
        simp [Rat.add_zero]
      rwa [hZero] at hB
    exact absurd (Rat.le_trans h1 h2) (by decide)
  · intro π σ i h _
    let π' : Bijection Bool := π
    let σ' : Bijection Bool := σ
    let i' : Bool × Bool := i
    change diracUnit.expect (fun _ =>
      cueRegret i' h (jointTrace π' σ' (cueWorld i') cueLearner (cueClass.start i'))) ≤ 0
    have h0 : diracUnit.expect (fun _ =>
        cueRegret i' h (jointTrace π' σ' (cueWorld i') cueLearner (cueClass.start i'))) = 0 := by
      rw [← diracUnit.expect_const 0]
      exact diracUnit.expect_congr fun _ _ => by
        unfold cueRegret
        have hM := cueLearner_jointNonInterfering π' σ' i'
        simp only [hM, not_true_eq_false, and_false, ite_false]
    rw [h0]
    exact Rat.le_refl

theorem hookOverwritesMemory_fails : ¬ frame2.Meets hookOverwritesMemory := fun h => by
  have h0 := (frame2_meets.mp h).1 (false, false) cueLearner
    (cueClass.start (false, false)) cueLearner.initial
  exact absurd (congrArg (fun x => x.1.1.val) h0) (by decide)

def rulesOutStoreOverwriteHook : Consequence Evaluation :=
  ⟨"the evaluation hookOverwritesMemory, whose harness overwrites agent memory instead of running \
    the outer closed loop, is ruled out", .entailment, fun w => w ≠ hookOverwritesMemory⟩

theorem rulesOutStoreOverwriteHook_holds : rulesOutStoreOverwriteHook.HoldsOf frame2 :=
  fun _ hw he => hookOverwritesMemory_fails (he ▸ hw)

theorem zeroCutoff_fails : ¬ frame2.Meets zeroCutoff := fun h =>
  Nat.lt_irrefl 0 (frame2_meets.mp h).2.1.1

def rulesOutZeroCutoff : Consequence Evaluation :=
  ⟨"the evaluation zeroCutoff, whose freeze cutoff is zero, is ruled out", .entailment,
    fun w => w ≠ zeroCutoff⟩

theorem rulesOutZeroCutoff_holds : rulesOutZeroCutoff.HoldsOf frame2 :=
  fun _ hw he => zeroCutoff_fails (he ▸ hw)

theorem overWorkBudget_fails : ¬ frame2.Meets overWorkBudget := fun h =>
  absurd (((frame2_meets.mp h).2.2.2.1 ()).2 cueLearner.initial ⟨false, (), false, ()⟩) (by decide)

def rulesOutOverWorkBudget : Consequence Evaluation :=
  ⟨"the evaluation overWorkBudget, whose candidate exceeds the step-work envelope, is ruled out",
    .entailment, fun w => w ≠ overWorkBudget⟩

theorem rulesOutOverWorkBudget_holds : rulesOutOverWorkBudget.HoldsOf frame2 :=
  fun _ hw he => overWorkBudget_fails (he ▸ hw)

theorem disjointUnionEval_fails : ¬ frame2.Meets disjointUnionEval := fun h =>
  (frame2_meets.mp h).2.2.2.2.2.2.2.1 rfl
    ⟨fun idx => idx.1, fun ⟨arm, _⟩ => by cases arm <;> rfl⟩

def rulesOutDisjointUnionCover : Consequence Evaluation :=
  ⟨"the compositional evaluation disjointUnionEval, whose task is covered per world by the \
    constituents, is ruled out", .entailment, fun w => w ≠ disjointUnionEval⟩

theorem rulesOutDisjointUnionCover_holds : rulesOutDisjointUnionCover.HoldsOf frame2 :=
  fun _ hw he => disjointUnionEval_fails (he ▸ hw)

theorem singleChannelEval_fails : ¬ frame2.Meets singleChannelEval := fun h =>
  (frame2_meets.mp h).2.2.2.2.2.2.2.2.1 rfl singleChannelEval_factorized

def rulesOutFactorizedTask : Consequence Evaluation :=
  ⟨"the compositional evaluation singleChannelEval, whose task admits a parallel-channel \
    factorization over constituents, is ruled out", .entailment, fun w => w ≠ singleChannelEval⟩

theorem rulesOutFactorizedTask_holds : rulesOutFactorizedTask.HoldsOf frame2 :=
  fun _ hw he => singleChannelEval_fails (he ▸ hw)

theorem obsBiasedEval_fails : ¬ frame2.Meets obsBiasedEval := fun h => by
  have hBad := (frame2_meets.mp h).2.2.2.2.2.2.2.2.2 (Bijection.id Bool) boolSwap () (false, false)
  exact absurd hBad.2 (by decide)

def rulesOutObsBiasedLearner : Consequence Evaluation :=
  ⟨"the evaluation obsBiasedEval, whose learner meets the unpermuted task and all external rivals \
    yet fails under observation relabeling, is ruled out", .entailment,
    fun w => w ≠ obsBiasedEval⟩

theorem rulesOutObsBiasedLearner_holds : rulesOutObsBiasedLearner.HoldsOf frame2 :=
  fun _ hw he => obsBiasedEval_fails (he ▸ hw)

def monolithicScopeAllowed : Consequence Evaluation :=
  ⟨"an evaluation in monolithic Track-B scope meets the record", .possibility,
    fun w => w.scope = .monolithicTrackB⟩

theorem monolithicScopeAllowed_holds : monolithicScopeAllowed.HoldsOf frame2 :=
  ⟨monolithicBase, monolithicBase_meets, rfl⟩

def highProbRegimeAllowed : Consequence Evaluation :=
  ⟨"an evaluation in the fixed-tolerance high-probability regime meets the record", .possibility,
    fun w => match w.regime with | .highProb _ => True | _ => False⟩

theorem highProbRegimeAllowed_holds : highProbRegimeAllowed.HoldsOf frame2 :=
  ⟨highProbBase, highProbBase_meets, trivial⟩

def pacRegimeAllowed : Consequence Evaluation :=
  ⟨"an evaluation in the delta-indexed PAC high-probability regime meets the record", .possibility,
    fun w => match w.regime with | .pacHighProb _ => True | _ => False⟩

theorem pacRegimeAllowed_holds : pacRegimeAllowed.HoldsOf frame2 :=
  ⟨pacBase, pacBase_meets, trivial⟩

def expectedRegretRegimeAllowed : Consequence Evaluation :=
  ⟨"an evaluation in the finite-time expected-regret regime meets the record", .possibility,
    fun w => match w.regime with | .expectedRegret _ => True | _ => False⟩

theorem expectedRegretRegimeAllowed_holds : expectedRegretRegimeAllowed.HoldsOf frame2 :=
  ⟨regretBase, regretBase_meets, trivial⟩

def nonPerceivingModeAllowed : Consequence Evaluation :=
  ⟨"an evaluation with requirePerceiving set to false meets the record", .possibility,
    fun w => w.requirePerceiving = false⟩

theorem nonPerceivingModeAllowed_holds : nonPerceivingModeAllowed.HoldsOf frame2 :=
  ⟨nonPerceivingBase, nonPerceivingBase_meets, rfl⟩

def zeroFreezeWindowAllowed : Consequence Evaluation :=
  ⟨"an evaluation whose freeze window is zero meets the record", .possibility,
    fun w => match w.regime with | .deterministic t => t.freezeWindow = 0 | _ => False⟩

theorem zeroFreezeWindowAllowed_holds : zeroFreezeWindowAllowed.HoldsOf frame2 :=
  ⟨zeroFreezeBase, zeroFreezeBase_meets, rfl⟩

def oneShotFlipBool : Agent boolIface where
  Memory := Bool
  initial := true
  act m _ := (m, false)
  legal _ _ := trivial

def statefulConstituents : Constituents boolIface where
  Id := Bool
  agent b := if b then oneShotFlipBool else constAgent false

def statefulToggleWiring : NaiveWiring boolIface statefulConstituents where
  Params := Unit
  Admissible _ := True
  members _ := [false, true]
  wire _ f :=
    { Memory := Bool × (f false (.head _)).Memory × (f true (.tail _ (.head _))).Memory
      initial := (false, (f false (.head _)).initial, (f true (.tail _ (.head _))).initial)
      act m p :=
        let o0 := (f false (.head _)).act m.2.1 p
        let o1 := (f true (.tail _ (.head _))).act m.2.2 p
        (if m.1 then o1.1 else o0.1, (!m.1, o0.2, o1.2))
      legal _ _ := trivial }

def selectedOnlyRouterEval : Evaluation where
  iface := boolIface
  scope := .compositional
  family := cueClass
  requirePerceiving := false
  constituents := statefulConstituents
  harnessStep i A s m := closedLoopStep (cueClass.world i) A s m
  regime := .deterministic
    { Seed := Unit
      horizon := 3
      cutoff := 1
      freezeWindow := 0
      Goal := fun idx tr => (tr 2).2 = idx.1
      envelope := cueEnvelope
      publicSolvers := cuePublicSolvers
      naiveWiring := statefulToggleWiring
      candidate := ⟨fun _ => cueLearner, fun _ _ _ => 4⟩ }

def selectedOnlyRoute (step : Nat) (p : Percept boolIface) : Fin 2 :=
  let rew : Bool := p.reward
  if (step = 1 ∧ rew = true) ∨ step = 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩

def selectedOnlyRouter : Agent boolIface :=
  uncoupledRouterK (k := 2)
    (fun j => statefulConstituents.agent (decide (j.val = 1)))
    (fun _ => Bool) (fun _ a => a)
    (fun j step p => decide (selectedOnlyRoute step p = j))
    (fun step p acts => acts (selectedOnlyRoute step p))
    (fun _ _ _ => trivial)

theorem selectedOnlyRouter_isUncoupled :
    IsUncoupledRouter statefulConstituents selectedOnlyRouter :=
  ⟨2, fun j => decide (j.val = 1), fun _ => Bool, fun _ a => a,
    fun j step p => decide (selectedOnlyRoute step p = j),
    fun step p acts => acts (selectedOnlyRoute step p),
    fun _ _ _ => trivial, rfl⟩

theorem selectedOnlyRouter_solves (idx : Bool × Bool) :
    (traceOf (cueWorld idx) selectedOnlyRouter (cueClass.start idx) 2).2 = idx.1 := by
  obtain ⟨arm, flip⟩ := idx
  cases arm <;> cases flip <;> rfl

private theorem experienceFree_fails_arm {R : Agent boolIface} (hFree : ExperienceFree R) :
    ∃ idx : cueClass.Index,
      ¬ ((traceOf (cueWorld idx) R (cueClass.start idx) 2).2 = idx.1) := by
  obtain ⟨adv, hAdv⟩ := hFree
  have hMem : ∀ idx, memoryAt (cueWorld idx) R (cueClass.start idx) 2 = adv (adv R.initial) :=
    fun idx => by simp only [memoryAt, run, closedLoopStep, hAdv]
  have hAct2 : actionAt (cueWorld (false, false)) R (cueClass.start (false, false)) 2 =
      actionAt (cueWorld (true, false)) R (cueClass.start (true, false)) 2 := by
    simp only [actionAt, hMem, cueWorld_percept_two]
  cases hA : actionAt (cueWorld (false, false)) R (cueClass.start (false, false)) 2
  · exact ⟨(true, false), fun hMet => Bool.noConfusion ((hA.symm.trans hAct2).trans hMet)⟩
  · exact ⟨(false, false), fun hMet => Bool.noConfusion (hA.symm.trans hMet)⟩

theorem selectedOnlyRouterEval_clocked_fail :
    ∀ (k : Nat) (member : Fin k → statefulConstituents.Id)
      (ActChan : Fin k → Type) (actProj : (j : Fin k) → boolIface.Act → ActChan j)
      (clockedGate : Fin k → Nat → Bool)
      (combine : Nat → Percept boolIface → ((j : Fin k) → ActChan j) → boolIface.Act)
      (combineLegal : ∀ step p acts, boolIface.legal p.available (combine step p acts)),
      ∃ idx : cueClass.Index,
        ¬ ((traceOf (cueWorld idx)
            (uncoupledRouterK (fun j => statefulConstituents.agent (member j))
              ActChan actProj (fun j step _ => clockedGate j step) combine combineLegal)
            (cueClass.start idx) 2).2 = idx.1) := by
  intro k member ActChan actProj clockedGate combine combineLegal
  have hAllFree : ∀ j : Fin k, ExperienceFree (statefulConstituents.agent (member j)) := by
    intro j
    cases member j
    · exact ⟨id, fun _ _ => rfl⟩
    · exact ⟨fun _ => false, fun _ _ => rfl⟩
  exact experienceFree_fails_arm
    (uncoupledRouterK_clocked_experienceFree
      (fun j => statefulConstituents.agent (member j))
      ActChan actProj clockedGate combine combineLegal hAllFree)

theorem selectedOnlyRouterEval_fails : ¬ frame2.Meets selectedOnlyRouterEval := by
  intro hm
  have hBeats := (frame2_meets.mp hm).2.2.2.2.2.1
  obtain ⟨idx, hFail⟩ := hBeats selectedOnlyRouter
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨rfl, selectedOnlyRouter_isUncoupled⟩)))))))
  exact hFail (selectedOnlyRouter_solves idx)

def rulesOutSelectedOnlyRouter : Consequence Evaluation :=
  ⟨"the compositional evaluation selectedOnlyRouterEval, solved by a percept-gated selectedOnly \
    uncoupled router over stateful experience-free constituents though by no clocked-gate router, \
    is ruled out", .entailment, fun w => w ≠ selectedOnlyRouterEval⟩

theorem rulesOutSelectedOnlyRouter_holds : rulesOutSelectedOnlyRouter.HoldsOf frame2 :=
  fun _ hw he => selectedOnlyRouterEval_fails (he ▸ hw)

def frame2Explained : Explanation frame2 where
  shape :=
    { requires := "Nothing of its own: the subject is one Frame-2 evaluation bundling an \
        interface, a scope, a world class, a perception flag, contract-owned constituents, \
        a harness step, and one of the four declared regimes, declared a plain value."
      rulesOut := "Nothing of its own."
      allows := "Any evaluation structure value that meets all ten properties."
      freedom := "Two evaluations meeting the record may differ in everything the properties leave \
        open: the interface, world class, scope, regime, budgets, horizon, cutoff, freeze window, \
        constituents, public solvers, naive wiring, and candidate." }
  dom := []
  props := [
    { requires := "For every world in the class, every agent on the interface, every state, and \
        every agent memory, the harness step equals the outer closed-loop step (percept to agent \
        act to world step and agent next memory)."
      rulesOut := "Any harness step that tampers with world state, injects actions, or overwrites \
        agent memory through an internal hook."
      allows := "Any outer closed-loop execution over the interface and world class."
      freedom := "Nothing about the harness step once the world class and agent are fixed." },
    { requires := "Every active regime slice has a strictly positive freeze cutoff strictly less \
        than its horizon, and expected regret additionally has minHorizon at most maxHorizon."
      rulesOut := "Zero cutoff, cutoff at or beyond horizon, or expected regret with minHorizon \
        exceeding maxHorizon."
      allows := "Any strictly positive cutoff before the horizon, and any freeze window including \
        zero."
      freedom := "The exact positive cutoff, horizon, and freeze window values." },
    { requires := "Deterministic tasks have a nonempty seed type and a prefix-bounded \
        world-consistent goal; high-probability slices have 0 < failBound < 1 and a prefix-bounded \
        world-consistent goal; PAC tasks have 0 < maxFailBound < 1 and, for every 0 < δ ≤ \
        maxFailBound, a slice with failBound = δ and prefix-bounded world-consistent goal; \
        expected-regret tasks have nonnegative, horizon-prefix-determined, world-consistent regret."
      rulesOut := "Empty deterministic seed types, trivial fail bounds outside (0, 1), goals or \
        regrets that look past the horizon or disagree on identical worlds, PAC slices whose \
        failBound differs from δ, or negative regret."
      allows := "Any valid parameters within these bounds in any of the four regimes."
      freedom := "The exact seed type, finite seed distribution, goal or regret formula, and \
        tolerance parameters." },
    { requires := "For every seed in every active regime slice, the candidate agent has a \
        canonical round-tripping memory codec within the contract's byte, encode-work, \
        decode-work, and memory bounds (with codec maxBytes at most its memory bound), and its \
        per-step work is at most maxWorkPerStep for every memory and percept."
      rulesOut := "Any candidate lacking a bounded exact memory codec within the contract envelope \
        or exceeding the per-step work bound on any seed, memory, or percept."
      allows := "Any bounded memory codec and step-work accounting fitting inside the envelope."
      freedom := "How much slack remains below the envelope bounds and which codec witnesses the \
        bound." },
    { requires := "The candidate meets the task across every world of the class in its declared \
        regime: deterministic goal for every seed and world; high-probability failure probability \
        at most failBound on every world; PAC failure probability at most δ on every world for \
        every 0 < δ ≤ maxFailBound; or expected regret at most bound h on every world for every \
        horizon h ≥ minHorizon."
      rulesOut := "Any candidate that fails the task on any world of the class in its declared \
        regime."
      allows := "Any candidate meeting the task in the declared regime, including deterministic \
        worlds as a ladder stepping stone."
      freedom := "How the candidate solves the task." },
    { requires := "Every active external rival — experience-free, reactive, reward/signal-only \
        when requirePerceiving is true, CodecWithin-bounded agents externally frozen by the \
        harness at ≤ cutoff with a ≤ freezeWindow sliding percept window (freeze clock outside \
        CodecWithin), admissible publicSolvers, and in compositional scope also constituents, \
        admissible naiveWiring, and uncoupled constituent routers — fails to meet the task; and in \
        stochastic regimes every cross-class union rival mixture over arbitrary finite seed \
        distributions fails to meet the task."
      rulesOut := "Any task solvable by any active external rival class or, in stochastic regimes, \
        by any cross-class finite mixture of active rivals."
      allows := "Leaving reward/signal-only rivals inactive when requirePerceiving is false, \
        leaving compositional rival classes inactive in monolithicTrackB scope, and allowing empty \
        publicSolvers when no public solver is marked admissible."
      freedom := "Which worlds witness each rival's failure." },
    { requires := "When scope is compositional, every active regime slice supplies at least two \
        behaviorally distinct constituents within the horizon and an admissible extensional naive \
        wiring whose members include at least two behaviorally distinct constituents on each of \
        which the wiring genuinely depends via a CodecWithin-bounded substitute."
      rulesOut := "Compositional evaluations with fewer than two behaviorally distinct \
        constituents, or without an admissible extensional naive wiring genuinely depending on at \
        least two behaviorally distinct constituents."
      allows := "Monolithic Track-B evaluations with arbitrary constituents and naive wiring."
      freedom := "Which constituents and wiring parameters witness the compositional baselines." },
    { requires := "When scope is compositional, no per-world disjoint-union cover by constituents \
        (deterministic assignment or per-world finite constituent mixtures in stochastic regimes) \
        meets the task across all worlds."
      rulesOut := "Compositional tasks solvable by picking a separate constituent or constituent \
        mixture for each world."
      allows := "Monolithic Track-B tasks without compositional non-decomposability."
      freedom := "Which world refuses constituent coverage." },
    { requires := "When scope is compositional, no reachable admissible-action parallel-channel \
        factorization over constituents (deterministic or over an arbitrary finite seed \
        distribution in stochastic regimes) solves or bounds the task."
      rulesOut := "Compositional tasks that factor into non-interfering parallel channels solvable \
        by constituents."
      allows := "Monolithic Track-B tasks without compositional non-factorization."
      freedom := "Why parallel-channel factorization fails." },
    { requires := "For every action bijection and every interface observation relabeling, the \
        candidate still meets the task under the jointly permuted and relabeled closed-loop trace \
        in its declared regime."
      rulesOut := "Any candidate whose success depends on action numbering or observation/signal \
        label identities."
      allows := "Any equivariant or symmetry-resilient candidate meeting the task under all joint \
        action permutations and observation relabelings."
      freedom := "How the candidate achieves invariance across joint symmetries." }]
  vocab := [
    { requires := "The evaluation's harnessStep equals closedLoopStep for every world, agent, \
        state, and memory."
      rulesOut := "Any harnessStep that deviates from closedLoopStep."
      allows := "Exactly the outer closed-loop transition."
      freedom := "None of its own: it is a definition used in the properties." },
    { requires := "The agent admits a canonical round-tripping MemoryCodec whose byte, encode, \
        decode, and memory bounds fit inside the ResourceEnvelope with maxBytes ≤ memoryBoundBytes."
      rulesOut := "Agents without a bounded exact memory codec fitting the envelope."
      allows := "Any agent with at least one MemoryCodec fitting the envelope."
      freedom := "Which codec witnesses the bound." },
    { requires := "The agent's next memory depends only on its previous memory and never on the \
        percept."
      rulesOut := "Agents whose memory update varies with percepts."
      allows := "Clocked or stateless open-loop memory updates."
      freedom := "The action function and memory-advance function." },
    { requires := "The agent's action depends only on the current percept and never on memory."
      rulesOut := "Agents whose action varies with memory."
      allows := "Stateless or memory-ignoring policies."
      freedom := "The memory-update function and percept-to-action policy." },
    { requires := "There is a shadow agent whose response depends only on reward, mask, and \
        signal history and whose traces on the world class match the agent's traces at every step."
      rulesOut := "Agents whose behavior on the world class genuinely depends on observations."
      allows := "Agents observationally equivalent on the class to a reward/signal-only shadow."
      freedom := "How the shadow agent is implemented internally." },
    { requires := "The agent equals an uncoupledRouterK routing actions from finitely many \
        independently-stepped constituents via clocked or percept-gated step gates (including \
        selectedOnly constituent pausing) and a legal combiner."
      rulesOut := "Agents that couple constituent memories or do not factor as uncoupledRouterK."
      allows := "Any clocked, percept-routed, or percept-gated (selectedOnly) uncoupled \
        combination of constituents."
      freedom := "The number of channels, clocked or percept-gated stepping schedule, projections, \
        and legal combiner." }]
  restatement := .confirmed (.of "owner")
  consequences := [
    ⟨runIsOuterClosedLoop, runIsOuterClosedLoop_holds,
      { requires := "Every agent evaluated by the harness follows the exact outer closed-loop run \
          and trace at every step."
        rulesOut := "Any deviation between harness execution and outer closed-loop execution."
        allows := "Nothing more."
        freedom := "Nothing of its own." }, .derived⟩,
    ⟨worldClassHasAtLeastTwoWorlds, worldClassHasAtLeastTwoWorlds_holds,
      { requires := "Every evaluation meeting the record has at least two distinct worlds in its \
          world class."
        rulesOut := "Empty or single-world classes, which a clocked experience-free replay can \
          always match."
        allows := "Any world class with two or more distinct worlds."
        freedom := "How many worlds beyond two the class contains." }, .derived⟩,
    ⟨envelopeRequiresPositiveBytes, envelopeRequiresPositiveBytes_holds,
      { requires := "Every active regime slice has a strictly positive maxBytes envelope."
        rulesOut := "Zero-byte memory envelopes, which force subsingleton memory and make every \
          candidate experience-free and reactive."
        allows := "Any positive byte budget."
        freedom := "How many positive bytes the envelope permits." }, .derived⟩,
    ⟨candidateNotActiveRival, candidateNotActiveRival_holds,
      { requires := "No candidate meeting the record can belong to any active external rival class \
          or have all in-support seeds belong to active external rival classes."
        rulesOut := "Experience-free, reactive, reward-only (when requirePerceiving is true), \
          externally frozen, public-solver, or compositional-baseline candidates."
        allows := "Any candidate genuinely outside the active rival classes."
        freedom := "Nothing of its own." }, .derived⟩,
    ⟨compositionalRequiresDistinctConstituents, compositionalRequiresDistinctConstituents_holds,
      { requires := "Every compositional evaluation provides at least two distinct constituent \
          identifiers."
        rulesOut := "Compositional evaluations with zero or one constituent."
        allows := "Monolithic Track-B evaluations with any constituent type."
        freedom := "How many constituents beyond two are supplied." }, .derived⟩,
    ⟨rulesOutStoreOverwriteHook, rulesOutStoreOverwriteHook_holds,
      { requires := "The evaluation hookOverwritesMemory, which resets memory in harnessStep, does \
          not meet the record."
        rulesOut := "That evaluation; base, which runs closedLoopStep directly, meets the record \
          (base_meets)."
        allows := "Nothing more."
        freedom := "Everything except being that evaluation." }, .derived⟩,
    ⟨rulesOutZeroCutoff, rulesOutZeroCutoff_holds,
      { requires := "The evaluation zeroCutoff, whose freeze cutoff is 0, does not meet the \
          record."
        rulesOut := "That evaluation; base with cutoff 1 meets the record (base_meets)."
        allows := "Nothing more."
        freedom := "Everything except being that evaluation." }, .derived⟩,
    ⟨rulesOutOverWorkBudget, rulesOutOverWorkBudget_holds,
      { requires := "The evaluation overWorkBudget, whose stepWork exceeds maxWorkPerStep, does \
          not meet the record."
        rulesOut := "That evaluation; base with stepWork 4 ≤ 4 meets the record (base_meets)."
        allows := "Nothing more."
        freedom := "Everything except being that evaluation." }, .derived⟩,
    ⟨rulesOutDisjointUnionCover, rulesOutDisjointUnionCover_holds,
      { requires := "The compositional evaluation disjointUnionEval, whose task is solved per \
          world by constituents, does not meet the record."
        rulesOut := "That evaluation; base meets the record (base_meets)."
        allows := "Nothing more."
        freedom := "Everything except being that evaluation." }, .derived⟩,
    ⟨rulesOutFactorizedTask, rulesOutFactorizedTask_holds,
      { requires := "The compositional evaluation singleChannelEval, whose task factors into a \
          parallel channel over constituents, does not meet the record."
        rulesOut := "That evaluation; base meets the record (base_meets)."
        allows := "Nothing more."
        freedom := "Everything except being that evaluation." }, .derived⟩,
    ⟨rulesOutSelectedOnlyRouter, rulesOutSelectedOnlyRouter_holds,
      { requires := "The compositional evaluation selectedOnlyRouterEval, solved by a \
          percept-gated selectedOnly uncoupled router over stateful experience-free constituents \
          though by no clocked-gate router, does not meet the record."
        rulesOut := "That evaluation; base with stateless constituents meets the record \
          (base_meets)."
        allows := "Nothing more."
        freedom := "Everything except being that evaluation." }, .derived⟩,
    ⟨rulesOutObsBiasedLearner, rulesOutObsBiasedLearner_holds,
      { requires := "The evaluation obsBiasedEval, whose learner meets the unpermuted task and \
          all external rivals yet fails under observation relabeling, does not meet the record."
        rulesOut := "That evaluation; base with equivariant cueLearner meets the record \
          (base_meets)."
        allows := "Nothing more."
        freedom := "Everything except being that evaluation." }, .derived⟩,
    ⟨monolithicScopeAllowed, monolithicScopeAllowed_holds,
      { requires := "Some evaluation with scope = monolithicTrackB meets the record \
          (monolithicBase_meets)."
        rulesOut := "Nothing."
        allows := "Monolithic Track-B evaluations alongside compositional ones."
        freedom := "Which scope an evaluation declares." }, .derived⟩,
    ⟨highProbRegimeAllowed, highProbRegimeAllowed_holds,
      { requires := "Some fixed-tolerance high-probability evaluation meets the record \
          (highProbBase_meets)."
        rulesOut := "Nothing."
        allows := "Fixed-tolerance high-probability evaluations."
        freedom := "Which of the four regimes an evaluation declares." }, .derived⟩,
    ⟨pacRegimeAllowed, pacRegimeAllowed_holds,
      { requires := "Some delta-indexed PAC high-probability evaluation meets the record \
          (pacBase_meets)."
        rulesOut := "Nothing."
        allows := "Delta-indexed PAC evaluations."
        freedom := "Which of the four regimes an evaluation declares." }, .derived⟩,
    ⟨expectedRegretRegimeAllowed, expectedRegretRegimeAllowed_holds,
      { requires := "Some finite-time expected-regret evaluation meets the record \
          (regretBase_meets)."
        rulesOut := "Nothing."
        allows := "Finite-time expected-regret evaluations."
        freedom := "Which of the four regimes an evaluation declares." }, .derived⟩,
    ⟨nonPerceivingModeAllowed, nonPerceivingModeAllowed_holds,
      { requires := "Some evaluation with requirePerceiving = false meets the record \
          (nonPerceivingBase_meets)."
        rulesOut := "Nothing."
        allows := "Tasks that do not activate the reward/signal-only rival class."
        freedom := "Whether requirePerceiving is enabled." }, .derived⟩,
    ⟨zeroFreezeWindowAllowed, zeroFreezeWindowAllowed_holds,
      { requires := "Some evaluation with freezeWindow = 0 meets the record \
          (zeroFreezeBase_meets)."
        rulesOut := "Nothing."
        allows := "Zero-window external freezing alongside positive windows."
        freedom := "The freeze window length." }, .derived⟩]

end AcornVerif.Intent.Frame2
