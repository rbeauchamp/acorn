module

public import AcornVerif.Intent.OneStreamConsequences
public import AcornVerif.Intent.OneStreamBlindCases
public import AcornVerif.Intent.OneStreamBlindReading24

@[expose] public section

namespace AcornVerif.Intent.OneStream.Compare24

open LeanIntent WorldInterface AcornVerif.Intent.OneStream BlindReading24

theorem blindLearnCount_eq_learnCount : ∀ us : List Update, blindLearnCount us = learnCount us
  | [] => rfl
  | .learn d :: rest => by
    simp only [blindLearnCount, learnCount_cons_learn, blindLearnCount_eq_learnCount rest]
  | .plan :: rest => by
    simp only [blindLearnCount, learnCount_cons_plan, blindLearnCount_eq_learnCount rest]
  | .reset :: rest => by
    simp only [blindLearnCount, learnCount_cons_reset, blindLearnCount_eq_learnCount rest]
  | .other :: rest => by
    simp only [blindLearnCount, learnCount_cons_other, blindLearnCount_eq_learnCount rest]

theorem learnsOnArrival_iff_blind {w : Learner} :
    learnsOnArrival.holds w ↔
      blindLearnsOnlyFromArrivingStream.holds w ∧ blindLearnsAtMostOncePerStep.holds w := by
  constructor
  · intro h
    refine ⟨fun ins t s m ht d hd => (h ins t s m ht).2 d hd, fun ins t s m ht => ?_⟩
    rw [blindLearnCount_eq_learnCount]
    exact (h ins t s m ht).1
  · intro ⟨hArr, hOnce⟩ ins t s m ht
    refine ⟨?_, hArr ins t s m ht⟩
    rw [← blindLearnCount_eq_learnCount]
    exact hOnce ins t s m ht

theorem oneStream24Blind_meets {w : Learner} :
    oneStream24Blind.Meets w ↔
      blindConsumesArrivingExperience.holds w ∧
      blindLearnsOnlyFromArrivingStream.holds w ∧
      blindLearnsAtMostOncePerStep.holds w ∧
      blindBoundedStepWork.holds w ∧
      blindBoundedMemory.holds w ∧
      blindUniformLearning.holds w ∧
      blindUniformPlanning.holds w ∧
      blindNoExternalMemoryReset.holds w ∧
      blindNoInternalReset.holds w ∧
      blindResumePreservesMemory.holds w := by
  constructor
  · intro hm
    have h := hm.2
    exact ⟨h _ (by simp [oneStream24Blind]), h _ (by simp [oneStream24Blind]),
      h _ (by simp [oneStream24Blind]), h _ (by simp [oneStream24Blind]),
      h _ (by simp [oneStream24Blind]), h _ (by simp [oneStream24Blind]),
      h _ (by simp [oneStream24Blind]), h _ (by simp [oneStream24Blind]),
      h _ (by simp [oneStream24Blind]), h _ (by simp [oneStream24Blind])⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨(fun d hd => nomatch hd), fun p hp => ?_⟩
    simp only [oneStream24Blind, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
    · exact h10

theorem mine_implies_theirs_of {w : Learner} (hw : oneStream.Meets w)
    (hGiven : blindConsumesArrivingExperience.holds w) : oneStream24Blind.Meets w := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4, h5, h6, h7, h8⟩ := oneStream_meets.mp hw
  obtain ⟨hArr, hOnce⟩ := learnsOnArrival_iff_blind.mp h1
  refine oneStream24Blind_meets.mpr ⟨hGiven, hArr, hOnce,
    ⟨B, fun ins t s m ht => (hB ins t s m ht).1⟩, h3, ?_, ?_, h7, h6, h8⟩
  · intro ⟨ins, t, s, m, ht, d, hd⟩ ins' t' s' m' ht'
    exact h4 ⟨ins, t, s, m, d, ht, hd⟩ ins' t' s' m' ht'
  · intro ⟨ins, t, s, m, ht, hp⟩ ins' t' s' m' ht'
    exact h5 ⟨ins, t, s, m, ht, hp⟩ ins' t' s' m' ht'

theorem mine_and_worldInterface_implies_theirs {w : Learner}
    (hI : worldInterface.Meets w.toSystem) (hw : oneStream.Meets w) :
    oneStream24Blind.Meets w := by
  obtain ⟨hObs, hRew, -⟩ := worldInterface_meets.mp hI
  exact mine_implies_theirs_of hw fun ins t s m ht =>
    Prod.ext (hObs ins t s m ht) (hRew ins t s m ht)

theorem theirs_implies_mine_of {w : Learner} (hw : oneStream24Blind.Meets w)
    (hCount : ∃ C, ∀ ins t s m, w.Takes ins t s m → (w.stepUpdates s m (ins t)).length ≤ C) :
    oneStream.Meets w := by
  obtain ⟨-, hArr, hOnce, ⟨B, hB⟩, hMem, hLearn, hPlan, hKept, hReset, hResume⟩ :=
    oneStream24Blind_meets.mp hw
  obtain ⟨C, hC⟩ := hCount
  refine oneStream_meets.mpr ⟨learnsOnArrival_iff_blind.mpr ⟨hArr, hOnce⟩,
    ⟨max B C, fun ins t s m ht =>
      ⟨Nat.le_trans (hB ins t s m ht) (Nat.le_max_left _ _),
       Nat.le_trans (hC ins t s m ht) (Nat.le_max_right _ _)⟩⟩,
    hMem, ?_, ?_, hReset, hKept, hResume⟩
  · intro ⟨ins, t, s, m, d, ht, hd⟩ ins' t' s' m' ht'
    exact hLearn ⟨ins, t, s, m, ht, d, hd⟩ ins' t' s' m' ht'
  · intro ⟨ins, t, s, m, ht, hp⟩ ins' t' s' m' ht'
    exact hPlan ⟨ins, t, s, m, ht, hp⟩ ins' t' s' m' ht'

theorem meets_iff_of_interface_and_updateBound {w : Learner}
    (hI : worldInterface.Meets w.toSystem)
    (hCount : ∃ C, ∀ ins t s m, w.Takes ins t s m → (w.stepUpdates s m (ins t)).length ≤ C) :
    oneStream.Meets w ↔ oneStream24Blind.Meets w :=
  ⟨mine_and_worldInterface_implies_theirs hI, fun h => theirs_implies_mine_of h hCount⟩

theorem severalAtOnce_fails_theirs : ¬ oneStream24Blind.Meets severalAtOnce := fun h => by
  have hOnce := (oneStream24Blind_meets.mp h).2.2.1
  have hLe := hOnce neverStop 0 false false (takes_first (w := severalAtOnce.toSystem) rfl)
  exact absurd hLe (by decide)

theorem severalAtOnce_fails_both :
    ¬ oneStream.Meets severalAtOnce ∧ ¬ oneStream24Blind.Meets severalAtOnce :=
  ⟨severalAtOnce_fails, severalAtOnce_fails_theirs⟩

theorem case2_fails_theirs : ¬ oneStream24Blind.Meets Cases.case2 := fun h => by
  have hOnce := (oneStream24Blind_meets.mp h).2.2.1
  have hLe := hOnce (fun _ => false) 0 () false ⟨.start, rfl⟩
  exact absurd hLe (by decide)

theorem case2_fails_both :
    ¬ oneStream.Meets Cases.case2 ∧ ¬ oneStream24Blind.Meets Cases.case2 :=
  ⟨Cases.c2, case2_fails_theirs⟩

theorem learnsPlansAndTraces_meets_both :
    oneStream.Meets learnsPlansAndTraces ∧ oneStream24Blind.Meets learnsPlansAndTraces :=
  ⟨learnsPlansAndTraces_meets,
    mine_implies_theirs_of learnsPlansAndTraces_meets fun _ _ _ _ _ => rfl⟩

theorem case6_fails_theirs : ¬ oneStream24Blind.Meets Cases.case6 := fun h => by
  have hGiven := (oneStream24Blind_meets.mp h).1 (fun _ => false) 0 () false ⟨.start, rfl⟩
  have hObs := congrArg Prod.fst hGiven
  change true = false at hObs
  exact Bool.noConfusion hObs

theorem case6_separates :
    oneStream.Meets Cases.case6 ∧ ¬ oneStream24Blind.Meets Cases.case6 :=
  ⟨Cases.c6, case6_fails_theirs⟩

theorem plansMore_meets_theirs : oneStream24Blind.Meets plansMore := by
  refine oneStream24Blind_meets.mpr ⟨fun _ _ _ _ _ => rfl, ?_, ?_, ⟨0, fun _ _ _ _ _ => Nat.le_refl _⟩,
    ⟨[()], fun _ _ _ m _ => by cases m; exact .head _⟩, ?_, ?_, fun _ _ _ _ _ => rfl, ?_,
    fun _ _ _ _ _ => rfl⟩
  · intro _ _ s _ _ d hd
    have hMem := List.mem_replicate.mp hd
    exact nomatch hMem.2
  · intro _ _ s _ _
    change Nat at s
    rw [blindLearnCount_eq_learnCount]
    change learnCount (List.replicate (s + 1) Update.plan) ≤ 1
    rw [learnCount_replicate_plan]
    exact Nat.zero_le _
  · intro ⟨_, _, s, _, _, d, hd⟩
    have hMem := List.mem_replicate.mp hd
    exact nomatch hMem.2
  · intro _ _ _ s _ _
    exact List.mem_replicate.mpr ⟨Nat.succ_ne_zero _, rfl⟩
  · intro _ _ s _ _ hr
    have hMem := List.mem_replicate.mp hr
    exact nomatch hMem.2

theorem plansMore_separates :
    oneStream24Blind.Meets plansMore ∧ ¬ oneStream.Meets plansMore :=
  ⟨plansMore_meets_theirs, plansMore_fails⟩

theorem mine_not_theirs : ∃ w, oneStream.Meets w ∧ ¬ oneStream24Blind.Meets w :=
  ⟨Cases.case6, case6_separates⟩

theorem theirs_not_mine : ∃ w, oneStream24Blind.Meets w ∧ ¬ oneStream.Meets w :=
  ⟨plansMore, plansMore_separates⟩

end AcornVerif.Intent.OneStream.Compare24
