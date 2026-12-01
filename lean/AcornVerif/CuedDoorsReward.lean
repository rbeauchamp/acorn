module

public import AcornVerif.CuedDoorsPupil

@[expose] public section

namespace AcornVerif.Kernel
open Acorn Acorn.Features

variable {interface : Interface}

def cueFrame (shown : Percept interface) (situation : Bool) : Frame interface :=
  { shown.frame with potentials := Vector.replicate _ situation, achieved := false }

def cuePercept (shown : Percept interface) (situation : Bool) : Percept interface :=
  ⟨cueFrame shown situation, ⟨0⟩⟩

def winPercept (shown : Percept interface) : Percept interface :=
  ⟨{ shown.frame with achieved := true }, ⟨1⟩⟩

def paid (percept : Percept interface) : Bool := decide (percept.reward = (⟨1⟩ : Binary32))

def cue (percept : Percept interface) : Bool :=
  percept.frame.potentials[0]'(by decide)

def rewardOnly (shown : Percept interface) (percept : Percept interface) : Percept interface :=
  ⟨cueFrame shown false, percept.reward⟩

theorem zero_ne_one : (⟨0⟩ : Binary32) ≠ ⟨1⟩ :=
  fun same => absurd (congrArg Binary32.bits same) (by decide)

theorem cued_reward (four : 4 ≤ interface.actions.word.toNat) (shown : Percept interface) :
    (∀ agent : Agent interface,
      FeedbackDriven (fun percept : Percept interface => percept.reward) agent → ∀ counted,
        ¬ SeparatesBy (cuedDoors four (cuePercept shown) (winPercept shown))
          (cuedGoals four (cuePercept shown) (winPercept shown)) 1 3 counted 2 agent) ∧
    (∀ agent : Agent interface, ExperienceFree agent → ∀ (visit : ℕ)
      (solved : Finset (Bool × Bool)),
      (∀ index ∈ solved, SolvesOnVisit (cuedDoors four (cuePercept shown) (winPercept shown))
        (cuedGoals four (cuePercept shown) (winPercept shown)) 1 agent visit index) →
          solved.card ≤ 2) ∧
    SeparatesBy (cuedDoors four (cuePercept shown) (winPercept shown))
      (cuedGoals four (cuePercept shown) (winPercept shown)) 1 3 cuedAll 2
      (pupil four paid cue) ∧
    RetainsBut (cuedDoors four (cuePercept shown) (winPercept shown))
      (cuedGoals four (cuePercept shown) (winPercept shown)) 1 3 0 (pupil four paid cue) ∧
    ∀ (reference : World interface) (origin : reference.State),
      ¬ Conceals (cuedDoors four (cuePercept shown) (winPercept shown))
        (cuedGoals four (cuePercept shown) (winPercept shown)) reference origin := by
  obtain ⟨blind, frozen, separates, retains⟩ :=
    cued_summary (fun percept : Percept interface => percept.reward) four (cuePercept shown)
      (winPercept shown) (rewardOnly shown) (fun _ => rfl) (fun _ => rfl) paid cue
      (decide_eq_true rfl) (fun _ => decide_eq_false zero_ne_one) (fun _ => rfl)
  exact ⟨blind, frozen, separates, retains, fun reference origin =>
    cued_reveals four (cuePercept shown) (winPercept shown)
      (fun same => absurd (congrArg cue same : false = true) Bool.false_ne_true)
      reference origin⟩

theorem cued_perceiving (four : 4 ≤ interface.actions.word.toNat) (shown : Percept interface) :
    PerceivingDecides (fun percept : Percept interface => percept.reward)
      (visitRuns (cuedDoors four (cuePercept shown) (winPercept shown)) 1)
      (SeparatesBy (cuedDoors four (cuePercept shown) (winPercept shown))
        (cuedGoals four (cuePercept shown) (winPercept shown)) 1 3 cuedAll 2) :=
  ⟨(cuedNeeded (fun percept : Percept interface => percept.reward) four (cuePercept shown)
      (winPercept shown) (rewardOnly shown) (fun _ => rfl) (fun _ => rfl)).perceivingNeeded
      cuedAll, pupil four paid cue, (cued_reward four shown).2.2.1⟩

def cuedWon : Option Bool → Bool
  | some true => true
  | _ => false

theorem cuedWon_eq_true (s : Option Bool) : cuedWon s = true ↔ s = some true := by
  cases s with
  | none => simp [cuedWon]
  | some b => cases b <;> simp [cuedWon]

def cuedVisit1Score (four : 4 ≤ interface.actions.word.toNat) (shown : Percept interface)
    (agent : Agent interface) : ℕ :=
  (cuedAll.filter fun index =>
    cuedWon (stateAt (visits (cued four (cuePercept shown) (winPercept shown) index.1 index.2)
      none 1) agent (visitStart (cued four (cuePercept shown) (winPercept shown) index.1 index.2)
      none 1) (1 * (1 + 1) + 1)).1).length

theorem cued_perceivingDecidesReward (four : 4 ≤ interface.actions.word.toNat)
    (shown : Percept interface) :
    PerceivingDecidesReward (fun percept : Percept interface => percept.reward)
      (visitRuns (cuedDoors four (cuePercept shown) (winPercept shown)) 1)
      (cuedVisit1Score four shown) := by
  classical
  refine ⟨pupil four paid cue, fun rival driven => ?_⟩
  have hNotSep : ¬ SeparatesBy (cuedDoors four (cuePercept shown) (winPercept shown))
      (cuedGoals four (cuePercept shown) (winPercept shown)) 1 3 cuedAll 2 rival :=
    (cued_perceiving four shown).1 rival driven
  have hRivalLe : cuedVisit1Score four shown rival ≤ 3 := by
    by_contra hGt
    apply hNotSep
    let solved : Finset (Bool × Bool) :=
      (cuedAll.filter fun index =>
        cuedWon (stateAt (visits (cued four (cuePercept shown) (winPercept shown) index.1 index.2)
          none 1) rival (visitStart (cued four (cuePercept shown) (winPercept shown)
          index.1 index.2) none 1) (1 * (1 + 1) + 1)).1).toFinset
    have hNodup : cuedAll.Nodup := by decide
    have hCard : solved.card = cuedVisit1Score four shown rival :=
      List.toFinset_card_of_nodup (hNodup.filter _)
    refine ⟨1, solved, by decide, by omega, fun index mem => ?_⟩
    have hFil := List.mem_filter.mp (List.mem_toFinset.mp mem)
    exact ⟨hFil.1, 1, Nat.le_refl 1, Nat.le_refl 1, (cuedWon_eq_true _).mp hFil.2⟩
  have hPupil : cuedVisit1Score four shown (pupil four paid cue) = 4 := by
    have hSep := (cued_reward four shown).2.2.1
    obtain ⟨visit, solved, hLt, hCard, hEach⟩ := hSep
    have hVisit1 : visit = 1 := by
      by_contra hNe
      have hZero : visit = 0 := by omega
      subst hZero
      have hFree : ¬ SeparatesBy (cuedDoors four (cuePercept shown) (winPercept shown))
          (cuedGoals four (cuePercept shown) (winPercept shown)) 1 3 cuedAll 1
          (pupil four paid cue) := by
        intro hBad
        obtain ⟨v0, s0, hv0, hs0, he0⟩ := hBad
        have hv : v0 = 0 := by omega
        subst hv
        have hSub : s0.card ≤ 2 := by
          have hAll : ∀ idx ∈ s0,
              SolvesOnVisit (cuedDoors four (cuePercept shown) (winPercept shown))
                (cuedGoals four (cuePercept shown) (winPercept shown)) 1
                (pupil four paid cue) 0 idx := fun idx m => (he0 idx m).2
          have hFib := (cuedSituated four (cuePercept shown) (winPercept shown)).conceals
          have hFirst0 : (s0.subtype fun p => p.1 = false).card ≤ 1 := by
            refine visits_first (hFib false)
              ((cuedSituated four (cuePercept shown) (winPercept shown)).covered false)
              (pupil four paid cue) (s0.subtype fun p => p.1 = false) ?_
            intro idx m
            exact hAll idx.1 (Finset.mem_subtype.mp m)
          have hFirst1 : (s0.subtype fun p => p.1 = true).card ≤ 1 := by
            refine visits_first (hFib true)
              ((cuedSituated four (cuePercept shown) (winPercept shown)).covered true)
              (pupil four paid cue) (s0.subtype fun p => p.1 = true) ?_
            intro idx m
            exact hAll idx.1 (Finset.mem_subtype.mp m)
          rw [Finset.card_subtype] at hFirst0 hFirst1
          have hSplit :=
            Finset.card_filter_add_card_filter_not (s := s0) (p := fun p => p.1 = false)
          have hEqNot : s0.filter (fun p => ¬ p.1 = false) = s0.filter (fun p => p.1 = true) := by
            ext p; cases p.1 <;> simp
          rw [hEqNot] at hSplit
          omega
        omega
      exact hFree ⟨0, solved, by decide, hCard, hEach⟩
    subst hVisit1
    have hAllFour : ∀ idx ∈ cuedAll,
        cuedWon (stateAt (visits (cued four (cuePercept shown) (winPercept shown) idx.1 idx.2)
          none 1) (pupil four paid cue)
          (visitStart (cued four (cuePercept shown) (winPercept shown) idx.1 idx.2) none 1)
          (1 * (1 + 1) + 1)).1 = true := by
      intro idx _
      have hMem : idx ∈ solved := by
        by_contra hOut
        have hSub : solved ⊆ cuedAll.toFinset.erase idx := by
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun heq => hOut (heq ▸ hx),
            List.mem_toFinset.mpr (hEach x hx).1⟩
        have hErase := Finset.card_le_card hSub
        have hIn : idx ∈ cuedAll.toFinset := List.mem_toFinset.mpr (cuedAll_mem idx)
        have hCard4 : cuedAll.toFinset.card = 4 := by decide
        rw [Finset.card_erase_of_mem hIn, hCard4] at hErase
        omega
      obtain ⟨step, hLow, hHigh, hMet⟩ := (hEach idx hMem).2
      have hOne : step = 1 := Nat.le_antisymm hHigh hLow
      subst hOne
      exact (cuedWon_eq_true _).mpr hMet
    unfold cuedVisit1Score
    rw [List.filter_eq_self.mpr hAllFour]
    rfl
  omega

theorem cued_actions_differ (four : 4 ≤ interface.actions.word.toNat)
    (shown : Percept interface) :
    ∃ agent : Agent interface, ∀ rival : Agent interface,
      RunsAsDriven (fun percept : Percept interface => percept.reward)
        (visitRuns (cuedDoors four (cuePercept shown) (winPercept shown)) 1) rival →
        cuedVisit1Score four shown rival < cuedVisit1Score four shown agent ∧
          ∃ index time,
            actionAt
              (visitRuns (cuedDoors four (cuePercept shown) (winPercept shown)) 1 index).world
              agent
              (visitRuns (cuedDoors four (cuePercept shown) (winPercept shown)) 1 index).start
              time ≠
            actionAt
              (visitRuns (cuedDoors four (cuePercept shown) (winPercept shown)) 1 index).world
              rival
              (visitRuns (cuedDoors four (cuePercept shown) (winPercept shown)) 1 index).start
              time := by
  refine (cued_perceivingDecidesReward four shown).actions_differ Nat.lt_irrefl ?_
  intro first second same
  unfold cuedVisit1Score
  have hFilt :
      (cuedAll.filter fun index =>
        cuedWon (stateAt (visits (cued four (cuePercept shown) (winPercept shown) index.1 index.2)
          none 1) first (visitStart (cued four (cuePercept shown) (winPercept shown)
          index.1 index.2) none 1) (1 * (1 + 1) + 1)).1) =
      (cuedAll.filter fun index =>
        cuedWon (stateAt (visits (cued four (cuePercept shown) (winPercept shown) index.1 index.2)
          none 1) second (visitStart (cued four (cuePercept shown) (winPercept shown)
          index.1 index.2) none 1) (1 * (1 + 1) + 1)).1) := by
    apply List.filter_congr
    intro index _
    have hS := same index (1 * (1 + 1) + 1)
    exact congrArg (fun st : Option Bool × Fin 2 => cuedWon st.1) hS
  exact congrArg List.length hFilt

end AcornVerif.Kernel
