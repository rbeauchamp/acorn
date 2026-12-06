module

public import AcornVerif.Intent.WorldInterfaceConsequences
public import AcornVerif.Intent.WorldInterfaceBlindReading
public import AcornVerif.Intent.WorldInterfaceBlindReading24

@[expose] public section

namespace AcornVerif.Intent.WorldInterface.Compare24

open LeanIntent AcornVerif.Intent.WorldInterface BlindReading24

theorem worldInterface24Blind_meets {w : System} :
    worldInterface24Blind.Meets w ↔
      hasContinuingInput.holds w ∧
      BlindReading24.viewerCanStop.holds w ∧
      continuesWithoutStop.holds w ∧
      observationFromWorld.holds w ∧
      rewardFromWorld.holds w ∧
      agentAnswersAvailable.holds w ∧
      actionNotOverridden.holds w ∧
      worldMovesByStep.holds w ∧
      memoryNotOverwritten.holds w := by
  constructor
  · intro ⟨hDom, hProps⟩
    refine ⟨hDom _ (by simp [worldInterface24Blind]),
      hProps _ (by simp [worldInterface24Blind]),
      hProps _ (by simp [worldInterface24Blind]),
      hProps _ (by simp [worldInterface24Blind]),
      hProps _ (by simp [worldInterface24Blind]),
      hProps _ (by simp [worldInterface24Blind]),
      hProps _ (by simp [worldInterface24Blind]),
      hProps _ (by simp [worldInterface24Blind]),
      hProps _ (by simp [worldInterface24Blind])⟩
  · intro ⟨hDom, h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine ⟨fun d hd => ?_, fun p hp => ?_⟩
    · simp only [worldInterface24Blind, List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      exact hDom
    · simp only [worldInterface24Blind, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
      · exact h8

private theorem reaches_congr {w : System} {ins ins' : Nat → w.Input} :
    ∀ {t s m}, (∀ j, j < t → ins j = ins' j) → w.Reaches ins t s m → w.Reaches ins' t s m
  | 0, _, _, _, h => by
    cases h
    exact .start
  | t + 1, _, _, hagree, h => by
    cases h with
    | next hr hgo =>
      have he := hagree t (Nat.lt_succ_self t)
      have hr' := reaches_congr (fun j hj => hagree j (Nat.lt_succ_of_lt hj)) hr
      rw [he] at hgo ⊢
      exact .next hr' hgo

theorem theirs_implies_mine (w : System) (h : worldInterface24Blind.Meets w) :
    worldInterface.Meets w := by
  obtain ⟨⟨e₀, he₀⟩, hStop, hCont, hObs, hRew, hAns, hApp, hMov, hKep⟩ :=
    worldInterface24Blind_meets.mp h
  refine worldInterface_meets.mpr ⟨hObs, hRew, hAns, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ins t s m hR
    let ins' : Nat → w.Input := fun k => if k < t then ins k else e₀
    have hR' : w.Reaches ins' t s m :=
      reaches_congr (fun j hj => by simp [ins', hj]) hR
    have hGo : w.goesOn s m (ins' t) = true := by
      have hEq : ins' t = e₀ := by simp [ins']
      rw [hEq]
      exact hCont ins' t s m e₀ hR' he₀
    exact ⟨(w.answer s m (ins' t)).1, hAns ins' t s m ⟨hR', hGo⟩⟩
  · intro ins t s m hT
    exact hApp ins t s m (w.answer s m (ins t)).1 hT
  · intro ins t s m hT
    exact hMov ins t s m (w.applied s m (ins t) (w.answer s m (ins t)).1) hT
  · intro ins t s m hT
    exact hKep ins t s m (w.answer s m (ins t)).2 hT
  · intro ins t₀ hReq
    refine ⟨t₀, Nat.le_refl _, fun s m hT => ?_⟩
    have hF := hStop ins t₀ s m hT.1
    have hGo := hT.2
    rw [hReq t₀ (Nat.le_refl _)] at hGo
    exact Bool.noConfusion (hF.symm.trans hGo)
  · exact ⟨e₀, hCont (fun _ => e₀) 0 w.start w.initial e₀ .start he₀⟩

theorem mine_implies_theirs_of {w : System} (h : worldInterface.Meets w)
    (hHas : hasContinuingInput.holds w)
    (hStop : BlindReading24.viewerCanStop.holds w)
    (hCont : continuesWithoutStop.holds w)
    (hApp : actionNotOverridden.holds w)
    (hMov : worldMovesByStep.holds w)
    (hKep : memoryNotOverwritten.holds w) :
    worldInterface24Blind.Meets w := by
  obtain ⟨hObs, hRew, hAns, -, -, -, -, -, -⟩ := worldInterface_meets.mp h
  exact worldInterface24Blind_meets.mpr
    ⟨hHas, hStop, hCont, hObs, hRew, hAns, hApp, hMov, hKep⟩

theorem couple_meets_theirs (W : World) (A : Agent W.Obs W.Act)
    (hAns : ∀ s m, W.available s (A.act m (W.observe s, W.reward s)).1) :
    worldInterface24Blind.Meets (couple W A) := by
  refine worldInterface24Blind_meets.mpr ⟨⟨false, fun h => Bool.noConfusion h⟩,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ e _ he => ?_,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ s m _ => hAns s m,
    fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
  cases e with
  | false => rfl
  | true => exact False.elim (he rfl)

theorem resetOnlyAtGameOver_meets_theirs :
    worldInterface24Blind.Meets (couple resetOnlyAtGameOver arcPlayer) :=
  couple_meets_theirs resetOnlyAtGameOver arcPlayer fun s _ => by
    cases s with
    | zero => exact Or.inl rfl
    | succ _ => exact Or.inr rfl

theorem resetOnlyAtGameOver_meets_both :
    worldInterface.Meets (couple resetOnlyAtGameOver arcPlayer) ∧
      worldInterface24Blind.Meets (couple resetOnlyAtGameOver arcPlayer) :=
  ⟨resetOnlyAtGameOver_meets, resetOnlyAtGameOver_meets_theirs⟩

theorem stopsAtDeadEnd_fails_both :
    ¬ worldInterface.Meets stopsAtDeadEnd ∧ ¬ worldInterface24Blind.Meets stopsAtDeadEnd :=
  ⟨stopsAtDeadEnd_fails, fun h => stopsAtDeadEnd_fails (theirs_implies_mine _ h)⟩

theorem deferredStop_fails_theirs : ¬ worldInterface24Blind.Meets Compare.deferredStop := fun h => by
  have hStop := (worldInterface24Blind_meets.mp h).2.1
  have hR : Compare.deferredStop.Reaches neverStop 1 true (1 : Nat) := .next .start rfl
  have hFalse := hStop neverStop 1 true (1 : Nat) hR
  change (!true || true) = false at hFalse
  exact Bool.noConfusion hFalse

theorem deferredStop_separates :
    worldInterface.Meets Compare.deferredStop ∧ ¬ worldInterface24Blind.Meets Compare.deferredStop :=
  ⟨Compare.deferredStop_meets_mine, deferredStop_fails_theirs⟩

theorem hostStops_fails_theirs : ¬ worldInterface24Blind.Meets hostStops := fun h => by
  have hCont := (worldInterface24Blind_meets.mp h).2.2.1
  have hR : hostStops.Reaches neverStop 1 true () := .next .start rfl
  have hTrue := hCont neverStop 1 true () false hR (fun h => Bool.noConfusion h)
  change (!false && !true) = true at hTrue
  exact Bool.noConfusion hTrue

theorem hostStops_separates :
    worldInterface.Meets hostStops ∧ ¬ worldInterface24Blind.Meets hostStops :=
  ⟨hostStops_meets, hostStops_fails_theirs⟩

def appliedOffAnswer : System :=
  { base with applied := fun _ _ _ _ => false }

private theorem appliedOffAnswer_states {ins : Nat → appliedOffAnswer.Input} {t : Nat}
    {s : appliedOffAnswer.State} {m : appliedOffAnswer.Memory}
    (h : appliedOffAnswer.Reaches ins t s m) : s = false := by
  cases h <;> rfl

theorem appliedOffAnswer_meets_mine : worldInterface.Meets appliedOffAnswer := by
  refine worldInterface_meets.mpr ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => ⟨false, trivial⟩, fun ins t s m h => ?_,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun ins t₀ hstop => ⟨t₀, Nat.le_refl _, fun s m h => ?_⟩, ⟨false, rfl⟩⟩
  · have hs : s = false := appliedOffAnswer_states h.1
    subst hs
    rfl
  · have hgo : appliedOffAnswer.goesOn s m (ins t₀) = true := h.2
    rw [hstop t₀ (Nat.le_refl _)] at hgo
    exact Bool.noConfusion hgo

theorem appliedOffAnswer_fails_theirs : ¬ worldInterface24Blind.Meets appliedOffAnswer := fun h => by
  have hApp := (worldInterface24Blind_meets.mp h).2.2.2.2.2.2.1
  have hEq := hApp neverStop 0 false (0 : Nat) true (takes_first (w := appliedOffAnswer) rfl)
  change false = true at hEq
  exact Bool.noConfusion hEq

theorem appliedOffAnswer_separates :
    worldInterface.Meets appliedOffAnswer ∧ ¬ worldInterface24Blind.Meets appliedOffAnswer :=
  ⟨appliedOffAnswer_meets_mine, appliedOffAnswer_fails_theirs⟩

def movedOffAnswer : System :=
  { base with moved := fun _ _ _ _ => false }

private theorem movedOffAnswer_states {ins : Nat → movedOffAnswer.Input} {t : Nat}
    {s : movedOffAnswer.State} {m : movedOffAnswer.Memory}
    (h : movedOffAnswer.Reaches ins t s m) : s = false := by
  cases h <;> rfl

theorem movedOffAnswer_meets_mine : worldInterface.Meets movedOffAnswer := by
  refine worldInterface_meets.mpr ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => ⟨false, trivial⟩, fun _ _ _ _ _ => rfl,
    fun ins t s m h => ?_, fun _ _ _ _ _ => rfl,
    fun ins t₀ hstop => ⟨t₀, Nat.le_refl _, fun s m h => ?_⟩, ⟨false, rfl⟩⟩
  · have hs : s = false := movedOffAnswer_states h.1
    subst hs
    rfl
  · have hgo : movedOffAnswer.goesOn s m (ins t₀) = true := h.2
    rw [hstop t₀ (Nat.le_refl _)] at hgo
    exact Bool.noConfusion hgo

theorem movedOffAnswer_fails_theirs : ¬ worldInterface24Blind.Meets movedOffAnswer := fun h => by
  have hMov := (worldInterface24Blind_meets.mp h).2.2.2.2.2.2.2.1
  have hEq := hMov neverStop 0 false (0 : Nat) true (takes_first (w := movedOffAnswer) rfl)
  change false = true at hEq
  exact Bool.noConfusion hEq

theorem movedOffAnswer_separates :
    worldInterface.Meets movedOffAnswer ∧ ¬ worldInterface24Blind.Meets movedOffAnswer :=
  ⟨movedOffAnswer_meets_mine, movedOffAnswer_fails_theirs⟩

def keptOffAnswer : System :=
  runOf mirror echo (fun _ _ e => !e) (fun s _ _ => (s, 0)) (fun _ _ _ a => a)
    (fun _ _ _ a => a) (fun _ (m : Nat) _ (m' : Nat) => if m' = m + 1 then m' else (0 : Nat))

theorem keptOffAnswer_meets_mine : worldInterface.Meets keptOffAnswer := by
  refine worldInterface_meets.mpr ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => ⟨false, trivial⟩, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ m _ => by
      change Nat at m
      change (if m + 1 = m + 1 then m + 1 else (0 : Nat)) = m + 1
      simp,
    fun ins t₀ hstop => ⟨t₀, Nat.le_refl _, fun s m h => ?_⟩, ⟨false, rfl⟩⟩
  have hgo : keptOffAnswer.goesOn s m (ins t₀) = true := h.2
  rw [hstop t₀ (Nat.le_refl _)] at hgo
  exact Bool.noConfusion hgo

theorem keptOffAnswer_fails_theirs : ¬ worldInterface24Blind.Meets keptOffAnswer := fun h => by
  have hKep := (worldInterface24Blind_meets.mp h).2.2.2.2.2.2.2.2
  have hEq := hKep neverStop 0 false (0 : Nat) (5 : Nat) (takes_first (w := keptOffAnswer) rfl)
  change (if (5 : Nat) = 0 + 1 then 5 else (0 : Nat)) = 5 at hEq
  exact absurd hEq (by decide)

theorem keptOffAnswer_separates :
    worldInterface.Meets keptOffAnswer ∧ ¬ worldInterface24Blind.Meets keptOffAnswer :=
  ⟨keptOffAnswer_meets_mine, keptOffAnswer_fails_theirs⟩

def onlyStopInput : System where
  State := Bool
  Obs := Bool
  Act := Bool
  Memory := Nat
  Input := Unit
  start := false
  observe s := s
  reward _ := 0
  available _ _ := True
  step _ a := a
  initial := 0
  act m o := (o.1, m + 1)
  stopRequest := ()
  goesOn _ _ _ := false
  given s _ _ := (s, 0)
  applied _ _ _ a := a
  moved _ _ _ a := a
  kept _ _ _ m := m

theorem dom_vacuity_separates :
    worldInterface24Blind.Fulfilled onlyStopInput ∧ ¬ worldInterface.Fulfilled onlyStopInput := by
  refine ⟨fun hDom => ?_, fun hFul => ?_⟩
  · obtain ⟨e, he⟩ := hDom hasContinuingInput (by simp [worldInterface24Blind])
    cases e
    exact False.elim (he rfl)
  · have hCan := hFul (fun _ hd => nomatch hd) canBegin (by simp [worldInterface])
    obtain ⟨_, hgo⟩ := hCan
    exact Bool.noConfusion hgo

theorem mine_not_theirs : ¬ ∀ w, worldInterface.Meets w → worldInterface24Blind.Meets w :=
  fun h => deferredStop_fails_theirs (h _ Compare.deferredStop_meets_mine)

end AcornVerif.Intent.WorldInterface.Compare24
