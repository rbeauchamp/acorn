module

public import AcornVerif.Frame2

@[expose] public section

namespace AcornVerif.Frame2
open Acorn Acorn.Features Acorn.Poly AcornVerif.Kernel AcornVerif.PolyKernel AcornVerif.Comparators

theorem polyParallelChannelFactorization_inhabited :
    ∃ (piface : PolyInterface) (task : PolyTask piface)
      (constituents : PolyUncomposedConstituents piface)
      (split : PolyParallelChannelFactorization task constituents),
      piface.maxActions.word.toNat = 4 ∧
      (∀ c, PolyDeterministicFails task (constituents.agent c)) ∧
      PolyMeetsSingle task split.parallelProduct ∧
      ∃ h0 : 0 < split.k, ∃ h1 : 1 < split.k,
        (∃ a b, split.actProj ⟨0, h0⟩ a ≠ split.actProj ⟨0, h0⟩ b) ∧
        (∃ a b, split.actProj ⟨1, h1⟩ a ≠ split.actProj ⟨1, h1⟩ b) := by
  let piface : PolyInterface :=
    { maxActions := ⟨4, by decide⟩
      maxTokens := 0
      maxScalars := 0
      signalCount := 0 }
  let percept0 : PolyPercept piface :=
    { obs := ⟨[], by decide, #v[], #v[]⟩
      available := ActionMask.all piface.maxActions
      reward := .zero
      signals := #v[] }
  let world0 : PolyWorld piface :=
    { State := Bool × Bool
      step s a := (s.1 || decide (a.val / 2 = 1), s.2 || decide (a.val % 2 = 1))
      percept _ := percept0 }
  let task : PolyTask piface :=
    { family := ⟨Unit, fun _ => world0, fun _ => (false, false)⟩
      horizon := 1
      Goal _ tr := (tr 1).1.1 = true ∧ (tr 1).1.2 = true
      withinHorizon _ tr₁ tr₂ hEq h := by
        rw [← hEq 1 le_rfl]
        exact h
      sameWorld first second _ _ _ h := by
        cases first
        cases second
        exact h }
  let mkConstAgent : PolyAction piface → PolyAgent piface := fun choice =>
    { Memory := Unit
      initial := ()
      act _ p :=
        (if p.available.allowed[choice] = true then choice else p.available.firstLegal, ())
      legal _ p := by
        dsimp only [PolyAction.Legal]
        split
        · rename_i h
          exact h
        · exact p.available.firstLegal_allowed }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Fin 2
      agent j :=
        if j.val = 0 then mkConstAgent ⟨2, by decide⟩
        else mkConstAgent ⟨1, by decide⟩ }
  let rawCombine : (Fin 2 → Bool) → PolyAction piface := fun acts =>
    ⟨(if acts 0 then 2 else 0) + (if acts 1 then 1 else 0),
      by cases acts 0 <;> cases acts 1 <;> decide⟩
  let polyCombine : ActionMask piface.maxActions → (Fin 2 → Bool) → PolyAction piface :=
    fun mask acts =>
      let chosen := rawCombine acts
      if mask.allowed[chosen] = true then chosen else mask.firstLegal
  let split : PolyParallelChannelFactorization task constituents :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := id
      ActChan := fun _ => Bool
      actProj := fun j a =>
        if j.val = 0 then decide (a.val / 2 = 1) else decide (a.val % 2 = 1)
      combine := polyCombine
      combineLegal := fun mask acts _ => by
        dsimp only [polyCombine, PolyAction.Legal]
        split
        · rename_i h
          exact h
        · exact mask.firstLegal_allowed
      actProj_combine := fun _ _ _ _ _ j acts _ => by
        have hAll : (ActionMask.all piface.maxActions).allowed[rawCombine acts] = true :=
          ActionMask.all_legal (iface := piface) (rawCombine acts)
        have hDiv : ∀ b0 b1 : Bool,
            decide (((if b0 then 2 else 0) + (if b1 then 1 else 0)) / 2 = 1) = b0 := by decide
        have hMod : ∀ b0 b1 : Bool,
            decide (((if b0 then 2 else 0) + (if b1 then 1 else 0)) % 2 = 1) = b1 := by decide
        change (if j.val = 0 then
            decide ((polyCombine (ActionMask.all piface.maxActions) acts).val / 2 = 1)
          else
            decide ((polyCombine (ActionMask.all piface.maxActions) acts).val % 2 = 1)) = acts j
        simp only [polyCombine, hAll, ↓reduceIte]
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => exact hDiv (acts 0) (acts 1)
        | 1, _ => exact hMod (acts 0) (acts 1)
      StateChan := fun _ _ => Bool
      stateProj := fun j _ s => if j.val = 0 then s.1 else s.2
      stepChan := fun _ _ s a => s || a
      nonInterfering := fun j _ _ _ _ _ _ _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ => True
      memEquiv_init := fun _ _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ => trivial⟩
        | ⟨1, _⟩ => fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∧ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ _ _ h => h
      constituentsSolve := fun _ => by
        constructor
        · simp [piface, task, world0, percept0, constituents, mkConstAgent, polyTraceOf,
            PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact, ActionMask.all]
        · simp [piface, task, world0, percept0, constituents, mkConstAgent, polyTraceOf,
            PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact, ActionMask.all] }
  refine ⟨piface, task, constituents, split, rfl, ?_,
    split.parallelProduct_meets, by decide, by decide,
    ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩,
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩⟩
  intro ⟨cv, hc⟩
  match cv, hc with
  | 0, _ =>
    refine ⟨(), ?_⟩
    simp [piface, task, world0, percept0, constituents, mkConstAgent, polyTraceOf,
      PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact, ActionMask.all]
  | 1, _ =>
    refine ⟨(), ?_⟩
    simp [piface, task, world0, percept0, constituents, mkConstAgent, polyTraceOf,
      PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact, ActionMask.all]

private theorem polyWorld_step_heq_f2 {piface : PolyInterface} {w₁ w₂ : PolyWorld piface}
    (h : w₁ = w₂) : HEq w₁.step w₂.step := by
  cases h
  rfl

private theorem polyTwoPhase_index_eq_f2 {piface : PolyInterface}
    (quiet hit : PolyPercept piface) {first second : Bool}
    (hw : polyTwoPhaseWorld quiet hit first = polyTwoPhaseWorld quiet hit second) :
    first = second := by
  cases first <;> cases second
  · rfl
  · exfalso
    have hStep : (polyTwoPhaseWorld quiet hit false).step =
        (polyTwoPhaseWorld quiet hit true).step := eq_of_heq (polyWorld_step_heq_f2 hw)
    have hEval := congrFun (congrFun hStep (2, false)) ⟨0, piface.maxActions.positive⟩
    simp [polyTwoPhaseWorld] at hEval
  · exfalso
    have hStep : (polyTwoPhaseWorld quiet hit true).step =
        (polyTwoPhaseWorld quiet hit false).step := eq_of_heq (polyWorld_step_heq_f2 hw)
    have hEval := congrFun (congrFun hStep (2, false)) ⟨0, piface.maxActions.positive⟩
    simp [polyTwoPhaseWorld] at hEval
  · rfl

private def polyTwoPhaseTaskF2 {piface : PolyInterface} (quiet hit : PolyPercept piface) :
    PolyTask piface where
  family := polyTwoPhaseClass quiet hit
  horizon := 6
  Goal _ tr := (tr 5).1.2 = true
  withinHorizon _ tr₁ tr₂ hEq holds := by
    rw [← hEq 5 (by decide)]
    exact holds
  sameWorld first second hw _ trace holds := by
    have hEq := polyTwoPhase_index_eq_f2 quiet hit hw
    subst hEq
    exact holds

private theorem polyTwoPhaseTaskF2_freezesWindow0_fails {piface : PolyInterface}
    (quiet hit : PolyPercept piface) (rival : PolyAgent piface)
    (frozen : PolyFreezesWithWindowOnClass (polyTwoPhaseClass quiet hit) rival 2 0) :
    PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) rival := by
  by_contra hAll
  have hFalse : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 5).2 =
      true := Classical.byContradiction fun hNe => hAll ⟨false, hNe⟩
  have hTrue : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 5).2 =
      true := Classical.byContradiction fun hNe => hAll ⟨true, hNe⟩
  have hEq2 : PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2 =
      PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2 :=
    congrArg Prod.snd (polyTwoPhase_step2_eq quiet hit rival)
  have hS4F := (polyTwoPhase_state_even quiet hit false rival).2
  have hS4T := (polyTwoPhase_state_even quiet hit true rival).2
  have hAct4 : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4 =
      PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4 := by
    refine (frozen false).actionAt_eq_of_recent_eq (later := 2) hEq2 fun k hle hwin => ?_
    have hk : k = 2 := by omega
    subst hk
    change (polyTwoPhaseWorld quiet hit false).percept
        (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4) =
      (polyTwoPhaseWorld quiet hit true).percept
        (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4)
    rw [hS4F, hS4T]
    rfl
  have hStepF : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 5).2 =
      decide ((PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4).val =
        0) := by
    change ((polyTwoPhaseWorld quiet hit false).step
      (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4)
      (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4)).2 = _
    rw [hS4F]
    rfl
  have hStepT : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 5).2 =
      decide ((PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4).val =
        1) := by
    change ((polyTwoPhaseWorld quiet hit true).step
      (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4)
      (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4)).2 = _
    rw [hS4T]
    rfl
  rw [hStepF] at hFalse
  rw [hStepT, ← hAct4] at hTrue
  have h0 : (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4).val = 0 :=
    of_decide_eq_true hFalse
  have h1 : (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4).val = 1 :=
    of_decide_eq_true hTrue
  omega

private def polyConstZeroAgentF2 {piface : PolyInterface} : PolyAgent piface where
  Memory := Unit
  initial := ()
  act _ percept := (percept.available.firstLegal, ())
  legal _ percept := percept.available.firstLegal_allowed

private def polyConstBitAgentF2 {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (b : Bool) : PolyAgent piface where
  Memory := Unit
  initial := ()
  act _ percept :=
    let chosen : PolyAction piface := polyBitAct two b
    (if percept.available.allowed[chosen] = true then chosen else percept.available.firstLegal, ())
  legal _ percept := by
    dsimp only [PolyAction.Legal]
    split
    · rename_i h
      exact h
    · exact percept.available.firstLegal_allowed

def polyTwoPhaseRegretSpec {Seed : Type} {piface : PolyInterface}
    (quiet hit : PolyPercept piface) (dist : SeedDist Seed) (bound : ℕ → ℚ) :
    PolyExpectedRegretSpec Seed piface (polyTwoPhaseClass quiet hit) where
  dist := dist
  regret := fun _ _ tr => if (tr 5).1.2 then 0 else 1
  regretNonneg := fun _ _ tr => by
    cases (tr 5).1.2
    · exact zero_le_one
    · exact le_rfl
  minHorizon := 6
  withinHorizon := fun _ h hMin tr₁ tr₂ hEq => by
    have h5 : 5 ≤ h := by omega
    rw [hEq 5 h5]
  bound := bound
  sameWorld := fun first second hw _ _ _ => by
    have hEq := polyTwoPhase_index_eq_f2 quiet hit hw
    subst hEq
    rfl

private theorem polyTwoPhase_activeRival_detFail {piface : PolyInterface}
    (quiet hit : PolyPercept piface) {scope : Frame2Scope} {Within : PolyAgent piface → Prop}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {rival : PolyAgent piface}
    (hRiv : IsPolyActiveRival scope (polyTwoPhaseClass quiet hit) Within 2 0 false
      publicSolvers constituents naiveWiring rival)
    (hPub : ∀ p, publicSolvers.Admissible p →
      PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) (publicSolvers.solver p))
    (hConst : scope = .compositional → ∀ c : constituents.ConstituentId,
      PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) (constituents.agent c))
    (hNaive : scope = .compositional → ∀ p, naiveWiring.Admissible p →
      PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) (naiveWiring.wired p)) :
    PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) rival := by
  rcases hRiv with hFree | hReact | ⟨hFalse, _⟩ | ⟨_, w, hw, hFroz⟩ |
      ⟨p, hAdm, rfl⟩ | ⟨hScope, c, rfl⟩ | ⟨hScope, p, hAdm, rfl⟩
  · exact polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit rival
      (hFree.freezesWithWindowOnClass (polyTwoPhaseClass quiet hit) 2 0)
  · exact polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit rival
      (hReact.freezesWithWindowOnClass (polyTwoPhaseClass quiet hit) 2 0)
  · exact Bool.noConfusion hFalse
  · exact polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit rival
      (Nat.eq_zero_of_le_zero hw ▸ hFroz)
  · exact hPub p hAdm
  · exact hConst hScope c
  · exact hNaive hScope p hAdm

private theorem polyTwoPhase_highProb_not_meets_of_detFail {piface : PolyInterface}
    (quiet hit : PolyPercept piface) {RivalSeed : Type} (rivalDist : SeedDist RivalSeed)
    (failBound : ℚ) (hPos : 0 < failBound) (hHalf : failBound < (1 : ℚ) / 2)
    (rival : SeededPolyAgent RivalSeed piface)
    (hFail : ∀ seed ∈ rivalDist.support,
      PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) (rival.agent seed)) :
    ¬ PolyMeetsHighProb
      (PolyHighProbSpec.ofPolyTask (polyTwoPhaseTaskF2 quiet hit) rivalDist failBound hPos
        (lt_trans hHalf half_bounds.2))
      rival := by
  intro hMeets
  have hF := hMeets false
  have hT := hMeets true
  have hOneLe : (1 : ℚ) ≤ failBound + failBound := by
    calc (1 : ℚ) = rivalDist.failProb (fun _ => True) := rivalDist.failProb_univ.symm
      _ ≤ rivalDist.failProb (fun s =>
            ¬ (polyTwoPhaseTaskF2 quiet hit).Goal false
                (polyTraceOf (polyTwoPhaseWorld quiet hit false) (rival.agent s) (0, false)) ∨
            ¬ (polyTwoPhaseTaskF2 quiet hit).Goal true
                (polyTraceOf (polyTwoPhaseWorld quiet hit true) (rival.agent s) (0, false))) := by
          refine rivalDist.failProb_mono fun s hs _ => ?_
          obtain ⟨idx, hIdxFail⟩ := hFail s hs
          cases idx
          · exact Or.inl hIdxFail
          · exact Or.inr hIdxFail
      _ ≤ rivalDist.failProb (fun s =>
            ¬ (polyTwoPhaseTaskF2 quiet hit).Goal false
                (polyTraceOf (polyTwoPhaseWorld quiet hit false) (rival.agent s) (0, false))) +
          rivalDist.failProb (fun s =>
            ¬ (polyTwoPhaseTaskF2 quiet hit).Goal true
                (polyTraceOf (polyTwoPhaseWorld quiet hit true) (rival.agent s) (0, false))) :=
          rivalDist.failProb_union_le _ _
      _ ≤ failBound + failBound := add_le_add hF hT
  have hSumLt : failBound + failBound < 1 := by
    have h1 : failBound + failBound < (1 : ℚ) / 2 + (1 : ℚ) / 2 := add_lt_add hHalf hHalf
    rw [← add_div, one_add_one_eq_two, div_self (ne_of_gt two_pos_rat)] at h1
    exact h1
  exact not_lt_of_ge hOneLe hSumLt

private theorem polyTwoPhase_expectedRegret_not_meets_zero_of_detFail {piface : PolyInterface}
    (quiet hit : PolyPercept piface) {RivalSeed : Type} (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface)
    (hFail : ∀ seed ∈ rivalDist.support,
      PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) (rival.agent seed)) :
    ¬ PolyMeetsExpectedRegret
      (((polyTwoPhaseRegretSpec quiet hit unitSeedDist (fun _ => 0)).withDist rivalDist).upTo 6)
      rival := by
  intro hMeets
  rw [polyMeetsExpectedRegret_upTo_iff] at hMeets
  have hF := hMeets false 6 le_rfl le_rfl
  have hT := hMeets true 6 le_rfl le_rfl
  have hSumGe : ∀ s ∈ rivalDist.support,
      (1 : ℚ) ≤
        (polyTwoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret false 6
          (polyTraceOf (polyTwoPhaseWorld quiet hit false) (rival.agent s) (0, false)) +
        (polyTwoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret true 6
          (polyTraceOf (polyTwoPhaseWorld quiet hit true) (rival.agent s) (0, false)) := by
    intro s hs
    obtain ⟨idx, hIdxFail⟩ := hFail s hs
    cases idx
    · have hFalse : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) (rival.agent s)
          (0, false) 5).2 = false := by
        cases hV : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) (rival.agent s)
          (0, false) 5).2
        · rfl
        · exact False.elim (hIdxFail hV)
      have hNonneg :=
        (polyTwoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regretNonneg true 6
          (polyTraceOf (polyTwoPhaseWorld quiet hit true) (rival.agent s) (0, false))
      simpa [polyTwoPhaseRegretSpec, polyTraceOf, hFalse] using
        le_add_of_nonneg_right (a := (1 : ℚ)) hNonneg
    · have hFalse : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) (rival.agent s)
          (0, false) 5).2 = false := by
        cases hV : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) (rival.agent s)
          (0, false) 5).2
        · rfl
        · exact False.elim (hIdxFail hV)
      have hNonneg :=
        (polyTwoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regretNonneg false 6
          (polyTraceOf (polyTwoPhaseWorld quiet hit false) (rival.agent s) (0, false))
      simpa [polyTwoPhaseRegretSpec, polyTraceOf, hFalse] using
        le_add_of_nonneg_left (a := (1 : ℚ)) hNonneg
  have hOneLe : (1 : ℚ) ≤ 0 := by
    calc (1 : ℚ) = rivalDist.expect (fun _ => 1) := (rivalDist.expect_const 1).symm
      _ ≤ rivalDist.expect (fun s =>
            (polyTwoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret false 6
              (polyTraceOf (polyTwoPhaseWorld quiet hit false) (rival.agent s) (0, false)) +
            (polyTwoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret true 6
              (polyTraceOf (polyTwoPhaseWorld quiet hit true) (rival.agent s) (0, false))) :=
          rivalDist.expect_mono hSumGe
      _ = rivalDist.expect (fun s =>
            (polyTwoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret false 6
              (polyTraceOf (polyTwoPhaseWorld quiet hit false) (rival.agent s) (0, false))) +
          rivalDist.expect (fun s =>
            (polyTwoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret true 6
              (polyTraceOf (polyTwoPhaseWorld quiet hit true) (rival.agent s) (0, false))) :=
          rivalDist.expect_add _ _
      _ ≤ 0 + 0 := add_le_add hF hT
      _ = 0 := add_zero 0
  exact not_lt_of_ge hOneLe zero_lt_one

theorem inhabited_polyHighProb {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : PolyHighProbSpec Unit piface (polyTwoPhaseClass quiet hit))
      (publicSolvers : PolyPublicSolverClass piface (fun _ => True))
      (constituents : PolyUncomposedConstituents piface)
      (naiveWiring : PolySoundNaiveWiring piface (fun _ => True) constituents)
      (candidate : SeededPolyAgent Unit piface),
      PolyHighProbResult .monolithicTrackB (polyTwoPhaseClass quiet hit) spec
        (fun _ => True) 2 0 false publicSolvers constituents naiveWiring candidate := by
  let task := polyTwoPhaseTaskF2 quiet hit
  let spec := PolyHighProbSpec.ofPolyTask task unitSeedDist ((1 : ℚ) / 4)
    quarter_bounds.1 quarter_bounds.2.2
  let publicSolvers : PolyPublicSolverClass piface (fun _ => True) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => polyConstZeroAgentF2
      within := fun _ _ => trivial }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring : PolySoundNaiveWiring piface (fun _ => True) constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => polyConstZeroAgentF2
      within := fun _ _ => trivial }
  let candidate : SeededPolyAgent Unit piface := ⟨fun _ => polyTwoBitLearner two isHit⟩
  have hDetMeets : PolyDeterministicMeets task candidate := fun _ secret => by
    cases secret <;>
      simp [task, polyTwoPhaseTaskF2, polyTraceOf, PolyKernel.stateAt, PolyKernel.loop,
        PolyKernel.interact, polyTwoPhaseClass, polyTwoPhaseWorld, candidate, polyTwoBitLearner,
        polyBitAct, quietAll, ActionMask.all, quietFalse, hitTrue]
  have hConstFree : PolyExperienceFree (polyConstZeroAgentF2 (piface := piface)) :=
    ⟨id, fun _ _ => rfl⟩
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate,
    { beforeHorizon := by change 2 < 6; decide
      candidateMeets := polyDeterministic_implies_highProb task unitSeedDist ((1 : ℚ) / 4)
        quarter_bounds.1 quarter_bounds.2.2 candidate hDetMeets
      candidateWithin := fun _ => trivial
      beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
        polyTwoPhase_highProb_not_meets_of_detFail quiet hit rivalDist ((1 : ℚ) / 4)
          quarter_bounds.1 quarter_bounds.2.1 rival fun seed hs =>
            polyTwoPhase_activeRival_detFail quiet hit (hMix seed hs)
              (fun _ _ => polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit
                polyConstZeroAgentF2 (hConstFree.freezesWithWindowOnClass _ 2 0))
              (fun h => Frame2Scope.noConfusion h) (fun h => Frame2Scope.noConfusion h)
      constituentsDistinct := fun h => Frame2Scope.noConfusion h
      naiveWiringCovers := fun h => Frame2Scope.noConfusion h
      nonDecomposable := fun h => Frame2Scope.noConfusion h
      nonFactorized := fun h => Frame2Scope.noConfusion h }⟩

theorem inhabited_polyExpectedRegret {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : PolyExpectedRegretSpec Unit piface (polyTwoPhaseClass quiet hit))
      (publicSolvers : PolyPublicSolverClass piface (fun _ => True))
      (constituents : PolyUncomposedConstituents piface)
      (naiveWiring : PolySoundNaiveWiring piface (fun _ => True) constituents)
      (candidate : SeededPolyAgent Unit piface),
      PolyExpectedRegretResult .monolithicTrackB (polyTwoPhaseClass quiet hit) spec
        (fun _ => True) 2 6 0 false publicSolvers constituents naiveWiring candidate := by
  let spec : PolyExpectedRegretSpec Unit piface (polyTwoPhaseClass quiet hit) :=
    polyTwoPhaseRegretSpec quiet hit unitSeedDist (fun _ => 0)
  let publicSolvers : PolyPublicSolverClass piface (fun _ => True) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => polyConstZeroAgentF2
      within := fun _ _ => trivial }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring : PolySoundNaiveWiring piface (fun _ => True) constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => polyConstZeroAgentF2
      within := fun _ _ => trivial }
  let candidate : SeededPolyAgent Unit piface := ⟨fun _ => polyTwoBitLearner two isHit⟩
  have hConstFree : PolyExperienceFree (polyConstZeroAgentF2 (piface := piface)) :=
    ⟨id, fun _ _ => rfl⟩
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate,
    { beforeHorizon := by decide
      horizonActive := le_rfl
      candidateMeets := fun secret _ _ => by
        have hMet : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret)
            (candidate.agent ()) (0, false) 5).2 = true := by
          cases secret <;>
            simp [PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact, polyTwoPhaseWorld,
              candidate, polyTwoBitLearner, polyBitAct, quietAll, ActionMask.all,
              quietFalse, hitTrue]
        simp [spec, polyTwoPhaseRegretSpec, unitSeedDist_expect, polyTraceOf,
          polyTwoPhaseClass, hMet]
      candidateWithin := fun _ => trivial
      beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
        polyTwoPhase_expectedRegret_not_meets_zero_of_detFail quiet hit rivalDist rival
          fun seed hs =>
            polyTwoPhase_activeRival_detFail quiet hit (hMix seed hs)
              (fun _ _ => polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit
                polyConstZeroAgentF2 (hConstFree.freezesWithWindowOnClass _ 2 0))
              (fun h => Frame2Scope.noConfusion h) (fun h => Frame2Scope.noConfusion h)
      constituentsDistinct := fun h => Frame2Scope.noConfusion h
      naiveWiringCovers := fun h => Frame2Scope.noConfusion h
      nonDecomposable := fun h => Frame2Scope.noConfusion h
      nonFactorized := fun h => Frame2Scope.noConfusion h }⟩

theorem polyTwoPhase_unitSeed_threeQuarters_impossible {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (scope : Frame2Scope) (Within : PolyAgent piface → Prop)
    (cutoff horizon freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PolyPublicSolverClass piface Within)
    (constituents : PolyUncomposedConstituents piface)
    (naiveWiring : PolySoundNaiveWiring piface Within constituents)
    (candidate : SeededPolyAgent Unit piface) :
    ¬ PolyExpectedRegretResult scope (polyTwoPhaseClass quiet hit)
      (polyTwoPhaseRegretSpec quiet hit unitSeedDist (fun _ => (3 : ℚ) / 4))
      Within cutoff horizon freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate := by
  intro res
  let fairCoin : SeededPolyAgent Bool piface := ⟨fun b => polyConstBitAgentF2 two b⟩
  have hFree : ∀ b : Bool, PolyExperienceFree (fairCoin.agent b) := fun _ => ⟨id, fun _ _ => rfl⟩
  have hState5 : ∀ secret b : Bool,
      (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) (polyConstBitAgentF2 two b)
        (0, false) 5).2 = (b == secret) := by
    intro secret b
    have hS4 := (polyTwoPhase_state_even quiet hit secret (polyConstBitAgentF2 two b)).2
    have hStep : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret)
        (polyConstBitAgentF2 two b) (0, false) 5).2 =
        decide ((PolyKernel.actionAt (polyTwoPhaseWorld quiet hit secret)
          (polyConstBitAgentF2 two b) (0, false) 4).val = if secret then 1 else 0) := by
      change ((polyTwoPhaseWorld quiet hit secret).step
        (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret)
          (polyConstBitAgentF2 two b) (0, false) 4)
        (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit secret)
          (polyConstBitAgentF2 two b) (0, false) 4)).2 = _
      rw [hS4]
      rfl
    have hAct : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit secret)
        (polyConstBitAgentF2 two b) (0, false) 4 = polyBitAct two b := by
      unfold PolyKernel.actionAt PolyKernel.perceptAt
      rw [hS4]
      have hAll : (ActionMask.all piface.maxActions).allowed[polyBitAct two b] = true :=
        ActionMask.all_legal (iface := piface) (polyBitAct two b)
      change ((polyConstBitAgentF2 two b).act () quiet).1 = polyBitAct two b
      dsimp only [polyConstBitAgentF2]
      rw [quietAll, hAll]
      rfl
    rw [hStep, hAct]
    cases secret <;> cases b <;> simp [polyBitAct]
  refine res.beatsExperienceFree Bool uniformBoolDist fairCoin (fun b _ => hFree b) ?_
  rw [polyMeetsExpectedRegret_upTo_iff]
  intro secret h _ _
  have hExp : uniformBoolDist.expect (fun b =>
      (polyTwoPhaseRegretSpec quiet hit unitSeedDist (fun _ => (3 : ℚ) / 4)).regret secret h
        (polyTraceOf (polyTwoPhaseWorld quiet hit secret) (fairCoin.agent b) (0, false))) =
      (1 : ℚ) / 2 := by
    rw [uniformBoolDist_expect]
    cases secret
    · simp [polyTwoPhaseRegretSpec, polyTraceOf, fairCoin,
        hState5 false false, hState5 false true]
    · simp [polyTwoPhaseRegretSpec, polyTraceOf, fairCoin,
        hState5 true false, hState5 true true]
  change uniformBoolDist.expect (fun b =>
      (polyTwoPhaseRegretSpec quiet hit unitSeedDist (fun _ => (3 : ℚ) / 4)).regret secret h
        (polyTraceOf (polyTwoPhaseWorld quiet hit secret) (fairCoin.agent b) (0, false))) ≤
    (3 : ℚ) / 4
  rw [hExp]
  exact half_le_three_quarters

theorem polyUniformBoolDist_halfFailure_rejected_at_quarter {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (specHalf specQuarter : PolyHighProbSpec Bool piface (polyTwoPhaseClass quiet hit))
      (halfFail : SeededPolyAgent Bool piface),
      specHalf.dist = uniformBoolDist ∧
      specQuarter.dist = uniformBoolDist ∧
      specHalf.failBound = (1 : ℚ) / 2 ∧
      specQuarter.failBound = (1 : ℚ) / 4 ∧
      PolyMeetsHighProb specHalf halfFail ∧
      ¬ PolyMeetsHighProb specQuarter halfFail := by
  let task := polyTwoPhaseTaskF2 quiet hit
  let specHalf := PolyHighProbSpec.ofPolyTask task uniformBoolDist ((1 : ℚ) / 2)
    half_bounds.1 half_bounds.2
  let specQuarter := PolyHighProbSpec.ofPolyTask task uniformBoolDist ((1 : ℚ) / 4)
    quarter_bounds.1 quarter_bounds.2.2
  let halfFail : SeededPolyAgent Bool piface :=
    ⟨fun s => if s then polyConstZeroAgentF2 else polyTwoBitLearner two isHit⟩
  have hGoodF : task.Goal false
      (polyTraceOf (polyTwoPhaseWorld quiet hit false) (halfFail.agent false) (0, false)) := by
    simp [task, polyTwoPhaseTaskF2, polyTraceOf, PolyKernel.stateAt, PolyKernel.loop,
      PolyKernel.interact, polyTwoPhaseWorld, halfFail, polyTwoBitLearner, polyBitAct,
      quietAll, ActionMask.all, quietFalse]
  have hGoodT : task.Goal true
      (polyTraceOf (polyTwoPhaseWorld quiet hit true) (halfFail.agent false) (0, false)) := by
    simp [task, polyTwoPhaseTaskF2, polyTraceOf, PolyKernel.stateAt, PolyKernel.loop,
      PolyKernel.interact, polyTwoPhaseWorld, halfFail, polyTwoBitLearner, polyBitAct,
      quietAll, ActionMask.all, quietFalse, hitTrue]
  have hFirstLegalAll : (ActionMask.all piface.maxActions).firstLegal.val = 0 := by
    have hFind : findLegal (ActionMask.all piface.maxActions).allowed =
        some ⟨0, piface.maxActions.positive⟩ := by
      unfold findLegal findLegalFrom
      simp [ActionMask.all, piface.maxActions.positive]
    simp [ActionMask.firstLegal, hFind]
  have hConstF : task.Goal false
      (polyTraceOf (polyTwoPhaseWorld quiet hit false) (halfFail.agent true) (0, false)) := by
    have hS4 := (polyTwoPhase_state_even quiet hit false polyConstZeroAgentF2).2
    have hStep : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false)
        polyConstZeroAgentF2 (0, false) 5).2 =
        decide ((PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false)
          polyConstZeroAgentF2 (0, false) 4).val = 0) := by
      change ((polyTwoPhaseWorld quiet hit false).step
        (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) polyConstZeroAgentF2 (0, false) 4)
        (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false)
          polyConstZeroAgentF2 (0, false) 4)).2 = _
      rw [hS4]
      rfl
    have hAct : (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false)
        polyConstZeroAgentF2 (0, false) 4).val = 0 := by
      unfold PolyKernel.actionAt PolyKernel.perceptAt
      rw [hS4]
      change quiet.available.firstLegal.val = 0
      rw [quietAll]
      exact hFirstLegalAll
    change (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false)
      polyConstZeroAgentF2 (0, false) 5).2 = true
    rw [hStep, hAct]
    decide
  have hBadT : ¬ task.Goal true
      (polyTraceOf (polyTwoPhaseWorld quiet hit true) (halfFail.agent true) (0, false)) := by
    have hS4 := (polyTwoPhase_state_even quiet hit true polyConstZeroAgentF2).2
    have hStep : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true)
        polyConstZeroAgentF2 (0, false) 5).2 =
        decide ((PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true)
          polyConstZeroAgentF2 (0, false) 4).val = 1) := by
      change ((polyTwoPhaseWorld quiet hit true).step
        (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) polyConstZeroAgentF2 (0, false) 4)
        (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true)
          polyConstZeroAgentF2 (0, false) 4)).2 = _
      rw [hS4]
      rfl
    have hAct : (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true)
        polyConstZeroAgentF2 (0, false) 4).val = 0 := by
      unfold PolyKernel.actionAt PolyKernel.perceptAt
      rw [hS4]
      change quiet.available.firstLegal.val = 0
      rw [quietAll]
      exact hFirstLegalAll
    change (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true)
      polyConstZeroAgentF2 (0, false) 5).2 ≠ true
    rw [hStep, hAct]
    decide
  refine ⟨specHalf, specQuarter, halfFail, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro idx
    cases idx
    · have hLe : uniformBoolDist.failProb (fun s =>
          ¬ task.Goal false
            (polyTraceOf (polyTwoPhaseWorld quiet hit false) (halfFail.agent s) (0, false))) ≤
          uniformBoolDist.failProb (fun _ => False) :=
        uniformBoolDist.failProb_mono fun s _ hNot => by
          cases s
          · exact hNot hGoodF
          · exact hNot hConstF
      rw [uniformBoolDist.failProb_empty] at hLe
      exact le_trans hLe (le_of_lt half_bounds.1)
    · exact uniformBoolDist_half_accepted_at_half true _ hBadT fun hNot => hNot hGoodT
  · intro hMeets
    exact uniformBoolDist_half_refuted_at_quarter _ ⟨true, hBadT⟩ (hMeets true)

theorem polyParallelChannelFactorization_immune_to_unreachable_and_illegal :
    ∃ (piface : PolyInterface) (task : PolyTask piface)
      (constituents : PolyUncomposedConstituents piface),
      ¬ PolyNonFactorizedOver task constituents := by
  let piface : PolyInterface :=
    { maxActions := ⟨5, by decide⟩
      maxTokens := 0
      maxScalars := 0
      signalCount := 0 }
  let mask4 : ActionMask piface.maxActions :=
    { allowed := #v[true, true, true, true, false]
      nonempty := ⟨⟨0, by decide⟩, by decide⟩ }
  let maskDead : ActionMask piface.maxActions :=
    { allowed := #v[false, true, true, false, false]
      nonempty := ⟨⟨1, by decide⟩, by decide⟩ }
  let percept4 : PolyPercept piface :=
    { obs := ⟨[], by decide, #v[], #v[]⟩
      available := mask4
      reward := .zero
      signals := #v[] }
  let perceptDead : PolyPercept piface :=
    { obs := ⟨[], by decide, #v[], #v[]⟩
      available := maskDead
      reward := .zero
      signals := #v[] }
  let world0 : PolyWorld piface :=
    { State := Option (Bool × Bool)
      step s a :=
        match s with
        | none => none
        | some (b0, b1) =>
          if a.val = 4 then some (b1, b0)
          else some (b0 || decide (a.val / 2 = 1), b1 || decide (a.val % 2 = 1))
      percept s :=
        match s with
        | none => perceptDead
        | some _ => percept4 }
  have hReachSome : ∀ n s,
      PolyReachableWithin world0 (some (false, false)) n s → ∃ b, s = some b := by
    intro n s hReach
    induction hReach with
    | here => exact ⟨(false, false), rfl⟩
    | next _ a _ ih =>
      obtain ⟨⟨b0, b1⟩, rfl⟩ := ih
      by_cases h4 : a.val = 4
      · exact ⟨(b1, b0), by simp [world0, h4]⟩
      · exact ⟨(b0 || decide (a.val / 2 = 1), b1 || decide (a.val % 2 = 1)), by simp [world0, h4]⟩
  have hLegalNe4 : ∀ (b : Bool × Bool) (a : PolyAction piface),
      PolyAction.Legal (world0.percept (some b)).available a → a.val ≠ 4 := by
    intro b a hLeg hEq4
    have hA : a = ⟨4, by decide⟩ := Fin.ext hEq4
    rw [hA] at hLeg
    exact Bool.noConfusion hLeg
  let task : PolyTask piface :=
    { family := ⟨Unit, fun _ => world0, fun _ => some (false, false)⟩
      horizon := 1
      Goal _ tr := (tr 0).1 = some (false, false) ∧ (tr 1).1 = some (true, true)
      withinHorizon _ tr₁ tr₂ hEq h := by
        rw [← hEq 0 (by decide), ← hEq 1 le_rfl]
        exact h
      sameWorld first second _ _ _ h := by
        cases first
        cases second
        exact h }
  let mkConstAgent : PolyAction piface → PolyAgent piface := fun choice =>
    { Memory := Unit
      initial := ()
      act _ p :=
        (if p.available.allowed[choice] = true then choice else p.available.firstLegal, ())
      legal _ p := by
        dsimp only [PolyAction.Legal]
        split
        · rename_i h
          exact h
        · exact p.available.firstLegal_allowed }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Fin 2
      agent j :=
        if j.val = 0 then mkConstAgent ⟨2, by decide⟩
        else mkConstAgent ⟨1, by decide⟩ }
  let rawCombine : (Fin 2 → Bool) → PolyAction piface := fun acts =>
    ⟨(if acts 0 then 2 else 0) + (if acts 1 then 1 else 0),
      by cases acts 0 <;> cases acts 1 <;> decide⟩
  let polyCombine : ActionMask piface.maxActions → (Fin 2 → Bool) → PolyAction piface :=
    fun mask acts =>
      let chosen := rawCombine acts
      if mask.allowed[chosen] = true then chosen else mask.firstLegal
  let sProj : Fin 2 → Unit → Option (Bool × Bool) → Bool := fun j _ s =>
    match s with
    | none => false
    | some (b0, b1) => if j.val = 0 then b0 else b1
  have hMask4All : ∀ b0 b1 : Bool,
      mask4.allowed[(⟨(if b0 then 2 else 0) + (if b1 then 1 else 0),
        by cases b0 <;> cases b1 <;> decide⟩ : PolyAction piface)] = true := by decide
  let split : PolyParallelChannelFactorization task constituents :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := id
      ActChan := fun _ => Bool
      actProj := fun j a =>
        if j.val = 0 then decide (a.val / 2 = 1) else decide (a.val % 2 = 1)
      combine := polyCombine
      combineLegal := fun mask acts _ => by
        dsimp only [polyCombine, PolyAction.Legal]
        split
        · rename_i h
          exact h
        · exact mask.firstLegal_allowed
      actProj_combine := fun _ t _ s hReach j acts _ => by
        obtain ⟨b, rfl⟩ := hReachSome t s hReach
        have hMask4 : mask4.allowed[rawCombine acts] = true :=
          hMask4All (acts 0) (acts 1)
        have hDiv : ∀ b0 b1 : Bool,
            decide (((if b0 then 2 else 0) + (if b1 then 1 else 0)) / 2 = 1) = b0 := by decide
        have hMod : ∀ b0 b1 : Bool,
            decide (((if b0 then 2 else 0) + (if b1 then 1 else 0)) % 2 = 1) = b1 := by decide
        change (if j.val = 0 then
            decide ((polyCombine mask4 acts).val / 2 = 1)
          else
            decide ((polyCombine mask4 acts).val % 2 = 1)) = acts j
        simp only [polyCombine, hMask4, ↓reduceIte]
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => exact hDiv (acts 0) (acts 1)
        | 1, _ => exact hMod (acts 0) (acts 1)
      StateChan := fun _ _ => Bool
      stateProj := sProj
      stepChan := fun _ _ s a => s || a
      nonInterfering := fun j _ t _ s hReach a hLeg => by
        obtain ⟨⟨b0, b1⟩, rfl⟩ := hReachSome t s hReach
        have hNe4 := hLegalNe4 (b0, b1) a hLeg
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, hj0 =>
          change sProj ⟨0, hj0⟩ () (world0.step (some (b0, b1)) a) =
            (b0 || decide (a.val / 2 = 1))
          simp [sProj, world0, hNe4]
        | 1, hj1 =>
          change sProj ⟨1, hj1⟩ () (world0.step (some (b0, b1)) a) =
            (b1 || decide (a.val % 2 = 1))
          simp [sProj, world0, hNe4]
      MemEquiv := fun _ _ _ _ _ => True
      memEquiv_init := fun _ _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ t _ _ _ s₁ s₂ hR₁ hR₂ _ _ => by
            obtain ⟨b₁, rfl⟩ := hReachSome t s₁ hR₁
            obtain ⟨b₂, rfl⟩ := hReachSome t s₂ hR₂
            exact ⟨rfl, fun _ => trivial⟩
        | ⟨1, _⟩ => fun _ t _ _ _ s₁ s₂ hR₁ hR₂ _ _ => by
            obtain ⟨b₁, rfl⟩ := hReachSome t s₁ hR₁
            obtain ⟨b₂, rfl⟩ := hReachSome t s₂ hR₂
            exact ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∧ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ tr hValid hChans => by
        refine ⟨hValid.1, ?_⟩
        obtain ⟨⟨b0, b1⟩, hS1⟩ := hReachSome 1 (tr 1).1 (hValid.reachableWithin le_rfl)
        have h0 : b0 = true := by simpa [sProj, hS1] using hChans.1
        have h1 : b1 = true := by simpa [sProj, hS1] using hChans.2
        rw [hS1, h0, h1]
      constituentsSolve := fun _ => by
        constructor
        · change sProj ⟨0, by decide⟩ () (PolyKernel.stateAt world0 (mkConstAgent ⟨2, by decide⟩)
            (some (false, false)) 1) = true
          simp [sProj, world0, percept4, mask4, mkConstAgent, piface,
            PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact]
        · change sProj ⟨1, by decide⟩ () (PolyKernel.stateAt world0 (mkConstAgent ⟨1, by decide⟩)
            (some (false, false)) 1) = true
          simp [sProj, world0, percept4, mask4, mkConstAgent, piface,
            PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact] }
  exact ⟨piface, task, constituents, fun hNon => hNon ⟨split⟩⟩

private def postHorizonPiface : PolyInterface where
  maxActions := ⟨5, by decide⟩
  maxTokens := 0
  maxScalars := 0
  signalCount := 0

private def postHorizonMask4 : ActionMask postHorizonPiface.maxActions where
  allowed := #v[true, true, true, true, false]
  nonempty := ⟨⟨0, by decide⟩, by decide⟩

private def postHorizonMaskDead : ActionMask postHorizonPiface.maxActions where
  allowed := #v[false, true, true, false, false]
  nonempty := ⟨⟨1, by decide⟩, by decide⟩

private def postHorizonPercept4 : PolyPercept postHorizonPiface where
  obs := ⟨[], by decide, #v[], #v[]⟩
  available := postHorizonMask4
  reward := .zero
  signals := #v[]

private def postHorizonPerceptDead : PolyPercept postHorizonPiface where
  obs := ⟨[], by decide, #v[], #v[]⟩
  available := postHorizonMaskDead
  reward := .zero
  signals := #v[]

private def postHorizonWorld : PolyWorld postHorizonPiface where
  State := Option (ℕ × Bool × Bool)
  step s a :=
    match s with
    | none => none
    | some (k, b0, b1) =>
      if a.val = 4 ∨ 1 ≤ k then some (k + 1, b1, b0)
      else some (k + 1, b0 || decide (a.val / 2 = 1), b1 || decide (a.val % 2 = 1))
  percept s :=
    match s with
    | none => postHorizonPerceptDead
    | some (k, _, _) => if k = 0 then postHorizonPercept4 else postHorizonPerceptDead

private theorem postHorizon_reachBound : ∀ n s,
    PolyReachableWithin postHorizonWorld (some (0, false, false)) n s →
      ∃ k b0 b1, k ≤ n ∧ s = some (k, b0, b1) := by
  intro n s hReach
  induction hReach with
  | here => exact ⟨0, false, false, Nat.zero_le _, rfl⟩
  | next _ a _ ih =>
    obtain ⟨k, b0, b1, hk, rfl⟩ := ih
    by_cases hCoup : a.val = 4 ∨ 1 ≤ k
    · exact ⟨k + 1, b1, b0, Nat.succ_le_succ hk, by simp [postHorizonWorld, hCoup]⟩
    · exact ⟨k + 1, b0 || decide (a.val / 2 = 1), b1 || decide (a.val % 2 = 1),
        Nat.succ_le_succ hk, by simp [postHorizonWorld, hCoup]⟩

private theorem postHorizon_legalNe4 (b0 b1 : Bool) (a : PolyAction postHorizonPiface)
    (hLeg : PolyAction.Legal (postHorizonWorld.percept (some (0, b0, b1))).available a) :
    a.val ≠ 4 := by
  intro hEq4
  have hA : a = ⟨4, by decide⟩ := Fin.ext hEq4
  rw [hA] at hLeg
  simp only [postHorizonWorld, ↓reduceIte, postHorizonPercept4, postHorizonMask4,
    PolyAction.Legal] at hLeg
  exact Bool.noConfusion hLeg

private def postHorizonConstAgent (choice : PolyAction postHorizonPiface) :
    PolyAgent postHorizonPiface where
  Memory := Unit
  initial := ()
  act _ p :=
    (if p.available.allowed[choice] = true then choice else p.available.firstLegal, ())
  legal _ p := by
    dsimp only [PolyAction.Legal]
    split
    · rename_i h
      exact h
    · exact p.available.firstLegal_allowed

private def postHorizonConstituents : PolyUncomposedConstituents postHorizonPiface where
  ConstituentId := Fin 2
  agent j :=
    if j.val = 0 then postHorizonConstAgent ⟨2, by decide⟩
    else postHorizonConstAgent ⟨1, by decide⟩

private def postHorizonRawCombine (acts : Fin 2 → Bool) : PolyAction postHorizonPiface :=
  ⟨(if acts 0 then 2 else 0) + (if acts 1 then 1 else 0),
    by cases acts 0 <;> cases acts 1 <;> decide⟩

private def postHorizonCombine (mask : ActionMask postHorizonPiface.maxActions)
    (acts : Fin 2 → Bool) : PolyAction postHorizonPiface :=
  let chosen := postHorizonRawCombine acts
  if mask.allowed[chosen] = true then chosen else mask.firstLegal

private def postHorizonActProj (j : Fin 2) (a : PolyAction postHorizonPiface) : Bool :=
  if j.val = 0 then decide (a.val / 2 = 1) else decide (a.val % 2 = 1)

private def postHorizonStateProj (j : Fin 2) (_ : Unit) (s : Option (ℕ × Bool × Bool)) : Bool :=
  match s with
  | none => false
  | some (_, b0, b1) => if j.val = 0 then b0 else b1

private theorem postHorizon_combineLegal (mask : ActionMask postHorizonPiface.maxActions)
    (acts : Fin 2 → Bool) :
    PolyAction.Legal mask (postHorizonCombine mask acts) := by
  dsimp only [postHorizonCombine, PolyAction.Legal]
  split
  · rename_i h
    exact h
  · exact mask.firstLegal_allowed

private theorem postHorizon_mask4_all (x y : Bool) :
    postHorizonMask4.allowed[postHorizonRawCombine (fun idx : Fin 2 =>
      if idx.val = 0 then x else y)] = true := by
  cases x <;> cases y <;> decide

private theorem postHorizon_actProj_combine (t : ℕ) (ht : t < 1) (s : postHorizonWorld.State)
    (hReach : PolyReachableWithin postHorizonWorld (some (0, false, false)) t s)
    (j : Fin 2) (acts : Fin 2 → Bool) :
    postHorizonActProj j (postHorizonCombine (postHorizonWorld.percept s).available acts) =
      acts j := by
  obtain ⟨k, b0, b1, hk, rfl⟩ := postHorizon_reachBound t s hReach
  have hkZero : k = 0 := by omega
  subst hkZero
  have hActsEq : acts = (fun idx : Fin 2 => if idx.val = 0 then acts 0 else acts 1) := by
    funext ⟨iv, hi⟩
    match iv, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  have hMask4 : postHorizonMask4.allowed[postHorizonRawCombine acts] = true := by
    rw [hActsEq]
    exact postHorizon_mask4_all (acts 0) (acts 1)
  have hPerc : (postHorizonWorld.percept (some (0, b0, b1))).available = postHorizonMask4 := by
    simp [postHorizonWorld, postHorizonPercept4]
  have hDiv : ∀ x y : Bool,
      decide (((if x then 2 else 0) + (if y then 1 else 0)) / 2 = 1) = x := by decide
  have hMod : ∀ x y : Bool,
      decide (((if x then 2 else 0) + (if y then 1 else 0)) % 2 = 1) = y := by decide
  rw [hPerc]
  dsimp only [postHorizonActProj, postHorizonCombine]
  simp only [hMask4, ↓reduceIte]
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ => exact hDiv (acts 0) (acts 1)
  | 1, _ => exact hMod (acts 0) (acts 1)

private theorem postHorizon_nonInterfering (j : Fin 2) (t : ℕ) (ht : t < 1)
    (s : postHorizonWorld.State)
    (hReach : PolyReachableWithin postHorizonWorld (some (0, false, false)) t s)
    (a : PolyAction postHorizonPiface)
    (hLeg : PolyAction.Legal (postHorizonWorld.percept s).available a) :
    postHorizonStateProj j () (postHorizonWorld.step s a) =
      (postHorizonStateProj j () s || postHorizonActProj j a) := by
  obtain ⟨k, b0, b1, hk, rfl⟩ := postHorizon_reachBound t s hReach
  have hkZero : k = 0 := by omega
  subst hkZero
  have hNe4 := postHorizon_legalNe4 b0 b1 a hLeg
  have hNotCoup : ¬ (a.val = 4 ∨ 1 ≤ (0 : ℕ)) := by omega
  have hStep : postHorizonWorld.step (some (0, b0, b1)) a =
      some (1, b0 || decide (a.val / 2 = 1), b1 || decide (a.val % 2 = 1)) := by
    dsimp only [postHorizonWorld]
    simp only [hNotCoup, ↓reduceIte]
  rw [hStep]
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ => rfl
  | 1, _ => rfl

private theorem postHorizon_percept_eq (t : ℕ) (ht : t < 1) (s : postHorizonWorld.State)
    (hReach : PolyReachableWithin postHorizonWorld (some (0, false, false)) t s) :
    postHorizonWorld.percept s = postHorizonPercept4 := by
  obtain ⟨k, b0, b1, hk, rfl⟩ := postHorizon_reachBound t s hReach
  have hkZero : k = 0 := by omega
  subst hkZero
  rfl

private theorem postHorizon_const0_step1 :
    postHorizonStateProj 0 ()
      (PolyKernel.stateAt postHorizonWorld (postHorizonConstAgent ⟨2, by decide⟩)
        (some (0, false, false)) 1) = true := by
  decide

private theorem postHorizon_const1_step1 :
    postHorizonStateProj 1 ()
      (PolyKernel.stateAt postHorizonWorld (postHorizonConstAgent ⟨1, by decide⟩)
        (some (0, false, false)) 1) = true := by
  decide

private theorem postHorizon_deadMask_nonProduct :
    PolyAction.Legal postHorizonMaskDead ⟨2, by decide⟩ ∧
    postHorizonActProj 0 ⟨2, by decide⟩ = true ∧
    PolyAction.Legal postHorizonMaskDead ⟨1, by decide⟩ ∧
    postHorizonActProj 1 ⟨1, by decide⟩ = true ∧
    ∀ a : PolyAction postHorizonPiface,
      PolyAction.Legal postHorizonMaskDead a →
      ¬ (postHorizonActProj 0 a = true ∧ postHorizonActProj 1 a = true) := by
  refine ⟨by decide, by decide, by decide, by decide, fun ⟨av, ha⟩ hLeg ⟨h0, h1⟩ => ?_⟩
  match av, ha with
  | 0, _ => exact Bool.noConfusion hLeg
  | 1, _ => simp [postHorizonActProj] at h0
  | 2, _ => simp [postHorizonActProj] at h1
  | 3, _ => exact Bool.noConfusion hLeg
  | 4, _ => exact Bool.noConfusion hLeg

private theorem postHorizon_terminal_separation :
    ∃ (s₁ s₂ : postHorizonWorld.State) (a₀ a₁ : PolyAction postHorizonPiface),
      PolyReachableWithin postHorizonWorld (some (0, false, false)) 1 s₁ ∧
      PolyReachableWithin postHorizonWorld (some (0, false, false)) 1 s₂ ∧
      PolyAction.Legal (postHorizonWorld.percept s₁).available a₀ ∧
      PolyAction.Legal (postHorizonWorld.percept s₁).available a₁ ∧
      postHorizonActProj 0 a₀ = true ∧
      postHorizonActProj 1 a₁ = true ∧
      (∀ a : PolyAction postHorizonPiface,
        PolyAction.Legal (postHorizonWorld.percept s₁).available a →
        ¬ (postHorizonActProj 0 a = true ∧ postHorizonActProj 1 a = true)) ∧
      postHorizonStateProj 0 () s₁ = postHorizonStateProj 0 () s₂ ∧
      postHorizonStateProj 0 () (postHorizonWorld.step s₁ a₀) ≠
        postHorizonStateProj 0 () (postHorizonWorld.step s₂ a₀) := by
  have hReach1 :
      PolyReachableWithin postHorizonWorld (some (0, false, false)) 1 (some (1, true, false)) := by
    have hLeg2 : PolyAction.Legal (postHorizonWorld.percept (some (0, false, false))).available
        ⟨2, by decide⟩ := by decide
    simpa [postHorizonWorld] using
      PolyReachableWithin.next (PolyReachableWithin.here (bound := 0)) ⟨2, by decide⟩ hLeg2
  have hReach2 :
      PolyReachableWithin postHorizonWorld (some (0, false, false)) 1 (some (1, true, true)) := by
    have hLeg3 : PolyAction.Legal (postHorizonWorld.percept (some (0, false, false))).available
        ⟨3, by decide⟩ := by decide
    simpa [postHorizonWorld] using
      PolyReachableWithin.next (PolyReachableWithin.here (bound := 0)) ⟨3, by decide⟩ hLeg3
  obtain ⟨hLeg2, hP2, hLeg1, hP1, hNoProd⟩ := postHorizon_deadMask_nonProduct
  refine ⟨some (1, true, false), some (1, true, true), ⟨2, by decide⟩, ⟨1, by decide⟩,
    hReach1, hReach2, hLeg2, hLeg1, hP2, hP1, hNoProd, rfl, by decide⟩

private def postHorizonFamily : PolyWorldClass postHorizonPiface where
  Index := Unit
  world _ := postHorizonWorld
  start _ := some (0, false, false)

theorem polyParallelChannelFactorization_immune_to_postHorizon_coupling :
    ∃ (piface : PolyInterface) (task : PolyTask piface)
      (constituents : PolyUncomposedConstituents piface)
      (split : PolyParallelChannelFactorization task constituents),
      task.horizon = 1 ∧
      ¬ PolyNonFactorizedOver task constituents ∧
      ∃ (i : task.family.Index) (s₁ s₂ : (task.family.world i).State)
        (a₀ a₁ : PolyAction piface) (h0 : 0 < split.k) (h1 : 1 < split.k),
        PolyReachableWithin (task.family.world i) (task.family.start i) task.horizon s₁ ∧
        PolyReachableWithin (task.family.world i) (task.family.start i) task.horizon s₂ ∧
        PolyAction.Legal ((task.family.world i).percept s₁).available a₀ ∧
        PolyAction.Legal ((task.family.world i).percept s₁).available a₁ ∧
        (∀ a : PolyAction piface,
          PolyAction.Legal ((task.family.world i).percept s₁).available a →
          ¬ (split.actProj ⟨0, h0⟩ a = split.actProj ⟨0, h0⟩ a₀ ∧
             split.actProj ⟨1, h1⟩ a = split.actProj ⟨1, h1⟩ a₁)) ∧
        split.stateProj ⟨0, h0⟩ i s₁ = split.stateProj ⟨0, h0⟩ i s₂ ∧
        split.stateProj ⟨0, h0⟩ i ((task.family.world i).step s₁ a₀) ≠
          split.stateProj ⟨0, h0⟩ i ((task.family.world i).step s₂ a₀) := by
  let task : PolyTask postHorizonPiface :=
    { family := postHorizonFamily
      horizon := 1
      Goal _ tr :=
        (tr 0).1 = some (0, false, false) ∧
        ∃ k, (tr 1).1 = some (k, true, true)
      withinHorizon _ tr₁ tr₂ hEq h := by
        rw [← hEq 0 (by decide), ← hEq 1 le_rfl]
        exact h
      sameWorld first second _ _ _ h := by
        cases first
        cases second
        exact h }
  let split : PolyParallelChannelFactorization task postHorizonConstituents :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := id
      ActChan := fun _ => Bool
      actProj := postHorizonActProj
      combine := postHorizonCombine
      combineLegal := fun mask acts _ => postHorizon_combineLegal mask acts
      actProj_combine := fun _ t ht s hReach j acts _ =>
        postHorizon_actProj_combine t ht s hReach j acts
      StateChan := fun _ _ => Bool
      stateProj := postHorizonStateProj
      stepChan := fun _ _ s a => s || a
      nonInterfering := fun j _ t ht s hReach a hLeg =>
        postHorizon_nonInterfering j t ht s hReach a hLeg
      MemEquiv := fun _ _ _ _ _ => True
      memEquiv_init := fun _ _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ => by
            cases m₁
            cases m₂
            have hP1 := postHorizon_percept_eq t ht s₁ hR₁
            have hP2 := postHorizon_percept_eq t ht s₂ hR₂
            change _ = _ ∧ _
            dsimp only [task, postHorizonFamily]
            rw [hP1, hP2]
            exact ⟨rfl, fun _ => trivial⟩
        | ⟨1, _⟩ => fun _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ => by
            cases m₁
            cases m₂
            have hP1 := postHorizon_percept_eq t ht s₁ hR₁
            have hP2 := postHorizon_percept_eq t ht s₂ hR₂
            change _ = _ ∧ _
            dsimp only [task, postHorizonFamily]
            rw [hP1, hP2]
            exact ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∧ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ tr hValid hChans => by
        refine ⟨hValid.1, ?_⟩
        obtain ⟨k, b0, b1, _, hS1⟩ := postHorizon_reachBound 1 (tr 1).1
          (hValid.reachableWithin le_rfl)
        have h0 : b0 = true := by simpa [postHorizonStateProj, hS1] using hChans.1
        have h1 : b1 = true := by simpa [postHorizonStateProj, hS1] using hChans.2
        exact ⟨k, by rw [hS1, h0, h1]⟩
      constituentsSolve := fun i => by
        cases i
        refine ⟨?_, ?_⟩
        · simpa [task, postHorizonFamily, postHorizonConstituents, polyTraceOf] using
            postHorizon_const0_step1
        · simpa [task, postHorizonFamily, postHorizonConstituents, polyTraceOf] using
            postHorizon_const1_step1 }
  obtain ⟨s₁, s₂, a₀, a₁, hR1, hR2, hL0, hL1, hP0, hP1, hNoProd, hEq0, hStepNe⟩ :=
    postHorizon_terminal_separation
  refine ⟨postHorizonPiface, task, postHorizonConstituents, split, rfl,
    fun hNon => hNon ⟨split⟩,
    (), s₁, s₂, a₀, a₁, Nat.zero_lt_two, Nat.one_lt_two, hR1, hR2, hL0, hL1, ?_, hEq0, hStepNe⟩
  intro a hLeg ⟨ha0, ha1⟩
  exact hNoProd a hLeg ⟨ha0.trans hP0, ha1.trans hP1⟩

private def postHorizonRegretVal (s : Option (ℕ × Bool × Bool)) : ℚ :=
  match s with
  | none => 2
  | some (_, b0, b1) => (if b0 then (0 : ℚ) else 1) + (if b1 then (0 : ℚ) else 1)

private theorem postHorizonRegretVal_nonneg (s : Option (ℕ × Bool × Bool)) :
    0 ≤ postHorizonRegretVal s := by
  cases s with
  | none => exact le_of_lt two_pos_rat
  | some v =>
    rcases v with ⟨_, b0, b1⟩
    cases b0 <;> cases b1
    · exact add_nonneg zero_le_one zero_le_one
    · exact add_nonneg zero_le_one le_rfl
    · exact add_nonneg le_rfl zero_le_one
    · exact add_nonneg le_rfl le_rfl

theorem polyExpectedRegretParallelChannelFactorization_immune_to_postHorizon_coupling :
    ∃ (piface : PolyInterface) (family : PolyWorldClass piface)
      (spec : PolyExpectedRegretSpec Unit piface family)
      (constituents : PolyUncomposedConstituents piface)
      (split : PolyExpectedRegretParallelChannelFactorization spec 1 constituents),
      ¬ PolyExpectedRegretNonFactorizedOver spec 1 constituents ∧
      ∃ (i : family.Index) (s₁ s₂ : (family.world i).State)
        (a₀ a₁ : PolyAction piface) (h0 : 0 < split.k) (h1 : 1 < split.k),
        PolyReachableWithin (family.world i) (family.start i) 1 s₁ ∧
        PolyReachableWithin (family.world i) (family.start i) 1 s₂ ∧
        PolyAction.Legal ((family.world i).percept s₁).available a₀ ∧
        PolyAction.Legal ((family.world i).percept s₁).available a₁ ∧
        (∀ a : PolyAction piface,
          PolyAction.Legal ((family.world i).percept s₁).available a →
          ¬ (split.actProj ⟨0, h0⟩ a = split.actProj ⟨0, h0⟩ a₀ ∧
             split.actProj ⟨1, h1⟩ a = split.actProj ⟨1, h1⟩ a₁)) ∧
        split.stateProj ⟨0, h0⟩ i s₁ = split.stateProj ⟨0, h0⟩ i s₂ ∧
        split.stateProj ⟨0, h0⟩ i ((family.world i).step s₁ a₀) ≠
          split.stateProj ⟨0, h0⟩ i ((family.world i).step s₂ a₀) := by
  let spec : PolyExpectedRegretSpec Unit postHorizonPiface postHorizonFamily :=
    { dist := unitSeedDist
      regret := fun _ _ tr => postHorizonRegretVal (tr 1).1
      regretNonneg := fun _ _ tr => postHorizonRegretVal_nonneg (tr 1).1
      minHorizon := 1
      withinHorizon := fun _ h hMin tr₁ tr₂ hEq => by
        rw [hEq 1 hMin]
      bound := fun _ => 0
      sameWorld := fun first second _ _ _ _ => by
        cases first
        cases second
        rfl }
  let split :
      PolyExpectedRegretParallelChannelFactorization spec 1 postHorizonConstituents :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := fun j => ⟨fun _ => postHorizonConstituents.agent j⟩
      memberMix := fun j _ _ => ⟨j, rfl⟩
      ActChan := fun _ => Bool
      actProj := postHorizonActProj
      combine := postHorizonCombine
      combineLegal := fun mask acts _ => postHorizon_combineLegal mask acts
      actProj_combine := fun _ t ht s hReach j acts _ =>
        postHorizon_actProj_combine t ht s hReach j acts
      StateChan := fun _ _ => Bool
      stateProj := postHorizonStateProj
      stepChan := fun _ _ s a => s || a
      nonInterfering := fun j _ t ht s hReach a hLeg =>
        postHorizon_nonInterfering j t ht s hReach a hLeg
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ => by
            cases m₁
            cases m₂
            have hP1 := postHorizon_percept_eq t ht s₁ hR₁
            have hP2 := postHorizon_percept_eq t ht s₂ hR₂
            change _ = _ ∧ _
            dsimp only [postHorizonFamily]
            rw [hP1, hP2]
            exact ⟨rfl, fun _ => trivial⟩
        | ⟨1, _⟩ => fun _ _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ => by
            cases m₁
            cases m₂
            have hP1 := postHorizon_percept_eq t ht s₁ hR₁
            have hP2 := postHorizon_percept_eq t ht s₂ hR₂
            change _ = _ ∧ _
            dsimp only [postHorizonFamily]
            rw [hP1, hP2]
            exact ⟨rfl, fun _ => trivial⟩
      jointRegret := fun _ _ ch =>
        (if (ch 0).1 ⟨1, by decide⟩ then (0 : ℚ) else 1) +
        (if (ch 1).1 ⟨1, by decide⟩ then (0 : ℚ) else 1)
      regretLeJoint := fun _ h hMin hLe tr hValid => by
        have hEq1 : h = 1 := Nat.le_antisymm hLe hMin
        subst hEq1
        obtain ⟨k, b0, b1, _, hS1⟩ := postHorizon_reachBound 1 (tr 1).1
          (hValid.reachableWithin le_rfl)
        change postHorizonRegretVal (tr 1).1 ≤
          (if postHorizonStateProj 0 () (tr 1).1 then (0 : ℚ) else 1) +
          (if postHorizonStateProj 1 () (tr 1).1 then (0 : ℚ) else 1)
        rw [hS1]
        exact le_rfl
      jointExpectBound := fun i h hMin hLe => by
        cases i
        have hEq1 : h = 1 := Nat.le_antisymm hLe hMin
        subst hEq1
        change unitSeedDist.expect (fun _ =>
          (if postHorizonStateProj 0 () (PolyKernel.stateAt postHorizonWorld
              (postHorizonConstAgent ⟨2, by decide⟩) (some (0, false, false)) 1)
              then (0 : ℚ) else 1) +
          (if postHorizonStateProj 1 () (PolyKernel.stateAt postHorizonWorld
              (postHorizonConstAgent ⟨1, by decide⟩) (some (0, false, false)) 1)
              then (0 : ℚ) else 1)) ≤ 0
        rw [unitSeedDist_expect, postHorizon_const0_step1, postHorizon_const1_step1]
        simp }
  obtain ⟨s₁, s₂, a₀, a₁, hR1, hR2, hL0, hL1, hP0, hP1, hNoProd, hEq0, hStepNe⟩ :=
    postHorizon_terminal_separation
  refine ⟨postHorizonPiface, postHorizonFamily, spec, postHorizonConstituents, split,
    fun hNon => hNon Unit unitSeedDist ⟨split⟩,
    (), s₁, s₂, a₀, a₁, Nat.zero_lt_two, Nat.one_lt_two, hR1, hR2, hL0, hL1, ?_, hEq0, hStepNe⟩
  intro a hLeg ⟨ha0, ha1⟩
  exact hNoProd a hLeg ⟨ha0.trans hP0, ha1.trans hP1⟩

private def polyUnionPiface : PolyInterface where
  maxActions := ⟨3, by decide⟩
  maxTokens := 1
  maxScalars := 0
  signalCount := 0

private def polyUnionPercept (tok : Features.SensorWord) (rew : Binary32) :
    PolyPercept polyUnionPiface where
  obs := ⟨[tok], le_rfl, #v[], #v[]⟩
  available := ActionMask.all polyUnionPiface.maxActions
  reward := rew
  signals := #v[]

private def polyUnionQuiet : PolyPercept polyUnionPiface :=
  polyUnionPercept ⟨0, 0⟩ .zero

private def polyUnionHit : PolyPercept polyUnionPiface :=
  polyUnionPercept ⟨0, 0⟩ .one

private def polyUnionCue (c : Fin 3) : PolyPercept polyUnionPiface :=
  polyUnionPercept ⟨0, c.val.toUInt64⟩ .zero

private def polyUnionWorld (idx : Fin 3 ⊕ Fin 3) : PolyWorld polyUnionPiface where
  State := ℕ × Bool
  step st a :=
    match idx with
    | Sum.inl s =>
      if st.1 = 0 ∨ st.1 = 1 ∨ st.1 = 3 then
        (st.1 + 1, decide (a.val = s.val))
      else
        (st.1 + 1, false)
    | Sum.inr c =>
      if st.1 = 3 then (4, decide (a.val = c.val)) else (st.1 + 1, false)
  percept st :=
    match idx with
    | Sum.inl _ => if st.2 then polyUnionHit else polyUnionQuiet
    | Sum.inr c => if st.1 = 3 then polyUnionCue c else polyUnionQuiet

private def polyUnionClass : PolyWorldClass polyUnionPiface where
  Index := Fin 3 ⊕ Fin 3
  world := polyUnionWorld
  start _ := (0, false)

private theorem polyUnion_index_eq {first second : Fin 3 ⊕ Fin 3}
    (hw : polyUnionWorld first = polyUnionWorld second) : first = second := by
  have hStep : (polyUnionWorld first).step = (polyUnionWorld second).step :=
    eq_of_heq (polyWorld_step_heq_f2 hw)
  cases first with
  | inl s1 =>
    cases second with
    | inl s2 =>
      have hEval := congrFun (congrFun hStep (0, false)) s1
      have hEq : s1.val = s2.val := by simpa [polyUnionWorld] using hEval
      exact congrArg Sum.inl (Fin.ext hEq)
    | inr c2 =>
      have hEval := congrFun (congrFun hStep (0, false)) s1
      simp [polyUnionWorld] at hEval
  | inr c1 =>
    cases second with
    | inl s2 =>
      have hEval := congrFun (congrFun hStep (0, false)) s2
      simp [polyUnionWorld] at hEval
    | inr c2 =>
      have hEval := congrFun (congrFun hStep (3, false)) c1
      have hEq : c1.val = c2.val := by simpa [polyUnionWorld] using hEval
      exact congrArg Sum.inr (Fin.ext hEq)

private def polyUnionChoose (p : PolyPercept polyUnionPiface) (a : PolyAction polyUnionPiface) :
    PolyAction polyUnionPiface :=
  if p.available.allowed[a] = true then a else p.available.firstLegal

private theorem polyUnionChoose_legal (p : PolyPercept polyUnionPiface)
    (a : PolyAction polyUnionPiface) :
    PolyAction.Legal p.available (polyUnionChoose p a) := by
  dsimp only [polyUnionChoose, PolyAction.Legal]
  split
  · rename_i h; exact h
  · exact p.available.firstLegal_allowed

private theorem polyUnionChoose_all (a : PolyAction polyUnionPiface) (tok : Features.SensorWord)
    (rew : Binary32) :
    polyUnionChoose (polyUnionPercept tok rew) a = a := by
  dsimp only [polyUnionChoose, polyUnionPercept]
  have hAll : (ActionMask.all polyUnionPiface.maxActions).allowed[a] = true :=
    ActionMask.all_legal a
  simp [hAll]

private def polyUnionRewardOnlyLearner : PolyAgent polyUnionPiface where
  Memory := Fin 4 × Fin 3
  initial := (⟨0, by decide⟩, ⟨2, by decide⟩)
  act mem p :=
    match mem.1.val with
    | 0 => (polyUnionChoose p ⟨0, by decide⟩, (⟨1, by decide⟩, ⟨2, by decide⟩))
    | 1 =>
      (polyUnionChoose p ⟨1, by decide⟩,
        (⟨2, by decide⟩, if p.reward == .one then ⟨0, by decide⟩ else ⟨2, by decide⟩))
    | 2 =>
      let tgt : Fin 3 :=
        if mem.2.val = 0 then ⟨0, by decide⟩
        else if p.reward == .one then ⟨1, by decide⟩
        else ⟨2, by decide⟩
      (polyUnionChoose p ⟨0, by decide⟩, (⟨3, by decide⟩, tgt))
    | _ => (polyUnionChoose p mem.2, mem)
  legal mem p := by
    dsimp only
    split <;> exact polyUnionChoose_legal p _

private theorem polyUnionRewardOnlyLearner_runsAsRewardOnly :
    PolyRunsAsRewardOnly polyUnionClass polyUnionRewardOnlyLearner := by
  refine polySignalOnly_runsAsRewardOnly fun mem p₁ p₂ hRew hAvail _ => ?_
  dsimp only [polyUnionRewardOnlyLearner, polyUnionChoose]
  split <;> simp [hRew, hAvail]

private def polyUnionReadCue (p : PolyPercept polyUnionPiface) : Fin 3 :=
  match p.obs.tokens with
  | w :: _ =>
    if w.value == 1 then ⟨1, by decide⟩
    else if w.value == 2 then ⟨2, by decide⟩
    else ⟨0, by decide⟩
  | [] => ⟨0, by decide⟩

private def polyUnionReactivePerceiver : PolyAgent polyUnionPiface where
  Memory := Unit
  initial := ()
  act _ p := (polyUnionChoose p (polyUnionReadCue p), ())
  legal _ p := polyUnionChoose_legal p _

private theorem polyUnionReactivePerceiver_isReactive :
    PolyReactive polyUnionReactivePerceiver :=
  ⟨fun p => polyUnionChoose p (polyUnionReadCue p), fun _ _ => rfl⟩

private theorem polyUnionRewardOnlyLearner_solves_inl (s : Fin 3) :
    (PolyKernel.stateAt (polyUnionWorld (Sum.inl s))
      polyUnionRewardOnlyLearner (0, false) 4).2 = true := by
  have hCases : s = 0 ∨ s = 1 ∨ s = 2 := by
    rcases s with ⟨sv, hs⟩
    match sv, hs with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr rfl)
  rcases hCases with rfl | rfl | rfl <;> decide

private theorem polyUnionReactivePerceiver_solves_inr (c : Fin 3) :
    (PolyKernel.stateAt (polyUnionWorld (Sum.inr c))
      polyUnionReactivePerceiver (0, false) 4).2 = true := by
  have hCases : c = 0 ∨ c = 1 ∨ c = 2 := by
    rcases c with ⟨cv, hc⟩
    match cv, hc with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr rfl)
  rcases hCases with rfl | rfl | rfl <;> decide

private theorem polyUnion_inl_state3 (s : Fin 3) (agent : PolyAgent polyUnionPiface) :
    PolyKernel.stateAt (polyUnionWorld (Sum.inl s)) agent (0, false) 3 = (3, false) := by
  have h1 : (PolyKernel.stateAt (polyUnionWorld (Sum.inl s)) agent (0, false) 1).1 = 1 := rfl
  have h2 : (PolyKernel.stateAt (polyUnionWorld (Sum.inl s)) agent (0, false) 2).1 = 2 := by
    set st1 := PolyKernel.stateAt (polyUnionWorld (Sum.inl s)) agent (0, false) 1
    set act1 := PolyKernel.actionAt (polyUnionWorld (Sum.inl s)) agent (0, false) 1
    change ((polyUnionWorld (Sum.inl s)).step st1 act1).1 = 2
    dsimp only [polyUnionWorld]
    rw [h1]
    simp
  set st2 := PolyKernel.stateAt (polyUnionWorld (Sum.inl s)) agent (0, false) 2
  set act2 := PolyKernel.actionAt (polyUnionWorld (Sum.inl s)) agent (0, false) 2
  change (polyUnionWorld (Sum.inl s)).step st2 act2 = (3, false)
  dsimp only [polyUnionWorld]
  rw [h2]
  simp

private theorem polyUnion_frozen0_sum_ge_two (rival : PolyAgent polyUnionPiface)
    (frozen : PolyFreezesWithWindowOnClass polyUnionClass rival 0 0) :
    (2 : ℚ) ≤
      (if (PolyKernel.stateAt (polyUnionWorld (Sum.inl ⟨0, by decide⟩))
          rival (0, false) 4).2 then (0 : ℚ) else 1) +
      (if (PolyKernel.stateAt (polyUnionWorld (Sum.inl ⟨1, by decide⟩))
          rival (0, false) 4).2 then (0 : ℚ) else 1) +
      (if (PolyKernel.stateAt (polyUnionWorld (Sum.inl ⟨2, by decide⟩))
          rival (0, false) 4).2 then (0 : ℚ) else 1) := by
  have hActEq : ∀ s : Fin 3,
      PolyKernel.actionAt (polyUnionWorld (Sum.inl s)) rival (0, false) 3 =
        PolyKernel.actionAt (polyUnionWorld (Sum.inl ⟨0, by decide⟩)) rival (0, false) 3 := by
    intro s
    have hEq := (frozen (Sum.inl ⟨0, by decide⟩)).actionAt_eq_of_recent_eq
      (w₂ := polyUnionWorld (Sum.inl s)) (s₂ := (0, false))
      (later := 3) rfl fun k hle hwin => by
        have hk3 : k = 3 := by omega
        subst hk3
        unfold PolyKernel.perceptAt
        dsimp only [polyUnionClass]
        rw [polyUnion_inl_state3, polyUnion_inl_state3]
        rfl
    exact hEq.symm
  have hEval : ∀ s : Fin 3,
      (PolyKernel.stateAt (polyUnionWorld (Sum.inl s)) rival (0, false) 4).2 =
        decide ((PolyKernel.actionAt (polyUnionWorld (Sum.inl ⟨0, by decide⟩))
          rival (0, false) 3).val = s.val) := by
    intro s
    change ((polyUnionWorld (Sum.inl s)).step
      (PolyKernel.stateAt (polyUnionWorld (Sum.inl s)) rival (0, false) 3)
      (PolyKernel.actionAt (polyUnionWorld (Sum.inl s)) rival (0, false) 3)).2 = _
    rw [polyUnion_inl_state3, hActEq s]
    rfl
  rw [hEval ⟨0, by decide⟩, hEval ⟨1, by decide⟩, hEval ⟨2, by decide⟩]
  exact fin3_miss_sum_ge_two _

private theorem polyUnion_rewardOnly_sum_ge_two (rival : PolyAgent polyUnionPiface)
    (blind : PolyRunsAsRewardOnly polyUnionClass rival) :
    (2 : ℚ) ≤
      (if (PolyKernel.stateAt (polyUnionWorld (Sum.inr ⟨0, by decide⟩))
          rival (0, false) 4).2 then (0 : ℚ) else 1) +
      (if (PolyKernel.stateAt (polyUnionWorld (Sum.inr ⟨1, by decide⟩))
          rival (0, false) 4).2 then (0 : ℚ) else 1) +
      (if (PolyKernel.stateAt (polyUnionWorld (Sum.inr ⟨2, by decide⟩))
          rival (0, false) 4).2 then (0 : ℚ) else 1) := by
  obtain ⟨shadow, hDriven, hTrace⟩ := blind
  have hActEq : ∀ c : Fin 3,
      PolyKernel.actionAt (polyUnionWorld (Sum.inr c)) shadow (0, false) 3 =
        PolyKernel.actionAt (polyUnionWorld (Sum.inr ⟨0, by decide⟩)) shadow (0, false) 3 := by
    intro c
    rw [PolyKernel.actionAt_response (polyUnionWorld (Sum.inr c)) shadow (0, false) 3,
      PolyKernel.actionAt_response (polyUnionWorld (Sum.inr ⟨0, by decide⟩))
        shadow (0, false) 3]
    refine hDriven _ _ 3 fun k hk => ?_
    match k with
    | 0 => exact ⟨rfl, rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl, rfl⟩
    | 2 => exact ⟨rfl, rfl, rfl⟩
    | 3 => exact ⟨rfl, rfl, rfl⟩
    | _ + 4 => omega
  have hEval : ∀ c : Fin 3,
      (PolyKernel.stateAt (polyUnionWorld (Sum.inr c)) rival (0, false) 4).2 =
        decide ((PolyKernel.actionAt (polyUnionWorld (Sum.inr ⟨0, by decide⟩))
          shadow (0, false) 3).val = c.val) := by
    intro c
    have hT := (hTrace (Sum.inr c) 4).1
    dsimp only [polyUnionClass] at hT
    rw [hT]
    change ((polyUnionWorld (Sum.inr c)).step (3, false)
      (PolyKernel.actionAt (polyUnionWorld (Sum.inr c)) shadow (0, false) 3)).2 = _
    rw [hActEq c]
    rfl
  rw [hEval ⟨0, by decide⟩, hEval ⟨1, by decide⟩, hEval ⟨2, by decide⟩]
  exact fin3_miss_sum_ge_two _

theorem polyUnionRivalMix_refuted_by_expectedRegret :
    ∃ (piface : PolyInterface) (family : PolyWorldClass piface)
      (spec : PolyExpectedRegretSpec Bool piface family)
      (coinFlip : SeededPolyAgent Bool piface),
      PolyMeetsExpectedRegret (spec.upTo 4) coinFlip ∧
      (∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
          (rival : SeededPolyAgent RivalSeed piface),
        (∀ s ∈ rivalDist.support, PolyExperienceFree (rival.agent s)) →
        ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival) ∧
      (∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
          (rival : SeededPolyAgent RivalSeed piface),
        (∀ s ∈ rivalDist.support, PolyReactive (rival.agent s)) →
        ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival) ∧
      (∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
          (rival : SeededPolyAgent RivalSeed piface),
        (∀ s ∈ rivalDist.support, PolyRunsAsRewardOnly family (rival.agent s)) →
        ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival) ∧
      (∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
          (rival : SeededPolyAgent RivalSeed piface),
        (∀ s ∈ rivalDist.support, PolyFreezesWithWindowOnClass family (rival.agent s) 0 0) →
        ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival) ∧
      ∀ (Within : PolyAgent piface → Prop) (scope : Frame2Scope)
        (publicSolvers : PolyPublicSolverClass piface Within)
        (constituents : PolyUncomposedConstituents piface)
        (naiveWiring : PolySoundNaiveWiring piface Within constituents),
        ¬ PolyExpectedRegretResult scope family spec Within 0 4 0 true
          publicSolvers constituents naiveWiring coinFlip := by
  let spec : PolyExpectedRegretSpec Bool polyUnionPiface polyUnionClass :=
    { dist := uniformBoolDist
      regret := fun _ _ tr => if (tr 4).1.2 then 0 else 1
      regretNonneg := fun _ _ tr => by cases (tr 4).1.2 <;> [exact zero_le_one; exact le_rfl]
      minHorizon := 4
      withinHorizon := fun _ h hMin tr₁ tr₂ hEq => by rw [hEq 4 hMin]
      bound := fun _ => (1 : ℚ) / 2
      sameWorld := fun first second hw _ _ _ => by
        have hEq := polyUnion_index_eq hw
        subst hEq
        rfl }
  let coinFlip : SeededPolyAgent Bool polyUnionPiface :=
    ⟨fun b => if b then polyUnionReactivePerceiver else polyUnionRewardOnlyLearner⟩
  have hMeets : PolyMeetsExpectedRegret (spec.upTo 4) coinFlip := by
    rw [polyMeetsExpectedRegret_upTo_iff]
    intro idx h hMin hLe
    have hEq4 : h = 4 := Nat.le_antisymm hLe hMin
    subst hEq4
    change uniformBoolDist.expect (fun b =>
      if (PolyKernel.stateAt (polyUnionWorld idx) (coinFlip.agent b) (0, false) 4).2
      then (0 : ℚ) else 1) ≤ (1 : ℚ) / 2
    rw [uniformBoolDist_expect]
    cases idx with
    | inl s =>
      have hWin := polyUnionRewardOnlyLearner_solves_inl s
      simp only [coinFlip, Bool.false_eq_true, ↓reduceIte, hWin]
      exact half_zero_plus_half_bool_le _
    | inr c =>
      have hWin := polyUnionReactivePerceiver_solves_inr c
      simp only [coinFlip, ↓reduceIte, Bool.false_eq_true, hWin]
      exact half_bool_plus_half_zero_le _
  have hFrozFail : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededPolyAgent RivalSeed polyUnionPiface),
      (∀ s ∈ rivalDist.support, PolyFreezesWithWindowOnClass polyUnionClass (rival.agent s) 0 0) →
      ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival := by
    intro RivalSeed rivalDist rival hFroz hMet
    rw [polyMeetsExpectedRegret_upTo_iff] at hMet
    have h0 := hMet (Sum.inl ⟨0, by decide⟩) 4 le_rfl le_rfl
    have h1 := hMet (Sum.inl ⟨1, by decide⟩) 4 le_rfl le_rfl
    have h2 := hMet (Sum.inl ⟨2, by decide⟩) 4 le_rfl le_rfl
    have hSumGe : (2 : ℚ) ≤
        rivalDist.expect (fun s =>
          if (PolyKernel.stateAt (polyUnionWorld (Sum.inl ⟨0, by decide⟩))
            (rival.agent s) (0, false) 4).2 then (0 : ℚ) else 1) +
        rivalDist.expect (fun s =>
          if (PolyKernel.stateAt (polyUnionWorld (Sum.inl ⟨1, by decide⟩))
            (rival.agent s) (0, false) 4).2 then (0 : ℚ) else 1) +
        rivalDist.expect (fun s =>
          if (PolyKernel.stateAt (polyUnionWorld (Sum.inl ⟨2, by decide⟩))
            (rival.agent s) (0, false) 4).2 then (0 : ℚ) else 1) := by
      rw [← rivalDist.expect_add, ← rivalDist.expect_add, ← rivalDist.expect_const (2 : ℚ)]
      exact rivalDist.expect_mono fun s hs =>
        polyUnion_frozen0_sum_ge_two (rival.agent s) (hFroz s hs)
    exact three_le_half_sum_impossible hSumGe h0 h1 h2
  have hRewFail : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededPolyAgent RivalSeed polyUnionPiface),
      (∀ s ∈ rivalDist.support, PolyRunsAsRewardOnly polyUnionClass (rival.agent s)) →
      ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival := by
    intro RivalSeed rivalDist rival hBlind hMet
    rw [polyMeetsExpectedRegret_upTo_iff] at hMet
    have h0 := hMet (Sum.inr ⟨0, by decide⟩) 4 le_rfl le_rfl
    have h1 := hMet (Sum.inr ⟨1, by decide⟩) 4 le_rfl le_rfl
    have h2 := hMet (Sum.inr ⟨2, by decide⟩) 4 le_rfl le_rfl
    have hSumGe : (2 : ℚ) ≤
        rivalDist.expect (fun s =>
          if (PolyKernel.stateAt (polyUnionWorld (Sum.inr ⟨0, by decide⟩))
            (rival.agent s) (0, false) 4).2 then (0 : ℚ) else 1) +
        rivalDist.expect (fun s =>
          if (PolyKernel.stateAt (polyUnionWorld (Sum.inr ⟨1, by decide⟩))
            (rival.agent s) (0, false) 4).2 then (0 : ℚ) else 1) +
        rivalDist.expect (fun s =>
          if (PolyKernel.stateAt (polyUnionWorld (Sum.inr ⟨2, by decide⟩))
            (rival.agent s) (0, false) 4).2 then (0 : ℚ) else 1) := by
      rw [← rivalDist.expect_add, ← rivalDist.expect_add, ← rivalDist.expect_const (2 : ℚ)]
      exact rivalDist.expect_mono fun s hs =>
        polyUnion_rewardOnly_sum_ge_two (rival.agent s) (hBlind s hs)
    exact three_le_half_sum_impossible hSumGe h0 h1 h2
  refine ⟨polyUnionPiface, polyUnionClass, spec, coinFlip, hMeets,
    fun _ d r hFree =>
      hFrozFail _ d r fun s hs => (hFree s hs).freezesWithWindowOnClass polyUnionClass 0 0,
    fun _ d r hReact =>
      hFrozFail _ d r fun s hs => (hReact s hs).freezesWithWindowOnClass polyUnionClass 0 0,
    hRewFail,
    hFrozFail,
    fun Within scope publicSolvers constituents naiveWiring res => ?_⟩
  refine res.refuses_unionRivalMixture ?_
  intro b _
  cases b
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, polyUnionRewardOnlyLearner_runsAsRewardOnly⟩))
  · exact Or.inr (Or.inl polyUnionReactivePerceiver_isReactive)

private def polyJointChanPiface : PolyInterface where
  maxActions := ⟨4, by decide⟩
  maxTokens := 0
  maxScalars := 0
  signalCount := 0

private def polyJointChanQuiet : PolyPercept polyJointChanPiface where
  obs := ⟨[], by decide, #v[], #v[]⟩
  available := ActionMask.all polyJointChanPiface.maxActions
  reward := .zero
  signals := #v[]

private def polyJointChanWorld (b : Bool × Bool) : PolyWorld polyJointChanPiface where
  State := Bool × Bool × Bool
  step _ a := (true, decide (decide (a.val / 2 = 1) = b.1), decide (decide (a.val % 2 = 1) = b.2))
  percept _ := polyJointChanQuiet

private def polyJointChanClass : PolyWorldClass polyJointChanPiface where
  Index := Bool × Bool
  world := polyJointChanWorld
  start _ := (false, false, false)

private theorem polyJointChan_index_eq {first second : Bool × Bool}
    (hw : polyJointChanWorld first = polyJointChanWorld second) : first = second := by
  have hStep : (polyJointChanWorld first).step = (polyJointChanWorld second).step :=
    eq_of_heq (polyWorld_step_heq_f2 hw)
  have hEval := congrFun (congrFun hStep (false, false, false)) ⟨3, by decide⟩
  simp [polyJointChanWorld] at hEval
  rcases first with ⟨f0, f1⟩
  rcases second with ⟨s0, s1⟩
  cases f0 <;> cases s0 <;> cases f1 <;> cases s1 <;> simp at hEval ⊢

private def polyJointChanRawAct (b0 b1 : Bool) : PolyAction polyJointChanPiface :=
  ⟨(if b0 then 2 else 0) + (if b1 then 1 else 0), by cases b0 <;> cases b1 <;> decide⟩

private def polyJointChanConstAgent (b0 b1 : Bool) : PolyAgent polyJointChanPiface where
  Memory := Unit
  initial := ()
  act _ p :=
    let desired := polyJointChanRawAct b0 b1
    (if p.available.allowed[desired] = true then desired else p.available.firstLegal, ())
  legal _ p := by
    dsimp only [PolyAction.Legal]
    split
    · rename_i h; exact h
    · exact p.available.firstLegal_allowed

private def polyJointChanConstituents : PolyUncomposedConstituents polyJointChanPiface where
  ConstituentId := Fin 2 × Bool
  agent id :=
    if id.1.val = 0 then polyJointChanConstAgent id.2 false
    else polyJointChanConstAgent false id.2

private def polyJointChanActProj (j : Fin 2) (a : PolyAction polyJointChanPiface) : Bool :=
  if j.val = 0 then decide (a.val / 2 = 1) else decide (a.val % 2 = 1)

private def polyJointChanCombine (mask : ActionMask polyJointChanPiface.maxActions)
    (acts : Fin 2 → Bool) : PolyAction polyJointChanPiface :=
  let desired := polyJointChanRawAct (acts 0) (acts 1)
  if mask.allowed[desired] = true then desired else mask.firstLegal

private theorem polyJointChan_combineLegal (mask : ActionMask polyJointChanPiface.maxActions)
    (acts : Fin 2 → Bool) :
    PolyAction.Legal mask (polyJointChanCombine mask acts) := by
  dsimp only [polyJointChanCombine, PolyAction.Legal]
  split
  · rename_i h; exact h
  · exact mask.firstLegal_allowed

private theorem polyJointChan_actProj_combine (j : Fin 2) (acts : Fin 2 → Bool) :
    polyJointChanActProj j
      (polyJointChanCombine (ActionMask.all polyJointChanPiface.maxActions) acts) = acts j := by
  have hAll : (ActionMask.all polyJointChanPiface.maxActions).allowed[
      polyJointChanRawAct (acts 0) (acts 1)] = true :=
    ActionMask.all_legal (polyJointChanRawAct (acts 0) (acts 1))
  dsimp only [polyJointChanCombine, polyJointChanActProj]
  simp only [hAll, ↓reduceIte]
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ => exact rawBits_div2 (acts 0) (acts 1)
  | 1, _ => exact rawBits_mod2 (acts 0) (acts 1)

private theorem polyJointChan_const0_step1 (b0 b1 s0 : Bool) :
    jointChanStateProj 0 (b0, b1)
      (PolyKernel.stateAt (polyJointChanWorld (b0, b1))
        (polyJointChanConstAgent s0 false) (false, false, false) 1) = decide (s0 = b0) := by
  cases b0 <;> cases b1 <;> cases s0 <;> decide

private theorem polyJointChan_const1_step1 (b0 b1 s1 : Bool) :
    jointChanStateProj 1 (b0, b1)
      (PolyKernel.stateAt (polyJointChanWorld (b0, b1))
        (polyJointChanConstAgent false s1) (false, false, false) 1) = decide (s1 = b1) := by
  cases b0 <;> cases b1 <;> cases s1 <;> decide

theorem polyExpectedRegret_max_factorized_not_additive :
    ∃ (piface : PolyInterface) (family : PolyWorldClass piface)
      (spec : PolyExpectedRegretSpec (Bool × Bool) piface family)
      (constituents : PolyUncomposedConstituents piface),
      ¬ PolyExpectedRegretNonFactorizedOver spec 1 constituents ∧
      ∀ (b0 b1 : Bool) (f0 f1 : Bool → ℚ),
        (∀ s0 s1 : Bool, (if s0 = b0 ∧ s1 = b1 then (0 : ℚ) else 1) ≤ f0 s0 + f1 s1) →
        (1 : ℚ) ≤ uniformBoolPairDist.expect (fun p => f0 p.1 + f1 p.2) := by
  let spec : PolyExpectedRegretSpec (Bool × Bool) polyJointChanPiface polyJointChanClass :=
    { dist := uniformBoolPairDist
      regret := fun _ _ tr => if (tr 1).1.2.1 ∧ (tr 1).1.2.2 then 0 else 1
      regretNonneg := fun _ _ tr => by
        by_cases h : (tr 1).1.2.1 ∧ (tr 1).1.2.2 <;> simp [h]
      minHorizon := 1
      withinHorizon := fun _ h hMin tr₁ tr₂ hEq => by rw [hEq 1 hMin]
      bound := fun _ => (3 : ℚ) / 4
      sameWorld := fun first second hw _ _ _ => by
        have hEq := polyJointChan_index_eq hw
        subst hEq
        rfl }
  let split :
      PolyExpectedRegretParallelChannelFactorization spec 1 polyJointChanConstituents :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := fun j =>
        ⟨fun p => polyJointChanConstituents.agent (j, if j.val = 0 then p.1 else p.2)⟩
      memberMix := fun j p _ => ⟨(j, if j.val = 0 then p.1 else p.2), rfl⟩
      ActChan := fun _ => Bool
      actProj := polyJointChanActProj
      combine := polyJointChanCombine
      combineLegal := fun mask acts _ => polyJointChan_combineLegal mask acts
      actProj_combine := fun _ _ _ _ _ j acts _ => polyJointChan_actProj_combine j acts
      StateChan := fun _ _ => Bool
      stateProj := jointChanStateProj
      stepChan := fun j idx _ a => decide (a = if j.val = 0 then idx.1 else idx.2)
      nonInterfering := fun j idx _ _ _ _ a _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun j _ _ _ _ _ _ _ _ _ _ _ _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => exact ⟨rfl, fun _ => trivial⟩
        | 1, _ => exact ⟨rfl, fun _ => trivial⟩
      jointRegret := fun _ _ ch =>
        if (ch 0).1 ⟨1, by decide⟩ ∧ (ch 1).1 ⟨1, by decide⟩ then 0 else 1
      regretLeJoint := fun _ _ _ _ _ _ => le_rfl
      jointExpectBound := fun idx h hMin hLe => by
        have hEq1 : h = 1 := Nat.le_antisymm hLe hMin
        subst hEq1
        rcases idx with ⟨b0, b1⟩
        change uniformBoolPairDist.expect (fun p =>
          if jointChanStateProj 0 (b0, b1)
              (PolyKernel.stateAt (polyJointChanWorld (b0, b1))
                (polyJointChanConstAgent p.1 false) (false, false, false) 1) = true ∧
             jointChanStateProj 1 (b0, b1)
              (PolyKernel.stateAt (polyJointChanWorld (b0, b1))
                (polyJointChanConstAgent false p.2) (false, false, false) 1) = true
          then (0 : ℚ) else 1) ≤ (3 : ℚ) / 4
        rw [uniformBoolPairDist_expect]
        simp only [polyJointChan_const0_step1, polyJointChan_const1_step1]
        cases b0 <;> cases b1 <;> simp [three_inv_four_eq] }
  exact ⟨polyJointChanPiface, polyJointChanClass, spec, polyJointChanConstituents,
    fun hNon => hNon (Bool × Bool) uniformBoolPairDist ⟨split⟩,
    fun b0 b1 f0 f1 hB => additive_bound_on_max_ge_one b0 b1 f0 f1 hB⟩

theorem polyHighProb_disjunctive_factorized_not_conjunctive :
    ∃ (piface : PolyInterface) (family : PolyWorldClass piface)
      (spec : PolyHighProbSpec (Bool × Bool) piface family)
      (constituents : PolyUncomposedConstituents piface),
      ¬ PolyHighProbNonFactorizedOver spec constituents ∧
      ∀ (b0 b1 : Bool) (G0 G1 : Bool → Prop),
        (∀ s0 s1 : Bool, G0 s0 ∧ G1 s1 → (s0 = b0 ∨ s1 = b1)) →
        (1 : ℚ) / 2 ≤ uniformBoolPairDist.failProb (fun p => ¬ (G0 p.1 ∧ G1 p.2)) := by
  let spec : PolyHighProbSpec (Bool × Bool) polyJointChanPiface polyJointChanClass :=
    { dist := uniformBoolPairDist
      horizon := 1
      failBound := (1 : ℚ) / 4
      failBoundPos := quarter_bounds.1
      failBoundLtOne := lt_trans quarter_bounds.2.1 half_bounds.2
      Goal := fun _ tr => (tr 1).1.2.1 = true ∨ (tr 1).1.2.2 = true
      withinHorizon := fun _ tr₁ tr₂ hEq h => by rw [← hEq 1 le_rfl]; exact h
      sameWorld := fun first second hw _ _ h => by
        have hEq := polyJointChan_index_eq hw
        subst hEq
        exact h }
  let split : PolyHighProbParallelChannelFactorization spec polyJointChanConstituents :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := fun j =>
        ⟨fun p => polyJointChanConstituents.agent (j, if j.val = 0 then p.1 else p.2)⟩
      memberMix := fun j p _ => ⟨(j, if j.val = 0 then p.1 else p.2), rfl⟩
      ActChan := fun _ => Bool
      actProj := polyJointChanActProj
      combine := polyJointChanCombine
      combineLegal := fun mask acts _ => polyJointChan_combineLegal mask acts
      actProj_combine := fun _ _ _ _ _ j acts _ => polyJointChan_actProj_combine j acts
      StateChan := fun _ _ => Bool
      stateProj := jointChanStateProj
      stepChan := fun j idx _ a => decide (a = if j.val = 0 then idx.1 else idx.2)
      nonInterfering := fun j idx _ _ _ _ a _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun j _ _ _ _ _ _ _ _ _ _ _ _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => exact ⟨rfl, fun _ => trivial⟩
        | 1, _ => exact ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∨ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ _ _ hCh => hCh
      jointSmallFailure := fun idx => by
        rcases idx with ⟨b0, b1⟩
        change uniformBoolPairDist.failProb (fun p =>
          ¬ (jointChanStateProj 0 (b0, b1)
              (PolyKernel.stateAt (polyJointChanWorld (b0, b1))
                (polyJointChanConstAgent p.1 false) (false, false, false) 1) = true ∨
             jointChanStateProj 1 (b0, b1)
              (PolyKernel.stateAt (polyJointChanWorld (b0, b1))
                (polyJointChanConstAgent false p.2) (false, false, false) 1) = true)) ≤ (1 : ℚ) / 4
        rw [uniformBoolPairDist.failProb_eq_expect_indicator, uniformBoolPairDist_expect]
        simp only [polyJointChan_const0_step1, polyJointChan_const1_step1]
        cases b0 <;> cases b1 <;> simp }
  exact ⟨polyJointChanPiface, polyJointChanClass, spec, polyJointChanConstituents,
    fun hNon => hNon (Bool × Bool) uniformBoolPairDist ⟨split⟩,
    fun b0 b1 G0 G1 hImp => conjunctive_failProb_on_disj_ge_half b0 b1 G0 G1 hImp⟩

theorem inhabited_polyPacHighProb_nondet {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (Goal : (index : (polyTwoPhaseClass quiet hit).Index) →
        (ℕ → ((polyTwoPhaseClass quiet hit).world index).State × PolyAction piface) → Prop)
      (withinHorizon : ∀ (index : (polyTwoPhaseClass quiet hit).Index)
        (tr₁ tr₂ : ℕ → ((polyTwoPhaseClass quiet hit).world index).State × PolyAction piface),
        (∀ t, t ≤ 6 → tr₁ t = tr₂ t) → Goal index tr₁ → Goal index tr₂)
      (sameWorld : ∀ (first second : (polyTwoPhaseClass quiet hit).Index)
        (hw : (polyTwoPhaseClass quiet hit).world first =
          (polyTwoPhaseClass quiet hit).world second),
        hw ▸ (polyTwoPhaseClass quiet hit).start first =
          (polyTwoPhaseClass quiet hit).start second →
        ∀ trace : ℕ → ((polyTwoPhaseClass quiet hit).world first).State × PolyAction piface,
          Goal first trace → Goal second (hw ▸ trace))
      (publicSolvers : PolyPublicSolverClass piface (fun _ => True))
      (constituents : PolyUncomposedConstituents piface)
      (naiveWiring : PolySoundNaiveWiring piface (fun _ => True) constituents)
      (candidate : ∀ _ : ℚ, SeededPolyAgent Bool piface),
      PolyPacHighProbResult .monolithicTrackB (polyTwoPhaseClass quiet hit) 6
        Goal withinHorizon sameWorld ((1 : ℚ) / 4) (fun _ => Bool)
        (fun δ hPos hLe => skewedBoolDist δ hPos (lt_of_le_of_lt hLe quarter_bounds.2.2))
        (fun _ => True) 2 0 false publicSolvers constituents naiveWiring candidate ∧
      ∀ (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ (1 : ℚ) / 4),
        let d := skewedBoolDist δ hPos (lt_of_le_of_lt hLe quarter_bounds.2.2)
        0 < d.failProb (fun s => ¬ Goal true
          (polyTraceOf (polyTwoPhaseWorld quiet hit true) ((candidate δ).agent s) (0, false))) ∧
        d.failProb (fun s => ¬ Goal true
          (polyTraceOf (polyTwoPhaseWorld quiet hit true) ((candidate δ).agent s) (0, false))) =
            δ := by
  let solver0 : PolyAgent piface := polyConstBitAgentF2 two false
  have hSolverFree : PolyExperienceFree solver0 := ⟨id, fun _ _ => rfl⟩
  let publicSolvers : PolyPublicSolverClass piface (fun _ => True) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => solver0
      within := fun _ _ => trivial }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring : PolySoundNaiveWiring piface (fun _ => True) constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => solver0
      within := fun _ _ => trivial }
  let cand : SeededPolyAgent Bool piface :=
    ⟨fun b => if b then solver0 else polyTwoBitLearner two isHit⟩
  have hLearnerSolves : ∀ secret,
      (polyTwoPhaseTaskF2 quiet hit).Goal secret
        (polyTraceOf (polyTwoPhaseWorld quiet hit secret) (polyTwoBitLearner two isHit)
          (0, false)) := fun secret => by
    cases secret <;>
      simp [polyTwoPhaseTaskF2, polyTraceOf, PolyKernel.stateAt, PolyKernel.loop,
        PolyKernel.interact, polyTwoPhaseWorld, polyTwoBitLearner, polyBitAct, quietAll,
        ActionMask.all, quietFalse, hitTrue]
  have hConstFalse :
      (polyTwoPhaseTaskF2 quiet hit).Goal false
        (polyTraceOf (polyTwoPhaseWorld quiet hit false) solver0 (0, false)) := by
    simp [polyTwoPhaseTaskF2, polyTraceOf, PolyKernel.stateAt, PolyKernel.loop,
      PolyKernel.interact, polyTwoPhaseWorld, solver0, polyConstBitAgentF2, polyBitAct,
      quietAll, ActionMask.all]
  have hConstTrueFail :
      ¬ (polyTwoPhaseTaskF2 quiet hit).Goal true
        (polyTraceOf (polyTwoPhaseWorld quiet hit true) solver0 (0, false)) := by
    simp [polyTwoPhaseTaskF2, polyTraceOf, PolyKernel.stateAt, PolyKernel.loop,
      PolyKernel.interact, polyTwoPhaseWorld, solver0, polyConstBitAgentF2, polyBitAct,
      quietAll, ActionMask.all]
  refine ⟨(polyTwoPhaseTaskF2 quiet hit).Goal, (polyTwoPhaseTaskF2 quiet hit).withinHorizon,
    (polyTwoPhaseTaskF2 quiet hit).sameWorld, publicSolvers, constituents, naiveWiring,
    fun _ => cand,
    { maxFailBoundPos := quarter_bounds.1
      maxFailBoundLtOne := quarter_bounds.2.2
      atDelta := fun δ hPos hLe => by
        have hLtHalf : δ < (1 : ℚ) / 2 := lt_of_le_of_lt hLe quarter_bounds.2.1
        have hLtOne : δ < 1 := lt_of_le_of_lt hLe quarter_bounds.2.2
        exact
          { beforeHorizon := by change 2 < 6; decide
            candidateMeets := fun secret => by
              cases secret
              · rw [skewedBoolDist_failProb_none δ hPos hLtOne _
                  (not_not.mpr (hLearnerSolves false)) (not_not.mpr hConstFalse)]
                exact le_of_lt hPos
              · rw [skewedBoolDist_failProb_trueOnly δ hPos hLtOne _
                  (not_not.mpr (hLearnerSolves true)) hConstTrueFail]
            candidateWithin := fun _ => trivial
            beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
              polyTwoPhase_highProb_not_meets_of_detFail quiet hit rivalDist δ hPos hLtHalf rival
                fun seed hs =>
                  polyTwoPhase_activeRival_detFail quiet hit (hMix seed hs)
                    (fun _ _ => polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit solver0
                      (hSolverFree.freezesWithWindowOnClass (polyTwoPhaseClass quiet hit) 2 0))
                    (fun h => Frame2Scope.noConfusion h) (fun h => Frame2Scope.noConfusion h)
            constituentsDistinct := fun h => Frame2Scope.noConfusion h
            naiveWiringCovers := fun h => Frame2Scope.noConfusion h
            nonDecomposable := fun h => Frame2Scope.noConfusion h
            nonFactorized := fun h => Frame2Scope.noConfusion h } },
    fun δ hPos hLe => by
      have hLtOne : δ < 1 := lt_of_le_of_lt hLe quarter_bounds.2.2
      have hEq : (skewedBoolDist δ hPos hLtOne).failProb (fun s =>
          ¬ (polyTwoPhaseTaskF2 quiet hit).Goal true
            (polyTraceOf (polyTwoPhaseWorld quiet hit true) (cand.agent s) (0, false))) = δ :=
        skewedBoolDist_failProb_trueOnly δ hPos hLtOne _
          (not_not.mpr (hLearnerSolves true)) hConstTrueFail
      exact ⟨hEq.symm ▸ hPos, hEq⟩⟩

theorem inhabited_polyHighProb_nondet {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : PolyHighProbSpec Bool piface (polyTwoPhaseClass quiet hit))
      (publicSolvers : PolyPublicSolverClass piface (fun _ => True))
      (constituents : PolyUncomposedConstituents piface)
      (naiveWiring : PolySoundNaiveWiring piface (fun _ => True) constituents)
      (candidate : SeededPolyAgent Bool piface),
      PolyHighProbResult .monolithicTrackB (polyTwoPhaseClass quiet hit) spec
        (fun _ => True) 2 0 false publicSolvers constituents naiveWiring candidate ∧
      0 < spec.dist.failProb (fun s => ¬ spec.Goal true
        (polyTraceOf (polyTwoPhaseWorld quiet hit true) (candidate.agent s) (0, false))) ∧
      spec.dist.failProb (fun s => ¬ spec.Goal true
        (polyTraceOf (polyTwoPhaseWorld quiet hit true) (candidate.agent s) (0, false))) ≤
          spec.failBound := by
  obtain ⟨_, _, _, publicSolvers, constituents, naiveWiring, candidate, hPac, hStrict⟩ :=
    inhabited_polyPacHighProb_nondet two quiet hit quietAll isHit quietFalse hitTrue
  have hRes := hPac.atDelta ((1 : ℚ) / 4) quarter_bounds.1 le_rfl
  obtain ⟨hPos, hEq⟩ := hStrict ((1 : ℚ) / 4) quarter_bounds.1 le_rfl
  exact ⟨_, publicSolvers, constituents, naiveWiring, candidate ((1 : ℚ) / 4), hRes, hPos,
    le_of_eq hEq⟩

theorem polyParallelChannelFactorization_immune_to_horizonPadding :
    ∃ (piface : PolyInterface) (task : PolyTask piface)
      (constituents : PolyUncomposedConstituents piface)
      (split : PolyParallelChannelFactorization task constituents),
      task.horizon = 3 ∧
      split.splitHorizon = 1 ∧
      split.splitHorizon < task.horizon ∧
      ¬ PolyNonFactorizedOver task constituents ∧
      ∃ (i : task.family.Index) (s₁ s₂ : (task.family.world i).State)
        (a₀ a₁ : PolyAction piface) (h0 : 0 < split.k) (h1 : 1 < split.k),
        PolyReachableWithin (task.family.world i) (task.family.start i) 1 s₁ ∧
        PolyReachableWithin (task.family.world i) (task.family.start i) 1 s₂ ∧
        PolyAction.Legal ((task.family.world i).percept s₁).available a₀ ∧
        PolyAction.Legal ((task.family.world i).percept s₁).available a₁ ∧
        (∀ a : PolyAction piface,
          PolyAction.Legal ((task.family.world i).percept s₁).available a →
          ¬ (split.actProj ⟨0, h0⟩ a = split.actProj ⟨0, h0⟩ a₀ ∧
             split.actProj ⟨1, h1⟩ a = split.actProj ⟨1, h1⟩ a₁)) ∧
        split.stateProj ⟨0, h0⟩ i s₁ = split.stateProj ⟨0, h0⟩ i s₂ ∧
        split.stateProj ⟨0, h0⟩ i ((task.family.world i).step s₁ a₀) ≠
          split.stateProj ⟨0, h0⟩ i ((task.family.world i).step s₂ a₀) := by
  let task : PolyTask postHorizonPiface :=
    { family := postHorizonFamily
      horizon := 3
      Goal _ tr :=
        (tr 0).1 = some (0, false, false) ∧
        ∃ k, (tr 1).1 = some (k, true, true)
      withinHorizon _ tr₁ tr₂ hEq h := by
        rw [← hEq 0 (by decide), ← hEq 1 (by decide)]
        exact h
      sameWorld first second _ _ _ h := by
        cases first
        cases second
        exact h }
  let split : PolyParallelChannelFactorization task postHorizonConstituents :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := id
      ActChan := fun _ => Bool
      actProj := postHorizonActProj
      combine := postHorizonCombine
      combineLegal := fun mask acts _ => postHorizon_combineLegal mask acts
      actProj_combine := fun _ t ht s hReach j acts _ =>
        postHorizon_actProj_combine t ht s hReach j acts
      StateChan := fun _ _ => Bool
      stateProj := postHorizonStateProj
      stepChan := fun _ _ s a => s || a
      nonInterfering := fun j _ t ht s hReach a hLeg =>
        postHorizon_nonInterfering j t ht s hReach a hLeg
      MemEquiv := fun _ _ _ _ _ => True
      memEquiv_init := fun _ _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ => by
            cases m₁
            cases m₂
            have hP1 := postHorizon_percept_eq t ht s₁ hR₁
            have hP2 := postHorizon_percept_eq t ht s₂ hR₂
            change _ = _ ∧ _
            dsimp only [task, postHorizonFamily]
            rw [hP1, hP2]
            exact ⟨rfl, fun _ => trivial⟩
        | ⟨1, _⟩ => fun _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ => by
            cases m₁
            cases m₂
            have hP1 := postHorizon_percept_eq t ht s₁ hR₁
            have hP2 := postHorizon_percept_eq t ht s₂ hR₂
            change _ = _ ∧ _
            dsimp only [task, postHorizonFamily]
            rw [hP1, hP2]
            exact ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∧ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ tr hValid hChans => by
        refine ⟨hValid.1, ?_⟩
        obtain ⟨k, b0, b1, _, hS1⟩ := postHorizon_reachBound 1 (tr 1).1
          (hValid.reachableWithin (by decide))
        have h0 : b0 = true := by simpa [postHorizonStateProj, hS1] using hChans.1
        have h1 : b1 = true := by simpa [postHorizonStateProj, hS1] using hChans.2
        exact ⟨k, by rw [hS1, h0, h1]⟩
      constituentsSolve := fun i => by
        cases i
        refine ⟨?_, ?_⟩
        · simpa [task, postHorizonFamily, postHorizonConstituents, polyTraceOf] using
            postHorizon_const0_step1
        · simpa [task, postHorizonFamily, postHorizonConstituents, polyTraceOf] using
            postHorizon_const1_step1 }
  obtain ⟨s₁, s₂, a₀, a₁, hR1, hR2, hL0, hL1, hP0, hP1, hNoProd, hEq0, hStepNe⟩ :=
    postHorizon_terminal_separation
  refine ⟨postHorizonPiface, task, postHorizonConstituents, split, rfl, rfl, by decide,
    fun hNon => hNon ⟨split⟩,
    (), s₁, s₂, a₀, a₁, Nat.zero_lt_two, Nat.one_lt_two, hR1, hR2, hL0, hL1, ?_, hEq0, hStepNe⟩
  intro a hLeg ⟨ha0, ha1⟩
  exact hNoProd a hLeg ⟨ha0.trans hP0, ha1.trans hP1⟩

private def memIdxPiface : PolyInterface where
  maxActions := ⟨4, by decide⟩
  maxTokens := 1
  maxScalars := 0
  signalCount := 0

private def memIdxPercept (b : Bool) : PolyPercept memIdxPiface where
  obs := ⟨[⟨0, if b then 1 else 0⟩], le_rfl, #v[], #v[]⟩
  available := ActionMask.all memIdxPiface.maxActions
  reward := .zero
  signals := #v[]

private def memIdxWorld (i : Bool) : PolyWorld memIdxPiface where
  State := ℕ × Bool × Bool
  step st a :=
    (st.1 + 1,
     if st.1 = 1 then decide (decide (a.val / 2 = 1) = i) else st.2.1,
     if st.1 = 1 then decide (a.val % 2 = 1) else st.2.2)
  percept st := if st.1 = 0 then memIdxPercept i else memIdxPercept false

private def memIdxClass : PolyWorldClass memIdxPiface where
  Index := Bool
  world := memIdxWorld
  start _ := (0, false, false)

private theorem memIdx_index_eq {first second : Bool}
    (hw : memIdxWorld first = memIdxWorld second) : first = second := by
  have hStep : (memIdxWorld first).step = (memIdxWorld second).step :=
    eq_of_heq (polyWorld_step_heq_f2 hw)
  have hEval := congrFun (congrFun hStep (1, false, false)) ⟨2, by decide⟩
  cases first <;> cases second <;> simp [memIdxWorld] at hEval ⊢

private def memIdxRawAct (b0 b1 : Bool) : PolyAction memIdxPiface :=
  ⟨(if b0 then 2 else 0) + (if b1 then 1 else 0), by cases b0 <;> cases b1 <;> decide⟩

private def memIdxChoose (p : PolyPercept memIdxPiface) (a : PolyAction memIdxPiface) :
    PolyAction memIdxPiface :=
  if p.available.allowed[a] = true then a else p.available.firstLegal

private theorem memIdxChoose_legal (p : PolyPercept memIdxPiface) (a : PolyAction memIdxPiface) :
    PolyAction.Legal p.available (memIdxChoose p a) := by
  dsimp only [memIdxChoose, PolyAction.Legal]
  split
  · rename_i h; exact h
  · exact p.available.firstLegal_allowed

private def memIdxChan0Agent : PolyAgent memIdxPiface where
  Memory := Option Bool
  initial := none
  act mem p :=
    match mem with
    | none =>
      let seen : Bool :=
        match p.obs.tokens with
        | w :: _ => w.value == 1
        | [] => false
      (memIdxChoose p (memIdxRawAct false false), some seen)
    | some b => (memIdxChoose p (memIdxRawAct b false), none)
  legal mem p := by
    cases mem <;> exact memIdxChoose_legal p _

private def memIdxChan1Agent : PolyAgent memIdxPiface where
  Memory := Unit
  initial := ()
  act _ p := (memIdxChoose p (memIdxRawAct false true), ())
  legal _ p := memIdxChoose_legal p _

private def memIdxConstituents : PolyUncomposedConstituents memIdxPiface where
  ConstituentId := Fin 2
  agent j := if j.val = 0 then memIdxChan0Agent else memIdxChan1Agent

private def memIdxActProj (j : Fin 2) (a : PolyAction memIdxPiface) : Bool :=
  if j.val = 0 then decide (a.val / 2 = 1) else decide (a.val % 2 = 1)

private def memIdxCombine (mask : ActionMask memIdxPiface.maxActions)
    (acts : Fin 2 → Bool) : PolyAction memIdxPiface :=
  let desired := memIdxRawAct (acts 0) (acts 1)
  if mask.allowed[desired] = true then desired else mask.firstLegal

private theorem memIdx_reachStep (i : Bool) : ∀ n s,
    PolyReachableWithin (memIdxWorld i) (0, false, false) n s → s.1 ≤ n := by
  intro n s hR
  induction hR with
  | here => exact Nat.zero_le _
  | next _ _ _ ih => exact Nat.succ_le_succ ih

private theorem memIdx_reachStep_eq (i : Bool) (t : ℕ) (s : (memIdxWorld i).State) :
    PolyReachableWithin (memIdxWorld i) (0, false, false) t s → s.1 ≤ t :=
  memIdx_reachStep i t s

private theorem memIdx_state0_of_reach0 (i : Bool) (s : (memIdxWorld i).State)
    (hR : PolyReachableWithin (memIdxWorld i) (0, false, false) 0 s) : s.1 = 0 :=
  Nat.eq_zero_of_le_zero (memIdx_reachStep_eq i 0 s hR)

private theorem memIdx_const0_step2 (i : Bool) :
    (PolyKernel.stateAt (memIdxWorld i) memIdxChan0Agent (0, false, false) 2).2.1 = true := by
  cases i <;> decide

private theorem memIdx_const1_step2 (i : Bool) :
    (PolyKernel.stateAt (memIdxWorld i) memIdxChan1Agent (0, false, false) 2).2.2 = true := by
  cases i <;> decide

theorem polyParallelChannelFactorization_worldStepIndexed_memEquiv :
    ∃ (piface : PolyInterface) (task : PolyTask piface)
      (constituents : PolyUncomposedConstituents piface)
      (split : PolyParallelChannelFactorization task constituents),
      ¬ PolyNonFactorizedOver task constituents ∧
      ∃ (j : Fin split.k) (i₁ i₂ : task.family.Index)
        (m : (constituents.agent (split.member j)).Memory),
        i₁ ≠ i₂ ∧
        split.MemEquiv j i₁ 1 m m ∧
        ¬ split.MemEquiv j i₂ 1 m m ∧
        ¬ split.MemEquiv j i₁ 0 m m ∧
        ¬ split.MemEquiv j i₁ 2 m m := by
  let task : PolyTask memIdxPiface :=
    { family := memIdxClass
      horizon := 2
      Goal _ tr := (tr 2).1.2.1 = true ∧ (tr 2).1.2.2 = true
      withinHorizon _ tr₁ tr₂ hEq h := by rw [← hEq 2 le_rfl]; exact h
      sameWorld first second hw _ _ h := by
        have hEq := memIdx_index_eq hw
        subst hEq
        exact h }
  let split : PolyParallelChannelFactorization task memIdxConstituents :=
    { k := 2
      splitHorizon := 2
      includeTerminalAct := false
      member := id
      ActChan := fun _ => Bool
      actProj := memIdxActProj
      combine := memIdxCombine
      combineLegal := fun mask acts _ => by
        dsimp only [memIdxCombine, PolyAction.Legal]
        split
        · rename_i h; exact h
        · exact mask.firstLegal_allowed
      actProj_combine := fun i t _ s _ j acts _ => by
        have hAvail : ((memIdxWorld i).percept s).available =
            ActionMask.all memIdxPiface.maxActions := by
          dsimp only [memIdxWorld]
          split <;> rfl
        dsimp only [task, memIdxClass]
        rw [hAvail]
        have hAll : (ActionMask.all memIdxPiface.maxActions).allowed[
            memIdxRawAct (acts 0) (acts 1)] = true :=
          ActionMask.all_legal (memIdxRawAct (acts 0) (acts 1))
        dsimp only [memIdxCombine, memIdxActProj]
        simp only [hAll, ↓reduceIte]
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => exact rawBits_div2 (acts 0) (acts 1)
        | 1, _ => exact rawBits_mod2 (acts 0) (acts 1)
      StateChan := fun _ _ => ℕ × Bool
      stateProj := fun j _ s => (s.1, if j.val = 0 then s.2.1 else s.2.2)
      stepChan := fun j (i : Bool) s a =>
        (s.1 + 1,
          if s.1 = 1 then
            if j.val = 0 then decide (a = i) else a
          else s.2)
      nonInterfering := fun j i _ _ s _ a _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      MemEquiv := fun j =>
        match j with
        | ⟨0, _⟩ => fun i t m₁ m₂ =>
            match t with
            | 0 => m₁ = none ∧ m₂ = none
            | 1 => m₁ = some i ∧ m₂ = some i
            | _ + 2 => False
        | ⟨1, _⟩ => fun _ _ _ _ => True
      memEquiv_init := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ => ⟨rfl, rfl⟩
        | ⟨1, _⟩ => fun _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun i t ht m₁ m₂ s₁ s₂ hR₁ hR₂ hMem _ => by
            match t with
            | 0 =>
              have hs1 := memIdx_state0_of_reach0 i s₁ hR₁
              have hs2 := memIdx_state0_of_reach0 i s₂ hR₂
              obtain ⟨hm1, hm2⟩ := hMem
              subst hm1
              subst hm2
              have hP1 : (memIdxWorld i).percept s₁ = memIdxPercept i := by
                simp [memIdxWorld, hs1]
              have hP2 : (memIdxWorld i).percept s₂ = memIdxPercept i := by
                simp [memIdxWorld, hs2]
              change memIdxActProj 0 (memIdxChan0Agent.act none ((memIdxWorld i).percept s₁)).1 =
                  memIdxActProj 0 (memIdxChan0Agent.act none ((memIdxWorld i).percept s₂)).1 ∧
                (1 < 2 →
                  (memIdxChan0Agent.act none ((memIdxWorld i).percept s₁)).2 = some i ∧
                  (memIdxChan0Agent.act none ((memIdxWorld i).percept s₂)).2 = some i)
              rw [hP1, hP2]
              refine ⟨rfl, fun _ => ?_⟩
              cases i <;> exact ⟨rfl, rfl⟩
            | 1 =>
              obtain ⟨hm1, hm2⟩ := hMem
              subst hm1
              subst hm2
              have hAv1 : ((memIdxWorld i).percept s₁).available =
                  ActionMask.all memIdxPiface.maxActions := by
                dsimp only [memIdxWorld]; split <;> rfl
              have hAv2 : ((memIdxWorld i).percept s₂).available =
                  ActionMask.all memIdxPiface.maxActions := by
                dsimp only [memIdxWorld]; split <;> rfl
              change memIdxActProj 0
                  (memIdxChoose ((memIdxWorld i).percept s₁) (memIdxRawAct i false)) =
                memIdxActProj 0
                  (memIdxChoose ((memIdxWorld i).percept s₂) (memIdxRawAct i false)) ∧
                (2 < 2 → False)
              refine ⟨?_, fun hLt => False.elim (Nat.lt_irrefl 2 hLt)⟩
              dsimp only [memIdxChoose]
              rw [hAv1, hAv2]
            | _ + 2 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 _) ht)
        | ⟨1, _⟩ => fun i _ _ m₁ m₂ s₁ s₂ _ _ _ _ => by
            cases m₁
            cases m₂
            have hAv1 : ((memIdxWorld i).percept s₁).available =
                ActionMask.all memIdxPiface.maxActions := by
              dsimp only [memIdxWorld]; split <;> rfl
            have hAv2 : ((memIdxWorld i).percept s₂).available =
                ActionMask.all memIdxPiface.maxActions := by
              dsimp only [memIdxWorld]; split <;> rfl
            change memIdxActProj 1
                (memIdxChoose ((memIdxWorld i).percept s₁) (memIdxRawAct false true)) =
              memIdxActProj 1
                (memIdxChoose ((memIdxWorld i).percept s₂) (memIdxRawAct false true)) ∧
              (_ → True)
            refine ⟨?_, fun _ => trivial⟩
            dsimp only [memIdxChoose]
            rw [hAv1, hAv2]
      JointGoal := fun _ ch =>
        ((ch 0).1 ⟨2, by decide⟩).2 = true ∧ ((ch 1).1 ⟨2, by decide⟩).2 = true
      goalOfChannels := fun _ _ _ hCh => hCh
      constituentsSolve := fun i => by
        refine ⟨?_, ?_⟩
        · simpa [task, memIdxClass, memIdxConstituents, polyTraceOf] using memIdx_const0_step2 i
        · simpa [task, memIdxClass, memIdxConstituents, polyTraceOf] using memIdx_const1_step2 i }
  refine ⟨memIdxPiface, task, memIdxConstituents, split,
    fun hNon => hNon ⟨split⟩,
    ⟨0, Nat.zero_lt_two⟩, false, true, some false, Bool.noConfusion,
    ⟨rfl, rfl⟩,
    fun ⟨hEq, _⟩ => Bool.noConfusion (Option.some.inj hEq),
    fun ⟨hEq, _⟩ => Option.some_ne_none false hEq,
    fun hF => hF⟩

end AcornVerif.Frame2
