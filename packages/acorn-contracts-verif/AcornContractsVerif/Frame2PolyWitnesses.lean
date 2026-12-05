module

public import AcornContractsVerif.Frame2

@[expose] public section

namespace AcornVerif.Frame2
open Acorn Acorn.Features Acorn.Poly AcornVerif.Kernel AcornVerif.PolyKernel AcornVerif.Comparators

private def safePolyAct {piface : PolyInterface} (mask : ActionMask piface.maxActions)
    (a : PolyAction piface) : PolyAction piface :=
  if mask.allowed[a.val]'a.isLt = true then a else mask.firstLegal

private theorem safePolyAct_legal {piface : PolyInterface} (mask : ActionMask piface.maxActions)
    (a : PolyAction piface) : PolyAction.Legal mask (safePolyAct mask a) := by
  dsimp only [safePolyAct, PolyAction.Legal]
  split
  · rename_i h
    exact h
  · exact mask.firstLegal_allowed

private theorem safePolyAct_all {piface : PolyInterface} (a : PolyAction piface) :
    safePolyAct (ActionMask.all piface.maxActions) a = a := by
  dsimp only [safePolyAct]
  exact ite_eq_left (ActionMask.all_legal (iface := piface) a)

private theorem bool_ne_unit : Bool ≠ Unit := fun h =>
  Bool.noConfusion ((Eq.mp (congrArg Subsingleton h.symm) ⟨fun _ _ => rfl⟩).elim false true)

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
      act _ p := (safePolyAct p.available choice, ())
      legal _ p := safePolyAct_legal p.available choice }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Fin 2
      agent j :=
        if j.val = 0 then mkConstAgent ⟨2, by decide⟩
        else mkConstAgent ⟨1, by decide⟩ }
  let rawCombine : (Fin 2 → Bool) → PolyAction piface := fun acts =>
    ⟨(if acts 0 then 2 else 0) + (if acts 1 then 1 else 0),
      by cases acts 0 <;> cases acts 1 <;> decide⟩
  let polyCombine : ActionMask piface.maxActions → (Fin 2 → Bool) → PolyAction piface :=
    fun mask acts => safePolyAct mask (rawCombine acts)
  let split : PolyParallelChannelFactorization task constituents :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := id
      AdmissibleAct := fun _ _ _ _ => True
      ActChan := fun _ => Bool
      actProj := fun j a =>
        if j.val = 0 then decide (a.val / 2 = 1) else decide (a.val % 2 = 1)
      combine := polyCombine
      combineLegal := fun mask acts => safePolyAct_legal mask (rawCombine acts)
      StateChan := fun _ _ => Bool
      stateProj := fun j _ s => if j.val = 0 then s.1 else s.2
      stepChan := fun _ _ s a => s || a
      constituentAdmissible := fun _ _ _ _ => trivial
      jointRealizable := fun i t _ _ _ _ => by
        let acts : Fin 2 → Bool := fun j =>
          (if j.val = 0 then
            decide ((PolyKernel.actionAt (task.family.world i) (constituents.agent (id j))
              (task.family.start i) t).val / 2 = 1)
          else
            decide ((PolyKernel.actionAt (task.family.world i) (constituents.agent (id j))
              (task.family.start i) t).val % 2 = 1))
        refine ⟨rawCombine acts, ActionMask.all_legal (iface := piface) (rawCombine acts),
          trivial, fun j => ?_⟩
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => exact rawBits_div2 (acts 0) (acts 1)
        | 1, _ => exact rawBits_mod2 (acts 0) (acts 1)
      combineAdmissible := fun _ _ _ _ _ _ _ => trivial
      actProj_combine := fun _ _ _ _ _ acts _ j => by
        change (if j.val = 0 then
            decide ((safePolyAct (ActionMask.all piface.maxActions) (rawCombine acts)).val / 2 = 1)
          else
            decide
              ((safePolyAct (ActionMask.all piface.maxActions) (rawCombine acts)).val % 2 = 1)) =
          acts j
        rw [safePolyAct_all]
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => exact rawBits_div2 (acts 0) (acts 1)
        | 1, _ => exact rawBits_mod2 (acts 0) (acts 1)
      nonInterfering := fun j _ _ _ _ _ _ _ _ => by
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
        · change (world0.step (false, false)
            (safePolyAct (ActionMask.all piface.maxActions) ⟨2, by decide⟩)).1 = true
          rw [safePolyAct_all]
          dsimp only [world0]; decide
        · change (world0.step (false, false)
            (safePolyAct (ActionMask.all piface.maxActions) ⟨1, by decide⟩)).2 = true
          rw [safePolyAct_all]
          dsimp only [world0]; decide }
  refine ⟨piface, task, constituents, split, rfl, ?_,
    split.parallelProduct_meets, by decide, by decide,
    ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩,
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩⟩
  intro ⟨cv, hc⟩
  match cv, hc with
  | 0, _ =>
    refine ⟨(), fun h => ?_⟩
    have h2 : (world0.step (false, false)
        (safePolyAct (ActionMask.all piface.maxActions) ⟨2, by decide⟩)).2 = true := h.2
    rw [safePolyAct_all] at h2
    dsimp only [world0] at h2
    exact absurd h2 (by decide)
  | 1, _ =>
    refine ⟨(), fun h => ?_⟩
    have h1 : (world0.step (false, false)
        (safePolyAct (ActionMask.all piface.maxActions) ⟨1, by decide⟩)).1 = true := h.1
    rw [safePolyAct_all] at h1
    dsimp only [world0] at h1
    exact absurd h1 (by decide)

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

def polyTwoPhaseTaskF2 {piface : PolyInterface} (quiet hit : PolyPercept piface) :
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
  act _ percept := (safePolyAct percept.available (polyBitAct two b), ())
  legal _ percept := safePolyAct_legal percept.available (polyBitAct two b)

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
      PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) (naiveWiring.wired p))
    (hRouter : scope = .compositional → ∀ r, IsPolyConstituentUncoupledRouter constituents r →
      PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) r) :
    PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) rival := by
  rcases hRiv with hFree | hReact | ⟨hFalse, _⟩ |
      ⟨base, _, t, ht, w, hw, postPolicy, postPolicyLegal, rfl⟩ |
      ⟨p, hAdm, rfl⟩ | ⟨hScope, c, rfl⟩ | ⟨hScope, p, hAdm, rfl⟩ | ⟨hScope, hR⟩
  · exact polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit rival
      (hFree.freezesWithWindowOnClass (polyTwoPhaseClass quiet hit) 2 0)
  · exact polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit rival
      (hReact.freezesWithWindowOnClass (polyTwoPhaseClass quiet hit) 2 0)
  · exact Bool.noConfusion hFalse
  · have hW0 : w = 0 := Nat.eq_zero_of_le_zero hw
    subst hW0
    exact polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit _
      ((polyFreezeWindowAt_freezesWithWindowOnClass (polyTwoPhaseClass quiet hit) t 0 base
        postPolicy postPolicyLegal).mono_time ht)
  · exact hPub p hAdm
  · exact hConst hScope c
  · exact hNaive hScope p hAdm
  · exact hRouter hScope rival hR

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
    have hMono : rivalDist.failProb (fun _ => True) ≤
        rivalDist.failProb (fun s =>
          ¬ (polyTwoPhaseTaskF2 quiet hit).Goal false
              (polyTraceOf (polyTwoPhaseWorld quiet hit false) (rival.agent s) (0, false)) ∨
          ¬ (polyTwoPhaseTaskF2 quiet hit).Goal true
              (polyTraceOf (polyTwoPhaseWorld quiet hit true) (rival.agent s) (0, false))) := by
      refine rivalDist.failProb_mono fun s hs _ => ?_
      obtain ⟨idx, hIdxFail⟩ := hFail s hs
      cases idx
      · exact Or.inl hIdxFail
      · exact Or.inr hIdxFail
    exact rivalDist.failProb_univ.symm.trans_le
      (hMono.trans ((rivalDist.failProb_union_le _ _).trans (add_le_add hF hT)))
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
  dsimp only [PolyExpectedRegretSpec.withDist, polyTwoPhaseRegretSpec, polyTwoPhaseClass,
    polyTraceOf] at hF hT
  let rF : RivalSeed → ℚ := fun s =>
    if (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) (rival.agent s) (0, false) 5).2
    then (0 : ℚ) else 1
  let rT : RivalSeed → ℚ := fun s =>
    if (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) (rival.agent s) (0, false) 5).2
    then (0 : ℚ) else 1
  have hSumGe : ∀ s ∈ rivalDist.support, (1 : ℚ) ≤ rF s + rT s := by
    intro s hs
    obtain ⟨idx, hIdxFail⟩ := hFail s hs
    cases idx
    · have hFalse : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) (rival.agent s)
          (0, false) 5).2 = false := by
        cases hV : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) (rival.agent s)
          (0, false) 5).2
        · rfl
        · exact False.elim (hIdxFail hV)
      have hNonneg : (0 : ℚ) ≤ rT s := by
        dsimp only [rT]
        cases (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) (rival.agent s)
          (0, false) 5).2
        · exact zero_le_one
        · exact le_rfl
      have hEq1 : rF s = 1 := by dsimp only [rF]; rw [hFalse]; rfl
      rw [hEq1]
      exact le_add_of_nonneg_right hNonneg
    · have hFalse : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) (rival.agent s)
          (0, false) 5).2 = false := by
        cases hV : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) (rival.agent s)
          (0, false) 5).2
        · rfl
        · exact False.elim (hIdxFail hV)
      have hNonneg : (0 : ℚ) ≤ rF s := by
        dsimp only [rF]
        cases (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) (rival.agent s)
          (0, false) 5).2
        · exact zero_le_one
        · exact le_rfl
      have hEq1 : rT s = 1 := by dsimp only [rT]; rw [hFalse]; rfl
      rw [hEq1]
      exact le_add_of_nonneg_left hNonneg
  have hOneLe : (1 : ℚ) ≤ 0 := by
    have h1 : (1 : ℚ) ≤ rivalDist.expect (fun s => rF s + rT s) :=
      (rivalDist.expect_const 1).symm.trans_le (rivalDist.expect_mono hSumGe)
    have h2 : rivalDist.expect rF + rivalDist.expect rT ≤ 0 := by
      rw [← add_zero (0 : ℚ)]
      exact add_le_add hF hT
    exact h1.trans ((rivalDist.expect_add rF rT).trans_le h2)
  exact not_lt_of_ge hOneLe zero_lt_one

private theorem polyTwoBitLearner_state5 {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) (secret : Bool) :
    (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) (polyTwoBitLearner two isHit)
      (0, false) 5).2 = true := by
  cases secret <;>
    simp [PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact, polyTwoPhaseWorld,
      polyTwoBitLearner, polyBitAct, quietAll, ActionMask.all, quietFalse, hitTrue]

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
  have hDetMeets : PolyDeterministicMeets task candidate := fun _ secret =>
    polyTwoBitLearner_state5 two quiet hit quietAll isHit quietFalse hitTrue secret
  have hConstFree : PolyExperienceFree (polyConstZeroAgentF2 (piface := piface)) :=
    ⟨id, fun _ _ => rfl⟩
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate,
    { cutoffPos := by decide
      beforeHorizon := by change 2 < 6; decide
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
              (fun h => Frame2Scope.noConfusion h)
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
    { cutoffPos := by decide
      beforeHorizon := by decide
      horizonActive := le_rfl
      candidateMeets := fun secret _ _ => by
        have hMet := polyTwoBitLearner_state5 two quiet hit quietAll isHit quietFalse hitTrue secret
        dsimp only [spec, polyTwoPhaseRegretSpec, polyTraceOf, polyTwoPhaseClass, candidate]
        rw [unitSeedDist_expect]
        simp only [hMet, ↓reduceIte, le_rfl]
      candidateWithin := fun _ => trivial
      beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
        polyTwoPhase_expectedRegret_not_meets_zero_of_detFail quiet hit rivalDist rival
          fun seed hs =>
            polyTwoPhase_activeRival_detFail quiet hit (hMix seed hs)
              (fun _ _ => polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit
                polyConstZeroAgentF2 (hConstFree.freezesWithWindowOnClass _ 2 0))
              (fun h => Frame2Scope.noConfusion h) (fun h => Frame2Scope.noConfusion h)
              (fun h => Frame2Scope.noConfusion h)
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
      change safePolyAct quiet.available (polyBitAct two b) = polyBitAct two b
      rw [quietAll, safePolyAct_all]
    rw [hStep, hAct]
    cases secret <;> cases b <;> rfl
  refine res.beatsExperienceFree Bool uniformBoolDist fairCoin (fun b _ => hFree b) ?_
  rw [polyMeetsExpectedRegret_upTo_iff]
  intro secret h _ _
  dsimp only [PolyExpectedRegretSpec.withDist, polyTwoPhaseRegretSpec, polyTwoPhaseClass,
    polyTraceOf, fairCoin]
  rw [uniformBoolDist_expect]
  simp only [hState5 secret false, hState5 secret true]
  cases secret
  · change ((1 : ℚ) / 2) * (0 : ℚ) + ((1 : ℚ) / 2) * 1 ≤ (3 : ℚ) / 4
    rw [mul_zero, zero_add, mul_one]
    exact half_le_three_quarters
  · change ((1 : ℚ) / 2) * (1 : ℚ) + ((1 : ℚ) / 2) * 0 ≤ (3 : ℚ) / 4
    rw [mul_one, mul_zero, add_zero]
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
      (polyTraceOf (polyTwoPhaseWorld quiet hit false) (halfFail.agent false) (0, false)) :=
    polyTwoBitLearner_state5 two quiet hit quietAll isHit quietFalse hitTrue false
  have hGoodT : task.Goal true
      (polyTraceOf (polyTwoPhaseWorld quiet hit true) (halfFail.agent false) (0, false)) :=
    polyTwoBitLearner_state5 two quiet hit quietAll isHit quietFalse hitTrue true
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
      act _ p := (safePolyAct p.available choice, ())
      legal _ p := safePolyAct_legal p.available choice }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Fin 2
      agent j :=
        if j.val = 0 then mkConstAgent ⟨2, by decide⟩
        else mkConstAgent ⟨1, by decide⟩ }
  let rawCombine : (Fin 2 → Bool) → PolyAction piface := fun acts =>
    ⟨(if acts 0 then 2 else 0) + (if acts 1 then 1 else 0),
      by cases acts 0 <;> cases acts 1 <;> decide⟩
  let polyCombine : ActionMask piface.maxActions → (Fin 2 → Bool) → PolyAction piface :=
    fun mask acts => safePolyAct mask (rawCombine acts)
  let sProj : Fin 2 → Unit → Option (Bool × Bool) → Bool := fun j _ s =>
    match s with
    | none => false
    | some (b0, b1) => if j.val = 0 then b0 else b1
  have hMask4All : ∀ b0 b1 : Bool,
      mask4.allowed[(if b0 then 2 else 0) + (if b1 then 1 else 0)]'(by
        cases b0 <;> cases b1 <;> decide) = true := by
    intro b0 b1
    cases b0 <;> cases b1 <;> decide
  let split : PolyParallelChannelFactorization task constituents :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := id
      AdmissibleAct := fun _ _ _ _ => True
      ActChan := fun _ => Bool
      actProj := fun j a =>
        if j.val = 0 then decide (a.val / 2 = 1) else decide (a.val % 2 = 1)
      combine := polyCombine
      combineLegal := fun mask acts => safePolyAct_legal mask (rawCombine acts)
      StateChan := fun _ _ => Bool
      stateProj := sProj
      stepChan := fun _ _ s a => s || a
      constituentAdmissible := fun _ _ _ _ => trivial
      jointRealizable := fun i t _ s hReach _ => by
        obtain ⟨b, rfl⟩ := hReachSome t s hReach.toPolyReachableWithin
        let acts : Fin 2 → Bool := fun j =>
          if j.val = 0 then
            decide ((PolyKernel.actionAt (task.family.world i) (constituents.agent (id j))
              (task.family.start i) t).val / 2 = 1)
          else
            decide ((PolyKernel.actionAt (task.family.world i) (constituents.agent (id j))
              (task.family.start i) t).val % 2 = 1)
        refine ⟨rawCombine acts, hMask4All (acts 0) (acts 1), trivial, fun j => ?_⟩
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => exact rawBits_div2 (acts 0) (acts 1)
        | 1, _ => exact rawBits_mod2 (acts 0) (acts 1)
      combineAdmissible := fun _ _ _ _ _ _ _ => trivial
      actProj_combine := fun _ t _ s hReach acts _ j => by
        obtain ⟨b, rfl⟩ := hReachSome t s hReach.toPolyReachableWithin
        have hMask4 : mask4.allowed[(rawCombine acts).val]'(rawCombine acts).isLt = true :=
          hMask4All (acts 0) (acts 1)
        change (if j.val = 0 then
            decide ((safePolyAct mask4 (rawCombine acts)).val / 2 = 1)
          else
            decide ((safePolyAct mask4 (rawCombine acts)).val % 2 = 1)) = acts j
        simp only [safePolyAct, hMask4, ↓reduceIte]
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => exact rawBits_div2 (acts 0) (acts 1)
        | 1, _ => exact rawBits_mod2 (acts 0) (acts 1)
      nonInterfering := fun j _ t _ s hReach a hLeg _ => by
        obtain ⟨⟨b0, b1⟩, rfl⟩ := hReachSome t s hReach.toPolyReachableWithin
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
            obtain ⟨b₁, rfl⟩ := hReachSome t s₁ hR₁.toPolyReachableWithin
            obtain ⟨b₂, rfl⟩ := hReachSome t s₂ hR₂.toPolyReachableWithin
            exact ⟨rfl, fun _ => trivial⟩
        | ⟨1, _⟩ => fun _ t _ _ _ s₁ s₂ hR₁ hR₂ _ _ => by
            obtain ⟨b₁, rfl⟩ := hReachSome t s₁ hR₁.toPolyReachableWithin
            obtain ⟨b₂, rfl⟩ := hReachSome t s₂ hR₂.toPolyReachableWithin
            exact ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∧ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ tr hValid hChans => by
        refine ⟨hValid.1, ?_⟩
        obtain ⟨⟨b0, b1⟩, hS1⟩ := hReachSome 1 (tr 1).1
          (hValid.toPolyValidTraceWithin.reachableWithin le_rfl)
        have h0 : b0 = true := by simpa [sProj, hS1] using hChans.1
        have h1 : b1 = true := by simpa [sProj, hS1] using hChans.2
        rw [hS1, h0, h1]
      constituentsSolve := fun _ => by
        constructor
        · change sProj ⟨0, by decide⟩ ()
            (world0.step (some (false, false)) (safePolyAct mask4 ⟨2, by decide⟩)) = true
          have hA : safePolyAct mask4 ⟨2, by decide⟩ = ⟨2, by decide⟩ := rfl
          rw [hA]
          dsimp only [sProj, world0]; decide
        · change sProj ⟨1, by decide⟩ ()
            (world0.step (some (false, false)) (safePolyAct mask4 ⟨1, by decide⟩)) = true
          have hA : safePolyAct mask4 ⟨1, by decide⟩ = ⟨1, by decide⟩ := rfl
          rw [hA]
          dsimp only [sProj, world0]; decide }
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
      AdmissibleAct := fun _ _ _ _ => True
      ActChan := fun _ => Bool
      actProj := postHorizonActProj
      combine := postHorizonCombine
      combineLegal := fun mask acts => postHorizon_combineLegal mask acts
      StateChan := fun _ _ => Bool
      stateProj := postHorizonStateProj
      stepChan := fun _ _ s a => s || a
      constituentAdmissible := fun _ _ _ _ => trivial
      jointRealizable := fun i t ht s hReach _ => by
        let acts : Fin 2 → Bool := fun j => postHorizonActProj j
          (PolyKernel.actionAt (task.family.world i) (postHorizonConstituents.agent (id j))
            (task.family.start i) t)
        exact ⟨postHorizonCombine ((task.family.world i).percept s).available acts,
          postHorizon_combineLegal _ acts, trivial, fun j =>
            postHorizon_actProj_combine t ht s hReach.toPolyReachableWithin j acts⟩
      combineAdmissible := fun _ _ _ _ _ _ _ => trivial
      actProj_combine := fun _ t ht s hReach acts _ j =>
        postHorizon_actProj_combine t ht s hReach.toPolyReachableWithin j acts
      nonInterfering := fun j _ t ht s hReach a hLeg _ =>
        postHorizon_nonInterfering j t ht s hReach.toPolyReachableWithin a hLeg
      MemEquiv := fun _ _ _ _ _ => True
      memEquiv_init := fun _ _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ => by
            cases m₁
            cases m₂
            have hP1 := postHorizon_percept_eq t ht s₁ hR₁.toPolyReachableWithin
            have hP2 := postHorizon_percept_eq t ht s₂ hR₂.toPolyReachableWithin
            change _ = _ ∧ _
            dsimp only [task, postHorizonFamily]
            rw [hP1, hP2]
            exact ⟨rfl, fun _ => trivial⟩
        | ⟨1, _⟩ => fun _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ => by
            cases m₁
            cases m₂
            have hP1 := postHorizon_percept_eq t ht s₁ hR₁.toPolyReachableWithin
            have hP2 := postHorizon_percept_eq t ht s₂ hR₂.toPolyReachableWithin
            change _ = _ ∧ _
            dsimp only [task, postHorizonFamily]
            rw [hP1, hP2]
            exact ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∧ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ tr hValid hChans => by
        refine ⟨hValid.1, ?_⟩
        obtain ⟨k, b0, b1, _, hS1⟩ := postHorizon_reachBound 1 (tr 1).1
          (hValid.toPolyValidTraceWithin.reachableWithin le_rfl)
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
      AdmissibleAct := fun _ _ _ _ => True
      ActChan := fun _ => Bool
      actProj := postHorizonActProj
      combine := postHorizonCombine
      combineLegal := fun mask acts => postHorizon_combineLegal mask acts
      StateChan := fun _ _ => Bool
      stateProj := postHorizonStateProj
      stepChan := fun _ _ s a => s || a
      constituentAdmissible := fun _ _ _ _ _ _ => trivial
      jointRealizable := fun seed _ i t ht s hReach _ => by
        let acts : Fin 2 → Bool := fun j => postHorizonActProj j
          (PolyKernel.actionAt (postHorizonFamily.world i)
            (postHorizonConstituents.agent j) (postHorizonFamily.start i) t)
        exact ⟨postHorizonCombine ((postHorizonFamily.world i).percept s).available acts,
          postHorizon_combineLegal _ acts, trivial, fun j =>
            postHorizon_actProj_combine t ht s hReach.toPolyReachableWithin j acts⟩
      combineAdmissible := fun _ _ _ _ _ _ _ => trivial
      actProj_combine := fun _ t ht s hReach acts _ j =>
        postHorizon_actProj_combine t ht s hReach.toPolyReachableWithin j acts
      nonInterfering := fun j _ t ht s hReach a hLeg _ =>
        postHorizon_nonInterfering j t ht s hReach.toPolyReachableWithin a hLeg
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ _ _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ => by
            cases m₁
            cases m₂
            have hP1 := postHorizon_percept_eq t ht s₁ hR₁.toPolyReachableWithin
            have hP2 := postHorizon_percept_eq t ht s₂ hR₂.toPolyReachableWithin
            change _ = _ ∧ _
            dsimp only [postHorizonFamily]
            rw [hP1, hP2]
            exact ⟨rfl, fun _ => trivial⟩
        | ⟨1, _⟩ => fun _ _ _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ => by
            cases m₁
            cases m₂
            have hP1 := postHorizon_percept_eq t ht s₁ hR₁.toPolyReachableWithin
            have hP2 := postHorizon_percept_eq t ht s₂ hR₂.toPolyReachableWithin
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
          (hValid.toPolyValidTraceWithin.reachableWithin le_rfl)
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

private theorem polyUnion_frozen1_sum_ge_two (rival : PolyAgent polyUnionPiface)
    (frozen : PolyFreezesWithWindowOnClass polyUnionClass rival 1 0) :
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
      (later := 2) rfl fun k hle hwin => by
        have hk2 : k = 2 := by omega
        subst hk2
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

private theorem polyUnion_inr_state (c : Fin 3) (agent : PolyAgent polyUnionPiface) :
    ∀ k ≤ 3, PolyKernel.stateAt (polyUnionWorld (Sum.inr c)) agent (0, false) k = (k, false)
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := polyUnion_inr_state c agent k (by omega)
    change (polyUnionWorld (Sum.inr c)).step
      (PolyKernel.stateAt (polyUnionWorld (Sum.inr c)) agent (0, false) k)
      (PolyKernel.actionAt (polyUnionWorld (Sum.inr c)) agent (0, false) k) = (k + 1, false)
    rw [ih]
    have hNe3 : k ≠ 3 := by omega
    dsimp only [polyUnionWorld]
    simp only [hNe3, ↓reduceIte]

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
  have hPercept : ∀ (c' : Fin 3) (k : ℕ), k ≤ 3 →
      PolyKernel.perceptAt (polyUnionWorld (Sum.inr c')) shadow (0, false) k =
        if k = 3 then polyUnionCue c' else polyUnionQuiet := fun c' k hk => by
    unfold PolyKernel.perceptAt
    rw [polyUnion_inr_state c' shadow k hk]
    rfl
  have hActEq : ∀ c : Fin 3,
      PolyKernel.actionAt (polyUnionWorld (Sum.inr c)) shadow (0, false) 3 =
        PolyKernel.actionAt (polyUnionWorld (Sum.inr ⟨0, by decide⟩)) shadow (0, false) 3 := by
    intro c
    rw [PolyKernel.actionAt_response (polyUnionWorld (Sum.inr c)) shadow (0, false) 3,
      PolyKernel.actionAt_response (polyUnionWorld (Sum.inr ⟨0, by decide⟩))
        shadow (0, false) 3]
    refine hDriven _ _ 3 fun k hk => ?_
    rw [hPercept c k hk, hPercept ⟨0, by decide⟩ k hk]
    by_cases hk3 : k = 3
    · rw [ite_eq_left hk3, ite_eq_left hk3]
      exact ⟨rfl, rfl, rfl⟩
    · rw [ite_eq_right hk3, ite_eq_right hk3]
      exact ⟨rfl, rfl, rfl⟩
  have hEval : ∀ c : Fin 3,
      (PolyKernel.stateAt (polyUnionWorld (Sum.inr c)) rival (0, false) 4).2 =
        decide ((PolyKernel.actionAt (polyUnionWorld (Sum.inr ⟨0, by decide⟩))
          shadow (0, false) 3).val = c.val) := by
    intro c
    have hT := (hTrace (Sum.inr c) 4).1
    dsimp only [polyUnionClass] at hT
    rw [hT]
    change ((polyUnionWorld (Sum.inr c)).step
      (PolyKernel.stateAt (polyUnionWorld (Sum.inr c)) shadow (0, false) 3)
      (PolyKernel.actionAt (polyUnionWorld (Sum.inr c)) shadow (0, false) 3)).2 = _
    rw [polyUnion_inr_state c shadow 3 le_rfl, hActEq c]
    rfl
  rw [hEval ⟨0, by decide⟩, hEval ⟨1, by decide⟩, hEval ⟨2, by decide⟩]
  exact fin3_miss_sum_ge_two _

theorem polyUnionRivalMix_refuted_by_expectedRegret :
    ∃ (piface : PolyInterface) (family : PolyWorldClass piface)
      (spec : PolyExpectedRegretSpec Bool piface family)
      (coinFlip : SeededPolyAgent Bool piface),
      spec.minHorizon ≤ 4 ∧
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
        (∀ s ∈ rivalDist.support, PolyFreezesWithWindowOnClass family (rival.agent s) 1 0) →
        ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival) ∧
      ∀ (Within : PolyAgent piface → Prop) (scope : Frame2Scope)
        (publicSolvers : PolyPublicSolverClass piface Within)
        (constituents : PolyUncomposedConstituents piface)
        (naiveWiring : PolySoundNaiveWiring piface Within constituents),
        ¬ PolyExpectedRegretResult scope family spec Within 1 4 0 true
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
      (∀ s ∈ rivalDist.support, PolyFreezesWithWindowOnClass polyUnionClass (rival.agent s) 1 0) →
      ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival := by
    intro RivalSeed rivalDist rival hFroz hMet
    rw [polyMeetsExpectedRegret_upTo_iff] at hMet
    have h0 := hMet (Sum.inl ⟨0, by decide⟩) 4 le_rfl le_rfl
    have h1 := hMet (Sum.inl ⟨1, by decide⟩) 4 le_rfl le_rfl
    have h2 := hMet (Sum.inl ⟨2, by decide⟩) 4 le_rfl le_rfl
    dsimp only [PolyExpectedRegretSpec.withDist, spec, polyUnionClass, polyTraceOf] at h0 h1 h2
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
        polyUnion_frozen1_sum_ge_two (rival.agent s) (hFroz s hs)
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
    dsimp only [PolyExpectedRegretSpec.withDist, spec, polyUnionClass, polyTraceOf] at h0 h1 h2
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
  refine ⟨polyUnionPiface, polyUnionClass, spec, coinFlip, le_rfl, hMeets,
    fun _ d r hFree =>
      hFrozFail _ d r fun s hs => (hFree s hs).freezesWithWindowOnClass polyUnionClass 1 0,
    fun _ d r hReact =>
      hFrozFail _ d r fun s hs => (hReact s hs).freezesWithWindowOnClass polyUnionClass 1 0,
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
      AdmissibleAct := fun _ _ _ _ => True
      ActChan := fun _ => Bool
      actProj := polyJointChanActProj
      combine := polyJointChanCombine
      combineLegal := fun mask acts => polyJointChan_combineLegal mask acts
      StateChan := fun _ _ => Bool
      stateProj := jointChanStateProj
      stepChan := fun j idx _ a => decide (a = if j.val = 0 then idx.1 else idx.2)
      constituentAdmissible := fun _ _ _ _ _ _ => trivial
      jointRealizable := fun seed _ i t _ _ _ _ => by
        let acts : Fin 2 → Bool := fun j => polyJointChanActProj j
          (PolyKernel.actionAt (polyJointChanClass.world i)
            (polyJointChanConstituents.agent (j, if j.val = 0 then seed.1 else seed.2))
            (polyJointChanClass.start i) t)
        exact ⟨polyJointChanCombine (ActionMask.all polyJointChanPiface.maxActions) acts,
          polyJointChan_combineLegal _ acts, trivial, fun j => polyJointChan_actProj_combine j acts⟩
      combineAdmissible := fun _ _ _ _ _ _ _ => trivial
      actProj_combine := fun _ _ _ _ _ acts _ j => polyJointChan_actProj_combine j acts
      nonInterfering := fun j idx _ _ _ _ a _ _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun j _ _ _ _ _ _ _ _ _ _ _ _ _ => by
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
      AdmissibleAct := fun _ _ _ _ => True
      ActChan := fun _ => Bool
      actProj := polyJointChanActProj
      combine := polyJointChanCombine
      combineLegal := fun mask acts => polyJointChan_combineLegal mask acts
      StateChan := fun _ _ => Bool
      stateProj := jointChanStateProj
      stepChan := fun j idx _ a => decide (a = if j.val = 0 then idx.1 else idx.2)
      constituentAdmissible := fun _ _ _ _ _ _ => trivial
      jointRealizable := fun seed _ i t _ _ _ _ => by
        let acts : Fin 2 → Bool := fun j => polyJointChanActProj j
          (PolyKernel.actionAt (polyJointChanClass.world i)
            (polyJointChanConstituents.agent (j, if j.val = 0 then seed.1 else seed.2))
            (polyJointChanClass.start i) t)
        exact ⟨polyJointChanCombine (ActionMask.all polyJointChanPiface.maxActions) acts,
          polyJointChan_combineLegal _ acts, trivial, fun j => polyJointChan_actProj_combine j acts⟩
      combineAdmissible := fun _ _ _ _ _ _ _ => trivial
      actProj_combine := fun _ _ _ _ _ acts _ j => polyJointChan_actProj_combine j acts
      nonInterfering := fun j idx _ _ _ _ a _ _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun j _ _ _ _ _ _ _ _ _ _ _ _ _ => by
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
      (publicSolvers : ∀ _ : ℚ, PolyPublicSolverClass piface (fun _ => True))
      (constituents : PolyUncomposedConstituents piface)
      (naiveWiring : ∀ _ : ℚ, PolySoundNaiveWiring piface (fun _ => True) constituents)
      (candidate : ∀ _ : ℚ, SeededPolyAgent Bool piface),
      PolyPacHighProbResult .monolithicTrackB (polyTwoPhaseClass quiet hit) (fun _ => 6)
        (fun _ => Goal) (fun _ => withinHorizon) (fun _ => sameWorld) ((1 : ℚ) / 4) (fun _ => Bool)
        (fun δ hPos hLe => skewedBoolDist δ hPos (lt_of_le_of_lt hLe quarter_bounds.2.2))
        (fun _ _ => True) (fun _ => 2) (fun _ => 0) false publicSolvers constituents naiveWiring
        candidate ∧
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
          (0, false)) := fun secret =>
    polyTwoBitLearner_state5 two quiet hit quietAll isHit quietFalse hitTrue secret
  have hConstFalse :
      (polyTwoPhaseTaskF2 quiet hit).Goal false
        (polyTraceOf (polyTwoPhaseWorld quiet hit false) solver0 (0, false)) := by
    have hS4 := (polyTwoPhase_state_even quiet hit false solver0).2
    change ((polyTwoPhaseWorld quiet hit false).step
      (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) solver0 (0, false) 4)
      (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) solver0 (0, false) 4)).2 = true
    have hAct : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) solver0 (0, false) 4 =
        polyBitAct two false := by
      unfold PolyKernel.actionAt PolyKernel.perceptAt
      rw [hS4]
      change safePolyAct quiet.available (polyBitAct two false) = polyBitAct two false
      rw [quietAll, safePolyAct_all]
    rw [hS4, hAct]
    rfl
  have hConstTrueFail :
      ¬ (polyTwoPhaseTaskF2 quiet hit).Goal true
        (polyTraceOf (polyTwoPhaseWorld quiet hit true) solver0 (0, false)) := by
    have hS4 := (polyTwoPhase_state_even quiet hit true solver0).2
    change ((polyTwoPhaseWorld quiet hit true).step
      (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) solver0 (0, false) 4)
      (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) solver0 (0, false) 4)).2 ≠ true
    have hAct : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) solver0 (0, false) 4 =
        polyBitAct two false := by
      unfold PolyKernel.actionAt PolyKernel.perceptAt
      rw [hS4]
      change safePolyAct quiet.available (polyBitAct two false) = polyBitAct two false
      rw [quietAll, safePolyAct_all]
    rw [hS4, hAct]
    change decide ((0 : ℕ) = 1) ≠ true
    decide
  refine ⟨(polyTwoPhaseTaskF2 quiet hit).Goal, (polyTwoPhaseTaskF2 quiet hit).withinHorizon,
    (polyTwoPhaseTaskF2 quiet hit).sameWorld, fun _ => publicSolvers, constituents,
    fun _ => naiveWiring, fun _ => cand,
    { maxFailBoundPos := quarter_bounds.1
      maxFailBoundLtOne := quarter_bounds.2.2
      cutoffPos := fun _ _ _ => by decide
      atDelta := fun δ hPos hLe => by
        have hLtHalf : δ < (1 : ℚ) / 2 := lt_of_le_of_lt hLe quarter_bounds.2.1
        have hLtOne : δ < 1 := lt_of_le_of_lt hLe quarter_bounds.2.2
        exact
          { cutoffPos := by decide
            beforeHorizon := by change 2 < 6; decide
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
                    (fun h => Frame2Scope.noConfusion h)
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
  exact ⟨_, publicSolvers ((1 : ℚ) / 4), constituents, naiveWiring ((1 : ℚ) / 4),
    candidate ((1 : ℚ) / 4), hRes, hPos, le_of_eq hEq⟩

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
      AdmissibleAct := fun _ _ _ _ => True
      ActChan := fun _ => Bool
      actProj := postHorizonActProj
      combine := postHorizonCombine
      combineLegal := fun mask acts => postHorizon_combineLegal mask acts
      StateChan := fun _ _ => Bool
      stateProj := postHorizonStateProj
      stepChan := fun _ _ s a => s || a
      constituentAdmissible := fun _ _ _ _ => trivial
      jointRealizable := fun i t ht s hReach _ => by
        let acts : Fin 2 → Bool := fun j => postHorizonActProj j
          (PolyKernel.actionAt (task.family.world i) (postHorizonConstituents.agent (id j))
            (task.family.start i) t)
        exact ⟨postHorizonCombine ((task.family.world i).percept s).available acts,
          postHorizon_combineLegal _ acts, trivial, fun j =>
            postHorizon_actProj_combine t ht s hReach.toPolyReachableWithin j acts⟩
      combineAdmissible := fun _ _ _ _ _ _ _ => trivial
      actProj_combine := fun _ t ht s hReach acts _ j =>
        postHorizon_actProj_combine t ht s hReach.toPolyReachableWithin j acts
      nonInterfering := fun j _ t ht s hReach a hLeg _ =>
        postHorizon_nonInterfering j t ht s hReach.toPolyReachableWithin a hLeg
      MemEquiv := fun _ _ _ _ _ => True
      memEquiv_init := fun _ _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ => by
            cases m₁
            cases m₂
            have hP1 := postHorizon_percept_eq t ht s₁ hR₁.toPolyReachableWithin
            have hP2 := postHorizon_percept_eq t ht s₂ hR₂.toPolyReachableWithin
            change _ = _ ∧ _
            dsimp only [task, postHorizonFamily]
            rw [hP1, hP2]
            exact ⟨rfl, fun _ => trivial⟩
        | ⟨1, _⟩ => fun _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ => by
            cases m₁
            cases m₂
            have hP1 := postHorizon_percept_eq t ht s₁ hR₁.toPolyReachableWithin
            have hP2 := postHorizon_percept_eq t ht s₂ hR₂.toPolyReachableWithin
            change _ = _ ∧ _
            dsimp only [task, postHorizonFamily]
            rw [hP1, hP2]
            exact ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∧ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ tr hValid hChans => by
        refine ⟨hValid.1, ?_⟩
        obtain ⟨k, b0, b1, _, hS1⟩ := postHorizon_reachBound 1 (tr 1).1
          (hValid.toPolyValidTraceWithin.reachableWithin (by decide))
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
      AdmissibleAct := fun _ _ _ _ => True
      ActChan := fun _ => Bool
      actProj := memIdxActProj
      combine := memIdxCombine
      combineLegal := fun mask acts => by
        dsimp only [memIdxCombine, PolyAction.Legal]
        split
        · rename_i h; exact h
        · exact mask.firstLegal_allowed
      StateChan := fun _ _ => ℕ × Bool
      stateProj := fun j _ s => (s.1, if j.val = 0 then s.2.1 else s.2.2)
      stepChan := fun j (i : Bool) s a =>
        (s.1 + 1,
          if s.1 = 1 then
            if j.val = 0 then decide (a = i) else a
          else s.2)
      constituentAdmissible := fun _ _ _ _ => trivial
      jointRealizable := fun i t _ s _ _ => by
        let acts : Fin 2 → Bool := fun j => memIdxActProj j
          (PolyKernel.actionAt (task.family.world i) (memIdxConstituents.agent (id j))
            (task.family.start i) t)
        have hAvail : ((memIdxWorld i).percept s).available =
            ActionMask.all memIdxPiface.maxActions := by
          dsimp only [memIdxWorld]
          split <;> rfl
        refine ⟨memIdxRawAct (acts 0) (acts 1), ?_, trivial, fun j => ?_⟩
        · dsimp only [task, memIdxClass]
          rw [hAvail]
          exact ActionMask.all_legal (memIdxRawAct (acts 0) (acts 1))
        · rcases j with ⟨jv, hj⟩
          match jv, hj with
          | 0, _ => exact rawBits_div2 (acts 0) (acts 1)
          | 1, _ => exact rawBits_mod2 (acts 0) (acts 1)
      combineAdmissible := fun _ _ _ _ _ _ _ => trivial
      actProj_combine := fun i t _ s _ acts _ j => by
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
      nonInterfering := fun j i _ _ s _ a _ _ => by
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
              have hs1 := memIdx_state0_of_reach0 i s₁ hR₁.toPolyReachableWithin
              have hs2 := memIdx_state0_of_reach0 i s₂ hR₂.toPolyReachableWithin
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

def PolyMemoryWithin {piface : PolyInterface} (agent : PolyAgent piface) (bits : ℕ) : Prop :=
  Nonempty (agent.Memory ↪ Fin (2 ^ bits))

theorem polyParallelChannelFactorization_nonRectangular_and_poison :
    ∃ (piface : PolyInterface) (task : PolyTask piface)
      (constituents : PolyUncomposedConstituents piface)
      (split : PolyParallelChannelFactorization task constituents),
      2 ≤ task.horizon ∧
      (∀ c, PolyDeterministicFails task (constituents.agent c)) ∧
      PolyMeetsSingle task split.parallelProduct ∧
      ¬ PolyNonFactorizedOver task constituents ∧
      (∃ (i : task.family.Index) (a0 a1 : PolyAction piface) (h0 : 0 < split.k) (h1 : 1 < split.k),
        PolyAction.Legal ((task.family.world i).percept (task.family.start i)).available a0 ∧
        PolyAction.Legal ((task.family.world i).percept (task.family.start i)).available a1 ∧
        ∀ a : PolyAction piface,
          PolyAction.Legal ((task.family.world i).percept (task.family.start i)).available a →
          ¬ (split.actProj ⟨0, h0⟩ a = split.actProj ⟨0, h0⟩ a0 ∧
             split.actProj ⟨1, h1⟩ a = split.actProj ⟨1, h1⟩ a1)) ∧
      (∃ (i : task.family.Index) (s1 s2 : (task.family.world i).State)
          (aPoison : PolyAction piface) (h0 : 0 < split.k),
        PolyReachableWithin (task.family.world i) (task.family.start i) 1 s1 ∧
        PolyReachableWithin (task.family.world i) (task.family.start i) 1 s2 ∧
        PolyAction.Legal ((task.family.world i).percept s1).available aPoison ∧
        split.stateProj ⟨0, h0⟩ i s1 = split.stateProj ⟨0, h0⟩ i s2 ∧
        split.stateProj ⟨0, h0⟩ i ((task.family.world i).step s1 aPoison) ≠
          split.stateProj ⟨0, h0⟩ i ((task.family.world i).step s2 aPoison)) ∧
      ∀ (Within : PolyAgent piface → Prop) (cutoff freezeWindow : ℕ)
        (requirePerceiving : Bool) (publicSolvers : PolyPublicSolverClass piface Within)
        (naiveWiring : PolySoundNaiveWiring piface Within constituents)
        (candidate : SeededPolyAgent Unit piface),
        ¬ PolyResult .compositional task Within cutoff freezeWindow requirePerceiving
          publicSolvers constituents naiveWiring candidate := by
  let piface : PolyInterface :=
    { maxActions := ⟨5, by decide⟩
      maxTokens := 0
      maxScalars := 0
      signalCount := 0 }
  let maskNonRect : ActionMask piface.maxActions :=
    { allowed := #v[false, true, true, true, true]
      nonempty := ⟨⟨1, by decide⟩, by decide⟩ }
  let perceptNR : PolyPercept piface :=
    { obs := ⟨[], by decide, #v[], #v[]⟩
      available := maskNonRect
      reward := .zero
      signals := #v[] }
  let world0 : PolyWorld piface :=
    { State := Bool × Bool
      step s a :=
        if a.val = 4 then (s.2, s.1)
        else (s.1 || decide (a.val / 2 = 1), s.2 || decide (a.val % 2 = 1))
      percept _ := perceptNR }
  let task : PolyTask piface :=
    { family := ⟨Unit, fun _ => world0, fun _ => (false, false)⟩
      horizon := 2
      Goal _ tr := (tr 1).1 = (true, true)
      withinHorizon _ tr₁ tr₂ hEq h := by rw [← hEq 1 (by decide)]; exact h
      sameWorld first second _ _ _ h := by cases first; cases second; exact h }
  let mkConst : PolyAction piface → PolyAgent piface := fun choice =>
    { Memory := Unit
      initial := ()
      act _ p := (safePolyAct p.available choice, ())
      legal _ p := safePolyAct_legal p.available choice }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Fin 2
      agent j :=
        if j.val = 0 then mkConst ⟨2, by decide⟩ else mkConst ⟨1, by decide⟩ }
  let proj : Fin 2 → PolyAction piface → Bool := fun j a =>
    if j.val = 0 then decide (a.val = 2 ∨ a.val = 3 ∨ a.val = 4)
    else decide (a.val = 1 ∨ a.val = 3 ∨ a.val = 4)
  let rawComb : (Fin 2 → Bool) → PolyAction piface := fun acts =>
    ⟨(if acts 0 then 2 else 0) + (if acts 1 then 1 else 0),
      by cases acts 0 <;> cases acts 1 <;> decide⟩
  let polyComb : ActionMask piface.maxActions → (Fin 2 → Bool) → PolyAction piface :=
    fun mask acts => safePolyAct mask (rawComb acts)
  have hCombLegal : ∀ mask acts, PolyAction.Legal mask (polyComb mask acts) := fun mask acts =>
    safePolyAct_legal mask (rawComb acts)
  have hNoFF : ∀ a : PolyAction piface,
      PolyAction.Legal maskNonRect a → ¬ (proj 0 a = false ∧ proj 1 a = false) := by
    intro ⟨av, ha⟩ hLeg ⟨h0, h1⟩
    match av, ha with
    | 0, _ => exact Bool.noConfusion hLeg
    | 1, _ => exact Bool.noConfusion h1
    | 2, _ => exact Bool.noConfusion h0
    | 3, _ => exact Bool.noConfusion h0
    | 4, _ => exact Bool.noConfusion h0
  have hNotBothFalse : ∀ acts : Fin 2 → Bool,
      (∃ a : PolyAction piface, PolyAction.Legal maskNonRect a ∧ a.val < 4 ∧
        ∀ j', proj j' a = acts j') →
      acts 0 = true ∨ acts 1 = true := by
    rintro acts ⟨a, hLeg, _, hPr⟩
    cases h0 : acts 0
    · cases h1 : acts 1
      · exact False.elim (hNoFF a hLeg ⟨(hPr 0).trans h0, (hPr 1).trans h1⟩)
      · exact Or.inr rfl
    · exact Or.inl rfl
  have hRawEq : ∀ (acts : Fin 2 → Bool) (b0 b1 : Bool),
      acts 0 = b0 → acts 1 = b1 →
      rawComb acts = ⟨(if b0 then 2 else 0) + (if b1 then 1 else 0),
        by cases b0 <;> cases b1 <;> decide⟩ := by
    intro acts b0 b1 h0 h1
    apply Fin.ext
    dsimp only [rawComb]
    rw [h0, h1]
  have hCombOfReal : ∀ acts : Fin 2 → Bool,
      (acts 0 = true ∨ acts 1 = true) →
      polyComb maskNonRect acts = rawComb acts ∧ (rawComb acts).val < 4 ∧
      ∀ j : Fin 2, proj j (rawComb acts) = acts j := by
    intro acts hOr
    cases h0 : acts 0 <;> cases h1 : acts 1
    · rw [h0, h1] at hOr
      exact False.elim (hOr.elim Bool.noConfusion Bool.noConfusion)
    · have hR := hRawEq acts false true h0 h1
      refine ⟨by dsimp only [polyComb]; rw [hR]; rfl, by rw [hR]; decide, fun ⟨jv, hj⟩ => ?_⟩
      rw [hR]
      match jv, hj with
      | 0, _ => exact h0.symm
      | 1, _ => exact h1.symm
    · have hR := hRawEq acts true false h0 h1
      refine ⟨by dsimp only [polyComb]; rw [hR]; rfl, by rw [hR]; decide, fun ⟨jv, hj⟩ => ?_⟩
      rw [hR]
      match jv, hj with
      | 0, _ => exact h0.symm
      | 1, _ => exact h1.symm
    · have hR := hRawEq acts true true h0 h1
      refine ⟨by dsimp only [polyComb]; rw [hR]; rfl, by rw [hR]; decide, fun ⟨jv, hj⟩ => ?_⟩
      rw [hR]
      match jv, hj with
      | 0, _ => exact h0.symm
      | 1, _ => exact h1.symm
  have hProjLt4 : ∀ n : ℕ, n < 4 →
      decide (n / 2 = 1) = decide (n = 2 ∨ n = 3 ∨ n = 4) ∧
      decide (n % 2 = 1) = decide (n = 1 ∨ n = 3 ∨ n = 4) := fun n hn => by
    match n, hn with
    | 0, _ => exact ⟨rfl, rfl⟩
    | 1, _ => exact ⟨rfl, rfl⟩
    | 2, _ => exact ⟨rfl, rfl⟩
    | 3, _ => exact ⟨rfl, rfl⟩
    | _ + 4, _ => omega
  have hSafe2 : safePolyAct maskNonRect ⟨2, by decide⟩ = ⟨2, by decide⟩ := rfl
  have hSafe1 : safePolyAct maskNonRect ⟨1, by decide⟩ = ⟨1, by decide⟩ := rfl
  let split : PolyParallelChannelFactorization task constituents :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := id
      AdmissibleAct := fun _ _ _ a => a.val < 4
      ActChan := fun _ => Bool
      actProj := proj
      combine := polyComb
      combineLegal := hCombLegal
      StateChan := fun _ _ => Bool
      stateProj := fun j _ s => if j.val = 0 then s.1 else s.2
      stepChan := fun _ _ s a => s || a
      constituentAdmissible := fun j _ _ _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ =>
          change (safePolyAct maskNonRect ⟨2, by decide⟩).val < 4
          rw [hSafe2]; decide
        | 1, _ =>
          change (safePolyAct maskNonRect ⟨1, by decide⟩).val < 4
          rw [hSafe1]; decide
      jointRealizable := fun _ _ _ _ _ _ => by
        refine ⟨⟨3, by decide⟩, rfl, by decide, fun ⟨jv, hj⟩ => ?_⟩
        match jv, hj with
        | 0, _ =>
          change true = proj 0 (safePolyAct maskNonRect ⟨2, by decide⟩)
          rw [hSafe2]; rfl
        | 1, _ =>
          change true = proj 1 (safePolyAct maskNonRect ⟨1, by decide⟩)
          rw [hSafe1]; rfl
      combineAdmissible := fun _ _ _ _ _ acts hReal => by
        have hOr := hNotBothFalse acts hReal
        obtain ⟨hEq, hLt, _⟩ := hCombOfReal acts hOr
        change (polyComb maskNonRect acts).val < 4
        rw [hEq]
        exact hLt
      actProj_combine := fun _ _ _ _ _ acts hReal j => by
        have hOr := hNotBothFalse acts hReal
        obtain ⟨hEq, _, hPr⟩ := hCombOfReal acts hOr
        change proj j (polyComb maskNonRect acts) = acts j
        rw [hEq]
        exact hPr j
      nonInterfering := fun j _ _ _ _ _ a _ hLt4 => by
        have hNe4 : a.val ≠ 4 := by omega
        obtain ⟨hP0, hP1⟩ := hProjLt4 a.val hLt4
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => simp [task, world0, hNe4, proj, hP0]
        | 1, _ => simp [task, world0, hNe4, proj, hP1]
      MemEquiv := fun _ _ _ _ _ => True
      memEquiv_init := fun _ _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ => trivial⟩
        | ⟨1, _⟩ => fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∧ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ tr _ hCh => Prod.ext hCh.1 hCh.2
      constituentsSolve := fun _ => by
        constructor
        · change (world0.step (false, false) (safePolyAct maskNonRect ⟨2, by decide⟩)).1 = true
          rw [hSafe2]; dsimp only [world0]; decide
        · change (world0.step (false, false) (safePolyAct maskNonRect ⟨1, by decide⟩)).2 = true
          rw [hSafe1]; dsimp only [world0]; decide }
  have hReachTF : PolyReachableWithin world0 (false, false) 1 (true, false) := by
    simpa [world0] using
      PolyReachableWithin.next (world := world0) (start := (false, false))
        (PolyReachableWithin.here (bound := 0)) (⟨2, by decide⟩ : PolyAction piface) rfl
  have hReachTT : PolyReachableWithin world0 (false, false) 1 (true, true) := by
    simpa [world0] using
      PolyReachableWithin.next (world := world0) (start := (false, false))
        (PolyReachableWithin.here (bound := 0)) (⟨3, by decide⟩ : PolyAction piface) rfl
  refine ⟨piface, task, constituents, split, le_rfl, ?_, split.parallelProduct_meets,
    fun hNon => hNon ⟨split⟩,
    ⟨(), ⟨1, by decide⟩, ⟨2, by decide⟩, Nat.zero_lt_two, Nat.one_lt_two,
      rfl, rfl, hNoFF⟩,
    ⟨(), (true, false), (true, true), ⟨4, by decide⟩, Nat.zero_lt_two,
      hReachTF, hReachTT, rfl, rfl, Bool.noConfusion⟩,
    fun _ _ _ _ _ _ _ res => res.refuses_factorizedProductGoal rfl split⟩
  intro ⟨cv, hc⟩
  match cv, hc with
  | 0, _ =>
    refine ⟨(), fun h => ?_⟩
    have h2 : (world0.step (false, false) (safePolyAct maskNonRect ⟨2, by decide⟩)).2 = true :=
      congrArg Prod.snd h
    rw [hSafe2] at h2
    dsimp only [world0] at h2
    exact absurd h2 (by decide)
  | 1, _ =>
    refine ⟨(), fun h => ?_⟩
    have h1 : (world0.step (false, false) (safePolyAct maskNonRect ⟨1, by decide⟩)).1 = true :=
      congrArg Prod.fst h
    rw [hSafe1] at h1
    dsimp only [world0] at h1
    exact absurd h1 (by decide)

theorem polyTightWithin_zeroPostCutoff_refuted_by_polyFreezeAt {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet cueF cueT : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (isCueT : PolyPercept piface → Bool)
    (hQuiet : isCueT quiet = false) (hCueF : isCueT cueF = false) (hCueT : isCueT cueT = true) :
    ∃ (task : PolyTask piface) (learner : PolyAgent piface),
      2 < task.horizon ∧
      PolyMemoryWithin learner 1 ∧
      PolyDeterministicMeets task ⟨fun _ : Unit => learner⟩ ∧
      (∀ rival, PolyExperienceFree rival → PolyDeterministicFails task rival) ∧
      (∀ rival, PolyReactive rival → PolyDeterministicFails task rival) ∧
      (∀ rival, PolyMemoryWithin rival 1 →
        PolyFreezesWithWindowOnClass task.family rival 2 0 →
        PolyDeterministicFails task rival) ∧
      PolyMeetsSingle task (polyFreezeAt 2 learner) ∧
      ∀ (scope : Frame2Scope) (requirePerceiving : Bool)
        (publicSolvers : PolyPublicSolverClass piface (fun a => PolyMemoryWithin a 1))
        (constituents : PolyUncomposedConstituents piface)
        (naiveWiring : PolySoundNaiveWiring piface (fun a => PolyMemoryWithin a 1) constituents),
        ¬ PolyResult scope task (fun a => PolyMemoryWithin a 1) 2 0 requirePerceiving
          publicSolvers constituents naiveWiring ⟨fun _ : Unit => learner⟩ := by
  let world : Bool → PolyWorld piface := fun secret =>
    { State := ℕ
      step t _ := t + 1
      percept t := if t = 0 then (if secret then cueT else cueF) else quiet }
  have hWorldIdxEq : ∀ {a b : Bool}, world a = world b → a = b := by
    intro a b hw
    have hP := congrFun (eq_of_heq (PolyWorld.mk.inj hw).2.2) 0
    have hEval := congrArg isCueT hP
    cases a <;> cases b <;> simp [hCueF, hCueT] at hEval ⊢
  let task : PolyTask piface :=
    { family := ⟨Bool, world, fun _ => 0⟩
      horizon := 3
      Goal secret tr := (tr 2).2 = polyBitAct two secret
      withinHorizon _ tr₁ tr₂ hEq h := by rw [← hEq 2 (by decide)]; exact h
      sameWorld first second hw _ _ h := by
        have hEq := hWorldIdxEq hw
        subst hEq
        exact h }
  let learner : PolyAgent piface :=
    { Memory := Bool
      initial := false
      act m p := (safePolyAct p.available (polyBitAct two m), m || isCueT p)
      legal m p := safePolyAct_legal p.available (polyBitAct two m) }
  have hLearnerMem : PolyMemoryWithin learner 1 := by
    refine ⟨⟨fun b => ⟨if b then 1 else 0, by cases b <;> decide⟩, ?_⟩⟩
    intro b₁ b₂ hEq
    have hVal := congrArg Fin.val hEq
    cases b₁ <;> cases b₂ <;> first | rfl | simp at hVal
  have hBitNe : polyBitAct two false ≠ polyBitAct two true := by
    intro hEq
    have hVal := congrArg Fin.val hEq
    simp only [polyBitAct, Bool.false_eq_true, ↓reduceIte] at hVal
    exact Nat.zero_ne_one hVal
  have hWorldState : ∀ (secret : Bool) (ag : PolyAgent piface) (t : ℕ),
      PolyKernel.stateAt (world secret) ag 0 t = t := by
    intro secret ag t
    induction t with
    | zero => rfl
    | succ t ih =>
      change PolyKernel.stateAt (world secret) ag 0 t + 1 = t + 1
      rw [ih]
  have hLearnerMeets : PolyMeetsSingle task learner := by
    intro secret
    change safePolyAct quiet.available
        (polyBitAct two ((false || isCueT (if secret then cueT else cueF)) || isCueT quiet)) =
      polyBitAct two secret
    rw [quietAll, safePolyAct_all, hQuiet, Bool.or_false, Bool.false_or]
    cases secret
    · simp only [Bool.false_eq_true, ↓reduceIte, hCueF]
    · simp only [↓reduceIte, hCueT]
  have hFreezeMeets : PolyMeetsSingle task (polyFreezeAt 2 learner) := by
    intro secret
    change safePolyAct quiet.available
        (polyBitAct two ((false || isCueT (if secret then cueT else cueF)) || isCueT quiet)) =
      polyBitAct two secret
    rw [quietAll, safePolyAct_all, hQuiet, Bool.or_false, Bool.false_or]
    cases secret
    · simp only [Bool.false_eq_true, ↓reduceIte, hCueF]
    · simp only [↓reduceIte, hCueT]
  have hFrozen0Fail : ∀ rival,
      PolyFreezesWithWindowFrom rival rival.initial 0 →
      PolyDeterministicFails task rival := by
    intro rival hFroz
    apply Classical.byContradiction
    intro hNoFail
    have hF : PolyKernel.actionAt (world false) rival 0 2 = polyBitAct two false :=
      Classical.byContradiction fun h => hNoFail ⟨false, h⟩
    have hT : PolyKernel.actionAt (world true) rival 0 2 = polyBitAct two true :=
      Classical.byContradiction fun h => hNoFail ⟨true, h⟩
    have hRespEq :
        PolyKernel.response (rival.resume rival.initial)
          (PolyKernel.perceptAt (world false) rival 0) 2 =
        PolyKernel.response (rival.resume rival.initial)
          (PolyKernel.perceptAt (world true) rival 0) 2 := by
      refine (polyFreezesWithWindowFrom_iff_recentAgree.mp hFroz) _ _ 2 fun k hle hwin => ?_
      have hk2 : k = 2 := by omega
      subst hk2
      unfold PolyKernel.perceptAt
      rw [hWorldState false rival 2, hWorldState true rival 2]
      rfl
    have hActEq : PolyKernel.actionAt (world false) rival 0 2 =
        PolyKernel.actionAt (world true) rival 0 2 := by
      rw [PolyKernel.actionAt_response, PolyKernel.actionAt_response]
      exact hRespEq
    rw [hF, hT] at hActEq
    exact hBitNe hActEq
  have hOneBitInternalFail : ∀ rival, PolyMemoryWithin rival 1 →
      PolyFreezesWithWindowOnClass task.family rival 2 0 →
      PolyDeterministicFails task rival := by
    intro rival hMem hFroz
    apply Classical.byContradiction
    intro hNoFail
    have hF : PolyKernel.actionAt (world false) rival 0 2 = polyBitAct two false :=
      Classical.byContradiction fun h => hNoFail ⟨false, h⟩
    have hT : PolyKernel.actionAt (world true) rival 0 2 = polyBitAct two true :=
      Classical.byContradiction fun h => hNoFail ⟨true, h⟩
    have hMemNe :
        PolyKernel.memoryAt (world false) rival 0 2 ≠
          PolyKernel.memoryAt (world true) rival 0 2 := by
      intro hEq
      have hActEq : PolyKernel.actionAt (world false) rival 0 2 =
          PolyKernel.actionAt (world true) rival 0 2 := by
        unfold PolyKernel.actionAt PolyKernel.perceptAt
        rw [hEq, hWorldState false rival 2, hWorldState true rival 2]
        rfl
      rw [hF, hT] at hActEq
      exact hBitNe hActEq
    rcases hMem with ⟨⟨enc, hInj⟩⟩
    have hInitIs : rival.initial = PolyKernel.memoryAt (world false) rival 0 2 ∨
        rival.initial = PolyKernel.memoryAt (world true) rival 0 2 := by
      have hNeCode :
          enc (PolyKernel.memoryAt (world false) rival 0 2) ≠
            enc (PolyKernel.memoryAt (world true) rival 0 2) := fun h => hMemNe (hInj h)
      have h0 := (enc rival.initial).isLt
      have h1 := (enc (PolyKernel.memoryAt (world false) rival 0 2)).isLt
      have h2 := (enc (PolyKernel.memoryAt (world true) rival 0 2)).isLt
      by_cases hEqF : (enc rival.initial).val =
          (enc (PolyKernel.memoryAt (world false) rival 0 2)).val
      · exact Or.inl (hInj (Fin.ext hEqF))
      · have hEqT : (enc rival.initial).val =
            (enc (PolyKernel.memoryAt (world true) rival 0 2)).val := by
          have hNeVal : (enc (PolyKernel.memoryAt (world false) rival 0 2)).val ≠
              (enc (PolyKernel.memoryAt (world true) rival 0 2)).val :=
            fun hv => hNeCode (Fin.ext hv)
          omega
        exact Or.inr (hInj (Fin.ext hEqT))
    have hFrozInit : PolyFreezesWithWindowFrom rival rival.initial 0 := by
      rcases hInitIs with hEqF | hEqT
      · rw [hEqF]
        exact hFroz false
      · rw [hEqT]
        exact hFroz true
    obtain ⟨idx, hIdxFail⟩ := hFrozen0Fail rival hFrozInit
    exact hNoFail ⟨idx, hIdxFail⟩
  refine ⟨task, learner, (by decide : 2 < 3), hLearnerMem, fun _ => hLearnerMeets,
    fun rival hFree =>
      hFrozen0Fail rival (hFree.freezesWithWindowOnClass task.family 0 0 false),
    fun rival hReact =>
      hFrozen0Fail rival (hReact.freezesWithWindowOnClass task.family 0 0 false),
    hOneBitInternalFail, hFreezeMeets,
    fun _ _ _ _ _ res => ?_⟩
  obtain ⟨idx, hFail⟩ := res.beatsFreezeAt learner hLearnerMem
  exact hFail (hFreezeMeets idx)

theorem polyParallelProduct_reactive_mix_refuted :
    ∃ (piface : PolyInterface) (family : PolyWorldClass piface)
      (hpSpec : PolyHighProbSpec Bool piface family)
      (erSpec : PolyExpectedRegretSpec Bool piface family)
      (constituents : PolyUncomposedConstituents piface)
      (coinFlip : SeededPolyAgent Bool piface),
      2 ≤ hpSpec.horizon ∧
      erSpec.minHorizon ≤ 2 ∧
      PolyMeetsHighProb hpSpec coinFlip ∧
      PolyMeetsExpectedRegret (erSpec.upTo 2) coinFlip ∧
      PolyHighProbNonDecomposableOver hpSpec constituents ∧
      PolyHighProbNonFactorizedOver hpSpec constituents ∧
      PolyExpectedRegretNonDecomposableOver (erSpec.upTo 2) constituents ∧
      PolyExpectedRegretNonFactorizedOver erSpec 2 constituents ∧
      (∀ (Within : PolyAgent piface → Prop) (cutoff freezeWindow : ℕ)
          (requirePerceiving : Bool) (publicSolvers : PolyPublicSolverClass piface Within)
          (naiveWiring : PolySoundNaiveWiring piface Within constituents),
        ¬ PolyHighProbResult .compositional family hpSpec Within cutoff freezeWindow
          requirePerceiving publicSolvers constituents naiveWiring coinFlip) ∧
      (∀ (Within : PolyAgent piface → Prop) (cutoff freezeWindow : ℕ)
          (requirePerceiving : Bool) (publicSolvers : PolyPublicSolverClass piface Within)
          (naiveWiring : PolySoundNaiveWiring piface Within constituents),
        ¬ PolyExpectedRegretResult .compositional family erSpec Within cutoff 2 freezeWindow
          requirePerceiving publicSolvers constituents naiveWiring coinFlip) := by
  let piface : PolyInterface :=
    { maxActions := ⟨4, by decide⟩
      maxTokens := 1
      maxScalars := 0
      signalCount := 0 }
  let mkPercept : Features.SensorWord → PolyPercept piface := fun tok =>
    { obs := ⟨[tok], le_rfl, #v[], #v[]⟩
      available := ActionMask.all piface.maxActions
      reward := .zero
      signals := #v[] }
  let quiet : PolyPercept piface := mkPercept ⟨0, 0⟩
  let cue : Fin 3 → PolyPercept piface := fun c => mkPercept ⟨0, c.val.toUInt64⟩
  let readCue : PolyPercept piface → Fin 3 := fun p =>
    match p.obs.tokens with
    | w :: _ =>
      if w.value == 1 then ⟨1, by decide⟩
      else if w.value == 2 then ⟨2, by decide⟩
      else ⟨0, by decide⟩
    | [] => ⟨0, by decide⟩
  have hRead : ∀ c : Fin 3, readCue (cue c) = c := fun ⟨cv, hc⟩ => by
    match cv, hc with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  let worldOf : Unit ⊕ Fin 3 → PolyWorld piface := fun idx =>
    { State := Bool × Bool
      step s a :=
        match idx with
        | Sum.inl () => (s.1 || decide (a.val / 2 = 1), s.2 || decide (a.val % 2 = 1))
        | Sum.inr c => (decide (a.val = c.val), decide (a.val = c.val))
      percept _ :=
        match idx with
        | Sum.inl () => quiet
        | Sum.inr c => cue c }
  have hWorldIdxEq : ∀ {a b : Unit ⊕ Fin 3}, worldOf a = worldOf b → a = b := by
    intro a b hw
    cases a with
    | inl u1 =>
      cases u1
      cases b with
      | inl u2 => cases u2; rfl
      | inr c =>
        have hStepFn := eq_of_heq (PolyWorld.mk.inj hw).2.1
        have hStep := congrFun (congrFun hStepFn (false, false)) ⟨3, by decide⟩
        have hNe3 : (3 : ℕ) ≠ c.val := by have := c.isLt; omega
        simp [hNe3] at hStep
    | inr c1 =>
      cases b with
      | inl u2 =>
        cases u2
        have hStepFn := eq_of_heq (PolyWorld.mk.inj hw).2.1
        have hStep := congrFun (congrFun hStepFn (false, false)) ⟨3, by decide⟩
        have hNe3 : (3 : ℕ) ≠ c1.val := by have := c1.isLt; omega
        simp [hNe3] at hStep
      | inr c2 =>
        have hPFn := eq_of_heq (PolyWorld.mk.inj hw).2.2
        have hP := congrFun hPFn (false, false)
        have hC : c1 = c2 := by
          have hR := congrArg readCue hP
          simpa [hRead c1, hRead c2] using hR
        subst hC
        rfl
  let family : PolyWorldClass piface := ⟨Unit ⊕ Fin 3, worldOf, fun _ => (false, false)⟩
  let mkConst : PolyAction piface → PolyAgent piface := fun choice =>
    { Memory := Unit
      initial := ()
      act _ p := (safePolyAct p.available choice, ())
      legal _ p := safePolyAct_legal p.available choice }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Fin 2
      agent j := if j.val = 0 then mkConst ⟨2, by decide⟩ else mkConst ⟨1, by decide⟩ }
  let proj : Fin 2 → PolyAction piface → Bool := fun j a =>
    if j.val = 0 then decide (a.val / 2 = 1) else decide (a.val % 2 = 1)
  let combRaw : (Fin 2 → Bool) → PolyAction piface := fun acts =>
    ⟨(if acts 0 then 2 else 0) + (if acts 1 then 1 else 0),
      by cases acts 0 <;> cases acts 1 <;> decide⟩
  let comb : ActionMask piface.maxActions → (Fin 2 → Bool) → PolyAction piface := fun mask acts =>
    safePolyAct mask (combRaw acts)
  have hCombLeg : ∀ mask acts, PolyAction.Legal mask (comb mask acts) := fun mask acts =>
    safePolyAct_legal mask (combRaw acts)
  let parProd : PolyAgent piface :=
    parallelProductPolyAgentK (fun j : Fin 2 => constituents.agent j)
      (fun _ => Bool) proj comb hCombLeg
  let cueAct : PolyPercept piface → PolyAction piface := fun p =>
    ⟨(readCue p).val, by change (readCue p).val < 4; have := (readCue p).isLt; omega⟩
  let reactR : PolyAgent piface :=
    { Memory := Unit
      initial := ()
      act _ p := (safePolyAct p.available (cueAct p), ())
      legal _ p := safePolyAct_legal p.available (cueAct p) }
  let coinFlip : SeededPolyAgent Bool piface := ⟨fun b => if b then reactR else parProd⟩
  let hpSpec : PolyHighProbSpec Bool piface family :=
    { dist := uniformBoolDist
      horizon := 2
      failBound := (1 : ℚ) / 2
      failBoundPos := half_bounds.1
      failBoundLtOne := half_bounds.2
      Goal := fun _ tr => (tr 1).1 = (true, true)
      withinHorizon := fun _ tr₁ tr₂ hEq h => by rw [← hEq 1 (by decide)]; exact h
      sameWorld := fun first second hw _ _ h => by
        have hIdx := hWorldIdxEq hw
        subst hIdx
        exact h }
  let erSpec : PolyExpectedRegretSpec Bool piface family :=
    { dist := uniformBoolDist
      regret := fun _ _ tr => if (tr 1).1 = (true, true) then 0 else 1
      regretNonneg := fun _ _ tr => by
        by_cases h : (tr 1).1 = (true, true) <;> simp [h]
      minHorizon := 1
      withinHorizon := fun _ h hMin tr₁ tr₂ hEq => by rw [hEq 1 hMin]
      bound := fun _ => (1 : ℚ) / 2
      sameWorld := fun first second hw _ _ _ => by
        have hIdx := hWorldIdxEq hw
        subst hIdx
        rfl }
  have hParWinsA :
      (polyTraceOf (worldOf (Sum.inl ())) parProd (false, false) 1).1 = (true, true) := by
    have hAct0 : proj 0 (safePolyAct (ActionMask.all piface.maxActions) ⟨2, by decide⟩) = true := by
      rw [safePolyAct_all]; dsimp only [proj]; decide
    have hAct1 : proj 1 (safePolyAct (ActionMask.all piface.maxActions) ⟨1, by decide⟩) = true := by
      rw [safePolyAct_all]; dsimp only [proj]; decide
    change (worldOf (Sum.inl ())).step (false, false)
        (safePolyAct (ActionMask.all piface.maxActions)
          (combRaw (fun j : Fin 2 =>
            proj j ((constituents.agent j).act (constituents.agent j).initial quiet).1))) =
      (true, true)
    rw [safePolyAct_all]
    have hFun : (fun j : Fin 2 =>
        proj j ((constituents.agent j).act (constituents.agent j).initial quiet).1) =
        fun _ => true := funext fun ⟨jv, hj⟩ => by
      match jv, hj with
      | 0, _ => exact hAct0
      | 1, _ => exact hAct1
    rw [hFun]
    dsimp only [worldOf, combRaw]
    decide
  have hReactWinsB : ∀ c : Fin 3,
      (polyTraceOf (worldOf (Sum.inr c)) reactR (false, false) 1).1 = (true, true) := by
    intro c
    change (decide ((safePolyAct (ActionMask.all piface.maxActions) (cueAct (cue c))).val = c.val),
        decide ((safePolyAct (ActionMask.all piface.maxActions) (cueAct (cue c))).val = c.val)) =
      (true, true)
    rw [safePolyAct_all]
    change (decide ((readCue (cue c)).val = c.val), decide ((readCue (cue c)).val = c.val)) =
      (true, true)
    rw [hRead c]
    exact Prod.ext (decide_eq_true rfl) (decide_eq_true rfl)
  have hHalfZeroLe : ∀ x : ℚ, x ≤ 1 → ((1 : ℚ) / 2) * 0 + ((1 : ℚ) / 2) * x ≤ (1 : ℚ) / 2 := by
    intro x hx
    rw [mul_zero, zero_add]
    exact (mul_le_mul_of_nonneg_left hx (le_of_lt half_bounds.1)).trans_eq (mul_one _)
  have hHalfLeZero : ∀ x : ℚ, x ≤ 1 → ((1 : ℚ) / 2) * x + ((1 : ℚ) / 2) * 0 ≤ (1 : ℚ) / 2 := by
    intro x hx
    rw [mul_zero, add_zero]
    exact (mul_le_mul_of_nonneg_left hx (le_of_lt half_bounds.1)).trans_eq (mul_one _)
  have hMeetsHp : PolyMeetsHighProb hpSpec coinFlip := by
    intro idx
    cases idx with
    | inl u =>
      cases u
      change uniformBoolDist.failProb (fun b =>
        ¬ (polyTraceOf (worldOf (Sum.inl ())) (coinFlip.agent b) (false, false) 1).1 =
          (true, true)) ≤ (1 : ℚ) / 2
      rw [uniformBoolDist.failProb_eq_expect_indicator, uniformBoolDist_expect]
      simp only [coinFlip, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (not_not.mpr hParWinsA)]
      refine hHalfZeroLe _ ?_
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    | inr c =>
      change uniformBoolDist.failProb (fun b =>
        ¬ (polyTraceOf (worldOf (Sum.inr c)) (coinFlip.agent b) (false, false) 1).1 =
          (true, true)) ≤ (1 : ℚ) / 2
      rw [uniformBoolDist.failProb_eq_expect_indicator, uniformBoolDist_expect]
      simp only [coinFlip, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (not_not.mpr (hReactWinsB c))]
      refine hHalfLeZero _ ?_
      split_ifs
      · exact zero_le_one
      · exact le_rfl
  have hMeetsEr : PolyMeetsExpectedRegret (erSpec.upTo 2) coinFlip := by
    rw [polyMeetsExpectedRegret_upTo_iff]
    intro idx h _ _
    change uniformBoolDist.expect (fun b =>
      if (polyTraceOf (worldOf idx) (coinFlip.agent b) (false, false) 1).1 = (true, true)
      then (0 : ℚ) else 1) ≤ (1 : ℚ) / 2
    rw [uniformBoolDist_expect]
    cases idx with
    | inl u =>
      cases u
      simp only [coinFlip, Bool.false_eq_true, ↓reduceIte, hParWinsA]
      refine hHalfZeroLe _ ?_
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    | inr c =>
      simp only [coinFlip, Bool.false_eq_true, ↓reduceIte, hReactWinsB c]
      refine hHalfLeZero _ ?_
      split_ifs
      · exact zero_le_one
      · exact le_rfl
  have hConstFailsA : ∀ c : constituents.ConstituentId,
      (polyTraceOf (worldOf (Sum.inl ())) (constituents.agent c) (false, false) 1).1 ≠
        (true, true) := fun ⟨cv, hc⟩ h => by
    match cv, hc with
    | 0, _ =>
      have h2 : (worldOf (Sum.inl ())).step (false, false)
          (safePolyAct (ActionMask.all piface.maxActions) ⟨2, by decide⟩) = (true, true) := h
      rw [safePolyAct_all] at h2
      dsimp only [worldOf] at h2
      exact absurd (congrArg Prod.snd h2) (by decide)
    | 1, _ =>
      have h1 : (worldOf (Sum.inl ())).step (false, false)
          (safePolyAct (ActionMask.all piface.maxActions) ⟨1, by decide⟩) = (true, true) := h
      rw [safePolyAct_all] at h1
      dsimp only [worldOf] at h1
      exact absurd (congrArg Prod.fst h1) (by decide)
  have hConstCueIndep : ∀ (c : constituents.ConstituentId) (m : (constituents.agent c).Memory)
      (c1 c2 : Fin 3),
      ((constituents.agent c).act m (cue c1)).1 = ((constituents.agent c).act m (cue c2)).1 := by
    intro ⟨cv, hc⟩
    match cv, hc with
    | 0, _ => intro _ _ _; rfl
    | 1, _ => intro _ _ _; rfl
  have hParCueIndep : ∀ {RivalSeed : Type} {rivalDist : SeedDist RivalSeed}
      {k : ℕ} {member : Fin k → SeededPolyAgent RivalSeed piface}
      (hMix : ∀ j, IsPolyConstituentMixture constituents rivalDist (member j))
      {ActChan : Fin k → Type} {actProj : (j : Fin k) → PolyAction piface → ActChan j}
      {combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface}
      {combineLegal : ∀ mask acts, PolyAction.Legal mask (combine mask acts)}
      (s : RivalSeed) (hs : s ∈ rivalDist.support) (c1 c2 : Fin 3),
      let prod := parallelProductPolyAgentK (fun j => (member j).agent s) ActChan actProj combine
        combineLegal
      (prod.act prod.initial (cue c1)).1 = (prod.act prod.initial (cue c2)).1 := by
    intro RivalSeed rivalDist k member hMix ActChan actProj combine combineLegal s hs c1 c2
    change combine (ActionMask.all piface.maxActions)
        (fun j => actProj j (((member j).agent s).act ((member j).agent s).initial (cue c1)).1) =
      combine (ActionMask.all piface.maxActions)
        (fun j => actProj j (((member j).agent s).act ((member j).agent s).initial (cue c2)).1)
    congr 1
    funext j
    obtain ⟨c, hEq⟩ := hMix j s hs
    have hActEq :
        (((member j).agent s).act ((member j).agent s).initial (cue c1)).1 =
        (((member j).agent s).act ((member j).agent s).initial (cue c2)).1 := by
      rw [hEq]
      exact hConstCueIndep c _ c1 c2
    exact congrArg (actProj j) hActEq
  have hIndepSumGe2 : ∀ (ag : PolyAgent piface),
      (∀ c1 c2 : Fin 3, (ag.act ag.initial (cue c1)).1 = (ag.act ag.initial (cue c2)).1) →
      (2 : ℚ) ≤
        (if (polyTraceOf (worldOf (Sum.inr ⟨0, by decide⟩)) ag (false, false) 1).1 = (true, true)
          then (0 : ℚ) else 1) +
        (if (polyTraceOf (worldOf (Sum.inr ⟨1, by decide⟩)) ag (false, false) 1).1 = (true, true)
          then (0 : ℚ) else 1) +
        (if (polyTraceOf (worldOf (Sum.inr ⟨2, by decide⟩)) ag (false, false) 1).1 = (true, true)
          then (0 : ℚ) else 1) := by
    intro ag hIndep
    let a0 : PolyAction piface := (ag.act ag.initial (cue ⟨0, by decide⟩)).1
    have hAt : ∀ c : Fin 3,
        (if (polyTraceOf (worldOf (Sum.inr c)) ag (false, false) 1).1 = (true, true)
          then (0 : ℚ) else 1) =
        if decide (a0.val = c.val) then (0 : ℚ) else 1 := fun c => by
      have hSame : (ag.act ag.initial (cue c)).1 = a0 := hIndep c ⟨0, by decide⟩
      change (if (decide ((ag.act ag.initial (cue c)).1.val = c.val),
            decide ((ag.act ag.initial (cue c)).1.val = c.val)) = (true, true)
          then (0 : ℚ) else 1) = _
      rw [hSame]
      cases decide (a0.val = c.val) <;> rfl
    rw [hAt ⟨0, by decide⟩, hAt ⟨1, by decide⟩, hAt ⟨2, by decide⟩]
    exact fin3_miss_sum_ge_two a0.val
  have hNonDecompHp : PolyHighProbNonDecomposableOver hpSpec constituents := by
    intro hDecomp
    obtain ⟨_, rivalDist, cover, hMix, hLe⟩ := hDecomp (Sum.inl ())
    have hMono : rivalDist.failProb (fun _ => True) ≤
        rivalDist.failProb (fun s =>
          ¬ (polyTraceOf (worldOf (Sum.inl ())) (cover.agent s) (false, false) 1).1 =
            (true, true)) := by
      refine rivalDist.failProb_mono fun s hs _ => ?_
      obtain ⟨c, hEq⟩ := hMix s hs
      rw [hEq]
      exact hConstFailsA c
    exact not_lt_of_ge (rivalDist.failProb_univ.symm.trans_le (hMono.trans hLe)) half_bounds.2
  have hNonDecompEr : PolyExpectedRegretNonDecomposableOver (erSpec.upTo 2) constituents := by
    intro hDecomp
    obtain ⟨_, rivalDist, cover, hMix, hLe⟩ := hDecomp (Sum.inl ())
    have hAt1 := hLe 1 le_rfl
    have hAt1' : rivalDist.expect (fun s => (erSpec.upTo 2).regret (Sum.inl ()) 1
          (polyTraceOf (worldOf (Sum.inl ())) (cover.agent s) (false, false))) ≤ (1 : ℚ) / 2 := by
      simpa [erSpec, PolyExpectedRegretSpec.upTo] using hAt1
    have hMono : rivalDist.expect (fun _ => (1 : ℚ)) ≤
        rivalDist.expect (fun s => (erSpec.upTo 2).regret (Sum.inl ()) 1
          (polyTraceOf (worldOf (Sum.inl ())) (cover.agent s) (false, false))) := by
      refine rivalDist.expect_mono fun s hs => ?_
      obtain ⟨c, hEq⟩ := hMix s hs
      have hFail := hConstFailsA c
      rw [hEq]
      simp [erSpec, PolyExpectedRegretSpec.upTo, hFail]
    exact not_lt_of_ge ((rivalDist.expect_const 1).symm.trans_le (hMono.trans hAt1')) half_bounds.2
  have hNonFactHp : PolyHighProbNonFactorizedOver hpSpec constituents := by
    intro RivalSeed rivalDist ⟨split⟩
    let c0 : Fin 3 := ⟨0, by decide⟩
    let c1 : Fin 3 := ⟨1, by decide⟩
    let c2 : Fin 3 := ⟨2, by decide⟩
    have hMet := split.parallelProduct_meets
    have h0 := hMet (Sum.inr c0)
    have h1 := hMet (Sum.inr c1)
    have h2 := hMet (Sum.inr c2)
    dsimp only [PolyHighProbSpec.withDist, hpSpec, family] at h0 h1 h2
    rw [rivalDist.failProb_eq_expect_indicator] at h0 h1 h2
    have hIndEq : ∀ (P : Prop),
        (letI := Classical.propDecidable; if ¬ P then (1 : ℚ) else 0) =
        (letI := Classical.propDecidable; if P then (0 : ℚ) else 1) := fun P => by
      by_cases h : P <;> simp [h]
    have hSumGe : (2 : ℚ) ≤
        rivalDist.expect (fun s => letI := Classical.propDecidable
          if ¬ (polyTraceOf (worldOf (Sum.inr c0)) (split.parallelProduct.agent s)
            (false, false) 1).1 = (true, true) then (1 : ℚ) else 0) +
        rivalDist.expect (fun s => letI := Classical.propDecidable
          if ¬ (polyTraceOf (worldOf (Sum.inr c1)) (split.parallelProduct.agent s)
            (false, false) 1).1 = (true, true) then (1 : ℚ) else 0) +
        rivalDist.expect (fun s => letI := Classical.propDecidable
          if ¬ (polyTraceOf (worldOf (Sum.inr c2)) (split.parallelProduct.agent s)
            (false, false) 1).1 = (true, true) then (1 : ℚ) else 0) := by
      rw [← rivalDist.expect_add, ← rivalDist.expect_add, ← rivalDist.expect_const (2 : ℚ)]
      refine rivalDist.expect_mono fun s hs => ?_
      simp only [hIndEq]
      have hEqDec : ∀ c : Fin 3,
          (letI := Classical.propDecidable
           if (polyTraceOf (worldOf (Sum.inr c)) (split.parallelProduct.agent s)
              (false, false) 1).1 = (true, true) then (0 : ℚ) else 1) =
          if (polyTraceOf (worldOf (Sum.inr c)) (split.parallelProduct.agent s)
              (false, false) 1).1 = (true, true) then (0 : ℚ) else 1 := fun c => by
        by_cases h : (polyTraceOf (worldOf (Sum.inr c)) (split.parallelProduct.agent s)
            (false, false) 1).1 = (true, true) <;> simp [h]
      rw [hEqDec c0, hEqDec c1, hEqDec c2]
      exact hIndepSumGe2 (split.parallelProduct.agent s)
        (hParCueIndep (combineLegal := split.combineLegal) split.memberMix s hs)
    exact three_le_half_sum_impossible hSumGe h0 h1 h2
  have hNonFactEr : PolyExpectedRegretNonFactorizedOver erSpec 2 constituents := by
    intro RivalSeed rivalDist ⟨split⟩
    let c0 : Fin 3 := ⟨0, by decide⟩
    let c1 : Fin 3 := ⟨1, by decide⟩
    let c2 : Fin 3 := ⟨2, by decide⟩
    have hMet := split.parallelProduct_meets
    rw [polyMeetsExpectedRegret_upTo_iff] at hMet
    have h0 := hMet (Sum.inr c0) 1 le_rfl (by decide)
    have h1 := hMet (Sum.inr c1) 1 le_rfl (by decide)
    have h2 := hMet (Sum.inr c2) 1 le_rfl (by decide)
    dsimp only [PolyExpectedRegretSpec.withDist, PolyExpectedRegretSpec.upTo,
      erSpec, family] at h0 h1 h2
    have hSumGe : (2 : ℚ) ≤
        rivalDist.expect (fun s =>
          if (polyTraceOf (worldOf (Sum.inr c0)) (split.parallelProduct.agent s)
            (false, false) 1).1 = (true, true) then (0 : ℚ) else 1) +
        rivalDist.expect (fun s =>
          if (polyTraceOf (worldOf (Sum.inr c1)) (split.parallelProduct.agent s)
            (false, false) 1).1 = (true, true) then (0 : ℚ) else 1) +
        rivalDist.expect (fun s =>
          if (polyTraceOf (worldOf (Sum.inr c2)) (split.parallelProduct.agent s)
            (false, false) 1).1 = (true, true) then (0 : ℚ) else 1) := by
      rw [← rivalDist.expect_add, ← rivalDist.expect_add, ← rivalDist.expect_const (2 : ℚ)]
      exact rivalDist.expect_mono fun s hs =>
        hIndepSumGe2 (split.parallelProduct.agent s)
          (hParCueIndep (combineLegal := split.combineLegal) split.memberMix s hs)
    exact three_le_half_sum_impossible hSumGe h0 h1 h2
  have hCoinTraceEq : ∀ (Within : PolyAgent piface → Prop) (cutoff freezeWindow : ℕ)
      (requirePerceiving : Bool) (publicSolvers : PolyPublicSolverClass piface Within)
      (naiveWiring : PolySoundNaiveWiring piface Within constituents),
      ∀ b ∈ uniformBoolDist.support, ∃ r : PolyAgent piface,
        IsPolyActiveRival .compositional family Within cutoff freezeWindow requirePerceiving
          publicSolvers constituents naiveWiring r ∧
        ∀ idx, polyTraceOf (family.world idx) r (family.start idx) =
          polyTraceOf (family.world idx) (coinFlip.agent b) (family.start idx) := by
    intro Within cutoff freezeWindow requirePerceiving publicSolvers naiveWiring b _
    cases b
    · have hProd : IsPolyConstituentParallelProduct constituents (coinFlip.agent false) :=
        ⟨2, id, fun _ => Bool, proj, comb, hCombLeg, rfl⟩
      obtain ⟨router, hRouter, hTr⟩ := hProd.exists_traceEq_uncoupledRouter
      exact ⟨router,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hRouter⟩)))))),
        fun idx => hTr (family.world idx) (family.start idx)⟩
    · exact ⟨coinFlip.agent true,
        Or.inr (Or.inl ⟨fun p => safePolyAct p.available (cueAct p), fun _ _ => rfl⟩),
        fun _ => rfl⟩
  exact ⟨piface, family, hpSpec, erSpec, constituents, coinFlip, le_rfl, (by decide : 1 ≤ 2),
    hMeetsHp, hMeetsEr,
    hNonDecompHp, hNonFactHp, hNonDecompEr, hNonFactEr,
    fun Within cutoff freezeWindow requirePerceiving publicSolvers naiveWiring res =>
      res.beatsUnionRivalMixture_traceEq Bool uniformBoolDist coinFlip
        (hCoinTraceEq Within cutoff freezeWindow requirePerceiving publicSolvers naiveWiring)
        res.candidateMeets,
    fun Within cutoff freezeWindow requirePerceiving publicSolvers naiveWiring res =>
      res.beatsUnionRivalMixture_traceEq Bool uniformBoolDist coinFlip
        (hCoinTraceEq Within cutoff freezeWindow requirePerceiving publicSolvers naiveWiring)
        (res.candidateMeets.upTo 2)⟩

private def polyPairToggleWiring {piface : PolyInterface} (a1 a2 : PolyAgent piface) :
    PolyAgent piface where
  Memory := Bool × a1.Memory × a2.Memory
  initial := (false, a1.initial, a2.initial)
  act state percept :=
    let r1 := a1.act state.2.1 percept
    let r2 := a2.act state.2.2 percept
    (if state.1 then r2.1 else r1.1, (!state.1, r1.2, r2.2))
  legal state percept := by
    dsimp only
    cases state.1
    · exact a1.legal state.2.1 percept
    · exact a2.legal state.2.2 percept

private def polyOneShotFlipAgent {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) : PolyAgent piface where
  Memory := Bool
  initial := false
  act seen percept := (safePolyAct percept.available (polyBitAct two (!seen)), true)
  legal seen percept := safePolyAct_legal percept.available (polyBitAct two (!seen))

private theorem polyPairToggleWiring_driven {piface : PolyInterface} (a1 a2 : PolyAgent piface)
    (ps : ℕ → PolyPercept piface) : ∀ t : ℕ,
    PolyKernel.driven (polyPairToggleWiring a1 a2) ps t =
      (decide (t % 2 = 1), PolyKernel.driven a1 ps t, PolyKernel.driven a2 ps t)
  | 0 => rfl
  | t + 1 => by
    have ih := polyPairToggleWiring_driven a1 a2 ps t
    change
      ((polyPairToggleWiring a1 a2).act (PolyKernel.driven (polyPairToggleWiring a1 a2) ps t)
        (ps t)).2 = _
    rw [ih]
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    change (!decide (t % 2 = 1)) = decide ((t + 1) % 2 = 1)
    by_cases h : t % 2 = 1
    · have h' : (t + 1) % 2 ≠ 1 := by omega
      simp [h, h']
    · have h' : (t + 1) % 2 = 1 := by omega
      simp [h, h']

private theorem polyPairToggleWiring_response_congr {piface : PolyInterface}
    {a1 a2 b1 b2 : PolyAgent piface}
    (h1 : PolyAgentsResponseEquiv a1 b1) (h2 : PolyAgentsResponseEquiv a2 b2) :
    PolyAgentsResponseEquiv (polyPairToggleWiring a1 a2) (polyPairToggleWiring b1 b2) := by
  intro ps t
  change
    ((polyPairToggleWiring a1 a2).act (PolyKernel.driven (polyPairToggleWiring a1 a2) ps t)
      (ps t)).1 =
    ((polyPairToggleWiring b1 b2).act (PolyKernel.driven (polyPairToggleWiring b1 b2) ps t)
      (ps t)).1
  rw [polyPairToggleWiring_driven a1 a2 ps t, polyPairToggleWiring_driven b1 b2 ps t]
  dsimp only [polyPairToggleWiring]
  cases decide (t % 2 = 1)
  · exact h1 ps t
  · exact h2 ps t

theorem polyNaiveWiring_bypasses_refuted {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions) :
    ∃ (constituents : PolyUncomposedConstituents piface)
      (goodWiring constWiring ignoreSecondWiring snifferWiring :
        PolySoundNaiveWiring piface (fun a => PolyMemoryWithin a 2) constituents)
      (dupConstituents : PolyUncomposedConstituents piface)
      (dupWiring : PolySoundNaiveWiring piface (fun a => PolyMemoryWithin a 2) dupConstituents),
      PolyNaiveWiringCoversDistinct (polyTwoPhaseClass quiet hit) 6 goodWiring ∧
      ¬ PolyNaiveWiringCoversDistinct (polyTwoPhaseClass quiet hit) 6 constWiring ∧
      ¬ PolyNaiveWiringCoversDistinct (polyTwoPhaseClass quiet hit) 6 ignoreSecondWiring ∧
      ¬ PolyNaiveWiringCoversDistinct (polyTwoPhaseClass quiet hit) 6 snifferWiring ∧
      ¬ PolyNaiveWiringCoversDistinct (polyTwoPhaseClass quiet hit) 6 dupWiring ∧
      (∀ (publicSolvers : PolyPublicSolverClass piface (fun a => PolyMemoryWithin a 2))
          (candidate : SeededPolyAgent Unit piface),
        ¬ PolyResult .compositional (polyTwoPhaseTaskF2 quiet hit)
          (fun a => PolyMemoryWithin a 2) 2 0 false
          publicSolvers constituents constWiring candidate) ∧
      (∀ (publicSolvers : PolyPublicSolverClass piface (fun a => PolyMemoryWithin a 2))
          (candidate : SeededPolyAgent Unit piface),
        ¬ PolyResult .compositional (polyTwoPhaseTaskF2 quiet hit)
          (fun a => PolyMemoryWithin a 2) 2 0 false
          publicSolvers constituents ignoreSecondWiring candidate) ∧
      (∀ (publicSolvers : PolyPublicSolverClass piface (fun a => PolyMemoryWithin a 2))
          (candidate : SeededPolyAgent Unit piface),
        ¬ PolyResult .compositional (polyTwoPhaseTaskF2 quiet hit)
          (fun a => PolyMemoryWithin a 2) 2 0 false
          publicSolvers constituents snifferWiring candidate) ∧
      (∀ (publicSolvers : PolyPublicSolverClass piface (fun a => PolyMemoryWithin a 2))
          (candidate : SeededPolyAgent Unit piface),
        ¬ PolyResult .compositional (polyTwoPhaseTaskF2 quiet hit)
          (fun a => PolyMemoryWithin a 2) 2 0 false
          publicSolvers dupConstituents dupWiring candidate) := by
  let solver0 : PolyAgent piface := polyConstBitAgentF2 two false
  let solver1 : PolyAgent piface := polyConstBitAgentF2 two true
  have hSolver0Mem : PolyMemoryWithin solver0 2 :=
    ⟨⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩⟩
  have hSolver1Mem : PolyMemoryWithin solver1 2 :=
    ⟨⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩⟩
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Bool
      agent b := if b then polyOneShotFlipAgent two else solver0 }
  let goodWiring : PolySoundNaiveWiring piface (fun a => PolyMemoryWithin a 2) constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => [false, true]
      wire := fun _ f =>
        polyPairToggleWiring (f false (List.Mem.head _))
          (f true (List.Mem.tail _ (List.Mem.head _)))
      within := fun _ _ => by
        refine ⟨⟨fun (m : Bool × Unit × Bool) =>
            ⟨(if m.1 then 2 else 0) + (if m.2.2 then 1 else 0), by
              cases m.1 <;> cases m.2.2 <;> decide⟩, ?_⟩⟩
        rintro ⟨b1, ⟨⟩, c1⟩ ⟨b2, ⟨⟩, c2⟩ hEq
        have hVal := congrArg Fin.val hEq
        cases b1 <;> cases c1 <;> cases b2 <;> cases c2 <;> first | rfl | simp at hVal }
  let constWiring : PolySoundNaiveWiring piface (fun a => PolyMemoryWithin a 2) constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => [false, true]
      wire := fun _ _ => solver0
      within := fun _ _ => hSolver0Mem }
  let ignoreSecondWiring :
      PolySoundNaiveWiring piface (fun a => PolyMemoryWithin a 2) constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => [false, true]
      wire := fun _ f => f false (List.Mem.head _)
      within := fun _ _ => hSolver0Mem }
  let snifferWiring : PolySoundNaiveWiring piface (fun a => PolyMemoryWithin a 2) constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => [false, true]
      wire := fun _ f =>
        letI := Classical.propDecidable
        if f false (List.Mem.head _) = constituents.agent false ∧
           f true (List.Mem.tail _ (List.Mem.head _)) = constituents.agent true
        then solver0 else solver1
      within := fun _ _ => by
        let := Classical.propDecidable
        change PolyMemoryWithin
          (if constituents.agent false = constituents.agent false ∧
              constituents.agent true = constituents.agent true
           then solver0 else solver1) 2
        simp [hSolver0Mem] }
  let dupConstituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Bool
      agent := fun _ => solver0 }
  let dupWiring : PolySoundNaiveWiring piface (fun a => PolyMemoryWithin a 2) dupConstituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => [false, true]
      wire := fun _ f =>
        polyPairToggleWiring (f false (List.Mem.head _))
          (f true (List.Mem.tail _ (List.Mem.head _)))
      within := fun _ _ => by
        refine ⟨⟨fun (m : Bool × Unit × Unit) => ⟨if m.1 then 1 else 0, by cases m.1 <;> decide⟩,
          ?_⟩⟩
        rintro ⟨b1, ⟨⟩, ⟨⟩⟩ ⟨b2, ⟨⟩, ⟨⟩⟩ hEq
        have hVal := congrArg Fin.val hEq
        cases b1 <;> cases b2 <;> first | rfl | simp at hVal }
  have hGoodCov : PolyNaiveWiringCoversDistinct (polyTwoPhaseClass quiet hit) 6 goodWiring := by
    refine ⟨(), trivial,
      fun f g hEq => polyPairToggleWiring_response_congr (hEq false (List.Mem.head _))
        (hEq true (List.Mem.tail _ (List.Mem.head _))),
      false, List.Mem.head _, true, List.Mem.tail _ (List.Mem.head _),
      Bool.noConfusion, ⟨true, 0, Nat.zero_le 6, Or.inr ?_⟩, ?_, ?_⟩
    · intro hEq
      change safePolyAct quiet.available (polyBitAct two false) =
        safePolyAct quiet.available (polyBitAct two true) at hEq
      rw [quietAll, safePolyAct_all, safePolyAct_all] at hEq
      exact Nat.zero_ne_one (congrArg Fin.val hEq)
    · refine ⟨solver1, hSolver1Mem, true, 0, Nat.zero_le 6, Or.inr ?_⟩
      intro hEq
      have hSubF :
          polySubstConstituent (constituents := constituents) [false, true] false solver1
            false (List.Mem.head _) = solver1 :=
        polySubstConstituent_self (constituents := constituents) [false, true] false solver1
          (List.Mem.head _)
      have hSubT :
          polySubstConstituent (constituents := constituents) [false, true] false solver1
            true (List.Mem.tail _ (List.Mem.head _)) = constituents.agent true :=
        polySubstConstituent_ne (constituents := constituents) [false, true] Bool.noConfusion
          solver1 (List.Mem.tail _ (List.Mem.head _))
      change PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true)
          (polyPairToggleWiring (constituents.agent false) (constituents.agent true))
          (0, false) 0 =
        PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true)
          (polyPairToggleWiring
            (polySubstConstituent (constituents := constituents) [false, true] false solver1
              false (List.Mem.head _))
            (polySubstConstituent (constituents := constituents) [false, true] false solver1
              true (List.Mem.tail _ (List.Mem.head _))))
          (0, false) 0 at hEq
      rw [hSubF, hSubT] at hEq
      change safePolyAct quiet.available (polyBitAct two false) =
        safePolyAct quiet.available (polyBitAct two true) at hEq
      rw [quietAll, safePolyAct_all, safePolyAct_all] at hEq
      exact Nat.zero_ne_one (congrArg Fin.val hEq)
    · refine ⟨solver1, hSolver1Mem, true, 1, by decide, Or.inr ?_⟩
      intro hEq
      have hSubF :
          polySubstConstituent (constituents := constituents) [false, true] true solver1
            false (List.Mem.head _) = constituents.agent false :=
        polySubstConstituent_ne (constituents := constituents) [false, true] Bool.noConfusion
          solver1 (List.Mem.head _)
      have hSubT :
          polySubstConstituent (constituents := constituents) [false, true] true solver1
            true (List.Mem.tail _ (List.Mem.head _)) = solver1 :=
        polySubstConstituent_self (constituents := constituents) [false, true] true solver1
          (List.Mem.tail _ (List.Mem.head _))
      change PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true)
          (polyPairToggleWiring (constituents.agent false) (constituents.agent true))
          (0, false) 1 =
        PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true)
          (polyPairToggleWiring
            (polySubstConstituent (constituents := constituents) [false, true] true solver1
              false (List.Mem.head _))
            (polySubstConstituent (constituents := constituents) [false, true] true solver1
              true (List.Mem.tail _ (List.Mem.head _))))
          (0, false) 1 at hEq
      rw [hSubF, hSubT] at hEq
      change safePolyAct quiet.available (polyBitAct two false) =
        safePolyAct quiet.available (polyBitAct two true) at hEq
      rw [quietAll, safePolyAct_all, safePolyAct_all] at hEq
      exact Nat.zero_ne_one (congrArg Fin.val hEq)
  have hNoConst :
      ¬ PolyNaiveWiringCoversDistinct (polyTwoPhaseClass quiet hit) 6 constWiring := by
    rintro ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, hNe | hNe⟩, _⟩ <;> exact hNe rfl
  have hNoIgnore :
      ¬ PolyNaiveWiringCoversDistinct (polyTwoPhaseClass quiet hit) 6 ignoreSecondWiring := by
    rintro ⟨_, _, _, c₁, hc₁, c₂, hc₂, hNe, _, hDep1, hDep2⟩
    have hFT : ∀ b : Bool, b = false ∨ b = true := fun b => by cases b <;> simp
    rcases hFT c₁ with rfl | rfl
    · have hc2t : c₂ = true := by cases c₂ <;> [exact False.elim (hNe rfl); rfl]
      subst hc2t
      rcases hDep2 with ⟨alt, _, idx, t, _, hDiff⟩
      have hEqAgent :
          ignoreSecondWiring.wire ()
              (polySubstConstituent (constituents := constituents) [false, true] true alt) =
            ignoreSecondWiring.wired () :=
        polySubstConstituent_ne (constituents := constituents) [false, true]
          Bool.noConfusion alt (List.Mem.head _)
      rw [hEqAgent] at hDiff
      rcases hDiff with hNe' | hNe' <;> exact hNe' rfl
    · have hc2f : c₂ = false := by cases c₂ <;> [rfl; exact False.elim (hNe rfl)]
      subst hc2f
      rcases hDep1 with ⟨alt, _, idx, t, _, hDiff⟩
      have hEqAgent :
          ignoreSecondWiring.wire ()
              (polySubstConstituent (constituents := constituents) [false, true] true alt) =
            ignoreSecondWiring.wired () :=
        polySubstConstituent_ne (constituents := constituents) [false, true]
          Bool.noConfusion alt (List.Mem.head _)
      rw [hEqAgent] at hDiff
      rcases hDiff with hNe' | hNe' <;> exact hNe' rfl
  have hNoSniffer :
      ¬ PolyNaiveWiringCoversDistinct (polyTwoPhaseClass quiet hit) 6 snifferWiring := by
    rintro ⟨_, _, hExt, _⟩
    let solver0Dup : PolyAgent piface :=
      { Memory := Bool
        initial := false
        act _ p := (safePolyAct p.available (polyBitAct two false), false)
        legal _ p := safePolyAct_legal p.available (polyBitAct two false) }
    have hDupNe : solver0Dup ≠ constituents.agent false := fun hEq =>
      bool_ne_unit (congrArg PolyAgent.Memory hEq)
    have hRespEq := hExt (fun c _ => constituents.agent c)
      (polySubstConstituent (constituents := constituents) [false, true] false solver0Dup)
      (fun c hc => by
        cases c
        · rw [polySubstConstituent_self (constituents := constituents)]
          intro _ _
          rfl
        · rw [polySubstConstituent_ne (constituents := constituents) [false, true] Bool.noConfusion]
          intro _ _
          rfl)
      (fun _ => quiet) 0
    have hW1 : snifferWiring.wire () (fun c _ => constituents.agent c) = solver0 := by
      let := Classical.propDecidable
      change (if constituents.agent false = constituents.agent false ∧
          constituents.agent true = constituents.agent true
        then solver0 else solver1) = solver0
      simp
    have hW2 : snifferWiring.wire ()
        (polySubstConstituent (constituents := constituents) [false, true] false solver0Dup) =
        solver1 := by
      let := Classical.propDecidable
      change (if polySubstConstituent (constituents := constituents) [false, true] false
            solver0Dup false (List.Mem.head _) = constituents.agent false ∧
          polySubstConstituent (constituents := constituents) [false, true] false
            solver0Dup true (List.Mem.tail _ (List.Mem.head _)) = constituents.agent true
        then solver0 else solver1) = solver1
      rw [polySubstConstituent_self (constituents := constituents)]
      simp [hDupNe]
    rw [hW1, hW2] at hRespEq
    have hVal := congrArg Fin.val hRespEq
    simp only [solver0, solver1, PolyKernel.response, PolyKernel.driven, polyConstBitAgentF2,
      quietAll, safePolyAct_all, polyBitAct] at hVal
    exact Nat.zero_ne_one hVal
  have hNoDup : ¬ PolyNaiveWiringCoversDistinct (polyTwoPhaseClass quiet hit) 6 dupWiring := by
    rintro ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, hNe | hNe⟩, _, _⟩ <;> exact hNe rfl
  exact ⟨constituents, goodWiring, constWiring, ignoreSecondWiring, snifferWiring,
    dupConstituents, dupWiring,
    hGoodCov, hNoConst, hNoIgnore, hNoSniffer, hNoDup,
    fun _ _ res => hNoConst (res.naiveWiringCovers rfl),
    fun _ _ res => hNoIgnore (res.naiveWiringCovers rfl),
    fun _ _ res => hNoSniffer (res.naiveWiringCovers rfl),
    fun _ _ res => hNoDup (res.naiveWiringCovers rfl)⟩

private theorem polyNatStepWorld_parallelProduct_loop {piface : PolyInterface} {k : ℕ}
    (percept : ℕ → PolyPercept piface)
    (agents : (j : Fin k) → PolyAgent piface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → PolyAction piface → ActChan j)
    (combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface)
    (combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
      PolyAction.Legal mask (combine mask acts)) : ∀ t : ℕ,
    PolyKernel.loop { State := ℕ, step := fun n _ => n + 1, percept := percept }
      (parallelProductPolyAgentK agents ActChan actProj combine combineLegal) 0 t =
      (t, fun j => PolyKernel.memoryAt
        { State := ℕ, step := fun n _ => n + 1, percept := percept } (agents j) 0 t)
  | 0 => rfl
  | t + 1 => by
    have ih := polyNatStepWorld_parallelProduct_loop percept agents ActChan actProj combine
      combineLegal t
    have hAgentState : ∀ (a : PolyAgent piface) (n : ℕ),
        PolyKernel.stateAt { State := ℕ, step := fun m _ => m + 1, percept := percept }
          a 0 n = n := by
      intro a n
      induction n with
      | zero => rfl
      | succ n ihn =>
        change (PolyKernel.stateAt { State := ℕ, step := fun m _ => m + 1, percept := percept }
          a 0 n) + 1 = n + 1
        rw [ihn]
    change PolyKernel.interact { State := ℕ, step := fun n _ => n + 1, percept := percept }
        (parallelProductPolyAgentK agents ActChan actProj combine combineLegal)
        (PolyKernel.loop { State := ℕ, step := fun n _ => n + 1, percept := percept }
          (parallelProductPolyAgentK agents ActChan actProj combine combineLegal) 0 t) = _
    rw [ih]
    refine Prod.ext rfl (funext fun j => ?_)
    change ((agents j).act
        (PolyKernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := percept }
          (agents j) 0 t)
        (percept t)).2 =
      ((agents j).act
        (PolyKernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := percept }
          (agents j) 0 t)
        (percept (PolyKernel.stateAt { State := ℕ, step := fun n _ => n + 1, percept := percept }
          (agents j) 0 t))).2
    rw [hAgentState (agents j) t]

theorem polyUncoupledRouter_clocked_and_perceptMux_refuted {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (hitAll : hit.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (constituents : PolyUncomposedConstituents piface)
      (clockedTask muxTask : PolyTask piface)
      (clockedWiring clockedRouter perceptMux : PolyAgent piface),
      2 ≤ clockedTask.horizon ∧
      2 ≤ muxTask.horizon ∧
      PolyDeterministicMeets clockedTask ⟨fun _ : Unit => clockedWiring⟩ ∧
      PolyDeterministicMeets clockedTask ⟨fun _ : Unit => clockedRouter⟩ ∧
      IsPolyConstituentUncoupledRouter constituents clockedRouter ∧
      (∀ idx, polyTraceOf (clockedTask.family.world idx) clockedRouter
          (clockedTask.family.start idx) =
        polyTraceOf (clockedTask.family.world idx) clockedWiring
          (clockedTask.family.start idx)) ∧
      PolyNonDecomposableOver clockedTask constituents ∧
      (∀ r, IsPolyConstituentParallelProduct constituents r →
        PolyDeterministicFails clockedTask r) ∧
      PolyDeterministicMeets muxTask ⟨fun _ : Unit => perceptMux⟩ ∧
      IsPolyConstituentUncoupledRouter constituents perceptMux ∧
      PolyNonDecomposableOver muxTask constituents ∧
      (∀ r, IsPolyConstituentParallelProduct constituents r →
        PolyDeterministicFails muxTask r) ∧
      (∀ (Within : PolyAgent piface → Prop) (cutoff freezeWindow : ℕ)
          (requirePerceiving : Bool) (publicSolvers : PolyPublicSolverClass piface Within)
          (naiveWiring : PolySoundNaiveWiring piface Within constituents)
          (candidate : SeededPolyAgent Unit piface),
        ¬ PolyResult .compositional clockedTask Within cutoff freezeWindow requirePerceiving
          publicSolvers constituents naiveWiring candidate) ∧
      (∀ (Within : PolyAgent piface → Prop) (cutoff freezeWindow : ℕ)
          (requirePerceiving : Bool) (publicSolvers : PolyPublicSolverClass piface Within)
          (naiveWiring : PolySoundNaiveWiring piface Within constituents)
          (candidate : SeededPolyAgent Unit piface),
        ¬ PolyResult .compositional muxTask Within cutoff freezeWindow requirePerceiving
          publicSolvers constituents naiveWiring candidate) := by
  let evenLearner : PolyAgent piface :=
    { Memory := ℕ × Bool
      initial := (0, false)
      act m p :=
        let chosen := if 4 ≤ m.1 then polyBitAct two m.2 else polyBitAct two false
        (safePolyAct p.available chosen, (m.1 + 1, if m.1 = 2 then isHit p else m.2))
      legal _ p := safePolyAct_legal p.available _ }
  let oddLearner : PolyAgent piface :=
    { Memory := ℕ × Bool
      initial := (0, false)
      act m p :=
        let chosen := if 4 ≤ m.1 then polyBitAct two m.2 else polyBitAct two false
        (safePolyAct p.available chosen, (m.1 + 1, if m.1 = 3 then isHit p else m.2))
      legal _ p := safePolyAct_legal p.available _ }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Bool
      agent := fun b => if b then oddLearner else evenLearner }
  let clockedPercept : Bool × Bool → ℕ → PolyPercept piface := fun ab t =>
    if t = 2 then (if ab.1 then hit else quiet)
    else if t = 3 then (if ab.2 then hit else quiet)
    else quiet
  let muxPercept : Bool × Bool → ℕ → PolyPercept piface := fun ab t =>
    if t = 2 then (if ab.1 then hit else quiet)
    else if t = 3 then (if ab.2 then hit else quiet)
    else if t = 5 then hit
    else quiet
  have hClockedAvail : ∀ ab t, (clockedPercept ab t).available = ActionMask.all piface.maxActions :=
    fun ⟨a, b⟩ t => by
      dsimp only [clockedPercept]
      split_ifs <;> assumption
  have hMuxAvail : ∀ ab t, (muxPercept ab t).available = ActionMask.all piface.maxActions :=
    fun ⟨a, b⟩ t => by
      dsimp only [muxPercept]
      split_ifs <;> assumption
  let clockedWorld : Bool × Bool → PolyWorld piface := fun ab =>
    { State := ℕ
      step t _ := t + 1
      percept := clockedPercept ab }
  let muxWorld : Bool × Bool → PolyWorld piface := fun ab =>
    { State := ℕ
      step t _ := t + 1
      percept := muxPercept ab }
  have hIsHitCond : ∀ b : Bool, isHit (if b then hit else quiet) = b := by
    intro b; cases b <;> assumption
  have hClockedWorldEq : ∀ {ab₁ ab₂ : Bool × Bool},
      clockedWorld ab₁ = clockedWorld ab₂ → ab₁ = ab₂ := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ hw
    have hP := eq_of_heq (PolyWorld.mk.inj hw).2.2
    have h2 : isHit (if a1 then hit else quiet) = isHit (if a2 then hit else quiet) :=
      congrArg isHit (congrFun hP 2)
    have h3 : isHit (if b1 then hit else quiet) = isHit (if b2 then hit else quiet) :=
      congrArg isHit (congrFun hP 3)
    exact Prod.ext
      ((hIsHitCond a1).symm.trans (h2.trans (hIsHitCond a2)))
      ((hIsHitCond b1).symm.trans (h3.trans (hIsHitCond b2)))
  have hMuxWorldEq : ∀ {ab₁ ab₂ : Bool × Bool}, muxWorld ab₁ = muxWorld ab₂ → ab₁ = ab₂ := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ hw
    have hP := eq_of_heq (PolyWorld.mk.inj hw).2.2
    have h2 : isHit (if a1 then hit else quiet) = isHit (if a2 then hit else quiet) :=
      congrArg isHit (congrFun hP 2)
    have h3 : isHit (if b1 then hit else quiet) = isHit (if b2 then hit else quiet) :=
      congrArg isHit (congrFun hP 3)
    exact Prod.ext
      ((hIsHitCond a1).symm.trans (h2.trans (hIsHitCond a2)))
      ((hIsHitCond b1).symm.trans (h3.trans (hIsHitCond b2)))
  let clockedTask : PolyTask piface :=
    { family := ⟨Bool × Bool, clockedWorld, fun _ => 0⟩
      horizon := 6
      Goal ab tr := (tr 4).2 = polyBitAct two ab.1 ∧ (tr 5).2 = polyBitAct two ab.2
      withinHorizon _ tr₁ tr₂ hEq h := by
        rw [← hEq 4 (by decide), ← hEq 5 (by decide)]
        exact h
      sameWorld first second hw _ _ h := by
        have hEq := hClockedWorldEq hw
        subst hEq
        exact h }
  let muxTask : PolyTask piface :=
    { family := ⟨Bool × Bool, muxWorld, fun _ => 0⟩
      horizon := 6
      Goal ab tr := (tr 4).2 = polyBitAct two ab.1 ∧ (tr 5).2 = polyBitAct two ab.2
      withinHorizon _ tr₁ tr₂ hEq h := by
        rw [← hEq 4 (by decide), ← hEq 5 (by decide)]
        exact h
      sameWorld first second hw _ _ h := by
        have hEq := hMuxWorldEq hw
        subst hEq
        exact h }
  let member2 : Fin 2 → constituents.ConstituentId := fun j => decide (j.val = 1)
  let clockedWiring : PolyAgent piface := polyPairToggleWiring evenLearner oddLearner
  let clockedRouter : PolyAgent piface :=
    uncoupledConstituentRouterPolyK (fun j => constituents.agent (member2 j))
      (fun _ => PolyAction piface) (fun _ a => a) (fun _ _ _ => true)
      (fun step p acts => safePolyAct p.available (if step % 2 = 0 then acts 0 else acts 1))
      (fun _ p _ => safePolyAct_legal p.available _)
  let perceptMux : PolyAgent piface :=
    uncoupledConstituentRouterPolyK (fun j => constituents.agent (member2 j))
      (fun _ => PolyAction piface) (fun _ a => a) (fun _ _ _ => true)
      (fun _ p acts => safePolyAct p.available (if isHit p then acts 1 else acts 0))
      (fun _ p _ => safePolyAct_legal p.available _)
  have hNatState : ∀ (per : ℕ → PolyPercept piface) (ag : PolyAgent piface) (t : ℕ),
      PolyKernel.stateAt { State := ℕ, step := fun n _ => n + 1, percept := per } ag 0 t = t := by
    intro per ag t
    induction t with
    | zero => rfl
    | succ t ih =>
      change
        PolyKernel.stateAt { State := ℕ, step := fun n _ => n + 1, percept := per } ag 0 t + 1 =
        t + 1
      rw [ih]
  have hEvenMem : ∀ (per : ℕ → PolyPercept piface) (t : ℕ),
      PolyKernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := per }
        evenLearner 0 t = (t, if 2 < t then isHit (per 2) else false) := by
    intro per t
    induction t with
    | zero => rfl
    | succ t ih =>
      change (evenLearner.act
        (PolyKernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := per }
          evenLearner 0 t)
        (per (PolyKernel.stateAt { State := ℕ, step := fun n _ => n + 1, percept := per }
          evenLearner 0 t))).2 = _
      rw [ih, hNatState per evenLearner t]
      refine Prod.ext rfl ?_
      dsimp only [evenLearner]
      by_cases ht2 : t = 2
      · subst ht2; rfl
      · by_cases hGt : 2 < t
        · have hGt' : 2 < t + 1 := by omega
          simp only [ht2, hGt, hGt', ↓reduceIte]
        · have hNotGt' : ¬ 2 < t + 1 := by omega
          simp only [ht2, hGt, hNotGt', ↓reduceIte]
  have hOddMem : ∀ (per : ℕ → PolyPercept piface) (t : ℕ),
      PolyKernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := per }
        oddLearner 0 t = (t, if 3 < t then isHit (per 3) else false) := by
    intro per t
    induction t with
    | zero => rfl
    | succ t ih =>
      change (oddLearner.act
        (PolyKernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := per }
          oddLearner 0 t)
        (per (PolyKernel.stateAt { State := ℕ, step := fun n _ => n + 1, percept := per }
          oddLearner 0 t))).2 = _
      rw [ih, hNatState per oddLearner t]
      refine Prod.ext rfl ?_
      dsimp only [oddLearner]
      by_cases ht3 : t = 3
      · subst ht3; rfl
      · by_cases hGt : 3 < t
        · have hGt' : 3 < t + 1 := by omega
          simp only [ht3, hGt, hGt', ↓reduceIte]
        · have hNotGt' : ¬ 3 < t + 1 := by omega
          simp only [ht3, hGt, hNotGt', ↓reduceIte]
  have hEvenActGe4 : ∀ (per : ℕ → PolyPercept piface) (t : ℕ), 4 ≤ t →
      (per t).available = ActionMask.all piface.maxActions →
      (evenLearner.act
        (PolyKernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := per }
          evenLearner 0 t) (per t)).1 = polyBitAct two (isHit (per 2)) := by
    intro per t ht hAv
    rw [hEvenMem per t]
    have hGt2 : 2 < t := by omega
    dsimp only [evenLearner]
    simp only [ht, hGt2, ↓reduceIte]
    rw [hAv, safePolyAct_all]
  have hOddActGe4 : ∀ (per : ℕ → PolyPercept piface) (t : ℕ), 4 ≤ t →
      (per t).available = ActionMask.all piface.maxActions →
      (oddLearner.act
        (PolyKernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := per }
          oddLearner 0 t) (per t)).1 = polyBitAct two (isHit (per 3)) := by
    intro per t ht hAv
    rw [hOddMem per t]
    have hGt3 : 3 < t := by omega
    dsimp only [oddLearner]
    simp only [ht, hGt3, ↓reduceIte]
    rw [hAv, safePolyAct_all]
  have hRouterLoop : ∀ (per : ℕ → PolyPercept piface)
      (comb : ℕ → PolyPercept piface → ((j : Fin 2) → PolyAction piface) → PolyAction piface)
      (combLeg : ∀ s p acts, PolyAction.Legal p.available (comb s p acts)) (t : ℕ),
      PolyKernel.loop { State := ℕ, step := fun n _ => n + 1, percept := per }
        (uncoupledConstituentRouterPolyK (fun j => constituents.agent (member2 j))
          (fun _ => PolyAction piface) (fun _ a => a) (fun _ _ _ => true) comb combLeg) 0 t =
        (t, (t, fun j : Fin 2 =>
          PolyKernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := per }
            (constituents.agent (member2 j)) 0 t)) := by
    intro per comb combLeg t
    induction t with
    | zero => rfl
    | succ t ih =>
      change PolyKernel.interact { State := ℕ, step := fun n _ => n + 1, percept := per } _
        (PolyKernel.loop { State := ℕ, step := fun n _ => n + 1, percept := per } _ 0 t) = _
      rw [ih]
      refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
      change ((constituents.agent (member2 j)).act
          (PolyKernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := per }
            (constituents.agent (member2 j)) 0 t) (per t)).2 =
        ((constituents.agent (member2 j)).act
          (PolyKernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := per }
            (constituents.agent (member2 j)) 0 t)
          (per (PolyKernel.stateAt { State := ℕ, step := fun n _ => n + 1, percept := per }
            (constituents.agent (member2 j)) 0 t))).2
      rw [hNatState per (constituents.agent (member2 j)) t]
  have hClockedRouterLoop : ∀ (ab : Bool × Bool) (t : ℕ),
      PolyKernel.loop (clockedWorld ab) clockedRouter 0 t =
        (t, (t, fun j : Fin 2 =>
          match j with
          | ⟨0, _⟩ => (PolyKernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.1
          | ⟨1, _⟩ => (PolyKernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.2)) ∧
      (PolyKernel.loop (clockedWorld ab) clockedWiring 0 t).1 = t ∧
      (PolyKernel.loop (clockedWorld ab) clockedWiring 0 t).2.1 = decide (t % 2 = 1) := by
    intro ab t
    induction t with
    | zero =>
      refine ⟨Prod.ext rfl (Prod.ext rfl (funext fun j => ?_)), rfl, rfl⟩
      rcases j with ⟨j, hj⟩
      match j, hj with
      | 0, _ => rfl
      | 1, _ => rfl
    | succ t ih =>
      rcases ih with ⟨hRLoop, hWSt, hWTog⟩
      refine ⟨?_, ?_, ?_⟩
      · change PolyKernel.interact (clockedWorld ab) clockedRouter
            (PolyKernel.loop (clockedWorld ab) clockedRouter 0 t) = _
        rw [hRLoop]
        refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
        rcases j with ⟨j, hj⟩
        match j, hj with
        | 0, _ =>
          change (evenLearner.act
              (PolyKernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.1
              (clockedPercept ab t)).2 =
            (evenLearner.act
              (PolyKernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.1
              (clockedPercept ab (PolyKernel.loop (clockedWorld ab) clockedWiring 0 t).1)).2
          rw [hWSt]
        | 1, _ =>
          change (oddLearner.act
              (PolyKernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.2
              (clockedPercept ab t)).2 =
            (oddLearner.act
              (PolyKernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.2
              (clockedPercept ab (PolyKernel.loop (clockedWorld ab) clockedWiring 0 t).1)).2
          rw [hWSt]
      · change (PolyKernel.loop (clockedWorld ab) clockedWiring 0 t).1 + 1 = t + 1
        rw [hWSt]
      · change (!(PolyKernel.loop (clockedWorld ab) clockedWiring 0 t).2.1) =
          decide ((t + 1) % 2 = 1)
        rw [hWTog]
        by_cases hOdd : t % 2 = 1
        · have hEven : (t + 1) % 2 ≠ 1 := by omega
          simp [hOdd, hEven]
        · have hOdd' : (t + 1) % 2 = 1 := by omega
          simp [hOdd, hOdd']
  have hClockedTraceEq : ∀ ab,
      polyTraceOf (clockedWorld ab) clockedRouter 0 =
        polyTraceOf (clockedWorld ab) clockedWiring 0 := by
    intro ab
    funext t
    rcases hClockedRouterLoop ab t with ⟨hRLoop, hWSt, hWTog⟩
    dsimp only [polyTraceOf, PolyKernel.stateAt, PolyKernel.actionAt, PolyKernel.memoryAt,
      PolyKernel.perceptAt]
    rw [hRLoop, hWSt]
    refine Prod.ext rfl ?_
    change safePolyAct (clockedPercept ab t).available
      (if t % 2 = 0 then
          (evenLearner.act (PolyKernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.1
            (clockedPercept ab t)).1
        else
          (oddLearner.act (PolyKernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.2
            (clockedPercept ab t)).1) =
      (if (PolyKernel.loop (clockedWorld ab) clockedWiring 0 t).2.1 then
        (oddLearner.act (PolyKernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.2
          (clockedPercept ab t)).1
      else
        (evenLearner.act (PolyKernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.1
          (clockedPercept ab t)).1)
    rw [hClockedAvail ab t, safePolyAct_all, hWTog]
    by_cases hEven : t % 2 = 0
    · simp [hEven]
    · have hOdd : t % 2 = 1 := by omega
      simp [hOdd]
  have hBitNe : polyBitAct two false ≠ polyBitAct two true := by
    intro hEq
    have hVal := congrArg Fin.val hEq
    simp only [polyBitAct, Bool.false_eq_true, ↓reduceIte] at hVal
    exact Nat.zero_ne_one hVal
  have hClockedMeets : PolyDeterministicMeets clockedTask ⟨fun _ : Unit => clockedRouter⟩ := by
    rintro _ ⟨a, b⟩
    have hLoop := hRouterLoop (clockedPercept (a, b))
      (fun step p acts => safePolyAct p.available (if step % 2 = 0 then acts 0 else acts 1))
      (fun _ p _ => safePolyAct_legal p.available _)
    dsimp only [clockedTask, polyTraceOf, PolyKernel.actionAt, PolyKernel.memoryAt,
      PolyKernel.perceptAt, PolyKernel.stateAt]
    constructor
    · change (clockedRouter.act (PolyKernel.loop (clockedWorld (a, b)) clockedRouter 0 4).2
          (clockedPercept (a, b)
            (PolyKernel.loop (clockedWorld (a, b)) clockedRouter 0 4).1)).1 =
        polyBitAct two a
      rw [hLoop 4]
      dsimp only [clockedRouter, uncoupledConstituentRouterPolyK]
      rw [hClockedAvail (a, b) 4, safePolyAct_all, ite_eq_left (by decide : 4 % 2 = 0)]
      change (evenLearner.act (PolyKernel.memoryAt (clockedWorld (a, b)) evenLearner 0 4)
        (clockedPercept (a, b) 4)).1 = polyBitAct two a
      rw [hEvenActGe4 (clockedPercept (a, b)) 4 le_rfl (hClockedAvail (a, b) 4)]
      change polyBitAct two (isHit (if a then hit else quiet)) = polyBitAct two a
      rw [hIsHitCond a]
    · change (clockedRouter.act (PolyKernel.loop (clockedWorld (a, b)) clockedRouter 0 5).2
          (clockedPercept (a, b)
            (PolyKernel.loop (clockedWorld (a, b)) clockedRouter 0 5).1)).1 =
        polyBitAct two b
      rw [hLoop 5]
      dsimp only [clockedRouter, uncoupledConstituentRouterPolyK]
      rw [hClockedAvail (a, b) 5, safePolyAct_all, ite_eq_right (by decide : 5 % 2 ≠ 0)]
      change (oddLearner.act (PolyKernel.memoryAt (clockedWorld (a, b)) oddLearner 0 5)
        (clockedPercept (a, b) 5)).1 = polyBitAct two b
      rw [hOddActGe4 (clockedPercept (a, b)) 5 (by decide) (hClockedAvail (a, b) 5)]
      change polyBitAct two (isHit (if b then hit else quiet)) = polyBitAct two b
      rw [hIsHitCond b]
  have hWiringMeets : PolyDeterministicMeets clockedTask ⟨fun _ : Unit => clockedWiring⟩ :=
    fun _ ab => hClockedTraceEq ab ▸ hClockedMeets () ab
  have hMuxMeets : PolyDeterministicMeets muxTask ⟨fun _ : Unit => perceptMux⟩ := by
    rintro _ ⟨a, b⟩
    have hLoop := hRouterLoop (muxPercept (a, b))
      (fun _ p acts => safePolyAct p.available (if isHit p then acts 1 else acts 0))
      (fun _ p _ => safePolyAct_legal p.available _)
    dsimp only [muxTask, polyTraceOf, PolyKernel.actionAt, PolyKernel.memoryAt,
      PolyKernel.perceptAt, PolyKernel.stateAt]
    constructor
    · change (perceptMux.act (PolyKernel.loop (muxWorld (a, b)) perceptMux 0 4).2
          (muxPercept (a, b)
            (PolyKernel.loop (muxWorld (a, b)) perceptMux 0 4).1)).1 =
        polyBitAct two a
      rw [hLoop 4]
      dsimp only [perceptMux, uncoupledConstituentRouterPolyK]
      rw [hMuxAvail (a, b) 4, safePolyAct_all]
      have hIs4 : isHit (muxPercept (a, b) 4) = false := quietFalse
      rw [ite_eq_right (Bool.eq_false_iff.mp hIs4)]
      change (evenLearner.act (PolyKernel.memoryAt (muxWorld (a, b)) evenLearner 0 4)
        (muxPercept (a, b) 4)).1 = polyBitAct two a
      rw [hEvenActGe4 (muxPercept (a, b)) 4 le_rfl (hMuxAvail (a, b) 4)]
      change polyBitAct two (isHit (if a then hit else quiet)) = polyBitAct two a
      rw [hIsHitCond a]
    · change (perceptMux.act (PolyKernel.loop (muxWorld (a, b)) perceptMux 0 5).2
          (muxPercept (a, b)
            (PolyKernel.loop (muxWorld (a, b)) perceptMux 0 5).1)).1 =
        polyBitAct two b
      rw [hLoop 5]
      dsimp only [perceptMux, uncoupledConstituentRouterPolyK]
      rw [hMuxAvail (a, b) 5, safePolyAct_all]
      have hIs5 : isHit (muxPercept (a, b) 5) = true := hitTrue
      rw [ite_eq_left hIs5]
      change (oddLearner.act (PolyKernel.memoryAt (muxWorld (a, b)) oddLearner 0 5)
        (muxPercept (a, b) 5)).1 = polyBitAct two b
      rw [hOddActGe4 (muxPercept (a, b)) 5 (by decide) (hMuxAvail (a, b) 5)]
      change polyBitAct two (isHit (if b then hit else quiet)) = polyBitAct two b
      rw [hIsHitCond b]
  have hNonDecompOfPer : ∀ (per : ℕ → PolyPercept piface)
      (hAv4 : (per 4).available = ActionMask.all piface.maxActions)
      (hAv5 : (per 5).available = ActionMask.all piface.maxActions)
      (hP2 : isHit (per 2) = true) (hP3 : isHit (per 3) = false) (c : Bool),
      ¬ ((polyTraceOf { State := ℕ, step := fun t _ => t + 1, percept := per }
          (constituents.agent c) 0 4).2 = polyBitAct two true ∧
        (polyTraceOf { State := ℕ, step := fun t _ => t + 1, percept := per }
          (constituents.agent c) 0 5).2 = polyBitAct two false) := by
    intro per hAv4 hAv5 hP2 hP3 c ⟨h4, h5⟩
    cases c
    · change (evenLearner.act
          (PolyKernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := per }
            evenLearner 0 5)
          (per (PolyKernel.stateAt { State := ℕ, step := fun n _ => n + 1, percept := per }
            evenLearner 0 5))).1 = polyBitAct two false at h5
      rw [hNatState per evenLearner 5, hEvenActGe4 per 5 (by decide) hAv5, hP2] at h5
      exact hBitNe h5.symm
    · change (oddLearner.act
          (PolyKernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := per }
            oddLearner 0 4)
          (per (PolyKernel.stateAt { State := ℕ, step := fun n _ => n + 1, percept := per }
            oddLearner 0 4))).1 = polyBitAct two true at h4
      rw [hNatState per oddLearner 4, hOddActGe4 per 4 le_rfl hAv4, hP3] at h4
      exact hBitNe h4
  have hClockedNonDecomp : PolyNonDecomposableOver clockedTask constituents := by
    rintro ⟨cover, hCov⟩
    exact hNonDecompOfPer (clockedPercept (true, false))
      (hClockedAvail (true, false) 4) (hClockedAvail (true, false) 5)
      hitTrue quietFalse (cover (true, false)) (hCov (true, false))
  have hMuxNonDecomp : PolyNonDecomposableOver muxTask constituents := by
    rintro ⟨cover, hCov⟩
    exact hNonDecompOfPer (muxPercept (true, false))
      (hMuxAvail (true, false) 4) (hMuxAvail (true, false) 5)
      hitTrue quietFalse (cover (true, false)) (hCov (true, false))
  have hParFailOfPer : ∀ (per : ℕ → PolyPercept piface)
      (hAv4 : (per 4).available = ActionMask.all piface.maxActions)
      (hAv5 : (per 5).available = ActionMask.all piface.maxActions)
      (r : PolyAgent piface), IsPolyConstituentParallelProduct constituents r →
      ¬ ((polyTraceOf { State := ℕ, step := fun t _ => t + 1, percept := per } r 0 4).2 =
          polyBitAct two true ∧
        (polyTraceOf { State := ℕ, step := fun t _ => t + 1, percept := per } r 0 5).2 =
          polyBitAct two false) := by
    rintro per hAv4 hAv5 _ ⟨k, member, ActChan, actProj, combine, combineLegal, rfl⟩ ⟨h4, h5⟩
    have hLoop4 := polyNatStepWorld_parallelProduct_loop per
      (fun j => constituents.agent (member j)) ActChan actProj combine combineLegal 4
    have hLoop5 := polyNatStepWorld_parallelProduct_loop per
      (fun j => constituents.agent (member j)) ActChan actProj combine combineLegal 5
    have hEqAct :
        PolyKernel.actionAt { State := ℕ, step := fun t _ => t + 1, percept := per }
          (parallelProductPolyAgentK (fun j => constituents.agent (member j))
            ActChan actProj combine combineLegal) 0 4 =
        PolyKernel.actionAt { State := ℕ, step := fun t _ => t + 1, percept := per }
          (parallelProductPolyAgentK (fun j => constituents.agent (member j))
            ActChan actProj combine combineLegal) 0 5 := by
      dsimp only [PolyKernel.actionAt, PolyKernel.memoryAt, PolyKernel.perceptAt,
        PolyKernel.stateAt]
      rw [hLoop4, hLoop5]
      dsimp only [parallelProductPolyAgentK]
      rw [hAv4, hAv5]
      congr 1
      funext j
      cases member j
      · change actProj j (evenLearner.act
            (PolyKernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := per }
              evenLearner 0 4) (per 4)).1 =
          actProj j (evenLearner.act
            (PolyKernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := per }
              evenLearner 0 5) (per 5)).1
        rw [hEvenActGe4 per 4 le_rfl hAv4, hEvenActGe4 per 5 (by decide) hAv5]
      · change actProj j (oddLearner.act
            (PolyKernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := per }
              oddLearner 0 4) (per 4)).1 =
          actProj j (oddLearner.act
            (PolyKernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := per }
              oddLearner 0 5) (per 5)).1
        rw [hOddActGe4 per 4 le_rfl hAv4, hOddActGe4 per 5 (by decide) hAv5]
    exact hBitNe (h5.symm.trans (hEqAct.symm.trans h4))
  have hClockedParFail :
      ∀ r, IsPolyConstituentParallelProduct constituents r →
        PolyDeterministicFails clockedTask r := fun r hR =>
    ⟨(true, false), hParFailOfPer (clockedPercept (true, false))
      (hClockedAvail (true, false) 4) (hClockedAvail (true, false) 5) r hR⟩
  have hMuxParFail :
      ∀ r, IsPolyConstituentParallelProduct constituents r →
        PolyDeterministicFails muxTask r := fun r hR =>
    ⟨(true, false), hParFailOfPer (muxPercept (true, false))
      (hMuxAvail (true, false) 4) (hMuxAvail (true, false) 5) r hR⟩
  have hClockedIsRouter : IsPolyConstituentUncoupledRouter constituents clockedRouter :=
    ⟨2, member2, fun _ => PolyAction piface, fun _ a => a, fun _ _ _ => true,
      fun step p acts => safePolyAct p.available (if step % 2 = 0 then acts 0 else acts 1),
      fun _ p _ => safePolyAct_legal p.available _, rfl⟩
  have hMuxIsRouter : IsPolyConstituentUncoupledRouter constituents perceptMux :=
    ⟨2, member2, fun _ => PolyAction piface, fun _ a => a, fun _ _ _ => true,
      fun _ p acts => safePolyAct p.available (if isHit p then acts 1 else acts 0),
      fun _ p _ => safePolyAct_legal p.available _, rfl⟩
  exact ⟨constituents, clockedTask, muxTask, clockedWiring, clockedRouter, perceptMux,
    (by decide : 2 ≤ 6), (by decide : 2 ≤ 6),
    hWiringMeets, hClockedMeets, hClockedIsRouter, hClockedTraceEq, hClockedNonDecomp,
    hClockedParFail, hMuxMeets, hMuxIsRouter, hMuxNonDecomp, hMuxParFail,
    fun _ _ _ _ _ _ _ res => by
      obtain ⟨idx, hFail⟩ := res.beatsUncoupledRouter rfl clockedRouter hClockedIsRouter
      exact hFail (hClockedMeets () idx),
    fun _ _ _ _ _ _ _ res => by
      obtain ⟨idx, hFail⟩ := res.beatsUncoupledRouter rfl perceptMux hMuxIsRouter
      exact hFail (hMuxMeets () idx)⟩

theorem polyUncoupledRouter_selectedOnly_pausing_refuted {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (constituents : PolyUncomposedConstituents piface) (router : PolyAgent piface),
      (∀ c, PolyExperienceFree (constituents.agent c)) ∧
      PolyDeterministicMeets (polyTwoPhaseTaskF2 quiet hit) ⟨fun _ : Unit => router⟩ ∧
      IsPolyConstituentUncoupledRouter constituents router ∧
      ¬ PolyExperienceFree router ∧
      PolyNonDecomposableOver (polyTwoPhaseTaskF2 quiet hit) constituents ∧
      (∀ r, IsPolyConstituentParallelProduct constituents r →
        PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) r) ∧
      (∀ (k : ℕ) (member : Fin k → constituents.ConstituentId)
          (ActChan : Fin k → Type) (actProj : (j : Fin k) → PolyAction piface → ActChan j)
          (clockedGate : Fin k → ℕ → Bool)
          (combine : ℕ → PolyPercept piface → ((j : Fin k) → ActChan j) → PolyAction piface)
          (combineLegal : ∀ s p acts, PolyAction.Legal p.available (combine s p acts)),
        PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit)
          (uncoupledConstituentRouterPolyK (fun j => constituents.agent (member j))
            ActChan actProj (fun j step _ => clockedGate j step) combine combineLegal)) ∧
      (∀ (Within : PolyAgent piface → Prop) (cutoff freezeWindow : ℕ)
          (requirePerceiving : Bool) (publicSolvers : PolyPublicSolverClass piface Within)
          (naiveWiring : PolySoundNaiveWiring piface Within constituents)
          (candidate : SeededPolyAgent Unit piface),
        ¬ PolyResult .compositional (polyTwoPhaseTaskF2 quiet hit) Within cutoff freezeWindow
          requirePerceiving publicSolvers constituents naiveWiring candidate) := by
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Bool
      agent b := if b then polyOneShotFlipAgent two else polyConstBitAgentF2 two false }
  have hConstFree : ∀ c, PolyExperienceFree (constituents.agent c) := by
    intro c
    cases c
    · exact ⟨id, fun _ _ => rfl⟩
    · exact ⟨fun _ => true, fun _ _ => rfl⟩
  let member2 : Fin 2 → constituents.ConstituentId := fun j => decide (j.val = 1)
  let route : ℕ → PolyPercept piface → Fin 2 := fun step p =>
    if (step = 3 ∧ isHit p) ∨ step = 4 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let router : PolyAgent piface :=
    selectedOnlyConstituentRouterPolyK (fun j => constituents.agent (member2 j)) route
  have hIsRouter : IsPolyConstituentUncoupledRouter constituents router :=
    selectedOnlyConstituentRouterPolyK_isUncoupledRouter constituents member2 route
  have hAllLegal : ∀ (i : ℕ) (hi : i < piface.maxActions.word.toNat),
      (ActionMask.all piface.maxActions).allowed[i]'hi = true :=
    fun i hi => ActionMask.all_legal ⟨i, hi⟩
  have hMeets : PolyDeterministicMeets (polyTwoPhaseTaskF2 quiet hit) ⟨fun _ : Unit => router⟩ := by
    intro _ secret
    cases secret
    · simp [polyTwoPhaseTaskF2, polyTraceOf, PolyKernel.stateAt, PolyKernel.loop,
        PolyKernel.interact, polyTwoPhaseClass, polyTwoPhaseWorld, router,
        selectedOnlyConstituentRouterPolyK, uncoupledConstituentRouterPolyK, route,
        constituents, member2, polyConstBitAgentF2, polyOneShotFlipAgent,
        quietAll, safePolyAct_all, hAllLegal, polyBitAct, quietFalse, hitTrue]
    · simp [polyTwoPhaseTaskF2, polyTraceOf, PolyKernel.stateAt, PolyKernel.loop,
        PolyKernel.interact, polyTwoPhaseClass, polyTwoPhaseWorld, router,
        selectedOnlyConstituentRouterPolyK, uncoupledConstituentRouterPolyK, route,
        constituents, member2, polyConstBitAgentF2, polyOneShotFlipAgent,
        quietAll, safePolyAct_all, hAllLegal, polyBitAct, quietFalse]
  have hNotFree : ¬ PolyExperienceFree router := fun hFree => by
    obtain ⟨idx, hFail⟩ := polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit router
      (hFree.freezesWithWindowOnClass (polyTwoPhaseClass quiet hit) 2 0)
    exact hFail (hMeets () idx)
  have hClockedFail : ∀ (k : ℕ) (member : Fin k → constituents.ConstituentId)
      (ActChan : Fin k → Type) (actProj : (j : Fin k) → PolyAction piface → ActChan j)
      (clockedGate : Fin k → ℕ → Bool)
      (combine : ℕ → PolyPercept piface → ((j : Fin k) → ActChan j) → PolyAction piface)
      (combineLegal : ∀ s p acts, PolyAction.Legal p.available (combine s p acts)),
      PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit)
        (uncoupledConstituentRouterPolyK (fun j => constituents.agent (member j))
          ActChan actProj (fun j step _ => clockedGate j step) combine combineLegal) :=
    fun k member ActChan actProj clockedGate combine combineLegal =>
      polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit _
        ((uncoupledConstituentRouterPolyK_clocked_experienceFree
          (fun j => constituents.agent (member j)) ActChan actProj clockedGate combine combineLegal
          (fun j => hConstFree (member j))).freezesWithWindowOnClass
          (polyTwoPhaseClass quiet hit) 2 0)
  have hParFail : ∀ r, IsPolyConstituentParallelProduct constituents r →
      PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) r := by
    intro r hPar
    obtain ⟨k, member, ActChan, actProj, combine, combineLegal, rfl⟩ := hPar
    obtain ⟨idx, hFail⟩ :=
      hClockedFail k member ActChan actProj (fun _ _ => true)
        (fun _ p acts => combine p.available acts) (fun _ p acts => combineLegal p.available acts)
    refine ⟨idx, fun hMet => hFail ?_⟩
    rw [uncoupledConstituentRouterPolyK_alwaysOn_trace_eq]
    exact hMet
  have hNonDecomp : PolyNonDecomposableOver (polyTwoPhaseTaskF2 quiet hit) constituents := by
    rintro ⟨cover, hCover⟩
    have hT := hCover true
    cases hCT : cover true <;>
      simp [polyTwoPhaseTaskF2, polyTraceOf, PolyKernel.stateAt, PolyKernel.loop,
        PolyKernel.interact, polyTwoPhaseClass, polyTwoPhaseWorld, constituents,
        polyConstBitAgentF2, polyOneShotFlipAgent, quietAll, safePolyAct_all, polyBitAct,
        hCT] at hT
  exact ⟨constituents, router, hConstFree, hMeets, hIsRouter, hNotFree, hNonDecomp, hParFail,
    hClockedFail, fun _ _ _ _ _ _ _ res => by
      obtain ⟨idx, hFail⟩ := res.beatsUncoupledRouter rfl router hIsRouter
      exact hFail (hMeets () idx)⟩

private def polyPacTrapLen (δ : ℚ) : ℕ :=
  Nat.log 2 δ.den + 1

private theorem polyPacTrapLen_pos (δ : ℚ) : 0 < polyPacTrapLen δ :=
  Nat.succ_pos _

private theorem inv_two_pow_polyPacTrapLen_le {δ : ℚ} (hPos : 0 < δ) :
    (1 : ℚ) / ((2 ^ polyPacTrapLen δ : ℕ) : ℚ) ≤ δ := by
  have hDenLt : δ.den < 2 ^ polyPacTrapLen δ :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) δ.den
  have hDenPosQ : (0 : ℚ) < (δ.den : ℚ) := Nat.cast_pos.mpr δ.den_pos
  have hDenLeQ : (δ.den : ℚ) ≤ ((2 ^ polyPacTrapLen δ : ℕ) : ℚ) :=
    Nat.cast_le.mpr (Nat.le_of_lt hDenLt)
  have hPowPosQ : (0 : ℚ) < ((2 ^ polyPacTrapLen δ : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hNumPos : (0 : ℤ) < δ.num := Rat.num_pos.mpr hPos
  have hOneLeNum : (1 : ℚ) ≤ (δ.num : ℚ) := by
    have h1 : (1 : ℤ) ≤ δ.num := by omega
    exact_mod_cast h1
  have hStep1 : (1 : ℚ) / ((2 ^ polyPacTrapLen δ : ℕ) : ℚ) ≤ (1 : ℚ) / (δ.den : ℚ) := by
    rw [div_le_div_iff₀ hPowPosQ hDenPosQ]
    simpa using hDenLeQ
  exact (hStep1.trans (div_le_div_of_nonneg_right hOneLeNum (le_of_lt hDenPosQ))).trans_eq
    (Rat.num_div_den δ)

private theorem polyTestBit_eq_iff_eq_mod_two_pow {k a b : ℕ} (ha : a < 2 ^ k) :
    (∀ j < k, a.testBit j = b.testBit j) ↔ a = b % 2 ^ k := by
  constructor
  · intro hBits
    refine Nat.eq_of_testBit_eq fun j => ?_
    by_cases hj : j < k
    · rw [hBits j hj, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
    · have hLt : b % 2 ^ k < 2 ^ k := Nat.mod_lt b (Nat.two_pow_pos k)
      have hGe : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hj)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hGe),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLt hGe)]
  · intro hEq j hj
    rw [hEq, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]

private def polyPacBitsNat (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * polyPacBitsNat (fun j => f (j + 1)) n + if f 0 then 1 else 0

private theorem polyPacBitsNat_testBit (f : ℕ → Bool) :
    ∀ (n j : ℕ), j < n → (polyPacBitsNat f n).testBit j = f j
  | 0, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | n + 1, 0, _ => by
    cases h0 : f 0 <;> simp [polyPacBitsNat, h0, Nat.testBit_zero]
  | n + 1, j + 1, hj => by
    cases h0 : f 0
    · simp only [polyPacBitsNat, h0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)]
      exact polyPacBitsNat_testBit (fun i => f (i + 1)) n j (Nat.lt_of_succ_lt_succ hj)
    · simp only [polyPacBitsNat, h0, ↓reduceIte, Nat.testBit_succ]
      have hDiv : (2 * polyPacBitsNat (fun i => f (i + 1)) n + 1) / 2 =
          polyPacBitsNat (fun i => f (i + 1)) n := by omega
      rw [hDiv]
      exact polyPacBitsNat_testBit (fun i => f (i + 1)) n j (Nat.lt_of_succ_lt_succ hj)

private def polyPacTrapWorld {piface : PolyInterface} (_two : 2 ≤ piface.maxActions.word.toNat)
    (quiet hit : PolyPercept piface) (idx : Option ℕ × ℕ) : PolyWorld piface where
  State := ℕ × Bool
  step s a := (s.1 + 1, s.2 && decide ((a.val == 1) = idx.2.testBit s.1))
  percept s := if idx.1 = some s.1 then hit else quiet

private def polyPacTrapClass {piface : PolyInterface} (two : 2 ≤ piface.maxActions.word.toNat)
    (quiet hit : PolyPercept piface) : PolyWorldClass piface where
  Index := Option ℕ × ℕ
  world idx := polyPacTrapWorld two quiet hit idx
  start _ := (0, true)

private theorem polyPacTrapWorld_state_fst {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (idx : Option ℕ × ℕ) (agent : PolyAgent piface) : ∀ t : ℕ,
    (PolyKernel.stateAt (polyPacTrapWorld two quiet hit idx) agent (0, true) t).1 = t
  | 0 => rfl
  | t + 1 => by
    change (PolyKernel.stateAt (polyPacTrapWorld two quiet hit idx) agent (0, true) t).1 + 1 =
      t + 1
    rw [polyPacTrapWorld_state_fst two quiet hit idx agent t]

private theorem polyPacTrapWorld_percept_eq {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (idx : Option ℕ × ℕ) (agent : PolyAgent piface) (t : ℕ) :
    PolyKernel.perceptAt (polyPacTrapWorld two quiet hit idx) agent (0, true) t =
      if idx.1 = some t then hit else quiet := by
  change (if idx.1 = some (PolyKernel.stateAt (polyPacTrapWorld two quiet hit idx)
      agent (0, true) t).1
    then hit else quiet) = _
  rw [polyPacTrapWorld_state_fst two quiet hit idx agent t]

private def polyPacTrapLearner {piface : PolyInterface} (two : 2 ≤ piface.maxActions.word.toNat)
    (isHit : PolyPercept piface → Bool) (k : ℕ) (seed : Fin (2 ^ k)) : PolyAgent piface where
  Memory := Fin (k + 4) × Bool
  initial := (⟨0, Nat.zero_lt_succ _⟩, false)
  act m p :=
    let nextT : Fin (k + 4) :=
      if h : m.1.val + 1 < k + 4 then ⟨m.1.val + 1, h⟩ else m.1
    let nextSeen : Bool := if m.1.val = k + 1 then isHit p else m.2
    let chosen : PolyAction piface :=
      if m.1.val < k then polyBitAct two (seed.val.testBit m.1.val)
      else if m.1.val = k + 3 then polyBitAct two m.2
      else polyBitAct two false
    (safePolyAct p.available chosen, (nextT, nextSeen))
  legal _ p := safePolyAct_legal p.available _

private theorem polyPacTrapLearner_mem {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true)
    (k : ℕ) (seed : Fin (2 ^ k)) (idx : Option ℕ × ℕ) : ∀ (t : ℕ) (ht : t ≤ k + 3),
    PolyKernel.memoryAt (polyPacTrapWorld two quiet hit idx)
        (polyPacTrapLearner two isHit k seed) (0, true) t =
      (⟨t, by omega⟩, if k + 1 < t then decide (idx.1 = some (k + 1)) else false)
  | 0, _ => rfl
  | t + 1, ht => by
    have ih :=
      polyPacTrapLearner_mem two quiet hit isHit quietFalse hitTrue k seed idx t (by omega)
    change ((polyPacTrapLearner two isHit k seed).act
      (PolyKernel.memoryAt (polyPacTrapWorld two quiet hit idx)
        (polyPacTrapLearner two isHit k seed) (0, true) t)
      (PolyKernel.perceptAt (polyPacTrapWorld two quiet hit idx)
        (polyPacTrapLearner two isHit k seed) (0, true) t)).2 = _
    rw [ih, polyPacTrapWorld_percept_eq]
    have hLt : t + 1 < k + 4 := by omega
    refine Prod.ext (by simp [polyPacTrapLearner, hLt]) ?_
    dsimp only [polyPacTrapLearner]
    by_cases hEqK1 : t = k + 1
    · subst hEqK1
      have hGt : k + 1 < k + 1 + 1 := by omega
      simp only [↓reduceIte, hGt]
      by_cases hCue : idx.1 = some (k + 1)
      · simp [hCue, hitTrue]
      · simp [hCue, quietFalse]
    · simp only [hEqK1, ↓reduceIte]
      by_cases hGt : k + 1 < t
      · have hGt' : k + 1 < t + 1 := by omega
        simp [hGt, hGt']
      · have hNotGt' : ¬ k + 1 < t + 1 := by omega
        simp [hGt, hNotGt']

private theorem polyPacTrapLearner_trapState {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (hitAll : hit.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true)
    (k : ℕ) (seed : Fin (2 ^ k)) (idx : Option ℕ × ℕ) : ∀ (t : ℕ) (_ht : t ≤ k),
    (PolyKernel.stateAt (polyPacTrapWorld two quiet hit idx)
        (polyPacTrapLearner two isHit k seed) (0, true) t).2 = true ↔
      ∀ j < t, seed.val.testBit j = idx.2.testBit j
  | 0, _ => by
    constructor
    · intro _ j hj
      exact False.elim (Nat.not_lt_zero j hj)
    · intro _
      rfl
  | t + 1, ht => by
    have ih := polyPacTrapLearner_trapState two quiet hit quietAll hitAll isHit quietFalse
      hitTrue k seed idx t (by omega)
    have hMem :=
      polyPacTrapLearner_mem two quiet hit isHit quietFalse hitTrue k seed idx t (by omega)
    have hFst :=
      polyPacTrapWorld_state_fst two quiet hit idx (polyPacTrapLearner two isHit k seed) t
    have hAvail : (PolyKernel.perceptAt (polyPacTrapWorld two quiet hit idx)
        (polyPacTrapLearner two isHit k seed) (0, true) t).available =
        ActionMask.all piface.maxActions := by
      rw [polyPacTrapWorld_percept_eq]
      split_ifs <;> assumption
    have hAct : PolyKernel.actionAt (polyPacTrapWorld two quiet hit idx)
        (polyPacTrapLearner two isHit k seed) (0, true) t =
        polyBitAct two (seed.val.testBit t) := by
      change ((polyPacTrapLearner two isHit k seed).act
        (PolyKernel.memoryAt (polyPacTrapWorld two quiet hit idx)
          (polyPacTrapLearner two isHit k seed) (0, true) t)
        (PolyKernel.perceptAt (polyPacTrapWorld two quiet hit idx)
          (polyPacTrapLearner two isHit k seed) (0, true) t)).1 = _
      rw [hMem]
      have hLtK : t < k := by omega
      generalize PolyKernel.perceptAt (polyPacTrapWorld two quiet hit idx)
          (polyPacTrapLearner two isHit k seed) (0, true) t = p at hAvail ⊢
      dsimp only [polyPacTrapLearner]
      rw [hAvail, safePolyAct_all, ite_eq_left hLtK]
    change ((PolyKernel.stateAt (polyPacTrapWorld two quiet hit idx)
          (polyPacTrapLearner two isHit k seed) (0, true) t).2 &&
        decide (((PolyKernel.actionAt (polyPacTrapWorld two quiet hit idx)
          (polyPacTrapLearner two isHit k seed) (0, true) t).val == 1) =
          idx.2.testBit
            (PolyKernel.stateAt (polyPacTrapWorld two quiet hit idx)
              (polyPacTrapLearner two isHit k seed) (0, true) t).1)) = true ↔ _
    rw [hAct, hFst, Bool.and_eq_true, ih, decide_eq_true_eq]
    have hBitVal : ((polyBitAct two (seed.val.testBit t)).val == 1) = seed.val.testBit t := by
      cases seed.val.testBit t <;> rfl
    rw [hBitVal]
    constructor
    · rintro ⟨hPrev, hCurr⟩ j hj
      by_cases hEq : j = t
      · rw [hEq]
        exact hCurr
      · exact hPrev j (by omega)
    · intro hAll
      exact ⟨fun j hj => hAll j (by omega), hAll t (Nat.lt_succ_self t)⟩

theorem inhabited_polyPacHighProb_growingHorizon {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (hitAll : hit.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (family : PolyWorldClass piface)
      (horizon : ℚ → ℕ)
      (Goal : (δ : ℚ) → (index : family.Index) →
        (ℕ → (family.world index).State × PolyAction piface) → Prop)
      (withinHorizon : ∀ (δ : ℚ) (index : family.Index)
        (tr₁ tr₂ : ℕ → (family.world index).State × PolyAction piface),
        (∀ t, t ≤ horizon δ → tr₁ t = tr₂ t) → Goal δ index tr₁ → Goal δ index tr₂)
      (sameWorld : ∀ (δ : ℚ) (first second : family.Index)
        (hw : family.world first = family.world second),
        hw ▸ family.start first = family.start second →
        ∀ trace : ℕ → (family.world first).State × PolyAction piface,
          Goal δ first trace → Goal δ second (hw ▸ trace))
      (maxFailBound : ℚ)
      (Seed : ℚ → Type)
      (dist : ∀ δ, 0 < δ → δ ≤ maxFailBound → SeedDist (Seed δ))
      (Within : ℚ → PolyAgent piface → Prop)
      (cutoff freezeWindow : ℚ → ℕ)
      (publicSolvers : (δ : ℚ) → PolyPublicSolverClass piface (Within δ))
      (constituents : PolyUncomposedConstituents piface)
      (naiveWiring : (δ : ℚ) → PolySoundNaiveWiring piface (Within δ) constituents)
      (candidate : ∀ δ, SeededPolyAgent (Seed δ) piface),
      PolyPacHighProbResult .monolithicTrackB family horizon Goal withinHorizon sameWorld
        maxFailBound Seed dist Within cutoff freezeWindow false
        publicSolvers constituents naiveWiring candidate ∧
      (∀ N : ℕ, ∃ δ : ℚ, 0 < δ ∧ δ ≤ maxFailBound ∧ N ≤ horizon δ) ∧
      (∀ (δ : ℚ), 0 < δ → δ ≤ maxFailBound → ∀ (det : PolyAgent piface),
        ∃ i : family.Index,
          ¬ Goal δ i (polyTraceOf (family.world i) det (family.start i))) := by
  let family := polyPacTrapClass two quiet hit
  let horizon : ℚ → ℕ := fun δ => polyPacTrapLen δ + 3
  let cutoff : ℚ → ℕ := polyPacTrapLen
  let freezeWindow : ℚ → ℕ := fun _ => 0
  let Within : ℚ → PolyAgent piface → Prop := fun _ _ => True
  let Seed : ℚ → Type := fun δ => Fin (2 ^ polyPacTrapLen δ)
  let dist : ∀ δ, 0 < δ → δ ≤ (1 : ℚ) / 4 → SeedDist (Seed δ) :=
    fun δ _ _ => uniformFinDist (2 ^ polyPacTrapLen δ) (Nat.two_pow_pos (polyPacTrapLen δ))
  let Goal : (δ : ℚ) → (index : family.Index) →
      (ℕ → (family.world index).State × PolyAction piface) → Prop :=
    fun δ idx tr =>
      (tr (polyPacTrapLen δ)).1.2 = false ∧
      (tr (polyPacTrapLen δ + 3)).2 =
        polyBitAct two (decide (idx.1 = some (polyPacTrapLen δ + 1)))
  have hBitNe : polyBitAct two false ≠ polyBitAct two true := by
    intro hEq
    have hVal := congrArg Fin.val hEq
    simp [polyBitAct] at hVal
  have hWorldInj : ∀ {i₁ i₂ : Option ℕ × ℕ},
      polyPacTrapWorld two quiet hit i₁ = polyPacTrapWorld two quiet hit i₂ → i₁ = i₂ := by
    intro ⟨c1, tr1⟩ ⟨c2, tr2⟩ hw
    have hStep := eq_of_heq (PolyWorld.mk.inj hw).2.1
    have hPercept := eq_of_heq (PolyWorld.mk.inj hw).2.2
    have hTrEq : tr1 = tr2 := by
      refine Nat.eq_of_testBit_eq fun t => ?_
      have hEv := congrArg Prod.snd (congrFun (congrFun hStep (t, true)) (polyBitAct two true))
      cases hb1 : tr1.testBit t <;> cases hb2 : tr2.testBit t
      · rfl
      · exfalso
        simp [polyBitAct, hb1, hb2] at hEv
      · exfalso
        simp [polyBitAct, hb1, hb2] at hEv
      · rfl
    have hCEq : c1 = c2 := by
      cases c1 with
      | none =>
        cases c2 with
        | none => rfl
        | some b =>
          have hEv := congrArg isHit (congrFun hPercept (b, true))
          simp [quietFalse, hitTrue] at hEv
      | some a =>
        cases c2 with
        | none =>
          have hEv := congrArg isHit (congrFun hPercept (a, true))
          simp [quietFalse, hitTrue] at hEv
        | some b =>
          by_cases hab : a = b
          · rw [hab]
          · have hEv := congrArg isHit (congrFun hPercept (a, true))
            have hba : b ≠ a := Ne.symm hab
            simp [hba, quietFalse, hitTrue] at hEv
    exact Prod.ext hCEq hTrEq
  let solver0 : PolyAgent piface := polyConstZeroAgentF2
  have hSolverFree : PolyExperienceFree solver0 := ⟨id, fun _ _ => rfl⟩
  let publicSolvers : (δ : ℚ) → PolyPublicSolverClass piface (Within δ) := fun _ =>
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => solver0
      within := fun _ _ => trivial }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring : (δ : ℚ) → PolySoundNaiveWiring piface (Within δ) constituents := fun _ =>
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => solver0
      within := fun _ _ => trivial }
  let candidate : ∀ δ, SeededPolyAgent (Seed δ) piface := fun δ =>
    ⟨fun s => polyPacTrapLearner two isHit (polyPacTrapLen δ) s⟩
  have hCandReadout : ∀ (δ : ℚ) (s : Seed δ) (idx : Option ℕ × ℕ),
      (polyTraceOf (polyPacTrapWorld two quiet hit idx) ((candidate δ).agent s) (0, true)
        (polyPacTrapLen δ + 3)).2 =
        polyBitAct two (decide (idx.1 = some (polyPacTrapLen δ + 1))) := by
    intro δ s idx
    have hMem := polyPacTrapLearner_mem two quiet hit isHit quietFalse hitTrue
      (polyPacTrapLen δ) s idx (polyPacTrapLen δ + 3) le_rfl
    have hAvail : (PolyKernel.perceptAt (polyPacTrapWorld two quiet hit idx)
        (polyPacTrapLearner two isHit (polyPacTrapLen δ) s) (0, true)
        (polyPacTrapLen δ + 3)).available = ActionMask.all piface.maxActions := by
      rw [polyPacTrapWorld_percept_eq]
      split_ifs <;> assumption
    change ((polyPacTrapLearner two isHit (polyPacTrapLen δ) s).act
      (PolyKernel.memoryAt (polyPacTrapWorld two quiet hit idx)
        (polyPacTrapLearner two isHit (polyPacTrapLen δ) s) (0, true) (polyPacTrapLen δ + 3))
      (PolyKernel.perceptAt (polyPacTrapWorld two quiet hit idx)
        (polyPacTrapLearner two isHit (polyPacTrapLen δ) s) (0, true)
        (polyPacTrapLen δ + 3))).1 = _
    rw [hMem]
    have hNotLt : ¬ polyPacTrapLen δ + 3 < polyPacTrapLen δ := by omega
    have hGt : polyPacTrapLen δ + 1 < polyPacTrapLen δ + 3 := by omega
    generalize PolyKernel.perceptAt (polyPacTrapWorld two quiet hit idx)
        (polyPacTrapLearner two isHit (polyPacTrapLen δ) s) (0, true)
        (polyPacTrapLen δ + 3) = p at hAvail ⊢
    dsimp only [polyPacTrapLearner]
    rw [hAvail, safePolyAct_all, ite_eq_right hNotLt, ite_eq_left rfl, ite_eq_left hGt]
  have hCandFailIff : ∀ (δ : ℚ) (idx : Option ℕ × ℕ) (s : Seed δ),
      ¬ Goal δ idx (polyTraceOf (polyPacTrapWorld two quiet hit idx)
          ((candidate δ).agent s) (0, true)) ↔
        s = ⟨idx.2 % 2 ^ polyPacTrapLen δ, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
    intro δ idx s
    have hRead := hCandReadout δ s idx
    have hTrap := polyPacTrapLearner_trapState two quiet hit quietAll hitAll isHit quietFalse
      hitTrue (polyPacTrapLen δ) s idx (polyPacTrapLen δ) le_rfl
    have hMod := polyTestBit_eq_iff_eq_mod_two_pow (k := polyPacTrapLen δ) (b := idx.2) s.isLt
    constructor
    · intro hFail
      have hNotF : (polyTraceOf (polyPacTrapWorld two quiet hit idx)
          ((candidate δ).agent s) (0, true) (polyPacTrapLen δ)).1.2 ≠ false :=
        fun hF => hFail ⟨hF, hRead⟩
      have hTrue : (PolyKernel.stateAt (polyPacTrapWorld two quiet hit idx)
          (polyPacTrapLearner two isHit (polyPacTrapLen δ) s) (0, true)
          (polyPacTrapLen δ)).2 = true := by
        cases hB : (PolyKernel.stateAt (polyPacTrapWorld two quiet hit idx)
            (polyPacTrapLearner two isHit (polyPacTrapLen δ) s) (0, true)
            (polyPacTrapLen δ)).2
        · exact False.elim (hNotF hB)
        · rfl
      exact Fin.ext (hMod.mp (hTrap.mp hTrue))
    · intro hEq hMet
      have hTrue : (PolyKernel.stateAt (polyPacTrapWorld two quiet hit idx)
          (polyPacTrapLearner two isHit (polyPacTrapLen δ) s) (0, true)
          (polyPacTrapLen δ)).2 = true :=
        hTrap.mpr (hMod.mpr (congrArg Fin.val hEq))
      have hFalse : (PolyKernel.stateAt (polyPacTrapWorld two quiet hit idx)
          (polyPacTrapLearner two isHit (polyPacTrapLen δ) s) (0, true)
          (polyPacTrapLen δ)).2 = false :=
        hMet.1
      rw [hTrue] at hFalse
      exact Bool.noConfusion hFalse
  have hRivalFailsPair : ∀ (δ : ℚ) (rival : PolyAgent piface),
      IsPolyActiveRival .monolithicTrackB family (Within δ) (cutoff δ) (freezeWindow δ) false
        (publicSolvers δ) constituents (naiveWiring δ) rival →
      ¬ Goal δ (none, 0) (polyTraceOf (polyPacTrapWorld two quiet hit (none, 0)) rival (0, true)) ∨
      ¬ Goal δ (some (polyPacTrapLen δ + 1), 0)
          (polyTraceOf (polyPacTrapWorld two quiet hit (some (polyPacTrapLen δ + 1), 0))
            rival (0, true)) := by
    intro δ rival hRiv
    let k := polyPacTrapLen δ
    let w0 := polyPacTrapWorld two quiet hit (none, 0)
    let w1 := polyPacTrapWorld two quiet hit (some (k + 1), 0)
    have hPer0 : ∀ t, PolyKernel.perceptAt w0 rival (0, true) t = quiet := fun t => by
      rw [polyPacTrapWorld_percept_eq]
      simp
    have hPer1 : ∀ t, t ≠ k + 1 → PolyKernel.perceptAt w1 rival (0, true) t = quiet :=
      fun t hne => by
        rw [polyPacTrapWorld_percept_eq]
        have hNeOpt : some (k + 1) ≠ some t := fun h => hne (Option.some.inj h).symm
        simp [hNeOpt]
    have hActEqFails :
        PolyKernel.actionAt w0 rival (0, true) (k + 3) =
          PolyKernel.actionAt w1 rival (0, true) (k + 3) →
        ¬ Goal δ (none, 0) (polyTraceOf w0 rival (0, true)) ∨
        ¬ Goal δ (some (k + 1), 0) (polyTraceOf w1 rival (0, true)) := by
      intro hEq
      by_cases h0 : Goal δ (none, 0) (polyTraceOf w0 rival (0, true))
      · right
        intro h1
        have hA0 : PolyKernel.actionAt w0 rival (0, true) (k + 3) = polyBitAct two false := by
          simpa [Goal, k, polyTraceOf] using h0.2
        have hA1 : PolyKernel.actionAt w1 rival (0, true) (k + 3) = polyBitAct two true := by
          simpa [Goal, k, polyTraceOf] using h1.2
        exact hBitNe (hA0.symm.trans (hEq.trans hA1))
      · exact Or.inl h0
    have hFreeFails : ∀ (a : PolyAgent piface), PolyExperienceFree a →
        PolyKernel.actionAt w0 a (0, true) (k + 3) = PolyKernel.actionAt w1 a (0, true) (k + 3) :=
      by
        rintro a ⟨adv, hLaw⟩
        have hMemEq : ∀ t,
            PolyKernel.memoryAt w0 a (0, true) t = PolyKernel.memoryAt w1 a (0, true) t := by
          intro t
          induction t with
          | zero => rfl
          | succ t ih =>
            change (a.act (PolyKernel.memoryAt w0 a (0, true) t) _).2 =
              (a.act (PolyKernel.memoryAt w1 a (0, true) t) _).2
            rw [hLaw, hLaw, ih]
        change (a.act (PolyKernel.memoryAt w0 a (0, true) (k + 3))
            (PolyKernel.perceptAt w0 a (0, true) (k + 3))).1 =
          (a.act (PolyKernel.memoryAt w1 a (0, true) (k + 3))
            (PolyKernel.perceptAt w1 a (0, true) (k + 3))).1
        rw [hMemEq (k + 3), polyPacTrapWorld_percept_eq, polyPacTrapWorld_percept_eq]
        have hNeOpt : some (k + 1) ≠ some (k + 3) := fun h => by
          have := Option.some.inj h
          omega
        simp [hNeOpt]
    rcases hRiv with hFree | ⟨rule, hReact⟩ | ⟨hFalse, _⟩ | hExt |
        ⟨_, _, rfl⟩ | ⟨hScope, _⟩ | ⟨hScope, _⟩ | ⟨hScope, _⟩
    · exact hActEqFails (hFreeFails rival hFree)
    · refine hActEqFails ?_
      change (rival.act _ (PolyKernel.perceptAt w0 rival (0, true) (k + 3))).1 =
        (rival.act _ (PolyKernel.perceptAt w1 rival (0, true) (k + 3))).1
      rw [hReact, hReact, hPer0 (k + 3), hPer1 (k + 3) (by omega)]
    · exact Bool.noConfusion hFalse
    · obtain ⟨w, hw, hFroz⟩ := hExt.freezesWithWindowOnClass family
      have hW0 : w = 0 := Nat.eq_zero_of_le_zero hw
      subst hW0
      refine hActEqFails ?_
      have hMemEq : ∀ t, t ≤ k →
          PolyKernel.memoryAt w0 rival (0, true) t = PolyKernel.memoryAt w1 rival (0, true) t := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t ih =>
          change (rival.act (PolyKernel.memoryAt w0 rival (0, true) t)
              (PolyKernel.perceptAt w0 rival (0, true) t)).2 =
            (rival.act (PolyKernel.memoryAt w1 rival (0, true) t)
              (PolyKernel.perceptAt w1 rival (0, true) t)).2
          rw [ih (by omega), hPer0 t, hPer1 t (by omega)]
      refine (hFroz (none, 0)).actionAt_eq_of_recent_eq (later := 3) (hMemEq k le_rfl)
        fun j hle hwin => ?_
      have hj : j = 3 := by omega
      subst hj
      change PolyKernel.perceptAt w0 rival (0, true) (k + 3) =
        PolyKernel.perceptAt w1 rival (0, true) (k + 3)
      rw [hPer0 (k + 3), hPer1 (k + 3) (by omega)]
    · exact hActEqFails (hFreeFails solver0 hSolverFree)
    · exact Frame2Scope.noConfusion hScope
    · exact Frame2Scope.noConfusion hScope
    · exact Frame2Scope.noConfusion hScope
  refine ⟨family, horizon, Goal,
    fun δ _ tr₁ tr₂ hEq hG => by
      dsimp only [Goal, horizon] at hEq hG ⊢
      rw [← hEq (polyPacTrapLen δ) (by omega), ← hEq (polyPacTrapLen δ + 3) le_rfl]
      exact hG,
    fun δ first second hw _ _ hG => by
      have hEq := hWorldInj hw
      subst hEq
      exact hG,
    (1 : ℚ) / 4, Seed, dist, Within, cutoff, freezeWindow,
    publicSolvers, constituents, naiveWiring, candidate,
    { maxFailBoundPos := quarter_bounds.1
      maxFailBoundLtOne := quarter_bounds.2.2
      cutoffPos := fun δ _ _ => polyPacTrapLen_pos δ
      atDelta := fun δ hPos hLe => by
        have hLtHalf : δ < (1 : ℚ) / 2 := lt_of_le_of_lt hLe quarter_bounds.2.1
        exact
          { cutoffPos := polyPacTrapLen_pos δ
            beforeHorizon := by change polyPacTrapLen δ < polyPacTrapLen δ + 3; omega
            candidateMeets := fun idx => by
              dsimp only [dist, family, polyPacTrapClass]
              rw [uniformFinDist_failProb_eq_singleton (Nat.two_pow_pos (polyPacTrapLen δ))
                ⟨idx.2 % 2 ^ polyPacTrapLen δ, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ _
                (hCandFailIff δ idx)]
              exact inv_two_pow_polyPacTrapLen_le hPos
            candidateWithin := fun _ => trivial
            beatsUnionRivalMixture := fun _ rivalDist rival hMix hMet => by
              have h0 := hMet (none, 0)
              have h1 := hMet (some (polyPacTrapLen δ + 1), 0)
              have hOneLe : (1 : ℚ) ≤ δ + δ := by
                have hMono := rivalDist.failProb_mono fun s hs (_ : True) =>
                  hRivalFailsPair δ (rival.agent s) (hMix s hs)
                exact rivalDist.failProb_univ.symm.trans_le
                  (hMono.trans ((rivalDist.failProb_union_le _ _).trans (add_le_add h0 h1)))
              have hSumLt : δ + δ < 1 := by
                have hAdd := add_lt_add hLtHalf hLtHalf
                have hHalfSum : (1 : ℚ) / 2 + (1 : ℚ) / 2 = 1 := add_halves (1 : ℚ)
                rwa [hHalfSum] at hAdd
              exact not_lt_of_ge hOneLe hSumLt
            constituentsDistinct := fun h => Frame2Scope.noConfusion h
            naiveWiringCovers := fun h => Frame2Scope.noConfusion h
            nonDecomposable := fun h => Frame2Scope.noConfusion h
            nonFactorized := fun h => Frame2Scope.noConfusion h } },
    fun N => ?_,
    fun δ _ _ det => ?_⟩
  · let q : ℕ := 2 ^ (N + 2)
    have hQPosN : 0 < q := Nat.two_pow_pos (N + 2)
    let δ : ℚ := ⟨1, q, Nat.ne_of_gt hQPosN, Nat.coprime_one_left q⟩
    have hDeltaEq : δ = (1 : ℚ) / (q : ℚ) := by
      rw [← Rat.num_div_den δ]
      simp [δ]
    have hQPos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hQPosN
    have hDeltaPos : 0 < δ := by
      rw [hDeltaEq]
      exact div_pos zero_lt_one hQPos
    have hFourLeQ : (4 : ℚ) ≤ (q : ℚ) := by
      have h4 : 4 ≤ q := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ N + 2)
      exact_mod_cast h4
    have hDeltaLe : δ ≤ (1 : ℚ) / 4 := by
      rw [hDeltaEq, div_le_iff₀ hQPos]
      have h4Pos : (0 : ℚ) < 4 := by exact_mod_cast (by decide : (0 : ℕ) < 4)
      exact (div_mul_cancel₀ (1 : ℚ) (ne_of_gt h4Pos)).symm.trans_le
        (mul_le_mul_of_nonneg_left hFourLeQ (le_of_lt quarter_bounds.1))
    refine ⟨δ, hDeltaPos, hDeltaLe, ?_⟩
    have hLog : Nat.log 2 q = N + 2 := Nat.log_pow (by decide : 1 < 2) (N + 2)
    change N ≤ Nat.log 2 q + 1 + 3
    rw [hLog]
    omega
  · let k := polyPacTrapLen δ
    let bad : ℕ := polyPacBitsNat
      (fun j =>
        (PolyKernel.actionAt (polyPacTrapWorld two quiet hit (none, 0)) det (0, true) j).val == 1)
      k
    refine ⟨(none, bad), ?_⟩
    have hMemEq : ∀ t,
        PolyKernel.memoryAt (polyPacTrapWorld two quiet hit (none, bad)) det (0, true) t =
          PolyKernel.memoryAt (polyPacTrapWorld two quiet hit (none, 0)) det (0, true) t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        change (det.act
            (PolyKernel.memoryAt (polyPacTrapWorld two quiet hit (none, bad)) det (0, true) t)
            (PolyKernel.perceptAt
              (polyPacTrapWorld two quiet hit (none, bad)) det (0, true) t)).2 =
          (det.act
            (PolyKernel.memoryAt (polyPacTrapWorld two quiet hit (none, 0)) det (0, true) t)
            (PolyKernel.perceptAt
              (polyPacTrapWorld two quiet hit (none, 0)) det (0, true) t)).2
        rw [ih, polyPacTrapWorld_percept_eq, polyPacTrapWorld_percept_eq]
    have hActEq : ∀ t,
        PolyKernel.actionAt (polyPacTrapWorld two quiet hit (none, bad)) det (0, true) t =
          PolyKernel.actionAt (polyPacTrapWorld two quiet hit (none, 0)) det (0, true) t := by
      intro t
      change (det.act
          (PolyKernel.memoryAt (polyPacTrapWorld two quiet hit (none, bad)) det (0, true) t)
          (PolyKernel.perceptAt
            (polyPacTrapWorld two quiet hit (none, bad)) det (0, true) t)).1 =
        (det.act
          (PolyKernel.memoryAt (polyPacTrapWorld two quiet hit (none, 0)) det (0, true) t)
          (PolyKernel.perceptAt
            (polyPacTrapWorld two quiet hit (none, 0)) det (0, true) t)).1
      rw [hMemEq t, polyPacTrapWorld_percept_eq, polyPacTrapWorld_percept_eq]
    have hTrapTrue : ∀ t, t ≤ k →
        (PolyKernel.stateAt (polyPacTrapWorld two quiet hit (none, bad)) det (0, true) t).2 =
          true := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        have hFst := polyPacTrapWorld_state_fst two quiet hit (none, bad) det t
        change ((PolyKernel.stateAt (polyPacTrapWorld two quiet hit (none, bad)) det (0, true) t).2
          && decide (((PolyKernel.actionAt
              (polyPacTrapWorld two quiet hit (none, bad)) det (0, true) t).val == 1) =
            bad.testBit (PolyKernel.stateAt
              (polyPacTrapWorld two quiet hit (none, bad)) det (0, true) t).1)) = true
        rw [ih (by omega), hFst, hActEq t, polyPacBitsNat_testBit _ k t (by omega)]
        simp
    intro hMet
    have hTrue := hTrapTrue k le_rfl
    have hFalse : (PolyKernel.stateAt (polyPacTrapWorld two quiet hit (none, bad))
        det (0, true) k).2 = false := hMet.1
    rw [hTrue] at hFalse
    exact Bool.noConfusion hFalse

end AcornVerif.Frame2
