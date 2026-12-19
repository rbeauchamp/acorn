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

private theorem polyLoop_0 {piface : PolyInterface} (w : PolyWorld piface) (a : PolyAgent piface)
    (s : w.State) : PolyKernel.loop w a s 0 = (s, a.initial) := rfl

private theorem polyLoop_step {piface : PolyInterface} {w : PolyWorld piface} {a : PolyAgent piface}
    {s : w.State} {t : ℕ} {p q : w.State × a.Memory}
    (hPrev : PolyKernel.loop w a s t = p) (hStep : PolyKernel.interact w a p = q) :
    PolyKernel.loop w a s (t + 1) = q :=
  (congrArg (PolyKernel.interact w a) hPrev).trans hStep

private theorem polyStateAt_step {piface : PolyInterface} (w : PolyWorld piface)
    (a : PolyAgent piface) (s : w.State) (t : ℕ) :
    PolyKernel.stateAt w a s (t + 1) =
      w.step (PolyKernel.stateAt w a s t) (PolyKernel.actionAt w a s t) := rfl

private theorem polyMemoryAt_step {piface : PolyInterface} (w : PolyWorld piface)
    (a : PolyAgent piface) (s : w.State) (t : ℕ) :
    PolyKernel.memoryAt w a s (t + 1) =
      (a.act (PolyKernel.memoryAt w a s t) (PolyKernel.perceptAt w a s t)).2 := rfl

private theorem polyActionAt_of_loop {piface : PolyInterface} {w : PolyWorld piface}
    {a : PolyAgent piface} {s : w.State} {t : ℕ} {st : w.State} {mem : a.Memory}
    (h : PolyKernel.loop w a s t = (st, mem)) :
    PolyKernel.actionAt w a s t = (a.act mem (w.percept st)).1 := by
  unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
  rw [h]

private theorem polyTwoPhase_state5_snd {piface : PolyInterface}
    (quiet hit : PolyPercept piface) (secret : Bool) (a : PolyAgent piface) :
    (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) a (0, false) 5).2 =
      decide ((PolyKernel.actionAt (polyTwoPhaseWorld quiet hit secret) a (0, false) 4).val =
        if secret then 1 else 0) :=
  (congrArg Prod.snd
    (polyStateAt_step (polyTwoPhaseWorld quiet hit secret) a (0, false) 4)).trans
    (by rw [(polyTwoPhase_state_even quiet hit secret a).2]; rfl)

theorem polyParallelChannelFactorization_inhabited :
    ∃ (piface : PolyInterface) (task : PolyTask piface)
      (constituents : PolyUncomposedConstituents piface)
      (split : PolyParallelChannelFactorization task constituents),
      piface.maxActions.word.toNat = 4 ∧
      (∀ c, PolyDeterministicFails task (constituents.agent c)) ∧
      PolyMeetsSingle task split.parallelProduct ∧
      ∃ h0 : 0 < split.k, ∃ h1 : 1 < split.k,
        (∃ a b, split.actProj ⟨0, h0⟩ a ≠ split.actProj ⟨0, h0⟩ b) ∧
        (∃ a b, split.actProj ⟨1, h1⟩ a ≠ split.actProj ⟨1, h1⟩ b) :=
  let piface : PolyInterface :=
    { maxActions := ⟨4, Nat.zero_lt_succ 3⟩, maxTokens := 0, maxScalars := 0, signalCount := 0 }
  let percept0 : PolyPercept piface :=
    { obs := ⟨[], by decide, #v[], #v[]⟩, available := ActionMask.all piface.maxActions,
      reward := .zero, signals := #v[] }
  let world0 : PolyWorld piface :=
    { State := Bool × Bool
      step s a := (s.1 || decide (a.val / 2 = 1), s.2 || decide (a.val % 2 = 1))
      percept _ := percept0 }
  let task : PolyTask piface :=
    { family := ⟨Unit, fun _ => world0, fun _ => (false, false)⟩
      horizon := 1
      Goal _ tr := (tr 1).1.1 = true ∧ (tr 1).1.2 = true
      withinHorizon _ _ _ hEq h := hEq 1 le_rfl ▸ h
      sameWorld := fun ⟨⟩ ⟨⟩ _ _ _ h => h }
  let mkConstAgent (choice : PolyAction piface) : PolyAgent piface :=
    { Memory := Unit, initial := ()
      act _ p := (safePolyAct p.available choice, ())
      legal _ p := safePolyAct_legal p.available choice }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Fin 2
      agent j := if j.val = 0 then mkConstAgent ⟨2, by decide⟩ else mkConstAgent ⟨1, by decide⟩ }
  let rawCombine (acts : Fin 2 → Bool) : PolyAction piface :=
    ⟨(if acts 0 then 2 else 0) + (if acts 1 then 1 else 0),
      by cases acts 0 <;> cases acts 1 <;> decide⟩
  let actProj (j : Fin 2) (a : PolyAction piface) : Bool :=
    if j.val = 0 then decide (a.val / 2 = 1) else decide (a.val % 2 = 1)
  have hProjRaw (acts : Fin 2 → Bool) : ∀ j : Fin 2, actProj j (rawCombine acts) = acts j
    | ⟨0, _⟩ => rawBits_div2 (acts 0) (acts 1)
    | ⟨1, _⟩ => rawBits_mod2 (acts 0) (acts 1)
  let split : PolyParallelChannelFactorization task constituents :=
    { k := 2, splitHorizon := 1, includeTerminalAct := false, member := id
      AdmissibleAct := fun _ _ _ _ => True
      ActChan := fun _ => Bool
      actProj := actProj
      combine := fun mask acts => safePolyAct mask (rawCombine acts)
      combineLegal := fun mask acts => safePolyAct_legal mask (rawCombine acts)
      StateChan := fun _ _ => Bool
      stateProj := fun j _ s => if j.val = 0 then s.1 else s.2
      stepChan := fun _ _ s a => s || a
      constituentAdmissible := fun _ _ _ _ => trivial
      jointRealizable := fun i t _ _ _ _ =>
        let acts : Fin 2 → Bool := fun j =>
          actProj j (PolyKernel.actionAt (task.family.world i) (constituents.agent j)
            (task.family.start i) t)
        ⟨rawCombine acts, ActionMask.all_legal (iface := piface) (rawCombine acts),
          trivial, hProjRaw acts⟩
      combineAdmissible := fun _ _ _ _ _ _ _ => trivial
      actProj_combine := fun _ _ _ _ _ acts _ j =>
        (congrArg (actProj j) (safePolyAct_all (rawCombine acts))).trans (hProjRaw acts j)
      nonInterfering := fun ⟨jv, hj⟩ _ _ _ _ _ _ _ _ => match jv, hj with
        | 0, _ => rfl | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ => True
      memEquiv_init := fun _ _ => trivial
      channelLocal := fun ⟨jv, hj⟩ => match jv, hj with
        | 0, _ => fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ => trivial⟩
        | 1, _ => fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∧ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ _ _ h => h
      constituentsSolve := fun _ =>
        ⟨(congrArg (fun a => (world0.step (false, false) a).1)
            (safePolyAct_all ⟨2, by decide⟩)).trans (by decide),
         (congrArg (fun a => (world0.step (false, false) a).2)
            (safePolyAct_all ⟨1, by decide⟩)).trans (by decide)⟩ }
  ⟨piface, task, constituents, split, rfl,
    fun ⟨cv, hc⟩ => match cv, hc with
      | 0, _ => ⟨(), fun h =>
          have hF : (world0.step (false, false) ⟨2, by decide⟩).2 = false := by decide
          Bool.noConfusion (hF.symm.trans
            ((congrArg (fun a => (world0.step (false, false) a).2)
              (safePolyAct_all ⟨2, by decide⟩)).symm.trans h.2))⟩
      | 1, _ => ⟨(), fun h =>
          have hF : (world0.step (false, false) ⟨1, by decide⟩).1 = false := by decide
          Bool.noConfusion (hF.symm.trans
            ((congrArg (fun a => (world0.step (false, false) a).1)
              (safePolyAct_all ⟨1, by decide⟩)).symm.trans h.1))⟩,
    split.parallelProduct_meets, Nat.zero_lt_two, Nat.one_lt_two,
    ⟨⟨0, by decide⟩, ⟨2, by decide⟩, (by decide : decide (0 / 2 = 1) ≠ decide (2 / 2 = 1))⟩,
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, (by decide : decide (0 % 2 = 1) ≠ decide (1 % 2 = 1))⟩⟩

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
    have hEval := congrArg Prod.snd
      (congrFun (congrFun hStep (2, false)) ⟨0, piface.maxActions.positive⟩)
    exact Bool.noConfusion hEval
  · exfalso
    have hStep : (polyTwoPhaseWorld quiet hit true).step =
        (polyTwoPhaseWorld quiet hit false).step := eq_of_heq (polyWorld_step_heq_f2 hw)
    have hEval := congrArg Prod.snd
      (congrFun (congrFun hStep (2, false)) ⟨0, piface.maxActions.positive⟩)
    exact Bool.noConfusion hEval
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
    have hk : k = 2 := Nat.le_antisymm hle hwin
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
  exact Nat.zero_ne_one (h0.symm.trans h1)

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
    have h5 : 5 ≤ h := Nat.le_trans (by decide : 5 ≤ 6) hMin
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
  set w := polyTwoPhaseWorld quiet hit secret
  set a := polyTwoBitLearner two isHit
  have hAct : ∀ b : Bool, (a.act (false, b) quiet).1 = polyBitAct two b := fun b => by
    dsimp only [a, polyTwoBitLearner]
    rw [quietAll]
    exact ite_eq_left (ActionMask.all_legal (iface := piface) (polyBitAct two b))
  have h1 : PolyKernel.loop w a (0, false) 1 = ((1, false), (true, false)) := rfl
  have h2 : PolyKernel.loop w a (0, false) 2 = ((2, false), (false, true)) :=
    polyLoop_step (t := 1) h1 (by
      change ((2, false), (false, if isHit quiet then false else true)) = _
      rw [quietFalse]; rfl)
  have h3 : PolyKernel.loop w a (0, false) 3 = ((3, secret), (true, true)) :=
    polyLoop_step (t := 2) h2 (by
      change ((3, decide ((a.act (false, true) quiet).1.val = if secret then 1 else 0)),
        (true, true)) = _
      rw [hAct true]
      cases secret <;> rfl)
  have h4 : PolyKernel.loop w a (0, false) 4 = ((4, false), (false, secret)) :=
    polyLoop_step (t := 3) h3 (by
      change ((4, false), (false, if isHit (if secret then hit else quiet) then true else false)) =
        _
      cases secret
      · change ((4, false), (false, if isHit quiet then true else false)) = _
        rw [quietFalse]; rfl
      · change ((4, false), (false, if isHit hit then true else false)) = _
        rw [hitTrue]; rfl)
  have h5 : PolyKernel.loop w a (0, false) 5 = ((5, true), (true, secret)) :=
    polyLoop_step (t := 4) h4 (by
      change ((5, decide ((a.act (false, secret) quiet).1.val = if secret then 1 else 0)),
        (true, secret)) = _
      rw [hAct secret]
      cases secret <;> rfl)
  unfold PolyKernel.stateAt
  rw [h5]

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
    have hStep := polyTwoPhase_state5_snd quiet hit secret (polyConstBitAgentF2 two b)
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
      simp only [ActionMask.all, piface.maxActions.positive, ↓reduceDIte,
        Vector.getElem_replicate, ↓reduceIte]
    dsimp only [ActionMask.firstLegal]
    rw [hFind]
  have hConstF : task.Goal false
      (polyTraceOf (polyTwoPhaseWorld quiet hit false) (halfFail.agent true) (0, false)) := by
    have hS4 := (polyTwoPhase_state_even quiet hit false polyConstZeroAgentF2).2
    have hStep := polyTwoPhase_state5_snd quiet hit false polyConstZeroAgentF2
    have hAct : (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false)
        polyConstZeroAgentF2 (0, false) 4).val = 0 := by
      unfold PolyKernel.actionAt PolyKernel.perceptAt
      rw [hS4]
      change quiet.available.firstLegal.val = 0
      rw [quietAll]
      exact hFirstLegalAll
    exact hStep.trans (by rw [hAct]; rfl)
  have hBadT : ¬ task.Goal true
      (polyTraceOf (polyTwoPhaseWorld quiet hit true) (halfFail.agent true) (0, false)) := by
    have hS4 := (polyTwoPhase_state_even quiet hit true polyConstZeroAgentF2).2
    have hStep := polyTwoPhase_state5_snd quiet hit true polyConstZeroAgentF2
    have hAct : (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true)
        polyConstZeroAgentF2 (0, false) 4).val = 0 := by
      unfold PolyKernel.actionAt PolyKernel.perceptAt
      rw [hS4]
      change quiet.available.firstLegal.val = 0
      rw [quietAll]
      exact hFirstLegalAll
    intro hMet
    have hEq : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true)
        polyConstZeroAgentF2 (0, false) 5).2 = true := hMet
    rw [hStep, hAct] at hEq
    exact Bool.noConfusion hEq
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
      ¬ PolyNonFactorizedOver task constituents :=
  let piface : PolyInterface :=
    { maxActions := ⟨5, Nat.zero_lt_succ 4⟩, maxTokens := 0, maxScalars := 0, signalCount := 0 }
  let mask4 : ActionMask piface.maxActions :=
    { allowed := #v[true, true, true, true, false], nonempty := ⟨⟨0, by decide⟩, by decide⟩ }
  let maskDead : ActionMask piface.maxActions :=
    { allowed := #v[false, true, true, false, false], nonempty := ⟨⟨1, by decide⟩, by decide⟩ }
  let percept4 : PolyPercept piface :=
    { obs := ⟨[], by decide, #v[], #v[]⟩, available := mask4, reward := .zero, signals := #v[] }
  let perceptDead : PolyPercept piface :=
    { obs := ⟨[], by decide, #v[], #v[]⟩, available := maskDead, reward := .zero, signals := #v[] }
  let world0 : PolyWorld piface :=
    { State := Option (Bool × Bool)
      step s a := match s with
        | none => none
        | some (b0, b1) =>
          if a.val = 4 then some (b1, b0)
          else some (b0 || decide (a.val / 2 = 1), b1 || decide (a.val % 2 = 1))
      percept | none => perceptDead | some _ => percept4 }
  have hReachSome : ∀ n s,
      PolyReachableWithin world0 (some (false, false)) n s → ∃ b, s = some b := fun _ _ h => by
    induction h with
    | here => exact ⟨(false, false), rfl⟩
    | next _ a _ ih =>
      obtain ⟨⟨b0, b1⟩, rfl⟩ := ih
      by_cases h4 : a.val = 4
      · exact ⟨(b1, b0), ite_eq_left h4⟩
      · exact ⟨(b0 || decide (a.val / 2 = 1), b1 || decide (a.val % 2 = 1)), ite_eq_right h4⟩
  have hLegalNe4 (b : Bool × Bool) (a : PolyAction piface)
      (hLeg : PolyAction.Legal (world0.percept (some b)).available a) (hEq4 : a.val = 4) : False :=
    Bool.noConfusion ((Fin.ext hEq4 : a = (⟨4, by decide⟩ : PolyAction piface)) ▸ hLeg)
  let task : PolyTask piface :=
    { family := ⟨Unit, fun _ => world0, fun _ => some (false, false)⟩
      horizon := 1
      Goal _ tr := (tr 0).1 = some (false, false) ∧ (tr 1).1 = some (true, true)
      withinHorizon _ _ _ hEq h := hEq 0 (by decide) ▸ hEq 1 le_rfl ▸ h
      sameWorld := fun u₁ u₂ _ _ _ h => by cases u₁; cases u₂; exact h }
  let mkConstAgent (choice : PolyAction piface) : PolyAgent piface :=
    { Memory := Unit, initial := ()
      act _ p := (safePolyAct p.available choice, ())
      legal _ p := safePolyAct_legal p.available choice }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Fin 2
      agent j := if j.val = 0 then mkConstAgent ⟨2, by decide⟩ else mkConstAgent ⟨1, by decide⟩ }
  let rawCombine (acts : Fin 2 → Bool) : PolyAction piface :=
    ⟨(if acts 0 then 2 else 0) + (if acts 1 then 1 else 0),
      by cases acts 0 <;> cases acts 1 <;> decide⟩
  let actProj (j : Fin 2) (a : PolyAction piface) : Bool :=
    if j.val = 0 then decide (a.val / 2 = 1) else decide (a.val % 2 = 1)
  have hProjRaw (acts : Fin 2 → Bool) : ∀ j : Fin 2, actProj j (rawCombine acts) = acts j
    | ⟨0, _⟩ => rawBits_div2 (acts 0) (acts 1)
    | ⟨1, _⟩ => rawBits_mod2 (acts 0) (acts 1)
  let sProj (j : Fin 2) (_ : Unit) : Option (Bool × Bool) → Bool
    | none => false
    | some (b0, b1) => if j.val = 0 then b0 else b1
  have hMask4All : ∀ b0 b1 : Bool,
      mask4.allowed[(if b0 then 2 else 0) + (if b1 then 1 else 0)]'(by
        cases b0 <;> cases b1 <;> decide) = true
    | false, false => rfl | false, true => rfl | true, false => rfl | true, true => rfl
  let split : PolyParallelChannelFactorization task constituents :=
    { k := 2, splitHorizon := 1, includeTerminalAct := false, member := id
      AdmissibleAct := fun _ _ _ _ => True
      ActChan := fun _ => Bool
      actProj := actProj
      combine := fun mask acts => safePolyAct mask (rawCombine acts)
      combineLegal := fun mask acts => safePolyAct_legal mask (rawCombine acts)
      StateChan := fun _ _ => Bool
      stateProj := sProj
      stepChan := fun _ _ s a => s || a
      constituentAdmissible := fun _ _ _ _ => trivial
      jointRealizable := fun i t _ s hReach _ =>
        (hReachSome t s hReach.toPolyReachableWithin).elim fun _ hS =>
          let acts : Fin 2 → Bool := fun j =>
            actProj j (PolyKernel.actionAt (task.family.world i) (constituents.agent j)
              (task.family.start i) t)
          ⟨rawCombine acts, hS.symm ▸ hMask4All (acts 0) (acts 1), trivial, hProjRaw acts⟩
      combineAdmissible := fun _ _ _ _ _ _ _ => trivial
      actProj_combine := fun _ t _ s hReach acts _ j =>
        (hReachSome t s hReach.toPolyReachableWithin).elim fun _ hS =>
          have hSafe : safePolyAct (world0.percept s).available (rawCombine acts) =
              rawCombine acts :=
            hS.symm ▸ ite_eq_left (hMask4All (acts 0) (acts 1))
          (congrArg (actProj j) hSafe).trans (hProjRaw acts j)
      nonInterfering := fun ⟨jv, hj⟩ _ t _ s hReach a hLeg _ => by
        obtain ⟨⟨b0, b1⟩, rfl⟩ := hReachSome t s hReach.toPolyReachableWithin
        have hSt : world0.step (some (b0, b1)) a =
            some (b0 || decide (a.val / 2 = 1), b1 || decide (a.val % 2 = 1)) :=
          ite_eq_right (hLegalNe4 (b0, b1) a hLeg)
        match jv, hj with
        | 0, _ => exact congrArg (sProj ⟨0, Nat.zero_lt_two⟩ ()) hSt
        | 1, _ => exact congrArg (sProj ⟨1, Nat.one_lt_two⟩ ()) hSt
      MemEquiv := fun _ _ _ _ _ => True
      memEquiv_init := fun _ _ => trivial
      channelLocal := fun ⟨jv, hj⟩ => match jv, hj with
        | 0, _ => fun _ t _ _ _ s₁ s₂ hR₁ hR₂ _ _ =>
            (hReachSome t s₁ hR₁.toPolyReachableWithin).elim fun _ h1 =>
              (hReachSome t s₂ hR₂.toPolyReachableWithin).elim fun _ h2 =>
                h1.symm ▸ h2.symm ▸ ⟨rfl, fun _ => trivial⟩
        | 1, _ => fun _ t _ _ _ s₁ s₂ hR₁ hR₂ _ _ =>
            (hReachSome t s₁ hR₁.toPolyReachableWithin).elim fun _ h1 =>
              (hReachSome t s₂ hR₂.toPolyReachableWithin).elim fun _ h2 =>
                h1.symm ▸ h2.symm ▸ ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∧ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ tr hValid hChans => by
        refine ⟨hValid.1, ?_⟩
        obtain ⟨⟨b0, b1⟩, hS1⟩ := hReachSome 1 (tr 1).1
          (hValid.toPolyValidTraceWithin.reachableWithin le_rfl)
        have h0 : b0 = true := by
          have hc : sProj ⟨0, Nat.zero_lt_two⟩ () (tr 1).1 = true := hChans.1
          rw [hS1] at hc; exact hc
        have h1 : b1 = true := by
          have hc : sProj ⟨1, Nat.one_lt_two⟩ () (tr 1).1 = true := hChans.2
          rw [hS1] at hc; exact hc
        rw [hS1, h0, h1]
      constituentsSolve := fun u => by
        cases u
        refine ⟨?_, ?_⟩
        · change sProj ⟨0, by decide⟩ ()
            (world0.step (some (false, false)) (safePolyAct mask4 ⟨2, by decide⟩)) = true
          have hA : safePolyAct mask4 ⟨2, by decide⟩ = ⟨2, by decide⟩ := rfl
          rw [hA]; dsimp only [sProj, world0]; decide
        · change sProj ⟨1, by decide⟩ ()
            (world0.step (some (false, false)) (safePolyAct mask4 ⟨1, by decide⟩)) = true
          have hA : safePolyAct mask4 ⟨1, by decide⟩ = ⟨1, by decide⟩ := rfl
          rw [hA]; dsimp only [sProj, world0]; decide }
  ⟨piface, task, constituents, fun hNon => hNon ⟨split⟩⟩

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
    · exact ⟨k + 1, b1, b0, Nat.succ_le_succ hk, ite_eq_left hCoup⟩
    · exact ⟨k + 1, b0 || decide (a.val / 2 = 1), b1 || decide (a.val % 2 = 1),
        Nat.succ_le_succ hk, ite_eq_right hCoup⟩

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
    (if p.available.allowed[choice.val]'choice.isLt = true then choice else p.available.firstLegal,
      ())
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
  if mask.allowed[chosen.val]'chosen.isLt = true then chosen else mask.firstLegal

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
    let c := postHorizonRawCombine (fun idx : Fin 2 => if idx.val = 0 then x else y)
    postHorizonMask4.allowed[c.val]'c.isLt = true := by
  cases x <;> cases y <;> decide

private theorem postHorizon_actProj_combine (t : ℕ) (ht : t < 1) (s : postHorizonWorld.State)
    (hReach : PolyReachableWithin postHorizonWorld (some (0, false, false)) t s)
    (j : Fin 2) (acts : Fin 2 → Bool) :
    postHorizonActProj j (postHorizonCombine (postHorizonWorld.percept s).available acts) =
      acts j := by
  obtain ⟨k, b0, b1, hk, rfl⟩ := postHorizon_reachBound t s hReach
  have hkZero : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans hk (Nat.le_of_lt_succ ht))
  subst hkZero
  have hActsEq : acts = (fun idx : Fin 2 => if idx.val = 0 then acts 0 else acts 1) := by
    funext ⟨iv, hi⟩
    match iv, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  have hMask4 : postHorizonMask4.allowed[(postHorizonRawCombine acts).val]'
      (postHorizonRawCombine acts).isLt = true := by
    rw [hActsEq]
    exact postHorizon_mask4_all (acts 0) (acts 1)
  have hComb : postHorizonCombine (postHorizonWorld.percept (some (0, b0, b1))).available acts =
      postHorizonRawCombine acts := ite_eq_left hMask4
  rw [hComb]
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ => exact rawBits_div2 (acts 0) (acts 1)
  | 1, _ => exact rawBits_mod2 (acts 0) (acts 1)

private theorem postHorizon_nonInterfering (j : Fin 2) (t : ℕ) (ht : t < 1)
    (s : postHorizonWorld.State)
    (hReach : PolyReachableWithin postHorizonWorld (some (0, false, false)) t s)
    (a : PolyAction postHorizonPiface)
    (hLeg : PolyAction.Legal (postHorizonWorld.percept s).available a) :
    postHorizonStateProj j () (postHorizonWorld.step s a) =
      (postHorizonStateProj j () s || postHorizonActProj j a) := by
  obtain ⟨k, b0, b1, hk, rfl⟩ := postHorizon_reachBound t s hReach
  have hkZero : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans hk (Nat.le_of_lt_succ ht))
  subst hkZero
  have hNe4 := postHorizon_legalNe4 b0 b1 a hLeg
  have hNotCoup : ¬ (a.val = 4 ∨ 1 ≤ (0 : ℕ)) := not_or.mpr ⟨hNe4, by decide⟩
  have hStep : postHorizonWorld.step (some (0, b0, b1)) a =
      some (1, b0 || decide (a.val / 2 = 1), b1 || decide (a.val % 2 = 1)) :=
    ite_eq_right hNotCoup
  rw [hStep]
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ => rfl
  | 1, _ => rfl

private theorem postHorizon_percept_eq (t : ℕ) (ht : t < 1) (s : postHorizonWorld.State)
    (hReach : PolyReachableWithin postHorizonWorld (some (0, false, false)) t s) :
    postHorizonWorld.percept s = postHorizonPercept4 := by
  obtain ⟨k, b0, b1, hk, rfl⟩ := postHorizon_reachBound t s hReach
  have hkZero : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_trans hk (Nat.le_of_lt_succ ht))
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
          split.stateProj ⟨0, h0⟩ i ((task.family.world i).step s₂ a₀) :=
  let task : PolyTask postHorizonPiface :=
    { family := postHorizonFamily, horizon := 1
      Goal _ tr := (tr 0).1 = some (0, false, false) ∧ ∃ k, (tr 1).1 = some (k, true, true)
      withinHorizon _ _ _ hEq h := hEq 0 (by decide) ▸ hEq 1 le_rfl ▸ h
      sameWorld := fun u₁ u₂ _ _ _ h => by cases u₁; cases u₂; exact h }
  let split : PolyParallelChannelFactorization task postHorizonConstituents :=
    { k := 2, splitHorizon := 1, includeTerminalAct := false, member := id
      AdmissibleAct := fun _ _ _ _ => True
      ActChan := fun _ => Bool
      actProj := postHorizonActProj
      combine := postHorizonCombine
      combineLegal := postHorizon_combineLegal
      StateChan := fun _ _ => Bool
      stateProj := postHorizonStateProj
      stepChan := fun _ _ s a => s || a
      constituentAdmissible := fun _ _ _ _ => trivial
      jointRealizable := fun i t ht s hReach _ =>
        let acts : Fin 2 → Bool := fun j => postHorizonActProj j
          (PolyKernel.actionAt (task.family.world i) (postHorizonConstituents.agent j)
            (task.family.start i) t)
        ⟨postHorizonCombine ((task.family.world i).percept s).available acts,
          postHorizon_combineLegal _ acts, trivial, fun j =>
            postHorizon_actProj_combine t ht s hReach.toPolyReachableWithin j acts⟩
      combineAdmissible := fun _ _ _ _ _ _ _ => trivial
      actProj_combine := fun _ t ht s hReach acts _ j =>
        postHorizon_actProj_combine t ht s hReach.toPolyReachableWithin j acts
      nonInterfering := fun j _ t ht s hReach a hLeg _ =>
        postHorizon_nonInterfering j t ht s hReach.toPolyReachableWithin a hLeg
      MemEquiv := fun _ _ _ _ _ => True
      memEquiv_init := fun _ _ => trivial
      channelLocal := fun ⟨jv, hj⟩ => match jv, hj with
        | 0, _ => fun _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ =>
            ⟨by cases m₁; cases m₂
                exact congrArg (fun p => postHorizonActProj ⟨0, Nat.zero_lt_two⟩
                    ((postHorizonConstituents.agent ⟨0, Nat.zero_lt_two⟩).act () p).1)
                  ((postHorizon_percept_eq t ht s₁ hR₁.toPolyReachableWithin).trans
                    (postHorizon_percept_eq t ht s₂ hR₂.toPolyReachableWithin).symm),
              fun _ => trivial⟩
        | 1, _ => fun _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ =>
            ⟨by cases m₁; cases m₂
                exact congrArg (fun p => postHorizonActProj ⟨1, Nat.one_lt_two⟩
                    ((postHorizonConstituents.agent ⟨1, Nat.one_lt_two⟩).act () p).1)
                  ((postHorizon_percept_eq t ht s₁ hR₁.toPolyReachableWithin).trans
                    (postHorizon_percept_eq t ht s₂ hR₂.toPolyReachableWithin).symm),
              fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∧ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ tr hValid hChans => by
        refine ⟨hValid.1, ?_⟩
        obtain ⟨k, b0, b1, _, hS1⟩ := postHorizon_reachBound 1 (tr 1).1
          (hValid.toPolyValidTraceWithin.reachableWithin le_rfl)
        have h0 : b0 = true := by
          have hc : postHorizonStateProj ⟨0, Nat.zero_lt_two⟩ () (tr 1).1 = true := hChans.1
          rw [hS1] at hc; exact hc
        have h1 : b1 = true := by
          have hc : postHorizonStateProj ⟨1, Nat.one_lt_two⟩ () (tr 1).1 = true := hChans.2
          rw [hS1] at hc; exact hc
        exact ⟨k, by rw [hS1, h0, h1]⟩
      constituentsSolve := fun _ => ⟨postHorizon_const0_step1, postHorizon_const1_step1⟩ }
  by
    obtain ⟨s₁, s₂, a₀, a₁, hR1, hR2, hL0, hL1, hP0, hP1, hNoProd, hEq0, hStepNe⟩ :=
      postHorizon_terminal_separation
    exact ⟨postHorizonPiface, task, postHorizonConstituents, split, rfl,
      fun hNon => hNon ⟨split⟩,
      (), s₁, s₂, a₀, a₁, Nat.zero_lt_two, Nat.one_lt_two, hR1, hR2, hL0, hL1,
      fun a hLeg ⟨ha0, ha1⟩ => hNoProd a hLeg ⟨ha0.trans hP0, ha1.trans hP1⟩, hEq0, hStepNe⟩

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
          split.stateProj ⟨0, h0⟩ i ((family.world i).step s₂ a₀) :=
  let spec : PolyExpectedRegretSpec Unit postHorizonPiface postHorizonFamily :=
    { dist := unitSeedDist
      regret := fun _ _ tr => postHorizonRegretVal (tr 1).1
      regretNonneg := fun _ _ tr => postHorizonRegretVal_nonneg (tr 1).1
      minHorizon := 1
      withinHorizon := fun _ _ hMin _ _ hEq => congrArg (fun p => postHorizonRegretVal p.1)
        (hEq 1 hMin)
      bound := fun _ => 0
      sameWorld := fun u₁ u₂ _ _ _ _ => by cases u₁; cases u₂; rfl }
  let split : PolyExpectedRegretParallelChannelFactorization spec 1 postHorizonConstituents :=
    { k := 2, splitHorizon := 1, includeTerminalAct := false
      member := fun j => ⟨fun _ => postHorizonConstituents.agent j⟩
      memberMix := fun j _ _ => ⟨j, rfl⟩
      AdmissibleAct := fun _ _ _ _ => True
      ActChan := fun _ => Bool
      actProj := postHorizonActProj
      combine := postHorizonCombine
      combineLegal := postHorizon_combineLegal
      StateChan := fun _ _ => Bool
      stateProj := postHorizonStateProj
      stepChan := fun _ _ s a => s || a
      constituentAdmissible := fun _ _ _ _ _ _ => trivial
      jointRealizable := fun _ _ i t ht s hReach _ =>
        let acts : Fin 2 → Bool := fun j => postHorizonActProj j
          (PolyKernel.actionAt (postHorizonFamily.world i)
            (postHorizonConstituents.agent j) (postHorizonFamily.start i) t)
        ⟨postHorizonCombine ((postHorizonFamily.world i).percept s).available acts,
          postHorizon_combineLegal _ acts, trivial, fun j =>
            postHorizon_actProj_combine t ht s hReach.toPolyReachableWithin j acts⟩
      combineAdmissible := fun _ _ _ _ _ _ _ => trivial
      actProj_combine := fun _ t ht s hReach acts _ j =>
        postHorizon_actProj_combine t ht s hReach.toPolyReachableWithin j acts
      nonInterfering := fun j _ t ht s hReach a hLeg _ =>
        postHorizon_nonInterfering j t ht s hReach.toPolyReachableWithin a hLeg
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun ⟨jv, hj⟩ => match jv, hj with
        | 0, _ => fun _ _ _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ =>
            ⟨by cases m₁; cases m₂
                exact congrArg (fun p => postHorizonActProj ⟨0, Nat.zero_lt_two⟩
                    ((postHorizonConstituents.agent ⟨0, Nat.zero_lt_two⟩).act () p).1)
                  ((postHorizon_percept_eq t ht s₁ hR₁.toPolyReachableWithin).trans
                    (postHorizon_percept_eq t ht s₂ hR₂.toPolyReachableWithin).symm),
              fun _ => trivial⟩
        | 1, _ => fun _ _ _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ =>
            ⟨by cases m₁; cases m₂
                exact congrArg (fun p => postHorizonActProj ⟨1, Nat.one_lt_two⟩
                    ((postHorizonConstituents.agent ⟨1, Nat.one_lt_two⟩).act () p).1)
                  ((postHorizon_percept_eq t ht s₁ hR₁.toPolyReachableWithin).trans
                    (postHorizon_percept_eq t ht s₂ hR₂.toPolyReachableWithin).symm),
              fun _ => trivial⟩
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
        exact le_of_eq (by rw [ite_eq_left rfl, add_zero]) }
  by
    obtain ⟨s₁, s₂, a₀, a₁, hR1, hR2, hL0, hL1, hP0, hP1, hNoProd, hEq0, hStepNe⟩ :=
      postHorizon_terminal_separation
    exact ⟨postHorizonPiface, postHorizonFamily, spec, postHorizonConstituents, split,
      fun hNon => hNon Unit unitSeedDist ⟨split⟩,
      (), s₁, s₂, a₀, a₁, Nat.zero_lt_two, Nat.one_lt_two, hR1, hR2, hL0, hL1,
      fun a hLeg ⟨ha0, ha1⟩ => hNoProd a hLeg ⟨ha0.trans hP0, ha1.trans hP1⟩, hEq0, hStepNe⟩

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
      have hEval : decide (s1.val = s1.val) = decide (s1.val = s2.val) :=
        congrArg Prod.snd (congrFun (congrFun hStep (0, false)) s1)
      have hEq : s1.val = s2.val := of_decide_eq_true ((decide_eq_true rfl).symm.trans hEval).symm
      exact congrArg Sum.inl (Fin.ext hEq)
    | inr c2 =>
      have hEval : decide (s1.val = s1.val) = false :=
        congrArg Prod.snd (congrFun (congrFun hStep (0, false)) s1)
      exact False.elim (Bool.noConfusion ((decide_eq_true rfl).symm.trans hEval))
  | inr c1 =>
    cases second with
    | inl s2 =>
      have hEval : false = decide (s2.val = s2.val) :=
        congrArg Prod.snd (congrFun (congrFun hStep (0, false)) s2)
      exact False.elim (Bool.noConfusion (hEval.trans (decide_eq_true rfl)))
    | inr c2 =>
      have hEval : decide (c1.val = c1.val) = decide (c1.val = c2.val) :=
        congrArg Prod.snd (congrFun (congrFun hStep (3, false)) c1)
      have hEq : c1.val = c2.val := of_decide_eq_true ((decide_eq_true rfl).symm.trans hEval).symm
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
    polyUnionChoose (polyUnionPercept tok rew) a = a :=
  ite_eq_left (ActionMask.all_legal a)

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
    PolyRunsAsRewardOnly polyUnionClass polyUnionRewardOnlyLearner :=
  polySignalOnly_runsAsRewardOnly fun mem p₁ p₂ hRew hAvail _ => by
    dsimp only [polyUnionRewardOnlyLearner, polyUnionChoose]
    rw [hRew, hAvail]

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
    exact congrArg Prod.fst (ite_eq_left (Or.inr (Or.inl rfl)))
  set st2 := PolyKernel.stateAt (polyUnionWorld (Sum.inl s)) agent (0, false) 2
  set act2 := PolyKernel.actionAt (polyUnionWorld (Sum.inl s)) agent (0, false) 2
  change (polyUnionWorld (Sum.inl s)).step st2 act2 = (3, false)
  dsimp only [polyUnionWorld]
  rw [h2]
  exact ite_eq_right (by decide)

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
    have hMem1 : PolyKernel.memoryAt (polyUnionWorld (Sum.inl ⟨0, by decide⟩)) rival (0, false) 1 =
        PolyKernel.memoryAt (polyUnionWorld (Sum.inl s)) rival (0, false) 1 :=
      (polyMemoryAt_step (polyUnionWorld (Sum.inl ⟨0, by decide⟩)) rival (0, false) 0).trans
        (polyMemoryAt_step (polyUnionWorld (Sum.inl s)) rival (0, false) 0).symm
    have hEq := (frozen (Sum.inl ⟨0, by decide⟩)).actionAt_eq_of_recent_eq
      (w₂ := polyUnionWorld (Sum.inl s)) (s₂ := (0, false))
      (later := 2) hMem1 fun k hle hwin => by
        have hk2 : k = 2 := Nat.le_antisymm hle hwin
        subst hk2
        unfold PolyKernel.perceptAt
        dsimp only [polyUnionClass]
        rw [polyUnion_inl_state3, polyUnion_inl_state3]
        rfl
    exact hEq.symm
  have hEval : ∀ s : Fin 3,
      (PolyKernel.stateAt (polyUnionWorld (Sum.inl s)) rival (0, false) 4).2 =
        decide ((PolyKernel.actionAt (polyUnionWorld (Sum.inl ⟨0, by decide⟩))
          rival (0, false) 3).val = s.val) := fun s =>
    (congrArg Prod.snd (polyStateAt_step (polyUnionWorld (Sum.inl s)) rival (0, false) 3)).trans
      (by rw [polyUnion_inl_state3, hActEq s]; rfl)
  rw [hEval ⟨0, by decide⟩, hEval ⟨1, by decide⟩, hEval ⟨2, by decide⟩]
  exact fin3_miss_sum_ge_two _

private theorem polyUnion_inr_state (c : Fin 3) (agent : PolyAgent polyUnionPiface) :
    ∀ k ≤ 3, PolyKernel.stateAt (polyUnionWorld (Sum.inr c)) agent (0, false) k = (k, false)
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := polyUnion_inr_state c agent k (Nat.le_of_succ_le hk)
    have hNe3 : k ≠ 3 := Nat.ne_of_lt hk
    exact (polyStateAt_step (polyUnionWorld (Sum.inr c)) agent (0, false) k).trans (by
      rw [ih]; exact ite_eq_right hNe3)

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
    exact (congrArg Prod.snd
      (polyStateAt_step (polyUnionWorld (Sum.inr c)) shadow (0, false) 3)).trans
      (by rw [polyUnion_inr_state c shadow 3 le_rfl, hActEq c]; rfl)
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
          publicSolvers constituents naiveWiring coinFlip :=
  let spec : PolyExpectedRegretSpec Bool polyUnionPiface polyUnionClass :=
    { dist := uniformBoolDist
      regret := fun _ _ tr => if (tr 4).1.2 then 0 else 1
      regretNonneg := fun _ _ tr => by cases (tr 4).1.2 <;> [exact zero_le_one; exact le_rfl]
      minHorizon := 4
      withinHorizon := fun _ _ hMin _ _ hEq =>
        congrArg (fun p : (ℕ × Bool) × PolyAction polyUnionPiface =>
          if p.1.2 then (0 : ℚ) else 1) (hEq 4 hMin)
      bound := fun _ => (1 : ℚ) / 2
      sameWorld := fun _ _ hw _ _ _ => by have hEq := polyUnion_index_eq hw; subst hEq; rfl }
  let coinFlip : SeededPolyAgent Bool polyUnionPiface :=
    ⟨fun b => if b then polyUnionReactivePerceiver else polyUnionRewardOnlyLearner⟩
  have hMeets : PolyMeetsExpectedRegret (spec.upTo 4) coinFlip :=
    (polyMeetsExpectedRegret_upTo_iff spec 4 coinFlip).mpr fun idx h hMin hLe => by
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
  have hFrozFail (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededPolyAgent RivalSeed polyUnionPiface)
      (hFroz : ∀ s ∈ rivalDist.support,
        PolyFreezesWithWindowOnClass polyUnionClass (rival.agent s) 1 0)
      (hMet : PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival) : False := by
    rw [polyMeetsExpectedRegret_upTo_iff] at hMet
    have h0 := hMet (Sum.inl ⟨0, by decide⟩) 4 le_rfl le_rfl
    have h1 := hMet (Sum.inl ⟨1, by decide⟩) 4 le_rfl le_rfl
    have h2 := hMet (Sum.inl ⟨2, by decide⟩) 4 le_rfl le_rfl
    dsimp only [PolyExpectedRegretSpec.withDist, spec, polyUnionClass, polyTraceOf] at h0 h1 h2
    refine three_le_half_sum_impossible ?_ h0 h1 h2
    rw [← rivalDist.expect_add, ← rivalDist.expect_add]
    exact (rivalDist.expect_const (2 : ℚ)).symm.trans_le (rivalDist.expect_mono fun s hs =>
      polyUnion_frozen1_sum_ge_two (rival.agent s) (hFroz s hs))
  have hRewFail (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededPolyAgent RivalSeed polyUnionPiface)
      (hBlind : ∀ s ∈ rivalDist.support, PolyRunsAsRewardOnly polyUnionClass (rival.agent s))
      (hMet : PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival) : False := by
    rw [polyMeetsExpectedRegret_upTo_iff] at hMet
    have h0 := hMet (Sum.inr ⟨0, by decide⟩) 4 le_rfl le_rfl
    have h1 := hMet (Sum.inr ⟨1, by decide⟩) 4 le_rfl le_rfl
    have h2 := hMet (Sum.inr ⟨2, by decide⟩) 4 le_rfl le_rfl
    dsimp only [PolyExpectedRegretSpec.withDist, spec, polyUnionClass, polyTraceOf] at h0 h1 h2
    refine three_le_half_sum_impossible ?_ h0 h1 h2
    rw [← rivalDist.expect_add, ← rivalDist.expect_add]
    exact (rivalDist.expect_const (2 : ℚ)).symm.trans_le (rivalDist.expect_mono fun s hs =>
      polyUnion_rewardOnly_sum_ge_two (rival.agent s) (hBlind s hs))
  ⟨polyUnionPiface, polyUnionClass, spec, coinFlip, le_rfl, hMeets,
    fun _ d r hFree =>
      hFrozFail _ d r fun s hs => (hFree s hs).freezesWithWindowOnClass polyUnionClass 1 0,
    fun _ d r hReact =>
      hFrozFail _ d r fun s hs => (hReact s hs).freezesWithWindowOnClass polyUnionClass 1 0,
    hRewFail, hFrozFail,
    fun _ _ _ _ _ res => res.refuses_unionRivalMixture fun b _ => match b with
      | false => Or.inr (Or.inr (Or.inl ⟨rfl, polyUnionRewardOnlyLearner_runsAsRewardOnly⟩))
      | true => Or.inr (Or.inl polyUnionReactivePerceiver_isReactive)⟩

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
  have hEval := congrArg Prod.snd (congrFun (congrFun hStep (false, false, false)) ⟨3, by decide⟩)
  have hDiv : decide ((3 : ℕ) / 2 = 1) = true := by decide
  change (decide (decide ((3 : ℕ) / 2 = 1) = first.1),
      decide (decide ((3 : ℕ) % 2 = 1) = first.2)) =
    (decide (decide ((3 : ℕ) / 2 = 1) = second.1),
      decide (decide ((3 : ℕ) % 2 = 1) = second.2)) at hEval
  rw [hDiv] at hEval
  rcases first with ⟨f0, f1⟩
  rcases second with ⟨s0, s1⟩
  have h1 : f0 = s0 := by
    have h := congrArg Prod.fst hEval
    cases f0 <;> cases s0
    · rfl
    · exact False.elim (Bool.noConfusion h)
    · exact False.elim (Bool.noConfusion h)
    · rfl
  have h2 : f1 = s1 := by
    have h := congrArg Prod.snd hEval
    cases f1 <;> cases s1
    · rfl
    · exact False.elim (Bool.noConfusion h)
    · exact False.elim (Bool.noConfusion h)
    · rfl
  exact Prod.ext h1 h2

private def polyJointChanRawAct (b0 b1 : Bool) : PolyAction polyJointChanPiface :=
  ⟨(if b0 then 2 else 0) + (if b1 then 1 else 0), by cases b0 <;> cases b1 <;> decide⟩

private def polyJointChanConstAgent (b0 b1 : Bool) : PolyAgent polyJointChanPiface where
  Memory := Unit
  initial := ()
  act _ p :=
    let desired := polyJointChanRawAct b0 b1
    (if p.available.allowed[desired.val]'desired.isLt = true then desired
      else p.available.firstLegal, ())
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
  if mask.allowed[desired.val]'desired.isLt = true then desired else mask.firstLegal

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
  have hComb : polyJointChanCombine (ActionMask.all polyJointChanPiface.maxActions) acts =
      polyJointChanRawAct (acts 0) (acts 1) :=
    ite_eq_left (ActionMask.all_legal (polyJointChanRawAct (acts 0) (acts 1)))
  rw [hComb]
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
        (1 : ℚ) ≤ uniformBoolPairDist.expect (fun p => f0 p.1 + f1 p.2) :=
  let spec : PolyExpectedRegretSpec (Bool × Bool) polyJointChanPiface polyJointChanClass :=
    { dist := uniformBoolPairDist
      regret := fun _ _ tr => if (tr 1).1.2.1 ∧ (tr 1).1.2.2 then 0 else 1
      regretNonneg := fun _ _ tr => by
        by_cases h : (tr 1).1.2.1 ∧ (tr 1).1.2.2
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]; exact zero_le_one
      minHorizon := 1
      withinHorizon := fun _ _ hMin _ _ hEq =>
        congrArg (fun p : (Bool × Bool × Bool) × PolyAction polyJointChanPiface =>
          if p.1.2.1 ∧ p.1.2.2 then (0 : ℚ) else 1) (hEq 1 hMin)
      bound := fun _ => (3 : ℚ) / 4
      sameWorld := fun _ _ hw _ _ _ => by have hEq := polyJointChan_index_eq hw; subst hEq; rfl }
  let split :
      PolyExpectedRegretParallelChannelFactorization spec 1 polyJointChanConstituents :=
    { k := 2, splitHorizon := 1, includeTerminalAct := false
      member := fun j =>
        ⟨fun p => polyJointChanConstituents.agent (j, if j.val = 0 then p.1 else p.2)⟩
      memberMix := fun j p _ => ⟨(j, if j.val = 0 then p.1 else p.2), rfl⟩
      AdmissibleAct := fun _ _ _ _ => True
      ActChan := fun _ => Bool
      actProj := polyJointChanActProj
      combine := polyJointChanCombine
      combineLegal := polyJointChan_combineLegal
      StateChan := fun _ _ => Bool
      stateProj := jointChanStateProj
      stepChan := fun j idx _ a => decide (a = if j.val = 0 then idx.1 else idx.2)
      constituentAdmissible := fun _ _ _ _ _ _ => trivial
      jointRealizable := fun seed _ i t _ _ _ _ =>
        let acts : Fin 2 → Bool := fun j => polyJointChanActProj j
          (PolyKernel.actionAt (polyJointChanClass.world i)
            (polyJointChanConstituents.agent (j, if j.val = 0 then seed.1 else seed.2))
            (polyJointChanClass.start i) t)
        ⟨polyJointChanCombine (ActionMask.all polyJointChanPiface.maxActions) acts,
          polyJointChan_combineLegal _ acts, trivial, fun j => polyJointChan_actProj_combine j acts⟩
      combineAdmissible := fun _ _ _ _ _ _ _ => trivial
      actProj_combine := fun _ _ _ _ _ acts _ j => polyJointChan_actProj_combine j acts
      nonInterfering := fun ⟨jv, hj⟩ _ _ _ _ _ _ _ _ => match jv, hj with
        | 0, _ => rfl | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun ⟨jv, hj⟩ _ _ _ _ _ _ _ _ _ _ _ _ _ => match jv, hj with
        | 0, _ => ⟨rfl, fun _ => trivial⟩ | 1, _ => ⟨rfl, fun _ => trivial⟩
      jointRegret := fun _ _ ch =>
        if (ch 0).1 ⟨1, by decide⟩ ∧ (ch 1).1 ⟨1, by decide⟩ then 0 else 1
      regretLeJoint := fun _ _ _ _ _ _ => le_rfl
      jointExpectBound := fun ⟨b0, b1⟩ h hMin hLe => by
        have hEq1 : h = 1 := Nat.le_antisymm hLe hMin
        subst hEq1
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
        cases b0 <;> cases b1 <;>
          simp only [decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false,
            and_self, and_false, and_true, ↓reduceIte, mul_zero, mul_one,
            zero_add, add_zero, one_div, three_inv_four_eq, le_refl] }
  ⟨polyJointChanPiface, polyJointChanClass, spec, polyJointChanConstituents,
    fun hNon => hNon (Bool × Bool) uniformBoolPairDist ⟨split⟩,
    additive_bound_on_max_ge_one⟩

theorem polyHighProb_disjunctive_factorized_not_conjunctive :
    ∃ (piface : PolyInterface) (family : PolyWorldClass piface)
      (spec : PolyHighProbSpec (Bool × Bool) piface family)
      (constituents : PolyUncomposedConstituents piface),
      ¬ PolyHighProbNonFactorizedOver spec constituents ∧
      ∀ (b0 b1 : Bool) (G0 G1 : Bool → Prop),
        (∀ s0 s1 : Bool, G0 s0 ∧ G1 s1 → (s0 = b0 ∨ s1 = b1)) →
        (1 : ℚ) / 2 ≤ uniformBoolPairDist.failProb (fun p => ¬ (G0 p.1 ∧ G1 p.2)) :=
  let spec : PolyHighProbSpec (Bool × Bool) polyJointChanPiface polyJointChanClass :=
    { dist := uniformBoolPairDist, horizon := 1, failBound := (1 : ℚ) / 4
      failBoundPos := quarter_bounds.1
      failBoundLtOne := lt_trans quarter_bounds.2.1 half_bounds.2
      Goal := fun _ tr => (tr 1).1.2.1 = true ∨ (tr 1).1.2.2 = true
      withinHorizon := fun _ _ _ hEq h => hEq 1 le_rfl ▸ h
      sameWorld := fun _ _ hw _ _ h => by
        have hEq := polyJointChan_index_eq hw; subst hEq; exact h }
  let split : PolyHighProbParallelChannelFactorization spec polyJointChanConstituents :=
    { k := 2, splitHorizon := 1, includeTerminalAct := false
      member := fun j =>
        ⟨fun p => polyJointChanConstituents.agent (j, if j.val = 0 then p.1 else p.2)⟩
      memberMix := fun j p _ => ⟨(j, if j.val = 0 then p.1 else p.2), rfl⟩
      AdmissibleAct := fun _ _ _ _ => True
      ActChan := fun _ => Bool
      actProj := polyJointChanActProj
      combine := polyJointChanCombine
      combineLegal := polyJointChan_combineLegal
      StateChan := fun _ _ => Bool
      stateProj := jointChanStateProj
      stepChan := fun j idx _ a => decide (a = if j.val = 0 then idx.1 else idx.2)
      constituentAdmissible := fun _ _ _ _ _ _ => trivial
      jointRealizable := fun seed _ i t _ _ _ _ =>
        let acts : Fin 2 → Bool := fun j => polyJointChanActProj j
          (PolyKernel.actionAt (polyJointChanClass.world i)
            (polyJointChanConstituents.agent (j, if j.val = 0 then seed.1 else seed.2))
            (polyJointChanClass.start i) t)
        ⟨polyJointChanCombine (ActionMask.all polyJointChanPiface.maxActions) acts,
          polyJointChan_combineLegal _ acts, trivial, fun j => polyJointChan_actProj_combine j acts⟩
      combineAdmissible := fun _ _ _ _ _ _ _ => trivial
      actProj_combine := fun _ _ _ _ _ acts _ j => polyJointChan_actProj_combine j acts
      nonInterfering := fun ⟨jv, hj⟩ _ _ _ _ _ _ _ _ => match jv, hj with
        | 0, _ => rfl | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun ⟨jv, hj⟩ _ _ _ _ _ _ _ _ _ _ _ _ _ => match jv, hj with
        | 0, _ => ⟨rfl, fun _ => trivial⟩ | 1, _ => ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∨ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ _ _ hCh => hCh
      jointSmallFailure := fun ⟨b0, b1⟩ => by
        change uniformBoolPairDist.failProb (fun p =>
          ¬ (jointChanStateProj 0 (b0, b1)
              (PolyKernel.stateAt (polyJointChanWorld (b0, b1))
                (polyJointChanConstAgent p.1 false) (false, false, false) 1) = true ∨
             jointChanStateProj 1 (b0, b1)
              (PolyKernel.stateAt (polyJointChanWorld (b0, b1))
                (polyJointChanConstAgent false p.2) (false, false, false) 1) = true)) ≤ (1 : ℚ) / 4
        rw [uniformBoolPairDist.failProb_eq_expect_indicator, uniformBoolPairDist_expect]
        simp only [polyJointChan_const0_step1, polyJointChan_const1_step1]
        cases b0 <;> cases b1 <;>
          simp only [decide_true, decide_false, Bool.false_eq_true, Bool.true_eq_false,
            or_self, or_true, or_false, not_true_eq_false, not_false_eq_true,
            ↓reduceIte, mul_zero, mul_one, zero_add, add_zero, le_refl] }
  ⟨polyJointChanPiface, polyJointChanClass, spec, polyJointChanConstituents,
    fun hNon => hNon (Bool × Bool) uniformBoolPairDist ⟨split⟩,
    conjunctive_failProb_on_disj_ge_half⟩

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
            δ :=
  let solver0 : PolyAgent piface := polyConstBitAgentF2 two false
  have hSolverFree : PolyExperienceFree solver0 := ⟨id, fun _ _ => rfl⟩
  let publicSolvers : PolyPublicSolverClass piface (fun _ => True) :=
    { Params := Unit, Admissible := fun _ => True, nonempty := ⟨(), trivial⟩,
      solver := fun _ => solver0, within := fun _ _ => trivial }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Empty, agent := fun e => nomatch e }
  let naiveWiring : PolySoundNaiveWiring piface (fun _ => True) constituents :=
    { Params := Unit, Admissible := fun _ => True, nonempty := ⟨(), trivial⟩,
      members := fun _ => [], wire := fun _ _ => solver0, within := fun _ _ => trivial }
  let cand : SeededPolyAgent Bool piface :=
    ⟨fun b => if b then solver0 else polyTwoBitLearner two isHit⟩
  have hLearnerSolves (secret : Bool) :
      (polyTwoPhaseTaskF2 quiet hit).Goal secret
        (polyTraceOf (polyTwoPhaseWorld quiet hit secret) (polyTwoBitLearner two isHit)
          (0, false)) :=
    polyTwoBitLearner_state5 two quiet hit quietAll isHit quietFalse hitTrue secret
  have hConstAct4 (secret : Bool) :
      PolyKernel.actionAt (polyTwoPhaseWorld quiet hit secret) solver0 (0, false) 4 =
        polyBitAct two false := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [(polyTwoPhase_state_even quiet hit secret solver0).2]
    change safePolyAct quiet.available (polyBitAct two false) = polyBitAct two false
    rw [quietAll, safePolyAct_all]
  have hConstFalse :
      (polyTwoPhaseTaskF2 quiet hit).Goal false
        (polyTraceOf (polyTwoPhaseWorld quiet hit false) solver0 (0, false)) :=
    (polyTwoPhase_state5_snd quiet hit false solver0).trans (by rw [hConstAct4 false]; rfl)
  have hConstTrueFail :
      ¬ (polyTwoPhaseTaskF2 quiet hit).Goal true
        (polyTraceOf (polyTwoPhaseWorld quiet hit true) solver0 (0, false)) := fun hMet => by
    have hEq : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) solver0 (0, false) 5).2 =
        true := hMet
    rw [polyTwoPhase_state5_snd quiet hit true solver0, hConstAct4 true] at hEq
    exact Bool.noConfusion hEq
  ⟨(polyTwoPhaseTaskF2 quiet hit).Goal, (polyTwoPhaseTaskF2 quiet hit).withinHorizon,
    (polyTwoPhaseTaskF2 quiet hit).sameWorld, fun _ => publicSolvers, constituents,
    fun _ => naiveWiring, fun _ => cand,
    { maxFailBoundPos := quarter_bounds.1
      maxFailBoundLtOne := quarter_bounds.2.2
      cutoffPos := fun _ _ _ => Nat.zero_lt_two
      atDelta := fun δ hPos hLe =>
        have hLtHalf : δ < (1 : ℚ) / 2 := lt_of_le_of_lt hLe quarter_bounds.2.1
        have hLtOne : δ < 1 := lt_of_le_of_lt hLe quarter_bounds.2.2
        { cutoffPos := Nat.zero_lt_two
          beforeHorizon := (by decide : 2 < 6)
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
    fun δ hPos hLe =>
      have hLtOne : δ < 1 := lt_of_le_of_lt hLe quarter_bounds.2.2
      have hEq : (skewedBoolDist δ hPos hLtOne).failProb (fun s =>
          ¬ (polyTwoPhaseTaskF2 quiet hit).Goal true
            (polyTraceOf (polyTwoPhaseWorld quiet hit true) (cand.agent s) (0, false))) = δ :=
        skewedBoolDist_failProb_trueOnly δ hPos hLtOne _
          (not_not.mpr (hLearnerSolves true)) hConstTrueFail
      ⟨hEq.symm ▸ hPos, hEq⟩⟩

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
          split.stateProj ⟨0, h0⟩ i ((task.family.world i).step s₂ a₀) :=
  let task : PolyTask postHorizonPiface :=
    { family := postHorizonFamily, horizon := 3
      Goal _ tr := (tr 0).1 = some (0, false, false) ∧ ∃ k, (tr 1).1 = some (k, true, true)
      withinHorizon _ _ _ hEq h := hEq 0 (by decide) ▸ hEq 1 (by decide) ▸ h
      sameWorld := fun u₁ u₂ _ _ _ h => by cases u₁; cases u₂; exact h }
  let split : PolyParallelChannelFactorization task postHorizonConstituents :=
    { k := 2, splitHorizon := 1, includeTerminalAct := false, member := id
      AdmissibleAct := fun _ _ _ _ => True
      ActChan := fun _ => Bool
      actProj := postHorizonActProj
      combine := postHorizonCombine
      combineLegal := postHorizon_combineLegal
      StateChan := fun _ _ => Bool
      stateProj := postHorizonStateProj
      stepChan := fun _ _ s a => s || a
      constituentAdmissible := fun _ _ _ _ => trivial
      jointRealizable := fun i t ht s hReach _ =>
        let acts : Fin 2 → Bool := fun j => postHorizonActProj j
          (PolyKernel.actionAt (task.family.world i) (postHorizonConstituents.agent j)
            (task.family.start i) t)
        ⟨postHorizonCombine ((task.family.world i).percept s).available acts,
          postHorizon_combineLegal _ acts, trivial, fun j =>
            postHorizon_actProj_combine t ht s hReach.toPolyReachableWithin j acts⟩
      combineAdmissible := fun _ _ _ _ _ _ _ => trivial
      actProj_combine := fun _ t ht s hReach acts _ j =>
        postHorizon_actProj_combine t ht s hReach.toPolyReachableWithin j acts
      nonInterfering := fun j _ t ht s hReach a hLeg _ =>
        postHorizon_nonInterfering j t ht s hReach.toPolyReachableWithin a hLeg
      MemEquiv := fun _ _ _ _ _ => True
      memEquiv_init := fun _ _ => trivial
      channelLocal := fun ⟨jv, hj⟩ => match jv, hj with
        | 0, _ => fun _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ =>
            ⟨by cases m₁; cases m₂
                exact congrArg (fun p => postHorizonActProj ⟨0, Nat.zero_lt_two⟩
                    ((postHorizonConstituents.agent ⟨0, Nat.zero_lt_two⟩).act () p).1)
                  ((postHorizon_percept_eq t ht s₁ hR₁.toPolyReachableWithin).trans
                    (postHorizon_percept_eq t ht s₂ hR₂.toPolyReachableWithin).symm),
              fun _ => trivial⟩
        | 1, _ => fun _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ =>
            ⟨by cases m₁; cases m₂
                exact congrArg (fun p => postHorizonActProj ⟨1, Nat.one_lt_two⟩
                    ((postHorizonConstituents.agent ⟨1, Nat.one_lt_two⟩).act () p).1)
                  ((postHorizon_percept_eq t ht s₁ hR₁.toPolyReachableWithin).trans
                    (postHorizon_percept_eq t ht s₂ hR₂.toPolyReachableWithin).symm),
              fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∧ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ tr hValid hChans => by
        refine ⟨hValid.1, ?_⟩
        obtain ⟨k, b0, b1, _, hS1⟩ := postHorizon_reachBound 1 (tr 1).1
          (hValid.toPolyValidTraceWithin.reachableWithin (by decide))
        have h0 : b0 = true := by
          have hc : postHorizonStateProj ⟨0, Nat.zero_lt_two⟩ () (tr 1).1 = true := hChans.1
          rw [hS1] at hc; exact hc
        have h1 : b1 = true := by
          have hc : postHorizonStateProj ⟨1, Nat.one_lt_two⟩ () (tr 1).1 = true := hChans.2
          rw [hS1] at hc; exact hc
        exact ⟨k, by rw [hS1, h0, h1]⟩
      constituentsSolve := fun _ => ⟨postHorizon_const0_step1, postHorizon_const1_step1⟩ }
  by
    obtain ⟨s₁, s₂, a₀, a₁, hR1, hR2, hL0, hL1, hP0, hP1, hNoProd, hEq0, hStepNe⟩ :=
      postHorizon_terminal_separation
    exact ⟨postHorizonPiface, task, postHorizonConstituents, split, rfl, rfl, (by decide : 1 < 3),
      fun hNon => hNon ⟨split⟩,
      (), s₁, s₂, a₀, a₁, Nat.zero_lt_two, Nat.one_lt_two, hR1, hR2, hL0, hL1,
      fun a hLeg ⟨ha0, ha1⟩ => hNoProd a hLeg ⟨ha0.trans hP0, ha1.trans hP1⟩, hEq0, hStepNe⟩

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
  have hEval : decide (true = first) = decide (true = second) :=
    congrArg (fun p => p.2.1) (congrFun (congrFun hStep (1, false, false)) ⟨2, by decide⟩)
  cases first <;> cases second
  · rfl
  · exact Bool.noConfusion hEval
  · exact Bool.noConfusion hEval
  · rfl

private def memIdxRawAct (b0 b1 : Bool) : PolyAction memIdxPiface :=
  ⟨(if b0 then 2 else 0) + (if b1 then 1 else 0), by cases b0 <;> cases b1 <;> decide⟩

private def memIdxChoose (p : PolyPercept memIdxPiface) (a : PolyAction memIdxPiface) :
    PolyAction memIdxPiface :=
  if p.available.allowed[a.val]'a.isLt = true then a else p.available.firstLegal

private theorem memIdxChoose_legal (p : PolyPercept memIdxPiface) (a : PolyAction memIdxPiface) :
    PolyAction.Legal p.available (memIdxChoose p a) := by
  dsimp only [memIdxChoose, PolyAction.Legal]
  split
  · rename_i h; exact h
  · exact p.available.firstLegal_allowed

private theorem memIdxWorld_avail (i : Bool) (s : (memIdxWorld i).State) :
    ((memIdxWorld i).percept s).available = ActionMask.all memIdxPiface.maxActions := by
  dsimp only [memIdxWorld]
  split <;> rfl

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
  if mask.allowed[desired.val]'desired.isLt = true then desired else mask.firstLegal

private theorem memIdxCombine_all (acts : Fin 2 → Bool) :
    memIdxCombine (ActionMask.all memIdxPiface.maxActions) acts =
      memIdxRawAct (acts 0) (acts 1) :=
  ite_eq_left (ActionMask.all_legal (memIdxRawAct (acts 0) (acts 1)))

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

private def memIdxMemEquiv : (j : Fin 2) → Bool → ℕ →
    (memIdxConstituents.agent j).Memory → (memIdxConstituents.agent j).Memory → Prop
  | ⟨0, _⟩ => fun i t m₁ m₂ =>
      match t with
      | 0 => m₁ = none ∧ m₂ = none
      | 1 => m₁ = some i ∧ m₂ = some i
      | _ + 2 => False
  | ⟨1, _⟩ => fun _ _ _ _ => True

private noncomputable def memIdxTask : PolyTask memIdxPiface where
  family := memIdxClass
  horizon := 2
  Goal _ tr := (tr 2).1.2.1 = true ∧ (tr 2).1.2.2 = true
  withinHorizon _ tr₁ tr₂ hEq h := by rw [← hEq 2 le_rfl]; exact h
  sameWorld first second hw _ _ h := by
    have hEq := memIdx_index_eq hw
    subst hEq
    exact h

private noncomputable def memIdxSplit :
    PolyParallelChannelFactorization memIdxTask memIdxConstituents where
  k := 2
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
      (PolyKernel.actionAt (memIdxWorld i) (memIdxConstituents.agent j) (0, false, false) t)
    refine ⟨memIdxRawAct (acts 0) (acts 1), ?_, trivial, fun j => ?_⟩
    · dsimp only [memIdxTask, memIdxClass]
      rw [memIdxWorld_avail i s]
      exact ActionMask.all_legal (memIdxRawAct (acts 0) (acts 1))
    · rcases j with ⟨jv, hj⟩
      match jv, hj with
      | 0, _ => exact rawBits_div2 (acts 0) (acts 1)
      | 1, _ => exact rawBits_mod2 (acts 0) (acts 1)
  combineAdmissible := fun _ _ _ _ _ _ _ => trivial
  actProj_combine := fun i _ _ s _ acts _ j => by
    dsimp only [memIdxTask, memIdxClass]
    rw [memIdxWorld_avail i s, memIdxCombine_all]
    rcases j with ⟨jv, hj⟩
    match jv, hj with
    | 0, _ => exact rawBits_div2 (acts 0) (acts 1)
    | 1, _ => exact rawBits_mod2 (acts 0) (acts 1)
  nonInterfering := fun j _ _ _ _ _ _ _ _ => by
    rcases j with ⟨jv, hj⟩
    match jv, hj with
    | 0, _ => rfl
    | 1, _ => rfl
  MemEquiv := memIdxMemEquiv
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
          have hP1 : (memIdxWorld i).percept s₁ = memIdxPercept i := ite_eq_left hs1
          have hP2 : (memIdxWorld i).percept s₂ = memIdxPercept i := ite_eq_left hs2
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
          change memIdxActProj 0
              (memIdxChoose ((memIdxWorld i).percept s₁) (memIdxRawAct i false)) =
            memIdxActProj 0
              (memIdxChoose ((memIdxWorld i).percept s₂) (memIdxRawAct i false)) ∧
            (2 < 2 → False)
          refine ⟨?_, fun hLt => False.elim (Nat.lt_irrefl 2 hLt)⟩
          dsimp only [memIdxChoose]
          rw [memIdxWorld_avail i s₁, memIdxWorld_avail i s₂]
        | _ + 2 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 _) ht)
    | ⟨1, _⟩ => fun i _ _ m₁ m₂ s₁ s₂ _ _ _ _ => by
        cases m₁
        cases m₂
        change memIdxActProj 1
            (memIdxChoose ((memIdxWorld i).percept s₁) (memIdxRawAct false true)) =
          memIdxActProj 1
            (memIdxChoose ((memIdxWorld i).percept s₂) (memIdxRawAct false true)) ∧
          (_ → True)
        refine ⟨?_, fun _ => trivial⟩
        dsimp only [memIdxChoose]
        rw [memIdxWorld_avail i s₁, memIdxWorld_avail i s₂]
  JointGoal := fun _ ch =>
    ((ch 0).1 ⟨2, by decide⟩).2 = true ∧ ((ch 1).1 ⟨2, by decide⟩).2 = true
  goalOfChannels := fun _ _ _ hCh => hCh
  constituentsSolve := fun i => ⟨memIdx_const0_step2 i, memIdx_const1_step2 i⟩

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
        ¬ split.MemEquiv j i₁ 2 m m :=
  ⟨memIdxPiface, memIdxTask, memIdxConstituents, memIdxSplit,
    fun hNon => hNon ⟨memIdxSplit⟩,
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
          publicSolvers constituents naiveWiring candidate :=
  let piface : PolyInterface :=
    { maxActions := ⟨5, Nat.zero_lt_succ 4⟩, maxTokens := 0, maxScalars := 0, signalCount := 0 }
  let maskNonRect : ActionMask piface.maxActions :=
    { allowed := #v[false, true, true, true, true], nonempty := ⟨⟨1, by decide⟩, by decide⟩ }
  let perceptNR : PolyPercept piface :=
    { obs := ⟨[], by decide, #v[], #v[]⟩, available := maskNonRect,
      reward := .zero, signals := #v[] }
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
      withinHorizon _ _ _ hEq h := hEq 1 (by decide) ▸ h
      sameWorld := fun ⟨⟩ ⟨⟩ _ _ _ h => h }
  let mkConst (choice : PolyAction piface) : PolyAgent piface :=
    { Memory := Unit, initial := ()
      act _ p := (safePolyAct p.available choice, ())
      legal _ p := safePolyAct_legal p.available choice }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Fin 2
      agent j := if j.val = 0 then mkConst ⟨2, by decide⟩ else mkConst ⟨1, by decide⟩ }
  let proj (j : Fin 2) (a : PolyAction piface) : Bool :=
    if j.val = 0 then decide (a.val = 2 ∨ a.val = 3 ∨ a.val = 4)
    else decide (a.val = 1 ∨ a.val = 3 ∨ a.val = 4)
  let rawComb (acts : Fin 2 → Bool) : PolyAction piface :=
    ⟨(if acts 0 then 2 else 0) + (if acts 1 then 1 else 0),
      by cases acts 0 <;> cases acts 1 <;> decide⟩
  let polyComb (mask : ActionMask piface.maxActions) (acts : Fin 2 → Bool) : PolyAction piface :=
    safePolyAct mask (rawComb acts)
  have hNoFF : ∀ a : PolyAction piface,
      PolyAction.Legal maskNonRect a → ¬ (proj 0 a = false ∧ proj 1 a = false)
    | ⟨0, _⟩, hLeg, _ => Bool.noConfusion hLeg
    | ⟨1, _⟩, _, h => Bool.noConfusion h.2
    | ⟨2, _⟩, _, h => Bool.noConfusion h.1
    | ⟨3, _⟩, _, h => Bool.noConfusion h.1
    | ⟨4, _⟩, _, h => Bool.noConfusion h.1
  have hNotBothFalse (acts : Fin 2 → Bool)
      (hReal : ∃ a : PolyAction piface, PolyAction.Legal maskNonRect a ∧ a.val < 4 ∧
        ∀ j', proj j' a = acts j') : acts 0 = true ∨ acts 1 = true :=
    let ⟨a, hLeg, _, hPr⟩ := hReal
    match h0 : acts 0, h1 : acts 1 with
    | true, _ => Or.inl rfl
    | false, true => Or.inr rfl
    | false, false => False.elim (hNoFF a hLeg ⟨(hPr 0).trans h0, (hPr 1).trans h1⟩)
  have hCombOfReal (acts : Fin 2 → Bool) (hOr : acts 0 = true ∨ acts 1 = true) :
      polyComb maskNonRect acts = rawComb acts ∧ (rawComb acts).val < 4 ∧
      ∀ j : Fin 2, proj j (rawComb acts) = acts j := by
    cases h0 : acts 0 <;> cases h1 : acts 1
    · rw [h0, h1] at hOr; exact False.elim (hOr.elim Bool.noConfusion Bool.noConfusion)
    · have hR : rawComb acts = ⟨1, by decide⟩ := Fin.ext (by dsimp only [rawComb]; rw [h0, h1]; rfl)
      exact ⟨by dsimp only [polyComb]; rw [hR]; rfl, hR ▸ (by decide : 1 < 4),
        fun ⟨jv, hj⟩ => hR ▸ match jv, hj with | 0, _ => h0.symm | 1, _ => h1.symm⟩
    · have hR : rawComb acts = ⟨2, by decide⟩ := Fin.ext (by dsimp only [rawComb]; rw [h0, h1]; rfl)
      exact ⟨by dsimp only [polyComb]; rw [hR]; rfl, hR ▸ (by decide : 2 < 4),
        fun ⟨jv, hj⟩ => hR ▸ match jv, hj with | 0, _ => h0.symm | 1, _ => h1.symm⟩
    · have hR : rawComb acts = ⟨3, by decide⟩ := Fin.ext (by dsimp only [rawComb]; rw [h0, h1]; rfl)
      exact ⟨by dsimp only [polyComb]; rw [hR]; rfl, hR ▸ (by decide : 3 < 4),
        fun ⟨jv, hj⟩ => hR ▸ match jv, hj with | 0, _ => h0.symm | 1, _ => h1.symm⟩
  have hProjLt4 : ∀ n : ℕ, n < 4 →
      decide (n / 2 = 1) = decide (n = 2 ∨ n = 3 ∨ n = 4) ∧
      decide (n % 2 = 1) = decide (n = 1 ∨ n = 3 ∨ n = 4)
    | 0, _ => ⟨rfl, rfl⟩ | 1, _ => ⟨rfl, rfl⟩ | 2, _ => ⟨rfl, rfl⟩ | 3, _ => ⟨rfl, rfl⟩
    | _ + 4, h => False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h))
  let split : PolyParallelChannelFactorization task constituents :=
    { k := 2, splitHorizon := 1, includeTerminalAct := false, member := id
      AdmissibleAct := fun _ _ _ a => a.val < 4
      ActChan := fun _ => Bool
      actProj := proj
      combine := polyComb
      combineLegal := fun mask acts => safePolyAct_legal mask (rawComb acts)
      StateChan := fun _ _ => Bool
      stateProj := fun j _ s => if j.val = 0 then s.1 else s.2
      stepChan := fun _ _ s a => s || a
      constituentAdmissible := fun ⟨jv, hj⟩ _ _ _ => match jv, hj with
        | 0, _ => (by decide : (2 : ℕ) < 4) | 1, _ => (by decide : (1 : ℕ) < 4)
      jointRealizable := fun _ _ _ _ _ _ =>
        ⟨⟨3, by decide⟩, rfl, by decide, fun ⟨jv, hj⟩ => match jv, hj with
          | 0, _ => rfl | 1, _ => rfl⟩
      combineAdmissible := fun _ _ _ _ _ acts hReal =>
        let ⟨hEq, hLt, _⟩ := hCombOfReal acts (hNotBothFalse acts hReal)
        hEq.symm ▸ hLt
      actProj_combine := fun _ _ _ _ _ acts hReal j =>
        let ⟨hEq, _, hPr⟩ := hCombOfReal acts (hNotBothFalse acts hReal)
        (congrArg (proj j) hEq).trans (hPr j)
      nonInterfering := fun ⟨jv, hj⟩ _ _ _ s _ a _ hLt4 =>
        have hSt : world0.step s a =
            (s.1 || decide (a.val / 2 = 1), s.2 || decide (a.val % 2 = 1)) :=
          ite_eq_right (Nat.ne_of_lt hLt4)
        let ⟨hP0, hP1⟩ := hProjLt4 a.val hLt4
        match jv, hj with
        | 0, _ => (congrArg Prod.fst hSt).trans (congrArg (s.1 || ·) hP0)
        | 1, _ => (congrArg Prod.snd hSt).trans (congrArg (s.2 || ·) hP1)
      MemEquiv := fun _ _ _ _ _ => True
      memEquiv_init := fun _ _ => trivial
      channelLocal := fun ⟨jv, hj⟩ => match jv, hj with
        | 0, _ => fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ => trivial⟩
        | 1, _ => fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∧ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ _ _ hCh => Prod.ext hCh.1 hCh.2
      constituentsSolve := fun u => by
        cases u
        exact ⟨by change (world0.step (false, false) ⟨2, by decide⟩).1 = true; decide,
               by change (world0.step (false, false) ⟨1, by decide⟩).2 = true; decide⟩ }
  ⟨piface, task, constituents, split, le_rfl,
    fun ⟨cv, hc⟩ => match cv, hc with
      | 0, _ => ⟨(), fun h =>
          have hF : (world0.step (false, false) ⟨2, by decide⟩).2 = false := by decide
          Bool.noConfusion (hF.symm.trans (congrArg Prod.snd h))⟩
      | 1, _ => ⟨(), fun h =>
          have hF : (world0.step (false, false) ⟨1, by decide⟩).1 = false := by decide
          Bool.noConfusion (hF.symm.trans (congrArg Prod.fst h))⟩,
    split.parallelProduct_meets, fun hNon => hNon ⟨split⟩,
    ⟨(), ⟨1, by decide⟩, ⟨2, by decide⟩, Nat.zero_lt_two, Nat.one_lt_two, rfl, rfl, hNoFF⟩,
    ⟨(), (true, false), (true, true), ⟨4, by decide⟩, Nat.zero_lt_two,
      (by dsimp only [world0]; decide : world0.step (false, false) ⟨2, by decide⟩ = (true, false)) ▸
        PolyReachableWithin.next (world := world0) (start := (false, false))
          (PolyReachableWithin.here (bound := 0)) (⟨2, by decide⟩ : PolyAction piface) rfl,
      (by dsimp only [world0]; decide : world0.step (false, false) ⟨3, by decide⟩ = (true, true)) ▸
        PolyReachableWithin.next (world := world0) (start := (false, false))
          (PolyReachableWithin.here (bound := 0)) (⟨3, by decide⟩ : PolyAction piface) rfl,
      rfl, rfl, Bool.noConfusion⟩,
    fun _ _ _ _ _ _ _ res => res.refuses_factorizedProductGoal rfl split⟩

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
          publicSolvers constituents naiveWiring ⟨fun _ : Unit => learner⟩ :=
  let world (secret : Bool) : PolyWorld piface :=
    { State := ℕ, step t _ := t + 1
      percept t := if t = 0 then (if secret then cueT else cueF) else quiet }
  have hWorldIdxEq {a b : Bool} (hw : world a = world b) : a = b :=
    have hEval : isCueT (if a then cueT else cueF) = isCueT (if b then cueT else cueF) :=
      congrArg isCueT (congrFun (eq_of_heq (PolyWorld.mk.inj hw).2.2) 0)
    match a, b with
    | false, false => rfl | true, true => rfl
    | false, true => False.elim (Bool.noConfusion ((hCueF.symm.trans hEval).trans hCueT))
    | true, false => False.elim (Bool.noConfusion ((hCueT.symm.trans hEval).trans hCueF))
  let task : PolyTask piface :=
    { family := ⟨Bool, world, fun _ => 0⟩, horizon := 3
      Goal secret tr := (tr 2).2 = polyBitAct two secret
      withinHorizon _ _ _ hEq h := hEq 2 (by decide) ▸ h
      sameWorld _ _ hw _ _ h := by have hEq := hWorldIdxEq hw; subst hEq; exact h }
  let learner : PolyAgent piface :=
    { Memory := Bool, initial := false
      act m p := (safePolyAct p.available (polyBitAct two m), m || isCueT p)
      legal m p := safePolyAct_legal p.available (polyBitAct two m) }
  have hLearnerMem : PolyMemoryWithin learner 1 :=
    ⟨⟨fun b => ⟨if b then 1 else 0, by cases b <;> decide⟩,
      fun b₁ b₂ hEq => match b₁, b₂ with
        | false, false => rfl | true, true => rfl
        | false, true => False.elim (Nat.zero_ne_one (congrArg Fin.val hEq))
        | true, false => False.elim (Nat.one_ne_zero (congrArg Fin.val hEq))⟩⟩
  have hBitNe : polyBitAct two false ≠ polyBitAct two true := fun hEq =>
    Nat.zero_ne_one (congrArg Fin.val hEq)
  have hWorldState (secret : Bool) (ag : PolyAgent piface) :
      ∀ t : ℕ, PolyKernel.stateAt (world secret) ag 0 t = t := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => exact (polyStateAt_step (world secret) ag 0 t).trans (congrArg Nat.succ ih)
  have hLearnerMeets : PolyMeetsSingle task learner := fun secret => by
    change safePolyAct quiet.available
        (polyBitAct two ((false || isCueT (if secret then cueT else cueF)) || isCueT quiet)) =
      polyBitAct two secret
    rw [quietAll, safePolyAct_all, hQuiet, Bool.or_false, Bool.false_or]
    cases secret
    · exact congrArg (polyBitAct two) hCueF
    · exact congrArg (polyBitAct two) hCueT
  have hFreezeMeets : PolyMeetsSingle task (polyFreezeAt 2 learner) := fun secret => by
    change safePolyAct quiet.available
        (polyBitAct two ((false || isCueT (if secret then cueT else cueF)) || isCueT quiet)) =
      polyBitAct two secret
    rw [quietAll, safePolyAct_all, hQuiet, Bool.or_false, Bool.false_or]
    cases secret
    · exact congrArg (polyBitAct two) hCueF
    · exact congrArg (polyBitAct two) hCueT
  have hFrozen0Fail (rival : PolyAgent piface)
      (hFroz : PolyFreezesWithWindowFrom rival rival.initial 0) :
      PolyDeterministicFails task rival := Classical.byContradiction fun hNoFail => by
    have hF : PolyKernel.actionAt (world false) rival 0 2 = polyBitAct two false :=
      Classical.byContradiction fun h => hNoFail ⟨false, h⟩
    have hT : PolyKernel.actionAt (world true) rival 0 2 = polyBitAct two true :=
      Classical.byContradiction fun h => hNoFail ⟨true, h⟩
    have hRespEq := (polyFreezesWithWindowFrom_iff_recentAgree.mp hFroz)
      (PolyKernel.perceptAt (world false) rival 0) (PolyKernel.perceptAt (world true) rival 0) 2
      fun k hle hwin => by
        have hk2 : k = 2 := Nat.le_antisymm hle hwin
        subst hk2
        unfold PolyKernel.perceptAt
        rw [hWorldState false rival 2, hWorldState true rival 2]
        rfl
    have hActEq : PolyKernel.actionAt (world false) rival 0 2 =
        PolyKernel.actionAt (world true) rival 0 2 := by
      rw [PolyKernel.actionAt_response, PolyKernel.actionAt_response]; exact hRespEq
    exact hBitNe (hF.symm.trans (hActEq.trans hT))
  have hOneBitInternalFail (rival : PolyAgent piface) (hMem : PolyMemoryWithin rival 1)
      (hFroz : PolyFreezesWithWindowOnClass task.family rival 2 0) :
      PolyDeterministicFails task rival := Classical.byContradiction fun hNoFail => by
    have hF : PolyKernel.actionAt (world false) rival 0 2 = polyBitAct two false :=
      Classical.byContradiction fun h => hNoFail ⟨false, h⟩
    have hT : PolyKernel.actionAt (world true) rival 0 2 = polyBitAct two true :=
      Classical.byContradiction fun h => hNoFail ⟨true, h⟩
    have hMemNe : PolyKernel.memoryAt (world false) rival 0 2 ≠
        PolyKernel.memoryAt (world true) rival 0 2 := fun hEq => by
      have hActEq : PolyKernel.actionAt (world false) rival 0 2 =
          PolyKernel.actionAt (world true) rival 0 2 := by
        unfold PolyKernel.actionAt PolyKernel.perceptAt
        rw [hEq, hWorldState false rival 2, hWorldState true rival 2]
        rfl
      exact hBitNe (hF.symm.trans (hActEq.trans hT))
    rcases hMem with ⟨⟨enc, hInj⟩⟩
    have hInitIs : rival.initial = PolyKernel.memoryAt (world false) rival 0 2 ∨
        rival.initial = PolyKernel.memoryAt (world true) rival 0 2 := by
      have hNeVal : (enc (PolyKernel.memoryAt (world false) rival 0 2)).val ≠
          (enc (PolyKernel.memoryAt (world true) rival 0 2)).val :=
        fun hv => hMemNe (hInj (Fin.ext hv))
      match h0v : (enc rival.initial).val, (enc rival.initial).isLt,
          h1v : (enc (PolyKernel.memoryAt (world false) rival 0 2)).val,
          (enc (PolyKernel.memoryAt (world false) rival 0 2)).isLt,
          h2v : (enc (PolyKernel.memoryAt (world true) rival 0 2)).val,
          (enc (PolyKernel.memoryAt (world true) rival 0 2)).isLt with
      | 0, _, 0, _, _, _ => exact Or.inl (hInj (Fin.ext (h0v.trans h1v.symm)))
      | 1, _, 1, _, _, _ => exact Or.inl (hInj (Fin.ext (h0v.trans h1v.symm)))
      | 0, _, 1, _, 0, _ => exact Or.inr (hInj (Fin.ext (h0v.trans h2v.symm)))
      | 1, _, 0, _, 1, _ => exact Or.inr (hInj (Fin.ext (h0v.trans h2v.symm)))
      | _, _, 0, _, 0, _ => exact False.elim (hNeVal (h1v.trans h2v.symm))
      | _, _, 1, _, 1, _ => exact False.elim (hNeVal (h1v.trans h2v.symm))
      | _ + 2, h, _, _, _, _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h))
      | _, _, _ + 2, h, _, _ => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h))
      | _, _, _, _, _ + 2, h => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h))
    have hFrozInit : PolyFreezesWithWindowFrom rival rival.initial 0 :=
      hInitIs.elim (fun h => h.symm ▸ hFroz false) (fun h => h.symm ▸ hFroz true)
    exact hNoFail (hFrozen0Fail rival hFrozInit)
  ⟨task, learner, (by decide : 2 < 3), hLearnerMem, fun _ => hLearnerMeets,
    fun rival hFree => hFrozen0Fail rival (hFree.freezesWithWindowOnClass task.family 0 0 false),
    fun rival hReact => hFrozen0Fail rival (hReact.freezesWithWindowOnClass task.family 0 0 false),
    hOneBitInternalFail, hFreezeMeets,
    fun _ _ _ _ _ res =>
      (res.beatsFreezeAt learner hLearnerMem).elim fun idx hFail => hFail (hFreezeMeets idx)⟩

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
          requirePerceiving publicSolvers constituents naiveWiring coinFlip) :=
  let piface : PolyInterface :=
    { maxActions := ⟨4, Nat.zero_lt_succ 3⟩, maxTokens := 1, maxScalars := 0, signalCount := 0 }
  let mkPercept (tok : Features.SensorWord) : PolyPercept piface :=
    { obs := ⟨[tok], le_rfl, #v[], #v[]⟩, available := ActionMask.all piface.maxActions,
      reward := .zero, signals := #v[] }
  let quiet : PolyPercept piface := mkPercept ⟨0, 0⟩
  let cue (c : Fin 3) : PolyPercept piface := mkPercept ⟨0, c.val.toUInt64⟩
  let readCue (p : PolyPercept piface) : Fin 3 :=
    match p.obs.tokens with
    | w :: _ => if w.value == 1 then ⟨1, by decide⟩
      else if w.value == 2 then ⟨2, by decide⟩ else ⟨0, by decide⟩
    | [] => ⟨0, by decide⟩
  have hRead : ∀ c : Fin 3, readCue (cue c) = c
    | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl
  let worldOf (idx : Unit ⊕ Fin 3) : PolyWorld piface :=
    { State := Bool × Bool
      step s a := match idx with
        | Sum.inl () => (s.1 || decide (a.val / 2 = 1), s.2 || decide (a.val % 2 = 1))
        | Sum.inr c => (decide (a.val = c.val), decide (a.val = c.val))
      percept _ := match idx with | Sum.inl () => quiet | Sum.inr c => cue c }
  have hWorldIdxEq {a b : Unit ⊕ Fin 3} (hw : worldOf a = worldOf b) : a = b := by
    cases a with
    | inl u1 =>
      cases u1
      cases b with
      | inl u2 => cases u2; rfl
      | inr c =>
        have hStep : (false || decide ((3 : ℕ) / 2 = 1)) = decide ((3 : ℕ) = c.val) :=
          congrArg Prod.fst (congrFun (congrFun (eq_of_heq (PolyWorld.mk.inj hw).2.1)
            (false, false)) ⟨3, by decide⟩)
        have hTrue : (false || decide ((3 : ℕ) / 2 = 1)) = true := by decide
        exact False.elim (Bool.noConfusion
          ((hTrue.symm.trans hStep).trans (decide_eq_false (Nat.ne_of_gt c.isLt))))
    | inr c1 =>
      cases b with
      | inl u2 =>
        cases u2
        have hStep : decide ((3 : ℕ) = c1.val) = (false || decide ((3 : ℕ) / 2 = 1)) :=
          congrArg Prod.fst (congrFun (congrFun (eq_of_heq (PolyWorld.mk.inj hw).2.1)
            (false, false)) ⟨3, by decide⟩)
        have hTrue : (false || decide ((3 : ℕ) / 2 = 1)) = true := by decide
        exact False.elim (Bool.noConfusion
          ((decide_eq_false (Nat.ne_of_gt c1.isLt)).symm.trans (hStep.trans hTrue)))
      | inr c2 =>
        exact congrArg Sum.inr ((hRead c1).symm.trans
          ((congrArg readCue (congrFun (eq_of_heq (PolyWorld.mk.inj hw).2.2) (false, false))).trans
            (hRead c2)))
  let family : PolyWorldClass piface := ⟨Unit ⊕ Fin 3, worldOf, fun _ => (false, false)⟩
  let mkConst (choice : PolyAction piface) : PolyAgent piface :=
    { Memory := Unit, initial := ()
      act _ p := (safePolyAct p.available choice, ())
      legal _ p := safePolyAct_legal p.available choice }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Fin 2
      agent j := if j.val = 0 then mkConst ⟨2, by decide⟩ else mkConst ⟨1, by decide⟩ }
  let proj (j : Fin 2) (a : PolyAction piface) : Bool :=
    if j.val = 0 then decide (a.val / 2 = 1) else decide (a.val % 2 = 1)
  let combRaw (acts : Fin 2 → Bool) : PolyAction piface :=
    ⟨(if acts 0 then 2 else 0) + (if acts 1 then 1 else 0),
      by cases acts 0 <;> cases acts 1 <;> decide⟩
  let comb (mask : ActionMask piface.maxActions) (acts : Fin 2 → Bool) : PolyAction piface :=
    safePolyAct mask (combRaw acts)
  let parProd : PolyAgent piface :=
    parallelProductPolyAgentK (fun j : Fin 2 => constituents.agent j) (fun _ => Bool) proj comb
      (fun mask acts => safePolyAct_legal mask (combRaw acts))
  let cueAct (p : PolyPercept piface) : PolyAction piface :=
    ⟨(readCue p).val, Nat.lt_trans (readCue p).isLt (by decide)⟩
  let reactR : PolyAgent piface :=
    { Memory := Unit, initial := ()
      act _ p := (safePolyAct p.available (cueAct p), ())
      legal _ p := safePolyAct_legal p.available (cueAct p) }
  let coinFlip : SeededPolyAgent Bool piface := ⟨fun b => if b then reactR else parProd⟩
  let hpSpec : PolyHighProbSpec Bool piface family :=
    { dist := uniformBoolDist, horizon := 2, failBound := (1 : ℚ) / 2
      failBoundPos := half_bounds.1, failBoundLtOne := half_bounds.2
      Goal := fun _ tr => (tr 1).1 = (true, true)
      withinHorizon := fun _ _ _ hEq h => hEq 1 (by decide) ▸ h
      sameWorld := fun _ _ hw _ _ h => by have hIdx := hWorldIdxEq hw; subst hIdx; exact h }
  let erSpec : PolyExpectedRegretSpec Bool piface family :=
    { dist := uniformBoolDist
      regret := fun _ _ tr => if (tr 1).1 = (true, true) then 0 else 1
      regretNonneg := fun _ _ tr => by
        by_cases h : (tr 1).1 = (true, true)
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]; exact zero_le_one
      minHorizon := 1
      withinHorizon := fun _ _ hMin _ _ hEq => congrArg
        (fun p : (Bool × Bool) × PolyAction piface => if p.1 = (true, true) then (0 : ℚ) else 1)
        (hEq 1 hMin)
      bound := fun _ => (1 : ℚ) / 2
      sameWorld := fun _ _ hw _ _ _ => by have hIdx := hWorldIdxEq hw; subst hIdx; rfl }
  have hParWinsA :
      (polyTraceOf (worldOf (Sum.inl ())) parProd (false, false) 1).1 = (true, true) := by
    have hFun : (fun j : Fin 2 =>
        proj j ((constituents.agent j).act (constituents.agent j).initial quiet).1) =
        fun _ => true := funext fun ⟨jv, hj⟩ => match jv, hj with
      | 0, _ => (congrArg (proj 0) (safePolyAct_all ⟨2, by decide⟩)).trans (by decide)
      | 1, _ => (congrArg (proj 1) (safePolyAct_all ⟨1, by decide⟩)).trans (by decide)
    change (worldOf (Sum.inl ())).step (false, false)
        (safePolyAct (ActionMask.all piface.maxActions)
          (combRaw (fun j : Fin 2 =>
            proj j ((constituents.agent j).act (constituents.agent j).initial quiet).1))) =
      (true, true)
    rw [safePolyAct_all, hFun]
    dsimp only [worldOf, combRaw]
    decide
  have hReactWinsB (c : Fin 3) :
      (polyTraceOf (worldOf (Sum.inr c)) reactR (false, false) 1).1 = (true, true) := by
    have hA : safePolyAct (ActionMask.all piface.maxActions) (cueAct (cue c)) = cueAct (cue c) :=
      safePolyAct_all (cueAct (cue c))
    have hV : (safePolyAct (ActionMask.all piface.maxActions) (cueAct (cue c))).val = c.val :=
      (congrArg Fin.val hA).trans (congrArg Fin.val (hRead c))
    exact Prod.ext (decide_eq_true hV) (decide_eq_true hV)
  have hHalfZeroLe (x : ℚ) (hx : x ≤ 1) : ((1 : ℚ) / 2) * 0 + ((1 : ℚ) / 2) * x ≤ (1 : ℚ) / 2 :=
    by rw [mul_zero, zero_add]
       exact (mul_le_mul_of_nonneg_left hx (le_of_lt half_bounds.1)).trans_eq (mul_one _)
  have hHalfLeZero (x : ℚ) (hx : x ≤ 1) : ((1 : ℚ) / 2) * x + ((1 : ℚ) / 2) * 0 ≤ (1 : ℚ) / 2 :=
    by rw [mul_zero, add_zero]
       exact (mul_le_mul_of_nonneg_left hx (le_of_lt half_bounds.1)).trans_eq (mul_one _)
  have hMeetsHp : PolyMeetsHighProb hpSpec coinFlip := fun idx => by
    cases idx with
    | inl u =>
      cases u
      change uniformBoolDist.failProb (fun b =>
        ¬ (polyTraceOf (worldOf (Sum.inl ())) (coinFlip.agent b) (false, false) 1).1 =
          (true, true)) ≤ (1 : ℚ) / 2
      rw [uniformBoolDist.failProb_eq_expect_indicator, uniformBoolDist_expect]
      simp only [coinFlip, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (not_not.mpr hParWinsA)]
      exact hHalfZeroLe _ (by split <;> [exact le_rfl; exact zero_le_one])
    | inr c =>
      change uniformBoolDist.failProb (fun b =>
        ¬ (polyTraceOf (worldOf (Sum.inr c)) (coinFlip.agent b) (false, false) 1).1 =
          (true, true)) ≤ (1 : ℚ) / 2
      rw [uniformBoolDist.failProb_eq_expect_indicator, uniformBoolDist_expect]
      simp only [coinFlip, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (not_not.mpr (hReactWinsB c))]
      exact hHalfLeZero _ (by split <;> [exact le_rfl; exact zero_le_one])
  have hMeetsEr : PolyMeetsExpectedRegret (erSpec.upTo 2) coinFlip :=
    (polyMeetsExpectedRegret_upTo_iff erSpec 2 coinFlip).mpr fun idx _ _ _ => by
      change uniformBoolDist.expect (fun b =>
        if (polyTraceOf (worldOf idx) (coinFlip.agent b) (false, false) 1).1 = (true, true)
        then (0 : ℚ) else 1) ≤ (1 : ℚ) / 2
      rw [uniformBoolDist_expect]
      cases idx with
      | inl u =>
        cases u
        simp only [coinFlip, Bool.false_eq_true, ↓reduceIte, hParWinsA]
        exact hHalfZeroLe _ (by split <;> [exact zero_le_one; exact le_rfl])
      | inr c =>
        simp only [coinFlip, Bool.false_eq_true, ↓reduceIte, hReactWinsB c]
        exact hHalfLeZero _ (by split <;> [exact zero_le_one; exact le_rfl])
  have hConstFailsA : ∀ c : constituents.ConstituentId,
      (polyTraceOf (worldOf (Sum.inl ())) (constituents.agent c) (false, false) 1).1 ≠ (true, true)
    | ⟨0, _⟩, h =>
      have hF : ((worldOf (Sum.inl ())).step (false, false) ⟨2, by decide⟩).2 = false := by decide
      Bool.noConfusion (hF.symm.trans (congrArg Prod.snd
        ((congrArg (fun a => (worldOf (Sum.inl ())).step (false, false) a)
          (safePolyAct_all ⟨2, by decide⟩)).symm.trans h)))
    | ⟨1, _⟩, h =>
      have hF : ((worldOf (Sum.inl ())).step (false, false) ⟨1, by decide⟩).1 = false := by decide
      Bool.noConfusion (hF.symm.trans (congrArg Prod.fst
        ((congrArg (fun a => (worldOf (Sum.inl ())).step (false, false) a)
          (safePolyAct_all ⟨1, by decide⟩)).symm.trans h)))
  have hParCueIndep {RivalSeed : Type} {rivalDist : SeedDist RivalSeed}
      {k : ℕ} {member : Fin k → SeededPolyAgent RivalSeed piface}
      (hMix : ∀ j, IsPolyConstituentMixture constituents rivalDist (member j))
      {ActChan : Fin k → Type} {actProj : (j : Fin k) → PolyAction piface → ActChan j}
      {combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface}
      {combineLegal : ∀ mask acts, PolyAction.Legal mask (combine mask acts)}
      (s : RivalSeed) (hs : s ∈ rivalDist.support) (c1 c2 : Fin 3) :
      let prod := parallelProductPolyAgentK (fun j => (member j).agent s) ActChan actProj combine
        combineLegal
      (prod.act prod.initial (cue c1)).1 = (prod.act prod.initial (cue c2)).1 :=
    congrArg (combine (ActionMask.all piface.maxActions)) (funext fun j =>
      congrArg (actProj j) (by
        obtain ⟨⟨cv, hc⟩, hEq⟩ := hMix j s hs
        have hActEq :
            (((member j).agent s).act ((member j).agent s).initial (cue c1)).1 =
            (((member j).agent s).act ((member j).agent s).initial (cue c2)).1 := by
          rw [hEq]
          match cv, hc with | 0, _ => rfl | 1, _ => rfl
        exact hActEq))
  have hIndepSumGe2 (ag : PolyAgent piface)
      (hIndep : ∀ c1 c2 : Fin 3, (ag.act ag.initial (cue c1)).1 = (ag.act ag.initial (cue c2)).1) :
      (2 : ℚ) ≤
        (if (polyTraceOf (worldOf (Sum.inr ⟨0, by decide⟩)) ag (false, false) 1).1 = (true, true)
          then (0 : ℚ) else 1) +
        (if (polyTraceOf (worldOf (Sum.inr ⟨1, by decide⟩)) ag (false, false) 1).1 = (true, true)
          then (0 : ℚ) else 1) +
        (if (polyTraceOf (worldOf (Sum.inr ⟨2, by decide⟩)) ag (false, false) 1).1 = (true, true)
          then (0 : ℚ) else 1) := by
    let a0 : PolyAction piface := (ag.act ag.initial (cue ⟨0, by decide⟩)).1
    have hAt (c : Fin 3) :
        (if (polyTraceOf (worldOf (Sum.inr c)) ag (false, false) 1).1 = (true, true)
          then (0 : ℚ) else 1) = if decide (a0.val = c.val) then (0 : ℚ) else 1 := by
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
    obtain ⟨_, rivalDist, _, hMix, hLe⟩ := hDecomp (Sum.inl ())
    exact not_lt_of_ge (rivalDist.failProb_univ.symm.trans_le
      ((rivalDist.failProb_mono fun s hs _ => by
        obtain ⟨c, hEq⟩ := hMix s hs; rw [hEq]; exact hConstFailsA c).trans hLe)) half_bounds.2
  have hNonDecompEr : PolyExpectedRegretNonDecomposableOver (erSpec.upTo 2) constituents := by
    intro hDecomp
    obtain ⟨_, rivalDist, _, hMix, hLe⟩ := hDecomp (Sum.inl ())
    exact not_lt_of_ge ((rivalDist.expect_const 1).symm.trans_le
      ((rivalDist.expect_mono fun s hs => by
        obtain ⟨c, hEq⟩ := hMix s hs
        change (1 : ℚ) ≤ if (polyTraceOf (worldOf (Sum.inl ())) _ (false, false) 1).1 =
            (true, true) then (0 : ℚ) else 1
        rw [hEq, ite_eq_right (hConstFailsA c)]).trans (hLe 1 le_rfl))) half_bounds.2
  have hNonFactHp : PolyHighProbNonFactorizedOver hpSpec constituents :=
    fun _ rivalDist ⟨split⟩ => by
      have hMet := split.parallelProduct_meets
      have h0 := hMet (Sum.inr ⟨0, by decide⟩)
      have h1 := hMet (Sum.inr ⟨1, by decide⟩)
      have h2 := hMet (Sum.inr ⟨2, by decide⟩)
      dsimp only [PolyHighProbSpec.withDist, hpSpec, family] at h0 h1 h2
      rw [rivalDist.failProb_eq_expect_indicator] at h0 h1 h2
      have hIndEq (P : Prop) [Decidable P] :
          (letI := Classical.propDecidable; if ¬ P then (1 : ℚ) else 0) =
          if P then (0 : ℚ) else 1 := by
        by_cases h : P
        · rw [ite_eq_right (not_not.mpr h), ite_eq_left h]
        · rw [ite_eq_left h, ite_eq_right h]
      refine three_le_half_sum_impossible ?_ h0 h1 h2
      rw [← rivalDist.expect_add, ← rivalDist.expect_add]
      refine (rivalDist.expect_const (2 : ℚ)).symm.trans_le (rivalDist.expect_mono fun s hs => ?_)
      rw [hIndEq _, hIndEq _, hIndEq _]
      exact hIndepSumGe2 (split.parallelProduct.agent s)
        (hParCueIndep (combineLegal := split.combineLegal) split.memberMix s hs)
  have hNonFactEr : PolyExpectedRegretNonFactorizedOver erSpec 2 constituents :=
    fun _ rivalDist ⟨split⟩ => by
      have hMet := (polyMeetsExpectedRegret_upTo_iff _ 2 _).mp split.parallelProduct_meets
      have h0 := hMet (Sum.inr ⟨0, by decide⟩) 1 le_rfl (by decide)
      have h1 := hMet (Sum.inr ⟨1, by decide⟩) 1 le_rfl (by decide)
      have h2 := hMet (Sum.inr ⟨2, by decide⟩) 1 le_rfl (by decide)
      dsimp only [PolyExpectedRegretSpec.withDist, PolyExpectedRegretSpec.upTo,
        erSpec, family] at h0 h1 h2
      refine three_le_half_sum_impossible ?_ h0 h1 h2
      rw [← rivalDist.expect_add, ← rivalDist.expect_add]
      exact (rivalDist.expect_const (2 : ℚ)).symm.trans_le (rivalDist.expect_mono fun s hs =>
        hIndepSumGe2 (split.parallelProduct.agent s)
          (hParCueIndep (combineLegal := split.combineLegal) split.memberMix s hs))
  have hCoinTraceEq (Within : PolyAgent piface → Prop) (cutoff freezeWindow : ℕ)
      (requirePerceiving : Bool) (publicSolvers : PolyPublicSolverClass piface Within)
      (naiveWiring : PolySoundNaiveWiring piface Within constituents) :
      ∀ b ∈ uniformBoolDist.support, ∃ r : PolyAgent piface,
        IsPolyActiveRival .compositional family Within cutoff freezeWindow requirePerceiving
          publicSolvers constituents naiveWiring r ∧
        ∀ idx, polyTraceOf (family.world idx) r (family.start idx) =
          polyTraceOf (family.world idx) (coinFlip.agent b) (family.start idx)
    | false, _ =>
      have hProd : IsPolyConstituentParallelProduct constituents (coinFlip.agent false) :=
        ⟨2, id, fun _ => Bool, proj, comb, fun mask acts => safePolyAct_legal mask (combRaw acts),
          rfl⟩
      let ⟨router, hRouter, hTr⟩ := hProd.exists_traceEq_uncoupledRouter
      ⟨router, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hRouter⟩)))))),
        fun idx => hTr (family.world idx) (family.start idx)⟩
    | true, _ =>
      ⟨coinFlip.agent true,
        Or.inr (Or.inl ⟨fun p => safePolyAct p.available (cueAct p), fun _ _ => rfl⟩),
        fun _ => rfl⟩
  ⟨piface, family, hpSpec, erSpec, constituents, coinFlip, le_rfl, (by decide : 1 ≤ 2),
    hMeetsHp, hMeetsEr, hNonDecompHp, hNonFactHp, hNonDecompEr, hNonFactEr,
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
    rw [Nat.add_mod]
    match hMod : t % 2, Nat.mod_lt t (by decide : 0 < 2) with
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, h => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h))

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
          publicSolvers dupConstituents dupWiring candidate) :=
  let solver0 : PolyAgent piface := polyConstBitAgentF2 two false
  let solver1 : PolyAgent piface := polyConstBitAgentF2 two true
  have hSolver0Mem : PolyMemoryWithin solver0 2 := ⟨⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩⟩
  have hSolver1Mem : PolyMemoryWithin solver1 2 := ⟨⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩⟩
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Bool, agent b := if b then polyOneShotFlipAgent two else solver0 }
  let goodWiring : PolySoundNaiveWiring piface (fun a => PolyMemoryWithin a 2) constituents :=
    { Params := Unit, Admissible := fun _ => True, nonempty := ⟨(), trivial⟩
      members := fun _ => [false, true]
      wire := fun _ f =>
        polyPairToggleWiring (f false (List.Mem.head _))
          (f true (List.Mem.tail _ (List.Mem.head _)))
      within := fun _ _ =>
        ⟨⟨fun (m : Bool × Unit × Bool) =>
            ⟨(if m.1 then 2 else 0) + (if m.2.2 then 1 else 0),
              by cases m.1 <;> cases m.2.2 <;> decide⟩,
          fun m1 m2 hEq =>
            have hVal := congrArg Fin.val hEq
            have hb : m1.1 = m2.1 := (rawBits_div2 m1.1 m1.2.2).symm.trans
              ((congrArg (fun n => decide (n / 2 = 1)) hVal).trans (rawBits_div2 m2.1 m2.2.2))
            have hc : m1.2.2 = m2.2.2 := (rawBits_mod2 m1.1 m1.2.2).symm.trans
              ((congrArg (fun n => decide (n % 2 = 1)) hVal).trans (rawBits_mod2 m2.1 m2.2.2))
            Prod.ext hb (Prod.ext rfl hc)⟩⟩ }
  let constWiring : PolySoundNaiveWiring piface (fun a => PolyMemoryWithin a 2) constituents :=
    { Params := Unit, Admissible := fun _ => True, nonempty := ⟨(), trivial⟩
      members := fun _ => [false, true], wire := fun _ _ => solver0
      within := fun _ _ => hSolver0Mem }
  let ignoreSecondWiring :
      PolySoundNaiveWiring piface (fun a => PolyMemoryWithin a 2) constituents :=
    { Params := Unit, Admissible := fun _ => True, nonempty := ⟨(), trivial⟩
      members := fun _ => [false, true], wire := fun _ f => f false (List.Mem.head _)
      within := fun _ _ => hSolver0Mem }
  let snifferWiring : PolySoundNaiveWiring piface (fun a => PolyMemoryWithin a 2) constituents :=
    { Params := Unit, Admissible := fun _ => True, nonempty := ⟨(), trivial⟩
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
        rw [ite_eq_left ⟨rfl, rfl⟩]
        exact hSolver0Mem }
  let dupConstituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Bool, agent := fun _ => solver0 }
  let dupWiring : PolySoundNaiveWiring piface (fun a => PolyMemoryWithin a 2) dupConstituents :=
    { Params := Unit, Admissible := fun _ => True, nonempty := ⟨(), trivial⟩
      members := fun _ => [false, true]
      wire := fun _ f =>
        polyPairToggleWiring (f false (List.Mem.head _))
          (f true (List.Mem.tail _ (List.Mem.head _)))
      within := fun _ _ => by
        refine ⟨⟨fun (m : Bool × Unit × Unit) => ⟨if m.1 then 1 else 0, by cases m.1 <;> decide⟩,
          ?_⟩⟩
        rintro ⟨b1, ⟨⟩, ⟨⟩⟩ ⟨b2, ⟨⟩, ⟨⟩⟩ hEq
        cases b1 <;> cases b2
        · rfl
        · exact False.elim (Nat.zero_ne_one (congrArg Fin.val hEq))
        · exact False.elim (Nat.one_ne_zero (congrArg Fin.val hEq))
        · rfl }
  have hSafeF : safePolyAct quiet.available (polyBitAct two false) = polyBitAct two false :=
    (congrArg (fun m => safePolyAct m (polyBitAct two false)) quietAll).trans (safePolyAct_all _)
  have hSafeT : safePolyAct quiet.available (polyBitAct two true) = polyBitAct two true :=
    (congrArg (fun m => safePolyAct m (polyBitAct two true)) quietAll).trans (safePolyAct_all _)
  have hSafeNe : safePolyAct quiet.available (polyBitAct two false) ≠
      safePolyAct quiet.available (polyBitAct two true) := fun hEq =>
    Nat.zero_ne_one (congrArg Fin.val (hSafeF.symm.trans (hEq.trans hSafeT)))
  have hGoodCov : PolyNaiveWiringCoversDistinct (polyTwoPhaseClass quiet hit) 6 goodWiring :=
    ⟨(), trivial,
      fun f g hEq => polyPairToggleWiring_response_congr (hEq false (List.Mem.head _))
        (hEq true (List.Mem.tail _ (List.Mem.head _))),
      false, List.Mem.head _, true, List.Mem.tail _ (List.Mem.head _),
      Bool.noConfusion, ⟨true, 0, Nat.zero_le 6, Or.inr hSafeNe⟩,
      ⟨solver1, hSolver1Mem, true, 0, Nat.zero_le 6, Or.inr fun hEq => by
        have hSubF := polySubstConstituent_self (constituents := constituents)
          [false, true] false solver1 (List.Mem.head _)
        have hSubT := polySubstConstituent_ne (constituents := constituents)
          [false, true] (Bool.noConfusion : true ≠ false) solver1
          (List.Mem.tail _ (List.Mem.head _))
        change PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true)
            (polyPairToggleWiring (constituents.agent false) (constituents.agent true))
            (0, false) 0 =
          PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true)
            (polyPairToggleWiring
              (polySubstConstituent (constituents := constituents) [false, true] false solver1
                false (List.Mem.head _))
              (polySubstConstituent (constituents := constituents) [false, true] false solver1
                true (List.Mem.tail _ (List.Mem.head _)))) (0, false) 0 at hEq
        rw [hSubF, hSubT] at hEq
        exact hSafeNe hEq⟩,
      ⟨solver1, hSolver1Mem, true, 1, by decide, Or.inr fun hEq => by
        have hSubF := polySubstConstituent_ne (constituents := constituents)
          [false, true] (Bool.noConfusion : false ≠ true) solver1 (List.Mem.head _)
        have hSubT := polySubstConstituent_self (constituents := constituents)
          [false, true] true solver1 (List.Mem.tail _ (List.Mem.head _))
        change PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true)
            (polyPairToggleWiring (constituents.agent false) (constituents.agent true))
            (0, false) 1 =
          PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true)
            (polyPairToggleWiring
              (polySubstConstituent (constituents := constituents) [false, true] true solver1
                false (List.Mem.head _))
              (polySubstConstituent (constituents := constituents) [false, true] true solver1
                true (List.Mem.tail _ (List.Mem.head _)))) (0, false) 1 at hEq
        rw [hSubF, hSubT] at hEq
        have hL1 := polyActionAt_of_loop (polyLoop_step (t := 0)
          (polyLoop_0 (polyTwoPhaseWorld quiet hit true)
            (polyPairToggleWiring (constituents.agent false) (constituents.agent true))
            (0, false)) rfl)
        have hR1 := polyActionAt_of_loop (polyLoop_step (t := 0)
          (polyLoop_0 (polyTwoPhaseWorld quiet hit true)
            (polyPairToggleWiring (constituents.agent false) solver1) (0, false)) rfl)
        exact hSafeNe (hL1.symm.trans (hEq.trans hR1))⟩⟩
  have hNoConst : ¬ PolyNaiveWiringCoversDistinct (polyTwoPhaseClass quiet hit) 6 constWiring :=
    fun ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, hDiff⟩, _⟩ =>
      hDiff.elim (fun h => h rfl) (fun h => h rfl)
  have hNoIgnore :
      ¬ PolyNaiveWiringCoversDistinct (polyTwoPhaseClass quiet hit) 6 ignoreSecondWiring :=
    fun ⟨_, _, _, c₁, _, c₂, _, hNe, _, hDep1, hDep2⟩ =>
      have hSub (alt : PolyAgent piface) :
          ignoreSecondWiring.wire ()
              (polySubstConstituent (constituents := constituents) [false, true] true alt) =
            ignoreSecondWiring.wired () :=
        polySubstConstituent_ne (constituents := constituents) [false, true]
          Bool.noConfusion alt (List.Mem.head _)
      match c₁, c₂ with
      | false, false => hNe rfl
      | true, true => hNe rfl
      | false, true =>
        hDep2.elim fun alt ⟨_, _, _, _, hDiff⟩ =>
          (hSub alt ▸ hDiff).elim (fun h => h rfl) (fun h => h rfl)
      | true, false =>
        hDep1.elim fun alt ⟨_, _, _, _, hDiff⟩ =>
          (hSub alt ▸ hDiff).elim (fun h => h rfl) (fun h => h rfl)
  have hNoSniffer :
      ¬ PolyNaiveWiringCoversDistinct (polyTwoPhaseClass quiet hit) 6 snifferWiring := by
    rintro ⟨_, _, hExt, _⟩
    let solver0Dup : PolyAgent piface :=
      { Memory := Bool, initial := false
        act _ p := (safePolyAct p.available (polyBitAct two false), false)
        legal _ p := safePolyAct_legal p.available (polyBitAct two false) }
    have hDupNe : solver0Dup ≠ constituents.agent false := fun hEq =>
      bool_ne_unit (congrArg PolyAgent.Memory hEq)
    have hRespEq := hExt (fun c _ => constituents.agent c)
      (polySubstConstituent (constituents := constituents) [false, true] false solver0Dup)
      (fun c _ => by
        cases c
        · rw [polySubstConstituent_self (constituents := constituents)]; intro _ _; rfl
        · rw [polySubstConstituent_ne (constituents := constituents) [false, true]
            Bool.noConfusion]; intro _ _; rfl)
      (fun _ => quiet) 0
    have hW1 : snifferWiring.wire () (fun c _ => constituents.agent c) = solver0 := by
      let := Classical.propDecidable
      change (if constituents.agent false = constituents.agent false ∧
          constituents.agent true = constituents.agent true
        then solver0 else solver1) = solver0
      exact ite_eq_left ⟨rfl, rfl⟩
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
      exact ite_eq_right fun h => hDupNe h.1
    rw [hW1, hW2] at hRespEq
    exact hSafeNe hRespEq
  have hNoDup : ¬ PolyNaiveWiringCoversDistinct (polyTwoPhaseClass quiet hit) 6 dupWiring := by
    rintro ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, hNe | hNe⟩, _, _⟩ <;> exact hNe rfl
  ⟨constituents, goodWiring, constWiring, ignoreSecondWiring, snifferWiring,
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

private abbrev polyNatWorld {piface : PolyInterface}
    (per : ℕ → PolyPercept piface) : PolyWorld piface :=
  { State := ℕ, step := fun t _ => t + 1, percept := per }

private theorem polyNatWorld_stateAt {piface : PolyInterface}
    (per : ℕ → PolyPercept piface) (ag : PolyAgent piface) :
    ∀ t : ℕ, PolyKernel.stateAt (polyNatWorld per) ag 0 t = t
  | 0 => rfl
  | t + 1 =>
      (polyStateAt_step (polyNatWorld per) ag 0 t).trans
        (congrArg Nat.succ (polyNatWorld_stateAt per ag t))

private noncomputable def polyMuxLearner {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (isHit : PolyPercept piface → Bool)
    (sampleStep : ℕ) : PolyAgent piface :=
  { Memory := ℕ × Bool
    initial := (0, false)
    act m p :=
      let chosen := if 4 ≤ m.1 then polyBitAct two m.2 else polyBitAct two false
      (safePolyAct p.available chosen, (m.1 + 1, if m.1 = sampleStep then isHit p else m.2))
    legal _ p := safePolyAct_legal p.available _ }

private theorem polyMuxLearner_mem {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (isHit : PolyPercept piface → Bool)
    (sampleStep : ℕ) (per : ℕ → PolyPercept piface) :
    ∀ t : ℕ,
      PolyKernel.memoryAt (polyNatWorld per) (polyMuxLearner two isHit sampleStep) 0 t =
        (t, if sampleStep < t then isHit (per sampleStep) else false)
  | 0 => rfl
  | t + 1 => by
      have ih := polyMuxLearner_mem two isHit sampleStep per t
      refine (polyMemoryAt_step (polyNatWorld per) (polyMuxLearner two isHit sampleStep) 0 t).trans
        ?_
      change ((polyMuxLearner two isHit sampleStep).act
        (PolyKernel.memoryAt (polyNatWorld per) (polyMuxLearner two isHit sampleStep) 0 t)
        (per (PolyKernel.stateAt (polyNatWorld per) (polyMuxLearner two isHit sampleStep) 0 t))).2
        = _
      rw [ih, polyNatWorld_stateAt per (polyMuxLearner two isHit sampleStep) t]
      refine Prod.ext rfl ?_
      dsimp only [polyMuxLearner]
      by_cases ht : t = sampleStep
      · subst ht
        rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self t)]
      · by_cases hGt : sampleStep < t
        · rw [ite_eq_right ht, ite_eq_left hGt, ite_eq_left (Nat.lt_succ_of_lt hGt)]
        · have hNotGt' : ¬ sampleStep < t + 1 := fun h =>
            hGt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (Ne.symm ht))
          rw [ite_eq_right ht, ite_eq_right hGt, ite_eq_right hNotGt']

private theorem polyMuxLearner_actGe4 {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (isHit : PolyPercept piface → Bool)
    (sampleStep : ℕ) (hSample : sampleStep < 4) (per : ℕ → PolyPercept piface)
    (t : ℕ) (ht : 4 ≤ t) (hAv : (per t).available = ActionMask.all piface.maxActions) :
    ((polyMuxLearner two isHit sampleStep).act
      (PolyKernel.memoryAt (polyNatWorld per) (polyMuxLearner two isHit sampleStep) 0 t)
      (per t)).1 = polyBitAct two (isHit (per sampleStep)) := by
  rw [polyMuxLearner_mem two isHit sampleStep per t]
  have hGt : sampleStep < t := Nat.lt_of_lt_of_le hSample ht
  dsimp only [polyMuxLearner]
  rw [ite_eq_left ht, ite_eq_left hGt, hAv, safePolyAct_all]

private noncomputable abbrev polyMuxConstituents {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (isHit : PolyPercept piface → Bool) :
    PolyUncomposedConstituents piface :=
  { ConstituentId := Bool
    agent := fun b => if b then polyMuxLearner two isHit 3 else polyMuxLearner two isHit 2 }

private noncomputable def polyClockedPercept {piface : PolyInterface}
    (quiet hit : PolyPercept piface) (ab : Bool × Bool) (t : ℕ) : PolyPercept piface :=
  if t = 2 then (if ab.1 then hit else quiet)
  else if t = 3 then (if ab.2 then hit else quiet)
  else quiet

private noncomputable def polyMuxPercept {piface : PolyInterface}
    (quiet hit : PolyPercept piface) (ab : Bool × Bool) (t : ℕ) : PolyPercept piface :=
  if t = 2 then (if ab.1 then hit else quiet)
  else if t = 3 then (if ab.2 then hit else quiet)
  else if t = 5 then hit
  else quiet

private theorem polyClockedPercept_avail {piface : PolyInterface}
    (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (hitAll : hit.available = ActionMask.all piface.maxActions)
    (ab : Bool × Bool) (t : ℕ) :
    (polyClockedPercept quiet hit ab t).available = ActionMask.all piface.maxActions := by
  dsimp only [polyClockedPercept]
  split
  · cases ab.1 <;> assumption
  · split
    · cases ab.2 <;> assumption
    · exact quietAll

private theorem polyMuxPercept_avail {piface : PolyInterface}
    (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (hitAll : hit.available = ActionMask.all piface.maxActions)
    (ab : Bool × Bool) (t : ℕ) :
    (polyMuxPercept quiet hit ab t).available = ActionMask.all piface.maxActions := by
  dsimp only [polyMuxPercept]
  split
  · cases ab.1 <;> assumption
  · split
    · cases ab.2 <;> assumption
    · split
      · exact hitAll
      · exact quietAll

private theorem polyMuxWorld_inj {piface : PolyInterface}
    (quiet hit : PolyPercept piface) (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true)
    (per : Bool × Bool → ℕ → PolyPercept piface)
    (h2 : ∀ ab, per ab 2 = if ab.1 then hit else quiet)
    (h3 : ∀ ab, per ab 3 = if ab.2 then hit else quiet)
    {ab₁ ab₂ : Bool × Bool}
    (hw : polyNatWorld (per ab₁) = polyNatWorld (per ab₂)) : ab₁ = ab₂ := by
  have hCond : ∀ b : Bool, isHit (if b then hit else quiet) = b := fun b => by
    cases b <;> assumption
  have hP := eq_of_heq (PolyWorld.mk.inj hw).2.2
  have h2Eq : isHit (if ab₁.1 then hit else quiet) = isHit (if ab₂.1 then hit else quiet) := by
    rw [← h2 ab₁, ← h2 ab₂]
    exact congrArg isHit (congrFun hP 2)
  have h3Eq : isHit (if ab₁.2 then hit else quiet) = isHit (if ab₂.2 then hit else quiet) := by
    rw [← h3 ab₁, ← h3 ab₂]
    exact congrArg isHit (congrFun hP 3)
  exact Prod.ext
    ((hCond ab₁.1).symm.trans (h2Eq.trans (hCond ab₂.1)))
    ((hCond ab₁.2).symm.trans (h3Eq.trans (hCond ab₂.2)))

private noncomputable def polyMuxTaskOf {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true)
    (per : Bool × Bool → ℕ → PolyPercept piface)
    (h2 : ∀ ab, per ab 2 = if ab.1 then hit else quiet)
    (h3 : ∀ ab, per ab 3 = if ab.2 then hit else quiet) : PolyTask piface :=
  { family := ⟨Bool × Bool, fun ab => polyNatWorld (per ab), fun _ => 0⟩
    horizon := 6
    Goal ab tr := (tr 4).2 = polyBitAct two ab.1 ∧ (tr 5).2 = polyBitAct two ab.2
    withinHorizon _ tr₁ tr₂ hEq h := by
      rw [← hEq 4 (by decide), ← hEq 5 (by decide)]
      exact h
    sameWorld _ _ hw _ _ h := by
      have hEq := polyMuxWorld_inj quiet hit isHit quietFalse hitTrue per h2 h3 hw
      subst hEq
      exact h }

private theorem polyMuxRouter_loop {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (isHit : PolyPercept piface → Bool)
    (per : ℕ → PolyPercept piface)
    (comb : ℕ → PolyPercept piface → ((j : Fin 2) → PolyAction piface) → PolyAction piface)
    (combLeg : ∀ s p acts, PolyAction.Legal p.available (comb s p acts)) :
    ∀ t : ℕ,
      PolyKernel.loop (polyNatWorld per)
        (uncoupledConstituentRouterPolyK
          (fun j : Fin 2 => (polyMuxConstituents two isHit).agent (decide (j.val = 1)))
          (fun _ => PolyAction piface) (fun _ a => a) (fun _ _ _ => true) comb combLeg) 0 t =
        (t, (t, fun j : Fin 2 =>
          PolyKernel.memoryAt (polyNatWorld per)
            ((polyMuxConstituents two isHit).agent (decide (j.val = 1))) 0 t))
  | 0 => rfl
  | t + 1 => by
      have ih := polyMuxRouter_loop two isHit per comb combLeg t
      change PolyKernel.interact (polyNatWorld per) _
        (PolyKernel.loop (polyNatWorld per) _ 0 t) = _
      rw [ih]
      refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
      let ag := (polyMuxConstituents two isHit).agent (decide (j.val = 1))
      change (ag.act (PolyKernel.memoryAt (polyNatWorld per) ag 0 t) (per t)).2 =
        (ag.act (PolyKernel.memoryAt (polyNatWorld per) ag 0 t)
          (per (PolyKernel.stateAt (polyNatWorld per) ag 0 t))).2
      rw [polyNatWorld_stateAt per ag t]

private theorem polyClockedRouter_wiring_loop {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (isHit : PolyPercept piface → Bool) (ab : Bool × Bool) :
    let router := uncoupledConstituentRouterPolyK
      (fun j : Fin 2 => (polyMuxConstituents two isHit).agent (decide (j.val = 1)))
      (fun _ => PolyAction piface) (fun _ a => a) (fun _ _ _ => true)
      (fun step p acts => safePolyAct p.available (if step % 2 = 0 then acts 0 else acts 1))
      (fun _ p _ => safePolyAct_legal p.available _)
    let wiring := polyPairToggleWiring (polyMuxLearner two isHit 2) (polyMuxLearner two isHit 3)
    ∀ t : ℕ,
      PolyKernel.loop (polyNatWorld (polyClockedPercept quiet hit ab)) router 0 t =
        (t, (t, fun j : Fin 2 =>
          match j with
          | ⟨0, _⟩ =>
              (PolyKernel.loop (polyNatWorld (polyClockedPercept quiet hit ab)) wiring 0 t).2.2.1
          | ⟨1, _⟩ =>
              (PolyKernel.loop (polyNatWorld (polyClockedPercept quiet hit ab))
                wiring 0 t).2.2.2)) ∧
      (PolyKernel.loop (polyNatWorld (polyClockedPercept quiet hit ab)) wiring 0 t).1 = t ∧
      (PolyKernel.loop (polyNatWorld (polyClockedPercept quiet hit ab)) wiring 0 t).2.1 =
        decide (t % 2 = 1)
  | 0 =>
      ⟨Prod.ext rfl (Prod.ext rfl (funext fun ⟨j, hj⟩ => match j, hj with
        | 0, _ => rfl | 1, _ => rfl)), rfl, rfl⟩
  | t + 1 => by
      dsimp only
      let w := polyNatWorld (polyClockedPercept quiet hit ab)
      let wiring := polyPairToggleWiring (polyMuxLearner two isHit 2) (polyMuxLearner two isHit 3)
      rcases polyClockedRouter_wiring_loop two quiet hit isHit ab t with ⟨hRLoop, hWSt, hWTog⟩
      refine ⟨?_, ?_, ?_⟩
      · change PolyKernel.interact w _ (PolyKernel.loop w _ 0 t) = _
        rw [hRLoop]
        refine Prod.ext rfl (Prod.ext rfl (funext fun ⟨j, hj⟩ => ?_))
        match j, hj with
        | 0, _ =>
          change ((polyMuxLearner two isHit 2).act
              (PolyKernel.loop w wiring 0 t).2.2.1 (polyClockedPercept quiet hit ab t)).2 =
            ((polyMuxLearner two isHit 2).act
              (PolyKernel.loop w wiring 0 t).2.2.1
              (polyClockedPercept quiet hit ab (PolyKernel.loop w wiring 0 t).1)).2
          rw [hWSt]
        | 1, _ =>
          change ((polyMuxLearner two isHit 3).act
              (PolyKernel.loop w wiring 0 t).2.2.2 (polyClockedPercept quiet hit ab t)).2 =
            ((polyMuxLearner two isHit 3).act
              (PolyKernel.loop w wiring 0 t).2.2.2
              (polyClockedPercept quiet hit ab (PolyKernel.loop w wiring 0 t).1)).2
          rw [hWSt]
      · change (PolyKernel.loop w wiring 0 t).1 + 1 = t + 1
        rw [hWSt]
      · change (!(PolyKernel.loop w wiring 0 t).2.1) = decide ((t + 1) % 2 = 1)
        rw [hWTog, Nat.add_mod]
        match hMod : t % 2, Nat.mod_lt t (by decide : 0 < 2) with
        | 0, _ => rfl
        | 1, _ => rfl
        | _ + 2, h => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h))

private theorem polyClockedRouter_traceEq {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (hitAll : hit.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool) (ab : Bool × Bool) :
    polyTraceOf (polyNatWorld (polyClockedPercept quiet hit ab))
      (uncoupledConstituentRouterPolyK
        (fun j : Fin 2 => (polyMuxConstituents two isHit).agent (decide (j.val = 1)))
        (fun _ => PolyAction piface) (fun _ a => a) (fun _ _ _ => true)
        (fun step p acts => safePolyAct p.available (if step % 2 = 0 then acts 0 else acts 1))
        (fun _ p _ => safePolyAct_legal p.available _)) 0 =
    polyTraceOf (polyNatWorld (polyClockedPercept quiet hit ab))
      (polyPairToggleWiring (polyMuxLearner two isHit 2) (polyMuxLearner two isHit 3)) 0 := by
  funext t
  let w := polyNatWorld (polyClockedPercept quiet hit ab)
  let wiring := polyPairToggleWiring (polyMuxLearner two isHit 2) (polyMuxLearner two isHit 3)
  rcases polyClockedRouter_wiring_loop two quiet hit isHit ab t with ⟨hRLoop, hWSt, hWTog⟩
  dsimp only [polyTraceOf, PolyKernel.stateAt, PolyKernel.actionAt, PolyKernel.memoryAt,
    PolyKernel.perceptAt]
  rw [hRLoop, hWSt]
  refine Prod.ext rfl ?_
  change safePolyAct (polyClockedPercept quiet hit ab t).available
    (if t % 2 = 0 then
        ((polyMuxLearner two isHit 2).act (PolyKernel.loop w wiring 0 t).2.2.1
          (polyClockedPercept quiet hit ab t)).1
      else
        ((polyMuxLearner two isHit 3).act (PolyKernel.loop w wiring 0 t).2.2.2
          (polyClockedPercept quiet hit ab t)).1) =
    (if (PolyKernel.loop w wiring 0 t).2.1 then
      ((polyMuxLearner two isHit 3).act (PolyKernel.loop w wiring 0 t).2.2.2
        (polyClockedPercept quiet hit ab t)).1
    else
      ((polyMuxLearner two isHit 2).act (PolyKernel.loop w wiring 0 t).2.2.1
        (polyClockedPercept quiet hit ab t)).1)
  rw [polyClockedPercept_avail quiet hit quietAll hitAll ab t, safePolyAct_all, hWTog]
  match hMod : t % 2, Nat.mod_lt t (by decide : 0 < 2) with
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, h => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_add_lt_add_right h))

private theorem polyMux_nonDecomp_aux {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (isHit : PolyPercept piface → Bool)
    (per : ℕ → PolyPercept piface)
    (hAv4 : (per 4).available = ActionMask.all piface.maxActions)
    (hAv5 : (per 5).available = ActionMask.all piface.maxActions)
    (hP2 : isHit (per 2) = true) (hP3 : isHit (per 3) = false) (c : Bool) :
    ¬ ((polyTraceOf (polyNatWorld per) ((polyMuxConstituents two isHit).agent c) 0 4).2 =
        polyBitAct two true ∧
      (polyTraceOf (polyNatWorld per) ((polyMuxConstituents two isHit).agent c) 0 5).2 =
        polyBitAct two false) := by
  intro ⟨h4, h5⟩
  have hBitNe : polyBitAct two false ≠ polyBitAct two true := fun hEq =>
    Nat.zero_ne_one (congrArg Fin.val hEq)
  cases c
  · change ((polyMuxLearner two isHit 2).act
        (PolyKernel.memoryAt (polyNatWorld per) (polyMuxLearner two isHit 2) 0 5)
        (per (PolyKernel.stateAt (polyNatWorld per) (polyMuxLearner two isHit 2) 0 5))).1 =
      polyBitAct two false at h5
    rw [polyNatWorld_stateAt per (polyMuxLearner two isHit 2) 5,
      polyMuxLearner_actGe4 two isHit 2 (by decide) per 5 (by decide) hAv5, hP2] at h5
    exact hBitNe h5.symm
  · change ((polyMuxLearner two isHit 3).act
        (PolyKernel.memoryAt (polyNatWorld per) (polyMuxLearner two isHit 3) 0 4)
        (per (PolyKernel.stateAt (polyNatWorld per) (polyMuxLearner two isHit 3) 0 4))).1 =
      polyBitAct two true at h4
    rw [polyNatWorld_stateAt per (polyMuxLearner two isHit 3) 4,
      polyMuxLearner_actGe4 two isHit 3 (by decide) per 4 le_rfl hAv4, hP3] at h4
    exact hBitNe h4

private theorem polyMux_parFail_aux {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (isHit : PolyPercept piface → Bool)
    (per : ℕ → PolyPercept piface)
    (hAv4 : (per 4).available = ActionMask.all piface.maxActions)
    (hAv5 : (per 5).available = ActionMask.all piface.maxActions)
    (r : PolyAgent piface)
    (hR : IsPolyConstituentParallelProduct (polyMuxConstituents two isHit) r) :
    ¬ ((polyTraceOf (polyNatWorld per) r 0 4).2 = polyBitAct two true ∧
      (polyTraceOf (polyNatWorld per) r 0 5).2 = polyBitAct two false) := by
  rcases hR with ⟨k, member, ActChan, actProj, combine, combineLegal, rfl⟩
  intro ⟨h4, h5⟩
  have hLoop4 := polyNatStepWorld_parallelProduct_loop per
    (fun j => (polyMuxConstituents two isHit).agent (member j))
    ActChan actProj combine combineLegal 4
  have hLoop5 := polyNatStepWorld_parallelProduct_loop per
    (fun j => (polyMuxConstituents two isHit).agent (member j))
    ActChan actProj combine combineLegal 5
  have hEqAct :
      PolyKernel.actionAt (polyNatWorld per)
        (parallelProductPolyAgentK (fun j => (polyMuxConstituents two isHit).agent (member j))
          ActChan actProj combine combineLegal) 0 4 =
      PolyKernel.actionAt (polyNatWorld per)
        (parallelProductPolyAgentK (fun j => (polyMuxConstituents two isHit).agent (member j))
          ActChan actProj combine combineLegal) 0 5 := by
    dsimp only [PolyKernel.actionAt, PolyKernel.memoryAt, PolyKernel.perceptAt,
      PolyKernel.stateAt, polyNatWorld]
    rw [hLoop4, hLoop5]
    dsimp only [parallelProductPolyAgentK]
    rw [hAv4, hAv5]
    congr 1
    funext j
    cases member j
    · change actProj j ((polyMuxLearner two isHit 2).act
          (PolyKernel.memoryAt (polyNatWorld per) (polyMuxLearner two isHit 2) 0 4) (per 4)).1 =
        actProj j ((polyMuxLearner two isHit 2).act
          (PolyKernel.memoryAt (polyNatWorld per) (polyMuxLearner two isHit 2) 0 5) (per 5)).1
      rw [polyMuxLearner_actGe4 two isHit 2 (by decide) per 4 le_rfl hAv4,
        polyMuxLearner_actGe4 two isHit 2 (by decide) per 5 (by decide) hAv5]
    · change actProj j ((polyMuxLearner two isHit 3).act
          (PolyKernel.memoryAt (polyNatWorld per) (polyMuxLearner two isHit 3) 0 4) (per 4)).1 =
        actProj j ((polyMuxLearner two isHit 3).act
          (PolyKernel.memoryAt (polyNatWorld per) (polyMuxLearner two isHit 3) 0 5) (per 5)).1
      rw [polyMuxLearner_actGe4 two isHit 3 (by decide) per 4 le_rfl hAv4,
        polyMuxLearner_actGe4 two isHit 3 (by decide) per 5 (by decide) hAv5]
  exact Nat.zero_ne_one (congrArg Fin.val (h5.symm.trans (hEqAct.symm.trans h4)))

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
  let constituents := polyMuxConstituents two isHit
  let clockedTask := polyMuxTaskOf two quiet hit isHit quietFalse hitTrue
    (polyClockedPercept quiet hit) (fun _ => rfl) (fun _ => rfl)
  let muxTask := polyMuxTaskOf two quiet hit isHit quietFalse hitTrue
    (polyMuxPercept quiet hit) (fun _ => rfl) (fun _ => rfl)
  let clockedWiring :=
    polyPairToggleWiring (polyMuxLearner two isHit 2) (polyMuxLearner two isHit 3)
  let clockedComb : ℕ → PolyPercept piface → ((j : Fin 2) → PolyAction piface) →
      PolyAction piface :=
    fun step p acts => safePolyAct p.available (if step % 2 = 0 then acts 0 else acts 1)
  let muxComb : ℕ → PolyPercept piface → ((j : Fin 2) → PolyAction piface) →
      PolyAction piface :=
    fun _ p acts => safePolyAct p.available (if isHit p then acts 1 else acts 0)
  let clockedRouter := uncoupledConstituentRouterPolyK
    (fun j : Fin 2 => constituents.agent (decide (j.val = 1)))
    (fun _ => PolyAction piface) (fun _ a => a) (fun _ _ _ => true)
    clockedComb (fun _ p _ => safePolyAct_legal p.available _)
  let perceptMux := uncoupledConstituentRouterPolyK
    (fun j : Fin 2 => constituents.agent (decide (j.val = 1)))
    (fun _ => PolyAction piface) (fun _ a => a) (fun _ _ _ => true)
    muxComb (fun _ p _ => safePolyAct_legal p.available _)
  have hCond : ∀ b : Bool, isHit (if b then hit else quiet) = b := fun b => by
    cases b <;> assumption
  have hClockedMeets : PolyDeterministicMeets clockedTask ⟨fun _ : Unit => clockedRouter⟩ := by
    rintro _ ⟨a, b⟩
    have hLoop := polyMuxRouter_loop two isHit (polyClockedPercept quiet hit (a, b))
      clockedComb (fun _ p _ => safePolyAct_legal p.available _)
    dsimp only [clockedTask, polyMuxTaskOf, polyTraceOf, PolyKernel.actionAt, PolyKernel.memoryAt,
      PolyKernel.perceptAt, PolyKernel.stateAt]
    constructor
    · change (clockedRouter.act
        (PolyKernel.loop (polyNatWorld (polyClockedPercept quiet hit (a, b))) clockedRouter 0 4).2
        (polyClockedPercept quiet hit (a, b)
          (PolyKernel.loop (polyNatWorld (polyClockedPercept quiet hit (a, b)))
            clockedRouter 0 4).1)).1 = _
      rw [hLoop 4]
      dsimp only [clockedRouter, uncoupledConstituentRouterPolyK, clockedComb]
      rw [polyClockedPercept_avail quiet hit quietAll hitAll (a, b) 4, safePolyAct_all,
        ite_eq_left (by decide : 4 % 2 = 0)]
      exact (polyMuxLearner_actGe4 two isHit 2 (by decide) (polyClockedPercept quiet hit (a, b)) 4
        le_rfl (polyClockedPercept_avail quiet hit quietAll hitAll (a, b) 4)).trans
        (congrArg (polyBitAct two) (hCond a))
    · change (clockedRouter.act
        (PolyKernel.loop (polyNatWorld (polyClockedPercept quiet hit (a, b))) clockedRouter 0 5).2
        (polyClockedPercept quiet hit (a, b)
          (PolyKernel.loop (polyNatWorld (polyClockedPercept quiet hit (a, b)))
            clockedRouter 0 5).1)).1 = _
      rw [hLoop 5]
      dsimp only [clockedRouter, uncoupledConstituentRouterPolyK, clockedComb]
      rw [polyClockedPercept_avail quiet hit quietAll hitAll (a, b) 5, safePolyAct_all,
        ite_eq_right (by decide : 5 % 2 ≠ 0)]
      exact (polyMuxLearner_actGe4 two isHit 3 (by decide) (polyClockedPercept quiet hit (a, b)) 5
        (by decide) (polyClockedPercept_avail quiet hit quietAll hitAll (a, b) 5)).trans
        (congrArg (polyBitAct two) (hCond b))
  have hMuxMeets : PolyDeterministicMeets muxTask ⟨fun _ : Unit => perceptMux⟩ := by
    rintro _ ⟨a, b⟩
    have hLoop := polyMuxRouter_loop two isHit (polyMuxPercept quiet hit (a, b))
      muxComb (fun _ p _ => safePolyAct_legal p.available _)
    dsimp only [muxTask, polyMuxTaskOf, polyTraceOf, PolyKernel.actionAt, PolyKernel.memoryAt,
      PolyKernel.perceptAt, PolyKernel.stateAt]
    constructor
    · change (perceptMux.act
        (PolyKernel.loop (polyNatWorld (polyMuxPercept quiet hit (a, b))) perceptMux 0 4).2
        (polyMuxPercept quiet hit (a, b)
          (PolyKernel.loop (polyNatWorld (polyMuxPercept quiet hit (a, b)))
            perceptMux 0 4).1)).1 = _
      rw [hLoop 4]
      dsimp only [perceptMux, uncoupledConstituentRouterPolyK, muxComb]
      have hIs4 : isHit (polyMuxPercept quiet hit (a, b) 4) = false := quietFalse
      rw [polyMuxPercept_avail quiet hit quietAll hitAll (a, b) 4, safePolyAct_all,
        ite_eq_right (Bool.eq_false_iff.mp hIs4)]
      exact (polyMuxLearner_actGe4 two isHit 2 (by decide) (polyMuxPercept quiet hit (a, b)) 4
        le_rfl (polyMuxPercept_avail quiet hit quietAll hitAll (a, b) 4)).trans
        (congrArg (polyBitAct two) (hCond a))
    · change (perceptMux.act
        (PolyKernel.loop (polyNatWorld (polyMuxPercept quiet hit (a, b))) perceptMux 0 5).2
        (polyMuxPercept quiet hit (a, b)
          (PolyKernel.loop (polyNatWorld (polyMuxPercept quiet hit (a, b)))
            perceptMux 0 5).1)).1 = _
      rw [hLoop 5]
      dsimp only [perceptMux, uncoupledConstituentRouterPolyK, muxComb]
      have hIs5 : isHit (polyMuxPercept quiet hit (a, b) 5) = true := hitTrue
      rw [polyMuxPercept_avail quiet hit quietAll hitAll (a, b) 5, safePolyAct_all,
        ite_eq_left hIs5]
      exact (polyMuxLearner_actGe4 two isHit 3 (by decide) (polyMuxPercept quiet hit (a, b)) 5
        (by decide) (polyMuxPercept_avail quiet hit quietAll hitAll (a, b) 5)).trans
        (congrArg (polyBitAct two) (hCond b))
  have hClockedIsRouter : IsPolyConstituentUncoupledRouter constituents clockedRouter :=
    ⟨2, fun j => decide (j.val = 1), fun _ => PolyAction piface, fun _ a => a, fun _ _ _ => true,
      clockedComb, fun _ p _ => safePolyAct_legal p.available _, rfl⟩
  have hMuxIsRouter : IsPolyConstituentUncoupledRouter constituents perceptMux :=
    ⟨2, fun j => decide (j.val = 1), fun _ => PolyAction piface, fun _ a => a, fun _ _ _ => true,
      muxComb, fun _ p _ => safePolyAct_legal p.available _, rfl⟩
  exact ⟨constituents, clockedTask, muxTask, clockedWiring, clockedRouter, perceptMux,
    (by decide : 2 ≤ 6), (by decide : 2 ≤ 6),
    fun _ ab => polyClockedRouter_traceEq two quiet hit quietAll hitAll isHit ab ▸
      hClockedMeets () ab,
    hClockedMeets, hClockedIsRouter,
    fun ab => polyClockedRouter_traceEq two quiet hit quietAll hitAll isHit ab,
    fun ⟨cover, hCov⟩ => polyMux_nonDecomp_aux two isHit
      (polyClockedPercept quiet hit (true, false))
      (polyClockedPercept_avail quiet hit quietAll hitAll (true, false) 4)
      (polyClockedPercept_avail quiet hit quietAll hitAll (true, false) 5)
      hitTrue quietFalse (cover (true, false)) (hCov (true, false)),
    fun r hR => ⟨(true, false), polyMux_parFail_aux two isHit
      (polyClockedPercept quiet hit (true, false))
      (polyClockedPercept_avail quiet hit quietAll hitAll (true, false) 4)
      (polyClockedPercept_avail quiet hit quietAll hitAll (true, false) 5) r hR⟩,
    hMuxMeets, hMuxIsRouter,
    fun ⟨cover, hCov⟩ => polyMux_nonDecomp_aux two isHit (polyMuxPercept quiet hit (true, false))
      (polyMuxPercept_avail quiet hit quietAll hitAll (true, false) 4)
      (polyMuxPercept_avail quiet hit quietAll hitAll (true, false) 5)
      hitTrue quietFalse (cover (true, false)) (hCov (true, false)),
    fun r hR => ⟨(true, false), polyMux_parFail_aux two isHit
      (polyMuxPercept quiet hit (true, false))
      (polyMuxPercept_avail quiet hit quietAll hitAll (true, false) 4)
      (polyMuxPercept_avail quiet hit quietAll hitAll (true, false) 5) r hR⟩,
    fun _ _ _ _ _ _ _ res =>
      let ⟨idx, hFail⟩ := res.beatsUncoupledRouter rfl clockedRouter hClockedIsRouter
      hFail (hClockedMeets () idx),
    fun _ _ _ _ _ _ _ res =>
      let ⟨idx, hFail⟩ := res.beatsUncoupledRouter rfl perceptMux hMuxIsRouter
      hFail (hMuxMeets () idx)⟩

private noncomputable def polySelectedOnlyConstituents {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) : PolyUncomposedConstituents piface :=
  { ConstituentId := Bool
    agent b := if b then polyOneShotFlipAgent two else polyConstBitAgentF2 two false }

private noncomputable def polySelectedOnlyRoute {piface : PolyInterface}
    (isHit : PolyPercept piface → Bool) (step : ℕ) (p : PolyPercept piface) : Fin 2 :=
  if (step = 3 ∧ isHit p) ∨ step = 4 then ⟨1, by decide⟩ else ⟨0, by decide⟩

private noncomputable abbrev polySelectedOnlyRouter {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (isHit : PolyPercept piface → Bool) :
    PolyAgent piface :=
  selectedOnlyConstituentRouterPolyK
    (fun j : Fin 2 => (polySelectedOnlyConstituents two).agent (decide (j.val = 1)))
    (polySelectedOnlyRoute isHit)

private theorem polySelectedOnlyRoute_ne {piface : PolyInterface}
    (isHit : PolyPercept piface → Bool) {step : ℕ} (h3 : step ≠ 3) (h4 : step ≠ 4)
    (p : PolyPercept piface) : polySelectedOnlyRoute isHit step p = ⟨0, by decide⟩ :=
  ite_eq_right fun h => h.elim (fun h1 => h3 h1.1) h4

private theorem polySelectedOnlyRouter_meets {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    PolyDeterministicMeets (polyTwoPhaseTaskF2 quiet hit)
      ⟨fun _ : Unit => polySelectedOnlyRouter two isHit⟩ := by
  intro _ (secret : Bool)
  let w := polyTwoPhaseWorld quiet hit secret
  let router := polySelectedOnlyRouter two isHit
  have hStepIdx : ∀ t, (PolyKernel.memoryAt w router (0, false) t).1 = t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      exact (congrArg Prod.fst (polyMemoryAt_step w router (0, false) t)).trans
        (congrArg Nat.succ ih)
  have hMemStep : ∀ t,
      (PolyKernel.memoryAt w router (0, false) (t + 1)).2 1 =
        if decide ((1 : Fin 2) =
            polySelectedOnlyRoute isHit t (PolyKernel.perceptAt w router (0, false) t))
        then true else (PolyKernel.memoryAt w router (0, false) t).2 1 := fun t => by
    have hM := congrArg (fun m : router.Memory => m.2 1) (polyMemoryAt_step w router (0, false) t)
    change (PolyKernel.memoryAt w router (0, false) (t + 1)).2 1 =
      if decide ((1 : Fin 2) =
          polySelectedOnlyRoute isHit (PolyKernel.memoryAt w router (0, false) t).1
            (PolyKernel.perceptAt w router (0, false) t)) then true
      else (PolyKernel.memoryAt w router (0, false) t).2 1 at hM
    rw [hStepIdx t] at hM
    exact hM
  have hM1 : (PolyKernel.memoryAt w router (0, false) 1).2 1 = false := by
    rw [hMemStep 0, polySelectedOnlyRoute_ne isHit (by decide) (by decide)]; rfl
  have hM2 : (PolyKernel.memoryAt w router (0, false) 2).2 1 = false := by
    rw [hMemStep 1, polySelectedOnlyRoute_ne isHit (by decide) (by decide)]; exact hM1
  have hM3 : (PolyKernel.memoryAt w router (0, false) 3).2 1 = false := by
    rw [hMemStep 2, polySelectedOnlyRoute_ne isHit (by decide) (by decide)]; exact hM2
  have hS2 : PolyKernel.stateAt w router (0, false) 2 = (2, false) :=
    (polyTwoPhase_state_even quiet hit secret router).1
  have hS4 : PolyKernel.stateAt w router (0, false) 4 = (4, false) :=
    (polyTwoPhase_state_even quiet hit secret router).2
  have hA2 : PolyKernel.actionAt w router (0, false) 2 = polyBitAct two false := by
    have hFst := selectedOnlyConstituentRouterPolyK_act_fst
      (fun j : Fin 2 => (polySelectedOnlyConstituents two).agent (decide (j.val = 1)))
      (polySelectedOnlyRoute isHit)
      (PolyKernel.memoryAt w router (0, false) 2) (PolyKernel.perceptAt w router (0, false) 2)
    change (router.act (PolyKernel.memoryAt w router (0, false) 2)
      (PolyKernel.perceptAt w router (0, false) 2)).1 = _
    rw [hFst, hStepIdx 2, polySelectedOnlyRoute_ne isHit (by decide) (by decide)]
    have hP2 : PolyKernel.perceptAt w router (0, false) 2 = quiet := by
      unfold PolyKernel.perceptAt; rw [hS2]; rfl
    rw [hP2]
    change safePolyAct quiet.available (polyBitAct two false) = polyBitAct two false
    rw [quietAll, safePolyAct_all]
  have hS3 : PolyKernel.stateAt w router (0, false) 3 = (3, !secret) :=
    (polyStateAt_step w router (0, false) 2).trans (by rw [hS2, hA2]; cases secret <;> rfl)
  have hM4 : (PolyKernel.memoryAt w router (0, false) 4).2 1 = !secret := by
    have hP3 : PolyKernel.perceptAt w router (0, false) 3 = if !secret then hit else quiet := by
      unfold PolyKernel.perceptAt; rw [hS3]; rfl
    refine (hMemStep 3).trans ?_
    rw [hP3, hM3]
    have hR3 : polySelectedOnlyRoute isHit 3 (if !secret then hit else quiet) =
        if !secret then 1 else 0 := by
      cases secret
      · exact ite_eq_left (Or.inl ⟨rfl, hitTrue⟩)
      · exact ite_eq_right fun h => h.elim
          (fun h1 => Bool.noConfusion (quietFalse.symm.trans h1.2))
          (fun h2 => (by decide : 3 ≠ 4) h2)
    rw [hR3]
    cases secret <;> rfl
  have hA4 : PolyKernel.actionAt w router (0, false) 4 = polyBitAct two secret := by
    have hFst := selectedOnlyConstituentRouterPolyK_act_fst
      (fun j : Fin 2 => (polySelectedOnlyConstituents two).agent (decide (j.val = 1)))
      (polySelectedOnlyRoute isHit)
      (PolyKernel.memoryAt w router (0, false) 4) (PolyKernel.perceptAt w router (0, false) 4)
    change (router.act (PolyKernel.memoryAt w router (0, false) 4)
      (PolyKernel.perceptAt w router (0, false) 4)).1 = _
    rw [hFst, hStepIdx 4]
    have hR4 : polySelectedOnlyRoute isHit 4 (PolyKernel.perceptAt w router (0, false) 4) = 1 :=
      ite_eq_left (Or.inr rfl)
    rw [hR4]
    have hP4 : PolyKernel.perceptAt w router (0, false) 4 = quiet := by
      unfold PolyKernel.perceptAt; rw [hS4]; rfl
    rw [hP4]
    change safePolyAct quiet.available
      (polyBitAct two (!((PolyKernel.memoryAt w router (0, false) 4).2 1))) = _
    rw [quietAll, safePolyAct_all, hM4, Bool.not_not]
  exact (polyTwoPhase_state5_snd quiet hit secret router).trans (by
    rw [hA4]; cases secret <;> rfl)

private theorem polySelectedOnly_nonDecomp {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions) :
    PolyNonDecomposableOver (polyTwoPhaseTaskF2 quiet hit) (polySelectedOnlyConstituents two) := by
  rintro ⟨cover, hCover⟩
  have hT := hCover true
  cases hCT : cover true
  · rw [hCT] at hT
    have hS4 := (polyTwoPhase_state_even quiet hit true (polyConstBitAgentF2 two false)).2
    have hAct : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true)
        (polyConstBitAgentF2 two false) (0, false) 4 = polyBitAct two false := by
      unfold PolyKernel.actionAt PolyKernel.perceptAt
      rw [hS4]
      change safePolyAct quiet.available (polyBitAct two false) = polyBitAct two false
      rw [quietAll, safePolyAct_all]
    have hEq : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true)
        (polyConstBitAgentF2 two false) (0, false) 5).2 = true := hT
    rw [polyTwoPhase_state5_snd quiet hit true _, hAct] at hEq
    exact Bool.noConfusion hEq
  · rw [hCT] at hT
    have hS4 := (polyTwoPhase_state_even quiet hit true (polyOneShotFlipAgent two)).2
    have hMem4 : PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true)
        (polyOneShotFlipAgent two) (0, false) 4 = true :=
      polyMemoryAt_step (polyTwoPhaseWorld quiet hit true) (polyOneShotFlipAgent two) (0, false) 3
    have hAct : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true)
        (polyOneShotFlipAgent two) (0, false) 4 = polyBitAct two false := by
      unfold PolyKernel.actionAt PolyKernel.perceptAt
      rw [hS4, hMem4]
      change safePolyAct quiet.available (polyBitAct two false) = polyBitAct two false
      rw [quietAll, safePolyAct_all]
    have hEq : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true)
        (polyOneShotFlipAgent two) (0, false) 5).2 = true := hT
    rw [polyTwoPhase_state5_snd quiet hit true _, hAct] at hEq
    exact Bool.noConfusion hEq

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
          requirePerceiving publicSolvers constituents naiveWiring candidate) :=
  let constituents := polySelectedOnlyConstituents two
  let router := polySelectedOnlyRouter two isHit
  have hConstFree : ∀ c, PolyExperienceFree (constituents.agent c) := fun c => by
    cases c
    · exact ⟨id, fun _ _ => rfl⟩
    · exact ⟨fun _ => true, fun _ _ => rfl⟩
  have hMeets := polySelectedOnlyRouter_meets two quiet hit quietAll isHit quietFalse hitTrue
  have hIsRouter : IsPolyConstituentUncoupledRouter constituents router :=
    selectedOnlyConstituentRouterPolyK_isUncoupledRouter constituents
      (fun j : Fin 2 => decide (j.val = 1)) (polySelectedOnlyRoute isHit)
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
  ⟨constituents, router, hConstFree, hMeets, hIsRouter,
    fun hFree =>
      let ⟨idx, hFail⟩ := polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit router
        (hFree.freezesWithWindowOnClass (polyTwoPhaseClass quiet hit) 2 0)
      hFail (hMeets () idx),
    polySelectedOnly_nonDecomp two quiet hit quietAll,
    fun r hPar => by
      obtain ⟨k, member, ActChan, actProj, combine, combineLegal, rfl⟩ := hPar
      obtain ⟨idx, hFail⟩ := hClockedFail k member ActChan actProj (fun _ _ => true)
        (fun _ p acts => combine p.available acts) (fun _ p acts => combineLegal p.available acts)
      exact ⟨idx, fun hMet => hFail (by
        rw [uncoupledConstituentRouterPolyK_alwaysOn_trace_eq]; exact hMet)⟩,
    hClockedFail,
    fun _ _ _ _ _ _ _ res =>
      let ⟨idx, hFail⟩ := res.beatsUncoupledRouter rfl router hIsRouter
      hFail (hMeets () idx)⟩

private def polyPacTrapLen (δ : ℚ) : ℕ :=
  Nat.log 2 δ.den + 1

private theorem polyPacTrapLen_pos (δ : ℚ) : 0 < polyPacTrapLen δ :=
  Nat.succ_pos _

private theorem inv_two_pow_polyPacTrapLen_le {δ : ℚ} (hPos : 0 < δ) :
    (1 : ℚ) / ((2 ^ polyPacTrapLen δ : ℕ) : ℚ) ≤ δ := by
  have hDenLt : δ.den < 2 ^ polyPacTrapLen δ :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) δ.den
  have hDenPosQ : (0 : ℚ) < (δ.den : ℚ) := Nat.cast_pos'.mpr δ.den_pos
  have hDenLeQ : (δ.den : ℚ) ≤ ((2 ^ polyPacTrapLen δ : ℕ) : ℚ) :=
    Nat.cast_le.mpr (Nat.le_of_lt hDenLt)
  have hPowPosQ : (0 : ℚ) < ((2 ^ polyPacTrapLen δ : ℕ) : ℚ) :=
    Nat.cast_pos'.mpr (Nat.two_pow_pos _)
  have hOneLeNum : (1 : ℚ) ≤ (δ.num : ℚ) := by
    have h1 : (1 : ℤ) ≤ δ.num := Int.add_one_le_iff.mpr (Rat.num_pos.mpr hPos)
    exact_mod_cast h1
  have hStep1 : (1 : ℚ) / ((2 ^ polyPacTrapLen δ : ℕ) : ℚ) ≤ (1 : ℚ) / (δ.den : ℚ) := by
    rw [div_le_div_iff₀ hPowPosQ hDenPosQ, one_mul, one_mul]
    exact hDenLeQ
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
    cases h0 : f 0
    · simp only [polyPacBitsNat, h0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        Nat.testBit_zero, Nat.mul_mod_right]
      rfl
    · simp only [polyPacBitsNat, h0, ↓reduceIte, Nat.testBit_zero, Nat.mul_add_mod]
      rfl
  | n + 1, j + 1, hj => by
    cases h0 : f 0
    · simp only [polyPacBitsNat, h0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)]
      exact polyPacBitsNat_testBit (fun i => f (i + 1)) n j (Nat.lt_of_succ_lt_succ hj)
    · simp only [polyPacBitsNat, h0, ↓reduceIte, Nat.testBit_succ,
        Nat.mul_add_div (by decide : 0 < 2)]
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
  | t + 1 =>
    (congrArg Prod.fst
      (polyStateAt_step (polyPacTrapWorld two quiet hit idx) agent (0, true) t)).trans
      (congrArg Nat.succ (polyPacTrapWorld_state_fst two quiet hit idx agent t))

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
      (⟨t, Nat.lt_succ_of_le ht⟩, if k + 1 < t then decide (idx.1 = some (k + 1)) else false)
  | 0, _ => rfl
  | t + 1, ht => by
    have ih := polyPacTrapLearner_mem two quiet hit isHit quietFalse hitTrue k seed idx t
      (Nat.le_of_succ_le ht)
    refine (polyMemoryAt_step (polyPacTrapWorld two quiet hit idx)
      (polyPacTrapLearner two isHit k seed) (0, true) t).trans ?_
    rw [ih, polyPacTrapWorld_percept_eq]
    have hLt : t + 1 < k + 4 := Nat.lt_succ_of_le ht
    refine Prod.ext (by dsimp only [polyPacTrapLearner]; simp only [hLt, ↓reduceDIte]) ?_
    dsimp only [polyPacTrapLearner]
    by_cases hEqK1 : t = k + 1
    · subst hEqK1
      have hGt : k + 1 < k + 1 + 1 := Nat.lt_succ_self (k + 1)
      rw [ite_eq_left rfl, ite_eq_left hGt]
      by_cases hCue : idx.1 = some (k + 1)
      · rw [ite_eq_left hCue, hitTrue, decide_eq_true hCue]
      · rw [ite_eq_right hCue, quietFalse, decide_eq_false hCue]
    · rw [ite_eq_right hEqK1]
      by_cases hGt : k + 1 < t
      · rw [ite_eq_left hGt, ite_eq_left (Nat.lt_succ_of_lt hGt)]
      · have hNotGt' : ¬ k + 1 < t + 1 := fun h =>
          hGt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (Ne.symm hEqK1))
        rw [ite_eq_right hGt, ite_eq_right hNotGt']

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
    let w := polyPacTrapWorld two quiet hit idx
    let a := polyPacTrapLearner two isHit k seed
    have ih := polyPacTrapLearner_trapState two quiet hit quietAll hitAll isHit quietFalse
      hitTrue k seed idx t (Nat.le_of_succ_le ht)
    have hMem := polyPacTrapLearner_mem two quiet hit isHit quietFalse hitTrue k seed idx t
      (Nat.le_trans (Nat.le_of_succ_le ht) (Nat.le_add_right k 3))
    have hFst := polyPacTrapWorld_state_fst two quiet hit idx a t
    have hAvail : (PolyKernel.perceptAt w a (0, true) t).available =
        ActionMask.all piface.maxActions := by
      rw [polyPacTrapWorld_percept_eq]
      split <;> assumption
    have hAct : PolyKernel.actionAt w a (0, true) t = polyBitAct two (seed.val.testBit t) := by
      unfold PolyKernel.actionAt
      rw [hMem]
      generalize PolyKernel.perceptAt w a (0, true) t = p at hAvail ⊢
      dsimp only [a, polyPacTrapLearner]
      have hLtK : t < k := ht
      rw [hAvail, safePolyAct_all, ite_eq_left hLtK]
    rw [show (PolyKernel.stateAt w a (0, true) (t + 1)).2 =
      ((PolyKernel.stateAt w a (0, true) t).2 &&
        decide (((PolyKernel.actionAt w a (0, true) t).val == 1) =
          idx.2.testBit (PolyKernel.stateAt w a (0, true) t).1)) from
      congrArg Prod.snd (polyStateAt_step w a (0, true) t)]
    rw [hAct, hFst, Bool.and_eq_true, ih, decide_eq_true_eq]
    have hBitVal : ((polyBitAct two (seed.val.testBit t)).val == 1) = seed.val.testBit t := by
      cases seed.val.testBit t <;> rfl
    rw [hBitVal]
    constructor
    · rintro ⟨hPrev, hCurr⟩ j hj
      by_cases hEq : j = t
      · rw [hEq]
        exact hCurr
      · exact hPrev j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hEq)
    · intro hAll
      exact ⟨fun j hj => hAll j (Nat.lt_trans hj (Nat.lt_succ_self t)), hAll t (Nat.lt_succ_self t)⟩

private theorem polyPacTrapWorld_stateAt_succ_snd {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (idx : Option ℕ × ℕ) (a : PolyAgent piface) (s : ℕ × Bool) (t : ℕ) :
    (PolyKernel.stateAt (polyPacTrapWorld two quiet hit idx) a s (t + 1)).2 =
      ((PolyKernel.stateAt (polyPacTrapWorld two quiet hit idx) a s t).2 &&
        decide (((PolyKernel.actionAt (polyPacTrapWorld two quiet hit idx) a s t).val == 1) =
          idx.2.testBit (PolyKernel.stateAt (polyPacTrapWorld two quiet hit idx) a s t).1)) := rfl

private theorem polyPacTrapWorld_inj {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true)
    {i₁ i₂ : Option ℕ × ℕ}
    (hw : polyPacTrapWorld two quiet hit i₁ = polyPacTrapWorld two quiet hit i₂) : i₁ = i₂ := by
  rcases i₁ with ⟨c1, tr1⟩
  rcases i₂ with ⟨c2, tr2⟩
  have hStep := eq_of_heq (PolyWorld.mk.inj hw).2.1
  have hPercept := eq_of_heq (PolyWorld.mk.inj hw).2.2
  have hTrEq : tr1 = tr2 := Nat.eq_of_testBit_eq fun t => by
    have hEv := congrArg Prod.snd (congrFun (congrFun hStep (t, true)) (polyBitAct two true))
    change (true && decide (true = tr1.testBit t)) =
      (true && decide (true = tr2.testBit t)) at hEv
    cases hb1 : tr1.testBit t <;> cases hb2 : tr2.testBit t
    · rfl
    · rw [hb1, hb2] at hEv; exact Bool.noConfusion hEv
    · rw [hb1, hb2] at hEv; exact Bool.noConfusion hEv
    · rfl
  have hCEq : c1 = c2 := by
    cases c1 with
    | none =>
      cases c2 with
      | none => rfl
      | some b =>
        have hEv : isHit (if (none : Option ℕ) = some b then hit else quiet) =
            isHit (if some b = some b then hit else quiet) :=
          congrArg isHit (congrFun hPercept (b, true))
        rw [ite_eq_right (fun h => by cases h), ite_eq_left rfl, quietFalse, hitTrue] at hEv
        exact Bool.noConfusion hEv
    | some a =>
      cases c2 with
      | none =>
        have hEv : isHit (if some a = some a then hit else quiet) =
            isHit (if (none : Option ℕ) = some a then hit else quiet) :=
          congrArg isHit (congrFun hPercept (a, true))
        rw [ite_eq_left rfl, ite_eq_right (fun h => by cases h), hitTrue, quietFalse] at hEv
        exact Bool.noConfusion hEv
      | some b =>
        by_cases hab : a = b
        · exact congrArg some hab
        · have hEv : isHit (if some a = some a then hit else quiet) =
              isHit (if some b = some a then hit else quiet) :=
            congrArg isHit (congrFun hPercept (a, true))
          have hba : some b ≠ some a := fun h => hab (Option.some.inj h).symm
          rw [ite_eq_left rfl, ite_eq_right hba, hitTrue, quietFalse] at hEv
          exact Bool.noConfusion hEv
  exact Prod.ext hCEq hTrEq

private def polyPacGrowGoal {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (δ : ℚ) (idx : (polyPacTrapClass two quiet hit).Index)
    (tr : ℕ → ((polyPacTrapClass two quiet hit).world idx).State × PolyAction piface) : Prop :=
  (tr (polyPacTrapLen δ)).1.2 = false ∧
  (tr (polyPacTrapLen δ + 3)).2 =
    polyBitAct two (decide (idx.1 = some (polyPacTrapLen δ + 1)))

private theorem polyPacGrow_candReadout {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (hitAll : hit.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true)
    (δ : ℚ) (s : Fin (2 ^ polyPacTrapLen δ)) (idx : Option ℕ × ℕ) :
    (polyTraceOf (polyPacTrapWorld two quiet hit idx)
      (polyPacTrapLearner two isHit (polyPacTrapLen δ) s) (0, true)
      (polyPacTrapLen δ + 3)).2 =
      polyBitAct two (decide (idx.1 = some (polyPacTrapLen δ + 1))) := by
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
  have hNotLt : ¬ polyPacTrapLen δ + 3 < polyPacTrapLen δ :=
    Nat.not_lt.mpr (Nat.le_add_right _ 3)
  have hGt : polyPacTrapLen δ + 1 < polyPacTrapLen δ + 3 :=
    Nat.add_lt_add_left (by decide : 1 < 3) _
  generalize PolyKernel.perceptAt (polyPacTrapWorld two quiet hit idx)
      (polyPacTrapLearner two isHit (polyPacTrapLen δ) s) (0, true)
      (polyPacTrapLen δ + 3) = p at hAvail ⊢
  dsimp only [polyPacTrapLearner]
  rw [hAvail, safePolyAct_all, ite_eq_right hNotLt, ite_eq_left rfl, ite_eq_left hGt]

private theorem polyPacGrow_candFailIff {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (hitAll : hit.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true)
    (δ : ℚ) (idx : Option ℕ × ℕ) (s : Fin (2 ^ polyPacTrapLen δ)) :
    ¬ polyPacGrowGoal two quiet hit δ idx
        (polyTraceOf (polyPacTrapWorld two quiet hit idx)
          (polyPacTrapLearner two isHit (polyPacTrapLen δ) s) (0, true)) ↔
      s = ⟨idx.2 % 2 ^ polyPacTrapLen δ, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
  have hRead := polyPacGrow_candReadout two quiet hit quietAll hitAll isHit quietFalse hitTrue
    δ s idx
  have hTrap := polyPacTrapLearner_trapState two quiet hit quietAll hitAll isHit quietFalse
    hitTrue (polyPacTrapLen δ) s idx (polyPacTrapLen δ) le_rfl
  have hMod := polyTestBit_eq_iff_eq_mod_two_pow (k := polyPacTrapLen δ) (b := idx.2) s.isLt
  constructor
  · intro hFail
    have hNotF : (PolyKernel.stateAt (polyPacTrapWorld two quiet hit idx)
        (polyPacTrapLearner two isHit (polyPacTrapLen δ) s) (0, true)
        (polyPacTrapLen δ)).2 ≠ false := fun hF => hFail ⟨hF, hRead⟩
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
    have hTrue := hTrap.mpr (hMod.mpr (congrArg Fin.val hEq))
    have hFalse : (PolyKernel.stateAt (polyPacTrapWorld two quiet hit idx)
        (polyPacTrapLearner two isHit (polyPacTrapLen δ) s) (0, true)
        (polyPacTrapLen δ)).2 = false := hMet.1
    rw [hTrue] at hFalse
    exact Bool.noConfusion hFalse

private noncomputable def polyPacGrowPublicSolvers (piface : PolyInterface) :
    PolyPublicSolverClass piface (fun _ => True) :=
  { Params := Unit, Admissible := fun _ => True, nonempty := ⟨(), trivial⟩,
    solver := fun _ => polyConstZeroAgentF2, within := fun _ _ => trivial }

private noncomputable def polyPacGrowConstituents (piface : PolyInterface) :
    PolyUncomposedConstituents piface :=
  { ConstituentId := Empty, agent := fun e => nomatch e }

private noncomputable def polyPacGrowNaiveWiring (piface : PolyInterface) :
    PolySoundNaiveWiring piface (fun _ => True) (polyPacGrowConstituents piface) :=
  { Params := Unit, Admissible := fun _ => True, nonempty := ⟨(), trivial⟩,
    members := fun _ => [], wire := fun _ _ => polyConstZeroAgentF2, within := fun _ _ => trivial }

private theorem polyPacGrow_rivalFailsPair {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (δ : ℚ) (rival : PolyAgent piface)
    (hRiv : IsPolyActiveRival .monolithicTrackB (polyPacTrapClass two quiet hit) (fun _ => True)
      (polyPacTrapLen δ) 0 false (polyPacGrowPublicSolvers piface)
      (polyPacGrowConstituents piface) (polyPacGrowNaiveWiring piface) rival) :
    ¬ polyPacGrowGoal two quiet hit δ (none, 0)
        (polyTraceOf (polyPacTrapWorld two quiet hit (none, 0)) rival (0, true)) ∨
    ¬ polyPacGrowGoal two quiet hit δ (some (polyPacTrapLen δ + 1), 0)
        (polyTraceOf (polyPacTrapWorld two quiet hit (some (polyPacTrapLen δ + 1), 0))
          rival (0, true)) := by
  let k := polyPacTrapLen δ
  let w0 := polyPacTrapWorld two quiet hit (none, 0)
  let w1 := polyPacTrapWorld two quiet hit (some (k + 1), 0)
  have hNoneNe : ∀ n : ℕ, (none : Option ℕ) ≠ some n := fun _ h => nomatch h
  have hPer0 : ∀ t, PolyKernel.perceptAt w0 rival (0, true) t = quiet := fun t =>
    (polyPacTrapWorld_percept_eq two quiet hit (none, 0) rival t).trans
      (ite_eq_right (hNoneNe t))
  have hPer1 : ∀ t, t ≠ k + 1 → PolyKernel.perceptAt w1 rival (0, true) t = quiet := fun t hne =>
    (polyPacTrapWorld_percept_eq two quiet hit (some (k + 1), 0) rival t).trans
      (ite_eq_right fun h => hne (Option.some.inj h).symm)
  have hActEqFails :
      PolyKernel.actionAt w0 rival (0, true) (k + 3) =
        PolyKernel.actionAt w1 rival (0, true) (k + 3) →
      ¬ polyPacGrowGoal two quiet hit δ (none, 0) (polyTraceOf w0 rival (0, true)) ∨
      ¬ polyPacGrowGoal two quiet hit δ (some (k + 1), 0) (polyTraceOf w1 rival (0, true)) := by
    intro hEq
    by_cases h0 : polyPacGrowGoal two quiet hit δ (none, 0) (polyTraceOf w0 rival (0, true))
    · right
      intro h1
      have hA0 : PolyKernel.actionAt w0 rival (0, true) (k + 3) = polyBitAct two false :=
        h0.2.trans (congrArg (polyBitAct two) (decide_eq_false (hNoneNe (k + 1))))
      have hA1 : PolyKernel.actionAt w1 rival (0, true) (k + 3) = polyBitAct two true :=
        h1.2.trans (congrArg (polyBitAct two) (decide_eq_true rfl))
      exact Nat.zero_ne_one (congrArg Fin.val (hA0.symm.trans (hEq.trans hA1)))
    · exact Or.inl h0
  have hK3NeK1 : k + 3 ≠ k + 1 := Nat.ne_of_gt (Nat.add_lt_add_left (by decide : 1 < 3) k)
  have hFreeFails : ∀ (a : PolyAgent piface), PolyExperienceFree a →
      PolyKernel.actionAt w0 a (0, true) (k + 3) = PolyKernel.actionAt w1 a (0, true) (k + 3) := by
    rintro a ⟨adv, hLaw⟩
    have hMemEq : ∀ t,
        PolyKernel.memoryAt w0 a (0, true) t = PolyKernel.memoryAt w1 a (0, true) t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        exact (polyMemoryAt_step w0 a (0, true) t).trans
          ((hLaw _ _).trans ((congrArg adv ih).trans
            ((hLaw _ _).symm.trans (polyMemoryAt_step w1 a (0, true) t).symm)))
    unfold PolyKernel.actionAt
    rw [hMemEq (k + 3), polyPacTrapWorld_percept_eq, polyPacTrapWorld_percept_eq,
      ite_eq_right (hNoneNe (k + 3)),
      ite_eq_right (fun h => hK3NeK1 (Option.some.inj h).symm)]
  rcases hRiv with hFree | ⟨rule, hReact⟩ | ⟨hFalse, _⟩ | hExt |
      ⟨_, _, rfl⟩ | ⟨hScope, _⟩ | ⟨hScope, _⟩ | ⟨hScope, _⟩
  · exact hActEqFails (hFreeFails rival hFree)
  · refine hActEqFails ?_
    unfold PolyKernel.actionAt
    rw [hReact, hReact, hPer0 (k + 3), hPer1 (k + 3) hK3NeK1]
  · exact Bool.noConfusion hFalse
  · obtain ⟨w, hw, hFroz⟩ := hExt.freezesWithWindowOnClass (polyPacTrapClass two quiet hit)
    have hW0 : w = 0 := Nat.eq_zero_of_le_zero hw
    subst hW0
    refine hActEqFails ?_
    have hMemEq : ∀ t, t ≤ k →
        PolyKernel.memoryAt w0 rival (0, true) t = PolyKernel.memoryAt w1 rival (0, true) t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        have hMid :
            (rival.act (PolyKernel.memoryAt w0 rival (0, true) t)
                (PolyKernel.perceptAt w0 rival (0, true) t)).2 =
              (rival.act (PolyKernel.memoryAt w1 rival (0, true) t)
                (PolyKernel.perceptAt w1 rival (0, true) t)).2 := by
          rw [ih (Nat.le_of_succ_le ht), hPer0 t,
            hPer1 t (Nat.ne_of_lt (Nat.lt_trans ht (Nat.lt_succ_self k)))]
        exact (polyMemoryAt_step w0 rival (0, true) t).trans
          (hMid.trans (polyMemoryAt_step w1 rival (0, true) t).symm)
    refine (hFroz (none, 0)).actionAt_eq_of_recent_eq (later := 3) (hMemEq k le_rfl)
      fun j hle hwin => ?_
    have hj : j = 3 := Nat.le_antisymm hle hwin
    subst hj
    change PolyKernel.perceptAt w0 rival (0, true) (k + 3) =
      PolyKernel.perceptAt w1 rival (0, true) (k + 3)
    rw [hPer0 (k + 3), hPer1 (k + 3) hK3NeK1]
  · exact hActEqFails (hFreeFails polyConstZeroAgentF2 ⟨id, fun _ _ => rfl⟩)
  · exact Frame2Scope.noConfusion hScope
  · exact Frame2Scope.noConfusion hScope
  · exact Frame2Scope.noConfusion hScope

private theorem polyPacGrow_horizonUnbounded (N : ℕ) :
    ∃ δ : ℚ, 0 < δ ∧ δ ≤ (1 : ℚ) / 4 ∧ N ≤ polyPacTrapLen δ + 3 := by
  let q : ℕ := 2 ^ (N + 2)
  have hQPosN : 0 < q := Nat.two_pow_pos (N + 2)
  let δ : ℚ := ⟨1, q, Nat.ne_of_gt hQPosN, Nat.coprime_one_left q⟩
  have hDeltaEq : δ = (1 : ℚ) / (q : ℚ) := by
    have hND := (Rat.num_div_den δ).symm
    rw [show (δ.num : ℚ) = 1 from Int.cast_one] at hND
    exact hND
  have hQPos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos'.mpr hQPosN
  have hDeltaPos : 0 < δ := hDeltaEq ▸ div_pos zero_lt_one hQPos
  have hFourLeQ : (4 : ℚ) ≤ (q : ℚ) := by
    have h4 : 4 ≤ q := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_left 2 N)
    exact (Nat.cast_ofNat (n := 4) (R := ℚ)).symm ▸ Nat.cast_le.mpr h4
  have hDeltaLe : δ ≤ (1 : ℚ) / 4 := by
    rw [hDeltaEq, div_le_iff₀ hQPos]
    exact (div_mul_cancel₀ (1 : ℚ) (by decide : (4 : ℚ) ≠ 0)).symm.trans_le
      (mul_le_mul_of_nonneg_left hFourLeQ (le_of_lt quarter_bounds.1))
  refine ⟨δ, hDeltaPos, hDeltaLe, ?_⟩
  have hLog : Nat.log 2 q = N + 2 := Nat.log_pow (by decide : 1 < 2) (N + 2)
  change N ≤ Nat.log 2 q + 1 + 3
  rw [hLog]
  exact Nat.le_trans (Nat.le_add_right N 2) (Nat.le_add_right (N + 2) 4)

private theorem polyPacGrow_detFails {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (δ : ℚ) (det : PolyAgent piface) :
    ∃ i : (polyPacTrapClass two quiet hit).Index,
      ¬ polyPacGrowGoal two quiet hit δ i
          (polyTraceOf ((polyPacTrapClass two quiet hit).world i) det
            ((polyPacTrapClass two quiet hit).start i)) := by
  let k := polyPacTrapLen δ
  let bad : ℕ := polyPacBitsNat
    (fun j =>
      (PolyKernel.actionAt (polyPacTrapWorld two quiet hit (none, 0)) det (0, true) j).val == 1) k
  refine ⟨(none, bad), ?_⟩
  have hMemEq : ∀ t,
      PolyKernel.memoryAt (polyPacTrapWorld two quiet hit (none, bad)) det (0, true) t =
        PolyKernel.memoryAt (polyPacTrapWorld two quiet hit (none, 0)) det (0, true) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hMid :
          (det.act (PolyKernel.memoryAt (polyPacTrapWorld two quiet hit (none, bad))
              det (0, true) t)
            (PolyKernel.perceptAt (polyPacTrapWorld two quiet hit (none, bad))
              det (0, true) t)).2 =
          (det.act (PolyKernel.memoryAt (polyPacTrapWorld two quiet hit (none, 0))
              det (0, true) t)
            (PolyKernel.perceptAt (polyPacTrapWorld two quiet hit (none, 0))
              det (0, true) t)).2 := by
        rw [ih, polyPacTrapWorld_percept_eq, polyPacTrapWorld_percept_eq]
      exact (polyMemoryAt_step (polyPacTrapWorld two quiet hit (none, bad)) det (0, true) t).trans
        (hMid.trans
          (polyMemoryAt_step (polyPacTrapWorld two quiet hit (none, 0)) det (0, true) t).symm)
  have hActEq : ∀ t,
      PolyKernel.actionAt (polyPacTrapWorld two quiet hit (none, bad)) det (0, true) t =
        PolyKernel.actionAt (polyPacTrapWorld two quiet hit (none, 0)) det (0, true) t := by
    intro t
    unfold PolyKernel.actionAt
    rw [hMemEq t, polyPacTrapWorld_percept_eq, polyPacTrapWorld_percept_eq]
  have hTrapTrue : ∀ t, t ≤ k →
      (PolyKernel.stateAt (polyPacTrapWorld two quiet hit (none, bad)) det (0, true) t).2 =
        true := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [polyPacTrapWorld_stateAt_succ_snd, ih (Nat.le_of_succ_le ht),
        polyPacTrapWorld_state_fst, hActEq t, polyPacBitsNat_testBit _ k t ht]
      exact (Bool.true_and _).trans (decide_eq_true rfl)
  intro hMet
  have hFalse : (PolyKernel.stateAt (polyPacTrapWorld two quiet hit (none, bad))
      det (0, true) k).2 = false := hMet.1
  rw [hTrapTrue k le_rfl] at hFalse
  exact Bool.noConfusion hFalse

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
          ¬ Goal δ i (polyTraceOf (family.world i) det (family.start i))) :=
  ⟨polyPacTrapClass two quiet hit, fun δ => polyPacTrapLen δ + 3,
    polyPacGrowGoal two quiet hit,
    fun δ _ tr₁ tr₂ hEq hG => by
      dsimp only [polyPacGrowGoal] at hG ⊢
      rw [← hEq (polyPacTrapLen δ) (Nat.le_add_right _ 3),
        ← hEq (polyPacTrapLen δ + 3) le_rfl]
      exact hG,
    fun _ _ _ hw _ _ hG => by
      have hEq := polyPacTrapWorld_inj two quiet hit isHit quietFalse hitTrue hw
      subst hEq
      exact hG,
    (1 : ℚ) / 4, fun δ => Fin (2 ^ polyPacTrapLen δ),
    fun δ _ _ => uniformFinDist (2 ^ polyPacTrapLen δ) (Nat.two_pow_pos (polyPacTrapLen δ)),
    fun _ _ => True, polyPacTrapLen, fun _ => 0,
    fun _ => polyPacGrowPublicSolvers piface, polyPacGrowConstituents piface,
    fun _ => polyPacGrowNaiveWiring piface,
    fun δ => ⟨fun s => polyPacTrapLearner two isHit (polyPacTrapLen δ) s⟩,
    { maxFailBoundPos := quarter_bounds.1
      maxFailBoundLtOne := quarter_bounds.2.2
      cutoffPos := fun δ _ _ => polyPacTrapLen_pos δ
      atDelta := fun δ hPos hLe =>
        { cutoffPos := polyPacTrapLen_pos δ
          beforeHorizon := Nat.lt_add_of_pos_right (by decide : 0 < 3)
          candidateMeets := fun idx => by
            dsimp only [polyPacTrapClass]
            rw [uniformFinDist_failProb_eq_singleton (Nat.two_pow_pos (polyPacTrapLen δ))
              ⟨idx.2 % 2 ^ polyPacTrapLen δ, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ _
              (polyPacGrow_candFailIff two quiet hit quietAll hitAll isHit quietFalse hitTrue
                δ idx)]
            exact inv_two_pow_polyPacTrapLen_le hPos
          candidateWithin := fun _ => trivial
          beatsUnionRivalMixture := fun _ rivalDist rival hMix hMet => by
            have hOneLe : (1 : ℚ) ≤ δ + δ :=
              rivalDist.failProb_univ.symm.trans_le
                ((rivalDist.failProb_mono fun s hs (_ : True) =>
                    polyPacGrow_rivalFailsPair two quiet hit δ (rival.agent s) (hMix s hs)).trans
                  ((rivalDist.failProb_union_le _ _).trans
                    (add_le_add (hMet (none, 0)) (hMet (some (polyPacTrapLen δ + 1), 0)))))
            have hLtHalf : δ < (1 : ℚ) / 2 := lt_of_le_of_lt hLe quarter_bounds.2.1
            have hSumLt : δ + δ < 1 :=
              (add_halves (1 : ℚ)) ▸ add_lt_add hLtHalf hLtHalf
            exact not_lt_of_ge hOneLe hSumLt
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h } },
    polyPacGrow_horizonUnbounded,
    fun δ _ _ det => polyPacGrow_detFails two quiet hit δ det⟩

end AcornVerif.Frame2
