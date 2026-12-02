module

public import AcornVerif.Frame2

@[expose] public section

namespace AcornVerif.Frame2
open Acorn Acorn.Features Acorn.Poly AcornVerif.Kernel AcornVerif.PolyKernel AcornVerif.Comparators

private theorem world_step_heq {iface : Interface} {w₁ w₂ : Kernel.World iface}
    (h : w₁ = w₂) :
    HEq w₁.step w₂.step := by
  cases h
  rfl

private theorem twoPhaseSwitch_index_eq {iface : Interface} (quiet hit : Percept iface)
    {first second : Bool}
    (hw : twoPhaseSwitchWorld quiet hit first = twoPhaseSwitchWorld quiet hit second) :
    first = second := by
  cases first <;> cases second
  · rfl
  · exfalso
    have hStep : (twoPhaseSwitchWorld quiet hit false).step =
        (twoPhaseSwitchWorld quiet hit true).step := eq_of_heq (world_step_heq hw)
    have hEval := congrFun (congrFun hStep (2, false)) ⟨0, iface.actions.positive⟩
    simp [twoPhaseSwitchWorld] at hEval
  · exfalso
    have hStep : (twoPhaseSwitchWorld quiet hit true).step =
        (twoPhaseSwitchWorld quiet hit false).step := eq_of_heq (world_step_heq hw)
    have hEval := congrFun (congrFun hStep (2, false)) ⟨0, iface.actions.positive⟩
    simp [twoPhaseSwitchWorld] at hEval
  · rfl

def twoPhaseHitTask {iface : Interface} (quiet hit : Percept iface) : Task iface where
  family := twoPhaseSwitchClass quiet hit
  horizon := 6
  Goal _ tr := (tr 5).1.2 = true
  withinHorizon _ tr₁ tr₂ hEq holds := by
    rw [← hEq 5 (by decide)]
    exact holds
  sameWorld first second hw _ trace holds := by
    have hEq := twoPhaseSwitch_index_eq quiet hit hw
    subst hEq
    exact holds

theorem twoPhaseHitTask_freezesWindow0_fails {iface : Interface} (quiet hit : Percept iface)
    (rival : Kernel.Agent iface)
    (frozen : FreezesWithRecentWindowOnClass (twoPhaseSwitchClass quiet hit) rival 2 0) :
    DeterministicFails (twoPhaseHitTask quiet hit) rival := by
  by_contra hAll
  have hFalse : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 5).2 =
      true := Classical.byContradiction fun hNe => hAll ⟨false, hNe⟩
  have hTrue : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 5).2 =
      true := Classical.byContradiction fun hNe => hAll ⟨true, hNe⟩
  have hEq2 : Kernel.memoryAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 2 =
      Kernel.memoryAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 2 :=
    congrArg Prod.snd (twoPhaseSwitch_step2_eq quiet hit rival)
  have hS4F := (twoPhaseSwitch_state_even quiet hit false rival).2
  have hS4T := (twoPhaseSwitch_state_even quiet hit true rival).2
  have hAct4 : Kernel.actionAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 4 =
      Kernel.actionAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 4 := by
    refine (frozen false).actionAt_eq_of_recent_eq (later := 2) hEq2 fun k hle hwin => ?_
    have hk : k = 2 := by omega
    subst hk
    change (twoPhaseSwitchWorld quiet hit false).percept
        (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 4) =
      (twoPhaseSwitchWorld quiet hit true).percept
        (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 4)
    rw [hS4F, hS4T]
  have hStepF : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 5).2 =
      decide ((Kernel.actionAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 4).val = 0) :=
    by
      change ((twoPhaseSwitchWorld quiet hit false).step
        (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 4)
        (Kernel.actionAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 4)).2 = _
      rw [hS4F]
      rfl
  have hStepT : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 5).2 =
      decide ((Kernel.actionAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 4).val = 1) :=
    by
      change ((twoPhaseSwitchWorld quiet hit true).step
        (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 4)
        (Kernel.actionAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 4)).2 = _
      rw [hS4T]
      rfl
  rw [hStepF] at hFalse
  rw [hStepT, ← hAct4] at hTrue
  have h0 : (Kernel.actionAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 4).val = 0 :=
    of_decide_eq_true hFalse
  have h1 : (Kernel.actionAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 4).val = 1 :=
    of_decide_eq_true hTrue
  omega

theorem twoPhaseHitTask_freezes_fails {iface : Interface} (quiet hit : Percept iface)
    (rival : Kernel.Agent iface) (frozen : FreezesOnClass (twoPhaseSwitchClass quiet hit) rival 2) :
    DeterministicFails (twoPhaseHitTask quiet hit) rival :=
  twoPhaseHitTask_freezesWindow0_fails quiet hit rival
    (FreezesOnClass.freezesWithRecentWindow_zero frozen)

theorem twoPhaseHitTask_reactive_fails {iface : Interface} (quiet hit : Percept iface)
    (rival : Kernel.Agent iface) (react : IsReactive rival) :
    DeterministicFails (twoPhaseHitTask quiet hit) rival := by
  obtain ⟨rule, hRule⟩ := react
  by_contra hAll
  have hFalse : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 5).2 =
      true := by
    apply Classical.byContradiction
    intro hNe
    exact hAll ⟨false, hNe⟩
  have hTrue : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 5).2 =
      true := by
    apply Classical.byContradiction
    intro hNe
    exact hAll ⟨true, hNe⟩
  have hS4F := (twoPhaseSwitch_state_even quiet hit false rival).2
  have hS4T := (twoPhaseSwitch_state_even quiet hit true rival).2
  have hActF : Kernel.actionAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 4 =
      rule quiet := by
    unfold Kernel.actionAt Kernel.perceptAt
    rw [hS4F]
    exact hRule _ quiet
  have hActT : Kernel.actionAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 4 =
      rule quiet := by
    unfold Kernel.actionAt Kernel.perceptAt
    rw [hS4T]
    exact hRule _ quiet
  have hStepF : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 5).2 =
      decide ((rule quiet).val = 0) := by
    change ((twoPhaseSwitchWorld quiet hit false).step
      (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 4)
      (Kernel.actionAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 4)).2 = _
    rw [hS4F, hActF]
    rfl
  have hStepT : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 5).2 =
      decide ((rule quiet).val = 1) := by
    change ((twoPhaseSwitchWorld quiet hit true).step
      (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 4)
      (Kernel.actionAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 4)).2 = _
    rw [hS4T, hActT]
    rfl
  rw [hStepF] at hFalse
  rw [hStepT] at hTrue
  have h0 : (rule quiet).val = 0 := of_decide_eq_true hFalse
  have h1 : (rule quiet).val = 1 := of_decide_eq_true hTrue
  omega

private def pairToggleWiring {iface : Interface} (a0 a1 : Kernel.Agent iface) :
    Kernel.Agent iface where
  Memory := Bool × a0.Memory × a1.Memory
  initial := (false, a0.initial, a1.initial)
  act mem percept :=
    let r0 := a0.act mem.2.1 percept
    let r1 := a1.act mem.2.2 percept
    (if mem.1 then r1.1 else r0.1, (!mem.1, r0.2, r1.2))

private theorem pairToggleWiring_experienceFree {iface : Interface} {a0 a1 : Kernel.Agent iface}
    (h0 : IsExperienceFree a0) (h1 : IsExperienceFree a1) :
    IsExperienceFree (pairToggleWiring a0 a1) := by
  obtain ⟨adv0, law0⟩ := h0
  obtain ⟨adv1, law1⟩ := h1
  refine ⟨fun mem => (!mem.1, adv0 mem.2.1, adv1 mem.2.2), fun mem percept => ?_⟩
  change (!mem.1, (a0.act mem.2.1 percept).2, (a1.act mem.2.2 percept).2) = _
  rw [law0 mem.2.1 percept, law1 mem.2.2 percept]

theorem inhabited_monolithic {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents)
      (candidate : SeededAgent Unit iface),
      Result .monolithicTrackB (twoPhaseHitTask quiet hit) (fun a => MemoryWithin a 2) 2 0 false
        publicSolvers constituents naiveWiring candidate := by
  let solver0 : Kernel.Agent iface := constActionAgent two false
  have hSolverMem : MemoryWithin solver0 2 :=
    ⟨⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩⟩
  have hSolverFree : IsExperienceFree solver0 := ⟨id, fun _ _ => rfl⟩
  let publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => solver0
      within := fun _ _ => hSolverMem }
  let constituents : UncomposedConstituents iface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => solver0
      within := fun _ _ => hSolverMem }
  let candidate : SeededAgent Unit iface :=
    { agent := fun _ => twoBitSwitchLearner two isHit }
  refine ⟨publicSolvers, constituents, naiveWiring, candidate,
    { beforeHorizon := by change 2 < 6; decide
      candidateMeets := fun _ secret => by
        cases secret <;>
          simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
            twoPhaseSwitchClass, twoPhaseSwitchWorld, candidate, twoBitSwitchLearner,
            bitAct, quietFalse, hitTrue]
      candidateWithin := fun _ => twoBitSwitchLearner_memory two isHit
      beatsExperienceFree := fun rival free =>
        twoPhaseHitTask_freezes_fails quiet hit rival
          (free.freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
      beatsReactive := fun rival react =>
        twoPhaseHitTask_reactive_fails quiet hit rival react
      beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
      beatsStopsLearning := fun rival _ w hw frozen =>
        twoPhaseHitTask_freezesWindow0_fails quiet hit rival
          (Nat.eq_zero_of_le_zero hw ▸ frozen)
      beatsPublicSolver := fun _ _ =>
        twoPhaseHitTask_freezes_fails quiet hit solver0
          (hSolverFree.freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
      constituentsDistinct := fun h => Frame2Scope.noConfusion h
      naiveWiringCovers := fun h => Frame2Scope.noConfusion h
      constituentsFail := fun h => Frame2Scope.noConfusion h
      naiveWiringFails := fun h => Frame2Scope.noConfusion h
      nonDecomposable := fun h => Frame2Scope.noConfusion h
      nonFactorized := fun h => Frame2Scope.noConfusion h }⟩

private def oneShotFlipAgent {iface : Interface} (two : 2 ≤ iface.actions.word.toNat) :
    Kernel.Agent iface where
  Memory := Bool
  initial := true
  act m _ := (bitAct two m, false)

private def compConstituents {iface : Interface} (two : 2 ≤ iface.actions.word.toNat) :
    UncomposedConstituents iface where
  ConstituentId := Bool
  agent b := if b then oneShotFlipAgent two else constActionAgent two false

private theorem compConstituents_experienceFree {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (c : (compConstituents two).ConstituentId) :
    IsExperienceFree ((compConstituents two).agent c) := by
  cases c
  · exact ⟨id, fun _ _ => rfl⟩
  · exact ⟨fun _ => false, fun _ _ => rfl⟩

private theorem compConstituents_fail_true {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (c : (compConstituents two).ConstituentId) :
    ¬ (twoPhaseHitTask quiet hit).Goal true
      (traceOf (twoPhaseSwitchWorld quiet hit true) ((compConstituents two).agent c) (0, false)) :=
  by
    cases c
    · have hLoop0 : ∀ t,
          Kernel.loop (twoPhaseSwitchWorld quiet hit true) (constActionAgent two false)
            (0, false) t = ((t, false), ()) := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          change Kernel.interact (twoPhaseSwitchWorld quiet hit true) (constActionAgent two false)
            (Kernel.loop (twoPhaseSwitchWorld quiet hit true) (constActionAgent two false)
              (0, false) t) = _
          rw [ih]
          simp [Kernel.interact, twoPhaseSwitchWorld, constActionAgent, bitAct]
      simp [compConstituents, twoPhaseHitTask, traceOf, Kernel.stateAt, hLoop0 5]
    · have hLoop1 : ∀ t,
          Kernel.loop (twoPhaseSwitchWorld quiet hit true) (oneShotFlipAgent two)
            (0, false) (t + 1) = ((t + 1, false), false) := by
        intro t
        induction t with
        | zero =>
          simp [Kernel.loop, Kernel.interact, twoPhaseSwitchWorld, oneShotFlipAgent]
        | succ t ih =>
          change Kernel.interact (twoPhaseSwitchWorld quiet hit true) (oneShotFlipAgent two)
            (Kernel.loop (twoPhaseSwitchWorld quiet hit true) (oneShotFlipAgent two)
              (0, false) (t + 1)) = _
          rw [ih]
          simp [Kernel.interact, twoPhaseSwitchWorld, oneShotFlipAgent, bitAct]
      simp [compConstituents, twoPhaseHitTask, traceOf, Kernel.stateAt, hLoop1 4]

private theorem compConstituents_action0_ne {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface) :
    Kernel.actionAt (twoPhaseSwitchWorld quiet hit true) ((compConstituents two).agent false)
        (0, false) 0 ≠
      Kernel.actionAt (twoPhaseSwitchWorld quiet hit true) ((compConstituents two).agent true)
        (0, false) 0 := by
  intro hEq
  have hVal := congrArg Fin.val hEq
  simp [compConstituents, Kernel.actionAt, Kernel.memoryAt, Kernel.perceptAt,
    Kernel.stateAt, Kernel.loop, constActionAgent, oneShotFlipAgent, bitAct] at hVal

private theorem compConstituents_traces_ne {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface) :
    traceOf (twoPhaseSwitchWorld quiet hit true) ((compConstituents two).agent false) (0, false) ≠
      traceOf (twoPhaseSwitchWorld quiet hit true) ((compConstituents two).agent true)
        (0, false) := fun hEq =>
  compConstituents_action0_ne two quiet hit (congrArg (fun tr => (tr 0).2) hEq)

private theorem compConstituents_distinct {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface) (horizon : ℕ) :
    HasDistinctConstituents (twoPhaseSwitchClass quiet hit) horizon (compConstituents two) :=
  ⟨false, true, Bool.noConfusion, true, 0, Nat.zero_le horizon,
    Or.inr (compConstituents_action0_ne two quiet hit)⟩

private def compNaiveWiring {iface : Interface} (two : 2 ≤ iface.actions.word.toNat) :
    SoundNaiveWiring iface (fun a => MemoryWithin a 2) (compConstituents two) where
  Params := Unit
  Admissible _ := True
  nonempty := ⟨(), trivial⟩
  members _ := [false, true]
  wire _ f :=
    pairToggleWiring (f false (List.Mem.head _)) (f true (List.Mem.tail _ (List.Mem.head _)))
  within _ _ := by
    refine ⟨⟨fun (m : Bool × Unit × Bool) =>
      ⟨(if m.1 then 2 else 0) + (if m.2.2 then 1 else 0), by
        cases m.1 <;> cases m.2.2 <;> decide⟩, ?_⟩⟩
    rintro ⟨b1, ⟨⟩, c1⟩ ⟨b2, ⟨⟩, c2⟩ hEq
    have hVal := congrArg Fin.val hEq
    cases b1 <;> cases c1 <;> cases b2 <;> cases c2 <;> first | rfl | simp at hVal

private theorem compNaiveWiring_covers {iface : Interface} (two : 2 ≤ iface.actions.word.toNat) :
    NaiveWiringCoversDistinct (compNaiveWiring two) :=
  ⟨(), trivial, false, List.Mem.head _, true, List.Mem.tail _ (List.Mem.head _), Bool.noConfusion⟩

private theorem compNaiveWiring_experienceFree {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (p : (compNaiveWiring two).Params) :
    IsExperienceFree ((compNaiveWiring two).wired p) :=
  pairToggleWiring_experienceFree (compConstituents_experienceFree two false)
    (compConstituents_experienceFree two true)

private theorem twoPhase_activeRival_detFail {iface : Interface} (quiet hit : Percept iface)
    {scope : Frame2Scope} {Within : Kernel.Agent iface → Prop}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {rival : Kernel.Agent iface}
    (hRiv : IsActiveRival scope (twoPhaseSwitchClass quiet hit) Within 2 0 false
      publicSolvers constituents naiveWiring rival)
    (hPub : ∀ p, publicSolvers.Admissible p →
      DeterministicFails (twoPhaseHitTask quiet hit) (publicSolvers.solver p))
    (hConst : scope = .compositional → ∀ c : constituents.ConstituentId,
      DeterministicFails (twoPhaseHitTask quiet hit) (constituents.agent c))
    (hNaive : scope = .compositional → ∀ p, naiveWiring.Admissible p →
      DeterministicFails (twoPhaseHitTask quiet hit) (naiveWiring.wired p)) :
    DeterministicFails (twoPhaseHitTask quiet hit) rival := by
  rcases hRiv with hFree | hReact | ⟨hFalse, _⟩ | ⟨_, w, hw, hFroz⟩ |
      ⟨p, hAdm, rfl⟩ | ⟨hScope, c, rfl⟩ | ⟨hScope, p, hAdm, rfl⟩
  · exact twoPhaseHitTask_freezes_fails quiet hit rival
      (hFree.freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
  · exact twoPhaseHitTask_reactive_fails quiet hit rival hReact
  · exact Bool.noConfusion hFalse
  · exact twoPhaseHitTask_freezesWindow0_fails quiet hit rival (Nat.eq_zero_of_le_zero hw ▸ hFroz)
  · exact hPub p hAdm
  · exact hConst hScope c
  · exact hNaive hScope p hAdm

theorem inhabited_compositional {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents)
      (candidate : SeededAgent Unit iface)
      (c₀ c₁ : constituents.ConstituentId),
      Result .compositional (twoPhaseHitTask quiet hit) (fun a => MemoryWithin a 2) 2 0 false
        publicSolvers constituents naiveWiring candidate ∧
      traceOf (twoPhaseSwitchWorld quiet hit true) (constituents.agent c₀) (0, false) ≠
        traceOf (twoPhaseSwitchWorld quiet hit true) (constituents.agent c₁) (0, false) := by
  let solver0 : Kernel.Agent iface := constActionAgent two false
  have hSolverMem : MemoryWithin solver0 2 :=
    ⟨⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩⟩
  have hSolverFree : IsExperienceFree solver0 := ⟨id, fun _ _ => rfl⟩
  let publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => solver0
      within := fun _ _ => hSolverMem }
  let constituents : UncomposedConstituents iface := compConstituents two
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents :=
    compNaiveWiring two
  let candidate : SeededAgent Unit iface :=
    { agent := fun _ => twoBitSwitchLearner two isHit }
  refine ⟨publicSolvers, constituents, naiveWiring, candidate, false, true,
    { beforeHorizon := by change 2 < 6; decide
      candidateMeets := fun _ secret => by
        cases secret <;>
          simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
            twoPhaseSwitchClass, twoPhaseSwitchWorld, candidate, twoBitSwitchLearner,
            bitAct, quietFalse, hitTrue]
      candidateWithin := fun _ => twoBitSwitchLearner_memory two isHit
      beatsExperienceFree := fun rival free =>
        twoPhaseHitTask_freezes_fails quiet hit rival
          (free.freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
      beatsReactive := fun rival react =>
        twoPhaseHitTask_reactive_fails quiet hit rival react
      beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
      beatsStopsLearning := fun rival _ w hw frozen =>
        twoPhaseHitTask_freezesWindow0_fails quiet hit rival
          (Nat.eq_zero_of_le_zero hw ▸ frozen)
      beatsPublicSolver := fun _ _ =>
        twoPhaseHitTask_freezes_fails quiet hit solver0
          (hSolverFree.freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
      constituentsDistinct := fun _ => compConstituents_distinct two quiet hit 6
      naiveWiringCovers := fun _ => compNaiveWiring_covers two
      constituentsFail := fun _ c => ⟨true, compConstituents_fail_true two quiet hit c⟩
      naiveWiringFails := fun _ p _ =>
        twoPhaseHitTask_freezes_fails quiet hit (naiveWiring.wired p)
          ((compNaiveWiring_experienceFree two p).freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
      nonDecomposable := fun _ ⟨cover, hCover⟩ =>
        compConstituents_fail_true two quiet hit (cover true) (hCover true)
      nonFactorized := fun _ ⟨split⟩ => by
        have hFree : IsExperienceFree split.parallelProduct :=
          split.parallelProduct_experienceFree fun j =>
            compConstituents_experienceFree two (split.member j)
        obtain ⟨idx, hFail⟩ := twoPhaseHitTask_freezes_fails quiet hit split.parallelProduct
          (hFree.freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
        exact hFail (split.parallelProduct_meets idx) },
    compConstituents_traces_ne two quiet hit⟩

def twoPhaseRegretSpec {Seed : Type} {iface : Interface} (quiet hit : Percept iface)
    (dist : SeedDist Seed) (bound : ℕ → ℚ) :
    ExpectedRegretSpec Seed iface (twoPhaseSwitchClass quiet hit) where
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
    have hEq := twoPhaseSwitch_index_eq quiet hit hw
    subst hEq
    rfl

private theorem twoPhase_highProb_not_meets_of_detFail {iface : Interface}
    (quiet hit : Percept iface) {RivalSeed : Type} (rivalDist : SeedDist RivalSeed)
    (failBound : ℚ) (hPos : 0 < failBound) (hHalf : failBound < (1 : ℚ) / 2)
    (rival : SeededAgent RivalSeed iface)
    (hFail : ∀ seed ∈ rivalDist.support,
      DeterministicFails (twoPhaseHitTask quiet hit) (rival.agent seed)) :
    ¬ MeetsHighProb
      (HighProbSpec.ofTask (twoPhaseHitTask quiet hit) rivalDist failBound hPos
        (lt_trans hHalf half_bounds.2))
      rival := by
  intro hMeets
  have hF := hMeets false
  have hT := hMeets true
  have hOneLe : (1 : ℚ) ≤ failBound + failBound := by
    calc (1 : ℚ) = rivalDist.failProb (fun _ => True) := rivalDist.failProb_univ.symm
      _ ≤ rivalDist.failProb (fun s =>
            ¬ (twoPhaseHitTask quiet hit).Goal false
                (traceOf (twoPhaseSwitchWorld quiet hit false) (rival.agent s) (0, false)) ∨
            ¬ (twoPhaseHitTask quiet hit).Goal true
                (traceOf (twoPhaseSwitchWorld quiet hit true) (rival.agent s) (0, false))) := by
          refine rivalDist.failProb_mono fun s hs _ => ?_
          obtain ⟨idx, hIdxFail⟩ := hFail s hs
          cases idx
          · exact Or.inl hIdxFail
          · exact Or.inr hIdxFail
      _ ≤ rivalDist.failProb (fun s =>
            ¬ (twoPhaseHitTask quiet hit).Goal false
                (traceOf (twoPhaseSwitchWorld quiet hit false) (rival.agent s) (0, false))) +
          rivalDist.failProb (fun s =>
            ¬ (twoPhaseHitTask quiet hit).Goal true
                (traceOf (twoPhaseSwitchWorld quiet hit true) (rival.agent s) (0, false))) :=
          rivalDist.failProb_union_le _ _
      _ ≤ failBound + failBound := add_le_add hF hT
  have hSumLt : failBound + failBound < 1 := by
    have h1 : failBound + failBound < (1 : ℚ) / 2 + (1 : ℚ) / 2 := add_lt_add hHalf hHalf
    rw [← add_div, one_add_one_eq_two, div_self (ne_of_gt two_pos_rat)] at h1
    exact h1
  exact not_lt_of_ge hOneLe hSumLt

private theorem twoPhase_expectedRegret_not_meets_zero_of_detFail {iface : Interface}
    (quiet hit : Percept iface) {RivalSeed : Type} (rivalDist : SeedDist RivalSeed)
    (rival : SeededAgent RivalSeed iface)
    (hFail : ∀ seed ∈ rivalDist.support,
      DeterministicFails (twoPhaseHitTask quiet hit) (rival.agent seed)) :
    ¬ MeetsExpectedRegret
      (((twoPhaseRegretSpec quiet hit unitSeedDist (fun _ => 0)).withDist rivalDist).upTo 6)
      rival := by
  intro hMeets
  rw [meetsExpectedRegret_upTo_iff] at hMeets
  have hF := hMeets false 6 le_rfl le_rfl
  have hT := hMeets true 6 le_rfl le_rfl
  have hSumGe : ∀ s ∈ rivalDist.support,
      (1 : ℚ) ≤
        (twoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret false 6
          (traceOf (twoPhaseSwitchWorld quiet hit false) (rival.agent s) (0, false)) +
        (twoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret true 6
          (traceOf (twoPhaseSwitchWorld quiet hit true) (rival.agent s) (0, false)) := by
    intro s hs
    obtain ⟨idx, hIdxFail⟩ := hFail s hs
    cases idx
    · have hFalse : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false) (rival.agent s)
          (0, false) 5).2 = false := by
        cases hV : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false) (rival.agent s)
          (0, false) 5).2
        · rfl
        · exact False.elim (hIdxFail hV)
      have hNonneg := (twoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regretNonneg true 6
        (traceOf (twoPhaseSwitchWorld quiet hit true) (rival.agent s) (0, false))
      simpa [twoPhaseRegretSpec, traceOf, hFalse] using
        le_add_of_nonneg_right (a := (1 : ℚ)) hNonneg
    · have hFalse : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true) (rival.agent s)
          (0, false) 5).2 = false := by
        cases hV : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true) (rival.agent s)
          (0, false) 5).2
        · rfl
        · exact False.elim (hIdxFail hV)
      have hNonneg := (twoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regretNonneg false 6
        (traceOf (twoPhaseSwitchWorld quiet hit false) (rival.agent s) (0, false))
      simpa [twoPhaseRegretSpec, traceOf, hFalse] using
        le_add_of_nonneg_left (a := (1 : ℚ)) hNonneg
  have hOneLe : (1 : ℚ) ≤ 0 := by
    calc (1 : ℚ) = rivalDist.expect (fun _ => 1) := (rivalDist.expect_const 1).symm
      _ ≤ rivalDist.expect (fun s =>
            (twoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret false 6
              (traceOf (twoPhaseSwitchWorld quiet hit false) (rival.agent s) (0, false)) +
            (twoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret true 6
              (traceOf (twoPhaseSwitchWorld quiet hit true) (rival.agent s) (0, false))) :=
          rivalDist.expect_mono hSumGe
      _ = rivalDist.expect (fun s =>
            (twoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret false 6
              (traceOf (twoPhaseSwitchWorld quiet hit false) (rival.agent s) (0, false))) +
          rivalDist.expect (fun s =>
            (twoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret true 6
              (traceOf (twoPhaseSwitchWorld quiet hit true) (rival.agent s) (0, false))) :=
          rivalDist.expect_add _ _
      _ ≤ 0 + 0 := add_le_add hF hT
      _ = 0 := add_zero 0
  exact not_lt_of_ge hOneLe zero_lt_one

theorem inhabited_highProb {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : HighProbSpec Unit iface (twoPhaseSwitchClass quiet hit))
      (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents)
      (candidate : SeededAgent Unit iface),
      StochasticHighProbResult .monolithicTrackB (twoPhaseSwitchClass quiet hit) spec
        (fun a => MemoryWithin a 2) 2 0 false publicSolvers constituents naiveWiring candidate := by
  obtain ⟨publicSolvers, constituents, naiveWiring, candidate, hRes⟩ :=
    inhabited_monolithic two quiet hit isHit quietFalse hitTrue
  let spec : HighProbSpec Unit iface (twoPhaseSwitchClass quiet hit) :=
    HighProbSpec.ofTask (twoPhaseHitTask quiet hit) unitSeedDist ((1 : ℚ) / 4)
      quarter_bounds.1 quarter_bounds.2.2
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate,
    { beforeHorizon := hRes.beforeHorizon
      candidateMeets := deterministic_implies_highProb (twoPhaseHitTask quiet hit)
        unitSeedDist ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2 candidate hRes.candidateMeets
      candidateWithin := hRes.candidateWithin
      beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
        twoPhase_highProb_not_meets_of_detFail quiet hit rivalDist ((1 : ℚ) / 4)
          quarter_bounds.1 quarter_bounds.2.1 rival fun seed hs =>
            twoPhase_activeRival_detFail quiet hit (hMix seed hs) hRes.beatsPublicSolver
              (fun h => Frame2Scope.noConfusion h) (fun h => Frame2Scope.noConfusion h)
      constituentsDistinct := fun h => Frame2Scope.noConfusion h
      naiveWiringCovers := fun h => Frame2Scope.noConfusion h
      nonDecomposable := fun h => Frame2Scope.noConfusion h
      nonFactorized := fun h => Frame2Scope.noConfusion h }⟩

theorem inhabited_highProb_compositional {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : HighProbSpec Unit iface (twoPhaseSwitchClass quiet hit))
      (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents)
      (candidate : SeededAgent Unit iface)
      (c₀ c₁ : constituents.ConstituentId),
      StochasticHighProbResult .compositional (twoPhaseSwitchClass quiet hit) spec
        (fun a => MemoryWithin a 2) 2 0 false publicSolvers constituents naiveWiring candidate ∧
      traceOf (twoPhaseSwitchWorld quiet hit true) (constituents.agent c₀) (0, false) ≠
        traceOf (twoPhaseSwitchWorld quiet hit true) (constituents.agent c₁) (0, false) := by
  let solver0 : Kernel.Agent iface := constActionAgent two false
  have hSolverMem : MemoryWithin solver0 2 :=
    ⟨⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩⟩
  let publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => solver0
      within := fun _ _ => hSolverMem }
  let constituents : UncomposedConstituents iface := compConstituents two
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents :=
    compNaiveWiring two
  let candidate : SeededAgent Unit iface :=
    { agent := fun _ => twoBitSwitchLearner two isHit }
  let spec : HighProbSpec Unit iface (twoPhaseSwitchClass quiet hit) :=
    HighProbSpec.ofTask (twoPhaseHitTask quiet hit) unitSeedDist ((1 : ℚ) / 4)
      quarter_bounds.1 quarter_bounds.2.2
  have hDetMeets : DeterministicMeets (twoPhaseHitTask quiet hit) candidate := fun _ secret => by
    cases secret <;>
      simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
        twoPhaseSwitchClass, twoPhaseSwitchWorld, candidate, twoBitSwitchLearner,
        bitAct, quietFalse, hitTrue]
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate, false, true,
    { beforeHorizon := by change 2 < 6; decide
      candidateMeets := deterministic_implies_highProb (twoPhaseHitTask quiet hit)
        unitSeedDist ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2 candidate hDetMeets
      candidateWithin := fun _ => twoBitSwitchLearner_memory two isHit
      beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
        twoPhase_highProb_not_meets_of_detFail quiet hit rivalDist ((1 : ℚ) / 4)
          quarter_bounds.1 quarter_bounds.2.1 rival fun seed hs =>
            twoPhase_activeRival_detFail quiet hit (hMix seed hs)
              (fun _ _ => ⟨true, compConstituents_fail_true two quiet hit false⟩)
              (fun _ c => ⟨true, compConstituents_fail_true two quiet hit c⟩)
              (fun _ p _ => twoPhaseHitTask_freezes_fails quiet hit (naiveWiring.wired p)
                ((compNaiveWiring_experienceFree two p).freezesOnClass
                  (twoPhaseSwitchClass quiet hit) 2))
      constituentsDistinct := fun _ => compConstituents_distinct two quiet hit 6
      naiveWiringCovers := fun _ => compNaiveWiring_covers two
      nonDecomposable := fun _ hDecomp => by
        obtain ⟨_, rivalDist, cover, hMix, hFailProb⟩ := hDecomp true
        have hOneLe : (1 : ℚ) ≤ (1 : ℚ) / 4 := by
          calc (1 : ℚ) = rivalDist.failProb (fun _ => True) := rivalDist.failProb_univ.symm
            _ ≤ rivalDist.failProb (fun s =>
                  ¬ spec.Goal true
                    (traceOf (twoPhaseSwitchWorld quiet hit true) (cover.agent s) (0, false))) := by
                refine rivalDist.failProb_mono fun s hs _ => ?_
                obtain ⟨c, hEq⟩ := hMix s hs
                rw [hEq]
                exact compConstituents_fail_true two quiet hit c
            _ ≤ (1 : ℚ) / 4 := hFailProb
        exact not_lt_of_ge hOneLe quarter_bounds.2.2
      nonFactorized := fun _ _ rivalDist ⟨split⟩ => by
        have hFree := split.parallelProduct_experienceFree (compConstituents_experienceFree two)
        exact twoPhase_highProb_not_meets_of_detFail quiet hit rivalDist ((1 : ℚ) / 4)
          quarter_bounds.1 quarter_bounds.2.1 split.parallelProduct
          (fun seed hs => twoPhaseHitTask_freezes_fails quiet hit (split.parallelProduct.agent seed)
            ((hFree seed hs).freezesOnClass (twoPhaseSwitchClass quiet hit) 2))
          split.parallelProduct_meets },
    compConstituents_traces_ne two quiet hit⟩

theorem inhabited_expectedRegret {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : ExpectedRegretSpec Unit iface (twoPhaseSwitchClass quiet hit))
      (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents)
      (candidate : SeededAgent Unit iface),
      StochasticExpectedRegretResult .monolithicTrackB (twoPhaseSwitchClass quiet hit) spec
        (fun a => MemoryWithin a 2) 2 6 0 false publicSolvers constituents naiveWiring candidate :=
  by
  obtain ⟨publicSolvers, constituents, naiveWiring, candidate, hRes⟩ :=
    inhabited_monolithic two quiet hit isHit quietFalse hitTrue
  let spec : ExpectedRegretSpec Unit iface (twoPhaseSwitchClass quiet hit) :=
    twoPhaseRegretSpec quiet hit unitSeedDist (fun _ => 0)
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate,
    { beforeHorizon := hRes.beforeHorizon
      horizonActive := le_rfl
      candidateMeets := fun secret _ _ => by
        have hMet : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret)
            (candidate.agent ()) (0, false) 5).2 = true := hRes.candidateMeets () secret
        simp [spec, twoPhaseRegretSpec, unitSeedDist_expect, traceOf, hMet]
      candidateWithin := hRes.candidateWithin
      beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
        twoPhase_expectedRegret_not_meets_zero_of_detFail quiet hit rivalDist rival fun seed hs =>
          twoPhase_activeRival_detFail quiet hit (hMix seed hs) hRes.beatsPublicSolver
            (fun h => Frame2Scope.noConfusion h) (fun h => Frame2Scope.noConfusion h)
      constituentsDistinct := fun h => Frame2Scope.noConfusion h
      naiveWiringCovers := fun h => Frame2Scope.noConfusion h
      nonDecomposable := fun h => Frame2Scope.noConfusion h
      nonFactorized := fun h => Frame2Scope.noConfusion h }⟩

theorem inhabited_expectedRegret_compositional {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : ExpectedRegretSpec Unit iface (twoPhaseSwitchClass quiet hit))
      (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents)
      (candidate : SeededAgent Unit iface)
      (c₀ c₁ : constituents.ConstituentId),
      StochasticExpectedRegretResult .compositional (twoPhaseSwitchClass quiet hit) spec
        (fun a => MemoryWithin a 2) 2 6 0 false publicSolvers constituents naiveWiring candidate ∧
      traceOf (twoPhaseSwitchWorld quiet hit true) (constituents.agent c₀) (0, false) ≠
        traceOf (twoPhaseSwitchWorld quiet hit true) (constituents.agent c₁) (0, false) := by
  let solver0 : Kernel.Agent iface := constActionAgent two false
  have hSolverMem : MemoryWithin solver0 2 :=
    ⟨⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩⟩
  let publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => solver0
      within := fun _ _ => hSolverMem }
  let constituents : UncomposedConstituents iface := compConstituents two
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents :=
    compNaiveWiring two
  let candidate : SeededAgent Unit iface :=
    { agent := fun _ => twoBitSwitchLearner two isHit }
  let spec : ExpectedRegretSpec Unit iface (twoPhaseSwitchClass quiet hit) :=
    twoPhaseRegretSpec quiet hit unitSeedDist (fun _ => 0)
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate, false, true,
    { beforeHorizon := by decide
      horizonActive := le_rfl
      candidateMeets := fun secret _ _ => by
        have hMet : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret)
            (candidate.agent ()) (0, false) 5).2 = true := by
          cases secret <;>
            simp [Kernel.stateAt, Kernel.loop, Kernel.interact, twoPhaseSwitchWorld,
              candidate, twoBitSwitchLearner, bitAct, quietFalse, hitTrue]
        simp [spec, twoPhaseRegretSpec, unitSeedDist_expect, traceOf, hMet]
      candidateWithin := fun _ => twoBitSwitchLearner_memory two isHit
      beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
        twoPhase_expectedRegret_not_meets_zero_of_detFail quiet hit rivalDist rival fun seed hs =>
          twoPhase_activeRival_detFail quiet hit (hMix seed hs)
            (fun _ _ => ⟨true, compConstituents_fail_true two quiet hit false⟩)
            (fun _ c => ⟨true, compConstituents_fail_true two quiet hit c⟩)
            (fun _ p _ => twoPhaseHitTask_freezes_fails quiet hit (naiveWiring.wired p)
              ((compNaiveWiring_experienceFree two p).freezesOnClass
                (twoPhaseSwitchClass quiet hit) 2))
      constituentsDistinct := fun _ => compConstituents_distinct two quiet hit 6
      naiveWiringCovers := fun _ => compNaiveWiring_covers two
      nonDecomposable := fun _ hDecomp => by
        obtain ⟨_, rivalDist, cover, hMix, hLe⟩ := hDecomp true
        have hBound := hLe 6 le_rfl
        have hOneLe : (1 : ℚ) ≤ 0 := by
          calc (1 : ℚ) = rivalDist.expect (fun _ => 1) := (rivalDist.expect_const 1).symm
            _ ≤ rivalDist.expect (fun s => (spec.upTo 6).regret true 6
                  (traceOf (twoPhaseSwitchWorld quiet hit true) (cover.agent s) (0, false))) := by
                refine rivalDist.expect_mono fun s hs => ?_
                obtain ⟨c, hEq⟩ := hMix s hs
                have hFail := compConstituents_fail_true two quiet hit c
                have hFalse : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true)
                    (cover.agent s) (0, false) 5).2 = false := by
                  rw [hEq]
                  cases hVal : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true)
                      ((compConstituents two).agent c) (0, false) 5).2
                  · rfl
                  · exact False.elim (hFail hVal)
                simp [spec, twoPhaseRegretSpec, ExpectedRegretSpec.upTo, traceOf, hFalse]
            _ ≤ 0 := by simpa [spec, twoPhaseRegretSpec, ExpectedRegretSpec.upTo] using hBound
        exact not_lt_of_ge hOneLe zero_lt_one
      nonFactorized := fun _ _ rivalDist ⟨split⟩ => by
        have hFree := split.parallelProduct_experienceFree (compConstituents_experienceFree two)
        exact twoPhase_expectedRegret_not_meets_zero_of_detFail quiet hit rivalDist
          split.parallelProduct
          (fun seed hs => twoPhaseHitTask_freezes_fails quiet hit (split.parallelProduct.agent seed)
            ((hFree seed hs).freezesOnClass (twoPhaseSwitchClass quiet hit) 2))
          split.parallelProduct_meets },
    compConstituents_traces_ne two quiet hit⟩

theorem twoPhase_fairCoin_meets_threeQuarters {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface) (horizon : ℕ) :
    let fairCoin : SeededAgent Bool iface := ⟨fun b => constActionAgent two b⟩
    let spec : ExpectedRegretSpec Unit iface (twoPhaseSwitchClass quiet hit) :=
      twoPhaseRegretSpec quiet hit unitSeedDist (fun _ => (3 : ℚ) / 4)
    (∀ b : Bool, IsExperienceFree (fairCoin.agent b)) ∧
    (∀ secret h,
      uniformBoolDist.expect (fun b => spec.regret secret h
        (traceOf (twoPhaseSwitchWorld quiet hit secret) (fairCoin.agent b) (0, false))) =
        (1 : ℚ) / 2) ∧
    MeetsExpectedRegret ((spec.withDist uniformBoolDist).upTo horizon) fairCoin := by
  dsimp only
  let fairCoin : SeededAgent Bool iface := ⟨fun b => constActionAgent two b⟩
  let spec : ExpectedRegretSpec Unit iface (twoPhaseSwitchClass quiet hit) :=
    twoPhaseRegretSpec quiet hit unitSeedDist (fun _ => (3 : ℚ) / 4)
  have hFree : ∀ b : Bool, IsExperienceFree (fairCoin.agent b) := fun _ => ⟨id, fun _ _ => rfl⟩
  have hState5 : ∀ secret b : Bool,
      (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) (constActionAgent two b)
        (0, false) 5).2 = (b == secret) := by
    intro secret b
    cases secret <;> cases b <;>
      simp [Kernel.stateAt, Kernel.loop, Kernel.interact, twoPhaseSwitchWorld,
        constActionAgent, bitAct]
  have hExp : ∀ secret h,
      uniformBoolDist.expect (fun b => spec.regret secret h
        (traceOf (twoPhaseSwitchWorld quiet hit secret) (fairCoin.agent b) (0, false))) =
        (1 : ℚ) / 2 := by
    intro secret h
    rw [uniformBoolDist_expect]
    cases secret
    · simp [spec, twoPhaseRegretSpec, traceOf, fairCoin, hState5 false false, hState5 false true]
    · simp [spec, twoPhaseRegretSpec, traceOf, fairCoin, hState5 true false, hState5 true true]
  refine ⟨hFree, hExp, ?_⟩
  rw [meetsExpectedRegret_upTo_iff]
  intro secret h _ _
  change uniformBoolDist.expect (fun b => spec.regret secret h
    (traceOf (twoPhaseSwitchWorld quiet hit secret) (fairCoin.agent b) (0, false))) ≤ (3 : ℚ) / 4
  rw [hExp secret h]
  exact half_le_three_quarters

theorem twoPhase_unitSeed_threeQuarters_impossible {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (scope : Frame2Scope) (Within : Kernel.Agent iface → Prop)
    (cutoff horizon freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PublicSolverClass iface Within)
    (constituents : UncomposedConstituents iface)
    (naiveWiring : SoundNaiveWiring iface Within constituents)
    (candidate : SeededAgent Unit iface) :
    ¬ StochasticExpectedRegretResult scope (twoPhaseSwitchClass quiet hit)
      (twoPhaseRegretSpec quiet hit unitSeedDist (fun _ => (3 : ℚ) / 4))
      Within cutoff horizon freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate := by
  intro res
  obtain ⟨hFree, _, hMeets⟩ := twoPhase_fairCoin_meets_threeQuarters two quiet hit horizon
  exact res.beatsExperienceFree Bool uniformBoolDist ⟨fun b => constActionAgent two b⟩
    (fun b _ => hFree b) hMeets

theorem twoPhase_unitSeed_highProb_halfGate_impossible {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (scope : Frame2Scope) (Within : Kernel.Agent iface → Prop)
    (cutoff freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PublicSolverClass iface Within)
    (constituents : UncomposedConstituents iface)
    (naiveWiring : SoundNaiveWiring iface Within constituents)
    (candidate : SeededAgent Unit iface) :
    let spec : HighProbSpec Unit iface (twoPhaseSwitchClass quiet hit) :=
      HighProbSpec.ofTask (twoPhaseHitTask quiet hit) unitSeedDist ((1 : ℚ) / 2)
        half_bounds.1 half_bounds.2
    ¬ StochasticHighProbResult scope (twoPhaseSwitchClass quiet hit) spec
      Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate := by
  dsimp only
  intro res
  let fairCoin : SeededAgent Bool iface := ⟨fun b => constActionAgent two b⟩
  have hFree : ∀ b : Bool, IsExperienceFree (fairCoin.agent b) := fun _ => ⟨id, fun _ _ => rfl⟩
  have hState5 : ∀ secret b : Bool,
      (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) (constActionAgent two b)
        (0, false) 5).2 = (b == secret) := by
    intro secret b
    cases secret <;> cases b <;>
      simp [Kernel.stateAt, Kernel.loop, Kernel.interact, twoPhaseSwitchWorld,
        constActionAgent, bitAct]
  refine res.beatsExperienceFree Bool uniformBoolDist fairCoin (fun b _ => hFree b) ?_
  intro secret
  let Bad : Bool → Prop := fun s =>
    ¬ (twoPhaseHitTask quiet hit).Goal secret
      (traceOf (twoPhaseSwitchWorld quiet hit secret) (fairCoin.agent s) (0, false))
  have hBad : Bad (!secret) := by
    intro hGoal
    have hS := hState5 secret (!secret)
    change (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret)
      (constActionAgent two (!secret)) (0, false) 5).2 = true at hGoal
    rw [hS] at hGoal
    cases secret <;> exact Bool.noConfusion hGoal
  have hGood : ¬ Bad (!(!secret)) := by
    intro hNot
    apply hNot
    have hS := hState5 secret secret
    change (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret)
      (constActionAgent two (!(!secret))) (0, false) 5).2 = true
    cases secret <;> simpa using hS
  have hEq := uniformBoolDist_failProb_single (!secret) Bad hBad hGood
  change uniformBoolDist.failProb Bad ≤ (1 : ℚ) / 2
  rw [hEq]

theorem uniformBoolDist_halfFailure_rejected_at_quarter {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (isHit : Percept iface → Bool) (quietFalse : isHit quiet = false)
    (hitTrue : isHit hit = true) :
    ∃ (specHalf specQuarter : HighProbSpec Bool iface (twoPhaseSwitchClass quiet hit))
      (halfFail : SeededAgent Bool iface),
      specHalf.dist = uniformBoolDist ∧
      specQuarter.dist = uniformBoolDist ∧
      specHalf.failBound = (1 : ℚ) / 2 ∧
      specQuarter.failBound = (1 : ℚ) / 4 ∧
      MeetsHighProb specHalf halfFail ∧
      ¬ MeetsHighProb specQuarter halfFail := by
  let specHalf : HighProbSpec Bool iface (twoPhaseSwitchClass quiet hit) :=
    HighProbSpec.ofTask (twoPhaseHitTask quiet hit) uniformBoolDist ((1 : ℚ) / 2)
      half_bounds.1 half_bounds.2
  let specQuarter : HighProbSpec Bool iface (twoPhaseSwitchClass quiet hit) :=
    HighProbSpec.ofTask (twoPhaseHitTask quiet hit) uniformBoolDist ((1 : ℚ) / 4)
      quarter_bounds.1 quarter_bounds.2.2
  let halfFail : SeededAgent Bool iface :=
    ⟨fun s => if s then constActionAgent two false else twoBitSwitchLearner two isHit⟩
  have hGoodF : (twoPhaseHitTask quiet hit).Goal false
      (traceOf (twoPhaseSwitchWorld quiet hit false) (halfFail.agent false) (0, false)) := by
    simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
      twoPhaseSwitchWorld, halfFail, twoBitSwitchLearner, bitAct, quietFalse]
  have hGoodT : (twoPhaseHitTask quiet hit).Goal true
      (traceOf (twoPhaseSwitchWorld quiet hit true) (halfFail.agent false) (0, false)) := by
    simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
      twoPhaseSwitchWorld, halfFail, twoBitSwitchLearner, bitAct, quietFalse, hitTrue]
  have hConstF : (twoPhaseHitTask quiet hit).Goal false
      (traceOf (twoPhaseSwitchWorld quiet hit false) (halfFail.agent true) (0, false)) := by
    simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
      twoPhaseSwitchWorld, halfFail, constActionAgent, bitAct]
  have hBadT : ¬ (twoPhaseHitTask quiet hit).Goal true
      (traceOf (twoPhaseSwitchWorld quiet hit true) (halfFail.agent true) (0, false)) := by
    simpa [halfFail, compConstituents] using compConstituents_fail_true two quiet hit false
  refine ⟨specHalf, specQuarter, halfFail, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro idx
    cases idx
    · have hLe : uniformBoolDist.failProb (fun s =>
          ¬ (twoPhaseHitTask quiet hit).Goal false
            (traceOf (twoPhaseSwitchWorld quiet hit false) (halfFail.agent s) (0, false))) ≤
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

theorem uniformBoolDist_expectedRegret_refutes_min {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (isHit : Percept iface → Bool) (quietFalse : isHit quiet = false)
    (hitTrue : isHit hit = true) :
    ∃ (spec : ExpectedRegretSpec Bool iface (twoPhaseSwitchClass quiet hit))
      (halfFail : SeededAgent Bool iface),
      spec.dist = uniformBoolDist ∧
      spec.regret true 6 (traceOf (twoPhaseSwitchWorld quiet hit true)
        (halfFail.agent false) (0, false)) = 0 ∧
      spec.dist.expect (fun s => spec.regret true 6
        (traceOf (twoPhaseSwitchWorld quiet hit true) (halfFail.agent s) (0, false))) = 1 ∧
      ¬ MeetsExpectedRegret spec halfFail := by
  let spec : ExpectedRegretSpec Bool iface (twoPhaseSwitchClass quiet hit) :=
    { dist := uniformBoolDist
      regret := fun _ _ tr => if (tr 5).1.2 then 0 else 2
      regretNonneg := fun _ _ tr => by
        cases (tr 5).1.2
        · exact le_of_lt two_pos_rat
        · exact le_rfl
      minHorizon := 6
      withinHorizon := fun _ h hMin tr₁ tr₂ hEq => by
        have h5 : 5 ≤ h := by omega
        rw [hEq 5 h5]
      bound := fun _ => (1 : ℚ) / 2
      sameWorld := fun first second hw _ _ _ => by
        have hEq := twoPhaseSwitch_index_eq quiet hit hw
        subst hEq
        rfl }
  let halfFail : SeededAgent Bool iface :=
    ⟨fun s => if s then constActionAgent two false else twoBitSwitchLearner two isHit⟩
  have hGoodT : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true)
      (halfFail.agent false) (0, false) 5).2 = true := by
    simp [Kernel.stateAt, Kernel.loop, Kernel.interact, twoPhaseSwitchWorld, halfFail,
      twoBitSwitchLearner, bitAct, quietFalse, hitTrue]
  have hBadT : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true)
      (halfFail.agent true) (0, false) 5).2 = false := by
    have hFail : ¬ (twoPhaseHitTask quiet hit).Goal true
        (traceOf (twoPhaseSwitchWorld quiet hit true) (halfFail.agent true) (0, false)) := by
      simpa [halfFail, compConstituents] using compConstituents_fail_true two quiet hit false
    cases hVal : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true)
        (halfFail.agent true) (0, false) 5).2
    · rfl
    · exact False.elim (hFail hVal)
  have hExp : spec.dist.expect (fun s => spec.regret true 6
      (traceOf (twoPhaseSwitchWorld quiet hit true) (halfFail.agent s) (0, false))) = 1 := by
    change uniformBoolDist.expect (fun s => spec.regret true 6
      (traceOf (twoPhaseSwitchWorld quiet hit true) (halfFail.agent s) (0, false))) = 1
    rw [uniformBoolDist_expect]
    simp only [spec, traceOf, hGoodT, hBadT, ↓reduceIte, Bool.false_eq_true, mul_zero, zero_add]
    exact div_mul_cancel₀ (1 : ℚ) (ne_of_gt two_pos_rat)
  refine ⟨spec, halfFail, rfl, by simp [spec, traceOf, hGoodT], hExp, fun hMeets => ?_⟩
  have hLe := hMeets true 6 le_rfl
  rw [hExp] at hLe
  exact not_lt_of_ge hLe half_bounds.2

private def unionMixWorld {iface : Interface} (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) (idx : Fin 3 ⊕ Fin 3) : Kernel.World iface where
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
    | Sum.inl _ => if st.2 then hit else quiet
    | Sum.inr c => if st.1 = 3 then cues c else quiet

private def unionMixClass {iface : Interface} (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) : WorldClass iface where
  Index := Fin 3 ⊕ Fin 3
  world := unionMixWorld quiet hit cues
  start _ := (0, false)

private theorem unionMix_index_eq {iface : Interface} (three : 3 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (cues : Fin 3 → Percept iface)
    {first second : Fin 3 ⊕ Fin 3}
    (hw : unionMixWorld quiet hit cues first = unionMixWorld quiet hit cues second) :
    first = second := by
  have hStep : (unionMixWorld quiet hit cues first).step =
      (unionMixWorld quiet hit cues second).step := eq_of_heq (world_step_heq hw)
  cases first with
  | inl s1 =>
    cases second with
    | inl s2 =>
      have hEval := congrFun (congrFun hStep (0, false)) ⟨s1.val, by omega⟩
      have hEq : s1.val = s2.val := by
        simpa [unionMixWorld] using hEval
      exact congrArg Sum.inl (Fin.ext hEq)
    | inr c2 =>
      have hEval := congrFun (congrFun hStep (0, false)) ⟨s1.val, by omega⟩
      simp [unionMixWorld] at hEval
  | inr c1 =>
    cases second with
    | inl s2 =>
      have hEval := congrFun (congrFun hStep (0, false)) ⟨s2.val, by omega⟩
      simp [unionMixWorld] at hEval
    | inr c2 =>
      have hEval := congrFun (congrFun hStep (3, false)) ⟨c1.val, by omega⟩
      have hEq : c1.val = c2.val := by
        simpa [unionMixWorld] using hEval
      exact congrArg Sum.inr (Fin.ext hEq)

private def unionMixRewardOnlyLearner {iface : Interface} (three : 3 ≤ iface.actions.word.toNat)
    (rewardHit : Binary32 → Bool) : Kernel.Agent iface where
  Memory := Fin 4 × Fin 3
  initial := (⟨0, by decide⟩, ⟨2, by decide⟩)
  act mem p :=
    match mem.1.val with
    | 0 => (⟨0, by omega⟩, (⟨1, by decide⟩, ⟨2, by decide⟩))
    | 1 =>
      (⟨1, by omega⟩,
        (⟨2, by decide⟩, if rewardHit p.reward then ⟨0, by decide⟩ else ⟨2, by decide⟩))
    | 2 =>
      let tgt : Fin 3 :=
        if mem.2.val = 0 then ⟨0, by decide⟩
        else if rewardHit p.reward then ⟨1, by decide⟩
        else ⟨2, by decide⟩
      (⟨0, by omega⟩, (⟨3, by decide⟩, tgt))
    | _ => (⟨mem.2.val, by omega⟩, mem)

private theorem unionMixRewardOnlyLearner_isRewardOnly {iface : Interface}
    (three : 3 ≤ iface.actions.word.toNat) (rewardHit : Binary32 → Bool)
    (family : WorldClass iface) :
    IsRewardOnly family (unionMixRewardOnlyLearner three rewardHit) := by
  refine signalOnly_isRewardOnly fun mem p₁ p₂ hRew _ _ _ => ?_
  dsimp only [unionMixRewardOnlyLearner]
  split <;> simp [hRew]

private def unionMixReactivePerceiver {iface : Interface} (three : 3 ≤ iface.actions.word.toNat)
    (readCue : Percept iface → Fin 3) : Kernel.Agent iface where
  Memory := Unit
  initial := ()
  act _ p := (⟨(readCue p).val, by omega⟩, ())

private theorem unionMixReactivePerceiver_isReactive {iface : Interface}
    (three : 3 ≤ iface.actions.word.toNat) (readCue : Percept iface → Fin 3) :
    IsReactive (unionMixReactivePerceiver three readCue) :=
  ⟨fun p => ⟨(readCue p).val, by omega⟩, fun _ _ => rfl⟩

private theorem unionMixRewardOnlyLearner_solves_inl {iface : Interface}
    (three : 3 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) (rewardHit : Binary32 → Bool)
    (hQuiet : rewardHit quiet.reward = false) (hHit : rewardHit hit.reward = true) (s : Fin 3) :
    (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s))
      (unionMixRewardOnlyLearner three rewardHit) (0, false) 4).2 = true := by
  rcases s with ⟨sv, hs⟩
  match sv, hs with
  | 0, _ =>
    simp [Kernel.stateAt, Kernel.loop, Kernel.interact, unionMixWorld,
      unionMixRewardOnlyLearner, hHit]
  | 1, _ =>
    simp [Kernel.stateAt, Kernel.loop, Kernel.interact, unionMixWorld,
      unionMixRewardOnlyLearner, hQuiet, hHit]
  | 2, _ =>
    simp [Kernel.stateAt, Kernel.loop, Kernel.interact, unionMixWorld,
      unionMixRewardOnlyLearner, hQuiet]

private theorem unionMixReactivePerceiver_solves_inr {iface : Interface}
    (three : 3 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) (readCue : Percept iface → Fin 3)
    (hRead : ∀ c, readCue (cues c) = c) (c : Fin 3) :
    (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c))
      (unionMixReactivePerceiver three readCue) (0, false) 4).2 = true := by
  simp [Kernel.stateAt, Kernel.loop, Kernel.interact, unionMixWorld,
    unionMixReactivePerceiver, hRead c]

private theorem unionMix_inl_state3 {iface : Interface} (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) (s : Fin 3) (agent : Kernel.Agent iface) :
    Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s)) agent (0, false) 3 = (3, false) := by
  have h1 : (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s))
      agent (0, false) 1).1 = 1 := rfl
  have h2 : (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s))
      agent (0, false) 2).1 = 2 := by
    set st1 := Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s)) agent (0, false) 1
    set act1 := Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inl s)) agent (0, false) 1
    change ((unionMixWorld quiet hit cues (Sum.inl s)).step st1 act1).1 = 2
    dsimp only [unionMixWorld]
    rw [h1]
    simp
  set st2 := Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s)) agent (0, false) 2
  set act2 := Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inl s)) agent (0, false) 2
  change (unionMixWorld quiet hit cues (Sum.inl s)).step st2 act2 = (3, false)
  dsimp only [unionMixWorld]
  rw [h2]
  simp

private theorem unionMix_inr_state_le3 {iface : Interface} (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) (c : Fin 3) (agent : Kernel.Agent iface) :
    Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) agent (0, false) 0 = (0, false) ∧
    Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) agent (0, false) 1 = (1, false) ∧
    Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) agent (0, false) 2 = (2, false) ∧
    Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) agent (0, false) 3 = (3, false) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

private theorem unionMix_frozen0_sum_ge_two {iface : Interface} (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) (rival : Kernel.Agent iface)
    (frozen : FreezesWithRecentWindowOnClass (unionMixClass quiet hit cues) rival 0 0) :
    (2 : ℚ) ≤
      (if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl ⟨0, by decide⟩))
          rival (0, false) 4).2 then (0 : ℚ) else 1) +
      (if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl ⟨1, by decide⟩))
          rival (0, false) 4).2 then (0 : ℚ) else 1) +
      (if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl ⟨2, by decide⟩))
          rival (0, false) 4).2 then (0 : ℚ) else 1) := by
  have hActEq : ∀ s : Fin 3,
      Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inl s)) rival (0, false) 3 =
        Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inl ⟨0, by decide⟩))
          rival (0, false) 3 := by
    intro s
    have hEq := (frozen (Sum.inl ⟨0, by decide⟩)).actionAt_eq_of_recent_eq
      (w₂ := unionMixWorld quiet hit cues (Sum.inl s)) (s₂ := (0, false))
      (later := 3) rfl fun k hle hwin => by
        have hk3 : k = 3 := by omega
        subst hk3
        unfold Kernel.perceptAt
        dsimp only [unionMixClass]
        rw [unionMix_inl_state3, unionMix_inl_state3]
        rfl
    exact hEq.symm
  have hEval : ∀ s : Fin 3,
      (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s)) rival (0, false) 4).2 =
        decide ((Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inl ⟨0, by decide⟩))
          rival (0, false) 3).val = s.val) := by
    intro s
    change ((unionMixWorld quiet hit cues (Sum.inl s)).step
      (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s)) rival (0, false) 3)
      (Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inl s)) rival (0, false) 3)).2 = _
    rw [unionMix_inl_state3, hActEq s]
    rfl
  rw [hEval ⟨0, by decide⟩, hEval ⟨1, by decide⟩, hEval ⟨2, by decide⟩]
  exact fin3_miss_sum_ge_two _

private theorem unionMix_rewardOnly_sum_ge_two {iface : Interface} (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface)
    (hCueFeedback : ∀ c,
      (cues c).reward = quiet.reward ∧
      (cues c).frame.signals = quiet.frame.signals ∧
      (cues c).frame.potentials = quiet.frame.potentials ∧
      (cues c).frame.achieved = quiet.frame.achieved)
    (rival : Kernel.Agent iface)
    (blind : IsRewardOnly (unionMixClass quiet hit cues) rival) :
    (2 : ℚ) ≤
      (if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr ⟨0, by decide⟩))
          rival (0, false) 4).2 then (0 : ℚ) else 1) +
      (if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr ⟨1, by decide⟩))
          rival (0, false) 4).2 then (0 : ℚ) else 1) +
      (if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr ⟨2, by decide⟩))
          rival (0, false) 4).2 then (0 : ℚ) else 1) := by
  obtain ⟨shadow, hDriven, hTrace⟩ := blind
  have hActEq : ∀ c : Fin 3,
      Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inr c)) shadow (0, false) 3 =
        Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inr ⟨0, by decide⟩))
          shadow (0, false) 3 := by
    intro c
    rw [Kernel.actionAt_response (unionMixWorld quiet hit cues (Sum.inr c)) shadow (0, false) 3,
      Kernel.actionAt_response (unionMixWorld quiet hit cues (Sum.inr ⟨0, by decide⟩))
        shadow (0, false) 3]
    refine hDriven _ _ 3 fun k hk => ?_
    have hC := unionMix_inr_state_le3 quiet hit cues c shadow
    have h0 := unionMix_inr_state_le3 quiet hit cues ⟨0, by decide⟩ shadow
    match k with
    | 0 => unfold Kernel.perceptAt; rw [hC.1, h0.1]; rfl
    | 1 => unfold Kernel.perceptAt; rw [hC.2.1, h0.2.1]; rfl
    | 2 => unfold Kernel.perceptAt; rw [hC.2.2.1, h0.2.2.1]; rfl
    | 3 =>
      unfold Kernel.perceptAt
      rw [hC.2.2.2, h0.2.2.2]
      have hc := hCueFeedback c
      have h0f := hCueFeedback ⟨0, by decide⟩
      change ((cues c).reward, (cues c).frame.signals,
          (cues c).frame.potentials, (cues c).frame.achieved) =
        ((cues ⟨0, by decide⟩).reward, (cues ⟨0, by decide⟩).frame.signals,
          (cues ⟨0, by decide⟩).frame.potentials, (cues ⟨0, by decide⟩).frame.achieved)
      rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, h0f.1, h0f.2.1, h0f.2.2.1, h0f.2.2.2]
    | _ + 4 => omega
  have hEval : ∀ c : Fin 3,
      (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) rival (0, false) 4).2 =
        decide ((Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inr ⟨0, by decide⟩))
          shadow (0, false) 3).val = c.val) := by
    intro c
    have hT := (hTrace (Sum.inr c) 4).1
    dsimp only [unionMixClass] at hT
    rw [hT]
    change ((unionMixWorld quiet hit cues (Sum.inr c)).step
      (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) shadow (0, false) 3)
      (Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inr c)) shadow (0, false) 3)).2 = _
    rw [(unionMix_inr_state_le3 quiet hit cues c shadow).2.2.2, hActEq c]
    rfl
  rw [hEval ⟨0, by decide⟩, hEval ⟨1, by decide⟩, hEval ⟨2, by decide⟩]
  exact fin3_miss_sum_ge_two _

theorem unionRivalMix_refuted_by_expectedRegret {iface : Interface}
    (three : 3 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface)
    (rewardHit : Binary32 → Bool) (readCue : Percept iface → Fin 3)
    (hQuiet : rewardHit quiet.reward = false) (hHit : rewardHit hit.reward = true)
    (hCueFeedback : ∀ c,
      (cues c).reward = quiet.reward ∧
      (cues c).frame.signals = quiet.frame.signals ∧
      (cues c).frame.potentials = quiet.frame.potentials ∧
      (cues c).frame.achieved = quiet.frame.achieved)
    (hRead : ∀ c, readCue (cues c) = c) :
    ∃ (family : WorldClass iface) (spec : ExpectedRegretSpec Bool iface family)
      (coinFlip : SeededAgent Bool iface),
      MeetsExpectedRegret (spec.upTo 4) coinFlip ∧
      (∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
          (rival : SeededAgent RivalSeed iface),
        (∀ s ∈ rivalDist.support, IsExperienceFree (rival.agent s)) →
        ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival) ∧
      (∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
          (rival : SeededAgent RivalSeed iface),
        (∀ s ∈ rivalDist.support, IsReactive (rival.agent s)) →
        ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival) ∧
      (∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
          (rival : SeededAgent RivalSeed iface),
        (∀ s ∈ rivalDist.support, IsRewardOnly family (rival.agent s)) →
        ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival) ∧
      (∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
          (rival : SeededAgent RivalSeed iface),
        (∀ s ∈ rivalDist.support, FreezesWithRecentWindowOnClass family (rival.agent s) 0 0) →
        ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival) ∧
      ∀ (Within : Kernel.Agent iface → Prop) (scope : Frame2Scope)
        (publicSolvers : PublicSolverClass iface Within)
        (constituents : UncomposedConstituents iface)
        (naiveWiring : SoundNaiveWiring iface Within constituents),
        ¬ StochasticExpectedRegretResult scope family spec Within 0 4 0 true
          publicSolvers constituents naiveWiring coinFlip := by
  let family := unionMixClass quiet hit cues
  let spec : ExpectedRegretSpec Bool iface family :=
    { dist := uniformBoolDist
      regret := fun _ _ tr => if (tr 4).1.2 then 0 else 1
      regretNonneg := fun _ _ tr => by cases (tr 4).1.2 <;> [exact zero_le_one; exact le_rfl]
      minHorizon := 4
      withinHorizon := fun _ h hMin tr₁ tr₂ hEq => by rw [hEq 4 hMin]
      bound := fun _ => (1 : ℚ) / 2
      sameWorld := fun first second hw _ _ _ => by
        have hEq := unionMix_index_eq three quiet hit cues hw
        subst hEq
        rfl }
  let coinFlip : SeededAgent Bool iface :=
    ⟨fun b => if b then unionMixReactivePerceiver three readCue
      else unionMixRewardOnlyLearner three rewardHit⟩
  have hMeets : MeetsExpectedRegret (spec.upTo 4) coinFlip := by
    rw [meetsExpectedRegret_upTo_iff]
    intro idx h hMin hLe
    have hEq4 : h = 4 := Nat.le_antisymm hLe hMin
    subst hEq4
    change uniformBoolDist.expect (fun b =>
      if (Kernel.stateAt (unionMixWorld quiet hit cues idx) (coinFlip.agent b) (0, false) 4).2
      then (0 : ℚ) else 1) ≤ (1 : ℚ) / 2
    rw [uniformBoolDist_expect]
    cases idx with
    | inl s =>
      have hWin := unionMixRewardOnlyLearner_solves_inl three quiet hit cues rewardHit
        hQuiet hHit s
      simp only [coinFlip, Bool.false_eq_true, ↓reduceIte, hWin]
      exact half_zero_plus_half_bool_le _
    | inr c =>
      have hWin := unionMixReactivePerceiver_solves_inr three quiet hit cues readCue hRead c
      simp only [coinFlip, ↓reduceIte, Bool.false_eq_true, hWin]
      exact half_bool_plus_half_zero_le _
  have hFrozFail : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededAgent RivalSeed iface),
      (∀ s ∈ rivalDist.support, FreezesWithRecentWindowOnClass family (rival.agent s) 0 0) →
      ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival := by
    intro RivalSeed rivalDist rival hFroz hMet
    rw [meetsExpectedRegret_upTo_iff] at hMet
    have h0 := hMet (Sum.inl ⟨0, by decide⟩) 4 le_rfl le_rfl
    have h1 := hMet (Sum.inl ⟨1, by decide⟩) 4 le_rfl le_rfl
    have h2 := hMet (Sum.inl ⟨2, by decide⟩) 4 le_rfl le_rfl
    have hSumGe : (2 : ℚ) ≤
        rivalDist.expect (fun s =>
          if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl ⟨0, by decide⟩))
            (rival.agent s) (0, false) 4).2 then (0 : ℚ) else 1) +
        rivalDist.expect (fun s =>
          if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl ⟨1, by decide⟩))
            (rival.agent s) (0, false) 4).2 then (0 : ℚ) else 1) +
        rivalDist.expect (fun s =>
          if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl ⟨2, by decide⟩))
            (rival.agent s) (0, false) 4).2 then (0 : ℚ) else 1) := by
      rw [← rivalDist.expect_add, ← rivalDist.expect_add, ← rivalDist.expect_const (2 : ℚ)]
      exact rivalDist.expect_mono fun s hs =>
        unionMix_frozen0_sum_ge_two quiet hit cues (rival.agent s) (hFroz s hs)
    exact three_le_half_sum_impossible hSumGe h0 h1 h2
  have hRewFail : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededAgent RivalSeed iface),
      (∀ s ∈ rivalDist.support, IsRewardOnly family (rival.agent s)) →
      ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival := by
    intro RivalSeed rivalDist rival hBlind hMet
    rw [meetsExpectedRegret_upTo_iff] at hMet
    have h0 := hMet (Sum.inr ⟨0, by decide⟩) 4 le_rfl le_rfl
    have h1 := hMet (Sum.inr ⟨1, by decide⟩) 4 le_rfl le_rfl
    have h2 := hMet (Sum.inr ⟨2, by decide⟩) 4 le_rfl le_rfl
    have hSumGe : (2 : ℚ) ≤
        rivalDist.expect (fun s =>
          if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr ⟨0, by decide⟩))
            (rival.agent s) (0, false) 4).2 then (0 : ℚ) else 1) +
        rivalDist.expect (fun s =>
          if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr ⟨1, by decide⟩))
            (rival.agent s) (0, false) 4).2 then (0 : ℚ) else 1) +
        rivalDist.expect (fun s =>
          if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr ⟨2, by decide⟩))
            (rival.agent s) (0, false) 4).2 then (0 : ℚ) else 1) := by
      rw [← rivalDist.expect_add, ← rivalDist.expect_add, ← rivalDist.expect_const (2 : ℚ)]
      exact rivalDist.expect_mono fun s hs =>
        unionMix_rewardOnly_sum_ge_two quiet hit cues hCueFeedback (rival.agent s) (hBlind s hs)
    exact three_le_half_sum_impossible hSumGe h0 h1 h2
  refine ⟨family, spec, coinFlip, hMeets,
    fun _ d r hFree =>
      hFrozFail _ d r fun s hs => (hFree s hs).freezesWithRecentWindowOnClass family 0 0,
    fun _ d r hReact =>
      hFrozFail _ d r fun s hs => (hReact s hs).freezesWithRecentWindowOnClass family 0 0,
    hRewFail,
    hFrozFail,
    fun Within scope publicSolvers constituents naiveWiring res => ?_⟩
  refine res.refuses_unionRivalMixture ?_
  intro b _
  cases b
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,
      unionMixRewardOnlyLearner_isRewardOnly three rewardHit family⟩))
  · exact Or.inr (Or.inl (unionMixReactivePerceiver_isReactive three readCue))

theorem unionRivalMix_refuted_by_highProb {iface : Interface}
    (three : 3 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface)
    (rewardHit : Binary32 → Bool) (readCue : Percept iface → Fin 3)
    (hQuiet : rewardHit quiet.reward = false) (hHit : rewardHit hit.reward = true)
    (hCueFeedback : ∀ c,
      (cues c).reward = quiet.reward ∧
      (cues c).frame.signals = quiet.frame.signals ∧
      (cues c).frame.potentials = quiet.frame.potentials ∧
      (cues c).frame.achieved = quiet.frame.achieved)
    (hRead : ∀ c, readCue (cues c) = c) :
    ∃ (family : WorldClass iface) (spec : HighProbSpec Bool iface family)
      (coinFlip : SeededAgent Bool iface),
      MeetsHighProb spec coinFlip ∧
      (∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
          (rival : SeededAgent RivalSeed iface),
        (∀ s ∈ rivalDist.support, IsExperienceFree (rival.agent s)) →
        ¬ MeetsHighProb (spec.withDist rivalDist) rival) ∧
      (∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
          (rival : SeededAgent RivalSeed iface),
        (∀ s ∈ rivalDist.support, IsReactive (rival.agent s)) →
        ¬ MeetsHighProb (spec.withDist rivalDist) rival) ∧
      (∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
          (rival : SeededAgent RivalSeed iface),
        (∀ s ∈ rivalDist.support, IsRewardOnly family (rival.agent s)) →
        ¬ MeetsHighProb (spec.withDist rivalDist) rival) ∧
      (∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
          (rival : SeededAgent RivalSeed iface),
        (∀ s ∈ rivalDist.support, FreezesWithRecentWindowOnClass family (rival.agent s) 0 0) →
        ¬ MeetsHighProb (spec.withDist rivalDist) rival) ∧
      ∀ (Within : Kernel.Agent iface → Prop) (scope : Frame2Scope)
        (publicSolvers : PublicSolverClass iface Within)
        (constituents : UncomposedConstituents iface)
        (naiveWiring : SoundNaiveWiring iface Within constituents),
        ¬ StochasticHighProbResult scope family spec Within 0 0 true
          publicSolvers constituents naiveWiring coinFlip := by
  let family := unionMixClass quiet hit cues
  let spec : HighProbSpec Bool iface family :=
    { dist := uniformBoolDist
      horizon := 4
      failBound := (1 : ℚ) / 2
      failBoundPos := half_bounds.1
      failBoundLtOne := half_bounds.2
      Goal := fun _ tr => (tr 4).1.2 = true
      withinHorizon := fun _ tr₁ tr₂ hEq h => by rw [← hEq 4 le_rfl]; exact h
      sameWorld := fun first second hw _ _ h => by
        have hEq := unionMix_index_eq three quiet hit cues hw
        subst hEq
        exact h }
  let coinFlip : SeededAgent Bool iface :=
    ⟨fun b => if b then unionMixReactivePerceiver three readCue
      else unionMixRewardOnlyLearner three rewardHit⟩
  have hIndEq : ∀ (b : Bool),
      (letI := Classical.propDecidable
       if ¬ b = true then (1 : ℚ) else 0) = if b then 0 else 1 := by
    intro b
    cases b <;> simp
  have hMeets : MeetsHighProb spec coinFlip := by
    intro idx
    change uniformBoolDist.failProb (fun b =>
      ¬ (Kernel.stateAt (unionMixWorld quiet hit cues idx)
          (coinFlip.agent b) (0, false) 4).2 = true) ≤ (1 : ℚ) / 2
    rw [uniformBoolDist.failProb_eq_expect_indicator, uniformBoolDist_expect]
    simp only [hIndEq]
    cases idx with
    | inl s =>
      have hWin := unionMixRewardOnlyLearner_solves_inl three quiet hit cues rewardHit
        hQuiet hHit s
      simp only [coinFlip, Bool.false_eq_true, ↓reduceIte, hWin]
      exact half_zero_plus_half_bool_le _
    | inr c =>
      have hWin := unionMixReactivePerceiver_solves_inr three quiet hit cues readCue hRead c
      simp only [coinFlip, ↓reduceIte, Bool.false_eq_true, hWin]
      exact half_bool_plus_half_zero_le _
  have hFrozFail : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededAgent RivalSeed iface),
      (∀ s ∈ rivalDist.support, FreezesWithRecentWindowOnClass family (rival.agent s) 0 0) →
      ¬ MeetsHighProb (spec.withDist rivalDist) rival := by
    intro RivalSeed rivalDist rival hFroz hMet
    have h0 := hMet (Sum.inl ⟨0, by decide⟩)
    have h1 := hMet (Sum.inl ⟨1, by decide⟩)
    have h2 := hMet (Sum.inl ⟨2, by decide⟩)
    dsimp only [HighProbSpec.withDist, spec, family, unionMixClass, traceOf] at h0 h1 h2
    rw [rivalDist.failProb_eq_expect_indicator] at h0 h1 h2
    have hSumGe : (2 : ℚ) ≤
        rivalDist.expect (fun s => letI := Classical.propDecidable
          if ¬ (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl (0 : Fin 3)))
            (rival.agent s) (0, false) 4).2 = true then (1 : ℚ) else 0) +
        rivalDist.expect (fun s => letI := Classical.propDecidable
          if ¬ (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl (1 : Fin 3)))
            (rival.agent s) (0, false) 4).2 = true then (1 : ℚ) else 0) +
        rivalDist.expect (fun s => letI := Classical.propDecidable
          if ¬ (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl (2 : Fin 3)))
            (rival.agent s) (0, false) 4).2 = true then (1 : ℚ) else 0) := by
      rw [← rivalDist.expect_add, ← rivalDist.expect_add, ← rivalDist.expect_const (2 : ℚ)]
      refine rivalDist.expect_mono fun s hs => ?_
      simp only [hIndEq]
      exact unionMix_frozen0_sum_ge_two quiet hit cues (rival.agent s) (hFroz s hs)
    exact three_le_half_sum_impossible hSumGe h0 h1 h2
  have hRewFail : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededAgent RivalSeed iface),
      (∀ s ∈ rivalDist.support, IsRewardOnly family (rival.agent s)) →
      ¬ MeetsHighProb (spec.withDist rivalDist) rival := by
    intro RivalSeed rivalDist rival hBlind hMet
    have h0 := hMet (Sum.inr ⟨0, by decide⟩)
    have h1 := hMet (Sum.inr ⟨1, by decide⟩)
    have h2 := hMet (Sum.inr ⟨2, by decide⟩)
    dsimp only [HighProbSpec.withDist, spec, family, unionMixClass, traceOf] at h0 h1 h2
    rw [rivalDist.failProb_eq_expect_indicator] at h0 h1 h2
    have hSumGe : (2 : ℚ) ≤
        rivalDist.expect (fun s => letI := Classical.propDecidable
          if ¬ (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr (0 : Fin 3)))
            (rival.agent s) (0, false) 4).2 = true then (1 : ℚ) else 0) +
        rivalDist.expect (fun s => letI := Classical.propDecidable
          if ¬ (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr (1 : Fin 3)))
            (rival.agent s) (0, false) 4).2 = true then (1 : ℚ) else 0) +
        rivalDist.expect (fun s => letI := Classical.propDecidable
          if ¬ (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr (2 : Fin 3)))
            (rival.agent s) (0, false) 4).2 = true then (1 : ℚ) else 0) := by
      rw [← rivalDist.expect_add, ← rivalDist.expect_add, ← rivalDist.expect_const (2 : ℚ)]
      refine rivalDist.expect_mono fun s hs => ?_
      simp only [hIndEq]
      exact unionMix_rewardOnly_sum_ge_two quiet hit cues hCueFeedback (rival.agent s)
        (hBlind s hs)
    exact three_le_half_sum_impossible hSumGe h0 h1 h2
  refine ⟨family, spec, coinFlip, hMeets,
    fun _ d r hFree =>
      hFrozFail _ d r fun s hs => (hFree s hs).freezesWithRecentWindowOnClass family 0 0,
    fun _ d r hReact =>
      hFrozFail _ d r fun s hs => (hReact s hs).freezesWithRecentWindowOnClass family 0 0,
    hRewFail,
    hFrozFail,
    fun Within scope publicSolvers constituents naiveWiring res => ?_⟩
  refine res.refuses_unionRivalMixture ?_
  intro b _
  cases b
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,
      unionMixRewardOnlyLearner_isRewardOnly three rewardHit family⟩))
  · exact Or.inr (Or.inl (unionMixReactivePerceiver_isReactive three readCue))

private def jointChanWorld {iface : Interface} (quiet : Percept iface) (b : Bool × Bool) :
    Kernel.World iface where
  State := Bool × Bool × Bool
  step _ a := (true, decide (decide (a.val / 2 = 1) = b.1), decide (decide (a.val % 2 = 1) = b.2))
  percept _ := quiet

private def jointChanClass {iface : Interface} (quiet : Percept iface) : WorldClass iface where
  Index := Bool × Bool
  world := jointChanWorld quiet
  start _ := (false, false, false)

private theorem jointChan_index_eq {iface : Interface} (four : 4 ≤ iface.actions.word.toNat)
    (quiet : Percept iface) {first second : Bool × Bool}
    (hw : jointChanWorld quiet first = jointChanWorld quiet second) : first = second := by
  have hStep : (jointChanWorld quiet first).step = (jointChanWorld quiet second).step :=
    eq_of_heq (world_step_heq hw)
  have hEval := congrFun (congrFun hStep (false, false, false)) ⟨3, by omega⟩
  simp [jointChanWorld] at hEval
  rcases first with ⟨f0, f1⟩
  rcases second with ⟨s0, s1⟩
  cases f0 <;> cases s0 <;> cases f1 <;> cases s1 <;> simp at hEval ⊢

private def jointChanConstAgent {iface : Interface} (four : 4 ≤ iface.actions.word.toNat)
    (b0 b1 : Bool) : Kernel.Agent iface where
  Memory := Unit
  initial := ()
  act _ _ := (⟨(if b0 then 2 else 0) + (if b1 then 1 else 0), by
    cases b0 <;> cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩, ())

private def jointChanConstituents {iface : Interface} (four : 4 ≤ iface.actions.word.toNat) :
    UncomposedConstituents iface where
  ConstituentId := Fin 2 × Bool
  agent id :=
    if id.1.val = 0 then jointChanConstAgent four id.2 false
    else jointChanConstAgent four false id.2

private def jointChanActProj {iface : Interface} (j : Fin 2) (a : Kernel.Act iface) : Bool :=
  if j.val = 0 then decide (a.val / 2 = 1) else decide (a.val % 2 = 1)

private def jointChanCombine {iface : Interface} (four : 4 ≤ iface.actions.word.toNat)
    (acts : Fin 2 → Bool) : Kernel.Act iface :=
  ⟨(if acts 0 then 2 else 0) + (if acts 1 then 1 else 0), by
    cases acts 0 <;> cases acts 1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩

private theorem jointChan_actProj_combine {iface : Interface} (four : 4 ≤ iface.actions.word.toNat)
    (j : Fin 2) (acts : Fin 2 → Bool) :
    jointChanActProj j (jointChanCombine four acts) = acts j := by
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ => exact rawBits_div2 (acts 0) (acts 1)
  | 1, _ => exact rawBits_mod2 (acts 0) (acts 1)

theorem expectedRegret_max_factorized_not_additive {iface : Interface}
    (four : 4 ≤ iface.actions.word.toNat) (quiet : Percept iface) :
    ∃ (family : WorldClass iface) (spec : ExpectedRegretSpec (Bool × Bool) iface family)
      (constituents : UncomposedConstituents iface),
      ¬ ExpectedRegretNonFactorizedOver spec 1 constituents ∧
      ∀ (b0 b1 : Bool) (f0 f1 : Bool → ℚ),
        (∀ s0 s1 : Bool, (if s0 = b0 ∧ s1 = b1 then (0 : ℚ) else 1) ≤ f0 s0 + f1 s1) →
        (1 : ℚ) ≤ uniformBoolPairDist.expect (fun p => f0 p.1 + f1 p.2) := by
  let family := jointChanClass quiet
  let spec : ExpectedRegretSpec (Bool × Bool) iface family :=
    { dist := uniformBoolPairDist
      regret := fun _ _ tr => if (tr 1).1.2.1 ∧ (tr 1).1.2.2 then 0 else 1
      regretNonneg := fun _ _ tr => by
        by_cases h : (tr 1).1.2.1 ∧ (tr 1).1.2.2 <;> simp [h]
      minHorizon := 1
      withinHorizon := fun _ h hMin tr₁ tr₂ hEq => by rw [hEq 1 hMin]
      bound := fun _ => (3 : ℚ) / 4
      sameWorld := fun first second hw _ _ _ => by
        have hEq := jointChan_index_eq four quiet hw
        subst hEq
        rfl }
  let split : ExpectedRegretParallelChannelFactorization spec 1 (jointChanConstituents four) :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := fun j =>
        ⟨fun p => (jointChanConstituents four).agent (j, if j.val = 0 then p.1 else p.2)⟩
      memberMix := fun j p _ => ⟨(j, if j.val = 0 then p.1 else p.2), rfl⟩
      ActChan := fun _ => Bool
      actProj := jointChanActProj
      combine := jointChanCombine four
      actProj_combine := fun j acts => jointChan_actProj_combine four j acts
      StateChan := fun _ _ => Bool
      stateProj := jointChanStateProj
      stepChan := fun j idx _ a => decide (a = if j.val = 0 then idx.1 else idx.2)
      nonInterfering := fun j idx _ _ _ _ a => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun j _ _ _ _ m₁ m₂ _ _ _ _ _ _ => by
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
        rw [uniformBoolPairDist_expect]
        cases b0 <;> cases b1 <;>
          simp [family, jointChanClass, jointChanWorld, jointChanConstituents, jointChanConstAgent,
            jointChanStateProj, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact, spec,
            three_inv_four_eq] }
  exact ⟨family, spec, jointChanConstituents four,
    fun hNon => hNon (Bool × Bool) uniformBoolPairDist ⟨split⟩,
    fun b0 b1 f0 f1 hB => additive_bound_on_max_ge_one b0 b1 f0 f1 hB⟩

theorem highProb_disjunctive_factorized_not_conjunctive {iface : Interface}
    (four : 4 ≤ iface.actions.word.toNat) (quiet : Percept iface) :
    ∃ (family : WorldClass iface) (spec : HighProbSpec (Bool × Bool) iface family)
      (constituents : UncomposedConstituents iface),
      ¬ HighProbNonFactorizedOver spec constituents ∧
      ∀ (b0 b1 : Bool) (G0 G1 : Bool → Prop),
        (∀ s0 s1 : Bool, G0 s0 ∧ G1 s1 → (s0 = b0 ∨ s1 = b1)) →
        (1 : ℚ) / 2 ≤ uniformBoolPairDist.failProb (fun p => ¬ (G0 p.1 ∧ G1 p.2)) := by
  let family := jointChanClass quiet
  let spec : HighProbSpec (Bool × Bool) iface family :=
    { dist := uniformBoolPairDist
      horizon := 1
      failBound := (1 : ℚ) / 4
      failBoundPos := quarter_bounds.1
      failBoundLtOne := lt_trans quarter_bounds.2.1 half_bounds.2
      Goal := fun _ tr => (tr 1).1.2.1 = true ∨ (tr 1).1.2.2 = true
      withinHorizon := fun _ tr₁ tr₂ hEq h => by rw [← hEq 1 le_rfl]; exact h
      sameWorld := fun first second hw _ _ h => by
        have hEq := jointChan_index_eq four quiet hw
        subst hEq
        exact h }
  let split : HighProbParallelChannelFactorization spec (jointChanConstituents four) :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := fun j =>
        ⟨fun p => (jointChanConstituents four).agent (j, if j.val = 0 then p.1 else p.2)⟩
      memberMix := fun j p _ => ⟨(j, if j.val = 0 then p.1 else p.2), rfl⟩
      ActChan := fun _ => Bool
      actProj := jointChanActProj
      combine := jointChanCombine four
      actProj_combine := fun j acts => jointChan_actProj_combine four j acts
      StateChan := fun _ _ => Bool
      stateProj := jointChanStateProj
      stepChan := fun j idx _ a => decide (a = if j.val = 0 then idx.1 else idx.2)
      nonInterfering := fun j idx _ _ _ _ a => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun j _ _ _ _ m₁ m₂ _ _ _ _ _ _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => exact ⟨rfl, fun _ => trivial⟩
        | 1, _ => exact ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∨ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ _ _ hCh => hCh
      jointSmallFailure := fun idx => by
        rcases idx with ⟨b0, b1⟩
        rw [uniformBoolPairDist.failProb_eq_expect_indicator, uniformBoolPairDist_expect]
        cases b0 <;> cases b1 <;>
          simp [family, jointChanClass, jointChanWorld, jointChanConstituents, jointChanConstAgent,
            jointChanStateProj, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact, spec] }
  exact ⟨family, spec, jointChanConstituents four,
    fun hNon => hNon (Bool × Bool) uniformBoolPairDist ⟨split⟩,
    fun b0 b1 G0 G1 hImp => conjunctive_failProb_on_disj_ge_half b0 b1 G0 G1 hImp⟩

theorem inhabited_pacHighProb_nondet {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents)
      (candidate : ∀ _ : ℚ, SeededAgent Bool iface),
      PacHighProbResult .monolithicTrackB (twoPhaseSwitchClass quiet hit) 6
        (twoPhaseHitTask quiet hit).Goal (twoPhaseHitTask quiet hit).withinHorizon
        (twoPhaseHitTask quiet hit).sameWorld ((1 : ℚ) / 4) (fun _ => Bool)
        (fun δ hPos hLe => skewedBoolDist δ hPos (lt_of_le_of_lt hLe quarter_bounds.2.2))
        (fun a => MemoryWithin a 2) 2 0 false publicSolvers constituents naiveWiring candidate ∧
      ∀ (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ (1 : ℚ) / 4),
        let d := skewedBoolDist δ hPos (lt_of_le_of_lt hLe quarter_bounds.2.2)
        0 < d.failProb (fun s => ¬ (twoPhaseHitTask quiet hit).Goal true
          (traceOf (twoPhaseSwitchWorld quiet hit true) ((candidate δ).agent s) (0, false))) ∧
        d.failProb (fun s => ¬ (twoPhaseHitTask quiet hit).Goal true
          (traceOf (twoPhaseSwitchWorld quiet hit true) ((candidate δ).agent s) (0, false))) =
            δ := by
  let solver0 : Kernel.Agent iface := constActionAgent two false
  have hSolverMem : MemoryWithin solver0 2 :=
    ⟨⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩⟩
  have hSolverFree : IsExperienceFree solver0 := ⟨id, fun _ _ => rfl⟩
  let publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => solver0
      within := fun _ _ => hSolverMem }
  let constituents : UncomposedConstituents iface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => solver0
      within := fun _ _ => hSolverMem }
  let cand : SeededAgent Bool iface :=
    ⟨fun b => if b then solver0 else twoBitSwitchLearner two isHit⟩
  have hLearnerSolves : ∀ secret,
      (twoPhaseHitTask quiet hit).Goal secret
        (traceOf (twoPhaseSwitchWorld quiet hit secret) (twoBitSwitchLearner two isHit)
          (0, false)) := fun secret => by
    cases secret <;>
      simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
        twoPhaseSwitchWorld, twoBitSwitchLearner, bitAct, quietFalse, hitTrue]
  have hConstFalse :
      (twoPhaseHitTask quiet hit).Goal false
        (traceOf (twoPhaseSwitchWorld quiet hit false) solver0 (0, false)) := by
    simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
      twoPhaseSwitchWorld, solver0, constActionAgent, bitAct]
  have hConstTrueFail :
      ¬ (twoPhaseHitTask quiet hit).Goal true
        (traceOf (twoPhaseSwitchWorld quiet hit true) solver0 (0, false)) := by
    simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
      twoPhaseSwitchWorld, solver0, constActionAgent, bitAct]
  refine ⟨publicSolvers, constituents, naiveWiring, fun _ => cand,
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
            candidateWithin := fun b => by
              cases b
              · exact twoBitSwitchLearner_memory two isHit
              · exact hSolverMem
            beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
              twoPhase_highProb_not_meets_of_detFail quiet hit rivalDist δ hPos hLtHalf rival
                fun seed hs =>
                  twoPhase_activeRival_detFail quiet hit (hMix seed hs)
                    (fun _ _ => twoPhaseHitTask_freezes_fails quiet hit solver0
                      (hSolverFree.freezesOnClass (twoPhaseSwitchClass quiet hit) 2))
                    (fun h => Frame2Scope.noConfusion h) (fun h => Frame2Scope.noConfusion h)
            constituentsDistinct := fun h => Frame2Scope.noConfusion h
            naiveWiringCovers := fun h => Frame2Scope.noConfusion h
            nonDecomposable := fun h => Frame2Scope.noConfusion h
            nonFactorized := fun h => Frame2Scope.noConfusion h } },
    fun δ hPos hLe => by
      have hLtOne : δ < 1 := lt_of_le_of_lt hLe quarter_bounds.2.2
      have hEq : (skewedBoolDist δ hPos hLtOne).failProb (fun s =>
          ¬ (twoPhaseHitTask quiet hit).Goal true
            (traceOf (twoPhaseSwitchWorld quiet hit true) (cand.agent s) (0, false))) = δ :=
        skewedBoolDist_failProb_trueOnly δ hPos hLtOne _
          (not_not.mpr (hLearnerSolves true)) hConstTrueFail
      exact ⟨hEq.symm ▸ hPos, hEq⟩⟩

theorem inhabited_highProb_nondet {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : HighProbSpec Bool iface (twoPhaseSwitchClass quiet hit))
      (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents)
      (candidate : SeededAgent Bool iface),
      StochasticHighProbResult .monolithicTrackB (twoPhaseSwitchClass quiet hit) spec
        (fun a => MemoryWithin a 2) 2 0 false publicSolvers constituents naiveWiring candidate ∧
      0 < spec.dist.failProb (fun s => ¬ spec.Goal true
        (traceOf (twoPhaseSwitchWorld quiet hit true) (candidate.agent s) (0, false))) ∧
      spec.dist.failProb (fun s => ¬ spec.Goal true
        (traceOf (twoPhaseSwitchWorld quiet hit true) (candidate.agent s) (0, false))) ≤
          spec.failBound := by
  obtain ⟨publicSolvers, constituents, naiveWiring, candidate, hPac, hStrict⟩ :=
    inhabited_pacHighProb_nondet two quiet hit isHit quietFalse hitTrue
  have hRes := hPac.atDelta ((1 : ℚ) / 4) quarter_bounds.1 le_rfl
  obtain ⟨hPos, hEq⟩ := hStrict ((1 : ℚ) / 4) quarter_bounds.1 le_rfl
  exact ⟨_, publicSolvers, constituents, naiveWiring, candidate ((1 : ℚ) / 4), hRes, hPos,
    le_of_eq hEq⟩

end AcornVerif.Frame2
