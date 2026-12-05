module

public import AcornContractsVerif.Frame2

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
    { cutoffPos := by decide
      beforeHorizon := by change 2 < 6; decide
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
      beatsStopsLearning := fun rival _ t ht w hw postPolicy =>
        twoPhaseHitTask_freezesWindow0_fails quiet hit
          (freezeWindowAt t w rival postPolicy)
          (Nat.eq_zero_of_le_zero hw ▸
            (freezeWindowAt_freezesWithRecentWindowOnClass
              (twoPhaseSwitchClass quiet hit) t w rival postPolicy).mono_time ht)
      beatsPublicSolver := fun _ _ =>
        twoPhaseHitTask_freezes_fails quiet hit solver0
          (hSolverFree.freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
      constituentsDistinct := fun h => Frame2Scope.noConfusion h
      naiveWiringCovers := fun h => Frame2Scope.noConfusion h
      constituentsFail := fun h => Frame2Scope.noConfusion h
      naiveWiringFails := fun h => Frame2Scope.noConfusion h
      beatsUncoupledRouter := fun h => Frame2Scope.noConfusion h
      nonDecomposable := fun h => Frame2Scope.noConfusion h
      nonFactorized := fun h => Frame2Scope.noConfusion h }⟩

private def quietOneHitZeroAgent {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (isHit : Percept iface → Bool) : Kernel.Agent iface where
  Memory := Unit
  initial := ()
  act _ percept := (bitAct two (!isHit percept), ())

private def compConstituents {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (isHit : Percept iface → Bool) : UncomposedConstituents iface where
  ConstituentId := Bool
  agent b := if b then quietOneHitZeroAgent two isHit else constActionAgent two true

private theorem compConstituents_memInvariant {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (isHit : Percept iface → Bool)
    (c : (compConstituents two isHit).ConstituentId) :
    ∀ m p, (((compConstituents two isHit).agent c).act m p).2 = m := by
  cases c <;> intro ⟨⟩ _ <;> rfl

private theorem compConstituents_experienceFree {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (isHit : Percept iface → Bool)
    (c : (compConstituents two isHit).ConstituentId) :
    IsExperienceFree ((compConstituents two isHit).agent c) :=
  ⟨id, compConstituents_memInvariant two isHit c⟩

private theorem compConstituents_fail_false {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (isHit : Percept iface → Bool) (quietFalse : isHit quiet = false)
    (c : (compConstituents two isHit).ConstituentId) :
    ¬ (twoPhaseHitTask quiet hit).Goal false
      (traceOf (twoPhaseSwitchWorld quiet hit false)
        ((compConstituents two isHit).agent c) (0, false)) := by
  have hS4 :=
    (twoPhaseSwitch_state_even quiet hit false ((compConstituents two isHit).agent c)).2
  intro hMet
  have hStep : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false)
      ((compConstituents two isHit).agent c) (0, false) 5).2 =
      decide ((Kernel.actionAt (twoPhaseSwitchWorld quiet hit false)
        ((compConstituents two isHit).agent c) (0, false) 4).val = 0) := by
    change ((twoPhaseSwitchWorld quiet hit false).step
      (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false)
        ((compConstituents two isHit).agent c) (0, false) 4)
      (Kernel.actionAt (twoPhaseSwitchWorld quiet hit false)
        ((compConstituents two isHit).agent c) (0, false) 4)).2 = _
    rw [hS4]
    rfl
  have hActVal : (Kernel.actionAt (twoPhaseSwitchWorld quiet hit false)
      ((compConstituents two isHit).agent c) (0, false) 4).val = 1 := by
    unfold Kernel.actionAt Kernel.perceptAt
    rw [hS4]
    cases c <;> simp [compConstituents, constActionAgent, quietOneHitZeroAgent,
      twoPhaseSwitchWorld, bitAct, quietFalse]
  change (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false)
    ((compConstituents two isHit).agent c) (0, false) 5).2 = true at hMet
  rw [hStep, hActVal] at hMet
  exact Bool.noConfusion hMet

private theorem compConstituents_action3_ne {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (isHit : Percept iface → Bool) (quietFalse : isHit quiet = false)
    (hitTrue : isHit hit = true) :
    Kernel.actionAt (twoPhaseSwitchWorld quiet hit true)
        ((compConstituents two isHit).agent false) (0, false) 3 ≠
      Kernel.actionAt (twoPhaseSwitchWorld quiet hit true)
        ((compConstituents two isHit).agent true) (0, false) 3 := by
  intro hEq
  have hVal := congrArg Fin.val hEq
  simp [compConstituents, Kernel.actionAt, Kernel.memoryAt, Kernel.perceptAt,
    Kernel.stateAt, Kernel.loop, Kernel.interact, twoPhaseSwitchWorld,
    constActionAgent, quietOneHitZeroAgent, bitAct, quietFalse, hitTrue] at hVal

private theorem compConstituents_traces_ne {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (isHit : Percept iface → Bool) (quietFalse : isHit quiet = false)
    (hitTrue : isHit hit = true) :
    traceOf (twoPhaseSwitchWorld quiet hit true)
        ((compConstituents two isHit).agent false) (0, false) ≠
      traceOf (twoPhaseSwitchWorld quiet hit true)
        ((compConstituents two isHit).agent true) (0, false) := fun hEq =>
  compConstituents_action3_ne two quiet hit isHit quietFalse hitTrue
    (congrArg (fun tr => (tr 3).2) hEq)

private theorem compConstituents_distinct {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (isHit : Percept iface → Bool) (quietFalse : isHit quiet = false)
    (hitTrue : isHit hit = true) (horizon : ℕ) (hHor : 3 ≤ horizon) :
    HasDistinctConstituents (twoPhaseSwitchClass quiet hit) horizon
      (compConstituents two isHit) :=
  ⟨false, true, Bool.noConfusion, true, 3, hHor,
    Or.inr (compConstituents_action3_ne two quiet hit isHit quietFalse hitTrue)⟩

private def compNaiveWiring {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (isHit : Percept iface → Bool) :
    SoundNaiveWiring iface (fun a => MemoryWithin a 2) (compConstituents two isHit) where
  Params := Unit
  Admissible _ := True
  nonempty := ⟨(), trivial⟩
  members _ := [false, true]
  wire _ f :=
    pairToggleWiring (f false (List.Mem.head _)) (f true (List.Mem.tail _ (List.Mem.head _)))
  within _ _ := by
    refine ⟨⟨fun (m : Bool × Unit × Unit) =>
      ⟨if m.1 then 1 else 0, by cases m.1 <;> decide⟩, ?_⟩⟩
    rintro ⟨b1, ⟨⟩, ⟨⟩⟩ ⟨b2, ⟨⟩, ⟨⟩⟩ hEq
    have hVal := congrArg Fin.val hEq
    cases b1 <;> cases b2 <;> first | rfl | simp at hVal

private theorem pairToggleWiring_driven {iface : Interface} (a1 a2 : Kernel.Agent iface)
    (ps : ℕ → Percept iface) : ∀ t : ℕ,
    Kernel.driven (pairToggleWiring a1 a2) ps t =
      (decide (t % 2 = 1), Kernel.driven a1 ps t, Kernel.driven a2 ps t)
  | 0 => rfl
  | t + 1 => by
    have ih := pairToggleWiring_driven a1 a2 ps t
    change ((pairToggleWiring a1 a2).act (Kernel.driven (pairToggleWiring a1 a2) ps t) (ps t)).2 = _
    rw [ih]
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    change (!decide (t % 2 = 1)) = decide ((t + 1) % 2 = 1)
    by_cases h : t % 2 = 1
    · have h' : (t + 1) % 2 ≠ 1 := by omega
      simp [h, h']
    · have h' : (t + 1) % 2 = 1 := by omega
      simp [h, h']

private theorem pairToggleWiring_response_congr {iface : Interface}
    {a1 a2 b1 b2 : Kernel.Agent iface}
    (h1 : AgentsResponseEquiv a1 b1) (h2 : AgentsResponseEquiv a2 b2) :
    AgentsResponseEquiv (pairToggleWiring a1 a2) (pairToggleWiring b1 b2) := by
  intro ps t
  change ((pairToggleWiring a1 a2).act (Kernel.driven (pairToggleWiring a1 a2) ps t) (ps t)).1 =
    ((pairToggleWiring b1 b2).act (Kernel.driven (pairToggleWiring b1 b2) ps t) (ps t)).1
  rw [pairToggleWiring_driven a1 a2 ps t, pairToggleWiring_driven b1 b2 ps t]
  dsimp only [pairToggleWiring]
  cases decide (t % 2 = 1)
  · exact h1 ps t
  · exact h2 ps t

private theorem compNaiveWiring_covers {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true)
    (horizon : ℕ) (hHor : 3 ≤ horizon) :
    NaiveWiringCoversDistinct (twoPhaseSwitchClass quiet hit) horizon
      (compNaiveWiring two isHit) := by
  let alt0 : Kernel.Agent iface := constActionAgent two false
  have hAltMem : MemoryWithin alt0 2 :=
    ⟨⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩⟩
  refine ⟨(), trivial,
    fun f g hEq => pairToggleWiring_response_congr (hEq false (List.Mem.head _))
      (hEq true (List.Mem.tail _ (List.Mem.head _))),
    false, List.Mem.head _, true, List.Mem.tail _ (List.Mem.head _),
    Bool.noConfusion,
    ⟨true, 3, hHor, Or.inr (compConstituents_action3_ne two quiet hit isHit quietFalse hitTrue)⟩,
    ?_, ?_⟩
  · refine ⟨alt0, hAltMem, true, 0, Nat.zero_le horizon, Or.inr ?_⟩
    intro hEq
    have hSubF :
        substConstituent (constituents := compConstituents two isHit) [false, true] false alt0
          false (List.Mem.head _) = alt0 :=
      substConstituent_self (constituents := compConstituents two isHit) [false, true] false alt0
        (List.Mem.head _)
    have hSubT :
        substConstituent (constituents := compConstituents two isHit) [false, true] false alt0
          true (List.Mem.tail _ (List.Mem.head _)) = (compConstituents two isHit).agent true :=
      substConstituent_ne (constituents := compConstituents two isHit) [false, true]
        Bool.noConfusion alt0 (List.Mem.tail _ (List.Mem.head _))
    change Kernel.actionAt (twoPhaseSwitchWorld quiet hit true)
        (pairToggleWiring ((compConstituents two isHit).agent false)
          ((compConstituents two isHit).agent true))
        (0, false) 0 =
      Kernel.actionAt (twoPhaseSwitchWorld quiet hit true)
        (pairToggleWiring
          (substConstituent (constituents := compConstituents two isHit) [false, true] false alt0
            false (List.Mem.head _))
          (substConstituent (constituents := compConstituents two isHit) [false, true] false alt0
            true (List.Mem.tail _ (List.Mem.head _))))
        (0, false) 0 at hEq
    rw [hSubF, hSubT] at hEq
    have hVal := congrArg Fin.val hEq
    simp [pairToggleWiring, compConstituents, alt0, Kernel.actionAt, Kernel.memoryAt,
      Kernel.perceptAt, Kernel.stateAt, Kernel.loop, constActionAgent, quietOneHitZeroAgent,
      bitAct] at hVal
  · refine ⟨alt0, hAltMem, true, 1, by omega, Or.inr ?_⟩
    intro hEq
    have hSubF :
        substConstituent (constituents := compConstituents two isHit) [false, true] true alt0
          false (List.Mem.head _) = (compConstituents two isHit).agent false :=
      substConstituent_ne (constituents := compConstituents two isHit) [false, true]
        Bool.noConfusion alt0 (List.Mem.head _)
    have hSubT :
        substConstituent (constituents := compConstituents two isHit) [false, true] true alt0
          true (List.Mem.tail _ (List.Mem.head _)) = alt0 :=
      substConstituent_self (constituents := compConstituents two isHit) [false, true] true alt0
        (List.Mem.tail _ (List.Mem.head _))
    change Kernel.actionAt (twoPhaseSwitchWorld quiet hit true)
        (pairToggleWiring ((compConstituents two isHit).agent false)
          ((compConstituents two isHit).agent true))
        (0, false) 1 =
      Kernel.actionAt (twoPhaseSwitchWorld quiet hit true)
        (pairToggleWiring
          (substConstituent (constituents := compConstituents two isHit) [false, true] true alt0
            false (List.Mem.head _))
          (substConstituent (constituents := compConstituents two isHit) [false, true] true alt0
            true (List.Mem.tail _ (List.Mem.head _))))
        (0, false) 1 at hEq
    rw [hSubF, hSubT] at hEq
    have hVal := congrArg Fin.val hEq
    simp [pairToggleWiring, compConstituents, alt0, Kernel.actionAt, Kernel.memoryAt,
      Kernel.perceptAt, Kernel.stateAt, Kernel.loop, Kernel.interact, twoPhaseSwitchWorld,
      constActionAgent, quietOneHitZeroAgent, bitAct, quietFalse] at hVal

private theorem compNaiveWiring_experienceFree {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (isHit : Percept iface → Bool)
    (p : (compNaiveWiring two isHit).Params) :
    IsExperienceFree ((compNaiveWiring two isHit).wired p) :=
  pairToggleWiring_experienceFree (compConstituents_experienceFree two isHit false)
    (compConstituents_experienceFree two isHit true)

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
      DeterministicFails (twoPhaseHitTask quiet hit) (naiveWiring.wired p))
    (hRouter : scope = .compositional → ∀ r, IsConstituentUncoupledRouter constituents r →
      DeterministicFails (twoPhaseHitTask quiet hit) r) :
    DeterministicFails (twoPhaseHitTask quiet hit) rival := by
  rcases hRiv with hFree | hReact | ⟨hFalse, _⟩ | hExt |
      ⟨p, hAdm, rfl⟩ | ⟨hScope, c, rfl⟩ | ⟨hScope, p, hAdm, rfl⟩ | ⟨hScope, hR⟩
  · exact twoPhaseHitTask_freezes_fails quiet hit rival
      (hFree.freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
  · exact twoPhaseHitTask_reactive_fails quiet hit rival hReact
  · exact Bool.noConfusion hFalse
  · obtain ⟨w, hw, hFroz⟩ := hExt.freezesWithRecentWindowOnClass (twoPhaseSwitchClass quiet hit)
    exact twoPhaseHitTask_freezesWindow0_fails quiet hit rival (Nat.eq_zero_of_le_zero hw ▸ hFroz)
  · exact hPub p hAdm
  · exact hConst hScope c
  · exact hNaive hScope p hAdm
  · exact hRouter hScope rival hR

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
  let constituents : UncomposedConstituents iface := compConstituents two isHit
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents :=
    compNaiveWiring two isHit
  let candidate : SeededAgent Unit iface :=
    { agent := fun _ => twoBitSwitchLearner two isHit }
  refine ⟨publicSolvers, constituents, naiveWiring, candidate, false, true,
    { cutoffPos := by decide
      beforeHorizon := by change 2 < 6; decide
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
      beatsStopsLearning := fun rival _ t ht w hw postPolicy =>
        twoPhaseHitTask_freezesWindow0_fails quiet hit
          (freezeWindowAt t w rival postPolicy)
          (Nat.eq_zero_of_le_zero hw ▸
            (freezeWindowAt_freezesWithRecentWindowOnClass
              (twoPhaseSwitchClass quiet hit) t w rival postPolicy).mono_time ht)
      beatsPublicSolver := fun _ _ =>
        twoPhaseHitTask_freezes_fails quiet hit solver0
          (hSolverFree.freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
      constituentsDistinct := fun _ =>
        compConstituents_distinct two quiet hit isHit quietFalse hitTrue 6 (by decide)
      naiveWiringCovers := fun _ =>
        compNaiveWiring_covers two quiet hit isHit quietFalse hitTrue 6 (by decide)
      constituentsFail := fun _ c =>
        ⟨false, compConstituents_fail_false two quiet hit isHit quietFalse c⟩
      naiveWiringFails := fun _ p _ =>
        twoPhaseHitTask_freezes_fails quiet hit (naiveWiring.wired p)
          ((compNaiveWiring_experienceFree two isHit p).freezesOnClass
            (twoPhaseSwitchClass quiet hit) 2)
      beatsUncoupledRouter := fun _ rival hRouter =>
        twoPhaseHitTask_freezes_fails quiet hit rival
          ((hRouter.experienceFree (compConstituents_memInvariant two isHit)).freezesOnClass
            (twoPhaseSwitchClass quiet hit) 2)
      nonDecomposable := fun _ ⟨cover, hCover⟩ =>
        compConstituents_fail_false two quiet hit isHit quietFalse (cover false) (hCover false)
      nonFactorized := fun _ ⟨split⟩ => by
        have hFree : IsExperienceFree split.parallelProduct :=
          split.parallelProduct_experienceFree fun j =>
            compConstituents_experienceFree two isHit (split.member j)
        obtain ⟨idx, hFail⟩ := twoPhaseHitTask_freezes_fails quiet hit split.parallelProduct
          (hFree.freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
        exact hFail (split.parallelProduct_meets idx) },
    compConstituents_traces_ne two quiet hit isHit quietFalse hitTrue⟩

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
  dsimp only [ExpectedRegretSpec.upTo, ExpectedRegretSpec.withDist, twoPhaseRegretSpec,
    traceOf] at hF hT
  have hSumGe : ∀ s ∈ rivalDist.support,
      (1 : ℚ) ≤
        (if (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false) (rival.agent s)
            (0, false) 5).2 then (0 : ℚ) else 1) +
        (if (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true) (rival.agent s)
            (0, false) 5).2 then (0 : ℚ) else 1) := by
    intro s hs
    obtain ⟨idx, hIdxFail⟩ := hFail s hs
    cases idx
    · have hFalse : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false) (rival.agent s)
          (0, false) 5).2 = false := by
        cases hV : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false) (rival.agent s)
          (0, false) 5).2
        · rfl
        · exact False.elim (hIdxFail hV)
      rw [hFalse]
      cases (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true)
          (rival.agent s) (0, false) 5).2 <;>
        [exact le_add_of_nonneg_right zero_le_one; exact le_add_of_nonneg_right le_rfl]
    · have hFalse : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true) (rival.agent s)
          (0, false) 5).2 = false := by
        cases hV : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true) (rival.agent s)
          (0, false) 5).2
        · rfl
        · exact False.elim (hIdxFail hV)
      rw [hFalse]
      cases (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false)
          (rival.agent s) (0, false) 5).2 <;>
        [exact le_add_of_nonneg_left zero_le_one; exact le_add_of_nonneg_left le_rfl]
  have hOneLe : (1 : ℚ) ≤ 0 := by
    have h1 : (1 : ℚ) = rivalDist.expect (fun _ => 1) := (rivalDist.expect_const 1).symm
    have h2 := rivalDist.expect_mono hSumGe
    have h3 := rivalDist.expect_add
      (fun s => if (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false) (rival.agent s)
        (0, false) 5).2 then (0 : ℚ) else 1)
      (fun s => if (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true) (rival.agent s)
        (0, false) 5).2 then (0 : ℚ) else 1)
    have h4 : rivalDist.expect (fun s =>
          if (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false) (rival.agent s)
            (0, false) 5).2 then (0 : ℚ) else 1) +
        rivalDist.expect (fun s =>
          if (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true) (rival.agent s)
            (0, false) 5).2 then (0 : ℚ) else 1) ≤ 0 + 0 :=
      add_le_add hF hT
    rw [h3] at h2
    rw [add_zero] at h4
    exact le_trans (h1.le.trans h2) h4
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
    { cutoffPos := hRes.cutoffPos
      beforeHorizon := hRes.beforeHorizon
      candidateMeets := deterministic_implies_highProb (twoPhaseHitTask quiet hit)
        unitSeedDist ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2 candidate hRes.candidateMeets
      candidateWithin := hRes.candidateWithin
      beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
        twoPhase_highProb_not_meets_of_detFail quiet hit rivalDist ((1 : ℚ) / 4)
          quarter_bounds.1 quarter_bounds.2.1 rival fun seed hs =>
            twoPhase_activeRival_detFail quiet hit (hMix seed hs) hRes.beatsPublicSolver
              (fun h => Frame2Scope.noConfusion h) (fun h => Frame2Scope.noConfusion h)
              (fun h => Frame2Scope.noConfusion h)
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
  have hSolverFree : IsExperienceFree solver0 := ⟨id, fun _ _ => rfl⟩
  let publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => solver0
      within := fun _ _ => hSolverMem }
  let constituents : UncomposedConstituents iface := compConstituents two isHit
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents :=
    compNaiveWiring two isHit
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
    { cutoffPos := by decide
      beforeHorizon := by change 2 < 6; decide
      candidateMeets := deterministic_implies_highProb (twoPhaseHitTask quiet hit)
        unitSeedDist ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2 candidate hDetMeets
      candidateWithin := fun _ => twoBitSwitchLearner_memory two isHit
      beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
        twoPhase_highProb_not_meets_of_detFail quiet hit rivalDist ((1 : ℚ) / 4)
          quarter_bounds.1 quarter_bounds.2.1 rival fun seed hs =>
            twoPhase_activeRival_detFail quiet hit (hMix seed hs)
              (fun _ _ => twoPhaseHitTask_freezes_fails quiet hit solver0
                (hSolverFree.freezesOnClass (twoPhaseSwitchClass quiet hit) 2))
              (fun _ c => ⟨false, compConstituents_fail_false two quiet hit isHit quietFalse c⟩)
              (fun _ p _ => twoPhaseHitTask_freezes_fails quiet hit (naiveWiring.wired p)
                ((compNaiveWiring_experienceFree two isHit p).freezesOnClass
                  (twoPhaseSwitchClass quiet hit) 2))
              (fun _ r hProd => twoPhaseHitTask_freezes_fails quiet hit r
                ((hProd.experienceFree (compConstituents_memInvariant two isHit)).freezesOnClass
                  (twoPhaseSwitchClass quiet hit) 2))
      constituentsDistinct := fun _ =>
        compConstituents_distinct two quiet hit isHit quietFalse hitTrue 6 (by decide)
      naiveWiringCovers := fun _ =>
        compNaiveWiring_covers two quiet hit isHit quietFalse hitTrue 6 (by decide)
      nonDecomposable := fun _ hDecomp => by
        obtain ⟨_, rivalDist, cover, hMix, hFailProb⟩ := hDecomp false
        have hOneLe : (1 : ℚ) ≤ (1 : ℚ) / 4 := by
          calc (1 : ℚ) = rivalDist.failProb (fun _ => True) := rivalDist.failProb_univ.symm
            _ ≤ rivalDist.failProb (fun s =>
                  ¬ spec.Goal false
                    (traceOf (twoPhaseSwitchWorld quiet hit false) (cover.agent s) (0, false))) :=
                by
                  refine rivalDist.failProb_mono fun s hs _ => ?_
                  obtain ⟨c, hEq⟩ := hMix s hs
                  rw [hEq]
                  exact compConstituents_fail_false two quiet hit isHit quietFalse c
            _ ≤ (1 : ℚ) / 4 := hFailProb
        exact not_lt_of_ge hOneLe quarter_bounds.2.2
      nonFactorized := fun _ _ rivalDist ⟨split⟩ => by
        have hFree :=
          split.parallelProduct_experienceFree (compConstituents_experienceFree two isHit)
        exact twoPhase_highProb_not_meets_of_detFail quiet hit rivalDist ((1 : ℚ) / 4)
          quarter_bounds.1 quarter_bounds.2.1 split.parallelProduct
          (fun seed hs => twoPhaseHitTask_freezes_fails quiet hit (split.parallelProduct.agent seed)
            ((hFree seed hs).freezesOnClass (twoPhaseSwitchClass quiet hit) 2))
          split.parallelProduct_meets },
    compConstituents_traces_ne two quiet hit isHit quietFalse hitTrue⟩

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
    { cutoffPos := hRes.cutoffPos
      beforeHorizon := hRes.beforeHorizon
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
            (fun h => Frame2Scope.noConfusion h)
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
  have hSolverFree : IsExperienceFree solver0 := ⟨id, fun _ _ => rfl⟩
  let publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => solver0
      within := fun _ _ => hSolverMem }
  let constituents : UncomposedConstituents iface := compConstituents two isHit
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents :=
    compNaiveWiring two isHit
  let candidate : SeededAgent Unit iface :=
    { agent := fun _ => twoBitSwitchLearner two isHit }
  let spec : ExpectedRegretSpec Unit iface (twoPhaseSwitchClass quiet hit) :=
    twoPhaseRegretSpec quiet hit unitSeedDist (fun _ => 0)
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate, false, true,
    { cutoffPos := by decide
      beforeHorizon := by decide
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
            (fun _ _ => twoPhaseHitTask_freezes_fails quiet hit solver0
              (hSolverFree.freezesOnClass (twoPhaseSwitchClass quiet hit) 2))
            (fun _ c => ⟨false, compConstituents_fail_false two quiet hit isHit quietFalse c⟩)
            (fun _ p _ => twoPhaseHitTask_freezes_fails quiet hit (naiveWiring.wired p)
              ((compNaiveWiring_experienceFree two isHit p).freezesOnClass
                (twoPhaseSwitchClass quiet hit) 2))
            (fun _ r hProd => twoPhaseHitTask_freezes_fails quiet hit r
              ((hProd.experienceFree (compConstituents_memInvariant two isHit)).freezesOnClass
                (twoPhaseSwitchClass quiet hit) 2))
      constituentsDistinct := fun _ =>
        compConstituents_distinct two quiet hit isHit quietFalse hitTrue 6 (by decide)
      naiveWiringCovers := fun _ =>
        compNaiveWiring_covers two quiet hit isHit quietFalse hitTrue 6 (by decide)
      nonDecomposable := fun _ hDecomp => by
        obtain ⟨_, rivalDist, cover, hMix, hLe⟩ := hDecomp false
        have hBound := hLe 6 le_rfl
        have hOneLe : (1 : ℚ) ≤ 0 := by
          calc (1 : ℚ) = rivalDist.expect (fun _ => 1) := (rivalDist.expect_const 1).symm
            _ ≤ rivalDist.expect (fun s => (spec.upTo 6).regret false 6
                  (traceOf (twoPhaseSwitchWorld quiet hit false) (cover.agent s) (0, false))) := by
                refine rivalDist.expect_mono fun s hs => ?_
                obtain ⟨c, hEq⟩ := hMix s hs
                have hFail := compConstituents_fail_false two quiet hit isHit quietFalse c
                have hFalse : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false)
                    (cover.agent s) (0, false) 5).2 = false := by
                  rw [hEq]
                  cases hVal : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false)
                      ((compConstituents two isHit).agent c) (0, false) 5).2
                  · rfl
                  · exact False.elim (hFail hVal)
                simp [spec, twoPhaseRegretSpec, ExpectedRegretSpec.upTo, traceOf, hFalse]
            _ ≤ 0 := by simpa [spec, twoPhaseRegretSpec, ExpectedRegretSpec.upTo] using hBound
        exact not_lt_of_ge hOneLe zero_lt_one
      nonFactorized := fun _ _ rivalDist ⟨split⟩ => by
        have hFree :=
          split.parallelProduct_experienceFree (compConstituents_experienceFree two isHit)
        exact twoPhase_expectedRegret_not_meets_zero_of_detFail quiet hit rivalDist
          split.parallelProduct
          (fun seed hs => twoPhaseHitTask_freezes_fails quiet hit (split.parallelProduct.agent seed)
            ((hFree seed hs).freezesOnClass (twoPhaseSwitchClass quiet hit) 2))
          split.parallelProduct_meets },
    compConstituents_traces_ne two quiet hit isHit quietFalse hitTrue⟩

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
  dsimp only [ExpectedRegretSpec.upTo, ExpectedRegretSpec.withDist]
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
    simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
      twoPhaseSwitchWorld, halfFail, constActionAgent, bitAct]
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
    simp [Kernel.stateAt, Kernel.loop, Kernel.interact, twoPhaseSwitchWorld, halfFail,
      constActionAgent, bitAct]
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

private theorem unionMix_frozen1_sum_ge_two {iface : Interface} (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) (rival : Kernel.Agent iface)
    (frozen : FreezesWithRecentWindowOnClass (unionMixClass quiet hit cues) rival 1 0) :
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
      (later := 2) rfl fun k hle hwin => by
        have hk2 : k = 2 := by omega
        subst hk2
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
      spec.minHorizon ≤ 4 ∧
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
        (∀ s ∈ rivalDist.support, FreezesWithRecentWindowOnClass family (rival.agent s) 1 0) →
        ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival) ∧
      ∀ (Within : Kernel.Agent iface → Prop) (scope : Frame2Scope)
        (publicSolvers : PublicSolverClass iface Within)
        (constituents : UncomposedConstituents iface)
        (naiveWiring : SoundNaiveWiring iface Within constituents),
        ¬ StochasticExpectedRegretResult scope family spec Within 1 4 0 true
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
      (∀ s ∈ rivalDist.support, FreezesWithRecentWindowOnClass family (rival.agent s) 1 0) →
      ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival := by
    intro RivalSeed rivalDist rival hFroz hMet
    rw [meetsExpectedRegret_upTo_iff] at hMet
    have h0 := hMet (Sum.inl ⟨0, by decide⟩) 4 le_rfl le_rfl
    have h1 := hMet (Sum.inl ⟨1, by decide⟩) 4 le_rfl le_rfl
    have h2 := hMet (Sum.inl ⟨2, by decide⟩) 4 le_rfl le_rfl
    dsimp only [ExpectedRegretSpec.upTo, ExpectedRegretSpec.withDist, spec, traceOf] at h0 h1 h2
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
        unionMix_frozen1_sum_ge_two quiet hit cues (rival.agent s) (hFroz s hs)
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
    dsimp only [ExpectedRegretSpec.upTo, ExpectedRegretSpec.withDist, spec, traceOf] at h0 h1 h2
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
  refine ⟨family, spec, coinFlip, le_rfl, hMeets,
    fun _ d r hFree =>
      hFrozFail _ d r fun s hs => (hFree s hs).freezesWithRecentWindowOnClass family 1 0,
    fun _ d r hReact =>
      hFrozFail _ d r fun s hs => (hReact s hs).freezesWithRecentWindowOnClass family 1 0,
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
      1 < spec.horizon ∧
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
        (∀ s ∈ rivalDist.support, FreezesWithRecentWindowOnClass family (rival.agent s) 1 0) →
        ¬ MeetsHighProb (spec.withDist rivalDist) rival) ∧
      ∀ (Within : Kernel.Agent iface → Prop) (scope : Frame2Scope)
        (publicSolvers : PublicSolverClass iface Within)
        (constituents : UncomposedConstituents iface)
        (naiveWiring : SoundNaiveWiring iface Within constituents),
        ¬ StochasticHighProbResult scope family spec Within 1 0 true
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
      (∀ s ∈ rivalDist.support, FreezesWithRecentWindowOnClass family (rival.agent s) 1 0) →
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
      exact unionMix_frozen1_sum_ge_two quiet hit cues (rival.agent s) (hFroz s hs)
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
  refine ⟨family, spec, coinFlip, (by decide : 1 < 4), hMeets,
    fun _ d r hFree =>
      hFrozFail _ d r fun s hs => (hFree s hs).freezesWithRecentWindowOnClass family 1 0,
    fun _ d r hReact =>
      hFrozFail _ d r fun s hs => (hReact s hs).freezesWithRecentWindowOnClass family 1 0,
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
      AdmissibleAct := fun _ _ _ _ => True
      ActChan := fun _ => Bool
      actProj := jointChanActProj
      combine := jointChanCombine four
      StateChan := fun _ _ => Bool
      stateProj := jointChanStateProj
      stepChan := fun j idx _ a => decide (a = if j.val = 0 then idx.1 else idx.2)
      constituentAdmissible := fun _ _ _ _ _ _ => trivial
      jointRealizable := fun seed _ i t _ _ _ _ =>
        ⟨jointChanCombine four (fun j => jointChanActProj j
            (Kernel.actionAt (family.world i)
              ((jointChanConstituents four).agent (j, if j.val = 0 then seed.1 else seed.2))
              (family.start i) t)),
          trivial, fun j => jointChan_actProj_combine four j _⟩
      combineAdmissible := fun _ _ _ _ _ _ _ => trivial
      actProj_combine := fun _ _ _ _ _ acts _ j => jointChan_actProj_combine four j acts
      nonInterfering := fun j idx _ _ _ _ a _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun j _ _ _ _ _ m₁ m₂ _ _ _ _ _ _ => by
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
      AdmissibleAct := fun _ _ _ _ => True
      ActChan := fun _ => Bool
      actProj := jointChanActProj
      combine := jointChanCombine four
      StateChan := fun _ _ => Bool
      stateProj := jointChanStateProj
      stepChan := fun j idx _ a => decide (a = if j.val = 0 then idx.1 else idx.2)
      constituentAdmissible := fun _ _ _ _ _ _ => trivial
      jointRealizable := fun seed _ i t _ _ _ _ =>
        ⟨jointChanCombine four (fun j => jointChanActProj j
            (Kernel.actionAt (family.world i)
              ((jointChanConstituents four).agent (j, if j.val = 0 then seed.1 else seed.2))
              (family.start i) t)),
          trivial, fun j => jointChan_actProj_combine four j _⟩
      combineAdmissible := fun _ _ _ _ _ _ _ => trivial
      actProj_combine := fun _ _ _ _ _ acts _ j => jointChan_actProj_combine four j acts
      nonInterfering := fun j idx _ _ _ _ a _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun j _ _ _ _ _ m₁ m₂ _ _ _ _ _ _ => by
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
    ∃ (publicSolvers : ∀ _ : ℚ, PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : ∀ _ : ℚ, SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents)
      (candidate : ∀ _ : ℚ, SeededAgent Bool iface),
      PacHighProbResult .monolithicTrackB (twoPhaseSwitchClass quiet hit) (fun _ => 6)
        (fun _ => (twoPhaseHitTask quiet hit).Goal)
        (fun _ => (twoPhaseHitTask quiet hit).withinHorizon)
        (fun _ => (twoPhaseHitTask quiet hit).sameWorld) ((1 : ℚ) / 4) (fun _ => Bool)
        (fun δ hPos hLe => skewedBoolDist δ hPos (lt_of_le_of_lt hLe quarter_bounds.2.2))
        (fun _ a => MemoryWithin a 2) (fun _ => 2) (fun _ => 0) false
        publicSolvers constituents naiveWiring candidate ∧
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
  refine ⟨fun _ => publicSolvers, constituents, fun _ => naiveWiring, fun _ => cand,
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
                    (fun h => Frame2Scope.noConfusion h)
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
  exact ⟨_, publicSolvers ((1 : ℚ) / 4), constituents, naiveWiring ((1 : ℚ) / 4),
    candidate ((1 : ℚ) / 4), hRes, hPos, le_of_eq hEq⟩

theorem parallelChannelFactorization_immune_to_poisonAction {iface : Interface}
    (five : 5 ≤ iface.actions.word.toNat) (quiet : Percept iface) :
    ∃ (task : Task iface) (constituents : UncomposedConstituents iface)
      (split : ParallelChannelFactorization task constituents),
      2 ≤ task.horizon ∧
      (∀ c, DeterministicFails task (constituents.agent c)) ∧
      MeetsSingle task split.parallelProduct ∧
      ¬ NonFactorizedOver task constituents ∧
      ∀ (Within : Kernel.Agent iface → Prop) (cutoff freezeWindow : ℕ)
        (requirePerceiving : Bool) (publicSolvers : PublicSolverClass iface Within)
        (naiveWiring : SoundNaiveWiring iface Within constituents)
        (candidate : SeededAgent Unit iface),
        ¬ Result .compositional task Within cutoff freezeWindow requirePerceiving
          publicSolvers constituents naiveWiring candidate := by
  let world0 : Kernel.World iface :=
    { State := Bool × Bool
      step s a :=
        if a.val = 4 then (s.2, s.1)
        else (s.1 || decide (a.val / 2 = 1), s.2 || decide (a.val % 2 = 1))
      percept _ := quiet }
  let task : Task iface :=
    { family := ⟨Unit, fun _ => world0, fun _ => (false, false)⟩
      horizon := 2
      Goal _ tr := (tr 1).1 = (true, true)
      withinHorizon _ tr₁ tr₂ hEq h := by rw [← hEq 1 (by decide)]; exact h
      sameWorld first second _ _ _ h := by cases first; cases second; exact h }
  let mkConst : (n : ℕ) → n < 4 → Kernel.Agent iface := fun n hn =>
    { Memory := Unit
      initial := ()
      act _ _ := (⟨n, by omega⟩, ()) }
  let constituents : UncomposedConstituents iface :=
    { ConstituentId := Fin 2
      agent j := if j.val = 0 then mkConst 2 (by decide) else mkConst 1 (by decide) }
  let combine : (Fin 2 → Bool) → Kernel.Act iface := fun acts =>
    ⟨(if acts 0 then 2 else 0) + (if acts 1 then 1 else 0), by
      cases acts 0 <;> cases acts 1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
  have hCombLt4 : ∀ acts : Fin 2 → Bool, (combine acts).val < 4 := fun acts => by
    dsimp only [combine]
    cases acts 0 <;> cases acts 1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> decide
  have hProjComb : ∀ (j : Fin 2) (acts : Fin 2 → Bool),
      jointChanActProj j (combine acts) = acts j := fun j acts => by
    rcases j with ⟨jv, hj⟩
    match jv, hj with
    | 0, _ => exact rawBits_div2 (acts 0) (acts 1)
    | 1, _ => exact rawBits_mod2 (acts 0) (acts 1)
  let split : ParallelChannelFactorization task constituents :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := id
      AdmissibleAct := fun _ _ _ a => a.val < 4
      ActChan := fun _ => Bool
      actProj := jointChanActProj
      combine := combine
      StateChan := fun _ _ => Bool
      stateProj := fun j _ s => if j.val = 0 then s.1 else s.2
      stepChan := fun _ _ s a => s || a
      constituentAdmissible := fun j _ _ _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => simp [constituents, mkConst, Kernel.actionAt]
        | 1, _ => simp [constituents, mkConst, Kernel.actionAt]
      jointRealizable := fun i t _ _ _ _ =>
        let acts : Fin 2 → Bool := fun j => jointChanActProj j
          (Kernel.actionAt (task.family.world i) (constituents.agent (id j))
            (task.family.start i) t)
        ⟨combine acts, hCombLt4 acts, fun j => hProjComb j acts⟩
      combineAdmissible := fun _ _ _ _ _ acts _ => hCombLt4 acts
      actProj_combine := fun _ _ _ _ _ acts _ j => hProjComb j acts
      nonInterfering := fun j _ _ _ _ _ a hLt4 => by
        have hNe4 : a.val ≠ 4 := by omega
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => simp [task, world0, hNe4, jointChanActProj]
        | 1, _ => simp [task, world0, hNe4, jointChanActProj]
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
        · simp [task, world0, constituents, mkConst, traceOf, Kernel.stateAt, Kernel.loop,
            Kernel.interact]
        · simp [task, world0, constituents, mkConst, traceOf, Kernel.stateAt, Kernel.loop,
            Kernel.interact] }
  refine ⟨task, constituents, split, le_rfl, ?_, split.parallelProduct_meets,
    fun hNon => hNon ⟨split⟩,
    fun _ _ _ _ _ _ _ res => res.refuses_factorizedProductGoal rfl split⟩
  intro ⟨cv, hc⟩
  match cv, hc with
  | 0, _ =>
    refine ⟨(), ?_⟩
    simp [task, world0, constituents, mkConst, traceOf, Kernel.stateAt, Kernel.loop,
      Kernel.interact]
  | 1, _ =>
    refine ⟨(), ?_⟩
    simp [task, world0, constituents, mkConst, traceOf, Kernel.stateAt, Kernel.loop,
      Kernel.interact]

theorem tightWithin_zeroPostCutoff_refuted_by_freezeAt {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet cueF cueT : Percept iface)
    (isCueT : Percept iface → Bool)
    (hQuiet : isCueT quiet = false) (hCueF : isCueT cueF = false) (hCueT : isCueT cueT = true) :
    ∃ (task : Task iface) (learner : Kernel.Agent iface),
      2 < task.horizon ∧
      MemoryWithin learner 1 ∧
      DeterministicMeets task ⟨fun _ : Unit => learner⟩ ∧
      (∀ rival, IsExperienceFree rival → DeterministicFails task rival) ∧
      (∀ rival, IsReactive rival → DeterministicFails task rival) ∧
      (∀ rival, MemoryWithin rival 1 →
        FreezesWithRecentWindowOnClass task.family rival 2 0 →
        DeterministicFails task rival) ∧
      MeetsSingle task (freezeAt 2 learner) ∧
      ∀ (scope : Frame2Scope) (requirePerceiving : Bool)
        (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 1))
        (constituents : UncomposedConstituents iface)
        (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 1) constituents),
        ¬ Result scope task (fun a => MemoryWithin a 1) 2 0 requirePerceiving
          publicSolvers constituents naiveWiring ⟨fun _ : Unit => learner⟩ := by
  let world : Bool → Kernel.World iface := fun secret =>
    { State := ℕ
      step t _ := t + 1
      percept t := if t = 0 then (if secret then cueT else cueF) else quiet }
  have hWorldIdxEq : ∀ {a b : Bool}, world a = world b → a = b := by
    intro a b hw
    have hP := congrFun (eq_of_heq (Kernel.World.mk.inj hw).2.2) 0
    have hEval := congrArg isCueT hP
    cases a <;> cases b <;> simp [hCueF, hCueT] at hEval ⊢
  let task : Task iface :=
    { family := ⟨Bool, world, fun _ => 0⟩
      horizon := 3
      Goal secret tr := (tr 2).2 = bitAct two secret
      withinHorizon _ tr₁ tr₂ hEq h := by rw [← hEq 2 (by decide)]; exact h
      sameWorld first second hw _ _ h := by
        have hEq := hWorldIdxEq hw
        subst hEq
        exact h }
  let learner : Kernel.Agent iface :=
    { Memory := Bool
      initial := false
      act m p := (bitAct two m, m || isCueT p) }
  have hLearnerMem : MemoryWithin learner 1 := by
    refine ⟨⟨fun b => ⟨if b then 1 else 0, by cases b <;> decide⟩, ?_⟩⟩
    intro b₁ b₂ hEq
    have hVal := congrArg Fin.val hEq
    cases b₁ <;> cases b₂ <;> first | rfl | simp at hVal
  have hBitNe : bitAct two false ≠ bitAct two true := by
    intro hEq
    have hVal := congrArg Fin.val hEq
    simp [bitAct] at hVal
  have hWorldState : ∀ (secret : Bool) (ag : Kernel.Agent iface) (t : ℕ),
      Kernel.stateAt (world secret) ag 0 t = t := by
    intro secret ag t
    induction t with
    | zero => rfl
    | succ t ih =>
      change Kernel.stateAt (world secret) ag 0 t + 1 = t + 1
      rw [ih]
  have hLearnerMeets : MeetsSingle task learner := by
    intro secret
    cases secret <;>
      simp [task, world, learner, traceOf, Kernel.actionAt, Kernel.memoryAt,
        Kernel.stateAt, Kernel.loop, Kernel.interact, hCueF, hCueT, hQuiet]
  have hFreezeMeets : MeetsSingle task (freezeAt 2 learner) := by
    intro secret
    cases secret <;>
      simp [task, world, learner, freezeAt, traceOf, Kernel.actionAt, Kernel.memoryAt,
        Kernel.perceptAt, Kernel.stateAt, Kernel.loop, Kernel.interact, hCueF, hCueT, hQuiet]
  have hFrozen0Fail : ∀ rival,
      FreezesWithRecentWindowFrom rival rival.initial 0 →
      DeterministicFails task rival := by
    intro rival hFroz
    apply Classical.byContradiction
    intro hNoFail
    have hF : Kernel.actionAt (world false) rival 0 2 = bitAct two false :=
      Classical.byContradiction fun h => hNoFail ⟨false, h⟩
    have hT : Kernel.actionAt (world true) rival 0 2 = bitAct two true :=
      Classical.byContradiction fun h => hNoFail ⟨true, h⟩
    have hRespEq :
        Kernel.response (rival.resume rival.initial)
          (Kernel.perceptAt (world false) rival 0) 2 =
        Kernel.response (rival.resume rival.initial)
          (Kernel.perceptAt (world true) rival 0) 2 := by
      refine (freezesWithRecentWindowFrom_iff_recentAgree.mp hFroz) _ _ 2 fun k hle hwin => ?_
      have hk2 : k = 2 := by omega
      subst hk2
      unfold Kernel.perceptAt
      rw [hWorldState false rival 2, hWorldState true rival 2]
      rfl
    have hActEq : Kernel.actionAt (world false) rival 0 2 =
        Kernel.actionAt (world true) rival 0 2 := by
      rw [Kernel.actionAt_response, Kernel.actionAt_response]
      exact hRespEq
    rw [hF, hT] at hActEq
    exact hBitNe hActEq
  have hOneBitInternalFail : ∀ rival, MemoryWithin rival 1 →
      FreezesWithRecentWindowOnClass task.family rival 2 0 →
      DeterministicFails task rival := by
    intro rival hMem hFroz
    apply Classical.byContradiction
    intro hNoFail
    have hF : Kernel.actionAt (world false) rival 0 2 = bitAct two false :=
      Classical.byContradiction fun h => hNoFail ⟨false, h⟩
    have hT : Kernel.actionAt (world true) rival 0 2 = bitAct two true :=
      Classical.byContradiction fun h => hNoFail ⟨true, h⟩
    have hMemNe :
        Kernel.memoryAt (world false) rival 0 2 ≠ Kernel.memoryAt (world true) rival 0 2 := by
      intro hEq
      have hActEq : Kernel.actionAt (world false) rival 0 2 =
          Kernel.actionAt (world true) rival 0 2 := by
        unfold Kernel.actionAt Kernel.perceptAt
        rw [hEq, hWorldState false rival 2, hWorldState true rival 2]
        rfl
      rw [hF, hT] at hActEq
      exact hBitNe hActEq
    rcases hMem with ⟨⟨enc, hInj⟩⟩
    have hInitIs : rival.initial = Kernel.memoryAt (world false) rival 0 2 ∨
        rival.initial = Kernel.memoryAt (world true) rival 0 2 := by
      have hNeCode :
          enc (Kernel.memoryAt (world false) rival 0 2) ≠
            enc (Kernel.memoryAt (world true) rival 0 2) := fun h => hMemNe (hInj h)
      have h0 := (enc rival.initial).isLt
      have h1 := (enc (Kernel.memoryAt (world false) rival 0 2)).isLt
      have h2 := (enc (Kernel.memoryAt (world true) rival 0 2)).isLt
      by_cases hEqF : (enc rival.initial).val =
          (enc (Kernel.memoryAt (world false) rival 0 2)).val
      · exact Or.inl (hInj (Fin.ext hEqF))
      · have hEqT : (enc rival.initial).val =
            (enc (Kernel.memoryAt (world true) rival 0 2)).val := by
          have hNeVal : (enc (Kernel.memoryAt (world false) rival 0 2)).val ≠
              (enc (Kernel.memoryAt (world true) rival 0 2)).val := fun hv => hNeCode (Fin.ext hv)
          omega
        exact Or.inr (hInj (Fin.ext hEqT))
    have hFrozInit : FreezesWithRecentWindowFrom rival rival.initial 0 := by
      rcases hInitIs with hEqF | hEqT
      · rw [hEqF]
        exact hFroz false
      · rw [hEqT]
        exact hFroz true
    obtain ⟨idx, hIdxFail⟩ := hFrozen0Fail rival hFrozInit
    exact hNoFail ⟨idx, hIdxFail⟩
  refine ⟨task, learner, (by decide : 2 < 3), hLearnerMem, fun _ => hLearnerMeets,
    fun rival hFree =>
      hFrozen0Fail rival (hFree.freezesWithRecentWindowOnClass task.family 0 0 false),
    fun rival hReact =>
      hFrozen0Fail rival (hReact.freezesWithRecentWindowOnClass task.family 0 0 false),
    hOneBitInternalFail, hFreezeMeets,
    fun _ _ _ _ _ res => ?_⟩
  obtain ⟨idx, hFail⟩ := res.beatsFreezeAt learner hLearnerMem
  exact hFail (hFreezeMeets idx)

theorem parallelProduct_reactive_mix_refuted {iface : Interface}
    (four : 4 ≤ iface.actions.word.toNat) (quiet : Percept iface)
    (cues : Fin 3 → Percept iface) (readCue : Percept iface → Fin 3)
    (hRead : ∀ c, readCue (cues c) = c) :
    ∃ (family : WorldClass iface)
      (hpSpec : HighProbSpec Bool iface family)
      (erSpec : ExpectedRegretSpec Bool iface family)
      (constituents : UncomposedConstituents iface)
      (coinFlip : SeededAgent Bool iface),
      2 ≤ hpSpec.horizon ∧
      erSpec.minHorizon ≤ 2 ∧
      MeetsHighProb hpSpec coinFlip ∧
      MeetsExpectedRegret (erSpec.upTo 2) coinFlip ∧
      HighProbNonDecomposableOver hpSpec constituents ∧
      HighProbNonFactorizedOver hpSpec constituents ∧
      ExpectedRegretNonDecomposableOver (erSpec.upTo 2) constituents ∧
      ExpectedRegretNonFactorizedOver erSpec 2 constituents ∧
      (∀ (Within : Kernel.Agent iface → Prop) (cutoff freezeWindow : ℕ)
          (requirePerceiving : Bool) (publicSolvers : PublicSolverClass iface Within)
          (naiveWiring : SoundNaiveWiring iface Within constituents),
        ¬ StochasticHighProbResult .compositional family hpSpec Within cutoff freezeWindow
          requirePerceiving publicSolvers constituents naiveWiring coinFlip) ∧
      (∀ (Within : Kernel.Agent iface → Prop) (cutoff freezeWindow : ℕ)
          (requirePerceiving : Bool) (publicSolvers : PublicSolverClass iface Within)
          (naiveWiring : SoundNaiveWiring iface Within constituents),
        ¬ StochasticExpectedRegretResult .compositional family erSpec Within cutoff 2 freezeWindow
          requirePerceiving publicSolvers constituents naiveWiring coinFlip) := by
  let worldOf : Unit ⊕ Fin 3 → Kernel.World iface := fun idx =>
    { State := Bool × Bool
      step s a :=
        match idx with
        | Sum.inl () => (s.1 || decide (a.val / 2 = 1), s.2 || decide (a.val % 2 = 1))
        | Sum.inr c => (decide (a.val = c.val), decide (a.val = c.val))
      percept _ :=
        match idx with
        | Sum.inl () => quiet
        | Sum.inr c => cues c }
  have hWorldIdxEq : ∀ {a b : Unit ⊕ Fin 3}, worldOf a = worldOf b → a = b := by
    intro a b hw
    cases a with
    | inl u1 =>
      cases u1
      cases b with
      | inl u2 =>
        cases u2
        rfl
      | inr c =>
        have hStepFn := eq_of_heq (Kernel.World.mk.inj hw).2.1
        have hStep := congrFun (congrFun hStepFn (false, false)) ⟨3, by omega⟩
        have hNe3 : (3 : ℕ) ≠ c.val := by have := c.isLt; omega
        simp [hNe3] at hStep
    | inr c1 =>
      cases b with
      | inl u2 =>
        cases u2
        have hStepFn := eq_of_heq (Kernel.World.mk.inj hw).2.1
        have hStep := congrFun (congrFun hStepFn (false, false)) ⟨3, by omega⟩
        have hNe3 : (3 : ℕ) ≠ c1.val := by have := c1.isLt; omega
        simp [hNe3] at hStep
      | inr c2 =>
        have hPFn := eq_of_heq (Kernel.World.mk.inj hw).2.2
        have hP := congrFun hPFn (false, false)
        have hC : c1 = c2 := by
          have hR := congrArg readCue hP
          simpa [hRead c1, hRead c2] using hR
        subst hC
        rfl
  let family : WorldClass iface := ⟨Unit ⊕ Fin 3, worldOf, fun _ => (false, false)⟩
  let mkConst : (n : ℕ) → n < 4 → Kernel.Agent iface := fun n hn =>
    { Memory := Unit
      initial := ()
      act _ _ := (⟨n, by omega⟩, ()) }
  let constituents : UncomposedConstituents iface :=
    { ConstituentId := Fin 2
      agent j := if j.val = 0 then mkConst 2 (by decide) else mkConst 1 (by decide) }
  have hConstFree : ∀ c : constituents.ConstituentId, IsExperienceFree (constituents.agent c) := by
    intro ⟨cv, hc⟩
    match cv, hc with
    | 0, _ => exact ⟨id, fun _ _ => rfl⟩
    | 1, _ => exact ⟨id, fun _ _ => rfl⟩
  let parProd : Kernel.Agent iface :=
    parallelProductAgentK (fun j : Fin 2 => constituents.agent j)
      (fun _ => Bool) jointChanActProj (jointChanCombine four)
  let reactR : Kernel.Agent iface :=
    { Memory := Unit
      initial := ()
      act _ p := (⟨(readCue p).val, by have := (readCue p).isLt; omega⟩, ()) }
  let coinFlip : SeededAgent Bool iface := ⟨fun b => if b then reactR else parProd⟩
  let hpSpec : HighProbSpec Bool iface family :=
    { dist := uniformBoolDist
      horizon := 2
      failBound := (1 : ℚ) / 2
      failBoundPos := half_bounds.1
      failBoundLtOne := half_bounds.2
      Goal := fun _ tr => (tr 1).1 = (true, true)
      withinHorizon := fun _ tr₁ tr₂ hEq h => by rw [← hEq 1 (by decide)]; exact h
      sameWorld := fun first second hw _ tr h => by
        have hIdx := hWorldIdxEq hw
        subst hIdx
        exact h }
  let erSpec : ExpectedRegretSpec Bool iface family :=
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
      (traceOf (worldOf (Sum.inl ())) parProd (false, false) 1).1 = (true, true) := by
    simp [worldOf, parProd, parallelProductAgentK, constituents, mkConst, jointChanActProj,
      jointChanCombine, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact]
  have hReactWinsB : ∀ c : Fin 3,
      (traceOf (worldOf (Sum.inr c)) reactR (false, false) 1).1 = (true, true) := fun c => by
    simp [worldOf, reactR, hRead c, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact]
  have hMeetsHp : MeetsHighProb hpSpec coinFlip := by
    intro idx
    cases idx with
    | inl u =>
      cases u
      change uniformBoolDist.failProb (fun b =>
        ¬ (traceOf (worldOf (Sum.inl ())) (coinFlip.agent b) (false, false) 1).1 =
          (true, true)) ≤ (1 : ℚ) / 2
      rw [uniformBoolDist.failProb_eq_expect_indicator, uniformBoolDist_expect]
      simp only [coinFlip, Bool.false_eq_true, ↓reduceIte, hParWinsA]
      by_cases hR : (traceOf (worldOf (Sum.inl ())) reactR (false, false) 1).1 = (true, true)
      · simp [hR]
      · simp [hR]
    | inr c =>
      change uniformBoolDist.failProb (fun b =>
        ¬ (traceOf (worldOf (Sum.inr c)) (coinFlip.agent b) (false, false) 1).1 =
          (true, true)) ≤ (1 : ℚ) / 2
      rw [uniformBoolDist.failProb_eq_expect_indicator, uniformBoolDist_expect]
      simp only [coinFlip, Bool.false_eq_true, ↓reduceIte, hReactWinsB c]
      by_cases hP : (traceOf (worldOf (Sum.inr c)) parProd (false, false) 1).1 = (true, true)
      · simp [hP]
      · simp [hP]
  have hMeetsEr : MeetsExpectedRegret (erSpec.upTo 2) coinFlip := by
    rw [meetsExpectedRegret_upTo_iff]
    intro idx h _ _
    change uniformBoolDist.expect (fun b =>
      if (traceOf (worldOf idx) (coinFlip.agent b) (false, false) 1).1 = (true, true)
      then (0 : ℚ) else 1) ≤ (1 : ℚ) / 2
    rw [uniformBoolDist_expect]
    cases idx with
    | inl u =>
      cases u
      simp only [coinFlip, Bool.false_eq_true, ↓reduceIte, hParWinsA]
      by_cases hR : (traceOf (worldOf (Sum.inl ())) reactR (false, false) 1).1 = (true, true)
      · simp [hR]
      · simp [hR]
    | inr c =>
      simp only [coinFlip, Bool.false_eq_true, ↓reduceIte, hReactWinsB c]
      by_cases hP : (traceOf (worldOf (Sum.inr c)) parProd (false, false) 1).1 = (true, true)
      · simp [hP]
      · simp [hP]
  have hConstFailsA : ∀ c : constituents.ConstituentId,
      (traceOf (worldOf (Sum.inl ())) (constituents.agent c) (false, false) 1).1 ≠ (true, true) :=
    fun ⟨cv, hc⟩ => by
      match cv, hc with
      | 0, _ =>
        simp [worldOf, constituents, mkConst, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact]
      | 1, _ =>
        simp [worldOf, constituents, mkConst, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact]
  have hConstPerceptIndep : ∀ (c : constituents.ConstituentId) (m : (constituents.agent c).Memory)
      (p₁ p₂ : Percept iface),
      ((constituents.agent c).act m p₁).1 = ((constituents.agent c).act m p₂).1 := by
    intro ⟨cv, hc⟩
    match cv, hc with
    | 0, _ => intro _ _ _; rfl
    | 1, _ => intro _ _ _; rfl
  have hParPerceptIndep : ∀ {RivalSeed : Type} {rivalDist : SeedDist RivalSeed}
      {k : ℕ} {member : Fin k → SeededAgent RivalSeed iface}
      (hMix : ∀ j, IsConstituentMixture constituents rivalDist (member j))
      {ActChan : Fin k → Type} {actProj : (j : Fin k) → Kernel.Act iface → ActChan j}
      {combine : ((j : Fin k) → ActChan j) → Kernel.Act iface}
      (s : RivalSeed) (hs : s ∈ rivalDist.support) (p₁ p₂ : Percept iface),
      let prod := parallelProductAgentK (fun j => (member j).agent s) ActChan actProj combine
      (prod.act prod.initial p₁).1 = (prod.act prod.initial p₂).1 := by
    intro RivalSeed rivalDist k member hMix ActChan actProj combine s hs p₁ p₂
    change
      combine (fun j => actProj j (((member j).agent s).act ((member j).agent s).initial p₁).1) =
      combine (fun j => actProj j (((member j).agent s).act ((member j).agent s).initial p₂).1)
    congr 1
    funext j
    obtain ⟨c, hEq⟩ := hMix j s hs
    have hActEq :
        (((member j).agent s).act ((member j).agent s).initial p₁).1 =
        (((member j).agent s).act ((member j).agent s).initial p₂).1 := by
      rw [hEq]
      exact hConstPerceptIndep c _ p₁ p₂
    exact congrArg (actProj j) hActEq
  have hIndepSumGe2 : ∀ (ag : Kernel.Agent iface),
      (∀ p₁ p₂ : Percept iface, (ag.act ag.initial p₁).1 = (ag.act ag.initial p₂).1) →
      (2 : ℚ) ≤
        (if (traceOf (worldOf (Sum.inr ⟨0, by decide⟩)) ag (false, false) 1).1 = (true, true)
          then (0 : ℚ) else 1) +
        (if (traceOf (worldOf (Sum.inr ⟨1, by decide⟩)) ag (false, false) 1).1 = (true, true)
          then (0 : ℚ) else 1) +
        (if (traceOf (worldOf (Sum.inr ⟨2, by decide⟩)) ag (false, false) 1).1 = (true, true)
          then (0 : ℚ) else 1) := by
    intro ag hIndep
    let a0 : Kernel.Act iface := (ag.act ag.initial (cues ⟨0, by decide⟩)).1
    have hAt : ∀ c : Fin 3,
        (if (traceOf (worldOf (Sum.inr c)) ag (false, false) 1).1 = (true, true)
          then (0 : ℚ) else 1) =
        if decide (a0.val = c.val) then (0 : ℚ) else 1 := fun c => by
      have hSame : (ag.act ag.initial (cues c)).1 = a0 := hIndep (cues c) (cues ⟨0, by decide⟩)
      simp [worldOf, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact, hSame]
    rw [hAt ⟨0, by decide⟩, hAt ⟨1, by decide⟩, hAt ⟨2, by decide⟩]
    exact fin3_miss_sum_ge_two a0.val
  have hNonDecompHp : HighProbNonDecomposableOver hpSpec constituents := by
    intro hDecomp
    obtain ⟨_, rivalDist, cover, hMix, hLe⟩ := hDecomp (Sum.inl ())
    have hOneLe : (1 : ℚ) ≤ (1 : ℚ) / 2 := by
      calc (1 : ℚ) = rivalDist.failProb (fun _ => True) := rivalDist.failProb_univ.symm
        _ ≤ rivalDist.failProb (fun s =>
              ¬ (traceOf (worldOf (Sum.inl ())) (cover.agent s) (false, false) 1).1 =
                (true, true)) := by
            refine rivalDist.failProb_mono fun s hs _ => ?_
            obtain ⟨c, hEq⟩ := hMix s hs
            rw [hEq]
            exact hConstFailsA c
        _ ≤ (1 : ℚ) / 2 := hLe
    exact not_lt_of_ge hOneLe half_bounds.2
  have hNonDecompEr : ExpectedRegretNonDecomposableOver (erSpec.upTo 2) constituents := by
    intro hDecomp
    obtain ⟨_, rivalDist, cover, hMix, hLe⟩ := hDecomp (Sum.inl ())
    have hAt1 := hLe 1 le_rfl
    have hOneLe : (1 : ℚ) ≤ (1 : ℚ) / 2 := by
      calc (1 : ℚ) = rivalDist.expect (fun _ => 1) := (rivalDist.expect_const 1).symm
        _ ≤ rivalDist.expect (fun s => (erSpec.upTo 2).regret (Sum.inl ()) 1
              (traceOf (worldOf (Sum.inl ())) (cover.agent s) (false, false))) := by
            refine rivalDist.expect_mono fun s hs => ?_
            obtain ⟨c, hEq⟩ := hMix s hs
            have hFail := hConstFailsA c
            rw [hEq]
            simp [erSpec, ExpectedRegretSpec.upTo, hFail]
        _ ≤ (1 : ℚ) / 2 := by simpa [erSpec, ExpectedRegretSpec.upTo] using hAt1
    exact not_lt_of_ge hOneLe half_bounds.2
  have hNonFactHp : HighProbNonFactorizedOver hpSpec constituents := by
    intro RivalSeed rivalDist ⟨split⟩
    let c0 : Fin 3 := ⟨0, by decide⟩
    let c1 : Fin 3 := ⟨1, by decide⟩
    let c2 : Fin 3 := ⟨2, by decide⟩
    have hMet := split.parallelProduct_meets
    have h0 := hMet (Sum.inr c0)
    have h1 := hMet (Sum.inr c1)
    have h2 := hMet (Sum.inr c2)
    dsimp only [HighProbSpec.withDist, hpSpec, family] at h0 h1 h2
    rw [rivalDist.failProb_eq_expect_indicator] at h0 h1 h2
    have hIndEq : ∀ (P : Prop),
        (letI := Classical.propDecidable; if ¬ P then (1 : ℚ) else 0) =
        (letI := Classical.propDecidable; if P then (0 : ℚ) else 1) := fun P => by
      by_cases h : P <;> simp [h]
    have hSumGe : (2 : ℚ) ≤
        rivalDist.expect (fun s => letI := Classical.propDecidable
          if ¬ (traceOf (worldOf (Sum.inr c0)) (split.parallelProduct.agent s)
            (false, false) 1).1 = (true, true) then (1 : ℚ) else 0) +
        rivalDist.expect (fun s => letI := Classical.propDecidable
          if ¬ (traceOf (worldOf (Sum.inr c1)) (split.parallelProduct.agent s)
            (false, false) 1).1 = (true, true) then (1 : ℚ) else 0) +
        rivalDist.expect (fun s => letI := Classical.propDecidable
          if ¬ (traceOf (worldOf (Sum.inr c2)) (split.parallelProduct.agent s)
            (false, false) 1).1 = (true, true) then (1 : ℚ) else 0) := by
      rw [← rivalDist.expect_add, ← rivalDist.expect_add, ← rivalDist.expect_const (2 : ℚ)]
      refine rivalDist.expect_mono fun s hs => ?_
      simp only [hIndEq]
      have hEqDec : ∀ c : Fin 3,
          (letI := Classical.propDecidable
           if (traceOf (worldOf (Sum.inr c)) (split.parallelProduct.agent s)
              (false, false) 1).1 = (true, true) then (0 : ℚ) else 1) =
          if (traceOf (worldOf (Sum.inr c)) (split.parallelProduct.agent s)
              (false, false) 1).1 = (true, true) then (0 : ℚ) else 1 := fun c => by
        by_cases h : (traceOf (worldOf (Sum.inr c)) (split.parallelProduct.agent s)
            (false, false) 1).1 = (true, true) <;> simp [h]
      rw [hEqDec c0, hEqDec c1, hEqDec c2]
      exact hIndepSumGe2 (split.parallelProduct.agent s)
        (hParPerceptIndep split.memberMix s hs)
    exact three_le_half_sum_impossible hSumGe h0 h1 h2
  have hNonFactEr : ExpectedRegretNonFactorizedOver erSpec 2 constituents := by
    intro RivalSeed rivalDist ⟨split⟩
    let c0 : Fin 3 := ⟨0, by decide⟩
    let c1 : Fin 3 := ⟨1, by decide⟩
    let c2 : Fin 3 := ⟨2, by decide⟩
    have hMet := split.parallelProduct_meets
    rw [meetsExpectedRegret_upTo_iff] at hMet
    have h0 := hMet (Sum.inr c0) 1 le_rfl (by decide)
    have h1 := hMet (Sum.inr c1) 1 le_rfl (by decide)
    have h2 := hMet (Sum.inr c2) 1 le_rfl (by decide)
    dsimp only [ExpectedRegretSpec.withDist, ExpectedRegretSpec.upTo, erSpec, family] at h0 h1 h2
    have hSumGe : (2 : ℚ) ≤
        rivalDist.expect (fun s =>
          if (traceOf (worldOf (Sum.inr c0)) (split.parallelProduct.agent s)
            (false, false) 1).1 = (true, true) then (0 : ℚ) else 1) +
        rivalDist.expect (fun s =>
          if (traceOf (worldOf (Sum.inr c1)) (split.parallelProduct.agent s)
            (false, false) 1).1 = (true, true) then (0 : ℚ) else 1) +
        rivalDist.expect (fun s =>
          if (traceOf (worldOf (Sum.inr c2)) (split.parallelProduct.agent s)
            (false, false) 1).1 = (true, true) then (0 : ℚ) else 1) := by
      rw [← rivalDist.expect_add, ← rivalDist.expect_add, ← rivalDist.expect_const (2 : ℚ)]
      exact rivalDist.expect_mono fun s hs =>
        hIndepSumGe2 (split.parallelProduct.agent s) (hParPerceptIndep split.memberMix s hs)
    exact three_le_half_sum_impossible hSumGe h0 h1 h2
  have hCoinTraceEq : ∀ (Within : Kernel.Agent iface → Prop) (cutoff freezeWindow : ℕ)
      (requirePerceiving : Bool) (publicSolvers : PublicSolverClass iface Within)
      (naiveWiring : SoundNaiveWiring iface Within constituents),
      ∀ b ∈ uniformBoolDist.support, ∃ r : Kernel.Agent iface,
        IsActiveRival .compositional family Within cutoff freezeWindow requirePerceiving
          publicSolvers constituents naiveWiring r ∧
        ∀ idx, traceOf (family.world idx) r (family.start idx) =
          traceOf (family.world idx) (coinFlip.agent b) (family.start idx) := by
    intro Within cutoff freezeWindow requirePerceiving publicSolvers naiveWiring b _
    cases b
    · have hProd : IsConstituentParallelProduct constituents (coinFlip.agent false) :=
        ⟨2, id, fun _ => Bool, jointChanActProj, jointChanCombine four, rfl⟩
      obtain ⟨router, hRouter, hTr⟩ := hProd.exists_traceEq_uncoupledRouter
      exact ⟨router,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hRouter⟩)))))),
        fun idx => hTr (family.world idx) (family.start idx)⟩
    · exact ⟨coinFlip.agent true,
        Or.inr (Or.inl ⟨fun p => ⟨(readCue p).val, by have := (readCue p).isLt; omega⟩,
          fun _ _ => rfl⟩),
        fun _ => rfl⟩
  exact ⟨family, hpSpec, erSpec, constituents, coinFlip, le_rfl, (by decide : 1 ≤ 2),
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

theorem naiveWiring_bypasses_refuted {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) :
    ∃ (constituents : UncomposedConstituents iface)
      (goodWiring constWiring ignoreSecondWiring snifferWiring :
        SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents)
      (dupConstituents : UncomposedConstituents iface)
      (dupWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) dupConstituents),
      NaiveWiringCoversDistinct (twoPhaseSwitchClass quiet hit) 6 goodWiring ∧
      ¬ NaiveWiringCoversDistinct (twoPhaseSwitchClass quiet hit) 6 constWiring ∧
      ¬ NaiveWiringCoversDistinct (twoPhaseSwitchClass quiet hit) 6 ignoreSecondWiring ∧
      ¬ NaiveWiringCoversDistinct (twoPhaseSwitchClass quiet hit) 6 snifferWiring ∧
      ¬ NaiveWiringCoversDistinct (twoPhaseSwitchClass quiet hit) 6 dupWiring ∧
      (∀ (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
          (candidate : SeededAgent Unit iface),
        ¬ Result .compositional (twoPhaseHitTask quiet hit) (fun a => MemoryWithin a 2) 2 0 false
          publicSolvers constituents constWiring candidate) ∧
      (∀ (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
          (candidate : SeededAgent Unit iface),
        ¬ Result .compositional (twoPhaseHitTask quiet hit) (fun a => MemoryWithin a 2) 2 0 false
          publicSolvers constituents ignoreSecondWiring candidate) ∧
      (∀ (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
          (candidate : SeededAgent Unit iface),
        ¬ Result .compositional (twoPhaseHitTask quiet hit) (fun a => MemoryWithin a 2) 2 0 false
          publicSolvers constituents snifferWiring candidate) ∧
      (∀ (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
          (candidate : SeededAgent Unit iface),
        ¬ Result .compositional (twoPhaseHitTask quiet hit) (fun a => MemoryWithin a 2) 2 0 false
          publicSolvers dupConstituents dupWiring candidate) := by
  let solver0 : Kernel.Agent iface := constActionAgent two false
  let solver1 : Kernel.Agent iface := constActionAgent two true
  have hSolverMem : MemoryWithin solver0 2 :=
    ⟨⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩⟩
  have hSolver1Mem : MemoryWithin solver1 2 :=
    ⟨⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩⟩
  let constituents : UncomposedConstituents iface :=
    { ConstituentId := Bool
      agent b := if b then solver1 else solver0 }
  let goodWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => [false, true]
      wire := fun _ f =>
        pairToggleWiring (f false (List.Mem.head _)) (f true (List.Mem.tail _ (List.Mem.head _)))
      within := fun _ _ => by
        refine ⟨⟨fun (m : Bool × Unit × Unit) => ⟨if m.1 then 1 else 0, by cases m.1 <;> decide⟩,
          ?_⟩⟩
        rintro ⟨b1, ⟨⟩, ⟨⟩⟩ ⟨b2, ⟨⟩, ⟨⟩⟩ hEq
        have hVal := congrArg Fin.val hEq
        cases b1 <;> cases b2 <;> first | rfl | simp at hVal }
  let constWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => [false, true]
      wire := fun _ _ => solver0
      within := fun _ _ => hSolverMem }
  let ignoreSecondWiring :
      SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => [false, true]
      wire := fun _ f => f false (List.Mem.head _)
      within := fun _ _ => hSolverMem }
  let snifferWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents :=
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
        change MemoryWithin
          (if constituents.agent false = constituents.agent false ∧
              constituents.agent true = constituents.agent true
           then solver0 else solver1) 2
        simp [hSolverMem] }
  let dupConstituents : UncomposedConstituents iface :=
    { ConstituentId := Bool
      agent := fun _ => solver0 }
  let dupWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) dupConstituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => [false, true]
      wire := fun _ f =>
        pairToggleWiring (f false (List.Mem.head _)) (f true (List.Mem.tail _ (List.Mem.head _)))
      within := fun _ _ => by
        refine ⟨⟨fun (m : Bool × Unit × Unit) => ⟨if m.1 then 1 else 0, by cases m.1 <;> decide⟩,
          ?_⟩⟩
        rintro ⟨b1, ⟨⟩, ⟨⟩⟩ ⟨b2, ⟨⟩, ⟨⟩⟩ hEq
        have hVal := congrArg Fin.val hEq
        cases b1 <;> cases b2 <;> first | rfl | simp at hVal }
  have hGoodCovers : NaiveWiringCoversDistinct (twoPhaseSwitchClass quiet hit) 6 goodWiring := by
    have hDiff0 : Kernel.actionAt (twoPhaseSwitchWorld quiet hit true)
        (constituents.agent false) (0, false) 0 ≠
      Kernel.actionAt (twoPhaseSwitchWorld quiet hit true)
        (constituents.agent true) (0, false) 0 := by
      intro hEq
      have hVal := congrArg Fin.val hEq
      simp [constituents, solver0, solver1, Kernel.actionAt, Kernel.memoryAt, Kernel.perceptAt,
        Kernel.stateAt, Kernel.loop, constActionAgent, bitAct] at hVal
    refine ⟨(), trivial,
      fun f g hEq => pairToggleWiring_response_congr (hEq false (List.Mem.head _))
        (hEq true (List.Mem.tail _ (List.Mem.head _))),
      false, List.Mem.head _, true, List.Mem.tail _ (List.Mem.head _), Bool.noConfusion,
      ⟨true, 0, Nat.zero_le 6, Or.inr hDiff0⟩, ?_, ?_⟩
    · refine ⟨solver1, hSolver1Mem, true, 0, Nat.zero_le 6, Or.inr ?_⟩
      intro hEq
      have hSubF := substConstituent_self (constituents := constituents) [false, true] false
        solver1 (List.Mem.head _)
      have hSubT := substConstituent_ne (constituents := constituents) [false, true]
        (by decide : true ≠ false) solver1 (List.Mem.tail _ (List.Mem.head _))
      dsimp only [goodWiring, SoundNaiveWiring.wired] at hEq
      rw [hSubF, hSubT] at hEq
      have hVal := congrArg Fin.val hEq
      simp [pairToggleWiring, constituents, solver0, solver1, Kernel.actionAt, Kernel.memoryAt,
        Kernel.perceptAt, Kernel.stateAt, Kernel.loop, constActionAgent, bitAct] at hVal
    · refine ⟨solver0, hSolverMem, true, 1, by decide, Or.inr ?_⟩
      intro hEq
      have hSubF := substConstituent_ne (constituents := constituents) [false, true]
        (by decide : false ≠ true) solver0 (List.Mem.head _)
      have hSubT := substConstituent_self (constituents := constituents) [false, true] true
        solver0 (List.Mem.tail _ (List.Mem.head _))
      dsimp only [goodWiring, SoundNaiveWiring.wired] at hEq
      rw [hSubF, hSubT] at hEq
      have hVal := congrArg Fin.val hEq
      simp [pairToggleWiring, constituents, solver0, solver1, Kernel.actionAt, Kernel.memoryAt,
        Kernel.perceptAt, Kernel.stateAt, Kernel.loop, Kernel.interact, constActionAgent,
        bitAct] at hVal
  have hNoConst : ¬ NaiveWiringCoversDistinct (twoPhaseSwitchClass quiet hit) 6 constWiring := by
    rintro ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, hNe | hNe⟩, _⟩ <;> exact hNe rfl
  have hNoIgnore :
      ¬ NaiveWiringCoversDistinct (twoPhaseSwitchClass quiet hit) 6 ignoreSecondWiring := by
    rintro ⟨_, _, _, c₁, hc₁, c₂, hc₂, hNe, _, hDep1, hDep2⟩
    have hFalseOrTrue : ∀ b : Bool, b = false ∨ b = true := fun b => by cases b <;> simp
    rcases hFalseOrTrue c₁ with rfl | rfl
    · have hc2t : c₂ = true := by cases c₂ <;> [exact False.elim (hNe rfl); rfl]
      subst hc2t
      rcases hDep2 with ⟨alt, _, idx, t, _, hDiff⟩
      have hEqAgent :
          ignoreSecondWiring.wire ()
              (substConstituent (constituents := constituents) [false, true] true alt) =
            ignoreSecondWiring.wired () :=
        substConstituent_ne (constituents := constituents) [false, true]
          Bool.noConfusion alt (List.Mem.head _)
      rw [hEqAgent] at hDiff
      rcases hDiff with hNe' | hNe' <;> exact hNe' rfl
    · have hc2f : c₂ = false := by cases c₂ <;> [rfl; exact False.elim (hNe rfl)]
      subst hc2f
      rcases hDep1 with ⟨alt, _, idx, t, _, hDiff⟩
      have hEqAgent :
          ignoreSecondWiring.wire ()
              (substConstituent (constituents := constituents) [false, true] true alt) =
            ignoreSecondWiring.wired () :=
        substConstituent_ne (constituents := constituents) [false, true]
          Bool.noConfusion alt (List.Mem.head _)
      rw [hEqAgent] at hDiff
      rcases hDiff with hNe' | hNe' <;> exact hNe' rfl
  have hNoSniffer :
      ¬ NaiveWiringCoversDistinct (twoPhaseSwitchClass quiet hit) 6 snifferWiring := by
    rintro ⟨_, _, hExt, _⟩
    let solver0Dup : Kernel.Agent iface :=
      { Memory := Bool
        initial := false
        act _ _ := (bitAct two false, false) }
    have hDupNe : solver0Dup ≠ constituents.agent false := fun hEq => by
      have hMem : Bool = Unit := congrArg Kernel.Agent.Memory hEq
      have hSub : Subsingleton Bool := Eq.mp (congrArg Subsingleton hMem.symm) ⟨fun _ _ => rfl⟩
      exact Bool.noConfusion (hSub.elim false true)
    have hRespEq := hExt (fun c _ => constituents.agent c)
      (substConstituent (constituents := constituents) [false, true] false solver0Dup)
      (fun c hc => by
        cases c
        · have hSubF :
              substConstituent (constituents := constituents) [false, true] false
                solver0Dup false hc = solver0Dup :=
            substConstituent_self (constituents := constituents) [false, true] false
              solver0Dup hc
          rw [hSubF]
          intro _ _
          rfl
        · have hSubT :
              substConstituent (constituents := constituents) [false, true] false
                solver0Dup true hc = constituents.agent true :=
            substConstituent_ne (constituents := constituents) [false, true]
              Bool.noConfusion solver0Dup hc
          rw [hSubT]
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
        (substConstituent (constituents := constituents) [false, true] false solver0Dup) =
        solver1 := by
      let := Classical.propDecidable
      have hSubF :
          substConstituent (constituents := constituents) [false, true] false
            solver0Dup false (List.Mem.head _) = solver0Dup :=
        substConstituent_self (constituents := constituents) [false, true] false
          solver0Dup (List.Mem.head _)
      change (if substConstituent (constituents := constituents) [false, true] false
            solver0Dup false (List.Mem.head _) = constituents.agent false ∧
          substConstituent (constituents := constituents) [false, true] false
            solver0Dup true (List.Mem.tail _ (List.Mem.head _)) = constituents.agent true
        then solver0 else solver1) = solver1
      rw [hSubF]
      simp [hDupNe]
    rw [hW1, hW2] at hRespEq
    have hVal := congrArg Fin.val hRespEq
    simp [solver0, solver1, Kernel.response, Kernel.driven, constActionAgent, bitAct] at hVal
  have hNoDup : ¬ NaiveWiringCoversDistinct (twoPhaseSwitchClass quiet hit) 6 dupWiring := by
    rintro ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, hNe | hNe⟩, _, _⟩ <;> exact hNe rfl
  exact ⟨constituents, goodWiring, constWiring, ignoreSecondWiring, snifferWiring,
    dupConstituents, dupWiring,
    hGoodCovers,
    hNoConst, hNoIgnore, hNoSniffer, hNoDup,
    fun _ _ res => hNoConst (res.naiveWiringCovers rfl),
    fun _ _ res => hNoIgnore (res.naiveWiringCovers rfl),
    fun _ _ res => hNoSniffer (res.naiveWiringCovers rfl),
    fun _ _ res => hNoDup (res.naiveWiringCovers rfl)⟩

private theorem natStepWorld_parallelProduct_loop {iface : Interface} {k : ℕ}
    (percept : ℕ → Percept iface)
    (agents : (j : Fin k) → Kernel.Agent iface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → Kernel.Act iface → ActChan j)
    (combine : ((j : Fin k) → ActChan j) → Kernel.Act iface) : ∀ t : ℕ,
    Kernel.loop { State := ℕ, step := fun n _ => n + 1, percept := percept }
      (parallelProductAgentK agents ActChan actProj combine) 0 t =
      (t, fun j => Kernel.memoryAt
        { State := ℕ, step := fun n _ => n + 1, percept := percept } (agents j) 0 t)
  | 0 => rfl
  | t + 1 => by
    have ih := natStepWorld_parallelProduct_loop percept agents ActChan actProj combine t
    have hAgentState : ∀ (a : Kernel.Agent iface) (n : ℕ),
        Kernel.stateAt { State := ℕ, step := fun m _ => m + 1, percept := percept } a 0 n = n := by
      intro a n
      induction n with
      | zero => rfl
      | succ n ihn =>
        change (Kernel.stateAt { State := ℕ, step := fun m _ => m + 1, percept := percept }
          a 0 n) + 1 = n + 1
        rw [ihn]
    change Kernel.interact { State := ℕ, step := fun n _ => n + 1, percept := percept }
        (parallelProductAgentK agents ActChan actProj combine)
        (Kernel.loop { State := ℕ, step := fun n _ => n + 1, percept := percept }
          (parallelProductAgentK agents ActChan actProj combine) 0 t) = _
    rw [ih]
    refine Prod.ext rfl (funext fun j => ?_)
    change ((agents j).act
        (Kernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := percept }
          (agents j) 0 t)
        (percept t)).2 =
      ((agents j).act
        (Kernel.memoryAt { State := ℕ, step := fun n _ => n + 1, percept := percept }
          (agents j) 0 t)
        (percept (Kernel.stateAt { State := ℕ, step := fun n _ => n + 1, percept := percept }
          (agents j) 0 t))).2
    rw [hAgentState (agents j) t]

theorem uncoupledRouter_clocked_and_perceptMux_refuted {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (constituents : UncomposedConstituents iface)
      (clockedTask muxTask : Task iface)
      (clockedWiring clockedRouter perceptMux : Kernel.Agent iface),
      2 ≤ clockedTask.horizon ∧
      2 ≤ muxTask.horizon ∧
      DeterministicMeets clockedTask ⟨fun _ : Unit => clockedWiring⟩ ∧
      DeterministicMeets clockedTask ⟨fun _ : Unit => clockedRouter⟩ ∧
      IsConstituentUncoupledRouter constituents clockedRouter ∧
      (∀ idx, traceOf (clockedTask.family.world idx) clockedRouter (clockedTask.family.start idx) =
        traceOf (clockedTask.family.world idx) clockedWiring (clockedTask.family.start idx)) ∧
      NonDecomposableOver clockedTask constituents ∧
      (∀ r, IsConstituentParallelProduct constituents r → DeterministicFails clockedTask r) ∧
      DeterministicMeets muxTask ⟨fun _ : Unit => perceptMux⟩ ∧
      IsConstituentUncoupledRouter constituents perceptMux ∧
      NonDecomposableOver muxTask constituents ∧
      (∀ r, IsConstituentParallelProduct constituents r → DeterministicFails muxTask r) ∧
      (∀ (Within : Kernel.Agent iface → Prop) (cutoff freezeWindow : ℕ)
          (requirePerceiving : Bool) (publicSolvers : PublicSolverClass iface Within)
          (naiveWiring : SoundNaiveWiring iface Within constituents)
          (candidate : SeededAgent Unit iface),
        ¬ Result .compositional clockedTask Within cutoff freezeWindow requirePerceiving
          publicSolvers constituents naiveWiring candidate) ∧
      (∀ (Within : Kernel.Agent iface → Prop) (cutoff freezeWindow : ℕ)
          (requirePerceiving : Bool) (publicSolvers : PublicSolverClass iface Within)
          (naiveWiring : SoundNaiveWiring iface Within constituents)
          (candidate : SeededAgent Unit iface),
        ¬ Result .compositional muxTask Within cutoff freezeWindow requirePerceiving
          publicSolvers constituents naiveWiring candidate) := by
  let evenLearner : Kernel.Agent iface :=
    { Memory := ℕ × Bool
      initial := (0, false)
      act m p :=
        (if 4 ≤ m.1 then bitAct two m.2 else bitAct two false,
          (m.1 + 1, if m.1 = 2 then isHit p else m.2)) }
  let oddLearner : Kernel.Agent iface :=
    { Memory := ℕ × Bool
      initial := (0, false)
      act m p :=
        (if 4 ≤ m.1 then bitAct two m.2 else bitAct two false,
          (m.1 + 1, if m.1 = 3 then isHit p else m.2)) }
  let constituents : UncomposedConstituents iface :=
    { ConstituentId := Bool
      agent := fun b => if b then oddLearner else evenLearner }
  let clockedPercept : Bool × Bool → ℕ → Percept iface := fun ab t =>
    if t = 2 then (if ab.1 then hit else quiet)
    else if t = 3 then (if ab.2 then hit else quiet)
    else quiet
  let muxPercept : Bool × Bool → ℕ → Percept iface := fun ab t =>
    if t = 2 then (if ab.1 then hit else quiet)
    else if t = 3 then (if ab.2 then hit else quiet)
    else if t = 5 then hit
    else quiet
  let clockedWorld : Bool × Bool → Kernel.World iface := fun ab =>
    { State := ℕ
      step t _ := t + 1
      percept := clockedPercept ab }
  let muxWorld : Bool × Bool → Kernel.World iface := fun ab =>
    { State := ℕ
      step t _ := t + 1
      percept := muxPercept ab }
  have hClockedWorldEq : ∀ {ab₁ ab₂ : Bool × Bool},
      clockedWorld ab₁ = clockedWorld ab₂ → ab₁ = ab₂ := by
    intro ab₁ ab₂ hw
    have hP := eq_of_heq (Kernel.World.mk.inj hw).2.2
    have h2 := congrArg isHit (congrFun hP 2)
    have h3 := congrArg isHit (congrFun hP 3)
    rcases ab₁ with ⟨a1, b1⟩
    rcases ab₂ with ⟨a2, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
      simp [clockedPercept, quietFalse, hitTrue] at h2 h3 ⊢
  have hMuxWorldEq : ∀ {ab₁ ab₂ : Bool × Bool}, muxWorld ab₁ = muxWorld ab₂ → ab₁ = ab₂ := by
    intro ab₁ ab₂ hw
    have hP := eq_of_heq (Kernel.World.mk.inj hw).2.2
    have h2 := congrArg isHit (congrFun hP 2)
    have h3 := congrArg isHit (congrFun hP 3)
    rcases ab₁ with ⟨a1, b1⟩
    rcases ab₂ with ⟨a2, b2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
      simp [muxPercept, quietFalse, hitTrue] at h2 h3 ⊢
  let clockedTask : Task iface :=
    { family := ⟨Bool × Bool, clockedWorld, fun _ => 0⟩
      horizon := 6
      Goal ab tr := (tr 4).2 = bitAct two ab.1 ∧ (tr 5).2 = bitAct two ab.2
      withinHorizon _ tr₁ tr₂ hEq h := by
        rw [← hEq 4 (by decide), ← hEq 5 (by decide)]
        exact h
      sameWorld first second hw _ _ h := by
        have hEq := hClockedWorldEq hw
        subst hEq
        exact h }
  let muxTask : Task iface :=
    { family := ⟨Bool × Bool, muxWorld, fun _ => 0⟩
      horizon := 6
      Goal ab tr := (tr 4).2 = bitAct two ab.1 ∧ (tr 5).2 = bitAct two ab.2
      withinHorizon _ tr₁ tr₂ hEq h := by
        rw [← hEq 4 (by decide), ← hEq 5 (by decide)]
        exact h
      sameWorld first second hw _ _ h := by
        have hEq := hMuxWorldEq hw
        subst hEq
        exact h }
  let member2 : Fin 2 → constituents.ConstituentId := fun j => decide (j.val = 1)
  let clockedWiring : Kernel.Agent iface := pairToggleWiring evenLearner oddLearner
  let clockedRouter : Kernel.Agent iface :=
    uncoupledConstituentRouterK (fun j => constituents.agent (member2 j))
      (fun _ => Kernel.Act iface) (fun _ a => a) (fun _ _ _ => true)
      (fun step _ acts => if step % 2 = 0 then acts 0 else acts 1)
  let perceptMux : Kernel.Agent iface :=
    uncoupledConstituentRouterK (fun j => constituents.agent (member2 j))
      (fun _ => Kernel.Act iface) (fun _ a => a) (fun _ _ _ => true)
      (fun _ p acts => if isHit p then acts 1 else acts 0)
  have hClockedRouterLoop : ∀ (ab : Bool × Bool) (t : ℕ),
      Kernel.loop (clockedWorld ab) clockedRouter 0 t =
        (t, (t, fun j : Fin 2 =>
          match j with
          | ⟨0, _⟩ => (Kernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.1
          | ⟨1, _⟩ => (Kernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.2)) ∧
      (Kernel.loop (clockedWorld ab) clockedWiring 0 t).1 = t ∧
      (Kernel.loop (clockedWorld ab) clockedWiring 0 t).2.1 = decide (t % 2 = 1) := by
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
      · change Kernel.interact (clockedWorld ab) clockedRouter
            (Kernel.loop (clockedWorld ab) clockedRouter 0 t) = _
        rw [hRLoop]
        refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
        rcases j with ⟨j, hj⟩
        match j, hj with
        | 0, _ =>
          change (evenLearner.act
              (Kernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.1 (clockedPercept ab t)).2 =
            (evenLearner.act
              (Kernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.1
              (clockedPercept ab (Kernel.loop (clockedWorld ab) clockedWiring 0 t).1)).2
          rw [hWSt]
        | 1, _ =>
          change (oddLearner.act
              (Kernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.2 (clockedPercept ab t)).2 =
            (oddLearner.act
              (Kernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.2
              (clockedPercept ab (Kernel.loop (clockedWorld ab) clockedWiring 0 t).1)).2
          rw [hWSt]
      · change (Kernel.loop (clockedWorld ab) clockedWiring 0 t).1 + 1 = t + 1
        rw [hWSt]
      · change (!(Kernel.loop (clockedWorld ab) clockedWiring 0 t).2.1) = decide ((t + 1) % 2 = 1)
        rw [hWTog]
        by_cases hOdd : t % 2 = 1
        · have hEven : (t + 1) % 2 ≠ 1 := by omega
          simp [hOdd, hEven]
        · have hOdd' : (t + 1) % 2 = 1 := by omega
          simp [hOdd, hOdd']
  have hClockedTraceEq : ∀ ab,
      traceOf (clockedWorld ab) clockedRouter 0 = traceOf (clockedWorld ab) clockedWiring 0 := by
    intro ab
    funext t
    rcases hClockedRouterLoop ab t with ⟨hRLoop, hWSt, hWTog⟩
    dsimp only [traceOf, Kernel.stateAt, Kernel.actionAt, Kernel.memoryAt, Kernel.perceptAt]
    rw [hRLoop, hWSt]
    refine Prod.ext rfl ?_
    change (if t % 2 = 0 then
        (evenLearner.act (Kernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.1
          (clockedPercept ab t)).1
      else
        (oddLearner.act (Kernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.2
          (clockedPercept ab t)).1) =
      (if (Kernel.loop (clockedWorld ab) clockedWiring 0 t).2.1 then
        (oddLearner.act (Kernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.2
          (clockedPercept ab t)).1
      else
        (evenLearner.act (Kernel.loop (clockedWorld ab) clockedWiring 0 t).2.2.1
          (clockedPercept ab t)).1)
    rw [hWTog]
    by_cases hEven : t % 2 = 0
    · simp [hEven]
    · have hOdd : t % 2 = 1 := by omega
      simp [hOdd]
  have hBitNe : bitAct two false ≠ bitAct two true := by
    intro hEq
    have hVal := congrArg Fin.val hEq
    simp [bitAct] at hVal
  have hClockedMeets : DeterministicMeets clockedTask ⟨fun _ : Unit => clockedRouter⟩ := by
    intro _ ab
    rcases ab with ⟨a, b⟩
    have hLoop : ∀ t, Kernel.loop (clockedWorld (a, b)) clockedRouter 0 t =
        (t, (t, fun j : Fin 2 =>
          Kernel.memoryAt (clockedWorld (a, b)) (constituents.agent (member2 j)) 0 t)) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        have hSt : ∀ (ag : Kernel.Agent iface) (n : ℕ),
            Kernel.stateAt (clockedWorld (a, b)) ag 0 n = n := by
          intro ag n
          induction n with
          | zero => rfl
          | succ n ihn =>
            change Kernel.stateAt (clockedWorld (a, b)) ag 0 n + 1 = n + 1
            rw [ihn]
        change Kernel.interact (clockedWorld (a, b)) clockedRouter
            (Kernel.loop (clockedWorld (a, b)) clockedRouter 0 t) = _
        rw [ih]
        refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
        change ((constituents.agent (member2 j)).act
            (Kernel.memoryAt (clockedWorld (a, b)) (constituents.agent (member2 j)) 0 t)
            (clockedPercept (a, b) t)).2 =
          ((constituents.agent (member2 j)).act
            (Kernel.memoryAt (clockedWorld (a, b)) (constituents.agent (member2 j)) 0 t)
            (clockedPercept (a, b)
              (Kernel.stateAt (clockedWorld (a, b)) (constituents.agent (member2 j)) 0 t))).2
        rw [hSt (constituents.agent (member2 j)) t]
    dsimp only [clockedTask, traceOf, Kernel.actionAt, Kernel.memoryAt, Kernel.perceptAt,
      Kernel.stateAt]
    constructor
    · change (clockedRouter.act (Kernel.loop (clockedWorld (a, b)) clockedRouter 0 4).2
          (clockedPercept (a, b) (Kernel.loop (clockedWorld (a, b)) clockedRouter 0 4).1)).1 =
        bitAct two a
      rw [hLoop 4]
      cases a <;>
        simp [clockedRouter, uncoupledConstituentRouterK, constituents, member2, evenLearner,
          Kernel.memoryAt, Kernel.loop, Kernel.interact, clockedWorld, clockedPercept,
          quietFalse, hitTrue]
    · change (clockedRouter.act (Kernel.loop (clockedWorld (a, b)) clockedRouter 0 5).2
          (clockedPercept (a, b) (Kernel.loop (clockedWorld (a, b)) clockedRouter 0 5).1)).1 =
        bitAct two b
      rw [hLoop 5]
      cases b <;>
        simp [clockedRouter, uncoupledConstituentRouterK, constituents, member2, oddLearner,
          Kernel.memoryAt, Kernel.loop, Kernel.interact, clockedWorld, clockedPercept,
          quietFalse, hitTrue]
  have hWiringMeets : DeterministicMeets clockedTask ⟨fun _ : Unit => clockedWiring⟩ :=
    fun _ ab => hClockedTraceEq ab ▸ hClockedMeets () ab
  have hMuxMeets : DeterministicMeets muxTask ⟨fun _ : Unit => perceptMux⟩ := by
    intro _ ab
    rcases ab with ⟨a, b⟩
    have hLoop : ∀ t, Kernel.loop (muxWorld (a, b)) perceptMux 0 t =
        (t, (t, fun j : Fin 2 =>
          Kernel.memoryAt (muxWorld (a, b)) (constituents.agent (member2 j)) 0 t)) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        have hSt : ∀ (ag : Kernel.Agent iface) (n : ℕ),
            Kernel.stateAt (muxWorld (a, b)) ag 0 n = n := by
          intro ag n
          induction n with
          | zero => rfl
          | succ n ihn =>
            change Kernel.stateAt (muxWorld (a, b)) ag 0 n + 1 = n + 1
            rw [ihn]
        change Kernel.interact (muxWorld (a, b)) perceptMux
            (Kernel.loop (muxWorld (a, b)) perceptMux 0 t) = _
        rw [ih]
        refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
        change ((constituents.agent (member2 j)).act
            (Kernel.memoryAt (muxWorld (a, b)) (constituents.agent (member2 j)) 0 t)
            (muxPercept (a, b) t)).2 =
          ((constituents.agent (member2 j)).act
            (Kernel.memoryAt (muxWorld (a, b)) (constituents.agent (member2 j)) 0 t)
            (muxPercept (a, b)
              (Kernel.stateAt (muxWorld (a, b)) (constituents.agent (member2 j)) 0 t))).2
        rw [hSt (constituents.agent (member2 j)) t]
    dsimp only [muxTask, traceOf, Kernel.actionAt, Kernel.memoryAt, Kernel.perceptAt,
      Kernel.stateAt]
    constructor
    · change (perceptMux.act (Kernel.loop (muxWorld (a, b)) perceptMux 0 4).2
          (muxPercept (a, b) (Kernel.loop (muxWorld (a, b)) perceptMux 0 4).1)).1 =
        bitAct two a
      rw [hLoop 4]
      cases a <;>
        simp [perceptMux, uncoupledConstituentRouterK, constituents, member2, evenLearner,
          Kernel.memoryAt, Kernel.loop, Kernel.interact, muxWorld, muxPercept,
          quietFalse, hitTrue]
    · change (perceptMux.act (Kernel.loop (muxWorld (a, b)) perceptMux 0 5).2
          (muxPercept (a, b) (Kernel.loop (muxWorld (a, b)) perceptMux 0 5).1)).1 =
        bitAct two b
      rw [hLoop 5]
      cases b <;>
        simp [perceptMux, uncoupledConstituentRouterK, constituents, member2, oddLearner,
          Kernel.memoryAt, Kernel.loop, Kernel.interact, muxWorld, muxPercept,
          quietFalse, hitTrue]
  have hClockedNonDecomp : NonDecomposableOver clockedTask constituents := by
    rintro ⟨cover, hCover⟩
    have hTF := hCover (true, false)
    cases hC : cover (true, false)
    · rw [hC] at hTF
      have h5 : (traceOf (clockedWorld (true, false)) evenLearner 0 5).2 = bitAct two false := hTF.2
      have hVal : (traceOf (clockedWorld (true, false)) evenLearner 0 5).2 = bitAct two true := by
        simp [traceOf, Kernel.actionAt, Kernel.memoryAt, Kernel.stateAt, Kernel.loop,
          Kernel.interact, clockedWorld, clockedPercept, evenLearner, hitTrue]
      exact hBitNe (h5.symm.trans hVal)
    · rw [hC] at hTF
      have h4 : (traceOf (clockedWorld (true, false)) oddLearner 0 4).2 = bitAct two true := hTF.1
      have hVal : (traceOf (clockedWorld (true, false)) oddLearner 0 4).2 = bitAct two false := by
        simp [traceOf, Kernel.actionAt, Kernel.memoryAt, Kernel.stateAt, Kernel.loop,
          Kernel.interact, clockedWorld, clockedPercept, oddLearner, quietFalse]
      exact hBitNe (hVal.symm.trans h4)
  have hMuxNonDecomp : NonDecomposableOver muxTask constituents := by
    rintro ⟨cover, hCover⟩
    have hTF := hCover (true, false)
    cases hC : cover (true, false)
    · rw [hC] at hTF
      have h5 : (traceOf (muxWorld (true, false)) evenLearner 0 5).2 = bitAct two false := hTF.2
      have hVal : (traceOf (muxWorld (true, false)) evenLearner 0 5).2 = bitAct two true := by
        simp [traceOf, Kernel.actionAt, Kernel.memoryAt, Kernel.stateAt, Kernel.loop,
          Kernel.interact, muxWorld, muxPercept, evenLearner, hitTrue]
      exact hBitNe (h5.symm.trans hVal)
    · rw [hC] at hTF
      have h4 : (traceOf (muxWorld (true, false)) oddLearner 0 4).2 = bitAct two true := hTF.1
      have hVal : (traceOf (muxWorld (true, false)) oddLearner 0 4).2 = bitAct two false := by
        simp [traceOf, Kernel.actionAt, Kernel.memoryAt, Kernel.stateAt, Kernel.loop,
          Kernel.interact, muxWorld, muxPercept, oddLearner, quietFalse]
      exact hBitNe (hVal.symm.trans h4)
  have hClockedParFail :
      ∀ r, IsConstituentParallelProduct constituents r → DeterministicFails clockedTask r := by
    rintro _ ⟨k, member, ActChan, actProj, combine, rfl⟩
    refine ⟨(true, false), fun hMet => ?_⟩
    have h4 := hMet.1
    have h5 := hMet.2
    have hLoop4 := natStepWorld_parallelProduct_loop (clockedPercept (true, false))
      (fun j => constituents.agent (member j)) ActChan actProj combine 4
    have hLoop5 := natStepWorld_parallelProduct_loop (clockedPercept (true, false))
      (fun j => constituents.agent (member j)) ActChan actProj combine 5
    have hEqAct :
        Kernel.actionAt (clockedWorld (true, false))
          (parallelProductAgentK (fun j => constituents.agent (member j)) ActChan actProj combine)
          0 4 =
        Kernel.actionAt (clockedWorld (true, false))
          (parallelProductAgentK (fun j => constituents.agent (member j)) ActChan actProj combine)
          0 5 := by
      dsimp only [Kernel.actionAt, Kernel.memoryAt, Kernel.perceptAt, Kernel.stateAt]
      change ((parallelProductAgentK (fun j => constituents.agent (member j))
          ActChan actProj combine).act
          (Kernel.loop (clockedWorld (true, false))
            (parallelProductAgentK (fun j => constituents.agent (member j))
              ActChan actProj combine) 0 4).2
          (clockedPercept (true, false)
            (Kernel.loop (clockedWorld (true, false))
              (parallelProductAgentK (fun j => constituents.agent (member j))
                ActChan actProj combine) 0 4).1)).1 =
        ((parallelProductAgentK (fun j => constituents.agent (member j))
          ActChan actProj combine).act
          (Kernel.loop (clockedWorld (true, false))
            (parallelProductAgentK (fun j => constituents.agent (member j))
              ActChan actProj combine) 0 5).2
          (clockedPercept (true, false)
            (Kernel.loop (clockedWorld (true, false))
              (parallelProductAgentK (fun j => constituents.agent (member j))
                ActChan actProj combine) 0 5).1)).1
      rw [hLoop4, hLoop5]
      dsimp only [parallelProductAgentK]
      congr 1
      funext j
      cases member j
      · simp [constituents, evenLearner, Kernel.memoryAt, Kernel.loop, Kernel.interact,
          clockedPercept, hitTrue]
      · simp [constituents, oddLearner, Kernel.memoryAt, Kernel.loop, Kernel.interact,
          clockedPercept, quietFalse]
    exact hBitNe (h5.symm.trans (hEqAct.symm.trans h4))
  have hMuxParFail :
      ∀ r, IsConstituentParallelProduct constituents r → DeterministicFails muxTask r := by
    rintro _ ⟨k, member, ActChan, actProj, combine, rfl⟩
    refine ⟨(true, false), fun hMet => ?_⟩
    have h4 := hMet.1
    have h5 := hMet.2
    have hLoop4 := natStepWorld_parallelProduct_loop (muxPercept (true, false))
      (fun j => constituents.agent (member j)) ActChan actProj combine 4
    have hLoop5 := natStepWorld_parallelProduct_loop (muxPercept (true, false))
      (fun j => constituents.agent (member j)) ActChan actProj combine 5
    have hEqAct :
        Kernel.actionAt (muxWorld (true, false))
          (parallelProductAgentK (fun j => constituents.agent (member j)) ActChan actProj combine)
          0 4 =
        Kernel.actionAt (muxWorld (true, false))
          (parallelProductAgentK (fun j => constituents.agent (member j)) ActChan actProj combine)
          0 5 := by
      dsimp only [Kernel.actionAt, Kernel.memoryAt, Kernel.perceptAt, Kernel.stateAt]
      change ((parallelProductAgentK (fun j => constituents.agent (member j))
          ActChan actProj combine).act
          (Kernel.loop (muxWorld (true, false))
            (parallelProductAgentK (fun j => constituents.agent (member j))
              ActChan actProj combine) 0 4).2
          (muxPercept (true, false)
            (Kernel.loop (muxWorld (true, false))
              (parallelProductAgentK (fun j => constituents.agent (member j))
                ActChan actProj combine) 0 4).1)).1 =
        ((parallelProductAgentK (fun j => constituents.agent (member j))
          ActChan actProj combine).act
          (Kernel.loop (muxWorld (true, false))
            (parallelProductAgentK (fun j => constituents.agent (member j))
              ActChan actProj combine) 0 5).2
          (muxPercept (true, false)
            (Kernel.loop (muxWorld (true, false))
              (parallelProductAgentK (fun j => constituents.agent (member j))
                ActChan actProj combine) 0 5).1)).1
      rw [hLoop4, hLoop5]
      dsimp only [parallelProductAgentK]
      congr 1
      funext j
      cases member j
      · simp [constituents, evenLearner, Kernel.memoryAt, Kernel.loop, Kernel.interact,
          muxPercept, hitTrue]
      · simp [constituents, oddLearner, Kernel.memoryAt, Kernel.loop, Kernel.interact,
          muxPercept, quietFalse]
    exact hBitNe (h5.symm.trans (hEqAct.symm.trans h4))
  have hClockedIsRouter : IsConstituentUncoupledRouter constituents clockedRouter :=
    ⟨2, member2, fun _ => Kernel.Act iface, fun _ a => a, fun _ _ _ => true,
      fun step _ acts => if step % 2 = 0 then acts 0 else acts 1, rfl⟩
  have hMuxIsRouter : IsConstituentUncoupledRouter constituents perceptMux :=
    ⟨2, member2, fun _ => Kernel.Act iface, fun _ a => a, fun _ _ _ => true,
      fun _ p acts => if isHit p then acts 1 else acts 0, rfl⟩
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

private def oneShotFlipAgent {iface : Interface} (two : 2 ≤ iface.actions.word.toNat) :
    Kernel.Agent iface where
  Memory := Bool
  initial := true
  act m _ := (bitAct two m, false)

theorem uncoupledRouter_selectedOnly_pausing_refuted {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (constituents : UncomposedConstituents iface) (router : Kernel.Agent iface),
      (∀ c, IsExperienceFree (constituents.agent c)) ∧
      DeterministicMeets (twoPhaseHitTask quiet hit) ⟨fun _ : Unit => router⟩ ∧
      IsConstituentUncoupledRouter constituents router ∧
      ¬ IsExperienceFree router ∧
      NonDecomposableOver (twoPhaseHitTask quiet hit) constituents ∧
      (∀ r, IsConstituentParallelProduct constituents r →
        DeterministicFails (twoPhaseHitTask quiet hit) r) ∧
      (∀ (k : ℕ) (member : Fin k → constituents.ConstituentId)
          (ActChan : Fin k → Type) (actProj : (j : Fin k) → Kernel.Act iface → ActChan j)
          (clockedGate : Fin k → ℕ → Bool)
          (combine : ℕ → Percept iface → ((j : Fin k) → ActChan j) → Kernel.Act iface),
        DeterministicFails (twoPhaseHitTask quiet hit)
          (uncoupledConstituentRouterK (fun j => constituents.agent (member j))
            ActChan actProj (fun j step _ => clockedGate j step) combine)) ∧
      (∀ (Within : Kernel.Agent iface → Prop) (cutoff freezeWindow : ℕ)
          (requirePerceiving : Bool) (publicSolvers : PublicSolverClass iface Within)
          (naiveWiring : SoundNaiveWiring iface Within constituents)
          (candidate : SeededAgent Unit iface),
        ¬ Result .compositional (twoPhaseHitTask quiet hit) Within cutoff freezeWindow
          requirePerceiving publicSolvers constituents naiveWiring candidate) := by
  let constituents : UncomposedConstituents iface :=
    { ConstituentId := Bool
      agent b := if b then oneShotFlipAgent two else constActionAgent two false }
  have hConstFree : ∀ c, IsExperienceFree (constituents.agent c) := by
    intro c
    cases c
    · exact ⟨id, fun _ _ => rfl⟩
    · exact ⟨fun _ => false, fun _ _ => rfl⟩
  let member2 : Fin 2 → constituents.ConstituentId := fun j => decide (j.val = 1)
  let route : ℕ → Percept iface → Fin 2 := fun step p =>
    if (step = 3 ∧ isHit p) ∨ step = 4 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  let router : Kernel.Agent iface :=
    selectedOnlyConstituentRouterK (fun j => constituents.agent (member2 j)) route
  have hIsRouter : IsConstituentUncoupledRouter constituents router :=
    selectedOnlyConstituentRouterK_isUncoupledRouter constituents member2 route
  have hMeets : DeterministicMeets (twoPhaseHitTask quiet hit) ⟨fun _ : Unit => router⟩ := by
    intro _ secret
    cases secret <;>
      simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
        twoPhaseSwitchClass, twoPhaseSwitchWorld, router, selectedOnlyConstituentRouterK,
        uncoupledConstituentRouterK, route, constituents, member2, constActionAgent,
        oneShotFlipAgent, bitAct, quietFalse, hitTrue]
  have hNotFree : ¬ IsExperienceFree router := fun hFree => by
    obtain ⟨idx, hFail⟩ := twoPhaseHitTask_freezes_fails quiet hit router
      (hFree.freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
    exact hFail (hMeets () idx)
  have hClockedFail : ∀ (k : ℕ) (member : Fin k → constituents.ConstituentId)
      (ActChan : Fin k → Type) (actProj : (j : Fin k) → Kernel.Act iface → ActChan j)
      (clockedGate : Fin k → ℕ → Bool)
      (combine : ℕ → Percept iface → ((j : Fin k) → ActChan j) → Kernel.Act iface),
      DeterministicFails (twoPhaseHitTask quiet hit)
        (uncoupledConstituentRouterK (fun j => constituents.agent (member j))
          ActChan actProj (fun j step _ => clockedGate j step) combine) :=
    fun k member ActChan actProj clockedGate combine =>
      twoPhaseHitTask_freezes_fails quiet hit _
        ((uncoupledConstituentRouterK_clocked_experienceFree
          (fun j => constituents.agent (member j)) ActChan actProj clockedGate combine
          (fun j => hConstFree (member j))).freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
  have hParFail : ∀ r, IsConstituentParallelProduct constituents r →
      DeterministicFails (twoPhaseHitTask quiet hit) r := by
    intro r hPar
    obtain ⟨k, member, ActChan, actProj, combine, rfl⟩ := hPar
    obtain ⟨idx, hFail⟩ :=
      hClockedFail k member ActChan actProj (fun _ _ => true) (fun _ _ acts => combine acts)
    refine ⟨idx, fun hMet => hFail ?_⟩
    rw [uncoupledConstituentRouterK_alwaysOn_trace_eq]
    exact hMet
  have hNonDecomp : NonDecomposableOver (twoPhaseHitTask quiet hit) constituents := by
    rintro ⟨cover, hCover⟩
    obtain ⟨idx, hFail⟩ := twoPhaseHitTask_freezes_fails quiet hit (constituents.agent (cover true))
      ((hConstFree (cover true)).freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
    cases idx
    · cases hC : cover false
      · have hF := hCover true
        have hS4 := (twoPhaseSwitch_state_even quiet hit true (constituents.agent (cover true))).2
        cases hCT : cover true <;>
          simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
            twoPhaseSwitchClass, twoPhaseSwitchWorld, constituents, constActionAgent,
            oneShotFlipAgent, bitAct, hCT] at hF
      · have hF := hCover true
        cases hCT : cover true <;>
          simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
            twoPhaseSwitchClass, twoPhaseSwitchWorld, constituents, constActionAgent,
            oneShotFlipAgent, bitAct, hCT] at hF
    · exact hFail (hCover true)
  exact ⟨constituents, router, hConstFree, hMeets, hIsRouter, hNotFree, hNonDecomp, hParFail,
    hClockedFail, fun _ _ _ _ _ _ _ res => by
      obtain ⟨idx, hFail⟩ := res.beatsUncoupledRouter rfl router hIsRouter
      exact hFail (hMeets () idx)⟩

private def pacTrapLen (δ : ℚ) : ℕ :=
  Nat.log 2 δ.den + 1

private theorem pacTrapLen_pos (δ : ℚ) : 0 < pacTrapLen δ :=
  Nat.succ_pos _

private theorem inv_two_pow_pacTrapLen_le {δ : ℚ} (hPos : 0 < δ) :
    (1 : ℚ) / ((2 ^ pacTrapLen δ : ℕ) : ℚ) ≤ δ := by
  have hDenLt : δ.den < 2 ^ pacTrapLen δ :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) δ.den
  have hDenPosQ : (0 : ℚ) < (δ.den : ℚ) := Nat.cast_pos.mpr δ.den_pos
  have hDenLeQ : (δ.den : ℚ) ≤ ((2 ^ pacTrapLen δ : ℕ) : ℚ) :=
    Nat.cast_le.mpr (Nat.le_of_lt hDenLt)
  have hNumPos : (0 : ℤ) < δ.num := Rat.num_pos.mpr hPos
  have hOneLeNum : (1 : ℚ) ≤ (δ.num : ℚ) := by
    have h1 : (1 : ℤ) ≤ δ.num := by omega
    exact_mod_cast h1
  have hPowPosQ : (0 : ℚ) < ((2 ^ pacTrapLen δ : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hStep1 : (1 : ℚ) / ((2 ^ pacTrapLen δ : ℕ) : ℚ) ≤ (1 : ℚ) / (δ.den : ℚ) := by
    rw [div_le_div_iff₀ hPowPosQ hDenPosQ]
    simpa using hDenLeQ
  calc (1 : ℚ) / ((2 ^ pacTrapLen δ : ℕ) : ℚ)
      ≤ (1 : ℚ) / (δ.den : ℚ) := hStep1
    _ ≤ (δ.num : ℚ) / (δ.den : ℚ) := div_le_div_of_nonneg_right hOneLeNum (le_of_lt hDenPosQ)
    _ = δ := Rat.num_div_den δ

private theorem testBit_eq_iff_eq_mod_two_pow {k a b : ℕ} (ha : a < 2 ^ k) :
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

private def pacBitsNat (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * pacBitsNat (fun j => f (j + 1)) n + if f 0 then 1 else 0

private theorem pacBitsNat_testBit (f : ℕ → Bool) :
    ∀ (n j : ℕ), j < n → (pacBitsNat f n).testBit j = f j
  | 0, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | n + 1, 0, _ => by
    cases h0 : f 0 <;> simp [pacBitsNat, h0, Nat.testBit_zero]
  | n + 1, j + 1, hj => by
    cases h0 : f 0
    · simp only [pacBitsNat, h0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)]
      exact pacBitsNat_testBit (fun i => f (i + 1)) n j (Nat.lt_of_succ_lt_succ hj)
    · simp only [pacBitsNat, h0, ↓reduceIte, Nat.testBit_succ]
      have hDiv : (2 * pacBitsNat (fun i => f (i + 1)) n + 1) / 2 =
          pacBitsNat (fun i => f (i + 1)) n := by omega
      rw [hDiv]
      exact pacBitsNat_testBit (fun i => f (i + 1)) n j (Nat.lt_of_succ_lt_succ hj)

private def pacTrapWorld {iface : Interface} (_two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (idx : Option ℕ × ℕ) : Kernel.World iface where
  State := ℕ × Bool
  step s a := (s.1 + 1, s.2 && decide ((a.val == 1) = idx.2.testBit s.1))
  percept s := if idx.1 = some s.1 then hit else quiet

private def pacTrapClass {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) : WorldClass iface where
  Index := Option ℕ × ℕ
  world idx := pacTrapWorld two quiet hit idx
  start _ := (0, true)

private theorem pacTrapWorld_state_fst {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (idx : Option ℕ × ℕ) (agent : Kernel.Agent iface) : ∀ t : ℕ,
    (Kernel.stateAt (pacTrapWorld two quiet hit idx) agent (0, true) t).1 = t
  | 0 => rfl
  | t + 1 => by
    change (Kernel.stateAt (pacTrapWorld two quiet hit idx) agent (0, true) t).1 + 1 = t + 1
    rw [pacTrapWorld_state_fst two quiet hit idx agent t]

private theorem pacTrapWorld_percept_eq {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (idx : Option ℕ × ℕ) (agent : Kernel.Agent iface) (t : ℕ) :
    Kernel.perceptAt (pacTrapWorld two quiet hit idx) agent (0, true) t =
      if idx.1 = some t then hit else quiet := by
  change (if idx.1 = some (Kernel.stateAt (pacTrapWorld two quiet hit idx) agent (0, true) t).1
    then hit else quiet) = _
  rw [pacTrapWorld_state_fst two quiet hit idx agent t]

private def pacTrapLearner {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (isHit : Percept iface → Bool) (k : ℕ) (seed : Fin (2 ^ k)) : Kernel.Agent iface where
  Memory := Fin (k + 4) × Bool
  initial := (⟨0, Nat.zero_lt_succ _⟩, false)
  act m p :=
    let nextT : Fin (k + 4) :=
      if h : m.1.val + 1 < k + 4 then ⟨m.1.val + 1, h⟩ else m.1
    let nextSeen : Bool := if m.1.val = k + 1 then isHit p else m.2
    let a : Kernel.Act iface :=
      if m.1.val < k then bitAct two (seed.val.testBit m.1.val)
      else if m.1.val = k + 3 then bitAct two m.2
      else bitAct two false
    (a, (nextT, nextSeen))

private theorem pacTrapLearner_memory {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (isHit : Percept iface → Bool) (k : ℕ) (seed : Fin (2 ^ k)) :
    MemoryWithin (pacTrapLearner two isHit k seed) (k + 4) := by
  have hBound : 2 * (k + 4) ≤ 2 ^ (k + 4) := by
    have hLt : k + 3 < 2 ^ (k + 3) := Nat.lt_two_pow_self
    have hPow : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega
  refine ⟨⟨fun m => ⟨2 * m.1.val + (if m.2 then 1 else 0), by
      have hLt := m.1.isLt
      cases m.2 <;> simp <;> omega⟩, ?_⟩⟩
  rintro ⟨t1, b1⟩ ⟨t2, b2⟩ hEq
  have hVal := congrArg Fin.val hEq
  cases b1 <;> cases b2 <;> simp at hVal
  · exact Prod.ext (Fin.ext (by omega)) rfl
  · omega
  · omega
  · exact Prod.ext (Fin.ext (by omega)) rfl

private theorem pacTrapLearner_mem {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true)
    (k : ℕ) (seed : Fin (2 ^ k)) (idx : Option ℕ × ℕ) : ∀ (t : ℕ) (ht : t ≤ k + 3),
    Kernel.memoryAt (pacTrapWorld two quiet hit idx) (pacTrapLearner two isHit k seed) (0, true) t =
      (⟨t, by omega⟩, if k + 1 < t then decide (idx.1 = some (k + 1)) else false)
  | 0, _ => rfl
  | t + 1, ht => by
    have ih := pacTrapLearner_mem two quiet hit isHit quietFalse hitTrue k seed idx t (by omega)
    change ((pacTrapLearner two isHit k seed).act
      (Kernel.memoryAt (pacTrapWorld two quiet hit idx)
        (pacTrapLearner two isHit k seed) (0, true) t)
      (Kernel.perceptAt (pacTrapWorld two quiet hit idx)
        (pacTrapLearner two isHit k seed) (0, true) t)).2 = _
    rw [ih, pacTrapWorld_percept_eq]
    have hLt : t + 1 < k + 4 := by omega
    refine Prod.ext (by simp [pacTrapLearner, hLt]) ?_
    dsimp only [pacTrapLearner]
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

private theorem pacTrapLearner_trapState {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true)
    (k : ℕ) (seed : Fin (2 ^ k)) (idx : Option ℕ × ℕ) : ∀ (t : ℕ) (_ht : t ≤ k),
    (Kernel.stateAt (pacTrapWorld two quiet hit idx)
        (pacTrapLearner two isHit k seed) (0, true) t).2 = true ↔
      ∀ j < t, seed.val.testBit j = idx.2.testBit j
  | 0, _ => by
    constructor
    · intro _ j hj
      exact False.elim (Nat.not_lt_zero j hj)
    · intro _
      rfl
  | t + 1, ht => by
    have ih :=
      pacTrapLearner_trapState two quiet hit isHit quietFalse hitTrue k seed idx t (by omega)
    have hMem :=
      pacTrapLearner_mem two quiet hit isHit quietFalse hitTrue k seed idx t (by omega)
    have hFst := pacTrapWorld_state_fst two quiet hit idx (pacTrapLearner two isHit k seed) t
    have hAct : Kernel.actionAt (pacTrapWorld two quiet hit idx)
        (pacTrapLearner two isHit k seed) (0, true) t =
        bitAct two (seed.val.testBit t) := by
      change ((pacTrapLearner two isHit k seed).act
        (Kernel.memoryAt (pacTrapWorld two quiet hit idx)
          (pacTrapLearner two isHit k seed) (0, true) t) _).1 = _
      rw [hMem]
      have hLtK : t < k := by omega
      simp [pacTrapLearner, hLtK]
    change ((Kernel.stateAt (pacTrapWorld two quiet hit idx)
          (pacTrapLearner two isHit k seed) (0, true) t).2 &&
        decide (((Kernel.actionAt (pacTrapWorld two quiet hit idx)
          (pacTrapLearner two isHit k seed) (0, true) t).val == 1) =
          idx.2.testBit
            (Kernel.stateAt (pacTrapWorld two quiet hit idx)
              (pacTrapLearner two isHit k seed) (0, true) t).1)) = true ↔ _
    rw [hAct, hFst, Bool.and_eq_true, ih, decide_eq_true_eq]
    have hBitVal : ((bitAct two (seed.val.testBit t)).val == 1) = seed.val.testBit t := by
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

private theorem pacTrapLearner_act_readout {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (isHit : Percept iface → Bool) (k : ℕ) (seed : Fin (2 ^ k)) (seen : Bool)
    (p : Percept iface) :
    ((pacTrapLearner two isHit k seed).act (⟨k + 3, by omega⟩, seen) p).1 = bitAct two seen := by
  dsimp only [pacTrapLearner]
  have hNotLt : ¬ k + 3 < k := by omega
  rw [ite_eq_right hNotLt, ite_eq_left rfl]

theorem inhabited_pacHighProb_growingHorizon {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (family : WorldClass iface)
      (horizon : ℚ → ℕ)
      (Goal : (δ : ℚ) → (index : family.Index) →
        (ℕ → (family.world index).State × Kernel.Act iface) → Prop)
      (withinHorizon : ∀ (δ : ℚ) (index : family.Index)
        (tr₁ tr₂ : ℕ → (family.world index).State × Kernel.Act iface),
        (∀ t, t ≤ horizon δ → tr₁ t = tr₂ t) → Goal δ index tr₁ → Goal δ index tr₂)
      (sameWorld : ∀ (δ : ℚ) (first second : family.Index)
        (hw : family.world first = family.world second),
        hw ▸ family.start first = family.start second →
        ∀ trace : ℕ → (family.world first).State × Kernel.Act iface,
          Goal δ first trace → Goal δ second (hw ▸ trace))
      (maxFailBound : ℚ)
      (Seed : ℚ → Type)
      (dist : ∀ δ, 0 < δ → δ ≤ maxFailBound → SeedDist (Seed δ))
      (Within : ℚ → Kernel.Agent iface → Prop)
      (cutoff freezeWindow : ℚ → ℕ)
      (publicSolvers : (δ : ℚ) → PublicSolverClass iface (Within δ))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : (δ : ℚ) → SoundNaiveWiring iface (Within δ) constituents)
      (candidate : ∀ δ, SeededAgent (Seed δ) iface),
      PacHighProbResult .monolithicTrackB family horizon Goal withinHorizon sameWorld
        maxFailBound Seed dist Within cutoff freezeWindow false
        publicSolvers constituents naiveWiring candidate ∧
      (∀ N : ℕ, ∃ δ : ℚ, 0 < δ ∧ δ ≤ maxFailBound ∧ N ≤ horizon δ) ∧
      (∀ (δ : ℚ), 0 < δ → δ ≤ maxFailBound → ∀ (det : Kernel.Agent iface),
        ∃ i : family.Index,
          ¬ Goal δ i (traceOf (family.world i) det (family.start i))) := by
  let family := pacTrapClass two quiet hit
  let horizon : ℚ → ℕ := fun δ => pacTrapLen δ + 3
  let cutoff : ℚ → ℕ := pacTrapLen
  let freezeWindow : ℚ → ℕ := fun _ => 0
  let Within : ℚ → Kernel.Agent iface → Prop := fun δ a => MemoryWithin a (pacTrapLen δ + 4)
  let Seed : ℚ → Type := fun δ => Fin (2 ^ pacTrapLen δ)
  let dist : ∀ δ, 0 < δ → δ ≤ (1 : ℚ) / 4 → SeedDist (Seed δ) :=
    fun δ _ _ => uniformFinDist (2 ^ pacTrapLen δ) (Nat.two_pow_pos (pacTrapLen δ))
  let Goal : (δ : ℚ) → (index : family.Index) →
      (ℕ → (family.world index).State × Kernel.Act iface) → Prop :=
    fun δ idx tr =>
      (tr (pacTrapLen δ)).1.2 = false ∧
      (tr (pacTrapLen δ + 3)).2 = bitAct two (decide (idx.1 = some (pacTrapLen δ + 1)))
  have hBitNe : bitAct two false ≠ bitAct two true := by
    intro hEq
    have hVal := congrArg Fin.val hEq
    simp [bitAct] at hVal
  have hWorldInj : ∀ {i₁ i₂ : Option ℕ × ℕ},
      pacTrapWorld two quiet hit i₁ = pacTrapWorld two quiet hit i₂ → i₁ = i₂ := by
    intro ⟨c1, tr1⟩ ⟨c2, tr2⟩ hw
    have hStep := eq_of_heq (Kernel.World.mk.inj hw).2.1
    have hPercept := eq_of_heq (Kernel.World.mk.inj hw).2.2
    have hTrEq : tr1 = tr2 := by
      refine Nat.eq_of_testBit_eq fun t => ?_
      have hEv := congrArg Prod.snd (congrFun (congrFun hStep (t, true)) (bitAct two true))
      cases hb1 : tr1.testBit t <;> cases hb2 : tr2.testBit t
      · rfl
      · exfalso
        simp [bitAct, hb1, hb2] at hEv
      · exfalso
        simp [bitAct, hb1, hb2] at hEv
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
  let solver0 : Kernel.Agent iface := constActionAgent two false
  have hSolverWithin : ∀ δ, Within δ solver0 := fun δ =>
    ⟨⟨fun _ => ⟨0, Nat.two_pow_pos _⟩, fun _ _ _ => rfl⟩⟩
  have hSolverFree : IsExperienceFree solver0 := ⟨id, fun _ _ => rfl⟩
  let publicSolvers : (δ : ℚ) → PublicSolverClass iface (Within δ) := fun δ =>
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => solver0
      within := fun _ _ => hSolverWithin δ }
  let constituents : UncomposedConstituents iface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring : (δ : ℚ) → SoundNaiveWiring iface (Within δ) constituents := fun δ =>
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => solver0
      within := fun _ _ => hSolverWithin δ }
  let candidate : ∀ δ, SeededAgent (Seed δ) iface := fun δ =>
    ⟨fun s => pacTrapLearner two isHit (pacTrapLen δ) s⟩
  have hCandReadout : ∀ (δ : ℚ) (s : Seed δ) (idx : Option ℕ × ℕ),
      (traceOf (pacTrapWorld two quiet hit idx) ((candidate δ).agent s) (0, true)
        (pacTrapLen δ + 3)).2 = bitAct two (decide (idx.1 = some (pacTrapLen δ + 1))) := by
    intro δ s idx
    have hMem := pacTrapLearner_mem two quiet hit isHit quietFalse hitTrue
      (pacTrapLen δ) s idx (pacTrapLen δ + 3) le_rfl
    dsimp only [traceOf, Kernel.actionAt, candidate]
    rw [hMem]
    have hGt : pacTrapLen δ + 1 < pacTrapLen δ + 3 := by omega
    rw [ite_eq_left hGt]
    exact pacTrapLearner_act_readout two isHit (pacTrapLen δ) s
      (decide (idx.1 = some (pacTrapLen δ + 1))) _
  have hCandFailIff : ∀ (δ : ℚ) (idx : Option ℕ × ℕ) (s : Seed δ),
      ¬ Goal δ idx (traceOf (pacTrapWorld two quiet hit idx) ((candidate δ).agent s) (0, true)) ↔
        s = ⟨idx.2 % 2 ^ pacTrapLen δ, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
    intro δ idx s
    have hRead := hCandReadout δ s idx
    have hTrap := pacTrapLearner_trapState two quiet hit isHit quietFalse hitTrue
      (pacTrapLen δ) s idx (pacTrapLen δ) le_rfl
    have hMod := testBit_eq_iff_eq_mod_two_pow (k := pacTrapLen δ) (b := idx.2) s.isLt
    constructor
    · intro hFail
      have hNotF : (traceOf (pacTrapWorld two quiet hit idx)
          ((candidate δ).agent s) (0, true) (pacTrapLen δ)).1.2 ≠ false :=
        fun hF => hFail ⟨hF, hRead⟩
      have hTrue : (Kernel.stateAt (pacTrapWorld two quiet hit idx)
          (pacTrapLearner two isHit (pacTrapLen δ) s) (0, true) (pacTrapLen δ)).2 = true := by
        cases hB : (Kernel.stateAt (pacTrapWorld two quiet hit idx)
            (pacTrapLearner two isHit (pacTrapLen δ) s) (0, true) (pacTrapLen δ)).2
        · exact False.elim (hNotF hB)
        · rfl
      exact Fin.ext (hMod.mp (hTrap.mp hTrue))
    · intro hEq hMet
      have hTrue : (Kernel.stateAt (pacTrapWorld two quiet hit idx)
          (pacTrapLearner two isHit (pacTrapLen δ) s) (0, true) (pacTrapLen δ)).2 = true :=
        hTrap.mpr (hMod.mpr (congrArg Fin.val hEq))
      have hFalse : (Kernel.stateAt (pacTrapWorld two quiet hit idx)
          (pacTrapLearner two isHit (pacTrapLen δ) s) (0, true) (pacTrapLen δ)).2 = false :=
        hMet.1
      rw [hTrue] at hFalse
      exact Bool.noConfusion hFalse
  have hRivalFailsPair : ∀ (δ : ℚ) (rival : Kernel.Agent iface),
      IsActiveRival .monolithicTrackB family (Within δ) (cutoff δ) (freezeWindow δ) false
        (publicSolvers δ) constituents (naiveWiring δ) rival →
      ¬ Goal δ (none, 0) (traceOf (pacTrapWorld two quiet hit (none, 0)) rival (0, true)) ∨
      ¬ Goal δ (some (pacTrapLen δ + 1), 0)
          (traceOf (pacTrapWorld two quiet hit (some (pacTrapLen δ + 1), 0)) rival (0, true)) := by
    intro δ rival hRiv
    let k := pacTrapLen δ
    let w0 := pacTrapWorld two quiet hit (none, 0)
    let w1 := pacTrapWorld two quiet hit (some (k + 1), 0)
    have hPer0 : ∀ t, Kernel.perceptAt w0 rival (0, true) t = quiet := fun t => by
      rw [pacTrapWorld_percept_eq]
      simp
    have hPer1 : ∀ t, t ≠ k + 1 → Kernel.perceptAt w1 rival (0, true) t = quiet := fun t hne => by
      rw [pacTrapWorld_percept_eq]
      have hNeOpt : some (k + 1) ≠ some t := fun h => hne (Option.some.inj h).symm
      simp [hNeOpt]
    have hActEqFails :
        Kernel.actionAt w0 rival (0, true) (k + 3) = Kernel.actionAt w1 rival (0, true) (k + 3) →
        ¬ Goal δ (none, 0) (traceOf w0 rival (0, true)) ∨
        ¬ Goal δ (some (k + 1), 0) (traceOf w1 rival (0, true)) := by
      intro hEq
      by_cases h0 : Goal δ (none, 0) (traceOf w0 rival (0, true))
      · right
        intro h1
        have hA0 : Kernel.actionAt w0 rival (0, true) (k + 3) = bitAct two false := by
          simpa [Goal, k, traceOf] using h0.2
        have hA1 : Kernel.actionAt w1 rival (0, true) (k + 3) = bitAct two true := by
          simpa [Goal, k, traceOf] using h1.2
        exact hBitNe (hA0.symm.trans (hEq.trans hA1))
      · exact Or.inl h0
    have hFreeFails : ∀ (a : Kernel.Agent iface), IsExperienceFree a →
        Kernel.actionAt w0 a (0, true) (k + 3) = Kernel.actionAt w1 a (0, true) (k + 3) := by
      rintro a ⟨adv, hLaw⟩
      have hMemEq : ∀ t, Kernel.memoryAt w0 a (0, true) t = Kernel.memoryAt w1 a (0, true) t := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          change (a.act (Kernel.memoryAt w0 a (0, true) t) _).2 =
            (a.act (Kernel.memoryAt w1 a (0, true) t) _).2
          rw [hLaw, hLaw, ih]
      change (a.act (Kernel.memoryAt w0 a (0, true) (k + 3))
          (Kernel.perceptAt w0 a (0, true) (k + 3))).1 =
        (a.act (Kernel.memoryAt w1 a (0, true) (k + 3))
          (Kernel.perceptAt w1 a (0, true) (k + 3))).1
      rw [hMemEq (k + 3), pacTrapWorld_percept_eq, pacTrapWorld_percept_eq]
      have hNeOpt : some (k + 1) ≠ some (k + 3) := fun h => by
        have := Option.some.inj h
        omega
      simp [hNeOpt]
    rcases hRiv with hFree | ⟨rule, hReact⟩ | ⟨hFalse, _⟩ | hExt |
        ⟨_, _, rfl⟩ | ⟨hScope, _⟩ | ⟨hScope, _⟩ | ⟨hScope, _⟩
    · exact hActEqFails (hFreeFails rival hFree)
    · refine hActEqFails ?_
      change (rival.act _ (Kernel.perceptAt w0 rival (0, true) (k + 3))).1 =
        (rival.act _ (Kernel.perceptAt w1 rival (0, true) (k + 3))).1
      rw [hReact, hReact, hPer0 (k + 3), hPer1 (k + 3) (by omega)]
    · exact Bool.noConfusion hFalse
    · obtain ⟨w, hw, hFroz⟩ := hExt.freezesWithRecentWindowOnClass family
      have hW0 : w = 0 := Nat.eq_zero_of_le_zero hw
      subst hW0
      refine hActEqFails ?_
      have hMemEq : ∀ t, t ≤ k →
          Kernel.memoryAt w0 rival (0, true) t = Kernel.memoryAt w1 rival (0, true) t := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t ih =>
          change (rival.act (Kernel.memoryAt w0 rival (0, true) t)
              (Kernel.perceptAt w0 rival (0, true) t)).2 =
            (rival.act (Kernel.memoryAt w1 rival (0, true) t)
              (Kernel.perceptAt w1 rival (0, true) t)).2
          rw [ih (by omega), hPer0 t, hPer1 t (by omega)]
      refine (hFroz (none, 0)).actionAt_eq_of_recent_eq (later := 3) (hMemEq k le_rfl)
        fun j hle hwin => ?_
      have hj : j = 3 := by omega
      subst hj
      change Kernel.perceptAt w0 rival (0, true) (k + 3) =
        Kernel.perceptAt w1 rival (0, true) (k + 3)
      rw [hPer0 (k + 3), hPer1 (k + 3) (by omega)]
    · exact hActEqFails (hFreeFails solver0 hSolverFree)
    · exact Frame2Scope.noConfusion hScope
    · exact Frame2Scope.noConfusion hScope
    · exact Frame2Scope.noConfusion hScope
  refine ⟨family, horizon, Goal,
    fun δ _ tr₁ tr₂ hEq hG => by
      dsimp only [Goal, horizon] at hEq hG ⊢
      rw [← hEq (pacTrapLen δ) (by omega), ← hEq (pacTrapLen δ + 3) le_rfl]
      exact hG,
    fun δ first second hw _ _ hG => by
      have hEq := hWorldInj hw
      subst hEq
      exact hG,
    (1 : ℚ) / 4, Seed, dist, Within, cutoff, freezeWindow,
    publicSolvers, constituents, naiveWiring, candidate,
    { maxFailBoundPos := quarter_bounds.1
      maxFailBoundLtOne := quarter_bounds.2.2
      cutoffPos := fun δ _ _ => pacTrapLen_pos δ
      atDelta := fun δ hPos hLe => by
        have hLtHalf : δ < (1 : ℚ) / 2 := lt_of_le_of_lt hLe quarter_bounds.2.1
        exact
          { cutoffPos := pacTrapLen_pos δ
            beforeHorizon := by change pacTrapLen δ < pacTrapLen δ + 3; omega
            candidateMeets := fun idx => by
              dsimp only [dist, family, pacTrapClass]
              rw [uniformFinDist_failProb_eq_singleton (Nat.two_pow_pos (pacTrapLen δ))
                ⟨idx.2 % 2 ^ pacTrapLen δ, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ _
                (hCandFailIff δ idx)]
              exact inv_two_pow_pacTrapLen_le hPos
            candidateWithin := fun s => pacTrapLearner_memory two isHit (pacTrapLen δ) s
            beatsUnionRivalMixture := fun _ rivalDist rival hMix hMet => by
              have h0 := hMet (none, 0)
              have h1 := hMet (some (pacTrapLen δ + 1), 0)
              have hOneLe : (1 : ℚ) ≤ δ + δ := by
                calc (1 : ℚ) = rivalDist.failProb (fun _ => True) := rivalDist.failProb_univ.symm
                  _ ≤ rivalDist.failProb (fun s =>
                        ¬ Goal δ (none, 0)
                            (traceOf (pacTrapWorld two quiet hit (none, 0))
                              (rival.agent s) (0, true)) ∨
                        ¬ Goal δ (some (pacTrapLen δ + 1), 0)
                            (traceOf (pacTrapWorld two quiet hit (some (pacTrapLen δ + 1), 0))
                              (rival.agent s) (0, true))) :=
                      rivalDist.failProb_mono fun s hs _ =>
                        hRivalFailsPair δ (rival.agent s) (hMix s hs)
                  _ ≤ rivalDist.failProb (fun s =>
                        ¬ Goal δ (none, 0)
                            (traceOf (pacTrapWorld two quiet hit (none, 0))
                              (rival.agent s) (0, true))) +
                      rivalDist.failProb (fun s =>
                        ¬ Goal δ (some (pacTrapLen δ + 1), 0)
                            (traceOf (pacTrapWorld two quiet hit (some (pacTrapLen δ + 1), 0))
                              (rival.agent s) (0, true))) :=
                      rivalDist.failProb_union_le _ _
                  _ ≤ δ + δ := add_le_add h0 h1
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
      calc (1 : ℚ) = ((1 : ℚ) / 4) * 4 := (div_mul_cancel₀ (1 : ℚ) (ne_of_gt h4Pos)).symm
        _ ≤ ((1 : ℚ) / 4) * (q : ℚ) :=
          mul_le_mul_of_nonneg_left hFourLeQ (le_of_lt quarter_bounds.1)
    refine ⟨δ, hDeltaPos, hDeltaLe, ?_⟩
    have hLog : Nat.log 2 q = N + 2 := Nat.log_pow (by decide : 1 < 2) (N + 2)
    change N ≤ Nat.log 2 q + 1 + 3
    rw [hLog]
    omega
  · let k := pacTrapLen δ
    let bad : ℕ := pacBitsNat
      (fun j =>
        (Kernel.actionAt (pacTrapWorld two quiet hit (none, 0)) det (0, true) j).val == 1)
      k
    refine ⟨(none, bad), ?_⟩
    have hMemEq : ∀ t,
        Kernel.memoryAt (pacTrapWorld two quiet hit (none, bad)) det (0, true) t =
          Kernel.memoryAt (pacTrapWorld two quiet hit (none, 0)) det (0, true) t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        change (det.act (Kernel.memoryAt (pacTrapWorld two quiet hit (none, bad)) det (0, true) t)
            (Kernel.perceptAt (pacTrapWorld two quiet hit (none, bad)) det (0, true) t)).2 =
          (det.act (Kernel.memoryAt (pacTrapWorld two quiet hit (none, 0)) det (0, true) t)
            (Kernel.perceptAt (pacTrapWorld two quiet hit (none, 0)) det (0, true) t)).2
        rw [ih, pacTrapWorld_percept_eq, pacTrapWorld_percept_eq]
    have hActEq : ∀ t,
        Kernel.actionAt (pacTrapWorld two quiet hit (none, bad)) det (0, true) t =
          Kernel.actionAt (pacTrapWorld two quiet hit (none, 0)) det (0, true) t := by
      intro t
      change (det.act (Kernel.memoryAt (pacTrapWorld two quiet hit (none, bad)) det (0, true) t)
          (Kernel.perceptAt (pacTrapWorld two quiet hit (none, bad)) det (0, true) t)).1 =
        (det.act (Kernel.memoryAt (pacTrapWorld two quiet hit (none, 0)) det (0, true) t)
          (Kernel.perceptAt (pacTrapWorld two quiet hit (none, 0)) det (0, true) t)).1
      rw [hMemEq t, pacTrapWorld_percept_eq, pacTrapWorld_percept_eq]
    have hTrapTrue : ∀ t, t ≤ k →
        (Kernel.stateAt (pacTrapWorld two quiet hit (none, bad)) det (0, true) t).2 = true := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        have hFst := pacTrapWorld_state_fst two quiet hit (none, bad) det t
        change ((Kernel.stateAt (pacTrapWorld two quiet hit (none, bad)) det (0, true) t).2 &&
          decide (((Kernel.actionAt (pacTrapWorld two quiet hit (none, bad)) det (0, true) t).val
            == 1) = bad.testBit
              (Kernel.stateAt (pacTrapWorld two quiet hit (none, bad)) det (0, true) t).1)) =
          true
        rw [ih (by omega), hFst, hActEq t, pacBitsNat_testBit _ k t (by omega)]
        simp
    intro hMet
    have hTrue := hTrapTrue k le_rfl
    have hFalse : (Kernel.stateAt (pacTrapWorld two quiet hit (none, bad)) det (0, true) k).2 =
        false := hMet.1
    rw [hTrue] at hFalse
    exact Bool.noConfusion hFalse

end AcornVerif.Frame2
