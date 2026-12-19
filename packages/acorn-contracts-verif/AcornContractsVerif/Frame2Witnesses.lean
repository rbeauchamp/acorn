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

private theorem kernelLoop_step {iface : Interface} (w : Kernel.World iface)
    (a : Kernel.Agent iface) (s : w.State) (t : ℕ) :
    Kernel.loop w a s (t + 1) =
      let p := Kernel.loop w a s t
      let r := a.act p.2 (w.percept p.1)
      (w.step p.1 r.1, r.2) := rfl

private theorem kernelStateAt_step {iface : Interface} (w : Kernel.World iface)
    (a : Kernel.Agent iface) (s : w.State) (t : ℕ) :
    Kernel.stateAt w a s (t + 1) =
      w.step (Kernel.stateAt w a s t) (Kernel.actionAt w a s t) := rfl

private theorem kernelMemoryAt_step {iface : Interface} (w : Kernel.World iface)
    (a : Kernel.Agent iface) (s : w.State) (t : ℕ) :
    Kernel.memoryAt w a s (t + 1) =
      (a.act (Kernel.memoryAt w a s t) (Kernel.perceptAt w a s t)).2 := rfl

private theorem kernelActionAt_of_loop {iface : Interface} {w : Kernel.World iface}
    {a : Kernel.Agent iface} {s : w.State} {t : ℕ} {st : w.State} {m : a.Memory}
    (h : Kernel.loop w a s t = (st, m)) :
    Kernel.actionAt w a s t = (a.act m (w.percept st)).1 := by
  unfold Kernel.actionAt Kernel.memoryAt Kernel.perceptAt Kernel.stateAt
  rw [h]

private theorem twoPhaseSwitch_state5_snd {iface : Interface} (quiet hit : Percept iface)
    (secret : Bool) (a : Kernel.Agent iface) :
    (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) a (0, false) 5).2 =
      decide ((Kernel.actionAt (twoPhaseSwitchWorld quiet hit secret) a (0, false) 4).val =
        if secret then 1 else 0) := by
  have h4 := (twoPhaseSwitch_state_even quiet hit secret a).2
  rw [show Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) a (0, false) 5 =
      (twoPhaseSwitchWorld quiet hit secret).step
        (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) a (0, false) 4)
        (Kernel.actionAt (twoPhaseSwitchWorld quiet hit secret) a (0, false) 4) from
    kernelStateAt_step _ _ _ 4, h4]
  cases secret <;> rfl

private theorem constActionAgent_twoPhase_state5 {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface) (secret b : Bool) :
    (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) (constActionAgent two b)
      (0, false) 5).2 = (b == secret) := by
  rw [twoPhaseSwitch_state5_snd]
  have hAct : Kernel.actionAt (twoPhaseSwitchWorld quiet hit secret)
      (constActionAgent two b) (0, false) 4 = bitAct two b := rfl
  rw [hAct]
  cases secret <;> cases b <;> rfl

private theorem twoBitSwitchLearner_twoPhase_state5 {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (isHit : Percept iface → Bool) (quietFalse : isHit quiet = false)
    (hitTrue : isHit hit = true) (secret : Bool) :
    (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret)
      (twoBitSwitchLearner two isHit) (0, false) 5).2 = true := by
  set w := twoPhaseSwitchWorld quiet hit secret
  set a := twoBitSwitchLearner two isHit
  have h1 : Kernel.loop w a (0, false) 1 = ((1, false), (true, false)) := rfl
  have h2 : Kernel.loop w a (0, false) 2 = ((2, false), (false, true)) := by
    rw [show Kernel.loop w a (0, false) 2 =
        let p := Kernel.loop w a (0, false) 1
        let r := a.act p.2 (w.percept p.1)
        (w.step p.1 r.1, r.2) from kernelLoop_step w a (0, false) 1, h1]
    simp only [w, a, twoPhaseSwitchWorld, twoBitSwitchLearner, Bool.false_eq_true, ↓reduceIte,
      quietFalse]
    rfl
  have h3 : Kernel.loop w a (0, false) 3 = ((3, secret), (true, true)) := by
    rw [show Kernel.loop w a (0, false) 3 =
        let p := Kernel.loop w a (0, false) 2
        let r := a.act p.2 (w.percept p.1)
        (w.step p.1 r.1, r.2) from kernelLoop_step w a (0, false) 2, h2]
    cases secret <;> rfl
  have h4 : Kernel.loop w a (0, false) 4 = ((4, false), (false, secret)) := by
    rw [show Kernel.loop w a (0, false) 4 =
        let p := Kernel.loop w a (0, false) 3
        let r := a.act p.2 (w.percept p.1)
        (w.step p.1 r.1, r.2) from kernelLoop_step w a (0, false) 3, h3]
    cases secret
    · simp only [w, a, twoPhaseSwitchWorld, twoBitSwitchLearner, Bool.false_eq_true, ↓reduceIte,
        quietFalse]
      rfl
    · simp only [w, a, twoPhaseSwitchWorld, twoBitSwitchLearner, ↓reduceIte, hitTrue]
      rfl
  have h5 : Kernel.loop w a (0, false) 5 = ((5, true), (true, secret)) := by
    rw [show Kernel.loop w a (0, false) 5 =
        let p := Kernel.loop w a (0, false) 4
        let r := a.act p.2 (w.percept p.1)
        (w.step p.1 r.1, r.2) from kernelLoop_step w a (0, false) 4, h4]
    cases secret <;> rfl
  unfold Kernel.stateAt
  rw [h5]

private theorem twoPhaseSwitch_index_eq {iface : Interface} (quiet hit : Percept iface)
    {first second : Bool}
    (hw : twoPhaseSwitchWorld quiet hit first = twoPhaseSwitchWorld quiet hit second) :
    first = second := by
  cases first <;> cases second
  · rfl
  · exfalso
    have hStep : (twoPhaseSwitchWorld quiet hit false).step =
        (twoPhaseSwitchWorld quiet hit true).step := eq_of_heq (world_step_heq hw)
    exact Bool.noConfusion
      (congrArg Prod.snd (congrFun (congrFun hStep (2, false)) ⟨0, iface.actions.positive⟩))
  · exfalso
    have hStep : (twoPhaseSwitchWorld quiet hit true).step =
        (twoPhaseSwitchWorld quiet hit false).step := eq_of_heq (world_step_heq hw)
    exact Bool.noConfusion
      (congrArg Prod.snd (congrFun (congrFun hStep (2, false)) ⟨0, iface.actions.positive⟩))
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
    have hk : k = 2 := Nat.le_antisymm hle hwin
    subst hk
    change (twoPhaseSwitchWorld quiet hit false).percept
        (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 4) =
      (twoPhaseSwitchWorld quiet hit true).percept
        (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 4)
    rw [hS4F, hS4T]
  rw [twoPhaseSwitch_state5_snd] at hFalse hTrue
  rw [← hAct4] at hTrue
  have h0 : (Kernel.actionAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 4).val = 0 :=
    of_decide_eq_true hFalse
  have h1 : (Kernel.actionAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 4).val = 1 :=
    of_decide_eq_true hTrue
  exact Nat.noConfusion (h0.symm.trans h1)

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
  rw [twoPhaseSwitch_state5_snd, hActF] at hFalse
  rw [twoPhaseSwitch_state5_snd, hActT] at hTrue
  have h0 : (rule quiet).val = 0 := of_decide_eq_true hFalse
  have h1 : (rule quiet).val = 1 := of_decide_eq_true hTrue
  exact Nat.noConfusion (h0.symm.trans h1)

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
      candidateMeets := fun _ secret =>
        twoBitSwitchLearner_twoPhase_state5 two quiet hit isHit quietFalse hitTrue secret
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

private theorem compConstituents_true {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (isHit : Percept iface → Bool) :
    (compConstituents two isHit).agent true = quietOneHitZeroAgent two isHit := rfl

private theorem compConstituents_false {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (isHit : Percept iface → Bool) :
    (compConstituents two isHit).agent false = constActionAgent two true := rfl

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
  have hActVal : (Kernel.actionAt (twoPhaseSwitchWorld quiet hit false)
      ((compConstituents two isHit).agent c) (0, false) 4).val = 1 := by
    unfold Kernel.actionAt Kernel.perceptAt
    rw [hS4]
    cases c
    · rfl
    · rw [compConstituents_true]
      simp only [quietOneHitZeroAgent, twoPhaseSwitchWorld, bitAct,
        Bool.false_eq_true, ↓reduceIte, quietFalse]
      rfl
  change (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false)
    ((compConstituents two isHit).agent c) (0, false) 5).2 = true at hMet
  rw [twoPhaseSwitch_state5_snd, hActVal] at hMet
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
  have hL : Kernel.actionAt (twoPhaseSwitchWorld quiet hit true)
      ((compConstituents two isHit).agent false) (0, false) 3 = bitAct two true := rfl
  have hS2 := (twoPhaseSwitch_state_even quiet hit true
    ((compConstituents two isHit).agent true)).1
  have hAct2 : Kernel.actionAt (twoPhaseSwitchWorld quiet hit true)
      ((compConstituents two isHit).agent true) (0, false) 2 = bitAct two true := by
    unfold Kernel.actionAt Kernel.perceptAt
    rw [hS2, compConstituents_true]
    simp only [quietOneHitZeroAgent, twoPhaseSwitchWorld,
      Bool.false_eq_true, ↓reduceIte, quietFalse]
    rfl
  have hS3 : Kernel.stateAt (twoPhaseSwitchWorld quiet hit true)
      ((compConstituents two isHit).agent true) (0, false) 3 = (3, true) := by
    rw [show Kernel.stateAt (twoPhaseSwitchWorld quiet hit true)
        ((compConstituents two isHit).agent true) (0, false) 3 =
        (twoPhaseSwitchWorld quiet hit true).step
          (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true)
            ((compConstituents two isHit).agent true) (0, false) 2)
          (Kernel.actionAt (twoPhaseSwitchWorld quiet hit true)
            ((compConstituents two isHit).agent true) (0, false) 2) from
      kernelStateAt_step _ _ _ 2, hS2, hAct2]
    rfl
  have hR : Kernel.actionAt (twoPhaseSwitchWorld quiet hit true)
      ((compConstituents two isHit).agent true) (0, false) 3 = bitAct two false := by
    unfold Kernel.actionAt Kernel.perceptAt
    rw [hS3, compConstituents_true]
    simp only [quietOneHitZeroAgent, twoPhaseSwitchWorld, ↓reduceIte, hitTrue]
    rfl
  rw [hL, hR] at hEq
  exact Nat.noConfusion (congrArg Fin.val hEq)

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
    cases b1 <;> cases b2 <;> first | rfl | exact Nat.noConfusion hVal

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
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · rw [h0, Nat.add_mod, h0]
      rfl
    · rw [h1, Nat.add_mod, h1]
      rfl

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
    exact Nat.noConfusion (congrArg Fin.val hEq)
  · refine ⟨alt0, hAltMem, true, 1, Nat.le_trans (by decide : 1 ≤ 3) hHor, Or.inr ?_⟩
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
    rw [hSubF, hSubT, compConstituents_false, compConstituents_true] at hEq
    have hVal := congrArg Fin.val hEq
    simp only [pairToggleWiring, alt0, Kernel.actionAt, Kernel.memoryAt,
      Kernel.perceptAt, Kernel.stateAt, Kernel.loop, Kernel.interact, twoPhaseSwitchWorld,
      constActionAgent, quietOneHitZeroAgent, bitAct, (by decide : ¬ (0 = 2 ∨ 0 = 4)),
      Bool.false_eq_true, Bool.not_false, ↓reduceIte, quietFalse] at hVal
    exact Nat.noConfusion hVal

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
      candidateMeets := fun _ secret =>
        twoBitSwitchLearner_twoPhase_state5 two quiet hit isHit quietFalse hitTrue secret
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
  withinHorizon := fun _ _ hMin _ _ hEq => by
    rw [hEq 5 (Nat.le_trans (Nat.le_succ 5) hMin)]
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
  have hOneLe : (1 : ℚ) ≤ failBound + failBound :=
    le_trans (le_of_eq rivalDist.failProb_univ.symm)
      (le_trans
        (rivalDist.failProb_mono fun s hs _ =>
          Exists.elim (hFail s hs) fun idx hIdxFail =>
            match idx, hIdxFail with
            | false, h => Or.inl h
            | true, h => Or.inr h)
        (le_trans (rivalDist.failProb_union_le
          (fun s => ¬ (twoPhaseHitTask quiet hit).Goal false
            (traceOf (twoPhaseSwitchWorld quiet hit false) (rival.agent s) (0, false)))
          (fun s => ¬ (twoPhaseHitTask quiet hit).Goal true
            (traceOf (twoPhaseSwitchWorld quiet hit true) (rival.agent s) (0, false))))
          (add_le_add hF hT)))
  exact not_lt_of_ge hOneLe (add_halves (1 : ℚ) ▸ add_lt_add hHalf hHalf)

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
  have hDetMeets : DeterministicMeets (twoPhaseHitTask quiet hit) candidate := fun _ secret =>
    twoBitSwitchLearner_twoPhase_state5 two quiet hit isHit quietFalse hitTrue secret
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
        have hOneLe : (1 : ℚ) ≤ (1 : ℚ) / 4 :=
          le_trans (le_of_eq rivalDist.failProb_univ.symm)
            (le_trans
              (rivalDist.failProb_mono fun s hs _ =>
                Exists.elim (hMix s hs) fun c hEq =>
                  hEq.symm ▸ compConstituents_fail_false two quiet hit isHit quietFalse c)
              hFailProb)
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
        dsimp only [spec, twoPhaseRegretSpec, traceOf]
        rw [unitSeedDist_expect]
        simp only [hMet, ↓reduceIte, le_rfl]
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
        have hMet :=
          twoBitSwitchLearner_twoPhase_state5 two quiet hit isHit quietFalse hitTrue secret
        dsimp only [spec, twoPhaseRegretSpec, traceOf, candidate]
        rw [unitSeedDist_expect]
        simp only [hMet, ↓reduceIte, le_rfl]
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
        have hB0 : (spec.upTo 6).bound 6 = 0 := by
          dsimp only [spec, twoPhaseRegretSpec, ExpectedRegretSpec.upTo]
          exact ite_eq_left ⟨le_rfl, le_rfl⟩
        have hOneLe : (1 : ℚ) ≤ 0 :=
          le_trans (le_of_eq (rivalDist.expect_const 1).symm)
            (le_trans
              (rivalDist.expect_mono fun s hs => by
                obtain ⟨c, hEq⟩ := hMix s hs
                have hFail := compConstituents_fail_false two quiet hit isHit quietFalse c
                have hFalse : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false)
                    (cover.agent s) (0, false) 5).2 = false :=
                  hEq.symm ▸ Bool.eq_false_iff.mpr hFail
                dsimp only [spec, twoPhaseRegretSpec, ExpectedRegretSpec.upTo, traceOf]
                rw [ite_eq_left ⟨le_rfl, le_rfl⟩]
                simp only [hFalse, Bool.false_eq_true, ↓reduceIte, le_rfl])
              (hB0 ▸ hBound))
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
  have hExp : ∀ secret h,
      uniformBoolDist.expect (fun b => spec.regret secret h
        (traceOf (twoPhaseSwitchWorld quiet hit secret) (fairCoin.agent b) (0, false))) =
        (1 : ℚ) / 2 := by
    intro secret h
    rw [uniformBoolDist_expect]
    dsimp only [spec, twoPhaseRegretSpec, traceOf, fairCoin]
    simp only [constActionAgent_twoPhase_state5 two quiet hit secret false,
      constActionAgent_twoPhase_state5 two quiet hit secret true]
    cases secret
    · simp only [beq_self_eq_true, (by decide : (true == false) = false),
        Bool.false_eq_true, ↓reduceIte]
      rw [mul_zero, zero_add, mul_one]
    · simp only [(by decide : (false == true) = false), beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte]
      rw [mul_one, mul_zero, add_zero]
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
  refine res.beatsExperienceFree Bool uniformBoolDist fairCoin (fun b _ => hFree b) ?_
  intro secret
  let Bad : Bool → Prop := fun s =>
    ¬ (twoPhaseHitTask quiet hit).Goal secret
      (traceOf (twoPhaseSwitchWorld quiet hit secret) (fairCoin.agent s) (0, false))
  have hBad : Bad (!secret) := by
    intro hGoal
    have hS := constActionAgent_twoPhase_state5 two quiet hit secret (!secret)
    change (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret)
      (constActionAgent two (!secret)) (0, false) 5).2 = true at hGoal
    rw [hS] at hGoal
    cases secret <;> exact Bool.noConfusion hGoal
  have hGood : ¬ Bad (!(!secret)) := by
    intro hNot
    apply hNot
    have hS := constActionAgent_twoPhase_state5 two quiet hit secret secret
    change (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret)
      (constActionAgent two (!(!secret))) (0, false) 5).2 = true
    cases secret <;> exact hS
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
      (traceOf (twoPhaseSwitchWorld quiet hit false) (halfFail.agent false) (0, false)) :=
    twoBitSwitchLearner_twoPhase_state5 two quiet hit isHit quietFalse hitTrue false
  have hGoodT : (twoPhaseHitTask quiet hit).Goal true
      (traceOf (twoPhaseSwitchWorld quiet hit true) (halfFail.agent false) (0, false)) :=
    twoBitSwitchLearner_twoPhase_state5 two quiet hit isHit quietFalse hitTrue true
  have hConstF : (twoPhaseHitTask quiet hit).Goal false
      (traceOf (twoPhaseSwitchWorld quiet hit false) (halfFail.agent true) (0, false)) :=
    constActionAgent_twoPhase_state5 two quiet hit false false
  have hBadT : ¬ (twoPhaseHitTask quiet hit).Goal true
      (traceOf (twoPhaseSwitchWorld quiet hit true) (halfFail.agent true) (0, false)) := fun h =>
    Bool.noConfusion ((constActionAgent_twoPhase_state5 two quiet hit true false).symm.trans h)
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
        rw [hEq 5 (Nat.le_trans (by decide : 5 ≤ 6) hMin)]
      bound := fun _ => (1 : ℚ) / 2
      sameWorld := fun first second hw _ _ _ => by
        have hEq := twoPhaseSwitch_index_eq quiet hit hw
        subst hEq
        rfl }
  let halfFail : SeededAgent Bool iface :=
    ⟨fun s => if s then constActionAgent two false else twoBitSwitchLearner two isHit⟩
  have hGoodT : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true)
      (halfFail.agent false) (0, false) 5).2 = true :=
    twoBitSwitchLearner_twoPhase_state5 two quiet hit isHit quietFalse hitTrue true
  have hBadT : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true)
      (halfFail.agent true) (0, false) 5).2 = false :=
    constActionAgent_twoPhase_state5 two quiet hit true false
  have hExp : spec.dist.expect (fun s => spec.regret true 6
      (traceOf (twoPhaseSwitchWorld quiet hit true) (halfFail.agent s) (0, false))) = 1 := by
    change uniformBoolDist.expect (fun s => spec.regret true 6
      (traceOf (twoPhaseSwitchWorld quiet hit true) (halfFail.agent s) (0, false))) = 1
    rw [uniformBoolDist_expect]
    simp only [spec, traceOf, hGoodT, hBadT, Bool.false_eq_true, ↓reduceIte]
    rw [mul_zero, zero_add]
    exact div_mul_cancel₀ (1 : ℚ) (ne_of_gt two_pos_rat)
  refine ⟨spec, halfFail, rfl,
    by simp only [spec, traceOf, hGoodT, ↓reduceIte], hExp, fun hMeets => ?_⟩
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
      have hEval := congrArg Prod.snd
        (congrFun (congrFun hStep (0, false)) ⟨s1.val, Nat.lt_of_lt_of_le s1.isLt three⟩)
      dsimp only [unionMixWorld] at hEval
      exact congrArg Sum.inl (Fin.ext (of_decide_eq_true (hEval.symm.trans (decide_eq_true rfl))))
    | inr c2 =>
      have hEval := congrArg Prod.snd
        (congrFun (congrFun hStep (0, false)) ⟨s1.val, Nat.lt_of_lt_of_le s1.isLt three⟩)
      dsimp only [unionMixWorld] at hEval
      exact Bool.noConfusion ((decide_eq_true rfl).symm.trans hEval)
  | inr c1 =>
    cases second with
    | inl s2 =>
      have hEval := congrArg Prod.snd
        (congrFun (congrFun hStep (0, false)) ⟨s2.val, Nat.lt_of_lt_of_le s2.isLt three⟩)
      dsimp only [unionMixWorld] at hEval
      exact Bool.noConfusion (hEval.trans (decide_eq_true rfl))
    | inr c2 =>
      have hEval := congrArg Prod.snd
        (congrFun (congrFun hStep (3, false)) ⟨c1.val, Nat.lt_of_lt_of_le c1.isLt three⟩)
      dsimp only [unionMixWorld] at hEval
      exact congrArg Sum.inr (Fin.ext (of_decide_eq_true (hEval.symm.trans (decide_eq_true rfl))))

private def unionMixRewardOnlyLearner {iface : Interface} (three : 3 ≤ iface.actions.word.toNat)
    (rewardHit : Binary32 → Bool) : Kernel.Agent iface where
  Memory := Fin 4 × Fin 3
  initial := (⟨0, Nat.zero_lt_succ 3⟩, ⟨2, by decide⟩)
  act mem p :=
    match mem.1.val with
    | 0 => (⟨0, Nat.lt_of_lt_of_le (by decide) three⟩, (⟨1, by decide⟩, ⟨2, by decide⟩))
    | 1 =>
      (⟨1, Nat.lt_of_lt_of_le (by decide) three⟩,
        (⟨2, by decide⟩, if rewardHit p.reward then ⟨0, by decide⟩ else ⟨2, by decide⟩))
    | 2 =>
      let tgt : Fin 3 :=
        if mem.2.val = 0 then ⟨0, by decide⟩
        else if rewardHit p.reward then ⟨1, by decide⟩
        else ⟨2, by decide⟩
      (⟨0, Nat.lt_of_lt_of_le (by decide) three⟩, (⟨3, by decide⟩, tgt))
    | _ => (⟨mem.2.val, Nat.lt_of_lt_of_le mem.2.isLt three⟩, mem)

private theorem unionMixRewardOnlyLearner_isRewardOnly {iface : Interface}
    (three : 3 ≤ iface.actions.word.toNat) (rewardHit : Binary32 → Bool)
    (family : WorldClass iface) :
    IsRewardOnly family (unionMixRewardOnlyLearner three rewardHit) :=
  signalOnly_isRewardOnly fun mem _ _ hRew _ _ _ => by
    dsimp only [unionMixRewardOnlyLearner]
    split
    · rfl
    · rw [hRew]
    · rw [hRew]
    · rfl

private def unionMixReactivePerceiver {iface : Interface} (three : 3 ≤ iface.actions.word.toNat)
    (readCue : Percept iface → Fin 3) : Kernel.Agent iface where
  Memory := Unit
  initial := ()
  act _ p := (⟨(readCue p).val, Nat.lt_of_lt_of_le (readCue p).isLt three⟩, ())

private theorem unionMixReactivePerceiver_isReactive {iface : Interface}
    (three : 3 ≤ iface.actions.word.toNat) (readCue : Percept iface → Fin 3) :
    IsReactive (unionMixReactivePerceiver three readCue) :=
  ⟨fun p => ⟨(readCue p).val, Nat.lt_of_lt_of_le (readCue p).isLt three⟩, fun _ _ => rfl⟩

private theorem unionMixRewardOnlyLearner_solves_inl {iface : Interface}
    (three : 3 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) (rewardHit : Binary32 → Bool)
    (hQuiet : rewardHit quiet.reward = false) (hHit : rewardHit hit.reward = true) (s : Fin 3) :
    (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s))
      (unionMixRewardOnlyLearner three rewardHit) (0, false) 4).2 = true := by
  set a := unionMixRewardOnlyLearner three rewardHit
  rcases s with ⟨sv, hs⟩
  match sv, hs with
  | 0, hs =>
    set w := unionMixWorld quiet hit cues (Sum.inl ⟨0, hs⟩)
    have h1 : Kernel.loop w a (0, false) 1 = ((1, true), (⟨1, by decide⟩, ⟨2, by decide⟩)) := rfl
    have h2 : Kernel.loop w a (0, false) 2 = ((2, false), (⟨2, by decide⟩, ⟨0, by decide⟩)) := by
      rw [kernelLoop_step w a (0, false) 1, h1]
      change ((2, false), ((⟨2, by decide⟩ : Fin 4),
        if rewardHit hit.reward = true then (⟨0, by decide⟩ : Fin 3) else ⟨2, by decide⟩)) = _
      rw [hHit]; rfl
    have h3 : Kernel.loop w a (0, false) 3 = ((3, false), (⟨3, by decide⟩, ⟨0, by decide⟩)) := by
      rw [kernelLoop_step w a (0, false) 2, h2]; rfl
    have h4 : Kernel.loop w a (0, false) 4 = ((4, true), (⟨3, by decide⟩, ⟨0, by decide⟩)) := by
      rw [kernelLoop_step w a (0, false) 3, h3]; rfl
    unfold Kernel.stateAt; rw [h4]
  | 1, hs =>
    set w := unionMixWorld quiet hit cues (Sum.inl ⟨1, hs⟩)
    have h1 : Kernel.loop w a (0, false) 1 = ((1, false), (⟨1, by decide⟩, ⟨2, by decide⟩)) := rfl
    have h2 : Kernel.loop w a (0, false) 2 = ((2, true), (⟨2, by decide⟩, ⟨2, by decide⟩)) := by
      rw [kernelLoop_step w a (0, false) 1, h1]
      change ((2, true), ((⟨2, by decide⟩ : Fin 4),
        if rewardHit quiet.reward = true then (⟨0, by decide⟩ : Fin 3) else ⟨2, by decide⟩)) = _
      rw [hQuiet]; rfl
    have h3 : Kernel.loop w a (0, false) 3 = ((3, false), (⟨3, by decide⟩, ⟨1, by decide⟩)) := by
      rw [kernelLoop_step w a (0, false) 2, h2]
      change ((3, false), ((⟨3, by decide⟩ : Fin 4),
        if rewardHit hit.reward = true then (⟨1, by decide⟩ : Fin 3) else ⟨2, by decide⟩)) = _
      rw [hHit]; rfl
    have h4 : Kernel.loop w a (0, false) 4 = ((4, true), (⟨3, by decide⟩, ⟨1, by decide⟩)) := by
      rw [kernelLoop_step w a (0, false) 3, h3]; rfl
    unfold Kernel.stateAt; rw [h4]
  | 2, hs =>
    set w := unionMixWorld quiet hit cues (Sum.inl ⟨2, hs⟩)
    have h1 : Kernel.loop w a (0, false) 1 = ((1, false), (⟨1, by decide⟩, ⟨2, by decide⟩)) := rfl
    have h2 : Kernel.loop w a (0, false) 2 = ((2, false), (⟨2, by decide⟩, ⟨2, by decide⟩)) := by
      rw [kernelLoop_step w a (0, false) 1, h1]
      change ((2, false), ((⟨2, by decide⟩ : Fin 4),
        if rewardHit quiet.reward = true then (⟨0, by decide⟩ : Fin 3) else ⟨2, by decide⟩)) = _
      rw [hQuiet]; rfl
    have h3 : Kernel.loop w a (0, false) 3 = ((3, false), (⟨3, by decide⟩, ⟨2, by decide⟩)) := by
      rw [kernelLoop_step w a (0, false) 2, h2]
      change ((3, false), ((⟨3, by decide⟩ : Fin 4),
        if rewardHit quiet.reward = true then (⟨1, by decide⟩ : Fin 3) else ⟨2, by decide⟩)) = _
      rw [hQuiet]; rfl
    have h4 : Kernel.loop w a (0, false) 4 = ((4, true), (⟨3, by decide⟩, ⟨2, by decide⟩)) := by
      rw [kernelLoop_step w a (0, false) 3, h3]; rfl
    unfold Kernel.stateAt; rw [h4]

private theorem unionMix_inl_stateAt_succ {iface : Interface} (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) (s : Fin 3) (agent : Kernel.Agent iface) (t : ℕ) :
    Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s)) agent (0, false) (t + 1) =
      let st := Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s)) agent (0, false) t
      let a := Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inl s)) agent (0, false) t
      if st.1 = 0 ∨ st.1 = 1 ∨ st.1 = 3 then
        (st.1 + 1, decide (a.val = s.val))
      else
        (st.1 + 1, false) := rfl

private theorem unionMix_inl_state3 {iface : Interface} (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) (s : Fin 3) (agent : Kernel.Agent iface) :
    Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s)) agent (0, false) 3 = (3, false) := by
  have h1 : (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s)) agent (0, false) 1).1 = 1 :=
    rfl
  have h2 : (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s))
      agent (0, false) 2).1 = 2 := by
    have hStep := congrArg Prod.fst (unionMix_inl_stateAt_succ quiet hit cues s agent 1)
    dsimp only at hStep
    rw [h1] at hStep
    exact hStep
  have hStep := unionMix_inl_stateAt_succ quiet hit cues s agent 2
  dsimp only at hStep
  rw [h2] at hStep
  exact hStep

private theorem unionMix_inr_state_le3 {iface : Interface} (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) (c : Fin 3) (agent : Kernel.Agent iface) :
    Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) agent (0, false) 0 = (0, false) ∧
    Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) agent (0, false) 1 = (1, false) ∧
    Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) agent (0, false) 2 = (2, false) ∧
    Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) agent (0, false) 3 = (3, false) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

private theorem unionMix_inr_stateAt_succ {iface : Interface} (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) (c : Fin 3) (agent : Kernel.Agent iface) (t : ℕ) :
    Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) agent (0, false) (t + 1) =
      let st := Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) agent (0, false) t
      let a := Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inr c)) agent (0, false) t
      if st.1 = 3 then (4, decide (a.val = c.val)) else (st.1 + 1, false) := rfl

private theorem unionMixReactivePerceiver_solves_inr {iface : Interface}
    (three : 3 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) (readCue : Percept iface → Fin 3)
    (hRead : ∀ c, readCue (cues c) = c) (c : Fin 3) :
    (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c))
      (unionMixReactivePerceiver three readCue) (0, false) 4).2 = true := by
  let a := unionMixReactivePerceiver three readCue
  have hS3 := (unionMix_inr_state_le3 quiet hit cues c a).2.2.2
  have hA3 : (Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inr c)) a (0, false) 3).val =
      c.val := by
    unfold Kernel.actionAt Kernel.perceptAt
    rw [hS3]
    exact congrArg Fin.val (hRead c)
  have hStep := congrArg Prod.snd (unionMix_inr_stateAt_succ quiet hit cues c a 3)
  dsimp only at hStep
  rw [hS3, hA3] at hStep
  exact hStep.trans (decide_eq_true rfl)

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
    have hMem1 :
        Kernel.memoryAt (unionMixWorld quiet hit cues (Sum.inl ⟨0, by decide⟩))
          rival (0, false) 1 =
        Kernel.memoryAt (unionMixWorld quiet hit cues (Sum.inl s)) rival (0, false) 1 :=
      (kernelMemoryAt_step _ _ _ 0).trans (kernelMemoryAt_step _ _ _ 0).symm
    have hEq := (frozen (Sum.inl ⟨0, by decide⟩)).actionAt_eq_of_recent_eq
      (w₂ := unionMixWorld quiet hit cues (Sum.inl s)) (s₂ := (0, false))
      (later := 2) hMem1 fun k hle hwin => by
        have hk2 : k = 2 := Nat.le_antisymm hle hwin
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
    rw [show Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s)) rival (0, false) 4 =
        (unionMixWorld quiet hit cues (Sum.inl s)).step
          (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s)) rival (0, false) 3)
          (Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inl s)) rival (0, false) 3) from
      kernelStateAt_step _ _ _ 3, unionMix_inl_state3, hActEq s]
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
    | n + 4 => exact False.elim (Nat.not_lt_of_ge hk (Nat.lt_of_lt_of_le (by decide : 3 < 4)
        (Nat.le_add_left 4 n)))
  have hEval : ∀ c : Fin 3,
      (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) rival (0, false) 4).2 =
        decide ((Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inr ⟨0, by decide⟩))
          shadow (0, false) 3).val = c.val) := by
    intro c
    have hT := (hTrace (Sum.inr c) 4).1
    dsimp only [unionMixClass] at hT
    rw [hT, show Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) shadow (0, false) 4 =
        (unionMixWorld quiet hit cues (Sum.inr c)).step
          (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) shadow (0, false) 3)
          (Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inr c)) shadow (0, false) 3) from
      kernelStateAt_step _ _ _ 3, (unionMix_inr_state_le3 quiet hit cues c shadow).2.2.2, hActEq c]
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
          publicSolvers constituents naiveWiring coinFlip :=
  let family := unionMixClass quiet hit cues
  let spec : ExpectedRegretSpec Bool iface family :=
    { dist := uniformBoolDist
      regret := fun _ _ tr => if (tr 4).1.2 then 0 else 1
      regretNonneg := fun _ _ tr => by cases (tr 4).1.2 <;> [exact zero_le_one; exact le_rfl]
      minHorizon := 4
      withinHorizon := fun _ _ hMin _ _ hEq => by rw [hEq 4 hMin]
      bound := fun _ => (1 : ℚ) / 2
      sameWorld := fun _ _ hw _ _ _ => by
        have hEq := unionMix_index_eq three quiet hit cues hw; subst hEq; rfl }
  let coinFlip : SeededAgent Bool iface :=
    ⟨fun b => if b then unionMixReactivePerceiver three readCue
      else unionMixRewardOnlyLearner three rewardHit⟩
  have hMeets : MeetsExpectedRegret (spec.upTo 4) coinFlip :=
    (meetsExpectedRegret_upTo_iff _ _ _).mpr fun idx h hMin hLe => by
      have hEq4 : h = 4 := Nat.le_antisymm hLe hMin
      subst hEq4
      change uniformBoolDist.expect (fun b =>
        if (Kernel.stateAt (unionMixWorld quiet hit cues idx) (coinFlip.agent b) (0, false) 4).2
        then (0 : ℚ) else 1) ≤ (1 : ℚ) / 2
      rw [uniformBoolDist_expect]
      cases idx with
      | inl s =>
        change (1 : ℚ) / 2 *
            (if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s))
              (unionMixRewardOnlyLearner three rewardHit) (0, false) 4).2 then (0 : ℚ) else 1) +
          (1 : ℚ) / 2 *
            (if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s))
              (unionMixReactivePerceiver three readCue) (0, false) 4).2 then (0 : ℚ) else 1) ≤
          (1 : ℚ) / 2
        rw [unionMixRewardOnlyLearner_solves_inl three quiet hit cues rewardHit hQuiet hHit s]
        exact half_zero_plus_half_bool_le _
      | inr c =>
        change (1 : ℚ) / 2 *
            (if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c))
              (unionMixRewardOnlyLearner three rewardHit) (0, false) 4).2 then (0 : ℚ) else 1) +
          (1 : ℚ) / 2 *
            (if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c))
              (unionMixReactivePerceiver three readCue) (0, false) 4).2 then (0 : ℚ) else 1) ≤
          (1 : ℚ) / 2
        rw [unionMixReactivePerceiver_solves_inr three quiet hit cues readCue hRead c]
        exact half_bool_plus_half_zero_le _
  have hFrozFail : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededAgent RivalSeed iface),
      (∀ s ∈ rivalDist.support, FreezesWithRecentWindowOnClass family (rival.agent s) 1 0) →
      ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival :=
    fun _ rivalDist rival hFroz hMet => by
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
      ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival :=
    fun _ rivalDist rival hBlind hMet => by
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
  ⟨family, spec, coinFlip, le_rfl, hMeets,
    fun _ d r hFree =>
      hFrozFail _ d r fun s hs => (hFree s hs).freezesWithRecentWindowOnClass family 1 0,
    fun _ d r hReact =>
      hFrozFail _ d r fun s hs => (hReact s hs).freezesWithRecentWindowOnClass family 1 0,
    hRewFail, hFrozFail,
    fun _ _ _ _ _ res => res.refuses_unionRivalMixture fun
      | false, _ => Or.inr (Or.inr (Or.inl ⟨rfl,
          unionMixRewardOnlyLearner_isRewardOnly three rewardHit family⟩))
      | true, _ => Or.inr (Or.inl (unionMixReactivePerceiver_isReactive three readCue))⟩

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
          publicSolvers constituents naiveWiring coinFlip :=
  let family := unionMixClass quiet hit cues
  let spec : HighProbSpec Bool iface family :=
    { dist := uniformBoolDist
      horizon := 4
      failBound := (1 : ℚ) / 2
      failBoundPos := half_bounds.1
      failBoundLtOne := half_bounds.2
      Goal := fun _ tr => (tr 4).1.2 = true
      withinHorizon := fun _ _ _ hEq h => by rw [← hEq 4 le_rfl]; exact h
      sameWorld := fun _ _ hw _ _ h => by
        have hEq := unionMix_index_eq three quiet hit cues hw; subst hEq; exact h }
  let coinFlip : SeededAgent Bool iface :=
    ⟨fun b => if b then unionMixReactivePerceiver three readCue
      else unionMixRewardOnlyLearner three rewardHit⟩
  have hIndEq : ∀ (b : Bool),
      (letI := Classical.propDecidable
       if ¬ b = true then (1 : ℚ) else 0) = if b then 0 else 1 := fun
    | false => by let := Classical.propDecidable; exact ite_eq_left Bool.false_ne_true
    | true => by let := Classical.propDecidable; exact ite_eq_right (not_not.mpr rfl)
  have hMeets : MeetsHighProb spec coinFlip := fun idx => by
    change uniformBoolDist.failProb (fun b =>
      ¬ (Kernel.stateAt (unionMixWorld quiet hit cues idx)
          (coinFlip.agent b) (0, false) 4).2 = true) ≤ (1 : ℚ) / 2
    rw [uniformBoolDist.failProb_eq_expect_indicator, uniformBoolDist_expect, hIndEq, hIndEq]
    cases idx with
    | inl s =>
      change (1 : ℚ) / 2 *
          (if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s))
            (unionMixRewardOnlyLearner three rewardHit) (0, false) 4).2 then (0 : ℚ) else 1) +
        (1 : ℚ) / 2 *
          (if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s))
            (unionMixReactivePerceiver three readCue) (0, false) 4).2 then (0 : ℚ) else 1) ≤
        (1 : ℚ) / 2
      rw [unionMixRewardOnlyLearner_solves_inl three quiet hit cues rewardHit hQuiet hHit s]
      exact half_zero_plus_half_bool_le _
    | inr c =>
      change (1 : ℚ) / 2 *
          (if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c))
            (unionMixRewardOnlyLearner three rewardHit) (0, false) 4).2 then (0 : ℚ) else 1) +
        (1 : ℚ) / 2 *
          (if (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c))
            (unionMixReactivePerceiver three readCue) (0, false) 4).2 then (0 : ℚ) else 1) ≤
        (1 : ℚ) / 2
      rw [unionMixReactivePerceiver_solves_inr three quiet hit cues readCue hRead c]
      exact half_bool_plus_half_zero_le _
  have hFrozFail : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededAgent RivalSeed iface),
      (∀ s ∈ rivalDist.support, FreezesWithRecentWindowOnClass family (rival.agent s) 1 0) →
      ¬ MeetsHighProb (spec.withDist rivalDist) rival :=
    fun _ rivalDist rival hFroz hMet => by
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
        rw [hIndEq, hIndEq, hIndEq]
        exact unionMix_frozen1_sum_ge_two quiet hit cues (rival.agent s) (hFroz s hs)
      exact three_le_half_sum_impossible hSumGe h0 h1 h2
  have hRewFail : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededAgent RivalSeed iface),
      (∀ s ∈ rivalDist.support, IsRewardOnly family (rival.agent s)) →
      ¬ MeetsHighProb (spec.withDist rivalDist) rival :=
    fun _ rivalDist rival hBlind hMet => by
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
        rw [hIndEq, hIndEq, hIndEq]
        exact unionMix_rewardOnly_sum_ge_two quiet hit cues hCueFeedback (rival.agent s)
          (hBlind s hs)
      exact three_le_half_sum_impossible hSumGe h0 h1 h2
  ⟨family, spec, coinFlip, (by decide : 1 < 4), hMeets,
    fun _ d r hFree =>
      hFrozFail _ d r fun s hs => (hFree s hs).freezesWithRecentWindowOnClass family 1 0,
    fun _ d r hReact =>
      hFrozFail _ d r fun s hs => (hReact s hs).freezesWithRecentWindowOnClass family 1 0,
    hRewFail, hFrozFail,
    fun _ _ _ _ _ res => res.refuses_unionRivalMixture fun
      | false, _ => Or.inr (Or.inr (Or.inl ⟨rfl,
          unionMixRewardOnlyLearner_isRewardOnly three rewardHit family⟩))
      | true, _ => Or.inr (Or.inl (unionMixReactivePerceiver_isReactive three readCue))⟩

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
  have hEval := congrFun (congrFun hStep (false, false, false))
    ⟨3, Nat.lt_of_lt_of_le (by decide) four⟩
  have h1 := congrArg (fun x => x.2.1) hEval
  have h2 := congrArg (fun x => x.2.2) hEval
  have hDiv : decide (3 / 2 = 1) = true := by decide
  have hMod : decide (3 % 2 = 1) = true := by decide
  change decide (decide (3 / 2 = 1) = first.1) = decide (decide (3 / 2 = 1) = second.1) at h1
  change decide (decide (3 % 2 = 1) = first.2) = decide (decide (3 % 2 = 1) = second.2) at h2
  rw [hDiv] at h1
  rw [hMod] at h2
  rcases first with ⟨f0, f1⟩
  rcases second with ⟨s0, s1⟩
  exact Prod.ext
    (by cases f0 <;> cases s0 <;> first | rfl | exact Bool.noConfusion h1)
    (by cases f1 <;> cases s1 <;> first | rfl | exact Bool.noConfusion h2)

private def jointChanConstAgent {iface : Interface} (four : 4 ≤ iface.actions.word.toNat)
    (b0 b1 : Bool) : Kernel.Agent iface where
  Memory := Unit
  initial := ()
  act _ _ := (⟨(if b0 then 2 else 0) + (if b1 then 1 else 0),
    Nat.lt_of_lt_of_le (by cases b0 <;> cases b1 <;> decide) four⟩, ())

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
  ⟨(if acts 0 then 2 else 0) + (if acts 1 then 1 else 0),
    Nat.lt_of_lt_of_le (by cases acts 0 <;> cases acts 1 <;> decide) four⟩

private theorem jointChan_actProj_combine {iface : Interface} (four : 4 ≤ iface.actions.word.toNat)
    (j : Fin 2) (acts : Fin 2 → Bool) :
    jointChanActProj j (jointChanCombine four acts) = acts j := by
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ => exact rawBits_div2 (acts 0) (acts 1)
  | 1, _ => exact rawBits_mod2 (acts 0) (acts 1)

private theorem jointChan_const_step1 {iface : Interface}
    (four : 4 ≤ iface.actions.word.toNat) (quiet : Percept iface)
    (b0 b1 a0 a1 : Bool) :
    Kernel.stateAt (jointChanWorld quiet (b0, b1)) (jointChanConstAgent four a0 a1)
      (false, false, false) 1 = (true, decide (a0 = b0), decide (a1 = b1)) :=
  Prod.ext rfl
    (Prod.ext
      (congrArg (fun x => decide (x = b0)) (rawBits_div2 a0 a1))
      (congrArg (fun x => decide (x = b1)) (rawBits_mod2 a0 a1)))

theorem expectedRegret_max_factorized_not_additive {iface : Interface}
    (four : 4 ≤ iface.actions.word.toNat) (quiet : Percept iface) :
    ∃ (family : WorldClass iface) (spec : ExpectedRegretSpec (Bool × Bool) iface family)
      (constituents : UncomposedConstituents iface),
      ¬ ExpectedRegretNonFactorizedOver spec 1 constituents ∧
      ∀ (b0 b1 : Bool) (f0 f1 : Bool → ℚ),
        (∀ s0 s1 : Bool, (if s0 = b0 ∧ s1 = b1 then (0 : ℚ) else 1) ≤ f0 s0 + f1 s1) →
        (1 : ℚ) ≤ uniformBoolPairDist.expect (fun p => f0 p.1 + f1 p.2) :=
  let family := jointChanClass quiet
  let spec : ExpectedRegretSpec (Bool × Bool) iface family :=
    { dist := uniformBoolPairDist
      regret := fun _ _ tr => if (tr 1).1.2.1 ∧ (tr 1).1.2.2 then 0 else 1
      regretNonneg := fun _ _ tr => by
        by_cases h : (tr 1).1.2.1 ∧ (tr 1).1.2.2
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]; exact zero_le_one
      minHorizon := 1
      withinHorizon := fun _ _ hMin _ _ hEq => by rw [hEq 1 hMin]
      bound := fun _ => (3 : ℚ) / 4
      sameWorld := fun _ _ hw _ _ _ => by
        have hEq := jointChan_index_eq four quiet hw; subst hEq; rfl }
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
      nonInterfering := fun ⟨jv, hj⟩ _ _ _ _ _ _ _ =>
        match jv, hj with | 0, _ => rfl | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun ⟨jv, hj⟩ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        match jv, hj with | 0, _ => ⟨rfl, fun _ => trivial⟩ | 1, _ => ⟨rfl, fun _ => trivial⟩
      jointRegret := fun _ _ ch =>
        if (ch 0).1 ⟨1, Nat.one_lt_two⟩ ∧ (ch 1).1 ⟨1, Nat.one_lt_two⟩ then 0 else 1
      regretLeJoint := fun _ _ _ _ _ _ => le_rfl
      jointExpectBound := fun idx h hMin hLe => by
        have hEq1 : h = 1 := Nat.le_antisymm hLe hMin
        subst hEq1
        rcases idx with ⟨b0, b1⟩
        rw [uniformBoolPairDist_expect]
        simp only [family, jointChanClass, jointChanConstituents, traceOf, spec,
          Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
        rw [jointChan_const_step1 four quiet b0 b1 false false,
          jointChan_const_step1 four quiet b0 b1 true false,
          jointChan_const_step1 four quiet b0 b1 false true]
        simp only [jointChanStateProj, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
        cases b0 <;> cases b1 <;>
          simp only [decide_eq_true_eq, Bool.false_eq_true, Bool.true_eq_false,
            and_true, and_false, ↓reduceIte,
            mul_zero, mul_one, zero_add, add_zero, one_div, three_inv_four_eq, le_rfl] }
  ⟨family, spec, jointChanConstituents four,
    fun hNon => hNon (Bool × Bool) uniformBoolPairDist ⟨split⟩,
    fun b0 b1 f0 f1 hB => additive_bound_on_max_ge_one b0 b1 f0 f1 hB⟩

theorem highProb_disjunctive_factorized_not_conjunctive {iface : Interface}
    (four : 4 ≤ iface.actions.word.toNat) (quiet : Percept iface) :
    ∃ (family : WorldClass iface) (spec : HighProbSpec (Bool × Bool) iface family)
      (constituents : UncomposedConstituents iface),
      ¬ HighProbNonFactorizedOver spec constituents ∧
      ∀ (b0 b1 : Bool) (G0 G1 : Bool → Prop),
        (∀ s0 s1 : Bool, G0 s0 ∧ G1 s1 → (s0 = b0 ∨ s1 = b1)) →
        (1 : ℚ) / 2 ≤ uniformBoolPairDist.failProb (fun p => ¬ (G0 p.1 ∧ G1 p.2)) :=
  let family := jointChanClass quiet
  let spec : HighProbSpec (Bool × Bool) iface family :=
    { dist := uniformBoolPairDist
      horizon := 1
      failBound := (1 : ℚ) / 4
      failBoundPos := quarter_bounds.1
      failBoundLtOne := lt_trans quarter_bounds.2.1 half_bounds.2
      Goal := fun _ tr => (tr 1).1.2.1 = true ∨ (tr 1).1.2.2 = true
      withinHorizon := fun _ _ _ hEq h => by rw [← hEq 1 le_rfl]; exact h
      sameWorld := fun _ _ hw _ _ h => by
        have hEq := jointChan_index_eq four quiet hw; subst hEq; exact h }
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
      nonInterfering := fun ⟨jv, hj⟩ _ _ _ _ _ _ _ =>
        match jv, hj with | 0, _ => rfl | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun ⟨jv, hj⟩ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        match jv, hj with | 0, _ => ⟨rfl, fun _ => trivial⟩ | 1, _ => ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, Nat.one_lt_two⟩ = true ∨ (ch 1).1 ⟨1, Nat.one_lt_two⟩ = true
      goalOfChannels := fun _ _ _ hCh => hCh
      jointSmallFailure := fun idx => by
        rcases idx with ⟨b0, b1⟩
        rw [uniformBoolPairDist.failProb_eq_expect_indicator, uniformBoolPairDist_expect]
        simp only [family, jointChanClass, jointChanConstituents, traceOf, spec,
          Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
        rw [jointChan_const_step1 four quiet b0 b1 false false,
          jointChan_const_step1 four quiet b0 b1 true false,
          jointChan_const_step1 four quiet b0 b1 false true]
        simp only [jointChanStateProj, Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte]
        cases b0 <;> cases b1 <;>
          simp only [decide_eq_true_eq, Bool.false_eq_true, Bool.true_eq_false,
            or_true, or_false, not_true_eq_false, not_false_eq_true,
            ↓reduceIte, mul_zero, mul_one, zero_add, add_zero, le_rfl] }
  ⟨family, spec, jointChanConstituents four,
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
          (0, false)) :=
    twoBitSwitchLearner_twoPhase_state5 two quiet hit isHit quietFalse hitTrue
  have hConstFalse :
      (twoPhaseHitTask quiet hit).Goal false
        (traceOf (twoPhaseSwitchWorld quiet hit false) solver0 (0, false)) :=
    constActionAgent_twoPhase_state5 two quiet hit false false
  have hConstTrueFail :
      ¬ (twoPhaseHitTask quiet hit).Goal true
        (traceOf (twoPhaseSwitchWorld quiet hit true) solver0 (0, false)) := fun h =>
    Bool.noConfusion ((constActionAgent_twoPhase_state5 two quiet hit true false).symm.trans h)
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
          publicSolvers constituents naiveWiring candidate :=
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
      withinHorizon _ _ _ hEq h := by rw [← hEq 1 (Nat.le_succ 1)]; exact h
      sameWorld first second _ _ _ h := by cases first; cases second; exact h }
  let mkConst : (n : ℕ) → n < 4 → Kernel.Agent iface := fun n hn =>
    { Memory := Unit
      initial := ()
      act _ _ := (⟨n, Nat.lt_of_lt_of_le hn (Nat.le_trans (by decide : 4 ≤ 5) five)⟩, ()) }
  let constituents : UncomposedConstituents iface :=
    { ConstituentId := Fin 2
      agent j := if j.val = 0 then mkConst 2 (by decide) else mkConst 1 (by decide) }
  let combine : (Fin 2 → Bool) → Kernel.Act iface := fun acts =>
    ⟨(if acts 0 then 2 else 0) + (if acts 1 then 1 else 0),
      Nat.lt_of_lt_of_le (by cases acts 0 <;> cases acts 1 <;> decide) five⟩
  have hCombLt4 : ∀ acts : Fin 2 → Bool, (combine acts).val < 4 := fun acts => by
    dsimp only [combine]; cases acts 0 <;> cases acts 1 <;> decide
  have hProjComb : ∀ (j : Fin 2) (acts : Fin 2 → Bool),
      jointChanActProj j (combine acts) = acts j := fun ⟨jv, hj⟩ acts =>
    match jv, hj with
    | 0, _ => rawBits_div2 (acts 0) (acts 1)
    | 1, _ => rawBits_mod2 (acts 0) (acts 1)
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
      constituentAdmissible := fun ⟨jv, hj⟩ _ _ _ =>
        match jv, hj with | 0, _ => (by decide : 2 < 4) | 1, _ => (by decide : 1 < 4)
      jointRealizable := fun i t _ _ _ _ =>
        let acts : Fin 2 → Bool := fun j => jointChanActProj j
          (Kernel.actionAt (task.family.world i) (constituents.agent (id j))
            (task.family.start i) t)
        ⟨combine acts, hCombLt4 acts, fun j => hProjComb j acts⟩
      combineAdmissible := fun _ _ _ _ _ acts _ => hCombLt4 acts
      actProj_combine := fun _ _ _ _ _ acts _ j => hProjComb j acts
      nonInterfering := fun ⟨jv, hj⟩ _ _ _ _ _ a hLt4 => by
        have hNe4 : a.val ≠ 4 := Nat.ne_of_lt hLt4
        match jv, hj with
        | 0, _ => dsimp only [task, world0, jointChanActProj]; rw [ite_eq_right hNe4]; rfl
        | 1, _ => dsimp only [task, world0, jointChanActProj]; rw [ite_eq_right hNe4]; rfl
      MemEquiv := fun _ _ _ _ _ => True
      memEquiv_init := fun _ _ => trivial
      channelLocal := fun
        | ⟨0, _⟩ => fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ => trivial⟩
        | ⟨1, _⟩ => fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, Nat.one_lt_two⟩ = true ∧ (ch 1).1 ⟨1, Nat.one_lt_two⟩ = true
      goalOfChannels := fun _ _ _ hCh => Prod.ext hCh.1 hCh.2
      constituentsSolve := fun _ =>
        ⟨(by decide : (false || decide (2 / 2 = 1)) = true),
         (by decide : (false || decide (1 % 2 = 1)) = true)⟩ }
  ⟨task, constituents, split, le_rfl,
    fun ⟨cv, hc⟩ =>
      match cv, hc with
      | 0, _ => ⟨(), fun h =>
          Bool.noConfusion ((by decide : (false || decide (2 % 2 = 1)) = false).symm.trans
            (congrArg Prod.snd h))⟩
      | 1, _ => ⟨(), fun h =>
          Bool.noConfusion ((by decide : (false || decide (1 / 2 = 1)) = false).symm.trans
            (congrArg Prod.fst h))⟩,
    split.parallelProduct_meets,
    fun hNon => hNon ⟨split⟩,
    fun _ _ _ _ _ _ _ res => res.refuses_factorizedProductGoal rfl split⟩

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
          publicSolvers constituents naiveWiring ⟨fun _ : Unit => learner⟩ :=
  let world : Bool → Kernel.World iface := fun secret =>
    { State := ℕ
      step t _ := t + 1
      percept t := if t = 0 then (if secret then cueT else cueF) else quiet }
  have hWorldIdxEq : ∀ {a b : Bool}, world a = world b → a = b := fun {a b} hw => by
    have hEval := congrArg isCueT (congrFun (eq_of_heq (Kernel.World.mk.inj hw).2.2) 0)
    cases a <;> cases b
    · rfl
    · change isCueT cueF = isCueT cueT at hEval
      rw [hCueF, hCueT] at hEval; exact Bool.noConfusion hEval
    · change isCueT cueT = isCueT cueF at hEval
      rw [hCueT, hCueF] at hEval; exact Bool.noConfusion hEval
    · rfl
  let task : Task iface :=
    { family := ⟨Bool, world, fun _ => 0⟩
      horizon := 3
      Goal secret tr := (tr 2).2 = bitAct two secret
      withinHorizon _ _ _ hEq h := by rw [← hEq 2 (Nat.le_succ 2)]; exact h
      sameWorld _ _ hw _ _ h := by have hEq := hWorldIdxEq hw; subst hEq; exact h }
  let learner : Kernel.Agent iface :=
    { Memory := Bool
      initial := false
      act m p := (bitAct two m, m || isCueT p) }
  have hLearnerMem : MemoryWithin learner 1 :=
    ⟨⟨fun b => ⟨if b then 1 else 0, by cases b <;> decide⟩,
      fun b₁ b₂ hEq => by
        have hVal := congrArg Fin.val hEq
        cases b₁ <;> cases b₂ <;> first | rfl | exact Nat.noConfusion hVal⟩⟩
  have hBitNe : bitAct two false ≠ bitAct two true := fun hEq =>
    Nat.noConfusion (congrArg Fin.val hEq)
  have hWorldState : ∀ (secret : Bool) (ag : Kernel.Agent iface) (t : ℕ),
      Kernel.stateAt (world secret) ag 0 t = t := fun secret ag t => by
    induction t with
    | zero => rfl
    | succ t ih => exact congrArg Nat.succ ih
  have hLearnerMeets : MeetsSingle task learner := fun secret => by
    have h1 : Kernel.loop (world secret) learner 0 1 = (1, secret) := by
      cases secret
      · change (1, false || isCueT cueF) = (1, false); rw [hCueF]; rfl
      · change (1, false || isCueT cueT) = (1, true); rw [hCueT]; rfl
    have h2 : Kernel.loop (world secret) learner 0 2 = (2, secret) := by
      rw [kernelLoop_step (world secret) learner 0 1, h1]
      change (2, secret || isCueT quiet) = (2, secret)
      rw [hQuiet, Bool.or_false]
    dsimp only [task, traceOf]
    rw [kernelActionAt_of_loop h2]
  have hFreezeMeets : MeetsSingle task (freezeAt 2 learner) := fun secret => by
    have h1 : Kernel.loop (world secret) (freezeAt 2 learner) 0 1 = (1, (1, secret)) := by
      cases secret
      · change (1, (1, false || isCueT cueF)) = (1, (1, false)); rw [hCueF]; rfl
      · change (1, (1, false || isCueT cueT)) = (1, (1, true)); rw [hCueT]; rfl
    have h2 : Kernel.loop (world secret) (freezeAt 2 learner) 0 2 = (2, (2, secret)) := by
      rw [kernelLoop_step (world secret) (freezeAt 2 learner) 0 1, h1]
      change (2, (2, secret || isCueT quiet)) = (2, (2, secret))
      rw [hQuiet, Bool.or_false]
    dsimp only [task, traceOf]
    rw [kernelActionAt_of_loop h2]
    rfl
  have hFrozen0Fail : ∀ rival,
      FreezesWithRecentWindowFrom rival rival.initial 0 →
      DeterministicFails task rival := fun rival hFroz =>
    Classical.byContradiction fun hNoFail => by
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
        have hk2 : k = 2 := Nat.le_antisymm hle hwin
        subst hk2
        unfold Kernel.perceptAt
        rw [hWorldState false rival 2, hWorldState true rival 2]
        rfl
      have hActEq := (Kernel.actionAt_response (world false) rival 0 2).trans
        (hRespEq.trans (Kernel.actionAt_response (world true) rival 0 2).symm)
      rw [hF, hT] at hActEq
      exact hBitNe hActEq
  have hOneBitInternalFail : ∀ rival, MemoryWithin rival 1 →
      FreezesWithRecentWindowOnClass task.family rival 2 0 →
      DeterministicFails task rival := fun rival hMem hFroz =>
    Classical.byContradiction fun hNoFail => by
      have hF : Kernel.actionAt (world false) rival 0 2 = bitAct two false :=
        Classical.byContradiction fun h => hNoFail ⟨false, h⟩
      have hT : Kernel.actionAt (world true) rival 0 2 = bitAct two true :=
        Classical.byContradiction fun h => hNoFail ⟨true, h⟩
      have hMemNe :
          Kernel.memoryAt (world false) rival 0 2 ≠ Kernel.memoryAt (world true) rival 0 2 :=
        fun hEq => by
          have hActEq : Kernel.actionAt (world false) rival 0 2 =
              Kernel.actionAt (world true) rival 0 2 := by
            unfold Kernel.actionAt Kernel.perceptAt
            rw [hEq, hWorldState false rival 2, hWorldState true rival 2]
            rfl
          rw [hF, hT] at hActEq
          exact hBitNe hActEq
      rcases hMem with ⟨⟨enc, hInj⟩⟩
      have hNeCode :
          enc (Kernel.memoryAt (world false) rival 0 2) ≠
            enc (Kernel.memoryAt (world true) rival 0 2) := fun h => hMemNe (hInj h)
      have hFin2 : ∀ x : Fin (2 ^ 1), x.val = 0 ∨ x.val = 1 := fun ⟨v, hv⟩ =>
        match v, hv with
        | 0, _ => Or.inl rfl
        | 1, _ => Or.inr rfl
        | _ + 2, hv => False.elim
            (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))
      have hInitIs : rival.initial = Kernel.memoryAt (world false) rival 0 2 ∨
          rival.initial = Kernel.memoryAt (world true) rival 0 2 :=
        (hFin2 (enc rival.initial)).elim
          (fun hI => (hFin2 (enc (Kernel.memoryAt (world false) rival 0 2))).elim
            (fun hF => Or.inl (hInj (Fin.ext (hI.trans hF.symm))))
            (fun hF => (hFin2 (enc (Kernel.memoryAt (world true) rival 0 2))).elim
              (fun hT => Or.inr (hInj (Fin.ext (hI.trans hT.symm))))
              (fun hT => False.elim (hNeCode (Fin.ext (hF.trans hT.symm))))))
          (fun hI => (hFin2 (enc (Kernel.memoryAt (world false) rival 0 2))).elim
            (fun hF => (hFin2 (enc (Kernel.memoryAt (world true) rival 0 2))).elim
              (fun hT => False.elim (hNeCode (Fin.ext (hF.trans hT.symm))))
              (fun hT => Or.inr (hInj (Fin.ext (hI.trans hT.symm)))))
            (fun hF => Or.inl (hInj (Fin.ext (hI.trans hF.symm)))))
      exact hNoFail (hFrozen0Fail rival (hInitIs.elim (· ▸ hFroz false) (· ▸ hFroz true)))
  ⟨task, learner, Nat.lt_succ_self 2, hLearnerMem, fun _ => hLearnerMeets,
    fun rival hFree =>
      hFrozen0Fail rival (hFree.freezesWithRecentWindowOnClass task.family 0 0 false),
    fun rival hReact =>
      hFrozen0Fail rival (hReact.freezesWithRecentWindowOnClass task.family 0 0 false),
    hOneBitInternalFail, hFreezeMeets,
    fun _ _ _ _ _ res =>
      Exists.elim (res.beatsFreezeAt learner hLearnerMem) fun idx hFail =>
        hFail (hFreezeMeets idx)⟩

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
          requirePerceiving publicSolvers constituents naiveWiring coinFlip) :=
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
  have hWorldIdxEq : ∀ {a b : Unit ⊕ Fin 3}, worldOf a = worldOf b → a = b := fun {a b} hw => by
    cases a with
    | inl u1 =>
      cases u1
      cases b with
      | inl u2 => cases u2; rfl
      | inr c =>
        have hStepFn := eq_of_heq (Kernel.World.mk.inj hw).2.1
        have hStep := congrArg Prod.fst
          (congrFun (congrFun hStepFn (false, false)) ⟨3, Nat.lt_of_lt_of_le (by decide) four⟩)
        dsimp only [worldOf] at hStep
        rw [decide_eq_false (Nat.ne_of_gt c.isLt)] at hStep
        exact Bool.noConfusion ((by decide : (false || decide (3 / 2 = 1)) = true).symm.trans hStep)
    | inr c1 =>
      cases b with
      | inl u2 =>
        cases u2
        have hStepFn := eq_of_heq (Kernel.World.mk.inj hw).2.1
        have hStep := congrArg Prod.fst
          (congrFun (congrFun hStepFn (false, false)) ⟨3, Nat.lt_of_lt_of_le (by decide) four⟩)
        dsimp only [worldOf] at hStep
        rw [decide_eq_false (Nat.ne_of_gt c1.isLt)] at hStep
        exact Bool.noConfusion (hStep.trans (by decide : (false || decide (3 / 2 = 1)) = true))
      | inr c2 =>
        have hP := congrFun (eq_of_heq (Kernel.World.mk.inj hw).2.2) (false, false)
        exact congrArg Sum.inr ((hRead c1).symm.trans ((congrArg readCue hP).trans (hRead c2)))
  let family : WorldClass iface := ⟨Unit ⊕ Fin 3, worldOf, fun _ => (false, false)⟩
  let mkConst : (n : ℕ) → n < 4 → Kernel.Agent iface := fun n hn =>
    { Memory := Unit
      initial := ()
      act _ _ := (⟨n, Nat.lt_of_lt_of_le hn four⟩, ()) }
  let constituents : UncomposedConstituents iface :=
    { ConstituentId := Fin 2
      agent j := if j.val = 0 then mkConst 2 (by decide) else mkConst 1 (by decide) }
  let parProd : Kernel.Agent iface :=
    parallelProductAgentK (fun j : Fin 2 => constituents.agent j)
      (fun _ => Bool) jointChanActProj (jointChanCombine four)
  let reactR : Kernel.Agent iface :=
    { Memory := Unit
      initial := ()
      act _ p := (⟨(readCue p).val,
        Nat.lt_of_lt_of_le (readCue p).isLt (Nat.le_trans (by decide : 3 ≤ 4) four)⟩, ()) }
  let coinFlip : SeededAgent Bool iface := ⟨fun b => if b then reactR else parProd⟩
  let hpSpec : HighProbSpec Bool iface family :=
    { dist := uniformBoolDist
      horizon := 2
      failBound := (1 : ℚ) / 2
      failBoundPos := half_bounds.1
      failBoundLtOne := half_bounds.2
      Goal := fun _ tr => (tr 1).1 = (true, true)
      withinHorizon := fun _ _ _ hEq h => by rw [← hEq 1 (Nat.le_succ 1)]; exact h
      sameWorld := fun _ _ hw _ _ h => by have hIdx := hWorldIdxEq hw; subst hIdx; exact h }
  let erSpec : ExpectedRegretSpec Bool iface family :=
    { dist := uniformBoolDist
      regret := fun _ _ tr => if (tr 1).1 = (true, true) then 0 else 1
      regretNonneg := fun _ _ tr => by
        by_cases h : (tr 1).1 = (true, true)
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]; exact zero_le_one
      minHorizon := 1
      withinHorizon := fun _ _ hMin _ _ hEq => by rw [hEq 1 hMin]
      bound := fun _ => (1 : ℚ) / 2
      sameWorld := fun _ _ hw _ _ _ => by have hIdx := hWorldIdxEq hw; subst hIdx; rfl }
  have hParWinsA :
      (traceOf (worldOf (Sum.inl ())) parProd (false, false) 1).1 = (true, true) := by
    change (worldOf (Sum.inl ())).step (false, false)
        (Kernel.actionAt (worldOf (Sum.inl ())) parProd (false, false) 0) = (true, true)
    have hActVal : (Kernel.actionAt (worldOf (Sum.inl ())) parProd (false, false) 0).val = 3 :=
      (by decide :
        (if (if 0 = 0 then decide (2 / 2 = 1) else decide (2 % 2 = 1)) = true then 2 else 0) +
        (if (if 1 = 0 then decide (1 / 2 = 1) else decide (1 % 2 = 1)) = true then 1 else 0) = 3)
    dsimp only [worldOf]
    rw [hActVal]
    exact (by decide : (false || decide (3 / 2 = 1), false || decide (3 % 2 = 1)) = (true, true))
  have hReactWinsB : ∀ c : Fin 3,
      (traceOf (worldOf (Sum.inr c)) reactR (false, false) 1).1 = (true, true) := fun c => by
    change (worldOf (Sum.inr c)).step (false, false)
        (Kernel.actionAt (worldOf (Sum.inr c)) reactR (false, false) 0) = (true, true)
    have hActVal : (Kernel.actionAt (worldOf (Sum.inr c)) reactR (false, false) 0).val = c.val :=
      congrArg Fin.val (hRead c)
    dsimp only [worldOf]
    rw [hActVal]
    exact Prod.ext (decide_eq_true rfl) (decide_eq_true rfl)
  have hHalf01L : ∀ (q : ℚ), (q = 0 ∨ q = 1) →
      (1 : ℚ) / 2 * 0 + (1 : ℚ) / 2 * q ≤ (1 : ℚ) / 2 := fun q hq => by
    rcases hq with rfl | rfl
    · rw [mul_zero, zero_add]; exact le_of_lt half_bounds.1
    · rw [mul_zero, zero_add, mul_one]
  have hHalf01R : ∀ (q : ℚ), (q = 0 ∨ q = 1) →
      (1 : ℚ) / 2 * q + (1 : ℚ) / 2 * 0 ≤ (1 : ℚ) / 2 := fun q hq => by
    rcases hq with rfl | rfl
    · rw [mul_zero, add_zero]; exact le_of_lt half_bounds.1
    · rw [mul_one, mul_zero, add_zero]
  have hMeetsHp : MeetsHighProb hpSpec coinFlip := fun idx => by
    cases idx with
    | inl u =>
      cases u
      change uniformBoolDist.failProb (fun b =>
        ¬ (traceOf (worldOf (Sum.inl ())) (coinFlip.agent b) (false, false) 1).1 =
          (true, true)) ≤ (1 : ℚ) / 2
      rw [uniformBoolDist.failProb_eq_expect_indicator, uniformBoolDist_expect]
      change (1 : ℚ) / 2 *
          (letI := Classical.propDecidable
           if ¬ (traceOf (worldOf (Sum.inl ())) parProd (false, false) 1).1 = (true, true)
           then (1 : ℚ) else 0) +
        (1 : ℚ) / 2 *
          (letI := Classical.propDecidable
           if ¬ (traceOf (worldOf (Sum.inl ())) reactR (false, false) 1).1 = (true, true)
           then (1 : ℚ) else 0) ≤ (1 : ℚ) / 2
      rw [ite_eq_right (not_not.mpr hParWinsA)]
      refine hHalf01L _ ?_
      by_cases hR : (traceOf (worldOf (Sum.inl ())) reactR (false, false) 1).1 = (true, true)
      · exact Or.inl (ite_eq_right (not_not.mpr hR))
      · exact Or.inr (ite_eq_left hR)
    | inr c =>
      change uniformBoolDist.failProb (fun b =>
        ¬ (traceOf (worldOf (Sum.inr c)) (coinFlip.agent b) (false, false) 1).1 =
          (true, true)) ≤ (1 : ℚ) / 2
      rw [uniformBoolDist.failProb_eq_expect_indicator, uniformBoolDist_expect]
      change (1 : ℚ) / 2 *
          (letI := Classical.propDecidable
           if ¬ (traceOf (worldOf (Sum.inr c)) parProd (false, false) 1).1 = (true, true)
           then (1 : ℚ) else 0) +
        (1 : ℚ) / 2 *
          (letI := Classical.propDecidable
           if ¬ (traceOf (worldOf (Sum.inr c)) reactR (false, false) 1).1 = (true, true)
           then (1 : ℚ) else 0) ≤ (1 : ℚ) / 2
      rw [ite_eq_right (not_not.mpr (hReactWinsB c))]
      refine hHalf01R _ ?_
      by_cases hP : (traceOf (worldOf (Sum.inr c)) parProd (false, false) 1).1 = (true, true)
      · exact Or.inl (ite_eq_right (not_not.mpr hP))
      · exact Or.inr (ite_eq_left hP)
  have hMeetsEr : MeetsExpectedRegret (erSpec.upTo 2) coinFlip :=
    (meetsExpectedRegret_upTo_iff _ _ _).mpr fun idx _ _ _ => by
      change uniformBoolDist.expect (fun b =>
        if (traceOf (worldOf idx) (coinFlip.agent b) (false, false) 1).1 = (true, true)
        then (0 : ℚ) else 1) ≤ (1 : ℚ) / 2
      rw [uniformBoolDist_expect]
      cases idx with
      | inl u =>
        cases u
        change (1 : ℚ) / 2 *
            (if (traceOf (worldOf (Sum.inl ())) parProd (false, false) 1).1 = (true, true)
             then (0 : ℚ) else 1) +
          (1 : ℚ) / 2 *
            (if (traceOf (worldOf (Sum.inl ())) reactR (false, false) 1).1 = (true, true)
             then (0 : ℚ) else 1) ≤ (1 : ℚ) / 2
        rw [ite_eq_left hParWinsA]
        refine hHalf01L _ ?_
        by_cases hR : (traceOf (worldOf (Sum.inl ())) reactR (false, false) 1).1 = (true, true)
        · exact Or.inl (ite_eq_left hR)
        · exact Or.inr (ite_eq_right hR)
      | inr c =>
        change (1 : ℚ) / 2 *
            (if (traceOf (worldOf (Sum.inr c)) parProd (false, false) 1).1 = (true, true)
             then (0 : ℚ) else 1) +
          (1 : ℚ) / 2 *
            (if (traceOf (worldOf (Sum.inr c)) reactR (false, false) 1).1 = (true, true)
             then (0 : ℚ) else 1) ≤ (1 : ℚ) / 2
        rw [ite_eq_left (hReactWinsB c)]
        refine hHalf01R _ ?_
        by_cases hP : (traceOf (worldOf (Sum.inr c)) parProd (false, false) 1).1 = (true, true)
        · exact Or.inl (ite_eq_left hP)
        · exact Or.inr (ite_eq_right hP)
  have hConstFailsA : ∀ c : constituents.ConstituentId,
      (traceOf (worldOf (Sum.inl ())) (constituents.agent c) (false, false) 1).1 ≠ (true, true) :=
    fun c h => by
      rcases c with ⟨cv, hc⟩
      match cv, hc with
      | 0, _ =>
        exact Bool.noConfusion ((by decide : (false || decide (2 / 2 = 1),
          false || decide (2 % 2 = 1)).2 = false).symm.trans (congrArg Prod.snd h))
      | 1, _ =>
        exact Bool.noConfusion ((by decide : (false || decide (1 / 2 = 1),
          false || decide (1 % 2 = 1)).1 = false).symm.trans (congrArg Prod.fst h))
  have hConstPerceptIndep : ∀ (c : constituents.ConstituentId) (m : (constituents.agent c).Memory)
      (p₁ p₂ : Percept iface),
      ((constituents.agent c).act m p₁).1 = ((constituents.agent c).act m p₂).1 :=
    fun c => match c with | ⟨0, _⟩ => fun _ _ _ => rfl | ⟨1, _⟩ => fun _ _ _ => rfl
  have hParPerceptIndep : ∀ {RivalSeed : Type} {rivalDist : SeedDist RivalSeed}
      {k : ℕ} {member : Fin k → SeededAgent RivalSeed iface}
      (hMix : ∀ j, IsConstituentMixture constituents rivalDist (member j))
      {ActChan : Fin k → Type} {actProj : (j : Fin k) → Kernel.Act iface → ActChan j}
      {combine : ((j : Fin k) → ActChan j) → Kernel.Act iface}
      (s : RivalSeed) (hs : s ∈ rivalDist.support) (p₁ p₂ : Percept iface),
      let prod := parallelProductAgentK (fun j => (member j).agent s) ActChan actProj combine
      (prod.act prod.initial p₁).1 = (prod.act prod.initial p₂).1 :=
    fun {_ _ _ member} hMix {_ actProj combine} s hs p₁ p₂ =>
      congrArg combine (funext fun j =>
        Exists.elim (hMix j s hs) fun c hEq =>
          congrArg (actProj j) (by
            change (((member j).agent s).act ((member j).agent s).initial p₁).1 =
              (((member j).agent s).act ((member j).agent s).initial p₂).1
            rw [hEq]; exact hConstPerceptIndep c _ p₁ p₂))
  have hIndepSumGe2 : ∀ (ag : Kernel.Agent iface),
      (∀ p₁ p₂ : Percept iface, (ag.act ag.initial p₁).1 = (ag.act ag.initial p₂).1) →
      (2 : ℚ) ≤
        (if (traceOf (worldOf (Sum.inr ⟨0, by decide⟩)) ag (false, false) 1).1 = (true, true)
          then (0 : ℚ) else 1) +
        (if (traceOf (worldOf (Sum.inr ⟨1, by decide⟩)) ag (false, false) 1).1 = (true, true)
          then (0 : ℚ) else 1) +
        (if (traceOf (worldOf (Sum.inr ⟨2, by decide⟩)) ag (false, false) 1).1 = (true, true)
          then (0 : ℚ) else 1) := fun ag hIndep => by
    let a0 : Kernel.Act iface := (ag.act ag.initial (cues ⟨0, by decide⟩)).1
    have hAt : ∀ c : Fin 3,
        (if (traceOf (worldOf (Sum.inr c)) ag (false, false) 1).1 = (true, true)
          then (0 : ℚ) else 1) =
        if decide (a0.val = c.val) then (0 : ℚ) else 1 := fun c => by
      have hSame : (ag.act ag.initial (cues c)).1 = a0 := hIndep (cues c) (cues ⟨0, by decide⟩)
      have hS1 : (traceOf (worldOf (Sum.inr c)) ag (false, false) 1).1 =
          (decide (a0.val = c.val), decide (a0.val = c.val)) := by
        change (decide ((ag.act ag.initial (cues c)).1.val = c.val),
          decide ((ag.act ag.initial (cues c)).1.val = c.val)) = _
        rw [hSame]
      rw [hS1]
      cases decide (a0.val = c.val)
      · exact ite_eq_right (fun h => Bool.noConfusion (congrArg Prod.fst h))
      · exact ite_eq_left rfl
    rw [hAt ⟨0, by decide⟩, hAt ⟨1, by decide⟩, hAt ⟨2, by decide⟩]
    exact fin3_miss_sum_ge_two a0.val
  have hNonDecompHp : HighProbNonDecomposableOver hpSpec constituents := fun hDecomp => by
    obtain ⟨_, rivalDist, cover, hMix, hLe⟩ := hDecomp (Sum.inl ())
    have hOneLe : (1 : ℚ) ≤ (1 : ℚ) / 2 :=
      le_trans (le_of_eq rivalDist.failProb_univ.symm)
        (le_trans
          (rivalDist.failProb_mono fun s hs _ =>
            Exists.elim (hMix s hs) fun c hEq => hEq.symm ▸ hConstFailsA c)
          hLe)
    exact not_lt_of_ge hOneLe half_bounds.2
  have hNonDecompEr : ExpectedRegretNonDecomposableOver (erSpec.upTo 2) constituents :=
    fun hDecomp => by
      obtain ⟨_, rivalDist, cover, hMix, hLe⟩ := hDecomp (Sum.inl ())
      have hAt1 := hLe 1 le_rfl
      dsimp only [erSpec, ExpectedRegretSpec.upTo] at hAt1
      rw [ite_eq_left ⟨le_rfl, Nat.le_succ 1⟩] at hAt1
      have hOneLe : (1 : ℚ) ≤ (1 : ℚ) / 2 :=
        le_trans (le_of_eq (rivalDist.expect_const 1).symm)
          (le_trans
            (rivalDist.expect_mono fun s hs => by
              obtain ⟨c, hEq⟩ := hMix s hs
              rw [ite_eq_left (⟨le_rfl, Nat.le_succ 1⟩ : 1 ≤ 1 ∧ 1 ≤ 2), hEq,
                ite_eq_right (hConstFailsA c)])
            hAt1)
      exact not_lt_of_ge hOneLe half_bounds.2
  have hNonFactHp : HighProbNonFactorizedOver hpSpec constituents := fun _ rivalDist ⟨split⟩ => by
    let c0 : Fin 3 := ⟨0, by decide⟩
    let c1 : Fin 3 := ⟨1, by decide⟩
    let c2 : Fin 3 := ⟨2, by decide⟩
    have hMet := split.parallelProduct_meets
    have h0 := hMet (Sum.inr c0)
    have h1 := hMet (Sum.inr c1)
    have h2 := hMet (Sum.inr c2)
    dsimp only [HighProbSpec.withDist, hpSpec, family] at h0 h1 h2
    rw [rivalDist.failProb_eq_expect_indicator] at h0 h1 h2
    have hIndEq : ∀ (P : Prop) [Decidable P],
        (letI := Classical.propDecidable; if ¬ P then (1 : ℚ) else 0) =
        if P then (0 : ℚ) else 1 := fun P _ => by
      by_cases h : P
      · rw [ite_eq_right (not_not.mpr h), ite_eq_left h]
      · rw [ite_eq_left h, ite_eq_right h]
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
      rw [hIndEq, hIndEq, hIndEq]
      exact hIndepSumGe2 (split.parallelProduct.agent s) (hParPerceptIndep split.memberMix s hs)
    exact three_le_half_sum_impossible hSumGe h0 h1 h2
  have hNonFactEr : ExpectedRegretNonFactorizedOver erSpec 2 constituents :=
    fun _ rivalDist ⟨split⟩ => by
      let c0 : Fin 3 := ⟨0, by decide⟩
      let c1 : Fin 3 := ⟨1, by decide⟩
      let c2 : Fin 3 := ⟨2, by decide⟩
      have hMet := split.parallelProduct_meets
      rw [meetsExpectedRegret_upTo_iff] at hMet
      have h0 := hMet (Sum.inr c0) 1 le_rfl (Nat.le_succ 1)
      have h1 := hMet (Sum.inr c1) 1 le_rfl (Nat.le_succ 1)
      have h2 := hMet (Sum.inr c2) 1 le_rfl (Nat.le_succ 1)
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
          traceOf (family.world idx) (coinFlip.agent b) (family.start idx) :=
    fun _ _ _ _ _ _ b _ =>
      match b with
      | false =>
        Exists.elim
          (IsConstituentParallelProduct.exists_traceEq_uncoupledRouter
            (⟨2, id, fun _ => Bool, jointChanActProj, jointChanCombine four, rfl⟩ :
              IsConstituentParallelProduct constituents (coinFlip.agent false)))
          fun router hR =>
            ⟨router,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hR.1⟩)))))),
              fun idx => hR.2 (family.world idx) (family.start idx)⟩
      | true =>
        ⟨coinFlip.agent true,
          Or.inr (Or.inl ⟨fun p => ⟨(readCue p).val,
            Nat.lt_of_lt_of_le (readCue p).isLt (Nat.le_trans (by decide : 3 ≤ 4) four)⟩,
            fun _ _ => rfl⟩),
          fun _ => rfl⟩
  ⟨family, hpSpec, erSpec, constituents, coinFlip, le_rfl, Nat.le_succ 1,
    hMeetsHp, hMeetsEr, hNonDecompHp, hNonFactHp, hNonDecompEr, hNonFactEr,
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
          publicSolvers dupConstituents dupWiring candidate) :=
  let solver0 : Kernel.Agent iface := constActionAgent two false
  let solver1 : Kernel.Agent iface := constActionAgent two true
  have hSolverMem : MemoryWithin solver0 2 :=
    ⟨⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩⟩
  have hSolver1Mem : MemoryWithin solver1 2 :=
    ⟨⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩⟩
  let constituents : UncomposedConstituents iface :=
    { ConstituentId := Bool
      agent b := if b then solver1 else solver0 }
  have hToggleWithin : ∀ {a b : Kernel.Agent iface}, a.Memory = Unit → b.Memory = Unit →
      MemoryWithin (pairToggleWiring a b) 2 := fun {a b} ha hb => by
    refine ⟨⟨fun m => ⟨if m.1 then 1 else 0, by cases m.1 <;> decide⟩, fun m1 m2 hEq => ?_⟩⟩
    have hVal := congrArg Fin.val hEq
    dsimp only at hVal
    have h1 : m1.1 = m2.1 := by
      cases hB1 : m1.1 <;> cases hB2 : m2.1
      · rfl
      · rw [hB1, hB2] at hVal; exact Nat.noConfusion hVal
      · rw [hB1, hB2] at hVal; exact Nat.noConfusion hVal
      · rfl
    have hSubA : Subsingleton a.Memory := ha.symm ▸ ⟨fun _ _ => rfl⟩
    have hSubB : Subsingleton b.Memory := hb.symm ▸ ⟨fun _ _ => rfl⟩
    exact Prod.ext h1 (Prod.ext (hSubA.elim _ _) (hSubB.elim _ _))
  let goodWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => [false, true]
      wire := fun _ f =>
        pairToggleWiring (f false (List.Mem.head _)) (f true (List.Mem.tail _ (List.Mem.head _)))
      within := fun _ _ => hToggleWithin rfl rfl }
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
        rw [ite_eq_left ⟨rfl, rfl⟩]
        exact hSolverMem }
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
      within := fun _ _ => hToggleWithin rfl rfl }
  have hGoodCovers : NaiveWiringCoversDistinct (twoPhaseSwitchClass quiet hit) 6 goodWiring :=
    ⟨(), trivial,
      fun _ _ hEq => pairToggleWiring_response_congr (hEq false (List.Mem.head _))
        (hEq true (List.Mem.tail _ (List.Mem.head _))),
      false, List.Mem.head _, true, List.Mem.tail _ (List.Mem.head _), Bool.noConfusion,
      ⟨true, 0, Nat.zero_le 6, Or.inr fun hEq => Nat.noConfusion (congrArg Fin.val hEq)⟩,
      ⟨solver1, hSolver1Mem, true, 0, Nat.zero_le 6, Or.inr fun hEq => by
        have hSubF := substConstituent_self (constituents := constituents) [false, true] false
          solver1 (List.Mem.head _)
        have hSubT := substConstituent_ne (constituents := constituents) [false, true]
          (Bool.noConfusion : true ≠ false) solver1 (List.Mem.tail _ (List.Mem.head _))
        dsimp only [goodWiring, SoundNaiveWiring.wired] at hEq
        rw [hSubF, hSubT] at hEq
        exact Nat.noConfusion (congrArg Fin.val hEq)⟩,
      ⟨solver0, hSolverMem, true, 1, by decide, Or.inr fun hEq => by
        have hSubF := substConstituent_ne (constituents := constituents) [false, true]
          (Bool.noConfusion : false ≠ true) solver0 (List.Mem.head _)
        have hSubT := substConstituent_self (constituents := constituents) [false, true] true
          solver0 (List.Mem.tail _ (List.Mem.head _))
        dsimp only [goodWiring, SoundNaiveWiring.wired] at hEq
        rw [hSubF, hSubT] at hEq
        exact Nat.noConfusion (congrArg Fin.val hEq)⟩⟩
  have hNoConst : ¬ NaiveWiringCoversDistinct (twoPhaseSwitchClass quiet hit) 6 constWiring := by
    rintro ⟨_, _, _, _, _, _, _, _, _, ⟨_, _, _, _, _, hNe | hNe⟩, _⟩ <;> exact hNe rfl
  have hNoIgnore :
      ¬ NaiveWiringCoversDistinct (twoPhaseSwitchClass quiet hit) 6 ignoreSecondWiring := by
    rintro ⟨_, _, _, c₁, _, c₂, _, hNe, _, hDep1, hDep2⟩
    have hKill : ∀ alt,
        ignoreSecondWiring.wire ()
          (substConstituent (constituents := constituents) [false, true] true alt) =
        ignoreSecondWiring.wired () := fun alt =>
      substConstituent_ne (constituents := constituents) [false, true]
        (Bool.noConfusion : false ≠ true) alt (List.Mem.head _)
    cases c₁ <;> cases c₂
    · exact hNe rfl
    · rcases hDep2 with ⟨alt, _, _, _, _, hDiff⟩
      rw [hKill alt] at hDiff; rcases hDiff with hNe' | hNe' <;> exact hNe' rfl
    · rcases hDep1 with ⟨alt, _, _, _, _, hDiff⟩
      rw [hKill alt] at hDiff; rcases hDiff with hNe' | hNe' <;> exact hNe' rfl
    · exact hNe rfl
  have hNoSniffer :
      ¬ NaiveWiringCoversDistinct (twoPhaseSwitchClass quiet hit) 6 snifferWiring := by
    rintro ⟨_, _, hExt, _⟩
    let solver0Dup : Kernel.Agent iface :=
      { Memory := Bool
        initial := false
        act _ _ := (bitAct two false, false) }
    have hDupNe : solver0Dup ≠ constituents.agent false := fun hEq =>
      have hSub : Subsingleton Bool :=
        Eq.mp (congrArg Subsingleton (congrArg Kernel.Agent.Memory hEq).symm) ⟨fun _ _ => rfl⟩
      Bool.noConfusion (hSub.elim false true)
    have hRespEq := hExt (fun c _ => constituents.agent c)
      (substConstituent (constituents := constituents) [false, true] false solver0Dup)
      (fun c hc => by
        cases c
        · rw [substConstituent_self (constituents := constituents) [false, true] false
            solver0Dup hc]
          intro _ _; rfl
        · rw [substConstituent_ne (constituents := constituents) [false, true]
            (Bool.noConfusion : true ≠ false) solver0Dup hc]
          intro _ _; rfl)
      (fun _ => quiet) 0
    have hW1 : snifferWiring.wire () (fun c _ => constituents.agent c) = solver0 := by
      let := Classical.propDecidable
      change (if constituents.agent false = constituents.agent false ∧
          constituents.agent true = constituents.agent true
        then solver0 else solver1) = solver0
      exact ite_eq_left ⟨rfl, rfl⟩
    have hW2 : snifferWiring.wire ()
        (substConstituent (constituents := constituents) [false, true] false solver0Dup) =
        solver1 := by
      let := Classical.propDecidable
      have hSubF := substConstituent_self (constituents := constituents) [false, true] false
        solver0Dup (List.Mem.head _)
      change (if substConstituent (constituents := constituents) [false, true] false
            solver0Dup false (List.Mem.head _) = constituents.agent false ∧
          substConstituent (constituents := constituents) [false, true] false
            solver0Dup true (List.Mem.tail _ (List.Mem.head _)) = constituents.agent true
        then solver0 else solver1) = solver1
      rw [hSubF]
      exact ite_eq_right (fun h => hDupNe h.1)
    rw [hW1, hW2] at hRespEq
    exact Nat.noConfusion (congrArg Fin.val hRespEq)
  have hNoDup : ¬ NaiveWiringCoversDistinct (twoPhaseSwitchClass quiet hit) 6 dupWiring := by
    rintro ⟨_, _, _, _, _, _, _, _, ⟨_, _, _, hNe | hNe⟩, _, _⟩ <;> exact hNe rfl
  ⟨constituents, goodWiring, constWiring, ignoreSecondWiring, snifferWiring,
    dupConstituents, dupWiring, hGoodCovers, hNoConst, hNoIgnore, hNoSniffer, hNoDup,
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
          publicSolvers constituents naiveWiring candidate) :=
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
  let mkWorld : (Bool × Bool → ℕ → Percept iface) → Bool × Bool → Kernel.World iface :=
    fun p ab => { State := ℕ, step := fun t _ => t + 1, percept := p ab }
  let clockedWorld := mkWorld clockedPercept
  let muxWorld := mkWorld muxPercept
  have hHitBit : ∀ b : Bool, isHit (if b then hit else quiet) = b := fun
    | false => quietFalse
    | true => hitTrue
  have hWorldEq : ∀ (p : Bool × Bool → ℕ → Percept iface),
      (∀ ab, isHit (p ab 2) = ab.1) → (∀ ab, isHit (p ab 3) = ab.2) →
      ∀ {ab₁ ab₂ : Bool × Bool}, mkWorld p ab₁ = mkWorld p ab₂ → ab₁ = ab₂ :=
    fun p h2p h3p {ab₁ ab₂} hw =>
      let hP := eq_of_heq (Kernel.World.mk.inj hw).2.2
      Prod.ext
        ((h2p ab₁).symm.trans ((congrArg isHit (congrFun hP 2)).trans (h2p ab₂)))
        ((h3p ab₁).symm.trans ((congrArg isHit (congrFun hP 3)).trans (h3p ab₂)))
  let mkTask : (p : Bool × Bool → ℕ → Percept iface) →
      (∀ ab, isHit (p ab 2) = ab.1) → (∀ ab, isHit (p ab 3) = ab.2) → Task iface :=
    fun p h2p h3p =>
      { family := ⟨Bool × Bool, mkWorld p, fun _ => 0⟩
        horizon := 6
        Goal ab tr := (tr 4).2 = bitAct two ab.1 ∧ (tr 5).2 = bitAct two ab.2
        withinHorizon _ _ _ hEq h := by
          rw [← hEq 4 (by decide), ← hEq 5 (by decide)]; exact h
        sameWorld _ _ hw _ _ h := by
          have hEq := hWorldEq p h2p h3p hw; subst hEq; exact h }
  let clockedTask : Task iface := mkTask clockedPercept (fun ab => hHitBit ab.1)
    (fun ab => hHitBit ab.2)
  let muxTask : Task iface := mkTask muxPercept (fun ab => hHitBit ab.1) (fun ab => hHitBit ab.2)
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
      (Kernel.loop (clockedWorld ab) clockedWiring 0 t).2.1 = decide (t % 2 = 1) := fun ab t => by
    induction t with
    | zero =>
      exact ⟨Prod.ext rfl (Prod.ext rfl (funext fun ⟨j, hj⟩ =>
        match j, hj with | 0, _ => rfl | 1, _ => rfl)), rfl, rfl⟩
    | succ t ih =>
      rcases ih with ⟨hRLoop, hWSt, hWTog⟩
      refine ⟨?_, congrArg Nat.succ hWSt, ?_⟩
      · change Kernel.interact (clockedWorld ab) clockedRouter
            (Kernel.loop (clockedWorld ab) clockedRouter 0 t) = _
        rw [hRLoop]
        refine Prod.ext rfl (Prod.ext rfl (funext fun ⟨j, hj⟩ => ?_))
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
      · change (!(Kernel.loop (clockedWorld ab) clockedWiring 0 t).2.1) = decide ((t + 1) % 2 = 1)
        rw [hWTog]
        rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
        · rw [h0, Nat.add_mod, h0]; rfl
        · rw [h1, Nat.add_mod, h1]; rfl
  have hClockedTraceEq : ∀ ab,
      traceOf (clockedWorld ab) clockedRouter 0 = traceOf (clockedWorld ab) clockedWiring 0 :=
    fun ab => funext fun t => by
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
      rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
      · rw [h0]; rfl
      · rw [h1]; rfl
  have hBitNe : bitAct two false ≠ bitAct two true := fun hEq =>
    Nat.noConfusion (congrArg Fin.val hEq)
  have hEvenLoop : ∀ (p : ℕ → Percept iface) (a : Bool), isHit (p 2) = a →
      let w : Kernel.World iface := { State := ℕ, step := fun n _ => n + 1, percept := p }
      Kernel.loop w evenLearner 0 4 = (4, (4, a)) ∧
      Kernel.loop w evenLearner 0 5 = (5, (5, a)) := fun p a hp2 => by
    let w : Kernel.World iface := { State := ℕ, step := fun n _ => n + 1, percept := p }
    have h2 : Kernel.loop w evenLearner 0 2 = (2, (2, false)) := rfl
    have h3 : Kernel.loop w evenLearner 0 3 = (3, (3, a)) := by
      rw [kernelLoop_step w evenLearner 0 2, h2]
      change (3, (3, isHit (p 2))) = (3, (3, a)); rw [hp2]
    have h4 : Kernel.loop w evenLearner 0 4 = (4, (4, a)) := by
      rw [kernelLoop_step w evenLearner 0 3, h3]; rfl
    have h5 : Kernel.loop w evenLearner 0 5 = (5, (5, a)) := by
      rw [kernelLoop_step w evenLearner 0 4, h4]; rfl
    exact ⟨h4, h5⟩
  have hOddLoop : ∀ (p : ℕ → Percept iface) (b : Bool), isHit (p 3) = b →
      let w : Kernel.World iface := { State := ℕ, step := fun n _ => n + 1, percept := p }
      Kernel.loop w oddLearner 0 4 = (4, (4, b)) ∧
      Kernel.loop w oddLearner 0 5 = (5, (5, b)) := fun p b hp3 => by
    let w : Kernel.World iface := { State := ℕ, step := fun n _ => n + 1, percept := p }
    have h3 : Kernel.loop w oddLearner 0 3 = (3, (3, false)) := rfl
    have h4 : Kernel.loop w oddLearner 0 4 = (4, (4, b)) := by
      rw [kernelLoop_step w oddLearner 0 3, h3]
      change (4, (4, isHit (p 3))) = (4, (4, b)); rw [hp3]
    have h5 : Kernel.loop w oddLearner 0 5 = (5, (5, b)) := by
      rw [kernelLoop_step w oddLearner 0 4, h4]; rfl
    exact ⟨h4, h5⟩
  have hRouterLoop : ∀ (p : ℕ → Percept iface)
      (comb : ℕ → Percept iface → (Fin 2 → Kernel.Act iface) → Kernel.Act iface) (t : ℕ),
      let w : Kernel.World iface := { State := ℕ, step := fun n _ => n + 1, percept := p }
      let r := uncoupledConstituentRouterK (fun j => constituents.agent (member2 j))
        (fun _ => Kernel.Act iface) (fun _ a => a) (fun _ _ _ => true) comb
      Kernel.loop w r 0 t =
        (t, (t, fun j : Fin 2 => Kernel.memoryAt w (constituents.agent (member2 j)) 0 t)) :=
    fun p comb t => by
      let w : Kernel.World iface := { State := ℕ, step := fun n _ => n + 1, percept := p }
      have hSt : ∀ (ag : Kernel.Agent iface) (n : ℕ), Kernel.stateAt w ag 0 n = n := fun ag n => by
        induction n with | zero => rfl | succ n ihn => exact congrArg Nat.succ ihn
      induction t with
      | zero => rfl
      | succ t ih =>
        dsimp only
        rw [kernelLoop_step, ih]
        refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
        change ((constituents.agent (member2 j)).act
            (Kernel.memoryAt w (constituents.agent (member2 j)) 0 t) (p t)).2 =
          ((constituents.agent (member2 j)).act
            (Kernel.memoryAt w (constituents.agent (member2 j)) 0 t)
            (p (Kernel.stateAt w (constituents.agent (member2 j)) 0 t))).2
        rw [hSt (constituents.agent (member2 j)) t]
  have hMem0 : constituents.agent (member2 ⟨0, Nat.zero_lt_two⟩) = evenLearner := rfl
  have hMem1 : constituents.agent (member2 ⟨1, Nat.one_lt_two⟩) = oddLearner := rfl
  have hAgF : constituents.agent false = evenLearner := rfl
  have hAgT : constituents.agent true = oddLearner := rfl
  have hClockedMeets : DeterministicMeets clockedTask ⟨fun _ : Unit => clockedRouter⟩ :=
    fun _ (ab : Bool × Bool) => by
      rcases ab with ⟨a, b⟩
      have hLoop := hRouterLoop (clockedPercept (a, b))
        (fun step _ acts => if step % 2 = 0 then acts 0 else acts 1)
      have hE := hEvenLoop (clockedPercept (a, b)) a (hHitBit a)
      have hO := hOddLoop (clockedPercept (a, b)) b (hHitBit b)
      dsimp only [clockedTask, mkTask, mkWorld, traceOf, Kernel.actionAt, Kernel.memoryAt,
        Kernel.perceptAt, Kernel.stateAt]
      constructor
      · change (clockedRouter.act (Kernel.loop (clockedWorld (a, b)) clockedRouter 0 4).2
            (clockedPercept (a, b) (Kernel.loop (clockedWorld (a, b)) clockedRouter 0 4).1)).1 =
          bitAct two a
        rw [hLoop 4]
        dsimp only [clockedRouter, uncoupledConstituentRouterK]
        rw [ite_eq_left rfl]
        change ((constituents.agent (member2 ⟨0, Nat.zero_lt_two⟩)).act
            (Kernel.memoryAt (clockedWorld (a, b))
              (constituents.agent (member2 ⟨0, Nat.zero_lt_two⟩)) 0 4)
            (clockedPercept (a, b) 4)).1 = bitAct two a
        rw [hMem0]; dsimp only [Kernel.memoryAt]; rw [hE.1]; rfl
      · change (clockedRouter.act (Kernel.loop (clockedWorld (a, b)) clockedRouter 0 5).2
            (clockedPercept (a, b) (Kernel.loop (clockedWorld (a, b)) clockedRouter 0 5).1)).1 =
          bitAct two b
        rw [hLoop 5]
        dsimp only [clockedRouter, uncoupledConstituentRouterK]
        rw [ite_eq_right (by decide : ¬ 5 % 2 = 0)]
        change ((constituents.agent (member2 ⟨1, Nat.one_lt_two⟩)).act
            (Kernel.memoryAt (clockedWorld (a, b))
              (constituents.agent (member2 ⟨1, Nat.one_lt_two⟩)) 0 5)
            (clockedPercept (a, b) 5)).1 = bitAct two b
        rw [hMem1]; dsimp only [Kernel.memoryAt]; rw [hO.2]; rfl
  have hMuxMeets : DeterministicMeets muxTask ⟨fun _ : Unit => perceptMux⟩ :=
    fun _ (ab : Bool × Bool) => by
      rcases ab with ⟨a, b⟩
      have hLoop := hRouterLoop (muxPercept (a, b))
        (fun _ p acts => if isHit p then acts 1 else acts 0)
      have hE := hEvenLoop (muxPercept (a, b)) a (hHitBit a)
      have hO := hOddLoop (muxPercept (a, b)) b (hHitBit b)
      have hP4 : muxPercept (a, b) 4 = quiet := rfl
      have hP5 : muxPercept (a, b) 5 = hit := rfl
      dsimp only [muxTask, mkTask, mkWorld, traceOf, Kernel.actionAt, Kernel.memoryAt,
        Kernel.perceptAt, Kernel.stateAt]
      constructor
      · change (perceptMux.act (Kernel.loop (muxWorld (a, b)) perceptMux 0 4).2
            (muxPercept (a, b) (Kernel.loop (muxWorld (a, b)) perceptMux 0 4).1)).1 = bitAct two a
        rw [hLoop 4]
        dsimp only [perceptMux, uncoupledConstituentRouterK]
        rw [hP4, quietFalse]
        change ((constituents.agent (member2 ⟨0, Nat.zero_lt_two⟩)).act
            (Kernel.memoryAt (muxWorld (a, b))
              (constituents.agent (member2 ⟨0, Nat.zero_lt_two⟩)) 0 4)
            quiet).1 = bitAct two a
        rw [hMem0]; dsimp only [Kernel.memoryAt]; rw [hE.1]; rfl
      · change (perceptMux.act (Kernel.loop (muxWorld (a, b)) perceptMux 0 5).2
            (muxPercept (a, b) (Kernel.loop (muxWorld (a, b)) perceptMux 0 5).1)).1 = bitAct two b
        rw [hLoop 5]
        dsimp only [perceptMux, uncoupledConstituentRouterK]
        rw [hP5, hitTrue]
        change ((constituents.agent (member2 ⟨1, Nat.one_lt_two⟩)).act
            (Kernel.memoryAt (muxWorld (a, b))
              (constituents.agent (member2 ⟨1, Nat.one_lt_two⟩)) 0 5)
            hit).1 = bitAct two b
        rw [hMem1]; dsimp only [Kernel.memoryAt]; rw [hO.2]; rfl
  have hNonDecomp : ∀ (p : Bool × Bool → ℕ → Percept iface)
      (h2p : ∀ ab, isHit (p ab 2) = ab.1) (h3p : ∀ ab, isHit (p ab 3) = ab.2),
      NonDecomposableOver (mkTask p h2p h3p) constituents := fun p h2p h3p => by
    rintro ⟨cover, hCover⟩
    have hTF := hCover (true, false)
    cases hC : cover (true, false)
    · rw [hC] at hTF
      have h5 : (traceOf (mkWorld p (true, false)) evenLearner 0 5).2 = bitAct two false := hTF.2
      have hVal : (traceOf (mkWorld p (true, false)) evenLearner 0 5).2 = bitAct two true := by
        dsimp only [traceOf]
        rw [kernelActionAt_of_loop (hEvenLoop (p (true, false)) true (h2p (true, false))).2]; rfl
      exact hBitNe (h5.symm.trans hVal)
    · rw [hC] at hTF
      have h4 : (traceOf (mkWorld p (true, false)) oddLearner 0 4).2 = bitAct two true := hTF.1
      have hVal : (traceOf (mkWorld p (true, false)) oddLearner 0 4).2 = bitAct two false := by
        dsimp only [traceOf]
        rw [kernelActionAt_of_loop (hOddLoop (p (true, false)) false (h3p (true, false))).1]; rfl
      exact hBitNe (hVal.symm.trans h4)
  have hParFail : ∀ (p : Bool × Bool → ℕ → Percept iface)
      (h2p : ∀ ab, isHit (p ab 2) = ab.1) (h3p : ∀ ab, isHit (p ab 3) = ab.2)
      (r : Kernel.Agent iface),
      IsConstituentParallelProduct constituents r →
      DeterministicFails (mkTask p h2p h3p) r := fun p h2p h3p => by
    rintro _ ⟨k, member, ActChan, actProj, combine, rfl⟩
    refine ⟨(true, false), fun hMet => ?_⟩
    let prod := parallelProductAgentK (fun j => constituents.agent (member j))
      ActChan actProj combine
    have hLoop4 := natStepWorld_parallelProduct_loop (p (true, false))
      (fun j => constituents.agent (member j)) ActChan actProj combine 4
    have hLoop5 := natStepWorld_parallelProduct_loop (p (true, false))
      (fun j => constituents.agent (member j)) ActChan actProj combine 5
    have hE := hEvenLoop (p (true, false)) true (h2p (true, false))
    have hO := hOddLoop (p (true, false)) false (h3p (true, false))
    have hEqAct : Kernel.actionAt (mkWorld p (true, false)) prod 0 4 =
        Kernel.actionAt (mkWorld p (true, false)) prod 0 5 := by
      change (prod.act (Kernel.loop (mkWorld p (true, false)) prod 0 4).2
          (p (true, false) (Kernel.loop (mkWorld p (true, false)) prod 0 4).1)).1 =
        (prod.act (Kernel.loop (mkWorld p (true, false)) prod 0 5).2
          (p (true, false) (Kernel.loop (mkWorld p (true, false)) prod 0 5).1)).1
      rw [hLoop4, hLoop5]
      dsimp only [prod, parallelProductAgentK]
      congr 1
      funext j
      cases member j
      · rw [hAgF]; dsimp only [Kernel.memoryAt]; rw [hE.1, hE.2]; rfl
      · rw [hAgT]; dsimp only [Kernel.memoryAt]; rw [hO.1, hO.2]; rfl
    exact hBitNe (hMet.2.symm.trans (hEqAct.symm.trans hMet.1))
  have hClockedIsRouter : IsConstituentUncoupledRouter constituents clockedRouter :=
    ⟨2, member2, fun _ => Kernel.Act iface, fun _ a => a, fun _ _ _ => true,
      fun step _ acts => if step % 2 = 0 then acts 0 else acts 1, rfl⟩
  have hMuxIsRouter : IsConstituentUncoupledRouter constituents perceptMux :=
    ⟨2, member2, fun _ => Kernel.Act iface, fun _ a => a, fun _ _ _ => true,
      fun _ p acts => if isHit p then acts 1 else acts 0, rfl⟩
  ⟨constituents, clockedTask, muxTask, clockedWiring, clockedRouter, perceptMux,
    (by decide : 2 ≤ 6), (by decide : 2 ≤ 6),
    fun _ ab => hClockedTraceEq ab ▸ hClockedMeets () ab,
    hClockedMeets, hClockedIsRouter, hClockedTraceEq,
    hNonDecomp clockedPercept (fun ab => hHitBit ab.1) (fun ab => hHitBit ab.2),
    hParFail clockedPercept (fun ab => hHitBit ab.1) (fun ab => hHitBit ab.2),
    hMuxMeets, hMuxIsRouter,
    hNonDecomp muxPercept (fun ab => hHitBit ab.1) (fun ab => hHitBit ab.2),
    hParFail muxPercept (fun ab => hHitBit ab.1) (fun ab => hHitBit ab.2),
    fun _ _ _ _ _ _ _ res =>
      Exists.elim (res.beatsUncoupledRouter rfl clockedRouter hClockedIsRouter)
        fun idx hFail => hFail (hClockedMeets () idx),
    fun _ _ _ _ _ _ _ res =>
      Exists.elim (res.beatsUncoupledRouter rfl perceptMux hMuxIsRouter)
        fun idx hFail => hFail (hMuxMeets () idx)⟩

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
          requirePerceiving publicSolvers constituents naiveWiring candidate) :=
  let constituents : UncomposedConstituents iface :=
    { ConstituentId := Bool
      agent b := if b then oneShotFlipAgent two else constActionAgent two false }
  have hConstFree : ∀ c, IsExperienceFree (constituents.agent c) := fun
    | false => ⟨id, fun _ _ => rfl⟩
    | true => ⟨fun _ => false, fun _ _ => rfl⟩
  let member2 : Fin 2 → constituents.ConstituentId := fun j => decide (j.val = 1)
  let route : ℕ → Percept iface → Fin 2 := fun step p =>
    if (step = 3 ∧ isHit p) ∨ step = 4 then ⟨1, Nat.one_lt_two⟩ else ⟨0, Nat.zero_lt_two⟩
  let router : Kernel.Agent iface :=
    selectedOnlyConstituentRouterK (fun j => constituents.agent (member2 j)) route
  have hIsRouter : IsConstituentUncoupledRouter constituents router :=
    selectedOnlyConstituentRouterK_isUncoupledRouter constituents member2 route
  have hMeets : DeterministicMeets (twoPhaseHitTask quiet hit) ⟨fun _ : Unit => router⟩ :=
    fun _ (secret : Bool) => by
      let w := twoPhaseSwitchWorld quiet hit secret
      let j1 : Fin 2 := ⟨1, Nat.one_lt_two⟩
      have hMemFst : ∀ t : ℕ, (Kernel.memoryAt w router (0, false) t).1 = t := fun t => by
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [kernelMemoryAt_step w router (0, false) t]
          exact congrArg Nat.succ ih
      have hRouteLe2 : ∀ (t : ℕ) (p : Percept iface), t < 3 →
          route t p = ⟨0, Nat.zero_lt_two⟩ := fun t p ht =>
        ite_eq_right (fun h => h.elim
          (fun hc => Nat.ne_of_lt ht hc.1)
          (fun hc => Nat.ne_of_lt (Nat.lt_succ_of_lt ht) hc))
      have hRStep : ∀ (m : router.Memory) (p : Percept iface),
          (router.act m p).2.2 j1 =
            if decide (j1 = route m.1 p) then false else m.2 j1 := fun _ _ => rfl
      have hRAct : ∀ (m : router.Memory) (p : Percept iface),
          (router.act m p).1 =
            ((constituents.agent (member2 (route m.1 p))).act (m.2 (route m.1 p)) p).1 :=
        fun _ _ => rfl
      have hM1Le3 : ∀ t ≤ 3, (Kernel.memoryAt w router (0, false) t).2 j1 = true := by
        intro t ht
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [show (Kernel.memoryAt w router (0, false) (t + 1)).2 j1 =
              (router.act (Kernel.memoryAt w router (0, false) t)
                (Kernel.perceptAt w router (0, false) t)).2.2 j1 from
            congrArg (fun m : router.Memory => m.2 j1) (kernelMemoryAt_step _ _ _ t),
            hRStep, hMemFst t, hRouteLe2 t _ (Nat.lt_of_succ_le ht)]
          exact ih (Nat.le_of_succ_le ht)
      have hAct2 : Kernel.actionAt w router (0, false) 2 = bitAct two false := by
        unfold Kernel.actionAt
        rw [hRAct, hMemFst 2, hRouteLe2 2 _ (Nat.lt_succ_self 2)]; rfl
      have hS3 : Kernel.stateAt w router (0, false) 3 = (3, !secret) := by
        rw [show Kernel.stateAt w router (0, false) 3 =
            w.step (Kernel.stateAt w router (0, false) 2)
              (Kernel.actionAt w router (0, false) 2) from kernelStateAt_step _ _ _ 2,
          (twoPhaseSwitch_state_even quiet hit secret router).1, hAct2]
        cases secret <;> rfl
      have hM1_4 : (Kernel.memoryAt w router (0, false) 4).2 j1 = secret := by
        rw [show (Kernel.memoryAt w router (0, false) 4).2 j1 =
            (router.act (Kernel.memoryAt w router (0, false) 3)
              (Kernel.perceptAt w router (0, false) 3)).2.2 j1 from
          congrArg (fun m : router.Memory => m.2 j1) (kernelMemoryAt_step _ _ _ 3),
          hRStep, hMemFst 3]
        unfold Kernel.perceptAt
        rw [hS3]
        have hR3 : route 3 (w.percept (3, !secret)) = if secret then ⟨0, Nat.zero_lt_two⟩ else j1 :=
          by
            cases secret
            · exact ite_eq_left (Or.inl ⟨rfl, hitTrue⟩)
            · exact ite_eq_right (fun h =>
                h.elim (fun hc => Bool.noConfusion (quietFalse.symm.trans hc.2)) (by decide))
        rw [hR3]
        cases secret
        · rfl
        · exact hM1Le3 3 le_rfl
      have hAct4 : Kernel.actionAt w router (0, false) 4 = bitAct two secret := by
        unfold Kernel.actionAt
        rw [hRAct, hMemFst 4, show route 4 _ = j1 from ite_eq_left (Or.inr rfl)]
        exact congrArg (bitAct two) hM1_4
      dsimp only [twoPhaseHitTask, traceOf, twoPhaseSwitchClass]
      rw [twoPhaseSwitch_state5_snd, hAct4]
      cases secret <;> rfl
  have hClockedFail : ∀ (k : ℕ) (member : Fin k → constituents.ConstituentId)
      (ActChan : Fin k → Type) (actProj : (j : Fin k) → Kernel.Act iface → ActChan j)
      (clockedGate : Fin k → ℕ → Bool)
      (combine : ℕ → Percept iface → ((j : Fin k) → ActChan j) → Kernel.Act iface),
      DeterministicFails (twoPhaseHitTask quiet hit)
        (uncoupledConstituentRouterK (fun j => constituents.agent (member j))
          ActChan actProj (fun j step _ => clockedGate j step) combine) :=
    fun _ member ActChan actProj clockedGate combine =>
      twoPhaseHitTask_freezes_fails quiet hit _
        ((uncoupledConstituentRouterK_clocked_experienceFree
          (fun j => constituents.agent (member j)) ActChan actProj clockedGate combine
          (fun j => hConstFree (member j))).freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
  have hParFail : ∀ r, IsConstituentParallelProduct constituents r →
      DeterministicFails (twoPhaseHitTask quiet hit) r := fun _ hPar => by
    obtain ⟨k, member, ActChan, actProj, combine, rfl⟩ := hPar
    obtain ⟨idx, hFail⟩ :=
      hClockedFail k member ActChan actProj (fun _ _ => true) (fun _ _ acts => combine acts)
    exact ⟨idx, fun hMet =>
      hFail (by rw [uncoupledConstituentRouterK_alwaysOn_trace_eq]; exact hMet)⟩
  have hNonDecomp : NonDecomposableOver (twoPhaseHitTask quiet hit) constituents := by
    rintro ⟨cover, hCover⟩
    have hF := hCover true
    cases hCT : cover true
    · rw [hCT] at hF
      exact Bool.noConfusion ((constActionAgent_twoPhase_state5 two quiet hit true false).symm.trans
        hF)
    · have hAgT : constituents.agent true = oneShotFlipAgent two := rfl
      rw [hCT, hAgT] at hF
      dsimp only [twoPhaseHitTask, traceOf, twoPhaseSwitchClass] at hF
      rw [twoPhaseSwitch_state5_snd] at hF
      have hAct4 : Kernel.actionAt (twoPhaseSwitchWorld quiet hit true)
          (oneShotFlipAgent two) (0, false) 4 = bitAct two false := rfl
      rw [hAct4] at hF
      exact Bool.noConfusion hF
  ⟨constituents, router, hConstFree, hMeets, hIsRouter,
    fun hFree =>
      Exists.elim (twoPhaseHitTask_freezes_fails quiet hit router
        (hFree.freezesOnClass (twoPhaseSwitchClass quiet hit) 2))
        fun idx hFail => hFail (hMeets () idx),
    hNonDecomp, hParFail, hClockedFail,
    fun _ _ _ _ _ _ _ res =>
      Exists.elim (res.beatsUncoupledRouter rfl router hIsRouter)
        fun idx hFail => hFail (hMeets () idx)⟩

private def pacTrapLen (δ : ℚ) : ℕ :=
  Nat.log 2 δ.den + 1

private theorem pacTrapLen_pos (δ : ℚ) : 0 < pacTrapLen δ :=
  Nat.succ_pos _

private theorem inv_two_pow_pacTrapLen_le {δ : ℚ} (hPos : 0 < δ) :
    (1 : ℚ) / ((2 ^ pacTrapLen δ : ℕ) : ℚ) ≤ δ :=
  let hDenLt := Nat.lt_pow_succ_log_self Nat.one_lt_two δ.den
  let hDenPosQ : (0 : ℚ) < (δ.den : ℚ) := Nat.cast_pos'.mpr δ.den_pos
  let hPowPosQ : (0 : ℚ) < ((2 ^ pacTrapLen δ : ℕ) : ℚ) :=
    Nat.cast_pos'.mpr (Nat.two_pow_pos _)
  let hOneLeNum : (1 : ℚ) ≤ (δ.num : ℚ) := by
    have h1 : (1 : ℤ) ≤ δ.num := Int.add_one_le_iff.mpr (Rat.num_pos.mpr hPos)
    exact_mod_cast h1
  let hStep1 : (1 : ℚ) / ((2 ^ pacTrapLen δ : ℕ) : ℚ) ≤ (1 : ℚ) / (δ.den : ℚ) := by
    rw [div_le_div_iff₀ hPowPosQ hDenPosQ, one_mul, one_mul]
    exact Nat.cast_le.mpr (Nat.le_of_lt hDenLt)
  le_trans hStep1
    (le_trans (div_le_div_of_nonneg_right hOneLeNum (le_of_lt hDenPosQ))
      (le_of_eq (Rat.num_div_den δ)))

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
    dsimp only [pacBitsNat]
    cases h0 : f 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.testBit_zero,
        Nat.mul_mod_right]
      rfl
    · simp only [↓reduceIte, Nat.testBit_zero, Nat.mul_add_mod]
      rfl
  | n + 1, j + 1, hj => by
    dsimp only [pacBitsNat]
    cases h0 : f 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.testBit_succ,
        Nat.mul_div_right _ (by decide : 0 < 2)]
      exact pacBitsNat_testBit (fun i => f (i + 1)) n j (Nat.lt_of_succ_lt_succ hj)
    · simp only [↓reduceIte, Nat.testBit_succ, Nat.mul_add_div (by decide : 0 < 2)]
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

private theorem pacTrapWorld_stateAt_succ_snd {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (idx : Option ℕ × ℕ) (a : Kernel.Agent iface) (t : ℕ) :
    (Kernel.stateAt (pacTrapWorld two quiet hit idx) a (0, true) (t + 1)).2 =
      ((Kernel.stateAt (pacTrapWorld two quiet hit idx) a (0, true) t).2 &&
        decide (((Kernel.actionAt (pacTrapWorld two quiet hit idx) a (0, true) t).val == 1) =
          idx.2.testBit (Kernel.stateAt (pacTrapWorld two quiet hit idx) a (0, true) t).1)) :=
  rfl

private theorem pacTrapLearner_memory {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (isHit : Percept iface → Bool) (k : ℕ) (seed : Fin (2 ^ k)) :
    MemoryWithin (pacTrapLearner two isHit k seed) (k + 4) := by
  have hBound : 2 * (k + 4) ≤ 2 ^ (k + 4) := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ (k + 3)) 2]
    exact Nat.mul_le_mul_left 2 (Nat.lt_two_pow_self (n := k + 3))
  refine ⟨⟨fun m => ⟨2 * m.1.val + (if m.2 then 1 else 0), by
      have h1 : 2 * (m.1.val + 1) ≤ 2 ^ (k + 4) :=
        Nat.le_trans (Nat.mul_le_mul_left 2 m.1.isLt) hBound
      cases m.2
      · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left m.1.isLt (by decide)) hBound
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * m.1.val + 1)) h1⟩, ?_⟩⟩
  rintro ⟨t1, b1⟩ ⟨t2, b2⟩ hEq
  have hVal := congrArg Fin.val hEq
  dsimp only at hVal
  have hMod := congrArg (· % 2) hVal
  have hDiv := congrArg (· / 2) hVal
  cases b1 <;> cases b2
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
      Nat.mul_div_right _ (by decide : 0 < 2)] at hDiv
    exact Prod.ext (Fin.ext hDiv) rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
      Nat.mul_mod_right, Nat.mul_add_mod] at hMod
    exact Nat.noConfusion hMod
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
      Nat.mul_mod_right, Nat.mul_add_mod] at hMod
    exact Nat.noConfusion hMod
  · simp only [↓reduceIte, Nat.mul_add_div (by decide : 0 < 2),
      Nat.div_eq_of_lt (by decide : 1 < 2), Nat.add_zero] at hDiv
    exact Prod.ext (Fin.ext hDiv) rfl

private theorem pacTrapLearner_mem {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true)
    (k : ℕ) (seed : Fin (2 ^ k)) (idx : Option ℕ × ℕ) : ∀ (t : ℕ) (ht : t ≤ k + 3),
    Kernel.memoryAt (pacTrapWorld two quiet hit idx) (pacTrapLearner two isHit k seed) (0, true) t =
      (⟨t, Nat.lt_succ_of_le ht⟩, if k + 1 < t then decide (idx.1 = some (k + 1)) else false)
  | 0, _ => rfl
  | t + 1, ht => by
    have ih := pacTrapLearner_mem two quiet hit isHit quietFalse hitTrue k seed idx t
      (Nat.le_of_succ_le ht)
    rw [show Kernel.memoryAt (pacTrapWorld two quiet hit idx)
        (pacTrapLearner two isHit k seed) (0, true) (t + 1) =
        ((pacTrapLearner two isHit k seed).act
          (Kernel.memoryAt (pacTrapWorld two quiet hit idx)
            (pacTrapLearner two isHit k seed) (0, true) t)
          (Kernel.perceptAt (pacTrapWorld two quiet hit idx)
            (pacTrapLearner two isHit k seed) (0, true) t)).2 from kernelMemoryAt_step _ _ _ t,
      ih, pacTrapWorld_percept_eq]
    have hLt : t + 1 < k + 4 := Nat.lt_succ_of_le ht
    dsimp only [pacTrapLearner]
    refine Prod.ext (by simp only [hLt, ↓reduceDIte]) ?_
    by_cases hEqK1 : t = k + 1
    · subst hEqK1
      rw [ite_eq_left rfl, ite_eq_left (Nat.lt_succ_self _)]
      by_cases hCue : idx.1 = some (k + 1)
      · rw [ite_eq_left hCue, decide_eq_true hCue, hitTrue]
      · rw [ite_eq_right hCue, decide_eq_false hCue, quietFalse]
    · rw [ite_eq_right hEqK1]
      by_cases hGt : k + 1 < t
      · rw [ite_eq_left hGt, ite_eq_left (Nat.lt_succ_of_lt hGt)]
      · have hNotGt' : ¬ k + 1 < t + 1 := fun h => hGt (Nat.lt_of_le_of_ne
          (Nat.le_of_lt_succ h) (Ne.symm hEqK1))
        rw [ite_eq_right hGt, ite_eq_right hNotGt']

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
    have ih := pacTrapLearner_trapState two quiet hit isHit quietFalse hitTrue k seed idx t
      (Nat.le_of_succ_le ht)
    have hMem := pacTrapLearner_mem two quiet hit isHit quietFalse hitTrue k seed idx t
      (Nat.le_trans (Nat.le_of_succ_le ht) (Nat.le_add_right k 3))
    have hFst := pacTrapWorld_state_fst two quiet hit idx (pacTrapLearner two isHit k seed) t
    have hLtK : t < k := Nat.lt_of_succ_le ht
    have hAct : Kernel.actionAt (pacTrapWorld two quiet hit idx)
        (pacTrapLearner two isHit k seed) (0, true) t =
        bitAct two (seed.val.testBit t) := by
      unfold Kernel.actionAt
      rw [hMem]
      dsimp only [pacTrapLearner]
      rw [ite_eq_left hLtK]
    rw [pacTrapWorld_stateAt_succ_snd, hAct, hFst, Bool.and_eq_true, ih, decide_eq_true_eq]
    have hBitVal : ((bitAct two (seed.val.testBit t)).val == 1) = seed.val.testBit t := by
      cases seed.val.testBit t <;> rfl
    rw [hBitVal]
    constructor
    · rintro ⟨hPrev, hCurr⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hLt | rfl
      · exact hPrev j hLt
      · exact hCurr
    · intro hAll
      exact ⟨fun j hj => hAll j (Nat.lt_succ_of_lt hj), hAll t (Nat.lt_succ_self t)⟩

private theorem pacTrapLearner_act_readout {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (isHit : Percept iface → Bool) (k : ℕ) (seed : Fin (2 ^ k)) (seen : Bool)
    (p : Percept iface) :
    ((pacTrapLearner two isHit k seed).act (⟨k + 3, Nat.lt_succ_self (k + 3)⟩, seen) p).1 =
      bitAct two seen := by
  dsimp only [pacTrapLearner]
  rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right k 3)), ite_eq_left rfl]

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
          ¬ Goal δ i (traceOf (family.world i) det (family.start i))) :=
  let family := pacTrapClass two quiet hit
  let horizon : ℚ → ℕ := fun δ => pacTrapLen δ + 3
  let Within : ℚ → Kernel.Agent iface → Prop := fun δ a => MemoryWithin a (pacTrapLen δ + 4)
  let Seed : ℚ → Type := fun δ => Fin (2 ^ pacTrapLen δ)
  let dist : ∀ δ, 0 < δ → δ ≤ (1 : ℚ) / 4 → SeedDist (Seed δ) :=
    fun δ _ _ => uniformFinDist (2 ^ pacTrapLen δ) (Nat.two_pow_pos (pacTrapLen δ))
  let Goal : (δ : ℚ) → (index : family.Index) →
      (ℕ → (family.world index).State × Kernel.Act iface) → Prop :=
    fun δ idx tr =>
      (tr (pacTrapLen δ)).1.2 = false ∧
      (tr (pacTrapLen δ + 3)).2 = bitAct two (decide (idx.1 = some (pacTrapLen δ + 1)))
  have hBitNe : bitAct two false ≠ bitAct two true := fun hEq =>
    Nat.noConfusion (congrArg Fin.val hEq)
  have hNoneNe : ∀ n : ℕ, (none : Option ℕ) ≠ some n := fun _ h => by cases h
  have hWorldInj : ∀ {i₁ i₂ : Option ℕ × ℕ},
      pacTrapWorld two quiet hit i₁ = pacTrapWorld two quiet hit i₂ → i₁ = i₂ :=
    fun {i₁ i₂} hw => by
      rcases i₁ with ⟨c1, tr1⟩
      rcases i₂ with ⟨c2, tr2⟩
      have hStep := eq_of_heq (Kernel.World.mk.inj hw).2.1
      have hPercept := eq_of_heq (Kernel.World.mk.inj hw).2.2
      have hTrEq : tr1 = tr2 := Nat.eq_of_testBit_eq fun t => by
        have hEv := congrArg Prod.snd (congrFun (congrFun hStep (t, true)) (bitAct two true))
        dsimp only [pacTrapWorld, bitAct] at hEv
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
            have hEv := congrArg isHit (congrFun hPercept (b, true))
            dsimp only [pacTrapWorld] at hEv
            rw [ite_eq_right (hNoneNe b), ite_eq_left rfl, quietFalse, hitTrue] at hEv
            exact Bool.noConfusion hEv
        | some a =>
          cases c2 with
          | none =>
            have hEv := congrArg isHit (congrFun hPercept (a, true))
            dsimp only [pacTrapWorld] at hEv
            rw [ite_eq_left rfl, ite_eq_right (hNoneNe a), hitTrue, quietFalse] at hEv
            exact Bool.noConfusion hEv
          | some b =>
            by_cases hab : a = b
            · rw [hab]
            · have hEv := congrArg isHit (congrFun hPercept (a, true))
              dsimp only [pacTrapWorld] at hEv
              rw [ite_eq_left rfl, ite_eq_right (fun h => hab (Option.some.inj h).symm),
                hitTrue, quietFalse] at hEv
              exact Bool.noConfusion hEv
      exact Prod.ext hCEq hTrEq
  let solver0 : Kernel.Agent iface := constActionAgent two false
  have hSolverWithin : ∀ δ, Within δ solver0 := fun _ =>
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
        (pacTrapLen δ + 3)).2 = bitAct two (decide (idx.1 = some (pacTrapLen δ + 1))) :=
    fun δ s idx => by
      have hMem := pacTrapLearner_mem two quiet hit isHit quietFalse hitTrue
        (pacTrapLen δ) s idx (pacTrapLen δ + 3) le_rfl
      dsimp only [traceOf, Kernel.actionAt, candidate]
      rw [hMem, ite_eq_left (Nat.add_lt_add_left (by decide : 1 < 3) (pacTrapLen δ))]
      exact pacTrapLearner_act_readout two isHit (pacTrapLen δ) s
        (decide (idx.1 = some (pacTrapLen δ + 1))) _
  have hCandFailIff : ∀ (δ : ℚ) (idx : Option ℕ × ℕ) (s : Seed δ),
      ¬ Goal δ idx (traceOf (pacTrapWorld two quiet hit idx) ((candidate δ).agent s) (0, true)) ↔
        s = ⟨idx.2 % 2 ^ pacTrapLen δ, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := fun δ idx s =>
    have hTrap := pacTrapLearner_trapState two quiet hit isHit quietFalse hitTrue
      (pacTrapLen δ) s idx (pacTrapLen δ) le_rfl
    have hMod := testBit_eq_iff_eq_mod_two_pow (k := pacTrapLen δ) (b := idx.2) s.isLt
    ⟨fun hFail =>
      Fin.ext (hMod.mp (hTrap.mp (match hB : (Kernel.stateAt (pacTrapWorld two quiet hit idx)
          (pacTrapLearner two isHit (pacTrapLen δ) s) (0, true) (pacTrapLen δ)).2 with
        | false => False.elim (hFail ⟨hB, hCandReadout δ s idx⟩)
        | true => rfl))),
     fun hEq hMet =>
      Bool.noConfusion ((hTrap.mpr (hMod.mpr (congrArg Fin.val hEq))).symm.trans hMet.1)⟩
  have hRivalFailsPair : ∀ (δ : ℚ) (rival : Kernel.Agent iface),
      IsActiveRival .monolithicTrackB family (Within δ) (pacTrapLen δ) 0 false
        (publicSolvers δ) constituents (naiveWiring δ) rival →
      ¬ Goal δ (none, 0) (traceOf (pacTrapWorld two quiet hit (none, 0)) rival (0, true)) ∨
      ¬ Goal δ (some (pacTrapLen δ + 1), 0)
          (traceOf (pacTrapWorld two quiet hit (some (pacTrapLen δ + 1), 0)) rival (0, true)) :=
    fun δ rival hRiv => by
      let k := pacTrapLen δ
      let w0 := pacTrapWorld two quiet hit (none, 0)
      let w1 := pacTrapWorld two quiet hit (some (k + 1), 0)
      have hPer0 : ∀ t, Kernel.perceptAt w0 rival (0, true) t = quiet := fun t =>
        (pacTrapWorld_percept_eq two quiet hit (none, 0) rival t).trans (ite_eq_right (hNoneNe t))
      have hPer1 : ∀ t, t ≠ k + 1 → Kernel.perceptAt w1 rival (0, true) t = quiet := fun t hne =>
        (pacTrapWorld_percept_eq two quiet hit (some (k + 1), 0) rival t).trans
          (ite_eq_right fun h => hne (Option.some.inj h).symm)
      have hNeK3 : k + 3 ≠ k + 1 := Nat.ne_of_gt (Nat.add_lt_add_left (by decide : 1 < 3) k)
      have hActEqFails :
          Kernel.actionAt w0 rival (0, true) (k + 3) = Kernel.actionAt w1 rival (0, true) (k + 3) →
          ¬ Goal δ (none, 0) (traceOf w0 rival (0, true)) ∨
          ¬ Goal δ (some (k + 1), 0) (traceOf w1 rival (0, true)) := fun hEq => by
        by_cases h0 : Goal δ (none, 0) (traceOf w0 rival (0, true))
        · right
          intro h1
          have hA0 : Kernel.actionAt w0 rival (0, true) (k + 3) = bitAct two false :=
            h0.2.trans (congrArg (bitAct two) (decide_eq_false (hNoneNe _)))
          have hA1 : Kernel.actionAt w1 rival (0, true) (k + 3) = bitAct two true :=
            h1.2.trans (congrArg (bitAct two) (decide_eq_true rfl))
          exact hBitNe (hA0.symm.trans (hEq.trans hA1))
        · exact Or.inl h0
      have hFreeFails : ∀ (a : Kernel.Agent iface), IsExperienceFree a →
          Kernel.actionAt w0 a (0, true) (k + 3) = Kernel.actionAt w1 a (0, true) (k + 3) :=
        fun a hFree => Exists.elim hFree fun adv hLaw => by
          have hMemEq : ∀ t,
              Kernel.memoryAt w0 a (0, true) t = Kernel.memoryAt w1 a (0, true) t := by
            intro t
            induction t with
            | zero => rfl
            | succ t ih =>
              exact (kernelMemoryAt_step w0 a (0, true) t).trans
                ((hLaw _ _).trans ((congrArg adv ih).trans
                  ((hLaw _ _).symm.trans (kernelMemoryAt_step w1 a (0, true) t).symm)))
          unfold Kernel.actionAt
          rw [hMemEq (k + 3), pacTrapWorld_percept_eq, pacTrapWorld_percept_eq,
            ite_eq_right (hNoneNe _), ite_eq_right (fun h => hNeK3 (Option.some.inj h).symm)]
      rcases hRiv with hFree | ⟨rule, hReact⟩ | ⟨hFalse, _⟩ | hExt |
          ⟨_, _, rfl⟩ | ⟨hScope, _⟩ | ⟨hScope, _⟩ | ⟨hScope, _⟩
      · exact hActEqFails (hFreeFails rival hFree)
      · refine hActEqFails ?_
        unfold Kernel.actionAt
        rw [hReact, hReact, hPer0 (k + 3), hPer1 (k + 3) hNeK3]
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
            have htLt : t < k := Nat.lt_of_succ_le ht
            rw [kernelMemoryAt_step w0 rival (0, true) t, kernelMemoryAt_step w1 rival (0, true) t,
              ih (Nat.le_of_lt htLt), hPer0 t, hPer1 t (Nat.ne_of_lt (Nat.lt_succ_of_lt htLt))]
        refine (hFroz (none, 0)).actionAt_eq_of_recent_eq (later := 3) (hMemEq k le_rfl)
          fun j hle hwin => ?_
        have hj : j = 3 := Nat.le_antisymm hle hwin
        subst hj
        change Kernel.perceptAt w0 rival (0, true) (k + 3) =
          Kernel.perceptAt w1 rival (0, true) (k + 3)
        rw [hPer0 (k + 3), hPer1 (k + 3) hNeK3]
      · exact hActEqFails (hFreeFails solver0 hSolverFree)
      · exact Frame2Scope.noConfusion hScope
      · exact Frame2Scope.noConfusion hScope
      · exact Frame2Scope.noConfusion hScope
  ⟨family, horizon, Goal,
    fun δ _ _ _ hEq hG => by
      dsimp only [Goal, horizon] at hEq hG ⊢
      rw [← hEq (pacTrapLen δ) (Nat.le_add_right _ 3), ← hEq (pacTrapLen δ + 3) le_rfl]
      exact hG,
    fun _ _ _ hw _ _ hG => by have hEq := hWorldInj hw; subst hEq; exact hG,
    (1 : ℚ) / 4, Seed, dist, Within, pacTrapLen, fun _ => 0,
    publicSolvers, constituents, naiveWiring, candidate,
    { maxFailBoundPos := quarter_bounds.1
      maxFailBoundLtOne := quarter_bounds.2.2
      cutoffPos := fun δ _ _ => pacTrapLen_pos δ
      atDelta := fun δ hPos hLe =>
        have hLtHalf : δ < (1 : ℚ) / 2 := lt_of_le_of_lt hLe quarter_bounds.2.1
        { cutoffPos := pacTrapLen_pos δ
          beforeHorizon := Nat.lt_add_of_pos_right (by decide : 0 < 3)
          candidateMeets := fun idx => by
            dsimp only [dist, family, pacTrapClass]
            rw [uniformFinDist_failProb_eq_singleton (Nat.two_pow_pos (pacTrapLen δ))
              ⟨idx.2 % 2 ^ pacTrapLen δ, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ _
              (hCandFailIff δ idx)]
            exact inv_two_pow_pacTrapLen_le hPos
          candidateWithin := fun s => pacTrapLearner_memory two isHit (pacTrapLen δ) s
          beatsUnionRivalMixture := fun _ rivalDist rival hMix hMet =>
            let p0 : _ → Prop := fun s =>
              ¬ Goal δ (none, 0)
                (traceOf (pacTrapWorld two quiet hit (none, 0)) (rival.agent s) (0, true))
            let p1 : _ → Prop := fun s =>
              ¬ Goal δ (some (pacTrapLen δ + 1), 0)
                (traceOf (pacTrapWorld two quiet hit (some (pacTrapLen δ + 1), 0))
                  (rival.agent s) (0, true))
            have hOneLe : (1 : ℚ) ≤ δ + δ :=
              le_trans (le_of_eq rivalDist.failProb_univ.symm)
                (le_trans
                  (rivalDist.failProb_mono fun s hs _ =>
                    hRivalFailsPair δ (rival.agent s) (hMix s hs))
                  (le_trans (rivalDist.failProb_union_le p0 p1)
                    (add_le_add (hMet (none, 0)) (hMet (some (pacTrapLen δ + 1), 0)))))
            not_lt_of_ge hOneLe (add_halves (1 : ℚ) ▸ add_lt_add hLtHalf hLtHalf)
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h } },
    fun N =>
      let q : ℕ := 2 ^ (N + 2)
      let hQPosN : 0 < q := Nat.two_pow_pos (N + 2)
      let δ : ℚ := ⟨1, q, Nat.ne_of_gt hQPosN, Nat.coprime_one_left q⟩
      have hDeltaEq : δ = (1 : ℚ) / (q : ℚ) := (Rat.num_div_den δ).symm
      have hQPos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos'.mpr hQPosN
      have hFourLeQ : (4 : ℚ) ≤ (q : ℚ) :=
        (Nat.cast_ofNat (n := 4) (R := ℚ)).symm ▸
          Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_add_left 2 N))
      ⟨δ, hDeltaEq ▸ div_pos zero_lt_one hQPos,
        hDeltaEq.symm ▸ (div_le_iff₀ hQPos).mpr
          (le_trans (le_of_eq (div_mul_cancel₀ (1 : ℚ) (by decide : (4 : ℚ) ≠ 0)).symm)
            (mul_le_mul_of_nonneg_left hFourLeQ (le_of_lt quarter_bounds.1))),
        by
          change N ≤ Nat.log 2 q + 1 + 3
          rw [Nat.log_pow Nat.one_lt_two (N + 2)]
          exact Nat.le_add_right N 6⟩,
    fun δ _ _ det =>
      let k := pacTrapLen δ
      let bad : ℕ := pacBitsNat
        (fun j =>
          (Kernel.actionAt (pacTrapWorld two quiet hit (none, 0)) det (0, true) j).val == 1) k
      ⟨(none, bad), fun hMet => by
        have hMemEq : ∀ t,
            Kernel.memoryAt (pacTrapWorld two quiet hit (none, bad)) det (0, true) t =
              Kernel.memoryAt (pacTrapWorld two quiet hit (none, 0)) det (0, true) t := by
          intro t
          induction t with
          | zero => rfl
          | succ t ih =>
            rw [kernelMemoryAt_step (pacTrapWorld two quiet hit (none, bad)) det (0, true) t,
              kernelMemoryAt_step (pacTrapWorld two quiet hit (none, 0)) det (0, true) t,
              ih, pacTrapWorld_percept_eq, pacTrapWorld_percept_eq]
        have hActEq : ∀ t,
            Kernel.actionAt (pacTrapWorld two quiet hit (none, bad)) det (0, true) t =
              Kernel.actionAt (pacTrapWorld two quiet hit (none, 0)) det (0, true) t := fun t => by
          unfold Kernel.actionAt
          rw [hMemEq t, pacTrapWorld_percept_eq, pacTrapWorld_percept_eq]
        have hTrapTrue : ∀ t, t ≤ k →
            (Kernel.stateAt (pacTrapWorld two quiet hit (none, bad)) det (0, true) t).2 = true := by
          intro t ht
          induction t with
          | zero => rfl
          | succ t ih =>
            have hFst := pacTrapWorld_state_fst two quiet hit (none, bad) det t
            have htLt : t < k := Nat.lt_of_succ_le ht
            rw [pacTrapWorld_stateAt_succ_snd, ih (Nat.le_of_lt htLt), hFst,
              hActEq t, pacBitsNat_testBit _ k t htLt]
            exact (Bool.true_and _).trans (decide_eq_true rfl)
        exact Bool.noConfusion ((hTrapTrue k le_rfl).symm.trans hMet.1)⟩⟩

end AcornVerif.Frame2
