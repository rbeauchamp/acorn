module

public import Acorn.Composition
public import Acorn.Poly
public import AcornVerif.Comparators
public import AcornVerif.Frame2
public import AcornVerif.NonInterference
public import AcornVerif.PolyKernel

@[expose] public section

namespace AcornVerif.Targets.TrackBRung
open Acorn Acorn.Poly Acorn.Composition Acorn.Checkpoint
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference

structure TrackBCandidate (Seed : Type) (iface : PolyInterface) where
  seeded : SeededPolyAgent Seed iface
  maxBytes : Nat
  workPerStep : Nat
  departures : List Departure

structure TrackBRungSpec (Seed : Type) [Nonempty Seed] (iface : PolyInterface) where
  scope : Frame2Scope
  task : PolyTask iface
  Within : PolyAgent iface → Prop
  cutoff : ℕ
  horizon : ℕ
  beforeHorizon : cutoff < horizon
  requirePerceiving : Bool
  publicSolvers : PolyPublicSolverClass iface Within
  constituents : PolyUncomposedConstituents iface
  naiveWiring : PolySoundNaiveWiring iface Within

def PolyCodecBounded {iface : PolyInterface} (agent : PolyAgent iface) (maxBytes : Nat) : Prop :=
  ∃ fmt : Format agent.Memory, fmt.Exact ∧ ∀ m, (fmt.encode m).length ≤ maxBytes

def PolyStateGoal {iface : PolyInterface} (task : PolyTask iface) (index : task.family.Index)
    (states : ℕ → (task.family.world index).State) : Prop :=
  ∃ actions : ℕ → PolyAction iface, task.Goal index (fun t => (states t, actions t))

structure TrackBRungStatement {Seed : Type} [Nonempty Seed] {iface : PolyInterface}
    (spec : TrackBRungSpec Seed iface) (candidate : TrackBCandidate Seed iface) : Prop where
  frame2 : PolyResult spec.scope spec.task spec.Within spec.cutoff spec.horizon
    spec.requirePerceiving spec.publicSolvers spec.constituents spec.naiveWiring candidate.seeded
  actionPermInvariant : ∀ index : spec.task.family.Index,
    PolyPermInvariantGoal (spec.task.family.world index) (spec.task.family.start index)
      (PolyStateGoal spec.task index) candidate.seeded.agent
  codecBounded : ∀ seed : Seed, PolyCodecBounded (candidate.seeded.agent seed) candidate.maxBytes

theorem TrackBRungStatement.refuses_experienceFree {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    (free : PolyExperienceFree (candidate.seeded.agent seed)) : False :=
  holds.frame2.refuses_experienceFree seed free

theorem TrackBRungStatement.refuses_frozen {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    (frozen : PolyFreezesOnClass spec.task.family (candidate.seeded.agent seed) spec.cutoff) :
    False :=
  holds.frame2.refuses_frozen seed frozen

theorem TrackBRungStatement.refuses_publicSolver {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    (p : spec.publicSolvers.Params) (hadm : spec.publicSolvers.Admissible p)
    (hEq : candidate.seeded.agent seed = spec.publicSolvers.solver p) : False :=
  holds.frame2.refuses_publicSolver seed p hadm hEq

private theorem polyWorld_step_heq {iface : PolyInterface} {w₁ w₂ : PolyWorld iface} (h : w₁ = w₂) :
    HEq w₁.step w₂.step := by
  cases h
  rfl

def polyTwoPhaseHitTask {iface : PolyInterface} (quiet hit : PolyPercept iface) :
    PolyTask iface where
  family := polyTwoPhaseClass quiet hit
  Goal _ tr := (tr 5).1.2 = true
  sameWorld first second hw _ trace holds := by
    cases first <;> cases second
    · exact holds
    · exfalso
      have hStep : (polyTwoPhaseWorld quiet hit false).step =
          (polyTwoPhaseWorld quiet hit true).step := eq_of_heq (polyWorld_step_heq hw)
      have hEval := congrFun (congrFun hStep (2, false)) ⟨0, iface.maxActions.positive⟩
      simp [polyTwoPhaseWorld] at hEval
    · exfalso
      have hStep : (polyTwoPhaseWorld quiet hit true).step =
          (polyTwoPhaseWorld quiet hit false).step := eq_of_heq (polyWorld_step_heq hw)
      have hEval := congrFun (congrFun hStep (2, false)) ⟨0, iface.maxActions.positive⟩
      simp [polyTwoPhaseWorld] at hEval
    · exact holds

theorem polyTwoPhaseHitTask_freezes_fails {iface : PolyInterface} (quiet hit : PolyPercept iface)
    (rival : PolyAgent iface) (frozen : PolyFreezesOnClass (polyTwoPhaseClass quiet hit) rival 2) :
    PolyDeterministicFails (polyTwoPhaseHitTask quiet hit) rival := by
  by_contra hAll
  have hFalse : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 5).2 =
      true := by
    apply Classical.byContradiction
    intro hNe
    exact hAll ⟨false, hNe⟩
  have hTrue : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 5).2 =
      true := by
    apply Classical.byContradiction
    intro hNe
    exact hAll ⟨true, hNe⟩
  obtain ⟨advance, law⟩ := frozen false
  have hEq2 : PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2 =
      PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2 :=
    congrArg Prod.snd (polyTwoPhase_step2_eq quiet hit rival)
  have lawT : ∀ (later : ℕ) (percept : PolyPercept iface),
      (rival.act (Kernel.advanced advance
          (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2) later)
          percept).2 =
        advance (Kernel.advanced advance
          (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2) later) := by
    rw [← hEq2]
    exact law
  have hm4F : PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4 =
      Kernel.advanced advance
        (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2) 2 :=
    (PolyKernel.memoryAt_add (polyTwoPhaseWorld quiet hit false) rival (0, false) 2 2).trans
      (PolyFreezesFrom.memoryAt_eq law _ _ 2)
  have hm4T : PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4 =
      Kernel.advanced advance
        (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2) 2 :=
    ((PolyKernel.memoryAt_add (polyTwoPhaseWorld quiet hit true) rival (0, false) 2 2).trans
      (PolyFreezesFrom.memoryAt_eq lawT _ _ 2)).trans (by rw [← hEq2])
  have hS4F := (polyTwoPhase_state_even quiet hit false rival).2
  have hS4T := (polyTwoPhase_state_even quiet hit true rival).2
  have hAct4 : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4 =
      PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4 := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS4F, hS4T, hm4F, hm4T]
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

theorem polyTwoPhaseHitTask_reactive_fails {iface : PolyInterface} (quiet hit : PolyPercept iface)
    (rival : PolyAgent iface) (react : PolyReactive rival) :
    PolyDeterministicFails (polyTwoPhaseHitTask quiet hit) rival := by
  obtain ⟨rule, hRule⟩ := react
  by_contra hAll
  have hFalse : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 5).2 =
      true := by
    apply Classical.byContradiction
    intro hNe
    exact hAll ⟨false, hNe⟩
  have hTrue : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 5).2 =
      true := by
    apply Classical.byContradiction
    intro hNe
    exact hAll ⟨true, hNe⟩
  have hS4F := (polyTwoPhase_state_even quiet hit false rival).2
  have hS4T := (polyTwoPhase_state_even quiet hit true rival).2
  have hActF : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4 =
      rule quiet := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS4F]
    exact hRule _ quiet
  have hActT : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4 =
      rule quiet := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS4T]
    exact hRule _ quiet
  have hStepF : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 5).2 =
      decide ((rule quiet).val = 0) := by
    change ((polyTwoPhaseWorld quiet hit false).step
      (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4)
      (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4)).2 = _
    rw [hS4F, hActF]
    rfl
  have hStepT : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 5).2 =
      decide ((rule quiet).val = 1) := by
    change ((polyTwoPhaseWorld quiet hit true).step
      (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4)
      (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4)).2 = _
    rw [hS4T, hActT]
    rfl
  rw [hStepF] at hFalse
  rw [hStepT] at hTrue
  have h0 : (rule quiet).val = 0 := of_decide_eq_true hFalse
  have h1 : (rule quiet).val = 1 := of_decide_eq_true hTrue
  omega

def draftPolyInterface : PolyInterface where
  maxActions := ⟨2, by decide⟩
  maxTokens := 0
  maxScalars := 0
  signalCount := 0

def draftQuietPercept : PolyPercept draftPolyInterface where
  obs := ⟨[], by decide, #v[], #v[]⟩
  available := ActionMask.all draftPolyInterface.maxActions
  reward := .zero
  signals := #v[]

def draftHitPercept : PolyPercept draftPolyInterface where
  obs := ⟨[], by decide, #v[], #v[]⟩
  available := ActionMask.all draftPolyInterface.maxActions
  reward := .one
  signals := #v[]

def draftIsHit (percept : PolyPercept draftPolyInterface) : Bool :=
  percept.reward == .one

def draftConstPolyAgent : PolyAgent draftPolyInterface where
  Memory := Unit
  initial := ()
  act _ percept := (percept.available.firstLegal, ())
  legal _ percept := percept.available.firstLegal_allowed

theorem draftPermuteAll (π : ActionPerm draftPolyInterface.maxActions.word.toNat) :
    permuteActionMask π (ActionMask.all draftPolyInterface.maxActions) =
      ActionMask.all draftPolyInterface.maxActions := by
  cases h : permuteActionMask π (ActionMask.all draftPolyInterface.maxActions) with
  | mk allowed _ =>
    have hEq : allowed = Vector.replicate draftPolyInterface.maxActions.word.toNat true := by
      apply Vector.ext
      intro i hi
      have hGet := congrArg (fun m => m.allowed[i]'hi) h
      simpa [permuteActionMask, ActionMask.all] using hGet.symm
    subst hEq
    rfl

private theorem permuteActionMask_id {maxActions : Word.Count} (mask : ActionMask maxActions) :
    permuteActionMask (ActionPerm.id maxActions.word.toNat) mask = mask := by
  cases mask with
  | mk allowed nonempty =>
    cases h : permuteActionMask (ActionPerm.id maxActions.word.toNat) ⟨allowed, nonempty⟩ with
    | mk allowed' _ =>
      have hEq : allowed' = allowed := by
        apply Vector.ext
        intro i hi
        have hGet := congrArg (fun m => m.allowed[i]'hi) h
        simpa [permuteActionMask, ActionPerm.id] using hGet.symm
      subst hEq
      rfl

private theorem loop_permutePolyWorld_id {iface : PolyInterface} (world : PolyWorld iface)
    (agent : PolyAgent iface) (start : world.State) (t : ℕ) :
    PolyKernel.loop (permutePolyWorld (ActionPerm.id iface.maxActions.word.toNat) world)
      agent start t = PolyKernel.loop world agent start t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change PolyKernel.interact
        (permutePolyWorld (ActionPerm.id iface.maxActions.word.toNat) world) agent
        (PolyKernel.loop (permutePolyWorld (ActionPerm.id iface.maxActions.word.toNat) world)
          agent start t) =
      PolyKernel.interact world agent (PolyKernel.loop world agent start t)
    rw [ih]
    generalize PolyKernel.loop world agent start t = pair
    have hPer : permutePolyPercept (ActionPerm.id iface.maxActions.word.toNat)
        (world.percept pair.1) = world.percept pair.1 := by
      cases hP : world.percept pair.1 with
      | mk obs available reward signals =>
        simp [permutePolyPercept, permuteActionMask_id]
    simp only [PolyKernel.interact, permutePolyWorld, hPer]
    rfl

theorem draftTwo : 2 ≤ draftPolyInterface.maxActions.word.toNat := by decide

def draftLearner : PolyAgent draftPolyInterface :=
  polyTwoBitLearner draftTwo draftIsHit

private theorem draftStep_eq (π : ActionPerm draftPolyInterface.maxActions.word.toNat)
    (secret : Bool) (st : ℕ × Bool) (mem : Bool × Bool) :
    PolyKernel.interact
        (permutePolyWorld π (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))
        draftLearner (st, mem) =
      (if st.1 = 2 ∨ st.1 = 4 then
          (st.1 + 1, decide ((π.invFun (polyBitAct draftTwo mem.2)).val =
            if secret then 1 else 0))
        else (st.1 + 1, false),
        (!mem.1, if mem.1 then (if st.2 then mem.2 else !mem.2) else mem.2)) := by
  have hMask := draftPermuteAll π
  have hHitQ : draftIsHit draftQuietPercept = false := by decide
  have hAll : ∀ a : PolyAction draftPolyInterface,
      (ActionMask.all draftPolyInterface.maxActions).allowed[a] = true :=
    fun a => ActionMask.all_legal a
  change ((permutePolyWorld π (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret)).step st
      (draftLearner.act mem
        (permutePolyPercept π (if st.2 then draftHitPercept else draftQuietPercept))).1,
      (draftLearner.act mem
        (permutePolyPercept π (if st.2 then draftHitPercept else draftQuietPercept))).2) = _
  cases st.2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, permutePolyPercept, draftQuietPercept,
      draftHitPercept, hMask, draftLearner, polyTwoBitLearner, hAll, draftIsHit,
      permutePolyWorld, polyTwoPhaseWorld]
  · simp [show (Binary32.zero == Binary32.one) = false from hHitQ]
  · simp

theorem draftLearner_perm_solves (π : ActionPerm draftPolyInterface.maxActions.word.toNat)
    (secret : Bool) :
    (PolyKernel.stateAt
      (permutePolyWorld π (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))
      draftLearner (0, false) 5).2 = true := by
  let a0 : PolyAction draftPolyInterface := polyBitAct draftTwo false
  let a1 : PolyAction draftPolyInterface := polyBitAct draftTwo true
  have hBij : ∀ x y : PolyAction draftPolyInterface, π.invFun x = π.invFun y → x = y := by
    intro x y hEq
    have := congrArg π.toFun hEq
    rwa [π.right_inv, π.right_inv] at this
  have hNe : π.invFun a0 ≠ π.invFun a1 := by
    intro hEq
    have hSame := hBij a0 a1 hEq
    have hVal := congrArg Fin.val hSame
    simp [a0, a1, polyBitAct] at hVal
  have h0Lt : (π.invFun a0).val < 2 := (π.invFun a0).isLt
  have h1Lt : (π.invFun a1).val < 2 := (π.invFun a1).isLt
  have hValNe : (π.invFun a0).val ≠ (π.invFun a1).val := fun h => hNe (Fin.ext h)
  have hCases :
      ((π.invFun a0).val = 0 ∧ (π.invFun a1).val = 1) ∨
      ((π.invFun a0).val = 1 ∧ (π.invFun a1).val = 0) := by omega
  have h1 : PolyKernel.loop
      (permutePolyWorld π (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))
      draftLearner (0, false) 1 = ((1, false), (true, false)) := by
    exact (draftStep_eq π secret (0, false) (false, false)).trans (by simp; rfl)
  have h2 : PolyKernel.loop
      (permutePolyWorld π (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))
      draftLearner (0, false) 2 = ((2, false), (false, true)) := by
    change PolyKernel.interact _ _ (PolyKernel.loop
      (permutePolyWorld π (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))
      draftLearner (0, false) 1) = _
    rw [h1]
    exact (draftStep_eq π secret (1, false) (true, false)).trans (by simp; rfl)
  have h3 : PolyKernel.loop
      (permutePolyWorld π (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))
      draftLearner (0, false) 3 =
      ((3, decide ((π.invFun a1).val = if secret then 1 else 0)), (true, true)) := by
    change PolyKernel.interact _ _ (PolyKernel.loop
      (permutePolyWorld π (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))
      draftLearner (0, false) 2) = _
    rw [h2]
    exact (draftStep_eq π secret (2, false) (false, true)).trans (by simp [a1]; rfl)
  have h4 : PolyKernel.loop
      (permutePolyWorld π (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))
      draftLearner (0, false) 4 =
      ((4, false), (false, decide ((π.invFun a1).val = if secret then 1 else 0))) := by
    change PolyKernel.interact _ _ (PolyKernel.loop
      (permutePolyWorld π (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))
      draftLearner (0, false) 3) = _
    rw [h3]
    exact (draftStep_eq π secret _ (true, true)).trans (by
      cases decide ((π.invFun a1).val = if secret then 1 else 0) <;> simp <;> rfl)
  have h5 : (PolyKernel.loop
      (permutePolyWorld π (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))
      draftLearner (0, false) 5).1.2 =
      decide ((π.invFun (polyBitAct draftTwo
        (decide ((π.invFun a1).val = if secret then 1 else 0)))).val =
        if secret then 1 else 0) := by
    change (PolyKernel.interact _ _ (PolyKernel.loop
      (permutePolyWorld π (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))
      draftLearner (0, false) 4)).1.2 = _
    rw [h4]
    exact (congrArg (fun p : (ℕ × Bool) × (Bool × Bool) => p.1.2)
      (draftStep_eq π secret (4, false)
        (false, decide ((π.invFun a1).val = if secret then 1 else 0)))).trans (by simp)
  change (PolyKernel.loop
    (permutePolyWorld π (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))
    draftLearner (0, false) 5).1.2 = true
  rw [h5]
  rcases hCases with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩ <;> cases secret <;>
    simp [a0, a1] at hv0 hv1 ⊢ <;> simp [hv0, hv1]

theorem inhabited_draft :
    ∃ (spec : TrackBRungSpec Unit draftPolyInterface)
      (candidate : TrackBCandidate Unit draftPolyInterface),
      TrackBRungStatement spec candidate := by
  let Within : PolyAgent draftPolyInterface → Prop := fun _ => True
  let publicSolvers : PolyPublicSolverClass draftPolyInterface Within :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => draftConstPolyAgent
      within := fun _ _ => trivial }
  let constituents : PolyUncomposedConstituents draftPolyInterface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring : PolySoundNaiveWiring draftPolyInterface Within :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      wired := fun _ => draftConstPolyAgent
      within := fun _ _ => trivial }
  let spec : TrackBRungSpec Unit draftPolyInterface :=
    { scope := .monolithicTrackB
      task := polyTwoPhaseHitTask draftQuietPercept draftHitPercept
      Within := Within
      cutoff := 2
      horizon := 6
      beforeHorizon := by decide
      requirePerceiving := false
      publicSolvers := publicSolvers
      constituents := constituents
      naiveWiring := naiveWiring }
  let candidate : TrackBCandidate Unit draftPolyInterface :=
    { seeded := ⟨fun _ => draftLearner⟩
      maxBytes := 2
      workPerStep := 1
      departures := [] }
  have hConstFree : PolyExperienceFree draftConstPolyAgent := ⟨id, fun _ _ => rfl⟩
  have hMeets : PolyDeterministicMeets spec.task candidate.seeded := by
    intro _ secret
    have hId := draftLearner_perm_solves (ActionPerm.id draftPolyInterface.maxActions.word.toNat)
      secret
    have hLoop := loop_permutePolyWorld_id
      (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret) draftLearner (0, false) 5
    change (PolyKernel.loop
      (permutePolyWorld (ActionPerm.id draftPolyInterface.maxActions.word.toNat)
        (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))
      draftLearner (0, false) 5).1.2 = true at hId
    rw [hLoop] at hId
    exact hId
  refine ⟨spec, candidate,
    { frame2 :=
        { beforeHorizon := by decide
          candidateMeets := hMeets
          candidateWithin := fun _ => trivial
          beatsExperienceFree := fun rival free =>
            polyTwoPhaseHitTask_freezes_fails draftQuietPercept draftHitPercept rival
              (free.freezesOnClass (polyTwoPhaseClass draftQuietPercept draftHitPercept) 2)
          beatsReactive := fun rival react =>
            polyTwoPhaseHitTask_reactive_fails draftQuietPercept draftHitPercept rival react
          beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
          beatsStopsLearning := fun rival _ frozen =>
            polyTwoPhaseHitTask_freezes_fails draftQuietPercept draftHitPercept rival frozen
          beatsPublicSolver := fun _ _ =>
            polyTwoPhaseHitTask_freezes_fails draftQuietPercept draftHitPercept draftConstPolyAgent
              (hConstFree.freezesOnClass (polyTwoPhaseClass draftQuietPercept draftHitPercept) 2)
          constituentsNonempty := fun hNe => False.elim (hNe rfl)
          constituentsFail := fun hNe => False.elim (hNe rfl)
          naiveWiringFails := fun hNe => False.elim (hNe rfl)
          nonDecomposable := fun hNe => False.elim (hNe rfl)
          nonFactorized := fun hNe => False.elim (hNe rfl) }
      actionPermInvariant := fun secret π _ =>
        ⟨PolyKernel.actionAt
            (permutePolyWorld π (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))
            draftLearner (0, false),
          draftLearner_perm_solves π secret⟩
      codecBounded := fun _ =>
        ⟨Format.bool.pair Format.bool, Format.pair_exact Format.bool_exact Format.bool_exact,
          fun pair => by
            cases pair with
            | mk b1 b2 =>
              change ((Format.bool.pair Format.bool).encode (b1, b2)).length ≤ 2
              cases b1 <;> cases b2 <;> decide⟩ }⟩

end AcornVerif.Targets.TrackBRung
