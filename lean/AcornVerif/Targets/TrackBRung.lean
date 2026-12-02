module

public import Acorn.Composition
public import Acorn.Poly
public import AcornVerif.Comparators
public import AcornVerif.CompositionLaws
public import AcornVerif.Frame2
public import AcornVerif.NonInterference
public import AcornVerif.PolyKernel

@[expose] public section

namespace AcornVerif.Targets.TrackBRung
open Acorn Acorn.Poly Acorn.Composition Acorn.Checkpoint
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.CompositionLaws

def PolyCodecWithin {iface : PolyInterface} (agent : PolyAgent iface)
    (maxBytes maxEncodeWork maxDecodeWork maxMemoryBytes : Nat) : Prop :=
  ∃ (σ : Type) (codec : ExactCodec agent.Memory σ),
    codec.budget.maxBytes ≤ maxBytes ∧
    codec.budget.encodeWorkBound ≤ maxEncodeWork ∧
    codec.budget.decodeWorkBound ≤ maxDecodeWork ∧
    codec.budget.memoryBoundBytes ≤ maxMemoryBytes ∧
    codec.budget.maxBytes ≤ codec.budget.memoryBoundBytes

structure TrackBCandidate (Seed : Type) (iface : PolyInterface) where
  seeded : SeededPolyAgent Seed iface
  costSite : Type
  codec : (seed : Seed) → ExactCodec (seeded.agent seed).Memory costSite
  actCosted : (seed : Seed) → (seeded.agent seed).Memory → PolyPercept iface →
    CostedWith costSite (PolyAction iface × (seeded.agent seed).Memory)
  actMatches : ∀ seed mem percept,
    (actCosted seed mem percept).val = (seeded.agent seed).act mem percept
  stepWork : Seed → CostsOf costSite → Nat
  stepWithin : ∀ seed κ mem percept,
    (actCosted seed mem percept).Within κ (stepWork seed κ)

structure TrackBRungSpec (Seed : Type) [Nonempty Seed] (iface : PolyInterface) where
  scope : Frame2Scope
  task : PolyTask iface
  maxBytes : Nat
  maxEncodeWork : Nat
  maxDecodeWork : Nat
  maxMemoryBytes : Nat
  maxWorkPerStep : Nat
  cutoff : ℕ
  freezeWindow : ℕ
  beforeHorizon : cutoff < task.horizon
  requirePerceiving : Bool
  publicSolvers : PolyPublicSolverClass iface
    (fun agent => PolyCodecWithin agent maxBytes maxEncodeWork maxDecodeWork maxMemoryBytes)
  constituents : PolyUncomposedConstituents iface
  naiveWiring : PolySoundNaiveWiring iface
    (fun agent => PolyCodecWithin agent maxBytes maxEncodeWork maxDecodeWork maxMemoryBytes)
    constituents

abbrev TrackBRungSpec.Within {Seed : Type} [Nonempty Seed] {iface : PolyInterface}
    (spec : TrackBRungSpec Seed iface) (agent : PolyAgent iface) : Prop :=
  PolyCodecWithin agent spec.maxBytes spec.maxEncodeWork spec.maxDecodeWork spec.maxMemoryBytes

abbrev TrackBRungSpec.horizon {Seed : Type} [Nonempty Seed] {iface : PolyInterface}
    (spec : TrackBRungSpec Seed iface) : ℕ :=
  spec.task.horizon

structure TrackBRungStatement {Seed : Type} [Nonempty Seed] {iface : PolyInterface}
    (spec : TrackBRungSpec Seed iface) (candidate : TrackBCandidate Seed iface) : Prop where
  frame2 : PolyResult spec.scope spec.task spec.Within spec.cutoff spec.freezeWindow
    spec.requirePerceiving spec.publicSolvers spec.constituents spec.naiveWiring candidate.seeded
  jointRelabelInvariant : ∀ index : spec.task.family.Index,
    PolyJointRelabelTraceInvariant (spec.task.family.world index) (spec.task.family.start index)
      (spec.task.Goal index) candidate.seeded.agent
  codecWithin : ∀ seed : Seed,
    (candidate.codec seed).budget.maxBytes ≤ spec.maxBytes ∧
    (candidate.codec seed).budget.encodeWorkBound ≤ spec.maxEncodeWork ∧
    (candidate.codec seed).budget.decodeWorkBound ≤ spec.maxDecodeWork ∧
    (candidate.codec seed).budget.memoryBoundBytes ≤ spec.maxMemoryBytes ∧
    (candidate.codec seed).budget.maxBytes ≤ (candidate.codec seed).budget.memoryBoundBytes
  stepWorkWithin : ∀ seed : Seed,
    candidate.stepWork seed (fun _ => 1) ≤ spec.maxWorkPerStep

theorem TrackBRungStatement.actionPermInvariant {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (index : spec.task.family.Index) :
    PolyPermInvariantTraceGoal (spec.task.family.world index) (spec.task.family.start index)
      (spec.task.Goal index) candidate.seeded.agent :=
  (holds.jointRelabelInvariant index).toActionPerm

theorem TrackBRungStatement.obsRelabelInvariant {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (index : spec.task.family.Index) :
    PolyObsRelabelTraceInvariant (spec.task.family.world index) (spec.task.family.start index)
      (spec.task.Goal index) candidate.seeded.agent :=
  (holds.jointRelabelInvariant index).toObsRelabel

theorem TrackBRungStatement.codec_roundtrip {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (_holds : TrackBRungStatement spec candidate) (seed : Seed)
    (mem : (candidate.seeded.agent seed).Memory) (suffix : List UInt8) :
    ((candidate.codec seed).decodeCosted
      (((candidate.codec seed).encodeCosted mem).val ++ suffix)).val = some (mem, suffix) :=
  ExactCodec.roundtrip_exact (candidate.codec seed) mem suffix

theorem TrackBRungStatement.codec_canonical {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (_holds : TrackBRungStatement spec candidate) (seed : Seed)
    (bytes : List UInt8) (mem : (candidate.seeded.agent seed).Memory) (rest : List UInt8)
    (decoded : ((candidate.codec seed).decodeCosted bytes).val = some (mem, rest)) :
    bytes = ((candidate.codec seed).encodeCosted mem).val ++ rest :=
  ExactCodec.canonical_exact (candidate.codec seed) bytes mem rest decoded

theorem TrackBRungStatement.codec_length_le {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    (mem : (candidate.seeded.agent seed).Memory) :
    ((candidate.codec seed).format.encode mem).length ≤ spec.maxBytes :=
  Nat.le_trans ((candidate.codec seed).encodedBounded mem) (holds.codecWithin seed).1

theorem TrackBRungStatement.codec_memoryBound_le {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed) :
    (candidate.codec seed).budget.memoryBoundBytes ≤ spec.maxMemoryBytes :=
  (holds.codecWithin seed).2.2.2.1

theorem TrackBRungStatement.codec_length_le_memoryBound {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    (mem : (candidate.seeded.agent seed).Memory) :
    ((candidate.codec seed).format.encode mem).length ≤
      (candidate.codec seed).budget.memoryBoundBytes :=
  Nat.le_trans ((candidate.codec seed).encodedBounded mem) (holds.codecWithin seed).2.2.2.2

theorem TrackBRungStatement.candidate_polyCodecWithin {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed) :
    PolyCodecWithin (candidate.seeded.agent seed) spec.maxBytes spec.maxEncodeWork
      spec.maxDecodeWork spec.maxMemoryBytes :=
  ⟨candidate.costSite, candidate.codec seed, holds.codecWithin seed⟩

theorem TrackBRungStatement.encode_unit_within {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    (mem : (candidate.seeded.agent seed).Memory) :
    ((candidate.codec seed).encodeCosted mem).Within (fun _ => 1) spec.maxEncodeWork :=
  ((candidate.codec seed).encodeWithin (fun _ => 1) mem).mono
    (Nat.le_trans (candidate.codec seed).encodeUnitBound (holds.codecWithin seed).2.1)

theorem TrackBRungStatement.decode_unit_within {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed) (bytes : List UInt8) :
    ((candidate.codec seed).decodeCosted bytes).Within (fun _ => 1) spec.maxDecodeWork :=
  ((candidate.codec seed).decodeWithin (fun _ => 1) bytes).mono
    (Nat.le_trans (candidate.codec seed).decodeUnitBound (holds.codecWithin seed).2.2.1)

theorem TrackBRungStatement.step_unit_within {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    (mem : (candidate.seeded.agent seed).Memory) (percept : PolyPercept iface) :
    (candidate.actCosted seed mem percept).Within (fun _ => 1) spec.maxWorkPerStep :=
  (candidate.stepWithin seed (fun _ => 1) mem percept).mono (holds.stepWorkWithin seed)

theorem TrackBRungStatement.goal_prefix_invariant {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (_holds : TrackBRungStatement spec candidate) (index : spec.task.family.Index)
    (tr₁ tr₂ : ℕ → (spec.task.family.world index).State × PolyAction iface)
    (hEq : ∀ t, t ≤ spec.horizon → tr₁ t = tr₂ t) :
    spec.task.Goal index tr₁ ↔ spec.task.Goal index tr₂ :=
  spec.task.goal_prefix_iff index tr₁ tr₂ hEq

theorem TrackBRungStatement.refuses_experienceFree {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    (free : PolyExperienceFree (candidate.seeded.agent seed)) : False :=
  holds.frame2.refuses_experienceFree seed free

theorem TrackBRungStatement.refuses_reactive {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    (react : PolyReactive (candidate.seeded.agent seed)) : False :=
  holds.frame2.refuses_reactive seed react

theorem TrackBRungStatement.refuses_rewardOnly {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (hPerc : spec.requirePerceiving = true)
    (seed : Seed) (blind : PolyRunsAsRewardOnly spec.task.family (candidate.seeded.agent seed)) :
    False :=
  holds.frame2.refuses_rewardOnly hPerc seed blind

theorem TrackBRungStatement.refuses_signalOnly {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (hPerc : spec.requirePerceiving = true)
    (seed : Seed)
    (obsIndep : ∀ memory (p₁ p₂ : PolyPercept iface),
      p₁.reward = p₂.reward → p₁.available = p₂.available → p₁.signals = p₂.signals →
      (candidate.seeded.agent seed).act memory p₁ =
        (candidate.seeded.agent seed).act memory p₂) :
    False :=
  holds.refuses_rewardOnly hPerc seed (polySignalOnly_runsAsRewardOnly obsIndep)

theorem TrackBRungStatement.refuses_frozenWithWindow {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    {w : ℕ} (hw : w ≤ spec.freezeWindow)
    (frozen : PolyFreezesWithWindowOnClass spec.task.family (candidate.seeded.agent seed)
      spec.cutoff w) : False :=
  holds.frame2.refuses_frozenWithWindow seed hw frozen

theorem TrackBRungStatement.refuses_frozenWithWindow_le {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    {t w : ℕ} (ht : t ≤ spec.cutoff) (hw : w ≤ spec.freezeWindow)
    (frozen : PolyFreezesWithWindowOnClass spec.task.family (candidate.seeded.agent seed) t w) :
    False :=
  holds.frame2.refuses_frozenWithWindow_le seed ht hw frozen

theorem TrackBRungStatement.refuses_frozen {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    (frozen : PolyFreezesOnClass spec.task.family (candidate.seeded.agent seed) spec.cutoff) :
    False :=
  holds.frame2.refuses_frozen seed frozen

theorem TrackBRungStatement.refuses_frozen_le {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed) {t : ℕ} (hle : t ≤ spec.cutoff)
    (frozen : PolyFreezesOnClass spec.task.family (candidate.seeded.agent seed) t) : False :=
  holds.frame2.refuses_frozen_le seed hle frozen

theorem TrackBRungStatement.impossible_of_bounded_frozen_solver {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (rival : PolyAgent iface)
    (fits : PolyCodecWithin rival spec.maxBytes spec.maxEncodeWork spec.maxDecodeWork
      spec.maxMemoryBytes)
    {t w : ℕ} (ht : t ≤ spec.cutoff) (hw : w ≤ spec.freezeWindow)
    (frozen : PolyFreezesWithWindowOnClass spec.task.family rival t w)
    (solves : PolyMeetsSingle spec.task rival) :
    ¬ TrackBRungStatement spec candidate := by
  intro holds
  obtain ⟨index, hFail⟩ :=
    holds.frame2.beatsStopsLearning rival fits w hw (frozen.mono_time ht)
  exact hFail (solves index)

theorem TrackBRungStatement.refuses_publicSolver {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    (p : spec.publicSolvers.Params) (hadm : spec.publicSolvers.Admissible p)
    (hEq : candidate.seeded.agent seed = spec.publicSolvers.solver p) : False :=
  holds.frame2.refuses_publicSolver seed p hadm hEq

theorem TrackBRungStatement.refuses_constituent {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (hScope : spec.scope = .compositional)
    (seed : Seed) (c : spec.constituents.ConstituentId)
    (hEq : candidate.seeded.agent seed = spec.constituents.agent c) : False :=
  holds.frame2.refuses_constituent hScope seed c hEq

theorem TrackBRungStatement.refuses_naiveWiring {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (hScope : spec.scope = .compositional)
    (seed : Seed) (p : spec.naiveWiring.Params) (hadm : spec.naiveWiring.Admissible p)
    (hEq : candidate.seeded.agent seed = spec.naiveWiring.wired p) : False :=
  holds.frame2.refuses_naiveWiring hScope seed p hadm hEq

theorem TrackBRungStatement.refuses_disjointUnion {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (hScope : spec.scope = .compositional)
    (hDecomp : PolyDisjointUnionDecomposable spec.task spec.constituents) : False :=
  holds.frame2.refuses_disjointUnion hScope hDecomp

theorem TrackBRungStatement.refuses_factorizedProductGoal {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (hScope : spec.scope = .compositional)
    (split : PolyParallelChannelFactorization spec.task spec.constituents) : False :=
  holds.frame2.refuses_factorizedProductGoal hScope split

private theorem polyWorld_step_heq {iface : PolyInterface} {w₁ w₂ : PolyWorld iface} (h : w₁ = w₂) :
    HEq w₁.step w₂.step := by
  cases h
  rfl

def polyTwoPhaseHitTask {iface : PolyInterface} (quiet hit : PolyPercept iface) :
    PolyTask iface where
  family := polyTwoPhaseClass quiet hit
  horizon := 6
  Goal _ tr := (tr 5).1.2 = true
  withinHorizon _ tr₁ tr₂ hEq holds := by
    rw [← hEq 5 (by decide)]
    exact holds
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

theorem draftTwo : 2 ≤ draftPolyInterface.maxActions.word.toNat := by decide

def draftLearner : PolyAgent draftPolyInterface :=
  polyTwoBitLearner draftTwo draftIsHit

def unitExactCodec : ExactCodec Unit Unit where
  format := Format.unit
  exact := Format.unit_exact
  budget :=
    { maxBytes := 0
      encodeWorkBound := 1
      decodeWorkBound := 1
      memoryBoundBytes := 0 }
  encodedBounded u := by
    cases u
    decide
  encodeCosted u := CostedWith.op () (Format.unit.encode u)
  decodeCosted bytes := CostedWith.op () (Format.unit.decode bytes)
  encodeMatches u := CostedWith.op_val () (Format.unit.encode u)
  decodeMatches bytes := CostedWith.op_val () (Format.unit.decode bytes)
  encodeWork κ := κ ()
  decodeWork κ := κ ()
  encodeWithin κ u := CostedWith.op_within () (Format.unit.encode u) κ
  decodeWithin κ bytes := CostedWith.op_within () (Format.unit.decode bytes) κ
  encodeUnitBound := le_rfl
  decodeUnitBound := le_rfl

def boolPairExactCodec : ExactCodec (Bool × Bool) Unit where
  format := Format.bool.pair Format.bool
  exact := Format.pair_exact Format.bool_exact Format.bool_exact
  budget :=
    { maxBytes := 2
      encodeWorkBound := 2
      decodeWorkBound := 2
      memoryBoundBytes := 2 }
  encodedBounded pair := by
    cases pair with
    | mk b1 b2 =>
      change ((Format.bool.pair Format.bool).encode (b1, b2)).length ≤ 2
      cases b1 <;> cases b2 <;> decide
  encodeCosted pair :=
    CostedWith.charge () (CostedWith.op () ((Format.bool.pair Format.bool).encode pair))
  decodeCosted bytes :=
    CostedWith.charge () (CostedWith.op () ((Format.bool.pair Format.bool).decode bytes))
  encodeMatches pair :=
    (CostedWith.charge_val () _).trans (CostedWith.op_val () _)
  decodeMatches bytes :=
    (CostedWith.charge_val () _).trans (CostedWith.op_val () _)
  encodeWork κ := κ () + κ ()
  decodeWork κ := κ () + κ ()
  encodeWithin κ pair :=
    CostedWith.charge_within (CostedWith.op_within () _ κ)
  decodeWithin κ bytes :=
    CostedWith.charge_within (CostedWith.op_within () _ κ)
  encodeUnitBound := by decide
  decodeUnitBound := by decide

private theorem draftStep_eq (π : ActionPerm draftPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel draftPolyInterface) (secret : Bool) (st : ℕ × Bool) (mem : Bool × Bool) :
    PolyKernel.interact
        (permutePolyWorld π (relabelPolyWorld σ
          (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
        draftLearner (st, mem) =
      (if st.1 = 2 ∨ st.1 = 4 then
          (st.1 + 1, decide ((π.invFun (polyBitAct draftTwo mem.2)).val =
            if secret then 1 else 0))
        else (st.1 + 1, false),
        (!mem.1, if mem.1 then (if st.2 then mem.2 else !mem.2) else mem.2)) := by
  have hMask : permuteActionMask π (ActionMask.all draftPolyInterface.maxActions) =
      ActionMask.all draftPolyInterface.maxActions := permuteActionMask_all π
  have hHitQ : draftIsHit draftQuietPercept = false := by decide
  have hAll : ∀ a : PolyAction draftPolyInterface,
      (ActionMask.all draftPolyInterface.maxActions).allowed[a] = true :=
    fun a => ActionMask.all_legal a
  change ((permutePolyWorld π (relabelPolyWorld σ
      (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))).step st
      (draftLearner.act mem
        (permutePolyPercept π (relabelPolyPercept σ
          (if st.2 then draftHitPercept else draftQuietPercept)))).1,
      (draftLearner.act mem
        (permutePolyPercept π (relabelPolyPercept σ
          (if st.2 then draftHitPercept else draftQuietPercept)))).2) = _
  cases st.2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, permutePolyPercept, relabelPolyPercept,
      draftQuietPercept, draftHitPercept, hMask, draftLearner, polyTwoBitLearner, hAll,
      draftIsHit, permutePolyWorld, relabelPolyWorld, polyTwoPhaseWorld]
  · simp [show (Binary32.zero == Binary32.one) = false from hHitQ]
  · simp

theorem draftLearner_joint_solves (π : ActionPerm draftPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel draftPolyInterface) (secret : Bool) :
    (PolyKernel.stateAt
      (permutePolyWorld π (relabelPolyWorld σ
        (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
      draftLearner (0, false) 5).2 = true := by
  let w := permutePolyWorld π (relabelPolyWorld σ
    (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))
  let a0 : PolyAction draftPolyInterface := polyBitAct draftTwo false
  let a1 : PolyAction draftPolyInterface := polyBitAct draftTwo true
  have hBij : ∀ x y : PolyAction draftPolyInterface, π.invFun x = π.invFun y → x = y := by
    intro x y hEq
    have := congrArg π.toFun hEq
    rwa [π.right_inv, π.right_inv] at this
  have hNe : π.invFun a0 ≠ π.invFun a1 := by
    intro hEq
    have hVal := congrArg Fin.val (hBij a0 a1 hEq)
    simp [a0, a1, polyBitAct] at hVal
  have h0Lt : (π.invFun a0).val < 2 := (π.invFun a0).isLt
  have h1Lt : (π.invFun a1).val < 2 := (π.invFun a1).isLt
  have hValNe : (π.invFun a0).val ≠ (π.invFun a1).val := fun h => hNe (Fin.ext h)
  have hCases :
      ((π.invFun a0).val = 0 ∧ (π.invFun a1).val = 1) ∨
      ((π.invFun a0).val = 1 ∧ (π.invFun a1).val = 0) := by omega
  have h1 : PolyKernel.loop w draftLearner (0, false) 1 = ((1, false), (true, false)) :=
    (draftStep_eq π σ secret (0, false) (false, false)).trans (by simp; rfl)
  have h2 : PolyKernel.loop w draftLearner (0, false) 2 = ((2, false), (false, true)) := by
    change PolyKernel.interact w draftLearner (PolyKernel.loop w draftLearner (0, false) 1) = _
    rw [h1]
    exact (draftStep_eq π σ secret (1, false) (true, false)).trans (by simp; rfl)
  have h3 : PolyKernel.loop w draftLearner (0, false) 3 =
      ((3, decide ((π.invFun a1).val = if secret then 1 else 0)), (true, true)) := by
    change PolyKernel.interact w draftLearner (PolyKernel.loop w draftLearner (0, false) 2) = _
    rw [h2]
    exact (draftStep_eq π σ secret (2, false) (false, true)).trans (by simp [a1]; rfl)
  have h4 : PolyKernel.loop w draftLearner (0, false) 4 =
      ((4, false), (false, decide ((π.invFun a1).val = if secret then 1 else 0))) := by
    change PolyKernel.interact w draftLearner (PolyKernel.loop w draftLearner (0, false) 3) = _
    rw [h3]
    exact (draftStep_eq π σ secret _ (true, true)).trans (by
      cases decide ((π.invFun a1).val = if secret then 1 else 0) <;> simp <;> rfl)
  have h5 : (PolyKernel.loop w draftLearner (0, false) 5).1.2 =
      decide ((π.invFun (polyBitAct draftTwo
        (decide ((π.invFun a1).val = if secret then 1 else 0)))).val =
        if secret then 1 else 0) := by
    change (PolyKernel.interact w draftLearner
      (PolyKernel.loop w draftLearner (0, false) 4)).1.2 = _
    rw [h4]
    exact (congrArg (fun p : (ℕ × Bool) × (Bool × Bool) => p.1.2)
      (draftStep_eq π σ secret (4, false)
        (false, decide ((π.invFun a1).val = if secret then 1 else 0)))).trans (by simp)
  change (PolyKernel.loop w draftLearner (0, false) 5).1.2 = true
  rw [h5]
  rcases hCases with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩ <;> cases secret <;>
    simp [a0, a1] at hv0 hv1 ⊢ <;> simp [hv0, hv1]

def polyDelayedTwoPhaseWorld {iface : PolyInterface} (quiet hit : PolyPercept iface)
    (secret : Bool) : PolyWorld iface where
  State := ℕ × Bool
  step state action :=
    if state.1 = 2 ∨ state.1 = 5 then
      (state.1 + 1, decide (action.val = if secret then 1 else 0))
    else
      (state.1 + 1, false)
  percept state := if state.2 then hit else quiet

def polyDelayedTwoPhaseClass {iface : PolyInterface} (quiet hit : PolyPercept iface) :
    PolyWorldClass iface where
  Index := Bool
  world := polyDelayedTwoPhaseWorld quiet hit
  start _ := (0, false)

def polyDelayedTwoPhaseHitTask {iface : PolyInterface} (quiet hit : PolyPercept iface) :
    PolyTask iface where
  family := polyDelayedTwoPhaseClass quiet hit
  horizon := 6
  Goal _ tr := (tr 6).1.2 = true
  withinHorizon _ tr₁ tr₂ hEq holds := by
    rw [← hEq 6 le_rfl]
    exact holds
  sameWorld first second hw _ trace holds := by
    cases first <;> cases second
    · exact holds
    · exfalso
      have hStep : (polyDelayedTwoPhaseWorld quiet hit false).step =
          (polyDelayedTwoPhaseWorld quiet hit true).step := eq_of_heq (polyWorld_step_heq hw)
      have hEval := congrFun (congrFun hStep (2, false)) ⟨0, iface.maxActions.positive⟩
      simp [polyDelayedTwoPhaseWorld] at hEval
    · exfalso
      have hStep : (polyDelayedTwoPhaseWorld quiet hit true).step =
          (polyDelayedTwoPhaseWorld quiet hit false).step := eq_of_heq (polyWorld_step_heq hw)
      have hEval := congrFun (congrFun hStep (2, false)) ⟨0, iface.maxActions.positive⟩
      simp [polyDelayedTwoPhaseWorld] at hEval
    · exact holds

private theorem polyDelayedTwoPhase_state_step {iface : PolyInterface}
    (quiet hit : PolyPercept iface) (secret : Bool) (agent : PolyAgent iface) :
    ∀ t, (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit secret) agent (0, false) t).1 = t
  | 0 => rfl
  | t + 1 => by
    have ih := polyDelayedTwoPhase_state_step quiet hit secret agent t
    set st := PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit secret) agent (0, false) t
    set act := PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit secret) agent (0, false) t
    change (if st.1 = 2 ∨ st.1 = 5 then (st.1 + 1, decide (act.val = if secret then 1 else 0))
      else (st.1 + 1, false)).1 = t + 1
    by_cases hc : st.1 = 2 ∨ st.1 = 5
    · simp only [hc, ↓reduceIte]
      exact congrArg Nat.succ ih
    · simp only [hc, ↓reduceIte]
      exact congrArg Nat.succ ih

private theorem polyDelayedTwoPhase_step2_eq {iface : PolyInterface}
    (quiet hit : PolyPercept iface) (agent : PolyAgent iface) :
    PolyKernel.loop (polyDelayedTwoPhaseWorld quiet hit false) agent (0, false) 2 =
      PolyKernel.loop (polyDelayedTwoPhaseWorld quiet hit true) agent (0, false) 2 := rfl

private theorem polyDelayedTwoPhase_state45 {iface : PolyInterface}
    (quiet hit : PolyPercept iface) (secret : Bool) (agent : PolyAgent iface) :
    PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit secret) agent (0, false) 4 =
        (4, false) ∧
      PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit secret) agent (0, false) 5 =
        (5, false) := by
  have h3 := polyDelayedTwoPhase_state_step quiet hit secret agent 3
  have h4 := polyDelayedTwoPhase_state_step quiet hit secret agent 4
  constructor
  · set st := PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit secret) agent (0, false) 3
    set act := PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit secret) agent (0, false) 3
    change (if st.1 = 2 ∨ st.1 = 5 then (st.1 + 1, decide (act.val = if secret then 1 else 0))
      else (st.1 + 1, false)) = (4, false)
    rw [h3]
    simp
  · set st := PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit secret) agent (0, false) 4
    set act := PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit secret) agent (0, false) 4
    change (if st.1 = 2 ∨ st.1 = 5 then (st.1 + 1, decide (act.val = if secret then 1 else 0))
      else (st.1 + 1, false)) = (5, false)
    rw [h4]
    simp

theorem polyDelayedTwoPhaseHitTask_freezesWindow_fails {iface : PolyInterface}
    (quiet hit : PolyPercept iface) (rival : PolyAgent iface) {w : ℕ} (hw : w ≤ 1)
    (frozen : PolyFreezesWithWindowOnClass (polyDelayedTwoPhaseClass quiet hit) rival 2 w) :
    PolyDeterministicFails (polyDelayedTwoPhaseHitTask quiet hit) rival := by
  by_contra hAll
  have hFalse : (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit false) rival
      (0, false) 6).2 = true := Classical.byContradiction fun hNe => hAll ⟨false, hNe⟩
  have hTrue : (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit true) rival
      (0, false) 6).2 = true := Classical.byContradiction fun hNe => hAll ⟨true, hNe⟩
  have hEq2 : PolyKernel.memoryAt (polyDelayedTwoPhaseWorld quiet hit false) rival (0, false) 2 =
      PolyKernel.memoryAt (polyDelayedTwoPhaseWorld quiet hit true) rival (0, false) 2 :=
    congrArg Prod.snd (polyDelayedTwoPhase_step2_eq quiet hit rival)
  have hS4F := (polyDelayedTwoPhase_state45 quiet hit false rival).1
  have hS5F := (polyDelayedTwoPhase_state45 quiet hit false rival).2
  have hS4T := (polyDelayedTwoPhase_state45 quiet hit true rival).1
  have hS5T := (polyDelayedTwoPhase_state45 quiet hit true rival).2
  have hAct5 : PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit false) rival (0, false) 5 =
      PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit true) rival (0, false) 5 := by
    refine (frozen false).actionAt_eq_of_recent_eq (later := 3) hEq2 fun k hle hwin => ?_
    have hk : k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl
    · change (polyDelayedTwoPhaseWorld quiet hit false).percept
          (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit false) rival (0, false) 4) =
        (polyDelayedTwoPhaseWorld quiet hit true).percept
          (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit true) rival (0, false) 4)
      rw [hS4F, hS4T]
      rfl
    · change (polyDelayedTwoPhaseWorld quiet hit false).percept
          (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit false) rival (0, false) 5) =
        (polyDelayedTwoPhaseWorld quiet hit true).percept
          (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit true) rival (0, false) 5)
      rw [hS5F, hS5T]
      rfl
  have hStepF : (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit false) rival
      (0, false) 6).2 =
      decide ((PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit false) rival
        (0, false) 5).val = 0) := by
    change ((polyDelayedTwoPhaseWorld quiet hit false).step
      (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit false) rival (0, false) 5)
      (PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit false) rival (0, false) 5)).2 = _
    rw [hS5F]
    rfl
  have hStepT : (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit true) rival
      (0, false) 6).2 =
      decide ((PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit true) rival
        (0, false) 5).val = 1) := by
    change ((polyDelayedTwoPhaseWorld quiet hit true).step
      (PolyKernel.stateAt (polyDelayedTwoPhaseWorld quiet hit true) rival (0, false) 5)
      (PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit true) rival (0, false) 5)).2 = _
    rw [hS5T]
    rfl
  rw [hStepF] at hFalse
  rw [hStepT, ← hAct5] at hTrue
  have h0 : (PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit false) rival
      (0, false) 5).val = 0 := of_decide_eq_true hFalse
  have h1 : (PolyKernel.actionAt (polyDelayedTwoPhaseWorld quiet hit false) rival
      (0, false) 5).val = 1 := of_decide_eq_true hTrue
  omega

private theorem draftDelayedStep_eq (π : ActionPerm draftPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel draftPolyInterface) (secret : Bool) (st : ℕ × Bool) (mem : Bool × Bool) :
    PolyKernel.interact
        (permutePolyWorld π (relabelPolyWorld σ
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
        draftLearner (st, mem) =
      (if st.1 = 2 ∨ st.1 = 5 then
          (st.1 + 1, decide ((π.invFun (polyBitAct draftTwo mem.2)).val =
            if secret then 1 else 0))
        else (st.1 + 1, false),
        (!mem.1, if mem.1 then (if st.2 then mem.2 else !mem.2) else mem.2)) := by
  have hMask : permuteActionMask π (ActionMask.all draftPolyInterface.maxActions) =
      ActionMask.all draftPolyInterface.maxActions := permuteActionMask_all π
  have hHitQ : draftIsHit draftQuietPercept = false := by decide
  have hAll : ∀ a : PolyAction draftPolyInterface,
      (ActionMask.all draftPolyInterface.maxActions).allowed[a] = true :=
    fun a => ActionMask.all_legal a
  change ((permutePolyWorld π (relabelPolyWorld σ
      (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret))).step st
      (draftLearner.act mem
        (permutePolyPercept π (relabelPolyPercept σ
          (if st.2 then draftHitPercept else draftQuietPercept)))).1,
      (draftLearner.act mem
        (permutePolyPercept π (relabelPolyPercept σ
          (if st.2 then draftHitPercept else draftQuietPercept)))).2) = _
  cases st.2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, permutePolyPercept, relabelPolyPercept,
      draftQuietPercept, draftHitPercept, hMask, draftLearner, polyTwoBitLearner, hAll,
      draftIsHit, permutePolyWorld, relabelPolyWorld, polyDelayedTwoPhaseWorld]
  · simp [show (Binary32.zero == Binary32.one) = false from hHitQ]
  · simp

theorem draftLearner_delayed_joint_solves (π : ActionPerm draftPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel draftPolyInterface) (secret : Bool) :
    (PolyKernel.stateAt
      (permutePolyWorld π (relabelPolyWorld σ
        (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
      draftLearner (0, false) 6).2 = true := by
  let w := permutePolyWorld π (relabelPolyWorld σ
    (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret))
  let a0 : PolyAction draftPolyInterface := polyBitAct draftTwo false
  let a1 : PolyAction draftPolyInterface := polyBitAct draftTwo true
  have hBij : ∀ x y : PolyAction draftPolyInterface, π.invFun x = π.invFun y → x = y := by
    intro x y hEq
    have := congrArg π.toFun hEq
    rwa [π.right_inv, π.right_inv] at this
  have hNe : π.invFun a0 ≠ π.invFun a1 := by
    intro hEq
    have hVal := congrArg Fin.val (hBij a0 a1 hEq)
    simp [a0, a1, polyBitAct] at hVal
  have h0Lt : (π.invFun a0).val < 2 := (π.invFun a0).isLt
  have h1Lt : (π.invFun a1).val < 2 := (π.invFun a1).isLt
  have hValNe : (π.invFun a0).val ≠ (π.invFun a1).val := fun h => hNe (Fin.ext h)
  have hCases :
      ((π.invFun a0).val = 0 ∧ (π.invFun a1).val = 1) ∨
      ((π.invFun a0).val = 1 ∧ (π.invFun a1).val = 0) := by omega
  have h1 : PolyKernel.loop w draftLearner (0, false) 1 = ((1, false), (true, false)) :=
    (draftDelayedStep_eq π σ secret (0, false) (false, false)).trans (by simp; rfl)
  have h2 : PolyKernel.loop w draftLearner (0, false) 2 = ((2, false), (false, true)) := by
    change PolyKernel.interact w draftLearner (PolyKernel.loop w draftLearner (0, false) 1) = _
    rw [h1]
    exact (draftDelayedStep_eq π σ secret (1, false) (true, false)).trans (by simp; rfl)
  have h3 : PolyKernel.loop w draftLearner (0, false) 3 =
      ((3, decide ((π.invFun a1).val = if secret then 1 else 0)), (true, true)) := by
    change PolyKernel.interact w draftLearner (PolyKernel.loop w draftLearner (0, false) 2) = _
    rw [h2]
    exact (draftDelayedStep_eq π σ secret (2, false) (false, true)).trans (by simp [a1]; rfl)
  have h4 : PolyKernel.loop w draftLearner (0, false) 4 =
      ((4, false), (false, decide ((π.invFun a1).val = if secret then 1 else 0))) := by
    change PolyKernel.interact w draftLearner (PolyKernel.loop w draftLearner (0, false) 3) = _
    rw [h3]
    exact (draftDelayedStep_eq π σ secret _ (true, true)).trans (by
      cases decide ((π.invFun a1).val = if secret then 1 else 0) <;> simp <;> rfl)
  have h5 : PolyKernel.loop w draftLearner (0, false) 5 =
      ((5, false), (true, decide ((π.invFun a1).val = if secret then 1 else 0))) := by
    change PolyKernel.interact w draftLearner (PolyKernel.loop w draftLearner (0, false) 4) = _
    rw [h4]
    exact (draftDelayedStep_eq π σ secret (4, false)
      (false, decide ((π.invFun a1).val = if secret then 1 else 0))).trans (by simp; rfl)
  have h6 : (PolyKernel.loop w draftLearner (0, false) 6).1.2 =
      decide ((π.invFun (polyBitAct draftTwo
        (decide ((π.invFun a1).val = if secret then 1 else 0)))).val =
        if secret then 1 else 0) := by
    change (PolyKernel.interact w draftLearner
      (PolyKernel.loop w draftLearner (0, false) 5)).1.2 = _
    rw [h5]
    exact (congrArg (fun p : (ℕ × Bool) × (Bool × Bool) => p.1.2)
      (draftDelayedStep_eq π σ secret (5, false)
        (true, decide ((π.invFun a1).val = if secret then 1 else 0)))).trans (by simp)
  change (PolyKernel.loop w draftLearner (0, false) 6).1.2 = true
  rw [h6]
  rcases hCases with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩ <;> cases secret <;>
    simp [a0, a1] at hv0 hv1 ⊢ <;> simp [hv0, hv1]

theorem inhabited_draft :
    ∃ (spec : TrackBRungSpec Unit draftPolyInterface)
      (candidate : TrackBCandidate Unit draftPolyInterface),
      TrackBRungStatement spec candidate := by
  let Within : PolyAgent draftPolyInterface → Prop :=
    fun agent => PolyCodecWithin agent 2 2 2 2
  have hConstWithin : Within draftConstPolyAgent :=
    ⟨Unit, unitExactCodec, by decide, by decide, by decide, by decide, le_rfl⟩
  have hLearnerWithin : Within draftLearner :=
    ⟨Unit, boolPairExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  let publicSolvers : PolyPublicSolverClass draftPolyInterface Within :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => draftConstPolyAgent
      within := fun _ _ => hConstWithin }
  let constituents : PolyUncomposedConstituents draftPolyInterface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring : PolySoundNaiveWiring draftPolyInterface Within constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => draftConstPolyAgent
      within := fun _ _ => hConstWithin }
  let spec : TrackBRungSpec Unit draftPolyInterface :=
    { scope := .monolithicTrackB
      task := polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept
      maxBytes := 2
      maxEncodeWork := 2
      maxDecodeWork := 2
      maxMemoryBytes := 2
      maxWorkPerStep := 1
      cutoff := 2
      freezeWindow := 1
      beforeHorizon := by decide
      requirePerceiving := false
      publicSolvers := publicSolvers
      constituents := constituents
      naiveWiring := naiveWiring }
  let candidate : TrackBCandidate Unit draftPolyInterface :=
    { seeded := ⟨fun _ => draftLearner⟩
      costSite := Unit
      codec := fun _ => boolPairExactCodec
      actCosted := fun _ mem percept => CostedWith.op () (draftLearner.act mem percept)
      actMatches := fun _ mem percept => CostedWith.op_val () (draftLearner.act mem percept)
      stepWork := fun _ κ => κ ()
      stepWithin := fun _ κ mem percept =>
        CostedWith.op_within () (draftLearner.act mem percept) κ }
  have hConstFree : PolyExperienceFree draftConstPolyAgent := ⟨id, fun _ _ => rfl⟩
  have hMeets : PolyDeterministicMeets spec.task candidate.seeded := by
    intro _ secret
    have hId := draftLearner_delayed_joint_solves
      (ActionPerm.id draftPolyInterface.maxActions.word.toNat)
      (PolyObsRelabel.id draftPolyInterface) secret
    have hL1 := loop_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id draftPolyInterface)
        (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret))
      draftLearner (0, false) 6
    have hL2 := loop_relabelPolyWorld_id
      (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
      draftLearner (0, false) 6
    change (PolyKernel.loop
      (permutePolyWorld (ActionPerm.id draftPolyInterface.maxActions.word.toNat)
        (relabelPolyWorld (PolyObsRelabel.id draftPolyInterface)
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
      draftLearner (0, false) 6).1.2 = true at hId
    rw [hL1, hL2] at hId
    exact hId
  refine ⟨spec, candidate,
    { frame2 :=
        { beforeHorizon := spec.beforeHorizon
          candidateMeets := hMeets
          candidateWithin := fun _ => hLearnerWithin
          beatsExperienceFree := fun rival free =>
            polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept rival
              (w := 0) (by decide)
              (free.freezesWithWindowOnClass
                (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
          beatsReactive := fun rival react =>
            polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept rival
              (w := 0) (by decide)
              (react.freezesWithWindowOnClass
                (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
          beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
          beatsStopsLearning := fun rival _ _ hw frozen =>
            polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept rival
              hw frozen
          beatsPublicSolver := fun _ _ =>
            polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept
              draftConstPolyAgent (w := 0) (by decide)
              (hConstFree.freezesWithWindowOnClass
                (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          constituentsFail := fun h => Frame2Scope.noConfusion h
          naiveWiringFails := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := fun secret π σ _ =>
        draftLearner_delayed_joint_solves π σ secret
      codecWithin := fun _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
      stepWorkWithin := fun _ => le_rfl }⟩

def perceivingPolyInterface : PolyInterface where
  maxActions := ⟨2, by decide⟩
  maxTokens := 1
  maxScalars := 0
  signalCount := 0

theorem perceivingHasTok : 1 ≤ perceivingPolyInterface.maxTokens := by decide

theorem perceivingTwoEq : perceivingPolyInterface.maxActions.word.toNat = 2 := by decide

theorem perceivingTwo : 2 ≤ perceivingPolyInterface.maxActions.word.toNat := by decide

def perceivingTok0 : Features.SensorWord := ⟨0, 0⟩

def perceivingTok1 : Features.SensorWord := ⟨0, 1⟩

theorem perceivingToks_ne : perceivingTok0 ≠ perceivingTok1 := by decide

def polyCueMatchClass : PolyWorldClass perceivingPolyInterface where
  Index := Bool × Bool
  world idx := polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 idx.1 idx.2
  start _ := (0, false)

def polyCueMatchTask : PolyTask perceivingPolyInterface where
  family := polyCueMatchClass
  horizon := 4
  Goal idx tr :=
    (tr 3).1.2 = true ∧
    (tr 2).2.val = if (if idx.2 then idx.1 else !idx.1) then 1 else 0
  withinHorizon _ tr₁ tr₂ hEq holds := by
    rw [← hEq 3 (by decide), ← hEq 2 (by decide)]
    exact holds
  sameWorld first second hw _ trace holds := by
    rcases first with ⟨s1, q1⟩
    rcases second with ⟨s2, q2⟩
    have hStep : (polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 s1 q1).step =
        (polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 s2 q2).step :=
      eq_of_heq (polyWorld_step_heq hw)
    cases s1 <;> cases s2
    · cases q1 <;> cases q2
      · exact holds
      · exfalso
        have hEval := congrFun (congrFun hStep (2, false)) ⟨0, by decide⟩
        simp [polyCueMatchWorld] at hEval
      · exfalso
        have hEval := congrFun (congrFun hStep (2, false)) ⟨0, by decide⟩
        simp [polyCueMatchWorld] at hEval
      · exact holds
    · exfalso
      have hEval := congrFun (congrFun hStep (0, false)) ⟨0, by decide⟩
      simp [polyCueMatchWorld] at hEval
    · exfalso
      have hEval := congrFun (congrFun hStep (0, false)) ⟨0, by decide⟩
      simp [polyCueMatchWorld] at hEval
    · cases q1 <;> cases q2
      · exact holds
      · exfalso
        have hEval := congrFun (congrFun hStep (2, false)) ⟨0, by decide⟩
        simp [polyCueMatchWorld] at hEval
      · exfalso
        have hEval := congrFun (congrFun hStep (2, false)) ⟨0, by decide⟩
        simp [polyCueMatchWorld] at hEval
      · exact holds

theorem polyCueMatchTask_freezes_fails (rival : PolyAgent perceivingPolyInterface)
    (frozen : PolyFreezesOnClass polyCueMatchClass rival 1) :
    PolyDeterministicFails polyCueMatchTask rival := by
  by_contra hAll
  let wF := polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 false true
  let wT := polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 true true
  let s0F : wF.State := (0, false)
  let s0T : wT.State := (0, false)
  have hFalse : (PolyKernel.stateAt wF rival s0F 3).2 = true :=
    (Classical.byContradiction fun hNe => hAll ⟨(false, true), hNe⟩).1
  have hTrue : (PolyKernel.stateAt wT rival s0T 3).2 = true :=
    (Classical.byContradiction fun hNe => hAll ⟨(true, true), hNe⟩).1
  obtain ⟨advance, law⟩ := frozen (false, true)
  have hEq1 : PolyKernel.memoryAt wF rival s0F 1 = PolyKernel.memoryAt wT rival s0T 1 := rfl
  have lawT : ∀ (later : ℕ) (percept : PolyPercept perceivingPolyInterface),
      (rival.act (Kernel.advanced advance (PolyKernel.memoryAt wT rival s0T 1) later)
          percept).2 =
        advance (Kernel.advanced advance (PolyKernel.memoryAt wT rival s0T 1) later) := by
    rw [← hEq1]
    exact law
  have hm2F : PolyKernel.memoryAt wF rival s0F 2 =
      Kernel.advanced advance (PolyKernel.memoryAt wF rival s0F 1) 1 :=
    (PolyKernel.memoryAt_add wF rival s0F 1 1).trans (PolyFreezesFrom.memoryAt_eq law _ _ 1)
  have hm2T : PolyKernel.memoryAt wT rival s0T 2 =
      Kernel.advanced advance (PolyKernel.memoryAt wF rival s0F 1) 1 :=
    ((PolyKernel.memoryAt_add wT rival s0T 1 1).trans
      (PolyFreezesFrom.memoryAt_eq lawT _ _ 1)).trans (by rw [← hEq1])
  have hS2F : PolyKernel.stateAt wF rival s0F 2 = (2, false) := by
    change wF.step (1, decide ((PolyKernel.actionAt wF rival s0F 0).val = 0))
      (PolyKernel.actionAt wF rival s0F 1) = (2, false)
    rfl
  have hS2T : PolyKernel.stateAt wT rival s0T 2 = (2, false) := by
    change wT.step (1, decide ((PolyKernel.actionAt wT rival s0T 0).val = 1))
      (PolyKernel.actionAt wT rival s0T 1) = (2, false)
    rfl
  have hAct2 : PolyKernel.actionAt wF rival s0F 2 = PolyKernel.actionAt wT rival s0T 2 := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS2F, hS2T, hm2F, hm2T]
    rfl
  have hStepF : (PolyKernel.stateAt wF rival s0F 3).2 =
      decide ((PolyKernel.actionAt wF rival s0F 2).val = 0) := by
    change (wF.step (PolyKernel.stateAt wF rival s0F 2)
      (PolyKernel.actionAt wF rival s0F 2)).2 = _
    rw [hS2F]
    rfl
  have hStepT : (PolyKernel.stateAt wT rival s0T 3).2 =
      decide ((PolyKernel.actionAt wT rival s0T 2).val = 1) := by
    change (wT.step (PolyKernel.stateAt wT rival s0T 2)
      (PolyKernel.actionAt wT rival s0T 2)).2 = _
    rw [hS2T]
    rfl
  rw [hStepF] at hFalse
  rw [hStepT, ← hAct2] at hTrue
  have h0 : (PolyKernel.actionAt wF rival s0F 2).val = 0 := of_decide_eq_true hFalse
  have h1 : (PolyKernel.actionAt wF rival s0F 2).val = 1 := of_decide_eq_true hTrue
  omega

theorem polyCueMatchTask_reactive_fails (rival : PolyAgent perceivingPolyInterface)
    (react : PolyReactive rival) :
    PolyDeterministicFails polyCueMatchTask rival := by
  obtain ⟨rule, hRule⟩ := react
  by_contra hAll
  let wF := polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 false true
  let wT := polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 true true
  let s0F : wF.State := (0, false)
  let s0T : wT.State := (0, false)
  have hFalse : (PolyKernel.stateAt wF rival s0F 3).2 = true :=
    (Classical.byContradiction fun hNe => hAll ⟨(false, true), hNe⟩).1
  have hTrue : (PolyKernel.stateAt wT rival s0T 3).2 = true :=
    (Classical.byContradiction fun hNe => hAll ⟨(true, true), hNe⟩).1
  have hS2F : PolyKernel.stateAt wF rival s0F 2 = (2, false) := by
    change wF.step (1, decide ((PolyKernel.actionAt wF rival s0F 0).val = 0))
      (PolyKernel.actionAt wF rival s0F 1) = (2, false)
    rfl
  have hS2T : PolyKernel.stateAt wT rival s0T 2 = (2, false) := by
    change wT.step (1, decide ((PolyKernel.actionAt wT rival s0T 0).val = 1))
      (PolyKernel.actionAt wT rival s0T 1) = (2, false)
    rfl
  let p2 := mkTokenPercept perceivingHasTok perceivingTok0 .zero
  have hActF : PolyKernel.actionAt wF rival s0F 2 = rule p2 := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS2F]
    exact hRule _ p2
  have hActT : PolyKernel.actionAt wT rival s0T 2 = rule p2 := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS2T]
    exact hRule _ p2
  have hStepF : (PolyKernel.stateAt wF rival s0F 3).2 = decide ((rule p2).val = 0) := by
    change (wF.step (PolyKernel.stateAt wF rival s0F 2)
      (PolyKernel.actionAt wF rival s0F 2)).2 = _
    rw [hS2F, hActF]
    rfl
  have hStepT : (PolyKernel.stateAt wT rival s0T 3).2 = decide ((rule p2).val = 1) := by
    change (wT.step (PolyKernel.stateAt wT rival s0T 2)
      (PolyKernel.actionAt wT rival s0T 2)).2 = _
    rw [hS2T, hActT]
    rfl
  rw [hStepF] at hFalse
  rw [hStepT] at hTrue
  have h0 : (rule p2).val = 0 := of_decide_eq_true hFalse
  have h1 : (rule p2).val = 1 := of_decide_eq_true hTrue
  omega

theorem polyCueMatchTask_rewardOnly_fails (rival : PolyAgent perceivingPolyInterface)
    (blind : PolyRunsAsRewardOnly polyCueMatchClass rival) :
    PolyDeterministicFails polyCueMatchTask rival := by
  obtain ⟨shadow, hDriven, hTrace⟩ := blind
  have hSep := (polyCueMatchLearner_perceiving_obsRelabelInvariant perceivingTwo
    perceivingHasTok perceivingTok0 perceivingTok1 perceivingToks_ne).2.2 shadow hDriven
  obtain ⟨q, hShadowFail⟩ := hSep
  refine ⟨(false, q), fun hMet => ?_⟩
  have hEq := (hTrace (false, q) 3).1
  exact hShadowFail (hEq ▸ hMet.1)

def cueMatchMemExactCodec : ExactCodec (Fin 3 × Bool × Option Features.SensorWord) Unit where
  format := (Format.fin 1 3).pair (Format.bool.pair sensorWordFormat.option)
  exact := Format.pair_exact (Format.fin_exact 1 3 (by decide))
    (Format.pair_exact Format.bool_exact (Format.option_exact sensorWordFormat_exact))
  budget :=
    { maxBytes := 19
      encodeWorkBound := 3
      decodeWorkBound := 3
      memoryBoundBytes := 19 }
  encodedBounded mem := by
    rcases mem with ⟨phase, good, seen⟩
    have hFinLen : ((Format.fin 1 3).encode phase).length = 1 := by
      simp [Format.fin, Format.filterMap, Codec.format, wordCodec, encodeNat_length]
    have hBoolLen : (Format.bool.encode good).length = 1 := by
      cases good <;> rfl
    have hOptLen : (sensorWordFormat.option.encode seen).length ≤ 17 := by
      cases seen with
      | none => decide
      | some w =>
        simp [Format.option, sensorWordFormat_length]
    simp only [Format.pair, List.length_append, hFinLen, hBoolLen]
    omega
  encodeCosted mem :=
    CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op ()
        (((Format.fin 1 3).pair (Format.bool.pair sensorWordFormat.option)).encode mem)))
  decodeCosted bytes :=
    CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op ()
        (((Format.fin 1 3).pair (Format.bool.pair sensorWordFormat.option)).decode bytes)))
  encodeMatches _ :=
    (CostedWith.charge_val () _).trans
      ((CostedWith.charge_val () _).trans (CostedWith.op_val () _))
  decodeMatches _ :=
    (CostedWith.charge_val () _).trans
      ((CostedWith.charge_val () _).trans (CostedWith.op_val () _))
  encodeWork κ := κ () + (κ () + κ ())
  decodeWork κ := κ () + (κ () + κ ())
  encodeWithin κ mem :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.op_within () _ κ))
  decodeWithin κ bytes :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.op_within () _ κ))
  encodeUnitBound := by decide
  decodeUnitBound := by decide

def perceivingConstAgent0 : PolyAgent perceivingPolyInterface where
  Memory := Unit
  initial := ()
  act _ percept := (chooseLegal percept.available ⟨0, by decide⟩, ())
  legal _ percept := chooseLegal_allowed percept.available _

def perceivingOneShotFlipAgent : PolyAgent perceivingPolyInterface where
  Memory := Bool
  initial := true
  act mem percept :=
    (chooseLegal percept.available (if mem then ⟨1, by decide⟩ else ⟨0, by decide⟩), false)
  legal _ percept := chooseLegal_allowed percept.available _

def perceivingConstituents : PolyUncomposedConstituents perceivingPolyInterface where
  ConstituentId := Bool
  agent b := if b then perceivingOneShotFlipAgent else perceivingConstAgent0

private theorem perceivingConstituents_experienceFree
    (c : perceivingConstituents.ConstituentId) :
    PolyExperienceFree (perceivingConstituents.agent c) := by
  cases c
  · exact ⟨id, fun _ _ => rfl⟩
  · exact ⟨fun _ => false, fun _ _ => rfl⟩

def polyDelayedCueMatchWorld {iface : PolyInterface} (hasTok : 1 ≤ iface.maxTokens)
    (w0 w1 : Features.SensorWord) (secret queryIsFirst : Bool) : PolyWorld iface where
  State := ℕ × Bool
  step state action :=
    if state.1 = 0 then
      (1, decide (action.val = if secret then 1 else 0))
    else if state.1 = 3 then
      (4, decide (action.val = if (if queryIsFirst then secret else !secret) then 1 else 0))
    else
      (state.1 + 1, false)
  percept state :=
    if state.1 = 0 then mkTokenPercept hasTok w0 .zero
    else if state.1 = 1 then mkTokenPercept hasTok w0 (if state.2 then .one else .zero)
    else if state.1 = 2 then mkTokenPercept hasTok w0 .zero
    else if state.1 = 3 then mkTokenPercept hasTok (if queryIsFirst then w0 else w1) .zero
    else mkTokenPercept hasTok w0 .zero

def polyDelayedCueMatchClass : PolyWorldClass perceivingPolyInterface where
  Index := Bool × Bool
  world idx := polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 idx.1 idx.2
  start _ := (0, false)

def polyDelayedCueMatchTask : PolyTask perceivingPolyInterface where
  family := polyDelayedCueMatchClass
  horizon := 4
  Goal idx tr :=
    (tr 4).1.2 = true ∧
    (tr 3).2.val = if (if idx.2 then idx.1 else !idx.1) then 1 else 0
  withinHorizon _ tr₁ tr₂ hEq holds := by
    rw [← hEq 4 le_rfl, ← hEq 3 (by decide)]
    exact holds
  sameWorld first second hw _ trace holds := by
    rcases first with ⟨s1, q1⟩
    rcases second with ⟨s2, q2⟩
    have hStep :
        (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 s1 q1).step =
          (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 s2 q2).step :=
      eq_of_heq (polyWorld_step_heq hw)
    cases s1 <;> cases s2
    · cases q1 <;> cases q2
      · exact holds
      · exfalso
        have hEval := congrFun (congrFun hStep (3, false)) ⟨0, by decide⟩
        simp [polyDelayedCueMatchWorld] at hEval
      · exfalso
        have hEval := congrFun (congrFun hStep (3, false)) ⟨0, by decide⟩
        simp [polyDelayedCueMatchWorld] at hEval
      · exact holds
    · exfalso
      have hEval := congrFun (congrFun hStep (0, false)) ⟨0, by decide⟩
      simp [polyDelayedCueMatchWorld] at hEval
    · exfalso
      have hEval := congrFun (congrFun hStep (0, false)) ⟨0, by decide⟩
      simp [polyDelayedCueMatchWorld] at hEval
    · cases q1 <;> cases q2
      · exact holds
      · exfalso
        have hEval := congrFun (congrFun hStep (3, false)) ⟨0, by decide⟩
        simp [polyDelayedCueMatchWorld] at hEval
      · exfalso
        have hEval := congrFun (congrFun hStep (3, false)) ⟨0, by decide⟩
        simp [polyDelayedCueMatchWorld] at hEval
      · exact holds

theorem polyDelayedCueMatchTask_freezesWindow_fails (rival : PolyAgent perceivingPolyInterface)
    {w : ℕ} (hw : w ≤ 1)
    (frozen : PolyFreezesWithWindowOnClass polyDelayedCueMatchClass rival 1 w) :
    PolyDeterministicFails polyDelayedCueMatchTask rival := by
  by_contra hAll
  let wF := polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 false true
  let wT := polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 true true
  let s0F : wF.State := (0, false)
  let s0T : wT.State := (0, false)
  have hFalse : (PolyKernel.stateAt wF rival s0F 4).2 = true :=
    (Classical.byContradiction fun hNe => hAll ⟨(false, true), hNe⟩).1
  have hTrue : (PolyKernel.stateAt wT rival s0T 4).2 = true :=
    (Classical.byContradiction fun hNe => hAll ⟨(true, true), hNe⟩).1
  have hEq1 : PolyKernel.memoryAt wF rival s0F 1 = PolyKernel.memoryAt wT rival s0T 1 := rfl
  have hS2F : PolyKernel.stateAt wF rival s0F 2 = (2, false) := by
    change wF.step (1, decide ((PolyKernel.actionAt wF rival s0F 0).val = 0))
      (PolyKernel.actionAt wF rival s0F 1) = (2, false)
    rfl
  have hS2T : PolyKernel.stateAt wT rival s0T 2 = (2, false) := by
    change wT.step (1, decide ((PolyKernel.actionAt wT rival s0T 0).val = 1))
      (PolyKernel.actionAt wT rival s0T 1) = (2, false)
    rfl
  have hS3F : PolyKernel.stateAt wF rival s0F 3 = (3, false) := by
    change wF.step (PolyKernel.stateAt wF rival s0F 2)
      (PolyKernel.actionAt wF rival s0F 2) = (3, false)
    rw [hS2F]
    rfl
  have hS3T : PolyKernel.stateAt wT rival s0T 3 = (3, false) := by
    change wT.step (PolyKernel.stateAt wT rival s0T 2)
      (PolyKernel.actionAt wT rival s0T 2) = (3, false)
    rw [hS2T]
    rfl
  have hAct3 : PolyKernel.actionAt wF rival s0F 3 = PolyKernel.actionAt wT rival s0T 3 := by
    refine (frozen (false, true)).actionAt_eq_of_recent_eq (later := 2) hEq1 fun k hle hwin => ?_
    have hk : k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl
    · change wF.percept (PolyKernel.stateAt wF rival s0F 2) =
        wT.percept (PolyKernel.stateAt wT rival s0T 2)
      rw [hS2F, hS2T]
      rfl
    · change wF.percept (PolyKernel.stateAt wF rival s0F 3) =
        wT.percept (PolyKernel.stateAt wT rival s0T 3)
      rw [hS3F, hS3T]
      rfl
  have hStepF : (PolyKernel.stateAt wF rival s0F 4).2 =
      decide ((PolyKernel.actionAt wF rival s0F 3).val = 0) := by
    change (wF.step (PolyKernel.stateAt wF rival s0F 3)
      (PolyKernel.actionAt wF rival s0F 3)).2 = _
    rw [hS3F]
    rfl
  have hStepT : (PolyKernel.stateAt wT rival s0T 4).2 =
      decide ((PolyKernel.actionAt wT rival s0T 3).val = 1) := by
    change (wT.step (PolyKernel.stateAt wT rival s0T 3)
      (PolyKernel.actionAt wT rival s0T 3)).2 = _
    rw [hS3T]
    rfl
  rw [hStepF] at hFalse
  rw [hStepT, ← hAct3] at hTrue
  have h0 : (PolyKernel.actionAt wF rival s0F 3).val = 0 := of_decide_eq_true hFalse
  have h1 : (PolyKernel.actionAt wF rival s0F 3).val = 1 := of_decide_eq_true hTrue
  omega

theorem polyDelayedCueMatchTask_rewardOnly_fails (rival : PolyAgent perceivingPolyInterface)
    (blind : PolyRunsAsRewardOnly polyDelayedCueMatchClass rival) :
    PolyDeterministicFails polyDelayedCueMatchTask rival := by
  obtain ⟨shadow, hDriven, hTrace⟩ := blind
  let wT := polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 false true
  let wF := polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 false false
  let s0T : wT.State := (0, false)
  let s0F : wF.State := (0, false)
  have hA0 : PolyKernel.actionAt wT shadow s0T 0 = PolyKernel.actionAt wF shadow s0F 0 := by
    rw [PolyKernel.actionAt_response wT shadow s0T 0, PolyKernel.actionAt_response wF shadow s0F 0]
    refine hDriven _ _ 0 fun k hk => ?_
    cases Nat.le_zero.mp hk
    exact ⟨rfl, rfl, rfl⟩
  have hS1Eq : PolyKernel.stateAt wF shadow s0F 1 =
      (1, decide ((PolyKernel.actionAt wF shadow s0F 0).val = 0)) := rfl
  have hS1 : PolyKernel.stateAt wT shadow s0T 1 = PolyKernel.stateAt wF shadow s0F 1 := by
    change (1, decide ((PolyKernel.actionAt wT shadow s0T 0).val = 0)) =
      (1, decide ((PolyKernel.actionAt wF shadow s0F 0).val = 0))
    rw [hA0]
  have hS2T : PolyKernel.stateAt wT shadow s0T 2 = (2, false) := by
    change wT.step (1, decide ((PolyKernel.actionAt wT shadow s0T 0).val = 0))
      (PolyKernel.actionAt wT shadow s0T 1) = (2, false)
    rfl
  have hS2F : PolyKernel.stateAt wF shadow s0F 2 = (2, false) := by
    change wF.step (1, decide ((PolyKernel.actionAt wF shadow s0F 0).val = 0))
      (PolyKernel.actionAt wF shadow s0F 1) = (2, false)
    rfl
  have hS3T : PolyKernel.stateAt wT shadow s0T 3 = (3, false) := by
    change wT.step (PolyKernel.stateAt wT shadow s0T 2)
      (PolyKernel.actionAt wT shadow s0T 2) = (3, false)
    rw [hS2T]
    rfl
  have hS3F : PolyKernel.stateAt wF shadow s0F 3 = (3, false) := by
    change wF.step (PolyKernel.stateAt wF shadow s0F 2)
      (PolyKernel.actionAt wF shadow s0F 2) = (3, false)
    rw [hS2F]
    rfl
  have hA3 : PolyKernel.actionAt wT shadow s0T 3 = PolyKernel.actionAt wF shadow s0F 3 := by
    rw [PolyKernel.actionAt_response wT shadow s0T 3, PolyKernel.actionAt_response wF shadow s0F 3]
    refine hDriven _ _ 3 fun k hk => ?_
    match k with
    | 0 => exact ⟨rfl, rfl, rfl⟩
    | 1 =>
      unfold PolyKernel.perceptAt
      rw [hS1, hS1Eq]
      cases decide ((PolyKernel.actionAt wF shadow s0F 0).val = 0) <;>
        simp [wT, wF, polyDelayedCueMatchWorld, mkTokenPercept]
    | 2 =>
      unfold PolyKernel.perceptAt
      rw [hS2T, hS2F]
      simp [wT, wF, polyDelayedCueMatchWorld, mkTokenPercept]
    | 3 =>
      unfold PolyKernel.perceptAt
      rw [hS3T, hS3F]
      simp [wT, wF, polyDelayedCueMatchWorld, mkTokenPercept]
    | _ + 4 => omega
  have hS4T : (PolyKernel.stateAt wT shadow s0T 4).2 =
      decide ((PolyKernel.actionAt wT shadow s0T 3).val = 0) := by
    change (wT.step (PolyKernel.stateAt wT shadow s0T 3)
      (PolyKernel.actionAt wT shadow s0T 3)).2 = _
    rw [hS3T]
    rfl
  have hS4F : (PolyKernel.stateAt wF shadow s0F 4).2 =
      decide ((PolyKernel.actionAt wF shadow s0F 3).val = 1) := by
    change (wF.step (PolyKernel.stateAt wF shadow s0F 3)
      (PolyKernel.actionAt wF shadow s0F 3)).2 = _
    rw [hS3F]
    rfl
  by_cases hAct0 : (PolyKernel.actionAt wT shadow s0T 3).val = 0
  · refine ⟨(false, false), fun hMet => ?_⟩
    have hEq := (hTrace (false, false) 4).1
    have hSh : (PolyKernel.stateAt wF shadow s0F 4).2 = true := hEq ▸ hMet.1
    rw [hS4F, ← hA3, hAct0] at hSh
    exact Bool.noConfusion hSh
  · refine ⟨(false, true), fun hMet => ?_⟩
    have hEq := (hTrace (false, true) 4).1
    have hSh : (PolyKernel.stateAt wT shadow s0T 4).2 = true := hEq ▸ hMet.1
    rw [hS4T] at hSh
    exact hAct0 (of_decide_eq_true hSh)

theorem polyCueMatchLearner_delayed_joint_solves (secret queryIsFirst : Bool)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface) :
    let world' := permutePolyWorld π (relabelPolyWorld σ
      (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 secret queryIsFirst))
    (PolyKernel.stateAt world' (polyCueMatchLearner perceivingTwo) (0, false) 4).2 = true ∧
      (π.invFun (PolyKernel.actionAt world' (polyCueMatchLearner perceivingTwo) (0, false) 3)).val =
        if (if queryIsFirst then secret else !secret) then 1 else 0 := by
  let a0 : PolyAction perceivingPolyInterface := ⟨0, by decide⟩
  let a1 : PolyAction perceivingPolyInterface := ⟨1, perceivingTwo⟩
  have hBij : ∀ x y : PolyAction perceivingPolyInterface, π.invFun x = π.invFun y → x = y := by
    intro x y hEq
    have := congrArg π.toFun hEq
    rwa [π.right_inv, π.right_inv] at this
  have hNeA : π.invFun a0 ≠ π.invFun a1 := by
    intro hEq
    have hVal := congrArg Fin.val (hBij a0 a1 hEq)
    simp [a0, a1] at hVal
  have h0Lt : (π.invFun a0).val < 2 := (π.invFun a0).isLt
  have h1Lt : (π.invFun a1).val < 2 := (π.invFun a1).isLt
  have hValNe : (π.invFun a0).val ≠ (π.invFun a1).val := fun h => hNeA (Fin.ext h)
  have hCases :
      ((π.invFun a0).val = 0 ∧ (π.invFun a1).val = 1) ∨
      ((π.invFun a0).val = 1 ∧ (π.invFun a1).val = 0) := by omega
  have hMask : permuteActionMask π (ActionMask.all perceivingPolyInterface.maxActions) =
      ActionMask.all perceivingPolyInterface.maxActions := permuteActionMask_all π
  have hRelNe : relabelSensorWord σ perceivingTok1 ≠ relabelSensorWord σ perceivingTok0 :=
    fun hEq => perceivingToks_ne (relabelSensorWord_injective σ hEq).symm
  have hBeqNe :
      (some (relabelSensorWord σ perceivingTok1) == some (relabelSensorWord σ perceivingTok0)) =
        false := by
    rw [beq_eq_false_iff_ne]
    intro hSome
    exact hRelNe (Option.some.inj hSome)
  have hZeroNeOne : Binary32.zero ≠ Binary32.one := by decide
  dsimp only
  rcases hCases with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩ <;> cases secret <;> cases queryIsFirst <;>
    simp [PolyKernel.stateAt, PolyKernel.actionAt, PolyKernel.memoryAt, PolyKernel.perceptAt,
      PolyKernel.loop, PolyKernel.interact, permutePolyWorld, permutePolyPercept,
      relabelPolyWorld, relabelPolyPercept, relabelStructuredObs, relabelTokens_singleton,
      polyDelayedCueMatchWorld, mkTokenPercept, polyCueMatchLearner, hMask, chooseLegal_all,
      hBeqNe, a0, a1] at hv0 hv1 ⊢ <;>
    simp [hv0, hv1, hZeroNeOne]

private theorem perceivingConstituents_delayed_fail_trueTrue
    (c : perceivingConstituents.ConstituentId) :
    ¬ polyDelayedCueMatchTask.Goal (true, true)
      (polyTraceOf (polyDelayedCueMatchClass.world (true, true))
        (perceivingConstituents.agent c) (polyDelayedCueMatchClass.start (true, true))) := by
  cases c
  · intro hMet
    have hState : (PolyKernel.stateAt (polyDelayedCueMatchClass.world (true, true))
        perceivingConstAgent0 (0, false) 4).2 = true := hMet.1
    simp [polyDelayedCueMatchClass, polyDelayedCueMatchWorld, mkTokenPercept, PolyKernel.stateAt,
      PolyKernel.loop, PolyKernel.interact, perceivingConstAgent0, chooseLegal_all] at hState
  · intro hMet
    have hState : (PolyKernel.stateAt (polyDelayedCueMatchClass.world (true, true))
        perceivingOneShotFlipAgent (0, false) 4).2 = true := hMet.1
    simp [polyDelayedCueMatchClass, polyDelayedCueMatchWorld, mkTokenPercept, PolyKernel.stateAt,
      PolyKernel.loop, PolyKernel.interact, perceivingOneShotFlipAgent, chooseLegal_all] at hState

private theorem perceivingConstituents_delayed_action0_ne :
    PolyKernel.actionAt (polyDelayedCueMatchClass.world (true, true))
        (perceivingConstituents.agent false) (polyDelayedCueMatchClass.start (true, true)) 0 ≠
      PolyKernel.actionAt (polyDelayedCueMatchClass.world (true, true))
        (perceivingConstituents.agent true) (polyDelayedCueMatchClass.start (true, true)) 0 := by
  intro hEq
  have hVal := congrArg Fin.val hEq
  simp [perceivingConstituents, polyDelayedCueMatchClass, polyDelayedCueMatchWorld, mkTokenPercept,
    PolyKernel.actionAt, PolyKernel.memoryAt, PolyKernel.perceptAt,
    PolyKernel.stateAt, PolyKernel.loop, perceivingConstAgent0, perceivingOneShotFlipAgent,
    chooseLegal_all] at hVal

private theorem perceivingConstituents_delayed_traces_ne :
    polyTraceOf (polyDelayedCueMatchClass.world (true, true))
        (perceivingConstituents.agent false) (polyDelayedCueMatchClass.start (true, true)) ≠
      polyTraceOf (polyDelayedCueMatchClass.world (true, true))
        (perceivingConstituents.agent true) (polyDelayedCueMatchClass.start (true, true)) :=
  fun hEq => perceivingConstituents_delayed_action0_ne (congrArg (fun tr => (tr 0).2) hEq)

private def polyPairToggleWiring {iface : PolyInterface} (a0 a1 : PolyAgent iface) :
    PolyAgent iface where
  Memory := Bool × a0.Memory × a1.Memory
  initial := (false, a0.initial, a1.initial)
  act mem percept :=
    let r0 := a0.act mem.2.1 percept
    let r1 := a1.act mem.2.2 percept
    (if mem.1 then r1.1 else r0.1, (!mem.1, r0.2, r1.2))
  legal mem percept := by
    dsimp only
    cases mem.1
    · exact a0.legal mem.2.1 percept
    · exact a1.legal mem.2.2 percept

private theorem polyPairToggleWiring_experienceFree {iface : PolyInterface}
    {a0 a1 : PolyAgent iface} (h0 : PolyExperienceFree a0) (h1 : PolyExperienceFree a1) :
    PolyExperienceFree (polyPairToggleWiring a0 a1) := by
  obtain ⟨adv0, law0⟩ := h0
  obtain ⟨adv1, law1⟩ := h1
  refine ⟨fun mem => (!mem.1, adv0 mem.2.1, adv1 mem.2.2), fun mem percept => ?_⟩
  change (!mem.1, (a0.act mem.2.1 percept).2, (a1.act mem.2.2 percept).2) = _
  rw [law0 mem.2.1 percept, law1 mem.2.2 percept]

private def boolUnitBoolExactCodec : ExactCodec (Bool × Unit × Bool) Unit where
  format := Format.bool.pair (Format.unit.pair Format.bool)
  exact :=
    Format.pair_exact Format.bool_exact (Format.pair_exact Format.unit_exact Format.bool_exact)
  budget :=
    { maxBytes := 2
      encodeWorkBound := 3
      decodeWorkBound := 3
      memoryBoundBytes := 2 }
  encodedBounded mem := by
    rcases mem with ⟨b1, ⟨⟩, b2⟩
    change ((Format.bool.pair (Format.unit.pair Format.bool)).encode (b1, (), b2)).length ≤ 2
    cases b1 <;> cases b2 <;> decide
  encodeCosted mem :=
    CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op () ((Format.bool.pair (Format.unit.pair Format.bool)).encode mem)))
  decodeCosted bytes :=
    CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op () ((Format.bool.pair (Format.unit.pair Format.bool)).decode bytes)))
  encodeMatches _ :=
    (CostedWith.charge_val () _).trans ((CostedWith.charge_val () _).trans (CostedWith.op_val () _))
  decodeMatches _ :=
    (CostedWith.charge_val () _).trans ((CostedWith.charge_val () _).trans (CostedWith.op_val () _))
  encodeWork κ := κ () + (κ () + κ ())
  decodeWork κ := κ () + (κ () + κ ())
  encodeWithin κ mem :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.op_within () _ κ))
  decodeWithin κ bytes :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.op_within () _ κ))
  encodeUnitBound := by decide
  decodeUnitBound := by decide

private def delayedPerceivingSpec : TrackBRungSpec Unit perceivingPolyInterface where
  scope := .compositional
  task := polyDelayedCueMatchTask
  maxBytes := 19
  maxEncodeWork := 3
  maxDecodeWork := 3
  maxMemoryBytes := 19
  maxWorkPerStep := 2
  cutoff := 1
  freezeWindow := 1
  beforeHorizon := by decide
  requirePerceiving := true
  publicSolvers :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => perceivingConstAgent0
      within := fun _ _ =>
        ⟨Unit, unitExactCodec, by decide, by decide, by decide, by decide, le_rfl⟩ }
  constituents := perceivingConstituents
  naiveWiring :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => [false, true]
      wire := fun _ f =>
        polyPairToggleWiring (f false (List.Mem.head _))
          (f true (List.Mem.tail _ (List.Mem.head _)))
      within := fun _ _ =>
        ⟨Unit, boolUnitBoolExactCodec, by decide, by decide, by decide, by decide, le_rfl⟩ }

private def delayedPerceivingCandidate : TrackBCandidate Unit perceivingPolyInterface where
  seeded := ⟨fun _ => polyCueMatchLearner perceivingTwo⟩
  costSite := Unit
  codec := fun _ => cueMatchMemExactCodec
  actCosted := fun _ mem percept =>
    CostedWith.charge () (CostedWith.op () ((polyCueMatchLearner perceivingTwo).act mem percept))
  actMatches := fun _ mem percept =>
    (CostedWith.charge_val () _).trans
      (CostedWith.op_val () ((polyCueMatchLearner perceivingTwo).act mem percept))
  stepWork := fun _ κ => κ () + κ ()
  stepWithin := fun _ κ mem percept =>
    CostedWith.charge_within
      (CostedWith.op_within () ((polyCueMatchLearner perceivingTwo).act mem percept) κ)

private theorem delayedPerceiving_statement :
    TrackBRungStatement delayedPerceivingSpec delayedPerceivingCandidate := by
  let learner := polyCueMatchLearner perceivingTwo
  have hLearnerWithin : delayedPerceivingSpec.Within learner :=
    ⟨Unit, cueMatchMemExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hJoint : ∀ index : delayedPerceivingSpec.task.family.Index,
      PolyJointRelabelTraceInvariant (delayedPerceivingSpec.task.family.world index)
        (delayedPerceivingSpec.task.family.start index) (delayedPerceivingSpec.task.Goal index)
        delayedPerceivingCandidate.seeded.agent := by
    intro index π σ _
    rcases index with ⟨secret, queryIsFirst⟩
    exact polyCueMatchLearner_delayed_joint_solves secret queryIsFirst π σ
  have hMeets : PolyDeterministicMeets delayedPerceivingSpec.task
      delayedPerceivingCandidate.seeded := by
    intro _ index
    rcases index with ⟨secret, queryIsFirst⟩
    have hId := polyCueMatchLearner_delayed_joint_solves secret queryIsFirst
      (ActionPerm.id perceivingPolyInterface.maxActions.word.toNat)
      (PolyObsRelabel.id perceivingPolyInterface)
    have hL1 := loop_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id perceivingPolyInterface)
        (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1
          secret queryIsFirst))
      learner (0, false) 4
    have hL2 := loop_relabelPolyWorld_id
      (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 secret queryIsFirst)
      learner (0, false) 4
    have hA1 := actionAt_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id perceivingPolyInterface)
        (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1
          secret queryIsFirst))
      learner (0, false) 3
    have hA2 := actionAt_relabelPolyWorld_id
      (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 secret queryIsFirst)
      learner (0, false) 3
    constructor
    · have hS := hId.1
      change (PolyKernel.loop
        (permutePolyWorld (ActionPerm.id perceivingPolyInterface.maxActions.word.toNat)
          (relabelPolyWorld (PolyObsRelabel.id perceivingPolyInterface)
            (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1
              secret queryIsFirst)))
        learner (0, false) 4).1.2 = true at hS
      rw [hL1, hL2] at hS
      exact hS
    · have hAct := hId.2
      change (PolyKernel.actionAt
        (permutePolyWorld (ActionPerm.id perceivingPolyInterface.maxActions.word.toNat)
          (relabelPolyWorld (PolyObsRelabel.id perceivingPolyInterface)
            (polyDelayedCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1
              secret queryIsFirst)))
        learner (0, false) 3).val = _ at hAct
      rw [hA1, hA2] at hAct
      exact hAct
  exact
    { frame2 :=
        { beforeHorizon := delayedPerceivingSpec.beforeHorizon
          candidateMeets := hMeets
          candidateWithin := fun _ => hLearnerWithin
          beatsExperienceFree := fun rival free =>
            polyDelayedCueMatchTask_freezesWindow_fails rival (w := 0) (by decide)
              (free.freezesWithWindowOnClass polyDelayedCueMatchClass 1 0)
          beatsReactive := fun rival react =>
            polyDelayedCueMatchTask_freezesWindow_fails rival (w := 0) (by decide)
              (react.freezesWithWindowOnClass polyDelayedCueMatchClass 1 0)
          beatsRewardOnly := fun _ rival blind =>
            polyDelayedCueMatchTask_rewardOnly_fails rival blind
          beatsStopsLearning := fun rival _ _ hw frozen =>
            polyDelayedCueMatchTask_freezesWindow_fails rival hw frozen
          beatsPublicSolver := fun _ _ =>
            ⟨(true, true), perceivingConstituents_delayed_fail_trueTrue false⟩
          constituentsDistinct := fun _ =>
            ⟨false, true, Bool.noConfusion, (true, true), 0, Nat.zero_le 4,
              Or.inr perceivingConstituents_delayed_action0_ne⟩
          naiveWiringCovers := fun _ =>
            ⟨(), trivial, false, List.Mem.head _, true,
              List.Mem.tail _ (List.Mem.head _), Bool.noConfusion⟩
          constituentsFail := fun _ c =>
            ⟨(true, true), perceivingConstituents_delayed_fail_trueTrue c⟩
          naiveWiringFails := fun _ _ _ =>
            polyDelayedCueMatchTask_freezesWindow_fails _ (w := 0) (by decide)
              ((polyPairToggleWiring_experienceFree (perceivingConstituents_experienceFree false)
                (perceivingConstituents_experienceFree true)).freezesWithWindowOnClass
                polyDelayedCueMatchClass 1 0)
          nonDecomposable := fun _ ⟨cover, hCover⟩ =>
            perceivingConstituents_delayed_fail_trueTrue (cover (true, true)) (hCover (true, true))
          nonFactorized := fun _ ⟨split⟩ => by
            have hFree : PolyExperienceFree split.parallelProduct :=
              split.parallelProduct_experienceFree fun j =>
                perceivingConstituents_experienceFree (split.member j)
            obtain ⟨idx, hFail⟩ := polyDelayedCueMatchTask_freezesWindow_fails
              split.parallelProduct (w := 0) (by decide)
              (hFree.freezesWithWindowOnClass polyDelayedCueMatchClass 1 0)
            exact hFail (split.parallelProduct_meets idx) }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
      stepWorkWithin := fun _ => le_rfl }

theorem inhabited_compositional_perceiving_draft :
    ∃ (spec : TrackBRungSpec Unit perceivingPolyInterface)
      (candidate : TrackBCandidate Unit perceivingPolyInterface)
      (idx : spec.task.family.Index)
      (c₀ c₁ : spec.constituents.ConstituentId),
      spec.scope = .compositional ∧
      spec.requirePerceiving = true ∧
      TrackBRungStatement spec candidate ∧
      polyTraceOf (spec.task.family.world idx) (spec.constituents.agent c₀)
          (spec.task.family.start idx) ≠
        polyTraceOf (spec.task.family.world idx) (spec.constituents.agent c₁)
          (spec.task.family.start idx) :=
  ⟨delayedPerceivingSpec, delayedPerceivingCandidate, (true, true), false, true, rfl, rfl,
    delayedPerceiving_statement, perceivingConstituents_delayed_traces_ne⟩

theorem inhabited_slidingWindow_refuses_oneStepWindow :
    ∃ (spec : TrackBRungSpec Unit perceivingPolyInterface)
      (candidate : TrackBCandidate Unit perceivingPolyInterface),
      spec.scope = .compositional ∧
      spec.requirePerceiving = true ∧
      1 ≤ spec.freezeWindow ∧
      TrackBRungStatement spec candidate ∧
      ∀ (choose : Option (PolyPercept perceivingPolyInterface) →
          PolyPercept perceivingPolyInterface → PolyAction perceivingPolyInterface)
        (chooseLegal : ∀ prev curr, PolyAction.Legal curr.available (choose prev curr)),
        PolyDeterministicFails spec.task (polyOneStepWindowAgent choose chooseLegal) :=
  ⟨delayedPerceivingSpec, delayedPerceivingCandidate, rfl, rfl, le_rfl,
    delayedPerceiving_statement,
    fun choose chooseLegal =>
      polyDelayedCueMatchTask_freezesWindow_fails (polyOneStepWindowAgent choose chooseLegal) le_rfl
        (polyOneStepWindowAgent_freezesWithWindowOnClass polyDelayedCueMatchClass
          choose chooseLegal 1)⟩

structure TrackBExpectedRegretSpec (Seed : Type) (iface : PolyInterface) where
  scope : Frame2Scope
  family : PolyWorldClass iface
  spec : PolyExpectedRegretSpec Seed iface family
  maxHorizon : ℕ
  maxBytes : Nat
  maxEncodeWork : Nat
  maxDecodeWork : Nat
  maxMemoryBytes : Nat
  maxWorkPerStep : Nat
  cutoff : ℕ
  freezeWindow : ℕ
  beforeHorizon : cutoff < maxHorizon
  horizonActive : spec.minHorizon ≤ maxHorizon
  requirePerceiving : Bool
  publicSolvers : PolyPublicSolverClass iface
    (fun agent => PolyCodecWithin agent maxBytes maxEncodeWork maxDecodeWork maxMemoryBytes)
  constituents : PolyUncomposedConstituents iface
  naiveWiring : PolySoundNaiveWiring iface
    (fun agent => PolyCodecWithin agent maxBytes maxEncodeWork maxDecodeWork maxMemoryBytes)
    constituents

abbrev TrackBExpectedRegretSpec.Within {Seed : Type} {iface : PolyInterface}
    (rspec : TrackBExpectedRegretSpec Seed iface) (agent : PolyAgent iface) : Prop :=
  PolyCodecWithin agent rspec.maxBytes rspec.maxEncodeWork rspec.maxDecodeWork rspec.maxMemoryBytes

structure TrackBExpectedRegretStatement {Seed : Type} {iface : PolyInterface}
    (rspec : TrackBExpectedRegretSpec Seed iface) (candidate : TrackBCandidate Seed iface) :
    Prop where
  frame2 : PolyExpectedRegretResult rspec.scope rspec.family rspec.spec rspec.Within
    rspec.cutoff rspec.maxHorizon rspec.freezeWindow rspec.requirePerceiving
    rspec.publicSolvers rspec.constituents rspec.naiveWiring candidate.seeded
  jointRelabelInvariant :
    PolyJointRelabelExpectedRegretInvariant rspec.spec candidate.seeded
  codecWithin : ∀ seed : Seed,
    (candidate.codec seed).budget.maxBytes ≤ rspec.maxBytes ∧
    (candidate.codec seed).budget.encodeWorkBound ≤ rspec.maxEncodeWork ∧
    (candidate.codec seed).budget.decodeWorkBound ≤ rspec.maxDecodeWork ∧
    (candidate.codec seed).budget.memoryBoundBytes ≤ rspec.maxMemoryBytes ∧
    (candidate.codec seed).budget.maxBytes ≤ (candidate.codec seed).budget.memoryBoundBytes
  stepWorkWithin : ∀ seed : Seed,
    candidate.stepWork seed (fun _ => 1) ≤ rspec.maxWorkPerStep

theorem TrackBExpectedRegretStatement.refuses_unionRivalMixture {Seed : Type}
    {iface : PolyInterface} {rspec : TrackBExpectedRegretSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBExpectedRegretStatement rspec candidate)
    (hMix : IsPolyUnionRivalMixture rspec.scope rspec.family rspec.Within rspec.cutoff
      rspec.freezeWindow rspec.requirePerceiving rspec.publicSolvers rspec.constituents
      rspec.naiveWiring rspec.spec.dist candidate.seeded) : False :=
  holds.frame2.refuses_unionRivalMixture hMix

theorem TrackBExpectedRegretStatement.refuses_experienceFree {Seed : Type}
    {iface : PolyInterface} {rspec : TrackBExpectedRegretSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBExpectedRegretStatement rspec candidate)
    (hFree : ∀ seed ∈ rspec.spec.dist.support, PolyExperienceFree (candidate.seeded.agent seed)) :
    False :=
  holds.frame2.refuses_unionRivalMixture fun seed hs => Or.inl (hFree seed hs)

theorem TrackBExpectedRegretStatement.refuses_reactive {Seed : Type}
    {iface : PolyInterface} {rspec : TrackBExpectedRegretSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBExpectedRegretStatement rspec candidate)
    (hReact : ∀ seed ∈ rspec.spec.dist.support, PolyReactive (candidate.seeded.agent seed)) :
    False :=
  holds.frame2.refuses_unionRivalMixture fun seed hs => Or.inr (Or.inl (hReact seed hs))

theorem TrackBExpectedRegretStatement.refuses_rewardOnly {Seed : Type}
    {iface : PolyInterface} {rspec : TrackBExpectedRegretSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBExpectedRegretStatement rspec candidate)
    (hPerc : rspec.requirePerceiving = true)
    (hBlind : ∀ seed ∈ rspec.spec.dist.support,
      PolyRunsAsRewardOnly rspec.family (candidate.seeded.agent seed)) : False :=
  holds.frame2.refuses_unionRivalMixture fun seed hs =>
    Or.inr (Or.inr (Or.inl ⟨hPerc, hBlind seed hs⟩))

theorem TrackBExpectedRegretStatement.refuses_frozenWithWindow_le {Seed : Type}
    {iface : PolyInterface} {rspec : TrackBExpectedRegretSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBExpectedRegretStatement rspec candidate)
    (hFroz : ∀ seed ∈ rspec.spec.dist.support,
      ∃ t ≤ rspec.cutoff, ∃ w ≤ rspec.freezeWindow,
        PolyFreezesWithWindowOnClass rspec.family (candidate.seeded.agent seed) t w) : False :=
  holds.frame2.refuses_unionRivalMixture fun seed hs => by
    obtain ⟨t, ht, w, hw, hF⟩ := hFroz seed hs
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨holds.frame2.candidateWithin seed, w, hw,
      hF.mono_time ht⟩)))

theorem TrackBExpectedRegretStatement.refuses_publicSolver {Seed : Type}
    {iface : PolyInterface} {rspec : TrackBExpectedRegretSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBExpectedRegretStatement rspec candidate)
    (hPub : IsPolyPublicSolverMixture rspec.publicSolvers rspec.spec.dist candidate.seeded) :
    False :=
  holds.frame2.refuses_publicSolver hPub

theorem TrackBExpectedRegretStatement.refuses_constituent {Seed : Type}
    {iface : PolyInterface} {rspec : TrackBExpectedRegretSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBExpectedRegretStatement rspec candidate)
    (hScope : rspec.scope = .compositional)
    (hConst : IsPolyConstituentMixture rspec.constituents rspec.spec.dist candidate.seeded) :
    False :=
  holds.frame2.refuses_constituent hScope hConst

theorem TrackBExpectedRegretStatement.refuses_naiveWiring {Seed : Type}
    {iface : PolyInterface} {rspec : TrackBExpectedRegretSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBExpectedRegretStatement rspec candidate)
    (hScope : rspec.scope = .compositional)
    (hWire : IsPolyNaiveWiringMixture rspec.naiveWiring rspec.spec.dist candidate.seeded) :
    False :=
  holds.frame2.refuses_naiveWiring hScope hWire

theorem TrackBExpectedRegretStatement.refuses_disjointUnion {Seed : Type}
    {iface : PolyInterface} {rspec : TrackBExpectedRegretSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBExpectedRegretStatement rspec candidate)
    (hScope : rspec.scope = .compositional)
    (hDecomp : PolyExpectedRegretDisjointUnionDecomposable rspec.spec rspec.constituents) :
    False :=
  holds.frame2.refuses_disjointUnion hScope hDecomp

theorem TrackBExpectedRegretStatement.refuses_factorized {Seed : Type}
    {iface : PolyInterface} {rspec : TrackBExpectedRegretSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBExpectedRegretStatement rspec candidate)
    (hScope : rspec.scope = .compositional)
    {RivalSeed : Type} (rivalDist : SeedDist RivalSeed)
    (split : PolyExpectedRegretParallelChannelFactorization (rspec.spec.withDist rivalDist)
      rspec.maxHorizon rspec.constituents) : False :=
  holds.frame2.refuses_factorizedGoal_anyDist hScope rivalDist split

structure TrackBHighProbSpec (Seed : Type) (iface : PolyInterface) where
  scope : Frame2Scope
  family : PolyWorldClass iface
  spec : PolyHighProbSpec Seed iface family
  maxBytes : Nat
  maxEncodeWork : Nat
  maxDecodeWork : Nat
  maxMemoryBytes : Nat
  maxWorkPerStep : Nat
  cutoff : ℕ
  freezeWindow : ℕ
  beforeHorizon : cutoff < spec.horizon
  requirePerceiving : Bool
  publicSolvers : PolyPublicSolverClass iface
    (fun agent => PolyCodecWithin agent maxBytes maxEncodeWork maxDecodeWork maxMemoryBytes)
  constituents : PolyUncomposedConstituents iface
  naiveWiring : PolySoundNaiveWiring iface
    (fun agent => PolyCodecWithin agent maxBytes maxEncodeWork maxDecodeWork maxMemoryBytes)
    constituents

abbrev TrackBHighProbSpec.Within {Seed : Type} {iface : PolyInterface}
    (hspec : TrackBHighProbSpec Seed iface) (agent : PolyAgent iface) : Prop :=
  PolyCodecWithin agent hspec.maxBytes hspec.maxEncodeWork hspec.maxDecodeWork hspec.maxMemoryBytes

structure TrackBHighProbStatement {Seed : Type} {iface : PolyInterface}
    (hspec : TrackBHighProbSpec Seed iface) (candidate : TrackBCandidate Seed iface) : Prop where
  frame2 : PolyHighProbResult hspec.scope hspec.family hspec.spec hspec.Within
    hspec.cutoff hspec.freezeWindow hspec.requirePerceiving
    hspec.publicSolvers hspec.constituents hspec.naiveWiring candidate.seeded
  jointRelabelInvariant : PolyJointRelabelHighProbInvariant hspec.spec candidate.seeded
  codecWithin : ∀ seed : Seed,
    (candidate.codec seed).budget.maxBytes ≤ hspec.maxBytes ∧
    (candidate.codec seed).budget.encodeWorkBound ≤ hspec.maxEncodeWork ∧
    (candidate.codec seed).budget.decodeWorkBound ≤ hspec.maxDecodeWork ∧
    (candidate.codec seed).budget.memoryBoundBytes ≤ hspec.maxMemoryBytes ∧
    (candidate.codec seed).budget.maxBytes ≤ (candidate.codec seed).budget.memoryBoundBytes
  stepWorkWithin : ∀ seed : Seed,
    candidate.stepWork seed (fun _ => 1) ≤ hspec.maxWorkPerStep

theorem TrackBHighProbStatement.refuses_unionRivalMixture {Seed : Type}
    {iface : PolyInterface} {hspec : TrackBHighProbSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBHighProbStatement hspec candidate)
    (hMix : IsPolyUnionRivalMixture hspec.scope hspec.family hspec.Within hspec.cutoff
      hspec.freezeWindow hspec.requirePerceiving hspec.publicSolvers hspec.constituents
      hspec.naiveWiring hspec.spec.dist candidate.seeded) : False :=
  holds.frame2.refuses_unionRivalMixture hMix

theorem TrackBHighProbStatement.refuses_experienceFree {Seed : Type}
    {iface : PolyInterface} {hspec : TrackBHighProbSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBHighProbStatement hspec candidate)
    (hFree : ∀ seed ∈ hspec.spec.dist.support, PolyExperienceFree (candidate.seeded.agent seed)) :
    False :=
  holds.frame2.refuses_unionRivalMixture fun seed hs => Or.inl (hFree seed hs)

theorem TrackBHighProbStatement.refuses_reactive {Seed : Type}
    {iface : PolyInterface} {hspec : TrackBHighProbSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBHighProbStatement hspec candidate)
    (hReact : ∀ seed ∈ hspec.spec.dist.support, PolyReactive (candidate.seeded.agent seed)) :
    False :=
  holds.frame2.refuses_unionRivalMixture fun seed hs => Or.inr (Or.inl (hReact seed hs))

theorem TrackBHighProbStatement.refuses_rewardOnly {Seed : Type}
    {iface : PolyInterface} {hspec : TrackBHighProbSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBHighProbStatement hspec candidate)
    (hPerc : hspec.requirePerceiving = true)
    (hBlind : ∀ seed ∈ hspec.spec.dist.support,
      PolyRunsAsRewardOnly hspec.family (candidate.seeded.agent seed)) : False :=
  holds.frame2.refuses_unionRivalMixture fun seed hs =>
    Or.inr (Or.inr (Or.inl ⟨hPerc, hBlind seed hs⟩))

theorem TrackBHighProbStatement.refuses_frozenWithWindow_le {Seed : Type}
    {iface : PolyInterface} {hspec : TrackBHighProbSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBHighProbStatement hspec candidate)
    (hFroz : ∀ seed ∈ hspec.spec.dist.support,
      ∃ t ≤ hspec.cutoff, ∃ w ≤ hspec.freezeWindow,
        PolyFreezesWithWindowOnClass hspec.family (candidate.seeded.agent seed) t w) : False :=
  holds.frame2.refuses_unionRivalMixture fun seed hs => by
    obtain ⟨t, ht, w, hw, hF⟩ := hFroz seed hs
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨holds.frame2.candidateWithin seed, w, hw,
      hF.mono_time ht⟩)))

theorem TrackBHighProbStatement.refuses_publicSolver {Seed : Type}
    {iface : PolyInterface} {hspec : TrackBHighProbSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBHighProbStatement hspec candidate)
    (hPub : IsPolyPublicSolverMixture hspec.publicSolvers hspec.spec.dist candidate.seeded) :
    False :=
  holds.frame2.refuses_publicSolver hPub

theorem TrackBHighProbStatement.refuses_constituent {Seed : Type}
    {iface : PolyInterface} {hspec : TrackBHighProbSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBHighProbStatement hspec candidate)
    (hScope : hspec.scope = .compositional)
    (hConst : IsPolyConstituentMixture hspec.constituents hspec.spec.dist candidate.seeded) :
    False :=
  holds.frame2.refuses_constituent hScope hConst

theorem TrackBHighProbStatement.refuses_naiveWiring {Seed : Type}
    {iface : PolyInterface} {hspec : TrackBHighProbSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBHighProbStatement hspec candidate)
    (hScope : hspec.scope = .compositional)
    (hWire : IsPolyNaiveWiringMixture hspec.naiveWiring hspec.spec.dist candidate.seeded) :
    False :=
  holds.frame2.refuses_naiveWiring hScope hWire

theorem TrackBHighProbStatement.refuses_disjointUnion {Seed : Type}
    {iface : PolyInterface} {hspec : TrackBHighProbSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBHighProbStatement hspec candidate)
    (hScope : hspec.scope = .compositional)
    (hDecomp : PolyHighProbDisjointUnionDecomposable hspec.spec hspec.constituents) : False :=
  holds.frame2.refuses_disjointUnion hScope hDecomp

theorem TrackBHighProbStatement.refuses_factorized {Seed : Type}
    {iface : PolyInterface} {hspec : TrackBHighProbSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBHighProbStatement hspec candidate)
    (hScope : hspec.scope = .compositional)
    {RivalSeed : Type} (rivalDist : SeedDist RivalSeed)
    (split : PolyHighProbParallelChannelFactorization (hspec.spec.withDist rivalDist)
      hspec.constituents) : False :=
  holds.frame2.refuses_factorizedProductGoal_anyDist hScope rivalDist split

private theorem delayedTwoPhase_activeRival_detFail
    {scope : Frame2Scope} {Within : PolyAgent draftPolyInterface → Prop}
    {publicSolvers : PolyPublicSolverClass draftPolyInterface Within}
    {constituents : PolyUncomposedConstituents draftPolyInterface}
    {naiveWiring : PolySoundNaiveWiring draftPolyInterface Within constituents}
    {rival : PolyAgent draftPolyInterface}
    (hRiv : IsPolyActiveRival scope (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept)
      Within 2 1 false publicSolvers constituents naiveWiring rival)
    (hPub : ∀ p, publicSolvers.Admissible p →
      PolyDeterministicFails
        (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept) (publicSolvers.solver p))
    (hConst : scope = .compositional → ∀ c : constituents.ConstituentId,
      PolyDeterministicFails
        (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept) (constituents.agent c))
    (hNaive : scope = .compositional → ∀ p, naiveWiring.Admissible p →
      PolyDeterministicFails
        (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept) (naiveWiring.wired p)) :
    PolyDeterministicFails
      (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept) rival := by
  rcases hRiv with hFree | hReact | ⟨hFalse, _⟩ | ⟨_, w, hw, hFroz⟩ |
      ⟨p, hAdm, rfl⟩ | ⟨hScope, c, rfl⟩ | ⟨hScope, p, hAdm, rfl⟩
  · exact polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept rival
      (w := 0) (by decide)
      (hFree.freezesWithWindowOnClass
        (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
  · exact polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept rival
      (w := 0) (by decide)
      (hReact.freezesWithWindowOnClass
        (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
  · exact Bool.noConfusion hFalse
  · exact polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept rival
      hw hFroz
  · exact hPub p hAdm
  · exact hConst hScope c
  · exact hNaive hScope p hAdm

private def draftStochasticCandidate : TrackBCandidate Bool draftPolyInterface where
  seeded := ⟨fun b => if b then draftConstPolyAgent else draftLearner⟩
  costSite := Unit
  codec b :=
    match b with
    | false => boolPairExactCodec
    | true => unitExactCodec
  actCosted b mem percept :=
    match b with
    | false => CostedWith.op () (draftLearner.act mem percept)
    | true => CostedWith.op () (draftConstPolyAgent.act mem percept)
  actMatches b mem percept := by
    cases b
    · exact CostedWith.op_val () (draftLearner.act mem percept)
    · exact CostedWith.op_val () (draftConstPolyAgent.act mem percept)
  stepWork _ κ := κ ()
  stepWithin b κ mem percept := by
    cases b
    · exact CostedWith.op_within () (draftLearner.act mem percept) κ
    · exact CostedWith.op_within () (draftConstPolyAgent.act mem percept) κ

private theorem draftLearner_delayed_unpermuted_solves (secret : Bool) :
    (PolyKernel.stateAt
      (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
      draftLearner (0, false) 6).2 = true := by
  have hId := draftLearner_delayed_joint_solves
    (ActionPerm.id draftPolyInterface.maxActions.word.toNat)
    (PolyObsRelabel.id draftPolyInterface) secret
  have hL1 := loop_permutePolyWorld_id
    (relabelPolyWorld (PolyObsRelabel.id draftPolyInterface)
      (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret))
    draftLearner (0, false) 6
  have hL2 := loop_relabelPolyWorld_id
    (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
    draftLearner (0, false) 6
  change (PolyKernel.loop
    (permutePolyWorld (ActionPerm.id draftPolyInterface.maxActions.word.toNat)
      (relabelPolyWorld (PolyObsRelabel.id draftPolyInterface)
        (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
    draftLearner (0, false) 6).1.2 = true at hId
  rw [hL1, hL2] at hId
  exact hId

private theorem quarter_mul_bool_le_quarter (b : Bool) :
    (1 - (1 : ℚ) / 4) * 0 + (1 : ℚ) / 4 * (if b then (0 : ℚ) else 1) ≤ (1 : ℚ) / 4 := by
  cases b <;> simp

private def draftDelayedRegretSpec :
    PolyExpectedRegretSpec Bool draftPolyInterface
      (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) where
  dist := skewedBoolDist ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2
  regret := fun _ _ tr => if (tr 6).1.2 then 0 else 1
  regretNonneg := fun _ _ tr => by cases (tr 6).1.2 <;> [exact zero_le_one; exact le_rfl]
  minHorizon := 6
  withinHorizon := fun _ _ hMin _ _ hEq => by rw [hEq 6 hMin]
  bound := fun _ => (1 : ℚ) / 4
  sameWorld := fun first second hw _ _ _ => by
    cases first <;> cases second
    · rfl
    · exfalso
      have hStep : (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept false).step =
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept true).step :=
        eq_of_heq (polyWorld_step_heq hw)
      have hEval := congrFun (congrFun hStep (2, false)) ⟨0, by decide⟩
      simp [polyDelayedTwoPhaseWorld] at hEval
    · exfalso
      have hStep : (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept true).step =
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept false).step :=
        eq_of_heq (polyWorld_step_heq hw)
      have hEval := congrFun (congrFun hStep (2, false)) ⟨0, by decide⟩
      simp [polyDelayedTwoPhaseWorld] at hEval
    · rfl

private theorem draftStochastic_joint_expectedRegret :
    PolyJointRelabelExpectedRegretInvariant draftDelayedRegretSpec
      draftStochasticCandidate.seeded := by
  intro π σ secret h hMin
  dsimp only [draftDelayedRegretSpec, polyDelayedTwoPhaseClass, polyTraceOf]
  rw [skewedBoolDist_expect]
  have hWin := draftLearner_delayed_joint_solves π σ secret
  change (1 - (1 : ℚ) / 4) *
      (if (PolyKernel.stateAt
          (permutePolyWorld π (relabelPolyWorld σ
            (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
          draftLearner (0, false) 6).2 then (0 : ℚ) else 1) +
      (1 : ℚ) / 4 *
      (if (PolyKernel.stateAt
          (permutePolyWorld π (relabelPolyWorld σ
            (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
          draftConstPolyAgent (0, false) 6).2 then (0 : ℚ) else 1) ≤ (1 : ℚ) / 4
  rw [hWin]
  exact quarter_mul_bool_le_quarter _

private theorem draftDelayedRegret_notMeets_of_detFail
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed draftPolyInterface)
    (hFail : ∀ seed ∈ rivalDist.support,
      PolyDeterministicFails
        (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept) (rival.agent seed)) :
    ¬ PolyMeetsExpectedRegret ((draftDelayedRegretSpec.withDist rivalDist).upTo 6) rival := by
  intro hMet
  rw [polyMeetsExpectedRegret_upTo_iff] at hMet
  have hF : rivalDist.expect (fun s =>
      draftDelayedRegretSpec.regret false 6
        (polyTraceOf
          ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).world false)
          (rival.agent s)
          ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).start false))) ≤
      (1 : ℚ) / 4 := hMet false 6 le_rfl le_rfl
  have hT : rivalDist.expect (fun s =>
      draftDelayedRegretSpec.regret true 6
        (polyTraceOf
          ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).world true)
          (rival.agent s)
          ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).start true))) ≤
      (1 : ℚ) / 4 := hMet true 6 le_rfl le_rfl
  have hOneLe : (1 : ℚ) ≤ (1 : ℚ) / 4 + (1 : ℚ) / 4 := by
    calc (1 : ℚ) = rivalDist.expect (fun _ => 1) := (rivalDist.expect_const 1).symm
      _ ≤ rivalDist.expect (fun s =>
            draftDelayedRegretSpec.regret false 6
              (polyTraceOf
                ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).world false)
                (rival.agent s)
                ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).start false)) +
            draftDelayedRegretSpec.regret true 6
              (polyTraceOf
                ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).world true)
                (rival.agent s)
                ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).start true))) := by
          refine rivalDist.expect_mono fun s hs => ?_
          obtain ⟨idx, hIdxFail⟩ := hFail s hs
          cases idx
          · have hN : (polyTraceOf
                (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept false)
                (rival.agent s) (0, false) 6).1.2 = false :=
              Bool.eq_false_iff.mpr hIdxFail
            dsimp only [draftDelayedRegretSpec, polyDelayedTwoPhaseClass]
            rw [hN]
            cases (polyTraceOf
                (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept true)
                (rival.agent s) (0, false) 6).1.2 <;> simp [zero_le_one]
          · have hN : (polyTraceOf
                (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept true)
                (rival.agent s) (0, false) 6).1.2 = false :=
              Bool.eq_false_iff.mpr hIdxFail
            dsimp only [draftDelayedRegretSpec, polyDelayedTwoPhaseClass]
            rw [hN]
            cases (polyTraceOf
                (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept false)
                (rival.agent s) (0, false) 6).1.2 <;> simp [zero_le_one]
      _ = rivalDist.expect (fun s =>
            draftDelayedRegretSpec.regret false 6
              (polyTraceOf
                ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).world false)
                (rival.agent s)
                ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).start false))) +
          rivalDist.expect (fun s =>
            draftDelayedRegretSpec.regret true 6
              (polyTraceOf
                ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).world true)
                (rival.agent s)
                ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).start true))) :=
          rivalDist.expect_add _ _
      _ ≤ (1 : ℚ) / 4 + (1 : ℚ) / 4 := add_le_add hF hT
  rw [quarter_add_quarter] at hOneLe
  exact not_lt_of_ge hOneLe half_bounds.2

private theorem draftStochastic_pos_expectedRegret (secret : Bool)
    (hSecretFail : ¬ (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept).Goal secret
      (polyTraceOf (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
        draftConstPolyAgent (0, false))) :
    0 < draftDelayedRegretSpec.dist.expect (fun s =>
      draftDelayedRegretSpec.regret secret 6
        (polyTraceOf
          ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).world secret)
          (draftStochasticCandidate.seeded.agent s)
          ((polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept).start secret))) := by
  dsimp only [draftDelayedRegretSpec, polyDelayedTwoPhaseClass, polyTraceOf]
  rw [skewedBoolDist_expect]
  have hWin := draftLearner_delayed_unpermuted_solves secret
  have hFail : (PolyKernel.stateAt
      (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
      draftConstPolyAgent (0, false) 6).2 = false :=
    Bool.eq_false_iff.mpr hSecretFail
  change 0 < (1 - (1 : ℚ) / 4) *
      (if (PolyKernel.stateAt
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
          draftLearner (0, false) 6).2 then (0 : ℚ) else 1) +
      (1 : ℚ) / 4 *
      (if (PolyKernel.stateAt
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
          draftConstPolyAgent (0, false) 6).2 then (0 : ℚ) else 1)
  rw [hWin, hFail]
  simp only [↓reduceIte, Bool.false_eq_true, mul_zero, zero_add, mul_one]
  exact quarter_bounds.1

theorem inhabited_expectedRegret_draft :
    ∃ (rspec : TrackBExpectedRegretSpec Bool draftPolyInterface)
      (candidate : TrackBCandidate Bool draftPolyInterface),
      TrackBExpectedRegretStatement rspec candidate ∧
      ∃ i : rspec.family.Index,
        0 < rspec.spec.dist.expect (fun s =>
          rspec.spec.regret i rspec.maxHorizon
            (polyTraceOf (rspec.family.world i) (candidate.seeded.agent s)
              (rspec.family.start i))) := by
  let Within : PolyAgent draftPolyInterface → Prop :=
    fun agent => PolyCodecWithin agent 2 2 2 2
  have hConstWithin : Within draftConstPolyAgent :=
    ⟨Unit, unitExactCodec, Nat.zero_le 2, Nat.le_succ 1, Nat.le_succ 1, Nat.zero_le 2, le_rfl⟩
  have hLearnerWithin : Within draftLearner :=
    ⟨Unit, boolPairExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  let publicSolvers : PolyPublicSolverClass draftPolyInterface Within :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => draftConstPolyAgent
      within := fun _ _ => hConstWithin }
  let constituents : PolyUncomposedConstituents draftPolyInterface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring : PolySoundNaiveWiring draftPolyInterface Within constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => draftConstPolyAgent
      within := fun _ _ => hConstWithin }
  let rspec : TrackBExpectedRegretSpec Bool draftPolyInterface :=
    { scope := .monolithicTrackB
      family := polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept
      spec := draftDelayedRegretSpec
      maxHorizon := 6
      maxBytes := 2
      maxEncodeWork := 2
      maxDecodeWork := 2
      maxMemoryBytes := 2
      maxWorkPerStep := 1
      cutoff := 2
      freezeWindow := 1
      beforeHorizon := show 2 < 6 from by decide
      horizonActive := le_rfl
      requirePerceiving := false
      publicSolvers := publicSolvers
      constituents := constituents
      naiveWiring := naiveWiring }
  have hConstFree : PolyExperienceFree draftConstPolyAgent := ⟨id, fun _ _ => rfl⟩
  have hConstDetFail : PolyDeterministicFails
      (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept) draftConstPolyAgent :=
    polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept
      draftConstPolyAgent (w := 0) (Nat.zero_le 1)
      (hConstFree.freezesWithWindowOnClass
        (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
  obtain ⟨secret, hSecretFail⟩ := hConstDetFail
  exact ⟨rspec, draftStochasticCandidate,
    { frame2 :=
        { beforeHorizon := rspec.beforeHorizon
          horizonActive := rspec.horizonActive
          candidateMeets := draftStochastic_joint_expectedRegret.toMeets
          candidateWithin := fun b => by
            cases b
            · exact hLearnerWithin
            · exact hConstWithin
          beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
            draftDelayedRegret_notMeets_of_detFail _ rivalDist rival fun seed hs =>
              delayedTwoPhase_activeRival_detFail (hMix seed hs)
                (fun _ _ => ⟨secret, hSecretFail⟩)
                (fun h => Frame2Scope.noConfusion h) (fun h => Frame2Scope.noConfusion h)
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := draftStochastic_joint_expectedRegret
      codecWithin := fun b => by
        cases b
        · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
        · exact ⟨Nat.zero_le 2, Nat.le_succ 1, Nat.le_succ 1, Nat.zero_le 2, le_rfl⟩
      stepWorkWithin := fun _ => le_rfl },
    ⟨secret, draftStochastic_pos_expectedRegret secret hSecretFail⟩⟩

theorem inhabited_highProb_draft :
    ∃ (hspec : TrackBHighProbSpec Bool draftPolyInterface)
      (candidate : TrackBCandidate Bool draftPolyInterface),
      TrackBHighProbStatement hspec candidate ∧
      ∃ i : hspec.family.Index,
        0 < hspec.spec.dist.failProb (fun s =>
          ¬ hspec.spec.Goal i
            (polyTraceOf (hspec.family.world i) (candidate.seeded.agent s)
              (hspec.family.start i))) := by
  let Within : PolyAgent draftPolyInterface → Prop :=
    fun agent => PolyCodecWithin agent 2 2 2 2
  have hConstWithin : Within draftConstPolyAgent :=
    ⟨Unit, unitExactCodec, Nat.zero_le 2, Nat.le_succ 1, Nat.le_succ 1, Nat.zero_le 2, le_rfl⟩
  have hLearnerWithin : Within draftLearner :=
    ⟨Unit, boolPairExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  let publicSolvers : PolyPublicSolverClass draftPolyInterface Within :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => draftConstPolyAgent
      within := fun _ _ => hConstWithin }
  let constituents : PolyUncomposedConstituents draftPolyInterface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring : PolySoundNaiveWiring draftPolyInterface Within constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => draftConstPolyAgent
      within := fun _ _ => hConstWithin }
  let d := skewedBoolDist ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2
  let task := polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept
  let hpSpec := PolyHighProbSpec.ofPolyTask task d ((1 : ℚ) / 4)
    quarter_bounds.1 quarter_bounds.2.2
  let hspec : TrackBHighProbSpec Bool draftPolyInterface :=
    { scope := .monolithicTrackB
      family := polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept
      spec := hpSpec
      maxBytes := 2
      maxEncodeWork := 2
      maxDecodeWork := 2
      maxMemoryBytes := 2
      maxWorkPerStep := 1
      cutoff := 2
      freezeWindow := 1
      beforeHorizon := show 2 < 6 from by decide
      requirePerceiving := false
      publicSolvers := publicSolvers
      constituents := constituents
      naiveWiring := naiveWiring }
  have hJoint : PolyJointRelabelHighProbInvariant hspec.spec draftStochasticCandidate.seeded := by
    intro π σ secret
    change d.failProb (fun b =>
      ¬ (PolyKernel.stateAt
          (permutePolyWorld π (relabelPolyWorld σ
            (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
          (draftStochasticCandidate.seeded.agent b) (0, false) 6).2 = true) ≤ (1 : ℚ) / 4
    have hWin := draftLearner_delayed_joint_solves π σ secret
    by_cases hConst : (PolyKernel.stateAt
        (permutePolyWorld π (relabelPolyWorld σ
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
        draftConstPolyAgent (0, false) 6).2 = true
    · rw [skewedBoolDist_failProb_none ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2 _
        (not_not.mpr hWin) (not_not.mpr hConst)]
      exact le_of_lt quarter_bounds.1
    · rw [skewedBoolDist_failProb_trueOnly ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2 _
        (not_not.mpr hWin) hConst]
  have hNotMeetsOfDetFail : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededPolyAgent RivalSeed draftPolyInterface),
      (∀ seed ∈ rivalDist.support, PolyDeterministicFails task (rival.agent seed)) →
      ¬ PolyMeetsHighProb (hpSpec.withDist rivalDist) rival := by
    intro RivalSeed rivalDist rival hFail hMet
    have hF : rivalDist.failProb (fun s =>
        ¬ task.Goal false
            (polyTraceOf (task.family.world false) (rival.agent s) (task.family.start false))) ≤
        (1 : ℚ) / 4 := hMet false
    have hT : rivalDist.failProb (fun s =>
        ¬ task.Goal true
            (polyTraceOf (task.family.world true) (rival.agent s) (task.family.start true))) ≤
        (1 : ℚ) / 4 := hMet true
    have hOneLe : (1 : ℚ) ≤ (1 : ℚ) / 4 + (1 : ℚ) / 4 := by
      calc (1 : ℚ) = rivalDist.failProb (fun _ => True) := rivalDist.failProb_univ.symm
        _ ≤ rivalDist.failProb (fun s =>
              ¬ task.Goal false
                  (polyTraceOf (task.family.world false) (rival.agent s)
                    (task.family.start false)) ∨
              ¬ task.Goal true
                  (polyTraceOf (task.family.world true) (rival.agent s)
                    (task.family.start true))) := by
            refine rivalDist.failProb_mono fun s hs _ => ?_
            obtain ⟨idx, hIdxFail⟩ := hFail s hs
            cases idx
            · exact Or.inl hIdxFail
            · exact Or.inr hIdxFail
        _ ≤ rivalDist.failProb (fun s =>
              ¬ task.Goal false
                  (polyTraceOf (task.family.world false) (rival.agent s)
                    (task.family.start false))) +
            rivalDist.failProb (fun s =>
              ¬ task.Goal true
                  (polyTraceOf (task.family.world true) (rival.agent s)
                    (task.family.start true))) :=
            rivalDist.failProb_union_le _ _
        _ ≤ (1 : ℚ) / 4 + (1 : ℚ) / 4 := add_le_add hF hT
    rw [quarter_add_quarter] at hOneLe
    exact not_lt_of_ge hOneLe half_bounds.2
  have hConstFree : PolyExperienceFree draftConstPolyAgent := ⟨id, fun _ _ => rfl⟩
  have hConstDetFail : PolyDeterministicFails task draftConstPolyAgent :=
    polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept
      draftConstPolyAgent (w := 0) (Nat.zero_le 1)
      (hConstFree.freezesWithWindowOnClass
        (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
  refine ⟨hspec, draftStochasticCandidate,
    { frame2 :=
        { beforeHorizon := hspec.beforeHorizon
          candidateMeets := hJoint.toMeets
          candidateWithin := fun b => by
            cases b
            · exact hLearnerWithin
            · exact hConstWithin
          beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
            hNotMeetsOfDetFail _ rivalDist rival fun seed hs =>
              delayedTwoPhase_activeRival_detFail (hMix seed hs)
                (fun _ _ => hConstDetFail)
                (fun h => Frame2Scope.noConfusion h) (fun h => Frame2Scope.noConfusion h)
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun b => by
        cases b
        · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
        · exact ⟨Nat.zero_le 2, Nat.le_succ 1, Nat.le_succ 1, Nat.zero_le 2, le_rfl⟩
      stepWorkWithin := fun _ => le_rfl },
    ?_⟩
  obtain ⟨secret, hSecretFail⟩ := hConstDetFail
  refine ⟨secret, ?_⟩
  change 0 < d.failProb (fun b =>
    ¬ (PolyKernel.stateAt (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
        (draftStochasticCandidate.seeded.agent b) (0, false) 6).2 = true)
  rw [skewedBoolDist_failProb_trueOnly ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2 _
    (not_not.mpr (draftLearner_delayed_unpermuted_solves secret)) hSecretFail]
  exact quarter_bounds.1

end AcornVerif.Targets.TrackBRung
