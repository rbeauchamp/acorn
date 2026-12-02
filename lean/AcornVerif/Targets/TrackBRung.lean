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
  cutoffPos : 0 < cutoff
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
    holds.frame2.beatsInternalFrozen rival fits hw (frozen.mono_time ht)
  exact hFail (solves index)

theorem TrackBRungStatement.impossible_of_bounded_freezeAt_solver {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (rival : PolyAgent iface)
    (fits : PolyCodecWithin rival spec.maxBytes spec.maxEncodeWork spec.maxDecodeWork
      spec.maxMemoryBytes)
    (solves : PolyMeetsSingle spec.task (polyFreezeAt spec.cutoff rival)) :
    ¬ TrackBRungStatement spec candidate := by
  intro holds
  obtain ⟨index, hFail⟩ := holds.frame2.beatsFreezeAt rival fits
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

theorem TrackBRungStatement.refuses_uncoupledRouter {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (hScope : spec.scope = .compositional)
    (seed : Seed)
    (hRouter : IsPolyConstituentUncoupledRouter spec.constituents (candidate.seeded.agent seed)) :
    False :=
  holds.frame2.refuses_uncoupledRouter hScope seed hRouter

theorem TrackBRungStatement.refuses_parallelProduct {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (hScope : spec.scope = .compositional)
    (seed : Seed)
    (hProd : IsPolyConstituentParallelProduct spec.constituents (candidate.seeded.agent seed)) :
    False :=
  holds.frame2.refuses_parallelProduct hScope seed hProd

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
      cutoffPos := by decide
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
        { cutoffPos := spec.cutoffPos
          beforeHorizon := spec.beforeHorizon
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
          beatsStopsLearning := fun rival _ t ht w hw postPolicy postPolicyLegal =>
            polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept
              (polyFreezeWindowAt t w rival postPolicy postPolicyLegal) hw
              ((polyFreezeWindowAt_freezesWithWindowOnClass
                (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) t w rival
                postPolicy postPolicyLegal).mono_time ht)
          beatsPublicSolver := fun _ _ =>
            polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept
              draftConstPolyAgent (w := 0) (by decide)
              (hConstFree.freezesWithWindowOnClass
                (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          constituentsFail := fun h => Frame2Scope.noConfusion h
          naiveWiringFails := fun h => Frame2Scope.noConfusion h
          beatsUncoupledRouter := fun h => Frame2Scope.noConfusion h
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

private theorem polyPairToggleWiring_driven {iface : PolyInterface} (a0 a1 : PolyAgent iface)
    (ps : ℕ → PolyPercept iface) : ∀ t : ℕ,
    PolyKernel.driven (polyPairToggleWiring a0 a1) ps t =
      (decide (t % 2 = 1), PolyKernel.driven a0 ps t, PolyKernel.driven a1 ps t)
  | 0 => rfl
  | t + 1 => by
    have ih := polyPairToggleWiring_driven a0 a1 ps t
    change
      ((polyPairToggleWiring a0 a1).act (PolyKernel.driven (polyPairToggleWiring a0 a1) ps t)
        (ps t)).2 = _
    rw [ih]
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    change (!decide (t % 2 = 1)) = decide ((t + 1) % 2 = 1)
    by_cases h : t % 2 = 1
    · have h' : (t + 1) % 2 ≠ 1 := by omega
      simp [h, h']
    · have h' : (t + 1) % 2 = 1 := by omega
      simp [h, h']

private theorem polyPairToggleWiring_response_congr {iface : PolyInterface}
    {a0 a1 b0 b1 : PolyAgent iface}
    (h0 : PolyAgentsResponseEquiv a0 b0) (h1 : PolyAgentsResponseEquiv a1 b1) :
    PolyAgentsResponseEquiv (polyPairToggleWiring a0 a1) (polyPairToggleWiring b0 b1) := by
  intro ps t
  change
    ((polyPairToggleWiring a0 a1).act (PolyKernel.driven (polyPairToggleWiring a0 a1) ps t)
      (ps t)).1 =
    ((polyPairToggleWiring b0 b1).act (PolyKernel.driven (polyPairToggleWiring b0 b1) ps t)
      (ps t)).1
  rw [polyPairToggleWiring_driven a0 a1 ps t, polyPairToggleWiring_driven b0 b1 ps t]
  dsimp only [polyPairToggleWiring]
  cases decide (t % 2 = 1)
  · exact h0 ps t
  · exact h1 ps t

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
  cutoffPos := by decide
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

private def perceivingConstAgent1 : PolyAgent perceivingPolyInterface where
  Memory := Unit
  initial := ()
  act _ percept := (chooseLegal percept.available ⟨1, by decide⟩, ())
  legal _ percept := chooseLegal_allowed percept.available _

private theorem delayedPerceiving_statement :
    TrackBRungStatement delayedPerceivingSpec delayedPerceivingCandidate := by
  let learner := polyCueMatchLearner perceivingTwo
  have hLearnerWithin : delayedPerceivingSpec.Within learner :=
    ⟨Unit, cueMatchMemExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hAlt1Within : delayedPerceivingSpec.Within perceivingConstAgent1 :=
    ⟨Unit, unitExactCodec, by decide, by decide, by decide, by decide, le_rfl⟩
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
        { cutoffPos := delayedPerceivingSpec.cutoffPos
          beforeHorizon := delayedPerceivingSpec.beforeHorizon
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
          beatsStopsLearning := fun rival _ t ht w hw postPolicy postPolicyLegal =>
            polyDelayedCueMatchTask_freezesWindow_fails
              (polyFreezeWindowAt t w rival postPolicy postPolicyLegal) hw
              ((polyFreezeWindowAt_freezesWithWindowOnClass polyDelayedCueMatchClass t w rival
                postPolicy postPolicyLegal).mono_time ht)
          beatsPublicSolver := fun _ _ =>
            ⟨(true, true), perceivingConstituents_delayed_fail_trueTrue false⟩
          constituentsDistinct := fun _ =>
            ⟨false, true, Bool.noConfusion, (true, true), 0, Nat.zero_le 4,
              Or.inr perceivingConstituents_delayed_action0_ne⟩
          naiveWiringCovers := fun _ => by
            refine ⟨(), trivial,
              fun f g hEq => polyPairToggleWiring_response_congr (hEq false (List.Mem.head _))
                (hEq true (List.Mem.tail _ (List.Mem.head _))),
              false, List.Mem.head _, true,
              List.Mem.tail _ (List.Mem.head _), Bool.noConfusion,
              ⟨(true, true), 0, Nat.zero_le 4, Or.inr perceivingConstituents_delayed_action0_ne⟩,
              ?_, ?_⟩
            · refine ⟨perceivingConstAgent1, hAlt1Within, (true, true), 0, Nat.zero_le 4, Or.inr ?_⟩
              intro hEq
              have hSubF :
                  polySubstConstituent (constituents := perceivingConstituents) [false, true]
                    false perceivingConstAgent1 false (List.Mem.head _) = perceivingConstAgent1 :=
                polySubstConstituent_self (constituents := perceivingConstituents) [false, true]
                  false perceivingConstAgent1 (List.Mem.head _)
              have hSubT :
                  polySubstConstituent (constituents := perceivingConstituents) [false, true]
                    false perceivingConstAgent1 true (List.Mem.tail _ (List.Mem.head _)) =
                      perceivingConstituents.agent true :=
                polySubstConstituent_ne (constituents := perceivingConstituents) [false, true]
                  Bool.noConfusion perceivingConstAgent1 (List.Mem.tail _ (List.Mem.head _))
              change PolyKernel.actionAt (polyDelayedCueMatchClass.world (true, true))
                  (polyPairToggleWiring (perceivingConstituents.agent false)
                    (perceivingConstituents.agent true)) (0, false) 0 =
                PolyKernel.actionAt (polyDelayedCueMatchClass.world (true, true))
                  (polyPairToggleWiring
                    (polySubstConstituent (constituents := perceivingConstituents) [false, true]
                      false perceivingConstAgent1 false (List.Mem.head _))
                    (polySubstConstituent (constituents := perceivingConstituents) [false, true]
                      false perceivingConstAgent1 true (List.Mem.tail _ (List.Mem.head _))))
                  (0, false) 0 at hEq
              rw [hSubF, hSubT] at hEq
              have hVal := congrArg Fin.val hEq
              simp [polyPairToggleWiring, perceivingConstituents, perceivingConstAgent0,
                perceivingConstAgent1, polyDelayedCueMatchClass, polyDelayedCueMatchWorld,
                mkTokenPercept, PolyKernel.actionAt, PolyKernel.memoryAt, PolyKernel.perceptAt,
                PolyKernel.stateAt, PolyKernel.loop, chooseLegal_all] at hVal
            · refine ⟨perceivingConstAgent1, hAlt1Within, (true, true), 1, by decide, Or.inr ?_⟩
              intro hEq
              have hSubF :
                  polySubstConstituent (constituents := perceivingConstituents) [false, true]
                    true perceivingConstAgent1 false (List.Mem.head _) =
                      perceivingConstituents.agent false :=
                polySubstConstituent_ne (constituents := perceivingConstituents) [false, true]
                  Bool.noConfusion perceivingConstAgent1 (List.Mem.head _)
              have hSubT :
                  polySubstConstituent (constituents := perceivingConstituents) [false, true]
                    true perceivingConstAgent1 true (List.Mem.tail _ (List.Mem.head _)) =
                      perceivingConstAgent1 :=
                polySubstConstituent_self (constituents := perceivingConstituents) [false, true]
                  true perceivingConstAgent1 (List.Mem.tail _ (List.Mem.head _))
              change PolyKernel.actionAt (polyDelayedCueMatchClass.world (true, true))
                  (polyPairToggleWiring (perceivingConstituents.agent false)
                    (perceivingConstituents.agent true)) (0, false) 1 =
                PolyKernel.actionAt (polyDelayedCueMatchClass.world (true, true))
                  (polyPairToggleWiring
                    (polySubstConstituent (constituents := perceivingConstituents) [false, true]
                      true perceivingConstAgent1 false (List.Mem.head _))
                    (polySubstConstituent (constituents := perceivingConstituents) [false, true]
                      true perceivingConstAgent1 true (List.Mem.tail _ (List.Mem.head _))))
                  (0, false) 1 at hEq
              rw [hSubF, hSubT] at hEq
              have hVal := congrArg Fin.val hEq
              simp [polyPairToggleWiring, perceivingConstituents, perceivingConstAgent0,
                perceivingConstAgent1, perceivingOneShotFlipAgent, polyDelayedCueMatchClass,
                polyDelayedCueMatchWorld, mkTokenPercept, PolyKernel.actionAt, PolyKernel.memoryAt,
                PolyKernel.perceptAt, PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact,
                chooseLegal_all] at hVal
          constituentsFail := fun _ c =>
            ⟨(true, true), perceivingConstituents_delayed_fail_trueTrue c⟩
          naiveWiringFails := fun _ _ _ =>
            polyDelayedCueMatchTask_freezesWindow_fails _ (w := 0) (by decide)
              ((polyPairToggleWiring_experienceFree (perceivingConstituents_experienceFree false)
                (perceivingConstituents_experienceFree true)).freezesWithWindowOnClass
                polyDelayedCueMatchClass 1 0)
          beatsUncoupledRouter := fun _ rival hRouter =>
            polyDelayedCueMatchTask_freezesWindow_fails rival (w := 0) (by decide)
              ((hRouter.experienceFree
                perceivingConstituents_experienceFree).freezesWithWindowOnClass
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
  cutoffPos : 0 < cutoff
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
        PolyFreezesWithWindowOnClass rspec.family (candidate.seeded.agent seed) t w) : False := by
  let := Classical.propDecidable
  let wrapped : SeededPolyAgent Seed iface :=
    ⟨fun seed =>
      if hs : seed ∈ rspec.spec.dist.support then
        let w := Classical.choose (Classical.choose_spec (hFroz seed hs)).2
        polyFreezeWindowAt rspec.cutoff w (candidate.seeded.agent seed)
          (polyFreezeWindowPostPolicy (candidate.seeded.agent seed) w)
          (polyFreezeWindowPostPolicy_legal (candidate.seeded.agent seed) w)
      else candidate.seeded.agent seed⟩
  refine holds.frame2.beatsExternallyFrozen Seed rspec.spec.dist wrapped (fun seed hs => ?_) ?_
  · have hw := (Classical.choose_spec (Classical.choose_spec (hFroz seed hs)).2).1
    refine ⟨candidate.seeded.agent seed, holds.frame2.candidateWithin seed,
      rspec.cutoff, le_rfl,
      Classical.choose (Classical.choose_spec (hFroz seed hs)).2, hw,
      polyFreezeWindowPostPolicy (candidate.seeded.agent seed) _,
      polyFreezeWindowPostPolicy_legal (candidate.seeded.agent seed) _, ?_⟩
    simp [wrapped, hs]
  · rw [polyMeetsExpectedRegret_upTo_iff]
    intro index h hMin _
    have hEq : rspec.spec.dist.expect (fun s =>
        rspec.spec.regret index h
          (polyTraceOf (rspec.family.world index) (wrapped.agent s)
            (rspec.family.start index))) =
      rspec.spec.dist.expect (fun s =>
        rspec.spec.regret index h
          (polyTraceOf (rspec.family.world index) (candidate.seeded.agent s)
            (rspec.family.start index))) := by
      refine rspec.spec.dist.expect_congr fun s hs => ?_
      have ht := (Classical.choose_spec (hFroz s hs)).1
      have hF := (Classical.choose_spec (Classical.choose_spec (hFroz s hs)).2).2
      have hTr : polyTraceOf (rspec.family.world index) (wrapped.agent s)
            (rspec.family.start index) =
          polyTraceOf (rspec.family.world index) (candidate.seeded.agent s)
            (rspec.family.start index) := by
        simp only [wrapped, hs, ↓reduceDIte]
        exact polyFreezeWindowAt_trace_eq_of_freezes (hF.mono_time ht) index
      rw [hTr]
    dsimp only [PolyExpectedRegretSpec.withDist]
    rw [hEq]
    exact holds.frame2.candidateMeets index h hMin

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

theorem TrackBExpectedRegretStatement.refuses_uncoupledRouter {Seed : Type}
    {iface : PolyInterface} {rspec : TrackBExpectedRegretSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBExpectedRegretStatement rspec candidate)
    (hScope : rspec.scope = .compositional)
    (hRouter : IsPolyUncoupledRouterMixture rspec.constituents rspec.spec.dist candidate.seeded) :
    False :=
  holds.frame2.refuses_uncoupledRouter hScope hRouter

theorem TrackBExpectedRegretStatement.refuses_parallelProduct {Seed : Type}
    {iface : PolyInterface} {rspec : TrackBExpectedRegretSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBExpectedRegretStatement rspec candidate)
    (hScope : rspec.scope = .compositional)
    (hProd : IsPolyParallelProductMixture rspec.constituents rspec.spec.dist candidate.seeded) :
    False :=
  holds.frame2.refuses_parallelProduct hScope hProd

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
  cutoffPos : 0 < cutoff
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
        PolyFreezesWithWindowOnClass hspec.family (candidate.seeded.agent seed) t w) : False := by
  let := Classical.propDecidable
  let wrapped : SeededPolyAgent Seed iface :=
    ⟨fun seed =>
      if hs : seed ∈ hspec.spec.dist.support then
        let w := Classical.choose (Classical.choose_spec (hFroz seed hs)).2
        polyFreezeWindowAt hspec.cutoff w (candidate.seeded.agent seed)
          (polyFreezeWindowPostPolicy (candidate.seeded.agent seed) w)
          (polyFreezeWindowPostPolicy_legal (candidate.seeded.agent seed) w)
      else candidate.seeded.agent seed⟩
  refine holds.frame2.beatsExternallyFrozen Seed hspec.spec.dist wrapped (fun seed hs => ?_) ?_
  · have hw := (Classical.choose_spec (Classical.choose_spec (hFroz seed hs)).2).1
    refine ⟨candidate.seeded.agent seed, holds.frame2.candidateWithin seed,
      hspec.cutoff, le_rfl,
      Classical.choose (Classical.choose_spec (hFroz seed hs)).2, hw,
      polyFreezeWindowPostPolicy (candidate.seeded.agent seed) _,
      polyFreezeWindowPostPolicy_legal (candidate.seeded.agent seed) _, ?_⟩
    simp [wrapped, hs]
  · intro index
    refine le_trans (hspec.spec.dist.failProb_mono fun s hs hNot => ?_)
      (holds.frame2.candidateMeets index)
    have ht := (Classical.choose_spec (hFroz s hs)).1
    have hF := (Classical.choose_spec (Classical.choose_spec (hFroz s hs)).2).2
    have hTr : polyTraceOf (hspec.family.world index) (wrapped.agent s)
          (hspec.family.start index) =
        polyTraceOf (hspec.family.world index) (candidate.seeded.agent s)
          (hspec.family.start index) := by
      simp only [wrapped, hs, ↓reduceDIte]
      exact polyFreezeWindowAt_trace_eq_of_freezes (hF.mono_time ht) index
    rwa [hTr] at hNot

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

theorem TrackBHighProbStatement.refuses_uncoupledRouter {Seed : Type}
    {iface : PolyInterface} {hspec : TrackBHighProbSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBHighProbStatement hspec candidate)
    (hScope : hspec.scope = .compositional)
    (hRouter : IsPolyUncoupledRouterMixture hspec.constituents hspec.spec.dist candidate.seeded) :
    False :=
  holds.frame2.refuses_uncoupledRouter hScope hRouter

theorem TrackBHighProbStatement.refuses_parallelProduct {Seed : Type}
    {iface : PolyInterface} {hspec : TrackBHighProbSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBHighProbStatement hspec candidate)
    (hScope : hspec.scope = .compositional)
    (hProd : IsPolyParallelProductMixture hspec.constituents hspec.spec.dist candidate.seeded) :
    False :=
  holds.frame2.refuses_parallelProduct hScope hProd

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
        (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept) (naiveWiring.wired p))
    (hRouter : scope = .compositional → ∀ r, IsPolyConstituentUncoupledRouter constituents r →
      PolyDeterministicFails
        (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept) r) :
    PolyDeterministicFails
      (polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept) rival := by
  rcases hRiv with hFree | hReact | ⟨hFalse, _⟩ |
      ⟨base, _, t, ht, w, hw, postPolicy, postPolicyLegal, rfl⟩ |
      ⟨p, hAdm, rfl⟩ | ⟨hScope, c, rfl⟩ | ⟨hScope, p, hAdm, rfl⟩ | ⟨hScope, hR⟩
  · exact polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept rival
      (w := 0) (by decide)
      (hFree.freezesWithWindowOnClass
        (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
  · exact polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept rival
      (w := 0) (by decide)
      (hReact.freezesWithWindowOnClass
        (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
  · exact Bool.noConfusion hFalse
  · exact polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept
      (polyFreezeWindowAt t w base postPolicy postPolicyLegal) hw
      ((polyFreezeWindowAt_freezesWithWindowOnClass
        (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) t w base
        postPolicy postPolicyLegal).mono_time ht)
  · exact hPub p hAdm
  · exact hConst hScope c
  · exact hNaive hScope p hAdm
  · exact hRouter hScope rival hR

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
      cutoffPos := show 0 < 2 from by decide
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
        { cutoffPos := rspec.cutoffPos
          beforeHorizon := rspec.beforeHorizon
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
                (fun h => Frame2Scope.noConfusion h)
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
      cutoffPos := show 0 < 2 from by decide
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
        { cutoffPos := hspec.cutoffPos
          beforeHorizon := hspec.beforeHorizon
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
                (fun h => Frame2Scope.noConfusion h)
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

theorem polyCodecWithin_zero_subsingleton {iface : PolyInterface} {agent : PolyAgent iface}
    {maxEnc maxDec maxMem : Nat}
    (hZero : PolyCodecWithin agent 0 maxEnc maxDec maxMem) :
    Subsingleton agent.Memory := by
  rcases hZero with ⟨_, codec, hBytes, _, _, _, _⟩
  have hRt : ∀ (a : agent.Memory) (suffix : List UInt8),
      codec.format.decode (codec.format.encode a ++ suffix) = some (a, suffix) := by
    intro a suffix
    have h := ExactCodec.roundtrip_exact codec a suffix
    rwa [codec.encodeMatches, codec.decodeMatches] at h
  refine ⟨fun x y => ?_⟩
  have hx0 : (codec.format.encode x).length = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_trans (codec.encodedBounded x) hBytes)
  have hy0 : (codec.format.encode y).length = 0 :=
    Nat.eq_zero_of_le_zero (Nat.le_trans (codec.encodedBounded y) hBytes)
  have hEncEq : codec.format.encode x = codec.format.encode y := by
    rw [List.eq_nil_of_length_eq_zero hx0, List.eq_nil_of_length_eq_zero hy0]
  have hRx := hRt x []
  have hRy := hRt y []
  rw [hEncEq] at hRx
  have hSome := hRx.symm.trans hRy
  exact congrArg Prod.fst (Option.some.inj hSome)

theorem polyCodecWithin_zero_experienceFree_and_reactive {iface : PolyInterface}
    {agent : PolyAgent iface} {maxEnc maxDec maxMem : Nat}
    (hZero : PolyCodecWithin agent 0 maxEnc maxDec maxMem) :
    PolyExperienceFree agent ∧ PolyReactive agent := by
  have : Subsingleton agent.Memory := polyCodecWithin_zero_subsingleton hZero
  exact ⟨⟨id, fun _ _ => Subsingleton.elim _ _⟩,
    ⟨fun p => (agent.act agent.initial p).1, fun m p => by rw [Subsingleton.elim m agent.initial]⟩⟩

private theorem polyCodecWithin_oneByte_embed_fin256 {iface : PolyInterface}
    {agent : PolyAgent iface} {maxEnc maxDec maxMem : Nat}
    (hOne : PolyCodecWithin agent 1 maxEnc maxDec maxMem) :
    Nonempty (agent.Memory ↪ Fin 256) := by
  rcases hOne with ⟨_, codec, hBytes, _, _, _, _⟩
  have hRt : ∀ (a : agent.Memory) (suffix : List UInt8),
      codec.format.decode (codec.format.encode a ++ suffix) = some (a, suffix) := by
    intro a suffix
    have h := ExactCodec.roundtrip_exact codec a suffix
    rwa [codec.encodeMatches, codec.decodeMatches] at h
  by_cases hEmpty : ∃ x : agent.Memory, codec.format.encode x = []
  · obtain ⟨x0, hx0⟩ := hEmpty
    have hSub : ∀ x y : agent.Memory, x = y := fun x y => by
      have hRx := hRt x0 (codec.format.encode x)
      have hRy := hRt x []
      rw [hx0, List.nil_append] at hRx
      rw [List.append_nil] at hRy
      have hxEq : x0 = x := congrArg Prod.fst (Option.some.inj (hRx.symm.trans hRy))
      have hRx2 := hRt x0 (codec.format.encode y)
      have hRy2 := hRt y []
      rw [hx0, List.nil_append] at hRx2
      rw [List.append_nil] at hRy2
      have hyEq : x0 = y := congrArg Prod.fst (Option.some.inj (hRx2.symm.trans hRy2))
      exact hxEq.symm.trans hyEq
    exact ⟨⟨fun _ => ⟨0, by decide⟩, fun x y _ => hSub x y⟩⟩
  · have hLen1 : ∀ x : agent.Memory, ∃ b : UInt8, codec.format.encode x = [b] := fun x => by
      have hLe : (codec.format.encode x).length ≤ 1 := Nat.le_trans (codec.encodedBounded x) hBytes
      cases hList : codec.format.encode x with
      | nil => exact False.elim (hEmpty ⟨x, hList⟩)
      | cons b rest =>
        cases rest with
        | nil => exact ⟨b, rfl⟩
        | cons _ _ =>
          rw [hList] at hLe
          simp at hLe
    let enc : agent.Memory → Fin 256 := fun x =>
      let b := Classical.choose (hLen1 x)
      ⟨b.toNat, b.toBitVec.isLt⟩
    refine ⟨⟨enc, fun x y hEq => ?_⟩⟩
    have hNatEq : (Classical.choose (hLen1 x)).toNat = (Classical.choose (hLen1 y)).toNat :=
      congrArg Fin.val hEq
    have hByteEq : Classical.choose (hLen1 x) = Classical.choose (hLen1 y) :=
      UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hNatEq)
    have hEncEq : codec.format.encode x = codec.format.encode y := by
      rw [Classical.choose_spec (hLen1 x), Classical.choose_spec (hLen1 y), hByteEq]
    have hRx := hRt x []
    have hRy := hRt y []
    rw [hEncEq] at hRx
    exact congrArg Prod.fst (Option.some.inj (hRx.symm.trans hRy))

private theorem fin_surjective_of_injective {n : ℕ} {f : Fin n → Fin n}
    (hInj : Function.Injective f) : Function.Surjective f := by
  intro y
  let g : ℕ → ℕ := fun k => if h : k < n then (f ⟨k, h⟩).val else 0
  let S : Finset ℕ := (Finset.range n).image g
  have hSub : S ⊆ Finset.range n := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    have hkLt : k < n := Finset.mem_range.mp hk
    exact Finset.mem_range.mpr (by simp only [g, hkLt, ↓reduceDIte]; exact (f ⟨k, hkLt⟩).isLt)
  have hInjOn : Set.InjOn g (Finset.range n) := by
    intro k1 hk1 k2 hk2 hEq
    have h1 : k1 < n := Finset.mem_range.mp hk1
    have h2 : k2 < n := Finset.mem_range.mp hk2
    simp only [g, h1, h2, ↓reduceDIte] at hEq
    exact congrArg Fin.val (hInj (Fin.ext hEq))
  have hCard : (Finset.range n).card ≤ S.card := by
    rw [Finset.card_image_of_injOn hInjOn]
  have hEqSet : S = Finset.range n := Finset.eq_of_subset_of_card_le hSub hCard
  have hyMem : y.val ∈ S := hEqSet.symm ▸ Finset.mem_range.mpr y.isLt
  rcases Finset.mem_image.mp hyMem with ⟨k, hk, hgk⟩
  have hkLt : k < n := Finset.mem_range.mp hk
  simp only [g, hkLt, ↓reduceDIte] at hgk
  exact ⟨⟨k, hkLt⟩, Fin.ext hgk⟩

def oneBytePiface : PolyInterface where
  maxActions := ⟨256, by decide⟩
  maxTokens := 1
  maxScalars := 0
  signalCount := 0

private def oneByteFin256Codec : ExactCodec (Fin 256) Unit where
  format := Format.fin 1 256
  exact := Format.fin_exact 1 256 (by decide)
  budget :=
    { maxBytes := 1
      encodeWorkBound := 1
      decodeWorkBound := 1
      memoryBoundBytes := 1 }
  encodedBounded x := by
    have hLen : ((Format.fin 1 256).encode x).length = 1 := by
      simp [Format.fin, Format.filterMap, Codec.format, wordCodec, encodeNat_length]
    exact le_of_eq hLen
  encodeCosted x := CostedWith.op () ((Format.fin 1 256).encode x)
  decodeCosted bytes := CostedWith.op () ((Format.fin 1 256).decode bytes)
  encodeMatches x := CostedWith.op_val () ((Format.fin 1 256).encode x)
  decodeMatches bytes := CostedWith.op_val () ((Format.fin 1 256).decode bytes)
  encodeWork κ := κ ()
  decodeWork κ := κ ()
  encodeWithin κ x := CostedWith.op_within () ((Format.fin 1 256).encode x) κ
  decodeWithin κ bytes := CostedWith.op_within () ((Format.fin 1 256).decode bytes) κ
  encodeUnitBound := le_rfl
  decodeUnitBound := le_rfl

theorem trackB_oneByte_zeroPostCutoff_refuted_by_polyFreezeAt :
    ∃ (task : PolyTask oneBytePiface) (learner : PolyAgent oneBytePiface),
      PolyCodecWithin learner 1 1 1 1 ∧
      PolyDeterministicMeets task ⟨fun _ : Unit => learner⟩ ∧
      (∀ rival, PolyExperienceFree rival → PolyDeterministicFails task rival) ∧
      (∀ rival, PolyReactive rival → PolyDeterministicFails task rival) ∧
      (∀ (rival : PolyAgent oneBytePiface) (maxEnc maxDec maxMem : Nat),
        PolyCodecWithin rival 1 maxEnc maxDec maxMem →
        PolyFreezesWithWindowOnClass task.family rival 2 0 →
        PolyDeterministicFails task rival) ∧
      PolyMeetsSingle task (polyFreezeAt 2 learner) ∧
      ∀ (spec : TrackBRungSpec Unit oneBytePiface)
        (candidate : TrackBCandidate Unit oneBytePiface),
        spec.task = task →
        spec.cutoff = 2 →
        1 ≤ spec.maxBytes →
        1 ≤ spec.maxEncodeWork →
        1 ≤ spec.maxDecodeWork →
        1 ≤ spec.maxMemoryBytes →
        ¬ TrackBRungStatement spec candidate := by
  let cuePercept : Fin 256 → PolyPercept oneBytePiface := fun i =>
    { obs := ⟨[⟨0, i.val.toUInt64⟩], le_rfl, #v[], #v[]⟩
      available := ActionMask.all oneBytePiface.maxActions
      reward := .zero
      signals := #v[] }
  let quietPercept : PolyPercept oneBytePiface :=
    { obs := ⟨[⟨1, 0⟩], le_rfl, #v[], #v[]⟩
      available := ActionMask.all oneBytePiface.maxActions
      reward := .zero
      signals := #v[] }
  let world : Fin 256 → PolyWorld oneBytePiface := fun i =>
    { State := ℕ
      step t _ := t + 1
      percept t := if t = 0 then cuePercept i else quietPercept }
  have hUInt64Val : ∀ i : Fin 256, i.val.toUInt64.toNat = i.val := fun i => by
    have hLt : i.val < UInt64.size := Nat.lt_trans i.isLt (by decide)
    exact Nat.mod_eq_of_lt hLt
  have hWorldIdxEq : ∀ {a b : Fin 256}, world a = world b → a = b := by
    intro a b hw
    have hP := congrFun (eq_of_heq (PolyWorld.mk.inj hw).2.2) 0
    have hTok := congrArg (fun p : PolyPercept oneBytePiface => p.obs.tokens) hP
    dsimp only [world, cuePercept] at hTok
    have hHead : (⟨0, a.val.toUInt64⟩ : Features.SensorWord) = ⟨0, b.val.toUInt64⟩ :=
      (List.cons.inj hTok).1
    have hVal : a.val.toUInt64 = b.val.toUInt64 := congrArg Features.SensorWord.value hHead
    have hNat : a.val = b.val := by
      rw [← hUInt64Val a, ← hUInt64Val b, hVal]
    exact Fin.ext hNat
  let task : PolyTask oneBytePiface :=
    { family := ⟨Fin 256, world, fun _ => 0⟩
      horizon := 3
      Goal i tr := (tr 2).2 = i
      withinHorizon _ tr₁ tr₂ hEq h := by rw [← hEq 2 (by decide)]; exact h
      sameWorld first second hw _ _ h := by
        have hEq := hWorldIdxEq hw
        subst hEq
        exact h }
  let learner : PolyAgent oneBytePiface :=
    { Memory := Fin 256
      initial := ⟨0, by decide⟩
      act mem p :=
        let nextMem : Fin 256 :=
          match p.obs.tokens with
          | w :: _ =>
            if w.channel == 0 then
              if h : w.value.toNat < 256 then ⟨w.value.toNat, h⟩ else mem
            else mem
          | [] => mem
        (chooseLegal p.available mem, nextMem)
      legal _ p := chooseLegal_allowed p.available _ }
  have hLearnerWithin : PolyCodecWithin learner 1 1 1 1 :=
    ⟨Unit, oneByteFin256Codec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hWorldState : ∀ (i : Fin 256) (ag : PolyAgent oneBytePiface) (t : ℕ),
      PolyKernel.stateAt (world i) ag 0 t = t := by
    intro i ag t
    induction t with
    | zero => rfl
    | succ t ih =>
      change PolyKernel.stateAt (world i) ag 0 t + 1 = t + 1
      rw [ih]
  have hLearnerStep0 : ∀ i : Fin 256,
      PolyKernel.loop (world i) learner 0 1 = (1, i) := fun i => by
    have hVal : i.val.toUInt64.toNat = i.val := hUInt64Val i
    have hLt : i.val.toUInt64.toNat < 256 := hVal.symm ▸ i.isLt
    change (1, if h : i.val.toUInt64.toNat < 256 then ⟨i.val.toUInt64.toNat, h⟩ else ⟨0, by decide⟩)
      = (1, i)
    simp only [hLt, ↓reduceDIte]
    exact Prod.ext rfl (Fin.ext hVal)
  have hLearnerStep1 : ∀ i : Fin 256,
      PolyKernel.loop (world i) learner 0 2 = (2, i) := fun i => by
    change PolyKernel.interact (world i) learner (PolyKernel.loop (world i) learner 0 1) = (2, i)
    rw [hLearnerStep0 i]
    rfl
  have hLearnerMeets : PolyMeetsSingle task learner := fun i => by
    change PolyKernel.actionAt (world i) learner 0 2 = i
    unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
    rw [hLearnerStep1 i]
    exact chooseLegal_all (iface := oneBytePiface) i
  have hFreezeMeets : PolyMeetsSingle task (polyFreezeAt 2 learner) := fun i => by
    have hEq := polyFreezeAt_trace_eq_polyFreezeWindowAt (world i) 0 2 learner
    change (polyTraceOf (world i) (polyFreezeAt 2 learner) 0 2).2 = i
    rw [hEq]
    have hLoop2 := polyFreezeWindowAt_loop_le (world i) 0 2 0 learner
      (fun mem _ _ curr => (learner.act mem curr).1)
      (fun mem _ _ curr => learner.legal mem curr) le_rfl
    change (PolyKernel.actionAt (world i)
      (polyFreezeWindowAt 2 0 learner (fun mem _ _ curr => (learner.act mem curr).1)
        (fun mem _ _ curr => learner.legal mem curr)) 0 2) = i
    unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
    rw [hLoop2]
    change (learner.act (PolyKernel.memoryAt (world i) learner 0 2)
      ((world i).percept (PolyKernel.stateAt (world i) learner 0 2))).1 = i
    exact hLearnerMeets i
  have hFrozen0Fail : ∀ rival,
      PolyFreezesWithWindowFrom rival rival.initial 0 →
      PolyDeterministicFails task rival := by
    intro rival hFroz
    apply Classical.byContradiction
    intro hNoFail
    have h0 : PolyKernel.actionAt (world ⟨0, by decide⟩) rival 0 2 = ⟨0, by decide⟩ :=
      Classical.byContradiction fun h => hNoFail ⟨⟨0, by decide⟩, h⟩
    have h1 : PolyKernel.actionAt (world ⟨1, by decide⟩) rival 0 2 = ⟨1, by decide⟩ :=
      Classical.byContradiction fun h => hNoFail ⟨⟨1, by decide⟩, h⟩
    have hRespEq :
        PolyKernel.response (rival.resume rival.initial)
          (PolyKernel.perceptAt (world ⟨0, by decide⟩) rival 0) 2 =
        PolyKernel.response (rival.resume rival.initial)
          (PolyKernel.perceptAt (world ⟨1, by decide⟩) rival 0) 2 := by
      refine (polyFreezesWithWindowFrom_iff_recentAgree.mp hFroz) _ _ 2 fun k hle hwin => ?_
      have hk2 : k = 2 := by omega
      subst hk2
      unfold PolyKernel.perceptAt
      rw [hWorldState ⟨0, by decide⟩ rival 2, hWorldState ⟨1, by decide⟩ rival 2]
      rfl
    have hActEq : PolyKernel.actionAt (world ⟨0, by decide⟩) rival 0 2 =
        PolyKernel.actionAt (world ⟨1, by decide⟩) rival 0 2 := by
      rw [PolyKernel.actionAt_response, PolyKernel.actionAt_response]
      exact hRespEq
    rw [h0, h1] at hActEq
    exact absurd (congrArg Fin.val hActEq) (by decide)
  have hOneByteInternalFail : ∀ (rival : PolyAgent oneBytePiface) (maxEnc maxDec maxMem : Nat),
      PolyCodecWithin rival 1 maxEnc maxDec maxMem →
      PolyFreezesWithWindowOnClass task.family rival 2 0 →
      PolyDeterministicFails task rival := by
    intro rival maxEnc maxDec maxMem hCod hFroz
    apply Classical.byContradiction
    intro hNoFail
    have hAll : ∀ i : Fin 256, PolyKernel.actionAt (world i) rival 0 2 = i := fun i =>
      Classical.byContradiction fun h => hNoFail ⟨i, h⟩
    have hMemInj :
        Function.Injective (fun i : Fin 256 => PolyKernel.memoryAt (world i) rival 0 2) := by
        intro i1 i2 hEq
        dsimp only at hEq
        have hActEq : PolyKernel.actionAt (world i1) rival 0 2 =
            PolyKernel.actionAt (world i2) rival 0 2 := by
          unfold PolyKernel.actionAt PolyKernel.perceptAt
          rw [hEq, hWorldState i1 rival 2, hWorldState i2 rival 2]
          rfl
        rw [hAll i1, hAll i2] at hActEq
        exact hActEq
    obtain ⟨⟨enc, hEncInj⟩⟩ := polyCodecWithin_oneByte_embed_fin256 hCod
    have hCompInj :
        Function.Injective (fun i : Fin 256 => enc (PolyKernel.memoryAt (world i) rival 0 2)) :=
      fun _ _ h => hMemInj (hEncInj h)
    obtain ⟨i0, hi0⟩ := fin_surjective_of_injective hCompInj (enc rival.initial)
    have hInitEq : PolyKernel.memoryAt (world i0) rival 0 2 = rival.initial := hEncInj hi0
    have hFrozInit : PolyFreezesWithWindowFrom rival rival.initial 0 := by
      rw [← hInitEq]
      exact hFroz i0
    obtain ⟨idx, hIdxFail⟩ := hFrozen0Fail rival hFrozInit
    exact hNoFail ⟨idx, hIdxFail⟩
  refine ⟨task, learner, hLearnerWithin, fun _ => hLearnerMeets,
    fun rival hFree =>
      hFrozen0Fail rival (hFree.freezesWithWindowOnClass task.family 0 0 ⟨0, by decide⟩),
    fun rival hReact =>
      hFrozen0Fail rival (hReact.freezesWithWindowOnClass task.family 0 0 ⟨0, by decide⟩),
    hOneByteInternalFail, hFreezeMeets, ?_⟩
  intro spec candidate hTask hCut hB hE hD hM holds
  have hFits : PolyCodecWithin learner spec.maxBytes spec.maxEncodeWork
      spec.maxDecodeWork spec.maxMemoryBytes :=
    ⟨Unit, oneByteFin256Codec, hB, hE, hD, hM, le_rfl⟩
  have hSolves : PolyMeetsSingle spec.task (polyFreezeAt spec.cutoff learner) := by
    rw [hTask, hCut]
    exact hFreezeMeets
  exact TrackBRungStatement.impossible_of_bounded_freezeAt_solver learner hFits hSolves holds

structure TrackBPacHighProbSpec (iface : PolyInterface) where
  scope : Frame2Scope
  family : PolyWorldClass iface
  horizon : ℚ → ℕ
  Goal : (δ : ℚ) → (index : family.Index) →
    (ℕ → (family.world index).State × PolyAction iface) → Prop
  withinHorizon : ∀ (δ : ℚ) (index : family.Index)
    (tr₁ tr₂ : ℕ → (family.world index).State × PolyAction iface),
    (∀ t, t ≤ horizon δ → tr₁ t = tr₂ t) → Goal δ index tr₁ → Goal δ index tr₂
  sameWorld : ∀ (δ : ℚ) (first second : family.Index)
    (hw : family.world first = family.world second),
    hw ▸ family.start first = family.start second →
    ∀ trace : ℕ → (family.world first).State × PolyAction iface,
      Goal δ first trace → Goal δ second (hw ▸ trace)
  maxFailBound : ℚ
  maxFailBoundPos : 0 < maxFailBound
  maxFailBoundLtOne : maxFailBound < 1
  Seed : ℚ → Type
  dist : ∀ δ, 0 < δ → δ ≤ maxFailBound → SeedDist (Seed δ)
  maxBytes : ℚ → Nat
  maxEncodeWork : ℚ → Nat
  maxDecodeWork : ℚ → Nat
  maxMemoryBytes : ℚ → Nat
  maxWorkPerStep : ℚ → Nat
  cutoff : ℚ → ℕ
  freezeWindow : ℚ → ℕ
  cutoffPos : ∀ δ, 0 < δ → δ ≤ maxFailBound → 0 < cutoff δ
  beforeHorizon : ∀ δ, 0 < δ → δ ≤ maxFailBound → cutoff δ < horizon δ
  requirePerceiving : Bool
  publicSolvers : (δ : ℚ) → PolyPublicSolverClass iface
    (fun agent => PolyCodecWithin agent (maxBytes δ) (maxEncodeWork δ)
      (maxDecodeWork δ) (maxMemoryBytes δ))
  constituents : PolyUncomposedConstituents iface
  naiveWiring : (δ : ℚ) → PolySoundNaiveWiring iface
    (fun agent => PolyCodecWithin agent (maxBytes δ) (maxEncodeWork δ)
      (maxDecodeWork δ) (maxMemoryBytes δ))
    constituents

abbrev TrackBPacHighProbSpec.Within {iface : PolyInterface}
    (pspec : TrackBPacHighProbSpec iface) (δ : ℚ) (agent : PolyAgent iface) : Prop :=
  PolyCodecWithin agent (pspec.maxBytes δ) (pspec.maxEncodeWork δ)
    (pspec.maxDecodeWork δ) (pspec.maxMemoryBytes δ)

def TrackBPacHighProbSpec.highProbSpec {iface : PolyInterface}
    (pspec : TrackBPacHighProbSpec iface) (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound) :
    PolyHighProbSpec (pspec.Seed δ) iface pspec.family where
  dist := pspec.dist δ hPos hLe
  horizon := pspec.horizon δ
  failBound := δ
  failBoundPos := hPos
  failBoundLtOne := lt_of_le_of_lt hLe pspec.maxFailBoundLtOne
  Goal := pspec.Goal δ
  withinHorizon := pspec.withinHorizon δ
  sameWorld := pspec.sameWorld δ

def TrackBPacHighProbSpec.atDelta {iface : PolyInterface}
    (pspec : TrackBPacHighProbSpec iface) (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound) :
    TrackBHighProbSpec (pspec.Seed δ) iface where
  scope := pspec.scope
  family := pspec.family
  spec := pspec.highProbSpec δ hPos hLe
  maxBytes := pspec.maxBytes δ
  maxEncodeWork := pspec.maxEncodeWork δ
  maxDecodeWork := pspec.maxDecodeWork δ
  maxMemoryBytes := pspec.maxMemoryBytes δ
  maxWorkPerStep := pspec.maxWorkPerStep δ
  cutoff := pspec.cutoff δ
  freezeWindow := pspec.freezeWindow δ
  cutoffPos := pspec.cutoffPos δ hPos hLe
  beforeHorizon := pspec.beforeHorizon δ hPos hLe
  requirePerceiving := pspec.requirePerceiving
  publicSolvers := pspec.publicSolvers δ
  constituents := pspec.constituents
  naiveWiring := pspec.naiveWiring δ

structure TrackBPacHighProbStatement {iface : PolyInterface}
    (pspec : TrackBPacHighProbSpec iface)
    (candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) iface) : Prop where
  frame2 : PolyPacHighProbResult pspec.scope pspec.family pspec.horizon pspec.Goal
    pspec.withinHorizon pspec.sameWorld pspec.maxFailBound pspec.Seed pspec.dist pspec.Within
    pspec.cutoff pspec.freezeWindow pspec.requirePerceiving pspec.publicSolvers
    pspec.constituents pspec.naiveWiring (fun δ => (candidate δ).seeded)
  jointRelabelInvariant : ∀ (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound),
    PolyJointRelabelHighProbInvariant (pspec.highProbSpec δ hPos hLe) (candidate δ).seeded
  codecWithin : ∀ (δ : ℚ), 0 < δ → δ ≤ pspec.maxFailBound → ∀ seed : pspec.Seed δ,
    ((candidate δ).codec seed).budget.maxBytes ≤ pspec.maxBytes δ ∧
    ((candidate δ).codec seed).budget.encodeWorkBound ≤ pspec.maxEncodeWork δ ∧
    ((candidate δ).codec seed).budget.decodeWorkBound ≤ pspec.maxDecodeWork δ ∧
    ((candidate δ).codec seed).budget.memoryBoundBytes ≤ pspec.maxMemoryBytes δ ∧
    ((candidate δ).codec seed).budget.maxBytes ≤ ((candidate δ).codec seed).budget.memoryBoundBytes
  stepWorkWithin : ∀ (δ : ℚ), 0 < δ → δ ≤ pspec.maxFailBound → ∀ seed : pspec.Seed δ,
    (candidate δ).stepWork seed (fun _ => 1) ≤ pspec.maxWorkPerStep δ

theorem TrackBPacHighProbStatement.atDelta {iface : PolyInterface}
    {pspec : TrackBPacHighProbSpec iface}
    {candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) iface}
    (holds : TrackBPacHighProbStatement pspec candidate)
    (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound) :
    TrackBHighProbStatement (pspec.atDelta δ hPos hLe) (candidate δ) where
  frame2 := holds.frame2.atDelta δ hPos hLe
  jointRelabelInvariant := holds.jointRelabelInvariant δ hPos hLe
  codecWithin := holds.codecWithin δ hPos hLe
  stepWorkWithin := holds.stepWorkWithin δ hPos hLe

theorem TrackBPacHighProbStatement.ofAtDelta {iface : PolyInterface}
    {pspec : TrackBPacHighProbSpec iface}
    {candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) iface}
    (hAll : ∀ (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound),
      TrackBHighProbStatement (pspec.atDelta δ hPos hLe) (candidate δ)) :
    TrackBPacHighProbStatement pspec candidate where
  frame2 :=
    { maxFailBoundPos := pspec.maxFailBoundPos
      maxFailBoundLtOne := pspec.maxFailBoundLtOne
      cutoffPos := pspec.cutoffPos
      atDelta := fun δ hPos hLe => (hAll δ hPos hLe).frame2 }
  jointRelabelInvariant := fun δ hPos hLe => (hAll δ hPos hLe).jointRelabelInvariant
  codecWithin := fun δ hPos hLe => (hAll δ hPos hLe).codecWithin
  stepWorkWithin := fun δ hPos hLe => (hAll δ hPos hLe).stepWorkWithin

theorem TrackBPacHighProbStatement.refuses_unionRivalMixture {iface : PolyInterface}
    {pspec : TrackBPacHighProbSpec iface}
    {candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) iface}
    (holds : TrackBPacHighProbStatement pspec candidate)
    (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound)
    (hMix : IsPolyUnionRivalMixture pspec.scope pspec.family (pspec.Within δ) (pspec.cutoff δ)
      (pspec.freezeWindow δ) pspec.requirePerceiving (pspec.publicSolvers δ) pspec.constituents
      (pspec.naiveWiring δ) (pspec.dist δ hPos hLe) (candidate δ).seeded) : False :=
  (holds.atDelta δ hPos hLe).refuses_unionRivalMixture hMix

theorem TrackBPacHighProbStatement.refuses_experienceFree {iface : PolyInterface}
    {pspec : TrackBPacHighProbSpec iface}
    {candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) iface}
    (holds : TrackBPacHighProbStatement pspec candidate)
    (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound)
    (hFree : ∀ seed ∈ (pspec.dist δ hPos hLe).support,
      PolyExperienceFree ((candidate δ).seeded.agent seed)) : False :=
  (holds.atDelta δ hPos hLe).refuses_experienceFree hFree

theorem TrackBPacHighProbStatement.refuses_reactive {iface : PolyInterface}
    {pspec : TrackBPacHighProbSpec iface}
    {candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) iface}
    (holds : TrackBPacHighProbStatement pspec candidate)
    (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound)
    (hReact : ∀ seed ∈ (pspec.dist δ hPos hLe).support,
      PolyReactive ((candidate δ).seeded.agent seed)) : False :=
  (holds.atDelta δ hPos hLe).refuses_reactive hReact

theorem TrackBPacHighProbStatement.refuses_rewardOnly {iface : PolyInterface}
    {pspec : TrackBPacHighProbSpec iface}
    {candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) iface}
    (holds : TrackBPacHighProbStatement pspec candidate)
    (hPerc : pspec.requirePerceiving = true)
    (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound)
    (hBlind : ∀ seed ∈ (pspec.dist δ hPos hLe).support,
      PolyRunsAsRewardOnly pspec.family ((candidate δ).seeded.agent seed)) : False :=
  (holds.atDelta δ hPos hLe).refuses_rewardOnly hPerc hBlind

theorem TrackBPacHighProbStatement.refuses_frozenWithWindow_le {iface : PolyInterface}
    {pspec : TrackBPacHighProbSpec iface}
    {candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) iface}
    (holds : TrackBPacHighProbStatement pspec candidate)
    (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound)
    (hFroz : ∀ seed ∈ (pspec.dist δ hPos hLe).support,
      ∃ t ≤ pspec.cutoff δ, ∃ w ≤ pspec.freezeWindow δ,
        PolyFreezesWithWindowOnClass pspec.family ((candidate δ).seeded.agent seed) t w) : False :=
  (holds.atDelta δ hPos hLe).refuses_frozenWithWindow_le hFroz

theorem TrackBPacHighProbStatement.refuses_publicSolver {iface : PolyInterface}
    {pspec : TrackBPacHighProbSpec iface}
    {candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) iface}
    (holds : TrackBPacHighProbStatement pspec candidate)
    (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound)
    (hPub : IsPolyPublicSolverMixture (pspec.publicSolvers δ) (pspec.dist δ hPos hLe)
      (candidate δ).seeded) : False :=
  (holds.atDelta δ hPos hLe).refuses_publicSolver hPub

theorem TrackBPacHighProbStatement.refuses_constituent {iface : PolyInterface}
    {pspec : TrackBPacHighProbSpec iface}
    {candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) iface}
    (holds : TrackBPacHighProbStatement pspec candidate)
    (hScope : pspec.scope = .compositional)
    (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound)
    (hConst : IsPolyConstituentMixture pspec.constituents (pspec.dist δ hPos hLe)
      (candidate δ).seeded) : False :=
  (holds.atDelta δ hPos hLe).refuses_constituent hScope hConst

theorem TrackBPacHighProbStatement.refuses_naiveWiring {iface : PolyInterface}
    {pspec : TrackBPacHighProbSpec iface}
    {candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) iface}
    (holds : TrackBPacHighProbStatement pspec candidate)
    (hScope : pspec.scope = .compositional)
    (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound)
    (hWire : IsPolyNaiveWiringMixture (pspec.naiveWiring δ) (pspec.dist δ hPos hLe)
      (candidate δ).seeded) : False :=
  (holds.atDelta δ hPos hLe).refuses_naiveWiring hScope hWire

theorem TrackBPacHighProbStatement.refuses_uncoupledRouter {iface : PolyInterface}
    {pspec : TrackBPacHighProbSpec iface}
    {candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) iface}
    (holds : TrackBPacHighProbStatement pspec candidate)
    (hScope : pspec.scope = .compositional)
    (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound)
    (hRouter : IsPolyUncoupledRouterMixture pspec.constituents (pspec.dist δ hPos hLe)
      (candidate δ).seeded) : False :=
  (holds.atDelta δ hPos hLe).refuses_uncoupledRouter hScope hRouter

theorem TrackBPacHighProbStatement.refuses_parallelProduct {iface : PolyInterface}
    {pspec : TrackBPacHighProbSpec iface}
    {candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) iface}
    (holds : TrackBPacHighProbStatement pspec candidate)
    (hScope : pspec.scope = .compositional)
    (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound)
    (hProd : IsPolyParallelProductMixture pspec.constituents (pspec.dist δ hPos hLe)
      (candidate δ).seeded) : False :=
  (holds.atDelta δ hPos hLe).refuses_parallelProduct hScope hProd

theorem TrackBPacHighProbStatement.refuses_disjointUnion {iface : PolyInterface}
    {pspec : TrackBPacHighProbSpec iface}
    {candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) iface}
    (holds : TrackBPacHighProbStatement pspec candidate)
    (hScope : pspec.scope = .compositional)
    (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound)
    (hDecomp : PolyHighProbDisjointUnionDecomposable (pspec.highProbSpec δ hPos hLe)
      pspec.constituents) : False :=
  (holds.atDelta δ hPos hLe).refuses_disjointUnion hScope hDecomp

theorem TrackBPacHighProbStatement.refuses_factorized {iface : PolyInterface}
    {pspec : TrackBPacHighProbSpec iface}
    {candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) iface}
    (holds : TrackBPacHighProbStatement pspec candidate)
    (hScope : pspec.scope = .compositional)
    (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound)
    {RivalSeed : Type} (rivalDist : SeedDist RivalSeed)
    (split : PolyHighProbParallelChannelFactorization
      ((pspec.highProbSpec δ hPos hLe).withDist rivalDist) pspec.constituents) : False :=
  (holds.atDelta δ hPos hLe).refuses_factorized hScope rivalDist split

theorem TrackBPacHighProbStatement.fixedGoal_finite_collapses_to_det {iface : PolyInterface}
    {pspec : TrackBPacHighProbSpec iface}
    {candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) iface}
    (holds : TrackBPacHighProbStatement pspec candidate)
    {M : ℕ} (enum : Fin M → pspec.family.Index) (surj : Function.Surjective enum)
    {Goal0 : (index : pspec.family.Index) →
      (ℕ → (pspec.family.world index).State × PolyAction iface) → Prop}
    (hConstGoal : ∀ δ, pspec.Goal δ = Goal0) :
    ∃ (δ : ℚ) (s : pspec.Seed δ), ∀ index : pspec.family.Index,
      Goal0 index (polyTraceOf (pspec.family.world index) ((candidate δ).seeded.agent s)
        (pspec.family.start index)) := by
  refine polyFixedHorizon_pac_finite_collapses_to_det enum surj pspec.maxFailBoundPos
    (dist := pspec.dist) (candidate := fun δ => (candidate δ).seeded)
    fun δ hPos hLe index => ?_
  have hMet := (holds.frame2.atDelta δ hPos hLe).candidateMeets index
  simpa [hConstGoal δ] using hMet

private def trackBPacTrapLen (δ : ℚ) : ℕ :=
  Nat.log 2 δ.den + 1

private theorem trackBPacTrapLen_pos (δ : ℚ) : 0 < trackBPacTrapLen δ :=
  Nat.succ_pos _

private theorem inv_two_pow_trackBPacTrapLen_le {δ : ℚ} (hPos : 0 < δ) :
    (1 : ℚ) / ((2 ^ trackBPacTrapLen δ : ℕ) : ℚ) ≤ δ := by
  have hDenLt : δ.den < 2 ^ trackBPacTrapLen δ :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) δ.den
  have hDenPosQ : (0 : ℚ) < (δ.den : ℚ) := Nat.cast_pos.mpr δ.den_pos
  have hDenLeQ : (δ.den : ℚ) ≤ ((2 ^ trackBPacTrapLen δ : ℕ) : ℚ) :=
    Nat.cast_le.mpr (Nat.le_of_lt hDenLt)
  have hPowPosQ : (0 : ℚ) < ((2 ^ trackBPacTrapLen δ : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hNumPos : (0 : ℤ) < δ.num := Rat.num_pos.mpr hPos
  have hOneLeNum : (1 : ℚ) ≤ (δ.num : ℚ) := by
    have h1 : (1 : ℤ) ≤ δ.num := by omega
    exact_mod_cast h1
  have hStep1 : (1 : ℚ) / ((2 ^ trackBPacTrapLen δ : ℕ) : ℚ) ≤ (1 : ℚ) / (δ.den : ℚ) := by
    rw [div_le_div_iff₀ hPowPosQ hDenPosQ]
    simpa using hDenLeQ
  calc (1 : ℚ) / ((2 ^ trackBPacTrapLen δ : ℕ) : ℚ)
      ≤ (1 : ℚ) / (δ.den : ℚ) := hStep1
    _ ≤ (δ.num : ℚ) / (δ.den : ℚ) := div_le_div_of_nonneg_right hOneLeNum (le_of_lt hDenPosQ)
    _ = δ := Rat.num_div_den δ

private theorem trackBTestBit_xor_iff_eq {k a b : ℕ} (ha : a < 2 ^ k) (flip : Bool) :
    (∀ j < k, (if flip then !(a.testBit j) else a.testBit j) = b.testBit j) ↔
      a = if flip then (b % 2 ^ k) ^^^ (2 ^ k - 1) else b % 2 ^ k := by
  have hModLt : b % 2 ^ k < 2 ^ k := Nat.mod_lt b (Nat.two_pow_pos k)
  have hMaskLt : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.two_pow_pos k) Nat.zero_lt_one
  have hXorLt : (b % 2 ^ k) ^^^ (2 ^ k - 1) < 2 ^ k := Nat.xor_lt_two_pow hModLt hMaskLt
  cases flip
  · simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro hBits
      refine Nat.eq_of_testBit_eq fun j => ?_
      by_cases hj : j < k
      · rw [hBits j hj, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
      · have hGe : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hj)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hGe),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hModLt hGe)]
    · intro hEq j hj
      rw [hEq, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
  · simp only [↓reduceIte]
    constructor
    · intro hBits
      refine Nat.eq_of_testBit_eq fun j => ?_
      by_cases hj : j < k
      · rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
          decide_eq_true hj, Bool.true_and, Bool.xor_true]
        have hJ := hBits j hj
        rw [← hJ]
        cases a.testBit j <;> rfl
      · have hGe : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hj)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hGe),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hXorLt hGe)]
    · intro hEq j hj
      rw [hEq, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
        decide_eq_true hj, Bool.true_and, Bool.xor_true, Bool.not_not]

private def trackBPacBitsNat (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * trackBPacBitsNat (fun j => f (j + 1)) n + if f 0 then 1 else 0

private theorem trackBPacBitsNat_testBit (f : ℕ → Bool) :
    ∀ (n j : ℕ), j < n → (trackBPacBitsNat f n).testBit j = f j
  | 0, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | n + 1, 0, _ => by
    cases h0 : f 0 <;> simp [trackBPacBitsNat, h0, Nat.testBit_zero]
  | n + 1, j + 1, hj => by
    cases h0 : f 0
    · simp only [trackBPacBitsNat, h0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        Nat.testBit_succ, Nat.mul_div_right _ (by decide : 0 < 2)]
      exact trackBPacBitsNat_testBit (fun i => f (i + 1)) n j (Nat.lt_of_succ_lt_succ hj)
    · simp only [trackBPacBitsNat, h0, ↓reduceIte, Nat.testBit_succ]
      have hDiv : (2 * trackBPacBitsNat (fun i => f (i + 1)) n + 1) / 2 =
          trackBPacBitsNat (fun i => f (i + 1)) n := by omega
      rw [hDiv]
      exact trackBPacBitsNat_testBit (fun i => f (i + 1)) n j (Nat.lt_of_succ_lt_succ hj)

private def trackBPacQuiet : PolyPercept perceivingPolyInterface :=
  mkTokenPercept perceivingHasTok perceivingTok0 .zero

private def trackBPacHit : PolyPercept perceivingPolyInterface :=
  mkTokenPercept perceivingHasTok perceivingTok1 .zero

private def trackBPacTrapWorld (idx : Option ℕ × ℕ) : PolyWorld perceivingPolyInterface where
  State := ℕ × Bool
  step s a := (s.1 + 1, s.2 && decide ((a.val == 1) = idx.2.testBit s.1))
  percept s := if idx.1 = some s.1 then trackBPacHit else trackBPacQuiet

private def trackBPacTrapClass : PolyWorldClass perceivingPolyInterface where
  Index := Option ℕ × ℕ
  world idx := trackBPacTrapWorld idx
  start _ := (0, true)

private theorem trackBPacTrapWorld_state_fst (idx : Option ℕ × ℕ)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface)
    (agent : PolyAgent perceivingPolyInterface) : ∀ t : ℕ,
    (PolyKernel.stateAt
      (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
      agent (0, true) t).1 = t
  | 0 => rfl
  | t + 1 => by
    change (PolyKernel.stateAt
      (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
      agent (0, true) t).1 + 1 = t + 1
    rw [trackBPacTrapWorld_state_fst idx π σ agent t]

private theorem trackBPacTrapWorld_percept_eq (idx : Option ℕ × ℕ)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface)
    (agent : PolyAgent perceivingPolyInterface) (t : ℕ) :
    PolyKernel.perceptAt
      (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
      agent (0, true) t =
      permutePolyPercept π (relabelPolyPercept σ
        (if idx.1 = some t then trackBPacHit else trackBPacQuiet)) := by
  change permutePolyPercept π (relabelPolyPercept σ
    (if idx.1 = some (PolyKernel.stateAt
        (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
        agent (0, true) t).1
      then trackBPacHit else trackBPacQuiet)) = _
  rw [trackBPacTrapWorld_state_fst idx π σ agent t]

private def trackBPacTrapLearner (k : ℕ) (seed : Fin (2 ^ k)) :
    PolyAgent perceivingPolyInterface where
  Memory := Fin (k + 4) × Bool × Option Features.SensorWord
  initial := (⟨0, Nat.zero_lt_succ _⟩, false, none)
  act m percept :=
    let step := m.1
    let flag := m.2.1
    let prevTok := m.2.2
    let nextStep : Fin (k + 4) :=
      if h : step.val + 1 < k + 4 then ⟨step.val + 1, h⟩ else step
    let tok := percept.obs.tokens.head?
    let nextFlag : Bool :=
      if step.val = k + 1 then tok != prevTok
      else if step.val = k + 2 then flag && (tok != prevTok)
      else flag
    let nextTok : Option Features.SensorWord :=
      if step.val = k ∨ step.val = k + 1 then tok else prevTok
    let chosen : PolyAction perceivingPolyInterface :=
      if step.val < k then
        ⟨if seed.val.testBit step.val then 1 else 0,
          by cases seed.val.testBit step.val <;> decide⟩
      else if step.val = k + 3 then
        ⟨if flag then 1 else 0, by cases flag <;> decide⟩
      else ⟨0, by decide⟩
    (chooseLegal percept.available chosen, (nextStep, nextFlag, nextTok))
  legal _ percept := chooseLegal_allowed percept.available _

private def trackBPacTrapCodec (k : ℕ) :
    ExactCodec (Fin (k + 4) × Bool × Option Features.SensorWord) Unit where
  format := (Format.fin (k + 4) (k + 4)).pair (Format.bool.pair sensorWordFormat.option)
  exact := Format.pair_exact
    (Format.fin_exact (k + 4) (k + 4)
      (Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_left (by decide : 2 ≤ 256) (k + 4)))))
    (Format.pair_exact Format.bool_exact (Format.option_exact sensorWordFormat_exact))
  budget :=
    { maxBytes := k + 22
      encodeWorkBound := 3
      decodeWorkBound := 3
      memoryBoundBytes := k + 22 }
  encodedBounded mem := by
    rcases mem with ⟨step, flag, tok⟩
    have hFinLen : ((Format.fin (k + 4) (k + 4)).encode step).length = k + 4 := by
      simp [Format.fin, Format.filterMap, Codec.format, wordCodec, encodeNat_length]
    have hBoolLen : (Format.bool.encode flag).length = 1 := by
      cases flag <;> rfl
    have hOptLen : (sensorWordFormat.option.encode tok).length ≤ 17 := by
      cases tok with
      | none => decide
      | some w => simp [Format.option, sensorWordFormat_length]
    simp only [Format.pair, List.length_append, hFinLen, hBoolLen]
    omega
  encodeCosted mem :=
    CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op ()
        (((Format.fin (k + 4) (k + 4)).pair
          (Format.bool.pair sensorWordFormat.option)).encode mem)))
  decodeCosted bytes :=
    CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op ()
        (((Format.fin (k + 4) (k + 4)).pair
          (Format.bool.pair sensorWordFormat.option)).decode bytes)))
  encodeMatches _ :=
    (CostedWith.charge_val () _).trans ((CostedWith.charge_val () _).trans (CostedWith.op_val () _))
  decodeMatches _ :=
    (CostedWith.charge_val () _).trans ((CostedWith.charge_val () _).trans (CostedWith.op_val () _))
  encodeWork κ := κ () + (κ () + κ ())
  decodeWork κ := κ () + (κ () + κ ())
  encodeWithin κ _ :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.op_within () _ κ))
  decodeWithin κ _ :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.op_within () _ κ))
  encodeUnitBound := le_rfl
  decodeUnitBound := le_rfl

private theorem trackBPacTrapLearner_act_fst (k : ℕ) (seed : Fin (2 ^ k))
    (m : (trackBPacTrapLearner k seed).Memory)
    (percept : PolyPercept perceivingPolyInterface) :
    ((trackBPacTrapLearner k seed).act m percept).1 =
      chooseLegal percept.available
        (if m.1.val < k then
          ⟨if seed.val.testBit m.1.val then 1 else 0,
            by cases seed.val.testBit m.1.val <;> decide⟩
        else if m.1.val = k + 3 then
          ⟨if m.2.1 then 1 else 0, by cases m.2.1 <;> decide⟩
        else ⟨0, by decide⟩) :=
  rfl

private theorem trackBPacTrapLearner_act_step (k : ℕ) (seed : Fin (2 ^ k))
    (m : (trackBPacTrapLearner k seed).Memory)
    (percept : PolyPercept perceivingPolyInterface) :
    ((trackBPacTrapLearner k seed).act m percept).2.1 =
      if h : m.1.val + 1 < k + 4 then ⟨m.1.val + 1, h⟩ else m.1 :=
  rfl

private theorem trackBPacTrapLearner_act_flag (k : ℕ) (seed : Fin (2 ^ k))
    (m : (trackBPacTrapLearner k seed).Memory)
    (percept : PolyPercept perceivingPolyInterface) :
    ((trackBPacTrapLearner k seed).act m percept).2.2.1 =
      if m.1.val = k + 1 then percept.obs.tokens.head? != m.2.2
      else if m.1.val = k + 2 then m.2.1 && (percept.obs.tokens.head? != m.2.2)
      else m.2.1 :=
  rfl

private theorem trackBPacTrapLearner_act_tok (k : ℕ) (seed : Fin (2 ^ k))
    (m : (trackBPacTrapLearner k seed).Memory)
    (percept : PolyPercept perceivingPolyInterface) :
    ((trackBPacTrapLearner k seed).act m percept).2.2.2 =
      if m.1.val = k ∨ m.1.val = k + 1 then percept.obs.tokens.head? else m.2.2 :=
  rfl

private theorem trackBPacTrapLearner_step (k : ℕ) (seed : Fin (2 ^ k)) (idx : Option ℕ × ℕ)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface) : ∀ (t : ℕ) (_ht : t ≤ k + 3),
    (PolyKernel.memoryAt
      (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
      (trackBPacTrapLearner k seed) (0, true) t).1 = ⟨t, by omega⟩
  | 0, _ => rfl
  | t + 1, ht => by
    let w := permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx))
    let s0 : w.State := (0, true)
    have ih : (PolyKernel.memoryAt w (trackBPacTrapLearner k seed) s0 t).1 = ⟨t, by omega⟩ :=
      trackBPacTrapLearner_step k seed idx π σ t (by omega)
    refine Eq.trans (trackBPacTrapLearner_act_step k seed
      (PolyKernel.memoryAt w (trackBPacTrapLearner k seed) s0 t)
      (PolyKernel.perceptAt w (trackBPacTrapLearner k seed) s0 t)) ?_
    rw [ih]
    have hLt : t + 1 < k + 4 := by omega
    simp [hLt]

private theorem trackBPacTrapLearner_flag_at_horizon (k : ℕ) (seed : Fin (2 ^ k))
    (idx : Option ℕ × ℕ)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface) :
    (PolyKernel.memoryAt
      (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
      (trackBPacTrapLearner k seed) (0, true) (k + 3)).2.1 =
      decide (idx.1 = some (k + 1)) := by
  let w := permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx))
  let s0 : w.State := (0, true)
  let a := trackBPacTrapLearner k seed
  let tokOf : ℕ → Option Features.SensorWord := fun t =>
    some (relabelSensorWord σ (if idx.1 = some t then perceivingTok1 else perceivingTok0))
  have hHeadAt : ∀ t, (PolyKernel.perceptAt w a s0 t).obs.tokens.head? = tokOf t := by
    intro t
    change (PolyKernel.perceptAt w a (0, true) t).obs.tokens.head? = tokOf t
    rw [trackBPacTrapWorld_percept_eq]
    by_cases hC : idx.1 = some t
    · simp [hC, tokOf, trackBPacHit, permutePolyPercept, relabelPolyPercept,
        relabelStructuredObs, relabelTokens_singleton, mkTokenPercept]
    · simp [hC, tokOf, trackBPacQuiet, permutePolyPercept, relabelPolyPercept,
        relabelStructuredObs, relabelTokens_singleton, mkTokenPercept]
  have hS0 : (PolyKernel.memoryAt w a s0 k).1 = ⟨k, by omega⟩ :=
    trackBPacTrapLearner_step k seed idx π σ k (by omega)
  have hS1 : (PolyKernel.memoryAt w a s0 (k + 1)).1 = ⟨k + 1, by omega⟩ :=
    trackBPacTrapLearner_step k seed idx π σ (k + 1) (by omega)
  have hS2 : (PolyKernel.memoryAt w a s0 (k + 2)).1 = ⟨k + 2, by omega⟩ :=
    trackBPacTrapLearner_step k seed idx π σ (k + 2) (by omega)
  have hTokK1 : (PolyKernel.memoryAt w a s0 (k + 1)).2.2 = tokOf k := by
    refine Eq.trans (trackBPacTrapLearner_act_tok k seed
      (PolyKernel.memoryAt w a s0 k) (PolyKernel.perceptAt w a s0 k)) ?_
    rw [hS0, hHeadAt k]
    simp
  have hFlagK2 : (PolyKernel.memoryAt w a s0 (k + 2)).2.1 = (tokOf (k + 1) != tokOf k) := by
    refine Eq.trans (trackBPacTrapLearner_act_flag k seed
      (PolyKernel.memoryAt w a s0 (k + 1)) (PolyKernel.perceptAt w a s0 (k + 1))) ?_
    rw [hS1, hTokK1, hHeadAt (k + 1)]
    simp
  have hTokK2 : (PolyKernel.memoryAt w a s0 (k + 2)).2.2 = tokOf (k + 1) := by
    refine Eq.trans (trackBPacTrapLearner_act_tok k seed
      (PolyKernel.memoryAt w a s0 (k + 1)) (PolyKernel.perceptAt w a s0 (k + 1))) ?_
    rw [hS1, hHeadAt (k + 1)]
    simp
  have hFlagK3 : (PolyKernel.memoryAt w a s0 (k + 3)).2.1 =
      ((tokOf (k + 1) != tokOf k) && (tokOf (k + 2) != tokOf (k + 1))) := by
    refine Eq.trans (trackBPacTrapLearner_act_flag k seed
      (PolyKernel.memoryAt w a s0 (k + 2)) (PolyKernel.perceptAt w a s0 (k + 2))) ?_
    rw [hS2, hFlagK2, hTokK2, hHeadAt (k + 2)]
    simp
  change (PolyKernel.memoryAt w a s0 (k + 3)).2.1 = decide (idx.1 = some (k + 1))
  rw [hFlagK3]
  have hRelNe : relabelSensorWord σ perceivingTok1 ≠ relabelSensorWord σ perceivingTok0 :=
    fun hEq => perceivingToks_ne (relabelSensorWord_injective σ hEq).symm
  have hNe10 : (some (relabelSensorWord σ perceivingTok1) !=
      some (relabelSensorWord σ perceivingTok0)) = true := by
    simp [bne, hRelNe]
  have hNe01 : (some (relabelSensorWord σ perceivingTok0) !=
      some (relabelSensorWord σ perceivingTok1)) = true := by
    simp [bne, Ne.symm hRelNe]
  by_cases h1 : idx.1 = some (k + 1)
  · simp [tokOf, h1, hNe10, hNe01]
  · by_cases h0 : idx.1 = some k
    · have h2 : idx.1 ≠ some (k + 2) := by
        intro hEq
        have := Option.some.inj (h0.symm.trans hEq)
        omega
      simp [tokOf, h1, h2]
    · simp [tokOf, h1, h0]

private theorem trackBPacTrapLearner_action_eq (k : ℕ) (seed : Fin (2 ^ k)) (idx : Option ℕ × ℕ)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface) :
    (∀ t < k,
      PolyKernel.actionAt
        (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
        (trackBPacTrapLearner k seed) (0, true) t =
        ⟨if seed.val.testBit t then 1 else 0, by cases seed.val.testBit t <;> decide⟩) ∧
    PolyKernel.actionAt
      (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
      (trackBPacTrapLearner k seed) (0, true) k = ⟨0, by decide⟩ ∧
    PolyKernel.actionAt
      (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
      (trackBPacTrapLearner k seed) (0, true) (k + 3) =
      ⟨if decide (idx.1 = some (k + 1)) then 1 else 0,
        by cases decide (idx.1 = some (k + 1)) <;> decide⟩ := by
  let w := permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx))
  let s0 : w.State := (0, true)
  let a := trackBPacTrapLearner k seed
  have hAvail : ∀ t, (PolyKernel.perceptAt w a s0 t).available =
      ActionMask.all perceivingPolyInterface.maxActions := by
    intro t
    change (PolyKernel.perceptAt w a (0, true) t).available = _
    rw [trackBPacTrapWorld_percept_eq]
    by_cases hC : idx.1 = some t
    · simp [hC, trackBPacHit, permutePolyPercept, relabelPolyPercept, mkTokenPercept,
        permuteActionMask_all]
    · simp [hC, trackBPacQuiet, permutePolyPercept, relabelPolyPercept, mkTokenPercept,
        permuteActionMask_all]
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · have hSt : (PolyKernel.memoryAt w a s0 t).1 = ⟨t, by omega⟩ :=
      trackBPacTrapLearner_step k seed idx π σ t (by omega)
    refine Eq.trans (trackBPacTrapLearner_act_fst k seed
      (PolyKernel.memoryAt w a s0 t) (PolyKernel.perceptAt w a s0 t)) ?_
    rw [hSt, hAvail t, chooseLegal_all]
    simp [ht]
  · have hSt : (PolyKernel.memoryAt w a s0 k).1 = ⟨k, by omega⟩ :=
      trackBPacTrapLearner_step k seed idx π σ k (by omega)
    refine Eq.trans (trackBPacTrapLearner_act_fst k seed
      (PolyKernel.memoryAt w a s0 k) (PolyKernel.perceptAt w a s0 k)) ?_
    rw [hSt, hAvail k, chooseLegal_all]
    simp
  · have hSt : (PolyKernel.memoryAt w a s0 (k + 3)).1 = ⟨k + 3, by omega⟩ :=
      trackBPacTrapLearner_step k seed idx π σ (k + 3) le_rfl
    have hFl : (PolyKernel.memoryAt w a s0 (k + 3)).2.1 = decide (idx.1 = some (k + 1)) :=
      trackBPacTrapLearner_flag_at_horizon k seed idx π σ
    refine Eq.trans (trackBPacTrapLearner_act_fst k seed
      (PolyKernel.memoryAt w a s0 (k + 3)) (PolyKernel.perceptAt w a s0 (k + 3))) ?_
    rw [hSt, hFl, hAvail (k + 3), chooseLegal_all]
    have hNotLt : ¬ k + 3 < k := by omega
    simp [hNotLt]

private theorem trackBPacTrapLearner_trapState (k : ℕ) (seed : Fin (2 ^ k)) (idx : Option ℕ × ℕ)
    (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingPolyInterface) (flip : Bool)
    (hFlip0 : (π.invFun ⟨0, by decide⟩).val = if flip then 1 else 0)
    (hFlip1 : (π.invFun ⟨1, by decide⟩).val = if flip then 0 else 1) :
    ∀ (t : ℕ) (_ht : t ≤ k),
      (PolyKernel.stateAt
        (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
        (trackBPacTrapLearner k seed) (0, true) t).2 = true ↔
      ∀ j < t, (if flip then !(seed.val.testBit j) else seed.val.testBit j) = idx.2.testBit j
  | 0, _ => by
    constructor
    · intro _ j hj
      exact False.elim (Nat.not_lt_zero j hj)
    · intro _
      rfl
  | t + 1, ht => by
    let w := permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx))
    let a := trackBPacTrapLearner k seed
    have ih := trackBPacTrapLearner_trapState k seed idx π σ flip hFlip0 hFlip1 t (by omega)
    have hFst := trackBPacTrapWorld_state_fst idx π σ a t
    have hAct := (trackBPacTrapLearner_action_eq k seed idx π σ).1 t (by omega)
    change ((PolyKernel.stateAt w a (0, true) t).2 &&
      decide (((π.invFun (PolyKernel.actionAt w a (0, true) t)).val == 1) =
        idx.2.testBit (PolyKernel.stateAt w a (0, true) t).1)) = true ↔ _
    rw [hAct, hFst, Bool.and_eq_true, ih, decide_eq_true_eq]
    have hBitVal :
        ((π.invFun ⟨if seed.val.testBit t then 1 else 0,
            by cases seed.val.testBit t <;> decide⟩).val == 1) =
          if flip then !(seed.val.testBit t) else seed.val.testBit t := by
      cases hb : seed.val.testBit t <;> cases flip <;> simp [hFlip0, hFlip1]
    rw [hBitVal]
    constructor
    · rintro ⟨hPrev, hCurr⟩ j hj
      by_cases hEq : j = t
      · rw [hEq]
        exact hCurr
      · exact hPrev j (by omega)
    · intro hAll
      exact ⟨fun j hj => hAll j (by omega), hAll t (Nat.lt_succ_self t)⟩

theorem inhabited_pacHighProb_draft :
    ∃ (pspec : TrackBPacHighProbSpec perceivingPolyInterface)
      (candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) perceivingPolyInterface),
      pspec.requirePerceiving = true ∧
      TrackBPacHighProbStatement pspec candidate ∧
      (∀ N : ℕ, ∃ δ : ℚ, 0 < δ ∧ δ ≤ pspec.maxFailBound ∧ N ≤ pspec.horizon δ) ∧
      (∀ (δ : ℚ), 0 < δ → δ ≤ pspec.maxFailBound → ∀ (det : PolyAgent perceivingPolyInterface),
        ∃ i : pspec.family.Index,
          ¬ pspec.Goal δ i
            (polyTraceOf (pspec.family.world i) det (pspec.family.start i))) := by
  let horizon : ℚ → ℕ := fun δ => trackBPacTrapLen δ + 3
  let cutoff : ℚ → ℕ := trackBPacTrapLen
  let freezeWindow : ℚ → ℕ := fun _ => 0
  let Seed : ℚ → Type := fun δ => Fin (2 ^ trackBPacTrapLen δ)
  let dist : ∀ δ, 0 < δ → δ ≤ (1 : ℚ) / 4 → SeedDist (Seed δ) :=
    fun δ _ _ => uniformFinDist (2 ^ trackBPacTrapLen δ) (Nat.two_pow_pos (trackBPacTrapLen δ))
  let Goal : (δ : ℚ) → (index : trackBPacTrapClass.Index) →
      (ℕ → (trackBPacTrapClass.world index).State × PolyAction perceivingPolyInterface) → Prop :=
    fun δ idx tr =>
      (tr (trackBPacTrapLen δ)).1.2 = false ∧
      ((tr (trackBPacTrapLen δ + 3)).2 = (tr (trackBPacTrapLen δ)).2 ↔
        idx.1 ≠ some (trackBPacTrapLen δ + 1))
  have hWorldInj : ∀ {i₁ i₂ : Option ℕ × ℕ},
      trackBPacTrapWorld i₁ = trackBPacTrapWorld i₂ → i₁ = i₂ := by
    intro ⟨c1, tr1⟩ ⟨c2, tr2⟩ hw
    have hStep := eq_of_heq (PolyWorld.mk.inj hw).2.1
    have hPercept := eq_of_heq (PolyWorld.mk.inj hw).2.2
    have hTrEq : tr1 = tr2 := by
      refine Nat.eq_of_testBit_eq fun t => ?_
      have hEv := congrArg Prod.snd (congrFun (congrFun hStep (t, true)) ⟨1, by decide⟩)
      cases hb1 : tr1.testBit t <;> cases hb2 : tr2.testBit t
      · rfl
      · exfalso
        simp [hb1, hb2] at hEv
      · exfalso
        simp [hb1, hb2] at hEv
      · rfl
    have hCEq : c1 = c2 := by
      have hTokEq : ∀ t, (if c1 = some t then perceivingTok1 else perceivingTok0) =
          (if c2 = some t then perceivingTok1 else perceivingTok0) := by
        intro t
        have hP := congrArg (fun p : PolyPercept perceivingPolyInterface => p.obs.tokens)
          (congrFun hPercept (t, true))
        by_cases h1 : c1 = some t <;> by_cases h2 : c2 = some t
        · simp [h1, h2]
        · have hList : [perceivingTok1] = [perceivingTok0] := by
            simpa [h1, h2, trackBPacHit, trackBPacQuiet, mkTokenPercept] using hP
          simpa [h1, h2] using (List.cons.inj hList).1
        · have hList : [perceivingTok0] = [perceivingTok1] := by
            simpa [h1, h2, trackBPacHit, trackBPacQuiet, mkTokenPercept] using hP
          simpa [h1, h2] using (List.cons.inj hList).1
        · simp [h1, h2]
      cases c1 with
      | none =>
        cases c2 with
        | none => rfl
        | some b =>
          have hEv : perceivingTok0 = perceivingTok1 := by simpa using hTokEq b
          exact False.elim (perceivingToks_ne hEv)
      | some a =>
        cases c2 with
        | none =>
          have hEv : perceivingTok1 = perceivingTok0 := by simpa using hTokEq a
          exact False.elim (perceivingToks_ne hEv.symm)
        | some b =>
          by_cases hab : a = b
          · rw [hab]
          · have hba : b ≠ a := Ne.symm hab
            have hEv : perceivingTok1 = perceivingTok0 := by simpa [hba] using hTokEq a
            exact False.elim (perceivingToks_ne hEv.symm)
    exact Prod.ext hCEq hTrEq
  let Within : ℚ → PolyAgent perceivingPolyInterface → Prop := fun δ a =>
    PolyCodecWithin a (trackBPacTrapLen δ + 22) 3 3 (trackBPacTrapLen δ + 22)
  have hConstWithin : ∀ δ, Within δ perceivingConstAgent0 := fun δ =>
    ⟨Unit, unitExactCodec, Nat.zero_le _, by decide, by decide, Nat.zero_le _, le_rfl⟩
  let publicSolvers : (δ : ℚ) → PolyPublicSolverClass perceivingPolyInterface (Within δ) :=
    fun δ =>
      { Params := Unit
        Admissible := fun _ => True
        nonempty := ⟨(), trivial⟩
        solver := fun _ => perceivingConstAgent0
        within := fun _ _ => hConstWithin δ }
  let constituents : PolyUncomposedConstituents perceivingPolyInterface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring :
      (δ : ℚ) → PolySoundNaiveWiring perceivingPolyInterface (Within δ) constituents := fun δ =>
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => perceivingConstAgent0
      within := fun _ _ => hConstWithin δ }
  let pspec : TrackBPacHighProbSpec perceivingPolyInterface :=
    { scope := .monolithicTrackB
      family := trackBPacTrapClass
      horizon := horizon
      Goal := Goal
      withinHorizon := fun δ _ tr₁ tr₂ hEq hG => by
        dsimp only [Goal, horizon] at hEq hG ⊢
        rw [← hEq (trackBPacTrapLen δ) (by omega), ← hEq (trackBPacTrapLen δ + 3) le_rfl]
        exact hG
      sameWorld := fun δ first second hw _ _ hG => by
        have hEq := hWorldInj hw
        subst hEq
        exact hG
      maxFailBound := (1 : ℚ) / 4
      maxFailBoundPos := quarter_bounds.1
      maxFailBoundLtOne := quarter_bounds.2.2
      Seed := Seed
      dist := dist
      maxBytes := fun δ => trackBPacTrapLen δ + 22
      maxEncodeWork := fun _ => 3
      maxDecodeWork := fun _ => 3
      maxMemoryBytes := fun δ => trackBPacTrapLen δ + 22
      maxWorkPerStep := fun _ => 1
      cutoff := cutoff
      freezeWindow := freezeWindow
      cutoffPos := fun δ _ _ => trackBPacTrapLen_pos δ
      beforeHorizon := fun δ _ _ => by change trackBPacTrapLen δ < trackBPacTrapLen δ + 3; omega
      requirePerceiving := true
      publicSolvers := publicSolvers
      constituents := constituents
      naiveWiring := naiveWiring }
  let candidate : ∀ δ, TrackBCandidate (Seed δ) perceivingPolyInterface := fun δ =>
    { seeded := ⟨fun s => trackBPacTrapLearner (trackBPacTrapLen δ) s⟩
      costSite := Unit
      codec := fun _ => trackBPacTrapCodec (trackBPacTrapLen δ)
      actCosted := fun s mem percept =>
        CostedWith.op () ((trackBPacTrapLearner (trackBPacTrapLen δ) s).act mem percept)
      actMatches := fun s mem percept =>
        CostedWith.op_val () ((trackBPacTrapLearner (trackBPacTrapLen δ) s).act mem percept)
      stepWork := fun _ κ => κ ()
      stepWithin := fun s κ mem percept =>
        CostedWith.op_within ()
          ((trackBPacTrapLearner (trackBPacTrapLen δ) s).act mem percept) κ }
  have hConstFree : PolyExperienceFree perceivingConstAgent0 := ⟨id, fun _ _ => rfl⟩
  have hJointFailIff : ∀ (δ : ℚ)
      (π : ActionPerm perceivingPolyInterface.maxActions.word.toNat)
      (σ : PolyObsRelabel perceivingPolyInterface) (idx : Option ℕ × ℕ) (flip : Bool),
      (π.invFun ⟨0, by decide⟩).val = (if flip then 1 else 0) →
      (π.invFun ⟨1, by decide⟩).val = (if flip then 0 else 1) →
      ∀ (s : Seed δ),
        ¬ Goal δ idx (fun t =>
          (PolyKernel.stateAt
              (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
              ((candidate δ).seeded.agent s) (0, true) t,
           π.invFun (PolyKernel.actionAt
              (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
              ((candidate δ).seeded.agent s) (0, true) t))) ↔
        s = ⟨if flip then (idx.2 % 2 ^ trackBPacTrapLen δ) ^^^ (2 ^ trackBPacTrapLen δ - 1)
              else idx.2 % 2 ^ trackBPacTrapLen δ,
            by
              cases flip
              · exact Nat.mod_lt _ (Nat.two_pow_pos _)
              · exact Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _))
                  (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)⟩ := by
    intro δ π σ idx flip hF0 hF1 s
    let k := trackBPacTrapLen δ
    have hActs := trackBPacTrapLearner_action_eq k s idx π σ
    have hReadIff :
        (π.invFun (PolyKernel.actionAt
            (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
            (trackBPacTrapLearner k s) (0, true) (k + 3)) =
          π.invFun (PolyKernel.actionAt
            (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
            (trackBPacTrapLearner k s) (0, true) k)) ↔
        idx.1 ≠ some (k + 1) := by
      rw [hActs.2.1, hActs.2.2]
      have hInj : ∀ x y, π.invFun x = π.invFun y ↔ x = y := fun x y =>
        ⟨fun h => by
          have h2 := congrArg π.toFun h
          rwa [π.right_inv x, π.right_inv y] at h2,
         fun h => congrArg π.invFun h⟩
      rw [hInj]
      by_cases hC : idx.1 = some (k + 1)
      · simp [hC]
      · simp [hC]
    have hTrap := trackBPacTrapLearner_trapState k s idx π σ flip hF0 hF1 k le_rfl
    have hXor := trackBTestBit_xor_iff_eq (k := k) (b := idx.2) s.isLt flip
    constructor
    · intro hFail
      have hNotF : (PolyKernel.stateAt
          (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
          (trackBPacTrapLearner k s) (0, true) k).2 ≠ false :=
        fun hF => hFail ⟨hF, hReadIff⟩
      have hTrue : (PolyKernel.stateAt
          (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
          (trackBPacTrapLearner k s) (0, true) k).2 = true := by
        cases hB : (PolyKernel.stateAt
            (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
            (trackBPacTrapLearner k s) (0, true) k).2
        · exact False.elim (hNotF hB)
        · rfl
      exact Fin.ext (hXor.mp (hTrap.mp hTrue))
    · intro hEq hMet
      have hTrue : (PolyKernel.stateAt
          (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
          (trackBPacTrapLearner k s) (0, true) k).2 = true :=
        hTrap.mpr (hXor.mpr (congrArg Fin.val hEq))
      have hFalse : (PolyKernel.stateAt
          (permutePolyWorld π (relabelPolyWorld σ (trackBPacTrapWorld idx)))
          (trackBPacTrapLearner k s) (0, true) k).2 = false := hMet.1
      rw [hTrue] at hFalse
      exact Bool.noConfusion hFalse
  have hRivalFailsPair : ∀ (δ : ℚ) (rival : PolyAgent perceivingPolyInterface),
      IsPolyActiveRival .monolithicTrackB trackBPacTrapClass (Within δ) (cutoff δ)
        (freezeWindow δ) true (publicSolvers δ) constituents (naiveWiring δ) rival →
      ¬ Goal δ (none, 0) (polyTraceOf (trackBPacTrapWorld (none, 0)) rival (0, true)) ∨
      ¬ Goal δ (some (trackBPacTrapLen δ + 1), 0)
          (polyTraceOf (trackBPacTrapWorld (some (trackBPacTrapLen δ + 1), 0)) rival (0, true)) :=
    by
      intro δ rival hRiv
      let k := trackBPacTrapLen δ
      let w0 := trackBPacTrapWorld (none, 0)
      let w1 := trackBPacTrapWorld (some (k + 1), 0)
      have hStateFst : ∀ (idx : Option ℕ × ℕ) (a : PolyAgent perceivingPolyInterface) (t : ℕ),
          (PolyKernel.stateAt (trackBPacTrapWorld idx) a (0, true) t).1 = t := by
        intro idx a t
        induction t with
        | zero => rfl
        | succ t ih =>
          change (PolyKernel.stateAt (trackBPacTrapWorld idx) a (0, true) t).1 + 1 = t + 1
          rw [ih]
      have hPerAt : ∀ (idx : Option ℕ × ℕ) (a : PolyAgent perceivingPolyInterface) (t : ℕ),
          PolyKernel.perceptAt (trackBPacTrapWorld idx) a (0, true) t =
            if idx.1 = some t then trackBPacHit else trackBPacQuiet := by
        intro idx a t
        change (if idx.1 = some (PolyKernel.stateAt (trackBPacTrapWorld idx) a (0, true) t).1
          then trackBPacHit else trackBPacQuiet) = _
        rw [hStateFst idx a t]
      have hPer0 : ∀ t, PolyKernel.perceptAt w0 rival (0, true) t = trackBPacQuiet := fun t => by
        rw [hPerAt]
        simp
      have hPer1 : ∀ t, t ≠ k + 1 → PolyKernel.perceptAt w1 rival (0, true) t = trackBPacQuiet :=
        fun t hne => by
          rw [hPerAt]
          have hNeOpt : some (k + 1) ≠ some t := fun h => hne (Option.some.inj h).symm
          simp [hNeOpt]
      have hBothActEqFails :
          PolyKernel.actionAt w0 rival (0, true) k = PolyKernel.actionAt w1 rival (0, true) k →
          PolyKernel.actionAt w0 rival (0, true) (k + 3) =
            PolyKernel.actionAt w1 rival (0, true) (k + 3) →
          ¬ Goal δ (none, 0) (polyTraceOf w0 rival (0, true)) ∨
          ¬ Goal δ (some (k + 1), 0) (polyTraceOf w1 rival (0, true)) := by
        intro hEqK hEqH
        by_cases h0 : Goal δ (none, 0) (polyTraceOf w0 rival (0, true))
        · right
          intro h1
          have hA0 : PolyKernel.actionAt w0 rival (0, true) (k + 3) =
              PolyKernel.actionAt w0 rival (0, true) k :=
            h0.2.mpr (fun h => by cases h)
          have hA1 : PolyKernel.actionAt w1 rival (0, true) (k + 3) ≠
              PolyKernel.actionAt w1 rival (0, true) k :=
            fun hEq => h1.2.mp hEq rfl
          exact hA1 (hEqH.symm.trans (hA0.trans hEqK))
        · exact Or.inl h0
      have hFreeEq : ∀ (a : PolyAgent perceivingPolyInterface), PolyExperienceFree a →
          PolyKernel.actionAt w0 a (0, true) k = PolyKernel.actionAt w1 a (0, true) k ∧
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
          have hNeK : some (k + 1) ≠ some k := fun h => by
            have := Option.some.inj h
            omega
          have hNeH : some (k + 1) ≠ some (k + 3) := fun h => by
            have := Option.some.inj h
            omega
          constructor
          · change (a.act (PolyKernel.memoryAt w0 a (0, true) k)
                (PolyKernel.perceptAt w0 a (0, true) k)).1 =
              (a.act (PolyKernel.memoryAt w1 a (0, true) k)
                (PolyKernel.perceptAt w1 a (0, true) k)).1
            rw [hMemEq k, hPerAt, hPerAt]
            simp [hNeK]
          · change (a.act (PolyKernel.memoryAt w0 a (0, true) (k + 3))
                (PolyKernel.perceptAt w0 a (0, true) (k + 3))).1 =
              (a.act (PolyKernel.memoryAt w1 a (0, true) (k + 3))
                (PolyKernel.perceptAt w1 a (0, true) (k + 3))).1
            rw [hMemEq (k + 3), hPerAt, hPerAt]
            simp [hNeH]
      have hMemEqUpToK : ∀ t, t ≤ k →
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
      have hActKEq :
          PolyKernel.actionAt w0 rival (0, true) k = PolyKernel.actionAt w1 rival (0, true) k := by
        change (rival.act (PolyKernel.memoryAt w0 rival (0, true) k)
            (PolyKernel.perceptAt w0 rival (0, true) k)).1 =
          (rival.act (PolyKernel.memoryAt w1 rival (0, true) k)
            (PolyKernel.perceptAt w1 rival (0, true) k)).1
        rw [hMemEqUpToK k le_rfl, hPer0 k, hPer1 k (by omega)]
      rcases hRiv with hFree | ⟨rule, hReact⟩ | ⟨_, shadow, hDriven, hTr⟩ | hExt |
          ⟨_, _, rfl⟩ | ⟨hScope, _⟩ | ⟨hScope, _⟩ | ⟨hScope, _⟩
      · exact hBothActEqFails (hFreeEq rival hFree).1 (hFreeEq rival hFree).2
      · refine hBothActEqFails hActKEq ?_
        change (rival.act _ (PolyKernel.perceptAt w0 rival (0, true) (k + 3))).1 =
          (rival.act _ (PolyKernel.perceptAt w1 rival (0, true) (k + 3))).1
        rw [hReact, hReact, hPer0 (k + 3), hPer1 (k + 3) (by omega)]
      · refine hBothActEqFails hActKEq ?_
        have hEqShadow :
            PolyKernel.actionAt w0 shadow (0, true) (k + 3) =
              PolyKernel.actionAt w1 shadow (0, true) (k + 3) := by
          let s00 : w0.State := (0, true)
          let s01 : w1.State := (0, true)
          change PolyKernel.actionAt w0 shadow s00 (k + 3) =
            PolyKernel.actionAt w1 shadow s01 (k + 3)
          rw [PolyKernel.actionAt_response, PolyKernel.actionAt_response]
          refine hDriven _ _ (k + 3) fun t _ => ?_
          change (PolyKernel.perceptAt w0 shadow (0, true) t).reward =
              (PolyKernel.perceptAt w1 shadow (0, true) t).reward ∧
            (PolyKernel.perceptAt w0 shadow (0, true) t).available =
              (PolyKernel.perceptAt w1 shadow (0, true) t).available ∧
            (PolyKernel.perceptAt w0 shadow (0, true) t).signals =
              (PolyKernel.perceptAt w1 shadow (0, true) t).signals
          rw [hPerAt, hPerAt]
          by_cases hC : some (k + 1) = some t <;>
            simp [hC, trackBPacHit, trackBPacQuiet, mkTokenPercept]
        have hTr0 : PolyKernel.actionAt w0 rival (0, true) (k + 3) =
            PolyKernel.actionAt w0 shadow (0, true) (k + 3) := (hTr (none, 0) (k + 3)).2
        have hTr1 : PolyKernel.actionAt w1 rival (0, true) (k + 3) =
            PolyKernel.actionAt w1 shadow (0, true) (k + 3) := (hTr (some (k + 1), 0) (k + 3)).2
        rw [hTr0, hTr1]
        exact hEqShadow
      · obtain ⟨w, hw, hFroz⟩ := hExt.freezesWithWindowOnClass trackBPacTrapClass
        have hW0 : w = 0 := Nat.eq_zero_of_le_zero hw
        subst hW0
        refine hBothActEqFails hActKEq ?_
        refine (hFroz (none, 0)).actionAt_eq_of_recent_eq (later := 3) (hMemEqUpToK k le_rfl)
          fun j hle hwin => ?_
        have hj : j = 3 := by omega
        subst hj
        change PolyKernel.perceptAt w0 rival (0, true) (k + 3) =
          PolyKernel.perceptAt w1 rival (0, true) (k + 3)
        rw [hPer0 (k + 3), hPer1 (k + 3) (by omega)]
      · exact hBothActEqFails (hFreeEq perceivingConstAgent0 hConstFree).1
          (hFreeEq perceivingConstAgent0 hConstFree).2
      · exact Frame2Scope.noConfusion hScope
      · exact Frame2Scope.noConfusion hScope
      · exact Frame2Scope.noConfusion hScope
  have hAtDelta : ∀ (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound),
      TrackBHighProbStatement (pspec.atDelta δ hPos hLe) (candidate δ) := by
    intro δ hPos hLe
    have hLtHalf : δ < (1 : ℚ) / 2 := lt_of_le_of_lt hLe quarter_bounds.2.1
    have hJoint : PolyJointRelabelHighProbInvariant (pspec.highProbSpec δ hPos hLe)
        (candidate δ).seeded := by
      intro π σ idx
      let a0 : PolyAction perceivingPolyInterface := ⟨0, by decide⟩
      let a1 : PolyAction perceivingPolyInterface := ⟨1, by decide⟩
      have hNe : π.invFun a0 ≠ π.invFun a1 := fun h => by
        have hEq := congrArg π.toFun h
        rw [π.right_inv a0, π.right_inv a1] at hEq
        have hV := congrArg Fin.val hEq
        simp [a0, a1] at hV
      have hLt0 : (π.invFun a0).val < 2 := (π.invFun a0).isLt
      have hLt1 : (π.invFun a1).val < 2 := (π.invFun a1).isLt
      have hValNe : (π.invFun a0).val ≠ (π.invFun a1).val :=
        fun h => hNe (Fin.ext h)
      have hCases :
          ((π.invFun a0).val = 0 ∧ (π.invFun a1).val = 1) ∨
          ((π.invFun a0).val = 1 ∧ (π.invFun a1).val = 0) := by omega
      dsimp only [TrackBPacHighProbSpec.highProbSpec, pspec, dist, trackBPacTrapClass]
      rcases hCases with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [uniformFinDist_failProb_eq_singleton (Nat.two_pow_pos (trackBPacTrapLen δ))
          ⟨idx.2 % 2 ^ trackBPacTrapLen δ, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ _
          (hJointFailIff δ π σ idx false h0 h1)]
        exact inv_two_pow_trackBPacTrapLen_le hPos
      · rw [uniformFinDist_failProb_eq_singleton (Nat.two_pow_pos (trackBPacTrapLen δ))
          ⟨(idx.2 % 2 ^ trackBPacTrapLen δ) ^^^ (2 ^ trackBPacTrapLen δ - 1),
            Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _))
              (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one)⟩ _
          (hJointFailIff δ π σ idx true h0 h1)]
        exact inv_two_pow_trackBPacTrapLen_le hPos
    exact
      { frame2 :=
          { cutoffPos := pspec.cutoffPos δ hPos hLe
            beforeHorizon := pspec.beforeHorizon δ hPos hLe
            candidateMeets := hJoint.toMeets
            candidateWithin := fun _ =>
              ⟨Unit, trackBPacTrapCodec (trackBPacTrapLen δ),
                le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
            beatsUnionRivalMixture := fun _ rivalDist rival hMix hMet => by
              have h0 := hMet (none, 0)
              have h1 := hMet (some (trackBPacTrapLen δ + 1), 0)
              have hOneLe : (1 : ℚ) ≤ δ + δ := by
                calc (1 : ℚ) = rivalDist.failProb (fun _ => True) := rivalDist.failProb_univ.symm
                  _ ≤ rivalDist.failProb (fun s =>
                        ¬ Goal δ (none, 0)
                            (polyTraceOf (trackBPacTrapWorld (none, 0))
                              (rival.agent s) (0, true)) ∨
                        ¬ Goal δ (some (trackBPacTrapLen δ + 1), 0)
                            (polyTraceOf (trackBPacTrapWorld (some (trackBPacTrapLen δ + 1), 0))
                              (rival.agent s) (0, true))) :=
                      rivalDist.failProb_mono fun s hs _ =>
                        hRivalFailsPair δ (rival.agent s) (hMix s hs)
                  _ ≤ rivalDist.failProb (fun s =>
                        ¬ Goal δ (none, 0)
                            (polyTraceOf (trackBPacTrapWorld (none, 0))
                              (rival.agent s) (0, true))) +
                      rivalDist.failProb (fun s =>
                        ¬ Goal δ (some (trackBPacTrapLen δ + 1), 0)
                            (polyTraceOf (trackBPacTrapWorld (some (trackBPacTrapLen δ + 1), 0))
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
            nonFactorized := fun h => Frame2Scope.noConfusion h }
        jointRelabelInvariant := hJoint
        codecWithin := fun _ => ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
        stepWorkWithin := fun _ => le_rfl }
  refine ⟨pspec, candidate, rfl,
    TrackBPacHighProbStatement.ofAtDelta hAtDelta,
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
  · let k := trackBPacTrapLen δ
    let bad : ℕ := trackBPacBitsNat
      (fun j => (PolyKernel.actionAt (trackBPacTrapWorld (none, 0)) det (0, true) j).val == 1)
      k
    refine ⟨(none, bad), ?_⟩
    have hFst : ∀ (idx : Option ℕ × ℕ) (t : ℕ),
        (PolyKernel.stateAt (trackBPacTrapWorld idx) det (0, true) t).1 = t := by
      intro idx t
      induction t with
      | zero => rfl
      | succ t ih =>
        change (PolyKernel.stateAt (trackBPacTrapWorld idx) det (0, true) t).1 + 1 = t + 1
        rw [ih]
    have hPerAt : ∀ (idx : Option ℕ × ℕ) (t : ℕ),
        PolyKernel.perceptAt (trackBPacTrapWorld idx) det (0, true) t =
          if idx.1 = some t then trackBPacHit else trackBPacQuiet := by
      intro idx t
      change (if idx.1 = some (PolyKernel.stateAt (trackBPacTrapWorld idx) det (0, true) t).1
        then trackBPacHit else trackBPacQuiet) = _
      rw [hFst idx t]
    have hMemEq : ∀ t,
        PolyKernel.memoryAt (trackBPacTrapWorld (none, bad)) det (0, true) t =
          PolyKernel.memoryAt (trackBPacTrapWorld (none, 0)) det (0, true) t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        change (det.act (PolyKernel.memoryAt (trackBPacTrapWorld (none, bad)) det (0, true) t)
            (PolyKernel.perceptAt (trackBPacTrapWorld (none, bad)) det (0, true) t)).2 =
          (det.act (PolyKernel.memoryAt (trackBPacTrapWorld (none, 0)) det (0, true) t)
            (PolyKernel.perceptAt (trackBPacTrapWorld (none, 0)) det (0, true) t)).2
        rw [ih, hPerAt, hPerAt]
    have hActEq : ∀ t,
        PolyKernel.actionAt (trackBPacTrapWorld (none, bad)) det (0, true) t =
          PolyKernel.actionAt (trackBPacTrapWorld (none, 0)) det (0, true) t := by
      intro t
      change (det.act (PolyKernel.memoryAt (trackBPacTrapWorld (none, bad)) det (0, true) t)
          (PolyKernel.perceptAt (trackBPacTrapWorld (none, bad)) det (0, true) t)).1 =
        (det.act (PolyKernel.memoryAt (trackBPacTrapWorld (none, 0)) det (0, true) t)
          (PolyKernel.perceptAt (trackBPacTrapWorld (none, 0)) det (0, true) t)).1
      rw [hMemEq t, hPerAt, hPerAt]
    have hTrapTrue : ∀ t, t ≤ k →
        (PolyKernel.stateAt (trackBPacTrapWorld (none, bad)) det (0, true) t).2 = true := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        change ((PolyKernel.stateAt (trackBPacTrapWorld (none, bad)) det (0, true) t).2 &&
          decide (((PolyKernel.actionAt (trackBPacTrapWorld (none, bad)) det (0, true) t).val == 1)
            = bad.testBit (PolyKernel.stateAt (trackBPacTrapWorld (none, bad)) det (0, true) t).1))
          = true
        rw [ih (by omega), hFst (none, bad) t, hActEq t, trackBPacBitsNat_testBit _ k t (by omega)]
        simp
    intro hMet
    have hTrue := hTrapTrue k le_rfl
    have hFalse : (PolyKernel.stateAt (trackBPacTrapWorld (none, bad)) det (0, true) k).2 =
        false := hMet.1
    rw [hTrue] at hFalse
    exact Bool.noConfusion hFalse

end AcornVerif.Targets.TrackBRung
