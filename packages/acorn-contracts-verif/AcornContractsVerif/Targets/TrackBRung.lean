module

public import AcornContracts.Composition
public import AcornContracts.Poly
public import AcornContractsVerif.Comparators
public import AcornContractsVerif.CompositionLaws
public import AcornContractsVerif.Frame2
public import AcornContractsVerif.NonInterference
public import AcornContractsVerif.PolyKernel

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

end AcornVerif.Targets.TrackBRung
