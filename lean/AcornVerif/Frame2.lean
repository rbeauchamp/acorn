module

public import Acorn.Composition
public import Acorn.Poly
public import AcornVerif.Comparators
public import AcornVerif.PolyKernel
public import Mathlib.Algebra.Order.Field.Rat

@[expose] public section

namespace AcornVerif.Frame2
open Acorn Acorn.Features Acorn.Poly AcornVerif.Kernel AcornVerif.PolyKernel AcornVerif.Comparators

inductive Frame2Scope where
  | compositional
  | hybrid
  | monolithicTrackB
  deriving DecidableEq

structure SeededAgent (Seed : Type) (iface : Interface) where
  agent : Seed → Kernel.Agent iface

structure SeededPolyAgent (Seed : Type) (piface : PolyInterface) where
  agent : Seed → PolyAgent piface

def traceOf {iface : Interface} (world : Kernel.World iface) (agent : Kernel.Agent iface)
    (start : world.State) (time : ℕ) : world.State × Kernel.Act iface :=
  (Kernel.stateAt world agent start time, Kernel.actionAt world agent start time)

def polyTraceOf {piface : PolyInterface} (world : PolyWorld piface) (agent : PolyAgent piface)
    (start : world.State) (time : ℕ) : world.State × PolyAction piface :=
  (PolyKernel.stateAt world agent start time, PolyKernel.actionAt world agent start time)

structure Task (iface : Interface) where
  family : WorldClass iface
  Goal : (index : family.Index) → (ℕ → (family.world index).State × Kernel.Act iface) → Prop
  sameWorld : ∀ (first second : family.Index)
    (hw : family.world first = family.world second),
    hw ▸ family.start first = family.start second →
    ∀ trace : ℕ → (family.world first).State × Kernel.Act iface,
      Goal first trace → Goal second (hw ▸ trace)

def MeetsSingle {iface : Interface} (task : Task iface) (agent : Kernel.Agent iface) : Prop :=
  ∀ index, task.Goal index (traceOf (task.family.world index) agent (task.family.start index))

def DeterministicMeets {Seed : Type} [Nonempty Seed] {iface : Interface}
    (task : Task iface) (candidate : SeededAgent Seed iface) : Prop :=
  ∀ seed, MeetsSingle task (candidate.agent seed)

def DeterministicFails {iface : Interface} (task : Task iface) (rival : Kernel.Agent iface) :
    Prop :=
  ∃ index, ¬ task.Goal index (traceOf (task.family.world index) rival (task.family.start index))

theorem deterministicFails_iff_not_meetsSingle {iface : Interface} (task : Task iface)
    (agent : Kernel.Agent iface) :
    DeterministicFails task agent ↔ ¬ MeetsSingle task agent := by
  constructor
  · rintro ⟨index, hFail⟩ hMeets
    exact hFail (hMeets index)
  · intro hNot
    apply Classical.byContradiction
    intro hNone
    exact hNot fun index => Classical.byContradiction fun hFail => hNone ⟨index, hFail⟩

structure ExpectationFunctional (Seed : Type) where
  expect : (Seed → ℚ) → ℚ
  const_eq : ∀ c : ℚ, expect (fun _ => c) = c
  mono : ∀ f g : Seed → ℚ, (∀ s, f s ≤ g s) → expect f ≤ expect g

structure ExpectedRegretSpec (Seed : Type) (iface : Interface) (family : WorldClass iface) where
  dist : ExpectationFunctional Seed
  regret : (index : family.Index) → (horizon : ℕ) → Kernel.Agent iface → ℚ
  minHorizon : ℕ
  bound : ℕ → ℚ

def MeetsExpectedRegret {Seed : Type} {iface : Interface} {family : WorldClass iface}
    (spec : ExpectedRegretSpec Seed iface family) (candidate : SeededAgent Seed iface) : Prop :=
  ∀ index horizon, spec.minHorizon ≤ horizon →
    spec.dist.expect (fun seed => spec.regret index horizon (candidate.agent seed)) ≤
      spec.bound horizon

def FailsExpectedRegret {Seed : Type} {iface : Interface} {family : WorldClass iface}
    (spec : ExpectedRegretSpec Seed iface family) (rival : Kernel.Agent iface) : Prop :=
  ∃ index horizon, spec.minHorizon ≤ horizon ∧
    spec.bound horizon < spec.regret index horizon rival

theorem failsExpectedRegret_not_meets_const {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : ExpectedRegretSpec Seed iface family)
    (rival : Kernel.Agent iface) (fails : FailsExpectedRegret spec rival) :
    ¬ MeetsExpectedRegret spec ⟨fun _ => rival⟩ := by
  intro meets
  obtain ⟨index, horizon, hMin, hLt⟩ := fails
  have hLe := meets index horizon hMin
  dsimp only at hLe
  rw [spec.dist.const_eq] at hLe
  exact absurd (lt_of_lt_of_le hLt hLe) (lt_irrefl _)

structure FailureMeasure (Seed : Type) where
  SmallFailure : ℚ → (Seed → Prop) → Prop
  mono : ∀ δ (A B : Seed → Prop), (∀ s, A s → B s) → SmallFailure δ B → SmallFailure δ A
  empty_small : ∀ δ, 0 < δ → SmallFailure δ (fun _ => False)
  univ_not_small : ∀ δ, δ < 1 → ¬ SmallFailure δ (fun _ => True)

structure HighProbSpec (Seed : Type) (iface : Interface) (family : WorldClass iface) where
  measure : FailureMeasure Seed
  GoalAt : ℚ → (index : family.Index) → (ℕ → (family.world index).State × Kernel.Act iface) → Prop

def MeetsHighProb {Seed : Type} {iface : Interface} {family : WorldClass iface}
    (spec : HighProbSpec Seed iface family) (candidate : SeededAgent Seed iface) : Prop :=
  ∀ δ : ℚ, 0 < δ → δ < 1 → ∀ index,
    spec.measure.SmallFailure δ fun seed =>
      ¬ spec.GoalAt δ index (traceOf (family.world index) (candidate.agent seed)
        (family.start index))

def FailsHighProb {Seed : Type} {iface : Interface} {family : WorldClass iface}
    (spec : HighProbSpec Seed iface family) (rival : Kernel.Agent iface) : Prop :=
  ∃ δ : ℚ, 0 < δ ∧ δ < 1 ∧ ∃ index,
    ¬ spec.GoalAt δ index (traceOf (family.world index) rival (family.start index))

theorem deterministic_implies_highProb {Seed : Type} [Nonempty Seed] {iface : Interface}
    (task : Task iface) (measure : FailureMeasure Seed) (candidate : SeededAgent Seed iface)
    (meets : DeterministicMeets task candidate) :
    MeetsHighProb ⟨measure, fun _ => task.Goal⟩ candidate := by
  intro δ hPos _ index
  refine measure.mono δ _ (fun _ => False) (fun seed hFail => hFail (meets seed index))
    (measure.empty_small δ hPos)

theorem failsHighProb_not_meets_const {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : HighProbSpec Seed iface family)
    (rival : Kernel.Agent iface) (fails : FailsHighProb spec rival) :
    ¬ MeetsHighProb spec ⟨fun _ => rival⟩ := by
  intro meets
  obtain ⟨δ, hPos, hLt1, index, hFail⟩ := fails
  have hSmall := meets δ hPos hLt1 index
  have hUniv : spec.measure.SmallFailure δ (fun _ => True) :=
    spec.measure.mono δ (fun _ => True) _ (fun _ _ => hFail) hSmall
  exact spec.measure.univ_not_small δ hLt1 hUniv

def DisjointUnionDecomposable {iface : Interface} (task : Task iface)
    (first second : Kernel.Agent iface) : Prop :=
  ∃ split : task.family.Index → Bool,
    (∃ i, split i = true) ∧
    (∃ i, split i = false) ∧
    (∀ i, split i = true →
      task.Goal i (traceOf (task.family.world i) first (task.family.start i))) ∧
    (∀ i, split i = false →
      task.Goal i (traceOf (task.family.world i) second (task.family.start i)))

def NonDecomposableOver {iface : Interface} (task : Task iface)
    (constituents : UncomposedConstituents iface) : Prop :=
  ∀ c₁ c₂ : constituents.ConstituentId,
    ¬ DisjointUnionDecomposable task (constituents.agent c₁) (constituents.agent c₂)

def FactorizedProductGoal {iface : Interface} (task : Task iface)
    (G₁ G₂ : (index : task.family.Index) →
      (ℕ → (task.family.world index).State × Kernel.Act iface) → Prop)
    (first second : Kernel.Agent iface) : Prop :=
  (∀ i tr, task.Goal i tr ↔ G₁ i tr ∧ G₂ i tr) ∧
    (∀ i, G₁ i (traceOf (task.family.world i) first (task.family.start i))) ∧
    (∀ i, G₂ i (traceOf (task.family.world i) second (task.family.start i)))

def NonFactorizedOver {iface : Interface} (task : Task iface)
    (constituents : UncomposedConstituents iface) : Prop :=
  ∀ (c₁ c₂ : constituents.ConstituentId) G₁ G₂,
    FactorizedProductGoal task G₁ G₂ (constituents.agent c₁) (constituents.agent c₂) →
      (∀ i, G₂ i (traceOf (task.family.world i) (constituents.agent c₁) (task.family.start i))) ∨
      (∀ i, G₁ i (traceOf (task.family.world i) (constituents.agent c₂) (task.family.start i)))

structure Result {Seed : Type} [Nonempty Seed] {iface : Interface}
    (scope : Frame2Scope) (task : Task iface) (Within : Kernel.Agent iface → Prop)
    (cutoff horizon : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PublicSolverClass iface Within)
    (constituents : UncomposedConstituents iface)
    (naiveWiring : SoundNaiveWiring iface Within)
    (candidate : SeededAgent Seed iface) : Prop where
  beforeHorizon : cutoff < horizon
  candidateMeets : DeterministicMeets task candidate
  candidateWithin : ∀ seed, Within (candidate.agent seed)
  beatsExperienceFree : ∀ rival, IsExperienceFree rival → DeterministicFails task rival
  beatsReactive : ∀ rival, IsReactive rival → DeterministicFails task rival
  beatsRewardOnly : requirePerceiving = true →
    ∀ rival, IsRewardOnly task.family rival → DeterministicFails task rival
  beatsStopsLearning : ∀ rival, Within rival → FreezesOnClass task.family rival cutoff →
    DeterministicFails task rival
  beatsPublicSolver : ∀ p, publicSolvers.Admissible p →
    DeterministicFails task (publicSolvers.solver p)
  constituentsFail : scope ≠ .monolithicTrackB →
    ∀ c, DeterministicFails task (constituents.agent c)
  naiveWiringFails : scope ≠ .monolithicTrackB →
    ∀ p, naiveWiring.Admissible p → DeterministicFails task (naiveWiring.wired p)
  nonDecomposable : scope ≠ .monolithicTrackB → NonDecomposableOver task constituents
  nonFactorized : scope ≠ .monolithicTrackB → NonFactorizedOver task constituents

theorem Result.refuses_experienceFree {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) (free : IsExperienceFree (candidate.agent seed)) : False := by
  obtain ⟨index, hFail⟩ := res.beatsExperienceFree (candidate.agent seed) free
  exact hFail (res.candidateMeets seed index)

theorem Result.refuses_reactive {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) (react : IsReactive (candidate.agent seed)) : False := by
  obtain ⟨index, hFail⟩ := res.beatsReactive (candidate.agent seed) react
  exact hFail (res.candidateMeets seed index)

theorem Result.refuses_frozen {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) (frozen : FreezesOnClass task.family (candidate.agent seed) cutoff) : False := by
  obtain ⟨index, hFail⟩ :=
    res.beatsStopsLearning (candidate.agent seed) (res.candidateWithin seed) frozen
  exact hFail (res.candidateMeets seed index)

theorem Result.refuses_publicSolver {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) (p : publicSolvers.Params) (hadm : publicSolvers.Admissible p)
    (hEq : candidate.agent seed = publicSolvers.solver p) : False := by
  obtain ⟨index, hFail⟩ := res.beatsPublicSolver p hadm
  rw [← hEq] at hFail
  exact hFail (res.candidateMeets seed index)

theorem Result.refuses_naiveWiring {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (seed : Seed) (p : naiveWiring.Params) (hadm : naiveWiring.Admissible p)
    (hEq : candidate.agent seed = naiveWiring.wired p) : False := by
  obtain ⟨index, hFail⟩ := res.naiveWiringFails hScope p hadm
  rw [← hEq] at hFail
  exact hFail (res.candidateMeets seed index)

theorem Result.refuses_factorizedProductGoal {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (c₁ c₂ : constituents.ConstituentId)
    (G₁ G₂ : (index : task.family.Index) →
      (ℕ → (task.family.world index).State × Kernel.Act iface) → Prop)
    (hFact : FactorizedProductGoal task G₁ G₂ (constituents.agent c₁) (constituents.agent c₂)) :
    False := by
  rcases res.nonFactorized hScope c₁ c₂ G₁ G₂ hFact with hC1 | hC2
  · obtain ⟨index, hFail⟩ := res.constituentsFail hScope c₁
    exact hFail ((hFact.1 index _).mpr ⟨hFact.2.1 index, hC1 index⟩)
  · obtain ⟨index, hFail⟩ := res.constituentsFail hScope c₂
    exact hFail ((hFact.1 index _).mpr ⟨hC2 index, hFact.2.2 index⟩)

structure StochasticExpectedRegretResult {Seed : Type} {iface : Interface}
    (scope : Frame2Scope) (family : WorldClass iface)
    (spec : ExpectedRegretSpec Seed iface family) (Within : Kernel.Agent iface → Prop)
    (cutoff horizon : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PublicSolverClass iface Within)
    (constituents : UncomposedConstituents iface)
    (naiveWiring : SoundNaiveWiring iface Within)
    (candidate : SeededAgent Seed iface) : Prop where
  beforeHorizon : cutoff < horizon
  candidateMeets : MeetsExpectedRegret spec candidate
  candidateWithin : ∀ seed, Within (candidate.agent seed)
  beatsExperienceFree : ∀ rival, IsExperienceFree rival → FailsExpectedRegret spec rival
  beatsReactive : ∀ rival, IsReactive rival → FailsExpectedRegret spec rival
  beatsRewardOnly : requirePerceiving = true →
    ∀ rival, IsRewardOnly family rival → FailsExpectedRegret spec rival
  beatsStopsLearning : ∀ rival, Within rival → FreezesOnClass family rival cutoff →
    FailsExpectedRegret spec rival
  beatsPublicSolver : ∀ p, publicSolvers.Admissible p →
    FailsExpectedRegret spec (publicSolvers.solver p)
  constituentsFail : scope ≠ .monolithicTrackB →
    ∀ c, FailsExpectedRegret spec (constituents.agent c)
  naiveWiringFails : scope ≠ .monolithicTrackB →
    ∀ p, naiveWiring.Admissible p → FailsExpectedRegret spec (naiveWiring.wired p)

structure StochasticHighProbResult {Seed : Type} {iface : Interface}
    (scope : Frame2Scope) (family : WorldClass iface)
    (spec : HighProbSpec Seed iface family) (Within : Kernel.Agent iface → Prop)
    (cutoff horizon : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PublicSolverClass iface Within)
    (constituents : UncomposedConstituents iface)
    (naiveWiring : SoundNaiveWiring iface Within)
    (candidate : SeededAgent Seed iface) : Prop where
  beforeHorizon : cutoff < horizon
  candidateMeets : MeetsHighProb spec candidate
  candidateWithin : ∀ seed, Within (candidate.agent seed)
  beatsExperienceFree : ∀ rival, IsExperienceFree rival → FailsHighProb spec rival
  beatsReactive : ∀ rival, IsReactive rival → FailsHighProb spec rival
  beatsRewardOnly : requirePerceiving = true →
    ∀ rival, IsRewardOnly family rival → FailsHighProb spec rival
  beatsStopsLearning : ∀ rival, Within rival → FreezesOnClass family rival cutoff →
    FailsHighProb spec rival
  beatsPublicSolver : ∀ p, publicSolvers.Admissible p →
    FailsHighProb spec (publicSolvers.solver p)
  constituentsFail : scope ≠ .monolithicTrackB →
    ∀ c, FailsHighProb spec (constituents.agent c)
  naiveWiringFails : scope ≠ .monolithicTrackB →
    ∀ p, naiveWiring.Admissible p → FailsHighProb spec (naiveWiring.wired p)

structure PolyTask (piface : PolyInterface) where
  family : PolyWorldClass piface
  Goal : (index : family.Index) → (ℕ → (family.world index).State × PolyAction piface) → Prop
  sameWorld : ∀ (first second : family.Index)
    (hw : family.world first = family.world second),
    hw ▸ family.start first = family.start second →
    ∀ trace : ℕ → (family.world first).State × PolyAction piface,
      Goal first trace → Goal second (hw ▸ trace)

def PolyMeetsSingle {piface : PolyInterface} (task : PolyTask piface)
    (agent : PolyAgent piface) : Prop :=
  ∀ index, task.Goal index (polyTraceOf (task.family.world index) agent (task.family.start index))

def PolyDeterministicMeets {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    (task : PolyTask piface) (candidate : SeededPolyAgent Seed piface) : Prop :=
  ∀ seed, PolyMeetsSingle task (candidate.agent seed)

def PolyDeterministicFails {piface : PolyInterface} (task : PolyTask piface)
    (rival : PolyAgent piface) : Prop :=
  ∃ index, ¬ task.Goal index (polyTraceOf (task.family.world index) rival (task.family.start index))

def PolyDisjointUnionDecomposable {piface : PolyInterface} (task : PolyTask piface)
    (first second : PolyAgent piface) : Prop :=
  ∃ split : task.family.Index → Bool,
    (∃ i, split i = true) ∧
    (∃ i, split i = false) ∧
    (∀ i, split i = true →
      task.Goal i (polyTraceOf (task.family.world i) first (task.family.start i))) ∧
    (∀ i, split i = false →
      task.Goal i (polyTraceOf (task.family.world i) second (task.family.start i)))

def PolyNonDecomposableOver {piface : PolyInterface} (task : PolyTask piface)
    (constituents : PolyUncomposedConstituents piface) : Prop :=
  ∀ c₁ c₂ : constituents.ConstituentId,
    ¬ PolyDisjointUnionDecomposable task (constituents.agent c₁) (constituents.agent c₂)

structure PolyResult {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    (scope : Frame2Scope) (task : PolyTask piface) (Within : PolyAgent piface → Prop)
    (cutoff horizon : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PolyPublicSolverClass piface Within)
    (constituents : PolyUncomposedConstituents piface)
    (naiveWiring : PolySoundNaiveWiring piface Within)
    (candidate : SeededPolyAgent Seed piface) : Prop where
  beforeHorizon : cutoff < horizon
  candidateMeets : PolyDeterministicMeets task candidate
  candidateWithin : ∀ seed, Within (candidate.agent seed)
  beatsExperienceFree : ∀ rival, PolyExperienceFree rival → PolyDeterministicFails task rival
  beatsReactive : ∀ rival, PolyReactive rival → PolyDeterministicFails task rival
  beatsRewardOnly : requirePerceiving = true →
    ∀ rival, PolyRunsAsRewardOnly task.family rival → PolyDeterministicFails task rival
  beatsStopsLearning : ∀ rival, Within rival → PolyFreezesOnClass task.family rival cutoff →
    PolyDeterministicFails task rival
  beatsPublicSolver : ∀ p, publicSolvers.Admissible p →
    PolyDeterministicFails task (publicSolvers.solver p)
  constituentsFail : scope ≠ .monolithicTrackB →
    ∀ c, PolyDeterministicFails task (constituents.agent c)
  naiveWiringFails : scope ≠ .monolithicTrackB →
    ∀ p, naiveWiring.Admissible p → PolyDeterministicFails task (naiveWiring.wired p)
  nonDecomposable : scope ≠ .monolithicTrackB → PolyNonDecomposableOver task constituents

theorem PolyResult.refuses_experienceFree {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) (free : PolyExperienceFree (candidate.agent seed)) : False := by
  obtain ⟨index, hFail⟩ := res.beatsExperienceFree (candidate.agent seed) free
  exact hFail (res.candidateMeets seed index)

theorem PolyResult.refuses_frozen {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed)
    (frozen : PolyFreezesOnClass task.family (candidate.agent seed) cutoff) : False := by
  obtain ⟨index, hFail⟩ :=
    res.beatsStopsLearning (candidate.agent seed) (res.candidateWithin seed) frozen
  exact hFail (res.candidateMeets seed index)

theorem PolyResult.refuses_publicSolver {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) (p : publicSolvers.Params) (hadm : publicSolvers.Admissible p)
    (hEq : candidate.agent seed = publicSolvers.solver p) : False := by
  obtain ⟨index, hFail⟩ := res.beatsPublicSolver p hadm
  rw [← hEq] at hFail
  exact hFail (res.candidateMeets seed index)

private theorem world_step_heq {iface : Interface} {w₁ w₂ : Kernel.World iface} (h : w₁ = w₂) :
    HEq w₁.step w₂.step := by
  cases h
  rfl

def twoPhaseHitTask {iface : Interface} (quiet hit : Percept iface) : Task iface where
  family := twoPhaseSwitchClass quiet hit
  Goal _ tr := (tr 5).1.2 = true
  sameWorld first second hw _ trace holds := by
    cases first <;> cases second
    · exact holds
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
    · exact holds

theorem twoPhaseHitTask_freezes_fails {iface : Interface} (quiet hit : Percept iface)
    (rival : Kernel.Agent iface) (frozen : FreezesOnClass (twoPhaseSwitchClass quiet hit) rival 2) :
    DeterministicFails (twoPhaseHitTask quiet hit) rival := by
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
  obtain ⟨advance, law⟩ := frozen false
  have hEq2 : Kernel.memoryAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 2 =
      Kernel.memoryAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 2 :=
    congrArg Prod.snd (twoPhaseSwitch_step2_eq quiet hit rival)
  have lawT : ∀ (later : ℕ) (percept : Percept iface),
      (rival.act (Kernel.advanced advance
          (Kernel.memoryAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 2) later)
          percept).2 =
        advance (Kernel.advanced advance
          (Kernel.memoryAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 2) later) := by
    rw [← hEq2]
    exact law
  have hm4F : Kernel.memoryAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 4 =
      Kernel.advanced advance
        (Kernel.memoryAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 2) 2 :=
    (Kernel.memoryAt_add (twoPhaseSwitchWorld quiet hit false) rival (0, false) 2 2).trans
      (FreezesFrom.memoryAt_eq law _ _ 2)
  have hm4T : Kernel.memoryAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 4 =
      Kernel.advanced advance
        (Kernel.memoryAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 2) 2 :=
    ((Kernel.memoryAt_add (twoPhaseSwitchWorld quiet hit true) rival (0, false) 2 2).trans
      (FreezesFrom.memoryAt_eq lawT _ _ 2)).trans (by rw [← hEq2])
  have hS4F := (twoPhaseSwitch_state_even quiet hit false rival).2
  have hS4T := (twoPhaseSwitch_state_even quiet hit true rival).2
  have hAct4 : Kernel.actionAt (twoPhaseSwitchWorld quiet hit false) rival (0, false) 4 =
      Kernel.actionAt (twoPhaseSwitchWorld quiet hit true) rival (0, false) 4 := by
    unfold Kernel.actionAt Kernel.perceptAt
    rw [hS4F, hS4T, hm4F, hm4T]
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

theorem inhabited_monolithic {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2))
      (candidate : SeededAgent Unit iface),
      Result .monolithicTrackB (twoPhaseHitTask quiet hit) (fun a => MemoryWithin a 2) 2 6 false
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
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      wired := fun _ => solver0
      within := fun _ _ => hSolverMem }
  let candidate : SeededAgent Unit iface :=
    { agent := fun _ => twoBitSwitchLearner two isHit }
  refine ⟨publicSolvers, constituents, naiveWiring, candidate,
    { beforeHorizon := by decide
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
      beatsStopsLearning := fun rival _ frozen =>
        twoPhaseHitTask_freezes_fails quiet hit rival frozen
      beatsPublicSolver := fun _ _ =>
        twoPhaseHitTask_freezes_fails quiet hit solver0
          (hSolverFree.freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
      constituentsFail := fun hNe => False.elim (hNe rfl)
      naiveWiringFails := fun hNe => False.elim (hNe rfl)
      nonDecomposable := fun hNe => False.elim (hNe rfl)
      nonFactorized := fun hNe => False.elim (hNe rfl) }⟩

theorem inhabited_compositional {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2))
      (candidate : SeededAgent Unit iface),
      Result .compositional (twoPhaseHitTask quiet hit) (fun a => MemoryWithin a 2) 2 6 false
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
    { ConstituentId := Unit
      agent := fun _ => solver0 }
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      wired := fun _ => solver0
      within := fun _ _ => hSolverMem }
  let candidate : SeededAgent Unit iface :=
    { agent := fun _ => twoBitSwitchLearner two isHit }
  have hSolverFalse : ¬ (twoPhaseHitTask quiet hit).Goal true
      (traceOf (twoPhaseSwitchWorld quiet hit true) solver0 (0, false)) := by
    simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
      twoPhaseSwitchWorld, solver0, constActionAgent, bitAct]
  refine ⟨publicSolvers, constituents, naiveWiring, candidate,
    { beforeHorizon := by decide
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
      beatsStopsLearning := fun rival _ frozen =>
        twoPhaseHitTask_freezes_fails quiet hit rival frozen
      beatsPublicSolver := fun _ _ =>
        twoPhaseHitTask_freezes_fails quiet hit solver0
          (hSolverFree.freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
      constituentsFail := fun _ _ => ⟨true, hSolverFalse⟩
      naiveWiringFails := fun _ _ _ => ⟨true, hSolverFalse⟩
      nonDecomposable := fun _ _ _ ⟨split, _, _, hT, hF⟩ => by
        cases hs : split true
        · exact hSolverFalse (hF true hs)
        · exact hSolverFalse (hT true hs)
      nonFactorized := fun _ _ _ G₁ G₂ ⟨_, hG1, _⟩ => Or.inr hG1 }⟩

def unitFailureMeasure : FailureMeasure Unit where
  SmallFailure _ Bad := ¬ Bad ()
  mono _ _ _ hSub hB hA := hB (hSub () hA)
  empty_small _ _ hFalse := hFalse
  univ_not_small _ _ hNotTrue := hNotTrue trivial

theorem inhabited_highProb {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : HighProbSpec Unit iface (twoPhaseSwitchClass quiet hit))
      (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2))
      (candidate : SeededAgent Unit iface),
      StochasticHighProbResult .monolithicTrackB (twoPhaseSwitchClass quiet hit) spec
        (fun a => MemoryWithin a 2) 2 6 false publicSolvers constituents naiveWiring candidate := by
  obtain ⟨publicSolvers, constituents, naiveWiring, candidate, hRes⟩ :=
    inhabited_monolithic two quiet hit isHit quietFalse hitTrue
  let spec : HighProbSpec Unit iface (twoPhaseSwitchClass quiet hit) :=
    ⟨unitFailureMeasure, fun _ => (twoPhaseHitTask quiet hit).Goal⟩
  have hTwoPos : (0 : ℚ) < 2 := by
    have h01 : (0 : ℚ) < 1 := zero_lt_one
    have hSum := add_pos h01 h01
    rwa [one_add_one_eq_two] at hSum
  have hOneLtTwo : (1 : ℚ) < 2 := by
    have hSum := lt_add_of_pos_right (1 : ℚ) zero_lt_one
    rwa [one_add_one_eq_two] at hSum
  have hHalfLtOne : (1 : ℚ) / 2 < 1 := by
    rcases lt_or_ge ((1 : ℚ) / 2) 1 with hLt | hGe
    · exact hLt
    · exfalso
      have hMul := mul_le_mul_of_nonneg_right hGe (le_of_lt hTwoPos)
      rw [div_mul_cancel₀ (1 : ℚ) (ne_of_gt hTwoPos), one_mul] at hMul
      exact not_lt_of_ge hMul hOneLtTwo
  have hLift : ∀ rival, DeterministicFails (twoPhaseHitTask quiet hit) rival →
      FailsHighProb spec rival := fun rival ⟨index, hFail⟩ =>
    ⟨(1 : ℚ) / 2, div_pos zero_lt_one hTwoPos, hHalfLtOne, index, hFail⟩
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate,
    { beforeHorizon := hRes.beforeHorizon
      candidateMeets := deterministic_implies_highProb (twoPhaseHitTask quiet hit)
        unitFailureMeasure candidate hRes.candidateMeets
      candidateWithin := hRes.candidateWithin
      beatsExperienceFree := fun rival free => hLift rival (hRes.beatsExperienceFree rival free)
      beatsReactive := fun rival react => hLift rival (hRes.beatsReactive rival react)
      beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
      beatsStopsLearning := fun rival fits frozen =>
        hLift rival (hRes.beatsStopsLearning rival fits frozen)
      beatsPublicSolver := fun p adm => hLift _ (hRes.beatsPublicSolver p adm)
      constituentsFail := fun hNe => False.elim (hNe rfl)
      naiveWiringFails := fun hNe => False.elim (hNe rfl) }⟩

def unitExpectation : ExpectationFunctional Unit where
  expect f := f ()
  const_eq _ := rfl
  mono _ _ hLe := hLe ()

theorem inhabited_expectedRegret {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : ExpectedRegretSpec Unit iface (twoPhaseSwitchClass quiet hit))
      (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2))
      (candidate : SeededAgent Unit iface),
      StochasticExpectedRegretResult .monolithicTrackB (twoPhaseSwitchClass quiet hit) spec
        (fun a => MemoryWithin a 2) 2 6 false publicSolvers constituents naiveWiring candidate := by
  obtain ⟨publicSolvers, constituents, naiveWiring, candidate, hRes⟩ :=
    inhabited_monolithic two quiet hit isHit quietFalse hitTrue
  let spec : ExpectedRegretSpec Unit iface (twoPhaseSwitchClass quiet hit) :=
    { dist := unitExpectation
      regret := fun secret _ agent =>
        if (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) agent (0, false) 5).2 then 0
        else 1
      minHorizon := 6
      bound := fun _ => 0 }
  have hLift : ∀ rival, DeterministicFails (twoPhaseHitTask quiet hit) rival →
      FailsExpectedRegret spec rival := by
    intro rival ⟨secret, hFail⟩
    refine ⟨secret, 6, le_rfl, ?_⟩
    have hFalse : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) rival (0, false) 5).2 =
        false := by
      cases hVal : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) rival (0, false) 5).2
      · rfl
      · exact False.elim (hFail hVal)
    simp [spec, hFalse]
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate,
    { beforeHorizon := hRes.beforeHorizon
      candidateMeets := fun secret _ _ => by
        have hMet : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret)
            (candidate.agent ()) (0, false) 5).2 = true := hRes.candidateMeets () secret
        simp [spec, unitExpectation, hMet]
      candidateWithin := hRes.candidateWithin
      beatsExperienceFree := fun rival free => hLift rival (hRes.beatsExperienceFree rival free)
      beatsReactive := fun rival react => hLift rival (hRes.beatsReactive rival react)
      beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
      beatsStopsLearning := fun rival fits frozen =>
        hLift rival (hRes.beatsStopsLearning rival fits frozen)
      beatsPublicSolver := fun p adm => hLift _ (hRes.beatsPublicSolver p adm)
      constituentsFail := fun hNe => False.elim (hNe rfl)
      naiveWiringFails := fun hNe => False.elim (hNe rfl) }⟩

end AcornVerif.Frame2
