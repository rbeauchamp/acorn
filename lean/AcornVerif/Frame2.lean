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
  constituentsNonempty : scope ≠ .monolithicTrackB → Nonempty constituents.ConstituentId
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

def IsPublicSolverMixture {Seed : Type} {iface : Interface} {Within : Kernel.Agent iface → Prop}
    (publicSolvers : PublicSolverClass iface Within) (rival : SeededAgent Seed iface) : Prop :=
  ∀ seed, ∃ p, publicSolvers.Admissible p ∧ rival.agent seed = publicSolvers.solver p

def IsConstituentMixture {Seed : Type} {iface : Interface}
    (constituents : UncomposedConstituents iface) (rival : SeededAgent Seed iface) : Prop :=
  ∀ seed, ∃ c : constituents.ConstituentId, rival.agent seed = constituents.agent c

def IsNaiveWiringMixture {Seed : Type} {iface : Interface} {Within : Kernel.Agent iface → Prop}
    (naiveWiring : SoundNaiveWiring iface Within) (rival : SeededAgent Seed iface) : Prop :=
  ∀ seed, ∃ p, naiveWiring.Admissible p ∧ rival.agent seed = naiveWiring.wired p

def ExpectedRegretDisjointUnionDecomposable {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : ExpectedRegretSpec Seed iface family)
    (first second : SeededAgent Seed iface) : Prop :=
  ∃ split : family.Index → Bool,
    (∃ i, split i = true) ∧
    (∃ i, split i = false) ∧
    (∀ i horizon, split i = true → spec.minHorizon ≤ horizon →
      spec.dist.expect (fun seed => spec.regret i horizon (first.agent seed)) ≤
        spec.bound horizon) ∧
    (∀ i horizon, split i = false → spec.minHorizon ≤ horizon →
      spec.dist.expect (fun seed => spec.regret i horizon (second.agent seed)) ≤
        spec.bound horizon)

def ExpectedRegretNonDecomposableOver {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : ExpectedRegretSpec Seed iface family)
    (constituents : UncomposedConstituents iface) : Prop :=
  ∀ first second : SeededAgent Seed iface,
    IsConstituentMixture constituents first →
    IsConstituentMixture constituents second →
    ¬ ExpectedRegretDisjointUnionDecomposable spec first second

def ExpectedRegretFactorizedGoal {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : ExpectedRegretSpec Seed iface family)
    (r₁ r₂ : (index : family.Index) → ℕ →
      (ℕ → (family.world index).State × Kernel.Act iface) → ℚ)
    (b₁ b₂ : ℕ → ℚ) (first second : SeededAgent Seed iface) : Prop :=
  (∀ i horizon (a : SeededAgent Seed iface), spec.minHorizon ≤ horizon →
    spec.dist.expect
      (fun s => r₁ i horizon (traceOf (family.world i) (a.agent s) (family.start i))) ≤
        b₁ horizon →
    spec.dist.expect
      (fun s => r₂ i horizon (traceOf (family.world i) (a.agent s) (family.start i))) ≤
        b₂ horizon →
    spec.dist.expect (fun s => spec.regret i horizon (a.agent s)) ≤ spec.bound horizon) ∧
  (∀ i horizon, spec.minHorizon ≤ horizon →
    spec.dist.expect
      (fun s => r₁ i horizon (traceOf (family.world i) (first.agent s) (family.start i))) ≤
        b₁ horizon) ∧
  (∀ i horizon, spec.minHorizon ≤ horizon →
    spec.dist.expect
      (fun s => r₂ i horizon (traceOf (family.world i) (second.agent s) (family.start i))) ≤
        b₂ horizon)

def ExpectedRegretNonFactorizedOver {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : ExpectedRegretSpec Seed iface family)
    (constituents : UncomposedConstituents iface) : Prop :=
  ∀ first second : SeededAgent Seed iface,
    IsConstituentMixture constituents first →
    IsConstituentMixture constituents second →
    ∀ r₁ r₂ b₁ b₂, ExpectedRegretFactorizedGoal spec r₁ r₂ b₁ b₂ first second →
      MeetsExpectedRegret spec first ∨ MeetsExpectedRegret spec second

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
  beatsExperienceFree : ∀ rival : SeededAgent Seed iface,
    (∀ seed, IsExperienceFree (rival.agent seed)) → ¬ MeetsExpectedRegret spec rival
  beatsReactive : ∀ rival : SeededAgent Seed iface,
    (∀ seed, IsReactive (rival.agent seed)) → ¬ MeetsExpectedRegret spec rival
  beatsRewardOnly : requirePerceiving = true → ∀ rival : SeededAgent Seed iface,
    (∀ seed, IsRewardOnly family (rival.agent seed)) → ¬ MeetsExpectedRegret spec rival
  beatsStopsLearning : ∀ rival : SeededAgent Seed iface,
    (∀ seed, Within (rival.agent seed)) →
    (∀ seed, FreezesOnClass family (rival.agent seed) cutoff) → ¬ MeetsExpectedRegret spec rival
  beatsPublicSolver : ∀ rival : SeededAgent Seed iface,
    IsPublicSolverMixture publicSolvers rival → ¬ MeetsExpectedRegret spec rival
  constituentsNonempty : scope ≠ .monolithicTrackB → Nonempty constituents.ConstituentId
  constituentsFail : scope ≠ .monolithicTrackB → ∀ rival : SeededAgent Seed iface,
    IsConstituentMixture constituents rival → ¬ MeetsExpectedRegret spec rival
  naiveWiringFails : scope ≠ .monolithicTrackB → ∀ rival : SeededAgent Seed iface,
    IsNaiveWiringMixture naiveWiring rival → ¬ MeetsExpectedRegret spec rival
  nonDecomposable : scope ≠ .monolithicTrackB →
    ExpectedRegretNonDecomposableOver spec constituents
  nonFactorized : scope ≠ .monolithicTrackB →
    ExpectedRegretNonFactorizedOver spec constituents

theorem StochasticExpectedRegretResult.refuses_experienceFree {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (free : ∀ seed, IsExperienceFree (candidate.agent seed)) : False :=
  res.beatsExperienceFree candidate free res.candidateMeets

theorem StochasticExpectedRegretResult.refuses_reactive {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (react : ∀ seed, IsReactive (candidate.agent seed)) : False :=
  res.beatsReactive candidate react res.candidateMeets

theorem StochasticExpectedRegretResult.refuses_frozen {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (frozen : ∀ seed, FreezesOnClass family (candidate.agent seed) cutoff) : False :=
  res.beatsStopsLearning candidate res.candidateWithin frozen res.candidateMeets

theorem StochasticExpectedRegretResult.refuses_publicSolver {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPub : IsPublicSolverMixture publicSolvers candidate) : False :=
  res.beatsPublicSolver candidate hPub res.candidateMeets

theorem StochasticExpectedRegretResult.refuses_naiveWiring {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (hNaive : IsNaiveWiringMixture naiveWiring candidate) : False :=
  res.naiveWiringFails hScope candidate hNaive res.candidateMeets

theorem StochasticExpectedRegretResult.refuses_factorizedGoal {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (first second : SeededAgent Seed iface)
    (hFirst : IsConstituentMixture constituents first)
    (hSecond : IsConstituentMixture constituents second)
    (r₁ r₂ : (index : family.Index) → ℕ →
      (ℕ → (family.world index).State × Kernel.Act iface) → ℚ)
    (b₁ b₂ : ℕ → ℚ)
    (hFact : ExpectedRegretFactorizedGoal spec r₁ r₂ b₁ b₂ first second) : False := by
  rcases res.nonFactorized hScope first second hFirst hSecond r₁ r₂ b₁ b₂ hFact with hM1 | hM2
  · exact res.constituentsFail hScope first hFirst hM1
  · exact res.constituentsFail hScope second hSecond hM2

def HighProbDisjointUnionDecomposable {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : HighProbSpec Seed iface family)
    (first second : SeededAgent Seed iface) : Prop :=
  ∃ split : family.Index → Bool,
    (∃ i, split i = true) ∧
    (∃ i, split i = false) ∧
    (∀ δ : ℚ, 0 < δ → δ < 1 → ∀ i, split i = true →
      spec.measure.SmallFailure δ fun seed =>
        ¬ spec.GoalAt δ i (traceOf (family.world i) (first.agent seed) (family.start i))) ∧
    (∀ δ : ℚ, 0 < δ → δ < 1 → ∀ i, split i = false →
      spec.measure.SmallFailure δ fun seed =>
        ¬ spec.GoalAt δ i (traceOf (family.world i) (second.agent seed) (family.start i)))

def HighProbNonDecomposableOver {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : HighProbSpec Seed iface family)
    (constituents : UncomposedConstituents iface) : Prop :=
  ∀ first second : SeededAgent Seed iface,
    IsConstituentMixture constituents first →
    IsConstituentMixture constituents second →
    ¬ HighProbDisjointUnionDecomposable spec first second

def HighProbFactorizedProductGoal {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : HighProbSpec Seed iface family)
    (G₁ G₂ : ℚ → (index : family.Index) →
      (ℕ → (family.world index).State × Kernel.Act iface) → Prop)
    (first second : SeededAgent Seed iface) : Prop :=
  (∀ δ : ℚ, 0 < δ → δ < 1 → ∀ i tr, spec.GoalAt δ i tr ↔ G₁ δ i tr ∧ G₂ δ i tr) ∧
    (∀ δ : ℚ, 0 < δ → δ < 1 → ∀ i,
      spec.measure.SmallFailure δ fun seed =>
        ¬ G₁ δ i (traceOf (family.world i) (first.agent seed) (family.start i))) ∧
    (∀ δ : ℚ, 0 < δ → δ < 1 → ∀ i,
      spec.measure.SmallFailure δ fun seed =>
        ¬ G₂ δ i (traceOf (family.world i) (second.agent seed) (family.start i)))

def HighProbNonFactorizedOver {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : HighProbSpec Seed iface family)
    (constituents : UncomposedConstituents iface) : Prop :=
  ∀ first second : SeededAgent Seed iface,
    IsConstituentMixture constituents first →
    IsConstituentMixture constituents second →
    ∀ G₁ G₂, HighProbFactorizedProductGoal spec G₁ G₂ first second →
      MeetsHighProb spec first ∨ MeetsHighProb spec second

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
  beatsExperienceFree : ∀ rival : SeededAgent Seed iface,
    (∀ seed, IsExperienceFree (rival.agent seed)) → ¬ MeetsHighProb spec rival
  beatsReactive : ∀ rival : SeededAgent Seed iface,
    (∀ seed, IsReactive (rival.agent seed)) → ¬ MeetsHighProb spec rival
  beatsRewardOnly : requirePerceiving = true → ∀ rival : SeededAgent Seed iface,
    (∀ seed, IsRewardOnly family (rival.agent seed)) → ¬ MeetsHighProb spec rival
  beatsStopsLearning : ∀ rival : SeededAgent Seed iface,
    (∀ seed, Within (rival.agent seed)) →
    (∀ seed, FreezesOnClass family (rival.agent seed) cutoff) → ¬ MeetsHighProb spec rival
  beatsPublicSolver : ∀ rival : SeededAgent Seed iface,
    IsPublicSolverMixture publicSolvers rival → ¬ MeetsHighProb spec rival
  constituentsNonempty : scope ≠ .monolithicTrackB → Nonempty constituents.ConstituentId
  constituentsFail : scope ≠ .monolithicTrackB → ∀ rival : SeededAgent Seed iface,
    IsConstituentMixture constituents rival → ¬ MeetsHighProb spec rival
  naiveWiringFails : scope ≠ .monolithicTrackB → ∀ rival : SeededAgent Seed iface,
    IsNaiveWiringMixture naiveWiring rival → ¬ MeetsHighProb spec rival
  nonDecomposable : scope ≠ .monolithicTrackB → HighProbNonDecomposableOver spec constituents
  nonFactorized : scope ≠ .monolithicTrackB → HighProbNonFactorizedOver spec constituents

theorem StochasticHighProbResult.refuses_experienceFree {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff horizon
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (free : ∀ seed, IsExperienceFree (candidate.agent seed)) : False :=
  res.beatsExperienceFree candidate free res.candidateMeets

theorem StochasticHighProbResult.refuses_reactive {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff horizon
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (react : ∀ seed, IsReactive (candidate.agent seed)) : False :=
  res.beatsReactive candidate react res.candidateMeets

theorem StochasticHighProbResult.refuses_frozen {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff horizon
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (frozen : ∀ seed, FreezesOnClass family (candidate.agent seed) cutoff) : False :=
  res.beatsStopsLearning candidate res.candidateWithin frozen res.candidateMeets

theorem StochasticHighProbResult.refuses_publicSolver {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff horizon
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPub : IsPublicSolverMixture publicSolvers candidate) : False :=
  res.beatsPublicSolver candidate hPub res.candidateMeets

theorem StochasticHighProbResult.refuses_naiveWiring {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff horizon
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (hNaive : IsNaiveWiringMixture naiveWiring candidate) : False :=
  res.naiveWiringFails hScope candidate hNaive res.candidateMeets

theorem StochasticHighProbResult.refuses_factorizedProductGoal {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff horizon
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (first second : SeededAgent Seed iface)
    (hFirst : IsConstituentMixture constituents first)
    (hSecond : IsConstituentMixture constituents second)
    (G₁ G₂ : ℚ → (index : family.Index) →
      (ℕ → (family.world index).State × Kernel.Act iface) → Prop)
    (hFact : HighProbFactorizedProductGoal spec G₁ G₂ first second) : False := by
  rcases res.nonFactorized hScope first second hFirst hSecond G₁ G₂ hFact with hM1 | hM2
  · exact res.constituentsFail hScope first hFirst hM1
  · exact res.constituentsFail hScope second hSecond hM2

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

def PolyFactorizedProductGoal {piface : PolyInterface} (task : PolyTask piface)
    (G₁ G₂ : (index : task.family.Index) →
      (ℕ → (task.family.world index).State × PolyAction piface) → Prop)
    (first second : PolyAgent piface) : Prop :=
  (∀ i tr, task.Goal i tr ↔ G₁ i tr ∧ G₂ i tr) ∧
    (∀ i, G₁ i (polyTraceOf (task.family.world i) first (task.family.start i))) ∧
    (∀ i, G₂ i (polyTraceOf (task.family.world i) second (task.family.start i)))

def PolyNonFactorizedOver {piface : PolyInterface} (task : PolyTask piface)
    (constituents : PolyUncomposedConstituents piface) : Prop :=
  ∀ (c₁ c₂ : constituents.ConstituentId) G₁ G₂,
    PolyFactorizedProductGoal task G₁ G₂ (constituents.agent c₁) (constituents.agent c₂) →
      (∀ i, G₂ i (polyTraceOf (task.family.world i) (constituents.agent c₁)
        (task.family.start i))) ∨
      (∀ i, G₁ i (polyTraceOf (task.family.world i) (constituents.agent c₂)
        (task.family.start i)))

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
  constituentsNonempty : scope ≠ .monolithicTrackB → Nonempty constituents.ConstituentId
  constituentsFail : scope ≠ .monolithicTrackB →
    ∀ c, PolyDeterministicFails task (constituents.agent c)
  naiveWiringFails : scope ≠ .monolithicTrackB →
    ∀ p, naiveWiring.Admissible p → PolyDeterministicFails task (naiveWiring.wired p)
  nonDecomposable : scope ≠ .monolithicTrackB → PolyNonDecomposableOver task constituents
  nonFactorized : scope ≠ .monolithicTrackB → PolyNonFactorizedOver task constituents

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

theorem PolyResult.refuses_reactive {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) (react : PolyReactive (candidate.agent seed)) : False := by
  obtain ⟨index, hFail⟩ := res.beatsReactive (candidate.agent seed) react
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

theorem PolyResult.refuses_naiveWiring {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (seed : Seed) (p : naiveWiring.Params) (hadm : naiveWiring.Admissible p)
    (hEq : candidate.agent seed = naiveWiring.wired p) : False := by
  obtain ⟨index, hFail⟩ := res.naiveWiringFails hScope p hadm
  rw [← hEq] at hFail
  exact hFail (res.candidateMeets seed index)

theorem PolyResult.refuses_factorizedProductGoal {Seed : Type} [Nonempty Seed]
    {piface : PolyInterface} {scope : Frame2Scope} {task : PolyTask piface}
    {Within : PolyAgent piface → Prop} {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (c₁ c₂ : constituents.ConstituentId)
    (G₁ G₂ : (index : task.family.Index) →
      (ℕ → (task.family.world index).State × PolyAction piface) → Prop)
    (hFact : PolyFactorizedProductGoal task G₁ G₂ (constituents.agent c₁)
      (constituents.agent c₂)) : False := by
  rcases res.nonFactorized hScope c₁ c₂ G₁ G₂ hFact with hC1 | hC2
  · obtain ⟨index, hFail⟩ := res.constituentsFail hScope c₁
    exact hFail ((hFact.1 index _).mpr ⟨hFact.2.1 index, hC1 index⟩)
  · obtain ⟨index, hFail⟩ := res.constituentsFail hScope c₂
    exact hFail ((hFact.1 index _).mpr ⟨hC2 index, hFact.2.2 index⟩)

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
      constituentsNonempty := fun hNe => False.elim (hNe rfl)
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
  let solver1 : Kernel.Agent iface :=
    { Memory := Unit
      initial := ()
      act _ p := (bitAct two (isHit p), ()) }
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
    { ConstituentId := Bool
      agent := fun b => if b then solver1 else solver0 }
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      wired := fun _ => solver0
      within := fun _ _ => hSolverMem }
  let candidate : SeededAgent Unit iface :=
    { agent := fun _ => twoBitSwitchLearner two isHit }
  have hLoop0 : ∀ t, Kernel.loop (twoPhaseSwitchWorld quiet hit true) solver0 (0, false) t =
      ((t, false), ()) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change Kernel.interact (twoPhaseSwitchWorld quiet hit true) solver0
        (Kernel.loop (twoPhaseSwitchWorld quiet hit true) solver0 (0, false) t) = _
      rw [ih]
      simp [Kernel.interact, twoPhaseSwitchWorld, solver0, constActionAgent, bitAct]
  have hLoop1 : ∀ t, Kernel.loop (twoPhaseSwitchWorld quiet hit true) solver1 (0, false) t =
      ((t, false), ()) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change Kernel.interact (twoPhaseSwitchWorld quiet hit true) solver1
        (Kernel.loop (twoPhaseSwitchWorld quiet hit true) solver1 (0, false) t) = _
      rw [ih]
      simp [Kernel.interact, twoPhaseSwitchWorld, solver1, quietFalse, bitAct]
  have hTrace1 : traceOf (twoPhaseSwitchWorld quiet hit true) solver1 (0, false) =
      traceOf (twoPhaseSwitchWorld quiet hit true) solver0 (0, false) := by
    funext t
    unfold traceOf Kernel.actionAt Kernel.memoryAt Kernel.perceptAt
    unfold Kernel.stateAt
    rw [hLoop0 t, hLoop1 t]
    simp [twoPhaseSwitchWorld, solver0, solver1, constActionAgent, quietFalse]
  have hTraceEq : ∀ c : Bool,
      traceOf (twoPhaseSwitchWorld quiet hit true) (constituents.agent c) (0, false) =
        traceOf (twoPhaseSwitchWorld quiet hit true) solver0 (0, false) := by
    intro c
    cases c
    · rfl
    · exact hTrace1
  have hSolverFalse : ¬ (twoPhaseHitTask quiet hit).Goal true
      (traceOf (twoPhaseSwitchWorld quiet hit true) solver0 (0, false)) := by
    simp [twoPhaseHitTask, traceOf, Kernel.stateAt, hLoop0 5]
  have hConstFail : ∀ c : Bool, ¬ (twoPhaseHitTask quiet hit).Goal true
      (traceOf (twoPhaseSwitchWorld quiet hit true) (constituents.agent c) (0, false)) := by
    intro c
    rw [hTraceEq c]
    exact hSolverFalse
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
      constituentsNonempty := fun _ => ⟨false⟩
      constituentsFail := fun _ c => ⟨true, hConstFail c⟩
      naiveWiringFails := fun _ _ _ => ⟨true, hSolverFalse⟩
      nonDecomposable := fun _ c₁ c₂ ⟨split, _, _, hT, hF⟩ => by
        cases hs : split true
        · exact hConstFail c₂ (hF true hs)
        · exact hConstFail c₁ (hT true hs)
      nonFactorized := fun _ c₁ c₂ G₁ G₂ ⟨hIff, hG1, hG2⟩ => by
        exfalso
        have h1 : G₁ true
            (traceOf (twoPhaseSwitchWorld quiet hit true) (constituents.agent c₁) (0, false)) :=
          hG1 true
        have h2 : G₂ true
            (traceOf (twoPhaseSwitchWorld quiet hit true) (constituents.agent c₂) (0, false)) :=
          hG2 true
        rw [hTraceEq c₁] at h1
        rw [hTraceEq c₂] at h2
        exact hSolverFalse ((hIff true _).mpr ⟨h1, h2⟩) }⟩

private theorem seededUnit_eq {iface : Interface} (rival : SeededAgent Unit iface) :
    rival = ⟨fun _ => rival.agent ()⟩ := by
  cases rival
  rfl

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
  have hLiftSeeded : ∀ rival : SeededAgent Unit iface,
      DeterministicFails (twoPhaseHitTask quiet hit) (rival.agent ()) →
      ¬ MeetsHighProb spec rival := fun rival hFail => by
    rw [seededUnit_eq rival]
    exact failsHighProb_not_meets_const spec (rival.agent ()) (hLift (rival.agent ()) hFail)
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate,
    { beforeHorizon := hRes.beforeHorizon
      candidateMeets := deterministic_implies_highProb (twoPhaseHitTask quiet hit)
        unitFailureMeasure candidate hRes.candidateMeets
      candidateWithin := hRes.candidateWithin
      beatsExperienceFree := fun rival free =>
        hLiftSeeded rival (hRes.beatsExperienceFree (rival.agent ()) (free ()))
      beatsReactive := fun rival react =>
        hLiftSeeded rival (hRes.beatsReactive (rival.agent ()) (react ()))
      beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
      beatsStopsLearning := fun rival fits frozen =>
        hLiftSeeded rival (hRes.beatsStopsLearning (rival.agent ()) (fits ()) (frozen ()))
      beatsPublicSolver := fun rival hPub => by
        obtain ⟨p, adm, hEq⟩ := hPub ()
        exact hLiftSeeded rival (hEq ▸ hRes.beatsPublicSolver p adm)
      constituentsNonempty := fun hNe => False.elim (hNe rfl)
      constituentsFail := fun hNe => False.elim (hNe rfl)
      naiveWiringFails := fun hNe => False.elim (hNe rfl)
      nonDecomposable := fun hNe => False.elim (hNe rfl)
      nonFactorized := fun hNe => False.elim (hNe rfl) }⟩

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
  have hLiftSeeded : ∀ rival : SeededAgent Unit iface,
      DeterministicFails (twoPhaseHitTask quiet hit) (rival.agent ()) →
      ¬ MeetsExpectedRegret spec rival := fun rival hFail => by
    rw [seededUnit_eq rival]
    exact failsExpectedRegret_not_meets_const spec (rival.agent ()) (hLift (rival.agent ()) hFail)
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate,
    { beforeHorizon := hRes.beforeHorizon
      candidateMeets := fun secret _ _ => by
        have hMet : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret)
            (candidate.agent ()) (0, false) 5).2 = true := hRes.candidateMeets () secret
        simp [spec, unitExpectation, hMet]
      candidateWithin := hRes.candidateWithin
      beatsExperienceFree := fun rival free =>
        hLiftSeeded rival (hRes.beatsExperienceFree (rival.agent ()) (free ()))
      beatsReactive := fun rival react =>
        hLiftSeeded rival (hRes.beatsReactive (rival.agent ()) (react ()))
      beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
      beatsStopsLearning := fun rival fits frozen =>
        hLiftSeeded rival (hRes.beatsStopsLearning (rival.agent ()) (fits ()) (frozen ()))
      beatsPublicSolver := fun rival hPub => by
        obtain ⟨p, adm, hEq⟩ := hPub ()
        exact hLiftSeeded rival (hEq ▸ hRes.beatsPublicSolver p adm)
      constituentsNonempty := fun hNe => False.elim (hNe rfl)
      constituentsFail := fun hNe => False.elim (hNe rfl)
      naiveWiringFails := fun hNe => False.elim (hNe rfl)
      nonDecomposable := fun hNe => False.elim (hNe rfl)
      nonFactorized := fun hNe => False.elim (hNe rfl) }⟩

end AcornVerif.Frame2
