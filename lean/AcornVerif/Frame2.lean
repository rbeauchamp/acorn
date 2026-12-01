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
  Goal : (index : family.Index) →
    (ℕ → (family.world index).State × Kernel.Act iface) → Prop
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
  regret : (index : family.Index) → (horizon : ℕ) →
    (ℕ → (family.world index).State × Kernel.Act iface) → ℚ
  minHorizon : ℕ
  bound : ℕ → ℚ
  sameWorld : ∀ (first second : family.Index)
    (hw : family.world first = family.world second),
    hw ▸ family.start first = family.start second →
    ∀ (horizon : ℕ) (trace : ℕ → (family.world first).State × Kernel.Act iface),
      regret second horizon (hw ▸ trace) = regret first horizon trace

def MeetsExpectedRegret {Seed : Type} {iface : Interface} {family : WorldClass iface}
    (spec : ExpectedRegretSpec Seed iface family) (candidate : SeededAgent Seed iface) : Prop :=
  ∀ index horizon, spec.minHorizon ≤ horizon →
    spec.dist.expect (fun seed => spec.regret index horizon
      (traceOf (family.world index) (candidate.agent seed) (family.start index))) ≤
      spec.bound horizon

def FailsExpectedRegret {Seed : Type} {iface : Interface} {family : WorldClass iface}
    (spec : ExpectedRegretSpec Seed iface family) (rival : Kernel.Agent iface) : Prop :=
  ∃ index horizon, spec.minHorizon ≤ horizon ∧
    spec.bound horizon < spec.regret index horizon
      (traceOf (family.world index) rival (family.start index))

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
  mono : ∀ δ (A B : Seed → Prop),
    (∀ s, A s → B s) → SmallFailure δ B → SmallFailure δ A
  empty_small : ∀ δ, 0 < δ → SmallFailure δ (fun _ => False)
  univ_not_small : ∀ δ, δ < 1 → ¬ SmallFailure δ (fun _ => True)

structure HighProbSpec (Seed : Type) (iface : Interface) (family : WorldClass iface) where
  measure : FailureMeasure Seed
  GoalAt : ℚ → (index : family.Index) →
    (ℕ → (family.world index).State × Kernel.Act iface) → Prop
  sameWorld : ∀ (δ : ℚ) (first second : family.Index)
    (hw : family.world first = family.world second),
    hw ▸ family.start first = family.start second →
    ∀ trace : ℕ → (family.world first).State × Kernel.Act iface,
      GoalAt δ first trace → GoalAt δ second (hw ▸ trace)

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
    MeetsHighProb ⟨measure, fun _ => task.Goal, fun _ => task.sameWorld⟩ candidate := by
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

def finSum : {k : ℕ} → (Fin k → ℚ) → ℚ
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun j => f j.succ)

theorem finSum_congr {k : ℕ} {f g : Fin k → ℚ} (h : ∀ j, f j = g j) :
    finSum f = finSum g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, h 0, ih fun j => h j.succ]

def DisjointUnionDecomposable {iface : Interface} (task : Task iface)
    (constituents : UncomposedConstituents iface) : Prop :=
  ∃ cover : task.family.Index → constituents.ConstituentId,
    ∀ i, task.Goal i (traceOf (task.family.world i) (constituents.agent (cover i))
      (task.family.start i))

def NonDecomposableOver {iface : Interface} (task : Task iface)
    (constituents : UncomposedConstituents iface) : Prop :=
  ¬ DisjointUnionDecomposable task constituents

def parallelProductAgentK {iface : Interface} {k : ℕ}
    (agents : (j : Fin k) → Kernel.Agent iface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → Kernel.Act iface → ActChan j)
    (combine : ((j : Fin k) → ActChan j) → Kernel.Act iface) :
    Kernel.Agent iface where
  Memory := (j : Fin k) → (agents j).Memory
  initial := fun j => (agents j).initial
  act mem percept :=
    (combine (fun j => actProj j ((agents j).act (mem j) percept).1),
      fun j => ((agents j).act (mem j) percept).2)

def seededParallelProductK {Seed : Type} {iface : Interface} {k : ℕ}
    (agents : (j : Fin k) → SeededAgent Seed iface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → Kernel.Act iface → ActChan j)
    (combine : ((j : Fin k) → ActChan j) → Kernel.Act iface) :
    SeededAgent Seed iface where
  agent seed :=
    parallelProductAgentK (fun j => (agents j).agent seed) ActChan actProj combine

theorem parallelProductAgentK_experienceFree {iface : Interface} {k : ℕ}
    (agents : (j : Fin k) → Kernel.Agent iface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → Kernel.Act iface → ActChan j)
    (combine : ((j : Fin k) → ActChan j) → Kernel.Act iface)
    (allFree : ∀ j : Fin k, IsExperienceFree (agents j)) :
    IsExperienceFree (parallelProductAgentK agents ActChan actProj combine) := by
  let adv : (j : Fin k) → (agents j).Memory → (agents j).Memory :=
    fun j => Classical.choose (allFree j)
  refine ⟨fun mem j => adv j (mem j), fun mem percept => ?_⟩
  funext j
  exact Classical.choose_spec (allFree j) (mem j) percept

theorem parallelProductAgentK_chanTrace_eq {iface : Interface} {k : ℕ}
    (agents : (j : Fin k) → Kernel.Agent iface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → Kernel.Act iface → ActChan j)
    (combine : ((j : Fin k) → ActChan j) → Kernel.Act iface)
    (actProj_combine : ∀ (j : Fin k) (acts : (j : Fin k) → ActChan j),
      actProj j (combine acts) = acts j)
    (world : Kernel.World iface) (start : world.State)
    (j : Fin k)
    (StateChan : Type)
    (stateProj : world.State → StateChan)
    (stepChan : StateChan → ActChan j → StateChan)
    (nonInterfering : ∀ s a, stateProj (world.step s a) = stepChan (stateProj s) (actProj j a))
    (MemEquiv : (agents j).Memory → (agents j).Memory → Prop)
    (memEquiv_init : MemEquiv (agents j).initial (agents j).initial)
    (channelLocal : ∀ m₁ m₂ s₁ s₂,
      MemEquiv m₁ m₂ → stateProj s₁ = stateProj s₂ →
      actProj j ((agents j).act m₁ (world.percept s₁)).1 =
        actProj j ((agents j).act m₂ (world.percept s₂)).1 ∧
      MemEquiv ((agents j).act m₁ (world.percept s₁)).2
        ((agents j).act m₂ (world.percept s₂)).2) :
    (fun t =>
      (stateProj (traceOf world (parallelProductAgentK agents ActChan actProj combine) start t).1,
       actProj j (traceOf world (parallelProductAgentK agents ActChan actProj combine) start t).2))
    =
    (fun t =>
      (stateProj (traceOf world (agents j) start t).1,
       actProj j (traceOf world (agents j) start t).2)) := by
  let prod := parallelProductAgentK agents ActChan actProj combine
  have hInv : ∀ t,
      stateProj (Kernel.stateAt world prod start t) =
        stateProj (Kernel.stateAt world (agents j) start t) ∧
      MemEquiv (Kernel.memoryAt world prod start t j)
        (Kernel.memoryAt world (agents j) start t) := by
    intro t
    induction t with
    | zero => exact ⟨rfl, memEquiv_init⟩
    | succ t ih =>
      rcases ih with ⟨hS, hM⟩
      have hLoc := channelLocal
        (Kernel.memoryAt world prod start t j)
        (Kernel.memoryAt world (agents j) start t)
        (Kernel.stateAt world prod start t)
        (Kernel.stateAt world (agents j) start t) hM hS
      have hAct : actProj j (Kernel.actionAt world prod start t) =
          actProj j (Kernel.actionAt world (agents j) start t) := by
        change actProj j (combine (fun j' =>
          actProj j' ((agents j').act (Kernel.memoryAt world prod start t j')
            (world.percept (Kernel.stateAt world prod start t))).1)) = _
        rw [actProj_combine j]
        exact hLoc.1
      constructor
      · change stateProj (world.step (Kernel.stateAt world prod start t)
            (Kernel.actionAt world prod start t)) =
          stateProj (world.step (Kernel.stateAt world (agents j) start t)
            (Kernel.actionAt world (agents j) start t))
        rw [nonInterfering, nonInterfering, hS, hAct]
      · exact hLoc.2
  funext t
  rcases hInv t with ⟨hS, hM⟩
  have hLoc := channelLocal
    (Kernel.memoryAt world prod start t j)
    (Kernel.memoryAt world (agents j) start t)
    (Kernel.stateAt world prod start t)
    (Kernel.stateAt world (agents j) start t) hM hS
  have hAct : actProj j (Kernel.actionAt world prod start t) =
      actProj j (Kernel.actionAt world (agents j) start t) := by
    change actProj j (combine (fun j' =>
      actProj j' ((agents j').act (Kernel.memoryAt world prod start t j')
        (world.percept (Kernel.stateAt world prod start t))).1)) = _
    rw [actProj_combine j]
    exact hLoc.1
  exact Prod.ext hS hAct

structure ParallelChannelFactorization {iface : Interface} (task : Task iface)
    (constituents : UncomposedConstituents iface) : Type 1 where
  k : ℕ
  member : Fin k → constituents.ConstituentId
  ActChan : Fin k → Type
  actProj : (j : Fin k) → Kernel.Act iface → ActChan j
  combine : ((j : Fin k) → ActChan j) → Kernel.Act iface
  actProj_combine : ∀ (j : Fin k) (acts : (j : Fin k) → ActChan j),
    actProj j (combine acts) = acts j
  StateChan : Fin k → task.family.Index → Type
  stateProj : (j : Fin k) → (i : task.family.Index) →
    (task.family.world i).State → StateChan j i
  stepChan : (j : Fin k) → (i : task.family.Index) →
    StateChan j i → ActChan j → StateChan j i
  nonInterfering : ∀ (j : Fin k) (i : task.family.Index)
    (s : (task.family.world i).State) (a : Kernel.Act iface),
    stateProj j i ((task.family.world i).step s a) =
      stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (constituents.agent (member j)).Memory →
    (constituents.agent (member j)).Memory → Prop
  memEquiv_init : ∀ j : Fin k,
    MemEquiv j (constituents.agent (member j)).initial (constituents.agent (member j)).initial
  channelLocal : ∀ (j : Fin k) (i : task.family.Index)
    (m₁ m₂ : (constituents.agent (member j)).Memory)
    (s₁ s₂ : (task.family.world i).State),
    MemEquiv j m₁ m₂ →
    stateProj j i s₁ = stateProj j i s₂ →
    actProj j ((constituents.agent (member j)).act m₁
        ((task.family.world i).percept s₁)).1 =
      actProj j ((constituents.agent (member j)).act m₂
        ((task.family.world i).percept s₂)).1 ∧
    MemEquiv j ((constituents.agent (member j)).act m₁
        ((task.family.world i).percept s₁)).2
      ((constituents.agent (member j)).act m₂
        ((task.family.world i).percept s₂)).2
  GoalChan : (j : Fin k) → (i : task.family.Index) →
    (ℕ → StateChan j i × ActChan j) → Prop
  goalIff : ∀ (i : task.family.Index)
    (tr : ℕ → (task.family.world i).State × Kernel.Act iface),
    task.Goal i tr ↔
      ∀ j : Fin k, GoalChan j i (fun t => (stateProj j i (tr t).1, actProj j (tr t).2))
  constituentSolves : ∀ (j : Fin k) (i : task.family.Index),
    GoalChan j i (fun t =>
      (stateProj j i (traceOf (task.family.world i) (constituents.agent (member j))
        (task.family.start i) t).1,
       actProj j (traceOf (task.family.world i) (constituents.agent (member j))
        (task.family.start i) t).2))

def ParallelChannelFactorization.chanTrace {iface : Interface} {task : Task iface}
    {constituents : UncomposedConstituents iface}
    (split : ParallelChannelFactorization task constituents)
    (j : Fin split.k) (i : task.family.Index)
    (tr : ℕ → (task.family.world i).State × Kernel.Act iface) (t : ℕ) :
    split.StateChan j i × split.ActChan j :=
  (split.stateProj j i (tr t).1, split.actProj j (tr t).2)

def ParallelChannelFactorization.parallelProduct {iface : Interface} {task : Task iface}
    {constituents : UncomposedConstituents iface}
    (split : ParallelChannelFactorization task constituents) : Kernel.Agent iface :=
  parallelProductAgentK (fun j => constituents.agent (split.member j))
    split.ActChan split.actProj split.combine

theorem ParallelChannelFactorization.parallelProduct_meets {iface : Interface} {task : Task iface}
    {constituents : UncomposedConstituents iface}
    (split : ParallelChannelFactorization task constituents) :
    MeetsSingle task split.parallelProduct := by
  intro i
  apply (split.goalIff i _).mpr
  intro j
  have hTr := parallelProductAgentK_chanTrace_eq
    (fun j' => constituents.agent (split.member j')) split.ActChan split.actProj split.combine
    split.actProj_combine (task.family.world i) (task.family.start i) j (split.StateChan j i)
    (split.stateProj j i) (split.stepChan j i) (split.nonInterfering j i)
    (split.MemEquiv j) (split.memEquiv_init j) (split.channelLocal j i)
  exact hTr.symm ▸ split.constituentSolves j i

theorem ParallelChannelFactorization.parallelProduct_experienceFree {iface : Interface}
    {task : Task iface} {constituents : UncomposedConstituents iface}
    (split : ParallelChannelFactorization task constituents)
    (allFree : ∀ j : Fin split.k, IsExperienceFree (constituents.agent (split.member j))) :
    IsExperienceFree split.parallelProduct :=
  parallelProductAgentK_experienceFree (fun j => constituents.agent (split.member j))
    split.ActChan split.actProj split.combine allFree

def NonFactorizedOver {iface : Interface} (task : Task iface)
    (constituents : UncomposedConstituents iface) : Prop :=
  ¬ Nonempty (ParallelChannelFactorization task constituents)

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

theorem Result.refuses_frozen_le {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) {t : ℕ} (hle : t ≤ cutoff)
    (frozen : FreezesOnClass task.family (candidate.agent seed) t) : False :=
  res.refuses_frozen seed (frozen.mono hle)

theorem Result.refuses_rewardOnly {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hPerc : requirePerceiving = true) (seed : Seed)
    (blind : IsRewardOnly task.family (candidate.agent seed)) : False := by
  obtain ⟨index, hFail⟩ := res.beatsRewardOnly hPerc (candidate.agent seed) blind
  exact hFail (res.candidateMeets seed index)

theorem Result.refuses_constituent {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB) (seed : Seed) (c : constituents.ConstituentId)
    (hEq : candidate.agent seed = constituents.agent c) : False := by
  obtain ⟨index, hFail⟩ := res.constituentsFail hScope c
  rw [← hEq] at hFail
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

theorem Result.refuses_disjointUnion {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (hDecomp : DisjointUnionDecomposable task constituents) : False :=
  res.nonDecomposable hScope hDecomp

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
    (split : ParallelChannelFactorization task constituents) : False :=
  res.nonFactorized hScope ⟨split⟩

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
    (constituents : UncomposedConstituents iface) : Prop :=
  ∃ cover : family.Index → SeededAgent Seed iface,
    (∀ i, IsConstituentMixture constituents (cover i)) ∧
    (∀ i horizon, spec.minHorizon ≤ horizon →
      spec.dist.expect (fun s => spec.regret i horizon
        (traceOf (family.world i) ((cover i).agent s) (family.start i))) ≤
          spec.bound horizon)

def ExpectedRegretNonDecomposableOver {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : ExpectedRegretSpec Seed iface family)
    (constituents : UncomposedConstituents iface) : Prop :=
  ¬ ExpectedRegretDisjointUnionDecomposable spec constituents

structure ExpectedRegretParallelChannelFactorization {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : ExpectedRegretSpec Seed iface family)
    (constituents : UncomposedConstituents iface) : Type 1 where
  k : ℕ
  member : Fin k → SeededAgent Seed iface
  memberMix : ∀ j : Fin k, IsConstituentMixture constituents (member j)
  ActChan : Fin k → Type
  actProj : (j : Fin k) → Kernel.Act iface → ActChan j
  combine : ((j : Fin k) → ActChan j) → Kernel.Act iface
  actProj_combine : ∀ (j : Fin k) (acts : (j : Fin k) → ActChan j),
    actProj j (combine acts) = acts j
  StateChan : Fin k → family.Index → Type
  stateProj : (j : Fin k) → (i : family.Index) → (family.world i).State → StateChan j i
  stepChan : (j : Fin k) → (i : family.Index) → StateChan j i → ActChan j → StateChan j i
  nonInterfering : ∀ (j : Fin k) (i : family.Index)
    (s : (family.world i).State) (a : Kernel.Act iface),
    stateProj j i ((family.world i).step s a) =
      stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (seed : Seed) →
    ((member j).agent seed).Memory → ((member j).agent seed).Memory → Prop
  memEquiv_init : ∀ (j : Fin k) (seed : Seed),
    MemEquiv j seed ((member j).agent seed).initial ((member j).agent seed).initial
  channelLocal : ∀ (j : Fin k) (seed : Seed) (i : family.Index)
    (m₁ m₂ : ((member j).agent seed).Memory) (s₁ s₂ : (family.world i).State),
    MemEquiv j seed m₁ m₂ →
    stateProj j i s₁ = stateProj j i s₂ →
    actProj j (((member j).agent seed).act m₁ ((family.world i).percept s₁)).1 =
      actProj j (((member j).agent seed).act m₂ ((family.world i).percept s₂)).1 ∧
    MemEquiv j seed (((member j).agent seed).act m₁ ((family.world i).percept s₁)).2
      (((member j).agent seed).act m₂ ((family.world i).percept s₂)).2
  regretChan : (j : Fin k) → (i : family.Index) → ℕ →
    (ℕ → StateChan j i × ActChan j) → ℚ
  regretLeSum : ∀ (i : family.Index) (horizon : ℕ)
    (tr : ℕ → (family.world i).State × Kernel.Act iface),
    spec.regret i horizon tr ≤
      finSum (fun j => regretChan j i horizon
        (fun t => (stateProj j i (tr t).1, actProj j (tr t).2)))
  jointExpectBound : ∀ (i : family.Index) (horizon : ℕ), spec.minHorizon ≤ horizon →
    spec.dist.expect (fun seed => finSum (fun j => regretChan j i horizon
      (fun t =>
        (stateProj j i (traceOf (family.world i) ((member j).agent seed) (family.start i) t).1,
         actProj j (traceOf (family.world i) ((member j).agent seed) (family.start i) t).2)))) ≤
      spec.bound horizon

def ExpectedRegretParallelChannelFactorization.chanTrace {Seed : Type} {iface : Interface}
    {family : WorldClass iface} {spec : ExpectedRegretSpec Seed iface family}
    {constituents : UncomposedConstituents iface}
    (split : ExpectedRegretParallelChannelFactorization spec constituents)
    (j : Fin split.k) (i : family.Index)
    (tr : ℕ → (family.world i).State × Kernel.Act iface) (t : ℕ) :
    split.StateChan j i × split.ActChan j :=
  (split.stateProj j i (tr t).1, split.actProj j (tr t).2)

def ExpectedRegretParallelChannelFactorization.parallelProduct {Seed : Type} {iface : Interface}
    {family : WorldClass iface} {spec : ExpectedRegretSpec Seed iface family}
    {constituents : UncomposedConstituents iface}
    (split : ExpectedRegretParallelChannelFactorization spec constituents) :
    SeededAgent Seed iface :=
  seededParallelProductK split.member split.ActChan split.actProj split.combine

theorem ExpectedRegretParallelChannelFactorization.parallelProduct_meets {Seed : Type}
    {iface : Interface} {family : WorldClass iface} {spec : ExpectedRegretSpec Seed iface family}
    {constituents : UncomposedConstituents iface}
    (split : ExpectedRegretParallelChannelFactorization spec constituents) :
    MeetsExpectedRegret spec split.parallelProduct := by
  intro i horizon hMin
  have hPoint : ∀ seed,
      spec.regret i horizon
          (traceOf (family.world i) (split.parallelProduct.agent seed) (family.start i)) ≤
        finSum (fun j => split.regretChan j i horizon
          (fun t =>
            (split.stateProj j i (traceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t).1,
             split.actProj j (traceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t).2))) := by
    intro seed
    have hLe := split.regretLeSum i horizon
      (traceOf (family.world i) (split.parallelProduct.agent seed) (family.start i))
    have hEq :
        finSum (fun j => split.regretChan j i horizon
          (fun t =>
            (split.stateProj j i (traceOf (family.world i) (split.parallelProduct.agent seed)
              (family.start i) t).1,
             split.actProj j (traceOf (family.world i) (split.parallelProduct.agent seed)
              (family.start i) t).2))) =
        finSum (fun j => split.regretChan j i horizon
          (fun t =>
            (split.stateProj j i (traceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t).1,
             split.actProj j (traceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t).2))) := by
      refine finSum_congr fun j => congrArg (split.regretChan j i horizon) ?_
      exact parallelProductAgentK_chanTrace_eq
        (fun j' => (split.member j').agent seed) split.ActChan split.actProj split.combine
        split.actProj_combine (family.world i) (family.start i) j (split.StateChan j i)
        (split.stateProj j i) (split.stepChan j i) (split.nonInterfering j i)
        (split.MemEquiv j seed) (split.memEquiv_init j seed) (split.channelLocal j seed i)
    rwa [hEq] at hLe
  exact le_trans (spec.dist.mono _ _ hPoint) (split.jointExpectBound i horizon hMin)

theorem ExpectedRegretParallelChannelFactorization.parallelProduct_experienceFree {Seed : Type}
    {iface : Interface} {family : WorldClass iface} {spec : ExpectedRegretSpec Seed iface family}
    {constituents : UncomposedConstituents iface}
    (split : ExpectedRegretParallelChannelFactorization spec constituents)
    (allFree : ∀ c : constituents.ConstituentId, IsExperienceFree (constituents.agent c)) :
    ∀ seed, IsExperienceFree (split.parallelProduct.agent seed) := fun seed =>
  parallelProductAgentK_experienceFree (fun j => (split.member j).agent seed)
    split.ActChan split.actProj split.combine fun j => by
      obtain ⟨c, hEq⟩ := split.memberMix j seed
      rw [hEq]
      exact allFree c

def ExpectedRegretNonFactorizedOver {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : ExpectedRegretSpec Seed iface family)
    (constituents : UncomposedConstituents iface) : Prop :=
  ¬ Nonempty (ExpectedRegretParallelChannelFactorization spec constituents)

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
    (∀ seed, FreezesOnClass family (rival.agent seed) cutoff) →
      ¬ MeetsExpectedRegret spec rival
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

theorem StochasticExpectedRegretResult.refuses_frozen_le {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t : ℕ} (hle : t ≤ cutoff)
    (frozen : ∀ seed, FreezesOnClass family (candidate.agent seed) t) : False :=
  res.refuses_frozen fun seed => (frozen seed).mono hle

theorem StochasticExpectedRegretResult.refuses_rewardOnly {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPerc : requirePerceiving = true)
    (blind : ∀ seed, IsRewardOnly family (candidate.agent seed)) : False :=
  res.beatsRewardOnly hPerc candidate blind res.candidateMeets

theorem StochasticExpectedRegretResult.refuses_constituent {Seed : Type} {iface : Interface}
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
    (hMix : IsConstituentMixture constituents candidate) : False :=
  res.constituentsFail hScope candidate hMix res.candidateMeets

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

theorem StochasticExpectedRegretResult.refuses_disjointUnion {Seed : Type} {iface : Interface}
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
    (hDecomp : ExpectedRegretDisjointUnionDecomposable spec constituents) : False :=
  res.nonDecomposable hScope hDecomp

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
    (split : ExpectedRegretParallelChannelFactorization spec constituents) : False :=
  res.nonFactorized hScope ⟨split⟩

def HighProbDisjointUnionDecomposable {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : HighProbSpec Seed iface family)
    (constituents : UncomposedConstituents iface) : Prop :=
  ∃ cover : family.Index → SeededAgent Seed iface,
    (∀ i, IsConstituentMixture constituents (cover i)) ∧
    (∀ δ : ℚ, 0 < δ → δ < 1 → ∀ i,
      spec.measure.SmallFailure δ fun s =>
        ¬ spec.GoalAt δ i (traceOf (family.world i) ((cover i).agent s) (family.start i)))

def HighProbNonDecomposableOver {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : HighProbSpec Seed iface family)
    (constituents : UncomposedConstituents iface) : Prop :=
  ¬ HighProbDisjointUnionDecomposable spec constituents

structure HighProbParallelChannelFactorization {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : HighProbSpec Seed iface family)
    (constituents : UncomposedConstituents iface) : Type 1 where
  k : ℕ
  member : Fin k → SeededAgent Seed iface
  memberMix : ∀ j : Fin k, IsConstituentMixture constituents (member j)
  ActChan : Fin k → Type
  actProj : (j : Fin k) → Kernel.Act iface → ActChan j
  combine : ((j : Fin k) → ActChan j) → Kernel.Act iface
  actProj_combine : ∀ (j : Fin k) (acts : (j : Fin k) → ActChan j),
    actProj j (combine acts) = acts j
  StateChan : Fin k → family.Index → Type
  stateProj : (j : Fin k) → (i : family.Index) → (family.world i).State → StateChan j i
  stepChan : (j : Fin k) → (i : family.Index) → StateChan j i → ActChan j → StateChan j i
  nonInterfering : ∀ (j : Fin k) (i : family.Index)
    (s : (family.world i).State) (a : Kernel.Act iface),
    stateProj j i ((family.world i).step s a) =
      stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (seed : Seed) →
    ((member j).agent seed).Memory → ((member j).agent seed).Memory → Prop
  memEquiv_init : ∀ (j : Fin k) (seed : Seed),
    MemEquiv j seed ((member j).agent seed).initial ((member j).agent seed).initial
  channelLocal : ∀ (j : Fin k) (seed : Seed) (i : family.Index)
    (m₁ m₂ : ((member j).agent seed).Memory) (s₁ s₂ : (family.world i).State),
    MemEquiv j seed m₁ m₂ →
    stateProj j i s₁ = stateProj j i s₂ →
    actProj j (((member j).agent seed).act m₁ ((family.world i).percept s₁)).1 =
      actProj j (((member j).agent seed).act m₂ ((family.world i).percept s₂)).1 ∧
    MemEquiv j seed (((member j).agent seed).act m₁ ((family.world i).percept s₁)).2
      (((member j).agent seed).act m₂ ((family.world i).percept s₂)).2
  GoalChan : (j : Fin k) → ℚ → (i : family.Index) →
    (ℕ → StateChan j i × ActChan j) → Prop
  goalIff : ∀ (δ : ℚ), 0 < δ → δ < 1 → ∀ (i : family.Index)
    (tr : ℕ → (family.world i).State × Kernel.Act iface),
    spec.GoalAt δ i tr ↔
      ∀ j : Fin k, GoalChan j δ i (fun t => (stateProj j i (tr t).1, actProj j (tr t).2))
  jointSmallFailure : ∀ (δ : ℚ), 0 < δ → δ < 1 → ∀ (i : family.Index),
    spec.measure.SmallFailure δ fun seed =>
      ∃ j : Fin k, ¬ GoalChan j δ i (fun t =>
        (stateProj j i (traceOf (family.world i) ((member j).agent seed) (family.start i) t).1,
         actProj j (traceOf (family.world i) ((member j).agent seed) (family.start i) t).2))

def HighProbParallelChannelFactorization.chanTrace {Seed : Type} {iface : Interface}
    {family : WorldClass iface} {spec : HighProbSpec Seed iface family}
    {constituents : UncomposedConstituents iface}
    (split : HighProbParallelChannelFactorization spec constituents)
    (j : Fin split.k) (i : family.Index)
    (tr : ℕ → (family.world i).State × Kernel.Act iface) (t : ℕ) :
    split.StateChan j i × split.ActChan j :=
  (split.stateProj j i (tr t).1, split.actProj j (tr t).2)

def HighProbParallelChannelFactorization.parallelProduct {Seed : Type} {iface : Interface}
    {family : WorldClass iface} {spec : HighProbSpec Seed iface family}
    {constituents : UncomposedConstituents iface}
    (split : HighProbParallelChannelFactorization spec constituents) :
    SeededAgent Seed iface :=
  seededParallelProductK split.member split.ActChan split.actProj split.combine

theorem HighProbParallelChannelFactorization.parallelProduct_meets {Seed : Type}
    {iface : Interface} {family : WorldClass iface} {spec : HighProbSpec Seed iface family}
    {constituents : UncomposedConstituents iface}
    (split : HighProbParallelChannelFactorization spec constituents) :
    MeetsHighProb spec split.parallelProduct := by
  intro δ hPos hLt1 i
  refine spec.measure.mono δ _ _ (fun seed hNotGoal => ?_) (split.jointSmallFailure δ hPos hLt1 i)
  apply Classical.byContradiction
  intro hNone
  apply hNotGoal
  apply (split.goalIff δ hPos hLt1 i _).mpr
  intro j
  have hMem : split.GoalChan j δ i
      (fun t =>
        (split.stateProj j i (traceOf (family.world i) ((split.member j).agent seed)
          (family.start i) t).1,
         split.actProj j (traceOf (family.world i) ((split.member j).agent seed)
          (family.start i) t).2)) :=
    Classical.byContradiction fun hFail => hNone ⟨j, hFail⟩
  have hTr := parallelProductAgentK_chanTrace_eq
    (fun j' => (split.member j').agent seed) split.ActChan split.actProj split.combine
    split.actProj_combine (family.world i) (family.start i) j (split.StateChan j i)
    (split.stateProj j i) (split.stepChan j i) (split.nonInterfering j i)
    (split.MemEquiv j seed) (split.memEquiv_init j seed) (split.channelLocal j seed i)
  exact hTr.symm ▸ hMem

theorem HighProbParallelChannelFactorization.parallelProduct_experienceFree {Seed : Type}
    {iface : Interface} {family : WorldClass iface} {spec : HighProbSpec Seed iface family}
    {constituents : UncomposedConstituents iface}
    (split : HighProbParallelChannelFactorization spec constituents)
    (allFree : ∀ c : constituents.ConstituentId, IsExperienceFree (constituents.agent c)) :
    ∀ seed, IsExperienceFree (split.parallelProduct.agent seed) := fun seed =>
  parallelProductAgentK_experienceFree (fun j => (split.member j).agent seed)
    split.ActChan split.actProj split.combine fun j => by
      obtain ⟨c, hEq⟩ := split.memberMix j seed
      rw [hEq]
      exact allFree c

def HighProbNonFactorizedOver {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : HighProbSpec Seed iface family)
    (constituents : UncomposedConstituents iface) : Prop :=
  ¬ Nonempty (HighProbParallelChannelFactorization spec constituents)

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

theorem StochasticHighProbResult.refuses_frozen_le {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff horizon
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t : ℕ} (hle : t ≤ cutoff)
    (frozen : ∀ seed, FreezesOnClass family (candidate.agent seed) t) : False :=
  res.refuses_frozen fun seed => (frozen seed).mono hle

theorem StochasticHighProbResult.refuses_rewardOnly {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff horizon
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPerc : requirePerceiving = true)
    (blind : ∀ seed, IsRewardOnly family (candidate.agent seed)) : False :=
  res.beatsRewardOnly hPerc candidate blind res.candidateMeets

theorem StochasticHighProbResult.refuses_constituent {Seed : Type} {iface : Interface}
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
    (hMix : IsConstituentMixture constituents candidate) : False :=
  res.constituentsFail hScope candidate hMix res.candidateMeets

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

theorem StochasticHighProbResult.refuses_disjointUnion {Seed : Type} {iface : Interface}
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
    (hDecomp : HighProbDisjointUnionDecomposable spec constituents) : False :=
  res.nonDecomposable hScope hDecomp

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
    (split : HighProbParallelChannelFactorization spec constituents) : False :=
  res.nonFactorized hScope ⟨split⟩

structure PolyTask (piface : PolyInterface) where
  family : PolyWorldClass piface
  Goal : (index : family.Index) →
    (ℕ → (family.world index).State × PolyAction piface) → Prop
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
  ∃ index, ¬ task.Goal index
    (polyTraceOf (task.family.world index) rival (task.family.start index))

def PolyDisjointUnionDecomposable {piface : PolyInterface} (task : PolyTask piface)
    (constituents : PolyUncomposedConstituents piface) : Prop :=
  ∃ cover : task.family.Index → constituents.ConstituentId,
    ∀ i, task.Goal i (polyTraceOf (task.family.world i) (constituents.agent (cover i))
      (task.family.start i))

def PolyNonDecomposableOver {piface : PolyInterface} (task : PolyTask piface)
    (constituents : PolyUncomposedConstituents piface) : Prop :=
  ¬ PolyDisjointUnionDecomposable task constituents

def parallelProductPolyAgentK {piface : PolyInterface} {k : ℕ}
    (agents : (j : Fin k) → PolyAgent piface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → PolyAction piface → ActChan j)
    (combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface)
    (combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
      (∀ j, ∃ a : PolyAction piface, PolyAction.Legal mask a ∧ actProj j a = acts j) →
      PolyAction.Legal mask (combine mask acts)) :
    PolyAgent piface where
  Memory := (j : Fin k) → (agents j).Memory
  initial := fun j => (agents j).initial
  act mem percept :=
    (combine percept.available (fun j => actProj j ((agents j).act (mem j) percept).1),
      fun j => ((agents j).act (mem j) percept).2)
  legal mem percept :=
    combineLegal percept.available _ fun j =>
      ⟨((agents j).act (mem j) percept).1, (agents j).legal (mem j) percept, rfl⟩

theorem parallelProductPolyAgentK_experienceFree {piface : PolyInterface} {k : ℕ}
    (agents : (j : Fin k) → PolyAgent piface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → PolyAction piface → ActChan j)
    (combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface)
    (combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
      (∀ j, ∃ a : PolyAction piface, PolyAction.Legal mask a ∧ actProj j a = acts j) →
      PolyAction.Legal mask (combine mask acts))
    (allFree : ∀ j : Fin k, PolyExperienceFree (agents j)) :
    PolyExperienceFree (parallelProductPolyAgentK agents ActChan actProj combine combineLegal) := by
  let adv : (j : Fin k) → (agents j).Memory → (agents j).Memory :=
    fun j => Classical.choose (allFree j)
  refine ⟨fun mem j => adv j (mem j), fun mem percept => ?_⟩
  funext j
  exact Classical.choose_spec (allFree j) (mem j) percept

theorem parallelProductPolyAgentK_chanTrace_eq {piface : PolyInterface} {k : ℕ}
    (agents : (j : Fin k) → PolyAgent piface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → PolyAction piface → ActChan j)
    (combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface)
    (combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
      (∀ j, ∃ a : PolyAction piface, PolyAction.Legal mask a ∧ actProj j a = acts j) →
      PolyAction.Legal mask (combine mask acts))
    (world : PolyWorld piface) (start : world.State)
    (actProj_combine : ∀ (s : world.State) (j : Fin k) (acts : (j : Fin k) → ActChan j),
      (∀ j', ∃ a : PolyAction piface,
        PolyAction.Legal (world.percept s).available a ∧ actProj j' a = acts j') →
      actProj j (combine (world.percept s).available acts) = acts j)
    (j : Fin k)
    (StateChan : Type)
    (stateProj : world.State → StateChan)
    (stepChan : StateChan → ActChan j → StateChan)
    (nonInterfering : ∀ s a, stateProj (world.step s a) = stepChan (stateProj s) (actProj j a))
    (MemEquiv : (agents j).Memory → (agents j).Memory → Prop)
    (memEquiv_init : MemEquiv (agents j).initial (agents j).initial)
    (channelLocal : ∀ m₁ m₂ s₁ s₂,
      MemEquiv m₁ m₂ → stateProj s₁ = stateProj s₂ →
      actProj j ((agents j).act m₁ (world.percept s₁)).1 =
        actProj j ((agents j).act m₂ (world.percept s₂)).1 ∧
      MemEquiv ((agents j).act m₁ (world.percept s₁)).2
        ((agents j).act m₂ (world.percept s₂)).2) :
    (fun t =>
      (stateProj (polyTraceOf world
          (parallelProductPolyAgentK agents ActChan actProj combine combineLegal) start t).1,
       actProj j (polyTraceOf world
          (parallelProductPolyAgentK agents ActChan actProj combine combineLegal) start t).2))
    =
    (fun t =>
      (stateProj (polyTraceOf world (agents j) start t).1,
       actProj j (polyTraceOf world (agents j) start t).2)) := by
  let prod := parallelProductPolyAgentK agents ActChan actProj combine combineLegal
  have hInv : ∀ t,
      stateProj (PolyKernel.stateAt world prod start t) =
        stateProj (PolyKernel.stateAt world (agents j) start t) ∧
      MemEquiv (PolyKernel.memoryAt world prod start t j)
        (PolyKernel.memoryAt world (agents j) start t) := by
    intro t
    induction t with
    | zero => exact ⟨rfl, memEquiv_init⟩
    | succ t ih =>
      rcases ih with ⟨hS, hM⟩
      have hLoc := channelLocal
        (PolyKernel.memoryAt world prod start t j)
        (PolyKernel.memoryAt world (agents j) start t)
        (PolyKernel.stateAt world prod start t)
        (PolyKernel.stateAt world (agents j) start t) hM hS
      have hAct : actProj j (PolyKernel.actionAt world prod start t) =
          actProj j (PolyKernel.actionAt world (agents j) start t) := by
        change actProj j (combine (world.percept (PolyKernel.stateAt world prod start t)).available
          (fun j' => actProj j' ((agents j').act (PolyKernel.memoryAt world prod start t j')
            (world.percept (PolyKernel.stateAt world prod start t))).1)) = _
        rw [actProj_combine (PolyKernel.stateAt world prod start t) j _ fun j' =>
          ⟨((agents j').act (PolyKernel.memoryAt world prod start t j')
            (world.percept (PolyKernel.stateAt world prod start t))).1,
            (agents j').legal _ _, rfl⟩]
        exact hLoc.1
      constructor
      · change stateProj (world.step (PolyKernel.stateAt world prod start t)
            (PolyKernel.actionAt world prod start t)) =
          stateProj (world.step (PolyKernel.stateAt world (agents j) start t)
            (PolyKernel.actionAt world (agents j) start t))
        rw [nonInterfering, nonInterfering, hS, hAct]
      · exact hLoc.2
  funext t
  rcases hInv t with ⟨hS, hM⟩
  have hLoc := channelLocal
    (PolyKernel.memoryAt world prod start t j)
    (PolyKernel.memoryAt world (agents j) start t)
    (PolyKernel.stateAt world prod start t)
    (PolyKernel.stateAt world (agents j) start t) hM hS
  have hAct : actProj j (PolyKernel.actionAt world prod start t) =
      actProj j (PolyKernel.actionAt world (agents j) start t) := by
    change actProj j (combine (world.percept (PolyKernel.stateAt world prod start t)).available
      (fun j' => actProj j' ((agents j').act (PolyKernel.memoryAt world prod start t j')
        (world.percept (PolyKernel.stateAt world prod start t))).1)) = _
    rw [actProj_combine (PolyKernel.stateAt world prod start t) j _ fun j' =>
      ⟨((agents j').act (PolyKernel.memoryAt world prod start t j')
        (world.percept (PolyKernel.stateAt world prod start t))).1,
        (agents j').legal _ _, rfl⟩]
    exact hLoc.1
  exact Prod.ext hS hAct

structure PolyParallelChannelFactorization {piface : PolyInterface} (task : PolyTask piface)
    (constituents : PolyUncomposedConstituents piface) : Type 1 where
  k : ℕ
  member : Fin k → constituents.ConstituentId
  ActChan : Fin k → Type
  actProj : (j : Fin k) → PolyAction piface → ActChan j
  combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface
  combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
    (∀ j, ∃ a : PolyAction piface, PolyAction.Legal mask a ∧ actProj j a = acts j) →
    PolyAction.Legal mask (combine mask acts)
  actProj_combine : ∀ (i : task.family.Index) (s : (task.family.world i).State) (j : Fin k)
    (acts : (j : Fin k) → ActChan j),
    (∀ j', ∃ a : PolyAction piface,
      PolyAction.Legal ((task.family.world i).percept s).available a ∧
        actProj j' a = acts j') →
    actProj j (combine ((task.family.world i).percept s).available acts) = acts j
  StateChan : Fin k → task.family.Index → Type
  stateProj : (j : Fin k) → (i : task.family.Index) →
    (task.family.world i).State → StateChan j i
  stepChan : (j : Fin k) → (i : task.family.Index) →
    StateChan j i → ActChan j → StateChan j i
  nonInterfering : ∀ (j : Fin k) (i : task.family.Index)
    (s : (task.family.world i).State) (a : PolyAction piface),
    stateProj j i ((task.family.world i).step s a) =
      stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (constituents.agent (member j)).Memory →
    (constituents.agent (member j)).Memory → Prop
  memEquiv_init : ∀ j : Fin k,
    MemEquiv j (constituents.agent (member j)).initial (constituents.agent (member j)).initial
  channelLocal : ∀ (j : Fin k) (i : task.family.Index)
    (m₁ m₂ : (constituents.agent (member j)).Memory)
    (s₁ s₂ : (task.family.world i).State),
    MemEquiv j m₁ m₂ →
    stateProj j i s₁ = stateProj j i s₂ →
    actProj j ((constituents.agent (member j)).act m₁
        ((task.family.world i).percept s₁)).1 =
      actProj j ((constituents.agent (member j)).act m₂
        ((task.family.world i).percept s₂)).1 ∧
    MemEquiv j ((constituents.agent (member j)).act m₁
        ((task.family.world i).percept s₁)).2
      ((constituents.agent (member j)).act m₂
        ((task.family.world i).percept s₂)).2
  GoalChan : (j : Fin k) → (i : task.family.Index) →
    (ℕ → StateChan j i × ActChan j) → Prop
  goalIff : ∀ (i : task.family.Index)
    (tr : ℕ → (task.family.world i).State × PolyAction piface),
    task.Goal i tr ↔
      ∀ j : Fin k, GoalChan j i (fun t => (stateProj j i (tr t).1, actProj j (tr t).2))
  constituentSolves : ∀ (j : Fin k) (i : task.family.Index),
    GoalChan j i (fun t =>
      (stateProj j i (polyTraceOf (task.family.world i) (constituents.agent (member j))
        (task.family.start i) t).1,
       actProj j (polyTraceOf (task.family.world i) (constituents.agent (member j))
        (task.family.start i) t).2))

def PolyParallelChannelFactorization.chanTrace {piface : PolyInterface} {task : PolyTask piface}
    {constituents : PolyUncomposedConstituents piface}
    (split : PolyParallelChannelFactorization task constituents)
    (j : Fin split.k) (i : task.family.Index)
    (tr : ℕ → (task.family.world i).State × PolyAction piface) (t : ℕ) :
    split.StateChan j i × split.ActChan j :=
  (split.stateProj j i (tr t).1, split.actProj j (tr t).2)

def PolyParallelChannelFactorization.parallelProduct {piface : PolyInterface}
    {task : PolyTask piface} {constituents : PolyUncomposedConstituents piface}
    (split : PolyParallelChannelFactorization task constituents) : PolyAgent piface :=
  parallelProductPolyAgentK (fun j => constituents.agent (split.member j))
    split.ActChan split.actProj split.combine split.combineLegal

theorem PolyParallelChannelFactorization.parallelProduct_meets {piface : PolyInterface}
    {task : PolyTask piface} {constituents : PolyUncomposedConstituents piface}
    (split : PolyParallelChannelFactorization task constituents) :
    PolyMeetsSingle task split.parallelProduct := by
  intro i
  apply (split.goalIff i _).mpr
  intro j
  have hTr := parallelProductPolyAgentK_chanTrace_eq
    (fun j' => constituents.agent (split.member j')) split.ActChan split.actProj split.combine
    split.combineLegal (task.family.world i) (task.family.start i) (split.actProj_combine i) j
    (split.StateChan j i) (split.stateProj j i) (split.stepChan j i) (split.nonInterfering j i)
    (split.MemEquiv j) (split.memEquiv_init j) (split.channelLocal j i)
  exact hTr.symm ▸ split.constituentSolves j i

theorem PolyParallelChannelFactorization.parallelProduct_experienceFree {piface : PolyInterface}
    {task : PolyTask piface} {constituents : PolyUncomposedConstituents piface}
    (split : PolyParallelChannelFactorization task constituents)
    (allFree : ∀ j : Fin split.k, PolyExperienceFree (constituents.agent (split.member j))) :
    PolyExperienceFree split.parallelProduct :=
  parallelProductPolyAgentK_experienceFree (fun j => constituents.agent (split.member j))
    split.ActChan split.actProj split.combine split.combineLegal allFree

def PolyNonFactorizedOver {piface : PolyInterface} (task : PolyTask piface)
    (constituents : PolyUncomposedConstituents piface) : Prop :=
  ¬ Nonempty (PolyParallelChannelFactorization task constituents)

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

theorem PolyResult.refuses_frozen_le {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) {t : ℕ} (hle : t ≤ cutoff)
    (frozen : PolyFreezesOnClass task.family (candidate.agent seed) t) : False :=
  res.refuses_frozen seed (frozen.mono hle)

theorem PolyResult.refuses_rewardOnly {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hPerc : requirePerceiving = true) (seed : Seed)
    (blind : PolyRunsAsRewardOnly task.family (candidate.agent seed)) : False := by
  obtain ⟨index, hFail⟩ := res.beatsRewardOnly hPerc (candidate.agent seed) blind
  exact hFail (res.candidateMeets seed index)

theorem PolyResult.refuses_constituent {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB) (seed : Seed) (c : constituents.ConstituentId)
    (hEq : candidate.agent seed = constituents.agent c) : False := by
  obtain ⟨index, hFail⟩ := res.constituentsFail hScope c
  rw [← hEq] at hFail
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

theorem PolyResult.refuses_disjointUnion {Seed : Type} [Nonempty Seed]
    {piface : PolyInterface} {scope : Frame2Scope} {task : PolyTask piface}
    {Within : PolyAgent piface → Prop} {cutoff horizon : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff horizon requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (hDecomp : PolyDisjointUnionDecomposable task constituents) : False :=
  res.nonDecomposable hScope hDecomp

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
    (split : PolyParallelChannelFactorization task constituents) : False :=
  res.nonFactorized hScope ⟨split⟩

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
  Goal _ tr := (tr 5).1.2 = true
  sameWorld first second hw _ trace holds := by
    have hEq := twoPhaseSwitch_index_eq quiet hit hw
    subst hEq
    exact holds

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

private theorem compConstituents_traces_ne {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface) :
    traceOf (twoPhaseSwitchWorld quiet hit true) ((compConstituents two).agent false) (0, false) ≠
      traceOf (twoPhaseSwitchWorld quiet hit true) ((compConstituents two).agent true)
        (0, false) := by
  intro hEq
  have hVal := congrArg (fun tr => (tr 0).2.val) hEq
  simp [compConstituents, traceOf, Kernel.actionAt, Kernel.memoryAt, Kernel.perceptAt,
    Kernel.stateAt, Kernel.loop, constActionAgent, oneShotFlipAgent, bitAct] at hVal

theorem inhabited_compositional {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2))
      (candidate : SeededAgent Unit iface)
      (c₀ c₁ : constituents.ConstituentId),
      Result .compositional (twoPhaseHitTask quiet hit) (fun a => MemoryWithin a 2) 2 6 false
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
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      wired := fun _ => solver0
      within := fun _ _ => hSolverMem }
  let candidate : SeededAgent Unit iface :=
    { agent := fun _ => twoBitSwitchLearner two isHit }
  refine ⟨publicSolvers, constituents, naiveWiring, candidate, false, true,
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
      constituentsFail := fun _ c => ⟨true, compConstituents_fail_true two quiet hit c⟩
      naiveWiringFails := fun _ _ _ => ⟨true, compConstituents_fail_true two quiet hit false⟩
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

private theorem seededUnit_eq {iface : Interface} (rival : SeededAgent Unit iface) :
    rival = ⟨fun _ => rival.agent ()⟩ := by
  cases rival
  rfl

def unitFailureMeasure : FailureMeasure Unit where
  SmallFailure _ Bad := ¬ Bad ()
  mono _ _ _ hSub hB hA := hB (hSub () hA)
  empty_small _ _ hFalse := hFalse
  univ_not_small _ _ hNotTrue := hNotTrue trivial

private theorem half_bounds : (0 : ℚ) < (1 : ℚ) / 2 ∧ (1 : ℚ) / 2 < 1 := by
  have hTwoPos : (0 : ℚ) < 2 := by
    have h01 : (0 : ℚ) < 1 := zero_lt_one
    have hSum := add_pos h01 h01
    rwa [one_add_one_eq_two] at hSum
  have hOneLtTwo : (1 : ℚ) < 2 := by
    have hSum := lt_add_of_pos_right (1 : ℚ) zero_lt_one
    rwa [one_add_one_eq_two] at hSum
  refine ⟨div_pos zero_lt_one hTwoPos, ?_⟩
  rcases lt_or_ge ((1 : ℚ) / 2) 1 with hLt | hGe
  · exact hLt
  · exfalso
    have hMul := mul_le_mul_of_nonneg_right hGe (le_of_lt hTwoPos)
    rw [div_mul_cancel₀ (1 : ℚ) (ne_of_gt hTwoPos), one_mul] at hMul
    exact not_lt_of_ge hMul hOneLtTwo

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
    ⟨unitFailureMeasure, fun _ => (twoPhaseHitTask quiet hit).Goal,
      fun _ => (twoPhaseHitTask quiet hit).sameWorld⟩
  obtain ⟨hHalfPos, hHalfLtOne⟩ := half_bounds
  have hLift : ∀ rival, DeterministicFails (twoPhaseHitTask quiet hit) rival →
      FailsHighProb spec rival := fun rival ⟨index, hFail⟩ =>
    ⟨(1 : ℚ) / 2, hHalfPos, hHalfLtOne, index, hFail⟩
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

theorem inhabited_highProb_compositional {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : HighProbSpec Unit iface (twoPhaseSwitchClass quiet hit))
      (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2))
      (candidate : SeededAgent Unit iface)
      (c₀ c₁ : constituents.ConstituentId),
      StochasticHighProbResult .compositional (twoPhaseSwitchClass quiet hit) spec
        (fun a => MemoryWithin a 2) 2 6 false publicSolvers constituents naiveWiring candidate ∧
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
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      wired := fun _ => solver0
      within := fun _ _ => hSolverMem }
  let candidate : SeededAgent Unit iface :=
    { agent := fun _ => twoBitSwitchLearner two isHit }
  let spec : HighProbSpec Unit iface (twoPhaseSwitchClass quiet hit) :=
    ⟨unitFailureMeasure, fun _ => (twoPhaseHitTask quiet hit).Goal,
      fun _ => (twoPhaseHitTask quiet hit).sameWorld⟩
  obtain ⟨hHalfPos, hHalfLtOne⟩ := half_bounds
  have hLift : ∀ rival, DeterministicFails (twoPhaseHitTask quiet hit) rival →
      FailsHighProb spec rival := fun rival ⟨index, hFail⟩ =>
    ⟨(1 : ℚ) / 2, hHalfPos, hHalfLtOne, index, hFail⟩
  have hLiftSeeded : ∀ rival : SeededAgent Unit iface,
      DeterministicFails (twoPhaseHitTask quiet hit) (rival.agent ()) →
      ¬ MeetsHighProb spec rival := fun rival hFail => by
    rw [seededUnit_eq rival]
    exact failsHighProb_not_meets_const spec (rival.agent ()) (hLift (rival.agent ()) hFail)
  have hDetMeets : DeterministicMeets (twoPhaseHitTask quiet hit) candidate := fun _ secret => by
    cases secret <;>
      simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
        twoPhaseSwitchClass, twoPhaseSwitchWorld, candidate, twoBitSwitchLearner,
        bitAct, quietFalse, hitTrue]
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate, false, true,
    { beforeHorizon := by decide
      candidateMeets := deterministic_implies_highProb (twoPhaseHitTask quiet hit)
        unitFailureMeasure candidate hDetMeets
      candidateWithin := fun _ => twoBitSwitchLearner_memory two isHit
      beatsExperienceFree := fun rival free =>
        hLiftSeeded rival (twoPhaseHitTask_freezes_fails quiet hit (rival.agent ())
          ((free ()).freezesOnClass (twoPhaseSwitchClass quiet hit) 2))
      beatsReactive := fun rival react =>
        hLiftSeeded rival (twoPhaseHitTask_reactive_fails quiet hit (rival.agent ()) (react ()))
      beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
      beatsStopsLearning := fun rival _ frozen =>
        hLiftSeeded rival (twoPhaseHitTask_freezes_fails quiet hit (rival.agent ()) (frozen ()))
      beatsPublicSolver := fun rival hPub => by
        obtain ⟨_, _, hEq⟩ := hPub ()
        exact hLiftSeeded rival (hEq ▸ ⟨true, compConstituents_fail_true two quiet hit false⟩)
      constituentsNonempty := fun _ => ⟨false⟩
      constituentsFail := fun _ rival hMix => by
        obtain ⟨c, hEq⟩ := hMix ()
        exact hLiftSeeded rival (hEq ▸ ⟨true, compConstituents_fail_true two quiet hit c⟩)
      naiveWiringFails := fun _ rival hMix => by
        obtain ⟨_, _, hEq⟩ := hMix ()
        exact hLiftSeeded rival (hEq ▸ ⟨true, compConstituents_fail_true two quiet hit false⟩)
      nonDecomposable := fun _ ⟨cover, hMix, hSmall⟩ => by
        have hNotFail := hSmall ((1 : ℚ) / 2) hHalfPos hHalfLtOne true
        obtain ⟨c, hEq⟩ := hMix true ()
        apply hNotFail
        rw [hEq]
        exact compConstituents_fail_true two quiet hit c
      nonFactorized := fun _ ⟨split⟩ => by
        have hFree := split.parallelProduct_experienceFree (compConstituents_experienceFree two)
        exact hLiftSeeded split.parallelProduct
          (twoPhaseHitTask_freezes_fails quiet hit (split.parallelProduct.agent ())
            ((hFree ()).freezesOnClass (twoPhaseSwitchClass quiet hit) 2))
          split.parallelProduct_meets },
    compConstituents_traces_ne two quiet hit⟩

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
      regret := fun _ _ tr => if (tr 5).1.2 then 0 else 1
      minHorizon := 6
      bound := fun _ => 0
      sameWorld := fun first second hw _ _ _ => by
        have hEq := twoPhaseSwitch_index_eq quiet hit hw
        subst hEq
        rfl }
  have hLift : ∀ rival, DeterministicFails (twoPhaseHitTask quiet hit) rival →
      FailsExpectedRegret spec rival := by
    intro rival ⟨secret, hFail⟩
    refine ⟨secret, 6, le_rfl, ?_⟩
    have hFalse : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) rival (0, false) 5).2 =
        false := by
      cases hVal : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) rival (0, false) 5).2
      · rfl
      · exact False.elim (hFail hVal)
    simp [spec, traceOf, hFalse]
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
        simp [spec, unitExpectation, traceOf, hMet]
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

theorem inhabited_expectedRegret_compositional {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : ExpectedRegretSpec Unit iface (twoPhaseSwitchClass quiet hit))
      (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2))
      (candidate : SeededAgent Unit iface)
      (c₀ c₁ : constituents.ConstituentId),
      StochasticExpectedRegretResult .compositional (twoPhaseSwitchClass quiet hit) spec
        (fun a => MemoryWithin a 2) 2 6 false publicSolvers constituents naiveWiring candidate ∧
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
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      wired := fun _ => solver0
      within := fun _ _ => hSolverMem }
  let candidate : SeededAgent Unit iface :=
    { agent := fun _ => twoBitSwitchLearner two isHit }
  let spec : ExpectedRegretSpec Unit iface (twoPhaseSwitchClass quiet hit) :=
    { dist := unitExpectation
      regret := fun _ _ tr => if (tr 5).1.2 then 0 else 1
      minHorizon := 6
      bound := fun _ => 0
      sameWorld := fun first second hw _ _ _ => by
        have hEq := twoPhaseSwitch_index_eq quiet hit hw
        subst hEq
        rfl }
  have hLift : ∀ rival, DeterministicFails (twoPhaseHitTask quiet hit) rival →
      FailsExpectedRegret spec rival := by
    intro rival ⟨secret, hFail⟩
    refine ⟨secret, 6, le_rfl, ?_⟩
    have hFalse : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) rival (0, false) 5).2 =
        false := by
      cases hVal : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) rival (0, false) 5).2
      · rfl
      · exact False.elim (hFail hVal)
    simp [spec, traceOf, hFalse]
  have hLiftSeeded : ∀ rival : SeededAgent Unit iface,
      DeterministicFails (twoPhaseHitTask quiet hit) (rival.agent ()) →
      ¬ MeetsExpectedRegret spec rival := fun rival hFail => by
    rw [seededUnit_eq rival]
    exact failsExpectedRegret_not_meets_const spec (rival.agent ()) (hLift (rival.agent ()) hFail)
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate, false, true,
    { beforeHorizon := by decide
      candidateMeets := fun secret _ _ => by
        have hMet : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret)
            (candidate.agent ()) (0, false) 5).2 = true := by
          cases secret <;>
            simp [Kernel.stateAt, Kernel.loop, Kernel.interact, twoPhaseSwitchWorld,
              candidate, twoBitSwitchLearner, bitAct, quietFalse, hitTrue]
        simp [spec, unitExpectation, traceOf, hMet]
      candidateWithin := fun _ => twoBitSwitchLearner_memory two isHit
      beatsExperienceFree := fun rival free =>
        hLiftSeeded rival (twoPhaseHitTask_freezes_fails quiet hit (rival.agent ())
          ((free ()).freezesOnClass (twoPhaseSwitchClass quiet hit) 2))
      beatsReactive := fun rival react =>
        hLiftSeeded rival (twoPhaseHitTask_reactive_fails quiet hit (rival.agent ()) (react ()))
      beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
      beatsStopsLearning := fun rival _ frozen =>
        hLiftSeeded rival (twoPhaseHitTask_freezes_fails quiet hit (rival.agent ()) (frozen ()))
      beatsPublicSolver := fun rival hPub => by
        obtain ⟨_, _, hEq⟩ := hPub ()
        exact hLiftSeeded rival (hEq ▸ ⟨true, compConstituents_fail_true two quiet hit false⟩)
      constituentsNonempty := fun _ => ⟨false⟩
      constituentsFail := fun _ rival hMix => by
        obtain ⟨c, hEq⟩ := hMix ()
        exact hLiftSeeded rival (hEq ▸ ⟨true, compConstituents_fail_true two quiet hit c⟩)
      naiveWiringFails := fun _ rival hMix => by
        obtain ⟨_, _, hEq⟩ := hMix ()
        exact hLiftSeeded rival (hEq ▸ ⟨true, compConstituents_fail_true two quiet hit false⟩)
      nonDecomposable := fun _ ⟨cover, hMix, hLe⟩ => by
        have hBound := hLe true 6 le_rfl
        obtain ⟨c, hEq⟩ := hMix true ()
        have hFail := compConstituents_fail_true two quiet hit c
        have hFalse : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true)
            ((cover true).agent ()) (0, false) 5).2 = false := by
          rw [hEq]
          cases hVal : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true)
              ((compConstituents two).agent c) (0, false) 5).2
          · rfl
          · exact False.elim (hFail hVal)
        have hOneLeZero : (1 : ℚ) ≤ 0 := by
          simpa [spec, unitExpectation, traceOf, hFalse] using hBound
        exact not_le_of_gt (zero_lt_one (α := ℚ)) hOneLeZero
      nonFactorized := fun _ ⟨split⟩ => by
        have hFree := split.parallelProduct_experienceFree (compConstituents_experienceFree two)
        exact hLiftSeeded split.parallelProduct
          (twoPhaseHitTask_freezes_fails quiet hit (split.parallelProduct.agent ())
            ((hFree ()).freezesOnClass (twoPhaseSwitchClass quiet hit) 2))
          split.parallelProduct_meets },
    compConstituents_traces_ne two quiet hit⟩

theorem polyParallelChannelFactorization_inhabited :
    ∃ (piface : PolyInterface) (task : PolyTask piface)
      (constituents : PolyUncomposedConstituents piface)
      (split : PolyParallelChannelFactorization task constituents),
      piface.maxActions.word.toNat = 4 ∧
      (∀ c, PolyDeterministicFails task (constituents.agent c)) ∧
      PolyMeetsSingle task split.parallelProduct ∧
      ∃ h0 : 0 < split.k, ∃ h1 : 1 < split.k,
        (∃ a b, split.actProj ⟨0, h0⟩ a ≠ split.actProj ⟨0, h0⟩ b) ∧
        (∃ a b, split.actProj ⟨1, h1⟩ a ≠ split.actProj ⟨1, h1⟩ b) := by
  let piface : PolyInterface :=
    { maxActions := ⟨4, by decide⟩
      maxTokens := 0
      maxScalars := 0
      signalCount := 0 }
  let percept0 : PolyPercept piface :=
    { obs := ⟨[], by decide, #v[], #v[]⟩
      available := ActionMask.all piface.maxActions
      reward := .zero
      signals := #v[] }
  let world0 : PolyWorld piface :=
    { State := Bool × Bool
      step s a := (s.1 || decide (a.val / 2 = 1), s.2 || decide (a.val % 2 = 1))
      percept _ := percept0 }
  let task : PolyTask piface :=
    { family := ⟨Unit, fun _ => world0, fun _ => (false, false)⟩
      Goal _ tr := (tr 1).1.1 = true ∧ (tr 1).1.2 = true
      sameWorld first second _ _ _ h := by
        cases first
        cases second
        exact h }
  let mkConstAgent : PolyAction piface → PolyAgent piface := fun choice =>
    { Memory := Unit
      initial := ()
      act _ p :=
        (if p.available.allowed[choice] = true then choice else p.available.firstLegal, ())
      legal _ p := by
        dsimp only [PolyAction.Legal]
        split
        · rename_i h
          exact h
        · exact p.available.firstLegal_allowed }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Fin 2
      agent j :=
        if j.val = 0 then mkConstAgent ⟨2, by decide⟩
        else mkConstAgent ⟨1, by decide⟩ }
  let rawCombine : (Fin 2 → Bool) → PolyAction piface := fun acts =>
    ⟨(if acts 0 then 2 else 0) + (if acts 1 then 1 else 0),
      by cases acts 0 <;> cases acts 1 <;> decide⟩
  let polyCombine : ActionMask piface.maxActions → (Fin 2 → Bool) → PolyAction piface :=
    fun mask acts =>
      let chosen := rawCombine acts
      if mask.allowed[chosen] = true then chosen else mask.firstLegal
  let split : PolyParallelChannelFactorization task constituents :=
    { k := 2
      member := id
      ActChan := fun _ => Bool
      actProj := fun j a =>
        if j.val = 0 then decide (a.val / 2 = 1) else decide (a.val % 2 = 1)
      combine := polyCombine
      combineLegal := fun mask acts _ => by
        dsimp only [polyCombine, PolyAction.Legal]
        split
        · rename_i h
          exact h
        · exact mask.firstLegal_allowed
      actProj_combine := fun _ _ j acts _ => by
        have hAll : (ActionMask.all piface.maxActions).allowed[rawCombine acts] = true :=
          ActionMask.all_legal (iface := piface) (rawCombine acts)
        have hDiv : ∀ b0 b1 : Bool,
            decide (((if b0 then 2 else 0) + (if b1 then 1 else 0)) / 2 = 1) = b0 := by decide
        have hMod : ∀ b0 b1 : Bool,
            decide (((if b0 then 2 else 0) + (if b1 then 1 else 0)) % 2 = 1) = b1 := by decide
        change (if j.val = 0 then
            decide ((polyCombine (ActionMask.all piface.maxActions) acts).val / 2 = 1)
          else
            decide ((polyCombine (ActionMask.all piface.maxActions) acts).val % 2 = 1)) = acts j
        simp only [polyCombine, hAll, ↓reduceIte]
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => exact hDiv (acts 0) (acts 1)
        | 1, _ => exact hMod (acts 0) (acts 1)
      StateChan := fun _ _ => Bool
      stateProj := fun j _ s => if j.val = 0 then s.1 else s.2
      stepChan := fun _ _ s a => s || a
      nonInterfering := fun j _ s a => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      MemEquiv := fun _ _ _ => True
      memEquiv_init := fun _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ _ _ _ _ _ _ => ⟨rfl, trivial⟩
        | ⟨1, _⟩ => fun _ _ _ _ _ _ _ => ⟨rfl, trivial⟩
      GoalChan := fun _ _ tr => (tr 1).1 = true
      goalIff := fun _ tr =>
        ⟨fun ⟨h0, h1⟩ ⟨jv, hj⟩ =>
          match jv, hj with
          | 0, _ => h0
          | 1, _ => h1,
         fun h => ⟨h 0, h 1⟩⟩
      constituentSolves := fun j _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ =>
          simp [piface, task, world0, percept0, constituents, mkConstAgent, polyTraceOf,
            PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact, ActionMask.all]
        | 1, _ =>
          simp [piface, task, world0, percept0, constituents, mkConstAgent, polyTraceOf,
            PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact, ActionMask.all] }
  refine ⟨piface, task, constituents, split, rfl, ?_,
    split.parallelProduct_meets, by decide, by decide,
    ⟨⟨0, by decide⟩, ⟨2, by decide⟩, by decide⟩,
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, by decide⟩⟩
  intro ⟨cv, hc⟩
  match cv, hc with
  | 0, _ =>
    refine ⟨(), ?_⟩
    simp [piface, task, world0, percept0, constituents, mkConstAgent, polyTraceOf,
      PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact, ActionMask.all]
  | 1, _ =>
    refine ⟨(), ?_⟩
    simp [piface, task, world0, percept0, constituents, mkConstAgent, polyTraceOf,
      PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact, ActionMask.all]

end AcornVerif.Frame2
