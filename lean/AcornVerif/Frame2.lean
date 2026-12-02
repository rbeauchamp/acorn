module

public import Acorn.Composition
public import Acorn.Poly
public import AcornVerif.Comparators
public import AcornVerif.PolyKernel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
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

def ValidTrace {iface : Interface} (world : Kernel.World iface) (start : world.State)
    (tr : ℕ → world.State × Kernel.Act iface) : Prop :=
  (tr 0).1 = start ∧ ∀ t, (tr (t + 1)).1 = world.step (tr t).1 (tr t).2

theorem traceOf_validTrace {iface : Interface} (world : Kernel.World iface)
    (agent : Kernel.Agent iface) (start : world.State) :
    ValidTrace world start (traceOf world agent start) :=
  ⟨rfl, fun _ => rfl⟩

theorem ValidTrace.reachable {iface : Interface} {world : Kernel.World iface}
    {start : world.State} {tr : ℕ → world.State × Kernel.Act iface}
    (hValid : ValidTrace world start tr) :
    ∀ t, Kernel.Reachable world start (tr t).1
  | 0 => hValid.1 ▸ Kernel.Reachable.here
  | t + 1 => hValid.2 t ▸ Kernel.Reachable.next (hValid.reachable t) (tr t).2

def polyTraceOf {piface : PolyInterface} (world : PolyWorld piface) (agent : PolyAgent piface)
    (start : world.State) (time : ℕ) : world.State × PolyAction piface :=
  (PolyKernel.stateAt world agent start time, PolyKernel.actionAt world agent start time)

inductive PolyReachable {piface : PolyInterface} (world : PolyWorld piface)
    (start : world.State) : world.State → Prop where
  | here : PolyReachable world start start
  | next {state : world.State} (earlier : PolyReachable world start state)
      (action : PolyAction piface)
      (legal : PolyAction.Legal (world.percept state).available action) :
      PolyReachable world start (world.step state action)

theorem polyStateAt_reachable {piface : PolyInterface} (world : PolyWorld piface)
    (agent : PolyAgent piface) (start : world.State) :
    ∀ t, PolyReachable world start (PolyKernel.stateAt world agent start t)
  | 0 => .here
  | t + 1 =>
    .next (polyStateAt_reachable world agent start t)
      (PolyKernel.actionAt world agent start t)
      (PolyKernel.actionAt_legal world agent start t)

def PolyValidTrace {piface : PolyInterface} (world : PolyWorld piface)
    (start : world.State) (tr : ℕ → world.State × PolyAction piface) : Prop :=
  (tr 0).1 = start ∧
  ∀ t, PolyAction.Legal (world.percept (tr t).1).available (tr t).2 ∧
    (tr (t + 1)).1 = world.step (tr t).1 (tr t).2

theorem polyTraceOf_validTrace {piface : PolyInterface} (world : PolyWorld piface)
    (agent : PolyAgent piface) (start : world.State) :
    PolyValidTrace world start (polyTraceOf world agent start) :=
  ⟨rfl, fun t => ⟨PolyKernel.actionAt_legal world agent start t, rfl⟩⟩

theorem PolyValidTrace.reachable {piface : PolyInterface} {world : PolyWorld piface}
    {start : world.State} {tr : ℕ → world.State × PolyAction piface}
    (hValid : PolyValidTrace world start tr) :
    ∀ t, PolyReachable world start (tr t).1
  | 0 => hValid.1 ▸ PolyReachable.here
  | t + 1 => (hValid.2 t).2 ▸ PolyReachable.next (hValid.reachable t) (tr t).2 (hValid.2 t).1

structure Task (iface : Interface) where
  family : WorldClass iface
  horizon : ℕ
  Goal : (index : family.Index) →
    (ℕ → (family.world index).State × Kernel.Act iface) → Prop
  withinHorizon : ∀ (index : family.Index)
    (tr₁ tr₂ : ℕ → (family.world index).State × Kernel.Act iface),
    (∀ t, t ≤ horizon → tr₁ t = tr₂ t) → Goal index tr₁ → Goal index tr₂
  sameWorld : ∀ (first second : family.Index)
    (hw : family.world first = family.world second),
    hw ▸ family.start first = family.start second →
    ∀ trace : ℕ → (family.world first).State × Kernel.Act iface,
      Goal first trace → Goal second (hw ▸ trace)

theorem Task.goal_prefix_iff {iface : Interface} (task : Task iface)
    (index : task.family.Index)
    (tr₁ tr₂ : ℕ → (task.family.world index).State × Kernel.Act iface)
    (hEq : ∀ t, t ≤ task.horizon → tr₁ t = tr₂ t) :
    task.Goal index tr₁ ↔ task.Goal index tr₂ :=
  ⟨task.withinHorizon index tr₁ tr₂ hEq,
   task.withinHorizon index tr₂ tr₁ fun t ht => (hEq t ht).symm⟩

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

def finSum : {k : ℕ} → (Fin k → ℚ) → ℚ
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun j => f j.succ)

theorem finSum_congr {k : ℕ} {f g : Fin k → ℚ} (h : ∀ j, f j = g j) :
    finSum f = finSum g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, h 0, ih fun j => h j.succ]

theorem finSum_zero {k : ℕ} : finSum (fun _ : Fin k => (0 : ℚ)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, zero_add, ih]

structure SeedDist (Seed : Type) where
  support : Finset Seed
  weight : Seed → ℚ
  nonneg : ∀ s ∈ support, 0 ≤ weight s
  sum_one : support.sum weight = 1

theorem SeedDist.support_nonempty {Seed : Type} (d : SeedDist Seed) : d.support.Nonempty := by
  cases h : d.support.eq_empty_or_nonempty with
  | inl hEmpty =>
    have hZero : d.support.sum d.weight = 0 := by rw [hEmpty, Finset.sum_empty]
    have hOne := d.sum_one
    rw [hZero] at hOne
    exact False.elim (zero_ne_one hOne)
  | inr hNe => exact hNe

theorem SeedDist.nonempty {Seed : Type} (d : SeedDist Seed) : Nonempty Seed :=
  let ⟨s, _⟩ := d.support_nonempty
  ⟨s⟩

def SeedDist.expect {Seed : Type} (d : SeedDist Seed) (f : Seed → ℚ) : ℚ :=
  d.support.sum fun s => d.weight s * f s

theorem SeedDist.expect_const {Seed : Type} (d : SeedDist Seed) (c : ℚ) :
    d.expect (fun _ => c) = c := by
  unfold SeedDist.expect
  rw [← Finset.sum_mul, d.sum_one, one_mul]

theorem SeedDist.expect_add {Seed : Type} (d : SeedDist Seed) (f g : Seed → ℚ) :
    d.expect (fun s => f s + g s) = d.expect f + d.expect g := by
  unfold SeedDist.expect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => mul_add (d.weight s) (f s) (g s)

theorem SeedDist.expect_smul {Seed : Type} (d : SeedDist Seed) (a : ℚ) (f : Seed → ℚ) :
    d.expect (fun s => a * f s) = a * d.expect f := by
  unfold SeedDist.expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_assoc, mul_comm (d.weight s) a, mul_assoc]

theorem SeedDist.expect_nonneg {Seed : Type} (d : SeedDist Seed) {f : Seed → ℚ}
    (hf : ∀ s ∈ d.support, 0 ≤ f s) : 0 ≤ d.expect f :=
  Finset.sum_nonneg fun s hs => mul_nonneg (d.nonneg s hs) (hf s hs)

theorem SeedDist.expect_mono {Seed : Type} (d : SeedDist Seed) {f g : Seed → ℚ}
    (hfg : ∀ s ∈ d.support, f s ≤ g s) : d.expect f ≤ d.expect g :=
  Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hfg s hs) (d.nonneg s hs)

theorem SeedDist.expect_congr {Seed : Type} (d : SeedDist Seed) {f g : Seed → ℚ}
    (hfg : ∀ s ∈ d.support, f s = g s) : d.expect f = d.expect g :=
  Finset.sum_congr rfl fun s hs => congrArg (d.weight s * ·) (hfg s hs)

theorem SeedDist.expect_finSum {Seed : Type} {k : ℕ} (d : SeedDist Seed)
    (f : Fin k → Seed → ℚ) :
    d.expect (fun s => finSum (fun j => f j s)) = finSum (fun j => d.expect (f j)) := by
  induction k with
  | zero =>
    change d.expect (fun _ => 0) = 0
    exact d.expect_const 0
  | succ k ih =>
    change d.expect (fun s => f 0 s + finSum (fun j : Fin k => f j.succ s)) =
      d.expect (f 0) + finSum (fun j : Fin k => d.expect (f j.succ))
    rw [d.expect_add, ih fun j => f j.succ]

noncomputable def SeedDist.failProb {Seed : Type} (d : SeedDist Seed) (Bad : Seed → Prop) : ℚ :=
  letI := Classical.propDecidable
  (d.support.filter Bad).sum d.weight

theorem SeedDist.failProb_nonneg {Seed : Type} (d : SeedDist Seed) (Bad : Seed → Prop) :
    0 ≤ d.failProb Bad := by
  unfold SeedDist.failProb
  let := Classical.propDecidable
  exact Finset.sum_nonneg fun s hs => d.nonneg s (Finset.mem_filter.mp hs).1

theorem SeedDist.failProb_le_one {Seed : Type} (d : SeedDist Seed) (Bad : Seed → Prop) :
    d.failProb Bad ≤ 1 := by
  unfold SeedDist.failProb
  let := Classical.propDecidable
  rw [← d.sum_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s hs _ =>
    d.nonneg s hs

theorem SeedDist.failProb_empty {Seed : Type} (d : SeedDist Seed) :
    d.failProb (fun _ => False) = 0 := by
  unfold SeedDist.failProb
  simp

theorem SeedDist.failProb_univ {Seed : Type} (d : SeedDist Seed) :
    d.failProb (fun _ => True) = 1 := by
  unfold SeedDist.failProb
  simpa using d.sum_one

theorem SeedDist.failProb_mono {Seed : Type} (d : SeedDist Seed) {A B : Seed → Prop}
    (hSub : ∀ s ∈ d.support, A s → B s) : d.failProb A ≤ d.failProb B := by
  unfold SeedDist.failProb
  let := Classical.propDecidable
  have hFilt : d.support.filter A ⊆ d.support.filter B := fun s hs =>
    let ⟨hMem, hA⟩ := Finset.mem_filter.mp hs
    Finset.mem_filter.mpr ⟨hMem, hSub s hMem hA⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg hFilt fun s hs _ =>
    d.nonneg s (Finset.mem_filter.mp hs).1

theorem SeedDist.failProb_compl {Seed : Type} (d : SeedDist Seed) (A : Seed → Prop) :
    d.failProb (fun s => ¬ A s) = 1 - d.failProb A := by
  unfold SeedDist.failProb
  let := Classical.propDecidable
  have hSplit :
      (d.support.filter A).sum d.weight + (d.support.filter (fun s => ¬ A s)).sum d.weight =
        d.support.sum d.weight := Finset.sum_filter_add_sum_filter_not d.support A d.weight
  rw [d.sum_one] at hSplit
  exact eq_sub_of_add_eq' hSplit

theorem SeedDist.failProb_union_le {Seed : Type} (d : SeedDist Seed) (A B : Seed → Prop) :
    d.failProb (fun s => A s ∨ B s) ≤ d.failProb A + d.failProb B := by
  unfold SeedDist.failProb
  let := Classical.propDecidable
  let := Classical.decEq Seed
  have hSub : d.support.filter (fun s => A s ∨ B s) ⊆
      d.support.filter A ∪ d.support.filter B := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hMem, hA | hB⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hMem, hA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hMem, hB⟩)
  have hNonneg : ∀ s ∈ d.support.filter A ∪ d.support.filter B, 0 ≤ d.weight s := by
    intro s hs
    rcases Finset.mem_union.mp hs with hA | hB
    · exact d.nonneg s (Finset.mem_filter.mp hA).1
    · exact d.nonneg s (Finset.mem_filter.mp hB).1
  have hStep1 :
      (d.support.filter (fun s => A s ∨ B s)).sum d.weight ≤
        (d.support.filter A ∪ d.support.filter B).sum d.weight :=
    Finset.sum_le_sum_of_subset_of_nonneg hSub fun s hs _ => hNonneg s hs
  have hStep2 :
      (d.support.filter A ∪ d.support.filter B).sum d.weight ≤
        (d.support.filter A).sum d.weight + (d.support.filter B).sum d.weight := by
    have hUnion := Finset.sum_union_inter (s₁ := d.support.filter A) (s₂ := d.support.filter B)
      (f := d.weight)
    have hInterNonneg : 0 ≤ (d.support.filter A ∩ d.support.filter B).sum d.weight :=
      Finset.sum_nonneg fun s hs =>
        d.nonneg s (Finset.mem_filter.mp (Finset.mem_inter.mp hs).1).1
    have hAdd := add_le_add (le_refl ((d.support.filter A ∪ d.support.filter B).sum d.weight))
      hInterNonneg
    rw [add_zero, hUnion] at hAdd
    exact hAdd
  exact le_trans hStep1 hStep2

theorem SeedDist.failProb_finExists_le {Seed : Type} {k : ℕ} (d : SeedDist Seed)
    (A : Fin k → Seed → Prop) :
    d.failProb (fun s => ∃ j : Fin k, A j s) ≤ finSum (fun j => d.failProb (A j)) := by
  induction k with
  | zero =>
    have hZero : d.failProb (fun s => ∃ j : Fin 0, A j s) = 0 := by
      have hEq : (fun s => ∃ j : Fin 0, A j s) = (fun _ => False) := by
        funext s
        exact propext ⟨fun ⟨j, _⟩ => Fin.elim0 j, False.elim⟩
      rw [hEq]
      exact d.failProb_empty
    rw [hZero]
    exact le_rfl
  | succ k ih =>
    have hSplit :
        d.failProb (fun s => ∃ j : Fin (k + 1), A j s) ≤
          d.failProb (fun s => A 0 s ∨ ∃ j : Fin k, A j.succ s) := by
      refine d.failProb_mono fun s _ ⟨j, hj⟩ => ?_
      revert hj
      refine Fin.cases ?_ ?_ j
      · intro hj
        exact Or.inl hj
      · intro j' hj'
        exact Or.inr ⟨j', hj'⟩
    have hUnion := d.failProb_union_le (A 0) (fun s => ∃ j : Fin k, A j.succ s)
    have hTail := ih fun j => A j.succ
    exact le_trans hSplit (le_trans hUnion (add_le_add le_rfl hTail))

theorem SeedDist.failProb_eq_expect_indicator {Seed : Type} (d : SeedDist Seed)
    (Bad : Seed → Prop) :
    d.failProb Bad = d.expect (fun s => letI := Classical.propDecidable; if Bad s then 1 else 0) :=
  by
    unfold SeedDist.failProb SeedDist.expect
    let := Classical.propDecidable
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : Bad s <;> simp [h]

structure ExpectedRegretSpec (Seed : Type) (iface : Interface) (family : WorldClass iface) where
  dist : SeedDist Seed
  regret : (index : family.Index) → (horizon : ℕ) →
    (ℕ → (family.world index).State × Kernel.Act iface) → ℚ
  regretNonneg : ∀ index horizon trace, 0 ≤ regret index horizon trace
  minHorizon : ℕ
  withinHorizon : ∀ index horizon, minHorizon ≤ horizon →
    ∀ tr₁ tr₂ : ℕ → (family.world index).State × Kernel.Act iface,
      (∀ t, t ≤ horizon → tr₁ t = tr₂ t) →
      regret index horizon tr₁ = regret index horizon tr₂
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

def ExpectedRegretSpec.upTo {Seed : Type} {iface : Interface} {family : WorldClass iface}
    (spec : ExpectedRegretSpec Seed iface family) (maxHorizon : ℕ) :
    ExpectedRegretSpec Seed iface family where
  dist := spec.dist
  regret index h trace :=
    if spec.minHorizon ≤ h ∧ h ≤ maxHorizon then spec.regret index h trace else 0
  regretNonneg index h trace := by
    by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
    · simp only [hActive]
      exact spec.regretNonneg index h trace
    · simp only [hActive, ↓reduceIte, le_rfl]
  minHorizon := spec.minHorizon
  withinHorizon index h hMin tr₁ tr₂ hEq := by
    by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
    · simp only [hActive]
      exact spec.withinHorizon index h hMin tr₁ tr₂ hEq
    · simp only [hActive, ↓reduceIte]
  bound h := if spec.minHorizon ≤ h ∧ h ≤ maxHorizon then spec.bound h else 0
  sameWorld first second hw hStart h trace := by
    by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
    · simp only [hActive]
      exact spec.sameWorld first second hw hStart h trace
    · simp only [hActive, ↓reduceIte]

theorem ExpectedRegretSpec.upTo_prefix_eq {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : ExpectedRegretSpec Seed iface family)
    (maxHorizon : ℕ) (index : family.Index) (h : ℕ)
    (tr₁ tr₂ : ℕ → (family.world index).State × Kernel.Act iface)
    (hEq : ∀ t, t ≤ maxHorizon → tr₁ t = tr₂ t) :
    (spec.upTo maxHorizon).regret index h tr₁ = (spec.upTo maxHorizon).regret index h tr₂ := by
  dsimp only [ExpectedRegretSpec.upTo]
  by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
  · simp only [hActive]
    exact spec.withinHorizon index h hActive.1 tr₁ tr₂ fun t ht => hEq t (Nat.le_trans ht hActive.2)
  · simp only [hActive, ↓reduceIte]

theorem MeetsExpectedRegret.upTo {Seed : Type} {iface : Interface} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {candidate : SeededAgent Seed iface}
    (meets : MeetsExpectedRegret spec candidate) (maxHorizon : ℕ) :
    MeetsExpectedRegret (spec.upTo maxHorizon) candidate := by
  intro index h hMin
  dsimp only [ExpectedRegretSpec.upTo]
  by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
  · simp only [hActive]
    exact meets index h hMin
  · simp only [hActive, ↓reduceIte, spec.dist.expect_const, le_rfl]

theorem meetsExpectedRegret_upTo_iff {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : ExpectedRegretSpec Seed iface family)
    (maxHorizon : ℕ) (candidate : SeededAgent Seed iface) :
    MeetsExpectedRegret (spec.upTo maxHorizon) candidate ↔
      ∀ index h, spec.minHorizon ≤ h → h ≤ maxHorizon →
        spec.dist.expect (fun seed => spec.regret index h
          (traceOf (family.world index) (candidate.agent seed) (family.start index))) ≤
          spec.bound h := by
  constructor
  · intro hMeets index h hMin hLe
    have hAt := hMeets index h hMin
    have hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon := ⟨hMin, hLe⟩
    simpa [ExpectedRegretSpec.upTo, hActive] using hAt
  · intro hUpTo index h hMin
    dsimp only [ExpectedRegretSpec.upTo]
    by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
    · simp only [hActive]
      exact hUpTo index h hMin hActive.2
    · simp only [hActive, ↓reduceIte, spec.dist.expect_const, le_rfl]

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
  rw [spec.dist.expect_const] at hLe
  exact absurd (lt_of_lt_of_le hLt hLe) (lt_irrefl _)

structure HighProbSpec (Seed : Type) (iface : Interface) (family : WorldClass iface) where
  dist : SeedDist Seed
  horizon : ℕ
  GoalAt : ℚ → (index : family.Index) →
    (ℕ → (family.world index).State × Kernel.Act iface) → Prop
  withinHorizon : ∀ (δ : ℚ) (index : family.Index)
    (tr₁ tr₂ : ℕ → (family.world index).State × Kernel.Act iface),
    (∀ t, t ≤ horizon → tr₁ t = tr₂ t) → GoalAt δ index tr₁ → GoalAt δ index tr₂
  sameWorld : ∀ (δ : ℚ) (first second : family.Index)
    (hw : family.world first = family.world second),
    hw ▸ family.start first = family.start second →
    ∀ trace : ℕ → (family.world first).State × Kernel.Act iface,
      GoalAt δ first trace → GoalAt δ second (hw ▸ trace)

def MeetsHighProb {Seed : Type} {iface : Interface} {family : WorldClass iface}
    (spec : HighProbSpec Seed iface family) (candidate : SeededAgent Seed iface) : Prop :=
  ∀ δ : ℚ, 0 < δ → δ < 1 → ∀ index,
    spec.dist.failProb (fun seed =>
      ¬ spec.GoalAt δ index (traceOf (family.world index) (candidate.agent seed)
        (family.start index))) ≤ δ

def FailsHighProb {Seed : Type} {iface : Interface} {family : WorldClass iface}
    (spec : HighProbSpec Seed iface family) (rival : Kernel.Agent iface) : Prop :=
  ∃ δ : ℚ, 0 < δ ∧ δ < 1 ∧ ∃ index,
    ¬ spec.GoalAt δ index (traceOf (family.world index) rival (family.start index))

theorem deterministic_implies_highProb {Seed : Type} [Nonempty Seed] {iface : Interface}
    (task : Task iface) (dist : SeedDist Seed) (candidate : SeededAgent Seed iface)
    (meets : DeterministicMeets task candidate) :
    MeetsHighProb ⟨dist, task.horizon, fun _ => task.Goal, fun _ => task.withinHorizon,
      fun _ => task.sameWorld⟩ candidate := by
  intro δ hPos _ index
  have hLe : dist.failProb (fun seed =>
      ¬ task.Goal index (traceOf (task.family.world index) (candidate.agent seed)
        (task.family.start index))) ≤ dist.failProb (fun _ => False) :=
    dist.failProb_mono fun seed _ hFail => hFail (meets seed index)
  rw [dist.failProb_empty] at hLe
  exact le_trans hLe (le_of_lt hPos)

theorem failsHighProb_not_meets_const {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : HighProbSpec Seed iface family)
    (rival : Kernel.Agent iface) (fails : FailsHighProb spec rival) :
    ¬ MeetsHighProb spec ⟨fun _ => rival⟩ := by
  intro meets
  obtain ⟨δ, hPos, hLt1, index, hFail⟩ := fails
  have hSmall := meets δ hPos hLt1 index
  have hOneLe : (1 : ℚ) ≤ δ := by
    rw [← spec.dist.failProb_univ]
    exact le_trans (spec.dist.failProb_mono fun _ _ _ => hFail) hSmall
  exact not_lt_of_ge hOneLe hLt1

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
    (nonInterfering : ∀ s, Kernel.Reachable world start s → ∀ a,
      stateProj (world.step s a) = stepChan (stateProj s) (actProj j a))
    (MemEquiv : (agents j).Memory → (agents j).Memory → Prop)
    (memEquiv_init : MemEquiv (agents j).initial (agents j).initial)
    (channelLocal : ∀ m₁ m₂ s₁ s₂,
      Kernel.Reachable world start s₁ → Kernel.Reachable world start s₂ →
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
      have hReachProd : Kernel.Reachable world start (Kernel.stateAt world prod start t) :=
        Kernel.stateAt_reachable world prod start t
      have hReachJ : Kernel.Reachable world start (Kernel.stateAt world (agents j) start t) :=
        Kernel.stateAt_reachable world (agents j) start t
      have hLoc := channelLocal
        (Kernel.memoryAt world prod start t j)
        (Kernel.memoryAt world (agents j) start t)
        (Kernel.stateAt world prod start t)
        (Kernel.stateAt world (agents j) start t) hReachProd hReachJ hM hS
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
        rw [nonInterfering _ hReachProd, nonInterfering _ hReachJ, hS, hAct]
      · exact hLoc.2
  funext t
  rcases hInv t with ⟨hS, hM⟩
  have hReachProd : Kernel.Reachable world start (Kernel.stateAt world prod start t) :=
    Kernel.stateAt_reachable world prod start t
  have hReachJ : Kernel.Reachable world start (Kernel.stateAt world (agents j) start t) :=
    Kernel.stateAt_reachable world (agents j) start t
  have hLoc := channelLocal
    (Kernel.memoryAt world prod start t j)
    (Kernel.memoryAt world (agents j) start t)
    (Kernel.stateAt world prod start t)
    (Kernel.stateAt world (agents j) start t) hReachProd hReachJ hM hS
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
    (s : (task.family.world i).State),
    Kernel.Reachable (task.family.world i) (task.family.start i) s →
    ∀ (a : Kernel.Act iface),
      stateProj j i ((task.family.world i).step s a) =
        stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (constituents.agent (member j)).Memory →
    (constituents.agent (member j)).Memory → Prop
  memEquiv_init : ∀ j : Fin k,
    MemEquiv j (constituents.agent (member j)).initial (constituents.agent (member j)).initial
  channelLocal : ∀ (j : Fin k) (i : task.family.Index)
    (m₁ m₂ : (constituents.agent (member j)).Memory)
    (s₁ s₂ : (task.family.world i).State),
    Kernel.Reachable (task.family.world i) (task.family.start i) s₁ →
    Kernel.Reachable (task.family.world i) (task.family.start i) s₂ →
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
  goalOfChannels : ∀ (i : task.family.Index)
    (tr : ℕ → (task.family.world i).State × Kernel.Act iface),
    ValidTrace (task.family.world i) (task.family.start i) tr →
    (∀ j : Fin k, GoalChan j i (fun t => (stateProj j i (tr t).1, actProj j (tr t).2))) →
    task.Goal i tr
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
  refine split.goalOfChannels i _ (traceOf_validTrace _ _ _) fun j => ?_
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
    (cutoff freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PublicSolverClass iface Within)
    (constituents : UncomposedConstituents iface)
    (naiveWiring : SoundNaiveWiring iface Within)
    (candidate : SeededAgent Seed iface) : Prop where
  beforeHorizon : cutoff < task.horizon
  candidateMeets : DeterministicMeets task candidate
  candidateWithin : ∀ seed, Within (candidate.agent seed)
  beatsExperienceFree : ∀ rival, IsExperienceFree rival → DeterministicFails task rival
  beatsReactive : ∀ rival, IsReactive rival → DeterministicFails task rival
  beatsRewardOnly : requirePerceiving = true →
    ∀ rival, IsRewardOnly task.family rival → DeterministicFails task rival
  beatsStopsLearning : ∀ rival, Within rival →
    ∀ w, w ≤ freezeWindow → FreezesWithRecentWindowOnClass task.family rival cutoff w →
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
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) (free : IsExperienceFree (candidate.agent seed)) : False := by
  obtain ⟨index, hFail⟩ := res.beatsExperienceFree (candidate.agent seed) free
  exact hFail (res.candidateMeets seed index)

theorem Result.refuses_reactive {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) (react : IsReactive (candidate.agent seed)) : False := by
  obtain ⟨index, hFail⟩ := res.beatsReactive (candidate.agent seed) react
  exact hFail (res.candidateMeets seed index)

theorem Result.refuses_frozenWithWindow {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) {w : ℕ} (hw : w ≤ freezeWindow)
    (frozen : FreezesWithRecentWindowOnClass task.family (candidate.agent seed) cutoff w) :
    False := by
  obtain ⟨index, hFail⟩ :=
    res.beatsStopsLearning (candidate.agent seed) (res.candidateWithin seed) w hw frozen
  exact hFail (res.candidateMeets seed index)

theorem Result.refuses_frozenWithWindow_le {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) {t w : ℕ} (ht : t ≤ cutoff) (hw : w ≤ freezeWindow)
    (frozen : FreezesWithRecentWindowOnClass task.family (candidate.agent seed) t w) : False :=
  res.refuses_frozenWithWindow seed hw (frozen.mono_time ht)

theorem Result.refuses_frozen {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) (frozen : FreezesOnClass task.family (candidate.agent seed) cutoff) : False :=
  res.refuses_frozenWithWindow seed (Nat.zero_le freezeWindow)
    (FreezesOnClass.freezesWithRecentWindow_zero frozen)

theorem Result.refuses_frozen_le {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) {t : ℕ} (hle : t ≤ cutoff)
    (frozen : FreezesOnClass task.family (candidate.agent seed) t) : False :=
  res.refuses_frozen seed (frozen.mono hle)

theorem Result.refuses_rewardOnly {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hPerc : requirePerceiving = true) (seed : Seed)
    (blind : IsRewardOnly task.family (candidate.agent seed)) : False := by
  obtain ⟨index, hFail⟩ := res.beatsRewardOnly hPerc (candidate.agent seed) blind
  exact hFail (res.candidateMeets seed index)

theorem Result.refuses_constituent {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB) (seed : Seed) (c : constituents.ConstituentId)
    (hEq : candidate.agent seed = constituents.agent c) : False := by
  obtain ⟨index, hFail⟩ := res.constituentsFail hScope c
  rw [← hEq] at hFail
  exact hFail (res.candidateMeets seed index)

theorem Result.refuses_publicSolver {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) (p : publicSolvers.Params) (hadm : publicSolvers.Admissible p)
    (hEq : candidate.agent seed = publicSolvers.solver p) : False := by
  obtain ⟨index, hFail⟩ := res.beatsPublicSolver p hadm
  rw [← hEq] at hFail
  exact hFail (res.candidateMeets seed index)

theorem Result.refuses_naiveWiring {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (seed : Seed) (p : naiveWiring.Params) (hadm : naiveWiring.Admissible p)
    (hEq : candidate.agent seed = naiveWiring.wired p) : False := by
  obtain ⟨index, hFail⟩ := res.naiveWiringFails hScope p hadm
  rw [← hEq] at hFail
  exact hFail (res.candidateMeets seed index)

theorem Result.refuses_disjointUnion {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (hDecomp : DisjointUnionDecomposable task constituents) : False :=
  res.nonDecomposable hScope hDecomp

theorem Result.refuses_factorizedProductGoal {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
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

theorem ExpectedRegretDisjointUnionDecomposable.upTo {Seed : Type} {iface : Interface}
    {family : WorldClass iface} {spec : ExpectedRegretSpec Seed iface family}
    {constituents : UncomposedConstituents iface}
    (hDecomp : ExpectedRegretDisjointUnionDecomposable spec constituents) (maxHorizon : ℕ) :
    ExpectedRegretDisjointUnionDecomposable (spec.upTo maxHorizon) constituents := by
  obtain ⟨cover, hMix, hLe⟩ := hDecomp
  refine ⟨cover, hMix, fun i h hMin => ?_⟩
  dsimp only [ExpectedRegretSpec.upTo]
  by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
  · simp only [hActive]
    exact hLe i h hMin
  · simp only [hActive, ↓reduceIte, spec.dist.expect_const, le_rfl]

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
    (s : (family.world i).State),
    Kernel.Reachable (family.world i) (family.start i) s →
    ∀ (a : Kernel.Act iface),
      stateProj j i ((family.world i).step s a) =
        stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (seed : Seed) →
    ((member j).agent seed).Memory → ((member j).agent seed).Memory → Prop
  memEquiv_init : ∀ (j : Fin k) (seed : Seed),
    MemEquiv j seed ((member j).agent seed).initial ((member j).agent seed).initial
  channelLocal : ∀ (j : Fin k) (seed : Seed) (i : family.Index)
    (m₁ m₂ : ((member j).agent seed).Memory) (s₁ s₂ : (family.world i).State),
    Kernel.Reachable (family.world i) (family.start i) s₁ →
    Kernel.Reachable (family.world i) (family.start i) s₂ →
    MemEquiv j seed m₁ m₂ →
    stateProj j i s₁ = stateProj j i s₂ →
    actProj j (((member j).agent seed).act m₁ ((family.world i).percept s₁)).1 =
      actProj j (((member j).agent seed).act m₂ ((family.world i).percept s₂)).1 ∧
    MemEquiv j seed (((member j).agent seed).act m₁ ((family.world i).percept s₁)).2
      (((member j).agent seed).act m₂ ((family.world i).percept s₂)).2
  regretChan : (j : Fin k) → (i : family.Index) → ℕ →
    (ℕ → StateChan j i × ActChan j) → ℚ
  regretLeSum : ∀ (i : family.Index) (horizon : ℕ), spec.minHorizon ≤ horizon →
    ∀ (tr : ℕ → (family.world i).State × Kernel.Act iface),
    ValidTrace (family.world i) (family.start i) tr →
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
    have hLe := split.regretLeSum i horizon hMin
      (traceOf (family.world i) (split.parallelProduct.agent seed) (family.start i))
      (traceOf_validTrace (family.world i) (split.parallelProduct.agent seed) (family.start i))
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
  exact le_trans (spec.dist.expect_mono fun s _ => hPoint s) (split.jointExpectBound i horizon hMin)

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

def ExpectedRegretParallelChannelFactorization.upTo {Seed : Type} {iface : Interface}
    {family : WorldClass iface} {spec : ExpectedRegretSpec Seed iface family}
    {constituents : UncomposedConstituents iface}
    (split : ExpectedRegretParallelChannelFactorization spec constituents) (maxHorizon : ℕ) :
    ExpectedRegretParallelChannelFactorization (spec.upTo maxHorizon) constituents where
  k := split.k
  member := split.member
  memberMix := split.memberMix
  ActChan := split.ActChan
  actProj := split.actProj
  combine := split.combine
  actProj_combine := split.actProj_combine
  StateChan := split.StateChan
  stateProj := split.stateProj
  stepChan := split.stepChan
  nonInterfering := split.nonInterfering
  MemEquiv := split.MemEquiv
  memEquiv_init := split.memEquiv_init
  channelLocal := split.channelLocal
  regretChan j i h tr :=
    if spec.minHorizon ≤ h ∧ h ≤ maxHorizon then split.regretChan j i h tr else 0
  regretLeSum i h hMin tr hValid := by
    by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
    · simp only [ExpectedRegretSpec.upTo, hActive]
      exact split.regretLeSum i h hMin tr hValid
    · simp only [ExpectedRegretSpec.upTo, hActive, ↓reduceIte, finSum_zero, le_rfl]
  jointExpectBound i h hMin := by
    by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
    · simp only [ExpectedRegretSpec.upTo, hActive]
      exact split.jointExpectBound i h hMin
    · simp only [ExpectedRegretSpec.upTo, hActive, ↓reduceIte, finSum_zero,
        spec.dist.expect_const, le_rfl]

def ExpectedRegretNonFactorizedOver {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : ExpectedRegretSpec Seed iface family)
    (constituents : UncomposedConstituents iface) : Prop :=
  ¬ Nonempty (ExpectedRegretParallelChannelFactorization spec constituents)

structure StochasticExpectedRegretResult {Seed : Type} {iface : Interface}
    (scope : Frame2Scope) (family : WorldClass iface)
    (spec : ExpectedRegretSpec Seed iface family) (Within : Kernel.Agent iface → Prop)
    (cutoff horizon freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PublicSolverClass iface Within)
    (constituents : UncomposedConstituents iface)
    (naiveWiring : SoundNaiveWiring iface Within)
    (candidate : SeededAgent Seed iface) : Prop where
  beforeHorizon : cutoff < horizon
  horizonActive : spec.minHorizon ≤ horizon
  candidateMeets : MeetsExpectedRegret spec candidate
  candidateWithin : ∀ seed, Within (candidate.agent seed)
  beatsExperienceFree : ∀ rival : SeededAgent Seed iface,
    (∀ seed, IsExperienceFree (rival.agent seed)) →
      ¬ MeetsExpectedRegret (spec.upTo horizon) rival
  beatsReactive : ∀ rival : SeededAgent Seed iface,
    (∀ seed, IsReactive (rival.agent seed)) →
      ¬ MeetsExpectedRegret (spec.upTo horizon) rival
  beatsRewardOnly : requirePerceiving = true → ∀ rival : SeededAgent Seed iface,
    (∀ seed, IsRewardOnly family (rival.agent seed)) →
      ¬ MeetsExpectedRegret (spec.upTo horizon) rival
  beatsStopsLearning : ∀ rival : SeededAgent Seed iface,
    (∀ seed, Within (rival.agent seed)) →
    ∀ w, w ≤ freezeWindow →
    (∀ seed, FreezesWithRecentWindowOnClass family (rival.agent seed) cutoff w) →
      ¬ MeetsExpectedRegret (spec.upTo horizon) rival
  beatsPublicSolver : ∀ rival : SeededAgent Seed iface,
    IsPublicSolverMixture publicSolvers rival →
      ¬ MeetsExpectedRegret (spec.upTo horizon) rival
  constituentsNonempty : scope ≠ .monolithicTrackB → Nonempty constituents.ConstituentId
  constituentsFail : scope ≠ .monolithicTrackB → ∀ rival : SeededAgent Seed iface,
    IsConstituentMixture constituents rival →
      ¬ MeetsExpectedRegret (spec.upTo horizon) rival
  naiveWiringFails : scope ≠ .monolithicTrackB → ∀ rival : SeededAgent Seed iface,
    IsNaiveWiringMixture naiveWiring rival →
      ¬ MeetsExpectedRegret (spec.upTo horizon) rival
  nonDecomposable : scope ≠ .monolithicTrackB →
    ExpectedRegretNonDecomposableOver (spec.upTo horizon) constituents
  nonFactorized : scope ≠ .monolithicTrackB →
    ExpectedRegretNonFactorizedOver (spec.upTo horizon) constituents

theorem StochasticExpectedRegretResult.refuses_experienceFree {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (free : ∀ seed, IsExperienceFree (candidate.agent seed)) : False :=
  res.beatsExperienceFree candidate free (res.candidateMeets.upTo horizon)

theorem StochasticExpectedRegretResult.refuses_reactive {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (react : ∀ seed, IsReactive (candidate.agent seed)) : False :=
  res.beatsReactive candidate react (res.candidateMeets.upTo horizon)

theorem StochasticExpectedRegretResult.refuses_frozenWithWindow {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {w : ℕ} (hw : w ≤ freezeWindow)
    (frozen : ∀ seed, FreezesWithRecentWindowOnClass family (candidate.agent seed) cutoff w) :
    False :=
  res.beatsStopsLearning candidate res.candidateWithin w hw frozen
    (res.candidateMeets.upTo horizon)

theorem StochasticExpectedRegretResult.refuses_frozenWithWindow_le {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t w : ℕ} (ht : t ≤ cutoff) (hw : w ≤ freezeWindow)
    (frozen : ∀ seed, FreezesWithRecentWindowOnClass family (candidate.agent seed) t w) : False :=
  res.refuses_frozenWithWindow hw fun seed => (frozen seed).mono_time ht

theorem StochasticExpectedRegretResult.refuses_frozen {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (frozen : ∀ seed, FreezesOnClass family (candidate.agent seed) cutoff) : False :=
  res.refuses_frozenWithWindow (Nat.zero_le freezeWindow) fun seed =>
    FreezesOnClass.freezesWithRecentWindow_zero (frozen seed)

theorem StochasticExpectedRegretResult.refuses_frozen_le {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t : ℕ} (hle : t ≤ cutoff)
    (frozen : ∀ seed, FreezesOnClass family (candidate.agent seed) t) : False :=
  res.refuses_frozen fun seed => (frozen seed).mono hle

theorem StochasticExpectedRegretResult.refuses_rewardOnly {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPerc : requirePerceiving = true)
    (blind : ∀ seed, IsRewardOnly family (candidate.agent seed)) : False :=
  res.beatsRewardOnly hPerc candidate blind (res.candidateMeets.upTo horizon)

theorem StochasticExpectedRegretResult.refuses_constituent {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (hMix : IsConstituentMixture constituents candidate) : False :=
  res.constituentsFail hScope candidate hMix (res.candidateMeets.upTo horizon)

theorem StochasticExpectedRegretResult.refuses_publicSolver {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPub : IsPublicSolverMixture publicSolvers candidate) : False :=
  res.beatsPublicSolver candidate hPub (res.candidateMeets.upTo horizon)

theorem StochasticExpectedRegretResult.refuses_naiveWiring {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (hNaive : IsNaiveWiringMixture naiveWiring candidate) : False :=
  res.naiveWiringFails hScope candidate hNaive (res.candidateMeets.upTo horizon)

theorem StochasticExpectedRegretResult.refuses_disjointUnion {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (hDecomp : ExpectedRegretDisjointUnionDecomposable spec constituents) : False :=
  res.nonDecomposable hScope (hDecomp.upTo horizon)

theorem StochasticExpectedRegretResult.refuses_factorizedGoal {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (split : ExpectedRegretParallelChannelFactorization spec constituents) : False :=
  res.nonFactorized hScope ⟨split.upTo horizon⟩

theorem StochasticExpectedRegretResult.impossible_of_vacuous_upTo {Seed : Type}
    {iface : Interface} {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (hVac : ∀ index h, spec.minHorizon ≤ h → h ≤ horizon →
      ∀ tr, spec.regret index h tr ≤ spec.bound h) :
    ¬ StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate := by
  intro res
  let stub : Kernel.Agent iface :=
    ⟨Unit, (), fun _ _ => (⟨0, iface.actions.positive⟩, ())⟩
  have hFree : ∀ _ : Seed, IsExperienceFree stub := fun _ => ⟨id, fun _ _ => rfl⟩
  refine res.beatsExperienceFree ⟨fun _ => stub⟩ hFree ?_
  rw [meetsExpectedRegret_upTo_iff]
  intro index h hMin hLe
  calc spec.dist.expect (fun _ => spec.regret index h
        (traceOf (family.world index) stub (family.start index)))
      ≤ spec.dist.expect (fun _ => spec.bound h) :=
        spec.dist.expect_mono fun _ _ => hVac index h hMin hLe _
    _ = spec.bound h := spec.dist.expect_const (spec.bound h)

def HighProbDisjointUnionDecomposable {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : HighProbSpec Seed iface family)
    (constituents : UncomposedConstituents iface) : Prop :=
  ∃ cover : family.Index → SeededAgent Seed iface,
    (∀ i, IsConstituentMixture constituents (cover i)) ∧
    (∀ δ : ℚ, 0 < δ → δ < 1 → ∀ i,
      spec.dist.failProb (fun s =>
        ¬ spec.GoalAt δ i (traceOf (family.world i) ((cover i).agent s) (family.start i))) ≤ δ)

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
    (s : (family.world i).State),
    Kernel.Reachable (family.world i) (family.start i) s →
    ∀ (a : Kernel.Act iface),
      stateProj j i ((family.world i).step s a) =
        stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (seed : Seed) →
    ((member j).agent seed).Memory → ((member j).agent seed).Memory → Prop
  memEquiv_init : ∀ (j : Fin k) (seed : Seed),
    MemEquiv j seed ((member j).agent seed).initial ((member j).agent seed).initial
  channelLocal : ∀ (j : Fin k) (seed : Seed) (i : family.Index)
    (m₁ m₂ : ((member j).agent seed).Memory) (s₁ s₂ : (family.world i).State),
    Kernel.Reachable (family.world i) (family.start i) s₁ →
    Kernel.Reachable (family.world i) (family.start i) s₂ →
    MemEquiv j seed m₁ m₂ →
    stateProj j i s₁ = stateProj j i s₂ →
    actProj j (((member j).agent seed).act m₁ ((family.world i).percept s₁)).1 =
      actProj j (((member j).agent seed).act m₂ ((family.world i).percept s₂)).1 ∧
    MemEquiv j seed (((member j).agent seed).act m₁ ((family.world i).percept s₁)).2
      (((member j).agent seed).act m₂ ((family.world i).percept s₂)).2
  GoalChan : (j : Fin k) → ℚ → (i : family.Index) →
    (ℕ → StateChan j i × ActChan j) → Prop
  goalOfChannels : ∀ (δ : ℚ), 0 < δ → δ < 1 → ∀ (i : family.Index)
    (tr : ℕ → (family.world i).State × Kernel.Act iface),
    ValidTrace (family.world i) (family.start i) tr →
    (∀ j : Fin k, GoalChan j δ i (fun t => (stateProj j i (tr t).1, actProj j (tr t).2))) →
    spec.GoalAt δ i tr
  jointSmallFailure : ∀ (δ : ℚ), 0 < δ → δ < 1 → ∀ (i : family.Index),
    spec.dist.failProb (fun seed =>
      ∃ j : Fin k, ¬ GoalChan j δ i (fun t =>
        (stateProj j i (traceOf (family.world i) ((member j).agent seed) (family.start i) t).1,
         actProj j (traceOf (family.world i) ((member j).agent seed) (family.start i) t).2))) ≤ δ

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
  refine le_trans (spec.dist.failProb_mono fun seed _ hNotGoal => ?_)
    (split.jointSmallFailure δ hPos hLt1 i)
  apply Classical.byContradiction
  intro hNone
  apply hNotGoal
  refine split.goalOfChannels δ hPos hLt1 i _ (traceOf_validTrace _ _ _) fun j => ?_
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
    (cutoff freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PublicSolverClass iface Within)
    (constituents : UncomposedConstituents iface)
    (naiveWiring : SoundNaiveWiring iface Within)
    (candidate : SeededAgent Seed iface) : Prop where
  beforeHorizon : cutoff < spec.horizon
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
    ∀ w, w ≤ freezeWindow →
    (∀ seed, FreezesWithRecentWindowOnClass family (rival.agent seed) cutoff w) →
      ¬ MeetsHighProb spec rival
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
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (free : ∀ seed, IsExperienceFree (candidate.agent seed)) : False :=
  res.beatsExperienceFree candidate free res.candidateMeets

theorem StochasticHighProbResult.refuses_reactive {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (react : ∀ seed, IsReactive (candidate.agent seed)) : False :=
  res.beatsReactive candidate react res.candidateMeets

theorem StochasticHighProbResult.refuses_frozenWithWindow {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {w : ℕ} (hw : w ≤ freezeWindow)
    (frozen : ∀ seed, FreezesWithRecentWindowOnClass family (candidate.agent seed) cutoff w) :
    False :=
  res.beatsStopsLearning candidate res.candidateWithin w hw frozen res.candidateMeets

theorem StochasticHighProbResult.refuses_frozenWithWindow_le {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t w : ℕ} (ht : t ≤ cutoff) (hw : w ≤ freezeWindow)
    (frozen : ∀ seed, FreezesWithRecentWindowOnClass family (candidate.agent seed) t w) : False :=
  res.refuses_frozenWithWindow hw fun seed => (frozen seed).mono_time ht

theorem StochasticHighProbResult.refuses_frozen {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (frozen : ∀ seed, FreezesOnClass family (candidate.agent seed) cutoff) : False :=
  res.refuses_frozenWithWindow (Nat.zero_le freezeWindow) fun seed =>
    FreezesOnClass.freezesWithRecentWindow_zero (frozen seed)

theorem StochasticHighProbResult.refuses_frozen_le {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t : ℕ} (hle : t ≤ cutoff)
    (frozen : ∀ seed, FreezesOnClass family (candidate.agent seed) t) : False :=
  res.refuses_frozen fun seed => (frozen seed).mono hle

theorem StochasticHighProbResult.refuses_rewardOnly {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPerc : requirePerceiving = true)
    (blind : ∀ seed, IsRewardOnly family (candidate.agent seed)) : False :=
  res.beatsRewardOnly hPerc candidate blind res.candidateMeets

theorem StochasticHighProbResult.refuses_constituent {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (hMix : IsConstituentMixture constituents candidate) : False :=
  res.constituentsFail hScope candidate hMix res.candidateMeets

theorem StochasticHighProbResult.refuses_publicSolver {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPub : IsPublicSolverMixture publicSolvers candidate) : False :=
  res.beatsPublicSolver candidate hPub res.candidateMeets

theorem StochasticHighProbResult.refuses_naiveWiring {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (hNaive : IsNaiveWiringMixture naiveWiring candidate) : False :=
  res.naiveWiringFails hScope candidate hNaive res.candidateMeets

theorem StochasticHighProbResult.refuses_disjointUnion {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (hDecomp : HighProbDisjointUnionDecomposable spec constituents) : False :=
  res.nonDecomposable hScope hDecomp

theorem StochasticHighProbResult.refuses_factorizedProductGoal {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (split : HighProbParallelChannelFactorization spec constituents) : False :=
  res.nonFactorized hScope ⟨split⟩

structure PolyTask (piface : PolyInterface) where
  family : PolyWorldClass piface
  horizon : ℕ
  Goal : (index : family.Index) →
    (ℕ → (family.world index).State × PolyAction piface) → Prop
  withinHorizon : ∀ (index : family.Index)
    (tr₁ tr₂ : ℕ → (family.world index).State × PolyAction piface),
    (∀ t, t ≤ horizon → tr₁ t = tr₂ t) → Goal index tr₁ → Goal index tr₂
  sameWorld : ∀ (first second : family.Index)
    (hw : family.world first = family.world second),
    hw ▸ family.start first = family.start second →
    ∀ trace : ℕ → (family.world first).State × PolyAction piface,
      Goal first trace → Goal second (hw ▸ trace)

theorem PolyTask.goal_prefix_iff {piface : PolyInterface} (task : PolyTask piface)
    (index : task.family.Index)
    (tr₁ tr₂ : ℕ → (task.family.world index).State × PolyAction piface)
    (hEq : ∀ t, t ≤ task.horizon → tr₁ t = tr₂ t) :
    task.Goal index tr₁ ↔ task.Goal index tr₂ :=
  ⟨task.withinHorizon index tr₁ tr₂ hEq,
   task.withinHorizon index tr₂ tr₁ fun t ht => (hEq t ht).symm⟩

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
    (actProj_combine : ∀ (s : world.State), PolyReachable world start s →
      ∀ (j : Fin k) (acts : (j : Fin k) → ActChan j),
      (∀ j', ∃ a : PolyAction piface,
        PolyAction.Legal (world.percept s).available a ∧ actProj j' a = acts j') →
      actProj j (combine (world.percept s).available acts) = acts j)
    (j : Fin k)
    (StateChan : Type)
    (stateProj : world.State → StateChan)
    (stepChan : StateChan → ActChan j → StateChan)
    (nonInterfering : ∀ s, PolyReachable world start s →
      ∀ a, PolyAction.Legal (world.percept s).available a →
      stateProj (world.step s a) = stepChan (stateProj s) (actProj j a))
    (MemEquiv : (agents j).Memory → (agents j).Memory → Prop)
    (memEquiv_init : MemEquiv (agents j).initial (agents j).initial)
    (channelLocal : ∀ m₁ m₂ s₁ s₂,
      PolyReachable world start s₁ → PolyReachable world start s₂ →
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
      have hReachProd : PolyReachable world start (PolyKernel.stateAt world prod start t) :=
        polyStateAt_reachable world prod start t
      have hReachJ : PolyReachable world start (PolyKernel.stateAt world (agents j) start t) :=
        polyStateAt_reachable world (agents j) start t
      have hLoc := channelLocal
        (PolyKernel.memoryAt world prod start t j)
        (PolyKernel.memoryAt world (agents j) start t)
        (PolyKernel.stateAt world prod start t)
        (PolyKernel.stateAt world (agents j) start t) hReachProd hReachJ hM hS
      have hAct : actProj j (PolyKernel.actionAt world prod start t) =
          actProj j (PolyKernel.actionAt world (agents j) start t) := by
        change actProj j (combine (world.percept (PolyKernel.stateAt world prod start t)).available
          (fun j' => actProj j' ((agents j').act (PolyKernel.memoryAt world prod start t j')
            (world.percept (PolyKernel.stateAt world prod start t))).1)) = _
        rw [actProj_combine (PolyKernel.stateAt world prod start t) hReachProd j _ fun j' =>
          ⟨((agents j').act (PolyKernel.memoryAt world prod start t j')
            (world.percept (PolyKernel.stateAt world prod start t))).1,
            (agents j').legal _ _, rfl⟩]
        exact hLoc.1
      constructor
      · change stateProj (world.step (PolyKernel.stateAt world prod start t)
            (PolyKernel.actionAt world prod start t)) =
          stateProj (world.step (PolyKernel.stateAt world (agents j) start t)
            (PolyKernel.actionAt world (agents j) start t))
        rw [nonInterfering _ hReachProd _ (PolyKernel.actionAt_legal world prod start t),
          nonInterfering _ hReachJ _ (PolyKernel.actionAt_legal world (agents j) start t),
          hS, hAct]
      · exact hLoc.2
  funext t
  rcases hInv t with ⟨hS, hM⟩
  have hReachProd : PolyReachable world start (PolyKernel.stateAt world prod start t) :=
    polyStateAt_reachable world prod start t
  have hReachJ : PolyReachable world start (PolyKernel.stateAt world (agents j) start t) :=
    polyStateAt_reachable world (agents j) start t
  have hLoc := channelLocal
    (PolyKernel.memoryAt world prod start t j)
    (PolyKernel.memoryAt world (agents j) start t)
    (PolyKernel.stateAt world prod start t)
    (PolyKernel.stateAt world (agents j) start t) hReachProd hReachJ hM hS
  have hAct : actProj j (PolyKernel.actionAt world prod start t) =
      actProj j (PolyKernel.actionAt world (agents j) start t) := by
    change actProj j (combine (world.percept (PolyKernel.stateAt world prod start t)).available
      (fun j' => actProj j' ((agents j').act (PolyKernel.memoryAt world prod start t j')
        (world.percept (PolyKernel.stateAt world prod start t))).1)) = _
    rw [actProj_combine (PolyKernel.stateAt world prod start t) hReachProd j _ fun j' =>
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
  actProj_combine : ∀ (i : task.family.Index) (s : (task.family.world i).State),
    PolyReachable (task.family.world i) (task.family.start i) s →
    ∀ (j : Fin k) (acts : (j : Fin k) → ActChan j),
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
    (s : (task.family.world i).State),
    PolyReachable (task.family.world i) (task.family.start i) s →
    ∀ (a : PolyAction piface),
      PolyAction.Legal ((task.family.world i).percept s).available a →
      stateProj j i ((task.family.world i).step s a) =
        stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (constituents.agent (member j)).Memory →
    (constituents.agent (member j)).Memory → Prop
  memEquiv_init : ∀ j : Fin k,
    MemEquiv j (constituents.agent (member j)).initial (constituents.agent (member j)).initial
  channelLocal : ∀ (j : Fin k) (i : task.family.Index)
    (m₁ m₂ : (constituents.agent (member j)).Memory)
    (s₁ s₂ : (task.family.world i).State),
    PolyReachable (task.family.world i) (task.family.start i) s₁ →
    PolyReachable (task.family.world i) (task.family.start i) s₂ →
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
  goalOfChannels : ∀ (i : task.family.Index)
    (tr : ℕ → (task.family.world i).State × PolyAction piface),
    PolyValidTrace (task.family.world i) (task.family.start i) tr →
    (∀ j : Fin k, GoalChan j i (fun t => (stateProj j i (tr t).1, actProj j (tr t).2))) →
    task.Goal i tr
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
  refine split.goalOfChannels i _ (polyTraceOf_validTrace _ _ _) fun j => ?_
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
    (cutoff freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PolyPublicSolverClass piface Within)
    (constituents : PolyUncomposedConstituents piface)
    (naiveWiring : PolySoundNaiveWiring piface Within)
    (candidate : SeededPolyAgent Seed piface) : Prop where
  beforeHorizon : cutoff < task.horizon
  candidateMeets : PolyDeterministicMeets task candidate
  candidateWithin : ∀ seed, Within (candidate.agent seed)
  beatsExperienceFree : ∀ rival, PolyExperienceFree rival → PolyDeterministicFails task rival
  beatsReactive : ∀ rival, PolyReactive rival → PolyDeterministicFails task rival
  beatsRewardOnly : requirePerceiving = true →
    ∀ rival, PolyRunsAsRewardOnly task.family rival → PolyDeterministicFails task rival
  beatsStopsLearning : ∀ rival, Within rival →
    ∀ w, w ≤ freezeWindow → PolyFreezesWithWindowOnClass task.family rival cutoff w →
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
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) (free : PolyExperienceFree (candidate.agent seed)) : False := by
  obtain ⟨index, hFail⟩ := res.beatsExperienceFree (candidate.agent seed) free
  exact hFail (res.candidateMeets seed index)

theorem PolyResult.refuses_reactive {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) (react : PolyReactive (candidate.agent seed)) : False := by
  obtain ⟨index, hFail⟩ := res.beatsReactive (candidate.agent seed) react
  exact hFail (res.candidateMeets seed index)

theorem PolyResult.refuses_frozenWithWindow {Seed : Type} [Nonempty Seed]
    {piface : PolyInterface} {scope : Frame2Scope} {task : PolyTask piface}
    {Within : PolyAgent piface → Prop} {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) {w : ℕ} (hw : w ≤ freezeWindow)
    (frozen : PolyFreezesWithWindowOnClass task.family (candidate.agent seed) cutoff w) :
    False := by
  obtain ⟨index, hFail⟩ :=
    res.beatsStopsLearning (candidate.agent seed) (res.candidateWithin seed) w hw frozen
  exact hFail (res.candidateMeets seed index)

theorem PolyResult.refuses_frozenWithWindow_le {Seed : Type} [Nonempty Seed]
    {piface : PolyInterface} {scope : Frame2Scope} {task : PolyTask piface}
    {Within : PolyAgent piface → Prop} {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) {t w : ℕ} (ht : t ≤ cutoff) (hw : w ≤ freezeWindow)
    (frozen : PolyFreezesWithWindowOnClass task.family (candidate.agent seed) t w) : False :=
  res.refuses_frozenWithWindow seed hw (frozen.mono_time ht)

theorem PolyResult.refuses_frozen {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed)
    (frozen : PolyFreezesOnClass task.family (candidate.agent seed) cutoff) : False :=
  res.refuses_frozenWithWindow seed (Nat.zero_le freezeWindow) frozen.freezesWithWindow_zero

theorem PolyResult.refuses_frozen_le {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) {t : ℕ} (hle : t ≤ cutoff)
    (frozen : PolyFreezesOnClass task.family (candidate.agent seed) t) : False :=
  res.refuses_frozen seed (frozen.mono hle)

theorem PolyResult.refuses_rewardOnly {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hPerc : requirePerceiving = true) (seed : Seed)
    (blind : PolyRunsAsRewardOnly task.family (candidate.agent seed)) : False := by
  obtain ⟨index, hFail⟩ := res.beatsRewardOnly hPerc (candidate.agent seed) blind
  exact hFail (res.candidateMeets seed index)

theorem PolyResult.refuses_constituent {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB) (seed : Seed) (c : constituents.ConstituentId)
    (hEq : candidate.agent seed = constituents.agent c) : False := by
  obtain ⟨index, hFail⟩ := res.constituentsFail hScope c
  rw [← hEq] at hFail
  exact hFail (res.candidateMeets seed index)

theorem PolyResult.refuses_publicSolver {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (seed : Seed) (p : publicSolvers.Params) (hadm : publicSolvers.Admissible p)
    (hEq : candidate.agent seed = publicSolvers.solver p) : False := by
  obtain ⟨index, hFail⟩ := res.beatsPublicSolver p hadm
  rw [← hEq] at hFail
  exact hFail (res.candidateMeets seed index)

theorem PolyResult.refuses_naiveWiring {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (seed : Seed) (p : naiveWiring.Params) (hadm : naiveWiring.Admissible p)
    (hEq : candidate.agent seed = naiveWiring.wired p) : False := by
  obtain ⟨index, hFail⟩ := res.naiveWiringFails hScope p hadm
  rw [← hEq] at hFail
  exact hFail (res.candidateMeets seed index)

theorem PolyResult.refuses_disjointUnion {Seed : Type} [Nonempty Seed]
    {piface : PolyInterface} {scope : Frame2Scope} {task : PolyTask piface}
    {Within : PolyAgent piface → Prop} {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (hDecomp : PolyDisjointUnionDecomposable task constituents) : False :=
  res.nonDecomposable hScope hDecomp

theorem PolyResult.refuses_factorizedProductGoal {Seed : Type} [Nonempty Seed]
    {piface : PolyInterface} {scope : Frame2Scope} {task : PolyTask piface}
    {Within : PolyAgent piface → Prop} {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (split : PolyParallelChannelFactorization task constituents) : False :=
  res.nonFactorized hScope ⟨split⟩

def IsPolyPublicSolverMixture {Seed : Type} {piface : PolyInterface}
    {Within : PolyAgent piface → Prop}
    (publicSolvers : PolyPublicSolverClass piface Within)
    (rival : SeededPolyAgent Seed piface) : Prop :=
  ∀ seed, ∃ p, publicSolvers.Admissible p ∧ rival.agent seed = publicSolvers.solver p

def IsPolyConstituentMixture {Seed : Type} {piface : PolyInterface}
    (constituents : PolyUncomposedConstituents piface)
    (rival : SeededPolyAgent Seed piface) : Prop :=
  ∀ seed, ∃ c : constituents.ConstituentId, rival.agent seed = constituents.agent c

def IsPolyNaiveWiringMixture {Seed : Type} {piface : PolyInterface}
    {Within : PolyAgent piface → Prop}
    (naiveWiring : PolySoundNaiveWiring piface Within)
    (rival : SeededPolyAgent Seed piface) : Prop :=
  ∀ seed, ∃ p, naiveWiring.Admissible p ∧ rival.agent seed = naiveWiring.wired p

def seededParallelProductPolyK {Seed : Type} {piface : PolyInterface} {k : ℕ}
    (agents : (j : Fin k) → SeededPolyAgent Seed piface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → PolyAction piface → ActChan j)
    (combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface)
    (combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
      (∀ j, ∃ a : PolyAction piface, PolyAction.Legal mask a ∧ actProj j a = acts j) →
      PolyAction.Legal mask (combine mask acts)) :
    SeededPolyAgent Seed piface where
  agent seed :=
    parallelProductPolyAgentK (fun j => (agents j).agent seed) ActChan actProj combine combineLegal

structure PolyExpectedRegretSpec (Seed : Type) (piface : PolyInterface)
    (family : PolyWorldClass piface) where
  dist : SeedDist Seed
  regret : (index : family.Index) → (horizon : ℕ) →
    (ℕ → (family.world index).State × PolyAction piface) → ℚ
  regretNonneg : ∀ index horizon trace, 0 ≤ regret index horizon trace
  minHorizon : ℕ
  withinHorizon : ∀ index horizon, minHorizon ≤ horizon →
    ∀ tr₁ tr₂ : ℕ → (family.world index).State × PolyAction piface,
      (∀ t, t ≤ horizon → tr₁ t = tr₂ t) →
      regret index horizon tr₁ = regret index horizon tr₂
  bound : ℕ → ℚ
  sameWorld : ∀ (first second : family.Index)
    (hw : family.world first = family.world second),
    hw ▸ family.start first = family.start second →
    ∀ (horizon : ℕ) (trace : ℕ → (family.world first).State × PolyAction piface),
      regret second horizon (hw ▸ trace) = regret first horizon trace

def PolyMeetsExpectedRegret {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyExpectedRegretSpec Seed piface family)
    (candidate : SeededPolyAgent Seed piface) : Prop :=
  ∀ index horizon, spec.minHorizon ≤ horizon →
    spec.dist.expect (fun seed => spec.regret index horizon
      (polyTraceOf (family.world index) (candidate.agent seed) (family.start index))) ≤
      spec.bound horizon

def PolyExpectedRegretSpec.upTo {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyExpectedRegretSpec Seed piface family)
    (maxHorizon : ℕ) :
    PolyExpectedRegretSpec Seed piface family where
  dist := spec.dist
  regret index h trace :=
    if spec.minHorizon ≤ h ∧ h ≤ maxHorizon then spec.regret index h trace else 0
  regretNonneg index h trace := by
    by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
    · simp only [hActive]
      exact spec.regretNonneg index h trace
    · simp only [hActive, ↓reduceIte, le_rfl]
  minHorizon := spec.minHorizon
  withinHorizon index h hMin tr₁ tr₂ hEq := by
    by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
    · simp only [hActive]
      exact spec.withinHorizon index h hMin tr₁ tr₂ hEq
    · simp only [hActive, ↓reduceIte]
  bound h := if spec.minHorizon ≤ h ∧ h ≤ maxHorizon then spec.bound h else 0
  sameWorld first second hw hStart h trace := by
    by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
    · simp only [hActive]
      exact spec.sameWorld first second hw hStart h trace
    · simp only [hActive, ↓reduceIte]

theorem PolyExpectedRegretSpec.upTo_prefix_eq {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyExpectedRegretSpec Seed piface family)
    (maxHorizon : ℕ) (index : family.Index) (h : ℕ)
    (tr₁ tr₂ : ℕ → (family.world index).State × PolyAction piface)
    (hEq : ∀ t, t ≤ maxHorizon → tr₁ t = tr₂ t) :
    (spec.upTo maxHorizon).regret index h tr₁ = (spec.upTo maxHorizon).regret index h tr₂ := by
  dsimp only [PolyExpectedRegretSpec.upTo]
  by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
  · simp only [hActive]
    exact spec.withinHorizon index h hActive.1 tr₁ tr₂ fun t ht => hEq t (Nat.le_trans ht hActive.2)
  · simp only [hActive, ↓reduceIte]

theorem PolyMeetsExpectedRegret.upTo {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} {spec : PolyExpectedRegretSpec Seed piface family}
    {candidate : SeededPolyAgent Seed piface}
    (meets : PolyMeetsExpectedRegret spec candidate) (maxHorizon : ℕ) :
    PolyMeetsExpectedRegret (spec.upTo maxHorizon) candidate := by
  intro index h hMin
  dsimp only [PolyExpectedRegretSpec.upTo]
  by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
  · simp only [hActive]
    exact meets index h hMin
  · simp only [hActive, ↓reduceIte, spec.dist.expect_const, le_rfl]

theorem polyMeetsExpectedRegret_upTo_iff {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyExpectedRegretSpec Seed piface family)
    (maxHorizon : ℕ) (candidate : SeededPolyAgent Seed piface) :
    PolyMeetsExpectedRegret (spec.upTo maxHorizon) candidate ↔
      ∀ index h, spec.minHorizon ≤ h → h ≤ maxHorizon →
        spec.dist.expect (fun seed => spec.regret index h
          (polyTraceOf (family.world index) (candidate.agent seed) (family.start index))) ≤
          spec.bound h := by
  constructor
  · intro hMeets index h hMin hLe
    have hAt := hMeets index h hMin
    have hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon := ⟨hMin, hLe⟩
    simpa [PolyExpectedRegretSpec.upTo, hActive] using hAt
  · intro hUpTo index h hMin
    dsimp only [PolyExpectedRegretSpec.upTo]
    by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
    · simp only [hActive]
      exact hUpTo index h hMin hActive.2
    · simp only [hActive, ↓reduceIte, spec.dist.expect_const, le_rfl]

def PolyFailsExpectedRegret {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyExpectedRegretSpec Seed piface family)
    (rival : PolyAgent piface) : Prop :=
  ∃ index horizon, spec.minHorizon ≤ horizon ∧
    spec.bound horizon < spec.regret index horizon
      (polyTraceOf (family.world index) rival (family.start index))

theorem polyFailsExpectedRegret_not_meets_const {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyExpectedRegretSpec Seed piface family)
    (rival : PolyAgent piface) (fails : PolyFailsExpectedRegret spec rival) :
    ¬ PolyMeetsExpectedRegret spec ⟨fun _ => rival⟩ := by
  intro meets
  obtain ⟨index, horizon, hMin, hLt⟩ := fails
  have hLe := meets index horizon hMin
  dsimp only at hLe
  rw [spec.dist.expect_const] at hLe
  exact absurd (lt_of_lt_of_le hLt hLe) (lt_irrefl _)

def PolyExpectedRegretDisjointUnionDecomposable {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyExpectedRegretSpec Seed piface family)
    (constituents : PolyUncomposedConstituents piface) : Prop :=
  ∃ cover : family.Index → SeededPolyAgent Seed piface,
    (∀ i, IsPolyConstituentMixture constituents (cover i)) ∧
    (∀ i horizon, spec.minHorizon ≤ horizon →
      spec.dist.expect (fun s => spec.regret i horizon
        (polyTraceOf (family.world i) ((cover i).agent s) (family.start i))) ≤
          spec.bound horizon)

def PolyExpectedRegretNonDecomposableOver {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyExpectedRegretSpec Seed piface family)
    (constituents : PolyUncomposedConstituents piface) : Prop :=
  ¬ PolyExpectedRegretDisjointUnionDecomposable spec constituents

theorem PolyExpectedRegretDisjointUnionDecomposable.upTo {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} {spec : PolyExpectedRegretSpec Seed piface family}
    {constituents : PolyUncomposedConstituents piface}
    (hDecomp : PolyExpectedRegretDisjointUnionDecomposable spec constituents) (maxHorizon : ℕ) :
    PolyExpectedRegretDisjointUnionDecomposable (spec.upTo maxHorizon) constituents := by
  obtain ⟨cover, hMix, hLe⟩ := hDecomp
  refine ⟨cover, hMix, fun i h hMin => ?_⟩
  dsimp only [PolyExpectedRegretSpec.upTo]
  by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
  · simp only [hActive]
    exact hLe i h hMin
  · simp only [hActive, ↓reduceIte, spec.dist.expect_const, le_rfl]

structure PolyExpectedRegretParallelChannelFactorization {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyExpectedRegretSpec Seed piface family)
    (constituents : PolyUncomposedConstituents piface) : Type 1 where
  k : ℕ
  member : Fin k → SeededPolyAgent Seed piface
  memberMix : ∀ j : Fin k, IsPolyConstituentMixture constituents (member j)
  ActChan : Fin k → Type
  actProj : (j : Fin k) → PolyAction piface → ActChan j
  combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface
  combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
    (∀ j, ∃ a : PolyAction piface, PolyAction.Legal mask a ∧ actProj j a = acts j) →
    PolyAction.Legal mask (combine mask acts)
  actProj_combine : ∀ (i : family.Index) (s : (family.world i).State),
    PolyReachable (family.world i) (family.start i) s →
    ∀ (j : Fin k) (acts : (j : Fin k) → ActChan j),
    (∀ j', ∃ a : PolyAction piface,
      PolyAction.Legal ((family.world i).percept s).available a ∧ actProj j' a = acts j') →
    actProj j (combine ((family.world i).percept s).available acts) = acts j
  StateChan : Fin k → family.Index → Type
  stateProj : (j : Fin k) → (i : family.Index) → (family.world i).State → StateChan j i
  stepChan : (j : Fin k) → (i : family.Index) → StateChan j i → ActChan j → StateChan j i
  nonInterfering : ∀ (j : Fin k) (i : family.Index)
    (s : (family.world i).State),
    PolyReachable (family.world i) (family.start i) s →
    ∀ (a : PolyAction piface),
      PolyAction.Legal ((family.world i).percept s).available a →
      stateProj j i ((family.world i).step s a) =
        stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (seed : Seed) →
    ((member j).agent seed).Memory → ((member j).agent seed).Memory → Prop
  memEquiv_init : ∀ (j : Fin k) (seed : Seed),
    MemEquiv j seed ((member j).agent seed).initial ((member j).agent seed).initial
  channelLocal : ∀ (j : Fin k) (seed : Seed) (i : family.Index)
    (m₁ m₂ : ((member j).agent seed).Memory) (s₁ s₂ : (family.world i).State),
    PolyReachable (family.world i) (family.start i) s₁ →
    PolyReachable (family.world i) (family.start i) s₂ →
    MemEquiv j seed m₁ m₂ →
    stateProj j i s₁ = stateProj j i s₂ →
    actProj j (((member j).agent seed).act m₁ ((family.world i).percept s₁)).1 =
      actProj j (((member j).agent seed).act m₂ ((family.world i).percept s₂)).1 ∧
    MemEquiv j seed (((member j).agent seed).act m₁ ((family.world i).percept s₁)).2
      (((member j).agent seed).act m₂ ((family.world i).percept s₂)).2
  regretChan : (j : Fin k) → (i : family.Index) → ℕ →
    (ℕ → StateChan j i × ActChan j) → ℚ
  regretLeSum : ∀ (i : family.Index) (horizon : ℕ), spec.minHorizon ≤ horizon →
    ∀ (tr : ℕ → (family.world i).State × PolyAction piface),
    PolyValidTrace (family.world i) (family.start i) tr →
    spec.regret i horizon tr ≤
      finSum (fun j => regretChan j i horizon
        (fun t => (stateProj j i (tr t).1, actProj j (tr t).2)))
  jointExpectBound : ∀ (i : family.Index) (horizon : ℕ), spec.minHorizon ≤ horizon →
    spec.dist.expect (fun seed => finSum (fun j => regretChan j i horizon
      (fun t =>
        (stateProj j i (polyTraceOf (family.world i) ((member j).agent seed) (family.start i) t).1,
         actProj j (polyTraceOf (family.world i) ((member j).agent seed) (family.start i) t).2)))) ≤
      spec.bound horizon

def PolyExpectedRegretParallelChannelFactorization.parallelProduct {Seed : Type}
    {piface : PolyInterface} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family}
    {constituents : PolyUncomposedConstituents piface}
    (split : PolyExpectedRegretParallelChannelFactorization spec constituents) :
    SeededPolyAgent Seed piface :=
  seededParallelProductPolyK split.member split.ActChan split.actProj split.combine
    split.combineLegal

theorem PolyExpectedRegretParallelChannelFactorization.parallelProduct_meets {Seed : Type}
    {piface : PolyInterface} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family}
    {constituents : PolyUncomposedConstituents piface}
    (split : PolyExpectedRegretParallelChannelFactorization spec constituents) :
    PolyMeetsExpectedRegret spec split.parallelProduct := by
  intro i horizon hMin
  have hPoint : ∀ seed,
      spec.regret i horizon
          (polyTraceOf (family.world i) (split.parallelProduct.agent seed) (family.start i)) ≤
        finSum (fun j => split.regretChan j i horizon
          (fun t =>
            (split.stateProj j i (polyTraceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t).1,
             split.actProj j (polyTraceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t).2))) := by
    intro seed
    have hLe := split.regretLeSum i horizon hMin
      (polyTraceOf (family.world i) (split.parallelProduct.agent seed) (family.start i))
      (polyTraceOf_validTrace (family.world i) (split.parallelProduct.agent seed) (family.start i))
    have hEq :
        finSum (fun j => split.regretChan j i horizon
          (fun t =>
            (split.stateProj j i (polyTraceOf (family.world i) (split.parallelProduct.agent seed)
              (family.start i) t).1,
             split.actProj j (polyTraceOf (family.world i) (split.parallelProduct.agent seed)
              (family.start i) t).2))) =
        finSum (fun j => split.regretChan j i horizon
          (fun t =>
            (split.stateProj j i (polyTraceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t).1,
             split.actProj j (polyTraceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t).2))) := by
      refine finSum_congr fun j => congrArg (split.regretChan j i horizon) ?_
      exact parallelProductPolyAgentK_chanTrace_eq
        (fun j' => (split.member j').agent seed) split.ActChan split.actProj split.combine
        split.combineLegal (family.world i) (family.start i) (split.actProj_combine i) j
        (split.StateChan j i) (split.stateProj j i) (split.stepChan j i) (split.nonInterfering j i)
        (split.MemEquiv j seed) (split.memEquiv_init j seed) (split.channelLocal j seed i)
    rwa [hEq] at hLe
  exact le_trans (spec.dist.expect_mono fun s _ => hPoint s) (split.jointExpectBound i horizon hMin)

theorem PolyExpectedRegretParallelChannelFactorization.parallelProduct_experienceFree {Seed : Type}
    {piface : PolyInterface} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family}
    {constituents : PolyUncomposedConstituents piface}
    (split : PolyExpectedRegretParallelChannelFactorization spec constituents)
    (allFree : ∀ c : constituents.ConstituentId, PolyExperienceFree (constituents.agent c)) :
    ∀ seed, PolyExperienceFree (split.parallelProduct.agent seed) := fun seed =>
  parallelProductPolyAgentK_experienceFree (fun j => (split.member j).agent seed)
    split.ActChan split.actProj split.combine split.combineLegal fun j => by
      obtain ⟨c, hEq⟩ := split.memberMix j seed
      rw [hEq]
      exact allFree c

def PolyExpectedRegretParallelChannelFactorization.upTo {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} {spec : PolyExpectedRegretSpec Seed piface family}
    {constituents : PolyUncomposedConstituents piface}
    (split : PolyExpectedRegretParallelChannelFactorization spec constituents) (maxHorizon : ℕ) :
    PolyExpectedRegretParallelChannelFactorization (spec.upTo maxHorizon) constituents where
  k := split.k
  member := split.member
  memberMix := split.memberMix
  ActChan := split.ActChan
  actProj := split.actProj
  combine := split.combine
  combineLegal := split.combineLegal
  actProj_combine := split.actProj_combine
  StateChan := split.StateChan
  stateProj := split.stateProj
  stepChan := split.stepChan
  nonInterfering := split.nonInterfering
  MemEquiv := split.MemEquiv
  memEquiv_init := split.memEquiv_init
  channelLocal := split.channelLocal
  regretChan j i h tr :=
    if spec.minHorizon ≤ h ∧ h ≤ maxHorizon then split.regretChan j i h tr else 0
  regretLeSum i h hMin tr hValid := by
    by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
    · simp only [PolyExpectedRegretSpec.upTo, hActive]
      exact split.regretLeSum i h hMin tr hValid
    · simp only [PolyExpectedRegretSpec.upTo, hActive, ↓reduceIte, finSum_zero, le_rfl]
  jointExpectBound i h hMin := by
    by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
    · simp only [PolyExpectedRegretSpec.upTo, hActive]
      exact split.jointExpectBound i h hMin
    · simp only [PolyExpectedRegretSpec.upTo, hActive, ↓reduceIte, finSum_zero,
        spec.dist.expect_const, le_rfl]

def PolyExpectedRegretNonFactorizedOver {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyExpectedRegretSpec Seed piface family)
    (constituents : PolyUncomposedConstituents piface) : Prop :=
  ¬ Nonempty (PolyExpectedRegretParallelChannelFactorization spec constituents)

structure PolyExpectedRegretResult {Seed : Type} {piface : PolyInterface}
    (scope : Frame2Scope) (family : PolyWorldClass piface)
    (spec : PolyExpectedRegretSpec Seed piface family) (Within : PolyAgent piface → Prop)
    (cutoff horizon freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PolyPublicSolverClass piface Within)
    (constituents : PolyUncomposedConstituents piface)
    (naiveWiring : PolySoundNaiveWiring piface Within)
    (candidate : SeededPolyAgent Seed piface) : Prop where
  beforeHorizon : cutoff < horizon
  horizonActive : spec.minHorizon ≤ horizon
  candidateMeets : PolyMeetsExpectedRegret spec candidate
  candidateWithin : ∀ seed, Within (candidate.agent seed)
  beatsExperienceFree : ∀ rival : SeededPolyAgent Seed piface,
    (∀ seed, PolyExperienceFree (rival.agent seed)) →
      ¬ PolyMeetsExpectedRegret (spec.upTo horizon) rival
  beatsReactive : ∀ rival : SeededPolyAgent Seed piface,
    (∀ seed, PolyReactive (rival.agent seed)) →
      ¬ PolyMeetsExpectedRegret (spec.upTo horizon) rival
  beatsRewardOnly : requirePerceiving = true → ∀ rival : SeededPolyAgent Seed piface,
    (∀ seed, PolyRunsAsRewardOnly family (rival.agent seed)) →
      ¬ PolyMeetsExpectedRegret (spec.upTo horizon) rival
  beatsStopsLearning : ∀ rival : SeededPolyAgent Seed piface,
    (∀ seed, Within (rival.agent seed)) →
    ∀ w, w ≤ freezeWindow →
    (∀ seed, PolyFreezesWithWindowOnClass family (rival.agent seed) cutoff w) →
      ¬ PolyMeetsExpectedRegret (spec.upTo horizon) rival
  beatsPublicSolver : ∀ rival : SeededPolyAgent Seed piface,
    IsPolyPublicSolverMixture publicSolvers rival →
      ¬ PolyMeetsExpectedRegret (spec.upTo horizon) rival
  constituentsNonempty : scope ≠ .monolithicTrackB → Nonempty constituents.ConstituentId
  constituentsFail : scope ≠ .monolithicTrackB → ∀ rival : SeededPolyAgent Seed piface,
    IsPolyConstituentMixture constituents rival →
      ¬ PolyMeetsExpectedRegret (spec.upTo horizon) rival
  naiveWiringFails : scope ≠ .monolithicTrackB → ∀ rival : SeededPolyAgent Seed piface,
    IsPolyNaiveWiringMixture naiveWiring rival →
      ¬ PolyMeetsExpectedRegret (spec.upTo horizon) rival
  nonDecomposable : scope ≠ .monolithicTrackB →
    PolyExpectedRegretNonDecomposableOver (spec.upTo horizon) constituents
  nonFactorized : scope ≠ .monolithicTrackB →
    PolyExpectedRegretNonFactorizedOver (spec.upTo horizon) constituents

theorem PolyExpectedRegretResult.refuses_experienceFree {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (free : ∀ seed, PolyExperienceFree (candidate.agent seed)) : False :=
  res.beatsExperienceFree candidate free (res.candidateMeets.upTo horizon)

theorem PolyExpectedRegretResult.refuses_reactive {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (react : ∀ seed, PolyReactive (candidate.agent seed)) : False :=
  res.beatsReactive candidate react (res.candidateMeets.upTo horizon)

theorem PolyExpectedRegretResult.refuses_frozenWithWindow {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {w : ℕ} (hw : w ≤ freezeWindow)
    (frozen : ∀ seed, PolyFreezesWithWindowOnClass family (candidate.agent seed) cutoff w) :
    False :=
  res.beatsStopsLearning candidate res.candidateWithin w hw frozen
    (res.candidateMeets.upTo horizon)

theorem PolyExpectedRegretResult.refuses_frozenWithWindow_le {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t w : ℕ} (ht : t ≤ cutoff) (hw : w ≤ freezeWindow)
    (frozen : ∀ seed, PolyFreezesWithWindowOnClass family (candidate.agent seed) t w) : False :=
  res.refuses_frozenWithWindow hw fun seed => (frozen seed).mono_time ht

theorem PolyExpectedRegretResult.refuses_frozen {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (frozen : ∀ seed, PolyFreezesOnClass family (candidate.agent seed) cutoff) : False :=
  res.refuses_frozenWithWindow (Nat.zero_le freezeWindow) fun seed =>
    (frozen seed).freezesWithWindow_zero

theorem PolyExpectedRegretResult.refuses_frozen_le {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t : ℕ} (hle : t ≤ cutoff)
    (frozen : ∀ seed, PolyFreezesOnClass family (candidate.agent seed) t) : False :=
  res.refuses_frozen fun seed => (frozen seed).mono hle

theorem PolyExpectedRegretResult.refuses_rewardOnly {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPerc : requirePerceiving = true)
    (blind : ∀ seed, PolyRunsAsRewardOnly family (candidate.agent seed)) : False :=
  res.beatsRewardOnly hPerc candidate blind (res.candidateMeets.upTo horizon)

theorem PolyExpectedRegretResult.refuses_constituent {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (hMix : IsPolyConstituentMixture constituents candidate) : False :=
  res.constituentsFail hScope candidate hMix (res.candidateMeets.upTo horizon)

theorem PolyExpectedRegretResult.refuses_publicSolver {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPub : IsPolyPublicSolverMixture publicSolvers candidate) : False :=
  res.beatsPublicSolver candidate hPub (res.candidateMeets.upTo horizon)

theorem PolyExpectedRegretResult.refuses_naiveWiring {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (hNaive : IsPolyNaiveWiringMixture naiveWiring candidate) : False :=
  res.naiveWiringFails hScope candidate hNaive (res.candidateMeets.upTo horizon)

theorem PolyExpectedRegretResult.refuses_disjointUnion {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (hDecomp : PolyExpectedRegretDisjointUnionDecomposable spec constituents) : False :=
  res.nonDecomposable hScope (hDecomp.upTo horizon)

theorem PolyExpectedRegretResult.refuses_factorizedGoal {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (split : PolyExpectedRegretParallelChannelFactorization spec constituents) : False :=
  res.nonFactorized hScope ⟨split.upTo horizon⟩

theorem PolyExpectedRegretResult.impossible_of_vacuous_upTo {Seed : Type}
    {piface : PolyInterface} {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (hVac : ∀ index h, spec.minHorizon ≤ h → h ≤ horizon →
      ∀ tr, spec.regret index h tr ≤ spec.bound h) :
    ¬ PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate := by
  intro res
  let stub : PolyAgent piface :=
    { Memory := Unit
      initial := ()
      act _ percept := (percept.available.firstLegal, ())
      legal _ percept := percept.available.firstLegal_allowed }
  have hFree : ∀ _ : Seed, PolyExperienceFree stub := fun _ => ⟨id, fun _ _ => rfl⟩
  refine res.beatsExperienceFree ⟨fun _ => stub⟩ hFree ?_
  rw [polyMeetsExpectedRegret_upTo_iff]
  intro index h hMin hLe
  calc spec.dist.expect (fun _ => spec.regret index h
        (polyTraceOf (family.world index) stub (family.start index)))
      ≤ spec.dist.expect (fun _ => spec.bound h) :=
        spec.dist.expect_mono fun _ _ => hVac index h hMin hLe _
    _ = spec.bound h := spec.dist.expect_const (spec.bound h)

structure PolyHighProbSpec (Seed : Type) (piface : PolyInterface)
    (family : PolyWorldClass piface) where
  dist : SeedDist Seed
  horizon : ℕ
  GoalAt : ℚ → (index : family.Index) →
    (ℕ → (family.world index).State × PolyAction piface) → Prop
  withinHorizon : ∀ (δ : ℚ) (index : family.Index)
    (tr₁ tr₂ : ℕ → (family.world index).State × PolyAction piface),
    (∀ t, t ≤ horizon → tr₁ t = tr₂ t) → GoalAt δ index tr₁ → GoalAt δ index tr₂
  sameWorld : ∀ (δ : ℚ) (first second : family.Index)
    (hw : family.world first = family.world second),
    hw ▸ family.start first = family.start second →
    ∀ trace : ℕ → (family.world first).State × PolyAction piface,
      GoalAt δ first trace → GoalAt δ second (hw ▸ trace)

def PolyHighProbSpec.ofPolyTask {Seed : Type} {piface : PolyInterface}
    (task : PolyTask piface) (dist : SeedDist Seed) :
    PolyHighProbSpec Seed piface task.family where
  dist := dist
  horizon := task.horizon
  GoalAt _ := task.Goal
  withinHorizon _ := task.withinHorizon
  sameWorld _ := task.sameWorld

def PolyMeetsHighProb {Seed : Type} {piface : PolyInterface} {family : PolyWorldClass piface}
    (spec : PolyHighProbSpec Seed piface family) (candidate : SeededPolyAgent Seed piface) : Prop :=
  ∀ δ : ℚ, 0 < δ → δ < 1 → ∀ index,
    spec.dist.failProb (fun seed =>
      ¬ spec.GoalAt δ index (polyTraceOf (family.world index) (candidate.agent seed)
        (family.start index))) ≤ δ

def PolyFailsHighProb {Seed : Type} {piface : PolyInterface} {family : PolyWorldClass piface}
    (spec : PolyHighProbSpec Seed piface family) (rival : PolyAgent piface) : Prop :=
  ∃ δ : ℚ, 0 < δ ∧ δ < 1 ∧ ∃ index,
    ¬ spec.GoalAt δ index (polyTraceOf (family.world index) rival (family.start index))

theorem polyDeterministic_implies_highProb {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    (task : PolyTask piface) (dist : SeedDist Seed) (candidate : SeededPolyAgent Seed piface)
    (meets : PolyDeterministicMeets task candidate) :
    PolyMeetsHighProb (PolyHighProbSpec.ofPolyTask task dist) candidate := by
  intro δ hPos _ index
  have hLe : dist.failProb (fun seed =>
      ¬ task.Goal index (polyTraceOf (task.family.world index) (candidate.agent seed)
        (task.family.start index))) ≤ dist.failProb (fun _ => False) :=
    dist.failProb_mono fun seed _ hFail => hFail (meets seed index)
  rw [dist.failProb_empty] at hLe
  exact le_trans hLe (le_of_lt hPos)

theorem polyFailsHighProb_not_meets_const {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyHighProbSpec Seed piface family)
    (rival : PolyAgent piface) (fails : PolyFailsHighProb spec rival) :
    ¬ PolyMeetsHighProb spec ⟨fun _ => rival⟩ := by
  intro meets
  obtain ⟨δ, hPos, hLt1, index, hFail⟩ := fails
  have hSmall := meets δ hPos hLt1 index
  have hOneLe : (1 : ℚ) ≤ δ := by
    rw [← spec.dist.failProb_univ]
    exact le_trans (spec.dist.failProb_mono fun _ _ _ => hFail) hSmall
  exact not_lt_of_ge hOneLe hLt1

def PolyHighProbDisjointUnionDecomposable {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyHighProbSpec Seed piface family)
    (constituents : PolyUncomposedConstituents piface) : Prop :=
  ∃ cover : family.Index → SeededPolyAgent Seed piface,
    (∀ i, IsPolyConstituentMixture constituents (cover i)) ∧
    (∀ δ : ℚ, 0 < δ → δ < 1 → ∀ i,
      spec.dist.failProb (fun s =>
        ¬ spec.GoalAt δ i (polyTraceOf (family.world i) ((cover i).agent s) (family.start i))) ≤ δ)

def PolyHighProbNonDecomposableOver {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyHighProbSpec Seed piface family)
    (constituents : PolyUncomposedConstituents piface) : Prop :=
  ¬ PolyHighProbDisjointUnionDecomposable spec constituents

structure PolyHighProbParallelChannelFactorization {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyHighProbSpec Seed piface family)
    (constituents : PolyUncomposedConstituents piface) : Type 1 where
  k : ℕ
  member : Fin k → SeededPolyAgent Seed piface
  memberMix : ∀ j : Fin k, IsPolyConstituentMixture constituents (member j)
  ActChan : Fin k → Type
  actProj : (j : Fin k) → PolyAction piface → ActChan j
  combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface
  combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
    (∀ j, ∃ a : PolyAction piface, PolyAction.Legal mask a ∧ actProj j a = acts j) →
    PolyAction.Legal mask (combine mask acts)
  actProj_combine : ∀ (i : family.Index) (s : (family.world i).State),
    PolyReachable (family.world i) (family.start i) s →
    ∀ (j : Fin k) (acts : (j : Fin k) → ActChan j),
    (∀ j', ∃ a : PolyAction piface,
      PolyAction.Legal ((family.world i).percept s).available a ∧ actProj j' a = acts j') →
    actProj j (combine ((family.world i).percept s).available acts) = acts j
  StateChan : Fin k → family.Index → Type
  stateProj : (j : Fin k) → (i : family.Index) → (family.world i).State → StateChan j i
  stepChan : (j : Fin k) → (i : family.Index) → StateChan j i → ActChan j → StateChan j i
  nonInterfering : ∀ (j : Fin k) (i : family.Index)
    (s : (family.world i).State),
    PolyReachable (family.world i) (family.start i) s →
    ∀ (a : PolyAction piface),
      PolyAction.Legal ((family.world i).percept s).available a →
      stateProj j i ((family.world i).step s a) =
        stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (seed : Seed) →
    ((member j).agent seed).Memory → ((member j).agent seed).Memory → Prop
  memEquiv_init : ∀ (j : Fin k) (seed : Seed),
    MemEquiv j seed ((member j).agent seed).initial ((member j).agent seed).initial
  channelLocal : ∀ (j : Fin k) (seed : Seed) (i : family.Index)
    (m₁ m₂ : ((member j).agent seed).Memory) (s₁ s₂ : (family.world i).State),
    PolyReachable (family.world i) (family.start i) s₁ →
    PolyReachable (family.world i) (family.start i) s₂ →
    MemEquiv j seed m₁ m₂ →
    stateProj j i s₁ = stateProj j i s₂ →
    actProj j (((member j).agent seed).act m₁ ((family.world i).percept s₁)).1 =
      actProj j (((member j).agent seed).act m₂ ((family.world i).percept s₂)).1 ∧
    MemEquiv j seed (((member j).agent seed).act m₁ ((family.world i).percept s₁)).2
      (((member j).agent seed).act m₂ ((family.world i).percept s₂)).2
  GoalChan : (j : Fin k) → ℚ → (i : family.Index) →
    (ℕ → StateChan j i × ActChan j) → Prop
  goalOfChannels : ∀ (δ : ℚ), 0 < δ → δ < 1 → ∀ (i : family.Index)
    (tr : ℕ → (family.world i).State × PolyAction piface),
    PolyValidTrace (family.world i) (family.start i) tr →
    (∀ j : Fin k, GoalChan j δ i (fun t => (stateProj j i (tr t).1, actProj j (tr t).2))) →
    spec.GoalAt δ i tr
  jointSmallFailure : ∀ (δ : ℚ), 0 < δ → δ < 1 → ∀ (i : family.Index),
    spec.dist.failProb (fun seed =>
      ∃ j : Fin k, ¬ GoalChan j δ i (fun t =>
        (stateProj j i (polyTraceOf (family.world i) ((member j).agent seed) (family.start i) t).1,
         actProj j (polyTraceOf (family.world i) ((member j).agent seed) (family.start i) t).2)))
      ≤ δ

def PolyHighProbParallelChannelFactorization.parallelProduct {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} {spec : PolyHighProbSpec Seed piface family}
    {constituents : PolyUncomposedConstituents piface}
    (split : PolyHighProbParallelChannelFactorization spec constituents) :
    SeededPolyAgent Seed piface :=
  seededParallelProductPolyK split.member split.ActChan split.actProj split.combine
    split.combineLegal

theorem PolyHighProbParallelChannelFactorization.parallelProduct_meets {Seed : Type}
    {piface : PolyInterface} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family}
    {constituents : PolyUncomposedConstituents piface}
    (split : PolyHighProbParallelChannelFactorization spec constituents) :
    PolyMeetsHighProb spec split.parallelProduct := by
  intro δ hPos hLt1 i
  refine le_trans (spec.dist.failProb_mono fun seed _ hNotGoal => ?_)
    (split.jointSmallFailure δ hPos hLt1 i)
  apply Classical.byContradiction
  intro hNone
  apply hNotGoal
  refine split.goalOfChannels δ hPos hLt1 i _ (polyTraceOf_validTrace _ _ _) fun j => ?_
  have hMem : split.GoalChan j δ i
      (fun t =>
        (split.stateProj j i (polyTraceOf (family.world i) ((split.member j).agent seed)
          (family.start i) t).1,
         split.actProj j (polyTraceOf (family.world i) ((split.member j).agent seed)
          (family.start i) t).2)) :=
    Classical.byContradiction fun hFail => hNone ⟨j, hFail⟩
  have hTr := parallelProductPolyAgentK_chanTrace_eq
    (fun j' => (split.member j').agent seed) split.ActChan split.actProj split.combine
    split.combineLegal (family.world i) (family.start i) (split.actProj_combine i) j
    (split.StateChan j i) (split.stateProj j i) (split.stepChan j i) (split.nonInterfering j i)
    (split.MemEquiv j seed) (split.memEquiv_init j seed) (split.channelLocal j seed i)
  exact hTr.symm ▸ hMem

theorem PolyHighProbParallelChannelFactorization.parallelProduct_experienceFree {Seed : Type}
    {piface : PolyInterface} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family}
    {constituents : PolyUncomposedConstituents piface}
    (split : PolyHighProbParallelChannelFactorization spec constituents)
    (allFree : ∀ c : constituents.ConstituentId, PolyExperienceFree (constituents.agent c)) :
    ∀ seed, PolyExperienceFree (split.parallelProduct.agent seed) := fun seed =>
  parallelProductPolyAgentK_experienceFree (fun j => (split.member j).agent seed)
    split.ActChan split.actProj split.combine split.combineLegal fun j => by
      obtain ⟨c, hEq⟩ := split.memberMix j seed
      rw [hEq]
      exact allFree c

def PolyHighProbNonFactorizedOver {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyHighProbSpec Seed piface family)
    (constituents : PolyUncomposedConstituents piface) : Prop :=
  ¬ Nonempty (PolyHighProbParallelChannelFactorization spec constituents)

structure PolyHighProbResult {Seed : Type} {piface : PolyInterface}
    (scope : Frame2Scope) (family : PolyWorldClass piface)
    (spec : PolyHighProbSpec Seed piface family) (Within : PolyAgent piface → Prop)
    (cutoff freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PolyPublicSolverClass piface Within)
    (constituents : PolyUncomposedConstituents piface)
    (naiveWiring : PolySoundNaiveWiring piface Within)
    (candidate : SeededPolyAgent Seed piface) : Prop where
  beforeHorizon : cutoff < spec.horizon
  candidateMeets : PolyMeetsHighProb spec candidate
  candidateWithin : ∀ seed, Within (candidate.agent seed)
  beatsExperienceFree : ∀ rival : SeededPolyAgent Seed piface,
    (∀ seed, PolyExperienceFree (rival.agent seed)) → ¬ PolyMeetsHighProb spec rival
  beatsReactive : ∀ rival : SeededPolyAgent Seed piface,
    (∀ seed, PolyReactive (rival.agent seed)) → ¬ PolyMeetsHighProb spec rival
  beatsRewardOnly : requirePerceiving = true → ∀ rival : SeededPolyAgent Seed piface,
    (∀ seed, PolyRunsAsRewardOnly family (rival.agent seed)) → ¬ PolyMeetsHighProb spec rival
  beatsStopsLearning : ∀ rival : SeededPolyAgent Seed piface,
    (∀ seed, Within (rival.agent seed)) →
    ∀ w, w ≤ freezeWindow →
    (∀ seed, PolyFreezesWithWindowOnClass family (rival.agent seed) cutoff w) →
      ¬ PolyMeetsHighProb spec rival
  beatsPublicSolver : ∀ rival : SeededPolyAgent Seed piface,
    IsPolyPublicSolverMixture publicSolvers rival → ¬ PolyMeetsHighProb spec rival
  constituentsNonempty : scope ≠ .monolithicTrackB → Nonempty constituents.ConstituentId
  constituentsFail : scope ≠ .monolithicTrackB → ∀ rival : SeededPolyAgent Seed piface,
    IsPolyConstituentMixture constituents rival → ¬ PolyMeetsHighProb spec rival
  naiveWiringFails : scope ≠ .monolithicTrackB → ∀ rival : SeededPolyAgent Seed piface,
    IsPolyNaiveWiringMixture naiveWiring rival → ¬ PolyMeetsHighProb spec rival
  nonDecomposable : scope ≠ .monolithicTrackB → PolyHighProbNonDecomposableOver spec constituents
  nonFactorized : scope ≠ .monolithicTrackB → PolyHighProbNonFactorizedOver spec constituents

theorem PolyHighProbResult.refuses_experienceFree {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (free : ∀ seed, PolyExperienceFree (candidate.agent seed)) : False :=
  res.beatsExperienceFree candidate free res.candidateMeets

theorem PolyHighProbResult.refuses_reactive {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (react : ∀ seed, PolyReactive (candidate.agent seed)) : False :=
  res.beatsReactive candidate react res.candidateMeets

theorem PolyHighProbResult.refuses_frozenWithWindow {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {w : ℕ} (hw : w ≤ freezeWindow)
    (frozen : ∀ seed, PolyFreezesWithWindowOnClass family (candidate.agent seed) cutoff w) :
    False :=
  res.beatsStopsLearning candidate res.candidateWithin w hw frozen res.candidateMeets

theorem PolyHighProbResult.refuses_frozenWithWindow_le {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t w : ℕ} (ht : t ≤ cutoff) (hw : w ≤ freezeWindow)
    (frozen : ∀ seed, PolyFreezesWithWindowOnClass family (candidate.agent seed) t w) : False :=
  res.refuses_frozenWithWindow hw fun seed => (frozen seed).mono_time ht

theorem PolyHighProbResult.refuses_frozen {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (frozen : ∀ seed, PolyFreezesOnClass family (candidate.agent seed) cutoff) : False :=
  res.refuses_frozenWithWindow (Nat.zero_le freezeWindow) fun seed =>
    (frozen seed).freezesWithWindow_zero

theorem PolyHighProbResult.refuses_frozen_le {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t : ℕ} (hle : t ≤ cutoff)
    (frozen : ∀ seed, PolyFreezesOnClass family (candidate.agent seed) t) : False :=
  res.refuses_frozen fun seed => (frozen seed).mono hle

theorem PolyHighProbResult.refuses_rewardOnly {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPerc : requirePerceiving = true)
    (blind : ∀ seed, PolyRunsAsRewardOnly family (candidate.agent seed)) : False :=
  res.beatsRewardOnly hPerc candidate blind res.candidateMeets

theorem PolyHighProbResult.refuses_constituent {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (hMix : IsPolyConstituentMixture constituents candidate) : False :=
  res.constituentsFail hScope candidate hMix res.candidateMeets

theorem PolyHighProbResult.refuses_publicSolver {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPub : IsPolyPublicSolverMixture publicSolvers candidate) : False :=
  res.beatsPublicSolver candidate hPub res.candidateMeets

theorem PolyHighProbResult.refuses_naiveWiring {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (hNaive : IsPolyNaiveWiringMixture naiveWiring candidate) : False :=
  res.naiveWiringFails hScope candidate hNaive res.candidateMeets

theorem PolyHighProbResult.refuses_disjointUnion {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (hDecomp : PolyHighProbDisjointUnionDecomposable spec constituents) : False :=
  res.nonDecomposable hScope hDecomp

theorem PolyHighProbResult.refuses_factorizedProductGoal {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope ≠ .monolithicTrackB)
    (split : PolyHighProbParallelChannelFactorization spec constituents) : False :=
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

theorem inhabited_monolithic {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2))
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
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      wired := fun _ => solver0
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
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      wired := fun _ => solver0
      within := fun _ _ => hSolverMem }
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

private theorem seededPolyUnit_eq {piface : PolyInterface} (rival : SeededPolyAgent Unit piface) :
    rival = ⟨fun _ => rival.agent ()⟩ := by
  cases rival
  rfl

def unitSeedDist : SeedDist Unit where
  support := {()}
  weight _ := 1
  nonneg _ _ := zero_le_one
  sum_one := by simp

theorem unitSeedDist_expect (f : Unit → ℚ) : unitSeedDist.expect f = f () := by
  simp [unitSeedDist, SeedDist.expect]

theorem unitSeedDist_failProb_le_iff (Bad : Unit → Prop) {δ : ℚ} (hNonneg : 0 ≤ δ) (hLt : δ < 1) :
    unitSeedDist.failProb Bad ≤ δ ↔ ¬ Bad () := by
  unfold SeedDist.failProb
  let := Classical.propDecidable
  constructor
  · intro hLe hBad
    have hFilt : unitSeedDist.support.filter Bad = {()} := by
      ext u
      cases u
      simp [unitSeedDist, hBad]
    rw [hFilt, Finset.sum_singleton] at hLe
    exact not_lt_of_ge hLe hLt
  · intro hNotBad
    have hFilt : unitSeedDist.support.filter Bad = ∅ := by
      ext u
      cases u
      simp [hNotBad]
    rw [hFilt, Finset.sum_empty]
    exact hNonneg

theorem two_pos_rat : (0 : ℚ) < 2 := by
  have hSum := add_pos (zero_lt_one (α := ℚ)) zero_lt_one
  rwa [one_add_one_eq_two] at hSum

theorem half_bounds : (0 : ℚ) < (1 : ℚ) / 2 ∧ (1 : ℚ) / 2 < 1 := by
  have hTwoPos : (0 : ℚ) < 2 := two_pos_rat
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

theorem quarter_bounds :
    (0 : ℚ) < (1 : ℚ) / 4 ∧ (1 : ℚ) / 4 < (1 : ℚ) / 2 ∧ (1 : ℚ) / 4 < 1 := by
  have hTwoPos : (0 : ℚ) < 2 := two_pos_rat
  have hFourEq : (4 : ℚ) = 2 + 2 := by
    rw [← Nat.cast_ofNat (n := 4) (R := ℚ), show (4 : ℕ) = 2 + 2 from rfl, Nat.cast_add,
      Nat.cast_ofNat]
  have hFourPos : (0 : ℚ) < 4 := by
    rw [hFourEq]
    exact add_pos hTwoPos hTwoPos
  have hQuarterPos : (0 : ℚ) < (1 : ℚ) / 4 := div_pos zero_lt_one hFourPos
  have hQuarterLtHalf : (1 : ℚ) / 4 < (1 : ℚ) / 2 := by
    rcases lt_or_ge ((1 : ℚ) / 4) ((1 : ℚ) / 2) with hLt | hGe
    · exact hLt
    · exfalso
      have hMul1 := mul_le_mul_of_nonneg_right hGe (le_of_lt hFourPos)
      rw [div_mul_cancel₀ (1 : ℚ) (ne_of_gt hFourPos)] at hMul1
      have hHalf4 : (1 : ℚ) / 2 * 4 = 2 := by
        rw [hFourEq, mul_add, ← add_mul, ← add_div, one_add_one_eq_two,
          div_self (ne_of_gt hTwoPos), one_mul]
      rw [hHalf4] at hMul1
      have h1Lt2 : (1 : ℚ) < 2 := by
        have hSum := lt_add_of_pos_right (1 : ℚ) zero_lt_one
        rwa [one_add_one_eq_two] at hSum
      exact not_lt_of_ge hMul1 h1Lt2
  exact ⟨hQuarterPos, hQuarterLtHalf, lt_trans hQuarterLtHalf half_bounds.2⟩

def uniformBoolDist : SeedDist Bool where
  support := {false, true}
  weight _ := (1 : ℚ) / 2
  nonneg _ _ := le_of_lt half_bounds.1
  sum_one := by
    have hNe : (false : Bool) ≠ true := by decide
    rw [Finset.sum_pair hNe, ← add_div, one_add_one_eq_two, div_self (ne_of_gt two_pos_rat)]

theorem uniformBoolDist_expect (f : Bool → ℚ) :
    uniformBoolDist.expect f = (1 : ℚ) / 2 * f false + (1 : ℚ) / 2 * f true := by
  have hNe : (false : Bool) ≠ true := by decide
  unfold SeedDist.expect uniformBoolDist
  exact Finset.sum_pair hNe

theorem uniformBoolDist_failProb_single (b : Bool) (Bad : Bool → Prop)
    (hBad : Bad b) (hGood : ¬ Bad (!b)) :
    uniformBoolDist.failProb Bad = (1 : ℚ) / 2 := by
  unfold SeedDist.failProb
  let := Classical.propDecidable
  have hFilt : uniformBoolDist.support.filter Bad = {b} := by
    ext x
    simp only [uniformBoolDist, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    cases b <;> cases x
    · simp [hBad]
    · simp only [Bool.not_false] at hGood
      simp [hGood]
    · simp only [Bool.not_true] at hGood
      simp [hGood]
    · simp [hBad]
  rw [hFilt, Finset.sum_singleton]
  rfl

theorem uniformBoolDist_half_accepted_at_half (b : Bool) (Bad : Bool → Prop)
    (hBad : Bad b) (hGood : ¬ Bad (!b)) :
    uniformBoolDist.failProb Bad ≤ (1 : ℚ) / 2 := by
  rw [uniformBoolDist_failProb_single b Bad hBad hGood]

theorem uniformBoolDist_half_refuted_at_quarter (Bad : Bool → Prop)
    (hExists : ∃ s : Bool, Bad s) :
    ¬ uniformBoolDist.failProb Bad ≤ (1 : ℚ) / 4 := by
  obtain ⟨s, hBad⟩ := hExists
  have hGe : (1 : ℚ) / 2 ≤ uniformBoolDist.failProb Bad := by
    have hSingle : uniformBoolDist.failProb (fun x => x = s) = (1 : ℚ) / 2 :=
      uniformBoolDist_failProb_single s (fun x => x = s) rfl (by cases s <;> decide)
    rw [← hSingle]
    exact uniformBoolDist.failProb_mono fun x _ hx => hx ▸ hBad
  exact not_le_of_gt (lt_of_lt_of_le quarter_bounds.2.1 hGe)

theorem inhabited_highProb {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : HighProbSpec Unit iface (twoPhaseSwitchClass quiet hit))
      (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2))
      (candidate : SeededAgent Unit iface),
      StochasticHighProbResult .monolithicTrackB (twoPhaseSwitchClass quiet hit) spec
        (fun a => MemoryWithin a 2) 2 0 false publicSolvers constituents naiveWiring candidate := by
  obtain ⟨publicSolvers, constituents, naiveWiring, candidate, hRes⟩ :=
    inhabited_monolithic two quiet hit isHit quietFalse hitTrue
  let spec : HighProbSpec Unit iface (twoPhaseSwitchClass quiet hit) :=
    ⟨unitSeedDist, (twoPhaseHitTask quiet hit).horizon, fun _ => (twoPhaseHitTask quiet hit).Goal,
      fun _ => (twoPhaseHitTask quiet hit).withinHorizon,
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
        unitSeedDist candidate hRes.candidateMeets
      candidateWithin := hRes.candidateWithin
      beatsExperienceFree := fun rival free =>
        hLiftSeeded rival (hRes.beatsExperienceFree (rival.agent ()) (free ()))
      beatsReactive := fun rival react =>
        hLiftSeeded rival (hRes.beatsReactive (rival.agent ()) (react ()))
      beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
      beatsStopsLearning := fun rival fits w hw frozen =>
        hLiftSeeded rival (hRes.beatsStopsLearning (rival.agent ()) (fits ()) w hw (frozen ()))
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
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      wired := fun _ => solver0
      within := fun _ _ => hSolverMem }
  let candidate : SeededAgent Unit iface :=
    { agent := fun _ => twoBitSwitchLearner two isHit }
  let spec : HighProbSpec Unit iface (twoPhaseSwitchClass quiet hit) :=
    ⟨unitSeedDist, (twoPhaseHitTask quiet hit).horizon, fun _ => (twoPhaseHitTask quiet hit).Goal,
      fun _ => (twoPhaseHitTask quiet hit).withinHorizon,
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
    { beforeHorizon := by change 2 < 6; decide
      candidateMeets := deterministic_implies_highProb (twoPhaseHitTask quiet hit)
        unitSeedDist candidate hDetMeets
      candidateWithin := fun _ => twoBitSwitchLearner_memory two isHit
      beatsExperienceFree := fun rival free =>
        hLiftSeeded rival (twoPhaseHitTask_freezes_fails quiet hit (rival.agent ())
          ((free ()).freezesOnClass (twoPhaseSwitchClass quiet hit) 2))
      beatsReactive := fun rival react =>
        hLiftSeeded rival (twoPhaseHitTask_reactive_fails quiet hit (rival.agent ()) (react ()))
      beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
      beatsStopsLearning := fun rival _ w hw frozen =>
        hLiftSeeded rival (twoPhaseHitTask_freezesWindow0_fails quiet hit (rival.agent ())
          (Nat.eq_zero_of_le_zero hw ▸ frozen ()))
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
        have hFailProb := hSmall ((1 : ℚ) / 2) hHalfPos hHalfLtOne true
        have hNotFail :=
          (unitSeedDist_failProb_le_iff _ (le_of_lt hHalfPos) hHalfLtOne).mp hFailProb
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

theorem inhabited_expectedRegret {iface : Interface} (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : ExpectedRegretSpec Unit iface (twoPhaseSwitchClass quiet hit))
      (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2))
      (candidate : SeededAgent Unit iface),
      StochasticExpectedRegretResult .monolithicTrackB (twoPhaseSwitchClass quiet hit) spec
        (fun a => MemoryWithin a 2) 2 6 0 false publicSolvers constituents naiveWiring candidate :=
  by
  obtain ⟨publicSolvers, constituents, naiveWiring, candidate, hRes⟩ :=
    inhabited_monolithic two quiet hit isHit quietFalse hitTrue
  let spec : ExpectedRegretSpec Unit iface (twoPhaseSwitchClass quiet hit) :=
    { dist := unitSeedDist
      regret := fun _ _ tr => if (tr 5).1.2 then 0 else 1
      regretNonneg := fun _ _ tr => by
        cases (tr 5).1.2
        · exact zero_le_one
        · exact le_rfl
      minHorizon := 6
      withinHorizon := fun _ h hMin tr₁ tr₂ hEq => by
        have h5 : 5 ≤ h := by omega
        rw [hEq 5 h5]
      bound := fun _ => 0
      sameWorld := fun first second hw _ _ _ => by
        have hEq := twoPhaseSwitch_index_eq quiet hit hw
        subst hEq
        rfl }
  have hLift : ∀ rival, DeterministicFails (twoPhaseHitTask quiet hit) rival →
      FailsExpectedRegret (spec.upTo 6) rival := by
    intro rival ⟨secret, hFail⟩
    refine ⟨secret, 6, le_rfl, ?_⟩
    have hFalse : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) rival (0, false) 5).2 =
        false := by
      cases hVal : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) rival (0, false) 5).2
      · rfl
      · exact False.elim (hFail hVal)
    simp [spec, ExpectedRegretSpec.upTo, traceOf, hFalse]
  have hLiftSeeded : ∀ rival : SeededAgent Unit iface,
      DeterministicFails (twoPhaseHitTask quiet hit) (rival.agent ()) →
      ¬ MeetsExpectedRegret (spec.upTo 6) rival := fun rival hFail => by
    rw [seededUnit_eq rival]
    exact failsExpectedRegret_not_meets_const (spec.upTo 6) (rival.agent ())
      (hLift (rival.agent ()) hFail)
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate,
    { beforeHorizon := hRes.beforeHorizon
      horizonActive := le_rfl
      candidateMeets := fun secret _ _ => by
        have hMet : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret)
            (candidate.agent ()) (0, false) 5).2 = true := hRes.candidateMeets () secret
        simp [spec, unitSeedDist_expect, traceOf, hMet]
      candidateWithin := hRes.candidateWithin
      beatsExperienceFree := fun rival free =>
        hLiftSeeded rival (hRes.beatsExperienceFree (rival.agent ()) (free ()))
      beatsReactive := fun rival react =>
        hLiftSeeded rival (hRes.beatsReactive (rival.agent ()) (react ()))
      beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
      beatsStopsLearning := fun rival fits w hw frozen =>
        hLiftSeeded rival (hRes.beatsStopsLearning (rival.agent ()) (fits ()) w hw (frozen ()))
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
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      wired := fun _ => solver0
      within := fun _ _ => hSolverMem }
  let candidate : SeededAgent Unit iface :=
    { agent := fun _ => twoBitSwitchLearner two isHit }
  let spec : ExpectedRegretSpec Unit iface (twoPhaseSwitchClass quiet hit) :=
    { dist := unitSeedDist
      regret := fun _ _ tr => if (tr 5).1.2 then 0 else 1
      regretNonneg := fun _ _ tr => by
        cases (tr 5).1.2
        · exact zero_le_one
        · exact le_rfl
      minHorizon := 6
      withinHorizon := fun _ h hMin tr₁ tr₂ hEq => by
        have h5 : 5 ≤ h := by omega
        rw [hEq 5 h5]
      bound := fun _ => 0
      sameWorld := fun first second hw _ _ _ => by
        have hEq := twoPhaseSwitch_index_eq quiet hit hw
        subst hEq
        rfl }
  have hLift : ∀ rival, DeterministicFails (twoPhaseHitTask quiet hit) rival →
      FailsExpectedRegret (spec.upTo 6) rival := by
    intro rival ⟨secret, hFail⟩
    refine ⟨secret, 6, le_rfl, ?_⟩
    have hFalse : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) rival (0, false) 5).2 =
        false := by
      cases hVal : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) rival (0, false) 5).2
      · rfl
      · exact False.elim (hFail hVal)
    simp [spec, ExpectedRegretSpec.upTo, traceOf, hFalse]
  have hLiftSeeded : ∀ rival : SeededAgent Unit iface,
      DeterministicFails (twoPhaseHitTask quiet hit) (rival.agent ()) →
      ¬ MeetsExpectedRegret (spec.upTo 6) rival := fun rival hFail => by
    rw [seededUnit_eq rival]
    exact failsExpectedRegret_not_meets_const (spec.upTo 6) (rival.agent ())
      (hLift (rival.agent ()) hFail)
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate, false, true,
    { beforeHorizon := by decide
      horizonActive := le_rfl
      candidateMeets := fun secret _ _ => by
        have hMet : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret)
            (candidate.agent ()) (0, false) 5).2 = true := by
          cases secret <;>
            simp [Kernel.stateAt, Kernel.loop, Kernel.interact, twoPhaseSwitchWorld,
              candidate, twoBitSwitchLearner, bitAct, quietFalse, hitTrue]
        simp [spec, unitSeedDist_expect, traceOf, hMet]
      candidateWithin := fun _ => twoBitSwitchLearner_memory two isHit
      beatsExperienceFree := fun rival free =>
        hLiftSeeded rival (twoPhaseHitTask_freezes_fails quiet hit (rival.agent ())
          ((free ()).freezesOnClass (twoPhaseSwitchClass quiet hit) 2))
      beatsReactive := fun rival react =>
        hLiftSeeded rival (twoPhaseHitTask_reactive_fails quiet hit (rival.agent ()) (react ()))
      beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
      beatsStopsLearning := fun rival _ w hw frozen =>
        hLiftSeeded rival (twoPhaseHitTask_freezesWindow0_fails quiet hit (rival.agent ())
          (Nat.eq_zero_of_le_zero hw ▸ frozen ()))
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
          simpa [spec, ExpectedRegretSpec.upTo, unitSeedDist_expect, traceOf, hFalse] using hBound
        exact not_le_of_gt (zero_lt_one (α := ℚ)) hOneLeZero
      nonFactorized := fun _ ⟨split⟩ => by
        have hFree := split.parallelProduct_experienceFree (compConstituents_experienceFree two)
        exact hLiftSeeded split.parallelProduct
          (twoPhaseHitTask_freezes_fails quiet hit (split.parallelProduct.agent ())
            ((hFree ()).freezesOnClass (twoPhaseSwitchClass quiet hit) 2))
          split.parallelProduct_meets },
    compConstituents_traces_ne two quiet hit⟩

theorem uniformBoolDist_halfFailure_rejected_at_quarter {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (isHit : Percept iface → Bool) (quietFalse : isHit quiet = false)
    (hitTrue : isHit hit = true) :
    ∃ (spec : HighProbSpec Bool iface (twoPhaseSwitchClass quiet hit))
      (halfFail : SeededAgent Bool iface),
      spec.dist = uniformBoolDist ∧
      (∀ idx, spec.dist.failProb (fun s =>
        ¬ spec.GoalAt ((1 : ℚ) / 4) idx
          (traceOf ((twoPhaseSwitchClass quiet hit).world idx) (halfFail.agent s)
            ((twoPhaseSwitchClass quiet hit).start idx))) = (1 : ℚ) / 2 ∨
        spec.dist.failProb (fun s =>
          ¬ spec.GoalAt ((1 : ℚ) / 4) idx
            (traceOf ((twoPhaseSwitchClass quiet hit).world idx) (halfFail.agent s)
              ((twoPhaseSwitchClass quiet hit).start idx))) = 0) ∧
      spec.dist.failProb (fun s =>
        ¬ spec.GoalAt ((1 : ℚ) / 2) true
          (traceOf (twoPhaseSwitchWorld quiet hit true) (halfFail.agent s) (0, false))) ≤
        (1 : ℚ) / 2 ∧
      ¬ spec.dist.failProb (fun s =>
        ¬ spec.GoalAt ((1 : ℚ) / 4) true
          (traceOf (twoPhaseSwitchWorld quiet hit true) (halfFail.agent s) (0, false))) ≤
        (1 : ℚ) / 4 ∧
      ¬ MeetsHighProb spec halfFail := by
  let spec : HighProbSpec Bool iface (twoPhaseSwitchClass quiet hit) :=
    ⟨uniformBoolDist, (twoPhaseHitTask quiet hit).horizon,
      fun _ => (twoPhaseHitTask quiet hit).Goal,
      fun _ => (twoPhaseHitTask quiet hit).withinHorizon,
      fun _ => (twoPhaseHitTask quiet hit).sameWorld⟩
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
  refine ⟨spec, halfFail, rfl, ?_, ?_, ?_, ?_⟩
  · intro idx
    cases idx
    · right
      have hNone : ∀ s : Bool, ¬ ¬ (twoPhaseHitTask quiet hit).Goal false
          (traceOf (twoPhaseSwitchWorld quiet hit false) (halfFail.agent s) (0, false)) := by
        intro s hNot
        cases s
        · exact hNot hGoodF
        · exact hNot hConstF
      have hEq : (fun s => ¬ spec.GoalAt ((1 : ℚ) / 4) false
          (traceOf ((twoPhaseSwitchClass quiet hit).world false) (halfFail.agent s)
            ((twoPhaseSwitchClass quiet hit).start false))) = (fun _ => False) := by
        funext s
        exact propext ⟨hNone s, False.elim⟩
      rw [hEq]
      exact uniformBoolDist.failProb_empty
    · left
      exact uniformBoolDist_failProb_single true _ hBadT fun hNot => hNot hGoodT
  · exact uniformBoolDist_half_accepted_at_half true _ hBadT fun hNot => hNot hGoodT
  · exact uniformBoolDist_half_refuted_at_quarter _ ⟨true, hBadT⟩
  · intro hMeets
    exact uniformBoolDist_half_refuted_at_quarter _ ⟨true, hBadT⟩
      (hMeets ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2 true)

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
      horizon := 1
      Goal _ tr := (tr 1).1.1 = true ∧ (tr 1).1.2 = true
      withinHorizon _ tr₁ tr₂ hEq h := by
        rw [← hEq 1 le_rfl]
        exact h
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
      actProj_combine := fun _ _ _ j acts _ => by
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
      nonInterfering := fun j _ s _ a _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      MemEquiv := fun _ _ _ => True
      memEquiv_init := fun _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ _ _ _ _ _ _ _ _ => ⟨rfl, trivial⟩
        | ⟨1, _⟩ => fun _ _ _ _ _ _ _ _ _ => ⟨rfl, trivial⟩
      GoalChan := fun _ _ tr => (tr 1).1 = true
      goalOfChannels := fun _ _ _ h => ⟨h 0, h 1⟩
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

private theorem polyWorld_step_heq_f2 {piface : PolyInterface} {w₁ w₂ : PolyWorld piface}
    (h : w₁ = w₂) : HEq w₁.step w₂.step := by
  cases h
  rfl

private theorem polyTwoPhase_index_eq_f2 {piface : PolyInterface}
    (quiet hit : PolyPercept piface) {first second : Bool}
    (hw : polyTwoPhaseWorld quiet hit first = polyTwoPhaseWorld quiet hit second) :
    first = second := by
  cases first <;> cases second
  · rfl
  · exfalso
    have hStep : (polyTwoPhaseWorld quiet hit false).step =
        (polyTwoPhaseWorld quiet hit true).step := eq_of_heq (polyWorld_step_heq_f2 hw)
    have hEval := congrFun (congrFun hStep (2, false)) ⟨0, piface.maxActions.positive⟩
    simp [polyTwoPhaseWorld] at hEval
  · exfalso
    have hStep : (polyTwoPhaseWorld quiet hit true).step =
        (polyTwoPhaseWorld quiet hit false).step := eq_of_heq (polyWorld_step_heq_f2 hw)
    have hEval := congrFun (congrFun hStep (2, false)) ⟨0, piface.maxActions.positive⟩
    simp [polyTwoPhaseWorld] at hEval
  · rfl

private def polyTwoPhaseTaskF2 {piface : PolyInterface} (quiet hit : PolyPercept piface) :
    PolyTask piface where
  family := polyTwoPhaseClass quiet hit
  horizon := 6
  Goal _ tr := (tr 5).1.2 = true
  withinHorizon _ tr₁ tr₂ hEq holds := by
    rw [← hEq 5 (by decide)]
    exact holds
  sameWorld first second hw _ trace holds := by
    have hEq := polyTwoPhase_index_eq_f2 quiet hit hw
    subst hEq
    exact holds

private theorem polyTwoPhaseTaskF2_freezesWindow0_fails {piface : PolyInterface}
    (quiet hit : PolyPercept piface) (rival : PolyAgent piface)
    (frozen : PolyFreezesWithWindowOnClass (polyTwoPhaseClass quiet hit) rival 2 0) :
    PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) rival := by
  by_contra hAll
  have hFalse : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 5).2 =
      true := Classical.byContradiction fun hNe => hAll ⟨false, hNe⟩
  have hTrue : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 5).2 =
      true := Classical.byContradiction fun hNe => hAll ⟨true, hNe⟩
  have hEq2 : PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2 =
      PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2 :=
    congrArg Prod.snd (polyTwoPhase_step2_eq quiet hit rival)
  have hS4F := (polyTwoPhase_state_even quiet hit false rival).2
  have hS4T := (polyTwoPhase_state_even quiet hit true rival).2
  have hAct4 : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4 =
      PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4 := by
    refine (frozen false).actionAt_eq_of_recent_eq (later := 2) hEq2 fun k hle hwin => ?_
    have hk : k = 2 := by omega
    subst hk
    change (polyTwoPhaseWorld quiet hit false).percept
        (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4) =
      (polyTwoPhaseWorld quiet hit true).percept
        (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4)
    rw [hS4F, hS4T]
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

private def polyConstZeroAgentF2 {piface : PolyInterface} : PolyAgent piface where
  Memory := Unit
  initial := ()
  act _ percept := (percept.available.firstLegal, ())
  legal _ percept := percept.available.firstLegal_allowed

theorem inhabited_polyHighProb {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : PolyHighProbSpec Unit piface (polyTwoPhaseClass quiet hit))
      (publicSolvers : PolyPublicSolverClass piface (fun _ => True))
      (constituents : PolyUncomposedConstituents piface)
      (naiveWiring : PolySoundNaiveWiring piface (fun _ => True))
      (candidate : SeededPolyAgent Unit piface),
      PolyHighProbResult .monolithicTrackB (polyTwoPhaseClass quiet hit) spec
        (fun _ => True) 2 0 false publicSolvers constituents naiveWiring candidate := by
  let task := polyTwoPhaseTaskF2 quiet hit
  let spec := PolyHighProbSpec.ofPolyTask task unitSeedDist
  let publicSolvers : PolyPublicSolverClass piface (fun _ => True) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => polyConstZeroAgentF2
      within := fun _ _ => trivial }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring : PolySoundNaiveWiring piface (fun _ => True) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      wired := fun _ => polyConstZeroAgentF2
      within := fun _ _ => trivial }
  let candidate : SeededPolyAgent Unit piface := ⟨fun _ => polyTwoBitLearner two isHit⟩
  have hDetMeets : PolyDeterministicMeets task candidate := fun _ secret => by
    cases secret <;>
      simp [task, polyTwoPhaseTaskF2, polyTraceOf, PolyKernel.stateAt, PolyKernel.loop,
        PolyKernel.interact, polyTwoPhaseClass, polyTwoPhaseWorld, candidate, polyTwoBitLearner,
        polyBitAct, quietAll, ActionMask.all, quietFalse, hitTrue]
  obtain ⟨hHalfPos, hHalfLtOne⟩ := half_bounds
  have hLiftSeeded : ∀ rival : SeededPolyAgent Unit piface,
      PolyDeterministicFails task (rival.agent ()) →
      ¬ PolyMeetsHighProb spec rival := fun rival ⟨idx, hFail⟩ => by
    rw [seededPolyUnit_eq rival]
    exact polyFailsHighProb_not_meets_const spec (rival.agent ())
      ⟨(1 : ℚ) / 2, hHalfPos, hHalfLtOne, idx, hFail⟩
  have hConstFree : PolyExperienceFree (polyConstZeroAgentF2 (piface := piface)) :=
    ⟨id, fun _ _ => rfl⟩
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate,
    { beforeHorizon := by change 2 < 6; decide
      candidateMeets := polyDeterministic_implies_highProb task unitSeedDist candidate hDetMeets
      candidateWithin := fun _ => trivial
      beatsExperienceFree := fun rival free =>
        hLiftSeeded rival (polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit (rival.agent ())
          ((free ()).freezesWithWindowOnClass (polyTwoPhaseClass quiet hit) 2 0))
      beatsReactive := fun rival react =>
        hLiftSeeded rival (polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit (rival.agent ())
          ((react ()).freezesWithWindowOnClass (polyTwoPhaseClass quiet hit) 2 0))
      beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
      beatsStopsLearning := fun rival _ w hw frozen =>
        hLiftSeeded rival (polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit (rival.agent ())
          (Nat.eq_zero_of_le_zero hw ▸ frozen ()))
      beatsPublicSolver := fun rival hPub => by
        obtain ⟨_, _, hEq⟩ := hPub ()
        exact hLiftSeeded rival (hEq ▸ polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit
          polyConstZeroAgentF2 (hConstFree.freezesWithWindowOnClass _ 2 0))
      constituentsNonempty := fun hNe => False.elim (hNe rfl)
      constituentsFail := fun hNe => False.elim (hNe rfl)
      naiveWiringFails := fun hNe => False.elim (hNe rfl)
      nonDecomposable := fun hNe => False.elim (hNe rfl)
      nonFactorized := fun hNe => False.elim (hNe rfl) }⟩

theorem inhabited_polyExpectedRegret {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : PolyExpectedRegretSpec Unit piface (polyTwoPhaseClass quiet hit))
      (publicSolvers : PolyPublicSolverClass piface (fun _ => True))
      (constituents : PolyUncomposedConstituents piface)
      (naiveWiring : PolySoundNaiveWiring piface (fun _ => True))
      (candidate : SeededPolyAgent Unit piface),
      PolyExpectedRegretResult .monolithicTrackB (polyTwoPhaseClass quiet hit) spec
        (fun _ => True) 2 6 0 false publicSolvers constituents naiveWiring candidate := by
  let task := polyTwoPhaseTaskF2 quiet hit
  let spec : PolyExpectedRegretSpec Unit piface (polyTwoPhaseClass quiet hit) :=
    { dist := unitSeedDist
      regret := fun _ _ tr => if (tr 5).1.2 then 0 else 1
      regretNonneg := fun _ _ tr => by
        cases (tr 5).1.2
        · exact zero_le_one
        · exact le_rfl
      minHorizon := 6
      withinHorizon := fun _ h hMin tr₁ tr₂ hEq => by
        have h5 : 5 ≤ h := by omega
        rw [hEq 5 h5]
      bound := fun _ => 0
      sameWorld := fun first second hw _ _ _ => by
        have hEq := polyTwoPhase_index_eq_f2 quiet hit hw
        subst hEq
        rfl }
  let publicSolvers : PolyPublicSolverClass piface (fun _ => True) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => polyConstZeroAgentF2
      within := fun _ _ => trivial }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring : PolySoundNaiveWiring piface (fun _ => True) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      wired := fun _ => polyConstZeroAgentF2
      within := fun _ _ => trivial }
  let candidate : SeededPolyAgent Unit piface := ⟨fun _ => polyTwoBitLearner two isHit⟩
  have hLiftSeeded : ∀ rival : SeededPolyAgent Unit piface,
      PolyDeterministicFails task (rival.agent ()) →
      ¬ PolyMeetsExpectedRegret (spec.upTo 6) rival := fun rival ⟨secret, hFail⟩ => by
    rw [seededPolyUnit_eq rival]
    refine polyFailsExpectedRegret_not_meets_const (spec.upTo 6) (rival.agent ())
      ⟨secret, 6, le_rfl, ?_⟩
    have hFalse : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) (rival.agent ())
        (0, false) 5).2 = false := by
      cases hVal : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) (rival.agent ())
          (0, false) 5).2
      · rfl
      · exact False.elim (hFail hVal)
    simp [spec, PolyExpectedRegretSpec.upTo, polyTraceOf, polyTwoPhaseClass, hFalse]
  have hConstFree : PolyExperienceFree (polyConstZeroAgentF2 (piface := piface)) :=
    ⟨id, fun _ _ => rfl⟩
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate,
    { beforeHorizon := by decide
      horizonActive := le_rfl
      candidateMeets := fun secret _ _ => by
        have hMet : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret)
            (candidate.agent ()) (0, false) 5).2 = true := by
          cases secret <;>
            simp [PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact, polyTwoPhaseWorld,
              candidate, polyTwoBitLearner, polyBitAct, quietAll, ActionMask.all,
              quietFalse, hitTrue]
        simp [spec, unitSeedDist_expect, polyTraceOf, polyTwoPhaseClass, hMet]
      candidateWithin := fun _ => trivial
      beatsExperienceFree := fun rival free =>
        hLiftSeeded rival (polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit (rival.agent ())
          ((free ()).freezesWithWindowOnClass (polyTwoPhaseClass quiet hit) 2 0))
      beatsReactive := fun rival react =>
        hLiftSeeded rival (polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit (rival.agent ())
          ((react ()).freezesWithWindowOnClass (polyTwoPhaseClass quiet hit) 2 0))
      beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
      beatsStopsLearning := fun rival _ w hw frozen =>
        hLiftSeeded rival (polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit (rival.agent ())
          (Nat.eq_zero_of_le_zero hw ▸ frozen ()))
      beatsPublicSolver := fun rival hPub => by
        obtain ⟨_, _, hEq⟩ := hPub ()
        exact hLiftSeeded rival (hEq ▸ polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit
          polyConstZeroAgentF2 (hConstFree.freezesWithWindowOnClass _ 2 0))
      constituentsNonempty := fun hNe => False.elim (hNe rfl)
      constituentsFail := fun hNe => False.elim (hNe rfl)
      naiveWiringFails := fun hNe => False.elim (hNe rfl)
      nonDecomposable := fun hNe => False.elim (hNe rfl)
      nonFactorized := fun hNe => False.elim (hNe rfl) }⟩

theorem polyUniformBoolDist_halfFailure_rejected_at_quarter {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : PolyHighProbSpec Bool piface (polyTwoPhaseClass quiet hit))
      (halfFail : SeededPolyAgent Bool piface),
      spec.dist = uniformBoolDist ∧
      spec.dist.failProb (fun s =>
        ¬ spec.GoalAt ((1 : ℚ) / 2) true
          (polyTraceOf (polyTwoPhaseWorld quiet hit true) (halfFail.agent s) (0, false))) ≤
        (1 : ℚ) / 2 ∧
      ¬ spec.dist.failProb (fun s =>
        ¬ spec.GoalAt ((1 : ℚ) / 4) true
          (polyTraceOf (polyTwoPhaseWorld quiet hit true) (halfFail.agent s) (0, false))) ≤
        (1 : ℚ) / 4 ∧
      ¬ PolyMeetsHighProb spec halfFail := by
  let task := polyTwoPhaseTaskF2 quiet hit
  let spec := PolyHighProbSpec.ofPolyTask task uniformBoolDist
  let halfFail : SeededPolyAgent Bool piface :=
    ⟨fun s => if s then polyConstZeroAgentF2 else polyTwoBitLearner two isHit⟩
  have hGoodT : task.Goal true
      (polyTraceOf (polyTwoPhaseWorld quiet hit true) (halfFail.agent false) (0, false)) := by
    simp [task, polyTwoPhaseTaskF2, polyTraceOf, PolyKernel.stateAt, PolyKernel.loop,
      PolyKernel.interact, polyTwoPhaseWorld, halfFail, polyTwoBitLearner, polyBitAct,
      quietAll, ActionMask.all, quietFalse, hitTrue]
  have hFirstLegalAll : (ActionMask.all piface.maxActions).firstLegal.val = 0 := by
    have hFind : findLegal (ActionMask.all piface.maxActions).allowed =
        some ⟨0, piface.maxActions.positive⟩ := by
      unfold findLegal findLegalFrom
      simp [ActionMask.all, piface.maxActions.positive]
    simp [ActionMask.firstLegal, hFind]
  have hBadT : ¬ task.Goal true
      (polyTraceOf (polyTwoPhaseWorld quiet hit true) (halfFail.agent true) (0, false)) := by
    have hS4 := (polyTwoPhase_state_even quiet hit true polyConstZeroAgentF2).2
    have hStep : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true)
        polyConstZeroAgentF2 (0, false) 5).2 =
        decide ((PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true)
          polyConstZeroAgentF2 (0, false) 4).val = 1) := by
      change ((polyTwoPhaseWorld quiet hit true).step
        (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) polyConstZeroAgentF2 (0, false) 4)
        (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true)
          polyConstZeroAgentF2 (0, false) 4)).2 = _
      rw [hS4]
      rfl
    have hAct : (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true)
        polyConstZeroAgentF2 (0, false) 4).val = 0 := by
      unfold PolyKernel.actionAt PolyKernel.perceptAt
      rw [hS4]
      change quiet.available.firstLegal.val = 0
      rw [quietAll]
      exact hFirstLegalAll
    change (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true)
      polyConstZeroAgentF2 (0, false) 5).2 ≠ true
    rw [hStep, hAct]
    decide
  refine ⟨spec, halfFail, rfl,
    uniformBoolDist_half_accepted_at_half true _ hBadT fun hNot => hNot hGoodT,
    uniformBoolDist_half_refuted_at_quarter _ ⟨true, hBadT⟩,
    fun hMeets => uniformBoolDist_half_refuted_at_quarter _ ⟨true, hBadT⟩
      (hMeets ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2 true)⟩

theorem polyParallelChannelFactorization_immune_to_unreachable_and_illegal :
    ∃ (piface : PolyInterface) (task : PolyTask piface)
      (constituents : PolyUncomposedConstituents piface),
      ¬ PolyNonFactorizedOver task constituents := by
  let piface : PolyInterface :=
    { maxActions := ⟨5, by decide⟩
      maxTokens := 0
      maxScalars := 0
      signalCount := 0 }
  let mask4 : ActionMask piface.maxActions :=
    { allowed := #v[true, true, true, true, false]
      nonempty := ⟨⟨0, by decide⟩, by decide⟩ }
  let maskDead : ActionMask piface.maxActions :=
    { allowed := #v[true, false, false, false, true]
      nonempty := ⟨⟨0, by decide⟩, by decide⟩ }
  let percept4 : PolyPercept piface :=
    { obs := ⟨[], by decide, #v[], #v[]⟩
      available := mask4
      reward := .zero
      signals := #v[] }
  let perceptDead : PolyPercept piface :=
    { obs := ⟨[], by decide, #v[], #v[]⟩
      available := maskDead
      reward := .zero
      signals := #v[] }
  let world0 : PolyWorld piface :=
    { State := Option (Bool × Bool)
      step s a :=
        match s with
        | none => none
        | some (b0, b1) =>
          if a.val = 4 then some (b1, b0)
          else some (b0 || decide (a.val / 2 = 1), b1 || decide (a.val % 2 = 1))
      percept s :=
        match s with
        | none => perceptDead
        | some _ => percept4 }
  have hReachSome : ∀ s, PolyReachable world0 (some (false, false)) s → ∃ b, s = some b := by
    intro s hReach
    induction hReach with
    | here => exact ⟨(false, false), rfl⟩
    | next _ a _ ih =>
      obtain ⟨⟨b0, b1⟩, rfl⟩ := ih
      by_cases h4 : a.val = 4
      · exact ⟨(b1, b0), by simp [world0, h4]⟩
      · exact ⟨(b0 || decide (a.val / 2 = 1), b1 || decide (a.val % 2 = 1)), by simp [world0, h4]⟩
  have hLegalNe4 : ∀ (b : Bool × Bool) (a : PolyAction piface),
      PolyAction.Legal (world0.percept (some b)).available a → a.val ≠ 4 := by
    intro b a hLeg hEq4
    have hA : a = ⟨4, by decide⟩ := Fin.ext hEq4
    rw [hA] at hLeg
    exact Bool.noConfusion hLeg
  let task : PolyTask piface :=
    { family := ⟨Unit, fun _ => world0, fun _ => some (false, false)⟩
      horizon := 1
      Goal _ tr := (tr 0).1 = some (false, false) ∧ (tr 1).1 = some (true, true)
      withinHorizon _ tr₁ tr₂ hEq h := by
        rw [← hEq 0 (by decide), ← hEq 1 le_rfl]
        exact h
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
  let sProj : Fin 2 → Unit → Option (Bool × Bool) → Bool := fun j _ s =>
    match s with
    | none => false
    | some (b0, b1) => if j.val = 0 then b0 else b1
  have hMask4All : ∀ b0 b1 : Bool,
      mask4.allowed[(⟨(if b0 then 2 else 0) + (if b1 then 1 else 0),
        by cases b0 <;> cases b1 <;> decide⟩ : PolyAction piface)] = true := by decide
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
      actProj_combine := fun _ s hReach j acts _ => by
        obtain ⟨b, rfl⟩ := hReachSome s hReach
        have hMask4 : mask4.allowed[rawCombine acts] = true :=
          hMask4All (acts 0) (acts 1)
        have hDiv : ∀ b0 b1 : Bool,
            decide (((if b0 then 2 else 0) + (if b1 then 1 else 0)) / 2 = 1) = b0 := by decide
        have hMod : ∀ b0 b1 : Bool,
            decide (((if b0 then 2 else 0) + (if b1 then 1 else 0)) % 2 = 1) = b1 := by decide
        change (if j.val = 0 then
            decide ((polyCombine mask4 acts).val / 2 = 1)
          else
            decide ((polyCombine mask4 acts).val % 2 = 1)) = acts j
        simp only [polyCombine, hMask4, ↓reduceIte]
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => exact hDiv (acts 0) (acts 1)
        | 1, _ => exact hMod (acts 0) (acts 1)
      StateChan := fun _ _ => Bool
      stateProj := sProj
      stepChan := fun _ _ s a => s || a
      nonInterfering := fun j _ s hReach a hLeg => by
        obtain ⟨⟨b0, b1⟩, rfl⟩ := hReachSome s hReach
        have hNe4 := hLegalNe4 (b0, b1) a hLeg
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, hj0 =>
          change sProj ⟨0, hj0⟩ () (world0.step (some (b0, b1)) a) =
            (b0 || decide (a.val / 2 = 1))
          simp [sProj, world0, hNe4]
        | 1, hj1 =>
          change sProj ⟨1, hj1⟩ () (world0.step (some (b0, b1)) a) =
            (b1 || decide (a.val % 2 = 1))
          simp [sProj, world0, hNe4]
      MemEquiv := fun _ _ _ => True
      memEquiv_init := fun _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ _ _ s₁ s₂ hR₁ hR₂ _ _ => by
            obtain ⟨b₁, rfl⟩ := hReachSome s₁ hR₁
            obtain ⟨b₂, rfl⟩ := hReachSome s₂ hR₂
            exact ⟨rfl, trivial⟩
        | ⟨1, _⟩ => fun _ _ _ s₁ s₂ hR₁ hR₂ _ _ => by
            obtain ⟨b₁, rfl⟩ := hReachSome s₁ hR₁
            obtain ⟨b₂, rfl⟩ := hReachSome s₂ hR₂
            exact ⟨rfl, trivial⟩
      GoalChan := fun _ _ tr => (tr 1).1 = true
      goalOfChannels := fun _ tr hValid hChans => by
        refine ⟨hValid.1, ?_⟩
        obtain ⟨⟨b0, b1⟩, hS1⟩ := hReachSome (tr 1).1 (hValid.reachable 1)
        have h0 : b0 = true := by simpa [sProj, hS1] using hChans 0
        have h1 : b1 = true := by simpa [sProj, hS1] using hChans 1
        rw [hS1, h0, h1]
      constituentSolves := fun j _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, hj0 =>
          change sProj ⟨0, hj0⟩ () (PolyKernel.stateAt world0 (mkConstAgent ⟨2, by decide⟩)
            (some (false, false)) 1) = true
          simp [sProj, world0, percept4, mask4, mkConstAgent, piface,
            PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact]
        | 1, hj1 =>
          change sProj ⟨1, hj1⟩ () (PolyKernel.stateAt world0 (mkConstAgent ⟨1, by decide⟩)
            (some (false, false)) 1) = true
          simp [sProj, world0, percept4, mask4, mkConstAgent, piface,
            PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact] }
  exact ⟨piface, task, constituents, fun hNon => hNon ⟨split⟩⟩

end AcornVerif.Frame2
