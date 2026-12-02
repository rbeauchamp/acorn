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
  | monolithicTrackB
  deriving DecidableEq

def actSteps (splitHorizon : ℕ) (includeTerminalAct : Bool) : ℕ :=
  if includeTerminalAct then splitHorizon + 1 else splitHorizon

theorem splitHorizon_le_actSteps (splitHorizon : ℕ) (includeTerminalAct : Bool) :
    splitHorizon ≤ actSteps splitHorizon includeTerminalAct := by
  cases includeTerminalAct
  · exact Nat.le_refl splitHorizon
  · exact Nat.le_succ splitHorizon

theorem actSteps_le_succ (splitHorizon : ℕ) (includeTerminalAct : Bool) :
    actSteps splitHorizon includeTerminalAct ≤ splitHorizon + 1 := by
  cases includeTerminalAct
  · exact Nat.le_succ splitHorizon
  · exact Nat.le_refl (splitHorizon + 1)

structure SeededAgent (Seed : Type) (iface : Interface) where
  agent : Seed → Kernel.Agent iface

structure SeededPolyAgent (Seed : Type) (piface : PolyInterface) where
  agent : Seed → PolyAgent piface

def traceOf {iface : Interface} (world : Kernel.World iface) (agent : Kernel.Agent iface)
    (start : world.State) (time : ℕ) : world.State × Kernel.Act iface :=
  (Kernel.stateAt world agent start time, Kernel.actionAt world agent start time)

inductive ReachableWithin {iface : Interface} (world : Kernel.World iface)
    (start : world.State) : ℕ → world.State → Prop where
  | here {bound : ℕ} : ReachableWithin world start bound start
  | next {bound : ℕ} {state : world.State}
      (earlier : ReachableWithin world start bound state) (action : Kernel.Act iface) :
      ReachableWithin world start (bound + 1) (world.step state action)

theorem ReachableWithin.mono {iface : Interface} {world : Kernel.World iface}
    {start : world.State} {m n : ℕ} {state : world.State}
    (hLe : m ≤ n) (hReach : ReachableWithin world start m state) :
    ReachableWithin world start n state := by
  induction hReach generalizing n with
  | here => exact .here
  | next _ action ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hLe)
    | succ n' => exact .next (ih (Nat.le_of_succ_le_succ hLe)) action

theorem ReachableWithin.toReachable {iface : Interface} {world : Kernel.World iface}
    {start : world.State} {bound : ℕ} {state : world.State}
    (hReach : ReachableWithin world start bound state) :
    Kernel.Reachable world start state := by
  induction hReach with
  | here => exact .here
  | next _ action ih => exact .next ih action

theorem stateAt_reachableWithin {iface : Interface} (world : Kernel.World iface)
    (agent : Kernel.Agent iface) (start : world.State) :
    ∀ {t bound : ℕ}, t ≤ bound →
      ReachableWithin world start bound (Kernel.stateAt world agent start t)
  | 0, _, _ => .here
  | t + 1, bound, hLe => by
    cases bound with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hLe)
    | succ bound' =>
      exact .next (stateAt_reachableWithin world agent start (Nat.le_of_succ_le_succ hLe))
        (Kernel.actionAt world agent start t)

def ValidTrace {iface : Interface} (world : Kernel.World iface) (start : world.State)
    (tr : ℕ → world.State × Kernel.Act iface) : Prop :=
  (tr 0).1 = start ∧ ∀ t, (tr (t + 1)).1 = world.step (tr t).1 (tr t).2

def ValidTraceWithin {iface : Interface} (world : Kernel.World iface) (start : world.State)
    (horizon : ℕ) (tr : ℕ → world.State × Kernel.Act iface) : Prop :=
  (tr 0).1 = start ∧ ∀ t, t < horizon → (tr (t + 1)).1 = world.step (tr t).1 (tr t).2

theorem traceOf_validTrace {iface : Interface} (world : Kernel.World iface)
    (agent : Kernel.Agent iface) (start : world.State) :
    ValidTrace world start (traceOf world agent start) :=
  ⟨rfl, fun _ => rfl⟩

theorem traceOf_validTraceWithin {iface : Interface} (world : Kernel.World iface)
    (agent : Kernel.Agent iface) (start : world.State) (horizon : ℕ) :
    ValidTraceWithin world start horizon (traceOf world agent start) :=
  ⟨rfl, fun _ _ => rfl⟩

theorem ValidTrace.within {iface : Interface} {world : Kernel.World iface}
    {start : world.State} {tr : ℕ → world.State × Kernel.Act iface}
    (hValid : ValidTrace world start tr) (horizon : ℕ) :
    ValidTraceWithin world start horizon tr :=
  ⟨hValid.1, fun t _ => hValid.2 t⟩

theorem ValidTrace.reachable {iface : Interface} {world : Kernel.World iface}
    {start : world.State} {tr : ℕ → world.State × Kernel.Act iface}
    (hValid : ValidTrace world start tr) :
    ∀ t, Kernel.Reachable world start (tr t).1
  | 0 => hValid.1 ▸ Kernel.Reachable.here
  | t + 1 => hValid.2 t ▸ Kernel.Reachable.next (hValid.reachable t) (tr t).2

theorem ValidTraceWithin.reachableWithin {iface : Interface} {world : Kernel.World iface}
    {start : world.State} {horizon : ℕ} {tr : ℕ → world.State × Kernel.Act iface}
    (hValid : ValidTraceWithin world start horizon tr) :
    ∀ {t : ℕ}, t ≤ horizon → ReachableWithin world start t (tr t).1
  | 0, _ => hValid.1 ▸ ReachableWithin.here
  | t + 1, hLe =>
    hValid.2 t (Nat.lt_of_succ_le hLe) ▸
      ReachableWithin.next (hValid.reachableWithin (Nat.le_of_succ_le hLe)) (tr t).2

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

inductive PolyReachableWithin {piface : PolyInterface} (world : PolyWorld piface)
    (start : world.State) : ℕ → world.State → Prop where
  | here {bound : ℕ} : PolyReachableWithin world start bound start
  | next {bound : ℕ} {state : world.State}
      (earlier : PolyReachableWithin world start bound state)
      (action : PolyAction piface)
      (legal : PolyAction.Legal (world.percept state).available action) :
      PolyReachableWithin world start (bound + 1) (world.step state action)

theorem PolyReachableWithin.mono {piface : PolyInterface} {world : PolyWorld piface}
    {start : world.State} {m n : ℕ} {state : world.State}
    (hLe : m ≤ n) (hReach : PolyReachableWithin world start m state) :
    PolyReachableWithin world start n state := by
  induction hReach generalizing n with
  | here => exact .here
  | next _ action legal ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hLe)
    | succ n' => exact .next (ih (Nat.le_of_succ_le_succ hLe)) action legal

theorem PolyReachableWithin.toPolyReachable {piface : PolyInterface} {world : PolyWorld piface}
    {start : world.State} {bound : ℕ} {state : world.State}
    (hReach : PolyReachableWithin world start bound state) :
    PolyReachable world start state := by
  induction hReach with
  | here => exact .here
  | next _ action legal ih => exact .next ih action legal

theorem polyStateAt_reachable {piface : PolyInterface} (world : PolyWorld piface)
    (agent : PolyAgent piface) (start : world.State) :
    ∀ t, PolyReachable world start (PolyKernel.stateAt world agent start t)
  | 0 => .here
  | t + 1 =>
    .next (polyStateAt_reachable world agent start t)
      (PolyKernel.actionAt world agent start t)
      (PolyKernel.actionAt_legal world agent start t)

theorem polyStateAt_reachableWithin {piface : PolyInterface} (world : PolyWorld piface)
    (agent : PolyAgent piface) (start : world.State) :
    ∀ {t bound : ℕ}, t ≤ bound →
      PolyReachableWithin world start bound (PolyKernel.stateAt world agent start t)
  | 0, _, _ => .here
  | t + 1, bound, hLe => by
    cases bound with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hLe)
    | succ bound' =>
      exact .next (polyStateAt_reachableWithin world agent start (Nat.le_of_succ_le_succ hLe))
        (PolyKernel.actionAt world agent start t)
        (PolyKernel.actionAt_legal world agent start t)

def PolyValidTrace {piface : PolyInterface} (world : PolyWorld piface)
    (start : world.State) (tr : ℕ → world.State × PolyAction piface) : Prop :=
  (tr 0).1 = start ∧
  ∀ t, PolyAction.Legal (world.percept (tr t).1).available (tr t).2 ∧
    (tr (t + 1)).1 = world.step (tr t).1 (tr t).2

def PolyValidTraceWithin {piface : PolyInterface} (world : PolyWorld piface)
    (start : world.State) (horizon : ℕ) (tr : ℕ → world.State × PolyAction piface) : Prop :=
  (tr 0).1 = start ∧
  (∀ t, t ≤ horizon → PolyAction.Legal (world.percept (tr t).1).available (tr t).2) ∧
  (∀ t, t < horizon → (tr (t + 1)).1 = world.step (tr t).1 (tr t).2)

theorem polyTraceOf_validTrace {piface : PolyInterface} (world : PolyWorld piface)
    (agent : PolyAgent piface) (start : world.State) :
    PolyValidTrace world start (polyTraceOf world agent start) :=
  ⟨rfl, fun t => ⟨PolyKernel.actionAt_legal world agent start t, rfl⟩⟩

theorem polyTraceOf_validTraceWithin {piface : PolyInterface} (world : PolyWorld piface)
    (agent : PolyAgent piface) (start : world.State) (horizon : ℕ) :
    PolyValidTraceWithin world start horizon (polyTraceOf world agent start) :=
  ⟨rfl, fun t _ => PolyKernel.actionAt_legal world agent start t, fun _ _ => rfl⟩

theorem PolyValidTrace.within {piface : PolyInterface} {world : PolyWorld piface}
    {start : world.State} {tr : ℕ → world.State × PolyAction piface}
    (hValid : PolyValidTrace world start tr) (horizon : ℕ) :
    PolyValidTraceWithin world start horizon tr :=
  ⟨hValid.1, fun t _ => (hValid.2 t).1, fun t _ => (hValid.2 t).2⟩

theorem PolyValidTrace.reachable {piface : PolyInterface} {world : PolyWorld piface}
    {start : world.State} {tr : ℕ → world.State × PolyAction piface}
    (hValid : PolyValidTrace world start tr) :
    ∀ t, PolyReachable world start (tr t).1
  | 0 => hValid.1 ▸ PolyReachable.here
  | t + 1 => (hValid.2 t).2 ▸ PolyReachable.next (hValid.reachable t) (tr t).2 (hValid.2 t).1

theorem PolyValidTraceWithin.reachableWithin {piface : PolyInterface} {world : PolyWorld piface}
    {start : world.State} {horizon : ℕ} {tr : ℕ → world.State × PolyAction piface}
    (hValid : PolyValidTraceWithin world start horizon tr) :
    ∀ {t : ℕ}, t ≤ horizon → PolyReachableWithin world start t (tr t).1
  | 0, _ => hValid.1 ▸ PolyReachableWithin.here
  | t + 1, hLe =>
    hValid.2.2 t (Nat.lt_of_succ_le hLe) ▸
      PolyReachableWithin.next (hValid.reachableWithin (Nat.le_of_succ_le hLe))
        (tr t).2 (hValid.2.1 t (Nat.le_of_succ_le hLe))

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

def ExpectedRegretSpec.withDist {Seed : Type} {iface : Interface} {family : WorldClass iface}
    (spec : ExpectedRegretSpec Seed iface family) {RivalSeed : Type}
    (rivalDist : SeedDist RivalSeed) : ExpectedRegretSpec RivalSeed iface family where
  dist := rivalDist
  regret := spec.regret
  regretNonneg := spec.regretNonneg
  minHorizon := spec.minHorizon
  withinHorizon := spec.withinHorizon
  bound := spec.bound
  sameWorld := spec.sameWorld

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

theorem ExpectedRegretSpec.upTo_withDist {Seed RivalSeed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : ExpectedRegretSpec Seed iface family)
    (maxHorizon : ℕ) (rivalDist : SeedDist RivalSeed) :
    (spec.upTo maxHorizon).withDist rivalDist = (spec.withDist rivalDist).upTo maxHorizon := rfl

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
  failBound : ℚ
  failBoundPos : 0 < failBound
  failBoundLtOne : failBound < 1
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

def HighProbSpec.withDist {Seed : Type} {iface : Interface} {family : WorldClass iface}
    (spec : HighProbSpec Seed iface family) {RivalSeed : Type}
    (rivalDist : SeedDist RivalSeed) : HighProbSpec RivalSeed iface family where
  dist := rivalDist
  horizon := spec.horizon
  failBound := spec.failBound
  failBoundPos := spec.failBoundPos
  failBoundLtOne := spec.failBoundLtOne
  Goal := spec.Goal
  withinHorizon := spec.withinHorizon
  sameWorld := spec.sameWorld

def HighProbSpec.ofTask {Seed : Type} {iface : Interface} (task : Task iface)
    (dist : SeedDist Seed) (failBound : ℚ) (hPos : 0 < failBound) (hLtOne : failBound < 1) :
    HighProbSpec Seed iface task.family where
  dist := dist
  horizon := task.horizon
  failBound := failBound
  failBoundPos := hPos
  failBoundLtOne := hLtOne
  Goal := task.Goal
  withinHorizon := task.withinHorizon
  sameWorld := task.sameWorld

def MeetsHighProb {Seed : Type} {iface : Interface} {family : WorldClass iface}
    (spec : HighProbSpec Seed iface family) (candidate : SeededAgent Seed iface) : Prop :=
  ∀ index,
    spec.dist.failProb (fun seed =>
      ¬ spec.Goal index (traceOf (family.world index) (candidate.agent seed)
        (family.start index))) ≤ spec.failBound

def FailsHighProb {Seed : Type} {iface : Interface} {family : WorldClass iface}
    (spec : HighProbSpec Seed iface family) (rival : Kernel.Agent iface) : Prop :=
  ∃ index, ¬ spec.Goal index (traceOf (family.world index) rival (family.start index))

theorem deterministic_implies_highProb {Seed : Type} [Nonempty Seed] {iface : Interface}
    (task : Task iface) (dist : SeedDist Seed) (failBound : ℚ)
    (hPos : 0 < failBound) (hLtOne : failBound < 1) (candidate : SeededAgent Seed iface)
    (meets : DeterministicMeets task candidate) :
    MeetsHighProb (HighProbSpec.ofTask task dist failBound hPos hLtOne) candidate := by
  intro index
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
  obtain ⟨index, hFail⟩ := fails
  have hSmall := meets index
  have hOneLe : (1 : ℚ) ≤ spec.failBound := by
    rw [← spec.dist.failProb_univ]
    exact le_trans (spec.dist.failProb_mono fun _ _ _ => hFail) hSmall
  exact not_lt_of_ge hOneLe spec.failBoundLtOne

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

theorem parallelProductAgentK_chanTrace_eq_within {iface : Interface} {k : ℕ}
    (agents : (j : Fin k) → Kernel.Agent iface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → Kernel.Act iface → ActChan j)
    (combine : ((j : Fin k) → ActChan j) → Kernel.Act iface)
    (actProj_combine : ∀ (j : Fin k) (acts : (j : Fin k) → ActChan j),
      actProj j (combine acts) = acts j)
    (world : Kernel.World iface) (start : world.State)
    (splitHorizon : ℕ) (includeTerminalAct : Bool)
    (j : Fin k)
    (StateChan : Type)
    (stateProj : world.State → StateChan)
    (stepChan : StateChan → ActChan j → StateChan)
    (nonInterfering : ∀ t, t < splitHorizon → ∀ s, ReachableWithin world start t s → ∀ a,
      stateProj (world.step s a) = stepChan (stateProj s) (actProj j a))
    (MemEquiv : ℕ → (agents j).Memory → (agents j).Memory → Prop)
    (memEquiv_init : MemEquiv 0 (agents j).initial (agents j).initial)
    (channelLocal : ∀ t, t < actSteps splitHorizon includeTerminalAct → ∀ m₁ m₂ s₁ s₂,
      ReachableWithin world start t s₁ → ReachableWithin world start t s₂ →
      MemEquiv t m₁ m₂ → stateProj s₁ = stateProj s₂ →
      actProj j ((agents j).act m₁ (world.percept s₁)).1 =
        actProj j ((agents j).act m₂ (world.percept s₂)).1 ∧
      (t + 1 < actSteps splitHorizon includeTerminalAct →
        MemEquiv (t + 1) ((agents j).act m₁ (world.percept s₁)).2
          ((agents j).act m₂ (world.percept s₂)).2)) :
    (fun t : Fin (splitHorizon + 1) =>
        stateProj (traceOf world (parallelProductAgentK agents ActChan actProj combine)
          start t.val).1,
     fun t : Fin (actSteps splitHorizon includeTerminalAct) =>
        actProj j (traceOf world (parallelProductAgentK agents ActChan actProj combine)
          start t.val).2)
    =
    (fun t : Fin (splitHorizon + 1) =>
        stateProj (traceOf world (agents j) start t.val).1,
     fun t : Fin (actSteps splitHorizon includeTerminalAct) =>
        actProj j (traceOf world (agents j) start t.val).2) := by
  let prod := parallelProductAgentK agents ActChan actProj combine
  have hInv : ∀ t, t ≤ splitHorizon →
      stateProj (Kernel.stateAt world prod start t) =
        stateProj (Kernel.stateAt world (agents j) start t) ∧
      (t < actSteps splitHorizon includeTerminalAct →
        MemEquiv t (Kernel.memoryAt world prod start t j)
          (Kernel.memoryAt world (agents j) start t)) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨rfl, fun _ => memEquiv_init⟩
    | succ t ih =>
      intro hSucc
      have htLt : t < splitHorizon := Nat.lt_of_succ_le hSucc
      have htLe : t ≤ splitHorizon := Nat.le_of_lt htLt
      have htAct : t < actSteps splitHorizon includeTerminalAct :=
        Nat.lt_of_lt_of_le htLt (splitHorizon_le_actSteps splitHorizon includeTerminalAct)
      rcases ih htLe with ⟨hS, hMfn⟩
      have hM := hMfn htAct
      have hReachProd : ReachableWithin world start t (Kernel.stateAt world prod start t) :=
        stateAt_reachableWithin world prod start (Nat.le_refl t)
      have hReachJ : ReachableWithin world start t (Kernel.stateAt world (agents j) start t) :=
        stateAt_reachableWithin world (agents j) start (Nat.le_refl t)
      have hLoc := channelLocal t htAct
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
        rw [nonInterfering t htLt _ hReachProd, nonInterfering t htLt _ hReachJ, hS, hAct]
      · exact hLoc.2
  refine Prod.ext (funext fun t => (hInv t.val (Nat.le_of_lt_succ t.isLt)).1) (funext fun t => ?_)
  have htLe : t.val ≤ splitHorizon :=
    Nat.le_of_lt_succ (Nat.lt_of_lt_of_le t.isLt (actSteps_le_succ splitHorizon includeTerminalAct))
  rcases hInv t.val htLe with ⟨hS, hMfn⟩
  have hM := hMfn t.isLt
  have hReachProd : ReachableWithin world start t.val (Kernel.stateAt world prod start t.val) :=
    stateAt_reachableWithin world prod start (Nat.le_refl t.val)
  have hReachJ : ReachableWithin world start t.val (Kernel.stateAt world (agents j) start t.val) :=
    stateAt_reachableWithin world (agents j) start (Nat.le_refl t.val)
  have hLoc := channelLocal t.val t.isLt
    (Kernel.memoryAt world prod start t.val j)
    (Kernel.memoryAt world (agents j) start t.val)
    (Kernel.stateAt world prod start t.val)
    (Kernel.stateAt world (agents j) start t.val) hReachProd hReachJ hM hS
  change actProj j (combine (fun j' =>
    actProj j' ((agents j').act (Kernel.memoryAt world prod start t.val j')
      (world.percept (Kernel.stateAt world prod start t.val))).1)) = _
  rw [actProj_combine j]
  exact hLoc.1

structure ParallelChannelFactorization {iface : Interface} (task : Task iface)
    (constituents : UncomposedConstituents iface) : Type 1 where
  k : ℕ
  splitHorizon : ℕ
  includeTerminalAct : Bool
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
  nonInterfering : ∀ (j : Fin k) (i : task.family.Index) (t : ℕ), t < splitHorizon →
    ∀ (s : (task.family.world i).State),
    ReachableWithin (task.family.world i) (task.family.start i) t s →
    ∀ (a : Kernel.Act iface),
      stateProj j i ((task.family.world i).step s a) =
        stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (i : task.family.Index) → (t : ℕ) →
    (constituents.agent (member j)).Memory →
    (constituents.agent (member j)).Memory → Prop
  memEquiv_init : ∀ (j : Fin k) (i : task.family.Index),
    MemEquiv j i 0 (constituents.agent (member j)).initial
      (constituents.agent (member j)).initial
  channelLocal : ∀ (j : Fin k) (i : task.family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (m₁ m₂ : (constituents.agent (member j)).Memory)
      (s₁ s₂ : (task.family.world i).State),
    ReachableWithin (task.family.world i) (task.family.start i) t s₁ →
    ReachableWithin (task.family.world i) (task.family.start i) t s₂ →
    MemEquiv j i t m₁ m₂ →
    stateProj j i s₁ = stateProj j i s₂ →
    actProj j ((constituents.agent (member j)).act m₁
        ((task.family.world i).percept s₁)).1 =
      actProj j ((constituents.agent (member j)).act m₂
        ((task.family.world i).percept s₂)).1 ∧
    (t + 1 < actSteps splitHorizon includeTerminalAct →
      MemEquiv j i (t + 1) ((constituents.agent (member j)).act m₁
          ((task.family.world i).percept s₁)).2
        ((constituents.agent (member j)).act m₂
          ((task.family.world i).percept s₂)).2)
  JointGoal : (i : task.family.Index) →
    ((j : Fin k) →
      (Fin (splitHorizon + 1) → StateChan j i) ×
      (Fin (actSteps splitHorizon includeTerminalAct) → ActChan j)) → Prop
  goalOfChannels : ∀ (i : task.family.Index)
    (tr : ℕ → (task.family.world i).State × Kernel.Act iface),
    ValidTraceWithin (task.family.world i) (task.family.start i) splitHorizon tr →
    JointGoal i (fun j =>
      (fun t => stateProj j i (tr t.val).1,
       fun t => actProj j (tr t.val).2)) →
    task.Goal i tr
  constituentsSolve : ∀ (i : task.family.Index),
    JointGoal i (fun j =>
      (fun t => stateProj j i (traceOf (task.family.world i) (constituents.agent (member j))
        (task.family.start i) t.val).1,
       fun t => actProj j (traceOf (task.family.world i) (constituents.agent (member j))
        (task.family.start i) t.val).2))

def ParallelChannelFactorization.chanTrace {iface : Interface} {task : Task iface}
    {constituents : UncomposedConstituents iface}
    (split : ParallelChannelFactorization task constituents)
    (j : Fin split.k) (i : task.family.Index)
    (tr : ℕ → (task.family.world i).State × Kernel.Act iface) :
    (Fin (split.splitHorizon + 1) → split.StateChan j i) ×
      (Fin (actSteps split.splitHorizon split.includeTerminalAct) → split.ActChan j) :=
  (fun t => split.stateProj j i (tr t.val).1, fun t => split.actProj j (tr t.val).2)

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
  refine split.goalOfChannels i _ (traceOf_validTraceWithin _ _ _ split.splitHorizon) ?_
  have hTr :
      (fun j : Fin split.k =>
        (fun t : Fin (split.splitHorizon + 1) =>
          split.stateProj j i (traceOf (task.family.world i) split.parallelProduct
            (task.family.start i) t.val).1,
         fun t : Fin (actSteps split.splitHorizon split.includeTerminalAct) =>
          split.actProj j (traceOf (task.family.world i) split.parallelProduct
            (task.family.start i) t.val).2))
      =
      (fun j : Fin split.k =>
        (fun t : Fin (split.splitHorizon + 1) =>
          split.stateProj j i (traceOf (task.family.world i)
            (constituents.agent (split.member j)) (task.family.start i) t.val).1,
         fun t : Fin (actSteps split.splitHorizon split.includeTerminalAct) =>
          split.actProj j (traceOf (task.family.world i)
            (constituents.agent (split.member j)) (task.family.start i) t.val).2)) := by
    funext j
    exact parallelProductAgentK_chanTrace_eq_within
      (fun j' => constituents.agent (split.member j')) split.ActChan split.actProj split.combine
      split.actProj_combine (task.family.world i) (task.family.start i) split.splitHorizon
      split.includeTerminalAct j (split.StateChan j i) (split.stateProj j i) (split.stepChan j i)
      (split.nonInterfering j i) (split.MemEquiv j i) (split.memEquiv_init j i)
      (split.channelLocal j i)
  exact hTr.symm ▸ split.constituentsSolve i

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

def HasDistinctConstituents {iface : Interface} (family : WorldClass iface)
    (horizon : ℕ) (constituents : UncomposedConstituents iface) : Prop :=
  ∃ c₁ c₂ : constituents.ConstituentId, c₁ ≠ c₂ ∧
    ∃ (i : family.Index) (t : ℕ), t ≤ horizon ∧
      (Kernel.stateAt (family.world i) (constituents.agent c₁) (family.start i) t ≠
         Kernel.stateAt (family.world i) (constituents.agent c₂) (family.start i) t ∨
       Kernel.actionAt (family.world i) (constituents.agent c₁) (family.start i) t ≠
         Kernel.actionAt (family.world i) (constituents.agent c₂) (family.start i) t)

theorem HasDistinctConstituents.nonempty {iface : Interface} {family : WorldClass iface}
    {horizon : ℕ} {constituents : UncomposedConstituents iface}
    (hDist : HasDistinctConstituents family horizon constituents) :
    Nonempty constituents.ConstituentId :=
  let ⟨c₁, _⟩ := hDist
  ⟨c₁⟩

def NaiveWiringCoversDistinct {iface : Interface} {Within : Kernel.Agent iface → Prop}
    {constituents : UncomposedConstituents iface}
    (naiveWiring : SoundNaiveWiring iface Within constituents) : Prop :=
  ∃ p, naiveWiring.Admissible p ∧
    ∃ c₁ ∈ naiveWiring.members p, ∃ c₂ ∈ naiveWiring.members p, c₁ ≠ c₂

structure Result {Seed : Type} [Nonempty Seed] {iface : Interface}
    (scope : Frame2Scope) (task : Task iface) (Within : Kernel.Agent iface → Prop)
    (cutoff freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PublicSolverClass iface Within)
    (constituents : UncomposedConstituents iface)
    (naiveWiring : SoundNaiveWiring iface Within constituents)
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
  constituentsDistinct : scope = .compositional →
    HasDistinctConstituents task.family task.horizon constituents
  naiveWiringCovers : scope = .compositional → NaiveWiringCoversDistinct naiveWiring
  constituentsFail : scope = .compositional →
    ∀ c, DeterministicFails task (constituents.agent c)
  naiveWiringFails : scope = .compositional →
    ∀ p, naiveWiring.Admissible p → DeterministicFails task (naiveWiring.wired p)
  nonDecomposable : scope = .compositional → NonDecomposableOver task constituents
  nonFactorized : scope = .compositional → NonFactorizedOver task constituents

theorem Result.constituentsNonempty {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional) : Nonempty constituents.ConstituentId :=
  (res.constituentsDistinct hScope).nonempty

theorem Result.impossible_of_subsingleton_constituents {Seed : Type} [Nonempty Seed]
    {iface : Interface} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (hSub : Subsingleton constituents.ConstituentId) :
    ¬ Result .compositional task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate := by
  intro res
  obtain ⟨c₁, c₂, hNe, _⟩ := res.constituentsDistinct rfl
  exact hNe (Subsingleton.elim c₁ c₂)

theorem Result.refuses_experienceFree {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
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
    {naiveWiring : SoundNaiveWiring iface Within constituents}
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
    {naiveWiring : SoundNaiveWiring iface Within constituents}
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
    {naiveWiring : SoundNaiveWiring iface Within constituents}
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
    {naiveWiring : SoundNaiveWiring iface Within constituents}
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
    {naiveWiring : SoundNaiveWiring iface Within constituents}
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
    {naiveWiring : SoundNaiveWiring iface Within constituents}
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
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional) (seed : Seed) (c : constituents.ConstituentId)
    (hEq : candidate.agent seed = constituents.agent c) : False := by
  obtain ⟨index, hFail⟩ := res.constituentsFail hScope c
  rw [← hEq] at hFail
  exact hFail (res.candidateMeets seed index)

theorem Result.refuses_publicSolver {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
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
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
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
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (hDecomp : DisjointUnionDecomposable task constituents) : False :=
  res.nonDecomposable hScope hDecomp

theorem Result.refuses_factorizedProductGoal {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (split : ParallelChannelFactorization task constituents) : False :=
  res.nonFactorized hScope ⟨split⟩

def IsPublicSolverMixture {Seed : Type} {iface : Interface} {Within : Kernel.Agent iface → Prop}
    (publicSolvers : PublicSolverClass iface Within) (dist : SeedDist Seed)
    (rival : SeededAgent Seed iface) : Prop :=
  ∀ seed ∈ dist.support, ∃ p, publicSolvers.Admissible p ∧ rival.agent seed = publicSolvers.solver p

def IsConstituentMixture {Seed : Type} {iface : Interface}
    (constituents : UncomposedConstituents iface) (dist : SeedDist Seed)
    (rival : SeededAgent Seed iface) : Prop :=
  ∀ seed ∈ dist.support, ∃ c : constituents.ConstituentId, rival.agent seed = constituents.agent c

def IsNaiveWiringMixture {Seed : Type} {iface : Interface} {Within : Kernel.Agent iface → Prop}
    {constituents : UncomposedConstituents iface}
    (naiveWiring : SoundNaiveWiring iface Within constituents) (dist : SeedDist Seed)
    (rival : SeededAgent Seed iface) : Prop :=
  ∀ seed ∈ dist.support, ∃ p, naiveWiring.Admissible p ∧ rival.agent seed = naiveWiring.wired p

def IsActiveRival {iface : Interface} (scope : Frame2Scope) (family : WorldClass iface)
    (Within : Kernel.Agent iface → Prop) (cutoff freezeWindow : ℕ)
    (requirePerceiving : Bool) (publicSolvers : PublicSolverClass iface Within)
    (constituents : UncomposedConstituents iface)
    (naiveWiring : SoundNaiveWiring iface Within constituents)
    (agent : Kernel.Agent iface) : Prop :=
  IsExperienceFree agent ∨
  IsReactive agent ∨
  (requirePerceiving = true ∧ IsRewardOnly family agent) ∨
  (Within agent ∧ ∃ w, w ≤ freezeWindow ∧
    FreezesWithRecentWindowOnClass family agent cutoff w) ∨
  (∃ p, publicSolvers.Admissible p ∧ agent = publicSolvers.solver p) ∨
  (scope = .compositional ∧ ∃ c : constituents.ConstituentId, agent = constituents.agent c) ∨
  (scope = .compositional ∧ ∃ p, naiveWiring.Admissible p ∧ agent = naiveWiring.wired p)

def IsUnionRivalMixture {Seed : Type} {iface : Interface} (scope : Frame2Scope)
    (family : WorldClass iface) (Within : Kernel.Agent iface → Prop)
    (cutoff freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PublicSolverClass iface Within)
    (constituents : UncomposedConstituents iface)
    (naiveWiring : SoundNaiveWiring iface Within constituents)
    (dist : SeedDist Seed) (rival : SeededAgent Seed iface) : Prop :=
  ∀ seed ∈ dist.support,
    IsActiveRival scope family Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring (rival.agent seed)

def ExpectedRegretDisjointUnionDecomposable {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : ExpectedRegretSpec Seed iface family)
    (constituents : UncomposedConstituents iface) : Prop :=
  ∀ i : family.Index,
    ∃ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (cover : SeededAgent RivalSeed iface),
      IsConstituentMixture constituents rivalDist cover ∧
      (∀ horizon, spec.minHorizon ≤ horizon →
        rivalDist.expect (fun s => spec.regret i horizon
          (traceOf (family.world i) (cover.agent s) (family.start i))) ≤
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
  intro i
  obtain ⟨RivalSeed, rivalDist, cover, hMix, hLe⟩ := hDecomp i
  refine ⟨RivalSeed, rivalDist, cover, hMix, fun h hMin => ?_⟩
  dsimp only [ExpectedRegretSpec.upTo]
  by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
  · simp only [hActive]
    exact hLe h hMin
  · simp only [hActive, ↓reduceIte, rivalDist.expect_const, le_rfl]

structure ExpectedRegretParallelChannelFactorization {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : ExpectedRegretSpec Seed iface family)
    (maxHorizon : ℕ) (constituents : UncomposedConstituents iface) : Type 1 where
  k : ℕ
  splitHorizon : ℕ
  includeTerminalAct : Bool
  member : Fin k → SeededAgent Seed iface
  memberMix : ∀ j : Fin k, IsConstituentMixture constituents spec.dist (member j)
  ActChan : Fin k → Type
  actProj : (j : Fin k) → Kernel.Act iface → ActChan j
  combine : ((j : Fin k) → ActChan j) → Kernel.Act iface
  actProj_combine : ∀ (j : Fin k) (acts : (j : Fin k) → ActChan j),
    actProj j (combine acts) = acts j
  StateChan : Fin k → family.Index → Type
  stateProj : (j : Fin k) → (i : family.Index) → (family.world i).State → StateChan j i
  stepChan : (j : Fin k) → (i : family.Index) → StateChan j i → ActChan j → StateChan j i
  nonInterfering : ∀ (j : Fin k) (i : family.Index) (t : ℕ), t < splitHorizon →
    ∀ (s : (family.world i).State),
    ReachableWithin (family.world i) (family.start i) t s →
    ∀ (a : Kernel.Act iface),
      stateProj j i ((family.world i).step s a) =
        stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (seed : Seed) → (i : family.Index) → (t : ℕ) →
    ((member j).agent seed).Memory → ((member j).agent seed).Memory → Prop
  memEquiv_init : ∀ (j : Fin k) (seed : Seed) (i : family.Index),
    MemEquiv j seed i 0 ((member j).agent seed).initial ((member j).agent seed).initial
  channelLocal : ∀ (j : Fin k) (seed : Seed) (i : family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (m₁ m₂ : ((member j).agent seed).Memory) (s₁ s₂ : (family.world i).State),
    ReachableWithin (family.world i) (family.start i) t s₁ →
    ReachableWithin (family.world i) (family.start i) t s₂ →
    MemEquiv j seed i t m₁ m₂ →
    stateProj j i s₁ = stateProj j i s₂ →
    actProj j (((member j).agent seed).act m₁ ((family.world i).percept s₁)).1 =
      actProj j (((member j).agent seed).act m₂ ((family.world i).percept s₂)).1 ∧
    (t + 1 < actSteps splitHorizon includeTerminalAct →
      MemEquiv j seed i (t + 1) (((member j).agent seed).act m₁ ((family.world i).percept s₁)).2
        (((member j).agent seed).act m₂ ((family.world i).percept s₂)).2)
  jointRegret : (i : family.Index) → (h : ℕ) →
    ((j : Fin k) →
      (Fin (splitHorizon + 1) → StateChan j i) ×
      (Fin (actSteps splitHorizon includeTerminalAct) → ActChan j)) → ℚ
  regretLeJoint : ∀ (i : family.Index) (h : ℕ), spec.minHorizon ≤ h → h ≤ maxHorizon →
    ∀ (tr : ℕ → (family.world i).State × Kernel.Act iface),
    ValidTraceWithin (family.world i) (family.start i) splitHorizon tr →
    spec.regret i h tr ≤
      jointRegret i h (fun j =>
        (fun t => stateProj j i (tr t.val).1,
         fun t => actProj j (tr t.val).2))
  jointExpectBound : ∀ (i : family.Index) (h : ℕ), spec.minHorizon ≤ h → h ≤ maxHorizon →
    spec.dist.expect (fun seed => jointRegret i h (fun j =>
      (fun t => stateProj j i (traceOf (family.world i) ((member j).agent seed)
        (family.start i) t.val).1,
       fun t => actProj j (traceOf (family.world i) ((member j).agent seed)
        (family.start i) t.val).2))) ≤
      spec.bound h

def ExpectedRegretParallelChannelFactorization.chanTrace {Seed : Type} {iface : Interface}
    {family : WorldClass iface} {spec : ExpectedRegretSpec Seed iface family} {maxHorizon : ℕ}
    {constituents : UncomposedConstituents iface}
    (split : ExpectedRegretParallelChannelFactorization spec maxHorizon constituents)
    (j : Fin split.k) (i : family.Index)
    (tr : ℕ → (family.world i).State × Kernel.Act iface) :
    (Fin (split.splitHorizon + 1) → split.StateChan j i) ×
      (Fin (actSteps split.splitHorizon split.includeTerminalAct) → split.ActChan j) :=
  (fun t => split.stateProj j i (tr t.val).1, fun t => split.actProj j (tr t.val).2)

def ExpectedRegretParallelChannelFactorization.parallelProduct {Seed : Type} {iface : Interface}
    {family : WorldClass iface} {spec : ExpectedRegretSpec Seed iface family} {maxHorizon : ℕ}
    {constituents : UncomposedConstituents iface}
    (split : ExpectedRegretParallelChannelFactorization spec maxHorizon constituents) :
    SeededAgent Seed iface :=
  seededParallelProductK split.member split.ActChan split.actProj split.combine

theorem ExpectedRegretParallelChannelFactorization.parallelProduct_meets {Seed : Type}
    {iface : Interface} {family : WorldClass iface} {spec : ExpectedRegretSpec Seed iface family}
    {maxHorizon : ℕ} {constituents : UncomposedConstituents iface}
    (split : ExpectedRegretParallelChannelFactorization spec maxHorizon constituents) :
    MeetsExpectedRegret (spec.upTo maxHorizon) split.parallelProduct := by
  rw [meetsExpectedRegret_upTo_iff]
  intro i h hMin hLe
  have hPoint : ∀ seed,
      spec.regret i h
          (traceOf (family.world i) (split.parallelProduct.agent seed) (family.start i)) ≤
        split.jointRegret i h (fun j =>
          (fun t : Fin (split.splitHorizon + 1) =>
            split.stateProj j i (traceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t.val).1,
           fun t : Fin (actSteps split.splitHorizon split.includeTerminalAct) =>
            split.actProj j (traceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t.val).2)) := by
    intro seed
    have hLeJoint := split.regretLeJoint i h hMin hLe
      (traceOf (family.world i) (split.parallelProduct.agent seed) (family.start i))
      (traceOf_validTraceWithin (family.world i) (split.parallelProduct.agent seed)
        (family.start i) split.splitHorizon)
    have hEq :
        (fun j : Fin split.k =>
          (fun t : Fin (split.splitHorizon + 1) =>
            split.stateProj j i (traceOf (family.world i) (split.parallelProduct.agent seed)
              (family.start i) t.val).1,
           fun t : Fin (actSteps split.splitHorizon split.includeTerminalAct) =>
            split.actProj j (traceOf (family.world i) (split.parallelProduct.agent seed)
              (family.start i) t.val).2)) =
        (fun j : Fin split.k =>
          (fun t : Fin (split.splitHorizon + 1) =>
            split.stateProj j i (traceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t.val).1,
           fun t : Fin (actSteps split.splitHorizon split.includeTerminalAct) =>
            split.actProj j (traceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t.val).2)) := by
      funext j
      exact parallelProductAgentK_chanTrace_eq_within
        (fun j' => (split.member j').agent seed) split.ActChan split.actProj split.combine
        split.actProj_combine (family.world i) (family.start i) split.splitHorizon
        split.includeTerminalAct j (split.StateChan j i) (split.stateProj j i) (split.stepChan j i)
        (split.nonInterfering j i) (split.MemEquiv j seed i) (split.memEquiv_init j seed i)
        (split.channelLocal j seed i)
    rwa [hEq] at hLeJoint
  exact le_trans (spec.dist.expect_mono fun s _ => hPoint s)
    (split.jointExpectBound i h hMin hLe)

theorem ExpectedRegretParallelChannelFactorization.parallelProduct_experienceFree {Seed : Type}
    {iface : Interface} {family : WorldClass iface} {spec : ExpectedRegretSpec Seed iface family}
    {maxHorizon : ℕ} {constituents : UncomposedConstituents iface}
    (split : ExpectedRegretParallelChannelFactorization spec maxHorizon constituents)
    (allFree : ∀ c : constituents.ConstituentId, IsExperienceFree (constituents.agent c)) :
    ∀ seed ∈ spec.dist.support, IsExperienceFree (split.parallelProduct.agent seed) :=
  fun seed hs =>
    parallelProductAgentK_experienceFree (fun j => (split.member j).agent seed)
      split.ActChan split.actProj split.combine fun j => by
        obtain ⟨c, hEq⟩ := split.memberMix j seed hs
        rw [hEq]
        exact allFree c

def ExpectedRegretParallelChannelFactorization.restrict {Seed : Type} {iface : Interface}
    {family : WorldClass iface} {spec : ExpectedRegretSpec Seed iface family}
    {h₁ h₂ : ℕ} {constituents : UncomposedConstituents iface}
    (split : ExpectedRegretParallelChannelFactorization spec h₂ constituents) (hLe : h₁ ≤ h₂) :
    ExpectedRegretParallelChannelFactorization spec h₁ constituents where
  k := split.k
  splitHorizon := split.splitHorizon
  includeTerminalAct := split.includeTerminalAct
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
  jointRegret := split.jointRegret
  regretLeJoint i h hMin hh := split.regretLeJoint i h hMin (Nat.le_trans hh hLe)
  jointExpectBound i h hMin hh := split.jointExpectBound i h hMin (Nat.le_trans hh hLe)

def ExpectedRegretNonFactorizedOver {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : ExpectedRegretSpec Seed iface family)
    (maxHorizon : ℕ) (constituents : UncomposedConstituents iface) : Prop :=
  ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed),
    ¬ Nonempty
      (ExpectedRegretParallelChannelFactorization (spec.withDist rivalDist) maxHorizon constituents)

structure StochasticExpectedRegretResult {Seed : Type} {iface : Interface}
    (scope : Frame2Scope) (family : WorldClass iface)
    (spec : ExpectedRegretSpec Seed iface family) (Within : Kernel.Agent iface → Prop)
    (cutoff horizon freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PublicSolverClass iface Within)
    (constituents : UncomposedConstituents iface)
    (naiveWiring : SoundNaiveWiring iface Within constituents)
    (candidate : SeededAgent Seed iface) : Prop where
  beforeHorizon : cutoff < horizon
  horizonActive : spec.minHorizon ≤ horizon
  candidateMeets : MeetsExpectedRegret spec candidate
  candidateWithin : ∀ seed, Within (candidate.agent seed)
  beatsUnionRivalMixture : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededAgent RivalSeed iface),
    IsUnionRivalMixture scope family Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring rivalDist rival →
      ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival
  constituentsDistinct : scope = .compositional →
    HasDistinctConstituents family horizon constituents
  naiveWiringCovers : scope = .compositional → NaiveWiringCoversDistinct naiveWiring
  nonDecomposable : scope = .compositional →
    ExpectedRegretNonDecomposableOver (spec.upTo horizon) constituents
  nonFactorized : scope = .compositional →
    ExpectedRegretNonFactorizedOver spec horizon constituents

theorem StochasticExpectedRegretResult.beatsExperienceFree {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : SeededAgent RivalSeed iface)
    (free : ∀ seed ∈ rivalDist.support, IsExperienceFree (rival.agent seed)) :
    ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs => Or.inl (free s hs)

theorem StochasticExpectedRegretResult.beatsReactive {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : SeededAgent RivalSeed iface)
    (react : ∀ seed ∈ rivalDist.support, IsReactive (rival.agent seed)) :
    ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs => Or.inr (Or.inl (react s hs))

theorem StochasticExpectedRegretResult.beatsRewardOnly {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPerc : requirePerceiving = true)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : SeededAgent RivalSeed iface)
    (blind : ∀ seed ∈ rivalDist.support, IsRewardOnly family (rival.agent seed)) :
    ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inl ⟨hPerc, blind s hs⟩))

theorem StochasticExpectedRegretResult.beatsStopsLearning {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : SeededAgent RivalSeed iface)
    (fits : ∀ seed ∈ rivalDist.support, Within (rival.agent seed)) (w : ℕ) (hw : w ≤ freezeWindow)
    (frozen : ∀ seed ∈ rivalDist.support,
      FreezesWithRecentWindowOnClass family (rival.agent seed) cutoff w) :
    ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inl ⟨fits s hs, w, hw, frozen s hs⟩)))

theorem StochasticExpectedRegretResult.beatsPublicSolver {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : SeededAgent RivalSeed iface)
    (hPub : IsPublicSolverMixture publicSolvers rivalDist rival) :
    ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hPub s hs)))))

theorem StochasticExpectedRegretResult.constituentsFail {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : SeededAgent RivalSeed iface)
    (hMix : IsConstituentMixture constituents rivalDist rival) :
    ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hScope, hMix s hs⟩)))))

theorem StochasticExpectedRegretResult.naiveWiringFails {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : SeededAgent RivalSeed iface)
    (hNaive : IsNaiveWiringMixture naiveWiring rivalDist rival) :
    ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hScope, hNaive s hs⟩)))))

theorem StochasticExpectedRegretResult.constituentsNonempty {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional) : Nonempty constituents.ConstituentId :=
  (res.constituentsDistinct hScope).nonempty

theorem StochasticExpectedRegretResult.impossible_of_subsingleton_constituents {Seed : Type}
    {iface : Interface} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (hSub : Subsingleton constituents.ConstituentId) :
    ¬ StochasticExpectedRegretResult .compositional family spec Within cutoff horizon
      freezeWindow requirePerceiving publicSolvers constituents naiveWiring candidate := by
  intro res
  obtain ⟨c₁, c₂, hNe, _⟩ := res.constituentsDistinct rfl
  exact hNe (Subsingleton.elim c₁ c₂)

theorem StochasticExpectedRegretResult.refuses_unionRivalMixture {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hMix : IsUnionRivalMixture scope family Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring spec.dist candidate) : False :=
  res.beatsUnionRivalMixture Seed spec.dist candidate hMix (res.candidateMeets.upTo horizon)

theorem StochasticExpectedRegretResult.refuses_experienceFree {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (free : ∀ seed ∈ spec.dist.support, IsExperienceFree (candidate.agent seed)) : False :=
  res.beatsExperienceFree Seed spec.dist candidate free (res.candidateMeets.upTo horizon)

theorem StochasticExpectedRegretResult.refuses_reactive {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (react : ∀ seed ∈ spec.dist.support, IsReactive (candidate.agent seed)) : False :=
  res.beatsReactive Seed spec.dist candidate react (res.candidateMeets.upTo horizon)

theorem StochasticExpectedRegretResult.refuses_frozenWithWindow {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {w : ℕ} (hw : w ≤ freezeWindow)
    (frozen : ∀ seed ∈ spec.dist.support,
      FreezesWithRecentWindowOnClass family (candidate.agent seed) cutoff w) :
    False :=
  res.beatsStopsLearning Seed spec.dist candidate (fun s _ => res.candidateWithin s) w hw frozen
    (res.candidateMeets.upTo horizon)

theorem StochasticExpectedRegretResult.refuses_frozenWithWindow_le {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t w : ℕ} (ht : t ≤ cutoff) (hw : w ≤ freezeWindow)
    (frozen : ∀ seed ∈ spec.dist.support,
      FreezesWithRecentWindowOnClass family (candidate.agent seed) t w) : False :=
  res.refuses_frozenWithWindow hw fun seed hs => (frozen seed hs).mono_time ht

theorem StochasticExpectedRegretResult.refuses_frozen {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (frozen : ∀ seed ∈ spec.dist.support, FreezesOnClass family (candidate.agent seed) cutoff) :
    False :=
  res.refuses_frozenWithWindow (Nat.zero_le freezeWindow) fun seed hs =>
    FreezesOnClass.freezesWithRecentWindow_zero (frozen seed hs)

theorem StochasticExpectedRegretResult.refuses_frozen_le {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t : ℕ} (hle : t ≤ cutoff)
    (frozen : ∀ seed ∈ spec.dist.support, FreezesOnClass family (candidate.agent seed) t) : False :=
  res.refuses_frozen fun seed hs => (frozen seed hs).mono hle

theorem StochasticExpectedRegretResult.refuses_rewardOnly {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPerc : requirePerceiving = true)
    (blind : ∀ seed ∈ spec.dist.support, IsRewardOnly family (candidate.agent seed)) : False :=
  res.beatsRewardOnly hPerc Seed spec.dist candidate blind (res.candidateMeets.upTo horizon)

theorem StochasticExpectedRegretResult.refuses_constituent {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (hMix : IsConstituentMixture constituents spec.dist candidate) : False :=
  res.constituentsFail hScope Seed spec.dist candidate hMix (res.candidateMeets.upTo horizon)

theorem StochasticExpectedRegretResult.refuses_publicSolver {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPub : IsPublicSolverMixture publicSolvers spec.dist candidate) : False :=
  res.beatsPublicSolver Seed spec.dist candidate hPub (res.candidateMeets.upTo horizon)

theorem StochasticExpectedRegretResult.refuses_naiveWiring {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (hNaive : IsNaiveWiringMixture naiveWiring spec.dist candidate) : False :=
  res.naiveWiringFails hScope Seed spec.dist candidate hNaive (res.candidateMeets.upTo horizon)

theorem StochasticExpectedRegretResult.refuses_disjointUnion {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (hDecomp : ExpectedRegretDisjointUnionDecomposable spec constituents) : False :=
  res.nonDecomposable hScope (hDecomp.upTo horizon)

theorem StochasticExpectedRegretResult.refuses_factorizedGoal {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (split : ExpectedRegretParallelChannelFactorization spec horizon constituents) : False :=
  res.nonFactorized hScope Seed spec.dist ⟨split⟩

theorem StochasticExpectedRegretResult.refuses_factorizedGoal_anyDist {Seed : Type}
    {iface : Interface} {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    {RivalSeed : Type} (rivalDist : SeedDist RivalSeed)
    (split : ExpectedRegretParallelChannelFactorization (spec.withDist rivalDist) horizon
      constituents) : False :=
  res.nonFactorized hScope RivalSeed rivalDist ⟨split⟩

theorem StochasticExpectedRegretResult.impossible_of_vacuous_upTo {Seed : Type}
    {iface : Interface} {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (hVac : ∀ index h, spec.minHorizon ≤ h → h ≤ horizon →
      ∀ tr, spec.regret index h tr ≤ spec.bound h) :
    ¬ StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate := by
  intro res
  let stub : Kernel.Agent iface :=
    ⟨Unit, (), fun _ _ => (⟨0, iface.actions.positive⟩, ())⟩
  have hFree : ∀ _ ∈ spec.dist.support, IsExperienceFree stub := fun _ _ => ⟨id, fun _ _ => rfl⟩
  refine res.beatsExperienceFree Seed spec.dist ⟨fun _ => stub⟩ hFree ?_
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
  ∀ i : family.Index,
    ∃ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (cover : SeededAgent RivalSeed iface),
      IsConstituentMixture constituents rivalDist cover ∧
      rivalDist.failProb (fun s =>
        ¬ spec.Goal i (traceOf (family.world i) (cover.agent s) (family.start i))) ≤
          spec.failBound

def HighProbNonDecomposableOver {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : HighProbSpec Seed iface family)
    (constituents : UncomposedConstituents iface) : Prop :=
  ¬ HighProbDisjointUnionDecomposable spec constituents

structure HighProbParallelChannelFactorization {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : HighProbSpec Seed iface family)
    (constituents : UncomposedConstituents iface) : Type 1 where
  k : ℕ
  splitHorizon : ℕ
  includeTerminalAct : Bool
  member : Fin k → SeededAgent Seed iface
  memberMix : ∀ j : Fin k, IsConstituentMixture constituents spec.dist (member j)
  ActChan : Fin k → Type
  actProj : (j : Fin k) → Kernel.Act iface → ActChan j
  combine : ((j : Fin k) → ActChan j) → Kernel.Act iface
  actProj_combine : ∀ (j : Fin k) (acts : (j : Fin k) → ActChan j),
    actProj j (combine acts) = acts j
  StateChan : Fin k → family.Index → Type
  stateProj : (j : Fin k) → (i : family.Index) → (family.world i).State → StateChan j i
  stepChan : (j : Fin k) → (i : family.Index) → StateChan j i → ActChan j → StateChan j i
  nonInterfering : ∀ (j : Fin k) (i : family.Index) (t : ℕ), t < splitHorizon →
    ∀ (s : (family.world i).State),
    ReachableWithin (family.world i) (family.start i) t s →
    ∀ (a : Kernel.Act iface),
      stateProj j i ((family.world i).step s a) =
        stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (seed : Seed) → (i : family.Index) → (t : ℕ) →
    ((member j).agent seed).Memory → ((member j).agent seed).Memory → Prop
  memEquiv_init : ∀ (j : Fin k) (seed : Seed) (i : family.Index),
    MemEquiv j seed i 0 ((member j).agent seed).initial ((member j).agent seed).initial
  channelLocal : ∀ (j : Fin k) (seed : Seed) (i : family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (m₁ m₂ : ((member j).agent seed).Memory) (s₁ s₂ : (family.world i).State),
    ReachableWithin (family.world i) (family.start i) t s₁ →
    ReachableWithin (family.world i) (family.start i) t s₂ →
    MemEquiv j seed i t m₁ m₂ →
    stateProj j i s₁ = stateProj j i s₂ →
    actProj j (((member j).agent seed).act m₁ ((family.world i).percept s₁)).1 =
      actProj j (((member j).agent seed).act m₂ ((family.world i).percept s₂)).1 ∧
    (t + 1 < actSteps splitHorizon includeTerminalAct →
      MemEquiv j seed i (t + 1) (((member j).agent seed).act m₁ ((family.world i).percept s₁)).2
        (((member j).agent seed).act m₂ ((family.world i).percept s₂)).2)
  JointGoal : (i : family.Index) →
    ((j : Fin k) →
      (Fin (splitHorizon + 1) → StateChan j i) ×
      (Fin (actSteps splitHorizon includeTerminalAct) → ActChan j)) → Prop
  goalOfChannels : ∀ (i : family.Index)
    (tr : ℕ → (family.world i).State × Kernel.Act iface),
    ValidTraceWithin (family.world i) (family.start i) splitHorizon tr →
    JointGoal i (fun j =>
      (fun t => stateProj j i (tr t.val).1,
       fun t => actProj j (tr t.val).2)) →
    spec.Goal i tr
  jointSmallFailure : ∀ (i : family.Index),
    spec.dist.failProb (fun seed =>
      ¬ JointGoal i (fun j =>
        (fun t => stateProj j i (traceOf (family.world i) ((member j).agent seed)
          (family.start i) t.val).1,
         fun t => actProj j (traceOf (family.world i) ((member j).agent seed)
          (family.start i) t.val).2))) ≤ spec.failBound

def HighProbParallelChannelFactorization.chanTrace {Seed : Type} {iface : Interface}
    {family : WorldClass iface} {spec : HighProbSpec Seed iface family}
    {constituents : UncomposedConstituents iface}
    (split : HighProbParallelChannelFactorization spec constituents)
    (j : Fin split.k) (i : family.Index)
    (tr : ℕ → (family.world i).State × Kernel.Act iface) :
    (Fin (split.splitHorizon + 1) → split.StateChan j i) ×
      (Fin (actSteps split.splitHorizon split.includeTerminalAct) → split.ActChan j) :=
  (fun t => split.stateProj j i (tr t.val).1, fun t => split.actProj j (tr t.val).2)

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
  intro i
  refine le_trans (spec.dist.failProb_mono fun seed _ hNotGoal => ?_) (split.jointSmallFailure i)
  intro hJoint
  apply hNotGoal
  refine split.goalOfChannels i _ (traceOf_validTraceWithin _ _ _ split.splitHorizon) ?_
  have hTr :
      (fun j : Fin split.k =>
        (fun t : Fin (split.splitHorizon + 1) =>
          split.stateProj j i (traceOf (family.world i) (split.parallelProduct.agent seed)
            (family.start i) t.val).1,
         fun t : Fin (actSteps split.splitHorizon split.includeTerminalAct) =>
          split.actProj j (traceOf (family.world i) (split.parallelProduct.agent seed)
            (family.start i) t.val).2)) =
      (fun j : Fin split.k =>
        (fun t : Fin (split.splitHorizon + 1) =>
          split.stateProj j i (traceOf (family.world i) ((split.member j).agent seed)
            (family.start i) t.val).1,
         fun t : Fin (actSteps split.splitHorizon split.includeTerminalAct) =>
          split.actProj j (traceOf (family.world i) ((split.member j).agent seed)
            (family.start i) t.val).2)) := by
    funext j
    exact parallelProductAgentK_chanTrace_eq_within
      (fun j' => (split.member j').agent seed) split.ActChan split.actProj split.combine
      split.actProj_combine (family.world i) (family.start i) split.splitHorizon
      split.includeTerminalAct j (split.StateChan j i) (split.stateProj j i) (split.stepChan j i)
      (split.nonInterfering j i) (split.MemEquiv j seed i) (split.memEquiv_init j seed i)
      (split.channelLocal j seed i)
  exact hTr.symm ▸ hJoint

theorem HighProbParallelChannelFactorization.parallelProduct_experienceFree {Seed : Type}
    {iface : Interface} {family : WorldClass iface} {spec : HighProbSpec Seed iface family}
    {constituents : UncomposedConstituents iface}
    (split : HighProbParallelChannelFactorization spec constituents)
    (allFree : ∀ c : constituents.ConstituentId, IsExperienceFree (constituents.agent c)) :
    ∀ seed ∈ spec.dist.support, IsExperienceFree (split.parallelProduct.agent seed) :=
  fun seed hs =>
    parallelProductAgentK_experienceFree (fun j => (split.member j).agent seed)
      split.ActChan split.actProj split.combine fun j => by
        obtain ⟨c, hEq⟩ := split.memberMix j seed hs
        rw [hEq]
        exact allFree c

def HighProbNonFactorizedOver {Seed : Type} {iface : Interface}
    {family : WorldClass iface} (spec : HighProbSpec Seed iface family)
    (constituents : UncomposedConstituents iface) : Prop :=
  ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed),
    ¬ Nonempty (HighProbParallelChannelFactorization (spec.withDist rivalDist) constituents)

structure StochasticHighProbResult {Seed : Type} {iface : Interface}
    (scope : Frame2Scope) (family : WorldClass iface)
    (spec : HighProbSpec Seed iface family) (Within : Kernel.Agent iface → Prop)
    (cutoff freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PublicSolverClass iface Within)
    (constituents : UncomposedConstituents iface)
    (naiveWiring : SoundNaiveWiring iface Within constituents)
    (candidate : SeededAgent Seed iface) : Prop where
  beforeHorizon : cutoff < spec.horizon
  candidateMeets : MeetsHighProb spec candidate
  candidateWithin : ∀ seed, Within (candidate.agent seed)
  beatsUnionRivalMixture : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededAgent RivalSeed iface),
    IsUnionRivalMixture scope family Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring rivalDist rival →
      ¬ MeetsHighProb (spec.withDist rivalDist) rival
  constituentsDistinct : scope = .compositional →
    HasDistinctConstituents family spec.horizon constituents
  naiveWiringCovers : scope = .compositional → NaiveWiringCoversDistinct naiveWiring
  nonDecomposable : scope = .compositional → HighProbNonDecomposableOver spec constituents
  nonFactorized : scope = .compositional → HighProbNonFactorizedOver spec constituents

theorem StochasticHighProbResult.beatsExperienceFree {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : SeededAgent RivalSeed iface)
    (free : ∀ seed ∈ rivalDist.support, IsExperienceFree (rival.agent seed)) :
    ¬ MeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs => Or.inl (free s hs)

theorem StochasticHighProbResult.beatsReactive {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : SeededAgent RivalSeed iface)
    (react : ∀ seed ∈ rivalDist.support, IsReactive (rival.agent seed)) :
    ¬ MeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs => Or.inr (Or.inl (react s hs))

theorem StochasticHighProbResult.beatsRewardOnly {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPerc : requirePerceiving = true)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : SeededAgent RivalSeed iface)
    (blind : ∀ seed ∈ rivalDist.support, IsRewardOnly family (rival.agent seed)) :
    ¬ MeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inl ⟨hPerc, blind s hs⟩))

theorem StochasticHighProbResult.beatsStopsLearning {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : SeededAgent RivalSeed iface)
    (fits : ∀ seed ∈ rivalDist.support, Within (rival.agent seed)) (w : ℕ) (hw : w ≤ freezeWindow)
    (frozen : ∀ seed ∈ rivalDist.support,
      FreezesWithRecentWindowOnClass family (rival.agent seed) cutoff w) :
    ¬ MeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inl ⟨fits s hs, w, hw, frozen s hs⟩)))

theorem StochasticHighProbResult.beatsPublicSolver {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : SeededAgent RivalSeed iface)
    (hPub : IsPublicSolverMixture publicSolvers rivalDist rival) :
    ¬ MeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hPub s hs)))))

theorem StochasticHighProbResult.constituentsFail {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : SeededAgent RivalSeed iface)
    (hMix : IsConstituentMixture constituents rivalDist rival) :
    ¬ MeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hScope, hMix s hs⟩)))))

theorem StochasticHighProbResult.naiveWiringFails {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : SeededAgent RivalSeed iface)
    (hNaive : IsNaiveWiringMixture naiveWiring rivalDist rival) :
    ¬ MeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hScope, hNaive s hs⟩)))))

theorem StochasticHighProbResult.constituentsNonempty {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional) : Nonempty constituents.ConstituentId :=
  (res.constituentsDistinct hScope).nonempty

theorem StochasticHighProbResult.impossible_of_subsingleton_constituents {Seed : Type}
    {iface : Interface} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (hSub : Subsingleton constituents.ConstituentId) :
    ¬ StochasticHighProbResult .compositional family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate := by
  intro res
  obtain ⟨c₁, c₂, hNe, _⟩ := res.constituentsDistinct rfl
  exact hNe (Subsingleton.elim c₁ c₂)

theorem StochasticHighProbResult.refuses_unionRivalMixture {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hMix : IsUnionRivalMixture scope family Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring spec.dist candidate) : False :=
  res.beatsUnionRivalMixture Seed spec.dist candidate hMix res.candidateMeets

theorem StochasticHighProbResult.refuses_experienceFree {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (free : ∀ seed ∈ spec.dist.support, IsExperienceFree (candidate.agent seed)) : False :=
  res.beatsExperienceFree Seed spec.dist candidate free res.candidateMeets

theorem StochasticHighProbResult.refuses_reactive {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (react : ∀ seed ∈ spec.dist.support, IsReactive (candidate.agent seed)) : False :=
  res.beatsReactive Seed spec.dist candidate react res.candidateMeets

theorem StochasticHighProbResult.refuses_frozenWithWindow {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {w : ℕ} (hw : w ≤ freezeWindow)
    (frozen : ∀ seed ∈ spec.dist.support,
      FreezesWithRecentWindowOnClass family (candidate.agent seed) cutoff w) :
    False :=
  res.beatsStopsLearning Seed spec.dist candidate (fun s _ => res.candidateWithin s) w hw frozen
    res.candidateMeets

theorem StochasticHighProbResult.refuses_frozenWithWindow_le {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t w : ℕ} (ht : t ≤ cutoff) (hw : w ≤ freezeWindow)
    (frozen : ∀ seed ∈ spec.dist.support,
      FreezesWithRecentWindowOnClass family (candidate.agent seed) t w) : False :=
  res.refuses_frozenWithWindow hw fun seed hs => (frozen seed hs).mono_time ht

theorem StochasticHighProbResult.refuses_frozen {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (frozen : ∀ seed ∈ spec.dist.support, FreezesOnClass family (candidate.agent seed) cutoff) :
    False :=
  res.refuses_frozenWithWindow (Nat.zero_le freezeWindow) fun seed hs =>
    FreezesOnClass.freezesWithRecentWindow_zero (frozen seed hs)

theorem StochasticHighProbResult.refuses_frozen_le {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t : ℕ} (hle : t ≤ cutoff)
    (frozen : ∀ seed ∈ spec.dist.support, FreezesOnClass family (candidate.agent seed) t) : False :=
  res.refuses_frozen fun seed hs => (frozen seed hs).mono hle

theorem StochasticHighProbResult.refuses_rewardOnly {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPerc : requirePerceiving = true)
    (blind : ∀ seed ∈ spec.dist.support, IsRewardOnly family (candidate.agent seed)) : False :=
  res.beatsRewardOnly hPerc Seed spec.dist candidate blind res.candidateMeets

theorem StochasticHighProbResult.refuses_constituent {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (hMix : IsConstituentMixture constituents spec.dist candidate) : False :=
  res.constituentsFail hScope Seed spec.dist candidate hMix res.candidateMeets

theorem StochasticHighProbResult.refuses_publicSolver {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPub : IsPublicSolverMixture publicSolvers spec.dist candidate) : False :=
  res.beatsPublicSolver Seed spec.dist candidate hPub res.candidateMeets

theorem StochasticHighProbResult.refuses_naiveWiring {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (hNaive : IsNaiveWiringMixture naiveWiring spec.dist candidate) : False :=
  res.naiveWiringFails hScope Seed spec.dist candidate hNaive res.candidateMeets

theorem StochasticHighProbResult.refuses_disjointUnion {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (hDecomp : HighProbDisjointUnionDecomposable spec constituents) : False :=
  res.nonDecomposable hScope hDecomp

theorem StochasticHighProbResult.refuses_factorizedProductGoal {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (split : HighProbParallelChannelFactorization spec constituents) : False :=
  res.nonFactorized hScope Seed spec.dist ⟨split⟩

theorem StochasticHighProbResult.refuses_factorizedProductGoal_anyDist {Seed : Type}
    {iface : Interface} {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    {RivalSeed : Type} (rivalDist : SeedDist RivalSeed)
    (split : HighProbParallelChannelFactorization (spec.withDist rivalDist) constituents) :
    False :=
  res.nonFactorized hScope RivalSeed rivalDist ⟨split⟩

structure PacHighProbResult {iface : Interface}
    (scope : Frame2Scope) (family : WorldClass iface) (horizon : ℕ)
    (Goal : (index : family.Index) →
      (ℕ → (family.world index).State × Kernel.Act iface) → Prop)
    (withinHorizon : ∀ (index : family.Index)
      (tr₁ tr₂ : ℕ → (family.world index).State × Kernel.Act iface),
      (∀ t, t ≤ horizon → tr₁ t = tr₂ t) → Goal index tr₁ → Goal index tr₂)
    (sameWorld : ∀ (first second : family.Index)
      (hw : family.world first = family.world second),
      hw ▸ family.start first = family.start second →
      ∀ trace : ℕ → (family.world first).State × Kernel.Act iface,
        Goal first trace → Goal second (hw ▸ trace))
    (maxFailBound : ℚ)
    (Seed : ℚ → Type)
    (dist : ∀ δ, 0 < δ → δ ≤ maxFailBound → SeedDist (Seed δ))
    (Within : Kernel.Agent iface → Prop)
    (cutoff freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PublicSolverClass iface Within)
    (constituents : UncomposedConstituents iface)
    (naiveWiring : SoundNaiveWiring iface Within constituents)
    (candidate : ∀ δ, SeededAgent (Seed δ) iface) : Prop where
  maxFailBoundPos : 0 < maxFailBound
  maxFailBoundLtOne : maxFailBound < 1
  atDelta : ∀ (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ maxFailBound),
    StochasticHighProbResult scope family
      ⟨dist δ hPos hLe, horizon, δ, hPos, lt_of_le_of_lt hLe maxFailBoundLtOne, Goal,
        withinHorizon, sameWorld⟩
      Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring (candidate δ)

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

theorem parallelProductPolyAgentK_chanTrace_eq_within {piface : PolyInterface} {k : ℕ}
    (agents : (j : Fin k) → PolyAgent piface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → PolyAction piface → ActChan j)
    (combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface)
    (combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
      (∀ j, ∃ a : PolyAction piface, PolyAction.Legal mask a ∧ actProj j a = acts j) →
      PolyAction.Legal mask (combine mask acts))
    (world : PolyWorld piface) (start : world.State)
    (splitHorizon : ℕ) (includeTerminalAct : Bool)
    (actProj_combine : ∀ (t : ℕ), t < actSteps splitHorizon includeTerminalAct →
      ∀ (s : world.State), PolyReachableWithin world start t s →
      ∀ (j : Fin k) (acts : (j : Fin k) → ActChan j),
      (∀ j', ∃ a : PolyAction piface,
        PolyAction.Legal (world.percept s).available a ∧ actProj j' a = acts j') →
      actProj j (combine (world.percept s).available acts) = acts j)
    (j : Fin k)
    (StateChan : Type)
    (stateProj : world.State → StateChan)
    (stepChan : StateChan → ActChan j → StateChan)
    (nonInterfering : ∀ t, t < splitHorizon → ∀ s, PolyReachableWithin world start t s →
      ∀ a, PolyAction.Legal (world.percept s).available a →
      stateProj (world.step s a) = stepChan (stateProj s) (actProj j a))
    (MemEquiv : ℕ → (agents j).Memory → (agents j).Memory → Prop)
    (memEquiv_init : MemEquiv 0 (agents j).initial (agents j).initial)
    (channelLocal : ∀ t, t < actSteps splitHorizon includeTerminalAct → ∀ m₁ m₂ s₁ s₂,
      PolyReachableWithin world start t s₁ → PolyReachableWithin world start t s₂ →
      MemEquiv t m₁ m₂ → stateProj s₁ = stateProj s₂ →
      actProj j ((agents j).act m₁ (world.percept s₁)).1 =
        actProj j ((agents j).act m₂ (world.percept s₂)).1 ∧
      (t + 1 < actSteps splitHorizon includeTerminalAct →
        MemEquiv (t + 1) ((agents j).act m₁ (world.percept s₁)).2
          ((agents j).act m₂ (world.percept s₂)).2)) :
    (fun t : Fin (splitHorizon + 1) =>
        stateProj (polyTraceOf world
          (parallelProductPolyAgentK agents ActChan actProj combine combineLegal)
          start t.val).1,
     fun t : Fin (actSteps splitHorizon includeTerminalAct) =>
        actProj j (polyTraceOf world
          (parallelProductPolyAgentK agents ActChan actProj combine combineLegal)
          start t.val).2)
    =
    (fun t : Fin (splitHorizon + 1) =>
        stateProj (polyTraceOf world (agents j) start t.val).1,
     fun t : Fin (actSteps splitHorizon includeTerminalAct) =>
        actProj j (polyTraceOf world (agents j) start t.val).2) := by
  let prod := parallelProductPolyAgentK agents ActChan actProj combine combineLegal
  have hInv : ∀ t, t ≤ splitHorizon →
      stateProj (PolyKernel.stateAt world prod start t) =
        stateProj (PolyKernel.stateAt world (agents j) start t) ∧
      (t < actSteps splitHorizon includeTerminalAct →
        MemEquiv t (PolyKernel.memoryAt world prod start t j)
          (PolyKernel.memoryAt world (agents j) start t)) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨rfl, fun _ => memEquiv_init⟩
    | succ t ih =>
      intro hSucc
      have htLt : t < splitHorizon := Nat.lt_of_succ_le hSucc
      have htLe : t ≤ splitHorizon := Nat.le_of_lt htLt
      have htAct : t < actSteps splitHorizon includeTerminalAct :=
        Nat.lt_of_lt_of_le htLt (splitHorizon_le_actSteps splitHorizon includeTerminalAct)
      rcases ih htLe with ⟨hS, hMfn⟩
      have hM := hMfn htAct
      have hReachProd : PolyReachableWithin world start t
          (PolyKernel.stateAt world prod start t) :=
        polyStateAt_reachableWithin world prod start (Nat.le_refl t)
      have hReachJ : PolyReachableWithin world start t
          (PolyKernel.stateAt world (agents j) start t) :=
        polyStateAt_reachableWithin world (agents j) start (Nat.le_refl t)
      have hLoc := channelLocal t htAct
        (PolyKernel.memoryAt world prod start t j)
        (PolyKernel.memoryAt world (agents j) start t)
        (PolyKernel.stateAt world prod start t)
        (PolyKernel.stateAt world (agents j) start t) hReachProd hReachJ hM hS
      have hAct : actProj j (PolyKernel.actionAt world prod start t) =
          actProj j (PolyKernel.actionAt world (agents j) start t) := by
        change actProj j (combine (world.percept (PolyKernel.stateAt world prod start t)).available
          (fun j' => actProj j' ((agents j').act (PolyKernel.memoryAt world prod start t j')
            (world.percept (PolyKernel.stateAt world prod start t))).1)) = _
        rw [actProj_combine t htAct (PolyKernel.stateAt world prod start t) hReachProd j _
          fun j' =>
            ⟨((agents j').act (PolyKernel.memoryAt world prod start t j')
              (world.percept (PolyKernel.stateAt world prod start t))).1,
              (agents j').legal _ _, rfl⟩]
        exact hLoc.1
      constructor
      · change stateProj (world.step (PolyKernel.stateAt world prod start t)
            (PolyKernel.actionAt world prod start t)) =
          stateProj (world.step (PolyKernel.stateAt world (agents j) start t)
            (PolyKernel.actionAt world (agents j) start t))
        rw [nonInterfering t htLt _ hReachProd _ (PolyKernel.actionAt_legal world prod start t),
          nonInterfering t htLt _ hReachJ _ (PolyKernel.actionAt_legal world (agents j) start t),
          hS, hAct]
      · exact hLoc.2
  refine Prod.ext (funext fun t => (hInv t.val (Nat.le_of_lt_succ t.isLt)).1) (funext fun t => ?_)
  have htLe : t.val ≤ splitHorizon :=
    Nat.le_of_lt_succ (Nat.lt_of_lt_of_le t.isLt (actSteps_le_succ splitHorizon includeTerminalAct))
  rcases hInv t.val htLe with ⟨hS, hMfn⟩
  have hM := hMfn t.isLt
  have hReachProd : PolyReachableWithin world start t.val
      (PolyKernel.stateAt world prod start t.val) :=
    polyStateAt_reachableWithin world prod start (Nat.le_refl t.val)
  have hReachJ : PolyReachableWithin world start t.val
      (PolyKernel.stateAt world (agents j) start t.val) :=
    polyStateAt_reachableWithin world (agents j) start (Nat.le_refl t.val)
  have hLoc := channelLocal t.val t.isLt
    (PolyKernel.memoryAt world prod start t.val j)
    (PolyKernel.memoryAt world (agents j) start t.val)
    (PolyKernel.stateAt world prod start t.val)
    (PolyKernel.stateAt world (agents j) start t.val) hReachProd hReachJ hM hS
  change actProj j (combine (world.percept (PolyKernel.stateAt world prod start t.val)).available
    (fun j' => actProj j' ((agents j').act (PolyKernel.memoryAt world prod start t.val j')
      (world.percept (PolyKernel.stateAt world prod start t.val))).1)) = _
  rw [actProj_combine t.val t.isLt (PolyKernel.stateAt world prod start t.val) hReachProd j _
    fun j' =>
      ⟨((agents j').act (PolyKernel.memoryAt world prod start t.val j')
        (world.percept (PolyKernel.stateAt world prod start t.val))).1,
        (agents j').legal _ _, rfl⟩]
  exact hLoc.1

structure PolyParallelChannelFactorization {piface : PolyInterface} (task : PolyTask piface)
    (constituents : PolyUncomposedConstituents piface) : Type 1 where
  k : ℕ
  splitHorizon : ℕ
  includeTerminalAct : Bool
  member : Fin k → constituents.ConstituentId
  ActChan : Fin k → Type
  actProj : (j : Fin k) → PolyAction piface → ActChan j
  combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface
  combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
    (∀ j, ∃ a : PolyAction piface, PolyAction.Legal mask a ∧ actProj j a = acts j) →
    PolyAction.Legal mask (combine mask acts)
  actProj_combine : ∀ (i : task.family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (task.family.world i).State),
    PolyReachableWithin (task.family.world i) (task.family.start i) t s →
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
  nonInterfering : ∀ (j : Fin k) (i : task.family.Index) (t : ℕ), t < splitHorizon →
    ∀ (s : (task.family.world i).State),
    PolyReachableWithin (task.family.world i) (task.family.start i) t s →
    ∀ (a : PolyAction piface),
      PolyAction.Legal ((task.family.world i).percept s).available a →
      stateProj j i ((task.family.world i).step s a) =
        stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (i : task.family.Index) → (t : ℕ) →
    (constituents.agent (member j)).Memory →
    (constituents.agent (member j)).Memory → Prop
  memEquiv_init : ∀ (j : Fin k) (i : task.family.Index),
    MemEquiv j i 0 (constituents.agent (member j)).initial
      (constituents.agent (member j)).initial
  channelLocal : ∀ (j : Fin k) (i : task.family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (m₁ m₂ : (constituents.agent (member j)).Memory)
      (s₁ s₂ : (task.family.world i).State),
    PolyReachableWithin (task.family.world i) (task.family.start i) t s₁ →
    PolyReachableWithin (task.family.world i) (task.family.start i) t s₂ →
    MemEquiv j i t m₁ m₂ →
    stateProj j i s₁ = stateProj j i s₂ →
    actProj j ((constituents.agent (member j)).act m₁
        ((task.family.world i).percept s₁)).1 =
      actProj j ((constituents.agent (member j)).act m₂
        ((task.family.world i).percept s₂)).1 ∧
    (t + 1 < actSteps splitHorizon includeTerminalAct →
      MemEquiv j i (t + 1) ((constituents.agent (member j)).act m₁
          ((task.family.world i).percept s₁)).2
        ((constituents.agent (member j)).act m₂
          ((task.family.world i).percept s₂)).2)
  JointGoal : (i : task.family.Index) →
    ((j : Fin k) →
      (Fin (splitHorizon + 1) → StateChan j i) ×
      (Fin (actSteps splitHorizon includeTerminalAct) → ActChan j)) → Prop
  goalOfChannels : ∀ (i : task.family.Index)
    (tr : ℕ → (task.family.world i).State × PolyAction piface),
    PolyValidTraceWithin (task.family.world i) (task.family.start i) splitHorizon tr →
    JointGoal i (fun j =>
      (fun t => stateProj j i (tr t.val).1,
       fun t => actProj j (tr t.val).2)) →
    task.Goal i tr
  constituentsSolve : ∀ (i : task.family.Index),
    JointGoal i (fun j =>
      (fun t => stateProj j i (polyTraceOf (task.family.world i) (constituents.agent (member j))
        (task.family.start i) t.val).1,
       fun t => actProj j (polyTraceOf (task.family.world i) (constituents.agent (member j))
        (task.family.start i) t.val).2))

def PolyParallelChannelFactorization.chanTrace {piface : PolyInterface} {task : PolyTask piface}
    {constituents : PolyUncomposedConstituents piface}
    (split : PolyParallelChannelFactorization task constituents)
    (j : Fin split.k) (i : task.family.Index)
    (tr : ℕ → (task.family.world i).State × PolyAction piface) :
    (Fin (split.splitHorizon + 1) → split.StateChan j i) ×
      (Fin (actSteps split.splitHorizon split.includeTerminalAct) → split.ActChan j) :=
  (fun t => split.stateProj j i (tr t.val).1, fun t => split.actProj j (tr t.val).2)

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
  refine split.goalOfChannels i _ (polyTraceOf_validTraceWithin _ _ _ split.splitHorizon) ?_
  have hTr :
      (fun j : Fin split.k =>
        (fun t : Fin (split.splitHorizon + 1) =>
          split.stateProj j i (polyTraceOf (task.family.world i) split.parallelProduct
            (task.family.start i) t.val).1,
         fun t : Fin (actSteps split.splitHorizon split.includeTerminalAct) =>
          split.actProj j (polyTraceOf (task.family.world i) split.parallelProduct
            (task.family.start i) t.val).2)) =
      (fun j : Fin split.k =>
        (fun t : Fin (split.splitHorizon + 1) =>
          split.stateProj j i (polyTraceOf (task.family.world i)
            (constituents.agent (split.member j)) (task.family.start i) t.val).1,
         fun t : Fin (actSteps split.splitHorizon split.includeTerminalAct) =>
          split.actProj j (polyTraceOf (task.family.world i)
            (constituents.agent (split.member j)) (task.family.start i) t.val).2)) := by
    funext j
    exact parallelProductPolyAgentK_chanTrace_eq_within
      (fun j' => constituents.agent (split.member j')) split.ActChan split.actProj split.combine
      split.combineLegal (task.family.world i) (task.family.start i) split.splitHorizon
      split.includeTerminalAct (split.actProj_combine i) j
      (split.StateChan j i) (split.stateProj j i) (split.stepChan j i)
      (split.nonInterfering j i) (split.MemEquiv j i) (split.memEquiv_init j i)
      (split.channelLocal j i)
  exact hTr.symm ▸ split.constituentsSolve i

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

def PolyHasDistinctConstituents {piface : PolyInterface} (family : PolyWorldClass piface)
    (horizon : ℕ) (constituents : PolyUncomposedConstituents piface) : Prop :=
  ∃ c₁ c₂ : constituents.ConstituentId, c₁ ≠ c₂ ∧
    ∃ (i : family.Index) (t : ℕ), t ≤ horizon ∧
      (PolyKernel.stateAt (family.world i) (constituents.agent c₁) (family.start i) t ≠
         PolyKernel.stateAt (family.world i) (constituents.agent c₂) (family.start i) t ∨
       PolyKernel.actionAt (family.world i) (constituents.agent c₁) (family.start i) t ≠
         PolyKernel.actionAt (family.world i) (constituents.agent c₂) (family.start i) t)

theorem PolyHasDistinctConstituents.nonempty {piface : PolyInterface}
    {family : PolyWorldClass piface} {horizon : ℕ}
    {constituents : PolyUncomposedConstituents piface}
    (hDist : PolyHasDistinctConstituents family horizon constituents) :
    Nonempty constituents.ConstituentId :=
  let ⟨c₁, _⟩ := hDist
  ⟨c₁⟩

def PolyNaiveWiringCoversDistinct {piface : PolyInterface} {Within : PolyAgent piface → Prop}
    {constituents : PolyUncomposedConstituents piface}
    (naiveWiring : PolySoundNaiveWiring piface Within constituents) : Prop :=
  ∃ p, naiveWiring.Admissible p ∧
    ∃ c₁ ∈ naiveWiring.members p, ∃ c₂ ∈ naiveWiring.members p, c₁ ≠ c₂

structure PolyResult {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    (scope : Frame2Scope) (task : PolyTask piface) (Within : PolyAgent piface → Prop)
    (cutoff freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PolyPublicSolverClass piface Within)
    (constituents : PolyUncomposedConstituents piface)
    (naiveWiring : PolySoundNaiveWiring piface Within constituents)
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
  constituentsDistinct : scope = .compositional →
    PolyHasDistinctConstituents task.family task.horizon constituents
  naiveWiringCovers : scope = .compositional → PolyNaiveWiringCoversDistinct naiveWiring
  constituentsFail : scope = .compositional →
    ∀ c, PolyDeterministicFails task (constituents.agent c)
  naiveWiringFails : scope = .compositional →
    ∀ p, naiveWiring.Admissible p → PolyDeterministicFails task (naiveWiring.wired p)
  nonDecomposable : scope = .compositional → PolyNonDecomposableOver task constituents
  nonFactorized : scope = .compositional → PolyNonFactorizedOver task constituents

theorem PolyResult.constituentsNonempty {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional) : Nonempty constituents.ConstituentId :=
  (res.constituentsDistinct hScope).nonempty

theorem PolyResult.impossible_of_subsingleton_constituents {Seed : Type} [Nonempty Seed]
    {piface : PolyInterface} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (hSub : Subsingleton constituents.ConstituentId) :
    ¬ PolyResult .compositional task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate := by
  intro res
  obtain ⟨c₁, c₂, hNe, _⟩ := res.constituentsDistinct rfl
  exact hNe (Subsingleton.elim c₁ c₂)

theorem PolyResult.refuses_experienceFree {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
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
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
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
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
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
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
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
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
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
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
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
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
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
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional) (seed : Seed) (c : constituents.ConstituentId)
    (hEq : candidate.agent seed = constituents.agent c) : False := by
  obtain ⟨index, hFail⟩ := res.constituentsFail hScope c
  rw [← hEq] at hFail
  exact hFail (res.candidateMeets seed index)

theorem PolyResult.refuses_publicSolver {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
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
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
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
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (hDecomp : PolyDisjointUnionDecomposable task constituents) : False :=
  res.nonDecomposable hScope hDecomp

theorem PolyResult.refuses_factorizedProductGoal {Seed : Type} [Nonempty Seed]
    {piface : PolyInterface} {scope : Frame2Scope} {task : PolyTask piface}
    {Within : PolyAgent piface → Prop} {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (split : PolyParallelChannelFactorization task constituents) : False :=
  res.nonFactorized hScope ⟨split⟩

def IsPolyPublicSolverMixture {Seed : Type} {piface : PolyInterface}
    {Within : PolyAgent piface → Prop}
    (publicSolvers : PolyPublicSolverClass piface Within) (dist : SeedDist Seed)
    (rival : SeededPolyAgent Seed piface) : Prop :=
  ∀ seed ∈ dist.support, ∃ p, publicSolvers.Admissible p ∧ rival.agent seed = publicSolvers.solver p

def IsPolyConstituentMixture {Seed : Type} {piface : PolyInterface}
    (constituents : PolyUncomposedConstituents piface) (dist : SeedDist Seed)
    (rival : SeededPolyAgent Seed piface) : Prop :=
  ∀ seed ∈ dist.support, ∃ c : constituents.ConstituentId, rival.agent seed = constituents.agent c

def IsPolyNaiveWiringMixture {Seed : Type} {piface : PolyInterface}
    {Within : PolyAgent piface → Prop}
    {constituents : PolyUncomposedConstituents piface}
    (naiveWiring : PolySoundNaiveWiring piface Within constituents) (dist : SeedDist Seed)
    (rival : SeededPolyAgent Seed piface) : Prop :=
  ∀ seed ∈ dist.support, ∃ p, naiveWiring.Admissible p ∧ rival.agent seed = naiveWiring.wired p

def IsPolyActiveRival {piface : PolyInterface} (scope : Frame2Scope)
    (family : PolyWorldClass piface) (Within : PolyAgent piface → Prop)
    (cutoff freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PolyPublicSolverClass piface Within)
    (constituents : PolyUncomposedConstituents piface)
    (naiveWiring : PolySoundNaiveWiring piface Within constituents)
    (agent : PolyAgent piface) : Prop :=
  PolyExperienceFree agent ∨
  PolyReactive agent ∨
  (requirePerceiving = true ∧ PolyRunsAsRewardOnly family agent) ∨
  (Within agent ∧ ∃ w, w ≤ freezeWindow ∧
    PolyFreezesWithWindowOnClass family agent cutoff w) ∨
  (∃ p, publicSolvers.Admissible p ∧ agent = publicSolvers.solver p) ∨
  (scope = .compositional ∧ ∃ c : constituents.ConstituentId, agent = constituents.agent c) ∨
  (scope = .compositional ∧ ∃ p, naiveWiring.Admissible p ∧ agent = naiveWiring.wired p)

def IsPolyUnionRivalMixture {Seed : Type} {piface : PolyInterface} (scope : Frame2Scope)
    (family : PolyWorldClass piface) (Within : PolyAgent piface → Prop)
    (cutoff freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PolyPublicSolverClass piface Within)
    (constituents : PolyUncomposedConstituents piface)
    (naiveWiring : PolySoundNaiveWiring piface Within constituents)
    (dist : SeedDist Seed) (rival : SeededPolyAgent Seed piface) : Prop :=
  ∀ seed ∈ dist.support,
    IsPolyActiveRival scope family Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring (rival.agent seed)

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

def PolyExpectedRegretSpec.withDist {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyExpectedRegretSpec Seed piface family)
    {RivalSeed : Type} (rivalDist : SeedDist RivalSeed) :
    PolyExpectedRegretSpec RivalSeed piface family where
  dist := rivalDist
  regret := spec.regret
  regretNonneg := spec.regretNonneg
  minHorizon := spec.minHorizon
  withinHorizon := spec.withinHorizon
  bound := spec.bound
  sameWorld := spec.sameWorld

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

theorem PolyExpectedRegretSpec.upTo_withDist {Seed RivalSeed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyExpectedRegretSpec Seed piface family)
    (maxHorizon : ℕ) (rivalDist : SeedDist RivalSeed) :
    (spec.upTo maxHorizon).withDist rivalDist = (spec.withDist rivalDist).upTo maxHorizon := rfl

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
  ∀ i : family.Index,
    ∃ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (cover : SeededPolyAgent RivalSeed piface),
      IsPolyConstituentMixture constituents rivalDist cover ∧
      (∀ horizon, spec.minHorizon ≤ horizon →
        rivalDist.expect (fun s => spec.regret i horizon
          (polyTraceOf (family.world i) (cover.agent s) (family.start i))) ≤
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
  intro i
  obtain ⟨RivalSeed, rivalDist, cover, hMix, hLe⟩ := hDecomp i
  refine ⟨RivalSeed, rivalDist, cover, hMix, fun h hMin => ?_⟩
  dsimp only [PolyExpectedRegretSpec.upTo]
  by_cases hActive : spec.minHorizon ≤ h ∧ h ≤ maxHorizon
  · simp only [hActive]
    exact hLe h hMin
  · simp only [hActive, ↓reduceIte, rivalDist.expect_const, le_rfl]

structure PolyExpectedRegretParallelChannelFactorization {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyExpectedRegretSpec Seed piface family)
    (maxHorizon : ℕ) (constituents : PolyUncomposedConstituents piface) : Type 1 where
  k : ℕ
  splitHorizon : ℕ
  includeTerminalAct : Bool
  member : Fin k → SeededPolyAgent Seed piface
  memberMix : ∀ j : Fin k, IsPolyConstituentMixture constituents spec.dist (member j)
  ActChan : Fin k → Type
  actProj : (j : Fin k) → PolyAction piface → ActChan j
  combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface
  combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
    (∀ j, ∃ a : PolyAction piface, PolyAction.Legal mask a ∧ actProj j a = acts j) →
    PolyAction.Legal mask (combine mask acts)
  actProj_combine : ∀ (i : family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (family.world i).State),
    PolyReachableWithin (family.world i) (family.start i) t s →
    ∀ (j : Fin k) (acts : (j : Fin k) → ActChan j),
    (∀ j', ∃ a : PolyAction piface,
      PolyAction.Legal ((family.world i).percept s).available a ∧ actProj j' a = acts j') →
    actProj j (combine ((family.world i).percept s).available acts) = acts j
  StateChan : Fin k → family.Index → Type
  stateProj : (j : Fin k) → (i : family.Index) → (family.world i).State → StateChan j i
  stepChan : (j : Fin k) → (i : family.Index) → StateChan j i → ActChan j → StateChan j i
  nonInterfering : ∀ (j : Fin k) (i : family.Index) (t : ℕ), t < splitHorizon →
    ∀ (s : (family.world i).State),
    PolyReachableWithin (family.world i) (family.start i) t s →
    ∀ (a : PolyAction piface),
      PolyAction.Legal ((family.world i).percept s).available a →
      stateProj j i ((family.world i).step s a) =
        stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (seed : Seed) → (i : family.Index) → (t : ℕ) →
    ((member j).agent seed).Memory → ((member j).agent seed).Memory → Prop
  memEquiv_init : ∀ (j : Fin k) (seed : Seed) (i : family.Index),
    MemEquiv j seed i 0 ((member j).agent seed).initial ((member j).agent seed).initial
  channelLocal : ∀ (j : Fin k) (seed : Seed) (i : family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (m₁ m₂ : ((member j).agent seed).Memory) (s₁ s₂ : (family.world i).State),
    PolyReachableWithin (family.world i) (family.start i) t s₁ →
    PolyReachableWithin (family.world i) (family.start i) t s₂ →
    MemEquiv j seed i t m₁ m₂ →
    stateProj j i s₁ = stateProj j i s₂ →
    actProj j (((member j).agent seed).act m₁ ((family.world i).percept s₁)).1 =
      actProj j (((member j).agent seed).act m₂ ((family.world i).percept s₂)).1 ∧
    (t + 1 < actSteps splitHorizon includeTerminalAct →
      MemEquiv j seed i (t + 1) (((member j).agent seed).act m₁ ((family.world i).percept s₁)).2
        (((member j).agent seed).act m₂ ((family.world i).percept s₂)).2)
  jointRegret : (i : family.Index) → (h : ℕ) →
    ((j : Fin k) →
      (Fin (splitHorizon + 1) → StateChan j i) ×
      (Fin (actSteps splitHorizon includeTerminalAct) → ActChan j)) → ℚ
  regretLeJoint : ∀ (i : family.Index) (h : ℕ), spec.minHorizon ≤ h → h ≤ maxHorizon →
    ∀ (tr : ℕ → (family.world i).State × PolyAction piface),
    PolyValidTraceWithin (family.world i) (family.start i) splitHorizon tr →
    spec.regret i h tr ≤
      jointRegret i h (fun j =>
        (fun t => stateProj j i (tr t.val).1,
         fun t => actProj j (tr t.val).2))
  jointExpectBound : ∀ (i : family.Index) (h : ℕ), spec.minHorizon ≤ h → h ≤ maxHorizon →
    spec.dist.expect (fun seed => jointRegret i h (fun j =>
      (fun t => stateProj j i (polyTraceOf (family.world i) ((member j).agent seed)
        (family.start i) t.val).1,
       fun t => actProj j (polyTraceOf (family.world i) ((member j).agent seed)
        (family.start i) t.val).2))) ≤
      spec.bound h

def PolyExpectedRegretParallelChannelFactorization.parallelProduct {Seed : Type}
    {piface : PolyInterface} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {maxHorizon : ℕ}
    {constituents : PolyUncomposedConstituents piface}
    (split : PolyExpectedRegretParallelChannelFactorization spec maxHorizon constituents) :
    SeededPolyAgent Seed piface :=
  seededParallelProductPolyK split.member split.ActChan split.actProj split.combine
    split.combineLegal

theorem PolyExpectedRegretParallelChannelFactorization.parallelProduct_meets {Seed : Type}
    {piface : PolyInterface} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {maxHorizon : ℕ}
    {constituents : PolyUncomposedConstituents piface}
    (split : PolyExpectedRegretParallelChannelFactorization spec maxHorizon constituents) :
    PolyMeetsExpectedRegret (spec.upTo maxHorizon) split.parallelProduct := by
  rw [polyMeetsExpectedRegret_upTo_iff]
  intro i h hMin hLe
  have hPoint : ∀ seed,
      spec.regret i h
          (polyTraceOf (family.world i) (split.parallelProduct.agent seed) (family.start i)) ≤
        split.jointRegret i h (fun j =>
          (fun t : Fin (split.splitHorizon + 1) =>
            split.stateProj j i (polyTraceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t.val).1,
           fun t : Fin (actSteps split.splitHorizon split.includeTerminalAct) =>
            split.actProj j (polyTraceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t.val).2)) := by
    intro seed
    have hLeJoint := split.regretLeJoint i h hMin hLe
      (polyTraceOf (family.world i) (split.parallelProduct.agent seed) (family.start i))
      (polyTraceOf_validTraceWithin (family.world i) (split.parallelProduct.agent seed)
        (family.start i) split.splitHorizon)
    have hEq :
        (fun j : Fin split.k =>
          (fun t : Fin (split.splitHorizon + 1) =>
            split.stateProj j i (polyTraceOf (family.world i) (split.parallelProduct.agent seed)
              (family.start i) t.val).1,
           fun t : Fin (actSteps split.splitHorizon split.includeTerminalAct) =>
            split.actProj j (polyTraceOf (family.world i) (split.parallelProduct.agent seed)
              (family.start i) t.val).2)) =
        (fun j : Fin split.k =>
          (fun t : Fin (split.splitHorizon + 1) =>
            split.stateProj j i (polyTraceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t.val).1,
           fun t : Fin (actSteps split.splitHorizon split.includeTerminalAct) =>
            split.actProj j (polyTraceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t.val).2)) := by
      funext j
      exact parallelProductPolyAgentK_chanTrace_eq_within
        (fun j' => (split.member j').agent seed) split.ActChan split.actProj split.combine
        split.combineLegal (family.world i) (family.start i) split.splitHorizon
        split.includeTerminalAct (split.actProj_combine i) j
        (split.StateChan j i) (split.stateProj j i) (split.stepChan j i)
        (split.nonInterfering j i) (split.MemEquiv j seed i) (split.memEquiv_init j seed i)
        (split.channelLocal j seed i)
    rwa [hEq] at hLeJoint
  exact le_trans (spec.dist.expect_mono fun s _ => hPoint s)
    (split.jointExpectBound i h hMin hLe)

theorem PolyExpectedRegretParallelChannelFactorization.parallelProduct_experienceFree {Seed : Type}
    {piface : PolyInterface} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {maxHorizon : ℕ}
    {constituents : PolyUncomposedConstituents piface}
    (split : PolyExpectedRegretParallelChannelFactorization spec maxHorizon constituents)
    (allFree : ∀ c : constituents.ConstituentId, PolyExperienceFree (constituents.agent c)) :
    ∀ seed ∈ spec.dist.support, PolyExperienceFree (split.parallelProduct.agent seed) :=
  fun seed hs =>
    parallelProductPolyAgentK_experienceFree (fun j => (split.member j).agent seed)
      split.ActChan split.actProj split.combine split.combineLegal fun j => by
        obtain ⟨c, hEq⟩ := split.memberMix j seed hs
        rw [hEq]
        exact allFree c

def PolyExpectedRegretParallelChannelFactorization.restrict {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} {spec : PolyExpectedRegretSpec Seed piface family}
    {h₁ h₂ : ℕ} {constituents : PolyUncomposedConstituents piface}
    (split : PolyExpectedRegretParallelChannelFactorization spec h₂ constituents) (hLe : h₁ ≤ h₂) :
    PolyExpectedRegretParallelChannelFactorization spec h₁ constituents where
  k := split.k
  splitHorizon := split.splitHorizon
  includeTerminalAct := split.includeTerminalAct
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
  jointRegret := split.jointRegret
  regretLeJoint i h hMin hh := split.regretLeJoint i h hMin (Nat.le_trans hh hLe)
  jointExpectBound i h hMin hh := split.jointExpectBound i h hMin (Nat.le_trans hh hLe)

def PolyExpectedRegretNonFactorizedOver {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyExpectedRegretSpec Seed piface family)
    (maxHorizon : ℕ) (constituents : PolyUncomposedConstituents piface) : Prop :=
  ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed),
    ¬ Nonempty
      (PolyExpectedRegretParallelChannelFactorization (spec.withDist rivalDist) maxHorizon
        constituents)

structure PolyExpectedRegretResult {Seed : Type} {piface : PolyInterface}
    (scope : Frame2Scope) (family : PolyWorldClass piface)
    (spec : PolyExpectedRegretSpec Seed piface family) (Within : PolyAgent piface → Prop)
    (cutoff horizon freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PolyPublicSolverClass piface Within)
    (constituents : PolyUncomposedConstituents piface)
    (naiveWiring : PolySoundNaiveWiring piface Within constituents)
    (candidate : SeededPolyAgent Seed piface) : Prop where
  beforeHorizon : cutoff < horizon
  horizonActive : spec.minHorizon ≤ horizon
  candidateMeets : PolyMeetsExpectedRegret spec candidate
  candidateWithin : ∀ seed, Within (candidate.agent seed)
  beatsUnionRivalMixture : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface),
    IsPolyUnionRivalMixture scope family Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring rivalDist rival →
      ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival
  constituentsDistinct : scope = .compositional →
    PolyHasDistinctConstituents family horizon constituents
  naiveWiringCovers : scope = .compositional → PolyNaiveWiringCoversDistinct naiveWiring
  nonDecomposable : scope = .compositional →
    PolyExpectedRegretNonDecomposableOver (spec.upTo horizon) constituents
  nonFactorized : scope = .compositional →
    PolyExpectedRegretNonFactorizedOver spec horizon constituents

theorem PolyExpectedRegretResult.beatsExperienceFree {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface)
    (free : ∀ seed ∈ rivalDist.support, PolyExperienceFree (rival.agent seed)) :
    ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs => Or.inl (free s hs)

theorem PolyExpectedRegretResult.beatsReactive {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface)
    (react : ∀ seed ∈ rivalDist.support, PolyReactive (rival.agent seed)) :
    ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs => Or.inr (Or.inl (react s hs))

theorem PolyExpectedRegretResult.beatsRewardOnly {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPerc : requirePerceiving = true)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface)
    (blind : ∀ seed ∈ rivalDist.support, PolyRunsAsRewardOnly family (rival.agent seed)) :
    ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inl ⟨hPerc, blind s hs⟩))

theorem PolyExpectedRegretResult.beatsStopsLearning {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface)
    (fits : ∀ seed ∈ rivalDist.support, Within (rival.agent seed)) (w : ℕ) (hw : w ≤ freezeWindow)
    (frozen : ∀ seed ∈ rivalDist.support,
      PolyFreezesWithWindowOnClass family (rival.agent seed) cutoff w) :
    ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inl ⟨fits s hs, w, hw, frozen s hs⟩)))

theorem PolyExpectedRegretResult.beatsPublicSolver {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface)
    (hPub : IsPolyPublicSolverMixture publicSolvers rivalDist rival) :
    ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hPub s hs)))))

theorem PolyExpectedRegretResult.constituentsFail {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface)
    (hMix : IsPolyConstituentMixture constituents rivalDist rival) :
    ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hScope, hMix s hs⟩)))))

theorem PolyExpectedRegretResult.naiveWiringFails {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface)
    (hNaive : IsPolyNaiveWiringMixture naiveWiring rivalDist rival) :
    ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hScope, hNaive s hs⟩)))))

theorem PolyExpectedRegretResult.constituentsNonempty {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional) : Nonempty constituents.ConstituentId :=
  (res.constituentsDistinct hScope).nonempty

theorem PolyExpectedRegretResult.impossible_of_subsingleton_constituents {Seed : Type}
    {piface : PolyInterface} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (hSub : Subsingleton constituents.ConstituentId) :
    ¬ PolyExpectedRegretResult .compositional family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate := by
  intro res
  obtain ⟨c₁, c₂, hNe, _⟩ := res.constituentsDistinct rfl
  exact hNe (Subsingleton.elim c₁ c₂)

theorem PolyExpectedRegretResult.refuses_unionRivalMixture {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hMix : IsPolyUnionRivalMixture scope family Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring spec.dist candidate) : False :=
  res.beatsUnionRivalMixture Seed spec.dist candidate hMix (res.candidateMeets.upTo horizon)

theorem PolyExpectedRegretResult.refuses_experienceFree {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (free : ∀ seed ∈ spec.dist.support, PolyExperienceFree (candidate.agent seed)) : False :=
  res.beatsExperienceFree Seed spec.dist candidate free (res.candidateMeets.upTo horizon)

theorem PolyExpectedRegretResult.refuses_reactive {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (react : ∀ seed ∈ spec.dist.support, PolyReactive (candidate.agent seed)) : False :=
  res.beatsReactive Seed spec.dist candidate react (res.candidateMeets.upTo horizon)

theorem PolyExpectedRegretResult.refuses_frozenWithWindow {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {w : ℕ} (hw : w ≤ freezeWindow)
    (frozen : ∀ seed ∈ spec.dist.support,
      PolyFreezesWithWindowOnClass family (candidate.agent seed) cutoff w) :
    False :=
  res.beatsStopsLearning Seed spec.dist candidate (fun s _ => res.candidateWithin s) w hw frozen
    (res.candidateMeets.upTo horizon)

theorem PolyExpectedRegretResult.refuses_frozenWithWindow_le {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t w : ℕ} (ht : t ≤ cutoff) (hw : w ≤ freezeWindow)
    (frozen : ∀ seed ∈ spec.dist.support,
      PolyFreezesWithWindowOnClass family (candidate.agent seed) t w) : False :=
  res.refuses_frozenWithWindow hw fun seed hs => (frozen seed hs).mono_time ht

theorem PolyExpectedRegretResult.refuses_frozen {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (frozen : ∀ seed ∈ spec.dist.support, PolyFreezesOnClass family (candidate.agent seed) cutoff) :
    False :=
  res.refuses_frozenWithWindow (Nat.zero_le freezeWindow) fun seed hs =>
    (frozen seed hs).freezesWithWindow_zero

theorem PolyExpectedRegretResult.refuses_frozen_le {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t : ℕ} (hle : t ≤ cutoff)
    (frozen : ∀ seed ∈ spec.dist.support, PolyFreezesOnClass family (candidate.agent seed) t) :
    False :=
  res.refuses_frozen fun seed hs => (frozen seed hs).mono hle

theorem PolyExpectedRegretResult.refuses_rewardOnly {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPerc : requirePerceiving = true)
    (blind : ∀ seed ∈ spec.dist.support, PolyRunsAsRewardOnly family (candidate.agent seed)) :
    False :=
  res.beatsRewardOnly hPerc Seed spec.dist candidate blind (res.candidateMeets.upTo horizon)

theorem PolyExpectedRegretResult.refuses_constituent {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (hMix : IsPolyConstituentMixture constituents spec.dist candidate) : False :=
  res.constituentsFail hScope Seed spec.dist candidate hMix (res.candidateMeets.upTo horizon)

theorem PolyExpectedRegretResult.refuses_publicSolver {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPub : IsPolyPublicSolverMixture publicSolvers spec.dist candidate) : False :=
  res.beatsPublicSolver Seed spec.dist candidate hPub (res.candidateMeets.upTo horizon)

theorem PolyExpectedRegretResult.refuses_naiveWiring {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (hNaive : IsPolyNaiveWiringMixture naiveWiring spec.dist candidate) : False :=
  res.naiveWiringFails hScope Seed spec.dist candidate hNaive (res.candidateMeets.upTo horizon)

theorem PolyExpectedRegretResult.refuses_disjointUnion {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (hDecomp : PolyExpectedRegretDisjointUnionDecomposable spec constituents) : False :=
  res.nonDecomposable hScope (hDecomp.upTo horizon)

theorem PolyExpectedRegretResult.refuses_factorizedGoal {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (split : PolyExpectedRegretParallelChannelFactorization spec horizon constituents) : False :=
  res.nonFactorized hScope Seed spec.dist ⟨split⟩

theorem PolyExpectedRegretResult.refuses_factorizedGoal_anyDist {Seed : Type}
    {piface : PolyInterface} {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    {RivalSeed : Type} (rivalDist : SeedDist RivalSeed)
    (split : PolyExpectedRegretParallelChannelFactorization (spec.withDist rivalDist) horizon
      constituents) : False :=
  res.nonFactorized hScope RivalSeed rivalDist ⟨split⟩

theorem PolyExpectedRegretResult.impossible_of_vacuous_upTo {Seed : Type}
    {piface : PolyInterface} {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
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
  have hFree : ∀ _ ∈ spec.dist.support, PolyExperienceFree stub := fun _ _ => ⟨id, fun _ _ => rfl⟩
  refine res.beatsExperienceFree Seed spec.dist ⟨fun _ => stub⟩ hFree ?_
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
  failBound : ℚ
  failBoundPos : 0 < failBound
  failBoundLtOne : failBound < 1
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

def PolyHighProbSpec.withDist {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyHighProbSpec Seed piface family)
    {RivalSeed : Type} (rivalDist : SeedDist RivalSeed) :
    PolyHighProbSpec RivalSeed piface family where
  dist := rivalDist
  horizon := spec.horizon
  failBound := spec.failBound
  failBoundPos := spec.failBoundPos
  failBoundLtOne := spec.failBoundLtOne
  Goal := spec.Goal
  withinHorizon := spec.withinHorizon
  sameWorld := spec.sameWorld

def PolyHighProbSpec.ofPolyTask {Seed : Type} {piface : PolyInterface}
    (task : PolyTask piface) (dist : SeedDist Seed)
    (failBound : ℚ) (hPos : 0 < failBound) (hLtOne : failBound < 1) :
    PolyHighProbSpec Seed piface task.family where
  dist := dist
  horizon := task.horizon
  failBound := failBound
  failBoundPos := hPos
  failBoundLtOne := hLtOne
  Goal := task.Goal
  withinHorizon := task.withinHorizon
  sameWorld := task.sameWorld

def PolyMeetsHighProb {Seed : Type} {piface : PolyInterface} {family : PolyWorldClass piface}
    (spec : PolyHighProbSpec Seed piface family) (candidate : SeededPolyAgent Seed piface) : Prop :=
  ∀ index,
    spec.dist.failProb (fun seed =>
      ¬ spec.Goal index (polyTraceOf (family.world index) (candidate.agent seed)
        (family.start index))) ≤ spec.failBound

def PolyFailsHighProb {Seed : Type} {piface : PolyInterface} {family : PolyWorldClass piface}
    (spec : PolyHighProbSpec Seed piface family) (rival : PolyAgent piface) : Prop :=
  ∃ index, ¬ spec.Goal index (polyTraceOf (family.world index) rival (family.start index))

theorem polyDeterministic_implies_highProb {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    (task : PolyTask piface) (dist : SeedDist Seed) (failBound : ℚ)
    (hPos : 0 < failBound) (hLtOne : failBound < 1) (candidate : SeededPolyAgent Seed piface)
    (meets : PolyDeterministicMeets task candidate) :
    PolyMeetsHighProb (PolyHighProbSpec.ofPolyTask task dist failBound hPos hLtOne) candidate := by
  intro index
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
  obtain ⟨index, hFail⟩ := fails
  have hSmall := meets index
  have hOneLe : (1 : ℚ) ≤ spec.failBound := by
    rw [← spec.dist.failProb_univ]
    exact le_trans (spec.dist.failProb_mono fun _ _ _ => hFail) hSmall
  exact not_lt_of_ge hOneLe spec.failBoundLtOne

def PolyHighProbDisjointUnionDecomposable {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyHighProbSpec Seed piface family)
    (constituents : PolyUncomposedConstituents piface) : Prop :=
  ∀ i : family.Index,
    ∃ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (cover : SeededPolyAgent RivalSeed piface),
      IsPolyConstituentMixture constituents rivalDist cover ∧
      rivalDist.failProb (fun s =>
        ¬ spec.Goal i (polyTraceOf (family.world i) (cover.agent s) (family.start i))) ≤
          spec.failBound

def PolyHighProbNonDecomposableOver {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyHighProbSpec Seed piface family)
    (constituents : PolyUncomposedConstituents piface) : Prop :=
  ¬ PolyHighProbDisjointUnionDecomposable spec constituents

structure PolyHighProbParallelChannelFactorization {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyHighProbSpec Seed piface family)
    (constituents : PolyUncomposedConstituents piface) : Type 1 where
  k : ℕ
  splitHorizon : ℕ
  includeTerminalAct : Bool
  member : Fin k → SeededPolyAgent Seed piface
  memberMix : ∀ j : Fin k, IsPolyConstituentMixture constituents spec.dist (member j)
  ActChan : Fin k → Type
  actProj : (j : Fin k) → PolyAction piface → ActChan j
  combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface
  combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
    (∀ j, ∃ a : PolyAction piface, PolyAction.Legal mask a ∧ actProj j a = acts j) →
    PolyAction.Legal mask (combine mask acts)
  actProj_combine : ∀ (i : family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (family.world i).State),
    PolyReachableWithin (family.world i) (family.start i) t s →
    ∀ (j : Fin k) (acts : (j : Fin k) → ActChan j),
    (∀ j', ∃ a : PolyAction piface,
      PolyAction.Legal ((family.world i).percept s).available a ∧ actProj j' a = acts j') →
    actProj j (combine ((family.world i).percept s).available acts) = acts j
  StateChan : Fin k → family.Index → Type
  stateProj : (j : Fin k) → (i : family.Index) → (family.world i).State → StateChan j i
  stepChan : (j : Fin k) → (i : family.Index) → StateChan j i → ActChan j → StateChan j i
  nonInterfering : ∀ (j : Fin k) (i : family.Index) (t : ℕ), t < splitHorizon →
    ∀ (s : (family.world i).State),
    PolyReachableWithin (family.world i) (family.start i) t s →
    ∀ (a : PolyAction piface),
      PolyAction.Legal ((family.world i).percept s).available a →
      stateProj j i ((family.world i).step s a) =
        stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (seed : Seed) → (i : family.Index) → (t : ℕ) →
    ((member j).agent seed).Memory → ((member j).agent seed).Memory → Prop
  memEquiv_init : ∀ (j : Fin k) (seed : Seed) (i : family.Index),
    MemEquiv j seed i 0 ((member j).agent seed).initial ((member j).agent seed).initial
  channelLocal : ∀ (j : Fin k) (seed : Seed) (i : family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (m₁ m₂ : ((member j).agent seed).Memory) (s₁ s₂ : (family.world i).State),
    PolyReachableWithin (family.world i) (family.start i) t s₁ →
    PolyReachableWithin (family.world i) (family.start i) t s₂ →
    MemEquiv j seed i t m₁ m₂ →
    stateProj j i s₁ = stateProj j i s₂ →
    actProj j (((member j).agent seed).act m₁ ((family.world i).percept s₁)).1 =
      actProj j (((member j).agent seed).act m₂ ((family.world i).percept s₂)).1 ∧
    (t + 1 < actSteps splitHorizon includeTerminalAct →
      MemEquiv j seed i (t + 1) (((member j).agent seed).act m₁ ((family.world i).percept s₁)).2
        (((member j).agent seed).act m₂ ((family.world i).percept s₂)).2)
  JointGoal : (i : family.Index) →
    ((j : Fin k) →
      (Fin (splitHorizon + 1) → StateChan j i) ×
      (Fin (actSteps splitHorizon includeTerminalAct) → ActChan j)) → Prop
  goalOfChannels : ∀ (i : family.Index)
    (tr : ℕ → (family.world i).State × PolyAction piface),
    PolyValidTraceWithin (family.world i) (family.start i) splitHorizon tr →
    JointGoal i (fun j =>
      (fun t => stateProj j i (tr t.val).1,
       fun t => actProj j (tr t.val).2)) →
    spec.Goal i tr
  jointSmallFailure : ∀ (i : family.Index),
    spec.dist.failProb (fun seed =>
      ¬ JointGoal i (fun j =>
        (fun t => stateProj j i (polyTraceOf (family.world i) ((member j).agent seed)
          (family.start i) t.val).1,
         fun t => actProj j (polyTraceOf (family.world i) ((member j).agent seed)
          (family.start i) t.val).2))) ≤ spec.failBound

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
  intro i
  refine le_trans (spec.dist.failProb_mono fun seed _ hNotGoal => ?_) (split.jointSmallFailure i)
  intro hJoint
  apply hNotGoal
  refine split.goalOfChannels i _ (polyTraceOf_validTraceWithin _ _ _ split.splitHorizon) ?_
  have hTr :
      (fun j : Fin split.k =>
        (fun t : Fin (split.splitHorizon + 1) =>
          split.stateProj j i (polyTraceOf (family.world i) (split.parallelProduct.agent seed)
            (family.start i) t.val).1,
         fun t : Fin (actSteps split.splitHorizon split.includeTerminalAct) =>
          split.actProj j (polyTraceOf (family.world i) (split.parallelProduct.agent seed)
            (family.start i) t.val).2)) =
      (fun j : Fin split.k =>
        (fun t : Fin (split.splitHorizon + 1) =>
          split.stateProj j i (polyTraceOf (family.world i) ((split.member j).agent seed)
            (family.start i) t.val).1,
         fun t : Fin (actSteps split.splitHorizon split.includeTerminalAct) =>
          split.actProj j (polyTraceOf (family.world i) ((split.member j).agent seed)
            (family.start i) t.val).2)) := by
    funext j
    exact parallelProductPolyAgentK_chanTrace_eq_within
      (fun j' => (split.member j').agent seed) split.ActChan split.actProj split.combine
      split.combineLegal (family.world i) (family.start i) split.splitHorizon
      split.includeTerminalAct (split.actProj_combine i) j
      (split.StateChan j i) (split.stateProj j i) (split.stepChan j i)
      (split.nonInterfering j i) (split.MemEquiv j seed i) (split.memEquiv_init j seed i)
      (split.channelLocal j seed i)
  exact hTr.symm ▸ hJoint

theorem PolyHighProbParallelChannelFactorization.parallelProduct_experienceFree {Seed : Type}
    {piface : PolyInterface} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family}
    {constituents : PolyUncomposedConstituents piface}
    (split : PolyHighProbParallelChannelFactorization spec constituents)
    (allFree : ∀ c : constituents.ConstituentId, PolyExperienceFree (constituents.agent c)) :
    ∀ seed ∈ spec.dist.support, PolyExperienceFree (split.parallelProduct.agent seed) :=
  fun seed hs =>
    parallelProductPolyAgentK_experienceFree (fun j => (split.member j).agent seed)
      split.ActChan split.actProj split.combine split.combineLegal fun j => by
        obtain ⟨c, hEq⟩ := split.memberMix j seed hs
        rw [hEq]
        exact allFree c

def PolyHighProbNonFactorizedOver {Seed : Type} {piface : PolyInterface}
    {family : PolyWorldClass piface} (spec : PolyHighProbSpec Seed piface family)
    (constituents : PolyUncomposedConstituents piface) : Prop :=
  ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed),
    ¬ Nonempty (PolyHighProbParallelChannelFactorization (spec.withDist rivalDist) constituents)

structure PolyHighProbResult {Seed : Type} {piface : PolyInterface}
    (scope : Frame2Scope) (family : PolyWorldClass piface)
    (spec : PolyHighProbSpec Seed piface family) (Within : PolyAgent piface → Prop)
    (cutoff freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PolyPublicSolverClass piface Within)
    (constituents : PolyUncomposedConstituents piface)
    (naiveWiring : PolySoundNaiveWiring piface Within constituents)
    (candidate : SeededPolyAgent Seed piface) : Prop where
  beforeHorizon : cutoff < spec.horizon
  candidateMeets : PolyMeetsHighProb spec candidate
  candidateWithin : ∀ seed, Within (candidate.agent seed)
  beatsUnionRivalMixture : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface),
    IsPolyUnionRivalMixture scope family Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring rivalDist rival →
      ¬ PolyMeetsHighProb (spec.withDist rivalDist) rival
  constituentsDistinct : scope = .compositional →
    PolyHasDistinctConstituents family spec.horizon constituents
  naiveWiringCovers : scope = .compositional → PolyNaiveWiringCoversDistinct naiveWiring
  nonDecomposable : scope = .compositional → PolyHighProbNonDecomposableOver spec constituents
  nonFactorized : scope = .compositional → PolyHighProbNonFactorizedOver spec constituents

theorem PolyHighProbResult.beatsExperienceFree {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface)
    (free : ∀ seed ∈ rivalDist.support, PolyExperienceFree (rival.agent seed)) :
    ¬ PolyMeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs => Or.inl (free s hs)

theorem PolyHighProbResult.beatsReactive {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface)
    (react : ∀ seed ∈ rivalDist.support, PolyReactive (rival.agent seed)) :
    ¬ PolyMeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs => Or.inr (Or.inl (react s hs))

theorem PolyHighProbResult.beatsRewardOnly {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPerc : requirePerceiving = true)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface)
    (blind : ∀ seed ∈ rivalDist.support, PolyRunsAsRewardOnly family (rival.agent seed)) :
    ¬ PolyMeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inl ⟨hPerc, blind s hs⟩))

theorem PolyHighProbResult.beatsStopsLearning {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface)
    (fits : ∀ seed ∈ rivalDist.support, Within (rival.agent seed)) (w : ℕ) (hw : w ≤ freezeWindow)
    (frozen : ∀ seed ∈ rivalDist.support,
      PolyFreezesWithWindowOnClass family (rival.agent seed) cutoff w) :
    ¬ PolyMeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inl ⟨fits s hs, w, hw, frozen s hs⟩)))

theorem PolyHighProbResult.beatsPublicSolver {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface)
    (hPub : IsPolyPublicSolverMixture publicSolvers rivalDist rival) :
    ¬ PolyMeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hPub s hs)))))

theorem PolyHighProbResult.constituentsFail {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface)
    (hMix : IsPolyConstituentMixture constituents rivalDist rival) :
    ¬ PolyMeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hScope, hMix s hs⟩)))))

theorem PolyHighProbResult.naiveWiringFails {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface)
    (hNaive : IsPolyNaiveWiringMixture naiveWiring rivalDist rival) :
    ¬ PolyMeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hScope, hNaive s hs⟩)))))

theorem PolyHighProbResult.constituentsNonempty {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional) : Nonempty constituents.ConstituentId :=
  (res.constituentsDistinct hScope).nonempty

theorem PolyHighProbResult.impossible_of_subsingleton_constituents {Seed : Type}
    {piface : PolyInterface} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (hSub : Subsingleton constituents.ConstituentId) :
    ¬ PolyHighProbResult .compositional family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate := by
  intro res
  obtain ⟨c₁, c₂, hNe, _⟩ := res.constituentsDistinct rfl
  exact hNe (Subsingleton.elim c₁ c₂)

theorem PolyHighProbResult.refuses_unionRivalMixture {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hMix : IsPolyUnionRivalMixture scope family Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring spec.dist candidate) : False :=
  res.beatsUnionRivalMixture Seed spec.dist candidate hMix res.candidateMeets

theorem PolyHighProbResult.refuses_experienceFree {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (free : ∀ seed ∈ spec.dist.support, PolyExperienceFree (candidate.agent seed)) : False :=
  res.beatsExperienceFree Seed spec.dist candidate free res.candidateMeets

theorem PolyHighProbResult.refuses_reactive {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (react : ∀ seed ∈ spec.dist.support, PolyReactive (candidate.agent seed)) : False :=
  res.beatsReactive Seed spec.dist candidate react res.candidateMeets

theorem PolyHighProbResult.refuses_frozenWithWindow {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {w : ℕ} (hw : w ≤ freezeWindow)
    (frozen : ∀ seed ∈ spec.dist.support,
      PolyFreezesWithWindowOnClass family (candidate.agent seed) cutoff w) :
    False :=
  res.beatsStopsLearning Seed spec.dist candidate (fun s _ => res.candidateWithin s) w hw frozen
    res.candidateMeets

theorem PolyHighProbResult.refuses_frozenWithWindow_le {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t w : ℕ} (ht : t ≤ cutoff) (hw : w ≤ freezeWindow)
    (frozen : ∀ seed ∈ spec.dist.support,
      PolyFreezesWithWindowOnClass family (candidate.agent seed) t w) : False :=
  res.refuses_frozenWithWindow hw fun seed hs => (frozen seed hs).mono_time ht

theorem PolyHighProbResult.refuses_frozen {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (frozen : ∀ seed ∈ spec.dist.support, PolyFreezesOnClass family (candidate.agent seed) cutoff) :
    False :=
  res.refuses_frozenWithWindow (Nat.zero_le freezeWindow) fun seed hs =>
    (frozen seed hs).freezesWithWindow_zero

theorem PolyHighProbResult.refuses_frozen_le {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t : ℕ} (hle : t ≤ cutoff)
    (frozen : ∀ seed ∈ spec.dist.support, PolyFreezesOnClass family (candidate.agent seed) t) :
    False :=
  res.refuses_frozen fun seed hs => (frozen seed hs).mono hle

theorem PolyHighProbResult.refuses_rewardOnly {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPerc : requirePerceiving = true)
    (blind : ∀ seed ∈ spec.dist.support, PolyRunsAsRewardOnly family (candidate.agent seed)) :
    False :=
  res.beatsRewardOnly hPerc Seed spec.dist candidate blind res.candidateMeets

theorem PolyHighProbResult.refuses_constituent {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (hMix : IsPolyConstituentMixture constituents spec.dist candidate) : False :=
  res.constituentsFail hScope Seed spec.dist candidate hMix res.candidateMeets

theorem PolyHighProbResult.refuses_publicSolver {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hPub : IsPolyPublicSolverMixture publicSolvers spec.dist candidate) : False :=
  res.beatsPublicSolver Seed spec.dist candidate hPub res.candidateMeets

theorem PolyHighProbResult.refuses_naiveWiring {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (hNaive : IsPolyNaiveWiringMixture naiveWiring spec.dist candidate) : False :=
  res.naiveWiringFails hScope Seed spec.dist candidate hNaive res.candidateMeets

theorem PolyHighProbResult.refuses_disjointUnion {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (hDecomp : PolyHighProbDisjointUnionDecomposable spec constituents) : False :=
  res.nonDecomposable hScope hDecomp

theorem PolyHighProbResult.refuses_factorizedProductGoal {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    (split : PolyHighProbParallelChannelFactorization spec constituents) : False :=
  res.nonFactorized hScope Seed spec.dist ⟨split⟩

theorem PolyHighProbResult.refuses_factorizedProductGoal_anyDist {Seed : Type}
    {piface : PolyInterface} {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional)
    {RivalSeed : Type} (rivalDist : SeedDist RivalSeed)
    (split : PolyHighProbParallelChannelFactorization (spec.withDist rivalDist) constituents) :
    False :=
  res.nonFactorized hScope RivalSeed rivalDist ⟨split⟩

structure PolyPacHighProbResult {piface : PolyInterface}
    (scope : Frame2Scope) (family : PolyWorldClass piface) (horizon : ℕ)
    (Goal : (index : family.Index) →
      (ℕ → (family.world index).State × PolyAction piface) → Prop)
    (withinHorizon : ∀ (index : family.Index)
      (tr₁ tr₂ : ℕ → (family.world index).State × PolyAction piface),
      (∀ t, t ≤ horizon → tr₁ t = tr₂ t) → Goal index tr₁ → Goal index tr₂)
    (sameWorld : ∀ (first second : family.Index)
      (hw : family.world first = family.world second),
      hw ▸ family.start first = family.start second →
      ∀ trace : ℕ → (family.world first).State × PolyAction piface,
        Goal first trace → Goal second (hw ▸ trace))
    (maxFailBound : ℚ)
    (Seed : ℚ → Type)
    (dist : ∀ δ, 0 < δ → δ ≤ maxFailBound → SeedDist (Seed δ))
    (Within : PolyAgent piface → Prop)
    (cutoff freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PolyPublicSolverClass piface Within)
    (constituents : PolyUncomposedConstituents piface)
    (naiveWiring : PolySoundNaiveWiring piface Within constituents)
    (candidate : ∀ δ, SeededPolyAgent (Seed δ) piface) : Prop where
  maxFailBoundPos : 0 < maxFailBound
  maxFailBoundLtOne : maxFailBound < 1
  atDelta : ∀ (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ maxFailBound),
    PolyHighProbResult scope family
      ⟨dist δ hPos hLe, horizon, δ, hPos, lt_of_le_of_lt hLe maxFailBoundLtOne, Goal,
        withinHorizon, sameWorld⟩
      Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring (candidate δ)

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

theorem quarter_add_quarter : (1 : ℚ) / 4 + (1 : ℚ) / 4 = (1 : ℚ) / 2 := by
  have hFourEq : (4 : ℚ) = 2 * 2 := by
    rw [← Nat.cast_ofNat (n := 4) (R := ℚ), show (4 : ℕ) = 2 * 2 from rfl, Nat.cast_mul,
      Nat.cast_ofNat]
  rw [← add_div, one_add_one_eq_two, hFourEq, ← div_div, div_self (ne_of_gt two_pos_rat)]

theorem half_le_three_quarters : (1 : ℚ) / 2 ≤ (3 : ℚ) / 4 := by
  have hThreeEq : (3 : ℚ) = 2 + 1 := by
    rw [← Nat.cast_ofNat (n := 3) (R := ℚ), show (3 : ℕ) = 2 + 1 from rfl, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_one]
  have hTwoDivFour : (2 : ℚ) / 4 = (1 : ℚ) / 2 := by
    rw [← quarter_add_quarter, ← add_div, one_add_one_eq_two]
  rw [hThreeEq, add_div, hTwoDivFour]
  exact le_add_of_nonneg_right (le_of_lt quarter_bounds.1)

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

private theorem half_add_half_eq_one : (1 : ℚ) / 2 + (1 : ℚ) / 2 = 1 := by
  rw [← add_div, one_add_one_eq_two, div_self (ne_of_gt two_pos_rat)]

private theorem three_quarters_eq_sum :
    (1 : ℚ) / 4 + ((1 : ℚ) / 4 + (1 : ℚ) / 4) = (3 : ℚ) / 4 := by
  have h3 : (1 : ℚ) + (1 + 1) = 3 := by
    rw [← Nat.cast_ofNat (n := 3) (R := ℚ), show (3 : ℕ) = 1 + (1 + 1) from rfl,
      Nat.cast_add, Nat.cast_add, Nat.cast_one]
  rw [← add_div, ← add_div, h3]

theorem three_inv_four_eq :
    (4 : ℚ)⁻¹ + ((4 : ℚ)⁻¹ + (4 : ℚ)⁻¹) = (3 : ℚ) / 4 := by
  simpa only [one_div] using three_quarters_eq_sum

private theorem four_quarters_eq_one :
    (1 : ℚ) / 4 + ((1 : ℚ) / 4 + ((1 : ℚ) / 4 + (1 : ℚ) / 4)) = 1 := by
  rw [← add_assoc, quarter_add_quarter, half_add_half_eq_one]

private theorem three_halves_lt_two :
    (1 : ℚ) / 2 + (1 : ℚ) / 2 + (1 : ℚ) / 2 < (2 : ℚ) := by
  rw [half_add_half_eq_one]
  have h1 : (1 : ℚ) + (1 : ℚ) / 2 < (1 : ℚ) + 1 := add_lt_add_right half_bounds.2 1
  rwa [one_add_one_eq_two] at h1

theorem half_zero_plus_half_bool_le (b : Bool) :
    (1 : ℚ) / 2 * 0 + (1 : ℚ) / 2 * (if b then (0 : ℚ) else 1) ≤ (1 : ℚ) / 2 := by
  cases b <;> simp

theorem half_bool_plus_half_zero_le (b : Bool) :
    (1 : ℚ) / 2 * (if b then (0 : ℚ) else 1) + (1 : ℚ) / 2 * 0 ≤ (1 : ℚ) / 2 := by
  cases b <;> simp

theorem fin3_miss_sum_ge_two (a : ℕ) :
    (2 : ℚ) ≤
      (if decide (a = 0) then (0 : ℚ) else 1) +
      (if decide (a = 1) then (0 : ℚ) else 1) +
      (if decide (a = 2) then (0 : ℚ) else 1) := by
  match a with
  | 0 => simp [one_add_one_eq_two]
  | 1 => simp [one_add_one_eq_two]
  | 2 => simp [one_add_one_eq_two]
  | n + 3 =>
    have h0 : n + 3 ≠ 0 := by omega
    have h1 : n + 3 ≠ 1 := by omega
    have h2 : n + 3 ≠ 2 := by omega
    simp only [h0, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, one_add_one_eq_two]
    exact le_add_of_nonneg_right zero_le_one

theorem three_le_half_sum_impossible {a b c : ℚ}
    (hGe : (2 : ℚ) ≤ a + b + c)
    (ha : a ≤ (1 : ℚ) / 2) (hb : b ≤ (1 : ℚ) / 2) (hc : c ≤ (1 : ℚ) / 2) : False := by
  have hSum : a + b + c ≤ (1 : ℚ) / 2 + (1 : ℚ) / 2 + (1 : ℚ) / 2 :=
    add_le_add (add_le_add ha hb) hc
  exact not_lt_of_ge (le_trans hGe hSum) three_halves_lt_two

def uniformBoolPairDist : SeedDist (Bool × Bool) where
  support := {(false, false), (false, true), (true, false), (true, true)}
  weight _ := (1 : ℚ) / 4
  nonneg _ _ := le_of_lt quarter_bounds.1
  sum_one := by
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_self,
      not_false_eq_true]
    exact four_quarters_eq_one

theorem uniformBoolPairDist_expect (f : Bool × Bool → ℚ) :
    uniformBoolPairDist.expect f =
      (1 : ℚ) / 4 * f (false, false) +
        ((1 : ℚ) / 4 * f (false, true) +
          ((1 : ℚ) / 4 * f (true, false) + (1 : ℚ) / 4 * f (true, true))) := by
  unfold SeedDist.expect uniformBoolPairDist
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and, or_self,
    not_false_eq_true]

private theorem quarter_pair_sum_diag (x0 x1 y0 y1 : ℚ) :
    (1 : ℚ) / 4 * (x0 + y0) +
      ((1 : ℚ) / 4 * (x0 + y1) + ((1 : ℚ) / 4 * (x1 + y0) + (1 : ℚ) / 4 * (x1 + y1))) =
      (1 : ℚ) / 2 * (x0 + y1) + (1 : ℚ) / 2 * (x1 + y0) := by
  have hLHS :
      (1 : ℚ) / 4 * (x0 + y0) +
        ((1 : ℚ) / 4 * (x0 + y1) + ((1 : ℚ) / 4 * (x1 + y0) + (1 : ℚ) / 4 * (x1 + y1))) =
      ((1 : ℚ) / 4 + (1 : ℚ) / 4) * x0 + ((1 : ℚ) / 4 + (1 : ℚ) / 4) * y1 +
      (((1 : ℚ) / 4 + (1 : ℚ) / 4) * x1 + ((1 : ℚ) / 4 + (1 : ℚ) / 4) * y0) := by
    simp only [mul_add, add_mul]
    ac_rfl
  rw [hLHS, quarter_add_quarter, ← mul_add, ← mul_add]

private theorem quarter_pair_sum_anti (x0 x1 y0 y1 : ℚ) :
    (1 : ℚ) / 4 * (x0 + y0) +
      ((1 : ℚ) / 4 * (x0 + y1) + ((1 : ℚ) / 4 * (x1 + y0) + (1 : ℚ) / 4 * (x1 + y1))) =
      (1 : ℚ) / 2 * (x0 + y0) + (1 : ℚ) / 2 * (x1 + y1) := by
  have hLHS :
      (1 : ℚ) / 4 * (x0 + y0) +
        ((1 : ℚ) / 4 * (x0 + y1) + ((1 : ℚ) / 4 * (x1 + y0) + (1 : ℚ) / 4 * (x1 + y1))) =
      ((1 : ℚ) / 4 + (1 : ℚ) / 4) * x0 + ((1 : ℚ) / 4 + (1 : ℚ) / 4) * y0 +
      (((1 : ℚ) / 4 + (1 : ℚ) / 4) * x1 + ((1 : ℚ) / 4 + (1 : ℚ) / 4) * y1) := by
    simp only [mul_add, add_mul]
    ac_rfl
  rw [hLHS, quarter_add_quarter, ← mul_add, ← mul_add]

theorem additive_bound_on_max_ge_one (b0 b1 : Bool) (f0 f1 : Bool → ℚ)
    (hBound : ∀ s0 s1 : Bool,
      (if s0 = b0 ∧ s1 = b1 then (0 : ℚ) else 1) ≤ f0 s0 + f1 s1) :
    (1 : ℚ) ≤ uniformBoolPairDist.expect (fun p => f0 p.1 + f1 p.2) := by
  have hA := hBound b0 (!b1)
  have hB := hBound (!b0) b1
  have hA1 : (1 : ℚ) ≤ f0 b0 + f1 (!b1) := by
    cases b1 <;> simpa using hA
  have hB1 : (1 : ℚ) ≤ f0 (!b0) + f1 b1 := by
    cases b0 <;> simpa using hB
  have hHalfSum : (1 : ℚ) / 2 * 1 + (1 : ℚ) / 2 * 1 = 1 := by
    rw [mul_one, half_add_half_eq_one]
  rw [uniformBoolPairDist_expect]
  cases b0 <;> cases b1 <;> simp only [Bool.not_false, Bool.not_true] at hA1 hB1
  · rw [quarter_pair_sum_diag]
    calc (1 : ℚ) = (1 : ℚ) / 2 * 1 + (1 : ℚ) / 2 * 1 := hHalfSum.symm
      _ ≤ (1 : ℚ) / 2 * (f0 false + f1 true) + (1 : ℚ) / 2 * (f0 true + f1 false) :=
        add_le_add (mul_le_mul_of_nonneg_left hA1 (le_of_lt half_bounds.1))
          (mul_le_mul_of_nonneg_left hB1 (le_of_lt half_bounds.1))
  · rw [quarter_pair_sum_anti]
    calc (1 : ℚ) = (1 : ℚ) / 2 * 1 + (1 : ℚ) / 2 * 1 := hHalfSum.symm
      _ ≤ (1 : ℚ) / 2 * (f0 false + f1 false) + (1 : ℚ) / 2 * (f0 true + f1 true) :=
        add_le_add (mul_le_mul_of_nonneg_left hA1 (le_of_lt half_bounds.1))
          (mul_le_mul_of_nonneg_left hB1 (le_of_lt half_bounds.1))
  · rw [quarter_pair_sum_anti]
    calc (1 : ℚ) = (1 : ℚ) / 2 * 1 + (1 : ℚ) / 2 * 1 := hHalfSum.symm
      _ ≤ (1 : ℚ) / 2 * (f0 false + f1 false) + (1 : ℚ) / 2 * (f0 true + f1 true) :=
        add_le_add (mul_le_mul_of_nonneg_left hB1 (le_of_lt half_bounds.1))
          (mul_le_mul_of_nonneg_left hA1 (le_of_lt half_bounds.1))
  · rw [quarter_pair_sum_diag]
    calc (1 : ℚ) = (1 : ℚ) / 2 * 1 + (1 : ℚ) / 2 * 1 := hHalfSum.symm
      _ ≤ (1 : ℚ) / 2 * (f0 false + f1 true) + (1 : ℚ) / 2 * (f0 true + f1 false) :=
        add_le_add (mul_le_mul_of_nonneg_left hB1 (le_of_lt half_bounds.1))
          (mul_le_mul_of_nonneg_left hA1 (le_of_lt half_bounds.1))

private theorem uniformBoolPairDist_failProb_pair (p1 p2 : Bool × Bool) (hNe : p1 ≠ p2) :
    uniformBoolPairDist.failProb (fun p => p = p1 ∨ p = p2) = (1 : ℚ) / 2 := by
  unfold SeedDist.failProb
  let := Classical.propDecidable
  have hFilt : uniformBoolPairDist.support.filter (fun p => p = p1 ∨ p = p2) = {p1, p2} := by
    ext x
    simp only [uniformBoolPairDist, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hx⟩
      exact hx
    · intro hx
      refine ⟨?_, hx⟩
      rcases x with ⟨x0, x1⟩
      cases x0 <;> cases x1 <;> simp
  rw [hFilt, Finset.sum_pair hNe]
  exact quarter_add_quarter

theorem conjunctive_failProb_on_disj_ge_half (b0 b1 : Bool) (G0 G1 : Bool → Prop)
    (hImp : ∀ s0 s1 : Bool, G0 s0 ∧ G1 s1 → (s0 = b0 ∨ s1 = b1)) :
    (1 : ℚ) / 2 ≤ uniformBoolPairDist.failProb (fun p => ¬ (G0 p.1 ∧ G1 p.2)) := by
  have hNotBoth : ¬ (G0 (!b0) ∧ G1 (!b1)) := by
    intro hG
    have hOr := hImp (!b0) (!b1) hG
    cases b0 <;> cases b1 <;> simp at hOr
  by_cases h0 : G0 (!b0)
  · have h1 : ¬ G1 (!b1) := fun hg1 => hNotBoth ⟨h0, hg1⟩
    have hNe : (b0, !b1) ≠ (!b0, !b1) := by
      intro hEq
      have hFst := congrArg Prod.fst hEq
      cases b0 <;> simp at hFst
    rw [← uniformBoolPairDist_failProb_pair (b0, !b1) (!b0, !b1) hNe]
    refine uniformBoolPairDist.failProb_mono fun p _ hp => ?_
    rcases hp with rfl | rfl <;> exact fun h => h1 h.2
  · have hNe : (!b0, b1) ≠ (!b0, !b1) := by
      intro hEq
      have hSnd := congrArg Prod.snd hEq
      cases b1 <;> simp at hSnd
    rw [← uniformBoolPairDist_failProb_pair (!b0, b1) (!b0, !b1) hNe]
    refine uniformBoolPairDist.failProb_mono fun p _ hp => ?_
    rcases hp with rfl | rfl <;> exact fun h => h0 h.1

theorem rawBits_div2 (b0 b1 : Bool) :
    decide (((if b0 then 2 else 0) + (if b1 then 1 else 0)) / 2 = 1) = b0 := by
  cases b0 <;> cases b1 <;> decide

theorem rawBits_mod2 (b0 b1 : Bool) :
    decide (((if b0 then 2 else 0) + (if b1 then 1 else 0)) % 2 = 1) = b1 := by
  cases b0 <;> cases b1 <;> decide

def jointChanStateProj (j : Fin 2) (_ : Bool × Bool) (s : Bool × Bool × Bool) : Bool :=
  if j.val = 0 then s.2.1 else s.2.2

def skewedBoolDist (δ : ℚ) (hPos : 0 < δ) (hLt : δ < 1) : SeedDist Bool where
  support := {false, true}
  weight b := if b then δ else 1 - δ
  nonneg s _ := by
    cases s
    · exact sub_nonneg.mpr (le_of_lt hLt)
    · exact le_of_lt hPos
  sum_one := by
    have hNe : (false : Bool) ≠ true := by decide
    rw [Finset.sum_pair hNe]
    exact sub_add_cancel 1 δ

theorem skewedBoolDist_expect (δ : ℚ) (hPos : 0 < δ) (hLt : δ < 1) (f : Bool → ℚ) :
    (skewedBoolDist δ hPos hLt).expect f = (1 - δ) * f false + δ * f true := by
  have hNe : (false : Bool) ≠ true := by decide
  unfold SeedDist.expect skewedBoolDist
  exact Finset.sum_pair hNe

theorem skewedBoolDist_failProb_trueOnly (δ : ℚ) (hPos : 0 < δ) (hLt : δ < 1)
    (Bad : Bool → Prop) (hGood : ¬ Bad false) (hBad : Bad true) :
    (skewedBoolDist δ hPos hLt).failProb Bad = δ := by
  unfold SeedDist.failProb
  let := Classical.propDecidable
  have hFilt : (skewedBoolDist δ hPos hLt).support.filter Bad = {true} := by
    ext x
    simp only [skewedBoolDist, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    cases x <;> simp [hGood, hBad]
  rw [hFilt, Finset.sum_singleton]
  rfl

theorem skewedBoolDist_failProb_none (δ : ℚ) (hPos : 0 < δ) (hLt : δ < 1)
    (Bad : Bool → Prop) (hGoodF : ¬ Bad false) (hGoodT : ¬ Bad true) :
    (skewedBoolDist δ hPos hLt).failProb Bad = 0 := by
  unfold SeedDist.failProb
  let := Classical.propDecidable
  have hFilt : (skewedBoolDist δ hPos hLt).support.filter Bad = ∅ := by
    ext x
    simp only [skewedBoolDist, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false]
    cases x <;> simp [hGoodF, hGoodT]
  rw [hFilt, Finset.sum_empty]

end AcornVerif.Frame2
