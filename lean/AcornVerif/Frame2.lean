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
      constituentsDistinct := fun h => Frame2Scope.noConfusion h
      naiveWiringCovers := fun h => Frame2Scope.noConfusion h
      constituentsFail := fun h => Frame2Scope.noConfusion h
      naiveWiringFails := fun h => Frame2Scope.noConfusion h
      nonDecomposable := fun h => Frame2Scope.noConfusion h
      nonFactorized := fun h => Frame2Scope.noConfusion h }⟩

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

private theorem compConstituents_action0_ne {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface) :
    Kernel.actionAt (twoPhaseSwitchWorld quiet hit true) ((compConstituents two).agent false)
        (0, false) 0 ≠
      Kernel.actionAt (twoPhaseSwitchWorld quiet hit true) ((compConstituents two).agent true)
        (0, false) 0 := by
  intro hEq
  have hVal := congrArg Fin.val hEq
  simp [compConstituents, Kernel.actionAt, Kernel.memoryAt, Kernel.perceptAt,
    Kernel.stateAt, Kernel.loop, constActionAgent, oneShotFlipAgent, bitAct] at hVal

private theorem compConstituents_traces_ne {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface) :
    traceOf (twoPhaseSwitchWorld quiet hit true) ((compConstituents two).agent false) (0, false) ≠
      traceOf (twoPhaseSwitchWorld quiet hit true) ((compConstituents two).agent true)
        (0, false) := fun hEq =>
  compConstituents_action0_ne two quiet hit (congrArg (fun tr => (tr 0).2) hEq)

private theorem compConstituents_distinct {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface) (horizon : ℕ) :
    HasDistinctConstituents (twoPhaseSwitchClass quiet hit) horizon (compConstituents two) :=
  ⟨false, true, Bool.noConfusion, true, 0, Nat.zero_le horizon,
    Or.inr (compConstituents_action0_ne two quiet hit)⟩

private def compNaiveWiring {iface : Interface} (two : 2 ≤ iface.actions.word.toNat) :
    SoundNaiveWiring iface (fun a => MemoryWithin a 2) (compConstituents two) where
  Params := Unit
  Admissible _ := True
  nonempty := ⟨(), trivial⟩
  members _ := [false, true]
  wire _ f :=
    pairToggleWiring (f false (List.Mem.head _)) (f true (List.Mem.tail _ (List.Mem.head _)))
  within _ _ := by
    refine ⟨⟨fun (m : Bool × Unit × Bool) =>
      ⟨(if m.1 then 2 else 0) + (if m.2.2 then 1 else 0), by
        cases m.1 <;> cases m.2.2 <;> decide⟩, ?_⟩⟩
    rintro ⟨b1, ⟨⟩, c1⟩ ⟨b2, ⟨⟩, c2⟩ hEq
    have hVal := congrArg Fin.val hEq
    cases b1 <;> cases c1 <;> cases b2 <;> cases c2 <;> first | rfl | simp at hVal

private theorem compNaiveWiring_covers {iface : Interface} (two : 2 ≤ iface.actions.word.toNat) :
    NaiveWiringCoversDistinct (compNaiveWiring two) :=
  ⟨(), trivial, false, List.Mem.head _, true, List.Mem.tail _ (List.Mem.head _), Bool.noConfusion⟩

private theorem compNaiveWiring_experienceFree {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (p : (compNaiveWiring two).Params) :
    IsExperienceFree ((compNaiveWiring two).wired p) :=
  pairToggleWiring_experienceFree (compConstituents_experienceFree two false)
    (compConstituents_experienceFree two true)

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
      DeterministicFails (twoPhaseHitTask quiet hit) (naiveWiring.wired p)) :
    DeterministicFails (twoPhaseHitTask quiet hit) rival := by
  rcases hRiv with hFree | hReact | ⟨hFalse, _⟩ | ⟨_, w, hw, hFroz⟩ |
      ⟨p, hAdm, rfl⟩ | ⟨hScope, c, rfl⟩ | ⟨hScope, p, hAdm, rfl⟩
  · exact twoPhaseHitTask_freezes_fails quiet hit rival
      (hFree.freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
  · exact twoPhaseHitTask_reactive_fails quiet hit rival hReact
  · exact Bool.noConfusion hFalse
  · exact twoPhaseHitTask_freezesWindow0_fails quiet hit rival (Nat.eq_zero_of_le_zero hw ▸ hFroz)
  · exact hPub p hAdm
  · exact hConst hScope c
  · exact hNaive hScope p hAdm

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
  let constituents : UncomposedConstituents iface := compConstituents two
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents :=
    compNaiveWiring two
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
      constituentsDistinct := fun _ => compConstituents_distinct two quiet hit 6
      naiveWiringCovers := fun _ => compNaiveWiring_covers two
      constituentsFail := fun _ c => ⟨true, compConstituents_fail_true two quiet hit c⟩
      naiveWiringFails := fun _ p _ =>
        twoPhaseHitTask_freezes_fails quiet hit (naiveWiring.wired p)
          ((compNaiveWiring_experienceFree two p).freezesOnClass (twoPhaseSwitchClass quiet hit) 2)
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
  withinHorizon := fun _ h hMin tr₁ tr₂ hEq => by
    have h5 : 5 ≤ h := by omega
    rw [hEq 5 h5]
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
  have hOneLe : (1 : ℚ) ≤ failBound + failBound := by
    calc (1 : ℚ) = rivalDist.failProb (fun _ => True) := rivalDist.failProb_univ.symm
      _ ≤ rivalDist.failProb (fun s =>
            ¬ (twoPhaseHitTask quiet hit).Goal false
                (traceOf (twoPhaseSwitchWorld quiet hit false) (rival.agent s) (0, false)) ∨
            ¬ (twoPhaseHitTask quiet hit).Goal true
                (traceOf (twoPhaseSwitchWorld quiet hit true) (rival.agent s) (0, false))) := by
          refine rivalDist.failProb_mono fun s hs _ => ?_
          obtain ⟨idx, hIdxFail⟩ := hFail s hs
          cases idx
          · exact Or.inl hIdxFail
          · exact Or.inr hIdxFail
      _ ≤ rivalDist.failProb (fun s =>
            ¬ (twoPhaseHitTask quiet hit).Goal false
                (traceOf (twoPhaseSwitchWorld quiet hit false) (rival.agent s) (0, false))) +
          rivalDist.failProb (fun s =>
            ¬ (twoPhaseHitTask quiet hit).Goal true
                (traceOf (twoPhaseSwitchWorld quiet hit true) (rival.agent s) (0, false))) :=
          rivalDist.failProb_union_le _ _
      _ ≤ failBound + failBound := add_le_add hF hT
  have hSumLt : failBound + failBound < 1 := by
    have h1 : failBound + failBound < (1 : ℚ) / 2 + (1 : ℚ) / 2 := add_lt_add hHalf hHalf
    rw [← add_div, one_add_one_eq_two, div_self (ne_of_gt two_pos_rat)] at h1
    exact h1
  exact not_lt_of_ge hOneLe hSumLt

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
  have hSumGe : ∀ s ∈ rivalDist.support,
      (1 : ℚ) ≤
        (twoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret false 6
          (traceOf (twoPhaseSwitchWorld quiet hit false) (rival.agent s) (0, false)) +
        (twoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret true 6
          (traceOf (twoPhaseSwitchWorld quiet hit true) (rival.agent s) (0, false)) := by
    intro s hs
    obtain ⟨idx, hIdxFail⟩ := hFail s hs
    cases idx
    · have hFalse : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false) (rival.agent s)
          (0, false) 5).2 = false := by
        cases hV : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit false) (rival.agent s)
          (0, false) 5).2
        · rfl
        · exact False.elim (hIdxFail hV)
      have hNonneg := (twoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regretNonneg true 6
        (traceOf (twoPhaseSwitchWorld quiet hit true) (rival.agent s) (0, false))
      simpa [twoPhaseRegretSpec, traceOf, hFalse] using
        le_add_of_nonneg_right (a := (1 : ℚ)) hNonneg
    · have hFalse : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true) (rival.agent s)
          (0, false) 5).2 = false := by
        cases hV : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true) (rival.agent s)
          (0, false) 5).2
        · rfl
        · exact False.elim (hIdxFail hV)
      have hNonneg := (twoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regretNonneg false 6
        (traceOf (twoPhaseSwitchWorld quiet hit false) (rival.agent s) (0, false))
      simpa [twoPhaseRegretSpec, traceOf, hFalse] using
        le_add_of_nonneg_left (a := (1 : ℚ)) hNonneg
  have hOneLe : (1 : ℚ) ≤ 0 := by
    calc (1 : ℚ) = rivalDist.expect (fun _ => 1) := (rivalDist.expect_const 1).symm
      _ ≤ rivalDist.expect (fun s =>
            (twoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret false 6
              (traceOf (twoPhaseSwitchWorld quiet hit false) (rival.agent s) (0, false)) +
            (twoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret true 6
              (traceOf (twoPhaseSwitchWorld quiet hit true) (rival.agent s) (0, false))) :=
          rivalDist.expect_mono hSumGe
      _ = rivalDist.expect (fun s =>
            (twoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret false 6
              (traceOf (twoPhaseSwitchWorld quiet hit false) (rival.agent s) (0, false))) +
          rivalDist.expect (fun s =>
            (twoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret true 6
              (traceOf (twoPhaseSwitchWorld quiet hit true) (rival.agent s) (0, false))) :=
          rivalDist.expect_add _ _
      _ ≤ 0 + 0 := add_le_add hF hT
      _ = 0 := add_zero 0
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
    { beforeHorizon := hRes.beforeHorizon
      candidateMeets := deterministic_implies_highProb (twoPhaseHitTask quiet hit)
        unitSeedDist ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2 candidate hRes.candidateMeets
      candidateWithin := hRes.candidateWithin
      beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
        twoPhase_highProb_not_meets_of_detFail quiet hit rivalDist ((1 : ℚ) / 4)
          quarter_bounds.1 quarter_bounds.2.1 rival fun seed hs =>
            twoPhase_activeRival_detFail quiet hit (hMix seed hs) hRes.beatsPublicSolver
              (fun h => Frame2Scope.noConfusion h) (fun h => Frame2Scope.noConfusion h)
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
  let publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => solver0
      within := fun _ _ => hSolverMem }
  let constituents : UncomposedConstituents iface := compConstituents two
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents :=
    compNaiveWiring two
  let candidate : SeededAgent Unit iface :=
    { agent := fun _ => twoBitSwitchLearner two isHit }
  let spec : HighProbSpec Unit iface (twoPhaseSwitchClass quiet hit) :=
    HighProbSpec.ofTask (twoPhaseHitTask quiet hit) unitSeedDist ((1 : ℚ) / 4)
      quarter_bounds.1 quarter_bounds.2.2
  have hDetMeets : DeterministicMeets (twoPhaseHitTask quiet hit) candidate := fun _ secret => by
    cases secret <;>
      simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
        twoPhaseSwitchClass, twoPhaseSwitchWorld, candidate, twoBitSwitchLearner,
        bitAct, quietFalse, hitTrue]
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate, false, true,
    { beforeHorizon := by change 2 < 6; decide
      candidateMeets := deterministic_implies_highProb (twoPhaseHitTask quiet hit)
        unitSeedDist ((1 : ℚ) / 4) quarter_bounds.1 quarter_bounds.2.2 candidate hDetMeets
      candidateWithin := fun _ => twoBitSwitchLearner_memory two isHit
      beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
        twoPhase_highProb_not_meets_of_detFail quiet hit rivalDist ((1 : ℚ) / 4)
          quarter_bounds.1 quarter_bounds.2.1 rival fun seed hs =>
            twoPhase_activeRival_detFail quiet hit (hMix seed hs)
              (fun _ _ => ⟨true, compConstituents_fail_true two quiet hit false⟩)
              (fun _ c => ⟨true, compConstituents_fail_true two quiet hit c⟩)
              (fun _ p _ => twoPhaseHitTask_freezes_fails quiet hit (naiveWiring.wired p)
                ((compNaiveWiring_experienceFree two p).freezesOnClass
                  (twoPhaseSwitchClass quiet hit) 2))
      constituentsDistinct := fun _ => compConstituents_distinct two quiet hit 6
      naiveWiringCovers := fun _ => compNaiveWiring_covers two
      nonDecomposable := fun _ hDecomp => by
        obtain ⟨_, rivalDist, cover, hMix, hFailProb⟩ := hDecomp true
        have hOneLe : (1 : ℚ) ≤ (1 : ℚ) / 4 := by
          calc (1 : ℚ) = rivalDist.failProb (fun _ => True) := rivalDist.failProb_univ.symm
            _ ≤ rivalDist.failProb (fun s =>
                  ¬ spec.Goal true
                    (traceOf (twoPhaseSwitchWorld quiet hit true) (cover.agent s) (0, false))) := by
                refine rivalDist.failProb_mono fun s hs _ => ?_
                obtain ⟨c, hEq⟩ := hMix s hs
                rw [hEq]
                exact compConstituents_fail_true two quiet hit c
            _ ≤ (1 : ℚ) / 4 := hFailProb
        exact not_lt_of_ge hOneLe quarter_bounds.2.2
      nonFactorized := fun _ _ rivalDist ⟨split⟩ => by
        have hFree := split.parallelProduct_experienceFree (compConstituents_experienceFree two)
        exact twoPhase_highProb_not_meets_of_detFail quiet hit rivalDist ((1 : ℚ) / 4)
          quarter_bounds.1 quarter_bounds.2.1 split.parallelProduct
          (fun seed hs => twoPhaseHitTask_freezes_fails quiet hit (split.parallelProduct.agent seed)
            ((hFree seed hs).freezesOnClass (twoPhaseSwitchClass quiet hit) 2))
          split.parallelProduct_meets },
    compConstituents_traces_ne two quiet hit⟩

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
    { beforeHorizon := hRes.beforeHorizon
      horizonActive := le_rfl
      candidateMeets := fun secret _ _ => by
        have hMet : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret)
            (candidate.agent ()) (0, false) 5).2 = true := hRes.candidateMeets () secret
        simp [spec, twoPhaseRegretSpec, unitSeedDist_expect, traceOf, hMet]
      candidateWithin := hRes.candidateWithin
      beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
        twoPhase_expectedRegret_not_meets_zero_of_detFail quiet hit rivalDist rival fun seed hs =>
          twoPhase_activeRival_detFail quiet hit (hMix seed hs) hRes.beatsPublicSolver
            (fun h => Frame2Scope.noConfusion h) (fun h => Frame2Scope.noConfusion h)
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
  let publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => solver0
      within := fun _ _ => hSolverMem }
  let constituents : UncomposedConstituents iface := compConstituents two
  let naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents :=
    compNaiveWiring two
  let candidate : SeededAgent Unit iface :=
    { agent := fun _ => twoBitSwitchLearner two isHit }
  let spec : ExpectedRegretSpec Unit iface (twoPhaseSwitchClass quiet hit) :=
    twoPhaseRegretSpec quiet hit unitSeedDist (fun _ => 0)
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate, false, true,
    { beforeHorizon := by decide
      horizonActive := le_rfl
      candidateMeets := fun secret _ _ => by
        have hMet : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret)
            (candidate.agent ()) (0, false) 5).2 = true := by
          cases secret <;>
            simp [Kernel.stateAt, Kernel.loop, Kernel.interact, twoPhaseSwitchWorld,
              candidate, twoBitSwitchLearner, bitAct, quietFalse, hitTrue]
        simp [spec, twoPhaseRegretSpec, unitSeedDist_expect, traceOf, hMet]
      candidateWithin := fun _ => twoBitSwitchLearner_memory two isHit
      beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
        twoPhase_expectedRegret_not_meets_zero_of_detFail quiet hit rivalDist rival fun seed hs =>
          twoPhase_activeRival_detFail quiet hit (hMix seed hs)
            (fun _ _ => ⟨true, compConstituents_fail_true two quiet hit false⟩)
            (fun _ c => ⟨true, compConstituents_fail_true two quiet hit c⟩)
            (fun _ p _ => twoPhaseHitTask_freezes_fails quiet hit (naiveWiring.wired p)
              ((compNaiveWiring_experienceFree two p).freezesOnClass
                (twoPhaseSwitchClass quiet hit) 2))
      constituentsDistinct := fun _ => compConstituents_distinct two quiet hit 6
      naiveWiringCovers := fun _ => compNaiveWiring_covers two
      nonDecomposable := fun _ hDecomp => by
        obtain ⟨_, rivalDist, cover, hMix, hLe⟩ := hDecomp true
        have hBound := hLe 6 le_rfl
        have hOneLe : (1 : ℚ) ≤ 0 := by
          calc (1 : ℚ) = rivalDist.expect (fun _ => 1) := (rivalDist.expect_const 1).symm
            _ ≤ rivalDist.expect (fun s => (spec.upTo 6).regret true 6
                  (traceOf (twoPhaseSwitchWorld quiet hit true) (cover.agent s) (0, false))) := by
                refine rivalDist.expect_mono fun s hs => ?_
                obtain ⟨c, hEq⟩ := hMix s hs
                have hFail := compConstituents_fail_true two quiet hit c
                have hFalse : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true)
                    (cover.agent s) (0, false) 5).2 = false := by
                  rw [hEq]
                  cases hVal : (Kernel.stateAt (twoPhaseSwitchWorld quiet hit true)
                      ((compConstituents two).agent c) (0, false) 5).2
                  · rfl
                  · exact False.elim (hFail hVal)
                simp [spec, twoPhaseRegretSpec, ExpectedRegretSpec.upTo, traceOf, hFalse]
            _ ≤ 0 := by simpa [spec, twoPhaseRegretSpec, ExpectedRegretSpec.upTo] using hBound
        exact not_lt_of_ge hOneLe zero_lt_one
      nonFactorized := fun _ _ rivalDist ⟨split⟩ => by
        have hFree := split.parallelProduct_experienceFree (compConstituents_experienceFree two)
        exact twoPhase_expectedRegret_not_meets_zero_of_detFail quiet hit rivalDist
          split.parallelProduct
          (fun seed hs => twoPhaseHitTask_freezes_fails quiet hit (split.parallelProduct.agent seed)
            ((hFree seed hs).freezesOnClass (twoPhaseSwitchClass quiet hit) 2))
          split.parallelProduct_meets },
    compConstituents_traces_ne two quiet hit⟩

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
  have hState5 : ∀ secret b : Bool,
      (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) (constActionAgent two b)
        (0, false) 5).2 = (b == secret) := by
    intro secret b
    cases secret <;> cases b <;>
      simp [Kernel.stateAt, Kernel.loop, Kernel.interact, twoPhaseSwitchWorld,
        constActionAgent, bitAct]
  have hExp : ∀ secret h,
      uniformBoolDist.expect (fun b => spec.regret secret h
        (traceOf (twoPhaseSwitchWorld quiet hit secret) (fairCoin.agent b) (0, false))) =
        (1 : ℚ) / 2 := by
    intro secret h
    rw [uniformBoolDist_expect]
    cases secret
    · simp [spec, twoPhaseRegretSpec, traceOf, fairCoin, hState5 false false, hState5 false true]
    · simp [spec, twoPhaseRegretSpec, traceOf, fairCoin, hState5 true false, hState5 true true]
  refine ⟨hFree, hExp, ?_⟩
  rw [meetsExpectedRegret_upTo_iff]
  intro secret h _ _
  change uniformBoolDist.expect (fun b => spec.regret secret h
    (traceOf (twoPhaseSwitchWorld quiet hit secret) (fairCoin.agent b) (0, false))) ≤ (3 : ℚ) / 4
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
  have hState5 : ∀ secret b : Bool,
      (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret) (constActionAgent two b)
        (0, false) 5).2 = (b == secret) := by
    intro secret b
    cases secret <;> cases b <;>
      simp [Kernel.stateAt, Kernel.loop, Kernel.interact, twoPhaseSwitchWorld,
        constActionAgent, bitAct]
  refine res.beatsExperienceFree Bool uniformBoolDist fairCoin (fun b _ => hFree b) ?_
  intro secret
  let Bad : Bool → Prop := fun s =>
    ¬ (twoPhaseHitTask quiet hit).Goal secret
      (traceOf (twoPhaseSwitchWorld quiet hit secret) (fairCoin.agent s) (0, false))
  have hBad : Bad (!secret) := by
    intro hGoal
    have hS := hState5 secret (!secret)
    change (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret)
      (constActionAgent two (!secret)) (0, false) 5).2 = true at hGoal
    rw [hS] at hGoal
    cases secret <;> exact Bool.noConfusion hGoal
  have hGood : ¬ Bad (!(!secret)) := by
    intro hNot
    apply hNot
    have hS := hState5 secret secret
    change (Kernel.stateAt (twoPhaseSwitchWorld quiet hit secret)
      (constActionAgent two (!(!secret))) (0, false) 5).2 = true
    cases secret <;> simpa using hS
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
      splitHorizon := 1
      includeTerminalAct := false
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
      actProj_combine := fun _ _ _ _ _ j acts _ => by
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
      nonInterfering := fun j _ _ _ _ _ _ _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ => True
      memEquiv_init := fun _ _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ => trivial⟩
        | ⟨1, _⟩ => fun _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∧ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ _ _ h => h
      constituentsSolve := fun _ => by
        constructor
        · simp [piface, task, world0, percept0, constituents, mkConstAgent, polyTraceOf,
            PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact, ActionMask.all]
        · simp [piface, task, world0, percept0, constituents, mkConstAgent, polyTraceOf,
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

private def polyConstBitAgentF2 {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (b : Bool) : PolyAgent piface where
  Memory := Unit
  initial := ()
  act _ percept :=
    let chosen : PolyAction piface := polyBitAct two b
    (if percept.available.allowed[chosen] = true then chosen else percept.available.firstLegal, ())
  legal _ percept := by
    dsimp only [PolyAction.Legal]
    split
    · rename_i h
      exact h
    · exact percept.available.firstLegal_allowed

def polyTwoPhaseRegretSpec {Seed : Type} {piface : PolyInterface}
    (quiet hit : PolyPercept piface) (dist : SeedDist Seed) (bound : ℕ → ℚ) :
    PolyExpectedRegretSpec Seed piface (polyTwoPhaseClass quiet hit) where
  dist := dist
  regret := fun _ _ tr => if (tr 5).1.2 then 0 else 1
  regretNonneg := fun _ _ tr => by
    cases (tr 5).1.2
    · exact zero_le_one
    · exact le_rfl
  minHorizon := 6
  withinHorizon := fun _ h hMin tr₁ tr₂ hEq => by
    have h5 : 5 ≤ h := by omega
    rw [hEq 5 h5]
  bound := bound
  sameWorld := fun first second hw _ _ _ => by
    have hEq := polyTwoPhase_index_eq_f2 quiet hit hw
    subst hEq
    rfl

private theorem polyTwoPhase_activeRival_detFail {piface : PolyInterface}
    (quiet hit : PolyPercept piface) {scope : Frame2Scope} {Within : PolyAgent piface → Prop}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {rival : PolyAgent piface}
    (hRiv : IsPolyActiveRival scope (polyTwoPhaseClass quiet hit) Within 2 0 false
      publicSolvers constituents naiveWiring rival)
    (hPub : ∀ p, publicSolvers.Admissible p →
      PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) (publicSolvers.solver p))
    (hConst : scope = .compositional → ∀ c : constituents.ConstituentId,
      PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) (constituents.agent c))
    (hNaive : scope = .compositional → ∀ p, naiveWiring.Admissible p →
      PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) (naiveWiring.wired p)) :
    PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) rival := by
  rcases hRiv with hFree | hReact | ⟨hFalse, _⟩ | ⟨_, w, hw, hFroz⟩ |
      ⟨p, hAdm, rfl⟩ | ⟨hScope, c, rfl⟩ | ⟨hScope, p, hAdm, rfl⟩
  · exact polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit rival
      (hFree.freezesWithWindowOnClass (polyTwoPhaseClass quiet hit) 2 0)
  · exact polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit rival
      (hReact.freezesWithWindowOnClass (polyTwoPhaseClass quiet hit) 2 0)
  · exact Bool.noConfusion hFalse
  · exact polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit rival
      (Nat.eq_zero_of_le_zero hw ▸ hFroz)
  · exact hPub p hAdm
  · exact hConst hScope c
  · exact hNaive hScope p hAdm

private theorem polyTwoPhase_highProb_not_meets_of_detFail {piface : PolyInterface}
    (quiet hit : PolyPercept piface) {RivalSeed : Type} (rivalDist : SeedDist RivalSeed)
    (failBound : ℚ) (hPos : 0 < failBound) (hHalf : failBound < (1 : ℚ) / 2)
    (rival : SeededPolyAgent RivalSeed piface)
    (hFail : ∀ seed ∈ rivalDist.support,
      PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) (rival.agent seed)) :
    ¬ PolyMeetsHighProb
      (PolyHighProbSpec.ofPolyTask (polyTwoPhaseTaskF2 quiet hit) rivalDist failBound hPos
        (lt_trans hHalf half_bounds.2))
      rival := by
  intro hMeets
  have hF := hMeets false
  have hT := hMeets true
  have hOneLe : (1 : ℚ) ≤ failBound + failBound := by
    calc (1 : ℚ) = rivalDist.failProb (fun _ => True) := rivalDist.failProb_univ.symm
      _ ≤ rivalDist.failProb (fun s =>
            ¬ (polyTwoPhaseTaskF2 quiet hit).Goal false
                (polyTraceOf (polyTwoPhaseWorld quiet hit false) (rival.agent s) (0, false)) ∨
            ¬ (polyTwoPhaseTaskF2 quiet hit).Goal true
                (polyTraceOf (polyTwoPhaseWorld quiet hit true) (rival.agent s) (0, false))) := by
          refine rivalDist.failProb_mono fun s hs _ => ?_
          obtain ⟨idx, hIdxFail⟩ := hFail s hs
          cases idx
          · exact Or.inl hIdxFail
          · exact Or.inr hIdxFail
      _ ≤ rivalDist.failProb (fun s =>
            ¬ (polyTwoPhaseTaskF2 quiet hit).Goal false
                (polyTraceOf (polyTwoPhaseWorld quiet hit false) (rival.agent s) (0, false))) +
          rivalDist.failProb (fun s =>
            ¬ (polyTwoPhaseTaskF2 quiet hit).Goal true
                (polyTraceOf (polyTwoPhaseWorld quiet hit true) (rival.agent s) (0, false))) :=
          rivalDist.failProb_union_le _ _
      _ ≤ failBound + failBound := add_le_add hF hT
  have hSumLt : failBound + failBound < 1 := by
    have h1 : failBound + failBound < (1 : ℚ) / 2 + (1 : ℚ) / 2 := add_lt_add hHalf hHalf
    rw [← add_div, one_add_one_eq_two, div_self (ne_of_gt two_pos_rat)] at h1
    exact h1
  exact not_lt_of_ge hOneLe hSumLt

private theorem polyTwoPhase_expectedRegret_not_meets_zero_of_detFail {piface : PolyInterface}
    (quiet hit : PolyPercept piface) {RivalSeed : Type} (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface)
    (hFail : ∀ seed ∈ rivalDist.support,
      PolyDeterministicFails (polyTwoPhaseTaskF2 quiet hit) (rival.agent seed)) :
    ¬ PolyMeetsExpectedRegret
      (((polyTwoPhaseRegretSpec quiet hit unitSeedDist (fun _ => 0)).withDist rivalDist).upTo 6)
      rival := by
  intro hMeets
  rw [polyMeetsExpectedRegret_upTo_iff] at hMeets
  have hF := hMeets false 6 le_rfl le_rfl
  have hT := hMeets true 6 le_rfl le_rfl
  have hSumGe : ∀ s ∈ rivalDist.support,
      (1 : ℚ) ≤
        (polyTwoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret false 6
          (polyTraceOf (polyTwoPhaseWorld quiet hit false) (rival.agent s) (0, false)) +
        (polyTwoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret true 6
          (polyTraceOf (polyTwoPhaseWorld quiet hit true) (rival.agent s) (0, false)) := by
    intro s hs
    obtain ⟨idx, hIdxFail⟩ := hFail s hs
    cases idx
    · have hFalse : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) (rival.agent s)
          (0, false) 5).2 = false := by
        cases hV : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) (rival.agent s)
          (0, false) 5).2
        · rfl
        · exact False.elim (hIdxFail hV)
      have hNonneg :=
        (polyTwoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regretNonneg true 6
          (polyTraceOf (polyTwoPhaseWorld quiet hit true) (rival.agent s) (0, false))
      simpa [polyTwoPhaseRegretSpec, polyTraceOf, hFalse] using
        le_add_of_nonneg_right (a := (1 : ℚ)) hNonneg
    · have hFalse : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) (rival.agent s)
          (0, false) 5).2 = false := by
        cases hV : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) (rival.agent s)
          (0, false) 5).2
        · rfl
        · exact False.elim (hIdxFail hV)
      have hNonneg :=
        (polyTwoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regretNonneg false 6
          (polyTraceOf (polyTwoPhaseWorld quiet hit false) (rival.agent s) (0, false))
      simpa [polyTwoPhaseRegretSpec, polyTraceOf, hFalse] using
        le_add_of_nonneg_left (a := (1 : ℚ)) hNonneg
  have hOneLe : (1 : ℚ) ≤ 0 := by
    calc (1 : ℚ) = rivalDist.expect (fun _ => 1) := (rivalDist.expect_const 1).symm
      _ ≤ rivalDist.expect (fun s =>
            (polyTwoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret false 6
              (polyTraceOf (polyTwoPhaseWorld quiet hit false) (rival.agent s) (0, false)) +
            (polyTwoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret true 6
              (polyTraceOf (polyTwoPhaseWorld quiet hit true) (rival.agent s) (0, false))) :=
          rivalDist.expect_mono hSumGe
      _ = rivalDist.expect (fun s =>
            (polyTwoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret false 6
              (polyTraceOf (polyTwoPhaseWorld quiet hit false) (rival.agent s) (0, false))) +
          rivalDist.expect (fun s =>
            (polyTwoPhaseRegretSpec quiet hit rivalDist (fun _ => 0)).regret true 6
              (polyTraceOf (polyTwoPhaseWorld quiet hit true) (rival.agent s) (0, false))) :=
          rivalDist.expect_add _ _
      _ ≤ 0 + 0 := add_le_add hF hT
      _ = 0 := add_zero 0
  exact not_lt_of_ge hOneLe zero_lt_one

theorem inhabited_polyHighProb {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : PolyHighProbSpec Unit piface (polyTwoPhaseClass quiet hit))
      (publicSolvers : PolyPublicSolverClass piface (fun _ => True))
      (constituents : PolyUncomposedConstituents piface)
      (naiveWiring : PolySoundNaiveWiring piface (fun _ => True) constituents)
      (candidate : SeededPolyAgent Unit piface),
      PolyHighProbResult .monolithicTrackB (polyTwoPhaseClass quiet hit) spec
        (fun _ => True) 2 0 false publicSolvers constituents naiveWiring candidate := by
  let task := polyTwoPhaseTaskF2 quiet hit
  let spec := PolyHighProbSpec.ofPolyTask task unitSeedDist ((1 : ℚ) / 4)
    quarter_bounds.1 quarter_bounds.2.2
  let publicSolvers : PolyPublicSolverClass piface (fun _ => True) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => polyConstZeroAgentF2
      within := fun _ _ => trivial }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring : PolySoundNaiveWiring piface (fun _ => True) constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => polyConstZeroAgentF2
      within := fun _ _ => trivial }
  let candidate : SeededPolyAgent Unit piface := ⟨fun _ => polyTwoBitLearner two isHit⟩
  have hDetMeets : PolyDeterministicMeets task candidate := fun _ secret => by
    cases secret <;>
      simp [task, polyTwoPhaseTaskF2, polyTraceOf, PolyKernel.stateAt, PolyKernel.loop,
        PolyKernel.interact, polyTwoPhaseClass, polyTwoPhaseWorld, candidate, polyTwoBitLearner,
        polyBitAct, quietAll, ActionMask.all, quietFalse, hitTrue]
  have hConstFree : PolyExperienceFree (polyConstZeroAgentF2 (piface := piface)) :=
    ⟨id, fun _ _ => rfl⟩
  refine ⟨spec, publicSolvers, constituents, naiveWiring, candidate,
    { beforeHorizon := by change 2 < 6; decide
      candidateMeets := polyDeterministic_implies_highProb task unitSeedDist ((1 : ℚ) / 4)
        quarter_bounds.1 quarter_bounds.2.2 candidate hDetMeets
      candidateWithin := fun _ => trivial
      beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
        polyTwoPhase_highProb_not_meets_of_detFail quiet hit rivalDist ((1 : ℚ) / 4)
          quarter_bounds.1 quarter_bounds.2.1 rival fun seed hs =>
            polyTwoPhase_activeRival_detFail quiet hit (hMix seed hs)
              (fun _ _ => polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit
                polyConstZeroAgentF2 (hConstFree.freezesWithWindowOnClass _ 2 0))
              (fun h => Frame2Scope.noConfusion h) (fun h => Frame2Scope.noConfusion h)
      constituentsDistinct := fun h => Frame2Scope.noConfusion h
      naiveWiringCovers := fun h => Frame2Scope.noConfusion h
      nonDecomposable := fun h => Frame2Scope.noConfusion h
      nonFactorized := fun h => Frame2Scope.noConfusion h }⟩

theorem inhabited_polyExpectedRegret {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : PolyExpectedRegretSpec Unit piface (polyTwoPhaseClass quiet hit))
      (publicSolvers : PolyPublicSolverClass piface (fun _ => True))
      (constituents : PolyUncomposedConstituents piface)
      (naiveWiring : PolySoundNaiveWiring piface (fun _ => True) constituents)
      (candidate : SeededPolyAgent Unit piface),
      PolyExpectedRegretResult .monolithicTrackB (polyTwoPhaseClass quiet hit) spec
        (fun _ => True) 2 6 0 false publicSolvers constituents naiveWiring candidate := by
  let spec : PolyExpectedRegretSpec Unit piface (polyTwoPhaseClass quiet hit) :=
    polyTwoPhaseRegretSpec quiet hit unitSeedDist (fun _ => 0)
  let publicSolvers : PolyPublicSolverClass piface (fun _ => True) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => polyConstZeroAgentF2
      within := fun _ _ => trivial }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring : PolySoundNaiveWiring piface (fun _ => True) constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => polyConstZeroAgentF2
      within := fun _ _ => trivial }
  let candidate : SeededPolyAgent Unit piface := ⟨fun _ => polyTwoBitLearner two isHit⟩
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
        simp [spec, polyTwoPhaseRegretSpec, unitSeedDist_expect, polyTraceOf,
          polyTwoPhaseClass, hMet]
      candidateWithin := fun _ => trivial
      beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
        polyTwoPhase_expectedRegret_not_meets_zero_of_detFail quiet hit rivalDist rival
          fun seed hs =>
            polyTwoPhase_activeRival_detFail quiet hit (hMix seed hs)
              (fun _ _ => polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit
                polyConstZeroAgentF2 (hConstFree.freezesWithWindowOnClass _ 2 0))
              (fun h => Frame2Scope.noConfusion h) (fun h => Frame2Scope.noConfusion h)
      constituentsDistinct := fun h => Frame2Scope.noConfusion h
      naiveWiringCovers := fun h => Frame2Scope.noConfusion h
      nonDecomposable := fun h => Frame2Scope.noConfusion h
      nonFactorized := fun h => Frame2Scope.noConfusion h }⟩

theorem polyTwoPhase_unitSeed_threeQuarters_impossible {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (scope : Frame2Scope) (Within : PolyAgent piface → Prop)
    (cutoff horizon freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PolyPublicSolverClass piface Within)
    (constituents : PolyUncomposedConstituents piface)
    (naiveWiring : PolySoundNaiveWiring piface Within constituents)
    (candidate : SeededPolyAgent Unit piface) :
    ¬ PolyExpectedRegretResult scope (polyTwoPhaseClass quiet hit)
      (polyTwoPhaseRegretSpec quiet hit unitSeedDist (fun _ => (3 : ℚ) / 4))
      Within cutoff horizon freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate := by
  intro res
  let fairCoin : SeededPolyAgent Bool piface := ⟨fun b => polyConstBitAgentF2 two b⟩
  have hFree : ∀ b : Bool, PolyExperienceFree (fairCoin.agent b) := fun _ => ⟨id, fun _ _ => rfl⟩
  have hState5 : ∀ secret b : Bool,
      (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) (polyConstBitAgentF2 two b)
        (0, false) 5).2 = (b == secret) := by
    intro secret b
    have hS4 := (polyTwoPhase_state_even quiet hit secret (polyConstBitAgentF2 two b)).2
    have hStep : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret)
        (polyConstBitAgentF2 two b) (0, false) 5).2 =
        decide ((PolyKernel.actionAt (polyTwoPhaseWorld quiet hit secret)
          (polyConstBitAgentF2 two b) (0, false) 4).val = if secret then 1 else 0) := by
      change ((polyTwoPhaseWorld quiet hit secret).step
        (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret)
          (polyConstBitAgentF2 two b) (0, false) 4)
        (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit secret)
          (polyConstBitAgentF2 two b) (0, false) 4)).2 = _
      rw [hS4]
      rfl
    have hAct : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit secret)
        (polyConstBitAgentF2 two b) (0, false) 4 = polyBitAct two b := by
      unfold PolyKernel.actionAt PolyKernel.perceptAt
      rw [hS4]
      have hAll : (ActionMask.all piface.maxActions).allowed[polyBitAct two b] = true :=
        ActionMask.all_legal (iface := piface) (polyBitAct two b)
      change ((polyConstBitAgentF2 two b).act () quiet).1 = polyBitAct two b
      dsimp only [polyConstBitAgentF2]
      rw [quietAll, hAll]
      rfl
    rw [hStep, hAct]
    cases secret <;> cases b <;> simp [polyBitAct]
  refine res.beatsExperienceFree Bool uniformBoolDist fairCoin (fun b _ => hFree b) ?_
  rw [polyMeetsExpectedRegret_upTo_iff]
  intro secret h _ _
  have hExp : uniformBoolDist.expect (fun b =>
      (polyTwoPhaseRegretSpec quiet hit unitSeedDist (fun _ => (3 : ℚ) / 4)).regret secret h
        (polyTraceOf (polyTwoPhaseWorld quiet hit secret) (fairCoin.agent b) (0, false))) =
      (1 : ℚ) / 2 := by
    rw [uniformBoolDist_expect]
    cases secret
    · simp [polyTwoPhaseRegretSpec, polyTraceOf, fairCoin,
        hState5 false false, hState5 false true]
    · simp [polyTwoPhaseRegretSpec, polyTraceOf, fairCoin,
        hState5 true false, hState5 true true]
  change uniformBoolDist.expect (fun b =>
      (polyTwoPhaseRegretSpec quiet hit unitSeedDist (fun _ => (3 : ℚ) / 4)).regret secret h
        (polyTraceOf (polyTwoPhaseWorld quiet hit secret) (fairCoin.agent b) (0, false))) ≤
    (3 : ℚ) / 4
  rw [hExp]
  exact half_le_three_quarters

theorem polyUniformBoolDist_halfFailure_rejected_at_quarter {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (specHalf specQuarter : PolyHighProbSpec Bool piface (polyTwoPhaseClass quiet hit))
      (halfFail : SeededPolyAgent Bool piface),
      specHalf.dist = uniformBoolDist ∧
      specQuarter.dist = uniformBoolDist ∧
      specHalf.failBound = (1 : ℚ) / 2 ∧
      specQuarter.failBound = (1 : ℚ) / 4 ∧
      PolyMeetsHighProb specHalf halfFail ∧
      ¬ PolyMeetsHighProb specQuarter halfFail := by
  let task := polyTwoPhaseTaskF2 quiet hit
  let specHalf := PolyHighProbSpec.ofPolyTask task uniformBoolDist ((1 : ℚ) / 2)
    half_bounds.1 half_bounds.2
  let specQuarter := PolyHighProbSpec.ofPolyTask task uniformBoolDist ((1 : ℚ) / 4)
    quarter_bounds.1 quarter_bounds.2.2
  let halfFail : SeededPolyAgent Bool piface :=
    ⟨fun s => if s then polyConstZeroAgentF2 else polyTwoBitLearner two isHit⟩
  have hGoodF : task.Goal false
      (polyTraceOf (polyTwoPhaseWorld quiet hit false) (halfFail.agent false) (0, false)) := by
    simp [task, polyTwoPhaseTaskF2, polyTraceOf, PolyKernel.stateAt, PolyKernel.loop,
      PolyKernel.interact, polyTwoPhaseWorld, halfFail, polyTwoBitLearner, polyBitAct,
      quietAll, ActionMask.all, quietFalse]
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
  have hConstF : task.Goal false
      (polyTraceOf (polyTwoPhaseWorld quiet hit false) (halfFail.agent true) (0, false)) := by
    have hS4 := (polyTwoPhase_state_even quiet hit false polyConstZeroAgentF2).2
    have hStep : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false)
        polyConstZeroAgentF2 (0, false) 5).2 =
        decide ((PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false)
          polyConstZeroAgentF2 (0, false) 4).val = 0) := by
      change ((polyTwoPhaseWorld quiet hit false).step
        (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) polyConstZeroAgentF2 (0, false) 4)
        (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false)
          polyConstZeroAgentF2 (0, false) 4)).2 = _
      rw [hS4]
      rfl
    have hAct : (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false)
        polyConstZeroAgentF2 (0, false) 4).val = 0 := by
      unfold PolyKernel.actionAt PolyKernel.perceptAt
      rw [hS4]
      change quiet.available.firstLegal.val = 0
      rw [quietAll]
      exact hFirstLegalAll
    change (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false)
      polyConstZeroAgentF2 (0, false) 5).2 = true
    rw [hStep, hAct]
    decide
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
  refine ⟨specHalf, specQuarter, halfFail, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro idx
    cases idx
    · have hLe : uniformBoolDist.failProb (fun s =>
          ¬ task.Goal false
            (polyTraceOf (polyTwoPhaseWorld quiet hit false) (halfFail.agent s) (0, false))) ≤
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
    { allowed := #v[false, true, true, false, false]
      nonempty := ⟨⟨1, by decide⟩, by decide⟩ }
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
  have hReachSome : ∀ n s,
      PolyReachableWithin world0 (some (false, false)) n s → ∃ b, s = some b := by
    intro n s hReach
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
      splitHorizon := 1
      includeTerminalAct := false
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
      actProj_combine := fun _ t _ s hReach j acts _ => by
        obtain ⟨b, rfl⟩ := hReachSome t s hReach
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
      nonInterfering := fun j _ t _ s hReach a hLeg => by
        obtain ⟨⟨b0, b1⟩, rfl⟩ := hReachSome t s hReach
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
      MemEquiv := fun _ _ _ _ _ => True
      memEquiv_init := fun _ _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ t _ _ _ s₁ s₂ hR₁ hR₂ _ _ => by
            obtain ⟨b₁, rfl⟩ := hReachSome t s₁ hR₁
            obtain ⟨b₂, rfl⟩ := hReachSome t s₂ hR₂
            exact ⟨rfl, fun _ => trivial⟩
        | ⟨1, _⟩ => fun _ t _ _ _ s₁ s₂ hR₁ hR₂ _ _ => by
            obtain ⟨b₁, rfl⟩ := hReachSome t s₁ hR₁
            obtain ⟨b₂, rfl⟩ := hReachSome t s₂ hR₂
            exact ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∧ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ tr hValid hChans => by
        refine ⟨hValid.1, ?_⟩
        obtain ⟨⟨b0, b1⟩, hS1⟩ := hReachSome 1 (tr 1).1 (hValid.reachableWithin le_rfl)
        have h0 : b0 = true := by simpa [sProj, hS1] using hChans.1
        have h1 : b1 = true := by simpa [sProj, hS1] using hChans.2
        rw [hS1, h0, h1]
      constituentsSolve := fun _ => by
        constructor
        · change sProj ⟨0, by decide⟩ () (PolyKernel.stateAt world0 (mkConstAgent ⟨2, by decide⟩)
            (some (false, false)) 1) = true
          simp [sProj, world0, percept4, mask4, mkConstAgent, piface,
            PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact]
        · change sProj ⟨1, by decide⟩ () (PolyKernel.stateAt world0 (mkConstAgent ⟨1, by decide⟩)
            (some (false, false)) 1) = true
          simp [sProj, world0, percept4, mask4, mkConstAgent, piface,
            PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact] }
  exact ⟨piface, task, constituents, fun hNon => hNon ⟨split⟩⟩

private def postHorizonPiface : PolyInterface where
  maxActions := ⟨5, by decide⟩
  maxTokens := 0
  maxScalars := 0
  signalCount := 0

private def postHorizonMask4 : ActionMask postHorizonPiface.maxActions where
  allowed := #v[true, true, true, true, false]
  nonempty := ⟨⟨0, by decide⟩, by decide⟩

private def postHorizonMaskDead : ActionMask postHorizonPiface.maxActions where
  allowed := #v[false, true, true, false, false]
  nonempty := ⟨⟨1, by decide⟩, by decide⟩

private def postHorizonPercept4 : PolyPercept postHorizonPiface where
  obs := ⟨[], by decide, #v[], #v[]⟩
  available := postHorizonMask4
  reward := .zero
  signals := #v[]

private def postHorizonPerceptDead : PolyPercept postHorizonPiface where
  obs := ⟨[], by decide, #v[], #v[]⟩
  available := postHorizonMaskDead
  reward := .zero
  signals := #v[]

private def postHorizonWorld : PolyWorld postHorizonPiface where
  State := Option (ℕ × Bool × Bool)
  step s a :=
    match s with
    | none => none
    | some (k, b0, b1) =>
      if a.val = 4 ∨ 1 ≤ k then some (k + 1, b1, b0)
      else some (k + 1, b0 || decide (a.val / 2 = 1), b1 || decide (a.val % 2 = 1))
  percept s :=
    match s with
    | none => postHorizonPerceptDead
    | some (k, _, _) => if k = 0 then postHorizonPercept4 else postHorizonPerceptDead

private theorem postHorizon_reachBound : ∀ n s,
    PolyReachableWithin postHorizonWorld (some (0, false, false)) n s →
      ∃ k b0 b1, k ≤ n ∧ s = some (k, b0, b1) := by
  intro n s hReach
  induction hReach with
  | here => exact ⟨0, false, false, Nat.zero_le _, rfl⟩
  | next _ a _ ih =>
    obtain ⟨k, b0, b1, hk, rfl⟩ := ih
    by_cases hCoup : a.val = 4 ∨ 1 ≤ k
    · exact ⟨k + 1, b1, b0, Nat.succ_le_succ hk, by simp [postHorizonWorld, hCoup]⟩
    · exact ⟨k + 1, b0 || decide (a.val / 2 = 1), b1 || decide (a.val % 2 = 1),
        Nat.succ_le_succ hk, by simp [postHorizonWorld, hCoup]⟩

private theorem postHorizon_legalNe4 (b0 b1 : Bool) (a : PolyAction postHorizonPiface)
    (hLeg : PolyAction.Legal (postHorizonWorld.percept (some (0, b0, b1))).available a) :
    a.val ≠ 4 := by
  intro hEq4
  have hA : a = ⟨4, by decide⟩ := Fin.ext hEq4
  rw [hA] at hLeg
  simp only [postHorizonWorld, ↓reduceIte, postHorizonPercept4, postHorizonMask4,
    PolyAction.Legal] at hLeg
  exact Bool.noConfusion hLeg

private def postHorizonConstAgent (choice : PolyAction postHorizonPiface) :
    PolyAgent postHorizonPiface where
  Memory := Unit
  initial := ()
  act _ p :=
    (if p.available.allowed[choice] = true then choice else p.available.firstLegal, ())
  legal _ p := by
    dsimp only [PolyAction.Legal]
    split
    · rename_i h
      exact h
    · exact p.available.firstLegal_allowed

private def postHorizonConstituents : PolyUncomposedConstituents postHorizonPiface where
  ConstituentId := Fin 2
  agent j :=
    if j.val = 0 then postHorizonConstAgent ⟨2, by decide⟩
    else postHorizonConstAgent ⟨1, by decide⟩

private def postHorizonRawCombine (acts : Fin 2 → Bool) : PolyAction postHorizonPiface :=
  ⟨(if acts 0 then 2 else 0) + (if acts 1 then 1 else 0),
    by cases acts 0 <;> cases acts 1 <;> decide⟩

private def postHorizonCombine (mask : ActionMask postHorizonPiface.maxActions)
    (acts : Fin 2 → Bool) : PolyAction postHorizonPiface :=
  let chosen := postHorizonRawCombine acts
  if mask.allowed[chosen] = true then chosen else mask.firstLegal

private def postHorizonActProj (j : Fin 2) (a : PolyAction postHorizonPiface) : Bool :=
  if j.val = 0 then decide (a.val / 2 = 1) else decide (a.val % 2 = 1)

private def postHorizonStateProj (j : Fin 2) (_ : Unit) (s : Option (ℕ × Bool × Bool)) : Bool :=
  match s with
  | none => false
  | some (_, b0, b1) => if j.val = 0 then b0 else b1

private theorem postHorizon_combineLegal (mask : ActionMask postHorizonPiface.maxActions)
    (acts : Fin 2 → Bool) :
    PolyAction.Legal mask (postHorizonCombine mask acts) := by
  dsimp only [postHorizonCombine, PolyAction.Legal]
  split
  · rename_i h
    exact h
  · exact mask.firstLegal_allowed

private theorem postHorizon_mask4_all (x y : Bool) :
    postHorizonMask4.allowed[postHorizonRawCombine (fun idx : Fin 2 =>
      if idx.val = 0 then x else y)] = true := by
  cases x <;> cases y <;> decide

private theorem postHorizon_actProj_combine (t : ℕ) (ht : t < 1) (s : postHorizonWorld.State)
    (hReach : PolyReachableWithin postHorizonWorld (some (0, false, false)) t s)
    (j : Fin 2) (acts : Fin 2 → Bool) :
    postHorizonActProj j (postHorizonCombine (postHorizonWorld.percept s).available acts) =
      acts j := by
  obtain ⟨k, b0, b1, hk, rfl⟩ := postHorizon_reachBound t s hReach
  have hkZero : k = 0 := by omega
  subst hkZero
  have hActsEq : acts = (fun idx : Fin 2 => if idx.val = 0 then acts 0 else acts 1) := by
    funext ⟨iv, hi⟩
    match iv, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  have hMask4 : postHorizonMask4.allowed[postHorizonRawCombine acts] = true := by
    rw [hActsEq]
    exact postHorizon_mask4_all (acts 0) (acts 1)
  have hPerc : (postHorizonWorld.percept (some (0, b0, b1))).available = postHorizonMask4 := by
    simp [postHorizonWorld, postHorizonPercept4]
  have hDiv : ∀ x y : Bool,
      decide (((if x then 2 else 0) + (if y then 1 else 0)) / 2 = 1) = x := by decide
  have hMod : ∀ x y : Bool,
      decide (((if x then 2 else 0) + (if y then 1 else 0)) % 2 = 1) = y := by decide
  rw [hPerc]
  dsimp only [postHorizonActProj, postHorizonCombine]
  simp only [hMask4, ↓reduceIte]
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ => exact hDiv (acts 0) (acts 1)
  | 1, _ => exact hMod (acts 0) (acts 1)

private theorem postHorizon_nonInterfering (j : Fin 2) (t : ℕ) (ht : t < 1)
    (s : postHorizonWorld.State)
    (hReach : PolyReachableWithin postHorizonWorld (some (0, false, false)) t s)
    (a : PolyAction postHorizonPiface)
    (hLeg : PolyAction.Legal (postHorizonWorld.percept s).available a) :
    postHorizonStateProj j () (postHorizonWorld.step s a) =
      (postHorizonStateProj j () s || postHorizonActProj j a) := by
  obtain ⟨k, b0, b1, hk, rfl⟩ := postHorizon_reachBound t s hReach
  have hkZero : k = 0 := by omega
  subst hkZero
  have hNe4 := postHorizon_legalNe4 b0 b1 a hLeg
  have hNotCoup : ¬ (a.val = 4 ∨ 1 ≤ (0 : ℕ)) := by omega
  have hStep : postHorizonWorld.step (some (0, b0, b1)) a =
      some (1, b0 || decide (a.val / 2 = 1), b1 || decide (a.val % 2 = 1)) := by
    dsimp only [postHorizonWorld]
    simp only [hNotCoup, ↓reduceIte]
  rw [hStep]
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ => rfl
  | 1, _ => rfl

private theorem postHorizon_percept_eq (t : ℕ) (ht : t < 1) (s : postHorizonWorld.State)
    (hReach : PolyReachableWithin postHorizonWorld (some (0, false, false)) t s) :
    postHorizonWorld.percept s = postHorizonPercept4 := by
  obtain ⟨k, b0, b1, hk, rfl⟩ := postHorizon_reachBound t s hReach
  have hkZero : k = 0 := by omega
  subst hkZero
  rfl

private theorem postHorizon_const0_step1 :
    postHorizonStateProj 0 ()
      (PolyKernel.stateAt postHorizonWorld (postHorizonConstAgent ⟨2, by decide⟩)
        (some (0, false, false)) 1) = true := by
  decide

private theorem postHorizon_const1_step1 :
    postHorizonStateProj 1 ()
      (PolyKernel.stateAt postHorizonWorld (postHorizonConstAgent ⟨1, by decide⟩)
        (some (0, false, false)) 1) = true := by
  decide

private theorem postHorizon_deadMask_nonProduct :
    PolyAction.Legal postHorizonMaskDead ⟨2, by decide⟩ ∧
    postHorizonActProj 0 ⟨2, by decide⟩ = true ∧
    PolyAction.Legal postHorizonMaskDead ⟨1, by decide⟩ ∧
    postHorizonActProj 1 ⟨1, by decide⟩ = true ∧
    ∀ a : PolyAction postHorizonPiface,
      PolyAction.Legal postHorizonMaskDead a →
      ¬ (postHorizonActProj 0 a = true ∧ postHorizonActProj 1 a = true) := by
  refine ⟨by decide, by decide, by decide, by decide, fun ⟨av, ha⟩ hLeg ⟨h0, h1⟩ => ?_⟩
  match av, ha with
  | 0, _ => exact Bool.noConfusion hLeg
  | 1, _ => simp [postHorizonActProj] at h0
  | 2, _ => simp [postHorizonActProj] at h1
  | 3, _ => exact Bool.noConfusion hLeg
  | 4, _ => exact Bool.noConfusion hLeg

private theorem postHorizon_terminal_separation :
    ∃ (s₁ s₂ : postHorizonWorld.State) (a₀ a₁ : PolyAction postHorizonPiface),
      PolyReachableWithin postHorizonWorld (some (0, false, false)) 1 s₁ ∧
      PolyReachableWithin postHorizonWorld (some (0, false, false)) 1 s₂ ∧
      PolyAction.Legal (postHorizonWorld.percept s₁).available a₀ ∧
      PolyAction.Legal (postHorizonWorld.percept s₁).available a₁ ∧
      postHorizonActProj 0 a₀ = true ∧
      postHorizonActProj 1 a₁ = true ∧
      (∀ a : PolyAction postHorizonPiface,
        PolyAction.Legal (postHorizonWorld.percept s₁).available a →
        ¬ (postHorizonActProj 0 a = true ∧ postHorizonActProj 1 a = true)) ∧
      postHorizonStateProj 0 () s₁ = postHorizonStateProj 0 () s₂ ∧
      postHorizonStateProj 0 () (postHorizonWorld.step s₁ a₀) ≠
        postHorizonStateProj 0 () (postHorizonWorld.step s₂ a₀) := by
  have hReach1 :
      PolyReachableWithin postHorizonWorld (some (0, false, false)) 1 (some (1, true, false)) := by
    have hLeg2 : PolyAction.Legal (postHorizonWorld.percept (some (0, false, false))).available
        ⟨2, by decide⟩ := by decide
    simpa [postHorizonWorld] using
      PolyReachableWithin.next (PolyReachableWithin.here (bound := 0)) ⟨2, by decide⟩ hLeg2
  have hReach2 :
      PolyReachableWithin postHorizonWorld (some (0, false, false)) 1 (some (1, true, true)) := by
    have hLeg3 : PolyAction.Legal (postHorizonWorld.percept (some (0, false, false))).available
        ⟨3, by decide⟩ := by decide
    simpa [postHorizonWorld] using
      PolyReachableWithin.next (PolyReachableWithin.here (bound := 0)) ⟨3, by decide⟩ hLeg3
  obtain ⟨hLeg2, hP2, hLeg1, hP1, hNoProd⟩ := postHorizon_deadMask_nonProduct
  refine ⟨some (1, true, false), some (1, true, true), ⟨2, by decide⟩, ⟨1, by decide⟩,
    hReach1, hReach2, hLeg2, hLeg1, hP2, hP1, hNoProd, rfl, by decide⟩

private def postHorizonFamily : PolyWorldClass postHorizonPiface where
  Index := Unit
  world _ := postHorizonWorld
  start _ := some (0, false, false)

theorem polyParallelChannelFactorization_immune_to_postHorizon_coupling :
    ∃ (piface : PolyInterface) (task : PolyTask piface)
      (constituents : PolyUncomposedConstituents piface)
      (split : PolyParallelChannelFactorization task constituents),
      task.horizon = 1 ∧
      ¬ PolyNonFactorizedOver task constituents ∧
      ∃ (i : task.family.Index) (s₁ s₂ : (task.family.world i).State)
        (a₀ a₁ : PolyAction piface) (h0 : 0 < split.k) (h1 : 1 < split.k),
        PolyReachableWithin (task.family.world i) (task.family.start i) task.horizon s₁ ∧
        PolyReachableWithin (task.family.world i) (task.family.start i) task.horizon s₂ ∧
        PolyAction.Legal ((task.family.world i).percept s₁).available a₀ ∧
        PolyAction.Legal ((task.family.world i).percept s₁).available a₁ ∧
        (∀ a : PolyAction piface,
          PolyAction.Legal ((task.family.world i).percept s₁).available a →
          ¬ (split.actProj ⟨0, h0⟩ a = split.actProj ⟨0, h0⟩ a₀ ∧
             split.actProj ⟨1, h1⟩ a = split.actProj ⟨1, h1⟩ a₁)) ∧
        split.stateProj ⟨0, h0⟩ i s₁ = split.stateProj ⟨0, h0⟩ i s₂ ∧
        split.stateProj ⟨0, h0⟩ i ((task.family.world i).step s₁ a₀) ≠
          split.stateProj ⟨0, h0⟩ i ((task.family.world i).step s₂ a₀) := by
  let task : PolyTask postHorizonPiface :=
    { family := postHorizonFamily
      horizon := 1
      Goal _ tr :=
        (tr 0).1 = some (0, false, false) ∧
        ∃ k, (tr 1).1 = some (k, true, true)
      withinHorizon _ tr₁ tr₂ hEq h := by
        rw [← hEq 0 (by decide), ← hEq 1 le_rfl]
        exact h
      sameWorld first second _ _ _ h := by
        cases first
        cases second
        exact h }
  let split : PolyParallelChannelFactorization task postHorizonConstituents :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := id
      ActChan := fun _ => Bool
      actProj := postHorizonActProj
      combine := postHorizonCombine
      combineLegal := fun mask acts _ => postHorizon_combineLegal mask acts
      actProj_combine := fun _ t ht s hReach j acts _ =>
        postHorizon_actProj_combine t ht s hReach j acts
      StateChan := fun _ _ => Bool
      stateProj := postHorizonStateProj
      stepChan := fun _ _ s a => s || a
      nonInterfering := fun j _ t ht s hReach a hLeg =>
        postHorizon_nonInterfering j t ht s hReach a hLeg
      MemEquiv := fun _ _ _ _ _ => True
      memEquiv_init := fun _ _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ => by
            cases m₁
            cases m₂
            have hP1 := postHorizon_percept_eq t ht s₁ hR₁
            have hP2 := postHorizon_percept_eq t ht s₂ hR₂
            change _ = _ ∧ _
            dsimp only [task, postHorizonFamily]
            rw [hP1, hP2]
            exact ⟨rfl, fun _ => trivial⟩
        | ⟨1, _⟩ => fun _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ => by
            cases m₁
            cases m₂
            have hP1 := postHorizon_percept_eq t ht s₁ hR₁
            have hP2 := postHorizon_percept_eq t ht s₂ hR₂
            change _ = _ ∧ _
            dsimp only [task, postHorizonFamily]
            rw [hP1, hP2]
            exact ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∧ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ tr hValid hChans => by
        refine ⟨hValid.1, ?_⟩
        obtain ⟨k, b0, b1, _, hS1⟩ := postHorizon_reachBound 1 (tr 1).1
          (hValid.reachableWithin le_rfl)
        have h0 : b0 = true := by simpa [postHorizonStateProj, hS1] using hChans.1
        have h1 : b1 = true := by simpa [postHorizonStateProj, hS1] using hChans.2
        exact ⟨k, by rw [hS1, h0, h1]⟩
      constituentsSolve := fun i => by
        cases i
        refine ⟨?_, ?_⟩
        · simpa [task, postHorizonFamily, postHorizonConstituents, polyTraceOf] using
            postHorizon_const0_step1
        · simpa [task, postHorizonFamily, postHorizonConstituents, polyTraceOf] using
            postHorizon_const1_step1 }
  obtain ⟨s₁, s₂, a₀, a₁, hR1, hR2, hL0, hL1, hP0, hP1, hNoProd, hEq0, hStepNe⟩ :=
    postHorizon_terminal_separation
  refine ⟨postHorizonPiface, task, postHorizonConstituents, split, rfl,
    fun hNon => hNon ⟨split⟩,
    (), s₁, s₂, a₀, a₁, Nat.zero_lt_two, Nat.one_lt_two, hR1, hR2, hL0, hL1, ?_, hEq0, hStepNe⟩
  intro a hLeg ⟨ha0, ha1⟩
  exact hNoProd a hLeg ⟨ha0.trans hP0, ha1.trans hP1⟩

private def postHorizonRegretVal (s : Option (ℕ × Bool × Bool)) : ℚ :=
  match s with
  | none => 2
  | some (_, b0, b1) => (if b0 then (0 : ℚ) else 1) + (if b1 then (0 : ℚ) else 1)

private theorem postHorizonRegretVal_nonneg (s : Option (ℕ × Bool × Bool)) :
    0 ≤ postHorizonRegretVal s := by
  cases s with
  | none => exact le_of_lt two_pos_rat
  | some v =>
    rcases v with ⟨_, b0, b1⟩
    cases b0 <;> cases b1
    · exact add_nonneg zero_le_one zero_le_one
    · exact add_nonneg zero_le_one le_rfl
    · exact add_nonneg le_rfl zero_le_one
    · exact add_nonneg le_rfl le_rfl

theorem polyExpectedRegretParallelChannelFactorization_immune_to_postHorizon_coupling :
    ∃ (piface : PolyInterface) (family : PolyWorldClass piface)
      (spec : PolyExpectedRegretSpec Unit piface family)
      (constituents : PolyUncomposedConstituents piface)
      (split : PolyExpectedRegretParallelChannelFactorization spec 1 constituents),
      ¬ PolyExpectedRegretNonFactorizedOver spec 1 constituents ∧
      ∃ (i : family.Index) (s₁ s₂ : (family.world i).State)
        (a₀ a₁ : PolyAction piface) (h0 : 0 < split.k) (h1 : 1 < split.k),
        PolyReachableWithin (family.world i) (family.start i) 1 s₁ ∧
        PolyReachableWithin (family.world i) (family.start i) 1 s₂ ∧
        PolyAction.Legal ((family.world i).percept s₁).available a₀ ∧
        PolyAction.Legal ((family.world i).percept s₁).available a₁ ∧
        (∀ a : PolyAction piface,
          PolyAction.Legal ((family.world i).percept s₁).available a →
          ¬ (split.actProj ⟨0, h0⟩ a = split.actProj ⟨0, h0⟩ a₀ ∧
             split.actProj ⟨1, h1⟩ a = split.actProj ⟨1, h1⟩ a₁)) ∧
        split.stateProj ⟨0, h0⟩ i s₁ = split.stateProj ⟨0, h0⟩ i s₂ ∧
        split.stateProj ⟨0, h0⟩ i ((family.world i).step s₁ a₀) ≠
          split.stateProj ⟨0, h0⟩ i ((family.world i).step s₂ a₀) := by
  let spec : PolyExpectedRegretSpec Unit postHorizonPiface postHorizonFamily :=
    { dist := unitSeedDist
      regret := fun _ _ tr => postHorizonRegretVal (tr 1).1
      regretNonneg := fun _ _ tr => postHorizonRegretVal_nonneg (tr 1).1
      minHorizon := 1
      withinHorizon := fun _ h hMin tr₁ tr₂ hEq => by
        rw [hEq 1 hMin]
      bound := fun _ => 0
      sameWorld := fun first second _ _ _ _ => by
        cases first
        cases second
        rfl }
  let split :
      PolyExpectedRegretParallelChannelFactorization spec 1 postHorizonConstituents :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := fun j => ⟨fun _ => postHorizonConstituents.agent j⟩
      memberMix := fun j _ _ => ⟨j, rfl⟩
      ActChan := fun _ => Bool
      actProj := postHorizonActProj
      combine := postHorizonCombine
      combineLegal := fun mask acts _ => postHorizon_combineLegal mask acts
      actProj_combine := fun _ t ht s hReach j acts _ =>
        postHorizon_actProj_combine t ht s hReach j acts
      StateChan := fun _ _ => Bool
      stateProj := postHorizonStateProj
      stepChan := fun _ _ s a => s || a
      nonInterfering := fun j _ t ht s hReach a hLeg =>
        postHorizon_nonInterfering j t ht s hReach a hLeg
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ => by
            cases m₁
            cases m₂
            have hP1 := postHorizon_percept_eq t ht s₁ hR₁
            have hP2 := postHorizon_percept_eq t ht s₂ hR₂
            change _ = _ ∧ _
            dsimp only [postHorizonFamily]
            rw [hP1, hP2]
            exact ⟨rfl, fun _ => trivial⟩
        | ⟨1, _⟩ => fun _ _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ => by
            cases m₁
            cases m₂
            have hP1 := postHorizon_percept_eq t ht s₁ hR₁
            have hP2 := postHorizon_percept_eq t ht s₂ hR₂
            change _ = _ ∧ _
            dsimp only [postHorizonFamily]
            rw [hP1, hP2]
            exact ⟨rfl, fun _ => trivial⟩
      jointRegret := fun _ _ ch =>
        (if (ch 0).1 ⟨1, by decide⟩ then (0 : ℚ) else 1) +
        (if (ch 1).1 ⟨1, by decide⟩ then (0 : ℚ) else 1)
      regretLeJoint := fun _ h hMin hLe tr hValid => by
        have hEq1 : h = 1 := Nat.le_antisymm hLe hMin
        subst hEq1
        obtain ⟨k, b0, b1, _, hS1⟩ := postHorizon_reachBound 1 (tr 1).1
          (hValid.reachableWithin le_rfl)
        change postHorizonRegretVal (tr 1).1 ≤
          (if postHorizonStateProj 0 () (tr 1).1 then (0 : ℚ) else 1) +
          (if postHorizonStateProj 1 () (tr 1).1 then (0 : ℚ) else 1)
        rw [hS1]
        exact le_rfl
      jointExpectBound := fun i h hMin hLe => by
        cases i
        have hEq1 : h = 1 := Nat.le_antisymm hLe hMin
        subst hEq1
        change unitSeedDist.expect (fun _ =>
          (if postHorizonStateProj 0 () (PolyKernel.stateAt postHorizonWorld
              (postHorizonConstAgent ⟨2, by decide⟩) (some (0, false, false)) 1)
              then (0 : ℚ) else 1) +
          (if postHorizonStateProj 1 () (PolyKernel.stateAt postHorizonWorld
              (postHorizonConstAgent ⟨1, by decide⟩) (some (0, false, false)) 1)
              then (0 : ℚ) else 1)) ≤ 0
        rw [unitSeedDist_expect, postHorizon_const0_step1, postHorizon_const1_step1]
        simp }
  obtain ⟨s₁, s₂, a₀, a₁, hR1, hR2, hL0, hL1, hP0, hP1, hNoProd, hEq0, hStepNe⟩ :=
    postHorizon_terminal_separation
  refine ⟨postHorizonPiface, postHorizonFamily, spec, postHorizonConstituents, split,
    fun hNon => hNon Unit unitSeedDist ⟨split⟩,
    (), s₁, s₂, a₀, a₁, Nat.zero_lt_two, Nat.one_lt_two, hR1, hR2, hL0, hL1, ?_, hEq0, hStepNe⟩
  intro a hLeg ⟨ha0, ha1⟩
  exact hNoProd a hLeg ⟨ha0.trans hP0, ha1.trans hP1⟩

private theorem half_add_half_eq_one : (1 : ℚ) / 2 + (1 : ℚ) / 2 = 1 := by
  rw [← add_div, one_add_one_eq_two, div_self (ne_of_gt two_pos_rat)]

private theorem three_quarters_eq_sum :
    (1 : ℚ) / 4 + ((1 : ℚ) / 4 + (1 : ℚ) / 4) = (3 : ℚ) / 4 := by
  have h3 : (1 : ℚ) + (1 + 1) = 3 := by
    rw [← Nat.cast_ofNat (n := 3) (R := ℚ), show (3 : ℕ) = 1 + (1 + 1) from rfl,
      Nat.cast_add, Nat.cast_add, Nat.cast_one]
  rw [← add_div, ← add_div, h3]

private theorem three_inv_four_eq :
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

private theorem half_zero_plus_half_bool_le (b : Bool) :
    (1 : ℚ) / 2 * 0 + (1 : ℚ) / 2 * (if b then (0 : ℚ) else 1) ≤ (1 : ℚ) / 2 := by
  cases b <;> simp

private theorem half_bool_plus_half_zero_le (b : Bool) :
    (1 : ℚ) / 2 * (if b then (0 : ℚ) else 1) + (1 : ℚ) / 2 * 0 ≤ (1 : ℚ) / 2 := by
  cases b <;> simp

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
      have hEval := congrFun (congrFun hStep (0, false)) ⟨s1.val, by omega⟩
      have hEq : s1.val = s2.val := by
        simpa [unionMixWorld] using hEval
      exact congrArg Sum.inl (Fin.ext hEq)
    | inr c2 =>
      have hEval := congrFun (congrFun hStep (0, false)) ⟨s1.val, by omega⟩
      simp [unionMixWorld] at hEval
  | inr c1 =>
    cases second with
    | inl s2 =>
      have hEval := congrFun (congrFun hStep (0, false)) ⟨s2.val, by omega⟩
      simp [unionMixWorld] at hEval
    | inr c2 =>
      have hEval := congrFun (congrFun hStep (3, false)) ⟨c1.val, by omega⟩
      have hEq : c1.val = c2.val := by
        simpa [unionMixWorld] using hEval
      exact congrArg Sum.inr (Fin.ext hEq)

private def unionMixRewardOnlyLearner {iface : Interface} (three : 3 ≤ iface.actions.word.toNat)
    (rewardHit : Binary32 → Bool) : Kernel.Agent iface where
  Memory := Fin 4 × Fin 3
  initial := (⟨0, by decide⟩, ⟨2, by decide⟩)
  act mem p :=
    match mem.1.val with
    | 0 => (⟨0, by omega⟩, (⟨1, by decide⟩, ⟨2, by decide⟩))
    | 1 =>
      (⟨1, by omega⟩,
        (⟨2, by decide⟩, if rewardHit p.reward then ⟨0, by decide⟩ else ⟨2, by decide⟩))
    | 2 =>
      let tgt : Fin 3 :=
        if mem.2.val = 0 then ⟨0, by decide⟩
        else if rewardHit p.reward then ⟨1, by decide⟩
        else ⟨2, by decide⟩
      (⟨0, by omega⟩, (⟨3, by decide⟩, tgt))
    | _ => (⟨mem.2.val, by omega⟩, mem)

private theorem unionMixRewardOnlyLearner_isRewardOnly {iface : Interface}
    (three : 3 ≤ iface.actions.word.toNat) (rewardHit : Binary32 → Bool)
    (family : WorldClass iface) :
    IsRewardOnly family (unionMixRewardOnlyLearner three rewardHit) := by
  refine signalOnly_isRewardOnly fun mem p₁ p₂ hRew _ _ _ => ?_
  dsimp only [unionMixRewardOnlyLearner]
  split <;> simp [hRew]

private def unionMixReactivePerceiver {iface : Interface} (three : 3 ≤ iface.actions.word.toNat)
    (readCue : Percept iface → Fin 3) : Kernel.Agent iface where
  Memory := Unit
  initial := ()
  act _ p := (⟨(readCue p).val, by omega⟩, ())

private theorem unionMixReactivePerceiver_isReactive {iface : Interface}
    (three : 3 ≤ iface.actions.word.toNat) (readCue : Percept iface → Fin 3) :
    IsReactive (unionMixReactivePerceiver three readCue) :=
  ⟨fun p => ⟨(readCue p).val, by omega⟩, fun _ _ => rfl⟩

private theorem unionMixRewardOnlyLearner_solves_inl {iface : Interface}
    (three : 3 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) (rewardHit : Binary32 → Bool)
    (hQuiet : rewardHit quiet.reward = false) (hHit : rewardHit hit.reward = true) (s : Fin 3) :
    (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s))
      (unionMixRewardOnlyLearner three rewardHit) (0, false) 4).2 = true := by
  rcases s with ⟨sv, hs⟩
  match sv, hs with
  | 0, _ =>
    simp [Kernel.stateAt, Kernel.loop, Kernel.interact, unionMixWorld,
      unionMixRewardOnlyLearner, hHit]
  | 1, _ =>
    simp [Kernel.stateAt, Kernel.loop, Kernel.interact, unionMixWorld,
      unionMixRewardOnlyLearner, hQuiet, hHit]
  | 2, _ =>
    simp [Kernel.stateAt, Kernel.loop, Kernel.interact, unionMixWorld,
      unionMixRewardOnlyLearner, hQuiet]

private theorem unionMixReactivePerceiver_solves_inr {iface : Interface}
    (three : 3 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) (readCue : Percept iface → Fin 3)
    (hRead : ∀ c, readCue (cues c) = c) (c : Fin 3) :
    (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c))
      (unionMixReactivePerceiver three readCue) (0, false) 4).2 = true := by
  simp [Kernel.stateAt, Kernel.loop, Kernel.interact, unionMixWorld,
    unionMixReactivePerceiver, hRead c]

private theorem unionMix_inl_state3 {iface : Interface} (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) (s : Fin 3) (agent : Kernel.Agent iface) :
    Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s)) agent (0, false) 3 = (3, false) := by
  have h1 : (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s))
      agent (0, false) 1).1 = 1 := rfl
  have h2 : (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s))
      agent (0, false) 2).1 = 2 := by
    set st1 := Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s)) agent (0, false) 1
    set act1 := Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inl s)) agent (0, false) 1
    change ((unionMixWorld quiet hit cues (Sum.inl s)).step st1 act1).1 = 2
    dsimp only [unionMixWorld]
    rw [h1]
    simp
  set st2 := Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s)) agent (0, false) 2
  set act2 := Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inl s)) agent (0, false) 2
  change (unionMixWorld quiet hit cues (Sum.inl s)).step st2 act2 = (3, false)
  dsimp only [unionMixWorld]
  rw [h2]
  simp

private theorem unionMix_inr_state_le3 {iface : Interface} (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) (c : Fin 3) (agent : Kernel.Agent iface) :
    Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) agent (0, false) 0 = (0, false) ∧
    Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) agent (0, false) 1 = (1, false) ∧
    Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) agent (0, false) 2 = (2, false) ∧
    Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) agent (0, false) 3 = (3, false) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

private theorem fin3_miss_sum_ge_two (a : ℕ) :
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

private theorem unionMix_frozen0_sum_ge_two {iface : Interface} (quiet hit : Percept iface)
    (cues : Fin 3 → Percept iface) (rival : Kernel.Agent iface)
    (frozen : FreezesWithRecentWindowOnClass (unionMixClass quiet hit cues) rival 0 0) :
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
    have hEq := (frozen (Sum.inl ⟨0, by decide⟩)).actionAt_eq_of_recent_eq
      (w₂ := unionMixWorld quiet hit cues (Sum.inl s)) (s₂ := (0, false))
      (later := 3) rfl fun k hle hwin => by
        have hk3 : k = 3 := by omega
        subst hk3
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
    change ((unionMixWorld quiet hit cues (Sum.inl s)).step
      (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inl s)) rival (0, false) 3)
      (Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inl s)) rival (0, false) 3)).2 = _
    rw [unionMix_inl_state3, hActEq s]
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
    | _ + 4 => omega
  have hEval : ∀ c : Fin 3,
      (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) rival (0, false) 4).2 =
        decide ((Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inr ⟨0, by decide⟩))
          shadow (0, false) 3).val = c.val) := by
    intro c
    have hT := (hTrace (Sum.inr c) 4).1
    dsimp only [unionMixClass] at hT
    rw [hT]
    change ((unionMixWorld quiet hit cues (Sum.inr c)).step
      (Kernel.stateAt (unionMixWorld quiet hit cues (Sum.inr c)) shadow (0, false) 3)
      (Kernel.actionAt (unionMixWorld quiet hit cues (Sum.inr c)) shadow (0, false) 3)).2 = _
    rw [(unionMix_inr_state_le3 quiet hit cues c shadow).2.2.2, hActEq c]
    rfl
  rw [hEval ⟨0, by decide⟩, hEval ⟨1, by decide⟩, hEval ⟨2, by decide⟩]
  exact fin3_miss_sum_ge_two _

private theorem three_le_half_sum_impossible {a b c : ℚ}
    (hGe : (2 : ℚ) ≤ a + b + c)
    (ha : a ≤ (1 : ℚ) / 2) (hb : b ≤ (1 : ℚ) / 2) (hc : c ≤ (1 : ℚ) / 2) : False := by
  have hSum : a + b + c ≤ (1 : ℚ) / 2 + (1 : ℚ) / 2 + (1 : ℚ) / 2 :=
    add_le_add (add_le_add ha hb) hc
  exact not_lt_of_ge (le_trans hGe hSum) three_halves_lt_two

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
        (∀ s ∈ rivalDist.support, FreezesWithRecentWindowOnClass family (rival.agent s) 0 0) →
        ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival) ∧
      ∀ (Within : Kernel.Agent iface → Prop) (scope : Frame2Scope)
        (publicSolvers : PublicSolverClass iface Within)
        (constituents : UncomposedConstituents iface)
        (naiveWiring : SoundNaiveWiring iface Within constituents),
        ¬ StochasticExpectedRegretResult scope family spec Within 0 4 0 true
          publicSolvers constituents naiveWiring coinFlip := by
  let family := unionMixClass quiet hit cues
  let spec : ExpectedRegretSpec Bool iface family :=
    { dist := uniformBoolDist
      regret := fun _ _ tr => if (tr 4).1.2 then 0 else 1
      regretNonneg := fun _ _ tr => by cases (tr 4).1.2 <;> [exact zero_le_one; exact le_rfl]
      minHorizon := 4
      withinHorizon := fun _ h hMin tr₁ tr₂ hEq => by rw [hEq 4 hMin]
      bound := fun _ => (1 : ℚ) / 2
      sameWorld := fun first second hw _ _ _ => by
        have hEq := unionMix_index_eq three quiet hit cues hw
        subst hEq
        rfl }
  let coinFlip : SeededAgent Bool iface :=
    ⟨fun b => if b then unionMixReactivePerceiver three readCue
      else unionMixRewardOnlyLearner three rewardHit⟩
  have hMeets : MeetsExpectedRegret (spec.upTo 4) coinFlip := by
    rw [meetsExpectedRegret_upTo_iff]
    intro idx h hMin hLe
    have hEq4 : h = 4 := Nat.le_antisymm hLe hMin
    subst hEq4
    change uniformBoolDist.expect (fun b =>
      if (Kernel.stateAt (unionMixWorld quiet hit cues idx) (coinFlip.agent b) (0, false) 4).2
      then (0 : ℚ) else 1) ≤ (1 : ℚ) / 2
    rw [uniformBoolDist_expect]
    cases idx with
    | inl s =>
      have hWin := unionMixRewardOnlyLearner_solves_inl three quiet hit cues rewardHit
        hQuiet hHit s
      simp only [coinFlip, Bool.false_eq_true, ↓reduceIte, hWin]
      exact half_zero_plus_half_bool_le _
    | inr c =>
      have hWin := unionMixReactivePerceiver_solves_inr three quiet hit cues readCue hRead c
      simp only [coinFlip, ↓reduceIte, Bool.false_eq_true, hWin]
      exact half_bool_plus_half_zero_le _
  have hFrozFail : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededAgent RivalSeed iface),
      (∀ s ∈ rivalDist.support, FreezesWithRecentWindowOnClass family (rival.agent s) 0 0) →
      ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival := by
    intro RivalSeed rivalDist rival hFroz hMet
    rw [meetsExpectedRegret_upTo_iff] at hMet
    have h0 := hMet (Sum.inl ⟨0, by decide⟩) 4 le_rfl le_rfl
    have h1 := hMet (Sum.inl ⟨1, by decide⟩) 4 le_rfl le_rfl
    have h2 := hMet (Sum.inl ⟨2, by decide⟩) 4 le_rfl le_rfl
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
        unionMix_frozen0_sum_ge_two quiet hit cues (rival.agent s) (hFroz s hs)
    exact three_le_half_sum_impossible hSumGe h0 h1 h2
  have hRewFail : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededAgent RivalSeed iface),
      (∀ s ∈ rivalDist.support, IsRewardOnly family (rival.agent s)) →
      ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival := by
    intro RivalSeed rivalDist rival hBlind hMet
    rw [meetsExpectedRegret_upTo_iff] at hMet
    have h0 := hMet (Sum.inr ⟨0, by decide⟩) 4 le_rfl le_rfl
    have h1 := hMet (Sum.inr ⟨1, by decide⟩) 4 le_rfl le_rfl
    have h2 := hMet (Sum.inr ⟨2, by decide⟩) 4 le_rfl le_rfl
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
  refine ⟨family, spec, coinFlip, hMeets,
    fun _ d r hFree =>
      hFrozFail _ d r fun s hs => (hFree s hs).freezesWithRecentWindowOnClass family 0 0,
    fun _ d r hReact =>
      hFrozFail _ d r fun s hs => (hReact s hs).freezesWithRecentWindowOnClass family 0 0,
    hRewFail,
    hFrozFail,
    fun Within scope publicSolvers constituents naiveWiring res => ?_⟩
  refine res.refuses_unionRivalMixture ?_
  intro b _
  cases b
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,
      unionMixRewardOnlyLearner_isRewardOnly three rewardHit family⟩))
  · exact Or.inr (Or.inl (unionMixReactivePerceiver_isReactive three readCue))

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
        (∀ s ∈ rivalDist.support, FreezesWithRecentWindowOnClass family (rival.agent s) 0 0) →
        ¬ MeetsHighProb (spec.withDist rivalDist) rival) ∧
      ∀ (Within : Kernel.Agent iface → Prop) (scope : Frame2Scope)
        (publicSolvers : PublicSolverClass iface Within)
        (constituents : UncomposedConstituents iface)
        (naiveWiring : SoundNaiveWiring iface Within constituents),
        ¬ StochasticHighProbResult scope family spec Within 0 0 true
          publicSolvers constituents naiveWiring coinFlip := by
  let family := unionMixClass quiet hit cues
  let spec : HighProbSpec Bool iface family :=
    { dist := uniformBoolDist
      horizon := 4
      failBound := (1 : ℚ) / 2
      failBoundPos := half_bounds.1
      failBoundLtOne := half_bounds.2
      Goal := fun _ tr => (tr 4).1.2 = true
      withinHorizon := fun _ tr₁ tr₂ hEq h => by rw [← hEq 4 le_rfl]; exact h
      sameWorld := fun first second hw _ _ h => by
        have hEq := unionMix_index_eq three quiet hit cues hw
        subst hEq
        exact h }
  let coinFlip : SeededAgent Bool iface :=
    ⟨fun b => if b then unionMixReactivePerceiver three readCue
      else unionMixRewardOnlyLearner three rewardHit⟩
  have hIndEq : ∀ (b : Bool),
      (letI := Classical.propDecidable
       if ¬ b = true then (1 : ℚ) else 0) = if b then 0 else 1 := by
    intro b
    cases b <;> simp
  have hMeets : MeetsHighProb spec coinFlip := by
    intro idx
    change uniformBoolDist.failProb (fun b =>
      ¬ (Kernel.stateAt (unionMixWorld quiet hit cues idx)
          (coinFlip.agent b) (0, false) 4).2 = true) ≤ (1 : ℚ) / 2
    rw [uniformBoolDist.failProb_eq_expect_indicator, uniformBoolDist_expect]
    simp only [hIndEq]
    cases idx with
    | inl s =>
      have hWin := unionMixRewardOnlyLearner_solves_inl three quiet hit cues rewardHit
        hQuiet hHit s
      simp only [coinFlip, Bool.false_eq_true, ↓reduceIte, hWin]
      exact half_zero_plus_half_bool_le _
    | inr c =>
      have hWin := unionMixReactivePerceiver_solves_inr three quiet hit cues readCue hRead c
      simp only [coinFlip, ↓reduceIte, Bool.false_eq_true, hWin]
      exact half_bool_plus_half_zero_le _
  have hFrozFail : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededAgent RivalSeed iface),
      (∀ s ∈ rivalDist.support, FreezesWithRecentWindowOnClass family (rival.agent s) 0 0) →
      ¬ MeetsHighProb (spec.withDist rivalDist) rival := by
    intro RivalSeed rivalDist rival hFroz hMet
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
      simp only [hIndEq]
      exact unionMix_frozen0_sum_ge_two quiet hit cues (rival.agent s) (hFroz s hs)
    exact three_le_half_sum_impossible hSumGe h0 h1 h2
  have hRewFail : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededAgent RivalSeed iface),
      (∀ s ∈ rivalDist.support, IsRewardOnly family (rival.agent s)) →
      ¬ MeetsHighProb (spec.withDist rivalDist) rival := by
    intro RivalSeed rivalDist rival hBlind hMet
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
      simp only [hIndEq]
      exact unionMix_rewardOnly_sum_ge_two quiet hit cues hCueFeedback (rival.agent s)
        (hBlind s hs)
    exact three_le_half_sum_impossible hSumGe h0 h1 h2
  refine ⟨family, spec, coinFlip, hMeets,
    fun _ d r hFree =>
      hFrozFail _ d r fun s hs => (hFree s hs).freezesWithRecentWindowOnClass family 0 0,
    fun _ d r hReact =>
      hFrozFail _ d r fun s hs => (hReact s hs).freezesWithRecentWindowOnClass family 0 0,
    hRewFail,
    hFrozFail,
    fun Within scope publicSolvers constituents naiveWiring res => ?_⟩
  refine res.refuses_unionRivalMixture ?_
  intro b _
  cases b
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,
      unionMixRewardOnlyLearner_isRewardOnly three rewardHit family⟩))
  · exact Or.inr (Or.inl (unionMixReactivePerceiver_isReactive three readCue))

private def polyUnionPiface : PolyInterface where
  maxActions := ⟨3, by decide⟩
  maxTokens := 1
  maxScalars := 0
  signalCount := 0

private def polyUnionPercept (tok : Features.SensorWord) (rew : Binary32) :
    PolyPercept polyUnionPiface where
  obs := ⟨[tok], le_rfl, #v[], #v[]⟩
  available := ActionMask.all polyUnionPiface.maxActions
  reward := rew
  signals := #v[]

private def polyUnionQuiet : PolyPercept polyUnionPiface :=
  polyUnionPercept ⟨0, 0⟩ .zero

private def polyUnionHit : PolyPercept polyUnionPiface :=
  polyUnionPercept ⟨0, 0⟩ .one

private def polyUnionCue (c : Fin 3) : PolyPercept polyUnionPiface :=
  polyUnionPercept ⟨0, c.val.toUInt64⟩ .zero

private def polyUnionWorld (idx : Fin 3 ⊕ Fin 3) : PolyWorld polyUnionPiface where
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
    | Sum.inl _ => if st.2 then polyUnionHit else polyUnionQuiet
    | Sum.inr c => if st.1 = 3 then polyUnionCue c else polyUnionQuiet

private def polyUnionClass : PolyWorldClass polyUnionPiface where
  Index := Fin 3 ⊕ Fin 3
  world := polyUnionWorld
  start _ := (0, false)

private theorem polyUnion_index_eq {first second : Fin 3 ⊕ Fin 3}
    (hw : polyUnionWorld first = polyUnionWorld second) : first = second := by
  have hStep : (polyUnionWorld first).step = (polyUnionWorld second).step :=
    eq_of_heq (polyWorld_step_heq_f2 hw)
  cases first with
  | inl s1 =>
    cases second with
    | inl s2 =>
      have hEval := congrFun (congrFun hStep (0, false)) s1
      have hEq : s1.val = s2.val := by simpa [polyUnionWorld] using hEval
      exact congrArg Sum.inl (Fin.ext hEq)
    | inr c2 =>
      have hEval := congrFun (congrFun hStep (0, false)) s1
      simp [polyUnionWorld] at hEval
  | inr c1 =>
    cases second with
    | inl s2 =>
      have hEval := congrFun (congrFun hStep (0, false)) s2
      simp [polyUnionWorld] at hEval
    | inr c2 =>
      have hEval := congrFun (congrFun hStep (3, false)) c1
      have hEq : c1.val = c2.val := by simpa [polyUnionWorld] using hEval
      exact congrArg Sum.inr (Fin.ext hEq)

private def polyUnionChoose (p : PolyPercept polyUnionPiface) (a : PolyAction polyUnionPiface) :
    PolyAction polyUnionPiface :=
  if p.available.allowed[a] = true then a else p.available.firstLegal

private theorem polyUnionChoose_legal (p : PolyPercept polyUnionPiface)
    (a : PolyAction polyUnionPiface) :
    PolyAction.Legal p.available (polyUnionChoose p a) := by
  dsimp only [polyUnionChoose, PolyAction.Legal]
  split
  · rename_i h; exact h
  · exact p.available.firstLegal_allowed

private theorem polyUnionChoose_all (a : PolyAction polyUnionPiface) (tok : Features.SensorWord)
    (rew : Binary32) :
    polyUnionChoose (polyUnionPercept tok rew) a = a := by
  dsimp only [polyUnionChoose, polyUnionPercept]
  have hAll : (ActionMask.all polyUnionPiface.maxActions).allowed[a] = true :=
    ActionMask.all_legal a
  simp [hAll]

private def polyUnionRewardOnlyLearner : PolyAgent polyUnionPiface where
  Memory := Fin 4 × Fin 3
  initial := (⟨0, by decide⟩, ⟨2, by decide⟩)
  act mem p :=
    match mem.1.val with
    | 0 => (polyUnionChoose p ⟨0, by decide⟩, (⟨1, by decide⟩, ⟨2, by decide⟩))
    | 1 =>
      (polyUnionChoose p ⟨1, by decide⟩,
        (⟨2, by decide⟩, if p.reward == .one then ⟨0, by decide⟩ else ⟨2, by decide⟩))
    | 2 =>
      let tgt : Fin 3 :=
        if mem.2.val = 0 then ⟨0, by decide⟩
        else if p.reward == .one then ⟨1, by decide⟩
        else ⟨2, by decide⟩
      (polyUnionChoose p ⟨0, by decide⟩, (⟨3, by decide⟩, tgt))
    | _ => (polyUnionChoose p mem.2, mem)
  legal mem p := by
    dsimp only
    split <;> exact polyUnionChoose_legal p _

private theorem polyUnionRewardOnlyLearner_runsAsRewardOnly :
    PolyRunsAsRewardOnly polyUnionClass polyUnionRewardOnlyLearner := by
  refine polySignalOnly_runsAsRewardOnly fun mem p₁ p₂ hRew hAvail _ => ?_
  dsimp only [polyUnionRewardOnlyLearner, polyUnionChoose]
  split <;> simp [hRew, hAvail]

private def polyUnionReadCue (p : PolyPercept polyUnionPiface) : Fin 3 :=
  match p.obs.tokens with
  | w :: _ =>
    if w.value == 1 then ⟨1, by decide⟩
    else if w.value == 2 then ⟨2, by decide⟩
    else ⟨0, by decide⟩
  | [] => ⟨0, by decide⟩

private def polyUnionReactivePerceiver : PolyAgent polyUnionPiface where
  Memory := Unit
  initial := ()
  act _ p := (polyUnionChoose p (polyUnionReadCue p), ())
  legal _ p := polyUnionChoose_legal p _

private theorem polyUnionReactivePerceiver_isReactive :
    PolyReactive polyUnionReactivePerceiver :=
  ⟨fun p => polyUnionChoose p (polyUnionReadCue p), fun _ _ => rfl⟩

private theorem polyUnionRewardOnlyLearner_solves_inl (s : Fin 3) :
    (PolyKernel.stateAt (polyUnionWorld (Sum.inl s))
      polyUnionRewardOnlyLearner (0, false) 4).2 = true := by
  have hCases : s = 0 ∨ s = 1 ∨ s = 2 := by
    rcases s with ⟨sv, hs⟩
    match sv, hs with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr rfl)
  rcases hCases with rfl | rfl | rfl <;> decide

private theorem polyUnionReactivePerceiver_solves_inr (c : Fin 3) :
    (PolyKernel.stateAt (polyUnionWorld (Sum.inr c))
      polyUnionReactivePerceiver (0, false) 4).2 = true := by
  have hCases : c = 0 ∨ c = 1 ∨ c = 2 := by
    rcases c with ⟨cv, hc⟩
    match cv, hc with
    | 0, _ => exact Or.inl rfl
    | 1, _ => exact Or.inr (Or.inl rfl)
    | 2, _ => exact Or.inr (Or.inr rfl)
  rcases hCases with rfl | rfl | rfl <;> decide

private theorem polyUnion_inl_state3 (s : Fin 3) (agent : PolyAgent polyUnionPiface) :
    PolyKernel.stateAt (polyUnionWorld (Sum.inl s)) agent (0, false) 3 = (3, false) := by
  have h1 : (PolyKernel.stateAt (polyUnionWorld (Sum.inl s)) agent (0, false) 1).1 = 1 := rfl
  have h2 : (PolyKernel.stateAt (polyUnionWorld (Sum.inl s)) agent (0, false) 2).1 = 2 := by
    set st1 := PolyKernel.stateAt (polyUnionWorld (Sum.inl s)) agent (0, false) 1
    set act1 := PolyKernel.actionAt (polyUnionWorld (Sum.inl s)) agent (0, false) 1
    change ((polyUnionWorld (Sum.inl s)).step st1 act1).1 = 2
    dsimp only [polyUnionWorld]
    rw [h1]
    simp
  set st2 := PolyKernel.stateAt (polyUnionWorld (Sum.inl s)) agent (0, false) 2
  set act2 := PolyKernel.actionAt (polyUnionWorld (Sum.inl s)) agent (0, false) 2
  change (polyUnionWorld (Sum.inl s)).step st2 act2 = (3, false)
  dsimp only [polyUnionWorld]
  rw [h2]
  simp

private theorem polyUnion_frozen0_sum_ge_two (rival : PolyAgent polyUnionPiface)
    (frozen : PolyFreezesWithWindowOnClass polyUnionClass rival 0 0) :
    (2 : ℚ) ≤
      (if (PolyKernel.stateAt (polyUnionWorld (Sum.inl ⟨0, by decide⟩))
          rival (0, false) 4).2 then (0 : ℚ) else 1) +
      (if (PolyKernel.stateAt (polyUnionWorld (Sum.inl ⟨1, by decide⟩))
          rival (0, false) 4).2 then (0 : ℚ) else 1) +
      (if (PolyKernel.stateAt (polyUnionWorld (Sum.inl ⟨2, by decide⟩))
          rival (0, false) 4).2 then (0 : ℚ) else 1) := by
  have hActEq : ∀ s : Fin 3,
      PolyKernel.actionAt (polyUnionWorld (Sum.inl s)) rival (0, false) 3 =
        PolyKernel.actionAt (polyUnionWorld (Sum.inl ⟨0, by decide⟩)) rival (0, false) 3 := by
    intro s
    have hEq := (frozen (Sum.inl ⟨0, by decide⟩)).actionAt_eq_of_recent_eq
      (w₂ := polyUnionWorld (Sum.inl s)) (s₂ := (0, false))
      (later := 3) rfl fun k hle hwin => by
        have hk3 : k = 3 := by omega
        subst hk3
        unfold PolyKernel.perceptAt
        dsimp only [polyUnionClass]
        rw [polyUnion_inl_state3, polyUnion_inl_state3]
        rfl
    exact hEq.symm
  have hEval : ∀ s : Fin 3,
      (PolyKernel.stateAt (polyUnionWorld (Sum.inl s)) rival (0, false) 4).2 =
        decide ((PolyKernel.actionAt (polyUnionWorld (Sum.inl ⟨0, by decide⟩))
          rival (0, false) 3).val = s.val) := by
    intro s
    change ((polyUnionWorld (Sum.inl s)).step
      (PolyKernel.stateAt (polyUnionWorld (Sum.inl s)) rival (0, false) 3)
      (PolyKernel.actionAt (polyUnionWorld (Sum.inl s)) rival (0, false) 3)).2 = _
    rw [polyUnion_inl_state3, hActEq s]
    rfl
  rw [hEval ⟨0, by decide⟩, hEval ⟨1, by decide⟩, hEval ⟨2, by decide⟩]
  exact fin3_miss_sum_ge_two _

private theorem polyUnion_rewardOnly_sum_ge_two (rival : PolyAgent polyUnionPiface)
    (blind : PolyRunsAsRewardOnly polyUnionClass rival) :
    (2 : ℚ) ≤
      (if (PolyKernel.stateAt (polyUnionWorld (Sum.inr ⟨0, by decide⟩))
          rival (0, false) 4).2 then (0 : ℚ) else 1) +
      (if (PolyKernel.stateAt (polyUnionWorld (Sum.inr ⟨1, by decide⟩))
          rival (0, false) 4).2 then (0 : ℚ) else 1) +
      (if (PolyKernel.stateAt (polyUnionWorld (Sum.inr ⟨2, by decide⟩))
          rival (0, false) 4).2 then (0 : ℚ) else 1) := by
  obtain ⟨shadow, hDriven, hTrace⟩ := blind
  have hActEq : ∀ c : Fin 3,
      PolyKernel.actionAt (polyUnionWorld (Sum.inr c)) shadow (0, false) 3 =
        PolyKernel.actionAt (polyUnionWorld (Sum.inr ⟨0, by decide⟩)) shadow (0, false) 3 := by
    intro c
    rw [PolyKernel.actionAt_response (polyUnionWorld (Sum.inr c)) shadow (0, false) 3,
      PolyKernel.actionAt_response (polyUnionWorld (Sum.inr ⟨0, by decide⟩))
        shadow (0, false) 3]
    refine hDriven _ _ 3 fun k hk => ?_
    match k with
    | 0 => exact ⟨rfl, rfl, rfl⟩
    | 1 => exact ⟨rfl, rfl, rfl⟩
    | 2 => exact ⟨rfl, rfl, rfl⟩
    | 3 => exact ⟨rfl, rfl, rfl⟩
    | _ + 4 => omega
  have hEval : ∀ c : Fin 3,
      (PolyKernel.stateAt (polyUnionWorld (Sum.inr c)) rival (0, false) 4).2 =
        decide ((PolyKernel.actionAt (polyUnionWorld (Sum.inr ⟨0, by decide⟩))
          shadow (0, false) 3).val = c.val) := by
    intro c
    have hT := (hTrace (Sum.inr c) 4).1
    dsimp only [polyUnionClass] at hT
    rw [hT]
    change ((polyUnionWorld (Sum.inr c)).step (3, false)
      (PolyKernel.actionAt (polyUnionWorld (Sum.inr c)) shadow (0, false) 3)).2 = _
    rw [hActEq c]
    rfl
  rw [hEval ⟨0, by decide⟩, hEval ⟨1, by decide⟩, hEval ⟨2, by decide⟩]
  exact fin3_miss_sum_ge_two _

theorem polyUnionRivalMix_refuted_by_expectedRegret :
    ∃ (piface : PolyInterface) (family : PolyWorldClass piface)
      (spec : PolyExpectedRegretSpec Bool piface family)
      (coinFlip : SeededPolyAgent Bool piface),
      PolyMeetsExpectedRegret (spec.upTo 4) coinFlip ∧
      (∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
          (rival : SeededPolyAgent RivalSeed piface),
        (∀ s ∈ rivalDist.support, PolyExperienceFree (rival.agent s)) →
        ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival) ∧
      (∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
          (rival : SeededPolyAgent RivalSeed piface),
        (∀ s ∈ rivalDist.support, PolyReactive (rival.agent s)) →
        ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival) ∧
      (∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
          (rival : SeededPolyAgent RivalSeed piface),
        (∀ s ∈ rivalDist.support, PolyRunsAsRewardOnly family (rival.agent s)) →
        ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival) ∧
      (∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
          (rival : SeededPolyAgent RivalSeed piface),
        (∀ s ∈ rivalDist.support, PolyFreezesWithWindowOnClass family (rival.agent s) 0 0) →
        ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival) ∧
      ∀ (Within : PolyAgent piface → Prop) (scope : Frame2Scope)
        (publicSolvers : PolyPublicSolverClass piface Within)
        (constituents : PolyUncomposedConstituents piface)
        (naiveWiring : PolySoundNaiveWiring piface Within constituents),
        ¬ PolyExpectedRegretResult scope family spec Within 0 4 0 true
          publicSolvers constituents naiveWiring coinFlip := by
  let spec : PolyExpectedRegretSpec Bool polyUnionPiface polyUnionClass :=
    { dist := uniformBoolDist
      regret := fun _ _ tr => if (tr 4).1.2 then 0 else 1
      regretNonneg := fun _ _ tr => by cases (tr 4).1.2 <;> [exact zero_le_one; exact le_rfl]
      minHorizon := 4
      withinHorizon := fun _ h hMin tr₁ tr₂ hEq => by rw [hEq 4 hMin]
      bound := fun _ => (1 : ℚ) / 2
      sameWorld := fun first second hw _ _ _ => by
        have hEq := polyUnion_index_eq hw
        subst hEq
        rfl }
  let coinFlip : SeededPolyAgent Bool polyUnionPiface :=
    ⟨fun b => if b then polyUnionReactivePerceiver else polyUnionRewardOnlyLearner⟩
  have hMeets : PolyMeetsExpectedRegret (spec.upTo 4) coinFlip := by
    rw [polyMeetsExpectedRegret_upTo_iff]
    intro idx h hMin hLe
    have hEq4 : h = 4 := Nat.le_antisymm hLe hMin
    subst hEq4
    change uniformBoolDist.expect (fun b =>
      if (PolyKernel.stateAt (polyUnionWorld idx) (coinFlip.agent b) (0, false) 4).2
      then (0 : ℚ) else 1) ≤ (1 : ℚ) / 2
    rw [uniformBoolDist_expect]
    cases idx with
    | inl s =>
      have hWin := polyUnionRewardOnlyLearner_solves_inl s
      simp only [coinFlip, Bool.false_eq_true, ↓reduceIte, hWin]
      exact half_zero_plus_half_bool_le _
    | inr c =>
      have hWin := polyUnionReactivePerceiver_solves_inr c
      simp only [coinFlip, ↓reduceIte, Bool.false_eq_true, hWin]
      exact half_bool_plus_half_zero_le _
  have hFrozFail : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededPolyAgent RivalSeed polyUnionPiface),
      (∀ s ∈ rivalDist.support, PolyFreezesWithWindowOnClass polyUnionClass (rival.agent s) 0 0) →
      ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival := by
    intro RivalSeed rivalDist rival hFroz hMet
    rw [polyMeetsExpectedRegret_upTo_iff] at hMet
    have h0 := hMet (Sum.inl ⟨0, by decide⟩) 4 le_rfl le_rfl
    have h1 := hMet (Sum.inl ⟨1, by decide⟩) 4 le_rfl le_rfl
    have h2 := hMet (Sum.inl ⟨2, by decide⟩) 4 le_rfl le_rfl
    have hSumGe : (2 : ℚ) ≤
        rivalDist.expect (fun s =>
          if (PolyKernel.stateAt (polyUnionWorld (Sum.inl ⟨0, by decide⟩))
            (rival.agent s) (0, false) 4).2 then (0 : ℚ) else 1) +
        rivalDist.expect (fun s =>
          if (PolyKernel.stateAt (polyUnionWorld (Sum.inl ⟨1, by decide⟩))
            (rival.agent s) (0, false) 4).2 then (0 : ℚ) else 1) +
        rivalDist.expect (fun s =>
          if (PolyKernel.stateAt (polyUnionWorld (Sum.inl ⟨2, by decide⟩))
            (rival.agent s) (0, false) 4).2 then (0 : ℚ) else 1) := by
      rw [← rivalDist.expect_add, ← rivalDist.expect_add, ← rivalDist.expect_const (2 : ℚ)]
      exact rivalDist.expect_mono fun s hs =>
        polyUnion_frozen0_sum_ge_two (rival.agent s) (hFroz s hs)
    exact three_le_half_sum_impossible hSumGe h0 h1 h2
  have hRewFail : ∀ (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
      (rival : SeededPolyAgent RivalSeed polyUnionPiface),
      (∀ s ∈ rivalDist.support, PolyRunsAsRewardOnly polyUnionClass (rival.agent s)) →
      ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo 4) rival := by
    intro RivalSeed rivalDist rival hBlind hMet
    rw [polyMeetsExpectedRegret_upTo_iff] at hMet
    have h0 := hMet (Sum.inr ⟨0, by decide⟩) 4 le_rfl le_rfl
    have h1 := hMet (Sum.inr ⟨1, by decide⟩) 4 le_rfl le_rfl
    have h2 := hMet (Sum.inr ⟨2, by decide⟩) 4 le_rfl le_rfl
    have hSumGe : (2 : ℚ) ≤
        rivalDist.expect (fun s =>
          if (PolyKernel.stateAt (polyUnionWorld (Sum.inr ⟨0, by decide⟩))
            (rival.agent s) (0, false) 4).2 then (0 : ℚ) else 1) +
        rivalDist.expect (fun s =>
          if (PolyKernel.stateAt (polyUnionWorld (Sum.inr ⟨1, by decide⟩))
            (rival.agent s) (0, false) 4).2 then (0 : ℚ) else 1) +
        rivalDist.expect (fun s =>
          if (PolyKernel.stateAt (polyUnionWorld (Sum.inr ⟨2, by decide⟩))
            (rival.agent s) (0, false) 4).2 then (0 : ℚ) else 1) := by
      rw [← rivalDist.expect_add, ← rivalDist.expect_add, ← rivalDist.expect_const (2 : ℚ)]
      exact rivalDist.expect_mono fun s hs =>
        polyUnion_rewardOnly_sum_ge_two (rival.agent s) (hBlind s hs)
    exact three_le_half_sum_impossible hSumGe h0 h1 h2
  refine ⟨polyUnionPiface, polyUnionClass, spec, coinFlip, hMeets,
    fun _ d r hFree =>
      hFrozFail _ d r fun s hs => (hFree s hs).freezesWithWindowOnClass polyUnionClass 0 0,
    fun _ d r hReact =>
      hFrozFail _ d r fun s hs => (hReact s hs).freezesWithWindowOnClass polyUnionClass 0 0,
    hRewFail,
    hFrozFail,
    fun Within scope publicSolvers constituents naiveWiring res => ?_⟩
  refine res.refuses_unionRivalMixture ?_
  intro b _
  cases b
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, polyUnionRewardOnlyLearner_runsAsRewardOnly⟩))
  · exact Or.inr (Or.inl polyUnionReactivePerceiver_isReactive)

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

private theorem additive_bound_on_max_ge_one (b0 b1 : Bool) (f0 f1 : Bool → ℚ)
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

private theorem conjunctive_failProb_on_disj_ge_half (b0 b1 : Bool) (G0 G1 : Bool → Prop)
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
  have hEval := congrFun (congrFun hStep (false, false, false)) ⟨3, by omega⟩
  simp [jointChanWorld] at hEval
  rcases first with ⟨f0, f1⟩
  rcases second with ⟨s0, s1⟩
  cases f0 <;> cases s0 <;> cases f1 <;> cases s1 <;> simp at hEval ⊢

private def jointChanConstAgent {iface : Interface} (four : 4 ≤ iface.actions.word.toNat)
    (b0 b1 : Bool) : Kernel.Agent iface where
  Memory := Unit
  initial := ()
  act _ _ := (⟨(if b0 then 2 else 0) + (if b1 then 1 else 0), by
    cases b0 <;> cases b1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩, ())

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
  ⟨(if acts 0 then 2 else 0) + (if acts 1 then 1 else 0), by
    cases acts 0 <;> cases acts 1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩

private theorem rawBits_div2 (b0 b1 : Bool) :
    decide (((if b0 then 2 else 0) + (if b1 then 1 else 0)) / 2 = 1) = b0 := by
  cases b0 <;> cases b1 <;> decide

private theorem rawBits_mod2 (b0 b1 : Bool) :
    decide (((if b0 then 2 else 0) + (if b1 then 1 else 0)) % 2 = 1) = b1 := by
  cases b0 <;> cases b1 <;> decide

private theorem jointChan_actProj_combine {iface : Interface} (four : 4 ≤ iface.actions.word.toNat)
    (j : Fin 2) (acts : Fin 2 → Bool) :
    jointChanActProj j (jointChanCombine four acts) = acts j := by
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ => exact rawBits_div2 (acts 0) (acts 1)
  | 1, _ => exact rawBits_mod2 (acts 0) (acts 1)

private def jointChanStateProj (j : Fin 2) (_ : Bool × Bool) (s : Bool × Bool × Bool) : Bool :=
  if j.val = 0 then s.2.1 else s.2.2

theorem expectedRegret_max_factorized_not_additive {iface : Interface}
    (four : 4 ≤ iface.actions.word.toNat) (quiet : Percept iface) :
    ∃ (family : WorldClass iface) (spec : ExpectedRegretSpec (Bool × Bool) iface family)
      (constituents : UncomposedConstituents iface),
      ¬ ExpectedRegretNonFactorizedOver spec 1 constituents ∧
      ∀ (b0 b1 : Bool) (f0 f1 : Bool → ℚ),
        (∀ s0 s1 : Bool, (if s0 = b0 ∧ s1 = b1 then (0 : ℚ) else 1) ≤ f0 s0 + f1 s1) →
        (1 : ℚ) ≤ uniformBoolPairDist.expect (fun p => f0 p.1 + f1 p.2) := by
  let family := jointChanClass quiet
  let spec : ExpectedRegretSpec (Bool × Bool) iface family :=
    { dist := uniformBoolPairDist
      regret := fun _ _ tr => if (tr 1).1.2.1 ∧ (tr 1).1.2.2 then 0 else 1
      regretNonneg := fun _ _ tr => by
        by_cases h : (tr 1).1.2.1 ∧ (tr 1).1.2.2 <;> simp [h]
      minHorizon := 1
      withinHorizon := fun _ h hMin tr₁ tr₂ hEq => by rw [hEq 1 hMin]
      bound := fun _ => (3 : ℚ) / 4
      sameWorld := fun first second hw _ _ _ => by
        have hEq := jointChan_index_eq four quiet hw
        subst hEq
        rfl }
  let split : ExpectedRegretParallelChannelFactorization spec 1 (jointChanConstituents four) :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := fun j =>
        ⟨fun p => (jointChanConstituents four).agent (j, if j.val = 0 then p.1 else p.2)⟩
      memberMix := fun j p _ => ⟨(j, if j.val = 0 then p.1 else p.2), rfl⟩
      ActChan := fun _ => Bool
      actProj := jointChanActProj
      combine := jointChanCombine four
      actProj_combine := fun j acts => jointChan_actProj_combine four j acts
      StateChan := fun _ _ => Bool
      stateProj := jointChanStateProj
      stepChan := fun j idx _ a => decide (a = if j.val = 0 then idx.1 else idx.2)
      nonInterfering := fun j idx _ _ _ _ a => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun j _ _ _ _ m₁ m₂ _ _ _ _ _ _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => exact ⟨rfl, fun _ => trivial⟩
        | 1, _ => exact ⟨rfl, fun _ => trivial⟩
      jointRegret := fun _ _ ch =>
        if (ch 0).1 ⟨1, by decide⟩ ∧ (ch 1).1 ⟨1, by decide⟩ then 0 else 1
      regretLeJoint := fun _ _ _ _ _ _ => le_rfl
      jointExpectBound := fun idx h hMin hLe => by
        have hEq1 : h = 1 := Nat.le_antisymm hLe hMin
        subst hEq1
        rcases idx with ⟨b0, b1⟩
        rw [uniformBoolPairDist_expect]
        cases b0 <;> cases b1 <;>
          simp [family, jointChanClass, jointChanWorld, jointChanConstituents, jointChanConstAgent,
            jointChanStateProj, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact, spec,
            three_inv_four_eq] }
  exact ⟨family, spec, jointChanConstituents four,
    fun hNon => hNon (Bool × Bool) uniformBoolPairDist ⟨split⟩,
    fun b0 b1 f0 f1 hB => additive_bound_on_max_ge_one b0 b1 f0 f1 hB⟩

theorem highProb_disjunctive_factorized_not_conjunctive {iface : Interface}
    (four : 4 ≤ iface.actions.word.toNat) (quiet : Percept iface) :
    ∃ (family : WorldClass iface) (spec : HighProbSpec (Bool × Bool) iface family)
      (constituents : UncomposedConstituents iface),
      ¬ HighProbNonFactorizedOver spec constituents ∧
      ∀ (b0 b1 : Bool) (G0 G1 : Bool → Prop),
        (∀ s0 s1 : Bool, G0 s0 ∧ G1 s1 → (s0 = b0 ∨ s1 = b1)) →
        (1 : ℚ) / 2 ≤ uniformBoolPairDist.failProb (fun p => ¬ (G0 p.1 ∧ G1 p.2)) := by
  let family := jointChanClass quiet
  let spec : HighProbSpec (Bool × Bool) iface family :=
    { dist := uniformBoolPairDist
      horizon := 1
      failBound := (1 : ℚ) / 4
      failBoundPos := quarter_bounds.1
      failBoundLtOne := lt_trans quarter_bounds.2.1 half_bounds.2
      Goal := fun _ tr => (tr 1).1.2.1 = true ∨ (tr 1).1.2.2 = true
      withinHorizon := fun _ tr₁ tr₂ hEq h => by rw [← hEq 1 le_rfl]; exact h
      sameWorld := fun first second hw _ _ h => by
        have hEq := jointChan_index_eq four quiet hw
        subst hEq
        exact h }
  let split : HighProbParallelChannelFactorization spec (jointChanConstituents four) :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := fun j =>
        ⟨fun p => (jointChanConstituents four).agent (j, if j.val = 0 then p.1 else p.2)⟩
      memberMix := fun j p _ => ⟨(j, if j.val = 0 then p.1 else p.2), rfl⟩
      ActChan := fun _ => Bool
      actProj := jointChanActProj
      combine := jointChanCombine four
      actProj_combine := fun j acts => jointChan_actProj_combine four j acts
      StateChan := fun _ _ => Bool
      stateProj := jointChanStateProj
      stepChan := fun j idx _ a => decide (a = if j.val = 0 then idx.1 else idx.2)
      nonInterfering := fun j idx _ _ _ _ a => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun j _ _ _ _ m₁ m₂ _ _ _ _ _ _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => exact ⟨rfl, fun _ => trivial⟩
        | 1, _ => exact ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∨ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ _ _ hCh => hCh
      jointSmallFailure := fun idx => by
        rcases idx with ⟨b0, b1⟩
        rw [uniformBoolPairDist.failProb_eq_expect_indicator, uniformBoolPairDist_expect]
        cases b0 <;> cases b1 <;>
          simp [family, jointChanClass, jointChanWorld, jointChanConstituents, jointChanConstAgent,
            jointChanStateProj, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact, spec] }
  exact ⟨family, spec, jointChanConstituents four,
    fun hNon => hNon (Bool × Bool) uniformBoolPairDist ⟨split⟩,
    fun b0 b1 G0 G1 hImp => conjunctive_failProb_on_disj_ge_half b0 b1 G0 G1 hImp⟩

private def polyJointChanPiface : PolyInterface where
  maxActions := ⟨4, by decide⟩
  maxTokens := 0
  maxScalars := 0
  signalCount := 0

private def polyJointChanQuiet : PolyPercept polyJointChanPiface where
  obs := ⟨[], by decide, #v[], #v[]⟩
  available := ActionMask.all polyJointChanPiface.maxActions
  reward := .zero
  signals := #v[]

private def polyJointChanWorld (b : Bool × Bool) : PolyWorld polyJointChanPiface where
  State := Bool × Bool × Bool
  step _ a := (true, decide (decide (a.val / 2 = 1) = b.1), decide (decide (a.val % 2 = 1) = b.2))
  percept _ := polyJointChanQuiet

private def polyJointChanClass : PolyWorldClass polyJointChanPiface where
  Index := Bool × Bool
  world := polyJointChanWorld
  start _ := (false, false, false)

private theorem polyJointChan_index_eq {first second : Bool × Bool}
    (hw : polyJointChanWorld first = polyJointChanWorld second) : first = second := by
  have hStep : (polyJointChanWorld first).step = (polyJointChanWorld second).step :=
    eq_of_heq (polyWorld_step_heq_f2 hw)
  have hEval := congrFun (congrFun hStep (false, false, false)) ⟨3, by decide⟩
  simp [polyJointChanWorld] at hEval
  rcases first with ⟨f0, f1⟩
  rcases second with ⟨s0, s1⟩
  cases f0 <;> cases s0 <;> cases f1 <;> cases s1 <;> simp at hEval ⊢

private def polyJointChanRawAct (b0 b1 : Bool) : PolyAction polyJointChanPiface :=
  ⟨(if b0 then 2 else 0) + (if b1 then 1 else 0), by cases b0 <;> cases b1 <;> decide⟩

private def polyJointChanConstAgent (b0 b1 : Bool) : PolyAgent polyJointChanPiface where
  Memory := Unit
  initial := ()
  act _ p :=
    let desired := polyJointChanRawAct b0 b1
    (if p.available.allowed[desired] = true then desired else p.available.firstLegal, ())
  legal _ p := by
    dsimp only [PolyAction.Legal]
    split
    · rename_i h; exact h
    · exact p.available.firstLegal_allowed

private def polyJointChanConstituents : PolyUncomposedConstituents polyJointChanPiface where
  ConstituentId := Fin 2 × Bool
  agent id :=
    if id.1.val = 0 then polyJointChanConstAgent id.2 false
    else polyJointChanConstAgent false id.2

private def polyJointChanActProj (j : Fin 2) (a : PolyAction polyJointChanPiface) : Bool :=
  if j.val = 0 then decide (a.val / 2 = 1) else decide (a.val % 2 = 1)

private def polyJointChanCombine (mask : ActionMask polyJointChanPiface.maxActions)
    (acts : Fin 2 → Bool) : PolyAction polyJointChanPiface :=
  let desired := polyJointChanRawAct (acts 0) (acts 1)
  if mask.allowed[desired] = true then desired else mask.firstLegal

private theorem polyJointChan_combineLegal (mask : ActionMask polyJointChanPiface.maxActions)
    (acts : Fin 2 → Bool) :
    PolyAction.Legal mask (polyJointChanCombine mask acts) := by
  dsimp only [polyJointChanCombine, PolyAction.Legal]
  split
  · rename_i h; exact h
  · exact mask.firstLegal_allowed

private theorem polyJointChan_actProj_combine (j : Fin 2) (acts : Fin 2 → Bool) :
    polyJointChanActProj j
      (polyJointChanCombine (ActionMask.all polyJointChanPiface.maxActions) acts) = acts j := by
  have hAll : (ActionMask.all polyJointChanPiface.maxActions).allowed[
      polyJointChanRawAct (acts 0) (acts 1)] = true :=
    ActionMask.all_legal (polyJointChanRawAct (acts 0) (acts 1))
  dsimp only [polyJointChanCombine, polyJointChanActProj]
  simp only [hAll, ↓reduceIte]
  rcases j with ⟨jv, hj⟩
  match jv, hj with
  | 0, _ => exact rawBits_div2 (acts 0) (acts 1)
  | 1, _ => exact rawBits_mod2 (acts 0) (acts 1)

private theorem polyJointChan_const0_step1 (b0 b1 s0 : Bool) :
    jointChanStateProj 0 (b0, b1)
      (PolyKernel.stateAt (polyJointChanWorld (b0, b1))
        (polyJointChanConstAgent s0 false) (false, false, false) 1) = decide (s0 = b0) := by
  cases b0 <;> cases b1 <;> cases s0 <;> decide

private theorem polyJointChan_const1_step1 (b0 b1 s1 : Bool) :
    jointChanStateProj 1 (b0, b1)
      (PolyKernel.stateAt (polyJointChanWorld (b0, b1))
        (polyJointChanConstAgent false s1) (false, false, false) 1) = decide (s1 = b1) := by
  cases b0 <;> cases b1 <;> cases s1 <;> decide

theorem polyExpectedRegret_max_factorized_not_additive :
    ∃ (piface : PolyInterface) (family : PolyWorldClass piface)
      (spec : PolyExpectedRegretSpec (Bool × Bool) piface family)
      (constituents : PolyUncomposedConstituents piface),
      ¬ PolyExpectedRegretNonFactorizedOver spec 1 constituents ∧
      ∀ (b0 b1 : Bool) (f0 f1 : Bool → ℚ),
        (∀ s0 s1 : Bool, (if s0 = b0 ∧ s1 = b1 then (0 : ℚ) else 1) ≤ f0 s0 + f1 s1) →
        (1 : ℚ) ≤ uniformBoolPairDist.expect (fun p => f0 p.1 + f1 p.2) := by
  let spec : PolyExpectedRegretSpec (Bool × Bool) polyJointChanPiface polyJointChanClass :=
    { dist := uniformBoolPairDist
      regret := fun _ _ tr => if (tr 1).1.2.1 ∧ (tr 1).1.2.2 then 0 else 1
      regretNonneg := fun _ _ tr => by
        by_cases h : (tr 1).1.2.1 ∧ (tr 1).1.2.2 <;> simp [h]
      minHorizon := 1
      withinHorizon := fun _ h hMin tr₁ tr₂ hEq => by rw [hEq 1 hMin]
      bound := fun _ => (3 : ℚ) / 4
      sameWorld := fun first second hw _ _ _ => by
        have hEq := polyJointChan_index_eq hw
        subst hEq
        rfl }
  let split :
      PolyExpectedRegretParallelChannelFactorization spec 1 polyJointChanConstituents :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := fun j =>
        ⟨fun p => polyJointChanConstituents.agent (j, if j.val = 0 then p.1 else p.2)⟩
      memberMix := fun j p _ => ⟨(j, if j.val = 0 then p.1 else p.2), rfl⟩
      ActChan := fun _ => Bool
      actProj := polyJointChanActProj
      combine := polyJointChanCombine
      combineLegal := fun mask acts _ => polyJointChan_combineLegal mask acts
      actProj_combine := fun _ _ _ _ _ j acts _ => polyJointChan_actProj_combine j acts
      StateChan := fun _ _ => Bool
      stateProj := jointChanStateProj
      stepChan := fun j idx _ a => decide (a = if j.val = 0 then idx.1 else idx.2)
      nonInterfering := fun j idx _ _ _ _ a _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun j _ _ _ _ _ _ _ _ _ _ _ _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => exact ⟨rfl, fun _ => trivial⟩
        | 1, _ => exact ⟨rfl, fun _ => trivial⟩
      jointRegret := fun _ _ ch =>
        if (ch 0).1 ⟨1, by decide⟩ ∧ (ch 1).1 ⟨1, by decide⟩ then 0 else 1
      regretLeJoint := fun _ _ _ _ _ _ => le_rfl
      jointExpectBound := fun idx h hMin hLe => by
        have hEq1 : h = 1 := Nat.le_antisymm hLe hMin
        subst hEq1
        rcases idx with ⟨b0, b1⟩
        change uniformBoolPairDist.expect (fun p =>
          if jointChanStateProj 0 (b0, b1)
              (PolyKernel.stateAt (polyJointChanWorld (b0, b1))
                (polyJointChanConstAgent p.1 false) (false, false, false) 1) = true ∧
             jointChanStateProj 1 (b0, b1)
              (PolyKernel.stateAt (polyJointChanWorld (b0, b1))
                (polyJointChanConstAgent false p.2) (false, false, false) 1) = true
          then (0 : ℚ) else 1) ≤ (3 : ℚ) / 4
        rw [uniformBoolPairDist_expect]
        simp only [polyJointChan_const0_step1, polyJointChan_const1_step1]
        cases b0 <;> cases b1 <;> simp [three_inv_four_eq] }
  exact ⟨polyJointChanPiface, polyJointChanClass, spec, polyJointChanConstituents,
    fun hNon => hNon (Bool × Bool) uniformBoolPairDist ⟨split⟩,
    fun b0 b1 f0 f1 hB => additive_bound_on_max_ge_one b0 b1 f0 f1 hB⟩

theorem polyHighProb_disjunctive_factorized_not_conjunctive :
    ∃ (piface : PolyInterface) (family : PolyWorldClass piface)
      (spec : PolyHighProbSpec (Bool × Bool) piface family)
      (constituents : PolyUncomposedConstituents piface),
      ¬ PolyHighProbNonFactorizedOver spec constituents ∧
      ∀ (b0 b1 : Bool) (G0 G1 : Bool → Prop),
        (∀ s0 s1 : Bool, G0 s0 ∧ G1 s1 → (s0 = b0 ∨ s1 = b1)) →
        (1 : ℚ) / 2 ≤ uniformBoolPairDist.failProb (fun p => ¬ (G0 p.1 ∧ G1 p.2)) := by
  let spec : PolyHighProbSpec (Bool × Bool) polyJointChanPiface polyJointChanClass :=
    { dist := uniformBoolPairDist
      horizon := 1
      failBound := (1 : ℚ) / 4
      failBoundPos := quarter_bounds.1
      failBoundLtOne := lt_trans quarter_bounds.2.1 half_bounds.2
      Goal := fun _ tr => (tr 1).1.2.1 = true ∨ (tr 1).1.2.2 = true
      withinHorizon := fun _ tr₁ tr₂ hEq h => by rw [← hEq 1 le_rfl]; exact h
      sameWorld := fun first second hw _ _ h => by
        have hEq := polyJointChan_index_eq hw
        subst hEq
        exact h }
  let split : PolyHighProbParallelChannelFactorization spec polyJointChanConstituents :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := fun j =>
        ⟨fun p => polyJointChanConstituents.agent (j, if j.val = 0 then p.1 else p.2)⟩
      memberMix := fun j p _ => ⟨(j, if j.val = 0 then p.1 else p.2), rfl⟩
      ActChan := fun _ => Bool
      actProj := polyJointChanActProj
      combine := polyJointChanCombine
      combineLegal := fun mask acts _ => polyJointChan_combineLegal mask acts
      actProj_combine := fun _ _ _ _ _ j acts _ => polyJointChan_actProj_combine j acts
      StateChan := fun _ _ => Bool
      stateProj := jointChanStateProj
      stepChan := fun j idx _ a => decide (a = if j.val = 0 then idx.1 else idx.2)
      nonInterfering := fun j idx _ _ _ _ a _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      MemEquiv := fun _ _ _ _ _ _ => True
      memEquiv_init := fun _ _ _ => trivial
      channelLocal := fun j _ _ _ _ _ _ _ _ _ _ _ _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => exact ⟨rfl, fun _ => trivial⟩
        | 1, _ => exact ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∨ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ _ _ hCh => hCh
      jointSmallFailure := fun idx => by
        rcases idx with ⟨b0, b1⟩
        change uniformBoolPairDist.failProb (fun p =>
          ¬ (jointChanStateProj 0 (b0, b1)
              (PolyKernel.stateAt (polyJointChanWorld (b0, b1))
                (polyJointChanConstAgent p.1 false) (false, false, false) 1) = true ∨
             jointChanStateProj 1 (b0, b1)
              (PolyKernel.stateAt (polyJointChanWorld (b0, b1))
                (polyJointChanConstAgent false p.2) (false, false, false) 1) = true)) ≤ (1 : ℚ) / 4
        rw [uniformBoolPairDist.failProb_eq_expect_indicator, uniformBoolPairDist_expect]
        simp only [polyJointChan_const0_step1, polyJointChan_const1_step1]
        cases b0 <;> cases b1 <;> simp }
  exact ⟨polyJointChanPiface, polyJointChanClass, spec, polyJointChanConstituents,
    fun hNon => hNon (Bool × Bool) uniformBoolPairDist ⟨split⟩,
    fun b0 b1 G0 G1 hImp => conjunctive_failProb_on_disj_ge_half b0 b1 G0 G1 hImp⟩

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

theorem inhabited_pacHighProb_nondet {iface : Interface}
    (two : 2 ≤ iface.actions.word.toNat) (quiet hit : Percept iface)
    (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (publicSolvers : PublicSolverClass iface (fun a => MemoryWithin a 2))
      (constituents : UncomposedConstituents iface)
      (naiveWiring : SoundNaiveWiring iface (fun a => MemoryWithin a 2) constituents)
      (candidate : ∀ _ : ℚ, SeededAgent Bool iface),
      PacHighProbResult .monolithicTrackB (twoPhaseSwitchClass quiet hit) 6
        (twoPhaseHitTask quiet hit).Goal (twoPhaseHitTask quiet hit).withinHorizon
        (twoPhaseHitTask quiet hit).sameWorld ((1 : ℚ) / 4) (fun _ => Bool)
        (fun δ hPos hLe => skewedBoolDist δ hPos (lt_of_le_of_lt hLe quarter_bounds.2.2))
        (fun a => MemoryWithin a 2) 2 0 false publicSolvers constituents naiveWiring candidate ∧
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
          (0, false)) := fun secret => by
    cases secret <;>
      simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
        twoPhaseSwitchWorld, twoBitSwitchLearner, bitAct, quietFalse, hitTrue]
  have hConstFalse :
      (twoPhaseHitTask quiet hit).Goal false
        (traceOf (twoPhaseSwitchWorld quiet hit false) solver0 (0, false)) := by
    simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
      twoPhaseSwitchWorld, solver0, constActionAgent, bitAct]
  have hConstTrueFail :
      ¬ (twoPhaseHitTask quiet hit).Goal true
        (traceOf (twoPhaseSwitchWorld quiet hit true) solver0 (0, false)) := by
    simp [twoPhaseHitTask, traceOf, Kernel.stateAt, Kernel.loop, Kernel.interact,
      twoPhaseSwitchWorld, solver0, constActionAgent, bitAct]
  refine ⟨publicSolvers, constituents, naiveWiring, fun _ => cand,
    { maxFailBoundPos := quarter_bounds.1
      maxFailBoundLtOne := quarter_bounds.2.2
      atDelta := fun δ hPos hLe => by
        have hLtHalf : δ < (1 : ℚ) / 2 := lt_of_le_of_lt hLe quarter_bounds.2.1
        have hLtOne : δ < 1 := lt_of_le_of_lt hLe quarter_bounds.2.2
        exact
          { beforeHorizon := by change 2 < 6; decide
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
  exact ⟨_, publicSolvers, constituents, naiveWiring, candidate ((1 : ℚ) / 4), hRes, hPos,
    le_of_eq hEq⟩

theorem inhabited_polyPacHighProb_nondet {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (Goal : (index : (polyTwoPhaseClass quiet hit).Index) →
        (ℕ → ((polyTwoPhaseClass quiet hit).world index).State × PolyAction piface) → Prop)
      (withinHorizon : ∀ (index : (polyTwoPhaseClass quiet hit).Index)
        (tr₁ tr₂ : ℕ → ((polyTwoPhaseClass quiet hit).world index).State × PolyAction piface),
        (∀ t, t ≤ 6 → tr₁ t = tr₂ t) → Goal index tr₁ → Goal index tr₂)
      (sameWorld : ∀ (first second : (polyTwoPhaseClass quiet hit).Index)
        (hw : (polyTwoPhaseClass quiet hit).world first =
          (polyTwoPhaseClass quiet hit).world second),
        hw ▸ (polyTwoPhaseClass quiet hit).start first =
          (polyTwoPhaseClass quiet hit).start second →
        ∀ trace : ℕ → ((polyTwoPhaseClass quiet hit).world first).State × PolyAction piface,
          Goal first trace → Goal second (hw ▸ trace))
      (publicSolvers : PolyPublicSolverClass piface (fun _ => True))
      (constituents : PolyUncomposedConstituents piface)
      (naiveWiring : PolySoundNaiveWiring piface (fun _ => True) constituents)
      (candidate : ∀ _ : ℚ, SeededPolyAgent Bool piface),
      PolyPacHighProbResult .monolithicTrackB (polyTwoPhaseClass quiet hit) 6
        Goal withinHorizon sameWorld ((1 : ℚ) / 4) (fun _ => Bool)
        (fun δ hPos hLe => skewedBoolDist δ hPos (lt_of_le_of_lt hLe quarter_bounds.2.2))
        (fun _ => True) 2 0 false publicSolvers constituents naiveWiring candidate ∧
      ∀ (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ (1 : ℚ) / 4),
        let d := skewedBoolDist δ hPos (lt_of_le_of_lt hLe quarter_bounds.2.2)
        0 < d.failProb (fun s => ¬ Goal true
          (polyTraceOf (polyTwoPhaseWorld quiet hit true) ((candidate δ).agent s) (0, false))) ∧
        d.failProb (fun s => ¬ Goal true
          (polyTraceOf (polyTwoPhaseWorld quiet hit true) ((candidate δ).agent s) (0, false))) =
            δ := by
  let solver0 : PolyAgent piface := polyConstBitAgentF2 two false
  have hSolverFree : PolyExperienceFree solver0 := ⟨id, fun _ _ => rfl⟩
  let publicSolvers : PolyPublicSolverClass piface (fun _ => True) :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => solver0
      within := fun _ _ => trivial }
  let constituents : PolyUncomposedConstituents piface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring : PolySoundNaiveWiring piface (fun _ => True) constituents :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => solver0
      within := fun _ _ => trivial }
  let cand : SeededPolyAgent Bool piface :=
    ⟨fun b => if b then solver0 else polyTwoBitLearner two isHit⟩
  have hLearnerSolves : ∀ secret,
      (polyTwoPhaseTaskF2 quiet hit).Goal secret
        (polyTraceOf (polyTwoPhaseWorld quiet hit secret) (polyTwoBitLearner two isHit)
          (0, false)) := fun secret => by
    cases secret <;>
      simp [polyTwoPhaseTaskF2, polyTraceOf, PolyKernel.stateAt, PolyKernel.loop,
        PolyKernel.interact, polyTwoPhaseWorld, polyTwoBitLearner, polyBitAct, quietAll,
        ActionMask.all, quietFalse, hitTrue]
  have hConstFalse :
      (polyTwoPhaseTaskF2 quiet hit).Goal false
        (polyTraceOf (polyTwoPhaseWorld quiet hit false) solver0 (0, false)) := by
    simp [polyTwoPhaseTaskF2, polyTraceOf, PolyKernel.stateAt, PolyKernel.loop,
      PolyKernel.interact, polyTwoPhaseWorld, solver0, polyConstBitAgentF2, polyBitAct,
      quietAll, ActionMask.all]
  have hConstTrueFail :
      ¬ (polyTwoPhaseTaskF2 quiet hit).Goal true
        (polyTraceOf (polyTwoPhaseWorld quiet hit true) solver0 (0, false)) := by
    simp [polyTwoPhaseTaskF2, polyTraceOf, PolyKernel.stateAt, PolyKernel.loop,
      PolyKernel.interact, polyTwoPhaseWorld, solver0, polyConstBitAgentF2, polyBitAct,
      quietAll, ActionMask.all]
  refine ⟨(polyTwoPhaseTaskF2 quiet hit).Goal, (polyTwoPhaseTaskF2 quiet hit).withinHorizon,
    (polyTwoPhaseTaskF2 quiet hit).sameWorld, publicSolvers, constituents, naiveWiring,
    fun _ => cand,
    { maxFailBoundPos := quarter_bounds.1
      maxFailBoundLtOne := quarter_bounds.2.2
      atDelta := fun δ hPos hLe => by
        have hLtHalf : δ < (1 : ℚ) / 2 := lt_of_le_of_lt hLe quarter_bounds.2.1
        have hLtOne : δ < 1 := lt_of_le_of_lt hLe quarter_bounds.2.2
        exact
          { beforeHorizon := by change 2 < 6; decide
            candidateMeets := fun secret => by
              cases secret
              · rw [skewedBoolDist_failProb_none δ hPos hLtOne _
                  (not_not.mpr (hLearnerSolves false)) (not_not.mpr hConstFalse)]
                exact le_of_lt hPos
              · rw [skewedBoolDist_failProb_trueOnly δ hPos hLtOne _
                  (not_not.mpr (hLearnerSolves true)) hConstTrueFail]
            candidateWithin := fun _ => trivial
            beatsUnionRivalMixture := fun _ rivalDist rival hMix =>
              polyTwoPhase_highProb_not_meets_of_detFail quiet hit rivalDist δ hPos hLtHalf rival
                fun seed hs =>
                  polyTwoPhase_activeRival_detFail quiet hit (hMix seed hs)
                    (fun _ _ => polyTwoPhaseTaskF2_freezesWindow0_fails quiet hit solver0
                      (hSolverFree.freezesWithWindowOnClass (polyTwoPhaseClass quiet hit) 2 0))
                    (fun h => Frame2Scope.noConfusion h) (fun h => Frame2Scope.noConfusion h)
            constituentsDistinct := fun h => Frame2Scope.noConfusion h
            naiveWiringCovers := fun h => Frame2Scope.noConfusion h
            nonDecomposable := fun h => Frame2Scope.noConfusion h
            nonFactorized := fun h => Frame2Scope.noConfusion h } },
    fun δ hPos hLe => by
      have hLtOne : δ < 1 := lt_of_le_of_lt hLe quarter_bounds.2.2
      have hEq : (skewedBoolDist δ hPos hLtOne).failProb (fun s =>
          ¬ (polyTwoPhaseTaskF2 quiet hit).Goal true
            (polyTraceOf (polyTwoPhaseWorld quiet hit true) (cand.agent s) (0, false))) = δ :=
        skewedBoolDist_failProb_trueOnly δ hPos hLtOne _
          (not_not.mpr (hLearnerSolves true)) hConstTrueFail
      exact ⟨hEq.symm ▸ hPos, hEq⟩⟩

theorem inhabited_polyHighProb_nondet {piface : PolyInterface}
    (two : 2 ≤ piface.maxActions.word.toNat) (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ (spec : PolyHighProbSpec Bool piface (polyTwoPhaseClass quiet hit))
      (publicSolvers : PolyPublicSolverClass piface (fun _ => True))
      (constituents : PolyUncomposedConstituents piface)
      (naiveWiring : PolySoundNaiveWiring piface (fun _ => True) constituents)
      (candidate : SeededPolyAgent Bool piface),
      PolyHighProbResult .monolithicTrackB (polyTwoPhaseClass quiet hit) spec
        (fun _ => True) 2 0 false publicSolvers constituents naiveWiring candidate ∧
      0 < spec.dist.failProb (fun s => ¬ spec.Goal true
        (polyTraceOf (polyTwoPhaseWorld quiet hit true) (candidate.agent s) (0, false))) ∧
      spec.dist.failProb (fun s => ¬ spec.Goal true
        (polyTraceOf (polyTwoPhaseWorld quiet hit true) (candidate.agent s) (0, false))) ≤
          spec.failBound := by
  obtain ⟨_, _, _, publicSolvers, constituents, naiveWiring, candidate, hPac, hStrict⟩ :=
    inhabited_polyPacHighProb_nondet two quiet hit quietAll isHit quietFalse hitTrue
  have hRes := hPac.atDelta ((1 : ℚ) / 4) quarter_bounds.1 le_rfl
  obtain ⟨hPos, hEq⟩ := hStrict ((1 : ℚ) / 4) quarter_bounds.1 le_rfl
  exact ⟨_, publicSolvers, constituents, naiveWiring, candidate ((1 : ℚ) / 4), hRes, hPos,
    le_of_eq hEq⟩

theorem polyParallelChannelFactorization_immune_to_horizonPadding :
    ∃ (piface : PolyInterface) (task : PolyTask piface)
      (constituents : PolyUncomposedConstituents piface)
      (split : PolyParallelChannelFactorization task constituents),
      task.horizon = 3 ∧
      split.splitHorizon = 1 ∧
      split.splitHorizon < task.horizon ∧
      ¬ PolyNonFactorizedOver task constituents ∧
      ∃ (i : task.family.Index) (s₁ s₂ : (task.family.world i).State)
        (a₀ a₁ : PolyAction piface) (h0 : 0 < split.k) (h1 : 1 < split.k),
        PolyReachableWithin (task.family.world i) (task.family.start i) 1 s₁ ∧
        PolyReachableWithin (task.family.world i) (task.family.start i) 1 s₂ ∧
        PolyAction.Legal ((task.family.world i).percept s₁).available a₀ ∧
        PolyAction.Legal ((task.family.world i).percept s₁).available a₁ ∧
        (∀ a : PolyAction piface,
          PolyAction.Legal ((task.family.world i).percept s₁).available a →
          ¬ (split.actProj ⟨0, h0⟩ a = split.actProj ⟨0, h0⟩ a₀ ∧
             split.actProj ⟨1, h1⟩ a = split.actProj ⟨1, h1⟩ a₁)) ∧
        split.stateProj ⟨0, h0⟩ i s₁ = split.stateProj ⟨0, h0⟩ i s₂ ∧
        split.stateProj ⟨0, h0⟩ i ((task.family.world i).step s₁ a₀) ≠
          split.stateProj ⟨0, h0⟩ i ((task.family.world i).step s₂ a₀) := by
  let task : PolyTask postHorizonPiface :=
    { family := postHorizonFamily
      horizon := 3
      Goal _ tr :=
        (tr 0).1 = some (0, false, false) ∧
        ∃ k, (tr 1).1 = some (k, true, true)
      withinHorizon _ tr₁ tr₂ hEq h := by
        rw [← hEq 0 (by decide), ← hEq 1 (by decide)]
        exact h
      sameWorld first second _ _ _ h := by
        cases first
        cases second
        exact h }
  let split : PolyParallelChannelFactorization task postHorizonConstituents :=
    { k := 2
      splitHorizon := 1
      includeTerminalAct := false
      member := id
      ActChan := fun _ => Bool
      actProj := postHorizonActProj
      combine := postHorizonCombine
      combineLegal := fun mask acts _ => postHorizon_combineLegal mask acts
      actProj_combine := fun _ t ht s hReach j acts _ =>
        postHorizon_actProj_combine t ht s hReach j acts
      StateChan := fun _ _ => Bool
      stateProj := postHorizonStateProj
      stepChan := fun _ _ s a => s || a
      nonInterfering := fun j _ t ht s hReach a hLeg =>
        postHorizon_nonInterfering j t ht s hReach a hLeg
      MemEquiv := fun _ _ _ _ _ => True
      memEquiv_init := fun _ _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ => by
            cases m₁
            cases m₂
            have hP1 := postHorizon_percept_eq t ht s₁ hR₁
            have hP2 := postHorizon_percept_eq t ht s₂ hR₂
            change _ = _ ∧ _
            dsimp only [task, postHorizonFamily]
            rw [hP1, hP2]
            exact ⟨rfl, fun _ => trivial⟩
        | ⟨1, _⟩ => fun _ t ht m₁ m₂ s₁ s₂ hR₁ hR₂ _ _ => by
            cases m₁
            cases m₂
            have hP1 := postHorizon_percept_eq t ht s₁ hR₁
            have hP2 := postHorizon_percept_eq t ht s₂ hR₂
            change _ = _ ∧ _
            dsimp only [task, postHorizonFamily]
            rw [hP1, hP2]
            exact ⟨rfl, fun _ => trivial⟩
      JointGoal := fun _ ch =>
        (ch 0).1 ⟨1, by decide⟩ = true ∧ (ch 1).1 ⟨1, by decide⟩ = true
      goalOfChannels := fun _ tr hValid hChans => by
        refine ⟨hValid.1, ?_⟩
        obtain ⟨k, b0, b1, _, hS1⟩ := postHorizon_reachBound 1 (tr 1).1
          (hValid.reachableWithin (by decide))
        have h0 : b0 = true := by simpa [postHorizonStateProj, hS1] using hChans.1
        have h1 : b1 = true := by simpa [postHorizonStateProj, hS1] using hChans.2
        exact ⟨k, by rw [hS1, h0, h1]⟩
      constituentsSolve := fun i => by
        cases i
        refine ⟨?_, ?_⟩
        · simpa [task, postHorizonFamily, postHorizonConstituents, polyTraceOf] using
            postHorizon_const0_step1
        · simpa [task, postHorizonFamily, postHorizonConstituents, polyTraceOf] using
            postHorizon_const1_step1 }
  obtain ⟨s₁, s₂, a₀, a₁, hR1, hR2, hL0, hL1, hP0, hP1, hNoProd, hEq0, hStepNe⟩ :=
    postHorizon_terminal_separation
  refine ⟨postHorizonPiface, task, postHorizonConstituents, split, rfl, rfl, by decide,
    fun hNon => hNon ⟨split⟩,
    (), s₁, s₂, a₀, a₁, Nat.zero_lt_two, Nat.one_lt_two, hR1, hR2, hL0, hL1, ?_, hEq0, hStepNe⟩
  intro a hLeg ⟨ha0, ha1⟩
  exact hNoProd a hLeg ⟨ha0.trans hP0, ha1.trans hP1⟩

private def memIdxPiface : PolyInterface where
  maxActions := ⟨4, by decide⟩
  maxTokens := 1
  maxScalars := 0
  signalCount := 0

private def memIdxPercept (b : Bool) : PolyPercept memIdxPiface where
  obs := ⟨[⟨0, if b then 1 else 0⟩], le_rfl, #v[], #v[]⟩
  available := ActionMask.all memIdxPiface.maxActions
  reward := .zero
  signals := #v[]

private def memIdxWorld (i : Bool) : PolyWorld memIdxPiface where
  State := ℕ × Bool × Bool
  step st a :=
    (st.1 + 1,
     if st.1 = 1 then decide (decide (a.val / 2 = 1) = i) else st.2.1,
     if st.1 = 1 then decide (a.val % 2 = 1) else st.2.2)
  percept st := if st.1 = 0 then memIdxPercept i else memIdxPercept false

private def memIdxClass : PolyWorldClass memIdxPiface where
  Index := Bool
  world := memIdxWorld
  start _ := (0, false, false)

private theorem memIdx_index_eq {first second : Bool}
    (hw : memIdxWorld first = memIdxWorld second) : first = second := by
  have hStep : (memIdxWorld first).step = (memIdxWorld second).step :=
    eq_of_heq (polyWorld_step_heq_f2 hw)
  have hEval := congrFun (congrFun hStep (1, false, false)) ⟨2, by decide⟩
  cases first <;> cases second <;> simp [memIdxWorld] at hEval ⊢

private def memIdxRawAct (b0 b1 : Bool) : PolyAction memIdxPiface :=
  ⟨(if b0 then 2 else 0) + (if b1 then 1 else 0), by cases b0 <;> cases b1 <;> decide⟩

private def memIdxChoose (p : PolyPercept memIdxPiface) (a : PolyAction memIdxPiface) :
    PolyAction memIdxPiface :=
  if p.available.allowed[a] = true then a else p.available.firstLegal

private theorem memIdxChoose_legal (p : PolyPercept memIdxPiface) (a : PolyAction memIdxPiface) :
    PolyAction.Legal p.available (memIdxChoose p a) := by
  dsimp only [memIdxChoose, PolyAction.Legal]
  split
  · rename_i h; exact h
  · exact p.available.firstLegal_allowed

private def memIdxChan0Agent : PolyAgent memIdxPiface where
  Memory := Option Bool
  initial := none
  act mem p :=
    match mem with
    | none =>
      let seen : Bool :=
        match p.obs.tokens with
        | w :: _ => w.value == 1
        | [] => false
      (memIdxChoose p (memIdxRawAct false false), some seen)
    | some b => (memIdxChoose p (memIdxRawAct b false), none)
  legal mem p := by
    cases mem <;> exact memIdxChoose_legal p _

private def memIdxChan1Agent : PolyAgent memIdxPiface where
  Memory := Unit
  initial := ()
  act _ p := (memIdxChoose p (memIdxRawAct false true), ())
  legal _ p := memIdxChoose_legal p _

private def memIdxConstituents : PolyUncomposedConstituents memIdxPiface where
  ConstituentId := Fin 2
  agent j := if j.val = 0 then memIdxChan0Agent else memIdxChan1Agent

private def memIdxActProj (j : Fin 2) (a : PolyAction memIdxPiface) : Bool :=
  if j.val = 0 then decide (a.val / 2 = 1) else decide (a.val % 2 = 1)

private def memIdxCombine (mask : ActionMask memIdxPiface.maxActions)
    (acts : Fin 2 → Bool) : PolyAction memIdxPiface :=
  let desired := memIdxRawAct (acts 0) (acts 1)
  if mask.allowed[desired] = true then desired else mask.firstLegal

private theorem memIdx_reachStep (i : Bool) : ∀ n s,
    PolyReachableWithin (memIdxWorld i) (0, false, false) n s → s.1 ≤ n := by
  intro n s hR
  induction hR with
  | here => exact Nat.zero_le _
  | next _ _ _ ih => exact Nat.succ_le_succ ih

private theorem memIdx_reachStep_eq (i : Bool) (t : ℕ) (s : (memIdxWorld i).State) :
    PolyReachableWithin (memIdxWorld i) (0, false, false) t s → s.1 ≤ t :=
  memIdx_reachStep i t s

private theorem memIdx_state0_of_reach0 (i : Bool) (s : (memIdxWorld i).State)
    (hR : PolyReachableWithin (memIdxWorld i) (0, false, false) 0 s) : s.1 = 0 :=
  Nat.eq_zero_of_le_zero (memIdx_reachStep_eq i 0 s hR)

private theorem memIdx_const0_step2 (i : Bool) :
    (PolyKernel.stateAt (memIdxWorld i) memIdxChan0Agent (0, false, false) 2).2.1 = true := by
  cases i <;> decide

private theorem memIdx_const1_step2 (i : Bool) :
    (PolyKernel.stateAt (memIdxWorld i) memIdxChan1Agent (0, false, false) 2).2.2 = true := by
  cases i <;> decide

theorem polyParallelChannelFactorization_worldStepIndexed_memEquiv :
    ∃ (piface : PolyInterface) (task : PolyTask piface)
      (constituents : PolyUncomposedConstituents piface)
      (split : PolyParallelChannelFactorization task constituents),
      ¬ PolyNonFactorizedOver task constituents ∧
      ∃ (j : Fin split.k) (i₁ i₂ : task.family.Index)
        (m : (constituents.agent (split.member j)).Memory),
        i₁ ≠ i₂ ∧
        split.MemEquiv j i₁ 1 m m ∧
        ¬ split.MemEquiv j i₂ 1 m m ∧
        ¬ split.MemEquiv j i₁ 0 m m ∧
        ¬ split.MemEquiv j i₁ 2 m m := by
  let task : PolyTask memIdxPiface :=
    { family := memIdxClass
      horizon := 2
      Goal _ tr := (tr 2).1.2.1 = true ∧ (tr 2).1.2.2 = true
      withinHorizon _ tr₁ tr₂ hEq h := by rw [← hEq 2 le_rfl]; exact h
      sameWorld first second hw _ _ h := by
        have hEq := memIdx_index_eq hw
        subst hEq
        exact h }
  let split : PolyParallelChannelFactorization task memIdxConstituents :=
    { k := 2
      splitHorizon := 2
      includeTerminalAct := false
      member := id
      ActChan := fun _ => Bool
      actProj := memIdxActProj
      combine := memIdxCombine
      combineLegal := fun mask acts _ => by
        dsimp only [memIdxCombine, PolyAction.Legal]
        split
        · rename_i h; exact h
        · exact mask.firstLegal_allowed
      actProj_combine := fun i t _ s _ j acts _ => by
        have hAvail : ((memIdxWorld i).percept s).available =
            ActionMask.all memIdxPiface.maxActions := by
          dsimp only [memIdxWorld]
          split <;> rfl
        dsimp only [task, memIdxClass]
        rw [hAvail]
        have hAll : (ActionMask.all memIdxPiface.maxActions).allowed[
            memIdxRawAct (acts 0) (acts 1)] = true :=
          ActionMask.all_legal (memIdxRawAct (acts 0) (acts 1))
        dsimp only [memIdxCombine, memIdxActProj]
        simp only [hAll, ↓reduceIte]
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => exact rawBits_div2 (acts 0) (acts 1)
        | 1, _ => exact rawBits_mod2 (acts 0) (acts 1)
      StateChan := fun _ _ => ℕ × Bool
      stateProj := fun j _ s => (s.1, if j.val = 0 then s.2.1 else s.2.2)
      stepChan := fun j (i : Bool) s a =>
        (s.1 + 1,
          if s.1 = 1 then
            if j.val = 0 then decide (a = i) else a
          else s.2)
      nonInterfering := fun j i _ _ s _ a _ => by
        rcases j with ⟨jv, hj⟩
        match jv, hj with
        | 0, _ => rfl
        | 1, _ => rfl
      MemEquiv := fun j =>
        match j with
        | ⟨0, _⟩ => fun i t m₁ m₂ =>
            match t with
            | 0 => m₁ = none ∧ m₂ = none
            | 1 => m₁ = some i ∧ m₂ = some i
            | _ + 2 => False
        | ⟨1, _⟩ => fun _ _ _ _ => True
      memEquiv_init := fun j =>
        match j with
        | ⟨0, _⟩ => fun _ => ⟨rfl, rfl⟩
        | ⟨1, _⟩ => fun _ => trivial
      channelLocal := fun j =>
        match j with
        | ⟨0, _⟩ => fun i t ht m₁ m₂ s₁ s₂ hR₁ hR₂ hMem _ => by
            match t with
            | 0 =>
              have hs1 := memIdx_state0_of_reach0 i s₁ hR₁
              have hs2 := memIdx_state0_of_reach0 i s₂ hR₂
              obtain ⟨hm1, hm2⟩ := hMem
              subst hm1
              subst hm2
              have hP1 : (memIdxWorld i).percept s₁ = memIdxPercept i := by
                simp [memIdxWorld, hs1]
              have hP2 : (memIdxWorld i).percept s₂ = memIdxPercept i := by
                simp [memIdxWorld, hs2]
              change memIdxActProj 0 (memIdxChan0Agent.act none ((memIdxWorld i).percept s₁)).1 =
                  memIdxActProj 0 (memIdxChan0Agent.act none ((memIdxWorld i).percept s₂)).1 ∧
                (1 < 2 →
                  (memIdxChan0Agent.act none ((memIdxWorld i).percept s₁)).2 = some i ∧
                  (memIdxChan0Agent.act none ((memIdxWorld i).percept s₂)).2 = some i)
              rw [hP1, hP2]
              refine ⟨rfl, fun _ => ?_⟩
              cases i <;> exact ⟨rfl, rfl⟩
            | 1 =>
              obtain ⟨hm1, hm2⟩ := hMem
              subst hm1
              subst hm2
              have hAv1 : ((memIdxWorld i).percept s₁).available =
                  ActionMask.all memIdxPiface.maxActions := by
                dsimp only [memIdxWorld]; split <;> rfl
              have hAv2 : ((memIdxWorld i).percept s₂).available =
                  ActionMask.all memIdxPiface.maxActions := by
                dsimp only [memIdxWorld]; split <;> rfl
              change memIdxActProj 0
                  (memIdxChoose ((memIdxWorld i).percept s₁) (memIdxRawAct i false)) =
                memIdxActProj 0
                  (memIdxChoose ((memIdxWorld i).percept s₂) (memIdxRawAct i false)) ∧
                (2 < 2 → False)
              refine ⟨?_, fun hLt => False.elim (Nat.lt_irrefl 2 hLt)⟩
              dsimp only [memIdxChoose]
              rw [hAv1, hAv2]
            | _ + 2 => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 _) ht)
        | ⟨1, _⟩ => fun i _ _ m₁ m₂ s₁ s₂ _ _ _ _ => by
            cases m₁
            cases m₂
            have hAv1 : ((memIdxWorld i).percept s₁).available =
                ActionMask.all memIdxPiface.maxActions := by
              dsimp only [memIdxWorld]; split <;> rfl
            have hAv2 : ((memIdxWorld i).percept s₂).available =
                ActionMask.all memIdxPiface.maxActions := by
              dsimp only [memIdxWorld]; split <;> rfl
            change memIdxActProj 1
                (memIdxChoose ((memIdxWorld i).percept s₁) (memIdxRawAct false true)) =
              memIdxActProj 1
                (memIdxChoose ((memIdxWorld i).percept s₂) (memIdxRawAct false true)) ∧
              (_ → True)
            refine ⟨?_, fun _ => trivial⟩
            dsimp only [memIdxChoose]
            rw [hAv1, hAv2]
      JointGoal := fun _ ch =>
        ((ch 0).1 ⟨2, by decide⟩).2 = true ∧ ((ch 1).1 ⟨2, by decide⟩).2 = true
      goalOfChannels := fun _ _ _ hCh => hCh
      constituentsSolve := fun i => by
        refine ⟨?_, ?_⟩
        · simpa [task, memIdxClass, memIdxConstituents, polyTraceOf] using memIdx_const0_step2 i
        · simpa [task, memIdxClass, memIdxConstituents, polyTraceOf] using memIdx_const1_step2 i }
  refine ⟨memIdxPiface, task, memIdxConstituents, split,
    fun hNon => hNon ⟨split⟩,
    ⟨0, Nat.zero_lt_two⟩, false, true, some false, Bool.noConfusion,
    ⟨rfl, rfl⟩,
    fun ⟨hEq, _⟩ => Bool.noConfusion (Option.some.inj hEq),
    fun ⟨hEq, _⟩ => Option.some_ne_none false hEq,
    fun hF => hF⟩

end AcornVerif.Frame2
